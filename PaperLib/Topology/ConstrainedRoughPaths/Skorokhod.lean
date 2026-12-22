module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Holder

import TauCeti.Topology.MetricSpace.Holder

/-!
# One-Dimensional Skorokhod Reflection, Regularity, and Critical Hölder Discontinuity

This module develops the deterministic one-dimensional Skorokhod reflection problem on `[0, \infty)`
for real-valued paths over compact time intervals `[a, b]`, together with its uniform Lipschitz
bounds, Hölder and bounded-variation preservation, Hölder interpolation estimates, and sharp
critical discontinuity in the homogeneous $\alpha$-Hölder rough-path topology.

## Main declarations

- `RoughPath.skorokhodRegulator`: running boundary regulator
  $\ell_t = \sup_{s \in [a, t]} \max(0, -x_s)$ associated with an unconstrained path
  $x: \mathbb{R} \to \mathbb{R}$.
- `RoughPath.skorokhodReflect`: Skorokhod reflected path $z_t = x_t + \ell_t$.
- `RoughPath.IsSkorokhodSolutionOn`: predicate characterizing solutions $(z, \ell)$ to the
  one-dimensional Skorokhod reflection problem driven by $x$ on $[a, b]$.
- `RoughPath.skorokhodRegulator_le_of_nonneg_monotoneOn`,
  `RoughPath.skorokhodReflect_le_of_nonneg_monotoneOn`: universal minimality of the Skorokhod
  regulator and reflected path among non-negative monotone regulators dominating $-x$.
- `RoughPath.continuousOn_skorokhodRegulator`, `RoughPath.continuousOn_skorokhodReflect`,
  `RoughPath.isSkorokhodSolutionOn_skorokhodReflect`,
  `RoughPath.IsSkorokhodSolutionOn.eq_skorokhodRegulator`,
  `RoughPath.IsSkorokhodSolutionOn.eq_skorokhodReflect`: continuity, existence, and uniqueness of
  continuous Skorokhod solutions on $[a, b]$.
- `RoughPath.abs_skorokhodRegulator_sub_le`, `RoughPath.abs_skorokhodReflect_sub_le`,
  `RoughPath.exists_skorokhodReflect_lip_two_sharp`: uniform Lipschitz constants $1$ for the
  regulator and $2$ for the reflected map, together with sharpness of the constant $2$.
- `RoughPath.HolderOnWith.skorokhodRegulator`, `RoughPath.HolderOnWith.skorokhodReflect`,
  `RoughPath.eVariationOn_skorokhodRegulator_Icc`,
  `RoughPath.boundedVariationOn_skorokhodRegulator_Icc`: preservation of $\alpha$-Hölder regularity
  and exact total variation of the monotone regulator on $[a, b]$.
- `RoughPath.holderOnWith_of_dist_le_of_holderOnWith`,
  `RoughPath.holderOnWith_skorokhodReflect_sub_of_abs_sub_le`: metric $\beta$-Hölder interpolation
  for $\beta \le \alpha$ and deduced sub-critical continuity of Skorokhod differences.
- `RoughPath.exists_const_shift_skorokhod_holder_lower_bound`: critical $C^\alpha$-discontinuity
  witness exhibiting constant shifts of the cusp $-\lvert t \rvert^\alpha$ whose reflected
  difference retains $\alpha$-Hölder seminorm at least $1$ as the uniform perturbation tends to $0$.

## Source correspondence

-
  `RoughPath.skorokhodRegulator`,
  `RoughPath.skorokhodReflect`,
  `RoughPath.IsSkorokhodSolutionOn`,
  `RoughPath.isSkorokhodSolutionOn_skorokhodReflect`,
  `RoughPath.IsSkorokhodSolutionOn.eq_skorokhodReflect`,
  `RoughPath.HolderOnWith.skorokhodReflect`,
  `RoughPath.holderOnWith_skorokhodReflect_sub_of_abs_sub_le`,
  `RoughPath.exists_const_shift_skorokhod_holder_lower_bound`
-
  `RoughPath.skorokhodRegulator`,
  `RoughPath.skorokhodRegulator_def`,
  `RoughPath.skorokhodRegulator_self`,
  `RoughPath.skorokhodReflect`,
  `RoughPath.skorokhodReflect_def`,
  `RoughPath.skorokhodReflect_self`,
  `RoughPath.IsSkorokhodSolutionOn`,
  `RoughPath.isSkorokhodSolutionOn_def`,
  `RoughPath.isSkorokhodSolutionOn_iff`,
  `RoughPath.exists_isSkorokhodSolutionOn`,
  `RoughPath.exists_not_isSkorokhodSolutionOn`
-
  `RoughPath.ContinuousOn.bddBelow_image_Icc`,
  `RoughPath.HolderOnWith.bddBelow_image_Icc`,
  `RoughPath.skorokhodRegulator_nonneg`,
  `RoughPath.neg_le_skorokhodRegulator`,
  `RoughPath.skorokhodReflect_nonneg`,
  `RoughPath.monotoneOn_skorokhodRegulator`,
  `RoughPath.skorokhodRegulator_le_of_nonneg_monotoneOn`,
  `RoughPath.skorokhodReflect_le_of_nonneg_monotoneOn`,
  `RoughPath.continuousOn_skorokhodRegulator`,
  `RoughPath.continuousOn_skorokhodReflect`,
  `RoughPath.isSkorokhodSolutionOn_skorokhodReflect`,
  `RoughPath.IsSkorokhodSolutionOn.eq_skorokhodRegulator`,
  `RoughPath.IsSkorokhodSolutionOn.eq_skorokhodReflect`
-
  `RoughPath.abs_skorokhodRegulator_sub_le`,
  `RoughPath.abs_skorokhodReflect_sub_le`,
  `RoughPath.exists_skorokhodReflect_lip_two_sharp`,
  `RoughPath.HolderOnWith.skorokhodRegulator`,
  `RoughPath.HolderOnWith.skorokhodReflect`,
  `RoughPath.eVariationOn_skorokhodRegulator_Icc`,
  `RoughPath.boundedVariationOn_skorokhodRegulator_Icc`,
  `RoughPath.holderOnWith_of_dist_le_of_holderOnWith`,
  `RoughPath.holderOnWith_skorokhodReflect_sub_of_abs_sub_le`,
  `RoughPath.exists_const_shift_skorokhod_holder_lower_bound`
-/

@[expose] public section

open scoped NNReal ENNReal

namespace RoughPath

/-! ### Definitions and Elementary Pointwise API -/

/-- The one-dimensional Skorokhod boundary regulator starting at time `a`, defined by
$\ell_t = \sup_{s \in [a, t]} \max(0, -x_s)$. -/
noncomputable def skorokhodRegulator (a : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun s ↦ max 0 (-x s)) '' Set.Icc a t)

/-- Definitional formula for `RoughPath.skorokhodRegulator` as the supremum of $\max(0, -x_s)$ over
$s \in [a, t]$. -/
theorem skorokhodRegulator_def (a : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    skorokhodRegulator a x t = sSup ((fun s ↦ max 0 (-x s)) '' Set.Icc a t) :=
  rfl

/-- At the initial time `a`, the Skorokhod regulator equals $\max(0, -x_a)$. -/
@[simp, grind =]
theorem skorokhodRegulator_self (a : ℝ) (x : ℝ → ℝ) :
    skorokhodRegulator a x a = max 0 (-x a) := by
  simp [skorokhodRegulator_def]

/-- The one-dimensional Skorokhod reflection map starting at time `a`, defined by
$z_t = x_t + \sup_{s \in [a, t]} \max(0, -x_s)$. -/
noncomputable def skorokhodReflect (a : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t + skorokhodRegulator a x t

/-- Definitional additive decomposition of `RoughPath.skorokhodReflect` as $x_t$ plus
`RoughPath.skorokhodRegulator`. -/
theorem skorokhodReflect_def (a : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    skorokhodReflect a x t = x t + skorokhodRegulator a x t :=
  rfl

/-- At the initial time `a`, the Skorokhod reflection equals $\max(0, x_a)$. -/
@[simp, grind =]
theorem skorokhodReflect_self (a : ℝ) (x : ℝ → ℝ) :
    skorokhodReflect a x a = max 0 (x a) := by
  rw [skorokhodReflect_def, skorokhodRegulator_self]
  rcases le_total 0 (x a) with h | h
  · rw [max_eq_left (neg_nonpos.2 h), max_eq_right h, add_zero]
  · rw [max_eq_right (neg_nonneg.2 h), max_eq_left h, add_neg_cancel]

/-- Predicate asserting that $(z, \ell)$ solves the one-dimensional Skorokhod reflection problem
for the unconstrained path $x$ on $[a, b]$: $z = x + \ell$ and $z \ge 0$ on $[a, b]$,
$\ell_a \ge 0$,
$\ell$ is monotone non-decreasing on $[a, b]$, $z_a \ell_a = 0$, and $\ell$ is constant on every
subinterval $[s, t] \subseteq [a, b]$ where $z$ is strictly positive. -/
def IsSkorokhodSolutionOn (x z ℓ : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ t ∈ Set.Icc a b, z t = x t + ℓ t) ∧
    (∀ t ∈ Set.Icc a b, 0 ≤ z t) ∧
    0 ≤ ℓ a ∧
    MonotoneOn ℓ (Set.Icc a b) ∧
    z a * ℓ a = 0 ∧
    (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      (∀ u ∈ Set.Icc s t, 0 < z u) → ℓ t = ℓ s)

/-- Definitional equality unfolding `RoughPath.IsSkorokhodSolutionOn`. -/
theorem isSkorokhodSolutionOn_def (x z ℓ : ℝ → ℝ) (a b : ℝ) :
    IsSkorokhodSolutionOn x z ℓ a b =
      ((∀ t ∈ Set.Icc a b, z t = x t + ℓ t) ∧
        (∀ t ∈ Set.Icc a b, 0 ≤ z t) ∧
        0 ≤ ℓ a ∧
        MonotoneOn ℓ (Set.Icc a b) ∧
        z a * ℓ a = 0 ∧
        (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
          (∀ u ∈ Set.Icc s t, 0 < z u) → ℓ t = ℓ s)) :=
  rfl

/-- Logical characterization of `RoughPath.IsSkorokhodSolutionOn` by its six defining conditions. -/
@[simp, grind =]
theorem isSkorokhodSolutionOn_iff (x z ℓ : ℝ → ℝ) (a b : ℝ) :
    IsSkorokhodSolutionOn x z ℓ a b ↔
      (∀ t ∈ Set.Icc a b, z t = x t + ℓ t) ∧
        (∀ t ∈ Set.Icc a b, 0 ≤ z t) ∧
        0 ≤ ℓ a ∧
        MonotoneOn ℓ (Set.Icc a b) ∧
        z a * ℓ a = 0 ∧
        (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
          (∀ u ∈ Set.Icc s t, 0 < z u) → ℓ t = ℓ s) :=
  Iff.rfl

/-! ### Boundedness Guards, Monotonicity, and Universal Minimality -/

private lemma bddAbove_image_max_zero_neg {x : ℝ → ℝ} {a b t : ℝ}
    (hbdd : BddBelow (x '' Set.Icc a b)) (ht : t ≤ b) :
    BddAbove ((fun s ↦ max 0 (-x s)) '' Set.Icc a t) := by
  obtain ⟨m, hm⟩ := hbdd
  refine ⟨max 0 (-m), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact max_le_max le_rfl (neg_le_neg (hm ⟨s, ⟨hs.1, hs.2.trans ht⟩, rfl⟩))

private lemma skorokhodRegulator_eq_of_forall_le {a t c : ℝ} {x : ℝ → ℝ}
    (hat : a ≤ t) (hupper : ∀ s ∈ Set.Icc a t, max 0 (-x s) ≤ c)
    (hmem : ∃ s ∈ Set.Icc a t, max 0 (-x s) = c) :
    skorokhodRegulator a x t = c := by
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨a, le_rfl, hat⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hupper s hs
  · have hbdd : BddAbove ((fun s ↦ max 0 (-x s)) '' Set.Icc a t) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hupper s hs
    obtain ⟨s₀, hs₀, hval⟩ := hmem
    exact le_csSup hbdd ⟨s₀, hs₀, hval⟩

private lemma skorokhodRegulator_sub_le_of_le {a b s t M : ℝ} {x : ℝ → ℝ}
    (hbdd : BddBelow (x '' Set.Icc a b)) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hM0 : 0 ≤ M) (hM : ∀ u ∈ Set.Icc s t, x s - x u ≤ M) :
    skorokhodRegulator a x t - skorokhodRegulator a x s ≤ M := by
  have hle : skorokhodRegulator a x t ≤ skorokhodRegulator a x s + M := by
    refine csSup_le (Set.Nonempty.image _ ⟨a, le_rfl, ht.1⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total u s with hus | hsu
    · have hu_s : max 0 (-x u) ≤ skorokhodRegulator a x s :=
        le_csSup (bddAbove_image_max_zero_neg hbdd hs.2) ⟨u, ⟨hu.1, hus⟩, rfl⟩
      exact hu_s.trans (le_add_of_nonneg_right hM0)
    · have hs_s : max 0 (-x s) ≤ skorokhodRegulator a x s :=
        le_csSup (bddAbove_image_max_zero_neg hbdd hs.2) ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
      have hxu : -x u ≤ -x s + M := by linarith [hM u ⟨hsu, hu.2⟩]
      exact max_le (by linarith [le_max_left 0 (-x s)]) (by linarith [le_max_right 0 (-x s)])
  linarith

/-- Every continuous real-valued path on $[a, b]$ is bounded below on $[a, b]$. -/
theorem ContinuousOn.bddBelow_image_Icc {x : ℝ → ℝ} {a b : ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) :
    BddBelow (x '' Set.Icc a b) :=
  isCompact_Icc.bddBelow_image hx

/-- Every $(C, \alpha)$-Hölder real-valued path on $[a, b]$ (including exponent $\alpha = 0$) is
bounded below on $[a, b]$. -/
theorem HolderOnWith.bddBelow_image_Icc {C α : ℝ≥0} {x : ℝ → ℝ} {a b : ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) :
    BddBelow (x '' Set.Icc a b) := by
  rcases Set.eq_empty_or_nonempty (Set.Icc a b) with hemp | ⟨s₀, hs₀⟩
  · simp [hemp]
  · refine ⟨x s₀ - C * (b - a) ^ (α : ℝ), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hdist : dist (x s) (x s₀) ≤ C * dist s s₀ ^ (α : ℝ) := hx.dist_le hs hs₀
    have hle : dist s s₀ ≤ b - a := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hs.1, hs.2, hs₀.1, hs₀.2], by linarith [hs.1, hs.2, hs₀.1, hs₀.2]⟩
    have hrpow : dist s s₀ ^ (α : ℝ) ≤ (b - a) ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hle α.coe_nonneg
    have h1 : |x s - x s₀| ≤ C * (b - a) ^ (α : ℝ) := by
      rw [← Real.dist_eq]
      exact hdist.trans (mul_le_mul_of_nonneg_left hrpow C.coe_nonneg)
    linarith [(abs_le.mp h1).1]

/-- If $x$ is bounded below on $[a, b]$, then the Skorokhod regulator is non-negative at every
$t \in [a, b]$. -/
theorem skorokhodRegulator_nonneg {a b t : ℝ} {x : ℝ → ℝ}
    (hbdd : BddBelow (x '' Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    0 ≤ skorokhodRegulator a x t :=
  (le_max_left 0 (-x a)).trans
    (le_csSup (bddAbove_image_max_zero_neg hbdd ht.2) ⟨a, ⟨le_rfl, ht.1⟩, rfl⟩)

/-- If $x$ is bounded below on $[a, b]$, then $-x_s \le \ell_t$ for all $s \in [a, t]$ and
$t \le b$. -/
theorem neg_le_skorokhodRegulator {a b s t : ℝ} {x : ℝ → ℝ}
    (hbdd : BddBelow (x '' Set.Icc a b)) (hs : s ∈ Set.Icc a t) (ht : t ≤ b) :
    -x s ≤ skorokhodRegulator a x t :=
  (le_max_right 0 (-x s)).trans
    (le_csSup (bddAbove_image_max_zero_neg hbdd ht) ⟨s, hs, rfl⟩)

/-- If $x$ is bounded below on $[a, b]$, then the Skorokhod reflected path is non-negative at every
$t \in [a, b]$. -/
theorem skorokhodReflect_nonneg {a b t : ℝ} {x : ℝ → ℝ}
    (hbdd : BddBelow (x '' Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    0 ≤ skorokhodReflect a x t := by
  have h := neg_le_skorokhodRegulator hbdd ⟨ht.1, le_rfl⟩ ht.2
  rw [skorokhodReflect_def]
  linarith

/-- If $x$ is bounded below on $[a, b]$, then the Skorokhod regulator is monotone non-decreasing on
$[a, b]$. -/
theorem monotoneOn_skorokhodRegulator {a b : ℝ} {x : ℝ → ℝ}
    (hbdd : BddBelow (x '' Set.Icc a b)) :
    MonotoneOn (skorokhodRegulator a x) (Set.Icc a b) := by
  intro s hs t ht hst
  exact csSup_le_csSup (bddAbove_image_max_zero_neg hbdd ht.2)
    (Set.Nonempty.image _ ⟨a, le_rfl, hs.1⟩)
    (Set.image_mono (Set.Icc_subset_Icc_right hst))

/-- Universal minimality of the Skorokhod regulator: for any path $\ell$ on $[a, b]$ with
$\ell_a \ge 0$, $\ell$ monotone non-decreasing on $[a, b]$, and $x_s + \ell_s \ge 0$ for all
$s \in [a, b]$, one has `skorokhodRegulator a x t ≤ ℓ t` for every $t \in [a, b]$. -/
theorem skorokhodRegulator_le_of_nonneg_monotoneOn {a b t : ℝ} {x ℓ : ℝ → ℝ}
    (h0 : 0 ≤ ℓ a) (hmono : MonotoneOn ℓ (Set.Icc a b))
    (hdom : ∀ s ∈ Set.Icc a b, 0 ≤ x s + ℓ s) (ht : t ∈ Set.Icc a b) :
    skorokhodRegulator a x t ≤ ℓ t := by
  refine csSup_le (Set.Nonempty.image _ ⟨a, le_rfl, ht.1⟩) ?_
  rintro _ ⟨s, hs, rfl⟩
  have hsab : s ∈ Set.Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
  have h0s : 0 ≤ ℓ s := h0.trans (hmono ⟨le_rfl, ht.1.trans ht.2⟩ hsab hs.1)
  have hxs : -x s ≤ ℓ s := by linarith [hdom s hsab]
  exact (max_le h0s hxs).trans (hmono hsab ht hs.2)

/-- Universal minimality of the Skorokhod reflected path: for any path $\ell$ on $[a, b]$ with
$\ell_a \ge 0$, $\ell$ monotone non-decreasing on $[a, b]$, and $x_s + \ell_s \ge 0$ for all
$s \in [a, b]$, one has `skorokhodReflect a x t ≤ x t + ℓ t` for every $t \in [a, b]$. -/
theorem skorokhodReflect_le_of_nonneg_monotoneOn {a b t : ℝ} {x ℓ : ℝ → ℝ}
    (h0 : 0 ≤ ℓ a) (hmono : MonotoneOn ℓ (Set.Icc a b))
    (hdom : ∀ s ∈ Set.Icc a b, 0 ≤ x s + ℓ s) (ht : t ∈ Set.Icc a b) :
    skorokhodReflect a x t ≤ x t + ℓ t := by
  rw [skorokhodReflect_def]
  exact add_le_add_right (skorokhodRegulator_le_of_nonneg_monotoneOn h0 hmono hdom ht) (x t)

/-! ### Continuity, Existence, Uniqueness, and Non-Vacuity Witnesses -/

/-- If $x$ is continuous on $[a, b]$, then its Skorokhod regulator is continuous on $[a, b]$. -/
theorem continuousOn_skorokhodRegulator {a b : ℝ} {x : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) :
    ContinuousOn (skorokhodRegulator a x) (Set.Icc a b) := by
  have hbdd : BddBelow (x '' Set.Icc a b) := ContinuousOn.bddBelow_image_Icc hx
  have hmono := monotoneOn_skorokhodRegulator hbdd
  have huc : UniformContinuousOn x (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hx
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hδx⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq] at hst ⊢
  rcases le_total s t with hle | hle
  · have hbound : skorokhodRegulator a x t - skorokhodRegulator a x s ≤ ε / 2 := by
      refine skorokhodRegulator_sub_le_of_le hbdd hs ht (half_pos hε).le ?_
      intro u hu
      have huab : u ∈ Set.Icc a b := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      have hdist : dist s u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.1])]
        linarith [hu.1, hu.2, (abs_lt.mp hst).1]
      have hxu := hδx s hs u huab hdist
      rw [Real.dist_eq] at hxu
      exact (le_abs_self _).trans hxu.le
    rw [abs_of_nonpos (by linarith [hmono hs ht hle])]
    linarith
  · have hbound : skorokhodRegulator a x s - skorokhodRegulator a x t ≤ ε / 2 := by
      refine skorokhodRegulator_sub_le_of_le hbdd ht hs (half_pos hε).le ?_
      intro u hu
      have huab : u ∈ Set.Icc a b := ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩
      have hdist : dist t u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.1])]
        linarith [hu.1, hu.2, (abs_lt.mp hst).2]
      have hxu := hδx t ht u huab hdist
      rw [Real.dist_eq] at hxu
      exact (le_abs_self _).trans hxu.le
    rw [abs_of_nonneg (by linarith [hmono ht hs hle])]
    linarith

/-- If $x$ is continuous on $[a, b]$, then its Skorokhod reflection is continuous on $[a, b]$. -/
theorem continuousOn_skorokhodReflect {a b : ℝ} {x : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) :
    ContinuousOn (skorokhodReflect a x) (Set.Icc a b) :=
  hx.add (continuousOn_skorokhodRegulator hx)

/-- Existence of a solution to the Skorokhod reflection problem: for every continuous path $x$ on
$[a, b]$, the pair `(skorokhodReflect a x, skorokhodRegulator a x)` satisfies
`IsSkorokhodSolutionOn x (skorokhodReflect a x) (skorokhodRegulator a x) a b`. -/
theorem isSkorokhodSolutionOn_skorokhodReflect {a b : ℝ} {x : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) :
    IsSkorokhodSolutionOn x (skorokhodReflect a x) (skorokhodRegulator a x) a b := by
  have hbdd : BddBelow (x '' Set.Icc a b) := ContinuousOn.bddBelow_image_Icc hx
  refine ⟨fun _ _ ↦ rfl, fun _ ht ↦ skorokhodReflect_nonneg hbdd ht, ?_,
    monotoneOn_skorokhodRegulator hbdd, ?_, ?_⟩
  · rw [skorokhodRegulator_self]
    exact le_max_left 0 (-x a)
  · rw [skorokhodReflect_self, skorokhodRegulator_self]
    rcases le_total 0 (x a) with h | h
    · rw [max_eq_left (neg_nonpos.2 h), mul_zero]
    · rw [max_eq_left h, zero_mul]
  · intro s t hs ht hst hpos
    apply le_antisymm
    · have hcont : ContinuousOn (fun u ↦ max 0 (-x u)) (Set.Icc a t) :=
        continuousOn_const.sup (hx.mono (Set.Icc_subset_Icc_right ht.2)).neg
      obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, ht.1⟩ hcont
      have hsup : skorokhodRegulator a x t = max 0 (-x r) :=
        skorokhodRegulator_eq_of_forall_le ht.1 (fun u hu ↦ hmax hu) ⟨r, hr, rfl⟩
      rcases le_or_gt r s with hrs | hsr
      · rw [hsup]
        exact le_csSup (bddAbove_image_max_zero_neg hbdd hs.2) ⟨r, ⟨hr.1, hrs⟩, rfl⟩
      · rcases le_or_gt (-x r) 0 with hxr | hxr
        · rw [hsup, max_eq_left hxr]
          exact skorokhodRegulator_nonneg hbdd hs
        · exfalso
          have hpos_r : 0 < skorokhodReflect a x r := hpos r ⟨hsr.le, hr.2⟩
          have hreg_r_le : skorokhodRegulator a x r ≤ skorokhodRegulator a x t :=
            monotoneOn_skorokhodRegulator hbdd ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2
          rw [hsup, max_eq_right hxr.le] at hreg_r_le
          rw [skorokhodReflect_def] at hpos_r
          linarith
    · exact monotoneOn_skorokhodRegulator hbdd hs ht hst

/-- Uniqueness of the Skorokhod regulator: if $x$ and $\ell$ are continuous on $[a, b]$ and
$(z, \ell)$ solves the Skorokhod problem for $x$ on $[a, b]$, then $\ell$ coincides with
`skorokhodRegulator a x` at every $t \in [a, b]$. -/
theorem IsSkorokhodSolutionOn.eq_skorokhodRegulator {a b t : ℝ} {x z ℓ : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) (hℓ : ContinuousOn ℓ (Set.Icc a b))
    (hsol : IsSkorokhodSolutionOn x z ℓ a b) (ht : t ∈ Set.Icc a b) :
    ℓ t = skorokhodRegulator a x t := by
  rcases hsol with ⟨hz_eq, hz_nonneg, hℓa, hℓ_mono, hza_mul, hflat⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hdom : ∀ s ∈ Set.Icc a b, 0 ≤ x s + ℓ s := fun s hs ↦ by
    rw [← hz_eq s hs]
    exact hz_nonneg s hs
  have hge : skorokhodRegulator a x t ≤ ℓ t :=
    skorokhodRegulator_le_of_nonneg_monotoneOn hℓa hℓ_mono hdom ht
  apply le_antisymm _ hge
  by_contra hlt
  push Not at hlt
  have hbdd : BddBelow (x '' Set.Icc a b) := ContinuousOn.bddBelow_image_Icc hx
  have hreg_nonneg : 0 ≤ skorokhodRegulator a x t := skorokhodRegulator_nonneg hbdd ht
  have hℓt_pos : 0 < ℓ t := hreg_nonneg.trans_lt hlt
  let S : Set ℝ := {s ∈ Set.Icc a t | z s = 0}
  have hhz : ContinuousOn z (Set.Icc a b) :=
    (hx.add hℓ).congr fun u hu ↦ hz_eq u hu
  rcases Set.eq_empty_or_nonempty S with hemp | hne
  · have hpos : ∀ u ∈ Set.Icc a t, 0 < z u := by
      intro u hu
      have huab : u ∈ Set.Icc a b := ⟨hu.1, hu.2.trans ht.2⟩
      have hne0 : z u ≠ 0 := fun hz0 ↦ Set.eq_empty_iff_forall_notMem.mp hemp u ⟨hu, hz0⟩
      exact lt_of_le_of_ne (hz_nonneg u huab) hne0.symm
    have hℓ_eq : ℓ t = ℓ a := hflat ha_mem ht ht.1 hpos
    have hza_pos : 0 < z a := hpos a ⟨le_rfl, ht.1⟩
    have hℓa_zero : ℓ a = 0 := (mul_eq_zero.mp hza_mul).resolve_left hza_pos.ne'
    linarith
  · have hclosed : IsClosed S := by
      have hsub : ContinuousOn z (Set.Icc a t) :=
        hhz.mono (Set.Icc_subset_Icc_right ht.2)
      exact hsub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hbddS : BddAbove S := ⟨t, fun u hu ↦ hu.1.2⟩
    have hs_mem : sSup S ∈ S := hclosed.csSup_mem hne hbddS
    set s₀ := sSup S
    have hs₀_at : s₀ ∈ Set.Icc a t := hs_mem.1
    have hzs₀ : z s₀ = 0 := hs_mem.2
    have hs₀_ab : s₀ ∈ Set.Icc a b := ⟨hs₀_at.1, hs₀_at.2.trans ht.2⟩
    have hℓs₀ : ℓ s₀ = -x s₀ := by linarith [hz_eq s₀ hs₀_ab, hzs₀]
    have hℓs₀_le : ℓ s₀ ≤ skorokhodRegulator a x t := by
      rw [hℓs₀]
      exact neg_le_skorokhodRegulator hbdd hs₀_at ht.2
    have hs₀_lt_t : s₀ < t := by
      refine lt_of_le_of_ne hs₀_at.2 ?_
      intro heq
      rw [heq] at hℓs₀_le
      linarith
    have hcont_s₀ : ContinuousWithinAt ℓ (Set.Icc a b) s₀ := hℓ s₀ hs₀_ab
    rw [Metric.continuousWithinAt_iff] at hcont_s₀
    obtain ⟨δ, hδ, hδℓ⟩ := hcont_s₀ (ℓ t - skorokhodRegulator a x t) (by linarith)
    set s₁ := min t (s₀ + δ / 2)
    have hs₀_lt_s₁ : s₀ < s₁ := lt_min hs₀_lt_t (by linarith)
    have hs₁_le_t : s₁ ≤ t := min_le_left _ _
    have hs₁_ab : s₁ ∈ Set.Icc a b := ⟨hs₀_at.1.trans hs₀_lt_s₁.le, hs₁_le_t.trans ht.2⟩
    have hdist_s₁ : dist s₁ s₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have hle : s₁ ≤ s₀ + δ / 2 := min_le_right _ _
      linarith
    have hℓ_s₁_lt : dist (ℓ s₁) (ℓ s₀) < ℓ t - skorokhodRegulator a x t :=
      hδℓ hs₁_ab hdist_s₁
    have hpos_s₁ : ∀ u ∈ Set.Icc s₁ t, 0 < z u := by
      intro u hu
      have huab : u ∈ Set.Icc a b := ⟨hs₁_ab.1.trans hu.1, hu.2.trans ht.2⟩
      have huat : u ∈ Set.Icc a t := ⟨hs₁_ab.1.trans hu.1, hu.2⟩
      have hne0 : z u ≠ 0 := by
        intro hz0
        have hle_s₀ : u ≤ s₀ := le_csSup hbddS ⟨huat, hz0⟩
        linarith [hu.1]
      exact lt_of_le_of_ne (hz_nonneg u huab) hne0.symm
    have hℓ_eq : ℓ t = ℓ s₁ := hflat hs₁_ab ht hs₁_le_t hpos_s₁
    rw [Real.dist_eq, ← hℓ_eq, abs_of_nonneg (by linarith [hℓ_mono hs₀_ab hs₁_ab hs₀_lt_s₁.le])]
      at hℓ_s₁_lt
    linarith

/-- Uniqueness of the Skorokhod reflected path: if $x$ and $\ell$ are continuous on $[a, b]$ and
$(z, \ell)$ solves the Skorokhod problem for $x$ on $[a, b]$, then $z$ coincides with
`skorokhodReflect a x` at every $t \in [a, b]$. -/
theorem IsSkorokhodSolutionOn.eq_skorokhodReflect {a b t : ℝ} {x z ℓ : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) (hℓ : ContinuousOn ℓ (Set.Icc a b))
    (hsol : IsSkorokhodSolutionOn x z ℓ a b) (ht : t ∈ Set.Icc a b) :
    z t = skorokhodReflect a x t := by
  rw [hsol.1 t ht, hsol.eq_skorokhodRegulator hx hℓ ht, skorokhodReflect_def]

/-- Positive non-vacuity witness: there exist continuous real-valued paths $(x, z, \ell)$ on
$[0, 1]$ with strictly positive boundary regulator satisfying `IsSkorokhodSolutionOn x z ℓ 0 1`. -/
theorem exists_isSkorokhodSolutionOn :
    ∃ x z ℓ : ℝ → ℝ, IsSkorokhodSolutionOn x z ℓ 0 1 ∧ ℓ 1 ≠ 0 := by
  refine ⟨fun t ↦ -t, skorokhodReflect 0 (fun t ↦ -t), skorokhodRegulator 0 (fun t ↦ -t),
    isSkorokhodSolutionOn_skorokhodReflect continuousOn_id.neg, ?_⟩
  have h1 : skorokhodRegulator 0 (fun t ↦ -t) 1 = 1 := by
    refine skorokhodRegulator_eq_of_forall_le zero_le_one (fun s hs ↦ ?_)
      ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    · rw [neg_neg]
      exact max_le zero_le_one hs.2
    · norm_num
  rw [h1]
  exact one_ne_zero

/-- Negative non-tautology witness: adding a superfluous positive constant shift to a non-negative
path violates `IsSkorokhodSolutionOn` on $[0, 1]$. -/
theorem exists_not_isSkorokhodSolutionOn :
    ∃ x z ℓ : ℝ → ℝ, ¬ IsSkorokhodSolutionOn x z ℓ 0 1 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1, ?_⟩
  intro h
  have hmul := h.2.2.2.2.1
  norm_num at hmul

/-! ### Uniform Lipschitz Bounds, Hölder and BV Regularity, Interpolation, and Critical Cusp -/

/-- The Skorokhod regulator is $1$-Lipschitz in the uniform norm over $[a, t]$: if $x$ and $y$ are
bounded below on $[a, b]$, $t \in [a, b]$, and $\lvert x_s - y_s \rvert \le D$ for all
$s \in [a, t]$, then $\lvert \ell_t(x) - \ell_t(y) \rvert \le D$. -/
theorem abs_skorokhodRegulator_sub_le {a b t : ℝ} {x y : ℝ → ℝ} {D : ℝ}
    (hx : BddBelow (x '' Set.Icc a b)) (hy : BddBelow (y '' Set.Icc a b))
    (ht : t ∈ Set.Icc a b) (hxy : ∀ s ∈ Set.Icc a t, |x s - y s| ≤ D) :
    |skorokhodRegulator a x t - skorokhodRegulator a y t| ≤ D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hxy a ⟨le_rfl, ht.1⟩)
  have haux : ∀ u v : ℝ → ℝ, BddBelow (v '' Set.Icc a b) →
      (∀ s ∈ Set.Icc a t, |u s - v s| ≤ D) →
      skorokhodRegulator a u t ≤ skorokhodRegulator a v t + D := by
    intro u v hv huv
    refine csSup_le (Set.Nonempty.image _ ⟨a, le_rfl, ht.1⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hv_s : max 0 (-v s) ≤ skorokhodRegulator a v t :=
      le_csSup (bddAbove_image_max_zero_neg hv ht.2) ⟨s, hs, rfl⟩
    have hdiff : -u s ≤ -v s + D := by linarith [(abs_le.mp (huv s hs)).1]
    exact max_le (by linarith [le_max_left 0 (-v s)]) (by linarith [le_max_right 0 (-v s)])
  rw [abs_sub_le_iff]
  refine ⟨by linarith [haux x y hy hxy], ?_⟩
  have hyx : ∀ s ∈ Set.Icc a t, |y s - x s| ≤ D := fun s hs ↦ by
    rw [abs_sub_comm]
    exact hxy s hs
  linarith [haux y x hx hyx]

/-- The Skorokhod reflection map is $2$-Lipschitz in the uniform norm over $[a, t]$: if $x$ and $y$
are bounded below on $[a, b]$, $t \in [a, b]$, and $\lvert x_s - y_s \rvert \le D$ for all
$s \in [a, t]$, then $\lvert \Gamma(x)_t - \Gamma(y)_t \rvert \le 2 D$. -/
theorem abs_skorokhodReflect_sub_le {a b t : ℝ} {x y : ℝ → ℝ} {D : ℝ}
    (hx : BddBelow (x '' Set.Icc a b)) (hy : BddBelow (y '' Set.Icc a b))
    (ht : t ∈ Set.Icc a b) (hxy : ∀ s ∈ Set.Icc a t, |x s - y s| ≤ D) :
    |skorokhodReflect a x t - skorokhodReflect a y t| ≤ 2 * D := by
  have hreg := abs_skorokhodRegulator_sub_le hx hy ht hxy
  have hxt := hxy t ⟨ht.1, le_rfl⟩
  have heq : skorokhodReflect a x t - skorokhodReflect a y t =
      (x t - y t) + (skorokhodRegulator a x t - skorokhodRegulator a y t) := by
    rw [skorokhodReflect_def, skorokhodReflect_def]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

/-- Sharpness of the uniform Lipschitz constant $2$ for Skorokhod reflection: there exist continuous
paths $x, y$ on $[0, 1]$ with $\sup_{s \in [0, 1]} \lvert x_s - y_s \rvert \le 1$ achieving
$\lvert \Gamma(x)_1 - \Gamma(y)_1 \rvert = 2$. -/
theorem exists_skorokhodReflect_lip_two_sharp :
    ∃ x y : ℝ → ℝ,
      ContinuousOn x (Set.Icc 0 1) ∧
      ContinuousOn y (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |x s - y s| ≤ 1) ∧
      |skorokhodReflect 0 x 1 - skorokhodReflect 0 y 1| = 2 := by
  let x : ℝ → ℝ := fun t ↦ 2 * t - 1
  let y : ℝ → ℝ := fun _ ↦ 0
  refine ⟨x, y, (continuousOn_const.mul continuousOn_id).sub continuousOn_const,
    continuousOn_const, ?_, ?_⟩
  · intro s hs
    dsimp [x, y]
    rw [sub_zero, abs_le]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have hregx : skorokhodRegulator 0 x 1 = 1 := by
      refine skorokhodRegulator_eq_of_forall_le zero_le_one (fun s hs ↦ ?_)
        ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      · exact max_le zero_le_one (by dsimp [x]; linarith [hs.1])
      · dsimp [x]
        norm_num
    have hregy : skorokhodRegulator 0 y 1 = 0 := by
      refine skorokhodRegulator_eq_of_forall_le zero_le_one (fun s _ ↦ ?_)
        ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      · dsimp [y]
        norm_num
      · dsimp [y]
        norm_num
    rw [skorokhodReflect_def, skorokhodReflect_def, hregx, hregy]
    dsimp [x, y]
    norm_num

/-- If $x$ is $(C, \alpha)$-Hölder on $[a, b]$, then its Skorokhod regulator is $(C, \alpha)$-Hölder
on $[a, b]$ with the same constant $C$. -/
theorem HolderOnWith.skorokhodRegulator {C α : ℝ≥0} {a b : ℝ} {x : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) :
    HolderOnWith C α (RoughPath.skorokhodRegulator a x) (Set.Icc a b) := by
  have hbdd : BddBelow (x '' Set.Icc a b) := HolderOnWith.bddBelow_image_Icc hx
  have hstep : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      dist (RoughPath.skorokhodRegulator a x s) (RoughPath.skorokhodRegulator a x t) ≤
        (C : ℝ) * dist s t ^ (α : ℝ) := by
    intro s hs t ht hst
    have hmono := monotoneOn_skorokhodRegulator hbdd hs ht hst
    have hdiff : RoughPath.skorokhodRegulator a x t - RoughPath.skorokhodRegulator a x s ≤
        (C : ℝ) * dist s t ^ (α : ℝ) := by
      refine skorokhodRegulator_sub_le_of_le hbdd hs ht (by positivity) ?_
      intro u hu
      have huab : u ∈ Set.Icc a b := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      have hdist_su : dist s u ≤ dist s t := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hu.1]),
          abs_of_nonpos (by linarith)]
        linarith [hu.2]
      have hxs : dist (x s) (x u) ≤ (C : ℝ) * dist s u ^ (α : ℝ) := hx.dist_le hs huab
      have hrpow : dist s u ^ (α : ℝ) ≤ dist s t ^ (α : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hdist_su α.coe_nonneg
      rw [Real.dist_eq] at hxs
      exact (le_abs_self _).trans (hxs.trans (mul_le_mul_of_nonneg_left hrpow C.coe_nonneg))
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  refine HolderOnWith.of_dist_le fun s hs t ht ↦ ?_
  rcases le_total s t with hst | hts
  · exact hstep s hs t ht hst
  · rw [dist_comm, dist_comm s t]
    exact hstep t ht s hs hts

/-- If $x$ is $(C, \alpha)$-Hölder on $[a, b]$, then its Skorokhod reflection is
$(2 C, \alpha)$-Hölder on $[a, b]$. -/
theorem HolderOnWith.skorokhodReflect {C α : ℝ≥0} {a b : ℝ} {x : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) :
    HolderOnWith (2 * C) α (RoughPath.skorokhodReflect a x) (Set.Icc a b) := by
  have hsum := hx.add (HolderOnWith.skorokhodRegulator hx)
  rwa [← two_mul] at hsum

/-- On a non-empty compact interval $[a, b]$ ($a \le b$), the extended total variation of the
Skorokhod regulator of a path bounded below on $[a, b]$ equals its endpoint increment
`ENNReal.ofReal (skorokhodRegulator a x b - skorokhodRegulator a x a)`. -/
theorem eVariationOn_skorokhodRegulator_Icc {a b : ℝ} {x : ℝ → ℝ}
    (hab : a ≤ b) (hbdd : BddBelow (x '' Set.Icc a b)) :
    eVariationOn (skorokhodRegulator a x) (Set.Icc a b) =
      ENNReal.ofReal (skorokhodRegulator a x b - skorokhodRegulator a x a) := by
  have h := (monotoneOn_skorokhodRegulator hbdd).eVariationOn_eq ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [Set.inter_self] at h

/-- On $[a, b]$ ($a \le b$), the Skorokhod regulator of any path bounded below on $[a, b]$ has
bounded total variation. -/
theorem boundedVariationOn_skorokhodRegulator_Icc {a b : ℝ} {x : ℝ → ℝ}
    (hab : a ≤ b) (hbdd : BddBelow (x '' Set.Icc a b)) :
    BoundedVariationOn (skorokhodRegulator a x) (Set.Icc a b) := by
  rw [BoundedVariationOn, eVariationOn_skorokhodRegulator_Icc hab hbdd]
  exact ENNReal.ofReal_ne_top

/-- Metric Hölder interpolation: if $f : T \to E$ between pseudometric spaces is
$(M, \alpha)$-Hölder
on $S$ with $\alpha > 0$ and has oscillation $\mathrm{dist}(f(s), f(t)) \le K$ on $S$, then for
every $\beta \le \alpha$ the map $f$ is $(K^{1 - \beta/\alpha} M^{\beta/\alpha}, \beta)$-Hölder on
$S$. -/
theorem holderOnWith_of_dist_le_of_holderOnWith {T E : Type*}
    [PseudoMetricSpace T] [PseudoMetricSpace E]
    {K M α β : ℝ≥0} {f : T → E} {S : Set T}
    (hf : HolderOnWith M α f S)
    (hK : ∀ s ∈ S, ∀ t ∈ S, dist (f s) (f t) ≤ K)
    (hα : 0 < α) (hβα : β ≤ α) :
    HolderOnWith (K ^ (1 - (β : ℝ) / (α : ℝ)) * M ^ ((β : ℝ) / (α : ℝ))) β f S := by
  refine HolderOnWith.of_dist_le fun s hs t ht ↦ ?_
  have hα_pos : (0 : ℝ) < α := hα
  have hθ_nonneg : 0 ≤ (β : ℝ) / (α : ℝ) := div_nonneg β.coe_nonneg α.coe_nonneg
  have hθ_le_one : (β : ℝ) / (α : ℝ) ≤ 1 := (div_le_one hα_pos).2 (by exact_mod_cast hβα)
  have h1θ_nonneg : 0 ≤ 1 - (β : ℝ) / (α : ℝ) := sub_nonneg.2 hθ_le_one
  have hd : 0 ≤ dist (f s) (f t) := dist_nonneg
  rcases eq_or_lt_of_le hd with hd0 | hd_pos
  · rw [← hd0]
    positivity
  · have h1 : dist (f s) (f t) ^ (1 - (β : ℝ) / (α : ℝ)) ≤
        (K : ℝ) ^ (1 - (β : ℝ) / (α : ℝ)) :=
      Real.rpow_le_rpow hd (hK s hs t ht) h1θ_nonneg
    have h2 : dist (f s) (f t) ^ ((β : ℝ) / (α : ℝ)) ≤
        ((M : ℝ) * dist s t ^ (α : ℝ)) ^ ((β : ℝ) / (α : ℝ)) :=
      Real.rpow_le_rpow hd (hf.dist_le hs ht) hθ_nonneg
    calc
      dist (f s) (f t)
        = dist (f s) (f t) ^ ((1 - (β : ℝ) / (α : ℝ)) + (β : ℝ) / (α : ℝ)) := by
          rw [sub_add_cancel, Real.rpow_one]
      _ = dist (f s) (f t) ^ (1 - (β : ℝ) / (α : ℝ)) *
          dist (f s) (f t) ^ ((β : ℝ) / (α : ℝ)) :=
          Real.rpow_add hd_pos _ _
      _ ≤ (K : ℝ) ^ (1 - (β : ℝ) / (α : ℝ)) *
          ((M : ℝ) * dist s t ^ (α : ℝ)) ^ ((β : ℝ) / (α : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (K : ℝ) ^ (1 - (β : ℝ) / (α : ℝ)) *
          ((M : ℝ) ^ ((β : ℝ) / (α : ℝ)) * (dist s t ^ (α : ℝ)) ^ ((β : ℝ) / (α : ℝ))) := by
          rw [Real.mul_rpow M.coe_nonneg (Real.rpow_nonneg dist_nonneg _)]
      _ = ((K ^ (1 - (β : ℝ) / (α : ℝ)) * M ^ ((β : ℝ) / (α : ℝ)) : ℝ≥0) : ℝ) *
          dist s t ^ (β : ℝ) := by
          rw [← Real.rpow_mul dist_nonneg, mul_div_cancel₀ _ hα_pos.ne']
          push_cast
          ring

/-- Sub-critical Hölder continuity of the Skorokhod reflection map: if $x$ is $(C_1, \alpha)$-Hölder
and $y$ is $(C_2, \alpha)$-Hölder on $[a, b]$ with $\alpha > 0$, and $\lvert x_s - y_s \rvert \le D$
for all $s \in [a, b]$, then for every $\beta \le \alpha$ the reflected difference
$t \mapsto \Gamma(x)_t - \Gamma(y)_t$ is
$((4 D)^{1 - \beta/\alpha} (2 (C_1 + C_2))^{\beta/\alpha}, \beta)$-Hölder on $[a, b]$. -/
theorem holderOnWith_skorokhodReflect_sub_of_abs_sub_le
    {C₁ C₂ D α β : ℝ≥0} {a b : ℝ} {x y : ℝ → ℝ}
    (hx : HolderOnWith C₁ α x (Set.Icc a b))
    (hy : HolderOnWith C₂ α y (Set.Icc a b))
    (hxy : ∀ s ∈ Set.Icc a b, |x s - y s| ≤ D)
    (hα : 0 < α) (hβα : β ≤ α) :
    HolderOnWith
      ((4 * D) ^ (1 - (β : ℝ) / (α : ℝ)) * (2 * (C₁ + C₂)) ^ ((β : ℝ) / (α : ℝ))) β
      (fun t ↦ skorokhodReflect a x t - skorokhodReflect a y t) (Set.Icc a b) := by
  have hdiff_holder : HolderOnWith (2 * (C₁ + C₂)) α
      (fun t ↦ skorokhodReflect a x t - skorokhodReflect a y t) (Set.Icc a b) := by
    have h := (HolderOnWith.skorokhodReflect hx).sub (HolderOnWith.skorokhodReflect hy)
    rwa [← mul_add] at h
  refine holderOnWith_of_dist_le_of_holderOnWith hdiff_holder (fun s hs t ht ↦ ?_) hα hβα
  have hbddx := HolderOnWith.bddBelow_image_Icc hx
  have hbddy := HolderOnWith.bddBelow_image_Icc hy
  have hs_bound : |skorokhodReflect a x s - skorokhodReflect a y s| ≤ 2 * (D : ℝ) :=
    abs_skorokhodReflect_sub_le hbddx hbddy hs fun u hu ↦
      hxy u ⟨hu.1, hu.2.trans hs.2⟩
  have ht_bound : |skorokhodReflect a x t - skorokhodReflect a y t| ≤ 2 * (D : ℝ) :=
    abs_skorokhodReflect_sub_le hbddx hbddy ht fun u hu ↦
      hxy u ⟨hu.1, hu.2.trans ht.2⟩
  rw [Real.dist_eq]
  have htri : |(skorokhodReflect a x s - skorokhodReflect a y s) -
      (skorokhodReflect a x t - skorokhodReflect a y t)| ≤
      |skorokhodReflect a x s - skorokhodReflect a y s| +
      |skorokhodReflect a x t - skorokhodReflect a y t| := abs_sub _ _
  push_cast
  linarith

/-- Critical $C^\alpha$-discontinuity of Skorokhod reflection: for any $\alpha \in (0, 1]$ and
$\varepsilon \in (0, 1]$, the $(1, \alpha)$-Hölder paths $x_0(t) = -\lvert t \rvert^\alpha$ and
$x_\varepsilon(t) = \varepsilon^\alpha - \lvert t \rvert^\alpha$ differ by the constant shift
$\varepsilon^\alpha$ (hence have zero homogeneous $\alpha$-Hölder seminorm difference and uniform
distance $\varepsilon^\alpha$), yet any $\alpha$-Hölder constant $C$ for their reflected difference
on $[0, 1]$ satisfies $1 \le C$. -/
theorem exists_const_shift_skorokhod_holder_lower_bound {α ε : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x₀ xε : ℝ → ℝ,
      HolderOnWith 1 α x₀ (Set.Icc 0 1) ∧
      HolderOnWith 1 α xε (Set.Icc 0 1) ∧
      (∀ t : ℝ, xε t - x₀ t = (ε : ℝ) ^ (α : ℝ)) ∧
      ∀ C : ℝ≥0,
        HolderOnWith C α
          (fun t ↦ skorokhodReflect 0 xε t - skorokhodReflect 0 x₀ t) (Set.Icc 0 1) →
        1 ≤ C := by
  let x₀ : ℝ → ℝ := fun t ↦ -|t| ^ (α : ℝ)
  let xε : ℝ → ℝ := fun t ↦ (ε : ℝ) ^ (α : ℝ) - |t| ^ (α : ℝ)
  have hcusp : HolderWith 1 α (fun t : ℝ ↦ |t| ^ (α : ℝ)) := by
    simpa only [Real.norm_eq_abs] using
      (TauCeti.holderWith_norm_rpow hα1 : HolderWith 1 α (fun t : ℝ ↦ ‖t‖ ^ (α : ℝ)))
  have hx₀ : HolderOnWith 1 α x₀ (Set.Icc 0 1) := by
    refine HolderOnWith.of_dist_le fun s _ t _ ↦ ?_
    have h := hcusp.dist_le t s
    rw [Real.dist_eq] at h ⊢
    have heq : x₀ s - x₀ t = |t| ^ (α : ℝ) - |s| ^ (α : ℝ) := by dsimp [x₀]; ring
    rw [heq, dist_comm]
    exact h
  have hxε : HolderOnWith 1 α xε (Set.Icc 0 1) := by
    refine HolderOnWith.of_dist_le fun s _ t _ ↦ ?_
    have h := hcusp.dist_le t s
    rw [Real.dist_eq] at h ⊢
    have heq : xε s - xε t = |t| ^ (α : ℝ) - |s| ^ (α : ℝ) := by dsimp [xε]; ring
    rw [heq, dist_comm]
    exact h
  refine ⟨x₀, xε, hx₀, hxε, fun t ↦ by dsimp [x₀, xε]; ring, fun C hC ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hε_mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, by exact_mod_cast hε1⟩
  have hα_pos : (0 : ℝ) < α := hα0
  have hε_pos : (0 : ℝ) < ε := hε0
  have h_zero_rpow : (0 : ℝ) ^ (α : ℝ) = 0 := Real.zero_rpow hα_pos.ne'
  have hreg0_0 : skorokhodRegulator 0 x₀ 0 = 0 := by
    simp [skorokhodRegulator_self, x₀, h_zero_rpow]
  have hregε_0 : skorokhodRegulator 0 xε 0 = 0 := by
    have hnonpos : -xε 0 ≤ 0 := by
      dsimp [xε]
      rw [abs_zero, h_zero_rpow, sub_zero, neg_nonpos]
      positivity
    simp [skorokhodRegulator_self, hnonpos]
  have h_abs_rpow_le : ∀ s ∈ Set.Icc (0 : ℝ) (ε : ℝ), |s| ^ (α : ℝ) ≤ (ε : ℝ) ^ (α : ℝ) := by
    intro s hs
    rw [abs_of_nonneg hs.1]
    exact Real.rpow_le_rpow hs.1 hs.2 α.coe_nonneg
  have hreg0_ε : skorokhodRegulator 0 x₀ ε = (ε : ℝ) ^ (α : ℝ) := by
    refine skorokhodRegulator_eq_of_forall_le ε.coe_nonneg (fun s hs ↦ ?_)
      ⟨ε, ⟨ε.coe_nonneg, le_rfl⟩, ?_⟩
    · dsimp [x₀]
      rw [neg_neg]
      exact max_le (by positivity) (h_abs_rpow_le s hs)
    · dsimp [x₀]
      rw [neg_neg, abs_of_nonneg ε.coe_nonneg, max_eq_right (by positivity)]
  have hregε_ε : skorokhodRegulator 0 xε ε = 0 := by
    refine skorokhodRegulator_eq_of_forall_le ε.coe_nonneg (fun s hs ↦ ?_)
      ⟨ε, ⟨ε.coe_nonneg, le_rfl⟩, ?_⟩
    · have h1 := h_abs_rpow_le s hs
      exact max_le le_rfl (by dsimp [xε]; linarith)
    · dsimp [xε]
      rw [abs_of_nonneg ε.coe_nonneg, sub_self, neg_zero, max_self]
  have hdist := hC.dist_le hε_mem h0_mem
  have hval_ε : skorokhodReflect 0 xε ε - skorokhodReflect 0 x₀ ε = 0 := by
    rw [skorokhodReflect_def, skorokhodReflect_def, hregε_ε, hreg0_ε]
    dsimp [xε, x₀]
    rw [abs_of_nonneg ε.coe_nonneg]
    ring
  have hval_0 : skorokhodReflect 0 xε 0 - skorokhodReflect 0 x₀ 0 = (ε : ℝ) ^ (α : ℝ) := by
    rw [skorokhodReflect_def, skorokhodReflect_def, hregε_0, hreg0_0]
    dsimp [xε, x₀]
    rw [abs_zero, h_zero_rpow]
    ring
  rw [hval_ε, hval_0, Real.dist_eq, zero_sub, abs_neg,
    abs_of_pos (Real.rpow_pos_of_pos hε_pos _), Real.dist_eq, sub_zero,
    abs_of_pos hε_pos] at hdist
  have hrpow_pos : 0 < (ε : ℝ) ^ (α : ℝ) := Real.rpow_pos_of_pos hε_pos _
  have hC_real : (1 : ℝ) ≤ C := le_of_mul_le_mul_right (by linarith) hrpow_pos
  exact_mod_cast hC_real

end RoughPath
