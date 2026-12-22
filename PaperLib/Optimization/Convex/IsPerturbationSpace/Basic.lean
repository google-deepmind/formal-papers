/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous

/-!
# Perturbation Spaces, Strong Minima, and Uniform Epi-Continuity

Foundational definitions and characterizations for perturbed parametric minimization on metric
spaces:

- Proper bounded-below extended-real objectives (`Optimization.IsProperBddBelow`) and preservation
  of properness and lower semicontinuity under bounded continuous real perturbations.
- The `ε`-argmin sublevel sets `Ω_f(ε)` (`Optimization.epsArgmin`), their nonemptiness,
  monotonicity, closedness, and exact `0`-argmin characterization.
- Strong minima (`Optimization.IsStrongMin`), uniqueness, global optimality, and the
  complete-metric-space vanishing-diameter characterization via `Metric.ediam`.
- Closed-ball infimal regularizations `(v)_ε` (`Optimization.ballInfReg`) and uniform
  epi-continuity (`Optimization.IsUniformlyEpiContinuous`).
- Packaging into `BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`
  (`Optimization.bucOf`) and parametric continuity into `BUC(X)`.
- Perturbation spaces (`Optimization.IsPerturbationSpace`) with two-sided Lipschitz evaluation
  control, together with the origin-only cone variant (`Optimization.IsWeakPerturbationSpace`),
  and their equivalence on additive commutative groups.

## Main declarations

- `Optimization.IsProperBddBelow`, `Optimization.isProperBddBelow_def`,
  `Optimization.isProperBddBelow_iff`, `Optimization.IsProperBddBelow.nonempty`,
  `Optimization.IsProperBddBelow.ne_bot`, `Optimization.IsProperBddBelow.iInf_ne_top`,
  `Optimization.IsProperBddBelow.iInf_ne_bot`, `Optimization.IsProperBddBelow.coe_toReal_iInf`,
  `Optimization.IsProperBddBelow.exists_lt_iInf_add`,
  `Optimization.IsProperBddBelow.add_bounded`, `Optimization.isProperBddBelow_const_zero`,
  `Optimization.lowerSemicontinuous_add_coe`
- `Optimization.epsArgmin`, `Optimization.epsArgmin_def`, `Optimization.mem_epsArgmin_iff`,
  `Optimization.epsArgmin_nonempty`, `Optimization.epsArgmin_mono`,
  `Optimization.isClosed_epsArgmin`, `Optimization.mem_epsArgmin_zero_iff`
- `Optimization.IsStrongMin`, `Optimization.isStrongMin_def`, `Optimization.isStrongMin_iff`,
  `Optimization.IsStrongMin.eq_iInf`, `Optimization.IsStrongMin.le`,
  `Optimization.IsStrongMin.isMin`, `Optimization.IsStrongMin.unique`,
  `Optimization.IsStrongMin.mem_epsArgmin`, `Optimization.ediam_le_of_subset_closedBall`,
  `Optimization.IsStrongMin.forall_subset_closedBall`,
  `Optimization.tendsto_ediam_epsArgmin_iff`,
  `Optimization.exists_isStrongMin_iff_forall_ediam_lt`,
  `Optimization.exists_isStrongMin_iff_tendsto_ediam`
- `Optimization.ballInfReg`, `Optimization.ballInfReg_def`,
  `Optimization.ballInfReg_le_of_mem_closedBall`, `Optimization.ballInfReg_le_self`,
  `Optimization.ballInfReg_anti`, `Optimization.iInf_le_ballInfReg`,
  `Optimization.le_ballInfReg_iff`
- `Optimization.IsUniformlyEpiContinuous`, `Optimization.isUniformlyEpiContinuous_def`,
  `Optimization.isUniformlyEpiContinuous_iff`, `Optimization.IsUniformlyEpiContinuous.cond1`,
  `Optimization.IsUniformlyEpiContinuous.cond2`, `Optimization.isUniformlyEpiContinuous_const`
- `Optimization.bucOf`, `Optimization.bucOf_def`, `Optimization.bucOf_coe_apply`,
  `Optimization.continuous_bucOf_iff`
- `Optimization.IsPerturbationSpace`, `Optimization.IsWeakPerturbationSpace`,
  `Optimization.IsPerturbationSpace.toWeak`,
  `Optimization.IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup`,
  `Optimization.isWeakPerturbationSpace_iff_isPerturbationSpace`,
  `Optimization.IsPerturbationSpace.toBUC`, `Optimization.IsPerturbationSpace.toBUC_coe_apply`,
  `Optimization.IsPerturbationSpace.continuous_toBUC`,
  `Optimization.IsWeakPerturbationSpace.toBUC`,
  `Optimization.IsWeakPerturbationSpace.toBUC_coe_apply`,
  `Optimization.IsWeakPerturbationSpace.continuous_toBUC`

## References

* Hristina Topalova, Nadia Zlateva, *Generic continuity of the perturbed minima of certain
  parametric optimization problems*, arXiv:2410.09526 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Optimization

/-! ### 1. Proper Bounded-Below Extended-Real Objectives -/

section ProperBddBelow

variable {X : Type*}

/-- An extended-real objective `f : X → EReal` is proper and bounded below if it attains a value
strictly below `⊤` and admits a uniform real lower bound `c ≤ f x`. -/
def IsProperBddBelow (f : X → EReal) : Prop :=
  (∃ x, f x ≠ ⊤) ∧ ∃ c : ℝ, ∀ x, (c : EReal) ≤ f x

/-- Unfolding characterization of `IsProperBddBelow`. -/
theorem isProperBddBelow_def (f : X → EReal) :
    IsProperBddBelow f ↔ (∃ x, f x ≠ ⊤) ∧ ∃ c : ℝ, ∀ x, (c : EReal) ≤ f x :=
  Iff.rfl

/-- Unfolding equivalence for `IsProperBddBelow`. -/
theorem isProperBddBelow_iff {f : X → EReal} :
    IsProperBddBelow f ↔ (∃ x, f x ≠ ⊤) ∧ ∃ c : ℝ, ∀ x, (c : EReal) ≤ f x :=
  Iff.rfl

/-- The domain of a proper bounded-below objective is nonempty. -/
theorem IsProperBddBelow.nonempty {f : X → EReal} (hf : IsProperBddBelow f) : Nonempty X :=
  let ⟨x, _⟩ := hf.1
  ⟨x⟩

/-- A proper bounded-below objective never takes the value `⊥`. -/
theorem IsProperBddBelow.ne_bot {f : X → EReal} (hf : IsProperBddBelow f) (x : X) :
    f x ≠ ⊥ := by
  obtain ⟨c, hc⟩ := hf.2
  exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe c) (hc x))

/-- The global infimum of a proper bounded-below objective is strictly below `⊤`. -/
theorem IsProperBddBelow.iInf_ne_top {f : X → EReal} (hf : IsProperBddBelow f) :
    (⨅ x, f x) ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hf.1
  exact ne_top_of_le_ne_top hx (iInf_le f x)

/-- The global infimum of a proper bounded-below objective is strictly above `⊥`. -/
theorem IsProperBddBelow.iInf_ne_bot {f : X → EReal} (hf : IsProperBddBelow f) :
    (⨅ x, f x) ≠ ⊥ := by
  obtain ⟨c, hc⟩ := hf.2
  exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe c) (le_iInf hc))

/-- The global infimum of a proper bounded-below objective equals the coercion of its `toReal`. -/
theorem IsProperBddBelow.coe_toReal_iInf {f : X → EReal} (hf : IsProperBddBelow f) :
    (((⨅ x, f x).toReal : ℝ) : EReal) = ⨅ x, f x :=
  EReal.coe_toReal hf.iInf_ne_top hf.iInf_ne_bot

/-- For any `ε > 0`, a proper bounded-below objective admits a point strictly within `ε` of its
global infimum. -/
theorem IsProperBddBelow.exists_lt_iInf_add {f : X → EReal} (hf : IsProperBddBelow f)
    {ε : ℝ} (hε : 0 < ε) : ∃ x, f x < (⨅ y, f y) + (ε : EReal) := by
  have hlt : (⨅ y, f y) < (⨅ y, f y) + (ε : EReal) := by
    rw [← hf.coe_toReal_iInf, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  exact iInf_lt_iff.mp hlt

/-- Adding a uniformly bounded real-valued function preserves `IsProperBddBelow`. -/
theorem IsProperBddBelow.add_bounded {f : X → EReal} {g : X → ℝ}
    (hf : IsProperBddBelow f) (hg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    IsProperBddBelow (fun x ↦ f x + (g x : EReal)) := by
  obtain ⟨⟨x₀, hx₀⟩, ⟨c, hc⟩⟩ := hf
  obtain ⟨C, hC⟩ := hg
  refine ⟨⟨x₀, ?_⟩, ⟨c - |C|, fun x ↦ ?_⟩⟩
  · exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)
  · have hgx : -|C| ≤ g x := by
      have habs : |g x| ≤ |C| := (hC x).trans (le_abs_self C)
      exact neg_le_of_abs_le habs
    calc
      ((c - |C| : ℝ) : EReal) = (c : EReal) + ((-|C| : ℝ) : EReal) := by
        rw [sub_eq_add_neg, EReal.coe_add]
      _ ≤ f x + (g x : EReal) := add_le_add (hc x) (EReal.coe_le_coe_iff.mpr hgx)

/-- The constant zero extended-real objective on a nonempty type is proper and bounded below. -/
theorem isProperBddBelow_const_zero [Nonempty X] :
    IsProperBddBelow (fun _ : X ↦ (0 : EReal)) :=
  ⟨⟨Classical.arbitrary X, EReal.zero_ne_top⟩, ⟨0, fun _ ↦ le_rfl⟩⟩

/-- Adding the coercion of a continuous real-valued function to a lower semicontinuous
extended-real function preserves lower semicontinuity. -/
theorem lowerSemicontinuous_add_coe [TopologicalSpace X] {f : X → EReal} {g : X → ℝ}
    (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) := by
  intro x y hy
  dsimp only at hy
  obtain ⟨c, hyc, hcf⟩ := EReal.lt_iff_exists_real_btwn.mp hy
  obtain ⟨d, hcd_ereal, hdf⟩ := EReal.lt_iff_exists_real_btwn.mp hcf
  have hcd : c < d := EReal.coe_lt_coe_iff.mp hcd_ereal
  let ε : ℝ := (d - c) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hfx : ((d - g x - ε : ℝ) : EReal) < f x := by
    cases hval : f x with
    | bot =>
      rw [hval, EReal.bot_add] at hdf
      exact absurd hdf not_lt_bot
    | coe r =>
      rw [hval, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hdf
      rw [EReal.coe_lt_coe_iff]
      linarith
    | top => exact EReal.coe_lt_top _
  have h_ev_f : ∀ᶠ z in 𝓝 x, ((d - g x - ε : ℝ) : EReal) < f z := hf x _ hfx
  have h_ev_g : ∀ᶠ z in 𝓝 x, g x - ε < g z :=
    hg.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [h_ev_f, h_ev_g] with z hfz hgz
  have hsum : (c : EReal) ≤ f z + (g z : EReal) :=
    calc
      (c : EReal) = ((d - g x - ε + (g x - ε) : ℝ) : EReal) := by
        congr 1
        dsimp [ε]
        ring
      _ = ((d - g x - ε : ℝ) : EReal) + ((g x - ε : ℝ) : EReal) := EReal.coe_add _ _
      _ ≤ f z + (g z : EReal) := add_le_add hfz.le (EReal.coe_le_coe_iff.mpr hgz.le)
  exact hyc.trans_le hsum

end ProperBddBelow

/-! ### 2. `ε`-Argmin Sublevel Sets `Ω_f(ε)` -/

section EpsArgmin

variable {X : Type*}

/-- The `ε`-argmin sublevel set `Ω_f(ε) = {x ∈ X | f x ≤ (⨅ y, f y) + ε}` of `f : X → EReal`. -/
def epsArgmin (f : X → EReal) (ε : ℝ) : Set X :=
  {x | f x ≤ (⨅ y, f y) + (ε : EReal)}

/-- Unfolding characterization of `epsArgmin`. -/
theorem epsArgmin_def (f : X → EReal) (ε : ℝ) :
    epsArgmin f ε = {x | f x ≤ (⨅ y, f y) + (ε : EReal)} := by
  rfl

@[simp, grind =]
theorem mem_epsArgmin_iff {f : X → EReal} {ε : ℝ} {x : X} :
    x ∈ epsArgmin f ε ↔ f x ≤ (⨅ y, f y) + (ε : EReal) := by
  rfl

/-- For a proper bounded-below objective and `ε > 0`, the `ε`-argmin set is nonempty. -/
theorem epsArgmin_nonempty {f : X → EReal} (hf : IsProperBddBelow f) {ε : ℝ} (hε : 0 < ε) :
    (epsArgmin f ε).Nonempty := by
  obtain ⟨x, hx⟩ := hf.exists_lt_iInf_add hε
  exact ⟨x, hx.le⟩

/-- Monotonicity of `epsArgmin` in the tolerance `ε`. -/
theorem epsArgmin_mono {f : X → EReal} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    epsArgmin f ε₁ ⊆ epsArgmin f ε₂ := by
  intro x hx
  rw [mem_epsArgmin_iff] at hx ⊢
  exact hx.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hε))

/-- Every `ε`-argmin set of a lower semicontinuous objective is closed. -/
theorem isClosed_epsArgmin [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) (ε : ℝ) :
    IsClosed (epsArgmin f ε) :=
  hf.isClosed_preimage ((⨅ y, f y) + (ε : EReal))

/-- Membership in `epsArgmin f 0` is equivalent to attaining the global infimum of `f`. -/
theorem mem_epsArgmin_zero_iff {f : X → EReal} {x : X} :
    x ∈ epsArgmin f 0 ↔ f x = ⨅ y, f y := by
  simp only [mem_epsArgmin_iff, EReal.coe_zero, add_zero]
  exact ⟨fun h ↦ le_antisymm h (iInf_le f x), fun h ↦ h.le⟩

end EpsArgmin

/-! ### 3. Strong Minima and Vanishing-Diameter Characterization -/

section StrongMin

/-- For every nonempty domain `X`, every `f : X → EReal` admits a minimizing sequence. -/
private lemma exists_minimizing_seq {X : Type*} [Nonempty X] (f : X → EReal) :
    ∃ u : ℕ → X, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x)) := by
  generalize hv : (⨅ x, f x) = v
  induction v with
  | bot =>
    have hex : ∀ n : ℕ, ∃ x : X, f x < ((-n : ℝ) : EReal) := by
      intro n
      have hlt : (⨅ x, f x) < ((-n : ℝ) : EReal) := hv ▸ EReal.bot_lt_coe (-n)
      exact iInf_lt_iff.mp hlt
    choose u hu using hex
    refine ⟨u, EReal.tendsto_nhds_bot_iff_real.mpr fun c ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (-c)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hcn : ((-n : ℝ) : EReal) ≤ (c : EReal) := by
      rw [EReal.coe_le_coe_iff]
      have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    exact (hu n).trans_le hcn
  | coe r =>
    have hex : ∀ n : ℕ, ∃ x : X, f x < ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      intro n
      have hlt : (⨅ x, f x) < ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
        rw [hv, EReal.coe_lt_coe_iff]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact iInf_lt_iff.mp hlt
    choose u hu using hex
    refine ⟨u, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ hv ▸ iInf_le f (u n)) (fun n ↦ (hu n).le)⟩
    have hreal : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hreal
    exact (continuous_coe_real_ereal.tendsto r).comp hreal
  | top =>
    refine ⟨fun _ ↦ Classical.arbitrary X, ?_⟩
    have hall : ∀ x, f x = ⊤ := fun x ↦ top_unique (hv ▸ iInf_le f x)
    simp [hall]

private lemma tendsto_add_one_div_ereal (v : EReal) :
    Tendsto (fun n : ℕ ↦ v + ((1 / ((n : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 v) := by
  induction v with
  | bot => simp
  | coe r =>
    have hreal : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hreal
    have hcomp := (continuous_coe_real_ereal.tendsto r).comp hreal
    exact hcomp.congr fun n ↦ EReal.coe_add r (1 / ((n : ℝ) + 1))
  | top => simp

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- A point `x₀ : X` is a strong minimum of `f : X → EReal` if every minimizing sequence
`u : ℕ → X` (satisfying `f (u n) → ⨅ x, f x`) converges to `x₀`. Attainment `f x₀ = ⨅ x, f x`
is not part of the definition itself; it follows under `LowerSemicontinuous f` (see
`IsStrongMin.eq_iInf`). -/
def IsStrongMin (f : X → EReal) (x₀ : X) : Prop :=
  ∀ u : ℕ → X, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x)) → Tendsto u atTop (𝓝 x₀)

/-- Unfolding characterization of `IsStrongMin`. -/
theorem isStrongMin_def (f : X → EReal) (x₀ : X) :
    IsStrongMin f x₀ ↔
      ∀ u : ℕ → X, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x)) → Tendsto u atTop (𝓝 x₀) :=
  Iff.rfl

/-- Unfolding equivalence for `IsStrongMin`. -/
theorem isStrongMin_iff {f : X → EReal} {x₀ : X} :
    IsStrongMin f x₀ ↔
      ∀ u : ℕ → X, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x)) → Tendsto u atTop (𝓝 x₀) :=
  Iff.rfl

/-- A strong minimum of a lower semicontinuous objective attains the global infimum. -/
theorem IsStrongMin.eq_iInf {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀)
    (hlsc : LowerSemicontinuous f) : f x₀ = ⨅ x, f x := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨u, hu⟩ := exists_minimizing_seq f
  have hux : Tendsto u atTop (𝓝 x₀) := h u hu
  refine le_antisymm ?_ (iInf_le f x₀)
  by_contra! hlt
  obtain ⟨c, hvc, hcx⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have h_ev_lt : ∀ᶠ n in atTop, f (u n) < (c : EReal) :=
    hu.eventually (Iio_mem_nhds hvc)
  have h_ev_gt : ∀ᶠ n in atTop, (c : EReal) < f (u n) :=
    hux.eventually (hlsc.lowerSemicontinuousAt x₀ (c : EReal) hcx)
  obtain ⟨n, hn₁, hn₂⟩ := (h_ev_lt.and h_ev_gt).exists
  exact lt_irrefl _ (hn₁.trans hn₂)

/-- A strong minimum of a lower semicontinuous objective is less than or equal to every value of
`f`. -/
theorem IsStrongMin.le {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀)
    (hlsc : LowerSemicontinuous f) (x : X) : f x₀ ≤ f x :=
  (h.eq_iInf hlsc).trans_le (iInf_le f x)

/-- A strong minimum of a lower semicontinuous objective is a global minimizer on `Set.univ`. -/
theorem IsStrongMin.isMin {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀)
    (hlsc : LowerSemicontinuous f) : IsMinOn f univ x₀ :=
  fun x _ ↦ h.le hlsc x

/-- Uniqueness of the strong minimum in a `T2Space`. -/
theorem IsStrongMin.unique [T2Space X] {f : X → EReal} {x₁ x₂ : X}
    (h₁ : IsStrongMin f x₁) (h₂ : IsStrongMin f x₂) : x₁ = x₂ := by
  have : Nonempty X := ⟨x₁⟩
  obtain ⟨u, hu⟩ := exists_minimizing_seq f
  exact tendsto_nhds_unique (h₁ u hu) (h₂ u hu)

/-- A strong minimum of a lower semicontinuous objective belongs to `epsArgmin f ε` for every
`0 ≤ ε`. -/
theorem IsStrongMin.mem_epsArgmin {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀)
    (hlsc : LowerSemicontinuous f) {ε : ℝ} (hε : 0 ≤ ε) : x₀ ∈ epsArgmin f ε := by
  rw [mem_epsArgmin_iff, h.eq_iInf hlsc]
  have h0 : (0 : EReal) ≤ (ε : EReal) := EReal.coe_nonneg.mpr hε
  exact le_add_of_nonneg_right h0

end Topological

section Metric

/-- Extended diameter bound for subsets of a closed metric ball of radius `r ≥ 0`. -/
theorem ediam_le_of_subset_closedBall {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {x : X} {r : ℝ} (hs : s ⊆ Metric.closedBall x r) (hr : 0 ≤ r) :
    Metric.ediam s ≤ ENNReal.ofReal (2 * r) := by
  refine Metric.ediam_le fun a ha b hb ↦ ?_
  have hax : edist a x ≤ ENNReal.ofReal r := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hs ha)
  have hbx : edist b x ≤ ENNReal.ofReal r := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hs hb)
  calc
    edist a b ≤ edist a x + edist b x := edist_triangle_right a b x
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hax hbx
    _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr hr, two_mul]

/-- If `x₀` is a strong minimum of `f`, then for every `r > 0` there exists `ε > 0` such that
`epsArgmin f ε ⊆ Metric.closedBall x₀ r`. -/
theorem IsStrongMin.forall_subset_closedBall {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀) :
    ∀ r > 0, ∃ ε > 0, epsArgmin f ε ⊆ Metric.closedBall x₀ r := by
  intro r hr
  by_contra! hnot
  have hex : ∀ n : ℕ, ∃ y : X,
      y ∈ epsArgmin f (1 / ((n : ℝ) + 1)) ∧ y ∉ Metric.closedBall x₀ r := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact not_subset.mp (hnot (1 / ((n : ℝ) + 1)) hpos)
  choose u hu_mem hu_out using hex
  have hmin : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_add_one_div_ereal (⨅ x, f x))
      (fun n ↦ iInf_le f (u n))
      (fun n ↦ mem_epsArgmin_iff.mp (hu_mem n))
  have hconv : Tendsto u atTop (𝓝 x₀) := h u hmin
  have hev : ∀ᶠ n in atTop, u n ∈ Metric.ball x₀ r :=
    hconv.eventually (Metric.ball_mem_nhds x₀ hr)
  obtain ⟨n, hn⟩ := hev.exists
  exact hu_out n (Metric.ball_subset_closedBall hn)

/-- Equivalence between right-continuity of `Metric.ediam (epsArgmin f ε) → 0` as `ε → 0⁺` and
existence of arbitrarily small-ediameter `ε`-argmin sets. -/
theorem tendsto_ediam_epsArgmin_iff {X : Type*} [PseudoMetricSpace X] (f : X → EReal) :
    Tendsto (fun ε : ℝ ↦ Metric.ediam (epsArgmin f ε)) (𝓝[>] 0) (𝓝 0) ↔
      ∀ r > 0, ∃ ε > 0, Metric.ediam (epsArgmin f ε) < ENNReal.ofReal r := by
  constructor
  · intro ht r hr
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Metric.ediam (epsArgmin f ε) < ENNReal.ofReal r :=
      ht.eventually (Iio_mem_nhds hpos)
    obtain ⟨ε, hε_lt, hε_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε_pos, hε_lt⟩
  · intro hall
    rw [ENNReal.tendsto_nhds_zero]
    intro a ha
    have hex_r : ∃ r > (0 : ℝ), ENNReal.ofReal r ≤ a := by
      by_cases hatop : a = ⊤
      · exact ⟨1, one_pos, hatop ▸ le_top⟩
      · refine ⟨a.toReal, ENNReal.toReal_pos ha.ne' hatop, ?_⟩
        rw [ENNReal.ofReal_toReal hatop]
    obtain ⟨r, hr, hra⟩ := hex_r
    obtain ⟨ε₀, hε₀, hdiam⟩ := hall r hr
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (Metric.ediam_mono (epsArgmin_mono hε.2.le)).trans (hdiam.le.trans hra)

/-- Complete-metric-space characterization of the existence of a strong minimum by arbitrarily
small extended diameters of `epsArgmin f ε`. -/
theorem exists_isStrongMin_iff_forall_ediam_lt {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} (hf : IsProperBddBelow f) :
    (∃ x₀, IsStrongMin f x₀) ↔
      ∀ r > 0, ∃ ε > 0, Metric.ediam (epsArgmin f ε) < ENNReal.ofReal r := by
  constructor
  · rintro ⟨x₀, hx₀⟩ r hr
    have hr3 : (0 : ℝ) < r / 3 := by positivity
    obtain ⟨ε, hε, hsub⟩ := hx₀.forall_subset_closedBall (r / 3) hr3
    refine ⟨ε, hε, (ediam_le_of_subset_closedBall hsub hr3.le).trans_lt ?_⟩
    exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr (by linarith)
  · intro hdiam
    have : Nonempty X := hf.nonempty
    obtain ⟨v, hv⟩ := exists_minimizing_seq f
    have hv_mem : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, v n ∈ epsArgmin f ε := by
      intro ε hε
      have hlt : (⨅ y, f y) < (⨅ y, f y) + (ε : EReal) := by
        rw [← hf.coe_toReal_iInf, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
      filter_upwards [hv.eventually (Iio_mem_nhds hlt)] with n hn
      exact hn.le
    have hcauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro r hr
      obtain ⟨ε, hε, hd⟩ := hdiam r hr
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hv_mem hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hed : edist (v m) (v n) < ENNReal.ofReal r :=
        (Metric.edist_le_ediam_of_mem (hN m hm) (hN n hn)).trans_lt hd
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hed
      exact hed
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨x₀, fun u hu ↦ Metric.tendsto_atTop.mpr fun r hr ↦ ?_⟩
    have hr2 : (0 : ℝ) < r / 2 := by positivity
    obtain ⟨ε, hε, hd⟩ := hdiam (r / 2) hr2
    have hlt_inf : (⨅ y, f y) < (⨅ y, f y) + (ε : EReal) := by
      rw [← hf.coe_toReal_iInf, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    have hu_ev : ∀ᶠ n in atTop, u n ∈ epsArgmin f ε :=
      (hu.eventually (Iio_mem_nhds hlt_inf)).mono fun _ hn ↦ hn.le
    have hv_ball : ∀ᶠ n in atTop, dist (v n) x₀ < r / 2 :=
      hx₀.eventually (Metric.ball_mem_nhds x₀ hr2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hu_ev.and (hv_mem hε)).and hv_ball)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨hun, hvn⟩, hvnx⟩ := hN n hn
    have huv : dist (u n) (v n) < r / 2 := by
      have hed := (Metric.edist_le_ediam_of_mem hun hvn).trans_lt hd
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr2] at hed
    calc
      dist (u n) x₀ ≤ dist (u n) (v n) + dist (v n) x₀ := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add huv hvnx
      _ = r := add_halves r

/-- Complete-metric-space characterization of the existence of a strong minimum by convergence of
`Metric.ediam (epsArgmin f ε) → 0` as `ε → 0⁺`. -/
theorem exists_isStrongMin_iff_tendsto_ediam {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} (hf : IsProperBddBelow f) :
    (∃ x₀, IsStrongMin f x₀) ↔
      Tendsto (fun ε : ℝ ↦ Metric.ediam (epsArgmin f ε)) (𝓝[>] 0) (𝓝 0) :=
  (exists_isStrongMin_iff_forall_ediam_lt hf).trans (tendsto_ediam_epsArgmin_iff f).symm

end Metric

end StrongMin

/-! ### 4. Closed-Ball Infimal Regularization `(v)_ε` -/

section BallInfReg

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed-ball infimal regularization `(v)_ε(x) = ⨅ y ∈ Metric.closedBall x ε, v y`. -/
noncomputable def ballInfReg (v : X → EReal) (ε : ℝ) (x : X) : EReal :=
  ⨅ y ∈ Metric.closedBall x ε, v y

/-- Unfolding characterization of `ballInfReg`. -/
theorem ballInfReg_def (v : X → EReal) (ε : ℝ) (x : X) :
    ballInfReg v ε x = ⨅ y ∈ Metric.closedBall x ε, v y := by
  rfl

/-- Every value of `v` on `Metric.closedBall x ε` bounds `ballInfReg v ε x` from above. -/
theorem ballInfReg_le_of_mem_closedBall {v : X → EReal} {ε : ℝ} {x y : X}
    (hy : y ∈ Metric.closedBall x ε) :
    ballInfReg v ε x ≤ v y :=
  biInf_le v hy

/-- For `0 ≤ ε`, the closed-ball regularization is bounded above by `v x`. -/
theorem ballInfReg_le_self {v : X → EReal} {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    ballInfReg v ε x ≤ v x :=
  ballInfReg_le_of_mem_closedBall (Metric.mem_closedBall_self hε)

/-- Antitonicity of `ballInfReg v ε x` in the radius `ε`. -/
theorem ballInfReg_anti {v : X → EReal} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    ballInfReg v ε₂ x ≤ ballInfReg v ε₁ x :=
  biInf_mono (Metric.closedBall_subset_closedBall hε)

/-- The global infimum of `v` bounds `ballInfReg v ε x` from below. -/
theorem iInf_le_ballInfReg (v : X → EReal) (ε : ℝ) (x : X) :
    (⨅ y, v y) ≤ ballInfReg v ε x :=
  le_iInf₂ fun y _ ↦ iInf_le v y

@[simp, grind =]
theorem le_ballInfReg_iff {v : X → EReal} {ε : ℝ} {x : X} {a : EReal} :
    a ≤ ballInfReg v ε x ↔ ∀ y ∈ Metric.closedBall x ε, a ≤ v y :=
  le_iInf₂_iff

end BallInfReg

/-! ### 5. Uniform Epi-Continuity -/

section UniformEpiContinuity

variable {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X]

/-- Uniform epi-continuity of a parametric family `f : P → X → EReal`, combining pointwise
approximate recovery with a uniform regularized lower bound across `X`. -/
def IsUniformlyEpiContinuous (f : P → X → EReal) : Prop :=
  (∀ p : P, ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
    ∃ xq ∈ Metric.closedBall x ε, f q xq ≤ f p x + (ε : EReal)) ∧
  (∀ p : P, ∀ ε > 0, ∃ δ > 0, ∀ x : X, ∀ q ∈ Metric.closedBall p δ,
    ballInfReg (f p) ε x - (ε : EReal) ≤ f q x)

/-- Unfolding characterization of `IsUniformlyEpiContinuous`. -/
theorem isUniformlyEpiContinuous_def (f : P → X → EReal) :
    IsUniformlyEpiContinuous f ↔
      (∀ p : P, ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
        ∃ xq ∈ Metric.closedBall x ε, f q xq ≤ f p x + (ε : EReal)) ∧
      (∀ p : P, ∀ ε > 0, ∃ δ > 0, ∀ x : X, ∀ q ∈ Metric.closedBall p δ,
        ballInfReg (f p) ε x - (ε : EReal) ≤ f q x) :=
  Iff.rfl

/-- Unfolding equivalence for `IsUniformlyEpiContinuous`. -/
theorem isUniformlyEpiContinuous_iff {f : P → X → EReal} :
    IsUniformlyEpiContinuous f ↔
      (∀ p : P, ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
        ∃ xq ∈ Metric.closedBall x ε, f q xq ≤ f p x + (ε : EReal)) ∧
      (∀ p : P, ∀ ε > 0, ∃ δ > 0, ∀ x : X, ∀ q ∈ Metric.closedBall p δ,
        ballInfReg (f p) ε x - (ε : EReal) ≤ f q x) :=
  Iff.rfl

/-- First condition (approximate recovery) of `IsUniformlyEpiContinuous`. -/
theorem IsUniformlyEpiContinuous.cond1 {f : P → X → EReal} (hf : IsUniformlyEpiContinuous f)
    (p : P) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
      ∃ xq ∈ Metric.closedBall x ε, f q xq ≤ f p x + (ε : EReal) :=
  hf.1 p x ε hε

/-- Second condition (uniform regularized lower bound) of `IsUniformlyEpiContinuous`. -/
theorem IsUniformlyEpiContinuous.cond2 {f : P → X → EReal} (hf : IsUniformlyEpiContinuous f)
    (p : P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : X, ∀ q ∈ Metric.closedBall p δ,
      ballInfReg (f p) ε x - (ε : EReal) ≤ f q x :=
  hf.2 p ε hε

/-- Any parameter-independent family `fun _ x ↦ f₀ x` is uniformly epi-continuous. -/
theorem isUniformlyEpiContinuous_const (f₀ : X → EReal) :
    IsUniformlyEpiContinuous (fun _ : P ↦ f₀) := by
  refine ⟨fun _ x ε hε ↦ ⟨1, one_pos, fun _ _ ↦ ⟨x, Metric.mem_closedBall_self hε.le, ?_⟩⟩,
    fun _ ε hε ↦ ⟨1, one_pos, fun x _ _ ↦ ?_⟩⟩
  · exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr hε.le)
  · have hle : ballInfReg f₀ ε x ≤ f₀ x := ballInfReg_le_self hε.le x
    cases hval : ballInfReg f₀ ε x with
    | bot => simp
    | coe r =>
      rw [hval] at hle
      rw [← EReal.coe_sub]
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hle
    | top =>
      rw [hval] at hle
      exact le_top.trans hle

end UniformEpiContinuity

/-! ### 6. Bounded Uniformly Continuous Functions `BUC(X)` -/

section BUC

/-- Construct an element of `BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ` from a
uniformly continuous real-valued function `g : X → ℝ` admitting a uniform bound. -/
noncomputable def bucOf {X : Type*} [UniformSpace X] (g : X → ℝ)
    (huc : UniformContinuous g) (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup g huc.continuous hbdd.choose hbdd.choose_spec,
    (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr huc⟩

/-- Unfolding characterization of `bucOf`. -/
theorem bucOf_def {X : Type*} [UniformSpace X] (g : X → ℝ)
    (huc : UniformContinuous g) (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    bucOf g huc hbdd =
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup g huc.continuous hbdd.choose
        hbdd.choose_spec,
        (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr huc⟩ := by
  rfl

@[simp, grind =]
theorem bucOf_coe_apply {X : Type*} [UniformSpace X] (g : X → ℝ)
    (huc : UniformContinuous g) (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (x : X) :
    ((bucOf g huc hbdd : X →ᵇ ℝ) x) = g x := by
  rfl

/-- Continuity of `p ↦ bucOf (g p) ...` into `BUC(X)` is equivalent to local uniform convergence
in `x : X` as `q → p`. -/
theorem continuous_bucOf_iff {P X : Type*} [PseudoMetricSpace P] [UniformSpace X]
    (g : P → X → ℝ) (huc : ∀ p, UniformContinuous (g p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x, |g p x| ≤ C) :
    Continuous (fun p ↦ bucOf (g p) (huc p) (hbdd p)) ↔
      ∀ p : P, ∀ ε > 0, ∃ δ > 0, ∀ q : P, dist q p < δ → ∀ x : X, |g q x - g p x| < ε := by
  rw [Metric.continuous_iff]
  constructor
  · intro hcont p ε hε
    obtain ⟨δ, hδ, hq⟩ := hcont p ε hε
    refine ⟨δ, hδ, fun q hqp x ↦ ?_⟩
    have hd : dist (bucOf (g q) (huc q) (hbdd q) : X →ᵇ ℝ)
        (bucOf (g p) (huc p) (hbdd p) : X →ᵇ ℝ) < ε := hq q hqp
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hd
  · intro hunif p ε hε
    have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
    obtain ⟨δ, hδ, hq⟩ := hunif p (ε / 2) hε2
    refine ⟨δ, hδ, fun q hqp ↦ ?_⟩
    have hle : dist (bucOf (g q) (huc q) (hbdd q) : X →ᵇ ℝ)
        (bucOf (g p) (huc p) (hbdd p) : X →ᵇ ℝ) ≤ ε / 2 :=
      BoundedContinuousFunction.dist_le hε2.le |>.mpr fun x ↦ (hq q hqp x).le
    exact hle.trans_lt (half_lt_self hε)

end BUC

/-! ### 7. Perturbation Spaces and Weak Cone Perturbation Spaces -/

section PerturbationSpace

variable {P X G : Type*} [MetricSpace P] [MetricSpace X] [MetricSpace G]

section Cone

variable [AddCommMonoid G] [Module ℝ≥0 G]

/-- A perturbation space `(G, dist)` of functions `eval : G → P → X → ℝ` for `f : P → X → EReal`,
equipped with translation-invariant metric, cone operations, `BUC(X)` regularity and parametric
continuity, two-point Lipschitz evaluation control, and arbitrary-precision small-ediameter
perturbations. -/
structure IsPerturbationSpace (f : P → X → EReal) (eval : G → P → X → ℝ) : Prop where
  /-- Translation invariance of the metric on `G`. -/
  dist_add_right : ∀ g₁ g₂ h : G, dist (g₁ + h) (g₂ + h) = dist g₁ g₂
  /-- Zero perturbation evaluates to zero. -/
  eval_zero : ∀ p x, eval 0 p x = 0
  /-- Additivity of perturbation evaluation. -/
  eval_add : ∀ g₁ g₂ p x, eval (g₁ + g₂) p x = eval g₁ p x + eval g₂ p x
  /-- Nonnegative scalar homogeneity of perturbation evaluation. -/
  eval_smul : ∀ (c : ℝ≥0) (g : G) (p : P) (x : X), eval (c • g) p x = (c : ℝ) * eval g p x
  /-- Uniform continuity of `x ↦ eval g p x` for each `g` and `p`. -/
  uniformContinuous : ∀ g p, UniformContinuous (eval g p)
  /-- Uniform boundedness of `x ↦ eval g p x` for each `g` and `p`. -/
  bounded : ∀ g p, ∃ C : ℝ, ∀ x, |eval g p x| ≤ C
  /-- Continuity of `p ↦ eval g p` in the supremum norm on `X`. -/
  continuous_buc :
    ∀ g p, ∀ ε > 0, ∃ δ > 0, ∀ q, dist q p < δ → ∀ x, |eval g q x - eval g p x| < ε
  /-- Pointwise-in-`P`, uniform-in-`X` Lipschitz control of evaluation by `dist` on `G`. -/
  lipschitz_eval :
    ∀ p, ∃ c > 0, ∀ g₁ g₂ : G, ∀ x : X, |eval g₁ p x - eval g₂ p x| ≤ c * dist g₁ g₂
  /-- Density of perturbations yielding arbitrarily small-ediameter `δ`-argmin sets. -/
  perturbs : ∀ p : P, ∀ ε > 0, ∀ g : G, ∃ δ > 0, ∃ g' : G,
    dist g g' < ε ∧
    Metric.ediam (epsArgmin (fun x ↦ f p x + (eval g' p x : EReal)) δ) < ENNReal.ofReal ε

/-- Weak perturbation space on a convex cone `G`, replacing two-point Lipschitz evaluation control
by the origin-only bound `|eval g p x| ≤ c * dist g 0`. -/
structure IsWeakPerturbationSpace (f : P → X → EReal) (eval : G → P → X → ℝ) : Prop where
  /-- Translation invariance of the metric on `G`. -/
  dist_add_right : ∀ g₁ g₂ h : G, dist (g₁ + h) (g₂ + h) = dist g₁ g₂
  /-- Zero perturbation evaluates to zero. -/
  eval_zero : ∀ p x, eval 0 p x = 0
  /-- Additivity of perturbation evaluation. -/
  eval_add : ∀ g₁ g₂ p x, eval (g₁ + g₂) p x = eval g₁ p x + eval g₂ p x
  /-- Nonnegative scalar homogeneity of perturbation evaluation. -/
  eval_smul : ∀ (c : ℝ≥0) (g : G) (p : P) (x : X), eval (c • g) p x = (c : ℝ) * eval g p x
  /-- Uniform continuity of `x ↦ eval g p x` for each `g` and `p`. -/
  uniformContinuous : ∀ g p, UniformContinuous (eval g p)
  /-- Uniform boundedness of `x ↦ eval g p x` for each `g` and `p`. -/
  bounded : ∀ g p, ∃ C : ℝ, ∀ x, |eval g p x| ≤ C
  /-- Continuity of `p ↦ eval g p` in the supremum norm on `X`. -/
  continuous_buc :
    ∀ g p, ∀ ε > 0, ∃ δ > 0, ∀ q, dist q p < δ → ∀ x, |eval g q x - eval g p x| < ε
  /-- Pointwise-in-`P`, uniform-in-`X` bound at the origin `|eval g p x| ≤ c * dist g 0`. -/
  bound_eval_zero : ∀ p, ∃ c > 0, ∀ g : G, ∀ x : X, |eval g p x| ≤ c * dist g 0
  /-- Density of perturbations yielding arbitrarily small-ediameter `δ`-argmin sets. -/
  perturbs : ∀ p : P, ∀ ε > 0, ∀ g : G, ∃ δ > 0, ∃ g' : G,
    dist g g' < ε ∧
    Metric.ediam (epsArgmin (fun x ↦ f p x + (eval g' p x : EReal)) δ) < ENNReal.ofReal ε

/-- Every `IsPerturbationSpace` satisfies `IsWeakPerturbationSpace`. -/
theorem IsPerturbationSpace.toWeak {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsPerturbationSpace f eval) : IsWeakPerturbationSpace f eval where
  dist_add_right := hG.dist_add_right
  eval_zero := hG.eval_zero
  eval_add := hG.eval_add
  eval_smul := hG.eval_smul
  uniformContinuous := hG.uniformContinuous
  bounded := hG.bounded
  continuous_buc := hG.continuous_buc
  bound_eval_zero p := by
    obtain ⟨c, hc, hlip⟩ := hG.lipschitz_eval p
    refine ⟨c, hc, fun g x ↦ ?_⟩
    simpa [hG.eval_zero p x] using hlip g 0 x
  perturbs := hG.perturbs

/-- View a perturbation `g : G` at parameter `p : P` as an element of `BUC(X)`. -/
noncomputable def IsPerturbationSpace.toBUC {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsPerturbationSpace f eval) (g : G) (p : P) :
    BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ :=
  bucOf (eval g p) (hG.uniformContinuous g p) (hG.bounded g p)

@[simp, grind =]
theorem IsPerturbationSpace.toBUC_coe_apply {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsPerturbationSpace f eval) (g : G) (p : P) (x : X) :
    ((hG.toBUC g p : X →ᵇ ℝ) x) = eval g p x := by
  rfl

/-- For each `g : G` in a perturbation space, `p ↦ hG.toBUC g p` is continuous from `P` into
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`. -/
theorem IsPerturbationSpace.continuous_toBUC {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsPerturbationSpace f eval) (g : G) :
    Continuous (hG.toBUC g) :=
  (continuous_bucOf_iff (eval g) (hG.uniformContinuous g) (hG.bounded g)).mpr
    (hG.continuous_buc g)

/-- View a weak-cone perturbation `g : G` at parameter `p : P` as an element of `BUC(X)`. -/
noncomputable def IsWeakPerturbationSpace.toBUC {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsWeakPerturbationSpace f eval) (g : G) (p : P) :
    BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ :=
  bucOf (eval g p) (hG.uniformContinuous g p) (hG.bounded g p)

@[simp, grind =]
theorem IsWeakPerturbationSpace.toBUC_coe_apply {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsWeakPerturbationSpace f eval) (g : G) (p : P) (x : X) :
    ((hG.toBUC g p : X →ᵇ ℝ) x) = eval g p x := by
  rfl

/-- For each `g : G` in a weak perturbation space, `p ↦ hG.toBUC g p` is continuous from `P` into
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`. -/
theorem IsWeakPerturbationSpace.continuous_toBUC {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsWeakPerturbationSpace f eval) (g : G) :
    Continuous (hG.toBUC g) :=
  (continuous_bucOf_iff (eval g) (hG.uniformContinuous g) (hG.bounded g)).mpr
    (hG.continuous_buc g)

end Cone

section Group

variable [AddCommGroup G] [Module ℝ≥0 G]

/-- When `G` is an additive commutative group, `IsWeakPerturbationSpace` upgrades automatically to
`IsPerturbationSpace` via `g₁ - g₂`. -/
theorem IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup
    {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsWeakPerturbationSpace f eval) : IsPerturbationSpace f eval where
  dist_add_right := hG.dist_add_right
  eval_zero := hG.eval_zero
  eval_add := hG.eval_add
  eval_smul := hG.eval_smul
  uniformContinuous := hG.uniformContinuous
  bounded := hG.bounded
  continuous_buc := hG.continuous_buc
  lipschitz_eval p := by
    obtain ⟨c, hc, hb⟩ := hG.bound_eval_zero p
    refine ⟨c, hc, fun g₁ g₂ x ↦ ?_⟩
    have hsub : eval g₁ p x - eval g₂ p x = eval (g₁ - g₂) p x := by
      have hadd := hG.eval_add (g₁ - g₂) g₂ p x
      rw [sub_add_cancel] at hadd
      linarith
    have hdist : dist (g₁ - g₂) 0 = dist g₁ g₂ := by
      have hd := hG.dist_add_right (g₁ - g₂) 0 g₂
      simpa [sub_add_cancel] using hd.symm
    rw [hsub, ← hdist]
    exact hb (g₁ - g₂) x
  perturbs := hG.perturbs

/-- On an additive commutative group `G`, `IsWeakPerturbationSpace` and `IsPerturbationSpace` are
equivalent. -/
theorem isWeakPerturbationSpace_iff_isPerturbationSpace
    {f : P → X → EReal} {eval : G → P → X → ℝ} :
    IsWeakPerturbationSpace f eval ↔ IsPerturbationSpace f eval :=
  ⟨IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup, IsPerturbationSpace.toWeak⟩

end Group

end PerturbationSpace

end Optimization
