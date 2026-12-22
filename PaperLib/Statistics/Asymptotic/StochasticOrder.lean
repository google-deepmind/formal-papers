module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Filter-Indexed Stochastic Order Calculus

This module develops filter-indexed stochastic order predicates $O_{\mathbb{P}}$, $o_{\mathbb{P}}$,
$\Omega_{\mathbb{P}}$, $\omega_{\mathbb{P}}$, $\Theta_{\mathbb{P}}$, and the high-probability
predicate `ProbabilityTheory.WithHighProbabilityAt`, parameterized over an arbitrary filter $l$ on
an index type $\iota$ and a family of measures $\mu_k$ on measurable spaces $\Omega_k$.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.IsBigOInProbabilityAt`, `ProbabilityTheory.IsLittleOInProbabilityAt`,
  `ProbabilityTheory.IsBigOmegaInProbabilityAt`, `ProbabilityTheory.IsLittleOmegaInProbabilityAt`,
  `ProbabilityTheory.IsBigThetaInProbabilityAt`, `ProbabilityTheory.WithHighProbabilityAt` (with
  `_def` and `@[simp]` `_iff` unfolding APIs).
- `ProbabilityTheory.isBigOInProbabilityAt_iff_abs`,
  `ProbabilityTheory.isBigOInProbabilityAt_of_tail_le`,
  `ProbabilityTheory.isBigOInProbabilityAt_iff_le`,
  `ProbabilityTheory.isBigOInProbabilityAt_iff_div`,
  `ProbabilityTheory.isLittleOInProbabilityAt_iff_abs`,
  `ProbabilityTheory.isLittleOInProbabilityAt_one_iff`,
  `ProbabilityTheory.isLittleOInProbabilityAt_iff_le`,
  `ProbabilityTheory.isLittleOInProbabilityAt_iff_div`,
  `ProbabilityTheory.isBigOmegaInProbabilityAt_iff_div`,
  `ProbabilityTheory.isLittleOmegaInProbabilityAt_iff_div`: sign, weak-inequality, and ratio
  characterizations.
- `ProbabilityTheory.withHighProbabilityAt_of_tendsto_compl_zero`,
  `ProbabilityTheory.withHighProbabilityAt_iff_compl`,
  `ProbabilityTheory.WithHighProbabilityAt.mono`,
  `ProbabilityTheory.WithHighProbabilityAt.inter`,
  `ProbabilityTheory.WithHighProbabilityAt.of_eventually_ae`,
  `ProbabilityTheory.WithHighProbabilityAt.mono_filter`: closure properties of high-probability
  events.
- Algebraic calculus, asymptotic scale-transfer bridges, high-probability bridges, deterministic
  embeddings, and moment/Markov bridges (`IsBigOInProbabilityAt.mono_filter`, `neg`, `const_mul`,
  `add`, `sub`, `mul`, `mono`, `of_ae_abs_le`, `of_abs_le`,
  `isBigOInProbabilityAt_of_eventually_le`, `isBigOInProbabilityAt_of_second_moment_le`,
  `IsBigOInProbabilityAt.isLittleOInProbabilityAt_of_isLittleO`;
  `IsLittleOInProbabilityAt.add`, `sub`, `neg`, `const_mul`, `mono`, `of_ae_abs_le`, `mul_isBigO`,
  `isBigOInProbabilityAt`, `withHighProbabilityAt_abs_lt`;
  `IsBigOmegaInProbabilityAt.isLittleOmegaInProbabilityAt_of_isLittleO`, `mono`, `of_ae_abs_ge`;
  `IsLittleOmegaInProbabilityAt.isBigOmegaInProbabilityAt`, `withHighProbabilityAt_ge`;
  `IsBigThetaInProbabilityAt.of_ae_abs_eq`, `mono_asymp`;
  `isLittleOInProbabilityAt_of_deterministic`, `isBigThetaInProbabilityAt_of_deterministic`,
  `isBigOInProbabilityAt_of_ae_nonneg_integral_le`).
- `ProbabilityTheory.isBigOInProbabilityAt_and_not_isLittleOInProbabilityAt_dirac`,
  `ProbabilityTheory.isBigThetaInProbabilityAt_nat_succ_dirac`,
  `ProbabilityTheory.withHighProbabilityAt_fin_uniform`: non-vacuity and separation witnesses.

## References

* Weilin Chen, Clifford Lam, *Factor Strength Estimation in Vector and Matrix Time Series Factor
  Models*, arXiv:2405.07294 (2024) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Definitions and Unfolding APIs -/

section Definitions

variable {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]

/-- Filter-indexed stochastic boundedness ($X = O_{\mathbb{P}}(r)$ along $l$): for every
$\varepsilon > 0$, there exists $M > 0$ such that eventually along $l$,
$(\mu_k)_{\mathbb{R}}\{\omega \mid M |r_k| < |X_k(\omega)|\} \le \varepsilon$. -/
@[expose] def IsBigOInProbabilityAt (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ k in l, (μ k).real {ω | M * |r k| < |X k ω|} ≤ ε

/-- Defining formula for `ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem isBigOInProbabilityAt_def (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsBigOInProbabilityAt l μ X r =
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ k in l, (μ k).real {ω | M * |r k| < |X k ω|} ≤ ε) :=
  rfl

@[simp, grind =]
theorem isBigOInProbabilityAt_iff {l : Filter ι} {μ : ∀ k, Measure (Ω k)}
    {X : ∀ k, Ω k → ℝ} {r : ι → ℝ} :
    IsBigOInProbabilityAt l μ X r ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ k in l, (μ k).real {ω | M * |r k| < |X k ω|} ≤ ε :=
  Iff.rfl

/-- Filter-indexed convergence to zero in probability at rate $r$ ($X = o_{\mathbb{P}}(r)$ along
$l$): for every $\delta > 0$, $(\mu_k)_{\mathbb{R}}\{\omega \mid \delta |r_k| < |X_k(\omega)|\}
\to 0$ along $l$. -/
def IsLittleOInProbabilityAt (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun k ↦ (μ k).real {ω | δ * |r k| < |X k ω|}) l (nhds 0)

/-- Defining formula for `ProbabilityTheory.IsLittleOInProbabilityAt`. -/
theorem isLittleOInProbabilityAt_def (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsLittleOInProbabilityAt l μ X r =
      (∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun k ↦ (μ k).real {ω | δ * |r k| < |X k ω|}) l (nhds 0)) := by
  rfl

@[simp, grind =]
theorem isLittleOInProbabilityAt_iff {l : Filter ι} {μ : ∀ k, Measure (Ω k)}
    {X : ∀ k, Ω k → ℝ} {r : ι → ℝ} :
    IsLittleOInProbabilityAt l μ X r ↔
      ∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun k ↦ (μ k).real {ω | δ * |r k| < |X k ω|}) l (nhds 0) :=
  Iff.rfl

/-- Filter-indexed stochastic lower boundedness away from zero ($X = \Omega_{\mathbb{P}}(r)$ along
$l$): for every $\varepsilon > 0$, there exists $\delta > 0$ such that eventually along $l$,
$(\mu_k)_{\mathbb{R}}\{\omega \mid |X_k(\omega)| \le \delta |r_k|\} \le \varepsilon$. -/
def IsBigOmegaInProbabilityAt (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ k in l, (μ k).real {ω | |X k ω| ≤ δ * |r k|} ≤ ε

/-- Defining formula for `ProbabilityTheory.IsBigOmegaInProbabilityAt`. -/
theorem isBigOmegaInProbabilityAt_def (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsBigOmegaInProbabilityAt l μ X r =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ k in l, (μ k).real {ω | |X k ω| ≤ δ * |r k|} ≤ ε) := by
  rfl

@[simp, grind =]
theorem isBigOmegaInProbabilityAt_iff {l : Filter ι} {μ : ∀ k, Measure (Ω k)}
    {X : ∀ k, Ω k → ℝ} {r : ι → ℝ} :
    IsBigOmegaInProbabilityAt l μ X r ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ k in l, (μ k).real {ω | |X k ω| ≤ δ * |r k|} ≤ ε :=
  Iff.rfl

/-- Filter-indexed stochastic divergence relative to rate $r$ ($X = \omega_{\mathbb{P}}(r)$ along
$l$): for every $\delta > 0$, $(\mu_k)_{\mathbb{R}}\{\omega \mid |X_k(\omega)| \le \delta |r_k|\}
\to 0$ along $l$. -/
def IsLittleOmegaInProbabilityAt (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun k ↦ (μ k).real {ω | |X k ω| ≤ δ * |r k|}) l (nhds 0)

/-- Defining formula for `ProbabilityTheory.IsLittleOmegaInProbabilityAt`. -/
theorem isLittleOmegaInProbabilityAt_def (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsLittleOmegaInProbabilityAt l μ X r =
      (∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun k ↦ (μ k).real {ω | |X k ω| ≤ δ * |r k|}) l (nhds 0)) := by
  rfl

@[simp, grind =]
theorem isLittleOmegaInProbabilityAt_iff {l : Filter ι} {μ : ∀ k, Measure (Ω k)}
    {X : ∀ k, Ω k → ℝ} {r : ι → ℝ} :
    IsLittleOmegaInProbabilityAt l μ X r ↔
      ∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun k ↦ (μ k).real {ω | |X k ω| ≤ δ * |r k|}) l (nhds 0) :=
  Iff.rfl

/-- Filter-indexed exact stochastic order ($X = \Theta_{\mathbb{P}}(r)$ along $l$): both
$X = O_{\mathbb{P}}(r)$ and $X = \Omega_{\mathbb{P}}(r)$ hold along $l$. -/
def IsBigThetaInProbabilityAt (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) : Prop :=
  IsBigOInProbabilityAt l μ X r ∧ IsBigOmegaInProbabilityAt l μ X r

/-- Defining formula for `ProbabilityTheory.IsBigThetaInProbabilityAt`. -/
theorem isBigThetaInProbabilityAt_def (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsBigThetaInProbabilityAt l μ X r =
      (IsBigOInProbabilityAt l μ X r ∧ IsBigOmegaInProbabilityAt l μ X r) := by
  rfl

@[simp, grind =]
theorem isBigThetaInProbabilityAt_iff {l : Filter ι} {μ : ∀ k, Measure (Ω k)}
    {X : ∀ k, Ω k → ℝ} {r : ι → ℝ} :
    IsBigThetaInProbabilityAt l μ X r ↔
      IsBigOInProbabilityAt l μ X r ∧ IsBigOmegaInProbabilityAt l μ X r :=
  Iff.rfl

/-- Filter-indexed high-probability events: a family of events $E_k \subseteq \Omega_k$ holds with
high probability along $l$ if $(\mu_k)_{\mathbb{R}}(E_k) \to 1$ along $l$. -/
def WithHighProbabilityAt (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (E : ∀ k, Set (Ω k)) : Prop :=
  Filter.Tendsto (fun k ↦ (μ k).real (E k)) l (nhds 1)

/-- Defining formula for `ProbabilityTheory.WithHighProbabilityAt`. -/
theorem withHighProbabilityAt_def (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (E : ∀ k, Set (Ω k)) :
    WithHighProbabilityAt l μ E =
      Filter.Tendsto (fun k ↦ (μ k).real (E k)) l (nhds 1) := by
  rfl

@[simp, grind =]
theorem withHighProbabilityAt_iff {l : Filter ι} {μ : ∀ k, Measure (Ω k)}
    {E : ∀ k, Set (Ω k)} :
    WithHighProbabilityAt l μ E ↔
      Filter.Tendsto (fun k ↦ (μ k).real (E k)) l (nhds 1) :=
  Iff.rfl

end Definitions

/-! ### Private Helpers -/

private lemma tendsto_zero_of_nonneg_of_eventually_le {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : ∀ k, 0 ≤ f k) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, f k ≤ ε) :
    Tendsto f l (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine (h (ε / 2) (half_pos hε)).mono fun k hk ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf k)]
  linarith

private lemma tendsto_nonneg_le_zero {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hfg : ∀ᶠ k in l, f k ≤ g k) (hg : Tendsto g l (nhds 0)) :
    Tendsto f l (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall hf) hfg

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (s : Set α) : ν.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

/-! ### 2. Equivalent Characterizations (Weak-Inequality and Division Forms) -/

section Characterizations

variable {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
  {l : Filter ι} {μ : ∀ k, Measure (Ω k)} {X : ∀ k, Ω k → ℝ} {r : ι → ℝ}

/-- `ProbabilityTheory.IsBigOInProbabilityAt` depends only on `|X|` and `|r|`. -/
theorem isBigOInProbabilityAt_iff_abs (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsBigOInProbabilityAt l μ (fun k ω ↦ |X k ω|) (fun k ↦ |r k|) ↔
      IsBigOInProbabilityAt l μ X r := by
  simp [IsBigOInProbabilityAt]

/-- `ProbabilityTheory.IsLittleOInProbabilityAt` depends only on `|X|` and `|r|`. -/
theorem isLittleOInProbabilityAt_iff_abs (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsLittleOInProbabilityAt l μ (fun k ω ↦ |X k ω|) (fun k ↦ |r k|) ↔
      IsLittleOInProbabilityAt l μ X r := by
  simp [IsLittleOInProbabilityAt]

/-- Characterization of `ProbabilityTheory.IsLittleOInProbabilityAt` at unit rate `r ≡ 1`. -/
theorem isLittleOInProbabilityAt_one_iff (l : Filter ι) (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, Ω k → ℝ) :
    IsLittleOInProbabilityAt l μ X (fun _ ↦ 1) ↔
      ∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun k ↦ (μ k).real {ω | δ < |X k ω|}) l (nhds 0) := by
  simp [IsLittleOInProbabilityAt]

/-- Eventual weak-inequality tail bounds imply `ProbabilityTheory.IsBigOInProbabilityAt`
for finite measures. -/
theorem isBigOInProbabilityAt_of_tail_le [∀ k, IsFiniteMeasure (μ k)]
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ k in l, (μ k).real {ω | M * |r k| ≤ |X k ω|} ≤ ε) :
    IsBigOInProbabilityAt l μ X r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := h ε hε
  exact ⟨M, hM, htail.mono fun k hk ↦
    (measureReal_mono fun _ hω ↦ le_of_lt (show M * |r k| < |X k _| from hω)).trans hk⟩

/-- Weak-inequality characterization of `ProbabilityTheory.IsBigOInProbabilityAt` for finite
measures and an eventually nonzero scale $r$. -/
theorem isBigOInProbabilityAt_iff_le [∀ k, IsFiniteMeasure (μ k)]
    (hr : ∀ᶠ k in l, r k ≠ 0) :
    IsBigOInProbabilityAt l μ X r ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ k in l, (μ k).real {ω | M * |r k| ≤ |X k ω|} ≤ ε := by
  rw [isBigOInProbabilityAt_iff]
  constructor
  · intro hX ε hε
    obtain ⟨M, hM, htail⟩ := hX ε hε
    refine ⟨M + 1, by positivity, (htail.and hr).mono fun k ⟨hk, hrk⟩ ↦ ?_⟩
    have hrpos : 0 < |r k| := abs_pos.mpr hrk
    have hsub : {ω | (M + 1) * |r k| ≤ |X k ω|} ⊆ {ω | M * |r k| < |X k ω|} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      nlinarith
    exact (measureReal_mono hsub).trans hk
  · intro hX ε hε
    obtain ⟨M, hM, htail⟩ := hX ε hε
    refine ⟨M, hM, htail.mono fun k hk ↦ ?_⟩
    have hsub : {ω | M * |r k| < |X k ω|} ⊆ {ω | M * |r k| ≤ |X k ω|} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    exact (measureReal_mono hsub).trans hk

/-- Division characterization of `ProbabilityTheory.IsBigOInProbabilityAt` for finite measures and
an eventually nonzero scale $r$. -/
theorem isBigOInProbabilityAt_iff_div [∀ k, IsFiniteMeasure (μ k)]
    (hr : ∀ᶠ k in l, r k ≠ 0) :
    IsBigOInProbabilityAt l μ X r ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ k in l, (μ k).real {ω | M ≤ |X k ω / r k|} ≤ ε := by
  rw [isBigOInProbabilityAt_iff_le hr]
  refine forall₂_congr fun ε _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
    eventually_congr (hr.mono fun k hrk ↦ ?_)
  have hrpos : 0 < |r k| := abs_pos.mpr hrk
  have hset : {ω | M * |r k| ≤ |X k ω|} = {ω | M ≤ |X k ω / r k|} := by
    ext ω
    simp only [mem_ofPred_eq, abs_div, le_div_iff₀ hrpos]
  rw [hset]

/-- Weak-inequality characterization of `ProbabilityTheory.IsLittleOInProbabilityAt` for finite
measures and an eventually nonzero scale $r$. -/
theorem isLittleOInProbabilityAt_iff_le [∀ k, IsFiniteMeasure (μ k)]
    (hr : ∀ᶠ k in l, r k ≠ 0) :
    IsLittleOInProbabilityAt l μ X r ↔
      ∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun k ↦ (μ k).real {ω | δ * |r k| ≤ |X k ω|}) l (nhds 0) := by
  rw [isLittleOInProbabilityAt_iff]
  constructor
  · intro hX δ hδ
    refine tendsto_nonneg_le_zero (fun _ ↦ measureReal_nonneg) ?_ (hX (δ / 2) (half_pos hδ))
    refine hr.mono fun k hrk ↦ ?_
    have hrpos : 0 < |r k| := abs_pos.mpr hrk
    have hsub : {ω | δ * |r k| ≤ |X k ω|} ⊆ {ω | (δ / 2) * |r k| < |X k ω|} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      nlinarith
    exact measureReal_mono hsub
  · intro hX δ hδ
    refine tendsto_nonneg_le_zero (fun _ ↦ measureReal_nonneg) ?_ (hX δ hδ)
    refine Eventually.of_forall fun k ↦ ?_
    have hsub : {ω | δ * |r k| < |X k ω|} ⊆ {ω | δ * |r k| ≤ |X k ω|} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    exact measureReal_mono hsub

/-- Division characterization of `ProbabilityTheory.IsLittleOInProbabilityAt` for finite measures
and an eventually nonzero scale $r$. -/
theorem isLittleOInProbabilityAt_iff_div [∀ k, IsFiniteMeasure (μ k)]
    (hr : ∀ᶠ k in l, r k ≠ 0) :
    IsLittleOInProbabilityAt l μ X r ↔
      ∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun k ↦ (μ k).real {ω | δ ≤ |X k ω / r k|}) l (nhds 0) := by
  rw [isLittleOInProbabilityAt_iff_le hr]
  refine forall₂_congr fun δ _ ↦ tendsto_congr' (hr.mono fun k hrk ↦ ?_)
  dsimp only
  have hrpos : 0 < |r k| := abs_pos.mpr hrk
  have hset : {ω | δ * |r k| ≤ |X k ω|} = {ω | δ ≤ |X k ω / r k|} := by
    ext ω
    simp only [mem_ofPred_eq, abs_div, le_div_iff₀ hrpos]
  rw [hset]

/-- Division characterization of `ProbabilityTheory.IsBigOmegaInProbabilityAt` for an eventually
nonzero scale $r$. -/
theorem isBigOmegaInProbabilityAt_iff_div (hr : ∀ᶠ k in l, r k ≠ 0) :
    IsBigOmegaInProbabilityAt l μ X r ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ k in l, (μ k).real {ω | |X k ω / r k| ≤ δ} ≤ ε := by
  rw [isBigOmegaInProbabilityAt_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    eventually_congr (hr.mono fun k hrk ↦ ?_)
  have hrpos : 0 < |r k| := abs_pos.mpr hrk
  have hset : {ω | |X k ω| ≤ δ * |r k|} = {ω | |X k ω / r k| ≤ δ} := by
    ext ω
    simp only [mem_ofPred_eq, abs_div, div_le_iff₀ hrpos]
  rw [hset]

/-- Division characterization of `ProbabilityTheory.IsLittleOmegaInProbabilityAt` for an eventually
nonzero scale $r$. -/
theorem isLittleOmegaInProbabilityAt_iff_div (hr : ∀ᶠ k in l, r k ≠ 0) :
    IsLittleOmegaInProbabilityAt l μ X r ↔
      ∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun k ↦ (μ k).real {ω | |X k ω / r k| ≤ δ}) l (nhds 0) := by
  rw [isLittleOmegaInProbabilityAt_iff]
  refine forall₂_congr fun δ _ ↦ tendsto_congr' (hr.mono fun k hrk ↦ ?_)
  dsimp only
  have hrpos : 0 < |r k| := abs_pos.mpr hrk
  have hset : {ω | |X k ω| ≤ δ * |r k|} = {ω | |X k ω / r k| ≤ δ} := by
    ext ω
    simp only [mem_ofPred_eq, abs_div, div_le_iff₀ hrpos]
  rw [hset]

end Characterizations

/-! ### 3. `WithHighProbabilityAt` Calculus -/

section WithHighProbabilityCalculus

variable {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
  {l l' : Filter ι} {μ : ∀ k, Measure (Ω k)} {E F : ∀ k, Set (Ω k)}

/-- Filter monotonicity of `ProbabilityTheory.WithHighProbabilityAt`. -/
theorem WithHighProbabilityAt.mono_filter (hE : WithHighProbabilityAt l μ E) (hl : l' ≤ l) :
    WithHighProbabilityAt l' μ E :=
  hE.mono_left hl

/-- If the complement probabilities $(\mu_k)_{\mathbb{R}}(E_k^c)$ tend to $0$ along $l$ under
probability measures, then $E$ holds with high probability along $l$ (no measurability required). -/
theorem withHighProbabilityAt_of_tendsto_compl_zero [∀ k, IsProbabilityMeasure (μ k)]
    (hE : Filter.Tendsto (fun k ↦ (μ k).real (E k)ᶜ) l (nhds 0)) :
    WithHighProbabilityAt l μ E := by
  rw [withHighProbabilityAt_iff]
  have hlow : Filter.Tendsto (fun k ↦ 1 - (μ k).real (E k)ᶜ) l (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Eventually.of_forall fun k ↦ ?_)
    (Eventually.of_forall fun k ↦ measureReal_le_one_of_prob (μ k) (E k))
  have huniv : (1 : ℝ) ≤ (μ k).real (E k) + (μ k).real (E k)ᶜ := by
    calc (1 : ℝ) = (μ k).real (univ : Set (Ω k)) := probReal_univ.symm
      _ = (μ k).real (E k ∪ (E k)ᶜ) := by rw [union_compl_self]
      _ ≤ (μ k).real (E k) + (μ k).real (E k)ᶜ := measureReal_union_le _ _
  linarith

/-- Complement characterization of `ProbabilityTheory.WithHighProbabilityAt` for eventually
measurable events under probability measures. -/
theorem withHighProbabilityAt_iff_compl [∀ k, IsProbabilityMeasure (μ k)]
    (hEm : ∀ᶠ k in l, MeasurableSet (E k)) :
    WithHighProbabilityAt l μ E ↔
      Filter.Tendsto (fun k ↦ (μ k).real (E k)ᶜ) l (nhds 0) := by
  constructor
  · intro hE
    have hsub : Filter.Tendsto (fun k ↦ 1 - (μ k).real (E k)) l (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hE
    refine hsub.congr' (hEm.mono fun k hk ↦ ?_)
    exact (probReal_compl_eq_one_sub hk).symm
  · exact withHighProbabilityAt_of_tendsto_compl_zero

/-- Set monotonicity of `ProbabilityTheory.WithHighProbabilityAt` under probability measures
(no measurability required). -/
theorem WithHighProbabilityAt.mono [∀ k, IsProbabilityMeasure (μ k)]
    (hE : WithHighProbabilityAt l μ E) (hEF : ∀ᶠ k in l, E k ⊆ F k) :
    WithHighProbabilityAt l μ F :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds
    (hEF.mono fun _ hk ↦ measureReal_mono hk)
    (Eventually.of_forall fun k ↦ measureReal_le_one_of_prob (μ k) (F k))

/-- Finite-intersection closure of `ProbabilityTheory.WithHighProbabilityAt` under probability
measures when the first event family is eventually measurable. -/
theorem WithHighProbabilityAt.inter [∀ k, IsProbabilityMeasure (μ k)]
    (hE : WithHighProbabilityAt l μ E) (hF : WithHighProbabilityAt l μ F)
    (hEm : ∀ᶠ k in l, MeasurableSet (E k)) :
    WithHighProbabilityAt l μ (fun k ↦ E k ∩ F k) := by
  rw [withHighProbabilityAt_iff]
  have hlow : Filter.Tendsto (fun k ↦ (μ k).real (E k) + (μ k).real (F k) - 1) l (nhds 1) := by
    have := (hE.add hF).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hEm.mono fun k hk ↦ ?_)
    (Eventually.of_forall fun k ↦ measureReal_le_one_of_prob (μ k) (E k ∩ F k))
  have hsplit : (μ k).real (F k ∩ E k) + (μ k).real (F k \ E k) = (μ k).real (F k) := by
    have h := measure_inter_add_sdiff (F k) hk (μ := μ k)
    have hto := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    simpa only [measureReal_def] using hto
  have hdiff : (μ k).real (F k \ E k) ≤ 1 - (μ k).real (E k) := by
    calc (μ k).real (F k \ E k)
        ≤ (μ k).real (E k)ᶜ := measureReal_mono fun _ hω ↦ hω.2
      _ = 1 - (μ k).real (E k) := probReal_compl_eq_one_sub hk
  rw [inter_comm]
  linarith

/-- Eventually almost-sure events hold with high probability under probability measures. -/
theorem WithHighProbabilityAt.of_eventually_ae [∀ k, IsProbabilityMeasure (μ k)]
    (hE : ∀ᶠ k in l, ∀ᵐ ω ∂(μ k), ω ∈ E k) :
    WithHighProbabilityAt l μ E := by
  refine withHighProbabilityAt_of_tendsto_compl_zero ?_
  refine tendsto_const_nhds.congr' (hE.mono fun k hk ↦ ?_)
  have hnull : (μ k) (E k)ᶜ = 0 := ae_iff.mp hk
  simp [measureReal_def, hnull]

end WithHighProbabilityCalculus

/-! ### 4. Core Stochastic Order Calculus -/

section StochasticOrderCalculus

variable {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
  {l l' : Filter ι} {μ : ∀ k, Measure (Ω k)} {X Y : ∀ k, Ω k → ℝ} {r s : ι → ℝ}

/-- Monotonicity of `ProbabilityTheory.IsBigOInProbabilityAt` in the filter $l' \le l$. -/
theorem IsBigOInProbabilityAt.mono_filter (h : IsBigOInProbabilityAt l μ X r) (hl : l' ≤ l) :
    IsBigOInProbabilityAt l' μ X r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := h ε hε
  exact ⟨M, hM, htail.filter_mono hl⟩

/-- Almost-everywhere eventual domination $|X_k(\omega)| \le C |r_k|$ implies
`ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem isBigOInProbabilityAt_of_eventually_le {C : ℝ}
    (h : ∀ᶠ k in l, ∀ᵐ ω ∂(μ k), |X k ω| ≤ C * |r k|) :
    IsBigOInProbabilityAt l μ X r := fun ε hε ↦ by
  refine ⟨max C 0 + 1, by positivity, h.mono fun k hk ↦ ?_⟩
  have hnull : (μ k) {ω | (max C 0 + 1) * |r k| < |X k ω|} = 0 :=
    measure_mono_null (fun ω hω ↦ not_le_of_gt <| lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by linarith)) (abs_nonneg _))
      (show (max C 0 + 1) * |r k| < |X k ω| from hω)) (ae_iff.mp hk)
  simp [Measure.real, hnull, hε.le]

/-- Negation stability of `ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem IsBigOInProbabilityAt.neg (hX : IsBigOInProbabilityAt l μ X r) :
    IsBigOInProbabilityAt l μ (fun k ω ↦ -X k ω) r := by
  simpa [isBigOInProbabilityAt_iff] using hX

/-- Scalar-multiplication closure of `ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem IsBigOInProbabilityAt.const_mul (c : ℝ) (hX : IsBigOInProbabilityAt l μ X r) :
    IsBigOInProbabilityAt l μ (fun k ω ↦ c * X k ω) r := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact isBigOInProbabilityAt_of_eventually_le (C := 0) (Eventually.of_forall fun _ ↦
      Eventually.of_forall fun _ ↦ by simp)
  · intro ε hε
    obtain ⟨M, hM, htail⟩ := hX ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨|c| * M, mul_pos hc_pos hM, htail.mono fun k hk ↦ ?_⟩
    rw [show {ω | |c| * M * |r k| < |c * X k ω|} = {ω | M * |r k| < |X k ω|} by
      ext ω; simp only [mem_ofPred_eq, abs_mul, mul_assoc]; exact mul_lt_mul_iff_right₀ hc_pos]
    exact hk

/-- Additive closure of `ProbabilityTheory.IsBigOInProbabilityAt` for a common rate $r$ under
finite measures. -/
theorem IsBigOInProbabilityAt.add [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProbabilityAt l μ X r) (hY : IsBigOInProbabilityAt l μ Y r) :
    IsBigOInProbabilityAt l μ (fun k ω ↦ X k ω + Y k ω) r := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, htail₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, htail₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂,
    (htail₁.and htail₂).mono fun k ⟨hk₁, hk₂⟩ ↦ ?_⟩
  have hsub : {ω | (M₁ + M₂) * |r k| < |X k ω + Y k ω|} ⊆
      {ω | M₁ * |r k| < |X k ω|} ∪ {ω | M₂ * |r k| < |Y k ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    linarith [abs_add_le (X k ω) (Y k ω), show (M₁ + M₂) * |r k| < |X k ω + Y k ω| from hω]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk₁ hk₂).trans_eq (add_halves ε)))

/-- Difference closure of `ProbabilityTheory.IsBigOInProbabilityAt` for a common rate $r$ under
finite measures. -/
theorem IsBigOInProbabilityAt.sub [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProbabilityAt l μ X r) (hY : IsBigOInProbabilityAt l μ Y r) :
    IsBigOInProbabilityAt l μ (fun k ω ↦ X k ω - Y k ω) r := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Product closure of `ProbabilityTheory.IsBigOInProbabilityAt` under finite measures:
$O_{\mathbb{P}}(r) \cdot O_{\mathbb{P}}(s) = O_{\mathbb{P}}(r \cdot s)$. -/
theorem IsBigOInProbabilityAt.mul [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProbabilityAt l μ X r) (hY : IsBigOInProbabilityAt l μ Y s) :
    IsBigOInProbabilityAt l μ (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) :=
  fun ε hε ↦ by
  obtain ⟨M₁, hM₁, htail₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, htail₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂,
    (htail₁.and htail₂).mono fun k ⟨hk₁, hk₂⟩ ↦ ?_⟩
  have hsub : {ω | M₁ * M₂ * |r k * s k| < |X k ω * Y k ω|} ⊆
      {ω | M₁ * |r k| < |X k ω|} ∪ {ω | M₂ * |s k| < |Y k ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have hprod := mul_le_mul hmem.1 hmem.2 (abs_nonneg _) (mul_nonneg hM₁.le (abs_nonneg _))
    have hlt : (M₁ * |r k|) * (M₂ * |s k|) < |X k ω| * |Y k ω| := by
      simpa only [abs_mul, mul_assoc, mul_left_comm] using
        (show M₁ * M₂ * |r k * s k| < |X k ω * Y k ω| from hω)
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk₁ hk₂).trans_eq (add_halves ε)))

/-- Eventual rate monotonicity: if $X = O_{\mathbb{P}}(r)$ along $l$ and eventually
$|r_k| \le C |s_k|$, then $X = O_{\mathbb{P}}(s)$ along $l$. -/
theorem IsBigOInProbabilityAt.mono [∀ k, IsFiniteMeasure (μ k)] {C : ℝ}
    (hX : IsBigOInProbabilityAt l μ X r) (hrs : ∀ᶠ k in l, |r k| ≤ C * |s k|) :
    IsBigOInProbabilityAt l μ X s := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hX ε hε
  refine ⟨M * max C 1, mul_pos hM (lt_of_lt_of_le zero_lt_one (le_max_right C 1)),
    (htail.and hrs).mono fun k ⟨hk, hle⟩ ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ lt_of_le_of_lt ?_
    (show M * max C 1 * |s k| < |X k ω| from hω)).trans hk
  calc M * |r k| ≤ M * (C * |s k|) := by gcongr
    _ ≤ M * (max C 1 * |s k|) := by gcongr; exact le_max_left C 1
    _ = M * max C 1 * |s k| := by ring

/-- Almost-everywhere eventual domination transfer: if $Y = O_{\mathbb{P}}(r)$ along $l$ and
eventually $|X_k| \le |Y_k|$ $\mu_k$-almost everywhere, then $X = O_{\mathbb{P}}(r)$ along $l$. -/
theorem IsBigOInProbabilityAt.of_ae_abs_le [∀ k, IsFiniteMeasure (μ k)]
    (hY : IsBigOInProbabilityAt l μ Y r)
    (hXY : ∀ᶠ k in l, ∀ᵐ ω ∂(μ k), |X k ω| ≤ |Y k ω|) :
    IsBigOInProbabilityAt l μ X r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hY ε hε
  refine ⟨M, hM, (htail.and hXY).mono fun k ⟨hk, hae⟩ ↦ ?_⟩
  have hsub : {ω | M * |r k| < |X k ω|} ⊆
      {ω | M * |r k| < |Y k ω|} ∪ {ω | ¬(|X k ω| ≤ |Y k ω|)} := fun ω hω ↦ by
    by_cases hle : |X k ω| ≤ |Y k ω|
    · exact Or.inl (lt_of_lt_of_le (show M * |r k| < |X k ω| from hω) hle)
    · exact Or.inr hle
  have hnull : (μ k).real {ω | ¬(|X k ω| ≤ |Y k ω|)} = 0 := by
    rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Pointwise eventual domination transfer: if $Y = O_{\mathbb{P}}(r)$ along $l$ and eventually
$|X_k(\omega)| \le |Y_k(\omega)|$ for all $\omega$, then $X = O_{\mathbb{P}}(r)$ along $l$. -/
theorem IsBigOInProbabilityAt.of_abs_le [∀ k, IsFiniteMeasure (μ k)]
    (hY : IsBigOInProbabilityAt l μ Y r)
    (hXY : ∀ᶠ k in l, ∀ ω, |X k ω| ≤ |Y k ω|) :
    IsBigOInProbabilityAt l μ X r :=
  hY.of_ae_abs_le (hXY.mono fun _ hk ↦ Eventually.of_forall hk)

/-- Convergence to zero in probability implies stochastic boundedness:
$o_{\mathbb{P}}(r) \implies O_{\mathbb{P}}(r)$. -/
theorem IsLittleOInProbabilityAt.isBigOInProbabilityAt
    (hX : IsLittleOInProbabilityAt l μ X r) :
    IsBigOInProbabilityAt l μ X r := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  have hlt := (hX 1 one_pos).eventually (gt_mem_nhds hε)
  exact hlt.mono fun _ hk ↦ le_of_lt hk

/-- Stochastic divergence implies stochastic lower boundedness away from zero:
$\omega_{\mathbb{P}}(r) \implies \Omega_{\mathbb{P}}(r)$. -/
theorem IsLittleOmegaInProbabilityAt.isBigOmegaInProbabilityAt
    (hX : IsLittleOmegaInProbabilityAt l μ X r) :
    IsBigOmegaInProbabilityAt l μ X r := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  have hlt := (hX 1 one_pos).eventually (gt_mem_nhds hε)
  exact hlt.mono fun _ hk ↦ le_of_lt hk

/-- Filter monotonicity of `ProbabilityTheory.IsLittleOInProbabilityAt`. -/
theorem IsLittleOInProbabilityAt.mono_filter (hX : IsLittleOInProbabilityAt l μ X r)
    (hl : l' ≤ l) :
    IsLittleOInProbabilityAt l' μ X r := fun δ hδ ↦
  (hX δ hδ).mono_left hl

/-- Filter monotonicity of `ProbabilityTheory.IsBigOmegaInProbabilityAt`. -/
theorem IsBigOmegaInProbabilityAt.mono_filter (hX : IsBigOmegaInProbabilityAt l μ X r)
    (hl : l' ≤ l) :
    IsBigOmegaInProbabilityAt l' μ X r := fun ε hε ↦ by
  obtain ⟨δ, hδ, htail⟩ := hX ε hε
  exact ⟨δ, hδ, htail.filter_mono hl⟩

/-- Filter monotonicity of `ProbabilityTheory.IsLittleOmegaInProbabilityAt`. -/
theorem IsLittleOmegaInProbabilityAt.mono_filter (hX : IsLittleOmegaInProbabilityAt l μ X r)
    (hl : l' ≤ l) :
    IsLittleOmegaInProbabilityAt l' μ X r := fun δ hδ ↦
  (hX δ hδ).mono_left hl

/-- Filter monotonicity of `ProbabilityTheory.IsBigThetaInProbabilityAt`. -/
theorem IsBigThetaInProbabilityAt.mono_filter (hX : IsBigThetaInProbabilityAt l μ X r)
    (hl : l' ≤ l) :
    IsBigThetaInProbabilityAt l' μ X r :=
  ⟨hX.1.mono_filter hl, hX.2.mono_filter hl⟩

/-- Negation stability of `ProbabilityTheory.IsLittleOInProbabilityAt`. -/
theorem IsLittleOInProbabilityAt.neg (hX : IsLittleOInProbabilityAt l μ X r) :
    IsLittleOInProbabilityAt l μ (fun k ω ↦ -X k ω) r := by
  simpa [isLittleOInProbabilityAt_iff] using hX

/-- Eventual rate monotonicity for `ProbabilityTheory.IsLittleOInProbabilityAt`. -/
theorem IsLittleOInProbabilityAt.mono [∀ k, IsFiniteMeasure (μ k)] {C : ℝ}
    (hX : IsLittleOInProbabilityAt l μ X r) (hrs : ∀ᶠ k in l, |r k| ≤ C * |s k|) :
    IsLittleOInProbabilityAt l μ X s := fun δ hδ ↦ by
  let C' : ℝ := max C 1
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
  refine tendsto_nonneg_le_zero (fun _ ↦ measureReal_nonneg) ?_ (hX (δ / C') (div_pos hδ hC'))
  refine hrs.mono fun k hk ↦ measureReal_mono fun ω hω ↦ lt_of_le_of_lt ?_
    (show δ * |s k| < |X k ω| from hω)
  calc δ / C' * |r k| ≤ δ / C' * (C * |s k|) := by gcongr
    _ ≤ δ / C' * (C' * |s k|) := by gcongr; exact le_max_left C 1
    _ = δ * |s k| := by field_simp [hC'.ne']

/-- Scalar-multiplication closure of `ProbabilityTheory.IsLittleOInProbabilityAt`. -/
theorem IsLittleOInProbabilityAt.const_mul (c : ℝ) (hX : IsLittleOInProbabilityAt l μ X r) :
    IsLittleOInProbabilityAt l μ (fun k ω ↦ c * X k ω) r := by
  rcases eq_or_ne c 0 with rfl | hc
  · intro δ hδ
    have hempty : ∀ k, {ω : Ω k | δ * |r k| < |0 * X k ω|} = ∅ := fun k ↦ by
      ext ω
      simp only [zero_mul, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      positivity
    simp_rw [hempty, measureReal_empty]
    exact tendsto_const_nhds
  · intro δ hδ
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have hset : ∀ k, {ω : Ω k | δ * |r k| < |c * X k ω|} =
        {ω : Ω k | (δ / |c|) * |r k| < |X k ω|} := fun k ↦ by
      ext ω
      simp only [mem_ofPred_eq, abs_mul]
      rw [div_mul_eq_mul_div, div_lt_iff₀' hcpos]
    simp_rw [hset]
    exact hX (δ / |c|) (div_pos hδ hcpos)

/-- Additive closure of `ProbabilityTheory.IsLittleOInProbabilityAt` for a common rate $r$ under
finite measures. -/
theorem IsLittleOInProbabilityAt.add [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProbabilityAt l μ X r) (hY : IsLittleOInProbabilityAt l μ Y r) :
    IsLittleOInProbabilityAt l μ (fun k ω ↦ X k ω + Y k ω) r := by
  intro δ hδ
  have hsum : Filter.Tendsto
      (fun k ↦ (μ k).real {ω | (δ / 2) * |r k| < |X k ω|} +
        (μ k).real {ω | (δ / 2) * |r k| < |Y k ω|}) l (nhds 0) := by
    simpa only [add_zero] using (hX (δ / 2) (half_pos hδ)).add (hY (δ / 2) (half_pos hδ))
  refine tendsto_nonneg_le_zero (fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun k ↦ ?_) hsum
  have hsub : {ω | δ * |r k| < |X k ω + Y k ω|} ⊆
      {ω | (δ / 2) * |r k| < |X k ω|} ∪ {ω | (δ / 2) * |r k| < |Y k ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    linarith [abs_add_le (X k ω) (Y k ω), show δ * |r k| < |X k ω + Y k ω| from hω]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Difference closure of `ProbabilityTheory.IsLittleOInProbabilityAt` for a common rate $r$ under
finite measures. -/
theorem IsLittleOInProbabilityAt.sub [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProbabilityAt l μ X r) (hY : IsLittleOInProbabilityAt l μ Y r) :
    IsLittleOInProbabilityAt l μ (fun k ω ↦ X k ω - Y k ω) r := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Almost-everywhere eventual domination transfer for `ProbabilityTheory.IsLittleOInProbabilityAt`:
if $Y = o_{\mathbb{P}}(r)$ and eventually $|X_k| \le |Y_k|$ $\mu_k$-a.e., then
$X = o_{\mathbb{P}}(r)$. -/
theorem IsLittleOInProbabilityAt.of_ae_abs_le [∀ k, IsFiniteMeasure (μ k)]
    (hY : IsLittleOInProbabilityAt l μ Y r)
    (hXY : ∀ᶠ k in l, ∀ᵐ ω ∂(μ k), |X k ω| ≤ |Y k ω|) :
    IsLittleOInProbabilityAt l μ X r := by
  intro δ hδ
  refine tendsto_nonneg_le_zero (fun _ ↦ measureReal_nonneg) (hXY.mono fun k hae ↦ ?_) (hY δ hδ)
  have hsub : {ω | δ * |r k| < |X k ω|} ⊆
      {ω | δ * |r k| < |Y k ω|} ∪ {ω | ¬(|X k ω| ≤ |Y k ω|)} := fun ω hω ↦ by
    by_cases hle : |X k ω| ≤ |Y k ω|
    · exact Or.inl (lt_of_lt_of_le (show δ * |r k| < |X k ω| from hω) hle)
    · exact Or.inr hle
  have hnull : (μ k).real {ω | ¬(|X k ω| ≤ |Y k ω|)} = 0 := by
    rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Product closure $o_{\mathbb{P}}(r) \cdot O_{\mathbb{P}}(s) = o_{\mathbb{P}}(r \cdot s)$ under
finite measures. -/
theorem IsLittleOInProbabilityAt.mul_isBigO [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProbabilityAt l μ X r) (hY : IsBigOInProbabilityAt l μ Y s) :
    IsLittleOInProbabilityAt l μ (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) := by
  intro δ hδ
  refine tendsto_zero_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) fun ε hε ↦ ?_
  obtain ⟨M, hM, htailY⟩ := hY (ε / 2) (half_pos hε)
  have htailX : ∀ᶠ k in l, (μ k).real {ω | (δ / M) * |r k| < |X k ω|} ≤ ε / 2 :=
    ((hX (δ / M) (div_pos hδ hM)).eventually (gt_mem_nhds (half_pos hε))).mono
      fun _ hk ↦ le_of_lt hk
  refine (htailX.and htailY).mono fun k ⟨hkX, hkY⟩ ↦ ?_
  have hsub : {ω | δ * |r k * s k| < |X k ω * Y k ω|} ⊆
      {ω | (δ / M) * |r k| < |X k ω|} ∪ {ω | M * |s k| < |Y k ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have hprod :=
      mul_le_mul hmem.1 hmem.2 (abs_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _))
    have heq : (δ / M * |r k|) * (M * |s k|) = δ * |r k * s k| := by
      rw [abs_mul]
      field_simp [hM.ne']
    have hlt : δ * |r k * s k| < |X k ω| * |Y k ω| := by
      simpa only [abs_mul] using (show δ * |r k * s k| < |X k ω * Y k ω| from hω)
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hkX hkY).trans_eq (add_halves ε)))

/-- Scale-upgrade bridge: if $X = O_{\mathbb{P}}(r)$ and $r = o(s)$ along $l$ under finite
measures, then $X = o_{\mathbb{P}}(s)$ along $l$. -/
theorem IsBigOInProbabilityAt.isLittleOInProbabilityAt_of_isLittleO [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProbabilityAt l μ X r) (hrs : r =o[l] s) :
    IsLittleOInProbabilityAt l μ X s := by
  intro δ hδ
  refine tendsto_zero_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) fun ε hε ↦ ?_
  obtain ⟨M, hM, htail⟩ := hX ε hε
  have hbound : ∀ᶠ k in l, |r k| ≤ (δ / M) * |s k| := by
    simpa only [Real.norm_eq_abs] using hrs.bound (div_pos hδ hM)
  refine (htail.and hbound).mono fun k ⟨hk, hle⟩ ↦ ?_
  have hMle : M * |r k| ≤ δ * |s k| := by
    calc M * |r k| ≤ M * ((δ / M) * |s k|) := by gcongr
      _ = δ * |s k| := by field_simp [hM.ne']
  have hsub : {ω | δ * |s k| < |X k ω|} ⊆ {ω | M * |r k| < |X k ω|} := fun ω hω ↦
    lt_of_le_of_lt hMle hω
  exact (measureReal_mono hsub).trans hk

/-- Scale-downgrade bridge: if $X = \Omega_{\mathbb{P}}(s)$ and $r = o(s)$ along $l$ under finite
measures, then $X = \omega_{\mathbb{P}}(r)$ along $l$. -/
theorem IsBigOmegaInProbabilityAt.isLittleOmegaInProbabilityAt_of_isLittleO
    [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOmegaInProbabilityAt l μ X s) (hrs : r =o[l] s) :
    IsLittleOmegaInProbabilityAt l μ X r := by
  intro δ hδ
  refine tendsto_zero_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) fun ε hε ↦ ?_
  obtain ⟨c, hc, htail⟩ := hX ε hε
  have hbound : ∀ᶠ k in l, |r k| ≤ (c / δ) * |s k| := by
    simpa only [Real.norm_eq_abs] using hrs.bound (div_pos hc hδ)
  refine (htail.and hbound).mono fun k ⟨hk, hle⟩ ↦ ?_
  have hδle : δ * |r k| ≤ c * |s k| := by
    calc δ * |r k| ≤ δ * ((c / δ) * |s k|) := by gcongr
      _ = c * |s k| := by field_simp [hδ.ne']
  have hsub : {ω | |X k ω| ≤ δ * |r k|} ⊆ {ω | |X k ω| ≤ c * |s k|} := fun ω hω ↦
    le_trans hω hδle
  exact (measureReal_mono hsub).trans hk

/-- Scale monotonicity of `ProbabilityTheory.IsBigOmegaInProbabilityAt`: if
$X = \Omega_{\mathbb{P}}(r)$ and eventually $C |s_k| \le |r_k|$ for some $C > 0$, then
$X = \Omega_{\mathbb{P}}(s)$. -/
theorem IsBigOmegaInProbabilityAt.mono [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOmegaInProbabilityAt l μ X r)
    (hrs : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in l, C * |s k| ≤ |r k|) :
    IsBigOmegaInProbabilityAt l μ X s := by
  obtain ⟨C, hC, hle⟩ := hrs
  intro ε hε
  obtain ⟨δ, hδ, htail⟩ := hX ε hε
  refine ⟨δ * C, mul_pos hδ hC, (htail.and hle).mono fun k ⟨hk, hCk⟩ ↦ ?_⟩
  have hstep : (δ * C) * |s k| ≤ δ * |r k| := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hCk hδ.le
  have hsub : {ω | |X k ω| ≤ (δ * C) * |s k|} ⊆ {ω | |X k ω| ≤ δ * |r k|} := fun ω hω ↦
    le_trans hω hstep
  exact (measureReal_mono hsub).trans hk

/-- Almost-everywhere eventual lower-domination transfer for
`ProbabilityTheory.IsBigOmegaInProbabilityAt`: if $Y = \Omega_{\mathbb{P}}(r)$ and eventually
$|Y_k| \le |X_k|$ $\mu_k$-a.e., then $X = \Omega_{\mathbb{P}}(r)$. -/
theorem IsBigOmegaInProbabilityAt.of_ae_abs_ge [∀ k, IsFiniteMeasure (μ k)]
    (hY : IsBigOmegaInProbabilityAt l μ Y r)
    (hXY : ∀ᶠ k in l, ∀ᵐ ω ∂(μ k), |Y k ω| ≤ |X k ω|) :
    IsBigOmegaInProbabilityAt l μ X r := by
  intro ε hε
  obtain ⟨δ, hδ, htail⟩ := hY ε hε
  refine ⟨δ, hδ, (htail.and hXY).mono fun k ⟨hk, hae⟩ ↦ ?_⟩
  have hsub : {ω | |X k ω| ≤ δ * |r k|} ⊆
      {ω | |Y k ω| ≤ δ * |r k|} ∪ {ω | ¬(|Y k ω| ≤ |X k ω|)} := fun ω hω ↦ by
    by_cases hle : |Y k ω| ≤ |X k ω|
    · exact Or.inl (hle.trans hω)
    · exact Or.inr hle
  have hnull : (μ k).real {ω | ¬(|Y k ω| ≤ |X k ω|)} = 0 := by
    rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Almost-everywhere eventual absolute-value equality transfer for
`ProbabilityTheory.IsBigThetaInProbabilityAt`. -/
theorem IsBigThetaInProbabilityAt.of_ae_abs_eq [∀ k, IsFiniteMeasure (μ k)]
    (hY : IsBigThetaInProbabilityAt l μ Y r)
    (hXY : ∀ᶠ k in l, ∀ᵐ ω ∂(μ k), |X k ω| = |Y k ω|) :
    IsBigThetaInProbabilityAt l μ X r :=
  ⟨hY.1.of_ae_abs_le (hXY.mono fun _ hae ↦ hae.mono fun _ h ↦ h.le),
    hY.2.of_ae_abs_ge (hXY.mono fun _ hae ↦ hae.mono fun _ h ↦ h.symm.le)⟩

/-- Asymptotic-equivalence invariance of `ProbabilityTheory.IsBigThetaInProbabilityAt`: if
$X = \Theta_{\mathbb{P}}(r)$, $r = O(s)$, and $s = O(r)$ along $l$, then
$X = \Theta_{\mathbb{P}}(s)$. -/
theorem IsBigThetaInProbabilityAt.mono_asymp [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigThetaInProbabilityAt l μ X r) (hrs : r =O[l] s) (hsr : s =O[l] r) :
    IsBigThetaInProbabilityAt l μ X s := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hrs.bound
    exact hX.1.mono (by simpa only [Real.norm_eq_abs] using hC)
  · obtain ⟨C, hC, hle⟩ := hsr.exists_pos
    refine hX.2.mono ⟨C⁻¹, inv_pos.mpr hC, hle.bound.mono fun k hk ↦ ?_⟩
    have hk' : |s k| ≤ C * |r k| := by simpa only [Real.norm_eq_abs] using hk
    calc C⁻¹ * |s k| ≤ C⁻¹ * (C * |r k|) := by gcongr
      _ = |r k| := inv_mul_cancel_left₀ hC.ne' |r k|

/-- High-probability upper-bound bridge from `ProbabilityTheory.IsLittleOInProbabilityAt`: if
$X = o_{\mathbb{P}}(r)$ and eventually $0 < r_k$ under probability measures, then
$|X_k| < r_k$ holds with high probability along $l$. -/
theorem IsLittleOInProbabilityAt.withHighProbabilityAt_abs_lt [∀ k, IsProbabilityMeasure (μ k)]
    (hX : IsLittleOInProbabilityAt l μ X r) (hr : ∀ᶠ k in l, 0 < r k) :
    WithHighProbabilityAt l μ (fun k ↦ {ω | |X k ω| < r k}) := by
  refine withHighProbabilityAt_of_tendsto_compl_zero ?_
  refine tendsto_nonneg_le_zero (fun _ ↦ measureReal_nonneg) ?_ (hX (1 / 2) (by norm_num))
  refine hr.mono fun k hrk ↦ measureReal_mono fun ω (hω : ¬(|X k ω| < r k)) ↦ ?_
  have hge : r k ≤ |X k ω| := not_lt.mp hω
  rw [mem_ofPred_eq, abs_of_pos hrk]
  linarith

/-- High-probability lower-bound bridge from `ProbabilityTheory.IsLittleOmegaInProbabilityAt`: if
$X = \omega_{\mathbb{P}}(r)$ and eventually $0 < r_k$ under probability measures, then
$r_k \le |X_k|$ holds with high probability along $l$. -/
theorem IsLittleOmegaInProbabilityAt.withHighProbabilityAt_ge [∀ k, IsProbabilityMeasure (μ k)]
    (hX : IsLittleOmegaInProbabilityAt l μ X r) (hr : ∀ᶠ k in l, 0 < r k) :
    WithHighProbabilityAt l μ (fun k ↦ {ω | r k ≤ |X k ω|}) := by
  refine withHighProbabilityAt_of_tendsto_compl_zero ?_
  refine tendsto_nonneg_le_zero (fun _ ↦ measureReal_nonneg) ?_ (hX 1 one_pos)
  refine hr.mono fun k hrk ↦ measureReal_mono fun ω (hω : ¬(r k ≤ |X k ω|)) ↦ ?_
  have hlt : |X k ω| < r k := not_le.mp hω
  rw [mem_ofPred_eq, one_mul, abs_of_pos hrk]
  exact hlt.le

/-- Deterministic embedding into `ProbabilityTheory.IsLittleOInProbabilityAt`: if $f = o(r)$ along
$l$, then the constant random variables $f_k$ satisfy $f = o_{\mathbb{P}}(r)$ along $l$. -/
theorem isLittleOInProbabilityAt_of_deterministic {f : ι → ℝ} (hf : f =o[l] r) :
    IsLittleOInProbabilityAt l μ (fun k _ ↦ f k) r := by
  intro δ hδ
  have hbound : ∀ᶠ k in l, |f k| ≤ δ * |r k| := by
    simpa only [Real.norm_eq_abs] using hf.bound hδ
  refine tendsto_const_nhds.congr' (hbound.mono fun k hk ↦ ?_)
  have hempty : {ω : Ω k | δ * |r k| < |f k|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact hk
  simp [hempty]

/-- Deterministic embedding into `ProbabilityTheory.IsBigThetaInProbabilityAt`: if $f = O(r)$,
$r = O(f)$, and eventually $r_k \ne 0$ along $l$, then the constant random variables $f_k$ satisfy
$f = \Theta_{\mathbb{P}}(r)$ along $l$. -/
theorem isBigThetaInProbabilityAt_of_deterministic {f : ι → ℝ}
    (hfr : f =O[l] r) (hrf : r =O[l] f) (hr : ∀ᶠ k in l, r k ≠ 0) :
    IsBigThetaInProbabilityAt l μ (fun k _ ↦ f k) r := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hfr.bound
    exact isBigOInProbabilityAt_of_eventually_le
      (hC.mono fun k hk ↦ Eventually.of_forall fun _ ↦ by simpa only [Real.norm_eq_abs] using hk)
  · intro ε hε
    obtain ⟨C, hC, hle⟩ := hrf.exists_pos
    refine ⟨(2 * C)⁻¹, by positivity, (hle.bound.and hr).mono fun k ⟨hk, hrk⟩ ↦ ?_⟩
    have hrpos : 0 < |r k| := abs_pos.mpr hrk
    have hk' : |r k| ≤ C * |f k| := by simpa only [Real.norm_eq_abs] using hk
    have hempty : {ω : Ω k | |f k| ≤ (2 * C)⁻¹ * |r k|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      by_contra hle'
      push Not at hle'
      have hbad : |r k| ≤ C * ((2 * C)⁻¹ * |r k|) :=
        hk'.trans (mul_le_mul_of_nonneg_left hle' hC.le)
      have hhalf : C * ((2 * C)⁻¹ * |r k|) = |r k| / 2 := by field_simp [hC.ne']
      linarith
    rw [hempty, measureReal_empty]
    exact hε.le

/-- Markov's inequality bridge to `ProbabilityTheory.IsBigOInProbabilityAt`: if $|X_k|$ is
eventually integrable and $\int |X_k| \, d\mu_k \le C |r_k|$ eventually along $l$ under finite
measures, then $X = O_{\mathbb{P}}(r)$ along $l$. -/
theorem isBigOInProbabilityAt_of_ae_nonneg_integral_le [∀ k, IsFiniteMeasure (μ k)]
    (hint : ∀ᶠ k in l, Integrable (fun ω ↦ |X k ω|) (μ k))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in l, ∫ ω, |X k ω| ∂(μ k) ≤ C * |r k|) :
    IsBigOInProbabilityAt l μ X r := by
  obtain ⟨C, hC, hle⟩ := hbound
  intro ε hε
  refine ⟨C / ε, div_pos hC hε, (hint.and hle).mono fun k ⟨hintk, hlek⟩ ↦ ?_⟩
  by_cases hrk : r k = 0
  · have hzero : ∫ ω, |X k ω| ∂(μ k) = 0 :=
      le_antisymm (by simpa [hrk] using hlek) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hae : (fun ω ↦ |X k ω|) =ᵐ[μ k] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hintk).mp hzero
    have hnull : (μ k) {ω | (C / ε) * |r k| < |X k ω|} = 0 := by
      refine measure_mono_null (fun ω (hω : (C / ε) * |r k| < |X k ω|) ↦ ?_) (ae_iff.mp hae)
      simp only [hrk, abs_zero, mul_zero] at hω
      simp only [Pi.zero_apply, mem_ofPred_eq]
      exact hω.ne'
    simp [measureReal_def, hnull, hε.le]
  · have hrpos : 0 < |r k| := abs_pos.mpr hrk
    have hMpos : 0 < (C / ε) * |r k| := mul_pos (div_pos hC hε) hrpos
    have hmarkov : (C / ε) * |r k| * (μ k).real {ω | (C / ε) * |r k| ≤ |X k ω|} ≤
        ∫ ω, |X k ω| ∂(μ k) := by
      have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hintk ((C / ε) * |r k|)
      simpa only [measureReal_def] using h
    have hle_eps : (μ k).real {ω | (C / ε) * |r k| ≤ |X k ω|} ≤ ε := by
      have h1 : (C / ε) * |r k| * (μ k).real {ω | (C / ε) * |r k| ≤ |X k ω|} ≤ C * |r k| :=
        hmarkov.trans hlek
      have h2 : C * |r k| = (C / ε) * |r k| * ε := by field_simp [hε.ne']
      rw [h2] at h1
      exact le_of_mul_le_mul_left h1 hMpos
    have hsub : {ω | (C / ε) * |r k| < |X k ω|} ⊆ {ω | (C / ε) * |r k| ≤ |X k ω|} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    exact (measureReal_mono hsub).trans hle_eps

/-- Second-moment Markov bridge to `ProbabilityTheory.IsBigOInProbabilityAt`: if eventually
$X_k^2$ is $\mu_k$-integrable and $\int X_k^2 \, d\mu_k \le C r_k^2$ along $l$, then
$X = O_{\mathbb{P}}(r)$ along $l$. -/
theorem isBigOInProbabilityAt_of_second_moment_le {C : ℝ}
    (h_int : ∀ᶠ k in l, Integrable (fun ω ↦ (X k ω) ^ 2) (μ k))
    (h_bound : ∀ᶠ k in l, ∫ ω, (X k ω) ^ 2 ∂(μ k) ≤ C * (r k) ^ 2) :
    IsBigOInProbabilityAt l μ X r := fun ε hε ↦ by
  let C₀ : ℝ := max C 0
  let M : ℝ := Real.sqrt (C₀ / ε) + 1
  refine ⟨M, by positivity, (h_int.and h_bound).mono fun k ⟨hintk, hbk⟩ ↦ ?_⟩
  rcases eq_or_ne (r k) 0 with hr0 | hr_ne
  · have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hintk).mp (le_antisymm (by simpa [hr0] using hbk) (integral_nonneg fun _ ↦ sq_nonneg _))
    have hnull : (μ k) {ω | M * |r k| < |X k ω|} = 0 :=
      measure_mono_null (fun ω hω ↦ pow_ne_zero 2 <| abs_pos.mp <| by
        simpa [hr0] using (show M * |r k| < |X k ω| from hω)) (ae_iff.mp hae)
    simp [Measure.real, hnull, hε.le]
  · set c : ℝ := (M * |r k|) ^ 2
    have hc : 0 < c := by positivity
    have hfin : (μ k) {ω | c ≤ (X k ω) ^ 2} ≠ ∞ := fun htop ↦ by
      have hmul := lt_of_le_of_lt (mul_le_mul_right (measure_mono
        (show {ω | c ≤ (X k ω) ^ 2} ⊆
            {ω | ENNReal.ofReal c ≤ ENNReal.ofReal ((X k ω) ^ 2)} from
          fun _ hω ↦ ENNReal.ofReal_le_ofReal hω)) _) ((mul_meas_ge_le_lintegral₀
        hintk.aemeasurable.ennreal_ofReal (ENNReal.ofReal c)).trans_lt (by
          simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hintk.2))
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hmul
      exact lt_irrefl _ hmul
    have hsub : {ω | M * |r k| < |X k ω|} ⊆ {ω | c ≤ (X k ω) ^ 2} := fun ω hω ↦ by
      simpa [c, sq_abs] using pow_le_pow_left₀ (by positivity)
        (le_of_lt (show M * |r k| < |X k ω| from hω)) 2
    have h1 : c * (μ k).real {ω | M * |r k| < |X k ω|} ≤ C₀ * (r k) ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hc.le).trans
        ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hintk c).trans (hbk.trans (by gcongr; exact le_max_left C 0)))
    have hM2 : C₀ ≤ M ^ 2 * ε := (div_le_iff₀ hε).mp <|
      (Real.sq_sqrt (div_nonneg (le_max_right C 0) hε.le)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
    have hC₀_le : C₀ * (r k) ^ 2 ≤ ε * c :=
      (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)).trans_eq (by simp [c, mul_pow, sq_abs]; ring)
    exact le_of_mul_le_mul_left (by linarith) hc

end StochasticOrderCalculus

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Separation witness on `Measure.dirac`: the constant sequence $1$ at scale $1$ satisfies
$1 = O_{\mathbb{P}}(1)$ along `Filter.atTop`, but not $1 = o_{\mathbb{P}}(1)$. -/
theorem isBigOInProbabilityAt_and_not_isLittleOInProbabilityAt_dirac :
    IsBigOInProbabilityAt atTop (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit))
      (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) ∧
    ¬ IsLittleOInProbabilityAt atTop (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit))
      (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) := by
  refine ⟨?_, ?_⟩
  · exact isBigOInProbabilityAt_of_eventually_le (C := 1)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
  · intro hlo
    have h12 : Tendsto (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit).real
        {ω : Unit | (1 / 2 : ℝ) * |(1 : ℝ)| < |(1 : ℝ)|}) atTop (nhds 0) :=
      hlo (1 / 2) (by norm_num)
    have hconst : (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit).real
        {ω : Unit | (1 / 2 : ℝ) * |(1 : ℝ)| < |(1 : ℝ)|}) = fun _ ↦ (1 : ℝ) := by
      funext n
      have hset : {ω : Unit | (1 / 2 : ℝ) * |(1 : ℝ)| < |(1 : ℝ)|} = Set.univ := by
        ext ω
        norm_num
      rw [hset, probReal_univ]
    rw [hconst] at h12
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h12
    norm_num at h01

/-- Non-vacuity witness for `ProbabilityTheory.IsBigThetaInProbabilityAt`: the deterministic
sequence $(n + 1)$ satisfies $(n + 1) = \Theta_{\mathbb{P}}(n)$ along `Filter.atTop` under
`Measure.dirac ()`. -/
theorem isBigThetaInProbabilityAt_nat_succ_dirac :
    IsBigThetaInProbabilityAt atTop (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit))
      (fun n _ ↦ (n : ℝ) + 1) (fun n ↦ (n : ℝ)) := by
  refine isBigThetaInProbabilityAt_of_deterministic ?_ ?_ ?_
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    linarith
  · exact eventually_atTop.mpr ⟨1, fun n hn ↦ Nat.cast_ne_zero.mpr (by omega)⟩

/-- Non-vacuity witness for `ProbabilityTheory.WithHighProbabilityAt`: under the uniform
probability measure on `Fin (n + 1)`, the proper event $\{i \mid i < n\}$ has probability
$n / (n + 1)$ and holds with high probability as $n \to \infty$. -/
theorem withHighProbabilityAt_fin_uniform :
    WithHighProbabilityAt atTop
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin (n + 1)))))
      (fun n ↦ {i : Fin (n + 1) | i.val < n}) := by
  rw [withHighProbabilityAt_iff]
  have hval : (fun n : ℕ ↦
      ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin (n + 1)))).real
        {i : Fin (n + 1) | i.val < n})) =
      fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) := by
    funext n
    have hset : {i : Fin (n + 1) | i.val < n} =
        ((Finset.univ.erase (Fin.last n) : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
      ext i
      have hi : i.val < n + 1 := i.isLt
      simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
        ne_eq, Fin.ext_iff, Fin.val_last]
      omega
    have hcard : (Finset.univ.erase (Fin.last n) : Finset (Fin (n + 1))).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hset, measureReal_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.count_apply_finset', hcard, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    · push_cast
      ring
    · exact MeasurableSet.of_discrete
  rw [hval]
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [hpos.ne']
  ring

end Witnesses

end ProbabilityTheory
