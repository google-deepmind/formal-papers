/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# One-Dimensional Max-Affine Functions, Finite-Choice Envelopes, and Monotonicity

Reusable convex-analysis and comparative-statics infrastructure on `ℝ` covering:

- one-dimensional finite max-affine convex piecewise-linear functions
  (`Optimization.ComparativeStatics.IsFiniteMaxAffine`), closure under affine maps, constants,
  addition, nonnegative scaling, finite sums, finite maxima, and affine precomposition, together
  with global convexity, continuity, and differentiability outside a finite set of pairwise affine
  crossing points;
- the finite-choice envelope theorem (Milgrom–Segal finite-action case) identifying the derivative
  of a finite pointwise supremum or infimum at any point of differentiability with the derivative
  of an attaining branch;
- monotonicity and antitonicity of a continuous function on a convex real interval from
  nonnegative or nonpositive derivatives outside an arbitrary finite exception set;
- concrete positive and sharpness witnesses (`|x|`, `-|x|`, and the Heaviside step function).

## Main declarations

- **Finite max-affine functions**: `Optimization.ComparativeStatics.IsFiniteMaxAffine`,
  `Optimization.ComparativeStatics.isFiniteMaxAffine_def`,
  `Optimization.ComparativeStatics.isFiniteMaxAffine_iff`,
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.congr`,
  `Optimization.ComparativeStatics.isFiniteMaxAffine_affine`,
  `Optimization.ComparativeStatics.isFiniteMaxAffine_const`,
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.add`,
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.smul_nonneg`,
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.max`,
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.sum`,
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.sup'`,
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.comp_affine`.
- **Regularity of finite max-affine functions**:
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.convexOn`,
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.continuous`,
  `Optimization.ComparativeStatics.IsFiniteMaxAffine.exists_finite_differentiableAt`.
- **Finite-choice envelope theorem**:
  `Optimization.ComparativeStatics.hasDerivAt_finsetSup_of_isMax`,
  `Optimization.ComparativeStatics.hasDerivAt_finsetInf_of_isMin`.
- **Monotonicity off a finite exception set**:
  `Optimization.ComparativeStatics.antitoneOn_of_continuousOn_of_deriv_nonpos_compl_finite`,
  `Optimization.ComparativeStatics.monotoneOn_of_continuousOn_of_deriv_nonneg_compl_finite`.
- **Concrete positive and sharpness witnesses**:
  `Optimization.ComparativeStatics.isFiniteMaxAffine_abs`,
  `Optimization.ComparativeStatics.abs_not_differentiableAt_zero_and_differentiableAt_compl`,
  `Optimization.ComparativeStatics.not_isFiniteMaxAffine_neg_abs`,
  `Optimization.ComparativeStatics.step_hasDerivAt_nonpos_compl_zero_and_not_antitoneOn`.

## References

* Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, Matteo
  Giaretti, *Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
  Observed Markov Decision Process*, arXiv:2607.06816 (2026) (source licensed under CC BY 4.0).
-/

namespace Optimization.ComparativeStatics

open scoped Topology

/-! ### One-dimensional finite max-affine functions -/

section FiniteMaxAffine

/-- A real function `f : ℝ → ℝ` is *finite max-affine* if it equals the pointwise maximum of a
nonempty finite family of affine functions `x ↦ p.1 * x + p.2`. -/
@[expose] public def IsFiniteMaxAffine (f : ℝ → ℝ) : Prop :=
  ∃ (s : Finset (ℝ × ℝ)) (hne : s.Nonempty), ∀ x : ℝ, f x = s.sup' hne fun p ↦ p.1 * x + p.2

/-- Definitional equality for `IsFiniteMaxAffine`. -/
public theorem isFiniteMaxAffine_def (f : ℝ → ℝ) :
    IsFiniteMaxAffine f =
      (∃ (s : Finset (ℝ × ℝ)) (hne : s.Nonempty),
        ∀ x : ℝ, f x = s.sup' hne fun p ↦ p.1 * x + p.2) := rfl

/-- Logical equivalence unfolding `IsFiniteMaxAffine`. -/
public theorem isFiniteMaxAffine_iff (f : ℝ → ℝ) :
    IsFiniteMaxAffine f ↔
      ∃ (s : Finset (ℝ × ℝ)) (hne : s.Nonempty),
        ∀ x : ℝ, f x = s.sup' hne fun p ↦ p.1 * x + p.2 := Iff.rfl

/-- `IsFiniteMaxAffine` is preserved by pointwise equality of functions. -/
public theorem IsFiniteMaxAffine.congr {f g : ℝ → ℝ}
    (hf : IsFiniteMaxAffine f) (hfg : ∀ x, f x = g x) :
    IsFiniteMaxAffine g := by
  obtain ⟨s, hne, hfx⟩ := hf
  exact ⟨s, hne, fun x ↦ (hfg x).symm.trans (hfx x)⟩

/-- Every one-dimensional affine function `x ↦ m * x + b` is finite max-affine. -/
public theorem isFiniteMaxAffine_affine (m b : ℝ) : IsFiniteMaxAffine (fun x ↦ m * x + b) :=
  ⟨{(m, b)}, Finset.singleton_nonempty (m, b), fun x ↦ by simp⟩

/-- Every constant function `x ↦ c` is finite max-affine. -/
public theorem isFiniteMaxAffine_const (c : ℝ) : IsFiniteMaxAffine (fun _ ↦ c) :=
  (isFiniteMaxAffine_affine 0 c).congr fun x ↦ by simp

/-- The pointwise sum of two finite max-affine functions is finite max-affine. -/
public theorem IsFiniteMaxAffine.add {f g : ℝ → ℝ}
    (hf : IsFiniteMaxAffine f) (hg : IsFiniteMaxAffine g) :
    IsFiniteMaxAffine (fun x ↦ f x + g x) := by
  classical
  obtain ⟨s, hs, hfx⟩ := hf
  obtain ⟨t, ht, hgx⟩ := hg
  let u : Finset (ℝ × ℝ) := (s ×ˢ t).image fun pq ↦ (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)
  have hu : u.Nonempty := (hs.product ht).image _
  refine ⟨u, hu, fun x ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp, hpx⟩ := Finset.exists_mem_eq_sup' hs fun p ↦ p.1 * x + p.2
    obtain ⟨q, hq, hqx⟩ := Finset.exists_mem_eq_sup' ht fun q ↦ q.1 * x + q.2
    have hmem : (p.1 + q.1, p.2 + q.2) ∈ u :=
      Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩
    calc
      f x + g x = (p.1 * x + p.2) + (q.1 * x + q.2) := by rw [hfx x, hgx x, hpx, hqx]
      _ = (p.1 + q.1) * x + (p.2 + q.2) := by ring
      _ ≤ u.sup' hu fun r ↦ r.1 * x + r.2 :=
        Finset.le_sup' (f := fun r : ℝ × ℝ ↦ r.1 * x + r.2) hmem
  · refine Finset.sup'_le hu _ fun r hr ↦ ?_
    rcases Finset.mem_image.1 hr with ⟨⟨p, q⟩, hpq, rfl⟩
    rcases Finset.mem_product.1 hpq with ⟨hp, hq⟩
    calc
      (p.1 + q.1) * x + (p.2 + q.2) = (p.1 * x + p.2) + (q.1 * x + q.2) := by ring
      _ ≤ (s.sup' hs fun p' ↦ p'.1 * x + p'.2) + (t.sup' ht fun q' ↦ q'.1 * x + q'.2) :=
        add_le_add (Finset.le_sup' (f := fun p' : ℝ × ℝ ↦ p'.1 * x + p'.2) hp)
          (Finset.le_sup' (f := fun q' : ℝ × ℝ ↦ q'.1 * x + q'.2) hq)
      _ = f x + g x := by rw [hfx x, hgx x]

/-- Scaling a finite max-affine function by a nonnegative scalar preserves `IsFiniteMaxAffine`. -/
public theorem IsFiniteMaxAffine.smul_nonneg {f : ℝ → ℝ} (hf : IsFiniteMaxAffine f) {c : ℝ}
    (hc : 0 ≤ c) : IsFiniteMaxAffine (fun x ↦ c * f x) := by
  classical
  obtain ⟨s, hs, hfx⟩ := hf
  let u : Finset (ℝ × ℝ) := s.image fun p ↦ (c * p.1, c * p.2)
  have hu : u.Nonempty := hs.image _
  refine ⟨u, hu, fun x ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp, hpx⟩ := Finset.exists_mem_eq_sup' hs fun p ↦ p.1 * x + p.2
    have hmem : (c * p.1, c * p.2) ∈ u := Finset.mem_image.2 ⟨p, hp, rfl⟩
    calc
      c * f x = c * (p.1 * x + p.2) := by rw [hfx x, hpx]
      _ = c * p.1 * x + c * p.2 := by ring
      _ ≤ u.sup' hu fun r ↦ r.1 * x + r.2 :=
        Finset.le_sup' (f := fun r : ℝ × ℝ ↦ r.1 * x + r.2) hmem
  · refine Finset.sup'_le hu _ fun r hr ↦ ?_
    rcases Finset.mem_image.1 hr with ⟨p, hp, rfl⟩
    calc
      c * p.1 * x + c * p.2 = c * (p.1 * x + p.2) := by ring
      _ ≤ c * (s.sup' hs fun p' ↦ p'.1 * x + p'.2) :=
        mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun p' : ℝ × ℝ ↦ p'.1 * x + p'.2) hp) hc
      _ = c * f x := by rw [hfx x]

/-- The pointwise maximum of two finite max-affine functions is finite max-affine. -/
public theorem IsFiniteMaxAffine.max {f g : ℝ → ℝ}
    (hf : IsFiniteMaxAffine f) (hg : IsFiniteMaxAffine g) :
    IsFiniteMaxAffine (fun x ↦ max (f x) (g x)) := by
  classical
  obtain ⟨s, hs, hfx⟩ := hf
  obtain ⟨t, ht, hgx⟩ := hg
  refine ⟨s ∪ t, hs.mono Finset.subset_union_left, fun x ↦ ?_⟩
  rw [Finset.sup'_union hs ht, ← hfx x, ← hgx x]

/-- Any finite sum of finite max-affine functions is finite max-affine. -/
public theorem IsFiniteMaxAffine.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsFiniteMaxAffine (f i)) :
    IsFiniteMaxAffine (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (isFiniteMaxAffine_const 0).congr fun _ ↦ by simp
  | @insert a t ha ih =>
    have hfa : IsFiniteMaxAffine (f a) := hf a (Finset.mem_insert_self a t)
    have hft : IsFiniteMaxAffine (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.add hft).congr fun x ↦ by rw [Finset.sum_insert ha]

/-- Any nonempty finite pointwise supremum of finite max-affine functions is finite max-affine. -/
public theorem IsFiniteMaxAffine.sup' {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IsFiniteMaxAffine (f i)) :
    IsFiniteMaxAffine (fun x ↦ s.sup' hne fun i ↦ f i x) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact (hf a (Finset.mem_singleton_self a)).congr fun x ↦ by simp
  | cons a t ha ht ih =>
    have hfa : IsFiniteMaxAffine (f a) := hf a (Finset.mem_cons_self a t)
    have hft : IsFiniteMaxAffine (fun x ↦ t.sup' ht fun i ↦ f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact (hfa.max hft).congr fun x ↦ by rw [Finset.sup'_cons ht]

/-- Precomposing a finite max-affine function with a one-dimensional affine map preserves
`IsFiniteMaxAffine`. -/
public theorem IsFiniteMaxAffine.comp_affine {f : ℝ → ℝ} (hf : IsFiniteMaxAffine f) (a b : ℝ) :
    IsFiniteMaxAffine (fun x ↦ f (a * x + b)) := by
  classical
  obtain ⟨s, hs, hfx⟩ := hf
  let u : Finset (ℝ × ℝ) := s.image fun p ↦ (p.1 * a, p.1 * b + p.2)
  have hu : u.Nonempty := hs.image _
  refine ⟨u, hu, fun x ↦ ?_⟩
  dsimp only
  rw [hfx (a * x + b), Finset.sup'_image (hs := hu)]
  refine Finset.sup'_congr hs rfl fun p _ ↦ ?_
  dsimp only [Function.comp_apply]
  ring

/-- Every finite max-affine function is convex on `Set.univ`. -/
public theorem IsFiniteMaxAffine.convexOn {f : ℝ → ℝ} (hf : IsFiniteMaxAffine f) :
    ConvexOn ℝ Set.univ f := by
  obtain ⟨s, hne, hfx⟩ := hf
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [hfx (a * x + b * y)]
  refine Finset.sup'_le hne _ fun p hp ↦ ?_
  have hlin : p.1 * (a * x + b * y) + p.2 = a * (p.1 * x + p.2) + b * (p.1 * y + p.2) := by
    linear_combination -p.2 * hab
  rw [hlin]
  refine add_le_add ?_ ?_
  · rw [hfx x]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun q : ℝ × ℝ ↦ q.1 * x + q.2) hp) ha
  · rw [hfx y]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun q : ℝ × ℝ ↦ q.1 * y + q.2) hp) hb

/-- Every finite max-affine function is globally continuous. -/
public theorem IsFiniteMaxAffine.continuous {f : ℝ → ℝ} (hf : IsFiniteMaxAffine f) :
    Continuous f := by
  obtain ⟨s, hne, hfx⟩ := hf
  have hfeq : f = fun x ↦ s.sup' hne fun p ↦ p.1 * x + p.2 := funext hfx
  rw [hfeq]
  exact Continuous.finset_sup'_apply hne fun p _ ↦
    (continuous_const.mul continuous_id).add continuous_const

/-- Every finite max-affine function is differentiable outside a finite exception set (given by
the pairwise crossing points of affine branches with distinct slopes). -/
public theorem IsFiniteMaxAffine.exists_finite_differentiableAt {f : ℝ → ℝ}
    (hf : IsFiniteMaxAffine f) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, DifferentiableAt ℝ f x := by
  classical
  obtain ⟨s, hne, hfx⟩ := hf
  let crossings : Finset ℝ :=
    ((s ×ˢ s).filter fun pq ↦ pq.1.1 ≠ pq.2.1).image fun pq ↦
      (pq.2.2 - pq.1.2) / (pq.1.1 - pq.2.1)
  refine ⟨(crossings : Set ℝ), crossings.finite_toSet, fun x hx ↦ ?_⟩
  obtain ⟨p, hp, hpx⟩ := Finset.exists_mem_eq_sup' hne fun q ↦ q.1 * x + q.2
  have hle_all : ∀ q ∈ s, ∀ᶠ y in 𝓝 x, q.1 * y + q.2 ≤ p.1 * y + p.2 := by
    intro q hq
    have hqx_le : q.1 * x + q.2 ≤ p.1 * x + p.2 := by
      rw [← hpx]
      exact Finset.le_sup' (f := fun r : ℝ × ℝ ↦ r.1 * x + r.2) hq
    by_cases hsl : p.1 = q.1
    · have hq2 : q.2 ≤ p.2 := by rw [← hsl] at hqx_le; linarith
      exact Filter.Eventually.of_forall fun y ↦ by rw [hsl]; linarith
    · have hqx_ne : q.1 * x + q.2 ≠ p.1 * x + p.2 := by
        intro heq
        have hsub : p.1 - q.1 ≠ 0 := sub_ne_zero.2 hsl
        have hx_eq : x = (q.2 - p.2) / (p.1 - q.1) := by
          rw [eq_div_iff hsub]
          linarith
        apply hx
        rw [Finset.mem_coe]
        refine Finset.mem_image.2 ⟨(p, q), ?_, hx_eq.symm⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hsl⟩
      have hqx_lt : q.1 * x + q.2 < p.1 * x + p.2 := lt_of_le_of_ne hqx_le hqx_ne
      have hcont_q : ContinuousAt (fun y : ℝ ↦ q.1 * y + q.2) x :=
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt
      have hcont_p : ContinuousAt (fun y : ℝ ↦ p.1 * y + p.2) x :=
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt
      exact (hcont_q.eventually_lt hcont_p hqx_lt).mono fun _ hy ↦ hy.le
  have hfeq : f =ᶠ[𝓝 x] fun y : ℝ ↦ p.1 * y + p.2 := by
    refine ((Finset.eventually_all s).2 hle_all).mono fun y hy ↦ ?_
    rw [hfx y]
    exact le_antisymm (Finset.sup'_le hne _ hy)
      (Finset.le_sup' (f := fun r : ℝ × ℝ ↦ r.1 * y + r.2) hp)
  have hdiff_p : DifferentiableAt ℝ (fun y : ℝ ↦ p.1 * y + p.2) x :=
    (((hasDerivAt_id x).const_mul p.1).add_const p.2).differentiableAt
  exact hfeq.differentiableAt_iff.2 hdiff_p

end FiniteMaxAffine

/-! ### Finite-choice envelope theorem -/

section EnvelopeTheorem

/-- Finite-choice envelope theorem (Milgrom–Segal finite-action case, supremum form): if a finite
pointwise maximum `g x = s.sup' hne (fun i ↦ f i x)` is differentiable at `x₀`, and an active
branch `i₀ ∈ s` attains the maximum at `x₀` with derivative `d`, then `g` has derivative `d` at
`x₀`. -/
public theorem hasDerivAt_finsetSup_of_isMax
    {ι : Type*} {s : Finset ι} (hne : s.Nonempty) {f : ι → ℝ → ℝ}
    {i₀ : ι} (hi₀ : i₀ ∈ s) {x₀ d : ℝ}
    (hmax : f i₀ x₀ = s.sup' hne fun i ↦ f i x₀)
    (hf : HasDerivAt (f i₀) d x₀)
    (hg : DifferentiableAt ℝ (fun x ↦ s.sup' hne fun i ↦ f i x) x₀) :
    HasDerivAt (fun x ↦ s.sup' hne fun i ↦ f i x) d x₀ := by
  have hmin : IsLocalMin (fun x ↦ (s.sup' hne fun i ↦ f i x) - f i₀ x) x₀ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hle : f i₀ x ≤ s.sup' hne fun i ↦ f i x :=
      Finset.le_sup' (f := fun i ↦ f i x) hi₀
    linarith
  have hzero : deriv (fun x ↦ s.sup' hne fun i ↦ f i x) x₀ - d = 0 :=
    hmin.hasDerivAt_eq_zero (hg.hasDerivAt.sub hf)
  have hderiv : deriv (fun x ↦ s.sup' hne fun i ↦ f i x) x₀ = d := sub_eq_zero.1 hzero
  simpa only [hderiv] using hg.hasDerivAt

/-- Finite-choice envelope theorem (infimum form): if a finite pointwise minimum
`g x = s.inf' hne (fun i ↦ f i x)` is differentiable at `x₀`, and an active branch `i₀ ∈ s`
attains the minimum at `x₀` with derivative `d`, then `g` has derivative `d` at `x₀`. -/
public theorem hasDerivAt_finsetInf_of_isMin
    {ι : Type*} {s : Finset ι} (hne : s.Nonempty) {f : ι → ℝ → ℝ}
    {i₀ : ι} (hi₀ : i₀ ∈ s) {x₀ d : ℝ}
    (hmin : f i₀ x₀ = s.inf' hne fun i ↦ f i x₀)
    (hf : HasDerivAt (f i₀) d x₀)
    (hg : DifferentiableAt ℝ (fun x ↦ s.inf' hne fun i ↦ f i x) x₀) :
    HasDerivAt (fun x ↦ s.inf' hne fun i ↦ f i x) d x₀ := by
  have hmax : IsLocalMax (fun x ↦ (s.inf' hne fun i ↦ f i x) - f i₀ x) x₀ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hge : s.inf' hne (fun i ↦ f i x) ≤ f i₀ x :=
      Finset.inf'_le (f := fun i ↦ f i x) hi₀
    linarith
  have hzero : deriv (fun x ↦ s.inf' hne fun i ↦ f i x) x₀ - d = 0 :=
    hmax.hasDerivAt_eq_zero (hg.hasDerivAt.sub hf)
  have hderiv : deriv (fun x ↦ s.inf' hne fun i ↦ f i x) x₀ = d := sub_eq_zero.1 hzero
  simpa only [hderiv] using hg.hasDerivAt

end EnvelopeTheorem

/-! ### Monotonicity off a finite exception set -/

section MonotonicityFiniteExceptions

/-- Induction step on a closed interval `[a, b]` with finitely many interior exception points. -/
private lemma le_of_continuousOn_Icc_of_deriv_nonpos_compl_finset
    {g : ℝ → ℝ} (F : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn g (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, x ∉ F → ∃ d ≤ 0, HasDerivAt g d x) →
      g b ≤ g a := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro a b hab hg hderiv
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc a b)) := by
      intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d, _, hd⟩ := hderiv x hx (by simp)
      exact hd.differentiableAt.differentiableWithinAt
    have hnonpos : ∀ x ∈ interior (Set.Icc a b), deriv g x ≤ 0 := by
      intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d, hd0, hd⟩ := hderiv x hx (by simp)
      rwa [hd.deriv]
    exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hg hdiff hnonpos
      (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab
  | @insert c s hc ih =>
    intro a b hab hg hderiv
    by_cases hcab : c ∈ Set.Ioo a b
    · have hac : g c ≤ g a := by
        refine ih hcab.1.le (hg.mono (Set.Icc_subset_Icc_right hcab.2.le)) fun x hx hxs ↦ ?_
        have hne : x ≠ c := ne_of_lt hx.2
        exact hderiv x ⟨hx.1, lt_trans hx.2 hcab.2⟩
          (by simp only [Finset.mem_insert, not_or]; exact ⟨hne, hxs⟩)
      have hcb : g b ≤ g c := by
        refine ih hcab.2.le (hg.mono (Set.Icc_subset_Icc_left hcab.1.le)) fun x hx hxs ↦ ?_
        have hne : x ≠ c := ne_of_gt hx.1
        exact hderiv x ⟨lt_trans hcab.1 hx.1, hx.2⟩
          (by simp only [Finset.mem_insert, not_or]; exact ⟨hne, hxs⟩)
      exact le_trans hcb hac
    · refine ih hab hg fun x hx hxs ↦ ?_
      have hne : x ≠ c := fun hxc ↦ hcab (hxc ▸ hx)
      exact hderiv x hx (by simp only [Finset.mem_insert, not_or]; exact ⟨hne, hxs⟩)

/-- A continuous function on a convex real interval `I` whose derivative exists and is nonpositive
outside a finite exception set `E` is antitone on `I`. -/
public theorem antitoneOn_of_continuousOn_of_deriv_nonpos_compl_finite
    {I E : Set ℝ} {g : ℝ → ℝ}
    (hI : Convex ℝ I) (hg : ContinuousOn g I) (hE : E.Finite)
    (hderiv : ∀ x ∈ I \ E, ∃ d ≤ 0, HasDerivAt g d x) :
    AntitoneOn g I := by
  classical
  intro a ha b hb hab
  have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
  refine le_of_continuousOn_Icc_of_deriv_nonpos_compl_finset hE.toFinset hab (hg.mono hsub)
    fun x hx hxF ↦ ?_
  have hxE : x ∉ E := by
    simpa only [Set.Finite.mem_toFinset] using hxF
  exact hderiv x ⟨hsub ⟨hx.1.le, hx.2.le⟩, hxE⟩

/-- A continuous function on a convex real interval `I` whose derivative exists and is nonnegative
outside a finite exception set `E` is monotone on `I`. -/
public theorem monotoneOn_of_continuousOn_of_deriv_nonneg_compl_finite
    {I E : Set ℝ} {g : ℝ → ℝ}
    (hI : Convex ℝ I) (hg : ContinuousOn g I) (hE : E.Finite)
    (hderiv : ∀ x ∈ I \ E, ∃ d, 0 ≤ d ∧ HasDerivAt g d x) :
    MonotoneOn g I := by
  have hanti : AntitoneOn (fun x ↦ -g x) I := by
    refine antitoneOn_of_continuousOn_of_deriv_nonpos_compl_finite hI hg.neg hE fun x hx ↦ ?_
    obtain ⟨d, hd0, hd⟩ := hderiv x hx
    exact ⟨-d, neg_nonpos.2 hd0, hd.neg⟩
  intro a ha b hb hab
  exact neg_le_neg_iff.1 (hanti ha hb hab)

end MonotonicityFiniteExceptions

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: the absolute value `x ↦ |x|` is finite max-affine (`max (1 * x + 0)
((-1) * x + 0)`). -/
public theorem isFiniteMaxAffine_abs : IsFiniteMaxAffine (fun x : ℝ ↦ |x|) :=
  ((isFiniteMaxAffine_affine 1 0).max (isFiniteMaxAffine_affine (-1) 0)).congr fun x ↦ by
    simp only [one_mul, add_zero, neg_mul, abs_eq_max_neg]

/-- Positive and sharpness witness for `IsFiniteMaxAffine.exists_finite_differentiableAt` and
`hasDerivAt_finsetSup_of_isMax`: `x ↦ |x|` fails to be differentiable at `0` (where two active
affine branches have distinct slopes `1 ≠ -1`), yet is differentiable at every `x ∉ {0}`. -/
public theorem abs_not_differentiableAt_zero_and_differentiableAt_compl :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 ∧
      ∀ x ∉ ({0} : Set ℝ), DifferentiableAt ℝ (fun x : ℝ ↦ |x|) x := by
  constructor
  · intro hdiff
    let s : Finset Bool := {true, false}
    let branch : Bool → ℝ → ℝ := fun b x ↦ if b then x else -x
    have hne : s.Nonempty := ⟨true, by simp [s]⟩
    have hsup_pt : ∀ x : ℝ, (s.sup' hne fun b ↦ branch b x) = |x| := by
      intro x
      change ({true, false} : Finset Bool).sup' hne (fun b ↦ branch b x) = |x|
      rw [Finset.sup'_insert (Finset.singleton_nonempty false), Finset.sup'_singleton]
      simpa [branch] using (abs_eq_max_neg (a := x)).symm
    have hsup : (fun x : ℝ ↦ s.sup' hne fun b ↦ branch b x) = fun x : ℝ ↦ |x| := funext hsup_pt
    have hdiff' : DifferentiableAt ℝ (fun x : ℝ ↦ s.sup' hne fun b ↦ branch b x) 0 := by
      rwa [hsup]
    have hd1 : HasDerivAt (fun x : ℝ ↦ s.sup' hne fun b ↦ branch b x) 1 0 :=
      hasDerivAt_finsetSup_of_isMax hne (i₀ := true) (by simp [s])
        (by rw [hsup_pt 0]; simp [branch]) (hasDerivAt_id (0 : ℝ)) hdiff'
    have hdm1 : HasDerivAt (fun x : ℝ ↦ s.sup' hne fun b ↦ branch b x) (-1) 0 :=
      hasDerivAt_finsetSup_of_isMax hne (i₀ := false) (by simp [s])
        (by rw [hsup_pt 0]; simp [branch]) (hasDerivAt_id (0 : ℝ)).neg hdiff'
    have hEq : (1 : ℝ) = -1 := hd1.unique hdm1
    norm_num at hEq
  · intro x hx
    have hne0 : x ≠ 0 := by simpa only [Set.mem_singleton_iff] using hx
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have heq : (fun t : ℝ ↦ |t|) =ᶠ[𝓝 x] fun t : ℝ ↦ -t :=
        Filter.Eventually.mono (Iio_mem_nhds hlt) fun t ht ↦ abs_of_neg ht
      exact heq.differentiableAt_iff.2 (hasDerivAt_id x).neg.differentiableAt
    · have heq : (fun t : ℝ ↦ |t|) =ᶠ[𝓝 x] fun t : ℝ ↦ t :=
        Filter.Eventually.mono (Ioi_mem_nhds hgt) fun t ht ↦ abs_of_pos ht
      exact heq.differentiableAt_iff.2 (hasDerivAt_id x).differentiableAt

/-- Sharpness witness for `IsFiniteMaxAffine.smul_nonneg`: the concave function `x ↦ -|x|` is not
finite max-affine, so the nonnegativity hypothesis `0 ≤ c` cannot be dropped. -/
public theorem not_isFiniteMaxAffine_neg_abs : ¬ IsFiniteMaxAffine (fun x : ℝ ↦ -|x|) := by
  intro h
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -|x|) := h.convexOn
  have hineq := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  norm_num at hineq

/-- Sharpness witness for `antitoneOn_of_continuousOn_of_deriv_nonpos_compl_finite`: the
discontinuous step function `t ↦ if t < 0 then 0 else 1` has derivative `0 ≤ 0` everywhere outside
`{0}`, yet is not antitone on `Set.univ`, showing the `ContinuousOn` hypothesis is essential. -/
public theorem step_hasDerivAt_nonpos_compl_zero_and_not_antitoneOn :
    (∀ x ∈ (Set.univ : Set ℝ) \ {0},
        ∃ d ≤ 0, HasDerivAt (fun t : ℝ ↦ if t < 0 then (0 : ℝ) else 1) d x) ∧
      ¬ AntitoneOn (fun t : ℝ ↦ if t < 0 then (0 : ℝ) else 1) Set.univ := by
  constructor
  · intro x hx
    have hne0 : x ≠ 0 := hx.2
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · refine ⟨0, le_rfl, ?_⟩
      have heq : (fun t : ℝ ↦ if t < 0 then (0 : ℝ) else 1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono (Iio_mem_nhds hlt) fun t ht ↦ by simp [ht]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
    · refine ⟨0, le_rfl, ?_⟩
      have heq : (fun t : ℝ ↦ if t < 0 then (0 : ℝ) else 1) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.Eventually.mono (Ioi_mem_nhds hgt) fun t ht ↦ by simp [not_lt.2 ht.le]
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq heq
  · intro hanti
    have hineq := hanti (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num)
    norm_num at hineq

end Witnesses

end Optimization.ComparativeStatics
