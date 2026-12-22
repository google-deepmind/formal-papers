/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Analysis.ConstantSpeed

/-!
# $\mathrm{Lip}_\alpha$-Extension Domains, Hölder Seminorms, and Rectifiable Curve Integrals

This module defines the reusable metric-space infrastructure for global and local
$\alpha$-Hölder classes and seminorms, arc-length line integrals against real-valued densities on
rectifiable curves, $\mathrm{Lip}_\alpha$-extension domains, and the Gehring--Martio curve
integral condition:

- **Global and local $\alpha$-Hölder seminorms** (`PaperLib.Metric.holderQuotientSet`,
  `PaperLib.Metric.holderSeminormOn`, `PaperLib.Metric.IsGlobalHolderOn`,
  `PaperLib.Metric.localHolderQuotientSet`, `PaperLib.Metric.localHolderSeminormOn`,
  `PaperLib.Metric.IsLocalHolderOn`): difference-quotient sets, $\mathbb{R}$-valued seminorms
  (explicitly inserting $0$ so singletons and empty sets evaluate to $0$, and totalized to $0$ via
  `Real.sSup` when unbounded), order characterizations, algebraic calculus (constancy, negation,
  scaling, triangle inequality), comparison with Mathlib's `HolderOnWith` for $\alpha > 0$, and
  the inclusion `PaperLib.Metric.IsGlobalHolderOn.isLocalHolderOn` with
  `PaperLib.Metric.localHolderSeminormOn_le_holderSeminormOn`.
- **Rectifiable density integrals** (`PaperLib.Metric.rectifiableDensityIntegral`): for a
  real-valued density $\rho : X \to \mathbb{R}$ and a curve $\gamma : \mathbb{R} \to X$ over
  $[a, b]$ with $a \le b$ and `BoundedVariationOn γ (Icc a b)`, the interval integral
  $\int_0^L \rho(\tilde{\gamma}(s))\,ds$ along Mathlib's unit-speed `naturalParameterization`
  $\tilde{\gamma}$ of length $L = (\mathrm{eVariationOn}\,\gamma\,[a,b])_{\mathbb{R}}$ (and $0$
  otherwise), together with nonnegativity, monotonicity, congruence, reparameterization invariance,
  interval splitting, and concatenation (`PaperLib.Metric.curveConcat`).
- **$\mathrm{Lip}_\alpha$-extension domains and Gehring--Martio curve condition**
  (`PaperLib.Metric.IsLipAlphaExtensionDomain`, `PaperLib.Metric.HasGehringMartioCurveBound`):
  open connected domains with nonempty frontier on which every locally $\alpha$-Hölder function is
  globally $\alpha$-Hölder with a uniform linear seminorm bound, and the Gehring--Martio
  rectifiable curve integral bound against $\mathrm{infDist}(z, \partial D)^{\alpha - 1}$.

## Main declarations

- `PaperLib.Metric.holderQuotientSet`, `PaperLib.Metric.holderSeminormOn`,
  `PaperLib.Metric.IsGlobalHolderOn`: global $\alpha$-Hölder quotient sets, seminorms, and
  boundedness predicate on metric spaces.
- `PaperLib.Metric.localHolderQuotientSet`, `PaperLib.Metric.localHolderSeminormOn`,
  `PaperLib.Metric.IsLocalHolderOn`: local $\alpha$-Hölder quotient sets (pairs with
  $\mathrm{dist}(x, y) < \mathrm{infDist}(x, \partial D) / 2$), local seminorms, and local
  boundedness predicate on metric spaces.
- `PaperLib.Metric.isGlobalHolderOn_iff_exists_holderOnWith`,
  `PaperLib.Metric.IsGlobalHolderOn.isLocalHolderOn`,
  `PaperLib.Metric.localHolderSeminormOn_le_holderSeminormOn`: bridge to `HolderOnWith` and
  local-global comparison.
- `PaperLib.Metric.rectifiableDensityIntegral`,
  `PaperLib.Metric.lipschitzOnWith_naturalParameterization`,
  `PaperLib.Metric.naturalParameterization_zero`,
  `PaperLib.Metric.naturalParameterization_length`,
  `PaperLib.Metric.mapsTo_naturalParameterization`,
  `PaperLib.Metric.naturalParameterization_curveJoining_spec`, `PaperLib.Metric.curveConcat`:
  arc-length density integral via `naturalParameterization`, $1$-Lipschitz arclength
  parameterization API, and curve concatenation on $[0, 1]$.
- `PaperLib.Metric.IsLipAlphaExtensionDomain`, `PaperLib.Metric.HasGehringMartioCurveBound`:
  $\mathrm{Lip}_\alpha$-extension domains and the Gehring--Martio curve integral predicate.

## References

* Marijan Markovic, *A condition equivalent to the Hölder continuity of harmonic functions on
  unbounded Lipschitz domains*, arXiv:2507.14511 (2025) (source licensed under CC BY 4.0).
-/

namespace PaperLib.Metric

public section

open MeasureTheory Set
open _root_.Metric (infDist infDist_nonneg)
open scoped ENNReal NNReal

/-! ### Global and local $\alpha$-Hölder classes and seminorms -/

section HolderClasses

variable {X : Type*} [MetricSpace X]

/-- The set of global $\alpha$-Hölder difference quotients
$|f(x) - f(y)| / \mathrm{dist}(x, y)^\alpha$ over pairs of distinct points $x, y \in s$ in a
metric space. -/
def holderQuotientSet (α : ℝ) (f : X → ℝ) (s : Set X) : Set ℝ :=
  {r | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r = |f x - f y| / dist x y ^ α}

/-- Definitional unfolding of `PaperLib.Metric.holderQuotientSet`. -/
lemma holderQuotientSet_def (α : ℝ) (f : X → ℝ) (s : Set X) :
    holderQuotientSet α f s =
      {r | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r = |f x - f y| / dist x y ^ α} := by
  rw [holderQuotientSet]

/-- Membership characterization for `PaperLib.Metric.holderQuotientSet`. -/
@[grind =]
lemma mem_holderQuotientSet_iff {α : ℝ} {f : X → ℝ} {s : Set X} {r : ℝ} :
    r ∈ holderQuotientSet α f s ↔
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r = |f x - f y| / dist x y ^ α := by
  rw [holderQuotientSet]
  rfl

/-- The global $\alpha$-Hölder seminorm $\|f\|_{\alpha, s}$ on a subset $s \subseteq X$, defined as
the supremum of `insert 0 (PaperLib.Metric.holderQuotientSet α f s)`. When the quotient set is
unbounded above, `Real.sSup` evaluates to the totalized default $0$. -/
noncomputable def holderSeminormOn (α : ℝ) (f : X → ℝ) (s : Set X) : ℝ :=
  sSup (insert 0 (holderQuotientSet α f s))

/-- Definitional unfolding of `PaperLib.Metric.holderSeminormOn`. -/
lemma holderSeminormOn_def (α : ℝ) (f : X → ℝ) (s : Set X) :
    holderSeminormOn α f s = sSup (insert 0 (holderQuotientSet α f s)) := by
  rw [holderSeminormOn]

/-- A function $f : X \to \mathbb{R}$ is globally $\alpha$-Hölder on $s \subseteq X$ if its
global $\alpha$-Hölder difference-quotient set is bounded above. -/
def IsGlobalHolderOn (α : ℝ) (f : X → ℝ) (s : Set X) : Prop :=
  BddAbove (holderQuotientSet α f s)

/-- Definitional unfolding of `PaperLib.Metric.IsGlobalHolderOn`. -/
lemma isGlobalHolderOn_def (α : ℝ) (f : X → ℝ) (s : Set X) :
    IsGlobalHolderOn α f s = BddAbove (holderQuotientSet α f s) := by
  rw [IsGlobalHolderOn]

/-- Characterization of `PaperLib.Metric.IsGlobalHolderOn`. -/
@[grind =]
lemma isGlobalHolderOn_iff {α : ℝ} {f : X → ℝ} {s : Set X} :
    IsGlobalHolderOn α f s ↔ BddAbove (holderQuotientSet α f s) := by
  rw [isGlobalHolderOn_def]

/-- The set of local $\alpha$-Hölder difference quotients
$|f(x) - f(y)| / \mathrm{dist}(x, y)^\alpha$ over pairs of distinct points $x, y \in D$ satisfying
$\mathrm{dist}(x, y) < \mathrm{infDist}(x, \partial D) / 2$. -/
def localHolderQuotientSet (α : ℝ) (f : X → ℝ) (D : Set X) : Set ℝ :=
  {r | ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ dist x y < infDist x (frontier D) / 2 ∧
    r = |f x - f y| / dist x y ^ α}

/-- Definitional unfolding of `PaperLib.Metric.localHolderQuotientSet`. -/
lemma localHolderQuotientSet_def (α : ℝ) (f : X → ℝ) (D : Set X) :
    localHolderQuotientSet α f D = {r | ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧
      dist x y < infDist x (frontier D) / 2 ∧ r = |f x - f y| / dist x y ^ α} := by
  rw [localHolderQuotientSet]

/-- Membership characterization for `PaperLib.Metric.localHolderQuotientSet`. -/
@[grind =]
lemma mem_localHolderQuotientSet_iff {α : ℝ} {f : X → ℝ} {D : Set X} {r : ℝ} :
    r ∈ localHolderQuotientSet α f D ↔ ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧
      dist x y < infDist x (frontier D) / 2 ∧ r = |f x - f y| / dist x y ^ α := by
  rw [localHolderQuotientSet]
  rfl

/-- The local $\alpha$-Hölder seminorm $\|f\|_{\mathrm{loc}, \alpha, D}$ on $D \subseteq X$,
defined as the supremum of `insert 0 (PaperLib.Metric.localHolderQuotientSet α f D)`. -/
noncomputable def localHolderSeminormOn (α : ℝ) (f : X → ℝ) (D : Set X) : ℝ :=
  sSup (insert 0 (localHolderQuotientSet α f D))

/-- Definitional unfolding of `PaperLib.Metric.localHolderSeminormOn`. -/
lemma localHolderSeminormOn_def (α : ℝ) (f : X → ℝ) (D : Set X) :
    localHolderSeminormOn α f D = sSup (insert 0 (localHolderQuotientSet α f D)) := by
  rw [localHolderSeminormOn]

/-- A function $f : X \to \mathbb{R}$ is locally $\alpha$-Hölder on $D \subseteq X$ if its
local $\alpha$-Hölder difference-quotient set is bounded above. -/
def IsLocalHolderOn (α : ℝ) (f : X → ℝ) (D : Set X) : Prop :=
  BddAbove (localHolderQuotientSet α f D)

/-- Definitional unfolding of `PaperLib.Metric.IsLocalHolderOn`. -/
lemma isLocalHolderOn_def (α : ℝ) (f : X → ℝ) (D : Set X) :
    IsLocalHolderOn α f D = BddAbove (localHolderQuotientSet α f D) := by
  rw [IsLocalHolderOn]

/-- Characterization of `PaperLib.Metric.IsLocalHolderOn`. -/
@[grind =]
lemma isLocalHolderOn_iff {α : ℝ} {f : X → ℝ} {D : Set X} :
    IsLocalHolderOn α f D ↔ BddAbove (localHolderQuotientSet α f D) := by
  rw [isLocalHolderOn_def]

private lemma holderQuotient_nonneg (α : ℝ) (f : X → ℝ) (x y : X) :
    0 ≤ |f x - f y| / dist x y ^ α :=
  div_nonneg (abs_nonneg _) (Real.rpow_nonneg dist_nonneg α)

/-- Every global $\alpha$-Hölder seminorm is nonnegative (including on non-Hölder maps). -/
lemma holderSeminormOn_nonneg (α : ℝ) (f : X → ℝ) (s : Set X) :
    0 ≤ holderSeminormOn α f s := by
  refine Real.sSup_nonneg fun r hr ↦ ?_
  rcases mem_insert_iff.mp hr with rfl | hrq
  · exact le_rfl
  · rcases mem_holderQuotientSet_iff.mp hrq with ⟨x, _, y, _, _, rfl⟩
    exact holderQuotient_nonneg α f x y

/-- Every local $\alpha$-Hölder seminorm is nonnegative (including on non-locally-Hölder maps). -/
lemma localHolderSeminormOn_nonneg (α : ℝ) (f : X → ℝ) (D : Set X) :
    0 ≤ localHolderSeminormOn α f D := by
  refine Real.sSup_nonneg fun r hr ↦ ?_
  rcases mem_insert_iff.mp hr with rfl | hrq
  · exact le_rfl
  · rcases mem_localHolderQuotientSet_iff.mp hrq with ⟨x, _, y, _, _, _, rfl⟩
    exact holderQuotient_nonneg α f x y

/-- Totalized-value guard: when $f$ fails `PaperLib.Metric.IsGlobalHolderOn`,
`PaperLib.Metric.holderSeminormOn` evaluates to $0$. -/
lemma holderSeminormOn_eq_zero_of_not_isGlobalHolderOn {α : ℝ} {f : X → ℝ} {s : Set X}
    (hf : ¬ IsGlobalHolderOn α f s) : holderSeminormOn α f s = 0 := by
  rw [holderSeminormOn_def]
  exact Real.sSup_of_not_bddAbove fun hb ↦ hf (isGlobalHolderOn_iff.mpr (bddAbove_insert.mp hb))

/-- Totalized-value guard: when $f$ fails `PaperLib.Metric.IsLocalHolderOn`,
`PaperLib.Metric.localHolderSeminormOn` evaluates to $0$. -/
lemma localHolderSeminormOn_eq_zero_of_not_isLocalHolderOn {α : ℝ} {f : X → ℝ} {D : Set X}
    (hf : ¬ IsLocalHolderOn α f D) : localHolderSeminormOn α f D = 0 := by
  rw [localHolderSeminormOn_def]
  exact Real.sSup_of_not_bddAbove fun hb ↦ hf (isLocalHolderOn_iff.mpr (bddAbove_insert.mp hb))

/-- Congruence of `PaperLib.Metric.holderQuotientSet` under `Set.EqOn`. -/
lemma holderQuotientSet_congr {α : ℝ} {f g : X → ℝ} {s : Set X} (h : EqOn f g s) :
    holderQuotientSet α f s = holderQuotientSet α g s := by
  ext r
  simp only [mem_holderQuotientSet_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    exact ⟨x, hx, y, hy, hne, by rw [h hx, h hy]⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    exact ⟨x, hx, y, hy, hne, by rw [h hx, h hy]⟩

/-- Congruence of `PaperLib.Metric.holderSeminormOn` under `Set.EqOn`. -/
lemma holderSeminormOn_congr {α : ℝ} {f g : X → ℝ} {s : Set X} (h : EqOn f g s) :
    holderSeminormOn α f s = holderSeminormOn α g s := by
  rw [holderSeminormOn_def, holderSeminormOn_def, holderQuotientSet_congr h]

/-- Congruence of `PaperLib.Metric.localHolderQuotientSet` under `Set.EqOn`. -/
lemma localHolderQuotientSet_congr {α : ℝ} {f g : X → ℝ} {D : Set X} (h : EqOn f g D) :
    localHolderQuotientSet α f D = localHolderQuotientSet α g D := by
  ext r
  simp only [mem_localHolderQuotientSet_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hne, hdist, rfl⟩
    exact ⟨x, hx, y, hy, hne, hdist, by rw [h hx, h hy]⟩
  · rintro ⟨x, hx, y, hy, hne, hdist, rfl⟩
    exact ⟨x, hx, y, hy, hne, hdist, by rw [h hx, h hy]⟩

/-- Congruence of `PaperLib.Metric.localHolderSeminormOn` under `Set.EqOn`. -/
lemma localHolderSeminormOn_congr {α : ℝ} {f g : X → ℝ} {D : Set X} (h : EqOn f g D) :
    localHolderSeminormOn α f D = localHolderSeminormOn α g D := by
  rw [localHolderSeminormOn_def, localHolderSeminormOn_def, localHolderQuotientSet_congr h]

/-- Subset monotonicity for `PaperLib.Metric.IsGlobalHolderOn`. -/
theorem IsGlobalHolderOn.mono {α : ℝ} {f : X → ℝ} {s₁ s₂ : Set X} (hsub : s₁ ⊆ s₂)
    (hf : IsGlobalHolderOn α f s₂) : IsGlobalHolderOn α f s₁ := by
  refine (isGlobalHolderOn_iff.mp hf).mono fun r hr ↦ ?_
  rcases mem_holderQuotientSet_iff.mp hr with ⟨x, hx, y, hy, hne, rfl⟩
  exact ⟨x, hsub hx, y, hsub hy, hne, rfl⟩

/-- Subset monotonicity for `PaperLib.Metric.holderSeminormOn`, guarded by
`PaperLib.Metric.IsGlobalHolderOn` on the larger set. -/
theorem holderSeminormOn_mono {α : ℝ} {f : X → ℝ} {s₁ s₂ : Set X} (hsub : s₁ ⊆ s₂)
    (hf : IsGlobalHolderOn α f s₂) :
    holderSeminormOn α f s₁ ≤ holderSeminormOn α f s₂ := by
  rw [holderSeminormOn_def, holderSeminormOn_def]
  refine csSup_le_csSup (bddAbove_insert.mpr (isGlobalHolderOn_iff.mp hf))
    ⟨0, mem_insert _ _⟩ (insert_subset_insert fun r hr ↦ ?_)
  rcases mem_holderQuotientSet_iff.mp hr with ⟨x, hx, y, hy, hne, rfl⟩
  exact ⟨x, hsub hx, y, hsub hy, hne, rfl⟩

/-- Every local $\alpha$-Hölder quotient belongs to the global $\alpha$-Hölder quotient set. -/
lemma localHolderQuotientSet_subset_holderQuotientSet (α : ℝ) (f : X → ℝ) (D : Set X) :
    localHolderQuotientSet α f D ⊆ holderQuotientSet α f D := by
  rintro r hr
  rcases mem_localHolderQuotientSet_iff.mp hr with ⟨x, hx, y, hy, hne, _, rfl⟩
  exact ⟨x, hx, y, hy, hne, rfl⟩

/-- Every globally $\alpha$-Hölder function on $D$ is locally $\alpha$-Hölder on $D$. -/
theorem IsGlobalHolderOn.isLocalHolderOn {α : ℝ} {f : X → ℝ} {D : Set X}
    (hf : IsGlobalHolderOn α f D) : IsLocalHolderOn α f D :=
  (isGlobalHolderOn_iff.mp hf).mono (localHolderQuotientSet_subset_holderQuotientSet α f D)

/-- For any globally $\alpha$-Hölder function on $D$, the local $\alpha$-Hölder seminorm is at
most the global $\alpha$-Hölder seminorm. -/
theorem localHolderSeminormOn_le_holderSeminormOn {α : ℝ} {f : X → ℝ} {D : Set X}
    (hf : IsGlobalHolderOn α f D) :
    localHolderSeminormOn α f D ≤ holderSeminormOn α f D := by
  rw [localHolderSeminormOn_def, holderSeminormOn_def]
  exact csSup_le_csSup (bddAbove_insert.mpr (isGlobalHolderOn_iff.mp hf))
    ⟨0, mem_insert _ _⟩
    (insert_subset_insert (localHolderQuotientSet_subset_holderQuotientSet α f D))

/-- Upper bound for `PaperLib.Metric.holderSeminormOn` from a uniform bound on distinct-point
quotients. -/
theorem holderSeminormOn_le_of_forall {α : ℝ} {f : X → ℝ} {s : Set X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → |f x - f y| / dist x y ^ α ≤ M) :
    IsGlobalHolderOn α f s ∧ holderSeminormOn α f s ≤ M := by
  have hbdd : BddAbove (holderQuotientSet α f s) :=
    ⟨M, fun r hr ↦ by
      rcases mem_holderQuotientSet_iff.mp hr with ⟨x, hx, y, hy, hne, rfl⟩
      exact h x hx y hy hne⟩
  refine ⟨isGlobalHolderOn_iff.mpr hbdd, ?_⟩
  rw [holderSeminormOn_def]
  refine csSup_le ⟨0, mem_insert _ _⟩ fun r hr ↦ ?_
  rcases mem_insert_iff.mp hr with rfl | hrq
  · exact hM
  · rcases mem_holderQuotientSet_iff.mp hrq with ⟨x, hx, y, hy, hne, rfl⟩
    exact h x hx y hy hne

/-- Upper bound for `PaperLib.Metric.localHolderSeminormOn` from a uniform bound on local
distinct-point quotients. -/
theorem localHolderSeminormOn_le_of_forall {α : ℝ} {f : X → ℝ} {D : Set X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → dist x y < infDist x (frontier D) / 2 →
      |f x - f y| / dist x y ^ α ≤ M) :
    IsLocalHolderOn α f D ∧ localHolderSeminormOn α f D ≤ M := by
  have hbdd : BddAbove (localHolderQuotientSet α f D) :=
    ⟨M, fun r hr ↦ by
      rcases mem_localHolderQuotientSet_iff.mp hr with ⟨x, hx, y, hy, hne, hdist, rfl⟩
      exact h x hx y hy hne hdist⟩
  refine ⟨isLocalHolderOn_iff.mpr hbdd, ?_⟩
  rw [localHolderSeminormOn_def]
  refine csSup_le ⟨0, mem_insert _ _⟩ fun r hr ↦ ?_
  rcases mem_insert_iff.mp hr with rfl | hrq
  · exact hM
  · rcases mem_localHolderQuotientSet_iff.mp hrq with ⟨x, hx, y, hy, hne, hdist, rfl⟩
    exact h x hx y hy hne hdist

/-- Every constant function is globally $\alpha$-Hölder on any subset. -/
theorem isGlobalHolderOn_const (α : ℝ) (c : ℝ) (s : Set X) :
    IsGlobalHolderOn α (fun _ ↦ c) s :=
  (holderSeminormOn_le_of_forall le_rfl fun _ _ _ _ _ ↦ by simp).1

/-- The zero function is globally $\alpha$-Hölder on any subset. -/
theorem isGlobalHolderOn_zero (α : ℝ) (s : Set X) :
    IsGlobalHolderOn α (0 : X → ℝ) s :=
  isGlobalHolderOn_const α 0 s

/-- Every constant function has global $\alpha$-Hölder seminorm $0$. -/
@[simp]
theorem holderSeminormOn_const (α : ℝ) (c : ℝ) (s : Set X) :
    holderSeminormOn α (fun _ ↦ c) s = 0 :=
  le_antisymm (holderSeminormOn_le_of_forall le_rfl fun _ _ _ _ _ ↦ by simp).2
    (holderSeminormOn_nonneg α _ s)

/-- The zero function has global $\alpha$-Hölder seminorm $0$. -/
@[simp, grind =]
theorem holderSeminormOn_zero (α : ℝ) (s : Set X) :
    holderSeminormOn α (0 : X → ℝ) s = 0 :=
  holderSeminormOn_const α 0 s

/-- Every constant function is locally $\alpha$-Hölder on any subset. -/
theorem isLocalHolderOn_const (α : ℝ) (c : ℝ) (D : Set X) :
    IsLocalHolderOn α (fun _ ↦ c) D :=
  (isGlobalHolderOn_const α c D).isLocalHolderOn

/-- The zero function is locally $\alpha$-Hölder on any subset. -/
theorem isLocalHolderOn_zero (α : ℝ) (D : Set X) :
    IsLocalHolderOn α (0 : X → ℝ) D :=
  isLocalHolderOn_const α 0 D

/-- Every constant function has local $\alpha$-Hölder seminorm $0$. -/
@[simp]
theorem localHolderSeminormOn_const (α : ℝ) (c : ℝ) (D : Set X) :
    localHolderSeminormOn α (fun _ ↦ c) D = 0 :=
  le_antisymm
    ((localHolderSeminormOn_le_holderSeminormOn (isGlobalHolderOn_const α c D)).trans_eq
      (holderSeminormOn_const α c D))
    (localHolderSeminormOn_nonneg α _ D)

/-- The zero function has local $\alpha$-Hölder seminorm $0$. -/
@[simp, grind =]
theorem localHolderSeminormOn_zero (α : ℝ) (D : Set X) :
    localHolderSeminormOn α (0 : X → ℝ) D = 0 :=
  localHolderSeminormOn_const α 0 D

private lemma holderQuotientSet_neg (α : ℝ) (f : X → ℝ) (s : Set X) :
    holderQuotientSet α (-f) s = holderQuotientSet α f s := by
  ext r
  simp only [mem_holderQuotientSet_iff, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

private lemma localHolderQuotientSet_neg (α : ℝ) (f : X → ℝ) (D : Set X) :
    localHolderQuotientSet α (-f) D = localHolderQuotientSet α f D := by
  ext r
  simp only [mem_localHolderQuotientSet_iff, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

/-- Negation invariance of `PaperLib.Metric.IsGlobalHolderOn`. -/
theorem isGlobalHolderOn_neg_iff {α : ℝ} {f : X → ℝ} {s : Set X} :
    IsGlobalHolderOn α (-f) s ↔ IsGlobalHolderOn α f s := by
  rw [isGlobalHolderOn_iff, isGlobalHolderOn_iff, holderQuotientSet_neg]

/-- Negation preserves `PaperLib.Metric.IsGlobalHolderOn`. -/
theorem IsGlobalHolderOn.neg {α : ℝ} {f : X → ℝ} {s : Set X} (hf : IsGlobalHolderOn α f s) :
    IsGlobalHolderOn α (-f) s :=
  isGlobalHolderOn_neg_iff.mpr hf

/-- Negation invariance of `PaperLib.Metric.holderSeminormOn`. -/
@[simp, grind =]
theorem holderSeminormOn_neg (α : ℝ) (f : X → ℝ) (s : Set X) :
    holderSeminormOn α (-f) s = holderSeminormOn α f s := by
  rw [holderSeminormOn_def, holderSeminormOn_def, holderQuotientSet_neg]

/-- Negation invariance of `PaperLib.Metric.IsLocalHolderOn`. -/
theorem isLocalHolderOn_neg_iff {α : ℝ} {f : X → ℝ} {D : Set X} :
    IsLocalHolderOn α (-f) D ↔ IsLocalHolderOn α f D := by
  rw [isLocalHolderOn_iff, isLocalHolderOn_iff, localHolderQuotientSet_neg]

/-- Negation preserves `PaperLib.Metric.IsLocalHolderOn`. -/
theorem IsLocalHolderOn.neg {α : ℝ} {f : X → ℝ} {D : Set X} (hf : IsLocalHolderOn α f D) :
    IsLocalHolderOn α (-f) D :=
  isLocalHolderOn_neg_iff.mpr hf

/-- Negation invariance of `PaperLib.Metric.localHolderSeminormOn`. -/
@[simp, grind =]
theorem localHolderSeminormOn_neg (α : ℝ) (f : X → ℝ) (D : Set X) :
    localHolderSeminormOn α (-f) D = localHolderSeminormOn α f D := by
  rw [localHolderSeminormOn_def, localHolderSeminormOn_def, localHolderQuotientSet_neg]

private lemma abs_smul_sub_div (c : ℝ) (a b d : ℝ) :
    |c * a - c * b| / d = |c| * (|a - b| / d) := by
  rw [← mul_sub, abs_mul, mul_div_assoc]

private lemma sSup_insert_zero_image_mul {S : Set ℝ} {a : ℝ} (ha : 0 < a) (hS_bdd : BddAbove S) :
    sSup (insert 0 ((a * ·) '' S)) = a * sSup (insert 0 S) := by
  have hS0 : BddAbove (insert 0 S) := bddAbove_insert.mpr hS_bdd
  have hne : (insert 0 S).Nonempty := ⟨0, mem_insert _ _⟩
  have himg : insert 0 ((a * ·) '' S) = (a * ·) '' insert 0 S := by
    ext r
    simp only [mem_insert_iff, mem_image]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨0, Or.inl rfl, mul_zero a⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact Or.inl (mul_zero a)
      · exact Or.inr ⟨x, hx, rfl⟩
  rw [himg]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hS0 hx) ha.le
  · have hbdd : BddAbove ((a * ·) '' insert 0 S) :=
      ⟨a * sSup (insert 0 S), by
        rintro _ ⟨y, hy, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hS0 hy) ha.le⟩
    refine (le_div_iff₀' ha).mp (csSup_le hne fun x hx ↦ (le_div_iff₀' ha).mpr ?_)
    exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Scalar multiplication preserves `PaperLib.Metric.IsGlobalHolderOn`. -/
theorem IsGlobalHolderOn.smul {α : ℝ} (c : ℝ) {f : X → ℝ} {s : Set X}
    (hf : IsGlobalHolderOn α f s) : IsGlobalHolderOn α (c • f) s := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isGlobalHolderOn_zero α s
  · refine ⟨|c| * holderSeminormOn α f s, fun r hr ↦ ?_⟩
    rcases mem_holderQuotientSet_iff.mp hr with ⟨x, hx, y, hy, hne, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_smul_sub_div]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_insert.mpr (isGlobalHolderOn_iff.mp hf))
        (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, rfl⟩))
      (abs_nonneg c)

/-- Nonzero scalar multiplication preserves and reflects `PaperLib.Metric.IsGlobalHolderOn`. -/
theorem isGlobalHolderOn_smul_iff {α : ℝ} {c : ℝ} (hc : c ≠ 0) {f : X → ℝ} {s : Set X} :
    IsGlobalHolderOn α (c • f) s ↔ IsGlobalHolderOn α f s := by
  refine ⟨fun h ↦ ?_, IsGlobalHolderOn.smul c⟩
  have hinv := h.smul c⁻¹
  rwa [inv_smul_smul₀ hc] at hinv

/-- Absolute homogeneity of `PaperLib.Metric.holderSeminormOn` for all real scalars $c$ and all
maps $f : X \to \mathbb{R}$. -/
@[simp, grind =]
theorem holderSeminormOn_smul (c : ℝ) (α : ℝ) (f : X → ℝ) (s : Set X) :
    holderSeminormOn α (c • f) s = |c| * holderSeminormOn α f s := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hf : IsGlobalHolderOn α f s
    · have himg : holderQuotientSet α (c • f) s = (|c| * ·) '' holderQuotientSet α f s := by
        ext r
        simp only [mem_holderQuotientSet_iff, Pi.smul_apply, smul_eq_mul, mem_image]
        constructor
        · rintro ⟨x, hx, y, hy, hne, rfl⟩
          exact ⟨|f x - f y| / dist x y ^ α, ⟨x, hx, y, hy, hne, rfl⟩,
            (abs_smul_sub_div _ _ _ _).symm⟩
        · rintro ⟨q, ⟨x, hx, y, hy, hne, rfl⟩, rfl⟩
          exact ⟨x, hx, y, hy, hne, (abs_smul_sub_div _ _ _ _).symm⟩
      rw [holderSeminormOn_def, holderSeminormOn_def, himg]
      exact sSup_insert_zero_image_mul (abs_pos.mpr hc) (isGlobalHolderOn_iff.mp hf)
    · have hcf : ¬ IsGlobalHolderOn α (c • f) s := mt (isGlobalHolderOn_smul_iff hc).mp hf
      rw [holderSeminormOn_eq_zero_of_not_isGlobalHolderOn hcf,
        holderSeminormOn_eq_zero_of_not_isGlobalHolderOn hf, mul_zero]

/-- Scalar multiplication preserves `PaperLib.Metric.IsLocalHolderOn`. -/
theorem IsLocalHolderOn.smul {α : ℝ} (c : ℝ) {f : X → ℝ} {D : Set X}
    (hf : IsLocalHolderOn α f D) : IsLocalHolderOn α (c • f) D := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isLocalHolderOn_zero α D
  · refine ⟨|c| * localHolderSeminormOn α f D, fun r hr ↦ ?_⟩
    rcases mem_localHolderQuotientSet_iff.mp hr with ⟨x, hx, y, hy, hne, hdist, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_smul_sub_div]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_insert.mpr (isLocalHolderOn_iff.mp hf))
        (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, hdist, rfl⟩))
      (abs_nonneg c)

/-- Nonzero scalar multiplication preserves and reflects `PaperLib.Metric.IsLocalHolderOn`. -/
theorem isLocalHolderOn_smul_iff {α : ℝ} {c : ℝ} (hc : c ≠ 0) {f : X → ℝ} {D : Set X} :
    IsLocalHolderOn α (c • f) D ↔ IsLocalHolderOn α f D := by
  refine ⟨fun h ↦ ?_, IsLocalHolderOn.smul c⟩
  have hinv := h.smul c⁻¹
  rwa [inv_smul_smul₀ hc] at hinv

/-- Absolute homogeneity of `PaperLib.Metric.localHolderSeminormOn` for all real scalars $c$ and
all maps $f : X \to \mathbb{R}$. -/
@[simp, grind =]
theorem localHolderSeminormOn_smul (c : ℝ) (α : ℝ) (f : X → ℝ) (D : Set X) :
    localHolderSeminormOn α (c • f) D = |c| * localHolderSeminormOn α f D := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hf : IsLocalHolderOn α f D
    · have himg : localHolderQuotientSet α (c • f) D =
          (|c| * ·) '' localHolderQuotientSet α f D := by
        ext r
        simp only [mem_localHolderQuotientSet_iff, Pi.smul_apply, smul_eq_mul, mem_image]
        constructor
        · rintro ⟨x, hx, y, hy, hne, hdist, rfl⟩
          exact ⟨|f x - f y| / dist x y ^ α, ⟨x, hx, y, hy, hne, hdist, rfl⟩,
            (abs_smul_sub_div _ _ _ _).symm⟩
        · rintro ⟨q, ⟨x, hx, y, hy, hne, hdist, rfl⟩, rfl⟩
          exact ⟨x, hx, y, hy, hne, hdist, (abs_smul_sub_div _ _ _ _).symm⟩
      rw [localHolderSeminormOn_def, localHolderSeminormOn_def, himg]
      exact sSup_insert_zero_image_mul (abs_pos.mpr hc) (isLocalHolderOn_iff.mp hf)
    · have hcf : ¬ IsLocalHolderOn α (c • f) D := mt (isLocalHolderOn_smul_iff hc).mp hf
      rw [localHolderSeminormOn_eq_zero_of_not_isLocalHolderOn hcf,
        localHolderSeminormOn_eq_zero_of_not_isLocalHolderOn hf, mul_zero]

private lemma abs_add_sub_add_div_le (a₁ a₂ b₁ b₂ d : ℝ) (hd : 0 ≤ d) :
    |(a₁ + b₁) - (a₂ + b₂)| / d ≤ |a₁ - a₂| / d + |b₁ - b₂| / d := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hd
  calc
    |(a₁ + b₁) - (a₂ + b₂)| = |(a₁ - a₂) + (b₁ - b₂)| := by ring_nf
    _ ≤ |a₁ - a₂| + |b₁ - b₂| := abs_add_le _ _

/-- Pointwise addition preserves `PaperLib.Metric.IsGlobalHolderOn`. -/
theorem IsGlobalHolderOn.add {α : ℝ} {f g : X → ℝ} {s : Set X} (hf : IsGlobalHolderOn α f s)
    (hg : IsGlobalHolderOn α g s) : IsGlobalHolderOn α (f + g) s := by
  refine (holderSeminormOn_le_of_forall
    (add_nonneg (holderSeminormOn_nonneg α f s) (holderSeminormOn_nonneg α g s))
    fun x hx y hy hne ↦ ?_).1
  calc
    |(f + g) x - (f + g) y| / dist x y ^ α
        ≤ |f x - f y| / dist x y ^ α + |g x - g y| / dist x y ^ α :=
      abs_add_sub_add_div_le (f x) (f y) (g x) (g y) (dist x y ^ α)
        (Real.rpow_nonneg dist_nonneg α)
    _ ≤ holderSeminormOn α f s + holderSeminormOn α g s :=
      add_le_add
        (le_csSup (bddAbove_insert.mpr (isGlobalHolderOn_iff.mp hf))
          (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, rfl⟩))
        (le_csSup (bddAbove_insert.mpr (isGlobalHolderOn_iff.mp hg))
          (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, rfl⟩))

/-- Pointwise subtraction preserves `PaperLib.Metric.IsGlobalHolderOn`. -/
theorem IsGlobalHolderOn.sub {α : ℝ} {f g : X → ℝ} {s : Set X} (hf : IsGlobalHolderOn α f s)
    (hg : IsGlobalHolderOn α g s) : IsGlobalHolderOn α (f - g) s := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Triangle inequality for `PaperLib.Metric.holderSeminormOn`. -/
theorem holderSeminormOn_add_le {α : ℝ} {f g : X → ℝ} {s : Set X} (hf : IsGlobalHolderOn α f s)
    (hg : IsGlobalHolderOn α g s) :
    holderSeminormOn α (f + g) s ≤ holderSeminormOn α f s + holderSeminormOn α g s := by
  refine (holderSeminormOn_le_of_forall
    (add_nonneg (holderSeminormOn_nonneg α f s) (holderSeminormOn_nonneg α g s))
    fun x hx y hy hne ↦ ?_).2
  calc
    |(f + g) x - (f + g) y| / dist x y ^ α
        ≤ |f x - f y| / dist x y ^ α + |g x - g y| / dist x y ^ α :=
      abs_add_sub_add_div_le (f x) (f y) (g x) (g y) (dist x y ^ α)
        (Real.rpow_nonneg dist_nonneg α)
    _ ≤ holderSeminormOn α f s + holderSeminormOn α g s :=
      add_le_add
        (le_csSup (bddAbove_insert.mpr (isGlobalHolderOn_iff.mp hf))
          (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, rfl⟩))
        (le_csSup (bddAbove_insert.mpr (isGlobalHolderOn_iff.mp hg))
          (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, rfl⟩))

/-- Triangle inequality for differences under `PaperLib.Metric.holderSeminormOn`. -/
theorem holderSeminormOn_sub_le {α : ℝ} {f g : X → ℝ} {s : Set X} (hf : IsGlobalHolderOn α f s)
    (hg : IsGlobalHolderOn α g s) :
    holderSeminormOn α (f - g) s ≤ holderSeminormOn α f s + holderSeminormOn α g s := by
  rw [sub_eq_add_neg]
  simpa only [holderSeminormOn_neg] using holderSeminormOn_add_le hf hg.neg

/-- Pointwise addition preserves `PaperLib.Metric.IsLocalHolderOn`. -/
theorem IsLocalHolderOn.add {α : ℝ} {f g : X → ℝ} {D : Set X} (hf : IsLocalHolderOn α f D)
    (hg : IsLocalHolderOn α g D) : IsLocalHolderOn α (f + g) D := by
  refine (localHolderSeminormOn_le_of_forall
    (add_nonneg (localHolderSeminormOn_nonneg α f D) (localHolderSeminormOn_nonneg α g D))
    fun x hx y hy hne hdist ↦ ?_).1
  calc
    |(f + g) x - (f + g) y| / dist x y ^ α
        ≤ |f x - f y| / dist x y ^ α + |g x - g y| / dist x y ^ α :=
      abs_add_sub_add_div_le (f x) (f y) (g x) (g y) (dist x y ^ α)
        (Real.rpow_nonneg dist_nonneg α)
    _ ≤ localHolderSeminormOn α f D + localHolderSeminormOn α g D :=
      add_le_add
        (le_csSup (bddAbove_insert.mpr (isLocalHolderOn_iff.mp hf))
          (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, hdist, rfl⟩))
        (le_csSup (bddAbove_insert.mpr (isLocalHolderOn_iff.mp hg))
          (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, hdist, rfl⟩))

/-- Pointwise subtraction preserves `PaperLib.Metric.IsLocalHolderOn`. -/
theorem IsLocalHolderOn.sub {α : ℝ} {f g : X → ℝ} {D : Set X} (hf : IsLocalHolderOn α f D)
    (hg : IsLocalHolderOn α g D) : IsLocalHolderOn α (f - g) D := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Triangle inequality for `PaperLib.Metric.localHolderSeminormOn`. -/
theorem localHolderSeminormOn_add_le {α : ℝ} {f g : X → ℝ} {D : Set X}
    (hf : IsLocalHolderOn α f D) (hg : IsLocalHolderOn α g D) :
    localHolderSeminormOn α (f + g) D ≤
      localHolderSeminormOn α f D + localHolderSeminormOn α g D := by
  refine (localHolderSeminormOn_le_of_forall
    (add_nonneg (localHolderSeminormOn_nonneg α f D) (localHolderSeminormOn_nonneg α g D))
    fun x hx y hy hne hdist ↦ ?_).2
  calc
    |(f + g) x - (f + g) y| / dist x y ^ α
        ≤ |f x - f y| / dist x y ^ α + |g x - g y| / dist x y ^ α :=
      abs_add_sub_add_div_le (f x) (f y) (g x) (g y) (dist x y ^ α)
        (Real.rpow_nonneg dist_nonneg α)
    _ ≤ localHolderSeminormOn α f D + localHolderSeminormOn α g D :=
      add_le_add
        (le_csSup (bddAbove_insert.mpr (isLocalHolderOn_iff.mp hf))
          (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, hdist, rfl⟩))
        (le_csSup (bddAbove_insert.mpr (isLocalHolderOn_iff.mp hg))
          (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, hdist, rfl⟩))

/-- Triangle inequality for differences under `PaperLib.Metric.localHolderSeminormOn`. -/
theorem localHolderSeminormOn_sub_le {α : ℝ} {f g : X → ℝ} {D : Set X}
    (hf : IsLocalHolderOn α f D) (hg : IsLocalHolderOn α g D) :
    localHolderSeminormOn α (f - g) D ≤
      localHolderSeminormOn α f D + localHolderSeminormOn α g D := by
  rw [sub_eq_add_neg]
  simpa only [localHolderSeminormOn_neg] using localHolderSeminormOn_add_le hf hg.neg

/-- Any function on a metric space satisfying `HolderOnWith C ⟨α, hα⟩ f s` is globally
$\alpha$-Hölder on $s$ with `PaperLib.Metric.holderSeminormOn α f s ≤ C`. -/
theorem isGlobalHolderOn_of_holderOnWith {C : ℝ≥0} {α : ℝ} (hα : 0 ≤ α) {f : X → ℝ}
    {s : Set X} (hf : HolderOnWith C ⟨α, hα⟩ f s) :
    IsGlobalHolderOn α f s ∧ holderSeminormOn α f s ≤ C := by
  refine holderSeminormOn_le_of_forall C.coe_nonneg fun x hx y hy hne ↦ ?_
  have hdist := hf.dist_le hx hy
  rw [Real.dist_eq] at hdist
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne) α)).mpr hdist

/-- Attainment of the global $\alpha$-Hölder seminorm on a metric space: if
`PaperLib.Metric.IsGlobalHolderOn α f s`, then
$|f(x) - f(y)| \le \|f\|_{\alpha, s} \, \mathrm{dist}(x, y)^\alpha$ for all $x, y \in s$. -/
theorem abs_sub_le_holderSeminormOn_mul_dist_rpow {α : ℝ} {f : X → ℝ} {s : Set X}
    (hf : IsGlobalHolderOn α f s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ holderSeminormOn α f s * dist x y ^ α := by
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, abs_zero]
    exact mul_nonneg (holderSeminormOn_nonneg α f s) (Real.rpow_nonneg dist_nonneg α)
  · have hrpow : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.mpr hne) α
    refine (div_le_iff₀ hrpow).mp ?_
    rw [holderSeminormOn_def]
    exact le_csSup (bddAbove_insert.mpr (isGlobalHolderOn_iff.mp hf))
      (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, rfl⟩)

/-- Order characterization of `PaperLib.Metric.holderSeminormOn` on a metric space for
$0 \le M$. -/
theorem holderSeminormOn_le_iff {α : ℝ} {f : X → ℝ} {s : Set X} (hf : IsGlobalHolderOn α f s)
    {M : ℝ} (hM : 0 ≤ M) :
    holderSeminormOn α f s ≤ M ↔ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * dist x y ^ α := by
  refine ⟨fun hle x hx y hy ↦ (abs_sub_le_holderSeminormOn_mul_dist_rpow hf hx hy).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg α)), fun h ↦ ?_⟩
  refine (holderSeminormOn_le_of_forall hM fun x hx y hy hne ↦ ?_).2
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne) α)).mpr (h x hx y hy)

/-- Attainment of the local $\alpha$-Hölder seminorm on a metric space: if
`PaperLib.Metric.IsLocalHolderOn α f D`, then $|f(x) - f(y)| \le \|f\|_{\mathrm{loc}, \alpha, D} \,
\mathrm{dist}(x, y)^\alpha$ whenever $x, y \in D$ satisfy $\mathrm{dist}(x, y) <
\mathrm{infDist}(x, \partial D) / 2$. -/
theorem abs_sub_le_localHolderSeminormOn_mul_dist_rpow {α : ℝ} {f : X → ℝ} {D : Set X}
    (hf : IsLocalHolderOn α f D) {x y : X} (hx : x ∈ D) (hy : y ∈ D)
    (hdist : dist x y < infDist x (frontier D) / 2) :
    |f x - f y| ≤ localHolderSeminormOn α f D * dist x y ^ α := by
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, abs_zero]
    exact mul_nonneg (localHolderSeminormOn_nonneg α f D) (Real.rpow_nonneg dist_nonneg α)
  · have hrpow : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.mpr hne) α
    refine (div_le_iff₀ hrpow).mp ?_
    rw [localHolderSeminormOn_def]
    exact le_csSup (bddAbove_insert.mpr (isLocalHolderOn_iff.mp hf))
      (mem_insert_of_mem 0 ⟨x, hx, y, hy, hne, hdist, rfl⟩)

/-- Every globally $\alpha$-Hölder function ($0 \le \alpha$) on a subset $s$ of a metric space
satisfies `HolderOnWith` with its optimal seminorm `PaperLib.Metric.holderSeminormOn α f s`. -/
theorem IsGlobalHolderOn.holderOnWith {α : ℝ} (hα : 0 ≤ α) {f : X → ℝ} {s : Set X}
    (hf : IsGlobalHolderOn α f s) :
    HolderOnWith ⟨holderSeminormOn α f s, holderSeminormOn_nonneg α f s⟩ ⟨α, hα⟩ f s := by
  intro x hx y hy
  have hle : dist (f x) (f y) ≤ holderSeminormOn α f s * dist x y ^ α := by
    rw [Real.dist_eq]
    exact abs_sub_le_holderSeminormOn_mul_dist_rpow hf hx hy
  have hed : edist (f x) (f y) ≤
      ENNReal.ofReal (holderSeminormOn α f s) * edist x y ^ α := by
    calc
      edist (f x) (f y) = ENNReal.ofReal (dist (f x) (f y)) := edist_dist _ _
      _ ≤ ENNReal.ofReal (holderSeminormOn α f s * dist x y ^ α) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (holderSeminormOn α f s) * ENNReal.ofReal (dist x y ^ α) :=
        ENNReal.ofReal_mul (holderSeminormOn_nonneg α f s)
      _ = ENNReal.ofReal (holderSeminormOn α f s) * edist x y ^ α := by
        rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα, ← edist_dist]
  refine hed.trans_eq ?_
  exact congrArg (· * edist x y ^ α)
    (ENNReal.coe_nnreal_eq ⟨holderSeminormOn α f s, holderSeminormOn_nonneg α f s⟩).symm

/-- For $0 < \alpha$, `PaperLib.Metric.IsGlobalHolderOn α f s` on a metric space holds if and only
if there exists $C \in \mathbb{R}_{\ge 0}$ such that `HolderOnWith C ⟨α, hα.le⟩ f s`. -/
theorem isGlobalHolderOn_iff_exists_holderOnWith {α : ℝ} (hα : 0 < α) {f : X → ℝ} {s : Set X} :
    IsGlobalHolderOn α f s ↔ ∃ C : ℝ≥0, HolderOnWith C ⟨α, hα.le⟩ f s :=
  ⟨fun hf ↦ ⟨⟨holderSeminormOn α f s, holderSeminormOn_nonneg α f s⟩, hf.holderOnWith hα.le⟩,
    fun ⟨_, hC⟩ ↦ (isGlobalHolderOn_of_holderOnWith hα.le hC).1⟩

/-- Real-constant characterization of `PaperLib.Metric.IsGlobalHolderOn` on a metric space. -/
theorem isGlobalHolderOn_iff_exists_real {α : ℝ} {f : X → ℝ} {s : Set X} :
    IsGlobalHolderOn α f s ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * dist x y ^ α := by
  constructor
  · intro hf
    exact ⟨holderSeminormOn α f s, holderSeminormOn_nonneg α f s,
      fun _ hx _ hy ↦ abs_sub_le_holderSeminormOn_mul_dist_rpow hf hx hy⟩
  · rintro ⟨C, hC, hbound⟩
    exact (holderSeminormOn_le_of_forall hC fun x hx y hy hne ↦
      (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne) α)).mpr (hbound x hx y hy)).1

end HolderClasses

/-! ### Rectifiable curve integral and arclength parameterization -/

section RectifiableDensityIntegral

variable {X : Type*} [PseudoMetricSpace X]

/-- The arc-length density integral $\int_\gamma \rho \, ds$ over $[a, b]$, defined as
$\int_0^L \rho(\tilde{\gamma}(s))\,ds$ using Mathlib's unit-speed `naturalParameterization`
$\tilde{\gamma}$ of length $L = (\mathrm{eVariationOn}\,\gamma\,[a,b])_{\mathbb{R}}$ whenever
$a \le b$ and $\gamma$ has bounded variation on $[a, b]$, and $0$ otherwise. -/
noncomputable def rectifiableDensityIntegral (ρ : X → ℝ) (γ : ℝ → X) (a b : ℝ) : ℝ :=
  @ite _ (a ≤ b ∧ BoundedVariationOn γ (Icc a b)) (Classical.propDecidable _)
    (∫ s in (0 : ℝ)..(eVariationOn γ (Icc a b)).toReal,
      ρ (naturalParameterization γ (Icc a b) a s)) 0

/-- Definitional unfolding of `PaperLib.Metric.rectifiableDensityIntegral`. -/
lemma rectifiableDensityIntegral_def (ρ : X → ℝ) (γ : ℝ → X) (a b : ℝ) :
    rectifiableDensityIntegral ρ γ a b =
      @ite _ (a ≤ b ∧ BoundedVariationOn γ (Icc a b)) (Classical.propDecidable _)
        (∫ s in (0 : ℝ)..(eVariationOn γ (Icc a b)).toReal,
          ρ (naturalParameterization γ (Icc a b) a s)) 0 := by
  rw [rectifiableDensityIntegral]

/-- Evaluation of `PaperLib.Metric.rectifiableDensityIntegral` when $a \le b$ and $\gamma$ has
bounded variation on $[a, b]$. -/
lemma rectifiableDensityIntegral_eq_integral (ρ : X → ℝ) {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hbv : BoundedVariationOn γ (Icc a b)) :
    rectifiableDensityIntegral ρ γ a b =
      ∫ s in (0 : ℝ)..(eVariationOn γ (Icc a b)).toReal,
        ρ (naturalParameterization γ (Icc a b) a s) := by
  rw [rectifiableDensityIntegral_def]
  exact ite_eq_left ⟨hab, hbv⟩

/-- Totalized-value guard: when $b < a$, `PaperLib.Metric.rectifiableDensityIntegral` evaluates to
$0$. -/
lemma rectifiableDensityIntegral_of_lt (ρ : X → ℝ) (γ : ℝ → X) {a b : ℝ} (hba : b < a) :
    rectifiableDensityIntegral ρ γ a b = 0 := by
  rw [rectifiableDensityIntegral_def]
  exact ite_eq_right fun h ↦ not_le_of_gt hba h.1

/-- Totalized-value guard: when $\gamma$ fails `BoundedVariationOn` on $[a, b]$,
`PaperLib.Metric.rectifiableDensityIntegral` evaluates to $0$. -/
lemma rectifiableDensityIntegral_of_not_boundedVariationOn (ρ : X → ℝ) {γ : ℝ → X} {a b : ℝ}
    (hbv : ¬ BoundedVariationOn γ (Icc a b)) :
    rectifiableDensityIntegral ρ γ a b = 0 := by
  rw [rectifiableDensityIntegral_def]
  exact ite_eq_right fun h ↦ hbv h.2

/-- A degenerate interval $[a, a]$ has zero rectifiable density integral. -/
@[simp, grind =]
lemma rectifiableDensityIntegral_self (ρ : X → ℝ) (γ : ℝ → X) (a : ℝ) :
    rectifiableDensityIntegral ρ γ a a = 0 := by
  rw [rectifiableDensityIntegral_eq_integral ρ le_rfl
    (BoundedVariationOn.of_subsingleton (fun _ h₁ _ h₂ ↦ le_antisymm (h₁.2.trans h₂.1)
      (h₂.2.trans h₁.1)))]
  simp

/-- Nonnegativity of `PaperLib.Metric.rectifiableDensityIntegral` for everywhere-nonnegative
densities. -/
theorem rectifiableDensityIntegral_nonneg {ρ : X → ℝ} (hρ : ∀ z, 0 ≤ ρ z) (γ : ℝ → X) (a b : ℝ) :
    0 ≤ rectifiableDensityIntegral ρ γ a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn γ (Icc a b)
  · rw [rectifiableDensityIntegral_eq_integral ρ h.1 h.2]
    exact intervalIntegral.integral_nonneg ENNReal.toReal_nonneg fun s _ ↦ hρ _
  · rw [rectifiableDensityIntegral_def, ite_eq_right h]

/-- Evaluation of `PaperLib.Metric.rectifiableDensityIntegral` for a constant density $c$ along a
bounded-variation curve over $a \le b$. -/
theorem rectifiableDensityIntegral_const (c : ℝ) {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hbv : BoundedVariationOn γ (Icc a b)) :
    rectifiableDensityIntegral (fun _ ↦ c) γ a b = c * (eVariationOn γ (Icc a b)).toReal := by
  rw [rectifiableDensityIntegral_eq_integral (fun _ ↦ c) hab hbv]
  simp [mul_comm]

/-- Scaling the density by $c \in \mathbb{R}$ scales `PaperLib.Metric.rectifiableDensityIntegral`
by $c$. -/
theorem rectifiableDensityIntegral_const_mul (c : ℝ) (ρ : X → ℝ) (γ : ℝ → X) (a b : ℝ) :
    rectifiableDensityIntegral (fun z ↦ c * ρ z) γ a b =
      c * rectifiableDensityIntegral ρ γ a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn γ (Icc a b)
  · rw [rectifiableDensityIntegral_eq_integral _ h.1 h.2,
      rectifiableDensityIntegral_eq_integral _ h.1 h.2, intervalIntegral.integral_const_mul]
  · rw [rectifiableDensityIntegral_def, ite_eq_right h, rectifiableDensityIntegral_def,
      ite_eq_right h, mul_zero]

/-- Monotonicity of `PaperLib.Metric.rectifiableDensityIntegral` in the density $\rho$ under
`IntervalIntegrable` hypotheses on the arclength parameterizations. -/
theorem rectifiableDensityIntegral_mono {ρ₁ ρ₂ : X → ℝ} (hρ : ∀ z, ρ₁ z ≤ ρ₂ z) {γ : ℝ → X}
    {a b : ℝ}
    (hint₁ : IntervalIntegrable (fun s ↦ ρ₁ (naturalParameterization γ (Icc a b) a s)) volume 0
      (eVariationOn γ (Icc a b)).toReal)
    (hint₂ : IntervalIntegrable (fun s ↦ ρ₂ (naturalParameterization γ (Icc a b) a s)) volume 0
      (eVariationOn γ (Icc a b)).toReal) :
    rectifiableDensityIntegral ρ₁ γ a b ≤ rectifiableDensityIntegral ρ₂ γ a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn γ (Icc a b)
  · rw [rectifiableDensityIntegral_eq_integral ρ₁ h.1 h.2,
      rectifiableDensityIntegral_eq_integral ρ₂ h.1 h.2]
    exact intervalIntegral.integral_mono_on ENNReal.toReal_nonneg hint₁ hint₂ fun s _ ↦ hρ _
  · rw [rectifiableDensityIntegral_def, ite_eq_right h, rectifiableDensityIntegral_def,
      ite_eq_right h]

end RectifiableDensityIntegral

section RectifiableCurveMetric

variable {X : Type*} [MetricSpace X]

/-- The natural parameterization of a continuous bounded-variation curve $\gamma : \mathbb{R} \to X$
on $[a, b]$ ($a \le b$) is $1$-Lipschitz on $[0, L]$ where
$L = (\mathrm{eVariationOn}\,\gamma\,[a,b])_{\mathbb{R}}$. -/
theorem lipschitzOnWith_naturalParameterization {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b)) :
    LipschitzOnWith 1 (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) :=
  (hbv.hasUnitSpeedOn_naturalParameterization hcont hab).lipschitzOnWith

/-- At parameter $0$, `naturalParameterization γ (Icc a b) a` equals $\gamma(a)$. -/
theorem naturalParameterization_zero {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hbv : BoundedVariationOn γ (Icc a b)) :
    naturalParameterization γ (Icc a b) a 0 = γ a :=
  hbv.locallyBoundedVariationOn.naturalParameterization_zero (left_mem_Icc.mpr hab)

/-- At parameter $L = (\mathrm{eVariationOn}\,\gamma\,[a,b])_{\mathbb{R}}$,
`naturalParameterization γ (Icc a b) a` equals $\gamma(b)$. -/
theorem naturalParameterization_length {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hbv : BoundedVariationOn γ (Icc a b)) :
    naturalParameterization γ (Icc a b) a (eVariationOn γ (Icc a b)).toReal = γ b :=
  hbv.naturalParameterization_toReal_eVariationOn hab

/-- For a continuous bounded-variation curve on $[a, b]$, its natural parameterization maps $[0, L]$
into $\gamma([a, b])$. -/
theorem mapsTo_naturalParameterization {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b)) :
    MapsTo (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) (γ '' Icc a b) := by
  rw [mapsTo_iff_image_subset, hbv.image_naturalParameterization_Icc hcont hab]

/-- Bundled arclength parameterization package on $[0, 1]$ for a rectifiable joining curve
`TauCeti.IsCurveJoining γ x y` with `BoundedVariationOn γ (Icc 0 1)`: $1$-Lipschitz on $[0, L]$,
endpoints $x$ and $y$, and trace containment in $\gamma([0, 1])$. -/
theorem naturalParameterization_curveJoining_spec {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsCurveJoining γ x y) (hbv : BoundedVariationOn γ (Icc 0 1)) :
    LipschitzOnWith 1 (naturalParameterization γ (Icc 0 1) 0)
        (Icc 0 (eVariationOn γ (Icc 0 1)).toReal) ∧
      naturalParameterization γ (Icc 0 1) 0 0 = x ∧
      naturalParameterization γ (Icc 0 1) 0 (eVariationOn γ (Icc 0 1)).toReal = y ∧
      MapsTo (naturalParameterization γ (Icc 0 1) 0)
        (Icc 0 (eVariationOn γ (Icc 0 1)).toReal) (γ '' Icc 0 1) :=
  ⟨lipschitzOnWith_naturalParameterization zero_le_one hγ.continuousOn hbv,
    (naturalParameterization_zero zero_le_one hbv).trans hγ.source,
    (naturalParameterization_length zero_le_one hbv).trans hγ.target,
    mapsTo_naturalParameterization zero_le_one hγ.continuousOn hbv⟩

/-- Continuity of $\rho$ along $\gamma([a, b])$ makes $\rho \circ \tilde{\gamma}$ interval
integrable over $[0, L]$ for a continuous bounded-variation curve $\gamma$. -/
lemma intervalIntegrable_comp_naturalParameterization {ρ : X → ℝ} {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b))
    (hρ : ContinuousOn ρ (γ '' Icc a b)) :
    IntervalIntegrable (fun s ↦ ρ (naturalParameterization γ (Icc a b) a s)) volume 0
      (eVariationOn γ (Icc a b)).toReal := by
  have hnp : ContinuousOn (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) :=
    (lipschitzOnWith_naturalParameterization hab hcont hbv).continuousOn
  have hcomp : ContinuousOn (fun s ↦ ρ (naturalParameterization γ (Icc a b) a s))
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) :=
    hρ.comp hnp (mapsTo_naturalParameterization hab hcont hbv)
  rw [← uIcc_of_le ENNReal.toReal_nonneg] at hcomp
  exact hcomp.intervalIntegrable

/-- Nonnegativity of `PaperLib.Metric.rectifiableDensityIntegral` when $\gamma$ is continuous on
$[a, b]$ and $\rho \ge 0$ on $\gamma([a, b])$. -/
theorem rectifiableDensityIntegral_nonneg_of_mem {ρ : X → ℝ} {γ : ℝ → X} {a b : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) (hρ : ∀ z ∈ γ '' Icc a b, 0 ≤ ρ z) :
    0 ≤ rectifiableDensityIntegral ρ γ a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn γ (Icc a b)
  · rw [rectifiableDensityIntegral_eq_integral ρ h.1 h.2]
    refine intervalIntegral.integral_nonneg ENNReal.toReal_nonneg fun s hs ↦ ?_
    exact hρ _ (mapsTo_naturalParameterization h.1 hcont h.2 hs)
  · rw [rectifiableDensityIntegral_def, ite_eq_right h]

/-- Monotonicity of `PaperLib.Metric.rectifiableDensityIntegral` in the density $\rho$ on
$\gamma([a, b])$ when $\gamma$ is continuous on $[a, b]$ and both $\rho_1, \rho_2$ are continuous
on $\gamma([a, b])$. -/
theorem rectifiableDensityIntegral_mono_of_continuousOn {ρ₁ ρ₂ : X → ℝ} {γ : ℝ → X} {a b : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) (hρ₁ : ContinuousOn ρ₁ (γ '' Icc a b))
    (hρ₂ : ContinuousOn ρ₂ (γ '' Icc a b)) (hle : ∀ z ∈ γ '' Icc a b, ρ₁ z ≤ ρ₂ z) :
    rectifiableDensityIntegral ρ₁ γ a b ≤ rectifiableDensityIntegral ρ₂ γ a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn γ (Icc a b)
  · rw [rectifiableDensityIntegral_eq_integral ρ₁ h.1 h.2,
      rectifiableDensityIntegral_eq_integral ρ₂ h.1 h.2]
    refine intervalIntegral.integral_mono_on ENNReal.toReal_nonneg
      (intervalIntegrable_comp_naturalParameterization h.1 hcont h.2 hρ₁)
      (intervalIntegrable_comp_naturalParameterization h.1 hcont h.2 hρ₂) fun s hs ↦ ?_
    exact hle _ (mapsTo_naturalParameterization h.1 hcont h.2 hs)
  · rw [rectifiableDensityIntegral_def, ite_eq_right h, rectifiableDensityIntegral_def,
      ite_eq_right h]

/-- Bound `PaperLib.Metric.rectifiableDensityIntegral ρ γ a b ≤ M * L` when $\rho \le M$ along a
continuous bounded-variation curve $\gamma$. -/
theorem rectifiableDensityIntegral_le_const_mul_length {ρ : X → ℝ} {γ : ℝ → X} {a b M : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b))
    (hρ : ContinuousOn ρ (γ '' Icc a b)) (hle : ∀ z ∈ γ '' Icc a b, ρ z ≤ M) :
    rectifiableDensityIntegral ρ γ a b ≤ M * (eVariationOn γ (Icc a b)).toReal := by
  calc
    rectifiableDensityIntegral ρ γ a b
        ≤ rectifiableDensityIntegral (fun _ ↦ M) γ a b :=
      rectifiableDensityIntegral_mono_of_continuousOn hcont hρ continuousOn_const hle
    _ = M * (eVariationOn γ (Icc a b)).toReal := rectifiableDensityIntegral_const M hab hbv

/-- Congruence of `PaperLib.Metric.rectifiableDensityIntegral` under density agreement on
$\gamma([a, b])$ for continuous curves $\gamma$. -/
theorem rectifiableDensityIntegral_congr_density {ρ₁ ρ₂ : X → ℝ} {γ : ℝ → X} {a b : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) (heq : EqOn ρ₁ ρ₂ (γ '' Icc a b)) :
    rectifiableDensityIntegral ρ₁ γ a b = rectifiableDensityIntegral ρ₂ γ a b := by
  by_cases h : a ≤ b ∧ BoundedVariationOn γ (Icc a b)
  · rw [rectifiableDensityIntegral_eq_integral ρ₁ h.1 h.2,
      rectifiableDensityIntegral_eq_integral ρ₂ h.1 h.2]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ENNReal.toReal_nonneg] at hs
    exact heq (mapsTo_naturalParameterization h.1 hcont h.2 hs)
  · rw [rectifiableDensityIntegral_def, ite_eq_right h, rectifiableDensityIntegral_def,
      ite_eq_right h]

/-- Congruence of `PaperLib.Metric.rectifiableDensityIntegral` under curve agreement
`Set.EqOn γ₁ γ₂ (Icc a b)` for continuous curves $\gamma_1$. -/
theorem rectifiableDensityIntegral_congr (ρ : X → ℝ) {γ₁ γ₂ : ℝ → X} {a b : ℝ}
    (hcont : ContinuousOn γ₁ (Icc a b)) (heq : EqOn γ₁ γ₂ (Icc a b)) :
    rectifiableDensityIntegral ρ γ₁ a b = rectifiableDensityIntegral ρ γ₂ a b := by
  have hvar : eVariationOn γ₁ (Icc a b) = eVariationOn γ₂ (Icc a b) :=
    eVariationOn.eq_of_eqOn heq
  have hbv_iff : BoundedVariationOn γ₁ (Icc a b) ↔ BoundedVariationOn γ₂ (Icc a b) := by
    simp only [BoundedVariationOn, hvar]
  by_cases h : a ≤ b ∧ BoundedVariationOn γ₁ (Icc a b)
  · have h₂ : BoundedVariationOn γ₂ (Icc a b) := hbv_iff.mp h.2
    have hcont₂ : ContinuousOn γ₂ (Icc a b) := hcont.congr heq.symm
    have hv : EqOn (variationOnFromTo γ₁ (Icc a b) a) (variationOnFromTo γ₂ (Icc a b) a)
        (Icc a b) := fun t ht ↦ by
      rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1,
        eVariationOn.eq_of_eqOn (heq.mono inter_subset_left)]
    have hnp : EqOn (naturalParameterization γ₁ (Icc a b) a)
        (naturalParameterization γ₂ (Icc a b) a) (Icc 0 (eVariationOn γ₂ (Icc a b)).toReal) :=
      h₂.eqOn_naturalParameterization hcont₂ h.1 fun t ht ↦ by
        rw [Function.comp_apply, ← hv ht,
          h.2.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
            (left_mem_Icc.mpr h.1) ht, heq ht]
    rw [rectifiableDensityIntegral_eq_integral ρ h.1 h.2,
      rectifiableDensityIntegral_eq_integral ρ h.1 h₂, hvar]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ENNReal.toReal_nonneg] at hs
    exact congrArg ρ (hnp hs)
  · have h' : ¬ (a ≤ b ∧ BoundedVariationOn γ₂ (Icc a b)) := by
      simpa [hbv_iff] using h
    rw [rectifiableDensityIntegral_def, ite_eq_right h, rectifiableDensityIntegral_def,
      ite_eq_right h']

/-- Invariance of `PaperLib.Metric.rectifiableDensityIntegral` under continuous monotone
reparameterizations $\varphi : [c, d] \to [a, b]$ with $\varphi(c) = a$ and $\varphi(d) = b$. -/
theorem rectifiableDensityIntegral_comp_of_monotoneOn (ρ : X → ℝ) {γ : ℝ → X} {φ : ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hcont : ContinuousOn γ (Icc a b))
    (hbv : BoundedVariationOn γ (Icc a b)) (hφ : ContinuousOn φ (Icc c d))
    (hφm : MonotoneOn φ (Icc c d)) (hφc : φ c = a) (hφd : φ d = b) :
    rectifiableDensityIntegral ρ (γ ∘ φ) c d = rectifiableDensityIntegral ρ γ a b := by
  have himg : φ '' Icc c d = Icc a b := by
    rw [hφ.image_Icc_of_monotoneOn hcd hφm, hφc, hφd]
  have hvar : eVariationOn (γ ∘ φ) (Icc c d) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_monotoneOn γ φ hφm, himg]
  have hbv_comp : BoundedVariationOn (γ ∘ φ) (Icc c d) := by
    rwa [BoundedVariationOn, hvar]
  have hnp := hbv.eqOn_naturalParameterization_comp_of_monotoneOn hcont hcd hφ hφm hφc hφd
  rw [rectifiableDensityIntegral_eq_integral ρ hcd hbv_comp,
    rectifiableDensityIntegral_eq_integral ρ hab hbv, hvar]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ENNReal.toReal_nonneg] at hs
  exact congrArg ρ (hnp hs)

/-- Invariance of `PaperLib.Metric.rectifiableDensityIntegral` under continuous antitone
(orientation-reversing) reparameterizations $\varphi : [c, d] \to [a, b]$ with $\varphi(c) = b$
and $\varphi(d) = a$. -/
theorem rectifiableDensityIntegral_comp_of_antitoneOn (ρ : X → ℝ) {γ : ℝ → X} {φ : ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hcont : ContinuousOn γ (Icc a b))
    (hbv : BoundedVariationOn γ (Icc a b)) (hφ : ContinuousOn φ (Icc c d))
    (hφm : AntitoneOn φ (Icc c d)) (hφc : φ c = b) (hφd : φ d = a) :
    rectifiableDensityIntegral ρ (γ ∘ φ) c d = rectifiableDensityIntegral ρ γ a b := by
  have himg : φ '' Icc c d = Icc a b := by
    rw [hφ.image_Icc_of_antitoneOn hcd hφm, hφc, hφd]
  have hvar : eVariationOn (γ ∘ φ) (Icc c d) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_antitoneOn γ φ hφm, himg]
  have hbv_comp : BoundedVariationOn (γ ∘ φ) (Icc c d) := by
    rwa [BoundedVariationOn, hvar]
  have hnp := hbv.eqOn_naturalParameterization_comp_of_antitoneOn hcont hcd hφ hφm hφc hφd
  rw [rectifiableDensityIntegral_eq_integral ρ hcd hbv_comp,
    rectifiableDensityIntegral_eq_integral ρ hab hbv, hvar]
  have hcongr : ∫ s in (0 : ℝ)..(eVariationOn γ (Icc a b)).toReal,
      ρ (naturalParameterization (γ ∘ φ) (Icc c d) c s) =
      ∫ s in (0 : ℝ)..(eVariationOn γ (Icc a b)).toReal,
        ρ (naturalParameterization γ (Icc a b) a ((eVariationOn γ (Icc a b)).toReal - s)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ENNReal.toReal_nonneg] at hs
    exact congrArg ρ (hnp hs)
  rw [hcongr, intervalIntegral.integral_comp_sub_left
    (fun s ↦ ρ (naturalParameterization γ (Icc a b) a s)) (eVariationOn γ (Icc a b)).toReal,
    sub_zero, sub_self]

/-- Splitting `PaperLib.Metric.rectifiableDensityIntegral` at an intermediate parameter
$b \in [a, c]$. -/
theorem rectifiableDensityIntegral_split {ρ : X → ℝ} {γ : ℝ → X} {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcont : ContinuousOn γ (Icc a c)) (hbv : BoundedVariationOn γ (Icc a c))
    (hρ : ContinuousOn ρ (γ '' Icc a c)) :
    rectifiableDensityIntegral ρ γ a b + rectifiableDensityIntegral ρ γ b c =
      rectifiableDensityIntegral ρ γ a c := by
  have hac : a ≤ c := hab.trans hbc
  have hsub₁ : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have hsub₂ : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  have hbv₁ : BoundedVariationOn γ (Icc a b) := hbv.mono hsub₁
  have hbv₂ : BoundedVariationOn γ (Icc b c) := hbv.mono hsub₂
  have hvar_add : eVariationOn γ (Icc a b) + eVariationOn γ (Icc b c) =
      eVariationOn γ (Icc a c) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc γ hab hbc (mem_univ b)
  let L₁ : ℝ := (eVariationOn γ (Icc a b)).toReal
  let L₂ : ℝ := (eVariationOn γ (Icc b c)).toReal
  let L : ℝ := (eVariationOn γ (Icc a c)).toReal
  have hL : L₁ + L₂ = L := by
    dsimp only [L₁, L₂, L]
    rw [← ENNReal.toReal_add hbv₁ hbv₂, hvar_add]
  have hnp₁ : EqOn (naturalParameterization γ (Icc a c) a) (naturalParameterization γ (Icc a b) a)
      (Icc 0 L₁) := by
    refine hbv₁.eqOn_naturalParameterization (hcont.mono hsub₁) hab fun t ht ↦ ?_
    have hvt : variationOnFromTo γ (Icc a b) a t = variationOnFromTo γ (Icc a c) a t := by
      rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1,
        inter_eq_self_of_subset_right (Icc_subset_Icc_right ht.2),
        inter_eq_self_of_subset_right (Icc_subset_Icc_right (ht.2.trans hbc))]
    rw [Function.comp_apply, hvt]
    exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr hac) (hsub₁ ht)
  have hnp₂ : EqOn (fun u ↦ naturalParameterization γ (Icc a c) a (L₁ + u))
      (naturalParameterization γ (Icc b c) b) (Icc 0 L₂) := by
    refine hbv₂.eqOn_naturalParameterization (hcont.mono hsub₂) hbc fun t ht ↦ ?_
    have hvt : L₁ + variationOnFromTo γ (Icc b c) b t = variationOnFromTo γ (Icc a c) a t := by
      have hL₁_eq : L₁ = variationOnFromTo γ (Icc a c) a b := by
        dsimp only [L₁]
        rw [variationOnFromTo.eq_of_le _ _ hab, inter_eq_self_of_subset_right hsub₁]
      have hvt_eq : variationOnFromTo γ (Icc b c) b t = variationOnFromTo γ (Icc a c) b t := by
        rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1,
          inter_eq_self_of_subset_right (Icc_subset_Icc_right ht.2),
          inter_eq_self_of_subset_right ((Icc_subset_Icc_right ht.2).trans hsub₂)]
      rw [hL₁_eq, hvt_eq]
      exact variationOnFromTo.add hbv.locallyBoundedVariationOn (left_mem_Icc.mpr hac)
        ⟨hab, hbc⟩ (hsub₂ ht)
    rw [Function.comp_apply, hvt]
    exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr hac) (hsub₂ ht)
  have hint : IntervalIntegrable (fun s ↦ ρ (naturalParameterization γ (Icc a c) a s)) volume 0 L :=
    intervalIntegrable_comp_naturalParameterization hac hcont hbv hρ
  have hL₁_mem : L₁ ∈ uIcc 0 L := by
    rw [uIcc_of_le (hL ▸ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact ⟨ENNReal.toReal_nonneg, hL ▸ le_add_of_nonneg_right ENNReal.toReal_nonneg⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hL₁_mem))
    (hint.mono_set (uIcc_subset_uIcc_right hL₁_mem))
  rw [rectifiableDensityIntegral_eq_integral ρ hab hbv₁,
    rectifiableDensityIntegral_eq_integral ρ hbc hbv₂,
    rectifiableDensityIntegral_eq_integral ρ hac hbv, ← hsplit]
  congr 1
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ENNReal.toReal_nonneg] at hs
    exact congrArg ρ (hnp₁ hs).symm
  · have hcomp := intervalIntegral.integral_comp_add_left
      (fun s ↦ ρ (naturalParameterization γ (Icc a c) a s)) L₁ (a := 0) (b := L₂)
    simp only [add_zero] at hcomp
    rw [← hL, ← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ENNReal.toReal_nonneg] at hu
    exact congrArg ρ (hnp₂ hu).symm

end RectifiableCurveMetric

section CurveConcat

/-- Concatenation of two curves $\gamma_1, \gamma_2 : \mathbb{R} \to X$ on $[0, 1]$: runs
$\gamma_1(2 t)$ for $t \le \frac{1}{2}$ and $\gamma_2(2 t - 1)$ for $t > \frac{1}{2}$. -/
noncomputable def curveConcat {X : Type*} (γ₁ γ₂ : ℝ → X) (t : ℝ) : X :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

/-- Definitional unfolding of `PaperLib.Metric.curveConcat`. -/
lemma curveConcat_def {X : Type*} (γ₁ γ₂ : ℝ → X) :
    curveConcat γ₁ γ₂ = fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1) := by
  funext t
  rw [curveConcat]

/-- Concatenating two joining curves `γ₁` from $x$ to $y$ and `γ₂` from $y$ to $z$ produces a
joining curve from $x$ to $z$. -/
theorem isCurveJoining_curveConcat {X : Type*} [TopologicalSpace X] {γ₁ γ₂ : ℝ → X} {x y z : X}
    (h₁ : TauCeti.IsCurveJoining γ₁ x y) (h₂ : TauCeti.IsCurveJoining γ₂ y z) :
    TauCeti.IsCurveJoining (curveConcat γ₁ γ₂) x z where
  continuousOn := by
    have hcont₁ : Continuous (fun t : ℝ ↦ 2 * t) := continuous_const.mul continuous_id
    have hcont₂ : Continuous (fun t : ℝ ↦ 2 * t - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have hleft : ContinuousOn (curveConcat γ₁ γ₂) (Icc 0 (1 / 2)) := by
      refine (h₁.continuousOn.comp hcont₁.continuousOn fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht ↦ ?_
      rw [curveConcat_def]
      exact ite_eq_left ht.2
    have hright : ContinuousOn (curveConcat γ₁ γ₂) (Icc (1 / 2) 1) := by
      refine (h₂.continuousOn.comp hcont₂.continuousOn fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht ↦ ?_
      rw [curveConcat_def]
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · norm_num [h₁.target, h₂.source]
      · exact ite_eq_right hlt.not_ge
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  source := by norm_num [curveConcat_def, h₁.source]
  target := by norm_num [curveConcat_def, h₂.target]

/-- Concatenation preserves image containment in a subset $D \subseteq X$. -/
theorem mapsTo_curveConcat {X : Type*} {γ₁ γ₂ : ℝ → X} {D : Set X} (h₁ : MapsTo γ₁ (Icc 0 1) D)
    (h₂ : MapsTo γ₂ (Icc 0 1) D) : MapsTo (curveConcat γ₁ γ₂) (Icc 0 1) D := by
  intro t ht
  rw [curveConcat_def]
  dsimp only
  split_ifs with hle
  · exact h₁ ⟨by linarith [ht.1], by linarith⟩
  · exact h₂ ⟨by linarith, by linarith [ht.2]⟩

/-- Concatenation preserves bounded variation on $[0, 1]$, and
`PaperLib.Metric.rectifiableDensityIntegral` is additive under concatenation for continuous
densities along the curve. -/
theorem boundedVariationOn_and_rectifiableDensityIntegral_curveConcat {X : Type*} [MetricSpace X]
    {γ₁ γ₂ : ℝ → X} {x y z : X} (h₁ : TauCeti.IsCurveJoining γ₁ x y)
    (h₂ : TauCeti.IsCurveJoining γ₂ y z) (hbv₁ : BoundedVariationOn γ₁ (Icc 0 1))
    (hbv₂ : BoundedVariationOn γ₂ (Icc 0 1)) {ρ : X → ℝ} (hρ₁ : ContinuousOn ρ (γ₁ '' Icc 0 1))
    (hρ₂ : ContinuousOn ρ (γ₂ '' Icc 0 1)) :
    BoundedVariationOn (curveConcat γ₁ γ₂) (Icc 0 1) ∧
      rectifiableDensityIntegral ρ (curveConcat γ₁ γ₂) 0 1 =
        rectifiableDensityIntegral ρ γ₁ 0 1 + rectifiableDensityIntegral ρ γ₂ 0 1 := by
  let γ := curveConcat γ₁ γ₂
  have hγ : TauCeti.IsCurveJoining γ x z := isCurveJoining_curveConcat h₁ h₂
  have heq₁ : EqOn γ (fun t ↦ γ₁ (2 * t)) (Icc 0 (1 / 2)) := fun t ht ↦ by
    dsimp only [γ]
    rw [curveConcat_def]
    exact ite_eq_left ht.2
  have heq₂ : EqOn γ (fun t ↦ γ₂ (2 * t - 1)) (Icc (1 / 2) 1) := fun t ht ↦ by
    dsimp only [γ]
    rw [curveConcat_def]
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · norm_num [h₁.target, h₂.source]
    · exact ite_eq_right hlt.not_ge
  have hφ₁_mono : MonotoneOn (fun t : ℝ ↦ 2 * t) (Icc 0 (1 / 2)) := fun _ _ _ _ hst ↦ by linarith
  have hφ₂_mono : MonotoneOn (fun t : ℝ ↦ 2 * t - 1) (Icc (1 / 2) 1) := fun _ _ _ _ hst ↦ by
    linarith
  have hφ₁_img : (fun t : ℝ ↦ 2 * t) '' Icc 0 (1 / 2) = Icc 0 1 := by
    rw [(by fun_prop : Continuous fun t : ℝ ↦ 2 * t).continuousOn.image_Icc_of_monotoneOn
      (by norm_num) hφ₁_mono]
    norm_num
  have hφ₂_img : (fun t : ℝ ↦ 2 * t - 1) '' Icc (1 / 2) 1 = Icc 0 1 := by
    rw [(by fun_prop : Continuous fun t : ℝ ↦ 2 * t - 1).continuousOn.image_Icc_of_monotoneOn
      (by norm_num) hφ₂_mono]
    norm_num
  have hvar₁ : eVariationOn γ (Icc 0 (1 / 2)) = eVariationOn γ₁ (Icc 0 1) := by
    rw [eVariationOn.eq_of_eqOn heq₁]
    change eVariationOn (γ₁ ∘ fun t : ℝ ↦ 2 * t) (Icc 0 (1 / 2)) = _
    rw [eVariationOn.comp_eq_of_monotoneOn γ₁ _ hφ₁_mono, hφ₁_img]
  have hvar₂ : eVariationOn γ (Icc (1 / 2) 1) = eVariationOn γ₂ (Icc 0 1) := by
    rw [eVariationOn.eq_of_eqOn heq₂]
    change eVariationOn (γ₂ ∘ fun t : ℝ ↦ 2 * t - 1) (Icc (1 / 2) 1) = _
    rw [eVariationOn.comp_eq_of_monotoneOn γ₂ _ hφ₂_mono, hφ₂_img]
  have hvar_add : eVariationOn γ (Icc 0 (1 / 2)) + eVariationOn γ (Icc (1 / 2) 1) =
      eVariationOn γ (Icc 0 1) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc γ
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (mem_univ _)
  have hbv : BoundedVariationOn γ (Icc 0 1) := by
    rw [BoundedVariationOn, ← hvar_add, hvar₁, hvar₂, ENNReal.add_ne_top]
    exact ⟨hbv₁, hbv₂⟩
  have himg_sub : γ '' Icc 0 1 ⊆ γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1 := by
    rintro w ⟨t, ht, rfl⟩
    by_cases hle : t ≤ 1 / 2
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩,
        by dsimp only [γ]; rw [curveConcat_def]; exact (ite_eq_left hle).symm⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩,
        by dsimp only [γ]; rw [curveConcat_def]; exact (ite_eq_right hle).symm⟩
  have hρ_union : ContinuousOn ρ (γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1) :=
    hρ₁.union_of_isClosed hρ₂ (isCompact_Icc.image_of_continuousOn h₁.continuousOn).isClosed
      (isCompact_Icc.image_of_continuousOn h₂.continuousOn).isClosed
  have hsplit := rectifiableDensityIntegral_split (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hγ.continuousOn hbv (hρ_union.mono himg_sub)
  have hint₁ : rectifiableDensityIntegral ρ γ 0 (1 / 2) = rectifiableDensityIntegral ρ γ₁ 0 1 := by
    rw [rectifiableDensityIntegral_congr ρ (hγ.continuousOn.mono (Icc_subset_Icc_right
      (by norm_num))) heq₁]
    exact rectifiableDensityIntegral_comp_of_monotoneOn ρ zero_le_one (by norm_num)
      h₁.continuousOn hbv₁ (by fun_prop) hφ₁_mono (by norm_num) (by norm_num)
  have hint₂ : rectifiableDensityIntegral ρ γ (1 / 2) 1 = rectifiableDensityIntegral ρ γ₂ 0 1 := by
    rw [rectifiableDensityIntegral_congr ρ (hγ.continuousOn.mono (Icc_subset_Icc_left
      (by norm_num))) heq₂]
    exact rectifiableDensityIntegral_comp_of_monotoneOn ρ zero_le_one (by norm_num)
      h₂.continuousOn hbv₂ (by fun_prop) hφ₂_mono (by norm_num) (by norm_num)
  exact ⟨hbv, by rw [← hsplit, hint₁, hint₂]⟩

end CurveConcat

/-! ### $\mathrm{Lip}_\alpha$-extension domains and the Gehring--Martio curve condition -/

section LipAlphaExtensionDomains

variable {X : Type*} [MetricSpace X]

/-- A subset $D \subseteq X$ of a metric space is a **$\mathrm{Lip}_\alpha$-extension domain** if
$D$ is open, connected, has nonempty frontier, and there exists $M > 0$ such that every locally
$\alpha$-Hölder function $f : X \to \mathbb{R}$ on $D$ is globally $\alpha$-Hölder on $D$ with
$\|f\|_{\alpha, D} \le M\,\|f\|_{\mathrm{loc}, \alpha, D}$. -/
def IsLipAlphaExtensionDomain (D : Set X) (α : ℝ) : Prop :=
  IsOpen D ∧ IsConnected D ∧ (frontier D).Nonempty ∧
    ∃ M : ℝ, 0 < M ∧ ∀ f : X → ℝ, IsLocalHolderOn α f D →
      IsGlobalHolderOn α f D ∧ holderSeminormOn α f D ≤ M * localHolderSeminormOn α f D

/-- Definitional unfolding of `PaperLib.Metric.IsLipAlphaExtensionDomain`. -/
lemma isLipAlphaExtensionDomain_def (D : Set X) (α : ℝ) :
    IsLipAlphaExtensionDomain D α = (IsOpen D ∧ IsConnected D ∧ (frontier D).Nonempty ∧
      ∃ M : ℝ, 0 < M ∧ ∀ f : X → ℝ, IsLocalHolderOn α f D →
        IsGlobalHolderOn α f D ∧ holderSeminormOn α f D ≤ M * localHolderSeminormOn α f D) := by
  rw [IsLipAlphaExtensionDomain]

/-- Characterization of `PaperLib.Metric.IsLipAlphaExtensionDomain`. -/
@[grind =]
lemma isLipAlphaExtensionDomain_iff {D : Set X} {α : ℝ} :
    IsLipAlphaExtensionDomain D α ↔ IsOpen D ∧ IsConnected D ∧ (frontier D).Nonempty ∧
      ∃ M : ℝ, 0 < M ∧ ∀ f : X → ℝ, IsLocalHolderOn α f D →
        IsGlobalHolderOn α f D ∧ holderSeminormOn α f D ≤ M * localHolderSeminormOn α f D := by
  rw [isLipAlphaExtensionDomain_def]

/-- Openness of a $\mathrm{Lip}_\alpha$-extension domain. -/
lemma IsLipAlphaExtensionDomain.isOpen {D : Set X} {α : ℝ}
    (hD : IsLipAlphaExtensionDomain D α) : IsOpen D :=
  hD.1

/-- Connectedness of a $\mathrm{Lip}_\alpha$-extension domain. -/
lemma IsLipAlphaExtensionDomain.isConnected {D : Set X} {α : ℝ}
    (hD : IsLipAlphaExtensionDomain D α) : IsConnected D :=
  hD.2.1

/-- Nonemptiness of the frontier of a $\mathrm{Lip}_\alpha$-extension domain. -/
lemma IsLipAlphaExtensionDomain.frontier_nonempty {D : Set X} {α : ℝ}
    (hD : IsLipAlphaExtensionDomain D α) : (frontier D).Nonempty :=
  hD.2.2.1

end LipAlphaExtensionDomains

section GehringMartioCurveBound

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $D \subseteq X$ satisfies the **Gehring--Martio curve bound** with exponent $\alpha$
and constant $C_D \ge 0$ if every pair $x, y \in D$ can be joined by a continuous bounded-variation
curve $\gamma$ in $D$ satisfying
$\int_\gamma \mathrm{infDist}(z, \partial D)^{\alpha - 1}\,ds \le
C_D\,\mathrm{dist}(x, y)^\alpha$. -/
def HasGehringMartioCurveBound (D : Set X) (α C_D : ℝ) : Prop :=
  0 ≤ C_D ∧ ∀ x ∈ D, ∀ y ∈ D, ∃ γ : ℝ → X,
    TauCeti.IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) D ∧
      rectifiableDensityIntegral (fun z ↦ infDist z (frontier D) ^ (α - 1)) γ 0 1 ≤
        C_D * dist x y ^ α

/-- Definitional unfolding of `PaperLib.Metric.HasGehringMartioCurveBound`. -/
lemma hasGehringMartioCurveBound_def (D : Set X) (α C_D : ℝ) :
    HasGehringMartioCurveBound D α C_D = (0 ≤ C_D ∧ ∀ x ∈ D, ∀ y ∈ D, ∃ γ : ℝ → X,
      TauCeti.IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) D ∧
        rectifiableDensityIntegral (fun z ↦ infDist z (frontier D) ^ (α - 1)) γ 0 1 ≤
          C_D * dist x y ^ α) := by
  rw [HasGehringMartioCurveBound]

/-- Characterization of `PaperLib.Metric.HasGehringMartioCurveBound`. -/
@[grind =]
lemma hasGehringMartioCurveBound_iff {D : Set X} {α C_D : ℝ} :
    HasGehringMartioCurveBound D α C_D ↔ 0 ≤ C_D ∧ ∀ x ∈ D, ∀ y ∈ D, ∃ γ : ℝ → X,
      TauCeti.IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) D ∧
        rectifiableDensityIntegral (fun z ↦ infDist z (frontier D) ^ (α - 1)) γ 0 1 ≤
          C_D * dist x y ^ α := by
  rw [hasGehringMartioCurveBound_def]

/-- Nonnegativity of the constant in `PaperLib.Metric.HasGehringMartioCurveBound`. -/
lemma HasGehringMartioCurveBound.nonneg {D : Set X} {α C_D : ℝ}
    (h : HasGehringMartioCurveBound D α C_D) : 0 ≤ C_D :=
  h.1

/-- Monotonicity of `PaperLib.Metric.HasGehringMartioCurveBound` in the constant $C_D$. -/
theorem HasGehringMartioCurveBound.mono {D : Set X} {α C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (h : HasGehringMartioCurveBound D α C₁) : HasGehringMartioCurveBound D α C₂ := by
  refine ⟨h.1.trans hC, fun x hx y hy ↦ ?_⟩
  obtain ⟨γ, hγ, hbv, hmaps, hint⟩ := h.2 x hx y hy
  exact ⟨γ, hγ, hbv, hmaps, hint.trans (mul_le_mul_of_nonneg_right hC
    (Real.rpow_nonneg dist_nonneg α))⟩

end GehringMartioCurveBound

end

end PaperLib.Metric
