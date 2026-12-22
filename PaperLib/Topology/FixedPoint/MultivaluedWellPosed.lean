module

public import PaperLib.Topology.FixedPoint.Nadler

/-!
# Strict Multivalued Fixed Points, Weakly Picard Operators, and Endpoint Well-Posedness

This module develops fixed-point sets $\mathrm{Fix}(T)$ and strict fixed-point (endpoint) sets
$\mathrm{SFix}(T)$ of multivalued mappings, closed-valued and nonempty-closed-valued regularity
classes ($\mathcal{CL}(X)$), singleton Pompeiu–Hausdorff boundedness and zero-distance
characterizations, multivalued weakly Picard ($\mathcal{MWP}$) operators together with the
Nadler-to-$\mathcal{MWP}$ bridge on complete metric spaces, endpoint well-posedness with respect to
the Pompeiu–Hausdorff distance (`Metric.IsMultivaluedWellPosedOn`,
`Metric.IsMultivaluedWellPosed`), real `hausdorffDist` characterizations and Petrușel–Rus endpoint
well-posedness for multivalued contractions admitting a strict fixed point, and concrete
`[Nontrivial]` separating and positive witnesses on $\mathbb{R}$.

## Main declarations

- `Function.multivaluedFixedPoints`, `Function.IsStrictMultivaluedFixedPt`,
  `Function.strictMultivaluedFixedPoints`: multivalued fixed-point set $\mathrm{Fix}(T)$, strict
  fixed points (endpoints) $T(x) = \{x\}$, strict fixed-point set $\mathrm{SFix}(T)$, inclusion
  $\mathrm{SFix}(T) \subseteq \mathrm{Fix}(T)$, and singleton bridges to `Function.fixedPoints`.
- `Metric.IsClosedValued`, `Metric.IsNonemptyClosedValued`,
  `Metric.isBounded_of_hausdorffEDist_singleton_ne_top`,
  `IsClosed.eq_singleton_iff_hausdorffEDist_zero`,
  `Metric.tendsto_hausdorffEDist_zero_iff_tendsto_hausdorffDist_zero`: closed-valuedness classes
  and singleton Pompeiu–Hausdorff boundedness, zero-distance, and convergence equivalences.
- `Metric.IsMultivaluedWeaklyPicard`,
  `Metric.IsMultivaluedContractionWith.isMultivaluedWeaklyPicard`,
  `Metric.IsMultivaluedContraction.isMultivaluedWeaklyPicard`: multivalued weakly Picard
  ($\mathcal{MWP}$) operators and the Nadler-to-$\mathcal{MWP}$ theorem on complete metric spaces.
- `Metric.IsMultivaluedWellPosedOn`, `Metric.IsMultivaluedWellPosed`,
  `Metric.IsClosedBoundedValued.isMultivaluedWellPosedOn_iff`,
  `Metric.IsClosedBoundedValued.isMultivaluedWellPosed_iff`,
  `Metric.IsMultivaluedContractionWith.isMultivaluedWellPosed`: endpoint well-posedness with
  respect to the Pompeiu–Hausdorff distance, real `hausdorffDist` equivalences on $CB(X)$-valued
  maps, and endpoint well-posedness of contractions admitting a strict fixed point.
- `Metric.isMultivaluedWeaklyPicard_Icc_half`, `Metric.not_isMultivaluedWellPosed_Icc_half`,
  `Metric.isMultivaluedContractionWith_closedBall_abs_half`,
  `Metric.isMultivaluedWellPosed_closedBall_abs_half`: `[Nontrivial]` witnesses on $\mathbb{R}$.

## References

* Farshid Khojasteh, *On the $(s,r)$-contractive multi-valued operator and affirmative answer to
  an open question*, arXiv:2209.03404 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set
open scoped NNReal Topology ENNReal

/-! ### Multivalued Fixed-Point Sets and Strict Fixed Points (Endpoints) -/

namespace Function

section FixedPointSets

variable {X : Type*}

/-- The fixed-point set $\mathrm{Fix}(T) = \{x \in X : x \in T(x)\}$ of a multivalued mapping
$T : X \to \mathcal{P}(X)$. -/
def multivaluedFixedPoints (T : X → Set X) : Set X := {x | x ∈ T x}

/-- Definitional unfolding of `Function.multivaluedFixedPoints`. -/
lemma multivaluedFixedPoints_def (T : X → Set X) :
    multivaluedFixedPoints T = {x | x ∈ T x} := rfl

/-- Membership characterization for `Function.multivaluedFixedPoints`. -/
@[simp, grind =]
lemma mem_multivaluedFixedPoints {T : X → Set X} {x : X} :
    x ∈ multivaluedFixedPoints T ↔ x ∈ T x := Iff.rfl

/-- A point belongs to `Function.multivaluedFixedPoints` if and only if it satisfies
`Function.IsMultivaluedFixedPt`. -/
lemma mem_multivaluedFixedPoints_iff_isMultivaluedFixedPt {T : X → Set X} {x : X} :
    x ∈ multivaluedFixedPoints T ↔ IsMultivaluedFixedPt T x := by
  rw [mem_multivaluedFixedPoints, isMultivaluedFixedPt_iff]

/-- The multivalued fixed-point set of the singleton correspondence $x \mapsto \{f(x)\}$ coincides
with `Function.fixedPoints f`. -/
@[simp]
theorem multivaluedFixedPoints_singleton (f : X → X) :
    multivaluedFixedPoints (fun x ↦ {f x}) = Function.fixedPoints f := by
  ext x
  rw [mem_multivaluedFixedPoints_iff_isMultivaluedFixedPt, isMultivaluedFixedPt_singleton_iff,
    mem_fixedPoints]

/-- A point $x \in X$ is a *strict fixed point* (or *endpoint* / *stationary point*) of a
multivalued mapping $T : X \to \mathcal{P}(X)$ if $T(x) = \{x\}$. -/
def IsStrictMultivaluedFixedPt (T : X → Set X) (x : X) : Prop := T x = {x}

/-- Definitional unfolding of `Function.IsStrictMultivaluedFixedPt`. -/
lemma isStrictMultivaluedFixedPt_def (T : X → Set X) (x : X) :
    IsStrictMultivaluedFixedPt T x = (T x = {x}) := rfl

/-- Characterization of `Function.IsStrictMultivaluedFixedPt`. -/
@[simp, grind =]
lemma isStrictMultivaluedFixedPt_iff {T : X → Set X} {x : X} :
    IsStrictMultivaluedFixedPt T x ↔ T x = {x} := Iff.rfl

/-- Every strict fixed point of $T$ is a multivalued fixed point of $T$. -/
lemma IsStrictMultivaluedFixedPt.isMultivaluedFixedPt {T : X → Set X} {x : X}
    (h : IsStrictMultivaluedFixedPt T x) : IsMultivaluedFixedPt T x := by
  rw [isStrictMultivaluedFixedPt_iff] at h
  rw [isMultivaluedFixedPt_iff, h]
  exact mem_singleton x

/-- At any strict fixed point $x$ of $T$, the value $T(x)$ is nonempty. -/
lemma IsStrictMultivaluedFixedPt.nonempty {T : X → Set X} {x : X}
    (h : IsStrictMultivaluedFixedPt T x) : (T x).Nonempty := by
  rw [isStrictMultivaluedFixedPt_iff] at h
  rw [h]
  exact singleton_nonempty x

/-- A point $x$ is a strict multivalued fixed point of the singleton correspondence
$y \mapsto \{f(y)\}$ if and only if $x$ is a fixed point of $f$. -/
lemma isStrictMultivaluedFixedPt_singleton_iff {f : X → X} {x : X} :
    IsStrictMultivaluedFixedPt (fun y ↦ {f y}) x ↔ IsFixedPt f x := by
  simp [IsFixedPt]

/-- The strict fixed-point (endpoint) set $\mathrm{SFix}(T) = \{x \in X : T(x) = \{x\}\}$ of a
multivalued mapping $T : X \to \mathcal{P}(X)$. -/
def strictMultivaluedFixedPoints (T : X → Set X) : Set X := {x | T x = {x}}

/-- Definitional unfolding of `Function.strictMultivaluedFixedPoints`. -/
lemma strictMultivaluedFixedPoints_def (T : X → Set X) :
    strictMultivaluedFixedPoints T = {x | T x = {x}} := rfl

/-- Membership characterization for `Function.strictMultivaluedFixedPoints`. -/
@[simp, grind =]
lemma mem_strictMultivaluedFixedPoints {T : X → Set X} {x : X} :
    x ∈ strictMultivaluedFixedPoints T ↔ T x = {x} := Iff.rfl

/-- A point belongs to `Function.strictMultivaluedFixedPoints` if and only if it satisfies
`Function.IsStrictMultivaluedFixedPt`. -/
lemma mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt {T : X → Set X} {x : X} :
    x ∈ strictMultivaluedFixedPoints T ↔ IsStrictMultivaluedFixedPt T x := Iff.rfl

/-- Every strict fixed point of $T$ belongs to the fixed-point set of $T$:
$\mathrm{SFix}(T) \subseteq \mathrm{Fix}(T)$. -/
theorem strictMultivaluedFixedPoints_subset_multivaluedFixedPoints (T : X → Set X) :
    strictMultivaluedFixedPoints T ⊆ multivaluedFixedPoints T := by
  intro x hx
  rw [mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt] at hx
  exact mem_multivaluedFixedPoints_iff_isMultivaluedFixedPt.mpr hx.isMultivaluedFixedPt

/-- The strict fixed-point set of the singleton correspondence $x \mapsto \{f(x)\}$ coincides with
`Function.fixedPoints f`. -/
@[simp]
theorem strictMultivaluedFixedPoints_singleton (f : X → X) :
    strictMultivaluedFixedPoints (fun x ↦ {f x}) = Function.fixedPoints f := by
  ext x
  rw [mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt,
    isStrictMultivaluedFixedPt_singleton_iff, mem_fixedPoints]

end FixedPointSets

end Function

/-! ### Closed-Valuedness Predicates and Singleton Hausdorff Bridges -/

namespace Metric

section ClosedValued

variable {X : Type*} [TopologicalSpace X]

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a topological space is *closed valued* if
$T(x)$ is closed for every $x \in X$. -/
def IsClosedValued (T : X → Set X) : Prop := ∀ x, IsClosed (T x)

/-- Definitional unfolding of `Metric.IsClosedValued`. -/
lemma isClosedValued_def (T : X → Set X) : IsClosedValued T = (∀ x, IsClosed (T x)) := rfl

/-- Unfolding characterization of `Metric.IsClosedValued`. -/
@[simp, grind =]
lemma isClosedValued_iff {T : X → Set X} : IsClosedValued T ↔ ∀ x, IsClosed (T x) := Iff.rfl

/-- Every value of a closed-valued mapping is closed. -/
lemma IsClosedValued.isClosed {T : X → Set X} (hT : IsClosedValued T) (x : X) :
    IsClosed (T x) := hT x

/-- In a $T_1$ space, every singleton-valued mapping $x \mapsto \{f(x)\}$ is closed valued. -/
lemma isClosedValued_singleton [T1Space X] (f : X → X) :
    IsClosedValued (fun x ↦ {f x}) :=
  fun _ ↦ isClosed_singleton

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a topological space is
*nonempty-closed valued* ($T : X \to \mathcal{CL}(X)$) if $T(x)$ is nonempty and closed for every
$x \in X$. -/
def IsNonemptyClosedValued (T : X → Set X) : Prop := ∀ x, (T x).Nonempty ∧ IsClosed (T x)

/-- Definitional unfolding of `Metric.IsNonemptyClosedValued`. -/
lemma isNonemptyClosedValued_def (T : X → Set X) :
    IsNonemptyClosedValued T = (∀ x, (T x).Nonempty ∧ IsClosed (T x)) := rfl

/-- Unfolding characterization of `Metric.IsNonemptyClosedValued`. -/
@[simp, grind =]
lemma isNonemptyClosedValued_iff {T : X → Set X} :
    IsNonemptyClosedValued T ↔ ∀ x, (T x).Nonempty ∧ IsClosed (T x) := Iff.rfl

/-- Every value of a nonempty-closed-valued mapping is nonempty. -/
lemma IsNonemptyClosedValued.nonempty {T : X → Set X} (hT : IsNonemptyClosedValued T) (x : X) :
    (T x).Nonempty := (hT x).1

/-- Every value of a nonempty-closed-valued mapping is closed. -/
lemma IsNonemptyClosedValued.isClosed {T : X → Set X} (hT : IsNonemptyClosedValued T) (x : X) :
    IsClosed (T x) := (hT x).2

/-- Every nonempty-closed-valued mapping is closed valued. -/
lemma IsNonemptyClosedValued.isClosedValued {T : X → Set X} (hT : IsNonemptyClosedValued T) :
    IsClosedValued T :=
  fun x ↦ hT.isClosed x

/-- In a $T_1$ space, every singleton-valued mapping $x \mapsto \{f(x)\}$ is nonempty-closed
valued. -/
lemma isNonemptyClosedValued_singleton [T1Space X] (f : X → X) :
    IsNonemptyClosedValued (fun x ↦ {f x}) :=
  fun x ↦ ⟨singleton_nonempty (f x), isClosed_singleton⟩

end ClosedValued

section ClosedBoundedBridges

variable {X : Type*} [PseudoMetricSpace X]

/-- Every closed-bounded-valued mapping on a pseudometric space is nonempty-closed valued. -/
lemma IsClosedBoundedValued.isNonemptyClosedValued {T : X → Set X}
    (hT : IsClosedBoundedValued T) : IsNonemptyClosedValued T :=
  isNonemptyClosedValued_iff.mpr fun x ↦ ⟨hT.nonempty x, hT.isClosed x⟩

/-- Every closed-bounded-valued mapping on a pseudometric space is closed valued. -/
lemma IsClosedBoundedValued.isClosedValued {T : X → Set X}
    (hT : IsClosedBoundedValued T) : IsClosedValued T :=
  hT.isNonemptyClosedValued.isClosedValued

end ClosedBoundedBridges

section SingletonHausdorff

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- If a subset $s \subseteq X$ has finite Hausdorff extended distance from a singleton $\{x\}$,
then $s$ is bounded. -/
theorem isBounded_of_hausdorffEDist_singleton_ne_top {x : X} {s : Set X}
    (h : hausdorffEDist {x} s ≠ ⊤) : Bornology.IsBounded s := by
  refine (isBounded_closedBall (x := x) (r := (hausdorffEDist {x} s).toReal)).subset
    fun y hy ↦ mem_closedBall.mpr ?_
  have hed : edist y x ≤ hausdorffEDist {x} s := by
    simpa only [infEDist_singleton, hausdorffEDist_comm] using
      infEDist_le_hausdorffEDist_of_mem (s := s) (t := {x}) hy
  rw [edist_dist] at hed
  exact (ENNReal.ofReal_le_iff_le_toReal h).mp hed

/-- A subset $s \subseteq X$ of a pseudometric space has finite Hausdorff extended distance from a
singleton $\{x\}$ if and only if $s$ is nonempty and metrically bounded. -/
theorem hausdorffEDist_singleton_ne_top_iff {x : X} {s : Set X} :
    hausdorffEDist {x} s ≠ ⊤ ↔ s.Nonempty ∧ Bornology.IsBounded s :=
  ⟨fun h ↦ ⟨nonempty_of_hausdorffEDist_ne_top (singleton_nonempty x) h,
      isBounded_of_hausdorffEDist_singleton_ne_top h⟩,
    fun ⟨hne, hb⟩ ↦ hausdorffEDist_ne_top_of_nonempty_of_bounded (singleton_nonempty x) hne
      isBounded_singleton hb⟩

/-- Any closed subset $s \subseteq X$ at finite Hausdorff extended distance from a singleton
$\{x\}$ is nonempty, closed, and bounded (`Metric.IsClosedBounded`). -/
theorem isClosedBounded_of_isClosed_of_hausdorffEDist_singleton_ne_top {x : X} {s : Set X}
    (hs : IsClosed s) (h : hausdorffEDist {x} s ≠ ⊤) : IsClosedBounded s :=
  isClosedBounded_iff.mpr
    ⟨nonempty_of_hausdorffEDist_ne_top (singleton_nonempty x) h, hs,
      isBounded_of_hausdorffEDist_singleton_ne_top h⟩

/-- A closed subset $s \subseteq X$ of a pseudometric space belongs to $CB(X)$
(`Metric.IsClosedBounded`) if and only if it has finite Hausdorff extended distance from $\{x\}$. -/
theorem _root_.IsClosed.isClosedBounded_iff_hausdorffEDist_singleton_ne_top {s : Set X}
    (hs : IsClosed s) (x : X) :
    IsClosedBounded s ↔ hausdorffEDist {x} s ≠ ⊤ := by
  rw [isClosedBounded_iff, hausdorffEDist_singleton_ne_top_iff]
  exact ⟨fun ⟨hne, _, hb⟩ ↦ ⟨hne, hb⟩, fun ⟨hne, hb⟩ ↦ ⟨hne, hs, hb⟩⟩

/-- Every closed-bounded subset $A \subseteq X$ of a pseudometric space has finite Hausdorff
extended distance from any singleton $\{x\}$. -/
theorem IsClosedBounded.hausdorffEDist_singleton_ne_top {A : Set X} (hA : IsClosedBounded A)
    (x : X) : hausdorffEDist {x} A ≠ ⊤ :=
  (hA.isClosed.isClosedBounded_iff_hausdorffEDist_singleton_ne_top x).mp hA

/-- Every value $T(x)$ of a closed-bounded-valued mapping on a pseudometric space has finite
Hausdorff extended distance from $\{x\}$. -/
theorem IsClosedBoundedValued.hausdorffEDist_singleton_ne_top {T : X → Set X}
    (hT : IsClosedBoundedValued T) (x : X) : hausdorffEDist {x} (T x) ≠ ⊤ :=
  (hT.isClosedBounded x).hausdorffEDist_singleton_ne_top x

/-- When $(s_n)$ and $(t_n)$ eventually have finite Hausdorff extended distance, convergence
$H_e(s_n, t_n) \to 0$ in $\mathbb{R}_{\ge 0}^\infty$ is equivalent to convergence
$H(s_n, t_n) \to 0$ in $\mathbb{R}$. -/
theorem tendsto_hausdorffEDist_zero_iff_tendsto_hausdorffDist_zero {s t : ℕ → Set X}
    (hfin : ∀ᶠ n in Filter.atTop, hausdorffEDist (s n) (t n) ≠ ⊤) :
    Filter.Tendsto (fun n ↦ hausdorffEDist (s n) (t n)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n ↦ hausdorffDist (s n) (t n)) Filter.atTop (nhds 0) := by
  constructor
  · intro h
    simpa only [hausdorffDist, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · intro h
    have hof : Tendsto (fun n ↦ ENNReal.ofReal (hausdorffDist (s n) (t n))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
    refine hof.congr' ?_
    filter_upwards [hfin] with n hn
    exact ENNReal.ofReal_toReal hn

end PseudoMetric

section T1PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [T1Space X]

/-- In a $T_1$ pseudometric space, a closed set $s \subseteq X$ equals the singleton $\{x\}$ if and
only if $H_e(\{x\}, s) = 0$. -/
theorem _root_.IsClosed.eq_singleton_iff_hausdorffEDist_zero {s : Set X} (hs : IsClosed s) {x : X} :
    s = {x} ↔ hausdorffEDist {x} s = 0 := by
  rw [isClosed_singleton.hausdorffEDist_zero_iff hs, eq_comm]

/-- For a closed-valued mapping $T$ on a $T_1$ pseudometric space, $x \in \mathrm{SFix}(T)$ if and
only if $H_e(\{x\}, T(x)) = 0$. -/
theorem IsClosedValued.mem_strictMultivaluedFixedPoints_iff_hausdorffEDist_zero {T : X → Set X}
    (hT : IsClosedValued T) {x : X} :
    x ∈ Function.strictMultivaluedFixedPoints T ↔ hausdorffEDist {x} (T x) = 0 := by
  rw [Function.mem_strictMultivaluedFixedPoints,
    (hT.isClosed x).eq_singleton_iff_hausdorffEDist_zero]

/-- For a closed-bounded-valued mapping $T$ on a $T_1$ pseudometric space, $x \in \mathrm{SFix}(T)$
if and only if $H(\{x\}, T(x)) = 0$. -/
theorem IsClosedBoundedValued.mem_strictMultivaluedFixedPoints_iff_hausdorffDist_zero
    {T : X → Set X} (hT : IsClosedBoundedValued T) {x : X} :
    x ∈ Function.strictMultivaluedFixedPoints T ↔ hausdorffDist {x} (T x) = 0 := by
  have hfin : hausdorffEDist {x} (T x) ≠ ⊤ := hT.hausdorffEDist_singleton_ne_top x
  rw [Function.mem_strictMultivaluedFixedPoints,
    isClosed_singleton.hausdorffDist_zero_iff_eq (hT.isClosed x) hfin, eq_comm]

end T1PseudoMetric

end SingletonHausdorff

/-! ### Multivalued Weakly Picard ($\mathcal{MWP}$) Operators and Nadler Bridge -/

section MultivaluedWeaklyPicard

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a topological space is a *multivalued
weakly Picard ($\mathcal{MWP}$) operator* if $T$ is nonempty-closed valued and for every $x \in X$
and every $y \in T(x)$ there exists an iterative selection sequence $(u_n)_{n \in \mathbb{N}}$ with
$u_0 = x$, $u_1 = y$, and $u_{n+1} \in T(u_n)$ for all $n \in \mathbb{N}$ converging to some
$z \in \mathrm{Fix}(T)$. -/
def IsMultivaluedWeaklyPicard (T : X → Set X) : Prop :=
  IsNonemptyClosedValued T ∧
    ∀ x : X, ∀ y ∈ T x, ∃ u : ℕ → X,
      u 0 = x ∧ u 1 = y ∧ (∀ n : ℕ, u (n + 1) ∈ T (u n)) ∧
        ∃ z ∈ Function.multivaluedFixedPoints T, Filter.Tendsto u Filter.atTop (nhds z)

/-- Definitional unfolding of `Metric.IsMultivaluedWeaklyPicard`. -/
lemma isMultivaluedWeaklyPicard_def (T : X → Set X) :
    IsMultivaluedWeaklyPicard T =
      (IsNonemptyClosedValued T ∧
        ∀ x : X, ∀ y ∈ T x, ∃ u : ℕ → X,
          u 0 = x ∧ u 1 = y ∧ (∀ n : ℕ, u (n + 1) ∈ T (u n)) ∧
            ∃ z ∈ Function.multivaluedFixedPoints T, Filter.Tendsto u Filter.atTop (nhds z)) := rfl

/-- Unfolding characterization of `Metric.IsMultivaluedWeaklyPicard`. -/
@[grind =]
lemma isMultivaluedWeaklyPicard_iff {T : X → Set X} :
    IsMultivaluedWeaklyPicard T ↔
      IsNonemptyClosedValued T ∧
        ∀ x : X, ∀ y ∈ T x, ∃ u : ℕ → X,
          u 0 = x ∧ u 1 = y ∧ (∀ n : ℕ, u (n + 1) ∈ T (u n)) ∧
            ∃ z ∈ Function.multivaluedFixedPoints T, Filter.Tendsto u Filter.atTop (nhds z) :=
  Iff.rfl

/-- Every multivalued weakly Picard operator is nonempty-closed valued. -/
lemma IsMultivaluedWeaklyPicard.isNonemptyClosedValued {T : X → Set X}
    (hT : IsMultivaluedWeaklyPicard T) : IsNonemptyClosedValued T := hT.1

/-- Every multivalued weakly Picard operator is closed valued. -/
lemma IsMultivaluedWeaklyPicard.isClosedValued {T : X → Set X} (hT : IsMultivaluedWeaklyPicard T) :
    IsClosedValued T := hT.1.isClosedValued

/-- From any initial pair $x \in X$ and $y \in T(x)$, a multivalued weakly Picard operator admits a
convergent iterative selection sequence $(u_n)$ whose limit lies in $\mathrm{Fix}(T)$. -/
lemma IsMultivaluedWeaklyPicard.exists_orbit {T : X → Set X} (hT : IsMultivaluedWeaklyPicard T)
    {x y : X} (hy : y ∈ T x) :
    ∃ u : ℕ → X, u 0 = x ∧ u 1 = y ∧ (∀ n : ℕ, u (n + 1) ∈ T (u n)) ∧
      ∃ z ∈ Function.multivaluedFixedPoints T, Filter.Tendsto u Filter.atTop (nhds z) :=
  hT.2 x y hy

/-- Every multivalued weakly Picard operator on a nonempty topological space admits at least one
fixed point ($\mathrm{Fix}(T) \ne \emptyset$). -/
theorem IsMultivaluedWeaklyPicard.multivaluedFixedPoints_nonempty [Nonempty X] {T : X → Set X}
    (hT : IsMultivaluedWeaklyPicard T) :
    (Function.multivaluedFixedPoints T).Nonempty := by
  classical
  let x₀ : X := Classical.arbitrary X
  obtain ⟨y, hy⟩ := hT.isNonemptyClosedValued.nonempty x₀
  obtain ⟨_, -, -, -, z, hz, -⟩ := hT.exists_orbit hy
  exact ⟨z, hz⟩

end Topological

section NadlerBridge

private lemma geom_add_step_bound {a : ℕ → ℝ} {L q : ℝ} (hL₀ : 0 ≤ L) (hLq : L < q)
    (ha₀ : ∀ n, 0 ≤ a n) (hstep : ∀ n, a (n + 1) ≤ L * a n + q ^ (n + 1)) (n : ℕ) :
    a n ≤ (a 0 + q / (q - L)) * q ^ n := by
  have hqL : 0 < q - L := sub_pos.mpr hLq
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, le_add_iff_nonneg_right]
    exact div_nonneg (hL₀.trans hLq.le) hqL.le
  | succ k ih =>
    have hcoeff : L * (a 0 + q / (q - L)) + q ≤ (a 0 + q / (q - L)) * q := by
      have hid : (a 0 + q / (q - L)) * (q - L) = a 0 * (q - L) + q := by
        rw [add_mul, div_mul_cancel₀ _ hqL.ne']
      linarith [mul_nonneg (ha₀ 0) hqL.le]
    have hqn : 0 ≤ q ^ k := pow_nonneg (hL₀.trans hLq.le) k
    calc a (k + 1) ≤ L * a k + q ^ (k + 1) := hstep k
      _ ≤ L * ((a 0 + q / (q - L)) * q ^ k) + q ^ (k + 1) := by gcongr
      _ = (L * (a 0 + q / (q - L)) + q) * q ^ k := by rw [pow_succ']; ring
      _ ≤ ((a 0 + q / (q - L)) * q) * q ^ k := by gcongr
      _ = (a 0 + q / (q - L)) * q ^ (k + 1) := by rw [pow_succ']; ring

/-- **Nadler-to-$\mathcal{MWP}$ Theorem** (explicit constant form): every multivalued contraction
$T : X \to CB(X)$ with constant $L \in [0, 1)$ on a complete metric space is a multivalued weakly
Picard ($\mathcal{MWP}$) operator. -/
theorem IsMultivaluedContractionWith.isMultivaluedWeaklyPicard {X : Type*} [MetricSpace X]
    [CompleteSpace X] {L : ℝ} {T : X → Set X} (hT : IsMultivaluedContractionWith L T) :
    IsMultivaluedWeaklyPicard T := by
  classical
  refine ⟨hT.isClosedBoundedValued.isNonemptyClosedValued, fun x₀ x₁ hx₁ ↦ ?_⟩
  let q : ℝ := (L + 1) / 2
  have hLq : L < q := by dsimp [q]; linarith [hT.lt_one]
  have hq₀ : 0 ≤ q := hT.nonneg.trans hLq.le
  have hq_pos : 0 < q := hT.nonneg.trans_lt hLq
  have hq₁ : q < 1 := by dsimp [q]; linarith [hT.lt_one]
  have hnext : ∀ (n : ℕ) (p : {p : X × X // p.2 ∈ T p.1}),
      ∃ z ∈ T p.val.2, dist p.val.2 z < L * dist p.val.1 p.val.2 + q ^ (n + 1) := by
    intro n p
    have hlt : hausdorffDist (T p.val.1) (T p.val.2) < L * dist p.val.1 p.val.2 + q ^ (n + 1) :=
      lt_of_le_of_lt (hT.hausdorffDist_le_mul p.val.1 p.val.2)
        (lt_add_of_pos_right _ (pow_pos hq_pos (n + 1)))
    exact (hT.isClosedBoundedValued.isClosedBounded p.val.1).exists_dist_lt_of_hausdorffDist_lt
      (hT.isClosedBoundedValued.isClosedBounded p.val.2) p.property hlt
  let seq : ℕ → {p : X × X // p.2 ∈ T p.1} :=
    Nat.rec ⟨(x₀, x₁), hx₁⟩ fun n p ↦ ⟨(p.val.2, (hnext n p).choose), (hnext n p).choose_spec.1⟩
  let u : ℕ → X := fun n ↦ (seq n).val.1
  have hu_mem : ∀ n, u (n + 1) ∈ T (u n) := fun n ↦ (seq n).property
  have hstep : ∀ n, dist (u (n + 1)) (u (n + 2)) ≤ L * dist (u n) (u (n + 1)) + q ^ (n + 1) :=
    fun n ↦ le_of_lt (hnext n (seq n)).choose_spec.2
  let C : ℝ := dist (u 0) (u 1) + q / (q - L)
  have hbound : ∀ n, dist (u n) (u (n + 1)) ≤ C * q ^ n :=
    geom_add_step_bound hT.nonneg hLq (fun _ ↦ dist_nonneg) hstep
  have hsum : Summable (fun n ↦ dist (u n) (u (n + 1))) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hbound
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_left C)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  have hz_dist : Tendsto (fun n ↦ dist (u n) z) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hz
  have hz_dist_succ : Tendsto (fun n ↦ dist z (u (n + 1))) atTop (𝓝 0) := by
    simpa only [dist_comm] using (tendsto_add_atTop_iff_nat 1).mpr hz_dist
  have hinf_le : ∀ n, infDist z (T z) ≤ L * dist (u n) z + dist z (u (n + 1)) := by
    intro n
    have hdube : infDist (u (n + 1)) (T z) ≤ hausdorffDist (T (u n)) (T z) :=
      (hT.isClosedBoundedValued.isClosedBounded (u n)).infDist_le_hausdorffDist_of_mem
        (hT.isClosedBoundedValued.isClosedBounded z) (hu_mem n)
    have hcontr : hausdorffDist (T (u n)) (T z) ≤ L * dist (u n) z :=
      hT.hausdorffDist_le_mul (u n) z
    calc infDist z (T z)
        ≤ infDist (u (n + 1)) (T z) + dist z (u (n + 1)) := infDist_le_infDist_add_dist
      _ ≤ hausdorffDist (T (u n)) (T z) + dist z (u (n + 1)) := by gcongr
      _ ≤ L * dist (u n) z + dist z (u (n + 1)) := by gcongr
  have htend_rhs : Tendsto (fun n ↦ L * dist (u n) z + dist z (u (n + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hz_dist).add hz_dist_succ
  have hzero : infDist z (T z) = 0 :=
    le_antisymm (ge_of_tendsto htend_rhs (Eventually.of_forall hinf_le)) infDist_nonneg
  have hz_fix : z ∈ Function.multivaluedFixedPoints T :=
    Function.mem_multivaluedFixedPoints.mpr
      ((hT.isClosedBoundedValued.isClosedBounded z).mem_iff_infDist_zero.mpr hzero)
  exact ⟨u, rfl, rfl, hu_mem, z, hz_fix, hz⟩

/-- **Nadler-to-$\mathcal{MWP}$ Theorem**: every multivalued contraction $T : X \to CB(X)$ on a
complete metric space is a multivalued weakly Picard ($\mathcal{MWP}$) operator. -/
theorem IsMultivaluedContraction.isMultivaluedWeaklyPicard {X : Type*} [MetricSpace X]
    [CompleteSpace X] {T : X → Set X} (hT : IsMultivaluedContraction T) :
    IsMultivaluedWeaklyPicard T := by
  obtain ⟨_, hL⟩ := isMultivaluedContraction_iff.mp hT
  exact hL.isMultivaluedWeaklyPicard

end NadlerBridge

end MultivaluedWeaklyPicard

/-! ### Endpoint Well-Posedness with Respect to Pompeiu–Hausdorff Distance -/

section MultivaluedWellPosed

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The fixed-point problem for a multivalued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric
space is *well-posed on $Y \subseteq X$* with respect to the Pompeiu–Hausdorff distance (endpoint
well-posedness) if $\mathrm{SFix}(T) = \{z\}$ for some $z \in X$ and every sequence $(u_n)$ in $Y$
satisfying $H_e(\{u_n\}, T(u_n)) \to 0$ converges to $z$ ($d(u_n, z) \to 0$). -/
def IsMultivaluedWellPosedOn (Y : Set X) (T : X → Set X) : Prop :=
  ∃ z : X, Function.strictMultivaluedFixedPoints T = {z} ∧
    ∀ u : ℕ → X, (∀ n : ℕ, u n ∈ Y) →
      Filter.Tendsto (fun n ↦ hausdorffEDist {u n} (T (u n))) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n ↦ dist (u n) z) Filter.atTop (nhds 0)

/-- Definitional unfolding of `Metric.IsMultivaluedWellPosedOn`. -/
lemma isMultivaluedWellPosedOn_def (Y : Set X) (T : X → Set X) :
    IsMultivaluedWellPosedOn Y T =
      (∃ z : X, Function.strictMultivaluedFixedPoints T = {z} ∧
        ∀ u : ℕ → X, (∀ n : ℕ, u n ∈ Y) →
          Filter.Tendsto (fun n ↦ hausdorffEDist {u n} (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ dist (u n) z) Filter.atTop (nhds 0)) := rfl

/-- Unfolding characterization of `Metric.IsMultivaluedWellPosedOn`. -/
@[grind =]
lemma isMultivaluedWellPosedOn_iff {Y : Set X} {T : X → Set X} :
    IsMultivaluedWellPosedOn Y T ↔
      ∃ z : X, Function.strictMultivaluedFixedPoints T = {z} ∧
        ∀ u : ℕ → X, (∀ n : ℕ, u n ∈ Y) →
          Filter.Tendsto (fun n ↦ hausdorffEDist {u n} (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ dist (u n) z) Filter.atTop (nhds 0) := Iff.rfl

/-- The fixed-point problem for a multivalued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric
space is *well-posed* with respect to the Pompeiu–Hausdorff distance (endpoint well-posedness) if
it is well-posed on the whole space $X$. -/
def IsMultivaluedWellPosed (T : X → Set X) : Prop :=
  IsMultivaluedWellPosedOn Set.univ T

/-- Definitional unfolding of `Metric.IsMultivaluedWellPosed`. -/
lemma isMultivaluedWellPosed_def (T : X → Set X) :
    IsMultivaluedWellPosed T = IsMultivaluedWellPosedOn Set.univ T := rfl

/-- Unfolding characterization of `Metric.IsMultivaluedWellPosed`. -/
@[grind =]
lemma isMultivaluedWellPosed_iff {T : X → Set X} :
    IsMultivaluedWellPosed T ↔
      ∃ z : X, Function.strictMultivaluedFixedPoints T = {z} ∧
        ∀ u : ℕ → X,
          Filter.Tendsto (fun n ↦ hausdorffEDist {u n} (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ dist (u n) z) Filter.atTop (nhds 0) := by
  simp only [isMultivaluedWellPosed_def, isMultivaluedWellPosedOn_iff, mem_univ, forall_const]

/-- Endpoint well-posedness is antimonotone in the domain restriction $Y_1 \subseteq Y_2$. -/
theorem IsMultivaluedWellPosedOn.mono {Y₁ Y₂ : Set X} {T : X → Set X}
    (h : IsMultivaluedWellPosedOn Y₂ T) (hsub : Y₁ ⊆ Y₂) : IsMultivaluedWellPosedOn Y₁ T := by
  rcases h with ⟨z, hz, hu⟩
  exact ⟨z, hz, fun u hY₁ ht ↦ hu u (fun n ↦ hsub (hY₁ n)) ht⟩

/-- Global endpoint well-posedness implies endpoint well-posedness on every subset
$Y \subseteq X$. -/
theorem IsMultivaluedWellPosed.isMultivaluedWellPosedOn {T : X → Set X}
    (h : IsMultivaluedWellPosed T) (Y : Set X) : IsMultivaluedWellPosedOn Y T :=
  h.mono (subset_univ Y)

/-- For a closed-bounded-valued mapping $T$, endpoint well-posedness on $Y$ is equivalently
formulated using the real Hausdorff distance $H(\{u_n\}, T(u_n)) \to 0$. -/
theorem IsClosedBoundedValued.isMultivaluedWellPosedOn_iff {Y : Set X} {T : X → Set X}
    (hT : IsClosedBoundedValued T) :
    IsMultivaluedWellPosedOn Y T ↔
      ∃ z : X, Function.strictMultivaluedFixedPoints T = {z} ∧
        ∀ u : ℕ → X, (∀ n : ℕ, u n ∈ Y) →
          Filter.Tendsto (fun n ↦ hausdorffDist {u n} (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ dist (u n) z) Filter.atTop (nhds 0) := by
  rw [Metric.isMultivaluedWellPosedOn_iff]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦
    forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  have hfin : ∀ᶠ n in atTop, hausdorffEDist {u n} (T (u n)) ≠ ⊤ :=
    Eventually.of_forall fun n ↦ hT.hausdorffEDist_singleton_ne_top (u n)
  rw [tendsto_hausdorffEDist_zero_iff_tendsto_hausdorffDist_zero hfin]

/-- For a closed-bounded-valued mapping $T$, global endpoint well-posedness is equivalently
formulated using the real Hausdorff distance $H(\{u_n\}, T(u_n)) \to 0$. -/
theorem IsClosedBoundedValued.isMultivaluedWellPosed_iff {T : X → Set X}
    (hT : IsClosedBoundedValued T) :
    IsMultivaluedWellPosed T ↔
      ∃ z : X, Function.strictMultivaluedFixedPoints T = {z} ∧
        ∀ u : ℕ → X,
          Filter.Tendsto (fun n ↦ hausdorffDist {u n} (T (u n))) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ dist (u n) z) Filter.atTop (nhds 0) := by
  simp only [isMultivaluedWellPosed_def, hT.isMultivaluedWellPosedOn_iff, mem_univ, forall_const]

/-- Quantitative endpoint stability estimate $d(u, z) \le (1 - L)^{-1} H(\{u\}, T(u))$ for a
multivalued contraction $T$ with constant $L \in [0, 1)$ admitting a strict fixed point $z$
($T(z) = \{z\}$). -/
theorem IsMultivaluedContractionWith.dist_le_inv_sub_mul_hausdorffDist {L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedContractionWith L T) {z : X}
    (hz : Function.IsStrictMultivaluedFixedPt T z) (u : X) :
    dist u z ≤ (1 - L)⁻¹ * hausdorffDist {u} (T u) := by
  have h1L : 0 < 1 - L := sub_pos.mpr hT.lt_one
  have htz : T z = {z} := Function.isStrictMultivaluedFixedPt_iff.mp hz
  have hfin : hausdorffEDist {u} (T u) ≠ ⊤ :=
    hT.isClosedBoundedValued.hausdorffEDist_singleton_ne_top u
  have htri : hausdorffDist {u} (T z) ≤ hausdorffDist {u} (T u) + L * dist u z :=
    (hausdorffDist_triangle hfin).trans (by gcongr; exact hT.hausdorffDist_le_mul u z)
  rw [htz, hausdorffDist_singleton] at htri
  have hstep : (1 - L) * dist u z ≤ hausdorffDist {u} (T u) := by linarith
  calc dist u z = (1 - L)⁻¹ * ((1 - L) * dist u z) := by
        rw [inv_mul_cancel_left₀ h1L.ne']
    _ ≤ (1 - L)⁻¹ * hausdorffDist {u} (T u) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr h1L.le)

end PseudoMetric

section ContractionWellPosed

variable {X : Type*} [MetricSpace X]

/-- If a multivalued contraction $T$ on a metric space admits a strict fixed point $z$
($T(z) = \{z\}$), then $z$ is the unique multivalued fixed point of $T$:
$\mathrm{Fix}(T) = \{z\}$. -/
theorem IsMultivaluedContractionWith.multivaluedFixedPoints_eq_singleton {L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedContractionWith L T) {z : X}
    (hz : Function.IsStrictMultivaluedFixedPt T z) :
    Function.multivaluedFixedPoints T = {z} := by
  ext x
  rw [Function.mem_multivaluedFixedPoints, mem_singleton_iff]
  constructor
  · intro hx
    have htz : T z = {z} := Function.isStrictMultivaluedFixedPt_iff.mp hz
    have hle : infDist x (T z) ≤ L * dist x z :=
      ((hT.isClosedBoundedValued.isClosedBounded x).infDist_le_hausdorffDist_of_mem
        (hT.isClosedBoundedValued.isClosedBounded z) hx).trans (hT.hausdorffDist_le_mul x z)
    rw [htz, infDist_singleton] at hle
    by_contra hne
    have hpos : 0 < dist x z := dist_pos.mpr hne
    linarith [mul_lt_mul_of_pos_right hT.lt_one hpos]
  · rintro rfl
    exact Function.isMultivaluedFixedPt_iff.mp hz.isMultivaluedFixedPt

/-- If a multivalued contraction $T$ on a metric space admits a strict fixed point $z$, then
$\mathrm{SFix}(T) = \{z\}$. -/
theorem IsMultivaluedContractionWith.strictMultivaluedFixedPoints_eq_singleton {L : ℝ}
    {T : X → Set X} (hT : IsMultivaluedContractionWith L T) {z : X}
    (hz : Function.IsStrictMultivaluedFixedPt T z) :
    Function.strictMultivaluedFixedPoints T = {z} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · exact (Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T).trans_eq
      (hT.multivaluedFixedPoints_eq_singleton hz)
  · exact Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mpr hz

/-- **Petrușel–Rus Endpoint Well-Posedness Theorem** (explicit constant form): every multivalued
contraction $T : X \to CB(X)$ on a metric space admitting a strict fixed point $z$ ($T(z) = \{z\}$)
is endpoint well-posed with respect to the Pompeiu–Hausdorff distance. -/
theorem IsMultivaluedContractionWith.isMultivaluedWellPosed {L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedContractionWith L T) {z : X}
    (hz : Function.IsStrictMultivaluedFixedPt T z) :
    IsMultivaluedWellPosed T := by
  rw [hT.isClosedBoundedValued.isMultivaluedWellPosed_iff]
  refine ⟨z, hT.strictMultivaluedFixedPoints_eq_singleton hz, fun u ht ↦ ?_⟩
  have hrhs : Tendsto (fun n ↦ (1 - L)⁻¹ * hausdorffDist {u n} (T (u n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul ht
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ hT.dist_le_inv_sub_mul_hausdorffDist hz (u n)) hrhs

/-- **Petrușel–Rus Endpoint Well-Posedness Theorem**: every multivalued contraction
$T : X \to CB(X)$ on a metric space admitting a strict fixed point $z$ ($T(z) = \{z\}$) is
endpoint well-posed with respect to the Pompeiu–Hausdorff distance. -/
theorem IsMultivaluedContraction.isMultivaluedWellPosed {T : X → Set X}
    (hT : IsMultivaluedContraction T) {z : X}
    (hz : Function.IsStrictMultivaluedFixedPt T z) :
    IsMultivaluedWellPosed T := by
  obtain ⟨_, hL⟩ := isMultivaluedContraction_iff.mp hT
  exact hL.isMultivaluedWellPosed hz

end ContractionWellPosed

end MultivaluedWellPosed

end Metric

namespace ContractingWith

/-- Every Banach contraction $f : X \to X$ on a complete metric space induces a multivalued weakly
Picard operator $x \mapsto \{f(x)\}$. -/
theorem isMultivaluedWeaklyPicard_singleton {X : Type*} [MetricSpace X] [CompleteSpace X]
    {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) :
    Metric.IsMultivaluedWeaklyPicard (fun x ↦ {f x}) :=
  hf.isMultivaluedContractionWith_singleton.isMultivaluedWeaklyPicard

/-- Every Banach contraction $f : X \to X$ on a nonempty complete metric space induces an endpoint
well-posed singleton correspondence $x \mapsto \{f(x)\}$. -/
theorem isMultivaluedWellPosed_singleton {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) :
    Metric.IsMultivaluedWellPosed (fun x ↦ {f x}) :=
  hf.isMultivaluedContractionWith_singleton.isMultivaluedWellPosed
    (Function.isStrictMultivaluedFixedPt_singleton_iff.mpr hf.fixedPoint_isFixedPt)

end ContractingWith

/-! ### Concrete `[Nontrivial]` Witnesses on $\mathbb{R}$ -/

namespace Metric

section Witnesses

/-- The genuine non-singleton multivalued contraction $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is a
multivalued weakly Picard ($\mathcal{MWP}$) operator. -/
theorem isMultivaluedWeaklyPicard_Icc_half :
    IsMultivaluedWeaklyPicard (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  isMultivaluedContractionWith_Icc_half.isMultivaluedWeaklyPicard

/-- The multivalued fixed-point set of $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is $[0, 2]$. -/
theorem multivaluedFixedPoints_Icc_half :
    Function.multivaluedFixedPoints (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) = Set.Icc 0 2 := by
  ext x
  rw [Function.mem_multivaluedFixedPoints, mem_Icc, mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The multivalued contraction $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ has no strict fixed
points: $\mathrm{SFix}(T) = \emptyset$. -/
theorem strictMultivaluedFixedPoints_Icc_half :
    Function.strictMultivaluedFixedPoints (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) = ∅ := by
  ext x
  simp only [Function.mem_strictMultivaluedFixedPoints, mem_empty_iff_false, iff_false]
  intro h
  have h1 : x / 2 ∈ ({x} : Set ℝ) := h ▸ left_mem_Icc.mpr (by linarith)
  have h2 : x / 2 + 1 ∈ ({x} : Set ℝ) := h ▸ right_mem_Icc.mpr (by linarith)
  rw [mem_singleton_iff] at h1 h2
  linarith

/-- The multivalued contraction $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is not endpoint well-posed
(separating `IsMultivaluedWeaklyPicard` and `IsMultivaluedContraction` from
`IsMultivaluedWellPosed`). -/
theorem not_isMultivaluedWellPosed_Icc_half :
    ¬ IsMultivaluedWellPosed (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) := by
  intro h
  rcases isMultivaluedWellPosed_iff.mp h with ⟨z, hz, -⟩
  rw [strictMultivaluedFixedPoints_Icc_half] at hz
  exact notMem_empty z (hz.symm ▸ mem_singleton z)

private lemma exists_mem_closedBall_zero_dist_le {a b u : ℝ} (hb : 0 ≤ b)
    (hu : u ∈ Metric.closedBall (0 : ℝ) a) :
    ∃ v ∈ Metric.closedBall (0 : ℝ) b, dist u v ≤ |a - b| := by
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hu
  refine ⟨max (-b) (min b u), ?_, ?_⟩
  · rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [Real.dist_eq, abs_le]
    rcases le_total b u with hbu | hub
    · rw [min_eq_left hbu, max_eq_right (by linarith)]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [min_eq_right hub]
      rcases le_total (-b) u with hnbu | hunb
      · rw [max_eq_right hnbu]
        exact ⟨by linarith [abs_nonneg (a - b)], by linarith [abs_nonneg (a - b)]⟩
      · rw [max_eq_left hunb]
        exact ⟨by linarith [le_abs_self (a - b)], by linarith [abs_nonneg (a - b)]⟩

/-- The multivalued mapping $T(x) = \overline{B}(0, |x|/2)$ on $\mathbb{R}$ is closed-bounded
valued. -/
theorem isClosedBoundedValued_closedBall_abs_half :
    IsClosedBoundedValued (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 2)) :=
  fun _ ↦ isClosedBounded_closedBall (by positivity)

/-- The genuine multivalued mapping $T(x) = \overline{B}(0, |x|/2)$ on $\mathbb{R}$ is a
multivalued contraction with constant $1/2$. -/
theorem isMultivaluedContractionWith_closedBall_abs_half :
    IsMultivaluedContractionWith (1 / 2) (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 2)) := by
  refine ⟨isClosedBoundedValued_closedBall_abs_half, by norm_num, by norm_num, fun x y ↦ ?_⟩
  have hrad : |(|x| / 2 - |y| / 2)| ≤ 1 / 2 * dist x y := by
    rw [Real.dist_eq]
    have hsub : |x| / 2 - |y| / 2 = (|x| - |y|) / 2 := by ring
    rw [hsub, abs_div, abs_two, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) zero_le_two
  refine hausdorffDist_le_of_mem_dist (by positivity) (fun u hu ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨v, hv, huv⟩ := exists_mem_closedBall_zero_dist_le (b := |y| / 2) (by positivity) hu
    exact ⟨v, hv, huv.trans hrad⟩
  · obtain ⟨u, hu, hvu⟩ := exists_mem_closedBall_zero_dist_le (b := |x| / 2) (by positivity) hv
    rw [abs_sub_comm] at hvu
    exact ⟨u, hu, hvu.trans hrad⟩

/-- The multivalued mapping $T(x) = \overline{B}(0, |x|/2)$ on $\mathbb{R}$ is a multivalued
contraction. -/
theorem isMultivaluedContraction_closedBall_abs_half :
    IsMultivaluedContraction (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 2)) :=
  isMultivaluedContractionWith_closedBall_abs_half.isMultivaluedContraction

/-- The multivalued mapping $T(x) = \overline{B}(0, |x|/2)$ on $\mathbb{R}$ is a multivalued weakly
Picard ($\mathcal{MWP}$) operator. -/
theorem isMultivaluedWeaklyPicard_closedBall_abs_half :
    IsMultivaluedWeaklyPicard (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 2)) :=
  isMultivaluedContractionWith_closedBall_abs_half.isMultivaluedWeaklyPicard

/-- At $x = 2$, the value $T(2) = \overline{B}(0, |2|/2) = [-1, 1]$ contains at least two distinct
points (`Set.Nontrivial`), confirming that $T$ is genuinely non-singleton valued. -/
theorem closedBall_abs_half_two_nontrivial :
    (Metric.closedBall (0 : ℝ) (|(2 : ℝ)| / 2)).Nontrivial :=
  ⟨0, by norm_num [Real.dist_eq], 1, by norm_num [Real.dist_eq], zero_ne_one⟩

/-- At $x = 2$, the value $T(2) = \overline{B}(0, |2|/2)$ is not equal to any singleton $\{y\}$. -/
theorem forall_ne_singleton_closedBall_abs_half_two (y : ℝ) :
    Metric.closedBall (0 : ℝ) (|(2 : ℝ)| / 2) ≠ {y} := by
  intro h
  obtain ⟨a, ha, b, hb, hab⟩ := closedBall_abs_half_two_nontrivial
  rw [h, mem_singleton_iff] at ha hb
  exact hab (ha.trans hb.symm)

/-- The origin $0 \in \mathbb{R}$ is a strict fixed point of
$T(x) = \overline{B}(0, |x|/2)$. -/
theorem isStrictMultivaluedFixedPt_closedBall_abs_half_zero :
    Function.IsStrictMultivaluedFixedPt (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 2)) 0 := by
  rw [Function.isStrictMultivaluedFixedPt_iff, abs_zero, zero_div, closedBall_zero]

/-- The multivalued fixed-point set of $T(x) = \overline{B}(0, |x|/2)$ on $\mathbb{R}$ is
$\{0\}$. -/
theorem multivaluedFixedPoints_closedBall_abs_half :
    Function.multivaluedFixedPoints (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 2)) = {0} :=
  isMultivaluedContractionWith_closedBall_abs_half.multivaluedFixedPoints_eq_singleton
    isStrictMultivaluedFixedPt_closedBall_abs_half_zero

/-- The strict fixed-point set of $T(x) = \overline{B}(0, |x|/2)$ on $\mathbb{R}$ is $\{0\}$. -/
theorem strictMultivaluedFixedPoints_closedBall_abs_half :
    Function.strictMultivaluedFixedPoints (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 2)) = {0} :=
  isMultivaluedContractionWith_closedBall_abs_half.strictMultivaluedFixedPoints_eq_singleton
    isStrictMultivaluedFixedPt_closedBall_abs_half_zero

/-- The genuine non-singleton multivalued mapping $T(x) = \overline{B}(0, |x|/2)$ on $\mathbb{R}$
is endpoint well-posed with respect to the Pompeiu–Hausdorff distance. -/
theorem isMultivaluedWellPosed_closedBall_abs_half :
    IsMultivaluedWellPosed (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 2)) :=
  isMultivaluedContractionWith_closedBall_abs_half.isMultivaluedWellPosed
    isStrictMultivaluedFixedPt_closedBall_abs_half_zero

/-- The constant empty-valued correspondence $x \mapsto \emptyset$ on $\mathbb{R}$ is not a
multivalued weakly Picard operator. -/
theorem not_isMultivaluedWeaklyPicard_empty_real :
    ¬ IsMultivaluedWeaklyPicard (fun _ : ℝ ↦ (∅ : Set ℝ)) :=
  fun h ↦ (h.isNonemptyClosedValued.nonempty (0 : ℝ)).ne_empty rfl

/-- The $1$-Lipschitz translation $x \mapsto [x + 1, x + 2]$ on $\mathbb{R}$ is not a multivalued
weakly Picard operator (non-tautology witness for `Metric.IsMultivaluedWeaklyPicard`). -/
theorem not_isMultivaluedWeaklyPicard_Icc_shift_one :
    ¬ IsMultivaluedWeaklyPicard (fun x : ℝ ↦ Set.Icc (x + 1) (x + 2)) := by
  intro h
  have h1 : (1 : ℝ) ∈ Set.Icc ((0 : ℝ) + 1) (0 + 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, -, -, -, z, hz, -⟩ := h.exists_orbit h1
  exact not_exists_isMultivaluedFixedPt_Icc_shift_one
    ⟨z, Function.mem_multivaluedFixedPoints_iff_isMultivaluedFixedPt.mp hz⟩

/-- The constant open-interval correspondence $x \mapsto (0, 1)$ on $\mathbb{R}$ is not closed
valued (non-tautology witness for `Metric.IsClosedValued`). -/
theorem not_isClosedValued_Ioo_real :
    ¬ IsClosedValued (fun _ : ℝ ↦ Set.Ioo (0 : ℝ) 1) := by
  intro h
  exact not_isClosedBounded_Ioo_real
    (isClosedBounded_iff.mpr ⟨⟨1 / 2, by norm_num⟩, h.isClosed 0, Metric.isBounded_Ioo 0 1⟩)

end Witnesses

end Metric
