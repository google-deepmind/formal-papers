/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Boundary Impact Geometry, Real-Analytic Zero Loci, and Periodic Orbit Measure

This module develops the geometric primitives of first boundary impact along oriented rays in a
real normed space, the measure--interior dichotomy for zero sets of one-variable real-analytic maps
on open subsets of $\mathbb{R}$, and countable-period measure-zero criteria for periodic and
minimal-period orbit loci. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.Billiard.rayImpactTimes`,
  `PaperLib.Dynamics.Billiard.firstImpactTime`,
  `PaperLib.Dynamics.Billiard.firstImpactPoint`: positive ray impact times $T^+(S, p, v)$, first
  boundary impact time $t_1(S, p, v) = \inf T^+(S, p, v)$, and first impact point
  $A_1(S, p, v) = p + t_1(S, p, v) v$.
- `PaperLib.Dynamics.Billiard.analyticZeroLocus`: the zero locus $Z(f, U) = \{x \in U \mid
  f(x) = 0\}$ of a function on $U \subseteq \mathbb{R}$.
- `PaperLib.Dynamics.Billiard.periodicOrbitSet`,
  `PaperLib.Dynamics.Billiard.minimalPeriodicOrbitSet`,
  `PaperLib.Dynamics.Billiard.nonFixedPeriodicPts`,
  `PaperLib.Dynamics.Billiard.oddPeriodicOrbitSet`: $k$-periodic point loci, exact
  minimal-period-$k$ fibers, non-fixed periodic points ($\mathrm{minimalPeriod} \ge 2$), and odd
  minimal-period points ($\mathrm{minimalPeriod} \ge 3$ and odd).

## Main results

- `PaperLib.Dynamics.Billiard.firstImpactTime_mem`,
  `PaperLib.Dynamics.Billiard.firstImpactTime_pos`,
  `PaperLib.Dynamics.Billiard.firstImpactPoint_mem`,
  `PaperLib.Dynamics.Billiard.notMem_of_lt_firstImpactTime`,
  `PaperLib.Dynamics.Billiard.firstImpactTime_unique`: existence, positivity, and uniqueness of the
  first boundary impact time and point for closed boundaries $S$ with $p \notin S$.
- `PaperLib.Dynamics.Billiard.isDiscrete_analyticZeroLocus_of_interior_eq_empty`,
  `PaperLib.Dynamics.Billiard.countable_analyticZeroLocus_of_interior_eq_empty`,
  `PaperLib.Dynamics.Billiard.measure_analyticZeroLocus_eq_zero_iff_interior_eq_empty`,
  `PaperLib.Dynamics.Billiard.interior_analyticZeroLocus_eq_empty_of_exists_ne_zero`: discreteness,
  countability, measure--interior dichotomy, and preconnected identity criterion for one-variable
  real-analytic zero loci.
- `PaperLib.Dynamics.Billiard.periodicPts_eq_fixedPoints_union_nonFixedPeriodicPts`,
  `PaperLib.Dynamics.Billiard.measure_periodicPts_eq_zero_iff`,
  `PaperLib.Dynamics.Billiard.measure_nonFixedPeriodicPts_eq_zero_iff`,
  `PaperLib.Dynamics.Billiard.measure_oddPeriodicOrbitSet_eq_zero_iff`,
  `PaperLib.Dynamics.Billiard.measure_periodicPts_eq_zero_iff_interior_eq_empty`,
  `PaperLib.Dynamics.Billiard.measure_periodicPts_eq_zero_of_exists_ne_zero`,
  `PaperLib.Dynamics.Billiard.measure_nonFixedPeriodicPts_eq_zero_of_exists_ne_zero`: disjoint
  fixed/non-fixed periodic decompositions and countable-period measure-zero criteria.

## References

- S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library **30**, American
  Mathematical Society, Providence, RI, 2005, doi:10.1090/stml/030.
- N. Chernov and R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs **127**,
  American Mathematical Society, Providence, RI, 2006, doi:10.1090/surv/127.
* Gil Bor, Mark Spivakovsky, Serge Tabachnikov, *Cusps of caustics by reflection in ellipses*,
  arXiv:2406.11074 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics.Billiard

section FirstBoundaryImpact

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of positive impact times $T^+(S, p, v) = \{t \in \mathbb{R} \mid 0 < t \land
p + t v \in S\}$ at which the oriented ray $t \mapsto p + t v$ ($t > 0$) intersects a boundary set
$S \subseteq E$. -/
@[expose] def rayImpactTimes (S : Set E) (p v : E) : Set ℝ :=
  {t : ℝ | 0 < t ∧ p + t • v ∈ S}

/-- Membership characterization for `PaperLib.Dynamics.Billiard.rayImpactTimes`. -/
@[simp, grind =] lemma mem_rayImpactTimes_iff {S : Set E} {p v : E} {t : ℝ} :
    t ∈ rayImpactTimes S p v ↔ 0 < t ∧ p + t • v ∈ S := Iff.rfl

/-- An empty boundary set has no positive ray impact times. -/
@[simp, grind =] lemma rayImpactTimes_empty (p v : E) :
    rayImpactTimes (∅ : Set E) p v = ∅ := by
  ext; simp

/-- The positive ray impact time set `PaperLib.Dynamics.Billiard.rayImpactTimes` is bounded below
by $0$. -/
lemma bddBelow_rayImpactTimes (S : Set E) (p v : E) : BddBelow (rayImpactTimes S p v) :=
  ⟨0, fun _ ht ↦ le_of_lt ht.1⟩

/-- The first boundary impact time $t_1(S, p, v) = \inf T^+(S, p, v)$ of the oriented ray
$t \mapsto p + t v$ ($t > 0$) with a boundary set $S \subseteq E$ (totalized to $0$ when empty).
-/
@[expose] noncomputable def firstImpactTime (S : Set E) (p v : E) : ℝ :=
  sInf (rayImpactTimes S p v)

/-- Definitional infimum formula for `PaperLib.Dynamics.Billiard.firstImpactTime`. -/
lemma firstImpactTime_def (S : Set E) (p v : E) :
    firstImpactTime S p v = sInf (rayImpactTimes S p v) := rfl

/-- Totalized value of `PaperLib.Dynamics.Billiard.firstImpactTime` for the empty boundary set. -/
@[simp, grind =] lemma firstImpactTime_empty (p v : E) :
    firstImpactTime (∅ : Set E) p v = 0 := by
  simp [firstImpactTime_def]

/-- For zero velocity $v = 0$, `PaperLib.Dynamics.Billiard.firstImpactTime` evaluates to $0$. -/
@[simp, grind =] lemma firstImpactTime_zero_right (S : Set E) (p : E) :
    firstImpactTime S p 0 = 0 := by
  by_cases hp : p ∈ S
  · refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (le_csInf ⟨1, zero_lt_one, by simpa using hp⟩ fun _ ht ↦ ht.1.le)
    have hle : firstImpactTime S p 0 ≤ ε / 2 :=
      csInf_le (bddBelow_rayImpactTimes S p 0) ⟨half_pos hε, by simpa using hp⟩
    linarith
  · have hempty : rayImpactTimes S p 0 = ∅ := by ext; simp [hp]
    simp [firstImpactTime_def, hempty]

/-- `PaperLib.Dynamics.Billiard.firstImpactTime` is always non-negative. -/
lemma firstImpactTime_nonneg (S : Set E) (p v : E) : 0 ≤ firstImpactTime S p v := by
  by_cases hne : (rayImpactTimes S p v).Nonempty
  · exact le_csInf hne fun _ ht ↦ ht.1.le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [firstImpactTime_def, hne]

/-- The first boundary impact point $A_1(S, p, v) = p + t_1(S, p, v) v$ of the oriented ray
$t \mapsto p + t v$ ($t > 0$) with $S \subseteq E$. -/
@[expose] noncomputable def firstImpactPoint (S : Set E) (p v : E) : E :=
  p + firstImpactTime S p v • v

/-- Definitional formula for `PaperLib.Dynamics.Billiard.firstImpactPoint`. -/
lemma firstImpactPoint_def (S : Set E) (p v : E) :
    firstImpactPoint S p v = p + firstImpactTime S p v • v := rfl

/-- For the empty boundary set, `PaperLib.Dynamics.Billiard.firstImpactPoint` returns $p$. -/
@[simp, grind =] lemma firstImpactPoint_empty (p v : E) :
    firstImpactPoint (∅ : Set E) p v = p := by
  simp [firstImpactPoint_def]

/-- For zero velocity $v = 0$, `PaperLib.Dynamics.Billiard.firstImpactPoint` returns $p$. -/
@[simp, grind =] lemma firstImpactPoint_zero_right (S : Set E) (p : E) :
    firstImpactPoint S p 0 = p := by
  simp [firstImpactPoint_def]

/-- Displacement from the ray origin $p$ to `PaperLib.Dynamics.Billiard.firstImpactPoint`. -/
@[simp, grind =] lemma firstImpactPoint_sub_self (S : Set E) (p v : E) :
    firstImpactPoint S p v - p = firstImpactTime S p v • v :=
  add_sub_cancel_left p (firstImpactTime S p v • v)

/-- When $S \subseteq E$ is closed and $p \notin S$, the positive ray impact time set
$T^+(S, p, v)$ is closed in $\mathbb{R}$. -/
lemma isClosed_rayImpactTimes_of_notMem {S : Set E} (hS : IsClosed S) {p : E} (hp : p ∉ S)
    (v : E) : IsClosed (rayImpactTimes S p v) := by
  have hcont : Continuous (fun t : ℝ ↦ p + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have heq : rayImpactTimes S p v = {t : ℝ | 0 ≤ t ∧ p + t • v ∈ S} := by
    ext t
    simp only [mem_rayImpactTimes_iff, mem_ofPred_eq, and_congr_left_iff]
    intro htS
    refine ⟨le_of_lt, fun ht ↦ lt_of_le_of_ne ht ?_⟩
    rintro rfl
    rw [zero_smul, add_zero] at htS
    exact hp htS
  rw [heq]
  exact isClosed_Ici.inter (hS.preimage hcont)

/-- If $S \subseteq E$ is closed, $p \notin S$, and the ray $t \mapsto p + t v$ ($t > 0$) meets
$S$, then `PaperLib.Dynamics.Billiard.firstImpactTime` belongs to
`PaperLib.Dynamics.Billiard.rayImpactTimes`. -/
lemma firstImpactTime_mem {S : Set E} (hS : IsClosed S) {p : E} (hp : p ∉ S) {v : E}
    (hne : (rayImpactTimes S p v).Nonempty) :
    firstImpactTime S p v ∈ rayImpactTimes S p v :=
  (isClosed_rayImpactTimes_of_notMem hS hp v).csInf_mem hne (bddBelow_rayImpactTimes S p v)

/-- If $S \subseteq E$ is closed, $p \notin S$, and `PaperLib.Dynamics.Billiard.rayImpactTimes`
is nonempty, then the first boundary impact time is strictly positive: $0 < t_1(S, p, v)$. -/
lemma firstImpactTime_pos {S : Set E} (hS : IsClosed S) {p : E} (hp : p ∉ S) {v : E}
    (hne : (rayImpactTimes S p v).Nonempty) : 0 < firstImpactTime S p v :=
  (firstImpactTime_mem hS hp hne).1

/-- If $S \subseteq E$ is closed, $p \notin S$, and `PaperLib.Dynamics.Billiard.rayImpactTimes`
is nonempty, then the first boundary impact point $A_1(S, p, v)$ belongs to $S$. -/
lemma firstImpactPoint_mem {S : Set E} (hS : IsClosed S) {p : E} (hp : p ∉ S) {v : E}
    (hne : (rayImpactTimes S p v).Nonempty) : firstImpactPoint S p v ∈ S :=
  (firstImpactTime_mem hS hp hne).2

/-- For every $t \in (0, t_1(S, p, v))$ prior to the first boundary impact time, the ray point
$p + t v$ lies outside $S$. -/
lemma notMem_of_lt_firstImpactTime {S : Set E} {p v : E} {t : ℝ}
    (ht0 : 0 < t) (ht : t < firstImpactTime S p v) : p + t • v ∉ S :=
  fun htS ↦ ht.not_ge (csInf_le (bddBelow_rayImpactTimes S p v) ⟨ht0, htS⟩)

/-- Uniqueness of the first boundary impact time: $t_1(S, p, v)$ is the unique positive time
$t_0 > 0$ such that $p + t_0 v \in S$ and $p + t v \notin S$ for all $t \in (0, t_0)$. -/
lemma firstImpactTime_unique {S : Set E} (hS : IsClosed S) {p : E} (hp : p ∉ S) {v : E}
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hmem : p + t₀ • v ∈ S)
    (hfirst : ∀ t, 0 < t → t < t₀ → p + t • v ∉ S) : t₀ = firstImpactTime S p v := by
  have hne : (rayImpactTimes S p v).Nonempty := ⟨t₀, ht₀, hmem⟩
  have h1 := firstImpactTime_mem hS hp hne
  have hle : firstImpactTime S p v ≤ t₀ := csInf_le (bddBelow_rayImpactTimes S p v) ⟨ht₀, hmem⟩
  refine le_antisymm ?_ hle
  by_contra! hlt
  exact hfirst (firstImpactTime S p v) h1.1 hlt h1.2

end FirstBoundaryImpact

section AnalyticDichotomy

open MeasureTheory Set Topology TopologicalSpace

/-- The zero locus $Z(f, U) = \{x \in \mathbb{R} \mid x \in U \land f(x) = 0\}$ of a function
$f : \mathbb{R} \to F$ inside a subset $U \subseteq \mathbb{R}$. -/
@[expose] def analyticZeroLocus {F : Type*} [Zero F] (U : Set ℝ) (f : ℝ → F) : Set ℝ :=
  {x : ℝ | x ∈ U ∧ f x = 0}

/-- Membership characterization for `PaperLib.Dynamics.Billiard.analyticZeroLocus`. -/
@[simp, grind =] lemma mem_analyticZeroLocus_iff {F : Type*} [Zero F] {U : Set ℝ} {f : ℝ → F}
    {x : ℝ} : x ∈ analyticZeroLocus U f ↔ x ∈ U ∧ f x = 0 := Iff.rfl

/-- The zero locus of any function over the empty domain is empty. -/
@[simp, grind =] lemma analyticZeroLocus_empty {F : Type*} [Zero F] (f : ℝ → F) :
    analyticZeroLocus (∅ : Set ℝ) f = ∅ := by
  ext; simp

section NormedTarget

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If $U \subseteq \mathbb{R}$ is open, $f : \mathbb{R} \to F$ is real-analytic on $U$, and the
zero locus $Z(f, U)$ has empty interior, then $Z(f, U)$ is a discrete subset of $\mathbb{R}$. -/
lemma isDiscrete_analyticZeroLocus_of_interior_eq_empty {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → F} (hf : AnalyticOnNhd ℝ f U) (hint : interior (analyticZeroLocus U f) = ∅) :
    IsDiscrete (analyticZeroLocus U f) := by
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  rcases (hf x hx.1).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have hmem : x ∈ interior (analyticZeroLocus U f) := by
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hU.mem_nhds hx.1, hzero] with y hyU hy0
      exact ⟨hyU, hy0⟩
    rw [hint] at hmem
    exact hmem
  · rw [Filter.inf_principal_eq_bot]
    filter_upwards [hne] with y hy hyZ
    exact hy hyZ.2

/-- If $U \subseteq \mathbb{R}$ is open, $f : \mathbb{R} \to F$ is real-analytic on $U$, and the
zero locus $Z(f, U)$ has empty interior, then $Z(f, U)$ is countable. -/
lemma countable_analyticZeroLocus_of_interior_eq_empty {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → F} (hf : AnalyticOnNhd ℝ f U) (hint : interior (analyticZeroLocus U f) = ∅) :
    (analyticZeroLocus U f).Countable := by
  have hdisc : IsDiscrete (analyticZeroLocus U f) :=
    isDiscrete_analyticZeroLocus_of_interior_eq_empty hU hf hint
  have : DiscreteTopology (analyticZeroLocus U f) := hdisc.to_subtype
  have hsep : SeparableSpace (analyticZeroLocus U f) := inferInstance
  rw [separableSpace_iff_countable] at hsep
  exact countable_coe_iff.mp hsep

/-- Real-analytic zero-set dichotomy: for any open set $U \subseteq \mathbb{R}$, any real-analytic
map $f : \mathbb{R} \to F$ on $U$, and any measure $\mu$ on $\mathbb{R}$ assigning measure zero to
singletons and positive measure to nonempty open sets, the zero locus $Z(f, U)$ has $\mu$-measure
zero if and only if its interior is empty. -/
theorem measure_analyticZeroLocus_eq_zero_iff_interior_eq_empty {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → F} (hf : AnalyticOnNhd ℝ f U) (μ : Measure ℝ) [NullSingletonClass μ]
    [Measure.IsOpenPosMeasure μ] :
    μ (analyticZeroLocus U f) = 0 ↔ interior (analyticZeroLocus U f) = ∅ := by
  refine ⟨fun hnull ↦ μ.interior_eq_empty_of_null hnull, fun hint ↦ ?_⟩
  exact (countable_analyticZeroLocus_of_interior_eq_empty hU hf hint).measure_zero μ

/-- By the identity principle for real-analytic functions, if $U \subseteq \mathbb{R}$ is
preconnected, $f : \mathbb{R} \to F$ is real-analytic on $U$, and $f(x) \ne 0$ for some $x \in U$,
then the zero locus $Z(f, U)$ has empty interior. -/
lemma interior_analyticZeroLocus_eq_empty_of_exists_ne_zero {U : Set ℝ}
    (hU_conn : IsPreconnected U) {f : ℝ → F} (hf : AnalyticOnNhd ℝ f U)
    (hne : ∃ x ∈ U, f x ≠ 0) : interior (analyticZeroLocus U f) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  rcases hne with ⟨x, hxU, hfx⟩
  have hzU : z ∈ U := (interior_subset hz).1
  have hev : f =ᶠ[𝓝 z] 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with y hy
    exact hy.2
  exact hfx (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hzU hev hxU)

end NormedTarget

end AnalyticDichotomy

section PeriodicOrbitMeasure

open MeasureTheory Set

section SetPeriodicLoci

variable {Ω : Type*}

/-- For each $k \in \mathbb{N}$, the $k$-periodic point locus $\mathcal{P}_k(T) =
\{x \in \Omega \mid T^{[k]}(x) = x\}$ of a self-map $T : \Omega \to \Omega$, defined via
`Function.IsPeriodicPt`. -/
@[expose] def periodicOrbitSet (T : Ω → Ω) (k : ℕ) : Set Ω :=
  {x : Ω | Function.IsPeriodicPt T k x}

/-- Membership characterization for `PaperLib.Dynamics.Billiard.periodicOrbitSet`. -/
@[simp, grind =] lemma mem_periodicOrbitSet_iff {T : Ω → Ω} {k : ℕ} {x : Ω} :
    x ∈ periodicOrbitSet T k ↔ Function.IsPeriodicPt T k x := Iff.rfl

/-- Every point is $0$-periodic under any map $T$. -/
@[simp, grind =] lemma periodicOrbitSet_zero (T : Ω → Ω) :
    periodicOrbitSet T 0 = univ := by
  ext x; simp [Function.IsPeriodicPt, Function.IsFixedPt]

/-- The $1$-periodic point locus coincides with `Function.fixedPoints`. -/
@[simp] lemma periodicOrbitSet_one (T : Ω → Ω) :
    periodicOrbitSet T 1 = Function.fixedPoints T := by
  ext x; simp [Function.IsPeriodicPt, Function.mem_fixedPoints]

/-- Bridge expressing `Function.periodicPts` as the countable union of
`PaperLib.Dynamics.Billiard.periodicOrbitSet` over all positive periods $k \ge 1$. -/
lemma periodicPts_eq_iUnion_periodicOrbitSet (T : Ω → Ω) :
    Function.periodicPts T = ⋃ k ≥ 1, periodicOrbitSet T k := by
  ext x; simp [Function.mem_periodicPts, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- Since every fixed point is also $2$-periodic, `Function.periodicPts` equals the countable union
of `PaperLib.Dynamics.Billiard.periodicOrbitSet` over all periods $k \ge 2$. -/
lemma periodicPts_eq_iUnion_periodicOrbitSet_two_le (T : Ω → Ω) :
    Function.periodicPts T = ⋃ k ≥ 2, periodicOrbitSet T k := by
  ext x
  simp only [Function.mem_periodicPts, mem_iUnion, mem_periodicOrbitSet_iff, exists_prop]
  refine ⟨?_, fun ⟨k, hk, hkx⟩ ↦ ⟨k, by omega, hkx⟩⟩
  rintro ⟨k, hk, hkx⟩
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨2, le_rfl, hkx.mul_const 2⟩
  · exact ⟨k, by omega, hkx⟩

/-- For each $k \in \mathbb{N}$, the exact minimal-period-$k$ locus $\mathcal{M}_k(T) =
\{x \in \Omega \mid \mathrm{minimalPeriod}(T, x) = k\}$ of a self-map $T : \Omega \to \Omega$. -/
@[expose] def minimalPeriodicOrbitSet (T : Ω → Ω) (k : ℕ) : Set Ω :=
  {x : Ω | Function.minimalPeriod T x = k}

/-- Membership characterization for `PaperLib.Dynamics.Billiard.minimalPeriodicOrbitSet`. -/
@[simp, grind =] lemma mem_minimalPeriodicOrbitSet_iff {T : Ω → Ω} {k : ℕ} {x : Ω} :
    x ∈ minimalPeriodicOrbitSet T k ↔ Function.minimalPeriod T x = k := Iff.rfl

/-- Points of minimal period $0$ are precisely the non-periodic points. -/
lemma minimalPeriodicOrbitSet_zero (T : Ω → Ω) :
    minimalPeriodicOrbitSet T 0 = (Function.periodicPts T)ᶜ := by
  ext x
  simp only [mem_minimalPeriodicOrbitSet_iff, mem_compl_iff,
    ← Function.minimalPeriod_pos_iff_mem_periodicPts]
  omega

/-- Points of minimal period $1$ are precisely the fixed points `Function.fixedPoints`. -/
@[simp] lemma minimalPeriodicOrbitSet_one (T : Ω → Ω) :
    minimalPeriodicOrbitSet T 1 = Function.fixedPoints T := by
  ext x
  simp [Function.minimalPeriod_eq_one_iff_isFixedPt, Function.mem_fixedPoints]

/-- Every point of minimal period $k$ is $k$-periodic. -/
lemma minimalPeriodicOrbitSet_subset_periodicOrbitSet (T : Ω → Ω) (k : ℕ) :
    minimalPeriodicOrbitSet T k ⊆ periodicOrbitSet T k := by
  intro x hx
  rw [mem_minimalPeriodicOrbitSet_iff] at hx
  rw [mem_periodicOrbitSet_iff, Function.isPeriodicPt_iff_minimalPeriod_dvd, hx]

/-- Distinct minimal periods give pairwise disjoint fibers. -/
lemma pairwiseDisjoint_minimalPeriodicOrbitSet (T : Ω → Ω) :
    Pairwise (fun j k ↦ Disjoint (minimalPeriodicOrbitSet T j) (minimalPeriodicOrbitSet T k)) := by
  intro j k hjk
  rw [disjoint_left]
  intro x hj hk
  exact hjk (hj.symm.trans hk)

/-- The non-fixed periodic point locus $\mathcal{P}_{\ge 2}(T) =
\{x \in \Omega \mid 2 \le \mathrm{minimalPeriod}(T, x)\}$ of periodic points of minimal period at
least $2$ under $T : \Omega \to \Omega$. -/
@[expose] def nonFixedPeriodicPts (T : Ω → Ω) : Set Ω :=
  {x : Ω | 2 ≤ Function.minimalPeriod T x}

/-- Membership characterization for `PaperLib.Dynamics.Billiard.nonFixedPeriodicPts`. -/
@[simp, grind =] lemma mem_nonFixedPeriodicPts_iff {T : Ω → Ω} {x : Ω} :
    x ∈ nonFixedPeriodicPts T ↔ 2 ≤ Function.minimalPeriod T x := Iff.rfl

/-- `PaperLib.Dynamics.Billiard.nonFixedPeriodicPts` equals `Function.periodicPts T \
Function.fixedPoints T`. -/
lemma nonFixedPeriodicPts_eq_sdiff (T : Ω → Ω) :
    nonFixedPeriodicPts T = Function.periodicPts T \ Function.fixedPoints T := by
  ext x
  simp only [mem_nonFixedPeriodicPts_iff, mem_sdiff,
    ← Function.minimalPeriod_pos_iff_mem_periodicPts, Function.mem_fixedPoints,
    ← Function.minimalPeriod_eq_one_iff_isFixedPt]
  omega

/-- Countable-union representation $\mathcal{P}_{\ge 2}(T) = \bigcup_{k \ge 2} \mathcal{M}_k(T)$
over minimal periods $k \ge 2$. -/
lemma nonFixedPeriodicPts_eq_iUnion (T : Ω → Ω) :
    nonFixedPeriodicPts T = ⋃ k ≥ 2, minimalPeriodicOrbitSet T k := by
  ext x
  simp only [mem_nonFixedPeriodicPts_iff, mem_iUnion, mem_minimalPeriodicOrbitSet_iff,
    exists_prop]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩

/-- Fixed points and non-fixed periodic points are disjoint. -/
lemma disjoint_fixedPoints_nonFixedPeriodicPts (T : Ω → Ω) :
    Disjoint (Function.fixedPoints T) (nonFixedPeriodicPts T) := by
  rw [nonFixedPeriodicPts_eq_sdiff]
  exact disjoint_sdiff_self_right

/-- Exact disjoint decomposition of `Function.periodicPts` into fixed points
(`Function.fixedPoints`) and non-fixed periodic points of minimal period $k \ge 2$
(`PaperLib.Dynamics.Billiard.nonFixedPeriodicPts`). -/
lemma periodicPts_eq_fixedPoints_union_nonFixedPeriodicPts (T : Ω → Ω) :
    Function.periodicPts T = Function.fixedPoints T ∪ nonFixedPeriodicPts T := by
  rw [nonFixedPeriodicPts_eq_sdiff, union_sdiff_cancel]
  exact fun _ hx ↦ ⟨1, zero_lt_one, by simpa [Function.IsPeriodicPt] using hx⟩

/-- The odd minimal-period orbit locus $\mathcal{P}_{\mathrm{odd}}(T) =
\{x \in \Omega \mid 3 \le \mathrm{minimalPeriod}(T, x) \land \mathrm{Odd}(\mathrm{minimalPeriod}(T,
x))\}$ of points whose minimal period is an odd integer $k \ge 3$. -/
@[expose] def oddPeriodicOrbitSet (T : Ω → Ω) : Set Ω :=
  {x : Ω | 3 ≤ Function.minimalPeriod T x ∧ Odd (Function.minimalPeriod T x)}

/-- Membership characterization for `PaperLib.Dynamics.Billiard.oddPeriodicOrbitSet`. -/
lemma mem_oddPeriodicOrbitSet_iff {T : Ω → Ω} {x : Ω} :
    x ∈ oddPeriodicOrbitSet T ↔
      3 ≤ Function.minimalPeriod T x ∧ Odd (Function.minimalPeriod T x) := Iff.rfl

/-- Countable-union representation of `PaperLib.Dynamics.Billiard.oddPeriodicOrbitSet` over odd
minimal periods $k \ge 3$. -/
lemma oddPeriodicOrbitSet_eq_iUnion (T : Ω → Ω) :
    oddPeriodicOrbitSet T =
      ⋃ k : ℕ, ⋃ (_ : 3 ≤ k ∧ Odd k), minimalPeriodicOrbitSet T k := by
  ext x
  simp only [mem_oddPeriodicOrbitSet_iff, mem_iUnion, mem_minimalPeriodicOrbitSet_iff,
    exists_prop]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩

/-- Inclusion of `PaperLib.Dynamics.Billiard.oddPeriodicOrbitSet` inside
`PaperLib.Dynamics.Billiard.nonFixedPeriodicPts`. -/
lemma oddPeriodicOrbitSet_subset_nonFixedPeriodicPts (T : Ω → Ω) :
    oddPeriodicOrbitSet T ⊆ nonFixedPeriodicPts T := by
  intro x hx
  rcases mem_oddPeriodicOrbitSet_iff.mp hx with ⟨hk, _⟩
  exact le_trans (by omega) hk

end SetPeriodicLoci

section MeasurablePeriodicLoci

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Countable period decomposition: `Function.periodicPts` has $\mu$-measure zero if and only if
for every $k \ge 1$, the $k$-periodic locus $\mathcal{P}_k(T)$ has $\mu$-measure zero. -/
theorem measure_periodicPts_eq_zero_iff (T : Ω → Ω) (μ : Measure Ω) :
    μ (Function.periodicPts T) = 0 ↔ ∀ k ≥ 1, μ (periodicOrbitSet T k) = 0 := by
  rw [periodicPts_eq_iUnion_periodicOrbitSet]; simp

/-- Countable period decomposition for $k \ge 2$: `Function.periodicPts` has $\mu$-measure zero if
and only if for every $k \ge 2$, $\mathcal{P}_k(T)$ has $\mu$-measure zero. -/
theorem measure_periodicPts_eq_zero_iff_two_le (T : Ω → Ω) (μ : Measure Ω) :
    μ (Function.periodicPts T) = 0 ↔ ∀ k ≥ 2, μ (periodicOrbitSet T k) = 0 := by
  rw [periodicPts_eq_iUnion_periodicOrbitSet_two_le]; simp

/-- Countable minimal-period decomposition: `PaperLib.Dynamics.Billiard.nonFixedPeriodicPts` has
$\mu$-measure zero if and only if for every $k \ge 2$, the minimal-period-$k$ fiber
$\mathcal{M}_k(T)$ has $\mu$-measure zero. -/
theorem measure_nonFixedPeriodicPts_eq_zero_iff (T : Ω → Ω) (μ : Measure Ω) :
    μ (nonFixedPeriodicPts T) = 0 ↔ ∀ k ≥ 2, μ (minimalPeriodicOrbitSet T k) = 0 := by
  rw [nonFixedPeriodicPts_eq_iUnion]; simp

/-- Countable odd-minimal-period decomposition: `PaperLib.Dynamics.Billiard.oddPeriodicOrbitSet`
has $\mu$-measure zero if and only if for every odd $k \ge 3$, $\mathcal{M}_k(T)$ has $\mu$-measure
zero. -/
theorem measure_oddPeriodicOrbitSet_eq_zero_iff (T : Ω → Ω) (μ : Measure Ω) :
    μ (oddPeriodicOrbitSet T) = 0 ↔ ∀ k ≥ 3, Odd k → μ (minimalPeriodicOrbitSet T k) = 0 := by
  rw [oddPeriodicOrbitSet_eq_iUnion]; simp

end MeasurablePeriodicLoci

section RealAnalyticPeriodicLoci

open MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If every $k$-periodic locus ($k \ge 2$) of $T : \mathbb{R} \to \mathbb{R}$ equals the zero
locus $Z(f_k, U_k)$ of a real-analytic map $f_k : \mathbb{R} \to F$ on an open set
$U_k \subseteq \mathbb{R}$, then `Function.periodicPts T` has $\mu$-measure zero if and only if
every $\mathcal{P}_k(T)$ ($k \ge 2$) has empty interior, for any non-atomic open-positive measure
$\mu$ on $\mathbb{R}$. -/
theorem measure_periodicPts_eq_zero_iff_interior_eq_empty
    (T : ℝ → ℝ) (μ : Measure ℝ) [NullSingletonClass μ] [Measure.IsOpenPosMeasure μ]
    (U : ℕ → Set ℝ) (f : ℕ → ℝ → F) (hU : ∀ k ≥ 2, IsOpen (U k))
    (hf : ∀ k ≥ 2, AnalyticOnNhd ℝ (f k) (U k))
    (hP : ∀ k ≥ 2, periodicOrbitSet T k = analyticZeroLocus (U k) (f k)) :
    μ (Function.periodicPts T) = 0 ↔ ∀ k ≥ 2, interior (periodicOrbitSet T k) = ∅ := by
  rw [measure_periodicPts_eq_zero_iff_two_le]
  refine forall₂_congr fun k hk ↦ ?_
  rw [hP k hk]
  exact measure_analyticZeroLocus_eq_zero_iff_interior_eq_empty (hU k hk) (hf k hk) μ

/-- If every $k$-periodic locus ($k \ge 2$) of $T : \mathbb{R} \to \mathbb{R}$ is cut out by a
real-analytic map $f_k : \mathbb{R} \to F$ on a preconnected open set $U_k \subseteq \mathbb{R}$
that does not vanish identically on $U_k$, then `Function.periodicPts T` has $\mu$-measure zero for
every non-atomic open-positive measure $\mu$ on $\mathbb{R}$. -/
theorem measure_periodicPts_eq_zero_of_exists_ne_zero
    (T : ℝ → ℝ) (μ : Measure ℝ) [NullSingletonClass μ] [Measure.IsOpenPosMeasure μ]
    (U : ℕ → Set ℝ) (f : ℕ → ℝ → F) (hU : ∀ k ≥ 2, IsOpen (U k))
    (hU_conn : ∀ k ≥ 2, IsPreconnected (U k)) (hf : ∀ k ≥ 2, AnalyticOnNhd ℝ (f k) (U k))
    (hne : ∀ k ≥ 2, ∃ x ∈ U k, f k x ≠ 0)
    (hP : ∀ k ≥ 2, periodicOrbitSet T k = analyticZeroLocus (U k) (f k)) :
    μ (Function.periodicPts T) = 0 := by
  refine (measure_periodicPts_eq_zero_iff_interior_eq_empty
    T μ U f hU hf hP).mpr fun k hk ↦ ?_
  rw [hP k hk]
  exact interior_analyticZeroLocus_eq_empty_of_exists_ne_zero (hU_conn k hk) (hf k hk) (hne k hk)

/-- If every minimal-period-$k$ fiber ($k \ge 2$) of $T : \mathbb{R} \to \mathbb{R}$ is contained in
the zero locus $Z(f_k, U_k)$ of a real-analytic map $f_k : \mathbb{R} \to F$ on a preconnected open
set $U_k \subseteq \mathbb{R}$ that does not vanish identically on $U_k$, then
`PaperLib.Dynamics.Billiard.nonFixedPeriodicPts T` has $\mu$-measure zero for every non-atomic
open-positive measure $\mu$ on $\mathbb{R}$. -/
theorem measure_nonFixedPeriodicPts_eq_zero_of_exists_ne_zero
    (T : ℝ → ℝ) (μ : Measure ℝ) [NullSingletonClass μ] [Measure.IsOpenPosMeasure μ]
    (U : ℕ → Set ℝ) (f : ℕ → ℝ → F) (hU : ∀ k ≥ 2, IsOpen (U k))
    (hU_conn : ∀ k ≥ 2, IsPreconnected (U k)) (hf : ∀ k ≥ 2, AnalyticOnNhd ℝ (f k) (U k))
    (hne : ∀ k ≥ 2, ∃ x ∈ U k, f k x ≠ 0)
    (hM : ∀ k ≥ 2, minimalPeriodicOrbitSet T k ⊆ analyticZeroLocus (U k) (f k)) :
    μ (nonFixedPeriodicPts T) = 0 := by
  refine (measure_nonFixedPeriodicPts_eq_zero_iff T μ).mpr fun k hk ↦ ?_
  have hint :=
    interior_analyticZeroLocus_eq_empty_of_exists_ne_zero (hU_conn k hk) (hf k hk) (hne k hk)
  have hnull :=
    (measure_analyticZeroLocus_eq_zero_iff_interior_eq_empty (hU k hk) (hf k hk) μ).mpr hint
  exact measure_mono_null (hM k hk) hnull

end RealAnalyticPeriodicLoci

end PeriodicOrbitMeasure

section SanityChecks

open MeasureTheory Set

example : firstImpactTime (Icc (1 : ℝ) 2) 0 1 = 1 ∧
    firstImpactPoint (Icc (1 : ℝ) 2) 0 1 = 1 := by
  have h1 : (1 : ℝ) = firstImpactTime (Icc (1 : ℝ) 2) 0 1 := by
    refine firstImpactTime_unique isClosed_Icc (by norm_num) zero_lt_one (by norm_num) ?_
    intro t ht0 ht1 hmem
    simp only [smul_eq_mul, mul_one, zero_add, mem_Icc] at hmem
    linarith
  refine ⟨h1.symm, ?_⟩
  rw [firstImpactPoint_def, ← h1]
  norm_num

example : (volume : Measure ℝ) (analyticZeroLocus (Ioo (0 : ℝ) 2) (fun x ↦ x - 1)) = 0 := by
  refine (measure_analyticZeroLocus_eq_zero_iff_interior_eq_empty isOpen_Ioo
    (analyticOnNhd_id.sub analyticOnNhd_const) volume).mpr ?_
  exact interior_analyticZeroLocus_eq_empty_of_exists_ne_zero isPreconnected_Ioo
    (analyticOnNhd_id.sub analyticOnNhd_const) ⟨1 / 2, by norm_num, by norm_num⟩

example : (0 : ℝ) ∈ Function.fixedPoints (fun x : ℝ ↦ -x) ∧
    (1 : ℝ) ∈ nonFixedPeriodicPts (fun x : ℝ ↦ -x) := by
  refine ⟨by simp [Function.IsFixedPt], ?_⟩
  rw [mem_nonFixedPeriodicPts_iff]
  have hper : Function.IsPeriodicPt (fun x : ℝ ↦ -x) 2 (1 : ℝ) := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt]
  have hpos : 0 < Function.minimalPeriod (fun x : ℝ ↦ -x) 1 :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨2, by omega, hper⟩
  have hne1 : Function.minimalPeriod (fun x : ℝ ↦ -x) 1 ≠ 1 := by
    intro h1
    have hfix := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
    norm_num [Function.IsFixedPt] at hfix
  omega

end SanityChecks

end PaperLib.Dynamics.Billiard
