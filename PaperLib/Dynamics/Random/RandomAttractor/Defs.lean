module

public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Dynamics.Semigroup.Defs
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Metric Dynamical Systems, Continuous RDS, and Strong Random Attractors

This module develops the foundational definitions, measurability and cocycle properties, and
attraction predicates for continuous random dynamical systems (RDS) and strong random attractors
under standard Lean axioms:

1. **Metric dynamical systems (`PaperLib.Dynamics.IsRealMetricDynamicalSystem`)**:
   probability-preserving measurable real-time flows $\vartheta : \mathbb{R} \to \Omega \to
   \Omega$, together with time-reversal identities
   (`PaperLib.Dynamics.IsRealMetricDynamicalSystem.map_neg_add`,
   `PaperLib.Dynamics.IsRealMetricDynamicalSystem.neg_apply_self`,
   `PaperLib.Dynamics.IsRealMetricDynamicalSystem.apply_neg_self`), measurability and
   measure-preservation projections, the trivial one-point system
   `PaperLib.Dynamics.IsRealMetricDynamicalSystem.trivial_unit`, and non-MDS witnesses.
2. **Continuous random dynamical systems (`PaperLib.Dynamics.IsContinuousRDS`)**:
   continuous-in-time-and-space, jointly measurable cocycles
   $\varphi : \mathbb{R} \to \Omega \to E \to E$ over $\vartheta$, with slice continuity, cocycle
   image identities (`PaperLib.Dynamics.IsContinuousRDS.image_add`,
   `PaperLib.Dynamics.IsContinuousRDS.image_pullback_add`), joint pullback measurability
   (`PaperLib.Dynamics.IsContinuousRDS.measurable_pullback_joint`,
   `PaperLib.Dynamics.IsContinuousRDS.measurable_eval_pullback`), autonomous semigroup bridges
   (`PaperLib.Dynamics.IsContinuousRDS.const_semigroup`), and positive/negative witnesses.
3. **Strong pullback attraction and strong random attractors**:
   - Extended Hausdorff semidistance pullback attraction (`PaperLib.Dynamics.StronglyAttracts`,
     `PaperLib.Dynamics.StronglyAttractsBounded`, `PaperLib.Dynamics.StronglyAttractsCompact`),
     ensuring empty target fibers yield $\top$ on nonempty sets.
   - Almost-sure strict invariance (`PaperLib.Dynamics.IsRandomInvariant`).
   - Strong $B$-attractors and $C$-attractors (`PaperLib.Dynamics.IsStrongBAttractor`,
     `PaperLib.Dynamics.IsStrongCAttractor`) and their $P$-completion Effros-measurable
     counterparts (`PaperLib.Dynamics.IsStrongBAttractorOnNull`,
     `PaperLib.Dynamics.IsStrongCAttractorOnNull`), together with monotonicity hierarchies and
     domain-authentic positive and negative examples.

## Main declarations

- `PaperLib.Dynamics.IsRealMetricDynamicalSystem`,
  `PaperLib.Dynamics.isRealMetricDynamicalSystem_def`,
  `PaperLib.Dynamics.isRealMetricDynamicalSystem_iff`,
  `PaperLib.Dynamics.IsRealMetricDynamicalSystem.map_neg_add`,
  `PaperLib.Dynamics.IsRealMetricDynamicalSystem.neg_apply_self`,
  `PaperLib.Dynamics.IsRealMetricDynamicalSystem.apply_neg_self`,
  `PaperLib.Dynamics.IsRealMetricDynamicalSystem.measurable_apply`,
  `PaperLib.Dynamics.IsRealMetricDynamicalSystem.measurable_neg`,
  `PaperLib.Dynamics.IsRealMetricDynamicalSystem.measurePreserving_neg`,
  `PaperLib.Dynamics.IsRealMetricDynamicalSystem.trivial_unit`.
- `PaperLib.Dynamics.IsContinuousRDS`, `PaperLib.Dynamics.isContinuousRDS_def`,
  `PaperLib.Dynamics.isContinuousRDS_iff`,
  `PaperLib.Dynamics.IsContinuousRDS.continuous_space`,
  `PaperLib.Dynamics.IsContinuousRDS.continuousOn_time`,
  `PaperLib.Dynamics.IsContinuousRDS.image_add`,
  `PaperLib.Dynamics.IsContinuousRDS.image_pullback_add`,
  `PaperLib.Dynamics.IsContinuousRDS.measurable_pullback_joint`,
  `PaperLib.Dynamics.IsContinuousRDS.measurable_eval_pullback`,
  `PaperLib.Dynamics.IsContinuousRDS.const_semigroup`.
- `PaperLib.Dynamics.StronglyAttracts`, `PaperLib.Dynamics.StronglyAttractsBounded`,
  `PaperLib.Dynamics.StronglyAttractsCompact`, `PaperLib.Dynamics.IsRandomInvariant`,
  `PaperLib.Dynamics.IsStrongBAttractor`, `PaperLib.Dynamics.IsStrongCAttractor`,
  `PaperLib.Dynamics.IsStrongBAttractorOnNull`, `PaperLib.Dynamics.IsStrongCAttractorOnNull`,
  `PaperLib.Dynamics.isStrongBAttractor_expContraction`,
  `PaperLib.Dynamics.isStrongCAttractor_expContraction`,
  `PaperLib.Dynamics.not_stronglyAttracts_singleton_zero_add_right`,
  `PaperLib.Dynamics.not_isStrongCAttractor_add_right_unit`,
  `PaperLib.Dynamics.not_isStrongBAttractor_add_right_unit`.

## References

* Hans Crauel, Sarah Geiss, Michael Scheutzow, *Correction to: Criteria for Strong and Weak
  Random Attractors*, arXiv:2309.00571 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Metric dynamical systems -/

section MetricDynamicalSystem

/-- A metric dynamical system over a probability space $(\Omega, \mathcal{F}, P)$ consists of a
measurable flow $\vartheta : \mathbb{R} \to \Omega \to \Omega$ satisfying $\vartheta_0 =
\mathrm{id}_\Omega$, the group law $\vartheta_{t + s} = \vartheta_t \circ \vartheta_s$, joint
measurability of $(t, \omega) \mapsto \vartheta_t(\omega)$, and $P$-preservation of each
$\vartheta_t$. -/
@[expose] def IsRealMetricDynamicalSystem {Ω : Type*} [MeasurableSpace Ω]
    (ϑ : ℝ → Ω → Ω) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ω : Ω, ϑ 0 ω = ω) ∧
    (∀ t s : ℝ, ∀ ω : Ω, ϑ (t + s) ω = ϑ t (ϑ s ω)) ∧
    Measurable (Function.uncurry ϑ) ∧
    ∀ t : ℝ, MeasurePreserving (ϑ t) P P

/-- Definitional unfolding of `PaperLib.Dynamics.IsRealMetricDynamicalSystem`. -/
lemma isRealMetricDynamicalSystem_def {Ω : Type*} [MeasurableSpace Ω]
    (ϑ : ℝ → Ω → Ω) (P : Measure Ω) :
    IsRealMetricDynamicalSystem ϑ P =
      (IsProbabilityMeasure P ∧
        (∀ ω : Ω, ϑ 0 ω = ω) ∧
        (∀ t s : ℝ, ∀ ω : Ω, ϑ (t + s) ω = ϑ t (ϑ s ω)) ∧
        Measurable (Function.uncurry ϑ) ∧
        ∀ t : ℝ, MeasurePreserving (ϑ t) P P) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsRealMetricDynamicalSystem`. -/
lemma isRealMetricDynamicalSystem_iff {Ω : Type*} [MeasurableSpace Ω]
    {ϑ : ℝ → Ω → Ω} {P : Measure Ω} :
    IsRealMetricDynamicalSystem ϑ P ↔
      IsProbabilityMeasure P ∧
      (∀ ω : Ω, ϑ 0 ω = ω) ∧
      (∀ t s : ℝ, ∀ ω : Ω, ϑ (t + s) ω = ϑ t (ϑ s ω)) ∧
      Measurable (Function.uncurry ϑ) ∧
      ∀ t : ℝ, MeasurePreserving (ϑ t) P P :=
  Iff.rfl

namespace IsRealMetricDynamicalSystem

section Props

variable {Ω : Type*} [MeasurableSpace Ω] {ϑ : ℝ → Ω → Ω} {P : Measure Ω}

/-- The underlying measure $P$ of a metric dynamical system is a probability measure. -/
lemma isProbabilityMeasure (hϑ : IsRealMetricDynamicalSystem ϑ P) : IsProbabilityMeasure P :=
  hϑ.1

/-- At time $0$, $\vartheta_0$ acts as the identity on $\Omega$. -/
lemma map_zero (hϑ : IsRealMetricDynamicalSystem ϑ P) (ω : Ω) : ϑ 0 ω = ω :=
  hϑ.2.1 ω

/-- Group flow identity $\vartheta_{t + s}(\omega) = \vartheta_t(\vartheta_s(\omega))$. -/
lemma map_add (hϑ : IsRealMetricDynamicalSystem ϑ P) (t s : ℝ) (ω : Ω) :
    ϑ (t + s) ω = ϑ t (ϑ s ω) :=
  hϑ.2.2.1 t s ω

/-- Joint measurability of $(t, \omega) \mapsto \vartheta_t(\omega)$. -/
lemma measurable_uncurry (hϑ : IsRealMetricDynamicalSystem ϑ P) :
    Measurable (Function.uncurry ϑ) :=
  hϑ.2.2.2.1

/-- Each time-$t$ transformation $\vartheta_t$ preserves the probability measure $P$. -/
lemma measurePreserving (hϑ : IsRealMetricDynamicalSystem ϑ P) (t : ℝ) :
    MeasurePreserving (ϑ t) P P :=
  hϑ.2.2.2.2 t

/-- Time-reversal additivity identity
$\vartheta_{-(t + s)}(\omega) = \vartheta_{-s}(\vartheta_{-t}(\omega))$ for a metric dynamical
system. -/
lemma map_neg_add (hϑ : IsRealMetricDynamicalSystem ϑ P) (t s : ℝ) (ω : Ω) :
    ϑ (-(t + s)) ω = ϑ (-s) (ϑ (-t) ω) := by
  have h : -(t + s) = -s + -t := by ring
  rw [h, hϑ.map_add]

/-- Left-inverse time-reversal identity $\vartheta_{-t}(\vartheta_t(\omega)) = \omega$ for a
metric dynamical system. -/
lemma neg_apply_self (hϑ : IsRealMetricDynamicalSystem ϑ P) (t : ℝ) (ω : Ω) :
    ϑ (-t) (ϑ t ω) = ω := by
  rw [← hϑ.map_add, neg_add_cancel, hϑ.map_zero]

/-- Right-inverse time-reversal identity $\vartheta_t(\vartheta_{-t}(\omega)) = \omega$ for a
metric dynamical system. -/
lemma apply_neg_self (hϑ : IsRealMetricDynamicalSystem ϑ P) (t : ℝ) (ω : Ω) :
    ϑ t (ϑ (-t) ω) = ω := by
  rw [← hϑ.map_add, add_neg_cancel, hϑ.map_zero]

/-- For every $t \in \mathbb{R}$, the time-$t$ shift $\vartheta_t : \Omega \to \Omega$ of a
metric dynamical system is measurable. -/
lemma measurable_apply (hϑ : IsRealMetricDynamicalSystem ϑ P) (t : ℝ) :
    Measurable (ϑ t) :=
  hϑ.measurable_uncurry.comp measurable_prodMk_left

/-- For every $t \in \mathbb{R}$, the time-reversed shift $\vartheta_{-t} : \Omega \to \Omega$ of
a metric dynamical system is measurable. -/
lemma measurable_neg (hϑ : IsRealMetricDynamicalSystem ϑ P) (t : ℝ) :
    Measurable (ϑ (-t)) :=
  hϑ.measurable_apply (-t)

/-- Joint measurability of the time-reversed flow $(t, \omega) \mapsto \vartheta_{-t}(\omega)$
for a metric dynamical system. -/
lemma measurable_uncurry_neg (hϑ : IsRealMetricDynamicalSystem ϑ P) :
    Measurable (fun p : ℝ × Ω ↦ ϑ (-p.1) p.2) :=
  hϑ.measurable_uncurry.comp (measurable_fst.neg.prodMk measurable_snd)

/-- For every $t \in \mathbb{R}$, the time-reversed shift $\vartheta_{-t}$ of a metric dynamical
system preserves $P$. -/
lemma measurePreserving_neg (hϑ : IsRealMetricDynamicalSystem ϑ P) (t : ℝ) :
    MeasurePreserving (ϑ (-t)) P P :=
  hϑ.measurePreserving (-t)

end Props

/-- The trivial identity flow on any probability space $(\Omega, P)$ is a metric dynamical
system. -/
lemma trivial {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    IsRealMetricDynamicalSystem (fun (_ : ℝ) (ω : Ω) ↦ ω) P :=
  ⟨inferInstance, fun _ ↦ rfl, fun _ _ _ ↦ rfl, measurable_snd, fun _ ↦ MeasurePreserving.id P⟩

/-- The trivial one-point metric dynamical system on `Unit` equipped with `Measure.dirac ()`. -/
lemma trivial_unit :
    IsRealMetricDynamicalSystem (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) :=
  IsRealMetricDynamicalSystem.trivial (Measure.dirac ())

end IsRealMetricDynamicalSystem

/-- Non-tautology witness on `Unit`: the zero measure does not form a metric dynamical system. -/
theorem not_isRealMetricDynamicalSystem_unit_zero :
    ¬ IsRealMetricDynamicalSystem (fun (_ : ℝ) (ω : Unit) ↦ ω) (0 : Measure Unit) := by
  intro h
  have hP := h.isProbabilityMeasure
  simpa using hP.measure_univ

/-- Non-tautology witness on $\mathbb{R}$: the translation flow $\vartheta_t(\omega) = \omega + t$
over $P = \delta_0$ satisfies the probability, group, and joint-measurability axioms yet fails to be
a metric dynamical system because $\vartheta_1$ does not preserve $\delta_0$. -/
theorem not_isRealMetricDynamicalSystem_add_dirac :
    ¬ IsRealMetricDynamicalSystem (fun (t ω : ℝ) ↦ ω + t) (Measure.dirac 0) := by
  intro h
  have hmp := h.measurePreserving 1
  have heq : (Measure.dirac (0 : ℝ)).map (fun ω : ℝ ↦ ω + 1) = Measure.dirac 0 := hmp.map_eq
  have hmeas : Measurable (fun ω : ℝ ↦ ω + 1) := measurable_id.add_const 1
  rw [Measure.map_dirac' hmeas] at heq
  have h1 : (Measure.dirac ((0 : ℝ) + 1)) {1} = (Measure.dirac (0 : ℝ)) {1} :=
    congrArg (fun μ : Measure ℝ ↦ μ {1}) heq
  simp at h1

end MetricDynamicalSystem

/-! ### 2. Continuous random dynamical systems -/

section ContinuousRDS

/-- A continuous random dynamical system (RDS) over $\vartheta : \mathbb{R} \to \Omega \to \Omega$
on a topological measurable space $E$ is a map $\varphi : \mathbb{R} \to \Omega \to E \to E$
satisfying $\varphi(0, \omega, x) = x$, the cocycle identity
$\varphi(t + s, \omega, x) = \varphi(t, \vartheta_s(\omega), \varphi(s, \omega, x))$ for
$t, s \ge 0$, continuity of $(t, x) \mapsto \varphi(t, \omega, x)$ on $[0, \infty) \times E$ for
each $\omega \in \Omega$, and joint measurability on $[0, \infty) \times \Omega \times E$. -/
@[expose] def IsContinuousRDS {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) : Prop :=
  (∀ (ω : Ω) (x : E), φ 0 ω x = x) ∧
    (∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ (ω : Ω) (x : E),
      φ (t + s) ω x = φ t (ϑ s ω) (φ s ω x)) ∧
    (∀ ω : Ω, Continuous (fun p : Set.Ici (0 : ℝ) × E ↦ φ p.1.val ω p.2)) ∧
    Measurable (fun p : Set.Ici (0 : ℝ) × Ω × E ↦ φ p.1.val p.2.1 p.2.2)

/-- Definitional unfolding of `PaperLib.Dynamics.IsContinuousRDS`. -/
lemma isContinuousRDS_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) :
    IsContinuousRDS φ ϑ =
      ((∀ (ω : Ω) (x : E), φ 0 ω x = x) ∧
        (∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ (ω : Ω) (x : E),
          φ (t + s) ω x = φ t (ϑ s ω) (φ s ω x)) ∧
        (∀ ω : Ω, Continuous (fun p : Set.Ici (0 : ℝ) × E ↦ φ p.1.val ω p.2)) ∧
        Measurable (fun p : Set.Ici (0 : ℝ) × Ω × E ↦ φ p.1.val p.2.1 p.2.2)) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsContinuousRDS`. -/
lemma isContinuousRDS_iff {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} :
    IsContinuousRDS φ ϑ ↔
      (∀ (ω : Ω) (x : E), φ 0 ω x = x) ∧
      (∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ (ω : Ω) (x : E),
        φ (t + s) ω x = φ t (ϑ s ω) (φ s ω x)) ∧
      (∀ ω : Ω, Continuous (fun p : Set.Ici (0 : ℝ) × E ↦ φ p.1.val ω p.2)) ∧
      Measurable (fun p : Set.Ici (0 : ℝ) × Ω × E ↦ φ p.1.val p.2.1 p.2.2) :=
  Iff.rfl

namespace IsContinuousRDS

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
  {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}

/-- Identity at time $t = 0$. -/
lemma map_zero (hφ : IsContinuousRDS φ ϑ) (ω : Ω) (x : E) : φ 0 ω x = x :=
  hφ.1 ω x

/-- Cocycle identity $\varphi(t + s, \omega, x) = \varphi(t, \vartheta_s(\omega),
\varphi(s, \omega, x))$ for all $t, s \ge 0$. -/
lemma cocycle (hφ : IsContinuousRDS φ ϑ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ω : Ω) (x : E) :
    φ (t + s) ω x = φ t (ϑ s ω) (φ s ω x) :=
  hφ.2.1 ht hs ω x

/-- Continuity of $(t, x) \mapsto \varphi(t, \omega, x)$ on $[0, \infty) \times E$ for each
$\omega \in \Omega$. -/
lemma continuousOn_time_space (hφ : IsContinuousRDS φ ϑ) (ω : Ω) :
    Continuous (fun p : Set.Ici (0 : ℝ) × E ↦ φ p.1.val ω p.2) :=
  hφ.2.2.1 ω

/-- Joint measurability of $(t, \omega, x) \mapsto \varphi(t, \omega, x)$ on
$[0, \infty) \times \Omega \times E$. -/
lemma measurable_joint (hφ : IsContinuousRDS φ ϑ) :
    Measurable (fun p : Set.Ici (0 : ℝ) × Ω × E ↦ φ p.1.val p.2.1 p.2.2) :=
  hφ.2.2.2

/-- For every fixed $t \ge 0$ and $\omega \in \Omega$, the spatial slice
$x \mapsto \varphi(t, \omega, x)$ of a continuous RDS is continuous. -/
lemma continuous_space (hφ : IsContinuousRDS φ ϑ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    Continuous (φ t ω) :=
  (hφ.continuousOn_time_space ω).comp
    ((continuous_const (y := (⟨t, ht⟩ : Set.Ici (0 : ℝ)))).prodMk continuous_id)

/-- For every $\omega \in \Omega$ and $x \in E$, the trajectory
$t \mapsto \varphi(t, \omega, x)$ of a continuous RDS is continuous on $[0, \infty)$. -/
lemma continuousOn_time (hφ : IsContinuousRDS φ ϑ) (ω : Ω) (x : E) :
    ContinuousOn (fun t : ℝ ↦ φ t ω x) (Set.Ici 0) :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((hφ.continuousOn_time_space ω).comp (continuous_id.prodMk continuous_const))

/-- Subtype form of time continuity $t \mapsto \varphi(t, \omega, x)$ on
`Set.Ici (0 : ℝ)`. -/
lemma continuous_time (hφ : IsContinuousRDS φ ϑ) (ω : Ω) (x : E) :
    Continuous (fun t : Set.Ici (0 : ℝ) ↦ φ t.val ω x) :=
  (hφ.continuousOn_time_space ω).comp (continuous_id.prodMk continuous_const)

/-- At time $t = 0$, $\varphi(0, \omega)$ fixes every subset $B \subseteq E$ under direct
image. -/
lemma image_zero (hφ : IsContinuousRDS φ ϑ) (ω : Ω) (B : Set E) :
    φ 0 ω '' B = B := by
  ext y
  simp [hφ.map_zero]

/-- Set-image cocycle law $\varphi(t + s, \omega)(B) =
\varphi(t, \vartheta_s(\omega))(\varphi(s, \omega)(B))$ for $t, s \ge 0$. -/
lemma image_add (hφ : IsContinuousRDS φ ϑ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ω : Ω) (B : Set E) :
    φ (t + s) ω '' B = φ t (ϑ s ω) '' (φ s ω '' B) := by
  rw [Set.image_image]
  exact Set.image_congr fun x _ ↦ hφ.cocycle ht hs ω x

/-- Pullback set-image cocycle law
$\varphi(t + s, \vartheta_{-(t + s)}(\omega))(B) =
\varphi(t, \vartheta_{-t}(\omega))(\varphi(s, \vartheta_{-s}(\vartheta_{-t}(\omega)))(B))$
for $t, s \ge 0$ over a metric dynamical system. -/
lemma image_pullback_add (hφ : IsContinuousRDS φ ϑ) {P : Measure Ω}
    (hϑ : IsRealMetricDynamicalSystem ϑ P) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ω : Ω) (B : Set E) :
    φ (t + s) (ϑ (-(t + s)) ω) '' B =
      φ t (ϑ (-t) ω) '' (φ s (ϑ (-s) (ϑ (-t) ω)) '' B) := by
  rw [hφ.image_add ht hs (ϑ (-(t + s)) ω) B, hϑ.map_neg_add t s ω,
    hϑ.apply_neg_self s (ϑ (-t) ω)]

/-- Joint measurability of the pullback map $(t, \omega, x) \mapsto
\varphi(t, \vartheta_{-t}(\omega), x)$ on $[0, \infty) \times \Omega \times E$ whenever
$(t, \omega) \mapsto \vartheta_t(\omega)$ is jointly measurable. -/
lemma measurable_pullback_joint (hφ : IsContinuousRDS φ ϑ)
    (hϑ : Measurable (Function.uncurry ϑ)) :
    Measurable (fun p : Set.Ici (0 : ℝ) × Ω × E ↦ φ p.1.val (ϑ (-p.1.val) p.2.1) p.2.2) := by
  have hϑ_neg : Measurable (fun p : Set.Ici (0 : ℝ) × Ω × E ↦ ϑ (-p.1.val) p.2.1) :=
    hϑ.comp ((measurable_subtypeVal.comp measurable_fst).neg.prodMk
      (measurable_fst.comp measurable_snd))
  have hmap : Measurable (fun p : Set.Ici (0 : ℝ) × Ω × E ↦
      (p.1, ϑ (-p.1.val) p.2.1, p.2.2)) :=
    measurable_fst.prodMk (hϑ_neg.prodMk (measurable_snd.comp measurable_snd))
  exact hφ.measurable_joint.comp hmap

/-- For every fixed $t \ge 0$, the joint evaluation $(\omega, x) \mapsto
\varphi(t, \vartheta_{-t}(\omega), x)$ on $\Omega \times E$ is measurable whenever $\vartheta$ is
jointly measurable. -/
lemma measurable_eval_pullback (hφ : IsContinuousRDS φ ϑ)
    (hϑ : Measurable (Function.uncurry ϑ)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun p : Ω × E ↦ φ t (ϑ (-t) p.1) p.2) :=
  (hφ.measurable_pullback_joint hϑ).comp
    (measurable_const (a := (⟨t, ht⟩ : Set.Ici (0 : ℝ))).prodMk measurable_id)

/-- For every fixed $t \ge 0$, the joint evaluation $(\omega, x) \mapsto \varphi(t, \omega, x)$
on $\Omega \times E$ is measurable. -/
lemma measurable_eval (hφ : IsContinuousRDS φ ϑ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun p : Ω × E ↦ φ t p.1 p.2) :=
  hφ.measurable_joint.comp
    (measurable_const (a := (⟨t, ht⟩ : Set.Ici (0 : ℝ))).prodMk measurable_id)

/-- Every autonomous semigroup $S : \mathbb{R} \to E \to E$ that is jointly continuous on
$[0, \infty) \times E$ into a Borel topological space $E$ defines a continuous RDS
$\varphi(t, \omega, x) = S(t)(x)$ over any flow $\vartheta$. -/
lemma const_semigroup [BorelSpace E] {S : ℝ → E → E}
    (h0 : ∀ x : E, S 0 x = x)
    (hadd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : E, S (t + s) x = S t (S s x))
    (hcont : Continuous (fun p : Set.Ici (0 : ℝ) × E ↦ S p.1.val p.2))
    (ϑ : ℝ → Ω → Ω) :
    IsContinuousRDS (fun (t : ℝ) (_ : Ω) (x : E) ↦ S t x) ϑ :=
  ⟨fun _ x ↦ h0 x, fun _ _ ht hs _ x ↦ hadd ht hs x, fun _ ↦ hcont,
    hcont.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))⟩

end IsContinuousRDS

/-- The autonomous linear exponential contraction $\varphi(t, \omega, x) = e^{-\gamma t} x$ on any
real normed Borel space $E$ is a continuous RDS over any flow $\vartheta$. -/
theorem isContinuousRDS_expContraction {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ϑ : ℝ → Ω → Ω) (γ : ℝ) :
    IsContinuousRDS (fun (t : ℝ) (_ : Ω) (x : E) ↦ Real.exp (-γ * t) • x) ϑ := by
  refine IsContinuousRDS.const_semigroup (fun x ↦ by simp) (fun t s _ _ x ↦ ?_) ?_ ϑ
  · rw [← mul_smul, ← Real.exp_add]
    congr 2
    ring
  · have htime : Continuous (fun p : Set.Ici (0 : ℝ) × E ↦ Real.exp (-γ * p.1.val)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_subtypeVal.comp continuous_fst))
    exact htime.smul continuous_snd

/-- The deterministic translation flow $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ is a
continuous RDS over any flow $\vartheta$. -/
theorem isContinuousRDS_add_right {Ω : Type*} [MeasurableSpace Ω] (ϑ : ℝ → Ω → Ω) :
    IsContinuousRDS (fun (t : ℝ) (_ : Ω) (x : ℝ) ↦ x + t) ϑ :=
  IsContinuousRDS.const_semigroup (fun x ↦ add_zero x)
    (fun t s _ _ x ↦ by ring)
    (continuous_snd.add (continuous_subtypeVal.comp continuous_fst)) ϑ

/-- Non-tautology witness on $\mathbb{R}$: $\varphi(t, \omega, x) = x + t^2$ satisfies the
time-$0$ identity, joint continuity, and joint measurability, yet is not a continuous RDS because
the cocycle identity fails. -/
theorem not_isContinuousRDS_add_sq {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (ϑ : ℝ → Ω → Ω) :
    ¬ IsContinuousRDS (fun (t : ℝ) (_ : Ω) (x : ℝ) ↦ x + t ^ 2) ϑ := by
  intro h
  rcases ‹Nonempty Ω› with ⟨ω⟩
  have hcoc := h.cocycle zero_le_one zero_le_one ω 0
  norm_num at hcoc

/-- Non-tautology witness on any nontrivial topological measurable space $E$: constant maps
fail to be continuous RDSs. -/
theorem not_isContinuousRDS_const {Ω E : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    [TopologicalSpace E] [MeasurableSpace E] [Nontrivial E] (ϑ : ℝ → Ω → Ω) (c : E) :
    ¬ IsContinuousRDS (fun (_ : ℝ) (_ : Ω) (_ : E) ↦ c) ϑ := by
  rcases exists_ne c with ⟨x, hxc⟩
  rcases ‹Nonempty Ω› with ⟨ω⟩
  exact fun h ↦ hxc (h.map_zero ω x).symm

end ContinuousRDS

/-! ### 3. Pullback attraction, invariance, and strong random attractors -/

section StrongRandomAttractors

/-- A random set family $K : \Omega \to \mathcal{P}(E)$ strongly (pullback) attracts a subset
$B \subseteq E$ under $(\varphi, \vartheta, P)$ if
$d_H^{\mathrm{ext}}(\varphi(t, \vartheta_{-t}(\omega))(B), K(\omega)) \to 0$ as $t \to +\infty$
for $P$-almost every $\omega \in \Omega$. Using the extended Hausdorff semidistance ensures that
empty target fibers $K(\omega) = \emptyset$ yield $\top$ whenever $B \neq \emptyset$. -/
@[expose] def StronglyAttracts {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω)
    (K : Ω → Set E) (B : Set E) : Prop :=
  ∀ᵐ ω ∂P, Filter.Tendsto
    (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) (K ω))
    Filter.atTop (nhds 0)

/-- Definitional unfolding of `PaperLib.Dynamics.StronglyAttracts`. -/
lemma stronglyAttracts_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω)
    (K : Ω → Set E) (B : Set E) :
    StronglyAttracts φ ϑ P K B =
      (∀ᵐ ω ∂P, Filter.Tendsto
        (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) (K ω))
        Filter.atTop (nhds 0)) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.StronglyAttracts`. -/
lemma stronglyAttracts_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K : Ω → Set E} {B : Set E} :
    StronglyAttracts φ ϑ P K B ↔
      ∀ᵐ ω ∂P, Filter.Tendsto
        (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) (K ω))
        Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Every random set family $K : \Omega \to \mathcal{P}(E)$ strongly attracts $\emptyset$. -/
@[simp]
lemma stronglyAttracts_empty {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (K : Ω → Set E) :
    StronglyAttracts φ ϑ P K ∅ :=
  Eventually.of_forall fun _ ↦ by simp

/-- Monotonicity of strong attraction upward in the target family: if $K_1(\omega) \subseteq
K_2(\omega)$ for all $\omega$ and $K_1$ strongly attracts $B$, then $K_2$ strongly attracts $B$.
-/
lemma StronglyAttracts.mono_left {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K₁ K₂ : Ω → Set E} {B : Set E}
    (h : StronglyAttracts φ ϑ P K₁ B) (hsub : ∀ ω : Ω, K₁ ω ⊆ K₂ ω) :
    StronglyAttracts φ ϑ P K₂ B :=
  h.mono fun ω hω ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
      (fun _ ↦ zero_le) (fun _ ↦ Metric.hausdorffESemidist_anti_right (hsub ω))

/-- Almost-everywhere monotonicity of strong attraction upward in the target family. -/
lemma StronglyAttracts.mono_left_ae {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K₁ K₂ : Ω → Set E} {B : Set E}
    (h : StronglyAttracts φ ϑ P K₁ B) (hsub : ∀ᵐ ω ∂P, K₁ ω ⊆ K₂ ω) :
    StronglyAttracts φ ϑ P K₂ B :=
  (h.and hsub).mono fun _ ⟨hω, hs⟩ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
      (fun _ ↦ zero_le) (fun _ ↦ Metric.hausdorffESemidist_anti_right hs)

/-- Congruence of strong attraction under $P$-almost-everywhere equality of target sets. -/
lemma StronglyAttracts.congr_ae {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K₁ K₂ : Ω → Set E} {B : Set E}
    (h : StronglyAttracts φ ϑ P K₁ B) (heq : ∀ᵐ ω ∂P, K₁ ω = K₂ ω) :
    StronglyAttracts φ ϑ P K₂ B :=
  h.mono_left_ae (heq.mono fun _ hω ↦ hω.subset)

/-- Monotonicity of strong attraction downward in the attracted set: if $K$ strongly attracts
$B_2$ and $B_1 \subseteq B_2$, then $K$ strongly attracts $B_1$. -/
lemma StronglyAttracts.mono_right {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K : Ω → Set E} {B₁ B₂ : Set E}
    (h : StronglyAttracts φ ϑ P K B₂) (hsub : B₁ ⊆ B₂) :
    StronglyAttracts φ ϑ P K B₁ :=
  h.mono fun _ hω ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
      (fun _ ↦ zero_le) (fun _ ↦ Metric.hausdorffESemidist_mono_left (Set.image_mono hsub))

/-- If $K$ strongly attracts a nonempty set $B \subseteq E$, then $K(\omega)$ is nonempty for
$P$-almost every $\omega \in \Omega$. -/
lemma StronglyAttracts.ae_nonempty_of_nonempty {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K : Ω → Set E} {B : Set E}
    (h : StronglyAttracts φ ϑ P K B) (hB : B.Nonempty) :
    ∀ᵐ ω ∂P, (K ω).Nonempty := by
  refine h.mono fun ω hω ↦ ?_
  by_contra hK
  rw [not_nonempty_iff_eq_empty] at hK
  have htop : (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) (K ω)) =
      fun _ ↦ ⊤ := by
    ext t
    rw [hK]
    exact Metric.hausdorffESemidist_empty_right (hB.image _)
  have hlim : Tendsto (fun _ : ℝ ↦ (⊤ : ℝ≥0∞)) atTop (nhds 0) := htop ▸ hω
  exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- In a pseudometric space, strong attraction in the extended Hausdorff semidistance implies
almost-sure convergence to $0$ of the real-valued Hausdorff semidistance. -/
lemma StronglyAttracts.tendsto_hausdorffSemidist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K : Ω → Set E} {B : Set E}
    (h : StronglyAttracts φ ϑ P K B) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun t : ℝ ↦ Metric.hausdorffSemidist (φ t (ϑ (-t) ω) '' B) (K ω))
      Filter.atTop (nhds 0) := by
  refine h.mono fun ω hω ↦ ?_
  have h_toReal :
      Tendsto (fun t ↦ (Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) (K ω)).toReal)
        atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
  exact h_toReal.congr fun t ↦ Metric.toReal_hausdorffESemidist _ _

/-- A random set family $K : \Omega \to \mathcal{P}(E)$ is strongly $B$-attracting if it strongly
attracts every bounded subset $B \subseteq E$. -/
@[expose] def StronglyAttractsBounded {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (K : Ω → Set E) : Prop :=
  ∀ B : Set E, Bornology.IsBounded B → StronglyAttracts φ ϑ P K B

/-- Definitional unfolding of `PaperLib.Dynamics.StronglyAttractsBounded`. -/
lemma stronglyAttractsBounded_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (K : Ω → Set E) :
    StronglyAttractsBounded φ ϑ P K =
      (∀ B : Set E, Bornology.IsBounded B → StronglyAttracts φ ϑ P K B) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.StronglyAttractsBounded`. -/
lemma stronglyAttractsBounded_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {K : Ω → Set E} :
    StronglyAttractsBounded φ ϑ P K ↔
      ∀ B : Set E, Bornology.IsBounded B → StronglyAttracts φ ϑ P K B :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Dynamics.StronglyAttractsBounded` upward in the target family. -/
lemma StronglyAttractsBounded.mono_left {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {K₁ K₂ : Ω → Set E}
    (h : StronglyAttractsBounded φ ϑ P K₁) (hsub : ∀ ω : Ω, K₁ ω ⊆ K₂ ω) :
    StronglyAttractsBounded φ ϑ P K₂ :=
  fun B hB ↦ (h B hB).mono_left hsub

/-- Almost-everywhere monotonicity of `PaperLib.Dynamics.StronglyAttractsBounded` upward in the
target family. -/
lemma StronglyAttractsBounded.mono_left_ae {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {K₁ K₂ : Ω → Set E}
    (h : StronglyAttractsBounded φ ϑ P K₁) (hsub : ∀ᵐ ω ∂P, K₁ ω ⊆ K₂ ω) :
    StronglyAttractsBounded φ ϑ P K₂ :=
  fun B hB ↦ (h B hB).mono_left_ae hsub

/-- A random set family $K : \Omega \to \mathcal{P}(E)$ is strongly $C$-attracting if it strongly
attracts every compact subset $B \subseteq E$. -/
@[expose] def StronglyAttractsCompact {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (K : Ω → Set E) : Prop :=
  ∀ B : Set E, IsCompact B → StronglyAttracts φ ϑ P K B

/-- Definitional unfolding of `PaperLib.Dynamics.StronglyAttractsCompact`. -/
lemma stronglyAttractsCompact_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (K : Ω → Set E) :
    StronglyAttractsCompact φ ϑ P K =
      (∀ B : Set E, IsCompact B → StronglyAttracts φ ϑ P K B) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.StronglyAttractsCompact`. -/
lemma stronglyAttractsCompact_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {K : Ω → Set E} :
    StronglyAttractsCompact φ ϑ P K ↔
      ∀ B : Set E, IsCompact B → StronglyAttracts φ ϑ P K B :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Dynamics.StronglyAttractsCompact` upward in the target family. -/
lemma StronglyAttractsCompact.mono_left {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {K₁ K₂ : Ω → Set E}
    (h : StronglyAttractsCompact φ ϑ P K₁) (hsub : ∀ ω : Ω, K₁ ω ⊆ K₂ ω) :
    StronglyAttractsCompact φ ϑ P K₂ :=
  fun B hB ↦ (h B hB).mono_left hsub

/-- Almost-everywhere monotonicity of `PaperLib.Dynamics.StronglyAttractsCompact` upward in the
target family. -/
lemma StronglyAttractsCompact.mono_left_ae {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K₁ K₂ : Ω → Set E}
    (h : StronglyAttractsCompact φ ϑ P K₁) (hsub : ∀ᵐ ω ∂P, K₁ ω ⊆ K₂ ω) :
    StronglyAttractsCompact φ ϑ P K₂ :=
  fun B hB ↦ (h B hB).mono_left_ae hsub

/-- In a pseudometric space, every strongly $B$-attracting random set is strongly $C$-attracting
since every compact subset is bounded. -/
lemma StronglyAttractsBounded.stronglyAttractsCompact {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K : Ω → Set E} (h : StronglyAttractsBounded φ ϑ P K) :
    StronglyAttractsCompact φ ϑ P K :=
  fun B hB ↦ h B hB.isBounded

/-- A random set $A : \Omega \to \mathcal{P}(E)$ is $P$-almost surely strictly invariant under
$(\varphi, \vartheta)$ if $\varphi(t, \omega)(A(\omega)) = A(\vartheta_t(\omega))$ for
$P$-almost every $\omega \in \Omega$, for each $t \ge 0$. -/
@[expose] def IsRandomInvariant {Ω E : Type*} [MeasurableSpace Ω]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, φ t ω '' A ω = A (ϑ t ω)

/-- Definitional unfolding of `PaperLib.Dynamics.IsRandomInvariant`. -/
lemma isRandomInvariant_def {Ω E : Type*} [MeasurableSpace Ω]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) :
    IsRandomInvariant φ ϑ P A =
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, φ t ω '' A ω = A (ϑ t ω)) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsRandomInvariant`. -/
lemma isRandomInvariant_iff {Ω E : Type*} [MeasurableSpace Ω]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E} :
    IsRandomInvariant φ ϑ P A ↔
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, φ t ω '' A ω = A (ϑ t ω) :=
  Iff.rfl

/-- The constantly empty random set $\omega \mapsto \emptyset$ is $P$-a.s. strictly invariant
under any $(\varphi, \vartheta, P)$. -/
@[simp]
lemma isRandomInvariant_empty {Ω E : Type*} [MeasurableSpace Ω]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) :
    IsRandomInvariant φ ϑ P (fun _ ↦ ∅) :=
  fun _ _ ↦ Eventually.of_forall fun _ ↦ Set.image_empty _

/-- Almost-sure strict invariance is preserved under $P$-a.e. modifications when each
$\vartheta_t$ ($t \ge 0$) is quasi-measure-preserving for $P$ (in particular for any metric
dynamical system). -/
lemma IsRandomInvariant.congr_ae {Ω E : Type*} [MeasurableSpace Ω]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A₁ A₂ : Ω → Set E}
    (h : IsRandomInvariant φ ϑ P A₁)
    (hqmp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasureTheory.QuasiMeasurePreserving (ϑ t) P P)
    (heq : ∀ᵐ ω ∂P, A₁ ω = A₂ ω) :
    IsRandomInvariant φ ϑ P A₂ := by
  intro t ht
  have heq_shift : ∀ᵐ ω ∂P, A₁ (ϑ t ω) = A₂ (ϑ t ω) := (hqmp ht).ae heq
  filter_upwards [h ht, heq, heq_shift] with ω hω h12 hs12
  rw [← h12, hω, hs12]

/-- A random set $A : \Omega \to \mathcal{P}(E)$ is an $\mathcal{F}$-measurable strong
$B$-attractor for $(\varphi, \vartheta, P)$ if it is everywhere compact-valued,
$\mathcal{F}$-Effros measurable, $P$-a.s. strictly invariant, and strongly $B$-attracting. -/
@[expose] def IsStrongBAttractor {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) : Prop :=
  (∀ ω : Ω, IsCompact (A ω)) ∧
    MeasureTheory.IsEffrosMeasurable A ∧
    IsRandomInvariant φ ϑ P A ∧
    StronglyAttractsBounded φ ϑ P A

/-- Definitional unfolding of `PaperLib.Dynamics.IsStrongBAttractor`. -/
lemma isStrongBAttractor_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) :
    IsStrongBAttractor φ ϑ P A =
      ((∀ ω : Ω, IsCompact (A ω)) ∧
        MeasureTheory.IsEffrosMeasurable A ∧
        IsRandomInvariant φ ϑ P A ∧
        StronglyAttractsBounded φ ϑ P A) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsStrongBAttractor`. -/
lemma isStrongBAttractor_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E} :
    IsStrongBAttractor φ ϑ P A ↔
      (∀ ω : Ω, IsCompact (A ω)) ∧
        MeasureTheory.IsEffrosMeasurable A ∧
        IsRandomInvariant φ ϑ P A ∧
        StronglyAttractsBounded φ ϑ P A :=
  Iff.rfl

/-- Every strong $B$-attractor has compact fibers. -/
lemma IsStrongBAttractor.isCompact {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractor φ ϑ P A) (ω : Ω) : IsCompact (A ω) :=
  hA.1 ω

/-- In a Hausdorff space, every strong $B$-attractor has closed fibers. -/
lemma IsStrongBAttractor.isClosed {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    [T2Space E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractor φ ϑ P A) (ω : Ω) : IsClosed (A ω) :=
  (hA.isCompact ω).isClosed

/-- Every strong $B$-attractor is Effros measurable. -/
lemma IsStrongBAttractor.isEffrosMeasurable {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractor φ ϑ P A) : MeasureTheory.IsEffrosMeasurable A :=
  hA.2.1

/-- Every strong $B$-attractor is $P$-a.s. strictly invariant. -/
lemma IsStrongBAttractor.isRandomInvariant {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractor φ ϑ P A) : IsRandomInvariant φ ϑ P A :=
  hA.2.2.1

/-- Every strong $B$-attractor strongly attracts all bounded subsets of $E$. -/
lemma IsStrongBAttractor.stronglyAttractsBounded {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractor φ ϑ P A) : StronglyAttractsBounded φ ϑ P A :=
  hA.2.2.2

/-- Every strong $B$-attractor strongly attracts all compact subsets of $E$. -/
lemma IsStrongBAttractor.stronglyAttractsCompact {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractor φ ϑ P A) : StronglyAttractsCompact φ ϑ P A :=
  hA.stronglyAttractsBounded.stronglyAttractsCompact

/-- A random set $A : \Omega \to \mathcal{P}(E)$ is an $\mathcal{F}$-measurable strong
$C$-attractor for $(\varphi, \vartheta, P)$ if it is everywhere compact-valued,
$\mathcal{F}$-Effros measurable, $P$-a.s. strictly invariant, and strongly $C$-attracting. -/
@[expose] def IsStrongCAttractor {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) : Prop :=
  (∀ ω : Ω, IsCompact (A ω)) ∧
    MeasureTheory.IsEffrosMeasurable A ∧
    IsRandomInvariant φ ϑ P A ∧
    StronglyAttractsCompact φ ϑ P A

/-- Definitional unfolding of `PaperLib.Dynamics.IsStrongCAttractor`. -/
lemma isStrongCAttractor_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) :
    IsStrongCAttractor φ ϑ P A =
      ((∀ ω : Ω, IsCompact (A ω)) ∧
        MeasureTheory.IsEffrosMeasurable A ∧
        IsRandomInvariant φ ϑ P A ∧
        StronglyAttractsCompact φ ϑ P A) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsStrongCAttractor`. -/
lemma isStrongCAttractor_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E} :
    IsStrongCAttractor φ ϑ P A ↔
      (∀ ω : Ω, IsCompact (A ω)) ∧
        MeasureTheory.IsEffrosMeasurable A ∧
        IsRandomInvariant φ ϑ P A ∧
        StronglyAttractsCompact φ ϑ P A :=
  Iff.rfl

/-- Every strong $C$-attractor has compact fibers. -/
lemma IsStrongCAttractor.isCompact {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractor φ ϑ P A) (ω : Ω) : IsCompact (A ω) :=
  hA.1 ω

/-- In a Hausdorff space, every strong $C$-attractor has closed fibers. -/
lemma IsStrongCAttractor.isClosed {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    [T2Space E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractor φ ϑ P A) (ω : Ω) : IsClosed (A ω) :=
  (hA.isCompact ω).isClosed

/-- Every strong $C$-attractor is Effros measurable. -/
lemma IsStrongCAttractor.isEffrosMeasurable {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractor φ ϑ P A) : MeasureTheory.IsEffrosMeasurable A :=
  hA.2.1

/-- Every strong $C$-attractor is $P$-a.s. strictly invariant. -/
lemma IsStrongCAttractor.isRandomInvariant {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractor φ ϑ P A) : IsRandomInvariant φ ϑ P A :=
  hA.2.2.1

/-- Every strong $C$-attractor strongly attracts all compact subsets of $E$. -/
lemma IsStrongCAttractor.stronglyAttractsCompact {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractor φ ϑ P A) : StronglyAttractsCompact φ ϑ P A :=
  hA.2.2.2

/-- Every strong $B$-attractor is a strong $C$-attractor. -/
lemma IsStrongBAttractor.isStrongCAttractor {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractor φ ϑ P A) : IsStrongCAttractor φ ϑ P A :=
  ⟨hA.isCompact, hA.isEffrosMeasurable, hA.isRandomInvariant, hA.stronglyAttractsCompact⟩

/-- A random set $A : \Omega \to \mathcal{P}(E)$ is an $\overline{\mathcal{F}}$-measurable
strong $B$-attractor on the $P$-completion if it is $P$-a.s. compact-valued, everywhere
closed-valued, Effros measurable on `NullMeasurableSpace Ω P`, $P$-a.s. strictly invariant, and
strongly $B$-attracting. -/
@[expose] def IsStrongBAttractorOnNull {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) : Prop :=
  (∀ᵐ ω ∂P, IsCompact (A ω)) ∧
    (∀ ω : Ω, IsClosed (A ω)) ∧
    @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A ∧
    IsRandomInvariant φ ϑ P A ∧
    StronglyAttractsBounded φ ϑ P A

/-- Definitional unfolding of `PaperLib.Dynamics.IsStrongBAttractorOnNull`. -/
lemma isStrongBAttractorOnNull_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) :
    IsStrongBAttractorOnNull φ ϑ P A =
      ((∀ᵐ ω ∂P, IsCompact (A ω)) ∧
        (∀ ω : Ω, IsClosed (A ω)) ∧
        @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A ∧
        IsRandomInvariant φ ϑ P A ∧
        StronglyAttractsBounded φ ϑ P A) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsStrongBAttractorOnNull`. -/
lemma isStrongBAttractorOnNull_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E} :
    IsStrongBAttractorOnNull φ ϑ P A ↔
      (∀ᵐ ω ∂P, IsCompact (A ω)) ∧
        (∀ ω : Ω, IsClosed (A ω)) ∧
        @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A ∧
        IsRandomInvariant φ ϑ P A ∧
        StronglyAttractsBounded φ ϑ P A :=
  Iff.rfl

/-- Every completed strong $B$-attractor has $P$-almost surely compact fibers. -/
lemma IsStrongBAttractorOnNull.ae_isCompact {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractorOnNull φ ϑ P A) : ∀ᵐ ω ∂P, IsCompact (A ω) :=
  hA.1

/-- Every completed strong $B$-attractor has closed fibers. -/
lemma IsStrongBAttractorOnNull.isClosed {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractorOnNull φ ϑ P A) (ω : Ω) : IsClosed (A ω) :=
  hA.2.1 ω

/-- Every completed strong $B$-attractor is Effros measurable on `NullMeasurableSpace Ω P`. -/
lemma IsStrongBAttractorOnNull.isEffrosMeasurable_null {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractorOnNull φ ϑ P A) :
    @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A :=
  hA.2.2.1

/-- Every completed strong $B$-attractor is $P$-a.s. strictly invariant. -/
lemma IsStrongBAttractorOnNull.isRandomInvariant {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractorOnNull φ ϑ P A) : IsRandomInvariant φ ϑ P A :=
  hA.2.2.2.1

/-- Every completed strong $B$-attractor strongly attracts all bounded subsets of $E$. -/
lemma IsStrongBAttractorOnNull.stronglyAttractsBounded {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractorOnNull φ ϑ P A) : StronglyAttractsBounded φ ϑ P A :=
  hA.2.2.2.2

/-- Every completed strong $B$-attractor strongly attracts all compact subsets of $E$. -/
lemma IsStrongBAttractorOnNull.stronglyAttractsCompact {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractorOnNull φ ϑ P A) : StronglyAttractsCompact φ ϑ P A :=
  hA.stronglyAttractsBounded.stronglyAttractsCompact

/-- A random set $A : \Omega \to \mathcal{P}(E)$ is an $\overline{\mathcal{F}}$-measurable
strong $C$-attractor on the $P$-completion if it is $P$-a.s. compact-valued, everywhere
closed-valued, Effros measurable on `NullMeasurableSpace Ω P`, $P$-a.s. strictly invariant, and
strongly $C$-attracting. -/
@[expose] def IsStrongCAttractorOnNull {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) : Prop :=
  (∀ᵐ ω ∂P, IsCompact (A ω)) ∧
    (∀ ω : Ω, IsClosed (A ω)) ∧
    @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A ∧
    IsRandomInvariant φ ϑ P A ∧
    StronglyAttractsCompact φ ϑ P A

/-- Definitional unfolding of `PaperLib.Dynamics.IsStrongCAttractorOnNull`. -/
lemma isStrongCAttractorOnNull_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω) (P : Measure Ω) (A : Ω → Set E) :
    IsStrongCAttractorOnNull φ ϑ P A =
      ((∀ᵐ ω ∂P, IsCompact (A ω)) ∧
        (∀ ω : Ω, IsClosed (A ω)) ∧
        @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A ∧
        IsRandomInvariant φ ϑ P A ∧
        StronglyAttractsCompact φ ϑ P A) :=
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsStrongCAttractorOnNull`. -/
lemma isStrongCAttractorOnNull_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E} :
    IsStrongCAttractorOnNull φ ϑ P A ↔
      (∀ᵐ ω ∂P, IsCompact (A ω)) ∧
        (∀ ω : Ω, IsClosed (A ω)) ∧
        @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A ∧
        IsRandomInvariant φ ϑ P A ∧
        StronglyAttractsCompact φ ϑ P A :=
  Iff.rfl

/-- Every completed strong $C$-attractor has $P$-almost surely compact fibers. -/
lemma IsStrongCAttractorOnNull.ae_isCompact {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractorOnNull φ ϑ P A) : ∀ᵐ ω ∂P, IsCompact (A ω) :=
  hA.1

/-- Every completed strong $C$-attractor has closed fibers. -/
lemma IsStrongCAttractorOnNull.isClosed {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractorOnNull φ ϑ P A) (ω : Ω) : IsClosed (A ω) :=
  hA.2.1 ω

/-- Every completed strong $C$-attractor is Effros measurable on `NullMeasurableSpace Ω P`. -/
lemma IsStrongCAttractorOnNull.isEffrosMeasurable_null {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractorOnNull φ ϑ P A) :
    @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _ A :=
  hA.2.2.1

/-- Every completed strong $C$-attractor is $P$-a.s. strictly invariant. -/
lemma IsStrongCAttractorOnNull.isRandomInvariant {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractorOnNull φ ϑ P A) : IsRandomInvariant φ ϑ P A :=
  hA.2.2.2.1

/-- Every completed strong $C$-attractor strongly attracts all compact subsets of $E$. -/
lemma IsStrongCAttractorOnNull.stronglyAttractsCompact {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongCAttractorOnNull φ ϑ P A) : StronglyAttractsCompact φ ϑ P A :=
  hA.2.2.2.2

/-- Every completed strong $B$-attractor is a completed strong $C$-attractor. -/
lemma IsStrongBAttractorOnNull.isStrongCAttractorOnNull {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω} {A : Ω → Set E}
    (hA : IsStrongBAttractorOnNull φ ϑ P A) : IsStrongCAttractorOnNull φ ϑ P A :=
  ⟨hA.ae_isCompact, hA.isClosed, hA.isEffrosMeasurable_null, hA.isRandomInvariant,
    hA.stronglyAttractsCompact⟩

/-- In a Hausdorff pseudometric space, every $\mathcal{F}$-measurable strong $B$-attractor is a
completed strong $B$-attractor on `NullMeasurableSpace Ω P`. -/
lemma IsStrongBAttractor.isStrongBAttractorOnNull {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [T2Space E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {A : Ω → Set E} (hA : IsStrongBAttractor φ ϑ P A) :
    IsStrongBAttractorOnNull φ ϑ P A :=
  ⟨Eventually.of_forall hA.isCompact, hA.isClosed,
    fun U hU ↦ (hA.isEffrosMeasurable U hU).nullMeasurableSet,
    hA.isRandomInvariant, hA.stronglyAttractsBounded⟩

/-- In a Hausdorff pseudo-extended-metric space, every $\mathcal{F}$-measurable strong
$C$-attractor is a completed strong $C$-attractor on `NullMeasurableSpace Ω P`. -/
lemma IsStrongCAttractor.isStrongCAttractorOnNull {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [T2Space E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {A : Ω → Set E} (hA : IsStrongCAttractor φ ϑ P A) :
    IsStrongCAttractorOnNull φ ϑ P A :=
  ⟨Eventually.of_forall hA.isCompact, hA.isClosed,
    fun U hU ↦ (hA.isEffrosMeasurable U hU).nullMeasurableSet,
    hA.isRandomInvariant, hA.stronglyAttractsCompact⟩

end StrongRandomAttractors

/-! ### 4. Domain-authentic positive and negative strong-attractor witnesses -/

section Witnesses

/-- Positive witness: on any real normed space $E$, the deterministic linear contraction
$\varphi(t, \omega, x) = e^{-t} x$ over the trivial one-point metric dynamical system admits
$\{0\}$ as a strong $B$-attractor. -/
theorem isStrongBAttractor_expContraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsStrongBAttractor (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
      (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) (fun _ ↦ {0}) := by
  refine ⟨fun _ ↦ isCompact_singleton, MeasureTheory.isEffrosMeasurable_const {0}, ?_, ?_⟩
  · intro t _
    exact Eventually.of_forall fun _ ↦ by simp
  · intro B hB
    refine Eventually.of_forall fun ω ↦ ?_
    rcases hB.subset_closedBall 0 with ⟨R, hR⟩
    let R' : ℝ := max R 0
    have h_bound : ∀ t : ℝ,
        Metric.hausdorffESemidist
          ((fun x : E ↦ Real.exp (-t) • x) '' B) {0} ≤
          ENNReal.ofReal (R' * Real.exp (-1 * t)) := by
      intro t
      refine Metric.hausdorffESemidist_le_iff.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx_norm : ‖x‖ ≤ R' :=
        (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
      have hdist : dist (Real.exp (-t) • x) 0 ≤ R' * Real.exp (-1 * t) := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          neg_one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hx_norm (Real.exp_pos _).le
      exact (Metric.infEDist_le_edist_of_mem (mem_singleton (0 : E))).trans
        (by simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist)
    have h_real : Tendsto (fun t : ℝ ↦ R' * Real.exp (-1 * t)) atTop (nhds 0) :=
      _root_.PaperLib.Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
        zero_lt_one R'
    have h_enn : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (R' * Real.exp (-1 * t)))
        atTop (nhds 0) := by
      have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
      exact h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp h_real
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_enn
      (fun _ ↦ zero_le) h_bound

/-- Positive witness: on any real normed space $E$, the deterministic linear contraction
$\varphi(t, \omega, x) = e^{-t} x$ over the trivial one-point metric dynamical system admits
$\{0\}$ as a strong $C$-attractor. -/
theorem isStrongCAttractor_expContraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsStrongCAttractor (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
      (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) (fun _ ↦ {0}) :=
  (isStrongBAttractor_expContraction (E := E)).isStrongCAttractor

/-- Non-degeneracy witness for the linear contraction on any nontrivial real normed space $E$:
there exists a nonempty bounded set not contained in $\{0\}$ that is strongly attracted to $\{0\}$
and not strictly invariant. -/
theorem exists_bounded_not_invariant_stronglyAttracted_expContraction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ v : E, v ≠ 0 ∧
      StronglyAttracts (fun (t : ℝ) (_ : Unit) (x : E) ↦ Real.exp (-t) • x)
        (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) (fun _ ↦ {0}) {v} ∧
      (fun x : E ↦ Real.exp (-1 : ℝ) • x) '' ({v} : Set E) ≠ {v} := by
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  refine ⟨v, hv, (isStrongBAttractor_expContraction (E := E)).stronglyAttractsBounded {v}
    Bornology.isBounded_singleton, fun heq ↦ ?_⟩
  have hmem : Real.exp (-1 : ℝ) • v ∈ ({v} : Set E) := by
    rw [← heq]
    exact ⟨v, rfl, rfl⟩
  rw [mem_singleton_iff] at hmem
  have hnorm : ‖Real.exp (-1 : ℝ) • v‖ = ‖v‖ := congrArg norm hmem
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hnorm
  have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith

/-- Negative witness: under the uniform drift $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over
any nonzero measure space $(\Omega, P)$, no $P$-almost surely compact random set $K$ can strongly
attract $\{0\}$. -/
theorem not_stronglyAttracts_singleton_zero_add_right {Ω : Type*} [MeasurableSpace Ω]
    (ϑ : ℝ → Ω → Ω) (P : Measure Ω) [NeZero P] (K : Ω → Set ℝ)
    (hK_comp : ∀ᵐ ω ∂P, IsCompact (K ω)) :
    ¬ StronglyAttracts (fun (t : ℝ) (_ : Ω) (x : ℝ) ↦ x + t) ϑ P K {0} := by
  intro h_attr
  have h_ae : ∀ᵐ ω ∂P, IsCompact (K ω) ∧
      Tendsto (fun t : ℝ ↦ Metric.hausdorffESemidist
        ((fun x : ℝ ↦ x + t) '' ({0} : Set ℝ)) (K ω)) atTop (nhds 0) :=
    hK_comp.and h_attr
  have h_neBot : (ae P).NeBot := ae_neBot.mpr (NeZero.ne P)
  obtain ⟨ω, hKω, htend⟩ := h_ae.exists
  have _hK_ne : (K ω).Nonempty := by
    by_contra hK_emp
    rw [not_nonempty_iff_eq_empty] at hK_emp
    have htop : (fun t : ℝ ↦ Metric.hausdorffESemidist
        ((fun x : ℝ ↦ x + t) '' ({0} : Set ℝ)) (K ω)) = fun _ ↦ ⊤ := by
      ext t
      rw [hK_emp]
      exact Metric.hausdorffESemidist_empty_right ((singleton_nonempty 0).image _)
    exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds (htend.congr (congrFun htop)))
  rcases hKω.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  have hev : ∀ᶠ t in atTop,
      Metric.hausdorffESemidist ((fun x : ℝ ↦ x + t) '' ({0} : Set ℝ)) (K ω) <
        ENNReal.ofReal 1 := by
    have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal 1 := by simp
    exact htend.eventually (Iio_mem_nhds h0)
  rcases eventually_atTop.mp hev with ⟨T, hT⟩
  let t : ℝ := max T (max R 0 + 2)
  have ht_lt : Metric.hausdorffESemidist
      ((fun x : ℝ ↦ x + t) '' ({0} : Set ℝ)) (K ω) < ENNReal.ofReal 1 :=
    hT t (le_max_left _ _)
  obtain ⟨y, hyK, hy_dist⟩ :=
    Metric.exists_dist_lt_of_hausdorffESemidist_lt ht_lt ⟨0, rfl, rfl⟩
  have hy_abs : |y| ≤ max R 0 := by
    have hmem : y ∈ Metric.closedBall (0 : ℝ) R := hR hyK
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left R 0)
  have ht_ge : max R 0 + 2 ≤ t := le_max_right _ _
  dsimp only at hy_dist
  rw [zero_add, Real.dist_eq] at hy_dist
  linarith [le_abs_self (t - y), le_abs_self y]

/-- Under the uniform drift $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over any nonzero
measure space $(\Omega, P)$, there is no $\overline{\mathcal{F}}$-measurable strong
$C$-attractor. -/
theorem not_isStrongCAttractorOnNull_add_right {Ω : Type*} [MeasurableSpace Ω]
    (ϑ : ℝ → Ω → Ω) (P : Measure Ω) [NeZero P] :
    ¬ ∃ A : Ω → Set ℝ,
      IsStrongCAttractorOnNull (fun (t : ℝ) (_ : Ω) (x : ℝ) ↦ x + t) ϑ P A := by
  rintro ⟨A, hA⟩
  exact not_stronglyAttracts_singleton_zero_add_right ϑ P A hA.ae_isCompact
    (hA.stronglyAttractsCompact {0} isCompact_singleton)

/-- Under the uniform drift $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over any nonzero
measure space $(\Omega, P)$, there is no $\overline{\mathcal{F}}$-measurable strong
$B$-attractor. -/
theorem not_isStrongBAttractorOnNull_add_right {Ω : Type*} [MeasurableSpace Ω]
    (ϑ : ℝ → Ω → Ω) (P : Measure Ω) [NeZero P] :
    ¬ ∃ A : Ω → Set ℝ,
      IsStrongBAttractorOnNull (fun (t : ℝ) (_ : Ω) (x : ℝ) ↦ x + t) ϑ P A := by
  rintro ⟨A, hA⟩
  exact not_isStrongCAttractorOnNull_add_right ϑ P ⟨A, hA.isStrongCAttractorOnNull⟩

/-- Under the uniform drift $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over any nonzero
measure space $(\Omega, P)$, there is no $\mathcal{F}$-measurable strong $C$-attractor. -/
theorem not_isStrongCAttractor_add_right {Ω : Type*} [MeasurableSpace Ω]
    (ϑ : ℝ → Ω → Ω) (P : Measure Ω) [NeZero P] :
    ¬ ∃ A : Ω → Set ℝ,
      IsStrongCAttractor (fun (t : ℝ) (_ : Ω) (x : ℝ) ↦ x + t) ϑ P A := by
  rintro ⟨A, hA⟩
  exact not_isStrongCAttractorOnNull_add_right ϑ P ⟨A, hA.isStrongCAttractorOnNull⟩

/-- Under the uniform drift $\varphi(t, \omega, x) = x + t$ on $\mathbb{R}$ over any nonzero
measure space $(\Omega, P)$, there is no $\mathcal{F}$-measurable strong $B$-attractor. -/
theorem not_isStrongBAttractor_add_right {Ω : Type*} [MeasurableSpace Ω]
    (ϑ : ℝ → Ω → Ω) (P : Measure Ω) [NeZero P] :
    ¬ ∃ A : Ω → Set ℝ,
      IsStrongBAttractor (fun (t : ℝ) (_ : Ω) (x : ℝ) ↦ x + t) ϑ P A := by
  rintro ⟨A, hA⟩
  exact not_isStrongBAttractorOnNull_add_right ϑ P ⟨A, hA.isStrongBAttractorOnNull⟩

/-- Concrete negative witness on `Unit`: the uniform drift $\varphi(t, \omega, x) = x + t$ on
$\mathbb{R}$ over the trivial one-point metric dynamical system admits no strong $C$-attractor. -/
theorem not_isStrongCAttractor_add_right_unit :
    ¬ ∃ A : Unit → Set ℝ,
      IsStrongCAttractor (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t)
        (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) A :=
  not_isStrongCAttractor_add_right _ (Measure.dirac ())

/-- Concrete negative witness on `Unit`: the uniform drift $\varphi(t, \omega, x) = x + t$ on
$\mathbb{R}$ over the trivial one-point metric dynamical system admits no strong $B$-attractor. -/
theorem not_isStrongBAttractor_add_right_unit :
    ¬ ∃ A : Unit → Set ℝ,
      IsStrongBAttractor (fun (t : ℝ) (_ : Unit) (x : ℝ) ↦ x + t)
        (fun (_ : ℝ) (ω : Unit) ↦ ω) (Measure.dirac ()) A :=
  not_isStrongBAttractor_add_right _ (Measure.dirac ())

end Witnesses

end PaperLib.Dynamics
