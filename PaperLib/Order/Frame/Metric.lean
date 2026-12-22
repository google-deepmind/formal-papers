/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Frame.Regular
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Pre-Metric and Metric Frames via Diameters, Discrete Families, and Extended-Metric Open Frames

This module develops Pultr's point-free theory of pre-metric and metric frames (locales) via
extended-nonnegative-real diameter maps `d : L → ENNReal` on a frame `L`. A pre-metric diameter
maps `⊥` to `0`, is monotone, satisfies bounded subadditivity `d (a ⊔ b) ≤ d a + d b` across
intersecting pairs `a ⊓ b ≠ ⊥`, and admits `ε`-small covers `sSup {a : L | d a < ε} = ⊤` for all
`ε > 0`. Metric approximation `Order.DiamApprox d ε b a` ($b \triangleleft_\varepsilon^d a$)
refines the rather-below relation `Order.RatherBelow b a` ($b \prec a$) for `ε > 0`, and
admissibility expresses every element as the join of elements `ε`-well inside it (equivalently
`1 / n`-well inside it for `n : ℕ+`), ensuring that every metrizable frame is regular. We also
formalize discrete families `Order.IsDiscreteFamily` in a frame (pairwise disjointness,
monotonicity, and infinite distribution of binary joins over `⨅ i, (f i)ᶜ`) and construct the
canonical `Metric.ediam` metric diameter on `TopologicalSpace.Opens X` for any
`[PseudoEMetricSpace X]`, together with separating examples on `TopologicalSpace.Opens ℝ` and
`Fin 3`.

## Main definitions

- `Order.IsPreMetricDiameter`, `Order.PreMetricDiameter`: pre-metric diameter predicate and bundled
  structure equipped with `FunLike` and `@[ext]`.
- `Order.DiamApprox`, `Order.IsAdmissibleDiameter`, `Order.IsMetricDiameter`,
  `Order.MetricDiameter`, `Order.IsMetrizableFrame`: metric well-inside approximation
  ($b \triangleleft_\varepsilon^d a$), admissibility, metric diameters, and metrizable frames.
- `Order.PreMetricDiameter.quotient`, `Order.MetricDiameter.quotient`,
  `Sublocale.preMetricDiameter`, `Sublocale.metricDiameter`: quotient pre-metric and metric
  diameters along surjective frame homomorphisms and on sublocales.
- `Order.IsDiscreteFamily`: discrete indexed families in a frame.
- `TopologicalSpace.Opens.emetricPreMetricDiameter`,
  `TopologicalSpace.Opens.emetricMetricDiameter`: canonical `Metric.ediam` pre-metric and metric
  diameters on `TopologicalSpace.Opens X` for any `[PseudoEMetricSpace X]`.

## Main results

- `Order.DiamApprox.mono`, `Order.DiamApprox.ratherBelow_of_isPreMetricDiameter`,
  `Order.PreMetricDiameter.ratherBelow_of_diamApprox`,
  `Order.MetricDiameter.ratherBelow_of_diamApprox`, `Order.PreMetricDiameter.le_of_diamApprox`,
  `Order.MetricDiameter.le_of_diamApprox`, `Order.setOf_exists_pos_diamApprox_eq_pnat`,
  `Order.MetricDiameter.eq_sSup_pnat_diamApprox`,
  `Order.MetricDiameter.exists_pnat_diamApprox_of_not_le`: metric approximation calculus and `ℕ+`
  reciprocal characterization.
- `Order.MetricDiameter.isRegularFrame`, `Order.IsMetrizableFrame.toIsRegularFrame`: regularity of
  every metric and metrizable frame.
- `FrameHom.isMetrizableFrame_of_surjective`, `Sublocale.instIsMetrizableFrame`: inheritance of
  metrizability under surjective frame homomorphisms and sublocales.
- `Order.IsDiscreteFamily.inf_eq_bot`, `Order.IsDiscreteFamily.mono`,
  `Order.IsDiscreteFamily.sup_iInf_compl`, `Order.PreMetricDiameter.isDiscreteFamily_of_forall_le`,
  `Order.MetricDiameter.isDiscreteFamily_of_forall_le`: disjointness, domination, infinite
  distributivity over pseudocomplement meets, and small-cover discreteness criteria.
- `TopologicalSpace.Opens.instIsMetrizableFrame`, `TopologicalSpace.Opens.nontrivial_real`,
  `TopologicalSpace.Opens.not_isBoolean_top_real`,
  `TopologicalSpace.Opens.exists_compl_sup_compl_compl_ne_top_real`,
  `TopologicalSpace.Opens.exists_nonempty_isDiscreteFamily_real`,
  `Order.not_isMetrizableFrame_fin_three`, `Order.isPreMetricDiameter_zero_fin_three`,
  `Order.not_isAdmissibleDiameter_zero_fin_three`, `Order.not_isMetricDiameter_zero_fin_three`:
  metrizability of extended-metric open-set frames and separating examples.

## References

- A. Pultr, *Pointless uniformities. I. Complete regularity*, Comment. Math. Univ. Carolin.
  (1984).
- A. Pultr, *Pointless uniformities. II: (Dia)metrization*, Comment. Math. Univ. Carolin.
  (1984).
- J. Picado and A. Pultr, *Frames and Locales: Topology without points*, Frontiers in
  Mathematics, Birkhäuser Basel, 2011, `doi:10.1007/978-3-0348-0154-6`.
* Igor Arrieta, *The DeMorganization of a locale*, arXiv:2406.12486 (2024) (source licensed
  under CC BY 4.0).

## Tags

frame, locale, metric frame, pre-metric diameter, discrete family, regular frame, sublocale
-/

public section

namespace Order

section DiameterPredicates

variable {L : Type*} [Order.Frame L]

/-- A map `d : L → ENNReal` on a frame `L` is a *pre-metric diameter* if `d ⊥ = 0`, `d` is
monotone, `d (a ⊔ b) ≤ d a + d b` whenever `a ⊓ b ≠ ⊥`, and `{a : L | d a < ε}` covers `L` for
every `ε > 0`. -/
@[expose] def IsPreMetricDiameter (d : L → ENNReal) : Prop :=
  d ⊥ = 0 ∧ Monotone d ∧ (∀ ⦃a b : L⦄, a ⊓ b ≠ ⊥ → d (a ⊔ b) ≤ d a + d b) ∧
    (∀ ⦃ε : ENNReal⦄, 0 < ε → sSup {a : L | d a < ε} = ⊤)

/-- Unfolding equation for `Order.IsPreMetricDiameter`. -/
theorem isPreMetricDiameter_def (d : L → ENNReal) :
    IsPreMetricDiameter d =
      (d ⊥ = 0 ∧ Monotone d ∧ (∀ ⦃a b : L⦄, a ⊓ b ≠ ⊥ → d (a ⊔ b) ≤ d a + d b) ∧
        (∀ ⦃ε : ENNReal⦄, 0 < ε → sSup {a : L | d a < ε} = ⊤)) := rfl

/-- Unfolding characterization of `Order.IsPreMetricDiameter`. -/
theorem isPreMetricDiameter_iff {d : L → ENNReal} :
    IsPreMetricDiameter d ↔
      d ⊥ = 0 ∧ Monotone d ∧ (∀ ⦃a b : L⦄, a ⊓ b ≠ ⊥ → d (a ⊔ b) ≤ d a + d b) ∧
        (∀ ⦃ε : ENNReal⦄, 0 < ε → sSup {a : L | d a < ε} = ⊤) := Iff.rfl

/-- Metric well-inside approximation `b ◁_ε^d a` on a frame `L`: every `c : L` satisfying
`d c < ε` and `c ⊓ b ≠ ⊥` lies below `a`. -/
@[expose] def DiamApprox (d : L → ENNReal) (ε : ENNReal) (b a : L) : Prop :=
  ∀ ⦃c : L⦄, d c < ε → c ⊓ b ≠ ⊥ → c ≤ a

/-- Unfolding equation for `Order.DiamApprox`. -/
theorem diamApprox_def (d : L → ENNReal) (ε : ENNReal) (b a : L) :
    DiamApprox d ε b a = (∀ ⦃c : L⦄, d c < ε → c ⊓ b ≠ ⊥ → c ≤ a) := rfl

/-- Unfolding characterization of `Order.DiamApprox`. -/
theorem diamApprox_iff {d : L → ENNReal} {ε : ENNReal} {b a : L} :
    DiamApprox d ε b a ↔ ∀ ⦃c : L⦄, d c < ε → c ⊓ b ≠ ⊥ → c ≤ a := Iff.rfl

/-- At radius `0`, `Order.DiamApprox d 0 b a` holds vacuously for all `b a : L`. -/
@[simp]
theorem diamApprox_zero (d : L → ENNReal) (b a : L) : DiamApprox d 0 b a :=
  fun _ hc _ ↦ absurd hc (not_lt_zero)

/-- `⊥` is `ε`-well inside every element `a : L` for any map `d` and radius `ε`. -/
@[simp]
theorem bot_diamApprox (d : L → ENNReal) (ε : ENNReal) (a : L) : DiamApprox d ε ⊥ a :=
  fun c _ hcb ↦ absurd (inf_bot_eq (a := c)) hcb

/-- Every element `b : L` is `ε`-well inside `⊤` for any map `d` and radius `ε`. -/
@[simp]
theorem diamApprox_top (d : L → ENNReal) (ε : ENNReal) (b : L) : DiamApprox d ε b ⊤ :=
  fun _ _ _ ↦ le_top

/-- `Order.DiamApprox d ε b a` is antitone in `ε`, antitone in `b`, and monotone in `a`. -/
theorem DiamApprox.mono {d : L → ENNReal} {ε₁ ε₂ : ENNReal} {b' b a a' : L}
    (hba : DiamApprox d ε₂ b a) (hε : ε₁ ≤ ε₂) (hb : b' ≤ b) (ha : a ≤ a') :
    DiamApprox d ε₁ b' a' :=
  fun c hc hcb' ↦
    (hba (hc.trans_le hε) fun hbot ↦ hcb' (le_bot_iff.mp ((inf_le_inf_left c hb).trans_eq hbot)))
      |>.trans ha

/-- A map `d : L → ENNReal` on a frame `L` is *admissible* if every element `a : L` equals the
supremum of all `b : L` that are `ε`-well inside `a` for some `ε > 0`. -/
@[expose] def IsAdmissibleDiameter (d : L → ENNReal) : Prop :=
  ∀ a : L, a = sSup {b : L | ∃ ε : ENNReal, 0 < ε ∧ DiamApprox d ε b a}

/-- Unfolding equation for `Order.IsAdmissibleDiameter`. -/
theorem isAdmissibleDiameter_def (d : L → ENNReal) :
    IsAdmissibleDiameter d =
      (∀ a : L, a = sSup {b : L | ∃ ε : ENNReal, 0 < ε ∧ DiamApprox d ε b a}) := rfl

/-- Unfolding characterization of `Order.IsAdmissibleDiameter`. -/
theorem isAdmissibleDiameter_iff {d : L → ENNReal} :
    IsAdmissibleDiameter d ↔
      ∀ a : L, a = sSup {b : L | ∃ ε : ENNReal, 0 < ε ∧ DiamApprox d ε b a} := Iff.rfl

/-- A map `d : L → ENNReal` on a frame `L` is a *metric diameter* if it is an admissible
pre-metric diameter. -/
@[expose] def IsMetricDiameter (d : L → ENNReal) : Prop :=
  IsPreMetricDiameter d ∧ IsAdmissibleDiameter d

/-- Unfolding equation for `Order.IsMetricDiameter`. -/
theorem isMetricDiameter_def (d : L → ENNReal) :
    IsMetricDiameter d = (IsPreMetricDiameter d ∧ IsAdmissibleDiameter d) := rfl

/-- Unfolding characterization of `Order.IsMetricDiameter`. -/
@[grind =]
theorem isMetricDiameter_iff {d : L → ENNReal} :
    IsMetricDiameter d ↔ IsPreMetricDiameter d ∧ IsAdmissibleDiameter d := Iff.rfl

end DiameterPredicates

section DiameterStructures

/-- A bundled pre-metric diameter on a frame `L`: a map `L → ENNReal` vanishing on `⊥`, monotone,
subadditive across intersecting binary joins, and admitting arbitrarily fine covers. -/
structure PreMetricDiameter (L : Type*) [Order.Frame L] where
  /-- Underlying extended-nonnegative-real diameter map. -/
  toFun : L → ENNReal
  /-- The bottom element has diameter `0`. -/
  map_bot' : toFun ⊥ = 0
  /-- Monotonicity of diameter with respect to the frame order. -/
  monotone' : Monotone toFun
  /-- Subadditivity of diameter on binary joins of intersecting elements. -/
  map_sup_le' : ∀ ⦃a b : L⦄, a ⊓ b ≠ ⊥ → toFun (a ⊔ b) ≤ toFun a + toFun b
  /-- Elements of diameter strictly less than `ε` cover `L` for every `ε > 0`. -/
  sSup_lt_eq_top' : ∀ ⦃ε : ENNReal⦄, 0 < ε → sSup {a : L | toFun a < ε} = ⊤

/-- A bundled metric diameter on a frame `L`: an admissible pre-metric diameter on `L`. -/
structure MetricDiameter (L : Type*) [Order.Frame L] extends PreMetricDiameter L where
  /-- Admissibility: every element is the supremum of elements `ε`-well inside it (`ε > 0`). -/
  admissible' : IsAdmissibleDiameter toFun

/-- A frame `L` is *metrizable* if it admits at least one metric diameter. -/
class IsMetrizableFrame (L : Type*) [Order.Frame L] : Prop where
  /-- Existence of a bundled metric diameter on `L`. -/
  nonempty_metricDiameter : Nonempty (MetricDiameter L)

end DiameterStructures

namespace PreMetricDiameter

section Basic

variable {L : Type*} [Order.Frame L]

/-- `FunLike` coercion from `Order.PreMetricDiameter L` to `L → ENNReal`. -/
instance instFunLike : FunLike (PreMetricDiameter L) L ENNReal where
  coe d := d.toFun
  coe_injective d₁ d₂ h := by cases d₁; cases d₂; congr

@[simp, grind =]
theorem coe_mk (f : L → ENNReal) (hbot hmono hsup htop) :
    ⇑(mk f hbot hmono hsup htop) = f := rfl

/-- Two pre-metric diameters on `L` are equal if they agree pointwise. -/
@[ext]
theorem ext {d₁ d₂ : PreMetricDiameter L} (h : ∀ a, d₁ a = d₂ a) : d₁ = d₂ :=
  DFunLike.ext d₁ d₂ h

/-- Every pre-metric diameter maps `⊥` to `0`. -/
@[simp, grind =]
theorem map_bot (d : PreMetricDiameter L) : d ⊥ = 0 := d.map_bot'

/-- Every pre-metric diameter is monotone. -/
theorem monotone (d : PreMetricDiameter L) : Monotone d := d.monotone'

/-- Pointwise monotonicity of a pre-metric diameter `d`. -/
@[gcongr]
theorem apply_mono (d : PreMetricDiameter L) {a b : L} (hab : a ≤ b) : d a ≤ d b :=
  d.monotone hab

/-- Bounded subadditivity `d (a ⊔ b) ≤ d a + d b` when `a ⊓ b ≠ ⊥`. -/
theorem map_sup_le (d : PreMetricDiameter L) {a b : L} (hab : a ⊓ b ≠ ⊥) :
    d (a ⊔ b) ≤ d a + d b :=
  d.map_sup_le' hab

/-- Elements of `d`-diameter strictly less than `ε` cover `L` whenever `0 < ε`. -/
theorem sSup_lt_eq_top (d : PreMetricDiameter L) {ε : ENNReal} (hε : 0 < ε) :
    sSup {a : L | d a < ε} = ⊤ :=
  d.sSup_lt_eq_top' hε

/-- Elements of `d`-diameter at most `ε` cover `L` whenever `0 < ε`. -/
theorem sSup_le_eq_top (d : PreMetricDiameter L) {ε : ENNReal} (hε : 0 < ε) :
    sSup {a : L | d a ≤ ε} = ⊤ :=
  top_unique ((d.sSup_lt_eq_top hε).symm.le.trans (sSup_le_sSup fun _ (ha : d _ < ε) ↦ ha.le))

/-- The coercion of `d : Order.PreMetricDiameter L` satisfies `Order.IsPreMetricDiameter`. -/
@[simp]
theorem isPreMetricDiameter (d : PreMetricDiameter L) : IsPreMetricDiameter d :=
  ⟨d.map_bot, d.monotone, fun _ _ hab ↦ d.map_sup_le hab, fun _ hε ↦ d.sSup_lt_eq_top hε⟩

end Basic

end PreMetricDiameter

namespace MetricDiameter

section Basic

variable {L : Type*} [Order.Frame L]

/-- `FunLike` coercion from `Order.MetricDiameter L` to `L → ENNReal`. -/
instance instFunLike : FunLike (MetricDiameter L) L ENNReal where
  coe d := d.toFun
  coe_injective d₁ d₂ h := by
    cases d₁ with | mk p₁ _ =>
    cases d₂ with | mk p₂ _ =>
      congr
      exact DFunLike.coe_injective h

/-- Coercing `d.toPreMetricDiameter` to a function agrees with coercing `d`. -/
@[simp, grind =]
theorem coe_toPreMetricDiameter (d : MetricDiameter L) : ⇑d.toPreMetricDiameter = ⇑d := rfl

@[simp, grind =]
theorem coe_mk (p : PreMetricDiameter L) (hadm : IsAdmissibleDiameter p) :
    ⇑(mk p hadm) = ⇑p := rfl

/-- Two metric diameters on `L` are equal if they agree pointwise. -/
@[ext]
theorem ext {d₁ d₂ : MetricDiameter L} (h : ∀ a, d₁ a = d₂ a) : d₁ = d₂ :=
  DFunLike.ext d₁ d₂ h

/-- Every metric diameter maps `⊥` to `0`. -/
@[simp, grind =]
theorem map_bot (d : MetricDiameter L) : d ⊥ = 0 := d.map_bot'

/-- Every metric diameter is monotone. -/
theorem monotone (d : MetricDiameter L) : Monotone d := d.monotone'

/-- Pointwise monotonicity of a metric diameter `d`. -/
@[gcongr]
theorem apply_mono (d : MetricDiameter L) {a b : L} (hab : a ≤ b) : d a ≤ d b :=
  d.monotone hab

/-- Bounded subadditivity `d (a ⊔ b) ≤ d a + d b` when `a ⊓ b ≠ ⊥`. -/
theorem map_sup_le (d : MetricDiameter L) {a b : L} (hab : a ⊓ b ≠ ⊥) :
    d (a ⊔ b) ≤ d a + d b :=
  d.map_sup_le' hab

/-- Elements of `d`-diameter strictly less than `ε` cover `L` whenever `0 < ε`. -/
theorem sSup_lt_eq_top (d : MetricDiameter L) {ε : ENNReal} (hε : 0 < ε) :
    sSup {a : L | d a < ε} = ⊤ :=
  d.sSup_lt_eq_top' hε

/-- Elements of `d`-diameter at most `ε` cover `L` whenever `0 < ε`. -/
theorem sSup_le_eq_top (d : MetricDiameter L) {ε : ENNReal} (hε : 0 < ε) :
    sSup {a : L | d a ≤ ε} = ⊤ :=
  d.toPreMetricDiameter.sSup_le_eq_top hε

/-- Every element `a : L` is the join of all `b : L` that are `ε`-well inside `a` (`ε > 0`). -/
theorem eq_sSup_diamApprox (d : MetricDiameter L) (a : L) :
    a = sSup {b : L | ∃ ε : ENNReal, 0 < ε ∧ DiamApprox d ε b a} :=
  d.admissible' a

/-- The coercion of `d : Order.MetricDiameter L` satisfies `Order.IsPreMetricDiameter`. -/
@[simp]
theorem isPreMetricDiameter (d : MetricDiameter L) : IsPreMetricDiameter d :=
  d.toPreMetricDiameter.isPreMetricDiameter

/-- The coercion of `d : Order.MetricDiameter L` satisfies `Order.IsAdmissibleDiameter`. -/
@[simp]
theorem isAdmissibleDiameter (d : MetricDiameter L) : IsAdmissibleDiameter d :=
  d.admissible'

/-- The coercion of `d : Order.MetricDiameter L` satisfies `Order.IsMetricDiameter`. -/
@[simp]
theorem isMetricDiameter (d : MetricDiameter L) : IsMetricDiameter d :=
  ⟨d.isPreMetricDiameter, d.isAdmissibleDiameter⟩

/-- Any bundled metric diameter `d : Order.MetricDiameter L` witnesses `Order.IsMetrizableFrame L`.
-/
theorem isMetrizableFrame (d : MetricDiameter L) : IsMetrizableFrame L := ⟨⟨d⟩⟩

end Basic

end MetricDiameter

section MetrizableAPI

variable {L : Type*} [Order.Frame L]

/-- Unfolding characterization of `Order.IsMetrizableFrame`. -/
@[grind =]
theorem isMetrizableFrame_iff : IsMetrizableFrame L ↔ Nonempty (MetricDiameter L) :=
  ⟨fun h ↦ h.nonempty_metricDiameter, fun h ↦ ⟨h⟩⟩

/-- Predicate characterization of `Order.IsMetrizableFrame` via `Order.IsMetricDiameter`. -/
theorem isMetrizableFrame_iff_exists_isMetricDiameter :
    IsMetrizableFrame L ↔ ∃ d : L → ENNReal, IsMetricDiameter d := by
  rw [isMetrizableFrame_iff]
  refine ⟨fun ⟨d⟩ ↦ ⟨d, d.isMetricDiameter⟩, ?_⟩
  rintro ⟨f, ⟨⟨hbot, hmono, hsup, htop⟩, hadm⟩⟩
  exact ⟨⟨⟨f, hbot, hmono, hsup, htop⟩, hadm⟩⟩

end MetrizableAPI

section RegularityAndReciprocals

variable {L : Type*} [Order.Frame L]

/-- For a pre-metric diameter `d` and `ε > 0`, `Order.DiamApprox d ε b a` implies
`Order.RatherBelow b a`. -/
theorem DiamApprox.ratherBelow_of_isPreMetricDiameter {d : L → ENNReal}
    (hd : IsPreMetricDiameter d) {ε : ENNReal} (hε : 0 < ε) {b a : L}
    (hba : DiamApprox d ε b a) : RatherBelow b a := by
  rw [ratherBelow_iff]
  refine top_unique ((hd.2.2.2 hε).symm.le.trans (sSup_le fun c hc ↦ ?_))
  by_cases hcb : c ⊓ b = ⊥
  · exact (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hcb)).trans le_sup_left
  · exact (hba hc hcb).trans le_sup_right

/-- For `d : Order.PreMetricDiameter L` and `ε > 0`, `Order.DiamApprox d ε b a` implies
`Order.RatherBelow b a`. -/
theorem PreMetricDiameter.ratherBelow_of_diamApprox (d : PreMetricDiameter L) {ε : ENNReal}
    (hε : 0 < ε) {b a : L} (hba : DiamApprox d ε b a) : RatherBelow b a :=
  hba.ratherBelow_of_isPreMetricDiameter d.isPreMetricDiameter hε

/-- For `d : Order.MetricDiameter L` and `ε > 0`, `Order.DiamApprox d ε b a` implies
`Order.RatherBelow b a`. -/
theorem MetricDiameter.ratherBelow_of_diamApprox (d : MetricDiameter L) {ε : ENNReal}
    (hε : 0 < ε) {b a : L} (hba : DiamApprox d ε b a) : RatherBelow b a :=
  d.toPreMetricDiameter.ratherBelow_of_diamApprox hε hba

/-- For `d : Order.PreMetricDiameter L` and `ε > 0`, `Order.DiamApprox d ε b a` implies
`bᶜᶜ ≤ a`. -/
theorem PreMetricDiameter.le_compl_compl_of_diamApprox (d : PreMetricDiameter L) {ε : ENNReal}
    (hε : 0 < ε) {b a : L} (hba : DiamApprox d ε b a) : bᶜᶜ ≤ a :=
  (d.ratherBelow_of_diamApprox hε hba).le_compl_compl

/-- For `d : Order.MetricDiameter L` and `ε > 0`, `Order.DiamApprox d ε b a` implies `bᶜᶜ ≤ a`. -/
theorem MetricDiameter.le_compl_compl_of_diamApprox (d : MetricDiameter L) {ε : ENNReal}
    (hε : 0 < ε) {b a : L} (hba : DiamApprox d ε b a) : bᶜᶜ ≤ a :=
  (d.ratherBelow_of_diamApprox hε hba).le_compl_compl

/-- For `d : Order.PreMetricDiameter L` and `ε > 0`, `Order.DiamApprox d ε b a` implies `b ≤ a`. -/
theorem PreMetricDiameter.le_of_diamApprox (d : PreMetricDiameter L) {ε : ENNReal}
    (hε : 0 < ε) {b a : L} (hba : DiamApprox d ε b a) : b ≤ a :=
  (d.ratherBelow_of_diamApprox hε hba).le

/-- For `d : Order.MetricDiameter L` and `ε > 0`, `Order.DiamApprox d ε b a` implies `b ≤ a`. -/
theorem MetricDiameter.le_of_diamApprox (d : MetricDiameter L) {ε : ENNReal}
    (hε : 0 < ε) {b a : L} (hba : DiamApprox d ε b a) : b ≤ a :=
  (d.ratherBelow_of_diamApprox hε hba).le

/-- Positive-radius metric approximations coincide with `1 / n` approximations over `n : ℕ+`. -/
theorem setOf_exists_pos_diamApprox_eq_pnat (d : L → ENNReal) (a : L) :
    {b : L | ∃ ε : ENNReal, 0 < ε ∧ DiamApprox d ε b a} =
      {b : L | ∃ n : ℕ+, DiamApprox d (1 / (n : ENNReal)) b a} := by
  ext b
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨ε, hε, hba⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hle : (1 / (n : ENNReal)) ≤ ε := by
      rw [one_div]
      refine (ENNReal.inv_le_inv.mpr ?_).trans hk.le
      exact Nat.cast_le.mpr (Nat.le_succ k)
    exact ⟨n, hba.mono hle le_rfl le_rfl⟩
  · rintro ⟨n, hba⟩
    exact ⟨1 / (n : ENNReal), ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top n), hba⟩

/-- In a metric frame `(L, d)`, every element `a : L` is the join of its `1 / n` metric
approximations over `n : ℕ+`. -/
theorem MetricDiameter.eq_sSup_pnat_diamApprox (d : MetricDiameter L) (a : L) :
    a = sSup {b : L | ∃ n : ℕ+, DiamApprox d (1 / (n : ENNReal)) b a} := by
  rw [← setOf_exists_pos_diamApprox_eq_pnat]
  exact d.eq_sSup_diamApprox a

/-- If `¬ a ≤ b` in a metric frame `(L, d)`, there exist `c : L` and `n : ℕ+` with `¬ c ≤ b` and
`Order.DiamApprox d (1 / n) c a`. -/
theorem MetricDiameter.exists_pnat_diamApprox_of_not_le (d : MetricDiameter L) {a b : L}
    (hab : ¬ a ≤ b) :
    ∃ (c : L) (n : ℕ+), ¬ c ≤ b ∧ DiamApprox d (1 / (n : ENNReal)) c a := by
  by_contra! h
  refine hab ?_
  rw [d.eq_sSup_pnat_diamApprox a]
  exact sSup_le fun c ⟨n, hca⟩ ↦ by_contra fun hcb ↦ h c n hcb hca

/-- Every metric diameter `d : Order.MetricDiameter L` makes `L` a regular frame. -/
theorem MetricDiameter.isRegularFrame (d : MetricDiameter L) : IsRegularFrame L where
  eq_sSup_ratherBelow a :=
    le_antisymm
      ((d.eq_sSup_diamApprox a).le.trans
        (sSup_le_sSup fun _ ⟨_, hε, hba⟩ ↦ d.ratherBelow_of_diamApprox hε hba))
      (sSup_le fun _ hba ↦ hba.le)

/-- Every metrizable frame is regular. -/
instance IsMetrizableFrame.toIsRegularFrame [IsMetrizableFrame L] : IsRegularFrame L :=
  let ⟨d⟩ := IsMetrizableFrame.nonempty_metricDiameter (L := L)
  d.isRegularFrame

end RegularityAndReciprocals

namespace PreMetricDiameter

section Quotient

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Pushforward (quotient) pre-metric diameter on `M` induced by `d : Order.PreMetricDiameter L`
along a surjective frame homomorphism `f : FrameHom L M`, sending
`y ↦ ⨅ x : {x : L // f x = y}, d x.1`. -/
@[expose] noncomputable def quotient (d : PreMetricDiameter L) (f : FrameHom L M)
    (hf : Function.Surjective f) : PreMetricDiameter M where
  toFun y := ⨅ x : {x : L // f x = y}, d x.val
  map_bot' :=
    nonpos_iff_eq_zero.mp
      ((iInf_le (fun x : {x : L // f x = ⊥} ↦ d x.val) ⟨⊥, by simp⟩).trans_eq d.map_bot)
  monotone' y₁ y₂ hy := by
    obtain ⟨x₁₀, hx₁₀⟩ := hf y₁
    refine le_iInf fun ⟨x₂, hx₂⟩ ↦ ?_
    refine (iInf_le (fun x : {x : L // f x = y₁} ↦ d x.val)
      ⟨x₁₀ ⊓ x₂, by rw [map_inf, hx₁₀, hx₂, inf_eq_left.mpr hy]⟩).trans ?_
    exact d.apply_mono inf_le_right
  map_sup_le' y₁ y₂ hy := by
    rw [← tsub_le_iff_left, le_iInf_iff]
    rintro ⟨x₂, rfl⟩
    rw [tsub_le_iff_left, ← tsub_le_iff_right, le_iInf_iff]
    rintro ⟨x₁, rfl⟩
    rw [tsub_le_iff_right]
    have hx : x₁ ⊓ x₂ ≠ ⊥ := fun hbot ↦ hy (by simp [← map_inf, hbot])
    exact (iInf_le (fun x : {x : L // f x = f x₁ ⊔ f x₂} ↦ d x.val)
      ⟨x₁ ⊔ x₂, map_sup f x₁ x₂⟩).trans (d.map_sup_le hx)
  sSup_lt_eq_top' ε hε := by
    have htop : sSup (f '' {a : L | d a < ε}) = ⊤ := by
      rw [← map_sSup f, d.sSup_lt_eq_top hε, map_top]
    refine top_unique (htop.symm.le.trans (sSup_le_sSup ?_))
    rintro _ ⟨a, ha, rfl⟩
    exact (iInf_le (fun x : {x : L // f x = f a} ↦ d x.val) ⟨a, rfl⟩).trans_lt ha

/-- Underlying function formula for `Order.PreMetricDiameter.quotient`. -/
theorem quotient_def (d : PreMetricDiameter L) (f : FrameHom L M) (hf : Function.Surjective f) :
    ⇑(d.quotient f hf) = fun y : M ↦ ⨅ x : {x : L // f x = y}, d x.val := rfl

@[simp, grind =]
theorem quotient_apply (d : PreMetricDiameter L) (f : FrameHom L M) (hf : Function.Surjective f)
    (y : M) : d.quotient f hf y = ⨅ x : {x : L // f x = y}, d x.val := rfl

end Quotient

end PreMetricDiameter

namespace MetricDiameter

section Quotient

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Pushforward (quotient) metric diameter on `M` induced by `d : Order.MetricDiameter L` along a
surjective frame homomorphism `f : FrameHom L M`, sending
`y ↦ ⨅ x : {x : L // f x = y}, d x.1`. -/
@[expose] noncomputable def quotient (d : MetricDiameter L) (f : FrameHom L M)
    (hf : Function.Surjective f) : MetricDiameter M where
  toPreMetricDiameter := d.toPreMetricDiameter.quotient f hf
  admissible' y := by
    refine le_antisymm ?_
      (sSup_le fun z ⟨ε, hε, hzy⟩ ↦ (d.toPreMetricDiameter.quotient f hf).le_of_diamApprox hε hzy)
    obtain ⟨a, rfl⟩ := hf y
    calc f a = f (sSup {b : L | ∃ ε : ENNReal, 0 < ε ∧ DiamApprox d ε b a}) :=
        congrArg f (d.eq_sSup_diamApprox a)
      _ = sSup (f '' {b : L | ∃ ε : ENNReal, 0 < ε ∧ DiamApprox d ε b a}) := map_sSup f _
      _ ≤ sSup {z : M | ∃ ε : ENNReal,
          0 < ε ∧ DiamApprox (d.toPreMetricDiameter.quotient f hf) ε z (f a)} := by
        refine sSup_le_sSup ?_
        rintro _ ⟨b, ⟨ε, hε, hba⟩, rfl⟩
        refine ⟨ε, hε, fun c hc hcb ↦ ?_⟩
        rw [PreMetricDiameter.quotient_apply, iInf_lt_iff] at hc
        obtain ⟨⟨x, rfl⟩, hx⟩ := hc
        have hxb : x ⊓ b ≠ ⊥ := fun hbot ↦ hcb (by simp [← map_inf, hbot])
        exact OrderHomClass.mono f (hba hx hxb)

/-- Underlying function formula for `Order.MetricDiameter.quotient`. -/
theorem quotient_def (d : MetricDiameter L) (f : FrameHom L M) (hf : Function.Surjective f) :
    ⇑(d.quotient f hf) = fun y : M ↦ ⨅ x : {x : L // f x = y}, d x.val := rfl

@[simp, grind =]
theorem toPreMetricDiameter_quotient (d : MetricDiameter L) (f : FrameHom L M)
    (hf : Function.Surjective f) :
    (d.quotient f hf).toPreMetricDiameter = d.toPreMetricDiameter.quotient f hf := rfl

@[simp, grind =]
theorem quotient_apply (d : MetricDiameter L) (f : FrameHom L M) (hf : Function.Surjective f)
    (y : M) : d.quotient f hf y = ⨅ x : {x : L // f x = y}, d x.val := rfl

end Quotient

end MetricDiameter

section DiscreteFamilies

variable {L : Type*} [Order.Frame L]

/-- An indexed family `f : ι → L` in a frame `L` is *discrete* if there exists a cover `C : Set L`
(`sSup C = ⊤`) such that each `c ∈ C` meets `f i` nontrivially for at most one index `i : ι`. -/
@[expose] def IsDiscreteFamily {ι : Sort*} (f : ι → L) : Prop :=
  ∃ C : Set L, sSup C = ⊤ ∧ ∀ c ∈ C, ∀ ⦃i j : ι⦄, c ⊓ f i ≠ ⊥ → c ⊓ f j ≠ ⊥ → i = j

/-- Unfolding equation for `Order.IsDiscreteFamily`. -/
theorem isDiscreteFamily_def {ι : Sort*} (f : ι → L) :
    IsDiscreteFamily f =
      (∃ C : Set L, sSup C = ⊤ ∧ ∀ c ∈ C, ∀ ⦃i j : ι⦄, c ⊓ f i ≠ ⊥ → c ⊓ f j ≠ ⊥ → i = j) := rfl

/-- Unfolding characterization of `Order.IsDiscreteFamily`. -/
theorem isDiscreteFamily_iff {ι : Sort*} {f : ι → L} :
    IsDiscreteFamily f ↔
      ∃ C : Set L, sSup C = ⊤ ∧ ∀ c ∈ C, ∀ ⦃i j : ι⦄, c ⊓ f i ≠ ⊥ → c ⊓ f j ≠ ⊥ → i = j :=
  Iff.rfl

/-- Distinct members of a discrete family in a frame are disjoint (`f i ⊓ f j = ⊥`). -/
theorem IsDiscreteFamily.inf_eq_bot {ι : Sort*} {f : ι → L} (hf : IsDiscreteFamily f) {i j : ι}
    (hij : i ≠ j) : f i ⊓ f j = ⊥ := by
  obtain ⟨C, hCtop, hC⟩ := hf
  calc f i ⊓ f j = ⊤ ⊓ (f i ⊓ f j) := (top_inf_eq _).symm
    _ = sSup C ⊓ (f i ⊓ f j) := by rw [hCtop]
    _ = ⨆ c ∈ C, c ⊓ (f i ⊓ f j) := sSup_inf_eq
    _ = ⊥ := iSup₂_eq_bot.mpr fun c hc ↦ by
      by_contra hne
      have hci : c ⊓ f i ≠ ⊥ :=
        fun hbot ↦ hne (le_bot_iff.mp ((inf_le_inf_left c inf_le_left).trans_eq hbot))
      have hcj : c ⊓ f j ≠ ⊥ :=
        fun hbot ↦ hne (le_bot_iff.mp ((inf_le_inf_left c inf_le_right).trans_eq hbot))
      exact hij (hC c hc hci hcj)

/-- Pointwise domination `∀ i, g i ≤ f i` preserves `Order.IsDiscreteFamily`. -/
theorem IsDiscreteFamily.mono {ι : Sort*} {f g : ι → L} (hf : IsDiscreteFamily f)
    (hfg : ∀ i, g i ≤ f i) : IsDiscreteFamily g := by
  obtain ⟨C, hCtop, hC⟩ := hf
  refine ⟨C, hCtop, fun c hc i j hi hj ↦ hC c hc ?_ ?_⟩
  · exact fun hbot ↦ hi (le_bot_iff.mp ((inf_le_inf_left c (hfg i)).trans_eq hbot))
  · exact fun hbot ↦ hj (le_bot_iff.mp ((inf_le_inf_left c (hfg j)).trans_eq hbot))

/-- For any discrete family `f : ι → L` in a frame `L` and any `b : L`, binary join with `b`
distributes over the arbitrary meet of pseudocomplements:
`b ⊔ (⨅ i, (f i)ᶜ) = ⨅ i, (b ⊔ (f i)ᶜ)`. -/
theorem IsDiscreteFamily.sup_iInf_compl {ι : Sort*} {f : ι → L} (hf : IsDiscreteFamily f)
    (b : L) : b ⊔ (⨅ i, (f i)ᶜ) = ⨅ i, (b ⊔ (f i)ᶜ) := by
  refine le_antisymm (le_iInf fun i ↦ sup_le_sup_left (iInf_le (fun j ↦ (f j)ᶜ) i) b) ?_
  obtain ⟨C, hCtop, hC⟩ := hf
  let w : L := ⨅ i, (b ⊔ (f i)ᶜ)
  calc w = ⊤ ⊓ w := (top_inf_eq w).symm
    _ = sSup C ⊓ w := by rw [hCtop]
    _ = ⨆ c ∈ C, c ⊓ w := sSup_inf_eq
    _ ≤ b ⊔ (⨅ i, (f i)ᶜ) := iSup₂_le fun c hc ↦ by
      by_cases hex : ∃ i₀ : ι, c ⊓ f i₀ ≠ ⊥
      · obtain ⟨i₀, hi₀⟩ := hex
        have hc_le_iInf : c ⊓ (f i₀)ᶜ ≤ ⨅ i, (f i)ᶜ := le_iInf fun i ↦ by
          by_cases hii₀ : i = i₀
          · subst hii₀; exact inf_le_right
          · have hbot : c ⊓ f i = ⊥ := by
              by_contra hne
              exact hii₀ (hC c hc hne hi₀)
            exact inf_le_left.trans (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot))
        calc c ⊓ w ≤ c ⊓ (b ⊔ (f i₀)ᶜ) := inf_le_inf_left c (iInf_le (fun i ↦ b ⊔ (f i)ᶜ) i₀)
          _ = (c ⊓ b) ⊔ (c ⊓ (f i₀)ᶜ) := inf_sup_left c b (f i₀)ᶜ
          _ ≤ b ⊔ (⨅ i, (f i)ᶜ) := sup_le_sup inf_le_right hc_le_iInf
      · push Not at hex
        have hc_le_iInf : c ≤ ⨅ i, (f i)ᶜ :=
          le_iInf fun i ↦ le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (hex i))
        exact inf_le_left.trans (hc_le_iInf.trans le_sup_right)

/-- In a pre-metric frame `(L, d)`, if there exists `ε > 0` such that every element of diameter at
most `ε` meets at most one member of `f`, then `f` is discrete. -/
theorem PreMetricDiameter.isDiscreteFamily_of_forall_le (d : PreMetricDiameter L) {ε : ENNReal}
    (hε : 0 < ε) {ι : Sort*} {f : ι → L}
    (h : ∀ x : L, d x ≤ ε → ∀ ⦃i j : ι⦄, x ⊓ f i ≠ ⊥ → x ⊓ f j ≠ ⊥ → i = j) :
    IsDiscreteFamily f :=
  ⟨{x : L | d x ≤ ε}, d.sSup_le_eq_top hε, h⟩

/-- In a metric frame `(L, d)`, if there exists `ε > 0` such that every element of diameter at most
`ε` meets at most one member of `f`, then `f` is discrete. -/
theorem MetricDiameter.isDiscreteFamily_of_forall_le (d : MetricDiameter L) {ε : ENNReal}
    (hε : 0 < ε) {ι : Sort*} {f : ι → L}
    (h : ∀ x : L, d x ≤ ε → ∀ ⦃i j : ι⦄, x ⊓ f i ≠ ⊥ → x ⊓ f j ≠ ⊥ → i = j) :
    IsDiscreteFamily f :=
  d.toPreMetricDiameter.isDiscreteFamily_of_forall_le hε h

end DiscreteFamilies

section FinThreeWitnesses

/-- The three-element linear frame `Fin 3` is not metrizable. -/
theorem not_isMetrizableFrame_fin_three : ¬ IsMetrizableFrame (Fin 3) :=
  fun h ↦ not_isRegularFrame_fin_three (@IsMetrizableFrame.toIsRegularFrame (Fin 3) _ h)

/-- On `Fin 3`, the identically zero map `fun _ ↦ 0` satisfies `Order.IsPreMetricDiameter`. -/
theorem isPreMetricDiameter_zero_fin_three :
    IsPreMetricDiameter (fun _ : Fin 3 ↦ (0 : ENNReal)) := by
  refine ⟨rfl, monotone_const, fun _ _ _ ↦ by simp, fun ε hε ↦ ?_⟩
  have huniv : {a : Fin 3 | (0 : ENNReal) < ε} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hε
  rw [huniv, sSup_univ]

/-- On `Fin 3`, `fun _ ↦ 0` is a pre-metric diameter that fails `Order.IsAdmissibleDiameter`,
separating `Order.PreMetricDiameter` from `Order.MetricDiameter`. -/
theorem not_isAdmissibleDiameter_zero_fin_three :
    ¬ IsAdmissibleDiameter (fun _ : Fin 3 ↦ (0 : ENNReal)) := by
  intro hadm
  obtain ⟨hbot, hmono, hsup, htop⟩ := isPreMetricDiameter_zero_fin_three
  exact not_isMetrizableFrame_fin_three ⟨⟨⟨fun _ ↦ 0, hbot, hmono, hsup, htop⟩, hadm⟩⟩

/-- On `Fin 3`, `fun _ ↦ 0` is not a metric diameter. -/
theorem not_isMetricDiameter_zero_fin_three :
    ¬ IsMetricDiameter (fun _ : Fin 3 ↦ (0 : ENNReal)) :=
  fun h ↦ not_isAdmissibleDiameter_zero_fin_three h.2

end FinThreeWitnesses

end Order

namespace FrameHom

section MetrizableQuotient

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Any surjective frame homomorphism `f : FrameHom L M` from a metrizable frame `L` makes the
codomain `M` a metrizable frame. -/
theorem isMetrizableFrame_of_surjective [Order.IsMetrizableFrame L] (f : FrameHom L M)
    (hf : Function.Surjective f) : Order.IsMetrizableFrame M :=
  let ⟨d⟩ := Order.IsMetrizableFrame.nonempty_metricDiameter (L := L)
  (d.quotient f hf).isMetrizableFrame

end MetrizableQuotient

end FrameHom

namespace Sublocale

section MetricSublocale

variable {L : Type*} [Order.Frame L]

/-- Induced pre-metric diameter on a sublocale `S : Sublocale L` obtained as the quotient of
`d : Order.PreMetricDiameter L` along `S.restrict : FrameHom L S`. -/
@[expose] noncomputable def preMetricDiameter (d : Order.PreMetricDiameter L) (S : Sublocale L) :
    Order.PreMetricDiameter S :=
  d.quotient S.restrict fun s ↦ ⟨s.val, S.restrict_of_mem s.property⟩

/-- Underlying function formula for `Sublocale.preMetricDiameter`. -/
theorem preMetricDiameter_def (d : Order.PreMetricDiameter L) (S : Sublocale L) :
    ⇑(preMetricDiameter d S) = fun s : S ↦ ⨅ x : {x : L // S.restrict x = s}, d x.val := rfl

@[simp, grind =]
theorem preMetricDiameter_apply (d : Order.PreMetricDiameter L) (S : Sublocale L) (s : S) :
    preMetricDiameter d S s = ⨅ x : {x : L // S.restrict x = s}, d x.val := rfl

/-- Induced metric diameter on a sublocale `S : Sublocale L` obtained as the quotient of
`d : Order.MetricDiameter L` along `S.restrict : FrameHom L S`. -/
@[expose] noncomputable def metricDiameter (d : Order.MetricDiameter L) (S : Sublocale L) :
    Order.MetricDiameter S :=
  d.quotient S.restrict fun s ↦ ⟨s.val, S.restrict_of_mem s.property⟩

/-- Underlying function formula for `Sublocale.metricDiameter`. -/
theorem metricDiameter_def (d : Order.MetricDiameter L) (S : Sublocale L) :
    ⇑(metricDiameter d S) = fun s : S ↦ ⨅ x : {x : L // S.restrict x = s}, d x.val := rfl

@[simp, grind =]
theorem toPreMetricDiameter_metricDiameter (d : Order.MetricDiameter L) (S : Sublocale L) :
    (metricDiameter d S).toPreMetricDiameter = preMetricDiameter d.toPreMetricDiameter S := rfl

@[simp, grind =]
theorem metricDiameter_apply (d : Order.MetricDiameter L) (S : Sublocale L) (s : S) :
    metricDiameter d S s = ⨅ x : {x : L // S.restrict x = s}, d x.val := rfl

/-- Every sublocale `S : Sublocale L` of a metrizable frame `L` is metrizable. -/
instance instIsMetrizableFrame [Order.IsMetrizableFrame L] (S : Sublocale L) :
    Order.IsMetrizableFrame S :=
  S.restrict.isMetrizableFrame_of_surjective fun s ↦ ⟨s.val, S.restrict_of_mem s.property⟩

end MetricSublocale

end Sublocale

namespace TopologicalSpace.Opens

section EMetricDiameter

/-- The canonical pre-metric diameter on `TopologicalSpace.Opens X` for any pseudo-extended-metric
space `X`, sending each open subset `U` to its extended diameter `Metric.ediam (U : Set X)`. -/
@[expose] noncomputable def emetricPreMetricDiameter (X : Type*) [PseudoEMetricSpace X] :
    Order.PreMetricDiameter (Opens X) where
  toFun U := Metric.ediam (U : Set X)
  map_bot' := Metric.ediam_empty
  monotone' _ _ hUV := Metric.ediam_mono hUV
  map_sup_le' U V hUV :=
    Metric.ediam_union_le (Set.ne_empty_iff_nonempty.mp fun h ↦ hUV (SetLike.coe_set_eq.mp h))
  sSup_lt_eq_top' ε hε := by
    let δ : ENNReal := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    have hδ_ne_top : δ ≠ ⊤ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
    have hδ_half_lt : δ / 2 < ε :=
      (ENNReal.half_lt_self hδ_pos.ne' hδ_ne_top).trans_le (min_le_left ε 1)
    let r : ENNReal := (δ / 2) / 2
    have hr_pos : 0 < r := ENNReal.half_pos (ENNReal.half_pos hδ_pos.ne').ne'
    have h2r_lt : 2 * r < ε := by
      rw [two_mul, ENNReal.add_halves]
      exact hδ_half_lt
    refine eq_top_iff.mpr fun x _ ↦ ?_
    let B : Opens X := ⟨Metric.eball x r, Metric.isOpen_eball⟩
    exact mem_sSup.mpr ⟨B, Metric.ediam_eball_le.trans_lt h2r_lt, Metric.mem_eball_self hr_pos⟩

/-- Underlying function formula for `TopologicalSpace.Opens.emetricPreMetricDiameter`. -/
theorem emetricPreMetricDiameter_def (X : Type*) [PseudoEMetricSpace X] :
    ⇑(emetricPreMetricDiameter X) = fun U : Opens X ↦ Metric.ediam (U : Set X) := rfl

@[simp, grind =]
theorem emetricPreMetricDiameter_apply {X : Type*} [PseudoEMetricSpace X] (U : Opens X) :
    emetricPreMetricDiameter X U = Metric.ediam (U : Set X) := rfl

/-- The canonical metric diameter on `TopologicalSpace.Opens X` for any pseudo-extended-metric
space `X`, sending each open subset `U` to its extended diameter `Metric.ediam (U : Set X)`. -/
@[expose] noncomputable def emetricMetricDiameter (X : Type*) [PseudoEMetricSpace X] :
    Order.MetricDiameter (Opens X) where
  toPreMetricDiameter := emetricPreMetricDiameter X
  admissible' U := by
    refine le_antisymm (fun x hxU ↦ ?_)
      (sSup_le fun V ⟨ε, hε, hVU⟩ ↦ (emetricPreMetricDiameter X).le_of_diamApprox hε hVU)
    obtain ⟨δ, hδ, hball⟩ := EMetric.isOpen_iff.mp U.isOpen x hxU
    let r : ENNReal := δ / 2
    have hr : 0 < r := ENNReal.half_pos hδ.ne'
    let V : Opens X := ⟨Metric.eball x r, Metric.isOpen_eball⟩
    refine mem_sSup.mpr ⟨V, ⟨r, hr, fun C hC hCV z hzC ↦ ?_⟩, Metric.mem_eball_self hr⟩
    have hne : ((C : Set X) ∩ (V : Set X)).Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun h ↦ hCV (SetLike.coe_set_eq.mp h)
    obtain ⟨y, hyC, hyV⟩ := hne
    apply hball
    rw [Metric.mem_eball]
    calc edist z x ≤ edist z y + edist y x := edist_triangle z y x
      _ < r + r := ENNReal.add_lt_add
        ((Metric.edist_le_ediam_of_mem hzC hyC).trans_lt hC)
        (Metric.mem_eball.mp hyV)
      _ = δ := ENNReal.add_halves δ

/-- Underlying function formula for `TopologicalSpace.Opens.emetricMetricDiameter`. -/
theorem emetricMetricDiameter_def (X : Type*) [PseudoEMetricSpace X] :
    ⇑(emetricMetricDiameter X) = fun U : Opens X ↦ Metric.ediam (U : Set X) := rfl

@[simp, grind =]
theorem toPreMetricDiameter_emetricMetricDiameter (X : Type*) [PseudoEMetricSpace X] :
    (emetricMetricDiameter X).toPreMetricDiameter = emetricPreMetricDiameter X := rfl

@[simp, grind =]
theorem emetricMetricDiameter_apply {X : Type*} [PseudoEMetricSpace X] (U : Opens X) :
    emetricMetricDiameter X U = Metric.ediam (U : Set X) := rfl

/-- For every pseudo-extended-metric space `X`, `TopologicalSpace.Opens X` is a metrizable frame. -/
instance instIsMetrizableFrame {X : Type*} [PseudoEMetricSpace X] :
    Order.IsMetrizableFrame (Opens X) :=
  (emetricMetricDiameter X).isMetrizableFrame

end EMetricDiameter

section RealWitnesses

/-- The metrizable open-set frame `TopologicalSpace.Opens ℝ` is nontrivial. -/
theorem nontrivial_real : Nontrivial (Opens ℝ) :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have h0 : (0 : ℝ) ∈ (⊥ : Opens ℝ) := h ▸ mem_top (0 : ℝ)
    exact h0⟩⟩

/-- The top sublocale of `TopologicalSpace.Opens ℝ` is not Boolean. -/
theorem not_isBoolean_top_real : ¬ (⊤ : Sublocale (Opens ℝ)).IsBoolean := by
  intro hB
  have hd : (⊤ : Sublocale (Opens ℝ)).IsDense :=
    Sublocale.isDense_iff.mpr (Sublocale.mem_top ⊥)
  have heq : (⊤ : Sublocale (Opens ℝ)) = Sublocale.booleanization :=
    Sublocale.isDense_and_isBoolean_iff.mp ⟨hd, hB⟩
  let U : Opens ℝ := ⟨({(0 : ℝ)} : Set ℝ)ᶜ, isOpen_compl_singleton⟩
  have hU_mem : U ∈ (Sublocale.booleanization : Sublocale (Opens ℝ)) :=
    heq ▸ Sublocale.mem_top U
  have hU_reg : Uᶜᶜ = U := Sublocale.mem_booleanization_iff.mp hU_mem
  have hUc : Uᶜ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Uᶜ.isOpen.mem_nhds hx)
    have hsub : ∀ y ∈ Metric.ball x ε, y = (0 : ℝ) := fun y hy ↦ by
      by_contra hy0
      have hyU : y ∈ U := hy0
      have hy_bot : y ∈ (U ⊓ Uᶜ : Opens ℝ) := ⟨hyU, hball hy⟩
      rw [inf_compl_eq_bot] at hy_bot
      exact hy_bot
    have hx0 : x = 0 := hsub x (Metric.mem_ball_self hε)
    have hx_half : x + ε / 2 = 0 := hsub (x + ε / 2) <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    linarith
  rw [hUc, compl_bot] at hU_reg
  have h0U : (0 : ℝ) ∈ U := hU_reg ▸ mem_top (0 : ℝ)
  exact h0U (Set.mem_singleton (0 : ℝ))

/-- The open interval `U = (0, 1)` in `TopologicalSpace.Opens ℝ` satisfies `Uᶜ ⊔ Uᶜᶜ ≠ ⊤`
(since `0 ∉ Uᶜ ⊔ Uᶜᶜ`), showing that `Opens ℝ` is not extremally disconnected. -/
theorem exists_compl_sup_compl_compl_ne_top_real :
    ∃ U : Opens ℝ, Uᶜ ⊔ Uᶜᶜ ≠ ⊤ := by
  let U : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  refine ⟨U, fun htop ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ (Uᶜ ⊔ Uᶜᶜ : Opens ℝ) := htop ▸ mem_top (0 : ℝ)
  rcases h0 with h0c | h0cc
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Uᶜ.isOpen.mem_nhds h0c)
    let y : ℝ := min (ε / 2) (1 / 2)
    have hy_pos : 0 < y := lt_min (half_pos hε) (by norm_num)
    have hy_lt_one : y < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hy_ball : y ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hy_bot : y ∈ (U ⊓ Uᶜ : Opens ℝ) := ⟨⟨hy_pos, hy_lt_one⟩, hball hy_ball⟩
    rw [inf_compl_eq_bot] at hy_bot
    exact hy_bot
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Uᶜᶜ.isOpen.mem_nhds h0cc)
    let V : Opens ℝ := ⟨Set.Iio (0 : ℝ), isOpen_Iio⟩
    have hVU : V ⊓ U = ⊥ := by
      ext z
      simp only [coe_inf, coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzV hzU
      exact absurd hzV (not_lt_of_ge hzU.1.le)
    have hV_le : V ≤ Uᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (inf_comm V U ▸ hVU))
    have hm_ball : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hm_V : -(ε / 2) ∈ V := neg_lt_zero.mpr (half_pos hε)
    have hm_bot : -(ε / 2) ∈ (Uᶜ ⊓ Uᶜᶜ : Opens ℝ) := ⟨hV_le hm_V, hball hm_ball⟩
    rw [inf_compl_eq_bot] at hm_bot
    exact hm_bot

/-- The countable family of nonempty open intervals `n ↦ (n, n + 1/2)` in
`TopologicalSpace.Opens ℝ` is discrete. -/
theorem exists_nonempty_isDiscreteFamily_real :
    ∃ f : ℕ → Opens ℝ, (∀ n, f n ≠ ⊥) ∧ Order.IsDiscreteFamily f := by
  let f : ℕ → Opens ℝ := fun n ↦ ⟨Set.Ioo (n : ℝ) ((n : ℝ) + 1 / 2), isOpen_Ioo⟩
  refine ⟨f, fun n hn ↦ ?_, ?_⟩
  · have hmem : (n : ℝ) + 1 / 4 ∈ (⊥ : Opens ℝ) := by
      rw [← hn]
      exact ⟨by linarith, by linarith⟩
    exact hmem
  · refine (emetricMetricDiameter ℝ).isDiscreteFamily_of_forall_le
      (ε := (1 / 4 : ENNReal)) (by norm_num) fun W hW i j hWi hWj ↦ ?_
    have hne_i : ((W : Set ℝ) ∩ (f i : Set ℝ)).Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun h ↦ hWi (SetLike.coe_set_eq.mp h)
    have hne_j : ((W : Set ℝ) ∩ (f j : Set ℝ)).Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun h ↦ hWj (SetLike.coe_set_eq.mp h)
    obtain ⟨u, huW, hui⟩ := hne_i
    obtain ⟨v, hvW, hvj⟩ := hne_j
    by_contra hij
    have hdist : (1 / 2 : ℝ) < |u - v| := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hij_cast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_sub_comm, abs_of_pos (by linarith [hui.2, hvj.1])]
        linarith [hui.2, hvj.1]
      · have hji_cast : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith [hvj.2, hui.1])]
        linarith [hvj.2, hui.1]
    have hedist_le : edist u v ≤ (1 / 4 : ENNReal) :=
      (Metric.edist_le_ediam_of_mem huW hvW).trans hW
    rw [edist_dist, Real.dist_eq] at hedist_le
    have hlt_edist : (1 / 4 : ENNReal) < ENNReal.ofReal |u - v| := by
      have hquarter : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [hquarter]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
    exact (hedist_le.trans_lt hlt_edist).false

end RealWitnesses

end TopologicalSpace.Opens
