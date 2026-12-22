/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Renyi.Salicru
public import Mathlib.Order.Filter.Extr

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Statistical Functionals: Consistency, Elicitability, Identifiability, and Unimodality

Foundational theory of scoring functions, strict consistency, elicitability, strict identification
functions, identifiability, Osband's convex-level-sets principle, unimodality, and strict
unimodality on real-valued probability densities built over `InformationTheory.IsProbDensity` and
Mathlib's `MeasureTheory` and `IsLocalMax`.

## Main definitions

- `PaperLib.Statistics.IsConsistent`, `PaperLib.Statistics.IsStrictlyConsistent`,
  `PaperLib.Statistics.IsExactStrictlyConsistent`, `PaperLib.Statistics.IsElicitable`,
  `PaperLib.Statistics.IsExactElicitable`: point-forecast consistency, strict consistency,
  exact argmin strict consistency, and elicitability of set-valued functionals relative to
  density classes.
- `PaperLib.Statistics.IsStrictlyIdentifiable`, `PaperLib.Statistics.IsIdentifiable`:
  strict identification (moment) functions and identifiability.
- `PaperLib.Statistics.modeSet`, `PaperLib.Statistics.IsUnimodal`,
  `PaperLib.Statistics.IsStrictlyUnimodal`, `PaperLib.Statistics.uniqueLocalMax`:
  the set of global maximizers (mode), Khintchine unimodality, and strict unimodality
  (`∃! m, IsLocalMax f m`).

## Main results

- `PaperLib.Statistics.isExactStrictlyConsistent_iff_of_nonempty`,
  `PaperLib.Statistics.IsStrictlyConsistent.inter_eq_of_mix`,
  `PaperLib.Statistics.IsExactStrictlyConsistent.levelSet_convex_subset`,
  `PaperLib.Statistics.IsStrictlyIdentifiable.levelSet_convex_subset`:
  equivalence of strict consistency and exact argmin strict consistency on nonempty-valued
  functionals, Osband's convex-level-sets theorems, and subclass anti-monotonicity.
- `PaperLib.Statistics.isStrictlyUnimodal_iff_strictMono_strictAnti`,
  `PaperLib.Statistics.pos_of_isProbDensity_continuous_isStrictlyUnimodal`,
  `PaperLib.Statistics.modeSet_eq_singleton_uniqueLocalMax`,
  `PaperLib.Statistics.isUnimodal_of_isProbDensity_continuous_isStrictlyUnimodal`:
  structural equivalence for continuous strictly unimodal probability densities on `ℝ`, positivity
  everywhere, singleton mode identification, and concrete unimodal/non-strictly-unimodal witnesses.

## References

- T. Gneiting, *Making and Evaluating Point Forecasts*, J. Amer. Statist. Assoc. 106 (2011),
  746–762, doi:10.1198/jasa.2011.r10138.
- T. Fissler and J. F. Ziegel, *Higher order elicitability and Osband's principle*,
  Ann. Statist. 44 (2016), no. 4, 1680–1707, doi:10.1214/16-aos1439.
* Claudio Heinrich-Mertsching, Tobias Fissler, *Is the mode elicitable relative to unimodal
  distributions?*, arXiv:2109.00464 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped Topology

namespace PaperLib.Statistics

/-! ### Scoring functions, strict consistency, elicitability, and identifiability -/

section ElicitabilityDefs

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {F' F'' : Set (α → ℝ)} {T T' : (α → ℝ) → Set β} {s v : β × α → ℝ}

/-- A jointly measurable scoring function `s : β × α → ℝ` is **`F'`-consistent** for a
set-valued functional `T : (α → ℝ) → Set β` with respect to `μ` if `y ↦ s (x, y) * f y` is
`μ`-integrable for all `f ∈ F'` and `x : β`, and every optimal report `t ∈ T f` achieves minimal
expected score `∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ`.

Note that quantifying over `t ∈ T f` makes the optimality inequality vacuous at any `f ∈ F'`
with `T f = ∅`; this definition is intended for functionals whose values on `F'` are nonempty. -/
def IsConsistent (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β)
    (s : β × α → ℝ) : Prop :=
  Measurable s ∧
    ∀ f ∈ F', ∀ x : β, Integrable (fun y ↦ s (x, y) * f y) μ ∧
      ∀ t ∈ T f, ∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ

theorem isConsistent_def (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β)
    (s : β × α → ℝ) :
    IsConsistent μ F' T s ↔
      Measurable s ∧
        ∀ f ∈ F', ∀ x : β, Integrable (fun y ↦ s (x, y) * f y) μ ∧
          ∀ t ∈ T f, ∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ :=
  Iff.rfl

theorem isConsistent_iff :
    IsConsistent μ F' T s ↔
      Measurable s ∧
        ∀ f ∈ F', ∀ x : β, Integrable (fun y ↦ s (x, y) * f y) μ ∧
          ∀ t ∈ T f, ∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ :=
  Iff.rfl

/-- A jointly measurable scoring function `s : β × α → ℝ` is **strictly `F'`-consistent** for `T`
with respect to `μ` if it is `F'`-consistent and attaining the minimal expected score forces
`x ∈ T f`.

Because the optimality condition quantifies over `t ∈ T f`, it is vacuously satisfied at any
`f ∈ F'` with `T f = ∅`. For the exact argmin characterization `t ∈ T f ↔ ∀ x, E_f[s(t, ·)] ≤
E_f[s(x, ·)]` without empty-value degeneracy, see `IsExactStrictlyConsistent`. -/
def IsStrictlyConsistent (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β)
    (s : β × α → ℝ) : Prop :=
  Measurable s ∧
    ∀ f ∈ F', ∀ x : β, Integrable (fun y ↦ s (x, y) * f y) μ ∧
      ∀ t ∈ T f,
        ∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ ∧
          (∫ y, s (x, y) * f y ∂μ = ∫ y, s (t, y) * f y ∂μ → x ∈ T f)

theorem isStrictlyConsistent_def (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β)
    (s : β × α → ℝ) :
    IsStrictlyConsistent μ F' T s ↔
      Measurable s ∧
        ∀ f ∈ F', ∀ x : β, Integrable (fun y ↦ s (x, y) * f y) μ ∧
          ∀ t ∈ T f,
            ∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ ∧
              (∫ y, s (x, y) * f y ∂μ = ∫ y, s (t, y) * f y ∂μ → x ∈ T f) :=
  Iff.rfl

theorem isStrictlyConsistent_iff :
    IsStrictlyConsistent μ F' T s ↔
      Measurable s ∧
        ∀ f ∈ F', ∀ x : β, Integrable (fun y ↦ s (x, y) * f y) μ ∧
          ∀ t ∈ T f,
            ∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ ∧
              (∫ y, s (x, y) * f y ∂μ = ∫ y, s (t, y) * f y ∂μ → x ∈ T f) :=
  Iff.rfl

theorem IsStrictlyConsistent.measurable (hs : IsStrictlyConsistent μ F' T s) : Measurable s :=
  hs.1

theorem IsStrictlyConsistent.isConsistent (hs : IsStrictlyConsistent μ F' T s) :
    IsConsistent μ F' T s :=
  ⟨hs.1, fun f hf x ↦ ⟨(hs.2 f hf x).1, fun t ht ↦ ((hs.2 f hf x).2 t ht).1⟩⟩

theorem IsStrictlyConsistent.integrable (hs : IsStrictlyConsistent μ F' T s) {f : α → ℝ}
    (hf : f ∈ F') (x : β) : Integrable (fun y ↦ s (x, y) * f y) μ :=
  (hs.2 f hf x).1

theorem IsStrictlyConsistent.expectedScore_le (hs : IsStrictlyConsistent μ F' T s) {f : α → ℝ}
    (hf : f ∈ F') {t : β} (ht : t ∈ T f) (x : β) :
    ∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ :=
  ((hs.2 f hf x).2 t ht).1

theorem IsStrictlyConsistent.expectedScore_lt (hs : IsStrictlyConsistent μ F' T s) {f : α → ℝ}
    (hf : f ∈ F') {t x : β} (ht : t ∈ T f) (hx : x ∉ T f) :
    ∫ y, s (t, y) * f y ∂μ < ∫ y, s (x, y) * f y ∂μ := by
  refine lt_of_le_of_ne (hs.expectedScore_le hf ht x) fun h_eq ↦ ?_
  exact hx (((hs.2 f hf x).2 t ht).2 h_eq.symm)

theorem IsStrictlyConsistent.mono (hs : IsStrictlyConsistent μ F'' T s) (hsub : F' ⊆ F'') :
    IsStrictlyConsistent μ F' T s :=
  ⟨hs.1, fun f hf ↦ hs.2 f (hsub hf)⟩

theorem IsStrictlyConsistent.congr_functional (hs : IsStrictlyConsistent μ F' T s)
    (hT : ∀ f ∈ F', T f = T' f) : IsStrictlyConsistent μ F' T' s := by
  refine ⟨hs.1, fun f hf x ↦ ⟨hs.integrable hf x, fun t ht ↦ ?_⟩⟩
  have htf : t ∈ T f := (hT f hf).symm ▸ ht
  have h := (hs.2 f hf x).2 t htf
  exact ⟨h.1, fun h_eq ↦ (hT f hf) ▸ h.2 h_eq⟩

/-- A functional `T : (α → ℝ) → Set β` is **elicitable** relative to `F'` with respect to `μ`
if it admits a strictly `F'`-consistent scoring function. -/
def IsElicitable (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β) : Prop :=
  ∃ s : β × α → ℝ, IsStrictlyConsistent μ F' T s

theorem isElicitable_def (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β) :
    IsElicitable μ F' T ↔ ∃ s : β × α → ℝ, IsStrictlyConsistent μ F' T s :=
  Iff.rfl

theorem isElicitable_iff :
    IsElicitable μ F' T ↔ ∃ s : β × α → ℝ, IsStrictlyConsistent μ F' T s :=
  Iff.rfl

theorem IsElicitable.anti (hT : IsElicitable μ F'' T) (hsub : F' ⊆ F'') :
    IsElicitable μ F' T :=
  let ⟨s, hs⟩ := hT
  ⟨s, hs.mono hsub⟩

theorem not_isElicitable_of_subset (hsub : F' ⊆ F'') (hnot : ¬ IsElicitable μ F' T) :
    ¬ IsElicitable μ F'' T :=
  fun h ↦ hnot (h.anti hsub)

theorem IsElicitable.congr_functional (h : IsElicitable μ F' T) (hT : ∀ f ∈ F', T f = T' f) :
    IsElicitable μ F' T' :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.congr_functional hT⟩

/-- A jointly measurable scoring function `s : β × α → ℝ` is **exact strictly `F'`-consistent**
for `T` with respect to `μ` if for every `f ∈ F'`, `y ↦ s (x, y) * f y` is `μ`-integrable for
all `x : β`, and `T f` is precisely the set of minimizers of the expected score
`x ↦ ∫ y, s (x, y) * f y ∂μ`.

Unlike `IsStrictlyConsistent`, which holds vacuously on any `f ∈ F'` with `T f = ∅`, this exact
argmin characterization forbids empty-value degeneracies and agrees with `IsStrictlyConsistent`
whenever `(T f).Nonempty` for all `f ∈ F'` (see `isExactStrictlyConsistent_iff_of_nonempty`). -/
def IsExactStrictlyConsistent (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β)
    (s : β × α → ℝ) : Prop :=
  Measurable s ∧
    ∀ f ∈ F', (∀ x : β, Integrable (fun y ↦ s (x, y) * f y) μ) ∧
      ∀ t : β, t ∈ T f ↔ ∀ x : β, ∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ

theorem IsExactStrictlyConsistent.measurable (hs : IsExactStrictlyConsistent μ F' T s) :
    Measurable s :=
  hs.1

theorem IsExactStrictlyConsistent.integrable (hs : IsExactStrictlyConsistent μ F' T s)
    {f : α → ℝ} (hf : f ∈ F') (x : β) : Integrable (fun y ↦ s (x, y) * f y) μ :=
  (hs.2 f hf).1 x

theorem IsExactStrictlyConsistent.mem_iff (hs : IsExactStrictlyConsistent μ F' T s) {f : α → ℝ}
    (hf : f ∈ F') (t : β) :
    t ∈ T f ↔ ∀ x : β, ∫ y, s (t, y) * f y ∂μ ≤ ∫ y, s (x, y) * f y ∂μ :=
  (hs.2 f hf).2 t

theorem IsExactStrictlyConsistent.isStrictlyConsistent
    (hs : IsExactStrictlyConsistent μ F' T s) : IsStrictlyConsistent μ F' T s := by
  refine ⟨hs.1, fun f hf x ↦ ⟨hs.integrable hf x, fun t ht ↦ ?_⟩⟩
  refine ⟨(hs.mem_iff hf t).1 ht x, fun h_eq ↦ (hs.mem_iff hf x).2 fun z ↦ ?_⟩
  rw [h_eq]
  exact (hs.mem_iff hf t).1 ht z

/-- Whenever `T f` is nonempty for every `f ∈ F'`, exact strict consistency coincides with
`IsStrictlyConsistent`. -/
theorem isExactStrictlyConsistent_iff_of_nonempty (hne : ∀ f ∈ F', (T f).Nonempty) :
    IsExactStrictlyConsistent μ F' T s ↔ IsStrictlyConsistent μ F' T s := by
  refine ⟨IsExactStrictlyConsistent.isStrictlyConsistent, fun hs ↦ ?_⟩
  refine ⟨hs.1, fun f hf ↦ ⟨hs.integrable hf, fun t ↦
    ⟨fun ht x ↦ hs.expectedScore_le hf ht x, fun hmin ↦ ?_⟩⟩⟩
  obtain ⟨u, hu⟩ := hne f hf
  have h_eq : ∫ y, s (t, y) * f y ∂μ = ∫ y, s (u, y) * f y ∂μ :=
    le_antisymm (hmin u) (hs.expectedScore_le hf hu t)
  exact ((hs.2 f hf t).2 u hu).2 h_eq

theorem IsExactStrictlyConsistent.mono (hs : IsExactStrictlyConsistent μ F'' T s)
    (hsub : F' ⊆ F'') : IsExactStrictlyConsistent μ F' T s :=
  ⟨hs.1, fun f hf ↦ hs.2 f (hsub hf)⟩

theorem IsExactStrictlyConsistent.congr_functional (hs : IsExactStrictlyConsistent μ F' T s)
    (hT : ∀ f ∈ F', T f = T' f) : IsExactStrictlyConsistent μ F' T' s :=
  ⟨hs.1, fun f hf ↦ ⟨hs.integrable hf, fun t ↦ by rw [← hT f hf]; exact hs.mem_iff hf t⟩⟩

/-- A functional `T : (α → ℝ) → Set β` is **exact elicitable** relative to `F'` with respect to
`μ` if it admits an exact strictly `F'`-consistent scoring function. -/
def IsExactElicitable (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β) : Prop :=
  ∃ s : β × α → ℝ, IsExactStrictlyConsistent μ F' T s

theorem IsExactElicitable.isElicitable (hT : IsExactElicitable μ F' T) :
    IsElicitable μ F' T :=
  let ⟨s, hs⟩ := hT
  ⟨s, hs.isStrictlyConsistent⟩

theorem isExactElicitable_iff_of_nonempty (hne : ∀ f ∈ F', (T f).Nonempty) :
    IsExactElicitable μ F' T ↔ IsElicitable μ F' T :=
  exists_congr fun _ ↦ isExactStrictlyConsistent_iff_of_nonempty hne

theorem IsExactElicitable.anti (hT : IsExactElicitable μ F'' T) (hsub : F' ⊆ F'') :
    IsExactElicitable μ F' T :=
  let ⟨s, hs⟩ := hT
  ⟨s, hs.mono hsub⟩

theorem IsExactElicitable.congr_functional (h : IsExactElicitable μ F' T)
    (hT : ∀ f ∈ F', T f = T' f) : IsExactElicitable μ F' T' :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.congr_functional hT⟩

/-- A jointly measurable function `v : β × α → ℝ` is a **strict `F'`-identification function**
for `T` with respect to `μ` if `y ↦ v (x, y) * f y` is `μ`-integrable for all `f ∈ F'` and
`x : β`, and `∫ y, v (x, y) * f y ∂μ = 0 ↔ x ∈ T f`. -/
def IsStrictlyIdentifiable (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β)
    (v : β × α → ℝ) : Prop :=
  Measurable v ∧
    ∀ f ∈ F', ∀ x : β,
      Integrable (fun y ↦ v (x, y) * f y) μ ∧ (∫ y, v (x, y) * f y ∂μ = 0 ↔ x ∈ T f)

theorem isStrictlyIdentifiable_def (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β)
    (v : β × α → ℝ) :
    IsStrictlyIdentifiable μ F' T v ↔
      Measurable v ∧
        ∀ f ∈ F', ∀ x : β,
          Integrable (fun y ↦ v (x, y) * f y) μ ∧ (∫ y, v (x, y) * f y ∂μ = 0 ↔ x ∈ T f) :=
  Iff.rfl

theorem isStrictlyIdentifiable_iff :
    IsStrictlyIdentifiable μ F' T v ↔
      Measurable v ∧
        ∀ f ∈ F', ∀ x : β,
          Integrable (fun y ↦ v (x, y) * f y) μ ∧ (∫ y, v (x, y) * f y ∂μ = 0 ↔ x ∈ T f) :=
  Iff.rfl

theorem IsStrictlyIdentifiable.measurable (hv : IsStrictlyIdentifiable μ F' T v) : Measurable v :=
  hv.1

theorem IsStrictlyIdentifiable.integrable (hv : IsStrictlyIdentifiable μ F' T v) {f : α → ℝ}
    (hf : f ∈ F') (x : β) : Integrable (fun y ↦ v (x, y) * f y) μ :=
  (hv.2 f hf x).1

theorem IsStrictlyIdentifiable.integral_eq_zero_iff (hv : IsStrictlyIdentifiable μ F' T v)
    {f : α → ℝ} (hf : f ∈ F') (x : β) :
    ∫ y, v (x, y) * f y ∂μ = 0 ↔ x ∈ T f :=
  (hv.2 f hf x).2

theorem IsStrictlyIdentifiable.mono (hv : IsStrictlyIdentifiable μ F'' T v) (hsub : F' ⊆ F'') :
    IsStrictlyIdentifiable μ F' T v :=
  ⟨hv.1, fun f hf ↦ hv.2 f (hsub hf)⟩

theorem IsStrictlyIdentifiable.congr_functional (hv : IsStrictlyIdentifiable μ F' T v)
    (hT : ∀ f ∈ F', T f = T' f) : IsStrictlyIdentifiable μ F' T' v :=
  ⟨hv.1, fun f hf x ↦ ⟨hv.integrable hf x, (hv.integral_eq_zero_iff hf x).trans
    (by rw [hT f hf])⟩⟩

/-- A functional `T : (α → ℝ) → Set β` is **identifiable** relative to `F'` with respect to `μ`
if it admits a strict `F'`-identification function. -/
def IsIdentifiable (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β) : Prop :=
  ∃ v : β × α → ℝ, IsStrictlyIdentifiable μ F' T v

theorem isIdentifiable_def (μ : Measure α) (F' : Set (α → ℝ)) (T : (α → ℝ) → Set β) :
    IsIdentifiable μ F' T ↔ ∃ v : β × α → ℝ, IsStrictlyIdentifiable μ F' T v :=
  Iff.rfl

theorem isIdentifiable_iff :
    IsIdentifiable μ F' T ↔ ∃ v : β × α → ℝ, IsStrictlyIdentifiable μ F' T v :=
  Iff.rfl

theorem IsIdentifiable.anti (hT : IsIdentifiable μ F'' T) (hsub : F' ⊆ F'') :
    IsIdentifiable μ F' T :=
  let ⟨v, hv⟩ := hT
  ⟨v, hv.mono hsub⟩

theorem not_isIdentifiable_of_subset (hsub : F' ⊆ F'') (hnot : ¬ IsIdentifiable μ F' T) :
    ¬ IsIdentifiable μ F'' T :=
  fun h ↦ hnot (h.anti hsub)

theorem IsIdentifiable.congr_functional (h : IsIdentifiable μ F' T) (hT : ∀ f ∈ F', T f = T' f) :
    IsIdentifiable μ F' T' :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.congr_functional hT⟩

private lemma integral_mix_eq (g : α → ℝ) {f₁ f₂ : α → ℝ} (c : ℝ)
    (h₁ : Integrable (fun y ↦ g y * f₁ y) μ) (h₂ : Integrable (fun y ↦ g y * f₂ y) μ) :
    ∫ y, g y * (c * f₁ y + (1 - c) * f₂ y) ∂μ =
      c * ∫ y, g y * f₁ y ∂μ + (1 - c) * ∫ y, g y * f₂ y ∂μ := by
  have hfun : (fun y ↦ g y * (c * f₁ y + (1 - c) * f₂ y)) =
      fun y ↦ c * (g y * f₁ y) + (1 - c) * (g y * f₂ y) := by
    ext y; ring
  rw [hfun, integral_add (h₁.const_mul c) (h₂.const_mul (1 - c)),
    integral_const_mul, integral_const_mul]

/-- **Osband's convex-level-sets property (identifiability)**: if `v` strictly identifies `T` on
`F'` and `f₁, f₂, c * f₁ + (1 - c) * f₂ ∈ F'`, then `T f₁ ∩ T f₂ ⊆ T (c * f₁ + (1 - c) * f₂)`. -/
theorem IsStrictlyIdentifiable.levelSet_convex_subset (hv : IsStrictlyIdentifiable μ F' T v)
    {f₁ f₂ : α → ℝ} {c : ℝ} (hf₁ : f₁ ∈ F') (hf₂ : f₂ ∈ F')
    (hmix : (fun y ↦ c * f₁ y + (1 - c) * f₂ y) ∈ F') :
    T f₁ ∩ T f₂ ⊆ T (fun y ↦ c * f₁ y + (1 - c) * f₂ y) := by
  intro t ⟨ht₁, ht₂⟩
  rw [← hv.integral_eq_zero_iff hmix t,
    integral_mix_eq _ c (hv.integrable hf₁ t) (hv.integrable hf₂ t),
    (hv.integral_eq_zero_iff hf₁ t).2 ht₁, (hv.integral_eq_zero_iff hf₂ t).2 ht₂]
  ring

/-- **Osband's convex-level-sets property (elicitability)**: for `0 ≤ c ≤ 1` and a strictly
`F'`-consistent score `s`, if `f₁, f₂` and the convex mixture `f_mix := c * f₁ + (1 - c) * f₂` lie
in `F'` and `T f_mix` is nonempty, then `T f₁ ∩ T f₂ ⊆ T f_mix`. -/
theorem IsStrictlyConsistent.levelSet_convex_subset (hs : IsStrictlyConsistent μ F' T s)
    {f₁ f₂ : α → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hf₁ : f₁ ∈ F') (hf₂ : f₂ ∈ F')
    (hmix : (fun y ↦ c * f₁ y + (1 - c) * f₂ y) ∈ F')
    (hmix_ne : (T (fun y ↦ c * f₁ y + (1 - c) * f₂ y)).Nonempty) :
    T f₁ ∩ T f₂ ⊆ T (fun y ↦ c * f₁ y + (1 - c) * f₂ y) := by
  intro t ⟨ht₁, ht₂⟩
  obtain ⟨u, hu⟩ := hmix_ne
  have hle : ∫ y, s (t, y) * (c * f₁ y + (1 - c) * f₂ y) ∂μ ≤
      ∫ y, s (u, y) * (c * f₁ y + (1 - c) * f₂ y) ∂μ := by
    rw [integral_mix_eq _ c (hs.integrable hf₁ t) (hs.integrable hf₂ t),
      integral_mix_eq _ c (hs.integrable hf₁ u) (hs.integrable hf₂ u)]
    refine add_le_add (mul_le_mul_of_nonneg_left (hs.expectedScore_le hf₁ ht₁ u) hc0)
      (mul_le_mul_of_nonneg_left (hs.expectedScore_le hf₂ ht₂ u) (sub_nonneg.mpr hc1))
  have hge : ∫ y, s (u, y) * (c * f₁ y + (1 - c) * f₂ y) ∂μ ≤
      ∫ y, s (t, y) * (c * f₁ y + (1 - c) * f₂ y) ∂μ :=
    hs.expectedScore_le hmix hu t
  exact ((hs.2 _ hmix t).2 u hu).2 (le_antisymm hle hge)

/-- **Osband's exact intersection identity**: under the hypotheses of
`IsStrictlyConsistent.levelSet_convex_subset` with `0 < c < 1` and `(T f₁ ∩ T f₂).Nonempty`,
`T (c * f₁ + (1 - c) * f₂) = T f₁ ∩ T f₂`. -/
theorem IsStrictlyConsistent.inter_eq_of_mix (hs : IsStrictlyConsistent μ F' T s)
    {f₁ f₂ : α → ℝ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hf₁ : f₁ ∈ F') (hf₂ : f₂ ∈ F')
    (hmix : (fun y ↦ c * f₁ y + (1 - c) * f₂ y) ∈ F')
    (hinter_ne : (T f₁ ∩ T f₂).Nonempty)
    (hmix_ne : (T (fun y ↦ c * f₁ y + (1 - c) * f₂ y)).Nonempty) :
    T (fun y ↦ c * f₁ y + (1 - c) * f₂ y) = T f₁ ∩ T f₂ := by
  refine Subset.antisymm (fun u hu ↦ ?_)
    (hs.levelSet_convex_subset hc0.le hc1.le hf₁ hf₂ hmix hmix_ne)
  obtain ⟨t, ht₁, ht₂⟩ := hinter_ne
  have h1 : ∫ y, s (t, y) * f₁ y ∂μ ≤ ∫ y, s (u, y) * f₁ y ∂μ := hs.expectedScore_le hf₁ ht₁ u
  have h2 : ∫ y, s (t, y) * f₂ y ∂μ ≤ ∫ y, s (u, y) * f₂ y ∂μ := hs.expectedScore_le hf₂ ht₂ u
  have hmix_le : ∫ y, s (u, y) * (c * f₁ y + (1 - c) * f₂ y) ∂μ ≤
      ∫ y, s (t, y) * (c * f₁ y + (1 - c) * f₂ y) ∂μ :=
    hs.expectedScore_le hmix hu t
  rw [integral_mix_eq _ c (hs.integrable hf₁ u) (hs.integrable hf₂ u),
    integral_mix_eq _ c (hs.integrable hf₁ t) (hs.integrable hf₂ t)] at hmix_le
  have h1_eq : ∫ y, s (u, y) * f₁ y ∂μ = ∫ y, s (t, y) * f₁ y ∂μ := by
    have hdiff : 0 ≤ (1 - c) * ∫ y, s (u, y) * f₂ y ∂μ -
        (1 - c) * ∫ y, s (t, y) * f₂ y ∂μ := by
      rw [← mul_sub]
      exact mul_nonneg (sub_pos.mpr hc1).le (sub_nonneg.mpr h2)
    have hmul : c * ∫ y, s (u, y) * f₁ y ∂μ ≤ c * ∫ y, s (t, y) * f₁ y ∂μ := by linarith
    exact le_antisymm (le_of_mul_le_mul_left hmul hc0) h1
  have h2_eq : ∫ y, s (u, y) * f₂ y ∂μ = ∫ y, s (t, y) * f₂ y ∂μ := by
    have hc_eq : c * ∫ y, s (u, y) * f₁ y ∂μ = c * ∫ y, s (t, y) * f₁ y ∂μ := by
      rw [h1_eq]
    have hmul : (1 - c) * ∫ y, s (u, y) * f₂ y ∂μ ≤ (1 - c) * ∫ y, s (t, y) * f₂ y ∂μ := by
      linarith
    exact le_antisymm (le_of_mul_le_mul_left hmul (sub_pos.mpr hc1)) h2
  exact ⟨((hs.2 f₁ hf₁ u).2 t ht₁).2 h1_eq, ((hs.2 f₂ hf₂ u).2 t ht₂).2 h2_eq⟩

/-- **Osband's convex-level-sets property (exact strict consistency)**: for `0 ≤ c ≤ 1` and an
exact strictly `F'`-consistent score `s`, if `f₁, f₂` and the convex mixture
`f_mix := c * f₁ + (1 - c) * f₂` lie in `F'`, then `T f₁ ∩ T f₂ ⊆ T f_mix` without requiring
`(T f_mix).Nonempty`. -/
theorem IsExactStrictlyConsistent.levelSet_convex_subset
    (hs : IsExactStrictlyConsistent μ F' T s) {f₁ f₂ : α → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hf₁ : f₁ ∈ F') (hf₂ : f₂ ∈ F') (hmix : (fun y ↦ c * f₁ y + (1 - c) * f₂ y) ∈ F') :
    T f₁ ∩ T f₂ ⊆ T (fun y ↦ c * f₁ y + (1 - c) * f₂ y) := by
  intro t ⟨ht₁, ht₂⟩
  refine (hs.mem_iff hmix t).2 fun x ↦ ?_
  rw [integral_mix_eq _ c (hs.integrable hf₁ t) (hs.integrable hf₂ t),
    integral_mix_eq _ c (hs.integrable hf₁ x) (hs.integrable hf₂ x)]
  exact add_le_add (mul_le_mul_of_nonneg_left ((hs.mem_iff hf₁ t).1 ht₁ x) hc0)
    (mul_le_mul_of_nonneg_left ((hs.mem_iff hf₂ t).1 ht₂ x) (sub_nonneg.mpr hc1))

/-- **Osband's exact intersection identity (exact strict consistency)**: for `0 < c < 1` and an
exact strictly `F'`-consistent score `s`, if `f₁, f₂, f_mix ∈ F'` and `(T f₁ ∩ T f₂).Nonempty`,
then `T f_mix = T f₁ ∩ T f₂`. -/
theorem IsExactStrictlyConsistent.inter_eq_of_mix (hs : IsExactStrictlyConsistent μ F' T s)
    {f₁ f₂ : α → ℝ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hf₁ : f₁ ∈ F') (hf₂ : f₂ ∈ F')
    (hmix : (fun y ↦ c * f₁ y + (1 - c) * f₂ y) ∈ F')
    (hinter_ne : (T f₁ ∩ T f₂).Nonempty) :
    T (fun y ↦ c * f₁ y + (1 - c) * f₂ y) = T f₁ ∩ T f₂ := by
  have hmix_ne : (T (fun y ↦ c * f₁ y + (1 - c) * f₂ y)).Nonempty :=
    let ⟨t, ht⟩ := hinter_ne
    ⟨t, hs.levelSet_convex_subset hc0.le hc1.le hf₁ hf₂ hmix ht⟩
  exact hs.isStrictlyConsistent.inter_eq_of_mix hc0 hc1 hf₁ hf₂ hmix hinter_ne hmix_ne

end ElicitabilityDefs

/-! ### Modes, unimodality, and strict unimodality on `ℝ` -/

section Unimodality

variable {α : Type*} {f : α → ℝ}

/-- The **mode set** of a real-valued density `f : α → ℝ`: the set of all global maximizers
`{x | ∀ y, f y ≤ f x}`. -/
@[expose] def modeSet (f : α → ℝ) : Set α :=
  {x : α | ∀ y : α, f y ≤ f x}

theorem modeSet_def (f : α → ℝ) : modeSet f = {x : α | ∀ y : α, f y ≤ f x} := rfl

theorem mem_modeSet_iff {x : α} : x ∈ modeSet f ↔ ∀ y : α, f y ≤ f x := Iff.rfl

theorem modeSet_const_mul {c : ℝ} (hc : 0 < c) (f : α → ℝ) :
    modeSet (fun x ↦ c * f x) = modeSet f := by
  ext x
  simp [mem_modeSet_iff, mul_le_mul_iff_right₀ hc]

theorem modeSet_div_const {c : ℝ} (hc : 0 < c) (f : α → ℝ) :
    modeSet (fun x ↦ f x / c) = modeSet f := by
  ext x
  simp [mem_modeSet_iff, div_le_div_iff_of_pos_right hc]

end Unimodality

section RealUnimodality

variable {f : ℝ → ℝ}

/-- Khintchine **unimodality**: a function `f : ℝ → ℝ` is unimodal if there exists `m : ℝ` such
that `f` is nondecreasing on `(-∞, m]` and nonincreasing on `[m, +∞)`. -/
def IsUnimodal (f : ℝ → ℝ) : Prop :=
  ∃ m : ℝ, MonotoneOn f (Iic m) ∧ AntitoneOn f (Ici m)

theorem isUnimodal_def (f : ℝ → ℝ) :
    IsUnimodal f ↔ ∃ m : ℝ, MonotoneOn f (Iic m) ∧ AntitoneOn f (Ici m) :=
  Iff.rfl

theorem isUnimodal_iff :
    IsUnimodal f ↔ ∃ m : ℝ, MonotoneOn f (Iic m) ∧ AntitoneOn f (Ici m) :=
  Iff.rfl

theorem IsUnimodal.const_mul (hf : IsUnimodal f) {c : ℝ} (hc : 0 ≤ c) :
    IsUnimodal (fun x ↦ c * f x) :=
  let ⟨m, hmono, hanti⟩ := hf
  ⟨m, fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hmono hx hy hxy) hc,
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hanti hx hy hxy) hc⟩

theorem IsUnimodal.div_const (hf : IsUnimodal f) {c : ℝ} (hc : 0 ≤ c) :
    IsUnimodal (fun x ↦ f x / c) := by
  have h : (fun x ↦ f x / c) = fun x ↦ c⁻¹ * f x := by ext x; simp [div_eq_inv_mul]
  rw [h]
  exact hf.const_mul (inv_nonneg.mpr hc)

/-- **Strict unimodality**: a function `f : ℝ → ℝ` is strictly unimodal if it has a unique local
maximum (`∃! m : ℝ, IsLocalMax f m`).

Note that for continuous nonnegative functions on `ℝ`, every point of any open interval on which
`f` vanishes is a local maximum; consequently, this definition excludes compactly supported
continuous probability densities (see `pos_of_isProbDensity_continuous_isStrictlyUnimodal`). -/
def IsStrictlyUnimodal (f : ℝ → ℝ) : Prop :=
  ∃! m : ℝ, IsLocalMax f m

theorem isStrictlyUnimodal_def (f : ℝ → ℝ) :
    IsStrictlyUnimodal f ↔ ∃! m : ℝ, IsLocalMax f m :=
  Iff.rfl

theorem isStrictlyUnimodal_iff : IsStrictlyUnimodal f ↔ ∃! m : ℝ, IsLocalMax f m := Iff.rfl

private lemma isLocalMax_const_mul_iff {c : ℝ} (hc : 0 < c) (x : ℝ) :
    IsLocalMax (fun y ↦ c * f y) x ↔ IsLocalMax f x := by
  simp only [IsLocalMax, IsMaxFilter, mul_le_mul_iff_right₀ hc]

theorem IsStrictlyUnimodal.const_mul (hf : IsStrictlyUnimodal f) {c : ℝ} (hc : 0 < c) :
    IsStrictlyUnimodal (fun x ↦ c * f x) := by
  simpa [IsStrictlyUnimodal, isLocalMax_const_mul_iff hc] using hf

theorem IsStrictlyUnimodal.div_const (hf : IsStrictlyUnimodal f) {c : ℝ} (hc : 0 < c) :
    IsStrictlyUnimodal (fun x ↦ f x / c) := by
  have h : (fun x ↦ f x / c) = fun x ↦ c⁻¹ * f x := by ext x; simp [div_eq_inv_mul]
  rw [h]
  exact hf.const_mul (inv_pos.mpr hc)

/-- The unique local maximizer of a strictly unimodal function `f : ℝ → ℝ`. -/
noncomputable def uniqueLocalMax (f : ℝ → ℝ) (hf : IsStrictlyUnimodal f) : ℝ :=
  Classical.choose hf

theorem isLocalMax_uniqueLocalMax (hf : IsStrictlyUnimodal f) :
    IsLocalMax f (uniqueLocalMax f hf) :=
  (Classical.choose_spec hf).1

theorem eq_uniqueLocalMax_of_isLocalMax (hf : IsStrictlyUnimodal f) {x : ℝ}
    (hx : IsLocalMax f x) : x = uniqueLocalMax f hf :=
  (Classical.choose_spec hf).2 x hx

theorem isLocalMax_iff_eq_uniqueLocalMax (hf : IsStrictlyUnimodal f) (x : ℝ) :
    IsLocalMax f x ↔ x = uniqueLocalMax f hf :=
  ⟨eq_uniqueLocalMax_of_isLocalMax hf, fun h ↦ h ▸ isLocalMax_uniqueLocalMax hf⟩

theorem uniqueLocalMax_const_mul (hf : IsStrictlyUnimodal f) {c : ℝ} (hc : 0 < c) :
    uniqueLocalMax (fun x ↦ c * f x) (hf.const_mul hc) = uniqueLocalMax f hf := by
  refine eq_uniqueLocalMax_of_isLocalMax hf ?_
  rw [← isLocalMax_const_mul_iff hc]
  exact isLocalMax_uniqueLocalMax (hf.const_mul hc)

/-- Every continuous probability density with respect to Lebesgue measure on `ℝ` is nonnegative
everywhere. -/
theorem isProbDensity_continuous_nonneg (hf : IsProbDensity volume f) (hc : Continuous f)
    (y : ℝ) : 0 ≤ f y := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {x : ℝ | f x < 0} := isOpen_Iio.preimage hc
  have hpos : 0 < volume {x : ℝ | f x < 0} := hopen.measure_pos volume ⟨y, hlt⟩
  have hzero : volume {x : ℝ | ¬ 0 ≤ f x} = 0 := ae_iff.mp hf.ae_nonneg
  have heq : {x : ℝ | f x < 0} = {x : ℝ | ¬ 0 ≤ f x} := by ext x; simp
  exact hpos.ne' (heq ▸ hzero)

private lemma exists_lt_of_isProbDensity_pos {f : ℝ → ℝ} (hf : IsProbDensity volume f)
    {a : ℝ} (ha : 0 < f a) : ∃ A < a, f A < f a := by
  by_contra h_all
  push Not at h_all
  let N : ℝ := 2 / f a
  have hN : 0 < N := div_pos zero_lt_two ha
  have hle : ∫ _ in Ioo (a - N) a, f a ∂volume ≤ ∫ x in Ioo (a - N) a, f x ∂volume := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      hf.integrable.integrableOn measurableSet_Ioo fun x hx ↦ h_all x hx.2
  have hle_univ : ∫ x in Ioo (a - N) a, f x ∂volume ≤ ∫ x, f x ∂volume :=
    setIntegral_le_integral hf.integrable hf.ae_nonneg
  have hconst : ∫ _ in Ioo (a - N) a, f a ∂volume = 2 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
    simp only [sub_sub_cancel, N]
    field_simp
  linarith [hf.integral_eq_one]

/-- On a continuous probability density `f` with a unique local maximum `m = uniqueLocalMax f hf`,
`f` is strictly increasing on `(-∞, m]`. -/
theorem strictMonoOn_Iic_uniqueLocalMax (hf_prob : IsProbDensity volume f)
    (hf_cont : Continuous f) (hf_su : IsStrictlyUnimodal f) :
    StrictMonoOn f (Iic (uniqueLocalMax f hf_su)) := by
  intro a _ b hb hab
  by_contra hba
  push Not at hba
  have hf_nn : ∀ y, 0 ≤ f y := isProbDensity_continuous_nonneg hf_prob hf_cont
  by_cases ha0 : f a = 0
  · have hb0 : f b = 0 := le_antisymm (hba.trans_eq ha0) (hf_nn b)
    obtain ⟨c, hc_mem, hc_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hf_cont.continuousOn
    by_cases hc0 : f c = 0
    · let d : ℝ := (a + b) / 2
      have had : a < d := by dsimp [d]; linarith
      have hdb : d < b := by dsimp [d]; linarith
      have hd0 : f d = 0 :=
        le_antisymm ((hc_max ⟨had.le, hdb.le⟩).trans_eq hc0) (hf_nn d)
      have hd_lmax : IsLocalMax f d :=
        eventually_of_mem (Ioo_mem_nhds had hdb) fun y hy ↦
          (hc_max (Ioo_subset_Icc_self hy)).trans_eq (hc0.trans hd0.symm)
      have hdm := eq_uniqueLocalMax_of_isLocalMax hf_su hd_lmax
      linarith [mem_Iic.mp hb]
    · have hc_pos : 0 < f c := lt_of_le_of_ne (hf_nn c) (Ne.symm hc0)
      have hca : a < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by simp [← h, ha0] at hc_pos
      have hcb : c < b := lt_of_le_of_ne hc_mem.2 fun h ↦ by simp [h, hb0] at hc_pos
      have hc_lmax : IsLocalMax f c :=
        eventually_of_mem (Ioo_mem_nhds hca hcb) fun y hy ↦ hc_max (Ioo_subset_Icc_self hy)
      have hcm := eq_uniqueLocalMax_of_isLocalMax hf_su hc_lmax
      linarith [mem_Iic.mp hb]
  · have ha_pos : 0 < f a := lt_of_le_of_ne (hf_nn a) (Ne.symm ha0)
    obtain ⟨A, hAa, hAf⟩ := exists_lt_of_isProbDensity_pos hf_prob ha_pos
    obtain ⟨c, hc_mem, hc_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, hAa.le, hab.le⟩ hf_cont.continuousOn
    have hca : c ≠ A := by
      intro h
      have hle : f a ≤ f c := hc_max ⟨hAa.le, hab.le⟩
      subst h
      linarith
    have hcA : A < c := lt_of_le_of_ne hc_mem.1 hca.symm
    by_cases hbc : f b < f c
    · have hcb : c < b := lt_of_le_of_ne hc_mem.2 fun h ↦ by subst h; linarith
      have hc_lmax : IsLocalMax f c :=
        eventually_of_mem (Ioo_mem_nhds hcA hcb) fun y hy ↦ hc_max (Ioo_subset_Icc_self hy)
      have hcm := eq_uniqueLocalMax_of_isLocalMax hf_su hc_lmax
      linarith [mem_Iic.mp hb]
    · push Not at hbc
      have hfa_eq : f a = f c := le_antisymm (hc_max ⟨hAa.le, hab.le⟩) (hbc.trans hba)
      have ha_lmax : IsLocalMax f a :=
        eventually_of_mem (Ioo_mem_nhds hAa hab) fun y hy ↦
          (hc_max (Ioo_subset_Icc_self hy)).trans_eq hfa_eq.symm
      have ham := eq_uniqueLocalMax_of_isLocalMax hf_su ha_lmax
      linarith [mem_Iic.mp hb]

private lemma isProbDensity_comp_neg (hf : IsProbDensity volume f) :
    IsProbDensity volume (fun x ↦ f (-x)) := by
  have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume : Measure ℝ) = volume := by
    simpa [neg_one_mul] using Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume : Measure ℝ) volume :=
    ⟨measurable_neg, hmap⟩
  refine isProbDensity_iff.2
    ⟨hf.aemeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving, ?_, ?_, ?_⟩
  · exact hmp.quasiMeasurePreserving.ae hf.ae_nonneg
  · exact (hmp.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding).2 hf.integrable
  · rw [hmp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding f, hf.integral_eq_one]

private lemma isLocalMax_comp_neg_iff (x : ℝ) :
    IsLocalMax (fun z ↦ f (-z)) x ↔ IsLocalMax f (-x) := by
  simp only [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
  refine ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, fun y hy ↦ ?_⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨r, hr, fun y hy ↦ ?_⟩⟩
  · have hy' : dist (-y) x < r := by
      rw [Real.dist_eq, show -y - x = -(y - -x) by ring, abs_neg, ← Real.dist_eq]
      exact hy
    simpa [neg_neg] using h hy'
  · have hy' : dist (-y) (-x) < r := by
      rw [Real.dist_eq, show -y - -x = -(y - x) by ring, abs_neg, ← Real.dist_eq]
      exact hy
    exact h hy'

private lemma isStrictlyUnimodal_comp_neg (hf : IsStrictlyUnimodal f) :
    IsStrictlyUnimodal (fun x ↦ f (-x)) := by
  refine ⟨-uniqueLocalMax f hf, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [isLocalMax_comp_neg_iff, neg_neg]
    exact isLocalMax_uniqueLocalMax hf
  · dsimp only at hy
    rw [isLocalMax_comp_neg_iff] at hy
    rw [← neg_neg y, eq_uniqueLocalMax_of_isLocalMax hf hy]

/-- On a continuous probability density `f` with a unique local maximum `m = uniqueLocalMax f hf`,
`f` is strictly decreasing on `[m, +∞)`. -/
theorem strictAntiOn_Ici_uniqueLocalMax (hf_prob : IsProbDensity volume f)
    (hf_cont : Continuous f) (hf_su : IsStrictlyUnimodal f) :
    StrictAntiOn f (Ici (uniqueLocalMax f hf_su)) := by
  have hg_prob := isProbDensity_comp_neg hf_prob
  have hg_cont : Continuous (fun x ↦ f (-x)) := hf_cont.comp continuous_neg
  have hg_su := isStrictlyUnimodal_comp_neg hf_su
  have hm_neg : uniqueLocalMax (fun x ↦ f (-x)) hg_su = -uniqueLocalMax f hf_su := by
    refine (eq_uniqueLocalMax_of_isLocalMax hg_su ?_).symm
    rw [isLocalMax_comp_neg_iff, neg_neg]
    exact isLocalMax_uniqueLocalMax hf_su
  have hmono := strictMonoOn_Iic_uniqueLocalMax hg_prob hg_cont hg_su
  rw [hm_neg] at hmono
  intro a ha b hb hab
  simpa using hmono (mem_Iic.mpr (neg_le_neg (mem_Ici.mp hb)))
    (mem_Iic.mpr (neg_le_neg (mem_Ici.mp ha))) (neg_lt_neg hab)

/-- Any function strictly increasing on `(-∞, m]` and strictly decreasing on `[m, +∞)` is
strictly unimodal with unique local maximum `m`. -/
theorem isStrictlyUnimodal_of_strictMonoOn_strictAntiOn {m : ℝ}
    (hmono : StrictMonoOn f (Iic m)) (hanti : StrictAntiOn f (Ici m)) :
    IsStrictlyUnimodal f := by
  refine ⟨m, ?_, fun x hx ↦ ?_⟩
  · refine Eventually.of_forall fun y ↦ ?_
    rcases le_total y m with hy | hy
    · exact hmono.monotoneOn hy (mem_Iic.mpr le_rfl) hy
    · exact hanti.antitoneOn (mem_Ici.mpr le_rfl) hy hy
  · by_contra hne
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let y : ℝ := min m (x + r / 2)
      have hxy : x < y := lt_min hlt (by linarith)
      have hym : y ≤ m := min_le_left _ _
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
        linarith [min_le_right m (x + r / 2)]
      exact (hmono (mem_Iic.mpr hlt.le) (mem_Iic.mpr hym) hxy).not_ge (hsub hy_ball)
    · let y : ℝ := max m (x - r / 2)
      have hyx : y < x := max_lt hgt (by linarith)
      have hmy : m ≤ y := le_max_left _ _
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)]
        linarith [le_max_right m (x - r / 2)]
      exact (hanti (mem_Ici.mpr hmy) (mem_Ici.mpr hgt.le) hyx).not_ge (hsub hy_ball)

/-- Characterization of strict unimodality on continuous Lebesgue probability densities:
`f` has a unique local maximum if and only if there exists `m` such that `f` is strictly
increasing on `(-∞, m]` and strictly decreasing on `[m, +∞)`. -/
theorem isStrictlyUnimodal_iff_strictMono_strictAnti (hf_prob : IsProbDensity volume f)
    (hf_cont : Continuous f) :
    IsStrictlyUnimodal f ↔ ∃ m : ℝ, StrictMonoOn f (Iic m) ∧ StrictAntiOn f (Ici m) := by
  constructor
  · intro hf_su
    exact ⟨uniqueLocalMax f hf_su,
      strictMonoOn_Iic_uniqueLocalMax hf_prob hf_cont hf_su,
      strictAntiOn_Ici_uniqueLocalMax hf_prob hf_cont hf_su⟩
  · rintro ⟨m, hmono, hanti⟩
    exact isStrictlyUnimodal_of_strictMonoOn_strictAntiOn hmono hanti

/-- Every continuous strictly unimodal probability density on `ℝ` is strictly positive
everywhere. -/
theorem pos_of_isProbDensity_continuous_isStrictlyUnimodal (hf_prob : IsProbDensity volume f)
    (hf_cont : Continuous f) (hf_su : IsStrictlyUnimodal f) (y : ℝ) : 0 < f y := by
  have hf_nn := isProbDensity_continuous_nonneg hf_prob hf_cont
  have hmono := strictMonoOn_Iic_uniqueLocalMax hf_prob hf_cont hf_su
  have hanti := strictAntiOn_Ici_uniqueLocalMax hf_prob hf_cont hf_su
  let m := uniqueLocalMax f hf_su
  rcases lt_trichotomy y m with hy | rfl | hy
  · exact (hf_nn (y - 1)).trans_lt (hmono (mem_Iic.mpr (by linarith)) (mem_Iic.mpr hy.le)
      (by linarith))
  · exact (hf_nn (m - 1)).trans_lt (hmono (mem_Iic.mpr (by linarith)) (mem_Iic.mpr le_rfl)
      (by linarith))
  · exact (hf_nn (y + 1)).trans_lt (hanti (mem_Ici.mpr hy.le) (mem_Ici.mpr (by linarith))
      (by linarith))

/-- On a continuous strictly unimodal probability density `f`, every `y ≠ uniqueLocalMax f hf_su`
satisfies `f y < f (uniqueLocalMax f hf_su)`. -/
theorem lt_uniqueLocalMax_of_ne (hf_prob : IsProbDensity volume f) (hf_cont : Continuous f)
    (hf_su : IsStrictlyUnimodal f) {y : ℝ} (hy : y ≠ uniqueLocalMax f hf_su) :
    f y < f (uniqueLocalMax f hf_su) := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · exact strictMonoOn_Iic_uniqueLocalMax hf_prob hf_cont hf_su
      (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt
  · exact strictAntiOn_Ici_uniqueLocalMax hf_prob hf_cont hf_su
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- On a continuous strictly unimodal probability density `f`, the mode set `modeSet f` is the
singleton `{uniqueLocalMax f hf_su}`. -/
theorem modeSet_eq_singleton_uniqueLocalMax (hf_prob : IsProbDensity volume f)
    (hf_cont : Continuous f) (hf_su : IsStrictlyUnimodal f) :
    modeSet f = {uniqueLocalMax f hf_su} := by
  ext x
  simp only [mem_modeSet_iff, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    exact (lt_uniqueLocalMax_of_ne hf_prob hf_cont hf_su hne).not_ge
      (hx (uniqueLocalMax f hf_su))
  · rintro rfl y
    by_cases hy : y = uniqueLocalMax f hf_su
    · rw [hy]
    · exact (lt_uniqueLocalMax_of_ne hf_prob hf_cont hf_su hy).le

/-- Every continuous strictly unimodal probability density on `ℝ` is unimodal. -/
theorem isUnimodal_of_isProbDensity_continuous_isStrictlyUnimodal
    (hf_prob : IsProbDensity volume f) (hf_cont : Continuous f) (hf_su : IsStrictlyUnimodal f) :
    IsUnimodal f :=
  ⟨uniqueLocalMax f hf_su,
    (strictMonoOn_Iic_uniqueLocalMax hf_prob hf_cont hf_su).monotoneOn,
    (strictAntiOn_Ici_uniqueLocalMax hf_prob hf_cont hf_su).antitoneOn⟩

/-! ### Non-vacuity and separation witnesses -/

/-- The zero function is not a probability density with respect to Lebesgue measure on `ℝ`. -/
theorem not_isProbDensity_zero : ¬ IsProbDensity (volume : Measure ℝ) (fun _ ↦ (0 : ℝ)) := by
  intro h
  simpa using h.integral_eq_one

/-- The uniform density `1_[0, 1]` on `[0, 1]` is a unimodal probability density on `ℝ` that is
neither continuous nor strictly unimodal (every point off `[0, 1]` is a local maximum). -/
theorem uniformUnit_isProbDensity_isUnimodal_not_strict :
    let u : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    IsProbDensity volume u ∧ IsUnimodal u ∧ ¬ Continuous u ∧ ¬ IsStrictlyUnimodal u := by
  intro u
  have hprob : IsProbDensity volume u := by
    refine isProbDensity_iff.2 ⟨(measurable_const.indicator measurableSet_Icc).aemeasurable,
      ae_of_all _ (fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y), ?_, ?_⟩
    · exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    · simp [u, integral_indicator measurableSet_Icc]
  have huni : IsUnimodal u := by
    refine ⟨0, fun a _ b hb hab ↦ ?_, fun a ha b _ hab ↦ ?_⟩
    · by_cases ha0 : a < 0
      · simp only [u, indicator_of_notMem (by simp [ha0] : a ∉ Icc (0 : ℝ) 1)]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · have ha' : a = 0 := le_antisymm ‹_› (not_lt.mp ha0)
        have hb' : b = 0 := le_antisymm hb (ha' ▸ hab)
        rw [ha', hb']
    · rcases le_or_gt b 1 with hb1 | hb1
      · have ha1 : a ≤ 1 := hab.trans hb1
        simp [u, mem_Ici.mp ha, ha1, (mem_Ici.mp ha).trans hab, hb1]
      · simp only [u, indicator_of_notMem (by simp [hb1] : b ∉ Icc (0 : ℝ) 1)]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hnotcont : ¬ Continuous u := by
    intro hcont
    have hlim : Tendsto u (𝓝 (0 : ℝ)) (𝓝 (u 0)) := hcont.continuousAt
    have hu0 : u 0 = 1 := by simp [u]
    rw [hu0] at hlim
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), 1 / 2 < u x := hlim (Ioi_mem_nhds (by norm_num))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hev
    have hmem : (-r / 2 : ℝ) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
      linarith
    have hval : 1 / 2 < u (-r / 2) := hsub hmem
    have hzero : u (-r / 2) = 0 := indicator_of_notMem (fun h ↦ by linarith [h.1]) _
    linarith
  have hnot_su : ¬ IsStrictlyUnimodal u := by
    rintro ⟨m, _, hm⟩
    have hl2 : IsLocalMax u 2 := eventually_of_mem (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))
      fun y hy ↦ by simp [u, not_le.mpr hy, not_le.mpr (by norm_num : (1 : ℝ) < 2)]
    have hl3 : IsLocalMax u 3 := eventually_of_mem (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3))
      fun y hy ↦ by simp [u, not_le.mpr hy, not_le.mpr (by norm_num : (1 : ℝ) < 3)]
    have h23 := (hm 2 hl2).trans (hm 3 hl3).symm
    norm_num at h23
  exact ⟨hprob, huni, hnotcont, hnot_su⟩

end RealUnimodality

end PaperLib.Statistics
