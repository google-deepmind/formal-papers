module

public import PaperLib.Topology.FixedPoint.PropertyEA

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Common Fixed Points, Antony Sequential Weak Compatibility, and Compatibility Hierarchy

This module complements `PaperLib.Topology.FixedPoint.JungckContraction`,
`PaperLib.Topology.FixedPoint.WeakContraction`,
`PaperLib.Topology.FixedPoint.SimulationFunction`, and
`PaperLib.Topology.FixedPoint.PropertyEA` with:

1. **Coincidence sets, common fixed-point sets, and coincidence-value promotion**:
   `Function.coincidencePts`, `Function.commonFixedPts` (building on `Function.IsCommonFixedPt`
   from `PaperLib.Topology.FixedPoint.PropertyEA`), and bridges from `Function.WeaklyCompatible`
   to `Function.IsPointOfCoincidence` and unique common fixed points (Abbas–Jungck).
2. **Antony sequential weak compatibility**: `IsSeqWeakCompatible` on general topological spaces,
   showing that every Jungck metric-compatible pair (`Function.MetricCompatible`) is sequentially
   weak compatible in both orders, and every sequentially weak compatible pair on a $T_1$
   topological space is weakly compatible (`Function.WeaklyCompatible`).
3. **Antony's separating counterexample on `ℝ`**: explicit piecewise-affine self-maps `antonyMapT`
   and `antonyMapA` demonstrating that `IsSeqWeakCompatible` is strictly weaker than
   `Function.MetricCompatible`, is asymmetric in its ordered pair of maps, and is strictly stronger
   than `Function.WeaklyCompatible`.

## Main declarations

- `Function.coincidencePts`, `Function.commonFixedPts`.
- `Function.WeaklyCompatible.apply_eq_of_eq`,
  `Function.WeaklyCompatible.isCoincidencePt_of_isPointOfCoincidence`,
  `Function.WeaklyCompatible.existsUnique_isCommonFixedPt`.
- `IsSeqWeakCompatible`, `Function.MetricCompatible.isSeqWeakCompatible`,
  `IsSeqWeakCompatible.weaklyCompatible`, `IsSeqWeakCompatible.weaklyCompatible'`.
- `antonyMapT`, `antonyMapA`, `not_metricCompatible_antonyMap`,
  `isSeqWeakCompatible_antonyMapT_antonyMapA`,
  `not_isSeqWeakCompatible_antonyMapA_antonyMapT`,
  `weaklyCompatible_antonyMapA_antonyMapT`, `existsUnique_isCommonFixedPt_antonyMap`.

## References

* Babu G. V. R., Alemayehu G. Negash, Meaza F. Bogale, *Common Fixed Points for Weakly
  Compatible Mappings via Bivariate Auxiliary Functions*, arXiv:2508.08260 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

/-! ### Coincidence Sets, Common Fixed Points, and Weak-Compatibility Promotion -/

namespace Function

section CoincidenceAndCommonFixedPts

variable {α β : Type*}

/-- The set of coincidence points `{x | A x = T x}` of two maps `A, T : α → β`. -/
@[expose]
def coincidencePts (A T : α → β) : Set α := {x | IsCoincidencePt A T x}

/-- Unfolding identity for `Function.coincidencePts`. -/
theorem coincidencePts_def (A T : α → β) : coincidencePts A T = {x | IsCoincidencePt A T x} :=
  rfl

/-- Membership characterization for `Function.coincidencePts`. -/
@[simp, grind =]
theorem mem_coincidencePts {A T : α → β} {x : α} : x ∈ coincidencePts A T ↔ A x = T x :=
  Iff.rfl

/-- Symmetry of `Function.coincidencePts` in the pair of maps. -/
theorem coincidencePts_comm (A T : α → β) : coincidencePts A T = coincidencePts T A := by
  ext x; exact eq_comm

/-- The coincidence-point set of a map with itself is the whole domain. -/
@[simp]
theorem coincidencePts_self (A : α → β) : coincidencePts A A = univ := by ext x; simp

/-- Explicit equality characterization of `Function.IsCommonFixedPt`. -/
theorem isCommonFixedPt_iff_eq {A T : α → α} {x : α} :
    IsCommonFixedPt A T x ↔ A x = x ∧ T x = x := Iff.rfl

/-- Every common fixed point of `A` and `T` is a point of coincidence of `A` and `T`. -/
theorem IsCommonFixedPt.isPointOfCoincidence {A T : α → α} {x : α} (h : IsCommonFixedPt A T x) :
    IsPointOfCoincidence A T x := ⟨x, h.1, h.2⟩

/-- A fixed point of `A` that is also a coincidence point of `A` and `T` is a common fixed
point. -/
theorem isCommonFixedPt_of_isFixedPt_left {A T : α → α} {x : α}
    (hA : IsFixedPt A x) (hc : IsCoincidencePt A T x) : IsCommonFixedPt A T x :=
  ⟨hA, hc.eq.symm.trans hA⟩

/-- A fixed point of `T` that is also a coincidence point of `A` and `T` is a common fixed
point. -/
theorem isCommonFixedPt_of_isFixedPt_right {A T : α → α} {x : α}
    (hT : IsFixedPt T x) (hc : IsCoincidencePt A T x) : IsCommonFixedPt A T x :=
  ⟨hc.eq.trans hT, hT⟩

/-- Every common fixed point of `A` and `T` is a fixed point of `A ∘ T`. -/
theorem IsCommonFixedPt.comp {A T : α → α} {x : α} (h : IsCommonFixedPt A T x) :
    IsFixedPt (A ∘ T) x := h.1.comp h.2

/-- Every common fixed point of `A` and `T` is a common fixed point of any iterates `A^[m]` and
`T^[n]`. -/
theorem IsCommonFixedPt.iterate {A T : α → α} {x : α}
    (h : IsCommonFixedPt A T x) (m n : ℕ) : IsCommonFixedPt (A^[m]) (T^[n]) x :=
  ⟨h.1.iterate m, h.2.iterate n⟩

/-- The set of common fixed points of `A, T : α → α`. -/
@[expose]
def commonFixedPts (A T : α → α) : Set α := {x | IsCommonFixedPt A T x}

/-- Unfolding identity for `Function.commonFixedPts`. -/
theorem commonFixedPts_def (A T : α → α) :
    commonFixedPts A T = {x | IsCommonFixedPt A T x} := rfl

/-- Membership characterization for `Function.commonFixedPts`. -/
@[simp, grind =]
theorem mem_commonFixedPts {A T : α → α} {x : α} :
    x ∈ commonFixedPts A T ↔ IsFixedPt A x ∧ IsFixedPt T x := Iff.rfl

/-- The set of common fixed points is the intersection of the individual fixed-point sets. -/
theorem commonFixedPts_eq_inter (A T : α → α) :
    commonFixedPts A T = fixedPoints A ∩ fixedPoints T := rfl

/-- Symmetry of `Function.commonFixedPts` in the pair of maps. -/
theorem commonFixedPts_comm (A T : α → α) : commonFixedPts A T = commonFixedPts T A := by
  ext x; exact and_comm

end CoincidenceAndCommonFixedPts

section WeaklyCompatibleBridge

variable {α : Type*}

/-- Equivalence between `Function.WeaklyCompatible` and `Function.AreWeaklyCompatible`. -/
theorem weaklyCompatible_iff_areWeaklyCompatible {A T : α → α} :
    WeaklyCompatible A T ↔ AreWeaklyCompatible A T :=
  Iff.rfl

/-- Coincidence-value promotion under weak compatibility: if `A u = z` and `T u = z`, then `z` is
itself a coincidence point (`A z = T z`). -/
theorem WeaklyCompatible.apply_eq_of_eq {A T : α → α}
    (h : WeaklyCompatible A T) {u z : α} (hx : A u = z) (hy : T u = z) :
    A z = T z :=
  calc
    A z = A (T u) := congrArg A hy.symm
    _ = T (A u) := h u (hx.trans hy.symm)
    _ = T z := congrArg T hx

/-- If `A` and `T` are weakly compatible and `x` is a coincidence point, then `A x` is again a
coincidence point of `A` and `T`. -/
theorem WeaklyCompatible.isCoincidencePt_apply_left {A T : α → α}
    (h : WeaklyCompatible A T) {x : α} (hx : IsCoincidencePt A T x) :
    IsCoincidencePt A T (A x) := h.apply_eq_of_eq rfl hx.eq.symm

/-- If `A` and `T` are weakly compatible and `x` is a coincidence point, then `T x` is again a
coincidence point of `A` and `T`. -/
theorem WeaklyCompatible.isCoincidencePt_apply_right {A T : α → α}
    (h : WeaklyCompatible A T) {x : α} (hx : IsCoincidencePt A T x) :
    IsCoincidencePt A T (T x) := h.apply_eq_of_eq hx.eq rfl

/-- Every point of coincidence of a weakly compatible pair `(A, T)` is itself a coincidence point
of `A` and `T`. -/
theorem WeaklyCompatible.isCoincidencePt_of_isPointOfCoincidence {A T : α → α}
    (h : WeaklyCompatible A T) {z : α} (hz : IsPointOfCoincidence A T z) :
    IsCoincidencePt A T z :=
  let ⟨_, hx, hy⟩ := hz; h.apply_eq_of_eq hx hy

/-- If `z` is a point of coincidence of a weakly compatible pair `(A, T)`, then `A z` is also a
point of coincidence of `(A, T)`. -/
theorem WeaklyCompatible.isPointOfCoincidence_apply_left {A T : α → α}
    (h : WeaklyCompatible A T) {z : α} (hz : IsPointOfCoincidence A T z) :
    IsPointOfCoincidence A T (A z) :=
  (h.isCoincidencePt_of_isPointOfCoincidence hz).isPointOfCoincidence_left

/-- If `z` is a point of coincidence of a weakly compatible pair `(A, T)`, then `T z` is also a
point of coincidence of `(A, T)`. -/
theorem WeaklyCompatible.isPointOfCoincidence_apply_right {A T : α → α}
    (h : WeaklyCompatible A T) {z : α} (hz : IsPointOfCoincidence A T z) :
    IsPointOfCoincidence A T (T z) :=
  (h.isCoincidencePt_of_isPointOfCoincidence hz).isPointOfCoincidence_right

/-- If `z` is the unique point of coincidence of a weakly compatible pair `(A, T)`, then `z` is a
common fixed point of `A` and `T`. -/
theorem WeaklyCompatible.isCommonFixedPt_of_unique_isPointOfCoincidence {A T : α → α}
    (h : WeaklyCompatible A T) {z : α} (hz : IsPointOfCoincidence A T z)
    (huniq : ∀ w, IsPointOfCoincidence A T w → w = z) :
    IsCommonFixedPt A T z :=
  isCommonFixedPt_of_isFixedPt_left (huniq (A z) (h.isPointOfCoincidence_apply_left hz))
    (h.isCoincidencePt_of_isPointOfCoincidence hz)

/-- Unique point of coincidence theorem (Abbas–Jungck): if `A` and `T` are weakly compatible and
possess a unique point of coincidence, then they possess a unique common fixed point. -/
theorem WeaklyCompatible.existsUnique_isCommonFixedPt {A T : α → α}
    (h : WeaklyCompatible A T) (huniq : ∃! z, IsPointOfCoincidence A T z) :
    ∃! z, IsCommonFixedPt A T z :=
  AreWeaklyCompatible.existsUnique_common_fixedPt h huniq

end WeaklyCompatibleBridge

end Function

/-! ### Antony Sequential Weak Compatibility and Compatibility Hierarchy -/

section SeqWeakCompatibility

/-- Antony's sequential weak compatibility: the ordered pair `(T, A)` of self-maps on a topological
space `X` is *sequentially weak compatible* if `A (T (u n)) → T t` whenever `A (u n) → t`,
`T (u n) → t`, `T (A (u n)) → T t`, and `T (T (u n)) → T t`. -/
@[expose]
def IsSeqWeakCompatible {X : Type*} [TopologicalSpace X] (T A : X → X) : Prop :=
  ∀ (u : ℕ → X) (t : X),
    Tendsto (fun n ↦ A (u n)) atTop (nhds t) →
    Tendsto (fun n ↦ T (u n)) atTop (nhds t) →
    Tendsto (fun n ↦ T (A (u n))) atTop (nhds (T t)) →
    Tendsto (fun n ↦ T (T (u n))) atTop (nhds (T t)) →
    Tendsto (fun n ↦ A (T (u n))) atTop (nhds (T t))

/-- Unfolding identity for `IsSeqWeakCompatible`. -/
theorem isSeqWeakCompatible_def {X : Type*} [TopologicalSpace X] (T A : X → X) :
    IsSeqWeakCompatible T A =
      (∀ (u : ℕ → X) (t : X),
        Tendsto (fun n ↦ A (u n)) atTop (nhds t) →
        Tendsto (fun n ↦ T (u n)) atTop (nhds t) →
        Tendsto (fun n ↦ T (A (u n))) atTop (nhds (T t)) →
        Tendsto (fun n ↦ T (T (u n))) atTop (nhds (T t)) →
        Tendsto (fun n ↦ A (T (u n))) atTop (nhds (T t))) := rfl

/-- Unfolding characterization of `IsSeqWeakCompatible`. -/
@[grind =]
theorem isSeqWeakCompatible_iff {X : Type*} [TopologicalSpace X] {T A : X → X} :
    IsSeqWeakCompatible T A ↔
      ∀ (u : ℕ → X) (t : X),
        Tendsto (fun n ↦ A (u n)) atTop (nhds t) →
        Tendsto (fun n ↦ T (u n)) atTop (nhds t) →
        Tendsto (fun n ↦ T (A (u n))) atTop (nhds (T t)) →
        Tendsto (fun n ↦ T (T (u n))) atTop (nhds (T t)) →
        Tendsto (fun n ↦ A (T (u n))) atTop (nhds (T t)) := Iff.rfl

/-- Commuting self-maps on any topological space satisfy `IsSeqWeakCompatible`. -/
theorem Function.Commute.isSeqWeakCompatible {X : Type*} [TopologicalSpace X] {T A : X → X}
    (h : Function.Commute T A) : IsSeqWeakCompatible T A := by
  intro u t _ _ hTA _
  simpa only [h.eq] using hTA

/-- Every self-map on a topological space is sequentially weak compatible with itself. -/
@[simp, grind .]
theorem isSeqWeakCompatible_self {X : Type*} [TopologicalSpace X] (T : X → X) :
    IsSeqWeakCompatible T T := fun _ _ _ _ _ hTT ↦ hTT

/-- The ordered pair `(id, A)` is sequentially weak compatible for every self-map `A`. -/
@[simp, grind .]
theorem isSeqWeakCompatible_id_left {X : Type*} [TopologicalSpace X] (A : X → X) :
    IsSeqWeakCompatible id A := Function.Commute.id_left.isSeqWeakCompatible

/-- The ordered pair `(T, id)` is sequentially weak compatible for every self-map `T`. -/
@[simp, grind .]
theorem isSeqWeakCompatible_id_right {X : Type*} [TopologicalSpace X] (T : X → X) :
    IsSeqWeakCompatible T id := Function.Commute.id_right.isSeqWeakCompatible

/-- Every Jungck metric-compatible pair `(A, T)` on a pseudometric space makes the ordered pair
`(T, A)` sequentially weak compatible. -/
theorem Function.MetricCompatible.isSeqWeakCompatible {X : Type*} [PseudoMetricSpace X]
    {A T : X → X} (h : Function.MetricCompatible A T) : IsSeqWeakCompatible T A := by
  intro u t hA hT hTA _
  rw [tendsto_iff_dist_tendsto_zero]
  have hd1 := h u t hA hT
  have hd2 : Tendsto (fun n ↦ dist (T (A (u n))) (T t)) atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hTA
  have hsum : Tendsto
      (fun n ↦ dist (A (T (u n))) (T (A (u n))) + dist (T (A (u n))) (T t))
      atTop (nhds 0) := by simpa using hd1.add hd2
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_triangle (A (T (u n))) (T (A (u n))) (T t)) hsum

/-- By symmetry of `Function.MetricCompatible`, `Function.MetricCompatible A T` also implies
`IsSeqWeakCompatible A T`. -/
theorem Function.MetricCompatible.isSeqWeakCompatible_symm {X : Type*} [PseudoMetricSpace X]
    {A T : X → X} (h : Function.MetricCompatible A T) : IsSeqWeakCompatible A T :=
  h.symm.isSeqWeakCompatible

/-- Murthy's constant-sequence theorem: on a $T_1$ topological space, if the ordered pair `(T, A)`
is sequentially weak compatible, then `A` and `T` are weakly compatible. -/
theorem IsSeqWeakCompatible.weaklyCompatible {X : Type*} [TopologicalSpace X] [T1Space X]
    {T A : X → X} (h : IsSeqWeakCompatible T A) : Function.WeaklyCompatible A T := by
  intro x hx
  have hA : Tendsto (fun _ : ℕ ↦ A x) atTop (nhds (T x)) := hx ▸ tendsto_const_nhds
  have hT : Tendsto (fun _ : ℕ ↦ T x) atTop (nhds (T x)) := tendsto_const_nhds
  have hTA : Tendsto (fun _ : ℕ ↦ T (A x)) atTop (nhds (T (T x))) :=
    (congrArg T hx) ▸ tendsto_const_nhds
  have hTT : Tendsto (fun _ : ℕ ↦ T (T x)) atTop (nhds (T (T x))) := tendsto_const_nhds
  have hAT := h (fun _ ↦ x) (T x) hA hT hTA hTT
  exact (tendsto_const_nhds_iff.mp hAT).trans (congrArg T hx.symm)

/-- On a $T_1$ topological space, `IsSeqWeakCompatible T A` also yields weak compatibility in the
order `Function.WeaklyCompatible T A`. -/
theorem IsSeqWeakCompatible.weaklyCompatible' {X : Type*} [TopologicalSpace X] [T1Space X]
    {T A : X → X} (h : IsSeqWeakCompatible T A) : Function.WeaklyCompatible T A :=
  h.weaklyCompatible.symm

end SeqWeakCompatibility

/-! ### Antony's Separating Counterexample on `ℝ` -/

section AntonyCounterexample

/-- First self-map in Antony's separating counterexample on `ℝ`, taking the three values
`10 / 32`, `3 / 8`, and `1` on `(-∞, 3 / 8)`, `[3 / 8, 1 / 2)`, and `[1 / 2, ∞)` respectively. -/
@[expose]
noncomputable def antonyMapT (x : ℝ) : ℝ :=
  if x < 3 / 8 then 10 / 32 else if x < 1 / 2 then 3 / 8 else 1

/-- Unfolding identity for `antonyMapT`. -/
theorem antonyMapT_def (x : ℝ) :
    antonyMapT x = if x < 3 / 8 then 10 / 32 else if x < 1 / 2 then 3 / 8 else 1 := rfl

/-- Evaluation of `antonyMapT` on `(-∞, 3 / 8)`. -/
@[simp, grind =]
theorem antonyMapT_of_lt {x : ℝ} (hx : x < 3 / 8) : antonyMapT x = 10 / 32 := by
  rw [antonyMapT_def]; split_ifs; rfl

/-- Evaluation of `antonyMapT` on `[3 / 8, 1 / 2)`. -/
-- `@[simp]` placed on `antonyMapT_of_le_of_lt` below, where `mem_Ico` and `one_div` are normalized.
@[grind =]
theorem antonyMapT_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (3 / 8) (1 / 2)) : antonyMapT x = 3 / 8 := by
  rcases hx with ⟨hge, hlt⟩
  rw [antonyMapT_def]
  split_ifs <;> linarith

/-- Simp-normal evaluation of `antonyMapT` on `[3 / 8, 2⁻¹)`. -/
@[simp, grind =]
theorem antonyMapT_of_le_of_lt {x : ℝ} (hge : 3 / 8 ≤ x) (hlt : x < 2⁻¹) :
    antonyMapT x = 3 / 8 :=
  antonyMapT_of_mem_Ico ⟨hge, by simpa only [one_div] using hlt⟩

/-- Evaluation of `antonyMapT` on `[1 / 2, ∞)`. -/
-- `@[simp]` placed on `antonyMapT_of_inv_le` below, where `one_div` is normalized (`simpNF`).
@[grind =]
theorem antonyMapT_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : antonyMapT x = 1 := by
  rw [antonyMapT_def]; split_ifs <;> linarith

/-- Simp-normal evaluation of `antonyMapT` on `[2⁻¹, ∞)`. -/
@[simp, grind =]
theorem antonyMapT_of_inv_le {x : ℝ} (hx : 2⁻¹ ≤ x) : antonyMapT x = 1 :=
  antonyMapT_of_ge (by simpa only [one_div] using hx)

/-- Second self-map in Antony's separating counterexample on `ℝ`, piecewise constant/affine on
`(-∞, 3 / 8)`, `[3 / 8, 1 / 2)`, and `[1 / 2, ∞)`. -/
@[expose]
noncomputable def antonyMapA (x : ℝ) : ℝ :=
  if x < 3 / 8 then 11 / 32 else if x < 1 / 2 then (1 + x) / 4 else (1 + x) / 2

/-- Unfolding identity for `antonyMapA`. -/
theorem antonyMapA_def (x : ℝ) :
    antonyMapA x =
      if x < 3 / 8 then 11 / 32 else if x < 1 / 2 then (1 + x) / 4 else (1 + x) / 2 := rfl

/-- Evaluation of `antonyMapA` on `(-∞, 3 / 8)`. -/
@[simp, grind =]
theorem antonyMapA_of_lt {x : ℝ} (hx : x < 3 / 8) : antonyMapA x = 11 / 32 := by
  rw [antonyMapA_def]; split_ifs; rfl

/-- Evaluation of `antonyMapA` on `[3 / 8, 1 / 2)`. -/
-- `@[simp]` placed on `antonyMapA_of_le_of_lt` below, where `mem_Ico` and `one_div` are normalized.
@[grind =]
theorem antonyMapA_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (3 / 8) (1 / 2)) :
    antonyMapA x = (1 + x) / 4 := by
  rcases hx with ⟨hge, hlt⟩
  rw [antonyMapA_def]
  split_ifs <;> linarith

/-- Simp-normal evaluation of `antonyMapA` on `[3 / 8, 2⁻¹)`. -/
@[simp, grind =]
theorem antonyMapA_of_le_of_lt {x : ℝ} (hge : 3 / 8 ≤ x) (hlt : x < 2⁻¹) :
    antonyMapA x = (1 + x) / 4 :=
  antonyMapA_of_mem_Ico ⟨hge, by simpa only [one_div] using hlt⟩

/-- Evaluation of `antonyMapA` on `[1 / 2, ∞)`. -/
-- `@[simp]` placed on `antonyMapA_of_inv_le` below, where `one_div` is normalized (`simpNF`).
@[grind =]
theorem antonyMapA_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : antonyMapA x = (1 + x) / 2 := by
  rw [antonyMapA_def]; split_ifs <;> linarith

/-- Simp-normal evaluation of `antonyMapA` on `[2⁻¹, ∞)`. -/
@[simp, grind =]
theorem antonyMapA_of_inv_le {x : ℝ} (hx : 2⁻¹ ≤ x) : antonyMapA x = (1 + x) / 2 :=
  antonyMapA_of_ge (by simpa only [one_div] using hx)

/-- Every value of `antonyMapT` is one of `10 / 32`, `3 / 8`, or `1`. -/
theorem antonyMapT_trichotomy (x : ℝ) :
    antonyMapT x = 10 / 32 ∨ antonyMapT x = 3 / 8 ∨ antonyMapT x = 1 := by
  by_cases h1 : x < 3 / 8
  · exact Or.inl (antonyMapT_of_lt h1)
  · by_cases h2 : x < 1 / 2
    · exact Or.inr (Or.inl (antonyMapT_of_mem_Ico ⟨not_lt.mp h1, h2⟩))
    · exact Or.inr (Or.inr (antonyMapT_of_ge (not_lt.mp h2)))

/-- `antonyMapT x = 10 / 32` if and only if `x < 3 / 8`. -/
theorem antonyMapT_eq_ten_div_thirtyTwo_iff {x : ℝ} :
    antonyMapT x = 10 / 32 ↔ x < 3 / 8 := by
  refine ⟨fun h ↦ ?_, antonyMapT_of_lt⟩
  by_contra hge
  by_cases h2 : x < 1 / 2
  · rw [antonyMapT_of_mem_Ico ⟨not_lt.mp hge, h2⟩] at h; norm_num at h
  · rw [antonyMapT_of_ge (not_lt.mp h2)] at h; norm_num at h

/-- `antonyMapT x = 3 / 8` if and only if `x ∈ [3 / 8, 1 / 2)`. -/
theorem antonyMapT_eq_three_div_eight_iff {x : ℝ} :
    antonyMapT x = 3 / 8 ↔ x ∈ Ico (3 / 8) (1 / 2) := by
  refine ⟨fun h ↦ ?_, antonyMapT_of_mem_Ico⟩
  by_cases h1 : x < 3 / 8
  · rw [antonyMapT_of_lt h1] at h; norm_num at h
  · by_cases h2 : x < 1 / 2
    · exact ⟨not_lt.mp h1, h2⟩
    · rw [antonyMapT_of_ge (not_lt.mp h2)] at h; norm_num at h

/-- `antonyMapT x = 1` if and only if `1 / 2 ≤ x`. -/
theorem antonyMapT_eq_one_iff {x : ℝ} :
    antonyMapT x = 1 ↔ 1 / 2 ≤ x := by
  refine ⟨fun h ↦ ?_, antonyMapT_of_ge⟩
  by_contra hlt
  push Not at hlt
  by_cases h1 : x < 3 / 8
  · rw [antonyMapT_of_lt h1] at h; norm_num at h
  · rw [antonyMapT_of_mem_Ico ⟨not_lt.mp h1, hlt⟩] at h; norm_num at h

/-- The unique coincidence point of `antonyMapA` and `antonyMapT` is `x = 1`. -/
theorem isCoincidencePt_antonyMap_iff {x : ℝ} :
    Function.IsCoincidencePt antonyMapA antonyMapT x ↔ x = 1 := by
  rw [Function.isCoincidencePt_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h1 : x < 3 / 8
    · rw [antonyMapA_of_lt h1, antonyMapT_of_lt h1] at h; norm_num at h
    · by_cases h2 : x < 1 / 2
      · have hmem : x ∈ Ico (3 / 8 : ℝ) (1 / 2) := ⟨not_lt.mp h1, h2⟩
        rw [antonyMapA_of_mem_Ico hmem, antonyMapT_of_mem_Ico hmem] at h
        linarith
      · have hge : (1 / 2 : ℝ) ≤ x := not_lt.mp h2
        rw [antonyMapA_of_ge hge, antonyMapT_of_ge hge] at h
        linarith
  · rintro rfl
    have hge : (1 / 2 : ℝ) ≤ 1 := by norm_num
    rw [antonyMapA_of_ge hge, antonyMapT_of_ge hge]
    norm_num

/-- The unique point of coincidence of `antonyMapA` and `antonyMapT` is `y = 1`. -/
theorem isPointOfCoincidence_antonyMap_iff {y : ℝ} :
    Function.IsPointOfCoincidence antonyMapA antonyMapT y ↔ y = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxA, hxT⟩
    have hx1 : x = 1 := isCoincidencePt_antonyMap_iff.mp (hxA.trans hxT.symm)
    subst hx1
    rw [← hxT, antonyMapT_of_ge (by norm_num)]
  · rintro rfl
    refine ⟨1, ?_, antonyMapT_of_ge (by norm_num)⟩
    rw [antonyMapA_of_ge (by norm_num)]
    norm_num

/-- The unique common fixed point of `antonyMapA` and `antonyMapT` is `x = 1`. -/
theorem isCommonFixedPt_antonyMap_iff {x : ℝ} :
    Function.IsCommonFixedPt antonyMapA antonyMapT x ↔ x = 1 := by
  refine ⟨fun h ↦ isCoincidencePt_antonyMap_iff.mp h.isCoincidencePt, ?_⟩
  rintro rfl
  rw [Function.isCommonFixedPt_iff_eq, antonyMapA_of_ge (by norm_num),
    antonyMapT_of_ge (by norm_num)]
  norm_num

/-- Test sequence `u n = 1 / 2 - 1 / (n + 10)` approaching `1 / 2` from within `[3 / 8, 1 / 2)`. -/
private noncomputable def antonyTestSeq (n : ℕ) : ℝ := 1 / 2 - 1 / ((n : ℝ) + 10)

private lemma antonyTestSeq_mem_Ico (n : ℕ) : antonyTestSeq n ∈ Ico (3 / 8 : ℝ) (1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 10 := by positivity
  have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 10) := div_pos one_pos hn_pos
  have hdiv_le : 1 / ((n : ℝ) + 10) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨by dsimp [antonyTestSeq]; linarith, by dsimp [antonyTestSeq]; linarith⟩

private lemma tendsto_antonyTestSeq : Tendsto antonyTestSeq atTop (nhds (1 / 2 : ℝ)) := by
  have hshift : Tendsto (fun n : ℕ ↦ 1 / (((n + 9 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 9)
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 10)) atTop (nhds 0) :=
    hshift.congr fun n : ℕ ↦ by congr 1; push_cast; ring
  have hsub := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
  rwa [sub_zero] at hsub

private lemma tendsto_antonyMapA_antonyTestSeq :
    Tendsto (fun n ↦ antonyMapA (antonyTestSeq n)) atTop (nhds (3 / 8 : ℝ)) := by
  rw [funext fun n ↦ antonyMapA_of_mem_Ico (antonyTestSeq_mem_Ico n)]
  convert (tendsto_const_nhds.add tendsto_antonyTestSeq).div_const 4 using 2
  norm_num

private lemma tendsto_antonyMapT_antonyTestSeq :
    Tendsto (fun n ↦ antonyMapT (antonyTestSeq n)) atTop (nhds (3 / 8 : ℝ)) := by
  rw [funext fun n ↦ antonyMapT_of_mem_Ico (antonyTestSeq_mem_Ico n)]
  exact tendsto_const_nhds

private lemma antonyMapA_antonyTestSeq_lt (n : ℕ) : antonyMapA (antonyTestSeq n) < 3 / 8 := by
  have hmem := antonyTestSeq_mem_Ico n
  rw [antonyMapA_of_mem_Ico hmem]; linarith [hmem.2]

private lemma antonyMapA_antonyMapT_antonyTestSeq (n : ℕ) :
    antonyMapA (antonyMapT (antonyTestSeq n)) = 11 / 32 := by
  rw [antonyMapT_of_mem_Ico (antonyTestSeq_mem_Ico n),
    antonyMapA_of_mem_Ico ⟨le_rfl, by norm_num⟩]
  norm_num

private lemma antonyMapT_antonyMapA_antonyTestSeq (n : ℕ) :
    antonyMapT (antonyMapA (antonyTestSeq n)) = 10 / 32 :=
  antonyMapT_of_lt (antonyMapA_antonyTestSeq_lt n)

/-- Antony's self-maps `antonyMapA` and `antonyMapT` are not Jungck metric-compatible. -/
theorem not_metricCompatible_antonyMap : ¬ Function.MetricCompatible antonyMapA antonyMapT := by
  intro hcompat
  have hd := hcompat antonyTestSeq (3 / 8)
    tendsto_antonyMapA_antonyTestSeq tendsto_antonyMapT_antonyTestSeq
  have hconst : (fun n ↦ dist (antonyMapA (antonyMapT (antonyTestSeq n)))
      (antonyMapT (antonyMapA (antonyTestSeq n)))) =
      fun _ ↦ dist (11 / 32 : ℝ) (10 / 32) :=
    funext fun n ↦ by rw [antonyMapA_antonyMapT_antonyTestSeq, antonyMapT_antonyMapA_antonyTestSeq]
  rw [hconst] at hd
  have heq : (11 / 32 : ℝ) = 10 / 32 :=
    dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hd)
  norm_num at heq

/-- In Antony's counterexample, the ordered pair `(antonyMapT, antonyMapA)` is sequentially weak
compatible. -/
theorem isSeqWeakCompatible_antonyMapT_antonyMapA :
    IsSeqWeakCompatible antonyMapT antonyMapA := by
  intro u t hA hT hTA _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT (1 / 32) (by norm_num)
  have hT_eq_N : ∀ n ≥ N, antonyMapT (u n) = antonyMapT (u N) := by
    intro n hn
    have hdn : |antonyMapT (u n) - t| < 1 / 32 := by simpa [Real.dist_eq] using hN n hn
    have hdN : |antonyMapT (u N) - t| < 1 / 32 := by simpa [Real.dist_eq] using hN N le_rfl
    have hdiff : |antonyMapT (u n) - antonyMapT (u N)| < 1 / 16 := by
      calc
        |antonyMapT (u n) - antonyMapT (u N)| =
            |(antonyMapT (u n) - t) - (antonyMapT (u N) - t)| := by ring_nf
        _ ≤ |antonyMapT (u n) - t| + |antonyMapT (u N) - t| := abs_sub _ _
        _ < 1 / 32 + 1 / 32 := add_lt_add hdn hdN
        _ = 1 / 16 := by norm_num
    rcases antonyMapT_trichotomy (u n) with hn1 | hn2 | hn3 <;>
      rcases antonyMapT_trichotomy (u N) with hN1 | hN2 | hN3 <;>
      first
      | rw [hn1, hN1] | rw [hn2, hN2] | rw [hn3, hN3]
      | (exfalso; rw [hn1, hN2] at hdiff; norm_num at hdiff)
      | (exfalso; rw [hn1, hN3] at hdiff; norm_num at hdiff)
      | (exfalso; rw [hn2, hN1] at hdiff; norm_num at hdiff)
      | (exfalso; rw [hn2, hN3] at hdiff; norm_num at hdiff)
      | (exfalso; rw [hn3, hN1] at hdiff; norm_num at hdiff)
      | (exfalso; rw [hn3, hN2] at hdiff; norm_num at hdiff)
  have hT_const : (fun n ↦ antonyMapT (u n)) =ᶠ[atTop] fun _ ↦ antonyMapT (u N) := by
    filter_upwards [eventually_ge_atTop N] with n hn using hT_eq_N n hn
  have ht_eq : t = antonyMapT (u N) :=
    tendsto_nhds_unique hT (tendsto_const_nhds.congr' hT_const.symm)
  have hT_ev : ∀ n ≥ N, antonyMapT (u n) = t := fun n hn ↦ (hT_eq_N n hn).trans ht_eq.symm
  have ht_mem : t = 10 / 32 ∨ t = 3 / 8 ∨ t = 1 := ht_eq ▸ antonyMapT_trichotomy (u N)
  rcases ht_mem with rfl | rfl | rfl
  · exfalso
    have hA_ev : (fun n ↦ antonyMapA (u n)) =ᶠ[atTop] fun _ ↦ (11 / 32 : ℝ) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact antonyMapA_of_lt (antonyMapT_eq_ten_div_thirtyTwo_iff.mp (hT_ev n hn))
    have hA_lim : Tendsto (fun n ↦ antonyMapA (u n)) atTop (nhds (11 / 32 : ℝ)) :=
      tendsto_const_nhds.congr' hA_ev.symm
    have heq : (10 / 32 : ℝ) = 11 / 32 := tendsto_nhds_unique hA hA_lim
    norm_num at heq
  · exfalso
    have hTA_ev : (fun n ↦ antonyMapT (antonyMapA (u n))) =ᶠ[atTop] fun _ ↦ (10 / 32 : ℝ) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hmem : u n ∈ Ico (3 / 8 : ℝ) (1 / 2) :=
        antonyMapT_eq_three_div_eight_iff.mp (hT_ev n hn)
      have hAlt : antonyMapA (u n) < 3 / 8 := by
        rw [antonyMapA_of_mem_Ico hmem]; linarith [hmem.2]
      exact antonyMapT_of_lt hAlt
    have hTA_lim : Tendsto (fun n ↦ antonyMapT (antonyMapA (u n))) atTop (nhds (10 / 32 : ℝ)) :=
      tendsto_const_nhds.congr' hTA_ev.symm
    rw [antonyMapT_of_mem_Ico ⟨le_rfl, by norm_num⟩] at hTA
    have heq : (3 / 8 : ℝ) = 10 / 32 := tendsto_nhds_unique hTA hTA_lim
    norm_num at heq
  · have hA1 : antonyMapA 1 = 1 := by rw [antonyMapA_of_ge (by norm_num)]; norm_num
    rw [antonyMapT_of_ge (by norm_num)]
    have hAT_ev : (fun n ↦ antonyMapA (antonyMapT (u n))) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [hT_ev n hn, hA1]
    exact tendsto_const_nhds.congr' hAT_ev.symm

/-- In Antony's counterexample, the reversed ordered pair `(antonyMapA, antonyMapT)` is not
sequentially weak compatible. -/
theorem not_isSeqWeakCompatible_antonyMapA_antonyMapT :
    ¬ IsSeqWeakCompatible antonyMapA antonyMapT := by
  intro hseq
  have hAt : antonyMapA (3 / 8) = 11 / 32 := by
    rw [antonyMapA_of_mem_Ico ⟨le_rfl, by norm_num⟩]; norm_num
  have hAT : Tendsto (fun n ↦ antonyMapA (antonyMapT (antonyTestSeq n))) atTop
      (nhds (antonyMapA (3 / 8))) := by
    rw [hAt, funext antonyMapA_antonyMapT_antonyTestSeq]
    exact tendsto_const_nhds
  have hAA : Tendsto (fun n ↦ antonyMapA (antonyMapA (antonyTestSeq n))) atTop
      (nhds (antonyMapA (3 / 8))) := by
    rw [hAt, funext fun n ↦ antonyMapA_of_lt (antonyMapA_antonyTestSeq_lt n)]
    exact tendsto_const_nhds
  have hTA := hseq antonyTestSeq (3 / 8)
    tendsto_antonyMapT_antonyTestSeq tendsto_antonyMapA_antonyTestSeq hAT hAA
  rw [hAt, funext antonyMapT_antonyMapA_antonyTestSeq] at hTA
  have heq : (10 / 32 : ℝ) = 11 / 32 := tendsto_nhds_unique tendsto_const_nhds hTA
  norm_num at heq

/-- Antony's self-maps `antonyMapA` and `antonyMapT` are weakly compatible (commuting at their
unique coincidence point `x = 1`). -/
theorem weaklyCompatible_antonyMapA_antonyMapT :
    Function.WeaklyCompatible antonyMapA antonyMapT :=
  isSeqWeakCompatible_antonyMapT_antonyMapA.weaklyCompatible

/-- Antony's self-maps `antonyMapA` and `antonyMapT` do not commute globally. -/
theorem not_commute_antonyMapA_antonyMapT : ¬ Function.Commute antonyMapA antonyMapT := by
  intro hcomm
  have h0 := hcomm 0
  rw [antonyMapT_of_lt (by norm_num), antonyMapA_of_lt (by norm_num),
    antonyMapA_of_lt (by norm_num), antonyMapT_of_lt (by norm_num)] at h0
  norm_num at h0

/-- Antony's self-maps `antonyMapA` and `antonyMapT` possess a unique common fixed point (`1`). -/
theorem existsUnique_isCommonFixedPt_antonyMap :
    ∃! x, Function.IsCommonFixedPt antonyMapA antonyMapT x :=
  weaklyCompatible_antonyMapA_antonyMapT.existsUnique_isCommonFixedPt
    ⟨1, isPointOfCoincidence_antonyMap_iff.mpr rfl,
      fun _ hy ↦ isPointOfCoincidence_antonyMap_iff.mp hy⟩

/-- Sequential weak compatibility is strictly weaker than Jungck metric compatibility on `ℝ`. -/
theorem exists_isSeqWeakCompatible_and_not_metricCompatible :
    ∃ T A : ℝ → ℝ, IsSeqWeakCompatible T A ∧ ¬ Function.MetricCompatible A T :=
  ⟨antonyMapT, antonyMapA, isSeqWeakCompatible_antonyMapT_antonyMapA,
    not_metricCompatible_antonyMap⟩

/-- Sequential weak compatibility is not symmetric in the ordered pair `(T, A)` on `ℝ`. -/
theorem exists_isSeqWeakCompatible_and_not_symm :
    ∃ T A : ℝ → ℝ, IsSeqWeakCompatible T A ∧ ¬ IsSeqWeakCompatible A T :=
  ⟨antonyMapT, antonyMapA, isSeqWeakCompatible_antonyMapT_antonyMapA,
    not_isSeqWeakCompatible_antonyMapA_antonyMapT⟩

/-- Weak compatibility is strictly weaker than sequential weak compatibility on `ℝ`. -/
theorem exists_weaklyCompatible_and_not_isSeqWeakCompatible :
    ∃ A T : ℝ → ℝ, Function.WeaklyCompatible A T ∧ ¬ IsSeqWeakCompatible A T :=
  ⟨antonyMapA, antonyMapT, weaklyCompatible_antonyMapA_antonyMapT,
    not_isSeqWeakCompatible_antonyMapA_antonyMapT⟩

end AntonyCounterexample
