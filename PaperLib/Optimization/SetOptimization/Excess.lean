module

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Set Excess, Ball-Inclusion Formulations, and Conic Excess Identities

This module develops the one-sided Hausdorff excess (directed Hausdorff distance) `Metric.setExcess`
on subsets of pseudometric, metric, and real normed spaces, together with its conic invariance and
regularization theory relative to proper cones (`ProperCone`):

1. **Extended-real set excess (`Metric.setExcess`)**:
   $\mathrm{e}(A, B) := \sup_{x \in A} \mathrm{d}(x, B) \in [0, \infty]$, empty-set boundary laws,
   monotonicity, triangle inequality, closure vanishing `setExcess A B = 0 ↔ A ⊆ closure B`,
   symmetrization `hausdorffEDist A B = max (setExcess A B) (setExcess B A)`, and closure
   invariance `setExcess (closure A) (closure B) = setExcess A B`.
2. **Real-valued bridge and normed-space transformations**:
   finiteness for bounded `A` and nonempty `B`, `(Metric.setExcess A B).toReal` triangle and
   attainment bridges under `setExcess A B ≠ ⊤`, translation invariance (`setExcess_vadd_vadd`,
   `setExcess_add_right`), positive homogeneity (`setExcess_smul`, `setExcess_smul₀`), and
   open/closed ball-inclusion characterizations (`setExcess_eq_sInf_ball`,
   `setExcess_eq_sInf_closedBall`, `setExcess_lt_ofReal_iff_subset_add_ball`,
   `subset_add_smul_closedBall_of_setExcess_le`).
3. **Conic excess identities (`K : ProperCone ℝ E`)**:
   finiteness for cone-bounded `A ⊆ M + K` (`setExcess_add_cone_lt_top_of_bounded`), absorption
   on the left (`setExcess_add_cone_left`), closure invariance under `+ K`
   (`setExcess_add_cone_closure_right`, `setExcess_closure_add_cone`), and replacement of a solid
   proper cone by its interior (`ProperCone.IsSolid.closure_interior_eq`,
   `setExcess_add_interior_right`, `setExcess_add_interior_eq`).
4. **Nontrivial witnesses**:
   explicit asymmetric finite excess and nonempty unbounded `= ⊤` witnesses on `ℝ`, strict
   separation between `setExcess A B = 0` and `A ⊆ B`, and an unbounded `EuclideanSpace ℝ (Fin 2)`
   cone-excess invariance witness relative to `ProperCone.nonnegOrthant (Fin 2)`.

## Main declarations

- `Metric.setExcess`, `Metric.setExcess_def`, `Metric.setExcess_empty_left`,
  `Metric.setExcess_empty_right`, `Metric.setExcess_le_iff`, `Metric.infEDist_le_setExcess_of_mem`.
- `Metric.setExcess_mono_left`, `Metric.setExcess_mono_right`, `Metric.setExcess_triangle`,
  `Metric.setExcess_self`, `Metric.setExcess_eq_zero_iff_subset_closure`,
  `Metric.hausdorffEDist_eq_max_setExcess`, `Metric.setExcess_closure_left`,
  `Metric.setExcess_closure_right`, `Metric.setExcess_closure`.
- `Metric.setExcess_ne_top_of_isBounded`, `Metric.toReal_setExcess_triangle`,
  `Metric.toReal_setExcess_eq_zero_iff_subset_closure`,
  `Metric.hausdorffDist_eq_max_toReal_setExcess`.
- `Metric.setExcess_vadd_vadd`, `Metric.setExcess_add_right`, `Metric.setExcess_smul₀`,
  `Metric.setExcess_smul`.
- `Metric.setExcess_lt_ofReal_iff_subset_add_ball`,
  `Metric.subset_add_smul_closedBall_of_setExcess_le`,
  `Metric.subset_add_smul_closedBall_of_setExcess_le_of_isCompact`,
  `Metric.subset_add_smul_closedBall_of_setExcess_le_of_isClosed`,
  `Metric.setExcess_eq_sInf_ball`, `Metric.setExcess_eq_sInf_closedBall`,
  `Metric.toReal_setExcess_eq_sInf_ball`.
- `ProperCone.IsSolid.closure_interior_eq`, `Metric.setExcess_add_cone_lt_top_of_bounded`,
  `Metric.setExcess_add_cone_left`, `Metric.setExcess_add_cone_closure_right`,
  `Metric.setExcess_closure_add_cone`, `Metric.setExcess_add_interior_right`,
  `Metric.setExcess_add_interior_eq`.
- `Metric.setExcess_Icc_real`, `Metric.setExcess_Ici_Icc_real`, `Metric.setExcess_Icc_Ioo_real`,
  `Metric.setExcess_nonnegOrthant_witness`, `Metric.not_isBounded_add_nonnegOrthant_witness`.

## References

* Marius Durea, Elena-Andreea Florea, *Conic cancellation laws and some applications*,
  arXiv:2307.07185 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise ENNReal NNReal

namespace ProperCone

section SolidClosure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a solid proper cone `K` in a real normed space, the closure of `interior (K : Set E)`
recovers `(K : Set E)`. -/
theorem IsSolid.closure_interior_eq {K : ProperCone ℝ E} (hK : K.IsSolid) :
    closure (interior (K : Set E)) = (K : Set E) :=
  (K.convex.closure_interior_eq_closure_of_nonempty_interior hK.interior_nonempty).trans
    K.isClosed.closure_eq

end SolidClosure

end ProperCone

namespace Metric

noncomputable section

open ENNReal Set

/-! ### Extended-real set excess in pseudometric spaces -/

section PseudoEMetric
variable {α : Type*} [PseudoEMetricSpace α] {x y : α} {A B C : Set α} {r : ℝ≥0∞}

/-- The extended-real set excess (one-sided Hausdorff distance) from `A` to `B`, defined as
`⨆ x ∈ A, Metric.infEDist x B`. -/
def setExcess (A B : Set α) : ℝ≥0∞ :=
  ⨆ x ∈ A, infEDist x B

/-- Definitional formula for `Metric.setExcess`. -/
lemma setExcess_def (A B : Set α) : setExcess A B = ⨆ x ∈ A, infEDist x B := rfl

/-- The set excess from the empty set `∅` to any set `B` vanishes. -/
@[simp, grind =] lemma setExcess_empty_left (B : Set α) : setExcess (∅ : Set α) B = 0 := by
  simp [setExcess_def]

/-- The infimum edistance from any point `x ∈ A` to `B` is bounded above by `setExcess A B`. -/
theorem infEDist_le_setExcess_of_mem (hx : x ∈ A) : infEDist x B ≤ setExcess A B := by
  rw [setExcess_def]
  exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

/-- The set excess from a nonempty set `A` to the empty set `∅` is `⊤`. -/
theorem setExcess_empty_right (hA : A.Nonempty) : setExcess A (∅ : Set α) = ⊤ := by
  obtain ⟨x, hx⟩ := hA
  exact eq_top_iff.mpr <|
    (infEDist_empty (α := α) (x := x)).symm.trans_le (infEDist_le_setExcess_of_mem hx)

/-- If `A` is nonempty and `setExcess A B ≠ ⊤`, then `B` is nonempty. -/
theorem nonempty_of_setExcess_ne_top (hA : A.Nonempty) (hfin : setExcess A B ≠ ⊤) : B.Nonempty :=
  B.eq_empty_or_nonempty.resolve_left fun hB ↦ hfin (hB ▸ setExcess_empty_right hA)

/-- Characterization of `setExcess A B ≤ r`: every point `x ∈ A` has `infEDist x B ≤ r`. -/
theorem setExcess_le_iff : setExcess A B ≤ r ↔ ∀ x ∈ A, infEDist x B ≤ r := by
  rw [setExcess_def]
  simp only [iSup_le_iff]

/-- The set excess from a singleton `{x}` to `B` equals `infEDist x B`. -/
@[simp, grind =] lemma setExcess_singleton_left (x : α) (B : Set α) :
    setExcess {x} B = infEDist x B := by
  simp [setExcess_def]

/-- The set excess between two singletons `{x}` and `{y}` equals `edist x y`. -/
lemma setExcess_singleton (x y : α) :
    setExcess ({x} : Set α) {y} = edist x y := by
  simp

/-- Bounding `setExcess A B` by exhibiting a point in `B` within edistance `r` of each point in
`A`. -/
theorem setExcess_le_of_mem_edist (h : ∀ x ∈ A, ∃ y ∈ B, edist x y ≤ r) : setExcess A B ≤ r :=
  setExcess_le_iff.mpr fun x hx ↦
    let ⟨_, hy, hxy⟩ := h x hx
    (infEDist_le_edist_of_mem hy).trans hxy

/-- If `setExcess A B < r` and `x ∈ A`, then there exists `y ∈ B` with `edist x y < r`. -/
theorem exists_edist_lt_of_setExcess_lt (hx : x ∈ A) (h : setExcess A B < r) :
    ∃ y ∈ B, edist x y < r :=
  infEDist_lt_iff.mp ((infEDist_le_setExcess_of_mem hx).trans_lt h)

/-- Monotonicity of `Metric.setExcess` in the first set argument. -/
@[gcongr] theorem setExcess_mono_left {A₁ A₂ : Set α} (h : A₁ ⊆ A₂) :
    setExcess A₁ B ≤ setExcess A₂ B :=
  setExcess_le_iff.mpr fun _ hx ↦ infEDist_le_setExcess_of_mem (h hx)

/-- Antitonicity of `Metric.setExcess` in the second set argument. -/
@[gcongr] theorem setExcess_mono_right {B₁ B₂ : Set α} (h : B₁ ⊆ B₂) :
    setExcess A B₂ ≤ setExcess A B₁ :=
  setExcess_le_iff.mpr fun _ hx ↦ (infEDist_anti h).trans (infEDist_le_setExcess_of_mem hx)

/-- The infimum edistance to `B` is bounded above by the infimum edistance to `A` plus
`setExcess A B`. -/
theorem infEDist_le_infEDist_add_setExcess (x : α) (A B : Set α) :
    infEDist x B ≤ infEDist x A + setExcess A B :=
  ENNReal.le_of_forall_pos_le_add fun ε εpos h ↦ by
    have ε0 : (ε / 2 : ℝ≥0∞) ≠ 0 := by simpa [pos_iff_ne_zero] using εpos
    have hA : infEDist x A < infEDist x A + ε / 2 :=
      ENNReal.lt_add_right (ENNReal.add_lt_top.1 h).1.ne ε0
    obtain ⟨y, hyA, dxy⟩ := infEDist_lt_iff.mp hA
    have hAB : setExcess A B < setExcess A B + ε / 2 :=
      ENNReal.lt_add_right (ENNReal.add_lt_top.1 h).2.ne ε0
    obtain ⟨z, hzB, dyz⟩ := exists_edist_lt_of_setExcess_lt hyA hAB
    calc
      infEDist x B ≤ edist x z := infEDist_le_edist_of_mem hzB
      _ ≤ edist x y + edist y z := edist_triangle _ _ _
      _ ≤ infEDist x A + ε / 2 + (setExcess A B + ε / 2) := add_le_add dxy.le dyz.le
      _ = infEDist x A + setExcess A B + ε := by rw [add_add_add_comm, ENNReal.add_halves]

/-- Directed triangle inequality for `Metric.setExcess`. -/
theorem setExcess_triangle (A B C : Set α) : setExcess A C ≤ setExcess A B + setExcess B C :=
  setExcess_le_iff.mpr fun x hx ↦
    (infEDist_le_infEDist_add_setExcess x B C).trans <|
      add_le_add (infEDist_le_setExcess_of_mem hx) le_rfl

/-- The set excess from any set `A` to itself vanishes. -/
@[simp, grind =] lemma setExcess_self (A : Set α) : setExcess A A = 0 :=
  nonpos_iff_eq_zero.mp <| setExcess_le_iff.mpr fun _ hx ↦ (infEDist_zero_of_mem hx).le

/-- Set excess from `A` to `B` vanishes if and only if `A ⊆ closure B`. -/
theorem setExcess_eq_zero_iff_subset_closure : setExcess A B = 0 ↔ A ⊆ closure B := by
  simp only [← nonpos_iff_eq_zero, setExcess_le_iff, mem_closure_iff_infEDist_zero, subset_def]

/-- Inclusion `A ⊆ B` implies `setExcess A B = 0`. -/
theorem setExcess_eq_zero_of_subset (h : A ⊆ B) : setExcess A B = 0 :=
  setExcess_eq_zero_iff_subset_closure.mpr (h.trans subset_closure)

/-- For closed `B`, `setExcess A B = 0` holds if and only if `A ⊆ B`. -/
theorem setExcess_eq_zero_iff_of_isClosed (hB : IsClosed B) : setExcess A B = 0 ↔ A ⊆ B := by
  rw [setExcess_eq_zero_iff_subset_closure, hB.closure_eq]

/-- The Hausdorff edistance equals the maximum of the two directional set excesses. -/
theorem hausdorffEDist_eq_max_setExcess (A B : Set α) :
    hausdorffEDist A B = max (setExcess A B) (setExcess B A) := by
  rw [hausdorffEDist_def, setExcess_def, setExcess_def]

/-- Each directional set excess is bounded above by the Hausdorff edistance. -/
theorem setExcess_le_hausdorffEDist (A B : Set α) : setExcess A B ≤ hausdorffEDist A B := by
  rw [hausdorffEDist_eq_max_setExcess]
  exact le_max_left _ _

/-- `Metric.setExcess` is invariant under isometries. -/
theorem setExcess_image {β : Type*} [PseudoEMetricSpace β] {Φ : α → β} (hΦ : Isometry Φ)
    (A B : Set α) : setExcess (Φ '' A) (Φ '' B) = setExcess A B := by
  simp only [setExcess_def, iSup_image, infEDist_image hΦ]

/-- Replacing the left argument by its closure preserves `Metric.setExcess`. -/
@[simp] lemma setExcess_closure_left (A B : Set α) : setExcess (closure A) B = setExcess A B := by
  refine le_antisymm ?_ (setExcess_mono_left subset_closure)
  calc
    setExcess (closure A) B ≤ setExcess (closure A) A + setExcess A B := setExcess_triangle _ _ _
    _ = 0 + setExcess A B := by rw [setExcess_eq_zero_iff_subset_closure.mpr Subset.rfl]
    _ = setExcess A B := zero_add _

/-- Replacing the right argument by its closure preserves `Metric.setExcess`. -/
@[simp] lemma setExcess_closure_right (A B : Set α) : setExcess A (closure B) = setExcess A B := by
  simp only [setExcess_def, infEDist_closure]

/-- Replacing both arguments by their closures preserves `Metric.setExcess`. -/
theorem setExcess_closure (A B : Set α) : setExcess (closure A) (closure B) = setExcess A B := by
  rw [setExcess_closure_left, setExcess_closure_right]

/-- Set excess of a union `A₁ ∪ A₂` is the maximum of the individual excesses. -/
theorem setExcess_union_left (A₁ A₂ B : Set α) :
    setExcess (A₁ ∪ A₂) B = max (setExcess A₁ B) (setExcess A₂ B) := by
  simp only [setExcess_def, iSup_union]

/-- Set excess of an indexed union equals the supremum of the individual excesses. -/
theorem setExcess_iUnion_left {ι : Sort*} (A : ι → Set α) (B : Set α) :
    setExcess (⋃ i, A i) B = ⨆ i, setExcess (A i) B := by
  simp only [setExcess_def, iSup_iUnion]

end PseudoEMetric

/-! ### Finite and real-valued bridges in pseudometric spaces -/

section PseudoMetric
variable {α : Type*} [PseudoMetricSpace α] {x : α} {A B C : Set α}

/-- If `A` is bounded and `B` is nonempty in a pseudometric space, then `setExcess A B ≠ ⊤`. -/
theorem setExcess_ne_top_of_isBounded (hA : Bornology.IsBounded A) (hB : B.Nonempty) :
    setExcess A B ≠ ⊤ := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨R, hR⟩ := hA.subset_closedBall b
  have hle : setExcess A B ≤ ENNReal.ofReal R := setExcess_le_of_mem_edist fun x hx ↦
    ⟨b, hb, edist_dist x b ▸ ENNReal.ofReal_le_ofReal (hR hx)⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- If `A` is bounded and `B` is nonempty in a pseudometric space, then `setExcess A B < ⊤`. -/
theorem setExcess_lt_top_of_isBounded (hA : Bornology.IsBounded A) (hB : B.Nonempty) :
    setExcess A B < ⊤ :=
  lt_top_iff_ne_top.mpr (setExcess_ne_top_of_isBounded hA hB)

/-- `(Metric.setExcess A B).toReal` is always nonnegative. -/
theorem toReal_setExcess_nonneg (A B : Set α) : 0 ≤ (setExcess A B).toReal :=
  ENNReal.toReal_nonneg

/-- Bridge between `setExcess A B ≤ ENNReal.ofReal r` and `(setExcess A B).toReal ≤ r` when
`setExcess A B ≠ ⊤` and `0 ≤ r`. -/
theorem setExcess_le_ofReal_iff (hfin : setExcess A B ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    setExcess A B ≤ ENNReal.ofReal r ↔ (setExcess A B).toReal ≤ r :=
  ENNReal.le_ofReal_iff_toReal_le hfin hr

/-- For finite set excess and nonempty `B`, `(setExcess A B).toReal ≤ r` if and only if
`infDist x B ≤ r` for every `x ∈ A` (given `0 ≤ r`). -/
theorem toReal_setExcess_le_iff (hfin : setExcess A B ≠ ⊤) (hB : B.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    (setExcess A B).toReal ≤ r ↔ ∀ x ∈ A, infDist x B ≤ r := by
  rw [← setExcess_le_ofReal_iff hfin hr, setExcess_le_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [infDist, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hB) hr]

/-- Bounding `(setExcess A B).toReal` by exhibiting points in `B` within distance `r ≥ 0` of
every point in `A`. -/
theorem toReal_setExcess_le_of_mem_dist {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ r) : (setExcess A B).toReal ≤ r :=
  ENNReal.toReal_le_of_le_ofReal hr <|
    setExcess_le_of_mem_edist fun x hx ↦
      let ⟨y, hy, hxy⟩ := h x hx
      ⟨y, hy, edist_dist x y ▸ ENNReal.ofReal_le_ofReal hxy⟩

/-- Pointwise distance to `B` is bounded by `(setExcess A B).toReal` when `setExcess A B ≠ ⊤`. -/
theorem infDist_le_toReal_setExcess_of_mem (hx : x ∈ A) (hfin : setExcess A B ≠ ⊤) :
    infDist x B ≤ (setExcess A B).toReal :=
  ENNReal.toReal_mono hfin (infEDist_le_setExcess_of_mem hx)

/-- If `(setExcess A B).toReal < r` with `setExcess A B ≠ ⊤`, every `x ∈ A` has a point `y ∈ B`
with `dist x y < r`. -/
theorem exists_dist_lt_of_toReal_setExcess_lt (hx : x ∈ A) {r : ℝ} (hfin : setExcess A B ≠ ⊤)
    (hr : (setExcess A B).toReal < r) : ∃ y ∈ B, dist x y < r := by
  have hrpos : 0 < r := (toReal_setExcess_nonneg A B).trans_lt hr
  have hlt : setExcess A B < ENNReal.ofReal r := by
    rwa [← ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hrpos.le]
  obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_setExcess_lt hx hlt
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hrpos] at hxy
  exact ⟨y, hy, hxy⟩

/-- Real-valued triangle inequality for `(setExcess · ·).toReal` when both terms are finite. -/
theorem toReal_setExcess_triangle (hAB : setExcess A B ≠ ⊤) (hBC : setExcess B C ≠ ⊤) :
    (setExcess A C).toReal ≤ (setExcess A B).toReal + (setExcess B C).toReal :=
  ENNReal.toReal_le_add (setExcess_triangle A B C) hAB hBC

/-- Monotonicity of `(setExcess · ·).toReal` in the first set argument when the upper bound is
finite. -/
theorem toReal_setExcess_mono_left {A₁ A₂ : Set α} (h : A₁ ⊆ A₂) (hfin : setExcess A₂ B ≠ ⊤) :
    (setExcess A₁ B).toReal ≤ (setExcess A₂ B).toReal :=
  ENNReal.toReal_mono hfin (setExcess_mono_left h)

/-- Antitonicity of `(setExcess · ·).toReal` in the second set argument when the upper bound is
finite. -/
theorem toReal_setExcess_mono_right {B₁ B₂ : Set α} (h : B₁ ⊆ B₂) (hfin : setExcess A B₁ ≠ ⊤) :
    (setExcess A B₂).toReal ≤ (setExcess A B₁).toReal :=
  ENNReal.toReal_mono hfin (setExcess_mono_right h)

/-- Under `setExcess A B ≠ ⊤`, `(setExcess A B).toReal = 0` if and only if `A ⊆ closure B`. -/
theorem toReal_setExcess_eq_zero_iff_subset_closure (hfin : setExcess A B ≠ ⊤) :
    (setExcess A B).toReal = 0 ↔ A ⊆ closure B := by
  rw [← setExcess_eq_zero_iff_subset_closure, ENNReal.toReal_eq_zero_iff, or_iff_left hfin]

/-- Under finiteness of both excesses, `hausdorffDist A B` equals the maximum of the two real-valued
excesses. -/
theorem hausdorffDist_eq_max_toReal_setExcess (hAB : setExcess A B ≠ ⊤)
    (hBA : setExcess B A ≠ ⊤) :
    hausdorffDist A B = max (setExcess A B).toReal (setExcess B A).toReal := by
  rw [hausdorffDist, hausdorffEDist_eq_max_setExcess]
  rcases le_total (setExcess A B) (setExcess B A) with h | h
  · rw [max_eq_right h, max_eq_right (ENNReal.toReal_mono hBA h)]
  · rw [max_eq_left h, max_eq_left (ENNReal.toReal_mono hAB h)]

end PseudoMetric

/-! ### Translation invariance and positive homogeneity -/

section Invariance
variable {G α : Type*} [PseudoEMetricSpace α] [VAdd G α] [IsIsometricVAdd G α]

/-- Translating both sets by the same element preserves `Metric.setExcess`. -/
@[simp] lemma setExcess_vadd_vadd (v : G) (A B : Set α) :
    setExcess (v +ᵥ A) (v +ᵥ B) = setExcess A B := by
  rw [← Set.image_vadd, ← Set.image_vadd, setExcess_image (isometry_vadd α v)]

end Invariance

section AddAndSMul
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Translating both sets on the left by `{v}` preserves `Metric.setExcess`. -/
theorem setExcess_add_left (v : E) (A B : Set E) :
    setExcess ({v} + A) ({v} + B) = setExcess A B := by
  simp only [Set.singleton_add]
  exact setExcess_image (IsometryEquiv.addLeft v).isometry A B

/-- Translating both sets on the right by `{v}` preserves `Metric.setExcess`. -/
theorem setExcess_add_right (v : E) (A B : Set E) :
    setExcess (A + {v}) (B + {v}) = setExcess A B := by
  simp only [Set.add_singleton]
  exact setExcess_image (IsometryEquiv.addRight v).isometry A B

/-- Adding a common set `C` to both arguments does not increase `Metric.setExcess`. -/
theorem setExcess_add_le (A B C : Set E) : setExcess (A + C) (B + C) ≤ setExcess A B := by
  refine setExcess_le_iff.mpr fun z hz ↦ ?_
  obtain ⟨a, ha, c, hc, rfl⟩ := Set.mem_add.mp hz
  have hsub : B + {c} ⊆ B + C := Set.add_subset_add_left (Set.singleton_subset_iff.mpr hc)
  refine (infEDist_anti hsub).trans ?_
  rw [Set.add_singleton]
  have heq : infEDist (a + c) ((fun x ↦ x + c) '' B) = infEDist a B :=
    infEDist_image (IsometryEquiv.addRight c).isometry (x := a) (t := B)
  rw [heq]
  exact infEDist_le_setExcess_of_mem ha

/-- Scaling both sets by a nonzero scalar `c` scales `Metric.setExcess` by `‖c‖₊`. -/
theorem setExcess_smul₀ {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] {c : 𝕜} (hc : c ≠ 0)
    (A B : Set E) : setExcess (c • A) (c • B) = ‖c‖₊ • setExcess A B := by
  simp only [setExcess_def]
  rw [← Set.image_smul (a := c) (t := A), iSup_image]
  simp_rw [infEDist_smul₀ hc, ENNReal.smul_iSup]

/-- Positive homogeneity of `Metric.setExcess` for `0 < c` in a real seminormed space. -/
theorem setExcess_smul [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (A B : Set E) :
    setExcess (c • A) (c • B) = ENNReal.ofReal c * setExcess A B := by
  rw [setExcess_smul₀ hc.ne', ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal_eq_coe_nnreal hc.le]
  congr 1
  exact ENNReal.coe_inj.mpr (NNReal.coe_injective (by simp [hc.le]))

/-- Nonnegative homogeneity of `Metric.setExcess` when `B` is nonempty. -/
theorem setExcess_smul_of_nonneg [NormedSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) (A : Set E) {B : Set E}
    (hB : B.Nonempty) : setExcess (c • A) (c • B) = ENNReal.ofReal c * setExcess A B := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp only [ENNReal.ofReal_zero, zero_mul]
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · rw [Set.zero_smul_set hA, Set.zero_smul_set hB, setExcess_self]
  · exact setExcess_smul hcpos A B

/-- Real-valued positive homogeneity of `(Metric.setExcess · ·).toReal` when `B` is nonempty. -/
theorem toReal_setExcess_smul [NormedSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) (A : Set E) {B : Set E}
    (hB : B.Nonempty) :
    (setExcess (c • A) (c • B)).toReal = c * (setExcess A B).toReal := by
  rw [setExcess_smul_of_nonneg hc A hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

end AddAndSMul

/-! ### Ball-inclusion characterizations in real normed spaces -/

section BallCharacterization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set E}

private lemma mem_add_smul_ball_of_edist_lt {x y : E} {α : ℝ} (hα : 0 < α) (hy : y ∈ B)
    (hxy : edist x y < ENNReal.ofReal α) : x ∈ B + α • Metric.ball (0 : E) 1 := by
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hα] at hxy
  refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
  rw [_root_.smul_unitBall_of_pos hα, _root_.mem_ball_zero_iff]
  rwa [dist_eq_norm] at hxy

/-- If `setExcess A B < ENNReal.ofReal α`, then `A ⊆ B + α • Metric.ball (0 : E) 1`. -/
theorem subset_add_smul_ball_of_setExcess_lt {α : ℝ} (h : setExcess A B < ENNReal.ofReal α) :
    A ⊆ B + α • Metric.ball (0 : E) 1 := by
  have hα : 0 < α := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_setExcess_lt hx h
  exact mem_add_smul_ball_of_edist_lt hα hy hxy

/-- If `0 ≤ α` and `A ⊆ B + α • Metric.closedBall (0 : E) 1`, then
`setExcess A B ≤ ENNReal.ofReal α`. -/
theorem setExcess_le_ofReal_of_subset_add_smul_closedBall {α : ℝ} (hα : 0 ≤ α)
    (h : A ⊆ B + α • Metric.closedBall (0 : E) 1) : setExcess A B ≤ ENNReal.ofReal α := by
  refine setExcess_le_of_mem_edist fun x hx ↦ ?_
  obtain ⟨y, hy, z, hz, hyzx⟩ := Set.mem_add.mp (h hx)
  rw [_root_.smul_unitClosedBall_of_nonneg hα, _root_.mem_closedBall_zero_iff] at hz
  have hdist : dist x y ≤ α := by
    rw [dist_eq_norm, ← hyzx, add_sub_cancel_left]
    exact hz
  exact ⟨y, hy, edist_dist x y ▸ ENNReal.ofReal_le_ofReal hdist⟩

/-- If `0 < α` and `A ⊆ B + α • Metric.ball (0 : E) 1`, then `setExcess A B ≤ ENNReal.ofReal α`. -/
theorem setExcess_le_ofReal_of_subset_add_smul_ball {α : ℝ} (hα : 0 < α)
    (h : A ⊆ B + α • Metric.ball (0 : E) 1) : setExcess A B ≤ ENNReal.ofReal α :=
  setExcess_le_ofReal_of_subset_add_smul_closedBall hα.le <|
    h.trans (Set.add_subset_add_left (Set.smul_set_mono Metric.ball_subset_closedBall))

/-- Open-ball inclusion characterization of `setExcess A B < ENNReal.ofReal α`: strictly smaller
excess than `α` is equivalent to inclusion in `B + β • Metric.ball 0 1` for some `0 < β < α`. -/
theorem setExcess_lt_ofReal_iff_subset_add_ball {α : ℝ} :
    setExcess A B < ENNReal.ofReal α ↔
      ∃ β : ℝ, 0 < β ∧ β < α ∧ A ⊆ B + β • Metric.ball (0 : E) 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨β, hβpos, hβα, hsub⟩ ↦ ?_⟩
  · have hα : 0 < α := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
    have hfin : setExcess A B ≠ ⊤ := ne_top_of_lt h
    have htoReal : (setExcess A B).toReal < α := by
      rwa [← ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα.le] at h
    have hnonneg : 0 ≤ (setExcess A B).toReal := toReal_setExcess_nonneg A B
    have hβpos : 0 < ((setExcess A B).toReal + α) / 2 := by linarith
    have hβα : ((setExcess A B).toReal + α) / 2 < α := by linarith
    have hltβ : setExcess A B < ENNReal.ofReal (((setExcess A B).toReal + α) / 2) := by
      rw [← ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβpos.le]
      linarith
    exact ⟨((setExcess A B).toReal + α) / 2, hβpos, hβα,
      subset_add_smul_ball_of_setExcess_lt hltβ⟩
  · exact (setExcess_le_ofReal_of_subset_add_smul_ball hβpos hsub).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hβpos.trans hβα)).mpr hβα)

/-- From `setExcess A B ≤ ENNReal.ofReal α`, inclusion in `B + β • Metric.closedBall (0 : E) 1`
holds for every positive `β > α`. -/
theorem subset_add_smul_closedBall_of_setExcess_le {α β : ℝ} (hβ : 0 < β) (hαβ : α < β)
    (h : setExcess A B ≤ ENNReal.ofReal α) : A ⊆ B + β • Metric.closedBall (0 : E) 1 := by
  have hlt : setExcess A B < ENNReal.ofReal β :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hβ).mpr hαβ)
  exact (subset_add_smul_ball_of_setExcess_lt hlt).trans
    (Set.add_subset_add_left (Set.smul_set_mono Metric.ball_subset_closedBall))

private lemma subset_add_smul_closedBall_of_attains {α : ℝ} (hα : 0 ≤ α)
    (h : setExcess A B ≤ ENNReal.ofReal α)
    (hatt : B.Nonempty → ∀ x : E, ∃ y ∈ B, infDist x B = dist x y) :
    A ⊆ B + α • Metric.closedBall (0 : E) 1 := by
  intro x hx
  have hfin : setExcess A B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hBne : B.Nonempty := nonempty_of_setExcess_ne_top ⟨x, hx⟩ hfin
  obtain ⟨y, hyB, hyd⟩ := hatt hBne x
  have hle : dist x y ≤ α :=
    hyd.symm.trans_le <| (infDist_le_toReal_setExcess_of_mem hx hfin).trans
      ((setExcess_le_ofReal_iff hfin hα).mp h)
  refine ⟨y, hyB, x - y, ?_, add_sub_cancel y x⟩
  rw [_root_.smul_unitClosedBall_of_nonneg hα, _root_.mem_closedBall_zero_iff]
  rwa [dist_eq_norm] at hle

/-- When `B` is compact and `0 ≤ α`, `setExcess A B ≤ ENNReal.ofReal α` implies exact inclusion
`A ⊆ B + α • Metric.closedBall (0 : E) 1`. -/
theorem subset_add_smul_closedBall_of_setExcess_le_of_isCompact (hB : IsCompact B) {α : ℝ}
    (hα : 0 ≤ α) (h : setExcess A B ≤ ENNReal.ofReal α) :
    A ⊆ B + α • Metric.closedBall (0 : E) 1 :=
  subset_add_smul_closedBall_of_attains hα h (fun hBne x ↦ hB.exists_infDist_eq_dist hBne x)

/-- When `B` is closed in a proper normed space and `0 ≤ α`, `setExcess A B ≤ ENNReal.ofReal α`
implies exact inclusion `A ⊆ B + α • Metric.closedBall (0 : E) 1`. -/
theorem subset_add_smul_closedBall_of_setExcess_le_of_isClosed [ProperSpace E] (hB : IsClosed B)
    {α : ℝ} (hα : 0 ≤ α) (h : setExcess A B ≤ ENNReal.ofReal α) :
    A ⊆ B + α • Metric.closedBall (0 : E) 1 :=
  subset_add_smul_closedBall_of_attains hα h (fun hBne x ↦ hB.exists_infDist_eq_dist hBne x)

/-- Open-ball infimum characterization of `Metric.setExcess` in real normed spaces. -/
theorem setExcess_eq_sInf_ball (A B : Set E) :
    setExcess A B =
      ⨅ (α : ℝ) (_ : 0 < α) (_ : A ⊆ B + α • Metric.ball (0 : E) 1), ENNReal.ofReal α := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun α ↦ le_iInf fun hα ↦ le_iInf fun hsub ↦ ?_
    exact setExcess_le_ofReal_of_subset_add_smul_ball hα hsub
  · refine le_of_forall_gt fun w hw ↦ ?_
    obtain ⟨r, _, hr, hrw⟩ := ENNReal.lt_iff_exists_real_btwn.mp hw
    have hrpos : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
    have hsub : A ⊆ B + r • Metric.ball (0 : E) 1 := subset_add_smul_ball_of_setExcess_lt hr
    calc
      ⨅ (α : ℝ) (_ : 0 < α) (_ : A ⊆ B + α • Metric.ball (0 : E) 1), ENNReal.ofReal α
        ≤ ⨅ (_ : 0 < r) (_ : A ⊆ B + r • Metric.ball (0 : E) 1), ENNReal.ofReal r :=
            iInf_le _ r
      _ ≤ ⨅ (_ : A ⊆ B + r • Metric.ball (0 : E) 1), ENNReal.ofReal r := iInf_le _ hrpos
      _ ≤ ENNReal.ofReal r := iInf_le _ hsub
      _ < w := hrw

/-- Closed-ball infimum characterization of `Metric.setExcess` in real normed spaces. -/
theorem setExcess_eq_sInf_closedBall (A B : Set E) :
    setExcess A B =
      ⨅ (α : ℝ) (_ : 0 < α) (_ : A ⊆ B + α • Metric.closedBall (0 : E) 1), ENNReal.ofReal α := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun α ↦ le_iInf fun hα ↦ le_iInf fun hsub ↦ ?_
    exact setExcess_le_ofReal_of_subset_add_smul_closedBall hα.le hsub
  · refine le_of_forall_gt fun w hw ↦ ?_
    obtain ⟨r, _, hr, hrw⟩ := ENNReal.lt_iff_exists_real_btwn.mp hw
    have hrpos : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
    have hsub : A ⊆ B + r • Metric.closedBall (0 : E) 1 :=
      (subset_add_smul_ball_of_setExcess_lt hr).trans
        (Set.add_subset_add_left (Set.smul_set_mono Metric.ball_subset_closedBall))
    calc
      ⨅ (α : ℝ) (_ : 0 < α) (_ : A ⊆ B + α • Metric.closedBall (0 : E) 1), ENNReal.ofReal α
        ≤ ⨅ (_ : 0 < r) (_ : A ⊆ B + r • Metric.closedBall (0 : E) 1), ENNReal.ofReal r :=
            iInf_le _ r
      _ ≤ ⨅ (_ : A ⊆ B + r • Metric.closedBall (0 : E) 1), ENNReal.ofReal r := iInf_le _ hrpos
      _ ≤ ENNReal.ofReal r := iInf_le _ hsub
      _ < w := hrw

/-- Real-valued open-ball infimum formula for `(setExcess A B).toReal` when `setExcess A B ≠ ⊤`. -/
theorem toReal_setExcess_eq_sInf_ball (hfin : setExcess A B ≠ ⊤) :
    (setExcess A B).toReal =
      sInf {α : ℝ | 0 < α ∧ A ⊆ B + α • Metric.ball (0 : E) 1} := by
  let S : Set ℝ := {α : ℝ | 0 < α ∧ A ⊆ B + α • Metric.ball (0 : E) 1}
  refine (IsGLB.sInf_eq ?_).symm
  refine ⟨fun α hα ↦ (setExcess_le_ofReal_iff hfin hα.1.le).mp
    (setExcess_le_ofReal_of_subset_add_smul_ball hα.1 hα.2), fun c hc ↦ ?_⟩
  refine le_of_not_gt fun hgt ↦ ?_
  have hnonneg : 0 ≤ (setExcess A B).toReal := toReal_setExcess_nonneg A B
  have hαpos : 0 < ((setExcess A B).toReal + c) / 2 := by linarith
  have hlt : setExcess A B < ENNReal.ofReal (((setExcess A B).toReal + c) / 2) := by
    rw [← ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hαpos.le]
    linarith
  have hmem : ((setExcess A B).toReal + c) / 2 ∈ S :=
    ⟨hαpos, subset_add_smul_ball_of_setExcess_lt hlt⟩
  have hle : c ≤ ((setExcess A B).toReal + c) / 2 := hc hmem
  linarith

end BallCharacterization

/-! ### Conic excess identities relative to a proper cone -/

section TopologicalAddClosure
variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]

private lemma closure_add_closure_left (S T : Set E) :
    closure (closure S + T) = closure (S + T) := by
  refine subset_antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (Set.add_subset_add_right subset_closure))
  rintro _ ⟨x, hx, t, ht, rfl⟩
  have hcont : Continuous fun z : E ↦ z + t := continuous_add_const t
  have himg : (fun z : E ↦ z + t) '' S ⊆ S + T := by
    rintro _ ⟨s, hs, rfl⟩
    exact Set.add_mem_add hs ht
  exact closure_mono himg (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)

private lemma closure_add_closure_right (S T : Set E) :
    closure (S + closure T) = closure (S + T) := by
  simpa only [add_comm] using closure_add_closure_left T S

end TopologicalAddClosure

section ConicExcess
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set E}

/-- Adding a proper cone `K` to the left set does not change the excess into `B + K`. -/
theorem setExcess_add_cone_left (A B : Set E) (K : ProperCone ℝ E) :
    setExcess (A + (K : Set E)) (B + (K : Set E)) = setExcess A (B + (K : Set E)) := by
  refine le_antisymm ?_ (setExcess_mono_left fun a ha ↦ ⟨a, ha, 0, K.zero_mem, add_zero a⟩)
  refine setExcess_le_iff.mpr fun z hz ↦ ?_
  obtain ⟨a, ha, k, hk, rfl⟩ := Set.mem_add.mp hz
  have hsub : k +ᵥ (B + (K : Set E)) ⊆ B + (K : Set E) := by
    rintro _ ⟨y, ⟨b, hb, k', hk', rfl⟩, rfl⟩
    exact ⟨b, hb, k + k', K.add_mem hk hk', by simp [vadd_eq_add, add_left_comm]⟩
  calc
    infEDist (a + k) (B + (K : Set E))
      ≤ infEDist (k +ᵥ a) (k +ᵥ (B + (K : Set E))) := by
        rw [vadd_eq_add, add_comm k a]; exact infEDist_anti hsub
    _ = infEDist a (B + (K : Set E)) := infEDist_vadd _ _ _
    _ ≤ setExcess A (B + (K : Set E)) := infEDist_le_setExcess_of_mem ha

/-- If `A` is bounded from below by `M + K` for some bounded set `M` and `B` is nonempty, then
the cone excess `setExcess (A + K) (B + K)` is finite (`< ⊤`). -/
theorem setExcess_add_cone_lt_top_of_bounded {K : ProperCone ℝ E}
    (hA : ∃ M : Set E, Bornology.IsBounded M ∧ A ⊆ M + (K : Set E)) (hB : B.Nonempty) :
    setExcess (A + (K : Set E)) (B + (K : Set E)) < ⊤ := by
  obtain ⟨M, hM, hAM⟩ := hA
  have hBne : (B + (K : Set E)).Nonempty :=
    let ⟨b, hb⟩ := hB
    ⟨b, b, hb, 0, K.zero_mem, add_zero b⟩
  calc
    setExcess (A + (K : Set E)) (B + (K : Set E))
      = setExcess A (B + (K : Set E)) := setExcess_add_cone_left A B K
    _ ≤ setExcess (M + (K : Set E)) (B + (K : Set E)) := setExcess_mono_left hAM
    _ = setExcess M (B + (K : Set E)) := setExcess_add_cone_left M B K
    _ < ⊤ := setExcess_lt_top_of_isBounded hM hBne

/-- Replacing `B` by `closure B` inside `setExcess A (B + K)` leaves the excess unchanged. -/
theorem setExcess_add_cone_closure_right (A B : Set E) (K : ProperCone ℝ E) :
    setExcess A (closure B + (K : Set E)) = setExcess A (B + (K : Set E)) := by
  rw [← setExcess_closure_right, closure_add_closure_left, setExcess_closure_right]

/-- `setExcess A (closure (B + K))` equals `setExcess A (closure B + K)`. -/
theorem setExcess_closure_add_cone_right (A B : Set E) (K : ProperCone ℝ E) :
    setExcess A (closure (B + (K : Set E))) = setExcess A (closure B + (K : Set E)) := by
  rw [setExcess_closure_right, setExcess_add_cone_closure_right]

/-- Replacing both `A` and `B` by their closures inside `setExcess (A + K) (B + K)` recovers
`setExcess A (B + K)`. -/
theorem setExcess_closure_add_cone (A B : Set E) (K : ProperCone ℝ E) :
    setExcess (closure A + (K : Set E)) (closure B + (K : Set E)) =
      setExcess A (B + (K : Set E)) := by
  rw [setExcess_add_cone_left, setExcess_closure_left, setExcess_add_cone_closure_right]

/-- When `K` is a solid proper cone, replacing `K` by `interior K` in the target `B + K` leaves
`Metric.setExcess` unchanged. -/
theorem setExcess_add_interior_right {K : ProperCone ℝ E} (hK : K.IsSolid) (A B : Set E) :
    setExcess A (B + interior (K : Set E)) = setExcess A (B + (K : Set E)) := by
  rw [← setExcess_closure_right, ← setExcess_closure_right A (B + (K : Set E)),
    ← closure_add_closure_right, hK.closure_interior_eq]

/-- When `K` is a solid proper cone, replacing `K` by `interior K` on both sides of
`setExcess (A + K) (B + K)` recovers `setExcess A (B + K)`. -/
theorem setExcess_add_interior_eq {K : ProperCone ℝ E} (hK : K.IsSolid) (A B : Set E) :
    setExcess (A + interior (K : Set E)) (B + interior (K : Set E)) =
      setExcess A (B + (K : Set E)) := by
  rw [setExcess_add_interior_right hK, ← setExcess_closure_left, ← closure_add_closure_right,
    hK.closure_interior_eq, setExcess_closure_left, setExcess_add_cone_left]

end ConicExcess

/-! ### Nontrivial witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma norm_fin2_three_four :
    ‖(!₂[(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
  have hsq : ‖(!₂[(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [Real.norm_eq_abs]
  nlinarith [norm_nonneg (!₂[(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2))]

private lemma norm_fin2_eight_zero :
    ‖(!₂[(8 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 8 := by
  have hsq : ‖(!₂[(8 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 8 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [Real.norm_eq_abs]
  nlinarith [norm_nonneg (!₂[(8 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]

/-- Concrete asymmetric finite-excess witness on `ℝ`: `setExcess [0, 3] [0, 1] = 2` while
`setExcess [0, 1] [0, 3] = 0`. -/
theorem setExcess_Icc_real :
    setExcess (Set.Icc (0 : ℝ) 3) (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal 2 ∧
      setExcess (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 3) = 0 := by
  refine ⟨le_antisymm ?_ ?_, setExcess_eq_zero_of_subset (Set.Icc_subset_Icc_right (by norm_num))⟩
  · refine setExcess_le_of_mem_edist fun x hx ↦ ?_
    rcases le_or_gt x 1 with hx1 | hx1
    · refine ⟨x, ⟨hx.1, hx1⟩, by simp⟩
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx1.le)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hx.2])
  · refine le_trans ?_ (infEDist_le_setExcess_of_mem (x := (3 : ℝ)) ⟨by norm_num, by norm_num⟩)
    refine le_infEDist.mpr fun y hy ↦ ?_
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (by linarith [hy.2])]
    exact ENNReal.ofReal_le_ofReal (by linarith [hy.2])

/-- Concrete infinite-excess (`= ⊤`) witness between two nonempty subsets of `ℝ`: `[0, ∞)` and
`[0, 1]` are both nonempty, yet `setExcess [0, ∞) [0, 1] = ⊤`. -/
theorem setExcess_Ici_Icc_real :
    (Set.Ici (0 : ℝ)).Nonempty ∧ (Set.Icc (0 : ℝ) 1).Nonempty ∧
      setExcess (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1) = ⊤ := by
  refine ⟨⟨0, le_rfl⟩, ⟨0, le_rfl, zero_le_one⟩, eq_top_iff.mpr (le_of_forall_lt fun r hr ↦ ?_)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt r.toReal
  have hn' : r < ((n : ℕ) : ℝ≥0∞) := by
    rcases eq_or_ne r ⊤ with rfl | hne
    · exact absurd hr (lt_irrefl _)
    · exact (ENNReal.ofReal_toReal_eq_iff.mpr hne).symm.trans_lt <|
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hn)).mpr hn |>.trans_eq
          (by simp)
  have hmem : ((n + 1 : ℕ) : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg _
  have hinf : ((n : ℕ) : ℝ≥0∞) ≤ infEDist ((n + 1 : ℕ) : ℝ) (Set.Icc (0 : ℝ) 1) := by
    refine le_infEDist.mpr fun y hy ↦ ?_
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (by push_cast; linarith [hy.2])]
    simpa using ENNReal.ofReal_le_ofReal (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - y by
      push_cast; linarith [hy.2])
  exact hn'.trans_le (hinf.trans (infEDist_le_setExcess_of_mem hmem))

/-- Strict separation between `setExcess A B = 0` and `A ⊆ B`: `setExcess [0, 1] (0, 1) = 0`, yet
`¬ ([0, 1] ⊆ (0, 1))`. -/
theorem setExcess_Icc_Ioo_real :
    setExcess (Set.Icc (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) = 0 ∧
      ¬ Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨setExcess_eq_zero_iff_subset_closure.mpr ?_, fun h ↦ ?_⟩
  · rw [closure_Ioo zero_ne_one]
  · exact absurd (h ⟨le_rfl, zero_le_one⟩).1 (lt_irrefl 0)

/-- Planar cone-excess invariance witness in `EuclideanSpace ℝ (Fin 2)` relative to the solid
proper cone `K = ProperCone.nonnegOrthant (Fin 2)`: adding `K` strictly drops the excess from
`8` (`setExcess A B`) to `5`, which agrees across `A + K`, `closure A + K`, and `A + interior K`. -/
theorem setExcess_nonnegOrthant_witness :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), 0], !₂[11, 4]}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(3 : ℝ), 4]}
    let K := ProperCone.nonnegOrthant (Fin 2)
    setExcess A B = ENNReal.ofReal 8 ∧
      setExcess (A + (K : Set (EuclideanSpace ℝ (Fin 2))))
        (B + (K : Set (EuclideanSpace ℝ (Fin 2)))) = ENNReal.ofReal 5 ∧
      setExcess A (B + (K : Set (EuclideanSpace ℝ (Fin 2)))) = ENNReal.ofReal 5 ∧
      setExcess (closure A + (K : Set (EuclideanSpace ℝ (Fin 2))))
        (closure B + (K : Set (EuclideanSpace ℝ (Fin 2)))) = ENNReal.ofReal 5 ∧
      setExcess (A + interior (K : Set (EuclideanSpace ℝ (Fin 2))))
        (B + interior (K : Set (EuclideanSpace ℝ (Fin 2)))) = ENNReal.ofReal 5 := by
  intro A B K
  have h0_eq : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> simp
  have hd0 : dist (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[3, 4] = 5 := by
    rw [h0_eq, dist_zero_left, norm_fin2_three_four]
  have hd1 : dist (!₂[(11 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) !₂[3, 4] = 8 := by
    rw [dist_eq_norm]
    have heq : (!₂[(11 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) - !₂[3, 4] = !₂[8, 0] := by
      ext i; fin_cases i <;> norm_num
    rw [heq, norm_fin2_eight_zero]
  have hAB : setExcess A B = ENNReal.ofReal 8 := by
    refine le_antisymm ?_ ?_
    · refine setExcess_le_iff.mpr fun x hx ↦ ?_
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [show B = {!₂[(3 : ℝ), 4]} from rfl, infEDist_singleton, edist_dist, hd0]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [show B = {!₂[(3 : ℝ), 4]} from rfl, infEDist_singleton, edist_dist, hd1]
    · have h11A : (!₂[(11 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) ∈ A :=
        Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have h8 := infEDist_le_setExcess_of_mem (B := B) h11A
      rwa [show B = {!₂[(3 : ℝ), 4]} from rfl, infEDist_singleton, edist_dist, hd1] at h8
  have h11_mem : (!₂[(11 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) ∈ B + (K : Set _) := by
    refine ⟨!₂[3, 4], rfl, !₂[8, 0], ?_, ?_⟩
    · change !₂[8, 0] ∈ ProperCone.nonnegOrthant (Fin 2)
      rw [ProperCone.mem_nonnegOrthant_iff]; intro i; fin_cases i <;> norm_num
    · ext i; fin_cases i <;> norm_num
  have h34_mem : (!₂[(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) ∈ B + (K : Set _) :=
    ⟨!₂[3, 4], rfl, 0, K.zero_mem, add_zero _⟩
  have hcone : setExcess A (B + (K : Set (EuclideanSpace ℝ (Fin 2)))) = ENNReal.ofReal 5 := by
    refine le_antisymm ?_ ?_
    · refine setExcess_le_iff.mpr fun x hx ↦ ?_
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · calc
          infEDist (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) (B + (K : Set _))
            ≤ edist !₂[0, 0] !₂[3, 4] := infEDist_le_edist_of_mem h34_mem
          _ = ENNReal.ofReal 5 := by rw [edist_dist, hd0]
      · rw [infEDist_zero_of_mem h11_mem]
        exact bot_le
    · have h0A : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ A := Set.mem_insert _ _
      refine le_trans ?_ (infEDist_le_setExcess_of_mem h0A)
      refine le_infEDist.mpr fun y hy ↦ ?_
      obtain ⟨b, hb, k, hk, rfl⟩ := Set.mem_add.mp hy
      rw [Set.mem_singleton_iff] at hb; subst hb
      change k ∈ ProperCone.nonnegOrthant (Fin 2) at hk
      rw [ProperCone.mem_nonnegOrthant_iff] at hk
      have hk0 : 0 ≤ k.ofLp 0 := hk 0
      have hk1 : 0 ≤ k.ofLp 1 := hk 1
      let v : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 4] + k
      have hv0 : 3 ≤ v.ofLp 0 := by change 3 + k.ofLp 0 ≥ 3; linarith
      have hv1 : 4 ≤ v.ofLp 1 := by change 4 + k.ofLp 1 ≥ 4; linarith
      have hsq_sum : (5 : ℝ) ^ 2 ≤ v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by nlinarith
      have hsq : (5 : ℝ) ^ 2 ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) v ^ 2 := by
        rw [dist_zero_left, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        exact hsq_sum
      have hle : (5 : ℝ) ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) v := by
        nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := v)]
      rw [h0_eq, edist_dist]
      exact ENNReal.ofReal_le_ofReal hle
  have hKsolid : K.IsSolid := (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSolid
  exact ⟨hAB, by rw [setExcess_add_cone_left, hcone], hcone,
    by rw [setExcess_closure_add_cone, hcone], by rw [setExcess_add_interior_eq hKsolid, hcone]⟩

/-- The cone sum `{!₂[0, 0], !₂[11, 4]} + ProperCone.nonnegOrthant (Fin 2)` is unbounded in
`EuclideanSpace ℝ (Fin 2)`, yet has finite cone excess by `setExcess_add_cone_lt_top_of_bounded`. -/
theorem not_isBounded_add_nonnegOrthant_witness :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), 0], !₂[11, 4]}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(3 : ℝ), 4]}
    let K := ProperCone.nonnegOrthant (Fin 2)
    ¬ Bornology.IsBounded (A + (K : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      setExcess (A + (K : Set (EuclideanSpace ℝ (Fin 2))))
        (B + (K : Set (EuclideanSpace ℝ (Fin 2)))) < ⊤ := by
  intro A B K
  refine ⟨fun hbdd ↦ ?_, setExcess_add_cone_lt_top_of_bounded
    ⟨A, (Set.Finite.insert _ (Set.finite_singleton _)).isBounded,
      fun a ha ↦ ⟨a, ha, 0, K.zero_mem, add_zero a⟩⟩ ⟨!₂[3, 4], rfl⟩⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(n : ℝ), 0]
  have hvK : v ∈ K := by
    change v ∈ ProperCone.nonnegOrthant (Fin 2)
    rw [ProperCone.mem_nonnegOrthant_iff]; intro i; fin_cases i
    · exact Nat.cast_nonneg n
    · exact le_rfl
  have hv : v ∈ A + (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨!₂[0, 0], by simp [A], v, hvK, by ext i; fin_cases i <;> simp [v]⟩
  have hnorm : ‖v‖ = (n : ℝ) := by
    have hsq : ‖v‖ ^ 2 = (n : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v]
    nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) n]
  have hle := hR hv
  rw [Metric.mem_closedBall, dist_zero_right, hnorm] at hle
  linarith

end Witnesses

end

end Metric
