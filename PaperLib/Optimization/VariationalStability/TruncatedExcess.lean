module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Extended Excess, Truncated Hausdorff Distance, and Quantitative Variational Error Bounds

This module develops asymmetric extended excess (`Metric.edistExcess`), truncated asymmetric
excess (`Metric.truncEdistExcess`), and truncated Hausdorff distance (`Metric.truncHausdorffEDist`)
on pseudometric and pseudo-emetric spaces, preserving the canonical `ℝ≥0∞` variational boundary
conventions $\mathrm{dist}(x, \emptyset) = \infty$, $\mathrm{exs}(\emptyset; D) = 0$, and
$\mathrm{exs}(C; \emptyset) = \infty$ for $C \neq \emptyset$.

## Main declarations

- `Metric.edistExcess`, `Metric.edistExcess_trichotomy`, `Metric.edistExcess_triangle`,
  `Metric.edistExcess_eq_zero_iff_subset_closure`, `IsClosed.edistExcess_eq_zero_iff`,
  `Metric.exists_edist_le_edistExcess`: asymmetric extended excess and attainment calculus.
- `Metric.truncEdistExcess`, `Metric.truncHausdorffEDist`, `Metric.truncHausdorffEDist_le_iff`,
  `Metric.truncHausdorffEDist_mono_radius`, `Metric.truncHausdorffEDist_le_hausdorffEDist`:
  truncated excess and truncated Hausdorff distance relative to `closedBall 0 ρ`.
- `Metric.truncEdistExcess_dom_le_of_lt`, `Metric.truncEdistExcess_dom_dist_le_of_lt`,
  `Metric.truncEdistExcess_dom_le_of_isClosed`, `Metric.truncEdistExcess_dom_dist_le_of_isClosed`,
  `Metric.truncEdistExcess_zeroMem_le_of_isClosed`: quantitative solution-set error bounds.
- `Metric.truncHausdorffEDist_epigraph_le`, `Metric.truncHausdorffEDist_epigraph_le_ofReal`,
  `Metric.truncHausdorffEDist_epigraph_ereal_le_ofReal`: epigraphical uniform-supremum bounds.
- `Metric.exists_edistExcess_ne_hausdorffEDist_witness`,
  `Metric.exists_truncHausdorffEDist_lt_top_hausdorffEDist_eq_top_witness`: `[Nontrivial]`
  asymmetry and unbounded-ray truncation witnesses on real normed spaces.

## References

* Johannes O. Royset, *Consistent approximations in composite optimization*, arXiv:2201.05250
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Asymmetric Extended Excess -/

section EdistExcess

variable {α : Type*} [PseudoEMetricSpace α]

/-- Asymmetric extended excess $\mathrm{exs}(C; D) = \sup_{x \in C} \mathrm{infEDist}(x, D)$
between subsets `C` and `D` of a pseudo-emetric space, valued in `ℝ≥0∞`. -/
noncomputable def edistExcess (C D : Set α) : ℝ≥0∞ := ⨆ x ∈ C, infEDist x D

/-- Definitional unfolding of `Metric.edistExcess`. -/
theorem edistExcess_def (C D : Set α) : edistExcess C D = ⨆ x ∈ C, infEDist x D := rfl

/-- The excess of the empty set over any target set is `0`. -/
@[simp] theorem edistExcess_empty_left (D : Set α) : edistExcess ∅ D = 0 := by
  simp [edistExcess_def]

/-- The point-to-set extended distance from any `x ∈ C` to `D` is at most `edistExcess C D`. -/
theorem infEDist_le_edistExcess {C D : Set α} {x : α} (hx : x ∈ C) :
    infEDist x D ≤ edistExcess C D := le_iSup₂ (f := fun y _ ↦ infEDist y D) x hx

/-- The excess of a nonempty set over the empty set is `⊤`. -/
theorem edistExcess_empty_right_of_nonempty {C : Set α} (hC : C.Nonempty) : edistExcess C ∅ = ⊤ :=
  let ⟨_, hx⟩ := hC; top_unique (by simpa using infEDist_le_edistExcess (D := ∅) hx)

/-- The excess of `C` over the empty set vanishes if and only if `C` is empty. -/
@[simp] theorem edistExcess_empty_right_iff {C : Set α} : edistExcess C ∅ = 0 ↔ C = ∅ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · rfl
    · exact absurd (edistExcess_empty_right_of_nonempty hne ▸ h) ENNReal.top_ne_zero
  · rintro rfl; exact edistExcess_empty_left ∅

/-- The excess of `C` over the empty set equals `⊤` if and only if `C` is nonempty. -/
@[simp] theorem edistExcess_empty_right_eq_top_iff {C : Set α} :
    edistExcess C ∅ = ⊤ ↔ C.Nonempty :=
  ⟨fun h ↦ ne_empty_iff_nonempty.1 fun hC ↦ by simp [hC] at h, edistExcess_empty_right_of_nonempty⟩

/-- `edistExcess C D` equals the subtype supremum-infimum of pairwise extended distances. -/
theorem edistExcess_eq_iSup_subtype (C D : Set α) :
    edistExcess C D = ⨆ x : C, ⨅ y : D, edist x.val y.val := by
  simp_rw [edistExcess_def, infEDist, iSup_subtype', iInf_subtype']

/-- Upper-bound universal property of `Metric.edistExcess`. -/
@[simp, grind =] theorem edistExcess_le_iff {C D : Set α} {r : ℝ≥0∞} :
    edistExcess C D ≤ r ↔ ∀ x ∈ C, infEDist x D ≤ r := iSup₂_le_iff

/-- If `C ⊆ D`, the excess of `C` over `D` vanishes. -/
theorem edistExcess_of_subset {C D : Set α} (h : C ⊆ D) : edistExcess C D = 0 := by
  rw [← nonpos_iff_eq_zero, edistExcess_le_iff]
  exact fun x hx ↦ (infEDist_zero_of_mem (h hx)).le

/-- The excess of any set over itself vanishes. -/
@[simp] theorem edistExcess_self (C : Set α) : edistExcess C C = 0 :=
  edistExcess_of_subset Subset.rfl

/-- Strict upper bounds on `edistExcess C D` yield approximating points in `D` for each `x ∈ C`. -/
theorem exists_edist_lt_of_edistExcess_lt {C D : Set α} {r : ℝ≥0∞} {x : α}
    (hx : x ∈ C) (h : edistExcess C D < r) : ∃ y ∈ D, edist x y < r :=
  infEDist_lt_iff.1 ((infEDist_le_edistExcess hx).trans_lt h)

/-- Left monotonicity of `Metric.edistExcess` under set inclusion. -/
theorem edistExcess_mono_left {C₁ C₂ D : Set α} (h : C₁ ⊆ C₂) :
    edistExcess C₁ D ≤ edistExcess C₂ D :=
  edistExcess_le_iff.2 fun _ hx ↦ infEDist_le_edistExcess (h hx)

/-- Right antitonicity of `Metric.edistExcess` under set inclusion. -/
theorem edistExcess_mono_right {C D₁ D₂ : Set α} (h : D₁ ⊆ D₂) :
    edistExcess C D₂ ≤ edistExcess C D₁ :=
  edistExcess_le_iff.2 fun _ hx ↦ (infEDist_anti h).trans (infEDist_le_edistExcess hx)

/-- Standard Hausdorff extended distance is the maximum of the two asymmetric excesses. -/
theorem hausdorffEDist_eq_max_edistExcess (C D : Set α) :
    hausdorffEDist C D = max (edistExcess C D) (edistExcess D C) := by rw [hausdorffEDist_def]; rfl

/-- `edistExcess C D` is bounded above by `hausdorffEDist C D`. -/
theorem edistExcess_le_hausdorffEDist_left (C D : Set α) :
    edistExcess C D ≤ hausdorffEDist C D := by
  rw [hausdorffEDist_eq_max_edistExcess]; exact le_max_left _ _

/-- `edistExcess D C` is bounded above by `hausdorffEDist C D`. -/
theorem edistExcess_le_hausdorffEDist_right (C D : Set α) :
    edistExcess D C ≤ hausdorffEDist C D := by
  rw [hausdorffEDist_eq_max_edistExcess]; exact le_max_right _ _

/-- Point-to-set extended distance satisfies the one-sided excess triangle inequality. -/
theorem infEDist_le_infEDist_add_edistExcess {x : α} {D E : Set α} :
    infEDist x E ≤ infEDist x D + edistExcess D E := by
  calc infEDist x E ≤ ⨅ y ∈ D, (edist x y + edistExcess D E) :=
        le_iInf₂ fun y hy ↦ infEDist_le_edist_add_infEDist.trans
          (add_le_add le_rfl (infEDist_le_edistExcess hy))
    _ = infEDist x D + edistExcess D E := by rw [infEDist]; simp only [ENNReal.iInf_add]

/-- Asymmetric triangle inequality for `Metric.edistExcess`. -/
theorem edistExcess_triangle (C D E : Set α) :
    edistExcess C E ≤ edistExcess C D + edistExcess D E :=
  edistExcess_le_iff.2 fun _ hx ↦ infEDist_le_infEDist_add_edistExcess.trans
    (add_le_add (infEDist_le_edistExcess hx) le_rfl)

/-- Taking the closure of the right-hand set leaves `edistExcess` unchanged. -/
theorem edistExcess_closure_right (C D : Set α) : edistExcess C (closure D) = edistExcess C D := by
  simp_rw [edistExcess_def, infEDist_closure]

/-- Taking the closure of the left-hand set leaves `edistExcess` unchanged. -/
theorem edistExcess_closure_left (C D : Set α) : edistExcess (closure C) D = edistExcess C D :=
  le_antisymm (edistExcess_le_iff.2 <|
    (isClosed_le continuous_infEDist continuous_const).closure_subset_iff.2
      fun _ hx ↦ infEDist_le_edistExcess hx) (edistExcess_mono_left subset_closure)

/-- Zero asymmetric excess characterizes containment in the closure of the target set. -/
theorem edistExcess_eq_zero_iff_subset_closure {C D : Set α} :
    edistExcess C D = 0 ↔ C ⊆ closure D := by
  rw [← nonpos_iff_eq_zero, edistExcess_le_iff]
  simp_rw [nonpos_iff_eq_zero, ← mem_closure_iff_infEDist_zero, subset_def]

end EdistExcess

end Metric

namespace IsClosed

/-- When `D` is closed, `edistExcess C D = 0` holds if and only if `C ⊆ D`. -/
theorem edistExcess_eq_zero_iff {α : Type*} [PseudoEMetricSpace α] {C D : Set α}
    (hD : IsClosed D) : Metric.edistExcess C D = 0 ↔ C ⊆ D := by
  rw [Metric.edistExcess_eq_zero_iff_subset_closure, hD.closure_eq]

end IsClosed

namespace Metric

section EdistExcessPseudoMetric

variable {α : Type*} [PseudoMetricSpace α]

/-- When `D` is nonempty in a pseudometric space, `edistExcess C D` is the supremum over `C` of
`ENNReal.ofReal (infDist x D)`. -/
theorem edistExcess_eq_iSup_ofReal_infDist (C : Set α) {D : Set α} (hD : D.Nonempty) :
    edistExcess C D = ⨆ x ∈ C, ENNReal.ofReal (infDist x D) :=
  iSup_congr fun x ↦ iSup_congr fun _ ↦ by rw [infDist, ENNReal.ofReal_toReal (infEDist_ne_top hD)]

/-- Three-way piecewise characterization of `edistExcess C D` in a pseudometric space. -/
theorem edistExcess_trichotomy (C D : Set α) :
    (C = ∅ ∧ edistExcess C D = 0) ∨ (C.Nonempty ∧ D = ∅ ∧ edistExcess C D = ⊤) ∨
      (C.Nonempty ∧ D.Nonempty ∧
        edistExcess C D = ⨆ x : C, ENNReal.ofReal (infDist x.val D)) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · exact Or.inl ⟨rfl, edistExcess_empty_left D⟩
  · rcases D.eq_empty_or_nonempty with rfl | hD
    · exact Or.inr (Or.inl ⟨hC, rfl, edistExcess_empty_right_of_nonempty hC⟩)
    · exact Or.inr (Or.inr ⟨hC, hD, by rw [edistExcess_eq_iSup_ofReal_infDist C hD, iSup_subtype']⟩)

private lemma exists_infEDist_eq_edist_of_isClosed [ProperSpace α] {D : Set α}
    (hD : IsClosed D) (hne : D.Nonempty) (x : α) : ∃ y ∈ D, infEDist x D = edist x y := by
  obtain ⟨y, hyD, hyd⟩ := hD.exists_infDist_eq_dist hne x
  exact ⟨y, hyD, by rw [edist_dist, ← hyd, infDist, ENNReal.ofReal_toReal (infEDist_ne_top hne)]⟩

/-- Attainment of `edistExcess` in a proper pseudometric space for closed `D` and `x ∈ C` when
`edistExcess C D < ⊤` (which forces `D.Nonempty`). -/
theorem exists_edist_le_edistExcess [ProperSpace α] {C D : Set α} (hD : IsClosed D)
    {x : α} (hx : x ∈ C) (hfin : edistExcess C D < ⊤) : ∃ y ∈ D, edist x y ≤ edistExcess C D := by
  have hx_lt : infEDist x D < ⊤ := (infEDist_le_edistExcess hx).trans_lt hfin
  obtain ⟨y, hyD, hyeq⟩ := exists_infEDist_eq_edist_of_isClosed hD
    (ne_empty_iff_nonempty.1 (infEDist_eq_top_iff.not.1 hx_lt.ne)) x
  exact ⟨y, hyD, hyeq ▸ infEDist_le_edistExcess hx⟩

/-- Real-distance form of `exists_edist_le_edistExcess` in a proper pseudometric space. -/
theorem exists_dist_le_toReal_edistExcess [ProperSpace α] {C D : Set α} (hD : IsClosed D)
    {x : α} (hx : x ∈ C) (hfin : edistExcess C D < ⊤) :
    ∃ y ∈ D, dist x y ≤ (edistExcess C D).toReal :=
  let ⟨y, hyD, hle⟩ := exists_edist_le_edistExcess hD hx hfin
  ⟨y, hyD, dist_edist x y ▸ ENNReal.toReal_mono hfin.ne hle⟩

end EdistExcessPseudoMetric

/-! ### Truncated Excess and Truncated Hausdorff Distance -/

section TruncatedExcess

variable {α : Type*} [PseudoMetricSpace α] [Zero α]

/-- Truncated asymmetric excess `edistExcess (C ∩ closedBall 0 ρ) D` at radius `ρ : ℝ`. -/
noncomputable def truncEdistExcess (ρ : ℝ) (C D : Set α) : ℝ≥0∞ :=
  edistExcess (C ∩ closedBall 0 ρ) D

/-- Definitional unfolding of `Metric.truncEdistExcess`. -/
theorem truncEdistExcess_def (ρ : ℝ) (C D : Set α) :
    truncEdistExcess ρ C D = edistExcess (C ∩ closedBall 0 ρ) D := rfl

/-- The truncated excess of the empty set over any target set is `0`. -/
@[simp] theorem truncEdistExcess_empty_left (ρ : ℝ) (D : Set α) : truncEdistExcess ρ ∅ D = 0 := by
  simp [truncEdistExcess_def]

/-- For negative truncation radius `ρ < 0`, `truncEdistExcess ρ C D = 0`. -/
theorem truncEdistExcess_of_neg {ρ : ℝ} (hρ : ρ < 0) (C D : Set α) :
    truncEdistExcess ρ C D = 0 := by simp [truncEdistExcess_def, closedBall_eq_empty.2 hρ]

/-- If `C ∩ closedBall 0 ρ ⊆ D`, then `truncEdistExcess ρ C D = 0`. -/
theorem truncEdistExcess_of_subset {ρ : ℝ} {C D : Set α} (h : C ∩ closedBall 0 ρ ⊆ D) :
    truncEdistExcess ρ C D = 0 := edistExcess_of_subset h

/-- The truncated excess of any set over itself vanishes. -/
@[simp] theorem truncEdistExcess_self (ρ : ℝ) (C : Set α) : truncEdistExcess ρ C C = 0 :=
  truncEdistExcess_of_subset inter_subset_left

/-- For any `x ∈ C` within distance `ρ` of `0`, `infEDist x D ≤ truncEdistExcess ρ C D`. -/
theorem infEDist_le_truncEdistExcess {ρ : ℝ} {C D : Set α} {x : α}
    (hx : x ∈ C) (hρ : dist x 0 ≤ ρ) : infEDist x D ≤ truncEdistExcess ρ C D :=
  infEDist_le_edistExcess ⟨hx, mem_closedBall.2 hρ⟩

/-- Upper-bound characterization of `Metric.truncEdistExcess`. -/
@[simp, grind =] theorem truncEdistExcess_le_iff {ρ : ℝ} {C D : Set α} {r : ℝ≥0∞} :
    truncEdistExcess ρ C D ≤ r ↔ ∀ x ∈ C, dist x 0 ≤ ρ → infEDist x D ≤ r := by
  rw [truncEdistExcess_def, edistExcess_le_iff]; simp only [mem_inter_iff, mem_closedBall, and_imp]

/-- Monotonicity of `truncEdistExcess` in the truncation radius `ρ`. -/
theorem truncEdistExcess_mono_radius {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (C D : Set α) :
    truncEdistExcess ρ₁ C D ≤ truncEdistExcess ρ₂ C D :=
  edistExcess_mono_left (inter_subset_inter_right C (closedBall_subset_closedBall hρ))

/-- Left monotonicity of `truncEdistExcess` under set inclusion. -/
theorem truncEdistExcess_mono_left {ρ : ℝ} {C₁ C₂ D : Set α} (h : C₁ ⊆ C₂) :
    truncEdistExcess ρ C₁ D ≤ truncEdistExcess ρ C₂ D :=
  edistExcess_mono_left (inter_subset_inter_left _ h)

/-- Right antitonicity of `truncEdistExcess` under set inclusion. -/
theorem truncEdistExcess_mono_right {ρ : ℝ} {C D₁ D₂ : Set α} (h : D₁ ⊆ D₂) :
    truncEdistExcess ρ C D₂ ≤ truncEdistExcess ρ C D₁ := edistExcess_mono_right h

/-- `truncEdistExcess ρ C D` never exceeds `edistExcess C D`. -/
theorem truncEdistExcess_le_edistExcess (ρ : ℝ) (C D : Set α) :
    truncEdistExcess ρ C D ≤ edistExcess C D := edistExcess_mono_left inter_subset_left

/-- Mixed triangle inequality combining `truncEdistExcess` and `edistExcess`. -/
theorem truncEdistExcess_triangle_edistExcess (ρ : ℝ) (C D E : Set α) :
    truncEdistExcess ρ C E ≤ truncEdistExcess ρ C D + edistExcess D E :=
  edistExcess_triangle (C ∩ closedBall 0 ρ) D E

/-- Zero truncated excess characterizes containment of `C ∩ closedBall 0 ρ` in `closure D`. -/
theorem truncEdistExcess_eq_zero_iff_subset_closure {ρ : ℝ} {C D : Set α} :
    truncEdistExcess ρ C D = 0 ↔ C ∩ closedBall 0 ρ ⊆ closure D :=
  edistExcess_eq_zero_iff_subset_closure

end TruncatedExcess

end Metric

namespace IsClosed

/-- When `D` is closed, `truncEdistExcess ρ C D = 0` holds iff `C ∩ closedBall 0 ρ ⊆ D`. -/
theorem truncEdistExcess_eq_zero_iff {α : Type*} [PseudoMetricSpace α] [Zero α]
    {ρ : ℝ} {C D : Set α} (hD : IsClosed D) :
    Metric.truncEdistExcess ρ C D = 0 ↔ C ∩ Metric.closedBall 0 ρ ⊆ D := hD.edistExcess_eq_zero_iff

end IsClosed

namespace Metric

section TruncatedExcessMore

variable {α : Type*} [PseudoMetricSpace α] [Zero α]

/-- Attainment of `truncEdistExcess` in a proper pseudometric space for closed `D`. -/
theorem exists_edist_le_truncEdistExcess [ProperSpace α] {ρ : ℝ} {C D : Set α}
    (hD : IsClosed D) {x : α} (hx : x ∈ C) (hxρ : dist x 0 ≤ ρ)
    (hfin : truncEdistExcess ρ C D < ⊤) : ∃ y ∈ D, edist x y ≤ truncEdistExcess ρ C D :=
  exists_edist_le_edistExcess hD ⟨hx, mem_closedBall.2 hxρ⟩ hfin

/-- Truncated Hausdorff distance $\hat{d}_\rho(C, D) =
\max\{\mathrm{exs}_\rho(C; D), \mathrm{exs}_\rho(D; C)\}$ at radius `ρ : ℝ`, valued in `ℝ≥0∞`. -/
noncomputable def truncHausdorffEDist (ρ : ℝ) (C D : Set α) : ℝ≥0∞ :=
  max (truncEdistExcess ρ C D) (truncEdistExcess ρ D C)

/-- Definitional unfolding of `Metric.truncHausdorffEDist`. -/
theorem truncHausdorffEDist_def (ρ : ℝ) (C D : Set α) :
    truncHausdorffEDist ρ C D = max (truncEdistExcess ρ C D) (truncEdistExcess ρ D C) := rfl

/-- Symmetry of `Metric.truncHausdorffEDist`. -/
theorem truncHausdorffEDist_comm (ρ : ℝ) (C D : Set α) :
    truncHausdorffEDist ρ C D = truncHausdorffEDist ρ D C := max_comm _ _

/-- The truncated Hausdorff distance from a set to itself vanishes. -/
@[simp] theorem truncHausdorffEDist_self (ρ : ℝ) (C : Set α) : truncHausdorffEDist ρ C C = 0 := by
  simp [truncHausdorffEDist_def]

/-- For negative truncation radius `ρ < 0`, `truncHausdorffEDist ρ C D = 0`. -/
theorem truncHausdorffEDist_of_neg {ρ : ℝ} (hρ : ρ < 0) (C D : Set α) :
    truncHausdorffEDist ρ C D = 0 := by simp [truncHausdorffEDist_def, truncEdistExcess_of_neg hρ]

/-- `truncEdistExcess ρ C D` is bounded above by `truncHausdorffEDist ρ C D`. -/
theorem truncEdistExcess_le_truncHausdorffEDist_left (ρ : ℝ) (C D : Set α) :
    truncEdistExcess ρ C D ≤ truncHausdorffEDist ρ C D := le_max_left _ _

/-- `truncEdistExcess ρ D C` is bounded above by `truncHausdorffEDist ρ C D`. -/
theorem truncEdistExcess_le_truncHausdorffEDist_right (ρ : ℝ) (C D : Set α) :
    truncEdistExcess ρ D C ≤ truncHausdorffEDist ρ C D := le_max_right _ _

/-- Splitting characterization of `truncHausdorffEDist ρ C D ≤ r` in terms of `truncEdistExcess`. -/
theorem truncHausdorffEDist_le_iff_truncEdistExcess {ρ : ℝ} {C D : Set α} {r : ℝ≥0∞} :
    truncHausdorffEDist ρ C D ≤ r ↔
      truncEdistExcess ρ C D ≤ r ∧ truncEdistExcess ρ D C ≤ r := max_le_iff

/-- Pointwise upper-bound characterization of `Metric.truncHausdorffEDist`. -/
@[simp, grind =] theorem truncHausdorffEDist_le_iff {ρ : ℝ} {C D : Set α} {r : ℝ≥0∞} :
    truncHausdorffEDist ρ C D ≤ r ↔
      (∀ x ∈ C, dist x 0 ≤ ρ → infEDist x D ≤ r) ∧
      (∀ x ∈ D, dist x 0 ≤ ρ → infEDist x C ≤ r) := by
  rw [truncHausdorffEDist_def, max_le_iff, truncEdistExcess_le_iff, truncEdistExcess_le_iff]

/-- Monotonicity of `truncHausdorffEDist` in the truncation radius `ρ`. -/
theorem truncHausdorffEDist_mono_radius {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (C D : Set α) :
    truncHausdorffEDist ρ₁ C D ≤ truncHausdorffEDist ρ₂ C D :=
  max_le_max (truncEdistExcess_mono_radius hρ C D) (truncEdistExcess_mono_radius hρ D C)

/-- `truncHausdorffEDist ρ C D` never exceeds `hausdorffEDist C D`. -/
theorem truncHausdorffEDist_le_hausdorffEDist (ρ : ℝ) (C D : Set α) :
    truncHausdorffEDist ρ C D ≤ hausdorffEDist C D := by
  rw [truncHausdorffEDist_def, hausdorffEDist_eq_max_edistExcess]
  exact max_le_max (truncEdistExcess_le_edistExcess ρ C D) (truncEdistExcess_le_edistExcess ρ D C)

end TruncatedExcessMore

/-! ### Quantitative Solution Error for Relations and Generalized Equations -/

section QuantitativeSolutionError

section GeneralPseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [Zero X] [PseudoMetricSpace Y] [Zero Y]

private lemma prod_dist_zero_le {ρ δ : ℝ} {x : X} {y : Y}
    (hx : dist x 0 ≤ ρ) (hy : dist y 0 ≤ δ) (hδρ : δ ≤ ρ) : dist (x, y) (0 : X × Y) ≤ ρ := by
  rw [Prod.dist_eq]; exact max_le hx (hy.trans hδρ)

omit [Zero X] in
private lemma edist_zero_le_of_prod {δ : ℝ} {t : ℝ≥0∞} {x' x : X} {y' y : Y}
    (hy' : dist y' 0 ≤ δ) (hd : edist (x', y') (x, y) ≤ t) :
    edist y 0 ≤ ENNReal.ofReal δ + t := by
  rw [Prod.edist_eq] at hd
  have hyy' : edist y y' ≤ t := by rw [edist_comm]; exact (le_max_right _ _).trans hd
  calc
    edist y 0 ≤ edist y y' + edist y' 0 := edist_triangle y y' 0
    _ ≤ t + ENNReal.ofReal δ :=
      add_le_add hyy' (edist_dist y' 0 ▸ ENNReal.ofReal_le_ofReal hy')
    _ = ENNReal.ofReal δ + t := add_comm _ _

/-- Quantitative solution error under strict extended-real tolerance slack on arbitrary
pseudometric spaces: if `δ ≤ ρ` and `ENNReal.ofReal δ + truncEdistExcess ρ G' G < ε`, then the
`ρ`-truncated excess of `{x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ δ}` over
`{x | ∃ y, (x, y) ∈ G ∧ edist y 0 ≤ ε}` is at most `truncEdistExcess ρ G' G`. -/
theorem truncEdistExcess_dom_le_of_lt {ρ δ : ℝ} {ε : ℝ≥0∞} {G' G : Set (X × Y)}
    (hδρ : δ ≤ ρ) (hε : ENNReal.ofReal δ + truncEdistExcess ρ G' G < ε) :
    truncEdistExcess ρ {x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ δ}
      {x | ∃ y, (x, y) ∈ G ∧ edist y 0 ≤ ε} ≤ truncEdistExcess ρ G' G := by
  set s := truncEdistExcess ρ G' G
  have hs_ne_top : s ≠ ⊤ := fun htop ↦ by simp [htop] at hε
  rw [truncEdistExcess_le_iff]
  rintro x' ⟨y', hy'G, hy'δ⟩ hx'ρ
  have hinf : infEDist (x', y') G ≤ s :=
    infEDist_le_truncEdistExcess hy'G (prod_dist_zero_le hx'ρ hy'δ hδρ)
  refine le_of_forall_gt fun c hc ↦ ?_
  let d : ℝ≥0∞ := ε - (ENNReal.ofReal δ + s)
  have hsr : s < min c (s + d) :=
    lt_min hc (ENNReal.lt_add_right hs_ne_top (tsub_pos_iff_lt.2 hε).ne')
  obtain ⟨⟨x, y⟩, hxyG, hdxy⟩ := infEDist_lt_iff.1 (hinf.trans_lt hsr)
  have hx_lt : edist x' x < c := by
    have hd1 := hdxy.trans_le (min_le_left _ _); rw [Prod.edist_eq] at hd1
    exact (le_max_left _ _).trans_lt hd1
  have hy_le : edist y 0 ≤ ε :=
    (edist_zero_le_of_prod hy'δ (hdxy.le.trans (min_le_right _ _))).trans_eq
      (by rw [← add_assoc]; exact add_tsub_cancel_of_le hε.le)
  have hmem : x ∈ {z | ∃ y, (z, y) ∈ G ∧ edist y 0 ≤ ε} := ⟨y, hxyG, hy_le⟩
  exact (infEDist_le_edist_of_mem hmem).trans_lt hx_lt

/-- Quantitative solution error under strict real tolerance slack on arbitrary pseudometric
spaces: if `δ ≤ ρ`, `truncEdistExcess ρ G' G < ⊤`, and
`δ + (truncEdistExcess ρ G' G).toReal < ε`, then the `ρ`-truncated excess of
`{x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ δ}` over `{x | ∃ y, (x, y) ∈ G ∧ dist y 0 ≤ ε}` is at most
`truncEdistExcess ρ G' G`. -/
theorem truncEdistExcess_dom_dist_le_of_lt {ρ δ ε : ℝ} {G' G : Set (X × Y)}
    (hδρ : δ ≤ ρ) (hfin : truncEdistExcess ρ G' G < ⊤)
    (hε : δ + (truncEdistExcess ρ G' G).toReal < ε) :
    truncEdistExcess ρ {x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ δ}
      {x | ∃ y, (x, y) ∈ G ∧ dist y 0 ≤ ε} ≤ truncEdistExcess ρ G' G := by
  rcases {x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ δ}.eq_empty_or_nonempty with hemp | ⟨_, _, _, hy₀⟩
  · simp [hemp]
  · have hδ₀ : 0 ≤ δ := dist_nonneg.trans hy₀
    have hε₀ : 0 < ε := (add_nonneg hδ₀ ENNReal.toReal_nonneg).trans_lt hε
    have hlt : ENNReal.ofReal δ + truncEdistExcess ρ G' G < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_add hδ₀ ENNReal.toReal_nonneg]
      exact (ENNReal.ofReal_lt_ofReal_iff hε₀).2 hε
    refine (truncEdistExcess_mono_right ?_).trans (truncEdistExcess_dom_le_of_lt hδρ hlt)
    rintro _ ⟨y, hyG, hyε⟩
    exact ⟨y, hyG, (ENNReal.ofReal_le_ofReal_iff hε₀.le).1 (edist_dist y 0 ▸ hyε)⟩

end GeneralPseudoMetric

section ProperTargetGraph

variable {X Y : Type*} [PseudoMetricSpace X] [Zero X] [ProperSpace X]
  [PseudoMetricSpace Y] [Zero Y] [ProperSpace Y]

/-- Exact quantitative solution error in proper spaces for a closed target graph `G` under
non-strict extended-real tolerance `ENNReal.ofReal δ + truncEdistExcess ρ G' G ≤ ε`. -/
theorem truncEdistExcess_dom_le_of_isClosed {ρ δ : ℝ} {ε : ℝ≥0∞} {G' G : Set (X × Y)}
    (hG : IsClosed G) (hδρ : δ ≤ ρ)
    (hε : ENNReal.ofReal δ + truncEdistExcess ρ G' G ≤ ε) :
    truncEdistExcess ρ {x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ δ}
      {x | ∃ y, (x, y) ∈ G ∧ edist y 0 ≤ ε} ≤ truncEdistExcess ρ G' G := by
  rcases eq_top_or_lt_top (truncEdistExcess ρ G' G) with htop | hfin
  · rw [htop]; exact le_top
  · rw [truncEdistExcess_le_iff]
    rintro x' ⟨y', hy'G, hy'δ⟩ hx'ρ
    obtain ⟨⟨x, y⟩, hxyG, hdxy⟩ :=
      exists_edist_le_truncEdistExcess hG hy'G (prod_dist_zero_le hx'ρ hy'δ hδρ) hfin
    have hx_le : edist x' x ≤ truncEdistExcess ρ G' G := by
      have hd1 := hdxy; rw [Prod.edist_eq] at hd1; exact (le_max_left _ _).trans hd1
    have hy_le : edist y 0 ≤ ε := (edist_zero_le_of_prod hy'δ hdxy).trans hε
    have hmem : x ∈ {z | ∃ y, (z, y) ∈ G ∧ edist y 0 ≤ ε} := ⟨y, hxyG, hy_le⟩
    exact (infEDist_le_edist_of_mem hmem).trans hx_le

/-- Exact quantitative solution error in proper spaces for a closed target graph `G` with
nonnegative real tolerance `ε` satisfying
`ENNReal.ofReal δ + truncEdistExcess ρ G' G ≤ ENNReal.ofReal ε`. -/
theorem truncEdistExcess_dom_dist_le_of_isClosed_ofReal {ρ δ ε : ℝ} {G' G : Set (X × Y)}
    (hG : IsClosed G) (hδρ : δ ≤ ρ) (hε₀ : 0 ≤ ε)
    (hε : ENNReal.ofReal δ + truncEdistExcess ρ G' G ≤ ENNReal.ofReal ε) :
    truncEdistExcess ρ {x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ δ}
      {x | ∃ y, (x, y) ∈ G ∧ dist y 0 ≤ ε} ≤ truncEdistExcess ρ G' G := by
  refine (truncEdistExcess_mono_right ?_).trans (truncEdistExcess_dom_le_of_isClosed hG hδρ hε)
  rintro x ⟨y, hyG, hyε⟩
  exact ⟨y, hyG, (ENNReal.ofReal_le_ofReal_iff hε₀).1 (edist_dist y 0 ▸ hyε)⟩

/-- Exact quantitative solution error in proper spaces for a closed target graph `G` under
real-arithmetic tolerance `δ + (truncEdistExcess ρ G' G).toReal ≤ ε` when
`truncEdistExcess ρ G' G < ⊤`. -/
theorem truncEdistExcess_dom_dist_le_of_isClosed {ρ δ ε : ℝ} {G' G : Set (X × Y)}
    (hG : IsClosed G) (hδρ : δ ≤ ρ) (hfin : truncEdistExcess ρ G' G < ⊤)
    (hε : δ + (truncEdistExcess ρ G' G).toReal ≤ ε) :
    truncEdistExcess ρ {x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ δ}
      {x | ∃ y, (x, y) ∈ G ∧ dist y 0 ≤ ε} ≤ truncEdistExcess ρ G' G := by
  rcases {x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ δ}.eq_empty_or_nonempty with hemp | ⟨_, _, _, hy₀⟩
  · simp [hemp]
  · have hδ₀ : 0 ≤ δ := dist_nonneg.trans hy₀
    have hε₀ : 0 ≤ ε := (add_nonneg hδ₀ ENNReal.toReal_nonneg).trans hε
    have hle : ENNReal.ofReal δ + truncEdistExcess ρ G' G ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_add hδ₀ ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hε
    exact truncEdistExcess_dom_dist_le_of_isClosed_ofReal hG hδρ hε₀ hle

/-- Quantitative solution error for perturbed generalized equations `0 ∈ S' x` approximating
`0 ∈ S x`: when `S` has closed graph and finite `ρ`-truncated graphical excess bounded by `ε`,
every exact solution of `0 ∈ S' x` within distance `ρ` of `0` lies within that graphical excess
of an `ε`-quasi-solution of `0 ∈ S x`. -/
theorem truncEdistExcess_zeroMem_le_of_isClosed {ρ ε : ℝ} {S' S : X → Set Y}
    (hS : IsClosed {p : X × Y | p.2 ∈ S p.1}) (hρ : 0 ≤ ρ)
    (hfin : truncEdistExcess ρ {p : X × Y | p.2 ∈ S' p.1} {p : X × Y | p.2 ∈ S p.1} < ⊤)
    (hε : (truncEdistExcess ρ {p : X × Y | p.2 ∈ S' p.1} {p : X × Y | p.2 ∈ S p.1}).toReal ≤ ε) :
    truncEdistExcess ρ {x | 0 ∈ S' x} {x | ∃ y ∈ S x, dist y 0 ≤ ε} ≤
      truncEdistExcess ρ {p : X × Y | p.2 ∈ S' p.1} {p : X × Y | p.2 ∈ S p.1} := by
  let G' : Set (X × Y) := {p | p.2 ∈ S' p.1}
  let G : Set (X × Y) := {p | p.2 ∈ S p.1}
  have hsub1 : {x | 0 ∈ S' x} ⊆ {x | ∃ y, (x, y) ∈ G' ∧ dist y 0 ≤ (0 : ℝ)} :=
    fun x hx ↦ ⟨0, hx, (dist_self 0).le⟩
  have hsub2 : {x | ∃ y, (x, y) ∈ G ∧ dist y 0 ≤ ε} ⊆ {x | ∃ y ∈ S x, dist y 0 ≤ ε} :=
    fun _ ⟨y, hyG, hyε⟩ ↦ ⟨y, hyG, hyε⟩
  have hε' : (0 : ℝ) + (truncEdistExcess ρ G' G).toReal ≤ ε := by rwa [zero_add]
  exact (truncEdistExcess_mono_left hsub1).trans
    ((truncEdistExcess_mono_right hsub2).trans
      (truncEdistExcess_dom_dist_le_of_isClosed hS hρ hfin hε'))

end ProperTargetGraph

end QuantitativeSolutionError

/-! ### Epigraphical Truncated Hausdorff Uniform-Supremum Bounds -/

section EpigraphBounds

variable {X : Type*} [PseudoMetricSpace X] [Zero X]

private lemma edist_epigraph_lift_le {α a b : ℝ} (ha : a ≤ α) : edist α (max α b) ≤ edist a b := by
  rcases le_or_gt b α with hb | hb
  · simp [max_eq_left hb]
  · rw [max_eq_right hb.le, edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.2 hb),
      abs_of_nonpos (sub_nonpos.2 (ha.trans hb.le))]
    linarith

/-- One-sided truncated excess bound between the epigraphs of `f, g : X → ℝ` in terms of their
uniform discrepancy on `closedBall 0 ρ`. -/
theorem truncEdistExcess_epigraph_le (ρ : ℝ) (f g : X → ℝ) :
    truncEdistExcess ρ {p : X × ℝ | f p.1 ≤ p.2} {p : X × ℝ | g p.1 ≤ p.2} ≤
      ⨆ z ∈ closedBall (0 : X) ρ, edist (f z) (g z) := by
  rw [truncEdistExcess_le_iff]
  rintro ⟨x, α⟩ hfx hpρ
  rw [Prod.dist_eq] at hpρ
  have hxρ : x ∈ closedBall (0 : X) ρ := mem_closedBall.2 ((le_max_left _ _).trans hpρ)
  have hmem : (x, max α (g x)) ∈ {p : X × ℝ | g p.1 ≤ p.2} := le_max_right α (g x)
  calc
    infEDist (x, α) {p : X × ℝ | g p.1 ≤ p.2}
      ≤ edist (x, α) (x, max α (g x)) := infEDist_le_edist_of_mem hmem
    _ = edist α (max α (g x)) := by simp [Prod.edist_eq]
    _ ≤ edist (f x) (g x) := edist_epigraph_lift_le hfx
    _ ≤ ⨆ z ∈ closedBall (0 : X) ρ, edist (f z) (g z) :=
      le_iSup₂ (f := fun z _ ↦ edist (f z) (g z)) x hxρ

/-- Truncated Hausdorff distance between the epigraphs of `f, g : X → ℝ` is bounded above by the
uniform supremum `⨆ z ∈ closedBall 0 ρ, edist (f z) (g z)`. -/
theorem truncHausdorffEDist_epigraph_le (ρ : ℝ) (f g : X → ℝ) :
    truncHausdorffEDist ρ {p : X × ℝ | f p.1 ≤ p.2} {p : X × ℝ | g p.1 ≤ p.2} ≤
      ⨆ z ∈ closedBall (0 : X) ρ, edist (f z) (g z) := by
  rw [truncHausdorffEDist_le_iff_truncEdistExcess]
  refine ⟨truncEdistExcess_epigraph_le ρ f g, (truncEdistExcess_epigraph_le ρ g f).trans_eq ?_⟩
  exact iSup_congr fun z ↦ iSup_congr fun _ ↦ edist_comm (g z) (f z)

/-- Real-constant uniform discrepancy bound on the truncated Hausdorff distance between the
epigraphs of `f, g : X → ℝ` over `closedBall 0 ρ`. -/
theorem truncHausdorffEDist_epigraph_le_ofReal {ρ M : ℝ} {f g : X → ℝ}
    (hfg : ∀ z ∈ closedBall (0 : X) ρ, |f z - g z| ≤ M) :
    truncHausdorffEDist ρ {p : X × ℝ | f p.1 ≤ p.2} {p : X × ℝ | g p.1 ≤ p.2} ≤
      ENNReal.ofReal M := by
  refine (truncHausdorffEDist_epigraph_le ρ f g).trans (iSup₂_le fun z hz ↦ ?_)
  rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal (hfg z hz)

/-- One-sided truncated excess bound between the epigraphs of `f, g : X → EReal` with uniform
one-sided discrepancy `M` on `closedBall 0 ρ`. -/
theorem truncEdistExcess_epigraph_ereal_le_ofReal {ρ M : ℝ} {f g : X → EReal}
    (hfg : ∀ z ∈ closedBall (0 : X) ρ,
      (g z = ⊤ → f z = ⊤) ∧ (f z = ⊥ → g z = ⊥) ∧
        ∀ a b : ℝ, f z = a → g z = b → b - a ≤ M) :
    truncEdistExcess ρ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}
      {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} ≤ ENNReal.ofReal M := by
  rw [truncEdistExcess_le_iff]
  rintro ⟨x, α⟩ hfx hpρ
  change f x ≤ (α : EReal) at hfx
  rw [Prod.dist_eq] at hpρ
  obtain ⟨htop, hbot, hreal⟩ := hfg x (mem_closedBall.2 ((le_max_left _ _).trans hpρ))
  cases hfx_eq : f x with
  | top => rw [hfx_eq] at hfx; exact absurd hfx (not_le_of_gt (EReal.coe_lt_top α))
  | bot =>
    have hmem : (x, α) ∈ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} := by simp [hbot hfx_eq]
    simp [infEDist_zero_of_mem hmem]
  | coe a =>
    cases hgx_eq : g x with
    | top => exact absurd (htop hgx_eq) (by simp [hfx_eq])
    | bot =>
      have hmem : (x, α) ∈ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} := by simp [hgx_eq]
      simp [infEDist_zero_of_mem hmem]
    | coe b =>
      have haα : a ≤ α := EReal.coe_le_coe_iff.1 (hfx_eq ▸ hfx)
      have hba : b - a ≤ M := hreal a b hfx_eq hgx_eq
      have hmem : (x, max α b) ∈ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} := by
        simp [hgx_eq, EReal.coe_le_coe_iff]
      calc
        infEDist (x, α) {p : X × ℝ | g p.1 ≤ (p.2 : EReal)}
          ≤ edist (x, α) (x, max α b) := infEDist_le_edist_of_mem hmem
        _ = edist α (max α b) := by simp [Prod.edist_eq]
        _ ≤ ENNReal.ofReal M := by
          rcases le_or_gt b α with hbα | hαb
          · simp [max_eq_left hbα]
          · rw [max_eq_right hαb.le, edist_dist, Real.dist_eq, abs_of_neg (sub_neg.2 hαb)]
            exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Truncated Hausdorff distance between the epigraphs of `f, g : X → EReal` sharing infinite
loci and bounded by uniform discrepancy `M` on `closedBall 0 ρ` is at most `ENNReal.ofReal M`. -/
theorem truncHausdorffEDist_epigraph_ereal_le_ofReal {ρ M : ℝ} {f g : X → EReal}
    (hfg : ∀ z ∈ closedBall (0 : X) ρ, (f z = ⊤ ↔ g z = ⊤) ∧ (f z = ⊥ ↔ g z = ⊥) ∧
      ∀ a b : ℝ, f z = a → g z = b → |a - b| ≤ M) :
    truncHausdorffEDist ρ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}
      {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} ≤ ENNReal.ofReal M := by
  rw [truncHausdorffEDist_le_iff_truncEdistExcess]
  refine ⟨truncEdistExcess_epigraph_ereal_le_ofReal fun z hz ↦ ?_,
    truncEdistExcess_epigraph_ereal_le_ofReal fun z hz ↦ ?_⟩
  · obtain ⟨htop, hbot, hreal⟩ := hfg z hz
    refine ⟨htop.2, hbot.1, fun a b ha hb ↦ ?_⟩
    have hab := hreal a b ha hb; rw [abs_sub_comm] at hab; exact (le_abs_self _).trans hab
  · obtain ⟨htop, hbot, hreal⟩ := hfg z hz
    exact ⟨htop.1, hbot.2, fun b a hb ha ↦ (le_abs_self _).trans (hreal a b ha hb)⟩

end EpigraphBounds

/-! ### Separation and Asymmetry Witnesses on Nontrivial Real Normed Spaces -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_unit_norm [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  exact ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩

private lemma infEDist_smul_ray_neg {w : E} (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    infEDist (t • w) ((fun s : ℝ ↦ s • (-w)) '' Ici 0) = ENNReal.ofReal t := by
  refine le_antisymm ?_ (le_infEDist.2 ?_)
  · have h0 : (0 : E) ∈ (fun s : ℝ ↦ s • (-w)) '' Ici 0 := ⟨0, mem_Ici.2 le_rfl, zero_smul ℝ (-w)⟩
    refine (infEDist_le_edist_of_mem h0).trans_eq ?_
    rw [edist_dist, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hw, mul_one]
  · rintro _ ⟨s, hs : 0 ≤ s, rfl⟩
    have heq : t • w - s • (-w) = (t + s) • w := by rw [smul_neg, sub_neg_eq_add, ← add_smul]
    rw [edist_dist, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg ht hs), hw, mul_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hs)

private lemma truncEdistExcess_ray_neg {w : E} (hw : ‖w‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    truncEdistExcess ρ ((fun t : ℝ ↦ t • w) '' Ici 0) ((fun s : ℝ ↦ s • (-w)) '' Ici 0) =
      ENNReal.ofReal ρ := by
  refine le_antisymm (truncEdistExcess_le_iff.2 ?_) ?_
  · rintro _ ⟨t, ht : 0 ≤ t, rfl⟩ htρ; rw [infEDist_smul_ray_neg hw ht]
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hw, mul_one] at htρ
    exact ENNReal.ofReal_le_ofReal htρ
  · have hmem : ρ • w ∈ (fun t : ℝ ↦ t • w) '' Ici 0 := ⟨ρ, hρ, rfl⟩
    have hd : dist (ρ • w) 0 ≤ ρ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ, hw, mul_one]
    exact (infEDist_smul_ray_neg hw hρ).symm.trans_le (infEDist_le_truncEdistExcess hmem hd)

private lemma edistExcess_ray_neg_eq_top {w : E} (hw : ‖w‖ = 1) :
    edistExcess ((fun t : ℝ ↦ t • w) '' Ici 0) ((fun s : ℝ ↦ s • (-w)) '' Ici 0) = ⊤ := by
  refine eq_top_iff.2 (le_of_forall_lt fun r hr ↦ ?_)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hr.ne
  have hmem : (n : ℝ) • w ∈ (fun t : ℝ ↦ t • w) '' Ici 0 := ⟨n, Nat.cast_nonneg n, rfl⟩
  have hinf := infEDist_le_edistExcess (D := (fun s : ℝ ↦ s • (-w)) '' Ici 0) hmem
  rw [infEDist_smul_ray_neg hw (Nat.cast_nonneg n), ENNReal.ofReal_natCast] at hinf
  exact hn.trans_le hinf

end Witnesses

/-- Asymmetry witness on any nontrivial real normed space `E`: nonempty subsets `C, D ⊆ E` with
`edistExcess C D = 0`, `truncEdistExcess 1 C D = 0`, and opposite/Hausdorff distances equal `1`. -/
theorem exists_edistExcess_ne_hausdorffEDist_witness (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ C D : Set E, C.Nonempty ∧ D.Nonempty ∧
      edistExcess C D = 0 ∧ truncEdistExcess 1 C D = 0 ∧
      edistExcess D C = 1 ∧ truncEdistExcess 1 D C = 1 ∧
      hausdorffEDist C D = 1 ∧ truncHausdorffEDist 1 C D = 1 := by
  obtain ⟨u, hu⟩ := exists_unit_norm (E := E)
  let C : Set E := {0}; let D : Set E := {0, u}
  have hsub : C ⊆ D := singleton_subset_iff.2 (mem_insert 0 {u})
  have hexCD : edistExcess C D = 0 := edistExcess_of_subset hsub
  have htexCD : truncEdistExcess 1 C D = 0 :=
    truncEdistExcess_of_subset (inter_subset_left.trans hsub)
  have hu0 : edist u (0 : E) = 1 := by rw [edist_dist, dist_zero_right, hu, ENNReal.ofReal_one]
  have hexDC : edistExcess D C = 1 := by
    refine le_antisymm (edistExcess_le_iff.2 ?_)
      (by simpa [C, hu0] using infEDist_le_edistExcess (C := D) (D := C) (mem_insert_of_mem 0 rfl))
    rintro x (rfl | rfl) <;> simp [C, hu0]
  have htexDC : truncEdistExcess 1 D C = 1 := by
    refine le_antisymm ((truncEdistExcess_le_edistExcess 1 D C).trans_eq hexDC) ?_
    have hud : dist u 0 ≤ 1 := by rw [dist_zero_right, hu]
    simpa [C, hu0] using infEDist_le_truncEdistExcess (ρ := 1) (C := D) (D := C)
      (mem_insert_of_mem 0 rfl) hud
  refine ⟨C, D, singleton_nonempty 0, insert_nonempty 0 {u}, hexCD, htexCD, hexDC, htexDC, ?_, ?_⟩
  · rw [hausdorffEDist_eq_max_edistExcess, hexCD, hexDC, zero_max]
  · rw [truncHausdorffEDist_def, htexCD, htexDC, zero_max]

/-- Unbounded-ray truncation witness on any nontrivial real normed space `E`: opposite rays
`C ≠ D` satisfy `truncHausdorffEDist ρ C D = ENNReal.ofReal ρ` for `ρ ≥ 0` (vanishing at `ρ = 0`)
while `edistExcess C D = ⊤`, `edistExcess D C = ⊤`, and `hausdorffEDist C D = ⊤`. -/
theorem exists_truncHausdorffEDist_lt_top_hausdorffEDist_eq_top_witness (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ C D : Set E, C ≠ D ∧
      (∀ ρ : ℝ, 0 ≤ ρ → truncHausdorffEDist ρ C D = ENNReal.ofReal ρ) ∧
      truncHausdorffEDist 0 C D = 0 ∧
      edistExcess C D = ⊤ ∧ edistExcess D C = ⊤ ∧ hausdorffEDist C D = ⊤ := by
  obtain ⟨u, hu⟩ := exists_unit_norm (E := E)
  have hnu : ‖-u‖ = 1 := by rw [norm_neg, hu]
  let C : Set E := (fun t : ℝ ↦ t • u) '' Ici 0
  let D : Set E := (fun t : ℝ ↦ t • (-u)) '' Ici 0
  have hDC_eq : C = (fun t : ℝ ↦ t • (- -u)) '' Ici 0 := by simp [C]
  have hne : C ≠ D := by
    intro hCD
    have huC : u ∈ C := ⟨1, zero_le_one, one_smul ℝ u⟩
    have hinf0 : infEDist u D = 0 := infEDist_zero_of_mem (hCD ▸ huC)
    have hinf1 : infEDist u D = 1 := by simpa [D] using infEDist_smul_ray_neg hu zero_le_one
    exact one_ne_zero (hinf1.symm.trans hinf0)
  have htrunc : ∀ ρ : ℝ, 0 ≤ ρ → truncHausdorffEDist ρ C D = ENNReal.ofReal ρ := fun ρ hρ ↦ by
    rw [truncHausdorffEDist_def, truncEdistExcess_ray_neg hu hρ,
      show truncEdistExcess ρ D C = ENNReal.ofReal ρ by
        rw [hDC_eq]; exact truncEdistExcess_ray_neg hnu hρ, max_self]
  have hexCD : edistExcess C D = ⊤ := edistExcess_ray_neg_eq_top hu
  have hexDC : edistExcess D C = ⊤ := by rw [hDC_eq]; exact edistExcess_ray_neg_eq_top hnu
  refine ⟨C, D, hne, htrunc, by simpa using htrunc 0 le_rfl, hexCD, hexDC, ?_⟩
  rw [hausdorffEDist_eq_max_edistExcess, hexCD, hexDC, max_self]

end Metric
