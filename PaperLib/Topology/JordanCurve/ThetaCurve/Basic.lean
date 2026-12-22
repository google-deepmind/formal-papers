module

public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Topology.Path.Arc
import TauCeti.Topology.JordanCurve.Separation

/-!
# Topological Theta Curves: Definitions and Point-Set Structure

A **theta triad** in a topological space `X` consists of three injective paths
`γ₁, γ₂, γ₃ : Path p q` joining the same endpoints `p` and `q` whose traces intersect pairwise
solely at `{p, q}`. Their union `thetaSet γ₁ γ₂ γ₃ = Set.range γ₁ ∪ Set.range γ₂ ∪ Set.range γ₃`
is a **theta curve** (`TauCeti.IsThetaCurve`): the simplest compact locally connected topological
graph of nontrivial cycle rank beyond a single simple closed curve.

This module develops the general topological and Hausdorff point-set theory of theta triads and
theta curves:
- symmetry under permutations and path reversal, homeomorphism invariance, and transport along
  continuous injections on the curve;
- compactness, path-connectedness, connectedness, nonemptiness, closedness, and local
  connectedness in Hausdorff spaces;
- the three constituent Jordan curves formed by pairwise unions of the three arcs, together with
  their intersection identity;
- the open-arc partition of `thetaSet γ₁ γ₂ γ₃ \ {p, q}` into three pairwise disjoint relatively
  open pieces, and the resulting topological distinction between theta curves and Jordan curves in
  any Hausdorff space.

## Main declarations

- `TauCeti.IsThetaTriad`, `TauCeti.isThetaTriad_def`, `TauCeti.isThetaTriad_iff`: predicate for
  three injective paths `γ₁, γ₂, γ₃ : Path p q` meeting pairwise purely at `{p, q}`.
- `TauCeti.thetaSet`, `TauCeti.thetaSet_def`, `TauCeti.mem_thetaSet_iff`: the union trace
  `Set.range γ₁ ∪ Set.range γ₂ ∪ Set.range γ₃` of three paths.
- `TauCeti.IsThetaCurve`, `TauCeti.isThetaCurve_def`, `TauCeti.isThetaCurve_iff`: predicate for
  subsets realizable as the trace of a theta triad.
- `TauCeti.IsThetaTriad.ne_endpoints`, `TauCeti.IsThetaTriad.isThetaCurve`,
  `TauCeti.IsThetaTriad.symm₁₂`, `TauCeti.IsThetaTriad.symm₂₃`, `TauCeti.IsThetaTriad.symm₁₃`,
  `TauCeti.IsThetaTriad.rotate`, `TauCeti.IsThetaTriad.symm`, `TauCeti.thetaSet_comm₁₂`,
  `TauCeti.thetaSet_comm₂₃`, `TauCeti.thetaSet_comm₁₃`, `TauCeti.thetaSet_rotate`,
  `TauCeti.thetaSet_symm`, `TauCeti.range_left_subset_thetaSet`,
  `TauCeti.range_mid_subset_thetaSet`, `TauCeti.range_right_subset_thetaSet`,
  `TauCeti.IsThetaTriad.map_homeomorph`, `TauCeti.IsThetaTriad.map_of_injOn`,
  `TauCeti.IsThetaCurve.image_homeomorph`, `TauCeti.isThetaCurve_image_homeomorph_iff`,
  `TauCeti.IsThetaCurve.image`: symmetry, reversal, homeomorphism invariance, and
  continuous-injection permanence.
- `TauCeti.IsThetaCurve.isCompact`, `TauCeti.IsThetaCurve.isClosed`,
  `TauCeti.IsThetaCurve.isPathConnected`, `TauCeti.IsThetaCurve.isConnected`,
  `TauCeti.IsThetaCurve.nonempty`, `TauCeti.IsThetaCurve.locallyConnectedSpace`: point-set
  properties of theta curves.
- `TauCeti.IsThetaTriad.isJordanCurve_union_left`,
  `TauCeti.IsThetaTriad.isJordanCurve_union_mid`,
  `TauCeti.IsThetaTriad.isJordanCurve_union_right`,
  `TauCeti.IsThetaTriad.union_inter_union_eq_range`: constituent Jordan curves and their
  intersection along a shared arc.
- `TauCeti.IsThetaTriad.thetaSet_sdiff_endpoints_eq_union`,
  `TauCeti.IsThetaTriad.disjoint_image_Ioo_left_union`,
  `TauCeti.IsThetaTriad.disjoint_image_Ioo_mid_union`,
  `TauCeti.IsThetaTriad.disjoint_image_Ioo_right_union`,
  `TauCeti.IsThetaTriad.disjoint_image_Ioo_left_mid`,
  `TauCeti.IsThetaTriad.disjoint_image_Ioo_mid_right`,
  `TauCeti.IsThetaTriad.disjoint_image_Ioo_left_right`,
  `TauCeti.IsThetaTriad.isOpen_preimage_image_Ioo_left`,
  `TauCeti.IsThetaTriad.isOpen_preimage_image_Ioo_mid`,
  `TauCeti.IsThetaTriad.isOpen_preimage_image_Ioo_right`,
  `TauCeti.IsThetaCurve.not_isJordanCurve`: open-arc partition, arc-interior disjointness,
  relative openness, and topological distinction from `TauCeti.IsJordanCurve`.
-/

public section

namespace TauCeti

open Function Set Topology
open scoped unitInterval

/-! ### Definitions: theta triads, theta traces, and topological theta curves -/

section Defs

variable {X : Type*} [TopologicalSpace X]

/-- Three paths `γ₁, γ₂, γ₃ : Path p q` in `X` form a **theta triad** when all three paths are
injective on `I = [0, 1]` and their traces intersect pairwise solely at `{p, q}`. -/
def IsThetaTriad {p q : X} (γ₁ γ₂ γ₃ : Path p q) : Prop :=
  Injective γ₁ ∧ Injective γ₂ ∧ Injective γ₃ ∧
    range γ₁ ∩ range γ₂ = {p, q} ∧ range γ₂ ∩ range γ₃ = {p, q} ∧ range γ₁ ∩ range γ₃ = {p, q}

/-- Explicit unfolding of `TauCeti.IsThetaTriad`. -/
theorem isThetaTriad_def {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    IsThetaTriad γ₁ γ₂ γ₃ ↔
      Injective γ₁ ∧ Injective γ₂ ∧ Injective γ₃ ∧
        range γ₁ ∩ range γ₂ = {p, q} ∧ range γ₂ ∩ range γ₃ = {p, q} ∧
        range γ₁ ∩ range γ₃ = {p, q} :=
  Iff.rfl

/-- Point-free characterization of `TauCeti.IsThetaTriad`. -/
@[simp, grind =]
theorem isThetaTriad_iff {p q : X} {γ₁ γ₂ γ₃ : Path p q} :
    IsThetaTriad γ₁ γ₂ γ₃ ↔
      Injective γ₁ ∧ Injective γ₂ ∧ Injective γ₃ ∧
        range γ₁ ∩ range γ₂ = {p, q} ∧ range γ₂ ∩ range γ₃ = {p, q} ∧
        range γ₁ ∩ range γ₃ = {p, q} :=
  Iff.rfl

/-- The **theta trace** `thetaSet γ₁ γ₂ γ₃` of three paths `γ₁, γ₂, γ₃ : Path p q` is the union of
their ranges `Set.range γ₁ ∪ Set.range γ₂ ∪ Set.range γ₃`. -/
def thetaSet {p q : X} (γ₁ γ₂ γ₃ : Path p q) : Set X :=
  range γ₁ ∪ range γ₂ ∪ range γ₃

/-- Explicit unfolding of `TauCeti.thetaSet`. -/
theorem thetaSet_def {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    thetaSet γ₁ γ₂ γ₃ = range γ₁ ∪ range γ₂ ∪ range γ₃ :=
  (rfl)

/-- Membership in `TauCeti.thetaSet` holds iff `x` belongs to one of the three path ranges. -/
@[simp, grind =]
theorem mem_thetaSet_iff {p q : X} {γ₁ γ₂ γ₃ : Path p q} {x : X} :
    x ∈ thetaSet γ₁ γ₂ γ₃ ↔ x ∈ range γ₁ ∨ x ∈ range γ₂ ∨ x ∈ range γ₃ := by
  rw [thetaSet_def, mem_union, mem_union, or_assoc]

/-- A subset `Θ ⊆ X` is a **topological theta curve** when there exist endpoints `p, q : X` and a
theta triad `γ₁, γ₂, γ₃ : Path p q` with `Θ = thetaSet γ₁ γ₂ γ₃`. -/
def IsThetaCurve (Θ : Set X) : Prop :=
  ∃ (p q : X) (γ₁ γ₂ γ₃ : Path p q), IsThetaTriad γ₁ γ₂ γ₃ ∧ Θ = thetaSet γ₁ γ₂ γ₃

/-- Explicit unfolding of `TauCeti.IsThetaCurve`. -/
theorem isThetaCurve_def (Θ : Set X) :
    IsThetaCurve Θ ↔
      ∃ (p q : X) (γ₁ γ₂ γ₃ : Path p q), IsThetaTriad γ₁ γ₂ γ₃ ∧ Θ = thetaSet γ₁ γ₂ γ₃ :=
  Iff.rfl

/-- Characterization of `TauCeti.IsThetaCurve` via existence of a realizing theta triad. -/
@[grind =]
theorem isThetaCurve_iff {Θ : Set X} :
    IsThetaCurve Θ ↔
      ∃ (p q : X) (γ₁ γ₂ γ₃ : Path p q), IsThetaTriad γ₁ γ₂ γ₃ ∧ Θ = thetaSet γ₁ γ₂ γ₃ :=
  Iff.rfl

end Defs

/-! ### Symmetry, functoriality, constituent Jordan curves, and Hausdorff properties -/

section BasicProperties

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma mid_unitInterval_mem_Ioo : (⟨1 / 2, by norm_num⟩ : I) ∈ Ioo (0 : I) 1 :=
  ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩

/-- The endpoints `p` and `q` of any theta triad are distinct. -/
theorem IsThetaTriad.ne_endpoints {p q : X} {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    p ≠ q :=
  Path.source_ne_target_of_injective h.1

/-- Every theta triad realizes its trace `thetaSet γ₁ γ₂ γ₃` as a theta curve. -/
theorem IsThetaTriad.isThetaCurve {p q : X} {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    IsThetaCurve (thetaSet γ₁ γ₂ γ₃) :=
  ⟨p, q, γ₁, γ₂, γ₃, h, rfl⟩

/-- Swapping the first two paths preserves `IsThetaTriad`. -/
theorem IsThetaTriad.symm₁₂ {p q : X} {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    IsThetaTriad γ₂ γ₁ γ₃ :=
  ⟨h.2.1, h.1, h.2.2.1, inter_comm _ _ ▸ h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- Swapping the second and third paths preserves `IsThetaTriad`. -/
theorem IsThetaTriad.symm₂₃ {p q : X} {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    IsThetaTriad γ₁ γ₃ γ₂ :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.2, inter_comm _ _ ▸ h.2.2.2.2.1, h.2.2.2.1⟩

/-- Swapping the first and third paths preserves `IsThetaTriad`. -/
theorem IsThetaTriad.symm₁₃ {p q : X} {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    IsThetaTriad γ₃ γ₂ γ₁ :=
  h.symm₁₂.symm₂₃.symm₁₂

/-- Cyclically rotating `(γ₁, γ₂, γ₃) ↦ (γ₂, γ₃, γ₁)` preserves `IsThetaTriad`. -/
theorem IsThetaTriad.rotate {p q : X} {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    IsThetaTriad γ₂ γ₃ γ₁ :=
  h.symm₁₂.symm₂₃

/-- Swapping the first two paths leaves `thetaSet` unchanged. -/
theorem thetaSet_comm₁₂ {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    thetaSet γ₂ γ₁ γ₃ = thetaSet γ₁ γ₂ γ₃ := by
  rw [thetaSet_def, thetaSet_def, union_comm (range γ₂) (range γ₁)]

/-- Swapping the last two paths leaves `thetaSet` unchanged. -/
theorem thetaSet_comm₂₃ {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    thetaSet γ₁ γ₃ γ₂ = thetaSet γ₁ γ₂ γ₃ := by
  rw [thetaSet_def, thetaSet_def, union_assoc, union_comm (range γ₃) (range γ₂), ← union_assoc]

/-- Swapping the outer paths leaves `thetaSet` unchanged. -/
theorem thetaSet_comm₁₃ {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    thetaSet γ₃ γ₂ γ₁ = thetaSet γ₁ γ₂ γ₃ := by
  rw [thetaSet_comm₁₂, thetaSet_comm₂₃, thetaSet_comm₁₂]

/-- Cyclically rotating `(γ₁, γ₂, γ₃) ↦ (γ₂, γ₃, γ₁)` leaves `thetaSet` unchanged. -/
theorem thetaSet_rotate {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    thetaSet γ₂ γ₃ γ₁ = thetaSet γ₁ γ₂ γ₃ := by
  rw [thetaSet_comm₂₃, thetaSet_comm₁₂]

/-- Reversing all three paths of a theta triad from `p` to `q` yields a theta triad from `q` to
`p`. -/
theorem IsThetaTriad.symm {p q : X} {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    IsThetaTriad γ₁.symm γ₂.symm γ₃.symm := by
  refine ⟨Path.injective_symm_iff.mpr h.1, Path.injective_symm_iff.mpr h.2.1,
    Path.injective_symm_iff.mpr h.2.2.1, ?_, ?_, ?_⟩
  · rw [Path.symm_range, Path.symm_range, h.2.2.2.1, pair_comm]
  · rw [Path.symm_range, Path.symm_range, h.2.2.2.2.1, pair_comm]
  · rw [Path.symm_range, Path.symm_range, h.2.2.2.2.2, pair_comm]

/-- Reversing all three paths leaves `thetaSet` unchanged. -/
@[simp, grind =]
theorem thetaSet_symm {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    thetaSet γ₁.symm γ₂.symm γ₃.symm = thetaSet γ₁ γ₂ γ₃ := by
  simp [thetaSet_def]

/-- Ambient homeomorphisms carry theta triads to theta triads. -/
theorem IsThetaTriad.map_homeomorph {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) (e : X ≃ₜ Y) :
    IsThetaTriad (γ₁.map e.continuous) (γ₂.map e.continuous) (γ₃.map e.continuous) := by
  have hinter {α β : Path p q} (hαβ : range α ∩ range β = {p, q}) :
      range (α.map e.continuous) ∩ range (β.map e.continuous) = {e p, e q} := by
    rw [Path.map_coe, Path.map_coe, range_comp, range_comp, ← image_inter e.injective, hαβ,
      image_pair]
  exact ⟨e.injective.comp h.1, e.injective.comp h.2.1, e.injective.comp h.2.2.1,
    hinter h.2.2.2.1, hinter h.2.2.2.2.1, hinter h.2.2.2.2.2⟩

/-- Ambient homeomorphisms preserve theta curves without any separation assumptions. -/
theorem IsThetaCurve.image_homeomorph {Θ : Set X} (h : IsThetaCurve Θ) (e : X ≃ₜ Y) :
    IsThetaCurve (e '' Θ) := by
  obtain ⟨p, q, γ₁, γ₂, γ₃, htriad, rfl⟩ := h
  refine ⟨e p, e q, _, _, _, htriad.map_homeomorph e, ?_⟩
  simp [thetaSet_def, image_union, range_comp]

/-- Being a theta curve is invariant under ambient homeomorphisms. -/
@[simp, grind =]
theorem isThetaCurve_image_homeomorph_iff {Θ : Set X} (e : X ≃ₜ Y) :
    IsThetaCurve (e '' Θ) ↔ IsThetaCurve Θ :=
  ⟨fun h ↦ e.symm_image_image Θ ▸ h.image_homeomorph e.symm, fun h ↦ h.image_homeomorph e⟩

/-- The first path range lies inside `thetaSet γ₁ γ₂ γ₃`. -/
theorem range_left_subset_thetaSet {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    range γ₁ ⊆ thetaSet γ₁ γ₂ γ₃ :=
  subset_union_left.trans subset_union_left

/-- The middle path range lies inside `thetaSet γ₁ γ₂ γ₃`. -/
theorem range_mid_subset_thetaSet {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    range γ₂ ⊆ thetaSet γ₁ γ₂ γ₃ :=
  subset_union_right.trans subset_union_left

/-- The third path range lies inside `thetaSet γ₁ γ₂ γ₃`. -/
theorem range_right_subset_thetaSet {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    range γ₃ ⊆ thetaSet γ₁ γ₂ γ₃ :=
  subset_union_right

/-- Transport of a theta triad along a map `g : X → Y` continuous and injective on
`thetaSet γ₁ γ₂ γ₃`. -/
theorem IsThetaTriad.map_of_injOn {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) {g : X → Y}
    (hg : ContinuousOn g (thetaSet γ₁ γ₂ γ₃)) (hgi : InjOn g (thetaSet γ₁ γ₂ γ₃)) :
    IsThetaTriad (γ₁.map' (hg.mono (range_left_subset_thetaSet γ₁ γ₂ γ₃)))
      (γ₂.map' (hg.mono (range_mid_subset_thetaSet γ₁ γ₂ γ₃)))
      (γ₃.map' (hg.mono (range_right_subset_thetaSet γ₁ γ₂ γ₃))) := by
  have h1 := range_left_subset_thetaSet γ₁ γ₂ γ₃
  have h2 := range_mid_subset_thetaSet γ₁ γ₂ γ₃
  have h3 := range_right_subset_thetaSet γ₁ γ₂ γ₃
  have hinter {α β : Path p q} (hα : range α ⊆ thetaSet γ₁ γ₂ γ₃)
      (hβ : range β ⊆ thetaSet γ₁ γ₂ γ₃) (hαβ : range α ∩ range β = {p, q}) :
      range (α.map' (hg.mono hα)) ∩ range (β.map' (hg.mono hβ)) = {g p, g q} := by
    rw [Path.map'_coe, Path.map'_coe, range_comp, range_comp, ← hgi.image_inter hα hβ, hαβ,
      image_pair]
  exact ⟨Path.injective_map'_of_injOn h.1 (hg.mono h1) (hgi.mono h1),
    Path.injective_map'_of_injOn h.2.1 (hg.mono h2) (hgi.mono h2),
    Path.injective_map'_of_injOn h.2.2.1 (hg.mono h3) (hgi.mono h3),
    hinter h1 h2 h.2.2.2.1, hinter h2 h3 h.2.2.2.2.1, hinter h1 h3 h.2.2.2.2.2⟩

/-- Every map continuous and injective on a theta curve `Θ` carries `Θ` to a theta curve
`g '' Θ`. -/
theorem IsThetaCurve.image {Θ : Set X} (h : IsThetaCurve Θ) {g : X → Y}
    (hg : ContinuousOn g Θ) (hgi : InjOn g Θ) :
    IsThetaCurve (g '' Θ) := by
  obtain ⟨p, q, γ₁, γ₂, γ₃, htriad, rfl⟩ := h
  refine ⟨g p, g q, _, _, _, htriad.map_of_injOn hg hgi, ?_⟩
  simp [thetaSet_def, Path.map'_coe, range_comp, image_union]

/-- Every theta curve is compact. -/
theorem IsThetaCurve.isCompact {Θ : Set X} (h : IsThetaCurve Θ) : IsCompact Θ := by
  obtain ⟨_, _, γ₁, γ₂, γ₃, -, rfl⟩ := h
  exact ((isCompact_range γ₁.continuous).union (isCompact_range γ₂.continuous)).union
    (isCompact_range γ₃.continuous)

/-- In a Hausdorff space, every theta curve is closed. -/
theorem IsThetaCurve.isClosed [T2Space X] {Θ : Set X} (h : IsThetaCurve Θ) : IsClosed Θ :=
  h.isCompact.isClosed

private lemma range_trans_symm_trans_eq_thetaSet {p q : X} (γ₁ γ₂ γ₃ : Path p q) :
    range (γ₁.trans (γ₂.symm.trans γ₃)) = thetaSet γ₁ γ₂ γ₃ := by
  rw [thetaSet_def, Path.trans_range, Path.trans_range, Path.symm_range, union_assoc]

/-- Every theta curve is path-connected. -/
theorem IsThetaCurve.isPathConnected {Θ : Set X} (h : IsThetaCurve Θ) : IsPathConnected Θ := by
  obtain ⟨_, _, γ₁, γ₂, γ₃, -, rfl⟩ := h
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  rw [← range_trans_symm_trans_eq_thetaSet]
  exact isPathConnected_range (γ₁.trans (γ₂.symm.trans γ₃)).continuous

/-- Every theta curve is connected. -/
theorem IsThetaCurve.isConnected {Θ : Set X} (h : IsThetaCurve Θ) : IsConnected Θ :=
  h.isPathConnected.isConnected

/-- Every theta curve is nonempty. -/
theorem IsThetaCurve.nonempty {Θ : Set X} (h : IsThetaCurve Θ) : Θ.Nonempty :=
  h.isConnected.nonempty

/-- In a Hausdorff space, every theta curve is locally connected in the subspace topology. -/
theorem IsThetaCurve.locallyConnectedSpace [T2Space X] {Θ : Set X} (h : IsThetaCurve Θ) :
    LocallyConnectedSpace ↥Θ := by
  obtain ⟨p, q, γ₁, γ₂, γ₃, -, rfl⟩ := h
  let P : Path p q := γ₁.trans (γ₂.symm.trans γ₃)
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have himg : P.extend '' Icc (0 : ℝ) 1 = thetaSet γ₁ γ₂ γ₃ := by
    rw [P.image_extend_of_subset subset_rfl, range_trans_symm_trans_eq_thetaSet]
  rw [← himg]
  exact locallyConnectedSpace_image_of_isCompact isCompact_Icc P.continuous_extend.continuousOn

/-- In a Hausdorff space, `Set.range γ₁ ∪ Set.range γ₂` is a Jordan curve. -/
theorem IsThetaTriad.isJordanCurve_union_left [T2Space X] {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) : IsJordanCurve (range γ₁ ∪ range γ₂) :=
  isJordanCurve_range_union_range_of_inter_eq_pair h.1 h.2.1 h.2.2.2.1

/-- In a Hausdorff space, `Set.range γ₂ ∪ Set.range γ₃` is a Jordan curve. -/
theorem IsThetaTriad.isJordanCurve_union_mid [T2Space X] {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) : IsJordanCurve (range γ₂ ∪ range γ₃) :=
  isJordanCurve_range_union_range_of_inter_eq_pair h.2.1 h.2.2.1 h.2.2.2.2.1

/-- In a Hausdorff space, `Set.range γ₁ ∪ Set.range γ₃` is a Jordan curve. -/
theorem IsThetaTriad.isJordanCurve_union_right [T2Space X] {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) : IsJordanCurve (range γ₁ ∪ range γ₃) :=
  isJordanCurve_range_union_range_of_inter_eq_pair h.1 h.2.2.1 h.2.2.2.2.2

/-- The two constituent unions `Set.range γ₁ ∪ Set.range γ₂` and `Set.range γ₃ ∪ Set.range γ₂` of a
theta triad intersect precisely in `Set.range γ₂`. -/
theorem IsThetaTriad.union_inter_union_eq_range {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) :
    (range γ₁ ∪ range γ₂) ∩ (range γ₃ ∪ range γ₂) = range γ₂ := by
  rw [← inter_union_distrib_right, h.2.2.2.2.2, union_eq_right]
  rintro _ (rfl | rfl)
  · exact γ₂.source_mem_range
  · exact γ₂.target_mem_range

/-- Puncturing `thetaSet γ₁ γ₂ γ₃` at `{p, q}` leaves the union of the three open arc interiors
`γ₁ '' (0, 1)`, `γ₂ '' (0, 1)`, and `γ₃ '' (0, 1)`. -/
theorem IsThetaTriad.thetaSet_sdiff_endpoints_eq_union {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) :
    thetaSet γ₁ γ₂ γ₃ \ {p, q} =
      γ₁ '' Ioo (0 : I) 1 ∪ γ₂ '' Ioo (0 : I) 1 ∪ γ₃ '' Ioo (0 : I) 1 := by
  rw [thetaSet_def, union_sdiff_distrib, union_sdiff_distrib,
    Path.range_sdiff_endpoints_eq_image_Ioo h.1,
    Path.range_sdiff_endpoints_eq_image_Ioo h.2.1,
    Path.range_sdiff_endpoints_eq_image_Ioo h.2.2.1]

private lemma disjoint_image_Ioo_range_of_inter_eq_pair {p q : X} {α β : Path p q}
    (hα : Injective α) (hmeet : range α ∩ range β = {p, q}) :
    Disjoint (α '' Ioo (0 : I) 1) (range β) := by
  rw [← Path.range_sdiff_endpoints_eq_image_Ioo hα]
  exact disjoint_left.mpr fun _ ⟨hzα, hnot⟩ hzβ ↦ hnot (hmeet ▸ ⟨hzα, hzβ⟩)

/-- The open arc interior `γ₁ '' (0, 1)` of a theta triad is disjoint from
`Set.range γ₂ ∪ Set.range γ₃`. -/
theorem IsThetaTriad.disjoint_image_Ioo_left_union {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) :
    Disjoint (γ₁ '' Ioo (0 : I) 1) (range γ₂ ∪ range γ₃) :=
  (disjoint_image_Ioo_range_of_inter_eq_pair h.1 h.2.2.2.1).union_right
    (disjoint_image_Ioo_range_of_inter_eq_pair h.1 h.2.2.2.2.2)

/-- The open arc interior `γ₂ '' (0, 1)` of a theta triad is disjoint from
`Set.range γ₁ ∪ Set.range γ₃`. -/
theorem IsThetaTriad.disjoint_image_Ioo_mid_union {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) :
    Disjoint (γ₂ '' Ioo (0 : I) 1) (range γ₁ ∪ range γ₃) :=
  h.symm₁₂.disjoint_image_Ioo_left_union

/-- The open arc interior `γ₃ '' (0, 1)` of a theta triad is disjoint from
`Set.range γ₁ ∪ Set.range γ₂`. -/
theorem IsThetaTriad.disjoint_image_Ioo_right_union {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) :
    Disjoint (γ₃ '' Ioo (0 : I) 1) (range γ₁ ∪ range γ₂) := by
  rw [union_comm]; exact h.symm₁₃.disjoint_image_Ioo_left_union

/-- The open interiors `γ₁ '' (0, 1)` and `γ₂ '' (0, 1)` of a theta triad are disjoint. -/
theorem IsThetaTriad.disjoint_image_Ioo_left_mid {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) : Disjoint (γ₁ '' Ioo (0 : I) 1) (γ₂ '' Ioo (0 : I) 1) :=
  h.disjoint_image_Ioo_left_union.mono_right ((image_subset_range _ _).trans subset_union_left)

/-- The open interiors `γ₂ '' (0, 1)` and `γ₃ '' (0, 1)` of a theta triad are disjoint. -/
theorem IsThetaTriad.disjoint_image_Ioo_mid_right {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) : Disjoint (γ₂ '' Ioo (0 : I) 1) (γ₃ '' Ioo (0 : I) 1) :=
  h.disjoint_image_Ioo_mid_union.mono_right ((image_subset_range _ _).trans subset_union_right)

/-- The open interiors `γ₁ '' (0, 1)` and `γ₃ '' (0, 1)` of a theta triad are disjoint. -/
theorem IsThetaTriad.disjoint_image_Ioo_left_right {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) : Disjoint (γ₁ '' Ioo (0 : I) 1) (γ₃ '' Ioo (0 : I) 1) :=
  h.disjoint_image_Ioo_left_union.mono_right ((image_subset_range _ _).trans subset_union_right)

/-- In a Hausdorff space, `γ₁ '' (0, 1)` is relatively open in `↥(thetaSet γ₁ γ₂ γ₃ \ {p, q})`. -/
theorem IsThetaTriad.isOpen_preimage_image_Ioo_left [T2Space X] {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) :
    IsOpen (((↑) : ↥(thetaSet γ₁ γ₂ γ₃ \ {p, q}) → X) ⁻¹' (γ₁ '' Ioo (0 : I) 1)) := by
  have hclosed : IsClosed (range γ₂ ∪ range γ₃) :=
    ((isCompact_range γ₂.continuous).union (isCompact_range γ₃.continuous)).isClosed
  have heq : ((↑) : ↥(thetaSet γ₁ γ₂ γ₃ \ {p, q}) → X) ⁻¹' (γ₁ '' Ioo (0 : I) 1) =
      ((↑) : ↥(thetaSet γ₁ γ₂ γ₃ \ {p, q}) → X) ⁻¹' (range γ₂ ∪ range γ₃)ᶜ := by
    ext ⟨z, hz⟩
    simp only [mem_preimage, mem_compl_iff]
    refine ⟨fun hz1 hz23 ↦ disjoint_left.mp h.disjoint_image_Ioo_left_union hz1 hz23, fun hnot ↦ ?_⟩
    rcases (h.thetaSet_sdiff_endpoints_eq_union ▸ hz :
        z ∈ γ₁ '' Ioo (0 : I) 1 ∪ γ₂ '' Ioo (0 : I) 1 ∪ γ₃ '' Ioo (0 : I) 1) with
      (hz1 | hz2) | hz3
    · exact hz1
    · exact (hnot (Or.inl (image_subset_range _ _ hz2))).elim
    · exact (hnot (Or.inr (image_subset_range _ _ hz3))).elim
  rw [heq]
  exact hclosed.isOpen_compl.preimage continuous_subtypeVal

/-- In a Hausdorff space, `γ₂ '' (0, 1)` is relatively open in `↥(thetaSet γ₁ γ₂ γ₃ \ {p, q})`. -/
theorem IsThetaTriad.isOpen_preimage_image_Ioo_mid [T2Space X] {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) :
    IsOpen (((↑) : ↥(thetaSet γ₁ γ₂ γ₃ \ {p, q}) → X) ⁻¹' (γ₂ '' Ioo (0 : I) 1)) :=
  h.symm₁₂.isOpen_preimage_image_Ioo_left.preimage
    (Homeomorph.setCongr (by rw [thetaSet_comm₁₂])).continuous

/-- In a Hausdorff space, `γ₃ '' (0, 1)` is relatively open in `↥(thetaSet γ₁ γ₂ γ₃ \ {p, q})`. -/
theorem IsThetaTriad.isOpen_preimage_image_Ioo_right [T2Space X] {p q : X} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) :
    IsOpen (((↑) : ↥(thetaSet γ₁ γ₂ γ₃ \ {p, q}) → X) ⁻¹' (γ₃ '' Ioo (0 : I) 1)) :=
  h.symm₁₃.isOpen_preimage_image_Ioo_left.preimage
    (Homeomorph.setCongr (by rw [thetaSet_comm₁₃])).continuous

/-- **Topological distinction from Jordan curves.** In any Hausdorff space `X`, no theta curve is a
Jordan curve: removing `{p, q}` splits `Θ \ {p, q}` into three disjoint nonempty relatively open
connected pieces, whereas removing any two distinct points from a Jordan curve is covered by two
path-connected arcs. -/
theorem IsThetaCurve.not_isJordanCurve [T2Space X] {Θ : Set X}
    (hΘ : IsThetaCurve Θ) : ¬ IsJordanCurve Θ := by
  intro hJ
  obtain ⟨p, q, γ₁, γ₂, γ₃, h, rfl⟩ := hΘ
  obtain ⟨A, B, hAc, hBc, -, hAB, -⟩ := hJ.exists_isPathConnected_union_eq_sdiff_pair
    (mem_thetaSet_iff.mpr (Or.inl γ₁.source_mem_range))
    (mem_thetaSet_iff.mpr (Or.inl γ₁.target_mem_range)) h.ne_endpoints
  set S := thetaSet γ₁ γ₂ γ₃ \ {p, q}
  let U₁ : Set ↥S := ((↑) : ↥S → X) ⁻¹' (γ₁ '' Ioo (0 : I) 1)
  let U₂ : Set ↥S := ((↑) : ↥S → X) ⁻¹' (γ₂ '' Ioo (0 : I) 1)
  let U₃ : Set ↥S := ((↑) : ↥S → X) ⁻¹' (γ₃ '' Ioo (0 : I) 1)
  have hcover : U₁ ∪ U₂ ∪ U₃ = univ := by
    ext ⟨z, hz⟩
    simp only [U₁, U₂, U₃, mem_union, mem_preimage, mem_univ, iff_true]
    change z ∈ γ₁ '' Ioo (0 : I) 1 ∪ γ₂ '' Ioo (0 : I) 1 ∪ γ₃ '' Ioo (0 : I) 1
    exact h.thetaSet_sdiff_endpoints_eq_union ▸ hz
  have htriv {K : Set X} (hK : IsPreconnected K) (hKS : K ⊆ S) :
      K ⊆ γ₁ '' Ioo (0 : I) 1 ∨ K ⊆ γ₂ '' Ioo (0 : I) 1 ∨ K ⊆ γ₃ '' Ioo (0 : I) 1 := by
    let K' : Set ↥S := ((↑) : ↥S → X) ⁻¹' K
    have himg : ((↑) : ↥S → X) '' K' = K :=
      image_preimage_eq_of_subset (by simpa [Subtype.range_coe_subtype] using hKS)
    have hK' : IsPreconnected K' := by
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, himg]; exact hK
    have hd12_3 : Disjoint (U₁ ∪ U₂) U₃ :=
      (h.disjoint_image_Ioo_left_right.preimage _).union_left
        (h.disjoint_image_Ioo_mid_right.preimage _)
    rcases hK'.subset_or_subset (h.isOpen_preimage_image_Ioo_left.union
        h.isOpen_preimage_image_Ioo_mid) h.isOpen_preimage_image_Ioo_right hd12_3
        (hcover ▸ subset_univ _) with h12 | h3
    · rcases hK'.subset_or_subset h.isOpen_preimage_image_Ioo_left
        h.isOpen_preimage_image_Ioo_mid (h.disjoint_image_Ioo_left_mid.preimage _) h12 with h1 | h2
      · exact Or.inl (fun z hz ↦ h1 (show (⟨z, hKS hz⟩ : ↥S) ∈ K' from hz))
      · exact Or.inr (Or.inl (fun z hz ↦ h2 (show (⟨z, hKS hz⟩ : ↥S) ∈ K' from hz)))
    · exact Or.inr (Or.inr (fun z hz ↦ h3 (show (⟨z, hKS hz⟩ : ↥S) ∈ K' from hz)))
  let m : I := ⟨1 / 2, by norm_num⟩
  have hm : m ∈ Ioo (0 : I) 1 := mid_unitInterval_mem_Ioo
  have hS_eq : A ∪ B = γ₁ '' Ioo (0 : I) 1 ∪ γ₂ '' Ioo (0 : I) 1 ∪ γ₃ '' Ioo (0 : I) 1 :=
    hAB.trans h.thetaSet_sdiff_endpoints_eq_union
  have hx₁ : γ₁ m ∈ A ∪ B := hS_eq.symm ▸ Or.inl (Or.inl ⟨m, hm, rfl⟩)
  have hx₂ : γ₂ m ∈ A ∪ B := hS_eq.symm ▸ Or.inl (Or.inr ⟨m, hm, rfl⟩)
  have hx₃ : γ₃ m ∈ A ∪ B := hS_eq.symm ▸ Or.inr ⟨m, hm, rfl⟩
  have hd₁₂ := disjoint_left.mp h.disjoint_image_Ioo_left_mid
  have hd₂₃ := disjoint_left.mp h.disjoint_image_Ioo_mid_right
  have hd₁₃ := disjoint_left.mp h.disjoint_image_Ioo_left_right
  rcases htriv hAc.isConnected.isPreconnected (hAB ▸ subset_union_left) with hA1 | hA2 | hA3 <;>
    rcases htriv hBc.isConnected.isPreconnected (hAB ▸ subset_union_right) with hB1 | hB2 | hB3
  · exact hx₂.elim (fun h2 ↦ hd₁₂ (hA1 h2) ⟨m, hm, rfl⟩) (fun h2 ↦ hd₁₂ (hB1 h2) ⟨m, hm, rfl⟩)
  · exact hx₃.elim (fun h3 ↦ hd₁₃ (hA1 h3) ⟨m, hm, rfl⟩) (fun h3 ↦ hd₂₃ (hB2 h3) ⟨m, hm, rfl⟩)
  · exact hx₂.elim (fun h2 ↦ hd₁₂ (hA1 h2) ⟨m, hm, rfl⟩) (fun h2 ↦ hd₂₃ ⟨m, hm, rfl⟩ (hB3 h2))
  · exact hx₃.elim (fun h3 ↦ hd₂₃ (hA2 h3) ⟨m, hm, rfl⟩) (fun h3 ↦ hd₁₃ (hB1 h3) ⟨m, hm, rfl⟩)
  · exact hx₁.elim (fun h1 ↦ hd₁₂ ⟨m, hm, rfl⟩ (hA2 h1)) (fun h1 ↦ hd₁₂ ⟨m, hm, rfl⟩ (hB2 h1))
  · exact hx₁.elim (fun h1 ↦ hd₁₂ ⟨m, hm, rfl⟩ (hA2 h1)) (fun h1 ↦ hd₁₃ ⟨m, hm, rfl⟩ (hB3 h1))
  · exact hx₂.elim (fun h2 ↦ hd₂₃ ⟨m, hm, rfl⟩ (hA3 h2)) (fun h2 ↦ hd₁₂ (hB1 h2) ⟨m, hm, rfl⟩)
  · exact hx₁.elim (fun h1 ↦ hd₁₃ ⟨m, hm, rfl⟩ (hA3 h1)) (fun h1 ↦ hd₁₂ ⟨m, hm, rfl⟩ (hB2 h1))
  · exact hx₁.elim (fun h1 ↦ hd₁₃ ⟨m, hm, rfl⟩ (hA3 h1)) (fun h1 ↦ hd₁₃ ⟨m, hm, rfl⟩ (hB3 h1))

end BasicProperties

end TauCeti
