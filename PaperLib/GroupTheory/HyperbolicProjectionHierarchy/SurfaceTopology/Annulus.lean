module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.Basic
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.FineGraph
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Compact Annulus, Infinite-Order Dehn Twist, and Spanning-Arc Tree

This module develops the concrete annular model for subsurface projection hierarchies:

1. **Compact orientable $2$-annulus and boundary**:
   - `TopologicalSpace.CompactAnnulus` and `TopologicalSpace.annulusBoundary`, with
     `TopologicalSpace.isSurfaceWithBoundary_compactAnnulus` and
     `TopologicalSpace.manifoldBoundary2_compactAnnulus`.
2. **Annular Dehn twist and injectivity into the relative mapping class group**:
   - `TopologicalSpace.annulusTwistHomeo`, `TopologicalSpace.annulusTwist`, and the injective
     homomorphism `TopologicalSpace.annulusTwistHom` (`TopologicalSpace.annulusTwistHom_injective`,
     `TopologicalSpace.not_isOfFinOrder_annulusTwistHom_one`,
     `TopologicalSpace.orderOf_annulusTwistHom_one`).
3. **Spanning arcs and the annular arc tree**:
   - `TopologicalSpace.annulusArc` and `TopologicalSpace.annulusArcGraph`, isomorphic via
     `TopologicalSpace.annulusArcGraphIso` to `SimpleGraph.addCayley {(1 : ℤ)}`.

## Main declarations

- `TopologicalSpace.CompactAnnulus`, `TopologicalSpace.annulusBoundary`,
  `TopologicalSpace.compactSpace_compactAnnulus`, `TopologicalSpace.connectedSpace_compactAnnulus`,
  `TopologicalSpace.isSurfaceWithBoundary_compactAnnulus`,
  `TopologicalSpace.manifoldBoundary2_compactAnnulus`
- `TopologicalSpace.annulusTwistHomeo`, `TopologicalSpace.annulusTwist`,
  `TopologicalSpace.annulusTwistHom`, `TopologicalSpace.annulusTwistHom_injective`,
  `TopologicalSpace.not_isRelIsotopic_one_annulusTwistHomeo_one`,
  `TopologicalSpace.nontrivial_relMappingClassGroup_compactAnnulus`,
  `TopologicalSpace.not_isOfFinOrder_annulusTwistHom_one`,
  `TopologicalSpace.orderOf_annulusTwistHom_one`
- `TopologicalSpace.annulusArc`, `TopologicalSpace.isEmbedding_annulusArc`,
  `TopologicalSpace.annulusTwistHomeo_comp_annulusArc`,
  `TopologicalSpace.annulusArc_homotopicRel_iff`, `TopologicalSpace.not_homotopicRel_annulusArc`,
  `TopologicalSpace.disjoint_image_Ioo_annulusArc_iff`,
  `TopologicalSpace.annulusArcGraph`, `TopologicalSpace.annulusArcGraphIso`,
  `TopologicalSpace.isTree_annulusArcGraph`
-/

@[expose] public section

open scoped unitInterval

namespace TopologicalSpace

/-- The compact orientable $2$-annulus $\mathbb{A} = (\mathbb{R} / \mathbb{Z}) \times [0, 1]$,
modeled as `AddCircle (1 : ℝ) × Set.Icc (0 : ℝ) 1`. -/
abbrev CompactAnnulus : Type := AddCircle (1 : ℝ) × Set.Icc (0 : ℝ) 1

/-- The boundary subset $\partial\mathbb{A} = (\mathbb{R} / \mathbb{Z}) \times \{0, 1\}$ of
`CompactAnnulus`. -/
def annulusBoundary : Set CompactAnnulus :=
  Set.univ ×ˢ {s : Set.Icc (0 : ℝ) 1 | s.val = 0 ∨ s.val = 1}

/-- Definitional unfolding of `TopologicalSpace.annulusBoundary`. -/
theorem annulusBoundary_def :
    annulusBoundary = Set.univ ×ˢ {s : Set.Icc (0 : ℝ) 1 | s.val = 0 ∨ s.val = 1} := rfl

/-- A point `p` of `CompactAnnulus` lies in `annulusBoundary` if and only if its radial coordinate
equals `0` or `1`. -/
@[simp, grind =]
theorem mem_annulusBoundary_iff (p : CompactAnnulus) :
    p ∈ annulusBoundary ↔ p.2.val = 0 ∨ p.2.val = 1 := by
  simp [annulusBoundary_def]

/-- Set-comprehension characterization of `annulusBoundary`. -/
theorem annulusBoundary_eq_setOf :
    annulusBoundary = {p : CompactAnnulus | p.2.val = 0 ∨ p.2.val = 1} := by
  ext p
  exact mem_annulusBoundary_iff p

/-- `annulusBoundary` is a closed subset of `CompactAnnulus`. -/
theorem isClosed_annulusBoundary : IsClosed annulusBoundary :=
  isClosed_univ.prod ((isClosed_eq continuous_subtypeVal continuous_const).union
    (isClosed_eq continuous_subtypeVal continuous_const))

/-- `CompactAnnulus` is a compact topological space. -/
theorem compactSpace_compactAnnulus : CompactSpace CompactAnnulus := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  infer_instance

/-- `CompactAnnulus` is a connected topological space. -/
theorem connectedSpace_compactAnnulus : ConnectedSpace CompactAnnulus := inferInstance

private noncomputable def iccLowerHalfChart :
    OpenPartialHomeomorph (Set.Icc (0 : ℝ) 1) (Set.Ici (0 : ℝ)) where
  toFun s := ⟨s.val, s.property.1⟩
  invFun y := ⟨min y.val 1, le_min y.property zero_le_one, min_le_right _ _⟩
  source := {s : Set.Icc (0 : ℝ) 1 | s.val < 1}
  target := {y : Set.Ici (0 : ℝ) | y.val < 1}
  map_source' _ hs := hs
  map_target' _ hy := show min _ 1 < 1 from min_lt_iff.mpr (Or.inl hy)
  left_inv' _ hs := Subtype.ext (min_eq_left (le_of_lt hs))
  right_inv' _ hy := Subtype.ext (min_eq_left (le_of_lt hy))
  open_source := isOpen_lt continuous_subtypeVal continuous_const
  open_target := isOpen_lt continuous_subtypeVal continuous_const
  continuousOn_toFun := (Continuous.subtype_mk continuous_subtypeVal _).continuousOn
  continuousOn_invFun :=
    (Continuous.subtype_mk (continuous_subtypeVal.min continuous_const) _).continuousOn

private noncomputable def iccUpperHalfChart :
    OpenPartialHomeomorph (Set.Icc (0 : ℝ) 1) (Set.Ici (0 : ℝ)) where
  toFun s := ⟨1 - s.val, sub_nonneg.mpr s.property.2⟩
  invFun y := ⟨max 0 (1 - y.val), le_max_left _ _,
    max_le zero_le_one (by have hy0 : (0 : ℝ) ≤ y.val := y.property; linarith)⟩
  source := {s : Set.Icc (0 : ℝ) 1 | 0 < s.val}
  target := {y : Set.Ici (0 : ℝ) | y.val < 1}
  map_source' _ hs := show 1 - _ < 1 from sub_lt_self 1 hs
  map_target' _ hy := show 0 < max 0 (1 - _) from lt_max_of_lt_right (sub_pos.mpr hy)
  left_inv' s hs := Subtype.ext ((congrArg (max (0 : ℝ)) (sub_sub_cancel 1 s.val)).trans
    (max_eq_right (le_of_lt hs)))
  right_inv' y hy := Subtype.ext ((congrArg (1 - ·)
    (max_eq_right (sub_nonneg.mpr (le_of_lt hy)))).trans (sub_sub_cancel 1 y.val))
  open_source := isOpen_lt continuous_const continuous_subtypeVal
  open_target := isOpen_lt continuous_subtypeVal continuous_const
  continuousOn_toFun :=
    (Continuous.subtype_mk (continuous_const.sub continuous_subtypeVal) _).continuousOn
  continuousOn_invFun :=
    (Continuous.subtype_mk
      (continuous_const.max (continuous_const.sub continuous_subtypeVal)) _).continuousOn

private noncomputable def iccInteriorChart :
    OpenPartialHomeomorph (Set.Icc (0 : ℝ) 1) ℝ where
  toFun s := s.val
  invFun y := ⟨max 0 (min y 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  source := {s : Set.Icc (0 : ℝ) 1 | 0 < s.val ∧ s.val < 1}
  target := Set.Ioo (0 : ℝ) 1
  map_source' _ hs := hs
  map_target' _ hy := show 0 < max 0 _ ∧ max 0 _ < 1 from
    ⟨lt_max_of_lt_right (lt_min hy.1 zero_lt_one),
      max_lt zero_lt_one (min_lt_iff.mpr (Or.inl hy.2))⟩
  left_inv' _ hs := Subtype.ext ((congrArg (max (0 : ℝ)) (min_eq_left hs.2.le)).trans
    (max_eq_right hs.1.le))
  right_inv' _ hy := (congrArg (max (0 : ℝ)) (min_eq_left hy.2.le)).trans (max_eq_right hy.1.le)
  open_source := (isOpen_lt continuous_const continuous_subtypeVal).inter
    (isOpen_lt continuous_subtypeVal continuous_const)
  open_target := isOpen_Ioo
  continuousOn_toFun := continuous_subtypeVal.continuousOn
  continuousOn_invFun :=
    (Continuous.subtype_mk
      (continuous_const.max (continuous_id.min continuous_const)) _).continuousOn

private lemma exists_addCircleChart (θ : AddCircle (1 : ℝ)) :
    ∃ e : OpenPartialHomeomorph (AddCircle (1 : ℝ)) ℝ, θ ∈ e.source := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let a : ℝ := if θ = ((0 : ℝ) : AddCircle (1 : ℝ)) then (1 / 2 : ℝ) else 0
  have hθ_ne : θ ≠ (a : AddCircle (1 : ℝ)) := by
    dsimp only [a]
    split_ifs with h0
    · subst h0
      intro heq
      have hmem0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
      have hmem_half : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by norm_num, by norm_num⟩
      have h_eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hmem0 hmem_half).mp heq
      norm_num at h_eq
    · exact h0
  exact ⟨(AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm, hθ_ne⟩

/-- `CompactAnnulus` is a topological $2$-manifold with boundary. -/
theorem isSurfaceWithBoundary_compactAnnulus : IsSurfaceWithBoundary CompactAnnulus := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [isSurfaceWithBoundary_iff]
  refine ⟨inferInstance, inferInstance, fun ⟨θ, s⟩ ↦ ?_⟩
  obtain ⟨e₁, hθ⟩ := exists_addCircleChart θ
  by_cases hs1 : s.val < 1
  · exact ⟨e₁.prod iccLowerHalfChart, hθ, show s.val < 1 from hs1⟩
  · have hs_pos : 0 < s.val := by linarith [s.property.2, not_lt.mp hs1]
    exact ⟨e₁.prod iccUpperHalfChart, hθ, show 0 < s.val from hs_pos⟩

/-- The intrinsic manifold boundary `manifoldBoundary2 CompactAnnulus` equals `annulusBoundary`. -/
@[simp]
theorem manifoldBoundary2_compactAnnulus :
    manifoldBoundary2 CompactAnnulus = annulusBoundary := by
  ext ⟨θ, s⟩
  rw [mem_annulusBoundary_iff]
  dsimp only
  obtain ⟨e₁, hθ⟩ := exists_addCircleChart θ
  constructor
  · intro hmem
    by_contra hnot
    push Not at hnot
    have hs : 0 < s.val ∧ s.val < 1 :=
      ⟨lt_of_le_of_ne s.property.1 (Ne.symm hnot.1), lt_of_le_of_ne s.property.2 hnot.2⟩
    exact notMem_manifoldBoundary2_of_exists_planeChart (x := (θ, s))
      (e₁.prod iccInteriorChart)
      ⟨hθ, show 0 < s.val ∧ s.val < 1 from hs⟩ hmem
  · rw [mem_manifoldBoundary2_iff]
    rintro (hs0 | hs1)
    · exact ⟨e₁.prod iccLowerHalfChart,
        ⟨hθ, show s.val < 1 by linarith⟩, show s.val = 0 from hs0⟩
    · exact ⟨e₁.prod iccUpperHalfChart,
        ⟨hθ, show 0 < s.val by linarith⟩, show 1 - s.val = 0 by linarith⟩

/-- Power-`k` annular Dehn twist self-homeomorphism `([x], s) ↦ ([x + k * s], s)` on
`CompactAnnulus`. -/
noncomputable def annulusTwistHomeo (k : ℤ) : CompactAnnulus ≃ₜ CompactAnnulus where
  toFun p := (p.1 + ((k : ℝ) * p.2.val : ℝ), p.2)
  invFun p := (p.1 - ((k : ℝ) * p.2.val : ℝ), p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun :=
    (continuous_fst.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)))).prodMk continuous_snd
  continuous_invFun :=
    (continuous_fst.sub ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)))).prodMk continuous_snd

/-- Definitional unfolding of `TopologicalSpace.annulusTwistHomeo`. -/
theorem annulusTwistHomeo_def (k : ℤ) :
    (annulusTwistHomeo k : CompactAnnulus → CompactAnnulus) =
      fun p : CompactAnnulus ↦ (p.1 + ((k : ℝ) * p.2.val : ℝ), p.2) := rfl

/-- Pointwise evaluation of `TopologicalSpace.annulusTwistHomeo k`. -/
@[simp, grind =]
theorem annulusTwistHomeo_apply (k : ℤ) (p : CompactAnnulus) :
    annulusTwistHomeo k p = (p.1 + ((k : ℝ) * p.2.val : ℝ), p.2) := rfl

/-- Pointwise evaluation of the inverse `(TopologicalSpace.annulusTwistHomeo k).symm`. -/
@[simp, grind =]
theorem annulusTwistHomeo_symm_apply (k : ℤ) (p : CompactAnnulus) :
    (annulusTwistHomeo k).symm p = (p.1 - ((k : ℝ) * p.2.val : ℝ), p.2) := rfl

/-- The zero-power annular Dehn twist `annulusTwistHomeo 0` is the identity homeomorphism. -/
@[simp]
theorem annulusTwistHomeo_zero : annulusTwistHomeo 0 = 1 := by
  ext p
  · simp
  · rfl

/-- Composition law $T_{k + m} = T_k \circ T_m$ for `annulusTwistHomeo`. -/
theorem annulusTwistHomeo_add (k m : ℤ) :
    annulusTwistHomeo (k + m) = annulusTwistHomeo k * annulusTwistHomeo m := by
  ext p
  · simp only [annulusTwistHomeo_apply, Homeomorph.mul_apply, Int.cast_add, add_mul,
      QuotientAddGroup.mk_add]
    abel
  · rfl

/-- Negating the exponent inverts `TopologicalSpace.annulusTwistHomeo`. -/
@[simp]
theorem annulusTwistHomeo_neg (k : ℤ) :
    annulusTwistHomeo (-k) = (annulusTwistHomeo k)⁻¹ := by
  ext p
  · simp [sub_eq_add_neg]
  · rfl

/-- Every `annulusTwistHomeo k` fixes `annulusBoundary` pointwise. -/
theorem annulusTwistHomeo_mem_fixingSubgroup (k : ℤ) :
    annulusTwistHomeo k ∈ fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary := by
  rw [mem_fixingSubgroup_iff]
  intro p hp
  rcases (mem_annulusBoundary_iff p).mp hp with hs0 | hs1
  · ext
    · simp [hs0]
    · rfl
  · ext
    · have hzero : (((k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
      simp [hs1, hzero]
    · rfl

/-- Power-`k` boundary-fixing annular Dehn twist bundled as an element of
`fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary`. -/
noncomputable def annulusTwist (k : ℤ) :
    fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary :=
  ⟨annulusTwistHomeo k, annulusTwistHomeo_mem_fixingSubgroup k⟩

/-- Definitional unfolding of `TopologicalSpace.annulusTwist`. -/
theorem annulusTwist_def (k : ℤ) :
    annulusTwist k = ⟨annulusTwistHomeo k, annulusTwistHomeo_mem_fixingSubgroup k⟩ := rfl

/-- Coercion of `TopologicalSpace.annulusTwist k` to `CompactAnnulus ≃ₜ CompactAnnulus`. -/
@[simp, grind =]
theorem annulusTwist_coe (k : ℤ) :
    (annulusTwist k : CompactAnnulus ≃ₜ CompactAnnulus) = annulusTwistHomeo k := rfl

/-- The zero-power boundary-fixing annular Dehn twist is the identity element. -/
@[simp]
theorem annulusTwist_zero : annulusTwist 0 = 1 := Subtype.ext annulusTwistHomeo_zero

/-- Group law `annulusTwist (k + m) = annulusTwist k * annulusTwist m` in
`fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary`. -/
theorem annulusTwist_add (k m : ℤ) :
    annulusTwist (k + m) = annulusTwist k * annulusTwist m :=
  Subtype.ext (annulusTwistHomeo_add k m)

/-- Negating the exponent inverts `TopologicalSpace.annulusTwist`. -/
@[simp]
theorem annulusTwist_neg (k : ℤ) :
    annulusTwist (-k) = (annulusTwist k)⁻¹ := Subtype.ext (annulusTwistHomeo_neg k)

/-- Group homomorphism `Multiplicative ℤ →* Homeomorph.RelMappingClassGroup CompactAnnulus
annulusBoundary` sending `k` to the relative mapping class `[T_k]`. -/
noncomputable def annulusTwistHom :
    Multiplicative ℤ →* Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary where
  toFun g := Homeomorph.RelMappingClassGroup.mk (annulusTwist (Multiplicative.toAdd g))
  map_one' := by simp [toAdd_one]
  map_mul' g₁ g₂ := by rw [toAdd_mul, annulusTwist_add, map_mul]

/-- Definitional unfolding of the underlying function of `TopologicalSpace.annulusTwistHom`. -/
theorem annulusTwistHom_def :
    (annulusTwistHom :
      Multiplicative ℤ → Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary) =
      fun g ↦ Homeomorph.RelMappingClassGroup.mk (annulusTwist (Multiplicative.toAdd g)) := rfl

/-- Pointwise evaluation of `TopologicalSpace.annulusTwistHom`. -/
@[simp, grind =]
theorem annulusTwistHom_apply (g : Multiplicative ℤ) :
    annulusTwistHom g =
      Homeomorph.RelMappingClassGroup.mk (annulusTwist (Multiplicative.toAdd g)) := rfl

/-- Evaluation of `annulusTwistHom` on `Multiplicative.ofAdd k`. -/
theorem annulusTwistHom_ofAdd (k : ℤ) :
    annulusTwistHom (Multiplicative.ofAdd k) =
      Homeomorph.RelMappingClassGroup.mk (annulusTwist k) := rfl

private noncomputable def circleCenteredRep (u : AddCircle (1 : ℝ)) : ℝ :=
  ((AddCircle.equivIco (1 : ℝ) (-1 / 2)) u).val

private lemma circleCenteredRep_coe_of_mem {x : ℝ} (hx : x ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1)) :
    circleCenteredRep (x : AddCircle (1 : ℝ)) = x := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  simpa [circleCenteredRep] using congrArg Subtype.val (AddCircle.equivIco_coe_eq hx)

private lemma abs_circleCenteredRep_eq_norm (u : AddCircle (1 : ℝ)) :
    |circleCenteredRep u| = ‖u‖ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let r := (AddCircle.equivIco (1 : ℝ) (-1 / 2)) u
  have hu : ((r.val : ℝ) : AddCircle (1 : ℝ)) = u :=
    (AddCircle.equivIco (1 : ℝ) (-1 / 2)).symm_apply_apply u
  have hr_abs : |r.val| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_of_pos zero_lt_one, abs_le]
    exact ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
  have hnorm := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hr_abs
  rw [hu] at hnorm
  exact hnorm.symm

private lemma circleCenteredRep_add_of_norm_lt {u v : AddCircle (1 : ℝ)}
    (hu : ‖u‖ < 1 / 4) (hv : ‖v‖ < 1 / 4) :
    circleCenteredRep (u + v) = circleCenteredRep u + circleCenteredRep v := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h_coe_u : ((circleCenteredRep u : ℝ) : AddCircle (1 : ℝ)) = u :=
    (AddCircle.equivIco (1 : ℝ) (-1 / 2)).symm_apply_apply u
  have h_coe_v : ((circleCenteredRep v : ℝ) : AddCircle (1 : ℝ)) = v :=
    (AddCircle.equivIco (1 : ℝ) (-1 / 2)).symm_apply_apply v
  have habs_u : |circleCenteredRep u| < 1 / 4 := (abs_circleCenteredRep_eq_norm u).trans_lt hu
  have habs_v : |circleCenteredRep v| < 1 / 4 := (abs_circleCenteredRep_eq_norm v).trans_lt hv
  have hmem : circleCenteredRep u + circleCenteredRep v ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    rw [abs_lt] at habs_u habs_v
    exact ⟨by linarith, by linarith⟩
  have h_sum_coe :
      (((circleCenteredRep u + circleCenteredRep v : ℝ)) : AddCircle (1 : ℝ)) = u + v := by
    rw [QuotientAddGroup.mk_add, h_coe_u, h_coe_v]
  rw [← h_sum_coe]
  exact circleCenteredRep_coe_of_mem hmem

private lemma eq_of_unitInterval_winding_homotopy {f : I × I → AddCircle (1 : ℝ)}
    (hf : Continuous f) {n m : ℤ}
    (hf0 : ∀ s : I, f (0, s) = (((n : ℝ) * (s : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    (hf1 : ∀ s : I, f (1, s) = (((m : ℝ) * (s : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    (hbd0 : ∀ t : I, f (t, 0) = 0)
    (hbd1 : ∀ t : I, f (t, 1) = 0) : n = m := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_uc (1 / 8) (by norm_num)
  let N : ℕ := max (Nat.ceil (2 / δ) + 1) (8 * max n.natAbs m.natAbs + 2)
  have hN_pos : 0 < N := by positivity
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hstep_lt_δ : 1 / (N : ℝ) < δ := by
    have h1 : 2 / δ < (N : ℝ) := by
      have hle_r : (Nat.ceil (2 / δ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_left _ _
      linarith [Nat.le_ceil (2 / δ)]
    have hmul : 1 < (N : ℝ) * δ :=
      (div_lt_iff₀ hδ_pos).mp ((div_lt_div_of_pos_right one_lt_two hδ_pos).trans h1)
    exact (div_lt_iff₀ hN_real_pos).mpr (by linarith)
  let gridPt (j : ℕ) : I :=
    ⟨min ((j : ℝ) / (N : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have gridPt_val : ∀ {j : ℕ}, j ≤ N → (gridPt j).val = (j : ℝ) / (N : ℝ) := fun hj ↦
    min_eq_left ((div_le_one hN_real_pos).mpr (by exact_mod_cast hj))
  have gridPt_zero : gridPt 0 = 0 := Subtype.ext (by simp [gridPt_val (Nat.zero_le N)])
  have gridPt_N : gridPt N = 1 :=
    Subtype.ext (by simp [gridPt_val le_rfl, div_self hN_real_pos.ne'])
  have hdist_succ : ∀ {m : ℕ}, m < N → dist (gridPt (m + 1)) (gridPt m) = 1 / (N : ℝ) := by
    intro m hm
    rw [Subtype.dist_eq, gridPt_val (by omega), gridPt_val (Nat.le_of_lt hm), Real.dist_eq]
    have hdiff : ((m + 1 : ℕ) : ℝ) / (N : ℝ) - (m : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast; ring
    rw [hdiff, abs_of_pos (by positivity)]
  have hnorm_adj_t : ∀ (j k : ℕ), j ≤ N → k < N →
      ‖f (gridPt j, gridPt (k + 1)) - f (gridPt j, gridPt k)‖ < 1 / 8 := fun j k _ hk ↦ by
    rw [← dist_eq_norm]
    refine hδ ?_
    rw [Prod.dist_eq, dist_self, hdist_succ hk, max_eq_right (by positivity)]
    exact hstep_lt_δ
  have hnorm_adj_s : ∀ (j k : ℕ), j < N → k ≤ N →
      ‖f (gridPt (j + 1), gridPt k) - f (gridPt j, gridPt k)‖ < 1 / 8 := fun j k hj _ ↦ by
    rw [← dist_eq_norm]
    refine hδ ?_
    rw [Prod.dist_eq, dist_self, hdist_succ hj, max_eq_left (by positivity)]
    exact hstep_lt_δ
  let W (j : ℕ) : ℝ :=
    ∑ k ∈ Finset.range N,
      circleCenteredRep (f (gridPt j, gridPt (k + 1)) - f (gridPt j, gridPt k))
  have hW_step : ∀ j : ℕ, j < N → W (j + 1) = W j := by
    intro j hj
    have hterm : ∀ k ∈ Finset.range N,
        circleCenteredRep (f (gridPt (j + 1), gridPt (k + 1)) - f (gridPt (j + 1), gridPt k)) -
          circleCenteredRep (f (gridPt j, gridPt (k + 1)) - f (gridPt j, gridPt k)) =
        circleCenteredRep (f (gridPt (j + 1), gridPt (k + 1)) - f (gridPt j, gridPt (k + 1))) -
          circleCenteredRep (f (gridPt (j + 1), gridPt k) - f (gridPt j, gridPt k)) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      set a := f (gridPt j, gridPt (k + 1)) - f (gridPt j, gridPt k)
      set b := f (gridPt (j + 1), gridPt (k + 1)) - f (gridPt j, gridPt (k + 1))
      set c := f (gridPt (j + 1), gridPt k) - f (gridPt j, gridPt k)
      set d := f (gridPt (j + 1), gridPt (k + 1)) - f (gridPt (j + 1), gridPt k)
      have ha : ‖a‖ < 1 / 4 := (hnorm_adj_t j k (Nat.le_of_lt hj) hk_lt).trans (by norm_num)
      have hb : ‖b‖ < 1 / 4 := (hnorm_adj_s j (k + 1) hj (by omega)).trans (by norm_num)
      have hc : ‖c‖ < 1 / 4 := (hnorm_adj_s j k hj (Nat.le_of_lt hk_lt)).trans (by norm_num)
      have hd : ‖d‖ < 1 / 4 := (hnorm_adj_t (j + 1) k (by omega) hk_lt).trans (by norm_num)
      have hab_eq : a + b = c + d := by dsimp only [a, b, c, d]; abel
      have hrep := (circleCenteredRep_add_of_norm_lt ha hb).symm.trans
        (hab_eq ▸ circleCenteredRep_add_of_norm_lt hc hd)
      linarith
    have hdiff_sum : W (j + 1) - W j =
        circleCenteredRep (f (gridPt (j + 1), gridPt N) - f (gridPt j, gridPt N)) -
          circleCenteredRep (f (gridPt (j + 1), gridPt 0) - f (gridPt j, gridPt 0)) := by
      dsimp only [W]
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm,
        Finset.sum_range_sub (fun k ↦ circleCenteredRep (f (gridPt (j + 1), gridPt k) -
          f (gridPt j, gridPt k))) N]
    rw [gridPt_N, hbd1, hbd1, gridPt_zero, hbd0, hbd0, sub_self] at hdiff_sum
    linarith
  have hWN_eq_W0 : W N = W 0 := by
    have hind : ∀ j : ℕ, j ≤ N → W j = W 0 := by
      intro j
      induction j with
      | zero => exact fun _ ↦ rfl
      | succ j ih => exact fun hj ↦ (hW_step j (Nat.lt_of_succ_le hj)).trans (ih (Nat.le_of_lt hj))
    exact hind N le_rfl
  have hW_eval : ∀ (j : ℕ) (z : ℤ),
      (∀ s : I, f (gridPt j, s) = (((z : ℝ) * (s : ℝ) : ℝ) : AddCircle (1 : ℝ))) →
      z.natAbs ≤ max n.natAbs m.natAbs → W j = (z : ℝ) := by
    intro j z hfz hz_le
    dsimp only [W]
    have hterm : ∀ k ∈ Finset.range N,
        circleCenteredRep (f (gridPt j, gridPt (k + 1)) - f (gridPt j, gridPt k)) =
          (z : ℝ) / (N : ℝ) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      rw [hfz, hfz, gridPt_val (by omega), gridPt_val (Nat.le_of_lt hk_lt),
        ← QuotientAddGroup.mk_sub]
      have hsub_eq : (z : ℝ) * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
          (z : ℝ) * ((k : ℝ) / (N : ℝ)) = (z : ℝ) / (N : ℝ) := by
        push_cast; ring
      rw [hsub_eq]
      have habs_lt : |(z : ℝ) / (N : ℝ)| < 1 / 8 := by
        rw [abs_div, abs_of_pos hN_real_pos, div_lt_iff₀ hN_real_pos, ← Int.cast_abs,
          ← Nat.cast_natAbs]
        have h1_r : (8 : ℝ) * (max n.natAbs m.natAbs : ℝ) + 2 ≤ (N : ℝ) := by
          exact_mod_cast (le_max_right _ _ : 8 * max n.natAbs m.natAbs + 2 ≤ N)
        have hz_r : (z.natAbs : ℝ) ≤ (max n.natAbs m.natAbs : ℝ) := by exact_mod_cast hz_le
        linarith
      exact circleCenteredRep_coe_of_mem (by rw [abs_lt] at habs_lt; constructor <;> linarith)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hN_real_pos.ne']
  have hW0 : W 0 = (n : ℝ) := hW_eval 0 n (fun s ↦ by rw [gridPt_zero, hf0]) (le_max_left _ _)
  have hWN : W N = (m : ℝ) := hW_eval N m (fun s ↦ by rw [gridPt_N, hf1]) (le_max_right _ _)
  exact Int.cast_inj.mp (hW0.symm.trans (hWN_eq_W0.symm.trans hWN))

/-- Injectivity of the annular Dehn-twist homomorphism
$\tau \colon \mathbb{Z} \to \mathrm{Mod}(\mathbb{A}, \partial\mathbb{A})$. -/
theorem annulusTwistHom_injective : Function.Injective annulusTwistHom := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [MonoidHom.mem_ker, annulusTwistHom_apply, Homeomorph.RelMappingClassGroup.mk_eq_one_iff] at hg
  set k : ℤ := Multiplicative.toAdd g
  suffices hk0 : k = 0 from Multiplicative.toAdd.injective hk0
  obtain ⟨Φ, -, hfix, h0, h1⟩ := Homeomorph.isRelIsotopic_iff.mp hg
  let f : I × I → AddCircle (1 : ℝ) := fun q ↦ (Φ (q.1, (0, q.2))).2.1
  have hf_cont : Continuous f :=
    continuous_fst.comp (continuous_snd.comp (Φ.continuous.comp
      (continuous_fst.prodMk
        ((continuous_const : Continuous fun _ : I × I ↦ (0 : AddCircle (1 : ℝ))).prodMk
          continuous_snd))))
  exact (eq_of_unitInterval_winding_homotopy hf_cont (n := 0) (m := k)
    (fun s ↦ by dsimp only [f]; rw [h0]; simp)
    (fun s ↦ by dsimp only [f]; rw [h1]; simp)
    (fun t ↦ congrArg Prod.fst (hfix t (0, 0) (by simp)))
    (fun t ↦ congrArg Prod.fst (hfix t (0, 1) (by simp)))).symm

/-- Negative `[Nontrivial]` witness for `Homeomorph.IsRelIsotopic`: `annulusTwistHomeo 1` fixes
`annulusBoundary` pointwise but is not isotopic to `1` relative to `annulusBoundary`. -/
theorem not_isRelIsotopic_one_annulusTwistHomeo_one :
    ¬ Homeomorph.IsRelIsotopic annulusBoundary 1 (annulusTwistHomeo 1) := by
  intro h
  have h1 : annulusTwistHom (Multiplicative.ofAdd 1) = 1 :=
    Homeomorph.RelMappingClassGroup.mk_eq_one_iff.mpr h
  have h0 : Multiplicative.ofAdd (1 : ℤ) = 1 :=
    annulusTwistHom_injective (h1.trans annulusTwistHom.map_one.symm)
  exact one_ne_zero (Multiplicative.ofAdd.injective h0)

/-- The relative mapping class group of `CompactAnnulus` modulo `annulusBoundary` is nontrivial. -/
theorem nontrivial_relMappingClassGroup_compactAnnulus :
    Nontrivial (Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary) :=
  ⟨⟨annulusTwistHom (Multiplicative.ofAdd 1), 1, fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective
      (annulusTwistHom_injective (h.trans annulusTwistHom.map_one.symm)))⟩⟩

/-- The annular Dehn twist $\tau(1)$ does not have finite order in
`Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary`. -/
theorem not_isOfFinOrder_annulusTwistHom_one :
    ¬ IsOfFinOrder (annulusTwistHom (Multiplicative.ofAdd 1)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  rw [← map_pow] at hpow
  have h1 : (Multiplicative.ofAdd (1 : ℤ)) ^ n = 1 :=
    annulusTwistHom_injective (hpow.trans annulusTwistHom.map_one.symm)
  have hadd : (n : ℤ) = 0 := by simpa [toAdd_pow] using congrArg Multiplicative.toAdd h1
  omega

/-- The annular Dehn twist $\tau(1)$ has infinite order (`orderOf = 0`) in
`Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary`. -/
theorem orderOf_annulusTwistHom_one :
    orderOf (annulusTwistHom (Multiplicative.ofAdd 1)) = 0 :=
  orderOf_eq_zero_iff.mpr not_isOfFinOrder_annulusTwistHom_one

/-- Spanning arc $\alpha_n \colon [0, 1] \to \mathbb{A}$, $t \mapsto ([n t], t)$, on
`CompactAnnulus`. -/
noncomputable def annulusArc (n : ℤ) : C(I, CompactAnnulus) where
  toFun t := ((((n : ℝ) * (t : ℝ) : ℝ) : AddCircle (1 : ℝ)), t)
  continuous_toFun :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul continuous_subtypeVal)).prodMk continuous_id

/-- Definitional unfolding of the underlying function of `TopologicalSpace.annulusArc`. -/
theorem annulusArc_def (n : ℤ) :
    (annulusArc n : I → CompactAnnulus) =
      fun t : I ↦ ((((n : ℝ) * (t : ℝ) : ℝ) : AddCircle (1 : ℝ)), t) := rfl

/-- Pointwise evaluation of `TopologicalSpace.annulusArc n`. -/
@[simp, grind =]
theorem annulusArc_apply (n : ℤ) (t : I) :
    annulusArc n t = ((((n : ℝ) * (t : ℝ) : ℝ) : AddCircle (1 : ℝ)), t) := rfl

/-- Every spanning arc `TopologicalSpace.annulusArc n` starts at the boundary basepoint `(0, 0)`. -/
theorem annulusArc_zero_right (n : ℤ) : annulusArc n 0 = (0, 0) := by
  ext
  · simp
  · rfl

/-- Every spanning arc `TopologicalSpace.annulusArc n` ends at the boundary basepoint `(0, 1)`. -/
theorem annulusArc_one_right (n : ℤ) : annulusArc n 1 = (0, 1) := by
  ext
  · rw [annulusArc_apply]
    dsimp only
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rw [h1, mul_one]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩
  · rfl

/-- Every spanning arc `annulusArc n` is a topological embedding of `unitInterval` into
`CompactAnnulus`. -/
theorem isEmbedding_annulusArc (n : ℤ) : Topology.IsEmbedding (annulusArc n) :=
  Function.LeftInverse.isEmbedding (f := Prod.snd) (fun _ ↦ rfl) continuous_snd
    (annulusArc n).continuous

/-- Equivariance $T_k(\alpha_n(t)) = \alpha_{k + n}(t)$ of spanning arcs under annular Dehn
twists. -/
theorem annulusTwistHomeo_annulusArc_apply (k n : ℤ) (t : I) :
    annulusTwistHomeo k (annulusArc n t) = annulusArc (k + n) t := by
  ext
  · simp only [annulusTwistHomeo_apply, annulusArc_apply, Int.cast_add, add_mul,
      QuotientAddGroup.mk_add]
    abel
  · rfl

/-- Equivariance `(annulusTwistHomeo k) ∘ (annulusArc n) = annulusArc (k + n)`. -/
theorem annulusTwistHomeo_comp_annulusArc (k n : ℤ) :
    (annulusTwistHomeo k : CompactAnnulus → CompactAnnulus) ∘ annulusArc n =
      annulusArc (k + n) :=
  funext (annulusTwistHomeo_annulusArc_apply k n)

/-- Two spanning arcs `annulusArc n` and `annulusArc m` are homotopic in `CompactAnnulus` relative
to `{0, 1}` if and only if `n = m`. -/
@[simp, grind =]
theorem annulusArc_homotopicRel_iff (n m : ℤ) :
    ContinuousMap.HomotopicRel (annulusArc n) (annulusArc m) {(0 : I), 1} ↔ n = m := by
  refine ⟨fun ⟨H⟩ ↦ ?_, fun h ↦ h ▸ ContinuousMap.HomotopicRel.refl _⟩
  refine eq_of_unitInterval_winding_homotopy (f := fun q ↦ (H q).1)
    (continuous_fst.comp H.continuous) (fun s ↦ ?_) (fun s ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · rw [H.apply_zero, annulusArc_apply]
  · rw [H.apply_one, annulusArc_apply]
  · rw [H.eq_fst t (Set.mem_insert (0 : I) {1}), annulusArc_zero_right]
  · rw [H.eq_fst t (Set.mem_insert_of_mem 0 rfl), annulusArc_one_right]

/-- Distinct spanning arcs `annulusArc n` and `annulusArc m` (`n ≠ m`) are not homotopic in
`CompactAnnulus` relative to `{0, 1}`. -/
theorem not_homotopicRel_annulusArc {n m : ℤ} (hnm : n ≠ m) :
    ¬ ContinuousMap.HomotopicRel (annulusArc n) (annulusArc m) {(0 : I), 1} :=
  mt (annulusArc_homotopicRel_iff n m).mp hnm

/-- The assignment `n ↦ annulusArc n` is injective. -/
theorem annulusArc_injective : Function.Injective annulusArc :=
  fun n m h ↦ (annulusArc_homotopicRel_iff n m).mp (h ▸ ContinuousMap.HomotopicRel.refl _)

/-- The open interiors `annulusArc n '' Set.Ioo 0 1` and `annulusArc m '' Set.Ioo 0 1` are disjoint
if and only if `(n - m).natAbs = 1`. -/
@[simp, grind =]
theorem disjoint_image_Ioo_annulusArc_iff (n m : ℤ) :
    Disjoint (annulusArc n '' Set.Ioo 0 1) (annulusArc m '' Set.Ioo 0 1) ↔
      (n - m).natAbs = 1 := by
  constructor
  · intro hdisj
    by_contra hne1
    have hnot_disj : ¬ Disjoint (annulusArc n '' Set.Ioo 0 1) (annulusArc m '' Set.Ioo 0 1) := by
      rw [Set.not_disjoint_iff]
      by_cases hnm : n = m
      · subst hnm
        let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
        have ht : t ∈ Set.Ioo (0 : I) 1 :=
          ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
        exact ⟨annulusArc n t, ⟨t, ht, rfl⟩, ⟨t, ht, rfl⟩⟩
      · set k : ℕ := (n - m).natAbs
        have hk2 : 2 ≤ k := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have h_lt1 : 1 / (k : ℝ) < 1 := by
          rw [div_lt_one hk_pos]
          have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        let t : I := ⟨1 / (k : ℝ), by positivity, h_lt1.le⟩
        have ht : t ∈ Set.Ioo (0 : I) 1 :=
          ⟨Subtype.mk_lt_mk.mpr (by positivity), Subtype.mk_lt_mk.mpr h_lt1⟩
        refine ⟨annulusArc n t, ⟨t, ht, rfl⟩, ⟨t, ht, ?_⟩⟩
        ext
        · simp only [annulusArc_apply]
          rw [eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
          have hsub_t : (n : ℝ) * (t : ℝ) - (m : ℝ) * (t : ℝ) =
              ((n - m : ℤ) : ℝ) * (1 / (k : ℝ)) := by
            change (n : ℝ) * (1 / (k : ℝ)) - (m : ℝ) * (1 / (k : ℝ)) = _
            push_cast
            ring
          rw [hsub_t]
          rcases Int.natAbs_eq (n - m) with hsign | hsign
          · refine ⟨1, ?_⟩
            rw [hsign, Int.cast_natCast, mul_one_div_cancel hk_pos.ne', one_smul]
          · refine ⟨-1, ?_⟩
            rw [hsign, Int.cast_neg, Int.cast_natCast, neg_mul,
              mul_one_div_cancel hk_pos.ne', neg_one_zsmul]
        · rfl
    exact hnot_disj hdisj
  · intro h1
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨s, -, hs_eq⟩
    have hts : s = t := congrArg Prod.snd hs_eq
    subst hts
    have hfst : (((n : ℝ) * (s : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        (((m : ℝ) * (s : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
      (congrArg Prod.fst hs_eq).symm
    have hzero : ((((n - m : ℤ) : ℝ) * (s : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have hsub : ((n - m : ℤ) : ℝ) * (s : ℝ) = (n : ℝ) * (s : ℝ) - (m : ℝ) * (s : ℝ) := by
        push_cast; ring
      rw [hsub, QuotientAddGroup.mk_sub, hfst, sub_self]
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
    rw [zsmul_one] at hz
    have habs_nm : |((n - m : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, h1, Nat.cast_one]
    have hs0 : (0 : ℝ) < (s : ℝ) := Subtype.mk_lt_mk.mp ht.1
    have hs1 : (s : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
    have hz_abs : ((z.natAbs : ℕ) : ℝ) = (s : ℝ) := by
      calc ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
        _ = |((n - m : ℤ) : ℝ) * (s : ℝ)| := by rw [hz]
        _ = |((n - m : ℤ) : ℝ)| * |(s : ℝ)| := abs_mul _ _
        _ = 1 * (s : ℝ) := by rw [habs_nm, abs_of_pos hs0]
        _ = (s : ℝ) := one_mul _
    have hpos_r : (0 : ℝ) < ((z.natAbs : ℕ) : ℝ) := by linarith
    have hlt1_r : ((z.natAbs : ℕ) : ℝ) < ((1 : ℕ) : ℝ) := by rw [Nat.cast_one]; linarith
    have hpos' : 0 < z.natAbs := Nat.cast_pos.mp hpos_r
    have hlt1' : z.natAbs < 1 := Nat.cast_lt.mp hlt1_r
    omega

/-- The interior-disjointness simple graph on the family `Set.range annulusArc` of annular spanning
arcs: distinct spanning arcs are adjacent when their images on `Set.Ioo (0 : unitInterval) 1` are
disjoint. -/
def annulusArcGraph : SimpleGraph (Set.range annulusArc) where
  Adj α β := α ≠ β ∧ Disjoint (α.val '' Set.Ioo 0 1) (β.val '' Set.Ioo 0 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `TopologicalSpace.annulusArcGraph`. -/
theorem annulusArcGraph_def :
    annulusArcGraph =
      { Adj := fun α β ↦ α ≠ β ∧ Disjoint (α.val '' Set.Ioo 0 1) (β.val '' Set.Ioo 0 1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `TopologicalSpace.annulusArcGraph`. -/
@[simp, grind =]
theorem annulusArcGraph_adj_iff (α β : Set.range annulusArc) :
    annulusArcGraph.Adj α β ↔
      α ≠ β ∧ Disjoint (α.val '' Set.Ioo 0 1) (β.val '' Set.Ioo 0 1) := Iff.rfl

/-- Graph isomorphism between `annulusArcGraph` on `Set.range annulusArc` and the integer line
Cayley graph `SimpleGraph.addCayley {(1 : ℤ)}` matching `annulusArc n` with `n`. -/
noncomputable def annulusArcGraphIso :
    annulusArcGraph ≃g SimpleGraph.addCayley {(1 : ℤ)} where
  toEquiv := (Equiv.ofInjective annulusArc annulusArc_injective).symm
  map_rel_iff' {α β} := by
    let e := Equiv.ofInjective annulusArc annulusArc_injective
    obtain ⟨n, rfl⟩ := e.surjective α
    obtain ⟨m, rfl⟩ := e.surjective β
    have he_n : (e n).val = annulusArc n :=
      congrArg Subtype.val (Equiv.ofInjective_apply annulusArc annulusArc_injective n)
    have he_m : (e m).val = annulusArc m :=
      congrArg Subtype.val (Equiv.ofInjective_apply annulusArc annulusArc_injective m)
    change (SimpleGraph.addCayley {(1 : ℤ)}).Adj (e.symm (e n)) (e.symm (e m)) ↔
      annulusArcGraph.Adj (e n) (e m)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, annulusArcGraph_adj_iff, he_n, he_m,
      disjoint_image_Ioo_annulusArc_iff, SimpleGraph.addCayley_adj, e.injective.ne_iff]
    simp only [Set.mem_singleton_iff]
    omega

/-- The inverse of `TopologicalSpace.annulusArcGraphIso` sends `n : ℤ` to `annulusArc n`. -/
@[simp, grind =]
theorem annulusArcGraphIso_symm_apply (n : ℤ) :
    (annulusArcGraphIso.symm n : C(I, CompactAnnulus)) = annulusArc n :=
  congrArg Subtype.val (Equiv.ofInjective_apply annulusArc annulusArc_injective n)

/-- `TopologicalSpace.annulusArcGraphIso` sends the spanning arc `annulusArc n` to `n`. -/
@[simp, grind =]
theorem annulusArcGraphIso_apply_annulusArc (n : ℤ) :
    annulusArcGraphIso ⟨annulusArc n, ⟨n, rfl⟩⟩ = n := by
  have he : Equiv.ofInjective annulusArc annulusArc_injective n = ⟨annulusArc n, ⟨n, rfl⟩⟩ :=
    Equiv.ofInjective_apply annulusArc annulusArc_injective n
  change (Equiv.ofInjective annulusArc annulusArc_injective).symm ⟨annulusArc n, ⟨n, rfl⟩⟩ = n
  rw [← he, Equiv.symm_apply_apply]

/-- The annular spanning-arc graph `annulusArcGraph` is a combinatorial tree. -/
theorem isTree_annulusArcGraph : annulusArcGraph.IsTree :=
  annulusArcGraphIso.isTree_iff.mpr SimpleGraph.isTree_addCayley_int_singleton_one

end TopologicalSpace
