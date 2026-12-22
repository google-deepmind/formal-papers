module

public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.Dynamics.FixedPoints.Support
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Topology.Algebra.Ring.Real

import PaperLib.Topology.Homeomorph.Gluing
import Mathlib.Dynamics.FixedPoints.Topology
import TauCeti.GroupTheory.GroupAction.FixingSubgroup

/-!
# Topological Supports, Pointwise Fixing Subgroups, and Compactly Supported Homeomorphisms

Algebraic and point-set topological theory of moved-point sets, closed topological supports,
pointwise fixing subgroups, rigid stabilizers, restriction and identity-extension morphisms, and
the normal subgroup of compactly supported self-homeomorphisms:

1. **Moved points, topological supports, fixing subgroups, and rigid stabilizers**:
   `Homeomorph.movedPts`, `Homeomorph.topologicalSupport`,
   `Homeomorph.HasCompactTopologicalSupport`, `Homeomorph.compactSupportSubgroup`,
   `Homeomorph.fixingSubgroup`, and `Homeomorph.rigidStabilizer`.
2. **Support and fixing-subgroup calculus**: identity, inversion, self-image, composition, and
   `Homeomorph.homeoCongr` conjugation laws; closed-set equivalence between topological support,
   moved points, and rigid-stabilizer membership without separation assumptions; Hausdorff openness
   of moved points, closure invariance `fixingSubgroup (closure A) = fixingSubgroup A`, and
   closedness of `fixingSubgroup A` under any point-evaluation-continuous topology on `X ≃ₜ X`
   (including the forward and bilateral compact-open topologies); disjoint-support commutativity and
   commutator support bounds.
3. **Normal subgroup structure, restriction-extension isomorphisms, and real-line witnesses**:
   normality of `Homeomorph.compactSupportSubgroup`, conjugation isomorphism
   `Homeomorph.compactSupportCongr`, compact-space collapse `compactSupportSubgroup_eq_top`,
   Hausdorff rigid-stabilizer decomposition `compactSupportSubgroup_eq_iSup_rigidStabilizer`,
   setwise-stabilizer restriction `Homeomorph.setwiseStabilizerRestrictMonoidHom`, injective rigid
   restriction `Homeomorph.rigidStabilizerRestrictMonoidHom`, the open-piece extension-by-identity
   isomorphism `Homeomorph.rigidStabilizerExtendMulEquiv`, and nontrivial properness on `ℝ` via
   `Homeomorph.addRight 1` and the explicit piecewise affine bump `Homeomorph.realBumpHomeomorph`.

## Main declarations

* `Homeomorph.movedPts`, `Homeomorph.topologicalSupport`,
  `Homeomorph.HasCompactTopologicalSupport`, `Homeomorph.compactSupportSubgroup`,
  `Homeomorph.fixingSubgroup`, `Homeomorph.rigidStabilizer`.
* `Homeomorph.movedPts_homeoCongr`, `Homeomorph.topologicalSupport_homeoCongr`,
  `Homeomorph.fixingSubgroup_map_homeoCongr`, `Homeomorph.rigidStabilizer_map_homeoCongr`,
  `Homeomorph.topologicalSupport_subset_iff_mem_rigidStabilizer`,
  `Homeomorph.fixingSubgroup_closure_eq`, `Homeomorph.isClosed_fixingSubgroup`,
  `Homeomorph.isClosed_fixingSubgroup_compactOpen`, `Homeomorph.isClosed_fixingSubgroup_bilateral`,
  `Homeomorph.commute_of_disjoint_movedPts`, `Homeomorph.commute_of_disjoint_topologicalSupport`,
  `Homeomorph.movedPts_commutator_subset_left`, `Homeomorph.movedPts_commutator_subset_right`,
  `Homeomorph.topologicalSupport_commutator_subset_left`,
  `Homeomorph.topologicalSupport_commutator_subset_right`.
* `Homeomorph.instNormalCompactSupportSubgroup`, `Homeomorph.compactSupportCongr`,
  `Homeomorph.compactSupportSubgroup_eq_top`,
  `Homeomorph.mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer`,
  `Homeomorph.compactSupportSubgroup_eq_iSup_rigidStabilizer`.
* `Homeomorph.restrictSetHomeomorph`, `Homeomorph.setwiseStabilizerRestrictMonoidHom`,
  `Homeomorph.rigidStabilizerRestrictMonoidHom`,
  `Homeomorph.rigidStabilizerRestrictMonoidHom_injective`,
  `Homeomorph.rigidStabilizerRestrictToSubspaceMonoidHom`,
  `Homeomorph.extendOpenRigidHomeomorph`, `Homeomorph.rigidStabilizerExtendMulEquiv`.
* `Homeomorph.realBumpHomeomorph`, `Homeomorph.addRight_one_notMem_compactSupportSubgroup`,
  `Homeomorph.compactSupportSubgroup_real_ne_top`,
  `Homeomorph.realBumpHomeomorph_mem_compactSupportSubgroup`,
  `Homeomorph.instNontrivialCompactSupportSubgroupReal`,
  `Homeomorph.exists_hasCompactTopologicalSupport_real`,
  `Homeomorph.exists_not_hasCompactTopologicalSupport_real`.

## References

* Paolo Marimon, Michael Pinsker, *All mixed identities are singular in groups with no
  algebraicity*, arXiv:2606.24741 (2026) (source licensed under CC BY 4.0).
-/

public section

open Function Set Topology
open scoped commutatorElement

namespace Homeomorph

/-! ### 1. Moved-point sets, topological supports, fixing subgroups, and rigid stabilizers -/

section Definitions

variable {X : Type*} [TopologicalSpace X]

/-- The *moved-point set* $\mathrm{mov}(h) = \{x \in X \mid h(x) \neq x\}$ of a self-homeomorphism
`h : X ≃ₜ X`. -/
def movedPts (h : X ≃ₜ X) : Set X := {x : X | h x ≠ x}

/-- Explicit set-builder unfolding of `Homeomorph.movedPts`. -/
theorem movedPts_def (h : X ≃ₜ X) : h.movedPts = {x : X | h x ≠ x} := by rfl

/-- Membership characterization for `Homeomorph.movedPts`. -/
@[simp, grind =] theorem mem_movedPts_iff {h : X ≃ₜ X} {x : X} : x ∈ h.movedPts ↔ h x ≠ x := Iff.rfl

/-- Non-membership in `Homeomorph.movedPts` characterizes fixed points of `h`. -/
theorem notMem_movedPts_iff {h : X ≃ₜ X} {x : X} : x ∉ h.movedPts ↔ h x = x := not_ne_iff

/-- The moved-point set of `h : X ≃ₜ X` is the complement of `Function.fixedPoints h`. -/
theorem movedPts_eq_compl_fixedPoints (h : X ≃ₜ X) : h.movedPts = (fixedPoints h)ᶜ := by rfl

/-- The *topological support* $\mathrm{supp}(h) = \overline{\mathrm{mov}(h)}$ of a
self-homeomorphism `h : X ≃ₜ X`. -/
def topologicalSupport (h : X ≃ₜ X) : Set X := closure h.movedPts

/-- Explicit unfolding of `Homeomorph.topologicalSupport` as the closure of `movedPts`. -/
theorem topologicalSupport_def (h : X ≃ₜ X) : h.topologicalSupport = closure h.movedPts := by rfl

/-- `Homeomorph.topologicalSupport h` coincides with `Function.fixedSupport h`. -/
theorem topologicalSupport_eq_fixedSupport (h : X ≃ₜ X) :
    h.topologicalSupport = fixedSupport h := by
  rw [topologicalSupport_def, fixedSupport_def, movedPts_eq_compl_fixedPoints]

/-- The topological support of `h : X ≃ₜ X` is closed in `X`. -/
theorem isClosed_topologicalSupport (h : X ≃ₜ X) : IsClosed h.topologicalSupport :=
  isClosed_closure

/-- Every moved point of `h : X ≃ₜ X` belongs to `h.topologicalSupport`. -/
theorem subset_topologicalSupport (h : X ≃ₜ X) : h.movedPts ⊆ h.topologicalSupport :=
  subset_closure

/-- Neighborhood characterization of membership in `Homeomorph.topologicalSupport`. -/
theorem mem_topologicalSupport_iff {h : X ≃ₜ X} {x : X} :
    x ∈ h.topologicalSupport ↔ ∀ U, IsOpen U → x ∈ U → ∃ y ∈ U, h y ≠ y := by
  rw [topologicalSupport_def, mem_closure_iff]
  simp only [Set.Nonempty, mem_inter_iff, mem_movedPts_iff]

/-- Every point outside `h.topologicalSupport` is fixed by `h`. -/
theorem apply_eq_self_of_notMem_topologicalSupport {h : X ≃ₜ X} {x : X}
    (hx : x ∉ h.topologicalSupport) : h x = x :=
  notMem_movedPts_iff.mp fun hmov ↦ hx (subset_topologicalSupport h hmov)

/-- Predicate stating that a self-homeomorphism `h : X ≃ₜ X` has compact topological support
$\mathrm{supp}(h) = \overline{\mathrm{mov}(h)}$. -/
def HasCompactTopologicalSupport (h : X ≃ₜ X) : Prop := HasCompactFixedSupport h

/-- A self-homeomorphism has compact topological support iff `h.topologicalSupport` is compact. -/
@[simp, grind =] theorem hasCompactTopologicalSupport_iff {h : X ≃ₜ X} :
    h.HasCompactTopologicalSupport ↔ IsCompact h.topologicalSupport := by
  rw [HasCompactTopologicalSupport, HasCompactFixedSupport_iff']
  exact ⟨fun ⟨K, hK₁, hK₂, hsub⟩ ↦ hK₂.of_isClosed_subset h.isClosed_topologicalSupport
      (hK₁.closure_subset_iff.mpr (h.movedPts_eq_compl_fixedPoints.trans_subset hsub)),
    fun hh ↦ ⟨h.topologicalSupport, h.isClosed_topologicalSupport, hh,
      h.movedPts_eq_compl_fixedPoints ▸ h.subset_topologicalSupport⟩⟩

/-- `Homeomorph.HasCompactTopologicalSupport h` is equivalent to
`Function.HasCompactFixedSupport h`. -/
theorem hasCompactTopologicalSupport_iff_hasCompactFixedSupport {h : X ≃ₜ X} :
    h.HasCompactTopologicalSupport ↔ HasCompactFixedSupport h := Iff.rfl

/-- The *pointwise fixing subgroup* (or *relative homeomorphism group*)
$\mathrm{Homeo}(X; A) = \{h \in \mathrm{Homeo}(X) \mid \forall x \in A,\, h(x) = x\}$ of a subset
`A : Set X`. -/
def fixingSubgroup (A : Set X) : Subgroup (X ≃ₜ X) := _root_.fixingSubgroup (X ≃ₜ X) A

/-- Explicit carrier description of `Homeomorph.fixingSubgroup`. -/
theorem fixingSubgroup_def (A : Set X) :
    (fixingSubgroup A : Set (X ≃ₜ X)) = {h : X ≃ₜ X | ∀ x ∈ A, h x = x} := by
  ext h; exact _root_.mem_fixingSubgroup_iff (X ≃ₜ X)

/-- Membership characterization for `Homeomorph.fixingSubgroup`. -/
@[simp, grind =] theorem mem_fixingSubgroup_iff {A : Set X} {h : X ≃ₜ X} :
    h ∈ fixingSubgroup A ↔ ∀ x ∈ A, h x = x :=
  _root_.mem_fixingSubgroup_iff (X ≃ₜ X)

/-- `Homeomorph.fixingSubgroup` is antitone with respect to subset inclusion. -/
theorem fixingSubgroup_antitone : Antitone (fixingSubgroup : Set X → Subgroup (X ≃ₜ X)) :=
  _root_.fixingSubgroup_antitone (X ≃ₜ X) X

/-- The fixing subgroup of the empty set is the full homeomorphism group `⊤`. -/
@[simp] theorem fixingSubgroup_empty : fixingSubgroup (∅ : Set X) = ⊤ :=
  _root_.fixingSubgroup_empty (X ≃ₜ X) X

/-- The fixing subgroup of `Set.univ` is the trivial subgroup `⊥`. -/
@[simp] theorem fixingSubgroup_univ : fixingSubgroup (univ : Set X) = ⊥ :=
  TauCeti.fixingSubgroup_univ

/-- The *rigid stabilizer* $\mathrm{Rist}(U) = \mathrm{Homeo}(X; X \setminus U)$ of a subset
`U : Set X`, consisting of all self-homeomorphisms fixing `Uᶜ` pointwise. -/
def rigidStabilizer (U : Set X) : Subgroup (X ≃ₜ X) := fixingSubgroup Uᶜ

/-- Identification of `Homeomorph.rigidStabilizer U` with `Homeomorph.fixingSubgroup Uᶜ`. -/
theorem rigidStabilizer_eq_fixingSubgroup_compl (U : Set X) :
    rigidStabilizer U = fixingSubgroup Uᶜ := by rfl

/-- Membership characterization for `Homeomorph.rigidStabilizer`. -/
@[simp, grind =] theorem mem_rigidStabilizer_iff {U : Set X} {h : X ≃ₜ X} :
    h ∈ rigidStabilizer U ↔ ∀ x ∉ U, h x = x :=
  mem_fixingSubgroup_iff

/-- A self-homeomorphism belongs to `rigidStabilizer U` if and only if its moved-point set is
contained in `U`. -/
theorem mem_rigidStabilizer_iff_movedPts_subset {U : Set X} {h : X ≃ₜ X} :
    h ∈ rigidStabilizer U ↔ h.movedPts ⊆ U := by
  rw [mem_rigidStabilizer_iff]
  refine ⟨fun hfix x hx ↦ by by_contra hxU; exact hx (hfix x hxU),
    fun hsub x hxU ↦ by by_contra hne; exact hxU (hsub hne)⟩

/-- `Homeomorph.rigidStabilizer` is monotone with respect to subset inclusion. -/
theorem rigidStabilizer_mono : Monotone (rigidStabilizer : Set X → Subgroup (X ≃ₜ X)) :=
  fun _ _ hUV ↦ fixingSubgroup_antitone (compl_subset_compl.mpr hUV)

/-- The rigid stabilizer of the empty set is the trivial subgroup `⊥`. -/
@[simp] theorem rigidStabilizer_empty : rigidStabilizer (∅ : Set X) = ⊥ := by
  rw [rigidStabilizer_eq_fixingSubgroup_compl, compl_empty, fixingSubgroup_univ]

/-- The rigid stabilizer of `Set.univ` is the full homeomorphism group `⊤`. -/
@[simp] theorem rigidStabilizer_univ : rigidStabilizer (univ : Set X) = ⊤ := by
  rw [rigidStabilizer_eq_fixingSubgroup_compl, compl_univ, fixingSubgroup_empty]

end Definitions

/-! ### 2. Algebraic and topological calculus of supports and fixing subgroups -/

section SupportCalculus

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The moved-point set of `Homeomorph.refl X` is empty. -/
@[simp] theorem movedPts_refl : (Homeomorph.refl X).movedPts = ∅ := by ext x; simp

/-- The moved-point set of `1 : X ≃ₜ X` is empty. -/
@[simp] theorem movedPts_one : (1 : X ≃ₜ X).movedPts = ∅ := movedPts_refl

/-- The topological support of `Homeomorph.refl X` is empty. -/
@[simp] theorem topologicalSupport_refl : (Homeomorph.refl X).topologicalSupport = ∅ := by
  rw [topologicalSupport_def, movedPts_refl, closure_empty]

/-- The topological support of `1 : X ≃ₜ X` is empty. -/
@[simp]
theorem topologicalSupport_one : (1 : X ≃ₜ X).topologicalSupport = ∅ := topologicalSupport_refl

/-- The moved-point set of `h : X ≃ₜ X` is empty if and only if `h = 1` (`Homeomorph.refl X`). -/
@[simp] theorem movedPts_eq_empty_iff {h : X ≃ₜ X} : h.movedPts = ∅ ↔ h = 1 := by
  rw [eq_empty_iff_forall_notMem, Homeomorph.ext_iff]
  simp only [notMem_movedPts_iff, one_apply]

/-- The topological support of `h : X ≃ₜ X` is empty if and only if its moved-point set is
empty. -/
theorem topologicalSupport_eq_empty_iff_movedPts_eq_empty {h : X ≃ₜ X} :
    h.topologicalSupport = ∅ ↔ h.movedPts = ∅ :=
  closure_empty_iff h.movedPts

/-- The topological support of `h : X ≃ₜ X` is empty if and only if `h = 1`. -/
@[simp] theorem topologicalSupport_eq_empty_iff {h : X ≃ₜ X} : h.topologicalSupport = ∅ ↔ h = 1 :=
  topologicalSupport_eq_empty_iff_movedPts_eq_empty.trans movedPts_eq_empty_iff

/-- Inverting `h` (`h.symm`) preserves its moved-point set. -/
@[simp] theorem movedPts_symm (h : X ≃ₜ X) : h.symm.movedPts = h.movedPts := by
  ext x
  rw [mem_movedPts_iff, mem_movedPts_iff, ne_eq, ne_eq, h.symm_apply_eq, eq_comm]

/-- Group inversion `h⁻¹` preserves the moved-point set of `h`. -/
@[simp] theorem movedPts_inv (h : X ≃ₜ X) : (h⁻¹).movedPts = h.movedPts := movedPts_symm h

/-- Inverting `h` (`h.symm`) preserves its topological support. -/
@[simp] theorem topologicalSupport_symm (h : X ≃ₜ X) :
    h.symm.topologicalSupport = h.topologicalSupport := by
  rw [topologicalSupport_def, movedPts_symm, ← topologicalSupport_def]

/-- Group inversion `h⁻¹` preserves the topological support of `h`. -/
@[simp]
theorem topologicalSupport_inv (h : X ≃ₜ X) : (h⁻¹).topologicalSupport = h.topologicalSupport :=
  topologicalSupport_symm h

/-- A self-homeomorphism `h : X ≃ₜ X` maps its moved-point set onto itself. -/
@[simp] theorem image_movedPts (h : X ≃ₜ X) : h '' h.movedPts = h.movedPts := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [mem_movedPts_iff, ne_eq, h.injective.eq_iff]
  · intro hy
    refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
    rw [mem_movedPts_iff, h.apply_symm_apply, ne_comm, ← mem_movedPts_iff, movedPts_symm]
    exact hy

/-- A self-homeomorphism `h : X ≃ₜ X` maps its topological support onto itself. -/
@[simp] theorem image_topologicalSupport (h : X ≃ₜ X) :
    h '' h.topologicalSupport = h.topologicalSupport := by
  rw [topologicalSupport_def, h.image_closure, image_movedPts]

/-- The moved-point set of a group product `h * g` (`g.trans h`) is contained in the union of the
moved-point sets of `h` and `g`. -/
theorem movedPts_mul_subset (h g : X ≃ₜ X) :
    (h * g).movedPts ⊆ h.movedPts ∪ g.movedPts := by
  intro x hx
  rw [mem_union]
  by_contra! hnot
  exact hx (by simp [notMem_movedPts_iff.mp hnot.2, notMem_movedPts_iff.mp hnot.1])

/-- The moved-point set of `g.trans h` is contained in `g.movedPts ∪ h.movedPts`. -/
theorem movedPts_trans_subset (g h : X ≃ₜ X) :
    (g.trans h).movedPts ⊆ g.movedPts ∪ h.movedPts :=
  (movedPts_mul_subset h g).trans (union_comm _ _).subset

/-- The topological support of `h * g` is contained in
`h.topologicalSupport ∪ g.topologicalSupport`. -/
theorem topologicalSupport_mul_subset (h g : X ≃ₜ X) :
    (h * g).topologicalSupport ⊆ h.topologicalSupport ∪ g.topologicalSupport := by
  simpa only [topologicalSupport_def, closure_union] using closure_mono (movedPts_mul_subset h g)

/-- The topological support of `g.trans h` is contained in
`g.topologicalSupport ∪ h.topologicalSupport`. -/
theorem topologicalSupport_trans_subset (g h : X ≃ₜ X) :
    (g.trans h).topologicalSupport ⊆ g.topologicalSupport ∪ h.topologicalSupport :=
  (topologicalSupport_mul_subset h g).trans (union_comm _ _).subset

/-- Conjugating `h : X ≃ₜ X` by `e : X ≃ₜ Y` via `Homeomorph.homeoCongr e` transports moved points
by `e`. -/
@[simp] theorem movedPts_homeoCongr (e : X ≃ₜ Y) (h : X ≃ₜ X) :
    (homeoCongr e h).movedPts = e '' h.movedPts := by
  ext y
  rw [mem_movedPts_iff, homeoCongr_apply_apply, e.image_eq_preimage_symm, mem_preimage,
    mem_movedPts_iff, ne_eq, ne_eq, ← e.eq_symm_apply, eq_comm]

/-- Conjugating `h : X ≃ₜ X` by `e : X ≃ₜ Y` via `Homeomorph.homeoCongr e` transports topological
supports by `e`. -/
@[simp] theorem topologicalSupport_homeoCongr (e : X ≃ₜ Y) (h : X ≃ₜ X) :
    (homeoCongr e h).topologicalSupport = e '' h.topologicalSupport := by
  rw [topologicalSupport_def, movedPts_homeoCongr, ← e.image_closure, ← topologicalSupport_def]

private theorem homeoCongr_self_eq_conj (k h : X ≃ₜ X) : homeoCongr k h = k * h * k⁻¹ := by
  ext x; simp

/-- Conjugation formula for moved points inside `X ≃ₜ X`:
`(k * h * k⁻¹).movedPts = k '' h.movedPts`. -/
@[simp] theorem movedPts_conj (k h : X ≃ₜ X) : (k * h * k⁻¹).movedPts = k '' h.movedPts := by
  rw [← homeoCongr_self_eq_conj, movedPts_homeoCongr]

/-- Conjugation formula for topological supports inside `X ≃ₜ X`:
`(k * h * k⁻¹).topologicalSupport = k '' h.topologicalSupport`. -/
@[simp] theorem topologicalSupport_conj (k h : X ≃ₜ X) :
    (k * h * k⁻¹).topologicalSupport = k '' h.topologicalSupport := by
  rw [← homeoCongr_self_eq_conj, topologicalSupport_homeoCongr]

/-- For a closed subset `C : Set X` (without separation assumptions), the topological support of
`h` lies in `C` if and only if the moved-point set of `h` lies in `C`. -/
theorem topologicalSupport_subset_iff_movedPts_subset {C : Set X} (hC : IsClosed C)
    {h : X ≃ₜ X} : h.topologicalSupport ⊆ C ↔ h.movedPts ⊆ C :=
  hC.closure_subset_iff

/-- For a closed subset `C : Set X` (without separation assumptions), `h.topologicalSupport ⊆ C`
if and only if `h ∈ rigidStabilizer C`. -/
theorem topologicalSupport_subset_iff_mem_rigidStabilizer {C : Set X} (hC : IsClosed C)
    {h : X ≃ₜ X} : h.topologicalSupport ⊆ C ↔ h ∈ rigidStabilizer C :=
  (topologicalSupport_subset_iff_movedPts_subset hC).trans
    mem_rigidStabilizer_iff_movedPts_subset.symm

/-- Conjugation by `e : X ≃ₜ Y` maps `fixingSubgroup A` onto `fixingSubgroup (e '' A)`. -/
@[simp] theorem fixingSubgroup_map_homeoCongr (e : X ≃ₜ Y) (A : Set X) :
    (fixingSubgroup A).map (homeoCongr e : (X ≃ₜ X) →* (Y ≃ₜ Y)) = fixingSubgroup (e '' A) := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, mem_fixingSubgroup_iff, forall_mem_image]
  refine ⟨fun ⟨h, hh, hgh⟩ x hx ↦ ?_, fun hg ↦ ⟨(homeoCongr e).symm g, fun x hx ↦ ?_,
    (homeoCongr e).apply_symm_apply g⟩⟩
  · rw [← hgh, homeoCongr_apply_apply, e.symm_apply_apply, hh x hx]
  · rw [homeoCongr_symm, homeoCongr_apply_apply, symm_symm, hg hx, e.symm_apply_apply]

/-- Conjugation by `e : X ≃ₜ Y` maps `rigidStabilizer U` onto `rigidStabilizer (e '' U)`. -/
@[simp] theorem rigidStabilizer_map_homeoCongr (e : X ≃ₜ Y) (U : Set X) :
    (rigidStabilizer U).map (homeoCongr e : (X ≃ₜ X) →* (Y ≃ₜ Y)) = rigidStabilizer (e '' U) := by
  rw [rigidStabilizer_eq_fixingSubgroup_compl, fixingSubgroup_map_homeoCongr, e.image_compl,
    ← rigidStabilizer_eq_fixingSubgroup_compl]

end SupportCalculus

section HausdorffAndTopologies

variable {X : Type*} [TopologicalSpace X]

/-- On a Hausdorff space `X`, the moved-point set `h.movedPts` of `h : X ≃ₜ X` is open. -/
theorem isOpen_movedPts [T2Space X] (h : X ≃ₜ X) : IsOpen h.movedPts :=
  (_root_.isClosed_fixedPoints h.continuous).isOpen_compl

/-- On a Hausdorff space `X`, fixing `closure A` pointwise is equivalent to fixing `A`
pointwise. -/
@[simp] theorem fixingSubgroup_closure_eq [T2Space X] (A : Set X) :
    fixingSubgroup (closure A) = fixingSubgroup A := by
  refine le_antisymm (fixingSubgroup_antitone subset_closure) fun h hh ↦ ?_
  rw [mem_fixingSubgroup_iff] at hh ⊢
  exact (_root_.isClosed_fixedPoints h.continuous).closure_subset_iff.mpr hh

/-- Under any topology on `X ≃ₜ X` for which point evaluation `h ↦ h x` is continuous at every
`x ∈ A` (in particular, any `ContinuousEvalConst (X ≃ₜ X) X X` topology) and `X` is Hausdorff, the
pointwise fixing subgroup `fixingSubgroup A` is closed in `X ≃ₜ X`. -/
theorem isClosed_fixingSubgroup [T2Space X] {A : Set X} (τ : TopologicalSpace (X ≃ₜ X))
    (heval : ∀ x ∈ A, @Continuous (X ≃ₜ X) X τ _ (fun h ↦ h x)) :
    @IsClosed (X ≃ₜ X) τ (fixingSubgroup A : Set (X ≃ₜ X)) := by
  let _ : TopologicalSpace (X ≃ₜ X) := τ
  have hset : (fixingSubgroup A : Set (X ≃ₜ X)) = ⋂ x ∈ A, {h : X ≃ₜ X | h x = x} := by
    ext h; simp [SetLike.mem_coe]
  rw [hset]
  exact isClosed_biInter fun x hx ↦ isClosed_eq (heval x hx) continuous_const

/-- On a Hausdorff space `X`, `fixingSubgroup A` is closed in `X ≃ₜ X` equipped with the forward
compact-open topology `Homeomorph.forwardCompactOpen`. -/
theorem isClosed_fixingSubgroup_compactOpen [T2Space X] (A : Set X) :
    IsClosed[forwardCompactOpen] (fixingSubgroup A : Set (X ≃ₜ X)) := by
  refine isClosed_fixingSubgroup forwardCompactOpen fun x _ ↦ ?_
  let _ : TopologicalSpace (X ≃ₜ X) := forwardCompactOpen
  have hev : Continuous (fun f : C(X, X) ↦ f x) := continuous_eval_const x
  simpa only [Function.comp_def, toContinuousMap_apply] using
    hev.comp isInducing_toContinuousMap_forwardCompactOpen.continuous

/-- On a Hausdorff space `X`, `fixingSubgroup A` is closed in `X ≃ₜ X` equipped with Arens's
bilateral compact-open topology (`Homeomorph.bilateralCompactOpen`). -/
theorem isClosed_fixingSubgroup_bilateral [T2Space X] (A : Set X) :
    IsClosed (fixingSubgroup A : Set (X ≃ₜ X)) :=
  isClosed_fixingSubgroup bilateralCompactOpen fun x _ ↦ continuous_eval_const x

end HausdorffAndTopologies

section DisjointAndCommutators

variable {X : Type*} [TopologicalSpace X]

/-- Self-homeomorphisms with disjoint moved-point sets commute in `X ≃ₜ X`. -/
theorem commute_of_disjoint_movedPts {h g : X ≃ₜ X} (hdisj : Disjoint h.movedPts g.movedPts) :
    Commute h g := by
  rw [commute_iff_eq]
  ext x
  change h (g x) = g (h x)
  by_cases hxh : x ∈ h.movedPts
  · have hxh' : h x ∈ h.movedPts := h.image_movedPts ▸ mem_image_of_mem h hxh
    rw [notMem_movedPts_iff.mp (disjoint_left.mp hdisj hxh),
      notMem_movedPts_iff.mp (disjoint_left.mp hdisj hxh')]
  · rw [notMem_movedPts_iff] at hxh
    by_cases hxg : x ∈ g.movedPts
    · have hxg' : g x ∈ g.movedPts := g.image_movedPts ▸ mem_image_of_mem g hxg
      rw [hxh, notMem_movedPts_iff.mp (disjoint_right.mp hdisj hxg')]
    · rw [notMem_movedPts_iff] at hxg
      rw [hxg, hxh, hxg]

/-- Self-homeomorphisms with disjoint moved-point sets commute under `Homeomorph.trans`. -/
theorem trans_comm_of_disjoint_movedPts {h g : X ≃ₜ X} (hdisj : Disjoint h.movedPts g.movedPts) :
    h.trans g = g.trans h :=
  (commute_of_disjoint_movedPts hdisj.symm).eq

/-- Self-homeomorphisms with disjoint topological supports commute in `X ≃ₜ X`. -/
theorem commute_of_disjoint_topologicalSupport {h g : X ≃ₜ X}
    (hdisj : Disjoint h.topologicalSupport g.topologicalSupport) : Commute h g :=
  commute_of_disjoint_movedPts
    (hdisj.mono (subset_topologicalSupport h) (subset_topologicalSupport g))

/-- Self-homeomorphisms with disjoint topological supports commute under `Homeomorph.trans`. -/
theorem trans_comm_of_disjoint_topologicalSupport {h g : X ≃ₜ X}
    (hdisj : Disjoint h.topologicalSupport g.topologicalSupport) : h.trans g = g.trans h :=
  (commute_of_disjoint_topologicalSupport hdisj.symm).eq

/-- Left moved-point bound for the commutator `⁅h, g⁆ = h * g * h⁻¹ * g⁻¹`:
`⁅h, g⁆.movedPts ⊆ h.movedPts ∪ g '' h.movedPts`. -/
theorem movedPts_commutator_subset_left (h g : X ≃ₜ X) :
    ⁅h, g⁆.movedPts ⊆ h.movedPts ∪ g '' h.movedPts := by
  have hcomm : ⁅h, g⁆ = h * (g * h⁻¹ * g⁻¹) := by simp [commutatorElement_def, mul_assoc]
  simpa only [hcomm, movedPts_conj, movedPts_inv] using movedPts_mul_subset h (g * h⁻¹ * g⁻¹)

/-- Right moved-point bound for the commutator `⁅h, g⁆ = h * g * h⁻¹ * g⁻¹`:
`⁅h, g⁆.movedPts ⊆ g.movedPts ∪ h '' g.movedPts`. -/
theorem movedPts_commutator_subset_right (h g : X ≃ₜ X) :
    ⁅h, g⁆.movedPts ⊆ g.movedPts ∪ h '' g.movedPts := by
  rw [commutatorElement_def]
  simpa only [movedPts_conj, movedPts_inv, union_comm] using
    movedPts_mul_subset (h * g * h⁻¹) g⁻¹

/-- Left topological-support bound for the commutator `⁅h, g⁆`:
`⁅h, g⁆.topologicalSupport ⊆ h.topologicalSupport ∪ g '' h.topologicalSupport`. -/
theorem topologicalSupport_commutator_subset_left (h g : X ≃ₜ X) :
    ⁅h, g⁆.topologicalSupport ⊆ h.topologicalSupport ∪ g '' h.topologicalSupport := by
  simpa only [topologicalSupport_def, closure_union, ← g.image_closure] using
    closure_mono (movedPts_commutator_subset_left h g)

/-- Right topological-support bound for the commutator `⁅h, g⁆`:
`⁅h, g⁆.topologicalSupport ⊆ g.topologicalSupport ∪ h '' g.topologicalSupport`. -/
theorem topologicalSupport_commutator_subset_right (h g : X ≃ₜ X) :
    ⁅h, g⁆.topologicalSupport ⊆ g.topologicalSupport ∪ h '' g.topologicalSupport := by
  simpa only [topologicalSupport_def, closure_union, ← h.image_closure] using
    closure_mono (movedPts_commutator_subset_right h g)

end DisjointAndCommutators

/-! ### 3. Compactly supported homeomorphisms, restriction, and open extension -/

section CompactSupportSubgroup

/-- The subgroup $\mathrm{Homeo}_c(X) \le \mathrm{Homeo}(X)$ of self-homeomorphisms of `X` with
compact topological support. -/
def compactSupportSubgroup (X : Type*) [TopologicalSpace X] : Subgroup (X ≃ₜ X) where
  carrier := {h : X ≃ₜ X | h.HasCompactTopologicalSupport}
  one_mem' := hasCompactFixedSupport_id X
  mul_mem' {h g} hh hg := HasCompactFixedSupport.comp (f := h) (g := g) hh hg
  inv_mem' {h} hh := HasCompactFixedSupport.symm (f := h.toEquiv) hh

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Membership characterization for `Homeomorph.compactSupportSubgroup`. -/
@[simp, grind =] theorem mem_compactSupportSubgroup_iff {h : X ≃ₜ X} :
    h ∈ compactSupportSubgroup X ↔ h.HasCompactTopologicalSupport := Iff.rfl

/-- Conjugating by `e : X ≃ₜ Y` preserves compact topological support. -/
theorem hasCompactTopologicalSupport_homeoCongr_iff (e : X ≃ₜ Y) (h : X ≃ₜ X) :
    (homeoCongr e h).HasCompactTopologicalSupport ↔ h.HasCompactTopologicalSupport := by
  rw [hasCompactTopologicalSupport_iff, hasCompactTopologicalSupport_iff,
    topologicalSupport_homeoCongr, e.isCompact_image]

/-- The subgroup `compactSupportSubgroup X` is normal in `X ≃ₜ X`. -/
instance instNormalCompactSupportSubgroup : (compactSupportSubgroup X).Normal where
  conj_mem h hh k := by
    rw [mem_compactSupportSubgroup_iff, ← homeoCongr_self_eq_conj,
      hasCompactTopologicalSupport_homeoCongr_iff]
    exact hh

/-- Group isomorphism `compactSupportSubgroup X ≃* compactSupportSubgroup Y` induced by
conjugation `Homeomorph.homeoCongr e` along a homeomorphism `e : X ≃ₜ Y`. -/
def compactSupportCongr (e : X ≃ₜ Y) :
    compactSupportSubgroup X ≃* compactSupportSubgroup Y where
  toFun h := ⟨homeoCongr e h.val,
      (hasCompactTopologicalSupport_homeoCongr_iff e h.val).mpr h.property⟩
  invFun g := ⟨homeoCongr e.symm g.val,
    (hasCompactTopologicalSupport_homeoCongr_iff e.symm g.val).mpr g.property⟩
  left_inv h := by ext x; simp
  right_inv g := by ext y; simp
  map_mul' h₁ h₂ := Subtype.ext (map_mul (homeoCongr e) h₁.val h₂.val)

/-- Coercion formula for `Homeomorph.compactSupportCongr`. -/
@[simp] theorem coe_compactSupportCongr_apply (e : X ≃ₜ Y) (h : compactSupportSubgroup X) :
    (compactSupportCongr e h : Y ≃ₜ Y) = homeoCongr e h.val := by rfl

/-- The inverse of `compactSupportCongr e` is `compactSupportCongr e.symm`. -/
@[simp] theorem compactSupportCongr_symm (e : X ≃ₜ Y) :
    (compactSupportCongr e).symm = compactSupportCongr e.symm := by ext h x; rfl

/-- On a compact space `X`, every self-homeomorphism has compact topological support, so
`compactSupportSubgroup X = ⊤`. -/
@[simp] theorem compactSupportSubgroup_eq_top [CompactSpace X] : compactSupportSubgroup X = ⊤ := by
  ext h; simp [h.isClosed_topologicalSupport.isCompact]

/-- On a Hausdorff space `X`, `h ∈ compactSupportSubgroup X` if and only if `h` belongs to
`rigidStabilizer K` for some compact subset `K : Set X`. -/
theorem mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer [T2Space X]
    {h : X ≃ₜ X} :
    h ∈ compactSupportSubgroup X ↔ ∃ K : Set X, IsCompact K ∧ h ∈ rigidStabilizer K := by
  refine ⟨fun hh ↦ ⟨h.topologicalSupport, hasCompactTopologicalSupport_iff.mp hh,
    (topologicalSupport_subset_iff_mem_rigidStabilizer
      h.isClosed_topologicalSupport).mp Subset.rfl⟩, ?_⟩
  rintro ⟨K, hK, hhK⟩
  rw [mem_compactSupportSubgroup_iff, hasCompactTopologicalSupport_iff]
  exact hK.of_isClosed_subset h.isClosed_topologicalSupport
    ((topologicalSupport_subset_iff_mem_rigidStabilizer hK.isClosed).mpr hhK)

/-- On a Hausdorff space `X`, `compactSupportSubgroup X` is the directed union (hence `iSup`) of
`rigidStabilizer K` over all compact subsets `K : Set X`. -/
theorem compactSupportSubgroup_eq_iSup_rigidStabilizer [T2Space X] :
    compactSupportSubgroup X = ⨆ K : {K : Set X // IsCompact K}, rigidStabilizer K.val := by
  refine le_antisymm (fun h hh ↦ ?_) (iSup_le fun K h hhK ↦
    mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer.mpr ⟨K.val, K.property,
        hhK⟩)
  obtain ⟨K, hK, hhK⟩ := mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer.mp hh
  exact Subgroup.mem_iSup_of_mem ⟨K, hK⟩ hhK

/-- Set-level directed union identity on a Hausdorff space `X`: the carrier of
`compactSupportSubgroup X` equals the union of the carriers of `rigidStabilizer K` over all compact
subsets `K : Set X`. -/
theorem coe_compactSupportSubgroup_eq_biUnion_rigidStabilizer [T2Space X] :
    (compactSupportSubgroup X : Set (X ≃ₜ X)) =
      ⋃ K : {K : Set X // IsCompact K}, (rigidStabilizer K.val : Set (X ≃ₜ X)) := by
  ext h
  simp only [SetLike.mem_coe, mem_iUnion, Subtype.exists, exists_prop,
    mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer]

end CompactSupportSubgroup

section RestrictionAndExtension

variable {X : Type*} [TopologicalSpace X]

/-- Restricting a self-homeomorphism `h : X ≃ₜ X` that stabilizes `U : Set X` setwise (`h '' U = U`)
to the subspace `U`. -/
def restrictSetHomeomorph {U : Set X} (h : X ≃ₜ X) (hU : h '' U = U) : U ≃ₜ U :=
  h.sets ((h.preimage_image U).symm.trans (congrArg (h ⁻¹' ·) hU))

/-- Pointwise evaluation of `Homeomorph.restrictSetHomeomorph` inside `X`. -/
@[simp] theorem coe_restrictSetHomeomorph_apply {U : Set X} (h : X ≃ₜ X) (hU : h '' U = U) (x : U) :
    (restrictSetHomeomorph h hU x : X) = h x := by rfl

/-- Pointwise inverse evaluation of `Homeomorph.restrictSetHomeomorph` inside `X`. -/
@[simp]
theorem coe_restrictSetHomeomorph_symm_apply {U : Set X} (h : X ≃ₜ X) (hU : h '' U = U) (x : U) :
    ((restrictSetHomeomorph h hU).symm x : X) = h.symm x := by rfl

/-- Group homomorphism $\mathrm{res}_U \colon H \to \mathrm{Homeo}(U)$ restricting any subgroup
`H : Subgroup (X ≃ₜ X)` that stabilizes `U : Set X` setwise (`∀ h ∈ H, h '' U = U`) to `U ≃ₜ U`. -/
def setwiseStabilizerRestrictMonoidHom (U : Set X) (H : Subgroup (X ≃ₜ X))
    (hH : ∀ h ∈ H, h '' U = U) : H →* (U ≃ₜ U) where
  toFun h := restrictSetHomeomorph h.val (hH h.val h.property)
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- Pointwise evaluation of `Homeomorph.setwiseStabilizerRestrictMonoidHom` inside `X`. -/
@[simp] theorem coe_setwiseStabilizerRestrictMonoidHom_apply (U : Set X) (H : Subgroup (X ≃ₜ X))
    (hH : ∀ h ∈ H, h '' U = U) (h : H) (x : U) :
    (setwiseStabilizerRestrictMonoidHom U H hH h x : X) = h.val x := by rfl

/-- Every element of `rigidStabilizer U` stabilizes `U` setwise. -/
theorem image_eq_self_of_mem_rigidStabilizer {U : Set X} {h : X ≃ₜ X}
    (hh : h ∈ rigidStabilizer U) : h '' U = U := by
  rw [mem_rigidStabilizer_iff] at hh
  have hcompl : h '' Uᶜ = Uᶜ := by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [hh x hx], fun hy ↦ ⟨y, hy, hh y hy⟩⟩
  rw [← compl_compl U, h.image_compl, hcompl, compl_compl]

/-- Restriction homomorphism $\mathrm{res}_U \colon \mathrm{Rist}(U) \to \mathrm{Homeo}(U)$ for an
arbitrary subset `U : Set X`. -/
def rigidStabilizerRestrictMonoidHom (U : Set X) : rigidStabilizer U →* (U ≃ₜ U) :=
  setwiseStabilizerRestrictMonoidHom U (rigidStabilizer U) fun _ hh ↦
    image_eq_self_of_mem_rigidStabilizer hh

/-- Pointwise evaluation of `Homeomorph.rigidStabilizerRestrictMonoidHom` inside `X`. -/
@[simp]
theorem coe_rigidStabilizerRestrictMonoidHom_apply (U : Set X) (h : rigidStabilizer U) (x : U) :
    (rigidStabilizerRestrictMonoidHom U h x : X) = h.val x := by rfl

/-- Pointwise inverse evaluation of `Homeomorph.rigidStabilizerRestrictMonoidHom` inside `X`. -/
@[simp]
theorem coe_rigidStabilizerRestrictMonoidHom_symm_apply (U : Set X) (h : rigidStabilizer U)
    (x : U) : ((rigidStabilizerRestrictMonoidHom U h).symm x : X) = h.val.symm x := by rfl

/-- The restriction homomorphism `rigidStabilizerRestrictMonoidHom U` is injective for every subset
`U : Set X`. -/
theorem rigidStabilizerRestrictMonoidHom_injective (U : Set X) :
    Injective (rigidStabilizerRestrictMonoidHom U) := by
  rw [injective_iff_map_eq_one]
  intro h hh
  ext x
  by_cases hxU : x ∈ U
  · simpa using congrArg (fun f : U ≃ₜ U ↦ (f ⟨x, hxU⟩ : X)) hh
  · exact mem_rigidStabilizer_iff.mp h.property x hxU

/-- Codomain-restricted restriction homomorphism
$\mathrm{Rist}_X(C) \to \mathrm{Rist}_U(C \cap U)$ for `C ⊆ U`. -/
def rigidStabilizerRestrictToSubspaceMonoidHom {U C : Set X} (hCU : C ⊆ U) :
    rigidStabilizer C →* rigidStabilizer ((↑) ⁻¹' C : Set U) where
  toFun h :=
    ⟨rigidStabilizerRestrictMonoidHom U ⟨h.val, rigidStabilizer_mono hCU h.property⟩,
      mem_rigidStabilizer_iff.mpr fun x hx ↦ Subtype.ext
          (mem_rigidStabilizer_iff.mp h.property x.val hx)⟩
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- Pointwise evaluation of `Homeomorph.rigidStabilizerRestrictToSubspaceMonoidHom` inside `X`. -/
@[simp] theorem coe_rigidStabilizerRestrictToSubspaceMonoidHom_apply {U C : Set X} (hCU : C ⊆ U)
    (h : rigidStabilizer C) (x : U) :
    ((rigidStabilizerRestrictToSubspaceMonoidHom hCU h : U ≃ₜ U) x : X) = h.val x := by rfl

/-- Explicit extension by the identity outside `U` of a subspace homeomorphism `f : U ≃ₜ U`
belonging to `rigidStabilizer ((↑) ⁻¹' C : Set U)` where `U ⊆ X` is open, `C ⊆ X` is closed, and
`C ⊆ U`. -/
noncomputable def extendOpenRigidHomeomorph {U C : Set X} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) (f : rigidStabilizer ((↑) ⁻¹' C : Set U)) : X ≃ₜ X :=
  hU.isOpenEmbedding_subtypeVal.extendHomeomorph f.val hC (by simpa using hCU) fun x hx ↦
    mem_rigidStabilizer_iff.mp f.property x hx

/-- On the open piece `U`, `extendOpenRigidHomeomorph` agrees with `f`. -/
@[simp] theorem extendOpenRigidHomeomorph_apply_coe {U C : Set X} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) (f : rigidStabilizer ((↑) ⁻¹' C : Set U)) (x : U) :
    extendOpenRigidHomeomorph hU hC hCU f x = f.val x :=
  hU.isOpenEmbedding_subtypeVal.extendHomeomorph_apply_image f.val hC _ _ x

/-- Outside `U`, `extendOpenRigidHomeomorph` fixes every point. -/
theorem extendOpenRigidHomeomorph_apply_of_notMem {U C : Set X} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) (f : rigidStabilizer ((↑) ⁻¹' C : Set U)) {x : X} (hx : x ∉ U) :
    extendOpenRigidHomeomorph hU hC hCU f x = x :=
  hU.isOpenEmbedding_subtypeVal.extendHomeomorph_apply_of_notMem f.val hC _ _ fun hxC ↦ hx (hCU hxC)

/-- Outside the closed support `C`, `extendOpenRigidHomeomorph` fixes every point. -/
theorem extendOpenRigidHomeomorph_apply_of_notMem_closed {U C : Set X} (hU : IsOpen U)
    (hC : IsClosed C) (hCU : C ⊆ U) (f : rigidStabilizer ((↑) ⁻¹' C : Set U)) {x : X}
    (hx : x ∉ C) : extendOpenRigidHomeomorph hU hC hCU f x = x :=
  hU.isOpenEmbedding_subtypeVal.extendHomeomorph_apply_of_notMem f.val hC _ _ hx

/-- `extendOpenRigidHomeomorph` maps `rigidStabilizer ((↑) ⁻¹' C : Set U)` into
`rigidStabilizer C`. -/
theorem extendOpenRigidHomeomorph_mem_rigidStabilizer {U C : Set X} (hU : IsOpen U)
    (hC : IsClosed C) (hCU : C ⊆ U) (f : rigidStabilizer ((↑) ⁻¹' C : Set U)) :
    extendOpenRigidHomeomorph hU hC hCU f ∈ rigidStabilizer C :=
  mem_rigidStabilizer_iff.mpr fun _ hx ↦
    extendOpenRigidHomeomorph_apply_of_notMem_closed hU hC hCU f hx

/-- Extension-by-identity group isomorphism
$\mathrm{ext}_{U, C} \colon \mathrm{Rist}_U(C) \xrightarrow{\sim} \mathrm{Rist}_X(C)$ for an open
subset `U : Set X` and a closed subset `C : Set X` satisfying `C ⊆ U`, inverse to the
codomain-restricted restriction homomorphism `rigidStabilizerRestrictToSubspaceMonoidHom hCU`. -/
noncomputable def rigidStabilizerExtendMulEquiv {U C : Set X} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) : rigidStabilizer ((↑) ⁻¹' C : Set U) ≃* rigidStabilizer C where
  toFun f := ⟨extendOpenRigidHomeomorph hU hC hCU f,
    extendOpenRigidHomeomorph_mem_rigidStabilizer hU hC hCU f⟩
  invFun h := rigidStabilizerRestrictToSubspaceMonoidHom hCU h
  left_inv f := by ext x; exact extendOpenRigidHomeomorph_apply_coe hU hC hCU f x
  right_inv h := by
    ext x
    by_cases hxU : x ∈ U
    · exact extendOpenRigidHomeomorph_apply_coe hU hC hCU
        (rigidStabilizerRestrictToSubspaceMonoidHom hCU h) ⟨x, hxU⟩
    · have hxC : x ∉ C := fun hmem ↦ hxU (hCU hmem)
      exact (extendOpenRigidHomeomorph_apply_of_notMem hU hC hCU _ hxU).trans
        (mem_rigidStabilizer_iff.mp h.property x hxC).symm
  map_mul' f g := by
    ext x
    by_cases hxU : x ∈ U
    · change extendOpenRigidHomeomorph hU hC hCU (f * g) (⟨x, hxU⟩ : U) =
        extendOpenRigidHomeomorph hU hC hCU f (extendOpenRigidHomeomorph hU hC hCU g (⟨x, hxU⟩ : U))
      rw [extendOpenRigidHomeomorph_apply_coe, extendOpenRigidHomeomorph_apply_coe,
        extendOpenRigidHomeomorph_apply_coe]
      rfl
    · simp only [Subgroup.coe_mul, mul_apply,
        extendOpenRigidHomeomorph_apply_of_notMem hU hC hCU _ hxU]

/-- On `U`, `rigidStabilizerExtendMulEquiv` evaluates to `f`. -/
@[simp]
theorem rigidStabilizerExtendMulEquiv_apply_coe {U C : Set X} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) (f : rigidStabilizer ((↑) ⁻¹' C : Set U)) (x : U) :
    (rigidStabilizerExtendMulEquiv hU hC hCU f : X ≃ₜ X) x = f.val x :=
  extendOpenRigidHomeomorph_apply_coe hU hC hCU f x

/-- The inverse of `rigidStabilizerExtendMulEquiv hU hC hCU` equals the restriction homomorphism
`rigidStabilizerRestrictToSubspaceMonoidHom hCU`. -/
@[simp] theorem rigidStabilizerExtendMulEquiv_symm_eq_restrict {U C : Set X} (hU : IsOpen U)
    (hC : IsClosed C) (hCU : C ⊆ U) :
    ((rigidStabilizerExtendMulEquiv hU hC hCU).symm :
        rigidStabilizer C →* rigidStabilizer ((↑) ⁻¹' C : Set U)) =
      rigidStabilizerRestrictToSubspaceMonoidHom hCU := by ext h x; rfl

end RestrictionAndExtension

/-! ### 4. Nontriviality and properness on the real line -/

section RealLineWitnesses

private noncomputable def realBumpToFun (x : ℝ) : ℝ :=
  if x ≤ -1 then x
  else if x ≤ 0 then (3 / 2 : ℝ) * x + 1 / 2
  else if x ≤ 1 then (1 / 2 : ℝ) * x + 1 / 2
  else x

private noncomputable def realBumpInvFun (y : ℝ) : ℝ :=
  if y ≤ -1 then y
  else if y ≤ 1 / 2 then (2 / 3 : ℝ) * (y - 1 / 2)
  else if y ≤ 1 then 2 * y - 1
  else y

private theorem continuous_realBumpToFun : Continuous realBumpToFun := by
  have h1 : Continuous (fun x : ℝ ↦ if x ≤ 1 then (1 / 2 : ℝ) * x + 1 / 2 else x) :=
    continuous_if_le continuous_id continuous_const
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      continuous_id.continuousOn (fun x hx ↦ by rw [hx]; ring)
  have h0 : Continuous (fun x : ℝ ↦
      if x ≤ 0 then (3 / 2 : ℝ) * x + 1 / 2
      else if x ≤ 1 then (1 / 2 : ℝ) * x + 1 / 2 else x) :=
    continuous_if_le continuous_id continuous_const
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      h1.continuousOn (fun x hx ↦ by rw [hx]; norm_num)
  exact continuous_if_le continuous_id continuous_const continuous_id.continuousOn h0.continuousOn
    (fun x hx ↦ by rw [hx]; norm_num)

private theorem continuous_realBumpInvFun : Continuous realBumpInvFun := by
  have h1 : Continuous (fun y : ℝ ↦ if y ≤ 1 then 2 * y - 1 else y) :=
    continuous_if_le continuous_id continuous_const
      ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      continuous_id.continuousOn (fun y hy ↦ by rw [hy]; ring)
  have h0 : Continuous (fun y : ℝ ↦
      if y ≤ 1 / 2 then (2 / 3 : ℝ) * (y - 1 / 2)
      else if y ≤ 1 then 2 * y - 1 else y) :=
    continuous_if_le continuous_id continuous_const
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      h1.continuousOn (fun y hy ↦ by rw [hy]; norm_num)
  exact continuous_if_le continuous_id continuous_const continuous_id.continuousOn h0.continuousOn
    (fun y hy ↦ by rw [hy]; norm_num)

/-- Explicit piecewise affine bump homeomorphism $\psi \colon \mathbb{R} \to \mathbb{R}$ fixing
$\mathbb{R} \setminus (-1, 1)$ pointwise and sending $0 \mapsto 1/2$:
$\psi(x) = x$ for $|x| \ge 1$, $\psi(x) = \frac{3}{2}x + \frac{1}{2}$ for $-1 \le x \le 0$, and
$\psi(x) = \frac{1}{2}x + \frac{1}{2}$ for $0 \le x \le 1$. -/
noncomputable def realBumpHomeomorph : ℝ ≃ₜ ℝ where
  toFun := realBumpToFun
  invFun := realBumpInvFun
  left_inv x := by dsimp only [realBumpToFun, realBumpInvFun]; split_ifs <;> linarith
  right_inv y := by dsimp only [realBumpToFun, realBumpInvFun]; split_ifs <;> linarith
  continuous_toFun := continuous_realBumpToFun
  continuous_invFun := continuous_realBumpInvFun

/-- Evaluating `Homeomorph.realBumpHomeomorph` at `0` gives `1 / 2`. -/
@[simp] theorem realBumpHomeomorph_apply_zero : realBumpHomeomorph 0 = (1 / 2 : ℝ) := by
  change realBumpToFun 0 = 1 / 2; dsimp [realBumpToFun]; norm_num

/-- `Homeomorph.realBumpHomeomorph` fixes every real number outside `(-1, 1)`. -/
theorem realBumpHomeomorph_apply_of_notMem_Ioo {x : ℝ} (hx : x ∉ Ioo (-1 : ℝ) 1) :
    realBumpHomeomorph x = x := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  change realBumpToFun x = x
  dsimp [realBumpToFun]
  rcases hx with hx | hx <;> split_ifs <;> linarith

/-- The moved-point set of `Homeomorph.realBumpHomeomorph` is the open interval `(-1, 1)`. -/
@[simp] theorem movedPts_realBumpHomeomorph :
    realBumpHomeomorph.movedPts = Ioo (-1 : ℝ) 1 := by
  ext x
  rw [mem_movedPts_iff]
  refine ⟨fun hx ↦ by by_contra hxI; exact hx (realBumpHomeomorph_apply_of_notMem_Ioo hxI), ?_⟩
  rintro ⟨hleft, hright⟩
  change realBumpToFun x ≠ x
  dsimp [realBumpToFun]
  split_ifs <;> linarith

/-- The topological support of `Homeomorph.realBumpHomeomorph` is the compact interval `[-1, 1]`. -/
@[simp] theorem topologicalSupport_realBumpHomeomorph :
    realBumpHomeomorph.topologicalSupport = Icc (-1 : ℝ) 1 := by
  rw [topologicalSupport_def, movedPts_realBumpHomeomorph, closure_Ioo (by norm_num)]

/-- The piecewise affine bump homeomorphism `Homeomorph.realBumpHomeomorph` has compact topological
support. -/
theorem hasCompactTopologicalSupport_realBumpHomeomorph :
    realBumpHomeomorph.HasCompactTopologicalSupport := by
  rw [hasCompactTopologicalSupport_iff, topologicalSupport_realBumpHomeomorph]
  exact isCompact_Icc

/-- `Homeomorph.realBumpHomeomorph` belongs to `compactSupportSubgroup ℝ`. -/
theorem realBumpHomeomorph_mem_compactSupportSubgroup :
    realBumpHomeomorph ∈ compactSupportSubgroup ℝ :=
  hasCompactTopologicalSupport_realBumpHomeomorph

/-- `Homeomorph.realBumpHomeomorph` is not the identity homeomorphism of `ℝ`. -/
theorem realBumpHomeomorph_ne_one : realBumpHomeomorph ≠ 1 := by
  intro h
  have h0 : realBumpHomeomorph 0 = (1 : ℝ ≃ₜ ℝ) 0 := congrArg (fun f : ℝ ≃ₜ ℝ ↦ f 0) h
  rw [realBumpHomeomorph_apply_zero, one_apply] at h0
  norm_num at h0

/-- The subgroup `compactSupportSubgroup ℝ` of compactly supported self-homeomorphisms of `ℝ` is
nontrivial. -/
instance instNontrivialCompactSupportSubgroupReal : Nontrivial (compactSupportSubgroup ℝ) :=
  ⟨⟨realBumpHomeomorph, realBumpHomeomorph_mem_compactSupportSubgroup⟩, 1,
    Subtype.coe_ne_coe.mp realBumpHomeomorph_ne_one⟩

/-- The moved-point set of unit translation `Homeomorph.addRight (1 : ℝ)` on `ℝ` is `Set.univ`. -/
@[simp] theorem movedPts_addRight_one : (Homeomorph.addRight (1 : ℝ)).movedPts = univ := by
  ext x; simp only [mem_movedPts_iff, coe_addRight, mem_univ, iff_true]; linarith

/-- The topological support of `Homeomorph.addRight (1 : ℝ)` on `ℝ` is `Set.univ`. -/
@[simp] theorem topologicalSupport_addRight_one :
    (Homeomorph.addRight (1 : ℝ)).topologicalSupport = univ := by
  rw [topologicalSupport_def, movedPts_addRight_one, closure_univ]

/-- Unit translation `Homeomorph.addRight (1 : ℝ)` does not have compact topological support. -/
theorem not_hasCompactTopologicalSupport_addRight_one :
    ¬ (Homeomorph.addRight (1 : ℝ)).HasCompactTopologicalSupport := by
  rw [hasCompactTopologicalSupport_iff, topologicalSupport_addRight_one]
  intro hcomp
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  linarith [hM (mem_univ (M + 1))]

/-- Unit translation `Homeomorph.addRight (1 : ℝ)` does not belong to `compactSupportSubgroup ℝ`. -/
theorem addRight_one_notMem_compactSupportSubgroup :
    Homeomorph.addRight (1 : ℝ) ∉ compactSupportSubgroup ℝ :=
  not_hasCompactTopologicalSupport_addRight_one

/-- On `ℝ`, `compactSupportSubgroup ℝ` is a proper subgroup of `ℝ ≃ₜ ℝ`. -/
theorem compactSupportSubgroup_real_ne_top : compactSupportSubgroup ℝ ≠ ⊤ := by
  intro htop
  exact addRight_one_notMem_compactSupportSubgroup (htop ▸ Subgroup.mem_top _)

/-- Non-degenerate positive witness for `Homeomorph.HasCompactTopologicalSupport` on `ℝ`: there
exists a nontrivial self-homeomorphism of `ℝ` with compact topological support. -/
theorem exists_hasCompactTopologicalSupport_real :
    ∃ h : ℝ ≃ₜ ℝ, h ≠ 1 ∧ h.HasCompactTopologicalSupport :=
  ⟨realBumpHomeomorph, realBumpHomeomorph_ne_one, hasCompactTopologicalSupport_realBumpHomeomorph⟩

/-- Non-vacuity negative witness for `Homeomorph.HasCompactTopologicalSupport` on `ℝ`: there exists
a self-homeomorphism of `ℝ` without compact topological support. -/
theorem exists_not_hasCompactTopologicalSupport_real :
    ∃ h : ℝ ≃ₜ ℝ, ¬ h.HasCompactTopologicalSupport :=
  ⟨Homeomorph.addRight (1 : ℝ), not_hasCompactTopologicalSupport_addRight_one⟩

end RealLineWitnesses

end Homeomorph
