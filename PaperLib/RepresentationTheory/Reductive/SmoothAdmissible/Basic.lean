module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Smooth.Basic

import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Admissibility, Compact-Open Subgroup Bases, and Open Normal Cores

Point stabilizers (`Representation.stabilizer`), smoothness (`Representation.IsSmooth`), and
smooth vectors (`Representation.smoothVectors`) are provided upstream by
`Mathlib.RepresentationTheory.Stabilizer` and `TauCeti.RepresentationTheory.Smooth.Basic`, which
this module publicly re-exports.

This module develops admissibility (`Representation.IsAdmissible`) over upstream
`Representation.IsSmooth`, compact-open subgroup neighborhood bases on weakly locally compact
nonarchimedean groups, and finite-index and open normal core properties for open subgroups of
compact open subgroups.

## Main declarations

* `Representation.IsAdmissible`, `Representation.IsAdmissible.isSmooth`,
  `Representation.IsAdmissible.of_equiv`, `Representation.Equiv.isAdmissible_iff`,
  `Representation.isAdmissible_iff`, `Representation.IsAdmissible.finite_invariants`:
  admissibility predicate for representations of topological groups, invariance under
  representation equivalence, and characterization via `Representation.invariants`.
* `Representation.exists_compact_openSubgroup_subset`: every neighborhood of `1` in a weakly
  locally compact nonarchimedean topological group contains a compact open subgroup.
* `Representation.finiteIndex_of_isOpen_subgroup`,
  `Representation.isOpen_normalCore_of_isOpen_subgroup`,
  `Representation.finiteIndex_normalCore_of_isOpen_subgroup`: finite-index and open normal core
  properties of open subgroups of compact open subgroups.
-/

public section

open scoped Topology

namespace Representation

/-! ### Admissibility -/

section AdmissibleBasic

variable {k G V W : Type*} [Semiring k] [Group G] [TopologicalSpace G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Monoid-generality invariant submodule, definitionally equal to `Representation.invariants`
when `k` is a commutative ring and `V` is an additive commutative group. -/
private def fixedSubmodule {H : Type*} [Monoid H]
    (σ : Representation k H V) : Submodule k V where
  carrier := Set.ofPred fun v ↦ ∀ g : H, σ g v = v
  zero_mem' g := by simp only [map_zero]
  add_mem' hv hw g := by simp only [hv g, hw g, map_add]
  smul_mem' r v hv g := by simp only [hv g, map_smulₛₗ, RingHom.id_apply]

/-- A representation `ρ` of a topological group `G` over `k` is admissible if `ρ` is smooth and,
for every compact open subgroup `K` of `G`, the `K`-invariant submodule is finitely generated
over `k`. -/
def IsAdmissible (ρ : Representation k G V) : Prop :=
  ρ.IsSmooth ∧ ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
    Module.Finite k (fixedSubmodule (ρ.comp K.toSubgroup.subtype))

/-- An admissible representation is smooth. -/
theorem IsAdmissible.isSmooth {ρ : Representation k G V} (h : ρ.IsAdmissible) : ρ.IsSmooth :=
  h.1

private def fixedSubmoduleLinearEquiv {H : Type*} [Monoid H]
    {ρ : Representation k H V} {σ : Representation k H W} (e : ρ.Equiv σ) :
    fixedSubmodule ρ ≃ₗ[k] fixedSubmodule σ where
  toFun x := ⟨e x.val, fun g ↦
    (IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g x.val).symm.trans
      (congrArg e (x.property g))⟩
  invFun y := ⟨e.symm y.val, fun g ↦
    (IntertwiningMap.isIntertwining σ ρ e.symm.toIntertwiningMap g y.val).symm.trans
      (congrArg e.symm (y.property g))⟩
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' r x := Subtype.ext (map_smul e r x.val)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- Admissibility transfers along equivalences of representations. -/
theorem IsAdmissible.of_equiv {ρ : Representation k G V} {σ : Representation k G W}
    (hρ : ρ.IsAdmissible) (e : ρ.Equiv σ) : σ.IsAdmissible := by
  refine ⟨e.isSmooth_iff.mp hρ.1, fun K hK ↦ ?_⟩
  have : Module.Finite k (fixedSubmodule (ρ.comp K.toSubgroup.subtype)) := hρ.2 K hK
  exact Module.Finite.equiv (fixedSubmoduleLinearEquiv (e.res K.toSubgroup.subtype))

/-- Equivalent representations are simultaneously admissible. -/
theorem Equiv.isAdmissible_iff {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : ρ.IsAdmissible ↔ σ.IsAdmissible :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end AdmissibleBasic

section InvariantsAndAdmissible

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] [TopologicalSpace G]

/-- Characterization of `Representation.IsAdmissible` in terms of `Representation.invariants`. -/
@[simp, grind =]
theorem isAdmissible_iff {ρ : Representation k G V} :
    ρ.IsAdmissible ↔
      ρ.IsSmooth ∧ ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
        Module.Finite k (invariants (ρ.comp K.toSubgroup.subtype)) := by
  rfl

/-- In an admissible representation, the invariants of every compact open subgroup form a finitely
generated module. -/
theorem IsAdmissible.finite_invariants {ρ : Representation k G V} (h : ρ.IsAdmissible)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Module.Finite k (invariants (ρ.comp K.toSubgroup.subtype)) :=
  h.2 K hK

end InvariantsAndAdmissible

/-! ### Compact open subgroup bases in locally compact nonarchimedean groups -/

section NonarchimedeanBase

variable {G : Type*} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- Every neighborhood of `1` in a weakly locally compact nonarchimedean topological group contains
a compact open subgroup. -/
theorem exists_compact_openSubgroup_subset {Ω : Set G} (hΩ : Ω ∈ 𝓝 (1 : G)) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ Ω :=
  NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup.mem_iff.mp hΩ

end NonarchimedeanBase

/-! ### Open normal cores in compact open subgroups -/

section CompactOpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Every open subgroup of a compact open subgroup has finite index. -/
theorem finiteIndex_of_isOpen_subgroup {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (H : Subgroup K.toSubgroup) (hH : IsOpen (H : Set K.toSubgroup)) :
    H.FiniteIndex := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp hK
  have := K.toSubgroup.toSubmonoid.separatelyContinuousMul
  have : Finite (K.toSubgroup ⧸ H) := H.quotient_finite_of_isOpen hH
  exact H.finiteIndex_of_finite_quotient

/-- The normal core of an open subgroup of a compact open subgroup is open. -/
theorem isOpen_normalCore_of_isOpen_subgroup {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (H : Subgroup K.toSubgroup) (hH : IsOpen (H : Set K.toSubgroup)) :
    IsOpen (H.normalCore : Set K.toSubgroup) := by
  have := K.toSubgroup.toSubmonoid.separatelyContinuousMul
  have : H.FiniteIndex := finiteIndex_of_isOpen_subgroup hK H hH
  exact H.normalCore.isOpen_of_isClosed_of_finiteIndex
    (H.normalCore_isClosed (H.isClosed_of_isOpen hH))

/-- The normal core of an open subgroup of a compact open subgroup has finite index. -/
theorem finiteIndex_normalCore_of_isOpen_subgroup {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (H : Subgroup K.toSubgroup)
    (hH : IsOpen (H : Set K.toSubgroup)) :
    H.normalCore.FiniteIndex := by
  have : H.FiniteIndex := finiteIndex_of_isOpen_subgroup hK H hH
  infer_instance

end CompactOpenSubgroup

end Representation
