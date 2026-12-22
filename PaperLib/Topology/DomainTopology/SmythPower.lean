module

public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.DomainTopology.UpperVietoris
public import PaperLib.Topology.DomainTopology.WellFilterification
public import Mathlib.Data.List.TFAE

import PaperLib.Topology.DomainTopology.Rudin
import Mathlib.Order.OrderIsoNat

/-!
# The Smyth Power Space and Order-Topological Well-Filteredness

This module develops the *Smyth power space* `TopologicalSpace.SmythPower X`
($P_S(X) := P_S(\mathcal{Q}^*(X))$)—reusing the canonical carrier
`TopologicalSpace.SmythPowerSpace X` on `TopologicalSpace.nonemptyCompactSaturateds X`—for
nonempty compact saturated subsets of a topological space $X$ equipped with the upper Vietoris
topology, establishes its order-topological completeness and sobriety theorems, and proves three
fundamental theorems on order-defined topologies of partially ordered sets:

1. **Smyth power space, Smyth order, and principal embedding**:
   `TopologicalSpace.SmythPower.nonemptyCompactSaturateds`, `TopologicalSpace.SmythPower`,
   unconditional $T_0$ separation (`SmythPower.instT0Space`), reverse-inclusion
   specialization order (`SmythPower.specializes_iff_subset`,
   `SmythPower.specialization_le_iff_subset`), and the canonical principal upper-set map
   `SmythPower.principalUpper` ($x \mapsto \mathrm{nhdsKer}\{x\}$), which is always continuous
   and topologically inducing and is an embedding if and only if $X$ is $T_0$.
2. **Smyth suprema, compact saturated unions, and the $d$-space criterion**:
   least upper bounds in `Specialization (SmythPower X)` exist if and only if the carrier
   intersection belongs to `SmythPower.nonemptyCompactSaturateds X` (set and indexed forms), unions
   over nonempty compact saturated families in `SmythPower X` belong to
   `SmythPower.nonemptyCompactSaturateds X` and compute greatest lower bounds in the Smyth
   order, and $X$ is well-filtered if and only if `SmythPower X` is a $d$-space
   (`TopologicalSpace.isWellFilteredSpace_iff_isDSpace_smythPower`), yielding nonempty compact
   saturated intersections for filtered families in $\mathcal{Q}^*(X)$.
3. **Heckmann--Keimel--Schalk sobriety theorem**:
   three-way equivalence (`TopologicalSpace.quasiSober_smythPower_tfae`,
   `TopologicalSpace.quasiSober_smythPower_iff`) between `QuasiSober X`, the irreducible
   hyperspace intersection property on `SmythPower X`, and `QuasiSober (SmythPower X)`.
4. **Sobriety of the upper topology, the Xi--Lawson theorem, and the Alexandrov--Noetherian
   equivalence**:
   - Upper topology sobriety criterion
     (`Topology.IsUpper.quasiSober_iff_forall_isIrreducible_exists_isLUB`,
     `Topology.WithUpper.quasiSober_of_completeLattice` on complete lattices);
   - Xi--Lawson theorem (`Topology.IsScott.isWellFilteredSpace_of_semilatticeSup`,
     `Topology.WithScott.instIsWellFilteredSpace`): every directed-complete sup-semilattice (and in
     particular every complete lattice) is well-filtered in its Scott topology;
   - Alexandrov upper-set topology (`Topology.IsUpperSet`, `Topology.WithUpperSet`): $T_0$
     separation, equivalence of irreducibility and upward-directedness, finite-upper-closure
     characterization of $\mathcal{Q}^*(P, \alpha(P))$, and the seven-way equivalence with the
     ascending chain condition `WellFoundedGT P` (`Topology.WithUpperSet.wellFoundedGT_tfae`).
5. **`[Nontrivial]` separating witnesses**: positive and negative witnesses across
   `SmythPower ℝ`, `SmythPower CocountableSetNat`,
   `SmythPower (CofiniteTopology ℕ)`, `WithUpper`, `WithScott`, and `WithUpperSet` on `ℕ` and
   `ℕᵒᵈ`.

## Main declarations

- `TopologicalSpace.SmythPower.nonemptyCompactSaturateds`, `TopologicalSpace.SmythPower`,
  `TopologicalSpace.SmythPower.instT0Space`,
  `TopologicalSpace.SmythPower.specializes_iff_subset`,
  `TopologicalSpace.SmythPower.specialization_le_iff_subset`,
  `TopologicalSpace.SmythPower.principalUpper`,
  `TopologicalSpace.SmythPower.isInducing_principalUpper`,
  `TopologicalSpace.SmythPower.isEmbedding_principalUpper`.
- `TopologicalSpace.SmythPower.exists_isLUB_iff_biInter_mem`,
  `TopologicalSpace.SmythPower.isLUB_of_biInter_mem`,
  `TopologicalSpace.SmythPower.carrier_eq_biInter_of_isLUB`,
  `TopologicalSpace.SmythPower.exists_isLUB_range_iff_iInter_mem`,
  `TopologicalSpace.SmythPower.biUnion_carrier_mem_nonemptyCompactSaturateds`,
  `TopologicalSpace.SmythPower.isGLB_biUnion_carrier`.
- `TopologicalSpace.isWellFilteredSpace_iff_nonemptyCompactSaturateds`,
  `TopologicalSpace.IsWellFilteredSpace.sInter_mem_nonemptyCompactSaturateds`,
  `TopologicalSpace.isWellFilteredSpace_iff_isDSpace_smythPower`.
- `TopologicalSpace.quasiSober_smythPower_tfae`,
  `TopologicalSpace.quasiSober_smythPower_iff`.
- `Topology.IsUpper.quasiSober_iff_forall_isIrreducible_exists_isLUB`,
  `Topology.WithUpper.quasiSober_iff_forall_isIrreducible_exists_isLUB`,
  `Topology.IsUpper.quasiSober_of_completeLattice`,
  `Topology.WithUpper.quasiSober_of_completeLattice`.
- `Topology.IsScott.isWellFilteredSpace_of_semilatticeSup`,
  `Topology.IsScott.isWellFilteredSpace_of_completeLattice`,
  `Topology.WithScott.instIsWellFilteredSpace`,
  `Topology.WithScott.isWellFilteredSpace_of_completeLattice`.
- `Topology.WithUpperSet.isIrreducible_iff_directedOn`,
  `Topology.WithUpperSet.isIrreducible_iff_isDirectedSet`,
  `Topology.WithUpperSet.mem_nonemptyCompactSaturateds_iff`,
  `Topology.WithUpperSet.wellFoundedGT_tfae`,
  `Topology.WithUpperSet.isDSpace_iff_wellFoundedGT`,
  `Topology.WithUpperSet.isWellFilteredSpace_iff_wellFoundedGT`,
  `Topology.WithUpperSet.quasiSober_iff_wellFoundedGT`.
- `TopologicalSpace.nontrivial_smythPower_real`,
  `TopologicalSpace.quasiSober_smythPower_real`,
  `TopologicalSpace.isDSpace_smythPower_cocountableSetNat`,
  `TopologicalSpace.not_quasiSober_smythPower_cocountableSetNat`,
  `TopologicalSpace.not_isDSpace_smythPower_cofinite_nat`,
  `TopologicalSpace.quasiSober_withUpper_set_nat`,
  `TopologicalSpace.not_quasiSober_withUpper_nat`,
  `TopologicalSpace.isWellFilteredSpace_withScott_set_nat`,
  `TopologicalSpace.not_isDSpace_withUpperSet_nat`,
  `TopologicalSpace.quasiSober_withUpperSet_orderDual_nat`.

## References

* Xiaoquan Xu, *Some new results on well-filteredness of $T_0$-spaces*, arXiv:2606.18796 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology

namespace TopologicalSpace

/-! ### Part 1: Nonempty compact saturated subsets and the Smyth power space -/

namespace SmythPower

section NonemptyCompactSaturateds

/-- The family $\mathcal{Q}^*(X)$ of all nonempty compact saturated subsets of a topological
space $X$, reusing `TopologicalSpace.nonemptyCompactSaturateds`. -/
abbrev nonemptyCompactSaturateds (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  TopologicalSpace.nonemptyCompactSaturateds X

/-- Explicit set-builder formula for
`TopologicalSpace.SmythPower.nonemptyCompactSaturateds`. -/
theorem nonemptyCompactSaturateds_def (X : Type*) [TopologicalSpace X] :
    nonemptyCompactSaturateds X = {K : Set X | K.Nonempty ∧ IsCompactSaturated K} :=
  TopologicalSpace.nonemptyCompactSaturateds_def X

/-- Membership characterization for
`TopologicalSpace.SmythPower.nonemptyCompactSaturateds`. -/
theorem mem_nonemptyCompactSaturateds_iff {X : Type*} [TopologicalSpace X] {K : Set X} :
    K ∈ nonemptyCompactSaturateds X ↔ K.Nonempty ∧ IsCompactSaturated K :=
  TopologicalSpace.mem_nonemptyCompactSaturateds_iff

/-- The empty set never belongs to
`TopologicalSpace.SmythPower.nonemptyCompactSaturateds X`. -/
theorem empty_notMem_nonemptyCompactSaturateds (X : Type*) [TopologicalSpace X] :
    (∅ : Set X) ∉ nonemptyCompactSaturateds X :=
  TopologicalSpace.empty_notMem_nonemptyCompactSaturateds X

variable {X : Type*} [TopologicalSpace X]

/-- For any nonempty compact subset $K \subseteq X$, its saturation `nhdsKer K` belongs to
`SmythPower.nonemptyCompactSaturateds X`. -/
theorem nhdsKer_mem_nonemptyCompactSaturateds {K : Set X} (hKne : K.Nonempty) (hK : IsCompact K) :
    nhdsKer K ∈ nonemptyCompactSaturateds X :=
  TopologicalSpace.nhdsKer_mem_nonemptyCompactSaturateds hKne hK

/-- For every point $x \in X$, `nhdsKer {x}` ($\mathrm{sat}(\{x\}) = \uparrow x$) belongs to
`SmythPower.nonemptyCompactSaturateds X`. -/
theorem nhdsKer_singleton_mem_nonemptyCompactSaturateds (x : X) :
    nhdsKer ({x} : Set X) ∈ nonemptyCompactSaturateds X :=
  TopologicalSpace.nhdsKer_singleton_mem_nonemptyCompactSaturateds x

/-- Binary unions preserve `TopologicalSpace.SmythPower.nonemptyCompactSaturateds`. -/
theorem union_mem_nonemptyCompactSaturateds {K₁ K₂ : Set X}
    (h₁ : K₁ ∈ nonemptyCompactSaturateds X) (h₂ : K₂ ∈ nonemptyCompactSaturateds X) :
    K₁ ∪ K₂ ∈ nonemptyCompactSaturateds X :=
  TopologicalSpace.union_mem_nonemptyCompactSaturateds h₁ h₂

end NonemptyCompactSaturateds

end SmythPower

/-- The *Smyth power space* (or *upper power space*) $P_S(X) := P_S(\mathcal{Q}^*(X))$ of a
topological space $X$, reusing `TopologicalSpace.SmythPowerSpace`. -/
abbrev SmythPower (X : Type*) [TopologicalSpace X] : Type _ :=
  SmythPowerSpace X

namespace SmythPower

section Basic
variable {X : Type*} [TopologicalSpace X]

/-- Every element of `SmythPower X` has nonempty underlying subset. -/
theorem carrier_nonempty (K : SmythPower X) : K.carrier.Nonempty :=
  K.mem_family.1

/-- Every element of `SmythPower X` has compact saturated underlying subset. -/
theorem isCompactSaturated_carrier (K : SmythPower X) : IsCompactSaturated K.carrier :=
  K.mem_family.2

/-- Every element of `SmythPower X` has compact underlying subset. -/
theorem isCompact_carrier (K : SmythPower X) : IsCompact K.carrier :=
  K.isCompactSaturated_carrier.isCompact

/-- Every element of `SmythPower X` is saturated (`StableUnderGeneralization`). -/
theorem stableUnderGeneralization_carrier (K : SmythPower X) :
    StableUnderGeneralization K.carrier :=
  K.isCompactSaturated_carrier.stableUnderGeneralization

/-- In `SmythPower X`, the upper Vietoris box of `∅` is empty. -/
theorem upperBox_empty :
    (UpperVietorisSpace.upperBox (∅ : Set X) : Set (SmythPower X)) = ∅ :=
  UpperVietorisSpace.upperBox_empty_of_notMem (empty_notMem_nonemptyCompactSaturateds X)

/-- `SmythPower X` is unconditionally a $T_0$ space, even when $X$ is not $T_0$. -/
theorem instT0Space : T0Space (SmythPower X) :=
  instT0SpaceSmythPowerSpace X

/-- Specialization in `SmythPower X` is characterized by subset inclusion:
`K₂ ⤳ K₁ ↔ K₂.carrier ⊆ K₁.carrier`. -/
theorem specializes_iff_subset {K₁ K₂ : SmythPower X} :
    K₂ ⤳ K₁ ↔ K₂.carrier ⊆ K₁.carrier :=
  UpperVietorisSpace.specializes_iff_subset fun _ hK ↦
    (mem_nonemptyCompactSaturateds_iff.mp hK).2.stableUnderGeneralization

/-- The specialization partial order on `SmythPower X` coincides with the Smyth order
(reverse inclusion): `toEquiv K₁ ≤ toEquiv K₂ ↔ K₂.carrier ⊆ K₁.carrier`. -/
theorem specialization_le_iff_subset {K₁ K₂ : SmythPower X} :
    Specialization.toEquiv K₁ ≤ Specialization.toEquiv K₂ ↔ K₂.carrier ⊆ K₁.carrier :=
  UpperVietorisSpace.specialization_le_iff_subset fun _ hK ↦
    (mem_nonemptyCompactSaturateds_iff.mp hK).2.stableUnderGeneralization

/-- The canonical principal upper-set map $\xi_X : X \to P_S(X)$ sending $x \in X$ to
$\mathrm{sat}(\{x\}) = \mathrm{nhdsKer}\{x\}$. -/
@[expose]
def principalUpper (x : X) : SmythPower X :=
  UpperVietorisSpace.principalUpper nhdsKer_singleton_mem_nonemptyCompactSaturateds x

/-- Definitional unfolding of `SmythPower.principalUpper`. -/
theorem principalUpper_def (x : X) :
    principalUpper x =
      UpperVietorisSpace.principalUpper nhdsKer_singleton_mem_nonemptyCompactSaturateds x :=
  rfl

/-- `SmythPower X` is nonempty whenever $X$ is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (SmythPower X) :=
  ⟨principalUpper (Classical.arbitrary X)⟩

/-- The underlying subset of `SmythPower.principalUpper x` is `nhdsKer {x}`. -/
@[simp, grind =]
theorem carrier_principalUpper (x : X) : (principalUpper x).carrier = nhdsKer {x} :=
  rfl

/-- Preimage of an open upper box `upperBox U` under `SmythPower.principalUpper` is `U`. -/
@[simp, grind =]
theorem preimage_principalUpper_upperBox {U : Set X} (hU : IsOpen U) :
    principalUpper ⁻¹' UpperVietorisSpace.upperBox U = U :=
  UpperVietorisSpace.preimage_principalUpper_upperBox
    nhdsKer_singleton_mem_nonemptyCompactSaturateds hU

/-- The canonical map `SmythPower.principalUpper` is continuous on every topological space
$X$. -/
theorem continuous_principalUpper : Continuous (principalUpper (X := X)) :=
  UpperVietorisSpace.continuous_principalUpper nhdsKer_singleton_mem_nonemptyCompactSaturateds

/-- The canonical map `SmythPower.principalUpper` is topologically inducing on every
topological space $X$. -/
theorem isInducing_principalUpper : IsInducing (principalUpper (X := X)) :=
  UpperVietorisSpace.isInducing_principalUpper nhdsKer_singleton_mem_nonemptyCompactSaturateds

/-- `SmythPower.principalUpper` is injective if and only if $X$ is $T_0$. -/
theorem injective_principalUpper_iff : Function.Injective (principalUpper (X := X)) ↔ T0Space X :=
  UpperVietorisSpace.injective_principalUpper_iff nhdsKer_singleton_mem_nonemptyCompactSaturateds

/-- On any $T_0$ space $X$, `SmythPower.principalUpper` is a topological embedding. -/
theorem isEmbedding_principalUpper [T0Space X] : IsEmbedding (principalUpper (X := X)) :=
  UpperVietorisSpace.isEmbedding_principalUpper nhdsKer_singleton_mem_nonemptyCompactSaturateds

/-- `SmythPower.principalUpper` is a topological embedding if and only if $X$ is $T_0$. -/
theorem isEmbedding_principalUpper_iff : IsEmbedding (principalUpper (X := X)) ↔ T0Space X :=
  UpperVietorisSpace.isEmbedding_principalUpper_iff nhdsKer_singleton_mem_nonemptyCompactSaturateds

end Basic

/-! ### Part 2: Smyth suprema and compact saturated unions -/

section SupremaAndInfima
variable {X : Type*} [TopologicalSpace X]

/-- When `(⋂ K ∈ 𝒮, K.carrier) ∈ nonemptyCompactSaturateds X`, the intersection element is the
least upper bound of `𝒮` in the Smyth specialization order. -/
theorem isLUB_of_biInter_mem {𝒮 : Set (SmythPower X)}
    (hI : (⋂ K ∈ 𝒮, K.carrier) ∈ nonemptyCompactSaturateds X) :
    IsLUB (Specialization.toEquiv '' 𝒮) (Specialization.toEquiv ⟨⋂ K ∈ 𝒮, K.carrier, hI⟩) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    rw [specialization_le_iff_subset]
    exact biInter_subset_of_mem hK
  · intro b hb
    induction b using Specialization.rec with
    | h M =>
      rw [specialization_le_iff_subset]
      refine subset_iInter₂ fun K hK ↦ ?_
      exact specialization_le_iff_subset.mp (hb ⟨K, hK, rfl⟩)

/-- If `L : SmythPower X` is a least upper bound of `𝒮` in the Smyth specialization order,
then `L.carrier = ⋂ K ∈ 𝒮, K.carrier`. -/
theorem carrier_eq_biInter_of_isLUB {𝒮 : Set (SmythPower X)} {L : SmythPower X}
    (hL : IsLUB (Specialization.toEquiv '' 𝒮) (Specialization.toEquiv L)) :
    L.carrier = ⋂ K ∈ 𝒮, K.carrier := by
  refine Subset.antisymm ?_ ?_
  · refine subset_iInter₂ fun K hK ↦ ?_
    exact specialization_le_iff_subset.mp (hL.1 ⟨K, hK, rfl⟩)
  · intro x hx
    have hub : Specialization.toEquiv (principalUpper x) ∈
        upperBounds (Specialization.toEquiv '' 𝒮) := by
      rintro _ ⟨K, hK, rfl⟩
      rw [specialization_le_iff_subset, carrier_principalUpper]
      intro y hy
      exact K.stableUnderGeneralization_carrier (mem_nhdsKer_singleton.mp hy)
        (mem_iInter₂.mp hx K hK)
    have hle : Specialization.toEquiv L ≤ Specialization.toEquiv (principalUpper x) := hL.2 hub
    rw [specialization_le_iff_subset, carrier_principalUpper] at hle
    exact hle (subset_nhdsKer (mem_singleton x))

/-- **Smyth suprema characterization (set form)**: a subset `𝒮 ⊆ SmythPower X` admits a least
upper bound in `Specialization (SmythPower X)` if and only if the intersection
`⋂ K ∈ 𝒮, K.carrier` belongs to `nonemptyCompactSaturateds X`. -/
theorem exists_isLUB_iff_biInter_mem {𝒮 : Set (SmythPower X)} :
    (∃ L : Specialization (SmythPower X), IsLUB (Specialization.toEquiv '' 𝒮) L) ↔
      (⋂ K ∈ 𝒮, K.carrier) ∈ nonemptyCompactSaturateds X := by
  refine ⟨?_, fun hI ↦ ⟨Specialization.toEquiv ⟨⋂ K ∈ 𝒮, K.carrier, hI⟩, isLUB_of_biInter_mem hI⟩⟩
  rintro ⟨L, hL⟩
  induction L using Specialization.rec with
  | h K₀ =>
    rw [← carrier_eq_biInter_of_isLUB hL]
    exact K₀.mem_family

/-- Indexed Smyth supremum formula when `(⋂ i, (K i).carrier) ∈ nonemptyCompactSaturateds X`. -/
theorem isLUB_range_of_iInter_mem {ι : Sort*} (K : ι → SmythPower X)
    (hI : (⋂ i, (K i).carrier) ∈ nonemptyCompactSaturateds X) :
    IsLUB (Set.range (fun i ↦ Specialization.toEquiv (K i)))
      (Specialization.toEquiv ⟨⋂ i, (K i).carrier, hI⟩) := by
  have hmem : (⋂ M ∈ Set.range K, M.carrier) ∈ nonemptyCompactSaturateds X := by
    rwa [biInter_range]
  have hlub := isLUB_of_biInter_mem (𝒮 := Set.range K) hmem
  have himg : Specialization.toEquiv '' Set.range K =
      Set.range (fun i ↦ Specialization.toEquiv (K i)) :=
    (Set.range_comp Specialization.toEquiv K).symm
  rw [himg] at hlub
  convert hlub using 2
  ext x
  simp

/-- Uniqueness of carrier for an indexed Smyth supremum: if `L` is the least upper bound of
`fun i ↦ toEquiv (K i)`, then `L.carrier = ⋂ i, (K i).carrier`. -/
theorem carrier_eq_iInter_of_isLUB_range {ι : Sort*} (K : ι → SmythPower X)
    {L : SmythPower X}
    (hL : IsLUB (Set.range (fun i ↦ Specialization.toEquiv (K i))) (Specialization.toEquiv L)) :
    L.carrier = ⋂ i, (K i).carrier := by
  have himg : Specialization.toEquiv '' Set.range K =
      Set.range (fun i ↦ Specialization.toEquiv (K i)) :=
    (Set.range_comp Specialization.toEquiv K).symm
  rw [← biInter_range]
  exact carrier_eq_biInter_of_isLUB (himg.symm ▸ hL)

/-- **Smyth suprema characterization (indexed form)**: an indexed family
`K : ι → SmythPower X` admits a least upper bound in `Specialization (SmythPower X)` if
and only if `(⋂ i, (K i).carrier) ∈ nonemptyCompactSaturateds X`. -/
theorem exists_isLUB_range_iff_iInter_mem {ι : Sort*} (K : ι → SmythPower X) :
    (∃ L : Specialization (SmythPower X),
        IsLUB (Set.range (fun i ↦ Specialization.toEquiv (K i))) L) ↔
      (⋂ i, (K i).carrier) ∈ nonemptyCompactSaturateds X := by
  have himg : Specialization.toEquiv '' Set.range K =
      Set.range (fun i ↦ Specialization.toEquiv (K i)) :=
    (Set.range_comp Specialization.toEquiv K).symm
  rw [← himg, exists_isLUB_iff_biInter_mem, biInter_range]

/-- For every nonempty compact saturated family `𝒦 ∈ nonemptyCompactSaturateds (SmythPower X)`,
the union `⋃ K ∈ 𝒦, K.carrier` belongs to `nonemptyCompactSaturateds X`. -/
theorem biUnion_carrier_mem_nonemptyCompactSaturateds {𝒦 : Set (SmythPower X)}
    (h𝒦 : 𝒦 ∈ nonemptyCompactSaturateds (SmythPower X)) :
    (⋃ K ∈ 𝒦, K.carrier) ∈ nonemptyCompactSaturateds X := by
  obtain ⟨⟨K₀, hK₀⟩, hcomp⟩ := h𝒦
  obtain ⟨x₀, hx₀⟩ := carrier_nonempty K₀
  refine ⟨⟨x₀, mem_biUnion hK₀ hx₀⟩, isCompactSaturated_iff.mpr ⟨?_, ?_⟩⟩
  · exact UpperVietorisSpace.isCompact_biUnion_of_isCompact
      (fun _ h ↦ (mem_nonemptyCompactSaturateds_iff.mp h).2.isCompact) hcomp.isCompact
  · exact UpperVietorisSpace.stableUnderGeneralization_biUnion_carrier
      (fun _ h ↦ (mem_nonemptyCompactSaturateds_iff.mp h).2.stableUnderGeneralization) 𝒦

/-- For every `𝒦 ∈ nonemptyCompactSaturateds (SmythPower X)`, the union element
`⟨⋃ K ∈ 𝒦, K.carrier, ...⟩` is the greatest lower bound (`IsGLB`) of
`Specialization.ofEquiv ⁻¹' 𝒦` in `Specialization (SmythPower X)`. -/
theorem isGLB_biUnion_carrier {𝒦 : Set (SmythPower X)}
    (h𝒦 : 𝒦 ∈ nonemptyCompactSaturateds (SmythPower X)) :
    IsGLB (Specialization.ofEquiv ⁻¹' 𝒦)
      (Specialization.toEquiv
        ⟨⋃ K ∈ 𝒦, K.carrier, biUnion_carrier_mem_nonemptyCompactSaturateds h𝒦⟩) := by
  refine ⟨fun s hs ↦ ?_, fun b hb ↦ ?_⟩
  · induction s using Specialization.rec with
    | h K =>
      rw [specialization_le_iff_subset]
      exact subset_biUnion_of_mem hs
  · induction b using Specialization.rec with
    | h M =>
      rw [specialization_le_iff_subset]
      refine iUnion₂_subset fun K hK ↦ ?_
      have hle : Specialization.toEquiv M ≤ Specialization.toEquiv K := hb hK
      exact specialization_le_iff_subset.mp hle

end SupremaAndInfima
end SmythPower

/-! ### Part 3: Well-filteredness ↔ Smyth $d$-space and filtered intersections -/

section WellFilteredAndSmythDSpace
variable {X : Type*} [TopologicalSpace X]

/-- Well-filteredness of $X$ is equivalent to the compact-saturated intersection property restricted
to families of *nonempty* compact saturated sets
`ℱ ⊆ SmythPower.nonemptyCompactSaturateds X`. -/
theorem isWellFilteredSpace_iff_nonemptyCompactSaturateds :
    IsWellFilteredSpace X ↔
      ∀ ⦃ℱ : Set (Set X)⦄, IsFilteredFamily ℱ → ℱ ⊆ SmythPower.nonemptyCompactSaturateds X →
        ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ ℱ ⊆ U → ∃ K ∈ ℱ, K ⊆ U := by
  rw [isWellFilteredSpace_iff]
  refine ⟨fun h ℱ hℱ hsub U hU hsI ↦ h hℱ (fun K hK ↦ (hsub hK).2) hU hsI,
    fun h ℱ hℱ hK U hU hsI ↦ ?_⟩
  by_cases hempty : (∅ : Set X) ∈ ℱ
  · exact ⟨∅, hempty, empty_subset U⟩
  · have hsub : ℱ ⊆ SmythPower.nonemptyCompactSaturateds X := fun K hKℱ ↦
      ⟨ne_empty_iff_nonempty.mp fun hKe ↦ hempty (hKe ▸ hKℱ), hK K hKℱ⟩
    exact h hℱ hsub hU hsI

/-- In a well-filtered space $X$, the intersection `⋂₀ ℱ` of any filtered family
`ℱ ⊆ SmythPower.nonemptyCompactSaturateds X` again belongs to
`SmythPower.nonemptyCompactSaturateds X`. -/
theorem IsWellFilteredSpace.sInter_mem_nonemptyCompactSaturateds [IsWellFilteredSpace X]
    {ℱ : Set (Set X)} (hℱ : IsFilteredFamily ℱ)
    (hsub : ℱ ⊆ SmythPower.nonemptyCompactSaturateds X) :
    ⋂₀ ℱ ∈ SmythPower.nonemptyCompactSaturateds X := by
  have hwf := isWellFilteredSpace_iff_nonemptyCompactSaturateds.mp ‹IsWellFilteredSpace X›
  refine ⟨?_, isCompactSaturated_iff.mpr ⟨?_, ?_⟩⟩
  · by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨K, hKℱ, hK0⟩ := hwf hℱ hsub isOpen_empty hne.subset
    exact (hsub hKℱ).1.ne_empty (subset_empty_iff.mp hK0)
  · refine isCompact_of_finite_subcover fun U hUo hcov ↦ ?_
    obtain ⟨K, hKℱ, hKU⟩ := hwf hℱ hsub (isOpen_iUnion hUo) hcov
    obtain ⟨t, ht⟩ := (hsub hKℱ).2.isCompact.elim_finite_subcover U hUo hKU
    exact ⟨t, (sInter_subset_of_mem hKℱ).trans ht⟩
  · intro x y hxy hy K hKℱ
    exact (hsub hKℱ).2.stableUnderGeneralization hxy (hy K hKℱ)

namespace SmythPower

/-- A subset `𝒟 ⊆ SmythPower X` is directed in the specialization order of `SmythPower X`
if and only if its carrier image `UpperVietorisSpace.carrier '' 𝒟` is a filtered family in $X$. -/
theorem isDirectedSet_iff_isFilteredFamily_image_carrier {𝒟 : Set (SmythPower X)} :
    IsDirectedSet 𝒟 ↔ IsFilteredFamily (UpperVietorisSpace.carrier '' 𝒟) := by
  rw [isDirectedSet_iff, isFilteredFamily_iff]
  refine ⟨fun ⟨hne, hdir⟩ ↦ ⟨hne.image _, ?_⟩, fun ⟨hne, hdir⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
    obtain ⟨K₃, hK₃, h₃₁, h₃₂⟩ := hdir K₁ hK₁ K₂ hK₂
    exact ⟨K₃.carrier, ⟨K₃, hK₃, rfl⟩,
      specializes_iff_subset.mp h₃₁, specializes_iff_subset.mp h₃₂⟩
  · obtain ⟨_, ⟨K₀, hK₀, rfl⟩⟩ := hne
    exact ⟨K₀, hK₀⟩
  · intro K₁ hK₁ K₂ hK₂
    obtain ⟨_, ⟨K₃, hK₃, rfl⟩, h₃₁, h₃₂⟩ :=
      hdir K₁.carrier ⟨K₁, hK₁, rfl⟩ K₂.carrier ⟨K₂, hK₂, rfl⟩
    exact ⟨K₃, hK₃, specializes_iff_subset.mpr h₃₁, specializes_iff_subset.mpr h₃₂⟩

/-- In a well-filtered space $X$, every filtered family `ℱ ⊆ nonemptyCompactSaturateds X` lifts to a
directed subset `{K : SmythPower X | K.carrier ∈ ℱ}` whose least upper bound in
`Specialization (SmythPower X)` is `⟨⋂₀ ℱ, ...⟩`. -/
theorem isLUB_sInter_of_isFilteredFamily [IsWellFilteredSpace X] {ℱ : Set (Set X)}
    (hℱ : IsFilteredFamily ℱ) (hsub : ℱ ⊆ nonemptyCompactSaturateds X) :
    IsDirectedSet {K : SmythPower X | K.carrier ∈ ℱ} ∧
      IsLUB (Specialization.toEquiv '' {K : SmythPower X | K.carrier ∈ ℱ})
        (Specialization.toEquiv
          ⟨⋂₀ ℱ, IsWellFilteredSpace.sInter_mem_nonemptyCompactSaturateds hℱ hsub⟩) := by
  let 𝒟 : Set (SmythPower X) := {K | K.carrier ∈ ℱ}
  have himg : UpperVietorisSpace.carrier '' 𝒟 = ℱ := by
    ext S
    refine ⟨?_, fun hS ↦ ⟨⟨S, hsub hS⟩, hS, rfl⟩⟩
    rintro ⟨K, hK, rfl⟩
    exact hK
  have hInter : (⋂ K ∈ 𝒟, K.carrier) = ⋂₀ ℱ := by
    rw [← himg, sInter_image]
  have hdir : IsDirectedSet 𝒟 := by
    rw [isDirectedSet_iff_isFilteredFamily_image_carrier, himg]
    exact hℱ
  refine ⟨hdir, ?_⟩
  have hsImem : (⋂ K ∈ 𝒟, K.carrier) ∈ nonemptyCompactSaturateds X := by
    rw [hInter]
    exact IsWellFilteredSpace.sInter_mem_nonemptyCompactSaturateds hℱ hsub
  have hlub := isLUB_of_biInter_mem hsImem
  convert hlub using 2
  exact UpperVietorisSpace.ext hInter.symm

end SmythPower

/-- **Well-filteredness via the Smyth power space**: a topological space $X$ is well-filtered if and
only if its Smyth power space `SmythPower X` is a $d$-space. -/
theorem isWellFilteredSpace_iff_isDSpace_smythPower :
    IsWellFilteredSpace X ↔ IsDSpace (SmythPower X) := by
  rw [isWellFilteredSpace_iff_nonemptyCompactSaturateds, isDSpace_iff]
  constructor
  · intro hwf 𝒟 h𝒟
    have hℱ : IsFilteredFamily (UpperVietorisSpace.carrier '' 𝒟) :=
      SmythPower.isDirectedSet_iff_isFilteredFamily_image_carrier.mp h𝒟
    have hsub : UpperVietorisSpace.carrier '' 𝒟 ⊆ SmythPower.nonemptyCompactSaturateds X := by
      rintro _ ⟨K, -, rfl⟩
      exact K.mem_family
    have : IsWellFilteredSpace X :=
      isWellFilteredSpace_iff_nonemptyCompactSaturateds.mpr hwf
    let K₀ : SmythPower X :=
      ⟨⋂₀ (UpperVietorisSpace.carrier '' 𝒟),
        IsWellFilteredSpace.sInter_mem_nonemptyCompactSaturateds hℱ hsub⟩
    refine ⟨K₀, Subset.antisymm ?_ ?_⟩
    · refine closure_minimal (singleton_subset_iff.mpr ?_) isClosed_closure
      rw [mem_closure_iff]
      intro 𝒲 h𝒲 hK₀𝒲
      obtain ⟨_, ⟨U, hU, rfl⟩, hK₀U, hU𝒲⟩ :=
        UpperVietorisSpace.isTopologicalBasis_upperBox.exists_subset_of_mem_open hK₀𝒲 h𝒲
      obtain ⟨_, ⟨K, hK𝒟, rfl⟩, hKU⟩ := hwf hℱ hsub hU hK₀U
      exact ⟨K, hU𝒲 hKU, hK𝒟⟩
    · refine closure_minimal (fun K hK𝒟 ↦ ?_) isClosed_closure
      rw [← specializes_iff_mem_closure, SmythPower.specializes_iff_subset]
      exact sInter_subset_of_mem ⟨K, hK𝒟, rfl⟩
  · intro hD ℱ hℱ hsub U hU hsI
    let 𝒟 : Set (SmythPower X) := {K | K.carrier ∈ ℱ}
    have himg : UpperVietorisSpace.carrier '' 𝒟 = ℱ := by
      ext S
      refine ⟨?_, fun hS ↦ ⟨⟨S, hsub hS⟩, hS, rfl⟩⟩
      rintro ⟨K, hK, rfl⟩
      exact hK
    have h𝒟 : IsDirectedSet 𝒟 :=
      SmythPower.isDirectedSet_iff_isFilteredFamily_image_carrier.mpr (himg ▸ hℱ)
    obtain ⟨K₀, hK₀⟩ := hD h𝒟
    have hK₀sub : K₀.carrier ⊆ ⋂₀ ℱ := by
      intro x hx S hS
      have hmem : (⟨S, hsub hS⟩ : SmythPower X) ∈ closure ({K₀} : Set (SmythPower X)) :=
        hK₀.def ▸ subset_closure hS
      have hsp : K₀ ⤳ (⟨S, hsub hS⟩ : SmythPower X) :=
        specializes_iff_mem_closure.mpr hmem
      exact (SmythPower.specializes_iff_subset.mp hsp) hx
    have hK₀U : K₀ ∈ (UpperVietorisSpace.upperBox U : Set (SmythPower X)) :=
      hK₀sub.trans hsI
    have hK₀cl : K₀ ∈ closure 𝒟 := hK₀.def ▸ subset_closure (mem_singleton K₀)
    obtain ⟨K, hKU, hK𝒟⟩ :=
      mem_closure_iff.mp hK₀cl _ (UpperVietorisSpace.isOpen_upperBox hU) hK₀U
    exact ⟨K.carrier, hK𝒟, hKU⟩

end WellFilteredAndSmythDSpace

/-! ### Part 4: The Heckmann--Keimel--Schalk Theorem -/

section HeckmannKeimelSchalk

private lemma smyth_irreducible_inter_of_quasiSober {X : Type*} [TopologicalSpace X]
    [QuasiSober X] {𝒜 : Set (SmythPower X)} (h𝒜 : IsIrreducible 𝒜) {U : Set X}
    (hU : IsOpen U) (hsub : (⋂ K ∈ 𝒜, K.carrier) ⊆ U) :
    ∃ K ∈ 𝒜, K.carrier ⊆ U := by
  by_contra! hnot
  let ℱ : Set (Set X) := UpperVietorisSpace.carrier '' 𝒜
  have hKcomp : ∀ S ∈ ℱ, IsCompact S := by
    rintro _ ⟨K, -, rfl⟩
    exact SmythPower.isCompact_carrier K
  have hUchit : Uᶜ ∈ hitCloseds ℱ := by
    refine ⟨hU.isClosed_compl, ?_⟩
    rintro _ ⟨K, hK𝒜, rfl⟩
    rw [Set.inter_comm]
    exact inter_compl_nonempty_iff.mpr (hnot K hK𝒜)
  obtain ⟨C, hCmin, hCUc⟩ := exists_minimalHitCloseds_subset hKcomp hUchit
  have hCcl : IsClosed C := isClosed_of_mem_minimalHitCloseds hCmin
  obtain ⟨K₀, hK₀⟩ := h𝒜.nonempty
  have hCne : C.Nonempty := (hCmin.prop.2 K₀.carrier ⟨K₀, hK₀, rfl⟩).mono inter_subset_left
  have hCirr : IsIrreducible C := by
    refine ⟨hCne, isPreirreducible_iff_isClosed_union_isClosed.mpr fun F₁ F₂ hF₁ hF₂ hCsub ↦ ?_⟩
    by_contra! hneither
    rcases hneither with ⟨hnot₁, hnot₂⟩
    have hn₁ : C ∩ F₁ ∉ hitCloseds ℱ := fun h₁ ↦ hnot₁ (by
      have heq : C ∩ F₁ = C := hCmin.eq_of_subset h₁ inter_subset_left
      exact heq ▸ inter_subset_right)
    have hn₂ : C ∩ F₂ ∉ hitCloseds ℱ := fun h₂ ↦ hnot₂ (by
      have heq : C ∩ F₂ = C := hCmin.eq_of_subset h₂ inter_subset_left
      exact heq ▸ inter_subset_right)
    have hex₁ : ∃ K₁ ∈ 𝒜, K₁.carrier ⊆ (C ∩ F₁)ᶜ := by
      by_contra! hall₁
      apply hn₁ ⟨hCcl.inter hF₁, ?_⟩
      rintro _ ⟨K, hK, rfl⟩
      obtain ⟨x, hxK, hxCF⟩ := not_subset.mp (hall₁ K hK)
      exact ⟨x, not_not.mp hxCF, hxK⟩
    have hex₂ : ∃ K₂ ∈ 𝒜, K₂.carrier ⊆ (C ∩ F₂)ᶜ := by
      by_contra! hall₂
      apply hn₂ ⟨hCcl.inter hF₂, ?_⟩
      rintro _ ⟨K, hK, rfl⟩
      obtain ⟨x, hxK, hxCF⟩ := not_subset.mp (hall₂ K hK)
      exact ⟨x, not_not.mp hxCF, hxK⟩
    obtain ⟨K₁, hK₁, hK₁sub⟩ := hex₁
    obtain ⟨K₂, hK₂, hK₂sub⟩ := hex₂
    obtain ⟨K₃, hK₃𝒜, hK₃₁, hK₃₂⟩ :=
      h𝒜.isPreirreducible
        (UpperVietorisSpace.upperBox (C ∩ F₁)ᶜ)
        (UpperVietorisSpace.upperBox (C ∩ F₂)ᶜ)
        (UpperVietorisSpace.isOpen_upperBox (hCcl.inter hF₁).isOpen_compl)
        (UpperVietorisSpace.isOpen_upperBox (hCcl.inter hF₂).isOpen_compl)
        ⟨K₁, hK₁, hK₁sub⟩ ⟨K₂, hK₂, hK₂sub⟩
    obtain ⟨z, hzC, hzK₃⟩ := hCmin.prop.2 K₃.carrier ⟨K₃, hK₃𝒜, rfl⟩
    rcases hCsub hzC with hzF₁ | hzF₂
    · exact hK₃₁ hzK₃ ⟨hzC, hzF₁⟩
    · exact hK₃₂ hzK₃ ⟨hzC, hzF₂⟩
  obtain ⟨x, hx⟩ := QuasiSober.sober hCirr hCcl
  have hxcl : closure ({x} : Set X) = C := hx.def
  have hxnotU : x ∉ U := hCUc (hxcl ▸ subset_closure (mem_singleton x))
  have hxI : x ∈ ⋂ K ∈ 𝒜, K.carrier := by
    refine mem_iInter₂.mpr fun K hK𝒜 ↦ ?_
    obtain ⟨y, hyC, hyK⟩ := hCmin.prop.2 K.carrier ⟨K, hK𝒜, rfl⟩
    have hxy : x ⤳ y := specializes_iff_mem_closure.mpr (hxcl ▸ hyC)
    exact SmythPower.stableUnderGeneralization_carrier K hxy hyK
  exact hxnotU (hsub hxI)

/-- **Heckmann--Keimel--Schalk Theorem**: for any topological space $X$, the following are
equivalent:
1. $X$ is quasi-sober;
2. for every irreducible subset `𝒜 ⊆ SmythPower X` and every open set `U ⊆ X` containing
   `⋂ K ∈ 𝒜, K.carrier`, some `K ∈ 𝒜` satisfies `K.carrier ⊆ U`;
3. `SmythPower X` is quasi-sober (and hence sober, since `SmythPower X` is $T_0$). -/
theorem quasiSober_smythPower_tfae (X : Type*) [TopologicalSpace X] :
    List.TFAE
      [QuasiSober X,
       ∀ ⦃𝒜 : Set (SmythPower X)⦄, IsIrreducible 𝒜 →
         ∀ ⦃U : Set X⦄, IsOpen U → (⋂ K ∈ 𝒜, K.carrier) ⊆ U → ∃ K ∈ 𝒜, K.carrier ⊆ U,
       QuasiSober (SmythPower X)] := by
  tfae_have 1 → 2 := fun hQS 𝒜 h𝒜 U hU hsub ↦
    @smyth_irreducible_inter_of_quasiSober X _ hQS 𝒜 h𝒜 U hU hsub
  tfae_have 2 → 3 := by
    intro h2
    refine ⟨fun {𝒜} h𝒜 h𝒜cl ↦ ?_⟩
    let S₀ : Set X := ⋂ K ∈ 𝒜, K.carrier
    have hS₀mem : S₀ ∈ SmythPower.nonemptyCompactSaturateds X := by
      refine ⟨?_, isCompactSaturated_iff.mpr ⟨?_, ?_⟩⟩
      · by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        obtain ⟨K, -, hK0⟩ := h2 h𝒜 isOpen_empty hne.subset
        exact (SmythPower.carrier_nonempty K).ne_empty (subset_empty_iff.mp hK0)
      · refine isCompact_of_finite_subcover fun U hUo hcov ↦ ?_
        obtain ⟨K, hK𝒜, hKU⟩ := h2 h𝒜 (isOpen_iUnion hUo) hcov
        obtain ⟨t, ht⟩ :=
          (SmythPower.isCompact_carrier K).elim_finite_subcover U hUo hKU
        exact ⟨t, (biInter_subset_of_mem hK𝒜).trans ht⟩
      · intro x y hxy hy
        refine mem_iInter₂.mpr fun K hK𝒜 ↦ ?_
        exact SmythPower.stableUnderGeneralization_carrier K hxy
          (mem_iInter₂.mp hy K hK𝒜)
    let K₀ : SmythPower X := ⟨S₀, hS₀mem⟩
    have hK₀mem : K₀ ∈ 𝒜 := by
      by_contra hnot
      obtain ⟨_, ⟨U, hU, rfl⟩, hK₀U, hUcompl⟩ :=
        UpperVietorisSpace.isTopologicalBasis_upperBox.exists_subset_of_mem_open
          hnot h𝒜cl.isOpen_compl
      obtain ⟨K, hK𝒜, hKU⟩ := h2 h𝒜 hU hK₀U
      exact hUcompl hKU hK𝒜
    refine ⟨K₀, Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hK₀mem) h𝒜cl) ?_⟩
    intro K hK𝒜
    rw [← specializes_iff_mem_closure, SmythPower.specializes_iff_subset]
    exact biInter_subset_of_mem hK𝒜
  tfae_have 3 → 2 := by
    intro hQS 𝒜 h𝒜 U hU hsub
    obtain ⟨K₀, hK₀⟩ := hQS.sober h𝒜.closure isClosed_closure
    have hK₀sub : K₀.carrier ⊆ ⋂ K ∈ 𝒜, K.carrier := by
      refine subset_iInter₂ fun K hK𝒜 ↦ ?_
      have hmem : K ∈ closure ({K₀} : Set (SmythPower X)) :=
        hK₀.def ▸ subset_closure hK𝒜
      exact SmythPower.specializes_iff_subset.mp (specializes_iff_mem_closure.mpr hmem)
    have hK₀U : K₀ ∈ (UpperVietorisSpace.upperBox U : Set (SmythPower X)) :=
      hK₀sub.trans hsub
    have hK₀cl : K₀ ∈ closure 𝒜 := hK₀.def ▸ subset_closure (mem_singleton K₀)
    obtain ⟨K, hKU, hK𝒜⟩ :=
      mem_closure_iff.mp hK₀cl _ (UpperVietorisSpace.isOpen_upperBox hU) hK₀U
    exact ⟨K, hK𝒜, hKU⟩
  tfae_have 2 → 1 := by
    intro h2
    refine ⟨fun {F} hF hFcl ↦ ?_⟩
    let 𝒜 : Set (SmythPower X) := SmythPower.principalUpper '' F
    have h𝒜 : IsIrreducible 𝒜 :=
      hF.image _ SmythPower.continuous_principalUpper.continuousOn
    have hnot : ¬ ((⋂ K ∈ 𝒜, K.carrier) ⊆ Fᶜ) := by
      intro hsub
      obtain ⟨_, ⟨a, haF, rfl⟩, haFc⟩ := h2 h𝒜 hFcl.isOpen_compl hsub
      exact haFc (subset_nhdsKer (mem_singleton a)) haF
    rw [not_subset] at hnot
    obtain ⟨x, hxI, hxF⟩ := hnot
    rw [mem_compl_iff, not_not] at hxF
    refine ⟨x, Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hxF) hFcl) ?_⟩
    intro a haF
    have hxa : x ∈ nhdsKer ({a} : Set X) :=
      mem_iInter₂.mp hxI (SmythPower.principalUpper a) ⟨a, haF, rfl⟩
    exact specializes_iff_mem_closure.mp (mem_nhdsKer_singleton.mp hxa)
  tfae_finish

/-- **Heckmann--Keimel--Schalk equivalence**: `SmythPower X` is quasi-sober (hence sober) if
and only if $X$ is quasi-sober. -/
theorem quasiSober_smythPower_iff {X : Type*} [TopologicalSpace X] :
    QuasiSober (SmythPower X) ↔ QuasiSober X :=
  (quasiSober_smythPower_tfae X).out 3 1

/-- When $X$ is quasi-sober, every irreducible closed subset of `SmythPower X` has a unique
generic point (because `SmythPower X` is both quasi-sober and $T_0$). -/
theorem SmythPower.existsUnique_isGenericPoint_of_quasiSober {X : Type*}
    [TopologicalSpace X] [QuasiSober X]
    {𝒜 : Set (SmythPower X)} (h𝒜 : IsIrreducible 𝒜) (h𝒜cl : IsClosed 𝒜) :
    ∃! K : SmythPower X, IsGenericPoint K 𝒜 := by
  have hQS : QuasiSober (SmythPower X) := quasiSober_smythPower_iff.mpr ‹QuasiSober X›
  obtain ⟨K, hK⟩ := hQS.sober h𝒜 h𝒜cl
  exact ⟨K, hK, fun K' hK' ↦ hK'.eq hK⟩

end HeckmannKeimelSchalk

end TopologicalSpace

/-! ### Part 5: Sobriety of the upper topology -/

namespace Topology

namespace IsUpper

private lemma exists_subset_of_isIrreducible_subset_biUnion_isClosed
    {X α : Type*} [TopologicalSpace X] {F : Set X} (hF : IsIrreducible F)
    {t : Set α} (ht : t.Finite) {C : α → Set X} (hC : ∀ z ∈ t, IsClosed (C z))
    (hsub : F ⊆ ⋃ z ∈ t, C z) :
    ∃ z ∈ t, F ⊆ C z := by
  induction t, ht using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hxF⟩ := hF.nonempty
    exact False.elim (by simpa using hsub hxF)
  | @insert a s _ hs ih =>
    have hsub' : F ⊆ C a ∪ ⋃ z ∈ s, C z := by
      simpa [biUnion_insert] using hsub
    have hCa : IsClosed (C a) := hC a (mem_insert a s)
    have hCs : IsClosed (⋃ z ∈ s, C z) :=
      hs.isClosed_biUnion fun z hz ↦ hC z (mem_insert_of_mem a hz)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hF.isPreirreducible
        (C a) (⋃ z ∈ s, C z) hCa hCs hsub' with hFa | hFs
    · exact ⟨a, mem_insert a s, hFa⟩
    · obtain ⟨z, hzs, hFz⟩ := ih (fun z hz ↦ hC z (mem_insert_of_mem a hz)) hFs
      exact ⟨z, mem_insert_of_mem a hzs, hFz⟩

/-- **Sobriety criterion for the upper topology**: a poset $P$ equipped with its upper topology
($\upsilon(P)$, which is automatically $T_0$) is sober if and only if every irreducible subset
$A \subseteq P$ admits a least upper bound in $P$. -/
theorem quasiSober_iff_forall_isIrreducible_exists_isLUB
    {P : Type*} [PartialOrder P] [TopologicalSpace P] [IsUpper P] :
    QuasiSober P ↔ ∀ ⦃A : Set P⦄, IsIrreducible A → ∃ x : P, IsLUB A x := by
  constructor
  · intro hQS A hA
    obtain ⟨x, hx⟩ := hQS.sober hA.closure isClosed_closure
    have hxcl : closure A = Iic x := by
      rw [← IsUpper.closure_singleton x, hx.def]
    refine ⟨x, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hmem : a ∈ Iic x := hxcl ▸ subset_closure ha
      exact hmem
    · have hsub : closure A ⊆ Iic b := closure_minimal hb isClosed_Iic
      exact (hxcl ▸ hsub) le_rfl
  · intro hLUB
    refine ⟨fun {F} hF hFcl ↦ ?_⟩
    obtain ⟨x, hx⟩ := hLUB hF
    refine ⟨x, ?_⟩
    rw [isGenericPoint_def, IsUpper.closure_singleton]
    refine Subset.antisymm ?_ hx.1
    refine (IsUpper.isLowerSet_of_isClosed hFcl).Iic_subset ?_
    by_contra hxnot
    obtain ⟨_, ⟨t, htfin, rfl⟩, hxt, hsubFc⟩ :=
      IsUpper.isTopologicalBasis.exists_subset_of_mem_open hxnot hFcl.isOpen_compl
    have hFsub : F ⊆ ⋃ z ∈ t, Iic z := by
      intro y hyF
      have hylc : y ∈ (lowerClosure t : Set P) := by
        by_contra hynot
        exact hsubFc hynot hyF
      obtain ⟨z, hzt, hyz⟩ := mem_lowerClosure.mp hylc
      exact mem_biUnion hzt hyz
    obtain ⟨z₀, hz₀t, hFz₀⟩ :=
      exists_subset_of_isIrreducible_subset_biUnion_isClosed hF htfin
        (fun _ _ ↦ isClosed_Iic) hFsub
    have hxz₀ : x ≤ z₀ := hx.2 hFz₀
    exact hxt (mem_lowerClosure.mpr ⟨z₀, hz₀t, hxz₀⟩)

/-- Every complete lattice equipped with its upper topology is sober (`QuasiSober` and $T_0$). -/
theorem quasiSober_of_completeLattice (L : Type*) [CompleteLattice L] [TopologicalSpace L]
    [IsUpper L] : QuasiSober L :=
  quasiSober_iff_forall_isIrreducible_exists_isLUB.mpr fun A _ ↦ ⟨sSup A, isLUB_sSup A⟩

end IsUpper

namespace WithUpper

/-- On `Topology.WithUpper P`, sobriety holds if and only if every irreducible subset admits a
least upper bound. -/
theorem quasiSober_iff_forall_isIrreducible_exists_isLUB {P : Type*} [PartialOrder P] :
    QuasiSober (WithUpper P) ↔
      ∀ ⦃A : Set (WithUpper P)⦄, IsIrreducible A → ∃ x : WithUpper P, IsLUB A x :=
  IsUpper.quasiSober_iff_forall_isIrreducible_exists_isLUB

/-- Every complete lattice equipped with `Topology.WithUpper` is sober (`QuasiSober`). -/
theorem quasiSober_of_completeLattice (L : Type*) [CompleteLattice L] :
    QuasiSober (WithUpper L) :=
  quasiSober_iff_forall_isIrreducible_exists_isLUB.mpr fun A _ ↦
    ⟨WithUpper.toUpper (sSup (WithUpper.toUpper ⁻¹' A)), isLUB_sSup (WithUpper.toUpper ⁻¹' A)⟩

end WithUpper

/-! ### Part 6: The Xi--Lawson Theorem (Scott well-filteredness on dcpo sup-semilattices) -/

namespace IsScott

private lemma isLUB_image_sup_right {P : Type*} [SemilatticeSup P] {S : Set P}
    (hSne : S.Nonempty) {u : P} (hu : IsLUB S u) (y : P) :
    IsLUB ((· ⊔ y) '' S) (u ⊔ y) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact sup_le_sup_right (hu.1 hs) y
  · obtain ⟨s₀, hs₀⟩ := hSne
    have hyz : y ≤ z := le_sup_right.trans (hz ⟨s₀, hs₀, rfl⟩)
    have huz : u ≤ z := hu.2 fun s hs ↦ le_sup_left.trans (hz ⟨s, hs, rfl⟩)
    exact sup_le huz hyz

private lemma isLUB_image_sup_left {P : Type*} [SemilatticeSup P] {S : Set P}
    (hSne : S.Nonempty) {u : P} (hu : IsLUB S u) (x : P) :
    IsLUB ((x ⊔ ·) '' S) (x ⊔ u) := by
  have heq : (x ⊔ ·) '' S = (· ⊔ x) '' S := by
    ext w
    simp [sup_comm]
  rw [heq, sup_comm]
  exact isLUB_image_sup_right hSne hu x

/-- **Xi--Lawson Theorem**: every directed-complete sup-semilattice $P$ equipped with its Scott
topology $\sigma(P)$ is well-filtered (`TopologicalSpace.IsWellFilteredSpace P`). -/
theorem isWellFilteredSpace_of_semilatticeSup (P : Type*) [SemilatticeSup P] [TopologicalSpace P]
    [IsScott P Set.univ] [Order.IsDirectedComplete P] :
    TopologicalSpace.IsWellFilteredSpace P := by
  refine ⟨fun ℱ hℱ hK U hU hsub ↦ ?_⟩
  by_contra! hnot
  have hUchit : Uᶜ ∈ TopologicalSpace.hitCloseds ℱ := by
    refine ⟨hU.isClosed_compl, fun K hKmem ↦ ?_⟩
    rw [Set.inter_comm]
    exact inter_compl_nonempty_iff.mpr (hnot K hKmem)
  obtain ⟨A, hAmin, hAUc⟩ :=
    TopologicalSpace.exists_minimalHitCloseds_subset
      (fun K hKmem ↦ (hK K hKmem).isCompact) hUchit
  have hAcl : IsClosed A := TopologicalSpace.isClosed_of_mem_minimalHitCloseds hAmin
  obtain ⟨hAlow, hAdsc⟩ := IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hAcl
  let F : P → Set P := fun y ↦ {x : P | x ⊔ y ∈ A}
  have hFA : ∀ y : P, F y ⊆ A := fun y x hx ↦ hAlow le_sup_left hx
  have hFanti : Antitone F := fun y₁ y₂ hy₁₂ x hx ↦ hAlow (sup_le_sup_left hy₁₂ x) hx
  have hFcl : ∀ y : P, IsClosed (F y) := fun y ↦ by
    rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
    refine ⟨fun x₁ x₂ hx₁₂ hx₂ ↦ hAlow (sup_le_sup_right hx₁₂ y) hx₂,
      fun S hSF hSne hSdir u hu ↦ ?_⟩
    have himgA : (· ⊔ y) '' S ⊆ A := by
      rintro _ ⟨s, hs, rfl⟩
      exact hSF hs
    have himgdir : DirectedOn (· ≤ ·) ((· ⊔ y) '' S) :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ sup_le_sup_right h y)
    exact hAdsc himgA (hSne.image _) himgdir (isLUB_image_sup_right hSne hu y)
  have hmeetF : ∀ K₁ ∈ ℱ, ∀ a ∈ A, (K₁ ∩ F a).Nonempty := by
    intro K₁ hK₁
    let D : Set P := {y : P | (K₁ ∩ F y).Nonempty}
    have hDcl : IsClosed D := by
      rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
      refine ⟨fun y₁ y₂ hy₁₂ ⟨x, hxK₁, hxFy₂⟩ ↦ ⟨x, hxK₁, hFanti hy₁₂ hxFy₂⟩,
        fun Y hYD hYne hYdir y_inf hy_lub ↦ ?_⟩
      have : Nonempty Y := hYne.to_subtype
      have hex : (K₁ ∩ ⋂ y : Y, F y.val).Nonempty := by
        by_contra hdisj
        rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdisj
        have hdirF : Directed (· ⊇ ·) (fun y : Y ↦ F y.val) := fun y₁ y₂ ↦ by
          obtain ⟨y₃, hy₃Y, hy₁₃, hy₂₃⟩ := hYdir y₁.val y₁.property y₂.val y₂.property
          exact ⟨⟨y₃, hy₃Y⟩, hFanti hy₁₃, hFanti hy₂₃⟩
        obtain ⟨y, hydisj⟩ := (hK K₁ hK₁).isCompact.elim_directed_family_closed
          (fun y : Y ↦ F y.val) (fun y ↦ hFcl y.val) hdisj hdirF
        exact not_disjoint_iff_nonempty_inter.mpr (hYD y.property) hydisj
      obtain ⟨x_star, hxK₁, hxF⟩ := hex
      have himgA : (x_star ⊔ ·) '' Y ⊆ A := by
        rintro _ ⟨y, hyY, rfl⟩
        exact mem_iInter.mp hxF ⟨y, hyY⟩
      have himgdir : DirectedOn (· ≤ ·) ((x_star ⊔ ·) '' Y) :=
        directedOn_image.mpr (hYdir.mono fun _ _ h ↦ sup_le_sup_left h x_star)
      exact ⟨x_star, hxK₁,
        hAdsc himgA (hYne.image _) himgdir (isLUB_image_sup_left hYne hy_lub x_star)⟩
    have hADhit : A ∩ D ∈ TopologicalSpace.hitCloseds ℱ := by
      refine ⟨hAcl.inter hDcl, fun K hKmem ↦ ?_⟩
      obtain ⟨K₂, hK₂, h₂₁, h₂⟩ := hℱ.directedOn K₁ hK₁ K hKmem
      obtain ⟨z, hzA, hzK₂⟩ := hAmin.prop.2 K₂ hK₂
      have hzFz : z ∈ F z := by
        change z ⊔ z ∈ A
        rwa [sup_idem]
      exact ⟨z, ⟨hzA, ⟨z, h₂₁ hzK₂, hzFz⟩⟩, h₂ hzK₂⟩
    have heq : A ∩ D = A := hAmin.eq_of_subset hADhit inter_subset_left
    intro a haA
    exact (heq.symm ▸ haA).2
  have hsupA : ∀ a ∈ A, ∀ b ∈ A, a ⊔ b ∈ A := by
    intro a haA b hbA
    have hFbhit : F b ∈ TopologicalSpace.hitCloseds ℱ :=
      ⟨hFcl b, fun K₁ hK₁ ↦ Set.inter_comm (F b) K₁ ▸ hmeetF K₁ hK₁ b hbA⟩
    have heq : F b = A := hAmin.eq_of_subset hFbhit (hFA b)
    have haFb : a ∈ F b := heq.symm ▸ haA
    exact haFb
  obtain ⟨K₀, hK₀⟩ := hℱ.nonempty
  have hAne : A.Nonempty := (hAmin.prop.2 K₀ hK₀).mono inter_subset_left
  have hAdir : DirectedOn (· ≤ ·) A :=
    fun a ha b hb ↦ ⟨a ⊔ b, hsupA a ha b hb, le_sup_left, le_sup_right⟩
  obtain ⟨x₀, hx₀⟩ := Order.IsDirectedComplete.exists_isLUB hAne hAdir
  have hx₀A : x₀ ∈ A := hAdsc Subset.rfl hAne hAdir hx₀
  have hx₀notU : x₀ ∉ U := hAUc hx₀A
  have hx₀ℱ : x₀ ∈ ⋂₀ ℱ := by
    intro K hKmem
    obtain ⟨y, hyA, hyK⟩ := hAmin.prop.2 K hKmem
    have hycl : y ∈ closure ({x₀} : Set P) := by
      rw [IsScott.closure_singleton]
      exact hx₀.1 hyA
    exact (hK K hKmem).stableUnderGeneralization (specializes_iff_mem_closure.mpr hycl) hyK
  exact hx₀notU (hsub hx₀ℱ)

/-- Every complete lattice $L$ equipped with its Scott topology $\sigma(L)$ is well-filtered. -/
theorem isWellFilteredSpace_of_completeLattice (L : Type*) [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] : TopologicalSpace.IsWellFilteredSpace L :=
  isWellFilteredSpace_of_semilatticeSup L

end IsScott

namespace WithScott

private instance instSemilatticeSup {P : Type*} [SemilatticeSup P] : SemilatticeSup (WithScott P) :=
  ‹SemilatticeSup P›

/-- Every directed-complete sup-semilattice equipped with `Topology.WithScott` is well-filtered. -/
instance instIsWellFilteredSpace {P : Type*} [SemilatticeSup P] [Order.IsDirectedComplete P] :
    TopologicalSpace.IsWellFilteredSpace (WithScott P) :=
  IsScott.isWellFilteredSpace_of_semilatticeSup (WithScott P)

/-- Every complete lattice $L$ equipped with `Topology.WithScott` is well-filtered. -/
theorem isWellFilteredSpace_of_completeLattice (L : Type*) [CompleteLattice L] :
    TopologicalSpace.IsWellFilteredSpace (WithScott L) :=
  inferInstance

end WithScott

/-! ### Part 7: Alexandrov upper-set topology and the ascending chain condition -/

namespace IsUpperSet

/-- In a preorder equipped with the Alexandrov upper-set topology, a subset is irreducible if and
only if it is nonempty and upward-directed (`DirectedOn (· ≤ ·)`). -/
theorem isIrreducible_iff_directedOn {P : Type*} [Preorder P] [TopologicalSpace P]
    [Topology.IsUpperSet P] {A : Set P} :
    IsIrreducible A ↔ A.Nonempty ∧ DirectedOn (· ≤ ·) A := by
  refine ⟨fun hA ↦ ⟨hA.nonempty, fun x hx y hy ↦ ?_⟩, fun ⟨hAne, hAdir⟩ ↦ ⟨hAne, ?_⟩⟩
  · have hopen_x : IsOpen (Ici x) := IsUpperSet.isOpen_iff_isUpperSet.mpr ( _root_.IsUpperSet.Ici x)
    have hopen_y : IsOpen (Ici y) := IsUpperSet.isOpen_iff_isUpperSet.mpr ( _root_.IsUpperSet.Ici y)
    obtain ⟨z, hzA, hxz, hyz⟩ :=
      hA.isPreirreducible (Ici x) (Ici y) hopen_x hopen_y ⟨x, hx, le_rfl⟩ ⟨y, hy, le_rfl⟩
    exact ⟨z, hzA, hxz, hyz⟩
  · intro U V hU hV ⟨x, hxA, hxU⟩ ⟨y, hyA, hyV⟩
    obtain ⟨z, hzA, hxz, hyz⟩ := hAdir x hxA y hyA
    exact ⟨z, hzA, (IsUpperSet.isOpen_iff_isUpperSet.mp hU) hxz hxU,
      (IsUpperSet.isOpen_iff_isUpperSet.mp hV) hyz hyV⟩

/-- In a preorder equipped with the Alexandrov upper-set topology, irreducibility coincides with
`TopologicalSpace.IsDirectedSet`. -/
theorem isIrreducible_iff_isDirectedSet {P : Type*} [Preorder P] [TopologicalSpace P]
    [Topology.IsUpperSet P] {A : Set P} :
    IsIrreducible A ↔ TopologicalSpace.IsDirectedSet A := by
  rw [isIrreducible_iff_directedOn, TopologicalSpace.isDirectedSet_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [DirectedOn, IsUpperSet.specializes_iff_le]

/-- In a preorder equipped with the Alexandrov upper-set topology, the nonempty compact saturated
subsets are precisely the upper closures of nonempty finite subsets. -/
theorem mem_nonemptyCompactSaturateds_iff {P : Type*} [Preorder P] [TopologicalSpace P]
    [Topology.IsUpperSet P] {K : Set P} :
    K ∈ TopologicalSpace.SmythPower.nonemptyCompactSaturateds P ↔
      ∃ F : Set P, F.Nonempty ∧ F.Finite ∧ K = upperClosure F := by
  constructor
  · rintro ⟨hKne, hKcs⟩
    have hKup : _root_.IsUpperSet K := fun x y hxy hx ↦
      hKcs.stableUnderGeneralization (IsUpperSet.specializes_iff_le.mpr hxy) hx
    have hcov : K ⊆ ⋃ x : K, Ici (x : P) := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, le_rfl⟩
    obtain ⟨t, ht⟩ := hKcs.isCompact.elim_finite_subcover (fun x : K ↦ Ici (x : P))
      (fun x ↦ IsUpperSet.isOpen_iff_isUpperSet.mpr (_root_.IsUpperSet.Ici x.val)) hcov
    let F : Set P := Subtype.val '' (t : Set K)
    have hFfin : F.Finite := t.finite_toSet.image Subtype.val
    have hFK : F ⊆ K := by
      rintro _ ⟨x, -, rfl⟩
      exact x.property
    have hKeq : K = upperClosure F := by
      refine Subset.antisymm (fun y hyK ↦ ?_) (upperClosure_min hFK hKup)
      obtain ⟨x, hxt, hxy⟩ := mem_iUnion₂.mp (ht hyK)
      exact mem_upperClosure.mpr ⟨x.val, ⟨x, hxt, rfl⟩, hxy⟩
    obtain ⟨y₀, hy₀⟩ := hKne
    obtain ⟨x₀, hx₀F, -⟩ := mem_upperClosure.mp (hKeq ▸ hy₀)
    exact ⟨F, ⟨x₀, hx₀F⟩, hFfin, hKeq⟩
  · rintro ⟨F, hFne, hFfin, rfl⟩
    rw [← IsUpperSet.nhdsKer_eq_upperClosure]
    exact TopologicalSpace.SmythPower.nhdsKer_mem_nonemptyCompactSaturateds hFne
      hFfin.isCompact

end IsUpperSet

namespace WithUpperSet

/-- On `Topology.WithUpperSet P`, a subset `A` is irreducible if and only if `A` is nonempty and
`WithUpperSet.toUpperSet ⁻¹' A` is upward-directed in `P`. -/
theorem isIrreducible_iff_directedOn {P : Type*} [Preorder P] {A : Set (WithUpperSet P)} :
    IsIrreducible A ↔ A.Nonempty ∧ DirectedOn (· ≤ ·) (WithUpperSet.toUpperSet ⁻¹' A) :=
  IsUpperSet.isIrreducible_iff_directedOn

/-- On `Topology.WithUpperSet P`, irreducibility coincides with
`TopologicalSpace.IsDirectedSet`. -/
theorem isIrreducible_iff_isDirectedSet {P : Type*} [Preorder P] {A : Set (WithUpperSet P)} :
    IsIrreducible A ↔ TopologicalSpace.IsDirectedSet A :=
  IsUpperSet.isIrreducible_iff_isDirectedSet

/-- On `Topology.WithUpperSet P`, `K ∈ SmythPower.nonemptyCompactSaturateds (WithUpperSet P)`
holds if and only if `WithUpperSet.toUpperSet ⁻¹' K = upperClosure F` for a nonempty finite subset
`F ⊆ P`. -/
theorem mem_nonemptyCompactSaturateds_iff {P : Type*} [Preorder P] {K : Set (WithUpperSet P)} :
    K ∈ TopologicalSpace.SmythPower.nonemptyCompactSaturateds (WithUpperSet P) ↔
      ∃ F : Set P, F.Nonempty ∧ F.Finite ∧ WithUpperSet.toUpperSet ⁻¹' K = upperClosure F := by
  rw [IsUpperSet.mem_nonemptyCompactSaturateds_iff]
  constructor
  · rintro ⟨F, hFne, hFfin, rfl⟩
    refine ⟨WithUpperSet.toUpperSet ⁻¹' F, hFne, hFfin, ?_⟩
    ext x
    simp only [mem_preimage, SetLike.mem_coe, mem_upperClosure]
    exact ⟨fun ⟨y, hyF, hyx⟩ ↦ ⟨WithUpperSet.ofUpperSet y, hyF, hyx⟩,
      fun ⟨a, haF, hax⟩ ↦ ⟨WithUpperSet.toUpperSet a, haF, hax⟩⟩
  · rintro ⟨F, hFne, hFfin, hKeq⟩
    refine ⟨WithUpperSet.ofUpperSet ⁻¹' F, hFne, hFfin, ?_⟩
    ext x
    induction x using WithUpperSet.rec with
    | toUpperSet a =>
      have hmem : WithUpperSet.toUpperSet a ∈ K ↔ a ∈ (upperClosure F : Set P) :=
        Set.ext_iff.mp hKeq a
      rw [hmem, SetLike.mem_coe, SetLike.mem_coe, mem_upperClosure, mem_upperClosure]
      exact ⟨fun ⟨b, hbF, hba⟩ ↦ ⟨WithUpperSet.toUpperSet b, hbF, hba⟩,
        fun ⟨y, hyF, hya⟩ ↦ ⟨WithUpperSet.ofUpperSet y, hyF, hya⟩⟩

/-- **Seven-way Alexandrov--Noetherian equivalence**: for any partially ordered set $P$, the
following seven conditions are equivalent:
1. $P$ satisfies the ascending chain condition (`WellFoundedGT P`);
2. every nonempty upward-directed subset of $P$ has a greatest element;
3. $P$ is a dcpo and every principal upper set `Set.Ici x` is Scott-open;
4. $P$ is a dcpo and `Topology.scott P Set.univ = Topology.upperSet P`;
5. `Topology.WithUpperSet P` is a $d$-space;
6. `Topology.WithUpperSet P` is well-filtered;
7. `Topology.WithUpperSet P` is sober (`QuasiSober`). -/
theorem wellFoundedGT_tfae (P : Type*) [PartialOrder P] :
    List.TFAE
      [WellFoundedGT P,
       ∀ D : Set P, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ m : P, IsGreatest D m,
       Order.IsDirectedComplete P ∧ ∀ x : P, IsOpen[Topology.scott P Set.univ] (Set.Ici x),
       Order.IsDirectedComplete P ∧ Topology.scott P Set.univ = Topology.upperSet P,
       TopologicalSpace.IsDSpace (WithUpperSet P),
       TopologicalSpace.IsWellFilteredSpace (WithUpperSet P),
       QuasiSober (WithUpperSet P)] := by
  tfae_have 1 → 2 := by
    intro hwf D hDne hDdir
    obtain ⟨m, hmD, hmin⟩ := hwf.has_min D hDne
    refine ⟨m, hmD, fun x hxD ↦ ?_⟩
    obtain ⟨z, hzD, hxz, hmz⟩ := hDdir x hxD m hmD
    have hzm : m = z := eq_of_le_of_not_lt hmz (hmin z hzD)
    exact hxz.trans hzm.symm.le
  tfae_have 2 → 3 := by
    intro h2
    refine ⟨⟨fun D hne hdir ↦ let ⟨m, hm⟩ := h2 D hne hdir; ⟨m, hm.isLUB⟩⟩, fun x ↦ ?_⟩
    let tS : TopologicalSpace P := Topology.scott P Set.univ
    have hIS : @IsScott P Set.univ _ tS := ⟨rfl⟩
    change @IsOpen P tS (Ici x)
    rw [@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn P Set.univ _ tS _ hIS,
      dirSupInaccOn_univ]
    refine ⟨_root_.IsUpperSet.Ici x, fun D hDne hDdir u hu hxu ↦ ?_⟩
    obtain ⟨m, hm⟩ := h2 D hDne hDdir
    have hum : u = m := hu.unique hm.isLUB
    exact ⟨m, hm.1, hxu.trans_eq hum⟩
  tfae_have 3 → 4 := by
    rintro ⟨hdc, hIci⟩
    refine ⟨hdc, le_antisymm ?_ Topology.upperSet_le_scott⟩
    intro U hU
    have hUup : _root_.IsUpperSet U := hU
    have hUeq : U = ⋃ x ∈ U, Ici x :=
      Subset.antisymm (fun x hx ↦ mem_biUnion hx le_rfl)
        (iUnion₂_subset fun x hx ↦ hUup.Ici_subset hx)
    rw [hUeq]
    exact @isOpen_biUnion _ _ (Topology.scott P Set.univ) _ _ fun x _ ↦ hIci x
  tfae_have 4 → 5 := by
    rintro ⟨hdc, htop⟩
    refine ⟨fun D hD ↦ ?_⟩
    obtain ⟨hDne, hDdir⟩ := isIrreducible_iff_directedOn.mp
      (isIrreducible_iff_isDirectedSet.mpr hD)
    let D₀ : Set P := WithUpperSet.toUpperSet ⁻¹' D
    have hD₀ne : D₀.Nonempty := by
      obtain ⟨y, hy⟩ := hDne
      exact ⟨WithUpperSet.ofUpperSet y, hy⟩
    obtain ⟨u, hu⟩ := @Order.IsDirectedComplete.exists_isLUB P _ hdc D₀ hD₀ne hDdir
    refine ⟨WithUpperSet.toUpperSet u, Subset.antisymm ?_ ?_⟩
    · refine closure_minimal (singleton_subset_iff.mpr ?_) isClosed_closure
      by_contra hunot
      let V : Set P := WithUpperSet.toUpperSet ⁻¹' (closure D)ᶜ
      have hVup : @IsOpen P (Topology.upperSet P) V :=
        WithUpperSet.isUpperSet_toUpperSet_preimage.mpr (isClosed_closure (s := D)).isOpen_compl
      let tS : TopologicalSpace P := Topology.scott P Set.univ
      have hVscott : @IsOpen P tS V := by
        change @IsOpen P (Topology.scott P Set.univ) V
        rwa [htop]
      have hIS : @IsScott P Set.univ _ tS := ⟨rfl⟩
      rw [@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn P Set.univ _ tS _ hIS,
        dirSupInaccOn_univ] at hVscott
      obtain ⟨d, hdD₀, hdV⟩ := hVscott.2 hD₀ne hDdir hu hunot
      exact hdV (subset_closure hdD₀)
    · refine closure_minimal (fun y hyD ↦ ?_) isClosed_closure
      rw [← specializes_iff_mem_closure]
      change WithUpperSet.toUpperSet u ⤳ WithUpperSet.toUpperSet (WithUpperSet.ofUpperSet y)
      rw [WithUpperSet.toUpperSet_specializes_toUpperSet]
      exact hu.1 hyD
  tfae_have 5 → 7 := by
    intro h5
    refine ⟨fun {F} hF hFcl ↦ ?_⟩
    obtain ⟨x, hx⟩ :=
      h5.exists_isGenericPoint_of_isDirectedSet (isIrreducible_iff_isDirectedSet.mp hF)
    exact ⟨x, hFcl.closure_eq ▸ hx⟩
  tfae_have 7 → 6 := fun h7 ↦ @TopologicalSpace.IsWellFilteredSpace.of_quasiSober _ _ h7
  tfae_have 6 → 5 := fun h6 ↦ @TopologicalSpace.IsDSpace.of_isWellFilteredSpace _ _ h6
  tfae_have 5 → 2 := by
    intro h5 D hDne hDdir
    let D' : Set (WithUpperSet P) := WithUpperSet.ofUpperSet ⁻¹' D
    have hD'ne : D'.Nonempty := by
      obtain ⟨d, hd⟩ := hDne
      exact ⟨WithUpperSet.toUpperSet d, hd⟩
    have hD' : TopologicalSpace.IsDirectedSet D' :=
      isIrreducible_iff_isDirectedSet.mp (isIrreducible_iff_directedOn.mpr ⟨hD'ne, hDdir⟩)
    obtain ⟨x, hx⟩ := h5.exists_isGenericPoint_of_isDirectedSet hD'
    have hxcl : (Iic x : Set (WithUpperSet P)) = lowerClosure D' := by
      rw [← IsUpperSet.closure_singleton, ← IsUpperSet.closure_eq_lowerClosure, hx.def]
    let m : P := WithUpperSet.ofUpperSet x
    have hub : ∀ d ∈ D, d ≤ m := fun d hd ↦ by
      have hmem : WithUpperSet.toUpperSet d ∈ (Iic x : Set (WithUpperSet P)) :=
        hxcl.symm ▸ subset_lowerClosure hd
      exact hmem
    have hxmem : x ∈ (lowerClosure D' : Set (WithUpperSet P)) := hxcl ▸ le_rfl
    obtain ⟨y, hyD', hxy⟩ := mem_lowerClosure.mp hxmem
    have hmy : m = WithUpperSet.ofUpperSet y := le_antisymm hxy (hub _ hyD')
    exact ⟨m, hmy ▸ hyD', hub⟩
  tfae_have 2 → 1 := by
    intro h2
    rw [wellFoundedGT_iff_monotone_chain_condition]
    intro a
    have hdir : DirectedOn (· ≤ ·) (Set.range a) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨a (max i j), mem_range_self _,
        a.monotone (le_max_left i j), a.monotone (le_max_right i j)⟩
    obtain ⟨m, ⟨n, rfl⟩, hmax⟩ := h2 (Set.range a) (range_nonempty a) hdir
    exact ⟨n, fun k hnk ↦ le_antisymm (a.monotone hnk) (hmax (mem_range_self k))⟩
  tfae_finish

/-- `Topology.WithUpperSet P` is a $d$-space if and only if $P$ satisfies `WellFoundedGT P`. -/
theorem isDSpace_iff_wellFoundedGT {P : Type*} [PartialOrder P] :
    TopologicalSpace.IsDSpace (WithUpperSet P) ↔ WellFoundedGT P :=
  (wellFoundedGT_tfae P).out 5 1

/-- `Topology.WithUpperSet P` is well-filtered if and only if $P$ satisfies `WellFoundedGT P`. -/
theorem isWellFilteredSpace_iff_wellFoundedGT {P : Type*} [PartialOrder P] :
    TopologicalSpace.IsWellFilteredSpace (WithUpperSet P) ↔ WellFoundedGT P :=
  (wellFoundedGT_tfae P).out 6 1

/-- `Topology.WithUpperSet P` is sober (`QuasiSober`) if and only if $P$ satisfies
`WellFoundedGT P`. -/
theorem quasiSober_iff_wellFoundedGT {P : Type*} [PartialOrder P] :
    QuasiSober (WithUpperSet P) ↔ WellFoundedGT P :=
  (wellFoundedGT_tfae P).out 7 1

end WithUpperSet

end Topology

/-! ### Part 8: `[Nontrivial]` positive and negative separation witnesses -/

namespace TopologicalSpace

section Witnesses

/-- Positive `[Nontrivial]` witness: `SmythPower ℝ` is nontrivial (witnessed by `{0}` and
`{1}`). -/
theorem nontrivial_smythPower_real : Nontrivial (SmythPower ℝ) := by
  refine ⟨⟨SmythPower.principalUpper (0 : ℝ), SmythPower.principalUpper (1 : ℝ),
    fun h ↦ ?_⟩⟩
  have hinj := (SmythPower.injective_principalUpper_iff (X := ℝ)).mpr inferInstance
  exact zero_ne_one (hinj h)

/-- Positive `[Nontrivial]` witness: `SmythPower ℝ` is sober (`QuasiSober` and $T_0$). -/
theorem quasiSober_smythPower_real : QuasiSober (SmythPower ℝ) :=
  quasiSober_smythPower_iff.mpr inferInstance

/-- Positive `[Nontrivial]` witness: `SmythPower CocountableSetNat` is a $d$-space (because
`CocountableSetNat` is well-filtered). -/
theorem isDSpace_smythPower_cocountableSetNat :
    IsDSpace (SmythPower CocountableSetNat) :=
  isWellFilteredSpace_iff_isDSpace_smythPower.mp isWellFilteredSpace_cocountableSetNat

/-- Negative `[Nontrivial]` witness: `SmythPower CocountableSetNat` is not sober (even though
it is a $T_0$ $d$-space), by the Heckmann--Keimel--Schalk theorem. -/
theorem not_quasiSober_smythPower_cocountableSetNat :
    ¬ QuasiSober (SmythPower CocountableSetNat) :=
  mt quasiSober_smythPower_iff.mp not_quasiSober_cocountableSetNat

/-- Negative `[Nontrivial]` witness: `SmythPower (CofiniteTopology ℕ)` is not a $d$-space
(even though `CofiniteTopology ℕ` itself is a $T_1$ $d$-space), because `CofiniteTopology ℕ` is not
well-filtered. -/
theorem not_isDSpace_smythPower_cofinite_nat :
    ¬ IsDSpace (SmythPower (CofiniteTopology ℕ)) :=
  mt isWellFilteredSpace_iff_isDSpace_smythPower.mpr not_isWellFilteredSpace_cofinite_nat

/-- Positive `[Nontrivial]` witness: `Topology.WithUpper (Set ℕ)` is sober. -/
theorem quasiSober_withUpper_set_nat : QuasiSober (Topology.WithUpper (Set ℕ)) :=
  Topology.WithUpper.quasiSober_of_completeLattice (Set ℕ)

/-- Negative `[Nontrivial]` witness: `Topology.WithUpper ℕ` is not sober (`Set.univ` is irreducible
in the upper topology on `ℕ` but has no upper bound). -/
theorem not_quasiSober_withUpper_nat : ¬ QuasiSober (Topology.WithUpper ℕ) := by
  intro hQS
  have hirr : IsIrreducible (Set.univ : Set (Topology.WithUpper ℕ)) := by
    refine ⟨⟨Topology.WithUpper.toUpper 0, mem_univ _⟩, fun U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ ↦ ?_⟩
    have hUup : _root_.IsUpperSet U := Topology.IsUpper.isUpperSet_of_isOpen hU
    have hVup : _root_.IsUpperSet V := Topology.IsUpper.isUpperSet_of_isOpen hV
    let z : Topology.WithUpper ℕ :=
      Topology.WithUpper.toUpper (max (Topology.WithUpper.ofUpper x) (Topology.WithUpper.ofUpper y))
    exact ⟨z, mem_univ _,
      hUup (le_max_left (Topology.WithUpper.ofUpper x) (Topology.WithUpper.ofUpper y)) hxU,
      hVup (le_max_right (Topology.WithUpper.ofUpper x) (Topology.WithUpper.ofUpper y)) hyV⟩
  obtain ⟨u, hu⟩ :=
    (Topology.WithUpper.quasiSober_iff_forall_isIrreducible_exists_isLUB.mp hQS) hirr
  have hle : Topology.WithUpper.toUpper (Topology.WithUpper.ofUpper u + 1) ≤ u :=
    hu.1 (mem_univ _)
  exact Nat.not_succ_le_self (Topology.WithUpper.ofUpper u) hle

/-- Positive `[Nontrivial]` witness: `Topology.WithScott (Set ℕ)` is well-filtered by the
Xi--Lawson theorem. -/
theorem isWellFilteredSpace_withScott_set_nat :
    IsWellFilteredSpace (Topology.WithScott (Set ℕ)) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `Topology.WithUpperSet ℕ` is not a $d$-space (because `ℕ`
fails `WellFoundedGT`). -/
theorem not_isDSpace_withUpperSet_nat : ¬ IsDSpace (Topology.WithUpperSet ℕ) := by
  rw [Topology.WithUpperSet.isDSpace_iff_wellFoundedGT]
  intro hwf
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition (OrderHom.id : ℕ →o ℕ)
  exact Nat.succ_ne_self n (hn (n + 1) (Nat.le_succ n)).symm

/-- Positive `[Nontrivial]` witness: `Topology.WithUpperSet ℕᵒᵈ` is sober (`QuasiSober` and $T_0$)
because `ℕᵒᵈ` satisfies `WellFoundedGT`. -/
theorem quasiSober_withUpperSet_orderDual_nat : QuasiSober (Topology.WithUpperSet ℕᵒᵈ) :=
  Topology.WithUpperSet.quasiSober_iff_wellFoundedGT.mpr inferInstance

end Witnesses

end TopologicalSpace
