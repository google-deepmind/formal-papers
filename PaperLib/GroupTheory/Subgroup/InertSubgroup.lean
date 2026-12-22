module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Fully Invariant Subgroups, Inertial Subgroups, and Product Commensurability

A subgroup `H` of a group `G` is **fully invariant** (`Subgroup.IsFullyInvariant H` /
`AddSubgroup.IsFullyInvariant H`) if `φ(H) ≤ H` for every endomorphism `φ` of `G`. Relaxing exact
invariance up to finite relative index yields the inertial hierarchy studied by Bergman–Lenstra,
Dardano–Dikranjan–Rinauro, Dardano–Dikranjan–Salce, and Chekhlov–Danchev:

- `Subgroup.IsFullyInert H` / `AddSubgroup.IsFullyInert H`: `[φ(H) : φ(H) ⊓ H]` is finite for all
  endomorphisms `φ` of `G`.
- `Subgroup.IsCharacteristicallyInert H` / `AddSubgroup.IsCharacteristicallyInert H`:
  `[φ(H) : φ(H) ⊓ H]` is finite for all automorphisms `φ` of `G`.
- `Subgroup.IsUniformlyFullyInert H` / `AddSubgroup.IsUniformlyFullyInert H`: there exists `m > 0`
  bounding `[φ(H) : φ(H) ⊓ H]` (with all such relative indices finite) across all endomorphisms `φ`.
- `Subgroup.IsUniformlyCharacteristicallyInert H` /
  `AddSubgroup.IsUniformlyCharacteristicallyInert H`: there exists `k > 0` bounding
  `[φ(H) : φ(H) ⊓ H]` (with all such relative indices finite) across all automorphisms `φ`.

Both uniform definitions explicitly include `IsFiniteRelIndex` alongside `relIndex ≤ m` so that
Mathlib's totalized default `relIndex = 0` on infinite quotients never makes the bound hold
vacuously. On commutative groups (`[CommGroup G]` / `[AddCommGroup G]`), we establish the
equivalences with finiteness and cardinality bounds on the join quotients `(H ⊔ K) ⧸ K` /
`(φ(S) + S) / S`, and we establish direct-product bounds for relative indices and commensurability.

## Main declarations

- `Subgroup.IsFullyInvariant`, `AddSubgroup.IsFullyInvariant`: fully invariant subgroups, lattice
  closure (`bot`, `top`, `sup`, `inf`, `iSup`, `iInf`), `IsFullyInvariant.characteristic`,
  isomorphism transfer, and `AddSubgroup.isFullyInvariant_iff_toIntSubmodule`.
- `Subgroup.IsFullyInert`, `AddSubgroup.IsFullyInert`,
  `Subgroup.IsCharacteristicallyInert`, `AddSubgroup.IsCharacteristicallyInert`,
  `Subgroup.IsUniformlyFullyInert`, `AddSubgroup.IsUniformlyFullyInert`,
  `Subgroup.IsUniformlyCharacteristicallyInert`,
  `AddSubgroup.IsUniformlyCharacteristicallyInert`: inertial subgroup predicates, implication
  hierarchy, and isomorphism invariance (`MulEquiv` / `AddEquiv`).
- `Subgroup.finite_sup_quotient_iff_isFiniteRelIndex`,
  `AddSubgroup.finite_sup_quotient_iff_isFiniteRelIndex`,
  `Subgroup.natCard_sup_quotient_eq_relIndex`, `AddSubgroup.natCard_sup_quotient_eq_relIndex`,
  `Subgroup.commensurable_iff_finite_sup_quotient`,
  `AddSubgroup.commensurable_iff_finite_sup_quotient`,
  `AddSubgroup.isFullyInert_iff_finite_sup_quotient`,
  `AddSubgroup.isCharacteristicallyInert_iff_finite_sup_quotient`,
  `AddSubgroup.isUniformlyFullyInert_iff_card_sup_quotient_le`,
  `AddSubgroup.isUniformlyCharacteristicallyInert_iff_card_sup_quotient_le`: join-quotient
  characterizations on commutative groups.
- `Subgroup.relIndex_prod_le`, `AddSubgroup.relIndex_prod_le`,
  `Subgroup.commensurable_prod_iff`, `AddSubgroup.commensurable_prod_iff`: relative-index bounds
  and commensurability equivalences on direct products.

## References

* Andrey R. Chekhlov, Peter V. Danchev, *Solution to the Uniformly Fully Inert Subgroups Problem
  for Abelian Groups*, arXiv:2307.15932 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Subgroup

section Group

variable {G : Type*} [Group G]

/-! ### Fully invariant subgroups -/

/-- A subgroup `H` of a group `G` is **fully invariant** if `φ(H) ≤ H` for every endomorphism
`φ : G →* G`. -/
@[to_additive /-- An additive subgroup `H` of an additive group `G` is **fully invariant** if
`φ(H) ≤ H` for every endomorphism `φ : G →+ G`. -/]
def IsFullyInvariant (H : Subgroup G) : Prop :=
  ∀ φ : G →* G, H.map φ ≤ H

/-- Definitional specification of `Subgroup.IsFullyInvariant`. -/
@[to_additive /-- Definitional specification of `AddSubgroup.IsFullyInvariant`. -/]
theorem isFullyInvariant_def (H : Subgroup G) :
    H.IsFullyInvariant ↔ ∀ φ : G →* G, H.map φ ≤ H :=
  Iff.rfl

/-- Preimage characterization of `Subgroup.IsFullyInvariant`. -/
@[to_additive (attr := grind =) /-- Preimage characterization of `AddSubgroup.IsFullyInvariant`. -/]
theorem isFullyInvariant_iff_le_comap {H : Subgroup G} :
    H.IsFullyInvariant ↔ ∀ φ : G →* G, H ≤ H.comap φ := by
  simp_rw [isFullyInvariant_def, Subgroup.map_le_iff_le_comap]

/-- A fully invariant subgroup is mapped into itself by every group endomorphism. -/
@[to_additive /-- A fully invariant additive subgroup is mapped into itself by every additive group
endomorphism. -/]
theorem IsFullyInvariant.map_le {H : Subgroup G} (hH : H.IsFullyInvariant) (φ : G →* G) :
    H.map φ ≤ H :=
  hH φ

/-- A fully invariant subgroup is contained in its preimage under every group endomorphism. -/
@[to_additive /-- A fully invariant additive subgroup is contained in its preimage under every
additive group endomorphism. -/]
theorem IsFullyInvariant.le_comap {H : Subgroup G} (hH : H.IsFullyInvariant) (φ : G →* G) :
    H ≤ H.comap φ :=
  Subgroup.map_le_iff_le_comap.mp (hH φ)

/-- Membership form of full invariance: if `x ∈ H`, then `φ x ∈ H` for every endomorphism `φ`. -/
@[to_additive /-- Membership form of additive full invariance: if `x ∈ H`, then `φ x ∈ H` for every
endomorphism `φ`. -/]
theorem IsFullyInvariant.apply_mem {H : Subgroup G} (hH : H.IsFullyInvariant) (φ : G →* G)
    {x : G} (hx : x ∈ H) : φ x ∈ H :=
  hH.le_comap φ hx

/-- Every fully invariant subgroup of `G` is characteristic in `G`. -/
@[to_additive /-- Every fully invariant additive subgroup of `G` is characteristic in `G`. -/]
theorem IsFullyInvariant.characteristic {H : Subgroup G} (hH : H.IsFullyInvariant) :
    H.Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun φ ↦ hH φ.toMonoidHom

/-- Every fully invariant subgroup of `G` is normal in `G`. -/
@[to_additive /-- Every fully invariant additive subgroup of `G` is normal in `G`. -/]
theorem IsFullyInvariant.normal {H : Subgroup G} (hH : H.IsFullyInvariant) : H.Normal :=
  let _ := hH.characteristic
  inferInstance

@[to_additive (attr := simp)]
theorem isFullyInvariant_bot : (⊥ : Subgroup G).IsFullyInvariant :=
  fun _ ↦ by simp

@[to_additive (attr := simp)]
theorem isFullyInvariant_top : (⊤ : Subgroup G).IsFullyInvariant :=
  fun _ ↦ le_top

/-- The join of two fully invariant subgroups is fully invariant. -/
@[to_additive /-- The sum of two fully invariant additive subgroups is fully invariant. -/]
theorem IsFullyInvariant.sup {H K : Subgroup G} (hH : H.IsFullyInvariant)
    (hK : K.IsFullyInvariant) : (H ⊔ K).IsFullyInvariant := fun φ ↦ by
  rw [Subgroup.map_sup]
  exact sup_le ((hH φ).trans le_sup_left) ((hK φ).trans le_sup_right)

/-- The intersection of two fully invariant subgroups is fully invariant. -/
@[to_additive /-- The intersection of two fully invariant additive subgroups is fully invariant. -/]
theorem IsFullyInvariant.inf {H K : Subgroup G} (hH : H.IsFullyInvariant)
    (hK : K.IsFullyInvariant) : (H ⊓ K).IsFullyInvariant :=
  isFullyInvariant_iff_le_comap.mpr fun φ ↦ by
    rw [Subgroup.comap_inf]
    exact le_inf (inf_le_left.trans (hH.le_comap φ)) (inf_le_right.trans (hK.le_comap φ))

/-- Arbitrary joins of fully invariant subgroups are fully invariant. -/
@[to_additive /-- Arbitrary joins of fully invariant additive subgroups are fully invariant. -/]
theorem IsFullyInvariant.iSup {ι : Sort*} {H : ι → Subgroup G}
    (hH : ∀ i, (H i).IsFullyInvariant) : (⨆ i, H i).IsFullyInvariant := fun φ ↦ by
  rw [Subgroup.map_iSup]
  exact iSup_le fun i ↦ (hH i φ).trans (le_iSup H i)

/-- Arbitrary intersections of fully invariant subgroups are fully invariant. -/
@[to_additive /-- Arbitrary intersections of fully invariant additive subgroups are fully
invariant. -/]
theorem IsFullyInvariant.iInf {ι : Sort*} {H : ι → Subgroup G}
    (hH : ∀ i, (H i).IsFullyInvariant) : (⨅ i, H i).IsFullyInvariant :=
  isFullyInvariant_iff_le_comap.mpr fun φ ↦ by
    rw [Subgroup.comap_iInf]
    exact le_iInf fun i ↦ (iInf_le H i).trans ((hH i).le_comap φ)

/-! ### Inertial subgroup predicates -/

/-- A subgroup `H` of `G` is **fully inert** if `[φ(H) : φ(H) ⊓ H]` is finite for every
endomorphism `φ : G →* G`. -/
@[to_additive /-- An additive subgroup `H` of `G` is **fully inert** if `[φ(H) : φ(H) ⊓ H]` is
finite for every endomorphism `φ : G →+ G`. -/]
def IsFullyInert (H : Subgroup G) : Prop :=
  ∀ φ : G →* G, H.IsFiniteRelIndex (H.map φ)

/-- Definitional specification of `Subgroup.IsFullyInert`. -/
@[to_additive /-- Definitional specification of `AddSubgroup.IsFullyInert`. -/]
theorem isFullyInert_def (H : Subgroup G) :
    H.IsFullyInert ↔ ∀ φ : G →* G, H.IsFiniteRelIndex (H.map φ) :=
  Iff.rfl

/-- Nonzero relative-index characterization of `Subgroup.IsFullyInert`. -/
@[to_additive (attr := grind =)
  /-- Nonzero relative-index characterization of `AddSubgroup.IsFullyInert`. -/]
theorem isFullyInert_iff_relIndex_ne_zero {H : Subgroup G} :
    H.IsFullyInert ↔ ∀ φ : G →* G, H.relIndex (H.map φ) ≠ 0 := by
  simp_rw [isFullyInert_def, isFiniteRelIndex_iff_relIndex_ne_zero]

/-- A subgroup `H` of `G` is **characteristically inert** if `[φ(H) : φ(H) ⊓ H]` is finite for every
automorphism `φ : G ≃* G`. -/
@[to_additive /-- An additive subgroup `H` of `G` is **characteristically inert** if
`[φ(H) : φ(H) ⊓ H]` is finite for every automorphism `φ : G ≃+ G`. -/]
def IsCharacteristicallyInert (H : Subgroup G) : Prop :=
  ∀ φ : G ≃* G, H.IsFiniteRelIndex (H.map φ.toMonoidHom)

/-- Definitional specification of `Subgroup.IsCharacteristicallyInert`. -/
@[to_additive /-- Definitional specification of `AddSubgroup.IsCharacteristicallyInert`. -/]
theorem isCharacteristicallyInert_def (H : Subgroup G) :
    H.IsCharacteristicallyInert ↔ ∀ φ : G ≃* G, H.IsFiniteRelIndex (H.map φ.toMonoidHom) :=
  Iff.rfl

/-- Nonzero relative-index characterization of `Subgroup.IsCharacteristicallyInert`. -/
@[to_additive (attr := grind =)
  /-- Nonzero relative-index characterization of `AddSubgroup.IsCharacteristicallyInert`. -/]
theorem isCharacteristicallyInert_iff_relIndex_ne_zero {H : Subgroup G} :
    H.IsCharacteristicallyInert ↔ ∀ φ : G ≃* G, H.relIndex (H.map φ.toMonoidHom) ≠ 0 := by
  simp_rw [isCharacteristicallyInert_def, isFiniteRelIndex_iff_relIndex_ne_zero]

/-- A subgroup `H` of `G` is **uniformly fully inert** if there exists a positive integer `m` such
that `[φ(H) : φ(H) ⊓ H]` is finite and at most `m` for every endomorphism `φ : G →* G`. -/
@[to_additive /-- An additive subgroup `H` of `G` is **uniformly fully inert** if there exists a
positive integer `m` such that `[φ(H) : φ(H) ⊓ H]` is finite and at most `m` for every endomorphism
`φ : G →+ G`. -/]
def IsUniformlyFullyInert (H : Subgroup G) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ φ : G →* G, H.IsFiniteRelIndex (H.map φ) ∧ H.relIndex (H.map φ) ≤ m

/-- Definitional specification of `Subgroup.IsUniformlyFullyInert`. -/
@[to_additive /-- Definitional specification of `AddSubgroup.IsUniformlyFullyInert`. -/]
theorem isUniformlyFullyInert_def (H : Subgroup G) :
    H.IsUniformlyFullyInert ↔
      ∃ m : ℕ, 0 < m ∧
        ∀ φ : G →* G, H.IsFiniteRelIndex (H.map φ) ∧ H.relIndex (H.map φ) ≤ m :=
  Iff.rfl

/-- A subgroup `H` of `G` is **uniformly characteristically inert** if there exists a positive
integer `k` such that `[φ(H) : φ(H) ⊓ H]` is finite and at most `k` for every automorphism
`φ : G ≃* G`. -/
@[to_additive /-- An additive subgroup `H` of `G` is **uniformly characteristically inert** if there
exists a positive integer `k` such that `[φ(H) : φ(H) ⊓ H]` is finite and at most `k` for every
automorphism `φ : G ≃+ G`. -/]
def IsUniformlyCharacteristicallyInert (H : Subgroup G) : Prop :=
  ∃ k : ℕ, 0 < k ∧
    ∀ φ : G ≃* G, H.IsFiniteRelIndex (H.map φ.toMonoidHom) ∧ H.relIndex (H.map φ.toMonoidHom) ≤ k

/-- Definitional specification of `Subgroup.IsUniformlyCharacteristicallyInert`. -/
@[to_additive /-- Definitional specification of
`AddSubgroup.IsUniformlyCharacteristicallyInert`. -/]
theorem isUniformlyCharacteristicallyInert_def (H : Subgroup G) :
    H.IsUniformlyCharacteristicallyInert ↔
      ∃ k : ℕ, 0 < k ∧ ∀ φ : G ≃* G,
        H.IsFiniteRelIndex (H.map φ.toMonoidHom) ∧ H.relIndex (H.map φ.toMonoidHom) ≤ k :=
  Iff.rfl

/-! ### Implications among invariance and inertia properties -/

/-- Every fully invariant subgroup is uniformly fully inert (with uniform bound `1`). -/
@[to_additive /-- Every fully invariant additive subgroup is uniformly fully inert (with uniform
bound `1`). -/]
theorem IsFullyInvariant.isUniformlyFullyInert {H : Subgroup G} (hH : H.IsFullyInvariant) :
    H.IsUniformlyFullyInert := by
  refine ⟨1, Nat.one_pos, fun φ ↦ ?_⟩
  have hone : H.relIndex (H.map φ) = 1 := relIndex_eq_one.mpr (hH φ)
  exact ⟨isFiniteRelIndex_iff_relIndex_ne_zero.mpr (by omega), le_of_eq hone⟩

/-- Every characteristic subgroup is uniformly characteristically inert (with uniform bound `1`). -/
@[to_additive /-- Every characteristic additive subgroup is uniformly characteristically inert (with
uniform bound `1`). -/]
theorem isUniformlyCharacteristicallyInert_of_characteristic (H : Subgroup G) [H.Characteristic] :
    H.IsUniformlyCharacteristicallyInert := by
  refine ⟨1, Nat.one_pos, fun φ ↦ ?_⟩
  have hle : H.map φ.toMonoidHom ≤ H := characteristic_iff_map_le.mp inferInstance φ
  have hone : H.relIndex (H.map φ.toMonoidHom) = 1 := relIndex_eq_one.mpr hle
  exact ⟨isFiniteRelIndex_iff_relIndex_ne_zero.mpr (by omega), le_of_eq hone⟩

/-- Every uniformly fully inert subgroup is fully inert. -/
@[to_additive /-- Every uniformly fully inert additive subgroup is fully inert. -/]
theorem IsUniformlyFullyInert.isFullyInert {H : Subgroup G} (hH : H.IsUniformlyFullyInert) :
    H.IsFullyInert := by
  rcases hH with ⟨_, _, h⟩
  exact fun φ ↦ (h φ).1

/-- Every uniformly characteristically inert subgroup is characteristically inert. -/
@[to_additive /-- Every uniformly characteristically inert additive subgroup is characteristically
inert. -/]
theorem IsUniformlyCharacteristicallyInert.isCharacteristicallyInert {H : Subgroup G}
    (hH : H.IsUniformlyCharacteristicallyInert) : H.IsCharacteristicallyInert := by
  rcases hH with ⟨_, _, h⟩
  exact fun φ ↦ (h φ).1

/-- Every fully inert subgroup is characteristically inert. -/
@[to_additive /-- Every fully inert additive subgroup is characteristically inert. -/]
theorem IsFullyInert.isCharacteristicallyInert {H : Subgroup G} (hH : H.IsFullyInert) :
    H.IsCharacteristicallyInert :=
  fun φ ↦ hH φ.toMonoidHom

/-- Every uniformly fully inert subgroup is uniformly characteristically inert (with the same
uniform bound). -/
@[to_additive /-- Every uniformly fully inert additive subgroup is uniformly characteristically
inert (with the same uniform bound). -/]
theorem IsUniformlyFullyInert.isUniformlyCharacteristicallyInert {H : Subgroup G}
    (hH : H.IsUniformlyFullyInert) : H.IsUniformlyCharacteristicallyInert := by
  rcases hH with ⟨m, hm, h⟩
  exact ⟨m, hm, fun φ ↦ h φ.toMonoidHom⟩

/-- Every fully invariant subgroup is fully inert. -/
@[to_additive /-- Every fully invariant additive subgroup is fully inert. -/]
theorem IsFullyInvariant.isFullyInert {H : Subgroup G} (hH : H.IsFullyInvariant) :
    H.IsFullyInert :=
  hH.isUniformlyFullyInert.isFullyInert

/-- Every characteristic subgroup is characteristically inert. -/
@[to_additive /-- Every characteristic additive subgroup is characteristically inert. -/]
theorem isCharacteristicallyInert_of_characteristic (H : Subgroup G) [H.Characteristic] :
    H.IsCharacteristicallyInert :=
  (isUniformlyCharacteristicallyInert_of_characteristic H).isCharacteristicallyInert

@[to_additive (attr := simp)]
theorem isUniformlyFullyInert_bot : (⊥ : Subgroup G).IsUniformlyFullyInert :=
  isFullyInvariant_bot.isUniformlyFullyInert

@[to_additive (attr := simp)]
theorem isUniformlyFullyInert_top : (⊤ : Subgroup G).IsUniformlyFullyInert :=
  isFullyInvariant_top.isUniformlyFullyInert

end Group

/-! ### Join-quotient characterizations on commutative groups -/

section CommGroup

variable {G : Type*} [CommGroup G]

/-- In a commutative group, the cardinality of the join quotient `(H ⊔ K) ⧸ K` equals the relative
index `K.relIndex H = [H : H ⊓ K]`. -/
@[to_additive (attr := simp, grind =) /-- In an additive commutative group, the cardinality of the
sum quotient `(H ⊔ K) ⧸ K` equals the relative index `K.relIndex H = [H : H ⊓ K]`. -/]
theorem natCard_sup_quotient_eq_relIndex (H K : Subgroup G) :
    Nat.card (↥(H ⊔ K) ⧸ K.subgroupOf (H ⊔ K)) = K.relIndex H :=
  Subgroup.relIndex_sup_right H K

/-- In a commutative group, the join quotient `(H ⊔ K) ⧸ K` is finite if and only if `H ⊓ K` has
finite index in `H`. -/
@[to_additive /-- In an additive commutative group, the sum quotient `(H ⊔ K) ⧸ K` is finite if and
only if `H ⊓ K` has finite index in `H`. -/]
theorem finite_sup_quotient_iff_isFiniteRelIndex (H K : Subgroup G) :
    Finite (↥(H ⊔ K) ⧸ K.subgroupOf (H ⊔ K)) ↔ K.IsFiniteRelIndex H := by
  rw [← Subgroup.finiteIndex_iff_finite_quotient, ← Subgroup.isFiniteRelIndex_iff_finiteIndex,
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
    Subgroup.relIndex_sup_right]

/-- In a commutative group, two subgroups `B` and `C` are commensurable if and only if both join
quotients `(B ⊔ C) ⧸ B` and `(B ⊔ C) ⧸ C` are finite. -/
@[to_additive /-- In an additive commutative group, two subgroups `B` and `C` are commensurable if
and only if both sum quotients `(B ⊔ C) ⧸ B` and `(B ⊔ C) ⧸ C` are finite. -/]
theorem commensurable_iff_finite_sup_quotient (B C : Subgroup G) :
    B.Commensurable C ↔
      Finite (↥(B ⊔ C) ⧸ B.subgroupOf (B ⊔ C)) ∧ Finite (↥(B ⊔ C) ⧸ C.subgroupOf (B ⊔ C)) := by
  have h1 : Finite (↥(B ⊔ C) ⧸ B.subgroupOf (B ⊔ C)) ↔ B.IsFiniteRelIndex C := by
    rw [sup_comm, finite_sup_quotient_iff_isFiniteRelIndex]
  have h2 : Finite (↥(B ⊔ C) ⧸ C.subgroupOf (B ⊔ C)) ↔ C.IsFiniteRelIndex B :=
    finite_sup_quotient_iff_isFiniteRelIndex B C
  rw [Subgroup.Commensurable, h1, h2]

/-- In a commutative group, a subgroup `S` is fully inert if and only if `(φ(S) ⊔ S) ⧸ S` is finite
for every endomorphism `φ` of `G`. -/
@[to_additive /-- In an additive commutative group, a subgroup `S` is fully inert if and only if
`(φ(S) + S) / S` is finite for every endomorphism `φ` of `G`. -/]
theorem isFullyInert_iff_finite_sup_quotient (S : Subgroup G) :
    S.IsFullyInert ↔
      ∀ φ : G →* G, Finite (↥(S.map φ ⊔ S) ⧸ S.subgroupOf (S.map φ ⊔ S)) := by
  simp_rw [isFullyInert_def, finite_sup_quotient_iff_isFiniteRelIndex]

/-- In a commutative group, a subgroup `S` is characteristically inert if and only if
`(φ(S) ⊔ S) ⧸ S` is finite for every automorphism `φ` of `G`. -/
@[to_additive /-- In an additive commutative group, a subgroup `S` is characteristically inert if
and only if `(φ(S) + S) / S` is finite for every automorphism `φ` of `G`. -/]
theorem isCharacteristicallyInert_iff_finite_sup_quotient (S : Subgroup G) :
    S.IsCharacteristicallyInert ↔
      ∀ φ : G ≃* G,
        Finite (↥(S.map φ.toMonoidHom ⊔ S) ⧸ S.subgroupOf (S.map φ.toMonoidHom ⊔ S)) := by
  simp_rw [isCharacteristicallyInert_def, finite_sup_quotient_iff_isFiniteRelIndex]

/-- In a commutative group, a subgroup `S` is uniformly fully inert if and only if there exists a
positive integer `m` such that `(φ(S) ⊔ S) ⧸ S` is finite of cardinality at most `m` for every
endomorphism `φ` of `G`. -/
@[to_additive /-- In an additive commutative group, a subgroup `S` is uniformly fully inert if and
only if there exists a positive integer `m` such that `(φ(S) + S) / S` is finite of cardinality at
most `m` for every endomorphism `φ` of `G`. -/]
theorem isUniformlyFullyInert_iff_card_sup_quotient_le (S : Subgroup G) :
    S.IsUniformlyFullyInert ↔
      ∃ m : ℕ, 0 < m ∧ ∀ φ : G →* G,
        Finite (↥(S.map φ ⊔ S) ⧸ S.subgroupOf (S.map φ ⊔ S)) ∧
          Nat.card (↥(S.map φ ⊔ S) ⧸ S.subgroupOf (S.map φ ⊔ S)) ≤ m := by
  simp_rw [isUniformlyFullyInert_def, finite_sup_quotient_iff_isFiniteRelIndex,
    natCard_sup_quotient_eq_relIndex]

/-- In a commutative group, a subgroup `H` is uniformly characteristically inert if and only if
there exists a positive integer `k` such that `(φ(H) ⊔ H) ⧸ H` is finite of cardinality at most `k`
for every automorphism `φ` of `G`. -/
@[to_additive /-- In an additive commutative group, a subgroup `H` is uniformly characteristically
inert if and only if there exists a positive integer `k` such that `(φ(H) + H) / H` is finite of
cardinality at most `k` for every automorphism `φ` of `G`. -/]
theorem isUniformlyCharacteristicallyInert_iff_card_sup_quotient_le (H : Subgroup G) :
    H.IsUniformlyCharacteristicallyInert ↔
      ∃ k : ℕ, 0 < k ∧ ∀ φ : G ≃* G,
        Finite (↥(H.map φ.toMonoidHom ⊔ H) ⧸ H.subgroupOf (H.map φ.toMonoidHom ⊔ H)) ∧
          Nat.card (↥(H.map φ.toMonoidHom ⊔ H) ⧸ H.subgroupOf (H.map φ.toMonoidHom ⊔ H)) ≤ k := by
  simp_rw [isUniformlyCharacteristicallyInert_def, finite_sup_quotient_iff_isFiniteRelIndex,
    natCard_sup_quotient_eq_relIndex]

end CommGroup

/-! ### Relative index and commensurability on direct products -/

section ProductCommensurable

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

@[to_additive map_fst_prod]
private lemma map_fst_prod (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (H₁.prod H₂).map (MonoidHom.fst G₁ G₂) = H₁ := by
  ext x
  simp only [mem_map, MonoidHom.coe_fst, Prod.exists, mem_prod]
  exact ⟨fun ⟨a, _, ⟨ha, _⟩, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, 1, ⟨hx, H₂.one_mem⟩, rfl⟩⟩

@[to_additive map_snd_prod]
private lemma map_snd_prod (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (H₁.prod H₂).map (MonoidHom.snd G₁ G₂) = H₂ := by
  ext y
  simp only [mem_map, MonoidHom.coe_snd, Prod.exists, mem_prod]
  exact ⟨fun ⟨_, b, ⟨_, hb⟩, hby⟩ ↦ hby ▸ hb, fun hy ↦ ⟨1, y, ⟨H₁.one_mem, hy⟩, rfl⟩⟩

@[to_additive prod_eq_comap_fst_inf_comap_snd]
private lemma prod_eq_comap_fst_inf_comap_snd (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) :
    K₁.prod K₂ = K₁.comap (MonoidHom.fst G₁ G₂) ⊓ K₂.comap (MonoidHom.snd G₁ G₂) :=
  rfl

/-- Product bound for relative indices: `[(H₁ × H₂) : (H₁ × H₂) ⊓ (K₁ × K₂)] ≤
[H₁ : H₁ ⊓ K₁] * [H₂ : H₂ ⊓ K₂]`, with finiteness preserved when both factor indices are finite. -/
@[to_additive relIndex_prod_le /-- Product bound for additive relative indices:
`[(H₁ × H₂) : (H₁ × H₂) ⊓ (K₁ × K₂)] ≤ [H₁ : H₁ ⊓ K₁] * [H₂ : H₂ ⊓ K₂]`, with finiteness
preserved when both factor indices are finite. -/]
theorem relIndex_prod_le (K₁ H₁ : Subgroup G₁) (K₂ H₂ : Subgroup G₂) :
    (K₁.IsFiniteRelIndex H₁ → K₂.IsFiniteRelIndex H₂ →
      (K₁.prod K₂).IsFiniteRelIndex (H₁.prod H₂)) ∧
      (K₁.prod K₂).relIndex (H₁.prod H₂) ≤ K₁.relIndex H₁ * K₂.relIndex H₂ := by
  have h1 : (K₁.comap (MonoidHom.fst G₁ G₂)).relIndex (H₁.prod H₂) = K₁.relIndex H₁ := by
    rw [relIndex_comap, map_fst_prod]
  have h2 : (K₂.comap (MonoidHom.snd G₁ G₂)).relIndex (H₁.prod H₂) = K₂.relIndex H₂ := by
    rw [relIndex_comap, map_snd_prod]
  rw [prod_eq_comap_fst_inf_comap_snd]
  refine ⟨fun hF₁ hF₂ ↦ isFiniteRelIndex_iff_relIndex_ne_zero.mpr ?_, ?_⟩
  · refine relIndex_inf_ne_zero ?_ ?_
    · rw [h1]; exact hF₁.relIndex_ne_zero
    · rw [h2]; exact hF₂.relIndex_ne_zero
  · calc
      (K₁.comap (MonoidHom.fst G₁ G₂) ⊓ K₂.comap (MonoidHom.snd G₁ G₂)).relIndex (H₁.prod H₂)
        ≤ (K₁.comap (MonoidHom.fst G₁ G₂)).relIndex (H₁.prod H₂) *
            (K₂.comap (MonoidHom.snd G₁ G₂)).relIndex (H₁.prod H₂) :=
          relIndex_inf_le
      _ = K₁.relIndex H₁ * K₂.relIndex H₂ := by rw [h1, h2]

/-- Direct-product subgroups `A₁ × A₂` and `B₁ × B₂` are commensurable in `G₁ × G₂` if and only if
`A₁` is commensurable with `B₁` in `G₁` and `A₂` is commensurable with `B₂` in `G₂`. -/
@[to_additive (attr := simp, grind =) commensurable_prod_iff
  /-- Additive direct-product subgroups `A₁ × A₂` and `B₁ × B₂` are commensurable in `G₁ × G₂` if
  and only if `A₁` is commensurable with `B₁` in `G₁` and `A₂` is commensurable with `B₂` in
  `G₂`. -/]
theorem commensurable_prod_iff {A₁ B₁ : Subgroup G₁} {A₂ B₂ : Subgroup G₂} :
    (A₁.prod A₂).Commensurable (B₁.prod B₂) ↔ A₁.Commensurable B₁ ∧ A₂.Commensurable B₂ := by
  have hinl : ∀ H₁ : Subgroup G₁, ∀ H₂ : Subgroup G₂,
      (H₁.prod H₂).comap (MonoidHom.inl G₁ G₂) = H₁ := fun H₁ H₂ ↦ by
    ext x
    simp [mem_prod]
  have hinr : ∀ H₁ : Subgroup G₁, ∀ H₂ : Subgroup G₂,
      (H₁.prod H₂).comap (MonoidHom.inr G₁ G₂) = H₂ := fun H₁ H₂ ↦ by
    ext y
    simp [mem_prod]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 : ((A₁.prod A₂).comap (MonoidHom.inl G₁ G₂)).Commensurable
          ((B₁.prod B₂).comap (MonoidHom.inl G₁ G₂)) :=
        ⟨h.1.comap (MonoidHom.inl G₁ G₂), h.2.comap (MonoidHom.inl G₁ G₂)⟩
      simpa only [hinl] using h1
    · have h2 : ((A₁.prod A₂).comap (MonoidHom.inr G₁ G₂)).Commensurable
          ((B₁.prod B₂).comap (MonoidHom.inr G₁ G₂)) :=
        ⟨h.1.comap (MonoidHom.inr G₁ G₂), h.2.comap (MonoidHom.inr G₁ G₂)⟩
      simpa only [hinr] using h2
  · rintro ⟨h₁, h₂⟩
    exact ⟨(relIndex_prod_le A₁ B₁ A₂ B₂).1 h₁.1 h₂.1,
      (relIndex_prod_le B₁ A₁ B₂ A₂).1 h₁.2 h₂.2⟩

end ProductCommensurable

end Subgroup

/-! ### Isomorphism invariance of full invariance and inertia -/

namespace MulEquiv

variable {G G' : Type*} [Group G] [Group G']

/-- Group isomorphisms preserve full invariance of subgroups. -/
@[to_additive /-- Additive group isomorphisms preserve full invariance of additive subgroups. -/]
theorem isFullyInvariant_map_iff (e : G ≃* G') {H : Subgroup G} :
    (H.map e.toMonoidHom).IsFullyInvariant ↔ H.IsFullyInvariant := by
  simp only [Subgroup.isFullyInvariant_iff_le_comap]
  constructor
  · intro h φ x hx
    have hmem : e x ∈ (H.map e.toMonoidHom).comap
        (e.toMonoidHom.comp (φ.comp e.symm.toMonoidHom)) :=
      h (e.toMonoidHom.comp (φ.comp e.symm.toMonoidHom)) ⟨x, hx, rfl⟩
    rcases hmem with ⟨y, hy, hy_eq⟩
    have hxy : y = φ x := e.injective (by simpa using hy_eq)
    change φ x ∈ H
    exact hxy ▸ hy
  · rintro h ψ _ ⟨x, hx, rfl⟩
    refine ⟨(e.symm.toMonoidHom.comp (ψ.comp e.toMonoidHom)) x,
      h (e.symm.toMonoidHom.comp (ψ.comp e.toMonoidHom)) hx, ?_⟩
    simp

/-- Group isomorphisms preserve full inertia of subgroups. -/
@[to_additive /-- Additive group isomorphisms preserve full inertia of additive subgroups. -/]
theorem isFullyInert_map_iff (e : G ≃* G') {H : Subgroup G} :
    (H.map e.toMonoidHom).IsFullyInert ↔ H.IsFullyInert := by
  have hrel : ∀ ψ : G' →* G',
      (H.map e.toMonoidHom).relIndex ((H.map e.toMonoidHom).map ψ) =
        H.relIndex (H.map (e.symm.toMonoidHom.comp (ψ.comp e.toMonoidHom))) := fun ψ ↦ by
    have hmap : (H.map e.toMonoidHom).map ψ =
        (H.map (e.symm.toMonoidHom.comp (ψ.comp e.toMonoidHom))).map e.toMonoidHom := by
      ext y
      simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
    rw [hmap, Subgroup.relIndex_map_map_of_injective _ _ e.injective]
  simp only [Subgroup.isFullyInert_iff_relIndex_ne_zero]
  refine ⟨fun h φ ↦ ?_, fun h ψ ↦ ?_⟩
  · have hψ := h (e.toMonoidHom.comp (φ.comp e.symm.toMonoidHom))
    rw [hrel] at hψ
    have hcomp : e.symm.toMonoidHom.comp
        ((e.toMonoidHom.comp (φ.comp e.symm.toMonoidHom)).comp e.toMonoidHom) = φ := by
      ext x; simp
    rwa [hcomp] at hψ
  · rw [hrel]
    exact h (e.symm.toMonoidHom.comp (ψ.comp e.toMonoidHom))

/-- Group isomorphisms preserve uniform full inertia of subgroups. -/
@[to_additive /-- Additive group isomorphisms preserve uniform full inertia of additive
subgroups. -/]
theorem isUniformlyFullyInert_map_iff (e : G ≃* G') {H : Subgroup G} :
    (H.map e.toMonoidHom).IsUniformlyFullyInert ↔ H.IsUniformlyFullyInert := by
  have hrel : ∀ (A : Subgroup G) (ψ : G' →* G'),
      (A.map e.toMonoidHom).relIndex ((A.map e.toMonoidHom).map ψ) =
        A.relIndex (A.map (e.symm.toMonoidHom.comp (ψ.comp e.toMonoidHom))) := fun A ψ ↦ by
    have hmap : (A.map e.toMonoidHom).map ψ =
        (A.map (e.symm.toMonoidHom.comp (ψ.comp e.toMonoidHom))).map e.toMonoidHom := by
      ext y
      simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
    rw [hmap, Subgroup.relIndex_map_map_of_injective _ _ e.injective]
  simp only [Subgroup.isUniformlyFullyInert_def, Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ⟨fun h φ ↦ ?_, fun h ψ ↦ ?_⟩
  · have hψ := h (e.toMonoidHom.comp (φ.comp e.symm.toMonoidHom))
    rw [hrel H (e.toMonoidHom.comp (φ.comp e.symm.toMonoidHom))] at hψ
    have hcomp : e.symm.toMonoidHom.comp
        ((e.toMonoidHom.comp (φ.comp e.symm.toMonoidHom)).comp e.toMonoidHom) = φ := by
      ext x; simp
    rwa [hcomp] at hψ
  · rw [hrel H ψ]
    exact h (e.symm.toMonoidHom.comp (ψ.comp e.toMonoidHom))

end MulEquiv

namespace AddSubgroup

/-- An additive subgroup `H` of an abelian group `G` is fully invariant if and only if its
associated `ℤ`-submodule `H.toIntSubmodule` satisfies `Submodule.IsFullyInvariant`. -/
theorem isFullyInvariant_iff_toIntSubmodule {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    H.IsFullyInvariant ↔ H.toIntSubmodule.IsFullyInvariant := by
  rw [isFullyInvariant_iff_le_comap, Submodule.IsFullyInvariant]
  constructor
  · intro h f x hx
    exact h f.toAddMonoidHom hx
  · intro h φ x hx
    exact h φ.toIntLinearMap hx

end AddSubgroup
