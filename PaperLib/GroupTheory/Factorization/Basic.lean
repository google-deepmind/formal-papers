module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Complement.Local

import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Subgroup Permutability, Group Factorizations, and Coset-Fiber Decompositions

This module develops Frobenius subgroup permutability, global and local group factorizations
(`G = A B` and `H = A B`), coset-space bijections and transitive subgroup actions,
intersection-torsor multiplication fibers, cardinal and subgroup-index product formulas, Dedekind
intermediate subgroup restrictions, homomorphism functoriality, and domain-authentic witnesses on
`ℤ`, `DihedralGroup 4`, and `Equiv.Perm (Fin 3)`. Every structural construction carries
`@[to_additive]` and avoids ambient finiteness assumptions.

## Main declarations

- **Frobenius subgroup permutability**: `Subgroup.inv_mul_coe`, `Subgroup.commute_coe_iff_subset`,
  `Subgroup.coe_sup_eq_mul_iff_commute`, `Subgroup.exists_subgroup_coe_eq_mul_iff_commute`,
  `Subgroup.mul_self_coe_eq_iff_commute`, `Subgroup.commute_coe_tfae`,
  `Subgroup.commute_coe_of_le_normalizer_right`, `Subgroup.commute_coe_of_le_normalizer_left`.
- **Global and local factorizations**: `Subgroup.IsFactorization`, `AddSubgroup.IsFactorization`,
  `Subgroup.isFactorization_iff`, `Subgroup.isFactorization_iff_exists_mul_eq`,
  `Subgroup.IsFactorization.symm`, `Subgroup.IsFactorization.commute_coe`,
  `Subgroup.IsFactorization.sup_eq_top`, `Subgroup.IsFactorization.codisjoint`,
  `Subgroup.IsLocalFactorization`, `AddSubgroup.IsLocalFactorization`,
  `Subgroup.isLocalFactorization_iff`, `Subgroup.IsLocalFactorization.symm`,
  `Subgroup.IsLocalFactorization.commute_coe`, `Subgroup.IsLocalFactorization.sup_eq`,
  `Subgroup.isLocalFactorization_iff_isFactorization_subgroupOf`.
- **Exactness bridges**: `Subgroup.mul_injective_iff_disjoint`,
  `Subgroup.IsComplement'.isFactorization`,
  `Subgroup.isComplement'_iff_isFactorization_and_disjoint`,
  `Subgroup.IsLocalComplement.isLocalFactorization_of_commute`,
  `Subgroup.IsLocalComplement.isLocalFactorization`,
  `Subgroup.isLocalComplement_iff_isLocalFactorization_and_disjoint_of_commute`,
  `Subgroup.isLocalComplement_iff_isLocalFactorization_and_disjoint`.
- **Coset bijections, fiber torsors, and cardinal/index laws**:
  `Subgroup.quotientInfToQuotient`, `Subgroup.quotientInfToQuotient_def`,
  `Subgroup.quotientInfToQuotient_mk`, `Subgroup.quotientInfToQuotient_injective`,
  `Subgroup.surjective_quotientInfToQuotient_iff`, `Subgroup.bijective_quotientInfToQuotient_iff`,
  `Subgroup.isPretransitive_quotient_iff_isFactorization`, `Subgroup.isFactorization_tfae`,
  `Subgroup.IsFactorization.quotientInfEquiv`, `Subgroup.mulFiberEquiv`,
  `Subgroup.mulFiberEquiv_def`, `Subgroup.IsFactorization.prodEquiv`,
  `Subgroup.IsFactorization.fst_mul_snd_prodEquiv`, `Subgroup.IsFactorization.finite_iff`,
  `Subgroup.IsFactorization.cardinal_mk_mul_inf`, `Subgroup.IsFactorization.card_mul_card_inf`,
  `Subgroup.IsFactorization.index_right_eq_relIndex`,
  `Subgroup.IsFactorization.index_left_eq_relIndex`,
  `Subgroup.IsLocalFactorization.cardinal_mk_mul_inf`,
  `Subgroup.IsLocalFactorization.card_mul_card_inf`.
- **Dedekind restriction and functoriality**:
  `Subgroup.IsFactorization.isLocalFactorization_inf_right`,
  `Subgroup.IsFactorization.isLocalFactorization_inf_left`,
  `Subgroup.IsLocalFactorization.restrict_right`, `Subgroup.IsLocalFactorization.restrict_left`,
  `Subgroup.IsFactorization.map_of_surjective`, `Subgroup.IsFactorization.quotient`,
  `Subgroup.IsFactorization.of_map_of_ker_le_left`,
  `Subgroup.IsFactorization.of_map_of_ker_le_right`,
  `Subgroup.isFactorization_map_iff_of_surjective_of_ker_le_left`,
  `Subgroup.isFactorization_map_iff_of_surjective_of_ker_le_right`,
  `Subgroup.IsFactorization.comap_of_surjective`, `Subgroup.isFactorization_map_mulEquiv_iff`.
- **Domain-authentic witnesses**:
  `AddSubgroup.int_zmultiples_two_three_isFactorization_witness`,
  `Subgroup.dihedralGroup_four_isFactorization_not_disjoint_witness`,
  `Subgroup.perm_fin_three_swap_not_commute_and_not_isFactorization_witness`.

## References

* Jiawei He, *Skew-product groups of finite abelian $p$-groups*, arXiv:2609.38250 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace AddSubgroup

variable {G : Type*} [AddGroup G]

/-- Two additive subgroups `A, B ≤ G` form a *global factorization* of `G` (`G = A + B`) if their
pointwise sum covers `G`. -/
class IsFactorization (A B : AddSubgroup G) : Prop where
  /-- Pointwise sum of `A` and `B` equals `Set.univ`. -/
  add_eq_univ : (A : Set G) + (B : Set G) = Set.univ

/-- Additive subgroups `A, B ≤ G` form a *local factorization* of `H ≤ G` (`H = A + B` with
`A, B ≤ H`) if both lie in `H` and their pointwise sum equals `H`. -/
class IsLocalFactorization (A B H : AddSubgroup G) : Prop where
  /-- The left factor is contained in `H`. -/
  left_le : A ≤ H
  /-- The right factor is contained in `H`. -/
  right_le : B ≤ H
  /-- Pointwise sum of `A` and `B` equals the carrier of `H`. -/
  add_eq_coe : (A : Set G) + (B : Set G) = (H : Set G)

end AddSubgroup

namespace Subgroup

/-! ### 1. Frobenius Subgroup Permutability -/

section Permutability

variable {G : Type*} [Group G]

/-- Pointwise inversion reverses the product of two subgroup carriers: $(AB)^{-1} = BA$. -/
@[to_additive
  /-- Pointwise negation reverses the sum of two additive subgroup carriers: $-(A + B) = B + A$. -/]
theorem inv_mul_coe (A B : Subgroup G) :
    ((A : Set G) * (B : Set G))⁻¹ = (B : Set G) * (A : Set G) := by
  rw [mul_inv_rev, inv_coe_set, inv_coe_set]

/-- Two subgroups commute setwise ($AB = BA$) if and only if $BA \subseteq AB$. -/
@[to_additive
  /-- Two additive subgroups commute setwise ($A + B = B + A$) if and only if
  $B + A \subseteq A + B$. -/]
theorem commute_coe_iff_subset (A B : Subgroup G) :
    Commute (A : Set G) (B : Set G) ↔ (B : Set G) * (A : Set G) ⊆ (A : Set G) * (B : Set G) := by
  rw [commute_iff_eq]
  refine ⟨fun h ↦ h.symm.subset, fun h ↦ Set.Subset.antisymm ?_ h⟩
  calc (A : Set G) * (B : Set G)
      = ((B : Set G) * (A : Set G))⁻¹ := (inv_mul_coe B A).symm
    _ ⊆ ((A : Set G) * (B : Set G))⁻¹ := Set.inv_subset_inv.mpr h
    _ = (B : Set G) * (A : Set G) := inv_mul_coe A B

/-- **Frobenius criterion (join form)**: the carrier of $A \sqcup B$ equals $AB$ if and only if $A$
and $B$ commute setwise. -/
@[to_additive
  /-- **Frobenius criterion (join form)**: the carrier of $A \sqcup B$ equals $A + B$ if and only if
  $A$ and $B$ commute setwise. -/]
theorem coe_sup_eq_mul_iff_commute (A B : Subgroup G) :
    (↑(A ⊔ B) : Set G) = (A : Set G) * (B : Set G) ↔ Commute (A : Set G) (B : Set G) := by
  rw [commute_iff_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (A : Set G) * (B : Set G)
        = (↑(A ⊔ B) : Set G) := h.symm
      _ = (↑(A ⊔ B) : Set G)⁻¹ := inv_coe_set.symm
      _ = ((A : Set G) * (B : Set G))⁻¹ := by rw [h]
      _ = (B : Set G) * (A : Set G) := inv_mul_coe A B
  · rw [sup_eq_closure_mul]
    refine Set.Subset.antisymm (fun x hx ↦ ?_) subset_closure
    induction hx using closure_induction'' with
    | mem _ hx => exact hx
    | inv_mem y hy =>
      have hinv : y⁻¹ ∈ ((A : Set G) * (B : Set G))⁻¹ := Set.inv_mem_inv.mpr hy
      rwa [inv_mul_coe, ← h] at hinv
    | one => exact ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
    | mul u v _ _ ihu ihv =>
      have hmul : u * v ∈ ((A : Set G) * (B : Set G)) * ((A : Set G) * (B : Set G)) :=
        Set.mul_mem_mul ihu ihv
      rwa [mul_assoc, ← mul_assoc (B : Set G), ← h, mul_assoc (A : Set G), coe_mul_coe,
        ← mul_assoc, coe_mul_coe] at hmul

/-- **Frobenius criterion (subgroup existence form)**: $AB$ is the carrier of some subgroup of $G$
if and only if $A$ and $B$ commute setwise. -/
@[to_additive
  /-- **Frobenius criterion (subgroup existence form)**: $A + B$ is the carrier of some additive
  subgroup of $G$ if and only if $A$ and $B$ commute setwise. -/]
theorem exists_subgroup_coe_eq_mul_iff_commute (A B : Subgroup G) :
    (∃ H : Subgroup G, (H : Set G) = (A : Set G) * (B : Set G)) ↔
      Commute (A : Set G) (B : Set G) := by
  refine ⟨?_, fun h ↦ ⟨A ⊔ B, (coe_sup_eq_mul_iff_commute A B).mpr h⟩⟩
  rintro ⟨H, hH⟩
  rw [commute_iff_eq]
  calc (A : Set G) * (B : Set G)
      = (H : Set G) := hH.symm
    _ = (H : Set G)⁻¹ := inv_coe_set.symm
    _ = ((A : Set G) * (B : Set G))⁻¹ := by rw [hH]
    _ = (B : Set G) * (A : Set G) := inv_mul_coe A B

/-- **Frobenius criterion (idempotence form)**: $(AB)(AB) = AB$ if and only if $A$ and $B$ commute
setwise. -/
@[to_additive
  /-- **Frobenius criterion (idempotence form)**: $(A + B) + (A + B) = A + B$ if and only if $A$ and
  $B$ commute setwise. -/]
theorem mul_self_coe_eq_iff_commute (A B : Subgroup G) :
    ((A : Set G) * (B : Set G)) * ((A : Set G) * (B : Set G)) = (A : Set G) * (B : Set G) ↔
      Commute (A : Set G) (B : Set G) := by
  refine ⟨fun h ↦ (commute_coe_iff_subset A B).mpr ?_, fun h ↦ ?_⟩
  · calc (B : Set G) * (A : Set G)
        = (1 * (B : Set G)) * ((A : Set G) * 1) := by simp
      _ ⊆ ((A : Set G) * (B : Set G)) * ((A : Set G) * (B : Set G)) :=
          Set.mul_subset_mul
            (Set.mul_subset_mul (Set.singleton_subset_iff.mpr A.one_mem) Set.Subset.rfl)
            (Set.mul_subset_mul Set.Subset.rfl (Set.singleton_subset_iff.mpr B.one_mem))
      _ = (A : Set G) * (B : Set G) := h
  · rw [mul_assoc, ← mul_assoc (B : Set G), ← h.eq, mul_assoc (A : Set G), coe_mul_coe,
      ← mul_assoc, coe_mul_coe]

/-- Five-way equivalence of Frobenius's subgroup permutability conditions for `A, B ≤ G`. -/
theorem commute_coe_tfae (A B : Subgroup G) :
    List.TFAE
      [Commute (A : Set G) (B : Set G),
        (B : Set G) * (A : Set G) ⊆ (A : Set G) * (B : Set G),
        (↑(A ⊔ B) : Set G) = (A : Set G) * (B : Set G),
        ∃ H : Subgroup G, (H : Set G) = (A : Set G) * (B : Set G),
        ((A : Set G) * (B : Set G)) * ((A : Set G) * (B : Set G)) =
          (A : Set G) * (B : Set G)] := by
  tfae_have 1 ↔ 2 := commute_coe_iff_subset A B
  tfae_have 3 ↔ 1 := coe_sup_eq_mul_iff_commute A B
  tfae_have 4 ↔ 1 := exists_subgroup_coe_eq_mul_iff_commute A B
  tfae_have 5 ↔ 1 := mul_self_coe_eq_iff_commute A B
  tfae_finish

/-- If $A$ normalizes $B$, then $A$ and $B$ commute setwise. -/
@[to_additive /-- If $A$ normalizes $B$, then $A$ and $B$ commute setwise. -/]
theorem commute_coe_of_le_normalizer_right {A B : Subgroup G} (h : A ≤ normalizer B) :
    Commute (A : Set G) (B : Set G) :=
  (coe_sup_eq_mul_iff_commute A B).mp (coe_mul_of_left_le_normalizer_right A B h)

/-- If $B$ normalizes $A$, then $A$ and $B$ commute setwise. -/
@[to_additive /-- If $B$ normalizes $A$, then $A$ and $B$ commute setwise. -/]
theorem commute_coe_of_le_normalizer_left {A B : Subgroup G} (h : B ≤ normalizer A) :
    Commute (A : Set G) (B : Set G) :=
  (coe_sup_eq_mul_iff_commute A B).mp (coe_mul_of_right_le_normalizer_left A B h)

end Permutability

/-! ### 2. Global and Local Factorizations, and Exactness Bridges -/

section Factorizations

variable {G : Type*} [Group G]

/-- Two subgroups `A, B ≤ G` form a *global factorization* of `G` (`G = A B`) if their pointwise
product covers `G`. -/
@[to_additive]
class IsFactorization (A B : Subgroup G) : Prop where
  /-- Pointwise product of `A` and `B` equals `Set.univ`. -/
  mul_eq_univ : (A : Set G) * (B : Set G) = Set.univ

/-- Subgroups `A, B ≤ G` form a *local factorization* of `H ≤ G` (`H = A B` with `A, B ≤ H`) if both
lie in `H` and their pointwise product equals `H`. -/
@[to_additive]
class IsLocalFactorization (A B H : Subgroup G) : Prop where
  /-- The left factor is contained in `H`. -/
  left_le : A ≤ H
  /-- The right factor is contained in `H`. -/
  right_le : B ≤ H
  /-- Pointwise product of `A` and `B` equals the carrier of `H`. -/
  mul_eq_coe : (A : Set G) * (B : Set G) = (H : Set G)

/-- Defining pointwise-product characterization of `Subgroup.IsFactorization`. -/
@[to_additive /-- Defining pointwise-sum characterization of `AddSubgroup.IsFactorization`. -/]
theorem isFactorization_iff {A B : Subgroup G} :
    A.IsFactorization B ↔ (A : Set G) * (B : Set G) = Set.univ :=
  ⟨fun h ↦ h.mul_eq_univ, fun h ↦ ⟨h⟩⟩

/-- Elementwise decomposition characterization of `Subgroup.IsFactorization`. -/
@[to_additive /-- Elementwise decomposition characterization of `AddSubgroup.IsFactorization`. -/]
theorem isFactorization_iff_exists_mul_eq {A B : Subgroup G} :
    A.IsFactorization B ↔ ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  rw [isFactorization_iff, Set.eq_univ_iff_forall]
  simp [Set.mem_mul]

/-- Every element of `G` decomposes as `a * b` (`a ∈ A`, `b ∈ B`) in a global factorization. -/
@[to_additive
  /-- Every element of `G` decomposes as `a + b` (`a ∈ A`, `b ∈ B`) in a global additive
  factorization. -/]
theorem IsFactorization.exists_mul_eq {A B : Subgroup G} (h : A.IsFactorization B) (g : G) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = g :=
  isFactorization_iff_exists_mul_eq.mp h g

/-- Global group factorization is symmetric: if $G = AB$, then $G = BA$. -/
@[to_additive /-- Global additive factorization is symmetric: if $G = A + B$, then $G = B + A$. -/]
theorem IsFactorization.symm {A B : Subgroup G} (h : A.IsFactorization B) :
    B.IsFactorization A :=
  ⟨by rw [← inv_mul_coe A B, h.mul_eq_univ, Set.inv_univ]⟩

/-- Symmetry equivalence for `Subgroup.IsFactorization`. -/
@[to_additive /-- Symmetry equivalence for `AddSubgroup.IsFactorization`. -/]
theorem isFactorization_comm {A B : Subgroup G} :
    A.IsFactorization B ↔ B.IsFactorization A :=
  ⟨IsFactorization.symm, IsFactorization.symm⟩

/-- Factors in a global factorization commute setwise ($AB = BA$). -/
@[to_additive /-- Factors in a global additive factorization commute setwise ($A + B = B + A$). -/]
theorem IsFactorization.commute_coe {A B : Subgroup G} (h : A.IsFactorization B) :
    Commute (A : Set G) (B : Set G) := by
  rw [commute_iff_eq, h.mul_eq_univ, h.symm.mul_eq_univ]

/-- Factors in a global factorization generate the ambient group: $A \sqcup B = \top$. -/
@[to_additive /-- Factors in a global additive factorization generate the ambient group:
$A \sqcup B = \top$. -/]
theorem IsFactorization.sup_eq_top {A B : Subgroup G} (h : A.IsFactorization B) :
    A ⊔ B = ⊤ := by
  rw [sup_eq_closure_mul, h.mul_eq_univ, closure_univ]

/-- Factors in a global factorization are codisjoint in the subgroup lattice. -/
@[to_additive /-- Factors in a global additive factorization are codisjoint in the additive subgroup
lattice. -/]
theorem IsFactorization.codisjoint {A B : Subgroup G} (h : A.IsFactorization B) :
    Codisjoint A B :=
  codisjoint_iff.mpr h.sup_eq_top

@[to_additive (attr := simp)]
theorem isFactorization_top_left (B : Subgroup G) : (⊤ : Subgroup G).IsFactorization B :=
  ⟨Set.eq_univ_of_forall fun g ↦ ⟨g, trivial, 1, B.one_mem, mul_one g⟩⟩

@[to_additive (attr := simp)]
theorem isFactorization_top_right (A : Subgroup G) : A.IsFactorization ⊤ :=
  (isFactorization_top_left A).symm

@[to_additive (attr := simp)]
theorem isFactorization_bot_left {B : Subgroup G} :
    (⊥ : Subgroup G).IsFactorization B ↔ B = ⊤ := by
  simp [isFactorization_iff, coe_eq_univ]

@[to_additive (attr := simp)]
theorem isFactorization_bot_right {A : Subgroup G} :
    A.IsFactorization ⊥ ↔ A = ⊤ := by
  rw [isFactorization_comm, isFactorization_bot_left]

@[to_additive (attr := simp)]
theorem isFactorization_self {A : Subgroup G} :
    A.IsFactorization A ↔ A = ⊤ := by
  rw [isFactorization_iff, coe_mul_coe, coe_eq_univ]

/-- Defining conjunction characterization of `Subgroup.IsLocalFactorization`. -/
@[to_additive /-- Defining conjunction characterization of `AddSubgroup.IsLocalFactorization`. -/]
theorem isLocalFactorization_iff {A B H : Subgroup G} :
    A.IsLocalFactorization B H ↔ A ≤ H ∧ B ≤ H ∧ (A : Set G) * (B : Set G) = (H : Set G) :=
  ⟨fun h ↦ ⟨h.left_le, h.right_le, h.mul_eq_coe⟩, fun ⟨hA, hB, hmul⟩ ↦ ⟨hA, hB, hmul⟩⟩

/-- Every element of `H` decomposes as `a * b` (`a ∈ A`, `b ∈ B`) in a local factorization. -/
@[to_additive
  /-- Every element of `H` decomposes as `a + b` (`a ∈ A`, `b ∈ B`) in a local additive
  factorization. -/]
theorem IsLocalFactorization.exists_mul_eq {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) {x : G} (hx : x ∈ H) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  have hx' : x ∈ (A : Set G) * (B : Set G) := by rwa [h.mul_eq_coe]
  simpa only [Set.mem_mul, SetLike.mem_coe] using hx'

/-- Local group factorization is symmetric: if `A` and `B` locally factor `H`, so do `B` and `A`. -/
@[to_additive /-- Local additive factorization is symmetric. -/]
theorem IsLocalFactorization.symm {A B H : Subgroup G} (h : A.IsLocalFactorization B H) :
    B.IsLocalFactorization A H :=
  ⟨h.right_le, h.left_le, by rw [← inv_mul_coe A B, h.mul_eq_coe, inv_coe_set]⟩

/-- Symmetry equivalence for `Subgroup.IsLocalFactorization`. -/
@[to_additive /-- Symmetry equivalence for `AddSubgroup.IsLocalFactorization`. -/]
theorem isLocalFactorization_comm {A B H : Subgroup G} :
    A.IsLocalFactorization B H ↔ B.IsLocalFactorization A H :=
  ⟨IsLocalFactorization.symm, IsLocalFactorization.symm⟩

/-- Factors in a local factorization commute setwise ($AB = BA$). -/
@[to_additive /-- Factors in a local additive factorization commute setwise ($A + B = B + A$). -/]
theorem IsLocalFactorization.commute_coe {A B H : Subgroup G} (h : A.IsLocalFactorization B H) :
    Commute (A : Set G) (B : Set G) := by
  rw [commute_iff_eq, h.mul_eq_coe, h.symm.mul_eq_coe]

/-- Factors in a local factorization of `H` have join equal to `H`: $A \sqcup B = H$. -/
@[to_additive /-- Factors in a local additive factorization of `H` have join equal to `H`. -/]
theorem IsLocalFactorization.sup_eq {A B H : Subgroup G} (h : A.IsLocalFactorization B H) :
    A ⊔ B = H := by
  rw [sup_eq_closure_mul, h.mul_eq_coe, closure_eq]

@[to_additive (attr := simp)]
theorem isLocalFactorization_top_iff {A B : Subgroup G} :
    A.IsLocalFactorization B ⊤ ↔ A.IsFactorization B := by
  simp [isLocalFactorization_iff, isFactorization_iff]

@[to_additive (attr := simp)]
theorem isLocalFactorization_bot_left {B H : Subgroup G} :
    (⊥ : Subgroup G).IsLocalFactorization B H ↔ B = H := by
  refine ⟨fun h ↦ SetLike.coe_injective (by simpa using h.mul_eq_coe), ?_⟩
  rintro rfl
  exact ⟨bot_le, le_rfl, by simp⟩

@[to_additive (attr := simp)]
theorem isLocalFactorization_bot_right {A H : Subgroup G} :
    A.IsLocalFactorization ⊥ H ↔ A = H := by
  rw [isLocalFactorization_comm, isLocalFactorization_bot_left]

/-- `H` forms a left local factor of `H` with `B` if and only if `B ≤ H`. -/
@[to_additive /-- `H` forms a left local factor of `H` with `B` if and only if `B ≤ H`. -/]
theorem isLocalFactorization_self_left_iff {B H : Subgroup G} :
    H.IsLocalFactorization B H ↔ B ≤ H :=
  ⟨fun h ↦ h.right_le, fun hBH ↦
    ⟨le_rfl, hBH, Set.Subset.antisymm (mul_subset Set.Subset.rfl hBH) fun x hx ↦
      ⟨x, hx, 1, B.one_mem, mul_one x⟩⟩⟩

/-- `H` forms a right local factor of `H` with `A` if and only if `A ≤ H`. -/
@[to_additive /-- `H` forms a right local factor of `H` with `A` if and only if `A ≤ H`. -/]
theorem isLocalFactorization_self_right_iff {A H : Subgroup G} :
    A.IsLocalFactorization H H ↔ A ≤ H := by
  rw [isLocalFactorization_comm, isLocalFactorization_self_left_iff]

/-- Local-to-global bridge: for `A ≤ H` and `B ≤ H`, `A` and `B` locally factor `H` in `G` if and
only if `A.subgroupOf H` and `B.subgroupOf H` globally factor `H`. -/
@[to_additive
  /-- Local-to-global bridge: for `A ≤ H` and `B ≤ H`, `A` and `B` locally factor `H` in `G` if and
  only if `A.addSubgroupOf H` and `B.addSubgroupOf H` globally factor `H`. -/]
theorem isLocalFactorization_iff_isFactorization_subgroupOf {A B H : Subgroup G}
    (hAH : A ≤ H) (hBH : B ≤ H) :
    A.IsLocalFactorization B H ↔ (A.subgroupOf H).IsFactorization (B.subgroupOf H) := by
  rw [isLocalFactorization_iff, and_iff_right hAH, and_iff_right hBH,
    isFactorization_iff_exists_mul_eq]
  refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hx' : x ∈ (A : Set G) * (B : Set G) := by rwa [h]
    rcases Set.mem_mul.mp hx' with ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, hAH ha⟩, ha, ⟨b, hBH hb⟩, hb, rfl⟩
  · refine Set.Subset.antisymm (mul_subset hAH hBH) fun x hx ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ := h ⟨x, hx⟩
    exact ⟨a.val, ha, b.val, hb, congrArg Subtype.val hab⟩

/-- View a local factorization of `H` as a global factorization inside `H`. -/
@[to_additive /-- View a local additive factorization of `H` as a global factorization in `H`. -/]
theorem IsLocalFactorization.isFactorization_subgroupOf {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) :
    (A.subgroupOf H).IsFactorization (B.subgroupOf H) :=
  (isLocalFactorization_iff_isFactorization_subgroupOf h.left_le h.right_le).mp h

/-- Multiplication `(a, b) ↦ a * b` on `A × B` is injective if and only if `Disjoint A B`. -/
@[to_additive
  /-- Addition `(a, b) ↦ a + b` on `A × B` is injective if and only if `Disjoint A B`. -/]
theorem mul_injective_iff_disjoint {A B : Subgroup G} :
    Function.Injective (fun x : A × B ↦ (x.1 : G) * x.2) ↔ Disjoint A B := by
  refine ⟨fun hinj ↦ disjoint_iff_inf_le.mpr fun g ⟨hgA, hgB⟩ ↦ ?_, mul_injective_of_disjoint⟩
  have heq : (⟨⟨g, hgA⟩, ⟨g⁻¹, B.inv_mem hgB⟩⟩ : A × B) = (1, 1) := hinj (by simp)
  exact mem_bot.mpr (Subtype.ext_iff.mp (Prod.ext_iff.mp heq).1)

/-- Every exact complement pair `A.IsComplement' B` forms a global factorization of `G`. -/
@[to_additive /-- Every exact additive complement pair forms a global factorization of `G`. -/]
theorem IsComplement'.isFactorization {A B : Subgroup G} (h : A.IsComplement' B) :
    A.IsFactorization B :=
  ⟨IsComplement.mul_eq h⟩

/-- **Exactness characterization (global)**: without any finiteness hypothesis on `G`, `A` and `B`
are exact complements (`A.IsComplement' B`) if and only if they form a global factorization of `G`
and intersect trivially (`Disjoint A B`). -/
@[to_additive
  /-- **Exactness characterization (global)**: without any finiteness hypothesis on `G`, `A` and `B`
  are exact additive complements (`A.IsComplement' B`) if and only if they form a global
  factorization of `G` and intersect trivially (`Disjoint A B`). -/]
theorem isComplement'_iff_isFactorization_and_disjoint {A B : Subgroup G} :
    A.IsComplement' B ↔ A.IsFactorization B ∧ Disjoint A B := by
  rw [isComplement'_def, isComplement_iff_bijective, Function.Bijective,
    mul_injective_iff_disjoint, isFactorization_iff_exists_mul_eq, and_comm]
  refine and_congr_left' ⟨fun hsurj g ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := hsurj g
    exact ⟨a.val, a.property, b.val, b.property, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h g
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- If `A.IsLocalComplement B H` holds and `A` and `B` commute setwise, then `A` and `B` locally
factor `H`. -/
theorem IsLocalComplement.isLocalFactorization_of_commute {A B H : Subgroup G}
    (h : A.IsLocalComplement B H) (hc : Commute (A : Set G) (B : Set G)) :
    A.IsLocalFactorization B H :=
  ⟨h.left_le, h.right_le, by rw [← (coe_sup_eq_mul_iff_commute A B).mpr hc, h.sup_eq]⟩

/-- When `A` is normal in `G`, every local complement `A.IsLocalComplement B H` is a local
factorization of `H`. -/
theorem IsLocalComplement.isLocalFactorization {A B H : Subgroup G} [A.Normal]
    (h : A.IsLocalComplement B H) : A.IsLocalFactorization B H :=
  h.isLocalFactorization_of_commute (commute_coe_of_le_normalizer_left le_normalizer_of_normal)

/-- **Exactness characterization (local, commuting factors)**: when `A` and `B` commute setwise,
`A.IsLocalComplement B H` holds if and only if `A.IsLocalFactorization B H` and `Disjoint A B`. -/
theorem isLocalComplement_iff_isLocalFactorization_and_disjoint_of_commute {A B H : Subgroup G}
    (hc : Commute (A : Set G) (B : Set G)) :
    A.IsLocalComplement B H ↔ A.IsLocalFactorization B H ∧ Disjoint A B :=
  ⟨fun h ↦ ⟨h.isLocalFactorization_of_commute hc, h.disjoint⟩,
    fun ⟨hf, hd⟩ ↦ ⟨disjoint_iff.mp hd, hf.sup_eq⟩⟩

/-- **Exactness characterization (local, normal factor)**: when `A` is normal in `G`,
`A.IsLocalComplement B H` holds if and only if `A.IsLocalFactorization B H` and `Disjoint A B`. -/
theorem isLocalComplement_iff_isLocalFactorization_and_disjoint {A B H : Subgroup G} [A.Normal] :
    A.IsLocalComplement B H ↔ A.IsLocalFactorization B H ∧ Disjoint A B :=
  isLocalComplement_iff_isLocalFactorization_and_disjoint_of_commute
    (commute_coe_of_le_normalizer_left le_normalizer_of_normal)

end Factorizations

/-! ### 3. Coset Bijection, Transitive Action, Fiber Torsors, and Cardinal/Index Laws -/

section CosetAndFiber

variable {G : Type*} [Group G]

/-- Canonical representative-independent map from left cosets of `A ⊓ B` in `A` to left cosets of
`B` in `G`, induced by the inclusion `A → G`. -/
@[to_additive
  /-- Canonical representative-independent map from left cosets of `A ⊓ B` in `A` to left cosets of
  `B` in `G`, induced by the inclusion `A → G`. -/]
def quotientInfToQuotient (A B : Subgroup G) : A ⧸ (A ⊓ B).subgroupOf A → G ⧸ B :=
  Quotient.map' (fun a : A ↦ (a : G)) fun a₁ a₂ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact (mem_subgroupOf.mp h).2

/-- Explicit formula for `Subgroup.quotientInfToQuotient` via `Quotient.map'`. -/
@[to_additive /-- Explicit formula for `AddSubgroup.quotientInfToQuotient` via `Quotient.map'`. -/]
theorem quotientInfToQuotient_def (A B : Subgroup G) :
    quotientInfToQuotient A B =
      Quotient.map' (fun a : A ↦ (a : G)) fun a₁ a₂ h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        exact (mem_subgroupOf.mp h).2 := by
  rw [quotientInfToQuotient]

@[to_additive (attr := simp, grind =)]
theorem quotientInfToQuotient_mk (A B : Subgroup G) (a : A) :
    quotientInfToQuotient A B (a : A ⧸ (A ⊓ B).subgroupOf A) = ((a : G) : G ⧸ B) := by
  rw [quotientInfToQuotient_def]
  rfl

/-- `Subgroup.quotientInfToQuotient A B` is unconditionally injective for any subgroups
`A, B ≤ G`. -/
@[to_additive
  /-- `AddSubgroup.quotientInfToQuotient A B` is unconditionally injective for any additive
  subgroups `A, B ≤ G`. -/]
theorem quotientInfToQuotient_injective (A B : Subgroup G) :
    Function.Injective (quotientInfToQuotient A B) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with | h a₁ =>
  induction q₂ using Quotient.inductionOn with | h a₂ =>
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply, mem_subgroupOf]
  exact ⟨(a₁⁻¹ * a₂).property, QuotientGroup.leftRel_apply.mp (Quotient.exact' hq)⟩

/-- `quotientInfToQuotient A B` is surjective onto `G ⧸ B` if and only if `G = A B`. -/
@[to_additive
  /-- `quotientInfToQuotient A B` is surjective onto `G ⧸ B` if and only if `G = A + B`. -/]
theorem surjective_quotientInfToQuotient_iff {A B : Subgroup G} :
    Function.Surjective (quotientInfToQuotient A B) ↔ A.IsFactorization B := by
  rw [isFactorization_iff_exists_mul_eq]
  refine ⟨fun h g ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h (g : G ⧸ B)
    induction q using Quotient.inductionOn with | h a =>
    have hb : (a : G)⁻¹ * g ∈ B := QuotientGroup.eq.mp hq
    exact ⟨a.val, a.property, (a : G)⁻¹ * g, hb, mul_inv_cancel_left a.val g⟩
  · induction q using Quotient.inductionOn with | h g =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h g
    refine ⟨((⟨a, ha⟩ : A) : A ⧸ (A ⊓ B).subgroupOf A), ?_⟩
    rw [quotientInfToQuotient_mk]
    exact QuotientGroup.eq.mpr (by simpa using B.inv_mem (B.inv_mem hb))

/-- `quotientInfToQuotient A B` is bijective if and only if `G = A B`. -/
@[to_additive
  /-- `quotientInfToQuotient A B` is bijective if and only if `G = A + B`. -/]
theorem bijective_quotientInfToQuotient_iff {A B : Subgroup G} :
    Function.Bijective (quotientInfToQuotient A B) ↔ A.IsFactorization B :=
  ⟨fun h ↦ surjective_quotientInfToQuotient_iff.mp h.2,
    fun h ↦ ⟨quotientInfToQuotient_injective A B, surjective_quotientInfToQuotient_iff.mpr h⟩⟩

/-- Left translation by `A` on the coset space `G ⧸ B` is pretransitive if and only if `G = A B`. -/
@[to_additive
  /-- Left translation by `A` on the coset space `G ⧸ B` is pretransitive if and only if
  `G = A + B`. -/]
theorem isPretransitive_quotient_iff_isFactorization {A B : Subgroup G} :
    MulAction.IsPretransitive A (G ⧸ B) ↔ A.IsFactorization B := by
  rw [MulAction.isPretransitive_iff, isFactorization_iff_exists_mul_eq]
  refine ⟨fun h g ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h ((1 : G) : G ⧸ B) (g : G ⧸ B)
    have hmem : (a : G)⁻¹ * g ∈ B := QuotientGroup.eq.mp (by simpa [Subgroup.smul_def] using ha)
    exact ⟨a.val, a.property, (a : G)⁻¹ * g, hmem, mul_inv_cancel_left a.val g⟩
  · induction x using Quotient.inductionOn with | h x₀ =>
    induction y using Quotient.inductionOn with | h y₀ =>
    obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := h x₀
    obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := h y₀
    refine ⟨⟨a₂ * a₁⁻¹, A.mul_mem ha₂ (A.inv_mem ha₁)⟩, ?_⟩
    change ((a₂ * a₁⁻¹ * x₀ : G) : G ⧸ B) = (y₀ : G ⧸ B)
    apply QuotientGroup.eq.mpr
    have hcalc : (a₂ * a₁⁻¹ * x₀)⁻¹ * y₀ = b₁⁻¹ * b₂ := by rw [← h1, ← h2]; simp [mul_assoc]
    exact hcalc ▸ B.mul_mem (B.inv_mem hb₁) hb₂

/-- Five-way equivalence characterizing global subgroup factorizations via pointwise products,
symmetry, coset surjectivity, coset bijectivity, and transitive action on `G ⧸ B`. -/
theorem isFactorization_tfae (A B : Subgroup G) :
    List.TFAE
      [A.IsFactorization B,
        B.IsFactorization A,
        Function.Surjective (quotientInfToQuotient A B),
        Function.Bijective (quotientInfToQuotient A B),
        MulAction.IsPretransitive A (G ⧸ B)] := by
  tfae_have 1 ↔ 2 := isFactorization_comm
  tfae_have 3 ↔ 1 := surjective_quotientInfToQuotient_iff
  tfae_have 4 ↔ 1 := bijective_quotientInfToQuotient_iff
  tfae_have 5 ↔ 1 := isPretransitive_quotient_iff_isFactorization
  tfae_finish

/-- Bundled coset equivalence `A ⧸ (A ⊓ B).subgroupOf A ≃ G ⧸ B` induced by a global factorization
`G = A B`. -/
@[to_additive
  /-- Bundled coset equivalence `A ⧸ (A ⊓ B).addSubgroupOf A ≃ G ⧸ B` induced by a global additive
  factorization `G = A + B`. -/]
noncomputable def IsFactorization.quotientInfEquiv {A B : Subgroup G} (h : A.IsFactorization B) :
    A ⧸ (A ⊓ B).subgroupOf A ≃ G ⧸ B :=
  Equiv.ofBijective (quotientInfToQuotient A B) (bijective_quotientInfToQuotient_iff.mpr h)

@[to_additive (attr := simp, grind =)]
theorem IsFactorization.quotientInfEquiv_apply {A B : Subgroup G} (h : A.IsFactorization B)
    (q : A ⧸ (A ⊓ B).subgroupOf A) :
    h.quotientInfEquiv q = quotientInfToQuotient A B q := by
  rw [quotientInfEquiv, Equiv.ofBijective_apply]

/-- Evaluating `IsFactorization.quotientInfEquiv` on the class of `a : A` gives `(a : G ⧸ B)`. -/
@[to_additive /-- Evaluating `AddSubgroup.IsFactorization.quotientInfEquiv` on `a : A`. -/]
theorem IsFactorization.quotientInfEquiv_mk {A B : Subgroup G} (h : A.IsFactorization B) (a : A) :
    h.quotientInfEquiv (a : A ⧸ (A ⊓ B).subgroupOf A) = ((a : G) : G ⧸ B) := by
  simp

@[to_additive (attr := simp)]
theorem IsFactorization.quotientInfToQuotient_quotientInfEquiv_symm {A B : Subgroup G}
    (h : A.IsFactorization B) (q : G ⧸ B) :
    quotientInfToQuotient A B (h.quotientInfEquiv.symm q) = q := by
  simpa only [quotientInfEquiv_apply] using h.quotientInfEquiv.apply_symm_apply q

/-- Explicit intersection-torsor bijection between `↥(A ⊓ B)` and the multiplication fiber over
`a₀ * b₀` in `A × B` for any base decomposition `(a₀, b₀) ∈ A × B`, sending `d ∈ A ⊓ B` to
`(a₀ * d, d⁻¹ * b₀)` with inverse `p ↦ a₀⁻¹ * p.1`. -/
@[to_additive
  /-- Explicit intersection-torsor bijection between `↥(A ⊓ B)` and the addition fiber over
  `a₀ + b₀` in `A × B` for any base decomposition `(a₀, b₀) ∈ A × B`, sending `d ∈ A ⊓ B` to
  `(a₀ + d, -d + b₀)` with inverse `p ↦ -a₀ + p.1`. -/]
def mulFiberEquiv {A B : Subgroup G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) :
    ↥(A ⊓ B) ≃ {p : A × B // (p.1 : G) * p.2 = a₀ * b₀} where
  toFun d :=
    ⟨(⟨a₀ * d, A.mul_mem ha₀ d.property.1⟩, ⟨(d : G)⁻¹ * b₀,
      B.mul_mem (B.inv_mem d.property.2) hb₀⟩), by
      simp [mul_assoc]⟩
  invFun p :=
    ⟨a₀⁻¹ * p.val.1, A.mul_mem (A.inv_mem ha₀) p.val.1.property, by
      have heq : a₀⁻¹ * (p.val.1 : G) = b₀ * (p.val.2 : G)⁻¹ := by
        calc a₀⁻¹ * (p.val.1 : G)
            = a₀⁻¹ * ((p.val.1 : G) * p.val.2) * (p.val.2 : G)⁻¹ := by simp [mul_assoc]
          _ = a₀⁻¹ * (a₀ * b₀) * (p.val.2 : G)⁻¹ := by rw [p.property]
          _ = b₀ * (p.val.2 : G)⁻¹ := by simp
      exact heq ▸ B.mul_mem hb₀ (B.inv_mem p.val.2.property)⟩
  left_inv d := Subtype.ext (inv_mul_cancel_left a₀ d)
  right_inv p := Subtype.ext <| Prod.ext (Subtype.ext (mul_inv_cancel_left a₀ p.val.1)) <|
    Subtype.ext <| by
      have hp : a₀ * b₀ = (p.val.1 : G) * p.val.2 := p.property.symm
      calc ((a₀⁻¹ * (p.val.1 : G))⁻¹ * b₀ : G)
          = (p.val.1 : G)⁻¹ * (a₀ * b₀) := by simp [mul_assoc]
        _ = (p.val.1 : G)⁻¹ * ((p.val.1 : G) * p.val.2) := congrArg ((p.val.1 : G)⁻¹ * ·) hp
        _ = p.val.2 := inv_mul_cancel_left (p.val.1 : G) p.val.2

/-- Explicit formula for `Subgroup.mulFiberEquiv` on elements of `A ⊓ B`. -/
@[to_additive /-- Explicit formula for `AddSubgroup.addFiberEquiv` on elements of `A ⊓ B`. -/]
theorem mulFiberEquiv_def {A B : Subgroup G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (d : ↥(A ⊓ B)) :
    mulFiberEquiv ha₀ hb₀ d =
      ⟨(⟨a₀ * d, A.mul_mem ha₀ d.property.1⟩, ⟨(d : G)⁻¹ * b₀,
        B.mul_mem (B.inv_mem d.property.2) hb₀⟩), by
        simp [mul_assoc]⟩ := by
  rw [mulFiberEquiv]
  rfl

@[to_additive (attr := simp, grind =)]
theorem coe_fst_mulFiberEquiv {A B : Subgroup G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (d : ↥(A ⊓ B)) :
    (((mulFiberEquiv ha₀ hb₀ d).val.1 : A) : G) = a₀ * d := by
  rw [mulFiberEquiv_def]

@[to_additive (attr := simp, grind =)]
theorem coe_snd_mulFiberEquiv {A B : Subgroup G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (d : ↥(A ⊓ B)) :
    (((mulFiberEquiv ha₀ hb₀ d).val.2 : B) : G) = (d : G)⁻¹ * b₀ := by
  rw [mulFiberEquiv_def]

@[to_additive (attr := simp, grind =)]
theorem coe_mulFiberEquiv_symm {A B : Subgroup G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (p : {p : A × B // (p.1 : G) * p.2 = a₀ * b₀}) :
    ((mulFiberEquiv ha₀ hb₀).symm p : G) = a₀⁻¹ * p.val.1 := by
  rw [mulFiberEquiv]
  rfl

/-- Bundled global fiber-product bijection `G × ↥(A ⊓ B) ≃ A × B` associated to a factorization
`G = A B`, fibering multiplication `(a, b) ↦ a * b` over `G` with uniform torsor fiber `A ⊓ B`. -/
@[to_additive
  /-- Bundled global fiber-sum bijection `G × ↥(A ⊓ B) ≃ A × B` associated to an additive
  factorization `G = A + B`, fibering addition `(a, b) ↦ a + b` over `G` with uniform torsor fiber
  `A ⊓ B`. -/]
noncomputable def IsFactorization.prodEquiv {A B : Subgroup G} (h : A.IsFactorization B) :
    G × ↥(A ⊓ B) ≃ A × B :=
  (Equiv.sigmaEquivProd G ↥(A ⊓ B)).symm.trans <|
    (Equiv.sigmaCongrRight fun g ↦
      let ha := (h.exists_mul_eq g).choose_spec
      let hb := ha.2.choose_spec
      (mulFiberEquiv ha.1 hb.1).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hb.2])).trans
      (Equiv.sigmaFiberEquiv fun p : A × B ↦ (p.1 : G) * p.2)

@[to_additive (attr := simp)]
theorem IsFactorization.fst_prodEquiv_symm {A B : Subgroup G} (h : A.IsFactorization B)
    (p : A × B) :
    (h.prodEquiv.symm p).1 = (p.1 : G) * p.2 := by
  rw [prodEquiv]
  rfl

@[to_additive (attr := simp, grind =)]
theorem IsFactorization.fst_mul_snd_prodEquiv {A B : Subgroup G} (h : A.IsFactorization B)
    (x : G × ↥(A ⊓ B)) :
    ((h.prodEquiv x).1 : G) * (h.prodEquiv x).2 = x.1 := by
  simpa only [fst_prodEquiv_symm] using congrArg Prod.fst (h.prodEquiv.symm_apply_apply x)

/-- Under a global factorization `G = A B`, `G` is finite if and only if both `A` and `B` are
finite. -/
@[to_additive
  /-- Under a global additive factorization `G = A + B`, `G` is finite if and only if both `A` and
  `B` are finite. -/]
theorem IsFactorization.finite_iff {A B : Subgroup G} (h : A.IsFactorization B) :
    Finite G ↔ Finite A ∧ Finite B := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  have _ : Finite (G × ↥(A ⊓ B)) := Finite.of_equiv (A × B) h.prodEquiv.symm
  exact Finite.of_injective (fun g : G ↦ (g, (1 : ↥(A ⊓ B)))) fun _ _ hxy ↦ congrArg Prod.fst hxy

/-- **Unconditional cardinal product formula**: if `G = A B`, then
`#G * #(A ⊓ B) = #A * #B` in `Cardinal` with zero finiteness assumptions. -/
@[to_additive cardinal_mk_mul_inf
  /-- **Unconditional cardinal product formula**: if `G = A + B`, then
  `#G * #(A ⊓ B) = #A * #B` in `Cardinal` with zero finiteness assumptions. -/]
theorem IsFactorization.cardinal_mk_mul_inf {A B : Subgroup G} (h : A.IsFactorization B) :
    Cardinal.mk G * Cardinal.mk ↥(A ⊓ B) = Cardinal.mk A * Cardinal.mk B := by
  simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mk_congr h.prodEquiv

/-- **Unconditional `Nat.card` product formula**: if `G = A B`, then
`Nat.card G * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B` (including infinite cases where both
sides evaluate to `0`). -/
@[to_additive card_mul_card_inf
  /-- **Unconditional `Nat.card` product formula**: if `G = A + B`, then
  `Nat.card G * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B`. -/]
theorem IsFactorization.card_mul_card_inf {A B : Subgroup G} (h : A.IsFactorization B) :
    Nat.card G * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  simpa only [Nat.card_prod] using Nat.card_congr h.prodEquiv

/-- If `G = A B`, then `[G : B] = [A : A ⊓ B]` unconditionally in `ℕ`. -/
@[to_additive /-- If `G = A + B`, then `[G : B] = [A : A ⊓ B]` unconditionally in `ℕ`. -/]
theorem IsFactorization.index_right_eq_relIndex {A B : Subgroup G} (h : A.IsFactorization B) :
    B.index = (A ⊓ B).relIndex A :=
  Nat.card_congr h.quotientInfEquiv.symm

/-- If `G = A B`, then `[G : A] = [B : A ⊓ B]` unconditionally in `ℕ`. -/
@[to_additive /-- If `G = A + B`, then `[G : A] = [B : A ⊓ B]` unconditionally in `ℕ`. -/]
theorem IsFactorization.index_left_eq_relIndex {A B : Subgroup G} (h : A.IsFactorization B) :
    A.index = (A ⊓ B).relIndex B :=
  inf_comm A B ▸ h.symm.index_right_eq_relIndex

/-- **Local cardinal product formula**: if `A` and `B` locally factor `H ≤ G`, then
`#H * #(A ⊓ B) = #A * #B` in `Cardinal` unconditionally. -/
@[to_additive cardinal_mk_mul_inf
  /-- **Local cardinal product formula**: if `A` and `B` locally factor `H ≤ G`, then
  `#H * #(A ⊓ B) = #A * #B` in `Cardinal` unconditionally. -/]
theorem IsLocalFactorization.cardinal_mk_mul_inf {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) :
    Cardinal.mk H * Cardinal.mk ↥(A ⊓ B) = Cardinal.mk A * Cardinal.mk B := by
  have hglobal := h.isFactorization_subgroupOf.cardinal_mk_mul_inf
  have hinf : (A ⊓ B).subgroupOf H = A.subgroupOf H ⊓ B.subgroupOf H := rfl
  rwa [← hinf, Cardinal.mk_congr (subgroupOfEquivOfLe (inf_le_of_left_le h.left_le)).toEquiv,
    Cardinal.mk_congr (subgroupOfEquivOfLe h.left_le).toEquiv,
    Cardinal.mk_congr (subgroupOfEquivOfLe h.right_le).toEquiv] at hglobal

/-- **Local `Nat.card` product formula**: if `A` and `B` locally factor `H ≤ G`, then
`Nat.card H * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B` unconditionally. -/
@[to_additive card_mul_card_inf
  /-- **Local `Nat.card` product formula**: if `A` and `B` locally factor `H ≤ G`, then
  `Nat.card H * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B` unconditionally. -/]
theorem IsLocalFactorization.card_mul_card_inf {A B H : Subgroup G}
    (h : A.IsLocalFactorization B H) :
    Nat.card H * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  have hglobal := h.isFactorization_subgroupOf.card_mul_card_inf
  have hinf : (A ⊓ B).subgroupOf H = A.subgroupOf H ⊓ B.subgroupOf H := rfl
  rwa [← hinf, Nat.card_congr (subgroupOfEquivOfLe (inf_le_of_left_le h.left_le)).toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe h.left_le).toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe h.right_le).toEquiv] at hglobal

end CosetAndFiber

/-! ### 4. Dedekind Intermediate Restriction and Homomorphism Functoriality -/

section DedekindAndFunctoriality

variable {G G' : Type*} [Group G] [Group G']

/-- **Dedekind restriction (right)**: if `G = A B` and `A ≤ S`, then `A` and `S ⊓ B` locally factor
the intermediate subgroup `S` (`S = A (S ⊓ B)`). -/
@[to_additive
  /-- **Dedekind restriction (right)**: if `G = A + B` and `A ≤ S`, then `A` and `S ⊓ B` locally
  factor the intermediate additive subgroup `S` (`S = A + (S ⊓ B)`). -/]
theorem IsFactorization.isLocalFactorization_inf_right {A B S : Subgroup G}
    (h : A.IsFactorization B) (hAS : A ≤ S) :
    A.IsLocalFactorization (S ⊓ B) S :=
  ⟨hAS, inf_le_left, by rw [inf_comm, mul_inf_assoc A B S hAS, h.mul_eq_univ, Set.univ_inter]⟩

/-- **Dedekind restriction (left)**: if `G = A B` and `B ≤ S`, then `S ⊓ A` and `B` locally factor
the intermediate subgroup `S` (`S = (S ⊓ A) B`). -/
@[to_additive
  /-- **Dedekind restriction (left)**: if `G = A + B` and `B ≤ S`, then `S ⊓ A` and `B` locally
  factor the intermediate additive subgroup `S` (`S = (S ⊓ A) + B`). -/]
theorem IsFactorization.isLocalFactorization_inf_left {A B S : Subgroup G}
    (h : A.IsFactorization B) (hBS : B ≤ S) :
    (S ⊓ A).IsLocalFactorization B S :=
  (h.symm.isLocalFactorization_inf_right hBS).symm

/-- Restrict a local factorization `H = A B` to an intermediate subgroup `S` (`A ≤ S ≤ H`),
obtaining `S = A (S ⊓ B)`. -/
@[to_additive
  /-- Restrict a local additive factorization `H = A + B` to `S` (`A ≤ S ≤ H`), obtaining
  `S = A + (S ⊓ B)`. -/]
theorem IsLocalFactorization.restrict_right {A B H S : Subgroup G}
    (h : A.IsLocalFactorization B H) (hAS : A ≤ S) (hSH : S ≤ H) :
    A.IsLocalFactorization (S ⊓ B) S :=
  ⟨hAS, inf_le_left, by
    rw [inf_comm, mul_inf_assoc A B S hAS, h.mul_eq_coe, Set.inter_eq_self_of_subset_right hSH]⟩

/-- Restrict a local factorization `H = A B` to an intermediate subgroup `S` (`B ≤ S ≤ H`),
obtaining `S = (S ⊓ A) B`. -/
@[to_additive
  /-- Restrict a local additive factorization `H = A + B` to `S` (`B ≤ S ≤ H`), obtaining
  `S = (S ⊓ A) + B`. -/]
theorem IsLocalFactorization.restrict_left {A B H S : Subgroup G}
    (h : A.IsLocalFactorization B H) (hBS : B ≤ S) (hSH : S ≤ H) :
    (S ⊓ A).IsLocalFactorization B S :=
  (h.symm.restrict_right hBS hSH).symm

/-- Surjective group homomorphisms push global factorizations forward: if `G = A B` and
`f : G →* G'` is surjective, then `G' = f(A) f(B)`. -/
@[to_additive
  /-- Surjective additive group homomorphisms push global factorizations forward. -/]
theorem IsFactorization.map_of_surjective {A B : Subgroup G} {f : G →* G'}
    (h : A.IsFactorization B) (hf : Function.Surjective f) :
    (A.map f).IsFactorization (B.map f) :=
  ⟨by rw [coe_map, coe_map, ← Set.image_mul f, h.mul_eq_univ, Set.image_univ,
    Set.range_eq_univ.mpr hf]⟩

/-- Quotient pushforward of a global factorization modulo any normal subgroup `N ◁ G`. -/
@[to_additive /-- Quotient pushforward of a global additive factorization modulo `N ◁ G`. -/]
theorem IsFactorization.quotient {A B : Subgroup G} (h : A.IsFactorization B)
    (N : Subgroup G) [N.Normal] :
    (A.map (QuotientGroup.mk' N)).IsFactorization (B.map (QuotientGroup.mk' N)) :=
  h.map_of_surjective (QuotientGroup.mk'_surjective N)

/-- Kernel-absorption pullback (left): for any homomorphism `f : G →* G'`, if `f(A)` and `f(B)`
factor `G'` (which automatically forces `f` to be surjective) and `f.ker ≤ A`, then `A` and `B`
factor `G`. -/
@[to_additive
  /-- Kernel-absorption pullback (left): if `f(A)` and `f(B)` factor `G'` and `f.ker ≤ A`, then `A`
  and `B` factor `G`. -/]
theorem IsFactorization.of_map_of_ker_le_left {A B : Subgroup G} {f : G →* G'}
    (hmap : (A.map f).IsFactorization (B.map f)) (hker : f.ker ≤ A) :
    A.IsFactorization B := by
  refine isFactorization_iff_exists_mul_eq.mpr fun g ↦ ?_
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := hmap.exists_mul_eq (f g)
  have hk : g * b⁻¹ * a⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, ← hab]
    simp [mul_assoc]
  exact ⟨(g * b⁻¹ * a⁻¹) * a, A.mul_mem (hker hk) ha, b, hb, by simp [mul_assoc]⟩

/-- Kernel-absorption pullback (right): for any homomorphism `f : G →* G'`, if `f(A)` and `f(B)`
factor `G'` and `f.ker ≤ B`, then `A` and `B` factor `G`. -/
@[to_additive
  /-- Kernel-absorption pullback (right): if `f(A)` and `f(B)` factor `G'` and `f.ker ≤ B`, then `A`
  and `B` factor `G`. -/]
theorem IsFactorization.of_map_of_ker_le_right {A B : Subgroup G} {f : G →* G'}
    (hmap : (A.map f).IsFactorization (B.map f)) (hker : f.ker ≤ B) :
    A.IsFactorization B :=
  (IsFactorization.of_map_of_ker_le_left hmap.symm hker).symm

/-- Surjective kernel-absorption equivalence (left): for a surjective homomorphism `f : G →* G'`
with `f.ker ≤ A`, `(A.map f).IsFactorization (B.map f)` holds iff `A.IsFactorization B`. -/
@[to_additive
  /-- Surjective kernel-absorption equivalence (left) for additive homomorphisms. -/]
theorem isFactorization_map_iff_of_surjective_of_ker_le_left {A B : Subgroup G} {f : G →* G'}
    (hf : Function.Surjective f) (hker : f.ker ≤ A) :
    (A.map f).IsFactorization (B.map f) ↔ A.IsFactorization B :=
  ⟨fun h ↦ IsFactorization.of_map_of_ker_le_left h hker, fun h ↦ h.map_of_surjective hf⟩

/-- Surjective kernel-absorption equivalence (right): for a surjective homomorphism `f : G →* G'`
with `f.ker ≤ B`, `(A.map f).IsFactorization (B.map f)` holds iff `A.IsFactorization B`. -/
@[to_additive
  /-- Surjective kernel-absorption equivalence (right) for additive homomorphisms. -/]
theorem isFactorization_map_iff_of_surjective_of_ker_le_right {A B : Subgroup G} {f : G →* G'}
    (hf : Function.Surjective f) (hker : f.ker ≤ B) :
    (A.map f).IsFactorization (B.map f) ↔ A.IsFactorization B :=
  ⟨fun h ↦ IsFactorization.of_map_of_ker_le_right h hker, fun h ↦ h.map_of_surjective hf⟩

/-- Preimages of global factorizations along surjective homomorphisms form global factorizations. -/
@[to_additive /-- Preimages of global additive factorizations along surjections. -/]
theorem IsFactorization.comap_of_surjective {A' B' : Subgroup G'} {f : G →* G'}
    (hf : Function.Surjective f) (h : A'.IsFactorization B') :
    (A'.comap f).IsFactorization (B'.comap f) := by
  refine IsFactorization.of_map_of_ker_le_left ?_ ((comap_mono (bot_le : ⊥ ≤ A')).trans_eq' rfl)
  rwa [map_comap_eq_self_of_surjective hf, map_comap_eq_self_of_surjective hf]

/-- Group isomorphisms preserve and reflect global subgroup factorizations. -/
@[to_additive (attr := grind =)
  /-- Additive group isomorphisms preserve and reflect global additive subgroup factorizations. -/]
theorem isFactorization_map_mulEquiv_iff {A B : Subgroup G} (e : G ≃* G') :
    (A.map (e : G →* G')).IsFactorization (B.map (e : G →* G')) ↔ A.IsFactorization B := by
  refine isFactorization_map_iff_of_surjective_of_ker_le_left e.surjective fun x hx ↦ ?_
  have hx1 : x = 1 := e.injective (by simpa [MonoidHom.mem_ker] using hx)
  exact hx1 ▸ A.one_mem

end DedekindAndFunctoriality

end Subgroup

/-! ### 5. Domain-Authentic Non-Vacuity and Separation Witnesses -/

namespace AddSubgroup

/-- Domain-authentic infinite additive witness on `ℤ`: the proper subgroups `2ℤ` and `3ℤ` form a
global factorization `ℤ = 2ℤ + 3ℤ` (via Bézout's identity `-2 + 3 = 1`), yet are non-disjoint since
`6 ∈ 2ℤ ⊓ 3ℤ`. -/
theorem int_zmultiples_two_three_isFactorization_witness :
    Nontrivial ℤ ∧
      (zmultiples (2 : ℤ)).IsFactorization (zmultiples (3 : ℤ)) ∧
        ¬ Disjoint (zmultiples (2 : ℤ)) (zmultiples (3 : ℤ)) := by
  refine ⟨inferInstance, isFactorization_iff_exists_add_eq.mpr fun n ↦ ?_, fun hdisj ↦ ?_⟩
  · exact ⟨n * (-2 : ℤ), ⟨-n, by ring⟩, n * (3 : ℤ), ⟨n, by ring⟩, by ring⟩
  · have hmem : (6 : ℤ) ∈ zmultiples (2 : ℤ) ⊓ zmultiples (3 : ℤ) :=
      ⟨⟨3, by norm_num⟩, ⟨2, by norm_num⟩⟩
    have hzero : (6 : ℤ) = 0 := mem_bot.mp (disjoint_iff.mp hdisj ▸ hmem)
    omega

end AddSubgroup

namespace Subgroup

/-- Domain-authentic non-abelian multiplicative witness on `DihedralGroup 4` ($D_8$ of order $8$):
the rotation subgroup $A = \langle r_1 \rangle$ (order $4$) and the Klein-four reflection subgroup
$B = \langle r_2, sr_0 \rangle$ (order $4$) satisfy `A.IsFactorization B`, while their intersection
contains the central involution $r_2 \ne 1$, so `¬ Disjoint A B` (`A ⊓ B ≠ ⊥`). -/
theorem dihedralGroup_four_isFactorization_not_disjoint_witness :
    Nontrivial (DihedralGroup 4) ∧
      (zpowers (DihedralGroup.r 1 : DihedralGroup 4)).IsFactorization
        (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))) ∧
      ¬ Disjoint (zpowers (DihedralGroup.r 1 : DihedralGroup 4))
        (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))) := by
  let A : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 1)
  let B : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
  refine ⟨inferInstance, isFactorization_iff_exists_mul_eq.mpr fun g ↦ ?_, fun hdisj ↦ ?_⟩
  · rcases g with i | i
    · refine ⟨DihedralGroup.r i, ?_, 1, B.one_mem, mul_one _⟩
      have hi : DihedralGroup.r i = (DihedralGroup.r 1 : DihedralGroup 4) ^ i.val := by
        rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      exact hi ▸ npow_mem_zpowers (DihedralGroup.r 1) i.val
    · refine ⟨DihedralGroup.r (-i), ?_, DihedralGroup.sr 0, subset_closure (Or.inr rfl), by simp⟩
      have hi : DihedralGroup.r (-i) = (DihedralGroup.r 1 : DihedralGroup 4) ^ (-i).val := by
        rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      exact hi ▸ npow_mem_zpowers (DihedralGroup.r 1) (-i).val
  · have hr2A : (DihedralGroup.r 2 : DihedralGroup 4) ∈ A := by
      have hsq : (DihedralGroup.r 1 : DihedralGroup 4) ^ (2 : ℕ) = DihedralGroup.r 2 := by decide
      exact hsq ▸ npow_mem_zpowers (DihedralGroup.r 1) 2
    have hr2B : (DihedralGroup.r 2 : DihedralGroup 4) ∈ B := subset_closure (Or.inl rfl)
    have hbot : (DihedralGroup.r 2 : DihedralGroup 4) = 1 :=
      mem_bot.mp (disjoint_iff.mp hdisj ▸ (show DihedralGroup.r 2 ∈ A ⊓ B from ⟨hr2A, hr2B⟩))
    revert hbot
    decide

/-- Domain-authentic non-permutable negative witness on `Equiv.Perm (Fin 3)` ($S_3$ of order $6$):
the transposition subgroups $A = \langle (0\ 1) \rangle$ and $B = \langle (1\ 2) \rangle$ do not
commute setwise (`¬ Commute (A : Set _) (B : Set _)`) and do not factor $S_3$
(`¬ A.IsFactorization B`), even though $A \sqcup B = \top$. -/
theorem perm_fin_three_swap_not_commute_and_not_isFactorization_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ¬ Commute
        ((zpowers (Equiv.swap (0 : Fin 3) 1) : Subgroup (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3)))
        ((zpowers (Equiv.swap (1 : Fin 3) 2) : Subgroup (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3))) ∧
      ¬ (zpowers (Equiv.swap (0 : Fin 3) 1)).IsFactorization
        (zpowers (Equiv.swap (1 : Fin 3) 2)) := by
  have hnotcomm :
      ¬ Commute
        ((zpowers (Equiv.swap (0 : Fin 3) 1) : Subgroup (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3)))
        ((zpowers (Equiv.swap (1 : Fin 3) 2) : Subgroup (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3))) := by
    intro hcomm
    have hmem :
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ∈
          ((zpowers (Equiv.swap (0 : Fin 3) 1) : Subgroup (Equiv.Perm (Fin 3))) :
            Set (Equiv.Perm (Fin 3))) *
          (zpowers (Equiv.swap (1 : Fin 3) 2) : Set (Equiv.Perm (Fin 3))) :=
      Set.mul_mem_mul (mem_zpowers _) (mem_zpowers _)
    rw [hcomm.eq] at hmem
    rcases Set.mem_mul.mp hmem with ⟨b, hb, a, ha, hba⟩
    rcases (mem_zpowers_iff_of_sq_eq_one (by decide)).mp hb with rfl | rfl <;>
      rcases (mem_zpowers_iff_of_sq_eq_one (by decide)).mp ha with rfl | rfl <;>
      revert hba <;> decide
  exact ⟨inferInstance, hnotcomm, fun hfact ↦ hnotcomm hfact.commute_coe⟩

end Subgroup
