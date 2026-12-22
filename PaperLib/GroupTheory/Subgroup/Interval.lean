module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Subgroup Interval Cardinality, Interval Splitting, and Prime-Index Quotients

This module pairs Mathlib's lower-interval order isomorphism `Subgroup.MapSubtype.orderIso`
(`Subgroup H ≃o Set.Iic H`) with Mathlib's quotient correspondence `QuotientGroup.comapMk'OrderIso`
on `Set.Ici N`, establishes disjoint-interval cardinality bounds in finite groups, derives
subgroup-count drop inequalities below a prime-index normal subgroup or above the commutator
subgroup of a nontrivial finite solvable group, and supplies positive ($D_3$) and negative ($A_5$)
witnesses.

## Main declarations

- `Subgroup.natCard_setIic_eq_natCard_subgroup`, `Subgroup.natCard_subgroup_le_of_finite`:
  cardinality identification `Nat.card (Set.Iic H) = Nat.card (Subgroup H)` (via
  `Subgroup.MapSubtype.orderIso`) and subgroup-count monotonicity in finite groups.
- `QuotientGroup.natCard_setIci_eq_natCard_subgroup`,
  `Subgroup.natCard_subgroup_eq_two_of_prime_card`,
  `QuotientGroup.natCard_setIci_eq_two_of_index_prime`: cardinality of the upper interval
  `Set.Ici N` via `QuotientGroup.comapMk'OrderIso` and exact count `2` for prime-order groups and
  prime-index normal subgroups.
- `Subgroup.natCard_setIio_add_one_eq_natCard_setIic`,
  `Subgroup.natCard_setIic_add_natCard_setIci_le_succ`,
  `Subgroup.natCard_setIio_add_natCard_setIci_le`,
  `Subgroup.natCard_setIio_add_two_le_natCard_subgroup_of_index_prime`,
  `Subgroup.natCard_subgroup_commutator_add_one_le`, `Subgroup.natCard_subgroup_add_two_le_of_lt`:
  disjoint-interval splitting and strict subgroup-count drop inequalities in finite groups.
- `Group.IsSolvable.exists_normal_commutator_le_index_prime`: every nontrivial finite solvable
  group admits a prime-index normal subgroup containing its commutator subgroup.
- `DihedralGroup.exists_normal_commutator_le_index_prime_three`,
  `AlternatingGroup.not_exists_normal_index_prime_five`: positive witness in `DihedralGroup 3` and
  negative witness in `alternatingGroup (Fin 5)`.
-/

@[expose] public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- For any subgroup $H \le G$, the lower interval `Set.Iic H` in `Subgroup G` has the same
cardinality as `Subgroup H`. -/
theorem natCard_setIic_eq_natCard_subgroup (H : Subgroup G) :
    Nat.card (Set.Iic H) = Nat.card (Subgroup H) :=
  Nat.card_congr (MapSubtype.orderIso H).symm.toEquiv

/-- In a finite group $G$, every subgroup $H \le G$ satisfies
`Nat.card (Subgroup H) ≤ Nat.card (Subgroup G)`. -/
theorem natCard_subgroup_le_of_finite [Finite G] (H : Subgroup G) :
    Nat.card (Subgroup H) ≤ Nat.card (Subgroup G) := by
  rw [← natCard_setIic_eq_natCard_subgroup H, Nat.card_coe_set_eq]
  exact (Set.Iic H).ncard_le_card

end Subgroup

namespace QuotientGroup

/-- For a normal subgroup $N \trianglelefteq G$, the upper interval `Set.Ici N` in `Subgroup G`
has the same cardinality as `Subgroup (G ⧸ N)`. -/
theorem natCard_setIci_eq_natCard_subgroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    Nat.card (Set.Ici N) = Nat.card (Subgroup (G ⧸ N)) :=
  Nat.card_congr (comapMk'OrderIso N).toEquiv.symm

end QuotientGroup

namespace Subgroup

/-- Any group $G$ of prime cardinality `(Nat.card G).Prime` has exactly $2$ subgroups. -/
theorem natCard_subgroup_eq_two_of_prime_card {G : Type*} [Group G] (hp : (Nat.card G).Prime) :
    Nat.card (Subgroup G) = 2 := by
  have : Finite G := Nat.finite_of_card_ne_zero hp.ne_zero
  have : IsCyclic G := isCyclic_of_prime_card (hp := ⟨hp⟩) rfl
  rw [TauCeti.card_subgroups_eq_card_divisors, hp.divisors, Finset.card_pair hp.ne_one.symm]

end Subgroup

namespace QuotientGroup

/-- If $N \trianglelefteq G$ has prime index `N.index.Prime`, then the upper subgroup interval
`Set.Ici N` has cardinality $2$. -/
theorem natCard_setIci_eq_two_of_index_prime {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (hN : N.index.Prime) :
    Nat.card (Set.Ici N) = 2 := by
  rw [natCard_setIci_eq_natCard_subgroup]
  exact Subgroup.natCard_subgroup_eq_two_of_prime_card (N.index_eq_card ▸ hN)

end QuotientGroup

namespace Subgroup

variable {G : Type*} [Group G]

/-- In a finite group $G$, inserting $H$ into `Set.Iio H` yields `Set.Iic H`, so
`Nat.card (Set.Iio H) + 1 = Nat.card (Set.Iic H)`. -/
theorem natCard_setIio_add_one_eq_natCard_setIic [Finite G] (H : Subgroup G) :
    Nat.card (Set.Iio H) + 1 = Nat.card (Set.Iic H) := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.insert_Iio]
  exact (Set.ncard_insert_of_notMem Set.self_notMem_Iio).symm

/-- In a finite group $G$, `Set.Iic N` and `Set.Ici N` intersect solely at $\{N\}$, yielding
`Nat.card (Set.Iic N) + Nat.card (Set.Ici N) ≤ Nat.card (Subgroup G) + 1`. -/
theorem natCard_setIic_add_natCard_setIci_le_succ [Finite G] (N : Subgroup G) :
    Nat.card (Set.Iic N) + Nat.card (Set.Ici N) ≤ Nat.card (Subgroup G) + 1 := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ← Set.ncard_union_add_ncard_inter (Set.Iic N) (Set.Ici N),
    Set.Iic_inter_Ici, Set.Icc_self, Set.ncard_singleton]
  exact Nat.add_le_add_right (Set.ncard_le_card _) 1

/-- In a finite group $G$, the disjoint intervals `Set.Iio N` and `Set.Ici N` satisfy
`Nat.card (Set.Iio N) + Nat.card (Set.Ici N) ≤ Nat.card (Subgroup G)`. -/
theorem natCard_setIio_add_natCard_setIci_le [Finite G] (N : Subgroup G) :
    Nat.card (Set.Iio N) + Nat.card (Set.Ici N) ≤ Nat.card (Subgroup G) := by
  have h1 := natCard_setIio_add_one_eq_natCard_setIic N
  have h2 := natCard_setIic_add_natCard_setIci_le_succ N
  omega

/-- In a finite group $G$, if $N \trianglelefteq G$ has prime index, then
`Nat.card (Set.Iio N) + 2 ≤ Nat.card (Subgroup G)`. -/
theorem natCard_setIio_add_two_le_natCard_subgroup_of_index_prime [Finite G]
    {N : Subgroup G} [N.Normal] (hN : N.index.Prime) :
    Nat.card (Set.Iio N) + 2 ≤ Nat.card (Subgroup G) := by
  have hle := natCard_setIio_add_natCard_setIci_le N
  rwa [QuotientGroup.natCard_setIci_eq_two_of_index_prime hN] at hle

/-- In a nontrivial finite solvable group $G$, the commutator subgroup $[G, G]$ is proper, so
`Nat.card (Subgroup (commutator G)) + 1 ≤ Nat.card (Subgroup G)`. -/
theorem natCard_subgroup_commutator_add_one_le [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    Nat.card (Subgroup (_root_.commutator G)) + 1 ≤ Nat.card (Subgroup G) := by
  have hnot : (⊤ : Subgroup G) ∉ Set.Iic (_root_.commutator G) :=
    mt Set.mem_Iic.mp (Group.IsSolvable.commutator_lt_top_of_nontrivial G).not_ge
  rw [← natCard_setIic_eq_natCard_subgroup (_root_.commutator G), Nat.card_coe_set_eq,
    ← Set.ncard_insert_of_notMem hnot]
  exact Set.ncard_le_card _

/-- In a finite group $G$, if $H < N$ and $N \trianglelefteq G$ has prime index, then
`Nat.card (Subgroup H) + 2 ≤ Nat.card (Subgroup G)`. -/
theorem natCard_subgroup_add_two_le_of_lt [Finite G] {H N : Subgroup G} [N.Normal]
    (hHN : H < N) (hN : N.index.Prime) :
    Nat.card (Subgroup H) + 2 ≤ Nat.card (Subgroup G) := by
  have hle : Nat.card (Subgroup H) ≤ Nat.card (Set.Iio N) := by
    rw [← natCard_setIic_eq_natCard_subgroup H, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (fun K hKH ↦ lt_of_le_of_lt hKH hHN)
  exact le_trans (Nat.add_le_add_right hle 2)
    (natCard_setIio_add_two_le_natCard_subgroup_of_index_prime hN)

end Subgroup

namespace Group.IsSolvable

/-- Every nontrivial finite solvable group $G$ admits a normal subgroup $N \trianglelefteq G$ of
prime index containing the commutator subgroup $[G, G]$. -/
theorem exists_normal_commutator_le_index_prime (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ commutator G ≤ N ∧ N.index.Prime :=
  Subgroup.exists_normal_le_index_prime (commutator G)
    (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne

end Group.IsSolvable

namespace DihedralGroup

/-- Positive witness: `DihedralGroup 3` is a nontrivial finite solvable group and therefore admits
a prime-index normal subgroup containing its commutator subgroup. -/
theorem exists_normal_commutator_le_index_prime_three :
    ∃ N : Subgroup (DihedralGroup 3),
      N.Normal ∧ commutator (DihedralGroup 3) ≤ N ∧ N.index.Prime := by
  have hcard : Nat.card (DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) = 2 := by
    rw [← Subgroup.index_eq_card, TauCeti.index_dihedralRotations]
  have hcyc : IsCyclic (DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) :=
    isCyclic_of_prime_card (hp := ⟨Nat.prime_two⟩) hcard
  have hsolvQ : Group.IsSolvable (DihedralGroup 3 ⧸ TauCeti.dihedralRotations 3) :=
    inferInstance
  have hsolv : Group.IsSolvable (DihedralGroup 3) :=
    Group.isSolvable_of_subgroup_quotient (TauCeti.dihedralRotations 3)
  exact Group.IsSolvable.exists_normal_commutator_le_index_prime (DihedralGroup 3)

end DihedralGroup

namespace AlternatingGroup

/-- Negative witness: the finite non-abelian simple group `alternatingGroup (Fin 5)` has no
normal subgroup of prime index. -/
theorem not_exists_normal_index_prime_five :
    ¬ ∃ N : Subgroup (alternatingGroup (Fin 5)), N.Normal ∧ N.index.Prime := by
  rintro ⟨N, hN, hp⟩
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rcases hN.eq_bot_or_eq_top with rfl | rfl
  · rw [Subgroup.index_bot, nat_card_alternatingGroup, Nat.card_fin] at hp
    revert hp
    decide
  · rw [Subgroup.index_top] at hp
    exact Nat.not_prime_one hp

end AlternatingGroup
