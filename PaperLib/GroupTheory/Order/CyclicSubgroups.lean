module

public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroup
public import PaperLib.GroupTheory.Order.FrobeniusCount
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import PaperLib.GroupTheory.Subgroup.Interval
import Mathlib.Data.Nat.Totient
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Cyclic Subgroups, Exact-Order Slices, and Cyclic Subgroup Counts

This module develops exact-order cyclic subgroups
$C_d(G) = \{H \le G \mid H \text{ cyclic},\, |H| = d\}$ (`Group.cyclicSubgroupsOfOrder d G`) of a
group $G$ on top of `Group.cyclicSubgroups` from
`PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroup`,
establishes their exact arithmetic relationships with `Group.cyclicSubgroupCount` and exact-order
element slices $\Omega_d(G)$ (`Monoid.orderSlice d G`), and computes closed-form cyclic subgroup
counts $|C(G)|$ for cyclic, dihedral, generalized quaternion, and semidihedral groups.

## Main declarations

* `Group.cyclicSubgroupsOfOrder`, `Group.cyclicSubgroupsOfOrder_def`,
  `Group.mem_cyclicSubgroupsOfOrder_iff`, `Group.cyclicSubgroupsOfOrder_one`,
  `Group.natCard_cyclicSubgroupsOfOrder_one`,
  `Group.natCard_cyclicSubgroupsOfOrder_eq_cyclicSubgroupCount`: exact-order cyclic subgroups.
* `MulEquiv.cyclicSubgroupsEquiv`, `MulEquiv.natCard_cyclicSubgroups_eq`,
  `MulEquiv.cyclicSubgroupsOfOrderEquiv`, `MulEquiv.natCard_cyclicSubgroupsOfOrder_eq`:
  isomorphism invariance.
* `Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder`,
  `Group.natCard_cyclicSubgroups_eq_sum_divisors`,
  `Group.natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder`,
  `Group.natCard_cyclicSubgroups_pos`, `Group.natCard_cyclicSubgroups_le_natCard`,
  `Group.natCard_cyclicSubgroups_eq_one_iff`,
  `Group.natCard_cyclicSubgroups_eq_sum_range_of_card_prime_pow`,
  `Group.sum_inv_orderOf_eq_sum_divisors_cyclicSubgroupsOfOrder`:
  exact-order slice, divisor-sum, and reciprocal-order sum identities.
* `IsCyclic.natCard_cyclicSubgroups_eq_card_divisors`,
  `IsCyclic.natCard_cyclicSubgroups_of_card_prime_pow`,
  `DihedralGroup.natCard_cyclicSubgroups`, `DihedralGroup.natCard_cyclicSubgroups_two_pow`,
  `QuaternionGroup.natCard_cyclicSubgroups`, `QuaternionGroup.natCard_cyclicSubgroups_two_pow`,
  `SemidihedralGroup.natCard_cyclicSubgroups`: exact cyclic-subgroup counts for canonical families.
* `DihedralGroup.natCard_cyclicSubgroups_four`, `QuaternionGroup.natCard_cyclicSubgroups_two`,
  `SemidihedralGroup.natCard_cyclicSubgroups_zero`: concrete witnesses.

## References

* Iulia Cătălina Pleşca, Marius Tărnăuceanu, *Finite groups with integer harmonic mean of
  element orders*, arXiv:2310.00181 (2023) (source licensed under CC BY 4.0).
-/

public section

open Subgroup

/-! ### 1. Exact-Order Cyclic Subgroups and Bridge to Cyclic Subgroup Counts -/

namespace Group

/-- The set $C_d(G) = \{H \le G \mid H \text{ cyclic},\, |H| = d\}$ of cyclic subgroups of $G$
having natural-number cardinality $d$. -/
@[expose] def cyclicSubgroupsOfOrder (d : ℕ) (G : Type*) [Group G] : Set (Subgroup G) :=
  {H : Subgroup G | IsCyclic H ∧ Nat.card H = d}

/-- Definitional expansion of `Group.cyclicSubgroupsOfOrder`. -/
theorem cyclicSubgroupsOfOrder_def (d : ℕ) (G : Type*) [Group G] :
    cyclicSubgroupsOfOrder d G = {H : Subgroup G | IsCyclic H ∧ Nat.card H = d} := rfl

/-- Membership characterization for `Group.cyclicSubgroupsOfOrder`. -/
@[simp, grind =]
theorem mem_cyclicSubgroupsOfOrder_iff {G : Type*} [Group G] {d : ℕ} {H : Subgroup G} :
    H ∈ cyclicSubgroupsOfOrder d G ↔ IsCyclic H ∧ Nat.card H = d := Iff.rfl

/-- The only cyclic subgroup of cardinality $1$ is the trivial subgroup `⊥`. -/
@[simp]
theorem cyclicSubgroupsOfOrder_one (G : Type*) [Group G] :
    cyclicSubgroupsOfOrder 1 G = {⊥} := by
  ext H
  simp only [mem_cyclicSubgroupsOfOrder_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hcard⟩
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp (by omega)
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1),
      fun hx ↦ hx ▸ H.one_mem⟩
  · rintro rfl
    exact ⟨inferInstance, Subgroup.card_bot⟩

/-- Every group has exactly one cyclic subgroup of order $1$. -/
theorem natCard_cyclicSubgroupsOfOrder_one (G : Type*) [Group G] :
    Nat.card (cyclicSubgroupsOfOrder 1 G) = 1 := by
  rw [cyclicSubgroupsOfOrder_one, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- `Nat.card (Group.cyclicSubgroupsOfOrder d G)` equals `Group.cyclicSubgroupCount G d`. -/
theorem natCard_cyclicSubgroupsOfOrder_eq_cyclicSubgroupCount (d : ℕ) (G : Type*) [Group G] :
    Nat.card (cyclicSubgroupsOfOrder d G) = cyclicSubgroupCount G d := by
  rw [cyclicSubgroupCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨H, hH⟩ ↦ ⟨H, mem_cyclicSubgroupsOfOrder_iff.mp hH⟩
      invFun := fun ⟨H, hH⟩ ↦ ⟨H, mem_cyclicSubgroupsOfOrder_iff.mpr hH⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Group

/-! ### 2. Isomorphism Invariance -/

namespace MulEquiv

variable {G H : Type*} [Group G] [Group H]

/-- A group isomorphism induces a bijection on sets of cyclic subgroups. -/
@[expose] def cyclicSubgroupsEquiv (e : G ≃* H) :
    Group.cyclicSubgroups G ≃ Group.cyclicSubgroups H where
  toFun K := ⟨K.val.map e.toMonoidHom, Group.mem_cyclicSubgroups_iff.mpr <| by
    have : IsCyclic K.val := Group.mem_cyclicSubgroups_iff.mp K.property
    let eK := Subgroup.equivMapOfInjective K.val e.toMonoidHom e.injective
    exact isCyclic_of_surjective eK eK.surjective⟩
  invFun L := ⟨L.val.map e.symm.toMonoidHom, Group.mem_cyclicSubgroups_iff.mpr <| by
    have : IsCyclic L.val := Group.mem_cyclicSubgroups_iff.mp L.property
    let eL := Subgroup.equivMapOfInjective L.val e.symm.toMonoidHom e.symm.injective
    exact isCyclic_of_surjective eL eL.surjective⟩
  left_inv K := Subtype.ext <| by
    ext x
    simp [Subgroup.mem_map]
  right_inv L := Subtype.ext <| by
    ext y
    simp [Subgroup.mem_map]

/-- Evaluation of `MulEquiv.cyclicSubgroupsEquiv`. -/
@[simp, grind =]
theorem cyclicSubgroupsEquiv_apply (e : G ≃* H) (K : Group.cyclicSubgroups G) :
    (e.cyclicSubgroupsEquiv K : Subgroup H) = K.val.map e.toMonoidHom := rfl

/-- Isomorphic groups have the same number of cyclic subgroups. -/
theorem natCard_cyclicSubgroups_eq (e : G ≃* H) :
    Nat.card (Group.cyclicSubgroups G) = Nat.card (Group.cyclicSubgroups H) :=
  Nat.card_congr e.cyclicSubgroupsEquiv

/-- A group isomorphism induces a bijection on cyclic subgroups of each fixed order $d$. -/
@[expose] def cyclicSubgroupsOfOrderEquiv (d : ℕ) (e : G ≃* H) :
    Group.cyclicSubgroupsOfOrder d G ≃ Group.cyclicSubgroupsOfOrder d H where
  toFun K := ⟨K.val.map e.toMonoidHom, by
    have : IsCyclic K.val := K.property.1
    let eK := Subgroup.equivMapOfInjective K.val e.toMonoidHom e.injective
    refine ⟨isCyclic_of_surjective eK eK.surjective, ?_⟩
    rw [← Nat.card_congr eK.toEquiv, K.property.2]⟩
  invFun L := ⟨L.val.map e.symm.toMonoidHom, by
    have : IsCyclic L.val := L.property.1
    let eL := Subgroup.equivMapOfInjective L.val e.symm.toMonoidHom e.symm.injective
    refine ⟨isCyclic_of_surjective eL eL.surjective, ?_⟩
    rw [← Nat.card_congr eL.toEquiv, L.property.2]⟩
  left_inv K := Subtype.ext <| by
    ext x
    simp [Subgroup.mem_map]
  right_inv L := Subtype.ext <| by
    ext y
    simp [Subgroup.mem_map]

/-- Evaluation of `MulEquiv.cyclicSubgroupsOfOrderEquiv`. -/
@[simp, grind =]
theorem cyclicSubgroupsOfOrderEquiv_apply (d : ℕ) (e : G ≃* H)
    (K : Group.cyclicSubgroupsOfOrder d G) :
    (e.cyclicSubgroupsOfOrderEquiv d K : Subgroup H) = K.val.map e.toMonoidHom := rfl

/-- Isomorphic groups have the same number of cyclic subgroups of each order $d$. -/
theorem natCard_cyclicSubgroupsOfOrder_eq (d : ℕ) (e : G ≃* H) :
    Nat.card (Group.cyclicSubgroupsOfOrder d G) = Nat.card (Group.cyclicSubgroupsOfOrder d H) :=
  Nat.card_congr (e.cyclicSubgroupsOfOrderEquiv d)

end MulEquiv

/-! ### 3. Exact-Order Slices, Divisor Sums, and Reciprocal-Order Identities -/

namespace Group

section FiniteIdentities

variable {G : Type*} [Group G] [Finite G]

private lemma card_orderSlice_cyclic_self (H : Subgroup G) [IsCyclic H] :
    Nat.card (Monoid.orderSlice (Nat.card H) H) = (Nat.card H).totient := by
  classical
  let _ := Fintype.ofFinite H
  simp only [Nat.card_eq_fintype_card]
  rw [← Set.toFinset_card (Monoid.orderSlice (Fintype.card H) H)]
  have heq : (Monoid.orderSlice (Fintype.card H) H).toFinset =
      Finset.univ.filter fun x : H ↦ orderOf x = Fintype.card H := by
    ext; simp
  rw [heq]
  exact IsCyclic.card_orderOf_eq_totient dvd_rfl

/-- In any finite group $G$ and for every $d \in \mathbb{N}$, the number of elements of exact
order $d$ equals $\varphi(d)$ times the number of cyclic subgroups of order $d$:
$|\Omega_d(G)| = \varphi(d) \cdot |C_d(G)|$. -/
theorem natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder (d : ℕ) :
    Nat.card (Monoid.orderSlice d G) =
      d.totient * Nat.card (cyclicSubgroupsOfOrder d G) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : Monoid.orderSlice 0 G = ∅ := by
      ext x; simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
      exact (orderOf_pos x).ne'
    rw [h1, Nat.totient_zero, zero_mul, Nat.card_coe_set_eq, Set.ncard_empty]
  · let e : Monoid.orderSlice d G ≃
        Σ H : cyclicSubgroupsOfOrder d G, Monoid.orderSlice d H.val :=
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨⟨Subgroup.zpowers x, isCyclic_zpowers x, by rw [Nat.card_zpowers]; exact hx⟩,
            ⟨⟨x, Subgroup.mem_zpowers x⟩, by
              rw [Monoid.mem_orderSlice_iff, ← Subgroup.orderOf_coe]; exact hx⟩⟩
        invFun := fun ⟨H, ⟨⟨x, _⟩, hx⟩⟩ ↦
          ⟨x, by rw [Monoid.mem_orderSlice_iff] at hx ⊢; rwa [← Subgroup.orderOf_coe] at hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨H, hHcyc, hHcard⟩, ⟨⟨x, hxH⟩, hxord⟩⟩ ↦ by
          have hx_ord : orderOf x = d := by
            rw [Monoid.mem_orderSlice_iff, ← Subgroup.orderOf_coe] at hxord
            exact hxord
          have hz_eq : Subgroup.zpowers x = H := by
            refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH) ?_
            rw [Nat.card_zpowers, hx_ord, hHcard]
          refine Sigma.ext (Subtype.ext hz_eq) ?_
          subst hz_eq
          rfl }
    have hfinSub : Finite (Subgroup G) :=
      Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
    let _ : Fintype (cyclicSubgroupsOfOrder d G) := Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_sigma]
    have hfib : ∀ H : cyclicSubgroupsOfOrder d G,
        Nat.card (Monoid.orderSlice d H.val) = d.totient := by
      rintro ⟨H, hHcyc, hHcard⟩
      have h := card_orderSlice_cyclic_self H
      rwa [hHcard] at h
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Nat.card_eq_fintype_card]

/-- The number of cyclic subgroups of a finite group $G$ equals the sum over divisors $d \mid |G|$
of the number of cyclic subgroups of order $d$. -/
theorem natCard_cyclicSubgroups_eq_sum_divisors :
    Nat.card (cyclicSubgroups G) =
      ∑ d ∈ (Nat.card G).divisors, Nat.card (cyclicSubgroupsOfOrder d G) := by
  classical
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  let e : cyclicSubgroups G ≃
      Σ d : (Nat.card G).divisors, cyclicSubgroupsOfOrder d.val G :=
    { toFun := fun ⟨H, hH⟩ ↦
        ⟨⟨Nat.card H, Nat.mem_divisors.mpr ⟨H.card_subgroup_dvd_card, Nat.card_pos.ne'⟩⟩,
          ⟨H, mem_cyclicSubgroups_iff.mp hH, rfl⟩⟩
      invFun := fun ⟨_, ⟨H, hH, _⟩⟩ ↦ ⟨H, mem_cyclicSubgroups_iff.mpr hH⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := by
        rintro ⟨⟨d, hd⟩, ⟨H, hH, hcard⟩⟩
        dsimp only at hcard ⊢
        cases hcard
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_coe_sort (Nat.card G).divisors
    (fun d ↦ Nat.card (cyclicSubgroupsOfOrder d G))

/-- Partitioning a finite group $G$ by element order gives
$|G| = \sum_{d \mid |G|} \varphi(d) \cdot |C_d(G)|$. -/
theorem natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder :
    Nat.card G =
      ∑ d ∈ (Nat.card G).divisors, d.totient * Nat.card (cyclicSubgroupsOfOrder d G) := by
  classical
  let _ := Fintype.ofFinite G
  have hpart : (Finset.univ : Finset G) =
      (Nat.card G).divisors.biUnion fun d ↦ Finset.univ.filter fun x : G ↦ orderOf x = d := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨orderOf x, Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard x, Nat.card_pos.ne'⟩, rfl⟩
  have hdisj : ((Nat.card G).divisors : Set ℕ).PairwiseDisjoint
      (fun d ↦ (Finset.univ : Finset G).filter fun x : G ↦ orderOf x = d) :=
    fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  conv_lhs => rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder d,
    Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.orderSlice d G)]
  congr 1
  ext x
  simp

/-- Every finite group has at least one cyclic subgroup. -/
theorem natCard_cyclicSubgroups_pos : 0 < Nat.card (cyclicSubgroups G) := by
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  have : Nonempty (cyclicSubgroups G) := ⟨⟨⊥, bot_mem_cyclicSubgroups G⟩⟩
  exact Nat.card_pos

/-- For every finite group $G$, the number of cyclic subgroups satisfies $|C(G)| \le |G|$. -/
theorem natCard_cyclicSubgroups_le_natCard :
    Nat.card (cyclicSubgroups G) ≤ Nat.card G := by
  rw [natCard_cyclicSubgroups_eq_sum_divisors]
  conv_rhs => rw [natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder]
  exact Finset.sum_le_sum fun d hd ↦
    Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd))

/-- A finite group $G$ has $|C(G)| = 1$ if and only if $G$ is trivial (`Subsingleton G`). -/
theorem natCard_cyclicSubgroups_eq_one_iff :
    Nat.card (cyclicSubgroups G) = 1 ↔ Subsingleton G := by
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, _⟩
    refine ⟨fun x y ↦ ?_⟩
    have hx : Subgroup.zpowers x = ⊥ :=
      congrArg Subtype.val
        (hsub.elim ⟨Subgroup.zpowers x, zpowers_mem_cyclicSubgroups x⟩
          ⟨⊥, bot_mem_cyclicSubgroups G⟩)
    have hy : Subgroup.zpowers y = ⊥ :=
      congrArg Subtype.val
        (hsub.elim ⟨Subgroup.zpowers y, zpowers_mem_cyclicSubgroups y⟩
          ⟨⊥, bot_mem_cyclicSubgroups G⟩)
    have hx1 : x = 1 := Subgroup.mem_bot.mp (hx ▸ Subgroup.mem_zpowers x)
    have hy1 : y = 1 := Subgroup.mem_bot.mp (hy ▸ Subgroup.mem_zpowers y)
    exact hx1.trans hy1.symm
  · intro _
    refine ⟨⟨fun ⟨H₁, _⟩ ⟨H₂, _⟩ ↦ Subtype.ext ?_⟩, ⟨⟨⊥, bot_mem_cyclicSubgroups G⟩⟩⟩
    ext x
    exact ⟨fun _ ↦ Subsingleton.elim x 1 ▸ H₂.one_mem,
      fun _ ↦ Subsingleton.elim x 1 ▸ H₁.one_mem⟩

/-- For a finite $p$-group $G$ of order $p^n$ ($p$ prime),
$|C(G)| = \sum_{i=0}^n |C_{p^i}(G)|$. -/
theorem natCard_cyclicSubgroups_eq_sum_range_of_card_prime_pow {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ n) :
    Nat.card (cyclicSubgroups G) =
      ∑ i ∈ Finset.range (n + 1), Nat.card (cyclicSubgroupsOfOrder (p ^ i) G) := by
  rw [natCard_cyclicSubgroups_eq_sum_divisors, hcard, Nat.divisors_prime_pow hp,
    Finset.sum_map]
  rfl

end FiniteIdentities

/-- For any finite group $G$, the sum of reciprocals of element orders equals
$\sum_{d \mid |G|} |C_d(G)| \cdot \frac{\varphi(d)}{d}$. -/
theorem sum_inv_orderOf_eq_sum_divisors_cyclicSubgroupsOfOrder {G : Type*} [Group G] [Fintype G] :
    ∑ x : G, ((1 : ℚ) / (orderOf x : ℚ)) =
      ∑ d ∈ (Nat.card G).divisors,
        (Nat.card (cyclicSubgroupsOfOrder d G) : ℚ) * ((d.totient : ℚ) / (d : ℚ)) := by
  classical
  have hpart : (Finset.univ : Finset G) =
      (Nat.card G).divisors.biUnion fun d ↦ Finset.univ.filter fun x : G ↦ orderOf x = d := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨orderOf x, Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard x, Nat.card_pos.ne'⟩, rfl⟩
  have hdisj : ((Nat.card G).divisors : Set ℕ).PairwiseDisjoint
      (fun d ↦ (Finset.univ : Finset G).filter fun x : G ↦ orderOf x = d) :=
    fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst : ∑ x ∈ (Finset.univ : Finset G).filter (fun x : G ↦ orderOf x = d),
      ((1 : ℚ) / (orderOf x : ℚ)) =
      (((Finset.univ : Finset G).filter fun x : G ↦ orderOf x = d).card : ℚ) *
        ((1 : ℚ) / (d : ℚ)) := by
    rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset G).filter fun x : G ↦ orderOf x = d).card =
      d.totient * Nat.card (cyclicSubgroupsOfOrder d G) := by
    rw [← natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder d,
      Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.orderSlice d G)]
    congr 1; ext x; simp
  rw [hconst, hcard]
  push_cast
  ring

end Group

/-! ### 4. Cyclic Subgroup Counts for Canonical Group Families -/

section CyclicFamily

/-- In a finite cyclic group $G$, every subgroup is cyclic, so $|C(G)| = \tau(|G|)$. -/
theorem IsCyclic.natCard_cyclicSubgroups_eq_card_divisors {G : Type*} [Group G] [Finite G]
    [IsCyclic G] : Nat.card (Group.cyclicSubgroups G) = (Nat.card G).divisors.card := by
  have huniv : Group.cyclicSubgroups G = Set.univ := by
    ext H; simp only [Group.mem_cyclicSubgroups_iff, Set.mem_univ, iff_true]; infer_instance
  rw [huniv, Nat.card_congr (Equiv.Set.univ _), TauCeti.card_subgroups_eq_card_divisors]

/-- A finite cyclic group of prime-power order $p^n$ has exactly $n + 1$ cyclic subgroups. -/
theorem IsCyclic.natCard_cyclicSubgroups_of_card_prime_pow {G : Type*} [Group G] [IsCyclic G]
    {p n : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ n) :
    Nat.card (Group.cyclicSubgroups G) = n + 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  rw [IsCyclic.natCard_cyclicSubgroups_eq_card_divisors, hcard, Nat.divisors_prime_pow hp,
    Finset.card_map, Finset.card_range]

end CyclicFamily

namespace DihedralGroup

/-- A subgroup $H \le D_m$ ($0 < m$) not contained in the rotation subgroup is cyclic if and only
if $H = \langle sr_i \rangle$ for a reflection $sr_i$. -/
private lemma isCyclic_not_le_rotations_iff {m : ℕ} (hm : 0 < m)
    {H : Subgroup (DihedralGroup m)} (hnot : ¬ H ≤ TauCeti.dihedralRotations m) :
    IsCyclic H ↔ ∃ i : ZMod m, H = Subgroup.zpowers (sr i) := by
  have : NeZero m := ⟨hm.ne'⟩
  constructor
  · intro hcyc
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    rcases hg_eq : (g : DihedralGroup m) with i | i
    · exfalso
      apply hnot
      intro x hxH
      obtain ⟨k, hk⟩ := hg ⟨x, hxH⟩
      have hx_eq : x = (g : DihedralGroup m) ^ k := congrArg Subtype.val hk.symm
      rw [hx_eq, hg_eq, r_zpow]
      exact TauCeti.r_mem_dihedralRotations _
    · refine ⟨i, ?_⟩
      ext x
      rw [Subgroup.mem_zpowers_iff]
      constructor
      · intro hxH
        obtain ⟨k, hk⟩ := hg ⟨x, hxH⟩
        refine ⟨k, ?_⟩
        have hval := congrArg Subtype.val hk
        simpa only [Subgroup.coe_zpow, hg_eq] using hval
      · rintro ⟨k, rfl⟩
        rw [← hg_eq]
        exact Subgroup.zpow_mem H g.property k
  · rintro ⟨i, rfl⟩
    exact isCyclic_zpowers (sr i)

/-- **Cyclic subgroup count of `DihedralGroup m`**: for every $0 < m$,
$|C(D_m)| = m + \tau(m)$. -/
theorem natCard_cyclicSubgroups {m : ℕ} (hm : 0 < m) :
    Nat.card (Group.cyclicSubgroups (DihedralGroup m)) = m + m.divisors.card := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hfinSub : Finite (Subgroup (DihedralGroup m)) :=
    Finite.of_injective (fun H : Subgroup (DihedralGroup m) ↦ (H : Set (DihedralGroup m)))
      SetLike.coe_injective
  let e : Group.cyclicSubgroups (DihedralGroup m) ≃
      Set.Iic (TauCeti.dihedralRotations m) ⊕ ZMod m :=
    { toFun := fun ⟨H, hH⟩ ↦
        if hle : H ≤ TauCeti.dihedralRotations m then Sum.inl ⟨H, hle⟩
        else Sum.inr
          (((isCyclic_not_le_rotations_iff hm hle).mp
            (Group.mem_cyclicSubgroups_iff.mp hH)).choose)
      invFun := fun s ↦ match s with
        | Sum.inl ⟨H, hle⟩ =>
          ⟨H, Group.mem_cyclicSubgroups_iff.mpr <| by
            have : IsCyclic (H.subgroupOf (TauCeti.dihedralRotations m)) := inferInstance
            exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hle)
              (Subgroup.subgroupOfEquivOfLe hle).surjective⟩
        | Sum.inr i => ⟨Subgroup.zpowers (sr i), Group.zpowers_mem_cyclicSubgroups (sr i)⟩
      left_inv := fun ⟨H, hH⟩ ↦ by
        dsimp only
        split_ifs with hle
        · rfl
        · exact Subtype.ext
            (((isCyclic_not_le_rotations_iff hm hle).mp
              (Group.mem_cyclicSubgroups_iff.mp hH)).choose_spec.symm)
      right_inv := fun s ↦ by
        cases s with
        | inl H =>
          dsimp only
          have hle : H.val ≤ TauCeti.dihedralRotations m := H.property
          exact dite_eq_left hle
        | inr i =>
          have hnot : ¬ Subgroup.zpowers (sr i) ≤ TauCeti.dihedralRotations m := fun hle ↦ by
            have hmem := hle (Subgroup.mem_zpowers (sr i))
            exact (TauCeti.sr_notMem_dihedralRotations i) hmem
          dsimp only
          rw [dite_eq_right hnot]
          congr 1
          have hspec :=
            ((isCyclic_not_le_rotations_iff hm hnot).mp (isCyclic_zpowers (sr i))).choose_spec
          set j := ((isCyclic_not_le_rotations_iff hm hnot).mp (isCyclic_zpowers (sr i))).choose
          have hmem : sr i ∈ Subgroup.zpowers (sr j) := hspec ▸ Subgroup.mem_zpowers (sr i)
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
          rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · rw [← two_mul, zpow_mul, zpow_two, sr_mul_sr, sub_self, ← one_def, one_zpow] at hk
            exact absurd hk (by rw [one_def]; intro h; cases h)
          · rw [zpow_add, zpow_mul, zpow_two, sr_mul_sr, sub_self, ← one_def, one_zpow, one_mul,
              zpow_one] at hk
            exact sr.inj hk }
  rw [Nat.card_congr e, Nat.card_sum, DihedralGroup.natCard_rotationSubgroups hm,
    ArithmeticFunction.sigma_zero_apply, Nat.card_zmod, add_comm]

/-- For $1 \le n$, the dihedral $2$-group `DihedralGroup (2 ^ (n - 1))` of order $2^n$ has
exactly $2^{n-1} + n$ cyclic subgroups. -/
theorem natCard_cyclicSubgroups_two_pow {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Group.cyclicSubgroups (DihedralGroup (2 ^ (n - 1)))) = 2 ^ (n - 1) + n := by
  rw [natCard_cyclicSubgroups (pow_pos (by decide : 0 < 2) _),
    Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range,
    Nat.sub_add_cancel hn]

/-- Concrete check: `DihedralGroup 4` ($D_8$, order $8$) has exactly $7$ cyclic subgroups. -/
theorem natCard_cyclicSubgroups_four :
    Nat.card (Group.cyclicSubgroups (DihedralGroup 4)) = 7 := by
  rw [natCard_cyclicSubgroups (by decide)]
  decide

end DihedralGroup

namespace QuaternionGroup

private lemma xa_orderOf_eq_four {m : ℕ} (hm : 0 < m) (i : ZMod (2 * m)) :
    orderOf (xa i : QuaternionGroup m) = 4 := by
  have : NeZero m := ⟨hm.ne'⟩
  have h2 : (xa i : QuaternionGroup m) ^ 2 = a (m : ZMod (2 * m)) := by
    rw [sq, xa_mul_xa, add_sub_cancel_right]
  have h2_ne : (xa i : QuaternionGroup m) ^ 2 ≠ 1 := by
    rw [h2, one_def, ne_eq, a.injEq]
    intro h0
    have hdvd : 2 * m ∣ m := (ZMod.natCast_eq_zero_iff m (2 * m)).mp h0
    have := Nat.le_of_dvd hm hdvd
    omega
  have h4 : (xa i : QuaternionGroup m) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, sq, a_mul_a,
      show (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) by
        push_cast; ring, ZMod.natCast_self, a_zero]
  obtain ⟨r, hr, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show orderOf (xa i : QuaternionGroup m) ∣ 2 ^ 2 from orderOf_dvd_of_pow_eq_one h4)
  have hndvd : ¬ orderOf (xa i : QuaternionGroup m) ∣ 2 := fun h ↦
    h2_ne (orderOf_dvd_iff_pow_eq_one.mp h)
  have hr2 : r = 2 := by
    by_contra hne
    exact hndvd (hord ▸ pow_one 2 ▸ Nat.pow_dvd_pow 2 (by omega))
  rw [hord, hr2]; rfl

private lemma zpowers_xa_eq_iff {m : ℕ} (hm : 0 < m) (i j : ZMod (2 * m)) :
    Subgroup.zpowers (xa i : QuaternionGroup m) = Subgroup.zpowers (xa j) ↔
      i = j ∨ i = j + (m : ZMod (2 * m)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hinv : (xa j : QuaternionGroup m)⁻¹ = xa (j + (m : ZMod (2 * m))) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [xa_mul_xa, show (m : ZMod (2 * m)) + (j + (m : ZMod (2 * m))) - j =
      ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; ring, ZMod.natCast_self, a_zero]
  have hmem_iff : ∀ k : ZMod (2 * m),
      (xa k : QuaternionGroup m) ∈ Subgroup.zpowers (xa j) ↔
        k = j ∨ k = j + (m : ZMod (2 * m)) := by
    intro k
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨t, ht⟩
      have ht_mod : (xa j : QuaternionGroup m) ^ (t % 4) = xa k := by
        have hpow : (xa j : QuaternionGroup m) ^ (4 : ℤ) = 1 := by
          rw [zpow_ofNat, ← xa_orderOf_eq_four hm j, pow_orderOf_eq_one]
        have hdiv : t = 4 * (t / 4) + t % 4 := by omega
        conv_lhs at ht => rw [hdiv, zpow_add, zpow_mul, hpow, one_zpow, one_mul]
        exact ht
      have h0 : 0 ≤ t % 4 := Int.emod_nonneg t (by decide)
      have h4 : t % 4 < 4 := Int.emod_lt_of_pos t (by decide)
      interval_cases hrem : t % 4
      · rw [zpow_zero, one_def] at ht_mod; cases ht_mod
      · rw [zpow_one] at ht_mod; exact Or.inl (xa.inj ht_mod).symm
      · rw [zpow_two, xa_mul_xa] at ht_mod; cases ht_mod
      · have h3 : (xa j : QuaternionGroup m) ^ (3 : ℤ) = (xa j)⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          calc (xa j : QuaternionGroup m) ^ (3 : ℤ) * xa j
              = (xa j) ^ (4 : ℕ) := by norm_cast
            _ = 1 := by rw [← xa_orderOf_eq_four hm j, pow_orderOf_eq_one]
        rw [h3, hinv] at ht_mod
        exact Or.inr (xa.inj ht_mod).symm
    · rintro (rfl | rfl)
      · exact ⟨1, zpow_one _⟩
      · exact ⟨-1, by rw [zpow_neg_one, hinv]⟩
  constructor
  · intro heq
    exact (hmem_iff i).mp (heq ▸ Subgroup.mem_zpowers (xa i))
  · intro hij
    have hi : xa i ∈ Subgroup.zpowers (xa j) := (hmem_iff i).mpr hij
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hi) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, xa_orderOf_eq_four hm i, xa_orderOf_eq_four hm j]

/-- **Cyclic subgroup count of `QuaternionGroup m`**: for every $0 < m$,
$|C(Q_m)| = m + \tau(2m)$. -/
theorem natCard_cyclicSubgroups {m : ℕ} (hm : 0 < m) :
    Nat.card (Group.cyclicSubgroups (QuaternionGroup m)) = m + (2 * m).divisors.card := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have h2m : 0 < 2 * m := by omega
  have : NeZero (2 * m) := ⟨h2m.ne'⟩
  have hfinSub : Finite (Subgroup (QuaternionGroup m)) :=
    Finite.of_injective (fun H : Subgroup (QuaternionGroup m) ↦ (H : Set (QuaternionGroup m)))
      SetLike.coe_injective
  have hnot_iff : ∀ H : Subgroup (QuaternionGroup m), ¬ H ≤ TauCeti.quaternionRotations m →
      (IsCyclic H ↔ ∃ j : ZMod m, H = Subgroup.zpowers (xa (j.val : ZMod (2 * m)))) := by
    intro H hnot
    constructor
    · intro hcyc
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      rcases hg_eq : (g : QuaternionGroup m) with i | i
      · exfalso
        apply hnot
        intro x hxH
        obtain ⟨k, hk⟩ := hg ⟨x, hxH⟩
        have hx_eq : x = (g : QuaternionGroup m) ^ k := congrArg Subtype.val hk.symm
        rw [hx_eq, hg_eq]
        have ha : (a i : QuaternionGroup m) ∈ TauCeti.quaternionRotations m :=
          TauCeti.a_mem_quaternionRotations i
        exact Subgroup.zpow_mem _ ha k
      · have hH_eq : H = Subgroup.zpowers (xa i) := by
          ext x
          rw [Subgroup.mem_zpowers_iff]
          constructor
          · intro hxH
            obtain ⟨k, hk⟩ := hg ⟨x, hxH⟩
            refine ⟨k, ?_⟩
            have hval := congrArg Subtype.val hk
            simpa only [Subgroup.coe_zpow, hg_eq] using hval
          · rintro ⟨k, rfl⟩
            rw [← hg_eq]; exact Subgroup.zpow_mem H g.property k
        refine ⟨(i.val : ZMod m), hH_eq.trans ?_⟩
        rw [zpowers_xa_eq_iff hm]
        have hi_lt : i.val < 2 * m := i.val_lt
        by_cases hilt : i.val < m
        · left
          have hval : ((i.val : ZMod m).val : ℕ) = i.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hilt]
          rw [hval, ZMod.natCast_zmod_val]
        · right
          have hval : ((i.val : ZMod m).val : ℕ) = i.val - m := by
            rw [ZMod.val_natCast]
            have hsub : i.val = (i.val - m) + m := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hval, ← Nat.cast_add, show i.val - m + m = i.val by omega, ZMod.natCast_zmod_val]
    · rintro ⟨j, rfl⟩
      exact isCyclic_zpowers _
  let e : Group.cyclicSubgroups (QuaternionGroup m) ≃
      Set.Iic (TauCeti.quaternionRotations m) ⊕ ZMod m :=
    { toFun := fun ⟨H, hH⟩ ↦
        if hle : H ≤ TauCeti.quaternionRotations m then Sum.inl ⟨H, hle⟩
        else Sum.inr (((hnot_iff H hle).mp (Group.mem_cyclicSubgroups_iff.mp hH)).choose)
      invFun := fun s ↦ match s with
        | Sum.inl ⟨H, hle⟩ =>
          ⟨H, Group.mem_cyclicSubgroups_iff.mpr <| by
            have : IsCyclic (H.subgroupOf (TauCeti.quaternionRotations m)) := inferInstance
            exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hle)
              (Subgroup.subgroupOfEquivOfLe hle).surjective⟩
        | Sum.inr j =>
          ⟨Subgroup.zpowers (xa (j.val : ZMod (2 * m))), Group.zpowers_mem_cyclicSubgroups _⟩
      left_inv := fun ⟨H, hH⟩ ↦ by
        dsimp only
        split_ifs with hle
        · rfl
        · exact Subtype.ext
            (((hnot_iff H hle).mp (Group.mem_cyclicSubgroups_iff.mp hH)).choose_spec.symm)
      right_inv := fun s ↦ by
        cases s with
        | inl H =>
          dsimp only
          have hle : H.val ≤ TauCeti.quaternionRotations m := H.property
          exact dite_eq_left hle
        | inr j =>
          have hnot : ¬ Subgroup.zpowers (xa (j.val : ZMod (2 * m))) ≤
              TauCeti.quaternionRotations m := fun hle ↦
            TauCeti.xa_notMem_quaternionRotations _ (hle (Subgroup.mem_zpowers _))
          dsimp only
          rw [dite_eq_right hnot]
          congr 1
          have hspec := ((hnot_iff _ hnot).mp (isCyclic_zpowers _)).choose_spec
          set j' := ((hnot_iff _ hnot).mp (isCyclic_zpowers _)).choose
          rw [zpowers_xa_eq_iff hm] at hspec
          have hj_lt : j.val < m := j.val_lt
          have hj'_lt : j'.val < m := j'.val_lt
          rcases hspec with heq | heq
          · have hval := congrArg ZMod.val heq
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hval
            exact ZMod.val_injective m hval.symm
          · exfalso
            rw [← Nat.cast_add] at heq
            have hval := congrArg ZMod.val heq
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hval
            omega }
  have hrot : Nat.card (Set.Iic (TauCeti.quaternionRotations m)) = (2 * m).divisors.card := by
    rw [Subgroup.natCard_setIic_eq_natCard_subgroup, TauCeti.card_subgroups_eq_card_divisors,
      QuaternionGroup.card_quaternionRotations]
  rw [Nat.card_congr e, Nat.card_sum, hrot, Nat.card_zmod, add_comm]

/-- For $2 \le n$, the generalized quaternion $2$-group `QuaternionGroup (2 ^ (n - 2))` of order
$2^n$ has exactly $2^{n-2} + n$ cyclic subgroups. -/
theorem natCard_cyclicSubgroups_two_pow {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Group.cyclicSubgroups (QuaternionGroup (2 ^ (n - 2)))) = 2 ^ (n - 2) + n := by
  rw [natCard_cyclicSubgroups (pow_pos (by decide : 0 < 2) _),
    show 2 * 2 ^ (n - 2) = 2 ^ (n - 1) by rw [← pow_succ']; congr 1; omega,
    Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range,
    Nat.sub_add_cancel (by omega)]

/-- Concrete check: `QuaternionGroup 2` ($Q_8$, order $8$) has exactly $5$ cyclic subgroups. -/
theorem natCard_cyclicSubgroups_two :
    Nat.card (Group.cyclicSubgroups (QuaternionGroup 2)) = 5 := by
  rw [natCard_cyclicSubgroups (by decide)]
  decide

end QuaternionGroup

namespace SemidihedralGroup

private lemma baseSubgroup_natCard (k : ℕ) :
    Nat.card (SplitMetacyclicGroup.baseSubgroup (2 ^ (k + 3)) 2 (scaleUnit k) (scaleUnit_sq k)) =
      2 ^ (k + 3) := by
  have heq := Nat.card_congr
    (SplitMetacyclicGroup.baseSubgroupMulEquiv (2 ^ (k + 3)) 2 (scaleUnit k)
      (scaleUnit_sq k)).toEquiv
  rw [heq, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma mem_baseSubgroup_iff (k : ℕ) (g : SemidihedralGroup k) :
    g ∈ SplitMetacyclicGroup.baseSubgroup (2 ^ (k + 3)) 2 (scaleUnit k) (scaleUnit_sq k) ↔
      g.right = 1 := by
  rw [SplitMetacyclicGroup.mem_baseSubgroup_iff]

private lemma coset_elem_right_ne_one (k : ℕ) (i : ZMod (2 ^ (k + 3))) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup k).right ≠ 1 := by
  intro h
  exact absurd (Multiplicative.ofAdd.injective h) (by decide : (1 : ZMod 2) ≠ 0)

private lemma zpowers_coset_even_eq_iff (k : ℕ) {i j : ZMod (2 ^ (k + 3))} (hj : Even j.val) :
    Subgroup.zpowers (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup k) =
      Subgroup.zpowers ⟨Multiplicative.ofAdd j, Multiplicative.ofAdd 1⟩ ↔ i = j := by
  let gi : SemidihedralGroup k := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
  let gj : SemidihedralGroup k := ⟨Multiplicative.ofAdd j, Multiplicative.ofAdd 1⟩
  have hgj2 : gj ^ 2 = 1 := by
    have h := pow_orderOf_eq_one gj
    rwa [orderOf_coset_of_even k hj] at h
  constructor
  · intro heq
    have hmem : gi ∈ Subgroup.zpowers gj := heq ▸ Subgroup.mem_zpowers gi
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rcases Int.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul, zpow_mul, zpow_two, ← sq, hgj2, one_zpow] at ht
      exact absurd (congrArg SemidirectProduct.right ht.symm) (coset_elem_right_ne_one k i)
    · rw [zpow_add, zpow_mul, zpow_two, ← sq, hgj2, one_zpow, one_mul, zpow_one] at ht
      exact (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left ht)).symm
  · rintro rfl; rfl

private lemma zpowers_coset_odd_eq_iff (k : ℕ) {i j : ZMod (2 ^ (k + 3))}
    (hi : Odd i.val) (hj : Odd j.val) :
    Subgroup.zpowers (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup k) =
      Subgroup.zpowers ⟨Multiplicative.ofAdd j, Multiplicative.ofAdd 1⟩ ↔
        i = j ∨ i = j + (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := by
  have : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; positivity)
  let gi : SemidihedralGroup k := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
  let gj : SemidihedralGroup k := ⟨Multiplicative.ofAdd j, Multiplicative.ofAdd 1⟩
  have hgj4 : gj ^ 4 = 1 := by
    have h := pow_orderOf_eq_one gj
    rwa [orderOf_coset_of_odd k hj] at h
  have hgj2 : gj ^ 2 = SemidirectProduct.inl
      (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) := by
    rw [coset_sq]
    congr 2
    obtain ⟨r, hr⟩ := hj
    have hj_eq : j = ((2 * r + 1 : ℕ) : ZMod (2 ^ (k + 3))) := by
      rw [← hr, ZMod.natCast_zmod_val]
    rw [hj_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one,
      ← mul_assoc, mul_comm ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) 2, ← pow_succ',
      show ((2 : ZMod (2 ^ (k + 3))) ^ (k + 3)) = 0 by
        exact_mod_cast ZMod.natCast_self (2 ^ (k + 3)), zero_mul, zero_add]
  have hgj3 : gj ^ 3 = ⟨Multiplicative.ofAdd (j + (2 : ZMod (2 ^ (k + 3))) ^ (k + 2)),
      Multiplicative.ofAdd 1⟩ := by
    calc gj ^ 3 = gj ^ 2 * gj := pow_succ gj 2
      _ = ⟨Multiplicative.ofAdd (j + (2 : ZMod (2 ^ (k + 3))) ^ (k + 2)),
            Multiplicative.ofAdd 1⟩ := by
        rw [hgj2]
        refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
        · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
            SemidirectProduct.right_inl, map_one, MulAut.one_apply, toAdd_mul, toAdd_ofAdd, gj]
          ring
        · simp [gj]
  have hmem_iff : ∀ u : ZMod (2 ^ (k + 3)),
      (⟨Multiplicative.ofAdd u, Multiplicative.ofAdd 1⟩ : SemidihedralGroup k) ∈
        Subgroup.zpowers gj ↔ u = j ∨ u = j + (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := by
    intro u
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨t, ht⟩
      have ht_mod : gj ^ (t % 4) = ⟨Multiplicative.ofAdd u, Multiplicative.ofAdd 1⟩ := by
        have hdiv : t = 4 * (t / 4) + t % 4 := by omega
        conv_lhs at ht => rw [hdiv, zpow_add, zpow_mul, zpow_ofNat, hgj4, one_zpow, one_mul]
        exact ht
      have h0 : 0 ≤ t % 4 := Int.emod_nonneg t (by decide)
      have h4 : t % 4 < 4 := Int.emod_lt_of_pos t (by decide)
      interval_cases hrem : t % 4
      · rw [zpow_zero] at ht_mod
        exact absurd (congrArg SemidirectProduct.right ht_mod.symm) (coset_elem_right_ne_one k u)
      · rw [zpow_one] at ht_mod
        exact Or.inl (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left ht_mod)).symm
      · rw [zpow_two, ← sq, hgj2] at ht_mod
        exact absurd (congrArg SemidirectProduct.right ht_mod.symm) (coset_elem_right_ne_one k u)
      · rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, hgj3] at ht_mod
        exact Or.inr (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left ht_mod)).symm
    · rintro (rfl | rfl)
      · exact ⟨1, zpow_one _⟩
      · exact ⟨3, by rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, hgj3]⟩
  constructor
  · intro heq
    exact (hmem_iff i).mp (heq ▸ Subgroup.mem_zpowers gi)
  · intro hij
    have hmem : gi ∈ Subgroup.zpowers gj := (hmem_iff i).mpr hij
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_coset_of_odd k hi, orderOf_coset_of_odd k hj]

/-- **Cyclic subgroup count of `SemidihedralGroup k`** ($|SD_k| = 2^{k+4}$):
$|C(SD_k)| = 3 \cdot 2^{k+1} + (k + 4)$ (which equals $3 \cdot 2^{n-3} + n$ for $n = k + 4$). -/
theorem natCard_cyclicSubgroups (k : ℕ) :
    Nat.card (Group.cyclicSubgroups (SemidihedralGroup k)) = 3 * 2 ^ (k + 1) + (k + 4) := by
  classical
  let B := SplitMetacyclicGroup.baseSubgroup (2 ^ (k + 3)) 2 (scaleUnit k) (scaleUnit_sq k)
  have hfinG : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; positivity)
  have hfinSub : Finite (Subgroup (SemidihedralGroup k)) :=
    Finite.of_injective (fun H : Subgroup (SemidihedralGroup k) ↦ (H : Set (SemidihedralGroup k)))
      SetLike.coe_injective
  have hpow3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
  have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  have hpow34 : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
  have hcard_notB : ∀ H : Subgroup (SemidihedralGroup k), IsCyclic H → ¬ H ≤ B →
      (Nat.card H = 2 ∧ ∃ j : Fin (2 ^ (k + 2)),
        H = Subgroup.zpowers ⟨Multiplicative.ofAdd ((2 * j.val : ℕ) : ZMod (2 ^ (k + 3))),
          Multiplicative.ofAdd 1⟩) ∨
      (Nat.card H = 4 ∧ ∃ j : Fin (2 ^ (k + 1)),
        H = Subgroup.zpowers ⟨Multiplicative.ofAdd ((2 * j.val + 1 : ℕ) : ZMod (2 ^ (k + 3))),
          Multiplicative.ofAdd 1⟩) := by
    intro H hcyc hnot
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hgr_ne : (g : SemidihedralGroup k).right ≠ 1 := by
      intro h1
      apply hnot
      intro x hxH
      obtain ⟨t, ht⟩ := hg ⟨x, hxH⟩
      have hx_eq : x = (g : SemidihedralGroup k) ^ t := congrArg Subtype.val ht.symm
      rw [hx_eq]
      exact Subgroup.zpow_mem B ((mem_baseSubgroup_iff k g.val).mpr h1) t
    have hgr : (g : SemidihedralGroup k).right = Multiplicative.ofAdd (1 : ZMod 2) := by
      have : ∀ u : Multiplicative (ZMod 2), u = 1 ∨ u = Multiplicative.ofAdd 1 := by decide
      exact (this _).resolve_left hgr_ne
    set i : ZMod (2 ^ (k + 3)) := Multiplicative.toAdd (g : SemidihedralGroup k).left
    have hg_eq : (g : SemidihedralGroup k) = ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ :=
      SemidirectProduct.ext (by simp [i]) hgr
    have hH_eq : H = Subgroup.zpowers ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ := by
      ext x
      rw [Subgroup.mem_zpowers_iff]
      constructor
      · intro hxH
        obtain ⟨t, ht⟩ := hg ⟨x, hxH⟩
        refine ⟨t, ?_⟩
        have hval := congrArg Subtype.val ht
        simpa only [Subgroup.coe_zpow, hg_eq] using hval
      · rintro ⟨t, rfl⟩
        rw [← hg_eq]; exact Subgroup.zpow_mem H g.property t
    rcases Nat.even_or_odd i.val with hi_even | hi_odd
    · left
      refine ⟨by rw [hH_eq, Nat.card_zpowers, orderOf_coset_of_even k hi_even], ?_⟩
      obtain ⟨q, hq⟩ := hi_even
      have hi_lt : i.val < 2 ^ (k + 3) := i.val_lt
      have hq_lt : q < 2 ^ (k + 2) := by omega
      have hcast : i = ((2 * q : ℕ) : ZMod (2 ^ (k + 3))) := by
        rw [show 2 * q = i.val by omega, ZMod.natCast_zmod_val]
      refine ⟨⟨q, hq_lt⟩, ?_⟩
      rw [hH_eq, hcast]
    · right
      refine ⟨by rw [hH_eq, Nat.card_zpowers, orderOf_coset_of_odd k hi_odd], ?_⟩
      rcases hi_odd with ⟨q, hq⟩
      have hi_odd' : Odd i.val := ⟨q, hq⟩
      have hi_lt : i.val < 2 ^ (k + 3) := i.val_lt
      have hq_lt : q < 2 ^ (k + 2) := by omega
      by_cases hql : q < 2 ^ (k + 1)
      · have hcast : i = ((2 * q + 1 : ℕ) : ZMod (2 ^ (k + 3))) := by
          rw [← hq, ZMod.natCast_zmod_val]
        refine ⟨⟨q, hql⟩, ?_⟩
        rw [hH_eq, hcast]
      · have hqsub_lt : q - 2 ^ (k + 1) < 2 ^ (k + 1) := by omega
        refine ⟨⟨q - 2 ^ (k + 1), hqsub_lt⟩, hH_eq.trans ?_⟩
        have hodd' : Odd ((2 * (q - 2 ^ (k + 1)) + 1 : ℕ) : ZMod (2 ^ (k + 3))).val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          exact ⟨q - 2 ^ (k + 1), rfl⟩
        rw [zpowers_coset_odd_eq_iff k hi_odd' hodd']
        right
        have hsum : 2 * (q - 2 ^ (k + 1)) + 1 + 2 ^ (k + 2) = i.val := by omega
        rw [← ZMod.natCast_zmod_val i, ← hsum, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  let evenSub (j : Fin (2 ^ (k + 2))) : Subgroup (SemidihedralGroup k) :=
    Subgroup.zpowers ⟨Multiplicative.ofAdd ((2 * j.val : ℕ) : ZMod (2 ^ (k + 3))),
      Multiplicative.ofAdd 1⟩
  let oddSub (j : Fin (2 ^ (k + 1))) : Subgroup (SemidihedralGroup k) :=
    Subgroup.zpowers ⟨Multiplicative.ofAdd ((2 * j.val + 1 : ℕ) : ZMod (2 ^ (k + 3))),
      Multiplicative.ofAdd 1⟩
  have heven_val : ∀ j : Fin (2 ^ (k + 2)),
      ((2 * j.val : ℕ) : ZMod (2 ^ (k + 3))).val = 2 * j.val := fun j ↦ by
    have hj : j.val < 2 ^ (k + 2) := j.isLt
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hodd_val : ∀ j : Fin (2 ^ (k + 1)),
      ((2 * j.val + 1 : ℕ) : ZMod (2 ^ (k + 3))).val = 2 * j.val + 1 := fun j ↦ by
    have hj : j.val < 2 ^ (k + 1) := j.isLt
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have heven_notB : ∀ j, ¬ evenSub j ≤ B := fun j hle ↦
    coset_elem_right_ne_one k _ ((mem_baseSubgroup_iff k _).mp (hle (Subgroup.mem_zpowers _)))
  have hodd_notB : ∀ j, ¬ oddSub j ≤ B := fun j hle ↦
    coset_elem_right_ne_one k _ ((mem_baseSubgroup_iff k _).mp (hle (Subgroup.mem_zpowers _)))
  have heven_card : ∀ j, Nat.card (evenSub j) = 2 := fun j ↦ by
    rw [Nat.card_zpowers, orderOf_coset_of_even k (by rw [heven_val j]; exact ⟨j.val, by omega⟩)]
  have hodd_card : ∀ j, Nat.card (oddSub j) = 4 := fun j ↦ by
    rw [Nat.card_zpowers, orderOf_coset_of_odd k (by rw [hodd_val j]; exact ⟨j.val, rfl⟩)]
  let e : Group.cyclicSubgroups (SemidihedralGroup k) ≃
      Set.Iic B ⊕ (Fin (2 ^ (k + 2)) ⊕ Fin (2 ^ (k + 1))) :=
    { toFun := fun ⟨H, hH⟩ ↦
        if hle : H ≤ B then Sum.inl ⟨H, hle⟩
        else if h2 : Nat.card H = 2 then
          Sum.inr (Sum.inl ((hcard_notB H (Group.mem_cyclicSubgroups_iff.mp hH) hle).resolve_right
            (fun h ↦ by omega)).2.choose)
        else
          Sum.inr (Sum.inr ((hcard_notB H (Group.mem_cyclicSubgroups_iff.mp hH) hle).resolve_left
            (fun h ↦ h2 h.1)).2.choose)
      invFun := fun s ↦ match s with
        | Sum.inl ⟨H, hle⟩ =>
          ⟨H, Group.mem_cyclicSubgroups_iff.mpr <| by
            have : IsCyclic (H.subgroupOf B) := inferInstance
            exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hle)
              (Subgroup.subgroupOfEquivOfLe hle).surjective⟩
        | Sum.inr (Sum.inl j) => ⟨evenSub j, Group.zpowers_mem_cyclicSubgroups _⟩
        | Sum.inr (Sum.inr j) => ⟨oddSub j, Group.zpowers_mem_cyclicSubgroups _⟩
      left_inv := fun ⟨H, hH⟩ ↦ by
        dsimp only
        split_ifs with hle h2
        · rfl
        · exact Subtype.ext
            (((hcard_notB H (Group.mem_cyclicSubgroups_iff.mp hH) hle).resolve_right
              (fun h ↦ by omega)).2.choose_spec.symm)
        · exact Subtype.ext
            (((hcard_notB H (Group.mem_cyclicSubgroups_iff.mp hH) hle).resolve_left
              (fun h ↦ h2 h.1)).2.choose_spec.symm)
      right_inv := fun s ↦ by
        rcases s with ⟨H, hle⟩ | j | j
        · dsimp only; rw [dite_eq_left (Set.mem_Iic.mp hle)]
        · dsimp only
          rw [dite_eq_right (heven_notB j), dite_eq_left (heven_card j)]
          congr 2
          set j' := ((hcard_notB (evenSub j) (isCyclic_zpowers _) (heven_notB j)).resolve_right
            (fun h ↦ by rw [heven_card j] at h; omega)).2.choose
          have hspec : evenSub j = evenSub j' :=
            ((hcard_notB (evenSub j) (isCyclic_zpowers _) (heven_notB j)).resolve_right
              (fun h ↦ by rw [heven_card j] at h; omega)).2.choose_spec
          have heq := (zpowers_coset_even_eq_iff k
            (by rw [heven_val j']; exact ⟨j'.val, by omega⟩)).mp hspec
          have hval := congrArg ZMod.val heq
          rw [heven_val j, heven_val j'] at hval
          exact Fin.ext (by omega)
        · dsimp only
          rw [dite_eq_right (hodd_notB j), dite_eq_right (by rw [hodd_card j]; decide)]
          congr 2
          set j' := ((hcard_notB (oddSub j) (isCyclic_zpowers _) (hodd_notB j)).resolve_left
            (fun h ↦ by rw [hodd_card j] at h; omega)).2.choose
          have hspec : oddSub j = oddSub j' :=
            ((hcard_notB (oddSub j) (isCyclic_zpowers _) (hodd_notB j)).resolve_left
              (fun h ↦ by rw [hodd_card j] at h; omega)).2.choose_spec
          have heq := (zpowers_coset_odd_eq_iff k
            (by rw [hodd_val j]; exact ⟨j.val, rfl⟩)
            (by rw [hodd_val j']; exact ⟨j'.val, rfl⟩)).mp hspec
          rcases heq with h1 | h2
          · have hval := congrArg ZMod.val h1
            rw [hodd_val j, hodd_val j'] at hval
            exact Fin.ext (by omega)
          · exfalso
            have hsum : ((2 * j'.val + 1 : ℕ) : ZMod (2 ^ (k + 3))) +
                (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) =
                ((2 * j'.val + 1 + 2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) := by push_cast; rfl
            rw [hsum] at h2
            have hval := congrArg ZMod.val h2
            rw [hodd_val j, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
            omega }
  have hB : Nat.card (Set.Iic B) = k + 4 := by
    rw [Subgroup.natCard_setIic_eq_natCard_subgroup, TauCeti.card_subgroups_eq_card_divisors,
      baseSubgroup_natCard k, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map,
      Finset.card_range]
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, hB, Nat.card_fin, Nat.card_fin]
  omega

/-- Concrete check: `SemidihedralGroup 0` ($SD_{16}$, order $16$) has exactly $10$ cyclic
subgroups. -/
theorem natCard_cyclicSubgroups_zero :
    Nat.card (Group.cyclicSubgroups (SemidihedralGroup 0)) = 10 := by
  rw [natCard_cyclicSubgroups 0]
  decide

end SemidihedralGroup

end
