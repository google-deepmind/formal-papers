module

public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroup
public import PaperLib.GroupTheory.Order.InvolutionRank
public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
public import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.ExponentPrime.Automorphisms
import TauCeti.GroupTheory.ExponentPrime.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Total Cyclic Subgroup Counts, Involution Counts, and Extremal Structural Bounds

Reusable theory for the total cyclic subgroup count $|C(G)|$ (`Group.numCyclicSubgroups`) and the
involution count $\mathcal{O}_2(G) = |\{x \in G \mid x^2 = 1,\, x \neq 1\}|$
(`Group.numInvolutions`) of a group $G$, extending
`PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroup`.

## Main declarations

* **Total cyclic subgroup count (`Group`, `MulEquiv`)**:
  `Group.numCyclicSubgroups`, `Group.numCyclicSubgroups_def`, `Group.numCyclicSubgroups_pos`,
  `Group.numCyclicSubgroups_eq_card`, `Group.numCyclicSubgroups_eq_sum_cyclicSubgroupCount`,
  `Group.numCyclicSubgroups_eq_sum_totient_inv`, `Group.numCyclicSubgroups_prod_of_coprime`,
  `MulEquiv.numCyclicSubgroups_eq`.
* **Involution count (`Group`, `MulEquiv`)**:
  `Group.numInvolutions`, `Group.numInvolutions_def`, `Group.numInvolutions_eq_card`,
  `Group.numInvolutions_eq_natCard_orderSlice_two`,
  `Group.numInvolutions_eq_cyclicSubgroupCount_two`, `Group.numInvolutions_le_card`,
  `Group.numInvolutions_le_card_sub_one`, `Group.numInvolutions_prod`, `MulEquiv.numInvolutions_eq`.
* **Order-two partition identities and parity (`Group`)**:
  `Group.natCard_eq_one_add_numInvolutions_add_sum`,
  `Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum`,
  `Group.even_natCard_sub_one_sub_numInvolutions`.
* **Normality criteria, $G \times C_p$ scaling, and extremal bounds (`Group`)**:
  `Group.normal_of_unique_cyclicSubgroup`, `Group.normal_of_cyclicSubgroupCount_eq_one`,
  `Group.numCyclicSubgroups_prod_zmod_prime`,
  `Group.numCyclicSubgroups_bounds_of_numInvolutions`,
  `Group.numInvolutions_eq_card_sub_one_iff`.
* **Cyclic, dihedral, and generalized quaternion specializations**:
  `IsCyclic.numCyclicSubgroups_eq`, `IsCyclic.numInvolutions_eq`,
  `Group.numCyclicSubgroups_multiplicative_zmod`,
  `Group.numInvolutions_multiplicative_zmod`, `Group.numInvolutions_multiplicative_zmod_zero`,
  `DihedralGroup.numCyclicSubgroups_eq`, `DihedralGroup.numInvolutions_eq`,
  `QuaternionGroup.numCyclicSubgroups_eq`, `QuaternionGroup.numInvolutions_eq`.
* **Concrete non-vacuity and extremal witnesses**:
  `Group.numCyclicSubgroups_multiplicative_zmod_eight`,
  `Group.numCyclicSubgroups_quaternionGroup_four`,
  `Group.numInvolutions_dihedralGroup_four`,
  `Group.numCyclicSubgroups_quaternionGroup_two`,
  `Group.numInvolutions_quaternionGroup_two`,
  `Group.numCyclicSubgroups_kleinFour`.

## References

* Vaibhav Chhajer, Sumana Hatui, Palash Sharma, *Finite groups with nearly half as many cyclic
  subgroups as elements*, arXiv:2506.21163 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Total Cyclic Subgroup Count -/

namespace Group

private lemma finite_subgroup_of_finite (G : Type*) [Group G] [Finite G] :
    Finite (Subgroup G) :=
  Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective

/-- The total number $|C(G)|$ of cyclic subgroups of a group $G$ (using `Nat.card`, hence equal
to $0$ when $G$ has infinitely many cyclic subgroups). -/
noncomputable def numCyclicSubgroups (G : Type*) [Group G] : ℕ :=
  Nat.card (Group.cyclicSubgroups G)

/-- Definitional formula for `Group.numCyclicSubgroups`. -/
lemma numCyclicSubgroups_def (G : Type*) [Group G] :
    numCyclicSubgroups G = Nat.card (Group.cyclicSubgroups G) := by rfl

/-- Every finite group has at least one cyclic subgroup (namely $\bot$). -/
theorem numCyclicSubgroups_pos (G : Type*) [Group G] [Finite G] :
    0 < numCyclicSubgroups G := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite G
  have : Finite (Group.cyclicSubgroups G) := Subtype.finite
  have : Nonempty (Group.cyclicSubgroups G) := ⟨⟨⊥, bot_mem_cyclicSubgroups G⟩⟩
  exact Nat.card_pos

/-- Cardinality formula for `Group.numCyclicSubgroups G` as
`(Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H)).card`. -/
theorem numCyclicSubgroups_eq_card (G : Type*) [Group G]
    [Fintype (Subgroup G)] [DecidablePred fun H : Subgroup G ↦ IsCyclic H] :
    numCyclicSubgroups G = (Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H)).card := by
  have hset : Group.cyclicSubgroups G =
      ((Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H) : Finset (Subgroup G)) :
        Set (Subgroup G)) := by
    ext H
    simp [Group.mem_cyclicSubgroups_iff]
  rw [numCyclicSubgroups_def, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Divisor expansion of the total cyclic subgroup count:
$|C(G)| = \sum_{d \mid |G|} n_d(G)$ for any finite group $G$. -/
theorem numCyclicSubgroups_eq_sum_cyclicSubgroupCount (G : Type*) [Group G] [Finite G] :
    numCyclicSubgroups G = ∑ d ∈ (Nat.card G).divisors, cyclicSubgroupCount G d := by
  classical
  have : Finite (Subgroup G) := finite_subgroup_of_finite G
  let _ := Fintype.ofFinite (Subgroup G)
  rw [numCyclicSubgroups_eq_card]
  let s : Finset (Subgroup G) := Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H)
  have hmaps : ∀ H ∈ s, Nat.card H ∈ (Nat.card G).divisors := fun H _ ↦
    Nat.mem_divisors.mpr ⟨Subgroup.card_subgroup_dvd_card H, Nat.card_pos.ne'⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [cyclicSubgroupCount_def, Nat.card_eq_fintype_card,
    ← Fintype.card_coe (s.filter (fun H : Subgroup G ↦ Nat.card H = d))]
  refine Fintype.card_congr
    { toFun := fun H ↦
        have hmem := Finset.mem_filter.mp H.property
        ⟨H.val, (Finset.mem_filter.mp hmem.1).2, hmem.2⟩
      invFun := fun H ↦ ⟨H.val, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.property.1⟩, H.property.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Reciprocal-totient identity for a finite group $G$:
$|C(G)| = \sum_{x \in G} \varphi(\mathrm{ord}(x))^{-1}$ in $\mathbb{Q}$. -/
theorem numCyclicSubgroups_eq_sum_totient_inv (G : Type*) [Group G] [Fintype G] :
    (numCyclicSubgroups G : ℚ) = ∑ x : G, ((orderOf x).totient : ℚ)⁻¹ := by
  classical
  have hmaps : ∀ x ∈ (Finset.univ : Finset G), orderOf x ∈ (Nat.card G).divisors := fun x _ ↦
    Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard x, Nat.card_pos.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, numCyclicSubgroups_eq_sum_cyclicSubgroupCount,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have htot_ne : ((d.totient : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hconst : ∑ x ∈ Finset.univ.filter (fun x : G ↦ orderOf x = d),
      ((orderOf x).totient : ℚ)⁻¹ =
      ((Finset.univ.filter (fun x : G ↦ orderOf x = d)).card : ℚ) * ((d.totient : ℕ) : ℚ)⁻¹ := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  have hslice : (Finset.univ.filter (fun x : G ↦ orderOf x = d)).card =
      Nat.card (Monoid.orderSlice d G) := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.orderSlice d G)]
    congr 1
    ext x
    simp
  rw [hconst, hslice, natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount, Nat.cast_mul,
    mul_comm ((d.totient : ℕ) : ℚ), mul_assoc, mul_inv_cancel₀ htot_ne, mul_one]

/-- Multiplicativity of $|C(G)|$ on finite groups of coprime orders:
$|C(G \times H)| = |C(G)| \cdot |C(H)|$ whenever $\gcd(|G|, |H|) = 1$. -/
theorem numCyclicSubgroups_prod_of_coprime (G H : Type*) [Group G] [Group H]
    [Finite G] [Finite H] (hcop : (Nat.card G).Coprime (Nat.card H)) :
    numCyclicSubgroups (G × H) = numCyclicSubgroups G * numCyclicSubgroups H := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, numCyclicSubgroups_eq_sum_totient_inv,
    numCyclicSubgroups_eq_sum_totient_inv, numCyclicSubgroups_eq_sum_totient_inv,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  have hord_cop : (orderOf g).Coprime (orderOf h) :=
    (hcop.coprime_dvd_left (orderOf_dvd_natCard g)).coprime_dvd_right (orderOf_dvd_natCard h)
  rw [Prod.orderOf_mk, hord_cop.lcm_eq_mul, Nat.totient_mul hord_cop, Nat.cast_mul, mul_inv]

end Group

namespace MulEquiv

/-- Isomorphic groups have equal total cyclic subgroup counts $|C(G)| = |C(H)|$. -/
theorem numCyclicSubgroups_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.numCyclicSubgroups G = Group.numCyclicSubgroups H := by
  rw [Group.numCyclicSubgroups_def, Group.numCyclicSubgroups_def]
  refine Nat.card_congr
    { toFun := fun K ↦ ⟨e.mapSubgroup K.val, (e.subgroupMap K.val).isCyclic.mp K.property⟩
      invFun := fun L ↦ ⟨e.symm.mapSubgroup L.val,
          (e.symm.subgroupMap L.val).isCyclic.mp L.property⟩
      left_inv := fun K ↦ Subtype.ext (e.mapSubgroup.left_inv K.val)
      right_inv := fun L ↦ Subtype.ext (e.mapSubgroup.right_inv L.val) }

end MulEquiv

/-! ### 2. Involution Counts -/

namespace Group

/-- The number $\mathcal{O}_2(G) = |\{x \in G \mid x^2 = 1,\, x \neq 1\}|$ of involutions of a
group $G$ (using `Nat.card`, hence equal to $0$ when $G$ has infinitely many involutions). -/
noncomputable def numInvolutions (G : Type*) [Group G] : ℕ :=
  Nat.card {x : G // Group.IsInvolution x}

/-- Definitional formula for `Group.numInvolutions`. -/
lemma numInvolutions_def (G : Type*) [Group G] :
    numInvolutions G = Nat.card {x : G // Group.IsInvolution x} := by rfl

/-- Cardinality formula for `Group.numInvolutions G` over
`Finset.univ.filter (fun x : G ↦ Group.IsInvolution x)`. -/
theorem numInvolutions_eq_card (G : Type*) [Group G] [Fintype G]
    [DecidablePred fun x : G ↦ Group.IsInvolution x] :
    numInvolutions G = (Finset.univ.filter (fun x : G ↦ Group.IsInvolution x)).card := by
  rw [numInvolutions_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Unconditionally in any group $G$, $\mathcal{O}_2(G) = |\Omega_2(G)|$. -/
theorem numInvolutions_eq_natCard_orderSlice_two (G : Type*) [Group G] :
    numInvolutions G = Nat.card (Monoid.orderSlice 2 G) := by
  rw [numInvolutions_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ isInvolution_iff_orderOf_eq_two)

private lemma eq_of_mem_zpowers_involution {G : Type*} [Group G] {x y : G}
    (hx : Group.IsInvolution x) (hy : Group.IsInvolution y) (hyx : y ∈ Subgroup.zpowers x) :
    y = x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyx
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : x ^ (m + m) = 1 := by
      rw [← two_mul, zpow_mul, zpow_two, hx.mul_self, one_zpow]
    exact False.elim (hy.ne_one h1)
  · rw [zpow_add, zpow_mul, zpow_two, hx.mul_self, one_zpow, one_mul, zpow_one]

/-- Unconditionally in any group $G$, $\mathcal{O}_2(G) = n_2(G)$: every involution generates a
unique cyclic subgroup of order $2$, and each cyclic subgroup of order $2$ contains a unique
involution. -/
theorem numInvolutions_eq_cyclicSubgroupCount_two (G : Type*) [Group G] :
    numInvolutions G = cyclicSubgroupCount G 2 := by
  classical
  rw [numInvolutions_def, cyclicSubgroupCount_def]
  have hinv_of_cyc : ∀ H : {K : Subgroup G // IsCyclic K ∧ Nat.card K = 2},
      ∃ x : G, x ∈ H.val ∧ Group.IsInvolution x := by
    rintro ⟨K, hK_cyc, hK_card⟩
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
    have hord : orderOf (g : G) = 2 := by
      rw [Subgroup.orderOf_coe, hg, hK_card]
    exact ⟨g.val, g.property, isInvolution_iff_orderOf_eq_two.mpr hord⟩
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨Subgroup.zpowers x.val, inferInstance,
        by rw [Nat.card_zpowers, x.property.orderOf_eq_two]⟩
      invFun := fun H ↦
        ⟨(hinv_of_cyc H).choose, (hinv_of_cyc H).choose_spec.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        let H : {K : Subgroup G // IsCyclic K ∧ Nat.card K = 2} :=
          ⟨Subgroup.zpowers x.val, inferInstance, by rw [Nat.card_zpowers,
              x.property.orderOf_eq_two]⟩
        exact eq_of_mem_zpowers_involution x.property
          (hinv_of_cyc H).choose_spec.2 (hinv_of_cyc H).choose_spec.1
      right_inv := fun H ↦ Subtype.ext <| by
        have hmem : (hinv_of_cyc H).choose ∈ H.val := (hinv_of_cyc H).choose_spec.1
        have hinv : Group.IsInvolution (hinv_of_cyc H).choose := (hinv_of_cyc H).choose_spec.2
        have : Finite H.val := Nat.finite_of_card_ne_zero (by omega)
        refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem) ?_
        rw [Nat.card_zpowers, hinv.orderOf_eq_two, H.property.2] }

/-- In any finite group $G$, $\mathcal{O}_2(G) \le |G|$. -/
theorem numInvolutions_le_card (G : Type*) [Group G] [Finite G] :
    numInvolutions G ≤ Nat.card G :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- In any finite group $G$, $\mathcal{O}_2(G) \le |G| - 1$ since $1$ is not an involution. -/
theorem numInvolutions_le_card_sub_one (G : Type*) [Group G] [Finite G] :
    numInvolutions G ≤ Nat.card G - 1 := by
  classical
  let _ := Fintype.ofFinite G
  rw [numInvolutions_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_erase_of_mem (Finset.mem_univ (1 : G))]
  refine Finset.card_le_card fun x hx ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
  exact (Finset.mem_filter.mp hx).2.ne_one

/-- Involution count of a direct product of groups whose order-$2$ slices $\Omega_2(G)$ and
$\Omega_2(H)$ are finite (in particular, finite groups):
$\mathcal{O}_2(G \times H) = \mathcal{O}_2(G) + \mathcal{O}_2(H) +
\mathcal{O}_2(G) \mathcal{O}_2(H)$. -/
theorem numInvolutions_prod (G H : Type*) [Group G] [Group H]
    [Finite (Monoid.orderSlice 2 G)] [Finite (Monoid.orderSlice 2 H)] :
    numInvolutions (G × H) =
      numInvolutions G + numInvolutions H + numInvolutions G * numInvolutions H := by
  classical
  have : Finite {g : G // Group.IsInvolution g} := Finite.of_equiv (Monoid.orderSlice 2 G)
    (Equiv.subtypeEquivRight fun _ ↦ isInvolution_iff_orderOf_eq_two.symm)
  have : Finite {h : H // Group.IsInvolution h} := Finite.of_equiv (Monoid.orderSlice 2 H)
    (Equiv.subtypeEquivRight fun _ ↦ isInvolution_iff_orderOf_eq_two.symm)
  let e : {x : G × H // Group.IsInvolution x} ≃
      {g : G // Group.IsInvolution g} ⊕ {h : H // Group.IsInvolution h} ⊕
        ({g : G // Group.IsInvolution g} × {h : H // Group.IsInvolution h}) :=
    { toFun := fun ⟨(g, h), hgh⟩ ↦
        if hg : g = 1 then
          Sum.inr (Sum.inl ⟨h, (Prod.pow_mk g h 2 ▸ hgh.sq_eq_one |> Prod.ext_iff.mp).2,
            fun hh1 ↦ hgh.ne_one (Prod.ext hg hh1)⟩)
        else if hh : h = 1 then
          Sum.inl ⟨g, (Prod.pow_mk g h 2 ▸ hgh.sq_eq_one |> Prod.ext_iff.mp).1, hg⟩
        else
          Sum.inr (Sum.inr
            (⟨g, (Prod.pow_mk g h 2 ▸ hgh.sq_eq_one |> Prod.ext_iff.mp).1, hg⟩,
             ⟨h, (Prod.pow_mk g h 2 ▸ hgh.sq_eq_one |> Prod.ext_iff.mp).2, hh⟩))
      invFun := fun
        | Sum.inl ⟨g, hg⟩ =>
            ⟨(g, 1), ⟨Prod.ext hg.sq_eq_one (one_pow 2),
              fun h1 ↦ hg.ne_one (Prod.ext_iff.mp h1).1⟩⟩
        | Sum.inr (Sum.inl ⟨h, hh⟩) =>
            ⟨(1, h), ⟨Prod.ext (one_pow 2) hh.sq_eq_one,
              fun h1 ↦ hh.ne_one (Prod.ext_iff.mp h1).2⟩⟩
        | Sum.inr (Sum.inr (⟨g, hg⟩, ⟨h, hh⟩)) =>
            ⟨(g, h), ⟨Prod.ext hg.sq_eq_one hh.sq_eq_one,
              fun h1 ↦ hg.ne_one (Prod.ext_iff.mp h1).1⟩⟩
      left_inv := by
        rintro ⟨⟨g, h⟩, hgh⟩
        by_cases hg : g = 1
        · subst hg
          simp
        · by_cases hh : h = 1
          · subst hh
            simp [hg]
          · simp [hg, hh]
      right_inv := by
        rintro (⟨g, hg⟩ | ⟨h, hh⟩ | ⟨⟨g, hg⟩, ⟨h, hh⟩⟩)
        · simp [hg.ne_one]
        · simp
        · simp [hg.ne_one, hh.ne_one] }
  rw [numInvolutions_def, numInvolutions_def, numInvolutions_def, Nat.card_congr e,
    Nat.card_sum, Nat.card_sum, Nat.card_prod, add_assoc]

end Group

namespace MulEquiv

/-- Isomorphic groups have equal involution counts $\mathcal{O}_2(G) = \mathcal{O}_2(H)$. -/
theorem numInvolutions_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.numInvolutions G = Group.numInvolutions H := by
  rw [Group.numInvolutions_eq_natCard_orderSlice_two,
    Group.numInvolutions_eq_natCard_orderSlice_two, e.natCard_orderSlice_eq 2]

end MulEquiv

/-! ### 3. Order-Two Partition Identities and Parity -/

namespace Group

private lemma sum_divisors_split_two {N : ℕ} (hN : N ≠ 0) (f : ℕ → ℕ)
    (hf2 : ¬ 2 ∣ N → f 2 = 0) :
    ∑ d ∈ N.divisors, f d =
      f 1 + f 2 + ∑ d ∈ N.divisors.filter (2 < ·), f d := by
  rw [← Finset.sum_filter_add_sum_filter_not N.divisors (fun d ↦ d ≤ 2)]
  have hnot : N.divisors.filter (fun d ↦ ¬ d ≤ 2) = N.divisors.filter (2 < ·) := by
    ext d
    simp only [Finset.mem_filter, not_le]
  rw [hnot]
  congr 1
  by_cases h2 : 2 ∣ N
  · have hpair : N.divisors.filter (fun d ↦ d ≤ 2) = {1, 2} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hdN, _⟩, hd2⟩ ↦ ?_, ?_⟩
      · have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdN (Nat.pos_of_ne_zero hN)
        omega
      · rintro (rfl | rfl)
        · exact ⟨⟨one_dvd N, hN⟩, by decide⟩
        · exact ⟨⟨h2, hN⟩, le_rfl⟩
    rw [hpair, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  · have hsing : N.divisors.filter (fun d ↦ d ≤ 2) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hdN, _⟩, hd2⟩ ↦ ?_, fun hd1 ↦ hd1 ▸ ⟨⟨one_dvd N, hN⟩, by decide⟩⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdN (Nat.pos_of_ne_zero hN)
      rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
      · rfl
      · exact False.elim (h2 hdN)
    rw [hsing, Finset.sum_singleton, hf2 h2, add_zero]

private lemma cyclicSubgroupCount_two_eq_zero_of_not_dvd (G : Type*) [Group G]
    (h2 : ¬ 2 ∣ Nat.card G) : cyclicSubgroupCount G 2 = 0 := by
  rw [cyclicSubgroupCount_def]
  have : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = 2} :=
    ⟨fun ⟨H, _, hcard⟩ ↦ h2 (hcard ▸ Subgroup.card_subgroup_dvd_card H)⟩
  exact Nat.card_of_isEmpty

/-- Order partition of a finite group $G$ isolating the identity and involutions:
$|G| = 1 + \mathcal{O}_2(G) + \sum_{d \mid |G|,\, d > 2} \varphi(d) n_d(G)$. -/
theorem natCard_eq_one_add_numInvolutions_add_sum (G : Type*) [Group G] [Finite G] :
    Nat.card G = 1 + numInvolutions G +
      ∑ d ∈ (Nat.card G).divisors.filter (2 < ·), d.totient * cyclicSubgroupCount G d := by
  have hpow : Monoid.powSolSet (Nat.card G) G = Set.univ := by
    ext x
    simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
    exact pow_card_eq_one'
  have hcard_eq : Nat.card (Monoid.powSolSet (Nat.card G) G) = Nat.card G := by
    rw [hpow, Nat.card_coe_set_eq, Set.ncard_univ]
  rw [Monoid.natCard_powSolSet_eq_sum_divisors Nat.card_pos.ne'] at hcard_eq
  have hsum : Nat.card G =
      ∑ d ∈ (Nat.card G).divisors, d.totient * cyclicSubgroupCount G d :=
    hcard_eq.symm.trans
      (Finset.sum_congr rfl fun d _ ↦ natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount d)
  conv_lhs => rw [hsum]
  rw [sum_divisors_split_two Nat.card_pos.ne'
    (fun d ↦ d.totient * cyclicSubgroupCount G d)
    (fun h2 ↦ by rw [cyclicSubgroupCount_two_eq_zero_of_not_dvd G h2, mul_zero])]
  simp [numInvolutions_eq_cyclicSubgroupCount_two]

/-- Partition of the cyclic subgroups of a finite group $G$ into $\bot$, subgroups of order $2$,
and cyclic subgroups of order $> 2$:
$|C(G)| = 1 + \mathcal{O}_2(G) + \sum_{d \mid |G|,\, d > 2} n_d(G)$. -/
theorem numCyclicSubgroups_eq_one_add_numInvolutions_add_sum (G : Type*) [Group G] [Finite G] :
    numCyclicSubgroups G = 1 + numInvolutions G +
      ∑ d ∈ (Nat.card G).divisors.filter (2 < ·), cyclicSubgroupCount G d := by
  rw [numCyclicSubgroups_eq_sum_cyclicSubgroupCount,
    sum_divisors_split_two Nat.card_pos.ne' (cyclicSubgroupCount G)
      (cyclicSubgroupCount_two_eq_zero_of_not_dvd G),
    cyclicSubgroupCount_one, numInvolutions_eq_cyclicSubgroupCount_two]

/-- In any finite group $G$, $|G| - 1 - \mathcal{O}_2(G)$ is even (since non-involution
non-identity elements pair up with their distinct inverses, or equivalently $\varphi(d)$ is even
for all $d > 2$). -/
theorem even_natCard_sub_one_sub_numInvolutions (G : Type*) [Group G] [Finite G] :
    Even (Nat.card G - 1 - numInvolutions G) := by
  have hpart := natCard_eq_one_add_numInvolutions_add_sum G
  have hsub : Nat.card G - 1 - numInvolutions G =
      ∑ d ∈ (Nat.card G).divisors.filter (2 < ·), d.totient * cyclicSubgroupCount G d := by
    omega
  rw [hsub]
  refine Finset.even_sum _ fun d hd ↦ ?_
  exact Even.mul_right (Nat.totient_even (Finset.mem_filter.mp hd).2) _

end Group

/-! ### 4. Normality Criteria, Direct-Product Scaling, and Extremal Bounds -/

namespace Group

/-- A cyclic subgroup $H \le G$ that is the unique cyclic subgroup of its cardinality in $G$ is
normal in $G$. -/
theorem normal_of_unique_cyclicSubgroup {G : Type*} [Group G]
    (H : Subgroup G) [IsCyclic H]
    (huniq : ∀ K : Subgroup G, IsCyclic K → Nat.card K = Nat.card H → K = H) :
    H.Normal := by
  refine ⟨fun h hh g ↦ ?_⟩
  let φ : G ≃* G := MulAut.conj g
  let K : Subgroup G := H.map φ.toMonoidHom
  have hK_cyc : IsCyclic K := isCyclic_of_surjective _ (φ.subgroupMap H).surjective
  have hK_card : Nat.card K = Nat.card H := (Nat.card_congr (φ.subgroupMap H).toEquiv).symm
  have hKH : K = H := huniq K hK_cyc hK_card
  rw [← hKH]
  exact ⟨h, hh, rfl⟩

/-- A cyclic subgroup $H \le G$ of a finite group satisfying $n_{|H|}(G) = 1$ is normal in $G$. -/
theorem normal_of_cyclicSubgroupCount_eq_one {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [IsCyclic H] (hcnt : cyclicSubgroupCount G (Nat.card H) = 1) :
    H.Normal := by
  refine normal_of_unique_cyclicSubgroup H fun K hK_cyc hK_card ↦ ?_
  have : Finite (Subgroup G) := finite_subgroup_of_finite G
  have : Finite {L : Subgroup G // IsCyclic L ∧ Nat.card L = Nat.card H} := Subtype.finite
  rw [cyclicSubgroupCount_def] at hcnt
  have : Subsingleton {L : Subgroup G // IsCyclic L ∧ Nat.card L = Nat.card H} :=
    Finite.card_le_one_iff_subsingleton.mp hcnt.le
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨K, hK_cyc, hK_card⟩ :
      {L : Subgroup G // IsCyclic L ∧ Nat.card L = Nat.card H}) ⟨H, ‹IsCyclic H›, rfl⟩)

private lemma totient_lcm_two_eq (d : ℕ) : (Nat.lcm d 2).totient = d.totient := by
  by_cases h2 : 2 ∣ d
  · rw [Nat.lcm_eq_left h2]
  · have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, Nat.totient_two, mul_one]

/-- Doubling of cyclic subgroups under direct product with $C_p$: for any finite group $G$ and
prime $p$ with either $p = 2$ or $p \nmid |G|$,
$|C(G \times C_p)| = 2 |C(G)|$. -/
theorem numCyclicSubgroups_prod_zmod_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hdiv : p = 2 ∨ ¬ p ∣ Nat.card G) :
    numCyclicSubgroups (G × Multiplicative (ZMod p)) = 2 * numCyclicSubgroups G := by
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hdiv
  have : NeZero p := ⟨hp.ne_zero⟩
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, Nat.cast_ofNat, numCyclicSubgroups_eq_sum_totient_inv,
    numCyclicSubgroups_eq_sum_totient_inv, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ
    (fun y : Multiplicative (ZMod p) ↦ ((orderOf (g, y)).totient : ℚ)⁻¹)
    (Finset.mem_univ (1 : Multiplicative (ZMod p)))]
  have hone : ((orderOf (g, (1 : Multiplicative (ZMod p)))).totient : ℚ)⁻¹ =
      ((orderOf g).totient : ℚ)⁻¹ := by
    rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right]
  have hy_ord : ∀ y ∈ Finset.univ.erase (1 : Multiplicative (ZMod p)), orderOf y = p := by
    intro y hy
    have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
    have hdvd : orderOf y ∣ p := by
      simpa [Fintype.card_multiplicative, ZMod.card] using orderOf_dvd_card (x := y)
    exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left (mt orderOf_eq_one_iff.mp hy1)
  have herase_card : (Finset.univ.erase (1 : Multiplicative (ZMod p))).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_multiplicative, ZMod.card]
  rcases hdiv with rfl | hndvd
  · have hsum_erase :
        ∑ y ∈ Finset.univ.erase (1 : Multiplicative (ZMod 2)),
            ((orderOf (g, y)).totient : ℚ)⁻¹ =
          ((orderOf g).totient : ℚ)⁻¹ := by
      have hterm : ∀ y ∈ Finset.univ.erase (1 : Multiplicative (ZMod 2)),
          ((orderOf (g, y)).totient : ℚ)⁻¹ = ((orderOf g).totient : ℚ)⁻¹ := fun y hy ↦ by
        rw [Prod.orderOf_mk, hy_ord y hy, totient_lcm_two_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, herase_card, nsmul_eq_mul]
      norm_num
    rw [hone, hsum_erase, two_mul]
  · have hcop : (orderOf g).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hpg ↦ hndvd (hpg.trans orderOf_dvd_card)).symm
    have hp_sub_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := by
      have := hp.one_lt
      exact Nat.cast_ne_zero.mpr (by omega)
    have hsum_erase :
        ∑ y ∈ Finset.univ.erase (1 : Multiplicative (ZMod p)),
            ((orderOf (g, y)).totient : ℚ)⁻¹ =
          ((orderOf g).totient : ℚ)⁻¹ := by
      have hterm : ∀ y ∈ Finset.univ.erase (1 : Multiplicative (ZMod p)),
          ((orderOf (g, y)).totient : ℚ)⁻¹ =
            ((orderOf g).totient : ℚ)⁻¹ * ((p - 1 : ℕ) : ℚ)⁻¹ := fun y hy ↦ by
        rw [Prod.orderOf_mk, hy_ord y hy, hcop.lcm_eq_mul, Nat.totient_mul hcop,
          Nat.totient_prime hp, Nat.cast_mul, mul_inv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, herase_card, nsmul_eq_mul,
        mul_left_comm, mul_inv_cancel₀ hp_sub_ne, mul_one]
    rw [hone, hsum_erase, two_mul]

/-- Two-sided rational bounds on $|C(G)|$ for a finite group $G$ having
$\mathcal{O}_2(G) = |G| - r$ involutions ($1 < r < |G|$):
$|G| - (r - 2) \le |C(G)| \le |G| - \frac{r - 1}{2}$. -/
theorem numCyclicSubgroups_bounds_of_numInvolutions {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hr1 : 1 < r) (hr2 : r < Nat.card G)
    (hO2 : numInvolutions G = Nat.card G - r) :
    (Nat.card G : ℚ) - (r - 2 : ℕ) ≤ numCyclicSubgroups G ∧
      (numCyclicSubgroups G : ℚ) ≤ Nat.card G - (r - 1 : ℚ) / 2 := by
  classical
  let _ := Fintype.ofFinite G
  have hcard_eq : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  rw [hcard_eq] at hr2 hO2 ⊢
  refine ⟨?_, ?_⟩
  · have hnat_part := natCard_eq_one_add_numInvolutions_add_sum G
    rw [hcard_eq, hO2] at hnat_part
    have hsum_pos :
        0 < ∑ d ∈ (Fintype.card G).divisors.filter (2 < ·),
          d.totient * cyclicSubgroupCount G d := by
      omega
    have hex : ∃ d₀ ∈ (Fintype.card G).divisors.filter (2 < ·),
        0 < d₀.totient * cyclicSubgroupCount G d₀ := by
      by_contra h0
      push Not at h0
      simp only [Nat.le_zero] at h0
      rw [Finset.sum_eq_zero h0] at hsum_pos
      omega
    obtain ⟨d₀, hd₀_mem, hd₀_pos⟩ := hex
    have hc_pos : 0 < cyclicSubgroupCount G d₀ := Nat.pos_of_mul_pos_left hd₀_pos
    have h1_le_sum :
        1 ≤ ∑ d ∈ (Fintype.card G).divisors.filter (2 < ·), cyclicSubgroupCount G d :=
      le_trans hc_pos
        (Finset.single_le_sum (f := fun d ↦ cyclicSubgroupCount G d)
          (fun _ _ ↦ Nat.zero_le _) hd₀_mem)
    have hcyc_part := numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
    rw [hcard_eq, hO2] at hcyc_part
    have hle_nat : Fintype.card G - (r - 2) ≤ numCyclicSubgroups G := by omega
    have hcast_le : ((Fintype.card G - (r - 2) : ℕ) : ℚ) ≤ (numCyclicSubgroups G : ℚ) :=
      Nat.cast_le.mpr hle_nat
    rwa [Nat.cast_sub (by omega)] at hcast_le
  · rw [numCyclicSubgroups_eq_sum_totient_inv]
    let S₁ : Finset G := Finset.univ.filter fun x : G ↦ orderOf x ≤ 2
    let S₂ : Finset G := Finset.univ.filter fun x : G ↦ 2 < orderOf x
    have hsplit : (∑ x : G, ((orderOf x).totient : ℚ)⁻¹) =
        (∑ x ∈ S₁, ((orderOf x).totient : ℚ)⁻¹) +
          (∑ x ∈ S₂, ((orderOf x).totient : ℚ)⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : G ↦ orderOf x ≤ 2)]
      congr 2
      ext x
      simp [S₂]
    have hS₁_eq : S₁ = insert (1 : G) (Finset.univ.filter fun x : G ↦ Group.IsInvolution x) := by
      ext x
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        isInvolution_iff_orderOf_eq_two]
      have hpos : 0 < orderOf x := orderOf_pos x
      rw [← orderOf_eq_one_iff]
      omega
    have h1_notMem : (1 : G) ∉ Finset.univ.filter (fun x : G ↦ Group.IsInvolution x) :=
      Finset.mem_filter.not.mpr fun h ↦ not_isInvolution_one h.2
    have hS₁_card : S₁.card = 1 + numInvolutions G := by
      rw [hS₁_eq, Finset.card_insert_of_notMem h1_notMem, numInvolutions_eq_card, add_comm]
    have hS₁_sum : ∑ x ∈ S₁, ((orderOf x).totient : ℚ)⁻¹ = (S₁.card : ℚ) := by
      have hterm : ∀ x ∈ S₁, ((orderOf x).totient : ℚ)⁻¹ = (1 : ℚ) := fun x hx ↦ by
        have hx2 : orderOf x ≤ 2 := (Finset.mem_filter.mp hx).2
        have hx0 : 0 < orderOf x := orderOf_pos x
        rcases (by omega : orderOf x = 1 ∨ orderOf x = 2) with h | h <;> simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hS₂_card : S₂.card = r - 1 := by
      have hcard_add := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset G)) (fun x : G ↦ orderOf x ≤ 2)
      have hS₂_neg : Finset.univ.filter (fun x : G ↦ ¬ orderOf x ≤ 2) = S₂ := by
        ext x
        simp [S₂]
      rw [hS₂_neg, Finset.card_univ, hS₁_card, hO2] at hcard_add
      omega
    have hS₂_sum : ∑ x ∈ S₂, ((orderOf x).totient : ℚ)⁻¹ ≤ (S₂.card : ℚ) * (1 / 2) := by
      have hterm : ∀ x ∈ S₂, ((orderOf x).totient : ℚ)⁻¹ ≤ (1 / 2 : ℚ) := fun x hx ↦ by
        have hx2 : 2 < orderOf x := (Finset.mem_filter.mp hx).2
        have heven : Even (orderOf x).totient := Nat.totient_even hx2
        have hpos : 0 < (orderOf x).totient := Nat.totient_pos.mpr (by omega)
        obtain ⟨k, hk⟩ := heven
        have h2_le : (2 : ℚ) ≤ ((orderOf x).totient : ℚ) := by
          exact_mod_cast (by omega : 2 ≤ (orderOf x).totient)
        rw [one_div]
        exact inv_anti₀ (by norm_num) h2_le
      exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [hsplit, hS₁_sum, hS₁_card, hO2]
    have hle_sum :
        ((1 + (Fintype.card G - r) : ℕ) : ℚ) + ∑ x ∈ S₂, ((orderOf x).totient : ℚ)⁻¹ ≤
          ((1 + (Fintype.card G - r) : ℕ) : ℚ) + (S₂.card : ℚ) * (1 / 2) :=
      add_le_add_right hS₂_sum _
    refine hle_sum.trans_eq ?_
    rw [hS₂_card, Nat.cast_add, Nat.cast_one, Nat.cast_sub hr2.le, Nat.cast_sub hr1.le]
    ring

/-- Characterization of finite elementary abelian $2$-groups by involution count:
a finite group $G$ satisfies $\mathcal{O}_2(G) = |G| - 1$ if and only if
$G \simeq^* (\mathrm{Fin}\ n \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}))$ for some
$n \in \mathbb{N}$. -/
theorem numInvolutions_eq_card_sub_one_iff {G : Type*} [Group G] [Finite G] :
    numInvolutions G = Nat.card G - 1 ↔
      ∃ n : ℕ, Nonempty (G ≃* (Fin n → Multiplicative (ZMod 2))) := by
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro hO2
    let I : Finset G := Finset.univ.filter fun x : G ↦ Group.IsInvolution x
    have hsub : I ⊆ Finset.univ.erase (1 : G) := fun x hx ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne_one, Finset.mem_univ x⟩
    have hcard_eq : I.card = (Finset.univ.erase (1 : G)).card := by
      rw [← numInvolutions_eq_card, hO2, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    have hI_eq : I = Finset.univ.erase (1 : G) :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hsq : ∀ x : G, x ^ 2 = 1 := fun x ↦ by
      by_cases hx : x = 1
      · rw [hx, one_pow]
      · have hxI : x ∈ I := hI_eq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
        exact (Finset.mem_filter.mp hxI).2.sq_eq_one
    have : IsMulCommutative G := ⟨⟨fun x y ↦ by
      have hxx : x * x = 1 := by simpa [sq] using hsq x
      have hyy : y * y = 1 := by simpa [sq] using hsq y
      have hxy : (x * y) * (x * y) = 1 := by simpa [sq] using hsq (x * y)
      calc x * y = x * 1 * y := by rw [mul_one]
        _ = x * ((x * y) * (x * y)) * y := by rw [hxy]
        _ = (x * x) * (y * x) * (y * y) := by simp only [mul_assoc]
        _ = y * x := by rw [hxx, hyy, one_mul, mul_one]⟩⟩
    have hexp : Monoid.exponent G ∣ 2 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hsq
    have hP : IsPGroup 2 G := fun x ↦ ⟨1, by simpa using hsq x⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
    obtain ⟨e⟩ := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow
      Nat.prime_two hexp hn
    let ePi : Multiplicative (Fin n → ZMod 2) ≃* (Fin n → Multiplicative (ZMod 2)) :=
      { toFun := fun x i ↦ Multiplicative.ofAdd (Multiplicative.toAdd x i)
        invFun := fun f ↦ Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact ⟨n, ⟨e.trans ePi⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    have hsq : ∀ x : G, x ^ 2 = 1 := fun x ↦ by
      apply e.injective
      rw [map_pow, map_one]
      ext i
      have h2 : (e x i) ^ 2 = 1 := by
        generalize e x i = y
        fin_cases y <;> decide
      exact h2
    have hI_eq : Finset.univ.filter (fun x : G ↦ Group.IsInvolution x) =
        Finset.univ.erase (1 : G) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isInvolution_iff,
        Finset.mem_erase, ne_eq, hsq x]
      tauto
    rw [numInvolutions_eq_card, hI_eq, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]

end Group

/-! ### 5. Specializations to Cyclic, Dihedral, and Quaternion Groups -/

section Specializations

private lemma infinite_cyclicSubgroups_of_infinite_isCyclic (G : Type*) [Group G] [Infinite G]
    [IsCyclic G] : Infinite (Group.cyclicSubgroups G) := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  have hord : orderOf g = 0 := by
    by_contra h0
    have hfin : Finite (Subgroup.zpowers g) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact h0)
    have htop : (⊤ : Subgroup G) = Subgroup.zpowers g := hg.symm
    have hfinG : Finite G := Finite.of_equiv (Subgroup.zpowers g)
      ((Subgroup.topEquiv).symm.trans (MulEquiv.subgroupCongr htop)).toEquiv.symm
    exact not_finite G
  let f : ℕ → Group.cyclicSubgroups G :=
    fun n ↦ ⟨Subgroup.zpowers (g ^ n), Group.zpowers_mem_cyclicSubgroups (g ^ n)⟩
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  have hsub : Subgroup.zpowers (g ^ m) = Subgroup.zpowers (g ^ n) := congrArg Subtype.val hmn
  have hm_dvd_n : n ∣ m := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hsub ▸ Subgroup.mem_zpowers (g ^ m))
    have hpow : g ^ ((n : ℤ) * k) = g ^ (m : ℤ) := by
      simpa [← zpow_natCast, ← zpow_mul] using hk
    have heq : (n : ℤ) * k = (m : ℤ) := by
      have hmod := zpow_eq_zpow_iff_modEq.mp hpow
      rwa [hord, Nat.cast_zero, Int.modEq_zero_iff] at hmod
    exact Int.natCast_dvd_natCast.mp ⟨k, heq.symm⟩
  have hn_dvd_m : m ∣ n := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hsub.symm ▸ Subgroup.mem_zpowers (g ^ n))
    have hpow : g ^ ((m : ℤ) * k) = g ^ (n : ℤ) := by
      simpa [← zpow_natCast, ← zpow_mul] using hk
    have heq : (m : ℤ) * k = (n : ℤ) := by
      have hmod := zpow_eq_zpow_iff_modEq.mp hpow
      rwa [hord, Nat.cast_zero, Int.modEq_zero_iff] at hmod
    exact Int.natCast_dvd_natCast.mp ⟨k, heq.symm⟩
  exact Nat.dvd_antisymm hn_dvd_m hm_dvd_n

/-- In any cyclic group $G$ (finite or infinite), $|C(G)| = \sigma_0(|G|)$. -/
theorem IsCyclic.numCyclicSubgroups_eq (G : Type*) [Group G] [IsCyclic G] :
    Group.numCyclicSubgroups G = ArithmeticFunction.sigma 0 (Nat.card G) := by
  by_cases hfin : Finite G
  · rw [Group.numCyclicSubgroups_def, IsCyclic.cyclicSubgroups_eq_univ, Nat.card_coe_set_eq,
      Set.ncard_univ, TauCeti.card_subgroups_eq_card_divisors, ArithmeticFunction.sigma_zero_apply]
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    have : Infinite (Group.cyclicSubgroups G) := infinite_cyclicSubgroups_of_infinite_isCyclic G
    rw [Group.numCyclicSubgroups_def, Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]
    simp

/-- In any finite cyclic group $G$, $\mathcal{O}_2(G) = 1$ if $2 \mid |G|$ and $0$ otherwise. -/
theorem IsCyclic.numInvolutions_eq (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Group.numInvolutions G = if 2 ∣ Nat.card G then 1 else 0 := by
  rw [Group.numInvolutions_eq_cyclicSubgroupCount_two, IsCyclic.cyclicSubgroupCount_eq]

/-- Total cyclic subgroup count of $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$:
$|C(C_n)| = \sigma_0(n)$ for all $n \in \mathbb{N}$ (including $n = 0$). -/
@[simp]
theorem Group.numCyclicSubgroups_multiplicative_zmod (n : ℕ) :
    Group.numCyclicSubgroups (Multiplicative (ZMod n)) = ArithmeticFunction.sigma 0 n := by
  rw [IsCyclic.numCyclicSubgroups_eq, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Involution count of $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$ for nonzero $n$:
$\mathcal{O}_2(C_n) = 1$ if $2 \mid n$ and $0$ otherwise. -/
@[simp]
theorem Group.numInvolutions_multiplicative_zmod (n : ℕ) [NeZero n] :
    Group.numInvolutions (Multiplicative (ZMod n)) = if 2 ∣ n then 1 else 0 := by
  rw [IsCyclic.numInvolutions_eq, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Involution count of the infinite cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/0\mathbb{Z})$
is $0$. -/
theorem Group.numInvolutions_multiplicative_zmod_zero :
    Group.numInvolutions (Multiplicative (ZMod 0)) = 0 := by
  rw [Group.numInvolutions_def]
  have : IsEmpty {x : Multiplicative (ZMod 0) // Group.IsInvolution x} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have hsq := congrArg Multiplicative.toAdd hx.sq_eq_one
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, mul_eq_zero] at hsq
    rcases hsq with h2 | h0
    · exact absurd h2 (by decide)
    · exact hx.ne_one (Multiplicative.toAdd.injective h0)
  exact Nat.card_of_isEmpty

private lemma castHom_one_val_eq {n : ℕ} (hn : 0 < n) (j : ZMod n) :
    (ZMod.castHom (Nat.div_dvd_of_dvd (one_dvd n)) (ZMod (n / 1)) j).val = j.val := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n / 1) := ⟨by simpa using hn.ne'⟩
  have hj : j = ((j.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val j).symm
  conv_lhs =>
    rw [hj, map_natCast]
  rw [ZMod.val_natCast_of_lt (by simpa using j.val_lt)]

/-- Total cyclic subgroup count of the finite dihedral group `DihedralGroup n` ($n \neq 0$):
$|C(D_n)| = \sigma_0(n) + n$ ($\sigma_0(n)$ rotation subgroups and $n$ reflection subgroups of
order $2$). -/
theorem DihedralGroup.numCyclicSubgroups_eq (n : ℕ) [NeZero n] :
    Group.numCyclicSubgroups (DihedralGroup n) = ArithmeticFunction.sigma 0 n + n := by
  classical
  have hn : 0 < n := NeZero.pos n
  let R := TauCeti.dihedralRotations n
  have hfinSub : Finite (Subgroup (DihedralGroup n)) :=
    Finite.of_injective (SetLike.coe : Subgroup (DihedralGroup n) → Set (DihedralGroup n))
      SetLike.coe_injective
  have hfinCyc : Finite (Group.cyclicSubgroups (DihedralGroup n)) := Subtype.finite
  let eSplit : Group.cyclicSubgroups (DihedralGroup n) ≃
      {H : Group.cyclicSubgroups (DihedralGroup n) // H.val ≤ R} ⊕
        {H : Group.cyclicSubgroups (DihedralGroup n) // ¬ H.val ≤ R} :=
    (Equiv.sumCompl (fun H : Group.cyclicSubgroups (DihedralGroup n) ↦ H.val ≤ R)).symm
  let eRot : {H : Group.cyclicSubgroups (DihedralGroup n) // H.val ≤ R} ≃ Set.Iic R :=
    { toFun := fun H ↦ ⟨H.val.val, H.property⟩
      invFun := fun H ↦
        ⟨⟨H.val, isCyclic_of_surjective _
            (Subgroup.subgroupOfEquivOfLe H.property).surjective⟩, H.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcyc_one : ∀ j : ZMod n, IsCyclic (DihedralGroup.dihedralSubgroup n 1 j) := fun j ↦ by
    have hcard : Nat.card (DihedralGroup 1) = 2 := by rw [DihedralGroup.nat_card]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hD1 : IsCyclic (DihedralGroup 1) := isCyclic_of_prime_card hcard
    exact isCyclic_of_surjective _
      (DihedralGroup.dihedralSubgroupMulEquiv hn (one_dvd n) j).symm.surjective
  have hp_eq_one : ∀ H : {H : Group.cyclicSubgroups (DihedralGroup n) // ¬ H.val ≤ R},
      (DihedralGroup.nonRotationSubgroupEquiv hn ⟨H.val.val, H.property⟩).1.val = 1 := by
    intro ⟨⟨H, hH_cyc⟩, hH_not⟩
    have : IsCyclic H := hH_cyc
    set p := DihedralGroup.nonRotationSubgroupEquiv hn ⟨H, hH_not⟩
    have hd : p.1.val ∣ n := (Nat.mem_divisors.mp p.1.property).1
    have hHeq : H = DihedralGroup.dihedralSubgroup n p.1.val (p.2.val : ZMod n) := by
      have hsymm := (DihedralGroup.nonRotationSubgroupEquiv hn).symm_apply_apply ⟨H, hH_not⟩
      exact (congrArg Subtype.val hsymm).symm
    have hD_cyc : IsCyclic (DihedralGroup p.1.val) := by
      have eIso : H ≃* DihedralGroup p.1.val :=
        (MulEquiv.subgroupCongr hHeq).trans (DihedralGroup.dihedralSubgroupMulEquiv hn hd _)
      exact isCyclic_of_surjective _ eIso.surjective
    by_contra hp1
    have hp_pos : 0 < p.1.val := Nat.pos_of_dvd_of_pos hd hn
    exact DihedralGroup.not_isCyclic_of_two_le (by omega) hD_cyc
  let eNonRot : {H : Group.cyclicSubgroups (DihedralGroup n) // ¬ H.val ≤ R} ≃ ZMod n :=
    { toFun := fun H ↦
        ((DihedralGroup.nonRotationSubgroupEquiv hn ⟨H.val.val, H.property⟩).2.val : ZMod n)
      invFun := fun j ↦
        ⟨⟨DihedralGroup.dihedralSubgroup n 1 j, hcyc_one j⟩,
          DihedralGroup.dihedralSubgroup_not_le_rotations n 1 j⟩
      left_inv := fun H ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hp1 := hp_eq_one H
        let S : {K : Subgroup (DihedralGroup n) // ¬ K ≤ R} := ⟨H.val.val, H.property⟩
        change DihedralGroup.dihedralSubgroup n 1
          ((DihedralGroup.nonRotationSubgroupEquiv hn S).2.val : ZMod n) = S.val
        have hHeq : S.val = DihedralGroup.dihedralSubgroup n
            (DihedralGroup.nonRotationSubgroupEquiv hn S).1.val
            ((DihedralGroup.nonRotationSubgroupEquiv hn S).2.val : ZMod n) :=
          (congrArg Subtype.val
            ((DihedralGroup.nonRotationSubgroupEquiv hn).symm_apply_apply S)).symm
        rw [hHeq]
        generalize DihedralGroup.nonRotationSubgroupEquiv hn S = p at hp1 ⊢
        rcases p with ⟨⟨d, hd⟩, j₀⟩
        dsimp only at hp1 ⊢
        subst hp1
        rfl
      right_inv := fun j ↦ by
        dsimp only
        rw [DihedralGroup.nonRotationSubgroupEquiv_dihedralSubgroup hn (one_dvd n) j,
          castHom_one_val_eq hn j, ZMod.natCast_zmod_val] }
  have : Finite {H : Group.cyclicSubgroups (DihedralGroup n) // H.val ≤ R} := Subtype.finite
  have : Finite {H : Group.cyclicSubgroups (DihedralGroup n) // ¬ H.val ≤ R} := Subtype.finite
  rw [Group.numCyclicSubgroups_def, Nat.card_congr eSplit, Nat.card_sum,
    Nat.card_congr eRot, DihedralGroup.natCard_rotationSubgroups hn,
    Nat.card_congr eNonRot, Nat.card_zmod]

/-- Involution count of the finite dihedral group `DihedralGroup n` ($n \neq 0$):
$\mathcal{O}_2(D_n) = n + 1$ if $2 \mid n$ and $n$ otherwise (the $n$ reflections `sr i`, plus the
central rotation `r (n / 2)` when $n$ is even). -/
theorem DihedralGroup.numInvolutions_eq (n : ℕ) [NeZero n] :
    Group.numInvolutions (DihedralGroup n) = if 2 ∣ n then n + 1 else n := by
  have hr_inv : ∀ i : ZMod n,
      Group.IsInvolution (DihedralGroup.r i) ↔ Group.IsInvolution (Multiplicative.ofAdd i) := by
    intro i
    simp only [Group.isInvolution_iff, ne_eq, sq, DihedralGroup.r_mul_r, ← ofAdd_add,
      DihedralGroup.one_def, DihedralGroup.r.injEq, ← ofAdd_zero, Equiv.apply_eq_iff_eq]
  let e : {g : DihedralGroup n // Group.IsInvolution g} ≃
      {x : Multiplicative (ZMod n) // Group.IsInvolution x} ⊕ ZMod n :=
    { toFun := fun ⟨g, hg⟩ ↦
        match g with
        | DihedralGroup.r i => Sum.inl ⟨Multiplicative.ofAdd i, (hr_inv i).mp hg⟩
        | DihedralGroup.sr i => Sum.inr i
      invFun := fun
        | Sum.inl ⟨x, hx⟩ =>
            ⟨DihedralGroup.r (Multiplicative.toAdd x),
              (hr_inv (Multiplicative.toAdd x)).mpr (by simpa using hx)⟩
        | Sum.inr i => ⟨DihedralGroup.sr i,
            Group.isInvolution_iff_orderOf_eq_two.mpr (DihedralGroup.orderOf_sr i)⟩
      left_inv := by
        rintro ⟨i | i, _⟩
        · simp
        · rfl
      right_inv := by
        rintro (⟨x, _⟩ | i)
        · simp
        · rfl }
  rw [Group.numInvolutions_def, Nat.card_congr e, Nat.card_sum, ← Group.numInvolutions_def,
    Group.numInvolutions_multiplicative_zmod n, Nat.card_zmod]
  split_ifs <;> omega

private lemma castHom_one_two_mul_val_eq {n : ℕ} (hn : 0 < n) (j : ZMod n) :
    (ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd (one_dvd n)) 2) (ZMod (n / 1))
      (j.val : ZMod (2 * n))).val = j.val := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero two_ne_zero hn.ne'⟩
  have : NeZero (n / 1) := ⟨by simpa using hn.ne'⟩
  have hcast :
      ZMod.castHom (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd (one_dvd n)) 2) (ZMod (n / 1))
        (j.val : ZMod (2 * n)) = ((j.val : ℕ) : ZMod (n / 1)) := by
    rw [map_natCast]
  rw [hcast, ZMod.val_natCast_of_lt (by simpa using j.val_lt)]

/-- Total cyclic subgroup count of the finite dicyclic / generalized quaternion group
`QuaternionGroup n` ($n \neq 0$):
$|C(Q_n)| = \sigma_0(2n) + n$ ($\sigma_0(2n)$ cyclic subgroups inside the rotation subgroup $A_n$
plus $n$ cyclic subgroups of order $4$ generated by `xa j`). -/
theorem QuaternionGroup.numCyclicSubgroups_eq (n : ℕ) [NeZero n] :
    Group.numCyclicSubgroups (QuaternionGroup n) = ArithmeticFunction.sigma 0 (2 * n) + n := by
  classical
  have hn : 0 < n := NeZero.pos n
  let R := TauCeti.quaternionRotations n
  have hfinSub : Finite (Subgroup (QuaternionGroup n)) :=
    Finite.of_injective (SetLike.coe : Subgroup (QuaternionGroup n) → Set (QuaternionGroup n))
      SetLike.coe_injective
  have hfinCyc : Finite (Group.cyclicSubgroups (QuaternionGroup n)) := Subtype.finite
  let eSplit : Group.cyclicSubgroups (QuaternionGroup n) ≃
      {H : Group.cyclicSubgroups (QuaternionGroup n) // H.val ≤ R} ⊕
        {H : Group.cyclicSubgroups (QuaternionGroup n) // ¬ H.val ≤ R} :=
    (Equiv.sumCompl (fun H : Group.cyclicSubgroups (QuaternionGroup n) ↦ H.val ≤ R)).symm
  let eRot : {H : Group.cyclicSubgroups (QuaternionGroup n) // H.val ≤ R} ≃ Set.Iic R :=
    { toFun := fun H ↦ ⟨H.val.val, H.property⟩
      invFun := fun H ↦
        ⟨⟨H.val, isCyclic_of_surjective _
            (Subgroup.subgroupOfEquivOfLe H.property).surjective⟩, H.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hp_eq_one : ∀ H : {H : Group.cyclicSubgroups (QuaternionGroup n) // ¬ H.val ≤ R},
      (QuaternionGroup.nonRotationSubgroupEquiv hn ⟨H.val.val, H.property⟩).1.val = 1 := by
    intro ⟨⟨H, hH_cyc⟩, hH_not⟩
    have : IsCyclic H := hH_cyc
    set p := QuaternionGroup.nonRotationSubgroupEquiv hn ⟨H, hH_not⟩
    have hd : p.1.val ∣ n := (Nat.mem_divisors.mp p.1.property).1
    have hHeq : H = QuaternionGroup.dicyclicSubgroup n p.1.val (p.2.val : ZMod (2 * n)) := by
      have hsymm := (QuaternionGroup.nonRotationSubgroupEquiv hn).symm_apply_apply ⟨H, hH_not⟩
      exact (congrArg Subtype.val hsymm).symm
    have hQ_cyc : IsCyclic (QuaternionGroup p.1.val) := by
      have eIso : H ≃* QuaternionGroup p.1.val :=
        (MulEquiv.subgroupCongr hHeq).trans (QuaternionGroup.dicyclicSubgroupMulEquiv hn hd _)
      exact isCyclic_of_surjective _ eIso.surjective
    exact QuaternionGroup.isCyclic_iff.mp hQ_cyc
  let eNonRot : {H : Group.cyclicSubgroups (QuaternionGroup n) // ¬ H.val ≤ R} ≃ ZMod n :=
    { toFun := fun H ↦
        ((QuaternionGroup.nonRotationSubgroupEquiv hn ⟨H.val.val, H.property⟩).2.val : ZMod n)
      invFun := fun j ↦
        ⟨⟨QuaternionGroup.dicyclicSubgroup n 1 (j.val : ZMod (2 * n)),
          QuaternionGroup.isCyclic_dicyclicSubgroup_one n _⟩,
          QuaternionGroup.dicyclicSubgroup_not_le_rotations n 1 _⟩
      left_inv := fun H ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hp1 := hp_eq_one H
        let S : {K : Subgroup (QuaternionGroup n) // ¬ K ≤ R} := ⟨H.val.val, H.property⟩
        change QuaternionGroup.dicyclicSubgroup n 1
          (((QuaternionGroup.nonRotationSubgroupEquiv hn S).2.val : ZMod n).val :
            ZMod (2 * n)) = S.val
        have hHeq : S.val = QuaternionGroup.dicyclicSubgroup n
            (QuaternionGroup.nonRotationSubgroupEquiv hn S).1.val
            ((QuaternionGroup.nonRotationSubgroupEquiv hn S).2.val : ZMod (2 * n)) :=
          (congrArg Subtype.val
            ((QuaternionGroup.nonRotationSubgroupEquiv hn).symm_apply_apply S)).symm
        rw [hHeq]
        generalize QuaternionGroup.nonRotationSubgroupEquiv hn S = p at hp1 ⊢
        rcases p with ⟨⟨d, hd⟩, j₀⟩
        dsimp only at hp1 ⊢
        subst hp1
        have : NeZero (n / 1) := ⟨by simpa using hn.ne'⟩
        have hj0_lt : j₀.val < n := by simpa using j₀.val_lt
        have : NeZero n := ⟨hn.ne'⟩
        rw [ZMod.val_natCast_of_lt hj0_lt]
      right_inv := fun j ↦ by
        dsimp only
        rw [QuaternionGroup.nonRotationSubgroupEquiv_dicyclicSubgroup hn (one_dvd n)
            (j.val : ZMod (2 * n)),
          castHom_one_two_mul_val_eq hn j, ZMod.natCast_zmod_val] }
  have : Finite {H : Group.cyclicSubgroups (QuaternionGroup n) // H.val ≤ R} := Subtype.finite
  have : Finite {H : Group.cyclicSubgroups (QuaternionGroup n) // ¬ H.val ≤ R} := Subtype.finite
  rw [Group.numCyclicSubgroups_def, Nat.card_congr eSplit, Nat.card_sum,
    Nat.card_congr eRot, QuaternionGroup.natCard_rotationSubgroups hn,
    Nat.card_congr eNonRot, Nat.card_zmod]

/-- Every finite dicyclic / generalized quaternion group `QuaternionGroup n` ($n \neq 0$) has a
unique involution (namely the central element `a n`), so $\mathcal{O}_2(Q_n) = 1$. -/
theorem QuaternionGroup.numInvolutions_eq (n : ℕ) [NeZero n] :
    Group.numInvolutions (QuaternionGroup n) = 1 := by
  rw [Group.numInvolutions_eq_natCard_orderSlice_two]
  have : Unique (Monoid.orderSlice 2 (QuaternionGroup n)) :=
    { default := ⟨QuaternionGroup.a n,
        (QuaternionGroup.orderOf_eq_two_iff (NeZero.ne n)).mpr rfl⟩
      uniq := fun ⟨g, hg⟩ ↦
        Subtype.ext ((QuaternionGroup.orderOf_eq_two_iff (NeZero.ne n)).mp hg) }
  exact Nat.card_unique

end Specializations

/-! ### 6. Concrete Non-Vacuity and Extremal Witnesses -/

section ConcreteWitnesses

/-- Cyclic witness on $C_8 = \mathrm{Multiplicative}(\mathbb{Z}/8\mathbb{Z})$:
$|C(C_8)| = \sigma_0(8) = 4$. -/
theorem Group.numCyclicSubgroups_multiplicative_zmod_eight :
    Group.numCyclicSubgroups (Multiplicative (ZMod 8)) = 4 := by
  rw [Group.numCyclicSubgroups_multiplicative_zmod, ArithmeticFunction.sigma_zero_apply]
  decide

/-- Generalized quaternion witness on $Q_{16} = \mathrm{QuaternionGroup}\ 4$ (order $16$):
$|C(Q_{16})| = \sigma_0(8) + 4 = 8$. -/
theorem Group.numCyclicSubgroups_quaternionGroup_four :
    Group.numCyclicSubgroups (QuaternionGroup 4) = 8 := by
  rw [QuaternionGroup.numCyclicSubgroups_eq, ArithmeticFunction.sigma_zero_apply]
  decide

/-- Dihedral witness on $D_4 = \mathrm{DihedralGroup}\ 4$ (order $8$):
$\mathcal{O}_2(D_4) = 4 + 1 = 5$. -/
theorem Group.numInvolutions_dihedralGroup_four :
    Group.numInvolutions (DihedralGroup 4) = 5 := by
  rw [DihedralGroup.numInvolutions_eq]
  decide

/-- Classical quaternion witness on $Q_8 = \mathrm{QuaternionGroup}\ 2$:
$|C(Q_8)| = \sigma_0(4) + 2 = 5$ and $\mathcal{O}_2(Q_8) = 1$, attaining the extremal upper bound
$8 - (7 - 1)/2 = 5$. -/
theorem Group.numCyclicSubgroups_quaternionGroup_two :
    Group.numCyclicSubgroups (QuaternionGroup 2) = 5 := by
  rw [QuaternionGroup.numCyclicSubgroups_eq, ArithmeticFunction.sigma_zero_apply]
  decide

/-- Classical quaternion involution count $\mathcal{O}_2(Q_8) = 1$. -/
theorem Group.numInvolutions_quaternionGroup_two :
    Group.numInvolutions (QuaternionGroup 2) = 1 :=
  QuaternionGroup.numInvolutions_eq 2

/-- Klein four-group witness $C_2 \times C_2$: $|C(C_2 \times C_2)| = 2 \cdot |C(C_2)| = 4$ and
$\mathcal{O}_2(C_2 \times C_2) = 3 = |C_2 \times C_2| - 1$. -/
theorem Group.numCyclicSubgroups_kleinFour :
    Group.numCyclicSubgroups (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
  rw [Group.numCyclicSubgroups_prod_zmod_prime Nat.prime_two (Or.inl rfl),
    Group.numCyclicSubgroups_multiplicative_zmod, ArithmeticFunction.sigma_zero_apply]
  decide

end ConcreteWitnesses
