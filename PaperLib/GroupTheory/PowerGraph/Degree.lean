module

public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.GroupTheory.PGroup

import Mathlib.Tactic.Zify

/-!
# Vertex Degrees and Minimum Degree of Power Graphs

This module develops the degree theory of the power graph `Group.powerGraph G` of a group `G`,
covering general finite groups, exact degree formulas and strict monotonicity in finite cyclic
groups, and minimum degree characterizations for finite `p`-groups:

1. **Basic degree API**: proves `(powerGraph G).degree 1 = Fintype.card G - 1`, domination
   `(powerGraph G).degree x ≤ (powerGraph G).degree 1`, invariance on elements generating the same
   cyclic subgroup (`Subgroup.zpowers x = Subgroup.zpowers y`), exact evaluation
   `(powerGraph G).degree x = orderOf x - 1` at generators of maximal cyclic subgroups, invariance
   of vertex degrees and minimum degree under `MulEquiv`, subgroup monotonicity
   `(powerGraph H).degree ⟨x, hx⟩ ≤ (powerGraph G).degree x`, and exact equality
   `(powerGraph G).degree x = (powerGraph M).degree ⟨x, hx⟩` when `x` belongs to a unique maximal
   cyclic subgroup `M`.
2. **Finite cyclic groups and strict monotonicity**: establishes the exact totient-sum formula
   `(powerGraph G).degree x = orderOf x - 1 + ∑ d ∈ ..., d.totient` for every element of a finite
   cyclic group `G`, derives the closed-form formula for prime-power powers `y ^ (p ^ t)` of a
   generator `y`, and proves the Panda–Krishna strict monotonicity inequality
   `(powerGraph G).degree (y ^ (p ^ β)) < (powerGraph G).degree (y ^ (p ^ γ))` whenever `γ < β`
   and `Fintype.card G` has at least two distinct prime factors.
3. **Power graphs of `p`-groups**: shows that every cyclic subgroup `Subgroup.zpowers z` of any
   `p`-group forms a clique in `powerGraph G`, proves that the minimum degree of the power graph of
   a finite `p`-group is attained at any generator `y` of a maximal cyclic subgroup of minimum order
   and equals `orderOf y - 1`, and evaluates `(powerGraph G).minDegree = Fintype.card G - 1` for
   cyclic groups of prime-power order.
4. **Concrete examples**: verifies strict degree monotonicity on `Multiplicative (ZMod 6)` and
   evaluates `(powerGraph (Multiplicative (ZMod 2 × ZMod 4))).minDegree = 1` on a noncyclic
   `2`-group.

## Main declarations

- `Group.degree_powerGraph_one`, `Group.degree_powerGraph_le_degree_one`,
  `Group.degree_powerGraph_eq_of_zpowers_eq`,
  `Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup`,
  `Group.degree_powerGraph_congr`, `Group.minDegree_powerGraph_congr`,
  `Group.degree_powerGraph_induce_le`,
  `Group.degree_powerGraph_eq_subgroup_of_unique_isMaximalCyclicSubgroup`.
- `Group.degree_powerGraph_eq_of_isCyclic`,
  `Group.degree_powerGraph_pow_prime_pow_of_isCyclic`,
  `Group.degree_powerGraph_pow_prime_pow_lt_of_isCyclic`.
- `Group.isClique_powerGraph_zpowers_of_isPGroup`,
  `Group.minDegree_powerGraph_of_isPGroup`,
  `Group.minDegree_powerGraph_eq_orderOf_sub_one_of_isPGroup`,
  `Group.minDegree_powerGraph_of_isCyclic_isPrimePow`.
- `Group.degree_powerGraph_pow_two_lt_zmod_six`,
  `Group.not_isCyclic_zmod_two_prod_four`,
  `Group.minDegree_powerGraph_zmod_two_prod_four`.

## References

* Ramesh Prasad Panda, Kamal Lochan Patra, Binod Kumar Sahoo, *On the minimum degree of power
  graphs of finite nilpotent groups*, arXiv:2108.06088 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Group

/-! ### Basic Degree API for Finite Power Graphs -/

section BasicDegree

variable {G : Type*} [Group G]

private lemma mem_zpowers_subgroup_iff {H : Subgroup G} {u v : H} :
    u ∈ Subgroup.zpowers v ↔ (u : G) ∈ Subgroup.zpowers (v : G) := by
  simp only [Subgroup.mem_zpowers_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← Subgroup.coe_zpow, hk]⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    simpa [Subgroup.coe_zpow] using hk

private def powerGraphSubgroupEmbedding (H : Subgroup G) : powerGraph H ↪g powerGraph G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := by
    intro u v
    simp only [Function.Embedding.coeFn_mk, powerGraph_adj, ne_eq, Subtype.ext_iff,
      mem_zpowers_subgroup_iff]

variable [Fintype G] [DecidableRel (powerGraph G).Adj]

/-- In the power graph of a finite group `G`, the identity element `1` has degree
`Fintype.card G - 1`. -/
theorem degree_powerGraph_one : (powerGraph G).degree (1 : G) = Fintype.card G - 1 :=
  (SimpleGraph.degree_eq_card_sub_one (powerGraph G) 1).mpr fun _ hw ↦
    powerGraph_adj_one_left.mpr hw.symm

/-- Every vertex in the power graph of a finite group `G` has degree at most the degree of `1`. -/
theorem degree_powerGraph_le_degree_one (x : G) :
    (powerGraph G).degree x ≤ (powerGraph G).degree (1 : G) := by
  rw [degree_powerGraph_one]
  exact Nat.le_sub_one_of_lt ((powerGraph G).degree_lt_card_verts x)

/-- Elements generating the same cyclic subgroup have the same degree in `Group.powerGraph G`. -/
theorem degree_powerGraph_eq_of_zpowers_eq {x y : G}
    (h : Subgroup.zpowers x = Subgroup.zpowers y) :
    (powerGraph G).degree x = (powerGraph G).degree y := by
  classical
  have hmem_iff : ∀ z : G, x ∈ Subgroup.zpowers z ↔ y ∈ Subgroup.zpowers z := fun z ↦ by
    rw [← Subgroup.zpowers_le, h, Subgroup.zpowers_le]
  let e : (powerGraph G).neighborSet x ≃ (powerGraph G).neighborSet y :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨Equiv.swap x y z, by
        simp only [SimpleGraph.mem_neighborSet, powerGraph_adj] at hz ⊢
        by_cases hzy : z = y
        · subst hzy
          rw [Equiv.swap_apply_right]
          exact ⟨hz.1.symm, Or.inr (h ▸ Subgroup.mem_zpowers x)⟩
        · have hzx : z ≠ x := hz.1.symm
          rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
          refine ⟨Ne.symm hzy, ?_⟩
          rcases hz.2 with hxz | hzx_mem
          · exact Or.inl ((hmem_iff z).mp hxz)
          · exact Or.inr (h ▸ hzx_mem)⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨Equiv.swap x y z, by
        simp only [SimpleGraph.mem_neighborSet, powerGraph_adj] at hz ⊢
        by_cases hzx : z = x
        · subst hzx
          rw [Equiv.swap_apply_left]
          exact ⟨hz.1.symm, Or.inr (h.symm ▸ Subgroup.mem_zpowers y)⟩
        · have hzy : z ≠ y := hz.1.symm
          rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
          refine ⟨Ne.symm hzx, ?_⟩
          rcases hz.2 with hyz | hzy_mem
          · exact Or.inl ((hmem_iff z).mpr hyz)
          · exact Or.inr (h.symm ▸ hzy_mem)⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (Equiv.swap_apply_self x y z)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (Equiv.swap_apply_self x y z) }
  rw [← (powerGraph G).card_neighborSet_eq_degree, ← (powerGraph G).card_neighborSet_eq_degree]
  exact Fintype.card_congr e

/-- If `Subgroup.zpowers x` is a maximal cyclic subgroup of a finite group `G`, then
`(powerGraph G).degree x = orderOf x - 1`. -/
theorem degree_powerGraph_eq_of_isMaximalCyclicSubgroup {x : G}
    (hx : IsMaximalCyclicSubgroup (Subgroup.zpowers x)) :
    (powerGraph G).degree x = orderOf x - 1 := by
  have hset : (powerGraph G).neighborSet x = (Subgroup.zpowers x : Set G) \ {x} := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, powerGraph_adj, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨?_, h.1.symm⟩, fun h ↦ ⟨Ne.symm h.2, Or.inr h.1⟩⟩
    rcases h.2 with hxy | hyx
    · have heq : Subgroup.zpowers x = Subgroup.zpowers y :=
        hx.eq_of_le (Subgroup.isCyclic_zpowers y) (Subgroup.zpowers_le.mpr hxy)
      exact heq ▸ Subgroup.mem_zpowers y
    · exact hyx
  rw [← (powerGraph G).ncard_neighborSet, hset,
    Set.ncard_sdiff_singleton_of_mem (Subgroup.mem_zpowers x), ← Nat.card_coe_set_eq]
  change Nat.card (Subgroup.zpowers x) - 1 = orderOf x - 1
  rw [Nat.card_zpowers]

/-- Group isomorphisms preserve vertex degrees in the power graph. -/
theorem degree_powerGraph_congr {H : Type*} [Group H] [Fintype H]
    [DecidableRel (powerGraph H).Adj] (e : G ≃* H) (x : G) :
    (powerGraph H).degree (e x) = (powerGraph G).degree x :=
  e.powerGraphIso.degree_eq x

/-- Group isomorphisms preserve the minimum degree of the power graph. -/
theorem minDegree_powerGraph_congr {H : Type*} [Group H] [Fintype H]
    [DecidableRel (powerGraph H).Adj] (e : G ≃* H) :
    (powerGraph H).minDegree = (powerGraph G).minDegree :=
  e.powerGraphIso.minDegree_eq.symm

/-- For any subgroup `H ≤ G` and `x ∈ H`, the degree of `⟨x, hx⟩` in `Group.powerGraph H` is at
most the degree of `x` in `Group.powerGraph G`. -/
theorem degree_powerGraph_induce_le {H : Subgroup G} {x : G} (hx : x ∈ H)
    [Fintype H] [DecidableRel (powerGraph H).Adj] :
    (powerGraph H).degree ⟨x, hx⟩ ≤ (powerGraph G).degree x := by
  rw [← (powerGraph H).ncard_neighborSet, ← (powerGraph G).ncard_neighborSet]
  have hsub : Subtype.val '' (powerGraph H).neighborSet ⟨x, hx⟩ ⊆ (powerGraph G).neighborSet x := by
    rintro _ ⟨y, hy, rfl⟩
    exact (powerGraphSubgroupEmbedding H).map_rel_iff.mpr hy
  calc
    ((powerGraph H).neighborSet ⟨x, hx⟩).ncard
      = (Subtype.val '' (powerGraph H).neighborSet ⟨x, hx⟩).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((powerGraph G).neighborSet x).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- If `M` is a subgroup of a finite group `G` containing `x` such that every maximal cyclic
subgroup containing `x` equals `M` (so `M` is the unique maximal cyclic subgroup containing `x`),
then `(powerGraph G).degree x = (powerGraph M).degree ⟨x, hx⟩`. -/
theorem degree_powerGraph_eq_subgroup_of_unique_isMaximalCyclicSubgroup {M : Subgroup G} {x : G}
    (hx : x ∈ M)
    (huniq : ∀ M' : Subgroup G, IsMaximalCyclicSubgroup M' → x ∈ M' → M' = M)
    [Fintype M] [DecidableRel (powerGraph M).Adj] :
    (powerGraph G).degree x = (powerGraph M).degree ⟨x, hx⟩ := by
  let f := powerGraphSubgroupEmbedding M
  refine f.degree_eq_of_neighborSet_subset_range (v := ⟨x, hx⟩) ?_
  intro y hy
  have hyM : y ∈ M := by
    rcases hy.2 with hxy | hyx
    · obtain ⟨M', hM', hle⟩ := exists_isMaximalCyclicSubgroup_le (Subgroup.isCyclic_zpowers y)
      have hM'eq : M' = M := huniq M' hM' (hle hxy)
      exact hM'eq ▸ hle (Subgroup.mem_zpowers y)
    · exact (Subgroup.zpowers_le.mpr hx) hyx
  exact ⟨⟨y, hyM⟩, rfl⟩

end BasicDegree

/-! ### Exact Degree Formula in Finite Cyclic Groups and Strict Monotonicity -/

section CyclicDegree

variable {G : Type*} [Group G]

private lemma orderOf_dvd_of_mem_zpowers {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

private lemma mem_zpowers_iff_orderOf_dvd_of_isCyclic [IsCyclic G] [Finite G] {u v : G} :
    u ∈ Subgroup.zpowers v ↔ orderOf u ∣ orderOf v := by
  refine ⟨orderOf_dvd_of_mem_zpowers, fun hdvd ↦ ?_⟩
  classical
  have : Fintype G := Fintype.ofFinite G
  have hsub : (Subgroup.zpowers v : Set G).toFinset ⊆
      Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a, ?_⟩
    rw [Set.mem_toFinset] at ha
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers ha)
  have hcard : (Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1)).card ≤
      (Subgroup.zpowers v : Set G).toFinset.card := by
    calc
      (Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1)).card ≤ orderOf v :=
        IsCyclic.card_pow_eq_one_le (orderOf_pos v)
      _ = Nat.card (Subgroup.zpowers v) := (Nat.card_zpowers v).symm
      _ = (Subgroup.zpowers v : Set G).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]
        exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu : u ∈ Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  rw [← heq, Set.mem_toFinset] at hu
  exact hu

private lemma sum_Ioc_totient_prime_pow {p : ℕ} (hp : p.Prime) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (p ^ k).totient = p ^ b - p ^ a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Ioc a (a + (t + 1)) = insert (a + t + 1) (Finset.Ioc a (a + t)) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : a + t + 1 ∉ Finset.Ioc a (a + t) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih, Nat.totient_prime_pow_succ hp,
      show a + (t + 1) = a + t + 1 by omega]
    have h1 : p ^ a ≤ p ^ (a + t) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : p ^ a ≤ p ^ (a + t + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have h3 : 1 ≤ p := hp.one_le
    zify [h1, h2, h3]
    ring

variable [IsCyclic G] [Fintype G] [DecidableRel (powerGraph G).Adj]

/-- In a finite cyclic group `G`, the degree of any vertex `x` in `Group.powerGraph G` equals
`orderOf x - 1` plus the sum of `d.totient` over all strict multiples `d` of `orderOf x` dividing
`Fintype.card G`. -/
theorem degree_powerGraph_eq_of_isCyclic (x : G) :
    (powerGraph G).degree x =
      orderOf x - 1 +
        ∑ d ∈ (Fintype.card G).divisors.filter (fun d ↦ orderOf x ∣ d ∧ d ≠ orderOf x),
          d.totient := by
  classical
  let A : Finset G := ((Subgroup.zpowers x : Set G).toFinset).erase x
  let B : Finset G := Finset.univ.filter (fun y : G ↦ orderOf x ∣ orderOf y ∧ orderOf y ≠ orderOf x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    have hyz : y ∈ Subgroup.zpowers x := Set.mem_toFinset.mp (Finset.mem_of_mem_erase hyA)
    have h1 : orderOf y ∣ orderOf x := orderOf_dvd_of_mem_zpowers hyz
    have h2 : orderOf x ∣ orderOf y ∧ orderOf y ≠ orderOf x := (Finset.mem_filter.mp hyB).2
    exact h2.2 (Nat.dvd_antisymm h1 h2.1)
  have hunion : (powerGraph G).neighborFinset x = A ∪ B := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, powerGraph_adj, Finset.mem_union, A, B,
      Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h.2 with hxy | hyx
      · have hdvd : orderOf x ∣ orderOf y := orderOf_dvd_of_mem_zpowers hxy
        by_cases heq : orderOf y = orderOf x
        · left
          exact ⟨h.1.symm, mem_zpowers_iff_orderOf_dvd_of_isCyclic.mpr (heq ▸ dvd_rfl)⟩
        · right
          exact ⟨hdvd, heq⟩
      · left
        exact ⟨h.1.symm, hyx⟩
    · rcases h with ⟨hyx, hmem⟩ | ⟨hdvd, hne⟩
      · exact ⟨hyx.symm, Or.inr hmem⟩
      · refine ⟨fun hxy ↦ hne (congrArg orderOf hxy.symm),
          Or.inl (mem_zpowers_iff_orderOf_dvd_of_isCyclic.mpr hdvd)⟩
  have hA : A.card = orderOf x - 1 := by
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr (Subgroup.mem_zpowers x)),
      Set.toFinset_card]
    have hcard : Fintype.card (Subgroup.zpowers x : Set G) = orderOf x := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_zpowers x
    rw [hcard]
  have hB : B.card =
      ∑ d ∈ (Fintype.card G).divisors.filter (fun d ↦ orderOf x ∣ d ∧ d ≠ orderOf x),
        d.totient := by
    rw [Finset.card_eq_sum_card_fiberwise (f := orderOf)
      (t := (Fintype.card G).divisors.filter (fun d ↦ orderOf x ∣ d ∧ d ≠ orderOf x))]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨hd_div, hxd, hne⟩ := Finset.mem_filter.mp hd
      have hcard_dvd : d ∣ Fintype.card G := Nat.dvd_of_mem_divisors hd_div
      have hfilt : B.filter (fun y : G ↦ orderOf y = d) =
          Finset.univ.filter (fun y : G ↦ orderOf y = d) := by
        ext y
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hxd, h ▸ hne⟩, h⟩⟩
      rw [hfilt]
      exact IsCyclic.card_orderOf_eq_totient hcard_dvd
    · intro y hy
      obtain ⟨hxd, hne⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_card, Fintype.card_ne_zero⟩, hxd, hne⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hunion, Finset.card_union_of_disjoint hdisj,
    hA, hB]

/-- In a finite cyclic group `G` generated by `y`, for any prime factor `p` of `Fintype.card G`
with multiplicity `α = (Fintype.card G).factorization p`, setting `m = Fintype.card G / p ^ α`,
every `t ≤ α` satisfies
`(powerGraph G).degree (y ^ (p ^ t)) = (m - m.totient) * p ^ (α - t) + m.totient * p ^ α - 1`. -/
theorem degree_powerGraph_pow_prime_pow_of_isCyclic {y : G} (hy : Subgroup.zpowers y = ⊤)
    {p t : ℕ} (hp : p ∈ (Fintype.card G).primeFactors)
    (ht : t ≤ (Fintype.card G).factorization p) :
    (powerGraph G).degree (y ^ (p ^ t)) =
      (Fintype.card G / p ^ (Fintype.card G).factorization p -
          (Fintype.card G / p ^ (Fintype.card G).factorization p).totient) *
        p ^ ((Fintype.card G).factorization p - t) +
      (Fintype.card G / p ^ (Fintype.card G).factorization p).totient *
        p ^ (Fintype.card G).factorization p - 1 := by
  set α := (Fintype.card G).factorization p
  set m := Fintype.card G / p ^ α
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn_pos : 0 < Fintype.card G := Fintype.card_pos
  have hn_ne : Fintype.card G ≠ 0 := hn_pos.ne'
  have hord_y : orderOf y = Fintype.card G := by
    rw [← Nat.card_zpowers, hy, Subgroup.card_top, Nat.card_eq_fintype_card]
  have hpa_dvd : p ^ α ∣ Fintype.card G := Nat.ordProj_dvd (Fintype.card G) p
  have hm_mul : m * p ^ α = Fintype.card G := Nat.div_mul_cancel hpa_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, zero_mul] at hm_mul
    exact hn_ne hm_mul.symm
  have hm_coprime : m.Coprime p :=
    (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp_prime hn_ne)).symm
  have hpt_dvd : p ^ t ∣ Fintype.card G := (Nat.pow_dvd_pow p ht).trans hpa_dvd
  have hord_pow : orderOf (y ^ (p ^ t)) = m * p ^ (α - t) := by
    rw [orderOf_pow, hord_y, Nat.gcd_eq_right hpt_dvd]
    have hsplit : m * p ^ α = m * p ^ (α - t) * p ^ t := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht]
    rw [← hm_mul, hsplit, Nat.mul_div_cancel _ (pow_pos hp_prime.pos t)]
  have hfilt :
      (Fintype.card G).divisors.filter
          (fun d ↦ orderOf (y ^ (p ^ t)) ∣ d ∧ d ≠ orderOf (y ^ (p ^ t))) =
        (Finset.Ioc (α - t) α).image (fun k ↦ m * p ^ k) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_Ioc, hord_pow]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hd_dvd, -⟩, hmd, hne⟩
      obtain ⟨c, rfl⟩ := hmd
      have hc_dvd : c ∣ p ^ t := by
        have h1 : m * p ^ (α - t) * c ∣ m * p ^ (α - t) * p ^ t := by
          have hrhs : m * p ^ (α - t) * p ^ t = Fintype.card G := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht, hm_mul]
          rwa [hrhs]
        exact (mul_dvd_mul_iff_left (mul_pos hm_pos (pow_pos hp_prime.pos _)).ne').mp h1
      obtain ⟨j, hjt, rfl⟩ := (Nat.dvd_prime_pow hp_prime).mp hc_dvd
      have hj_pos : 0 < j := by
        by_contra hj0
        have hjz : j = 0 := by omega
        subst hjz
        exact hne (by simp)
      refine ⟨α - t + j, ⟨by omega, by omega⟩, ?_⟩
      rw [mul_assoc, ← pow_add]
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, hn_ne⟩, Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow p (le_of_lt h1)), ?_⟩
      · rw [← hm_mul]
        exact Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow p h2)
      · have hlt : p ^ (α - t) < p ^ k := Nat.pow_lt_pow_right hp_prime.one_lt h1
        exact (Nat.mul_lt_mul_of_pos_left hlt hm_pos).ne'
  have hinj : Set.InjOn (fun k : ℕ ↦ m * p ^ k) (Finset.Ioc (α - t) α : Set ℕ) := by
    intro k₁ _ k₂ _ hk
    exact Nat.pow_right_injective hp_prime.two_le (mul_left_cancel₀ hm_pos.ne' hk)
  rw [degree_powerGraph_eq_of_isCyclic, hfilt, Finset.sum_image hinj, hord_pow]
  have hsum :
      ∑ k ∈ Finset.Ioc (α - t) α, (m * p ^ k).totient =
        m.totient * (p ^ α - p ^ (α - t)) := by
    calc
      ∑ k ∈ Finset.Ioc (α - t) α, (m * p ^ k).totient
        = ∑ k ∈ Finset.Ioc (α - t) α, m.totient * (p ^ k).totient := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact Nat.totient_mul (hm_coprime.pow_right k)
      _ = m.totient * ∑ k ∈ Finset.Ioc (α - t) α, (p ^ k).totient := (Finset.mul_sum _ _ _).symm
      _ = m.totient * (p ^ α - p ^ (α - t)) := by
            rw [sum_Ioc_totient_prime_pow hp_prime (Nat.sub_le α t)]
  rw [hsum]
  have h1 : 1 ≤ m * p ^ (α - t) := Nat.mul_pos hm_pos (pow_pos hp_prime.pos _)
  have h2 : m.totient ≤ m := Nat.totient_le m
  have h3 : p ^ (α - t) ≤ p ^ α := Nat.pow_le_pow_right hp_prime.pos (Nat.sub_le α t)
  have h4 : 1 ≤ (m - m.totient) * p ^ (α - t) + m.totient * p ^ α := by
    have htot_pos : 1 ≤ m.totient := Nat.totient_pos.mpr hm_pos
    have hpa_pos : 1 ≤ p ^ α := pow_pos hp_prime.pos α
    have : 1 ≤ m.totient * p ^ α := Nat.mul_pos htot_pos hpa_pos
    omega
  zify [h1, h2, h3, h4]
  ring

/-- **Panda–Krishna Strict Monotonicity**: in a finite cyclic group `G` whose order has at least
two distinct prime factors, if `y` generates `G`, `p` is a prime factor of `Fintype.card G`, and
`γ < β ≤ (Fintype.card G).factorization p`, then
`(powerGraph G).degree (y ^ (p ^ β)) < (powerGraph G).degree (y ^ (p ^ γ))`. -/
theorem degree_powerGraph_pow_prime_pow_lt_of_isCyclic {y : G} (hy : Subgroup.zpowers y = ⊤)
    (hr : 2 ≤ (Fintype.card G).primeFactors.card) {p γ β : ℕ}
    (hp : p ∈ (Fintype.card G).primeFactors) (hγβ : γ < β)
    (hβα : β ≤ (Fintype.card G).factorization p) :
    (powerGraph G).degree (y ^ (p ^ β)) < (powerGraph G).degree (y ^ (p ^ γ)) := by
  set α := (Fintype.card G).factorization p
  set m := Fintype.card G / p ^ α
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpa_dvd : p ^ α ∣ Fintype.card G := Nat.ordProj_dvd (Fintype.card G) p
  have hm_mul : m * p ^ α = Fintype.card G := Nat.div_mul_cancel hpa_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, zero_mul] at hm_mul
    exact Fintype.card_ne_zero hm_mul.symm
  have h1_lt_m : 1 < m := by
    obtain ⟨q, hq_mem, hqp⟩ :=
      Finset.exists_mem_ne (by omega : 1 < (Fintype.card G).primeFactors.card) p
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_n : q ∣ m * p ^ α := hm_mul.symm ▸ Nat.dvd_of_mem_primeFactors hq_mem
    have hq_dvd_m : q ∣ m := by
      rcases hq_prime.dvd_mul.mp hq_dvd_n with hqm | hqp_pow
      · exact hqm
      · exact (hqp ((hp_prime.dvd_iff_eq hq_prime.ne_one).mp
          (hq_prime.dvd_of_dvd_pow hqp_pow)).symm).elim
    exact lt_of_lt_of_le hq_prime.one_lt (Nat.le_of_dvd hm_pos hq_dvd_m)
  have hdiff_pos : 0 < m - m.totient := Nat.sub_pos_of_lt (Nat.totient_lt m h1_lt_m)
  have hpow_lt : p ^ (α - β) < p ^ (α - γ) :=
    Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
  have hmul_lt : (m - m.totient) * p ^ (α - β) < (m - m.totient) * p ^ (α - γ) :=
    Nat.mul_lt_mul_of_pos_left hpow_lt hdiff_pos
  have hle1 : 1 ≤ (m - m.totient) * p ^ (α - β) + m.totient * p ^ α := by
    have : 1 ≤ m.totient * p ^ α :=
      Nat.mul_pos (Nat.totient_pos.mpr hm_pos) (pow_pos hp_prime.pos α)
    omega
  rw [degree_powerGraph_pow_prime_pow_of_isCyclic hy hp hβα,
    degree_powerGraph_pow_prime_pow_of_isCyclic hy hp (le_of_lt (lt_of_lt_of_le hγβ hβα))]
  exact Nat.sub_lt_sub_right hle1 (Nat.add_lt_add_right hmul_lt _)

end CyclicDegree

/-! ### Cliques and Minimum Degree of Power Graphs of `p`-Groups -/

section PGroupMinDegree

variable {G : Type*} [Group G]

/-- In any `p`-group `G` (for `p` prime), every cyclic subgroup `Subgroup.zpowers z` forms a
clique in `Group.powerGraph G`. -/
theorem isClique_powerGraph_zpowers_of_isPGroup {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (z : G) :
    (powerGraph G).IsClique (Subgroup.zpowers z : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hP z
  have hfin_ord : IsOfFinOrder z :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp.pos k, hk⟩
  have hord_pos : 0 < orderOf z := hfin_ord.orderOf_pos
  have hfin : Finite (Subgroup.zpowers z) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hord_pos.ne')
  have hPsub : IsPGroup p (Subgroup.zpowers z) := hP.to_subgroup (Subgroup.zpowers z)
  obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p) (G := Subgroup.zpowers z)).mp hPsub
  have htop : powerGraph (Subgroup.zpowers z) = ⊤ := by
    rw [powerGraph_eq_top_iff]
    refine ⟨Subgroup.isCyclic_zpowers z, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · left
      exact Finite.card_le_one_iff_subsingleton.mp (by rw [hm, pow_zero])
    · right
      rw [hm]
      exact hp.isPrimePow.pow hmpos.ne'
  intro u hu v hv huv
  have hadj_sub : (powerGraph (Subgroup.zpowers z)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    rw [htop]
    exact fun h ↦ huv (congrArg Subtype.val h)
  exact (powerGraphSubgroupEmbedding (Subgroup.zpowers z)).map_rel_iff.mpr hadj_sub

variable [Fintype G] [DecidableRel (powerGraph G).Adj]

/-- In a finite `p`-group `G` (`p` prime), if `Subgroup.zpowers y` is a maximal cyclic subgroup
whose order is minimal among all maximal cyclic subgroups of `G`, then
`(powerGraph G).minDegree = (powerGraph G).degree y`. -/
theorem minDegree_powerGraph_of_isPGroup {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G) {y : G}
    (hy : IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    (hmin : ∀ M : Subgroup G, IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) :
    (powerGraph G).minDegree = (powerGraph G).degree y := by
  refine le_antisymm ((powerGraph G).minDegree_le_degree y) ?_
  refine (powerGraph G).le_minDegree_of_forall_le_degree _ fun x ↦ ?_
  obtain ⟨z, hz, hxz⟩ := exists_isMaximalCyclicSubgroup_mem_zpowers x
  have hclique := isClique_powerGraph_zpowers_of_isPGroup hp hP z
  have hsub : (Subgroup.zpowers z : Set G) \ {x} ⊆ (powerGraph G).neighborSet x := by
    intro w hw
    exact hclique hxz hw.1 (Ne.symm hw.2)
  have hle_deg : Nat.card (Subgroup.zpowers z) - 1 ≤ (powerGraph G).degree x := by
    rw [← (powerGraph G).ncard_neighborSet]
    have hcard : ((Subgroup.zpowers z : Set G) \ {x}).ncard =
        Nat.card (Subgroup.zpowers z) - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hxz, ← Nat.card_coe_set_eq]
      rfl
    rw [← hcard]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [degree_powerGraph_eq_of_isMaximalCyclicSubgroup hy]
  exact le_trans (Nat.sub_le_sub_right (hmin (Subgroup.zpowers z) hz) 1) hle_deg

/-- In a finite `p`-group `G` (`p` prime), if `Subgroup.zpowers y` is a maximal cyclic subgroup
whose order is minimal among all maximal cyclic subgroups of `G`, then
`(powerGraph G).minDegree = orderOf y - 1`. -/
theorem minDegree_powerGraph_eq_orderOf_sub_one_of_isPGroup {p : ℕ} (hp : p.Prime)
    (hP : IsPGroup p G) {y : G} (hy : IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    (hmin : ∀ M : Subgroup G, IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) :
    (powerGraph G).minDegree = orderOf y - 1 :=
  (minDegree_powerGraph_of_isPGroup hp hP hy hmin).trans
    (degree_powerGraph_eq_of_isMaximalCyclicSubgroup hy)

/-- In a finite cyclic group `G` of prime-power order, the minimum degree of `Group.powerGraph G`
equals `Fintype.card G - 1`. -/
theorem minDegree_powerGraph_of_isCyclic_isPrimePow [IsCyclic G]
    (hpp : IsPrimePow (Fintype.card G)) :
    (powerGraph G).minDegree = Fintype.card G - 1 := by
  have htop : powerGraph G = ⊤ :=
    powerGraph_eq_top_iff.mpr ⟨‹IsCyclic G›, Or.inr (by simpa [Nat.card_eq_fintype_card] using hpp)⟩
  refine le_antisymm ?_ ?_
  · exact le_trans ((powerGraph G).minDegree_le_degree 1) (le_of_eq degree_powerGraph_one)
  · refine (powerGraph G).le_minDegree_of_forall_le_degree _ fun x ↦ ?_
    have huniv : (powerGraph G).IsUniversal x := fun y hxy ↦ by
      rw [htop]
      exact hxy
    exact le_of_eq ((SimpleGraph.degree_eq_card_sub_one (powerGraph G) x).mpr huniv).symm

end PGroupMinDegree

/-! ### Concrete Examples -/

section Examples

private lemma zmod_multiplicative_isCyclic (n : ℕ) [NeZero n] :
    IsCyclic (Multiplicative (ZMod n)) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨Multiplicative.ofAdd (1 : ZMod n), (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod n)) = x
  simp

/-- In the cyclic group `Multiplicative (ZMod 6)` generated by `Multiplicative.ofAdd 1`, raising
to the `2`-nd power strictly decreases the vertex degree in `Group.powerGraph`. -/
theorem degree_powerGraph_pow_two_lt_zmod_six
    [DecidableRel (powerGraph (Multiplicative (ZMod 6))).Adj] :
    (powerGraph (Multiplicative (ZMod 6))).degree
        ((Multiplicative.ofAdd (1 : ZMod 6)) ^ (2 ^ 1)) <
      (powerGraph (Multiplicative (ZMod 6))).degree
        ((Multiplicative.ofAdd (1 : ZMod 6)) ^ (2 ^ 0)) := by
  have : IsCyclic (Multiplicative (ZMod 6)) := zmod_multiplicative_isCyclic 6
  have hy : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 6)) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod 6)) = x
    simp
  have hcard : Fintype.card (Multiplicative (ZMod 6)) = 6 := by
    simp [Fintype.card_multiplicative]
  have hr : 2 ≤ (Fintype.card (Multiplicative (ZMod 6))).primeFactors.card := by
    rw [hcard]
    have hpf : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
      rfl
    rw [hpf]
    decide
  have hp : 2 ∈ (Fintype.card (Multiplicative (ZMod 6))).primeFactors := by
    rw [hcard]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  have hβα : 1 ≤ (Fintype.card (Multiplicative (ZMod 6))).factorization 2 := by
    rw [hcard]
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by decide) (by decide)
  exact degree_powerGraph_pow_prime_pow_lt_of_isCyclic hy hr hp (by decide) hβα

/-- The finite `2`-group `Multiplicative (ZMod 2 × ZMod 4)` is noncyclic. -/
theorem not_isCyclic_zmod_two_prod_four :
    ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 4)) := by
  intro hcyc
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hord : orderOf g = 8 := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top, Nat.card_eq_fintype_card]
    simp [Fintype.card_multiplicative, Fintype.card_prod]
  have hpow4 : g ^ 4 = 1 := by
    obtain ⟨a, b⟩ := Multiplicative.toAdd g
    apply Multiplicative.toAdd.injective
    have hto : Multiplicative.toAdd (g ^ 4) = (4 : ℕ) • Multiplicative.toAdd g := toAdd_pow g 4
    rw [hto, toAdd_one]
    ext
    · change (4 : ℕ) • (Multiplicative.toAdd g).1 = (0 : ZMod 2)
      generalize (Multiplicative.toAdd g).1 = x
      fin_cases x <;> decide
    · change (4 : ℕ) • (Multiplicative.toAdd g).2 = (0 : ZMod 4)
      generalize (Multiplicative.toAdd g).2 = y
      fin_cases y <;> decide
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hpow4
  rw [hord] at hdvd
  omega

/-- The noncyclic `2`-group `Multiplicative (ZMod 2 × ZMod 4)` has power-graph minimum degree `1`,
attained at the maximal involution `Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 4))`. -/
theorem minDegree_powerGraph_zmod_two_prod_four
    [DecidableRel (powerGraph (Multiplicative (ZMod 2 × ZMod 4))).Adj] :
    (powerGraph (Multiplicative (ZMod 2 × ZMod 4))).minDegree = 1 := by
  let y : Multiplicative (ZMod 2 × ZMod 4) := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 4))
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 4)) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod,
      ZMod.card 2, ZMod.card 4]
    norm_num
  have hP : IsPGroup 2 (Multiplicative (ZMod 2 × ZMod 4)) := IsPGroup.of_card hcard
  have hord_y : orderOf y = 2 := by
    refine orderOf_eq_prime (p := 2) (hp := ⟨Nat.prime_two⟩) ?_ ?_
    · change Multiplicative.ofAdd ((2 : ℕ) • ((1 : ZMod 2), (0 : ZMod 4))) =
        Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 4))
      decide
    · intro h
      have h' : ((1 : ZMod 2), (0 : ZMod 4)) = (0, 0) := Multiplicative.ofAdd.injective h
      exact absurd h' (by decide)
  have hy_max : IsMaximalCyclicSubgroup (Subgroup.zpowers y) := by
    refine ⟨Subgroup.isCyclic_zpowers y, fun K hK hle ↦ ?_⟩
    obtain ⟨z, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
    have hyz : y ∈ Subgroup.zpowers z := hle (Subgroup.mem_zpowers y)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyz
    have hz_eq : z = y := by
      have hk' : k • Multiplicative.toAdd z = ((1 : ZMod 2), (0 : ZMod 4)) := by
        have hto := congrArg Multiplicative.toAdd hk
        rwa [toAdd_zpow] at hto
      rcases hza : Multiplicative.toAdd z with ⟨a, b⟩
      rw [hza] at hk'
      have h1 : k • a = (1 : ZMod 2) := congrArg Prod.fst hk'
      have h2 : k • b = (0 : ZMod 4) := congrArg Prod.snd hk'
      have ha : a = 1 := by
        have ha_ne : a ≠ 0 := by
          intro h0
          rw [h0, smul_zero] at h1
          exact absurd h1 (by decide)
        fin_cases a
        · exact (ha_ne rfl).elim
        · rfl
      have hodd : k % 2 = 1 := by
        have h1' : ((k : ZMod 2) * a) = 1 := by simpa [zsmul_eq_mul] using h1
        rw [ha, mul_one] at h1'
        have h2ne : k % 2 ≠ 0 := by
          intro h0
          have hdiv : (2 : ℤ) ∣ k := Int.dvd_of_emod_eq_zero h0
          obtain ⟨q, rfl⟩ := hdiv
          have hzero : ((2 * q : ℤ) : ZMod 2) = 0 := by
            push_cast
            have h2z : (2 : ZMod 2) = 0 := by decide
            rw [h2z, zero_mul]
          exact absurd (hzero.symm.trans h1') (by decide)
        omega
      have hb : b = 0 := by
        have h2' : ((k : ZMod 4) * b) = 0 := by simpa [zsmul_eq_mul] using h2
        have h4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
        have h4z : (4 : ZMod 4) = 0 := by decide
        have hk_cases : (k : ZMod 4) = 1 ∨ (k : ZMod 4) = 3 := by
          rcases h4 with h4 | h4
          · left
            have hdiv : (4 : ℤ) ∣ k - 1 := Int.dvd_of_emod_eq_zero (by omega)
            obtain ⟨q, hq⟩ := hdiv
            have hk_eq : k = 4 * q + 1 := by omega
            rw [hk_eq]
            push_cast
            rw [h4z, zero_mul, zero_add]
          · right
            have hdiv : (4 : ℤ) ∣ k - 3 := Int.dvd_of_emod_eq_zero (by omega)
            obtain ⟨q, hq⟩ := hdiv
            have hk_eq : k = 4 * q + 3 := by omega
            rw [hk_eq]
            push_cast
            rw [h4z, zero_mul, zero_add]
        rcases hk_cases with hkc | hkc <;> rw [hkc] at h2' <;> fin_cases b <;>
          first | rfl | exact absurd h2' (by decide)
      apply Multiplicative.toAdd.injective
      simp [y, hza, ha, hb]
    rw [hz_eq]
  have hmin : ∀ M : Subgroup (Multiplicative (ZMod 2 × ZMod 4)),
      IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M := by
    intro M hM
    have : Nontrivial (Multiplicative (ZMod 2 × ZMod 4)) :=
      ⟨⟨1, y, fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)⟩⟩
    have hM_ne : M ≠ ⊥ := fun hbot ↦ not_isMaximalCyclicSubgroup_bot (hbot ▸ hM)
    have hM_nt : Nontrivial M := by
      rw [Subgroup.nontrivial_iff_ne_bot]
      exact hM_ne
    have h1_lt : 1 < Nat.card M := Finite.one_lt_card
    omega
  rw [minDegree_powerGraph_eq_orderOf_sub_one_of_isPGroup Nat.prime_two hP hy_max hmin, hord_y]

end Examples

end Group
