module

public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Torsion

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.Quaternion

/-!
# Order Supergraphs, Hamzeh–Ashrafi Coincidence, and Prime-Power Order Groups

This module develops the general theory of the order supergraph `Group.orderSupergraph G`
(Hamzeh–Ashrafi, 2017/2018) of a group `G`, its completeness and coincidence with the power graph
`Group.powerGraph G`, and the classes of groups whose nontrivial elements have prime-power orders
(`Group.IsEPPO`) or prime orders (`Group.IsEPO`), together with the prime-power element loci
`Group.pElementSet G p` and their Sylow/Cauchy cardinality thresholds:

1. **Order supergraph and basic API**: defines `Group.orderSupergraph G` with explicit
   positive-order guards `0 < orderOf u` and `0 < orderOf v` (avoiding Mathlib's junk value
   `orderOf x = 0` on infinite-order elements), proves the simplified adjacency characterizations
   on torsion and finite groups, identity domination, the spanning-subgraph inclusion
   `powerGraph G ≤ orderSupergraph G` on torsion and finite groups, connectedness of
   `orderSupergraph G` on finite groups, and functorial graph isomorphisms
   (`MulEquiv.orderSupergraphIso`).
2. **Cliques, completeness, and Hamzeh–Ashrafi coincidence**: proves that exact-order slices,
   divisible two-order unions, and prime-power order sets form cliques in `orderSupergraph G`, that
   elements attaining `Monoid.exponent G` in finite groups dominate all other vertices, that
   `orderSupergraph G = ⊤` for any `p`-group `G` (`p` prime, finite or infinite), that for finite
   `G` completeness holds iff `Subsingleton G ∨ IsPrimePow (Nat.card G)`, and establishes the
   Hamzeh–Ashrafi theorem `powerGraph G = orderSupergraph G ↔ IsCyclic G` for finite groups.
3. **EPPO and EPO groups and `p`-element loci**: defines the mixin classes `Group.IsEPPO` and
   `Group.IsEPO`, proves subgroup inheritance, `MulEquiv` invariance, `IsEPO → IsEPPO`,
   `IsPGroup → IsEPPO`, and torsionness of EPPO groups; defines `Group.pElementSet G p`, establishes
   its clique property, pairwise disjointness, cross-prime non-adjacency in `orderSupergraph G`, and
   exhaustive partition of `({1} : Set G)ᶜ` in EPPO groups; and proves general Cauchy/Sylow
   cardinality thresholds on arbitrary finite groups (`pElementSet_eq_empty_of_not_dvd`,
   `four_le_encard_pElementSet_of_five_le`, `three_le_encard_pElementSet_iff_of_two_or_three`, and
   `sylow_nontrivial_and_card_ne_or_not_normal_iff_of_isEPO`).
4. **Concrete benchmarks and graph incomparability**: proves `DihedralGroup.isEPO_of_odd_prime`,
   `DihedralGroup.instIsEPOThree`, `QuaternionGroup.instIsEPPOTwo`, `QuaternionGroup.not_isEPO_two`,
   `Group.not_isEPPO_multiplicative_zmod_six`, and the mutual non-inclusion witnesses between
   `enhancedPowerGraph` and `orderSupergraph` on `Multiplicative (ZMod 6)` and `DihedralGroup 3`.

## Main declarations

- `Group.orderSupergraph`, `Group.orderSupergraph_def`, `Group.orderSupergraph_adj`,
  `Group.orderSupergraph_adj_of_isMulTorsion`, `Group.orderSupergraph_adj_of_finite`,
  `Group.orderSupergraph_adj_one_left_of_orderOf_pos`,
  `Group.orderSupergraph_adj_one_right_of_orderOf_pos`,
  `Group.orderSupergraph_adj_one_left`, `Group.orderSupergraph_adj_one_right`,
  `Group.powerGraph_le_orderSupergraph_of_isMulTorsion`, `Group.powerGraph_le_orderSupergraph`,
  `Group.connected_orderSupergraph`.
- `MulEquiv.orderSupergraphIso`, `MulEquiv.orderSupergraphIso_def`,
  `MulEquiv.orderSupergraphIso_apply`, `MulEquiv.orderSupergraphIso_symm_apply`,
  `MulEquiv.orderSupergraphIso_refl`, `MulEquiv.orderSupergraphIso_symm`,
  `MulEquiv.orderSupergraphIso_trans`.
- `Group.isClique_orderSupergraph_setOf_orderOf_eq`, `Group.isClique_orderSupergraph_of_dvd`,
  `Group.isClique_orderSupergraph_primePow`, `Group.orderSupergraph_adj_of_orderOf_eq_exponent`,
  `Group.orderSupergraph_eq_top_of_isPGroup`, `Group.orderSupergraph_eq_top_iff_of_nontrivial`,
  `Group.orderSupergraph_eq_top_iff`, `Group.powerGraph_eq_orderSupergraph_of_isCyclic`,
  `Group.powerGraph_eq_orderSupergraph_iff`.
- `Group.IsEPPO`, `Group.isEPPO_def`, `Group.isEPPO_iff`, `Group.IsEPPO.isMulTorsion`,
  `Group.IsEPPO.of_isPGroup`, `MulEquiv.isEPPO_iff`, `Subgroup.instIsEPPO`,
  `Group.IsEPO`, `Group.isEPO_def`, `Group.isEPO_iff`, `Group.IsEPO.toIsEPPO`,
  `Group.instIsEPOOfSubsingleton`, `MulEquiv.isEPO_iff`, `Subgroup.instIsEPO`.
- `Group.pElementSet`, `Group.pElementSet_def`, `Group.mem_pElementSet_iff`,
  `MulEquiv.image_pElementSet`, `MulEquiv.encard_pElementSet_eq`,
  `Group.mem_pElementSet_iff_orderOf_eq_of_isEPO`,
  `Group.isClique_orderSupergraph_pElementSet`, `Group.disjoint_pElementSet`,
  `Group.not_orderSupergraph_adj_of_mem_pElementSet`, `Group.iUnion_pElementSet_eq_compl_one`,
  `Group.pElementSet_eq_empty_of_not_dvd`, `Group.four_le_encard_pElementSet_of_five_le`,
  `Group.three_le_encard_pElementSet_iff_of_two_or_three`,
  `Group.sylow_nontrivial_and_card_ne_or_not_normal_iff_of_isEPO`,
  `Group.three_le_encard_pElementSet_iff_of_isEPO`.
- `DihedralGroup.isEPO_of_odd_prime`, `DihedralGroup.instIsEPOThree`,
  `QuaternionGroup.instIsEPPOTwo`, `QuaternionGroup.not_isEPO_two`,
  `Group.not_isEPPO_multiplicative_zmod_six`,
  `Group.not_enhancedPowerGraph_le_orderSupergraph_zmod_six`,
  `Group.not_orderSupergraph_le_enhancedPowerGraph_dihedral_three`.

## References

* Ramesh Prasad Panda, Papi Ray, *Characterizing finite groups whose order supergraphs satisfy a
  connectivity condition*, arXiv:2501.12307 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Group

/-! ### 1. Order Supergraph and Basic API -/

section OrderSupergraph

variable {G : Type*} [Group G]

variable (G) in
/-- The *order supergraph* of a group `G` (Hamzeh–Ashrafi, 2017): distinct elements `u` and `v`
are adjacent if and only if both have finite positive order (`0 < orderOf u` and `0 < orderOf v`)
and one element's order divides the other's (`orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u`). -/
def orderSupergraph : SimpleGraph G where
  Adj u v :=
    u ≠ v ∧ 0 < orderOf u ∧ 0 < orderOf v ∧ (orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u)
  symm := ⟨fun _ _ ⟨hne, hu, hv, hdvd⟩ ↦ ⟨hne.symm, hv, hu, hdvd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (G) in
/-- Definitional expansion of `Group.orderSupergraph`. -/
theorem orderSupergraph_def :
    orderSupergraph G =
      { Adj := fun u v ↦
          u ≠ v ∧ 0 < orderOf u ∧ 0 < orderOf v ∧
            (orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u)
        symm := ⟨fun _ _ ⟨hne, hu, hv, hdvd⟩ ↦ ⟨hne.symm, hv, hu, hdvd.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Unfolding characterization of adjacency in `Group.orderSupergraph G` for an arbitrary group `G`.
Tagged `@[simp low]` so that `orderSupergraph_adj_of_finite` and identity-domination simp rules
fire first when `[Finite G]` is available. -/
@[simp low, grind =]
theorem orderSupergraph_adj {u v : G} :
    (orderSupergraph G).Adj u v ↔
      u ≠ v ∧ 0 < orderOf u ∧ 0 < orderOf v ∧ (orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u) :=
  Iff.rfl

/-- In a torsion group `G`, two elements are adjacent in `Group.orderSupergraph G` if and only if
they are distinct and one order divides the other. -/
theorem orderSupergraph_adj_of_isMulTorsion (hG : IsMulTorsion G) {u v : G} :
    (orderSupergraph G).Adj u v ↔ u ≠ v ∧ (orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u) := by
  simp [orderSupergraph_adj, (hG u).orderOf_pos, (hG v).orderOf_pos]

/-- In a finite group `G`, two elements are adjacent in `Group.orderSupergraph G` if and only if
they are distinct and one order divides the other. -/
@[simp]
theorem orderSupergraph_adj_of_finite [Finite G] {u v : G} :
    (orderSupergraph G).Adj u v ↔ u ≠ v ∧ (orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u) :=
  orderSupergraph_adj_of_isMulTorsion fun x ↦ isOfFinOrder_of_finite x

/-- For any element `v : G` of positive finite order (`0 < orderOf v`), `1` is adjacent to `v` in
`Group.orderSupergraph G` if and only if `v ≠ 1`. -/
theorem orderSupergraph_adj_one_left_of_orderOf_pos {v : G} (hv : 0 < orderOf v) :
    (orderSupergraph G).Adj 1 v ↔ v ≠ 1 := by
  simp [orderSupergraph_adj, hv, ne_comm]

/-- For any element `u : G` of positive finite order (`0 < orderOf u`), `u` is adjacent to `1` in
`Group.orderSupergraph G` if and only if `u ≠ 1`. -/
theorem orderSupergraph_adj_one_right_of_orderOf_pos {u : G} (hu : 0 < orderOf u) :
    (orderSupergraph G).Adj u 1 ↔ u ≠ 1 := by
  simp [orderSupergraph_adj, hu]

/-- In a finite group `G`, `1` is adjacent to `v` in `Group.orderSupergraph G` if and only if
`v ≠ 1`. Tagged `@[simp high]` so it simplifies before `orderSupergraph_adj_of_finite`. -/
@[simp high]
theorem orderSupergraph_adj_one_left [Finite G] {v : G} :
    (orderSupergraph G).Adj 1 v ↔ v ≠ 1 :=
  orderSupergraph_adj_one_left_of_orderOf_pos (orderOf_pos v)

/-- In a finite group `G`, `u` is adjacent to `1` in `Group.orderSupergraph G` if and only if
`u ≠ 1`. Tagged `@[simp high]` so it simplifies before `orderSupergraph_adj_of_finite`. -/
@[simp high]
theorem orderSupergraph_adj_one_right [Finite G] {u : G} :
    (orderSupergraph G).Adj u 1 ↔ u ≠ 1 :=
  orderSupergraph_adj_one_right_of_orderOf_pos (orderOf_pos u)

private lemma orderOf_dvd_of_mem_zpowers {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

/-- In any torsion group `G`, the power graph `Group.powerGraph G` is a spanning subgraph of the
order supergraph `Group.orderSupergraph G`. -/
theorem powerGraph_le_orderSupergraph_of_isMulTorsion (hG : IsMulTorsion G) :
    powerGraph G ≤ orderSupergraph G := by
  intro u v hadj
  obtain ⟨hne, hmem⟩ := powerGraph_adj.mp hadj
  rw [orderSupergraph_adj_of_isMulTorsion hG]
  exact ⟨hne, hmem.imp orderOf_dvd_of_mem_zpowers orderOf_dvd_of_mem_zpowers⟩

/-- In any finite group `G`, the power graph `Group.powerGraph G` is a spanning subgraph of the
order supergraph `Group.orderSupergraph G`. -/
theorem powerGraph_le_orderSupergraph [Finite G] :
    powerGraph G ≤ orderSupergraph G :=
  powerGraph_le_orderSupergraph_of_isMulTorsion fun x ↦ isOfFinOrder_of_finite x

/-- For any finite group `G`, the order supergraph `Group.orderSupergraph G` is connected. -/
theorem connected_orderSupergraph [Finite G] :
    (orderSupergraph G).Connected :=
  (connected_powerGraph G).mono powerGraph_le_orderSupergraph

end OrderSupergraph

end Group

/-! ### Functorial Isomorphisms of Order Supergraphs -/

namespace MulEquiv

section OrderSupergraphIso

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between `Group.orderSupergraph G`
and `Group.orderSupergraph H`. -/
def orderSupergraphIso (e : G ≃* H) : Group.orderSupergraph G ≃g Group.orderSupergraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [toEquiv_eq_coe, EquivLike.coe_coe, Group.orderSupergraph_adj,
      ne_eq, e.injective.eq_iff, e.orderOf_eq]

/-- Definitional expansion of `MulEquiv.orderSupergraphIso` on underlying vertices. -/
theorem orderSupergraphIso_def (e : G ≃* H) : (e.orderSupergraphIso : G → H) = e := rfl

@[simp, grind =]
theorem orderSupergraphIso_apply (e : G ≃* H) (x : G) : e.orderSupergraphIso x = e x := rfl

@[simp, grind =]
theorem orderSupergraphIso_symm_apply (e : G ≃* H) (y : H) :
    e.orderSupergraphIso.symm y = e.symm y := rfl

@[simp]
theorem orderSupergraphIso_refl : (MulEquiv.refl G).orderSupergraphIso = SimpleGraph.Iso.refl := rfl

@[simp]
theorem orderSupergraphIso_symm (e : G ≃* H) :
    e.symm.orderSupergraphIso = e.orderSupergraphIso.symm := rfl

@[simp]
theorem orderSupergraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).orderSupergraphIso = e₁.orderSupergraphIso.trans e₂.orderSupergraphIso := rfl

end OrderSupergraphIso

end MulEquiv

namespace Group

/-! ### 2. Cliques, Exponent Domination, Completeness, and Hamzeh–Ashrafi Coincidence -/

section CliquesAndCompleteness

variable {G : Type*} [Group G]

/-- For every positive integer `d`, the exact-order slice `{g : G | orderOf g = d}` forms a clique
in `Group.orderSupergraph G`. -/
theorem isClique_orderSupergraph_setOf_orderOf_eq {d : ℕ} (hd : 0 < d) :
    (orderSupergraph G).IsClique {g : G | orderOf g = d} :=
  fun _ hu _ hv huv ↦ ⟨huv, hu ▸ hd, hv ▸ hd, Or.inl (hu ▸ hv ▸ dvd_rfl)⟩

/-- For any positive integers `d₁, d₂` satisfying `d₁ ∣ d₂`, the set
`{g : G | orderOf g = d₁ ∨ orderOf g = d₂}` forms a clique in `Group.orderSupergraph G`. -/
theorem isClique_orderSupergraph_of_dvd {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hdvd : d₁ ∣ d₂) :
    (orderSupergraph G).IsClique {g : G | orderOf g = d₁ ∨ orderOf g = d₂} := by
  intro u hu v hv huv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact ⟨huv, hu ▸ hd₁, hv ▸ hd₁, Or.inl (hu ▸ hv ▸ dvd_rfl)⟩
  · exact ⟨huv, hu ▸ hd₁, hv ▸ hd₂, Or.inl (hu ▸ hv ▸ hdvd)⟩
  · exact ⟨huv, hu ▸ hd₂, hv ▸ hd₁, Or.inr (hu ▸ hv ▸ hdvd)⟩
  · exact ⟨huv, hu ▸ hd₂, hv ▸ hd₂, Or.inl (hu ▸ hv ▸ dvd_rfl)⟩

/-- For every prime `p`, the set `{g : G | ∃ k : ℕ, orderOf g = p ^ k}` of elements of `p`-power
order forms a clique in `Group.orderSupergraph G`. -/
theorem isClique_orderSupergraph_primePow {p : ℕ} (hp : p.Prime) :
    (orderSupergraph G).IsClique {g : G | ∃ k : ℕ, orderOf g = p ^ k} := by
  rintro u ⟨a, ha⟩ v ⟨b, hb⟩ huv
  refine ⟨huv, ha ▸ pow_pos hp.pos a, hb ▸ pow_pos hp.pos b, ?_⟩
  rcases le_total a b with hab | hba
  · exact Or.inl (ha ▸ hb ▸ Nat.pow_dvd_pow p hab)
  · exact Or.inr (ha ▸ hb ▸ Nat.pow_dvd_pow p hba)

/-- In a finite group `G`, any element `u` whose order equals `Monoid.exponent G` is adjacent in
`Group.orderSupergraph G` to every distinct element `v ≠ u`. -/
theorem orderSupergraph_adj_of_orderOf_eq_exponent [Finite G] {u v : G}
    (hu : orderOf u = Monoid.exponent G) (hne : u ≠ v) :
    (orderSupergraph G).Adj u v :=
  orderSupergraph_adj_of_finite.mpr ⟨hne, Or.inr (hu ▸ Monoid.order_dvd_exponent v)⟩

/-- For every prime `p` and every `p`-group `G` (finite or infinite), the order supergraph
`Group.orderSupergraph G` is complete. -/
theorem orderSupergraph_eq_top_of_isPGroup {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    orderSupergraph G = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ?_⟩
  exact isClique_orderSupergraph_primePow hp (hG.exists_orderOf_eq_pow u)
    (hG.exists_orderOf_eq_pow v) hne

private lemma exists_two_primes_dvd_of_not_isPrimePow {n : ℕ} (hn : 1 < n)
    (hnp : ¬ IsPrimePow n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
  have hn0 : n ≠ 0 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac
  set k := n.factorization p
  set m := n / p ^ k
  have hkpos : 0 < k := hp.factorization_pos_of_dvd hn0 hpdvd
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
  have hm_ne_one : m ≠ 1 := fun hm1 ↦ hnp ((isPrimePow_nat_iff n).mpr
    ⟨p, k, hp, hkpos, by simpa [hm1] using hmul⟩)
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hm_ne_one
  have hq_ne_p : q ≠ p := by rintro rfl; exact Nat.not_dvd_ordCompl hp hn0 hqdvd
  exact ⟨p, q, hp, hq, hq_ne_p.symm, hpdvd, hqdvd.trans (Nat.div_dvd_of_dvd hpk_dvd)⟩

/-- For any finite nontrivial group `G`, the order supergraph `Group.orderSupergraph G` is complete
if and only if `Nat.card G` is a prime power. -/
theorem orderSupergraph_eq_top_iff_of_nontrivial [Finite G] [Nontrivial G] :
    orderSupergraph G = ⊤ ↔ IsPrimePow (Nat.card G) := by
  refine ⟨fun htop ↦ ?_, fun hpp ↦ ?_⟩
  · by_contra hnp
    obtain ⟨p, q, hp, hq, hpq, hpdvd, hqdvd⟩ :=
      exists_two_primes_dvd_of_not_isPrimePow Finite.one_lt_card hnp
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hpdvd
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqdvd
    have hxy : x ≠ y := fun h ↦ hpq (hx.symm.trans ((congrArg orderOf h).trans hy))
    have hadj : (orderSupergraph G).Adj x y := htop ▸ hxy
    rcases (orderSupergraph_adj_of_finite.mp hadj).2 with hdvd | hdvd
    · exact hpq ((hq.dvd_iff_eq hp.ne_one).mp (hx ▸ hy ▸ hdvd)).symm
    · exact hpq ((hp.dvd_iff_eq hq.ne_one).mp (hx ▸ hy ▸ hdvd))
  · obtain ⟨p, k, hp, -, hcard⟩ := (isPrimePow_nat_iff (Nat.card G)).mp hpp
    exact orderSupergraph_eq_top_of_isPGroup hp (IsPGroup.of_card hcard.symm)

/-- For any finite group `G`, the order supergraph `Group.orderSupergraph G` is complete if and
only if either `G` is trivial (`Subsingleton G`) or `Nat.card G` is a prime power. -/
theorem orderSupergraph_eq_top_iff [Finite G] :
    orderSupergraph G = ⊤ ↔ Subsingleton G ∨ IsPrimePow (Nat.card G) := by
  by_cases hsub : Subsingleton G
  · have htop : orderSupergraph G = ⊤ := by
      ext u v
      exact ⟨fun h ↦ (h.1 (Subsingleton.elim u v)).elim,
        fun h ↦ (h (Subsingleton.elim u v)).elim⟩
    simp [htop, hsub]
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    simp [orderSupergraph_eq_top_iff_of_nontrivial, hsub]

/-- In any finite cyclic group `G`, the power graph and the order supergraph coincide. -/
theorem powerGraph_eq_orderSupergraph_of_isCyclic [Finite G] [IsCyclic G] :
    powerGraph G = orderSupergraph G := by
  refine le_antisymm powerGraph_le_orderSupergraph fun u v hadj ↦ ?_
  obtain ⟨hne, hdvd⟩ := orderSupergraph_adj_of_finite.mp hadj
  refine powerGraph_adj.mpr ⟨hne, hdvd.imp (fun h ↦ ?_) (fun h ↦ ?_)⟩
  · have hle : Subgroup.zpowers u ≤ Subgroup.zpowers v :=
      IsCyclic.subgroup_le_iff_card_dvd.mpr (by rwa [Nat.card_zpowers, Nat.card_zpowers])
    exact hle (Subgroup.mem_zpowers u)
  · have hle : Subgroup.zpowers v ≤ Subgroup.zpowers u :=
      IsCyclic.subgroup_le_iff_card_dvd.mpr (by rwa [Nat.card_zpowers, Nat.card_zpowers])
    exact hle (Subgroup.mem_zpowers v)

/-- **Hamzeh–Ashrafi Theorem**: for any finite group `G`, the power graph `Group.powerGraph G`
equals the order supergraph `Group.orderSupergraph G` if and only if `G` is cyclic. -/
theorem powerGraph_eq_orderSupergraph_iff [Finite G] :
    powerGraph G = orderSupergraph G ↔ IsCyclic G := by
  refine ⟨fun heq ↦ ?_, fun _ ↦ powerGraph_eq_orderSupergraph_of_isCyclic⟩
  classical
  let _ := Fintype.ofFinite G
  refine isCyclic_of_card_pow_eq_one_le fun {n} hn ↦ ?_
  rw [← sum_card_orderOf_eq_card_pow_eq_one (G := G) hn.ne']
  conv_rhs => rw [← Nat.sum_totient n]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  let S : Finset G := Finset.univ.filter fun a : G ↦ orderOf a = d
  change S.card ≤ d.totient
  rcases S.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  · have hx₀_ord : orderOf x₀ = d := (Finset.mem_filter.mp hx₀).2
    have hmem_zpow : ∀ y ∈ S, y ∈ Subgroup.zpowers x₀ := fun y hy ↦ by
      have hy_ord : orderOf y = d := (Finset.mem_filter.mp hy).2
      by_cases hyx : y = x₀
      · exact hyx ▸ Subgroup.mem_zpowers x₀
      · have hadj : (orderSupergraph G).Adj y x₀ :=
          isClique_orderSupergraph_setOf_orderOf_eq hd_pos hy_ord hx₀_ord hyx
        rcases (powerGraph_adj.mp (heq ▸ hadj)).2 with hmem | hmem
        · exact hmem
        · have heq_sub : Subgroup.zpowers x₀ = Subgroup.zpowers y :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, hx₀_ord, hy_ord])
          exact heq_sub ▸ Subgroup.mem_zpowers y
    let T : Finset (Subgroup.zpowers x₀) :=
      Finset.univ.filter fun z : Subgroup.zpowers x₀ ↦ orderOf z = d
    have hcard_le : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun y ↦ if h : y ∈ S then ⟨y, hmem_zpow y h⟩ else ⟨1, one_mem _⟩)
        (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hinj ↦ ?_)
      · rw [Finset.mem_coe] at hy
        dsimp only
        rw [dite_eq_left hy, Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← Subgroup.orderOf_coe]
        exact (Finset.mem_filter.mp hy).2
      · rw [Finset.mem_coe] at hy₁ hy₂
        dsimp only at hinj
        rw [dite_eq_left hy₁, dite_eq_left hy₂, Subtype.mk.injEq] at hinj
        exact hinj
    have hT_eq : T.card = d.totient := by
      have hdvd : d ∣ Fintype.card (Subgroup.zpowers x₀) := by
        rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hx₀_ord]
      exact IsCyclic.card_orderOf_eq_totient hdvd
    exact hT_eq ▸ hcard_le

end CliquesAndCompleteness

/-! ### 3. EPPO and EPO Groups and Prime-Power Element Loci -/

/-- A group `G` is an *EPPO-group* (a group whose nontrivial elements have prime-power orders,
also called a CP-group) if `IsPrimePow (orderOf g)` holds for every `g ≠ 1` in `G`. -/
class IsEPPO (G : Type*) [Group G] : Prop where
  /-- Every non-identity element of `G` has prime-power order. -/
  isPrimePow_orderOf : ∀ g : G, g ≠ 1 → IsPrimePow (orderOf g)

/-- Definitional expansion of `Group.IsEPPO`. -/
theorem isEPPO_def {G : Type*} [Group G] : IsEPPO G ↔ ∀ g : G, g ≠ 1 → IsPrimePow (orderOf g) :=
  ⟨fun h ↦ h.isPrimePow_orderOf, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isEPPO_iff {G : Type*} [Group G] : IsEPPO G ↔ ∀ g : G, g ≠ 1 → IsPrimePow (orderOf g) :=
  isEPPO_def

/-- Every EPPO-group is a torsion group (`IsMulTorsion G`), since `0` is not a prime power. -/
theorem IsEPPO.isMulTorsion {G : Type*} [Group G] [IsEPPO G] : IsMulTorsion G := fun g ↦ by
  by_cases hg : g = 1
  · exact hg ▸ IsOfFinOrder.one
  · exact orderOf_pos_iff.mp (IsEPPO.isPrimePow_orderOf g hg).pos

/-- For every prime `p`, any `p`-group `G` (finite or infinite) is an EPPO-group. -/
theorem IsEPPO.of_isPGroup {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsEPPO G := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun g hg ↦ ?_⟩
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow g
  have hk0 : k ≠ 0 := fun hk0 ↦ hg (orderOf_eq_one_iff.mp (by simpa [hk0] using hk))
  exact hk ▸ hp.isPrimePow.pow hk0

/-- A group `G` is an *EPO-group* (a group whose nontrivial elements have prime orders) if
`(orderOf g).Prime` holds for every `g ≠ 1` in `G`. -/
class IsEPO (G : Type*) [Group G] : Prop where
  /-- Every non-identity element of `G` has prime order. -/
  prime_orderOf : ∀ g : G, g ≠ 1 → (orderOf g).Prime

/-- Definitional expansion of `Group.IsEPO`. -/
theorem isEPO_def {G : Type*} [Group G] : IsEPO G ↔ ∀ g : G, g ≠ 1 → (orderOf g).Prime :=
  ⟨fun h ↦ h.prime_orderOf, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isEPO_iff {G : Type*} [Group G] : IsEPO G ↔ ∀ g : G, g ≠ 1 → (orderOf g).Prime :=
  isEPO_def

/-- Every EPO-group is an EPPO-group, since every prime number is a prime power. -/
instance IsEPO.toIsEPPO {G : Type*} [Group G] [IsEPO G] : IsEPPO G where
  isPrimePow_orderOf g hg := (IsEPO.prime_orderOf g hg).isPrimePow

/-- Every subsingleton (trivial) group is vacuously an EPO-group (and hence an EPPO-group). -/
instance instIsEPOOfSubsingleton {G : Type*} [Group G] [Subsingleton G] : IsEPO G where
  prime_orderOf g hg := (hg (Subsingleton.elim g 1)).elim

/-- For a group `G` and `p : ℕ`, `Group.pElementSet G p` is the set of nontrivial elements of `G`
whose order is a positive power `p ^ k` (`1 ≤ k`). -/
def pElementSet (G : Type*) [Group G] (p : ℕ) : Set G :=
  {g : G | g ≠ 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ orderOf g = p ^ k}

/-- Definitional expansion of `Group.pElementSet`. -/
theorem pElementSet_def (G : Type*) [Group G] (p : ℕ) :
    pElementSet G p = {g : G | g ≠ 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ orderOf g = p ^ k} := rfl

@[simp, grind =]
theorem mem_pElementSet_iff {G : Type*} [Group G] {p : ℕ} {g : G} :
    g ∈ pElementSet G p ↔ g ≠ 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ orderOf g = p ^ k := Iff.rfl

end Group

namespace Subgroup

/-- Every subgroup `H` of an EPPO-group `G` is itself an EPPO-group. -/
instance instIsEPPO {G : Type*} [Group G] [Group.IsEPPO G] (H : Subgroup G) :
    Group.IsEPPO H where
  isPrimePow_orderOf x hx := by
    have hxG : (x : G) ≠ 1 := fun h ↦ hx (Subtype.ext h)
    rw [← Subgroup.orderOf_coe]
    exact Group.IsEPPO.isPrimePow_orderOf (x : G) hxG

/-- Every subgroup `H` of an EPO-group `G` is itself an EPO-group. -/
instance instIsEPO {G : Type*} [Group G] [Group.IsEPO G] (H : Subgroup G) :
    Group.IsEPO H where
  prime_orderOf x hx := by
    have hxG : (x : G) ≠ 1 := fun h ↦ hx (Subtype.ext h)
    rw [← Subgroup.orderOf_coe]
    exact Group.IsEPO.prime_orderOf (x : G) hxG

end Subgroup

namespace MulEquiv

section EPPOAndPElements

variable {G H : Type*} [Group G] [Group H]

/-- Group isomorphisms preserve and reflect `Group.IsEPPO`. -/
theorem isEPPO_iff (e : G ≃* H) : Group.IsEPPO G ↔ Group.IsEPPO H := by
  simp only [Group.isEPPO_iff]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxs : e.symm y ≠ 1 := fun h1 ↦ hy ((e.apply_symm_apply y).symm.trans (h1 ▸ map_one e))
    simpa [e.symm.orderOf_eq] using h (e.symm y) hxs
  · have hex : e x ≠ 1 := fun h1 ↦ hx (e.injective (h1.trans (map_one e).symm))
    simpa [e.orderOf_eq] using h (e x) hex

/-- Group isomorphisms preserve and reflect `Group.IsEPO`. -/
theorem isEPO_iff (e : G ≃* H) : Group.IsEPO G ↔ Group.IsEPO H := by
  simp only [Group.isEPO_iff]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxs : e.symm y ≠ 1 := fun h1 ↦ hy ((e.apply_symm_apply y).symm.trans (h1 ▸ map_one e))
    simpa [e.symm.orderOf_eq] using h (e.symm y) hxs
  · have hex : e x ≠ 1 := fun h1 ↦ hx (e.injective (h1.trans (map_one e).symm))
    simpa [e.orderOf_eq] using h (e x) hex

/-- A group isomorphism `e : G ≃* H` maps `Group.pElementSet G p` onto `Group.pElementSet H p`. -/
theorem image_pElementSet (e : G ≃* H) (p : ℕ) :
    e '' Group.pElementSet G p = Group.pElementSet H p := by
  ext y; simp only [Set.mem_image, Group.mem_pElementSet_iff]
  refine ⟨fun ⟨x, ⟨hx1, k, hk1, hk⟩, hxy⟩ ↦
      ⟨fun h1 ↦ hx1 (e.injective (hxy.trans (h1.trans (map_one e).symm))),
        k, hk1, by rw [← hxy, e.orderOf_eq, hk]⟩,
    fun ⟨hy1, k, hk1, hk⟩ ↦ ⟨e.symm y,
      ⟨fun h1 ↦ hy1 ((e.apply_symm_apply y).symm.trans (h1 ▸ map_one e)),
        k, hk1, by rw [e.symm.orderOf_eq, hk]⟩, e.apply_symm_apply y⟩⟩

/-- Group isomorphisms preserve the extended cardinality of `Group.pElementSet`. -/
theorem encard_pElementSet_eq (e : G ≃* H) (p : ℕ) :
    (Group.pElementSet G p).encard = (Group.pElementSet H p).encard := by
  rw [← e.image_pElementSet p, e.injective.encard_image]

end EPPOAndPElements

end MulEquiv

namespace Group

section PElementDecompositionAndSylow

variable {G : Type*} [Group G]

/-- In an EPO-group `G`, for any prime `p`, an element `g : G` belongs to `Group.pElementSet G p`
if and only if `orderOf g = p`. -/
theorem mem_pElementSet_iff_orderOf_eq_of_isEPO [IsEPO G] {p : ℕ} (hp : p.Prime) {g : G} :
    g ∈ pElementSet G p ↔ orderOf g = p := by
  refine ⟨fun ⟨hg1, k, hk1, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hpr : (p ^ k).Prime := hk ▸ IsEPO.prime_orderOf g hg1
    have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
    have heq : p = p ^ k := ((Nat.dvd_prime hpr).mp hdvd).resolve_left hp.ne_one
    exact hk.trans heq.symm
  · refine ⟨?_, 1, le_rfl, by rw [pow_one, h]⟩
    rintro rfl
    exact hp.ne_one (h.symm.trans orderOf_one)

/-- For every prime `p`, `Group.pElementSet G p` forms a clique in `Group.orderSupergraph G`. -/
theorem isClique_orderSupergraph_pElementSet {p : ℕ} (hp : p.Prime) :
    (orderSupergraph G).IsClique (pElementSet G p) := by
  refine (isClique_orderSupergraph_primePow hp).subset ?_
  rintro _ ⟨_, k, _, hk⟩
  exact ⟨k, hk⟩

/-- For distinct primes `p ≠ q`, `Group.pElementSet G p` and `Group.pElementSet G q` are
disjoint. -/
theorem disjoint_pElementSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Disjoint (pElementSet G p) (pElementSet G q) := by
  refine Set.disjoint_left.mpr fun g ⟨_, a, ha1, ha⟩ ⟨_, b, _, hb⟩ ↦ hne ?_
  have hdvd : p ∣ q ^ b := ha.symm.trans hb ▸ dvd_pow_self p (by omega)
  exact ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one

/-- For distinct primes `p ≠ q`, no element of `Group.pElementSet G p` is adjacent in
`Group.orderSupergraph G` to any element of `Group.pElementSet G q`. -/
theorem not_orderSupergraph_adj_of_mem_pElementSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) {x y : G} (hx : x ∈ pElementSet G p) (hy : y ∈ pElementSet G q) :
    ¬ (orderSupergraph G).Adj x y := by
  obtain ⟨_, a, ha1, ha⟩ := hx
  obtain ⟨_, b, hb1, hb⟩ := hy
  intro hadj
  rcases (orderSupergraph_adj.mp hadj).2.2.2 with hdvd | hdvd
  · have hpdvd : p ∣ q ^ b := (dvd_pow_self p (by omega)).trans (ha ▸ hb ▸ hdvd)
    exact hne (((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hpdvd)).resolve_left hp.ne_one)
  · have hqdvd : q ∣ p ^ a := (dvd_pow_self q (by omega)).trans (ha ▸ hb ▸ hdvd)
    exact hne (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqdvd)).resolve_left hq.ne_one).symm

/-- In any EPPO-group `G`, the non-identity elements `({1} : Set G)ᶜ` decompose as the union of
`Group.pElementSet G p` over all primes `p`. -/
theorem iUnion_pElementSet_eq_compl_one [IsEPPO G] :
    (⋃ p : {p : ℕ // p.Prime}, pElementSet G p.val) = ({1} : Set G)ᶜ := by
  ext g
  simp only [Set.mem_iUnion, mem_pElementSet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hg1, _⟩ ↦ hg1, fun hg1 ↦ ?_⟩
  obtain ⟨p, k, hp, hkpos, hpk⟩ := (isPrimePow_nat_iff _).mp (IsEPPO.isPrimePow_orderOf g hg1)
  exact ⟨⟨p, hp⟩, hg1, k, hkpos, hpk.symm⟩

private lemma mem_pElementSet_iff_exists_sylow {p : ℕ} (hp : p.Prime) {g : G} :
    g ∈ pElementSet G p ↔ g ≠ 1 ∧ ∃ P : Sylow p G, g ∈ (P : Subgroup G) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun ⟨hg1, k, _, hk⟩ ↦ ⟨hg1, ?_⟩, fun ⟨hg1, P, hgP⟩ ↦ ⟨hg1, ?_⟩⟩
  · have hPgrp : IsPGroup p (Subgroup.zpowers g) :=
      IsPGroup.of_card (by rw [Nat.card_zpowers, hk])
    obtain ⟨P, hle⟩ := hPgrp.exists_le_sylow
    exact ⟨P, hle (Subgroup.mem_zpowers g)⟩
  · obtain ⟨k, hk⟩ := P.isPGroup.exists_orderOf_eq_pow ⟨g, hgP⟩
    rw [← Subgroup.orderOf_coe] at hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hg1 (orderOf_eq_one_iff.mp (by simpa using hk))
    exact ⟨k, Nat.one_le_iff_ne_zero.mpr hk0, hk⟩

private lemma sylow_diff_one_subset_pElementSet {p : ℕ} (hp : p.Prime) (P : Sylow p G) :
    ((P : Subgroup G) : Set G) \ {1} ⊆ pElementSet G p := by
  rintro g ⟨hgP, hg1⟩
  exact (mem_pElementSet_iff_exists_sylow hp).mpr ⟨Set.mem_singleton_iff.not.mp hg1, P, hgP⟩

private lemma ncard_subgroup_diff_one [Finite G] (H : Subgroup G) :
    ((H : Set G) \ {1}).ncard = Nat.card H - 1 := by
  have hmem : (1 : G) ∈ (H : Set G) := one_mem H
  have h1 : ({1} : Set G) ⊆ (H : Set G) := Set.singleton_subset_iff.mpr hmem
  have hadd := Set.ncard_sdiff_add_ncard_of_subset h1 (Set.toFinite (H : Set G))
  have hcard : (H : Set G).ncard = Nat.card H := (Nat.card_coe_set_eq (H : Set G)).symm
  rw [Set.ncard_singleton, hcard] at hadd
  omega

/-- For any finite group `G` and prime `p` not dividing `Nat.card G`, `Group.pElementSet G p` is
empty. -/
theorem pElementSet_eq_empty_of_not_dvd [Finite G] {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ Nat.card G) :
    pElementSet G p = ∅ := by
  have : Fact p.Prime := ⟨hp⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ ?_
  obtain ⟨hg1, P, hgP⟩ := (mem_pElementSet_iff_exists_sylow hp).mp hg
  have hcard : Nat.card P = 1 := by
    rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  have hbot : (P : Subgroup G) = ⊥ := Subgroup.eq_bot_of_card_eq _ hcard
  exact hg1 (Subgroup.mem_bot.mp (hbot ▸ hgP))

/-- For any finite group `G` and prime `p ≥ 5` dividing `Nat.card G`, `Group.pElementSet G p` has
extended cardinality at least `4`. -/
theorem four_le_encard_pElementSet_of_five_le [Finite G] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hdvd : p ∣ Nat.card G) :
    4 ≤ (pElementSet G p).encard := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdvd
  let H : Subgroup G := Subgroup.zpowers g
  have hsub : ((H : Set G) \ {1}) ⊆ pElementSet G p := by
    intro x ⟨hxH, hx1⟩
    have hx1' : x ≠ 1 := Set.mem_singleton_iff.not.mp hx1
    have hdvd_x : orderOf x ∣ p := hg ▸ orderOf_dvd_of_mem_zpowers hxH
    have hord_x : orderOf x = p :=
      ((Nat.dvd_prime hp).mp hdvd_x).resolve_left (mt orderOf_eq_one_iff.mp hx1')
    exact ⟨hx1', 1, le_rfl, by rw [pow_one, hord_x]⟩
  have hncard : 4 ≤ ((H : Set G) \ {1}).ncard := by
    rw [ncard_subgroup_diff_one H, Nat.card_zpowers, hg]; omega
  calc (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) := rfl
    _ ≤ (((H : Set G) \ {1}).ncard : ℕ∞) := Nat.cast_le.mpr hncard
    _ = ((H : Set G) \ {1}).encard := (Set.toFinite _).cast_ncard_eq
    _ ≤ (pElementSet G p).encard := Set.encard_le_encard hsub

private lemma disjoint_sylow_diff_one_of_card_prime [Finite G] {q : ℕ} (hq : q.Prime)
    {P Q : Sylow q G} (hP : Nat.card P = q) (hne : P ≠ Q) :
    Disjoint (((P : Subgroup G) : Set G) \ {1}) (((Q : Subgroup G) : Set G) \ {1}) := by
  have : Fact q.Prime := ⟨hq⟩
  refine Set.disjoint_left.mpr fun x ⟨hxP, hx1⟩ ⟨hxQ, _⟩ ↦ ?_
  have hx1' : x ≠ 1 := Set.mem_singleton_iff.not.mp hx1
  have hmem_inf : x ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hxP, hxQ⟩
  have hsubP : ((P : Subgroup G) ⊓ (Q : Subgroup G)) ≤ P := inf_le_left
  have hdvd : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) ∣ q :=
    (Subgroup.card_dvd_of_le hsubP).trans hP.dvd
  rcases (Nat.dvd_prime hq).mp hdvd with hcard1 | hcardq
  · have hbot := Subgroup.eq_bot_of_card_eq _ hcard1
    exact hx1' (Subgroup.mem_bot.mp (hbot ▸ hmem_inf))
  · have heqP : ((P : Subgroup G) ⊓ (Q : Subgroup G)) = P :=
      Subgroup.eq_of_le_of_card_ge hsubP (by rw [hcardq, hP])
    have hPQ : (P : Subgroup G) ≤ (Q : Subgroup G) := heqP ▸ inf_le_right
    have hQcard : Nat.card Q = q :=
      (Q.card_eq_multiplicity.trans P.card_eq_multiplicity.symm).trans hP
    have heqPQ : (P : Subgroup G) = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hPQ (by rw [hQcard, hP])
    exact hne (Sylow.ext heqPQ)

/-- For any finite group `G` and `q ∈ {2, 3}`, `3 ≤ (Group.pElementSet G q).encard` holds if and
only if there exists a nontrivial Sylow `q`-subgroup `P` of `G` such that either `Nat.card P ≠ q`
or `(P : Subgroup G)` is not normal in `G`. -/
theorem three_le_encard_pElementSet_iff_of_two_or_three [Finite G] {q : ℕ}
    (hq23 : q = 2 ∨ q = 3) :
    3 ≤ (pElementSet G q).encard ↔
      ∃ P : Sylow q G, (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ q ∨ ¬ (P : Subgroup G).Normal) := by
  have hq : q.Prime := by rcases hq23 with rfl | rfl <;> decide
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨fun h3 ↦ ?_, fun ⟨P, hPbot, hcase⟩ ↦ ?_⟩
  · obtain ⟨P⟩ : Nonempty (Sylow q G) := inferInstance
    have hPbot : (P : Subgroup G) ≠ ⊥ := by
      intro hbot
      have hcardP : Nat.card P = 1 := by rw [hbot, Subgroup.card_bot]
      have hndvd : ¬ q ∣ Nat.card G := by
        intro hdvd
        have h1 : 1 ≤ (Nat.card G).factorization q :=
          (hq.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hdvd
        have hmul := P.card_eq_multiplicity
        rw [hcardP] at hmul
        have hgt : 1 < q ^ (Nat.card G).factorization q :=
          one_lt_pow₀ hq.one_lt (by omega)
        omega
      rw [pElementSet_eq_empty_of_not_dvd hq hndvd, Set.encard_empty] at h3
      exact absurd h3 (by decide)
    refine ⟨P, hPbot, ?_⟩
    by_contra! hcontr
    obtain ⟨hcardq, hnorm⟩ := hcontr
    let _ : Unique (Sylow q G) := P.unique_of_normal hnorm
    have heq_set : pElementSet G q = ((P : Subgroup G) : Set G) \ {1} := by
      ext g
      rw [mem_pElementSet_iff_exists_sylow hq]
      simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun ⟨hg1, Q, hgQ⟩ ↦ ⟨Subsingleton.elim Q P ▸ hgQ, hg1⟩,
        fun ⟨hgP, hg1⟩ ↦ ⟨hg1, P, hgP⟩⟩
    have hncard : (((P : Subgroup G) : Set G) \ {1}).ncard = q - 1 := by
      rw [ncard_subgroup_diff_one (P : Subgroup G), hcardq]
    rw [heq_set, ← (Set.toFinite _).cast_ncard_eq, hncard] at h3
    have h3nat : 3 ≤ q - 1 := Nat.cast_le.mp h3
    rcases hq23 with rfl | rfl <;> omega
  · by_cases hcard_ne : Nat.card P ≠ q
    · have h1lt : 1 < Nat.card P := (Subgroup.one_lt_card_iff_ne_bot _).mpr hPbot
      set k := (Nat.card G).factorization q
      have hk : Nat.card P = q ^ k := P.card_eq_multiplicity
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k'
        · rw [pow_zero] at hk; omega
        · rw [pow_one] at hk; exact (hcard_ne hk).elim
        · omega
      have hcard4 : 4 ≤ Nat.card P := by
        rw [hk]
        exact (Nat.pow_le_pow_left hq.two_le 2).trans (Nat.pow_le_pow_right hq.pos hk2)
      have hncard3 : 3 ≤ (((P : Subgroup G) : Set G) \ {1}).ncard := by
        rw [ncard_subgroup_diff_one]; omega
      calc (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) := rfl
        _ ≤ ((((P : Subgroup G) : Set G) \ {1}).ncard : ℕ∞) := Nat.cast_le.mpr hncard3
        _ = (((P : Subgroup G) : Set G) \ {1}).encard := (Set.toFinite _).cast_ncard_eq
        _ ≤ (pElementSet G q).encard :=
          Set.encard_le_encard (sylow_diff_one_subset_pElementSet hq P)
    · have hnot_norm : ¬ (P : Subgroup G).Normal := hcase.resolve_left hcard_ne
      push Not at hcard_ne
      classical
      let _ := Fintype.ofFinite G
      let _ := Fintype.ofFinite (Sylow q G)
      have hnot_sub : ¬ Subsingleton (Sylow q G) := fun hsub ↦
        hnot_norm P.normal_of_subsingleton
      have : Nontrivial (Sylow q G) := not_subsingleton_iff_nontrivial.mp hnot_sub
      have h1lt_syl : 1 < Nat.card (Sylow q G) := Finite.one_lt_card
      have hmod : Nat.card (Sylow q G) % q = 1 % q := card_sylow_modEq_one q G
      have hsyl_ge : q + 1 ≤ Fintype.card (Sylow q G) := by
        rw [Nat.card_eq_fintype_card] at h1lt_syl hmod
        rcases hq23 with rfl | rfl <;> omega
      let f : Sylow q G → Finset G := fun Q ↦ (((Q : Subgroup G) : Set G) \ {1}).toFinset
      have hdisj : ((Finset.univ : Finset (Sylow q G)) : Set (Sylow q G)).PairwiseDisjoint f := by
        intro Q₁ _ Q₂ _ hne
        change Disjoint (f Q₁) (f Q₂)
        rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
        have hQ₁ : Nat.card Q₁ = q :=
          (Q₁.card_eq_multiplicity.trans P.card_eq_multiplicity.symm).trans hcard_ne
        exact disjoint_sylow_diff_one_of_card_prime hq hQ₁ hne
      have hf_card : ∀ Q : Sylow q G, (f Q).card = q - 1 := fun Q ↦ by
        have hQ : Nat.card Q = q :=
          (Q.card_eq_multiplicity.trans P.card_eq_multiplicity.symm).trans hcard_ne
        rw [← Set.ncard_eq_toFinset_card', ncard_subgroup_diff_one, hQ]
      let U : Finset G := Finset.univ.biUnion f
      have hU_sub : (U : Set G) ⊆ pElementSet G q := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_biUnion] at hx
        obtain ⟨Q, -, hxQ⟩ := hx
        exact sylow_diff_one_subset_pElementSet hq Q (Set.mem_toFinset.mp hxQ)
      have hU_card : 3 ≤ U.card := by
        rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun Q _ ↦ hf_card Q,
          Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rcases hq23 with rfl | rfl <;> nlinarith
      have hU_encard : (U : Set G).encard = (U.card : ℕ∞) := by
        rw [← (Set.toFinite (U : Set G)).cast_ncard_eq, Set.ncard_coe_finset]
      calc (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) := rfl
        _ ≤ (U.card : ℕ∞) := Nat.cast_le.mpr hU_card
        _ = (U : Set G).encard := hU_encard.symm
        _ ≤ (pElementSet G q).encard := Set.encard_le_encard hU_sub

/-- In a finite EPO-group `G`, for `q ∈ {2, 3}`, the existence of a nontrivial Sylow `q`-subgroup
`P` with `Nat.card P ≠ q` or `¬ (P : Subgroup G).Normal` is equivalent to the existence of a Sylow
`q`-subgroup `P` that is either noncyclic or not normal in `G`. -/
theorem sylow_nontrivial_and_card_ne_or_not_normal_iff_of_isEPO [Finite G] [IsEPO G] {q : ℕ}
    (hq23 : q = 2 ∨ q = 3) :
    (∃ P : Sylow q G, (P : Subgroup G) ≠ ⊥ ∧ (Nat.card P ≠ q ∨ ¬ (P : Subgroup G).Normal)) ↔
      (∃ P : Sylow q G, ¬ IsCyclic P ∨ ¬ (P : Subgroup G).Normal) := by
  have hq : q.Prime := by rcases hq23 with rfl | rfl <;> decide
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨fun ⟨P, hPbot, hcase⟩ ↦ ⟨P, hcase.imp (fun hcard_ne hcyc ↦ ?_) id⟩,
    fun ⟨P, hcase⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hord : orderOf (x : G) = Nat.card P := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hx, Subgroup.card_top]
    have h1lt : 1 < Nat.card P := (Subgroup.one_lt_card_iff_ne_bot _).mpr hPbot
    have hx1 : (x : G) ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; omega
    have hpr : (Nat.card P).Prime := hord ▸ IsEPO.prime_orderOf (x : G) hx1
    set k := (Nat.card G).factorization q
    have hk : Nat.card P = q ^ k := P.card_eq_multiplicity
    have hk0 : k ≠ 0 := fun hk0 ↦ by rw [hk0, pow_zero] at hk; omega
    have hdvd : q ∣ Nat.card P := hk ▸ dvd_pow_self q hk0
    exact hcard_ne (((Nat.dvd_prime hpr).mp hdvd).resolve_left hq.ne_one).symm
  · have hPbot : (P : Subgroup G) ≠ ⊥ := by
      intro hbot
      have hcard1 : Nat.card P = 1 := by rw [hbot, Subgroup.card_bot]
      have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp hcard1.le
      rcases hcase with hncyc | hnnorm
      · exact hncyc isCyclic_of_subsingleton
      · exact hnnorm (hbot ▸ inferInstance)
    refine ⟨P, hPbot, hcase.imp (fun hncyc hcardq ↦ ?_) id⟩
    exact hncyc (isCyclic_of_prime_card hcardq)

/-- In a finite EPO-group `G`, for `q ∈ {2, 3}`, `3 ≤ (Group.pElementSet G q).encard` holds if and
only if `G` possesses a Sylow `q`-subgroup `P` that is either noncyclic or not normal in `G`. -/
theorem three_le_encard_pElementSet_iff_of_isEPO [Finite G] [IsEPO G] {q : ℕ}
    (hq23 : q = 2 ∨ q = 3) :
    3 ≤ (pElementSet G q).encard ↔
      ∃ P : Sylow q G, ¬ IsCyclic P ∨ ¬ (P : Subgroup G).Normal :=
  (three_le_encard_pElementSet_iff_of_two_or_three hq23).trans
    (sylow_nontrivial_and_card_ne_or_not_normal_iff_of_isEPO hq23)

end PElementDecompositionAndSylow

end Group

/-! ### 4. Concrete Group Benchmarks and Graph Incomparability -/

namespace DihedralGroup

/-- For every odd prime `p` (`p ≠ 2`), the dihedral group `DihedralGroup p` of order `2p` is an
EPO-group (every nontrivial rotation has prime order `p` and every reflection has prime order
`2`). -/
theorem isEPO_of_odd_prime {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    Group.IsEPO (DihedralGroup p) := by
  have hodd' : Odd p := hp.odd_of_ne_two hodd
  refine ⟨fun g hg1 ↦ ?_⟩
  by_cases hg : g ∈ commutator (DihedralGroup p)
  · have hcard : Nat.card (commutator (DihedralGroup p)) = p :=
      natCard_commutator_of_odd hodd'
    have hdvd1 : orderOf g ∣ Nat.card (commutator (DihedralGroup p)) := by
      let gc : commutator (DihedralGroup p) := ⟨g, hg⟩
      rw [Subgroup.orderOf_coe gc]
      exact orderOf_dvd_natCard gc
    have hdvd : orderOf g ∣ p := hdvd1.trans hcard.dvd
    have hord : orderOf g = p :=
      ((Nat.dvd_prime hp).mp hdvd).resolve_left (mt orderOf_eq_one_iff.mp hg1)
    rw [hord]
    exact hp
  · rw [commutator_eq_dihedralRotations_of_odd hodd'] at hg
    rcases g with i | i
    · exact (hg (TauCeti.r_mem_dihedralRotations i)).elim
    · rw [orderOf_sr]
      exact Nat.prime_two

/-- `DihedralGroup 3` (of order `6`, isomorphic to `Sym 3`) is an EPO-group. -/
instance instIsEPOThree : Group.IsEPO (DihedralGroup 3) :=
  isEPO_of_odd_prime Nat.prime_three (by decide)

end DihedralGroup

namespace QuaternionGroup

/-- The quaternion group `QuaternionGroup 2` of order `8` is an EPPO-group. -/
instance instIsEPPOTwo : Group.IsEPPO (QuaternionGroup 2) :=
  Group.IsEPPO.of_isPGroup Nat.prime_two
    (IsPGroup.of_card (n := 3) (by rw [QuaternionGroup.nat_card]; decide))

/-- The quaternion group `QuaternionGroup 2` of order `8` is not an EPO-group, since `xa 0` has
composite order `4`. -/
theorem not_isEPO_two : ¬ Group.IsEPO (QuaternionGroup 2) := by
  intro h
  have hord : orderOf (xa (0 : ZMod 4) : QuaternionGroup 2) = 4 := by rw [orderOf_xa]
  have hne1 : (xa (0 : ZMod 4) : QuaternionGroup 2) ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hord; omega
  exact absurd (hord ▸ h.prime_orderOf (xa 0) hne1) (by decide)

end QuaternionGroup

namespace Group

section Benchmarks

private lemma zmod_six_isCyclic : IsCyclic (Multiplicative (ZMod 6)) :=
  isAddCyclic_additive_iff.mp inferInstance

/-- The cyclic group `Multiplicative (ZMod 6)` of order `6` is not an EPPO-group, since its
generator has non-prime-power order `6`. -/
theorem not_isEPPO_multiplicative_zmod_six :
    ¬ IsEPPO (Multiplicative (ZMod 6)) := by
  intro h
  let g : Multiplicative (ZMod 6) := Multiplicative.ofAdd (1 : ZMod 6)
  have hg1 : g ≠ 1 := fun h1 ↦ absurd (Multiplicative.ofAdd.injective h1) (by decide)
  have hord : orderOf g = 6 := ZMod.addOrderOf_one 6
  have hpp : IsPrimePow 6 := hord ▸ h.isPrimePow_orderOf g hg1
  obtain ⟨p, k, hp, hkpos, hpk⟩ := (isPrimePow_nat_iff 6).mp hpp
  have hp_dvd : p ∣ 6 := hpk ▸ dvd_pow_self p hkpos.ne'
  have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) hp_dvd
  have hk_le : k ≤ 3 := by
    by_contra! hgt
    have : 2 ^ 4 ≤ p ^ k := (Nat.pow_le_pow_left hp.two_le 4).trans
      (Nat.pow_le_pow_right hp.pos hgt)
    omega
  interval_cases p <;> interval_cases k <;>
    first | exact absurd hp (by decide) | omega

/-- In `Multiplicative (ZMod 6)`, `enhancedPowerGraph` is not a subgraph of `orderSupergraph`
(witnessed by the elements of coprime orders `3` and `2` in the cyclic group). -/
theorem not_enhancedPowerGraph_le_orderSupergraph_zmod_six :
    ¬ enhancedPowerGraph (Multiplicative (ZMod 6)) ≤
        orderSupergraph (Multiplicative (ZMod 6)) := by
  intro hle
  let u : Multiplicative (ZMod 6) := Multiplicative.ofAdd (2 : ZMod 6)
  let v : Multiplicative (ZMod 6) := Multiplicative.ofAdd (3 : ZMod 6)
  have huv : u ≠ v := fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)
  have henh : (enhancedPowerGraph (Multiplicative (ZMod 6))).Adj u v := by
    have : IsCyclic (Multiplicative (ZMod 6)) := zmod_six_isCyclic
    rw [enhancedPowerGraph_eq_top_of_isCyclic]; exact huv
  have hu_ord : orderOf u = 3 := by
    refine orderOf_eq_prime (p := 3) (hp := ⟨Nat.prime_three⟩) ?_
      (fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide))
    change Multiplicative.ofAdd ((3 : ℕ) • (2 : ZMod 6)) = Multiplicative.ofAdd 0; decide
  have hv_ord : orderOf v = 2 := by
    refine orderOf_eq_prime (p := 2) (hp := ⟨Nat.prime_two⟩) ?_
      (fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide))
    change Multiplicative.ofAdd ((2 : ℕ) • (3 : ZMod 6)) = Multiplicative.ofAdd 0; decide
  have hadj := orderSupergraph_adj_of_finite.mp (hle henh)
  rw [hu_ord, hv_ord] at hadj
  rcases hadj.2 with hdvd | hdvd <;> omega

/-- In `DihedralGroup 3`, `orderSupergraph` is not a subgraph of `enhancedPowerGraph` (witnessed by
two distinct reflections `sr 0` and `sr 1`, both of order `2`, which do not commute and hence cannot
lie in a common cyclic subgroup). -/
theorem not_orderSupergraph_le_enhancedPowerGraph_dihedral_three :
    ¬ orderSupergraph (DihedralGroup 3) ≤ enhancedPowerGraph (DihedralGroup 3) := by
  intro hle
  let u : DihedralGroup 3 := DihedralGroup.sr 0
  let v : DihedralGroup 3 := DihedralGroup.sr 1
  have huv : u ≠ v := fun h ↦ absurd (DihedralGroup.sr.inj h) (by decide)
  have hord : (orderSupergraph (DihedralGroup 3)).Adj u v := by
    rw [orderSupergraph_adj_of_finite, DihedralGroup.orderOf_sr, DihedralGroup.orderOf_sr]
    exact ⟨huv, Or.inl dvd_rfl⟩
  obtain ⟨_, z, hu, hv⟩ := enhancedPowerGraph_adj.mp (hle hord)
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hu
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hv
  have hcomm : u * v = v * u :=
    ha ▸ hb ▸ ((Commute.refl z).zpow_left a).zpow_right b
  change DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.sr 1 =
    DihedralGroup.sr 1 * DihedralGroup.sr 0 at hcomm
  rw [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr] at hcomm
  exact absurd (DihedralGroup.r.inj hcomm) (by decide)

end Benchmarks

end Group
