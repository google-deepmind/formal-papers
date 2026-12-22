module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-!
# Directed Power Graphs of Groups and Cameron's Theorem

This module defines the directed power graph `Group.directedPowerGraph G` of an arbitrary group
`G` on Mathlib's `Digraph` carrier, establishes its basic structural properties and functoriality
under group isomorphisms, and proves **Cameron's Theorem (2010)**: if two finite groups have
isomorphic undirected power graphs, then they have isomorphic directed power graphs.

## Main declarations

- `Group.directedPowerGraph`, `Group.directedPowerGraph_def`, `Group.directedPowerGraph_adj`,
  `Group.isLoopless_directedPowerGraph`, `Group.toSimpleGraphInclusive_directedPowerGraph`,
  `Group.directedPowerGraph_adj_iff_zpowers_le`, `Group.directedPowerGraph_adj_one`,
  `Group.not_directedPowerGraph_adj_one_left`.
- `MulEquiv.directedPowerGraphIso`, `MulEquiv.directedPowerGraphIso_def`,
  `MulEquiv.directedPowerGraphIso_apply`, `MulEquiv.directedPowerGraphIso_symm_apply`,
  `MulEquiv.directedPowerGraphIso_refl`, `MulEquiv.directedPowerGraphIso_symm`,
  `MulEquiv.directedPowerGraphIso_trans`.
- `Group.nonempty_directedPowerGraphIso_of_powerGraphIso`.
- `Group.directedPowerGraph_adj_zmod_four`, `Group.not_directedPowerGraph_adj_dihedral_four`.

## References

* Arthur Fernandes, Claudio Qureshi, Lucas Reis, Sávio Ribas, *On a class of combinatorial group
  invariants*, arXiv:2609.20516 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Group

section Basic

variable {G : Type*} [Group G]

variable (G) in
/-- The directed power graph of a group `G`: there is a directed arc from `u` to `v` if and only
if `u ≠ v` and `v ∈ Subgroup.zpowers u`. -/
def directedPowerGraph : Digraph G where
  Adj u v := u ≠ v ∧ v ∈ Subgroup.zpowers u

variable (G) in
/-- Definitional expansion of `Group.directedPowerGraph`. -/
lemma directedPowerGraph_def :
    directedPowerGraph G = ⟨fun u v ↦ u ≠ v ∧ v ∈ Subgroup.zpowers u⟩ := by rfl

/-- Adjacency characterization for `Group.directedPowerGraph`. -/
@[simp, grind =]
theorem directedPowerGraph_adj {u v : G} :
    (directedPowerGraph G).Adj u v ↔ u ≠ v ∧ v ∈ Subgroup.zpowers u := by rfl

variable (G) in
/-- The directed power graph of any group `G` is loopless. -/
theorem isLoopless_directedPowerGraph : (directedPowerGraph G).IsLoopless :=
  fun _ h ↦ h.1 rfl

variable (G) in
/-- The inclusive underlying simple graph of `Group.directedPowerGraph G` is
`Group.powerGraph G`. -/
theorem toSimpleGraphInclusive_directedPowerGraph :
    (directedPowerGraph G).toSimpleGraphInclusive = powerGraph G := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, directedPowerGraph_adj,
    powerGraph_adj]
  exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, h'.elim (fun a ↦ .inr a.2) (fun a ↦ .inl a.2)⟩,
    fun ⟨h, h'⟩ ↦ ⟨h, h'.elim (fun a ↦ .inr ⟨h.symm, a⟩) (fun a ↦ .inl ⟨h, a⟩)⟩⟩

/-- Adjacency in `Group.directedPowerGraph G` is equivalent to distinctness together with cyclic
subgroup containment `Subgroup.zpowers v ≤ Subgroup.zpowers u`. -/
theorem directedPowerGraph_adj_iff_zpowers_le {u v : G} :
    (directedPowerGraph G).Adj u v ↔ u ≠ v ∧ Subgroup.zpowers v ≤ Subgroup.zpowers u := by
  simp [directedPowerGraph_adj, Subgroup.zpowers_le]

/-- In `Group.directedPowerGraph G`, there is a directed arc from `u` to `1` if and only if
`u ≠ 1`. -/
theorem directedPowerGraph_adj_one {u : G} : (directedPowerGraph G).Adj u 1 ↔ u ≠ 1 := by simp

/-- In `Group.directedPowerGraph G`, no directed arc leaves the identity element `1`. -/
theorem not_directedPowerGraph_adj_one_left {u : G} : ¬ (directedPowerGraph G).Adj 1 u := by
  rintro ⟨hne, hmem⟩
  exact hne (Subgroup.mem_bot.mp (Subgroup.zpowers_one_eq_bot (G := G) ▸ hmem)).symm

end Basic

end Group

namespace MulEquiv

section DirectedPowerGraphIso

variable {G H K : Type*} [Group G] [Group H] [Group K]

private lemma mem_zpowers_map_iff (e : G ≃* H) {x y : G} :
    e x ∈ Subgroup.zpowers (e y) ↔ x ∈ Subgroup.zpowers y := by
  simp only [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by simpa [map_zpow] using hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [← map_zpow, hk]⟩⟩

/-- A group isomorphism `e : G ≃* H` induces a digraph isomorphism between
`Group.directedPowerGraph G` and `Group.directedPowerGraph H`. -/
def directedPowerGraphIso (e : G ≃* H) :
    (Group.directedPowerGraph G).Iso (Group.directedPowerGraph H) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v; simp [Group.directedPowerGraph_adj, e.injective.eq_iff, mem_zpowers_map_iff]

/-- Definitional expansion of `MulEquiv.directedPowerGraphIso`. -/
lemma directedPowerGraphIso_def (e : G ≃* H) : (e.directedPowerGraphIso : G → H) = e := by rfl

/-- Evaluation of `MulEquiv.directedPowerGraphIso` at an element `x : G`. -/
@[simp, grind =]
theorem directedPowerGraphIso_apply (e : G ≃* H) (x : G) :
    e.directedPowerGraphIso x = e x := by rfl

/-- Evaluation of the inverse of `MulEquiv.directedPowerGraphIso` at an element `y : H`. -/
@[simp, grind =]
theorem directedPowerGraphIso_symm_apply (e : G ≃* H) (y : H) :
    e.directedPowerGraphIso.symm y = e.symm y := by rfl

/-- `MulEquiv.directedPowerGraphIso` sends the identity group isomorphism to the identity digraph
isomorphism. -/
@[simp]
theorem directedPowerGraphIso_refl :
    (MulEquiv.refl G).directedPowerGraphIso = RelIso.refl _ := by rfl

/-- `MulEquiv.directedPowerGraphIso` commutes with taking inverses. -/
@[simp]
theorem directedPowerGraphIso_symm (e : G ≃* H) :
    e.symm.directedPowerGraphIso = e.directedPowerGraphIso.symm := by rfl

/-- `MulEquiv.directedPowerGraphIso` commutes with composition. -/
@[simp]
theorem directedPowerGraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).directedPowerGraphIso =
      e₁.directedPowerGraphIso.trans e₂.directedPowerGraphIso := by rfl

end DirectedPowerGraphIso

end MulEquiv

namespace Group

/-! ### Cameron's Theorem (2010) -/

section Cameron

variable {G H : Type*} [Group G] [Group H]

/-! #### Arithmetic and cyclic-subgroup helpers -/

private lemma orderOf_dvd_of_mem_zpowers {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]; exact orderOf_pow_dvd k.natAbs

private lemma zpowers_eq_of_le_of_orderOf_le [Finite G] {u v : G}
    (hle : Subgroup.zpowers u ≤ Subgroup.zpowers v) (hord : orderOf v ≤ orderOf u) :
    Subgroup.zpowers u = Subgroup.zpowers v :=
  SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle
    (by simpa [Nat.card_eq_fintype_card, Nat.card_zpowers] using hord))

private lemma orderOf_lt_of_mem_of_not_mem [Finite G] {x y : G}
    (hxy : x ∈ Subgroup.zpowers y) (hyx : y ∉ Subgroup.zpowers x) : orderOf x < orderOf y :=
  lt_of_le_of_ne (Nat.le_of_dvd (orderOf_pos y) (orderOf_dvd_of_mem_zpowers hxy)) fun h ↦
    hyx ((zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr hxy) h.ge) ▸
      Subgroup.mem_zpowers y)

private lemma prime_eq_of_dvd_prime_pow {p q n : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hdvd : q ∣ p ^ n) : q = p :=
  (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)

private lemma exists_prime_ne_dvd_of_not_pow {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnot : ¬ ∃ n : ℕ, m = p ^ n) : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ m := by
  have hne1 : m / p ^ m.factorization p ≠ 1 := fun h1 ↦ hnot ⟨m.factorization p, by
    simpa [h1] using (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm⟩
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
  exact ⟨q, hq, fun h ↦ Nat.not_dvd_ordCompl hp hm.ne' (h ▸ hqdvd),
    hqdvd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p))⟩

private lemma mem_zpowers_of_orderOf_dvd_zpowers [Finite G] {y u v : G}
    (hu : u ∈ Subgroup.zpowers y) (hv : v ∈ Subgroup.zpowers y)
    (hdvd : orderOf u ∣ orderOf v) : u ∈ Subgroup.zpowers v := by
  classical
  have : Fintype (Subgroup.zpowers y) := Fintype.ofFinite _
  let u' : Subgroup.zpowers y := ⟨u, hu⟩; let v' : Subgroup.zpowers y := ⟨v, hv⟩
  let S := Finset.univ.filter (fun a : Subgroup.zpowers y ↦ a ^ orderOf v' = 1)
  have hsub : (Subgroup.zpowers v' : Set (Subgroup.zpowers y)).toFinset ⊆ S := fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, orderOf_dvd_iff_pow_eq_one.mp
      (orderOf_dvd_of_mem_zpowers (Set.mem_toFinset.mp ha))⟩
  have hcard : S.card ≤ (Subgroup.zpowers v' : Set (Subgroup.zpowers y)).toFinset.card :=
    (IsCyclic.card_pow_eq_one_le (orderOf_pos v')).trans (by
      rw [← Nat.card_zpowers v', Nat.card_eq_fintype_card, Set.toFinset_card]
      exact (Fintype.card_congr (Equiv.refl _)).le)
  have hu' : u' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u',
    orderOf_dvd_iff_pow_eq_one.mp (by simpa [u', v', Subgroup.orderOf_coe] using hdvd)⟩
  rw [← Finset.eq_of_subset_of_card_le hsub hcard, Set.mem_toFinset, SetLike.mem_coe,
    Subgroup.mem_zpowers_iff] at hu'
  obtain ⟨k, hk⟩ := hu'; exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩

private lemma exists_mem_zpowers_orderOf_eq [Finite G] {y : G} {d : ℕ}
    (hd : d ∣ orderOf y) : ∃ z ∈ Subgroup.zpowers y, orderOf z = d := by
  have hypos := orderOf_pos y; have hdpos := Nat.pos_of_dvd_of_pos hd hypos
  refine ⟨y ^ (orderOf y / d), Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _, ?_⟩
  rw [orderOf_pow' y (Nat.div_ne_zero_iff.mpr ⟨hdpos.ne', Nat.le_of_dvd hypos hd⟩),
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd hypos.ne']

private lemma ncard_zpowers_orderOf_eq [Finite G] (y : G) {d : ℕ} (hd : d ∣ orderOf y) :
    ({u : G | u ∈ Subgroup.zpowers y ∧ orderOf u = d}).ncard = d.totient := by
  classical
  have : Fintype (Subgroup.zpowers y) := Fintype.ofFinite _
  have hcard : Fintype.card (Subgroup.zpowers y) = orderOf y := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
  rw [← IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers y) (hcard.symm ▸ hd)]
  have heq : {u : G | u ∈ Subgroup.zpowers y ∧ orderOf u = d} =
      Subtype.val '' ({a : Subgroup.zpowers y | orderOf a = d} : Set (Subgroup.zpowers y)) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨hu, h⟩ ↦ ⟨⟨u, hu⟩, by simpa [Subgroup.orderOf_coe] using h, rfl⟩,
      fun ⟨⟨_, hu⟩, h, h'⟩ ↦ h' ▸ ⟨hu, by simpa [Subgroup.orderOf_coe] using h⟩⟩
  rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  congr 1; ext a; simp

private lemma ncard_zpowers_orderOf_dvd [Finite G] (y : G) {d : ℕ} (hd : d ∣ orderOf y) :
    ({u : G | u ∈ Subgroup.zpowers y ∧ orderOf u ∣ d}).ncard = d := by
  obtain ⟨w, hw, hword⟩ := exists_mem_zpowers_orderOf_eq hd
  have heq : {u : G | u ∈ Subgroup.zpowers y ∧ orderOf u ∣ d} = (Subgroup.zpowers w : Set G) := by
    ext u; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    exact ⟨fun ⟨hu, h⟩ ↦ mem_zpowers_of_orderOf_dvd_zpowers hu hw (hword.symm ▸ h),
      fun hu ↦ ⟨Subgroup.zpowers_le.mpr hw hu, hword ▸ orderOf_dvd_of_mem_zpowers hu⟩⟩
  rw [heq, ← Nat.card_coe_set_eq]; change Nat.card (Subgroup.zpowers w) = d
  rw [Nat.card_zpowers, hword]

private lemma totient_le_of_dvd {k m : ℕ} (hm : 0 < m) (hdvd : k ∣ m) :
    k.totient ≤ m.totient :=
  Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hdvd)

private lemma totient_lt_of_dvd_of_lt {k m : ℕ} (hk : 0 < k) (hdvd : k ∣ m) (hlt : k < m)
    (hnot : ¬ (Odd k ∧ m = 2 * k)) : k.totient < m.totient := by
  have hm := lt_trans hk hlt; have hmul := Nat.mul_div_cancel' hdvd
  have hqgt : 1 < m / k := by
    by_contra h; push Not at h; have := hmul ▸ Nat.mul_le_mul_left k h; omega
  have hpos := Nat.totient_pos.mpr hk
  by_cases hq2 : ∃ q : ℕ, q.Prime ∧ q ∣ m / k ∧ (q ≠ 2 ∨ q ∣ k)
  · obtain ⟨q, hq, hqdvd, hcase⟩ := hq2
    refine lt_of_lt_of_le ?_ (totient_le_of_dvd hm (hmul ▸ Nat.mul_dvd_mul_left k hqdvd))
    by_cases hqk : q ∣ k
    · rw [mul_comm, Nat.totient_mul_of_dvd hqk]; have := hq.one_lt; nlinarith
    · have : 2 ≤ q - 1 := by have := hq.two_le; have := hcase.resolve_right hqk; omega
      rw [Nat.totient_mul (hq.coprime_iff_not_dvd.mpr hqk).symm, Nat.totient_prime hq]; nlinarith
  · push Not at hq2
    obtain ⟨q₀, hq₀, hq₀d⟩ := Nat.exists_prime_and_dvd (by omega : m / k ≠ 1)
    have h2dvd : 2 ∣ m / k := (hq2 q₀ hq₀ hq₀d).1 ▸ hq₀d
    have h2ndvd : ¬ 2 ∣ k := (hq2 q₀ hq₀ hq₀d).1 ▸ (hq2 q₀ hq₀ hq₀d).2
    have hne2 : m / k ≠ 2 := fun h2 ↦ hnot ⟨Nat.odd_iff.mpr (by omega), by rw [← hmul, h2]; ring⟩
    obtain ⟨q₁, hq₁, hq₁d⟩ := Nat.exists_prime_and_dvd (by
      have := Nat.mul_div_cancel' h2dvd; omega : (m / k) / 2 ≠ 1)
    have h4dvd : 4 ∣ m / k := by
      obtain ⟨c, hc⟩ := ((hq2 q₁ hq₁ (hq₁d.trans (Nat.div_dvd_of_dvd h2dvd))).1) ▸ hq₁d
      have := Nat.mul_div_cancel' h2dvd; exact ⟨c, by omega⟩
    have hcop : Nat.Coprime k 4 := by
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using
        ((Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).symm).pow_right 2
    refine lt_of_lt_of_le ?_ (totient_le_of_dvd hm (hmul ▸ Nat.mul_dvd_mul_left k h4dvd))
    rw [Nat.totient_mul hcop, show (4 : ℕ).totient = 2 by decide]; omega

private lemma eq_two_of_totient_eq_one {n : ℕ} (hn : 2 ≤ n) (htot : n.totient = 1) : n = 2 := by
  by_contra hne; obtain ⟨k, hk⟩ := htot ▸ Nat.totient_even (by omega : 2 < n); omega

private lemma mem_zpowers_iff_of_orderOf_eq_two {x u : G} (hx : orderOf x = 2) :
    u ∈ Subgroup.zpowers x ↔ u = 1 ∨ u = x := by
  refine ⟨fun hu ↦ ?_, fun h ↦ h.elim (· ▸ one_mem _) (· ▸ Subgroup.mem_zpowers x)⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  rw [← zpow_mod_orderOf x k, hx]
  have := Int.emod_nonneg k (by norm_num : (2 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 2)
  rcases (by omega : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1) with h | h
  · exact .inl (by rw [show k % ((2 : ℕ) : ℤ) = 0 from h, zpow_zero])
  · exact .inr (by rw [show k % ((2 : ℕ) : ℤ) = 1 from h, zpow_one])

private lemma prime_dvd_orderOf_of_isPGroup {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    {g : G} (hg : g ≠ 1) : p ∣ orderOf g := by
  obtain ⟨k, hk⟩ := hP g
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd fun h1 ↦ hg (orderOf_eq_one_iff.mp h1)
  exact prime_eq_of_dvd_prime_pow hr hp (hrdvd.trans (orderOf_dvd_iff_pow_eq_one.mpr hk)) ▸ hrdvd

private lemma mulEquiv_of_isCyclic_of_natCard_eq [IsCyclic G] [IsCyclic H]
    (hcard : Nat.card G = Nat.card H) : Nonempty (G ≃* H) := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  obtain ⟨h, hh⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic H›
  have hg' : ∀ x : G, x ∈ Subgroup.zpowers g := fun x ↦ hg.symm ▸ Subgroup.mem_top x
  have hh' : ∀ y : H, y ∈ Subgroup.zpowers h := fun y ↦ hh.symm ▸ Subgroup.mem_top y
  exact ⟨mulEquivOfOrderOfEq hg' hh' (by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg',
      orderOf_eq_card_of_forall_mem_zpowers hh', hcard])⟩

/-! #### Universal vertices and closed-twin classes -/

variable (G) in
private def closedNhd (x : G) : Set G :=
  {y : G | y = x ∨ (powerGraph G).Adj x y}

private lemma mem_closedNhd_iff {x y : G} :
    y ∈ closedNhd G x ↔ x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x := by
  simp only [closedNhd, Set.mem_ofPred_eq, powerGraph_adj]
  refine ⟨fun h ↦ h.elim (· ▸ .inl (Subgroup.mem_zpowers _)) And.right, fun h ↦ ?_⟩
  by_cases hyx : y = x
  · exact .inl hyx
  · exact .inr ⟨Ne.symm hyx, h⟩

private lemma closedNhd_eq_of_zpowers_eq {x y : G}
    (h : Subgroup.zpowers x = Subgroup.zpowers y) : closedNhd G x = closedNhd G y := by
  ext w; simp only [mem_closedNhd_iff, ← Subgroup.zpowers_le, h]

variable (G) in
private def univVerts : Set G := {x : G | closedNhd G x = Set.univ}

private lemma mem_univVerts_iff {x : G} :
    x ∈ univVerts G ↔ ∀ y : G, x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x := by
  simp only [univVerts, Set.mem_ofPred_eq, Set.eq_univ_iff_forall, mem_closedNhd_iff]

private lemma one_mem_univVerts : (1 : G) ∈ univVerts G :=
  mem_univVerts_iff.mpr fun _ ↦ .inl (one_mem _)

private lemma univVerts_eq_univ_iff : univVerts G = Set.univ ↔ powerGraph G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u v; simp only [SimpleGraph.top_adj]
    exact ⟨And.left, fun huv ↦
      ((h ▸ Set.mem_univ u : u ∈ univVerts G) ▸ Set.mem_univ v : v ∈ closedNhd G u).resolve_left
        huv.symm⟩
  · ext u; simp only [Set.mem_univ, iff_true, univVerts, Set.mem_ofPred_eq, Set.eq_univ_iff_forall,
      closedNhd]
    intro v; exact (eq_or_ne v u).imp_right fun hvu ↦ h ▸ hvu.symm

private lemma image_closedNhd (φ : powerGraph G ≃g powerGraph H) (x : G) :
    φ '' closedNhd G x = closedNhd H (φ x) := by
  ext y; simp only [Set.mem_image, closedNhd, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, hwy⟩ ↦ hwy ▸ hw.elim (fun h ↦ .inl (congrArg φ h))
      (fun h ↦ .inr (φ.map_rel_iff.mpr h)),
    fun hy ↦ hy.elim (fun h ↦ ⟨x, .inl rfl, h.symm⟩) fun hadj ↦ ⟨φ.symm y,
      .inr (by rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hadj), φ.apply_symm_apply y⟩⟩

private lemma image_univVerts (φ : powerGraph G ≃g powerGraph H) :
    φ '' univVerts G = univVerts H := by
  ext y; simp only [Set.mem_image, univVerts, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by
      rw [← image_closedNhd φ x, hx, Set.image_univ_of_surjective φ.surjective],
    fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩
  have h1 := image_closedNhd φ (φ.symm y); rw [φ.apply_symm_apply, hy] at h1
  ext w; simp only [Set.mem_univ, iff_true]
  obtain ⟨u, hu, huw⟩ := (show φ w ∈ φ '' closedNhd G (φ.symm y) by rw [h1]; trivial)
  exact φ.injective huw ▸ hu

private lemma not_mem_univVerts_map (φ : powerGraph G ≃g powerGraph H) {x : G}
    (hx : x ∉ univVerts G) : φ x ∉ univVerts H := fun h ↦ by
  rw [← image_univVerts φ] at h; obtain ⟨u, hu, hux⟩ := h; exact hx (φ.injective hux ▸ hu)

variable (G) in
private def twinClass (x : G) : Set G :=
  {y : G | closedNhd G y = closedNhd G x}

private lemma self_mem_twinClass (x : G) : x ∈ twinClass G x := rfl

private lemma twinClass_eq_of_mem {x y : G} (h : y ∈ twinClass G x) :
    twinClass G y = twinClass G x := by
  change closedNhd G y = closedNhd G x at h; ext w; simp only [twinClass, Set.mem_ofPred_eq, h]

private lemma twinClass_eq_iff {x y : G} :
    twinClass G x = twinClass G y ↔ closedNhd G x = closedNhd G y :=
  ⟨fun h ↦ (h ▸ self_mem_twinClass x : x ∈ twinClass G y), twinClass_eq_of_mem⟩

private lemma image_twinClass (φ : powerGraph G ≃g powerGraph H) (x : G) :
    φ '' twinClass G x = twinClass H (φ x) := by
  ext y; simp only [Set.mem_image, twinClass, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, hwy⟩ ↦ hwy ▸ by rw [← image_closedNhd φ w, ← image_closedNhd φ x, hw],
    fun hy ↦ ⟨φ.symm y, Set.image_injective.mpr φ.injective
      (by rw [image_closedNhd, φ.apply_symm_apply, hy, image_closedNhd]), φ.apply_symm_apply y⟩⟩

private lemma twinClass_eq_univVerts_iff {x : G} :
    twinClass G x = univVerts G ↔ x ∈ univVerts G :=
  ⟨fun h ↦ h ▸ self_mem_twinClass x, fun hx ↦ by
    change closedNhd G x = Set.univ at hx; ext y; simp only [twinClass, univVerts,
      Set.mem_ofPred_eq, hx]⟩

private lemma not_mem_univVerts_of_mem_twinClass {x y : G} (hx : x ∉ univVerts G)
    (hy : y ∈ twinClass G x) : y ∉ univVerts G := fun hyu ↦
  hx (by rw [univVerts, Set.mem_ofPred_eq, ← hy]; exact hyu)

private lemma isPrimePow_of_closedNhd_eq_of_lt [Finite G] {x y : G} (hx1 : x ≠ 1)
    (hlt : Subgroup.zpowers x < Subgroup.zpowers y) (htwin : closedNhd G x = closedNhd G y) :
    IsPrimePow (orderOf y) := by
  by_contra hnp
  have hdvd := orderOf_dvd_of_mem_zpowers (hlt.le (Subgroup.mem_zpowers x))
  have hord_lt : orderOf x < orderOf y := lt_of_le_of_ne (Nat.le_of_dvd (orderOf_pos y) hdvd)
    fun h ↦ hlt.ne (zpowers_eq_of_le_of_orderOf_le hlt.le h.ge)
  have hex_r : ∃ r : ℕ, r.Prime ∧ (orderOf x).factorization r < (orderOf y).factorization r := by
    by_contra hall; push Not at hall; apply hord_lt.ne
    refine Nat.eq_of_factorization_eq (orderOf_pos x).ne' (orderOf_pos y).ne' fun r ↦ ?_
    have hle := (Nat.factorization_le_iff_dvd (orderOf_pos x).ne' (orderOf_pos y).ne').mpr hdvd r
    by_cases hr : r.Prime
    · exact le_antisymm hle (hall r hr)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  obtain ⟨r, hr, hrlt⟩ := hex_r; set a := (orderOf y).factorization r
  obtain ⟨z, hzmem, hzord⟩ := exists_mem_zpowers_orderOf_eq (Nat.ordProj_dvd (orderOf y) r)
  have hxz : x ∈ Subgroup.zpowers z := by
    rcases mem_closedNhd_iff.mp (htwin.symm ▸ mem_closedNhd_iff.mpr (.inr hzmem)) with h | h
    · exact h
    · have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero a hr.ne_zero) (orderOf_pos x).ne').mpr
        (hzord ▸ orderOf_dvd_of_mem_zpowers h) r
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hr.factorization_self,
        mul_one] at hle; omega
  have hxdvd_ra : orderOf x ∣ r ^ a := hzord ▸ orderOf_dvd_of_mem_zpowers hxz
  have hrdvd_x : r ∣ orderOf x := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1)
    exact prime_eq_of_dvd_prime_pow hp hr (hpdvd.trans hxdvd_ra) ▸ hpdvd
  obtain ⟨q, hq, hqne, hqdvd_y⟩ := exists_prime_ne_dvd_of_not_pow (orderOf_pos y) hr fun ⟨n, hn⟩ ↦
    hnp ((isPrimePow_nat_iff _).mpr ⟨r, n, hr, by
      by_contra h0; rw [show n = 0 by omega, pow_zero] at hn
      have : orderOf x < 1 := hn ▸ hord_lt; have := orderOf_pos x; omega, hn.symm⟩)
  obtain ⟨w, hwmem, hword⟩ := exists_mem_zpowers_orderOf_eq hqdvd_y
  rcases mem_closedNhd_iff.mp (htwin.symm ▸ mem_closedNhd_iff.mpr (.inr hwmem)) with hxw | hwx
  · exact hqne ((Nat.prime_dvd_prime_iff_eq hr hq).mp
      (hrdvd_x.trans (hword ▸ orderOf_dvd_of_mem_zpowers hxw))).symm
  · exact hqne (prime_eq_of_dvd_prime_pow hq hr
      ((hword ▸ orderOf_dvd_of_mem_zpowers hwx).trans hxdvd_ra))

/-! #### Classification of universal vertices when `powerGraph G ≠ ⊤` -/

private lemma three_le_ncard_univVerts_of_isCyclic [Finite G] [IsCyclic G]
    (hne : univVerts G ≠ Set.univ) : 3 ≤ (univVerts G).ncard := by
  have hntop : powerGraph G ≠ ⊤ := fun h ↦ hne (univVerts_eq_univ_iff.mpr h)
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun h ↦
    hntop (powerGraph_eq_top_iff.mpr ⟨‹IsCyclic G›, .inl h⟩)
  have hnot_pp : ¬ IsPrimePow (Nat.card G) := fun h ↦
    hntop (powerGraph_eq_top_iff.mpr ⟨‹IsCyclic G›, .inr h⟩)
  have hcard_gt2 : 2 < Nat.card G := by
    have : 1 < Nat.card G := Finite.one_lt_card
    by_contra h; exact hnot_pp ((show Nat.card G = 2 by omega) ▸ Nat.prime_two.isPrimePow)
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  have hordg : orderOf g = Nat.card G :=
    orderOf_eq_card_of_forall_mem_zpowers fun x ↦ hg.symm ▸ Subgroup.mem_top x
  have hg1 : g ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hordg; omega
  have hgginv : g ≠ g⁻¹ := fun h ↦ by
    have hsq : g ^ 2 = 1 := by rw [sq]; exact eq_inv_iff_mul_eq_one.mp h
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_iff_pow_eq_one.mpr hsq); omega
  have hsub : ({1, g, g⁻¹} : Set G) ⊆ univVerts G := by
    rintro u (rfl | rfl | rfl)
    · exact one_mem_univVerts
    · exact mem_univVerts_iff.mpr fun y ↦ .inr (hg.symm ▸ Subgroup.mem_top y)
    · exact mem_univVerts_iff.mpr fun y ↦
        .inr (by rw [Subgroup.zpowers_inv, hg]; exact Subgroup.mem_top y)
  have hcard3 : ({1, g, g⁻¹} : Set G).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hg1.symm, (inv_ne_one.mpr hg1).symm]),
      Set.ncard_insert_of_notMem (by simp [hgginv]), Set.ncard_singleton]
  exact hcard3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma isPGroup_of_not_isCyclic_of_univVerts_ne_one [Finite G] (hnc : ¬ IsCyclic G)
    {x : G} (hx : x ∈ univVerts G) (hx1 : x ≠ 1) : ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  obtain ⟨p, hp, hpdvd_x⟩ := Nat.exists_prime_and_dvd fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1)
  refine ⟨p, hp, ?_⟩; have : Fact p.Prime := ⟨hp⟩; rw [IsPGroup.iff_card]; by_contra hnotpow
  obtain ⟨q, hq, hqp, hqdvd_G⟩ := exists_prime_ne_dvd_of_not_pow Nat.card_pos hp hnotpow
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨y, hyord⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqdvd_G
  have hqdvd_x : q ∣ orderOf x := by
    rcases mem_univVerts_iff.mp hx y with hxy | hyx
    · exact (hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp
        (hpdvd_x.trans (hyord ▸ orderOf_dvd_of_mem_zpowers hxy))).symm).elim
    · exact hyord ▸ orderOf_dvd_of_mem_zpowers hyx
  have hcard_dvd_x : Nat.card G ∣ orderOf x := by
    rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' (orderOf_pos x).ne']
    intro r; by_cases hr : r.Prime
    · have : Fact r.Prime := ⟨hr⟩; obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow r G))
      have hP_le : (P : Subgroup G) ≤ Subgroup.zpowers x := fun u hu ↦ by
        by_contra hux
        have hxP : x ∈ (P : Subgroup G) :=
          Subgroup.zpowers_le.mpr hu ((mem_univVerts_iff.mp hx u).resolve_right hux)
        have hx_dvd_P : orderOf x ∣ r ^ (Nat.card G).factorization r := by
          rw [← P.card_eq_multiplicity]
          exact (Subgroup.orderOf_coe (⟨x, hxP⟩ : (P : Subgroup G))).symm ▸ orderOf_dvd_natCard _
        by_cases hpr : p = r
        · exact hqp ((prime_eq_of_dvd_prime_pow hq hr (hqdvd_x.trans hx_dvd_P)).trans hpr.symm)
        · exact hpr (prime_eq_of_dvd_prime_pow hp hr (hpdvd_x.trans hx_dvd_P))
      have hPcard_dvd := Subgroup.card_dvd_of_le hP_le
      rw [P.card_eq_multiplicity, Nat.card_zpowers] at hPcard_dvd
      simpa [Nat.factorization_pow, hr.factorization_self] using (Nat.factorization_le_iff_dvd
        (pow_ne_zero _ hr.ne_zero) (orderOf_pos x).ne').mpr hPcard_dvd r
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  have hord_eq : orderOf x = Nat.card G := Nat.dvd_antisymm (orderOf_dvd_natCard x) hcard_dvd_x
  apply hnc; rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨x, SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _)
    (Set.subset_univ _) ?_)⟩
  have : Nat.card (Subgroup.zpowers x) = Nat.card (⊤ : Subgroup G) := by
    rw [Nat.card_zpowers, hord_eq, Subgroup.card_top]
  simpa [Nat.card_eq_fintype_card] using this.ge

private lemma pow_mul_eq_of_comm_central {u v c : G} (hvu : v * u = c * u * v)
    (hcv : c * v = v * c) (n : ℕ) : v ^ n * u = c ^ n * u * v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm : v * c ^ n = c ^ n * v := ((show Commute c v from hcv).pow_left n).eq.symm
    calc v ^ (n + 1) * u = c ^ n * (v * u) * v ^ n := by
          rw [pow_succ', mul_assoc, ih]; simp only [← mul_assoc, hcomm]
      _ = c ^ (n + 1) * u * v ^ (n + 1) := by rw [hvu, pow_succ, pow_succ']; simp only [mul_assoc]

private lemma mul_pow_eq_of_comm_central {u v c : G} (hvu : v * u = c * u * v)
    (hcu : c * u = u * c) (hcv : c * v = v * c) (n : ℕ) :
    (u * v) ^ n = u ^ n * v ^ n * c ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcu' : Commute c u := hcu; have hcv' : Commute c v := hcv
    have hch : n + n.choose 2 = (n + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc (u * v) ^ (n + 1) = u ^ n * v ^ n * (c ^ n.choose 2 * u) * v := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = u ^ n * (v ^ n * u) * (c ^ n.choose 2 * v) := by
          rw [(hcu'.pow_left _).eq]; simp only [mul_assoc]
      _ = (u ^ n * c ^ n) * u * (v ^ n * v) * c ^ n.choose 2 := by
          rw [pow_mul_eq_of_comm_central hvu hcv n, (hcv'.pow_left _).eq]; simp only [mul_assoc]
      _ = (c ^ n * u ^ (n + 1)) * v ^ (n + 1) * c ^ n.choose 2 := by
          rw [(hcu'.pow_left n |>.pow_right n).eq.symm, mul_assoc (c ^ n), ← pow_succ, ← pow_succ]
      _ = u ^ (n + 1) * (c ^ n * v ^ (n + 1)) * c ^ n.choose 2 := by
          rw [(hcu'.pow_left n |>.pow_right (n + 1)).eq]; simp only [mul_assoc]
      _ = u ^ (n + 1) * v ^ (n + 1) * c ^ (n + 1).choose 2 := by
          rw [(hcv'.pow_left n |>.pow_right (n + 1)).eq]; simp only [mul_assoc, ← pow_add, hch]

private lemma univVerts_eq_singleton_or_pair_of_not_isCyclic [Finite G] (hnc : ¬ IsCyclic G) :
    univVerts G = {1} ∨
      ∃ z : G, orderOf z = 2 ∧ univVerts G = {1, z} ∧
        ∀ y : G, y ≠ 1 → z ∈ Subgroup.zpowers y := by
  classical
  by_cases h1 : univVerts G = {1}
  · exact .inl h1
  · right
    obtain ⟨u₀, hu₀, hu₀1⟩ : ∃ u ∈ univVerts G, u ≠ 1 := by
      by_contra hall; push Not at hall
      exact h1 (Set.ext fun u ↦ ⟨hall u, (· ▸ one_mem_univVerts)⟩)
    obtain ⟨p, hp, hP⟩ := isPGroup_of_not_isCyclic_of_univVerts_ne_one hnc hu₀ hu₀1
    have : Fact p.Prime := ⟨hp⟩; have hSfin : (univVerts G).Finite := Set.toFinite _
    obtain ⟨x, hxmem, hxmax⟩ := Finset.exists_max_image hSfin.toFinset (orderOf (G := G))
      ⟨1, hSfin.mem_toFinset.mpr one_mem_univVerts⟩
    have hx : x ∈ univVerts G := hSfin.mem_toFinset.mp hxmem
    have hx1 : x ≠ 1 := fun h ↦ by
      have hle := hxmax u₀ (hSfin.mem_toFinset.mpr hu₀); rw [h, orderOf_one] at hle
      have := orderOf_pos u₀; exact hu₀1 (orderOf_eq_one_iff.mp (by omega))
    have hp_dvd_x := prime_dvd_orderOf_of_isPGroup hp hP hx1
    have hxcenter : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦
      (mem_univVerts_iff.mp hx g).elim
        (fun h ↦ let ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
          hk ▸ (Commute.zpow_right (Commute.refl g) k).eq)
        (fun h ↦ let ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
          hk ▸ (Commute.zpow_left (Commute.refl x) k).eq)
    let N : Subgroup G := Subgroup.zpowers x
    have hNleZ : N ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hxcenter
    have : N.Normal := Subgroup.normal_of_le_center hNleZ
    let Q := G ⧸ N; let π : G →* Q := QuotientGroup.mk' N
    have hkerπ : ∀ g : G, π g = 1 ↔ g ∈ N := QuotientGroup.eq_one_iff
    have : Nontrivial Q := nontrivial_iff.mpr (by
      obtain ⟨g, hg⟩ : ∃ g : G, g ∉ N := by
        by_contra hall; push Not at hall
        exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, (Subgroup.eq_top_iff' N).mpr hall⟩)
      exact ⟨π g, 1, fun h ↦ hg ((hkerπ g).mp h)⟩)
    have hQP : IsPGroup p Q := hP.to_quotient N
    have : Nontrivial (Subgroup.center Q) := hQP.center_nontrivial
    have hZcard : p ∣ Nat.card (Subgroup.center Q) := by
      obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp (hQP.to_subgroup (Subgroup.center Q))
      have : 1 < Nat.card (Subgroup.center Q) := Finite.one_lt_card
      exact hk ▸ dvd_pow_self p (by rintro rfl; rw [pow_zero] at hk; omega)
    obtain ⟨abar_sub, habar_ord_sub⟩ :=
      exists_prime_orderOf_dvd_card' (G := Subgroup.center Q) p hZcard
    let abar : Q := abar_sub.val
    have habar_ord : orderOf abar = p := (Subgroup.orderOf_coe abar_sub).trans habar_ord_sub
    have hex_bbar : ∃ bbar : Q, orderOf bbar = p ∧ bbar ∉ Subgroup.zpowers abar := by
      by_contra huniq; push Not at huniq
      obtain ⟨y0, hy0⟩ := QuotientGroup.mk'_surjective N abar
      have hy0notN : y0 ∉ N := fun h ↦
        hp.ne_one (by rw [← habar_ord, ← hy0, (hkerπ y0).mpr h, orderOf_one])
      have hxy0 := (mem_univVerts_iff.mp hx y0).resolve_right hy0notN
      have hord_lt := orderOf_lt_of_mem_of_not_mem hxy0 hy0notN
      have hpull : ∀ {a b : G}, N ≤ Subgroup.zpowers b → π a ∈ Subgroup.zpowers (π b) →
          a ∈ Subgroup.zpowers b := fun {a b} hNb hpi ↦ by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hpi
        have hd : a * (b ^ k)⁻¹ ∈ N := by
          rw [← hkerπ, map_mul, map_inv, map_zpow, hk, mul_inv_cancel]
        rw [show a = a * (b ^ k)⁻¹ * b ^ k by group]
        exact Subgroup.mul_mem _ (hNb hd) (Subgroup.zpow_mem _ (Subgroup.mem_zpowers b) k)
      have hy0_univ : y0 ∈ univVerts G := mem_univVerts_iff.mpr fun g ↦ by
        by_cases hpiK : π g ∈ Subgroup.zpowers abar
        · exact .inr (hpull (Subgroup.zpowers_le.mpr hxy0) (hy0.symm ▸ hpiK))
        · left
          have hgnotN : g ∉ N := fun h ↦ hpiK (by rw [(hkerπ g).mpr h]; exact one_mem _)
          obtain ⟨q, hqmem, hqord⟩ := exists_mem_zpowers_orderOf_eq
            (prime_dvd_orderOf_of_isPGroup hp hQP fun h ↦ hgnotN ((hkerπ g).mp h))
          have hK_eq := zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr (huniq q hqord))
            (by rw [habar_ord, hqord])
          exact hpull (Subgroup.zpowers_le.mpr ((mem_univVerts_iff.mp hx g).resolve_right hgnotN))
            (Subgroup.zpowers_le.mpr hqmem (hy0.symm ▸ hK_eq.symm ▸ Subgroup.mem_zpowers abar))
      have := hxmax y0 (hSfin.mem_toFinset.mpr hy0_univ); omega
    obtain ⟨bbar, hbbar_ord, hbbar_not_a⟩ := hex_bbar
    have hlift : ∀ qbar : Q, orderOf qbar = p →
        ∃ a : G, a ^ p = x ∧ π a ∈ Subgroup.zpowers qbar ∧ orderOf (π a) = p := fun qbar hqord ↦ by
      obtain ⟨a0, ha0⟩ := QuotientGroup.mk'_surjective N qbar
      have ha0_notN : a0 ∉ N := fun h ↦
        hp.ne_one (by rw [← hqord, ← ha0, (hkerπ a0).mpr h, orderOf_one])
      have hxa0 := (mem_univVerts_iff.mp hx a0).resolve_right ha0_notN
      have ha0p_mem : a0 ^ p ∈ N := by rw [← hkerπ, map_pow, ha0, ← hqord, pow_orderOf_eq_one]
      have hord_a0 : orderOf a0 = p * orderOf x := by
        have hp_dvd_a0 : p ∣ orderOf a0 := by have := orderOf_map_dvd π a0; rwa [ha0, hqord] at this
        have hlt := orderOf_lt_of_mem_of_not_mem hxa0 ha0_notN
        obtain ⟨t, ht⟩ := orderOf_dvd_of_mem_zpowers hxa0
        have htgt1 : 1 < t := by have := orderOf_pos x; nlinarith
        have h1 : orderOf a0 ∣ p * orderOf x := by
          rw [← Nat.mul_div_cancel' hp_dvd_a0]; refine Nat.mul_dvd_mul_left p ?_
          have := orderOf_dvd_of_mem_zpowers ha0p_mem
          rwa [orderOf_pow' a0 hp.ne_zero, Nat.gcd_eq_right hp_dvd_a0] at this
        rw [ht, mul_comm p] at h1
        rw [ht, ((hp.dvd_iff_eq htgt1.ne').mp
          ((Nat.mul_dvd_mul_iff_left (orderOf_pos x)).mp h1)).symm, mul_comm]
      have hzpow := zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr ha0p_mem) (by
        rw [orderOf_pow' a0 hp.ne_zero, hord_a0, Nat.gcd_eq_right (dvd_mul_right p _),
          Nat.mul_div_cancel_left _ hp.pos])
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzpow.symm ▸ Subgroup.mem_zpowers x)
      have hpow : (a0 ^ k) ^ p = x := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hk]
      have hpi_mem : π (a0 ^ k) ∈ Subgroup.zpowers qbar := by
        rw [map_zpow, ha0]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers qbar) k
      have hpi_ne1 : π (a0 ^ k) ≠ 1 := fun h1 ↦ by
        have heq_ak : orderOf (a0 ^ k) = orderOf x := le_antisymm
          (Nat.le_of_dvd (orderOf_pos x) (orderOf_dvd_of_mem_zpowers ((hkerπ _).mp h1)))
          (hpow ▸ Nat.le_of_dvd (orderOf_pos _) (orderOf_pow_dvd p))
        have hord_akp : orderOf x = orderOf x / p := by
          conv_lhs => rw [← hpow]
          rw [orderOf_pow' _ hp.ne_zero, heq_ak, Nat.gcd_eq_right hp_dvd_x]
        have := hp.two_le; have := Nat.mul_div_cancel' hp_dvd_x; have := orderOf_pos x; nlinarith
      exact ⟨a0 ^ k, hpow, hpi_mem, ((hp.dvd_iff_eq fun h1 ↦
        hpi_ne1 (orderOf_eq_one_iff.mp h1)).mp (hqord ▸ orderOf_dvd_of_mem_zpowers hpi_mem)).symm⟩
    obtain ⟨a, hap, hpia_mem, hpia_ord⟩ := hlift abar habar_ord
    obtain ⟨b, hbp, hpib_mem, hpib_ord⟩ := hlift bbar hbbar_ord
    have hpia_ne_b : π a ≠ π b := fun heq ↦ hbbar_not_a (Subgroup.zpowers_le.mpr hpia_mem (heq ▸
      (zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr hpib_mem) (by omega)).symm ▸
        Subgroup.mem_zpowers bbar))
    let w : G := a * b⁻¹; let c : G := b⁻¹ * a * b * a⁻¹
    have hw_notN : w ∉ N := fun h ↦ hpia_ne_b (mul_inv_eq_one.mp (by
      simpa [w, map_mul, map_inv] using (hkerπ w).mpr h))
    have hxw := (mem_univVerts_iff.mp hx w).resolve_right hw_notN
    have hcZ : c ∈ Subgroup.center G := hNleZ ((hkerπ c).mp (by
      have hcomm : (π b)⁻¹ * π a = π a * (π b)⁻¹ :=
        Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr abar_sub.property hpia_mem) (π b)⁻¹
      simp only [c, map_mul, map_inv]; rw [hcomm]; group))
    have hba : b⁻¹ * a = c * a * b⁻¹ := by simp [c, mul_assoc]
    have hca : c * a = a * c := (Subgroup.mem_center_iff.mp hcZ a).symm
    have hcb : c * b⁻¹ = b⁻¹ * c := (Subgroup.mem_center_iff.mp hcZ b⁻¹).symm
    have hcp : c ^ p = 1 := by
      have h1 := pow_mul_eq_of_comm_central hba hcb p; rw [inv_pow, hbp] at h1
      exact mul_right_cancel (by rw [one_mul, ← mul_assoc, ← h1,
        (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hxcenter) a).symm])
    have hwp : w ^ p = c ^ p.choose 2 := by
      have h1 := mul_pow_eq_of_comm_central hba hca hcb p
      rwa [hap, inv_pow, hbp, mul_inv_cancel, one_mul] at h1
    have hordx_lt_w := orderOf_lt_of_mem_of_not_mem hxw hw_notN
    have hp_eq_2 : p = 2 := by
      by_contra hpne2; obtain ⟨k, hk⟩ := hp.odd_of_ne_two hpne2
      obtain ⟨t, ht⟩ : p ∣ p.choose 2 := ⟨k, by
        rw [Nat.choose_two_right, hk, show 2 * k + 1 - 1 = 2 * k by omega,
          show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring]
        exact Nat.mul_div_right _ (by norm_num)⟩
      have := Nat.le_of_dvd hp.pos
        (orderOf_dvd_iff_pow_eq_one.mpr (by rw [hwp, ht, pow_mul, hcp, one_pow]))
      have := Nat.le_of_dvd (orderOf_pos x) hp_dvd_x; omega
    subst hp_eq_2
    have hordw_le4 : orderOf w ≤ 4 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_iff_pow_eq_one.mpr
      (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hwp, show (2 : ℕ).choose 2 = 1 by decide,
        pow_one, hcp]))
    have hordx_eq2 : orderOf x = 2 := by
      obtain ⟨k, hk⟩ := orderOf_dvd_of_mem_zpowers hxw
      have := Nat.le_of_dvd (orderOf_pos x) hp_dvd_x; have := orderOf_pos x
      have : 2 ≤ k := by nlinarith
      nlinarith
    have hx_mem_all : ∀ y : G, y ≠ 1 → x ∈ Subgroup.zpowers y := fun y hy1 ↦ by
      by_cases hyx : y = x
      · exact hyx ▸ Subgroup.mem_zpowers x
      · exact (mem_univVerts_iff.mp hx y).resolve_right fun hyx' ↦ by
          rcases (mem_zpowers_iff_of_orderOf_eq_two hordx_eq2).mp hyx' with rfl | rfl <;>
            contradiction
    refine ⟨x, hordx_eq2, Set.ext fun u ↦ ?_, hx_mem_all⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ (eq_or_ne u 1).imp_right fun hu1 ↦ ?_,
      fun h ↦ h.elim (· ▸ one_mem_univVerts) (· ▸ hx)⟩
    have := hordx_eq2 ▸ hxmax u (hSfin.mem_toFinset.mpr hu); have := orderOf_pos u
    have : orderOf u ≠ 1 := fun h1 ↦ hu1 (orderOf_eq_one_iff.mp h1)
    exact ((mem_zpowers_iff_of_orderOf_eq_two (by omega)).mp
      (hx_mem_all u hu1)).resolve_left hx1 |>.symm

private lemma ncard_univVerts_le_two_of_not_isCyclic [Finite G] (hnc : ¬ IsCyclic G) :
    (univVerts G).ncard ≤ 2 := by
  rcases univVerts_eq_singleton_or_pair_of_not_isCyclic hnc with h1 | ⟨z, -, hz, -⟩
  · rw [h1, Set.ncard_singleton]; omega
  · rw [hz]; exact (Set.ncard_insert_le 1 {z}).trans (by rw [Set.ncard_singleton])

private lemma univVerts_subset_zpowers_of_not_mem [Finite G] (hnc : ¬ IsCyclic G)
    {y : G} (hy : y ∉ univVerts G) : univVerts G ⊆ (Subgroup.zpowers y : Set G) := by
  have hy1 : y ≠ 1 := fun h ↦ hy (h ▸ one_mem_univVerts)
  rcases univVerts_eq_singleton_or_pair_of_not_isCyclic hnc with h1 | ⟨z, -, hz, hmem⟩
  · rw [h1]; exact fun _ hu ↦ Set.mem_singleton_iff.mp hu ▸ one_mem _
  · rw [hz]; rintro u (rfl | rfl); exacts [one_mem _, hmem y hy1]

/-! #### Structure of closed-twin classes outside `univVerts G` -/

private lemma exists_max_orderOf_in_twinClass [Finite G] (x₀ : G) :
    ∃ y ∈ twinClass G x₀, ∀ u ∈ twinClass G x₀,
      u ∈ Subgroup.zpowers y ∧ orderOf u ≤ orderOf y := by
  classical
  have hfin : (twinClass G x₀).Finite := Set.toFinite _
  obtain ⟨y, hymem, hymax⟩ := Finset.exists_max_image hfin.toFinset (orderOf (G := G))
    ⟨x₀, hfin.mem_toFinset.mpr (self_mem_twinClass x₀)⟩
  have hy : y ∈ twinClass G x₀ := hfin.mem_toFinset.mp hymem
  refine ⟨y, hy, fun u hu ↦ ⟨?_, hymax u (hfin.mem_toFinset.mpr hu)⟩⟩
  have hle : orderOf u ≤ orderOf y := hymax u (hfin.mem_toFinset.mpr hu)
  have hunhd : u ∈ closedNhd G y := (hy.trans hu.symm) ▸ .inl rfl
  rcases mem_closedNhd_iff.mp hunhd with hyu | huy
  · exact (zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr hyu) hle).symm ▸
      Subgroup.mem_zpowers u
  · exact huy

private lemma mem_twinClass_of_between_of_isPrimePow [Finite G] {x y u : G}
    (hxy : closedNhd G x = closedNhd G y) (hpp : IsPrimePow (orderOf y))
    (hle₁ : Subgroup.zpowers x ≤ Subgroup.zpowers u)
    (hle₂ : Subgroup.zpowers u ≤ Subgroup.zpowers y) : u ∈ twinClass G y := by
  obtain ⟨p, s, hp, -, hyord⟩ := (isPrimePow_nat_iff (orderOf y)).mp hpp
  have huy : u ∈ Subgroup.zpowers y := hle₂ (Subgroup.mem_zpowers u)
  ext w; simp only [mem_closedNhd_iff]
  refine ⟨fun h ↦ h.elim (fun huw ↦ mem_closedNhd_iff.mp (hxy ▸ mem_closedNhd_iff.mpr (.inl
    (Subgroup.zpowers_le.mpr huw (hle₁ (Subgroup.mem_zpowers x)))))) (fun hwu ↦ .inr (hle₂ hwu)),
    fun h ↦ h.elim (fun hyw ↦ .inl (Subgroup.zpowers_le.mpr hyw huy)) fun hwy ↦ ?_⟩
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp (hyord ▸ orderOf_dvd_of_mem_zpowers hwy)
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp (hyord ▸ orderOf_dvd_of_mem_zpowers huy)
  rcases le_total a b with hab | hba
  · exact .inr (mem_zpowers_of_orderOf_dvd_zpowers hwy huy (ha ▸ hb ▸ Nat.pow_dvd_pow p hab))
  · exact .inl (mem_zpowers_of_orderOf_dvd_zpowers huy hwy (ha ▸ hb ▸ Nat.pow_dvd_pow p hba))

private lemma twinClass_simple_or_compound [Finite G] {x₀ y : G} (hx₀ : x₀ ∉ univVerts G)
    (hy : y ∈ twinClass G x₀)
    (hymax : ∀ u ∈ twinClass G x₀, u ∈ Subgroup.zpowers y ∧ orderOf u ≤ orderOf y) :
    (twinClass G x₀ = {u : G | u ∈ Subgroup.zpowers y ∧ orderOf u = orderOf y} ∧
      (twinClass G x₀).ncard = (orderOf y).totient) ∨
    (∃ p r s : ℕ, p.Prime ∧ 1 ≤ r ∧ r < s ∧ orderOf y = p ^ s ∧
      twinClass G x₀ = {u : G | u ∈ Subgroup.zpowers y ∧ p ^ r ≤ orderOf u} ∧
      (twinClass G x₀).ncard = p ^ s - p ^ (r - 1) ∧
      (orderOf y).totient < (twinClass G x₀).ncard) := by
  classical
  by_cases hall : ∀ u ∈ twinClass G x₀, orderOf u = orderOf y
  · left
    have hset : twinClass G x₀ = {u : G | u ∈ Subgroup.zpowers y ∧ orderOf u = orderOf y} := by
      ext u; simp only [Set.mem_ofPred_eq]
      exact ⟨fun hu ↦ ⟨(hymax u hu).1, hall u hu⟩, fun ⟨hm, ho⟩ ↦
        (closedNhd_eq_of_zpowers_eq
          (zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr hm) ho.ge)).trans hy⟩
    exact ⟨hset, hset ▸ ncard_zpowers_orderOf_eq y dvd_rfl⟩
  · right; push Not at hall
    have hfin : (twinClass G x₀).Finite := Set.toFinite _
    obtain ⟨x, hxmem, hxmin⟩ := Finset.exists_min_image hfin.toFinset (orderOf (G := G))
      ⟨y, hfin.mem_toFinset.mpr hy⟩
    have hx : x ∈ twinClass G x₀ := hfin.mem_toFinset.mp hxmem
    have hx1 : x ≠ 1 := fun h ↦ not_mem_univVerts_of_mem_twinClass hx₀ hx (h ▸ one_mem_univVerts)
    have hx_lt_y : orderOf x < orderOf y := by
      obtain ⟨w, hw, hne⟩ := hall
      have := hxmin w (hfin.mem_toFinset.mpr hw); have := (hymax w hw).2; omega
    have hxy_lt : Subgroup.zpowers x < Subgroup.zpowers y :=
      lt_of_le_of_ne (Subgroup.zpowers_le.mpr (hymax x hx).1)
        fun heq ↦ hx_lt_y.ne (by rw [← Nat.card_zpowers, ← Nat.card_zpowers, heq])
    have hpp := isPrimePow_of_closedNhd_eq_of_lt hx1 hxy_lt (hx.trans hy.symm)
    obtain ⟨p, s, hp, hs, hyord⟩ := (isPrimePow_nat_iff (orderOf y)).mp hpp
    obtain ⟨r, -, hxord⟩ := (Nat.dvd_prime_pow hp).mp
      (hyord ▸ orderOf_dvd_of_mem_zpowers (hymax x hx).1)
    have hr1 : 1 ≤ r := by
      by_contra h0; rw [show r = 0 by omega, pow_zero] at hxord
      exact hx1 (orderOf_eq_one_iff.mp hxord)
    have hrlts : r < s := by
      by_contra hge; have := Nat.pow_le_pow_right hp.pos (show s ≤ r by omega); omega
    have hset : twinClass G x₀ = {u : G | u ∈ Subgroup.zpowers y ∧ p ^ r ≤ orderOf u} := by
      ext u; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hu ↦ ⟨(hymax u hu).1, hxord ▸ hxmin u (hfin.mem_toFinset.mpr hu)⟩,
        fun ⟨humem, hule⟩ ↦ ?_⟩
      obtain ⟨j, -, hjord⟩ := (Nat.dvd_prime_pow hp).mp (hyord ▸ orderOf_dvd_of_mem_zpowers humem)
      have hxu := Subgroup.zpowers_le.mpr (mem_zpowers_of_orderOf_dvd_zpowers (hymax x hx).1 humem
        (hxord ▸ hjord ▸ Nat.pow_dvd_pow p
          ((Nat.pow_le_pow_iff_right hp.one_lt).mp (hjord ▸ hule))))
      exact twinClass_eq_of_mem hy ▸ mem_twinClass_of_between_of_isPrimePow (hx.trans hy.symm) hpp
        hxu (Subgroup.zpowers_le.mpr humem)
    have hcard : (twinClass G x₀).ncard = p ^ s - p ^ (r - 1) := by
      let B : Set G := {u : G | u ∈ Subgroup.zpowers y ∧ orderOf u ∣ p ^ (r - 1)}
      have hdisj : Disjoint (twinClass G x₀) B := by
        rw [Set.disjoint_left, hset]; rintro u ⟨_, hge⟩ ⟨_, hdvd⟩
        have := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
        have := Nat.pow_lt_pow_right hp.one_lt (show r - 1 < r by omega); omega
      have hunion : twinClass G x₀ ∪ B = (Subgroup.zpowers y : Set G) := by
        ext u; simp only [Set.mem_union, hset, B, Set.mem_ofPred_eq, SetLike.mem_coe]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ ?_⟩
        obtain ⟨j, -, hjord⟩ := (Nat.dvd_prime_pow hp).mp (hyord ▸ orderOf_dvd_of_mem_zpowers hu)
        exact (le_or_gt r j).imp (fun h ↦ ⟨hu, hjord ▸ Nat.pow_le_pow_right hp.pos h⟩)
          (fun h ↦ ⟨hu, hjord ▸ Nat.pow_dvd_pow p (by omega)⟩)
      have hsum : (twinClass G x₀).ncard + B.ncard = (Subgroup.zpowers y : Set G).ncard := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
      have hB : B.ncard = p ^ (r - 1) :=
        ncard_zpowers_orderOf_dvd y (hyord ▸ Nat.pow_dvd_pow p (by omega))
      have hZ : (Subgroup.zpowers y : Set G).ncard = p ^ s := by
        rw [← Nat.card_coe_set_eq]; change Nat.card (Subgroup.zpowers y) = p ^ s
        rw [Nat.card_zpowers, hyord]
      omega
    have htot_lt : (orderOf y).totient < (twinClass G x₀).ncard := by
      rw [← hyord, hcard, Nat.totient_prime_pow hp hs]
      have h1 : p ^ (s - 1) * (p - 1) = p ^ s - p ^ (s - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ, show s - 1 + 1 = s by omega]
      have := Nat.pow_lt_pow_right hp.one_lt (show r - 1 < s - 1 by omega)
      have := Nat.pow_le_pow_right hp.pos (show s - 1 ≤ s by omega); omega
    exact ⟨p, r, s, hp, hr1, hrlts, hyord.symm, hset, hcard, htot_lt⟩

/-! #### Graph-theoretic orientation between distinct adjacent closed-twin classes -/

variable (G) in
private def ClassGt (C D : Set G) : Prop :=
  ∀ c ∈ C, ∀ d ∈ D, d ∈ Subgroup.zpowers c ∧ c ∉ Subgroup.zpowers d

private lemma adj_of_mem_twinClass_of_adj {x y c d : G} (hne : twinClass G x ≠ twinClass G y)
    (hadj : (powerGraph G).Adj x y) (hc : c ∈ twinClass G x) (hd : d ∈ twinClass G y) :
    (powerGraph G).Adj c d := by
  have hcd : c ≠ d := fun h ↦ hne ((twinClass_eq_of_mem hc).symm.trans (h ▸ twinClass_eq_of_mem hd))
  have hy_nhd : y ∈ closedNhd G c := by rw [hc]; exact .inr hadj
  have hc_nhd : c ∈ closedNhd G d := by
    rw [hd]; exact mem_closedNhd_iff.mpr (mem_closedNhd_iff.mp hy_nhd).symm
  exact (hc_nhd.resolve_left hcd).symm

private lemma classGt_or_classGt_of_adj [Finite G] {x y : G} (hx : x ∉ univVerts G)
    (hy : y ∉ univVerts G) (hne : twinClass G x ≠ twinClass G y) (hadj : (powerGraph G).Adj x y) :
    ClassGt G (twinClass G x) (twinClass G y) ∨ ClassGt G (twinClass G y) (twinClass G x) := by
  obtain ⟨yc, hyc, hyc_max⟩ := exists_max_orderOf_in_twinClass x
  obtain ⟨yd, hyd, hyd_max⟩ := exists_max_orderOf_in_twinClass y
  have hstep : ∀ {a b ya yb : G}, a ∉ univVerts G → twinClass G a ≠ twinClass G b →
      (powerGraph G).Adj a b → ya ∈ twinClass G a → yb ∈ twinClass G b →
      (∀ u ∈ twinClass G b, u ∈ Subgroup.zpowers yb ∧ orderOf u ≤ orderOf yb) →
      yb ∈ Subgroup.zpowers ya → ClassGt G (twinClass G a) (twinClass G b) := by
    intro a b ya yb ha hne' hadj' hya hyb hyb_max hyb_ya c hc d hd
    have hcd := adj_of_mem_twinClass_of_adj hne' hadj' hc hd
    have hc_not_d : c ∉ Subgroup.zpowers d := fun hcd_mem ↦ by
      have hcd_le := Subgroup.zpowers_le.mpr hcd_mem
      have hd_le_yb := Subgroup.zpowers_le.mpr (hyb_max d hd).1
      have hyb_lt_ya : Subgroup.zpowers yb < Subgroup.zpowers ya :=
        lt_of_le_of_ne (Subgroup.zpowers_le.mpr hyb_ya) fun heq ↦
          hne' ((twinClass_eq_of_mem hya).symm.trans
            ((twinClass_eq_iff.mpr (closedNhd_eq_of_zpowers_eq heq.symm)).trans
              (twinClass_eq_of_mem hyb)))
      have hc1 : c ≠ 1 := fun h1 ↦ not_mem_univVerts_of_mem_twinClass ha hc (h1 ▸ one_mem_univVerts)
      have hpp := isPrimePow_of_closedNhd_eq_of_lt hc1
        (lt_of_le_of_lt (hcd_le.trans hd_le_yb) hyb_lt_ya) (hc.trans hya.symm)
      have hd_in_ya := mem_twinClass_of_between_of_isPrimePow (hc.trans hya.symm) hpp hcd_le
        (hd_le_yb.trans hyb_lt_ya.le)
      exact hne' ((twinClass_eq_of_mem hya).symm.trans
        ((twinClass_eq_of_mem hd_in_ya).symm.trans (twinClass_eq_of_mem hd)))
    exact ⟨hcd.2.resolve_left hc_not_d, hc_not_d⟩
  exact (adj_of_mem_twinClass_of_adj hne hadj hyc hyd).2.elim
    (fun h ↦ .inr (hstep hy hne.symm hadj.symm hyd hyc hyc_max h))
    (fun h ↦ .inl (hstep hx hne hadj hyc hyd hyd_max h))

private lemma orderOf_isPrimePow_of_classGt_compound [Finite G] {x y : G}
    (hgt : ClassGt G (twinClass G x) (twinClass G y))
    {p r s : ℕ} (hp : p.Prime) (_ : 1 ≤ r) (hrlts : r < s)
    {yd : G} (hyd : yd ∈ twinClass G y) (hyd_ord : orderOf yd = p ^ s)
    (hD_set : twinClass G y = {u : G | u ∈ Subgroup.zpowers yd ∧ p ^ r ≤ orderOf u})
    {c : G} (hc : c ∈ twinClass G x) : ∃ t : ℕ, s < t ∧ orderOf c = p ^ t := by
  have hyd_c := (hgt c hc yd hyd).1; have hc_not_yd := (hgt c hc yd hyd).2
  have hps_dvd : p ^ s ∣ orderOf c := hyd_ord ▸ orderOf_dvd_of_mem_zpowers hyd_c
  have hpow : ∃ t : ℕ, orderOf c = p ^ t := by
    by_contra hnot
    obtain ⟨q, hq, hqp, hqdvd_c⟩ := exists_prime_ne_dvd_of_not_pow (orderOf_pos c) hp hnot
    have hcop : Nat.Coprime q (p ^ r) :=
      hq.coprime_iff_not_dvd.mpr fun h ↦ hqp (prime_eq_of_dvd_prime_pow hq hp h)
    obtain ⟨w, hwmem, hword⟩ := exists_mem_zpowers_orderOf_eq
      (hcop.mul_dvd_of_dvd_of_dvd hqdvd_c ((Nat.pow_dvd_pow p hrlts.le).trans hps_dvd))
    obtain ⟨xd, hxdmem, hxdord⟩ :=
      exists_mem_zpowers_orderOf_eq (hyd_ord ▸ Nat.pow_dvd_pow p hrlts.le)
    have hxd_D : xd ∈ twinClass G y := hD_set ▸ ⟨hxdmem, hxdord.ge⟩
    have hxd_w : xd ∈ Subgroup.zpowers w := mem_zpowers_of_orderOf_dvd_zpowers
      (Subgroup.zpowers_le.mpr hyd_c hxdmem) hwmem (hxdord ▸ hword ▸ dvd_mul_left (p ^ r) q)
    have hw_nhd : w ∈ closedNhd G yd := by
      rw [← (hxd_D.trans hyd.symm), mem_closedNhd_iff]; exact .inl hxd_w
    rcases mem_closedNhd_iff.mp hw_nhd with hyd_w | hw_yd
    · have hdvd : p ^ (s - r) * p ^ r ∣ q * p ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrlts.le]
        exact hyd_ord ▸ hword ▸ orderOf_dvd_of_mem_zpowers hyd_w
      have hpdvdq := (dvd_pow_self p (by omega)).trans
        ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos r)).mp hdvd)
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpdvdq).symm
    · exact hqp (prime_eq_of_dvd_prime_pow hq hp
        ((dvd_mul_right q _).trans (hword ▸ hyd_ord ▸ orderOf_dvd_of_mem_zpowers hw_yd)))
  obtain ⟨t, ht⟩ := hpow
  exact ⟨t, (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    (hyd_ord ▸ ht ▸ orderOf_lt_of_mem_of_not_mem hyd_c hc_not_yd), ht⟩

private lemma ncard_lt_or_tie_of_classGt [Finite G] {x y : G} (hx : x ∉ univVerts G)
    (hy : y ∉ univVerts G) (hgt : ClassGt G (twinClass G x) (twinClass G y)) :
    (twinClass G y).ncard < (twinClass G x).ncard ∨
      ((twinClass G y).ncard = (twinClass G x).ncard ∧
        ∃ k : ℕ, 3 ≤ k ∧ Odd k ∧
          (∀ c ∈ twinClass G x, orderOf c = 2 * k) ∧ (∀ d ∈ twinClass G y, orderOf d = k)) := by
  obtain ⟨yc, hyc, hyc_max⟩ := exists_max_orderOf_in_twinClass x
  obtain ⟨yd, hyd, hyd_max⟩ := exists_max_orderOf_in_twinClass y
  rcases twinClass_simple_or_compound hx hyc hyc_max with
      ⟨hC_set, hC_card⟩ | ⟨p, r, s, hp, hr1, hrlts, hyc_ord, hC_set, hC_card, -⟩
  · rcases twinClass_simple_or_compound hy hyd hyd_max with
        ⟨hD_set, hD_card⟩ | ⟨p, r, s, hp, hr1, hrlts, hyd_ord, hD_set, hD_card, -⟩
    · have hyd_c := (hgt yc hyc yd hyd).1
      have hlt := orderOf_lt_of_mem_of_not_mem hyd_c (hgt yc hyc yd hyd).2
      have hyd1 : yd ≠ 1 := fun h1 ↦
        not_mem_univVerts_of_mem_twinClass hy hyd (h1 ▸ one_mem_univVerts)
      have hge2 : 2 ≤ orderOf yd := by
        have := orderOf_pos yd; have : orderOf yd ≠ 1 := fun h ↦ hyd1 (orderOf_eq_one_iff.mp h)
        omega
      by_cases htie : Odd (orderOf yd) ∧ orderOf yc = 2 * orderOf yd
      · right; obtain ⟨hodd, hm⟩ := htie
        have hcop : Nat.Coprime 2 (orderOf yd) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by obtain ⟨t, ht⟩ := hodd; omega
        refine ⟨by rw [hC_card, hD_card, hm, Nat.totient_mul hcop,
            show (2 : ℕ).totient = 1 by decide, one_mul],
          orderOf yd, by obtain ⟨t, ht⟩ := hodd; omega, hodd,
          fun c hc ↦ (hC_set ▸ hc).2.trans hm, fun d hd ↦ (hD_set ▸ hd).2⟩
      · left; rw [hC_card, hD_card]
        exact totient_lt_of_dvd_of_lt (orderOf_pos yd) (orderOf_dvd_of_mem_zpowers hyd_c) hlt htie
    · left
      obtain ⟨t, hst, ht⟩ :=
        orderOf_isPrimePow_of_classGt_compound hgt hp hr1 hrlts hyd hyd_ord hD_set hyc
      rw [hC_card, hD_card, ht, Nat.totient_prime_pow hp (by omega)]
      have h1 := Nat.pow_le_pow_right hp.pos (show s ≤ t - 1 by omega)
      have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have := pow_pos hp.pos (r - 1); have := Nat.pow_le_pow_right hp.pos (show r - 1 ≤ s by omega)
      have : p ^ s ≤ p ^ (t - 1) * (p - 1) := by simpa using Nat.mul_le_mul h1 h2
      omega
  · left
    obtain ⟨xc, hxc_mem, hxc_ord⟩ :=
      exists_mem_zpowers_orderOf_eq (hyc_ord ▸ Nat.pow_dvd_pow p hrlts.le)
    have hxc_C : xc ∈ twinClass G x := hC_set ▸ ⟨hxc_mem, hxc_ord.ge⟩
    let B : Set G := {u : G | u ∈ Subgroup.zpowers yc ∧ orderOf u ∣ p ^ (r - 1)}
    have hsub : twinClass G y ⊂ B := ⟨fun d hd ↦ by
      have hd_xc := (hgt xc hxc_C d hd).1
      have hlt := orderOf_lt_of_mem_of_not_mem hd_xc (hgt xc hxc_C d hd).2
      obtain ⟨j, -, hjord⟩ := (Nat.dvd_prime_pow hp).mp
        (hxc_ord ▸ orderOf_dvd_of_mem_zpowers hd_xc)
      have hjlt : j < r := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hjord ▸ hxc_ord ▸ hlt)
      exact ⟨Subgroup.zpowers_le.mpr hxc_mem hd_xc, hjord ▸ Nat.pow_dvd_pow p (by omega)⟩,
      fun hle ↦ not_mem_univVerts_of_mem_twinClass hy
        (hle ⟨one_mem _, by rw [orderOf_one]; exact one_dvd _⟩) one_mem_univVerts⟩
    have hD_lt_B := Set.ncard_lt_ncard hsub (Set.toFinite _)
    have hB : B.ncard = p ^ (r - 1) :=
      ncard_zpowers_orderOf_dvd yc (hyc_ord ▸ Nat.pow_dvd_pow p (by omega))
    have h1 : p ^ (r - 1) * p = p ^ r := by rw [← pow_succ, Nat.sub_add_cancel hr1]
    have h2 : p ^ r * p ≤ p ^ s := by rw [← pow_succ]; exact Nat.pow_le_pow_right hp.pos hrlts
    have := pow_pos hp.pos (r - 1)
    have := h1 ▸ Nat.mul_le_mul_left (p ^ (r - 1)) hp.two_le
    have := le_trans (Nat.mul_le_mul_left (p ^ r) hp.two_le) h2
    rw [hC_card]; omega

variable (G) in
private def GraphGt (C D : Set G) : Prop :=
  D.ncard < C.ncard ∨ (D.ncard = C.ncard ∧
    ∃ t : G, t ∉ univVerts G ∧ (twinClass G t).ncard = 1 ∧ ∀ c ∈ C, (powerGraph G).Adj c t)

private lemma classGt_iff_graphGt [Finite G] {x y : G} (hx : x ∉ univVerts G)
    (hy : y ∉ univVerts G) (hne : twinClass G x ≠ twinClass G y) (hadj : (powerGraph G).Adj x y) :
    ClassGt G (twinClass G x) (twinClass G y) ↔ GraphGt G (twinClass G x) (twinClass G y) := by
  have hfwd : ∀ {a b : G}, a ∉ univVerts G → b ∉ univVerts G →
      ClassGt G (twinClass G a) (twinClass G b) →
      GraphGt G (twinClass G a) (twinClass G b) ∧ ¬ GraphGt G (twinClass G b) (twinClass G a) := by
    intro a b ha hb hgt
    rcases ncard_lt_or_tie_of_classGt ha hb hgt with hlt | ⟨heq, k, hk3, hkodd, haord, hbord⟩
    · exact ⟨.inl hlt, by rintro (hlt' | ⟨heq', _⟩) <;> omega⟩
    · refine ⟨.inr ⟨heq, ?_⟩, ?_⟩
      · have hord_a := haord a (self_mem_twinClass a); have hord_b := hbord b (self_mem_twinClass b)
        obtain ⟨t, htmem, htord⟩ :=
          exists_mem_zpowers_orderOf_eq (y := a) (hord_a ▸ dvd_mul_right 2 k)
        have hnot_adj_bt : ¬ (powerGraph G).Adj b t := by
          rintro ⟨_, hbt | htb⟩
          · have := Nat.le_of_dvd (by norm_num) (hord_b ▸ htord ▸ orderOf_dvd_of_mem_zpowers hbt)
            omega
          · have : 2 ∣ k := htord ▸ hord_b ▸ orderOf_dvd_of_mem_zpowers htb
            obtain ⟨m, hm⟩ := hkodd; omega
        have ht_not_u : t ∉ univVerts G := fun htu ↦ hnot_adj_bt
          (((htu ▸ Set.mem_univ b : b ∈ closedNhd G t).resolve_left fun h ↦ by
            rw [h, htord] at hord_b; omega).symm)
        have hadj_ct : ∀ c ∈ twinClass G a, (powerGraph G).Adj c t := fun c hc ↦ by
          have hca_ord := haord c hc
          have hc_a : Subgroup.zpowers c = Subgroup.zpowers a :=
            (mem_closedNhd_iff.mp (hc ▸ .inl rfl : c ∈ closedNhd G a)).elim
              (fun h ↦ (zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr h) (by omega)).symm)
              (fun h ↦ zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr h) (by omega))
          exact ⟨fun h ↦ by rw [h, htord] at hca_ord; omega, .inr (hc_a.symm ▸ htmem)⟩
        have ht_card : (twinClass G t).ncard = 1 := by
          obtain ⟨yt, hyt, hyt_max⟩ := exists_max_orderOf_in_twinClass t
          rcases twinClass_simple_or_compound ht_not_u hyt hyt_max with
              ⟨hT_set, hT_card⟩ | ⟨p, r, s, hp, hr1, hrlts, hyt_ord, hT_set, -, -⟩
          · have hord_t := ((Set.ext_iff.mp hT_set t).mp (self_mem_twinClass t)).2
            rw [hT_card, ← hord_t, htord]; decide
          · exfalso
            have hne_at : twinClass G a ≠ twinClass G t := fun h ↦
              (hadj_ct t (h ▸ self_mem_twinClass t)).1 rfl
            have hgt_at : ClassGt G (twinClass G a) (twinClass G t) :=
              (classGt_or_classGt_of_adj ha ht_not_u hne_at
                (hadj_ct a (self_mem_twinClass a))).resolve_right fun h2 ↦ by
                  have := Nat.le_of_dvd (by norm_num) (htord ▸ hord_a ▸ orderOf_dvd_of_mem_zpowers
                    (h2 t (self_mem_twinClass t) a (self_mem_twinClass a)).1); omega
            obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
            obtain ⟨m, -, hm⟩ := orderOf_isPrimePow_of_classGt_compound hgt_at hp hr1 hrlts hyt
              hyt_ord hT_set (self_mem_twinClass a)
            have hp2 := (prime_eq_of_dvd_prime_pow Nat.prime_two hp
              (hm ▸ hord_a ▸ dvd_mul_right 2 k)).symm
            have hqp := prime_eq_of_dvd_prime_pow hq hp
              (hm ▸ hord_a ▸ hqdvd.trans (dvd_mul_left k 2))
            rw [hqp, hp2] at hqdvd; obtain ⟨j, hj⟩ := hkodd; omega
        exact ⟨t, ht_not_u, ht_card, hadj_ct⟩
      · rintro (hlt' | ⟨-, u, hu_not_u, hu_card, hadj_bu⟩)
        · omega
        · obtain ⟨yu, hyu, hyu_max⟩ := exists_max_orderOf_in_twinClass u
          rcases twinClass_simple_or_compound hu_not_u hyu hyu_max with
              ⟨hU_set, hU_card⟩ | ⟨p, r, s, hp, hr1, hrlts, -, -, hU_card, -⟩
          · have hu1 : u ≠ 1 := fun h1 ↦ hu_not_u (h1 ▸ one_mem_univVerts)
            have hu_ge2 : 2 ≤ orderOf u := by
              have := orderOf_pos u; have : orderOf u ≠ 1 := fun h1 ↦ hu1 (orderOf_eq_one_iff.mp h1)
              omega
            have hord_u := ((Set.ext_iff.mp hU_set u).mp (self_mem_twinClass u)).2
            have hu_ord2 := eq_two_of_totient_eq_one hu_ge2 (by rw [hord_u, ← hU_card, hu_card])
            have hord_b := hbord b (self_mem_twinClass b)
            rcases (hadj_bu b (self_mem_twinClass b)).2 with hbu | hub
            · have := Nat.le_of_dvd (by norm_num)
                (hord_b ▸ hu_ord2 ▸ orderOf_dvd_of_mem_zpowers hbu); omega
            · have : 2 ∣ k := hu_ord2 ▸ hord_b ▸ orderOf_dvd_of_mem_zpowers hub
              obtain ⟨m, hm⟩ := hkodd; omega
          · have h1 : p ^ (r - 1) * p = p ^ r := by rw [← pow_succ, Nat.sub_add_cancel hr1]
            have h2 : p ^ r * p ≤ p ^ s := by
              rw [← pow_succ]; exact Nat.pow_le_pow_right hp.pos hrlts
            have := pow_pos hp.pos (r - 1)
            have := h1 ▸ Nat.mul_le_mul_left (p ^ (r - 1)) hp.two_le
            have := le_trans (Nat.mul_le_mul_left (p ^ r) hp.two_le) h2; omega
  rcases classGt_or_classGt_of_adj hx hy hne hadj with hxy | hyx
  · exact ⟨fun _ ↦ (hfwd hx hy hxy).1, fun _ ↦ hxy⟩
  · exact ⟨fun hxy ↦ ((hxy x (self_mem_twinClass x) y (self_mem_twinClass y)).2
      (hyx y (self_mem_twinClass y) x (self_mem_twinClass x)).1).elim,
      fun hgr ↦ ((hfwd hy hx hyx).2 hgr).elim⟩

private lemma graphGt_image_iff (φ : powerGraph G ≃g powerGraph H) {C D : Set G} :
    GraphGt H (φ '' C) (φ '' D) ↔ GraphGt G C D := by
  simp only [GraphGt, Set.ncard_image_of_injective _ φ.injective]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · rintro ⟨t', ht'_not, ht'_card, hadj'⟩
    refine ⟨φ.symm t', fun h ↦ ht'_not (image_univVerts φ ▸ ⟨φ.symm t', h, φ.apply_symm_apply t'⟩),
      by rw [← Set.ncard_image_of_injective _ φ.injective, image_twinClass, φ.apply_symm_apply]
         exact ht'_card,
      fun c hc ↦ by rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hadj' (φ c) ⟨c, hc, rfl⟩⟩
  · rintro ⟨t, ht_not, ht_card, hadj⟩
    exact ⟨φ t, not_mem_univVerts_map φ ht_not,
      by rw [← image_twinClass φ, Set.ncard_image_of_injective _ φ.injective]; exact ht_card,
      by rintro _ ⟨c, hc, rfl⟩; exact φ.map_rel_iff.mpr (hadj c hc)⟩

private lemma classGt_image_iff [Finite G] [Finite H] (φ : powerGraph G ≃g powerGraph H)
    {x y : G} (hx : x ∉ univVerts G) (hy : y ∉ univVerts G) (hne : twinClass G x ≠ twinClass G y)
    (hadj : (powerGraph G).Adj x y) :
    ClassGt H (twinClass H (φ x)) (twinClass H (φ y)) ↔
      ClassGt G (twinClass G x) (twinClass G y) := by
  have hne' : twinClass H (φ x) ≠ twinClass H (φ y) := fun h ↦
    hne (Set.image_injective.mpr φ.injective (by rwa [image_twinClass φ, image_twinClass φ]))
  rw [classGt_iff_graphGt (not_mem_univVerts_map φ hx) (not_mem_univVerts_map φ hy) hne'
      (φ.map_rel_iff.mpr hadj),
    classGt_iff_graphGt hx hy hne hadj, ← image_twinClass φ, ← image_twinClass φ,
    graphGt_image_iff φ]

/-! #### Order invariance, per-class directed bijections, and Cameron's theorem -/

variable (G) in
private def belowClass (C : Set G) : Set G :=
  {v : G | v ∉ univVerts G ∧ ClassGt G C (twinClass G v)}

private lemma orderOf_max_eq_ncard_sum [Finite G] (hnc : ¬ IsCyclic G) {x₀ y : G}
    (hx₀ : x₀ ∉ univVerts G) (hy : y ∈ twinClass G x₀)
    (hymax : ∀ u ∈ twinClass G x₀, u ∈ Subgroup.zpowers y ∧ orderOf u ≤ orderOf y) :
    orderOf y = (belowClass G (twinClass G x₀)).ncard +
      (twinClass G x₀).ncard + (univVerts G).ncard := by
  have hy_not_u := not_mem_univVerts_of_mem_twinClass hx₀ hy
  have hunion : (Subgroup.zpowers y : Set G) =
      belowClass G (twinClass G x₀) ∪ twinClass G x₀ ∪ univVerts G := by
    ext v; simp only [SetLike.mem_coe, Set.mem_union, belowClass, Set.mem_ofPred_eq]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.elim
      (fun ⟨_, hgt⟩ ↦ (hgt y hy v (self_mem_twinClass v)).1) (fun hvC ↦ (hymax v hvC).1))
      fun hvu ↦ univVerts_subset_zpowers_of_not_mem hnc hy_not_u hvu⟩
    by_cases hvu : v ∈ univVerts G
    · exact .inr hvu
    · by_cases hvC : v ∈ twinClass G x₀
      · exact .inl (.inr hvC)
      · have hne : twinClass G x₀ ≠ twinClass G v := fun h ↦ hvC (h ▸ self_mem_twinClass v)
        have hadj := adj_of_mem_twinClass_of_adj (twinClass_eq_of_mem hy ▸ hne)
          ⟨fun h : y = v ↦ hvC (h ▸ hy), .inr hv⟩
          (twinClass_eq_of_mem hy ▸ self_mem_twinClass x₀) (self_mem_twinClass v)
        exact .inl (.inl ⟨hvu, (classGt_or_classGt_of_adj hx₀ hvu hne hadj).resolve_right
          fun h2 ↦ (h2 v (self_mem_twinClass v) y hy).2 hv⟩)
  have hdisj1 : Disjoint (belowClass G (twinClass G x₀)) (twinClass G x₀) :=
    Set.disjoint_left.mpr fun v ⟨_, hgt⟩ hvC ↦
      (hgt v hvC v (self_mem_twinClass v)).2 (Subgroup.mem_zpowers v)
  have hdisj2 : Disjoint (belowClass G (twinClass G x₀) ∪ twinClass G x₀) (univVerts G) :=
    Set.disjoint_left.mpr fun v hv hvu' ↦ hv.elim (fun h ↦ h.1 hvu')
      (fun hvC ↦ not_mem_univVerts_of_mem_twinClass hx₀ hvC hvu')
  have hZ : (Subgroup.zpowers y : Set G).ncard = orderOf y := by
    rw [← Nat.card_coe_set_eq]; change Nat.card (Subgroup.zpowers y) = orderOf y
    exact Nat.card_zpowers y
  rw [← hZ, hunion, Set.ncard_union_eq hdisj2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisj1 (Set.toFinite _) (Set.toFinite _)]

private lemma image_belowClass [Finite G] [Finite H] (φ : powerGraph G ≃g powerGraph H)
    {x₀ : G} (hx₀ : x₀ ∉ univVerts G) :
    φ '' belowClass G (twinClass G x₀) = belowClass H (twinClass H (φ x₀)) := by
  ext w; simp only [Set.mem_image, belowClass, Set.mem_ofPred_eq]
  refine ⟨fun ⟨v, ⟨hvu, hgt⟩, hv⟩ ↦ hv ▸ ?_, fun ⟨hwu, hgt'⟩ ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩⟩
  · have hne : twinClass G x₀ ≠ twinClass G v := fun h ↦
      (hgt v (h ▸ self_mem_twinClass v) v (self_mem_twinClass v)).2 (Subgroup.mem_zpowers v)
    have hadj : (powerGraph G).Adj x₀ v :=
      ⟨fun h ↦ hne (h ▸ rfl), .inr (hgt x₀ (self_mem_twinClass x₀) v (self_mem_twinClass v)).1⟩
    exact ⟨not_mem_univVerts_map φ hvu, (classGt_image_iff φ hx₀ hvu hne hadj).mpr hgt⟩
  · have hvu : φ.symm w ∉ univVerts G := fun h ↦
      hwu (image_univVerts φ ▸ ⟨φ.symm w, h, φ.apply_symm_apply w⟩)
    have hne' : twinClass H (φ x₀) ≠ twinClass H w := fun h ↦
      (hgt' w (h ▸ self_mem_twinClass w) w (self_mem_twinClass w)).2 (Subgroup.mem_zpowers w)
    have hne : twinClass G x₀ ≠ twinClass G (φ.symm w) := fun h ↦
      hne' (by rw [← image_twinClass φ, h, image_twinClass φ, φ.apply_symm_apply])
    have hadj : (powerGraph G).Adj x₀ (φ.symm w) := by
      rw [← φ.map_rel_iff, φ.apply_symm_apply]
      exact ⟨fun h ↦ hne' (h ▸ rfl),
        .inr (hgt' (φ x₀) (self_mem_twinClass _) w (self_mem_twinClass w)).1⟩
    exact ⟨hvu, (classGt_image_iff φ hx₀ hvu hne hadj).mp (by rwa [φ.apply_symm_apply])⟩

private noncomputable def equivOfFiniteNatCardEq {α β : Type*} [Finite α] [Finite β]
    (h : Nat.card α = Nat.card β) : α ≃ β := by
  have : Fintype α := Fintype.ofFinite α; have : Fintype β := Fintype.ofFinite β
  exact Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using h)

private lemma card_annulus_slice [Finite G] {S : Set G} {y : G} {m l d : ℕ} (hy : orderOf y = m)
    (hS : S = {u : G | u ∈ Subgroup.zpowers y ∧ l ≤ orderOf u}) :
    Nat.card {u : S // orderOf u.val = d} = if d ∣ m ∧ l ≤ d then d.totient else 0 := by
  classical
  have hbij : Nat.card {u : S // orderOf u.val = d} = ({u : G | u ∈ S ∧ orderOf u = d}).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun u ↦ ⟨u.val.val, u.val.property, u.property⟩, fun u ↦ ⟨⟨u.val,
        u.property.1⟩, u.property.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hbij]; split_ifs with hd
  · have heq : {u : G | u ∈ S ∧ orderOf u = d} =
        {u : G | u ∈ Subgroup.zpowers y ∧ orderOf u = d} := by
      ext u; simp only [hS, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hu, _⟩, ho⟩ ↦ ⟨hu, ho⟩, fun ⟨hu, ho⟩ ↦ ⟨⟨hu, ho ▸ hd.2⟩, ho⟩⟩
    rw [heq, ncard_zpowers_orderOf_eq y (hy ▸ hd.1)]
  · have hemp : {u : G | u ∈ S ∧ orderOf u = d} = ∅ := by
      ext u; simp only [hS, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hu, hge⟩, rfl⟩; exact hd ⟨hy ▸ orderOf_dvd_of_mem_zpowers hu, hge⟩
    simp [hemp]

private lemma exists_twinClass_directed_equiv [Finite G] [Finite H]
    (hncG : ¬ IsCyclic G) (hncH : ¬ IsCyclic H) (φ : powerGraph G ≃g powerGraph H) (x₀ : G) :
    ∃ f : twinClass G x₀ ≃ twinClass H (φ x₀),
      ∀ u v : twinClass G x₀,
        (directedPowerGraph G).Adj u.val v.val ↔
            (directedPowerGraph H).Adj (f u).val (f v).val := by
  classical
  have hcard_eq : (twinClass G x₀).ncard = (twinClass H (φ x₀)).ncard := by
    rw [← image_twinClass φ, Set.ncard_image_of_injective _ φ.injective]
  by_cases hx₀ : x₀ ∈ univVerts G
  · have hx₀' : φ x₀ ∈ univVerts H := image_univVerts φ ▸ ⟨x₀, hx₀, rfl⟩
    have hCG := twinClass_eq_univVerts_iff.mpr hx₀
    have hCH := twinClass_eq_univVerts_iff.mpr hx₀'
    have hUcard : (univVerts G).ncard = (univVerts H).ncard := by
      rw [← image_univVerts φ, Set.ncard_image_of_injective _ φ.injective]
    rcases univVerts_eq_singleton_or_pair_of_not_isCyclic hncG with h1G | ⟨zG, hzG_ord, h2G, -⟩
    · rcases univVerts_eq_singleton_or_pair_of_not_isCyclic hncH with h1H | ⟨zH, hzH_ord, h2H, -⟩
      · have hmemG : ∀ u : twinClass G x₀, u.val = 1 := fun u ↦
          Set.mem_singleton_iff.mp ((Set.ext_iff.mp (hCG.trans h1G) u.val).mp u.property)
        have hmemH : ∀ v : twinClass H (φ x₀), v.val = 1 := fun v ↦
          Set.mem_singleton_iff.mp ((Set.ext_iff.mp (hCH.trans h1H) v.val).mp v.property)
        exact ⟨⟨fun _ ↦ ⟨1, hCH.symm ▸ one_mem_univVerts⟩,
          fun _ ↦ ⟨1, hCG.symm ▸ one_mem_univVerts⟩,
          fun u ↦ Subtype.ext (hmemG u).symm, fun v ↦ Subtype.ext (hmemH v).symm⟩, fun u v ↦ by
            rw [hmemG u, hmemG v]
            exact iff_of_false not_directedPowerGraph_adj_one_left
              not_directedPowerGraph_adj_one_left⟩
      · have hzH1 : zH ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hzH_ord; omega
        rw [h1G, h2H, Set.ncard_singleton, Set.ncard_pair hzH1.symm] at hUcard; omega
    · rcases univVerts_eq_singleton_or_pair_of_not_isCyclic hncH with h1H | ⟨zH, hzH_ord, h2H, -⟩
      · have hzG1 : zG ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hzG_ord; omega
        rw [h2G, h1H, Set.ncard_pair hzG1.symm, Set.ncard_singleton] at hUcard; omega
      · have hzG1 : zG ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hzG_ord; omega
        have hzH1 : zH ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hzH_ord; omega
        have hcasesG : ∀ u : twinClass G x₀, u.val = 1 ∨ u.val = zG := fun u ↦
          (Set.ext_iff.mp (hCG.trans h2G) u.val).mp u.property
        have hcasesH : ∀ v : twinClass H (φ x₀), v.val = 1 ∨ v.val = zH := fun v ↦
          (Set.ext_iff.mp (hCH.trans h2H) v.val).mp v.property
        let f : twinClass G x₀ ≃ twinClass H (φ x₀) :=
          ⟨fun u ↦ if u.val = 1 then ⟨1, hCH.symm ▸ one_mem_univVerts⟩
              else ⟨zH, hCH.symm ▸ h2H.symm ▸ .inr rfl⟩,
           fun v ↦ if v.val = 1 then ⟨1, hCG.symm ▸ one_mem_univVerts⟩
              else ⟨zG, hCG.symm ▸ h2G.symm ▸ .inr rfl⟩,
           fun u ↦ Subtype.ext (by rcases hcasesG u with h | h <;> simp [h, hzH1, hzG1]),
           fun v ↦ Subtype.ext (by rcases hcasesH v with h | h <;> simp [h, hzH1, hzG1])⟩
        exact ⟨f, fun u v ↦ by
          rcases hcasesG u with hu | hu <;> rcases hcasesG v with hv | hv <;>
            simp [f, hu, hv, hzG1, hzH1]⟩
  · have hx₀' := not_mem_univVerts_map φ hx₀
    obtain ⟨y, hy, hymax⟩ := exists_max_orderOf_in_twinClass x₀
    obtain ⟨y', hy', hy'max⟩ := exists_max_orderOf_in_twinClass (φ x₀)
    have hord_eq : orderOf y' = orderOf y := by
      rw [orderOf_max_eq_ncard_sum hncG hx₀ hy hymax,
        orderOf_max_eq_ncard_sum hncH hx₀' hy' hy'max,
        ← image_belowClass φ hx₀, Set.ncard_image_of_injective _ φ.injective,
        ← image_twinClass φ, Set.ncard_image_of_injective _ φ.injective,
        ← image_univVerts φ, Set.ncard_image_of_injective _ φ.injective]
    rcases twinClass_simple_or_compound hx₀ hy hymax with
        ⟨hC_set, hC_card⟩ | ⟨p, r, s, hp, hr1, hrlts, hy_ord, hC_set, hC_card, hC_tot⟩
    · rcases twinClass_simple_or_compound hx₀' hy' hy'max with
          ⟨hC'_set, -⟩ | ⟨-, -, -, -, -, -, -, -, -, hC'_tot⟩
      · let f := equivOfFiniteNatCardEq
          (by rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard_eq] :
            Nat.card (twinClass G x₀) = Nat.card (twinClass H (φ x₀)))
        refine ⟨f, fun u v ↦ ?_⟩
        have hzG : ∀ a : twinClass G x₀, Subgroup.zpowers a.val = Subgroup.zpowers y := fun a ↦
          let ha := (Set.ext_iff.mp hC_set a.val).mp a.property
          zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr ha.1) ha.2.ge
        have hzH : ∀ a : twinClass H (φ x₀), Subgroup.zpowers a.val = Subgroup.zpowers y' :=
          fun a ↦ let ha := (Set.ext_iff.mp hC'_set a.val).mp a.property
            zpowers_eq_of_le_of_orderOf_le (Subgroup.zpowers_le.mpr ha.1) ha.2.ge
        have hv_mem : v.val ∈ Subgroup.zpowers u.val :=
          (hzG u).symm ▸ (hzG v) ▸ Subgroup.mem_zpowers v.val
        have hfv_mem : (f v).val ∈ Subgroup.zpowers (f u).val :=
          (hzH (f u)).symm ▸ (hzH (f v)) ▸ Subgroup.mem_zpowers (f v).val
        rw [directedPowerGraph_adj, directedPowerGraph_adj,
          eq_true hv_mem, eq_true hfv_mem, and_true, and_true]
        exact ⟨fun hne h ↦ hne (congrArg Subtype.val (f.injective (Subtype.ext h))),
          fun hne h ↦ hne (congrArg Subtype.val (congrArg f (Subtype.ext h)))⟩
      · exfalso; rw [hord_eq, ← hcard_eq, hC_card] at hC'_tot; exact lt_irrefl _ hC'_tot
    · rcases twinClass_simple_or_compound hx₀' hy' hy'max with
          ⟨-, hC'_card⟩ | ⟨p', r', s', hp', hr1', hrlts', hy'_ord, hC'_set, hC'_card, -⟩
      · exfalso; rw [hord_eq, ← hcard_eq] at hC'_card; omega
      · have hps_eq : p ^ s = p' ^ s' := by rw [← hy_ord, ← hy'_ord, hord_eq]
        obtain rfl : p = p' :=
          (prime_eq_of_dvd_prime_pow hp' hp (hps_eq ▸ dvd_pow_self p' (by omega))).symm
        obtain rfl : s = s' := Nat.pow_right_injective hp.one_lt hps_eq
        obtain rfl : r = r' := by
          have : p ^ s - p ^ (r - 1) = p ^ s - p ^ (r' - 1) := by
            rw [← hC_card, ← hC'_card, hcard_eq]
          have := Nat.pow_le_pow_right hp.pos (show r - 1 ≤ s by omega)
          have := Nat.pow_le_pow_right hp.pos (show r' - 1 ≤ s by omega)
          have := Nat.pow_right_injective hp.one_lt (show p ^ (r' - 1) = p ^ (r - 1) by omega)
          omega
        let e : ∀ d : ℕ, {u : twinClass G x₀ // orderOf u.val = d} ≃
            {v : twinClass H (φ x₀) // orderOf v.val = d} := fun d ↦ equivOfFiniteNatCardEq
          (by rw [card_annulus_slice hy_ord hC_set, card_annulus_slice hy'_ord hC'_set])
        let f : twinClass G x₀ ≃ twinClass H (φ x₀) :=
          (Equiv.sigmaFiberEquiv (fun u : twinClass G x₀ ↦ orderOf u.val)).symm.trans
            ((Equiv.sigmaCongrRight e).trans
              (Equiv.sigmaFiberEquiv (fun v : twinClass H (φ x₀) ↦ orderOf v.val)))
        refine ⟨f, fun u v ↦ ?_⟩
        simp only [directedPowerGraph_adj]
        refine and_congr
          ⟨fun hne h ↦ hne (congrArg Subtype.val (f.injective (Subtype.ext h))),
           fun hne h ↦ hne (congrArg Subtype.val (congrArg f (Subtype.ext h)))⟩ ?_
        have hmemG : v.val ∈ Subgroup.zpowers u.val ↔ orderOf v.val ∣ orderOf u.val :=
          ⟨orderOf_dvd_of_mem_zpowers,
           mem_zpowers_of_orderOf_dvd_zpowers (hymax v.val v.property).1 (hymax u.val u.property).1⟩
        have hmemH : (f v).val ∈ Subgroup.zpowers (f u).val ↔
            orderOf (f v).val ∣ orderOf (f u).val :=
          ⟨orderOf_dvd_of_mem_zpowers,
           mem_zpowers_of_orderOf_dvd_zpowers (hy'max (f v).val (f v).property).1 (hy'max
               (f u).val (f u).property).1⟩
        have hf_ord : ∀ a : twinClass G x₀, orderOf (f a).val = orderOf a.val := fun a ↦
          (e (orderOf a.val) ⟨a, rfl⟩).property
        rw [hmemG, hmemH, hf_ord u, hf_ord v]

private lemma not_directedPowerGraph_adj_of_univVerts [Finite G] (hnc : ¬ IsCyclic G) {a b : G}
    (ha : a ∈ univVerts G) (hb : b ∉ univVerts G) :
    ¬ (directedPowerGraph G).Adj a b := fun hadj ↦ by
  by_cases ha1 : a = 1
  · exact not_directedPowerGraph_adj_one_left (ha1 ▸ hadj)
  · rcases univVerts_eq_singleton_or_pair_of_not_isCyclic hnc with h1 | ⟨z, hz, h2, -⟩
    · exact ha1 (Set.mem_singleton_iff.mp (h1 ▸ ha))
    · exact hb (h2.symm ▸ (mem_zpowers_iff_of_orderOf_eq_two hz).mp
        ((h2 ▸ ha).resolve_left ha1 ▸ hadj.2))

private lemma directedPowerGraph_adj_iff_classGt [Finite G] {a b : G}
    (ha : a ∉ univVerts G) (hb : b ∉ univVerts G) (hne : twinClass G a ≠ twinClass G b)
    (hadj : (powerGraph G).Adj a b) :
    (directedPowerGraph G).Adj a b ↔ ClassGt G (twinClass G a) (twinClass G b) := by
  rcases classGt_or_classGt_of_adj ha hb hne hadj with hgt | hlt
  · exact iff_of_true ⟨hadj.1, (hgt a (self_mem_twinClass a) b (self_mem_twinClass b)).1⟩ hgt
  · exact iff_of_false
      (fun hd ↦ (hlt b (self_mem_twinClass b) a (self_mem_twinClass a)).2 hd.2)
      (fun hgt ↦ (hlt b (self_mem_twinClass b) a (self_mem_twinClass a)).2
        (hgt a (self_mem_twinClass a) b (self_mem_twinClass b)).1)

/-- **Cameron's Theorem (2010)**: if two finite groups `G` and `H` have isomorphic undirected
power graphs `Group.powerGraph G ≃g Group.powerGraph H`, then their directed power graphs
`Group.directedPowerGraph G` and `Group.directedPowerGraph H` are isomorphic. -/
theorem nonempty_directedPowerGraphIso_of_powerGraphIso [Finite G] [Finite H]
    (φ : powerGraph G ≃g powerGraph H) :
    Nonempty ((directedPowerGraph G).Iso (directedPowerGraph H)) := by
  classical
  have hUcard : (univVerts G).ncard = (univVerts H).ncard := by
    rw [← image_univVerts φ, Set.ncard_image_of_injective _ φ.injective]
  have hcyc_iff : IsCyclic G ↔ IsCyclic H := by
    by_cases htopG : univVerts G = Set.univ
    · have htopH : univVerts H = Set.univ := by
        rw [← image_univVerts φ, htopG, Set.image_univ_of_surjective φ.surjective]
      exact iff_of_true (powerGraph_eq_top_iff.mp (univVerts_eq_univ_iff.mp htopG)).1
        (powerGraph_eq_top_iff.mp (univVerts_eq_univ_iff.mp htopH)).1
    · have htopH : univVerts H ≠ Set.univ := fun h ↦ htopG (Set.image_injective.mpr φ.injective
        (by rw [image_univVerts φ, h, Set.image_univ_of_surjective φ.surjective]))
      refine ⟨fun _ ↦ by_contra fun hncH ↦ ?_, fun _ ↦ by_contra fun hncG ↦ ?_⟩
      · have := three_le_ncard_univVerts_of_isCyclic htopG
        have := ncard_univVerts_le_two_of_not_isCyclic hncH; omega
      · have := ncard_univVerts_le_two_of_not_isCyclic hncG
        have := three_le_ncard_univVerts_of_isCyclic htopH; omega
  by_cases hcycG : IsCyclic G
  · have : IsCyclic H := hcyc_iff.mp hcycG
    obtain ⟨e⟩ := mulEquiv_of_isCyclic_of_natCard_eq (Nat.card_congr φ.toEquiv)
    exact ⟨e.directedPowerGraphIso⟩
  · have hncH : ¬ IsCyclic H := mt hcyc_iff.mpr hcycG
    let ClsG := {S : Set G // ∃ x, S = twinClass G x}
    let ClsH := {S : Set H // ∃ y, S = twinClass H y}
    let clsG : G → ClsG := fun x ↦ ⟨twinClass G x, ⟨x, rfl⟩⟩
    let clsH : H → ClsH := fun y ↦ ⟨twinClass H y, ⟨y, rfl⟩⟩
    let clsMap : ClsG ≃ ClsH :=
      ⟨fun C ↦ ⟨φ '' C.val, let ⟨x, hx⟩ := C.property; ⟨φ x, by rw [hx, image_twinClass φ]⟩⟩,
       fun D ↦ ⟨φ.symm '' D.val, let ⟨y, hy⟩ := D.property; ⟨φ.symm y, by
         have h1 : φ '' twinClass G (φ.symm y) = D.val := by
           rw [image_twinClass φ, φ.apply_symm_apply, hy]
         rw [← h1, Set.image_image]; ext x; simp⟩⟩,
       fun C ↦ Subtype.ext (by dsimp only; rw [Set.image_image]; ext x; simp),
       fun D ↦ Subtype.ext (by dsimp only; rw [Set.image_image]; ext y; simp)⟩
    let fClass : ∀ C : ClsG, {x : G // clsG x = C} ≃ {y : H // clsH y = clsMap C} := fun C ↦
      let x₀ := C.property.choose; let hx₀ : C.val = twinClass G x₀ := C.property.choose_spec
      let eL : {x : G // clsG x = C} ≃ twinClass G x₀ :=
        ⟨fun x ↦ ⟨x.val, (hx₀ ▸ congrArg Subtype.val x.property) ▸ self_mem_twinClass x.val⟩,
         fun x ↦ ⟨x.val, Subtype.ext ((twinClass_eq_of_mem x.property).trans hx₀.symm)⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      let eR : twinClass H (φ x₀) ≃ {y : H // clsH y = clsMap C} :=
        ⟨fun y ↦ ⟨y.val, Subtype.ext (by
          change twinClass H y.val = φ '' C.val; rw [hx₀, image_twinClass φ]
          exact twinClass_eq_of_mem y.property)⟩,
         fun y ↦ ⟨y.val, by
          have h := congrArg Subtype.val y.property; change twinClass H y.val = φ '' C.val at h
          rw [hx₀, image_twinClass φ] at h; exact h ▸ self_mem_twinClass y.val⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      eL.trans ((exists_twinClass_directed_equiv hcycG hncH φ x₀).choose.trans eR)
    let ψ : G ≃ H := (Equiv.sigmaFiberEquiv clsG).symm.trans
      ((Equiv.sigmaCongr clsMap fClass).trans (Equiv.sigmaFiberEquiv clsH))
    have hψ_twin : ∀ x : G, twinClass H (ψ x) = twinClass H (φ x) := fun x ↦ by
      have h := congrArg Subtype.val (fClass (clsG x) ⟨x, rfl⟩).property
      change twinClass H (ψ x) = φ '' twinClass G x at h; rwa [image_twinClass φ] at h
    have hψ_univ : ∀ x : G, ψ x ∈ univVerts H ↔ x ∈ univVerts G := fun x ↦ by
      rw [← twinClass_eq_univVerts_iff, hψ_twin x, twinClass_eq_univVerts_iff, ← image_univVerts φ]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ φ.injective hux ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hψ_same : ∀ u v : G, twinClass G u = twinClass G v →
        ((directedPowerGraph G).Adj u v ↔ (directedPowerGraph H).Adj (ψ u) (ψ v)) := by
      intro u v hsame
      have hcast : ∀ (C D : ClsG) (hD : D = C) (a : {x : G // clsG x = D}),
          (fClass D a).val = (fClass C ⟨a.val, a.property.trans hD⟩).val := by rintro _ _ rfl _; rfl
      have hψv : ψ v = (fClass (clsG u) ⟨v, Subtype.ext hsame.symm⟩).val :=
        hcast (clsG u) (clsG v) (Subtype.ext hsame.symm) ⟨v, rfl⟩
      change (directedPowerGraph G).Adj u v ↔
        (directedPowerGraph H).Adj (fClass (clsG u) ⟨u, rfl⟩).val (ψ v)
      rw [hψv]; set C := clsG u; set x₀ := C.property.choose; have hx₀ := C.property.choose_spec
      have hv_mem : v ∈ twinClass G x₀ := by
        rw [← hx₀]; change v ∈ twinClass G u; rw [hsame]; exact self_mem_twinClass v
      exact (exists_twinClass_directed_equiv hcycG hncH φ x₀).choose_spec
        ⟨u, hx₀ ▸ self_mem_twinClass u⟩ ⟨v, hv_mem⟩
    refine ⟨⟨ψ, fun {u v} ↦ ?_⟩⟩
    by_cases hsame : twinClass G u = twinClass G v
    · exact (hψ_same u v hsame).symm
    · by_cases huU : u ∈ univVerts G
      · have hvU : v ∉ univVerts G := fun hvU ↦ hsame
          ((twinClass_eq_univVerts_iff.mpr huU).trans (twinClass_eq_univVerts_iff.mpr hvU).symm)
        exact iff_of_false (not_directedPowerGraph_adj_of_univVerts hncH ((hψ_univ u).mpr huU)
            (fun h ↦ hvU ((hψ_univ v).mp h)))
          (not_directedPowerGraph_adj_of_univVerts hcycG huU hvU)
      · by_cases hvU : v ∈ univVerts G
        · have hψuU : ψ u ∉ univVerts H := fun h ↦ huU ((hψ_univ u).mp h)
          have hψvU : ψ v ∈ univVerts H := (hψ_univ v).mpr hvU
          exact iff_of_true
            ⟨fun h ↦ hψuU (h ▸ hψvU), univVerts_subset_zpowers_of_not_mem hncH hψuU hψvU⟩
            ⟨fun h ↦ huU (h ▸ hvU), univVerts_subset_zpowers_of_not_mem hcycG huU hvU⟩
        · have hψuU : ψ u ∉ univVerts H := fun h ↦ huU ((hψ_univ u).mp h)
          have hψvU : ψ v ∉ univVerts H := fun h ↦ hvU ((hψ_univ v).mp h)
          have hneH : twinClass H (ψ u) ≠ twinClass H (ψ v) := by
            rw [hψ_twin u, hψ_twin v, ← image_twinClass φ, ← image_twinClass φ]
            exact fun h ↦ hsame (Set.image_injective.mpr φ.injective h)
          by_cases hadjG : (powerGraph G).Adj u v
          · have hadjH : (powerGraph H).Adj (ψ u) (ψ v) :=
              adj_of_mem_twinClass_of_adj (by rw [← hψ_twin u, ← hψ_twin v]; exact hneH)
                (φ.map_rel_iff.mpr hadjG)
                (hψ_twin u ▸ self_mem_twinClass (ψ u)) (hψ_twin v ▸ self_mem_twinClass (ψ v))
            rw [directedPowerGraph_adj_iff_classGt hψuU hψvU hneH hadjH,
              directedPowerGraph_adj_iff_classGt huU hvU hsame hadjG,
              hψ_twin u, hψ_twin v, classGt_image_iff φ huU hvU hsame hadjG]
          · have hnotH : ¬ (powerGraph H).Adj (ψ u) (ψ v) := fun hadjH ↦
              hadjG (φ.map_rel_iff.mp (adj_of_mem_twinClass_of_adj hneH hadjH
                (hψ_twin u ▸ self_mem_twinClass (φ u)) (hψ_twin v ▸ self_mem_twinClass (φ v))))
            exact iff_of_false (fun h ↦ hnotH ⟨h.1, .inr h.2⟩) (fun h ↦ hadjG ⟨h.1, .inr h.2⟩)

end Cameron

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness on `Multiplicative (ZMod 4)`: the directed power graph has an arc from the
generator `1` to the element `2` of order `2`, and no reverse arc from `2` to `1`. -/
theorem directedPowerGraph_adj_zmod_four :
    (directedPowerGraph (Multiplicative (ZMod 4))).Adj
        (Multiplicative.ofAdd (1 : ZMod 4)) (Multiplicative.ofAdd (2 : ZMod 4)) ∧
      ¬ (directedPowerGraph (Multiplicative (ZMod 4))).Adj
        (Multiplicative.ofAdd (2 : ZMod 4)) (Multiplicative.ofAdd (1 : ZMod 4)) := by
  refine ⟨⟨by decide, Subgroup.mem_zpowers_iff.mpr ⟨(2 : ℤ), by
    change Multiplicative.ofAdd ((2 : ℤ) • (1 : ZMod 4)) = Multiplicative.ofAdd (2 : ZMod 4)
    decide⟩⟩, fun ⟨_, hmem⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have h1 : (k : ZMod 4) * (2 : ZMod 4) = (1 : ZMod 4) := by
    simpa [← ofAdd_zsmul, zsmul_eq_mul] using congrArg Multiplicative.toAdd hk
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_mul] at h2; change ((k : ZMod 4).val * 2) % 4 = 1 at h2; omega

/-- Concrete witness on `DihedralGroup 4`: there is a directed arc from the rotation `r 1` to
`r 2`, whereas no directed arc goes from the reflection `sr 0` to `r 2`. -/
theorem not_directedPowerGraph_adj_dihedral_four :
    (directedPowerGraph (DihedralGroup 4)).Adj (DihedralGroup.r 1) (DihedralGroup.r 2) ∧
      ¬ (directedPowerGraph (DihedralGroup 4)).Adj (DihedralGroup.sr 0) (DihedralGroup.r 2) := by
  refine ⟨⟨by decide, Subgroup.mem_zpowers_iff.mpr ⟨(2 : ℤ), by
    change (DihedralGroup.r (1 : ZMod 4)) ^ (2 : ℕ) = DihedralGroup.r 2
    rw [sq, DihedralGroup.r_mul_r]; decide⟩⟩, fun ⟨_, hmem⟩ ↦ ?_⟩
  have hord : orderOf (DihedralGroup.sr (0 : ZMod 4)) = 2 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by rw [sq, DihedralGroup.sr_mul_sr]; decide, fun m hm hmlt ↦ ?_⟩
    obtain rfl : m = 1 := by omega
    rw [pow_one]; decide
  rcases (mem_zpowers_iff_of_orderOf_eq_two hord).mp hmem with h1 | h2
  · exact (by decide : DihedralGroup.r (2 : ZMod 4) ≠ 1) h1
  · exact (by decide : DihedralGroup.r (2 : ZMod 4) ≠ DihedralGroup.sr 0) h2

end Witnesses

end Group
