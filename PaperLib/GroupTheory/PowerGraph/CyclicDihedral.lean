module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Proper Power Graphs and Structure of Cyclic and Dihedral Power Graphs

This module develops `Group.properPowerGraph G`, the order-divisibility adjacency criterion and
Mehranian–Gholami–Ashrafi generalized-join decomposition of power graphs and proper power graphs of
finite cyclic groups, and the structure and extended metric of `Group.powerGraph (DihedralGroup n)`.

## Main declarations

- `Group.properPowerGraph`, `MulEquiv.properPowerGraphIso`,
  `Group.connected_properPowerGraph_of_isCyclic`, `Group.edist_properPowerGraph_le_two_of_isCyclic`.
- `Group.mem_zpowers_iff_orderOf_dvd`, `Group.powerGraph_adj_iff_orderOf_dvd`,
  `Group.ncard_orderOf_eq_totient`, `Group.ncard_one_union_orderOf_eq_card`.
- `Nat.nontrivialDivisors`, `Nat.card_nontrivialDivisors`, `Nat.divisorJoinBase`,
  `Nat.cyclicPowerFiberSize`, `Nat.properCyclicPowerFiberSize`.
- `Group.cyclicPowerPartition`, `Group.isModularPartition_cyclicPowerPartition`,
  `Group.powerGraphIsoSubst`, `Group.cyclicPowerGraphIsoSubst`,
  `Group.properCyclicPowerPartition`, `Group.isModularPartition_properCyclicPowerPartition`,
  `Group.properPowerGraphIsoSubst`, `Group.properCyclicPowerGraphIsoSubst`.
- `DihedralGroup.isMaximalInvolution_sr`, `DihedralGroup.powerGraph_adj_sr_left`,
  `DihedralGroup.powerGraph_adj_r_iff`, `DihedralGroup.powerGraphRotationsIso`,
  `DihedralGroup.properPowerGraphRotationsIso`,
  `DihedralGroup.edist_powerGraph_r_eq_edist_properPowerGraph`.

## References

* Subarsha Banerjee, *The Szeged Index of Power Graph of Finite Groups*, arXiv:2510.25686 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped BigOperators

namespace Group
/-! ### Proper Power Graph and Extended Walk Metric -/
section ProperPowerGraph
variable {G : Type*} [Group G]

/-- In `Group.powerGraph G`, `edist u v = 2` iff `u ≠ v` and `u, v` are non-adjacent. -/
theorem edist_powerGraph_eq_two_iff {u v : G} :
    (powerGraph G).edist u v = 2 ↔ u ≠ v ∧ ¬ (powerGraph G).Adj u v := by
  rw [SimpleGraph.edist_eq_two_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨huv, hnadj⟩ ↦ ⟨huv, hnadj, 1, ?_⟩⟩
  exact (powerGraph G).mem_commonNeighbors.mpr
    ⟨powerGraph_adj_one_right.mpr fun h ↦ hnadj (h ▸ powerGraph_adj_one_left.mpr (h ▸ huv).symm),
      powerGraph_adj_one_right.mpr fun h ↦ hnadj (h ▸ powerGraph_adj_one_right.mpr (h ▸ huv))⟩

variable (G) in
/-- Every pair of vertices in `Group.powerGraph G` has extended distance at most `2`. -/
theorem edist_powerGraph_le_two (u v : G) : (powerGraph G).edist u v ≤ 2 := by
  rcases eq_or_ne u v with rfl | huv; · simp
  by_cases hadj : (powerGraph G).Adj u v
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; decide
  · rw [edist_powerGraph_eq_two_iff.mpr ⟨huv, hadj⟩]

variable (G) in
/-- The *proper power graph* of `G`: the subgraph of `Group.powerGraph G` on `{x // x ≠ 1}`. -/
def properPowerGraph : SimpleGraph {x : G // x ≠ 1} := (powerGraph G).induce {x : G | x ≠ 1}

variable (G) in
/-- Definitional unfolding of `Group.properPowerGraph`. -/
lemma properPowerGraph_def : properPowerGraph G = (powerGraph G).induce {x : G | x ≠ 1} := rfl

/-- Adjacency in `Group.properPowerGraph G` agrees with adjacency in `Group.powerGraph G`. -/
@[simp, grind =] theorem properPowerGraph_adj {u v : {x : G // x ≠ 1}} :
    (properPowerGraph G).Adj u v ↔ (powerGraph G).Adj u.val v.val := Iff.rfl

/-- In a nontrivial group `G`, any generator `g` (`Subgroup.zpowers g = ⊤`) satisfies `g ≠ 1`. -/
theorem ne_one_of_zpowers_eq_top [Nontrivial G] {g : G} (hg : Subgroup.zpowers g = ⊤) : g ≠ 1 := by
  rintro rfl; exact bot_ne_top (Subgroup.zpowers_one_eq_bot.symm.trans hg)

/-- Any cyclic generator `g` (`Subgroup.zpowers g = ⊤`) of a nontrivial group `G` dominates every
other vertex in `Group.properPowerGraph G` on the left. -/
theorem properPowerGraph_adj_of_zpowers_eq_top_left [Nontrivial G] {g : G}
    (hg : Subgroup.zpowers g = ⊤) (u : {x : G // x ≠ 1}) :
    (properPowerGraph G).Adj ⟨g, ne_one_of_zpowers_eq_top hg⟩ u ↔
      u ≠ ⟨g, ne_one_of_zpowers_eq_top hg⟩ := by
  rw [properPowerGraph_adj, powerGraph_adj, ne_eq, ← Subtype.ext_iff]
  exact ⟨fun h ↦ Ne.symm h.1, fun hne ↦ ⟨hne.symm, Or.inr (hg.symm ▸ Subgroup.mem_top u.val)⟩⟩

/-- Any cyclic generator `g` (`Subgroup.zpowers g = ⊤`) of a nontrivial group `G` dominates every
other vertex in `Group.properPowerGraph G` on the right. -/
theorem properPowerGraph_adj_of_zpowers_eq_top_right [Nontrivial G] {g : G}
    (hg : Subgroup.zpowers g = ⊤) (u : {x : G // x ≠ 1}) :
    (properPowerGraph G).Adj u ⟨g, ne_one_of_zpowers_eq_top hg⟩ ↔
      u ≠ ⟨g, ne_one_of_zpowers_eq_top hg⟩ := by
  rw [SimpleGraph.adj_comm, properPowerGraph_adj_of_zpowers_eq_top_left hg u]

variable (G) in
/-- For any nontrivial cyclic group `G`, `Group.properPowerGraph G` is connected. -/
theorem connected_properPowerGraph_of_isCyclic [Nontrivial G] [IsCyclic G] :
    (properPowerGraph G).Connected := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  let g₀ : {x : G // x ≠ 1} := ⟨g, ne_one_of_zpowers_eq_top hg⟩
  have : Nonempty {x : G // x ≠ 1} := ⟨g₀⟩
  have hreach (w : {x : G // x ≠ 1}) : (properPowerGraph G).Reachable w g₀ :=
    (eq_or_ne w g₀).elim (fun h ↦ h ▸ .refl _)
      fun hne ↦ ((properPowerGraph_adj_of_zpowers_eq_top_right hg w).mpr hne).reachable
  exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

/-- In `Group.properPowerGraph G` of a nontrivial cyclic group `G`, `edist u v = 2` iff `u ≠ v` and
`u, v` are non-adjacent. -/
theorem edist_properPowerGraph_eq_two_iff_of_isCyclic [Nontrivial G] [IsCyclic G]
    {u v : {x : G // x ≠ 1}} :
    (properPowerGraph G).edist u v = 2 ↔ u ≠ v ∧ ¬ (properPowerGraph G).Adj u v := by
  rw [SimpleGraph.edist_eq_two_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨huv, hnadj⟩ ↦ ⟨huv, hnadj, ?_⟩⟩
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  let g₀ : {x : G // x ≠ 1} := ⟨g, ne_one_of_zpowers_eq_top hg⟩
  have hug : u ≠ g₀ := by
    rintro rfl; exact hnadj ((properPowerGraph_adj_of_zpowers_eq_top_left hg v).mpr huv.symm)
  have hvg : v ≠ g₀ := by
    rintro rfl; exact hnadj ((properPowerGraph_adj_of_zpowers_eq_top_right hg u).mpr huv)
  exact ⟨g₀, (properPowerGraph G).mem_commonNeighbors.mpr
    ⟨(properPowerGraph_adj_of_zpowers_eq_top_right hg u).mpr hug,
      (properPowerGraph_adj_of_zpowers_eq_top_right hg v).mpr hvg⟩⟩

variable (G) in
/-- Every pair of vertices in `Group.properPowerGraph G` of a nontrivial cyclic group `G` has
extended distance at most `2`. -/
theorem edist_properPowerGraph_le_two_of_isCyclic [Nontrivial G] [IsCyclic G]
    (u v : {x : G // x ≠ 1}) : (properPowerGraph G).edist u v ≤ 2 := by
  rcases eq_or_ne u v with rfl | huv; · simp
  by_cases hadj : (properPowerGraph G).Adj u v
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; decide
  · rw [edist_properPowerGraph_eq_two_iff_of_isCyclic.mpr ⟨huv, hadj⟩]

end ProperPowerGraph
end Group

namespace MulEquiv
section ProperPowerGraphIso
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A group isomorphism `e : G ≃* H` induces an isomorphism of proper power graphs. -/
def properPowerGraphIso (e : G ≃* H) : Group.properPowerGraph G ≃g Group.properPowerGraph H where
  toFun x := ⟨e x.val, (map_ne_one_iff e).mpr x.property⟩
  invFun y := ⟨e.symm y.val, (map_ne_one_iff e.symm).mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := fun {_ _} ↦ e.powerGraphIso.map_rel_iff

/-- Definitional expansion of `MulEquiv.properPowerGraphIso`. -/
lemma properPowerGraphIso_def (e : G ≃* H) :
    (e.properPowerGraphIso : {x : G // x ≠ 1} → {y : H // y ≠ 1}) =
      fun x ↦ ⟨e x.val, (map_ne_one_iff e).mpr x.property⟩ := rfl

/-- Evaluation of `MulEquiv.properPowerGraphIso`. -/
@[simp, grind =] theorem properPowerGraphIso_apply (e : G ≃* H) (x : {x : G // x ≠ 1}) :
    e.properPowerGraphIso x = ⟨e x.val, (map_ne_one_iff e).mpr x.property⟩ := rfl

/-- Evaluation of `(MulEquiv.properPowerGraphIso e).symm`. -/
@[simp, grind =] theorem properPowerGraphIso_symm_apply (e : G ≃* H) (y : {y : H // y ≠ 1}) :
    e.properPowerGraphIso.symm y = ⟨e.symm y.val, (map_ne_one_iff e.symm).mpr y.property⟩ := rfl

/-- Identity functoriality of `MulEquiv.properPowerGraphIso`. -/
@[simp] theorem properPowerGraphIso_refl :
    (MulEquiv.refl G).properPowerGraphIso = SimpleGraph.Iso.refl := by ext; rfl

/-- Symmetry functoriality of `MulEquiv.properPowerGraphIso`. -/
@[simp] theorem properPowerGraphIso_symm (e : G ≃* H) :
    e.symm.properPowerGraphIso = e.properPowerGraphIso.symm := by ext; rfl

/-- Composition functoriality of `MulEquiv.properPowerGraphIso`. -/
@[simp] theorem properPowerGraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).properPowerGraphIso =
      e₁.properPowerGraphIso.trans e₂.properPowerGraphIso := by ext; rfl

end ProperPowerGraphIso
end MulEquiv

/-! ### Order-Divisibility Adjacency and Nontrivial Proper Divisors -/
namespace Group
section OrderDivisibility
variable {G : Type*} [Group G]

private lemma orderOf_dvd_of_mem_zpowers {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  exact orderOf_pow_natAbs v k ▸ orderOf_pow_dvd k.natAbs

/-- In a finite cyclic group `G`, `u ∈ Subgroup.zpowers v` iff `orderOf u ∣ orderOf v`. -/
theorem mem_zpowers_iff_orderOf_dvd [Finite G] [IsCyclic G] {u v : G} :
    u ∈ Subgroup.zpowers v ↔ orderOf u ∣ orderOf v := by
  refine ⟨orderOf_dvd_of_mem_zpowers, fun hdvd ↦ ?_⟩
  classical
  have : Fintype G := Fintype.ofFinite G
  have hsub : (Subgroup.zpowers v : Set G).toFinset ⊆
      Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) := fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers (Set.mem_toFinset.mp ha))⟩
  have hcard : (Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1)).card ≤
      (Subgroup.zpowers v : Set G).toFinset.card :=
    (IsCyclic.card_pow_eq_one_le (orderOf_pos v)).trans_eq <| (Nat.card_zpowers v).symm.trans <| by
      rw [Nat.card_eq_fintype_card, Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu : u ∈ Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  rwa [← heq, Set.mem_toFinset] at hu

/-- In a finite cyclic group `G`, `u` and `v` are adjacent in `Group.powerGraph G` iff they are
distinct and one element's order divides the other's. -/
theorem powerGraph_adj_iff_orderOf_dvd [Finite G] [IsCyclic G] {u v : G} :
    (powerGraph G).Adj u v ↔ u ≠ v ∧ (orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u) := by
  simp only [powerGraph_adj, mem_zpowers_iff_orderOf_dvd]

/-- In a finite cyclic group `G`, `u` and `v` are adjacent in `Group.properPowerGraph G` iff they
are distinct and one element's order divides the other's. -/
theorem properPowerGraph_adj_iff_orderOf_dvd [Finite G] [IsCyclic G] {u v : {x : G // x ≠ 1}} :
    (properPowerGraph G).Adj u v ↔
      u ≠ v ∧ (orderOf u.val ∣ orderOf v.val ∨ orderOf v.val ∣ orderOf u.val) := by
  rw [properPowerGraph_adj, powerGraph_adj_iff_orderOf_dvd, ne_eq, ← Subtype.ext_iff]

/-- In a finite cyclic group `G`, `{x : G | orderOf x = d}` is a clique in `Group.powerGraph G`. -/
theorem isClique_powerGraph_orderOf_eq [Finite G] [IsCyclic G] (d : ℕ) :
    (powerGraph G).IsClique {x : G | orderOf x = d} := fun _ hu _ hv huv ↦
  powerGraph_adj_iff_orderOf_dvd.mpr ⟨huv, Or.inl (hu.symm ▸ hv.symm ▸ dvd_rfl)⟩

/-- In any finite group `G`, every element of `{1} ∪ {x : G | orderOf x = Nat.card G}` dominates
every distinct vertex in `Group.powerGraph G`. -/
theorem powerGraph_adj_of_mem_one_union_orderOf_eq_card [Finite G] {u v : G}
    (hu : u ∈ ({1} : Set G) ∪ {x : G | orderOf x = Nat.card G}) (huv : u ≠ v) :
    (powerGraph G).Adj u v :=
  hu.elim (fun h ↦ h ▸ powerGraph_adj_one_left.mpr (h ▸ huv).symm) fun huord ↦
    have htop : Subgroup.zpowers u = ⊤ :=
      (Subgroup.zpowers u).card_eq_iff_eq_top.mp ((Nat.card_zpowers u).trans huord)
    ⟨huv, Or.inr (htop.symm ▸ Subgroup.mem_top v)⟩

/-- In any finite group `G`, `{1} ∪ {x : G | orderOf x = Nat.card G}` is a clique of dominating
vertices in `Group.powerGraph G`. -/
theorem isClique_powerGraph_one_union_orderOf_eq_card [Finite G] :
    (powerGraph G).IsClique (({1} : Set G) ∪ {x : G | orderOf x = Nat.card G}) :=
  fun _ hu _ _ huv ↦ powerGraph_adj_of_mem_one_union_orderOf_eq_card hu huv

/-- In a finite cyclic group `G`, `{x : G | orderOf x = d}.ncard = d.totient` (`d ∣ Nat.card G`). -/
theorem ncard_orderOf_eq_totient [Finite G] [IsCyclic G] {d : ℕ} (hd : d ∣ Nat.card G) :
    {x : G | orderOf x = d}.ncard = d.totient := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hd' : d ∣ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
  have heq : {x : G | orderOf x = d}.toFinset = Finset.univ.filter (fun x : G ↦ orderOf x = d) := by
    ext x; simp
  rw [Set.ncard_eq_toFinset_card', heq, IsCyclic.card_orderOf_eq_totient hd']

/-- In a finite cyclic group `G` with `2 ≤ Nat.card G`, `{1} ∪ {x : G | orderOf x = Nat.card G}`
has cardinality `(Nat.card G).totient + 1`. -/
theorem ncard_one_union_orderOf_eq_card [Finite G] [IsCyclic G] (hn : 2 ≤ Nat.card G) :
    (({1} : Set G) ∪ {x : G | orderOf x = Nat.card G}).ncard = (Nat.card G).totient + 1 := by
  have hdisj : Disjoint ({1} : Set G) {x : G | orderOf x = Nat.card G} := by
    rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq, orderOf_one]; omega
  rw [Set.ncard_union_eq hdisj, Set.ncard_singleton, ncard_orderOf_eq_totient dvd_rfl, add_comm]

end OrderDivisibility
end Group

namespace Nat

section NontrivialDivisors

/-- The `Finset` of *nontrivial proper divisors* of `n : ℕ` (`n.properDivisors.erase 1`). -/
def nontrivialDivisors (n : ℕ) : Finset ℕ := n.properDivisors.erase 1

/-- Definitional unfolding of `Nat.nontrivialDivisors`. -/
lemma nontrivialDivisors_def (n : ℕ) : n.nontrivialDivisors = n.properDivisors.erase 1 := rfl

/-- Membership characterization for `Nat.nontrivialDivisors`. -/
@[simp, grind =] theorem mem_nontrivialDivisors {n d : ℕ} :
    d ∈ n.nontrivialDivisors ↔ d ∣ n ∧ 1 < d ∧ d < n := by
  rw [nontrivialDivisors, Finset.mem_erase, mem_properDivisors]
  refine ⟨fun ⟨hne1, hdvd, hlt⟩ ↦ ?_, fun ⟨hdvd, h1lt, hlt⟩ ↦ ⟨by omega, hdvd, hlt⟩⟩
  have hdpos : 0 < d := pos_of_dvd_of_pos hdvd (by omega)
  exact ⟨hdvd, by omega, hlt⟩

/-- `0` has no nontrivial proper divisors. -/
@[simp] theorem nontrivialDivisors_zero : (0 : ℕ).nontrivialDivisors = ∅ := by
  simp [nontrivialDivisors]

/-- `1` has no nontrivial proper divisors. -/
@[simp] theorem nontrivialDivisors_one : (1 : ℕ).nontrivialDivisors = ∅ := by
  simp [nontrivialDivisors]

/-- For `n > 1`, `n.nontrivialDivisors.card = n.divisors.card - 2`. -/
theorem card_nontrivialDivisors_eq_card_divisors_sub_two {n : ℕ} (hn : 1 < n) :
    n.nontrivialDivisors.card = n.divisors.card - 2 := by
  have hdiv : n.divisors.card = n.properDivisors.card + 1 := by
    rw [← insert_self_properDivisors (by omega),
      Finset.card_insert_of_notMem self_notMem_properDivisors]
  have hprop := Finset.card_erase_add_one (one_mem_properDivisors_iff_one_lt.mpr hn)
  rw [← nontrivialDivisors_def] at hprop; omega

/-- Divisor-count formula `(∏ p ∈ n.primeFactors, (n.factorization p + 1)) - 2` for `n > 1`. -/
theorem card_nontrivialDivisors {n : ℕ} (hn : 1 < n) :
    n.nontrivialDivisors.card = (∏ p ∈ n.primeFactors, (n.factorization p + 1)) - 2 := by
  rw [card_nontrivialDivisors_eq_card_divisors_sub_two hn, card_divisors (by omega)]

end NontrivialDivisors

section DivisorJoinBase

/-- The *divisor-join base graph* on `Fin (n.nontrivialDivisors.card + 1)`: vertex `0` is adjacent
to `i.succ` for all `i`, and `i.succ` is adjacent to `j.succ` (`i ≠ j`) iff one corresponding
nontrivial proper divisor divides the other. -/
def divisorJoinBase (n : ℕ) : SimpleGraph (Fin (n.nontrivialDivisors.card + 1)) where
  Adj := Fin.cases (Fin.cases False (fun _ ↦ True)) (fun i ↦ Fin.cases True (fun j ↦
    i ≠ j ∧ ((n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ) ∣
        n.nontrivialDivisors.orderEmbOfFin rfl j ∨
      (n.nontrivialDivisors.orderEmbOfFin rfl j : ℕ) ∣
        n.nontrivialDivisors.orderEmbOfFin rfl i)))
  symm := ⟨fun u v ↦ by
    induction u using Fin.cases <;> induction v using Fin.cases <;> simp [ne_comm, or_comm]⟩
  loopless := ⟨fun u ↦ by induction u using Fin.cases <;> simp⟩

/-- Definitional unfolding of adjacency in `Nat.divisorJoinBase`. -/
lemma divisorJoinBase_def (n : ℕ) :
    (divisorJoinBase n).Adj = Fin.cases (Fin.cases False (fun _ ↦ True))
      (fun i ↦ Fin.cases True (fun j ↦
        i ≠ j ∧ ((n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ) ∣
            n.nontrivialDivisors.orderEmbOfFin rfl j ∨
          (n.nontrivialDivisors.orderEmbOfFin rfl j : ℕ) ∣
            n.nontrivialDivisors.orderEmbOfFin rfl i))) := rfl

/-- Decidability of adjacency in `Nat.divisorJoinBase n`. -/
instance instDecidableRelDivisorJoinBaseAdj (n : ℕ) : DecidableRel (divisorJoinBase n).Adj :=
  fun u v ↦ by
    induction u using Fin.cases <;> induction v using Fin.cases
    · exact isFalse not_false
    · exact isTrue trivial
    · exact isTrue trivial
    · change Decidable (_ ∧ (_ ∨ _)); infer_instance

/-- Vertex `0` is adjacent to `i.succ` in `Nat.divisorJoinBase n`. -/
@[simp, grind .] theorem divisorJoinBase_adj_zero_succ (n : ℕ) (i : Fin n.nontrivialDivisors.card) :
    (divisorJoinBase n).Adj 0 i.succ := trivial

/-- Vertex `i.succ` is adjacent to `0` in `Nat.divisorJoinBase n`. -/
@[simp, grind .] theorem divisorJoinBase_adj_succ_zero (n : ℕ) (i : Fin n.nontrivialDivisors.card) :
    (divisorJoinBase n).Adj i.succ 0 := trivial

/-- Adjacency between `i.succ` and `j.succ` in `Nat.divisorJoinBase n`. -/
@[simp, grind =] theorem divisorJoinBase_adj_succ_succ {n : ℕ}
    {i j : Fin n.nontrivialDivisors.card} :
    (divisorJoinBase n).Adj i.succ j.succ ↔
      i ≠ j ∧ ((n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ) ∣
          n.nontrivialDivisors.orderEmbOfFin rfl j ∨
        (n.nontrivialDivisors.orderEmbOfFin rfl j : ℕ) ∣
          n.nontrivialDivisors.orderEmbOfFin rfl i) := Iff.rfl

/-- In `Nat.divisorJoinBase n`, `0` is adjacent to `v` iff `v ≠ 0`. -/
theorem divisorJoinBase_adj_zero_left {n : ℕ} {v : Fin (n.nontrivialDivisors.card + 1)} :
    (divisorJoinBase n).Adj 0 v ↔ v ≠ 0 := by induction v using Fin.cases <;> simp

/-- In `Nat.divisorJoinBase n`, `u` is adjacent to `0` iff `u ≠ 0`. -/
theorem divisorJoinBase_adj_zero_right {n : ℕ} {u : Fin (n.nontrivialDivisors.card + 1)} :
    (divisorJoinBase n).Adj u 0 ↔ u ≠ 0 := by induction u using Fin.cases <;> simp

/-- For `i < j`, `i.succ` and `j.succ` are adjacent in `Nat.divisorJoinBase n` iff the `i`-th
nontrivial proper divisor divides the `j`-th nontrivial proper divisor. -/
theorem divisorJoinBase_adj_succ_succ_of_lt {n : ℕ} {i j : Fin n.nontrivialDivisors.card}
    (hij : i < j) :
    (divisorJoinBase n).Adj i.succ j.succ ↔
      (n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ) ∣
        n.nontrivialDivisors.orderEmbOfFin rfl j := by
  rw [divisorJoinBase_adj_succ_succ, and_iff_right hij.ne]
  set emb := n.nontrivialDivisors.orderEmbOfFin rfl
  have hi_pos : 0 < emb i :=
    lt_trans zero_lt_one (mem_nontrivialDivisors.mp (Finset.orderEmbOfFin_mem _ rfl i)).2.1
  exact ⟨fun h ↦ h.elim id fun hji ↦ absurd (le_of_dvd hi_pos hji)
    (not_le_of_gt (emb.strictMono hij)), Or.inl⟩

/-- For every `n : ℕ`, `Nat.divisorJoinBase n` is connected. -/
theorem connected_divisorJoinBase (n : ℕ) : (divisorJoinBase n).Connected := by
  have h0 (w : Fin (n.nontrivialDivisors.card + 1)) : (divisorJoinBase n).Reachable w 0 := by
    induction w using Fin.cases with
    | zero => exact .refl 0
    | succ i => exact (divisorJoinBase_adj_succ_zero n i).reachable
  exact ⟨fun u v ↦ (h0 u).trans (h0 v).symm⟩

/-- Every pair of vertices in `Nat.divisorJoinBase n` has extended distance at most `2`. -/
theorem edist_divisorJoinBase_le_two (n : ℕ) (u v : Fin (n.nontrivialDivisors.card + 1)) :
    (divisorJoinBase n).edist u v ≤ 2 := by
  induction u using Fin.cases <;> induction v using Fin.cases
  · simp
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (divisorJoinBase_adj_zero_succ n _)]; decide
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (divisorJoinBase_adj_succ_zero n _)]; decide
  · exact (SimpleGraph.Walk.cons (divisorJoinBase_adj_succ_zero n _)
      (SimpleGraph.Walk.cons (divisorJoinBase_adj_zero_succ n _) SimpleGraph.Walk.nil)).edist_le

/-- Clique fiber sizes for the power graph of a cyclic group of order `n`. -/
def cyclicPowerFiberSize (n : ℕ) : Fin (n.nontrivialDivisors.card + 1) → ℕ :=
  Fin.cases (n.totient + 1) (fun i ↦ (n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ).totient)

/-- Definitional unfolding of `Nat.cyclicPowerFiberSize`. -/
lemma cyclicPowerFiberSize_def (n : ℕ) :
    cyclicPowerFiberSize n = Fin.cases (n.totient + 1)
      (fun i ↦ (n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ).totient) := rfl

/-- Evaluation of `Nat.cyclicPowerFiberSize` at `0`. -/
@[simp, grind =] theorem cyclicPowerFiberSize_zero (n : ℕ) :
    cyclicPowerFiberSize n 0 = n.totient + 1 := rfl

/-- Evaluation of `Nat.cyclicPowerFiberSize` at `i.succ`. -/
@[simp, grind =] theorem cyclicPowerFiberSize_succ (n : ℕ) (i : Fin n.nontrivialDivisors.card) :
    cyclicPowerFiberSize n i.succ = (n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ).totient := rfl

/-- Every fiber in `Nat.cyclicPowerFiberSize n` has positive cardinality. -/
theorem cyclicPowerFiberSize_pos (n : ℕ) (k : Fin (n.nontrivialDivisors.card + 1)) :
    0 < cyclicPowerFiberSize n k := by
  induction k using Fin.cases with
  | zero => simp
  | succ i => exact totient_pos.mpr (lt_trans zero_lt_one
      (mem_nontrivialDivisors.mp (Finset.orderEmbOfFin_mem _ rfl i)).2.1)

/-- Clique fiber sizes for the proper power graph of a cyclic group of order `n`. -/
def properCyclicPowerFiberSize (n : ℕ) : Fin (n.nontrivialDivisors.card + 1) → ℕ :=
  Fin.cases n.totient (fun i ↦ (n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ).totient)

/-- Definitional unfolding of `Nat.properCyclicPowerFiberSize`. -/
lemma properCyclicPowerFiberSize_def (n : ℕ) :
    properCyclicPowerFiberSize n = Fin.cases n.totient
      (fun i ↦ (n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ).totient) := rfl

/-- Evaluation of `Nat.properCyclicPowerFiberSize` at `0`. -/
@[simp, grind =] theorem properCyclicPowerFiberSize_zero (n : ℕ) :
    properCyclicPowerFiberSize n 0 = n.totient := rfl

/-- Evaluation of `Nat.properCyclicPowerFiberSize` at `i.succ`. -/
@[simp, grind =] theorem properCyclicPowerFiberSize_succ (n : ℕ)
    (i : Fin n.nontrivialDivisors.card) :
    properCyclicPowerFiberSize n i.succ =
      (n.nontrivialDivisors.orderEmbOfFin rfl i : ℕ).totient := rfl

/-- For `1 ≤ n`, every fiber in `Nat.properCyclicPowerFiberSize n` has positive cardinality. -/
theorem properCyclicPowerFiberSize_pos {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n.nontrivialDivisors.card + 1)) : 0 < properCyclicPowerFiberSize n k := by
  induction k using Fin.cases with
  | zero => exact totient_pos.mpr hn
  | succ i => exact totient_pos.mpr (lt_trans zero_lt_one
      (mem_nontrivialDivisors.mp (Finset.orderEmbOfFin_mem _ rfl i)).2.1)

end DivisorJoinBase
end Nat

/-! ### Mehranian–Gholami–Ashrafi Generalized-Join Decomposition -/

/-- Substitution isomorphism into complete finite fibers `Fin (s i)` from a modular partition into
cliques. -/
noncomputable def SimpleGraph.IsModularPartition.substIsoTopFin {I V : Type*} {Γ : SimpleGraph V}
    {P : I → Set V} [∀ i, Finite (P i)] (hP : Γ.IsModularPartition P) {Q : SimpleGraph I}
    (hQ : Γ.modularQuotient P = Q) (hclq : ∀ i, Γ.IsClique (P i)) {s : I → ℕ}
    (hs : ∀ i, (P i).ncard = s i) :
    Γ ≃g Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (s i)))) :=
  hP.substIso.symm.trans
    { toEquiv := Equiv.sigmaCongrRight fun i ↦
        Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hs i])
      map_rel_iff' := by
        rintro ⟨i, u⟩ ⟨j, v⟩; rcases eq_or_ne i j with rfl | hij
        · simp only [Equiv.sigmaCongrRight_apply, SimpleGraph.subst_adj_mk_same,
            SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, SimpleGraph.induce_adj]
          exact ⟨fun huv ↦ hclq i u.property v.property (Subtype.ext_iff.not.mp huv),
            fun hadj h ↦ hadj.ne (congrArg Subtype.val h)⟩
        · simp [SimpleGraph.subst_adj_mk_of_ne hij, hQ] }

namespace Group
section CyclicDecomposition
variable {G : Type*} [Group G]

variable (G) in
/-- Order-strata partition of `G` indexed by `Fin (n.nontrivialDivisors.card + 1)`. -/
def cyclicPowerPartition (n : ℕ) : Fin (n.nontrivialDivisors.card + 1) → Set G :=
  Fin.cases (({1} : Set G) ∪ {x : G | orderOf x = n})
    (fun i ↦ {x : G | orderOf x = n.nontrivialDivisors.orderEmbOfFin rfl i})

variable (G) in
/-- Definitional unfolding of `Group.cyclicPowerPartition`. -/
lemma cyclicPowerPartition_def (n : ℕ) :
    cyclicPowerPartition G n = Fin.cases (({1} : Set G) ∪ {x : G | orderOf x = n})
      (fun i ↦ {x : G | orderOf x = n.nontrivialDivisors.orderEmbOfFin rfl i}) := rfl

/-- Evaluation of `Group.cyclicPowerPartition` at `0`. -/
@[simp, grind =] theorem cyclicPowerPartition_zero (n : ℕ) :
    cyclicPowerPartition G n 0 = ({1} : Set G) ∪ {x : G | orderOf x = n} := rfl

/-- Evaluation of `Group.cyclicPowerPartition` at `i.succ`. -/
@[simp, grind =] theorem cyclicPowerPartition_succ (n : ℕ) (i : Fin n.nontrivialDivisors.card) :
    cyclicPowerPartition G n i.succ =
      {x : G | orderOf x = n.nontrivialDivisors.orderEmbOfFin rfl i} := rfl

/-- Every part of `Group.cyclicPowerPartition G n` is a clique in `Group.powerGraph G` when `G` is
a finite cyclic group of order `n`. -/
theorem isClique_cyclicPowerPartition [Finite G] [IsCyclic G] {n : ℕ} (hcard : Nat.card G = n)
    (k : Fin (n.nontrivialDivisors.card + 1)) :
    (powerGraph G).IsClique (cyclicPowerPartition G n k) := by
  subst hcard; induction k using Fin.cases with
  | zero => exact isClique_powerGraph_one_union_orderOf_eq_card
  | succ _ => exact isClique_powerGraph_orderOf_eq _

/-- Every part of `Group.cyclicPowerPartition G n` has cardinality `Nat.cyclicPowerFiberSize n k`
when `G` is a finite cyclic group of order `n ≥ 2`. -/
theorem ncard_cyclicPowerPartition [Finite G] [IsCyclic G] {n : ℕ} (hcard : Nat.card G = n)
    (hn : 2 ≤ n) (k : Fin (n.nontrivialDivisors.card + 1)) :
    (cyclicPowerPartition G n k).ncard = Nat.cyclicPowerFiberSize n k := by
  subst hcard; induction k using Fin.cases with
  | zero => exact ncard_one_union_orderOf_eq_card hn
  | succ i =>
    exact ncard_orderOf_eq_totient
      (Nat.mem_nontrivialDivisors.mp (Finset.orderEmbOfFin_mem _ rfl i)).1

/-- For a finite cyclic group `G` of order `n ≥ 2`, `Group.cyclicPowerPartition G n` is a modular
partition of `Group.powerGraph G`. -/
theorem isModularPartition_cyclicPowerPartition [Finite G] [IsCyclic G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : 2 ≤ n) :
    (powerGraph G).IsModularPartition (cyclicPowerPartition G n) := by
  have hne : ∀ k, (cyclicPowerPartition G n k).Nonempty := fun k ↦
    Set.nonempty_of_ncard_ne_zero
      (ncard_cyclicPowerPartition hcard hn k ▸ (Nat.cyclicPowerFiberSize_pos n k).ne')
  have hdisj0 : ∀ i : Fin n.nontrivialDivisors.card,
      Disjoint (cyclicPowerPartition G n 0) (cyclicPowerPartition G n i.succ) := fun i ↦ by
    rw [Set.disjoint_left]; rintro x (rfl | hxn) hxi
    · have h1 := (Nat.mem_nontrivialDivisors.mp (Finset.orderEmbOfFin_mem _ rfl i)).2.1
      rw [cyclicPowerPartition_succ, Set.mem_ofPred_eq, orderOf_one] at hxi; omega
    · have h2 := (Nat.mem_nontrivialDivisors.mp (Finset.orderEmbOfFin_mem _ rfl i)).2.2
      rw [Set.mem_ofPred_eq] at hxn; rw [cyclicPowerPartition_succ, Set.mem_ofPred_eq, hxn] at hxi
      omega
  have hdisj : Pairwise (fun a b ↦ Disjoint (cyclicPowerPartition G n a)
      (cyclicPowerPartition G n b)) := fun a b hab ↦ by
    induction a using Fin.cases <;> induction b using Fin.cases
    · exact (hab rfl).elim
    · exact hdisj0 _
    · exact (hdisj0 _).symm
    · exact Set.disjoint_left.mpr fun _ hxi hxj ↦ hab (congrArg Fin.succ <|
        (n.nontrivialDivisors.orderEmbOfFin rfl).injective (hxi.symm.trans hxj))
  have hcover : (⋃ k, cyclicPowerPartition G n k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hdvd : orderOf x ∣ n := hcard ▸ orderOf_dvd_natCard x
    have hpos : 0 < orderOf x := orderOf_pos x
    have hle : orderOf x ≤ n := Nat.le_of_dvd (by omega) hdvd
    by_cases h1 : orderOf x = 1; · exact ⟨0, Or.inl (orderOf_eq_one_iff.mp h1)⟩
    by_cases htop : orderOf x = n; · exact ⟨0, Or.inr htop⟩
    have hmem : orderOf x ∈ (n.nontrivialDivisors : Set ℕ) :=
      Nat.mem_nontrivialDivisors.mpr ⟨hdvd, by omega, by omega⟩
    rw [← Finset.range_orderEmbOfFin n.nontrivialDivisors rfl] at hmem
    obtain ⟨i, hi⟩ := hmem; exact ⟨i.succ, hi.symm⟩
  refine ⟨hne, hdisj, hcover, fun k x hx u v hu hv ↦ ?_⟩
  obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
  have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
  have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
  induction k using Fin.cases with
  | zero =>
    exact iff_of_true
      ((powerGraph_adj_of_mem_one_union_orderOf_eq_card (hcard ▸ hu) hxu.symm).symm)
      ((powerGraph_adj_of_mem_one_union_orderOf_eq_card (hcard ▸ hv) hxv.symm).symm)
  | succ i =>
    induction m using Fin.cases with
    | zero =>
      exact iff_of_true
        (powerGraph_adj_of_mem_one_union_orderOf_eq_card (hcard ▸ hxm) hxu)
        (powerGraph_adj_of_mem_one_union_orderOf_eq_card (hcard ▸ hxm) hxv)
    | succ _ =>
      rw [powerGraph_adj_iff_orderOf_dvd, powerGraph_adj_iff_orderOf_dvd,
        and_iff_right hxu, and_iff_right hxv]
      have hu_ord : orderOf u = n.nontrivialDivisors.orderEmbOfFin rfl i := hu
      have hv_ord : orderOf v = n.nontrivialDivisors.orderEmbOfFin rfl i := hv
      rw [hu_ord, hv_ord]

/-- For a finite cyclic group `G` of order `n ≥ 2`, the modular quotient of `Group.powerGraph G` by
`Group.cyclicPowerPartition G n` equals `Nat.divisorJoinBase n`. -/
theorem modularQuotient_cyclicPowerPartition [Finite G] [IsCyclic G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : 2 ≤ n) :
    (powerGraph G).modularQuotient (cyclicPowerPartition G n) = Nat.divisorJoinBase n := by
  have hP := isModularPartition_cyclicPowerPartition hcard hn
  ext a b; induction a using Fin.cases <;> induction b using Fin.cases
  · simp
  · simp only [Nat.divisorJoinBase_adj_zero_succ, iff_true]
    rw [hP.modularQuotient_adj_iff_forall (Fin.succ_ne_zero _).symm]
    exact fun _ hu _ hv ↦ powerGraph_adj_of_mem_one_union_orderOf_eq_card (hcard ▸ hu)
      (hP.ne_of_mem_of_ne (Fin.succ_ne_zero _).symm hu hv)
  · simp only [Nat.divisorJoinBase_adj_succ_zero, iff_true]
    rw [SimpleGraph.adj_comm, hP.modularQuotient_adj_iff_forall (Fin.succ_ne_zero _).symm]
    exact fun _ hu _ hv ↦ powerGraph_adj_of_mem_one_union_orderOf_eq_card (hcard ▸ hu)
      (hP.ne_of_mem_of_ne (Fin.succ_ne_zero _).symm hu hv)
  · rename_i i j; rcases eq_or_ne i j with rfl | hij; · simp
    have hsucc : i.succ ≠ j.succ := Fin.succ_inj.ne.mpr hij
    rw [hP.modularQuotient_adj_iff_forall hsucc, Nat.divisorJoinBase_adj_succ_succ,
      and_iff_right hij]
    obtain ⟨u₀, hu₀⟩ := hP.nonempty i.succ; obtain ⟨v₀, hv₀⟩ := hP.nonempty j.succ
    refine ⟨fun hall ↦ ?_, fun hdvd u hu v hv ↦ ?_⟩
    · have hu₀' : orderOf u₀ = n.nontrivialDivisors.orderEmbOfFin rfl i := hu₀
      have hv₀' : orderOf v₀ = n.nontrivialDivisors.orderEmbOfFin rfl j := hv₀
      exact hu₀' ▸ hv₀' ▸ (powerGraph_adj_iff_orderOf_dvd.mp (hall u₀ hu₀ v₀ hv₀)).2
    · have hu' : orderOf u = n.nontrivialDivisors.orderEmbOfFin rfl i := hu
      have hv' : orderOf v = n.nontrivialDivisors.orderEmbOfFin rfl j := hv
      exact powerGraph_adj_iff_orderOf_dvd.mpr ⟨hP.ne_of_mem_of_ne hsucc hu hv, hu' ▸ hv' ▸ hdvd⟩

/-- **Mehranian–Gholami–Ashrafi Theorem (cyclic group of order `n ≥ 2`)**: `powerGraph G` is
isomorphic to substituting complete graphs of sizes `Nat.cyclicPowerFiberSize n k` into
`Nat.divisorJoinBase n`. -/
noncomputable def powerGraphIsoSubstOfCardEq [Finite G] [IsCyclic G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : 2 ≤ n) :
    powerGraph G ≃g (Nat.divisorJoinBase n).subst
      (fun k ↦ (⊤ : SimpleGraph (Fin (Nat.cyclicPowerFiberSize n k)))) :=
  (isModularPartition_cyclicPowerPartition hcard hn).substIsoTopFin
    (modularQuotient_cyclicPowerPartition hcard hn) (isClique_cyclicPowerPartition hcard)
    (ncard_cyclicPowerPartition hcard hn)

variable (G) in
/-- **Mehranian–Gholami–Ashrafi Theorem (finite nontrivial cyclic group)**. -/
noncomputable def powerGraphIsoSubst [Finite G] [Nontrivial G] [IsCyclic G] :
    powerGraph G ≃g (Nat.divisorJoinBase (Nat.card G)).subst
      (fun k ↦ (⊤ : SimpleGraph (Fin (Nat.cyclicPowerFiberSize (Nat.card G) k)))) :=
  powerGraphIsoSubstOfCardEq rfl (Finite.one_lt_card (α := G))

variable (G) in
/-- Order-strata partition of `{x : G // x ≠ 1}` on `Fin (n.nontrivialDivisors.card + 1)`. -/
def properCyclicPowerPartition (n : ℕ) :
    Fin (n.nontrivialDivisors.card + 1) → Set {x : G // x ≠ 1} :=
  Fin.cases {u | orderOf u.val = n}
    (fun i ↦ {u | orderOf u.val = n.nontrivialDivisors.orderEmbOfFin rfl i})

variable (G) in
/-- Definitional unfolding of `Group.properCyclicPowerPartition`. -/
lemma properCyclicPowerPartition_def (n : ℕ) :
    properCyclicPowerPartition G n = Fin.cases {u | orderOf u.val = n}
      (fun i ↦ {u | orderOf u.val = n.nontrivialDivisors.orderEmbOfFin rfl i}) := rfl

/-- Evaluation of `Group.properCyclicPowerPartition` at `0`. -/
@[simp, grind =] theorem properCyclicPowerPartition_zero (n : ℕ) :
    properCyclicPowerPartition G n 0 = {u | orderOf u.val = n} := rfl

/-- Evaluation of `Group.properCyclicPowerPartition` at `i.succ`. -/
@[simp, grind =] theorem properCyclicPowerPartition_succ (n : ℕ)
    (i : Fin n.nontrivialDivisors.card) :
    properCyclicPowerPartition G n i.succ =
      {u | orderOf u.val = n.nontrivialDivisors.orderEmbOfFin rfl i} := rfl

variable (G) in
/-- Each part of `Group.properCyclicPowerPartition G n` is the preimage of the corresponding part
of `Group.cyclicPowerPartition G n` under `Subtype.val`. -/
theorem properCyclicPowerPartition_eq_preimage (n : ℕ) (k : Fin (n.nontrivialDivisors.card + 1)) :
    properCyclicPowerPartition G n k = Subtype.val ⁻¹' cyclicPowerPartition G n k := by
  induction k using Fin.cases with | zero => ext u; simp [u.property] | succ _ => rfl

/-- Every part of `Group.properCyclicPowerPartition G n` is a clique in `Group.properPowerGraph G`
when `G` is a finite cyclic group. -/
theorem isClique_properCyclicPowerPartition [Finite G] [IsCyclic G] (n : ℕ)
    (k : Fin (n.nontrivialDivisors.card + 1)) :
    (properPowerGraph G).IsClique (properCyclicPowerPartition G n k) := by
  intro u hu v hv huv; rw [properPowerGraph_adj_iff_orderOf_dvd]
  induction k using Fin.cases <;> exact ⟨huv, Or.inl (hu.symm ▸ hv.symm ▸ dvd_rfl)⟩

private lemma ncard_subtype_orderOf_eq {d : ℕ} (hd : 1 < d) :
    {u : {x : G // x ≠ 1} | orderOf u.val = d}.ncard = {x : G | orderOf x = d}.ncard := by
  have himg : Subtype.val '' {u : {x : G // x ≠ 1} | orderOf u.val = d} =
      {x : G | orderOf x = d} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨fun ⟨_, _, hord, heq⟩ ↦ heq ▸ hord, fun hx ↦ ⟨x, ?_, hx, rfl⟩⟩
    rintro rfl; rw [orderOf_one] at hx; omega
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Every part of `Group.properCyclicPowerPartition G n` has cardinality
`Nat.properCyclicPowerFiberSize n k` when `G` is a finite cyclic group of order `n ≥ 2`. -/
theorem ncard_properCyclicPowerPartition [Finite G] [IsCyclic G] {n : ℕ} (hcard : Nat.card G = n)
    (hn : 2 ≤ n) (k : Fin (n.nontrivialDivisors.card + 1)) :
    (properCyclicPowerPartition G n k).ncard = Nat.properCyclicPowerFiberSize n k := by
  subst hcard; induction k using Fin.cases with
  | zero => rw [properCyclicPowerPartition_zero, ncard_subtype_orderOf_eq hn,
      ncard_orderOf_eq_totient dvd_rfl, Nat.properCyclicPowerFiberSize_zero]
  | succ i =>
    have hmem := Nat.mem_nontrivialDivisors.mp (Finset.orderEmbOfFin_mem _ rfl i)
    rw [properCyclicPowerPartition_succ, ncard_subtype_orderOf_eq hmem.2.1,
      ncard_orderOf_eq_totient hmem.1, Nat.properCyclicPowerFiberSize_succ]

/-- For a finite cyclic group `G` of order `n ≥ 2`, `Group.properCyclicPowerPartition G n` is a
modular partition of `Group.properPowerGraph G`. -/
theorem isModularPartition_properCyclicPowerPartition [Finite G] [IsCyclic G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : 2 ≤ n) :
    (properPowerGraph G).IsModularPartition (properCyclicPowerPartition G n) := by
  have hP := isModularPartition_cyclicPowerPartition hcard hn
  refine ⟨fun k ↦ Set.nonempty_of_ncard_ne_zero
    (ncard_properCyclicPowerPartition hcard hn k ▸
      (Nat.properCyclicPowerFiberSize_pos (by omega) k).ne'),
    fun a b hab ↦ ?_, ?_, fun k ↦ ?_⟩
  · dsimp only; rw [properCyclicPowerPartition_eq_preimage, properCyclicPowerPartition_eq_preimage]
    exact (hP.disjoint hab).preimage Subtype.val
  · ext u; simp [properCyclicPowerPartition_eq_preimage, ← Set.preimage_iUnion, hP.iUnion_eq_univ]
  · rw [properPowerGraph_def, properCyclicPowerPartition_eq_preimage]
    exact (hP.isModule k).induce {x : G | x ≠ 1}

/-- For a finite cyclic group `G` of order `n ≥ 2`, the modular quotient of
`Group.properPowerGraph G` by `Group.properCyclicPowerPartition G n` equals
`Nat.divisorJoinBase n`. -/
theorem modularQuotient_properCyclicPowerPartition [Finite G] [IsCyclic G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : 2 ≤ n) :
    (properPowerGraph G).modularQuotient (properCyclicPowerPartition G n) =
      Nat.divisorJoinBase n := by
  have hP := isModularPartition_cyclicPowerPartition hcard hn
  have hP' := isModularPartition_properCyclicPowerPartition hcard hn
  rw [← modularQuotient_cyclicPowerPartition hcard hn]
  ext a b; rcases eq_or_ne a b with rfl | hab; · simp
  rw [hP'.modularQuotient_adj_iff_forall hab, hP.modularQuotient_adj_iff_forall hab]
  obtain ⟨u₀, hu₀⟩ := hP'.nonempty a; obtain ⟨v₀, hv₀⟩ := hP'.nonempty b
  rw [properCyclicPowerPartition_eq_preimage] at hu₀ hv₀
  refine ⟨fun hall ↦ ?_, fun hall u hu v hv ↦ ?_⟩
  · have hadj : (powerGraph G).Adj u₀.val v₀.val :=
      hall u₀ (by rwa [properCyclicPowerPartition_eq_preimage])
        v₀ (by rwa [properCyclicPowerPartition_eq_preimage])
    exact (hP.modularQuotient_adj_iff_forall hab).mp ⟨hab, u₀.val, hu₀, v₀.val, hv₀, hadj⟩
  · rw [properCyclicPowerPartition_eq_preimage] at hu hv; exact hall u.val hu v.val hv

/-- **Mehranian–Gholami–Ashrafi Proper Power Graph Theorem (cyclic group of order `n ≥ 2`)**:
`properPowerGraph G` is isomorphic to substituting complete graphs of sizes
`Nat.properCyclicPowerFiberSize n k` into `Nat.divisorJoinBase n`. -/
noncomputable def properPowerGraphIsoSubstOfCardEq [Finite G] [IsCyclic G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : 2 ≤ n) :
    properPowerGraph G ≃g (Nat.divisorJoinBase n).subst
      (fun k ↦ (⊤ : SimpleGraph (Fin (Nat.properCyclicPowerFiberSize n k)))) :=
  (isModularPartition_properCyclicPowerPartition hcard hn).substIsoTopFin
    (modularQuotient_properCyclicPowerPartition hcard hn) (isClique_properCyclicPowerPartition n)
    (ncard_properCyclicPowerPartition hcard hn)

variable (G) in
/-- **Mehranian–Gholami–Ashrafi Proper Power Graph Theorem (finite nontrivial cyclic group)**. -/
noncomputable def properPowerGraphIsoSubst [Finite G] [Nontrivial G] [IsCyclic G] :
    properPowerGraph G ≃g (Nat.divisorJoinBase (Nat.card G)).subst
      (fun k ↦ (⊤ : SimpleGraph (Fin (Nat.properCyclicPowerFiberSize (Nat.card G) k)))) :=
  properPowerGraphIsoSubstOfCardEq rfl (Finite.one_lt_card (α := G))

end CyclicDecomposition
section ZModDecomposition

/-- **Mehranian–Gholami–Ashrafi Theorem**: for `2 ≤ n`, `Group.powerGraph (Multiplicative (ZMod n))`
is isomorphic to substituting complete graphs of sizes `Nat.cyclicPowerFiberSize n k` into
`Nat.divisorJoinBase n`. -/
noncomputable def cyclicPowerGraphIsoSubst {n : ℕ} (hn : 2 ≤ n) :
    powerGraph (Multiplicative (ZMod n)) ≃g (Nat.divisorJoinBase n).subst
      (fun k ↦ (⊤ : SimpleGraph (Fin (Nat.cyclicPowerFiberSize n k)))) := by
  have : NeZero n := ⟨by omega⟩
  have : Finite (Multiplicative (ZMod n)) := Finite.of_equiv (ZMod n) Multiplicative.ofAdd
  have : IsCyclic (Multiplicative (ZMod n)) := isAddCyclic_additive_iff.mp (ZMod.instIsAddCyclic n)
  exact powerGraphIsoSubstOfCardEq (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) hn

/-- **Mehranian–Gholami–Ashrafi Proper Power Graph Theorem**: for `2 ≤ n`,
`Group.properPowerGraph (Multiplicative (ZMod n))` is isomorphic to substituting complete graphs of
sizes `Nat.properCyclicPowerFiberSize n k` into `Nat.divisorJoinBase n`. -/
noncomputable def properCyclicPowerGraphIsoSubst {n : ℕ} (hn : 2 ≤ n) :
    properPowerGraph (Multiplicative (ZMod n)) ≃g (Nat.divisorJoinBase n).subst
      (fun k ↦ (⊤ : SimpleGraph (Fin (Nat.properCyclicPowerFiberSize n k)))) := by
  have : NeZero n := ⟨by omega⟩
  have : Finite (Multiplicative (ZMod n)) := Finite.of_equiv (ZMod n) Multiplicative.ofAdd
  have : IsCyclic (Multiplicative (ZMod n)) := isAddCyclic_additive_iff.mp (ZMod.instIsAddCyclic n)
  exact properPowerGraphIsoSubstOfCardEq
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) hn

end ZModDecomposition
end Group

/-! ### Dihedral Group Power Graph Structure -/

namespace DihedralGroup
section DihedralStructure

/-- Every reflection `DihedralGroup.sr i` is a maximal involution of `DihedralGroup n` (for all
`n : ℕ`, including the infinite dihedral group at `n = 0`). -/
theorem isMaximalInvolution_sr (n : ℕ) (i : ZMod n) :
    Group.IsMaximalInvolution (DihedralGroup.sr i) := by
  rw [Group.isMaximalInvolution_iff_forall_zpowers_eq]
  refine ⟨orderOf_sr i, fun y hy ↦ ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  cases y with
  | r j => rw [r_zpow] at hk; nomatch hk
  | sr j =>
    have hsq : (sr j) ^ (2 : ℤ) = 1 := by rw [zpow_two, sr_mul_self]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, zpow_mul, hsq, one_zpow, one_def] at hk; nomatch hk
    · rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one] at hk; rw [hk]

/-- Every reflection `DihedralGroup.sr i` is distinct from `1`. -/
theorem sr_ne_one (n : ℕ) (i : ZMod n) : DihedralGroup.sr i ≠ 1 :=
  (isMaximalInvolution_sr n i).ne_one

/-- A rotation `DihedralGroup.r i` is distinct from `1` iff `i ≠ 0`. -/
theorem r_ne_one_iff {n : ℕ} {i : ZMod n} :
    DihedralGroup.r i ≠ (1 : DihedralGroup n) ↔ i ≠ 0 := by rw [one_def, ne_eq, r.injEq]

/-- In `Group.powerGraph (DihedralGroup n)`, `sr i` is adjacent on the left only to `1`. -/
theorem powerGraph_adj_sr_left (n : ℕ) (i : ZMod n) (y : DihedralGroup n) :
    (Group.powerGraph (DihedralGroup n)).Adj (DihedralGroup.sr i) y ↔ y = 1 :=
  Group.powerGraph_adj_iff_eq_one_of_isMaximalInvolution (isMaximalInvolution_sr n i)

/-- In `Group.powerGraph (DihedralGroup n)`, `sr i` is adjacent on the right only to `1`. -/
theorem powerGraph_adj_sr_right (n : ℕ) (x : DihedralGroup n) (i : ZMod n) :
    (Group.powerGraph (DihedralGroup n)).Adj x (DihedralGroup.sr i) ↔ x = 1 := by
  rw [SimpleGraph.adj_comm, powerGraph_adj_sr_left]

private lemma r_mem_zpowers_r_iff {n : ℕ} {i j : ZMod n} :
    DihedralGroup.r i ∈ Subgroup.zpowers (DihedralGroup.r j) ↔
      Multiplicative.ofAdd i ∈ Subgroup.zpowers (Multiplicative.ofAdd j) := by
  simp only [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [r_zpow, r.injEq] at hk
    change Multiplicative.ofAdd (k • j) = Multiplicative.ofAdd i; rw [zsmul_eq_mul, mul_comm, hk]
  · have hk' : k • j = i := Multiplicative.ofAdd.injective hk
    rw [r_zpow, r.injEq, mul_comm, ← zsmul_eq_mul, hk']

/-- Two rotations `r i` and `r j` in `DihedralGroup n` are adjacent in
`Group.powerGraph (DihedralGroup n)` iff `Multiplicative.ofAdd i` and `Multiplicative.ofAdd j` are
adjacent in `Group.powerGraph (Multiplicative (ZMod n))`. -/
theorem powerGraph_adj_r_iff (n : ℕ) (i j : ZMod n) :
    (Group.powerGraph (DihedralGroup n)).Adj (DihedralGroup.r i) (DihedralGroup.r j) ↔
      (Group.powerGraph (Multiplicative (ZMod n))).Adj
        (Multiplicative.ofAdd i) (Multiplicative.ofAdd j) := by
  simp only [Group.powerGraph_adj, ne_eq, r.injEq, Multiplicative.ofAdd.injective.eq_iff,
    r_mem_zpowers_r_iff]

/-- Graph isomorphism between `Group.powerGraph (Multiplicative (ZMod n))` and the subgraph of
`Group.powerGraph (DihedralGroup n)` induced by `Set.range DihedralGroup.r`. -/
def powerGraphRotationsIso (n : ℕ) :
    Group.powerGraph (Multiplicative (ZMod n)) ≃g
      (Group.powerGraph (DihedralGroup n)).induce (Set.range DihedralGroup.r) where
  toFun x := ⟨DihedralGroup.r (Multiplicative.toAdd x), Multiplicative.toAdd x, rfl⟩
  invFun y := Multiplicative.ofAdd (match y.val with | r i => i | sr _ => 0)
  left_inv _ := rfl
  right_inv := by rintro ⟨_, i, rfl⟩; rfl
  map_rel_iff' := by intro u v; exact powerGraph_adj_r_iff n _ _

/-- Definitional expansion of `DihedralGroup.powerGraphRotationsIso`. -/
lemma powerGraphRotationsIso_def (n : ℕ) :
    (powerGraphRotationsIso n :
        Multiplicative (ZMod n) → Set.range (DihedralGroup.r (n := n))) =
      fun x ↦ ⟨DihedralGroup.r (Multiplicative.toAdd x), Multiplicative.toAdd x, rfl⟩ := rfl

/-- Evaluation of `DihedralGroup.powerGraphRotationsIso`. -/
@[simp, grind =] theorem powerGraphRotationsIso_apply (n : ℕ) (x : Multiplicative (ZMod n)) :
    (powerGraphRotationsIso n x : DihedralGroup n) = DihedralGroup.r (Multiplicative.toAdd x) := rfl

/-- Inverse evaluation of `DihedralGroup.powerGraphRotationsIso` on `r i`. -/
@[simp, grind =] theorem powerGraphRotationsIso_symm_apply_r (n : ℕ) (i : ZMod n) :
    (powerGraphRotationsIso n).symm ⟨DihedralGroup.r i, i, rfl⟩ = Multiplicative.ofAdd i := rfl

/-- Graph isomorphism between `Group.properPowerGraph (Multiplicative (ZMod n))` and the subgraph
of `Group.powerGraph (DihedralGroup n)` induced by the non-identity rotations. -/
def properPowerGraphRotationsIso (n : ℕ) :
    Group.properPowerGraph (Multiplicative (ZMod n)) ≃g
      (Group.powerGraph (DihedralGroup n)).induce
        {g : DihedralGroup n | (∃ i : ZMod n, g = DihedralGroup.r i) ∧ g ≠ 1} where
  toFun x := ⟨DihedralGroup.r (Multiplicative.toAdd x.val), ⟨Multiplicative.toAdd x.val, rfl⟩,
    r_ne_one_iff.mpr fun h0 ↦ x.property (Multiplicative.toAdd.injective h0)⟩
  invFun y := ⟨Multiplicative.ofAdd (match y.val with | r i => i | sr _ => 0), by
    rcases y with ⟨_, ⟨i, rfl⟩, hne1⟩
    exact fun h ↦ hne1 (r_zero (n := n) ▸
      congrArg DihedralGroup.r (Multiplicative.ofAdd.injective h))⟩
  left_inv _ := Subtype.ext rfl
  right_inv := by rintro ⟨_, ⟨i, rfl⟩, _⟩; rfl
  map_rel_iff' := by intro u v; exact powerGraph_adj_r_iff n _ _

/-- Definitional expansion of `DihedralGroup.properPowerGraphRotationsIso`. -/
lemma properPowerGraphRotationsIso_def (n : ℕ) :
    ∀ x : {x : Multiplicative (ZMod n) // x ≠ 1},
      (properPowerGraphRotationsIso n x : DihedralGroup n) =
        DihedralGroup.r (Multiplicative.toAdd x.val) := fun _ ↦ rfl

/-- Evaluation of `DihedralGroup.properPowerGraphRotationsIso`. -/
@[simp, grind =] theorem properPowerGraphRotationsIso_apply (n : ℕ)
    (x : {x : Multiplicative (ZMod n) // x ≠ 1}) :
    (properPowerGraphRotationsIso n x : DihedralGroup n) =
      DihedralGroup.r (Multiplicative.toAdd x.val) := rfl

/-- Inverse evaluation of `DihedralGroup.properPowerGraphRotationsIso` on `r i` (`i ≠ 0`). -/
@[simp, grind =] theorem properPowerGraphRotationsIso_symm_apply_r (n : ℕ) {i : ZMod n}
    (hi : i ≠ 0) :
    (properPowerGraphRotationsIso n).symm ⟨DihedralGroup.r i, ⟨i, rfl⟩, r_ne_one_iff.mpr hi⟩ =
      ⟨Multiplicative.ofAdd i, fun h ↦ hi (Multiplicative.ofAdd.injective h)⟩ := rfl

/-- Every reflection `sr i` is an isolated vertex in `Group.properPowerGraph (DihedralGroup n)`. -/
theorem neighborSet_properPowerGraph_sr (n : ℕ) (i : ZMod n) :
    (Group.properPowerGraph (DihedralGroup n)).neighborSet ⟨DihedralGroup.sr i, sr_ne_one n i⟩ =
      ∅ := by
  ext ⟨y, hy⟩
  simp only [SimpleGraph.mem_neighborSet, Group.properPowerGraph_adj, Set.mem_empty_iff_false,
    iff_false]
  rw [powerGraph_adj_sr_left]
  exact hy

/-- Whenever `n ≠ 1`, `Group.properPowerGraph (DihedralGroup n)` is disconnected. -/
theorem not_connected_properPowerGraph {n : ℕ} (hn : n ≠ 1) :
    ¬ (Group.properPowerGraph (DihedralGroup n)).Connected := by
  intro hconn
  have h10 : (1 : ZMod n) ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | _; · decide
    have : Fact (1 < n) := ⟨by omega⟩; exact one_ne_zero
  obtain ⟨w⟩ := hconn ⟨sr 0, sr_ne_one n 0⟩ ⟨sr 1, sr_ne_one n 1⟩
  have hmem := w.adj_snd
    (SimpleGraph.Walk.not_nil_of_ne fun h ↦ h10.symm (sr.inj (congrArg Subtype.val h)))
  rw [← SimpleGraph.mem_neighborSet, neighborSet_properPowerGraph_sr] at hmem; exact hmem

/-- In `Group.powerGraph (DihedralGroup n)`, `edist (sr i) 1 = 1`. -/
theorem edist_powerGraph_sr_one (n : ℕ) (i : ZMod n) :
    (Group.powerGraph (DihedralGroup n)).edist (DihedralGroup.sr i) 1 = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.mpr ((powerGraph_adj_sr_left n i 1).mpr rfl)

/-- In `Group.powerGraph (DihedralGroup n)`, `edist (sr i) y = 2` for every `y ∉ {1, sr i}`. -/
theorem edist_powerGraph_sr_of_ne_one_of_ne (n : ℕ) (i : ZMod n) {y : DihedralGroup n}
    (hy1 : y ≠ 1) (hy : y ≠ DihedralGroup.sr i) :
    (Group.powerGraph (DihedralGroup n)).edist (DihedralGroup.sr i) y = 2 :=
  Group.edist_powerGraph_eq_two_iff.mpr ⟨hy.symm, by rw [powerGraph_adj_sr_left]; exact hy1⟩

/-- For nonzero `a, b : ZMod n`, `edist (r a) (r b)` in `Group.powerGraph (DihedralGroup n)` equals
their distance in `Group.properPowerGraph (Multiplicative (ZMod n))` (`0`, `1`, or `2`). -/
theorem edist_powerGraph_r_eq_edist_properPowerGraph {n : ℕ} {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Group.powerGraph (DihedralGroup n)).edist (DihedralGroup.r a) (DihedralGroup.r b) =
      (Group.properPowerGraph (Multiplicative (ZMod n))).edist
        ⟨Multiplicative.ofAdd a, fun h ↦ ha (Multiplicative.ofAdd.injective h)⟩
        ⟨Multiplicative.ofAdd b, fun h ↦ hb (Multiplicative.ofAdd.injective h)⟩ := by
  let u : {x : Multiplicative (ZMod n) // x ≠ 1} :=
    ⟨Multiplicative.ofAdd a, fun h ↦ ha (Multiplicative.ofAdd.injective h)⟩
  let v : {x : Multiplicative (ZMod n) // x ≠ 1} :=
    ⟨Multiplicative.ofAdd b, fun h ↦ hb (Multiplicative.ofAdd.injective h)⟩
  have : Nontrivial (Multiplicative (ZMod n)) := ⟨⟨u.val, 1, u.property⟩⟩
  have : IsCyclic (Multiplicative (ZMod n)) := isAddCyclic_additive_iff.mp (ZMod.instIsAddCyclic n)
  rcases eq_or_ne a b with rfl | hab; · simp
  by_cases hadj : (Group.powerGraph (Multiplicative (ZMod n))).Adj u.val v.val
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr ((powerGraph_adj_r_iff n a b).mpr hadj),
      SimpleGraph.edist_eq_one_iff_adj.mpr (show (Group.properPowerGraph _).Adj u v from hadj)]
  · have hnadjL : ¬ (Group.powerGraph (DihedralGroup n)).Adj (r a) (r b) :=
      fun h ↦ hadj ((powerGraph_adj_r_iff n a b).mp h)
    have huv : u ≠ v := fun h ↦ hab (Multiplicative.ofAdd.injective (congrArg Subtype.val h))
    rw [Group.edist_powerGraph_eq_two_iff.mpr ⟨fun h ↦ hab (r.inj h), hnadjL⟩,
      Group.edist_properPowerGraph_eq_two_iff_of_isCyclic.mpr ⟨huv, hadj⟩]

/-- Distance between nontrivial rotations in `Group.properPowerGraph (DihedralGroup n)`. -/
theorem edist_properPowerGraph_r_eq_edist_properPowerGraph {n : ℕ} {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Group.properPowerGraph (DihedralGroup n)).edist
        ⟨DihedralGroup.r a, r_ne_one_iff.mpr ha⟩ ⟨DihedralGroup.r b, r_ne_one_iff.mpr hb⟩ =
      (Group.properPowerGraph (Multiplicative (ZMod n))).edist
        ⟨Multiplicative.ofAdd a, fun h ↦ ha (Multiplicative.ofAdd.injective h)⟩
        ⟨Multiplicative.ofAdd b, fun h ↦ hb (Multiplicative.ofAdd.injective h)⟩ := by
  let f : Group.properPowerGraph (Multiplicative (ZMod n)) →g
      Group.properPowerGraph (DihedralGroup n) :=
    { toFun := fun x ↦ ⟨r (Multiplicative.toAdd x.val),
        r_ne_one_iff.mpr fun h0 ↦ x.property (Multiplicative.toAdd.injective h0)⟩
      map_rel' := fun {_ _} h ↦ (powerGraph_adj_r_iff n _ _).mpr h }
  let u : {x : Multiplicative (ZMod n) // x ≠ 1} :=
    ⟨Multiplicative.ofAdd a, fun h ↦ ha (Multiplicative.ofAdd.injective h)⟩
  let v : {x : Multiplicative (ZMod n) // x ≠ 1} :=
    ⟨Multiplicative.ofAdd b, fun h ↦ hb (Multiplicative.ofAdd.injective h)⟩
  refine le_antisymm (f.edist_le u v) ?_
  rw [← edist_powerGraph_r_eq_edist_properPowerGraph ha hb, Group.properPowerGraph_def]
  exact (SimpleGraph.Embedding.induce {x : DihedralGroup n | x ≠ 1}).toHom.edist_le
    ⟨r a, r_ne_one_iff.mpr ha⟩ ⟨r b, r_ne_one_iff.mpr hb⟩
end DihedralStructure
end DihedralGroup
/-! ### Non-Vacuity Witnesses on `ZMod 6` and `DihedralGroup 6` -/
section Witnesses
/-- Concrete divisor witness: `(6 : ℕ).nontrivialDivisors = {2, 3}`. -/
theorem Nat.nontrivialDivisors_six : (6 : ℕ).nontrivialDivisors = {2, 3} := by decide

/-- Concrete diameter-`2` witness in `Group.properPowerGraph (Multiplicative (ZMod 6))`. -/
theorem Group.edist_properPowerGraph_zmod_six_two_three :
    (Group.properPowerGraph (Multiplicative (ZMod 6))).edist
      ⟨Multiplicative.ofAdd (2 : ZMod 6),
        fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)⟩
      ⟨Multiplicative.ofAdd (3 : ZMod 6),
        fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)⟩ = 2 := by
  rw [← DihedralGroup.edist_powerGraph_r_eq_edist_properPowerGraph (by decide) (by decide),
    Group.edist_powerGraph_eq_two_iff]
  refine ⟨by decide, ?_⟩; rw [DihedralGroup.powerGraph_adj_r_iff]
  have : Finite (Multiplicative (ZMod 6)) := Finite.of_equiv (ZMod 6) Multiplicative.ofAdd
  have : IsCyclic (Multiplicative (ZMod 6)) := isAddCyclic_additive_iff.mp (ZMod.instIsAddCyclic 6)
  rw [Group.powerGraph_adj_iff_orderOf_dvd]; rintro ⟨-, hdvd⟩
  have h2 : orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 :=
    orderOf_eq_prime (p := 3) (hp := ⟨Nat.prime_three⟩)
      (by change Multiplicative.ofAdd ((3 : ℕ) • (2 : ZMod 6)) = Multiplicative.ofAdd 0; decide)
      (fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide))
  have h3 : orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 :=
    orderOf_eq_prime (p := 2) (hp := ⟨Nat.prime_two⟩)
      (by change Multiplicative.ofAdd ((2 : ℕ) • (3 : ZMod 6)) = Multiplicative.ofAdd 0; decide)
      (fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide))
  rw [h2, h3] at hdvd; omega

/-- Positive witness: `DihedralGroup.sr (0 : ZMod 6)` is a maximal involution. -/
theorem DihedralGroup.isMaximalInvolution_sr_zero_six :
    Group.IsMaximalInvolution (DihedralGroup.sr (0 : ZMod 6)) :=
  DihedralGroup.isMaximalInvolution_sr 6 0

/-- Negative witness: `DihedralGroup.r (3 : ZMod 6)` is an involution but not maximal. -/
theorem DihedralGroup.not_isMaximalInvolution_r_three_six :
    ¬ Group.IsMaximalInvolution (DihedralGroup.r (3 : ZMod 6)) := fun hmax ↦
  absurd (Group.eq_one_of_powerGraph_adj_of_isMaximalInvolution hmax
    (y := DihedralGroup.r 1) ⟨by decide, Or.inl ⟨3, by decide⟩⟩) (by decide)

/-- Disconnectedness witness: `Group.properPowerGraph (DihedralGroup 6)` is disconnected. -/
theorem DihedralGroup.not_connected_properPowerGraph_six :
    ¬ (Group.properPowerGraph (DihedralGroup 6)).Connected :=
  DihedralGroup.not_connected_properPowerGraph (by decide)

/-- Distance witness: `edist (r 2) (r 3) = 2` in `Group.powerGraph (DihedralGroup 6)`. -/
theorem DihedralGroup.edist_powerGraph_six_r_two_r_three :
    (Group.powerGraph (DihedralGroup 6)).edist (DihedralGroup.r 2) (DihedralGroup.r 3) = 2 :=
  (DihedralGroup.edist_powerGraph_r_eq_edist_properPowerGraph (by decide) (by decide)).trans
    Group.edist_properPowerGraph_zmod_six_two_three
end Witnesses
