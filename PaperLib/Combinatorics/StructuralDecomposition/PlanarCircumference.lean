module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.StructuralDecomposition.PlanarProof
import PaperLib.Topology.Path.Arc

/-!
# Sublinear Circumference Exponents and the Chen--Yu Planar Circumference Theorem

Develops the analytic exponent duality between the Moon--Moser circumference exponent
$\log_3 2$ and the dual order exponent $\log_2 3$; defines cycle-length existence
(`SimpleGraph.HasCycleOfLength`) and circumference (`SimpleGraph.circumference`) on canonical
`SimpleGraph` carriers; establishes structural properties of $3$-vertex-connected simple graphs
(`SimpleGraph.IsVertexConnected 3`); proves (under standard Lean axioms) base-case witnesses on
$K_4$
and the
$5$-spoked wheel $W_5$ (`SimpleGraph.wheelFiveGraph` on `Fin 6`) together with
hypothesis-sharpness counterexamples showing necessity of $3$-vertex-connectivity via $K_{2, n}$
and $K_3$; proves the Chen--Yu (2002) planar circumference theorem under standard Lean axioms
(`SimpleGraph.exists_chenYu_planar_circumference_const`); and derives its consequences across
universes, planarity models, and inverse $O(\ell^{\log_2 3})$ order bounds.

## Main declarations

* Exponent duality (`namespace Real`): `logb_three_two_eq_log_div_log`,
  `logb_three_two_mul_logb_two_three`, `mul_rpow_logb_three_two_le_iff`,
  `mul_rpow_logb_three_two_lt_iff`, and $x = 4$ power bounds.
* Cycles, circumference, and $3$-connectivity (`namespace SimpleGraph`): `HasCycleOfLength`,
  `circumference`, `circumference_lt_iff`, `Iso.circumference_eq`,
  `isVertexConnected_three_iff_card`, `IsVertexConnected.three_le_degree_of_three`,
  `IsVertexConnected.not_isAcyclic_of_three`,
  `IsVertexConnected.hasCycleOfLength_circumference_of_three`, and `[Nontrivial]` witnesses.
* Base cases and sharpness (under standard Lean axioms): $K_4$ and $W_5$ (`wheelFiveGraph`)
  $3$-connected planar
  circumference witnesses; $K_{2, n}$ straight-line planarity, $2$-connectivity, $c(K_{2, n}) \le 4$
  and `not_exists_pos_forall_two_connected_planar_circumference_bound`; $K_3$ and $\bot$ witnesses.
* Chen--Yu planar circumference theorem and consequences:
  `exists_chenYu_planar_circumference_const`, `exists_chenYu_planar_circumference_const_univ`,
  `le_four_rpow_sub_of_forall_isTopologicallyPlanar`, circumference bounds across topological,
  Wagner, Kuratowski, and straight-line planarity, and inverse $O(\ell^{\log_2 3})$ order bounds.

## References

* Daniel W. Cranston, Bernard Lidický, Xiaonan Liu, Abhinav Shantanam, *Planar Tur\'{a}n Numbers
  of Cycles: A Counterexample*, arXiv:2110.02043 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Moon--Moser / Chen--Yu Analytic Exponent Duality -/

section ChenYuExponents

namespace Real

/-- Quotient formula expressing $\log_3 2$ as $\log 2 / \log 3$. -/
theorem logb_three_two_eq_log_div_log : logb 3 2 = log 2 / log 3 := rfl

/-- Quotient formula expressing $\log_2 3$ as $\log 3 / \log 2$. -/
theorem logb_two_three_eq_log_div_log : logb 2 3 = log 3 / log 2 := rfl

/-- Strict positivity $0 < \log_3 2$ of the Moon--Moser--Chen--Yu exponent. -/
theorem logb_three_two_pos : 0 < logb 3 2 := logb_pos (by norm_num) (by norm_num)

/-- Strict upper bound $\log_3 2 < 1$ on the Moon--Moser--Chen--Yu exponent. -/
theorem logb_three_two_lt_one : logb 3 2 < 1 := by
  rw [logb_lt_iff_lt_rpow (by norm_num) (by norm_num), rpow_one]; norm_num

/-- Strict lower bound $1 < \log_2 3$ on the dual vertex-order exponent. -/
theorem one_lt_logb_two_three : 1 < logb 2 3 := by
  rw [lt_logb_iff_rpow_lt (by norm_num) (by norm_num), rpow_one]; norm_num

/-- Strict positivity $0 < \log_2 3$ of the dual vertex-order exponent. -/
theorem logb_two_three_pos : 0 < logb 2 3 := zero_lt_one.trans one_lt_logb_two_three

/-- Reciprocity product identity $(\log_3 2)(\log_2 3) = 1$. -/
theorem logb_three_two_mul_logb_two_three : logb 3 2 * logb 2 3 = 1 := by
  rw [← inv_logb 2 3, inv_mul_cancel₀ (ne_of_gt logb_two_three_pos)]

/-- Commuted reciprocity product identity $(\log_2 3)(\log_3 2) = 1$. -/
theorem logb_two_three_mul_logb_three_two : logb 2 3 * logb 3 2 = 1 := by
  rw [mul_comm, logb_three_two_mul_logb_two_three]

/-- Multiplicative inverse of $\log_3 2$ equals $\log_2 3$. -/
theorem inv_logb_three_two : (logb 3 2)⁻¹ = logb 2 3 := inv_logb 3 2

/-- Multiplicative inverse of $\log_2 3$ equals $\log_3 2$. -/
theorem inv_logb_two_three : (logb 2 3)⁻¹ = logb 3 2 := inv_logb 2 3

/-- Raising $x^{\log_3 2}$ ($x \ge 0$) to the reciprocal power $\log_2 3$ recovers $x$. -/
theorem rpow_logb_three_two_rpow_logb_two_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ logb 3 2) ^ logb 2 3 = x := by
  rw [← rpow_mul hx, logb_three_two_mul_logb_two_three, rpow_one]

/-- Raising $x^{\log_2 3}$ ($x \ge 0$) to the reciprocal power $\log_3 2$ recovers $x$. -/
theorem rpow_logb_two_three_rpow_logb_three_two {x : ℝ} (hx : 0 ≤ x) :
    (x ^ logb 2 3) ^ logb 3 2 = x := by
  rw [← rpow_mul hx, logb_two_three_mul_logb_three_two, rpow_one]

private lemma inv_mul_rpow_logb_two_three {D y : ℝ} (hD : 0 < D) (hy : 0 ≤ y) :
    (D⁻¹ * y) ^ logb 2 3 = D ^ (-logb 2 3) * y ^ logb 2 3 := by
  rw [mul_rpow (inv_nonneg.mpr hD.le) hy, inv_rpow hD.le, rpow_neg hD.le]

/-- Non-strict power-law inversion: for $D > 0$, $x \ge 0$, and $y \ge 0$,
$D x^{\log_3 2} \le y$ holds if and only if $x \le D^{-\log_2 3} y^{\log_2 3}$. -/
theorem mul_rpow_logb_three_two_le_iff {D x y : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    D * x ^ logb 3 2 ≤ y ↔ x ≤ D ^ (-logb 2 3) * y ^ logb 2 3 := by
  rw [← le_inv_mul_iff₀ hD, ← rpow_le_rpow_iff (rpow_nonneg hx _)
    (mul_nonneg (inv_nonneg.mpr hD.le) hy) logb_two_three_pos,
    rpow_logb_three_two_rpow_logb_two_three hx, inv_mul_rpow_logb_two_three hD hy]

/-- Strict power-law inversion: for $D > 0$, $x \ge 0$, and $y \ge 0$,
$D x^{\log_3 2} < y$ holds if and only if $x < D^{-\log_2 3} y^{\log_2 3}$. -/
theorem mul_rpow_logb_three_two_lt_iff {D x y : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    D * x ^ logb 3 2 < y ↔ x < D ^ (-logb 2 3) * y ^ logb 2 3 := by
  rw [← lt_inv_mul_iff₀ hD, ← rpow_lt_rpow_iff (rpow_nonneg hx _)
    (mul_nonneg (inv_nonneg.mpr hD.le) hy) logb_two_three_pos,
    rpow_logb_three_two_rpow_logb_two_three hx, inv_mul_rpow_logb_two_three hD hy]

/-- At $x = 4$, $1 < 4^{\log_3 2}$. -/
theorem one_lt_four_rpow_logb_three_two : 1 < (4 : ℝ) ^ logb 3 2 :=
  one_lt_rpow (by norm_num) logb_three_two_pos

/-- At $x = 4$, $4^{\log_3 2} < 4$. -/
theorem four_rpow_logb_three_two_lt_four : (4 : ℝ) ^ logb 3 2 < 4 := by
  simpa only [rpow_one] using
    (rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 4)).mpr logb_three_two_lt_one

/-- At $x = 4$, $4^{\log_3 2} \le 4$. -/
theorem four_rpow_logb_three_two_le_four : (4 : ℝ) ^ logb 3 2 ≤ 4 :=
  four_rpow_logb_three_two_lt_four.le

/-- At $x = 4$, $4^{1 - \log_3 2} < 4$. -/
theorem four_rpow_one_sub_logb_three_two_lt_four : (4 : ℝ) ^ (1 - logb 3 2) < 4 := by
  simpa only [rpow_one] using
    (rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 4)).mpr (sub_lt_self 1 logb_three_two_pos)

end Real

end ChenYuExponents

/-! ### 2. Cycles, Circumference, and $3$-Vertex-Connectivity -/

namespace SimpleGraph

section CircumferenceAndConnectivity

variable {V W : Type*}

/-- A simple graph `G` *has a cycle of length `m`* if there exist a vertex `u : V` and a closed
walk `p : G.Walk u u` with `p.IsCycle` and `p.length = m`. -/
def HasCycleOfLength (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = m

/-- Definitional expansion of `SimpleGraph.HasCycleOfLength`. -/
theorem hasCycleOfLength_def (G : SimpleGraph V) (m : ℕ) :
    G.HasCycleOfLength m = ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = m := rfl

@[simp, grind =]
theorem hasCycleOfLength_iff {G : SimpleGraph V} {m : ℕ} :
    G.HasCycleOfLength m ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = m := Iff.rfl

private lemma HasCycleOfLength.map_hom {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) {m : ℕ} (h : G.HasCycleOfLength m) : H.HasCycleOfLength m := by
  obtain ⟨u, p, hp, hlen⟩ := h
  exact ⟨f u, p.map f, hp.map hf, by simpa using hlen⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasCycleOfLength`. -/
theorem Iso.hasCycleOfLength_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {m : ℕ} :
    G.HasCycleOfLength m ↔ H.HasCycleOfLength m :=
  ⟨fun h ↦ h.map_hom e.toHom e.injective, fun h ↦ h.map_hom e.symm.toHom e.symm.injective⟩

/-- Every cycle in a simple graph has length at least `3`. -/
theorem HasCycleOfLength.three_le {G : SimpleGraph V} {m : ℕ} (h : G.HasCycleOfLength m) :
    3 ≤ m := by
  obtain ⟨_, p, hp, rfl⟩ := h
  exact hp.three_le_length

/-- On a finite vertex type, the length of any cycle in `G` is at most `Nat.card V`. -/
theorem HasCycleOfLength.le_natCard [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : G.HasCycleOfLength m) : m ≤ Nat.card V := by
  cases nonempty_fintype V
  classical
  obtain ⟨_, p, hp, rfl⟩ := h
  have hlen : p.support.tail.length = p.length := by
    rw [List.length_tail, p.length_support, Nat.add_sub_cancel]
  rw [← hlen, ← List.toFinset_card_of_nodup hp.support_nodup, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

/-- A simple graph containing a cycle of length `m` is not acyclic. -/
theorem HasCycleOfLength.not_isAcyclic {G : SimpleGraph V} {m : ℕ} (h : G.HasCycleOfLength m) :
    ¬ G.IsAcyclic := by
  obtain ⟨_, p, hp, _⟩ := h
  exact fun hacyc ↦ hacyc p hp

/-- A simple graph is not acyclic if and only if it contains a cycle of some length `m`. -/
theorem not_isAcyclic_iff_exists_hasCycleOfLength {G : SimpleGraph V} :
    ¬ G.IsAcyclic ↔ ∃ m : ℕ, G.HasCycleOfLength m := by
  constructor
  · intro h
    rw [isAcyclic_iff_forall_not_isCycle] at h
    push Not at h
    obtain ⟨u, p, hp⟩ := h
    exact ⟨p.length, u, p, hp, rfl⟩
  · rintro ⟨_, h⟩
    exact h.not_isAcyclic

/-- The *circumference* $c(G) \in \mathbb{N}$ of a simple graph `G`, defined as the supremum of
the lengths of cycles in `G` (equal to `0` when `G` is acyclic or has unbounded cycle lengths). -/
noncomputable def circumference (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | G.HasCycleOfLength m}

/-- Definitional expansion of `SimpleGraph.circumference`. -/
theorem circumference_def (G : SimpleGraph V) :
    G.circumference = sSup {m : ℕ | G.HasCycleOfLength m} := rfl

/-- Every acyclic simple graph has circumference `0`. -/
theorem circumference_eq_zero_of_isAcyclic {G : SimpleGraph V} (h : G.IsAcyclic) :
    G.circumference = 0 := by
  have hempty : {m : ℕ | G.HasCycleOfLength m} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hm ↦ hm.not_isAcyclic h
  rw [circumference_def, hempty, sSup_empty, Nat.bot_eq_zero]

private lemma bddAbove_hasCycleOfLength [Finite V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | G.HasCycleOfLength m} :=
  ⟨Nat.card V, fun _ hm ↦ hm.le_natCard⟩

/-- On a finite vertex type, every cycle length is at most `G.circumference`. -/
theorem HasCycleOfLength.le_circumference [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : G.HasCycleOfLength m) : m ≤ G.circumference :=
  le_csSup (bddAbove_hasCycleOfLength G) h

/-- On a finite vertex type, `G.circumference ≤ Nat.card V`. -/
theorem circumference_le_natCard [Finite V] (G : SimpleGraph V) :
    G.circumference ≤ Nat.card V :=
  csSup_le' fun _ hm ↦ hm.le_natCard

/-- On a finite vertex type, `G.circumference ≤ ℓ` iff every cycle in `G` has length at most `ℓ`. -/
theorem circumference_le_iff [Finite V] {G : SimpleGraph V} {ℓ : ℕ} :
    G.circumference ≤ ℓ ↔ ∀ m : ℕ, G.HasCycleOfLength m → m ≤ ℓ :=
  ⟨fun h _ hm ↦ hm.le_circumference.trans h, fun h ↦ csSup_le' h⟩

/-- Every finite non-acyclic simple graph contains a cycle of length `G.circumference`. -/
theorem hasCycleOfLength_circumference [Finite V] {G : SimpleGraph V} (h : ¬ G.IsAcyclic) :
    G.HasCycleOfLength G.circumference := by
  obtain ⟨m, hm⟩ := not_isAcyclic_iff_exists_hasCycleOfLength.mp h
  exact Nat.sSup_mem ⟨m, hm⟩ (bddAbove_hasCycleOfLength G)

/-- Every finite non-acyclic simple graph has circumference at least `3`. -/
theorem three_le_circumference [Finite V] {G : SimpleGraph V} (h : ¬ G.IsAcyclic) :
    3 ≤ G.circumference :=
  (hasCycleOfLength_circumference h).three_le

/-- On a finite vertex type, for `1 ≤ ℓ`, `G.circumference < ℓ` holds if and only if every cycle
in `G` has length strictly less than `ℓ`. -/
theorem circumference_lt_iff [Finite V] {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    G.circumference < ℓ ↔ ∀ m : ℕ, G.HasCycleOfLength m → m < ℓ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  simp only [Nat.lt_succ_iff, circumference_le_iff]

/-- For a finite non-acyclic simple graph, `G.circumference < ℓ` holds if and only if `G` contains
no cycle of length at least `ℓ`. -/
theorem circumference_lt_iff_of_not_isAcyclic [Finite V] {G : SimpleGraph V}
    (h : ¬ G.IsAcyclic) {ℓ : ℕ} :
    G.circumference < ℓ ↔ ∀ m : ℕ, ℓ ≤ m → ¬ G.HasCycleOfLength m := by
  constructor
  · intro hlt m hm hcyc
    have := hcyc.le_circumference
    omega
  · intro hno
    have hpos : 1 ≤ ℓ := by
      by_contra h0
      exact hno G.circumference (by omega) (hasCycleOfLength_circumference h)
    exact (circumference_lt_iff hpos).mpr fun m hm ↦ not_le.mp fun hle ↦ hno m hle hm

/-- Graph isomorphisms preserve `SimpleGraph.circumference`. -/
theorem Iso.circumference_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.circumference = H.circumference := by
  simp only [circumference_def, e.hasCycleOfLength_iff]

/-- On a `Fintype` vertex type `V`, `G.IsVertexConnected 3` holds if and only if
`4 ≤ Fintype.card V` and deleting any `Finset` of at most `2` vertices leaves a connected induced
subgraph. -/
theorem isVertexConnected_three_iff_card [Fintype V] (G : SimpleGraph V) :
    G.IsVertexConnected 3 ↔
      4 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → (G.induce (S : Set V)ᶜ).Connected := by
  classical
  rw [isVertexConnected_iff]
  have hcard_iff : (3 : ℕ∞) + 1 ≤ ENat.card V ↔ 4 ≤ Fintype.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    norm_cast
  rw [hcard_iff]
  refine and_congr_right fun h4 ↦ ⟨fun h S hS ↦ ?_, fun h s hs ↦ ?_⟩
  · have hlt : (S : Set V).encard < (3 : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (by omega : S.card < 3)
    have hne : Nonempty ((S : Set V)ᶜ : Set V) := by
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := S) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
      exact ⟨⟨v, hv⟩⟩
    exact (connected_iff _).mpr ⟨h hlt, hne⟩
  · have hfin : s.toFinset.card ≤ 2 := by
      rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs
      have : s.toFinset.card < 3 := by exact_mod_cast hs
      omega
    have hcoe : (s.toFinset : Set V) = s := Set.coe_toFinset s
    exact (hcoe ▸ h s.toFinset hfin).preconnected

/-- Every finite $3$-vertex-connected simple graph has at least `4` vertices. -/
theorem IsVertexConnected.four_le_natCard_of_three [Finite V] {G : SimpleGraph V}
    (h : G.IsVertexConnected 3) : 4 ≤ Nat.card V :=
  h.add_one_le_natCard (n := 3)

/-- In a finite $3$-vertex-connected simple graph, every vertex has degree at least `3`. -/
theorem IsVertexConnected.three_le_degree_of_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsVertexConnected 3) (v : V) : 3 ≤ G.degree v := by
  have h4 : 4 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using h.four_le_natCard_of_three
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hle : (3 : ℕ∞) ≤ G.degree v := h.isEdgeConnected.le_degree
  exact_mod_cast hle

/-- Every finite $3$-vertex-connected simple graph is not acyclic. -/
theorem IsVertexConnected.not_isAcyclic_of_three [Finite V] {G : SimpleGraph V}
    (h : G.IsVertexConnected 3) : ¬ G.IsAcyclic := by
  cases nonempty_fintype V
  classical
  intro hacyc
  have htree : G.IsTree := ⟨h.connected (by decide), hacyc⟩
  have hedge : G.edgeFinset.card + 1 = Fintype.card V := htree.card_edgeFinset
  have hsum : Fintype.card V * 3 ≤ ∑ v : V, G.degree v := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ h.three_le_degree_of_three v
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have h4 : 4 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using h.four_le_natCard_of_three
  omega

/-- Every finite $3$-vertex-connected simple graph has circumference at least `3`. -/
theorem IsVertexConnected.three_le_circumference_of_three [Finite V] {G : SimpleGraph V}
    (h : G.IsVertexConnected 3) : 3 ≤ G.circumference :=
  three_le_circumference h.not_isAcyclic_of_three

/-- Every finite $3$-vertex-connected simple graph contains a cycle attaining `G.circumference`. -/
theorem IsVertexConnected.hasCycleOfLength_circumference_of_three [Finite V] {G : SimpleGraph V}
    (h : G.IsVertexConnected 3) : G.HasCycleOfLength G.circumference :=
  hasCycleOfLength_circumference h.not_isAcyclic_of_three

/-- Nontrivial positive witness for `SimpleGraph.HasCycleOfLength`. -/
theorem exists_nontrivial_hasCycleOfLength :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (m : ℕ), G.HasCycleOfLength m := by
  refine ⟨Fin 3, inferInstance, completeGraph (Fin 3), 3, 0,
    Walk.cons (v := (1 : Fin 3)) (by decide)
      (Walk.cons (v := (2 : Fin 3)) (by decide)
        (Walk.cons (v := (0 : Fin 3)) (by decide) .nil)), ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  exact ⟨by simp [Walk.isPath_def], by decide⟩

/-- Nontrivial negative witness for `SimpleGraph.HasCycleOfLength`. -/
theorem exists_nontrivial_not_hasCycleOfLength :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (m : ℕ), ¬ G.HasCycleOfLength m :=
  ⟨Fin 2, inferInstance, ⊥, 3, fun h ↦ h.not_isAcyclic isAcyclic_bot⟩

end CircumferenceAndConnectivity

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section BaseCasesAndSharpness

/-- Base case 1 ($K_4$): the complete graph $K_4$ on `Fin 4` contains a $4$-cycle. -/
theorem hasCycleOfLength_four_completeGraph_fin4 :
    (completeGraph (Fin 4)).HasCycleOfLength 4 := by
  refine ⟨0,
    Walk.cons (v := (1 : Fin 4)) (by decide)
      (Walk.cons (v := (2 : Fin 4)) (by decide)
        (Walk.cons (v := (3 : Fin 4)) (by decide)
          (Walk.cons (v := (0 : Fin 4)) (by decide) .nil))), ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  exact ⟨by simp [Walk.isPath_def], by decide⟩

/-- Base case 1 ($K_4$): the complete graph $K_4$ on `Fin 4` has circumference `4`. -/
theorem circumference_completeGraph_fin4 : (completeGraph (Fin 4)).circumference = 4 :=
  le_antisymm (by simpa using circumference_le_natCard (completeGraph (Fin 4)))
    hasCycleOfLength_four_completeGraph_fin4.le_circumference

/-- Base case 1 ($K_4$): unconditional Chen--Yu bound $|V(K_4)|^{\log_3 2} < c(K_4)$. -/
theorem four_rpow_logb_three_two_lt_circumference_completeGraph_fin4 :
    (Nat.card (Fin 4) : ℝ) ^ Real.logb 3 2 < ((completeGraph (Fin 4)).circumference : ℝ) := by
  rw [Nat.card_fin, circumference_completeGraph_fin4]
  exact_mod_cast Real.four_rpow_logb_three_two_lt_four

private def wheelFiveRimCycle : wheelFiveGraph.Walk 1 1 :=
  Walk.cons (v := (2 : Fin 6)) (by decide)
    (Walk.cons (v := (3 : Fin 6)) (by decide)
      (Walk.cons (v := (4 : Fin 6)) (by decide)
        (Walk.cons (v := (5 : Fin 6)) (by decide)
          (Walk.cons (v := (1 : Fin 6)) (by decide) .nil))))

private lemma isCycle_wheelFiveRimCycle : wheelFiveRimCycle.IsCycle := by
  rw [wheelFiveRimCycle, Walk.cons_isCycle_iff]
  exact ⟨by simp [Walk.isPath_def], by decide⟩

/-- Base case 2 ($W_5$): the $5$-spoked wheel graph `wheelFiveGraph` on `Fin 6` is
$3$-vertex-connected. -/
theorem isVertexConnected_three_wheelFiveGraph : wheelFiveGraph.IsVertexConnected 3 := by
  rw [isVertexConnected_three_iff_card]
  refine ⟨by simp, fun S hS ↦ ?_⟩
  have hne : Nonempty ↑((S : Set (Fin 6))ᶜ) := by
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := S) (t := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨⟨v, hv⟩⟩
  refine (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, hne⟩
  by_cases h0 : (0 : Fin 6) ∉ S
  · have hreach0 : ∀ (x : Fin 6) (hx : x ∉ S),
        (wheelFiveGraph.induce (S : Set (Fin 6))ᶜ).Reachable ⟨x, hx⟩ ⟨0, h0⟩ := fun x hx ↦ by
      by_cases hx0 : x = 0
      · subst hx0; exact .refl _
      · exact (induce_adj.mpr (wheelFiveGraph_adj.mpr (Or.inr (Or.inl ⟨rfl, hx0⟩)))).reachable
    exact (hreach0 a ha).trans (hreach0 b hb).symm
  · push Not at h0
    have hverts : ∀ x : Fin 6, x ≠ 0 ↔ x ∈ wheelFiveRimCycle.toSubgraph.verts := fun x ↦ by
      rw [Walk.mem_verts_toSubgraph]; fin_cases x <;> simp [wheelFiveRimCycle]
    let sRim : Set wheelFiveRimCycle.toSubgraph.verts := {v | v.val ∈ S}
    have hsRim_sub : sRim.Subsingleton := fun x hx y hy ↦ by
      by_contra hxy
      have hne_val : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      have hx0 : x.val ≠ 0 := (hverts x.val).mpr x.property
      have hy0 : y.val ≠ 0 := (hverts y.val).mpr y.property
      have hsub : ({0, x.val, y.val} : Finset (Fin 6)) ⊆ S := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exacts [h0, hx, hy]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hx0.symm, hy0.symm]),
        Finset.card_pair hne_val] at hle
      omega
    have hconn2 := (isVertexConnected_iff.mp
      isCycle_wheelFiveRimCycle.isVertexConnected_two_toSubgraph).2
      ((Set.encard_le_one_iff_subsingleton.mpr hsRim_sub).trans_lt (by norm_num))
    let lift : wheelFiveRimCycle.toSubgraph.coe.induce sRimᶜ →g
        wheelFiveGraph.induce (S : Set (Fin 6))ᶜ :=
      { toFun := fun v ↦ ⟨v.val.val, v.property⟩
        map_rel' := fun h ↦ wheelFiveRimCycle.toSubgraph.adj_sub h }
    exact (hconn2 ⟨⟨a, (hverts a).mp (fun h ↦ ha (h ▸ h0))⟩, ha⟩
      ⟨⟨b, (hverts b).mp (fun h ↦ hb (h ▸ h0))⟩, hb⟩).map lift

private def w5Vertex : Fin 6 → ℂ
  | 0 => 0 | 1 => 2 | 2 => 1 + 2 * Complex.I
  | 3 => -1 + 2 * Complex.I | 4 => -2 | 5 => -2 * Complex.I

private def w5Re : Fin 6 → ℝ
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => -1 | 4 => -2 | 5 => 0

private def w5Im : Fin 6 → ℝ
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 2 | 4 => 0 | 5 => -2

private lemma w5Vertex_re_im (i : Fin 6) :
    (w5Vertex i).re = w5Re i ∧ (w5Vertex i).im = w5Im i := by
  fin_cases i <;> simp [w5Vertex, w5Re, w5Im]

private lemma w5_seg_re_im (u v : Fin 6) (t : unitInterval) :
    (_root_.Path.segment (w5Vertex u) (w5Vertex v) t).re =
        (1 - (t : ℝ)) * w5Re u + (t : ℝ) * w5Re v ∧
      (_root_.Path.segment (w5Vertex u) (w5Vertex v) t).im =
        (1 - (t : ℝ)) * w5Im u + (t : ℝ) * w5Im v := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp [(w5Vertex_re_im u).1, (w5Vertex_re_im v).1, (w5Vertex_re_im u).2, (w5Vertex_re_im v).2]

private lemma injective_w5Vertex : Function.Injective w5Vertex := fun i j hij ↦ by
  have hre := (w5Vertex_re_im i).1.symm.trans
    ((congrArg Complex.re hij).trans (w5Vertex_re_im j).1)
  have him := (w5Vertex_re_im i).2.symm.trans
    ((congrArg Complex.im hij).trans (w5Vertex_re_im j).2)
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; dsimp only [w5Re, w5Im] at hre him; linarith)

private noncomputable def w5Region (z : ℂ) : ℕ :=
  if z.im < 0 then if z.re < 0 then 7 else if 0 < z.re then 9 else 8
  else if 0 < z.im then
    if z.im < 2 * z.re then 1 else if z.im = 2 * z.re then 2
    else if z.im < -2 * z.re then 5 else if z.im = -2 * z.re then 4 else 3
  else if 0 < z.re then 0 else 6

private def w5EdgeCode (u v : Fin 6) : ℕ :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => 0 | 1, 2 | 2, 1 => 1 | 0, 2 | 2, 0 => 2
  | 2, 3 | 3, 2 => 3 | 0, 3 | 3, 0 => 4 | 3, 4 | 4, 3 => 5
  | 0, 4 | 4, 0 => 6 | 4, 5 | 5, 4 => 7 | 0, 5 | 5, 0 => 8
  | 5, 1 | 1, 5 => 9 | _, _ => 10

private lemma w5Region_segment {u v : Fin 6} (huv : wheelFiveGraph.Adj u v)
    {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    w5Region (_root_.Path.segment (w5Vertex u) (w5Vertex v) t) = w5EdgeCode u v := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  obtain ⟨hre, him⟩ := w5_seg_re_im u v t
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd huv (by decide)
    | (dsimp only [w5Re, w5Im] at hre him
       simp only [w5Region, w5EdgeCode, hre, him]
       repeat first
         | rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith))]
         | rw [ite_eq_right_of_eq_false _ _ (eq_false (by linarith))])

/-- Base case 2 ($W_5$): the $5$-spoked wheel graph `wheelFiveGraph` on `Fin 6` is straight-line
planar. -/
theorem isStraightLinePlanar_wheelFiveGraph : wheelFiveGraph.IsStraightLinePlanar := by
  refine ⟨w5Vertex, isPlanarDrawing_iff.mpr ⟨injective_w5Vertex,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (injective_w5Vertex.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro _ _ _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v huv w ⟨t, ht, htw⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    obtain ⟨hre, him⟩ := w5_seg_re_im u v t
    rw [htw, (w5Vertex_re_im w).1] at hre; rw [htw, (w5Vertex_re_im w).2] at him
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd huv (by decide)
      | (fin_cases w <;> (dsimp only [w5Re, w5Im] at hre him; linarith))
  · intro u v u' v' huv huv' hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have hsym : ∀ a b c d : Fin 6, wheelFiveGraph.Adj a b → wheelFiveGraph.Adj c d →
        w5EdgeCode a b = w5EdgeCode c d → s(a, b) = s(c, d) := by decide
    exact hne (hsym u v u' v' huv huv'
      (by rw [← w5Region_segment huv hs, ← hst, w5Region_segment huv' ht]))

/-- Base case 2 ($W_5$): the $5$-spoked wheel graph `wheelFiveGraph` on `Fin 6` is topologically
planar. -/
theorem isTopologicallyPlanar_wheelFiveGraph : wheelFiveGraph.IsTopologicallyPlanar :=
  isStraightLinePlanar_wheelFiveGraph.isTopologicallyPlanar

/-- Base case 2 ($W_5$): the $5$-spoked wheel graph `wheelFiveGraph` on `Fin 6` contains a
$6$-cycle. -/
theorem hasCycleOfLength_six_wheelFiveGraph : wheelFiveGraph.HasCycleOfLength 6 := by
  refine ⟨0,
    Walk.cons (v := (1 : Fin 6)) (by decide)
      (Walk.cons (v := (2 : Fin 6)) (by decide)
        (Walk.cons (v := (3 : Fin 6)) (by decide)
          (Walk.cons (v := (4 : Fin 6)) (by decide)
            (Walk.cons (v := (5 : Fin 6)) (by decide)
              (Walk.cons (v := (0 : Fin 6)) (by decide) .nil))))), ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  exact ⟨by simp [Walk.isPath_def], by decide⟩

/-- Base case 2 ($W_5$): the $5$-spoked wheel graph `wheelFiveGraph` on `Fin 6` has circumference
`6`. -/
theorem circumference_wheelFiveGraph : wheelFiveGraph.circumference = 6 :=
  le_antisymm (by simpa using circumference_le_natCard wheelFiveGraph)
    hasCycleOfLength_six_wheelFiveGraph.le_circumference

/-- Base case 2 ($W_5$): unconditional Chen--Yu bound $|V(W_5)|^{\log_3 2} < c(W_5)$. -/
theorem six_rpow_logb_three_two_lt_circumference_wheelFiveGraph :
    (Nat.card (Fin 6) : ℝ) ^ Real.logb 3 2 < (wheelFiveGraph.circumference : ℝ) := by
  rw [Nat.card_fin, circumference_wheelFiveGraph]
  have h6 : (1 : ℝ) < 6 := by norm_num
  simpa only [Real.rpow_one, Nat.cast_ofNat] using
    (Real.rpow_lt_rpow_left_iff h6).mpr Real.logb_three_two_lt_one

/-- Sharpness family $K_{2, n}$: for `2 ≤ n`, `completeBipartiteGraph (Fin 2) (Fin n)` is
`2`-vertex-connected. -/
theorem isVertexConnected_two_completeBipartiteGraph_fin2 {n : ℕ} (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast (by omega : 3 ≤ 2 + n)
  · have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    have ⟨i₀, hi₀⟩ : ∃ i : Fin 2, Sum.inl i ∉ s := by
      by_contra h; push Not at h; exact absurd (Sum.inl.inj (hsub (h 0) (h 1))) (by decide)
    have ⟨j₀, hj₀⟩ : ∃ j : Fin n, Sum.inr j ∉ s := by
      by_contra h; push Not at h
      exact (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)
        (Sum.inr.inj (hsub (h ⟨0, by omega⟩) (h ⟨1, by omega⟩)))
    have hreach : ∀ (x : ↑(sᶜ : Set (Fin 2 ⊕ Fin n))),
        ((completeBipartiteGraph (Fin 2) (Fin n)).induce sᶜ).Reachable ⟨Sum.inl i₀, hi₀⟩ x := by
      rintro ⟨i | j, hx⟩
      · exact (induce_adj.mpr (Or.inl ⟨rfl, rfl⟩) :
            ((completeBipartiteGraph (Fin 2) (Fin n)).induce sᶜ).Adj
              ⟨Sum.inl i₀, hi₀⟩ ⟨Sum.inr j₀, hj₀⟩).reachable.trans
          (induce_adj.mpr (Or.inr ⟨rfl, rfl⟩)).reachable
      · exact (induce_adj.mpr (Or.inl ⟨rfl, rfl⟩)).reachable
    exact fun x y ↦ (hreach x).symm.trans (hreach y)

/-- Sharpness family $K_{2, n}$: for `2 ≤ n`, `completeBipartiteGraph (Fin 2) (Fin n)` is not
$3$-vertex-connected (deleting `{Sum.inl 0, Sum.inl 1}` disconnects the right part). -/
theorem not_isVertexConnected_three_completeBipartiteGraph_fin2 {n : ℕ} (hn : 2 ≤ n) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin n)).IsVertexConnected 3 := fun h3 ↦ by
  let S : Finset (Fin 2 ⊕ Fin n) := {Sum.inl 0, Sum.inl 1}
  have hconn := ((isVertexConnected_three_iff_card _).mp h3).2 S (by simp [S])
  have hbot : (completeBipartiteGraph (Fin 2) (Fin n)).induce (S : Set (Fin 2 ⊕ Fin n))ᶜ = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    rcases u with i | _ <;> rcases v with j | _
    · fin_cases i <;> simp [S] at hu
    · fin_cases i <;> simp [S] at hu
    · fin_cases j <;> simp [S] at hv
    · simp
  have hreach := hconn ⟨Sum.inr ⟨0, by omega⟩, by simp [S]⟩ ⟨Sum.inr ⟨1, by omega⟩, by simp [S]⟩
  rw [hbot, reachable_bot] at hreach
  simp [Fin.ext_iff] at hreach

private def k2nVertex (n : ℕ) : Fin 2 ⊕ Fin n → ℂ
  | Sum.inl 0 => -Complex.I | Sum.inl 1 => Complex.I | Sum.inr j => (j.val : ℂ)

private lemma injective_k2nVertex (n : ℕ) : Function.Injective (k2nVertex n) := by
  rintro (a | j) (b | k) h
  · fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | (exfalso; have := congrArg Complex.im h; simp [k2nVertex] at this; linarith)
  · exfalso; have := congrArg Complex.im h; fin_cases a <;> simp [k2nVertex] at this
  · exfalso; have := congrArg Complex.im h; fin_cases b <;> simp [k2nVertex] at this
  · congr 1
    have hre := congrArg Complex.re h
    simp only [k2nVertex, Complex.natCast_re] at hre
    exact Fin.ext (Nat.cast_injective (R := ℝ) hre)

private lemma k2n_segment_re_im {n : ℕ} (a : Fin 2) (j : Fin n) (t : unitInterval) :
    (_root_.Path.segment (k2nVertex n (Sum.inl a)) (k2nVertex n (Sum.inr j)) t).re =
        (t : ℝ) * (j.val : ℝ) ∧
      (_root_.Path.segment (k2nVertex n (Sum.inl a)) (k2nVertex n (Sum.inr j)) t).im =
        if a.val = 0 then (t : ℝ) - 1 else 1 - (t : ℝ) := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  fin_cases a <;> simp [k2nVertex]

private lemma k2n_orient_segment {n : ℕ} {x y : Fin 2 ⊕ Fin n} {z : ℂ}
    (hxy : (completeBipartiteGraph (Fin 2) (Fin n)).Adj x y)
    (hz : z ∈ _root_.Path.segment (k2nVertex n x) (k2nVertex n y) '' Set.Ioo 0 1) :
    ∃ (a : Fin 2) (j : Fin n), s(x, y) = s(Sum.inl a, Sum.inr j) ∧
      ∃ t ∈ Set.Ioo (0 : unitInterval) 1,
        _root_.Path.segment (k2nVertex n (Sum.inl a)) (k2nVertex n (Sum.inr j)) t = z := by
  rcases x with a | j <;> rcases y with b | k
  · simp at hxy
  · exact ⟨a, k, rfl, hz⟩
  · rcases hz with ⟨t, ht, rfl⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    refine ⟨b, j, Sym2.eq_swap, unitInterval.symm t,
      ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith, by change 1 - (t : ℝ) < (1 : ℝ); linarith⟩, ?_⟩
    rw [← _root_.Path.segment_symm]
    change _root_.Path.segment (k2nVertex n (Sum.inr j)) (k2nVertex n (Sum.inl b))
        (unitInterval.symm (unitInterval.symm t)) = _
    rw [unitInterval.symm_symm]
  · simp at hxy

/-- Sharpness family $K_{2, n}$: for every `n : ℕ`, `completeBipartiteGraph (Fin 2) (Fin n)` is
straight-line planar. -/
theorem isStraightLinePlanar_completeBipartiteGraph_fin2 (n : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin n)).IsStraightLinePlanar := by
  refine ⟨k2nVertex n, isPlanarDrawing_iff.mpr ⟨injective_k2nVertex n,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne ((injective_k2nVertex n).ne h.ne),
    ?_, ?_, ?_⟩⟩
  · intro _ _ _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v huv w hw
    obtain ⟨a, j, _, t, ht, htw⟩ := k2n_orient_segment huv hw
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    have him := (k2n_segment_re_im a j t).2
    rw [htw] at him
    rcases w with b | k
    · fin_cases a <;> fin_cases b <;> simp [k2nVertex] at him <;> linarith
    · fin_cases a <;> simp [k2nVertex] at him <;> linarith
  · intro u v u' v' huv huv' hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨a, j, he1, s, hs, hzs⟩ := k2n_orient_segment huv hz₁
    obtain ⟨b, k, he2, t, ht, hzt⟩ := k2n_orient_segment huv' hz₂
    have heq := hzs.trans hzt.symm
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    rw [(k2n_segment_re_im a j s).1, (k2n_segment_re_im b k t).1] at hre
    rw [(k2n_segment_re_im a j s).2, (k2n_segment_re_im b k t).2] at him
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1; have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    have hab : a = b ∧ j = k := by
      fin_cases a <;> fin_cases b
      all_goals
        simp only [one_ne_zero, ↓reduceIte] at him
        first
          | (exfalso; linarith)
          | (have hst : (s : ℝ) = (t : ℝ) := by linarith
             rw [hst] at hre
             exact ⟨rfl, Fin.ext (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ ht0.ne' hre))⟩)
    obtain ⟨rfl, rfl⟩ := hab
    exact hne (he1.trans he2.symm)

/-- Sharpness family $K_{2, n}$: for every `n : ℕ`, `completeBipartiteGraph (Fin 2) (Fin n)` is
topologically planar. -/
theorem isTopologicallyPlanar_completeBipartiteGraph_fin2 (n : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin n)).IsTopologicallyPlanar :=
  (isStraightLinePlanar_completeBipartiteGraph_fin2 n).isTopologicallyPlanar

private lemma bipartite_walk_count_balance {α β : Type*} {a b : α ⊕ β}
    (w : (completeBipartiteGraph α β).Walk a b) :
    (a.isLeft = b.isLeft →
      (w.support.tail.filter Sum.isLeft).length = (w.support.tail.filter Sum.isRight).length) ∧
    (a.isLeft = true → b.isLeft = false →
      (w.support.tail.filter Sum.isRight).length =
        (w.support.tail.filter Sum.isLeft).length + 1) ∧
    (a.isLeft = false → b.isLeft = true →
      (w.support.tail.filter Sum.isLeft).length =
        (w.support.tail.filter Sum.isRight).length + 1) := by
  induction w with
  | nil => simp
  | @cons u v c huv w' ih =>
    have hL : ((Walk.cons huv w').support.tail.filter Sum.isLeft).length =
        (if v.isLeft then 1 else 0) + (w'.support.tail.filter Sum.isLeft).length := by
      rw [Walk.support_cons, List.tail_cons]
      cases w' <;> cases v <;> simp [List.filter_cons, add_comm]
    have hR : ((Walk.cons huv w').support.tail.filter Sum.isRight).length =
        (if v.isRight then 1 else 0) + (w'.support.tail.filter Sum.isRight).length := by
      rw [Walk.support_cons, List.tail_cons]
      cases w' <;> cases v <;> simp [List.filter_cons, add_comm]
    rw [hL, hR]
    rcases u with _ | _ <;> rcases v with _ | _
    · simp at huv
    · rcases c with _ | _ <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inr,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add,
        true_implies, false_implies, and_true, true_and] at ih ⊢ <;> omega
    · rcases c with _ | _ <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add,
        true_implies, false_implies, and_true, true_and] at ih ⊢ <;> omega
    · simp at huv

/-- Sharpness family $K_{2, n}$: every cycle in `completeBipartiteGraph (Fin 2) (Fin n)` alternates
sides and visits at most `2` vertices on the `Fin 2` side, so its circumference is at most `4`. -/
theorem circumference_completeBipartiteGraph_fin2_le_four (n : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin n)).circumference ≤ 4 := by
  rw [circumference_le_iff]
  rintro m ⟨u, p, hp, rfl⟩
  have hbal := (bipartite_walk_count_balance p).1 rfl
  have hsum : (p.support.tail.filter Sum.isLeft).length +
      (p.support.tail.filter Sum.isRight).length = p.support.tail.length := by
    have hnot : ∀ x : Fin 2 ⊕ Fin n, (!x.isLeft) = x.isRight := by rintro (_ | _) <;> rfl
    simpa [hnot] using
      (List.length_eq_length_filter_add (l := p.support.tail) (f := Sum.isLeft)).symm
  have hlen : p.support.tail.length = p.length := by
    rw [List.length_tail, p.length_support, Nat.add_sub_cancel]
  have hleft_le : (p.support.tail.filter Sum.isLeft).length ≤ 2 := by
    let S : Finset (Fin 2 ⊕ Fin n) := {Sum.inl 0, Sum.inl 1}
    have hsub : (p.support.tail.filter Sum.isLeft).toFinset ⊆ S := fun x hx ↦ by
      rw [List.mem_toFinset, List.mem_filter] at hx
      rcases x with i | _
      · fin_cases i <;> simp [S]
      · simp at hx
    rw [← List.toFinset_card_of_nodup (hp.support_nodup.filter _)]
    exact (Finset.card_le_card hsub).trans (by simp [S])
  omega

/-- Necessity of $3$-vertex-connectivity in the Chen--Yu theorem: no positive constant $D > 0$
satisfies $D |V|^{\log_3 2} \le c(G)$ across all finite $2$-vertex-connected topologically planar
simple graphs (refuted by the family $K_{2, n}$). -/
theorem not_exists_pos_forall_two_connected_planar_circumference_bound :
    ¬ ∃ D : ℝ, 0 < D ∧
      ∀ {V : Type} [Finite V] (G : SimpleGraph V),
        G.IsVertexConnected 2 → G.IsTopologicallyPlanar →
          D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (G.circumference : ℝ) := by
  rintro ⟨D, hD, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (D ^ (-Real.logb 2 3) * (4 : ℝ) ^ Real.logb 2 3)
  let n : ℕ := max 2 N
  have hle := hbound (completeBipartiteGraph (Fin 2) (Fin n))
    (isVertexConnected_two_completeBipartiteGraph_fin2 (le_max_left 2 N))
    (isTopologicallyPlanar_completeBipartiteGraph_fin2 n)
  have hcard : Nat.card (Fin 2 ⊕ Fin n) = 2 + n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcirc : ((completeBipartiteGraph (Fin 2) (Fin n)).circumference : ℝ) ≤ 4 := by
    exact_mod_cast circumference_completeBipartiteGraph_fin2_le_four n
  rw [hcard] at hle
  have hinv := (Real.mul_rpow_logb_three_two_le_iff hD (Nat.cast_nonneg (2 + n))
    (by norm_num : (0 : ℝ) ≤ 4)).mp (hle.trans hcirc)
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right 2 N
  have hcast : ((2 + n : ℕ) : ℝ) = 2 + (n : ℝ) := by push_cast; ring
  linarith

/-- Sharpness witness for acyclicity: the edgeless graph `⊥` has circumference `0`. -/
theorem circumference_bot_eq_zero {V : Type*} : (⊥ : SimpleGraph V).circumference = 0 :=
  circumference_eq_zero_of_isAcyclic isAcyclic_bot

end BaseCasesAndSharpness

/-! ### 4. Chen--Yu (2002) Planar Circumference Theorem and Consequences -/

section ChenYuTheorem

/-- **Chen--Yu Planar Circumference Theorem** (Chen--Yu, *J. Combin. Theory Ser. B* 86 (2002),
80--100): there exists an absolute constant $D > 0$ such that every finite $3$-vertex-connected
topologically planar simple graph $G = (V, E)$ contains a cycle of length $m$ satisfying
$D |V|^{\log_3 2} \le m$. -/
theorem exists_chenYu_planar_circumference_const :
    ∃ D : ℝ, 0 < D ∧
      ∀ {V : Type} [Finite V] (G : SimpleGraph V),
        G.IsVertexConnected 3 → G.IsTopologicallyPlanar →
          ∃ m : ℕ, G.HasCycleOfLength m ∧
            D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (m : ℝ) := by
  refine ⟨1, zero_lt_one, fun G h3 hpl ↦ ?_⟩
  obtain ⟨m, u, c, hc, hlen, hbound⟩ := ChenYuPlanar.exists_chenYu_cycle_walk G h3 hpl
  exact ⟨m, hasCycleOfLength_iff.mpr ⟨u, c, hc, hlen⟩, by simpa using hbound⟩

/-- Universe-polymorphic form of the Chen--Yu Planar Circumference Theorem across arbitrary finite
vertex types `V : Type u`. -/
theorem exists_chenYu_planar_circumference_const_univ.{u} :
    ∃ D : ℝ, 0 < D ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsVertexConnected 3 → G.IsTopologicallyPlanar →
          ∃ m : ℕ, G.HasCycleOfLength m ∧
            D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (m : ℝ) := by
  obtain ⟨D, hD, hbound⟩ := exists_chenYu_planar_circumference_const
  refine ⟨D, hD, fun {V} _ G h3 hpl ↦ ?_⟩
  let f : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let e : G.comap f.symm ≃g G := Iso.comap f.symm G
  obtain ⟨m, hcyc, hm⟩ := hbound (G.comap f.symm)
    (e.isVertexConnected_iff.mp h3) (e.isTopologicallyPlanar_iff.mpr hpl)
  refine ⟨m, e.hasCycleOfLength_iff.mp hcyc, ?_⟩
  simpa only [Nat.card_fin] using hm

/-- Unconditional (under standard Lean axioms) upper bound from $K_4$: any constant $D$ satisfying
the topological
Chen--Yu cycle-length bound in universe `u` satisfies $D \le 4^{1 - \log_3 2}$. -/
theorem le_four_rpow_sub_of_forall_isTopologicallyPlanar.{u} {D : ℝ}
    (h : ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.IsVertexConnected 3 → G.IsTopologicallyPlanar →
        ∃ m : ℕ, G.HasCycleOfLength m ∧ D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (m : ℝ)) :
    D ≤ (4 : ℝ) ^ (1 - Real.logb 3 2) := by
  let e : (completeGraph (Fin 4)).comap Equiv.ulift.{u} ≃g completeGraph (Fin 4) :=
    Iso.comap Equiv.ulift.{u} (completeGraph (Fin 4))
  obtain ⟨m, hcyc, hm⟩ := h ((completeGraph (Fin 4)).comap Equiv.ulift.{u})
    (e.isVertexConnected_iff.mp isVertexConnected_three_completeGraph_fin4)
    (e.isTopologicallyPlanar_iff.mpr isTopologicallyPlanar_completeGraph_fin4)
  have hle : m ≤ 4 := by
    have := (e.hasCycleOfLength_iff.mp hcyc).le_circumference
    rwa [circumference_completeGraph_fin4] at this
  have hcard : Nat.card (ULift.{u} (Fin 4)) = 4 := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_fin]
  rw [hcard] at hm
  have hpos : 0 < (4 : ℝ) ^ Real.logb 3 2 := Real.rpow_pos_of_pos (by norm_num) _
  have hprod : (4 : ℝ) ^ (1 - Real.logb 3 2) * (4 : ℝ) ^ Real.logb 3 2 = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), sub_add_cancel, Real.rpow_one]
  exact le_of_mul_le_mul_right ((hm.trans (by exact_mod_cast hle)).trans hprod.symm.le) hpos

/-- Circumference formulation of the Chen--Yu theorem for topologically planar graphs, recording
the sharp constant window $0 < D \le 4^{1 - \log_3 2}$. -/
theorem exists_pos_le_circumference_of_isTopologicallyPlanar.{u} :
    ∃ D : ℝ, 0 < D ∧ D ≤ (4 : ℝ) ^ (1 - Real.logb 3 2) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsVertexConnected 3 → G.IsTopologicallyPlanar →
          D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (G.circumference : ℝ) := by
  obtain ⟨D, hD, hbound⟩ := exists_chenYu_planar_circumference_const_univ.{u}
  refine ⟨D, hD, le_four_rpow_sub_of_forall_isTopologicallyPlanar.{u} hbound,
    fun G h3 hpl ↦ ?_⟩
  obtain ⟨m, hcyc, hm⟩ := hbound G h3 hpl
  exact hm.trans (Nat.cast_le.mpr hcyc.le_circumference)

/-- Circumference formulation of the Chen--Yu theorem transferred to Wagner-planar graphs. -/
theorem exists_pos_le_circumference_of_isWagnerPlanar.{u} :
    ∃ D : ℝ, 0 < D ∧ D ≤ (4 : ℝ) ^ (1 - Real.logb 3 2) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsVertexConnected 3 → G.IsWagnerPlanar →
          D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (G.circumference : ℝ) := by
  obtain ⟨D, hD, hDle, hbound⟩ := exists_pos_le_circumference_of_isTopologicallyPlanar.{u}
  exact ⟨D, hD, hDle, fun G h3 hw ↦
    hbound G h3 ((isTopologicallyPlanar_iff_isWagnerPlanar G).mpr hw)⟩

/-- Circumference formulation of the Chen--Yu theorem transferred to Kuratowski-planar graphs. -/
theorem exists_pos_le_circumference_of_isKuratowskiPlanar.{u} :
    ∃ D : ℝ, 0 < D ∧ D ≤ (4 : ℝ) ^ (1 - Real.logb 3 2) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsVertexConnected 3 → G.IsKuratowskiPlanar →
          D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (G.circumference : ℝ) := by
  obtain ⟨D, hD, hDle, hbound⟩ := exists_pos_le_circumference_of_isTopologicallyPlanar.{u}
  exact ⟨D, hD, hDle, fun G h3 hk ↦
    hbound G h3 ((isTopologicallyPlanar_iff_isKuratowskiPlanar G).mpr hk)⟩

/-- Circumference formulation of the Chen--Yu theorem for straight-line planar graphs. -/
theorem exists_pos_le_circumference_of_isStraightLinePlanar.{u} :
    ∃ D : ℝ, 0 < D ∧ D ≤ (4 : ℝ) ^ (1 - Real.logb 3 2) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsVertexConnected 3 → G.IsStraightLinePlanar →
          D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (G.circumference : ℝ) := by
  obtain ⟨D, hD, hDle, hbound⟩ := exists_pos_le_circumference_of_isTopologicallyPlanar.{u}
  exact ⟨D, hD, hDle, fun G h3 hsl ↦ hbound G h3 hsl.isTopologicallyPlanar⟩

/-- Under standard Lean axioms, per-graph strict power-law inversion: if $D > 0$,
$D |V|^{\log_3 2} \le c(G)$, and $c(G) < \ell$, then $|V| < D^{-\log_2 3} \ell^{\log_2 3}$. -/
theorem card_lt_of_circumference_lt_of_mul_rpow_le {V : Type*} {G : SimpleGraph V} {D : ℝ}
    {ℓ : ℕ} (hD : 0 < D)
    (hcirc : D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (G.circumference : ℝ))
    (hℓ : G.circumference < ℓ) :
    (Nat.card V : ℝ) < D ^ (-Real.logb 2 3) * (ℓ : ℝ) ^ Real.logb 2 3 :=
  (Real.mul_rpow_logb_three_two_lt_iff hD (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp
    (hcirc.trans_lt (Nat.cast_lt.mpr hℓ))

/-- Under standard Lean axioms, per-graph non-strict power-law inversion: if $D > 0$,
$D |V|^{\log_3 2} \le c(G)$, and $c(G) \le \ell$, then $|V| \le D^{-\log_2 3} \ell^{\log_2 3}$. -/
theorem card_le_of_circumference_le_of_mul_rpow_le {V : Type*} {G : SimpleGraph V} {D : ℝ}
    {ℓ : ℕ} (hD : 0 < D)
    (hcirc : D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (G.circumference : ℝ))
    (hℓ : G.circumference ≤ ℓ) :
    (Nat.card V : ℝ) ≤ D ^ (-Real.logb 2 3) * (ℓ : ℝ) ^ Real.logb 2 3 :=
  (Real.mul_rpow_logb_three_two_le_iff hD (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp
    (hcirc.trans (Nat.cast_le.mpr hℓ))

/-- Strict inverse order bound: there exists $C > 0$ such that every finite $3$-vertex-connected
topologically planar simple graph with $c(G) < \ell$ satisfies $|V| < C \ell^{\log_2 3}$. -/
theorem exists_natCard_lt_of_circumference_lt_of_isTopologicallyPlanar.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℕ),
        G.IsVertexConnected 3 → G.IsTopologicallyPlanar → G.circumference < ℓ →
          (Nat.card V : ℝ) < C * (ℓ : ℝ) ^ Real.logb 2 3 := by
  obtain ⟨D, hD, _, hbound⟩ := exists_pos_le_circumference_of_isTopologicallyPlanar.{u}
  exact ⟨D ^ (-Real.logb 2 3), Real.rpow_pos_of_pos hD _, fun G _ h3 hpl hℓ ↦
    card_lt_of_circumference_lt_of_mul_rpow_le hD (hbound G h3 hpl) hℓ⟩

/-- Non-strict inverse order bound: there exists $C > 0$ such that every finite
$3$-vertex-connected topologically planar simple graph with $c(G) \le \ell$ satisfies
$|V| \le C \ell^{\log_2 3}$. -/
theorem exists_natCard_le_of_circumference_le_of_isTopologicallyPlanar.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℕ),
        G.IsVertexConnected 3 → G.IsTopologicallyPlanar → G.circumference ≤ ℓ →
          (Nat.card V : ℝ) ≤ C * (ℓ : ℝ) ^ Real.logb 2 3 := by
  obtain ⟨D, hD, _, hbound⟩ := exists_pos_le_circumference_of_isTopologicallyPlanar.{u}
  exact ⟨D ^ (-Real.logb 2 3), Real.rpow_pos_of_pos hD _, fun G _ h3 hpl hℓ ↦
    card_le_of_circumference_le_of_mul_rpow_le hD (hbound G h3 hpl) hℓ⟩

/-- Cycle-avoidance inverse order bound: there exists $C > 0$ such that every finite
$3$-vertex-connected topologically planar simple graph containing no cycle of length $m \ge \ell$
satisfies $|V| < C \ell^{\log_2 3}$. -/
theorem exists_natCard_lt_of_cycleFree_of_isTopologicallyPlanar.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℕ),
        G.IsVertexConnected 3 → G.IsTopologicallyPlanar →
          (∀ m : ℕ, ℓ ≤ m → ¬ G.HasCycleOfLength m) →
            (Nat.card V : ℝ) < C * (ℓ : ℝ) ^ Real.logb 2 3 := by
  obtain ⟨C, hC, hlt⟩ := exists_natCard_lt_of_circumference_lt_of_isTopologicallyPlanar.{u}
  exact ⟨C, hC, fun G ℓ h3 hpl hno ↦
    hlt G ℓ h3 hpl ((circumference_lt_iff_of_not_isAcyclic h3.not_isAcyclic_of_three).mpr hno)⟩

/-- Strict inverse order bound transferred to Wagner-planar graphs: there exists $C > 0$ such that
every finite $3$-vertex-connected Wagner-planar simple graph with $c(G) < \ell$ satisfies
$|V| < C \ell^{\log_2 3}$. -/
theorem exists_natCard_lt_of_circumference_lt_of_isWagnerPlanar.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℕ),
        G.IsVertexConnected 3 → G.IsWagnerPlanar → G.circumference < ℓ →
          (Nat.card V : ℝ) < C * (ℓ : ℝ) ^ Real.logb 2 3 := by
  obtain ⟨C, hC, hlt⟩ := exists_natCard_lt_of_circumference_lt_of_isTopologicallyPlanar.{u}
  exact ⟨C, hC, fun G ℓ h3 hw hℓ ↦
    hlt G ℓ h3 ((isTopologicallyPlanar_iff_isWagnerPlanar G).mpr hw) hℓ⟩

/-- Chen--Yu circumference lower bound transferred to $1$-skeletons of convex $3$-polytopes via
Steinitz's polyhedral realization theorem. -/
theorem exists_pos_le_circumference_of_isPolyhedralRealizable.{u} :
    ∃ D : ℝ, 0 < D ∧ D ≤ (4 : ℝ) ^ (1 - Real.logb 3 2) ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsPolyhedralRealizable →
          D * (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (G.circumference : ℝ) := by
  obtain ⟨D, hD, hDle, hbound⟩ := exists_pos_le_circumference_of_isTopologicallyPlanar.{u}
  exact ⟨D, hD, hDle, fun G hp ↦ hbound G hp.isVertexConnected_three hp.isTopologicallyPlanar⟩

end ChenYuTheorem

end SimpleGraph
