module

public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import PaperLib.Combinatorics.SimpleGraph.EulerianLabeling
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.InhomogeneousConcentration

/-!
# Eulerian Extensions of Finite Simple Graphs

This module develops Eulerian graphs, spanning Eulerian extensions, the Eulerian extension
number, odd-degree vertex parity bounds, and the symmetric-difference common-non-neighbour parity
augmentation theorem on finite simple graphs (`SimpleGraph V`), together with concrete positive
and negative separation witnesses:

1. **Eulerian graphs**: `SimpleGraph.IsEulerianGraph`, characterized as connected finite simple
   graphs in which every vertex has even degree, together with its equivalence to the existence of
   a closed Eulerian circuit (`SimpleGraph.isEulerianGraph_iff_exists_closed_isEulerian`) on
   nonempty finite simple graphs without isolated vertices.
2. **Eulerian extensions and the Eulerian extension number**: `SimpleGraph.IsEulerianExtension`,
   `SimpleGraph.EulerianExtendable`, and `SimpleGraph.eulerianExtensionNumber` (the minimum number
   of added edges `|(H.edgeSet \ G.edgeSet)|` over all Eulerian supergraphs `H ≥ G` on `V`),
   together with attainment (`SimpleGraph.EulerianExtendable.exists_isEulerianExtension_ncard_eq`),
   upper-bound monotonicity (`SimpleGraph.IsEulerianExtension.eulerianExtensionNumber_le`), and
   vanishing on Eulerian graphs (`SimpleGraph.IsEulerianGraph.eulerianExtensionNumber_eq_zero`).
3. **Odd-degree vertex counts and the half-odd-degree lower bound**:
   `SimpleGraph.oddDegreeCount`, `SimpleGraph.halfOddDegreeCount`,
   `SimpleGraph.two_mul_halfOddDegreeCount`, `SimpleGraph.halfOddDegreeCount_eq_zero_iff`, and the
   fundamental lower bound
   `SimpleGraph.EulerianExtendable.halfOddDegreeCount_le_eulerianExtensionNumber`.
4. **Symmetric-difference common-non-neighbour parity augmentation**:
   `SimpleGraph.exists_isEulerianExtension_of_forall_pair_commonNonAdj`, proving that every
   connected finite simple graph `G` in which every pair of distinct vertices has at least one
   common non-neighbour (`0 < G.commonNonAdjCount u v`) is Eulerian-extendable with
   `G.eulerianExtensionNumber ≤ 2 * G.halfOddDegreeCount`.
5. **Concrete witnesses**: the 3-leaf star $K_{1,3}$ (`SimpleGraph.starThree` on `Fin 4`), which
   is connected with `halfOddDegreeCount = 2` yet not Eulerian-extendable
   (`SimpleGraph.not_eulerianExtendable_star_three`), and the 5-vertex path $P_5$, which is
   Eulerian-extendable with `halfOddDegreeCount = 1` and `eulerianExtensionNumber = 1`
   (`SimpleGraph.eulerianExtension_witness_pathGraph_five`).

## Main declarations

- `SimpleGraph.IsEulerianGraph`, `SimpleGraph.isEulerianGraph_def`,
  `SimpleGraph.isEulerianGraph_iff`, `SimpleGraph.IsEulerianGraph.exists_closed_isEulerian`,
  `SimpleGraph.isEulerianGraph_iff_exists_closed_isEulerian`.
- `SimpleGraph.IsEulerianExtension`, `SimpleGraph.isEulerianExtension_def`,
  `SimpleGraph.isEulerianExtension_iff`, `SimpleGraph.IsEulerianGraph.isEulerianExtension_self`,
  `SimpleGraph.IsEulerianExtension.connected`, `SimpleGraph.EulerianExtendable`,
  `SimpleGraph.eulerianExtendable_def`, `SimpleGraph.IsEulerianGraph.eulerianExtendable`,
  `SimpleGraph.EulerianExtendable.nonempty`, `SimpleGraph.EulerianExtendable.exists_connected`.
- `SimpleGraph.eulerianExtensionNumber`, `SimpleGraph.eulerianExtensionNumber_def`,
  `SimpleGraph.EulerianExtendable.exists_isEulerianExtension_ncard_eq`,
  `SimpleGraph.IsEulerianExtension.eulerianExtensionNumber_le`,
  `SimpleGraph.IsEulerianGraph.eulerianExtensionNumber_eq_zero`.
- `SimpleGraph.oddDegreeCount`, `SimpleGraph.oddDegreeCount_def`,
  `SimpleGraph.halfOddDegreeCount`, `SimpleGraph.halfOddDegreeCount_def`,
  `SimpleGraph.two_mul_halfOddDegreeCount`, `SimpleGraph.halfOddDegreeCount_eq_zero_iff`,
  `SimpleGraph.IsEulerianExtension.halfOddDegreeCount_le_ncard`,
  `SimpleGraph.EulerianExtendable.halfOddDegreeCount_le_eulerianExtensionNumber`.
- `SimpleGraph.exists_isEulerianExtension_of_forall_pair_commonNonAdj`.
- `SimpleGraph.starThree`, `SimpleGraph.not_eulerianExtendable_star_three`,
  `SimpleGraph.eulerianExtension_witness_pathGraph_five`.

## References

* Ghurumuruhan Ganesan, *Linear Eulerian Extensions of Inhomogenous Random Graphs*,
  arXiv:2305.07137 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section EulerianGraph

variable {V : Type*}

/-- A finite simple graph `G` is *Eulerian* if `G` is connected and every vertex of `G` has even
degree. -/
def IsEulerianGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∀ v : V, Even (G.degree v)

/-- Definitional expansion of `SimpleGraph.IsEulerianGraph`. -/
theorem isEulerianGraph_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsEulerianGraph = (G.Connected ∧ ∀ v : V, Even (G.degree v)) := rfl

/-- Logical characterization of `SimpleGraph.IsEulerianGraph`. -/
@[simp, grind =]
theorem isEulerianGraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsEulerianGraph ↔ G.Connected ∧ ∀ v : V, Even (G.degree v) := Iff.rfl

/-- Every Eulerian graph is connected. -/
theorem IsEulerianGraph.connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsEulerianGraph) : G.Connected :=
  hG.1

/-- Every vertex of an Eulerian graph has even degree. -/
theorem IsEulerianGraph.even_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsEulerianGraph) (v : V) : Even (G.degree v) :=
  hG.2 v

/-- Every Eulerian graph admits a closed Eulerian trail based at some vertex. -/
theorem IsEulerianGraph.exists_closed_isEulerian [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsEulerianGraph) :
    ∃ (u : V) (p : G.Walk u u), p.IsEulerian :=
  exists_vertex_closed_isEulerian_iff.mpr ⟨hG.1.nonempty, hG.1.isActiveConnected, hG.2⟩

/-- On a nonempty finite vertex type, a simple graph `G` without isolated vertices is Eulerian if
and only if `G` admits a closed Eulerian trail based at some vertex. -/
theorem isEulerianGraph_iff_exists_closed_isEulerian [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    G.IsEulerianGraph ↔ ∃ (u : V) (p : G.Walk u u), p.IsEulerian := by
  rw [isEulerianGraph_iff, exists_vertex_closed_isEulerian_iff,
    ← isActiveConnected_iff_connected_of_forall_not_isIsolated hiso]
  exact ⟨fun ⟨hact, heven⟩ ↦ ⟨‹Nonempty V›, hact, heven⟩, fun ⟨_, hact, heven⟩ ↦ ⟨hact, heven⟩⟩

end EulerianGraph

section EulerianExtension

variable {V : Type*}

/-- A simple graph `H` on `V` is an *Eulerian extension* of `G` if `G ≤ H` (`H` contains `G` as a
spanning subgraph) and `H` is an Eulerian graph (`H` is connected and every vertex has even
degree in `H`). -/
def IsEulerianExtension [Fintype V] (G H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  G ≤ H ∧ IsEulerianGraph H

/-- Definitional expansion of `SimpleGraph.IsEulerianExtension`. -/
theorem isEulerianExtension_def [Fintype V] (G H : SimpleGraph V) [DecidableRel H.Adj] :
    IsEulerianExtension G H = (G ≤ H ∧ IsEulerianGraph H) := rfl

/-- Logical characterization of `SimpleGraph.IsEulerianExtension`. -/
@[simp, grind =]
theorem isEulerianExtension_iff [Fintype V] {G H : SimpleGraph V} [DecidableRel H.Adj] :
    IsEulerianExtension G H ↔ G ≤ H ∧ IsEulerianGraph H := Iff.rfl

/-- Every Eulerian graph is an Eulerian extension of itself. -/
theorem IsEulerianGraph.isEulerianExtension_self [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsEulerianGraph) : IsEulerianExtension G G :=
  ⟨le_rfl, hG⟩

/-- Any Eulerian extension `H` of `G` is connected. -/
theorem IsEulerianExtension.connected [Fintype V] {G H : SimpleGraph V} [DecidableRel H.Adj]
    (hGH : IsEulerianExtension G H) : H.Connected :=
  hGH.2.1

/-- Every vertex has even degree in any Eulerian extension `H` of `G`. -/
theorem IsEulerianExtension.even_degree [Fintype V] {G H : SimpleGraph V} [DecidableRel H.Adj]
    (hGH : IsEulerianExtension G H) (v : V) : Even (H.degree v) :=
  hGH.2.2 v

/-- A finite simple graph `G` is *Eulerian-extendable* if there exists an Eulerian supergraph `H`
on the same vertex set `V` (`G ≤ H`). Note that `G` itself need not be connected (for instance, the
edgeless graph `⊥` on `Fin 3` extends to $K_3$). -/
def EulerianExtendable [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, @IsEulerianExtension V _ G H (Classical.decRel H.Adj)

/-- Definitional expansion of `SimpleGraph.EulerianExtendable`. -/
theorem eulerianExtendable_def [Fintype V] (G : SimpleGraph V) :
    G.EulerianExtendable =
      ∃ H : SimpleGraph V, @IsEulerianExtension V _ G H (Classical.decRel H.Adj) := rfl

/-- Every Eulerian graph is Eulerian-extendable. -/
theorem IsEulerianGraph.eulerianExtendable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsEulerianGraph) : G.EulerianExtendable :=
  ⟨G, by convert hG.isEulerianExtension_self⟩

/-- Every Eulerian-extendable graph has a nonempty vertex set. -/
theorem EulerianExtendable.nonempty [Fintype V] {G : SimpleGraph V} (hG : G.EulerianExtendable) :
    Nonempty V := by
  classical
  obtain ⟨H, hGH⟩ := hG
  exact hGH.2.1.nonempty

/-- Every Eulerian-extendable graph `G` embeds as a spanning subgraph of a connected graph `H`. -/
theorem EulerianExtendable.exists_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.EulerianExtendable) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.Connected := by
  classical
  obtain ⟨H, hGH⟩ := hG
  exact ⟨H, hGH.1, hGH.2.1⟩

/-- The *Eulerian extension number* of a finite simple graph `G`: the minimum number of added edges
`(H.edgeSet \ G.edgeSet).ncard` over all Eulerian extensions `H` of `G` (defaulting to `0` if `G`
is not Eulerian-extendable). -/
noncomputable def eulerianExtensionNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V,
    @IsEulerianExtension V _ G H (Classical.decRel H.Adj) ∧ (H.edgeSet \ G.edgeSet).ncard = k}

/-- Definitional expansion of `SimpleGraph.eulerianExtensionNumber`. -/
theorem eulerianExtensionNumber_def [Fintype V] (G : SimpleGraph V) :
    G.eulerianExtensionNumber =
      sInf {k : ℕ | ∃ H : SimpleGraph V,
        @IsEulerianExtension V _ G H (Classical.decRel H.Adj) ∧
          (H.edgeSet \ G.edgeSet).ncard = k} := rfl

/-- Every Eulerian-extendable simple graph `G` admits an Eulerian extension `H` achieving the
minimum added-edge count `G.eulerianExtensionNumber`. -/
theorem EulerianExtendable.exists_isEulerianExtension_ncard_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.EulerianExtendable) :
    ∃ H : SimpleGraph V,
      @IsEulerianExtension V _ G H (Classical.decRel H.Adj) ∧
        (H.edgeSet \ G.edgeSet).ncard = G.eulerianExtensionNumber := by
  obtain ⟨H₀, hGH₀⟩ := hG
  have hne : {k : ℕ | ∃ H : SimpleGraph V,
      @IsEulerianExtension V _ G H (Classical.decRel H.Adj) ∧
        (H.edgeSet \ G.edgeSet).ncard = k}.Nonempty :=
    ⟨(H₀.edgeSet \ G.edgeSet).ncard, H₀, hGH₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Any Eulerian extension `H` of `G` witnesses `G.eulerianExtensionNumber ≤ |E(H) \ E(G)|`. -/
theorem IsEulerianExtension.eulerianExtensionNumber_le [Fintype V] {G H : SimpleGraph V}
    [DecidableRel H.Adj] (hGH : IsEulerianExtension G H) :
    G.eulerianExtensionNumber ≤ (H.edgeSet \ G.edgeSet).ncard :=
  Nat.sInf_le ⟨H, by convert hGH, rfl⟩

/-- Every Eulerian graph has Eulerian extension number `0`. -/
theorem IsEulerianGraph.eulerianExtensionNumber_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsEulerianGraph) :
    G.eulerianExtensionNumber = 0 := by
  have hle := hG.isEulerianExtension_self.eulerianExtensionNumber_le
  simpa only [sdiff_self, Set.bot_eq_empty, Set.ncard_empty, nonpos_iff_eq_zero] using hle

end EulerianExtension

section OddDegreeParity

variable {V : Type*}

/-- The number of odd-degree vertices of a finite simple graph `G`. -/
def oddDegreeCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.oddDegreeFinset.card

/-- Definitional expansion of `SimpleGraph.oddDegreeCount`. -/
theorem oddDegreeCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.oddDegreeCount = G.oddDegreeFinset.card := rfl

/-- Half the number of odd-degree vertices of a finite simple graph `G`. By the handshaking lemma,
`G.oddDegreeCount` is always even, so `2 * G.halfOddDegreeCount = G.oddDegreeCount`. -/
def halfOddDegreeCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.oddDegreeCount / 2

/-- Definitional expansion of `SimpleGraph.halfOddDegreeCount`. -/
theorem halfOddDegreeCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.halfOddDegreeCount = G.oddDegreeCount / 2 := rfl

/-- Twice `G.halfOddDegreeCount` equals `G.oddDegreeCount`. -/
@[simp]
theorem two_mul_halfOddDegreeCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.halfOddDegreeCount = G.oddDegreeCount :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp G.even_card_oddDegreeFinset)

/-- `G.halfOddDegreeCount = 0` holds if and only if every vertex of `G` has even degree. -/
@[simp, grind =]
theorem halfOddDegreeCount_eq_zero_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.halfOddDegreeCount = 0 ↔ ∀ v : V, Even (G.degree v) := by
  have h2 := G.two_mul_halfOddDegreeCount
  rw [halfOddDegreeCount_def, oddDegreeCount_def] at h2 ⊢
  constructor
  · intro h0 v
    have hcard : G.oddDegreeFinset.card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hcard
    exact Nat.not_odd_iff_even.mp fun hodd ↦ hcard v ((G.mem_oddDegreeFinset v).mpr hodd)
  · intro heven
    have hemp : G.oddDegreeFinset = ∅ := by
      ext v
      simp only [G.mem_oddDegreeFinset, Finset.notMem_empty, iff_false]
      exact Nat.not_odd_iff_even.mpr (heven v)
    simp [hemp]

/-- Every Eulerian extension `H` of `G` adds at least `G.halfOddDegreeCount` edges, because each
added edge touches at most two odd-degree vertices of `G`. -/
theorem IsEulerianExtension.halfOddDegreeCount_le_ncard [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : IsEulerianExtension G H) :
    G.halfOddDegreeCount ≤ (H.edgeSet \ G.edgeSet).ncard := by
  classical
  let D : Finset (Sym2 V) := H.edgeFinset \ G.edgeFinset
  have hD_card : D.card = (H.edgeSet \ G.edgeSet).ncard := by
    have hcoe : (D : Set (Sym2 V)) = H.edgeSet \ G.edgeSet := by
      ext e; simp [D]
    rw [← hcoe, Set.ncard_coe_finset]
  have hdeg_split : ∀ v : V, H.degree v = G.degree v + (D.filter (v ∈ ·)).card := by
    intro v
    have hsub : G.incidenceFinset v ⊆ H.incidenceFinset v := fun e he ↦ by
      rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset] at he ⊢
      exact ⟨edgeSet_mono hGH.1 he.1, he.2⟩
    have hsdiff : H.incidenceFinset v \ G.incidenceFinset v = D.filter (v ∈ ·) := by
      ext e
      simp only [D, incidenceFinset_eq_filter, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree,
      ← Finset.card_sdiff_add_card_eq_card hsub, hsdiff, Nat.add_comm]
  have hpos_odd : ∀ v ∈ G.oddDegreeFinset, 1 ≤ (D.filter (v ∈ ·)).card := by
    intro v hv
    have hodd : Odd (G.degree v) := (G.mem_oddDegreeFinset v).mp hv
    have heven : Even (H.degree v) := hGH.even_degree v
    have hsp := hdeg_split v
    obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := heven; omega
  have hsum_le : G.oddDegreeCount ≤ ∑ v : V, (D.filter (v ∈ ·)).card := by
    calc G.oddDegreeCount
        = ∑ _v ∈ G.oddDegreeFinset, 1 := by simp [oddDegreeCount_def]
      _ ≤ ∑ v ∈ G.oddDegreeFinset, (D.filter (v ∈ ·)).card := Finset.sum_le_sum hpos_odd
      _ ≤ ∑ v : V, (D.filter (v ∈ ·)).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hdouble : ∑ v : V, (D.filter (v ∈ ·)).card = 2 * D.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter]
    have htwo : ∀ e ∈ D, (Finset.univ.filter (fun v : V ↦ v ∈ e)).card = 2 := by
      intro e he
      have heH : e ∈ H.edgeSet := mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
      induction e using Sym2.ind with | _ a b =>
        have hab : a ≠ b := H.ne_of_adj (H.mem_edgeSet.mp heH)
        have hset : (Finset.univ.filter (fun v : V ↦ v ∈ s(a, b))) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [hset, Finset.card_pair hab]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h2 := G.two_mul_halfOddDegreeCount
  omega

/-- **Fundamental lower bound**: for every Eulerian-extendable finite simple graph `G`,
`G.halfOddDegreeCount ≤ G.eulerianExtensionNumber`. -/
theorem EulerianExtendable.halfOddDegreeCount_le_eulerianExtensionNumber [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.EulerianExtendable) :
    G.halfOddDegreeCount ≤ G.eulerianExtensionNumber := by
  obtain ⟨H, hGH, hcard⟩ := hG.exists_isEulerianExtension_ncard_eq
  rw [← hcard]
  exact @IsEulerianExtension.halfOddDegreeCount_le_ncard V _ G H _ (Classical.decRel H.Adj) hGH

end OddDegreeParity

section CommonNonAdjAugmentation

variable {V : Type*}

private lemma connected_of_le {G H : SimpleGraph V} (hconn : G.Connected) (hle : G ≤ H) :
    H.Connected :=
  { preconnected := fun u v ↦ (hconn u v).mono hle
    nonempty := hconn.nonempty }

private lemma card_filter_odd_mod_two {α : Type*} (A : Finset α) (c : α → ℕ) :
    (∑ x ∈ A, c x) % 2 = (A.filter (fun x ↦ Odd (c x))).card % 2 := by
  have hsplit : (∑ x ∈ A.filter (fun x ↦ Odd (c x)), c x) +
      (∑ x ∈ A.filter (fun x ↦ ¬ Odd (c x)), c x) = ∑ x ∈ A, c x :=
    Finset.sum_filter_add_sum_filter_not A (fun x ↦ Odd (c x)) c
  have hev : Even (∑ x ∈ A.filter (fun x ↦ ¬ Odd (c x)), c x) :=
    Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) .zero fun x hx ↦
      Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hx).2
  have hodd_sum : (∑ x ∈ A.filter (fun x ↦ Odd (c x)), c x) % 2 =
      (A.filter (fun x ↦ Odd (c x))).card % 2 := by
    have hcongr : ∑ x ∈ A.filter (fun x ↦ Odd (c x)), c x =
        2 * (∑ x ∈ A.filter (fun x ↦ Odd (c x)), c x / 2) +
          (A.filter (fun x ↦ Odd (c x))).card := by
      calc ∑ x ∈ A.filter (fun x ↦ Odd (c x)), c x
          = ∑ x ∈ A.filter (fun x ↦ Odd (c x)), (2 * (c x / 2) + 1) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
              omega
        _ = (∑ x ∈ A.filter (fun x ↦ Odd (c x)), 2 * (c x / 2)) +
              (∑ _x ∈ A.filter (fun x ↦ Odd (c x)), 1) := Finset.sum_add_distrib
        _ = 2 * (∑ x ∈ A.filter (fun x ↦ Odd (c x)), c x / 2) +
              (A.filter (fun x ↦ Odd (c x))).card := by
              rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcongr]
    omega
  obtain ⟨m, hm⟩ := hev
  omega

private lemma multiset_filter_sum {ι α : Type*} (s : Finset ι)
    (f : ι → Multiset α) (P : α → Prop) [DecidablePred P] :
    (∑ i ∈ s, f i).filter P = ∑ i ∈ s, (f i).filter P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

private lemma multiset_filter_card_eq_sum_count {α : Type*} [DecidableEq α]
    (M : Multiset α) (P : α → Prop) [DecidablePred P] :
    (M.filter P).card = ∑ x ∈ M.toFinset.filter P, M.count x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : P a
    · by_cases has : a ∈ s
      · have hto : (a ::ₘ s).toFinset = s.toFinset := by
          ext x; simp [has]
        rw [Multiset.filter_cons_of_pos s ha, Multiset.card_cons, ih, hto]
        have hmem : a ∈ s.toFinset.filter P :=
          Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr has, ha⟩
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem,
          Multiset.count_cons_self]
        have hrest : ∀ x ∈ (s.toFinset.filter P).erase a, (a ::ₘ s).count x = s.count x :=
          fun x hx ↦ Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx) _
        rw [Finset.sum_congr rfl hrest]
        omega
      · have hto : (a ::ₘ s).toFinset.filter P = insert a (s.toFinset.filter P) := by
          ext x
          simp only [Multiset.mem_toFinset, Multiset.mem_cons, Finset.mem_filter,
            Finset.mem_insert]
          by_cases hxa : x = a
          · subst hxa; simp [ha]
          · simp [hxa]
        have hnot : a ∉ s.toFinset.filter P := by simp [has]
        rw [Multiset.filter_cons_of_pos s ha, Multiset.card_cons, ih, hto,
          Finset.sum_insert hnot, Multiset.count_cons_self, Multiset.count_eq_zero.mpr has]
        have hrest : ∀ x ∈ s.toFinset.filter P, (a ::ₘ s).count x = s.count x := by
          intro x hx
          have hxa : x ≠ a := fun h ↦ has (h ▸ Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
          exact Multiset.count_cons_of_ne hxa _
        rw [Finset.sum_congr rfl hrest]
        omega
    · have hto : (a ::ₘ s).toFinset.filter P = s.toFinset.filter P := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons, Finset.mem_filter]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa]
      rw [Multiset.filter_cons_of_neg s ha, ih, hto]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ (Finset.mem_filter.mp hx).2)
      exact (Multiset.count_cons_of_ne hxa s).symm

private lemma pair_multiset_filter_card [DecidableEq V] {q u v : V}
    (hqu : q ≠ u) (hqv : q ≠ v) (huv : u ≠ v) (w : V) :
    (({s(q, u), s(q, v)} : Multiset (Sym2 V)).filter (w ∈ ·)).card =
      (if w = q then 2 else 0) + (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
  classical
  have hpair : ({s(q, u), s(q, v)} : Multiset (Sym2 V)) = s(q, u) ::ₘ s(q, v) ::ₘ 0 := rfl
  rw [hpair, Multiset.filter_cons, Multiset.filter_cons, Multiset.filter_zero]
  by_cases hwq : w = q
  · subst hwq
    have h1 : w ∈ s(w, u) := Sym2.mem_mk_left _ _
    have h2 : w ∈ s(w, v) := Sym2.mem_mk_left _ _
    simp [h1, h2, hqu, hqv]
  · by_cases hwu : w = u
    · subst hwu
      have h1 : w ∈ s(q, w) := Sym2.mem_mk_right _ _
      have h2 : w ∉ s(q, v) := by simp [Sym2.mem_iff, hwq, huv]
      simp [h1, h2, hwq, huv]
    · by_cases hwv : w = v
      · subst hwv
        have h1 : w ∉ s(q, u) := by simp [Sym2.mem_iff, hwq, hwu]
        have h2 : w ∈ s(q, w) := Sym2.mem_mk_right _ _
        simp [h1, h2, hwq, hwu]
      · have h1 : w ∉ s(q, u) := by simp [Sym2.mem_iff, hwq, hwu]
        have h2 : w ∉ s(q, v) := by simp [Sym2.mem_iff, hwq, hwv]
        simp [h1, h2, hwq, hwu, hwv]

private lemma sup_fromEdgeSet_edge_and_degree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag ∧ e ∉ G.edgeSet) :
    ∃ H : SimpleGraph V,
      H = G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) ∧
      (H.edgeSet \ G.edgeSet).ncard = F.card ∧
      ∀ w : V, @SimpleGraph.degree V H w (Fintype.ofFinite _) =
        G.degree w + (F.filter (w ∈ ·)).card := by
  classical
  let H : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  refine ⟨H, rfl, ?_, ?_⟩
  · have hfrom : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) := by
      rw [edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
      exact fun he ↦ (hF e he).1
    have hH_edge : H.edgeSet = G.edgeSet ∪ (F : Set (Sym2 V)) := by
      change (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet = _
      rw [edgeSet_sup, hfrom]
    have hdisj : Disjoint G.edgeSet (F : Set (Sym2 V)) :=
      Set.disjoint_right.mpr fun e he ↦ (hF e (Finset.mem_coe.mp he)).2
    have hsdiff : H.edgeSet \ G.edgeSet = (F : Set (Sym2 V)) := by
      rw [hH_edge, Set.union_sdiff_left, sdiff_eq_left.mpr hdisj.symm]
    rw [hsdiff, Set.ncard_coe_finset]
  · intro w
    have hfrom : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) := by
      rw [edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
      exact fun he ↦ (hF e he).1
    have hH_edge : H.edgeSet = G.edgeSet ∪ (F : Set (Sym2 V)) := by
      change (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet = _
      rw [edgeSet_sup, hfrom]
    have hinc : H.incidenceFinset w = G.incidenceFinset w ∪ F.filter (w ∈ ·) := by
      ext e
      simp only [incidenceFinset_eq_filter, Finset.mem_filter, Finset.mem_union, mem_edgeFinset,
        hH_edge, Set.mem_union, Finset.mem_coe]
      tauto
    have hinc_disj : Disjoint (G.incidenceFinset w) (F.filter (w ∈ ·)) :=
      Finset.disjoint_left.mpr fun e heG heF ↦ by
        rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset] at heG
        exact (hF e (Finset.mem_filter.mp heF).1).2 heG.1
    have hdeg_eq : @SimpleGraph.degree V H w (Fintype.ofFinite _) = (H.incidenceFinset w).card := by
      rw [← card_incidenceFinset_eq_degree]
      congr
      exact Subsingleton.elim _ _
    rw [hdeg_eq, hinc, Finset.card_union_of_disjoint hinc_disj, card_incidenceFinset_eq_degree]

/-- **Symmetric-difference common-non-neighbour parity augmentation theorem**: if `G` is a
connected finite simple graph in which every pair of distinct vertices `u ≠ v` has at least one
common non-neighbour (`0 < G.commonNonAdjCount u v`), then `G` is Eulerian-extendable and
`G.eulerianExtensionNumber ≤ 2 * G.halfOddDegreeCount`.

The proof pairs the `2t` odd-degree vertices of `G`, connects each pair `{u_i, v_i}` through a
common non-neighbour `q_i` via the two-edge path `(u_i, q_i, v_i)`, and takes the symmetric
difference (modulo `2` edge multiplicity) of these `t` paths: at most `2t` non-edges of `G` are
added, each intermediate vertex `q_i` receives even degree contribution, and each odd-degree
vertex receives odd degree contribution. -/
theorem exists_isEulerianExtension_of_forall_pair_commonNonAdj [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcn : ∀ u v : V, u ≠ v → 0 < G.commonNonAdjCount u v) :
    G.EulerianExtendable ∧ G.eulerianExtensionNumber ≤ 2 * G.halfOddDegreeCount := by
  classical
  set t : ℕ := G.halfOddDegreeCount
  have hcard_eq : Fintype.card (Fin t ⊕ Fin t) = Fintype.card G.oddDegreeFinset := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, ← two_mul,
      G.two_mul_halfOddDegreeCount, oddDegreeCount_def]
  let e : Fin t ⊕ Fin t ≃ G.oddDegreeFinset := Fintype.equivOfCardEq hcard_eq
  let u : Fin t → V := fun i ↦ (e (.inl i)).val
  let v : Fin t → V := fun i ↦ (e (.inr i)).val
  have huv : ∀ i : Fin t, u i ≠ v i := fun i h ↦ by
    have heq : e (.inl i) = e (.inr i) := Subtype.ext h
    have hinj := e.injective heq
    nomatch hinj
  have hspec : ∀ i : Fin t, ∃ z : V, z ≠ u i ∧ z ≠ v i ∧ ¬ G.Adj (u i) z ∧ ¬ G.Adj (v i) z :=
    fun i ↦ commonNonAdjCount_pos_iff.mp (hcn (u i) (v i) (huv i))
  let q : Fin t → V := fun i ↦ Classical.choose (hspec i)
  have hq : ∀ i : Fin t, q i ≠ u i ∧ q i ≠ v i ∧ ¬ G.Adj (u i) (q i) ∧ ¬ G.Adj (v i) (q i) :=
    fun i ↦ Classical.choose_spec (hspec i)
  let M : Multiset (Sym2 V) := ∑ i : Fin t, ({s(q i, u i), s(q i, v i)} : Multiset (Sym2 V))
  let F : Finset (Sym2 V) := M.toFinset.filter (fun e₀ ↦ Odd (M.count e₀))
  have hF_prop : ∀ e₀ ∈ F, ¬ e₀.IsDiag ∧ e₀ ∉ G.edgeSet := by
    intro e₀ he₀
    have he₀M : e₀ ∈ M := Multiset.mem_toFinset.mp (Finset.mem_filter.mp he₀).1
    rw [Multiset.mem_sum] at he₀M
    obtain ⟨i, -, hi⟩ := he₀M
    have hpair : ({s(q i, u i), s(q i, v i)} : Multiset (Sym2 V)) =
        s(q i, u i) ::ₘ s(q i, v i) ::ₘ 0 := rfl
    rw [hpair, Multiset.mem_cons, Multiset.mem_cons] at hi
    simp only [Multiset.notMem_zero, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨Sym2.mk_isDiag_iff.not.mpr (hq i).1,
        fun hmem ↦ (hq i).2.2.1 (G.mem_edgeSet.mp hmem).symm⟩
    · exact ⟨Sym2.mk_isDiag_iff.not.mpr (hq i).2.1,
        fun hmem ↦ (hq i).2.2.2 (G.mem_edgeSet.mp hmem).symm⟩
  have hF_card : F.card ≤ 2 * t := by
    have h1 : F.card ≤ ∑ e₀ ∈ F, M.count e₀ := by
      calc F.card = ∑ _e₀ ∈ F, 1 := by simp
        _ ≤ ∑ e₀ ∈ F, M.count e₀ := Finset.sum_le_sum fun e₀ he₀ ↦ by
            obtain ⟨k, hk⟩ := (Finset.mem_filter.mp he₀).2; omega
    have h2 : ∑ e₀ ∈ F, M.count e₀ ≤ ∑ e₀ ∈ M.toFinset, M.count e₀ :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 : ∑ e₀ ∈ M.toFinset, M.count e₀ = M.card := Multiset.toFinset_sum_count_eq M
    have h4 : M.card = 2 * t := by
      simp [M, Multiset.card_sum, Nat.mul_comm]
    omega
  obtain ⟨H, hH_eq, hncard, hdeg⟩ := sup_fromEdgeSet_edge_and_degree hF_prop
  have hH_even : ∀ w : V, Even (@SimpleGraph.degree V H w (Fintype.ofFinite _)) := by
    intro w
    rw [hdeg w, Nat.even_add]
    have hmod_F : (F.filter (w ∈ ·)).card % 2 = (M.filter (w ∈ ·)).card % 2 := by
      have hfilter_eq : F.filter (w ∈ ·) =
          (M.toFinset.filter (w ∈ ·)).filter (fun e₀ ↦ Odd (M.count e₀)) := by
        ext e₀; simp only [F, Finset.mem_filter]; tauto
      rw [hfilter_eq, multiset_filter_card_eq_sum_count, card_filter_odd_mod_two]
    have hM_filter : (M.filter (w ∈ ·)).card =
        (∑ i : Fin t, if w = q i then 2 else 0) +
          ((∑ i : Fin t, if w = u i then 1 else 0) +
            (∑ i : Fin t, if w = v i then 1 else 0)) := by
      dsimp only [M]
      rw [multiset_filter_sum, Multiset.card_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pair_multiset_filter_card (hq i).1 (hq i).2.1 (huv i) w]
      omega
    have hq_even : Even (∑ i : Fin t, if w = q i then 2 else 0) :=
      Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) .zero fun i _ ↦ by
        split_ifs <;> simp
    have huv_sum :
        (∑ i : Fin t, if w = u i then 1 else 0) + (∑ i : Fin t, if w = v i then 1 else 0) =
          if w ∈ G.oddDegreeFinset then 1 else 0 := by
      have hsum_all : (∑ x : Fin t ⊕ Fin t, if w = (e x).val then 1 else 0) =
          (∑ i : Fin t, if w = u i then 1 else 0) + (∑ i : Fin t, if w = v i then 1 else 0) :=
        Fintype.sum_sum_type _
      rw [← hsum_all]
      by_cases hw : w ∈ G.oddDegreeFinset
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim), Finset.sum_eq_single (e.symm ⟨w, hw⟩)]
        · simp
        · intro x _ hx
          refine ite_eq_right_iff.mpr fun hwx ↦ ?_
          have hsub_eq : e x = ⟨w, hw⟩ := Subtype.ext hwx.symm
          exact (hx (e.eq_symm_apply.mpr hsub_eq)).elim
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim)]
        refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hwx ↦ False.elim ?_
        apply hw; rw [hwx]; exact (e x).property
    rw [hM_filter, huv_sum] at hmod_F
    obtain ⟨kq, hkq⟩ := hq_even
    by_cases hw : w ∈ G.oddDegreeFinset
    · have hodd_G : Odd (G.degree w) := (G.mem_oddDegreeFinset w).mp hw
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim)] at hmod_F
      have hodd_F : Odd (F.filter (w ∈ ·)).card := Nat.odd_iff.mpr (by omega)
      exact iff_of_false (Nat.not_even_iff_odd.mpr hodd_G) (Nat.not_even_iff_odd.mpr hodd_F)
    · have hev_G : Even (G.degree w) :=
        Nat.not_odd_iff_even.mp (mt (G.mem_oddDegreeFinset w).mpr hw)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim)] at hmod_F
      have hev_F : Even (F.filter (w ∈ ·)).card := Nat.even_iff.mpr (by omega)
      exact iff_of_true hev_G hev_F
  have hG_le_H : G ≤ H := hH_eq ▸ le_sup_left
  have hGH : @IsEulerianExtension V _ G H (Classical.decRel H.Adj) :=
    ⟨hG_le_H, connected_of_le hconn hG_le_H, by intro w; convert hH_even w⟩
  refine ⟨⟨H, hGH⟩, ?_⟩
  exact (hGH.eulerianExtensionNumber_le).trans (hncard ▸ hF_card)

end CommonNonAdjAugmentation

section SeparationWitnesses

/-- The 3-leaf star graph $K_{1,3}$ on `Fin 4` centered at `0`. -/
def starThree : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨by
    rintro u v (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inr ⟨h1, h2⟩
    · exact .inl ⟨h1, h2⟩⟩
  loopless := ⟨by
    rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact h2 h1⟩

/-- Decidability of adjacency in `SimpleGraph.starThree`. -/
instance instDecidableRelStarThreeAdj : DecidableRel starThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- **Negative separation witness ($K_{1,3}$)**: the 3-leaf star graph `starThree` on `Fin 4` is
connected with `halfOddDegreeCount = 2`, yet is not Eulerian-extendable because its center `0`
already has degree `3 = |Fin 4| - 1` (odd) in every spanning supergraph `H ≥ starThree`. -/
theorem not_eulerianExtendable_star_three :
    starThree.Connected ∧ starThree.halfOddDegreeCount = 2 ∧ ¬ starThree.EulerianExtendable := by
  classical
  have hreach0 : ∀ x : Fin 4, starThree.Reachable 0 x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; exact .rfl
    · have hadj : starThree.Adj 0 x := Or.inl ⟨rfl, hx⟩
      exact hadj.reachable
  refine ⟨{ preconnected := fun u v ↦ (hreach0 u).symm.trans (hreach0 v)
            nonempty := inferInstance }, by decide, ?_⟩
  rintro ⟨H, hGH⟩
  have h1 : H.Adj 0 1 := hGH.1 (by decide : starThree.Adj 0 1)
  have h2 : H.Adj 0 2 := hGH.1 (by decide : starThree.Adj 0 2)
  have h3 : H.Adj 0 3 := hGH.1 (by decide : starThree.Adj 0 3)
  have hsub : ({1, 2, 3} : Finset (Fin 4)) ⊆ H.neighborFinset 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hge : 3 ≤ H.degree 0 := by
    have hcard3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    have hle := Finset.card_le_card hsub
    rw [← card_neighborFinset_eq_degree]
    omega
  have hlt : H.degree 0 < 4 := H.degree_lt_card_verts 0
  have hev : Even (H.degree 0) := by convert hGH.even_degree 0
  obtain ⟨k, hk⟩ := hev
  omega

/-- **Positive benchmark witness ($P_5$)**: the 5-vertex path graph `pathGraph 5` is connected
with `halfOddDegreeCount = 1`, admits an Eulerian extension (namely `cycleGraph 5`), and has
Eulerian extension number `1`. -/
theorem eulerianExtension_witness_pathGraph_five :
    (pathGraph 5).Connected ∧
    (pathGraph 5).halfOddDegreeCount = 1 ∧
    (pathGraph 5).EulerianExtendable ∧
    (pathGraph 5).eulerianExtensionNumber = 1 := by
  have hconn : (pathGraph 5).Connected := connected_pathGraph_add_one 4
  have hhalf : (pathGraph 5).halfOddDegreeCount = 1 := by decide
  have hle_cyc : pathGraph 5 ≤ cycleGraph 5 := by
    intro u v hadj
    fin_cases u <;> fin_cases v <;> revert hadj <;> decide
  have heven_cyc : ∀ w : Fin 5, Even ((cycleGraph 5).degree w) := fun w ↦ by
    rw [cycleGraph_degree_three_le]; exact even_two
  have hGH : IsEulerianExtension (pathGraph 5) (cycleGraph 5) :=
    ⟨hle_cyc, connected_cycleGraph_add_one (n := 4), heven_cyc⟩
  have hex : (pathGraph 5).EulerianExtendable := ⟨cycleGraph 5, by convert hGH⟩
  have hlow : 1 ≤ (pathGraph 5).eulerianExtensionNumber := by
    have hle := hex.halfOddDegreeCount_le_eulerianExtensionNumber
    omega
  have hup : (pathGraph 5).eulerianExtensionNumber ≤ 1 := by
    have hcard : ((cycleGraph 5).edgeSet \ (pathGraph 5).edgeSet).ncard = 1 := by
      have hfin : ((cycleGraph 5).edgeFinset \ (pathGraph 5).edgeFinset).card = 1 := by decide
      have hcoe : (((cycleGraph 5).edgeFinset \ (pathGraph 5).edgeFinset : Finset (Sym2 (Fin 5))) :
          Set (Sym2 (Fin 5))) = (cycleGraph 5).edgeSet \ (pathGraph 5).edgeSet := by
        ext e; simp
      rwa [← hcoe, Set.ncard_coe_finset]
    rw [← hcard]
    exact hGH.eulerianExtensionNumber_le
  exact ⟨hconn, hhalf, hex, Nat.le_antisymm hup hlow⟩

end SeparationWitnesses

end SimpleGraph
