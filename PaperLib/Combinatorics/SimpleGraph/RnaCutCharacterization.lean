module

public import PaperLib.Combinatorics.SimpleGraph.CyclePower
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import Mathlib.Tactic.FinCases

/-!
# Cut-Edge Characterization, Elementary Graph Families, and Polynomial-Time *rna* Conjecture

This module complements `PaperLib.Combinatorics.SimpleGraph.ParitySigned` and
`PaperLib.Combinatorics.SimpleGraph.CyclePower` with exact *rna* number evaluations for paths,
stars, and wheels, the bridge characterization of $\sigma^-(G) = 1$, and the open polynomial-time
computability conjecture for $\sigma^-(G)$:

1. **Elementary families** (Acharya–Kureethara 2021; Acharya–Kureethara–Zaslavsky 2021):
   - `SimpleGraph.rnaNumber_pathGraph`: `(pathGraph n).rnaNumber = 1` for `2 ≤ n`.
   - `SimpleGraph.rnaNumber_starGraph` and `SimpleGraph.rnaNumber_completeBipartite_unit`:
     `(starGraph r).rnaNumber = Fintype.card V / 2` and
     `(completeBipartiteGraph Unit (Fin n)).rnaNumber = (n + 1) / 2`.
   - `SimpleGraph.rnaNumber_wheelGraph`: `(wheelGraph m).rnaNumber = (m + 1) / 2 + 2` for
     `3 ≤ m` (note `wheelGraph m` has `m + 1` vertices).
2. **Cut-edge characterization of $\sigma^-(G) = 1$** (Acharya–Kureethara–Zaslavsky 2021):
   - `SimpleGraph.bridgeSide`: the reachable component of `u` in `G.deleteEdges {s(u, v)}`.
   - `SimpleGraph.rnaNumber_eq_one_iff_exists_isBridge`: a finite connected graph `G` has
     `G.rnaNumber = 1` if and only if it admits a bridge `G.IsBridge s(u, v)` whose two
     `deleteEdges`-components differ in cardinality by at most `1`.
   - `SimpleGraph.rnaNumber_bridgeJoin_eq_one`: joining two connected finite graphs of orders
     differing by at most `1` by a bridge yields `rnaNumber = 1`.
   - `SimpleGraph.two_le_rnaNumber_of_even_regular`: every finite connected even-regular graph
     on at least two vertices has `2 ≤ G.rnaNumber`.
3. **Open polynomial-time *rna* conjecture** (Sehrawat–Bhattacharjya 2021):
   - `SimpleGraph.RnaPolyTimeConjecture`: `Prop` asserting that `I ↦ I.2.rnaNumber` on
     `FinGraph` is computable in deterministic polynomial time under `encodeFinGraph` and
     `encodeBinaryNat`.
4. **Concrete `[Nontrivial]` witnesses**:
   - `SimpleGraph.rnaNumber_pathGraph_four`, `SimpleGraph.rnaNumber_wheelGraph_four`,
     `SimpleGraph.not_rnaNumber_eq_one_cycleGraph_four`.

## Main declarations

* `SimpleGraph.rnaNumber_pathGraph`, `SimpleGraph.rnaNumber_starGraph`,
  `SimpleGraph.rnaNumber_completeBipartite_unit`, `SimpleGraph.rnaNumber_wheelGraph`.
* `SimpleGraph.bridgeSide`, `SimpleGraph.bridgeSide_def`, `SimpleGraph.mem_bridgeSide_iff`,
  `SimpleGraph.rnaNumber_eq_one_iff_exists_isBridge`, `SimpleGraph.rnaNumber_bridgeJoin_eq_one`,
  `SimpleGraph.two_le_rnaNumber_of_even_regular`.
* `SimpleGraph.RnaPolyTimeConjecture`, `SimpleGraph.rnaPolyTimeConjecture_def`,
  `SimpleGraph.rnaPolyTimeConjecture_iff`.
* `SimpleGraph.rnaNumber_pathGraph_four`, `SimpleGraph.rnaNumber_wheelGraph_four`,
  `SimpleGraph.not_rnaNumber_eq_one_cycleGraph_four`.

## References

* Deepak Sehrawat, Bikash Bhattacharjya, *RNA Number of Some Parity Signed Generalized Petersen
  Graphs*, arXiv:2110.03264 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Elementary Graph Families: Paths, Stars, and Wheels -/

section Families

private lemma rnaNumber_congr_adj {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) : G.rnaNumber = H.rnaNumber := by
  subst h
  congr 1

/-- **Path *rna* number** (Acharya–Kureethara 2021): every path `pathGraph n` with `2 ≤ n`
vertices has *rna* number `1`. -/
theorem rnaNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).rnaNumber = 1 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < n / 2
  have hS_eq : S = (Finset.range (n / 2)).attach.map
      ⟨fun i ↦ ⟨i.val, by have := Finset.mem_range.mp i.property; omega⟩,
        fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Fin.ext_iff, true_and, Subtype.exists, Finset.mem_range]
    exact ⟨fun hx ↦ ⟨x.val, hx, rfl⟩, fun ⟨a, ha, hae⟩ ↦ hae ▸ ha⟩
  have hS_card : S.card = Fintype.card (Fin n) / 2 := by
    rw [hS_eq, Finset.card_map, Finset.card_attach, Finset.card_range, Fintype.card_fin]
  have hcut_sub : (pathGraph n).edgeBoundaryFinset S ⊆
      {s(⟨n / 2 - 1, by omega⟩, ⟨n / 2, by omega⟩)} := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
      · have hu' : u.val < n / 2 := (Finset.mem_filter.mp hu).2
        have hv' : ¬ v.val < n / 2 := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        rw [pathGraph_adj] at huv
        have hu_eq : u.val = n / 2 - 1 := by omega
        have hv_eq : v.val = n / 2 := by omega
        have hu_fin : u = ⟨n / 2 - 1, by omega⟩ := Fin.ext hu_eq
        have hv_fin : v = ⟨n / 2, by omega⟩ := Fin.ext hv_eq
        simp [hu_fin, hv_fin]
      · have hv' : v.val < n / 2 := (Finset.mem_filter.mp hv).2
        have hu' : ¬ u.val < n / 2 := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        rw [pathGraph_adj] at huv
        have hv_eq : v.val = n / 2 - 1 := by omega
        have hu_eq : u.val = n / 2 := by omega
        have hv_fin : v = ⟨n / 2 - 1, by omega⟩ := Fin.ext hv_eq
        have hu_fin : u = ⟨n / 2, by omega⟩ := Fin.ext hu_eq
        simp [hu_fin, hv_fin, Sym2.eq_swap]
  have hup : (pathGraph n).rnaNumber ≤ 1 :=
    (rnaNumber_le_card_edgeBoundaryFinset (pathGraph n) hS_card).trans
      ((Finset.card_le_card hcut_sub).trans (Finset.card_singleton _).le)
  have : NeZero n := ⟨by omega⟩
  have hnt : Nontrivial (Fin n) := ⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hconn1 : (pathGraph n).IsEdgeConnected 1 := isEdgeConnected_one.mpr hconn.preconnected
  have hlo : 1 ≤ (pathGraph n).rnaNumber := le_rnaNumber_of_isEdgeConnected hconn1
  omega

private lemma card_edgeBoundaryFinset_starGraph_mem {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) {S : Finset V} (hr : r ∈ S) :
    ((starGraph r).edgeBoundaryFinset S).card = Sᶜ.card := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
  have hterm : ∀ v ∈ S, ((starGraph r).neighborFinset v \ S).card =
      if v = r then Sᶜ.card else 0 := fun v _ ↦ by
    split_ifs with hv
    · subst hv
      congr 1
      ext x
      simp only [Finset.mem_sdiff, mem_neighborFinset, starGraph_adj_center_iff, Finset.mem_compl]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun h ↦ hx (h ▸ hr), hx⟩⟩
    · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro x hx
      rw [mem_neighborFinset, starGraph_adj] at hx
      rcases hx.2 with hvr | rfl
      · exact (hv hvr).elim
      · exact hr
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hr h]

private lemma card_edgeBoundaryFinset_starGraph {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (S : Finset V) :
    ((starGraph r).edgeBoundaryFinset S).card = if r ∈ S then Sᶜ.card else S.card := by
  by_cases hr : r ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, card_edgeBoundaryFinset_starGraph_mem r hr]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, ← edgeBoundaryFinset_compl,
      card_edgeBoundaryFinset_starGraph_mem r (Finset.mem_compl.mpr hr), compl_compl]

/-- **Star *rna* number** (Acharya–Kureethara 2021): for any finite vertex type `V` and center
`r : V`, `(starGraph r).rnaNumber = Fintype.card V / 2`. -/
theorem rnaNumber_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).rnaNumber = Fintype.card V / 2 := by
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  refine le_antisymm ?_ ?_
  · have hle : Fintype.card V / 2 ≤ (Finset.univ.erase r).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
    have hrS : r ∉ S := fun h ↦ (Finset.mem_erase.mp (hSsub h)).1 rfl
    have hbd := card_edgeBoundaryFinset_starGraph r S
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrS] at hbd
    exact (rnaNumber_le_card_edgeBoundaryFinset (starGraph r) hScard).trans_eq (hbd.trans hScard)
  · rw [le_rnaNumber_iff]
    intro S hS
    rw [card_edgeBoundaryFinset_starGraph r S]
    split_ifs with hr
    · rw [Finset.card_compl, hS]
      omega
    · exact hS.ge

/-- **Complete bipartite star evaluation** (Acharya–Kureethara 2021): for `n : ℕ`,
`(completeBipartiteGraph Unit (Fin n)).rnaNumber = (n + 1) / 2`. -/
theorem rnaNumber_completeBipartite_unit (n : ℕ)
    [DecidableRel (completeBipartiteGraph Unit (Fin n)).Adj] :
    (completeBipartiteGraph Unit (Fin n)).rnaNumber = (n + 1) / 2 := by
  have heq : completeBipartiteGraph Unit (Fin n) = starGraph (Sum.inl () : Unit ⊕ Fin n) := by
    ext x y
    cases x <;> cases y <;> simp [completeBipartiteGraph, starGraph_adj]
  rw [rnaNumber_congr_adj heq, rnaNumber_starGraph, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin]
  ring_nf

private lemma card_edgeBoundaryFinset_wheelGraph {m : ℕ} (S : Finset (Option (Fin m))) :
    ((wheelGraph m).edgeBoundaryFinset S).card =
      ((cycleGraph m).edgeBoundaryFinset (Finset.univ.filter fun i : Fin m ↦ some i ∈ S)).card +
        if none ∈ S then
          (Finset.univ.filter fun i : Fin m ↦ some i ∉ S).card
        else
          (Finset.univ.filter fun i : Fin m ↦ some i ∈ S).card := by
  let T : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ some i ∈ S
  let R : Finset (Sym2 (Option (Fin m))) :=
    ((cycleGraph m).edgeBoundaryFinset T).map
      ⟨Sym2.map Option.some, Sym2.map.injective (Option.some_injective _)⟩
  let Kset : Finset (Fin m) := if none ∈ S then Tᶜ else T
  let K : Finset (Sym2 (Option (Fin m))) :=
    Kset.map ⟨fun i ↦ s(none, some i), fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨_, hs⟩ | ⟨hns, _⟩
      · exact Option.some_injective _ hs
      · cases hns⟩
  have hdisj : Disjoint R K := by
    rw [Finset.disjoint_left]
    intro e heR heK
    obtain ⟨e', -, rfl⟩ := Finset.mem_map.mp heR
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp heK
    induction e' using Sym2.inductionOn with
    | _ a b =>
      change s((none : Option (Fin m)), some i) = s(some a, some b) at hi
      simp at hi
  have hpart : (wheelGraph m).edgeBoundaryFinset S = R ∪ K := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [Finset.mem_union, sym2_mem_edgeBoundaryFinset_iff]
      cases u with
      | none =>
        cases v with
        | none =>
          simp only [wheelGraph_adj, false_and, false_iff, not_or]
          refine ⟨fun heR ↦ ?_, fun heK ↦ ?_⟩
          · obtain ⟨e', -, he'⟩ := Finset.mem_map.mp heR
            induction e' using Sym2.inductionOn with
            | _ a b =>
              change s(some a, some b) = s((none : Option (Fin m)), none) at he'
              simp at he'
          · obtain ⟨i, -, hi⟩ := Finset.mem_map.mp heK
            change s((none : Option (Fin m)), some i) = s((none : Option (Fin m)), none) at hi
            simp at hi
        | some i =>
          have hnotR : s((none : Option (Fin m)), some i) ∉ R := by
            intro heR
            obtain ⟨e', -, he'⟩ := Finset.mem_map.mp heR
            induction e' using Sym2.inductionOn with
            | _ a b =>
              change s(some a, some b) = s((none : Option (Fin m)), some i) at he'
              simp at he'
          have hmemK : s((none : Option (Fin m)), some i) ∈ K ↔
              ((none ∈ S ∧ some i ∉ S) ∨ (some i ∈ S ∧ none ∉ S)) := by
            simp only [K, Finset.mem_map]
            constructor
            · rintro ⟨j, hj, hij⟩
              have hj_eq : j = i := by
                rcases Sym2.eq_iff.mp hij with ⟨_, hji⟩ | ⟨hns, _⟩
                · exact Option.some_injective _ hji
                · cases hns
              subst hj_eq
              dsimp only [Kset] at hj
              by_cases hnone : none ∈ S
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnone h, Finset.mem_compl] at hj
                exact Or.inl ⟨hnone, fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnone] at hj
                exact Or.inr ⟨(Finset.mem_filter.mp hj).2, hnone⟩
            · rintro (⟨hnone, hiS⟩ | ⟨hiS, hnone⟩)
              · refine ⟨i, ?_, rfl⟩
                dsimp only [Kset]
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hnone h, Finset.mem_compl]
                exact fun h ↦ hiS (Finset.mem_filter.mp h).2
              · refine ⟨i, ?_, rfl⟩
                dsimp only [Kset]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnone]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩
          simp only [wheelGraph_adj, true_and, hnotR, false_or, hmemK]
      | some i =>
        cases v with
        | none =>
          have hnotR : s(some i, (none : Option (Fin m))) ∉ R := by
            intro heR
            obtain ⟨e', -, he'⟩ := Finset.mem_map.mp heR
            induction e' using Sym2.inductionOn with
            | _ a b =>
              change s(some a, some b) = s(some i, (none : Option (Fin m))) at he'
              simp at he'
          have hmemK : s(some i, (none : Option (Fin m))) ∈ K ↔
              ((some i ∈ S ∧ none ∉ S) ∨ (none ∈ S ∧ some i ∉ S)) := by
            rw [Sym2.eq_swap]
            simp only [K, Finset.mem_map]
            constructor
            · rintro ⟨j, hj, hij⟩
              have hj_eq : j = i := by
                rcases Sym2.eq_iff.mp hij with ⟨_, hji⟩ | ⟨hns, _⟩
                · exact Option.some_injective _ hji
                · cases hns
              subst hj_eq
              dsimp only [Kset] at hj
              by_cases hnone : none ∈ S
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnone h, Finset.mem_compl] at hj
                exact Or.inr ⟨hnone, fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnone] at hj
                exact Or.inl ⟨(Finset.mem_filter.mp hj).2, hnone⟩
            · rintro (⟨hiS, hnone⟩ | ⟨hnone, hiS⟩)
              · refine ⟨i, ?_, rfl⟩
                dsimp only [Kset]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnone]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩
              · refine ⟨i, ?_, rfl⟩
                dsimp only [Kset]
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hnone h, Finset.mem_compl]
                exact fun h ↦ hiS (Finset.mem_filter.mp h).2
          simp only [wheelGraph_adj, true_and, hnotR, false_or, hmemK]
        | some j =>
          have hnotK : s(some i, some j) ∉ K := by
            intro heK
            obtain ⟨k, -, hk⟩ := Finset.mem_map.mp heK
            change s((none : Option (Fin m)), some k) = s(some i, some j) at hk
            simp at hk
          have hmemR : s(some i, some j) ∈ R ↔
              (cycleGraph m).Adj i j ∧ ((some i ∈ S ∧ some j ∉ S) ∨ (some j ∈ S ∧ some i ∉ S)) := by
            simp only [R, Finset.mem_map, Embedding.coeFn_mk]
            constructor
            · rintro ⟨e', he', heq⟩
              have he'_eq : e' = s(i, j) := by
                apply Sym2.map.injective (Option.some_injective _)
                simpa using heq
              subst he'_eq
              obtain ⟨hadj, hside⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he'
              refine ⟨hadj, ?_⟩
              rcases hside with ⟨hi, hj⟩ | ⟨hj, hi⟩
              · exact Or.inl ⟨(Finset.mem_filter.mp hi).2,
                  fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩
              · exact Or.inr ⟨(Finset.mem_filter.mp hj).2,
                  fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)⟩
            · rintro ⟨hadj, hside⟩
              refine ⟨s(i, j), sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj, ?_⟩, rfl⟩
              rcases hside with ⟨hi, hj⟩ | ⟨hj, hi⟩
              · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
                  fun h ↦ hj (Finset.mem_filter.mp h).2⟩
              · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩,
                  fun h ↦ hi (Finset.mem_filter.mp h).2⟩
          simpa [wheelGraph_adj, hnotK, or_false] using hmemR.symm
  have hTc : Tᶜ = Finset.univ.filter fun i : Fin m ↦ some i ∉ S := by
    ext i
    simp [T]
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  simp only [R, K, Finset.card_map]
  congr 1
  by_cases hnone : none ∈ S
  · simp [Kset, ite_eq_left_iff.mpr fun h ↦ absurd hnone h, hTc]
  · simp [Kset, ite_eq_right_iff.mpr fun h ↦ absurd h hnone, T]

private lemma card_edgeBoundaryFinset_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [d1 : DecidableRel G.Adj] [d2 : DecidableRel H.Adj] (h : G = H)
    (S : Finset V) :
    (G.edgeBoundaryFinset S).card = (H.edgeBoundaryFinset S).card := by
  subst h
  cases Subsingleton.elim d1 d2
  rfl

private lemma two_le_card_edgeBoundaryFinset_cycleGraph {m : ℕ} (hm : 3 ≤ m)
    {T : Finset (Fin m)} (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) :
    2 ≤ ((cycleGraph m).edgeBoundaryFinset T).card := by
  by_cases hm3 : m = 3
  · subst hm3
    rw [card_edgeBoundaryFinset_congr cycleGraph_three_eq_top T]
    have hcard : (((⊤ : SimpleGraph (Fin 3)).edgeBoundaryFinset T)).card = T.card * Tᶜ.card := by
      rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
      have hterm : ∀ v ∈ T, ((⊤ : SimpleGraph (Fin 3)).neighborFinset v \ T).card = Tᶜ.card :=
        fun v hv ↦ by
          congr 1
          ext x
          simp only [Finset.mem_sdiff, mem_neighborFinset, top_adj, Finset.mem_compl]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun h ↦ hx (h ▸ hv), hx⟩⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr hT
    have hTcpos : 1 ≤ Tᶜ.card := Finset.one_le_card.mpr hTc
    have hsum : T.card + Tᶜ.card = 3 := by simp [Finset.card_add_card_compl]
    nlinarith
  · have hm4 : 4 ≤ m := by omega
    rw [card_edgeBoundaryFinset_congr (stepGraph_one_eq_cycleGraph (by omega)).symm T]
    exact two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
      (Nat.gcd_one_right m) hT hTc

/-- **Wheel *rna* number** (Acharya–Kureethara–Zaslavsky 2021): for `3 ≤ m`, the wheel graph
`wheelGraph m` on `m + 1` vertices has *rna* number `(m + 1) / 2 + 2`. -/
theorem rnaNumber_wheelGraph {m : ℕ} (hm : 3 ≤ m) :
    (wheelGraph m).rnaNumber = (m + 1) / 2 + 2 := by
  have : NeZero m := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · let T : Finset (Fin m) := stepArc 1 (0 : Fin m) ((m + 1) / 2)
    let S : Finset (Option (Fin m)) := T.map ⟨Option.some, Option.some_injective (Fin m)⟩
    have hT_card : T.card = (m + 1) / 2 :=
      card_stepArc_of_coprime (Nat.gcd_one_right m) 0 (by omega)
    have hS_card : S.card = Fintype.card (Option (Fin m)) / 2 := by
      rw [Finset.card_map, hT_card, Fintype.card_option, Fintype.card_fin]
    have hnone : none ∉ S := by
      simp [S]
    have hfilt_eq : (Finset.univ.filter fun i : Fin m ↦ some i ∈ S) = T := by
      ext i
      simp [S]
    have hrim_card : ((cycleGraph m).edgeBoundaryFinset T).card = 2 := by
      by_cases hm3 : m = 3
      · subst hm3
        have hT2 : T.card = 2 := by simp [hT_card]
        have hTc1 : Tᶜ.card = 1 := by
          have := Finset.card_add_card_compl T
          simp only [Fintype.card_fin] at this
          omega
        rw [card_edgeBoundaryFinset_congr cycleGraph_three_eq_top T,
          card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
        have hterm : ∀ v ∈ T, ((⊤ : SimpleGraph (Fin 3)).neighborFinset v \ T).card = Tᶜ.card :=
          fun v hv ↦ by
            congr 1
            ext x
            simp only [Finset.mem_sdiff, mem_neighborFinset, top_adj, Finset.mem_compl]
            exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun h ↦ hx (h ▸ hv), hx⟩⟩
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hT2, hTc1]
      · have hm4 : 4 ≤ m := by omega
        rw [card_edgeBoundaryFinset_congr (stepGraph_one_eq_cycleGraph (by omega)).symm T]
        exact card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega) (Nat.gcd_one_right m)
          (by omega) (by omega) 0
    have hbd : ((wheelGraph m).edgeBoundaryFinset S).card = (m + 1) / 2 + 2 := by
      rw [card_edgeBoundaryFinset_wheelGraph, ite_eq_right_iff.mpr fun h ↦ absurd h hnone,
        hfilt_eq, hrim_card, hT_card]
      omega
    exact (rnaNumber_le_card_edgeBoundaryFinset (wheelGraph m) hS_card).trans_eq hbd
  · rw [le_rnaNumber_iff]
    intro S hS
    rw [Fintype.card_option, Fintype.card_fin] at hS
    let T : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ some i ∈ S
    let Tc : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ some i ∉ S
    have hTc_eq : Tc = Tᶜ := by
      ext i
      simp [T, Tc]
    have hT_map : S.erase none = T.map ⟨Option.some, Option.some_injective (Fin m)⟩ := by
      ext x
      cases x <;> simp [T]
    have hT_card : T.card = (S.erase none).card := by
      rw [hT_map, Finset.card_map]
    have hsumT : T.card + Tᶜ.card = m := by simp [Finset.card_add_card_compl]
    rw [card_edgeBoundaryFinset_wheelGraph]
    change ((cycleGraph m).edgeBoundaryFinset T).card + (if none ∈ S then Tc.card else T.card) ≥
      (m + 1) / 2 + 2
    by_cases hnone : none ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnone h, hTc_eq]
      have hcard_er : (S.erase none).card = S.card - 1 := Finset.card_erase_of_mem hnone
      have hT_pos : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTc_pos : Tᶜ.Nonempty := Finset.card_pos.mp (by omega)
      have hrim := two_le_card_edgeBoundaryFinset_cycleGraph hm hT_pos hTc_pos
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnone]
      have hcard_er : (S.erase none).card = S.card :=
        congrArg Finset.card (Finset.erase_eq_self.mpr hnone)
      have hT_pos : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTc_pos : Tᶜ.Nonempty := Finset.card_pos.mp (by omega)
      have hrim := two_le_card_edgeBoundaryFinset_cycleGraph hm hT_pos hTc_pos
      omega

end Families

/-! ### 2. Cut-Edge Characterization of $\sigma^-(G) = 1$ -/

section CutEdgeCharacterization

/-- The bridge side of `u` relative to `v` in `G`: the set of vertices reachable from `u` in the
graph `G.deleteEdges {s(u, v)}` obtained by removing the edge `s(u, v)`. -/
@[expose] noncomputable def bridgeSide {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    Finset V :=
  let _ := Classical.decPred fun x : V ↦ (G.deleteEdges {s(u, v)}).Reachable u x
  Finset.univ.filter fun x ↦ (G.deleteEdges {s(u, v)}).Reachable u x

/-- Definitional expansion of `SimpleGraph.bridgeSide`. -/
theorem bridgeSide_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    G.bridgeSide u v =
      (let _ := Classical.decPred fun x : V ↦ (G.deleteEdges {s(u, v)}).Reachable u x
       Finset.univ.filter fun x ↦ (G.deleteEdges {s(u, v)}).Reachable u x) :=
  rfl

/-- Membership in `G.bridgeSide u v` is reachability from `u` in `G.deleteEdges {s(u, v)}`. -/
@[simp, grind =]
theorem mem_bridgeSide_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {u v x : V} :
    x ∈ G.bridgeSide u v ↔ (G.deleteEdges {s(u, v)}).Reachable u x := by
  classical
  simp [bridgeSide]

private lemma adj_of_isBridge_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (hb : G.IsBridge s(u, v)) : G.Adj u v := by
  by_contra hnadj
  have hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := isBridge_iff.mp hb
  obtain ⟨p⟩ := hconn u v
  have hmem : s(u, v) ∉ p.edges := fun he ↦ hnadj (p.adj_of_mem_edges he)
  exact hnot ⟨p.toDeleteEdges {s(u, v)} fun e he heF ↦ hmem (heF ▸ he)⟩

private lemma edgeBoundaryFinset_bridgeSide_eq_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {u v : V}
    (hb : G.IsBridge s(u, v)) :
    G.edgeBoundaryFinset (G.bridgeSide u v) = {s(u, v)} := by
  have huv : G.Adj u v := adj_of_isBridge_connected hconn hb
  have hnot_uv : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := isBridge_iff.mp hb
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [sym2_mem_edgeBoundaryFinset_iff, mem_bridgeSide_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
      · by_contra hne
        have hadj : (G.deleteEdges {s(u, v)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, hne⟩
        exact hy (hx.trans hadj.reachable)
      · by_contra hne
        have hne' : s(y, x) ≠ s(u, v) := fun h ↦ hne (Sym2.eq_swap.trans h)
        have hadj : (G.deleteEdges {s(u, v)}).Adj y x := deleteEdges_adj.mpr ⟨hxy.symm, hne'⟩
        exact hx (hy.trans hadj.reachable)
    · intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨huv, Or.inl ⟨Reachable.refl _, hnot_uv⟩⟩
      · exact ⟨huv.symm, Or.inr ⟨Reachable.refl _, hnot_uv⟩⟩

private lemma bridgeSide_swap_eq_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (hb : G.IsBridge s(u, v)) :
    G.bridgeSide v u = (G.bridgeSide u v)ᶜ := by
  classical
  have hnot_uv : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := isBridge_iff.mp hb
  have hbd := edgeBoundaryFinset_bridgeSide_eq_singleton hconn hb
  have hcompl_side : ∀ {a w : V} (p : G.Walk a w),
      w = u → a ∉ G.bridgeSide u v → (G.deleteEdges {s(u, v)}).Reachable a v := by
    intro a w p hw hx
    induction p with
    | nil =>
      rw [hw] at hx
      exact (hx (by simp)).elim
    | @cons x b c hab q ih =>
      by_cases hbS : b ∈ G.bridgeSide u v
      · have he : s(x, b) ∈ G.edgeBoundaryFinset (G.bridgeSide u v) :=
          sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hab, Or.inr ⟨hbS, hx⟩⟩
        rw [hbd, Finset.mem_singleton] at he
        rcases Sym2.eq_iff.mp he with ⟨hxu, _⟩ | ⟨hxv, _⟩
        · exact (hx (hxu ▸ by simp)).elim
        · exact hxv ▸ Reachable.refl _
      · have hne : s(x, b) ≠ s(u, v) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hxu, _⟩ | ⟨_, hbu⟩
          · exact hx (hxu ▸ by simp)
          · exact hbS (hbu ▸ by simp)
        have hadj : (G.deleteEdges {s(u, v)}).Adj x b := deleteEdges_adj.mpr ⟨hab, hne⟩
        exact hadj.reachable.trans (ih hw hbS)
  ext x
  simp only [mem_bridgeSide_iff, Finset.mem_compl]
  rw [Sym2.eq_swap]
  constructor
  · intro hvx hux
    exact hnot_uv (hux.trans hvx.symm)
  · intro hx
    obtain ⟨p⟩ := hconn x u
    exact (hcompl_side p rfl fun h ↦ hx (mem_bridgeSide_iff.mp h)).symm

private lemma walk_subset_of_edgeBoundary_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (huS : u ∈ S) (hvS : v ∉ S) (hbd : G.edgeBoundaryFinset S = {s(u, v)})
    {x : V} (hxS : x ∈ S) {p : G.Walk u x} (hp : p.IsPath)
    {y : V} (hy : y ∈ p.support) : y ∈ S := by
  by_contra hyS
  let p₂ := p.dropUntil y hy
  obtain ⟨d, hd, hdfst, hdsnd⟩ := p₂.exists_boundary_dart (Sᶜ : Set V)
    (by simpa using hyS) (by simpa using hxS)
  have hdfst' : d.fst ∉ S := by simpa using hdfst
  have hdsnd' : d.snd ∈ S := by simpa using hdsnd
  have he : s(d.fst, d.snd) ∈ G.edgeBoundaryFinset S :=
    sym2_mem_edgeBoundaryFinset_iff.mpr ⟨d.adj, Or.inr ⟨hdsnd', hdfst'⟩⟩
  rw [hbd, Finset.mem_singleton] at he
  have hd_eq_u : d.snd = u := by
    rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact (hvS (h2 ▸ hdsnd')).elim
    · exact h2
  have hu_mem₂ : u ∈ p₂.support := hd_eq_u ▸ p₂.dart_snd_mem_support_of_mem_darts hd
  have hu_ne_y : u ≠ y := fun h ↦ hyS (h ▸ huS)
  have hu_tail : u ∈ p₂.support.tail := by
    cases hp₂ : p₂ with
    | nil =>
      rw [hp₂, Walk.support_nil, List.mem_singleton] at hu_mem₂
      exact (hu_ne_y hu_mem₂).elim
    | cons _ q =>
      rw [hp₂, Walk.support_cons] at hu_mem₂
      rw [Walk.support_cons, List.tail_cons]
      rcases List.mem_cons.mp hu_mem₂ with rfl | hq
      · exact (hu_ne_y rfl).elim
      · exact hq
  have hconcat : (p.takeUntil y hy).append p₂ = p := p.take_spec hy
  have hsupp_eq : (p.takeUntil y hy).support ++ p₂.support.tail = p.support := by
    conv_rhs => rw [← hconcat, Walk.support_append]
  have hdisj := (List.nodup_append.mp (hsupp_eq ▸ hp.support_nodup)).2.2
  exact hdisj u (Walk.start_mem_support _) u hu_tail rfl

private lemma mem_of_edgeBoundary_singleton_of_reachable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (huS : u ∈ S) (hbd : G.edgeBoundaryFinset S = {s(u, v)})
    {x : V} (hx : (G.deleteEdges {s(u, v)}).Reachable u x) : x ∈ S := by
  obtain ⟨p⟩ := hx
  suffices h : ∀ {a b : V} (q : (G.deleteEdges {s(u, v)}).Walk a b), a ∈ S → b ∈ S from h p huS
  intro a b q haS
  induction q with
  | nil => exact haS
  | @cons z w y hzw _ ih =>
    apply ih
    by_contra hwS
    have hzw' := deleteEdges_adj.mp hzw
    have he : s(z, w) ∈ G.edgeBoundaryFinset S :=
      sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hzw'.1, Or.inl ⟨haS, hwS⟩⟩
    rw [hbd, Finset.mem_singleton] at he
    exact hzw'.2 he

private lemma exists_bridge_of_edgeBoundary_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hScard : S.card = Fintype.card V / 2) {u v : V} (huS : u ∈ S) (hvS : v ∉ S)
    (hbd : G.edgeBoundaryFinset S = {s(u, v)}) :
    G.IsBridge s(u, v) ∧
      Int.natAbs (((G.bridgeSide u v).card : ℤ) - ((G.bridgeSide v u).card : ℤ)) ≤ 1 := by
  have hbr : G.IsBridge s(u, v) := by
    rw [isBridge_iff]
    intro ⟨p⟩
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart (S : Set V) huS hvS
    have hadj := deleteEdges_adj.mp d.adj
    have he_bd : s(d.fst, d.snd) ∈ G.edgeBoundaryFinset S :=
      sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj.1, Or.inl ⟨hdfst, hdsnd⟩⟩
    rw [hbd, Finset.mem_singleton] at he_bd
    exact hadj.2 he_bd
  have hside : G.bridgeSide u v = S := by
    ext x
    rw [mem_bridgeSide_iff]
    constructor
    · exact mem_of_edgeBoundary_singleton_of_reachable huS hbd
    · intro hx
      obtain ⟨p⟩ := hconn u x
      let q := p.toPath
      have hsub : ∀ y ∈ q.val.support, y ∈ S := fun y hy ↦
        walk_subset_of_edgeBoundary_singleton huS hvS hbd hx q.property hy
      refine ⟨q.val.toDeleteEdges {s(u, v)} fun e he heF ↦ ?_⟩
      rw [Set.mem_singleton_iff] at heF
      subst heF
      exact absurd (hsub _ (q.val.snd_mem_support_of_mem_edges he)) hvS
  refine ⟨hbr, ?_⟩
  rw [bridgeSide_swap_eq_compl hconn hbr, hside]
  exact (isHararySet_iff_card_eq_half_or_compl S).mpr (Or.inl hScard)

/-- **Cut-edge characterization of $\sigma^-(G) = 1$** (Acharya–Kureethara–Zaslavsky 2021):
a finite connected simple graph `G` satisfies `G.rnaNumber = 1` if and only if `G` possesses a
bridge `s(u, v)` whose two bridge sides in `G.deleteEdges {s(u, v)}` differ in size by at most
`1`. -/
theorem rnaNumber_eq_one_iff_exists_isBridge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.rnaNumber = 1 ↔
      ∃ u v : V, G.IsBridge s(u, v) ∧
        Int.natAbs (((G.bridgeSide u v).card : ℤ) - ((G.bridgeSide v u).card : ℤ)) ≤ 1 := by
  classical
  constructor
  · intro hrna
    obtain ⟨S, hScard, hcut⟩ := exists_card_edgeBoundaryFinset_eq_rnaNumber G
    rw [hrna] at hcut
    obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcut
    induction e using Sym2.inductionOn with
    | _ a b =>
      have he_mem : s(a, b) ∈ G.edgeBoundaryFinset S := by rw [heq]; simp
      obtain ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he_mem
      · exact ⟨a, b, exists_bridge_of_edgeBoundary_singleton hconn hScard ha hb heq⟩
      · exact ⟨b, a, exists_bridge_of_edgeBoundary_singleton hconn hScard hb ha
          (by rwa [Sym2.eq_swap])⟩
  · rintro ⟨u, v, hb, hdiff⟩
    have hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := isBridge_iff.mp hb
    have hne : u ≠ v := fun h ↦ hnot (h ▸ Reachable.refl u)
    have : Nontrivial V := ⟨u, v, hne⟩
    have hlo : 1 ≤ G.rnaNumber :=
      le_rnaNumber_of_isEdgeConnected (isEdgeConnected_one.mpr hconn.preconnected)
    have hswap := bridgeSide_swap_eq_compl hconn hb
    have hharary : IsHararySet (G.bridgeSide u v) := by
      rw [isHararySet_def, ← hswap]
      exact hdiff
    have hcut : (G.edgeBoundaryFinset (G.bridgeSide u v)).card = 1 := by
      rw [edgeBoundaryFinset_bridgeSide_eq_singleton hconn hb, Finset.card_singleton]
    have hup : G.rnaNumber ≤ 1 :=
      (rnaNumber_le_card_edgeBoundaryFinset_of_isHararySet G hharary).trans_eq hcut
    omega

/-- **Bridge-join specialization** (Acharya–Kureethara–Zaslavsky 2021): joining two finite
connected simple graphs `G` and `H` whose vertex cardinalities differ by at most `1` by a single
bridge `a ~ b` produces a graph with *rna* number `1`. -/
theorem rnaNumber_bridgeJoin_eq_one {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hG : G.Connected) (hH : H.Connected) (a : V) (b : W)
    (hdiff : Int.natAbs ((Fintype.card V : ℤ) - (Fintype.card W : ℤ)) ≤ 1) :
    (bridgeJoin G H a b).rnaNumber = 1 := by
  have : Nonempty (V ⊕ W) := ⟨Sum.inl a⟩
  have : Nontrivial (V ⊕ W) := ⟨Sum.inl a, Sum.inr b, Sum.inl_ne_inr⟩
  have hconn : (bridgeJoin G H a b).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hinl : ∀ u v : V, (bridgeJoin G H a b).Reachable (.inl u) (.inl v) := fun u v ↦ by
      obtain ⟨p⟩ := hG u v
      exact ⟨p.map ⟨Sum.inl, fun h ↦ (bridgeJoin_adj_inl_inl G H a b _ _).mpr h⟩⟩
    have hinr : ∀ w z : W, (bridgeJoin G H a b).Reachable (.inr w) (.inr z) := fun w z ↦ by
      obtain ⟨p⟩ := hH w z
      exact ⟨p.map ⟨Sum.inr, fun h ↦ (bridgeJoin_adj_inr_inr G H a b _ _).mpr h⟩⟩
    have hbr : (bridgeJoin G H a b).Reachable (.inl a) (.inr b) :=
      Adj.reachable ((bridgeJoin_adj_inl_inr G H a b a b).mpr ⟨rfl, rfl⟩)
    cases x with
    | inl u =>
      cases y with
      | inl v => exact hinl u v
      | inr z => exact (hinl u a).trans (hbr.trans (hinr b z))
    | inr w =>
      cases y with
      | inl v => exact (hinr w b).trans (hbr.symm.trans (hinl a v))
      | inr z => exact hinr w z
  have hlo : 1 ≤ (bridgeJoin G H a b).rnaNumber :=
    le_rnaNumber_of_isEdgeConnected (isEdgeConnected_one.mpr hconn.preconnected)
  let S : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS_card : S.card = Fintype.card V := by simp [S]
  have hSc_eq : Sᶜ = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x <;> simp [S]
  have hSc_card : Sᶜ.card = Fintype.card W := by simp [hSc_eq]
  have hharary : IsHararySet S := by
    rw [isHararySet_def, hS_card, hSc_card]
    exact hdiff
  have hcut_sub : (bridgeJoin G H a b).edgeBoundaryFinset S ⊆ {s(Sum.inl a, Sum.inr b)} := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
      · cases x with
        | inl u =>
          cases y with
          | inl v => exact absurd (by simp [S]) hy
          | inr w =>
            obtain ⟨rfl, rfl⟩ := (bridgeJoin_adj_inl_inr G H a b u w).mp hxy
            simp
        | inr w => simp [S] at hx
      · cases y with
        | inl u =>
          cases x with
          | inl v => exact absurd (by simp [S]) hx
          | inr w =>
            obtain ⟨rfl, rfl⟩ := (bridgeJoin_adj_inr_inl G H a b w u).mp hxy
            simp [Sym2.eq_swap]
        | inr w => simp [S] at hy
  have hup : (bridgeJoin G H a b).rnaNumber ≤ 1 :=
    (rnaNumber_le_card_edgeBoundaryFinset_of_isHararySet (bridgeJoin G H a b) hharary).trans
      ((Finset.card_le_card hcut_sub).trans (Finset.card_singleton _).le)
  omega

/-- **Even-regular graphs have $\sigma^-(G) \ge 2$**: every finite connected `k`-regular simple
graph with `Even k` on at least two vertices has even edge-cut sizes, hence has no bridge and
satisfies `2 ≤ G.rnaNumber`. -/
theorem two_le_rnaNumber_of_even_regular {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ} (hk : Even k)
    (hreg : G.IsRegularOfDegree k) :
    2 ≤ G.rnaNumber := by
  classical
  rw [le_rnaNumber_iff]
  intro S hS
  have hsum := sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset G S
  have hdeg : ∑ v ∈ S, G.degree v = S.card * k := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul]
  have heven_sum : Even (∑ v ∈ S, G.degree v) := by
    rw [hdeg]
    exact hk.mul_left S.card
  have heven_cut : Even ((G.edgeBoundaryFinset S).card) := by
    obtain ⟨m, hm⟩ := heven_sum
    have : (G.edgeBoundaryFinset S).card = 2 * (m - (G.induce (S : Set V)).edgeFinset.card) := by
      omega
    exact ⟨m - (G.induce (S : Set V)).edgeFinset.card, by omega⟩
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
  have h1 : 1 ≤ (G.edgeBoundaryFinset S).card :=
    (isEdgeConnected_one.mpr hconn.preconnected).le_card_edgeBoundaryFinset hS_ne hSc_ne
  obtain ⟨r, hr⟩ := heven_cut
  omega

end CutEdgeCharacterization

/-! ### 3. Open Polynomial-Time *rna* Conjecture -/

section ComplexityConjecture

/-- **Polynomial-time computability conjecture for the *rna* number** (Sehrawat–Bhattacharjya
2021): the function mapping each finite graph `I : FinGraph` (encoded via its row-major adjacency
bit-string `encodeFinGraph I`) to `I.2.rnaNumber` (encoded in binary via `encodeBinaryNat`) is
computable in deterministic polynomial time. -/
@[expose] def RnaPolyTimeConjecture : Prop :=
  Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBinaryNat
    fun I : FinGraph ↦
      let _ := Classical.decRel I.2.Adj
      I.2.rnaNumber

/-- Definitional expansion of `SimpleGraph.RnaPolyTimeConjecture`. -/
theorem rnaPolyTimeConjecture_def :
    RnaPolyTimeConjecture =
      Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBinaryNat
        (fun I : FinGraph ↦
          let _ := Classical.decRel I.2.Adj
          I.2.rnaNumber) :=
  rfl

/-- Logical characterization of `SimpleGraph.RnaPolyTimeConjecture`. -/
@[simp, grind =]
theorem rnaPolyTimeConjecture_iff :
    RnaPolyTimeConjecture ↔
      Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBinaryNat
        (fun I : FinGraph ↦
          let _ := Classical.decRel I.2.Adj
          I.2.rnaNumber) :=
  Iff.rfl

end ComplexityConjecture

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete path witness: `(pathGraph 4).rnaNumber = 1`. -/
theorem rnaNumber_pathGraph_four : (pathGraph 4).rnaNumber = 1 :=
  rnaNumber_pathGraph (by omega)

/-- Concrete wheel witness: `(wheelGraph 4).rnaNumber = 4` (on `5` vertices). -/
theorem rnaNumber_wheelGraph_four : (wheelGraph 4).rnaNumber = 4 := by
  simpa using rnaNumber_wheelGraph (m := 4) (by omega)

/-- Concrete negative witness: the connected `2`-regular cycle `C_4` satisfies
`(cycleGraph 4).rnaNumber ≠ 1`. -/
theorem not_rnaNumber_eq_one_cycleGraph_four : (cycleGraph 4).rnaNumber ≠ 1 := by
  rw [rnaNumber_cycleGraph (by omega)]
  decide

end Witnesses

end SimpleGraph
