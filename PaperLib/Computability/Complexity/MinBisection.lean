module

public import PaperLib.Computability.Complexity.IndependentSet
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Density
import TauCeti.Combinatorics.Graph.Connectivity.CutCapacity

/-!
# Minimum Balanced Graph Bisection: Cut Identities, $\mathrm{NP}$ Membership, and Completeness

Establishes indicator-sum, degree-difference, and internal-edge handshaking identities for the
canonical edge-boundary cut functional `SimpleGraph.unitCutCapacity`,
defines the Minimum Balanced Graph Bisection decision problem
(`PaperLib.Computability.MinBisectionInstance`, `PaperLib.Computability.minBisectionLanguage`)
under `PaperLib.Computability.encodeMinBisection`, proves
`PaperLib.Computability.minBisectionLanguage_inNP`, constructs a direct polynomial-time Karp
reduction `PaperLib.Computability.independentSetToMinBisection` from
`Computability.independentSetLanguage`, and proves unconditional $\mathrm{NP}$-hardness,
$\mathrm{NP}$-completeness, and the $\mathrm{P} = \mathrm{NP}$ collapse criterion under standard
Lean axioms.

## Main declarations

- **Edge-boundary cut identities**:
  `PaperLib.SimpleGraph.unitCutCapacity_eq_sum_ite`,
  `PaperLib.SimpleGraph.unitCutCapacity_eq_sum_degree_sub`,
  `PaperLib.SimpleGraph.unitCutCapacity_add_twice_internal`.
- **Carrier, encoding, & witnesses**: `PaperLib.Computability.MinBisectionInstance`,
  `PaperLib.Computability.encodeMinBisection`, `PaperLib.Computability.encodeMinBisection_def`,
  `PaperLib.Computability.encodeMinBisection_apply`,
  `PaperLib.Computability.length_encodeMinBisection`,
  `PaperLib.Computability.encodeMinBisection_injective`,
  `PaperLib.Computability.minBisectionLanguage`, `PaperLib.Computability.minBisectionLanguage_def`,
  `PaperLib.Computability.mem_minBisectionLanguage_iff`,
  `PaperLib.Computability.yesWitnessMinBisection`,
  `PaperLib.Computability.noWitnessMinBisection`,
  `PaperLib.Computability.yesWitnessMinBisection_mem`,
  `PaperLib.Computability.noWitnessMinBisection_not_mem`,
  `PaperLib.Computability.exists_mem_and_not_mem_minBisectionLanguage`.
- **Token extractors & $\mathrm{NP}$ membership**:
  `PaperLib.Computability.computableInPolyTime_graph_minBisection`,
  `PaperLib.Computability.computableInPolyTime_target_minBisection`,
  `PaperLib.Computability.computableInPolyTime_numVertices_minBisection`,
  `PaperLib.Computability.minBisectionLanguage_inNP`.
- **Karp reduction & $\mathrm{NP}$-completeness**:
  `PaperLib.Computability.independentSetToMinBisection`,
  `PaperLib.Computability.independentSetToMinBisection_zero`,
  `PaperLib.Computability.independentSetToMinBisection_of_lt`,
  `PaperLib.Computability.independentSetToMinBisection_numVertices`,
  `PaperLib.Computability.independentSetToMinBisection_target`,
  `PaperLib.Computability.independentSetToMinBisection_mem_iff`,
  `PaperLib.Computability.computableInPolyTime_independentSetToMinBisection`,
  `PaperLib.Computability.polyTimeManyOneReducible_independentSet_minBisection`,
  `PaperLib.Computability.minBisectionLanguage_isNPHard`,
  `PaperLib.Computability.minBisectionLanguage_isNPComplete`,
  `PaperLib.Computability.inP_minBisectionLanguage_iff_eq`,
  `PaperLib.Computability.independentSetToMinBisection_yesWitness_mem`,
  `PaperLib.Computability.independentSetToMinBisection_noWitness_not_mem`.

## References

* Alexander Veremyev, Mikhail Goubko, *Mixed-Integer Approaches to Constrained Optimum
  Communication Spanning Tree Problem*, arXiv:2101.03872 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Section 1: Edge-Boundary Cut Identities -/

private lemma unitCutCapacity_eq_card_interedges_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.unitCutCapacity S = (G.interedges S Sᶜ).card := by
  rw [_root_.SimpleGraph.unitCutCapacity_eq_ncard, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_coe, _root_.SimpleGraph.mem_interedges_iff, Finset.mem_compl] at h
    exact ⟨h.2.2, Sym2.crosses_mk_iff.2 (.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1⟩)⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h h' he
    simp only [Finset.mem_coe, _root_.SimpleGraph.mem_interedges_iff, Finset.mem_compl] at h h'
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h.1 h'.2.1
  · intro e ⟨heG, heS⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [Set.mem_ofPred_eq, Sym2.crosses_mk_iff] at heS
      rcases heS with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨(a, b), by
          simp only [Finset.mem_coe, _root_.SimpleGraph.mem_interedges_iff, Finset.mem_compl]
          exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, heG⟩, rfl⟩
      · exact ⟨(b, a), by
          simp only [Finset.mem_coe, _root_.SimpleGraph.mem_interedges_iff, Finset.mem_compl]
          exact ⟨by exact_mod_cast hb, by exact_mod_cast ha, heG.symm⟩, Sym2.eq_swap⟩

/-- Sum-of-indicators formula for `SimpleGraph.unitCutCapacity` under decidable equality and
adjacency. -/
theorem unitCutCapacity_eq_sum_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.unitCutCapacity S = ∑ i ∈ S, ∑ j ∈ Sᶜ, if G.Adj i j then 1 else 0 := by
  rw [unitCutCapacity_eq_card_interedges_compl G S, G.interedges_def, Finset.card_filter,
    Finset.sum_product]

private lemma degree_eq_card_filter_add_sum_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (i : V) :
    G.degree i = (S.filter (G.Adj i)).card + ∑ j ∈ Sᶜ, if G.Adj i j then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree,
    show G.neighborFinset i = (G.neighborFinset i ∩ S) ∪ (G.neighborFinset i ∩ Sᶜ) from by
      ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto,
    Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr (by ext j; simp; tauto))]
  congr 1
  · congr 1; ext j; simp [and_comm]
  · rw [← Finset.card_filter]; congr 1; ext j; simp [and_comm]

/-- Degree-difference decomposition of `SimpleGraph.unitCutCapacity`:
each vertex `i ∈ S` contributes `G.degree i` minus its internal degree within `S`. -/
theorem unitCutCapacity_eq_sum_degree_sub {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.unitCutCapacity S = ∑ i ∈ S, (G.degree i - (S.filter (G.Adj i)).card) := by
  let _ := Classical.decEq V; rw [unitCutCapacity_eq_sum_ite]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hdeg := degree_eq_card_filter_add_sum_compl G S i; omega

/-- Cut-plus-internal handshaking identity: `G.unitCutCapacity S` plus twice the number of edges
of `G` induced on `S` equals the sum of degrees over `S`. -/
theorem unitCutCapacity_add_twice_internal {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.unitCutCapacity S + 2 * (G.induce (S : Set V)).edgeFinset.card =
      ∑ i ∈ S, G.degree i := by
  let _ := Classical.decEq V
  have hsum : G.unitCutCapacity S + ∑ i ∈ S, (S.filter (G.Adj i)).card =
      ∑ i ∈ S, G.degree i := by
    rw [unitCutCapacity_eq_sum_ite, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hdeg := degree_eq_card_filter_add_sum_compl G S i; omega
  have hind : ∑ i ∈ S, (S.filter (G.Adj i)).card = 2 * (G.induce (S : Set V)).edgeFinset.card := by
    rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges,
      ← Finset.sum_finset_coe (fun i ↦ (S.filter (G.Adj i)).card) S]
    refine Finset.sum_congr rfl fun x _ ↦ Eq.symm ?_
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro y hy; simp only [_root_.SimpleGraph.mem_neighborFinset,
        _root_.SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp y.property, hy⟩
    · intro y hy; simp only [Finset.mem_filter] at hy
      exact ⟨⟨y, Finset.mem_coe.mpr hy.1⟩,
        by simpa [_root_.SimpleGraph.mem_neighborFinset] using hy.2, rfl⟩
  omega

end PaperLib.SimpleGraph

namespace PaperLib.Computability

open _root_.Computability _root_.SimpleGraph PaperLib.SimpleGraph

/-! ### Section 2: Carrier, Encoding, Language, and Non-Vacuity Witnesses -/

/-- Canonical carrier for Minimum Balanced Graph Bisection: a graph paired with a cut bound. -/
abbrev MinBisectionInstance : Type := _root_.SimpleGraph.FinGraph × ℕ

/-- Canonical encoding of `(G, B) : MinBisectionInstance`, pairing
`_root_.SimpleGraph.encodeFinGraph G` with `unaryUnit B`. -/
noncomputable def encodeMinBisection : MinBisectionInstance → List (Bool ⊕ Unit) :=
  encodeProdList _root_.SimpleGraph.encodeFinGraph unaryUnit

lemma encodeMinBisection_def (I : MinBisectionInstance) :
    encodeMinBisection I = encodeProdList _root_.SimpleGraph.encodeFinGraph unaryUnit I := by rfl

@[simp, grind =] lemma encodeMinBisection_apply (G : _root_.SimpleGraph.FinGraph) (B : ℕ) :
    encodeMinBisection (G, B) =
      (_root_.SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit B).map Sum.inr := by
  exact encodeProdList_apply _root_.SimpleGraph.encodeFinGraph unaryUnit G B

@[simp, grind =] lemma length_encodeMinBisection (I : MinBisectionInstance) :
    (encodeMinBisection I).length = I.1.1 * I.1.1 + I.2 := by simp [encodeMinBisection_def]

/-- `encodeMinBisection` is injective on `MinBisectionInstance`. -/
theorem encodeMinBisection_injective : Function.Injective encodeMinBisection := by
  rintro ⟨G₁, B₁⟩ ⟨G₂, B₂⟩ h
  exact Prod.ext (_root_.SimpleGraph.encodeFinGraph_injective (by
    simpa [encodeMinBisection_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h)) (by
    simpa [encodeMinBisection_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h)

/-- The Minimum Balanced Graph Bisection language: pairs `(⟨n, G⟩, B)` with `Even n` having
`S : Finset (Fin n)` with `2 * S.card = n` and `G.unitCutCapacity S ≤ B`. -/
def minBisectionLanguage : Set MinBisectionInstance :=
  {I | Even I.1.1 ∧
    ∃ S : Finset (Fin I.1.1), 2 * S.card = I.1.1 ∧ I.1.2.unitCutCapacity S ≤ I.2}

lemma minBisectionLanguage_def :
    minBisectionLanguage = {I : MinBisectionInstance | Even I.1.1 ∧
      ∃ S : Finset (Fin I.1.1), 2 * S.card = I.1.1 ∧ I.1.2.unitCutCapacity S ≤ I.2} := by rfl

@[grind =] lemma mem_minBisectionLanguage_iff {I : MinBisectionInstance} :
    I ∈ minBisectionLanguage ↔ Even I.1.1 ∧
      ∃ S : Finset (Fin I.1.1), 2 * S.card = I.1.1 ∧ I.1.2.unitCutCapacity S ≤ I.2 := by rfl

/-- Concrete positive witness: 4 vertices with disjoint edges `{0, 1}`, `{2, 3}` and `B = 0`. -/
def yesWitnessMinBisection : MinBisectionInstance :=
  (⟨4, { Adj := fun u v ↦ u ≠ v ∧ u.val / 2 = v.val / 2
         symm := ⟨fun _ _ ⟨hne, hdiv⟩ ↦ ⟨hne.symm, hdiv.symm⟩⟩
         loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩, 0)

/-- Concrete negative witness: $K_4$ with cut bound `B = 3` (every bisection has cut `4 > 3`). -/
def noWitnessMinBisection : MinBisectionInstance := (⟨4, ⊤⟩, 3)

/-- `yesWitnessMinBisection` belongs to `minBisectionLanguage`. -/
theorem yesWitnessMinBisection_mem : yesWitnessMinBisection ∈ minBisectionLanguage := by
  classical
  rw [mem_minBisectionLanguage_iff]; refine ⟨⟨2, rfl⟩, ({0, 1} : Finset (Fin 4)), by decide, ?_⟩
  let G : SimpleGraph (Fin 4) := yesWitnessMinBisection.1.2
  change G.unitCutCapacity ({0, 1} : Finset (Fin 4)) ≤ 0
  rw [unitCutCapacity_eq_sum_ite]
  refine (Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_).le
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi hj
  have hi2 : i.val / 2 = 0 := by rcases hi with h | h <;> simp [h]
  have hj2 : j.val / 2 = 1 := by have hj4 : j.val < 4 := j.isLt; omega
  simp [G, yesWitnessMinBisection, hi2, hj2]

/-- `noWitnessMinBisection` does not belong to `minBisectionLanguage`. -/
theorem noWitnessMinBisection_not_mem : noWitnessMinBisection ∉ minBisectionLanguage := by
  rw [mem_minBisectionLanguage_iff]; rintro ⟨_, S, hcard, hcut⟩
  let S' : Finset (Fin 4) := S
  have hS : S'.card = 2 := by have : 2 * S'.card = 4 := hcard; omega
  have hcut' : (⊤ : SimpleGraph (Fin 4)).unitCutCapacity S' ≤ 3 := hcut
  rw [unitCutCapacity_eq_sum_ite] at hcut'
  have hsum : (∑ i ∈ S', ∑ j ∈ S'ᶜ, if (⊤ : SimpleGraph (Fin 4)).Adj i j then 1 else 0) =
      S'.card * (4 - S'.card) := by
    have hinner : ∀ i ∈ S',
        (∑ j ∈ S'ᶜ, if (⊤ : SimpleGraph (Fin 4)).Adj i j then 1 else 0) = 4 - S'.card := by
      intro i hi
      have h1 : ∀ j ∈ S'ᶜ, (if (⊤ : SimpleGraph (Fin 4)).Adj i j then 1 else 0) = 1 := by
        intro j hj
        have hne : i ≠ j := fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hi)
        simp [hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_compl,
        Fintype.card_fin]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  rw [hsum, hS] at hcut'
  omega

/-- Non-vacuity: `minBisectionLanguage` is nontrivial (contains both yes- and no-instances). -/
theorem exists_mem_and_not_mem_minBisectionLanguage :
    ∃ I₁ I₂ : MinBisectionInstance, I₁ ∈ minBisectionLanguage ∧ I₂ ∉ minBisectionLanguage :=
  ⟨yesWitnessMinBisection, noWitnessMinBisection, yesWitnessMinBisection_mem,
    noWitnessMinBisection_not_mem⟩

/-! ### Section 3: Polynomial-Time Token Extractors and $\mathrm{NP}$ Membership -/

section LocalCombinators
private abbrev PNat {α αΓ : Type} (ea : α → List αΓ) := ComputableInPolyTime ea unaryUnit

private abbrev PBool {α αΓ : Type} (ea : α → List αΓ) := ComputableInPolyTime ea encodeBool

private abbrev PBits {α αΓ : Type} (ea : α → List αΓ) :=
  ComputableInPolyTime ea (id : List Bool → List Bool)
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → ℕ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple (hf : PNat ea f) (hg : PNat ea g) : PBool ea (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt (hf : PNat ea f) (hg : PNat ea g) : PBool ea (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq (hf : PNat ea f) (hg : PNat ea g) : PBool ea (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {fl : α → List Bool} (hf : PBits ea fl) (hg : PNat ea g) :
    PBool ea (fun x ↦ (fl x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Extracting `I.1 : _root_.SimpleGraph.FinGraph` from `I : MinBisectionInstance` is poly-time. -/
theorem computableInPolyTime_graph_minBisection :
    ComputableInPolyTime encodeMinBisection _root_.SimpleGraph.encodeFinGraph Prod.fst := by
  exact computableInPolyTime_fst _root_.SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the cut-size bound `I.2 : ℕ` (unary) from `I : MinBisectionInstance` is poly-time. -/
theorem computableInPolyTime_target_minBisection :
    ComputableInPolyTime encodeMinBisection unaryUnit Prod.snd := by
  exact computableInPolyTime_snd _root_.SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the vertex count `I.1.1 : ℕ` (unary) from `I : MinBisectionInstance` via `Nat.sqrt`
on the adjacency-matrix bit-length is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_minBisection :
    ComputableInPolyTime encodeMinBisection unaryUnit (fun I ↦ I.1.1) :=
  (computableInPolyTime_graph_minBisection.comp
    ((computableInPolyTime_length _root_.SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [_root_.SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by simp only [List.flatMap_cons, zero_mul, zero_add,
      List.getElem?_cons_zero, Option.bind_some]; exact List.getElem?_append_left (hf a ▸ hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : _root_.SimpleGraph.FinGraph) (i j : Fin G.1) :
    (_root_.SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, _root_.SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]; congr 1; ext x; simp
  rw [← hlen, ← finRange_map_val n, List.filter_map, List.length_map]
  congr 1; exact List.filter_congr fun u _ ↦ by simp [u.isLt]

private lemma count_range_getD_eq (n : ℕ) (w : List Bool) :
    ((List.range n).filter (fun idx ↦ w.getD idx false)).length =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦ w.getD u.val false = true).card := by
  rw [show (List.range n).filter (fun idx ↦ w.getD idx false) =
      (List.range n).filter (fun idx ↦ if h : idx < n then w.getD (⟨idx, h⟩ : Fin n).val false
        else false) from List.filter_congr fun idx hidx ↦ by simp [List.mem_range.mp hidx]]
  simpa using count_range_finset_filter n (fun x ↦ w.getD x.val false)

private lemma count_range_sq_unitCutCapacity (G : _root_.SimpleGraph.FinGraph) (w : List Bool)
    (S : Finset (Fin G.1)) (hw : ∀ u : Fin G.1, w.getD u.val false = true ↔ u ∈ S) :
    ((List.range (G.1 * G.1)).filter (fun p ↦
      w.getD (p / G.1) false && !(w.getD (p % G.1) false) &&
        (_root_.SimpleGraph.encodeFinGraph G).getD p false)).length =
      G.2.unitCutCapacity S := by
  classical
  by_cases hn0 : G.1 = 0
  · rcases G with ⟨n, G₀⟩; dsimp only at hn0 ⊢; subst hn0
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
    subst hS; simp [_root_.SimpleGraph.unitCutCapacity_empty]
  have hpos : 0 < G.1 := Nat.pos_of_ne_zero hn0
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    unitCutCapacity_eq_card_interedges_compl G.2 S, G.2.interedges_def]
  refine Finset.card_bij (fun p hp ↦ (⟨p / G.1, Nat.div_lt_of_lt_mul
    (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hp)).1)⟩,
    ⟨p % G.1, Nat.mod_lt p hpos⟩)) ?_ ?_ ?_
  · intro p hp; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    have hdiv := Nat.div_lt_of_lt_mul hp.1; have hmod := Nat.mod_lt p hpos
    have hbit := encodeFinGraph_getD_entry G ⟨p / G.1, hdiv⟩ ⟨p % G.1, hmod⟩
    change (_root_.SimpleGraph.encodeFinGraph G).getD ((p / G.1) * G.1 + p % G.1) false = _ at hbit
    have hdm : (p / G.1) * G.1 + p % G.1 = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p G.1
    rw [hdm] at hbit; rw [hp.2.2] at hbit
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    exact ⟨⟨(hw _).mp hp.2.1.1, fun hm ↦ Bool.noConfusion (hp.2.1.2.symm.trans ((hw _).mpr hm))⟩,
      by simpa using hbit.symm⟩
  · intro p₁ _ p₂ _ h
    have h1 : p₁ / G.1 = p₂ / G.1 := congrArg (fun q : Fin G.1 × Fin G.1 ↦ q.1.val) h
    have h2 : p₁ % G.1 = p₂ % G.1 := congrArg (fun q : Fin G.1 × Fin G.1 ↦ q.2.val) h
    rw [← Nat.div_add_mod p₁ G.1, ← Nat.div_add_mod p₂ G.1, h1, h2]
  · intro ⟨u, v⟩ huv; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at huv
    have hdiv : (u.val * G.1 + v.val) / G.1 = u.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt v.isLt,
        Nat.zero_add]
    have hmod : (u.val * G.1 + v.val) % G.1 = v.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
    have hbit := encodeFinGraph_getD_entry G u v
    change (_root_.SimpleGraph.encodeFinGraph G).getD (u.val * G.1 + v.val) false = _ at hbit
    have hv_b : w.getD v.val false = false :=
      Bool.eq_false_iff.mpr fun ht ↦ huv.1.2 ((hw v).mp ht)
    refine ⟨u.val * G.1 + v.val, ?_, Prod.ext (Fin.ext hdiv) (Fin.ext hmod)⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true']
    exact ⟨by nlinarith [u.isLt, v.isLt], ⟨by rw [hdiv]; exact (hw u).mpr huv.1.1,
      by rw [hmod]; exact hv_b⟩, by rw [hbit]; simp [huv.2]⟩

/-- `minBisectionLanguage` belongs to `InNP encodeMinBisection`. -/
theorem minBisectionLanguage_inNP : InNP encodeMinBisection minBisectionLanguage := by
  let enc := encodeProdList encodeMinBisection (id : List Bool → List Bool)
  have hbits : PBits enc (fun p : MinBisectionInstance × List Bool ↦
      _root_.SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_minBisection).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn : PNat enc (fun p : MinBisectionInstance × List Bool ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_minBisection
  have hB : PNat enc (fun p : MinBisectionInstance × List Bool ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_minBisection
  have hw : PBits enc (fun p : MinBisectionInstance × List Bool ↦ p.2) := psnd
  have hchkEven := peq (pmod hn (pconst 2)) (pconst 0)
  have hchkLen := ple hn (hw.comp (computableInPolyTime_length (id : List Bool → List Bool)))
  have hchkCard := peq (pmul (pconst 2) (hn.count_lt (pgetD (pfst.comp hw) psnd))) hn
  have hpred := ((pgetD (pfst.comp hw) (pdiv psnd (pfst.comp hn))).and
    (pgetD (pfst.comp hw) (pmod psnd (pfst.comp hn))).not).and (pgetD (pfst.comp hbits) psnd)
  have hchkCut := ple ((pmul hn hn).count_lt hpred) hB
  refine inNP_iff.mpr ⟨Polynomial.X, _, ((hchkEven.and hchkLen).and hchkCard).and hchkCut,
    fun I ↦ ?_⟩
  simp only [mem_minBisectionLanguage_iff, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, Function.comp_apply]
  constructor
  · rintro ⟨⟨m, hm⟩, S, hcard, hcut⟩
    let w : List Bool := (List.finRange I.1.1).map fun u ↦ decide (u ∈ S)
    have hle_enc : w.length ≤ (encodeMinBisection I).length := by
      simp [w, length_encodeMinBisection]; have hsq := Nat.le_mul_self I.1.1; omega
    have hw_spec : ∀ u : Fin I.1.1, w.getD u.val false = true ↔ u ∈ S := fun u ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w])]; simp [w]
    exact ⟨w, hle_enc, ⟨⟨by omega, by simp [w]⟩, by
      rw [count_range_getD_eq, show ((Finset.univ : Finset (Fin I.1.1)).filter
        fun u ↦ w.getD u.val false = true) = S from by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hw_spec u,
        hcard]⟩, (count_range_sq_unitCutCapacity I.1 w S hw_spec).symm ▸ hcut⟩
  · rintro ⟨w, _, ⟨⟨heven, _⟩, hcard⟩, hcut⟩
    let S : Finset (Fin I.1.1) :=
      (Finset.univ : Finset (Fin I.1.1)).filter fun u ↦ w.getD u.val false = true
    exact ⟨Nat.even_iff.mpr heven, S, by rw [← count_range_getD_eq I.1.1 w]; exact hcard,
      (count_range_sq_unitCutCapacity I.1 w S (fun u ↦ by simp [S])).symm ▸ hcut⟩

/-! ### Section 4: Reduction from Independent Set and $\mathrm{NP}$-Completeness -/

private lemma card_filter_interval (N a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    (Finset.univ.filter fun w : Fin N ↦ a ≤ w.val ∧ w.val < b).card = b - a := by
  rw [← Fintype.card_fin (b - a), ← Finset.card_univ]
  exact Finset.card_bij
    (fun w hw ↦ ⟨w.val - a, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun w₁ hw₁ w₂ hw₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have heq := congrArg Fin.val h; exact Fin.ext (by dsimp only at heq; omega))
    (fun j _ ↦ ⟨⟨a + j.val, by omega⟩, by simp; omega, Fin.ext (by simp)⟩)

private lemma card_filter_ge (N a : ℕ) (ha : a ≤ N) :
    (Finset.univ.filter fun w : Fin N ↦ a ≤ w.val).card = N - a := by
  rw [show (Finset.univ.filter fun w : Fin N ↦ a ≤ w.val) =
    Finset.univ.filter fun w : Fin N ↦ a ≤ w.val ∧ w.val < N from by ext w; simp]
  exact card_filter_interval N a N ha le_rfl

private noncomputable def complFinDegree (G : _root_.SimpleGraph.FinGraph) (u : Fin G.1) : ℕ := by
  classical exact ((Finset.univ : Finset (Fin G.1)).filter (fun w ↦ w ≠ u ∧ ¬ G.2.Adj u w)).card

private lemma complFinDegree_lt (G : _root_.SimpleGraph.FinGraph) (u : Fin G.1) :
    complFinDegree G u < G.1 := by
  classical
  have hcard : complFinDegree G u ≤ (Finset.univ.erase u).card := Finset.card_le_card fun w hw ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_erase.mpr ⟨hw.1, Finset.mem_univ w⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at hcard
  have hpos : 0 < G.1 := u.isLt.trans_le' (Nat.zero_le _); omega

private lemma complFinDegree_eq_filter_range (G : _root_.SimpleGraph.FinGraph) {u : ℕ}
    (hu : u < G.1) :
    ((List.range G.1).filter (fun w ↦
      decide (w ≠ u) &&
        !((_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + w) false))).length =
      complFinDegree G ⟨u, hu⟩ := by
  classical
  rw [show (List.range G.1).filter (fun w ↦
      decide (w ≠ u) && !((_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + w) false)) =
      (List.range G.1).filter (fun w ↦ if h : w < G.1 then
        decide (w ≠ u) && !((_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + w) false)
      else false) from List.filter_congr fun w hw ↦ by simp [List.mem_range.mp hw]]
  have hcf := count_range_finset_filter G.1 (fun w ↦
    decide (w.val ≠ u) && !((_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + w.val) false))
  dsimp only at hcf; rw [hcf]; dsimp only [complFinDegree]
  refine Finset.card_bij (fun w _ ↦ w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ h) (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hw ⊢
    have hbit := encodeFinGraph_getD_entry G ⟨u, hu⟩ w
    change (_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + w.val) false = _ at hbit
    rw [hw.2] at hbit
    exact ⟨fun heq ↦ hw.1 (congrArg Fin.val heq),
      fun ha ↦ by let _ := Classical.decRel G.2.Adj; simp [decide_eq_true ha] at hbit⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hbit := encodeFinGraph_getD_entry G ⟨u, hu⟩ w
    change (_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + w.val) false = _ at hbit
    refine ⟨w, ?_, rfl⟩; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨fun heq ↦ hw.1 (Fin.ext heq), by rw [hbit]; simp [hw.2]⟩

private noncomputable def bisectionReductionCore (G : _root_.SimpleGraph.FinGraph) (k : ℕ) :
    MinBisectionInstance :=
  let n := G.1; let R := 2 * n + 1; let P := 3 * n * n + 3 * n + 2
  (⟨2 * (P + n - k),
    { Adj := fun u v ↦
        (∃ (hu : u.val < n) (hv : v.val < n),
          u.val ≠ v.val ∧ ¬ G.2.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
        (n ≤ u.val ∧ u.val < n + P ∧ n ≤ v.val ∧ v.val < n + P ∧ u.val ≠ v.val) ∨
        (∃ (hu : u.val < n),
          n ≤ v.val ∧ v.val < n + P ∧ v.val - n < R - complFinDegree G ⟨u.val, hu⟩) ∨
        (∃ (hv : v.val < n),
          n ≤ u.val ∧ u.val < n + P ∧ u.val - n < R - complFinDegree G ⟨v.val, hv⟩)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨hu, hv, hne, ha⟩ | h | ⟨hu, hv⟩ | ⟨hv, hu⟩
        exacts [Or.inl ⟨hv, hu, hne.symm, fun h' ↦ ha (G.2.adj_symm h')⟩,
          Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩),
          Or.inr (Or.inr (Or.inr ⟨hu, hv⟩)), Or.inr (Or.inr (Or.inl ⟨hv, hu⟩))]⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩ }⟩,
    k * R - k * (k - 1))

/-- Polynomial-time Karp reduction from `independentSetLanguage` to `minBisectionLanguage`,
mapping `k = 0` and `n < k` to fixed witnesses and constructing the balanced degree-regularized
complement-plus-clique gadget on `2 * (3 * n * n + 3 * n + 2 + n - k)` vertices for `1 ≤ k ≤ n`. -/
noncomputable def independentSetToMinBisection (I : IndependentSetInstance) :
    MinBisectionInstance :=
  if I.2 = 0 then yesWitnessMinBisection
  else if I.1.1 < I.2 then noWitnessMinBisection
  else bisectionReductionCore I.1 I.2

@[simp, grind =] lemma independentSetToMinBisection_zero (G : _root_.SimpleGraph.FinGraph) :
    independentSetToMinBisection (G, 0) = yesWitnessMinBisection := by rfl

@[simp, grind =] lemma independentSetToMinBisection_of_lt {G : _root_.SimpleGraph.FinGraph} {k : ℕ}
    (hk0 : k ≠ 0) (hlt : G.1 < k) :
    independentSetToMinBisection (G, k) = noWitnessMinBisection := by
  change (if k = 0 then _ else if G.1 < k then _ else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]

@[simp, grind =] lemma independentSetToMinBisection_numVertices {G : _root_.SimpleGraph.FinGraph}
    {k : ℕ} (hk0 : k ≠ 0) (hle : k ≤ G.1) :
    (independentSetToMinBisection (G, k)).1.1 =
      2 * (3 * G.1 * G.1 + 3 * G.1 + 2 + G.1 - k) := by
  have h : independentSetToMinBisection (G, k) = bisectionReductionCore G k := by
    change (if k = 0 then _ else if G.1 < k then _ else _) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr hle))]
  rw [h]; rfl

@[simp, grind =] lemma independentSetToMinBisection_target {G : _root_.SimpleGraph.FinGraph}
    {k : ℕ} (hk0 : k ≠ 0) (hle : k ≤ G.1) :
    (independentSetToMinBisection (G, k)).2 = k * (2 * G.1 + 1) - k * (k - 1) := by
  have h : independentSetToMinBisection (G, k) = bisectionReductionCore G k := by
    change (if k = 0 then _ else if G.1 < k then _ else _) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr hle))]
  rw [h]; rfl

private lemma reduction_bounds (n k : ℕ) (hle : k ≤ n) :
    2 * n + 1 ≤ 3 * n * n + 3 * n + 2 ∧
      n + (3 * n * n + 3 * n + 2) ≤ 2 * (3 * n * n + 3 * n + 2 + n - k) := by
  refine ⟨by nlinarith, ?_⟩
  have hk : k ≤ 3 * n * n + 3 * n + 2 + n := by omega
  zify [hk]; nlinarith

private lemma independentSetToMinBisection_adj_iff (G : _root_.SimpleGraph.FinGraph) {k : ℕ}
    (hk0 : k ≠ 0) (hle : k ≤ G.1) (u v : Fin (independentSetToMinBisection (G, k)).1.1) :
    (independentSetToMinBisection (G, k)).1.2.Adj u v ↔
      (∃ (hu : u.val < G.1) (hv : v.val < G.1),
        u.val ≠ v.val ∧ ¬ G.2.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
      (G.1 ≤ u.val ∧ u.val < G.1 + (3 * G.1 * G.1 + 3 * G.1 + 2) ∧
       G.1 ≤ v.val ∧ v.val < G.1 + (3 * G.1 * G.1 + 3 * G.1 + 2) ∧ u.val ≠ v.val) ∨
      (∃ (hu : u.val < G.1), G.1 ≤ v.val ∧ v.val < G.1 + (3 * G.1 * G.1 + 3 * G.1 + 2) ∧
        v.val - G.1 < 2 * G.1 + 1 - complFinDegree G ⟨u.val, hu⟩) ∨
      (∃ (hv : v.val < G.1), G.1 ≤ u.val ∧ u.val < G.1 + (3 * G.1 * G.1 + 3 * G.1 + 2) ∧
        u.val - G.1 < 2 * G.1 + 1 - complFinDegree G ⟨v.val, hv⟩) := by
  revert u v
  have h : independentSetToMinBisection (G, k) = bisectionReductionCore G k := by
    change (if k = 0 then _ else if G.1 < k then _ else _) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr hle))]
  rw [h]; intro u v; rfl

private lemma reduction_degree_lt (G : _root_.SimpleGraph.FinGraph) {k : ℕ}
    (hk0 : k ≠ 0) (hle : k ≤ G.1)
    [DecidableRel (independentSetToMinBisection (G, k)).1.2.Adj] (u : Fin G.1) :
    (independentSetToMinBisection (G, k)).1.2.degree
      ⟨u.val, by rw [independentSetToMinBisection_numVertices hk0 hle]
                 have ⟨_, hN⟩ := reduction_bounds G.1 k hle
                 exact lt_of_lt_of_le u.isLt (le_trans (Nat.le_add_right _ _) hN)⟩ =
      2 * G.1 + 1 := by
  classical
  let P := 3 * G.1 * G.1 + 3 * G.1 + 2; let R := 2 * G.1 + 1
  let N := (independentSetToMinBisection (G, k)).1.1
  let G' := (independentSetToMinBisection (G, k)).1.2
  have hN : N = 2 * (P + G.1 - k) := independentSetToMinBisection_numVertices hk0 hle
  obtain ⟨hP_ge_R, hN_ge0⟩ := reduction_bounds G.1 k hle
  have hN_ge : G.1 + P ≤ N := by rw [hN]; exact hN_ge0
  let u' : Fin N := ⟨u.val, lt_of_lt_of_le u.isLt (le_trans (Nat.le_add_right _ _) hN_ge)⟩
  have hsplit : G'.neighborFinset u' =
      ((G'.neighborFinset u').filter (·.val < G.1)) ∪
      ((G'.neighborFinset u').filter (G.1 ≤ ·.val)) := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases h : w.val < G.1; · exact Or.inl ⟨hw, h⟩
    exact Or.inr ⟨hw, Nat.le_of_not_lt h⟩
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hsplit, Finset.card_union_of_disjoint
    (Finset.disjoint_iff_inter_eq_empty.mpr (by ext w; simp; omega))]
  have hc1 : ((G'.neighborFinset u').filter (·.val < G.1)).card = complFinDegree G u := by
    dsimp only [complFinDegree]
    refine Finset.card_bij (fun w hw ↦ ⟨w.val, (Finset.mem_filter.mp hw).2⟩) ?_
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
    · intro w hw; simp only [Finset.mem_filter, _root_.SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (independentSetToMinBisection_adj_iff G hk0 hle u' w).mp hw.1 with
        ⟨hu, _, hne, hadj⟩ | h | ⟨_, hle1, _⟩ | ⟨_, hle2, _⟩
      exacts [⟨fun heq ↦ hne (congrArg Fin.val heq).symm,
        by simpa [show (⟨u'.val, hu⟩ : Fin G.1) = u from Fin.ext rfl] using hadj⟩,
        absurd u.isLt (not_lt.mpr h.1), absurd hw.2 (not_lt.mpr hle1),
        absurd u.isLt (not_lt.mpr hle2)]
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hwN : w.val < N := lt_of_lt_of_le w.isLt (le_trans (Nat.le_add_right _ _) hN_ge)
      exact ⟨⟨w.val, hwN⟩, Finset.mem_filter.mpr
        ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((independentSetToMinBisection_adj_iff G hk0 hle u' ⟨w.val, hwN⟩).mpr
            (Or.inl ⟨u.isLt, w.isLt, fun heq ↦ hw.1 (Fin.ext heq.symm), hw.2⟩)),
          w.isLt⟩, Fin.ext rfl⟩
  have hdeg_le : complFinDegree G u ≤ R := (complFinDegree_lt G u).le.trans (by omega)
  have hRN : G.1 + (R - complFinDegree G u) ≤ N :=
    le_trans (Nat.add_le_add_left (le_trans (Nat.sub_le _ _) hP_ge_R) G.1) hN_ge
  have hc2 : (G'.neighborFinset u').filter (G.1 ≤ ·.val) =
      Finset.univ.filter fun w : Fin N ↦
        G.1 ≤ w.val ∧ w.val < G.1 + (R - complFinDegree G u) := by
    ext w; simp only [Finset.mem_filter, _root_.SimpleGraph.mem_neighborFinset, Finset.mem_univ,
      true_and]
    rw [independentSetToMinBisection_adj_iff G hk0 hle u' w]
    refine ⟨?_, fun ⟨hge, hlt⟩ ↦ ⟨Or.inr (Or.inr (Or.inl ⟨u.isLt, hge,
      lt_of_lt_of_le hlt (Nat.add_le_add_left (le_trans (Nat.sub_le _ _) hP_ge_R) G.1),
      by
        rw [show (⟨u'.val, u.isLt⟩ : Fin G.1) = u from Fin.ext rfl]
        dsimp only [R] at hlt; omega⟩)),
      hge⟩⟩
    rintro ⟨⟨_, hv, _⟩ | h | ⟨hu', _, _, hlt⟩ | ⟨_, hle2, _⟩, hge⟩
    exacts [absurd hv (not_lt.mpr hge), absurd u.isLt (not_lt.mpr h.1),
      ⟨hge, by rw [show (⟨u'.val, hu'⟩ : Fin G.1) = u from Fin.ext rfl] at hlt; omega⟩,
      absurd u.isLt (not_lt.mpr hle2)]
  rw [hc1, hc2, card_filter_interval N G.1 (G.1 + (R - complFinDegree G u)) (by omega) hRN]; omega

private lemma reduction_isolated_degree_zero (G : _root_.SimpleGraph.FinGraph) {k : ℕ}
    (hk0 : k ≠ 0) (hle : k ≤ G.1) [DecidableRel (independentSetToMinBisection (G, k)).1.2.Adj]
    {v : Fin (independentSetToMinBisection (G, k)).1.1}
    (hv : G.1 + (3 * G.1 * G.1 + 3 * G.1 + 2) ≤ v.val) :
    (independentSetToMinBisection (G, k)).1.2.degree v = 0 := by
  rw [_root_.SimpleGraph.degree_eq_zero]; intro w hadj
  rcases (independentSetToMinBisection_adj_iff G hk0 hle v w).mp hadj with
    ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega

private lemma reduction_filter_adj_of_disjoint_clique (G : _root_.SimpleGraph.FinGraph) {k : ℕ}
    (hk0 : k ≠ 0) (hle : k ≤ G.1) [DecidableRel (independentSetToMinBisection (G, k)).1.2.Adj]
    (T : Finset (Fin (independentSetToMinBisection (G, k)).1.1))
    (hTC : Disjoint T (Finset.univ.filter fun w ↦
      G.1 ≤ w.val ∧ w.val < G.1 + (3 * G.1 * G.1 + 3 * G.1 + 2)))
    (v : Fin (independentSetToMinBisection (G, k)).1.1) :
    T.filter ((independentSetToMinBisection (G, k)).1.2.Adj v) =
      (T.filter (·.val < G.1)).filter ((independentSetToMinBisection (G, k)).1.2.Adj v) := by
  ext w; simp only [Finset.mem_filter]
  refine ⟨fun ⟨hwT, hadj⟩ ↦ ⟨⟨hwT, ?_⟩, hadj⟩, fun ⟨⟨hwT, _⟩, hadj⟩ ↦ ⟨hwT, hadj⟩⟩
  by_contra hge; have hge' := Nat.le_of_not_lt hge
  rcases (independentSetToMinBisection_adj_iff G hk0 hle v w).mp hadj with
    ⟨_, hwl, _⟩ | ⟨_, _, _, hlt2, _⟩ | ⟨_, _, hlt2, _⟩ | ⟨_, hge1, _⟩
  exacts [by omega, Finset.disjoint_left.mp hTC hwT (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hge',
    hlt2⟩), Finset.disjoint_left.mp hTC hwT (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hge', hlt2⟩),
    by omega]

private lemma reduction_backward_wlog (G : _root_.SimpleGraph.FinGraph) {k : ℕ}
    (hk0 : k ≠ 0) (hle : k ≤ G.1)
    (T : Finset (Fin (independentSetToMinBisection (G, k)).1.1))
    (hcard : 2 * T.card = (independentSetToMinBisection (G, k)).1.1)
    (hcut : (independentSetToMinBisection (G, k)).1.2.unitCutCapacity T ≤
      (independentSetToMinBisection (G, k)).2)
    (hwlog : (T ∩ Finset.univ.filter fun w ↦
        G.1 ≤ w.val ∧ w.val < G.1 + (3 * G.1 * G.1 + 3 * G.1 + 2)).card ≤
      (Tᶜ ∩ Finset.univ.filter fun w ↦
        G.1 ≤ w.val ∧ w.val < G.1 + (3 * G.1 * G.1 + 3 * G.1 + 2)).card) :
    (⟨G.1, G.2⟩, k) ∈ independentSetLanguage := by
  classical
  let n := G.1; let R := 2 * n + 1; let P := 3 * n * n + 3 * n + 2
  let N := (independentSetToMinBisection (G, k)).1.1
  let G' := (independentSetToMinBisection (G, k)).1.2
  let B := (independentSetToMinBisection (G, k)).2
  have hN : N = 2 * (P + n - k) := independentSetToMinBisection_numVertices hk0 hle
  have hB : B = k * R - k * (k - 1) := independentSetToMinBisection_target hk0 hle
  obtain ⟨hRP, hNP0⟩ := reduction_bounds n k hle
  have hNP : n + P ≤ N := by rw [hN]; exact hNP0
  have hnN : n ≤ N := le_trans (Nat.le_add_right n P) hNP
  have hcut' : G'.unitCutCapacity T ≤ B := hcut
  let C : Finset (Fin N) := Finset.univ.filter fun w ↦ n ≤ w.val ∧ w.val < n + P
  have hTC_disj : Disjoint T C := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; by_contra hne
    have ht_pos : 1 ≤ (T ∩ C).card := Nat.pos_of_ne_zero hne
    have hpart : (T ∩ C).card + (Tᶜ ∩ C).card = P := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr (by
        ext w; simp; tauto)), show (T ∩ C) ∪ (Tᶜ ∩ C) = C from by ext w; simp; tauto]
      simpa [C] using card_filter_interval N n (n + P) (Nat.le_add_right n P) hNP
    have hprod_le : (T ∩ C).card * (Tᶜ ∩ C).card ≤ B := by
      refine le_trans ?_ hcut'
      rw [unitCutCapacity_eq_card_interedges_compl G' T, G'.interedges_def, ← Finset.card_product]
      refine Finset.card_le_card fun ⟨u, v⟩ huv ↦ ?_
      simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_compl, C,
        Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact ⟨⟨huv.1.1, huv.2.1⟩, (independentSetToMinBisection_adj_iff G hk0 hle u v).mpr
        (Or.inr (Or.inl ⟨huv.1.2.1, huv.1.2.2, huv.2.2.1, huv.2.2.2,
          fun heq ↦ huv.2.1 (Fin.ext heq ▸ huv.1.1)⟩))⟩
    have hB_le : B ≤ 2 * n * n + n := by
      have h1 : k * R ≤ n * R := Nat.mul_le_mul_right R hle
      have h2 : n * R = 2 * n * n + n := by dsimp only [R]; ring
      omega
    have htp_pos : 1 ≤ (Tᶜ ∩ C).card := le_trans ht_pos hwlog
    have hP_lb : P - 1 ≤ (T ∩ C).card * (Tᶜ ∩ C).card := by
      zify [ht_pos, htp_pos, (by omega : 1 ≤ P)] at hpart ⊢; nlinarith
    exact absurd (show P ≤ 2 * n * n + n + 1 by omega) (not_le.mpr (by dsimp only [P]; nlinarith))
  let TH : Finset (Fin N) := T.filter (·.val < n)
  let TI : Finset (Fin N) := T.filter (n + P ≤ ·.val)
  have hT_split : T = TH ∪ TI := by
    ext w; simp only [TH, TI, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hwT ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases hlt : w.val < n; · exact Or.inl ⟨hwT, hlt⟩
    right; refine ⟨hwT, ?_⟩; by_contra hlt2
    exact (Finset.disjoint_left.mp hTC_disj hwT)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Nat.le_of_not_lt hlt, Nat.lt_of_not_ge hlt2⟩)
  have hTH_ge : k ≤ TH.card := by
    have hTI_card : TI.card ≤ P + n - 2 * k := (Finset.card_le_card fun _ hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩).trans
      (by rw [card_filter_ge N (n + P) hNP, hN]; omega)
    have hT_card : T.card = P + n - k := by change 2 * T.card = N at hcard; omega
    rw [hT_split, Finset.card_union_of_disjoint
      (Finset.disjoint_iff_inter_eq_empty.mpr (by ext w; simp [TH, TI]; omega))] at hT_card; omega
  have hTH_le : TH.card ≤ n := by
    have hsub : TH ⊆ Finset.univ.filter fun w : Fin N ↦ 0 ≤ w.val ∧ w.val < n := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, Nat.zero_le _, (Finset.mem_filter.mp hw).2⟩
    exact (Finset.card_le_card hsub).trans_eq
      (by simpa using card_filter_interval N 0 n (Nat.zero_le n) hnN)
  have hcut_lb : ∑ v ∈ TH, (R - (TH.filter (G'.Adj v)).card) ≤ G'.unitCutCapacity T := by
    rw [unitCutCapacity_eq_sum_degree_sub]
    refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans'
      (Finset.sum_le_sum fun v hv ↦ ?_)
    rw [reduction_degree_lt G hk0 hle ⟨v.val, (Finset.mem_filter.mp hv).2⟩,
      reduction_filter_adj_of_disjoint_clique G hk0 hle T hTC_disj v]
  have hdeg_in_le : ∀ v ∈ TH, (TH.filter (G'.Adj v)).card ≤ TH.card - 1 := fun v hv ↦
    (Finset.card_le_card fun w hw ↦ Finset.mem_erase.mpr ⟨fun heq ↦ G'.ne_of_adj
      (Finset.mem_filter.mp hw).2 heq.symm, (Finset.mem_filter.mp hw).1⟩).trans_eq
      (Finset.card_erase_of_mem hv)
  have hB_eq : B = k * (R - (k - 1)) := by rw [hB, ← Nat.mul_sub_left_distrib]
  have hx_eq : TH.card = k := by
    by_contra hne; have hlt : k < TH.card := lt_of_le_of_ne hTH_ge (Ne.symm hne)
    have hsum_lb : TH.card * (R - (TH.card - 1)) ≤ G'.unitCutCapacity T := hcut_lb.trans' (by
      rw [show TH.card * (R - (TH.card - 1)) = ∑ _v ∈ TH, (R - (TH.card - 1)) from by simp]
      exact Finset.sum_le_sum fun v hv ↦ Nat.sub_le_sub_left (hdeg_in_le v hv) R)
    zify [show TH.card - 1 ≤ R by dsimp only [R]; omega, show k - 1 ≤ R by dsimp only [R]; omega,
      (by omega : 1 ≤ TH.card), (by omega : 1 ≤ k)] at hB_eq hsum_lb hcut'
    have hid : (TH.card : ℤ) * ((R : ℤ) - ((TH.card : ℤ) - 1)) -
        (k : ℤ) * ((R : ℤ) - ((k : ℤ) - 1)) =
        ((TH.card : ℤ) - k) * (2 * (n : ℤ) + 2 - TH.card - k) := by dsimp only [R]; push_cast; ring
    nlinarith
  have hall_eq : ∀ v ∈ TH, R - (TH.filter (G'.Adj v)).card = R - (k - 1) := by
    have hge : ∀ v ∈ TH, R - (k - 1) ≤ R - (TH.filter (G'.Adj v)).card := fun v hv ↦
      Nat.sub_le_sub_left (le_trans (hdeg_in_le v hv) (by omega)) R
    have hsum_eq : ∑ _v ∈ TH, (R - (k - 1)) = ∑ v ∈ TH, (R - (TH.filter (G'.Adj v)).card) :=
      le_antisymm (Finset.sum_le_sum hge)
        (hcut_lb.trans (hcut'.trans (by rw [hB_eq, Finset.sum_const, smul_eq_mul, hx_eq])))
    exact fun v hv ↦ ((Finset.sum_eq_sum_iff_of_le hge).mp hsum_eq v hv).symm
  let X : Finset (Fin n) :=
    Finset.univ.filter fun u ↦ (⟨u.val, lt_of_lt_of_le u.isLt hnN⟩ : Fin N) ∈ TH
  have hX_card : X.card = k := by
    rw [← hx_eq]
    exact Finset.card_bij (fun u _ ↦ ⟨u.val, lt_of_lt_of_le u.isLt hnN⟩)
      (fun _ hu ↦ (Finset.mem_filter.mp hu).2) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun v hv ↦ ⟨⟨v.val, (Finset.mem_filter.mp hv).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hv⟩, Fin.ext rfl⟩
  refine (mem_independentSetLanguage_iff).mpr ⟨X, ⟨fun u₁ hu₁ u₂ hu₂ hne hadj0 ↦ ?_, hX_card⟩⟩
  let v₁ : Fin N := ⟨u₁.val, lt_of_lt_of_le u₁.isLt hnN⟩
  let v₂ : Fin N := ⟨u₂.val, lt_of_lt_of_le u₂.isLt hnN⟩
  have hv₁ : v₁ ∈ TH := (Finset.mem_filter.mp hu₁).2
  have hv₂ : v₂ ∈ TH := (Finset.mem_filter.mp hu₂).2
  have hsub_eq : TH.filter (G'.Adj v₁) = TH.erase v₁ :=
    Finset.eq_of_subset_of_card_le (fun w hw ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ G'.ne_of_adj (Finset.mem_filter.mp hw).2 heq.symm, (Finset.mem_filter.mp hw).1⟩)
      (by have := hall_eq v₁ hv₁; have := hx_eq ▸ hdeg_in_le v₁ hv₁
          have : k - 1 ≤ R := by dsimp only [R]; omega
          rw [Finset.card_erase_of_mem hv₁, hx_eq]; omega)
  have hv2_in : v₂ ∈ TH.filter (G'.Adj v₁) := by
    rw [hsub_eq]
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hne (Fin.ext (congrArg Fin.val heq).symm), hv₂⟩
  rcases (independentSetToMinBisection_adj_iff G hk0 hle v₁ v₂).mp
    (Finset.mem_filter.mp hv2_in).2 with ⟨_, _, _, hnot⟩ | h | ⟨_, hle1, _⟩ | ⟨_, hle2, _⟩
  exacts [hnot hadj0, absurd u₁.isLt (not_lt.mpr h.1), absurd u₂.isLt (not_lt.mpr hle1),
    absurd u₁.isLt (not_lt.mpr hle2)]

/-- Exact soundness and completeness of `independentSetToMinBisection`:
`independentSetToMinBisection I ∈ minBisectionLanguage ↔ I ∈ independentSetLanguage`. -/
theorem independentSetToMinBisection_mem_iff (I : IndependentSetInstance) :
    independentSetToMinBisection I ∈ minBisectionLanguage ↔ I ∈ independentSetLanguage := by
  classical
  rcases I with ⟨⟨n, G₀⟩, k⟩
  by_cases hk0 : k = 0
  · subst hk0; rw [independentSetToMinBisection_zero]
    exact iff_of_true yesWitnessMinBisection_mem (zero_mem_independentSetLanguage ⟨n, G₀⟩)
  by_cases hlt : n < k
  · rw [independentSetToMinBisection_of_lt hk0 hlt]
    refine ⟨fun h ↦ (noWitnessMinBisection_not_mem h).elim, fun ⟨s, hs⟩ ↦ ?_⟩
    have hle : s.card ≤ n := by simpa using s.card_le_univ
    have := hs.card_eq; omega
  have hle : k ≤ n := Nat.le_of_not_lt hlt
  constructor
  · intro hmem; rcases (mem_minBisectionLanguage_iff).mp hmem with ⟨_, S, hcard, hcut⟩
    let C : Finset (Fin (independentSetToMinBisection (⟨n, G₀⟩, k)).1.1) :=
      Finset.univ.filter fun w ↦ n ≤ w.val ∧ w.val < n + (3 * n * n + 3 * n + 2)
    by_cases hwlog : (S ∩ C).card ≤ (Sᶜ ∩ C).card
    · exact reduction_backward_wlog ⟨n, G₀⟩ hk0 hle S hcard hcut hwlog
    · have hcard' : 2 * Sᶜ.card = (independentSetToMinBisection (⟨n, G₀⟩, k)).1.1 := by
        have hsum := S.card_add_card_compl; simp only [Fintype.card_fin] at hsum; omega
      exact reduction_backward_wlog ⟨n, G₀⟩ hk0 hle Sᶜ hcard'
        ((_root_.SimpleGraph.unitCutCapacity_compl _ S).symm ▸ hcut)
        (by simpa using Nat.le_of_not_ge hwlog)
  · intro hmem; rcases (mem_independentSetLanguage_iff).mp hmem with ⟨X, hX⟩
    let R := 2 * n + 1; let P := 3 * n * n + 3 * n + 2
    let N := (independentSetToMinBisection (⟨n, G₀⟩, k)).1.1
    let G' := (independentSetToMinBisection (⟨n, G₀⟩, k)).1.2
    let B := (independentSetToMinBisection (⟨n, G₀⟩, k)).2
    have hN : N = 2 * (P + n - k) := independentSetToMinBisection_numVertices hk0 hle
    have hB : B = k * R - k * (k - 1) := independentSetToMinBisection_target hk0 hle
    obtain ⟨hRP, hNP0⟩ := reduction_bounds n k hle
    have hNP : n + P ≤ N := by rw [hN]; exact hNP0
    have hnN : n ≤ N := le_trans (Nat.le_add_right n P) hNP
    let X' : Finset (Fin N) := X.image fun u ↦ ⟨u.val, lt_of_lt_of_le u.isLt hnN⟩
    let Iset : Finset (Fin N) := Finset.univ.filter (n + P ≤ ·.val)
    let S : Finset (Fin N) := X' ∪ Iset
    have hX'_card : X'.card = k := by
      rw [Finset.card_image_of_injective]; · exact hX.card_eq
      · intro _ _ h; exact Fin.ext (Fin.mk.inj h)
    have hI_card : Iset.card = P + n - 2 * k := by rw [card_filter_ge N (n + P) hNP, hN]; omega
    have hdisj : Disjoint X' Iset := Finset.disjoint_iff_inter_eq_empty.mpr (by
      ext w; simp only [X', Iset, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨u, _, rfl⟩, hge⟩; exact absurd (lt_of_lt_of_le u.isLt (Nat.le_add_right n P))
        (not_lt.mpr hge))
    have hS_card : 2 * S.card = N := by
      rw [Finset.card_union_of_disjoint hdisj, hX'_card, hI_card, hN]; omega
    refine (mem_minBisectionLanguage_iff).mpr ⟨⟨P + n - k, by omega⟩, S, hS_card, ?_⟩
    have hsumI : ∑ v ∈ Iset, (G'.degree v - (S.filter (G'.Adj v)).card) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [reduction_isolated_degree_zero ⟨n, G₀⟩ hk0 hle (Finset.mem_filter.mp hv).2]; simp
    change G'.unitCutCapacity S ≤ B
    rw [unitCutCapacity_eq_sum_degree_sub, Finset.sum_union hdisj, hsumI,
      Nat.add_zero]
    have hterm : ∀ v ∈ X', G'.degree v - (S.filter (G'.Adj v)).card = R - (k - 1) := by
      intro v hv; obtain ⟨u, huX, rfl⟩ := Finset.mem_image.mp hv
      have hu_lt : u.val < n := u.isLt
      let u' : Fin N := ⟨u.val, lt_of_lt_of_le u.isLt hnN⟩
      have hfilt : S.filter (G'.Adj u') = X'.erase u' := by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase, S, Finset.mem_union]
        refine ⟨?_, fun ⟨hne, hwX⟩ ↦ ?_⟩
        · rintro ⟨hwX | hwI, hadj⟩
          · exact ⟨fun heq ↦ G'.ne_of_adj hadj heq.symm, hwX⟩
          · have hw_ge : n + P ≤ w.val := (Finset.mem_filter.mp hwI).2
            rcases (independentSetToMinBisection_adj_iff ⟨n, G₀⟩ hk0 hle u' w).mp hadj with
              ⟨_, hwl, _⟩ | ⟨hge2, _, _, hlt2, _⟩ | ⟨_, _, hlt2, _⟩ | ⟨_, hge1, _⟩
            exacts [absurd (lt_of_lt_of_le hwl (Nat.le_add_right n P)) (not_lt.mpr hw_ge),
              absurd hu_lt (not_lt.mpr hge2), absurd hlt2 (not_lt.mpr hw_ge),
              absurd hu_lt (not_lt.mpr hge1)]
        · obtain ⟨u'', hu''X, rfl⟩ := Finset.mem_image.mp hwX
          have hne_u : u ≠ u'' := fun heq ↦ hne (Fin.ext (congrArg Fin.val heq).symm)
          exact ⟨Or.inl hwX, (independentSetToMinBisection_adj_iff ⟨n, G₀⟩ hk0 hle u'
            ⟨u''.val, lt_of_lt_of_le u''.isLt hnN⟩).mpr (Or.inl ⟨u.isLt, u''.isLt,
              fun heq ↦ hne_u (Fin.ext heq), hX.isIndepSet huX hu''X hne_u⟩)⟩
      rw [reduction_degree_lt ⟨n, G₀⟩ hk0 hle u, hfilt,
        Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨u, huX, rfl⟩), hX'_card]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hX'_card,
      hB, ← Nat.mul_sub_left_distrib]

private lemma encodeFinGraph_eq_range (G : _root_.SimpleGraph.FinGraph) (N : ℕ) (hN : G.1 = N)
    (f : ℕ → ℕ → Bool)
    (hf : ∀ u v : Fin G.1,
      f u.val v.val = let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v)) :
    (List.range N).flatMap (fun u ↦ (List.range N).map (f u)) =
      _root_.SimpleGraph.encodeFinGraph G := by
  subst hN; rw [_root_.SimpleGraph.encodeFinGraph_def, ← finRange_map_val G.1, List.flatMap_map]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.map_map]; exact List.map_congr_left fun v _ ↦ hf u v

/-- `independentSetToMinBisection` is computable in polynomial time from `encodeIndependentSet` to
`encodeMinBisection`. -/
theorem computableInPolyTime_independentSetToMinBisection :
    ComputableInPolyTime encodeIndependentSet encodeMinBisection independentSetToMinBisection := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits : PBits encodeIndependentSet (fun I ↦ _root_.SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn := computableInPolyTime_numVertices_independentSet
  have hk := computableInPolyTime_target_independentSet
  let Rfn : IndependentSetInstance → ℕ := fun I ↦ 2 * I.1.1 + 1
  let Pfn : IndependentSetInstance → ℕ := fun I ↦ 3 * I.1.1 * I.1.1 + 3 * I.1.1 + 2
  let Nfn : IndependentSetInstance → ℕ := fun I ↦ 2 * (Pfn I + I.1.1 - I.2)
  let Bfn : IndependentSetInstance → ℕ := fun I ↦ I.2 * Rfn I - I.2 * (I.2 - 1)
  have hR : PNat encodeIndependentSet Rfn := padd (pmul (pconst 2) hn) (pconst 1)
  have hP : PNat encodeIndependentSet Pfn :=
    padd (padd (pmul (pmul (pconst 3) hn) hn) (pmul (pconst 3) hn)) (pconst 2)
  have hN : PNat encodeIndependentSet Nfn := pmul (pconst 2) (psub (padd hP hn) hk)
  have hB : PNat encodeIndependentSet Bfn := psub (pmul hk hR) (pmul hk (psub hk (pconst 1)))
  let degHBool : IndependentSetInstance × ℕ → ℕ := fun p ↦ ((List.range p.1.1.1).filter
    fun w ↦ decide (w ≠ p.2) && !((_root_.SimpleGraph.encodeFinGraph p.1.1).getD
      (p.2 * p.1.1.1 + w) false)).length
  have hdegH : PNat enc1 degHBool := (pfst.comp hn).count_lt ((peq psnd (pfst.comp psnd)).not.and
    (pgetD ((pfst.comp pfst).comp hbits)
      (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn)) psnd)).not)
  have hn2 : PNat enc2 (fun q ↦ q.1.1.1.1) := (pfst.comp pfst).comp hn
  have hbits2 : PBits enc2 (fun q ↦ _root_.SimpleGraph.encodeFinGraph q.1.1.1) :=
    (pfst.comp pfst).comp hbits
  have hR2 : PNat enc2 (fun q ↦ Rfn q.1.1) := (pfst.comp pfst).comp hR
  have hnp2 : PNat enc2 (fun q ↦ q.1.1.1.1 + Pfn q.1.1) := padd hn2 ((pfst.comp pfst).comp hP)
  have hu2 : PNat enc2 (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hv2 : PNat enc2 (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hc1 := (((plt hu2 hn2).and (plt hv2 hn2)).and (peq hu2 hv2).not).and
    (pgetD hbits2 (padd (pmul hu2 hn2) hv2)).not
  have hc2 := ((((ple hn2 hu2).and (plt hu2 hnp2)).and (ple hn2 hv2)).and (plt hv2 hnp2)).and
    (peq hu2 hv2).not
  have hc3 := (((plt hu2 hn2).and (ple hn2 hv2)).and (plt hv2 hnp2)).and
    (plt (psub hv2 hn2) (psub hR2 (pfst.comp hdegH)))
  have hc4 := (((plt hv2 hn2).and (ple hn2 hu2)).and (plt hu2 hnp2)).and
    (plt (psub hu2 hn2) (psub hR2 (((pfst.comp pfst).prodMk psnd).comp hdegH)))
  have hbits3 := hN.build_flatMap_bool
    ((pfst.comp hN).build_bool_list (((hc1.or hc2).or hc3).or hc4))
  let yesBits := _root_.SimpleGraph.encodeFinGraph yesWitnessMinBisection.1
  let noBits := _root_.SimpleGraph.encodeFinGraph noWitnessMinBisection.1
  let edgeBit : IndependentSetInstance → ℕ → ℕ → Bool := fun I u v ↦
    let n := I.1.1; let R := Rfn I; let P := Pfn I
    ((decide (u < n) && decide (v < n) && !(decide (u = v)) &&
      !((_root_.SimpleGraph.encodeFinGraph I.1).getD (u * n + v) false)) ||
     (decide (n ≤ u) && decide (u < n + P) && decide (n ≤ v) && decide (v < n + P) &&
      !(decide (u = v))) ||
     (decide (u < n) && decide (n ≤ v) && decide (v < n + P) &&
      decide (v - n < R - degHBool (I, u))) ||
     (decide (v < n) && decide (n ≤ u) && decide (u < n + P) &&
      decide (u - n < R - degHBool (I, v))))
  let fBits : IndependentSetInstance → List Bool := fun I ↦
    if decide (I.2 = 0) then yesBits else if decide (I.1.1 < I.2) then noBits
    else (List.range (Nfn I)).flatMap fun u ↦ (List.range (Nfn I)).map fun v ↦ edgeBit I u v
  let fTgt : IndependentSetInstance → ℕ := fun I ↦ if decide (I.2 = 0) then
    yesWitnessMinBisection.2 else if decide (I.1.1 < I.2) then noWitnessMinBisection.2 else Bfn I
  have hfBits := ComputableInPolyTime.ite (peq hk (pconst 0)) (pconst yesBits)
    (ComputableInPolyTime.ite (plt hn hk) (pconst noBits) hbits3)
  have hfTgt := ComputableInPolyTime.ite (peq hk (pconst 0)) (pconst yesWitnessMinBisection.2)
    (ComputableInPolyTime.ite (plt hn hk) (pconst noWitnessMinBisection.2) hB)
  rcases computableInPolyTime_iff.mp (hfBits.prodMk hfTgt) with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun I ↦ ?_ }⟩
  have hbits_eq : fBits I =
      _root_.SimpleGraph.encodeFinGraph (independentSetToMinBisection I).1 := by
    rcases I with ⟨G₀, k⟩
    by_cases hk0 : k = 0; · subst hk0; simp [fBits, yesBits]
    by_cases hlt : G₀.1 < k; · simp [fBits, hk0, hlt, noBits]
    have hle := Nat.le_of_not_lt hlt
    simp only [fBits, hk0, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine encodeFinGraph_eq_range (independentSetToMinBisection (G₀, k)).1 (Nfn (G₀, k))
      (independentSetToMinBisection_numVertices hk0 hle) (edgeBit (G₀, k)) fun u v ↦ ?_
    let _ := Classical.decRel (independentSetToMinBisection (G₀, k)).1.2.Adj
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, independentSetToMinBisection_adj_iff G₀ hk0 hle u v]
    dsimp only [edgeBit, Rfn, Pfn]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    have h1 : (u.val < G₀.1 ∧ v.val < G₀.1 ∧ u.val ≠ v.val ∧
        (_root_.SimpleGraph.encodeFinGraph G₀).getD (u.val * G₀.1 + v.val) false = false) ↔
        ∃ (hu : u.val < G₀.1) (hv : v.val < G₀.1),
          u.val ≠ v.val ∧ ¬ G₀.2.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ :=
      ⟨fun ⟨hu, hv, hne, hn⟩ ↦ ⟨hu, hv, hne, fun ha ↦ by
          have hb := encodeFinGraph_getD_entry G₀ ⟨u.val, hu⟩ ⟨v.val, hv⟩
          change (_root_.SimpleGraph.encodeFinGraph G₀).getD (u.val * G₀.1 + v.val) false = _ at hb
          rw [hn] at hb; let _ := Classical.decRel G₀.2.Adj; simp [decide_eq_true ha] at hb⟩,
        fun ⟨hu, hv, hne, ha⟩ ↦ ⟨hu, hv, hne, by
          have hb := encodeFinGraph_getD_entry G₀ ⟨u.val, hu⟩ ⟨v.val, hv⟩
          change (_root_.SimpleGraph.encodeFinGraph G₀).getD (u.val * G₀.1 + v.val) false = _ at hb
          rw [hb]; simp [ha]⟩⟩
    have hpad : ∀ x y : ℕ, (x < G₀.1 ∧ G₀.1 ≤ y ∧ y < G₀.1 + (3 * G₀.1 * G₀.1 + 3 * G₀.1 + 2) ∧
        y - G₀.1 < 2 * G₀.1 + 1 - degHBool ((G₀, k), x)) ↔
        ∃ (hx : x < G₀.1), G₀.1 ≤ y ∧ y < G₀.1 + (3 * G₀.1 * G₀.1 + 3 * G₀.1 + 2) ∧
          y - G₀.1 < 2 * G₀.1 + 1 - complFinDegree G₀ ⟨x, hx⟩ := fun x y ↦
      ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by
          dsimp only [degHBool] at h; rwa [← complFinDegree_eq_filter_range G₀ hx]⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, by
          dsimp only [degHBool]; rwa [complFinDegree_eq_filter_range G₀ hx]⟩⟩
    simp only [and_assoc, or_assoc, h1, hpad u.val v.val, hpad v.val u.val]
  have htgt_eq : fTgt I = (independentSetToMinBisection I).2 := by
    rcases I with ⟨G₀, k⟩
    by_cases hk0 : k = 0; · subst hk0; simp [fTgt]
    by_cases hlt : G₀.1 < k; · simp [fTgt, hk0, hlt]
    simp only [fTgt, hk0, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Bfn, Rfn]
    rw [independentSetToMinBisection_target hk0 (Nat.le_of_not_lt hlt)]
  have hout := M.outputsFun I
  change Turing.TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun (encodeIndependentSet I))
    (some (List.map M.outputAlphabet.invFun (encodeProdList id unaryUnit (fBits I, fTgt I))))
    (Polynomial.eval (encodeIndependentSet I).length M.time) at hout
  rw [encodeProdList_apply, id_eq, hbits_eq, htgt_eq, ← encodeMinBisection_apply] at hout
  exact hout

/-- Polynomial-time many-one reduction from `independentSetLanguage` to `minBisectionLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_minBisection :
    PolyTimeManyOneReducible encodeIndependentSet encodeMinBisection
      independentSetLanguage minBisectionLanguage := polyTimeManyOneReducible_iff.mpr
  ⟨independentSetToMinBisection, computableInPolyTime_independentSetToMinBisection,
    fun I ↦ (independentSetToMinBisection_mem_iff I).symm⟩

/-- **Unconditional $\mathrm{NP}$-hardness of Minimum Balanced Graph Bisection**. -/
theorem minBisectionLanguage_isNPHard : IsNPHard encodeMinBisection minBisectionLanguage := by
  have hid1 : ComputableInPolyTime encodeMinBisection encodeIndependentSet id :=
    (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode fun I ↦ by
      rcases I with ⟨G, B⟩; rw [encodeIndependentSet_apply, encodeMinBisection_apply]; rfl
  have hid2 : ComputableInPolyTime encodeIndependentSet encodeMinBisection id :=
    (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode fun I ↦ by
      rcases I with ⟨G, k⟩; rw [encodeMinBisection_apply, encodeIndependentSet_apply]; rfl
  exact independentSetLanguage_isNPHard.of_retract_manyOneReducible
    polyTimeManyOneReducible_independentSet_minBisection id id hid1 hid2 (fun _ ↦ rfl)

/-- **Unconditional $\mathrm{NP}$-completeness of Minimum Balanced Graph Bisection**. -/
theorem minBisectionLanguage_isNPComplete : IsNPComplete encodeMinBisection minBisectionLanguage :=
  isNPComplete_iff.mpr ⟨minBisectionLanguage_inNP, minBisectionLanguage_isNPHard⟩

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Minimum Balanced Graph Bisection**. -/
theorem inP_minBisectionLanguage_iff_eq : InP encodeMinBisection minBisectionLanguage ↔
    {S : Set MinBisectionInstance | InP encodeMinBisection S} =
      {S : Set MinBisectionInstance | InNP encodeMinBisection S} :=
  minBisectionLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness under `independentSetToMinBisection`. -/
theorem independentSetToMinBisection_yesWitness_mem :
    independentSetToMinBisection yesWitnessIndependentSet ∈ minBisectionLanguage :=
  (independentSetToMinBisection_mem_iff yesWitnessIndependentSet).mpr yesWitnessIndependentSet_mem

/-- Concrete no-instance witness under `independentSetToMinBisection`. -/
theorem independentSetToMinBisection_noWitness_not_mem :
    independentSetToMinBisection noWitnessIndependentSet ∉ minBisectionLanguage :=
  fun h ↦ noWitnessIndependentSet_not_mem ((independentSetToMinBisection_mem_iff _).mp h)

end PaperLib.Computability
