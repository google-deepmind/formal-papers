module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Chord Diagrams, Circle Graphs, and Local Domination Subdiagrams

Finite chord diagrams on a linearized circle, their crossing graphs and polynomial-time recognition,
the general circle-graph predicate `IsCircleGraph` on `SimpleGraph V` (alternating real chord
placements), the `NP` decision problems `ChordDominatingSet` and `CircleDominatingSet`, and isolated
local domination subdiagrams (`chordForcedUnit`, `chordChoiceUnit`, `chordPathCoupledUnit`) for
circle-graph domination reductions, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.chordsCross`, `PaperLib.Computability.ChordDiagram`,
  `PaperLib.Computability.ChordDiagram.WellFormed`,
  `PaperLib.Computability.ChordDiagram.isValidBool`,
  `PaperLib.Computability.ChordDiagram.toSimpleGraph`,
  `PaperLib.Computability.ChordDiagram.toGraph`: finite chord diagrams and their crossing graphs.
* `PaperLib.Computability.IsCircleGraph`: circle graphs on arbitrary vertex types.
* `PaperLib.Computability.ChordDominatingSetInstance`,
  `PaperLib.Computability.encChordDominatingSet`, `PaperLib.Computability.ChordDominatingSet`:
  Dominating Set on explicit valid chord diagrams.
* `PaperLib.Computability.CircleDominatingSetInstance`,
  `PaperLib.Computability.encCircleDominatingSet`, `PaperLib.Computability.CircleDominatingSet`:
  Dominating Set restricted to circle graphs.
* `PaperLib.Computability.chordForcedUnit`, `PaperLib.Computability.chordChoiceUnit`,
  `PaperLib.Computability.chordPathCoupledUnit`: isolated `3`-, `4`-, and `12`-chord domination
  subdiagrams with `1`, `2`, and `3` exiting chords respectively.

## Main results

* `PaperLib.Computability.ChordDiagram.computableInPolyTime_isValidBool`,
  `PaperLib.Computability.ChordDiagram.computableInPolyTime_toGraph`: polynomial-time validity
  checking and crossing-graph construction for chord diagrams.
* `PaperLib.Computability.ChordDiagram.WellFormed.isCircleGraph_toSimpleGraph`,
  `PaperLib.Computability.ChordDiagram.WellFormed.isCircleGraph_induced`: every valid chord diagram
  realizes a circle graph.
* `PaperLib.Computability.chordDominatingSet_mem_NP`,
  `PaperLib.Computability.circleDominatingSet_mem_NP`: membership in `NP`.
* `PaperLib.Computability.chordsCross_eq_false_of_isolated`,
  `PaperLib.Computability.chordForcedUnit_domination`,
  `PaperLib.Computability.chordChoiceUnit_domination`,
  `PaperLib.Computability.chordPathCoupledUnit_domination`: chord isolation and tight local
  dominating-set bounds for embedded subdiagrams.

## References

* F. Gavril, *Algorithms for a maximum clique and a maximum independent set of a circle graph*,
  Networks 3 (1973), no. 3, 261–273, doi:10.1002/net.3230030305.
* J. M. Keil, *The complexity of domination problems in circle graphs*, Discrete Appl. Math. 42
  (1993), no. 1, 51–63, doi:10.1016/0166-218X(93)90178-Q.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### 0. Finite encoded graphs and Dominating Set -/

/-- A finite encoded graph specified by a vertex list and an undirected edge list over `ℕ`. -/
@[ext]
structure Graph where
  /-- Declared vertex list. -/
  vertices : List ℕ
  /-- Undirected edge list as vertex pairs. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Underlying simple graph on `ℕ` induced by the edge list of `G` (dropping self-loops). -/
@[expose] def Graph.toSimpleGraph (G : Graph) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `Graph.toSimpleGraph`. -/
theorem Graph.toSimpleGraph_adj (G : Graph) (u v : ℕ) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges) :=
  Iff.rfl

/-- Simple graph induced by `G` on its declared vertex set `{v // v ∈ G.vertices}`. -/
@[expose] def Graph.induced (G : Graph) : SimpleGraph {v // v ∈ G.vertices} :=
  G.toSimpleGraph.induce {v | v ∈ G.vertices}

/-- Instance `(graph, bound)` of the Dominating Set decision problem. -/
@[ext]
structure DominatingSetInstance where
  /-- Underlying encoded finite graph. -/
  graph : Graph
  /-- Dominating-set cardinality bound `k`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- **Dominating Set** on encoded finite graphs: instances `(G, k)` with
`k ≤ |G.vertices.toFinset|` admitting a dominating set `S ⊆ G.vertices` of size at most `k`. -/
@[expose] def DominatingSet : Set DominatingSetInstance :=
  {I | I.bound ≤ I.graph.vertices.toFinset.card ∧
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.graph.vertices) ∧
      (∀ v ∈ I.graph.vertices, v ∈ S ∨ ∃ s ∈ S, I.graph.toSimpleGraph.Adj v s) ∧
      S.card ≤ I.bound}

/-! ### 1. Chord diagrams and circle graphs -/

/-- Binary encoding of a list of natural-number pairs as flattened binary lists. -/
@[expose] def encChordList (cs : List (ℕ × ℕ)) : List Bool :=
  encodeBinaryNatList (cs.flatMap fun p ↦ [p.1, p.2])

/-- Binary encoding of `Graph` pairing the binary vertex list with `encChordList`. -/
@[expose] def encGraph (G : Graph) : List (Bool ⊕ Bool) :=
  encodeProdList encodeBinaryNatList encChordList (G.vertices, G.edges)

/-- Binary encoding of `DominatingSetInstance`. -/
@[expose] def encDominatingSet (I : DominatingSetInstance) : List ((Bool ⊕ Bool) ⊕ Bool) :=
  encodeProdList encGraph encodeBinaryNat (I.graph, I.bound)

/-- Boolean crossing test for two chords `a = (l₁, r₁)` and `b = (l₂, r₂)` on a linearized circle:
`l₁ < l₂ < r₁ < r₂` or `l₂ < l₁ < r₂ < r₁`. -/
def chordsCross (a b : ℕ × ℕ) : Bool :=
  decide ((a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2))

/-- Logical characterization of `chordsCross`. -/
theorem chordsCross_eq_true_iff {a b : ℕ × ℕ} :
    chordsCross a b = true ↔
      (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2) :=
  decide_eq_true_iff

/-- Symmetry of `chordsCross`. -/
theorem chordsCross_comm (a b : ℕ × ℕ) : chordsCross a b = chordsCross b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [chordsCross_eq_true_iff]
  exact Or.comm

/-- Irreflexivity of `chordsCross`. -/
@[simp]
theorem chordsCross_self (a : ℕ × ℕ) : chordsCross a a = false := by
  rw [Bool.eq_false_iff, ne_eq, chordsCross_eq_true_iff]
  omega

/-- `chordsCross` is computable in polynomial time on binary chord pairs. -/
theorem computableInPolyTime_chordsCross :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat)
        (encodeProdList encodeBinaryNat encodeBinaryNat))
      encodeBool
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ chordsCross p.1 p.2) := by
  let encP := encodeProdList encodeBinaryNat encodeBinaryNat
  let encPP := encodeProdList encP encP
  have ha1 : ComputableInPolyTime encPP encodeBinaryNat (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1.1) :=
    (computableInPolyTime_fst encP encP).comp (computableInPolyTime_fst _ _)
  have ha2 : ComputableInPolyTime encPP encodeBinaryNat (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1.2) :=
    (computableInPolyTime_fst encP encP).comp (computableInPolyTime_snd _ _)
  have hb1 : ComputableInPolyTime encPP encodeBinaryNat (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.1) :=
    (computableInPolyTime_snd encP encP).comp (computableInPolyTime_fst _ _)
  have hb2 : ComputableInPolyTime encPP encodeBinaryNat (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.2) :=
    (computableInPolyTime_snd encP encP).comp (computableInPolyTime_snd _ _)
  have hlt := fun {f g : (ℕ × ℕ) × (ℕ × ℕ) → ℕ}
      (hf : ComputableInPolyTime encPP encodeBinaryNat f)
      (hg : ComputableInPolyTime encPP encodeBinaryNat g) ↦
    (hf.prodMk hg).comp computableInPolyTime_lt_binNat
  exact (((hlt ha1 hb1).and (hlt hb1 ha2)).and (hlt ha2 hb2) |>.or
    (((hlt hb1 ha1).and (hlt ha1 hb2)).and (hlt hb2 ha2))).of_eq fun p ↦ by
    apply Bool.eq_iff_iff.mpr
    simp [chordsCross_eq_true_iff, and_assoc]

/-- A finite chord diagram given by a list of endpoint pairs `(l_i, r_i) ∈ ℕ × ℕ`. -/
@[ext]
structure ChordDiagram where
  /-- Ordered list of chords `(l, r)` along a linearized circle. -/
  chords : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ChordDiagram`. -/
@[expose] def encChordDiagram (D : ChordDiagram) : List Bool :=
  encChordList D.chords

/-- All `2 * |D|` chord endpoints of `D` in flat order `[l_0, r_0, l_1, r_1, …]`. -/
@[expose] def ChordDiagram.endpoints (D : ChordDiagram) : List ℕ :=
  D.chords.flatMap fun c ↦ [c.1, c.2]

/-- A `ChordDiagram` is *valid* if every chord satisfies `l < r` and all `2 * |D|` endpoints are
pairwise distinct. -/
@[expose] def ChordDiagram.WellFormed (D : ChordDiagram) : Prop :=
  (∀ c ∈ D.chords, c.1 < c.2) ∧ D.endpoints.Nodup

/-- Computable Boolean validity check for `ChordDiagram`. -/
def ChordDiagram.isValidBool (D : ChordDiagram) : Bool :=
  (D.chords.all fun c ↦ decide (c.1 < c.2)) &&
    (D.endpoints.zipIdx.all fun p ↦
      D.endpoints.zipIdx.all fun q ↦ decide (p.2 = q.2) || !decide (p.1 = q.1))

/-- Exact equivalence between `ChordDiagram.isValidBool` and `ChordDiagram.WellFormed`. -/
theorem ChordDiagram.isValidBool_eq_true_iff (D : ChordDiagram) :
    D.isValidBool = true ↔ D.WellFormed := by
  simp only [ChordDiagram.isValidBool, ChordDiagram.WellFormed, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.mem_zipIdx_iff_getElem?,
    Prod.forall]
  refine and_congr_right fun _ ↦ ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h ⟨i, hi⟩ ⟨j, hj⟩ heq
    have := h D.endpoints[i] i (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩)
      D.endpoints[j] j (List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩)
    exact Fin.ext (this.resolve_right (by simpa using heq))
  · intro hinj a i hi b j hj
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
    by_cases h : D.endpoints[i] = D.endpoints[j]
    · exact .inl (congrArg Fin.val (@hinj ⟨i, hi'⟩ ⟨j, hj'⟩ h))
    · exact .inr (by simpa using h)

private lemma flatMap_pair_getD (L : List (ℕ × ℕ)) (k : ℕ) :
    (L.flatMap fun c ↦ [c.1, c.2]).getD (2 * k) 0 = (L.getD k (0, 0)).1 ∧
    (L.flatMap fun c ↦ [c.1, c.2]).getD (2 * k + 1) 0 = (L.getD k (0, 0)).2 := by
  induction L generalizing k with
  | nil => simp
  | cons c tl ih =>
    cases k with
    | zero => simp
    | succ k =>
      simpa [List.flatMap_cons, show 2 * (k + 1) = 2 * k + 2 by omega,
        show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using ih k

/-- `ChordDiagram.isValidBool` is computable in polynomial time. -/
theorem ChordDiagram.computableInPolyTime_isValidBool :
    ComputableInPolyTime encChordDiagram encodeBool ChordDiagram.isValidBool := by
  have hends : ComputableInPolyTime encChordDiagram encodeBinaryNatList ChordDiagram.endpoints :=
    computableInPolyTime_of_raw (computableInPolyTime_encode_raw encChordDiagram) fun _ ↦ rfl
  have hlenE : ComputableInPolyTime encChordDiagram unaryUnit (fun D ↦ D.endpoints.length) :=
    hends.comp computableInPolyTime_length_binNatList
  have hlenC : ComputableInPolyTime encChordDiagram unaryUnit (fun D ↦ D.chords.length) :=
    (polyTime_div hlenE (computableInPolyTime_const encChordDiagram unaryUnit 2)).of_eq fun D ↦ by
      simp [ChordDiagram.endpoints, List.length_flatMap]
  let encDU := encodeProdList encChordDiagram unaryUnit
  have hE1 : ComputableInPolyTime encDU encodeBinaryNatList (fun p ↦ p.1.endpoints) :=
    (computableInPolyTime_fst _ _).comp hends
  have hi1 : ComputableInPolyTime encDU unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have h2i : ComputableInPolyTime encDU unaryUnit (fun p ↦ 2 * p.2) :=
    polyTime_mul (computableInPolyTime_const encDU unaryUnit 2) hi1
  have h2i1 : ComputableInPolyTime encDU unaryUnit (fun p ↦ 2 * p.2 + 1) :=
    polyTime_add h2i (computableInPolyTime_const encDU unaryUnit 1)
  have h1 : ComputableInPolyTime encChordDiagram encodeBool
      (fun D ↦ (List.range D.chords.length).all fun i ↦
        decide (D.endpoints.getD (2 * i) 0 < D.endpoints.getD (2 * i + 1) 0)) :=
    hlenC.forall_lt
      ((((hE1.prodMk h2i).comp computableInPolyTime_getD_binNatList).prodMk
        ((hE1.prodMk h2i1).comp computableInPolyTime_getD_binNatList)).comp
        computableInPolyTime_lt_binNat)
  let encDUU := encodeProdList encDU unaryUnit
  have hE2 : ComputableInPolyTime encDUU encodeBinaryNatList (fun p ↦ p.1.1.endpoints) :=
    (computableInPolyTime_fst _ _).comp hE1
  have hi2 : ComputableInPolyTime encDUU unaryUnit (fun p ↦ p.1.2) :=
    (computableInPolyTime_fst _ _).comp hi1
  have hj2 : ComputableInPolyTime encDUU unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have h2 : ComputableInPolyTime encChordDiagram encodeBool
      (fun D ↦ (List.range D.endpoints.length).all fun i ↦
        (List.range D.endpoints.length).all fun j ↦
          decide (i = j) || !decide (D.endpoints.getD i 0 = D.endpoints.getD j 0)) :=
    hlenE.forall_lt <| ((computableInPolyTime_fst _ _).comp hlenE).forall_lt <|
      (polyTime_eq hi2 hj2).or
        ((((hE2.prodMk hi2).comp computableInPolyTime_getD_binNatList).prodMk
          ((hE2.prodMk hj2).comp computableInPolyTime_getD_binNatList)).comp
          computableInPolyTime_eq_binNat).not
  exact (h1.and h2).of_eq fun D ↦ by
    apply Bool.eq_iff_iff.mpr
    rw [ChordDiagram.isValidBool_eq_true_iff, ChordDiagram.WellFormed]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, List.nodup_iff_injective_getElem]
    refine and_congr ?_ ?_
    · constructor
      · intro h c hc
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hlt := h i hi
        have hg := flatMap_pair_getD D.chords i
        rw [ChordDiagram.endpoints, hg.1, hg.2, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi] at hlt
        exact hlt
      · intro h i hi
        have hg := flatMap_pair_getD D.chords i
        rw [ChordDiagram.endpoints, hg.1, hg.2, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi]
        exact h D.chords[i] (List.getElem_mem hi)
    · constructor
      · intro h ⟨i, hi⟩ ⟨j, hj⟩ heq
        have hij := h i hi j hj
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hij
        exact Fin.ext (hij.resolve_right (by simpa using heq))
      · intro hinj i hi j hj
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
        by_cases h : D.endpoints[i] = D.endpoints[j]
        · exact .inl (congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ h))
        · exact .inr (by simpa using h)

/-- Criterion for `ChordDiagram.WellFormed` from pairwise distinct endpoint maps on
`Fin D.chords.length`. -/
theorem ChordDiagram.isValid_of_inj {D : ChordDiagram}
    (hlt : ∀ i : Fin D.chords.length, (D.chords[i.val]).1 < (D.chords[i.val]).2)
    (hll : ∀ i j : Fin D.chords.length, (D.chords[i.val]).1 = (D.chords[j.val]).1 → i = j)
    (hrr : ∀ i j : Fin D.chords.length, (D.chords[i.val]).2 = (D.chords[j.val]).2 → i = j)
    (hlr : ∀ i j : Fin D.chords.length, (D.chords[i.val]).1 ≠ (D.chords[j.val]).2) :
    D.WellFormed := by
  have hget : ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < (L.flatMap fun c ↦ [c.1, c.2]).length),
      ∃ hq : k / 2 < L.length,
        (L.flatMap fun c ↦ [c.1, c.2])[k] =
          if k % 2 = 0 then (L[k / 2]'hq).1 else (L[k / 2]'hq).2 := by
    intro L; induction L with
    | nil => intro k hk; simp at hk
    | cons c tl ih =>
        intro k hk
        rcases k with _ | _ | k
        · exact ⟨by simp, rfl⟩
        · exact ⟨by simp, rfl⟩
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
            List.length_cons] at hk
          obtain ⟨hq, heq⟩ := ih k (by omega)
          have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
          have hmod : (k + 2) % 2 = k % 2 := by omega
          refine ⟨by simp [hdiv, hq], ?_⟩
          simp only [List.flatMap_cons, List.cons_append, List.nil_append,
            List.getElem_cons_succ, hmod, heq, hdiv]
  refine ⟨fun c hc ↦ ?_, List.nodup_iff_injective_getElem.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ heq ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc; exact hlt ⟨i, hi⟩
  · dsimp [ChordDiagram.endpoints] at ha hb
    have heq' : (D.chords.flatMap fun c ↦ [c.1, c.2])[a] =
        (D.chords.flatMap fun c ↦ [c.1, c.2])[b] := heq
    obtain ⟨hqa, hea⟩ := hget D.chords a ha
    obtain ⟨hqb, heb⟩ := hget D.chords b hb
    rw [hea, heb] at heq'
    apply Fin.ext
    by_cases hma : a % 2 = 0 <;> by_cases hmb : b % 2 = 0 <;>
      simp only [hma, hmb, ↓reduceIte] at heq'
    · have hq := congrArg Fin.val (hll ⟨a / 2, hqa⟩ ⟨b / 2, hqb⟩ heq')
      change a / 2 = b / 2 at hq; change a = b; omega
    · exact (hlr ⟨a / 2, hqa⟩ ⟨b / 2, hqb⟩ heq').elim
    · exact (hlr ⟨b / 2, hqb⟩ ⟨a / 2, hqa⟩ heq'.symm).elim
    · have hq := congrArg Fin.val (hrr ⟨a / 2, hqa⟩ ⟨b / 2, hqb⟩ heq')
      change a / 2 = b / 2 at hq; change a = b; omega

/-- Crossing simple graph of a `ChordDiagram` on `Fin D.chords.length`. -/
@[expose] def ChordDiagram.toSimpleGraph (D : ChordDiagram)
  : SimpleGraph (Fin D.chords.length) where
  Adj i j := chordsCross D.chords[i.val] D.chords[j.val] = true
  symm := ⟨fun _ _ h ↦ by rwa [chordsCross_comm]⟩
  loopless := ⟨fun i h ↦ by simp at h⟩

/-- Computable decidability of adjacency in `D.toSimpleGraph`. -/
instance ChordDiagram.instDecidableRelAdj (D : ChordDiagram) :
    DecidableRel D.toSimpleGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (chordsCross D.chords[i.val] D.chords[j.val] = true))

/-- Explicit `Cslib.Complexity.Graph` representation of a `ChordDiagram` on vertices
`0, …, |D| - 1`. -/
@[expose] def ChordDiagram.toGraph (D : ChordDiagram) : Graph where
  vertices := List.range D.chords.length
  edges := (List.range D.chords.length).flatMap fun i ↦
    ((List.range D.chords.length).filter fun j ↦
      chordsCross (D.chords.getD i (0, 0)) (D.chords.getD j (0, 0))).map fun j ↦ (i, j)

private lemma flatMap_filter_map_pair (l : List ℕ) (p : ℕ → Bool) (i : ℕ) :
    (((l.filter p).map fun j ↦ (i, j)).flatMap fun e ↦ [e.1, e.2]) =
      l.flatMap fun j ↦ if p j then [i, j] else [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases p a <;> simp [ih]

/-- `ChordDiagram.toGraph` is computable in polynomial time. -/
theorem ChordDiagram.computableInPolyTime_toGraph :
    ComputableInPolyTime encChordDiagram encGraph ChordDiagram.toGraph := by
  have hends : ComputableInPolyTime encChordDiagram encodeBinaryNatList ChordDiagram.endpoints :=
    computableInPolyTime_of_raw (computableInPolyTime_encode_raw encChordDiagram) fun _ ↦ rfl
  have hlenC : ComputableInPolyTime encChordDiagram unaryUnit (fun D ↦ D.chords.length) :=
    (polyTime_div (hends.comp computableInPolyTime_length_binNatList)
      (computableInPolyTime_const encChordDiagram unaryUnit 2)).of_eq fun D ↦ by
      simp [ChordDiagram.endpoints, List.length_flatMap]
  let encDU := encodeProdList encChordDiagram unaryUnit
  let encDUU := encodeProdList encDU unaryUnit
  have hV : ComputableInPolyTime encChordDiagram encodeBinaryNatList
      (fun D ↦ (ChordDiagram.toGraph D).vertices) :=
    (computableInPolyTime_build_binNatList hlenC
      ((computableInPolyTime_snd encChordDiagram unaryUnit).comp
        computableInPolyTime_unary_to_bin)).of_eq fun D ↦ by
      simp [ChordDiagram.toGraph]
  have hEflat : ComputableInPolyTime encChordDiagram encodeBinaryNatList
      (fun D ↦ (ChordDiagram.toGraph D).edges.flatMap fun e ↦ [e.1, e.2]) := by
    have hE2 := ((computableInPolyTime_fst encDU unaryUnit).comp
      (computableInPolyTime_fst encChordDiagram unaryUnit)).comp hends
    have hi := (computableInPolyTime_fst encDU unaryUnit).comp
      (computableInPolyTime_snd encChordDiagram unaryUnit)
    have hj : ComputableInPolyTime encDUU unaryUnit Prod.snd := computableInPolyTime_snd _ _
    have h2i := polyTime_mul (computableInPolyTime_const encDUU unaryUnit 2) hi
    have h2i1 := polyTime_add h2i (computableInPolyTime_const encDUU unaryUnit 1)
    have h2j := polyTime_mul (computableInPolyTime_const encDUU unaryUnit 2) hj
    have h2j1 := polyTime_add h2j (computableInPolyTime_const encDUU unaryUnit 1)
    have hci : ComputableInPolyTime encDUU (encodeProdList encodeBinaryNat encodeBinaryNat)
        (fun x ↦ x.1.1.chords.getD x.1.2 (0, 0)) :=
      (((hE2.prodMk h2i).comp computableInPolyTime_getD_binNatList).prodMk
        ((hE2.prodMk h2i1).comp computableInPolyTime_getD_binNatList)).of_eq fun x ↦ by
        have hg := flatMap_pair_getD x.1.1.chords x.1.2; exact Prod.ext hg.1 hg.2
    have hcj : ComputableInPolyTime encDUU (encodeProdList encodeBinaryNat encodeBinaryNat)
        (fun x ↦ x.1.1.chords.getD x.2 (0, 0)) :=
      (((hE2.prodMk h2j).comp computableInPolyTime_getD_binNatList).prodMk
        ((hE2.prodMk h2j1).comp computableInPolyTime_getD_binNatList)).of_eq fun x ↦ by
        have hg := flatMap_pair_getD x.1.1.chords x.2; exact Prod.ext hg.1 hg.2
    have hcross : ComputableInPolyTime encDUU encodeBool
        (fun x ↦ chordsCross (x.1.1.chords.getD x.1.2 (0, 0)) (x.1.1.chords.getD x.2 (0, 0))) :=
      (hci.prodMk hcj).comp computableInPolyTime_chordsCross
    have hpair : ComputableInPolyTime encDUU encodeBinaryNatList (fun x ↦ [x.1.2, x.2]) :=
      ((hi.comp computableInPolyTime_unary_to_bin).prodMk
        ((hj.comp computableInPolyTime_unary_to_bin).comp
          computableInPolyTime_singleton_binNatList)).comp computableInPolyTime_cons_binNatList
    have hnil : ComputableInPolyTime encDUU encodeBinaryNatList (fun _ ↦ []) :=
      computableInPolyTime_const encDUU encodeBinaryNatList []
    refine (computableInPolyTime_build_flatMap_binNatList hlenC <|
      computableInPolyTime_build_flatMap_binNatList ((computableInPolyTime_fst _ _).comp hlenC)
        (ComputableInPolyTime.ite hcross hpair hnil)).of_eq fun D ↦ ?_
    simp only [ChordDiagram.toGraph, List.flatMap_assoc]
    exact List.flatMap_congr fun i _ ↦ (flatMap_filter_map_pair _ _ i).symm
  have hE : ComputableInPolyTime encChordDiagram encChordList
      (fun D ↦ (ChordDiagram.toGraph D).edges) :=
    computableInPolyTime_of_raw (hEflat.comp computableInPolyTime_encodeBinaryNatList_raw)
      fun _ ↦ rfl
  exact computableInPolyTime_of_raw
    ((hV.prodMk hE).comp (computableInPolyTime_encode_raw (encodeProdList encodeBinaryNatList
      encChordList))) fun _ ↦ rfl

/-- Adjacency characterization of `(D.toGraph).toSimpleGraph` on `i, j < D.chords.length`. -/
theorem ChordDiagram.toGraph_adj_iff (D : ChordDiagram) {i j : ℕ}
    (hi : i < D.chords.length) (hj : j < D.chords.length) :
    D.toGraph.toSimpleGraph.Adj i j ↔ chordsCross D.chords[i] D.chords[j] = true := by
  have hmem {a b : ℕ} : (a, b) ∈ D.toGraph.edges ↔
      a < D.chords.length ∧ b < D.chords.length ∧
        chordsCross (D.chords.getD a (0, 0)) (D.chords.getD b (0, 0)) = true := by
    simp only [ChordDiagram.toGraph, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, Prod.mk.injEq]
    exact ⟨fun ⟨_, ha, _, ⟨hb, hx⟩, rfl, rfl⟩ ↦ ⟨ha, hb, hx⟩,
      fun ⟨ha, hb, hx⟩ ↦ ⟨a, ha, b, ⟨hb, hx⟩, rfl, rfl⟩⟩
  have hgi : D.chords.getD i (0, 0) = D.chords[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have hgj : D.chords.getD j (0, 0) = D.chords[j] := by simp [List.getD_eq_getElem?_getD, hj]
  rw [Graph.toSimpleGraph_adj, hmem, hmem, hgi, hgj, chordsCross_comm D.chords[j]]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ h'.2.2) (fun h' ↦ h'.2.2),
    fun hx ↦ ⟨fun heq ↦ by subst heq; simp at hx, .inl ⟨hi, hj, hx⟩⟩⟩

/-- Canonical graph isomorphism `D.toGraph.induced ≃g D.toSimpleGraph`. -/
@[expose] def ChordDiagram.inducedIso (D : ChordDiagram) :
    D.toGraph.induced ≃g D.toSimpleGraph where
  toEquiv :=
    { toFun := fun v ↦ ⟨v.val, List.mem_range.mp v.property⟩
      invFun := fun i ↦ ⟨i.val, List.mem_range.mpr i.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := by
    have hu := List.mem_range.mp u.property
    have hv := List.mem_range.mp v.property
    change chordsCross (D.chords[u.val]'hu) (D.chords[v.val]'hv) = true ↔
      D.toGraph.toSimpleGraph.Adj u.val v.val
    exact (D.toGraph_adj_iff hu hv).symm

/-- A simple graph `G` is a *circle graph* if its vertices admit real chord endpoints `l, r : V → ℝ`
with `l u < r u`, pairwise distinct endpoints (`Function.Injective (Sum.elim l r)`), and adjacency
characterized by strict endpoint alternation `(l u < l v ∧ l v < r u ∧ r u < r v)` or symmetric. -/
def IsCircleGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, (∀ u : V, l u < r u) ∧ Function.Injective (Sum.elim l r) ∧
    ∀ u v : V, u ≠ v →
      (G.Adj u v ↔ (l u < l v ∧ l v < r u ∧ r u < r v) ∨ (l v < l u ∧ l u < r v ∧ r v < r u))

/-- Logical characterization of `IsCircleGraph`. -/
theorem isCircleGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsCircleGraph G ↔
      ∃ l r : V → ℝ, (∀ u : V, l u < r u) ∧ Function.Injective (Sum.elim l r) ∧
        ∀ u v : V, u ≠ v →
          (G.Adj u v ↔
            (l u < l v ∧ l v < r u ∧ r u < r v) ∨ (l v < l u ∧ l u < r v ∧ r v < r u)) :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsCircleGraph`. -/
theorem isCircleGraph_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) (hG : IsCircleGraph G) : IsCircleGraph H := by
  obtain ⟨l, r, hlt, hinj, hadj⟩ := hG
  refine ⟨l ∘ e, r ∘ e, fun u ↦ hlt (e u), ?_, fun u v huv ↦ ?_⟩
  · rintro (u | u) (v | v) h
    · have heq : Sum.elim l r (.inl (e u)) = Sum.elim l r (.inl (e v)) := h
      exact congrArg Sum.inl (e.injective (Sum.inl.inj (hinj heq)))
    · have heq : Sum.elim l r (.inl (e u)) = Sum.elim l r (.inr (e v)) := h
      exact nomatch hinj heq
    · have heq : Sum.elim l r (.inr (e u)) = Sum.elim l r (.inl (e v)) := h
      exact nomatch hinj heq
    · have heq : Sum.elim l r (.inr (e u)) = Sum.elim l r (.inr (e v)) := h
      exact congrArg Sum.inr (e.injective (Sum.inr.inj (hinj heq)))
  · rw [← e.map_adj_iff, hadj (e u) (e v) (e.injective.ne huv)]; rfl

/-- Every valid `ChordDiagram` represents a circle graph. -/
theorem ChordDiagram.WellFormed.isCircleGraph_toSimpleGraph {D : ChordDiagram} (hD : D.WellFormed) :
    IsCircleGraph D.toSimpleGraph := by
  obtain ⟨hlt, hnd⟩ := hD
  have hlenE : D.endpoints.length = 2 * D.chords.length := by
    have : ∀ L : List (ℕ × ℕ), (L.flatMap fun c ↦ [c.1, c.2]).length = 2 * L.length := by
      intro L; induction L with
      | nil => rfl
      | cons _ tl ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
          omega
    exact this D.chords
  have hget2 (i : Fin D.chords.length) :
      D.endpoints[2 * i.val]'(by omega) = (D.chords[i.val]).1 ∧
      D.endpoints[2 * i.val + 1]'(by omega) = (D.chords[i.val]).2 := by
    rcases i with ⟨idx, hidx⟩
    have haux : ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < L.length)
        (h0 : 2 * k < (L.flatMap fun c ↦ [c.1, c.2]).length)
        (h1 : 2 * k + 1 < (L.flatMap fun c ↦ [c.1, c.2]).length),
        (L.flatMap fun c ↦ [c.1, c.2])[2 * k]'h0 = (L[k]'hk).1 ∧
        (L.flatMap fun c ↦ [c.1, c.2])[2 * k + 1]'h1 = (L[k]'hk).2 := by
      intro L; induction L with
      | nil => intro k hk; simp at hk
      | cons c tl ih =>
          intro k hk h0 h1
          rcases k with _ | k'
          · exact ⟨rfl, rfl⟩
          · have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
            have he0 : 2 * (k' + 1) = (2 * k') + 2 := by omega
            have he1 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              List.length_cons] at h0 h1
            have := ih k' hk' (by omega) (by omega)
            refine ⟨?_, ?_⟩
            · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, he0,
                List.getElem_cons_succ] using this.1
            · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, he1,
                List.getElem_cons_succ] using this.2
    exact haux D.chords idx hidx
      (by change 2 * idx < D.endpoints.length; omega)
      (by change 2 * idx + 1 < D.endpoints.length; omega)
  have hinjE := List.nodup_iff_injective_getElem.mp hnd
  refine ⟨fun i ↦ ((D.chords[i.val]).1 : ℝ), fun i ↦ ((D.chords[i.val]).2 : ℝ),
    fun i ↦ Nat.cast_lt.mpr (hlt _ (List.getElem_mem i.isLt)), ?_, fun i j _ ↦ ?_⟩
  · rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_inj] at h
    · rw [← (hget2 i).1, ← (hget2 j).1] at h
      have := congrArg Fin.val (@hinjE ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ h); dsimp at this
      exact congrArg Sum.inl (Fin.ext (by omega))
    · rw [← (hget2 i).1, ← (hget2 j).2] at h
      have := congrArg Fin.val (@hinjE ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ h)
      dsimp at this; omega
    · rw [← (hget2 i).2, ← (hget2 j).1] at h
      have := congrArg Fin.val (@hinjE ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ h)
      dsimp at this; omega
    · rw [← (hget2 i).2, ← (hget2 j).2] at h
      have := congrArg Fin.val (@hinjE ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ h)
      dsimp at this
      exact congrArg Sum.inr (Fin.ext (by omega))
  · change chordsCross D.chords[i.val] D.chords[j.val] = true ↔ _
    rw [chordsCross_eq_true_iff]
    simp only [Nat.cast_lt]

/-- Every valid `ChordDiagram` yields an induced `Cslib.Complexity.Graph` that is a circle graph. -/
theorem ChordDiagram.WellFormed.isCircleGraph_induced {D : ChordDiagram} (hD : D.WellFormed) :
    IsCircleGraph D.toGraph.induced :=
  isCircleGraph_of_iso D.inducedIso hD.isCircleGraph_toSimpleGraph

/-- Every edgeless finite graph is a circle graph. -/
theorem isCircleGraph_bot {V : Type*} [Finite V] : IsCircleGraph (⊥ : SimpleGraph V) := by
  let e := Finite.equivFin V
  refine ⟨fun v ↦ (2 * (e v).val : ℝ), fun v ↦ (2 * (e v).val + 1 : ℝ),
    fun v ↦ by linarith, ?_, fun u v _ ↦ ?_⟩
  · rintro (u | u) (v | v) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · have : (2 * (e u).val : ℕ) = 2 * (e v).val := by exact_mod_cast h
      exact congrArg Sum.inl (e.injective (Fin.ext (by omega)))
    · have : (2 * (e u).val : ℕ) = 2 * (e v).val + 1 := by exact_mod_cast h
      omega
    · have : (2 * (e u).val + 1 : ℕ) = 2 * (e v).val := by exact_mod_cast h
      omega
    · have : (2 * (e u).val + 1 : ℕ) = 2 * (e v).val + 1 := by exact_mod_cast h
      exact congrArg Sum.inr (e.injective (Fin.ext (by omega)))
  · simp only [SimpleGraph.bot_adj, false_iff, not_or, not_and]
    have h1 : ∀ a b : ℕ, ¬ ((2 * a : ℝ) < 2 * b ∧ (2 * b : ℝ) < 2 * a + 1) := by
      intro a b ⟨ha, hb⟩
      have ha' : 2 * a < 2 * b := by exact_mod_cast ha
      have hb' : 2 * b < 2 * a + 1 := by exact_mod_cast hb
      omega
    exact ⟨fun ha hb _ ↦ h1 (e u).val (e v).val ⟨ha, hb⟩,
      fun ha hb _ ↦ h1 (e v).val (e u).val ⟨ha, hb⟩⟩

/-! ### 2. Decision problems: `ChordDominatingSet` and `CircleDominatingSet` -/

/-- Instance `(diagram, bound)` of Dominating Set on explicit chord diagrams. -/
@[ext]
structure ChordDominatingSetInstance where
  /-- Input circle chord diagram. -/
  diagram : ChordDiagram
  /-- Dominating-set cardinality bound `k`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ChordDominatingSetInstance`. -/
@[expose] def encChordDominatingSet (I : ChordDominatingSetInstance) : List (Bool ⊕ Bool) :=
  encodeProdList encChordDiagram encodeBinaryNat (I.diagram, I.bound)

/-- **Dominating Set on explicit chord diagrams**: valid diagrams `D` and budget `k` such that
`(D.toGraph, k) ∈ DominatingSet`. -/
@[expose] def ChordDominatingSet : Set ChordDominatingSetInstance :=
  { I | I.diagram.WellFormed ∧
    (⟨I.diagram.toGraph, I.bound⟩ : DominatingSetInstance) ∈ DominatingSet }

/-- Characterization of `ChordDominatingSet` in terms of `Finset (Fin |D|)` dominating sets of
cardinality at most `I.bound`. -/
theorem mem_chordDominatingSet_iff {I : ChordDominatingSetInstance} :
    I ∈ ChordDominatingSet ↔
      I.diagram.WellFormed ∧ I.bound ≤ I.diagram.chords.length ∧
        ∃ S : Finset (Fin I.diagram.chords.length),
          I.diagram.toSimpleGraph.IsDominatingSet (S : Set (Fin I.diagram.chords.length)) ∧
          S.card ≤ I.bound := by
  classical
  set D := I.diagram
  set n := D.chords.length
  have hcard : D.toGraph.vertices.toFinset.card = n := by
    dsimp [ChordDiagram.toGraph]
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  change (D.WellFormed ∧ I.bound ≤ D.toGraph.vertices.toFinset.card ∧ _) ↔ _
  rw [hcard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨S, hsub, hdom, hle⟩
    let S' : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val ∈ S
    have hinj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
    have himg : S'.image Fin.val = S := by
      ext v; simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hv ↦ ?_⟩
      have hlt : v < n := List.mem_range.mp (hsub v hv)
      exact ⟨⟨v, hlt⟩, hv, rfl⟩
    refine ⟨S', SimpleGraph.isDominatingSet_iff.mpr fun i ↦ ?_,
      by rw [← Finset.card_image_of_injective S' hinj, himg]; exact hle⟩
    rcases hdom i.val (List.mem_range.mpr i.isLt) with hiS | ⟨s, hsS, hadj⟩
    · exact .inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩))
    · have hslt : s < n := List.mem_range.mp (hsub s hsS)
      exact .inr ⟨⟨s, hslt⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩),
        (D.toGraph_adj_iff i.isLt hslt).mp hadj⟩
  · rintro ⟨S', hdom, hle⟩
    let S : Finset ℕ := S'.image Fin.val
    refine ⟨S, fun v hv ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact List.mem_range.mpr i.isLt,
      fun v hv ↦ ?_, Finset.card_image_le.trans hle⟩
    have hvlt : v < n := List.mem_range.mp hv
    rcases SimpleGraph.isDominatingSet_iff.mp hdom ⟨v, hvlt⟩ with hvS | ⟨s, hsS, hadj⟩
    · exact .inl (Finset.mem_image.mpr ⟨⟨v, hvlt⟩, Finset.mem_coe.mp hvS, rfl⟩)
    · exact .inr ⟨s.val, Finset.mem_image.mpr ⟨s, Finset.mem_coe.mp hsS, rfl⟩,
        (D.toGraph_adj_iff hvlt s.isLt).mpr hadj⟩

private lemma length_le_encodeBinaryNatList (l : List ℕ) :
    l.length ≤ (encodeBinaryNatList l).length := by
  induction l with
  | nil => simp
  | cons a t ih => rw [encodeBinaryNatList_cons]; simp only [List.length_cons,
    List.length_append]; omega

private lemma distinctCount_eq_card (l : List ℕ) (P : ℕ → Bool) :
    ((List.range l.length).filter fun i ↦ P i &&
      !((List.range i).any fun j ↦ P j && decide (l.getD j 0 = l.getD i 0))).length =
    (((Finset.range l.length).filter fun i ↦ P i = true).image fun i ↦ l.getD i 0).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun i _ ↦ l.getD i 0) (fun i hi ↦ ?_) (fun i hi j hj heq ↦ ?_)
    (fun v hv ↦ ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hi.2.1⟩, rfl⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hj.2.2 i hlt ⟨hi.2.1, heq⟩
    · exact hi.2.2 j hgt ⟨hj.2.1, heq.symm⟩
  · classical
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hv
    have hex : ∃ i, i < l.length ∧ P i = true ∧ l.getD i 0 = l.getD i₀ 0 := by
      simp only [Finset.mem_filter, Finset.mem_range] at hi₀; exact ⟨i₀, hi₀.1, hi₀.2, rfl⟩
    have hi := Nat.find_spec hex
    refine ⟨Nat.find hex, ?_, hi.2.2⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    exact ⟨hi.1, hi.2.1, fun j hj ⟨hp, he⟩ ↦
      Nat.find_min hex hj ⟨hj.trans hi.1, hp, he.trans hi.2.2⟩⟩

private lemma polyTime_of_enc_eq {α α' β αΓ βΓ : Type} {ea : α → List αΓ} {ea' : α' → List αΓ}
    {eb : β → List βΓ} {π : α → α'} {g : α' → β}
    (hg : ComputableInPolyTime ea' eb g) (hπ : ∀ x, ea x = ea' (π x)) :
    ComputableInPolyTime ea eb (g ∘ π) := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with
    outputsFun := fun x ↦ by simpa only [Function.comp_apply, hπ x] using M.outputsFun (π x) }⟩

private lemma dominatingSet_inNP : InNP encDominatingSet DominatingSet := by
  let encQ := encodeProdList encDominatingSet (id : List Bool → List Bool)
  let encQI := encodeProdList encQ unaryUnit
  let encQIJ := encodeProdList encQI unaryUnit
  let encQIJK := encodeProdList encQIJ unaryUnit
  have hI : ComputableInPolyTime encQ encDominatingSet Prod.fst := computableInPolyTime_fst _ _
  have hw : ComputableInPolyTime encQ (id : List Bool → List Bool) Prod.snd :=
    computableInPolyTime_snd _ _
  have hG := hI.comp (polyTime_of_enc_eq (computableInPolyTime_fst encGraph encodeBinaryNat)
    (π := fun I : DominatingSetInstance ↦ (I.graph, I.bound)) fun _ ↦ rfl)
  have hk := hI.comp (polyTime_of_enc_eq (computableInPolyTime_snd encGraph encodeBinaryNat)
    (π := fun I : DominatingSetInstance ↦ (I.graph, I.bound)) fun _ ↦ rfl)
  have hV := hG.comp (polyTime_of_enc_eq (computableInPolyTime_fst encodeBinaryNatList encChordList)
    (π := fun G : Graph ↦ (G.vertices, G.edges)) fun _ ↦ rfl)
  have hE := hG.comp (computableInPolyTime_of_raw (eb := encodeBinaryNatList)
    (f := fun G : Graph ↦ G.edges.flatMap fun e : ℕ × ℕ ↦ [e.1, e.2])
    ((polyTime_of_enc_eq (computableInPolyTime_snd encodeBinaryNatList encChordList)
      (π := fun G : Graph ↦ (G.vertices, G.edges)) fun _ ↦ rfl).comp
      (computableInPolyTime_encode_raw encChordList)) fun _ ↦ rfl)
  have hn := hV.comp computableInPolyTime_length_binNatList
  have hm : ComputableInPolyTime encQ unaryUnit
      (fun q : DominatingSetInstance × List Bool ↦ q.1.graph.edges.length) :=
    (polyTime_div (hE.comp computableInPolyTime_length_binNatList)
      (computableInPolyTime_const encQ unaryUnit 2)).of_eq fun q ↦ by simp [List.length_flatMap]
  have hwlen := polyTime_eq (hw.comp (computableInPolyTime_length _)) hn
  have hV1 := (computableInPolyTime_fst encQ unaryUnit).comp hV
  have hw1 := (computableInPolyTime_fst encQ unaryUnit).comp hw
  have hi1 : ComputableInPolyTime encQI unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hV2 := (computableInPolyTime_fst encQI unaryUnit).comp hV1
  have hw2 := (computableInPolyTime_fst encQI unaryUnit).comp hw1
  have hi2 := (computableInPolyTime_fst encQI unaryUnit).comp hi1
  have hj2 : ComputableInPolyTime encQIJ unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hvi2 := (hV2.prodMk hi2).comp computableInPolyTime_getD_binNatList
  have hvj2 := (hV2.prodMk hj2).comp computableInPolyTime_getD_binNatList
  have heqij := (hvj2.prodMk hvi2).comp computableInPolyTime_eq_binNat
  have hdistCount := hn.count_lt (hi1.exists_lt heqij).not
  have hk_le_dist :=
    (hk.prodMk (hdistCount.comp computableInPolyTime_unary_to_bin)).comp
      computableInPolyTime_le_binNat
  have hselCount := hn.count_lt ((polyTime_list_getD hw1 hi1).and
    (hi1.exists_lt ((polyTime_list_getD hw2 hj2).and heqij)).not)
  have hsel_le_k :=
    ((hselCount.comp computableInPolyTime_unary_to_bin).prodMk hk).comp
      computableInPolyTime_le_binNat
  have hE3 := (((computableInPolyTime_fst encQIJ unaryUnit).comp
    (computableInPolyTime_fst encQI unaryUnit)).comp (computableInPolyTime_fst encQ unaryUnit)).comp
    hE
  have hvi3 := (computableInPolyTime_fst encQIJ unaryUnit).comp hvi2
  have hvj3 := (computableInPolyTime_fst encQIJ unaryUnit).comp hvj2
  have hk3 : ComputableInPolyTime encQIJK unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have h2k := polyTime_mul (computableInPolyTime_const encQIJK unaryUnit 2) hk3
  have h2k1 := polyTime_add h2k (computableInPolyTime_const encQIJK unaryUnit 1)
  have he1 := (hE3.prodMk h2k).comp computableInPolyTime_getD_binNatList
  have he2 := (hE3.prodMk h2k1).comp computableInPolyTime_getD_binNatList
  have hedgeMatch :=
    (((he1.prodMk hvi3).comp computableInPolyTime_eq_binNat).and
      ((he2.prodMk hvj3).comp computableInPolyTime_eq_binNat)).or
    (((he1.prodMk hvj3).comp computableInPolyTime_eq_binNat).and
      ((he2.prodMk hvi3).comp computableInPolyTime_eq_binNat))
  have hm2 := ((computableInPolyTime_fst encQI unaryUnit).comp
    (computableInPolyTime_fst encQ unaryUnit)).comp hm
  have hdom := hn.forall_lt <| ((computableInPolyTime_fst encQ unaryUnit).comp hn).exists_lt <|
    (polyTime_list_getD hw2 hj2).and (heqij.or (heqij.not.and (hm2.exists_lt hedgeMatch)))
  rw [inNP_iff]
  refine ⟨Polynomial.X, _, ((hwlen.and hk_le_dist).and hsel_le_k).and hdom, fun I ↦ ?_⟩
  classical
  let vs := I.graph.vertices
  let es := I.graph.edges
  have hdist_eq : ((List.range I.graph.vertices.length).filter fun i ↦
      !((List.range i).any fun j ↦
        decide (I.graph.vertices.getD j 0 = I.graph.vertices.getD i 0))).length =
      I.graph.vertices.toFinset.card := by
    have h1 := distinctCount_eq_card I.graph.vertices (fun _ ↦ true)
    simp only [Bool.true_and, Finset.filter_true] at h1
    rw [h1]; congr 1; ext v
    simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun ⟨i, hi, he⟩ ↦ he ▸ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi),
      fun hv ↦ let ⟨i, hi, he⟩ := List.getElem_of_mem hv
        ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact he⟩⟩
  have hlen_bound : vs.length ≤ Polynomial.X.eval (encDominatingSet I).length := by
    simp only [Polynomial.eval_X, encDominatingSet, encGraph, length_encodeProdList]
    linarith [length_le_encodeBinaryNatList vs]
  constructor
  · rintro ⟨hkb, S, hSsub, hSdom, hScard⟩
    let w : List Bool := (List.range vs.length).map fun i ↦ decide (vs.getD i 0 ∈ S)
    have hw_len : w.length = vs.length := by simp [w]
    have hw_get : ∀ i < vs.length, w.getD i false = decide (vs.getD i 0 ∈ S) := fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w, hi])]
      simp [w]
    refine ⟨w, hw_len.le.trans hlen_bound, ?_⟩
    simp only [Function.comp_apply, id_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    rw [hdist_eq]
    refine ⟨⟨⟨hw_len, hkb⟩, ?_⟩, ?_⟩
    · rw [distinctCount_eq_card vs (fun i ↦ w.getD i false)]
      refine (Finset.card_le_card fun v hv ↦ ?_).trans hScard
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [hw_get i hi.1, decide_eq_true_eq] at hi; exact hi.2
    · intro i hi
      have hvi : vs.getD i 0 ∈ vs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
      rcases hSdom (vs.getD i 0) hvi with hmem | ⟨s, hsS, hadj⟩
      · exact ⟨i, hi, by rw [hw_get i hi, decide_eq_true_eq]; exact hmem, .inl rfl⟩
      · obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem (hSsub s hsS)
        have hvj : vs.getD j 0 = s := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hjs
        refine ⟨j, hj, by rw [hw_get j hj, decide_eq_true_eq, hvj]; exact hsS, .inr ⟨?_, ?_⟩⟩
        · rw [hvj, decide_eq_false_iff_not]; exact hadj.1.symm
        · rw [Graph.toSimpleGraph_adj] at hadj
          rcases hadj.2 with he | he
          · obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
            have hg := flatMap_pair_getD es k
            rw [show es.getD k (0, 0) = es[k] by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl, hke] at hg
            exact ⟨k, hk, .inl ⟨hg.1, hg.2.trans hvj.symm⟩⟩
          · obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
            have hg := flatMap_pair_getD es k
            rw [show es.getD k (0, 0) = es[k] by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl, hke] at hg
            exact ⟨k, hk, .inr ⟨hg.1.trans hvj.symm, hg.2⟩⟩
  · rintro ⟨w, _, hV⟩
    simp only [Function.comp_apply, id_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hV
    rw [hdist_eq] at hV
    rcases hV with ⟨⟨⟨_, hkb⟩, hcard⟩, hdom⟩
    let S : Finset ℕ :=
      ((Finset.range vs.length).filter fun i ↦ w.getD i false = true).image fun i ↦ vs.getD i 0
    refine ⟨hkb, S, fun v hv ↦ ?_, fun v hv ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hi' : i < vs.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi'
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hvi : vs.getD i 0 = vs[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      obtain ⟨j, hj, hwj, heq | ⟨hne, k, hk, hke⟩⟩ := hdom i hi
      · exact .inl (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hwj⟩, heq.trans hvi⟩)
      · refine .inr ⟨vs.getD j 0, Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hwj⟩, rfl⟩, ?_⟩
        rw [Graph.toSimpleGraph_adj, ← hvi]
        refine ⟨Ne.symm (decide_eq_false_iff_not.mp hne), ?_⟩
        have hg := flatMap_pair_getD es k
        have hgk : es.getD k (0, 0) = es[k] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        rw [hgk] at hg
        rcases hke with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ((show (vs.getD i 0, vs.getD j 0) = es[k] from
            Prod.ext (h1.symm.trans hg.1) (h2.symm.trans hg.2)) ▸ List.getElem_mem hk)
        · exact .inr ((show (vs.getD j 0, vs.getD i 0) = es[k] from
            Prod.ext (h1.symm.trans hg.1) (h2.symm.trans hg.2)) ▸ List.getElem_mem hk)
    · rwa [distinctCount_eq_card vs (fun i ↦ w.getD i false)] at hcard

/-- `ChordDominatingSet` belongs to `NP`. -/
theorem chordDominatingSet_mem_NP : InNP encChordDominatingSet ChordDominatingSet := by
  have hdiag : ComputableInPolyTime encChordDominatingSet encChordDiagram
      ChordDominatingSetInstance.diagram :=
    polyTime_of_enc_eq (computableInPolyTime_fst encChordDiagram encodeBinaryNat)
      (π := fun I : ChordDominatingSetInstance ↦ (I.diagram, I.bound)) fun _ ↦ rfl
  have hbd : ComputableInPolyTime encChordDominatingSet encodeBinaryNat
      ChordDominatingSetInstance.bound :=
    polyTime_of_enc_eq (computableInPolyTime_snd encChordDiagram encodeBinaryNat)
      (π := fun I : ChordDominatingSetInstance ↦ (I.diagram, I.bound)) fun _ ↦ rfl
  have hval : InP encChordDominatingSet {I : ChordDominatingSetInstance | I.diagram.WellFormed} :=
    inP_iff.mpr ⟨fun I ↦ I.diagram.isValidBool,
      fun I ↦ (ChordDiagram.isValidBool_eq_true_iff I.diagram).symm,
      hdiag.comp ChordDiagram.computableInPolyTime_isValidBool⟩
  have hdomNP : InNP encChordDominatingSet
      {I : ChordDominatingSetInstance | (⟨I.diagram.toGraph, I.bound⟩ : DominatingSetInstance) ∈
        DominatingSet} :=
    dominatingSet_inNP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr
      ⟨fun I ↦ ⟨I.diagram.toGraph, I.bound⟩,
        computableInPolyTime_of_raw (eb := encDominatingSet)
          (((hdiag.comp ChordDiagram.computableInPolyTime_toGraph).prodMk hbd).comp
            (computableInPolyTime_encode_raw (encodeProdList encGraph encodeBinaryNat)))
          fun _ ↦ rfl,
        fun _ ↦ Iff.rfl⟩)
  have hset : ChordDominatingSet =
      {I : ChordDominatingSetInstance |
        (⟨I.diagram.toGraph, I.bound⟩ : DominatingSetInstance) ∈ DominatingSet} ∩
      {I : ChordDominatingSetInstance | I.diagram.WellFormed} := Set.ext fun _ ↦ and_comm
  exact hset ▸ hdomNP.inter_inP hval

/-- Instance carrier for Dominating Set restricted to circle graphs. -/
@[ext]
structure CircleDominatingSetInstance where
  /-- Underlying Dominating Set instance `(G, k)`. -/
  base : DominatingSetInstance
  /-- Proof that the induced simple graph of `G` is a circle graph. -/
  isCircle : IsCircleGraph base.graph.induced

/-- Binary encoding of `CircleDominatingSetInstance` inherited from `encDominatingSet`. -/
@[expose] def encCircleDominatingSet (I : CircleDominatingSetInstance) :
    List ((Bool ⊕ Bool) ⊕ Bool) :=
  encDominatingSet I.base

/-- **Dominating Set restricted to circle graphs**. -/
@[expose] def CircleDominatingSet : Set CircleDominatingSetInstance :=
  { I | I.base ∈ DominatingSet }

/-- `CircleDominatingSet` belongs to `NP`. -/
theorem circleDominatingSet_mem_NP : InNP encCircleDominatingSet CircleDominatingSet := by
  have hval : ComputableInPolyTime encCircleDominatingSet encDominatingSet
      CircleDominatingSetInstance.base :=
    computableInPolyTime_of_raw (computableInPolyTime_encode_raw encCircleDominatingSet)
      fun _ ↦ rfl
  exact dominatingSet_inNP.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr ⟨CircleDominatingSetInstance.base, hval, fun _ ↦ Iff.rfl⟩)

/-- Canonical valid chord yes-instance (`D = ∅`, `k = 0`). -/
def chordDSYes : ChordDominatingSetInstance := ⟨⟨[]⟩, 0⟩

/-- Canonical valid chord no-instance (`D = [(0, 1)]`, `k = 0`). -/
def chordDSNo : ChordDominatingSetInstance := ⟨⟨[(0, 1)]⟩, 0⟩

/-- `chordDSYes` belongs to `ChordDominatingSet`. -/
theorem chordDSYes_mem : chordDSYes ∈ ChordDominatingSet :=
  mem_chordDominatingSet_iff.mpr ⟨⟨by simp [chordDSYes], by simp [chordDSYes,
    ChordDiagram.endpoints]⟩,
    le_rfl, ∅, SimpleGraph.isDominatingSet_iff.mpr fun i ↦ Fin.elim0 i, le_rfl⟩

/-- `chordDSNo` does not belong to `ChordDominatingSet`. -/
theorem chordDSNo_not_mem : chordDSNo ∉ ChordDominatingSet := by
  rw [mem_chordDominatingSet_iff]
  rintro ⟨_, _, S, hdom, hle⟩
  have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  subst hemp
  rcases SimpleGraph.isDominatingSet_iff.mp hdom ⟨0, by decide⟩ with h | ⟨_, h, _⟩ <;> simp at h


/-! ### 3. Isolated local domination subdiagrams -/

/-- The 3-chord forced-selection unit at base offset `b` with long chord reaching `R > b + 9`:
`[(b + 1, b + 7), (b + 2, b + 6), (b + 4, R)]` (index `2` is the long chord). -/
@[expose] def chordForcedUnit (b R : ℕ) : List (ℕ × ℕ) :=
  [(b + 1, b + 7), (b + 2, b + 6), (b + 4, R)]

/-- The 4-chord `(1, 1)` twin-choice unit at base offset `b` with positive long chord `Rp` and
negative long chord `Rm` (`Rp, Rm > b + 30`):
`[(b + 2, b + 22), (b + 4, b + 20), (b + 10, Rp), (b + 14, Rm)]`
(index `2` is `L⁺`, index `3` is `L⁻`). -/
@[expose] def chordChoiceUnit (b Rp Rm : ℕ) : List (ℕ × ℕ) :=
  [(b + 2, b + 22), (b + 4, b + 20), (b + 10, Rp), (b + 14, Rm)]

/-- The 12-chord `(2, 1)` variable gadget at base offset `b` with two majority long chords
`R₁, R₂` (indices `3` and `10`) and one minority long chord `Rm` (index `11`), all `> b + 80`:
`[u₂, u₁, y₁, L₁, z₁, z₂, z₃, z₄, v₂, v₁, L₂, M]`, minimum private domination budget `3`. -/
@[expose] def chordPathCoupledUnit (b R₁ R₂ Rm : ℕ) : List (ℕ × ℕ) :=
  [(b + 2, b + 26), (b + 4, b + 24), (b + 12, b + 30), (b + 16, R₁),
   (b + 28, b + 36), (b + 34, b + 42), (b + 40, b + 48), (b + 46, b + 58),
   (b + 50, b + 74), (b + 52, b + 72), (b + 56, R₂), (b + 66, Rm)]


/-- Endpoint bounds and duplicate-freeness of `chordForcedUnit`. -/
theorem chordForcedUnit_props {b R : ℕ} (hR : b + 10 ≤ R) :
    (∀ c ∈ chordForcedUnit b R, c.1 < c.2 ∧ b < c.1 ∧ c.1 < b + 10 ∧
      (c.2 < b + 10 ∨ c.2 = R)) ∧
    ((chordForcedUnit b R).flatMap fun c ↦ [c.1, c.2]).Nodup := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [chordForcedUnit, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> omega
  · simp only [chordForcedUnit, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp, List.nodup_nil⟩ <;> omega

/-- Endpoint bounds and duplicate-freeness of `chordChoiceUnit`. -/
theorem chordChoiceUnit_props {b Rp Rm : ℕ} (hp : b + 30 ≤ Rp) (hm : b + 30 ≤ Rm)
    (hne : Rp ≠ Rm) :
    (∀ c ∈ chordChoiceUnit b Rp Rm, c.1 < c.2 ∧ b < c.1 ∧ c.1 < b + 30 ∧
      (c.2 < b + 30 ∨ c.2 = Rp ∨ c.2 = Rm)) ∧
    ((chordChoiceUnit b Rp Rm).flatMap fun c ↦ [c.1, c.2]).Nodup := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [chordChoiceUnit, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  · simp only [chordChoiceUnit, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, List.nodup_nil⟩ <;> omega

/-- Endpoint bounds and duplicate-freeness of `chordPathCoupledUnit`. -/
theorem chordPathCoupledUnit_props {b R₁ R₂ Rm : ℕ}
    (h1 : b + 80 ≤ R₁) (h2 : b + 80 ≤ R₂) (hm : b + 80 ≤ Rm)
    (h12 : R₁ ≠ R₂) (h1m : R₁ ≠ Rm) (h2m : R₂ ≠ Rm) :
    (∀ c ∈ chordPathCoupledUnit b R₁ R₂ Rm, c.1 < c.2 ∧ b < c.1 ∧ c.1 < b + 80 ∧
      (c.2 < b + 80 ∨ c.2 = R₁ ∨ c.2 = R₂ ∨ c.2 = Rm)) ∧
    ((chordPathCoupledUnit b R₁ R₂ Rm).flatMap fun c ↦ [c.1, c.2]).Nodup := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [chordPathCoupledUnit, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · let tags : List (Bool × ℕ) :=
      [(false, 2), (false, 26), (false, 4), (false, 24), (false, 12), (false, 30),
       (false, 16), (true, 0), (false, 28), (false, 36), (false, 34), (false, 42),
       (false, 40), (false, 48), (false, 46), (false, 58), (false, 50), (false, 74),
       (false, 52), (false, 72), (false, 56), (true, 1), (false, 66), (true, 2)]
    let evalTag : Bool × ℕ → ℕ
      | (false, d) => b + d
      | (true, 0) => R₁
      | (true, 1) => R₂
      | (true, _) => Rm
    have heqL : ((chordPathCoupledUnit b R₁ R₂ Rm).flatMap fun c ↦ [c.1, c.2]) =
        tags.map evalTag := rfl
    have hndT : tags.Nodup := by decide
    have hbdT : ∀ p ∈ tags, (p.1 = false → p.2 < 80) ∧ (p.1 = true → p.2 < 3) := by decide
    rw [heqL, List.nodup_map_iff_inj_on hndT]
    rintro ⟨b₁, d₁⟩ hp₁ ⟨b₂, d₂⟩ hp₂ heq
    have h₁ := hbdT _ hp₁
    have h₂ := hbdT _ hp₂
    cases b₁ <;> cases b₂
    · have : d₁ = d₂ := by dsimp [evalTag] at heq; omega
      exact congrArg (false, ·) this
    · have hd₁ : d₁ < 80 := h₁.1 rfl
      rcases d₂ with _ | _ | d₂'
      · change b + d₁ = R₁ at heq; omega
      · change b + d₁ = R₂ at heq; omega
      · change b + d₁ = Rm at heq; omega
    · have hd₂ : d₂ < 80 := h₂.1 rfl
      rcases d₁ with _ | _ | d₁'
      · change R₁ = b + d₂ at heq; omega
      · change R₂ = b + d₂ at heq; omega
      · change Rm = b + d₂ at heq; omega
    · have hd₁ : d₁ < 3 := h₁.2 rfl
      have hd₂ : d₂ < 3 := h₂.2 rfl
      have heq_d : d₁ = d₂ := by
        rcases d₁ with _ | _ | _ | d₁'
        · rcases d₂ with _ | _ | _ | d₂'
          · rfl
          · exact (h12 heq).elim
          · exact (h1m heq).elim
          · omega
        · rcases d₂ with _ | _ | _ | d₂'
          · exact (h12 heq.symm).elim
          · rfl
          · exact (h2m heq).elim
          · omega
        · rcases d₂ with _ | _ | _ | d₂'
          · exact (h1m heq.symm).elim
          · exact (h2m heq.symm).elim
          · rfl
          · omega
        · omega
      exact congrArg (true, ·) heq_d

/-- Outside chord isolation: a local chord `p = (lp, rp)` lying strictly inside `(lo, hi)` crosses
no external chord `q = (lq, rq)` that is either disjoint from `[lo, hi]` or strictly encloses
`[lo, hi]` (`lq ≤ lo` and `hi ≤ rq`). -/
theorem chordsCross_eq_false_of_isolated {lo hi : ℕ} {p q : ℕ × ℕ}
    (hp : lo < p.1 ∧ p.1 < p.2 ∧ p.2 < hi)
    (hq : q.2 ≤ lo ∨ hi ≤ q.1 ∨ (q.1 ≤ lo ∧ hi ≤ q.2)) :
    chordsCross p q = false := by
  rw [Bool.eq_false_iff, ne_eq, chordsCross_eq_true_iff]
  omega

/-- Domination lemma for `chordPathCoupledUnit b R₁ R₂ Rm` embedded at offset `off` inside a chord
diagram `D`:
1. Any dominating set `S` satisfies `3 ≤ |S ∩ [off, off + 12)|`.
2. If `|S ∩ [off, off + 12)| = 3` and `off + 11 ∈ S` (`M ∈ S`), then `off + 3 ∉ S` and
   `off + 10 ∉ S` (`L₁, L₂ ∉ S`).
3. Both `{off + 3, off + 5, off + 10}` (`{L₁, z₂, L₂}`, size `3`) and
   `{off + 2, off + 6, off + 11}` (`{y₁, z₃, M}`, size `3`) dominate all `9` local chords
   `{0, 1, 2, 4, 5, 6, 7, 8, 9}`. -/
theorem chordPathCoupledUnit_domination {D : ChordDiagram} {b R₁ R₂ Rm off : ℕ}
    (h1 : b + 80 ≤ R₁) (h2 : b + 80 ≤ R₂) (hm : b + 80 ≤ Rm)
    (hoff : off + 12 ≤ D.chords.length)
    (hslice : ∀ t : Fin 12,
      D.chords[off + t.val]'(by omega) = (chordPathCoupledUnit b R₁ R₂ Rm)[t.val])
    (hiso : ∀ k : Fin D.chords.length, ¬ (off ≤ k.val ∧ k.val < off + 12) →
      (D.chords[k.val]).2 ≤ b ∨ b + 80 ≤ (D.chords[k.val]).1 ∨
        ((D.chords[k.val]).1 ≤ b ∧ b + 80 ≤ (D.chords[k.val]).2)) :
    let g : Fin 12 → Fin D.chords.length := fun t ↦ ⟨off + t.val, by omega⟩
    let blk : Finset (Fin D.chords.length) := Finset.univ.image g
    let isLocal : Fin 12 → Prop := fun t ↦ t.val ≠ 3 ∧ t.val ≠ 10 ∧ t.val ≠ 11
    (∀ S : Finset (Fin D.chords.length),
      D.toSimpleGraph.IsDominatingSet (S : Set _) →
      3 ≤ (S ∩ blk).card ∧
        ((S ∩ blk).card = 3 → g 11 ∈ S → g 3 ∉ S ∧ g 10 ∉ S)) ∧
    (∀ t : Fin 12, isLocal t →
      g t ∈ ({g 3, g 5, g 10} : Finset _) ∨
        ∃ s ∈ ({g 3, g 5, g 10} : Finset _), D.toSimpleGraph.Adj (g t) s) ∧
    (∀ t : Fin 12, isLocal t →
      g t ∈ ({g 2, g 6, g 11} : Finset _) ∨
        ∃ s ∈ ({g 2, g 6, g 11} : Finset _), D.toSimpleGraph.Adj (g t) s) := by
  intro g blk isLocal
  have hginj : Function.Injective g := fun a c h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have hlocal_bd (t : Fin 12) (ht : isLocal t) :
      b < (D.chords[(g t).val]).1 ∧ (D.chords[(g t).val]).1 < (D.chords[(g t).val]).2 ∧
        (D.chords[(g t).val]).2 < b + 80 := by
    dsimp [g, isLocal] at ht ⊢
    rw [hslice t]
    fin_cases t <;> simp [chordPathCoupledUnit] at ht ⊢
  have hdom_in_blk {S : Finset (Fin D.chords.length)}
      (hS : D.toSimpleGraph.IsDominatingSet (S : Set _)) (t : Fin 12) (ht : isLocal t) :
      ∃ s : Fin 12, g s ∈ S ∧ (s = t ∨
        chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[t.val])
          ((chordPathCoupledUnit b R₁ R₂ Rm)[s.val]) = true) := by
    rcases SimpleGraph.isDominatingSet_iff.mp hS (g t) with hmem | ⟨k, hkS, hadj⟩
    · exact ⟨t, Finset.mem_coe.mp hmem, .inl rfl⟩
    · by_cases hk : off ≤ k.val ∧ k.val < off + 12
      · let s : Fin 12 := ⟨k.val - off, by omega⟩
        have hks : k = g s := Fin.ext (by dsimp [g, s]; omega)
        rw [hks] at hkS hadj
        refine ⟨s, Finset.mem_coe.mp hkS, .inr ?_⟩
        change chordsCross D.chords[(g t).val] D.chords[(g s).val] = true at hadj
        rwa [hslice t, hslice s] at hadj
      · change chordsCross D.chords[(g t).val] D.chords[k.val] = true at hadj
        rw [chordsCross_eq_false_of_isolated (hlocal_bd t ht) (hiso k hk)] at hadj
        exact Bool.noConfusion hadj
  have hlenU : (chordPathCoupledUnit b R₁ R₂ Rm).length = 12 := rfl
  have hN1 (s : Fin 12) :
      s = 1 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[1]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.val]'(by omega)) = true →
      s ∈ ({1, 2, 3} : Finset (Fin 12)) := by
    fin_cases s <;> simp [chordPathCoupledUnit, chordsCross_eq_true_iff]
  have hN5 (s : Fin 12) :
      s = 5 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[5]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.val]'(by omega)) = true →
      s ∈ ({4, 5, 6} : Finset (Fin 12)) := by
    fin_cases s <;> first
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; done)
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)
  have hN9 (s : Fin 12) :
      s = 9 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[9]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.val]'(by omega)) = true →
      s ∈ ({7, 9, 10, 11} : Finset (Fin 12)) := by
    fin_cases s <;> first
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; done)
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)
  have hN7 (s : Fin 12) :
      s = 7 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[7]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.val]'(by omega)) = true →
      s ∈ ({6, 7, 8, 9, 10} : Finset (Fin 12)) := by
    fin_cases s <;> first
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; done)
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)
  have hN4 (s : Fin 12) :
      s = 4 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[4]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.val]'(by omega)) = true →
      s ∈ ({2, 4, 5} : Finset (Fin 12)) := by
    fin_cases s <;> first
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; done)
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)
  refine ⟨fun S hS ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · let T : Finset (Fin 12) := Finset.univ.filter fun s ↦ g s ∈ S
    have hTcard : (S ∩ blk).card = T.card := by
      have himg : T.image g = S ∩ blk := by
        ext x; simp only [T, blk, Finset.mem_image, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨s, hs, hx⟩ ↦ ⟨hx ▸ hs, s, hx⟩, fun ⟨hxS, s, hx⟩ ↦ ⟨s, hx.symm ▸ hxS, hx⟩⟩
      rw [← himg, Finset.card_image_of_injective T hginj]
    let A1 : Finset (Fin 12) := T ∩ {1, 2, 3}
    let A5 : Finset (Fin 12) := T ∩ {4, 5, 6}
    let A9 : Finset (Fin 12) := T ∩ {7, 8, 9, 10, 11}
    obtain ⟨s1, hs1S, hs1N⟩ := hdom_in_blk hS 1 (by decide)
    obtain ⟨s5, hs5S, hs5N⟩ := hdom_in_blk hS 5 (by decide)
    obtain ⟨s9, hs9S, hs9N⟩ := hdom_in_blk hS 9 (by decide)
    have h1pos : 1 ≤ A1.card := Finset.one_le_card.mpr
      ⟨s1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1S⟩, hN1 s1 hs1N⟩⟩
    have h5pos : 1 ≤ A5.card := Finset.one_le_card.mpr
      ⟨s5, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs5S⟩, hN5 s5 hs5N⟩⟩
    have h9pos : 1 ≤ A9.card := by
      have hm9 : s9 ∈ ({7, 8, 9, 10, 11} : Finset (Fin 12)) :=
        (by decide : ({7, 9, 10, 11} : Finset (Fin 12)) ⊆ {7, 8, 9, 10, 11}) (hN9 s9 hs9N)
      exact Finset.one_le_card.mpr
        ⟨s9, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs9S⟩, hm9⟩⟩
    have hd15 : Disjoint A1 A5 :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    have hd19 : Disjoint A1 A9 :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    have hd59 : Disjoint A5 A9 :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    have hd15_9 : Disjoint (A1 ∪ A5) A9 := Finset.disjoint_union_left.mpr ⟨hd19, hd59⟩
    have hsub : A1 ∪ A5 ∪ A9 ⊆ T :=
      Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        Finset.inter_subset_left
    have hcardU : (A1 ∪ A5 ∪ A9).card = A1.card + A5.card + A9.card := by
      rw [Finset.card_union_of_disjoint hd15_9, Finset.card_union_of_disjoint hd15]
    have hleT := Finset.card_le_card hsub
    refine ⟨by omega, fun h3 h11S ↦ ?_⟩
    have hc1 : A1.card = 1 := by omega
    have hc5 : A5.card = 1 := by omega
    have hc9 : A9.card = 1 := by omega
    have h11_mem : (11 : Fin 12) ∈ A9 :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11S⟩, by decide⟩
    have hA9_eq : A9 = {11} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h11_mem, fun x hx ↦
        Finset.card_le_one_iff.mp hc9.le hx h11_mem⟩
    have hnot9 : ∀ x ∈ ({7, 8, 9, 10} : Finset (Fin 12)), g x ∉ S := fun x hx hxS ↦ by
      have hx9 : x ∈ A9 := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩,
        (by decide : ({7, 8, 9, 10} : Finset (Fin 12)) ⊆ {7, 8, 9, 10, 11}) hx⟩
      rw [hA9_eq, Finset.mem_singleton] at hx9
      subst hx9; exact absurd hx (by decide)
    obtain ⟨s7, hs7S, hs7N⟩ := hdom_in_blk hS 7 (by decide)
    have hs7_eq : s7 = 6 := by
      have hm7 := hN7 s7 hs7N
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm7
      rcases hm7 with rfl | rfl | rfl | rfl | rfl
      · rfl
      all_goals exact (hnot9 _ (by decide) hs7S).elim
    subst hs7_eq
    have h6_mem : (6 : Fin 12) ∈ A5 :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs7S⟩, by decide⟩
    have hA5_eq : A5 = {6} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h6_mem, fun x hx ↦
        Finset.card_le_one_iff.mp hc5.le hx h6_mem⟩
    have hnot5 : ∀ x ∈ ({4, 5} : Finset (Fin 12)), g x ∉ S := fun x hx hxS ↦ by
      have hx5 : x ∈ A5 := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩,
        (by decide : ({4, 5} : Finset (Fin 12)) ⊆ {4, 5, 6}) hx⟩
      rw [hA5_eq, Finset.mem_singleton] at hx5
      subst hx5; exact absurd hx (by decide)
    obtain ⟨s4, hs4S, hs4N⟩ := hdom_in_blk hS 4 (by decide)
    have hs4_eq : s4 = 2 := by
      have hm4 := hN4 s4 hs4N
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
      rcases hm4 with rfl | rfl | rfl
      · rfl
      all_goals exact (hnot5 _ (by decide) hs4S).elim
    subst hs4_eq
    have h2_mem : (2 : Fin 12) ∈ A1 :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs4S⟩, by decide⟩
    have hA1_eq : A1 = {2} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h2_mem, fun x hx ↦
        Finset.card_le_one_iff.mp hc1.le hx h2_mem⟩
    refine ⟨fun h3S ↦ ?_, hnot9 10 (by decide)⟩
    have h3_mem : (3 : Fin 12) ∈ A1 :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3S⟩, by decide⟩
    rw [hA1_eq] at h3_mem; simp at h3_mem
  · have hadj_of (t s : Fin 12)
        (hc : chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[t.val])
          ((chordPathCoupledUnit b R₁ R₂ Rm)[s.val]) = true) :
        D.toSimpleGraph.Adj (g t) (g s) := by
      change chordsCross D.chords[(g t).val] D.chords[(g s).val] = true
      rwa [hslice t, hslice s]
    fin_cases t
    · exact .inr ⟨g 3, by simp,
        hadj_of 0 3 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 3, by simp,
        hadj_of 1 3 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 3, by simp,
        hadj_of 2 3 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact (ht.1 rfl).elim
    · exact .inr ⟨g 5, by simp,
        hadj_of 4 5 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inl (by simp)
    · exact .inr ⟨g 5, by simp,
        hadj_of 6 5 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inr ⟨g 10, by simp,
        hadj_of 7 10 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 10, by simp,
        hadj_of 8 10 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 10, by simp,
        hadj_of 9 10 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact (ht.2.1 rfl).elim
    · exact (ht.2.2 rfl).elim
  · have hadj_of (t s : Fin 12)
        (hc : chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[t.val])
          ((chordPathCoupledUnit b R₁ R₂ Rm)[s.val]) = true) :
        D.toSimpleGraph.Adj (g t) (g s) := by
      change chordsCross D.chords[(g t).val] D.chords[(g s).val] = true
      rwa [hslice t, hslice s]
    fin_cases t
    · exact .inr ⟨g 2, by simp,
        hadj_of 0 2 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inr ⟨g 2, by simp,
        hadj_of 1 2 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inl (by simp)
    · exact (ht.1 rfl).elim
    · exact .inr ⟨g 2, by simp,
        hadj_of 4 2 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inr ⟨g 6, by simp,
        hadj_of 5 6 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inl (by simp)
    · exact .inr ⟨g 6, by simp,
        hadj_of 7 6 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inr ⟨g 11, by simp,
        hadj_of 8 11 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 11, by simp,
        hadj_of 9 11 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact (ht.2.1 rfl).elim
    · exact (ht.2.2 rfl).elim

/-- Domination lemma for `chordForcedUnit b R` embedded at offset `off`: forces at least `1`
vertex in `[off, off + 3)`, if size `1` then it must be `off + 2`, and `{off + 2}` dominates
`0, 1`. -/
theorem chordForcedUnit_domination {D : ChordDiagram} {b R off : ℕ}
    (hR : b + 10 ≤ R) (hoff : off + 3 ≤ D.chords.length)
    (hslice : ∀ t : Fin 3, D.chords[off + t.val]'(by omega) = (chordForcedUnit b R)[t.val])
    (hiso : ∀ k : Fin D.chords.length, ¬ (off ≤ k.val ∧ k.val < off + 3) →
      (D.chords[k.val]).2 ≤ b ∨ b + 10 ≤ (D.chords[k.val]).1 ∨
        ((D.chords[k.val]).1 ≤ b ∧ b + 10 ≤ (D.chords[k.val]).2)) :
    let g : Fin 3 → Fin D.chords.length := fun t ↦ ⟨off + t.val, by omega⟩
    let blk : Finset (Fin D.chords.length) := Finset.univ.image g
    (∀ S : Finset (Fin D.chords.length),
      D.toSimpleGraph.IsDominatingSet (S : Set _) →
      1 ≤ (S ∩ blk).card ∧ ((S ∩ blk).card = 1 → g 2 ∈ S)) ∧
    D.toSimpleGraph.Adj (g 0) (g 2) ∧ D.toSimpleGraph.Adj (g 1) (g 2) := by
  intro g blk
  have hginj : Function.Injective g := fun a c h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have hdom (S : Finset (Fin D.chords.length)) (hS : D.toSimpleGraph.IsDominatingSet (S : Set _))
      (t : Fin 3) (ht : t = 0 ∨ t = 1) : g t ∈ S ∨ g 2 ∈ S := by
    have hbd : b < (D.chords[(g t).val]).1 ∧ (D.chords[(g t).val]).1 < (D.chords[(g t).val]).2 ∧
        (D.chords[(g t).val]).2 < b + 10 := by
      dsimp [g]; rw [hslice t]; rcases ht with rfl | rfl <;> simp [chordForcedUnit]
    rcases SimpleGraph.isDominatingSet_iff.mp hS (g t) with hmem | ⟨k, hkS, hadj⟩
    · exact .inl (Finset.mem_coe.mp hmem)
    · by_cases hk : off ≤ k.val ∧ k.val < off + 3
      · let s : Fin 3 := ⟨k.val - off, by omega⟩
        have hks : k = g s := Fin.ext (by dsimp [g, s]; omega)
        rw [hks] at hkS hadj
        have hcross : chordsCross ((chordForcedUnit b R)[t.val])
            ((chordForcedUnit b R)[s.val]) = true := by
          change chordsCross D.chords[(g t).val] D.chords[(g s).val] = true at hadj
          rwa [hslice t, hslice s] at hadj
        have hfor : ∀ a c : Fin 3, a = 0 ∨ a = 1 →
            chordsCross ((chordForcedUnit b R)[a.val]) ((chordForcedUnit b R)[c.val]) = true →
            c = 2 := by
          intro a c ha hc
          rcases ha with rfl | rfl <;> fin_cases c <;>
            simp [chordForcedUnit, chordsCross_eq_true_iff] at hc ⊢
        exact .inr (hfor t s ht hcross ▸ Finset.mem_coe.mp hkS)
      · change chordsCross D.chords[(g t).val] D.chords[k.val] = true at hadj
        rw [chordsCross_eq_false_of_isolated hbd (hiso k hk)] at hadj
        exact Bool.noConfusion hadj
  refine ⟨fun S hS ↦ ?_, ?_, ?_⟩
  · have h0 := hdom S hS 0 (.inl rfl)
    have h1 := hdom S hS 1 (.inr rfl)
    have hpos : 1 ≤ (S ∩ blk).card := by
      rcases h0 with h | h
      · exact Finset.one_le_card.mpr ⟨g 0, Finset.mem_inter.mpr ⟨h,
        Finset.mem_image_of_mem g (by simp)⟩⟩
      · exact Finset.one_le_card.mpr ⟨g 2, Finset.mem_inter.mpr ⟨h,
        Finset.mem_image_of_mem g (by simp)⟩⟩
    refine ⟨hpos, fun hc1 ↦ ?_⟩
    by_contra h2
    have hg0 : g 0 ∈ S ∩ blk :=
      Finset.mem_inter.mpr ⟨h0.resolve_right h2, Finset.mem_image_of_mem g (by simp)⟩
    have hg1 : g 1 ∈ S ∩ blk :=
      Finset.mem_inter.mpr ⟨h1.resolve_right h2, Finset.mem_image_of_mem g (by simp)⟩
    have heq := Finset.card_le_one_iff.mp hc1.le hg0 hg1
    exact absurd (hginj heq) (by decide)
  · change chordsCross D.chords[(g 0).val] D.chords[(g 2).val] = true
    rw [hslice 0, hslice 2]; simp [chordForcedUnit, chordsCross_eq_true_iff]; omega
  · change chordsCross D.chords[(g 1).val] D.chords[(g 2).val] = true
    rw [hslice 1, hslice 2]; simp [chordForcedUnit, chordsCross_eq_true_iff]; omega

/-- Domination lemma for `chordChoiceUnit b Rp Rm` embedded at offset `off`: forces at least `1`
vertex in `[off, off + 4)`, excludes containing both `off + 2` and `off + 3` when size is `1`, and
each of `off + 2`, `off + 3` dominates both `off + 0` and `off + 1`. -/
theorem chordChoiceUnit_domination {D : ChordDiagram} {b Rp Rm off : ℕ}
    (hp : b + 30 ≤ Rp) (hm : b + 30 ≤ Rm) (hoff : off + 4 ≤ D.chords.length)
    (hslice : ∀ t : Fin 4, D.chords[off + t.val]'(by omega) = (chordChoiceUnit b Rp Rm)[t.val])
    (hiso : ∀ k : Fin D.chords.length, ¬ (off ≤ k.val ∧ k.val < off + 4) →
      (D.chords[k.val]).2 ≤ b ∨ b + 30 ≤ (D.chords[k.val]).1 ∨
        ((D.chords[k.val]).1 ≤ b ∧ b + 30 ≤ (D.chords[k.val]).2)) :
    let g : Fin 4 → Fin D.chords.length := fun t ↦ ⟨off + t.val, by omega⟩
    let blk : Finset (Fin D.chords.length) := Finset.univ.image g
    (∀ S : Finset (Fin D.chords.length),
      D.toSimpleGraph.IsDominatingSet (S : Set _) →
      1 ≤ (S ∩ blk).card ∧ ((S ∩ blk).card = 1 → g 3 ∈ S → g 2 ∉ S)) ∧
    (D.toSimpleGraph.Adj (g 0) (g 2) ∧ D.toSimpleGraph.Adj (g 1) (g 2)) ∧
    (D.toSimpleGraph.Adj (g 0) (g 3) ∧ D.toSimpleGraph.Adj (g 1) (g 3)) := by
  intro g blk
  have hginj : Function.Injective g := fun a c h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  refine ⟨fun S hS ↦ ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hpos : 1 ≤ (S ∩ blk).card := by
      have hbd : b < (D.chords[(g 0).val]).1 ∧ (D.chords[(g 0).val]).1 < (D.chords[(g 0).val]).2 ∧
          (D.chords[(g 0).val]).2 < b + 30 := by
        change b < (D.chords[off + (0 : Fin 4).val]).1 ∧
          (D.chords[off + (0 : Fin 4).val]).1 < (D.chords[off + (0 : Fin 4).val]).2 ∧
          (D.chords[off + (0 : Fin 4).val]).2 < b + 30
        rw [hslice 0]; simp [chordChoiceUnit]
      rcases SimpleGraph.isDominatingSet_iff.mp hS (g 0) with hmem | ⟨k, hkS, hadj⟩
      · exact Finset.one_le_card.mpr
          ⟨g 0, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hmem, Finset.mem_image_of_mem g (by simp)⟩⟩
      · by_cases hk : off ≤ k.val ∧ k.val < off + 4
        · let s : Fin 4 := ⟨k.val - off, by omega⟩
          have hks : k = g s := Fin.ext (by dsimp [g, s]; omega)
          exact Finset.one_le_card.mpr ⟨k, Finset.mem_inter.mpr
            ⟨Finset.mem_coe.mp hkS, hks ▸ Finset.mem_image_of_mem g (by simp)⟩⟩
        · change chordsCross D.chords[(g 0).val] D.chords[k.val] = true at hadj
          rw [chordsCross_eq_false_of_isolated hbd (hiso k hk)] at hadj
          exact Bool.noConfusion hadj
    refine ⟨hpos, fun hc1 h3 h2 ↦ ?_⟩
    have hm3 : g 3 ∈ S ∩ blk := Finset.mem_inter.mpr ⟨h3, Finset.mem_image_of_mem g (by simp)⟩
    have hm2 : g 2 ∈ S ∩ blk := Finset.mem_inter.mpr ⟨h2, Finset.mem_image_of_mem g (by simp)⟩
    exact absurd (hginj (Finset.card_le_one_iff.mp hc1.le hm3 hm2)) (by decide)
  · change chordsCross D.chords[(g 0).val] D.chords[(g 2).val] = true
    rw [hslice 0, hslice 2]; simp [chordChoiceUnit, chordsCross_eq_true_iff]; omega
  · change chordsCross D.chords[(g 1).val] D.chords[(g 2).val] = true
    rw [hslice 1, hslice 2]; simp [chordChoiceUnit, chordsCross_eq_true_iff]; omega
  · change chordsCross D.chords[(g 0).val] D.chords[(g 3).val] = true
    rw [hslice 0, hslice 3]; simp [chordChoiceUnit, chordsCross_eq_true_iff]; omega
  · change chordsCross D.chords[(g 1).val] D.chords[(g 3).val] = true
    rw [hslice 1, hslice 3]; simp [chordChoiceUnit, chordsCross_eq_true_iff]; omega


private lemma polyTime_addConst_bin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f) (c : ℕ) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + c) :=
  (hf.prodMk (computableInPolyTime_const ea encodeBinaryNat c)).comp computableInPolyTime_add_binNat

private lemma polyTime_pair_bin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f g : α → ℕ} {fs : α → List ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g)
    (hfs : ComputableInPolyTime ea encodeBinaryNatList fs) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ f x :: g x :: fs x) :=
  (hf.prodMk ((hg.prodMk hfs).comp computableInPolyTime_cons_binNatList)).comp
    computableInPolyTime_cons_binNatList

/-- `chordForcedUnit` is computable in polynomial time. -/
theorem computableInPolyTime_chordForcedUnit :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encChordList
      (fun p : ℕ × ℕ ↦ chordForcedUnit p.1 p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  have hb : ComputableInPolyTime enc encodeBinaryNat Prod.fst := computableInPolyTime_fst _ _
  have hR : ComputableInPolyTime enc encodeBinaryNat Prod.snd := computableInPolyTime_snd _ _
  have hnil := computableInPolyTime_const enc encodeBinaryNatList []
  have hflat :=
    polyTime_pair_bin (polyTime_addConst_bin hb 1) (polyTime_addConst_bin hb 7) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 2) (polyTime_addConst_bin hb 6) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 4) hR hnil
  exact computableInPolyTime_of_raw (hflat.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun _ ↦ rfl

/-- `chordChoiceUnit` is computable in polynomial time. -/
theorem computableInPolyTime_chordChoiceUnit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat)
      encChordList
      (fun p : (ℕ × ℕ) × ℕ ↦ chordChoiceUnit p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
  have hb := (computableInPolyTime_fst (encodeProdList encodeBinaryNat encodeBinaryNat)
    encodeBinaryNat).comp (computableInPolyTime_fst _ _)
  have hRp := (computableInPolyTime_fst (encodeProdList encodeBinaryNat encodeBinaryNat)
    encodeBinaryNat).comp (computableInPolyTime_snd _ _)
  have hRm : ComputableInPolyTime enc encodeBinaryNat Prod.snd := computableInPolyTime_snd _ _
  have hnil := computableInPolyTime_const enc encodeBinaryNatList []
  have hflat :=
    polyTime_pair_bin (polyTime_addConst_bin hb 2) (polyTime_addConst_bin hb 22) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 4) (polyTime_addConst_bin hb 20) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 10) hRp <|
    polyTime_pair_bin (polyTime_addConst_bin hb 14) hRm hnil
  exact computableInPolyTime_of_raw (hflat.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun _ ↦ rfl

/-- `chordPathCoupledUnit` is computable in polynomial time. -/
theorem computableInPolyTime_chordPathCoupledUnit :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat)
        encodeBinaryNat)
      encChordList
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ chordPathCoupledUnit p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let enc1 := encodeProdList encodeBinaryNat encodeBinaryNat
  let enc2 := encodeProdList enc1 encodeBinaryNat
  let enc := encodeProdList enc2 encodeBinaryNat
  have hb := ((computableInPolyTime_fst enc2 encodeBinaryNat).comp
    (computableInPolyTime_fst enc1 encodeBinaryNat)).comp (computableInPolyTime_fst _ _)
  have hR1 := ((computableInPolyTime_fst enc2 encodeBinaryNat).comp
    (computableInPolyTime_fst enc1 encodeBinaryNat)).comp (computableInPolyTime_snd _ _)
  have hR2 := (computableInPolyTime_fst enc2 encodeBinaryNat).comp
    (computableInPolyTime_snd enc1 encodeBinaryNat)
  have hRm : ComputableInPolyTime enc encodeBinaryNat Prod.snd := computableInPolyTime_snd enc2 _
  have hnil := computableInPolyTime_const enc encodeBinaryNatList []
  have hflat :=
    polyTime_pair_bin (polyTime_addConst_bin hb 2) (polyTime_addConst_bin hb 26) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 4) (polyTime_addConst_bin hb 24) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 12) (polyTime_addConst_bin hb 30) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 16) hR1 <|
    polyTime_pair_bin (polyTime_addConst_bin hb 28) (polyTime_addConst_bin hb 36) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 34) (polyTime_addConst_bin hb 42) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 40) (polyTime_addConst_bin hb 48) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 46) (polyTime_addConst_bin hb 58) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 50) (polyTime_addConst_bin hb 74) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 52) (polyTime_addConst_bin hb 72) <|
    polyTime_pair_bin (polyTime_addConst_bin hb 56) hR2 <|
    polyTime_pair_bin (polyTime_addConst_bin hb 66) hRm hnil
  exact computableInPolyTime_of_raw (hflat.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun _ ↦ rfl

end PaperLib.Computability
