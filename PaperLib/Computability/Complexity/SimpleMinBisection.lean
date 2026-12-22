module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Computability.Complexity.MinBisection

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Minimum Bisection (`MinBisection`) and 3-Regular Minimum Bisection (`ThreeMinBisection`)

This module exposes the decision problems `MinBisection` (minimum balanced bisection on finite
simple undirected graphs) and `ThreeMinBisection` (minimum bisection restricted to 3-regular
simple graphs), proves `ThreeMinBisection ∈ NP`, and proves that `MinBisection` is unconditionally
`NP`-complete under standard Lean axioms, building on
`PaperLib.Computability.Complexity.MinBisection`.

## Main definitions

* `PaperLib.Complexity.MinBisectionInstance`: finite simple graph and cut-size bound `(G, bound)`.
* `PaperLib.Complexity.MinBisection`: minimum balanced bisection on finite simple graphs.
* `PaperLib.Complexity.ThreeMinBisection`: minimum bisection restricted to 3-regular simple graphs.

## Main results

* `PaperLib.Complexity.MinBisection.card_subtype_eq_distinctVertices`: cardinality of the vertex
  subtype of a list of vertices equals the length of its deduplication.
* `PaperLib.Complexity.MinBisection.threeMinBisection_mem_NP`:
  `InNP encodeMinBisection ThreeMinBisection`.
* `PaperLib.Complexity.MinBisection_npComplete`:
  `IsNPComplete encodeMinBisection MinBisection`.

## References

* M. R. Garey, D. S. Johnson, and L. Stockmeyer, *Some simplified NP-complete graph problems*,
  Theoret. Comput. Sci. **1** (1976), 237–267.
-/

public section

namespace PaperLib.Complexity

open _root_.Computability PaperLib.Computability

/-- An instance of minimum bisection: a finite simple graph and a cut-size upper bound. -/
abbrev MinBisectionInstance : Type := PaperLib.Computability.MinBisectionInstance

/-- **Minimum Bisection** on finite simple undirected graphs: there is a subset `S` of half the
vertices with cut capacity at most `x.2`. -/
@[expose]
def MinBisection : Set MinBisectionInstance :=
  minBisectionLanguage

/-- **3-Min-Bisection**: `MinBisection` restricted to 3-regular finite simple graphs (every vertex
has degree `3`). -/
@[expose]
def ThreeMinBisection : Set MinBisectionInstance :=
  {x | (∀ v : Fin x.1.1, let _ := Classical.decRel x.1.2.Adj; x.1.2.degree v = 3) ∧
    x ∈ MinBisection}

namespace MinBisection

/-- The cardinality of `{v // v ∈ vs}` equals the length of the deduplicated vertex list `vs.dedup`.
-/
theorem card_subtype_eq_distinctVertices {V : Type*} [DecidableEq V] (vs : List V) :
    Fintype.card {v // v ∈ vs} = vs.dedup.length := by
  classical
  have h1 : Fintype.card {v // v ∈ vs} = vs.toFinset.card :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm)).trans
      (Fintype.card_coe vs.toFinset)
  rw [h1, ← List.toFinset_card_of_nodup (List.nodup_dedup vs)]
  congr 1
  ext x
  simp

private lemma getD_encodeFinGraph_eq (G : _root_.SimpleGraph.FinGraph)
    (u v : Fin G.1) :
    (_root_.SimpleGraph.encodeFinGraph G).getD (u.val * G.1 + v.val) false =
      (let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v)) := by
  have hlen : ∀ a : Fin G.1,
      ((List.finRange G.1).map fun b ↦
        let _ := Classical.decRel G.2.Adj; decide (G.2.Adj a b)).length = G.1 :=
    fun _ ↦ by simp
  have hget : ∀ (L : List (Fin G.1)) (f : Fin G.1 → List Bool) (m : ℕ),
      (∀ x ∈ L, (f x).length = m) → ∀ (i j : ℕ) (hi : i < L.length) (hj : j < m),
      (L.flatMap f)[i * m + j]? = (f (L[i]'hi))[j]? := by
    intro L f m hf
    induction L with
    | nil => intro i _ hi; cases hi
    | cons x xs ih =>
      intro i j hi hj
      cases i with
      | zero =>
        simp only [Nat.zero_mul, zero_add, List.flatMap_cons]
        rw [List.getElem?_append_left (by rw [hf x List.mem_cons_self]; exact hj)]
        rfl
      | succ i =>
        simp only [List.flatMap_cons]
        have hx : (f x).length = m := hf x List.mem_cons_self
        have hidx : (i + 1) * m + j = m + (i * m + j) := by ring
        rw [hidx, List.getElem?_append_right (by omega), hx, Nat.add_sub_cancel_left]
        exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)) i j
          (Nat.lt_of_succ_lt_succ hi) hj
  rw [List.getD_eq_getElem?_getD, _root_.SimpleGraph.encodeFinGraph_def]
  have hfin : (List.finRange G.1).length = G.1 := List.length_finRange
  have hres := hget (List.finRange G.1)
    (fun a ↦ (List.finRange G.1).map fun b ↦
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj a b))
    G.1 (fun a _ ↦ hlen a) u.val v.val (by simp [hfin]) v.isLt
  rw [hres]
  simp [v.isLt]

private noncomputable def isThreeRegularBool (I : MinBisectionInstance) : Bool :=
  (List.range I.1.1).all fun u ↦
    decide (((List.range I.1.1).filter fun v ↦
      (_root_.SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false).length = 3)

private lemma isThreeRegularBool_eq_true_iff (I : MinBisectionInstance) :
    isThreeRegularBool I = true ↔
      ∀ v : Fin I.1.1, let _ := Classical.decRel I.1.2.Adj; I.1.2.degree v = 3 := by
  classical
  simp only [isThreeRegularBool, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  have hcount : ∀ u : Fin I.1.1,
      ((List.range I.1.1).filter fun v ↦
        (_root_.SimpleGraph.encodeFinGraph I.1).getD (u.val * I.1.1 + v) false).length =
        I.1.2.degree u := by
    intro u
    rw [_root_.SimpleGraph.degree]
    have hnd : ((List.range I.1.1).filter fun v ↦
        (_root_.SimpleGraph.encodeFinGraph I.1).getD (u.val * I.1.1 + v) false).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun v hv ↦ (⟨v, (List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp hv)).1)⟩ : Fin I.1.1)) ?_ ?_ ?_
    · intro v hv
      have hv' := List.mem_filter.mp (List.mem_toFinset.mp hv)
      have hvlt : v < I.1.1 := List.mem_range.mp hv'.1
      have hadj := hv'.2
      rw [getD_encodeFinGraph_eq I.1 u ⟨v, hvlt⟩] at hadj
      simp only [decide_eq_true_eq] at hadj
      exact (_root_.SimpleGraph.mem_neighborFinset I.1.2 u ⟨v, hvlt⟩).mpr hadj
    · intro v₁ _ v₂ _ h
      exact congrArg Fin.val h
    · intro w hw
      refine ⟨w.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr w.isLt, ?_⟩),
        rfl⟩
      rw [getD_encodeFinGraph_eq I.1 u w]
      simp only [decide_eq_true_eq]
      exact (_root_.SimpleGraph.mem_neighborFinset I.1.2 u w).mp hw
  constructor
  · intro h u
    have := h u.val u.isLt
    rwa [hcount u] at this
  · intro h u hu
    rw [hcount ⟨u, hu⟩]
    exact h ⟨u, hu⟩

private theorem computableInPolyTime_isThreeRegularBool :
    ComputableInPolyTime encodeMinBisection encodeBool isThreeRegularBool := by
  let e1 := encodeProdList encodeMinBisection unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  have hbits0 : ComputableInPolyTime _root_.SimpleGraph.encodeFinGraph
      (id : List Bool → List Bool) _root_.SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 := computableInPolyTime_numVertices_minBisection
  have hgbits0 := computableInPolyTime_graph_minBisection.comp hbits0
  have hn1 : ComputableInPolyTime e1 unaryUnit (fun p : MinBisectionInstance × ℕ ↦ p.1.1.1) :=
    (computableInPolyTime_fst encodeMinBisection unaryUnit).comp hn0
  have hn2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (MinBisectionInstance × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (computableInPolyTime_fst e1 unaryUnit).comp hn1
  have hu2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (MinBisectionInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst e1 unaryUnit).comp
      (computableInPolyTime_snd encodeMinBisection unaryUnit)
  have hv2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (MinBisectionInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd e1 unaryUnit
  have hgbits2 : ComputableInPolyTime e2 (id : List Bool → List Bool)
      (fun q : (MinBisectionInstance × ℕ) × ℕ ↦ _root_.SimpleGraph.encodeFinGraph q.1.1.1) :=
    ((computableInPolyTime_fst e1 unaryUnit).comp
      (computableInPolyTime_fst encodeMinBisection unaryUnit)).comp hgbits0
  have hadj2 : ComputableInPolyTime e2 encodeBool
      (fun q : (MinBisectionInstance × ℕ) × ℕ ↦
        (_root_.SimpleGraph.encodeFinGraph q.1.1.1).getD (q.1.2 * q.1.1.1.1 + q.2) false) :=
    polyTime_list_getD hgbits2 (polyTime_add (polyTime_mul hu2 hn2) hv2)
  have hdeg1 := ComputableInPolyTime.count_lt hn1 hadj2
  have hdegEq := polyTime_eq hdeg1 (computableInPolyTime_const e1 unaryUnit 3)
  exact ComputableInPolyTime.forall_lt hn0 hdegEq

/-- `ThreeMinBisection` belongs to `NP` (`InNP encodeMinBisection`). -/
theorem threeMinBisection_mem_NP : InNP encodeMinBisection ThreeMinBisection := by
  rcases inNP_iff.mp minBisectionLanguage_inNP with ⟨q, V, hV, hViff⟩
  refine inNP_iff.mpr ⟨q, fun p ↦ isThreeRegularBool p.1 && V p, ?_, fun x ↦ ?_⟩
  · exact ((computableInPolyTime_fst encodeMinBisection
      (id : List Bool → List Bool)).comp computableInPolyTime_isThreeRegularBool).and hV
  · simp only [ThreeMinBisection, Set.mem_ofPred_eq, MinBisection, hViff x,
      Bool.and_eq_true, isThreeRegularBool_eq_true_iff]
    exact ⟨fun ⟨hreg, w, hw, hVw⟩ ↦ ⟨w, hw, hreg, hVw⟩,
      fun ⟨w, hw, hreg, hVw⟩ ↦ ⟨hreg, w, hw, hVw⟩⟩

end MinBisection

/-- **Minimum Bisection is unconditionally `NP`-complete** (Garey–Johnson–Stockmeyer 1976). -/
theorem MinBisection_npComplete : IsNPComplete encodeMinBisection MinBisection :=
  minBisectionLanguage_isNPComplete

end PaperLib.Complexity
