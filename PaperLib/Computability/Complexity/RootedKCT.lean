module

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.ExactThreeCover.Defs
import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Rooted $k$-Cardinality Tree (KCT): Carrier, Extractors, and Unconditional $\mathrm{NP}$-Hardness

Formalizes the canonical Rooted $k$-Cardinality Tree (KCT) decision problem
(`Computability.RootedKCTInstance`, `Computability.ValidKCTEdge`,
`Computability.rootedKCTLanguage`) under prefix-free binary natural-number list encoding
(`Computability.rootedKCTFlatList`, `Computability.encodeRootedKCT`), establishes deterministic
polynomial-time field extractors via `PaperLib.Computability.Complexity.BinaryNat`, exhibits
concrete non-vacuity yes- and no-witnesses, and constructs Karp's polynomial-time many-one
reduction (`Computability.exactThreeCoverToRootedKCT`) from Exact Cover by 3-Sets (X3C,
`Computability.exactThreeCoverLanguage`) to establish unconditional $\mathrm{NP}$-hardness
(`Computability.isNPHard_rootedKCT`) under standard Lean axioms.

## Main declarations

- **Carrier, encoding, language, & witnesses**: `Computability.RootedKCTInstance`,
  `Computability.ValidKCTEdge`, `Computability.validKCTEdge_def`,
  `Computability.validKCTEdge_iff`,
  `Computability.rootedKCTLanguage`, `Computability.rootedKCTLanguage_def`,
  `Computability.mem_rootedKCTLanguage_iff`, `Computability.rootedKCTFlatList`,
  `Computability.rootedKCTFlatList_def`, `Computability.length_rootedKCTFlatList`,
  `Computability.rootedKCTFlatList_injective`, `Computability.encodeRootedKCT`,
  `Computability.encodeRootedKCT_def`, `Computability.encodeRootedKCT_injective`,
  `Computability.yesWitnessRootedKCT`, `Computability.noWitnessRootedKCT`,
  `Computability.yesWitnessRootedKCT_mem`, `Computability.noWitnessRootedKCT_not_mem`,
  `Computability.exists_mem_and_not_mem_rootedKCTLanguage`.
- **Polynomial-time field extractors**:
  `Computability.computableInPolyTime_rootedKCTFlatList`,
  `Computability.computableInPolyTime_numNodes_rootedKCT`,
  `Computability.computableInPolyTime_cardK_rootedKCT`,
  `Computability.computableInPolyTime_maxWeight_rootedKCT`,
  `Computability.computableInPolyTime_numWeights_rootedKCT`,
  `Computability.computableInPolyTime_numEdges_rootedKCT`,
  `Computability.computableInPolyTime_weights_rootedKCT`,
  `Computability.computableInPolyTime_sum_weights_rootedKCT`,
  `Computability.computableInPolyTime_edgeFst_rootedKCT`,
  `Computability.computableInPolyTime_edgeSnd_rootedKCT`.
- **Karp reduction & unconditional $\mathrm{NP}$-hardness**:
  `Computability.exactThreeCoverToRootedKCT`, `Computability.exactThreeCoverToRootedKCT_def`,
  `Computability.exactThreeCoverToRootedKCT_mem_iff`,
  `Computability.computableInPolyTime_exactThreeCoverToRootedKCT`,
  `Computability.polyTimeManyOneReducible_exactThreeCover_rootedKCT`,
  `Computability.isNPHard_rootedKCT`.
-/

public section

namespace Computability

/-! ### Section 1: Carrier, Binary Encoding, Language, and Non-Vacuity Witnesses -/

/-- Canonical instance of the Rooted $k$-Cardinality Tree (KCT) decision problem: a directed graph
on `numNodes` vertices (with root `0`), directed `edges`, vertex `weights`, target edge count
`cardK`, and total vertex-weight budget `maxWeight`. -/
@[ext]
structure RootedKCTInstance where
  /-- Number of vertices in the underlying graph (root is vertex `0` when `1 ≤ numNodes`). -/
  numNodes : ℕ
  /-- Directed edge list `(u, v)` over natural-number vertex indices. -/
  edges : List (ℕ × ℕ)
  /-- List of non-negative vertex weights indexed by `0, ..., numNodes - 1`. -/
  weights : List ℕ
  /-- Required number of edges `k` in the rooted subtree. -/
  cardK : ℕ
  /-- Maximum allowed total weight of the non-root vertices in the subtree. -/
  maxWeight : ℕ
  deriving DecidableEq

/-- Directed edge validity for a Rooted KCT instance `R`: non-self-loop, target is not the root
`0`, and `(e.1.1, e.2.1)` belongs to `R.edges`. -/
def ValidKCTEdge (R : RootedKCTInstance) (e : Fin R.numNodes × Fin R.numNodes) : Prop :=
  e.1 ≠ e.2 ∧ e.2.val ≠ 0 ∧ (e.1.val, e.2.val) ∈ R.edges

/-- Definitional unfolding of `Computability.ValidKCTEdge`. -/
lemma validKCTEdge_def (R : RootedKCTInstance) (e : Fin R.numNodes × Fin R.numNodes) :
    ValidKCTEdge R e = (e.1 ≠ e.2 ∧ e.2.val ≠ 0 ∧ (e.1.val, e.2.val) ∈ R.edges) := by rfl

/-- Membership characterization for `Computability.ValidKCTEdge`. -/
@[simp, grind =]
lemma validKCTEdge_iff {R : RootedKCTInstance} {e : Fin R.numNodes × Fin R.numNodes} :
    ValidKCTEdge R e ↔ e.1 ≠ e.2 ∧ e.2.val ≠ 0 ∧ (e.1.val, e.2.val) ∈ R.edges := Iff.rfl

/-- Canonical decision language for the Rooted $k$-Cardinality Tree (KCT) problem: instances with
`1 ≤ R.numNodes`, `R.weights.length = R.numNodes`, and a rooted `R.cardK`-edge out-arborescence
`T` from vertex `0` (certified by a depth function and in-degree `≤ 1`) whose non-root target
vertices have total weight at most `R.maxWeight`. -/
def rootedKCTLanguage : Set RootedKCTInstance :=
  {R | ∃ (hN : 1 ≤ R.numNodes), R.weights.length = R.numNodes ∧
    ∃ (T : Finset (Fin R.numNodes × Fin R.numNodes)) (depth : Fin R.numNodes → ℕ),
      T.card = R.cardK ∧
      (∀ e ∈ T, ValidKCTEdge R e) ∧
      depth ⟨0, hN⟩ = 0 ∧
      (∀ e ∈ T, depth e.1 + 1 = depth e.2) ∧
      (∀ e ∈ T, e.1.val = 0 ∨ ∃ e' ∈ T, e'.2 = e.1) ∧
      (∀ v : Fin R.numNodes, v.val ≠ 0 → (T.filter (fun e ↦ e.2 = v)).card ≤ 1) ∧
      (∑ v ∈ T.image Prod.snd, R.weights.getD v.val 0) ≤ R.maxWeight}

/-- Definitional unfolding of `Computability.rootedKCTLanguage`. -/
lemma rootedKCTLanguage_def :
    rootedKCTLanguage =
      {R : RootedKCTInstance | ∃ (hN : 1 ≤ R.numNodes), R.weights.length = R.numNodes ∧
        ∃ (T : Finset (Fin R.numNodes × Fin R.numNodes)) (depth : Fin R.numNodes → ℕ),
          T.card = R.cardK ∧
          (∀ e ∈ T, ValidKCTEdge R e) ∧
          depth ⟨0, hN⟩ = 0 ∧
          (∀ e ∈ T, depth e.1 + 1 = depth e.2) ∧
          (∀ e ∈ T, e.1.val = 0 ∨ ∃ e' ∈ T, e'.2 = e.1) ∧
          (∀ v : Fin R.numNodes, v.val ≠ 0 → (T.filter (fun e ↦ e.2 = v)).card ≤ 1) ∧
          (∑ v ∈ T.image Prod.snd, R.weights.getD v.val 0) ≤ R.maxWeight} := by rfl

/-- Membership characterization for `Computability.rootedKCTLanguage`. -/
@[simp, grind =]
lemma mem_rootedKCTLanguage_iff (R : RootedKCTInstance) :
    R ∈ rootedKCTLanguage ↔
      ∃ (hN : 1 ≤ R.numNodes), R.weights.length = R.numNodes ∧
        ∃ (T : Finset (Fin R.numNodes × Fin R.numNodes)) (depth : Fin R.numNodes → ℕ),
          T.card = R.cardK ∧
          (∀ e ∈ T, ValidKCTEdge R e) ∧
          depth ⟨0, hN⟩ = 0 ∧
          (∀ e ∈ T, depth e.1 + 1 = depth e.2) ∧
          (∀ e ∈ T, e.1.val = 0 ∨ ∃ e' ∈ T, e'.2 = e.1) ∧
          (∀ v : Fin R.numNodes, v.val ≠ 0 → (T.filter (fun e ↦ e.2 = v)).card ≤ 1) ∧
          (∑ v ∈ T.image Prod.snd, R.weights.getD v.val 0) ≤ R.maxWeight := Iff.rfl

/-- Canonical flattened natural-number list encoding `[numNodes, cardK, maxWeight, weights.length,
edges.length]` followed by `weights` and the interleaved edge endpoints of `R`. -/
def rootedKCTFlatList (R : RootedKCTInstance) : List ℕ :=
  [R.numNodes, R.cardK, R.maxWeight, R.weights.length, R.edges.length] ++
    R.weights ++ R.edges.flatMap (fun e ↦ [e.1, e.2])

/-- Definitional unfolding of `Computability.rootedKCTFlatList`. -/
lemma rootedKCTFlatList_def (R : RootedKCTInstance) :
    rootedKCTFlatList R =
      [R.numNodes, R.cardK, R.maxWeight, R.weights.length, R.edges.length] ++
        R.weights ++ R.edges.flatMap (fun e ↦ [e.1, e.2]) := by rfl

/-- Length of `rootedKCTFlatList R` is `5 + R.weights.length + 2 * R.edges.length`. -/
@[simp, grind =]
lemma length_rootedKCTFlatList (R : RootedKCTInstance) :
    (rootedKCTFlatList R).length = 5 + R.weights.length + 2 * R.edges.length := by
  rw [rootedKCTFlatList_def, List.length_append, List.length_append,
    PaperLib.Computability.length_flatMap_const (m := 2) (fun _ ↦ rfl), mul_comm]
  rfl

/-- Reading index `0` of `rootedKCTFlatList R` returns `R.numNodes`. -/
@[grind =]
lemma rootedKCTFlatList_getD_zero (R : RootedKCTInstance) :
    (rootedKCTFlatList R).getD 0 0 = R.numNodes := by rfl

/-- Reading index `1` of `rootedKCTFlatList R` returns `R.cardK`. -/
@[grind =]
lemma rootedKCTFlatList_getD_one (R : RootedKCTInstance) :
    (rootedKCTFlatList R).getD 1 0 = R.cardK := by rfl

/-- Reading index `2` of `rootedKCTFlatList R` returns `R.maxWeight`. -/
@[grind =]
lemma rootedKCTFlatList_getD_two (R : RootedKCTInstance) :
    (rootedKCTFlatList R).getD 2 0 = R.maxWeight := by rfl

/-- Reading index `3` of `rootedKCTFlatList R` returns `R.weights.length`. -/
@[grind =]
lemma rootedKCTFlatList_getD_three (R : RootedKCTInstance) :
    (rootedKCTFlatList R).getD 3 0 = R.weights.length := by rfl

/-- Reading index `4` of `rootedKCTFlatList R` returns `R.edges.length`. -/
@[grind =]
lemma rootedKCTFlatList_getD_four (R : RootedKCTInstance) :
    (rootedKCTFlatList R).getD 4 0 = R.edges.length := by rfl

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {k : ℕ}
    (hk : k < l₁.length) : (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) (k : ℕ) :
    (l₁ ++ l₂).getD (l₁.length + k) d = l₂.getD k d := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.getD_cons_succ, ih]

private lemma flatMap_pair_getD_even (edges : List (ℕ × ℕ)) (j : ℕ) :
    (edges.flatMap (fun e ↦ [e.1, e.2])).getD (2 * j) 0 = (edges.map Prod.fst).getD j 0 := by
  induction edges generalizing j with
  | nil => simp
  | cons e es ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
        show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
        List.map_cons, List.getD_cons_succ, ih j']

private lemma flatMap_pair_getD_odd (edges : List (ℕ × ℕ)) (j : ℕ) :
    (edges.flatMap (fun e ↦ [e.1, e.2])).getD (2 * j + 1) 0 =
      (edges.map Prod.snd).getD j 0 := by
  induction edges generalizing j with
  | nil => simp
  | cons e es ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
        show 2 * (j' + 1) + 1 = (2 * j' + 2) + 1 by omega, List.getD_cons_succ,
        List.getD_cons_succ, List.map_cons, List.getD_cons_succ, ih j']

/-- Reading index `5 + j` (`j < R.weights.length`) of `rootedKCTFlatList R` recovers the `j`-th
vertex weight. -/
@[grind =]
lemma rootedKCTFlatList_getD_weight (R : RootedKCTInstance) {j : ℕ} (hj : j < R.weights.length) :
    (rootedKCTFlatList R).getD (5 + j) 0 = R.weights.getD j 0 := by
  rw [rootedKCTFlatList_def, List.append_assoc,
    show 5 + j = [R.numNodes, R.cardK, R.maxWeight, R.weights.length, R.edges.length].length + j
      from rfl,
    list_getD_append_right, list_getD_append_left _ _ _ hj]

/-- Reading index `5 + R.weights.length + 2 * j` of `rootedKCTFlatList R` recovers the source
endpoint of the `j`-th edge. -/
@[grind =]
lemma rootedKCTFlatList_getD_edgeFst (R : RootedKCTInstance) (j : ℕ) :
    (rootedKCTFlatList R).getD (5 + R.weights.length + 2 * j) 0 =
      (R.edges.map Prod.fst).getD j 0 := by
  rw [rootedKCTFlatList_def,
    show 5 + R.weights.length + 2 * j =
      ([R.numNodes, R.cardK, R.maxWeight, R.weights.length, R.edges.length] ++ R.weights).length +
        2 * j by simp; omega,
    list_getD_append_right, flatMap_pair_getD_even]

/-- Reading index `5 + R.weights.length + 2 * j + 1` of `rootedKCTFlatList R` recovers the target
endpoint of the `j`-th edge. -/
@[grind =]
lemma rootedKCTFlatList_getD_edgeSnd (R : RootedKCTInstance) (j : ℕ) :
    (rootedKCTFlatList R).getD (5 + R.weights.length + 2 * j + 1) 0 =
      (R.edges.map Prod.snd).getD j 0 := by
  rw [rootedKCTFlatList_def,
    show 5 + R.weights.length + 2 * j + 1 =
      ([R.numNodes, R.cardK, R.maxWeight, R.weights.length, R.edges.length] ++ R.weights).length +
        (2 * j + 1) by simp; omega,
    list_getD_append_right, flatMap_pair_getD_odd]

/-- `rootedKCTFlatList` is injective on `RootedKCTInstance`. -/
theorem rootedKCTFlatList_injective : Function.Injective rootedKCTFlatList := by
  intro R₁ R₂ heq
  have hn : R₁.numNodes = R₂.numNodes := by
    simpa only [rootedKCTFlatList_getD_zero] using congrArg (fun l ↦ l.getD 0 0) heq
  have hk : R₁.cardK = R₂.cardK := by
    simpa only [rootedKCTFlatList_getD_one] using congrArg (fun l ↦ l.getD 1 0) heq
  have hm : R₁.maxWeight = R₂.maxWeight := by
    simpa only [rootedKCTFlatList_getD_two] using congrArg (fun l ↦ l.getD 2 0) heq
  have hwlen : R₁.weights.length = R₂.weights.length := by
    simpa only [rootedKCTFlatList_getD_three] using congrArg (fun l ↦ l.getD 3 0) heq
  have helen : R₁.edges.length = R₂.edges.length := by
    simpa only [rootedKCTFlatList_getD_four] using congrArg (fun l ↦ l.getD 4 0) heq
  have hw : R₁.weights = R₂.weights := by
    refine List.ext_getElem hwlen fun j hj₁ hj₂ ↦ ?_
    have hg := congrArg (fun l : List ℕ ↦ l.getD (5 + j) 0) heq
    rw [rootedKCTFlatList_getD_weight R₁ hj₁, rootedKCTFlatList_getD_weight R₂ hj₂] at hg
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁,
      List.getElem?_eq_getElem hj₂] using hg
  have he : R₁.edges = R₂.edges := by
    refine List.ext_getElem helen fun j hj₁ hj₂ ↦ ?_
    have h1 : (R₁.edges[j]'hj₁).1 = (R₂.edges[j]'hj₂).1 := by
      have hg := congrArg (fun l : List ℕ ↦ l.getD (5 + R₁.weights.length + 2 * j) 0) heq
      rw [rootedKCTFlatList_getD_edgeFst R₁ j, hwlen,
        rootedKCTFlatList_getD_edgeFst R₂ j] at hg
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] using hg
    have h2 : (R₁.edges[j]'hj₁).2 = (R₂.edges[j]'hj₂).2 := by
      have hg := congrArg (fun l : List ℕ ↦ l.getD (5 + R₁.weights.length + 2 * j + 1) 0) heq
      rw [rootedKCTFlatList_getD_edgeSnd R₁ j, hwlen,
        rootedKCTFlatList_getD_edgeSnd R₂ j] at hg
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] using hg
    exact Prod.ext h1 h2
  exact RootedKCTInstance.ext hn he hw hk hm

/-- Canonical prefix-free LSB-first binary encoding of `R : RootedKCTInstance`. -/
def encodeRootedKCT (R : RootedKCTInstance) : List Bool :=
  encodeBinaryNatList (rootedKCTFlatList R)

/-- Definitional unfolding of `Computability.encodeRootedKCT`. -/
lemma encodeRootedKCT_def (R : RootedKCTInstance) :
    encodeRootedKCT R = encodeBinaryNatList (rootedKCTFlatList R) := by rfl

/-- `encodeRootedKCT` is injective on `RootedKCTInstance`. -/
theorem encodeRootedKCT_injective : Function.Injective encodeRootedKCT :=
  fun _ _ h ↦ rootedKCTFlatList_injective (encodeBinaryNatList_injective h)

/-- Concrete positive witness for `rootedKCTLanguage`: a 3-vertex instance with edges
`[(0, 1), (0, 2), (1, 2)]`, weights `[0, 2, 3]`, `cardK := 2`, and `maxWeight := 5`. -/
def yesWitnessRootedKCT : RootedKCTInstance :=
  { numNodes := 3
    edges := [(0, 1), (0, 2), (1, 2)]
    weights := [0, 2, 3]
    cardK := 2
    maxWeight := 5 }

/-- Definitional unfolding of `Computability.yesWitnessRootedKCT`. -/
lemma yesWitnessRootedKCT_def :
    yesWitnessRootedKCT =
      { numNodes := 3
        edges := [(0, 1), (0, 2), (1, 2)]
        weights := [0, 2, 3]
        cardK := 2
        maxWeight := 5 } := by rfl

/-- Concrete negative witness for `rootedKCTLanguage`: a 3-vertex instance with edges
`[(0, 1), (1, 2)]`, weights `[0, 3, 4]`, `cardK := 2`, and `maxWeight := 6`. -/
def noWitnessRootedKCT : RootedKCTInstance :=
  { numNodes := 3
    edges := [(0, 1), (1, 2)]
    weights := [0, 3, 4]
    cardK := 2
    maxWeight := 6 }

/-- Definitional unfolding of `Computability.noWitnessRootedKCT`. -/
lemma noWitnessRootedKCT_def :
    noWitnessRootedKCT =
      { numNodes := 3
        edges := [(0, 1), (1, 2)]
        weights := [0, 3, 4]
        cardK := 2
        maxWeight := 6 } := by rfl

/-- `yesWitnessRootedKCT` belongs to `rootedKCTLanguage`. -/
theorem yesWitnessRootedKCT_mem : yesWitnessRootedKCT ∈ rootedKCTLanguage := by
  rw [yesWitnessRootedKCT_def, mem_rootedKCTLanguage_iff]
  let e01 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let e02 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨2, by decide⟩)
  let T : Finset (Fin 3 × Fin 3) := {e01, e02}
  let depth : Fin 3 → ℕ := fun v ↦ if v.val = 0 then 0 else 1
  refine ⟨by decide, rfl, T, depth, by decide, ?_, rfl, ?_, ?_, ?_, by decide⟩
  · intro e he
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [validKCTEdge_iff, e01, e02]
  · intro e he
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  · intro e he
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact Or.inl rfl
  · intro v _
    fin_cases v <;> decide

/-- `noWitnessRootedKCT` does not belong to `rootedKCTLanguage`. -/
theorem noWitnessRootedKCT_not_mem : noWitnessRootedKCT ∉ rootedKCTLanguage := by
  rw [noWitnessRootedKCT_def, mem_rootedKCTLanguage_iff]
  rintro ⟨_, _, T, _, hcard, hvalid, _, _, _, _, hwt⟩
  let e01 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let e12 : Fin 3 × Fin 3 := (⟨1, by decide⟩, ⟨2, by decide⟩)
  have hsub : T ⊆ ({e01, e12} : Finset (Fin 3 × Fin 3)) := by
    intro e he
    have hv := (validKCTEdge_iff.mp (hvalid e he)).2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · exact Or.inr (Prod.ext (Fin.ext h1) (Fin.ext h2))
  have heq : T = ({e01, e12} : Finset (Fin 3 × Fin 3)) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
  rw [heq] at hwt
  exact absurd hwt (by decide)

/-- Non-vacuity: `rootedKCTLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_rootedKCTLanguage :
    ∃ R₁ R₂ : RootedKCTInstance, R₁ ∈ rootedKCTLanguage ∧ R₂ ∉ rootedKCTLanguage :=
  ⟨yesWitnessRootedKCT, noWitnessRootedKCT, yesWitnessRootedKCT_mem, noWitnessRootedKCT_not_mem⟩

/-! ### Section 2: Polynomial-Time Field Extractors -/

open PaperLib.Computability PaperLib.Computability.PolyCombinators

/-- Reinterpreting an encoded `RootedKCTInstance` as its underlying `rootedKCTFlatList` under
`encodeBinaryNatList` is computable in polynomial time. -/
theorem computableInPolyTime_rootedKCTFlatList :
    ComputableInPolyTime encodeRootedKCT encodeBinaryNatList rootedKCTFlatList :=
  computableInPolyTime_reencode_along (computableInPolyTime_id encodeBinaryNatList)
    rootedKCTFlatList (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem rootedKCT_hdr (k : ℕ) :
    ComputableInPolyTime encodeRootedKCT encodeBinaryNat
      (fun R : RootedKCTInstance ↦ (rootedKCTFlatList R).getD k 0) :=
  (computableInPolyTime_rootedKCTFlatList.prodMk (pconst k)).comp
    computableInPolyTime_getD_binNatList

/-- Extracting `R.numNodes` in binary (`encodeBinaryNat`) from `encodeRootedKCT R` is computable
in polynomial time. -/
theorem computableInPolyTime_numNodes_rootedKCT :
    ComputableInPolyTime encodeRootedKCT encodeBinaryNat RootedKCTInstance.numNodes :=
  (rootedKCT_hdr 0).of_eq fun _ ↦ rfl

/-- Extracting `R.cardK` in binary (`encodeBinaryNat`) from `encodeRootedKCT R` is computable
in polynomial time. -/
theorem computableInPolyTime_cardK_rootedKCT :
    ComputableInPolyTime encodeRootedKCT encodeBinaryNat RootedKCTInstance.cardK :=
  (rootedKCT_hdr 1).of_eq fun _ ↦ rfl

/-- Extracting `R.maxWeight` in binary (`encodeBinaryNat`) from `encodeRootedKCT R` is computable
in polynomial time. -/
theorem computableInPolyTime_maxWeight_rootedKCT :
    ComputableInPolyTime encodeRootedKCT encodeBinaryNat RootedKCTInstance.maxWeight :=
  (rootedKCT_hdr 2).of_eq fun _ ↦ rfl

/-- Extracting `R.weights.length` in binary (`encodeBinaryNat`) from `encodeRootedKCT R` is
computable in polynomial time. -/
theorem computableInPolyTime_numWeights_rootedKCT :
    ComputableInPolyTime encodeRootedKCT encodeBinaryNat (fun R ↦ R.weights.length) :=
  (rootedKCT_hdr 3).of_eq fun _ ↦ rfl

/-- Extracting `R.edges.length` in binary (`encodeBinaryNat`) from `encodeRootedKCT R` is
computable in polynomial time. -/
theorem computableInPolyTime_numEdges_rootedKCT :
    ComputableInPolyTime encodeRootedKCT encodeBinaryNat (fun R ↦ R.edges.length) :=
  (rootedKCT_hdr 4).of_eq fun _ ↦ rfl

private theorem rootedKCT_numWeights_unary :
    ComputableInPolyTime encodeRootedKCT unaryUnit (fun R ↦ R.weights.length) := by
  have hlen : ComputableInPolyTime encodeRootedKCT unaryUnit
      (fun R ↦ (rootedKCTFlatList R).length) :=
    computableInPolyTime_rootedKCTFlatList.comp computableInPolyTime_length_binNatList
  have hlt : ComputableInPolyTime (encodeProdList encodeRootedKCT unaryUnit) encodeBool
      (fun p ↦ decide (p.2 < p.1.weights.length)) :=
    ((psnd.comp computableInPolyTime_unary_to_bin).prodMk
      (pfst.comp computableInPolyTime_numWeights_rootedKCT)).comp computableInPolyTime_lt_binNat
  exact (hlen.count_lt hlt).of_eq fun R ↦
    PaperLib.Computability.length_filter_range_lt (rootedKCTFlatList R).length R.weights.length
      (by rw [length_rootedKCTFlatList]; omega)

/-- Extracting `R.weights` under `encodeBinaryNatList` from `encodeRootedKCT R` is computable in
polynomial time. -/
theorem computableInPolyTime_weights_rootedKCT :
    ComputableInPolyTime encodeRootedKCT encodeBinaryNatList RootedKCTInstance.weights := by
  have hget : ComputableInPolyTime (encodeProdList encodeRootedKCT unaryUnit) encodeBinaryNat
      (fun p : RootedKCTInstance × ℕ ↦ (rootedKCTFlatList p.1).getD (5 + p.2) 0) :=
    ((pfst.comp computableInPolyTime_rootedKCTFlatList).prodMk (padd (pconst 5) psnd)).comp
      computableInPolyTime_getD_binNatList
  refine (computableInPolyTime_build_binNatList rootedKCT_numWeights_unary hget).of_eq fun R ↦ ?_
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, rootedKCTFlatList_def, List.append_assoc,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
    List.getElem?_append_left (by simp; omega)]
  simp [hi]

/-- Extracting the sum of vertex weights `R.weights.sum` in binary (`encodeBinaryNat`) from
`encodeRootedKCT R` is computable in polynomial time. -/
theorem computableInPolyTime_sum_weights_rootedKCT :
    ComputableInPolyTime encodeRootedKCT encodeBinaryNat (fun R ↦ R.weights.sum) :=
  computableInPolyTime_weights_rootedKCT.comp computableInPolyTime_sum_binNatList

/-- Extracting the `p.2`-th edge source `(p.1.edges.map Prod.fst).getD p.2 0` in binary
(`encodeBinaryNat`) from `(encodeRootedKCT p.1, unaryUnit p.2)` is computable in polynomial
time. -/
theorem computableInPolyTime_edgeFst_rootedKCT :
    ComputableInPolyTime (encodeProdList encodeRootedKCT unaryUnit) encodeBinaryNat
      (fun p ↦ (p.1.edges.map Prod.fst).getD p.2 0) :=
  (((pfst.comp computableInPolyTime_rootedKCTFlatList).prodMk
    (padd (padd (pconst 5) (pfst.comp rootedKCT_numWeights_unary))
      (pmul (pconst 2) psnd))).comp computableInPolyTime_getD_binNatList).of_eq
    fun p ↦ rootedKCTFlatList_getD_edgeFst p.1 p.2

/-- Extracting the `p.2`-th edge target `(p.1.edges.map Prod.snd).getD p.2 0` in binary
(`encodeBinaryNat`) from `(encodeRootedKCT p.1, unaryUnit p.2)` is computable in polynomial
time. -/
theorem computableInPolyTime_edgeSnd_rootedKCT :
    ComputableInPolyTime (encodeProdList encodeRootedKCT unaryUnit) encodeBinaryNat
      (fun p ↦ (p.1.edges.map Prod.snd).getD p.2 0) :=
  (((pfst.comp computableInPolyTime_rootedKCTFlatList).prodMk
    (padd (padd (padd (pconst 5) (pfst.comp rootedKCT_numWeights_unary))
      (pmul (pconst 2) psnd)) (pconst 1))).comp computableInPolyTime_getD_binNatList).of_eq
    fun p ↦ rootedKCTFlatList_getD_edgeSnd p.1 p.2

/-! ### Section 3: Karp Reduction from X3C and Unconditional $\mathrm{NP}$-Hardness -/

/-- Karp reduction from Exact Cover by 3-Sets (`ExactThreeCoverInstance`) to Rooted
$k$-Cardinality Tree (`RootedKCTInstance`). Well-formed instances are mapped to a 3-level DAG
rooted at `0` with triple vertices `1, ..., m` of weight `1` and element vertices
`1 + m, ..., m + n` of weight `0`, target edge count `n / 3 + n`, and weight budget `n / 3`.
Non-well-formed instances map to an infeasible fallback instance. -/
def exactThreeCoverToRootedKCT (E : ExactThreeCoverInstance) : RootedKCTInstance :=
  if E.IsWellFormed then
    { numNodes := 1 + E.triples.length + E.numElts
      edges :=
        (List.range E.triples.length).map (fun j ↦ (0, 1 + j)) ++
        (List.range E.triples.length).flatMap (fun j ↦
          [(1 + j, 1 + E.triples.length + tripleA1 E j),
           (1 + j, 1 + E.triples.length + tripleA2 E j),
           (1 + j, 1 + E.triples.length + tripleA3 E j)])
      weights := [0] ++ List.replicate E.triples.length 1 ++ List.replicate E.numElts 0
      cardK := E.numElts / 3 + E.numElts
      maxWeight := E.numElts / 3 }
  else
    { numNodes := 1, edges := [], weights := [0], cardK := 1, maxWeight := 0 }

/-- Definitional unfolding of `Computability.exactThreeCoverToRootedKCT`. -/
lemma exactThreeCoverToRootedKCT_def (E : ExactThreeCoverInstance) :
    exactThreeCoverToRootedKCT E =
      if E.IsWellFormed then
        { numNodes := 1 + E.triples.length + E.numElts
          edges :=
            (List.range E.triples.length).map (fun j ↦ (0, 1 + j)) ++
            (List.range E.triples.length).flatMap (fun j ↦
              [(1 + j, 1 + E.triples.length + tripleA1 E j),
               (1 + j, 1 + E.triples.length + tripleA2 E j),
               (1 + j, 1 + E.triples.length + tripleA3 E j)])
          weights := [0] ++ List.replicate E.triples.length 1 ++ List.replicate E.numElts 0
          cardK := E.numElts / 3 + E.numElts
          maxWeight := E.numElts / 3 }
      else
        { numNodes := 1, edges := [], weights := [0], cardK := 1, maxWeight := 0 } := by rfl

private def x3cReducedKCT (E : ExactThreeCoverInstance) : RootedKCTInstance :=
  { numNodes := 1 + E.triples.length + E.numElts
    edges :=
      (List.range E.triples.length).map (fun j ↦ (0, 1 + j)) ++
      (List.range E.triples.length).flatMap (fun j ↦
        [(1 + j, 1 + E.triples.length + tripleA1 E j),
         (1 + j, 1 + E.triples.length + tripleA2 E j),
         (1 + j, 1 + E.triples.length + tripleA3 E j)])
    weights := [0] ++ List.replicate E.triples.length 1 ++ List.replicate E.numElts 0
    cardK := E.numElts / 3 + E.numElts
    maxWeight := E.numElts / 3 }

private lemma x3cReducedKCT_weights_getD (E : ExactThreeCoverInstance) (k : ℕ) :
    (x3cReducedKCT E).weights.getD k 0 =
      if 1 ≤ k ∧ k < 1 + E.triples.length then 1 else 0 := by
  dsimp only [x3cReducedKCT]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · conv_lhs => rw [show k = (k - 1) + 1 by omega]
    change (0 :: (List.replicate E.triples.length 1 ++ List.replicate E.numElts 0)).getD
      ((k - 1) + 1) 0 = _
    rw [List.getD_cons_succ]
    by_cases hk : k < 1 + E.triples.length
    · have hk1 : k - 1 < E.triples.length := by omega
      rw [list_getD_append_left _ _ _ (by simpa using hk1)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hk1, ↓reduceIte,
        Option.getD_some]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hk⟩ h).symm
    · have hk1 : E.triples.length ≤ k - 1 := by omega
      rw [show k - 1 = (List.replicate E.triples.length 1).length +
          (k - 1 - E.triples.length) by simp; omega,
        list_getD_append_right]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> first | rfl | omega

private lemma x3cReducedKCT_mem_edges_iff (E : ExactThreeCoverInstance) (u v : ℕ) :
    (u, v) ∈ (x3cReducedKCT E).edges ↔
      (u = 0 ∧ ∃ j < E.triples.length, v = 1 + j) ∨
      (∃ j < E.triples.length, u = 1 + j ∧
        (v = 1 + E.triples.length + tripleA1 E j ∨
         v = 1 + E.triples.length + tripleA2 E j ∨
         v = 1 + E.triples.length + tripleA3 E j)) := by
  simp only [x3cReducedKCT, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨rfl, j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨j, hj, rfl, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨j, hj, rfl, Or.inr (Or.inr rfl)⟩
  · rintro (⟨rfl, j, hj, rfl⟩ | ⟨j, hj, rfl, hv⟩)
    · exact Or.inl ⟨j, hj, rfl, rfl⟩
    · refine Or.inr ⟨j, hj, ?_⟩
      rcases hv with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma pairwiseDisjoint_of_card_biUnion_eq {α β : Type*} [DecidableEq β]
    (C : Finset α) (f : α → Finset β)
    (heq : (C.biUnion f).card = ∑ c ∈ C, (f c).card) :
    (C : Set α).PairwiseDisjoint f := by
  classical
  intro c₁ hc₁ c₂ hc₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  let R : Finset α := (C.erase c₁).erase c₂
  have hc₂_er : c₂ ∈ C.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩
  have hC_eq : C = insert c₁ (insert c₂ R) := by
    ext c
    simp only [R, Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : c = c₁ <;> by_cases h2 : c = c₂ <;> simp_all
  have hbi : C.biUnion f = (f c₁ ∪ f c₂) ∪ R.biUnion f := by
    rw [hC_eq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
  have hsum : ∑ c ∈ C, (f c).card = (f c₁).card + (f c₂).card + ∑ c ∈ R, (f c).card := by
    have hc₁_not : c₁ ∉ insert c₂ R := by simp [R, hne]
    have hc₂_not : c₂ ∉ R := Finset.notMem_erase _ _
    conv_lhs => rw [hC_eq]
    rw [Finset.sum_insert hc₁_not, Finset.sum_insert hc₂_not, add_assoc]
  have hunion : (f c₁ ∪ f c₂).card ≤ (f c₁).card + (f c₂).card - 1 := by
    have hcard := Finset.card_union_add_card_inter (f c₁) (f c₂)
    have hinter : 1 ≤ (f c₁ ∩ f c₂).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
    omega
  have hR : (R.biUnion f).card ≤ ∑ c ∈ R, (f c).card := Finset.card_biUnion_le
  have hle : (C.biUnion f).card ≤ (f c₁ ∪ f c₂).card + (R.biUnion f).card := by
    rw [hbi]
    exact Finset.card_union_le _ _
  have hpos1 : 1 ≤ (f c₁).card := Finset.card_pos.mpr ⟨x, hx₁⟩
  omega

/-- Soundness and completeness of the X3C-to-Rooted-KCT reduction:
`exactThreeCoverToRootedKCT E ∈ rootedKCTLanguage ↔ E ∈ exactThreeCoverLanguage`. -/
theorem exactThreeCoverToRootedKCT_mem_iff (E : ExactThreeCoverInstance) :
    exactThreeCoverToRootedKCT E ∈ rootedKCTLanguage ↔ E ∈ exactThreeCoverLanguage := by
  rw [exactThreeCoverToRootedKCT_def, mem_exactThreeCoverLanguage_iff]
  by_cases hWF : E.IsWellFormed
  · simp only [hWF, ↓reduceIte, true_and]
    change x3cReducedKCT E ∈ rootedKCTLanguage ↔ E.HasExactCover
    let m := E.triples.length
    let n := E.numElts
    let N := (x3cReducedKCT E).numNodes
    have hN_eq : N = 1 + m + n := rfl
    have hN : 1 ≤ N := by omega
    have hwlen : (x3cReducedKCT E).weights.length = N := by
      simp [x3cReducedKCT, N]
      omega
    constructor
    · rw [mem_rootedKCTLanguage_iff]
      rintro ⟨_, _, T, _, hcard, hvalid, _, _, hroot, hindeg, hwt⟩
      dsimp only [x3cReducedKCT] at hcard hwt
      change T.card = n / 3 + n at hcard
      change (∑ v ∈ T.image Prod.snd, (x3cReducedKCT E).weights.getD v.val 0) ≤ n / 3 at hwt
      have hinj : Set.InjOn Prod.snd (T : Set (Fin N × Fin N)) := by
        intro e₁ he₁ e₂ he₂ heq
        have hv0 : e₁.2.val ≠ 0 := (validKCTEdge_iff.mp (hvalid e₁ he₁)).2.1
        have hle1 : (T.filter (fun e ↦ e.2 = e₁.2)).card ≤ 1 := hindeg e₁.2 hv0
        exact Finset.card_le_one.mp hle1 e₁
          (Finset.mem_filter.mpr ⟨he₁, rfl⟩) e₂ (Finset.mem_filter.mpr ⟨he₂, heq.symm⟩)
      let V : Finset (Fin N) := T.image Prod.snd
      have hVcard : V.card = n / 3 + n := by
        dsimp only [V]
        rw [Finset.card_image_of_injOn hinj, hcard]
      let V_T : Finset (Fin N) := V.filter (fun v ↦ 1 ≤ v.val ∧ v.val < 1 + m)
      let V_E : Finset (Fin N) := V.filter (fun v ↦ 1 + m ≤ v.val)
      have hV_split : V_T.card + V_E.card = V.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext v
          simp only [V_T, V_E, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          · intro hv
            rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
            have hv0 : e.2.val ≠ 0 := (validKCTEdge_iff.mp (hvalid e he)).2.1
            by_cases hlt : e.2.val < 1 + m
            · exact Or.inl ⟨hv, by omega, hlt⟩
            · exact Or.inr ⟨hv, by omega⟩
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [V_T, Finset.mem_filter] at hv1
          simp only [V_E, Finset.mem_filter] at hv2
          omega
      have hV_T_le : V_T.card ≤ n / 3 := by
        have hsum : ∑ v ∈ V, (x3cReducedKCT E).weights.getD v.val 0 = V_T.card := by
          trans ∑ v ∈ V, (if 1 ≤ v.val ∧ v.val < 1 + m then 1 else 0)
          · exact Finset.sum_congr rfl fun v _ ↦ x3cReducedKCT_weights_getD E v.val
          · rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_const_zero, add_zero]
        rw [← hsum]
        exact hwt
      have hVE_inj : Set.InjOn (fun v : Fin N ↦ v.val - (1 + m)) (V_E : Set (Fin N)) := by
        intro v₁ hv₁ v₂ hv₂ heq
        simp only [Finset.mem_coe, V_E, Finset.mem_filter] at hv₁ hv₂
        dsimp only at heq
        exact Fin.ext (by omega)
      have hVE_sub : V_E.image (fun v : Fin N ↦ v.val - (1 + m)) ⊆ Finset.range n := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        simp only [V_E, Finset.mem_filter] at hv
        rw [Finset.mem_range]
        have hvN := v.isLt
        change v.val < 1 + m + n at hvN
        omega
      have hVE_le : V_E.card ≤ n := by
        have h1 := Finset.card_le_card hVE_sub
        rw [Finset.card_image_of_injOn hVE_inj, Finset.card_range] at h1
        exact h1
      have hVT_eq : V_T.card = n / 3 := by omega
      have hVE_eq : V_E.card = n := by omega
      have hVE_range : V_E.image (fun v : Fin N ↦ v.val - (1 + m)) = Finset.range n := by
        apply Finset.eq_of_subset_of_card_le hVE_sub
        rw [Finset.card_image_of_injOn hVE_inj, Finset.card_range, hVE_eq]
      let tripleOfNode : Fin N → Finset (Fin n) := fun v ↦
        if hv : 1 ≤ v.val ∧ v.val < 1 + m then
          (E.triples[v.val - 1]'(by omega)).toFinset n
        else ∅
      let C : Finset (Finset (Fin n)) := V_T.image tripleOfNode
      have hC_sub : C ⊆ E.collection := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨v, hv, rfl⟩
        simp only [V_T, Finset.mem_filter] at hv
        dsimp only [tripleOfNode]
        split_ifs with h
        · exact ExactThreeCoverInstance.mem_collection_iff.mpr
            ⟨E.triples[v.val - 1]'(by omega), List.getElem_mem _, rfl⟩
        · exact absurd hv.2 h
      have hC_biUnion : C.biUnion id = Finset.univ := by
        ext x
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        have hx_img : x.val ∈ V_E.image (fun v : Fin N ↦ v.val - (1 + m)) := by
          rw [hVE_range, Finset.mem_range]
          exact x.isLt
        rcases Finset.mem_image.mp hx_img with ⟨v, hvE, hvx⟩
        simp only [V_E, Finset.mem_filter] at hvE
        rcases Finset.mem_image.mp hvE.1 with ⟨e, heT, rfl⟩
        have hv1 : e.2.val = 1 + m + x.val := by omega
        have he_mem :=
          (x3cReducedKCT_mem_edges_iff E e.1.val e.2.val).mp
            (validKCTEdge_iff.mp (hvalid e heT)).2.2
        rcases he_mem with ⟨_, j, hj, hveq⟩ | ⟨j, hj, hueq, hveq⟩
        · exfalso; omega
        · have hj_node : (⟨1 + j, by omega⟩ : Fin N) = e.1 := Fin.ext hueq.symm
          have he1_nz : e.1.val ≠ 0 := by omega
          rcases hroot e heT with h0 | ⟨e', he'T, he'eq⟩
          · exact absurd h0 he1_nz
          · have he1_V : e.1 ∈ V := Finset.mem_image.mpr ⟨e', he'T, he'eq⟩
            have he1_VT : e.1 ∈ V_T := Finset.mem_filter.mpr ⟨he1_V, by omega, by omega⟩
            refine ⟨tripleOfNode e.1, Finset.mem_image.mpr ⟨e.1, he1_VT, rfl⟩, ?_⟩
            have he1_bd : 1 ≤ e.1.val ∧ e.1.val < 1 + m := by omega
            dsimp only [tripleOfNode]
            split_ifs with h
            · rw [ExactThreeCoverTriple.mem_toFinset_iff]
              have hidx : e.1.val - 1 = j := by omega
              simp only [hidx]
              rw [tripleA1_of_lt hj, tripleA2_of_lt hj, tripleA3_of_lt hj] at hveq
              rcases hveq with h | h | h
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (by omega))
            · exact absurd he1_bd h
      have hC_card_le : C.card ≤ n / 3 := Finset.card_image_le.trans hVT_eq.le
      have hC_sum : ∑ S ∈ C, S.card = C.card * 3 := by
        trans ∑ _ ∈ C, 3
        · exact Finset.sum_congr rfl fun S hS ↦ hWF.card_eq_three (hC_sub hS)
        · simp [Finset.sum_const]
      have hC_eq : (C.biUnion id).card = ∑ S ∈ C, (id S).card := by
        have hle := Finset.card_biUnion_le (s := C) (t := id)
        have hge : n ≤ (C.biUnion id).card := by
          rw [hC_biUnion, Finset.card_univ, Fintype.card_fin]
        have h3 : 3 ∣ n := hWF.1
        have hsum_le : ∑ S ∈ C, (id S).card ≤ n := by
          change ∑ S ∈ C, S.card ≤ n
          rw [hC_sum]
          omega
        exact le_antisymm hle (hsum_le.trans hge)
      exact ⟨C, (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion E C).mpr
        ⟨hC_sub, pairwiseDisjoint_of_card_biUnion_eq C id hC_eq, hC_biUnion⟩⟩
    · rintro ⟨C, hC⟩
      classical
      have hC_char :=
        (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion E C).mp hC
      have hC_card : C.card * 3 = n := hWF.card_cover_mul_three hC
      have hj_ex : ∀ p : {S : Finset (Fin n) // S ∈ C},
          ∃ j : Fin m, (E.triples[j.val]'j.isLt).toFinset n = p.val := by
        intro p
        rcases ExactThreeCoverInstance.mem_collection_iff.mp (hC_char.1 p.property) with ⟨t, ht,
          htp⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        exact ⟨⟨j, hj⟩, htp⟩
      let jOf : {S : Finset (Fin n) // S ∈ C} → Fin m := fun p ↦ Classical.choose (hj_ex p)
      have hjOf : ∀ p, (E.triples[(jOf p).val]'(jOf p).isLt).toFinset n = p.val :=
        fun p ↦ Classical.choose_spec (hj_ex p)
      have hjOf_inj : Function.Injective jOf := by
        intro p₁ p₂ h
        apply Subtype.ext
        rw [← hjOf p₁, h, hjOf p₂]
      let J : Finset (Fin m) := Finset.univ.image jOf
      have hJ_card : J.card = n / 3 := by
        dsimp only [J]
        rw [Finset.card_image_of_injective _ hjOf_inj, Finset.card_univ, Fintype.card_coe]
        omega
      let root : Fin N := ⟨0, hN⟩
      let vTriple : Fin m → Fin N := fun j ↦ ⟨1 + j.val, by omega⟩
      let vElt : Fin n → Fin N := fun x ↦ ⟨1 + m + x.val, by omega⟩
      have hvTriple_inj : Function.Injective vTriple := fun j₁ j₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp only [vTriple] at this; omega)
      have hvElt_inj : Function.Injective vElt := fun x₁ x₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp only [vElt] at this; omega)
      have hp_ex : ∀ x : Fin n, ∃ p : {S : Finset (Fin n) // S ∈ C}, x ∈ p.val := by
        intro x
        have hx : x ∈ C.biUnion id := hC_char.2.2.symm ▸ Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hx with ⟨S, hSC, hxS⟩
        exact ⟨⟨S, hSC⟩, hxS⟩
      let pOf : Fin n → {S : Finset (Fin n) // S ∈ C} := fun x ↦ Classical.choose (hp_ex x)
      have hpOf : ∀ x : Fin n, x ∈ (pOf x).val := fun x ↦ Classical.choose_spec (hp_ex x)
      let coverJ : Fin n → Fin m := fun x ↦ jOf (pOf x)
      have hcoverJ_mem : ∀ x : Fin n, coverJ x ∈ J :=
        fun x ↦ Finset.mem_image.mpr ⟨pOf x, Finset.mem_univ _, rfl⟩
      have hcoverJ_elt : ∀ x : Fin n,
          x ∈ (E.triples[(coverJ x).val]'(coverJ x).isLt).toFinset n := by
        intro x
        rw [hjOf (pOf x)]
        exact hpOf x
      let T₁ : Finset (Fin N × Fin N) := J.image fun j ↦ (root, vTriple j)
      let T₂ : Finset (Fin N × Fin N) := Finset.univ.image fun x : Fin n ↦
        (vTriple (coverJ x), vElt x)
      let T : Finset (Fin N × Fin N) := T₁ ∪ T₂
      have hT_disj : Disjoint T₁ T₂ := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases Finset.mem_image.mp he₁ with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨x, _, heq⟩
        have h0 := congrArg (fun p : Fin N × Fin N ↦ p.1.val) heq
        dsimp only [root, vTriple] at h0
        omega
      have hT₁_card : T₁.card = n / 3 := by
        dsimp only [T₁]
        rw [Finset.card_image_of_injective _ fun j₁ j₂ h ↦
          hvTriple_inj (congrArg Prod.snd h), hJ_card]
      have hT₂_card : T₂.card = n := by
        dsimp only [T₂]
        rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦
          hvElt_inj (congrArg Prod.snd h), Finset.card_univ, Fintype.card_fin]
      have hT_card : T.card = n / 3 + n := by
        rw [Finset.card_union_of_disjoint hT_disj, hT₁_card, hT₂_card]
      let depth : Fin N → ℕ := fun v ↦ if v.val = 0 then 0 else if v.val < 1 + m then 1 else 2
      rw [mem_rootedKCTLanguage_iff]
      refine ⟨hN, hwlen, T, depth, hT_card, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · intro e he
        rw [validKCTEdge_iff]
        rcases Finset.mem_union.mp he with he₁ | he₂
        · rcases Finset.mem_image.mp he₁ with ⟨j, _, rfl⟩
          refine ⟨fun h ↦ by
              have := congrArg Fin.val h; dsimp only [root, vTriple] at this; omega,
            by dsimp only [vTriple]; omega, ?_⟩
          exact (x3cReducedKCT_mem_edges_iff E 0 (1 + j.val)).mpr (Or.inl ⟨rfl, j.val, j.isLt, rfl⟩)
        · rcases Finset.mem_image.mp he₂ with ⟨x, _, rfl⟩
          refine ⟨fun h ↦ by
              have := congrArg Fin.val h; dsimp only [vTriple, vElt] at this; omega,
            by dsimp only [vElt]; omega, ?_⟩
          have hx_mem := ExactThreeCoverTriple.mem_toFinset_iff.mp (hcoverJ_elt x)
          refine (x3cReducedKCT_mem_edges_iff E (1 + (coverJ x).val) (1 + m + x.val)).mpr
            (Or.inr ⟨(coverJ x).val, (coverJ x).isLt, rfl, ?_⟩)
          rw [tripleA1_of_lt (coverJ x).isLt, tripleA2_of_lt (coverJ x).isLt,
            tripleA3_of_lt (coverJ x).isLt]
          rcases hx_mem with h | h | h
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))
      · intro e he
        rcases Finset.mem_union.mp he with he₁ | he₂
        · rcases Finset.mem_image.mp he₁ with ⟨j, _, rfl⟩
          simp only [depth, root]
          dsimp only [vTriple]
          split_ifs <;> omega
        · rcases Finset.mem_image.mp he₂ with ⟨x, _, rfl⟩
          simp only [depth]
          dsimp only [vTriple, vElt]
          split_ifs <;> omega
      · intro e he
        rcases Finset.mem_union.mp he with he₁ | he₂
        · rcases Finset.mem_image.mp he₁ with ⟨j, _, rfl⟩
          exact Or.inl rfl
        · rcases Finset.mem_image.mp he₂ with ⟨x, _, rfl⟩
          exact Or.inr ⟨(root, vTriple (coverJ x)),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨coverJ x, hcoverJ_mem x, rfl⟩), rfl⟩
      · intro v _
        refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
        rcases Finset.mem_filter.mp he₁ with ⟨he₁T, he₁v⟩
        rcases Finset.mem_filter.mp he₂ with ⟨he₂T, he₂v⟩
        have heq_snd : e₁.2 = e₂.2 := he₁v.trans he₂v.symm
        rcases Finset.mem_union.mp he₁T with h₁ | h₁ <;>
          rcases Finset.mem_union.mp he₂T with h₂ | h₂
        · rcases Finset.mem_image.mp h₁ with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j₂, _, rfl⟩
          obtain rfl : j₁ = j₂ := hvTriple_inj heq_snd
          rfl
        · rcases Finset.mem_image.mp h₁ with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨x₂, _, rfl⟩
          have hval : (vTriple j₁).val = (vElt x₂).val := congrArg Fin.val heq_snd
          dsimp only [vTriple, vElt] at hval
          omega
        · rcases Finset.mem_image.mp h₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j₂, _, rfl⟩
          have hval : (vElt x₁).val = (vTriple j₂).val := congrArg Fin.val heq_snd
          dsimp only [vTriple, vElt] at hval
          omega
        · rcases Finset.mem_image.mp h₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨x₂, _, rfl⟩
          obtain rfl : x₁ = x₂ := hvElt_inj heq_snd
          rfl
      · change (∑ v ∈ T.image Prod.snd, (x3cReducedKCT E).weights.getD v.val 0) ≤ n / 3
        have himg_eq : T.image Prod.snd = J.image vTriple ∪ Finset.univ.image vElt := by
          ext v
          simp only [T, T₁, T₂, Finset.image_union, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and, Prod.exists]
          constructor
          · rintro (⟨u, w, ⟨j, hj, heq⟩, rfl⟩ | ⟨u, w, ⟨x, heq⟩, rfl⟩)
            · left; exact ⟨j, hj, by simpa using congrArg Prod.snd heq⟩
            · right; exact ⟨x, by simpa using congrArg Prod.snd heq⟩
          · rintro (⟨j, hj, rfl⟩ | ⟨x, rfl⟩)
            · left; exact ⟨root, vTriple j, ⟨j, hj, rfl⟩, rfl⟩
            · right; exact ⟨vTriple (coverJ x), vElt x, ⟨x, rfl⟩, rfl⟩
        have himg_disj : Disjoint (J.image vTriple) (Finset.univ.image vElt) := by
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          rcases Finset.mem_image.mp hv₁ with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp hv₂ with ⟨x, _, heq⟩
          have hval := congrArg Fin.val heq
          dsimp only [vTriple, vElt] at hval
          omega
        rw [himg_eq, Finset.sum_union himg_disj]
        have hsum₁ : ∑ v ∈ J.image vTriple, (x3cReducedKCT E).weights.getD v.val 0 = n / 3 := by
          trans ∑ _ ∈ J.image vTriple, 1
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
            rw [x3cReducedKCT_weights_getD E (vTriple j).val]
            have hb : 1 ≤ (vTriple j).val ∧ (vTriple j).val < 1 + m := by
              dsimp only [vTriple]; omega
            exact ite_eq_left_iff.mpr fun h ↦ absurd hb h
          · rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_image_of_injective _
              hvTriple_inj, hJ_card]
        have hsum₂ : ∑ v ∈ Finset.univ.image vElt, (x3cReducedKCT E).weights.getD v.val 0 = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
          rw [x3cReducedKCT_weights_getD E (vElt x).val]
          have hnb : ¬ (1 ≤ (vElt x).val ∧ (vElt x).val < 1 + m) := by
            dsimp only [vElt]; omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnb
        rw [hsum₁, hsum₂, add_zero]
  · simp only [hWF, ↓reduceIte, false_and, iff_false]
    rw [mem_rootedKCTLanguage_iff]
    rintro ⟨_, _, T, _, hcard, hvalid, _⟩
    have hT1 : T.card = 1 := hcard
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact (validKCTEdge_iff.mp (hvalid e he)).2.1 (Nat.lt_one_iff.mp e.2.isLt)

private lemma pcons_binNatList {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℕ} {g : α → List ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea encodeBinaryNatList g) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ f x :: g x) :=
  ((hf.comp computableInPolyTime_unary_to_bin).prodMk hg).comp
    computableInPolyTime_cons_binNatList

private lemma papp_binNatList {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNatList f)
    (hg : ComputableInPolyTime ea encodeBinaryNatList g) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_append_binNatList

/-- `exactThreeCoverToRootedKCT` is computable in polynomial time under
`(encodeExactThreeCover, encodeRootedKCT)`. -/
theorem computableInPolyTime_exactThreeCoverToRootedKCT :
    ComputableInPolyTime encodeExactThreeCover encodeRootedKCT exactThreeCoverToRootedKCT := by
  let mkThen : ExactThreeCoverInstance → List ℕ := fun E ↦
    let m := E.triples.length
    let n := E.numElts
    [1 + m + n, n / 3 + n, n / 3, 1 + m + n, 4 * m, 0] ++
    List.replicate m 1 ++ List.replicate n 0 ++
    (List.range m).flatMap (fun j ↦ [0, 1 + j]) ++
    (List.range m).flatMap (fun j ↦
      [1 + j, 1 + m + tripleA1 E j,
       1 + j, 1 + m + tripleA2 E j,
       1 + j, 1 + m + tripleA3 E j])
  have hm := computableInPolyTime_numTriples_exactThreeCover
  have hn := computableInPolyTime_numElts_exactThreeCover
  have h1mn := padd (padd (pconst 1) hm) hn
  have hdiv3 := pdiv hn (pconst 3)
  have hHdr : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList
      (fun E ↦ [1 + E.triples.length + E.numElts, E.numElts / 3 + E.numElts, E.numElts / 3,
        1 + E.triples.length + E.numElts, 4 * E.triples.length, 0]) :=
    pcons_binNatList h1mn <| pcons_binNatList (padd hdiv3 hn) <|
      pcons_binNatList hdiv3 <| pcons_binNatList h1mn <|
        pcons_binNatList (pmul (pconst 4) hm) <|
          pcons_binNatList (pconst 0) (pconst [])
  have hRepM : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList
      (fun E ↦ List.replicate E.triples.length 1) :=
    (computableInPolyTime_build_binNatList hm (pconst 1)).of_eq fun E ↦ by
      simp [List.map_const']
  have hRepN : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList
      (fun E ↦ List.replicate E.numElts 0) :=
    (computableInPolyTime_build_binNatList hn (pconst 0)).of_eq fun E ↦ by
      simp [List.map_const']
  have hEdge1 : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList
      (fun E ↦ (List.range E.triples.length).flatMap (fun j ↦ [0, 1 + j])) :=
    computableInPolyTime_build_flatMap_binNatList hm
      (pcons_binNatList (pconst 0) (pcons_binNatList (padd (pconst 1) psnd) (pconst [])))
  have h1j : ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ 1 + p.2) := padd (pconst 1) psnd
  have h1m : ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ 1 + p.1.triples.length) := padd (pconst 1) (pfst.comp hm)
  have hEdge2 : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList
      (fun E ↦ (List.range E.triples.length).flatMap (fun j ↦
        [1 + j, 1 + E.triples.length + tripleA1 E j,
         1 + j, 1 + E.triples.length + tripleA2 E j,
         1 + j, 1 + E.triples.length + tripleA3 E j])) :=
    computableInPolyTime_build_flatMap_binNatList hm <|
      pcons_binNatList h1j <| pcons_binNatList (padd h1m computableInPolyTime_tripleA1) <|
        pcons_binNatList h1j <| pcons_binNatList (padd h1m computableInPolyTime_tripleA2) <|
          pcons_binNatList h1j <|
            pcons_binNatList (padd h1m computableInPolyTime_tripleA3) (pconst [])
  have hThen : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList mkThen :=
    papp_binNatList (papp_binNatList (papp_binNatList (papp_binNatList hHdr hRepM) hRepN) hEdge1)
      hEdge2
  have hAll : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList
      (fun E ↦ if decide E.IsWellFormed then mkThen E else [1, 1, 0, 1, 0, 0]) :=
    ComputableInPolyTime.ite computableInPolyTime_isWellFormed_exactThreeCover hThen
      (pconst [1, 1, 0, 1, 0, 0])
  refine computableInPolyTime_of_encode_eq hAll (fun E ↦ ?_)
  rw [encodeRootedKCT_def, exactThreeCoverToRootedKCT_def]
  congr 1
  by_cases hWF : E.IsWellFormed
  · simp only [hWF, decide_true, ↓reduceIte, mkThen, rootedKCTFlatList_def]
    have hlenW : ([0] ++ List.replicate E.triples.length 1 ++
        List.replicate E.numElts 0 : List ℕ).length = 1 + E.triples.length + E.numElts := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    have hlenE : ((List.range E.triples.length).map (fun j ↦ (0, 1 + j)) ++
        (List.range E.triples.length).flatMap (fun j ↦
          [(1 + j, 1 + E.triples.length + tripleA1 E j),
           (1 + j, 1 + E.triples.length + tripleA2 E j),
           (1 + j, 1 + E.triples.length + tripleA3 E j)])).length = 4 * E.triples.length := by
      rw [List.length_append, List.length_map,
        PaperLib.Computability.length_flatMap_const (m := 3) (fun _ ↦ rfl), List.length_range]
      omega
    rw [hlenW, hlenE, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  · simp only [hWF, decide_false, Bool.false_eq_true, ↓reduceIte, rootedKCTFlatList_def]
    rfl

/-- Polynomial-time many-one (Karp) reduction from `exactThreeCoverLanguage` to
`rootedKCTLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_rootedKCT :
    PolyTimeManyOneReducible encodeExactThreeCover encodeRootedKCT
      exactThreeCoverLanguage rootedKCTLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨exactThreeCoverToRootedKCT, computableInPolyTime_exactThreeCoverToRootedKCT,
      fun E ↦ (exactThreeCoverToRootedKCT_mem_iff E).symm⟩

/-- **Unconditional $\mathrm{NP}$-Hardness of Rooted $k$-Cardinality Tree**:
`rootedKCTLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeRootedKCT` (proved via
composition of `polyTimeManyOneReducible_threeSAT_exactThreeCover` and
`polyTimeManyOneReducible_exactThreeCover_rootedKCT` under standard Lean axioms). -/
theorem isNPHard_rootedKCT : IsNPHard encodeRootedKCT rootedKCTLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_rootedKCT)

end Computability
