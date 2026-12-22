module

public import PaperLib.Combinatorics.SimpleGraph.FibonacciCube
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.CubicalComplex.VertexLink.Median
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Fibonacci Cubes, Canonical Decomposition, Enumeration, and Median Closure

This module develops the theory of Fibonacci strings and Fibonacci cubes $\Gamma_n$ on top of
`PaperLib.Combinatorics.SimpleGraph.HammingGraph` and
`PaperLib.Combinatorics.CubicalComplex.VertexLink.Median`:

1. **Fibonacci strings and Fibonacci cubes**: `SimpleGraph.IsFibonacciString` (binary words of
   length `n` avoiding consecutive `true` entries), computable `DecidablePred`,
   `SimpleGraph.fibonacciStringSet`, `SimpleGraph.FibonacciString`,
   `SimpleGraph.fibonacciStringZero`, and `SimpleGraph.fibonacciCube` defined as
   `(hypercubeGraph n).induce (fibonacciStringSet n)`.
2. **Canonical decompositions and enumeration**: head-zero and head-true induced-subgraph
   isomorphisms `SimpleGraph.fibonacciCubeHeadZeroIso` ($\Gamma_{n+1}[w_0 = 0] \simeq_g \Gamma_n$)
   and `SimpleGraph.fibonacciCubeHeadTrueIso` ($\Gamma_{n+2}[w_0 = 1] \simeq_g \Gamma_n$), the
   canonical sum decomposition `SimpleGraph.fibonacciStringDecompEquiv`, exact vertex enumeration
   `SimpleGraph.card_fibonacciString` ($|V(\Gamma_n)| = F_{n+2}$), and exact edge-count recurrence
   and closed form `SimpleGraph.five_mul_card_edgeFinset_fibonacciCube`
   ($5|E(\Gamma_n)| = n F_{n+1} + 2(n+1) F_n$).
3. **Connectivity, isometric metric, bipartiteness, and median closure**:
   coordinatewise geodesic walks `SimpleGraph.exists_walk_fibonacciCube_length_eq_hammingDist`,
   connectedness `SimpleGraph.connected_fibonacciCube`, exact shortest-path distances
   `SimpleGraph.edist_fibonacciCube` and `SimpleGraph.dist_fibonacciCube`, exact diameters
   `SimpleGraph.ediam_fibonacciCube` and `SimpleGraph.diam_fibonacciCube`, bipartiteness
   `SimpleGraph.isBipartite_fibonacciCube`, and median closure
   `SimpleGraph.isMedianClosed_fibonacciStringSet`.
4. **Low-dimensional isomorphisms and witnesses**: `SimpleGraph.fibonacciCube_zero_eq_bot`,
   `SimpleGraph.fibonacciCubeOneIsoPathGraphTwo` ($\Gamma_1 \simeq_g P_2$),
   `SimpleGraph.fibonacciCubeTwoIsoPathGraphThree` ($\Gamma_2 \simeq_g P_3$), and concrete
   positive and negative finite witnesses.

## Main declarations

* `SimpleGraph.fibonacciStringSet`, `SimpleGraph.FibonacciString`,
  `SimpleGraph.fibonacciStringZero`, `SimpleGraph.fibonacciStringAltEven`,
  `SimpleGraph.fibonacciStringAltOdd`.
* `SimpleGraph.fibonacciStringHeadZeroEquiv`, `SimpleGraph.fibonacciCubeHeadZeroIso`,
  `SimpleGraph.fibonacciStringHeadTrueEquiv`, `SimpleGraph.fibonacciCubeHeadTrueIso`,
  `SimpleGraph.fibonacciStringDecompEquiv`.
* `SimpleGraph.card_edgeFinset_fibonacciCube_add_two`,
  `SimpleGraph.five_mul_card_edgeFinset_fibonacciCube`, `SimpleGraph.card_edgeFinset_fibonacciCube`.
* `SimpleGraph.hammingDist_le_length_walk_fibonacciCube`,
  `SimpleGraph.exists_walk_fibonacciCube_length_eq_hammingDist`,
  `SimpleGraph.edist_fibonacciCube`,
  `SimpleGraph.exists_path_fibonacciCube_length_eq_hammingDist`,
  `SimpleGraph.ediam_fibonacciCube`, `SimpleGraph.diam_fibonacciCube`,
  `SimpleGraph.isBipartite_fibonacciCube`, `SimpleGraph.isMedianClosed_fibonacciStringSet`,
  `SimpleGraph.mem_hammingInterval_inter_fibonacciCube_iff`.
* `SimpleGraph.fibonacciCube_zero_eq_bot`, `SimpleGraph.fibonacciCubeOneIsoPathGraphTwo`,
  `SimpleGraph.fibonacciCubeTwoIsoPathGraphThree`,
  `SimpleGraph.adj_fibonacciCube_two_zero_zero_zero_one`,
  `SimpleGraph.not_adj_fibonacciCube_two_zero_one_one_zero`,
  `SimpleGraph.dist_fibonacciCube_two_zero_one_one_zero`,
  `SimpleGraph.not_isFibonacciString_two_true`.

## References

* Luka Podrug, *Horadam cubes*, arXiv:2410.03193 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset Function

/-! ### 1. Fibonacci Strings and Fibonacci Cubes -/

section Definitions

/-- Disjunctive characterization of `SimpleGraph.IsFibonacciString`: at least one entry of every
adjacent pair equals `false`. -/
theorem isFibonacciString_iff_eq_false {n : ℕ} {w : Fin n → Bool} :
    IsFibonacciString w ↔
      ∀ i : Fin n, ∀ hi : i.val + 1 < n, w i = false ∨ w ⟨i.val + 1, hi⟩ = false := by
  rw [isFibonacciString_iff]
  refine forall₂_congr fun i hi ↦ ?_
  cases w i <;> cases w ⟨i.val + 1, hi⟩ <;> simp

/-- Characterization of `SimpleGraph.IsFibonacciString` on `Fin (n + 1) → Bool` in terms of
`Fin.castSucc` and `Fin.succ`. -/
theorem isFibonacciString_iff_castSucc {n : ℕ} {w : Fin (n + 1) → Bool} :
    IsFibonacciString w ↔ ∀ i : Fin n, ¬(w i.castSucc = true ∧ w i.succ = true) := by
  rw [isFibonacciString_iff]
  constructor
  · intro h i
    have hi : i.castSucc.val + 1 < n + 1 := by simp [i.isLt]
    simpa [Fin.succ] using h i.castSucc hi
  · intro h i hi
    have hj : i.val < n := by omega
    have hi_eq : (⟨i.val, hj⟩ : Fin n).castSucc = i := Fin.ext rfl
    have hsucc : (⟨i.val, hj⟩ : Fin n).succ = ⟨i.val + 1, hi⟩ := Fin.ext rfl
    simpa [hi_eq, hsucc] using h ⟨i.val, hj⟩

/-- Every length-`0` Boolean word is a Fibonacci string. -/
theorem isFibonacciString_zero_len (w : Fin 0 → Bool) : IsFibonacciString w := by
  intro i
  exact Fin.elim0 i

/-- Every length-`1` Boolean word is a Fibonacci string. -/
theorem isFibonacciString_one_len (w : Fin 1 → Bool) : IsFibonacciString w := by
  intro i hi
  omega

/-- Taking the tail `Fin.tail w` of a Fibonacci string preserves `SimpleGraph.IsFibonacciString`. -/
theorem isFibonacciString_tail {n : ℕ} {w : Fin (n + 1) → Bool} (hw : IsFibonacciString w) :
    IsFibonacciString (Fin.tail w) := by
  intro i hi
  have hi' : i.succ.val + 1 < n + 1 := by simp; omega
  have hstep := hw i.succ hi'
  simpa [Fin.tail, Fin.succ] using hstep

/-- Prepending `false` preserves `SimpleGraph.IsFibonacciString`. -/
theorem isFibonacciString_cons_false {n : ℕ} {w : Fin n → Bool} :
    IsFibonacciString (Fin.cons false w) ↔ IsFibonacciString w := by
  refine ⟨isFibonacciString_tail, fun hw ↦ ?_⟩
  rw [isFibonacciString_iff]
  intro i hi
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    have hj : j.val + 1 < n := by simp at hi; omega
    have hsucc : (⟨j.succ.val + 1, hi⟩ : Fin (n + 1)) = Fin.succ ⟨j.val + 1, hj⟩ := Fin.ext rfl
    rw [hsucc, Fin.cons_succ, Fin.cons_succ]
    exact (isFibonacciString_iff.mp hw) j hj

/-- Prepending `true` to `w : Fin (n + 1) → Bool` yields a Fibonacci string if and only if
`w 0 = false` and `w` is a Fibonacci string. -/
theorem isFibonacciString_cons_true {n : ℕ} {w : Fin (n + 1) → Bool} :
    IsFibonacciString (Fin.cons true w) ↔ w 0 = false ∧ IsFibonacciString w := by
  refine ⟨fun hw ↦ ⟨?_, isFibonacciString_tail hw⟩, fun ⟨h0, hw⟩ ↦ ?_⟩
  · have h := (isFibonacciString_iff_castSucc.mp hw) 0
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, true_and] at h
    cases hw0 : w 0
    · rfl
    · exfalso; apply h; simpa using hw0
  · rw [isFibonacciString_iff_castSucc]
    intro i
    cases i using Fin.cases with
    | zero => simp [h0]
    | succ j =>
      have hsucc : (Fin.succ j).succ = (j.succ).succ := rfl
      have hcast : (Fin.succ j).castSucc = j.castSucc.succ := rfl
      rw [hcast, hsucc, Fin.cons_succ, Fin.cons_succ]
      exact (isFibonacciString_iff_castSucc.mp hw) j

/-- The set of all Fibonacci strings of length `n` inside `Fin n → Bool`. -/
@[expose] def fibonacciStringSet (n : ℕ) : Set (Fin n → Bool) :=
  {w | IsFibonacciString w}

/-- Definitional expansion of `SimpleGraph.fibonacciStringSet`. -/
theorem fibonacciStringSet_def (n : ℕ) : fibonacciStringSet n = {w | IsFibonacciString w} :=
  rfl

/-- Membership characterization for `SimpleGraph.fibonacciStringSet`. -/
@[simp, grind =]
theorem mem_fibonacciStringSet_iff {n : ℕ} {w : Fin n → Bool} :
    w ∈ fibonacciStringSet n ↔ IsFibonacciString w :=
  Iff.rfl

/-- The type of Fibonacci strings of length `n`. -/
abbrev FibonacciString (n : ℕ) : Type :=
  {w : Fin n → Bool // IsFibonacciString w}

/-- The all-`false` Fibonacci string of length `n`. -/
def fibonacciStringZero (n : ℕ) : FibonacciString n :=
  ⟨fun _ ↦ false, IsFibonacciString.allFalse n⟩

/-- Definitional expansion of `SimpleGraph.fibonacciStringZero`. -/
theorem fibonacciStringZero_def (n : ℕ) :
    fibonacciStringZero n = ⟨fun _ ↦ false, IsFibonacciString.allFalse n⟩ := by
  rfl

/-- Coordinatewise evaluation of `SimpleGraph.fibonacciStringZero`. -/
@[simp, grind =]
theorem fibonacciStringZero_val (n : ℕ) (i : Fin n) : (fibonacciStringZero n).val i = false := by
  rfl

/-- `SimpleGraph.FibonacciString n` is canonically inhabited by the all-`false` word. -/
instance instInhabitedFibonacciString (n : ℕ) : Inhabited (FibonacciString n) :=
  ⟨fibonacciStringZero n⟩

/-- Two vertices in `SimpleGraph.fibonacciCube n` are adjacent if and only if they differ at a
unique coordinate. -/
theorem fibonacciCube_adj_iff_existsUnique {n : ℕ} {u v : FibonacciString n} :
    (fibonacciCube n).Adj u v ↔ ∃! i : Fin n, u.val i ≠ v.val i :=
  fibonacciCube_adj.trans hypercubeGraph_adj_iff_existsUnique

/-- Adjacency in `SimpleGraph.fibonacciCube n` is equivalent to unit Hamming distance. -/
theorem fibonacciCube_adj_iff_hammingDist_eq_one {n : ℕ} {u v : FibonacciString n} :
    (fibonacciCube n).Adj u v ↔ hammingDist u.val v.val = 1 :=
  fibonacciCube_adj.trans hypercubeGraph_adj_iff_hammingDist_eq_one

/-- Two vertices in `SimpleGraph.fibonacciCube n` are adjacent if and only if one is obtained from
the other by negating a single coordinate. -/
theorem fibonacciCube_adj_iff_exists_update_not {n : ℕ} {u v : FibonacciString n} :
    (fibonacciCube n).Adj u v ↔ ∃ i : Fin n, v.val = Function.update u.val i (!u.val i) :=
  fibonacciCube_adj.trans hypercubeGraph_adj_iff_exists_update_not

/-- Computable decidability of adjacency in `SimpleGraph.fibonacciCube n`. -/
instance instDecidableRelFibonacciCubeAdj (n : ℕ) : DecidableRel (fibonacciCube n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ fibonacciCube_adj_iff_hammingDist_eq_one

end Definitions

/-! ### 2. Canonical Decompositions and Enumeration -/

section DecompositionAndEnumeration

private lemma tail_tail_cons_true_cons_false {n : ℕ} (z : Fin n → Bool) :
    Fin.tail (Fin.tail ((Fin.cons true (Fin.cons false z) : Fin (n + 2) → Bool))) = z := by
  ext i
  rfl

private lemma isFibonacciString_cons_true_cons_false {n : ℕ} {z : Fin n → Bool}
    (hz : IsFibonacciString z) : IsFibonacciString (Fin.cons true (Fin.cons false z)) := by
  rw [isFibonacciString_cons_true]
  exact ⟨Fin.cons_zero _ _, isFibonacciString_cons_false.mpr hz⟩

private lemma head_one_eq_false_of_head_zero_eq_true {n : ℕ} {w : Fin (n + 2) → Bool}
    (hw : IsFibonacciString w) (h0 : w 0 = true) : w 1 = false := by
  have h := (isFibonacciString_iff_castSucc.mp hw) 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, h0, true_and] at h
  cases h1 : w 1
  · rfl
  · exact (h h1).elim

/-- Canonical equivalence identifying Fibonacci strings of length `n + 1` starting with `false`
with Fibonacci strings of length `n` via `Fin.tail` and `Fin.cons false`. -/
def fibonacciStringHeadZeroEquiv (n : ℕ) :
    {w : FibonacciString (n + 1) // w.val 0 = false} ≃ FibonacciString n where
  toFun w := ⟨Fin.tail w.val.val, isFibonacciString_tail w.val.property⟩
  invFun u := ⟨⟨Fin.cons false u.val, isFibonacciString_cons_false.mpr u.property⟩, by simp⟩
  left_inv w := by
    ext i
    cases i using Fin.cases with
    | zero => exact w.property.symm
    | succ j => rfl
  right_inv u := by
    ext i
    simp

/-- Evaluation of `SimpleGraph.fibonacciStringHeadZeroEquiv`. -/
@[simp, grind =]
theorem fibonacciStringHeadZeroEquiv_apply (n : ℕ)
    (w : {w : FibonacciString (n + 1) // w.val 0 = false}) :
    (fibonacciStringHeadZeroEquiv n w).val = Fin.tail w.val.val := by
  rfl

/-- Inverse evaluation of `SimpleGraph.fibonacciStringHeadZeroEquiv`. -/
@[simp, grind =]
theorem fibonacciStringHeadZeroEquiv_symm_apply (n : ℕ) (u : FibonacciString n) :
    ((fibonacciStringHeadZeroEquiv n).symm u).val.val = Fin.cons false u.val := by
  rfl

/-- Canonical graph isomorphism between the subgraph of `fibonacciCube (n + 1)` induced by words
beginning with `false` and `fibonacciCube n`. -/
def fibonacciCubeHeadZeroIso (n : ℕ) :
    (fibonacciCube (n + 1)).induce {w : FibonacciString (n + 1) | w.val 0 = false} ≃g
      fibonacciCube n where
  toEquiv := fibonacciStringHeadZeroEquiv n
  map_rel_iff' {u v} := by
    simp only [induce_adj, fibonacciCube_adj, hypercubeGraph_adj]
    change (∃ i, Fin.tail u.val.val i ≠ Fin.tail v.val.val i ∧
        ∀ j, j ≠ i → Fin.tail u.val.val j = Fin.tail v.val.val j) ↔
      ∃ i, u.val.val i ≠ v.val.val i ∧ ∀ j, j ≠ i → u.val.val j = v.val.val j
    constructor
    · rintro ⟨i, hne, heq⟩
      refine ⟨i.succ, hne, fun j hj ↦ ?_⟩
      cases j using Fin.cases with
      | zero => exact u.property.trans v.property.symm
      | succ k => exact heq k (fun h ↦ hj (congrArg Fin.succ h))
    · rintro ⟨i, hne, heq⟩
      cases i using Fin.cases with
      | zero => exact (hne (u.property.trans v.property.symm)).elim
      | succ k => exact ⟨k, hne, fun j hj ↦ heq j.succ (Fin.succ_injective _ |>.ne hj)⟩

/-- Evaluation of `SimpleGraph.fibonacciCubeHeadZeroIso`. -/
@[simp, grind =]
theorem fibonacciCubeHeadZeroIso_apply (n : ℕ)
    (w : {w : FibonacciString (n + 1) // w.val 0 = false}) :
    (fibonacciCubeHeadZeroIso n w).val = Fin.tail w.val.val := by
  rfl

/-- Inverse evaluation of `SimpleGraph.fibonacciCubeHeadZeroIso`. -/
@[simp, grind =]
theorem fibonacciCubeHeadZeroIso_symm_apply (n : ℕ) (u : FibonacciString n) :
    ((fibonacciCubeHeadZeroIso n).symm u).val.val = Fin.cons false u.val := by
  rfl

/-- Canonical equivalence identifying Fibonacci strings of length `n + 2` starting with `true`
(which forces index `1` to be `false`) with Fibonacci strings of length `n`. -/
def fibonacciStringHeadTrueEquiv (n : ℕ) :
    {w : FibonacciString (n + 2) // w.val 0 = true} ≃ FibonacciString n where
  toFun w := ⟨Fin.tail (Fin.tail w.val.val), isFibonacciString_tail
      (isFibonacciString_tail w.val.property)⟩
  invFun z :=
    ⟨⟨Fin.cons true (Fin.cons false z.val), isFibonacciString_cons_true_cons_false z.property⟩, by
        simp⟩
  left_inv w := by
    ext i
    cases i using Fin.cases with
    | zero => exact w.property.symm
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (head_one_eq_false_of_head_zero_eq_true w.val.property w.property).symm
      | succ k => rfl
  right_inv z := by
    ext i
    simp

/-- Evaluation of `SimpleGraph.fibonacciStringHeadTrueEquiv`. -/
@[simp, grind =]
theorem fibonacciStringHeadTrueEquiv_apply (n : ℕ)
    (w : {w : FibonacciString (n + 2) // w.val 0 = true}) :
    (fibonacciStringHeadTrueEquiv n w).val = Fin.tail (Fin.tail w.val.val) := by
  rfl

/-- Inverse evaluation of `SimpleGraph.fibonacciStringHeadTrueEquiv`. -/
@[simp, grind =]
theorem fibonacciStringHeadTrueEquiv_symm_apply (n : ℕ) (z : FibonacciString n) :
    ((fibonacciStringHeadTrueEquiv n).symm z).val.val = Fin.cons true (Fin.cons false z.val) := by
  rfl

/-- Canonical graph isomorphism between the subgraph of `fibonacciCube (n + 2)` induced by words
beginning with `true` and `fibonacciCube n`. -/
def fibonacciCubeHeadTrueIso (n : ℕ) :
    (fibonacciCube (n + 2)).induce {w : FibonacciString (n + 2) | w.val 0 = true} ≃g
      fibonacciCube n where
  toEquiv := fibonacciStringHeadTrueEquiv n
  map_rel_iff' {u v} := by
    simp only [induce_adj, fibonacciCube_adj, hypercubeGraph_adj]
    change (∃ i, Fin.tail (Fin.tail u.val.val) i ≠ Fin.tail (Fin.tail v.val.val) i ∧
        ∀ j, j ≠ i → Fin.tail (Fin.tail u.val.val) j = Fin.tail (Fin.tail v.val.val) j) ↔
      ∃ i, u.val.val i ≠ v.val.val i ∧ ∀ j, j ≠ i → u.val.val j = v.val.val j
    have hu1 : u.val.val 1 = false :=
        head_one_eq_false_of_head_zero_eq_true u.val.property u.property
    have hv1 : v.val.val 1 = false :=
        head_one_eq_false_of_head_zero_eq_true v.val.property v.property
    constructor
    · rintro ⟨i, hne, heq⟩
      refine ⟨i.succ.succ, hne, fun j hj ↦ ?_⟩
      cases j using Fin.cases with
      | zero => exact u.property.trans v.property.symm
      | succ k =>
        cases k using Fin.cases with
        | zero => exact hu1.trans hv1.symm
        | succ m =>
          exact heq m (fun h ↦ hj (congrArg (fun x : Fin n ↦ x.succ.succ) h))
    · rintro ⟨i, hne, heq⟩
      cases i using Fin.cases with
      | zero => exact (hne (u.property.trans v.property.symm)).elim
      | succ k =>
        cases k using Fin.cases with
        | zero => exact (hne (hu1.trans hv1.symm)).elim
        | succ m =>
          refine ⟨m, hne, fun j hj ↦ heq j.succ.succ ?_⟩
          intro h
          exact hj (Fin.succ_injective _ (Fin.succ_injective _ h))

/-- Evaluation of `SimpleGraph.fibonacciCubeHeadTrueIso`. -/
@[simp, grind =]
theorem fibonacciCubeHeadTrueIso_apply (n : ℕ)
    (w : {w : FibonacciString (n + 2) // w.val 0 = true}) :
    (fibonacciCubeHeadTrueIso n w).val = Fin.tail (Fin.tail w.val.val) := by
  rfl

/-- Inverse evaluation of `SimpleGraph.fibonacciCubeHeadTrueIso`. -/
@[simp, grind =]
theorem fibonacciCubeHeadTrueIso_symm_apply (n : ℕ) (z : FibonacciString n) :
    ((fibonacciCubeHeadTrueIso n).symm z).val.val = Fin.cons true (Fin.cons false z.val) := by
  rfl

/-- Canonical sum decomposition equivalence
`FibonacciString (n + 2) ≃ FibonacciString (n + 1) ⊕ FibonacciString n`, branching on the first
coordinate `w.1 0` and removing `0` (in the `false` branch) or `10` (in the `true` branch). -/
def fibonacciStringDecompEquiv (n : ℕ) :
    FibonacciString (n + 2) ≃ FibonacciString (n + 1) ⊕ FibonacciString n where
  toFun w :=
    if w.val 0 = false then
      .inl ⟨Fin.tail w.val, isFibonacciString_tail w.property⟩
    else
      .inr ⟨Fin.tail (Fin.tail w.val), isFibonacciString_tail (isFibonacciString_tail w.property)⟩
  invFun
    | .inl u => ⟨Fin.cons false u.val, isFibonacciString_cons_false.mpr u.property⟩
    | .inr z => ⟨Fin.cons true
        (Fin.cons false z.val), isFibonacciString_cons_true_cons_false z.property⟩
  left_inv w := by
    by_cases h0 : w.val 0 = false
    · simp only [h0, ↓reduceIte]
      ext i
      cases i using Fin.cases with
      | zero => exact h0.symm
      | succ j => rfl
    · have hw0 : w.val 0 = true := by
        cases h : w.val 0 <;> simp_all
      have h1 : w.val 1 = false := head_one_eq_false_of_head_zero_eq_true w.property hw0
      simp only [h0]
      ext i
      cases i using Fin.cases with
      | zero => exact hw0.symm
      | succ j =>
        cases j using Fin.cases with
        | zero => exact h1.symm
        | succ k => rfl
  right_inv
    | .inl u => by
      simp only [Fin.cons_zero, ↓reduceIte, Fin.tail_cons, Subtype.coe_eta]
    | .inr z => by
      simp only [Fin.cons_zero, Bool.true_eq_false, ↓reduceIte, tail_tail_cons_true_cons_false]

/-- Evaluation of `SimpleGraph.fibonacciStringDecompEquiv` on a word starting with `false`. -/
@[simp]
theorem fibonacciStringDecompEquiv_apply_of_head_false {n : ℕ} {w : FibonacciString (n + 2)}
    (hw : w.val 0 = false) :
    fibonacciStringDecompEquiv n w = .inl ⟨Fin.tail w.val, isFibonacciString_tail w.property⟩ := by
  simp [fibonacciStringDecompEquiv, hw]

/-- Evaluation of `SimpleGraph.fibonacciStringDecompEquiv` on a word starting with `true`. -/
@[simp]
theorem fibonacciStringDecompEquiv_apply_of_head_true {n : ℕ} {w : FibonacciString (n + 2)}
    (hw : w.val 0 = true) :
    fibonacciStringDecompEquiv n w =
      .inr ⟨Fin.tail (Fin.tail w.val), isFibonacciString_tail
          (isFibonacciString_tail w.property)⟩ := by
  simp [fibonacciStringDecompEquiv, hw]

/-- Inverse evaluation of `SimpleGraph.fibonacciStringDecompEquiv` on the left summand. -/
@[simp, grind =]
theorem fibonacciStringDecompEquiv_symm_inl_val {n : ℕ} (u : FibonacciString (n + 1)) :
    ((fibonacciStringDecompEquiv n).symm (.inl u)).val = Fin.cons false u.val := by
  rfl

/-- Inverse evaluation of `SimpleGraph.fibonacciStringDecompEquiv` on the right summand. -/
@[simp, grind =]
theorem fibonacciStringDecompEquiv_symm_inr_val {n : ℕ} (z : FibonacciString n) :
    ((fibonacciStringDecompEquiv n).symm (.inr z)).val = Fin.cons true (Fin.cons false z.val) := by
  rfl

private def consFalse (n : ℕ) (u : FibonacciString (n + 1)) : FibonacciString (n + 2) :=
  (fibonacciStringDecompEquiv n).symm (.inl u)

private def consTrueFalse (n : ℕ) (z : FibonacciString n) : FibonacciString (n + 2) :=
  (fibonacciStringDecompEquiv n).symm (.inr z)

private lemma consFalse_adj_consFalse {n : ℕ} (u u' : FibonacciString (n + 1)) :
    (fibonacciCube (n + 2)).Adj (consFalse n u) (consFalse n u') ↔
      (fibonacciCube (n + 1)).Adj u u' := by
  simp only [fibonacciCube_adj, hypercubeGraph_adj, consFalse,
    fibonacciStringDecompEquiv_symm_inl_val]
  constructor
  · rintro ⟨i, hne, heq⟩
    cases i using Fin.cases with
    | zero => simp at hne
    | succ k =>
      refine ⟨k, by simpa using hne, fun j hj ↦ ?_⟩
      simpa using heq j.succ (Fin.succ_injective _ |>.ne hj)
  · rintro ⟨i, hne, heq⟩
    refine ⟨i.succ, by simpa using hne, fun j hj ↦ ?_⟩
    cases j using Fin.cases with
    | zero => simp
    | succ k =>
      simpa using heq k (fun h ↦ hj (congrArg Fin.succ h))

private lemma consTrueFalse_adj_consTrueFalse {n : ℕ} (z z' : FibonacciString n) :
    (fibonacciCube (n + 2)).Adj (consTrueFalse n z) (consTrueFalse n z') ↔
      (fibonacciCube n).Adj z z' := by
  simp only [fibonacciCube_adj, hypercubeGraph_adj, consTrueFalse,
    fibonacciStringDecompEquiv_symm_inr_val]
  constructor
  · rintro ⟨i, hne, heq⟩
    cases i using Fin.cases with
    | zero => simp at hne
    | succ k =>
      cases k using Fin.cases with
      | zero => simp at hne
      | succ m =>
        refine ⟨m, by simpa using hne, fun j hj ↦ ?_⟩
        simpa using heq j.succ.succ (fun h ↦ hj (Fin.succ_injective _ (Fin.succ_injective _ h)))
  · rintro ⟨i, hne, heq⟩
    refine ⟨i.succ.succ, by simpa using hne, fun j hj ↦ ?_⟩
    cases j using Fin.cases with
    | zero => simp
    | succ k =>
      cases k using Fin.cases with
      | zero => simp
      | succ m =>
        simpa using heq m (fun h ↦ hj (congrArg (fun x : Fin n ↦ x.succ.succ) h))

private lemma consFalse_adj_consTrueFalse_iff {n : ℕ} (u : FibonacciString (n + 1))
    (z : FibonacciString n) :
    (fibonacciCube (n + 2)).Adj (consFalse n u) (consTrueFalse n z) ↔
      u.val = Fin.cons false z.val := by
  simp only [fibonacciCube_adj, hypercubeGraph_adj, consFalse, consTrueFalse,
    fibonacciStringDecompEquiv_symm_inl_val, fibonacciStringDecompEquiv_symm_inr_val]
  constructor
  · rintro ⟨i, hne, heq⟩
    have hi0 : i = 0 := by
      by_contra hne0
      have h0 := heq 0 (Ne.symm hne0)
      simp at h0
    subst hi0
    ext j
    have hj := heq j.succ (Fin.succ_ne_zero j)
    simpa using hj
  · intro hu
    refine ⟨0, by simp, fun j hj ↦ ?_⟩
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ k => simp [hu]

private lemma eq_consFalse_of_head_false {n : ℕ} (w : FibonacciString (n + 2))
    (hw0 : w.val 0 = false) :
    w = consFalse n ⟨Fin.tail w.val, isFibonacciString_tail w.property⟩ := by
  apply Subtype.ext
  ext i
  cases i using Fin.cases with
  | zero => exact hw0
  | succ j => rfl

private lemma eq_consTrueFalse_of_head_true {n : ℕ} (w : FibonacciString (n + 2))
    (hw0 : w.val 0 = true) :
    w = consTrueFalse n
      ⟨Fin.tail (Fin.tail w.val), isFibonacciString_tail (isFibonacciString_tail w.property)⟩ := by
  apply Subtype.ext
  ext i
  cases i using Fin.cases with
  | zero => exact hw0
  | succ j =>
    cases j using Fin.cases with
    | zero => exact head_one_eq_false_of_head_zero_eq_true w.property hw0
    | succ k => rfl

private lemma adj_consFalse_head_false_of_head_true {n : ℕ} {u : FibonacciString (n + 1)}
    (hu0 : u.val 0 = true) {w : FibonacciString (n + 2)}
    (hadj : (fibonacciCube (n + 2)).Adj (consFalse n u) w) : w.val 0 = false := by
  by_contra hne
  have hw_true : w.val 0 = true := by
    cases h : w.val 0 <;> simp_all
  rw [eq_consTrueFalse_of_head_true w hw_true, consFalse_adj_consTrueFalse_iff] at hadj
  have h0 := congrFun hadj 0
  simp [hu0] at h0

private lemma degree_consFalse_of_head_false {n : ℕ} {u : FibonacciString (n + 1)}
    (hu0 : u.val 0 = false) :
    (fibonacciCube (n + 2)).degree (consFalse n u) = (fibonacciCube (n + 1)).degree u + 1 := by
  classical
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let z0 : FibonacciString n := ⟨Fin.tail u.val, isFibonacciString_tail u.property⟩
  have hu_eq : u.val = Fin.cons false z0.val := by
    ext i
    cases i using Fin.cases with
    | zero => exact hu0
    | succ j => rfl
  let e : ((fibonacciCube (n + 2)).neighborSet (consFalse n u)) ≃
      ((fibonacciCube (n + 1)).neighborSet u) ⊕ Unit :=
    { toFun := fun ⟨w, hw⟩ ↦
        if hw0 : w.val 0 = false then
          .inl ⟨⟨Fin.tail w.val, isFibonacciString_tail w.property⟩, by
            rw [mem_neighborSet, eq_consFalse_of_head_false w hw0, consFalse_adj_consFalse] at hw
            exact hw⟩
        else
          .inr ()
      invFun := fun
        | .inl ⟨u', hu'⟩ => ⟨consFalse n u', (consFalse_adj_consFalse u u').mpr hu'⟩
        | .inr () => ⟨consTrueFalse n z0, (consFalse_adj_consTrueFalse_iff u z0).mpr hu_eq⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        by_cases hw0 : w.val 0 = false
        · simp only [hw0, ↓reduceDIte]
          exact Subtype.ext (eq_consFalse_of_head_false w hw0).symm
        · have hw_true : w.val 0 = true := by
            cases h : w.val 0 <;> simp_all
          simp only [hw0]
          let z' : FibonacciString n :=
            ⟨Fin.tail (Fin.tail w.val), isFibonacciString_tail (isFibonacciString_tail w.property)⟩
          have hw' : w = consTrueFalse n z' := eq_consTrueFalse_of_head_true w hw_true
          rw [mem_neighborSet, hw', consFalse_adj_consTrueFalse_iff] at hw
          have hz' : z' = z0 := by
            ext i
            simpa [z0, Fin.tail] using congrFun hw.symm i.succ
          have hw'' : w = consTrueFalse n z0 := hz' ▸ hw'
          exact Subtype.ext hw''.symm
      right_inv := fun
        | .inl ⟨u', hu'⟩ => by
          have h0 : (consFalse n u').val 0 = false := by simp [consFalse]
          simp only [h0]
          rfl
        | .inr () => by
          have h0 : ¬(consTrueFalse n z0).val 0 = false := by simp [consTrueFalse]
          simp [h0] }
  rw [Fintype.card_congr e, Fintype.card_sum]
  simp

private lemma degree_consFalse_of_head_true {n : ℕ} {u : FibonacciString (n + 1)}
    (hu0 : u.val 0 = true) :
    (fibonacciCube (n + 2)).degree (consFalse n u) = (fibonacciCube (n + 1)).degree u := by
  classical
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let e : ((fibonacciCube (n + 2)).neighborSet (consFalse n u)) ≃
      ((fibonacciCube (n + 1)).neighborSet u) :=
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨⟨Fin.tail w.val, isFibonacciString_tail w.property⟩, by
          have hw0 : w.val 0 = false :=
            adj_consFalse_head_false_of_head_true hu0 ((mem_neighborSet _ _ _).mp hw)
          rw [mem_neighborSet, eq_consFalse_of_head_false w hw0, consFalse_adj_consFalse] at hw
          exact hw⟩
      invFun := fun ⟨u', hu'⟩ ↦ ⟨consFalse n u', (consFalse_adj_consFalse u u').mpr hu'⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        have hw0 : w.val 0 = false :=
          adj_consFalse_head_false_of_head_true hu0 ((mem_neighborSet _ _ _).mp hw)
        exact Subtype.ext (eq_consFalse_of_head_false w hw0).symm
      right_inv := fun ⟨u', hu'⟩ ↦ by
        ext i
        simp [consFalse] }
  exact Fintype.card_congr e

private lemma degree_consTrueFalse {n : ℕ} (z : FibonacciString n) :
    (fibonacciCube (n + 2)).degree (consTrueFalse n z) = (fibonacciCube n).degree z + 1 := by
  classical
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let u0 : FibonacciString (n + 1) :=
      ⟨Fin.cons false z.val, isFibonacciString_cons_false.mpr z.property⟩
  let e : ((fibonacciCube (n + 2)).neighborSet (consTrueFalse n z)) ≃
      ((fibonacciCube n).neighborSet z) ⊕ Unit :=
    { toFun := fun ⟨w, hw⟩ ↦
        if hw0 : w.val 0 = false then
          .inr ()
        else
          .inl ⟨⟨Fin.tail (Fin.tail w.val), isFibonacciString_tail
              (isFibonacciString_tail w.property)⟩, by
            have hw_true : w.val 0 = true := by
              cases h : w.val 0 <;> simp_all
            rw [mem_neighborSet, eq_consTrueFalse_of_head_true w hw_true,
              consTrueFalse_adj_consTrueFalse] at hw
            exact hw⟩
      invFun := fun
        | .inl ⟨z', hz'⟩ => ⟨consTrueFalse n z', (consTrueFalse_adj_consTrueFalse z z').mpr hz'⟩
        | .inr () =>
          ⟨consFalse n u0,
            ((consFalse_adj_consTrueFalse_iff u0 z).mpr rfl).symm⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        by_cases hw0 : w.val 0 = false
        · simp only [hw0, ↓reduceDIte]
          have hw' : w = consFalse n ⟨Fin.tail w.val, isFibonacciString_tail w.property⟩ :=
            eq_consFalse_of_head_false w hw0
          rw [mem_neighborSet, hw', adj_comm, consFalse_adj_consTrueFalse_iff] at hw
          have hu' : (⟨Fin.tail w.val, isFibonacciString_tail w.property⟩ : FibonacciString (n +
              1)) = u0 :=
            Subtype.ext hw
          have hw'' : w = consFalse n u0 := hu' ▸ hw'
          exact Subtype.ext hw''.symm
        · have hw_true : w.val 0 = true := by
            cases h : w.val 0 <;> simp_all
          simp only [hw0]
          exact Subtype.ext (eq_consTrueFalse_of_head_true w hw_true).symm
      right_inv := fun
        | .inl ⟨z', hz'⟩ => by
          have h0 : ¬(consTrueFalse n z').val 0 = false := by simp [consTrueFalse]
          simp only [h0]
          rfl
        | .inr () => by
          have h0 : (consFalse n u0).val 0 = false := by simp [consFalse]
          simp [h0] }
  rw [Fintype.card_congr e, Fintype.card_sum]
  simp

private lemma card_head_false_fibonacciString (n : ℕ) :
    (Finset.univ.filter fun u : FibonacciString (n + 1) ↦ u.val 0 = false).card =
      Nat.fib (n + 2) := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (fibonacciStringHeadZeroEquiv n), card_fibonacciString]

/-- The $0$-dimensional Fibonacci cube `fibonacciCube 0` has `0` edges. -/
@[simp]
theorem card_edgeFinset_fibonacciCube_zero : #(fibonacciCube 0).edgeFinset = 0 := by
  have h : 2 * #(fibonacciCube 0).edgeFinset = 0 := by
    rw [← sum_degrees_eq_twice_card_edges]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [← card_neighborSet_eq_degree, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ (fibonacciCube 0).ne_of_adj hw (Subsingleton.elim v w)⟩
  omega

/-- The $1$-dimensional Fibonacci cube `fibonacciCube 1` has `1` edge. -/
@[simp]
theorem card_edgeFinset_fibonacciCube_one : #(fibonacciCube 1).edgeFinset = 1 := by
  decide

/-- The $2$-dimensional Fibonacci cube `fibonacciCube 2` has `2` edges. -/
@[simp]
theorem card_edgeFinset_fibonacciCube_two : #(fibonacciCube 2).edgeFinset = 2 := by
  decide

/-- Fundamental edge-count recurrence for Fibonacci cubes:
`#(fibonacciCube (n + 2)).edgeFinset` equals
`#(fibonacciCube (n + 1)).edgeFinset + #(fibonacciCube n).edgeFinset + Nat.fib (n + 2)`. -/
theorem card_edgeFinset_fibonacciCube_add_two (n : ℕ) :
    #(fibonacciCube (n + 2)).edgeFinset =
      #(fibonacciCube (n + 1)).edgeFinset + #(fibonacciCube n).edgeFinset + Nat.fib (n + 2) := by
  have hsum :
      ∑ w : FibonacciString (n + 2), (fibonacciCube (n + 2)).degree w =
        (∑ u : FibonacciString (n + 1), (fibonacciCube (n + 2)).degree (consFalse n u)) +
          (∑ z : FibonacciString n, (fibonacciCube (n + 2)).degree (consTrueFalse n z)) := by
    rw [← Equiv.sum_comp (fibonacciStringDecompEquiv n).symm
      (fun w ↦ (fibonacciCube (n + 2)).degree w), Fintype.sum_sum_type]
    rfl
  have hleft :
      ∑ u : FibonacciString (n + 1), (fibonacciCube (n + 2)).degree (consFalse n u) =
        (∑ u : FibonacciString (n + 1), (fibonacciCube (n + 1)).degree u) + Nat.fib (n + 2) := by
    have hpt :
        ∀ u : FibonacciString (n + 1),
          (fibonacciCube (n + 2)).degree (consFalse n u) =
            (fibonacciCube (n + 1)).degree u + (if u.val 0 = false then 1 else 0) := by
      intro u
      cases hu0 : u.val 0
      · simp [degree_consFalse_of_head_false hu0]
      · simp [degree_consFalse_of_head_true hu0]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [card_head_false_fibonacciString]
  have hright :
      ∑ z : FibonacciString n, (fibonacciCube (n + 2)).degree (consTrueFalse n z) =
        (∑ z : FibonacciString n, (fibonacciCube n).degree z) + Nat.fib (n + 2) := by
    simp_rw [degree_consTrueFalse, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_fibonacciString, smul_eq_mul, mul_one]
  rw [sum_degrees_eq_twice_card_edges] at hsum hleft hright
  omega

/-- Closed-form edge identity for Fibonacci cubes:
`5 * #(fibonacciCube n).edgeFinset = n * Nat.fib (n + 1) + 2 * (n + 1) * Nat.fib n`. -/
theorem five_mul_card_edgeFinset_fibonacciCube (n : ℕ) :
    5 * #(fibonacciCube n).edgeFinset = n * Nat.fib (n + 1) + 2 * (n + 1) * Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [card_edgeFinset_fibonacciCube_add_two, Nat.mul_add, Nat.mul_add, ih1, ih0]
    simp only [show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl]
    rw [Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)]
    ring

/-- Exact closed-form edge count of `SimpleGraph.fibonacciCube n`:
`#(fibonacciCube n).edgeFinset = (n * Nat.fib (n + 1) + 2 * (n + 1) * Nat.fib n) / 5`. -/
theorem card_edgeFinset_fibonacciCube (n : ℕ) :
    #(fibonacciCube n).edgeFinset = (n * Nat.fib (n + 1) + 2 * (n + 1) * Nat.fib n) / 5 := by
  rw [← five_mul_card_edgeFinset_fibonacciCube n]
  exact (Nat.mul_div_right _ (by decide)).symm

end DecompositionAndEnumeration

/-! ### 3. Connectivity, Isometric Hamming Metric, Diameter, Bipartiteness, and Median Closure -/

section MetricAndStructure

/-- Every walk in `SimpleGraph.fibonacciCube n` has length at least the Hamming distance between its
endpoints. -/
theorem hammingDist_le_length_walk_fibonacciCube {n : ℕ} {u v : FibonacciString n}
    (w : (fibonacciCube n).Walk u v) : hammingDist u.val v.val ≤ w.length := by
  induction w with
  | nil => simp
  | cons hadj w' ih =>
    calc
      hammingDist _ _ ≤ hammingDist _ _ + hammingDist _ _ := hammingDist_triangle _ _ _
      _ ≤ 1 + w'.length := Nat.add_le_add (fibonacciCube_adj_iff_hammingDist_eq_one.mp hadj).le ih
      _ = (Walk.cons hadj w').length := by simp [Nat.add_comm]

private lemma exists_walk_fibonacciCube_to_le {n : ℕ} :
    ∀ (k : ℕ) (u m : FibonacciString n),
      (∀ i : Fin n, m.val i = true → u.val i = true) →
      hammingDist u.val m.val = k →
      ∃ w : (fibonacciCube n).Walk u m, w.length = k
  | 0, u, m, _, hk => by
    obtain rfl : u = m := Subtype.ext (hammingDist_eq_zero.mp hk)
    exact ⟨.nil, rfl⟩
  | k + 1, u, m, hle, hk => by
    have hpos : 0 < hammingDist u.val m.val := by omega
    obtain ⟨i, hne⟩ := Function.ne_iff.mp (hammingDist_pos.mp hpos)
    have hui : u.val i = true := by
      cases hu : u.val i
      · cases hm : m.val i
        · exact (hne (hu.trans hm.symm)).elim
        · exact (Bool.false_ne_true (hu.symm.trans (hle i hm))).elim
      · rfl
    let z : FibonacciString n := ⟨Function.update u.val i false, u.property.update_false i⟩
    have hadj : (fibonacciCube n).Adj u z := by
      rw [fibonacciCube_adj]
      exact adj_hypercubeGraph_update u.val i (by simp [hui])
    have hle' : ∀ j : Fin n, m.val j = true → z.val j = true := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        have hmi : m.val j = false := by
          cases hm : m.val j <;> simp_all
        exact (Bool.false_ne_true (hmi.symm.trans hj)).elim
      · simpa [z, hji] using hle j hj
    have hfilter : (Finset.univ.filter fun j ↦ z.val j ≠ m.val j) =
        (Finset.univ.filter fun j ↦ u.val j ≠ m.val j).erase i := by
      ext j
      by_cases hji : j = i
      · subst hji
        have hmi : m.val j = false := by
          cases hm : m.val j <;> simp_all
        simp [z, hmi]
      · simp [z, hji]
    have hi : i ∈ Finset.univ.filter fun j ↦ u.val j ≠ m.val j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hcard := Finset.card_erase_add_one hi
    have hdist : hammingDist z.val m.val = k := by
      rw [hammingDist, hfilter]
      rw [hammingDist] at hk
      omega
    obtain ⟨w', hw'⟩ := exists_walk_fibonacciCube_to_le k z m hle' hdist
    exact ⟨.cons hadj w', by simp [hw']⟩

private lemma isFibonacciString_and {n : ℕ} {u v : Fin n → Bool} (hu : IsFibonacciString u) :
    IsFibonacciString (fun i ↦ u i && v i) := by
  intro i hi ⟨h1, h2⟩
  simp only [Bool.and_eq_true] at h1 h2
  exact hu i hi ⟨h1.1, h2.1⟩

private lemma hammingDist_and_add_hammingDist {n : ℕ} (u v : Fin n → Bool) :
    hammingDist u (fun i ↦ u i && v i) + hammingDist v (fun i ↦ u i && v i) =
      hammingDist u v := by
  have hdisj :
      Disjoint (Finset.univ.filter fun i ↦ u i ≠ (u i && v i))
        (Finset.univ.filter fun i ↦ v i ≠ (u i && v i)) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases hu : u i <;> cases hv : v i <;> simp_all
  have hunion :
      (Finset.univ.filter fun i ↦ u i ≠ (u i && v i)) ∪
          (Finset.univ.filter fun i ↦ v i ≠ (u i && v i)) =
        Finset.univ.filter fun i ↦ u i ≠ v i := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hu : u i <;> cases hv : v i <;> simp
  rw [hammingDist, hammingDist, hammingDist, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Between any two Fibonacci strings `u, v : FibonacciString n`, there exists a walk in
`SimpleGraph.fibonacciCube n` of exact length `hammingDist u.1 v.1`. -/
theorem exists_walk_fibonacciCube_length_eq_hammingDist {n : ℕ} (u v : FibonacciString n) :
    ∃ w : (fibonacciCube n).Walk u v, w.length = hammingDist u.val v.val := by
  let m : FibonacciString n := ⟨fun i ↦ u.val i && v.val i, isFibonacciString_and u.property⟩
  have h1 : ∀ i : Fin n, m.val i = true → u.val i = true := fun i hi ↦ by
    simp only [m, Bool.and_eq_true] at hi
    exact hi.1
  have h2 : ∀ i : Fin n, m.val i = true → v.val i = true := fun i hi ↦ by
    simp only [m, Bool.and_eq_true] at hi
    exact hi.2
  obtain ⟨w1, hw1⟩ := exists_walk_fibonacciCube_to_le (hammingDist u.val m.val) u m h1 rfl
  obtain ⟨w2, hw2⟩ := exists_walk_fibonacciCube_to_le (hammingDist v.val m.val) v m h2 rfl
  refine ⟨w1.append w2.reverse, ?_⟩
  rw [Walk.length_append, Walk.length_reverse, hw1, hw2]
  exact hammingDist_and_add_hammingDist u.val v.val

/-- The extended shortest-path distance in `SimpleGraph.fibonacciCube n` equals `hammingDist`. -/
@[simp, grind =]
theorem edist_fibonacciCube {n : ℕ} (u v : FibonacciString n) :
    (fibonacciCube n).edist u v = hammingDist u.val v.val := by
  refine le_antisymm ?_
    (le_iInf fun w ↦ Nat.cast_le.mpr (hammingDist_le_length_walk_fibonacciCube w))
  obtain ⟨w, hw⟩ := exists_walk_fibonacciCube_length_eq_hammingDist u v
  exact (edist_le w).trans_eq (by simp [hw])

/-- Between any two vertices in `SimpleGraph.fibonacciCube n`, there exists a simple path of exact
length `hammingDist u.1 v.1`. -/
theorem exists_path_fibonacciCube_length_eq_hammingDist {n : ℕ} (u v : FibonacciString n) :
    ∃ p : (fibonacciCube n).Walk u v, p.IsPath ∧ p.length = hammingDist u.val v.val := by
  obtain ⟨p, hp⟩ := exists_walk_fibonacciCube_length_eq_hammingDist u v
  have hdist : (fibonacciCube n).dist u v = hammingDist u.val v.val := by
    simp [SimpleGraph.dist]
  exact ⟨p, p.isPath_of_length_eq_dist (hp.trans hdist.symm), hp⟩

private lemma isFibonacciString_even_parity (n : ℕ) :
    IsFibonacciString (fun i : Fin n ↦ decide (i.val % 2 = 0)) := by
  intro i hi ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1 h2
  omega

private lemma isFibonacciString_odd_parity (n : ℕ) :
    IsFibonacciString (fun i : Fin n ↦ decide (i.val % 2 = 1)) := by
  intro i hi ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1 h2
  omega

/-- The alternating Fibonacci string `1010...` of length `n` (`true` at even indices). -/
def fibonacciStringAltEven (n : ℕ) : FibonacciString n :=
  ⟨fun i ↦ decide (i.val % 2 = 0), isFibonacciString_even_parity n⟩

/-- Coordinatewise evaluation of `SimpleGraph.fibonacciStringAltEven`. -/
@[simp, grind =]
theorem fibonacciStringAltEven_val (n : ℕ) (i : Fin n) :
    (fibonacciStringAltEven n).val i = decide (i.val % 2 = 0) := by
  rfl

/-- The alternating Fibonacci string `0101...` of length `n` (`true` at odd indices). -/
def fibonacciStringAltOdd (n : ℕ) : FibonacciString n :=
  ⟨fun i ↦ decide (i.val % 2 = 1), isFibonacciString_odd_parity n⟩

/-- Coordinatewise evaluation of `SimpleGraph.fibonacciStringAltOdd`. -/
@[simp, grind =]
theorem fibonacciStringAltOdd_val (n : ℕ) (i : Fin n) :
    (fibonacciStringAltOdd n).val i = decide (i.val % 2 = 1) := by
  rfl

/-- The extended diameter of `SimpleGraph.fibonacciCube n` is `n`. -/
@[simp]
theorem ediam_fibonacciCube (n : ℕ) : (fibonacciCube n).ediam = n := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · rw [edist_fibonacciCube]
    exact Nat.cast_le.mpr (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n))
  · have hdist : hammingDist (fibonacciStringAltEven n).val (fibonacciStringAltOdd n).val = n := by
      have hfilter :
          (Finset.univ.filter fun i : Fin n ↦
            (fibonacciStringAltEven n).val i ≠ (fibonacciStringAltOdd n).val i) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fibonacciStringAltEven_val,
          fibonacciStringAltOdd_val, ne_eq]
        rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h]
      rw [hammingDist, hfilter, Finset.card_univ, Fintype.card_fin]
    calc
      (n : ℕ∞) = (fibonacciCube n).edist (fibonacciStringAltEven n) (fibonacciStringAltOdd n) := by
        rw [edist_fibonacciCube, hdist]
      _ ≤ (fibonacciCube n).ediam := edist_le_ediam

/-- The diameter of `SimpleGraph.fibonacciCube n` is `n`. -/
@[simp]
theorem diam_fibonacciCube (n : ℕ) : (fibonacciCube n).diam = n := by
  rw [SimpleGraph.diam, ediam_fibonacciCube, ENat.toNat_natCast]

/-- Every Fibonacci cube `SimpleGraph.fibonacciCube n` is bipartite, inherited from
`SimpleGraph.hypercubeGraph n`. -/
theorem isBipartite_fibonacciCube (n : ℕ) : (fibonacciCube n).IsBipartite :=
  (isBipartite_hypercubeGraph n).of_hom (Embedding.induce (fibonacciStringSet n)).toHom

private lemma median3_eq_true_iff (a b c : Bool) :
    Bool.median3 a b c = true ↔
      (a = true ∧ b = true) ∨ (b = true ∧ c = true) ∨ (c = true ∧ a = true) := by
  cases a <;> cases b <;> cases c <;> decide

/-- The set `SimpleGraph.fibonacciStringSet n` is closed under the coordinatewise Boolean median
`Subcube.median`. -/
theorem isMedianClosed_fibonacciStringSet (n : ℕ) :
    Subcube.IsMedianClosed (fibonacciStringSet n) := by
  rw [Subcube.isMedianClosed_iff]
  intro w₁ w₂ w₃ h₁ h₂ h₃
  rw [mem_fibonacciStringSet_iff, isFibonacciString_iff] at h₁ h₂ h₃ ⊢
  intro i hi ⟨hm1, hm2⟩
  simp only [Subcube.median_apply, median3_eq_true_iff] at hm1 hm2
  rcases hm1 with ⟨ha1, hb1⟩ | ⟨hb1, hc1⟩ | ⟨hc1, ha1⟩ <;>
    rcases hm2 with ⟨ha2, hb2⟩ | ⟨hb2, hc2⟩ | ⟨hc2, ha2⟩
  · exact h₁ i hi ⟨ha1, ha2⟩
  · exact h₂ i hi ⟨hb1, hb2⟩
  · exact h₁ i hi ⟨ha1, ha2⟩
  · exact h₂ i hi ⟨hb1, hb2⟩
  · exact h₂ i hi ⟨hb1, hb2⟩
  · exact h₃ i hi ⟨hc1, hc2⟩
  · exact h₁ i hi ⟨ha1, ha2⟩
  · exact h₃ i hi ⟨hc1, hc2⟩
  · exact h₃ i hi ⟨hc1, hc2⟩

/-- Median characterization in `SimpleGraph.fibonacciCube n`: a vertex `z` lies on shortest paths
between all three pairs among `u, v, w` if and only if `z.1 = Subcube.median u.1 v.1 w.1`. -/
theorem mem_hammingInterval_inter_fibonacciCube_iff {n : ℕ} (u v w z : FibonacciString n) :
    ((fibonacciCube n).dist u z + (fibonacciCube n).dist z v = (fibonacciCube n).dist u v ∧
      (fibonacciCube n).dist v z + (fibonacciCube n).dist z w = (fibonacciCube n).dist v w ∧
      (fibonacciCube n).dist w z + (fibonacciCube n).dist z u = (fibonacciCube n).dist w u) ↔
      z.val = Subcube.median u.val v.val w.val := by
  have hdist : ∀ a b : FibonacciString n, (fibonacciCube n).dist a b = hammingDist a.val b.val :=
    fun a b ↦ by simp [SimpleGraph.dist]
  simp only [hdist, eq_comm (a := hammingDist _ _ + hammingDist _ _)]
  rw [← Subcube.mem_hammingInterval_iff, ← Subcube.mem_hammingInterval_iff,
    ← Subcube.mem_hammingInterval_iff]
  exact Subcube.mem_hammingInterval_inter_iff_eq_median u.val v.val w.val z.val

end MetricAndStructure

/-! ### 4. Low-Dimensional Isomorphisms and Concrete Witnesses -/

section Witnesses

/-- The $0$-dimensional Fibonacci cube `fibonacciCube 0` is the edgeless graph on a singleton. -/
theorem fibonacciCube_zero_eq_bot : fibonacciCube 0 = ⊥ := by
  ext u v
  have huv : u = v := Subsingleton.elim u v
  subst huv
  simp

/-- Canonical graph isomorphism `SimpleGraph.fibonacciCube 1 ≃g SimpleGraph.pathGraph 2`
($\Gamma_1 \simeq_g P_2$). -/
def fibonacciCubeOneIsoPathGraphTwo : fibonacciCube 1 ≃g pathGraph 2 where
  toFun w := if w.val 0 = false then 0 else 1
  invFun k := ⟨fun _ ↦ if k = 0 then false else true, isFibonacciString_one_len _⟩
  left_inv w := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    cases hw : w.val 0 <;> simp [hw]
  right_inv k := by
    fin_cases k <;> simp
  map_rel_iff' {u v} := by
    rw [pathGraph_two_eq_top, top_adj, fibonacciCube_adj_iff_hammingDist_eq_one, hammingDist,
      Finset.card_filter, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    cases hu : u.val 0 <;> cases hv : v.val 0 <;> simp [hu, hv]

/-- Evaluation of `SimpleGraph.fibonacciCubeOneIsoPathGraphTwo`. -/
@[simp, grind =]
theorem fibonacciCubeOneIsoPathGraphTwo_apply (w : FibonacciString 1) :
    fibonacciCubeOneIsoPathGraphTwo w = if w.val 0 = false then 0 else 1 := by
  rfl

/-- Inverse evaluation of `SimpleGraph.fibonacciCubeOneIsoPathGraphTwo`. -/
@[simp, grind =]
theorem fibonacciCubeOneIsoPathGraphTwo_symm_apply (k : Fin 2) :
    (fibonacciCubeOneIsoPathGraphTwo.symm k).val = fun _ ↦ if k = 0 then false else true := by
  rfl

private def fibTwoWord : Fin 3 → Fin 2 → Bool
  | 0 => ![true, false]
  | 1 => ![false, false]
  | 2 => ![false, true]

private lemma isFibonacciString_fibTwoWord (k : Fin 3) : IsFibonacciString (fibTwoWord k) := by
  rw [isFibonacciString_iff_castSucc]
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  fin_cases k <;> simp [fibTwoWord]

private def fibTwoToFinThree (w : FibonacciString 2) : Fin 3 :=
  if w.val 0 then 0 else if w.val 1 then 2 else 1

/-- Canonical graph isomorphism `SimpleGraph.fibonacciCube 2 ≃g SimpleGraph.pathGraph 3`
($\Gamma_2 \simeq_g P_3$), ordering vertices as `10 — 00 — 01`. -/
def fibonacciCubeTwoIsoPathGraphThree : fibonacciCube 2 ≃g pathGraph 3 where
  toFun := fibTwoToFinThree
  invFun k := ⟨fibTwoWord k, isFibonacciString_fibTwoWord k⟩
  left_inv w := by
    have hnot : ¬(w.val 0 = true ∧ w.val 1 = true) :=
      (isFibonacciString_iff_castSucc.mp w.property) 0
    ext i
    cases h0 : w.val 0 <;> cases h1 : w.val 1
    · fin_cases i <;> simp [fibTwoToFinThree, fibTwoWord, h0, h1]
    · fin_cases i <;> simp [fibTwoToFinThree, fibTwoWord, h0, h1]
    · fin_cases i <;> simp [fibTwoToFinThree, fibTwoWord, h0, h1]
    · exact (hnot ⟨h0, h1⟩).elim
  right_inv k := by
    fin_cases k <;> rfl
  map_rel_iff' {u v} := by
    have hu : ¬(u.val 0 = true ∧ u.val 1 = true) :=
      (isFibonacciString_iff_castSucc.mp u.property) 0
    have hv : ¬(v.val 0 = true ∧ v.val 1 = true) :=
      (isFibonacciString_iff_castSucc.mp v.property) 0
    rw [pathGraph_adj, fibonacciCube_adj_iff_hammingDist_eq_one, hammingDist,
      Finset.card_filter, Fin.sum_univ_two]
    cases hu0 : u.val 0 <;> cases hu1 : u.val 1 <;>
      cases hv0 : v.val 0 <;> cases hv1 : v.val 1 <;>
      simp_all [fibTwoToFinThree]

/-- Evaluation of `SimpleGraph.fibonacciCubeTwoIsoPathGraphThree`. -/
@[simp, grind =]
theorem fibonacciCubeTwoIsoPathGraphThree_apply (w : FibonacciString 2) :
    fibonacciCubeTwoIsoPathGraphThree w = if w.val 0 then 0 else if w.val 1 then 2 else 1 := by
  rfl

/-- Inverse evaluation of `SimpleGraph.fibonacciCubeTwoIsoPathGraphThree`. -/
@[simp, grind =]
theorem fibonacciCubeTwoIsoPathGraphThree_symm_apply (k : Fin 3) :
    (fibonacciCubeTwoIsoPathGraphThree.symm k).val =
      match k with
      | 0 => ![true, false]
      | 1 => ![false, false]
      | 2 => ![false, true] := by
  fin_cases k <;> rfl

/-- **Positive `[Nontrivial]` adjacency witness**: in `SimpleGraph.fibonacciCube 2`, the words
`00` and `01` are adjacent. -/
theorem adj_fibonacciCube_two_zero_zero_zero_one :
    (fibonacciCube 2).Adj (fibonacciStringZero 2) (fibonacciStringAltOdd 2) := by
  rw [fibonacciCube_adj_iff_hammingDist_eq_one, hammingDist, Finset.card_filter, Fin.sum_univ_two]
  simp

/-- **Negative `[Nontrivial]` non-adjacency witness**: in `SimpleGraph.fibonacciCube 2`, the
distinct vertices `01` and `10` are not adjacent. -/
theorem not_adj_fibonacciCube_two_zero_one_one_zero :
    fibonacciStringAltOdd 2 ≠ fibonacciStringAltEven 2 ∧
      ¬(fibonacciCube 2).Adj (fibonacciStringAltOdd 2) (fibonacciStringAltEven 2) := by
  have h0 : (fibonacciStringAltOdd 2).val 0 ≠ (fibonacciStringAltEven 2).val 0 := by simp
  refine ⟨fun h ↦ h0 (congrArg (fun x : FibonacciString 2 ↦ x.val 0) h), ?_⟩
  rw [fibonacciCube_adj_iff_hammingDist_eq_one, hammingDist, Finset.card_filter, Fin.sum_univ_two]
  simp

/-- In `SimpleGraph.fibonacciCube 2`, the shortest-path distance between `01` and `10` equals `2`.
-/
theorem dist_fibonacciCube_two_zero_one_one_zero :
    (fibonacciCube 2).dist (fibonacciStringAltOdd 2) (fibonacciStringAltEven 2) = 2 := by
  have hdist : (fibonacciCube 2).dist (fibonacciStringAltOdd 2) (fibonacciStringAltEven 2) =
      hammingDist (fibonacciStringAltOdd 2).val (fibonacciStringAltEven 2).val := by
    simp [SimpleGraph.dist]
  rw [hdist, hammingDist, Finset.card_filter, Fin.sum_univ_two]
  simp

/-- `SimpleGraph.fibonacciCube 2` is non-empty (has edges). -/
theorem fibonacciCube_two_ne_bot : fibonacciCube 2 ≠ ⊥ := by
  intro h
  have hadj := adj_fibonacciCube_two_zero_zero_zero_one
  rw [h] at hadj
  exact hadj

/-- `SimpleGraph.fibonacciCube 2` is not a complete graph (`P_3 ≠ K_3`). -/
theorem fibonacciCube_two_ne_top : fibonacciCube 2 ≠ ⊤ :=
  ne_top_iff_exists_not_adj.mpr
    ⟨fibonacciStringAltOdd 2, fibonacciStringAltEven 2,
      not_adj_fibonacciCube_two_zero_one_one_zero.1,
      not_adj_fibonacciCube_two_zero_one_one_zero.2⟩

/-- **Negative membership witness**: the all-`true` word of length `2` is not a Fibonacci string.
-/
theorem not_isFibonacciString_two_true : ¬IsFibonacciString (fun _ : Fin 2 ↦ true) := by
  decide

/-- Concrete vertex-count evaluation: `Fintype.card (FibonacciString 4) = 8`. -/
theorem card_fibonacciString_four : Fintype.card (FibonacciString 4) = 8 := by
  rw [card_fibonacciString]
  decide

/-- Concrete edge-count evaluation: `#(fibonacciCube 4).edgeFinset = 10`. -/
theorem card_edgeFinset_fibonacciCube_four : #(fibonacciCube 4).edgeFinset = 10 := by
  rw [card_edgeFinset_fibonacciCube]
  decide

end Witnesses

end SimpleGraph
