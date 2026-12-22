module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Basic

import Mathlib.Data.Fintype.BigOperators

/-!
# De Bruijn Digraphs and the Sliding-Window Walk Bijection

This module formalizes the `k`-dimensional de Bruijn digraph `deBruijnDigraph α k` over an
arbitrary alphabet `α` (`Digraph (DeBruijnVertex α k)` and `Quiver (DeBruijnVertex α k)`) and
constructs the canonical sliding-window bijection `deBruijnWalkEquiv` between finite words of
length `k + m` (`k ≥ 1`) and directed walks of `m` edges (`m + 1` vertices) in the `k`-dimensional
de Bruijn digraph.

## Main declarations

- `DeBruijnVertex`, `DeBruijnVertex.equivTuple`:
  vertex type of exact-length-`k` words over `α` and its canonical equivalence with `Fin k → α`,
  inducing `Fintype (DeBruijnVertex α k)` with cardinality `Fintype.card α ^ k`.
- `DeBruijnAdj`, `deBruijnDigraph`, `DeBruijnVertex.instQuiver`:
  directed shift adjacency in dimension `k`, the canonical `Digraph (DeBruijnVertex α k)` carrier,
  and the `Quiver (DeBruijnVertex α k)` instance.
- `IsDeBruijnWalk`, `DeBruijnWalk`:
  directed walks of `m` edges (`m + 1` vertices) in `deBruijnDigraph α k`.
- `List.wordToDeBruijnVertices`, `List.wordToDeBruijnWalk`, `List.deBruijnVerticesToWord`,
  `List.deBruijnWalkToWord`, `List.deBruijnWalkEquiv`, `List.infix_deBruijnWalkToWord_iff_mem`:
  sliding-window extraction, word reconstruction, their mutual equivalence for `k ≥ 1`, and the
  characterization of length-`k` factors of the reconstructed word as visited vertices.

## References

* Victoria Horan, *On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs*,
  arXiv:1508.00403 (2015) (source licensed under CC0 1.0).
-/

@[expose] public section

section DeBruijnDigraph

variable {α : Type*}

/-- Vertex type of the `k`-dimensional de Bruijn digraph over an alphabet `α`, consisting of
finite words `w : List α` of exact length `k`. -/
def DeBruijnVertex (α : Type*) (k : ℕ) : Type _ :=
  { w : List α // w.length = k }

namespace DeBruijnVertex

/-- Constructor for `DeBruijnVertex α k` from a word `w : List α` of length `k`. -/
def mk {k : ℕ} (w : List α) (hw : w.length = k) : DeBruijnVertex α k :=
  ⟨w, hw⟩

/-- Underlying word `List α` of a vertex in `DeBruijnVertex α k`. -/
def val {k : ℕ} (u : DeBruijnVertex α k) : List α :=
  Subtype.val u

@[simp, grind =]
lemma length_val {k : ℕ} (u : DeBruijnVertex α k) : u.val.length = k :=
  u.property

@[ext]
lemma ext {k : ℕ} {u v : DeBruijnVertex α k} (h : u.val = v.val) : u = v :=
  Subtype.ext h

@[simp, grind =]
lemma val_mk {k : ℕ} (w : List α) (hw : w.length = k) : (mk w hw).val = w :=
  rfl

@[simp, grind =]
lemma mk_val {k : ℕ} (u : DeBruijnVertex α k) : mk u.val u.length_val = u :=
  rfl

/-- Decidable equality on `DeBruijnVertex α k` induced by decidable equality on `α`. -/
instance instDecidableEq [DecidableEq α] (k : ℕ) : DecidableEq (DeBruijnVertex α k) :=
  fun u v ↦ decidable_of_iff (u.val = v.val) DeBruijnVertex.ext_iff.symm

/-- Canonical equivalence between `DeBruijnVertex α k` and `k`-tuples `Fin k → α` via
`List.ofFn`. -/
def equivTuple (α : Type*) (k : ℕ) : DeBruijnVertex α k ≃ (Fin k → α) where
  toFun u i := u.val[i.val]'(by rw [u.length_val]; exact i.isLt)
  invFun f := mk (List.ofFn f) List.length_ofFn
  left_inv u := by exact ext <| List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  right_inv f := by exact funext fun i ↦ by simp

@[simp, grind =]
lemma equivTuple_apply {k : ℕ} (u : DeBruijnVertex α k) (i : Fin k) :
    equivTuple α k u i = u.val[i.val]'(by rw [u.length_val]; exact i.isLt) :=
  rfl

@[simp, grind =]
lemma equivTuple_symm_apply {k : ℕ} (f : Fin k → α) :
    (equivTuple α k).symm f = mk (List.ofFn f) List.length_ofFn :=
  rfl

/-- Finite vertex set instance on `DeBruijnVertex α k` over a finite alphabet `α`. -/
instance instFintype [Fintype α] (k : ℕ) : Fintype (DeBruijnVertex α k) :=
  Fintype.ofEquiv (Fin k → α) (equivTuple α k).symm

/-- Over a finite alphabet `α`, `DeBruijnVertex α k` has cardinality `Fintype.card α ^ k`. -/
@[simp]
lemma card [Fintype α] (k : ℕ) :
    Fintype.card (DeBruijnVertex α k) = Fintype.card α ^ k := by
  rw [Fintype.ofEquiv_card (equivTuple α k).symm, Fintype.card_fun, Fintype.card_fin]

end DeBruijnVertex

/-- Directed shift adjacency in the `k`-dimensional de Bruijn digraph over `α`: there is a
directed arc from `u` to `v` if `u.val = a :: x` and `v.val = x ++ [b]` for some `x : List α`
and letters `a b : α`. -/
def DeBruijnAdj {k : ℕ} (u v : DeBruijnVertex α k) : Prop :=
  ∃ (x : List α) (a b : α), u.val = a :: x ∧ v.val = x ++ [b]

/-- Definitional unfolding of `DeBruijnAdj u v` as a directed shift `u.val = a :: x` and
`v.val = x ++ [b]`. -/
@[simp, grind =]
lemma deBruijnAdj_iff {k : ℕ} {u v : DeBruijnVertex α k} :
    DeBruijnAdj u v ↔ ∃ (x : List α) (a b : α), u.val = a :: x ∧ v.val = x ++ [b] :=
  Iff.rfl

/-- The `k`-dimensional de Bruijn digraph `B(α, k)` as a canonical `Digraph` on
`DeBruijnVertex α k`. -/
def deBruijnDigraph (α : Type*) (k : ℕ) : Digraph (DeBruijnVertex α k) where
  Adj := DeBruijnAdj

/-- Adjacency in `deBruijnDigraph α k` coincides with `DeBruijnAdj`. -/
@[simp, grind =]
lemma deBruijnDigraph_adj {k : ℕ} (u v : DeBruijnVertex α k) :
    (deBruijnDigraph α k).Adj u v ↔ DeBruijnAdj u v :=
  Iff.rfl

namespace DeBruijnVertex

/-- `Quiver` instance on `DeBruijnVertex α k` whose arrows are `PLift (DeBruijnAdj u v)`. -/
instance instQuiver (α : Type*) (k : ℕ) : Quiver (DeBruijnVertex α k) where
  Hom u v := PLift (DeBruijnAdj u v)

end DeBruijnVertex

/-- Shift characterization of `DeBruijnAdj` for `k ≥ 1`: there is a directed arc from `u` to `v`
if and only if deleting the first letter of `u` yields the length-`(k - 1)` prefix of `v`. -/
lemma deBruijnAdj_iff_drop_eq_take {k : ℕ} (hk : 1 ≤ k) {u v : DeBruijnVertex α k} :
    DeBruijnAdj u v ↔ u.val.drop 1 = v.val.take (k - 1) := by
  constructor
  · rintro ⟨x, a, b, hu, hv⟩
    have hx : x.length = k - 1 := by
      have h := u.length_val
      rw [hu, List.length_cons] at h
      omega
    rw [hu, hv, List.drop_succ_cons, List.drop_zero, ← hx, List.take_left]
  · intro heq
    have hu_pos : 0 < u.val.length := by rw [u.length_val]; omega
    rcases hu_eq : u.val with _ | ⟨a, x⟩
    · rw [hu_eq, List.length_nil] at hu_pos; omega
    · have hv_split : v.val = v.val.take (k - 1) ++ v.val.drop (k - 1) :=
        (List.take_append_drop (k - 1) v.val).symm
      have hdrop_len : (v.val.drop (k - 1)).length = 1 := by
        simp only [List.length_drop, v.length_val]; omega
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hdrop_len
      refine ⟨x, a, b, hu_eq, ?_⟩
      rw [hu_eq] at heq
      simp only [List.drop_succ_cons, List.drop_zero] at heq
      rw [hv_split, ← heq, hb]

private lemma not_deBruijnAdj_zero (u v : DeBruijnVertex α 0) : ¬ DeBruijnAdj u v := by
  rintro ⟨x, a, _, hu, _⟩
  have h := u.length_val
  rw [hu, List.length_cons] at h
  omega

/-- Decidability of `DeBruijnAdj` when `α` has decidable equality. -/
instance instDecidableRelDeBruijnAdj [DecidableEq α] {k : ℕ} :
    DecidableRel (DeBruijnAdj (α := α) (k := k)) :=
  fun u v ↦ match k, u, v with
  | 0, u, v => isFalse (by exact not_deBruijnAdj_zero u v)
  | k' + 1, _, _ => decidable_of_iff _ (deBruijnAdj_iff_drop_eq_take (Nat.succ_pos k')).symm

/-- Non-vacuity witness: `[0, 1]` has a directed arc to `[1, 0]` in `B(Fin 2, 2)`. -/
lemma isDeBruijnAdj_zero_one_one_zero :
    DeBruijnAdj (DeBruijnVertex.mk ([0, 1] : List (Fin 2)) rfl)
      (DeBruijnVertex.mk [1, 0] rfl) :=
  ⟨[1], 0, 0, rfl, rfl⟩

/-- Non-tautology witness: `[0, 0]` has no directed arc to `[1, 0]` in `B(Fin 2, 2)`. -/
lemma not_isDeBruijnAdj_zero_zero_one_zero :
    ¬ DeBruijnAdj (DeBruijnVertex.mk ([0, 0] : List (Fin 2)) rfl)
      (DeBruijnVertex.mk [1, 0] rfl) := by
  rw [deBruijnAdj_iff_drop_eq_take (by decide)]
  decide

/-- A vertex list `W : List (DeBruijnVertex α k)` is a directed walk of `m` edges in
`deBruijnDigraph α k` if `W` consists of `m + 1` vertices and consecutive vertices satisfy
`DeBruijnAdj`. -/
def IsDeBruijnWalk {k : ℕ} (m : ℕ) (W : List (DeBruijnVertex α k)) : Prop :=
  W.length = m + 1 ∧ W.IsChain DeBruijnAdj

/-- Definitional characterization of `IsDeBruijnWalk m W`: `W` has `m + 1` vertices and forms a
`DeBruijnAdj`-chain. -/
@[simp, grind =]
lemma isDeBruijnWalk_iff {k : ℕ} {m : ℕ} {W : List (DeBruijnVertex α k)} :
    IsDeBruijnWalk m W ↔ W.length = m + 1 ∧ W.IsChain DeBruijnAdj :=
  Iff.rfl

/-- Type of directed walks of `m` edges (`m + 1` vertices) in `deBruijnDigraph α k`. -/
abbrev DeBruijnWalk (α : Type*) (k m : ℕ) : Type _ :=
  { W : List (DeBruijnVertex α k) // IsDeBruijnWalk m W }

/-- Non-vacuity witness: `[[0, 1], [1, 0]]` is a directed walk of `1` edge in `B(Fin 2, 2)`. -/
lemma isDeBruijnWalk_zero_one_zero :
    IsDeBruijnWalk 1
      ([DeBruijnVertex.mk [0, 1] rfl, DeBruijnVertex.mk [1, 0] rfl] :
        List (DeBruijnVertex (Fin 2) 2)) :=
  ⟨rfl, List.IsChain.cons_cons isDeBruijnAdj_zero_one_one_zero (List.IsChain.singleton _)⟩

/-- Non-tautology witness: the empty vertex list `[]` is not a directed walk of `0` edges. -/
lemma not_isDeBruijnWalk_nil :
    ¬ IsDeBruijnWalk 0 ([] : List (DeBruijnVertex (Fin 2) 2)) := by
  intro h
  have h1 := h.1
  simp only [List.length_nil] at h1
  omega

end DeBruijnDigraph

namespace List

section DeBruijnWalkWordMaps

variable {α : Type*}

private lemma length_take_drop_of_mem_range {k m i : ℕ} {w : List α} (hw : w.length = k + m)
    (hi : i ∈ range (m + 1)) : ((w.drop i).take k).length = k := by
  rw [mem_range] at hi
  rw [length_take_of_le]
  simp only [length_drop, hw]
  omega

/-- Sequence of `m + 1` length-`k` sliding-window vertices extracted from a word `w : List α` of
length `k + m`. -/
def wordToDeBruijnVertices {k m : ℕ} (w : List α) (hw : w.length = k + m) :
    List (DeBruijnVertex α k) :=
  (range (m + 1)).attach.map fun ⟨i, hi⟩ ↦
    DeBruijnVertex.mk ((w.drop i).take k) (by exact length_take_drop_of_mem_range hw hi)

lemma wordToDeBruijnVertices_def {k m : ℕ} (w : List α) (hw : w.length = k + m) :
    wordToDeBruijnVertices w hw =
      (range (m + 1)).attach.map fun ⟨i, hi⟩ ↦
        DeBruijnVertex.mk ((w.drop i).take k)
          (by exact length_take_drop_of_mem_range hw hi) :=
  rfl

@[simp, grind =]
lemma length_wordToDeBruijnVertices {k m : ℕ} (w : List α) (hw : w.length = k + m) :
    (wordToDeBruijnVertices w hw).length = m + 1 := by
  simp only [wordToDeBruijnVertices, length_map, length_attach, length_range]

@[simp, grind =]
lemma getElem_wordToDeBruijnVertices {k m : ℕ} (w : List α) (hw : w.length = k + m)
    (i : ℕ) (hi : i < (wordToDeBruijnVertices w hw).length) :
    ((wordToDeBruijnVertices w hw)[i]'hi).val = (w.drop i).take k := by
  simp only [wordToDeBruijnVertices, getElem_map, getElem_attach, getElem_range,
    DeBruijnVertex.val_mk]

/-- For `k ≥ 1`, the sliding windows of any word `w` of length `k + m` form a directed walk of `m`
edges in `deBruijnDigraph α k`. -/
lemma isDeBruijnWalk_wordToDeBruijnVertices {k m : ℕ} (hk : 1 ≤ k)
    (w : List α) (hw : w.length = k + m) :
    IsDeBruijnWalk m (wordToDeBruijnVertices w hw) := by
  refine ⟨length_wordToDeBruijnVertices w hw, ?_⟩
  rw [isChain_iff_getElem]
  intro i hi
  rw [deBruijnAdj_iff_drop_eq_take hk, getElem_wordToDeBruijnVertices,
    getElem_wordToDeBruijnVertices]
  rw [length_wordToDeBruijnVertices] at hi
  have h1 : ((w.drop i).take k).drop 1 = (w.drop (i + 1)).take (k - 1) := by
    have hdrop_eq : w.drop i = w[i]'(by omega) :: w.drop (i + 1) :=
      drop_eq_getElem_cons (by omega)
    rcases k with _ | k'
    · omega
    · simp only [hdrop_eq, take_succ_cons, drop_succ_cons, drop_zero, Nat.add_sub_cancel]
  have h2 : ((w.drop (i + 1)).take k).take (k - 1) = (w.drop (i + 1)).take (k - 1) := by
    rw [take_take, Nat.min_eq_left (by omega)]
  rw [h1, h2]

/-- Forward map sending a word `w` of length `k + m` (`k ≥ 1`) to its sliding-window walk of `m`
edges in `deBruijnDigraph α k`. -/
def wordToDeBruijnWalk {k m : ℕ} (hk : 1 ≤ k) (w : { w : List α // w.length = k + m }) :
    DeBruijnWalk α k m :=
  ⟨wordToDeBruijnVertices w.val w.property,
    isDeBruijnWalk_wordToDeBruijnVertices hk w.val w.property⟩

@[simp, grind =]
lemma wordToDeBruijnWalk_val {k m : ℕ} (hk : 1 ≤ k)
    (w : { w : List α // w.length = k + m }) :
    (wordToDeBruijnWalk hk w).val = wordToDeBruijnVertices w.val w.property :=
  rfl

/-- Reconstruction of a finite word from a vertex list in `DeBruijnVertex α k` by concatenating the
initial vertex with the terminal letters (`drop (k - 1)`) of all subsequent vertices. -/
def deBruijnVerticesToWord {k : ℕ} : List (DeBruijnVertex α k) → List α
  | [] => []
  | u :: rest => u.val ++ (rest.map fun v ↦ v.val.drop (k - 1)).flatten

lemma deBruijnVerticesToWord_def {k : ℕ} (W : List (DeBruijnVertex α k)) :
    deBruijnVerticesToWord W =
      match W with
      | [] => []
      | u :: rest => u.val ++ (rest.map fun v ↦ v.val.drop (k - 1)).flatten := by
  rcases W with _ | ⟨u, rest⟩ <;> rfl

@[simp, grind =]
lemma deBruijnVerticesToWord_nil {k : ℕ} :
    deBruijnVerticesToWord ([] : List (DeBruijnVertex α k)) = [] :=
  rfl

@[simp, grind =]
lemma deBruijnVerticesToWord_cons {k : ℕ} (u : DeBruijnVertex α k)
    (rest : List (DeBruijnVertex α k)) :
    deBruijnVerticesToWord (u :: rest) =
      u.val ++ (rest.map fun v ↦ v.val.drop (k - 1)).flatten :=
  rfl

/-- For `k ≥ 1`, reconstructing a word from a directed walk of `m` edges yields a word of length
`k + m`. -/
lemma _root_.IsDeBruijnWalk.length_deBruijnVerticesToWord {k m : ℕ} (hk : 1 ≤ k)
    {W : List (DeBruijnVertex α k)} (hW : IsDeBruijnWalk m W) :
    (deBruijnVerticesToWord W).length = k + m := by
  rcases W with _ | ⟨u, rest⟩
  · have hlen := hW.1
    simp only [length_nil] at hlen
    omega
  · have hlen' : rest.length = m := by
      have hlen := hW.1
      simp only [length_cons] at hlen
      omega
    simp only [deBruijnVerticesToWord_cons, length_append, u.length_val]
    have hflat : ((rest.map fun v : DeBruijnVertex α k ↦ v.val.drop (k - 1)).flatten).length =
        rest.length := by
      clear hW hlen' u
      induction rest with
      | nil => rfl
      | cons v vs ih =>
        simp only [map_cons, flatten_cons, length_append, length_drop, v.length_val, ih,
          length_cons]
        omega
    rw [hflat, hlen']

/-- Inverse map reconstructing a word of length `k + m` from a directed walk in
`DeBruijnWalk α k m`. -/
def deBruijnWalkToWord {k m : ℕ} (hk : 1 ≤ k) (W : DeBruijnWalk α k m) :
    { w : List α // w.length = k + m } :=
  ⟨deBruijnVerticesToWord W.val, W.property.length_deBruijnVerticesToWord hk⟩

@[simp, grind =]
lemma deBruijnWalkToWord_val {k m : ℕ} (hk : 1 ≤ k) (W : DeBruijnWalk α k m) :
    (deBruijnWalkToWord hk W).val = deBruijnVerticesToWord W.val :=
  rfl

/-- Stepwise unfolding of `deBruijnVerticesToWord` along a directed de Bruijn edge `u → v`. -/
lemma deBruijnVerticesToWord_step {k : ℕ} (hk : 1 ≤ k)
    {u v : DeBruijnVertex α k} (huv : DeBruijnAdj u v) (rest : List (DeBruijnVertex α k)) :
    deBruijnVerticesToWord (u :: v :: rest) =
      u.val.take 1 ++ deBruijnVerticesToWord (v :: rest) := by
  simp only [deBruijnVerticesToWord_cons, map_cons, flatten_cons, ← append_assoc]
  congr 1
  have hu_split : u.val = u.val.take 1 ++ u.val.drop 1 := (take_append_drop 1 u.val).symm
  have hv_split : v.val = v.val.take (k - 1) ++ v.val.drop (k - 1) :=
    (take_append_drop (k - 1) v.val).symm
  rw [deBruijnAdj_iff_drop_eq_take hk] at huv
  conv_lhs => rw [hu_split, append_assoc, huv, ← hv_split]

private lemma drop_deBruijnVerticesToWord {k : ℕ} (hk : 1 ≤ k) :
    ∀ (W : List (DeBruijnVertex α k)), W.IsChain DeBruijnAdj →
      ∀ (i : ℕ), i < W.length →
        (deBruijnVerticesToWord W).drop i = deBruijnVerticesToWord (W.drop i)
  | [], _, _, hi => by simp only [length_nil, Nat.not_lt_zero] at hi
  | [_], _, i, hi => by
    have hi0 : i = 0 := by simp only [length_singleton] at hi; omega
    subst hi0; rfl
  | _ :: _ :: _, _, 0, _ => rfl
  | u :: v :: rest, hchain, i + 1, hi => by
    obtain ⟨huv, hrest⟩ := isChain_cons_cons.mp hchain
    have hu1 : (u.val.take 1).length = 1 := length_take_of_le (by rw [u.length_val]; exact hk)
    rw [deBruijnVerticesToWord_step hk huv rest, drop_succ_cons, Nat.add_comm i 1, ← drop_drop,
      drop_left' hu1]
    exact drop_deBruijnVerticesToWord hk (v :: rest) hrest i (Nat.lt_of_succ_lt_succ hi)

/-- Along any `DeBruijnAdj`-chain `W`, the `i`-th length-`k` sliding window of
`deBruijnVerticesToWord W` recovers `W[i].val`. -/
lemma drop_take_deBruijnVerticesToWord {k : ℕ} (hk : 1 ≤ k)
    (W : List (DeBruijnVertex α k)) (hchain : W.IsChain DeBruijnAdj)
    (i : ℕ) (hi : i < W.length) :
    ((deBruijnVerticesToWord W).drop i).take k = W[i].val := by
  rw [drop_deBruijnVerticesToWord hk W hchain i hi, drop_eq_getElem_cons hi,
    deBruijnVerticesToWord_cons]
  exact take_left' W[i].length_val

/-- Along any `DeBruijnAdj`-chain `W`, the `i`-th length-`(k + 1)` sliding window of
`deBruijnVerticesToWord W` equals `W[i].val ++ W[i + 1].val.drop (k - 1)`. -/
lemma drop_take_succ_deBruijnVerticesToWord {k : ℕ} (hk : 1 ≤ k)
    (W : List (DeBruijnVertex α k)) (hchain : W.IsChain DeBruijnAdj)
    (i : ℕ) (hi : i + 1 < W.length) :
    ((deBruijnVerticesToWord W).drop i).take (k + 1) =
      W[i].val ++ W[i + 1].val.drop (k - 1) := by
  rw [drop_deBruijnVerticesToWord hk W hchain i (by omega), drop_eq_getElem_cons (by omega),
    drop_eq_getElem_cons hi, deBruijnVerticesToWord_cons, map_cons, flatten_cons, ← append_assoc]
  exact take_left' (by simp only [length_append, length_drop, DeBruijnVertex.length_val]; omega)

end DeBruijnWalkWordMaps

section SlidingWindowBijection

variable {α : Type*}

private lemma deBruijnVerticesToWord_wordToDeBruijnVertices {k m : ℕ} (hk : 1 ≤ k)
    (w : List α) (hw : w.length = k + m) :
    deBruijnVerticesToWord (wordToDeBruijnVertices w hw) = w := by
  induction m generalizing w with
  | zero =>
    have hlen1 : (wordToDeBruijnVertices w hw).length = 1 := length_wordToDeBruijnVertices w hw
    obtain ⟨u, hu⟩ := length_eq_one_iff.mp hlen1
    have hu0 : u.val = w := by
      have hget := getElem_wordToDeBruijnVertices w hw 0 (by rw [hlen1]; exact Nat.zero_lt_one)
      simp only [hu, getElem_cons_zero, drop_zero] at hget
      rw [hget]
      exact take_of_length_le (by omega)
    rw [hu, deBruijnVerticesToWord_cons, map_nil, flatten_nil, append_nil, hu0]
  | succ m ih =>
    have hw_pos : 0 < w.length := by omega
    rcases w with _ | ⟨a, w'⟩
    · simp only [length_nil] at hw_pos; omega
    · have hw' : w'.length = k + m := by simp only [length_cons] at hw; omega
      have htail : wordToDeBruijnVertices (a :: w') hw =
          DeBruijnVertex.mk ((a :: w').take k)
            (length_take_of_le (by simp only [length_cons]; omega)) ::
            wordToDeBruijnVertices w' hw' := by
        apply ext_getElem
        · simp only [length_wordToDeBruijnVertices, length_cons]
        · intro i hi1 _
          ext1
          rcases i with _ | i
          · rw [getElem_wordToDeBruijnVertices (a :: w') hw 0 hi1]
            simp only [drop_zero, getElem_cons_zero, DeBruijnVertex.val_mk]
          · rw [getElem_wordToDeBruijnVertices (a :: w') hw (i + 1) hi1]
            simp only [getElem_cons_succ, drop_succ_cons]
            rw [length_wordToDeBruijnVertices] at hi1
            exact (getElem_wordToDeBruijnVertices w' hw' i
              (by rw [length_wordToDeBruijnVertices]; omega)).symm
      have hwalk := (isDeBruijnWalk_wordToDeBruijnVertices hk (a :: w') hw).2
      rw [htail] at hwalk ⊢
      have hlen_w' : (wordToDeBruijnVertices w' hw').length = m + 1 :=
        length_wordToDeBruijnVertices w' hw'
      rcases hlist : wordToDeBruijnVertices w' hw' with _ | ⟨v, rest⟩
      · rw [hlist, length_nil] at hlen_w'; omega
      · rw [hlist] at hwalk
        obtain ⟨hadj, _⟩ := isChain_cons_cons.mp hwalk
        rw [deBruijnVerticesToWord_step hk hadj rest, ← hlist, ih w' hw']
        have htake1 : ((a :: w').take k).take 1 = [a] := by
          rcases k with _ | k'
          · omega
          · simp only [take_succ_cons, take_zero]
        simp only [DeBruijnVertex.val_mk, htake1, singleton_append]

private lemma wordToDeBruijnWalk_deBruijnWalkToWord {k m : ℕ} (hk : 1 ≤ k)
    (W : DeBruijnWalk α k m) :
    wordToDeBruijnWalk hk (deBruijnWalkToWord hk W) = W := by
  ext1
  have hlenW := W.property.1
  have hchainW := W.property.2
  apply ext_getElem
  · simp only [wordToDeBruijnWalk_val, length_wordToDeBruijnVertices, hlenW]
  · intro i hi1 hi2
    ext1
    simp only [wordToDeBruijnWalk_val, deBruijnWalkToWord_val] at hi1 ⊢
    rw [getElem_wordToDeBruijnVertices _ _ i hi1]
    exact drop_take_deBruijnVerticesToWord hk W.val hchainW i hi2

/-- Canonical sliding-window bijection between words of length `k + m` over `α` and directed walks
of `m` edges in `deBruijnDigraph α k` (`k ≥ 1`). -/
def deBruijnWalkEquiv (α : Type*) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    { w : List α // w.length = k + m } ≃ DeBruijnWalk α k m where
  toFun := wordToDeBruijnWalk hk
  invFun := deBruijnWalkToWord hk
  left_inv w :=
    by exact Subtype.ext (deBruijnVerticesToWord_wordToDeBruijnVertices hk w.val w.property)
  right_inv W := by exact wordToDeBruijnWalk_deBruijnWalkToWord hk W

/-- The forward direction of `deBruijnWalkEquiv` acts by `wordToDeBruijnWalk`. -/
@[simp, grind =]
lemma deBruijnWalkEquiv_apply {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (w : { w : List α // w.length = k + m }) :
    deBruijnWalkEquiv α hk m w = wordToDeBruijnWalk hk w :=
  rfl

/-- The inverse direction of `deBruijnWalkEquiv` acts by `deBruijnWalkToWord`. -/
@[simp, grind =]
lemma deBruijnWalkEquiv_symm_apply {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (W : DeBruijnWalk α k m) :
    (deBruijnWalkEquiv α hk m).symm W = deBruijnWalkToWord hk W :=
  rfl

lemma deBruijnWalkEquiv_apply_val {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (w : { w : List α // w.length = k + m }) :
    (deBruijnWalkEquiv α hk m w).val = wordToDeBruijnVertices w.val w.property :=
  rfl

lemma deBruijnWalkEquiv_symm_apply_val {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (W : DeBruijnWalk α k m) :
    ((deBruijnWalkEquiv α hk m).symm W).val = deBruijnVerticesToWord W.val :=
  rfl

/-- Under `deBruijnWalkEquiv`, a length-`k` word `u` occurs as a contiguous factor (infix) of the
word associated to a walk `W` if and only if `u` appears among the vertices visited by `W`. -/
theorem infix_deBruijnWalkToWord_iff_mem {k m : ℕ} (hk : 1 ≤ k)
    (W : DeBruijnWalk α k m) (u : DeBruijnVertex α k) :
    u.val <:+: ((deBruijnWalkEquiv α hk m).symm W).val ↔ u ∈ W.val := by
  let w := (deBruijnWalkEquiv α hk m).symm W
  have hW : W = deBruijnWalkEquiv α hk m w := ((deBruijnWalkEquiv α hk m).apply_symm_apply W).symm
  constructor
  · rintro ⟨l, r, hlr⟩
    have hw_len : ((deBruijnWalkEquiv α hk m).symm W).val.length = k + m := w.property
    have hl_le : l.length ≤ m := by
      have hlen_eq := congrArg length hlr
      simp only [length_append, u.length_val, hw_len] at hlen_eq
      omega
    have hl_lt : l.length < (wordToDeBruijnVertices w.val w.property).length := by
      rw [length_wordToDeBruijnVertices]; omega
    have hget := getElem_wordToDeBruijnVertices w.val w.property l.length hl_lt
    have hdrop_take : (w.val.drop l.length).take k = u.val := by
      have hsplit : w.val = l ++ (u.val ++ r) := by rw [← hlr, append_assoc]
      rw [hsplit, drop_left, take_left' u.length_val]
    have heq_u : (wordToDeBruijnVertices w.val w.property)[l.length]'hl_lt = u := by
      ext1
      exact hget.trans hdrop_take
    rw [hW, deBruijnWalkEquiv_apply_val, ← heq_u]
    exact getElem_mem _
  · intro hmem
    rw [hW, deBruijnWalkEquiv_apply_val] at hmem
    obtain ⟨i, hi, heq⟩ := getElem_of_mem hmem
    have hget := getElem_wordToDeBruijnVertices w.val w.property i hi
    have hu_eq : u.val = (w.val.drop i).take k := by
      rw [← heq]
      exact hget
    rw [hu_eq]
    exact (take_prefix k (w.val.drop i)).isInfix.trans (drop_suffix i w.val).isInfix

end SlidingWindowBijection

end List
