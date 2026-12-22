module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.Data.Fintype.BigOperators

/-!
# Kautz Digraphs, Sliding-Window Walks, Degrees, and Diameter

This module develops the `k`-dimensional Kautz digraph `Digraph.kautzDigraph α k` over an
arbitrary alphabet `α` (`Digraph (Digraph.KautzVertex α k)`), whose vertices are exact-length-`k`
words over `α` without equal adjacent letters (`List.IsChain (· ≠ ·)`) and whose arcs represent
directed shifts preserving the no-equal-adjacent-letters constraint.

## Main declarations

- `Digraph.KautzVertex`, `Digraph.KautzVertex.equivTuple`, `Digraph.KautzVertex.snocEquiv`,
  `Digraph.KautzVertex.card`, `Digraph.KautzVertex.card_eq_pow_add`,
  `Digraph.KautzVertex.mapEquiv`:
  non-repetitive exact-length-`k` word vertices, tuple and snoc equivalences, finite cardinality
  formulas `|α| * (|α| - 1)^(k - 1)` and `d^k + d^(k - 1)`, and alphabet-equivalence transport.
- `Digraph.KautzAdj`, `Digraph.kautzDigraph`, `Digraph.kautzAdj_iff_drop_eq_take`,
  `Digraph.kautzAdj_iff_drop_eq_take_of_two_le`, `Digraph.isLoopless_kautzDigraph`,
  `Digraph.kautzDigraphMapEquivIso`, `Digraph.outDegree_kautzDigraph`,
  `Digraph.inDegree_kautzDigraph`:
  Kautz shift adjacency, shift-prefix characterizations, looplessness, alphabet-equivariance
  isomorphism, and uniform outdegree and indegree `|α| - 1` (`1 ≤ k`).
- `Digraph.IsKautzWalk`, `Digraph.KautzWalk`, `List.wordToKautzVertices`,
  `List.wordToKautzWalk`, `List.kautzVerticesToWord`, `List.kautzWalkToWord`,
  `List.kautzWalkEquiv`, `List.infix_kautzWalkToWord_iff_mem`,
  `Digraph.arrowWalkLengthKautzEquiv`, `Digraph.exists_arrowWalk_kautzDigraph_iff_exists_word`:
  sliding-window bijection between non-repetitive words of length `k + m` (`k ≥ 1`) and `m`-edge
  walks in `kautzDigraph α k`, bridged to `TauCeti.ArrowWalk`.
- `Digraph.isStronglyConnected_kautzDigraph`, `Digraph.ediam_kautzDigraph_le`,
  `Digraph.diam_kautzDigraph_le`, `Digraph.exists_arrowWalk_length_add_one_kautzDigraph`,
  `Digraph.diam_kautzDigraph`, `Digraph.diam_kautzDigraph_finTwo`,
  `Digraph.kautzDigraph_finThree_two_witness`:
  unconditional strong connectivity and `diam ≤ k`, length-`(k + 1)` global reachability and
  exact diameter `k` for `3 ≤ |α|` and `1 ≤ k`, sharpness at `|α| = 2`, and `K(2, 2)` witness.

## References

* Josep Fàbrega, Jaume Martí-Farré, Xavier Munoz, *Distance-layer structure of the De Bruijn and
  Kautz digraphs: analysis and application to deflection routing (with examples and remarks)*,
  arXiv:2203.09918 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Digraph

section KautzVertices

variable {α : Type*}

/-- Vertex type of the `k`-dimensional Kautz digraph over an alphabet `α`, consisting of words
`w : List α` of exact length `k` with distinct consecutive letters (`w.IsChain (· ≠ ·)`). -/
def KautzVertex (α : Type*) (k : ℕ) : Type _ :=
  { w : List α // w.length = k ∧ w.IsChain (· ≠ ·) }

namespace KautzVertex

/-- Constructor for `Digraph.KautzVertex α k` from a length-`k` non-repetitive word. -/
def mk {k : ℕ} (w : List α) (hlen : w.length = k) (hchain : w.IsChain (· ≠ ·)) :
    KautzVertex α k :=
  ⟨w, hlen, hchain⟩

/-- Underlying word `List α` of a vertex in `Digraph.KautzVertex α k`. -/
def val {k : ℕ} (u : KautzVertex α k) : List α :=
  Subtype.val u

/-- Definitional unfolding of `KautzVertex.val`. -/
lemma val_def {k : ℕ} (u : KautzVertex α k) : u.val = u.val :=
  rfl

/-- Length of the underlying word of `u : KautzVertex α k`. -/
@[simp, grind =]
lemma length_val {k : ℕ} (u : KautzVertex α k) : u.val.length = k :=
  u.property.1

/-- Distinct consecutive letters property of the underlying word of `u : KautzVertex α k`. -/
lemma isChain_val {k : ℕ} (u : KautzVertex α k) : u.val.IsChain (· ≠ ·) :=
  u.property.2

/-- Extensionality for `Digraph.KautzVertex α k` via the underlying word. -/
@[ext]
lemma ext {k : ℕ} {u v : KautzVertex α k} (h : u.val = v.val) : u = v :=
  Subtype.ext h

/-- Underlying word of `KautzVertex.mk`. -/
@[simp, grind =]
lemma val_mk {k : ℕ} (w : List α) (hlen : w.length = k) (hchain : w.IsChain (· ≠ ·)) :
    (mk w hlen hchain).val = w :=
  rfl

/-- Round-trip reconstruction of `KautzVertex.mk u.val`. -/
@[simp, grind =]
lemma mk_val {k : ℕ} (u : KautzVertex α k) :
    mk u.val u.length_val u.isChain_val = u :=
  rfl

/-- Decidable equality on `Digraph.KautzVertex α k` induced by decidable equality on `α`. -/
instance instDecidableEq [DecidableEq α] (k : ℕ) : DecidableEq (KautzVertex α k) :=
  fun u v ↦ decidable_of_iff (u.val = v.val) KautzVertex.ext_iff.symm

/-- Canonical equivalence between `Digraph.KautzVertex α k` and non-repetitive `k`-tuples
`Fin k → α`. -/
def equivTuple (α : Type*) (k : ℕ) :
    KautzVertex α k ≃
      { f : Fin k → α // ∀ (i : ℕ) (h : i + 1 < k), f ⟨i, by omega⟩ ≠ f ⟨i + 1, h⟩ } where
  toFun u :=
    ⟨fun i ↦ u.val[i.val]'(by rw [u.length_val]; exact i.isLt), fun i h ↦
      List.isChain_iff_getElem.mp u.isChain_val i (by rw [u.length_val]; exact h)⟩
  invFun f :=
    mk (List.ofFn f.val) List.length_ofFn <| by
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [List.length_ofFn] at hi
      simpa using f.property i hi
  left_inv u := by
    ext1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  right_inv f := by
    ext i
    simp

/-- Evaluation of `KautzVertex.equivTuple`. -/
@[simp, grind =]
lemma equivTuple_apply {k : ℕ} (u : KautzVertex α k) (i : Fin k) :
    (equivTuple α k u).val i = u.val[i.val]'(by rw [u.length_val]; exact i.isLt) :=
  rfl

/-- Evaluation of `(KautzVertex.equivTuple).symm`. -/
@[simp, grind =]
lemma equivTuple_symm_apply {k : ℕ}
    (f : { f : Fin k → α // ∀ (i : ℕ) (h : i + 1 < k), f ⟨i, by omega⟩ ≠ f ⟨i + 1, h⟩ }) :
    (equivTuple α k).symm f = mk (List.ofFn f.val) List.length_ofFn
      (by
        rw [List.isChain_iff_getElem]
        intro i hi
        rw [List.length_ofFn] at hi
        simpa using f.property i hi) :=
  rfl

/-- Canonical snoc equivalence identifying `Digraph.KautzVertex α (k + 1)` with pairs `(u, b)` in
`KautzVertex α k × α` where `b` differs from the last letter of `u` (when `k ≥ 1`). -/
def snocEquiv (α : Type*) (k : ℕ) :
    KautzVertex α (k + 1) ≃
      { p : KautzVertex α k × α // ∀ b ∈ p.1.val.getLast?, b ≠ p.2 } where
  toFun u :=
    have hne : u.val ≠ [] := by
      intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
    have hdl_len : u.val.dropLast.length = k := by simp [u.length_val]
    have hdl_chain : u.val.dropLast.IsChain (· ≠ ·) := u.isChain_val.dropLast
    ⟨(mk u.val.dropLast hdl_len hdl_chain, u.val.getLast hne), fun b hb ↦ by
      dsimp only [val_mk] at hb
      have hdl_ne : u.val.dropLast ≠ [] := by
        intro h; rw [h, List.getLast?_nil] at hb; cases hb
      rw [List.getLast?_eq_some_getLast hdl_ne, Option.mem_some_iff] at hb
      rw [← hb]
      exact u.isChain_val.rel_getLast_dropLast hdl_ne⟩
  invFun p :=
    mk (p.val.1.val ++ [p.val.2]) (by simp [p.val.1.length_val]) <|
      List.isChain_append.mpr
        ⟨p.val.1.isChain_val, .singleton _, fun b hb _ hy ↦ by
          rw [List.head?_singleton, Option.mem_some_iff] at hy
          rw [← hy]
          exact p.property b hb⟩
  left_inv u := by
    ext1
    exact List.dropLast_append_getLast _
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · ext1
      simp
    · simp

/-- Evaluation of `KautzVertex.snocEquiv` on the prefix vertex. -/
@[simp, grind =]
lemma snocEquiv_apply_fst {k : ℕ} (u : KautzVertex α (k + 1)) :
    (snocEquiv α k u).val.1.val = u.val.dropLast := by
  simp [snocEquiv]

/-- Evaluation of `(KautzVertex.snocEquiv).symm`. -/
@[simp, grind =]
lemma snocEquiv_symm_apply {k : ℕ}
    (p : { p : KautzVertex α k × α // ∀ b ∈ p.1.val.getLast?, b ≠ p.2 }) :
    ((snocEquiv α k).symm p).val = p.val.1.val ++ [p.val.2] := by
  simp [snocEquiv]

/-- Finite vertex set instance on `Digraph.KautzVertex α k` over a finite alphabet `α`. -/
noncomputable instance instFintype [Fintype α] (k : ℕ) : Fintype (KautzVertex α k) := by
  classical
  exact Fintype.ofEquiv _ (equivTuple α k).symm

/-- For `k = 0`, `Digraph.KautzVertex α 0` has a single vertex (the empty word). -/
instance instUniqueZero : Unique (KautzVertex α 0) where
  default := mk [] rfl .nil
  uniq u := by ext1; exact List.length_eq_zero_iff.mp u.length_val

/-- Cardinality of `Digraph.KautzVertex α 0` is `1`. -/
lemma card_zero [Fintype α] : Fintype.card (KautzVertex α 0) = 1 :=
  Fintype.card_unique

/-- Cardinality of `Digraph.KautzVertex α 1` equals `Fintype.card α`. -/
lemma card_one [Fintype α] : Fintype.card (KautzVertex α 1) = Fintype.card α := by
  classical
  let e : KautzVertex α 1 ≃ α :=
    { toFun := fun u ↦ u.val[0]'(by rw [u.length_val]; omega)
      invFun := fun a ↦ mk [a] rfl (.singleton a)
      left_inv := fun u ↦ by
        ext1; obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp u.length_val; simp [ha]
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr e

/-- Inductive cardinality step for `Digraph.KautzVertex α (k + 1)` when `1 ≤ k`. -/
lemma card_succ [Fintype α] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (KautzVertex α (k + 1)) =
      Fintype.card (KautzVertex α k) * (Fintype.card α - 1) := by
  classical
  rw [Fintype.card_congr (snocEquiv α k)]
  let eSigma :
      { p : KautzVertex α k × α // ∀ b ∈ p.1.val.getLast?, b ≠ p.2 } ≃
        (u : KautzVertex α k) × { a : α // ∀ b ∈ u.val.getLast?, b ≠ a } :=
    { toFun := fun p ↦ ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun q ↦ ⟨(q.1, q.2.val), q.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eSigma, Fintype.card_sigma]
  have hterm : ∀ u : KautzVertex α k,
      Fintype.card { a : α // ∀ b ∈ u.val.getLast?, b ≠ a } = Fintype.card α - 1 := by
    intro u
    have hne : u.val ≠ [] := by
      intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
    let c := u.val.getLast hne
    let ec : { a : α // ∀ b ∈ u.val.getLast?, b ≠ a } ≃ { a : α // a ≠ c } :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, fun hac ↦
          ha c (by rw [List.getLast?_eq_some_getLast hne]; rfl) hac.symm⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨a, fun b hb hba ↦ by
          rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hb
          exact ha (hba.symm.trans hb.symm)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr ec, Fintype.card_subtype_compl]
    simp
  exact (Finset.sum_congr rfl fun u _ ↦ hterm u).trans (by simp [Finset.sum_const])

/-- Over a finite alphabet `α`, for `1 ≤ k`, `Digraph.KautzVertex α k` has cardinality
`Fintype.card α * (Fintype.card α - 1) ^ (k - 1)`. -/
@[simp]
lemma card [Fintype α] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (KautzVertex α k) = Fintype.card α * (Fintype.card α - 1) ^ (k - 1) := by
  rcases k with _ | k'
  · omega
  · clear hk
    induction k' with
    | zero => simp [card_one]
    | succ k' ih =>
      rw [card_succ (Nat.succ_pos k'), ih, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ,
        mul_assoc]

/-- When `Fintype.card α = d + 1` and `1 ≤ k`, `Digraph.KautzVertex α k` has `d ^ k + d ^ (k - 1)`
vertices. -/
lemma card_eq_pow_add [Fintype α] {k d : ℕ} (hcard : Fintype.card α = d + 1) (hk : 1 ≤ k) :
    Fintype.card (KautzVertex α k) = d ^ k + d ^ (k - 1) := by
  rw [card hk, hcard, Nat.add_sub_cancel]
  have hpow : d ^ k = d * d ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [add_mul, one_mul, hpow]

/-- Equivalence on `Digraph.KautzVertex` induced by an alphabet bijection `e : α ≃ β`. -/
def mapEquiv {β : Type*} (e : α ≃ β) (k : ℕ) : KautzVertex α k ≃ KautzVertex β k where
  toFun u := mk (u.val.map e) (by simp) <|
    (List.isChain_map e).mpr (u.isChain_val.imp fun _ _ h heq ↦ h (e.injective heq))
  invFun v := mk (v.val.map e.symm) (by simp) <|
    (List.isChain_map e.symm).mpr
      (v.isChain_val.imp fun _ _ h heq ↦ h (e.symm.injective heq))
  left_inv u := by ext1; simp
  right_inv v := by ext1; simp

/-- Underlying word of `KautzVertex.mapEquiv e k u`. -/
@[simp, grind =]
lemma mapEquiv_apply_val {β : Type*} (e : α ≃ β) {k : ℕ} (u : KautzVertex α k) :
    (mapEquiv e k u).val = u.val.map e :=
  rfl

/-- Underlying word of `(KautzVertex.mapEquiv e k).symm v`. -/
@[simp, grind =]
lemma mapEquiv_symm_apply_val {β : Type*} (e : α ≃ β) {k : ℕ} (v : KautzVertex β k) :
    ((mapEquiv e k).symm v).val = v.val.map e.symm :=
  rfl

end KautzVertex

end KautzVertices

section KautzDigraph

variable {α : Type*}

/-- Directed shift adjacency in the `k`-dimensional Kautz digraph over `α`: there is a directed
arc from `u` to `v` if `u.val = a :: x`, `v.val = x ++ [b]`, and `u.val.getLast? ≠ v.val.getLast?`
(ensuring non-repetition across `k = 1` as well as `k ≥ 2`). -/
def KautzAdj {k : ℕ} (u v : KautzVertex α k) : Prop :=
  ∃ (x : List α) (a b : α), u.val = a :: x ∧ v.val = x ++ [b] ∧ u.val.getLast? ≠ v.val.getLast?

/-- Definitional characterization of `Digraph.KautzAdj`. -/
@[simp, grind =]
lemma kautzAdj_iff {k : ℕ} {u v : KautzVertex α k} :
    KautzAdj u v ↔
      ∃ (x : List α) (a b : α),
        u.val = a :: x ∧ v.val = x ++ [b] ∧ u.val.getLast? ≠ v.val.getLast? :=
  Iff.rfl

/-- The `k`-dimensional Kautz digraph `K(α, k)` as a canonical `Digraph` on
`Digraph.KautzVertex α k`. -/
def kautzDigraph (α : Type*) (k : ℕ) : Digraph (KautzVertex α k) where
  Adj := KautzAdj

/-- Adjacency in `Digraph.kautzDigraph α k` coincides with `Digraph.KautzAdj`. -/
@[simp, grind =]
lemma kautzDigraph_adj {k : ℕ} (u v : KautzVertex α k) :
    (kautzDigraph α k).Adj u v ↔ KautzAdj u v :=
  Iff.rfl

/-- Shift characterization of `Digraph.KautzAdj` for `k ≥ 1`. -/
lemma kautzAdj_iff_drop_eq_take {k : ℕ} (hk : 1 ≤ k) {u v : KautzVertex α k} :
    KautzAdj u v ↔ u.val.drop 1 = v.val.take (k - 1) ∧ u.val.getLast? ≠ v.val.getLast? := by
  constructor
  · rintro ⟨x, a, b, hu, hv, hlast⟩
    have hx : x.length = k - 1 := by
      have h := u.length_val
      rw [hu, List.length_cons] at h
      omega
    refine ⟨?_, hlast⟩
    rw [hu, hv, List.drop_succ_cons, List.drop_zero, ← hx, List.take_left]
  · rintro ⟨heq, hlast⟩
    have hu_pos : 0 < u.val.length := by rw [u.length_val]; omega
    rcases hu_eq : u.val with _ | ⟨a, x⟩
    · rw [hu_eq, List.length_nil] at hu_pos; omega
    · have hv_split : v.val = v.val.take (k - 1) ++ v.val.drop (k - 1) :=
        (List.take_append_drop (k - 1) v.val).symm
      have hdrop_len : (v.val.drop (k - 1)).length = 1 := by
        simp only [List.length_drop, v.length_val]; omega
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hdrop_len
      refine ⟨x, a, b, hu_eq, ?_, hlast⟩
      rw [hu_eq] at heq
      simp only [List.drop_succ_cons, List.drop_zero] at heq
      rw [hv_split, ← heq, hb]

/-- For `k ≥ 2`, non-equality of last letters follows automatically from `v.isChain_val`, so
`KautzAdj u v` reduces purely to `u.val.drop 1 = v.val.take (k - 1)`. -/
lemma kautzAdj_iff_drop_eq_take_of_two_le {k : ℕ} (hk : 2 ≤ k) {u v : KautzVertex α k} :
    KautzAdj u v ↔ u.val.drop 1 = v.val.take (k - 1) := by
  rw [kautzAdj_iff_drop_eq_take (by omega)]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hu_pos : 0 < u.val.length := by rw [u.length_val]; omega
  rcases hu_eq : u.val with _ | ⟨a, x⟩
  · rw [hu_eq, List.length_nil] at hu_pos; omega
  · have hx_len : x.length = k - 1 := by
      have hl := u.length_val; rw [hu_eq, List.length_cons] at hl; omega
    have hx_ne : x ≠ [] := by intro hx0; rw [hx0, List.length_nil] at hx_len; omega
    have hv_split : v.val = v.val.take (k - 1) ++ v.val.drop (k - 1) :=
      (List.take_append_drop (k - 1) v.val).symm
    have hdrop_len : (v.val.drop (k - 1)).length = 1 := by
      simp only [List.length_drop, v.length_val]; omega
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hdrop_len
    rw [hu_eq, List.drop_succ_cons, List.drop_zero] at h
    have hv_eq : v.val = x ++ [b] := by rw [hv_split, ← h, hb]
    have hchain := v.isChain_val
    rw [hv_eq, List.isChain_append] at hchain
    have hxb : x.getLast? ≠ some b := by
      intro hlast
      have hxget : x.getLast hx_ne = b := by
        rw [List.getLast?_eq_some_getLast hx_ne, Option.some_inj] at hlast
        exact hlast
      exact hchain.2.2 (x.getLast hx_ne) (by rw [List.getLast?_eq_some_getLast hx_ne]; rfl) b
        rfl hxget
    have hu_last : u.val.getLast? = x.getLast? := by
      rw [hu_eq, List.getLast?_eq_some_getLast (List.cons_ne_nil a x),
        List.getLast?_eq_some_getLast hx_ne, List.getLast_cons hx_ne]
    intro heq
    apply hxb
    rw [← hu_last, hu_eq, heq, hv_eq, List.getLast?_concat]

/-- Decidability of `Digraph.KautzAdj` when `α` has decidable equality. -/
instance instDecidableRelKautzAdj [DecidableEq α] {k : ℕ} :
    DecidableRel (KautzAdj (α := α) (k := k)) :=
  fun u v ↦ match k, u, v with
  | 0, u, _ => isFalse fun ⟨_, _, _, hu, _, _⟩ ↦ by
      have h := u.length_val
      rw [hu, List.length_cons] at h
      omega
  | k' + 1, _, _ => decidable_of_iff _ (kautzAdj_iff_drop_eq_take (Nat.succ_pos k')).symm

/-- Decidability of adjacency in `Digraph.kautzDigraph α k` when `α` has decidable equality. -/
instance instDecidableRelKautzDigraphAdj [DecidableEq α] {k : ℕ} :
    DecidableRel (kautzDigraph α k).Adj :=
  instDecidableRelKautzAdj

/-- Every Kautz digraph `kautzDigraph α k` is loopless. -/
theorem isLoopless_kautzDigraph (α : Type*) (k : ℕ) : (kautzDigraph α k).IsLoopless :=
  fun _ ⟨_, _, _, _, _, hne⟩ ↦ hne rfl

/-- Alphabet bijections induce digraph isomorphisms between Kautz digraphs. -/
def kautzDigraphMapEquivIso {β : Type*} (e : α ≃ β) (k : ℕ) :
    (kautzDigraph α k).Iso (kautzDigraph β k) where
  toEquiv := KautzVertex.mapEquiv e k
  map_rel_iff' {u v} := by
    constructor
    · rintro ⟨y, a', b', hyu, hyv, hlast⟩
      rcases k with _ | k'
      · have hl := (KautzVertex.mapEquiv e 0 u).length_val
        rw [hyu, List.length_cons] at hl
        omega
      · rw [kautzDigraph_adj, kautzAdj_iff_drop_eq_take (Nat.succ_pos k')]
        have hyu' : (u.val.drop 1).map e = (v.val.take k').map e := by
          rw [List.map_drop, List.map_take]
          change (KautzVertex.mapEquiv e (k' + 1) u).val.drop 1 =
            (KautzVertex.mapEquiv e (k' + 1) v).val.take k'
          have hy_len : y.length = k' := by
            have hl := (KautzVertex.mapEquiv e (k' + 1) u).length_val
            rw [hyu, List.length_cons] at hl
            omega
          rw [hyu, hyv, List.drop_succ_cons, List.drop_zero, ← hy_len, List.take_left]
        refine ⟨List.map_injective_iff.mpr e.injective hyu', fun hlast_uv ↦ hlast ?_⟩
        change (u.val.map e).getLast? = (v.val.map e).getLast?
        rw [List.getLast?_map, List.getLast?_map, hlast_uv]
    · rintro ⟨x, a, b, hu, hv, hlast⟩
      refine ⟨x.map e, e a, e b, ?_, ?_, ?_⟩
      · simp [hu]
      · simp [hv]
      · simp only [KautzVertex.mapEquiv_apply_val, List.getLast?_map]
        intro heq
        apply hlast
        rcases k with _ | k'
        · have hl := u.length_val; rw [hu, List.length_cons] at hl; omega
        · have hne_u : u.val ≠ [] := by
            intro h0; have hl := u.length_val; rw [h0, List.length_nil] at hl; omega
          have hne_v : v.val ≠ [] := by
            intro h0; have hl := v.length_val; rw [h0, List.length_nil] at hl; omega
          rw [List.getLast?_eq_some_getLast hne_u, List.getLast?_eq_some_getLast hne_v] at heq ⊢
          simp only [Option.map_some, Option.some.injEq] at heq ⊢
          exact e.injective heq

/-- Applying `kautzDigraphMapEquivIso e k` to a vertex acts via `KautzVertex.mapEquiv e k`. -/
@[simp]
lemma kautzDigraphMapEquivIso_apply {β : Type*} (e : α ≃ β) (k : ℕ) (u : KautzVertex α k) :
    kautzDigraphMapEquivIso e k u = KautzVertex.mapEquiv e k u :=
  rfl

/-- Applying `(kautzDigraphMapEquivIso e k).symm` acts via `(KautzVertex.mapEquiv e k).symm`. -/
@[simp]
lemma kautzDigraphMapEquivIso_symm_apply {β : Type*} (e : α ≃ β) (k : ℕ) (v : KautzVertex β k) :
    (kautzDigraphMapEquivIso e k).symm v = (KautzVertex.mapEquiv e k).symm v :=
  rfl

/-- Permuting the alphabet induces an automorphism of `Digraph.kautzDigraph α k`. -/
def kautzDigraphMapPermIso (σ : Equiv.Perm α) (k : ℕ) :
    (kautzDigraph α k).Iso (kautzDigraph α k) :=
  kautzDigraphMapEquivIso σ k

/-- Every vertex of `Digraph.kautzDigraph α k` (`1 ≤ k`) has outdegree `Fintype.card α - 1`. -/
theorem outDegree_kautzDigraph [Fintype α] {k : ℕ} (hk : 1 ≤ k) (u : KautzVertex α k) :
    (kautzDigraph α k).outDegree u = Fintype.card α - 1 := by
  classical
  have hu_ne : u.val ≠ [] := by
    intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
  let c := u.val.getLast hu_ne
  let e : { v : KautzVertex α k // (kautzDigraph α k).Adj u v } ≃ { b : α // b ≠ c } :=
    { toFun := fun ⟨v, huv⟩ ↦
        have hv_ne : v.val ≠ [] := by
          intro h; have hl := v.length_val; rw [h, List.length_nil] at hl; omega
        ⟨v.val.getLast hv_ne, fun hbc ↦ by
          have hadj := huv
          rw [kautzDigraph_adj, kautzAdj_iff_drop_eq_take hk] at hadj
          apply hadj.2
          rw [List.getLast?_eq_some_getLast hu_ne, List.getLast?_eq_some_getLast hv_ne]
          exact congrArg some hbc.symm⟩
      invFun := fun ⟨b, hb⟩ ↦
        let y := u.val.drop 1
        have hy_len : y.length = k - 1 := by simp [y, u.length_val]
        have hy_chain : y.IsChain (· ≠ ·) := u.isChain_val.drop 1
        have hy_last : ∀ x ∈ y.getLast?, x ≠ b := by
          intro x hx hxb
          have hy_ne : y ≠ [] := by
            intro hy0; rw [hy0, List.getLast?_nil] at hx; cases hx
          have hy_last_eq : y.getLast? = u.val.getLast? := by
            rcases hu_eq : u.val with _ | ⟨a, rest⟩
            · exact (hu_ne hu_eq).elim
            · have hrest_ne : rest ≠ [] := by
                intro hr; apply hy_ne; simp [y, hu_eq, hr]
              have hy_eq : y = rest := by simp [y, hu_eq]
              rw [hy_eq, List.getLast?_eq_some_getLast hrest_ne,
                List.getLast?_eq_some_getLast (List.cons_ne_nil a rest),
                List.getLast_cons hrest_ne]
          rw [hy_last_eq, List.getLast?_eq_some_getLast hu_ne, Option.mem_some_iff] at hx
          exact hb (hx.trans hxb).symm
        let v := KautzVertex.mk (y ++ [b]) (by simp [hy_len, hk])
          (List.isChain_append.mpr ⟨hy_chain, .singleton _, fun x hx _ hz ↦ by
            rw [List.head?_singleton, Option.mem_some_iff] at hz
            rw [← hz]
            exact hy_last x hx⟩)
        ⟨v, by
          rw [kautzDigraph_adj, kautzAdj_iff_drop_eq_take hk]
          refine ⟨?_, ?_⟩
          · change y = (y ++ [b]).take (k - 1)
            rw [← hy_len, List.take_left]
          · change u.val.getLast? ≠ (y ++ [b]).getLast?
            rw [List.getLast?_eq_some_getLast hu_ne, List.getLast?_concat]
            intro h
            exact hb (Option.some.inj h).symm⟩
      left_inv := fun ⟨v, huv⟩ ↦ by
        apply Subtype.ext; apply KautzVertex.ext
        have hadj := huv
        rw [kautzDigraph_adj, kautzAdj_iff_drop_eq_take hk] at hadj
        have hv_ne : v.val ≠ [] := by
          intro h; have hl := v.length_val; rw [h, List.length_nil] at hl; omega
        have hv_len : v.val.dropLast = v.val.take (k - 1) := by
          rw [List.dropLast_eq_take, v.length_val]
        change u.val.drop 1 ++ [v.val.getLast hv_ne] = v.val
        rw [hadj.1, ← hv_len, List.dropLast_append_getLast hv_ne]
      right_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; simp }
  rw [outDegree_eq_card_filter, ← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_subtype_compl]
  simp

/-- Every vertex of `Digraph.kautzDigraph α k` (`1 ≤ k`) has indegree `Fintype.card α - 1`. -/
theorem inDegree_kautzDigraph [Fintype α] {k : ℕ} (hk : 1 ≤ k) (v : KautzVertex α k) :
    (kautzDigraph α k).inDegree v = Fintype.card α - 1 := by
  classical
  have hv_ne : v.val ≠ [] := by
    intro h; have hl := v.length_val; rw [h, List.length_nil] at hl; omega
  let c := v.val.head hv_ne
  let e : { u : KautzVertex α k // (kautzDigraph α k).Adj u v } ≃ { a : α // a ≠ c } :=
    { toFun := fun ⟨u, huv⟩ ↦
        have hu_ne : u.val ≠ [] := by
          intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
        ⟨u.val.head hu_ne, fun hac ↦ by
          obtain ⟨x, a, b, hu_eq, hv_eq, hlast⟩ := huv
          have ha_eq : u.val.head hu_ne = a := by simp [hu_eq]
          rcases x with _ | ⟨x0, xs⟩
          · have hbv : v.val.head hv_ne = b := by simp [hv_eq]
            have hua : u.val = [a] := by simp [hu_eq]
            have hvb : v.val = [b] := by simp [hv_eq]
            apply hlast
            rw [hua, hvb, List.getLast?_singleton, List.getLast?_singleton, ← ha_eq, ← hbv, hac]
          · have hvx : v.val.head hv_ne = x0 := by simp [hv_eq]
            have hchain := u.isChain_val
            rw [hu_eq, List.isChain_cons_cons] at hchain
            exact hchain.1 (ha_eq.symm.trans (hac.trans hvx))⟩
      invFun := fun ⟨a, ha⟩ ↦
        let y := v.val.take (k - 1)
        have hy_len : y.length = k - 1 := List.length_take_of_le (by rw [v.length_val]; omega)
        have hy_chain : y.IsChain (· ≠ ·) := v.isChain_val.take (k - 1)
        have hay : ∀ z ∈ y.head?, a ≠ z := by
          intro z hz haz
          have hy_ne : y ≠ [] := by
            intro hy0; rw [hy0, List.head?_nil] at hz; cases hz
          have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy_ne
          have hget : z = v.val[0]'(by rw [v.length_val]; omega) := by
            have hyh : y.head? = some (y[0]'hy_pos) := by
              rcases y with _ | ⟨y0, ys⟩
              · exact (hy_ne rfl).elim
              · rfl
            rw [hyh, Option.mem_some_iff] at hz
            rw [← hz]
            exact List.getElem_take
          have hc_eq : c = v.val[0]'(by rw [v.length_val]; omega) := List.head_eq_getElem hv_ne
          exact ha (haz.trans (hget.trans hc_eq.symm))
        let u := KautzVertex.mk (a :: y) (by simp [hy_len, hk])
          (List.isChain_cons.mpr ⟨hay, hy_chain⟩)
        ⟨u, by
          rw [kautzDigraph_adj, kautzAdj_iff_drop_eq_take hk]
          refine ⟨by simp [u, y], ?_⟩
          have hv_split : v.val = y ++ v.val.drop (k - 1) :=
            (List.take_append_drop (k - 1) v.val).symm
          have hdrop_len : (v.val.drop (k - 1)).length = 1 := by
            simp [List.length_drop, v.length_val]; omega
          obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hdrop_len
          have hv_eq : v.val = y ++ [b] := by rw [hv_split, hb]
          rcases hy_cases : y with _ | ⟨y0, ys⟩
          · have hv_eq' : v.val = [b] := by simp [hv_eq, hy_cases]
            have hc_eq : c = b := by simp [c, hv_eq']
            change (a :: y).getLast? ≠ v.val.getLast?
            rw [hy_cases, hv_eq', List.getLast?_singleton, List.getLast?_singleton]
            intro h
            exact ha (Option.some.inj h |>.trans hc_eq.symm)
          · have hy_ne : y ≠ [] := by rw [hy_cases]; exact List.cons_ne_nil _ _
            have hchain := v.isChain_val
            rw [hv_eq, List.isChain_append] at hchain
            have hulast : (a :: y).getLast? = y.getLast? := by
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a y),
                List.getLast?_eq_some_getLast hy_ne, List.getLast_cons hy_ne]
            change (a :: y).getLast? ≠ v.val.getLast?
            rw [hulast, hv_eq, List.getLast?_concat]
            intro hlast
            rw [List.getLast?_eq_some_getLast hy_ne, Option.some.injEq] at hlast
            exact hchain.2.2 (y.getLast hy_ne)
              (by rw [List.getLast?_eq_some_getLast hy_ne]; rfl) b rfl hlast⟩
      left_inv := fun ⟨u, huv⟩ ↦ by
        apply Subtype.ext; apply KautzVertex.ext
        have hadj := huv
        rw [kautzDigraph_adj, kautzAdj_iff_drop_eq_take hk] at hadj
        have hu_ne : u.val ≠ [] := by
          intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
        change (u.val.head hu_ne) :: v.val.take (k - 1) = u.val
        have htail : u.val.drop 1 = u.val.tail := by rcases u.val with _ | ⟨_, _⟩ <;> rfl
        rw [← hadj.1, htail, List.cons_head_tail hu_ne]
      right_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; rfl }
  rw [inDegree_eq_card_filter, ← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_subtype_compl]
  simp

/-- A vertex list `W : List (KautzVertex α k)` is a directed walk of `m` edges in
`Digraph.kautzDigraph α k` if `W` has `m + 1` vertices and forms a `KautzAdj`-chain. -/
def IsKautzWalk {k : ℕ} (m : ℕ) (W : List (KautzVertex α k)) : Prop :=
  W.length = m + 1 ∧ W.IsChain KautzAdj

/-- Definitional characterization of `Digraph.IsKautzWalk`. -/
@[simp, grind =]
lemma isKautzWalk_iff {k : ℕ} {m : ℕ} {W : List (KautzVertex α k)} :
    IsKautzWalk m W ↔ W.length = m + 1 ∧ W.IsChain KautzAdj :=
  Iff.rfl

/-- Type of directed walks of `m` edges (`m + 1` vertices) in `Digraph.kautzDigraph α k`. -/
abbrev KautzWalk (α : Type*) (k m : ℕ) : Type _ :=
  { W : List (KautzVertex α k) // IsKautzWalk m W }

end KautzDigraph

end Digraph

namespace List

section KautzWalkWordMaps

open Digraph

variable {α : Type*}

/-- Sequence of `m + 1` length-`k` sliding-window Kautz vertices extracted from a non-repetitive
word `w : List α` of length `k + m`. -/
def wordToKautzVertices {k m : ℕ} (w : List α) (hw : w.length = k + m)
    (hchain : w.IsChain (· ≠ ·)) : List (KautzVertex α k) :=
  (range (m + 1)).attach.map fun ⟨i, hi⟩ ↦
    KautzVertex.mk ((w.drop i).take k)
      (by
        rw [mem_range] at hi
        rw [length_take_of_le]
        simp only [length_drop, hw]
        omega)
      ((hchain.drop i).take k)

/-- Definitional unfolding of `List.wordToKautzVertices`. -/
lemma wordToKautzVertices_def {k m : ℕ} (w : List α) (hw : w.length = k + m)
    (hchain : w.IsChain (· ≠ ·)) :
    wordToKautzVertices w hw hchain =
      (range (m + 1)).attach.map fun ⟨i, hi⟩ ↦
        KautzVertex.mk ((w.drop i).take k)
          (by
            rw [mem_range] at hi
            rw [length_take_of_le]
            simp only [length_drop, hw]
            omega)
          ((hchain.drop i).take k) :=
  rfl

/-- Length of `List.wordToKautzVertices`. -/
@[simp, grind =]
lemma length_wordToKautzVertices {k m : ℕ} (w : List α) (hw : w.length = k + m)
    (hchain : w.IsChain (· ≠ ·)) :
    (wordToKautzVertices w hw hchain).length = m + 1 := by
  simp only [wordToKautzVertices, length_map, length_attach, length_range]

/-- Elementwise word evaluation of `List.wordToKautzVertices`. -/
@[simp, grind =]
lemma getElem_wordToKautzVertices {k m : ℕ} (w : List α) (hw : w.length = k + m)
    (hchain : w.IsChain (· ≠ ·)) (i : ℕ)
    (hi : i < (wordToKautzVertices w hw hchain).length) :
    ((wordToKautzVertices w hw hchain)[i]'hi).val = (w.drop i).take k := by
  simp only [wordToKautzVertices, getElem_map, getElem_attach, getElem_range,
    KautzVertex.val_mk]

/-- For `k ≥ 1`, the sliding windows of any non-repetitive word `w` of length `k + m` form a
directed walk of `m` edges in `Digraph.kautzDigraph α k`. -/
lemma isKautzWalk_wordToKautzVertices {k m : ℕ} (hk : 1 ≤ k)
    (w : List α) (hw : w.length = k + m) (hchain : w.IsChain (· ≠ ·)) :
    IsKautzWalk m (wordToKautzVertices w hw hchain) := by
  refine ⟨length_wordToKautzVertices w hw hchain, ?_⟩
  rw [isChain_iff_getElem]
  intro i hi
  rw [kautzAdj_iff_drop_eq_take hk, getElem_wordToKautzVertices, getElem_wordToKautzVertices]
  rw [length_wordToKautzVertices] at hi
  refine ⟨?_, ?_⟩
  · have hdrop_eq : w.drop i = w[i]'(by omega) :: w.drop (i + 1) :=
      drop_eq_getElem_cons (by omega)
    have h1 : ((w.drop i).take k).drop 1 = (w.drop (i + 1)).take (k - 1) := by
      rcases k with _ | k'
      · omega
      · simp only [hdrop_eq, take_succ_cons, drop_succ_cons, drop_zero, Nat.add_sub_cancel]
    have h2 : ((w.drop (i + 1)).take k).take (k - 1) = (w.drop (i + 1)).take (k - 1) := by
      rw [take_take, Nat.min_eq_left (by omega)]
    rw [h1, h2]
  · have hget_last : ∀ (j : ℕ) (hj : j + k ≤ w.length),
        ((w.drop j).take k).getLast? = some (w[j + k - 1]'(by omega)) := by
      intro j hj
      have hlen : ((w.drop j).take k).length = k :=
        length_take_of_le (by simp only [length_drop]; omega)
      have hne : (w.drop j).take k ≠ [] := by
        intro h0; rw [h0, length_nil] at hlen; omega
      rw [getLast?_eq_some_getLast hne, getLast_eq_getElem]
      have helem : ((w.drop j).take k)[((w.drop j).take k).length - 1]'(by omega) =
          w[j + k - 1]'(by omega) := by
        simp only [getElem_take, getElem_drop]
        congr 1
        rw [hlen]
        omega
      exact congrArg some helem
    rw [hget_last i (by omega), hget_last (i + 1) (by omega), ne_eq, Option.some.injEq]
    have hrel := isChain_iff_getElem.mp hchain (i + k - 1) (by omega)
    have hstep : w[i + k - 1 + 1]'(by omega) = w[i + 1 + k - 1]'(by omega) := by congr 1; omega
    rw [← hstep]
    exact hrel

/-- Forward map sending a non-repetitive word `w` of length `k + m` (`k ≥ 1`) to its
sliding-window walk of `m` edges in `Digraph.kautzDigraph α k`. -/
def wordToKautzWalk {k m : ℕ} (hk : 1 ≤ k)
    (w : { w : List α // w.length = k + m ∧ w.IsChain (· ≠ ·) }) :
    KautzWalk α k m :=
  ⟨wordToKautzVertices w.val w.property.1 w.property.2, isKautzWalk_wordToKautzVertices hk w.val
      w.property.1 w.property.2⟩

/-- Underlying vertex list of `List.wordToKautzWalk`. -/
@[simp, grind =]
lemma wordToKautzWalk_val {k m : ℕ} (hk : 1 ≤ k)
    (w : { w : List α // w.length = k + m ∧ w.IsChain (· ≠ ·) }) :
    (wordToKautzWalk hk w).val = wordToKautzVertices w.val w.property.1 w.property.2 :=
  rfl

/-- Reconstruction of a finite word from a vertex list in `Digraph.KautzVertex α k` by
concatenating the initial vertex with the terminal letters (`drop (k - 1)`) of subsequent
vertices. -/
def kautzVerticesToWord {k : ℕ} : List (KautzVertex α k) → List α
  | [] => []
  | u :: rest => u.val ++ (rest.map fun v ↦ v.val.drop (k - 1)).flatten

/-- Definitional unfolding of `List.kautzVerticesToWord`. -/
lemma kautzVerticesToWord_def {k : ℕ} (W : List (KautzVertex α k)) :
    kautzVerticesToWord W =
      match W with
      | [] => []
      | u :: rest => u.val ++ (rest.map fun v ↦ v.val.drop (k - 1)).flatten := by
  rcases W with _ | ⟨u, rest⟩ <;> rfl

/-- Evaluation of `List.kautzVerticesToWord []`. -/
@[simp, grind =]
lemma kautzVerticesToWord_nil {k : ℕ} :
    kautzVerticesToWord ([] : List (KautzVertex α k)) = [] :=
  rfl

/-- Evaluation of `List.kautzVerticesToWord (u :: rest)`. -/
@[simp, grind =]
lemma kautzVerticesToWord_cons {k : ℕ} (u : KautzVertex α k) (rest : List (KautzVertex α k)) :
    kautzVerticesToWord (u :: rest) =
      u.val ++ (rest.map fun v ↦ v.val.drop (k - 1)).flatten :=
  rfl

/-- Stepwise unfolding of `List.kautzVerticesToWord` along a directed Kautz edge `u → v`. -/
lemma kautzVerticesToWord_step {k : ℕ} (hk : 1 ≤ k)
    {u v : KautzVertex α k} (huv : KautzAdj u v) (rest : List (KautzVertex α k)) :
    kautzVerticesToWord (u :: v :: rest) =
      u.val.take 1 ++ kautzVerticesToWord (v :: rest) := by
  simp only [kautzVerticesToWord_cons, map_cons, flatten_cons, ← append_assoc]
  congr 1
  have hu_split : u.val = u.val.take 1 ++ u.val.drop 1 := (take_append_drop 1 u.val).symm
  have hv_split : v.val = v.val.take (k - 1) ++ v.val.drop (k - 1) :=
    (take_append_drop (k - 1) v.val).symm
  rw [kautzAdj_iff_drop_eq_take hk] at huv
  conv_lhs => rw [hu_split, append_assoc, huv.1, ← hv_split]

/-- For `k ≥ 1`, reconstructing a word from a directed Kautz walk of `m` edges yields a word of
length `k + m`. -/
lemma length_kautzVerticesToWord_of_isKautzWalk {k m : ℕ} (hk : 1 ≤ k)
    {W : List (KautzVertex α k)} (hW : IsKautzWalk m W) :
    (kautzVerticesToWord W).length = k + m := by
  rcases W with _ | ⟨u, rest⟩
  · have hlen := hW.1; simp only [length_nil] at hlen; omega
  · have hlen' : rest.length = m := by have hlen := hW.1; simp only [length_cons] at hlen; omega
    simp only [kautzVerticesToWord_cons, length_append, u.length_val]
    have hflat : ((rest.map fun v : KautzVertex α k ↦ v.val.drop (k - 1)).flatten).length =
        rest.length := by
      clear hW hlen' u
      induction rest with
      | nil => rfl
      | cons v vs ih =>
        simp only [map_cons, flatten_cons, length_append, length_drop, v.length_val, ih,
          length_cons]
        omega
    rw [hflat, hlen']

/-- For `k ≥ 1`, reconstructing a word from a `KautzAdj`-chain yields a non-repetitive word
satisfying `List.IsChain (· ≠ ·)`. -/
lemma isChain_kautzVerticesToWord {k : ℕ} (hk : 1 ≤ k) :
    ∀ {W : List (KautzVertex α k)}, W.IsChain KautzAdj →
      (kautzVerticesToWord W).IsChain (· ≠ ·)
  | [], _ => .nil
  | [u], _ => by simpa [kautzVerticesToWord_cons] using u.isChain_val
  | u :: v :: rest, hchain => by
    obtain ⟨huv, hrest⟩ := isChain_cons_cons.mp hchain
    have ih := isChain_kautzVerticesToWord hk hrest
    rw [kautzVerticesToWord_step hk huv rest]
    have hu_ne : u.val ≠ [] := by
      intro h0; have hl := u.length_val; rw [h0, length_nil] at hl; omega
    have hu_take1 : u.val.take 1 = [u.val.head hu_ne] := by
      conv_lhs => rw [← cons_head_tail hu_ne, take_succ_cons, take_zero]
    rw [hu_take1, singleton_append]
    refine IsChain.cons ih fun y hy ↦ ?_
    obtain ⟨x, a, b, hu_eq, hv_eq, hlast⟩ := huv
    have ha_eq : u.val.head hu_ne = a := by simp [hu_eq]
    rw [ha_eq]
    have hhead : (kautzVerticesToWord (v :: rest)).head? = v.val.head? := by
      rw [kautzVerticesToWord_cons]
      have hv_ne : v.val ≠ [] := by
        intro h0; have hl := v.length_val; rw [h0, length_nil] at hl; omega
      rw [head?_append_of_ne_nil _ hv_ne]
    rw [hhead] at hy
    rcases x with _ | ⟨x0, xs⟩
    · have hua : u.val = [a] := by simp [hu_eq]
      have hvb : v.val = [b] := by simp [hv_eq]
      rw [hvb, head?_singleton, Option.mem_some_iff] at hy
      intro hab
      apply hlast
      rw [hua, hvb, getLast?_singleton, getLast?_singleton, hab, hy]
    · have hy_eq : x0 = y := by
        simpa [hv_eq] using hy
      have huc := u.isChain_val
      rw [hu_eq, isChain_cons_cons] at huc
      exact hy_eq ▸ huc.1

/-- Inverse map reconstructing a non-repetitive word of length `k + m` from a directed walk in
`Digraph.KautzWalk α k m`. -/
def kautzWalkToWord {k m : ℕ} (hk : 1 ≤ k) (W : KautzWalk α k m) :
    { w : List α // w.length = k + m ∧ w.IsChain (· ≠ ·) } :=
  ⟨kautzVerticesToWord W.val, length_kautzVerticesToWord_of_isKautzWalk hk W.property,
    isChain_kautzVerticesToWord hk W.property.2⟩

/-- Underlying word of `List.kautzWalkToWord`. -/
@[simp, grind =]
lemma kautzWalkToWord_val {k m : ℕ} (hk : 1 ≤ k) (W : KautzWalk α k m) :
    (kautzWalkToWord hk W).val = kautzVerticesToWord W.val :=
  rfl

private lemma drop_kautzVerticesToWord {k : ℕ} (hk : 1 ≤ k) :
    ∀ (W : List (KautzVertex α k)), W.IsChain KautzAdj →
      ∀ (i : ℕ), i < W.length →
        (kautzVerticesToWord W).drop i = kautzVerticesToWord (W.drop i)
  | [], _, _, hi => by simp only [length_nil, Nat.not_lt_zero] at hi
  | [_], _, i, hi => by
    have hi0 : i = 0 := by simp only [length_singleton] at hi; omega
    subst hi0; rfl
  | _ :: _ :: _, _, 0, _ => rfl
  | u :: v :: rest, hchain, i + 1, hi => by
    obtain ⟨huv, hrest⟩ := isChain_cons_cons.mp hchain
    have hu1 : (u.val.take 1).length = 1 := length_take_of_le (by rw [u.length_val]; exact hk)
    rw [kautzVerticesToWord_step hk huv rest, drop_succ_cons, Nat.add_comm i 1, ← drop_drop,
      drop_left' hu1]
    exact drop_kautzVerticesToWord hk (v :: rest) hrest i (Nat.lt_of_succ_lt_succ hi)

/-- Along any `KautzAdj`-chain `W`, the `i`-th length-`k` sliding window of
`kautzVerticesToWord W` recovers `W[i].val`. -/
lemma drop_take_kautzVerticesToWord {k : ℕ} (hk : 1 ≤ k)
    (W : List (KautzVertex α k)) (hchain : W.IsChain KautzAdj)
    (i : ℕ) (hi : i < W.length) :
    ((kautzVerticesToWord W).drop i).take k = W[i].val := by
  rw [drop_kautzVerticesToWord hk W hchain i hi, drop_eq_getElem_cons hi,
    kautzVerticesToWord_cons]
  exact take_left' W[i].length_val

/-- Along any `KautzAdj`-chain `W`, the `i`-th length-`(k + 1)` sliding window of
`kautzVerticesToWord W` equals `W[i].val ++ W[i + 1].val.drop (k - 1)`. -/
lemma drop_take_succ_kautzVerticesToWord {k : ℕ} (hk : 1 ≤ k)
    (W : List (KautzVertex α k)) (hchain : W.IsChain KautzAdj)
    (i : ℕ) (hi : i + 1 < W.length) :
    ((kautzVerticesToWord W).drop i).take (k + 1) =
      W[i].val ++ W[i + 1].val.drop (k - 1) := by
  rw [drop_kautzVerticesToWord hk W hchain i (by omega), drop_eq_getElem_cons (by omega),
    drop_eq_getElem_cons hi, kautzVerticesToWord_cons, map_cons, flatten_cons, ← append_assoc]
  exact take_left' (by simp only [length_append, length_drop, KautzVertex.length_val]; omega)

end KautzWalkWordMaps

section KautzSlidingWindowBijection

open Digraph

variable {α : Type*}

private lemma kautzVerticesToWord_wordToKautzVertices {k m : ℕ} (hk : 1 ≤ k)
    (w : List α) (hw : w.length = k + m) (hchain : w.IsChain (· ≠ ·)) :
    kautzVerticesToWord (wordToKautzVertices w hw hchain) = w := by
  induction m generalizing w with
  | zero =>
    have hlen1 : (wordToKautzVertices w hw hchain).length = 1 :=
      length_wordToKautzVertices w hw hchain
    obtain ⟨u, hu⟩ := length_eq_one_iff.mp hlen1
    have hu0 : u.val = w := by
      have hget := getElem_wordToKautzVertices w hw hchain 0 (by rw [hlen1]; exact Nat.zero_lt_one)
      simp only [hu, getElem_cons_zero, drop_zero] at hget
      rw [hget]
      exact take_of_length_le (by omega)
    rw [hu, kautzVerticesToWord_cons, map_nil, flatten_nil, append_nil, hu0]
  | succ m ih =>
    have hw_pos : 0 < w.length := by omega
    rcases w with _ | ⟨a, w'⟩
    · simp only [length_nil] at hw_pos; omega
    · have hw' : w'.length = k + m := by simp only [length_cons] at hw; omega
      have hchain' : w'.IsChain (· ≠ ·) := hchain.tail
      have htail : wordToKautzVertices (a :: w') hw hchain =
          KautzVertex.mk ((a :: w').take k)
            (length_take_of_le (by simp only [length_cons]; omega)) (hchain.take k) ::
            wordToKautzVertices w' hw' hchain' := by
        apply ext_getElem
        · simp only [length_wordToKautzVertices, length_cons]
        · intro i hi1 _
          ext1
          rcases i with _ | i
          · rw [getElem_wordToKautzVertices (a :: w') hw hchain 0 hi1]
            simp only [drop_zero, getElem_cons_zero, KautzVertex.val_mk]
          · rw [getElem_wordToKautzVertices (a :: w') hw hchain (i + 1) hi1]
            simp only [getElem_cons_succ, drop_succ_cons]
            rw [length_wordToKautzVertices] at hi1
            exact (getElem_wordToKautzVertices w' hw' hchain' i
              (by rw [length_wordToKautzVertices]; omega)).symm
      have hwalk := (isKautzWalk_wordToKautzVertices hk (a :: w') hw hchain).2
      rw [htail] at hwalk ⊢
      have hlen_w' : (wordToKautzVertices w' hw' hchain').length = m + 1 :=
        length_wordToKautzVertices w' hw' hchain'
      rcases hlist : wordToKautzVertices w' hw' hchain' with _ | ⟨v, rest⟩
      · rw [hlist, length_nil] at hlen_w'; omega
      · rw [hlist] at hwalk
        obtain ⟨hadj, _⟩ := isChain_cons_cons.mp hwalk
        rw [kautzVerticesToWord_step hk hadj rest, ← hlist, ih w' hw' hchain']
        have htake1 : ((a :: w').take k).take 1 = [a] := by
          rcases k with _ | k'
          · omega
          · simp only [take_succ_cons, take_zero]
        simp only [KautzVertex.val_mk, htake1, singleton_append]

private lemma wordToKautzWalk_kautzWalkToWord {k m : ℕ} (hk : 1 ≤ k)
    (W : KautzWalk α k m) :
    wordToKautzWalk hk (kautzWalkToWord hk W) = W := by
  ext1
  have hlenW := W.property.1
  have hchainW := W.property.2
  apply ext_getElem
  · simp only [wordToKautzWalk_val, length_wordToKautzVertices, hlenW]
  · intro i hi1 hi2
    ext1
    simp only [wordToKautzWalk_val, kautzWalkToWord_val] at hi1 ⊢
    rw [getElem_wordToKautzVertices _ _ _ i hi1]
    exact drop_take_kautzVerticesToWord hk W.val hchainW i hi2

/-- Canonical sliding-window bijection between non-repetitive words of length `k + m` over `α`
and directed walks of `m` edges in `Digraph.kautzDigraph α k` (`k ≥ 1`). -/
def kautzWalkEquiv (α : Type*) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    { w : List α // w.length = k + m ∧ w.IsChain (· ≠ ·) } ≃ KautzWalk α k m where
  toFun := wordToKautzWalk hk
  invFun := kautzWalkToWord hk
  left_inv w := by
    exact Subtype.ext (kautzVerticesToWord_wordToKautzVertices hk w.val w.property.1 w.property.2)
  right_inv W := by exact wordToKautzWalk_kautzWalkToWord hk W

/-- Forward evaluation of `List.kautzWalkEquiv`. -/
@[simp, grind =]
lemma kautzWalkEquiv_apply {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (w : { w : List α // w.length = k + m ∧ w.IsChain (· ≠ ·) }) :
    kautzWalkEquiv α hk m w = wordToKautzWalk hk w :=
  rfl

/-- Inverse evaluation of `List.kautzWalkEquiv`. -/
@[simp, grind =]
lemma kautzWalkEquiv_symm_apply {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (W : KautzWalk α k m) :
    (kautzWalkEquiv α hk m).symm W = kautzWalkToWord hk W :=
  rfl

lemma kautzWalkEquiv_apply_val {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (w : { w : List α // w.length = k + m ∧ w.IsChain (· ≠ ·) }) :
    (kautzWalkEquiv α hk m w).val = wordToKautzVertices w.val w.property.1 w.property.2 :=
  rfl

lemma kautzWalkEquiv_symm_apply_val {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (W : KautzWalk α k m) :
    ((kautzWalkEquiv α hk m).symm W).val = kautzVerticesToWord W.val :=
  rfl

/-- Under `List.kautzWalkEquiv`, a length-`k` vertex word `u.val` occurs as a contiguous factor
of the word associated to a walk `W` if and only if `u` appears among the vertices of `W`. -/
theorem infix_kautzWalkToWord_iff_mem {k m : ℕ} (hk : 1 ≤ k)
    (W : KautzWalk α k m) (u : KautzVertex α k) :
    u.val <:+: ((kautzWalkEquiv α hk m).symm W).val ↔ u ∈ W.val := by
  let w := (kautzWalkEquiv α hk m).symm W
  have hW : W = kautzWalkEquiv α hk m w := ((kautzWalkEquiv α hk m).apply_symm_apply W).symm
  constructor
  · rintro ⟨l, r, hlr⟩
    have hw_len : ((kautzWalkEquiv α hk m).symm W).val.length = k + m := w.property.1
    have hl_le : l.length ≤ m := by
      have hlen_eq := congrArg length hlr
      simp only [length_append, u.length_val, hw_len] at hlen_eq
      omega
    have hl_lt : l.length < (wordToKautzVertices w.val w.property.1 w.property.2).length := by
      rw [length_wordToKautzVertices]; omega
    have hget := getElem_wordToKautzVertices w.val w.property.1 w.property.2 l.length hl_lt
    have hdrop_take : (w.val.drop l.length).take k = u.val := by
      have hsplit : w.val = l ++ (u.val ++ r) := by rw [← hlr, append_assoc]
      rw [hsplit, drop_left, take_left' u.length_val]
    have heq_u : (wordToKautzVertices w.val w.property.1 w.property.2)[l.length]'hl_lt = u := by
      ext1
      exact hget.trans hdrop_take
    rw [hW, kautzWalkEquiv_apply_val, ← heq_u]
    exact getElem_mem _
  · intro hmem
    rw [hW, kautzWalkEquiv_apply_val] at hmem
    obtain ⟨i, hi, heq⟩ := getElem_of_mem hmem
    have hget := getElem_wordToKautzVertices w.val w.property.1 w.property.2 i hi
    have hu_eq : u.val = (w.val.drop i).take k := by
      rw [← heq]
      exact hget
    rw [hu_eq]
    exact (take_prefix k (w.val.drop i)).isInfix.trans (drop_suffix i w.val).isInfix

end KautzSlidingWindowBijection

end List

namespace Digraph

section KautzConnectivityDiameter

variable {α : Type*}

/-- Canonical equivalence between length-`m` `TauCeti.ArrowWalk`s in `kautzDigraph α k` from `u`
to `v` and `KautzWalk α k m` walks with endpoints `u` and `v`. -/
noncomputable def arrowWalkLengthKautzEquiv (α : Type*) {k m : ℕ} (u v : KautzVertex α k) :
    { p : TauCeti.ArrowWalk (kautzDigraph α k).AdjHom u v // p.length = m } ≃
      { W : KautzWalk α k m // W.val.head? = some u ∧ W.val.getLast? = some v } where
  toFun p :=
    ⟨⟨(arrowWalkEquiv (kautzDigraph α k) u v p.val).val, by
        have hlen1 : (arrowWalkEquiv (kautzDigraph α k) u v p.val).val.length = p.val.length + 1 :=
          (congrArg List.length (arrowWalkEquiv_apply_coe p.val)).trans
            (@Quiver.Path.vertices_length _ ⟨(kautzDigraph α k).AdjHom⟩ u v p.val)
        exact ⟨hlen1.trans (congrArg (· + 1) p.property),
          (arrowWalkEquiv (kautzDigraph α k) u v p.val).property.1⟩⟩,
      (arrowWalkEquiv (kautzDigraph α k) u v p.val).property.2⟩
  invFun W :=
    ⟨(arrowWalkEquiv (kautzDigraph α k) u v).symm ⟨W.val.val, W.val.property.2, W.property⟩, by
      have hvert :
          ((arrowWalkEquiv (kautzDigraph α k) u v).symm ⟨W.val.val, W.val.property.2,
              W.property⟩).vertices = W.val.val :=
        vertices_arrowWalkEquiv_symm_apply _
      have hlen1 :
          ((arrowWalkEquiv (kautzDigraph α k) u v).symm ⟨W.val.val, W.val.property.2,
              W.property⟩).vertices.length =
            ((arrowWalkEquiv (kautzDigraph α k) u v).symm ⟨W.val.val, W.val.property.2,
                W.property⟩).length + 1 :=
        @Quiver.Path.vertices_length _ ⟨(kautzDigraph α k).AdjHom⟩ u v _
      have hlen2 :
          ((arrowWalkEquiv (kautzDigraph α k) u v).symm ⟨W.val.val, W.val.property.2,
              W.property⟩).vertices.length =
            W.val.val.length :=
        congrArg List.length hvert
      have hlen3 : W.val.val.length = m + 1 := W.val.property.1
      omega⟩
  left_inv p := by
    ext
    change (arrowWalkEquiv (kautzDigraph α k) u v).symm
      (arrowWalkEquiv (kautzDigraph α k) u v p.val) = p.val
    exact (arrowWalkEquiv (kautzDigraph α k) u v).symm_apply_apply p.val
  right_inv W := by
    ext1; ext1
    change ((arrowWalkEquiv (kautzDigraph α k) u v)
      ((arrowWalkEquiv (kautzDigraph α k) u v).symm ⟨W.val.val, W.val.property.2,
          W.property⟩)).val = W.val.val
    rw [(arrowWalkEquiv (kautzDigraph α k) u v).apply_symm_apply]

/-- For `k ≥ 1`, there exists an `m`-edge directed walk from `u` to `v` in `kautzDigraph α k` if
and only if there is a non-repetitive word `w` of length `k + m` starting with `u.val` and ending
with `v.val`. -/
theorem exists_arrowWalk_kautzDigraph_iff_exists_word {k m : ℕ} (hk : 1 ≤ k)
    (u v : KautzVertex α k) :
    (∃ p : TauCeti.ArrowWalk (kautzDigraph α k).AdjHom u v, p.length = m) ↔
      ∃ w : List α, w.length = k + m ∧ w.IsChain (· ≠ ·) ∧ w.take k = u.val ∧ w.drop m = v.val := by
  constructor
  · rintro ⟨p, hp⟩
    let q := arrowWalkLengthKautzEquiv α u v ⟨p, hp⟩
    let w := (List.kautzWalkEquiv α hk m).symm q.val
    refine ⟨w.val, w.property.1, w.property.2, ?_, ?_⟩
    · have h0 := List.drop_take_kautzVerticesToWord hk q.val.val q.val.property.2 0
        (by rw [q.val.property.1]; omega)
      have hhead := q.property.1
      have hlen : q.val.val.length = m + 1 := q.val.property.1
      have hne : q.val.val ≠ [] := by intro h0'; rw [h0', List.length_nil] at hlen; omega
      have hhead' : q.val.val.head hne = u := by
        rw [List.head?_eq_some_head hne, Option.some.injEq] at hhead; exact hhead
      have hq0 : q.val.val[0]'(by omega) = u := (List.head_eq_getElem hne).symm.trans hhead'
      simpa [w, hq0] using h0
    · have hm := List.drop_take_kautzVerticesToWord hk q.val.val q.val.property.2 m
        (by rw [q.val.property.1]; omega)
      have hlast := q.property.2
      have hlen : q.val.val.length = m + 1 := q.val.property.1
      have hne : q.val.val ≠ [] := by intro h0'; rw [h0', List.length_nil] at hlen; omega
      have hlast' : q.val.val.getLast hne = v := by
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast; exact hlast
      have hidx : q.val.val.length - 1 = m := by rw [hlen]; omega
      have hqm : q.val.val[m]'(by omega) = v := by
        calc q.val.val[m]'(by omega) = q.val.val[q.val.val.length - 1]'(by omega) := by
              congr 1; exact hidx.symm
          _ = q.val.val.getLast hne := (List.getLast_eq_getElem hne).symm
          _ = v := hlast'
      have htake : ((w.val.drop m).take k) = w.val.drop m :=
        List.take_of_length_le (by simp [w.property.1])
      rw [← htake]
      simpa [w, hqm] using hm
  · rintro ⟨w, hw, hchain, htake, hdrop⟩
    let W := List.kautzWalkEquiv α hk m ⟨w, hw, hchain⟩
    have hhead : W.val.head? = some u := by
      have hlen : W.val.length = m + 1 := W.property.1
      have hne : W.val ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen; omega
      have h0 : (W.val[0]'(by omega)).val = u.val := by
        simp only [W, List.kautzWalkEquiv_apply_val, List.getElem_wordToKautzVertices,
          List.drop_zero, htake]
      rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem]
      exact KautzVertex.ext h0
    have hlast : W.val.getLast? = some v := by
      have hlen : W.val.length = m + 1 := W.property.1
      have hne : W.val ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen; omega
      have hm_eq : (W.val[W.val.length - 1]'(by omega)).val = v.val := by
        simp only [W, List.kautzWalkEquiv_apply_val, List.getElem_wordToKautzVertices,
          List.length_wordToKautzVertices, Nat.add_sub_cancel, hdrop,
          List.take_of_length_le v.length_val.le]
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]
      exact KautzVertex.ext hm_eq
    let p := (arrowWalkLengthKautzEquiv α u v).symm ⟨W, hhead, hlast⟩
    exact ⟨p.val, p.property⟩

private lemma exists_arrowWalk_le_k_kautzDigraph (α : Type*) (k : ℕ) (u v : KautzVertex α k) :
    ∃ p : TauCeti.ArrowWalk (kautzDigraph α k).AdjHom u v, p.length ≤ k := by
  rcases k with _ | k'
  · obtain rfl : u = v := Subsingleton.elim u v
    exact ⟨TauCeti.ArrowWalk.nil u, by simp⟩
  · have hk : 1 ≤ k' + 1 := Nat.succ_pos k'
    have hu_ne : u.val ≠ [] := by
      intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
    have hv_ne : v.val ≠ [] := by
      intro h; have hl := v.length_val; rw [h, List.length_nil] at hl; omega
    by_cases hlast : u.val.getLast hu_ne = v.val.head hv_ne
    · rcases k' with _ | k''
      · obtain rfl : u = v := by
          ext1
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp u.length_val
          obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp v.length_val
          have hab : a = b := by simpa [ha, hb] using hlast
          rw [ha, hb, hab]
        exact ⟨TauCeti.ArrowWalk.nil u, by simp⟩
      · have hlen_tail : v.val.tail.length = k'' + 1 := by
          have hl := v.length_val; rw [List.length_tail, hl]; omega
        let w := u.val ++ v.val.tail
        have hw : w.length = (k'' + 2) + (k'' + 1) := by
          simp [w, u.length_val, hlen_tail]
        have hchain : w.IsChain (· ≠ ·) := by
          rw [List.isChain_append]
          refine ⟨u.isChain_val, v.isChain_val.tail, fun x hx y hy ↦ ?_⟩
          rw [List.getLast?_eq_some_getLast hu_ne, Option.mem_some_iff] at hx
          have hv_eq : v.val = v.val.head hv_ne :: v.val.tail :=
            (List.cons_head_tail hv_ne).symm
          have hv_chain := v.isChain_val
          rw [hv_eq, List.isChain_cons] at hv_chain
          rw [← hx, hlast]
          exact hv_chain.1 y hy
        have htake : w.take (k'' + 2) = u.val := List.take_left' u.length_val
        have hdrop : w.drop (k'' + 1) = v.val := by
          have hu_split : u.val = u.val.dropLast ++ [u.val.getLast hu_ne] :=
            (List.dropLast_append_getLast hu_ne).symm
          have hdl_len : u.val.dropLast.length = k'' + 1 := by simp [u.length_val]
          have hw_eq : w = u.val.dropLast ++ (u.val.getLast hu_ne :: v.val.tail) := by
            simp only [w]
            conv_lhs => rw [hu_split, List.append_assoc, List.singleton_append]
          rw [hw_eq, List.drop_left' hdl_len, hlast, List.cons_head_tail]
        obtain ⟨p, hp⟩ := (exists_arrowWalk_kautzDigraph_iff_exists_word hk u v).mpr
          ⟨w, hw, hchain, htake, hdrop⟩
        exact ⟨p, by omega⟩
    · let w := u.val ++ v.val
      have hw : w.length = (k' + 1) + (k' + 1) := by simp [w, u.length_val, v.length_val]
      have hchain : w.IsChain (· ≠ ·) :=
        List.isChain_append.mpr ⟨u.isChain_val, v.isChain_val, fun x hx y hy ↦ by
          rw [List.getLast?_eq_some_getLast hu_ne, Option.mem_some_iff] at hx
          rw [List.head?_eq_some_head hv_ne, Option.mem_some_iff] at hy
          rw [← hx, ← hy]
          exact hlast⟩
      have htake : w.take (k' + 1) = u.val := List.take_left' u.length_val
      have hdrop : w.drop (k' + 1) = v.val := List.drop_left' u.length_val
      obtain ⟨p, hp⟩ := (exists_arrowWalk_kautzDigraph_iff_exists_word hk u v).mpr
        ⟨w, hw, hchain, htake, hdrop⟩
      exact ⟨p, by omega⟩

/-- Every Kautz digraph `Digraph.kautzDigraph α k` is strongly connected (for every alphabet `α`
and dimension `k : ℕ`). -/
theorem isStronglyConnected_kautzDigraph (α : Type*) (k : ℕ) :
    (kautzDigraph α k).IsStronglyConnected := by
  rw [isStronglyConnected_iff_forall_reflTransGen]
  intro u v
  rw [← nonempty_arrowWalk_iff_reflTransGen]
  obtain ⟨p, _⟩ := exists_arrowWalk_le_k_kautzDigraph α k u v
  exact ⟨p⟩

/-- Extended diameter of `Digraph.kautzDigraph α k` is at most `k`. -/
theorem ediam_kautzDigraph_le (α : Type*) (k : ℕ) : (kautzDigraph α k).ediam ≤ k := by
  rw [ediam_le_iff]
  intro u v
  obtain ⟨p, hp⟩ := exists_arrowWalk_le_k_kautzDigraph α k u v
  exact (edist_le_length p).trans (Nat.cast_le.mpr hp)

/-- Finite diameter of `Digraph.kautzDigraph α k` is at most `k`. -/
theorem diam_kautzDigraph_le (α : Type*) (k : ℕ) : (kautzDigraph α k).diam ≤ k := by
  have hne : (kautzDigraph α k).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top k) (ediam_kautzDigraph_le α k)
  rw [← Nat.cast_le (α := ℕ∞), diam_def, ENat.natCast_toNat hne]
  exact ediam_kautzDigraph_le α k

/-- Over a finite alphabet with at least `3` letters (`3 ≤ Fintype.card α`) and `1 ≤ k`, every
ordered pair `(u, v)` in `Digraph.kautzDigraph α k` is joined by a directed walk of exact length
`k + 1`. -/
theorem exists_arrowWalk_length_add_one_kautzDigraph [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {k : ℕ} (hk : 1 ≤ k) (u v : KautzVertex α k) :
    ∃ p : TauCeti.ArrowWalk (kautzDigraph α k).AdjHom u v, p.length = k + 1 := by
  classical
  have hu_ne : u.val ≠ [] := by
    intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
  have hv_ne : v.val ≠ [] := by
    intro h; have hl := v.length_val; rw [h, List.length_nil] at hl; omega
  let a := u.val.getLast hu_ne
  let b := v.val.head hv_ne
  have hs_card : ({a, b} : Finset α).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hlt : ({a, b} : Finset α).card < (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let w := u.val ++ (c :: v.val)
  have hw : w.length = k + (k + 1) := by simp [w, u.length_val, v.length_val]
  have hchain : w.IsChain (· ≠ ·) := by
    rw [List.isChain_append]
    refine ⟨u.isChain_val, List.isChain_cons.mpr ⟨fun y hy ↦ ?_, v.isChain_val⟩,
      fun x hx y hy ↦ ?_⟩
    · rw [List.head?_eq_some_head hv_ne, Option.mem_some_iff] at hy
      rw [← hy]; exact hc.2
    · rw [List.getLast?_eq_some_getLast hu_ne, Option.mem_some_iff] at hx
      rw [List.head?_cons, Option.mem_some_iff] at hy
      rw [← hx, ← hy]; exact Ne.symm hc.1
  have htake : w.take k = u.val := List.take_left' u.length_val
  have hdrop : w.drop (k + 1) = v.val := by
    have hlen1 : (u.val ++ [c]).length = k + 1 := by simp [u.length_val]
    have hw_eq : w = (u.val ++ [c]) ++ v.val := by simp [w]
    rw [hw_eq, List.drop_left' hlen1]
  exact (exists_arrowWalk_kautzDigraph_iff_exists_word hk u v).mpr ⟨w, hw, hchain, htake, hdrop⟩

private def altWord (a b : α) : (k : ℕ) → List α
  | 0 => []
  | k + 1 => a :: altWord b a k

private lemma length_altWord (a b : α) (k : ℕ) : (altWord a b k).length = k := by
  induction k generalizing a b with | zero => rfl | succ k ih => simp [altWord, ih]

private lemma isChain_altWord {a b : α} (hab : a ≠ b) (k : ℕ) :
    (altWord a b k).IsChain (· ≠ ·) := by
  induction k generalizing a b with
  | zero => exact .nil
  | succ k ih =>
    rcases k with _ | k'
    · exact .singleton a
    · simp only [altWord]; exact List.IsChain.cons_cons hab (ih hab.symm)

private lemma mem_altWord {a b x : α} (k : ℕ) (hx : x ∈ altWord a b k) : x = a ∨ x = b := by
  induction k generalizing a b with
  | zero => cases hx
  | succ k ih =>
    simp only [altWord, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact .inl rfl
    · exact (ih hx).symm

/-- When `3 ≤ Fintype.card α`, the diameter of `Digraph.kautzDigraph α k` is exactly `k`. -/
theorem diam_kautzDigraph [Fintype α] (hcard : 3 ≤ Fintype.card α) (k : ℕ) :
    (kautzDigraph α k).diam = k := by
  rcases k with _ | k'
  · exact Nat.le_zero.mp (diam_kautzDigraph_le α 0)
  · classical
    refine le_antisymm (diam_kautzDigraph_le α (k' + 1)) ?_
    have hk : 1 ≤ k' + 1 := Nat.succ_pos k'
    have hpos : 0 < (Finset.univ : Finset α).card := by rw [Finset.card_univ]; omega
    obtain ⟨a, -⟩ := Finset.card_pos.mp hpos
    have hlt1 : ({a} : Finset α).card < (Finset.univ : Finset α).card := by
      rw [Finset.card_univ, Finset.card_singleton]; omega
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
    have hab : a ≠ b := fun h ↦ hb (by simp [h])
    have hlt2 : ({a, b} : Finset α).card < (Finset.univ : Finset α).card := by
      have hs : ({a, b} : Finset α).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [Finset.card_univ]; omega
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    let u : KautzVertex α (k' + 1) :=
      KautzVertex.mk (altWord a b (k' + 1)) (length_altWord a b (k' + 1)) (isChain_altWord hab _)
    let v : KautzVertex α (k' + 1) :=
      KautzVertex.mk (altWord c a (k' + 1)) (length_altWord c a (k' + 1)) (isChain_altWord hc.1 _)
    have hdist_ge : k' + 1 ≤ (kautzDigraph α (k' + 1)).dist u v := by
      by_contra! hlt
      let m := (kautzDigraph α (k' + 1)).dist u v
      have hsc := isStronglyConnected_kautzDigraph α (k' + 1)
      obtain ⟨p, _, hp⟩ := hsc.exists_isPath_length_eq_dist u v
      obtain ⟨w, hw, _, htake, hdrop⟩ :=
        (exists_arrowWalk_kautzDigraph_iff_exists_word hk u v).mp ⟨p, hp⟩
      have hm_lt : m < k' + 1 := hlt
      have hwu : w[m]'(by omega) = u.val[m]'(by rw [u.length_val]; exact hm_lt) := by
        have h1 : (w.take (k' + 1))[m]? = some (w[m]'(by omega)) := by simp [hm_lt]
        have h2 : u.val[m]? = some (u.val[m]'(by rw [u.length_val]; exact hm_lt)) :=
          List.getElem?_eq_getElem _
        rw [htake, h2, Option.some.injEq] at h1; exact h1.symm
      have hwv : w[m]'(by omega) = v.val[0]'(by rw [v.length_val]; omega) := by
        have h1 : (w.drop m)[0]? = some (w[m]'(by omega)) := by
          rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem]
        have h2 : v.val[0]? = some (v.val[0]'(by rw [v.length_val]; omega)) :=
          List.getElem?_eq_getElem _
        rw [hdrop, h2, Option.some.injEq] at h1; exact h1.symm
      have hv0 : v.val[0]'(by rw [v.length_val]; omega) = c := rfl
      have hmem : c ∈ u.val := by rw [← hv0, ← hwv, hwu]; exact List.getElem_mem _
      rcases mem_altWord (k' + 1) hmem with hca | hcb
      · exact hc.1 hca
      · exact hc.2 hcb
    exact hdist_ge.trans ((isStronglyConnected_kautzDigraph α (k' + 1)).dist_le_diam u v)

/-- Sharpness witness for `3 ≤ Fintype.card α`: over `Fin 2` (`|α| = 2`), for every `k ≥ 1`
the Kautz digraph `kautzDigraph (Fin 2) k` has `2` vertices and diameter `1` (strictly less
than `k` whenever `k ≥ 2`). -/
theorem diam_kautzDigraph_finTwo {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (KautzVertex (Fin 2) k) = 2 ∧ (kautzDigraph (Fin 2) k).diam = 1 := by
  have hcard : Fintype.card (KautzVertex (Fin 2) k) = 2 := by rw [KautzVertex.card hk]; simp
  refine ⟨hcard, le_antisymm ?_ ?_⟩
  · have hsc := isStronglyConnected_kautzDigraph (Fin 2) k
    rw [hsc.diam_le_iff]
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · have hadj : (kautzDigraph (Fin 2) k).Adj u v := by
        rw [kautzDigraph_adj, kautzAdj_iff_drop_eq_take hk]
        have hu_ne : u.val ≠ [] := by
          intro h; have hl := u.length_val; rw [h, List.length_nil] at hl; omega
        have hv_ne : v.val ≠ [] := by
          intro h; have hl := v.length_val; rw [h, List.length_nil] at hl; omega
        have hfin2 : ∀ a b : Fin 2, a ≠ b → b = a + 1 := by decide
        have hadd2 : ∀ a : Fin 2, a + 1 + 1 = a := by decide
        have halt : ∀ (x : List (Fin 2)), x.IsChain (· ≠ ·) → ∀ i : ℕ, (hi : i < x.length) →
            x[i]'hi = if i % 2 = 0 then x[0]'(by omega) else x[0]'(by omega) + 1 := by
          intro x hx i
          induction i with
          | zero => intro hi; simp
          | succ i ih =>
            intro hi
            have hrel := List.isChain_iff_getElem.mp hx i hi
            have hprev := ih (by omega)
            by_cases hmod : i % 2 = 0
            · have hmod' : ¬ (i + 1) % 2 = 0 := by omega
              simp only [hmod, ↓reduceIte] at hprev
              simp only [hmod', ↓reduceIte]
              exact hfin2 _ _ (hprev ▸ hrel)
            · have hmod' : (i + 1) % 2 = 0 := by omega
              simp only [hmod, ↓reduceIte] at hprev
              simp only [hmod', ↓reduceIte]
              exact (hfin2 _ _ (hprev ▸ hrel)).trans (hadd2 _)
        have hhead_ne : u.val[0]'(by rw [u.length_val]; omega) ≠
            v.val[0]'(by rw [v.length_val]; omega) := by
          intro heq; apply huv; ext1; apply List.ext_getElem (by simp)
          intro i hi1 hi2
          rw [halt u.val u.isChain_val i hi1, halt v.val v.isChain_val i hi2, heq]
        have hv_succ : v.val[0]'(by rw [v.length_val]; omega) =
            u.val[0]'(by rw [u.length_val]; omega) + 1 := hfin2 _ _ hhead_ne
        refine ⟨?_, ?_⟩
        · apply List.ext_getElem (by simp [u.length_val, v.length_val])
          intro i hi1 hi2
          simp only [List.getElem_drop, List.getElem_take]
          rw [halt u.val u.isChain_val (1 + i) (by simp only [List.length_drop] at hi1; omega),
            halt v.val v.isChain_val i (by simp only [List.length_take] at hi2; omega), hv_succ]
          by_cases hmod : i % 2 = 0
          · have hmod1 : ¬ (1 + i) % 2 = 0 := by omega
            simp only [hmod, hmod1, ↓reduceIte]
          · have hmod1 : (1 + i) % 2 = 0 := by omega
            simp only [hmod, hmod1, ↓reduceIte, hadd2]
        · rw [List.getLast?_eq_some_getLast hu_ne, List.getLast?_eq_some_getLast hv_ne,
            ne_eq, Option.some.injEq, List.getLast_eq_getElem, List.getLast_eq_getElem]
          rw [halt u.val u.isChain_val _ (by simp [u.length_val]; omega),
            halt v.val v.isChain_val _ (by simp [v.length_val]; omega)]
          simp only [u.length_val, v.length_val]
          split_ifs with hm
          · exact hhead_ne
          · intro h; exact hhead_ne (add_right_cancel h)
      exact hsc.dist_le_of_adj hadj
  · let u : KautzVertex (Fin 2) k :=
      KautzVertex.mk (altWord (0 : Fin 2) 1 k) (length_altWord 0 1 k)
        (isChain_altWord (by decide) k)
    let v : KautzVertex (Fin 2) k :=
      KautzVertex.mk (altWord (1 : Fin 2) 0 k) (length_altWord 1 0 k)
        (isChain_altWord (by decide) k)
    have huv : u ≠ v := by
      intro h
      have h0 : u.val[0]'(by rw [u.length_val]; exact hk) =
          v.val[0]'(by rw [v.length_val]; exact hk) := by rw [h]
      rcases k with _ | k'
      · omega
      · simp [u, v, altWord] at h0
    exact ((isStronglyConnected_kautzDigraph (Fin 2) k).dist_pos_of_ne huv).trans_le
      ((isStronglyConnected_kautzDigraph (Fin 2) k).dist_le_diam u v)

/-- Non-vacuity and concrete witness on `K(Fin 3, 2)` (`K(2, 2)`): it has `6` vertices,
is `2`-out-regular and `2`-in-regular, has diameter `2`, `[0, 1] → [1, 2]`, and `[0, 1]` is not
adjacent to `[0, 2]`. -/
theorem kautzDigraph_finThree_two_witness :
    Fintype.card (KautzVertex (Fin 3) 2) = 6 ∧
      (kautzDigraph (Fin 3) 2).diam = 2 ∧
      (kautzDigraph (Fin 3) 2).IsLoopless ∧
      (∀ u : KautzVertex (Fin 3) 2, (kautzDigraph (Fin 3) 2).outDegree u = 2) ∧
      (∀ v : KautzVertex (Fin 3) 2, (kautzDigraph (Fin 3) 2).inDegree v = 2) ∧
      (kautzDigraph (Fin 3) 2).Adj
        (KautzVertex.mk [0, 1] rfl (List.IsChain.cons_cons (by decide) (.singleton _)))
        (KautzVertex.mk [1, 2] rfl (List.IsChain.cons_cons (by decide) (.singleton _))) ∧
      ¬ (kautzDigraph (Fin 3) 2).Adj
        (KautzVertex.mk [0, 1] rfl (List.IsChain.cons_cons (by decide) (.singleton _)))
        (KautzVertex.mk [0, 2] rfl (List.IsChain.cons_cons (by decide) (.singleton _))) := by
  refine ⟨by rw [KautzVertex.card (by omega)]; decide,
    diam_kautzDigraph (by simp) 2, isLoopless_kautzDigraph (Fin 3) 2,
    fun u ↦ by rw [outDegree_kautzDigraph (by omega) u]; simp,
    fun v ↦ by rw [inDegree_kautzDigraph (by omega) v]; simp,
    ⟨[1], 0, 2, rfl, rfl, by decide⟩, ?_⟩
  rw [kautzDigraph_adj, kautzAdj_iff_drop_eq_take_of_two_le (by omega)]
  decide

end KautzConnectivityDiameter

end Digraph
