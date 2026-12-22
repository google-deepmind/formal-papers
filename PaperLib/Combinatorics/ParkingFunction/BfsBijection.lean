module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.Combinatorics.ParkingFunction.BorelMarginal
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.HasLaw
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation
import TauCeti.Probability.HasLaw

/-!
# Rooted BFS Bijection and Conditioned Poisson(1) Excursion Bridge

This module establishes the Chassaing–Marckert breadth-first search bijection between labeled trees
on `Fin (n + 1)` rooted at `0` and parking functions of length `n`, together with the conditioned
i.i.d. `Poisson(1)` excursion bridge for BFS child-count and parking occupation vectors:

1. **Rooted BFS traversal and rank monotonicity**:
   for a tree `T : SimpleGraph (Fin (n + 1))` (`hT : T.IsTree`) rooted at `0`,
   `SimpleGraph.bfsLevel` and `SimpleGraph.bfsList` visit children of each vertex in increasing
   vertex-label order, yielding `SimpleGraph.bfsPerm` and `SimpleGraph.bfsRank`. Parent ranks
   strictly precede child ranks, and BFS rank orders non-root vertices lexicographically by
   `(bfsRank (treeParent 0 v), v)`.
2. **Chassaing–Marckert rooted BFS tree–parking bijection (`Combinatorics.treeBfsParkingEquiv`)**:
   sending `j : Fin n` to `bfsRank (treeParent 0 j.succ)` yields an explicit equivalence
   `{T : SimpleGraph (Fin (n + 1)) // T.IsTree} ≃ {x : Fin n → Fin n // IsParkingFunction x}`.
3. **BFS child-count vector and Poisson(1) excursion bridge**:
   `SimpleGraph.bfsChildCount T hT i` counts the children of the `i`-th BFS vertex, matching
   `occupationCount (treeToParking ⟨T, hT⟩).1` on `Fin n` and vanishing at `Fin.last n`.
   We enumerate trees with a prescribed BFS child-count vector and identify the law of
   `bfsChildCount` under the uniform tree measure (and `occupationCount` under uniform parking
   functions) with i.i.d. `Poisson(1)` variables conditioned on `Combinatorics.excursionEvent`
   (which has probability `borelWeight (n + 1)`).

Note on excursion indexing: at `k = Fin.last n`, `k.1 + 1 = n + 1` exceeds the total child sum `n`,
so the ballot inequality in `Combinatorics.excursionEvent` runs over strict prefixes `k : Fin n`
(`i ≤ k.castSucc`), matching the BFS queue positivity invariant and `borelWeight (n + 1)`.

## Main declarations

* `SimpleGraph.bfsLevel`, `SimpleGraph.bfsLevel_zero`, `SimpleGraph.bfsLevel_succ`,
  `SimpleGraph.mem_bfsLevel_iff`, `SimpleGraph.bfsLevel_nodup`, `SimpleGraph.bfsList`,
  `SimpleGraph.bfsList_def`, `SimpleGraph.bfsList_perm`, `SimpleGraph.bfsPerm`,
  `SimpleGraph.bfsRank`, `SimpleGraph.bfsPerm_zero`, `SimpleGraph.bfsRank_zero`,
  `SimpleGraph.bfsRank_treeParent_lt`, `SimpleGraph.bfsRank_lt_iff_lex`,
  `SimpleGraph.bfsRank_lt_iff`, `SimpleGraph.bfsChildCount`, `SimpleGraph.bfsChildCount_def`,
  `SimpleGraph.bfsChildCount_eq_card_filter`, `SimpleGraph.bfsChildCount_last`.
* `Combinatorics.treeToParking`, `Combinatorics.treeToParking_def`,
  `Combinatorics.treeToParking_apply_val`, `Combinatorics.parkingToTree`,
  `Combinatorics.parkingToTree_def`, `Combinatorics.treeBfsParkingEquiv`,
  `Combinatorics.treeBfsParkingEquiv_def`, `Combinatorics.treeBfsParkingEquiv_apply`,
  `Combinatorics.treeBfsParkingEquiv_symm_apply`, `Combinatorics.treeBfsParkingEquiv_witness_fin3`.
* `Combinatorics.bfsChildCount_castSucc_eq_occupationCount`, `Combinatorics.sum_bfsChildCount`,
  `Combinatorics.bfsChildCount_prefix_ge`, `Combinatorics.last_eq_zero_of_excursion`,
  `Combinatorics.card_filter_bfsChildCount_eq`, `Combinatorics.card_filter_bfsChildCount_eq_div`,
  `Combinatorics.card_filter_bfsChildCount_eq_zero`, `Combinatorics.excursionEvent`,
  `Combinatorics.excursionEvent_def`, `Combinatorics.mem_excursionEvent`,
  `Combinatorics.prob_poisson_excursion_eq_borelWeight`,
  `Combinatorics.map_bfsChildCount_uniform_eq_cond_poisson`,
  `Combinatorics.map_occupationCount_uniformOn_parkingFunctions_eq_cond_poisson`,
  `Combinatorics.excursionEvent_witness_fin3`.

## References

* Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking functions*,
  arXiv:2108.08661 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Rooted BFS Traversal, Rank Monotonicity, and Child Counts -/

section BfsTraversal

variable {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)

/-- Level-by-level breadth-first search traversal of a tree `T` on `Fin (n + 1)` rooted at `0`,
expanding each vertex's children in increasing label order. -/
noncomputable def bfsLevel : ℕ → List (Fin (n + 1))
  | 0 => [0]
  | d + 1 =>
    let _ : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
    (bfsLevel d).flatMap fun u ↦ (hT.childrenFinset 0 u).sort (· ≤ ·)

/-- Base case of `SimpleGraph.bfsLevel` at depth `0`. -/
@[simp, grind =] theorem bfsLevel_zero : bfsLevel T hT 0 = [0] := by rfl

/-- Recursive step of `SimpleGraph.bfsLevel` at depth `d + 1`. -/
@[simp, grind =]
theorem bfsLevel_succ [T.LocallyFinite] (d : ℕ) :
    bfsLevel T hT (d + 1) =
      (bfsLevel T hT d).flatMap fun u ↦ (hT.childrenFinset 0 u).sort (· ≤ ·) := by
  dsimp only [bfsLevel]
  congr 1

/-- A vertex `v` appears in `SimpleGraph.bfsLevel T hT d` iff its graph distance from `0` is `d`. -/
theorem mem_bfsLevel_iff {d : ℕ} {v : Fin (n + 1)} :
    v ∈ bfsLevel T hT d ↔ T.dist 0 v = d := by
  let _ : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  induction d generalizing v with
  | zero => rw [bfsLevel_zero, List.mem_singleton, hT.connected.dist_eq_zero_iff, eq_comm]
  | succ d ih =>
    rw [bfsLevel_succ, List.mem_flatMap]
    refine ⟨?_, fun hdist ↦ ?_⟩
    · rintro ⟨u, hu, hv⟩
      rw [Finset.mem_sort, hT.mem_childrenFinset_iff, hT.isChild_iff_adj_and_dist_eq] at hv
      rw [hv.2, ih.mp hu]
    · have hv0 : v ≠ 0 := fun h0 ↦ by subst h0; simp at hdist
      have hlen := hT.vertexLength_treeParent_add_one hv0
      rw [vertexLength_def, vertexLength_def] at hlen
      exact ⟨hT.treeParent 0 v, ih.mpr (by omega),
        by rw [Finset.mem_sort, hT.mem_childrenFinset_iff]; exact hT.isChild_treeParent hv0⟩

/-- Every BFS level list is duplicate-free. -/
theorem bfsLevel_nodup (d : ℕ) : (bfsLevel T hT d).Nodup := by
  let _ : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  induction d with
  | zero => simp
  | succ d ih =>
    rw [bfsLevel_succ, List.nodup_flatMap]
    refine ⟨fun _ _ ↦ Finset.sort_nodup _ _, ih.pairwise_of_forall_ne fun _ _ _ _ hne v h1 h2 ↦ ?_⟩
    rw [Finset.mem_sort, hT.mem_childrenFinset_iff] at h1 h2; exact hne (h1.unique_parent h2)

/-- Every vertex of a tree on `Fin (n + 1)` lies at distance at most `n` from the root `0`. -/
theorem dist_le_of_isTree {n : ℕ} {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (v : Fin (n + 1)) : T.dist 0 v ≤ n := by
  have hlen := (hT.uniquePath_isPath 0 v).support_nodup.length_le_card
  rw [Walk.length_support, hT.uniquePath_length_eq_dist, Fintype.card_fin] at hlen; omega

/-- Full breadth-first search vertex list of a tree `T` on `Fin (n + 1)` rooted at `0`. -/
noncomputable def bfsList : List (Fin (n + 1)) := (List.range (n + 1)).flatMap (bfsLevel T hT)

/-- Definitional unfolding of `SimpleGraph.bfsList`. -/
theorem bfsList_def : bfsList T hT = (List.range (n + 1)).flatMap (bfsLevel T hT) := by rfl

/-- Membership in `SimpleGraph.bfsList` covers every vertex of `Fin (n + 1)`. -/
@[simp] theorem mem_bfsList (v : Fin (n + 1)) : v ∈ bfsList T hT := by
  rw [bfsList_def, List.mem_flatMap]
  exact ⟨T.dist 0 v, List.mem_range.mpr (Nat.lt_succ_of_le (dist_le_of_isTree hT v)),
    (mem_bfsLevel_iff T hT).mpr rfl⟩

/-- `SimpleGraph.bfsList` is duplicate-free. -/
theorem bfsList_nodup : (bfsList T hT).Nodup := by
  rw [bfsList_def, List.nodup_flatMap]
  refine ⟨fun d _ ↦ bfsLevel_nodup T hT d,
    (List.nodup_range (n := n + 1)).pairwise_of_forall_ne fun _ _ _ _ hne v hv₁ hv₂ ↦ ?_⟩
  rw [mem_bfsLevel_iff] at hv₁ hv₂; exact hne (hv₁.symm.trans hv₂)

/-- `SimpleGraph.bfsList T hT` is a permutation of `List.finRange (n + 1)`. -/
theorem bfsList_perm : (bfsList T hT).Perm (List.finRange (n + 1)) :=
  List.perm_of_nodup_nodup_toFinset_eq (bfsList_nodup T hT) (List.nodup_finRange (n + 1)) <| by
    ext v; simp [mem_bfsList T hT]

/-- `SimpleGraph.bfsList T hT` has length `n + 1`. -/
@[simp, grind =] theorem bfsList_length : (bfsList T hT).length = n + 1 := by
  rw [(bfsList_perm T hT).length_eq, List.length_finRange]

private lemma idxOf_range_eq {m d : ℕ} (hd : d < m) : (List.range m).idxOf d = d := by
  have hget : (List.range m)[d]'(by simpa using hd) = d := List.getElem_range (by simpa using hd)
  conv_lhs => rw [← hget]
  exact (List.nodup_range (n := m)).idxOf_getElem d (by simpa using hd)

private lemma idxOf_flatMap_lt_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {L : List α} (hL : L.Nodup) {f : α → List β} (hf_nodup : ∀ a ∈ L, (f a).Nodup)
    (hf_disj : ∀ a₁ ∈ L, ∀ a₂ ∈ L, a₁ ≠ a₂ → ∀ x, x ∈ f a₁ → x ∉ f a₂)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ L) (ha₂ : a₂ ∈ L) {x₁ x₂ : β} (hx₁ : x₁ ∈ f a₁) (hx₂ : x₂ ∈ f a₂) :
    (L.flatMap f).idxOf x₁ < (L.flatMap f).idxOf x₂ ↔
      L.idxOf a₁ < L.idxOf a₂ ∨ (a₁ = a₂ ∧ (f a₁).idxOf x₁ < (f a₁).idxOf x₂) := by
  induction L with
  | nil => simp at ha₁
  | @cons hd tl ih =>
    rw [List.nodup_cons] at hL; rw [List.flatMap_cons]
    have hnot : ∀ b ∈ tl, ∀ z, z ∈ f b → z ∉ f hd := fun b hb z hzb hhd ↦
      hf_disj hd (by simp) b (by simp [hb]) (fun h ↦ hL.1 (h ▸ hb)) z hhd hzb
    rcases List.mem_cons.mp ha₁ with rfl | ha₁' <;> rcases List.mem_cons.mp ha₂ with rfl | ha₂'
    · rw [List.idxOf_append_of_mem hx₁, List.idxOf_append_of_mem hx₂]; simp
    · have h1 : (f a₁ ++ tl.flatMap f).idxOf x₁ < (f a₁).length := by
        rw [List.idxOf_append_of_mem hx₁]; exact List.idxOf_lt_length_of_mem hx₁
      have h2 : (f a₁).length ≤ (f a₁ ++ tl.flatMap f).idxOf x₂ := by
        rw [List.idxOf_append_of_notMem (hnot a₂ ha₂' x₂ hx₂)]; exact Nat.le_add_right _ _
      have hne : a₁ ≠ a₂ := fun h ↦ hL.1 (h ▸ ha₂')
      have hidx : (a₁ :: tl).idxOf a₁ < (a₁ :: tl).idxOf a₂ := by
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
        exact Nat.zero_lt_succ _
      exact ⟨fun _ ↦ Or.inl hidx, fun _ ↦ h1.trans_le h2⟩
    · have h1 : (f a₂).length ≤ (f a₂ ++ tl.flatMap f).idxOf x₁ := by
        rw [List.idxOf_append_of_notMem (hnot a₁ ha₁' x₁ hx₁)]; exact Nat.le_add_right _ _
      have h2 : (f a₂ ++ tl.flatMap f).idxOf x₂ < (f a₂).length := by
        rw [List.idxOf_append_of_mem hx₂]; exact List.idxOf_lt_length_of_mem hx₂
      have hne : a₁ ≠ a₂ := fun h ↦ hL.1 (h.symm ▸ ha₁')
      have hnidx : ¬ (a₂ :: tl).idxOf a₁ < (a₂ :: tl).idxOf a₂ := by
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne.symm]
        exact Nat.not_lt_zero _
      exact ⟨fun h ↦ absurd (h2.trans_le h1) (not_lt_of_gt h),
        fun h ↦ h.elim (fun h' ↦ absurd h' hnidx) (fun h' ↦ absurd h'.1 hne)⟩
    · have hne1 : a₁ ≠ hd := fun h ↦ hL.1 (h ▸ ha₁')
      have hne2 : a₂ ≠ hd := fun h ↦ hL.1 (h ▸ ha₂')
      rw [List.idxOf_append_of_notMem (hnot a₁ ha₁' x₁ hx₁),
        List.idxOf_append_of_notMem (hnot a₂ ha₂' x₂ hx₂), add_lt_add_iff_left,
        List.idxOf_cons_ne _ hne1.symm, List.idxOf_cons_ne _ hne2.symm, Nat.succ_lt_succ_iff]
      exact ih hL.2 (fun a ha ↦ hf_nodup a (by simp [ha]))
        (fun a ha b hb ↦ hf_disj a (by simp [ha]) b (by simp [hb])) ha₁' ha₂'

/-- BFS vertex ordering permutation `bfsPerm T hT : Equiv.Perm (Fin (n + 1))` mapping rank `k`
to the `k`-th vertex visited in BFS order. -/
noncomputable def bfsPerm : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun k : Fin (n + 1) ↦ (bfsList T hT)[k.val]'(by rw [bfsList_length]; exact k.isLt))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ hij ↦
      Fin.ext ((List.Nodup.getElem_inj_iff (bfsList_nodup T hT)).mp hij), rfl⟩)

/-- BFS rank permutation `bfsRank T hT := (bfsPerm T hT).symm` mapping each vertex to its
zero-indexed discovery rank. -/
noncomputable def bfsRank : Equiv.Perm (Fin (n + 1)) := (bfsPerm T hT).symm

/-- Definitional characterization of `SimpleGraph.bfsPerm`. -/
theorem bfsPerm_def (k : Fin (n + 1)) :
    bfsPerm T hT k = (bfsList T hT)[k.val]'(by rw [bfsList_length]; exact k.isLt) := by rfl

/-- Definitional unfolding of `SimpleGraph.bfsRank`. -/
theorem bfsRank_def : bfsRank T hT = (bfsPerm T hT).symm := by rfl

@[simp, grind =] theorem bfsPerm_symm : (bfsPerm T hT).symm = bfsRank T hT := by rfl

@[simp, grind =] theorem bfsRank_symm : (bfsRank T hT).symm = bfsPerm T hT := by rfl

/-- Evaluation of `SimpleGraph.bfsPerm` at rank `0`: the root `0` is visited first. -/
@[simp, grind =] theorem bfsPerm_zero : bfsPerm T hT 0 = 0 := by
  have h := bfsPerm_def T hT 0
  have h0 : 0 < (bfsList T hT).length := by rw [bfsList_length]; exact Nat.succ_pos n
  exact h.trans (by simp [bfsList_def, List.range_succ_eq_map])

/-- Evaluation of `SimpleGraph.bfsRank` at the root `0`. -/
@[simp, grind =] theorem bfsRank_zero : bfsRank T hT 0 = 0 :=
  (bfsPerm T hT).symm_apply_eq.mpr (bfsPerm_zero T hT).symm

/-- Characterization of `(bfsRank T hT v).1` as the list index in `bfsList T hT`. -/
theorem bfsRank_val_eq_idxOf (v : Fin (n + 1)) :
    (bfsRank T hT v).val = (bfsList T hT).idxOf v := by
  have heq : (bfsList T hT)[(bfsRank T hT v).val]'(by rw [bfsList_length]; exact
      (bfsRank T hT v).isLt) =
      v := by rw [← bfsPerm_def]; exact (bfsPerm T hT).apply_symm_apply v
  conv_rhs => rw [← heq]
  exact ((bfsList_nodup T hT).idxOf_getElem (bfsRank T hT v).val
    (by rw [bfsList_length]; exact (bfsRank T hT v).isLt)).symm

/-- For non-root vertices, `SimpleGraph.bfsRank` is strictly larger than `0`. -/
theorem bfsRank_pos_of_ne_zero {v : Fin (n + 1)} (hv : v ≠ 0) : 0 < bfsRank T hT v :=
  Fin.pos_of_ne_zero fun h ↦ hv ((bfsRank T hT).injective (h.trans (bfsRank_zero T hT).symm))

private lemma bfsList_idxOf_lt_iff {u v : Fin (n + 1)} :
    bfsRank T hT u < bfsRank T hT v ↔
      T.dist 0 u < T.dist 0 v ∨
        (T.dist 0 u = T.dist 0 v ∧
          (bfsLevel T hT (T.dist 0 u)).idxOf u < (bfsLevel T hT (T.dist 0 v)).idxOf v) := by
  change (bfsRank T hT u).val < (bfsRank T hT v).val ↔ _
  rw [bfsRank_val_eq_idxOf, bfsRank_val_eq_idxOf]
  have hdu := Nat.lt_succ_of_le (dist_le_of_isTree hT u)
  have hdv := Nat.lt_succ_of_le (dist_le_of_isTree hT v)
  rw [bfsList_def, idxOf_flatMap_lt_iff (L := List.range (n + 1)) (List.nodup_range (n := n + 1))
    (fun d _ ↦ bfsLevel_nodup T hT d)
    (fun _ _ _ _ hne w h1 h2 ↦ by rw [mem_bfsLevel_iff] at h1 h2; exact hne (h1.symm.trans h2))
    (List.mem_range.mpr hdu) (List.mem_range.mpr hdv)
    ((mem_bfsLevel_iff T hT).mpr rfl) ((mem_bfsLevel_iff T hT).mpr rfl),
    idxOf_range_eq hdu, idxOf_range_eq hdv]
  exact or_congr_right ⟨fun ⟨heq, hlt⟩ ↦ ⟨heq, by simpa [heq] using hlt⟩,
    fun ⟨heq, hlt⟩ ↦ ⟨heq, by simpa [heq] using hlt⟩⟩

/-- Distance monotonicity along `SimpleGraph.bfsRank`: earlier BFS rank implies no larger root
distance. -/
theorem dist_le_of_bfsRank_le {u v : Fin (n + 1)} (huv : bfsRank T hT u ≤ bfsRank T hT v) :
    T.dist 0 u ≤ T.dist 0 v := by
  rcases eq_or_lt_of_le huv with heq | hlt
  · obtain rfl : u = v := (bfsRank T hT).injective heq; exact le_rfl
  · rcases (bfsList_idxOf_lt_iff T hT).mp hlt with h | ⟨h, _⟩ <;> omega

/-- Strict root distance implies strictly smaller BFS rank. -/
theorem bfsRank_lt_of_dist_lt {u v : Fin (n + 1)} (huv : T.dist 0 u < T.dist 0 v) :
    bfsRank T hT u < bfsRank T hT v := (bfsList_idxOf_lt_iff T hT).mpr (Or.inl huv)

/-- **Parent-rank monotonicity**: for every non-root vertex `v ≠ 0`, its parent strictly precedes
`v` in BFS order. -/
theorem bfsRank_treeParent_lt {v : Fin (n + 1)} (hv : v ≠ 0) :
    bfsRank T hT (hT.treeParent 0 v) < bfsRank T hT v := by
  refine bfsRank_lt_of_dist_lt T hT ?_
  have hlen := hT.vertexLength_treeParent_add_one hv
  rw [vertexLength_def, vertexLength_def] at hlen; omega

/-- **Lexicographic BFS rank characterization**: for non-root vertices `u ≠ 0` and `v ≠ 0`,
`bfsRank T hT u < bfsRank T hT v` if and only if
`toLex (bfsRank T hT (hT.treeParent 0 u), u) < toLex (bfsRank T hT (hT.treeParent 0 v), v)`. -/
theorem bfsRank_lt_iff_lex {u v : Fin (n + 1)} (hu : u ≠ 0) (hv : v ≠ 0) :
    bfsRank T hT u < bfsRank T hT v ↔
      toLex (bfsRank T hT (hT.treeParent 0 u), u) <
        toLex (bfsRank T hT (hT.treeParent 0 v), v) := by
  let _ : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  have hfwd : ∀ {a b : Fin (n + 1)}, a ≠ 0 → b ≠ 0 → bfsRank T hT a < bfsRank T hT b →
      toLex (bfsRank T hT (hT.treeParent 0 a), a) <
        toLex (bfsRank T hT (hT.treeParent 0 b), b) := by
    intro a b ha hb hrank
    rw [Prod.Lex.toLex_lt_toLex]
    have hpa_len := hT.vertexLength_treeParent_add_one ha
    have hpb_len := hT.vertexLength_treeParent_add_one hb
    rw [vertexLength_def, vertexLength_def] at hpa_len hpb_len
    rcases (bfsList_idxOf_lt_iff T hT).mp hrank with hdlt | ⟨hdeq, hidx⟩
    · exact Or.inl (bfsRank_lt_of_dist_lt T hT (by omega))
    · obtain ⟨d, hd⟩ : ∃ d, T.dist 0 a = d + 1 := ⟨T.dist 0 (hT.treeParent 0 a), hpa_len.symm⟩
      have hpa_dist : T.dist 0 (hT.treeParent 0 a) = d := by omega
      have hpb_dist : T.dist 0 (hT.treeParent 0 b) = d := by omega
      rw [hd, hdeq.symm.trans hd, bfsLevel_succ] at hidx
      have hchild_a : a ∈ (hT.childrenFinset 0 (hT.treeParent 0 a)).sort (· ≤ ·) := by
        rw [Finset.mem_sort, hT.mem_childrenFinset_iff]; exact hT.isChild_treeParent ha
      have hchild_b : b ∈ (hT.childrenFinset 0 (hT.treeParent 0 b)).sort (· ≤ ·) := by
        rw [Finset.mem_sort, hT.mem_childrenFinset_iff]; exact hT.isChild_treeParent hb
      have hflat := (idxOf_flatMap_lt_iff (L := bfsLevel T hT d) (bfsLevel_nodup T hT d)
        (fun p _ ↦ Finset.sort_nodup _ _)
        (fun _ _ _ _ hne w h1 h2 ↦ by
          rw [Finset.mem_sort, hT.mem_childrenFinset_iff] at h1 h2
          exact hne (h1.unique_parent h2))
        ((mem_bfsLevel_iff T hT).mpr hpa_dist) ((mem_bfsLevel_iff T hT).mpr hpb_dist)
        hchild_a hchild_b).mp hidx
      rcases hflat with hpidx | ⟨hpeq, hsort⟩
      · exact Or.inl ((bfsList_idxOf_lt_iff T hT).mpr (Or.inr ⟨hpa_dist.trans hpb_dist.symm,
          by simpa [hpa_dist, hpb_dist] using hpidx⟩))
      · right; refine ⟨congrArg (bfsRank T hT) hpeq, ?_⟩
        rw [hpeq] at hsort
        have hmem_a : a ∈ (hT.childrenFinset 0 (hT.treeParent 0 b)).sort (· ≤ ·) :=
          hpeq ▸ hchild_a
        have hget := ((Finset.sortedLT_sort _).getElem_lt_getElem_iff
          (hi := List.idxOf_lt_length_of_mem hmem_a)
          (hj := List.idxOf_lt_length_of_mem hchild_b)).mpr hsort
        simpa [List.getElem_idxOf] using hget
  refine ⟨hfwd hu hv, fun hlex ↦ ?_⟩
  rcases lt_trichotomy (bfsRank T hT u) (bfsRank T hT v) with hlt | heq | hgt
  · exact hlt
  · obtain rfl : u = v := (bfsRank T hT).injective heq; exact absurd hlex (lt_irrefl _)
  · exact absurd (hfwd hv hu hgt) (not_lt_of_gt hlex)

/-- Explicit disjunction form of the lexicographic BFS rank characterization. -/
theorem bfsRank_lt_iff {u v : Fin (n + 1)} (hu : u ≠ 0) (hv : v ≠ 0) :
    bfsRank T hT u < bfsRank T hT v ↔
      bfsRank T hT (hT.treeParent 0 u) < bfsRank T hT (hT.treeParent 0 v) ∨
        (hT.treeParent 0 u = hT.treeParent 0 v ∧ u < v) := by
  rw [bfsRank_lt_iff_lex T hT hu hv, Prod.Lex.toLex_lt_toLex]
  simp [(bfsRank T hT).injective.eq_iff]

/-- Number of children of the `i`-th BFS vertex of a tree `T` on `Fin (n + 1)` rooted at `0`. -/
noncomputable def bfsChildCount (i : Fin (n + 1)) : ℕ :=
  let _ : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  (hT.childrenFinset 0 (bfsPerm T hT i)).card

/-- Definitional characterization of `SimpleGraph.bfsChildCount` in terms of `childrenFinset`. -/
theorem bfsChildCount_def [T.LocallyFinite] (i : Fin (n + 1)) :
    bfsChildCount T hT i = (hT.childrenFinset 0 (bfsPerm T hT i)).card := by
  dsimp only [bfsChildCount]; congr 1

/-- Counting characterization of `SimpleGraph.bfsChildCount` via non-root `treeParent` fibers. -/
theorem bfsChildCount_eq_card_filter (i : Fin (n + 1)) :
    bfsChildCount T hT i =
      (Finset.univ.filter fun j : Fin n ↦ hT.treeParent 0 j.succ = bfsPerm T hT i).card := by
  classical
  let _ : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  rw [bfsChildCount_def]; symm
  refine Finset.card_bij (fun j _ ↦ j.succ) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    (fun v hv ↦ ?_)
  · rw [Finset.mem_filter] at hj
    rw [hT.mem_childrenFinset_iff, ← hT.treeParent_eq_iff (Fin.succ_ne_zero j)]; exact hj.2
  · rw [hT.mem_childrenFinset_iff] at hv
    refine ⟨v.pred hv.ne_root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred v _⟩
    rw [Fin.succ_pred, hT.isAncestor_treeParent_of_isChild hv]

/-- The last vertex visited in BFS order is always a leaf (has `0` children). -/
@[simp, grind =] theorem bfsChildCount_last : bfsChildCount T hT (Fin.last n) = 0 := by
  rw [bfsChildCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hpar
  have hlt := bfsRank_treeParent_lt T hT (Fin.succ_ne_zero j)
  rw [hpar, bfsRank_def, Equiv.symm_apply_apply] at hlt
  exact (Fin.le_last _).not_gt hlt

end BfsTraversal

end SimpleGraph

namespace Combinatorics

open SimpleGraph

/-! ### 2. Chassaing–Marckert Rooted BFS Tree–Parking Bijection -/

section BfsParkingBijection

private def permConsZero {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun k ↦ (σ k).succ)
  invFun := Fin.cases 0 (fun k ↦ (σ.symm k).succ)
  left_inv := Fin.cases rfl (fun k ↦ by simp)
  right_inv := Fin.cases rfl (fun k ↦ by simp)

private lemma permConsZero_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : permConsZero σ 0 = 0 := rfl

private lemma permConsZero_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    permConsZero σ k.succ = (σ k).succ := rfl

private noncomputable def bfsTailPerm {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun k : Fin n ↦
      (bfsPerm T hT k.succ).pred fun h0 ↦ by
        rw [← bfsPerm_zero T hT] at h0
        exact Fin.succ_ne_zero k ((bfsPerm T hT).injective h0))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ hij ↦
      Fin.succ_injective _ ((bfsPerm T hT).injective (by simpa using congrArg Fin.succ hij)), rfl⟩)

private lemma permConsZero_bfsTailPerm {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    permConsZero (bfsTailPerm T hT) = bfsPerm T hT := by
  ext m
  refine Fin.cases (congrArg Fin.val (bfsPerm_zero T hT).symm) (fun k ↦ ?_) m
  rw [permConsZero_succ]
  exact congrArg Fin.val (Fin.succ_pred (bfsPerm T hT k.succ) (fun h0 ↦ by
    rw [← bfsPerm_zero T hT] at h0; exact Fin.succ_ne_zero k ((bfsPerm T hT).injective h0)))

private lemma bfsRank_treeParent_succ_lt {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    (j : Fin n) : (bfsRank T hT (hT.treeParent 0 j.succ)).val < n :=
  lt_of_lt_of_le (bfsRank_treeParent_lt T hT (Fin.succ_ne_zero j))
    (Nat.le_of_lt_succ (bfsRank T hT j.succ).isLt)

/-- Forward Chassaing–Marckert map sending a labeled tree `T` on `Fin (n + 1)` rooted at `0` to
the parking function `j ↦ bfsRank T (treeParent 0 j.succ)`. -/
noncomputable def treeToParking {n : ℕ} (T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree}) :
    {x : Fin n → Fin n // IsParkingFunction x} :=
  ⟨fun j : Fin n ↦
      ⟨(bfsRank T.val T.property
          (T.property.treeParent 0 j.succ)).val, bfsRank_treeParent_succ_lt T.val T.property j⟩,
    (isParkingFunction_iff_exists_perm_le _).mpr
      ⟨bfsTailPerm T.val T.property, fun k ↦ by
        have hlt := bfsRank_treeParent_lt T.val T.property
          (show (bfsTailPerm T.val T.property k).succ ≠ 0 from Fin.succ_ne_zero _)
        have hk_rank : bfsRank T.val T.property (bfsTailPerm T.val T.property k).succ = k.succ := by
          rw [← permConsZero_succ, permConsZero_bfsTailPerm, bfsRank_def, Equiv.symm_apply_apply]
        rw [hk_rank] at hlt
        change (bfsRank T.val T.property (T.property.treeParent 0
            (bfsTailPerm T.val T.property k).succ)).val ≤ k.val
        have hlt' : (bfsRank T.val T.property (T.property.treeParent 0
            (bfsTailPerm T.val T.property k).succ)).val < k.val + 1 :=
          hlt
        omega⟩⟩

/-- Definitional unfolding of `Combinatorics.treeToParking`. -/
theorem treeToParking_def {n : ℕ} (T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree}) :
    (treeToParking T).val = fun j : Fin n ↦
      ⟨(bfsRank T.val T.property (T.property.treeParent 0 j.succ)).val,
        lt_of_lt_of_le (bfsRank_treeParent_lt T.val T.property (Fin.succ_ne_zero j))
          (Nat.le_of_lt_succ (bfsRank T.val T.property j.succ).isLt)⟩ := by rfl

/-- Coordinate evaluation of `Combinatorics.treeToParking`. -/
@[simp, grind =] theorem treeToParking_apply_val {n : ℕ}
    (T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree}) (j : Fin n) :
    ((treeToParking T).val j).val =
        (bfsRank T.val T.property (T.property.treeParent 0 j.succ)).val := by rfl

private def parkingParentRank {n : ℕ} (x : Fin n → Fin n) (j : Fin n) : Fin (n + 1) :=
  (x j).castSucc

private lemma parkingParentRank_lt {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (k : Fin n) : parkingParentRank x (Tuple.sort x k) < k.succ :=
  Nat.lt_succ_of_le ((isParkingFunction_iff_comp_sort_le x).mp hx k)

private def parkingToGraph {n : ℕ} (x : Fin n → Fin n) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromEdgeSet
    (Set.range fun j : Fin n ↦ s(j.succ, permConsZero (Tuple.sort x) (parkingParentRank x j)))

private lemma parkingToGraph_adj_iff {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (a b : Fin (n + 1)) :
    (parkingToGraph x).Adj a b ↔
      ∃ j : Fin n, s(a, b) = s(j.succ, permConsZero (Tuple.sort x) (parkingParentRank x j)) := by
  rw [parkingToGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_range]
  refine ⟨fun ⟨⟨j, hj⟩, _⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j, hj.symm⟩, fun hab ↦ ?_⟩⟩
  subst hab; let k := (Tuple.sort x).symm j
  have hjk : j = Tuple.sort x k := ((Tuple.sort x).apply_symm_apply j).symm
  have hleft : j.succ = permConsZero (Tuple.sort x) k.succ := by rw [permConsZero_succ, ← hjk]
  rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have heq := h1.symm.trans h2; rw [hleft, hjk] at heq
    exact (parkingParentRank_lt hx k).ne ((permConsZero (Tuple.sort x)).injective heq).symm
  · have heq := h2.symm.trans h1; rw [hleft, hjk] at heq
    exact (parkingParentRank_lt hx k).ne ((permConsZero (Tuple.sort x)).injective heq).symm

private lemma parkingToGraph_adj_parent {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (j : Fin n) :
    (parkingToGraph x).Adj j.succ (permConsZero (Tuple.sort x) (parkingParentRank x j)) :=
  (parkingToGraph_adj_iff hx _ _).mpr ⟨j, rfl⟩

private lemma parkingToGraph_isTree {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    (parkingToGraph x).IsTree := by
  let ord := permConsZero (Tuple.sort x)
  have hreach_lt : ∀ m : ℕ, ∀ hm : m < n + 1,
      (parkingToGraph x).Reachable 0 (ord ⟨m, hm⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero => change (parkingToGraph x).Reachable 0 (ord 0); rw [permConsZero_zero]
      | succ k =>
        let kf : Fin n := ⟨k, Nat.succ_lt_succ_iff.mp hm⟩
        let pr := parkingParentRank x (Tuple.sort x kf)
        have hstep : (parkingToGraph x).Adj (ord pr) (ord kf.succ) := by
          rw [permConsZero_succ]; exact (parkingToGraph_adj_parent hx (Tuple.sort x kf)).symm
        exact (ih pr.val (parkingParentRank_lt hx kf) pr.isLt).trans hstep.reachable
  have hconn : (parkingToGraph x).Connected := SimpleGraph.Connected.mk fun u v ↦ by
    have hu := hreach_lt (ord.symm u).val (ord.symm u).isLt
    have hv := hreach_lt (ord.symm v).val (ord.symm v).isLt
    rw [show ord ⟨(ord.symm u).val, (ord.symm u).isLt⟩ = u by simp] at hu
    rw [show ord ⟨(ord.symm v).val, (ord.symm v).isLt⟩ = v by simp] at hv
    exact hu.symm.trans hv
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  obtain ⟨w, hw_fin, hw_max⟩ := Finset.exists_max_image c.support.toFinset
    (fun z ↦ (ord.symm z).val) ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hw_mem : w ∈ c.support := List.mem_toFinset.mp hw_fin
  have hw_pos : 0 < (ord.symm w).val := by
    by_contra h0; have h0' : (ord.symm w).val = 0 := by omega
    have hv0 : ord.symm v = 0 := Fin.ext (Nat.le_zero.mp
      (h0' ▸ hw_max v (List.mem_toFinset.mpr c.start_mem_support)))
    have hs0 : ord.symm c.snd = 0 := Fin.ext (Nat.le_zero.mp
      (h0' ▸ hw_max c.snd (List.mem_toFinset.mpr (c.getVert_mem_support 1))))
    exact (c.adj_snd hc.not_nil).ne (ord.symm.injective (hv0.trans hs0.symm))
  obtain ⟨k, hk⟩ : ∃ k : Fin n, ord.symm w = k.succ :=
    ⟨⟨(ord.symm w).val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
  have hw_eq' : w = (Tuple.sort x k).succ := by
    rw [← ord.apply_symm_apply w, hk, permConsZero_succ]
  let c' := c.rotate w hw_mem
  have hc' : c'.IsCycle := hc.rotate hw_mem
  have hadj_uniq : ∀ z, z ∈ c'.support → (parkingToGraph x).Adj w z →
      z = ord (parkingParentRank x (Tuple.sort x k)) := by
    intro z hz hwa
    have hle := hw_max z (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hw_mem).mp hz))
    obtain ⟨j, hj⟩ := (parkingToGraph_adj_iff hx w z).mp hwa
    rcases Sym2.eq_iff.mp hj with ⟨hwj, hzj⟩ | ⟨hwj, hzj⟩
    · have hjk : j = Tuple.sort x k := Fin.succ_injective _ (hwj.symm.trans hw_eq')
      dsimp only [ord]; rw [hzj, hjk]
    · have hpr : ord.symm w = parkingParentRank x j := by
        dsimp only [ord]; rw [hwj, Equiv.symm_apply_apply]
      have hzk : ord.symm z = ((Tuple.sort x).symm j).succ := by
        rw [hzj]; have hlj : j.succ = ord ((Tuple.sort x).symm j).succ := by
          dsimp only [ord]; rw [permConsZero_succ]; simp
        rw [hlj, ord.symm_apply_apply]
      have hlt_j := parkingParentRank_lt hx ((Tuple.sort x).symm j)
      simp only [Equiv.apply_symm_apply] at hlt_j; rw [← hpr, hk] at hlt_j
      have hlt_z : (ord.symm w).val < (ord.symm z).val := by rw [hk, hzk]; exact hlt_j
      omega
  have hpen_mem : c'.penultimate ∈ c'.support := by
    dsimp [Walk.penultimate]; exact c'.getVert_mem_support (c'.length - 1)
  exact hc'.snd_ne_penultimate
    ((hadj_uniq _ (c'.getVert_mem_support 1) (c'.adj_snd hc'.not_nil)).trans
      (hadj_uniq _ hpen_mem (c'.adj_penultimate hc'.not_nil).symm).symm)

private def parkingRankDepthNat {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if hk : k < n then
      have hlt_pr : (parkingParentRank x (Tuple.sort x ⟨k, hk⟩)).val < k + 1 :=
        parkingParentRank_lt hx ⟨k, hk⟩
      parkingRankDepthNat hx (parkingParentRank x (Tuple.sort x ⟨k, hk⟩)).val + 1
    else 0
termination_by m => m

private lemma parkingRankDepthNat_succ {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (k : Fin n) :
    parkingRankDepthNat hx k.succ.val =
      parkingRankDepthNat hx (parkingParentRank x (Tuple.sort x k)).val + 1 := by
  rw [Fin.val_succ, parkingRankDepthNat, dite_eq_left_of_eq_true (eq_true k.isLt)]

private lemma dist_parkingToGraph_eq {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (m : Fin (n + 1)) :
    (parkingToGraph x).dist 0 (permConsZero (Tuple.sort x) m) = parkingRankDepthNat hx m.val := by
  let hT := parkingToGraph_isTree hx; let ord := permConsZero (Tuple.sort x)
  suffices ∀ k : ℕ, ∀ hk : k < n + 1,
      ∃ p : (parkingToGraph x).Walk (ord ⟨k, hk⟩) 0,
        p.IsPath ∧ p.length = parkingRankDepthNat hx k ∧
        ∀ z ∈ p.support, (ord.symm z).val ≤ k by
    obtain ⟨mv, hm⟩ := m; obtain ⟨p, hp, hlen, _⟩ := this mv hm
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp.reverse,
      Walk.length_reverse, hlen]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      have hord0 : ord ⟨0, hk⟩ = 0 := by
        rw [show (⟨0, hk⟩ : Fin (n + 1)) = 0 from rfl, permConsZero_zero]
      let p₀ : (parkingToGraph x).Walk (ord ⟨0, hk⟩) 0 := Walk.nil.copy hord0.symm rfl
      have hp₀ : p₀.IsPath := by
        have : ∀ {v} (hv : (0 : Fin (n + 1)) = v),
            (Walk.nil.copy hv (rfl : (0 : Fin (n + 1)) = 0) :
              (parkingToGraph x).Walk v 0).IsPath := by
          rintro _ rfl; exact Walk.IsPath.nil
        exact this hord0.symm
      have hlen₀ : p₀.length = 0 := by
        have : ∀ {v} (hv : (0 : Fin (n + 1)) = v),
            (Walk.nil.copy hv (rfl : (0 : Fin (n + 1)) = 0) :
              (parkingToGraph x).Walk v 0).length = 0 := by
          rintro _ rfl; rfl
        exact this hord0.symm
      have hsupp₀ : p₀.support = [0] := by
        have : ∀ {v} (hv : (0 : Fin (n + 1)) = v),
            (Walk.nil.copy hv (rfl : (0 : Fin (n + 1)) = 0) :
              (parkingToGraph x).Walk v 0).support = [0] := by
          rintro _ rfl; rfl
        exact this hord0.symm
      refine ⟨p₀, hp₀, by rw [hlen₀, parkingRankDepthNat], fun z hz ↦ ?_⟩
      rw [hsupp₀, List.mem_singleton] at hz; subst hz
      have h0 : ord.symm 0 = 0 := ord.symm_apply_eq.mpr (permConsZero_zero _).symm
      rw [h0]; rfl
    | succ r =>
      let rf : Fin n := ⟨r, Nat.succ_lt_succ_iff.mp hk⟩
      let pr := parkingParentRank x (Tuple.sort x rf)
      have hlt : pr.val < r + 1 := parkingParentRank_lt hx rf
      obtain ⟨sub, hsub_p, hsub_len, hsub_supp⟩ := ih pr.val hlt (lt_trans hlt hk)
      have hadj : (parkingToGraph x).Adj (ord rf.succ) (ord ⟨pr.val, lt_trans hlt hk⟩) := by
        rw [permConsZero_succ]; exact parkingToGraph_adj_parent hx (Tuple.sort x rf)
      have hnot : ord rf.succ ∉ sub.support := fun hmem ↦ by
        have hle := hsub_supp (ord rf.succ) hmem
        simp only [ord.symm_apply_apply] at hle; change r + 1 ≤ pr.val at hle; omega
      refine ⟨Walk.cons hadj sub, (Walk.cons_isPath_iff hadj sub).mpr ⟨hsub_p, hnot⟩,
        by rw [Walk.length_cons, hsub_len]; exact (parkingRankDepthNat_succ hx rf).symm,
        fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · simp [ord]
      · exact (hsub_supp z hz').trans hlt.le

private lemma treeParent_parkingToGraph {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (j : Fin n) :
    (parkingToGraph_isTree hx).treeParent 0 j.succ =
      permConsZero (Tuple.sort x) (parkingParentRank x j) := by
  let hT := parkingToGraph_isTree hx; let k := (Tuple.sort x).symm j
  have hjk : j = Tuple.sort x k := ((Tuple.sort x).apply_symm_apply j).symm
  have hj_ord : j.succ = permConsZero (Tuple.sort x) k.succ := by rw [permConsZero_succ, ← hjk]
  refine (hT.treeParent_eq_iff (Fin.succ_ne_zero j)).mpr
    (hT.isChild_iff_adj_and_dist_eq.mpr ⟨(parkingToGraph_adj_parent hx j).symm, ?_⟩)
  rw [hj_ord, dist_parkingToGraph_eq hx k.succ, dist_parkingToGraph_eq hx (parkingParentRank x j),
    hjk, parkingRankDepthNat_succ hx k]

private lemma bfsPerm_parkingToGraph {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    bfsPerm (parkingToGraph x) (parkingToGraph_isTree hx) = permConsZero (Tuple.sort x) := by
  let hT := parkingToGraph_isTree hx; let ord := permConsZero (Tuple.sort x)
  have hstrict : StrictMono (fun m : Fin (n + 1) ↦ bfsRank (parkingToGraph x) hT (ord m)) := by
    have hlt_val : ∀ m₂ : ℕ, ∀ hm₂ : m₂ < n + 1, ∀ m₁ : Fin (n + 1),
        m₁.val < m₂ → bfsRank (parkingToGraph x) hT (ord m₁) <
          bfsRank (parkingToGraph x) hT (ord ⟨m₂, hm₂⟩) := by
      intro m₂
      induction m₂ using Nat.strong_induction_on with
      | ind m₂ ih =>
        intro hm₂ m₁ hm
        cases m₂ with
        | zero => omega
        | succ k₂ =>
          let k₂f : Fin n := ⟨k₂, Nat.succ_lt_succ_iff.mp hm₂⟩
          rcases Fin.eq_zero_or_eq_succ m₁ with rfl | ⟨k₁, rfl⟩
          · simp only [ord, permConsZero_zero, bfsRank_zero]
            exact bfsRank_pos_of_ne_zero _ hT
              (by change ord k₂f.succ ≠ 0; rw [permConsZero_succ]; exact Fin.succ_ne_zero _)
          · rw [Fin.val_succ] at hm
            have hk : k₁ < k₂f := by change k₁.val < k₂; omega
            have hk1_ne : ord k₁.succ ≠ 0 := by rw [permConsZero_succ]; exact Fin.succ_ne_zero _
            have hk2_ne : ord k₂f.succ ≠ 0 := by rw [permConsZero_succ]; exact Fin.succ_ne_zero _
            change bfsRank (parkingToGraph x) hT (ord k₁.succ) <
              bfsRank (parkingToGraph x) hT (ord k₂f.succ)
            rw [bfsRank_lt_iff_lex (parkingToGraph x) hT hk1_ne hk2_ne, Prod.Lex.toLex_lt_toLex,
              show hT.treeParent 0 (ord k₁.succ) = ord (parkingParentRank x (Tuple.sort x k₁)) by
                rw [permConsZero_succ]; exact treeParent_parkingToGraph hx (Tuple.sort x k₁),
              show hT.treeParent 0 (ord k₂f.succ) = ord (parkingParentRank x (Tuple.sort x k₂f)) by
                rw [permConsZero_succ]; exact treeParent_parkingToGraph hx (Tuple.sort x k₂f)]
            have hlt2 := parkingParentRank_lt hx k₂f
            rcases eq_or_lt_of_le ((Tuple.monotone_sort x) hk.le) with heqx | hltx
            · refine Or.inr ⟨congrArg (fun p ↦ bfsRank (parkingToGraph x) hT (ord p))
                (congrArg Fin.castSucc heqx), ?_⟩
              rw [permConsZero_succ, permConsZero_succ, Fin.succ_lt_succ_iff]
              exact lt_of_le_of_ne (Tuple.isStable_sort x hk.le heqx)
                ((Tuple.sort x).injective.ne hk.ne)
            · exact Or.inl (ih (parkingParentRank x (Tuple.sort x k₂f)).val hlt2
                (parkingParentRank x (Tuple.sort x k₂f)).isLt _ hltx)
    intro m₁ m₂ hm
    exact (show (⟨m₂.val, m₂.isLt⟩ : Fin (n + 1)) =
        m₂ from Fin.ext rfl) ▸ hlt_val m₂.val m₂.isLt m₁ hm
  have hperm : (bfsRank (parkingToGraph x) hT * ord : Equiv.Perm (Fin (n + 1))) = 1 :=
    (Equiv.Perm.monotone_iff _).mp hstrict.monotone
  ext m
  exact congrArg Fin.val ((bfsPerm (parkingToGraph x) hT).symm_apply_eq.mp
    (DFunLike.congr_fun hperm m)).symm

/-- Inverse Chassaing–Marckert map sending a parking function `x : Fin n → Fin n` to a labeled
tree on `Fin (n + 1)` rooted at `0`. -/
noncomputable def parkingToTree {n : ℕ} (x : {x : Fin n → Fin n // IsParkingFunction x}) :
    {T : SimpleGraph (Fin (n + 1)) // T.IsTree} :=
        ⟨parkingToGraph x.val, parkingToGraph_isTree x.property⟩

/-- Definitional characterization of the edge adjacency of `Combinatorics.parkingToTree`. -/
theorem parkingToTree_def {n : ℕ} (x : {x : Fin n → Fin n // IsParkingFunction x}) :
    (parkingToTree x).val = SimpleGraph.fromEdgeSet
      (Set.range fun j : Fin n ↦
        s(j.succ, Fin.cases 0 (fun k ↦ (Tuple.sort x.val k).succ) (x.val j).castSucc)) := by rfl

private theorem treeToParking_parkingToTree {n : ℕ}
    (x : {x : Fin n → Fin n // IsParkingFunction x}) : treeToParking (parkingToTree x) = x := by
  ext j; rw [treeToParking_apply_val]
  change (bfsRank (parkingToGraph x.val) (parkingToGraph_isTree x.property)
    ((parkingToGraph_isTree x.property).treeParent 0 j.succ)).val = (x.val j).val
  rw [treeParent_parkingToGraph x.property j, ← bfsPerm_parkingToGraph x.property, bfsRank_def,
    Equiv.symm_apply_apply]; rfl

private theorem parkingToTree_treeToParking {n : ℕ}
    (T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree}) : parkingToTree (treeToParking T) = T := by
  ext a b; rw [parkingToTree, parkingToGraph_adj_iff (treeToParking T).property]
  let x := (treeToParking T).val
  have hstrict : StrictMono (bfsTailPerm T.val T.property |>.trans <| Tuple.graphEquiv₁ x) := by
    intro k₁ k₂ hk
    change toLex (x (bfsTailPerm T.val T.property k₁), bfsTailPerm T.val T.property k₁) <
      toLex (x (bfsTailPerm T.val T.property k₂), bfsTailPerm T.val T.property k₂)
    rw [Prod.Lex.toLex_lt_toLex]
    have hlt_ord : bfsRank T.val T.property (bfsTailPerm T.val T.property k₁).succ <
        bfsRank T.val T.property (bfsTailPerm T.val T.property k₂).succ := by
      rw [← permConsZero_succ, ← permConsZero_succ, permConsZero_bfsTailPerm, bfsRank_def,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Fin.succ_lt_succ_iff.mpr hk
    have hlex := (bfsRank_lt_iff_lex T.val T.property (Fin.succ_ne_zero _)
        (Fin.succ_ne_zero _)).mp hlt_ord
    rw [Prod.Lex.toLex_lt_toLex] at hlex; dsimp only at hlex
    rcases hlex with hp | ⟨hp, hv⟩
    · exact Or.inl hp
    · refine Or.inr ⟨Fin.ext ?_, Fin.succ_lt_succ_iff.mp hv⟩
      rw [treeToParking_apply_val, treeToParking_apply_val]; exact congrArg Fin.val hp
  have hord : permConsZero (Tuple.sort x) = bfsPerm T.val T.property := by
    rw [(Tuple.eq_sort_iff'.mpr hstrict).symm, permConsZero_bfsTailPerm]
  have hpar : ∀ j : Fin n,
      permConsZero (Tuple.sort x) (parkingParentRank x j) = T.property.treeParent 0 j.succ :=
          fun j ↦ by
    rw [hord, show parkingParentRank x j =
        bfsRank T.val T.property (T.property.treeParent 0 j.succ) from
      Fin.ext (treeToParking_apply_val T j), bfsRank_def, Equiv.apply_symm_apply]
  dsimp only [x] at hpar; simp_rw [hpar]
  refine ⟨fun ⟨j, hj⟩ ↦ (Sym2.eq_iff.mp hj).elim
      (fun ⟨ha, hb⟩ ↦ by subst ha hb; exact (T.property.adj_treeParent (Fin.succ_ne_zero j)).symm)
      (fun ⟨ha, hb⟩ ↦ by subst ha hb; exact T.property.adj_treeParent (Fin.succ_ne_zero j)),
    fun hadj ↦ ?_⟩
  rcases (T.property.adj_iff_isChild_or_isChild (o := 0)).mp hadj with hc | hc
  · refine ⟨b.pred hc.ne_root, ?_⟩
    rw [Fin.succ_pred, T.property.isAncestor_treeParent_of_isChild hc, Sym2.eq_swap]
  · refine ⟨a.pred hc.ne_root, ?_⟩; rw [Fin.succ_pred, T.property.isAncestor_treeParent_of_isChild
      hc]

/-- **Chassaing–Marckert rooted BFS bijection**: explicit equivalence between labeled trees on
`Fin (n + 1)` (rooted at `0`) and parking functions of length `n`. -/
noncomputable def treeBfsParkingEquiv (n : ℕ) :
    {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ≃ {x : Fin n → Fin n // IsParkingFunction x} where
  toFun := treeToParking
  invFun := parkingToTree
  left_inv := parkingToTree_treeToParking
  right_inv := treeToParking_parkingToTree

/-- Definitional unfolding of `Combinatorics.treeBfsParkingEquiv`. -/
theorem treeBfsParkingEquiv_def (n : ℕ) :
    ⇑(treeBfsParkingEquiv n) = treeToParking ∧
      ⇑(treeBfsParkingEquiv n).symm = parkingToTree := by exact ⟨rfl, rfl⟩

/-- Forward evaluation of `Combinatorics.treeBfsParkingEquiv`. -/
@[simp, grind =] theorem treeBfsParkingEquiv_apply (n : ℕ)
    (T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree}) :
    treeBfsParkingEquiv n T = treeToParking T := by rfl

/-- Inverse evaluation of `Combinatorics.treeBfsParkingEquiv`. -/
@[simp, grind =] theorem treeBfsParkingEquiv_symm_apply (n : ℕ)
    (x : {x : Fin n → Fin n // IsParkingFunction x}) :
    (treeBfsParkingEquiv n).symm x = parkingToTree x := by rfl

/-- Nontrivial positive and negative witness for `Combinatorics.treeBfsParkingEquiv` on `Fin 3`:
`pathGraph 3` (`0 — 1 — 2`) corresponds to `![0, 1]` and its inverse recovers `pathGraph 3`,
while `cycleGraph 3` is not a tree and `![1, 1]` is not a parking function. -/
theorem treeBfsParkingEquiv_witness_fin3 :
    (treeBfsParkingEquiv 2 ⟨SimpleGraph.pathGraph 3,
        SimpleGraph.isTree_pathGraph_add_one 2⟩).val = ![0, 1] ∧
      (treeBfsParkingEquiv 2).symm ⟨![0, 1], isParkingFunction_witness_fin2⟩ =
        ⟨SimpleGraph.pathGraph 3, SimpleGraph.isTree_pathGraph_add_one 2⟩ ∧
      ¬ (SimpleGraph.cycleGraph 3).IsTree ∧ ¬ IsParkingFunction (![1, 1] : Fin 2 → Fin 2) := by
  let T : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  have hT : T.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
  have h01 : T.Adj 0 1 := by simp [T, SimpleGraph.pathGraph_adj]
  have h12 : T.Adj 1 2 := by simp [T, SimpleGraph.pathGraph_adj]
  have hd1 : T.dist 0 1 = 1 := T.dist_eq_one_iff_adj.mpr h01
  have hd2 : T.dist 0 2 = 2 := by
    have hp : (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil)).IsPath := by
      simp [SimpleGraph.Walk.isPath_def]
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp]; rfl
  have hpar1 : hT.treeParent 0 1 = 0 := (hT.treeParent_eq_iff (by decide)).mpr
    ((hT.isChild_iff_adj_and_dist_eq).mpr ⟨h01, by rw [hd1, T.dist_self]⟩)
  have hpar2 : hT.treeParent 0 2 = 1 := (hT.treeParent_eq_iff (by decide)).mpr
    ((hT.isChild_iff_adj_and_dist_eq).mpr ⟨h12, by omega⟩)
  have hrank1 : bfsRank T hT 1 = 1 := by
    let _ : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
    have hc0 : hT.childrenFinset 0 0 = {1} := by
      ext v; rw [hT.mem_childrenFinset_iff, hT.isChild_iff_adj_and_dist_eq, Finset.mem_singleton]
      fin_cases v <;> simp [T, SimpleGraph.pathGraph_adj, hd1]
    have hc1 : hT.childrenFinset 0 1 = {2} := by
      ext v; rw [hT.mem_childrenFinset_iff, hT.isChild_iff_adj_and_dist_eq, Finset.mem_singleton]
      fin_cases v
      · simp [T, SimpleGraph.pathGraph_adj, hd1]
      · simp [T]
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨h12, by dsimp; omega⟩⟩
    have hlist : bfsList T hT = [0, 1, 2] := by
      rw [bfsList_def, show List.range 3 = [0, 1, 2] by rfl]
      simp [bfsLevel_zero, bfsLevel_succ, hc0, hc1]
    exact (bfsPerm T hT).symm_apply_eq.mpr (by simpa [hlist] using (bfsPerm_def T hT 1).symm)
  have hfwd : (treeBfsParkingEquiv 2 ⟨T, hT⟩).val = ![0, 1] := by
    funext j; fin_cases j <;> ext <;> simp [hpar1, hpar2, hrank1]
  have hnot_cyc : ¬ (SimpleGraph.cycleGraph 3).IsTree := fun hc ↦
    (SimpleGraph.isAcyclic_iff_free_cycleGraph.mp hc.isAcyclic 3 le_rfl)
      ⟨SimpleGraph.Copy.id (SimpleGraph.cycleGraph 3)⟩
  refine ⟨hfwd, ?_, hnot_cyc, not_isParkingFunction_witness_fin2⟩
  have heq : (⟨![0, 1], isParkingFunction_witness_fin2⟩ :
      {x : Fin 2 → Fin 2 // IsParkingFunction x}) = treeBfsParkingEquiv 2 ⟨T, hT⟩ :=
    Subtype.ext hfwd.symm
  rw [heq, Equiv.symm_apply_apply]

end BfsParkingBijection

/-! ### 3. BFS Child-Count Vector and Poisson(1) Excursion Bridge -/

section PoissonExcursion

open MeasureTheory ProbabilityTheory

private lemma sum_filter_le_castSucc {n : ℕ} (f : Fin (n + 1) → ℕ) (k : Fin n) :
    ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), f i =
      ∑ j ∈ Finset.univ.filter (· ≤ k), f j.castSucc := by
  symm
  refine Finset.sum_bij (fun j _ ↦ j.castSucc)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  have hne : i ≠ Fin.last n := ((Finset.mem_filter.mp hi).2.trans_lt (Fin.castSucc_lt_last k)).ne
  refine ⟨i.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    Fin.castSucc_castPred i hne⟩
  rw [← Fin.castSucc_le_castSucc_iff, Fin.castSucc_castPred i hne]
  exact (Finset.mem_filter.mp hi).2

/-- Exact identification of `SimpleGraph.bfsChildCount` on `Fin n` with `occupationCount` of
`Combinatorics.treeToParking`. -/
theorem bfsChildCount_castSucc_eq_occupationCount {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hT : T.IsTree) (i : Fin n) :
    SimpleGraph.bfsChildCount T hT i.castSucc =
      occupationCount (treeToParking ⟨T, hT⟩).val i := by
  rw [SimpleGraph.bfsChildCount_eq_card_filter, occupationCount_apply]
  refine Finset.card_bij (fun j _ ↦ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ h) (fun j hj ↦ ?_)
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
    rw [treeToParking_apply_val, hj.2, bfsRank_def, Equiv.symm_apply_apply, Fin.val_castSucc]
  · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hval : (bfsRank T hT (hT.treeParent 0 j.succ)).val = i.val := by
      simpa [treeToParking_apply_val] using congrArg Fin.val (Finset.mem_filter.mp hj).2
    exact (bfsPerm T hT).symm_apply_eq.mp (Fin.ext hval)

/-- Total BFS child count across all `n + 1` vertices of a tree on `Fin (n + 1)` equals `n`. -/
@[simp] theorem sum_bfsChildCount {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    ∑ i : Fin (n + 1), SimpleGraph.bfsChildCount T hT i = n := by
  rw [Fin.sum_univ_castSucc, SimpleGraph.bfsChildCount_last, add_zero]
  simp_rw [bfsChildCount_castSucc_eq_occupationCount]; exact sum_occupationCount _

/-- Prefix ballot lower bound for `SimpleGraph.bfsChildCount`: at every strict prefix `k : Fin n`,
at least `k.1 + 1` children have already been discovered. -/
theorem bfsChildCount_prefix_ge {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    (k : Fin n) :
    k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), SimpleGraph.bfsChildCount T hT i := by
  have hpc := (isParkingCount_iff (c := occupationCount (treeToParking ⟨T, hT⟩).val)).mp
    ((isParkingFunction_iff_isParkingCount _).mp (treeToParking ⟨T, hT⟩).property)
  rw [sum_filter_le_castSucc]; simp_rw [bfsChildCount_castSucc_eq_occupationCount]; exact hpc.2 k

/-- Any BFS child-count vector satisfying the strict-prefix ballot lower bounds and total sum `n`
must vanish at `Fin.last n`. -/
theorem last_eq_zero_of_excursion {n : ℕ} {c : Fin (n + 1) → ℕ}
    (hbal : ∀ k : Fin n, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), c i)
    (hsum : ∑ i : Fin (n + 1), c i = n) : c (Fin.last n) = 0 := by
  cases n with
  | zero => simpa using hsum
  | succ m =>
    have hb := hbal (Fin.last m)
    rw [sum_filter_le_castSucc, show Finset.univ.filter (· ≤ Fin.last m) = Finset.univ by
      ext j; simp [Fin.le_last]] at hb
    rw [Fin.sum_univ_castSucc] at hsum
    change m + 1 ≤ ∑ j : Fin (m + 1), c j.castSucc at hb; omega

private lemma isParkingCount_castSucc_iff {n : ℕ} {c : Fin (n + 1) → ℕ} :
    ((∀ k : Fin n, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), c i) ∧
        ∑ i : Fin (n + 1), c i = n) ↔
      c (Fin.last n) = 0 ∧
        IsParkingCount (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ c i.castSucc) := by
  let c' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ c i.castSucc
  have hdeg : c'.degree = ∑ i : Fin n, c i.castSucc := by rw [Finsupp.degree_eq_sum]; rfl
  constructor
  · rintro ⟨hbal, hsum⟩
    have hlast := last_eq_zero_of_excursion hbal hsum
    refine ⟨hlast, (isParkingCount_iff (c := c')).mpr ⟨?_, fun k ↦ ?_⟩⟩
    · rw [hdeg]; rw [Fin.sum_univ_castSucc, hlast, add_zero] at hsum; exact hsum
    · have hk := hbal k; rw [sum_filter_le_castSucc] at hk; exact hk
  · rintro ⟨hlast, hpc⟩
    rw [isParkingCount_iff (c := c')] at hpc
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [sum_filter_le_castSucc]; exact hpc.2 k
    · rw [Fin.sum_univ_castSucc, hlast, add_zero, ← hdeg]; exact hpc.1

private lemma prod_factorial_castSucc_eq {n : ℕ} {c : Fin (n + 1) → ℕ}
    (hlast : c (Fin.last n) = 0) :
    (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ c i.castSucc).prod (fun _ m ↦ m.factorial) =
      ∏ i : Fin (n + 1), (c i).factorial := by
  rw [Finsupp.prod]
  have hprod : ∏ i ∈ (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ c i.castSucc).support,
      ((Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ c i.castSucc) i).factorial =
      ∏ i : Fin n, (c i.castSucc).factorial :=
    Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero]
  rw [hprod, Fin.prod_univ_castSucc, hlast, Nat.factorial_zero, mul_one]

/-- Exact enumeration of trees on `Fin (n + 1)` with a prescribed BFS child-count vector `c`
satisfying the strict-prefix ballot condition and total child sum `n` (product form). -/
theorem card_filter_bfsChildCount_eq {n : ℕ} (c : Fin (n + 1) → ℕ)
    (hbal : ∀ k : Fin n, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), c i)
    (hsum : ∑ i : Fin (n + 1), c i = n)
    [Fintype {T : SimpleGraph (Fin (n + 1)) // T.IsTree}] :
    (Finset.univ.filter fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦
        SimpleGraph.bfsChildCount T.val T.property = c).card *
      ∏ i : Fin (n + 1), (c i).factorial = n.factorial := by
  obtain ⟨hlast, hpc⟩ := isParkingCount_castSucc_iff.mp ⟨hbal, hsum⟩
  let c' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ c i.castSucc
  have hcard : (Finset.univ.filter fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦
        SimpleGraph.bfsChildCount T.val T.property = c).card =
      (Finset.univ.filter fun x : Fin n → Fin n ↦ occupationCount x = c').card := by
    refine Finset.card_bij (fun T _ ↦ (treeBfsParkingEquiv n T).val)
      (fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext i; rw [treeBfsParkingEquiv_apply, ← bfsChildCount_castSucc_eq_occupationCount T.val
            T.property i,
          (Finset.mem_filter.mp hT).2]; rfl⟩)
      (fun _ _ _ _ h ↦ (treeBfsParkingEquiv n).injective (Subtype.ext h)) (fun x hx ↦ ?_)
    have hxocc := (Finset.mem_filter.mp hx).2
    have hxpf : IsParkingFunction x := (isParkingFunction_iff_isParkingCount x).mpr (hxocc ▸ hpc)
    refine ⟨(treeBfsParkingEquiv n).symm ⟨x, hxpf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      congrArg (fun p : {y // IsParkingFunction y} ↦ p.val)
        ((treeBfsParkingEquiv n).apply_symm_apply ⟨x, hxpf⟩)⟩
    ext i
    refine Fin.lastCases (by rw [SimpleGraph.bfsChildCount_last, hlast]) (fun j ↦ ?_) i
    rw [bfsChildCount_castSucc_eq_occupationCount]
    have hright : treeToParking ((treeBfsParkingEquiv n).symm ⟨x, hxpf⟩) = ⟨x, hxpf⟩ := by
      rw [← treeBfsParkingEquiv_apply, Equiv.apply_symm_apply]
    rw [hright]; exact congrArg (fun f : Fin n →₀ ℕ ↦ f j) hxocc
  rw [hcard, ← prod_factorial_castSucc_eq hlast]
  exact card_filter_occupationCount_eq c' ((isParkingCount_iff (c := c')).mp hpc).1

/-- Exact multinomial division formula for the number of trees on `Fin (n + 1)` with BFS
child-count vector `c`. -/
theorem card_filter_bfsChildCount_eq_div {n : ℕ} (c : Fin (n + 1) → ℕ)
    (hbal : ∀ k : Fin n, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), c i)
    (hsum : ∑ i : Fin (n + 1), c i = n)
    [Fintype {T : SimpleGraph (Fin (n + 1)) // T.IsTree}] :
    (Finset.univ.filter fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦
        SimpleGraph.bfsChildCount T.val T.property = c).card =
      n.factorial / ∏ i : Fin (n + 1), (c i).factorial := by
  rw [← card_filter_bfsChildCount_eq c hbal hsum,
    Nat.mul_div_cancel _ (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (c i))]

/-- No tree on `Fin (n + 1)` has BFS child-count vector `c` when `c` violates the excursion
conditions. -/
theorem card_filter_bfsChildCount_eq_zero {n : ℕ} (c : Fin (n + 1) → ℕ)
    (hc : ¬ ((∀ k : Fin n, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), c i) ∧
      ∑ i : Fin (n + 1), c i = n))
    [Fintype {T : SimpleGraph (Fin (n + 1)) // T.IsTree}] :
    (Finset.univ.filter fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦
        SimpleGraph.bfsChildCount T.val T.property = c).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro T _ rfl
  exact hc ⟨bfsChildCount_prefix_ge T.val T.property, sum_bfsChildCount T.val T.property⟩

/-- The BFS excursion event for a sequence of `n + 1` nonnegative integer random variables: all
strict prefixes satisfy the ballot lower bound `k.1 + 1 ≤ ∑ i ≤ k.castSucc, X i ω`, and the
total sum equals `n`. -/
def excursionEvent {Ω : Type*} {n : ℕ} (X : Fin (n + 1) → Ω → ℕ) : Set Ω :=
  {ω | (∀ k : Fin n, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), X i ω) ∧
    ∑ i : Fin (n + 1), X i ω = n}

/-- Definitional unfolding of `Combinatorics.excursionEvent`. -/
theorem excursionEvent_def {Ω : Type*} {n : ℕ} (X : Fin (n + 1) → Ω → ℕ) :
    excursionEvent X =
      {ω | (∀ k : Fin n, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), X i ω) ∧
        ∑ i : Fin (n + 1), X i ω = n} := by rfl

/-- Membership characterization for `Combinatorics.excursionEvent`. -/
@[simp, grind =] theorem mem_excursionEvent {Ω : Type*} {n : ℕ} {X : Fin (n + 1) → Ω → ℕ}
    {ω : Ω} : ω ∈ excursionEvent X ↔
      (∀ k : Fin n, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), X i ω) ∧
        ∑ i : Fin (n + 1), X i ω = n := by rfl

private def excursionSet (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {c | (∀ k : Fin n, k.val + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), c i) ∧
    ∑ i : Fin (n + 1), c i = n}

private lemma excursionSet_finite (n : ℕ) : (excursionSet n).Finite := by
  refine (Set.Finite.pi' fun _ ↦ Set.finite_Iic n).subset fun c hc ↦ ?_
  intro i
  rw [Set.mem_Iic, ← hc.2]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma pi_poisson_real_singleton (n : ℕ) (c : Fin (n + 1) → ℕ) :
    (Measure.pi fun _ : Fin (n + 1) ↦ poissonMeasure 1).real {c} =
      Real.exp (-((n + 1 : ℕ) : ℝ)) / ∏ i : Fin (n + 1), ((c i).factorial : ℝ) := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hterm : ∀ i : Fin (n + 1), (poissonMeasure 1 {c i}).toReal =
      Real.exp (-1) / ((c i).factorial : ℝ) := fun i ↦ by
    rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]; simp
  simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_natCast_mul]
  congr 2; ring

private lemma borelWeight_eq_exp_mul_card_trees (n : ℕ)
    [Fintype {T : SimpleGraph (Fin (n + 1)) // T.IsTree}] :
    (Real.exp (-((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ)) *
        (Fintype.card {T : SimpleGraph (Fin (n + 1)) // T.IsTree} : ℝ) =
      borelWeight (n + 1) := by
  have heq_pf : Fintype.card {x : Fin n → Fin n // IsParkingFunction x} =
      (parkingFunctions n).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_parkingFunctions.symm)
  rw [Fintype.card_congr (treeBfsParkingEquiv n), heq_pf, card_parkingFunctions]
  cases n with
  | zero => rw [borelWeight_one]; simp
  | succ m =>
    rw [borelWeight_of_pos (Nat.succ_pos _)]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
    push_cast; rw [pow_succ']
    have hm12 : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
    rw [hm12]; field_simp [hm2]

private lemma pi_poisson_real_excursionSet (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) ↦ poissonMeasure 1).real (excursionSet n) =
      borelWeight (n + 1) := by
  classical
  let μ := Measure.pi fun _ : Fin (n + 1) ↦ poissonMeasure 1
  let E : Finset (Fin (n + 1) → ℕ) := (excursionSet_finite n).toFinset
  have hsum_meas : μ (excursionSet n) = ∑ c ∈ E, μ {c} := by
    have hU : (excursionSet n) = ⋃ c ∈ E, ({c} : Set (Fin (n + 1) → ℕ)) := by
      ext c; simp [E]
    rw [hU]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun c _ ↦ measurableSet_singleton c)
  rw [measureReal_def, hsum_meas, ENNReal.toReal_sum (fun c _ ↦ measure_ne_top μ {c})]
  dsimp only [μ]
  simp_rw [← measureReal_def, pi_poisson_real_singleton]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfactor : ∑ c ∈ E, Real.exp (-((n + 1 : ℕ) : ℝ)) / ∏ i : Fin (n + 1), ((c i).factorial : ℝ) =
      (Real.exp (-((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ)) *
        ∑ c ∈ E, ((n.factorial : ℝ) / ∏ i : Fin (n + 1), ((c i).factorial : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by field_simp [hn0]
  let _ : Fintype {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := Fintype.ofFinite _
  have hfib : ∑ c ∈ E, ((n.factorial : ℝ) / ∏ i : Fin (n + 1), ((c i).factorial : ℝ)) =
      ∑ c ∈ E, ((Finset.univ.filter fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦
        SimpleGraph.bfsChildCount T.val T.property = c).card : ℝ) :=
    Finset.sum_congr rfl fun c hc ↦ by
      have hc' : c ∈ excursionSet n := (Set.Finite.mem_toFinset _).mp hc
      have hprod0 : (∏ i : Fin (n + 1), ((c i).factorial : ℝ)) ≠ 0 := by
        exact_mod_cast (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (c i)).ne'
      rw [div_eq_iff hprod0]; exact_mod_cast (card_filter_bfsChildCount_eq c hc'.1 hc'.2).symm
  have htot := Finset.card_eq_sum_card_fiberwise
    (f := fun T : {T : SimpleGraph (Fin (n +
        1)) // T.IsTree} ↦ SimpleGraph.bfsChildCount T.val T.property)
    (s := Finset.univ) (t := E) fun T _ ↦
      (Set.Finite.mem_toFinset _).mpr ⟨bfsChildCount_prefix_ge T.val T.property, sum_bfsChildCount
          T.val T.property⟩
  have hcard_sum : (∑ c ∈ E,
      ((Finset.univ.filter fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦
        SimpleGraph.bfsChildCount T.val T.property = c).card : ℝ)) =
      (Fintype.card {T : SimpleGraph (Fin (n + 1)) // T.IsTree} : ℝ) := by
    exact_mod_cast (by simpa [Finset.card_univ] using htot.symm)
  rw [hfactor, hfib, hcard_sum, borelWeight_eq_exp_mul_card_trees]

/-- **Poisson(1) excursion probability formula**: for `n + 1` i.i.d. `Poisson(1)` random variables
`X`, the ballot excursion event `Combinatorics.excursionEvent X` has exact probability
`Combinatorics.borelWeight (n + 1)`. -/
theorem prob_poisson_excursion_eq_borelWeight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    P.real (excursionEvent X) = borelWeight (n + 1) := by
  let _ := hindep.isProbabilityMeasure
  let Φ : Ω → (Fin (n + 1) → ℕ) := fun ω i ↦ X i ω
  have hΦ := hindep.hasLaw_pi hlaw
  rw [show excursionEvent X = Φ ⁻¹' excursionSet n from rfl, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable (excursionSet_finite n).measurableSet,
    hΦ.map_eq, ← measureReal_def]
  exact pi_poisson_real_excursionSet n

/-- **Poisson(1) conditioned Galton–Watson bridge**: the law of `SimpleGraph.bfsChildCount` under
the uniform measure on labeled trees on `Fin (n + 1)` coincides with the joint law of `n + 1`
i.i.d. `Poisson(1)` random variables conditioned on `Combinatorics.excursionEvent X`. -/
theorem map_bfsChildCount_uniform_eq_cond_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    let _ : MeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⊤
    (uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})).map
        (fun T i ↦ SimpleGraph.bfsChildCount T.val T.property i) =
      (P[| excursionEvent X]).map (fun ω i ↦ X i ω) := by
  classical
  dsimp only
  let _ : MeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⊤
  let _ := hindep.isProbabilityMeasure
  let _ : Fintype {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := Fintype.ofFinite _
  let μ := Measure.pi fun _ : Fin (n + 1) ↦ poissonMeasure 1
  have hmeas : MeasurableSet (excursionSet n) := (excursionSet_finite n).measurableSet
  have hev : excursionEvent X = (fun ω i ↦ X i ω) ⁻¹' excursionSet n := rfl
  rw [hev, ((hindep.hasLaw_pi hlaw).cond hmeas).map_eq]
  have hμ_pos : μ (excursionSet n) ≠ 0 := by
    have hbw : 0 < borelWeight (n + 1) := borelWeight_pos (Nat.succ_pos n)
    rw [← pi_poisson_real_excursionSet n, measureReal_def] at hbw
    intro h0; rw [h0, ENNReal.toReal_zero] at hbw; exact lt_irrefl 0 hbw
  let _ : IsProbabilityMeasure (μ[| excursionSet n]) := cond_isProbabilityMeasure hμ_pos
  have hne_trees : (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree}).Nonempty :=
    ⟨⟨SimpleGraph.pathGraph (n + 1), SimpleGraph.isTree_pathGraph_add_one n⟩, Set.mem_univ _⟩
  let _ : IsProbabilityMeasure
      (uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})) :=
    isProbabilityMeasure_uniformOn Set.finite_univ hne_trees
  have hprob_unif : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})).map
        (fun T i ↦ SimpleGraph.bfsChildCount T.val T.property i)) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete.aemeasurable)).mpr inferInstance
  refine Measure.ext_of_measureReal_singleton fun c ↦ ?_
  have hLHS : ((uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})).map
      (fun T i ↦ SimpleGraph.bfsChildCount T.val T.property i)).real {c} =
      ((Finset.univ.filter fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦
        SimpleGraph.bfsChildCount T.val T.property = c).card : ℝ) /
        (Fintype.card {T : SimpleGraph (Fin (n + 1)) // T.IsTree} : ℝ) := by
    simpa [Finset.coe_univ, Set.mem_singleton_iff, Finset.card_univ] using
      Finset.measureReal_map_uniformOn_finset_apply
        (Finset.univ : Finset {T : SimpleGraph (Fin (n + 1)) // T.IsTree})
        (fun T i ↦ SimpleGraph.bfsChildCount T.val T.property i) (measurableSet_singleton c)
  rw [hLHS]
  by_cases hc : c ∈ excursionSet n
  · rw [cond_real_of_subset (measurableSet_singleton c) (Set.singleton_subset_iff.mpr hc),
      pi_poisson_real_excursionSet, pi_poisson_real_singleton,
      ← borelWeight_eq_exp_mul_card_trees n]
    have hprod_ne : (∏ i : Fin (n + 1), ((c i).factorial : ℝ)) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (c i)).ne'
    have hcnt : ((Finset.univ.filter fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦
        SimpleGraph.bfsChildCount T.val T.property = c).card : ℝ) =
        (n.factorial : ℝ) / ∏ i : Fin (n + 1), ((c i).factorial : ℝ) := by
      rw [eq_div_iff hprod_ne]; exact_mod_cast card_filter_bfsChildCount_eq c hc.1 hc.2
    have hcard_ne : (Fintype.card {T : SimpleGraph (Fin (n + 1)) // T.IsTree} : ℝ) ≠ 0 := by
      have heq_pf : Fintype.card {x : Fin n → Fin n // IsParkingFunction x} =
          (parkingFunctions n).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_parkingFunctions.symm)
      rw [Fintype.card_congr (treeBfsParkingEquiv n), heq_pf, card_parkingFunctions]
      positivity
    have hexp_ne : Real.exp (-((n + 1 : ℕ) : ℝ)) ≠ 0 := Real.exp_ne_zero _
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hcnt]; field_simp [hprod_ne, hcard_ne, hexp_ne, hn_ne]
  · rw [card_filter_bfsChildCount_eq_zero c hc, Nat.cast_zero, zero_div, measureReal_def,
      cond_apply hmeas, Set.inter_singleton_eq_empty.mpr hc, measure_empty, mul_zero,
      ENNReal.toReal_zero]

/-- **Parking occupation-vector Poisson(1) bridge**: under the uniform distribution on
`parkingFunctions n`, the occupation vector `(occupationCount x i)_{i : Fin n}` has the same
law as the first `n` coordinates of `n + 1` i.i.d. `Poisson(1)` variables conditioned on
`Combinatorics.excursionEvent X`. -/
theorem map_occupationCount_uniformOn_parkingFunctions_eq_cond_poisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    (uniformOn (parkingFunctions n : Set (Fin n → Fin n))).map
        (fun x (i : Fin n) ↦ occupationCount x i) =
      (P[| excursionEvent X]).map (fun ω (i : Fin n) ↦ X i.castSucc ω) := by
  classical
  let _ : MeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⊤
  let _ : DiscreteMeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⟨fun _ ↦ trivial⟩
  let _ := hindep.isProbabilityMeasure
  let π : (Fin (n + 1) → ℕ) → (Fin n → ℕ) := fun f i ↦ f i.castSucc
  have hπ : Measurable π := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  have hmap := congrArg (Measure.map π) (map_bfsChildCount_uniform_eq_cond_poisson hindep hlaw)
  have hXae : AEMeasurable (fun ω i ↦ X i ω) (P[| excursionEvent X]) :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable.mono_ac cond_absolutelyContinuous
  have hR : ((P[| excursionEvent X]).map (fun ω i ↦ X i ω)).map π =
      (P[| excursionEvent X]).map (fun ω (i : Fin n) ↦ X i.castSucc ω) :=
    AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hXae
  have hL1 : ((uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})).map
        (fun T i ↦ SimpleGraph.bfsChildCount T.val T.property i)).map π =
      (uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})).map
        (fun T (i : Fin n) ↦ occupationCount (treeBfsParkingEquiv n T).val i) := by
    rw [Measure.map_map hπ .of_discrete]
    congr 1; funext T i; exact bfsChildCount_castSucc_eq_occupationCount T.val T.property i
  have hL2 : (uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})).map
        (fun T (i : Fin n) ↦ occupationCount (treeBfsParkingEquiv n T).val i) =
      (uniformOn (Set.univ : Set {x : Fin n → Fin n // IsParkingFunction x})).map
        (fun x (i : Fin n) ↦ occupationCount x.val i) := by
    rw [← (treeBfsParkingEquiv n).map_uniformOn_univ, Measure.map_map .of_discrete .of_discrete]
    rfl
  have hbij : Set.BijOn (Subtype.val : {x : Fin n → Fin n // IsParkingFunction x} → Fin n → Fin n)
      Set.univ (parkingFunctions n : Set (Fin n → Fin n)) :=
    ⟨fun x _ ↦ mem_parkingFunctions.mpr x.property, fun _ _ _ _ h ↦ Subtype.ext h,
      fun x hx ↦ ⟨⟨x, mem_parkingFunctions.mp hx⟩, Set.mem_univ _, rfl⟩⟩
  have hL3 : (uniformOn (Set.univ : Set {x : Fin n → Fin n // IsParkingFunction x})).map
        (fun x (i : Fin n) ↦ occupationCount x.val i) =
      (uniformOn (parkingFunctions n : Set (Fin n → Fin n))).map
        (fun x (i : Fin n) ↦ occupationCount x i) := by
    rw [← hbij.map_uniformOn, Measure.map_map .of_discrete .of_discrete]; rfl
  rw [← hL3, ← hL2, ← hL1, hmap, hR]

/-- Nontrivial positive and negative witness on `Fin 3` (`n = 2`) for
`Combinatorics.excursionEvent`: `![1, 1, 0]` lies in `excursionEvent`, whereas `![0, 2, 0]` and
`![1, 0, 1]` violate the prefix ballot bounds. -/
theorem excursionEvent_witness_fin3 :
    () ∈ excursionEvent (fun i : Fin 3 ↦ fun _ : Unit ↦ (![1, 1, 0] : Fin 3 → ℕ) i) ∧
      () ∉ excursionEvent (fun i : Fin 3 ↦ fun _ : Unit ↦ (![0, 2, 0] : Fin 3 → ℕ) i) ∧
      () ∉ excursionEvent (fun i : Fin 3 ↦ fun _ : Unit ↦ (![1, 0, 1] : Fin 3 → ℕ) i) := by
  refine ⟨⟨fun k ↦ ?_, by decide⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · fin_cases k <;> decide
  · have h0 := h.1 0; revert h0; decide
  · have h1 := h.1 1; revert h1; decide

end PoissonExcursion

end Combinatorics
