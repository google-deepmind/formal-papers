module

public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring

/-!
# Two-Switches, Algebraic Switching Identities, and Degree-Realization Connectivity

This module develops the theory of degree-preserving `2`-switches (also known as checkerboard
switches or `2`-opt rewirings) on simple graphs:

1. **Admissible `2`-switches and basic invariants**: `SimpleGraph.CanTwoSwitch`,
   `SimpleGraph.twoSwitch`, adjacency, neighborhood, degree, and edge-cardinality invariance,
   involution under swapping `(k, l)`, and the symmetric `SimpleGraph.AdjTwoSwitch` relation
   together with lifting along embeddings.
2. **Algebraic matrix, quadratic-form, and edge-product identities**: exact entrywise and outer
   product formulas for `(G.twoSwitch i j k l).adjMatrix R - G.adjMatrix R`, the Rayleigh
   quadratic-form variation `2 * (x i - x j) * (x k - x l)`, and the edge-product sum variation
   `(f i - f j) * (f k - f l)` (specialized to the second Zagreb index `f v := (G.degree v : ℝ)`).
3. **Berge (1970) / Hakimi–Fulkerson–Hoffman–McAndrew `2`-switch connectedness theorem**: any two
   finite simple graphs with the same vertex degrees are connected by a finite sequence of
   `2`-switches (`Relation.ReflTransGen AdjTwoSwitch G H`).
4. **Concrete witnesses on `Fin 4`**: `2`-switch reachability between perfect matchings, a
   non-trivial quadratic-form/edge-product variation witness, and non-reachability when degree
   sequences differ.

## Main declarations

* `SimpleGraph.CanTwoSwitch`, `SimpleGraph.canTwoSwitch_def`, `SimpleGraph.canTwoSwitch_iff`,
  `SimpleGraph.instDecidableCanTwoSwitch`, `SimpleGraph.CanTwoSwitch.swap`,
  `SimpleGraph.CanTwoSwitch.twoSwitch_adj`, `SimpleGraph.CanTwoSwitch.twoSwitch_inv`:
  admissibility predicate for a `2`-switch on `(i, j, k, l)` and its basic closure properties.
* `SimpleGraph.twoSwitch`, `SimpleGraph.twoSwitch_def`, `SimpleGraph.twoSwitch_swap`,
  `SimpleGraph.twoSwitch_adj`, `SimpleGraph.instDecidableRelTwoSwitchAdj`,
  `SimpleGraph.degree_twoSwitch`, `SimpleGraph.ncard_neighborSet_twoSwitch`,
  `SimpleGraph.card_edgeFinset_twoSwitch`, `SimpleGraph.edgeFinset_twoSwitch`,
  `SimpleGraph.twoSwitch_twoSwitch`: the `2`-switch operation and its degree, edge-count,
  edge-set, and involution properties.
* `SimpleGraph.AdjTwoSwitch`, `SimpleGraph.adjTwoSwitch_def`, `SimpleGraph.adjTwoSwitch_symm`,
  `SimpleGraph.instStdSymmAdjTwoSwitch`, `SimpleGraph.reflTransGen_adjTwoSwitch_symm`,
  `SimpleGraph.AdjTwoSwitch.irrefl`, `SimpleGraph.AdjTwoSwitch.map_sup`,
  `SimpleGraph.reflTransGen_adjTwoSwitch_map_sup`: single-step `2`-switch adjacency,
  symmetry, irreflexivity, and lifting along embeddings.
* `SimpleGraph.adjMatrix_twoSwitch_sub`, `SimpleGraph.adjMatrix_twoSwitch_sub_apply`,
  `SimpleGraph.dotProduct_adjMatrix_twoSwitch_mulVec_sub_bilinear`,
  `SimpleGraph.dotProduct_adjMatrix_twoSwitch_mulVec_sub`,
  `SimpleGraph.sum_edgeFinset_twoSwitch_sub`, `SimpleGraph.sum_edgeFinset_mul_twoSwitch_sub`,
  `SimpleGraph.sum_edgeFinset_mul_degree_twoSwitch_sub`: matrix, quadratic-form, and edge-product
  (second Zagreb) switching identities.
* `SimpleGraph.reflTransGen_adjTwoSwitch_degree_eq`,
  `SimpleGraph.reflTransGen_adjTwoSwitch_of_degree_eq`,
  `SimpleGraph.reflTransGen_adjTwoSwitch_iff_degree_eq`,
  `SimpleGraph.reflTransGen_adjTwoSwitch_ncard_neighborSet_eq`,
  `SimpleGraph.reflTransGen_adjTwoSwitch_of_ncard_neighborSet_eq`,
  `SimpleGraph.reflTransGen_adjTwoSwitch_iff_ncard_neighborSet_eq`: Berge's `2`-switch
  connectedness theorem and characterizations.
* `SimpleGraph.canTwoSwitch_fin4_witness`, `SimpleGraph.reflTransGen_adjTwoSwitch_fin4_witness`,
  `SimpleGraph.sum_edgeFinset_mul_fin4_witness`,
  `SimpleGraph.not_reflTransGen_adjTwoSwitch_fin4_witness`: `[Nontrivial]` concrete witnesses on
  `Fin 4`.

## References

* David Ellison, Bertrand Jouve, Lewi Stone, *Switching checkerboards in (0,1)-matrices*,
  arXiv:2212.07706 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph

/-! ### Admissible two-switches and basic invariants -/

section TwoSwitchBasics

/-- A quadruple `(i, j, k, l)` of vertices in `G` is an *admissible two-switch* if `i, j, k, l`
are pairwise distinct, `{i, l}` and `{j, k}` are edges of `G`, and `{i, k}` and `{j, l}` are
non-edges of `G`. -/
def CanTwoSwitch {V : Type*} (G : SimpleGraph V) (i j k l : V) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    G.Adj i l ∧ G.Adj j k ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l

/-- Definitional characterization of `CanTwoSwitch`. -/
theorem canTwoSwitch_def {V : Type*} (G : SimpleGraph V) (i j k l : V) :
    CanTwoSwitch G i j k l ↔
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        G.Adj i l ∧ G.Adj j k ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l :=
  Iff.rfl

/-- `CanTwoSwitch` unfolds to pairwise distinctness, presence of `i ~ l` and `j ~ k`, and absence
of `i ~ k` and `j ~ l`. -/
@[simp, grind =]
theorem canTwoSwitch_iff {V : Type*} (G : SimpleGraph V) (i j k l : V) :
    CanTwoSwitch G i j k l ↔
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        G.Adj i l ∧ G.Adj j k ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l :=
  Iff.rfl

/-- Decidability of `CanTwoSwitch` when vertex equality and graph adjacency are decidable. -/
instance instDecidableCanTwoSwitch {V : Type*} (G : SimpleGraph V) (i j k l : V)
    [DecidableEq V] [DecidableRel G.Adj] : Decidable (CanTwoSwitch G i j k l) :=
  inferInstanceAs <| Decidable (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    G.Adj i l ∧ G.Adj j k ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l)

/-- Swapping `(i, l)` with `(j, k)` preserves admissibility of a two-switch. -/
theorem CanTwoSwitch.swap {V : Type*} {G : SimpleGraph V} {i j k l : V}
    (h : CanTwoSwitch G i j k l) : CanTwoSwitch G j i l k := by
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, hadj_il, hadj_jk, hn_ik, hn_jl⟩
  exact ⟨hij.symm, hjl, hjk, hil, hik, hkl.symm, hadj_jk, hadj_il, hn_jl, hn_ik⟩

/-- The `2`-switch of `G` on `(i, j, k, l)`, obtained by deleting `{s(i, l), s(j, k)}` and adding
`{s(i, k), s(j, l)}`. -/
def twoSwitch {V : Type*} (G : SimpleGraph V) (i j k l : V) : SimpleGraph V :=
  (G \ fromEdgeSet {s(i, l), s(j, k)}) ⊔ fromEdgeSet {s(i, k), s(j, l)}

/-- Definitional characterization of `twoSwitch`. -/
theorem twoSwitch_def {V : Type*} (G : SimpleGraph V) (i j k l : V) :
    G.twoSwitch i j k l =
      (G \ fromEdgeSet {s(i, l), s(j, k)}) ⊔ fromEdgeSet {s(i, k), s(j, l)} :=
  rfl

/-- Swapping `(i, l)` with `(j, k)` leaves `G.twoSwitch` unchanged. -/
theorem twoSwitch_swap {V : Type*} (G : SimpleGraph V) (i j k l : V) :
    G.twoSwitch j i l k = G.twoSwitch i j k l := by
  simp only [twoSwitch_def, Set.pair_comm s(j, k), Set.pair_comm s(j, l)]

/-- Adjacency characterization for `G.twoSwitch i j k l`. -/
@[simp, grind =]
theorem twoSwitch_adj {V : Type*} (G : SimpleGraph V) (i j k l u v : V) :
    (G.twoSwitch i j k l).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ≠ s(i, l) ∧ s(u, v) ≠ s(j, k)) ∨
        (u ≠ v ∧ (s(u, v) = s(i, k) ∨ s(u, v) = s(j, l))) := by
  simp only [twoSwitch, sup_adj, sdiff_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨huv, hnot⟩ | ⟨heq, hne⟩)
    · exact Or.inl ⟨huv, fun hs ↦ hnot ⟨Or.inl hs, huv.ne⟩, fun hs ↦ hnot ⟨Or.inr hs, huv.ne⟩⟩
    · exact Or.inr ⟨hne, heq⟩
  · rintro (⟨huv, hne1, hne2⟩ | ⟨hne, heq⟩)
    · refine Or.inl ⟨huv, ?_⟩
      rintro ⟨h1 | h2, _⟩
      · exact hne1 h1
      · exact hne2 h2
    · exact Or.inr ⟨heq, hne⟩

/-- Decidability of `(G.twoSwitch i j k l).Adj` from decidable vertex equality and adjacency. -/
instance instDecidableRelTwoSwitchAdj {V : Type*} (G : SimpleGraph V) (i j k l : V)
    [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (G.twoSwitch i j k l).Adj :=
  fun u v ↦ decidable_of_iff _ (twoSwitch_adj G i j k l u v).symm

/-- Simplified adjacency characterization under `CanTwoSwitch G i j k l`. -/
theorem CanTwoSwitch.twoSwitch_adj {V : Type*} {G : SimpleGraph V} {i j k l : V}
    (h : CanTwoSwitch G i j k l) (u v : V) :
    (G.twoSwitch i j k l).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ≠ s(i, l) ∧ s(u, v) ≠ s(j, k)) ∨
        s(u, v) = s(i, k) ∨ s(u, v) = s(j, l) := by
  rw [SimpleGraph.twoSwitch_adj]
  rcases h with ⟨_, hik, _, _, hjl, _, _, _, _, _⟩
  refine ⟨fun h1 ↦ h1.elim Or.inl fun h2 ↦ Or.inr h2.2, fun h1 ↦ ?_⟩
  rcases h1 with h1 | (heq | heq)
  · exact Or.inl h1
  · refine Or.inr ⟨fun huv ↦ ?_, Or.inl heq⟩
    subst huv
    have hdiag : (s(u, u) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
    rw [heq, Sym2.mk_isDiag_iff] at hdiag
    exact hik hdiag
  · refine Or.inr ⟨fun huv ↦ ?_, Or.inr heq⟩
    subst huv
    have hdiag : (s(u, u) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
    rw [heq, Sym2.mk_isDiag_iff] at hdiag
    exact hjl hdiag

private lemma not_twoSwitch_adj_fst_fth {V : Type*} {G : SimpleGraph V} {i j k l : V}
    (h : CanTwoSwitch G i j k l) : ¬ (G.twoSwitch i j k l).Adj i l := by
  rw [h.twoSwitch_adj]
  rcases h with ⟨hij, hik, hil, _, _, hkl, _⟩
  rintro (⟨_, hne, _⟩ | heq | heq)
  · exact hne rfl
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hkl h2.symm
    · exact hik h1
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hij h1
    · exact hil h1

private lemma not_twoSwitch_adj_snd_thd {V : Type*} {G : SimpleGraph V} {i j k l : V}
    (h : CanTwoSwitch G i j k l) : ¬ (G.twoSwitch i j k l).Adj j k := by
  rw [← twoSwitch_swap]
  exact not_twoSwitch_adj_fst_fth h.swap

/-- The inverse switch `(i, j, l, k)` is admissible in `G.twoSwitch i j k l`. -/
theorem CanTwoSwitch.twoSwitch_inv {V : Type*} {G : SimpleGraph V} {i j k l : V}
    (h : CanTwoSwitch G i j k l) :
    CanTwoSwitch (G.twoSwitch i j k l) i j l k := by
  have hcan := h
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, _⟩
  refine ⟨hij, hil, hik, hjl, hjk, hkl.symm, ?_, ?_, not_twoSwitch_adj_fst_fth hcan,
    not_twoSwitch_adj_snd_thd hcan⟩
  · exact (hcan.twoSwitch_adj i k).mpr (Or.inr (Or.inl rfl))
  · exact (hcan.twoSwitch_adj j l).mpr (Or.inr (Or.inr rfl))

/-- Applying a two-switch on `(i, j, l, k)` after `(i, j, k, l)` restores `G`. -/
theorem twoSwitch_twoSwitch {V : Type*} (G : SimpleGraph V) {i j k l : V}
    (h : CanTwoSwitch G i j k l) :
    (G.twoSwitch i j k l).twoSwitch i j l k = G := by
  have hinv := h.twoSwitch_inv
  have hcan := h
  rcases h with ⟨_, _, _, _, _, _, hadj_il, hadj_jk, hn_ik, hn_jl⟩
  ext u v
  rw [hinv.twoSwitch_adj, hcan.twoSwitch_adj]
  constructor
  · rintro (⟨⟨huv, _, _⟩ | (heq | heq), hne1, hne2⟩ | heq | heq)
    · exact huv
    · exact absurd heq hne1
    · exact absurd heq hne2
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_il
      · exact hadj_il.symm
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_jk
      · exact hadj_jk.symm
  · intro huv
    by_cases heq1 : s(u, v) = s(i, l)
    · exact Or.inr (Or.inl heq1)
    · by_cases heq2 : s(u, v) = s(j, k)
      · exact Or.inr (Or.inr heq2)
      · refine Or.inl ⟨Or.inl ⟨huv, heq1, heq2⟩, ?_, ?_⟩
        · intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hn_ik huv
          · exact hn_ik huv.symm
        · intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hn_jl huv
          · exact hn_jl huv.symm

private lemma neighborFinset_twoSwitch_fst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V} (h : CanTwoSwitch G i j k l)
    [DecidableRel (G.twoSwitch i j k l).Adj] :
    (G.twoSwitch i j k l).neighborFinset i = insert k ((G.neighborFinset i).erase l) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, h.twoSwitch_adj, ne_eq,
    Sym2.eq_iff]
  grind

private lemma neighborFinset_twoSwitch_snd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V} (h : CanTwoSwitch G i j k l)
    [DecidableRel (G.twoSwitch i j k l).Adj] :
    (G.twoSwitch i j k l).neighborFinset j = insert l ((G.neighborFinset j).erase k) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, h.twoSwitch_adj, ne_eq,
    Sym2.eq_iff]
  grind

private lemma neighborFinset_twoSwitch_thd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V} (h : CanTwoSwitch G i j k l)
    [DecidableRel (G.twoSwitch i j k l).Adj] :
    (G.twoSwitch i j k l).neighborFinset k = insert i ((G.neighborFinset k).erase j) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, h.twoSwitch_adj, ne_eq,
    Sym2.eq_iff]
  grind

private lemma neighborFinset_twoSwitch_fth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V} (h : CanTwoSwitch G i j k l)
    [DecidableRel (G.twoSwitch i j k l).Adj] :
    (G.twoSwitch i j k l).neighborFinset l = insert j ((G.neighborFinset l).erase i) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, h.twoSwitch_adj, ne_eq,
    Sym2.eq_iff]
  grind

private lemma card_insert_erase_eq {V : Type*} [DecidableEq V] (s : Finset V) {a b : V}
    (ha : a ∉ s) (hb : b ∈ s) :
    #(insert a (s.erase b)) = #s := by
  have ha_er : a ∉ s.erase b := fun h ↦ ha (Finset.mem_erase.mp h).2
  rw [Finset.card_insert_of_notMem ha_er, Finset.card_erase_of_mem hb]
  have hpos : 0 < #s := Finset.card_pos.mpr ⟨b, hb⟩
  omega

/-- Every admissible two-switch preserves the degree of every vertex. -/
theorem degree_twoSwitch {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j k l : V} (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj]
    (v : V) :
    (G.twoSwitch i j k l).degree v = G.degree v := by
  classical
  have hdeg_eq : ∀ [DecidableRel (G.twoSwitch i j k l).Adj],
      (G.twoSwitch i j k l).degree v = G.degree v := by
    intro _
    have hcan := h
    rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, hadj_il, hadj_jk, hn_ik, hn_jl⟩
    simp only [← card_neighborFinset_eq_degree]
    by_cases hvi : v = i
    · subst hvi
      rw [neighborFinset_twoSwitch_fst G hcan]
      exact card_insert_erase_eq _ (by simpa [mem_neighborFinset] using hn_ik)
        (by simpa [mem_neighborFinset] using hadj_il)
    · by_cases hvj : v = j
      · subst hvj
        rw [neighborFinset_twoSwitch_snd G hcan]
        exact card_insert_erase_eq _ (by simpa [mem_neighborFinset] using hn_jl)
          (by simpa [mem_neighborFinset] using hadj_jk)
      · by_cases hvk : v = k
        · subst hvk
          rw [neighborFinset_twoSwitch_thd G hcan]
          exact card_insert_erase_eq _
            (by simpa [mem_neighborFinset] using fun hc ↦ hn_ik hc.symm)
            (by simpa [mem_neighborFinset] using hadj_jk.symm)
        · by_cases hvl : v = l
          · subst hvl
            rw [neighborFinset_twoSwitch_fth G hcan]
            exact card_insert_erase_eq _
              (by simpa [mem_neighborFinset] using fun hc ↦ hn_jl hc.symm)
              (by simpa [mem_neighborFinset] using hadj_il.symm)
          · have hNv : (G.twoSwitch i j k l).neighborFinset v = G.neighborFinset v := by
              ext w
              simp only [mem_neighborFinset, hcan.twoSwitch_adj, Sym2.eq_iff]
              grind
            rw [hNv]
  convert hdeg_eq

/-- Every admissible two-switch preserves the cardinality of vertex neighbor sets on finite
vertex types. -/
theorem ncard_neighborSet_twoSwitch {V : Type*} [Finite V] (G : SimpleGraph V)
    {i j k l : V} (h : CanTwoSwitch G i j k l) (v : V) :
    ((G.twoSwitch i j k l).neighborSet v).ncard = (G.neighborSet v).ncard := by
  have hfin : Fintype V := Fintype.ofFinite V
  classical
  rw [ncard_neighborSet, ncard_neighborSet]
  exact degree_twoSwitch G h v

/-- Every admissible two-switch preserves the total number of edges. -/
theorem card_edgeFinset_twoSwitch {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j k l : V} (h : CanTwoSwitch G i j k l)
    [DecidableRel (G.twoSwitch i j k l).Adj] :
    #(G.twoSwitch i j k l).edgeFinset = #G.edgeFinset := by
  have hsum : ∑ v, (G.twoSwitch i j k l).degree v = ∑ v, G.degree v :=
    Finset.sum_congr rfl fun v _ ↦ G.degree_twoSwitch h v
  rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- Exact edge-finset formula for an admissible two-switch. -/
theorem edgeFinset_twoSwitch {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j k l : V} (h : CanTwoSwitch G i j k l)
    [DecidableRel (G.twoSwitch i j k l).Adj] :
    (G.twoSwitch i j k l).edgeFinset =
      insert s(i, k) (insert s(j, l) ((G.edgeFinset.erase s(i, l)).erase s(j, k))) := by
  have hcan := h
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, hadj_il, hadj_jk, hn_ik, hn_jl⟩
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_erase,
      hcan.twoSwitch_adj, ne_eq, Sym2.eq_iff]
    grind

/-- Two simple graphs `G` and `H` on `V` are related by `AdjTwoSwitch G H` if `H` is obtained
from `G` by a single admissible two-switch. -/
def AdjTwoSwitch {V : Type*} (G H : SimpleGraph V) : Prop :=
  ∃ i j k l, CanTwoSwitch G i j k l ∧ H = G.twoSwitch i j k l

/-- Definitional characterization of `AdjTwoSwitch`. -/
theorem adjTwoSwitch_def {V : Type*} (G H : SimpleGraph V) :
    AdjTwoSwitch G H ↔ ∃ i j k l, CanTwoSwitch G i j k l ∧ H = G.twoSwitch i j k l :=
  Iff.rfl

/-- `AdjTwoSwitch` is symmetric. -/
theorem adjTwoSwitch_symm {V : Type*} {G H : SimpleGraph V} (h : AdjTwoSwitch G H) :
    AdjTwoSwitch H G := by
  rcases h with ⟨i, j, k, l, hcan, rfl⟩
  exact ⟨i, j, l, k, hcan.twoSwitch_inv, (G.twoSwitch_twoSwitch hcan).symm⟩

instance instStdSymmAdjTwoSwitch {V : Type*} : Std.Symm (AdjTwoSwitch (V := V)) where
  symm _ _ h := adjTwoSwitch_symm h

/-- Two-switch reachability `Relation.ReflTransGen AdjTwoSwitch` is symmetric. -/
@[symm]
theorem reflTransGen_adjTwoSwitch_symm {V : Type*} {G H : SimpleGraph V}
    (h : Relation.ReflTransGen AdjTwoSwitch G H) :
    Relation.ReflTransGen AdjTwoSwitch H G := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (adjTwoSwitch_symm hbc)).trans ih

/-- No simple graph is related to itself by a single admissible two-switch. -/
theorem AdjTwoSwitch.irrefl {V : Type*} {G : SimpleGraph V} : ¬ AdjTwoSwitch G G := by
  rintro ⟨i, j, k, l, hcan, heq⟩
  exact not_twoSwitch_adj_fst_fth hcan (heq ▸ hcan.2.2.2.2.2.2.1)

/-- Reachability by a sequence of two-switches preserves vertex degrees. -/
theorem reflTransGen_adjTwoSwitch_degree_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : Relation.ReflTransGen AdjTwoSwitch G H) (v : V) :
    G.degree v = H.degree v := by
  rw [← G.ncard_neighborSet v, ← H.ncard_neighborSet v]
  induction h with
  | refl => rfl
  | @tail B C _ hBC ih =>
    rcases hBC with ⟨i, j, k, l, hcan, rfl⟩
    rw [ih, ncard_neighborSet_twoSwitch B hcan v]

/-- Reachability by a sequence of two-switches preserves neighbor-set cardinalities on finite
vertex types. -/
theorem reflTransGen_adjTwoSwitch_ncard_neighborSet_eq {V : Type*} [Finite V]
    {G H : SimpleGraph V} (h : Relation.ReflTransGen AdjTwoSwitch G H) (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet v).ncard := by
  have hfin : Fintype V := Fintype.ofFinite V
  classical
  rw [ncard_neighborSet, ncard_neighborSet]
  exact reflTransGen_adjTwoSwitch_degree_eq h v

/-- Lifting a two-switch along an embedding `f : W ↪ V` in the presence of a fixed graph `K`
having no edges with both endpoints in `Set.range f`. -/
theorem AdjTwoSwitch.map_sup {W V : Type*} (f : W ↪ V) {K : SimpleGraph V}
    (hK : ∀ x y : W, ¬ K.Adj (f x) (f y)) {A B : SimpleGraph W}
    (hAB : AdjTwoSwitch A B) :
    AdjTwoSwitch (A.map f ⊔ K) (B.map f ⊔ K) := by
  rcases hAB with ⟨i, j, k, l, hcan, rfl⟩
  have hcanA := hcan
  rcases hcan with ⟨hij, hik, hil, hjk, hjl, hkl, hadj_il, hadj_jk, hn_ik, hn_jl⟩
  have hcan' : CanTwoSwitch (A.map f ⊔ K) (f i) (f j) (f k) (f l) := by
    refine ⟨f.injective.ne hij, f.injective.ne hik, f.injective.ne hil,
      f.injective.ne hjk, f.injective.ne hjl, f.injective.ne hkl,
      Or.inl (map_adj_apply.mpr hadj_il), Or.inl (map_adj_apply.mpr hadj_jk), ?_, ?_⟩
    · rintro (hmap | hKij)
      · exact hn_ik (map_adj_apply.mp hmap)
      · exact hK i k hKij
    · rintro (hmap | hKjl)
      · exact hn_jl (map_adj_apply.mp hmap)
      · exact hK j l hKjl
  refine ⟨f i, f j, f k, f l, hcan', ?_⟩
  ext u v
  simp only [sup_adj, map_adj, hcan'.twoSwitch_adj, hcanA.twoSwitch_adj]
  have hinj_sym2 : ∀ a b c d : W, s(f a, f b) = s(f c, f d) → s(a, b) = s(c, d) := by
    intro a b c d heq
    exact (f.sym2Map.injective) heq
  constructor
  · rintro (⟨x, y, (⟨hxy, hne1, hne2⟩ | heq), rfl, rfl⟩ | hKuv)
    · exact Or.inl ⟨Or.inl ⟨x, y, hxy, rfl, rfl⟩,
        fun heq ↦ hne1 (hinj_sym2 _ _ _ _ heq), fun heq ↦ hne2 (hinj_sym2 _ _ _ _ heq)⟩
    · rcases heq with heq | heq <;>
        (rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr Sym2.eq_swap)
    · refine Or.inl ⟨Or.inr hKuv, ?_, ?_⟩
      · intro heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hK _ _ hKuv
      · intro heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hK _ _ hKuv
  · rintro (⟨⟨x, y, hxy, rfl, rfl⟩ | hKuv, hne1, hne2⟩ | (heq | heq))
    · refine Or.inl ⟨x, y, Or.inl ⟨hxy, fun heq ↦ hne1 ?_, fun heq ↦ hne2 ?_⟩, rfl, rfl⟩
      · exact congrArg (Sym2.map f) heq
      · exact congrArg (Sym2.map f) heq
    · exact Or.inr hKuv
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨i, k, Or.inr (Or.inl rfl), rfl, rfl⟩
      · exact Or.inl ⟨k, i, Or.inr (Or.inl Sym2.eq_swap), rfl, rfl⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨j, l, Or.inr (Or.inr rfl), rfl, rfl⟩
      · exact Or.inl ⟨l, j, Or.inr (Or.inr Sym2.eq_swap), rfl, rfl⟩

/-- Lifting a sequence of two-switches along an embedding `f : W ↪ V` in the presence of a fixed
graph `K` having no edges inside `Set.range f`. -/
theorem reflTransGen_adjTwoSwitch_map_sup {W V : Type*} (f : W ↪ V) {K : SimpleGraph V}
    (hK : ∀ x y : W, ¬ K.Adj (f x) (f y)) {A B : SimpleGraph W}
    (hAB : Relation.ReflTransGen AdjTwoSwitch A B) :
    Relation.ReflTransGen AdjTwoSwitch (A.map f ⊔ K) (B.map f ⊔ K) :=
  Relation.ReflTransGen.lift (fun X : SimpleGraph W ↦ X.map f ⊔ K)
    (fun _ _ h ↦ AdjTwoSwitch.map_sup f hK h) _ _ hAB

end TwoSwitchBasics

/-! ### Algebraic matrix, quadratic-form, and edge-product identities -/

section AlgebraicIdentities

private lemma adj_of_sym2_eq {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (h : G.Adj u v) (heq : s(a, b) = s(u, v)) : G.Adj a b := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

private lemma adjMatrix_twoSwitch_sub_apply_sym2 {V R : Type*} [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V}
    (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] (a b : V) :
    ((G.twoSwitch i j k l).adjMatrix R - G.adjMatrix R) a b =
      if s(a, b) = s(i, k) ∨ s(a, b) = s(j, l) then 1
      else if s(a, b) = s(i, l) ∨ s(a, b) = s(j, k) then -1
      else 0 := by
  have hcan := h
  rcases h with ⟨_, _, _, _, _, _, hadj_il, hadj_jk, hn_ik, hn_jl⟩
  simp only [Matrix.sub_apply, adjMatrix_apply]
  by_cases h1 : s(a, b) = s(i, k) ∨ s(a, b) = s(j, l)
  · have h_add : (G.twoSwitch i j k l).Adj a b := (hcan.twoSwitch_adj a b).mpr (Or.inr h1)
    have h_notG : ¬ G.Adj a b := fun hG ↦ by
      rcases h1 with heq | heq
      · exact hn_ik (adj_of_sym2_eq hG heq.symm)
      · exact hn_jl (adj_of_sym2_eq hG heq.symm)
    simp only [h1, h_add, h_notG, ↓reduceIte, sub_zero]
  · by_cases h2 : s(a, b) = s(i, l) ∨ s(a, b) = s(j, k)
    · have h_notSw : ¬ (G.twoSwitch i j k l).Adj a b := by
        rw [hcan.twoSwitch_adj]
        rintro (⟨_, hil_ne, hjk_ne⟩ | hadd)
        · exact h2.elim hil_ne hjk_ne
        · exact h1 hadd
      have h_G : G.Adj a b := by
        rcases h2 with heq | heq
        · exact adj_of_sym2_eq hadj_il heq
        · exact adj_of_sym2_eq hadj_jk heq
      simp only [h1, h2, h_notSw, h_G, ↓reduceIte, zero_sub]
    · have hiff : (G.twoSwitch i j k l).Adj a b ↔ G.Adj a b := by
        rw [hcan.twoSwitch_adj]
        exact ⟨fun hsw ↦ hsw.elim (·.1) (absurd · h1),
          fun hG ↦ Or.inl ⟨hG, fun heq ↦ h2 (Or.inl heq), fun heq ↦ h2 (Or.inr heq)⟩⟩
      by_cases hG : G.Adj a b <;> simp only [h1, h2, hiff.mpr, hiff.not.mpr, hG, ↓reduceIte,
        sub_self, not_false_eq_true]

/-- Entrywise formula for the adjacency-matrix difference `(G.twoSwitch i j k l).adjMatrix R -
G.adjMatrix R` under `CanTwoSwitch G i j k l`. -/
theorem adjMatrix_twoSwitch_sub_apply {V R : Type*} [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V}
    (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] (a b : V) :
    ((G.twoSwitch i j k l).adjMatrix R - G.adjMatrix R) a b =
      if (a = i ∧ b = k) ∨ (a = k ∧ b = i) ∨ (a = j ∧ b = l) ∨ (a = l ∧ b = j) then 1
      else if (a = i ∧ b = l) ∨ (a = l ∧ b = i) ∨ (a = j ∧ b = k) ∨ (a = k ∧ b = j) then -1
      else 0 := by
  rw [adjMatrix_twoSwitch_sub_apply_sym2 G h a b]
  simp only [Sym2.eq_iff, or_assoc]

/-- Matrix formula for `(G.twoSwitch i j k l).adjMatrix R - G.adjMatrix R` under
`CanTwoSwitch G i j k l`. -/
theorem adjMatrix_twoSwitch_sub {V R : Type*} [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V}
    (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] :
    (G.twoSwitch i j k l).adjMatrix R - G.adjMatrix R =
      Matrix.of fun a b ↦
        if (a = i ∧ b = k) ∨ (a = k ∧ b = i) ∨ (a = j ∧ b = l) ∨ (a = l ∧ b = j) then 1
        else if (a = i ∧ b = l) ∨ (a = l ∧ b = i) ∨ (a = j ∧ b = k) ∨ (a = k ∧ b = j) then -1
        else 0 := by
  ext a b
  exact G.adjMatrix_twoSwitch_sub_apply h a b

private lemma adjMatrix_twoSwitch_sub_apply_outer {V R : Type*} [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V}
    (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] (a b : V) :
    ((G.twoSwitch i j k l).adjMatrix R - G.adjMatrix R) a b =
      ((if a = i then (1 : R) else 0) - (if a = j then 1 else 0)) *
        ((if b = k then 1 else 0) - (if b = l then 1 else 0)) +
      ((if a = k then 1 else 0) - (if a = l then 1 else 0)) *
        ((if b = i then 1 else 0) - (if b = j then 1 else 0)) := by
  rw [G.adjMatrix_twoSwitch_sub_apply h a b]
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, _⟩
  by_cases ha_i : a = i <;> by_cases ha_j : a = j <;>
    by_cases ha_k : a = k <;> by_cases ha_l : a = l <;>
    by_cases hb_i : b = i <;> by_cases hb_j : b = j <;>
    by_cases hb_k : b = k <;> by_cases hb_l : b = l <;>
    simp_all

/-- Bilinear-form variation under an admissible two-switch. -/
theorem dotProduct_adjMatrix_twoSwitch_mulVec_sub_bilinear {V R : Type*} [Fintype V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V}
    (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] (x y : V → R) :
    x ⬝ᵥ ((G.twoSwitch i j k l).adjMatrix R *ᵥ y) - x ⬝ᵥ (G.adjMatrix R *ᵥ y) =
      (x i - x j) * (y k - y l) + (x k - x l) * (y i - y j) := by
  classical
  let e : V → V → R := fun u a ↦ if a = u then 1 else 0
  have he_sum : ∀ u : V, ∀ z : V → R, ∑ a : V, e u a * z a = z u := fun u z ↦ by
    simp [e]
  have hsub : x ⬝ᵥ ((G.twoSwitch i j k l).adjMatrix R *ᵥ y) - x ⬝ᵥ (G.adjMatrix R *ᵥ y) =
      ∑ a : V, ∑ b : V, ((G.twoSwitch i j k l).adjMatrix R - G.adjMatrix R) a b * (x a * y b) := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hsub]
  have hrew :
      (∑ a : V, ∑ b : V, ((G.twoSwitch i j k l).adjMatrix R - G.adjMatrix R) a b * (x a * y b)) =
        ∑ a : V, ∑ b : V,
          ((e i a - e j a) * (e k b - e l b) * (x a * y b) +
            (e k a - e l a) * (e i b - e j b) * (x a * y b)) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [adjMatrix_twoSwitch_sub_apply_outer (R := R) G h a b]
    dsimp [e]
    ring
  rw [hrew]
  simp_rw [Finset.sum_add_distrib]
  have hfactor : ∀ p q r s : V,
      (∑ a : V, ∑ b : V, (e p a - e q a) * (e r b - e s b) * (x a * y b)) =
        (x p - x q) * (y r - y s) := by
    intro p q r s
    calc
      ∑ a : V, ∑ b : V, (e p a - e q a) * (e r b - e s b) * (x a * y b)
          = ∑ a : V, ∑ b : V, ((e p a - e q a) * x a) * ((e r b - e s b) * y b) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (∑ a : V, (e p a - e q a) * x a) * (∑ b : V, (e r b - e s b) * y b) := by
            rw [← Finset.sum_mul_sum]
      _ = (x p - x q) * (y r - y s) := by
            simp only [sub_mul, Finset.sum_sub_distrib, he_sum]
  rw [hfactor i j k l, hfactor k l i j]

/-- Quadratic-form variation under an admissible two-switch:
`x ⬝ᵥ ((G.twoSwitch i j k l).adjMatrix R *ᵥ x) - x ⬝ᵥ (G.adjMatrix R *ᵥ x)` equals
`2 * (x i - x j) * (x k - x l)`. -/
theorem dotProduct_adjMatrix_twoSwitch_mulVec_sub {V R : Type*} [Fintype V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V}
    (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] (x : V → R) :
    x ⬝ᵥ ((G.twoSwitch i j k l).adjMatrix R *ᵥ x) - x ⬝ᵥ (G.adjMatrix R *ᵥ x) =
      2 * (x i - x j) * (x k - x l) := by
  rw [G.dotProduct_adjMatrix_twoSwitch_mulVec_sub_bilinear h x x]
  ring

/-- Edge-sum variation of any function `φ : Sym2 V → R` under an admissible two-switch. -/
theorem sum_edgeFinset_twoSwitch_sub {V R : Type*} [Fintype V] [AddCommGroup R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V}
    (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj]
    (φ : Sym2 V → R) :
    ∑ e ∈ (G.twoSwitch i j k l).edgeFinset, φ e - ∑ e ∈ G.edgeFinset, φ e =
      φ s(i, k) + φ s(j, l) - φ s(i, l) - φ s(j, k) := by
  classical
  have hsum_eq : ∀ [DecidableRel (G.twoSwitch i j k l).Adj],
      ∑ e ∈ (G.twoSwitch i j k l).edgeFinset, φ e - ∑ e ∈ G.edgeFinset, φ e =
        φ s(i, k) + φ s(j, l) - φ s(i, l) - φ s(j, k) := by
    intro _
    have hcan := h
    rcases h with ⟨hij, _, hil, _, hjl, _, hadj_il, hadj_jk, hn_ik, hn_jl⟩
    have he_il : s(i, l) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj_il
    have hne_il_jk : s(j, k) ≠ s(i, l) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hij h1.symm
      · exact hjl h1
    have he_jk_er : s(j, k) ∈ G.edgeFinset.erase s(i, l) :=
      Finset.mem_erase.mpr ⟨hne_il_jk, mem_edgeFinset.mpr hadj_jk⟩
    have hne_ik_jl : s(i, k) ≠ s(j, l) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hij h1
      · exact hil h1
    have hn_ik_mem : s(i, k) ∉ (G.edgeFinset.erase s(i, l)).erase s(j, k) := fun hm ↦
      hn_ik (mem_edgeFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2)
    have hn_jl_mem : s(j, l) ∉ (G.edgeFinset.erase s(i, l)).erase s(j, k) := fun hm ↦
      hn_jl (mem_edgeFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2)
    have hn_ik_ins : s(i, k) ∉ insert s(j, l) ((G.edgeFinset.erase s(i, l)).erase s(j, k)) :=
      fun hm ↦ (Finset.mem_insert.mp hm).elim hne_ik_jl hn_ik_mem
    rw [G.edgeFinset_twoSwitch hcan, Finset.sum_insert hn_ik_ins, Finset.sum_insert hn_jl_mem]
    have hGsum : ∑ e ∈ G.edgeFinset, φ e =
        φ s(i, l) + φ s(j, k) + ∑ e ∈ (G.edgeFinset.erase s(i, l)).erase s(j, k), φ e := by
      rw [← Finset.add_sum_erase G.edgeFinset φ he_il,
        ← Finset.add_sum_erase (G.edgeFinset.erase s(i, l)) φ he_jk_er, add_assoc]
    rw [hGsum, ← add_assoc, add_sub_add_right_eq_sub, sub_add_eq_sub_sub]
  convert hsum_eq

/-- Edge-product sum variation under an admissible two-switch: for any `f : V → R` over a
commutative ring `R`, switching `(i, j, k, l)` changes `∑ e ∈ E, f(u) * f(v)` by
`(f i - f j) * (f k - f l)`. -/
theorem sum_edgeFinset_mul_twoSwitch_sub {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V}
    (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] (f : V → R) :
    ∑ e ∈ (G.twoSwitch i j k l).edgeFinset,
        Sym2.lift ⟨fun u v ↦ f u * f v, fun _ _ ↦ mul_comm _ _⟩ e -
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ f u * f v, fun _ _ ↦ mul_comm _ _⟩ e =
      (f i - f j) * (f k - f l) := by
  rw [G.sum_edgeFinset_twoSwitch_sub h]
  simp only [Sym2.lift_mk]
  ring

/-- Second Zagreb index (`M₂`) variation under an admissible two-switch over `ℝ`. -/
theorem sum_edgeFinset_mul_degree_twoSwitch_sub {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k l : V}
    (h : CanTwoSwitch G i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] :
    ∑ e ∈ (G.twoSwitch i j k l).edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.twoSwitch i j k l).degree u : ℝ) *
          ((G.twoSwitch i j k l).degree v : ℝ), fun _ _ ↦ mul_comm _ _⟩ e -
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ), fun _ _ ↦ mul_comm _ _⟩ e =
      ((G.degree i : ℝ) - (G.degree j : ℝ)) * ((G.degree k : ℝ) - (G.degree l : ℝ)) := by
  have hcongr :
      ∑ e ∈ (G.twoSwitch i j k l).edgeFinset,
          Sym2.lift ⟨fun u v ↦ ((G.twoSwitch i j k l).degree u : ℝ) *
            ((G.twoSwitch i j k l).degree v : ℝ), fun _ _ ↦ mul_comm _ _⟩ e =
        ∑ e ∈ (G.twoSwitch i j k l).edgeFinset,
          Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ),
            fun _ _ ↦ mul_comm _ _⟩ e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => simp only [Sym2.lift_mk, G.degree_twoSwitch h]
  rw [hcongr]
  exact G.sum_edgeFinset_mul_twoSwitch_sub h (fun v ↦ (G.degree v : ℝ))

end AlgebraicIdentities

/-! ### Berge (1970) / Hakimi–Fulkerson–Hoffman–McAndrew 2-switch connectedness theorem -/

section BergeTheorem

private lemma exists_sorted_target_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∃ S ⊆ Finset.univ.erase v, #S = G.degree v ∧
      ∀ y ∈ S, ∀ x ∈ (Finset.univ.erase v) \ S, G.degree x ≤ G.degree y := by
  let W := {w : V // w ≠ v}
  let m := Fintype.card W
  let e : W ≃ Fin m := Fintype.equivFin W
  let degW : Fin m → ℕ := fun a ↦ G.degree (e.symm a).val
  let σ : Equiv.Perm (Fin m) := Tuple.sortDesc degW
  have hm : m + 1 = Fintype.card V := by
    have hle : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hW : m = Fintype.card V - 1 := by
      dsimp [m, W]
      rw [Fintype.card_subtype_compl (· = v), Fintype.card_subtype_eq]
    omega
  have hd_le : G.degree v ≤ m := by
    have hlt := G.degree_lt_card_verts v
    omega
  let emb : Fin (G.degree v) → V := fun j ↦ (e.symm (σ (Fin.castLE hd_le j))).val
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Fin.castLE_injective hd_le (σ.injective (e.symm.injective (Subtype.val_injective hab)))
  let S : Finset V := Finset.univ.image emb
  refine ⟨S, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨(e.symm (σ (Fin.castLE hd_le j))).property, Finset.mem_univ _⟩
  · rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
  · intro y hy x hx
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rw [Finset.mem_sdiff, Finset.mem_erase] at hx
    rcases hx with ⟨⟨hxv, _⟩, hxS⟩
    let q : Fin m := σ.symm (e ⟨x, hxv⟩)
    have hxq : (e.symm (σ q)).val = x := by simp [q]
    have hdq : G.degree v ≤ q.val := by
      by_contra hlt
      push Not at hlt
      apply hxS
      refine Finset.mem_image.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, ?_⟩
      change (e.symm (σ (Fin.castLE hd_le ⟨q.val, hlt⟩))).val = x
      simpa [Fin.castLE] using hxq
    have hle : Fin.castLE hd_le j ≤ q := by change (j : ℕ) ≤ q.val; omega
    have hdeg_x : G.degree x = degW (σ q) := by
      dsimp only [degW]
      rw [hxq]
    have hdeg_y : G.degree (emb j) = degW (σ (Fin.castLE hd_le j)) := rfl
    rw [hdeg_x, hdeg_y]
    exact Tuple.antitone_sortDesc degW hle

private lemma align_neighborFinset_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {S : Finset V}
    (hS_sub : S ⊆ Finset.univ.erase v) (hS_card : #S = G.degree v)
    (hS_max : ∀ y ∈ S, ∀ x ∈ (Finset.univ.erase v) \ S, G.degree x ≤ G.degree y) :
    ∀ k : ℕ, ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      (∀ w, G'.degree w = G.degree w) →
      G.degree v - #(G'.neighborFinset v ∩ S) = k →
      ∃ G₁ : SimpleGraph V, Relation.ReflTransGen AdjTwoSwitch G' G₁ ∧
        ∀ w, G₁.Adj v w ↔ w ∈ S := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G' _ hG'deg hk
    by_cases heq : G'.neighborFinset v = S
    · refine ⟨G', Relation.ReflTransGen.refl, fun w ↦ ?_⟩
      rw [← heq, mem_neighborFinset]
    · have hcardN : #(G'.neighborFinset v) = #S := by
        rw [card_neighborFinset_eq_degree, hG'deg v, hS_card]
      have hN_sdiff : (G'.neighborFinset v \ S).Nonempty := Finset.ne_empty_iff_nonempty.mp
        fun hmt ↦ heq (Finset.eq_of_subset_of_card_le
          (Finset.sdiff_eq_empty_iff_subset.mp hmt) hcardN.ge)
      have hS_sdiff : (S \ G'.neighborFinset v).Nonempty := Finset.ne_empty_iff_nonempty.mp
        fun hmt ↦ heq (Finset.eq_of_subset_of_card_le
          (Finset.sdiff_eq_empty_iff_subset.mp hmt) hcardN.le).symm
      rcases hN_sdiff with ⟨x, hx⟩
      rcases hS_sdiff with ⟨y, hy⟩
      rw [Finset.mem_sdiff, mem_neighborFinset] at hx hy
      rcases hx with ⟨hvx, hxS⟩
      rcases hy with ⟨hyS, hvy⟩
      have hx_er : x ∈ (Finset.univ.erase v) \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvx.ne.symm, Finset.mem_univ _⟩, hxS⟩
      have hy_ne_v : y ≠ v := (Finset.mem_erase.mp (hS_sub hyS)).1
      have hdeg_xy : G'.degree x ≤ G'.degree y := by
        rw [hG'deg x, hG'deg y]; exact hS_max y hyS x hx_er
      let A : Finset V := (G'.neighborFinset y).erase x
      let B : Finset V := ((G'.neighborFinset x).erase v).erase y
      have hv_mem_Nx : v ∈ G'.neighborFinset x := (mem_neighborFinset G' x v).mpr hvx.symm
      have hv_not_Ny : v ∉ G'.neighborFinset y := fun hm ↦
        hvy ((mem_neighborFinset G' y v).mp hm).symm
      have hB_lt_A : #B < #A := by
        dsimp [A, B]
        by_cases hyx : G'.Adj y x
        · have hx_mem_Ny : x ∈ G'.neighborFinset y := (mem_neighborFinset G' y x).mpr hyx
          have hy_mem_er : y ∈ (G'.neighborFinset x).erase v :=
            Finset.mem_erase.mpr ⟨hy_ne_v, (mem_neighborFinset G' x y).mpr hyx.symm⟩
          have hcard2 : 2 ≤ G'.degree x := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.one_lt_card.mpr
              ⟨v, hv_mem_Nx, y, (mem_neighborFinset G' x y).mpr hyx.symm, hy_ne_v.symm⟩
          rw [Finset.card_erase_of_mem hx_mem_Ny, Finset.card_erase_of_mem hy_mem_er,
            Finset.card_erase_of_mem hv_mem_Nx, card_neighborFinset_eq_degree,
            card_neighborFinset_eq_degree]
          omega
        · have hx_not_Ny : x ∉ G'.neighborFinset y := fun hm ↦
            hyx ((mem_neighborFinset G' y x).mp hm)
          have hy_not_er : y ∉ (G'.neighborFinset x).erase v := fun hm ↦
            hyx ((mem_neighborFinset G' x y).mp (Finset.mem_erase.mp hm).2).symm
          have hcard1 : 1 ≤ G'.degree x := by
            rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_mem_Nx⟩
          rw [Finset.erase_eq_of_notMem hx_not_Ny, Finset.erase_eq_of_notMem hy_not_er,
            Finset.card_erase_of_mem hv_mem_Nx, card_neighborFinset_eq_degree,
            card_neighborFinset_eq_degree]
          omega
      have hAB_sdiff : (A \ B).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hmt ↦ by
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hmt)
        omega
      rcases hAB_sdiff with ⟨z, hz⟩
      rw [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset] at hz
      rcases hz with ⟨⟨hzx, hyz⟩, hzB⟩
      have hzv : z ≠ v := fun hzv_eq ↦
        hv_not_Ny ((mem_neighborFinset G' y v).mpr (hzv_eq ▸ hyz))
      have hzx_not : ¬ G'.Adj z x := by
        intro hc
        apply hzB
        exact Finset.mem_erase.mpr
          ⟨hyz.ne.symm, Finset.mem_erase.mpr ⟨hzv, (mem_neighborFinset G' x z).mpr hc.symm⟩⟩
      have hxy : x ≠ y := fun h_eq ↦ hxS (h_eq ▸ hyS)
      have hcan : CanTwoSwitch G' v z y x :=
        ⟨hzv.symm, hy_ne_v.symm, hvx.ne, hyz.ne.symm, hzx, hxy.symm, hvx, hyz.symm, hvy, hzx_not⟩
      let G'' : SimpleGraph V := G'.twoSwitch v z y x
      have hG''deg : ∀ w, G''.degree w = G.degree w := fun w ↦ by
        rw [G'.degree_twoSwitch hcan w, hG'deg w]
      have hN'' : G''.neighborFinset v ∩ S = insert y (G'.neighborFinset v ∩ S) := by
        ext w
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_inter,
          neighborFinset_twoSwitch_fst G' hcan, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hwN⟩, hwS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hwN, hwS⟩
        · rintro (rfl | ⟨hwN, hwS⟩)
          · exact ⟨Or.inl rfl, hyS⟩
          · exact ⟨Or.inr ⟨fun hwx ↦ hxS (hwx ▸ hwS), hwN⟩, hwS⟩
      have hy_not_inter : y ∉ G'.neighborFinset v ∩ S := fun hm ↦
        hvy ((mem_neighborFinset G' v y).mp (Finset.mem_inter.mp hm).1)
      have hcard_inter : #(G''.neighborFinset v ∩ S) = #(G'.neighborFinset v ∩ S) + 1 := by
        rw [hN'', Finset.card_insert_of_notMem hy_not_inter]
      have hlt_S : #(G'.neighborFinset v ∩ S) < G.degree v := by
        rw [← hS_card]
        exact Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.inter_subset_right |>.mpr
          ⟨y, hyS, hy_not_inter⟩)
      have hk' : G.degree v - #(G''.neighborFinset v ∩ S) < k := by omega
      obtain ⟨G₁, hG''G₁, hG₁⟩ :=
        ih (G.degree v - #(G''.neighborFinset v ∩ S)) hk' G'' hG''deg rfl
      exact ⟨G₁, Relation.ReflTransGen.head ⟨v, z, y, x, hcan, rfl⟩ hG''G₁, hG₁⟩

private lemma degree_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj] {v : V} (w : {w : V // w ≠ v}) :
    (A.induce {x : V | x ≠ v}).degree w =
      if A.Adj v w.val then A.degree w.val - 1 else A.degree w.val := by
  classical
  have himg : ((A.induce {x : V | x ≠ v}).neighborFinset w).map (Function.Embedding.subtype _) =
      (A.neighborFinset w.val).erase v := by
    ext u
    simp only [Finset.mem_map, mem_neighborFinset, comap_adj,
      Function.Embedding.coe_subtype, Finset.mem_erase]
    exact ⟨fun ⟨a, hwa, hau⟩ ↦ ⟨hau ▸ a.property, hau ▸ hwa⟩,
      fun ⟨huv, hwu⟩ ↦ ⟨⟨u, huv⟩, hwu, rfl⟩⟩
  have hcard_map : #((A.induce {x : V | x ≠ v}).neighborFinset w) =
      #((A.neighborFinset w.val).erase v) := by
    rw [← himg, Finset.card_map]
  rw [← card_neighborFinset_eq_degree, hcard_map]
  by_cases hvw : A.Adj v w.val
  · simp [hvw, Finset.card_erase_of_mem ((mem_neighborFinset A w.val v).mpr hvw.symm)]
  · have hv_not : v ∉ A.neighborFinset w.val := fun hm ↦
      hvw ((mem_neighborFinset A w.val v).mp hm).symm
    simp [hvw, Finset.erase_eq_of_notMem hv_not]

private lemma reflTransGen_adjTwoSwitch_of_card_eq :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj],
        (∀ v, G.degree v = H.degree v) → Relation.ReflTransGen AdjTwoSwitch G H := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard G H _ _ hdeg
    by_cases hn1 : n ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hGH : G = H := by
        ext u v
        have heq : u = v := Subsingleton.elim u v
        subst heq
        simp
      rw [hGH]
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      obtain ⟨S, hS_sub, hS_card, hS_max⟩ := exists_sorted_target_neighborFinset G v
      obtain ⟨G₁, hGG₁, hG₁_adj⟩ := align_neighborFinset_aux G hS_sub hS_card hS_max
        (G.degree v - #(G.neighborFinset v ∩ S)) G (fun _ ↦ rfl) rfl
      obtain ⟨H₁, hHH₁, hH₁_adj⟩ := align_neighborFinset_aux G hS_sub hS_card hS_max
        (G.degree v - #(H.neighborFinset v ∩ S)) H (fun w ↦ (hdeg w).symm) rfl
      have hG₁deg : ∀ w, G₁.degree w = G.degree w := fun w ↦
        (reflTransGen_adjTwoSwitch_degree_eq hGG₁ w).symm
      have hH₁deg : ∀ w, H₁.degree w = G.degree w := fun w ↦ by
        rw [← reflTransGen_adjTwoSwitch_degree_eq hHH₁ w, hdeg w]
      let W := {w : V // w ≠ v}
      let f : W ↪ V := Function.Embedding.subtype _
      let G₁' : SimpleGraph W := G₁.induce {w : V | w ≠ v}
      let H₁' : SimpleGraph W := H₁.induce {w : V | w ≠ v}
      have hW_card : Fintype.card W < n := by
        have hc : Fintype.card W = Fintype.card V - 1 := by
          dsimp [W]
          rw [Fintype.card_subtype_compl (· = v), Fintype.card_subtype_eq]
        omega
      have hdeg' : ∀ w : W, G₁'.degree w = H₁'.degree w := fun w ↦ by
        dsimp only [G₁', H₁']
        rw [degree_induce_ne G₁ w, degree_induce_ne H₁ w, hG₁deg w.val, hH₁deg w.val]
        have hiff : G₁.Adj v w.val ↔ H₁.Adj v w.val := by rw [hG₁_adj w.val, hH₁_adj w.val]
        simp only [hiff]
      have hG₁'H₁' : Relation.ReflTransGen AdjTwoSwitch G₁' H₁' :=
        ih (Fintype.card W) hW_card rfl hdeg'
      let K : SimpleGraph V := G₁ \ G₁'.map f
      have hK_disj : ∀ x y : W, ¬ K.Adj (f x) (f y) := fun x y hxy ↦
        hxy.2 (map_adj_apply.mpr hxy.1)
      have hG₁_eq : G₁'.map f ⊔ K = G₁ := by
        ext a b
        simp only [sup_adj, sdiff_adj, map_adj, comap_adj, K, G₁', f]
        constructor
        · rintro (⟨_, _, hxy, rfl, rfl⟩ | ⟨hab, _⟩)
          · exact hxy
          · exact hab
        · intro hab
          by_cases ha : a = v
          · exact Or.inr ⟨hab, fun ⟨x, _, _, hx, _⟩ ↦ x.property (hx.trans ha)⟩
          · by_cases hb : b = v
            · exact Or.inr ⟨hab, fun ⟨_, y, _, _, hy⟩ ↦ y.property (hy.trans hb)⟩
            · exact Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩
      have hH₁_eq : H₁'.map f ⊔ K = H₁ := by
        ext a b
        simp only [sup_adj, sdiff_adj, map_adj, comap_adj, K, G₁', H₁', f]
        constructor
        · rintro (⟨_, _, hxy, rfl, rfl⟩ | ⟨hab, hnot⟩)
          · exact hxy
          · by_cases ha : a = v
            · subst ha; exact (hH₁_adj b).mpr ((hG₁_adj b).mp hab)
            · by_cases hb : b = v
              · subst hb; exact ((hH₁_adj a).mpr ((hG₁_adj a).mp hab.symm)).symm
              · exact False.elim (hnot ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩)
        · intro hab
          by_cases ha : a = v
          · refine Or.inr ⟨?_, fun ⟨x, _, _, hx, _⟩ ↦ x.property (hx.trans ha)⟩
            subst ha; exact (hG₁_adj b).mpr ((hH₁_adj b).mp hab)
          · by_cases hb : b = v
            · refine Or.inr ⟨?_, fun ⟨_, y, _, _, hy⟩ ↦ y.property (hy.trans hb)⟩
              subst hb; exact ((hG₁_adj a).mpr ((hH₁_adj a).mp hab.symm)).symm
            · exact Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩
      have hG₁H₁ : Relation.ReflTransGen AdjTwoSwitch G₁ H₁ := by
        rw [← hG₁_eq, ← hH₁_eq]
        exact reflTransGen_adjTwoSwitch_map_sup f hK_disj hG₁'H₁'
      exact (hGG₁.trans hG₁H₁).trans (reflTransGen_adjTwoSwitch_symm hHH₁)

/-- **Berge (1970) / Hakimi–Fulkerson–Hoffman–McAndrew 2-switch connectedness theorem**:
any two finite simple graphs with the same vertex degrees can be transformed into each other
by a finite sequence of admissible two-switches. -/
theorem reflTransGen_adjTwoSwitch_of_degree_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeg : ∀ v, G.degree v = H.degree v) :
    Relation.ReflTransGen AdjTwoSwitch G H := by
  classical
  exact reflTransGen_adjTwoSwitch_of_card_eq (Fintype.card V) rfl hdeg

/-- Characterization of two-switch reachability on finite vertex types by equality of vertex
degrees. -/
theorem reflTransGen_adjTwoSwitch_iff_degree_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Relation.ReflTransGen AdjTwoSwitch G H ↔ ∀ v, G.degree v = H.degree v :=
  ⟨reflTransGen_adjTwoSwitch_degree_eq, reflTransGen_adjTwoSwitch_of_degree_eq⟩

/-- **Berge's 2-switch connectedness theorem** (`DecidableEq`/`DecidableRel`-free `[Finite V]`
formulation in terms of `Set.ncard` of neighbor sets). -/
theorem reflTransGen_adjTwoSwitch_of_ncard_neighborSet_eq {V : Type*} [Finite V]
    {G H : SimpleGraph V}
    (hdeg : ∀ v, (G.neighborSet v).ncard = (H.neighborSet v).ncard) :
    Relation.ReflTransGen AdjTwoSwitch G H := by
  have hfin : Fintype V := Fintype.ofFinite V
  classical
  refine reflTransGen_adjTwoSwitch_of_degree_eq fun v ↦ ?_
  rw [← G.ncard_neighborSet v, ← H.ncard_neighborSet v, hdeg v]

/-- `DecidableRel`-free characterization of two-switch reachability by equality of neighbor-set
cardinalities. -/
theorem reflTransGen_adjTwoSwitch_iff_ncard_neighborSet_eq {V : Type*} [Finite V]
    {G H : SimpleGraph V} :
    Relation.ReflTransGen AdjTwoSwitch G H ↔
      ∀ v, (G.neighborSet v).ncard = (H.neighborSet v).ncard :=
  ⟨reflTransGen_adjTwoSwitch_ncard_neighborSet_eq,
    reflTransGen_adjTwoSwitch_of_ncard_neighborSet_eq⟩

end BergeTheorem

/-! ### Concrete witnesses on `Fin 4` -/

section Witnesses

/-- Positive `2`-switch witness on the nontrivial type `Fin 4`: the perfect matching
`{0-3, 1-2}` admits the two-switch `(0, 1, 2, 3)` producing `{0-2, 1-3}`. -/
theorem canTwoSwitch_fin4_witness :
    let M₁ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 3), s(1, 2)}
    let M₂ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 2), s(1, 3)}
    Nontrivial (Fin 4) ∧ CanTwoSwitch M₁ 0 1 2 3 ∧ M₁.twoSwitch 0 1 2 3 = M₂ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · decide
  · ext u v
    rw [twoSwitch_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Positive reachability witness on `Fin 4`: the two matchings `{0-3, 1-2}` and `{0-2, 1-3}` are
related by `AdjTwoSwitch` and hence by `Relation.ReflTransGen AdjTwoSwitch`. -/
theorem reflTransGen_adjTwoSwitch_fin4_witness :
    let M₁ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 3), s(1, 2)}
    let M₂ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 2), s(1, 3)}
    Nontrivial (Fin 4) ∧ Relation.ReflTransGen AdjTwoSwitch M₁ M₂ := by
  refine ⟨inferInstance, Relation.ReflTransGen.single ⟨0, 1, 2, 3, ?_, ?_⟩⟩
  · exact canTwoSwitch_fin4_witness.2.1
  · exact canTwoSwitch_fin4_witness.2.2.symm

/-- Active algebraic witness on `Fin 4`: for the weight vector `f = ![1, 0, 2, 0]`, switching
`{0-3, 1-2}` to `{0-2, 1-3}` increases the edge-product sum by `(1 - 0) * (2 - 0) = 2` and the
Rayleigh quadratic form by `4`. -/
theorem sum_edgeFinset_mul_fin4_witness :
    let M₁ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 3), s(1, 2)}
    let f : Fin 4 → ℝ := ![1, 0, 2, 0]
    Nontrivial (Fin 4) ∧
      (∑ e ∈ (M₁.twoSwitch 0 1 2 3).edgeFinset,
          Sym2.lift ⟨fun u v ↦ f u * f v, fun _ _ ↦ mul_comm _ _⟩ e -
        ∑ e ∈ M₁.edgeFinset,
          Sym2.lift ⟨fun u v ↦ f u * f v, fun _ _ ↦ mul_comm _ _⟩ e = 2) ∧
      (f ⬝ᵥ ((M₁.twoSwitch 0 1 2 3).adjMatrix ℝ *ᵥ f) - f ⬝ᵥ (M₁.adjMatrix ℝ *ᵥ f) = 4) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have hsum := sum_edgeFinset_mul_twoSwitch_sub _ canTwoSwitch_fin4_witness.2.1
      (![1, 0, 2, 0] : Fin 4 → ℝ)
    convert hsum
    norm_num
  · rw [dotProduct_adjMatrix_twoSwitch_mulVec_sub _ canTwoSwitch_fin4_witness.2.1]
    norm_num

/-- Negative non-reachability witness on the nontrivial type `Fin 4`: graphs with different degree
sequences cannot be connected by any finite sequence of two-switches. -/
theorem not_reflTransGen_adjTwoSwitch_fin4_witness :
    let G₁ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 1)}
    let G₂ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 3), s(1, 2)}
    Nontrivial (Fin 4) ∧ ¬ Relation.ReflTransGen AdjTwoSwitch G₁ G₂ := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hdeg := reflTransGen_adjTwoSwitch_degree_eq h 2
  have h1 : (fromEdgeSet {s((0 : Fin 4), 1)}).degree 2 = 0 := by decide
  have h2 : (fromEdgeSet {s((0 : Fin 4), 3), s(1, 2)}).degree 2 = 1 := by decide
  omega

end Witnesses

end SimpleGraph
