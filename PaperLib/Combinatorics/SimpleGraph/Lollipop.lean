/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.Barbell
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Lollipop Graphs, Canonical `Fin` Indexing, and Terminal Tail Edges

This module defines the lollipop graph $L_{r, s}$ (`SimpleGraph.lollipopGraph r s`) obtained by
joining $K_r$ on `Fin r` to $P_s$ on `Fin s` via a single bridge edge between `r - 1` and `0`
(Brightwell and Winkler, *J. Graph Theory* 14 (1990), 547–554; Brouwer and Haemers, *Spectra of
Graphs*, Springer, 2011), establishing $L_{r, s} \simeq B(r, s - 1, 1)$, connectivity, exact
degree and edge-count formulas, the contiguous `Fin (r + s)` model `lollipopGraphFin`, the
terminal far-edge API, and small-parameter benchmarks under standard Lean axioms.

## Main declarations

- `lollipopGraph`, `lollipopGraph_def`, `instDecidableRelLollipopGraphAdj`,
  `lollipopGraphIsoBarbellGraph`
- `connected_lollipopGraph`, `not_connected_lollipopGraph_zero_zero`, `degree_lollipopGraph_inl`,
  `degree_lollipopGraph_inr`, `card_edgeFinset_lollipopGraph`
- `lollipopGraphFin`, `lollipopGraphIsoFin`, `lollipopGraphFin_adj_val`,
  `connected_lollipopGraphFin`, `lollipopFarEdge`, `lollipopFarEdgeFin`,
  `map_lollipopGraphIsoFin_lollipopFarEdge`, `lollipopFarEdge_mem_edgeSet`,
  `lollipopFarEdgeFin_mem_edgeSet`
- `lollipopGraphOneIsoPath`, `lollipopGraphTwoIsoPath`, `lollipopGraphOneOneIsoTop`,
  `lollipopGraphTwoOneIsoPathThree`, `lollipopGraphTwoTwoIsoPathFour`,
  `not_nonempty_iso_lollipopGraph_pathGraph_of_three_le`

## References

* Connor Albright, Kimberly P. Hadaway, Ari Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen,
  et al., *On the Edge Derivative of the Normalized Laplacian with Applications to Kemeny's
  Constant*, arXiv:2211.01495 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Lollipop Graph on `Fin r ⊕ Fin s` and Adjacency API -/

/-- The lollipop graph `lollipopGraph r s` ($L_{r, s}$) on `Fin r ⊕ Fin s`, formed by a complete
graph $K_r$ on `Fin r`, a path graph $P_s$ on `Fin s`, and a single bridge edge joining the last
clique vertex `a.1 + 1 = r` to the initial path vertex `i.1 = 0`. -/
def lollipopGraph (r s : ℕ) : SimpleGraph (Fin r ⊕ Fin s) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => a ≠ b
    | .inr i, .inr j => (pathGraph s).Adj i j
    | .inl a, .inr i => a.val + 1 = r ∧ i.val = 0
    | .inr i, .inl a => a.val + 1 = r ∧ i.val = 0
  symm := ⟨fun u v h ↦ by
    rcases u with a | i <;> rcases v with b | j <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with a | i
    · exact h rfl
    · exact (pathGraph s).loopless.irrefl i h⟩

/-- Definitional characterization of the adjacency relation of `SimpleGraph.lollipopGraph`. -/
theorem lollipopGraph_def (r s : ℕ) :
    (lollipopGraph r s).Adj = fun u v ↦
      match u, v with
      | .inl a, .inl b => a ≠ b
      | .inr i, .inr j => (pathGraph s).Adj i j
      | .inl a, .inr i => a.val + 1 = r ∧ i.val = 0
      | .inr i, .inl a => a.val + 1 = r ∧ i.val = 0 := by rfl

@[simp, grind =] theorem lollipopGraph_adj_inl_inl {r s : ℕ} {a b : Fin r} :
    (lollipopGraph r s).Adj (.inl a) (.inl b) ↔ a ≠ b := by rfl

@[simp, grind =] theorem lollipopGraph_adj_inr_inr {r s : ℕ} {i j : Fin s} :
    (lollipopGraph r s).Adj (.inr i) (.inr j) ↔ (pathGraph s).Adj i j := by rfl

@[simp, grind =] theorem lollipopGraph_adj_inl_inr {r s : ℕ} {a : Fin r} {i : Fin s} :
    (lollipopGraph r s).Adj (.inl a) (.inr i) ↔ a.val + 1 = r ∧ i.val = 0 := by rfl

@[simp, grind =] theorem lollipopGraph_adj_inr_inl {r s : ℕ} {i : Fin s} {a : Fin r} :
    (lollipopGraph r s).Adj (.inr i) (.inl a) ↔ a.val + 1 = r ∧ i.val = 0 := by rfl

/-- Decidable adjacency relation for `SimpleGraph.lollipopGraph`. -/
instance instDecidableRelLollipopGraphAdj (r s : ℕ) : DecidableRel (lollipopGraph r s).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inr i, .inr j => inferInstanceAs (Decidable ((pathGraph s).Adj i j))
  | .inl a, .inr i => inferInstanceAs (Decidable (a.val + 1 = r ∧ i.val = 0))
  | .inr i, .inl a => inferInstanceAs (Decidable (a.val + 1 = r ∧ i.val = 0))

/-! ### 2. Isomorphism with Barbell Graphs and Connectivity -/

/-- Canonical graph isomorphism between `lollipopGraph r s` ($L_{r, s}$) and the degenerate
barbell graph `barbellGraph r (s - 1) 1` ($B(r, s - 1, 1)$) for `1 ≤ r` and `1 ≤ s`. -/
def lollipopGraphIsoBarbellGraph {r s : ℕ} (_hr : 1 ≤ r) (hs : 1 ≤ s) :
    lollipopGraph r s ≃g barbellGraph r (s - 1) 1 where
  toFun
    | .inl a => .inl a.rev
    | .inr i => if hi : i.val < s - 1 then .inr (.inl ⟨i.val, hi⟩) else .inr (.inr 0)
  invFun
    | .inl a => .inl a.rev
    | .inr (.inl j) => .inr ⟨j.val, by omega⟩
    | .inr (.inr _) => .inr ⟨s - 1, by omega⟩
  left_inv
    | .inl _ => by simp
    | .inr i => by
        dsimp only; split_ifs with hi
        · rfl
        · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv
    | .inl _ => by simp
    | .inr (.inl j) => by
        dsimp only; split_ifs with hj
        · rfl
        · exact absurd j.isLt hj
    | .inr (.inr _) => by
        dsimp only; split_ifs with hlt
        · omega
        · exact congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim _ _)
  map_rel_iff' {u v} := by
    rcases u with a | i <;> rcases v with b | j <;> dsimp only [Equiv.coe_fn_mk]
    · simp [Fin.rev_injective.ne_iff]
    · split_ifs with hj
      · simp only [barbellGraph_adj_inl_inr_inl, lollipopGraph_adj_inl_inr, Fin.val_rev]
        have := a.isLt; omega
      · simp only [barbellGraph_adj_inl_inr_inr, lollipopGraph_adj_inl_inr, Fin.val_rev,
          Fin.val_zero, and_true]; have := a.isLt; have := j.isLt; omega
    · split_ifs with hi
      · simp only [barbellGraph_adj_inr_inl_inl, lollipopGraph_adj_inr_inl, Fin.val_rev]
        have := b.isLt; omega
      · simp only [barbellGraph_adj_inr_inr_inl, lollipopGraph_adj_inr_inl, Fin.val_rev,
          Fin.val_zero, and_true]; have := b.isLt; have := i.isLt; omega
    · split_ifs with hi hj hj
      · simp [pathGraph_adj]
      · simp only [barbellGraph_adj_inr_inl_inr_inr, Fin.val_zero, and_true,
          lollipopGraph_adj_inr_inr, pathGraph_adj]; have := j.isLt; omega
      · simp only [barbellGraph_adj_inr_inr_inr_inl, Fin.val_zero, and_true,
          lollipopGraph_adj_inr_inr, pathGraph_adj]; have := i.isLt; omega
      · simp only [barbellGraph_adj_inr_inr_inr_inr, ne_eq, not_true_eq_false,
          lollipopGraph_adj_inr_inr, pathGraph_adj, false_iff]; have := i.isLt; have :=
              j.isLt; omega

@[simp, grind =] theorem lollipopGraphIsoBarbellGraph_apply_inl {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) (a : Fin r) : lollipopGraphIsoBarbellGraph hr hs (.inl a) = .inl a.rev := by rfl

@[simp, grind =] theorem lollipopGraphIsoBarbellGraph_apply_inr_of_lt {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) {i : Fin s} (hi : i.val < s - 1) :
    lollipopGraphIsoBarbellGraph hr hs (.inr i) = .inr (.inl ⟨i.val, hi⟩) := by
  simp [lollipopGraphIsoBarbellGraph, hi]

@[simp, grind =] theorem lollipopGraphIsoBarbellGraph_apply_inr_of_eq {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) {i : Fin s} (hi : i.val + 1 = s) :
    lollipopGraphIsoBarbellGraph hr hs (.inr i) = .inr (.inr 0) := by
  simp [lollipopGraphIsoBarbellGraph, show ¬ i.val < s - 1 by omega]

/-- `lollipopGraph r s` is connected whenever `1 ≤ r` and `1 ≤ s`. -/
theorem connected_lollipopGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (lollipopGraph r s).Connected :=
  (lollipopGraphIsoBarbellGraph hr hs).connected_iff.mpr
    (connected_barbellGraph (p := s - 1) hr le_rfl)

/-- The empty lollipop graph `lollipopGraph 0 0` is not connected. -/
theorem not_connected_lollipopGraph_zero_zero : ¬ (lollipopGraph 0 0).Connected :=
  fun h ↦ h.nonempty.elim fun | .inl a => Fin.elim0 a | .inr i => Fin.elim0 i

/-! ### 3. Vertex Degrees and Edge Count -/

private lemma card_filter_sum_eq {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun a ↦ p (.inl a))).card +
        (Finset.univ.filter (fun b ↦ p (.inr b))).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

private lemma card_filter_fin_val_eq {n k : ℕ} :
    (Finset.univ.filter (fun i : Fin n ↦ i.val = k)).card = if k < n then 1 else 0 := by
  split_ifs with hk
  · rw [show Finset.univ.filter (fun i : Fin n ↦ i.val = k) = {⟨k, hk⟩} by ext; simp [Fin.ext_iff],
      Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ hi; exact hk (hi ▸ i.isLt)

private lemma card_filter_pathGraph_adj {s : ℕ} (i : Fin s) :
    (Finset.univ.filter (fun j : Fin s ↦ (pathGraph s).Adj i j)).card =
      (if 1 ≤ i.val then 1 else 0) + (if i.val + 1 < s then 1 else 0) := by
  have hpart : Finset.univ.filter (fun j : Fin s ↦ (pathGraph s).Adj i j) =
      Finset.univ.filter (fun j : Fin s ↦ j.val + 1 = i.val) ∪
        Finset.univ.filter (fun j : Fin s ↦ i.val + 1 = j.val) := by
    ext; simp [pathGraph_adj, or_comm]
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
  have hleft : (Finset.univ.filter (fun j : Fin s ↦ j.val + 1 = i.val)).card =
      if 1 ≤ i.val then 1 else 0 := by
    split_ifs with hi1
    · rw [Finset.filter_congr (q := fun j : Fin s ↦ j.val = i.val - 1) (fun _ _ ↦ by omega),
        card_filter_fin_val_eq, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i.val - 1 < s) h]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro _ _; omega
  rw [hleft, Finset.filter_congr (q := fun j : Fin s ↦ j.val = i.val + 1) (fun _ _ ↦ eq_comm),
    card_filter_fin_val_eq]

/-- Exact degree of any clique vertex `.inl a` in `lollipopGraph r s`. -/
theorem degree_lollipopGraph_inl {r s : ℕ} (a : Fin r) :
    (lollipopGraph r s).degree (.inl a) = (r - 1) + if a.val + 1 = r ∧ 1 ≤ s then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree,
    show (lollipopGraph r s).neighborFinset (.inl a) =
      Finset.univ.filter (fun v ↦ (lollipopGraph r s).Adj (.inl a) v) by ext; simp,
    card_filter_sum_eq,
    show Finset.univ.filter (fun b : Fin r ↦ (lollipopGraph r s).Adj (.inl a) (.inl b)) =
      Finset.univ.erase a by ext; simp [ne_comm],
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  by_cases ha : a.val + 1 = r
  · simp only [lollipopGraph_adj_inl_inr, ha, true_and, card_filter_fin_val_eq]
    split_ifs <;> omega
  · simp [lollipopGraph_adj_inl_inr, ha]

/-- Any non-bridge clique vertex (`a.1 + 1 < r`) in `lollipopGraph r s` has degree `r - 1`. -/
theorem degree_lollipopGraph_inl_of_lt {r s : ℕ} {a : Fin r} (ha : a.val + 1 < r) :
    (lollipopGraph r s).degree (.inl a) = r - 1 := by
  rw [degree_lollipopGraph_inl]; split_ifs <;> omega

/-- When `1 ≤ s`, the bridge clique vertex (`a.1 + 1 = r`) has degree `r`. -/
theorem degree_lollipopGraph_inl_of_eq {r s : ℕ} {a : Fin r} (ha : a.val + 1 = r) (hs : 1 ≤ s) :
    (lollipopGraph r s).degree (.inl a) = r := by
  rw [degree_lollipopGraph_inl]; split_ifs <;> omega

/-- Exact degree of any path vertex `.inr i` in `lollipopGraph r s`. -/
theorem degree_lollipopGraph_inr {r s : ℕ} (i : Fin s) :
    (lollipopGraph r s).degree (.inr i) =
      (if 1 ≤ r ∧ i.val = 0 then 1 else 0) +
        (if 1 ≤ i.val then 1 else 0) + (if i.val + 1 < s then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree,
    show (lollipopGraph r s).neighborFinset (.inr i) =
      Finset.univ.filter (fun v ↦ (lollipopGraph r s).Adj (.inr i) v) by ext; simp,
    card_filter_sum_eq]
  have hinl : (Finset.univ.filter
      (fun a : Fin r ↦ (lollipopGraph r s).Adj (.inr i) (.inl a))).card =
      if 1 ≤ r ∧ i.val = 0 then 1 else 0 := by
    by_cases hi0 : i.val = 0
    · simp only [lollipopGraph_adj_inr_inl, hi0, and_true]; split_ifs with hr
      · rw [Finset.filter_congr (q := fun a : Fin r ↦ a.val = r - 1)
            (fun a _ ↦ by have := a.isLt; omega),
          card_filter_fin_val_eq, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r - 1 < r) h]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro a _; have := a.isLt; omega
    · simp [lollipopGraph_adj_inr_inl, hi0]
  rw [hinl, show (Finset.univ.filter
      (fun j : Fin s ↦ (lollipopGraph r s).Adj (.inr i) (.inr j))).card = _ from
      by simpa only [lollipopGraph_adj_inr_inr] using card_filter_pathGraph_adj i, add_assoc]

/-- When `1 ≤ r`, every non-leaf path vertex (`i.1 + 1 < s`) has degree `2`. -/
theorem degree_lollipopGraph_inr_of_lt {r s : ℕ} (hr : 1 ≤ r) {i : Fin s} (hi : i.val + 1 < s) :
    (lollipopGraph r s).degree (.inr i) = 2 := by
  rw [degree_lollipopGraph_inr]; split_ifs <;> omega

/-- When `1 ≤ r`, the terminal path vertex (`i.1 + 1 = s`) has degree `1`. -/
theorem degree_lollipopGraph_inr_of_eq {r s : ℕ} (hr : 1 ≤ r) {i : Fin s} (hi : i.val + 1 = s) :
    (lollipopGraph r s).degree (.inr i) = 1 := by
  rw [degree_lollipopGraph_inr]; split_ifs <;> omega

/-- When `2 ≤ s`, the leaf path vertex (`i.1 + 1 = s`) has degree `1`. -/
theorem degree_lollipopGraph_inr_leaf {r s : ℕ} (hs : 2 ≤ s) {i : Fin s} (hi : i.val + 1 = s) :
    (lollipopGraph r s).degree (.inr i) = 1 := by
  rw [degree_lollipopGraph_inr]; split_ifs <;> omega

/-- For `1 ≤ r` and `1 ≤ s`, `lollipopGraph r s` has `r * (r - 1) / 2 + s` edges. -/
theorem card_edgeFinset_lollipopGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (lollipopGraph r s).edgeFinset.card = r * (r - 1) / 2 + s := by
  have hhand := (lollipopGraph r s).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hhand
  let aLast : Fin r := ⟨r - 1, by omega⟩
  have hsum_inl : ∑ a : Fin r, (lollipopGraph r s).degree (.inl a) = r * (r - 1) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aLast),
      degree_lollipopGraph_inl_of_eq (by dsimp [aLast]; omega) hs,
      Finset.sum_congr rfl fun a ha ↦ degree_lollipopGraph_inl_of_lt (by
        have hne : a.val ≠ r - 1 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have := a.isLt; omega),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ aLast), Finset.card_fin,
      smul_eq_mul]
    rcases r with _ | r'
    · omega
    · simp; ring
  let iLast : Fin s := ⟨s - 1, by omega⟩
  have hsum_inr : ∑ i : Fin s, (lollipopGraph r s).degree (.inr i) = 2 * s - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iLast),
      degree_lollipopGraph_inr_of_eq hr (by dsimp [iLast]; omega),
      Finset.sum_congr rfl fun i hi ↦ degree_lollipopGraph_inr_of_lt hr (by
        have hne : i.val ≠ s - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have := i.isLt; omega),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ iLast), Finset.card_fin,
      smul_eq_mul]
    omega
  rw [hsum_inl, hsum_inr] at hhand
  obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self r).two_dvd; omega

/-! ### 4. Canonical `Fin (r + s)` Realization and Terminal Far Edge -/

/-- Canonical lollipop graph on `Fin (r + s)` via `finSumFinEquiv`. -/
def lollipopGraphFin (r s : ℕ) : SimpleGraph (Fin (r + s)) :=
  finSumFinEquiv.simpleGraph (lollipopGraph r s)

/-- Unfolding of `SimpleGraph.lollipopGraphFin` via `Equiv.simpleGraph`. -/
theorem lollipopGraphFin_def (r s : ℕ) :
    lollipopGraphFin r s = finSumFinEquiv.simpleGraph (lollipopGraph r s) := by rfl

@[simp, grind =] theorem lollipopGraphFin_adj {r s : ℕ} (u v : Fin (r + s)) :
    (lollipopGraphFin r s).Adj u v ↔
      (lollipopGraph r s).Adj (finSumFinEquiv.symm u) (finSumFinEquiv.symm v) := by rfl

/-- Decidable adjacency relation for `SimpleGraph.lollipopGraphFin`. -/
instance instDecidableRelLollipopGraphFinAdj (r s : ℕ) :
    DecidableRel (lollipopGraphFin r s).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((lollipopGraph r s).Adj (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)))

/-- Explicit coordinate characterization of adjacency in `lollipopGraphFin r s`: vertices in
`{0, ..., r - 1}` form a clique and `{r - 1, r, ..., r + s - 1}` forms an induced path. -/
theorem lollipopGraphFin_adj_val {r s : ℕ} (u v : Fin (r + s)) :
    (lollipopGraphFin r s).Adj u v ↔
      (u ≠ v ∧ u.val < r ∧ v.val < r) ∨
        (r ≤ u.val + 1 ∧ u.val + 1 = v.val) ∨ (r ≤ v.val + 1 ∧ v.val + 1 = u.val) := by
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective v
  rw [lollipopGraphFin_adj, finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply,
    ne_eq, finSumFinEquiv.apply_eq_iff_eq]
  rcases x with a | i <;> rcases y with b | j
  · simp only [lollipopGraph_adj_inl_inl, ne_eq, Sum.inl.injEq, Fin.ext_iff,
      finSumFinEquiv_apply_left, Fin.val_castAdd]; have := a.isLt; have := b.isLt; omega
  · simp only [lollipopGraph_adj_inl_inr, Sum.inl_ne_inr, not_false_eq_true, true_and,
      finSumFinEquiv_apply_left, Fin.val_castAdd, finSumFinEquiv_apply_right, Fin.val_natAdd]
    have := a.isLt; have := j.isLt; omega
  · simp only [lollipopGraph_adj_inr_inl, Sum.inr_ne_inl, not_false_eq_true, true_and,
      finSumFinEquiv_apply_left, Fin.val_castAdd, finSumFinEquiv_apply_right, Fin.val_natAdd]
    have := b.isLt; have := i.isLt; omega
  · simp only [lollipopGraph_adj_inr_inr, pathGraph_adj, Sum.inr.injEq, Fin.ext_iff,
      finSumFinEquiv_apply_right, Fin.val_natAdd]; have := i.isLt; have := j.isLt; omega

/-- Canonical isomorphism `lollipopGraph r s ≃g lollipopGraphFin r s` via `finSumFinEquiv`. -/
def lollipopGraphIsoFin (r s : ℕ) : lollipopGraph r s ≃g lollipopGraphFin r s where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by simp

@[simp] theorem lollipopGraphIsoFin_toEquiv (r s : ℕ) :
    (lollipopGraphIsoFin r s).toEquiv = finSumFinEquiv := by rfl

@[simp, grind =] theorem lollipopGraphIsoFin_apply (r s : ℕ) (x : Fin r ⊕ Fin s) :
    lollipopGraphIsoFin r s x = finSumFinEquiv x := by rfl

@[simp, grind =] theorem lollipopGraphIsoFin_symm_apply (r s : ℕ) (u : Fin (r + s)) :
    (lollipopGraphIsoFin r s).symm u = finSumFinEquiv.symm u := by rfl

/-- `lollipopGraphFin r s` is connected whenever `1 ≤ r` and `1 ≤ s`. -/
theorem connected_lollipopGraphFin {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (lollipopGraphFin r s).Connected :=
  (lollipopGraphIsoFin r s).connected_iff.mp (connected_lollipopGraph hr hs)

/-- For `1 ≤ r` and `1 ≤ s`, `lollipopGraphFin r s` has `r * (r - 1) / 2 + s` edges. -/
theorem card_edgeFinset_lollipopGraphFin {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (lollipopGraphFin r s).edgeFinset.card = r * (r - 1) / 2 + s := by
  rw [← (lollipopGraphIsoFin r s).card_edgeFinset_eq, card_edgeFinset_lollipopGraph hr hs]

/-- The terminal tail ("far") edge of `lollipopGraph r s`: the leaf edge of the path when `2 ≤ s`,
and the unique bridge-leaf edge when `s = 1`. -/
def lollipopFarEdge {r s : ℕ} (_hr : 1 ≤ r) (hs : 1 ≤ s) (_hn : 2 ≤ r + s) :
    Sym2 (Fin r ⊕ Fin s) :=
  if h2 : 2 ≤ s then s(.inr ⟨s - 2, by omega⟩, .inr ⟨s - 1, by omega⟩)
  else s(.inl ⟨r - 1, by omega⟩, .inr ⟨0, hs⟩)

/-- Unfolding of `SimpleGraph.lollipopFarEdge`. -/
theorem lollipopFarEdge_def {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : 2 ≤ r + s) :
    lollipopFarEdge hr hs hn =
      if h2 : 2 ≤ s then s(.inr ⟨s - 2, by omega⟩, .inr ⟨s - 1, by omega⟩)
      else s(.inl ⟨r - 1, by omega⟩, .inr ⟨0, hs⟩) := by rfl

/-- `lollipopFarEdge` is an edge of `lollipopGraph r s`. -/
theorem lollipopFarEdge_mem_edgeSet {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : 2 ≤ r + s) :
    lollipopFarEdge hr hs hn ∈ (lollipopGraph r s).edgeSet := by
  rw [lollipopFarEdge_def]; split_ifs with h2
  · simp only [mem_edgeSet, lollipopGraph_adj_inr_inr, pathGraph_adj]; omega
  · simp only [mem_edgeSet, lollipopGraph_adj_inl_inr]; exact ⟨Nat.sub_add_cancel hr, trivial⟩

/-- `lollipopFarEdge` is non-diagonal. -/
theorem lollipopFarEdge_not_isDiag {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : 2 ≤ r + s) :
    ¬ (lollipopFarEdge hr hs hn).IsDiag :=
  (lollipopGraph r s).not_isDiag_of_mem_edgeSet (lollipopFarEdge_mem_edgeSet hr hs hn)

/-- The terminal pair `s(n - 2, n - 1)` on `Fin n` (`2 ≤ n`). -/
def lollipopFarEdgeFin (n : ℕ) (hn : 2 ≤ n) : Sym2 (Fin n) :=
  s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)

/-- Unfolding of `SimpleGraph.lollipopFarEdgeFin`. -/
theorem lollipopFarEdgeFin_def (n : ℕ) (hn : 2 ≤ n) :
    lollipopFarEdgeFin n hn = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := by rfl

/-- `lollipopFarEdgeFin n hn` is never diagonal. -/
theorem lollipopFarEdgeFin_not_isDiag (n : ℕ) (hn : 2 ≤ n) :
    ¬ (lollipopFarEdgeFin n hn).IsDiag := by
  rw [lollipopFarEdgeFin_def, Sym2.mk_isDiag_iff, Fin.ext_iff]; dsimp; omega

@[simp] theorem map_finSumFinEquiv_lollipopFarEdge {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : 2 ≤ r + s) : Sym2.map finSumFinEquiv (lollipopFarEdge hr hs hn) =
      lollipopFarEdgeFin (r + s) hn := by
  rw [lollipopFarEdge_def, lollipopFarEdgeFin_def]; split_ifs with h2
  · simp only [Sym2.map_mk, Sym2.eq_iff, Fin.ext_iff, finSumFinEquiv_apply_right, Fin.val_natAdd]
    omega
  · simp only [Sym2.map_mk, Sym2.eq_iff, Fin.ext_iff, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]; omega

/-- `lollipopGraphIsoFin r s` maps `lollipopFarEdge` onto `lollipopFarEdgeFin (r + s) hn`. -/
theorem map_lollipopGraphIsoFin_lollipopFarEdge {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : 2 ≤ r + s) : Sym2.map (lollipopGraphIsoFin r s) (lollipopFarEdge hr hs hn) =
      lollipopFarEdgeFin (r + s) hn := by simp

/-- The last two vertices `r + s - 2` and `r + s - 1` are adjacent in `lollipopGraphFin r s`
whenever `2 ≤ r + s`. -/
theorem lollipopGraphFin_adj_farEdge {r s : ℕ} (hn : 2 ≤ r + s) :
    (lollipopGraphFin r s).Adj ⟨r + s - 2, by omega⟩ ⟨r + s - 1, by omega⟩ := by
  rw [lollipopGraphFin_adj_val]; rcases eq_or_ne s 0 with rfl | hs0
  · left; refine ⟨?_, by dsimp; omega, by dsimp; omega⟩; rw [ne_eq, Fin.ext_iff]; dsimp; omega
  · right; left; dsimp; omega

/-- `lollipopFarEdgeFin (r + s) hn` is an edge of `lollipopGraphFin r s` whenever `2 ≤ r + s`. -/
theorem lollipopFarEdgeFin_mem_edgeSet {r s : ℕ} (hn : 2 ≤ r + s) :
    lollipopFarEdgeFin (r + s) hn ∈ (lollipopGraphFin r s).edgeSet := by
  rw [lollipopFarEdgeFin_def, mem_edgeSet]; exact lollipopGraphFin_adj_farEdge hn

/-! ### 5. Small-Parameter Isomorphism Benchmarks and Path-Graph Separation -/

/-- For every `s : ℕ`, `lollipopGraph 1 s` is isomorphic to `pathGraph (1 + s)`. -/
def lollipopGraphOneIsoPath (s : ℕ) : lollipopGraph 1 s ≃g pathGraph (1 + s) :=
  (lollipopGraphIsoFin 1 s).trans ⟨.refl _, by
    simp only [Equiv.refl_apply, pathGraph_adj, lollipopGraphFin_adj_val]; omega⟩

/-- For every `s : ℕ`, `lollipopGraph 2 s` is isomorphic to `pathGraph (2 + s)`. -/
def lollipopGraphTwoIsoPath (s : ℕ) : lollipopGraph 2 s ≃g pathGraph (2 + s) :=
  (lollipopGraphIsoFin 2 s).trans ⟨.refl _, by
    simp only [Equiv.refl_apply, pathGraph_adj, lollipopGraphFin_adj_val, ne_eq, Fin.ext_iff]
    omega⟩

/-- Concrete isomorphism $L_{1, 1} \simeq K_2$ (`(⊤ : SimpleGraph (Fin 2))`). -/
def lollipopGraphOneOneIsoTop : lollipopGraph 1 1 ≃g (⊤ : SimpleGraph (Fin 2)) :=
  (lollipopGraphOneIsoPath 1).trans ⟨.refl _, by
    simp only [Equiv.refl_apply, top_adj, pathGraph_adj, ne_eq, Fin.ext_iff]; omega⟩

/-- Concrete isomorphism $L_{2, 1} \simeq P_3$ (`pathGraph 3`). -/
def lollipopGraphTwoOneIsoPathThree : lollipopGraph 2 1 ≃g pathGraph 3 :=
  lollipopGraphTwoIsoPath 1

/-- Concrete isomorphism $L_{2, 2} \simeq P_4$ (`pathGraph 4`). -/
def lollipopGraphTwoTwoIsoPathFour : lollipopGraph 2 2 ≃g pathGraph 4 :=
  lollipopGraphTwoIsoPath 2

/-- Whenever `3 ≤ r` and `1 ≤ s`, `lollipopGraph r s` has a vertex of degree `r ≥ 3` and therefore
cannot be isomorphic to `pathGraph (r + s)`. -/
theorem not_nonempty_iso_lollipopGraph_pathGraph_of_three_le {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s) :
    ¬ Nonempty (lollipopGraph r s ≃g pathGraph (r + s)) := by
  rintro ⟨e⟩
  let u : Fin r := ⟨r - 1, by omega⟩
  have hdegL : (lollipopGraph r s).degree (.inl u) = r :=
    degree_lollipopGraph_inl_of_eq (by dsimp [u]; omega) hs
  have hdegP : (pathGraph (r + s)).degree (e (.inl u)) ≤ 2 := by
    rw [← card_neighborFinset_eq_degree,
      show (pathGraph (r + s)).neighborFinset (e (.inl u)) =
        Finset.univ.filter (fun j ↦ (pathGraph (r + s)).Adj (e (.inl u)) j) by ext; simp,
      card_filter_pathGraph_adj]; split_ifs <;> omega
  have heq := e.degree_eq (.inl u); omega

end SimpleGraph
