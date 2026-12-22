module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.InformationTheory.Coding.TannerGraph
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Tanner Graphs, Left–Right Expansion, Stopping Sets, and the Sipser–Spielman Bound

This module develops bipartite Tanner graph infrastructure for binary parity-check matrices
$H \in \mathbb{F}_2^{C \times V}$, vertex and check expansion, unique-neighbor bounds, dangling
checks and bits, stopping sets, and the Sipser–Spielman minimum distance lower bound on canonical
`Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.InformationTheory.Coding.TannerGraph`) carriers.

## Main definitions

* `PaperLib.ExpanderCode.tannerGraph`: abbreviation for the canonical bipartite Tanner graph
  `InformationTheory.tannerGraph` of a binary parity-check matrix.
* `PaperLib.Matrix.varNeighbors`, `PaperLib.Matrix.checkNeighbors`,
  `PaperLib.Matrix.tannerNeighbors`, `PaperLib.Matrix.checkSetNeighbors`: single-node and subset
  neighborhood operators in the Tanner graph.
* `PaperLib.Matrix.IsBiregular`: `(dV, dC)`-biregularity of a binary parity-check matrix.
* `PaperLib.Matrix.IsLeftExpander`, `PaperLib.Matrix.IsRightExpander`,
  `PaperLib.Matrix.IsLeftRightExpander`: left, right, and two-sided vertex expansion predicates.
* `PaperLib.Matrix.IsDanglingCheck`, `PaperLib.Matrix.IsDanglingBit`,
  `PaperLib.Matrix.IsStoppingSet`: degree-1 neighbor predicates and stopping sets.

## Main results

* `PaperLib.Matrix.sum_card_varNeighbors_eq_sum_card_checkNeighbors` and
  `PaperLib.Matrix.IsBiregular.card_mul_eq_card_mul`: bipartite edge double-counting identities.
* `PaperLib.Matrix.card_unique_neighbors_ge_of_card_le`,
  `PaperLib.Matrix.exists_unique_neighbor_of_card_le`,
  `PaperLib.Matrix.exists_unique_neighbor_of_card_eq`,
  `PaperLib.Matrix.IsLeftExpander.exists_unique_neighbor`, and
  `PaperLib.Matrix.IsRightExpander.exists_unique_neighbor`: unique-neighbor lower bounds.
* `PaperLib.Matrix.isStoppingSet_support_of_mem_checkedBy`,
  `PaperLib.Matrix.IsLeftExpander.lt_card_of_isStoppingSet_of_card_le`,
  `PaperLib.Matrix.IsLeftExpander.lt_hammingMinDist_of_card_le`, and
  `PaperLib.Matrix.IsLeftExpander.lt_hammingMinDist_of_isBiregular`: Sipser–Spielman stopping-set
  and minimum Hamming distance lower bounds.

## References

* R. M. Tanner, *A recursive approach to low complexity codes*, IEEE Transactions on Information
  Theory **27** (1981), 533–547, `https://doi.org/10.1109/tit.1981.1056404`.
* M. Sipser and D. A. Spielman, *Expander codes*, IEEE Transactions on Information Theory **42**
  (1996), 1710–1722, `https://doi.org/10.1109/18.556667`.
* C. Di, D. Proietti, I. E. Telatar, T. J. Richardson, and R. L. Urbanke, *Finite-length analysis
  of low-density parity-check codes on the binary erasure channel*, IEEE Transactions on
  Information Theory **48** (2002), 1570–1579, `https://doi.org/10.1109/tit.2002.1003839`.
* Jefrin Sharmitha Prabhu, Abhinav Vaishya, Shobhit Bhatnagar, Aryaman Manish Kolhe, V. Lalitha,
  et al., *On the Efficacy of the Peeling Decoder for the Quantum Expander Code*,
  arXiv:2504.21845 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ExpanderCode

open Finset _root_.Matrix TauCeti

/-! ### 1. Tanner Graphs, Neighborhoods, and Bipartite Double Counting -/

section TannerGraph

variable {C V : Type*}

/-- The bipartite Tanner graph of a binary parity-check matrix `H : Matrix C V (ZMod 2)`,
delegating to the canonical `InformationTheory.tannerGraph`. -/
abbrev tannerGraph (H : Matrix C V (ZMod 2)) : SimpleGraph (V ⊕ C) :=
  _root_.InformationTheory.tannerGraph H

theorem tannerGraph_def (H : Matrix C V (ZMod 2)) :
    (tannerGraph H).Adj = fun x y ↦ match x, y with
      | Sum.inl v, Sum.inr c => H c v ≠ 0
      | Sum.inr c, Sum.inl v => H c v ≠ 0
      | _, _ => False := by
  funext x y; rcases x with v | c <;> rcases y with v' | c' <;> rfl

@[grind =] theorem tannerGraph_adj_inl_inr (H : Matrix C V (ZMod 2)) (v : V) (c : C) :
    (tannerGraph H).Adj (Sum.inl v) (Sum.inr c) ↔ H c v ≠ 0 :=
  _root_.InformationTheory.tannerGraph_adj_inl_inr H v c

@[grind =] theorem tannerGraph_adj_inr_inl (H : Matrix C V (ZMod 2)) (c : C) (v : V) :
    (tannerGraph H).Adj (Sum.inr c) (Sum.inl v) ↔ H c v ≠ 0 :=
  _root_.InformationTheory.tannerGraph_adj_inr_inl H c v

theorem tannerGraph_adj_inl_inl (H : Matrix C V (ZMod 2)) (v₁ v₂ : V) :
    ¬ (tannerGraph H).Adj (Sum.inl v₁) (Sum.inl v₂) :=
  _root_.InformationTheory.not_tannerGraph_adj_inl_inl H v₁ v₂

theorem tannerGraph_adj_inr_inr (H : Matrix C V (ZMod 2)) (c₁ c₂ : C) :
    ¬ (tannerGraph H).Adj (Sum.inr c₁) (Sum.inr c₂) :=
  _root_.InformationTheory.not_tannerGraph_adj_inr_inr H c₁ c₂

theorem tannerGraph_adj_iff (H : Matrix C V (ZMod 2)) (x y : V ⊕ C) :
    (tannerGraph H).Adj x y ↔ (∃ v c, x = Sum.inl v ∧ y = Sum.inr c ∧ H c v ≠ 0) ∨
      (∃ v c, x = Sum.inr c ∧ y = Sum.inl v ∧ H c v ≠ 0) := by
  rw [_root_.InformationTheory.tannerGraph_def]
  exact or_congr Iff.rfl ⟨fun ⟨c, v, h⟩ ↦ ⟨v, c, h⟩, fun ⟨v, c, h⟩ ↦ ⟨c, v, h⟩⟩

theorem isBipartiteWith_tannerGraph (H : Matrix C V (ZMod 2)) :
    (tannerGraph H).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  _root_.InformationTheory.tannerGraph_isBipartiteWith H

theorem isBipartite_tannerGraph (H : Matrix C V (ZMod 2)) : (tannerGraph H).IsBipartite :=
  _root_.InformationTheory.tannerGraph_isBipartite H

end TannerGraph

end PaperLib.ExpanderCode

namespace PaperLib.Matrix

open Finset _root_.Matrix TauCeti

section Neighborhoods

variable {C V : Type*}

/-- Check neighbors of variable `v : V` in `H`. -/
@[expose] def varNeighbors [Fintype C] (H : Matrix C V (ZMod 2)) (v : V) : Finset C :=
  Finset.univ.filter fun c ↦ H c v ≠ 0

theorem varNeighbors_def [Fintype C] (H : Matrix C V (ZMod 2)) (v : V) :
    varNeighbors H v = Finset.univ.filter fun c ↦ H c v ≠ 0 := rfl

@[simp, grind =] theorem mem_varNeighbors [Fintype C] {H : Matrix C V (ZMod 2)} {v : V} {c : C} :
    c ∈ varNeighbors H v ↔ H c v ≠ 0 := by simp [varNeighbors]

/-- Variable neighbors of check `c : C` in `H`. -/
@[expose] def checkNeighbors [Fintype V] (H : Matrix C V (ZMod 2)) (c : C) : Finset V :=
  Finset.univ.filter fun v ↦ H c v ≠ 0

theorem checkNeighbors_def [Fintype V] (H : Matrix C V (ZMod 2)) (c : C) :
    checkNeighbors H c = Finset.univ.filter fun v ↦ H c v ≠ 0 := rfl

@[simp, grind =] theorem mem_checkNeighbors [Fintype V] {H : Matrix C V (ZMod 2)} {c : C} {v : V} :
    v ∈ checkNeighbors H c ↔ H c v ≠ 0 := by simp [checkNeighbors]

/-- Check neighborhood `Γ(S)` of a variable subset `S : Finset V`. -/
@[expose] def tannerNeighbors [Fintype C] (H : Matrix C V (ZMod 2)) (S : Finset V) : Finset C :=
  Finset.univ.filter fun c ↦ 0 < (S.filter fun v ↦ H c v ≠ 0).card

theorem tannerNeighbors_def [Fintype C] (H : Matrix C V (ZMod 2)) (S : Finset V) :
    tannerNeighbors H S =
      Finset.univ.filter fun c ↦ 0 < (S.filter fun v ↦ H c v ≠ 0).card := rfl

@[simp, grind =] theorem mem_tannerNeighbors [Fintype C] {H : Matrix C V (ZMod 2)}
    {S : Finset V} {c : C} : c ∈ tannerNeighbors H S ↔ ∃ v ∈ S, H c v ≠ 0 := by
  simp only [tannerNeighbors, mem_filter, mem_univ, true_and, Finset.card_pos, Finset.Nonempty]

/-- Variable neighborhood `Γ(T)` of a check subset `T : Finset C`. -/
@[expose] def checkSetNeighbors [Fintype V] (H : Matrix C V (ZMod 2)) (T : Finset C) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < (T.filter fun c ↦ H c v ≠ 0).card

theorem checkSetNeighbors_def [Fintype V] (H : Matrix C V (ZMod 2)) (T : Finset C) :
    checkSetNeighbors H T =
      Finset.univ.filter fun v ↦ 0 < (T.filter fun c ↦ H c v ≠ 0).card := rfl

@[simp, grind =] theorem mem_checkSetNeighbors [Fintype V] {H : Matrix C V (ZMod 2)}
    {T : Finset C} {v : V} : v ∈ checkSetNeighbors H T ↔ ∃ c ∈ T, H c v ≠ 0 := by
  simp only [checkSetNeighbors, mem_filter, mem_univ, true_and, Finset.card_pos, Finset.Nonempty]

@[simp] theorem varNeighbors_transpose [Fintype V] (H : Matrix C V (ZMod 2)) (c : C) :
    varNeighbors Hᵀ c = checkNeighbors H c := by ext v; simp

@[simp] theorem checkNeighbors_transpose [Fintype C] (H : Matrix C V (ZMod 2)) (v : V) :
    checkNeighbors Hᵀ v = varNeighbors H v := by ext c; simp

@[simp] theorem tannerNeighbors_transpose [Fintype V] (H : Matrix C V (ZMod 2)) (T : Finset C) :
    tannerNeighbors Hᵀ T = checkSetNeighbors H T := by ext v; simp

@[simp] theorem checkSetNeighbors_transpose [Fintype C] (H : Matrix C V (ZMod 2)) (S : Finset V) :
    checkSetNeighbors Hᵀ S = tannerNeighbors H S := by ext c; simp

@[simp] theorem tannerNeighbors_empty [Fintype C] (H : Matrix C V (ZMod 2)) :
    tannerNeighbors H ∅ = ∅ := by ext c; simp

@[simp] theorem tannerNeighbors_singleton [Fintype C] (H : Matrix C V (ZMod 2)) (v : V) :
    tannerNeighbors H {v} = varNeighbors H v := by ext c; simp

theorem tannerNeighbors_union [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (S₁ S₂ : Finset V) :
    tannerNeighbors H (S₁ ∪ S₂) = tannerNeighbors H S₁ ∪ tannerNeighbors H S₂ := by
  ext c; simp only [mem_tannerNeighbors, mem_union]
  exact ⟨fun ⟨v, hv, h⟩ ↦ hv.elim (fun h1 ↦ .inl ⟨v, h1, h⟩) (fun h2 ↦ .inr ⟨v, h2, h⟩),
    fun h ↦ h.elim (fun ⟨v, h1, h2⟩ ↦ ⟨v, .inl h1, h2⟩) (fun ⟨v, h1, h2⟩ ↦ ⟨v, .inr h1, h2⟩)⟩

theorem tannerNeighbors_mono [Fintype C] (H : Matrix C V (ZMod 2)) {S₁ S₂ : Finset V}
    (h : S₁ ⊆ S₂) : tannerNeighbors H S₁ ⊆ tannerNeighbors H S₂ := fun _ hc ↦
  let ⟨v, hv, hcv⟩ := mem_tannerNeighbors.mp hc; mem_tannerNeighbors.mpr ⟨v, h hv, hcv⟩

theorem tannerNeighbors_eq_biUnion [Fintype C] [DecidableEq C] (H : Matrix C V (ZMod 2))
    (S : Finset V) : tannerNeighbors H S = S.biUnion (varNeighbors H) := by ext c; simp

@[simp] theorem checkSetNeighbors_empty [Fintype V] (H : Matrix C V (ZMod 2)) :
    checkSetNeighbors H ∅ = ∅ := by ext v; simp

@[simp] theorem checkSetNeighbors_singleton [Fintype V] (H : Matrix C V (ZMod 2)) (c : C) :
    checkSetNeighbors H {c} = checkNeighbors H c := by ext v; simp

theorem checkSetNeighbors_union [Fintype V] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (T₁ T₂ : Finset C) :
    checkSetNeighbors H (T₁ ∪ T₂) = checkSetNeighbors H T₁ ∪ checkSetNeighbors H T₂ := by
  simpa using tannerNeighbors_union Hᵀ T₁ T₂

theorem checkSetNeighbors_mono [Fintype V] (H : Matrix C V (ZMod 2)) {T₁ T₂ : Finset C}
    (h : T₁ ⊆ T₂) : checkSetNeighbors H T₁ ⊆ checkSetNeighbors H T₂ := by
  simpa using tannerNeighbors_mono Hᵀ h

theorem checkSetNeighbors_eq_biUnion [Fintype V] [DecidableEq V] (H : Matrix C V (ZMod 2))
    (T : Finset C) : checkSetNeighbors H T = T.biUnion (checkNeighbors H) := by
  rw [← tannerNeighbors_transpose, tannerNeighbors_eq_biUnion]; ext v; simp

theorem mem_tannerNeighbors_iff_nonempty_inter [Fintype C] [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {S : Finset V} {c : C} :
    c ∈ tannerNeighbors H S ↔ (checkNeighbors H c ∩ S).Nonempty := by
  simp only [mem_tannerNeighbors, Finset.Nonempty, mem_inter, mem_checkNeighbors]
  exact exists_congr fun _ ↦ and_comm

theorem card_tannerNeighbors_le_sum [Fintype C] (H : Matrix C V (ZMod 2)) (S : Finset V) :
    (tannerNeighbors H S).card ≤ ∑ v ∈ S, (varNeighbors H v).card := by
  classical
  rw [tannerNeighbors_eq_biUnion]; exact Finset.card_biUnion_le

theorem card_tannerNeighbors_le_mul [Fintype C] (H : Matrix C V (ZMod 2)) (S : Finset V)
    {dV : ℕ} (hd : ∀ v ∈ S, (varNeighbors H v).card ≤ dV) :
    (tannerNeighbors H S).card ≤ dV * S.card :=
  (card_tannerNeighbors_le_sum H S).trans
    ((Finset.sum_le_sum hd).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))

theorem card_checkSetNeighbors_le_sum [Fintype V] (H : Matrix C V (ZMod 2)) (T : Finset C) :
    (checkSetNeighbors H T).card ≤ ∑ c ∈ T, (checkNeighbors H c).card := by
  simpa using card_tannerNeighbors_le_sum Hᵀ T

theorem card_checkSetNeighbors_le_mul [Fintype V] (H : Matrix C V (ZMod 2)) (T : Finset C)
    {dC : ℕ} (hd : ∀ c ∈ T, (checkNeighbors H c).card ≤ dC) :
    (checkSetNeighbors H T).card ≤ dC * T.card := by
  simpa using card_tannerNeighbors_le_mul Hᵀ T hd

end Neighborhoods

end PaperLib.Matrix

namespace PaperLib.ExpanderCode

open Finset _root_.Matrix
open PaperLib.Matrix

variable {C V : Type*}

theorem neighborFinset_inl_tannerGraph [Fintype V] [Fintype C]
    (H : Matrix C V (ZMod 2)) (v : V) : (tannerGraph H).neighborFinset (Sum.inl v) =
      (varNeighbors H v).map Function.Embedding.inr := by ext x; cases x <;> simp

theorem neighborFinset_inr_tannerGraph [Fintype V] [Fintype C]
    (H : Matrix C V (ZMod 2)) (c : C) : (tannerGraph H).neighborFinset (Sum.inr c) =
      (checkNeighbors H c).map Function.Embedding.inl := by ext x; cases x <;> simp

@[simp] theorem degree_inl_tannerGraph [Fintype V] [Fintype C] (H : Matrix C V (ZMod 2))
    (v : V) : (tannerGraph H).degree (Sum.inl v) = (varNeighbors H v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_inl_tannerGraph, Finset.card_map]

@[simp] theorem degree_inr_tannerGraph [Fintype V] [Fintype C] (H : Matrix C V (ZMod 2))
    (c : C) : (tannerGraph H).degree (Sum.inr c) = (checkNeighbors H c).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_inr_tannerGraph, Finset.card_map]

end PaperLib.ExpanderCode

namespace PaperLib.Matrix

open Finset _root_.Matrix TauCeti

section Neighborhoods

variable {C V : Type*}

theorem sum_card_varNeighbors_inter_eq_sum_card_checkNeighbors_inter
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (S : Finset V) (T : Finset C) :
    ∑ v ∈ S, (varNeighbors H v ∩ T).card = ∑ c ∈ T, (checkNeighbors H c ∩ S).card := by
  have h1 (v : V) : varNeighbors H v ∩ T = T.filter (fun c ↦ H c v ≠ 0) := by
    ext c; simp [and_comm]
  have h2 (c : C) : checkNeighbors H c ∩ S = S.filter (fun v ↦ H c v ≠ 0) := by
    ext v; simp [and_comm]
  simp_rw [h1, h2]
  exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v c ↦ H c v ≠ 0)

theorem sum_card_varNeighbors_eq_sum_card_checkNeighbors [Fintype V] [Fintype C]
    (H : Matrix C V (ZMod 2)) :
    ∑ v : V, (varNeighbors H v).card = ∑ c : C, (checkNeighbors H c).card := by
  classical
  simpa using sum_card_varNeighbors_inter_eq_sum_card_checkNeighbors_inter H univ univ

theorem sum_card_varNeighbors_subset_eq [Fintype V] [Fintype C] [DecidableEq V]
    (H : Matrix C V (ZMod 2)) (S : Finset V) : ∑ v ∈ S, (varNeighbors H v).card =
      ∑ c ∈ tannerNeighbors H S, (checkNeighbors H c ∩ S).card := by
  classical
  have hsub : ∀ v ∈ S, (varNeighbors H v ∩ tannerNeighbors H S).card = (varNeighbors H v).card :=
    fun v hv ↦ congrArg Finset.card (Finset.inter_eq_left.mpr fun _ hc ↦
      mem_tannerNeighbors.mpr ⟨v, hv, mem_varNeighbors.mp hc⟩)
  rw [← Finset.sum_congr rfl hsub]
  exact sum_card_varNeighbors_inter_eq_sum_card_checkNeighbors_inter H S (tannerNeighbors H S)

theorem sum_card_checkNeighbors_subset_eq [Fintype V] [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (T : Finset C) : ∑ c ∈ T, (checkNeighbors H c).card =
      ∑ v ∈ checkSetNeighbors H T, (varNeighbors H v ∩ T).card := by
  classical
  simpa using sum_card_varNeighbors_subset_eq Hᵀ T

end Neighborhoods

/-! ### 2. Biregularity, Left/Right Expansion, and the Unique-Neighbor Lemma -/

section Expansion

variable {C V : Type*} [Fintype V] [Fintype C]

/-- `H` is **`(dV, dC)`-biregular** if every variable has `dV` neighbors and every check has
`dC`. -/
@[expose] def IsBiregular (H : Matrix C V (ZMod 2)) (dV dC : ℕ) : Prop :=
  (∀ v : V, (varNeighbors H v).card = dV) ∧ (∀ c : C, (checkNeighbors H c).card = dC)

theorem isBiregular_def (H : Matrix C V (ZMod 2)) (dV dC : ℕ) :
    IsBiregular H dV dC =
      ((∀ v : V, (varNeighbors H v).card = dV) ∧
        (∀ c : C, (checkNeighbors H c).card = dC)) := rfl

@[grind =] theorem isBiregular_iff {H : Matrix C V (ZMod 2)} {dV dC : ℕ} :
    IsBiregular H dV dC ↔
      (∀ v : V, (varNeighbors H v).card = dV) ∧ (∀ c : C, (checkNeighbors H c).card = dC) :=
  Iff.rfl

theorem IsBiregular.card_varNeighbors {H : Matrix C V (ZMod 2)} {dV dC : ℕ}
    (h : IsBiregular H dV dC) (v : V) : (varNeighbors H v).card = dV := h.1 v

theorem IsBiregular.card_checkNeighbors {H : Matrix C V (ZMod 2)} {dV dC : ℕ}
    (h : IsBiregular H dV dC) (c : C) : (checkNeighbors H c).card = dC := h.2 c

theorem isBiregular_transpose_iff {H : Matrix C V (ZMod 2)} {dV dC : ℕ} :
    IsBiregular Hᵀ dC dV ↔ IsBiregular H dV dC := by simp [IsBiregular, and_comm]

theorem IsBiregular.card_mul_eq_card_mul {H : Matrix C V (ZMod 2)} {dV dC : ℕ}
    (h : IsBiregular H dV dC) : dV * Fintype.card V = dC * Fintype.card C := by
  have hsum := sum_card_varNeighbors_eq_sum_card_checkNeighbors H
  simp_rw [h.1, h.2, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  simpa [mul_comm] using hsum

/-- `H` is a **`(γV, δV)`-left expander** with respect to `dV`. -/
@[expose] def IsLeftExpander (H : Matrix C V (ZMod 2)) (dV : ℕ) (γV δV : ℝ) : Prop :=
  0 < γV ∧ 0 < δV ∧ ∀ S : Finset V, (S.card : ℝ) ≤ γV * Fintype.card V →
    (1 - δV) * (dV : ℝ) * S.card ≤ (tannerNeighbors H S).card

theorem isLeftExpander_def (H : Matrix C V (ZMod 2)) (dV : ℕ) (γV δV : ℝ) :
    IsLeftExpander H dV γV δV = (0 < γV ∧ 0 < δV ∧ ∀ S : Finset V,
      (S.card : ℝ) ≤ γV * Fintype.card V →
        (1 - δV) * (dV : ℝ) * S.card ≤ (tannerNeighbors H S).card) := rfl

@[grind =] theorem isLeftExpander_iff {H : Matrix C V (ZMod 2)} {dV : ℕ} {γV δV : ℝ} :
    IsLeftExpander H dV γV δV ↔ 0 < γV ∧ 0 < δV ∧ ∀ S : Finset V,
      (S.card : ℝ) ≤ γV * Fintype.card V →
        (1 - δV) * (dV : ℝ) * S.card ≤ (tannerNeighbors H S).card := Iff.rfl

theorem IsLeftExpander.card_tannerNeighbors_ge {H : Matrix C V (ZMod 2)} {dV : ℕ} {γV δV : ℝ}
    (h : IsLeftExpander H dV γV δV) {S : Finset V} (hS : (S.card : ℝ) ≤ γV * Fintype.card V) :
    (1 - δV) * (dV : ℝ) * S.card ≤ (tannerNeighbors H S).card := h.2.2 S hS

theorem IsLeftExpander.mono_gamma {H : Matrix C V (ZMod 2)} {dV : ℕ} {γ₁ γ₂ δV : ℝ}
    (h : IsLeftExpander H dV γ₂ δV) (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) :
    IsLeftExpander H dV γ₁ δV :=
  ⟨hγ₁, h.2.1, fun S hS ↦ h.2.2 S (hS.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)))⟩

theorem IsLeftExpander.mono_delta {H : Matrix C V (ZMod 2)} {dV : ℕ} {γV δ₁ δ₂ : ℝ}
    (h : IsLeftExpander H dV γV δ₁) (hle : δ₁ ≤ δ₂) : IsLeftExpander H dV γV δ₂ :=
  ⟨h.1, h.2.1.trans_le hle, fun S hS ↦ le_trans (by gcongr) (h.2.2 S hS)⟩

/-- `H` is a **`(γC, δC)`-right expander** with respect to `dC`. -/
@[expose] def IsRightExpander (H : Matrix C V (ZMod 2)) (dC : ℕ) (γC δC : ℝ) : Prop :=
  0 < γC ∧ 0 < δC ∧ ∀ T : Finset C, (T.card : ℝ) ≤ γC * Fintype.card C →
    (1 - δC) * (dC : ℝ) * T.card ≤ (checkSetNeighbors H T).card

theorem isRightExpander_def (H : Matrix C V (ZMod 2)) (dC : ℕ) (γC δC : ℝ) :
    IsRightExpander H dC γC δC = (0 < γC ∧ 0 < δC ∧ ∀ T : Finset C,
      (T.card : ℝ) ≤ γC * Fintype.card C →
        (1 - δC) * (dC : ℝ) * T.card ≤ (checkSetNeighbors H T).card) := rfl

@[grind =] theorem isRightExpander_iff {H : Matrix C V (ZMod 2)} {dC : ℕ} {γC δC : ℝ} :
    IsRightExpander H dC γC δC ↔ 0 < γC ∧ 0 < δC ∧ ∀ T : Finset C,
      (T.card : ℝ) ≤ γC * Fintype.card C →
        (1 - δC) * (dC : ℝ) * T.card ≤ (checkSetNeighbors H T).card := Iff.rfl

theorem isRightExpander_iff_isLeftExpander_transpose {H : Matrix C V (ZMod 2)} {dC : ℕ}
    {γC δC : ℝ} : IsRightExpander H dC γC δC ↔ IsLeftExpander Hᵀ dC γC δC := by
  simp [IsRightExpander, IsLeftExpander]

/-- `H` is a **`(γV, δV, γC, δC)`-left–right expander**. -/
@[expose] def IsLeftRightExpander (H : Matrix C V (ZMod 2)) (dV dC : ℕ) (γV δV γC δC : ℝ) : Prop :=
  IsLeftExpander H dV γV δV ∧ IsRightExpander H dC γC δC

theorem isLeftRightExpander_def (H : Matrix C V (ZMod 2)) (dV dC : ℕ) (γV δV γC δC : ℝ) :
    IsLeftRightExpander H dV dC γV δV γC δC =
      (IsLeftExpander H dV γV δV ∧ IsRightExpander H dC γC δC) := rfl

@[grind =] theorem isLeftRightExpander_iff {H : Matrix C V (ZMod 2)} {dV dC : ℕ}
    {γV δV γC δC : ℝ} :
    IsLeftRightExpander H dV dC γV δV γC δC ↔
      IsLeftExpander H dV γV δV ∧ IsRightExpander H dC γC δC := Iff.rfl

theorem IsLeftRightExpander.left {H : Matrix C V (ZMod 2)} {dV dC : ℕ} {γV δV γC δC : ℝ}
    (h : IsLeftRightExpander H dV dC γV δV γC δC) : IsLeftExpander H dV γV δV := h.1

theorem IsLeftRightExpander.right {H : Matrix C V (ZMod 2)} {dV dC : ℕ} {γV δV γC δC : ℝ}
    (h : IsLeftRightExpander H dV dC γV δV γC δC) : IsRightExpander H dC γC δC := h.2

theorem isLeftRightExpander_transpose_iff {H : Matrix C V (ZMod 2)} {dV dC : ℕ}
    {γV δV γC δC : ℝ} :
    IsLeftRightExpander Hᵀ dC dV γC δC γV δV ↔ IsLeftRightExpander H dV dC γV δV γC δC := by
  simp [IsLeftRightExpander, IsLeftExpander, IsRightExpander, and_comm]

theorem card_unique_neighbors_ge_of_card_le [DecidableEq V] {H : Matrix C V (ZMod 2)}
    {S : Finset V} {dV : ℕ} {δV : ℝ} (hdeg : ∀ v ∈ S, (varNeighbors H v).card ≤ dV)
    (hexp : (1 - δV) * (dV : ℝ) * S.card ≤ (tannerNeighbors H S).card) :
    (1 - 2 * δV) * (dV : ℝ) * S.card ≤
      (((tannerNeighbors H S).filter fun c ↦ (checkNeighbors H c ∩ S).card = 1).card : ℝ) := by
  classical
  let U := (tannerNeighbors H S).filter fun c ↦ (checkNeighbors H c ∩ S).card = 1
  let M := (tannerNeighbors H S).filter fun c ↦ (checkNeighbors H c ∩ S).card ≠ 1
  have hpart : tannerNeighbors H S = U ∪ M := by
    ext c; simp only [U, M, mem_union, mem_filter]; tauto
  have hdisj : Disjoint U M := Finset.disjoint_left.mpr fun c hcU hcM ↦
    (mem_filter.mp hcM).2 (mem_filter.mp hcU).2
  have hcard_part : (tannerNeighbors H S).card = U.card + M.card :=
    hpart ▸ Finset.card_union_of_disjoint hdisj
  have hge2 : ∀ c ∈ M, 2 ≤ (checkNeighbors H c ∩ S).card := fun c hc ↦ by
    have hpos := Finset.card_pos.mpr
      (mem_tannerNeighbors_iff_nonempty_inter.mp (mem_filter.mp hc).1)
    have hne1 := (mem_filter.mp hc).2; omega
  have hsum_eq : ∑ v ∈ S, (varNeighbors H v).card =
      ∑ c ∈ U, (checkNeighbors H c ∩ S).card + ∑ c ∈ M, (checkNeighbors H c ∩ S).card := by
    rw [sum_card_varNeighbors_subset_eq, hpart, Finset.sum_union hdisj]
  have hsumU : ∑ c ∈ U, (checkNeighbors H c ∩ S).card = U.card := by
    rw [Finset.sum_congr rfl fun c hc ↦ (mem_filter.mp hc).2,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hsumM : 2 * M.card ≤ ∑ c ∈ M, (checkNeighbors H c ∩ S).card :=
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm] : 2 * M.card = ∑ _c ∈ M, 2).trans_le
      (Finset.sum_le_sum hge2)
  have hsumS : ∑ v ∈ S, (varNeighbors H v).card ≤ dV * S.card :=
    (Finset.sum_le_sum hdeg).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hreal : (2 : ℝ) * ((tannerNeighbors H S).card : ℝ) ≤
      (U.card : ℝ) + (dV : ℝ) * (S.card : ℝ) := by
    exact_mod_cast (by omega : 2 * (tannerNeighbors H S).card ≤ U.card + dV * S.card)
  change (1 - 2 * δV) * (dV : ℝ) * S.card ≤ (U.card : ℝ); linarith

theorem exists_unique_neighbor_of_card_le [DecidableEq V] {H : Matrix C V (ZMod 2)}
    {S : Finset V} {dV : ℕ} {δV : ℝ} (hdeg : ∀ v ∈ S, (varNeighbors H v).card ≤ dV)
    (hdV : 0 < dV) (hS : S.Nonempty) (hδV : δV < 1 / 2)
    (hexp : (1 - δV) * (dV : ℝ) * S.card ≤ (tannerNeighbors H S).card) :
    ∃ c ∈ tannerNeighbors H S, (checkNeighbors H c ∩ S).card = 1 := by
  have hpos : (0 : ℝ) < ((tannerNeighbors H S).filter
      fun c ↦ (checkNeighbors H c ∩ S).card = 1).card :=
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (Nat.cast_pos.mpr hdV))
      (Nat.cast_pos.mpr hS.card_pos)) (card_unique_neighbors_ge_of_card_le hdeg hexp)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨c, (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩

theorem exists_unique_neighbor_of_card_eq [DecidableEq V] {H : Matrix C V (ZMod 2)}
    {S : Finset V} {dV : ℕ} {δV : ℝ} (hdeg : ∀ v ∈ S, (varNeighbors H v).card = dV)
    (hdV : 0 < dV) (hS : S.Nonempty) (hδV : δV < 1 / 2)
    (hexp : (1 - δV) * (dV : ℝ) * S.card ≤ (tannerNeighbors H S).card) :
    ∃ c ∈ tannerNeighbors H S, (checkNeighbors H c ∩ S).card = 1 :=
  exists_unique_neighbor_of_card_le (fun v hv ↦ (hdeg v hv).le) hdV hS hδV hexp

theorem IsLeftExpander.exists_unique_neighbor [DecidableEq V] {H : Matrix C V (ZMod 2)}
    {S : Finset V} {dV : ℕ} {γV δV : ℝ} (hexp : IsLeftExpander H dV γV δV)
    (hdeg : ∀ v ∈ S, (varNeighbors H v).card ≤ dV) (hdV : 0 < dV) (hS : S.Nonempty)
    (hδV : δV < 1 / 2) (hsize : (S.card : ℝ) ≤ γV * Fintype.card V) :
    ∃ c ∈ tannerNeighbors H S, (checkNeighbors H c ∩ S).card = 1 :=
  exists_unique_neighbor_of_card_le hdeg hdV hS hδV (hexp.card_tannerNeighbors_ge hsize)

theorem IsRightExpander.exists_unique_neighbor [DecidableEq C] {H : Matrix C V (ZMod 2)}
    {T : Finset C} {dC : ℕ} {γC δC : ℝ} (hexp : IsRightExpander H dC γC δC)
    (hdeg : ∀ c ∈ T, (checkNeighbors H c).card ≤ dC) (hdC : 0 < dC) (hT : T.Nonempty)
    (hδC : δC < 1 / 2) (hsize : (T.card : ℝ) ≤ γC * Fintype.card C) :
    ∃ v ∈ checkSetNeighbors H T, (varNeighbors H v ∩ T).card = 1 := by
  simpa using (isRightExpander_iff_isLeftExpander_transpose.mp hexp).exists_unique_neighbor
    (S := T) (fun c hc ↦ by simpa using hdeg c hc) hdC hT hδC hsize

end Expansion

/-! ### 3. Stopping Sets, Dangling Checks and Bits, and the Sipser–Spielman Bound -/

section StoppingSets

variable {C V : Type*}

/-- Check `c : C` is a **dangling check** for `S : Finset V` if
`(checkNeighbors H c ∩ S).card = 1`. -/
@[expose] def IsDanglingCheck [Fintype V] [DecidableEq V] (H : Matrix C V (ZMod 2))
    (S : Finset V) (c : C) : Prop := (checkNeighbors H c ∩ S).card = 1

theorem isDanglingCheck_def [Fintype V] [DecidableEq V] (H : Matrix C V (ZMod 2))
    (S : Finset V) (c : C) : IsDanglingCheck H S c = ((checkNeighbors H c ∩ S).card = 1) := rfl

@[simp, grind =] theorem isDanglingCheck_iff [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {S : Finset V} {c : C} :
    IsDanglingCheck H S c ↔ (checkNeighbors H c ∩ S).card = 1 := Iff.rfl

/-- Variable `v : V` is a **dangling bit** for `T : Finset C` if
`(varNeighbors H v ∩ T).card = 1`. -/
@[expose] def IsDanglingBit [Fintype C] [DecidableEq C] (H : Matrix C V (ZMod 2))
    (T : Finset C) (v : V) : Prop := (varNeighbors H v ∩ T).card = 1

theorem isDanglingBit_def [Fintype C] [DecidableEq C] (H : Matrix C V (ZMod 2))
    (T : Finset C) (v : V) : IsDanglingBit H T v = ((varNeighbors H v ∩ T).card = 1) := rfl

@[simp, grind =] theorem isDanglingBit_iff [Fintype C] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {T : Finset C} {v : V} :
    IsDanglingBit H T v ↔ (varNeighbors H v ∩ T).card = 1 := Iff.rfl

theorem isDanglingBit_iff_isDanglingCheck_transpose [Fintype C] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {T : Finset C} {v : V} :
    IsDanglingBit H T v ↔ IsDanglingCheck Hᵀ T v := by simp [IsDanglingBit, IsDanglingCheck]

/-- `S : Finset V` is a **stopping set** for `H` if no check has a unique neighbor in `S`. -/
@[expose] def IsStoppingSet [Fintype V] [DecidableEq V] (H : Matrix C V (ZMod 2))
    (S : Finset V) : Prop :=
  ∀ c : C, (checkNeighbors H c ∩ S).card ≠ 1

theorem isStoppingSet_def [Fintype V] [DecidableEq V] (H : Matrix C V (ZMod 2)) (S : Finset V) :
    IsStoppingSet H S = ∀ c : C, (checkNeighbors H c ∩ S).card ≠ 1 := rfl

@[grind =] theorem isStoppingSet_iff [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {S : Finset V} :
    IsStoppingSet H S ↔ ∀ c : C, (checkNeighbors H c ∩ S).card ≠ 1 := Iff.rfl

theorem isStoppingSet_iff_not_exists_danglingCheck [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {S : Finset V} :
    IsStoppingSet H S ↔ ¬ ∃ c : C, IsDanglingCheck H S c := by
  simp [IsStoppingSet, IsDanglingCheck]

theorem mem_checkedBy_iff_even_card_inter [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {x : V → ZMod 2} :
    x ∈ H.checkedBy ↔
      ∀ c : C, Even (checkNeighbors H c ∩ Finset.univ.filter fun v ↦ x v ≠ 0).card := by
  have heq (c : C) : (checkNeighbors H c ∩ Finset.univ.filter fun v ↦ x v ≠ 0).card =
      (Finset.univ.filter fun v ↦ H.row c v ≠ 0 ∧ x v ≠ 0).card := by
    congr 1; ext v
    rw [Finset.mem_inter, mem_checkNeighbors, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, _root_.Matrix.row_apply]
  simp_rw [heq, _root_.Matrix.mem_checkedBy_iff, funext_iff]
  refine forall_congr' fun c ↦ ?_
  change H.row c ⬝ᵥ x = 0 ↔ _
  rw [dotProduct_eq_card_support_inter, ZMod.natCast_eq_zero_iff_even]

theorem isStoppingSet_support_of_mem_checkedBy [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {x : V → ZMod 2} (hx : x ∈ H.checkedBy) :
    IsStoppingSet H (Finset.univ.filter fun v ↦ x v ≠ 0) := fun c h1 ↦
  (by decide : ¬ Even 1) (h1 ▸ mem_checkedBy_iff_even_card_inter.mp hx c)

/-- **Sipser–Spielman stopping-set lower bound**. -/
theorem IsLeftExpander.lt_card_of_isStoppingSet_of_card_le [Fintype V] [Fintype C] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {dV : ℕ} {γV δV : ℝ} (hexp : IsLeftExpander H dV γV δV)
    (hdeg : ∀ v : V, (varNeighbors H v).card ≤ dV) (hdV : 0 < dV) (hδV : δV < 1 / 2)
    {S : Finset V} (hS : S.Nonempty) (hstop : IsStoppingSet H S) :
    γV * Fintype.card V < S.card := by
  by_contra hle; rw [not_lt] at hle
  obtain ⟨c, -, hc1⟩ := hexp.exists_unique_neighbor (fun v _ ↦ hdeg v) hdV hS hδV hle
  exact hstop c hc1

/-- **Sipser–Spielman minimum distance lower bound** under bounded variable degrees `≤ dV`. -/
theorem IsLeftExpander.lt_hammingMinDist_of_card_le [Fintype V] [Fintype C]
    {H : Matrix C V (ZMod 2)} {dV : ℕ} {γV δV : ℝ} (hexp : IsLeftExpander H dV γV δV)
    (hdeg : ∀ v : V, (varNeighbors H v).card ≤ dV) (hdV : 0 < dV) (hδV : δV < 1 / 2)
    (hne : H.checkedBy ≠ ⊥) :
    γV * Fintype.card V < (H.checkedBy : Set (V → ZMod 2)).hammingMinDist := by
  classical
  have hE : H.checkedBy.toAddSubgroup ≠ ⊥ := fun h ↦
    hne (Submodule.ext fun x ↦ by simpa using congrArg (x ∈ ·) h)
  obtain ⟨x, hx, hx0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hE
  let S : Finset V := Finset.univ.filter fun v ↦ x v ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hEmpty; rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    exact hx0 (funext fun v ↦ by simpa [S] using (show v ∉ S by simp [hEmpty]))
  have hcard : S.card = hammingNorm x := rfl
  have hset : (H.checkedBy.toAddSubgroup : Set (V → ZMod 2)) =
      (H.checkedBy : Set (V → ZMod 2)) := rfl
  rw [hset] at hwt; rw [← hwt, ← hcard]
  exact hexp.lt_card_of_isStoppingSet_of_card_le hdeg hdV hδV hS_ne
    (isStoppingSet_support_of_mem_checkedBy hx)

/-- **Sipser–Spielman distance bound for `(dV, dC)`-biregular Tanner graphs**. -/
theorem IsLeftExpander.lt_hammingMinDist_of_isBiregular [Fintype V] [Fintype C]
    {H : Matrix C V (ZMod 2)} {dV dC : ℕ} {γV δV : ℝ}
    (hbireg : IsBiregular H dV dC) (hexp : IsLeftExpander H dV γV δV)
    (hdV : 0 < dV) (hδV : δV < 1 / 2) (hne : H.checkedBy ≠ ⊥) :
    γV * Fintype.card V < (H.checkedBy : Set (V → ZMod 2)).hammingMinDist :=
  hexp.lt_hammingMinDist_of_card_le (fun v ↦ (hbireg.card_varNeighbors v).le) hdV hδV hne

end StoppingSets

end PaperLib.Matrix
