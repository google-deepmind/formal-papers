/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S7Part3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Parallel
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Given
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S12
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.OArcCircuit
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S81
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S7b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CircleMove
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Bridge
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Bridge
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Crosscap

/-!
Part 4 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S7`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S7Part3`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w
variable {α : Type u} {β : Type v}

/-- Cyclic rotation of a list in order on `F` preserves `GM12.IsListedInOrderOn`. -/
theorem isListedInOrderOn_rotate
    {S : Type w} [TopologicalSpace S] {F : Set S} {L₁ L₂ : List S}
    (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length)
    (hOrder : GM12.IsListedInOrderOn F (L₁ ++ L₂)) :
    GM12.IsListedInOrderOn F (L₂ ++ L₁) := by
  rcases hOrder with ⟨φ, t, ht_mono, ht_lt, ht_eq⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  let t' : ℕ → ℝ := fun i =>
    if i < L₂.length then t (i + L₁.length)
    else if i < L₂.length + L₁.length then t (i - L₂.length) + 2 * Real.pi
    else t L₁.length + 2 * Real.pi + i
  have ht'0 : t' 0 = t L₁.length := by
    simp only [t', h₂, ↓reduceIte, Nat.zero_add]
  have ht0_lt_n₁ : t 0 < t L₁.length := ht_mono h₁
  refine ⟨φ, t', ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi1 : i < L₂.length
    · by_cases hj1 : j < L₂.length
      · simp only [t', hi1, hj1, ↓reduceIte]
        exact ht_mono (by omega)
      · by_cases hj2 : j < L₂.length + L₁.length
        · simp only [t', hi1, hj1, hj2, ↓reduceIte]
          have hlt := ht_lt (i + L₁.length) (by simp; omega)
          have hle : t 0 ≤ t (j - L₂.length) := ht_mono.monotone (Nat.zero_le _)
          linarith
        · simp only [t', hi1, hj1, hj2, ↓reduceIte]
          have hlt := ht_lt (i + L₁.length) (by simp; omega)
          have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith
    · by_cases hi2 : i < L₂.length + L₁.length
      · have hj1 : ¬ j < L₂.length := by omega
        by_cases hj2 : j < L₂.length + L₁.length
        · simp only [t', hi1, hi2, hj1, hj2, ↓reduceIte]
          have hlt : t (i - L₂.length) < t (j - L₂.length) := ht_mono (by omega)
          linarith
        · simp only [t', hi1, hi2, hj1, hj2, ↓reduceIte]
          have hlt : t (i - L₂.length) < t L₁.length := ht_mono (by omega)
          have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith
      · have hj1 : ¬ j < L₂.length := by omega
        have hj2 : ¬ j < L₂.length + L₁.length := by omega
        simp only [t', hi1, hi2, hj1, hj2, ↓reduceIte]
        have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        linarith
  · intro i hi
    rw [List.length_append] at hi
    rw [ht'0]
    by_cases hi1 : i < L₂.length
    · simp only [t', hi1, ↓reduceIte]
      have hlt := ht_lt (i + L₁.length) (by simp; omega)
      linarith
    · simp only [t', hi1, hi, ↓reduceIte]
      have hlt : t (i - L₂.length) < t L₁.length := ht_mono (by omega)
      linarith
  · intro i hi
    have hi_len : i < L₂.length + L₁.length := by simpa using hi
    by_cases hi1 : i < L₂.length
    · simp only [t', hi1, ↓reduceIte]
      have h := ht_eq (i + L₁.length) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at h
      rw [List.getElem_append_left hi1]
      simpa using h
    · simp only [t', hi1, hi_len, ↓reduceIte]
      have h := ht_eq (i - L₂.length) (by simp; omega)
      rw [List.getElem_append_left (by omega)] at h
      rw [List.getElem_append_right (by omega)]
      have hexp : Circle.exp (t (i - L₂.length) + 2 * Real.pi) = Circle.exp (t (i - L₂.length)) :=
          by
        rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
      simpa [hexp] using h

/-- If `H₁ ≤ H'` and `T'` is the tangle in `H'` induced by a tangle `T₁` of order `θ₁ ≥ 2` in `H₁`,
then any `T₁`-free subset `Y ⊆ V(H₁)` is also `T'`-free in `H'`. -/
theorem isFreeSet_inducedTangle_of_isFreeSet
    {S : Type w} [TopologicalSpace S]
    {H₁ H' : Drawing S} {θ₁ : ℕ}
    {T₁ T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {Y : Set S}
    (hSub : H₁.IsSubdrawing H')
    (hT₁ : IsTangle H₁.toHypergraph θ₁ T₁)
    (hInd : T' = GM10.inducedTangle H'.toHypergraph H₁.toHypergraph T₁ θ₁)
    (hθ₁ : 2 ≤ θ₁)
    (hFree : IsFreeSet H₁.toHypergraph T₁ θ₁ Y) :
    IsFreeSet H'.toHypergraph T' θ₁ Y := by
  have hSubHyp : H₁.toHypergraph ≤ H'.toHypergraph := by
    refine ⟨hSub.1, hSub.2, fun e he₁ => ?_⟩
    ext v
    change (e ∈ H'.E ∧ v ∈ H'.V ∧ v ∈ closure e) ↔ (e ∈ H₁.E ∧ v ∈ H₁.V ∧ v ∈ closure e)
    constructor
    · rintro ⟨_, hv', hve⟩
      have hv_in : v ∈ closure e ∩ H'.V := ⟨hve, hv'⟩
      rw [← hSub.closure_inter_V he₁] at hv_in
      exact ⟨he₁, hv_in.2, hve⟩
    · rintro ⟨_, hv₁, hve⟩
      exact ⟨hSub.2 he₁, hSub.1 hv₁, hve⟩
  refine ⟨hFree.1.trans hSub.1, hFree.2.1, fun A B hAB hY_sub => ?_⟩
  rw [hInd] at hAB
  rcases hAB with ⟨hsep, hord, ⟨C, D⟩, hCD, hCE⟩
  obtain ⟨hsep₁, hle₁⟩ := isSeparation_inter_subhypergraph hSubHyp hsep
  have hmem₁ : (A ∩ H₁.toHypergraph, B ∩ H₁.toHypergraph) ∈ T₁ :=
    GM10.theorem_2_9_proof hT₁ hCD hsep₁ (lt_of_le_of_lt hle₁ hord)
      (Or.inr (Or.inr ⟨hθ₁, subset_of_eq hCE.symm⟩))
  have hY_sub₁ : Y ⊆ (A ∩ H₁.toHypergraph).vertexSet := fun y hy => ⟨hY_sub hy, hFree.1 hy⟩
  exact (hFree.2.2 hmem₁ hY_sub₁).trans hle₁

/-- An `H₁_G`-path `P₀` in `G` that is vertex-disjoint from each `P_sub j` is also a path with the
same ends over `H₁_G ∪ ⋃ j, P_sub j`. -/
theorem isHPathWithEnds_subgraphUnion_of_disjoint
    {G H₁_G P₀ : Graph α β} {u v : α} {ι : Type*} {P_sub : ι → Graph α β}
    (hH₁_le : H₁_G ≤ G)
    (hSub_le_mem : ∀ Q ∈ range P_sub, Q ≤ G)
    (hP₀ : IsHPathWithEnds G H₁_G P₀ u v)
    (hDisj : ∀ j : ι, Disjoint V(P₀) V(P_sub j)) :
    IsHPathWithEnds G (subgraphUnion G H₁_G (subgraphSUnion G (range P_sub))) P₀ u v := by
  have hSub_le : subgraphSUnion G (range P_sub) ≤ G := subgraphSUnion_le hSub_le_mem
  refine ⟨subgraphUnion_le hH₁_le hSub_le, hP₀.2.1, hP₀.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [vertexSet_subgraphUnion]
    exact Or.inl hP₀.2.2.2.1
  · rw [vertexSet_subgraphUnion]
    exact Or.inl hP₀.2.2.2.2.1
  · rw [vertexSet_subgraphUnion, inter_union_distrib_left, hP₀.2.2.2.2.2.1]
    have hEmp : V(P₀) ∩ V(subgraphSUnion G (range P_sub)) = ∅ := by
      rw [vertexSet_subgraphSUnion]
      ext x
      simp only [mem_inter_iff, mem_iUnion, mem_empty_iff_false, iff_false, not_and, not_exists]
      rintro hx _ ⟨j, rfl⟩ hxj
      exact Set.disjoint_left.mp (hDisj j) hx hxj
    rw [hEmp, union_empty]
  · rw [edgeSet_subgraphUnion hH₁_le hSub_le, disjoint_union_right]
    refine ⟨hP₀.2.2.2.2.2.2, ?_⟩
    rw [edgeSet_subgraphSUnion hSub_le_mem]
    refine Set.disjoint_left.mpr fun e he₀ heSub => ?_
    simp only [mem_iUnion] at heSub
    obtain ⟨_, ⟨j, rfl⟩, hej⟩ := heSub
    obtain ⟨u₁, w₁, hlink₀⟩ := exists_isLink_of_mem_edgeSet he₀
    obtain ⟨u₂, w₂, hlinkj⟩ := exists_isLink_of_mem_edgeSet hej
    have hlinkG₀ : G.IsLink e u₁ w₁ := hlink₀.mono hP₀.2.1.le
    have hlinkGj : G.IsLink e u₂ w₂ := hlinkj.mono (hSub_le_mem _ (mem_range_self j))
    rcases G.eq_or_eq_of_isLink_of_isLink hlinkG₀ hlinkGj with rfl | rfl
    · exact Set.disjoint_left.mp (hDisj j) hlink₀.left_mem hlinkj.left_mem
    · exact Set.disjoint_left.mp (hDisj j) hlink₀.left_mem hlinkj.right_mem

/-- Rotate the clockwise sequence of a doublecross transaction of cardinality `τ₂ ≥ 12` by 2 so
that the vertices `w_α : Fin (2 * τ₂) → α` start at `a_{τ₂ - 3}` as in the proof of `(7.11)`. -/
theorem exists_doublecross_rotated_seq
    {S : Type w} [TopologicalSpace S] {V₀ : Set S} {vMap : S → α} {Λ : Set S}
    {Ω : CyclicPerm α} {inv_v : α → S} {τ₂ : ℕ} (hτ₂ : 12 ≤ τ₂)
    (a_idx b_idx : Fin τ₂ → α)
    (hinv_v : ∀ x ∈ Ω.bar, inv_v x ∈ V₀ ∧ vMap (inv_v x) = x)
    (hNat : IsNaturalOrderFrom inv_v Ω (subBd Λ))
    (hcw : Ω.IsClockwiseSeq
      ((List.ofFn a_idx).reverse ++
        [b_idx ⟨1, by omega⟩, b_idx ⟨0, by omega⟩] ++
        List.ofFn (fun j : Fin (τ₂ - 4) => b_idx ⟨j.val + 2, by omega⟩) ++
        [b_idx ⟨τ₂ - 1, by omega⟩, b_idx ⟨τ₂ - 2, by omega⟩])) :
    ∃ w_α : Fin (2 * τ₂) → α,
      (List.ofFn (inv_v ∘ w_α)).Nodup ∧
      GM12.IsListedInOrderOn (subBd Λ) (List.ofFn (inv_v ∘ w_α)) ∧
      (∀ m : Fin (2 * τ₂), (∃ idx, w_α m = a_idx idx) ∨ (∃ idx, w_α m = b_idx idx)) ∧
      (∀ (m : Fin (2 * τ₂)) (_ : m.val < τ₂ - 2), w_α m = a_idx ⟨τ₂ - 3 - m.val, by omega⟩) ∧
      w_α ⟨τ₂ - 2, by omega⟩ = b_idx ⟨1, by omega⟩ ∧
      w_α ⟨τ₂ - 1, by omega⟩ = b_idx ⟨0, by omega⟩ ∧
      (∀ (m : Fin (2 * τ₂)) (_ : τ₂ ≤ m.val) (_ : m.val < 2 * τ₂ - 4),
        w_α m = b_idx ⟨m.val - τ₂ + 2, by omega⟩) ∧
      w_α ⟨2 * τ₂ - 4, by omega⟩ = b_idx ⟨τ₂ - 1, by omega⟩ ∧
      w_α ⟨2 * τ₂ - 3, by omega⟩ = b_idx ⟨τ₂ - 2, by omega⟩ ∧
      w_α ⟨2 * τ₂ - 2, by omega⟩ = a_idx ⟨τ₂ - 1, by omega⟩ ∧
      w_α ⟨2 * τ₂ - 1, by omega⟩ = a_idx ⟨τ₂ - 2, by omega⟩ := by
  let w_α : Fin (2 * τ₂) → α := fun m =>
    if hm1 : m.val < τ₂ - 2 then a_idx ⟨τ₂ - 3 - m.val, by omega⟩
    else if hm2 : m.val = τ₂ - 2 then b_idx ⟨1, by omega⟩
    else if hm3 : m.val = τ₂ - 1 then b_idx ⟨0, by omega⟩
    else if hm4 : m.val < 2 * τ₂ - 4 then b_idx ⟨m.val - τ₂ + 2, by omega⟩
    else if hm5 : m.val = 2 * τ₂ - 4 then b_idx ⟨τ₂ - 1, by omega⟩
    else if hm6 : m.val = 2 * τ₂ - 3 then b_idx ⟨τ₂ - 2, by omega⟩
    else if hm7 : m.val = 2 * τ₂ - 2 then a_idx ⟨τ₂ - 1, by omega⟩
    else a_idx ⟨τ₂ - 2, by omega⟩
  let L₁ : List α := [a_idx ⟨τ₂ - 1, by omega⟩, a_idx ⟨τ₂ - 2, by omega⟩]
  let L₂ : List α :=
    List.ofFn (fun j : Fin (τ₂ - 2) => a_idx ⟨τ₂ - 3 - j.val, by omega⟩) ++
      [b_idx ⟨1, by omega⟩, b_idx ⟨0, by omega⟩] ++
      List.ofFn (fun j : Fin (τ₂ - 4) => b_idx ⟨j.val + 2, by omega⟩) ++
      [b_idx ⟨τ₂ - 1, by omega⟩, b_idx ⟨τ₂ - 2, by omega⟩]
  have hrev_split : (List.ofFn a_idx).reverse =
      L₁ ++ List.ofFn (fun j : Fin (τ₂ - 2) => a_idx ⟨τ₂ - 3 - j.val, by omega⟩) := by
    apply List.ext_getElem (by simp [L₁]; omega)
    intro m hm1 hm2
    simp only [List.length_reverse, List.length_ofFn] at hm1
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    by_cases hm : m < 2
    · rw [List.getElem_append_left (by simp [L₁]; omega)]
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · simp [L₁]
      · simp only [L₁, List.getElem_cons_succ, List.getElem_cons_zero]
        exact congrArg a_idx (Fin.ext (by dsimp; omega))
    · rw [List.getElem_append_right (by simp [L₁]; omega)]
      simp only [L₁, List.length_cons, List.length_nil, List.getElem_ofFn]
      exact congrArg a_idx (Fin.ext (by dsimp; omega))
  have hcw_L₁₂ : Ω.IsClockwiseSeq (L₁ ++ L₂) := by
    have hEq : (List.ofFn a_idx).reverse ++
        [b_idx ⟨1, by omega⟩, b_idx ⟨0, by omega⟩] ++
        List.ofFn (fun j : Fin (τ₂ - 4) => b_idx ⟨j.val + 2, by omega⟩) ++
        [b_idx ⟨τ₂ - 1, by omega⟩, b_idx ⟨τ₂ - 2, by omega⟩] = L₁ ++ L₂ := by
      rw [hrev_split]
      simp only [L₂, List.append_assoc]
    rwa [← hEq]
  have hofFn_w_α : List.ofFn w_α = L₂ ++ L₁ := by
    apply List.ext_getElem (by simp [L₁, L₂]; omega)
    intro m hm1 hm2
    simp only [List.length_ofFn] at hm1
    simp only [List.getElem_ofFn, w_α]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · rw [List.getElem_append_left (by simp [L₂]; omega)]
      simp only [L₂]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_ofFn]
    · subst h2
      rw [List.getElem_append_left (by simp [L₂])]
      simp only [L₂]
      rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
        List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
    · subst h3
      rw [List.getElem_append_left (by simp [L₂]; omega)]
      simp only [L₂]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      have h_idx : τ₂ - 1 - (τ₂ - 2) = 1 := by omega
      simp [h_idx]
    · rw [List.getElem_append_left (by simp [L₂]; omega)]
      simp only [L₂]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil,
        List.getElem_ofFn]
      congr 1; ext; dsimp; omega
    · subst h5
      rw [List.getElem_append_left (by simp [L₂]; omega)]
      simp only [L₂]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      have h_idx : 2 * τ₂ - 4 - (τ₂ - 2 + (1 + 1) + (τ₂ - 4)) = 0 := by omega
      simp [h_idx]
    · subst h6
      rw [List.getElem_append_left (by simp [L₂]; omega)]
      simp only [L₂]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      have h_idx : 2 * τ₂ - 3 - (τ₂ - 2 + (1 + 1) + (τ₂ - 4)) = 1 := by omega
      simp [h_idx]
    · subst h7
      rw [List.getElem_append_right (by simp [L₂]; omega)]
      simp only [L₁, L₂, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      have h_idx : 2 * τ₂ - 2 - (τ₂ - 2 + (1 + 1) + (τ₂ - 4) + (1 + 1)) = 0 := by omega
      simp [h_idx]
    · have hm_eq : m = 2 * τ₂ - 1 := by omega
      subst hm_eq
      rw [List.getElem_append_right (by simp [L₂]; omega)]
      simp only [L₁, L₂, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      have h_idx : 2 * τ₂ - 1 - (τ₂ - 2 + (1 + 1) + (τ₂ - 4) + (1 + 1)) = 1 := by omega
      simp [h_idx]
  have hmap_w : List.ofFn (inv_v ∘ w_α) = (L₂ ++ L₁).map inv_v := by
    rw [← List.map_ofFn, hofFn_w_α]
  have hNodup_L₁₂ : ((L₁ ++ L₂).map inv_v).Nodup := by
    refine hcw_L₁₂.1.map_on ?_
    intro x hx y hy hxy
    rw [← (hinv_v x (hcw_L₁₂.2.1 x hx)).2, ← (hinv_v y (hcw_L₁₂.2.1 y hy)).2, hxy]
  have hOrder_L₁₂ : GM12.IsListedInOrderOn (subBd Λ) ((L₁ ++ L₂).map inv_v) :=
    isListedInOrderOn_of_isClockwiseSeq hNat hcw_L₁₂ (by simp [L₁, L₂]; omega)
  refine ⟨w_α, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap_w, List.map_append]
    rw [List.map_append] at hNodup_L₁₂
    exact hNodup_L₁₂.perm List.perm_append_comm
  · rw [hmap_w, List.map_append]
    rw [List.map_append] at hOrder_L₁₂
    exact isListedInOrderOn_rotate (by simp [L₁]) (by simp [L₂]) hOrder_L₁₂
  · intro m
    dsimp only [w_α]
    by_cases h1 : m.val < τ₂ - 2
    · rw [dite_eq_left h1]; exact Or.inl ⟨_, rfl⟩
    · rw [dite_eq_right h1]
      by_cases h2 : m.val = τ₂ - 2
      · rw [dite_eq_left h2]; exact Or.inr ⟨_, rfl⟩
      · rw [dite_eq_right h2]
        by_cases h3 : m.val = τ₂ - 1
        · rw [dite_eq_left h3]; exact Or.inr ⟨_, rfl⟩
        · rw [dite_eq_right h3]
          by_cases h4 : m.val < 2 * τ₂ - 4
          · rw [dite_eq_left h4]; exact Or.inr ⟨_, rfl⟩
          · rw [dite_eq_right h4]
            by_cases h5 : m.val = 2 * τ₂ - 4
            · rw [dite_eq_left h5]; exact Or.inr ⟨_, rfl⟩
            · rw [dite_eq_right h5]
              by_cases h6 : m.val = 2 * τ₂ - 3
              · rw [dite_eq_left h6]; exact Or.inr ⟨_, rfl⟩
              · rw [dite_eq_right h6]
                by_cases h7 : m.val = 2 * τ₂ - 2
                · rw [dite_eq_left h7]; exact Or.inl ⟨_, rfl⟩
                · rw [dite_eq_right h7]; exact Or.inl ⟨_, rfl⟩
  · intro m hm
    dsimp only [w_α]
    rw [dite_eq_left hm]
  · dsimp only [w_α]
    rw [dite_eq_right (by omega), dite_eq_left rfl]
  · dsimp only [w_α]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
  · intro m hm_ge hm_lt
    dsimp only [w_α]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left hm_lt]
  · dsimp only [w_α]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left rfl]
  · dsimp only [w_α]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
  · dsimp only [w_α]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left rfl]
  · dsimp only [w_α]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega)]

private theorem interSet_U_subset_of_isClosed {S : Type w} [TopologicalSpace S] [T1Space S]
    (H : Drawing S) {F : Set S} (hcl : IsClosed F) :
    (H.interSet F).U ⊆ F := by
  change (H.interSet F).V ∪ _ ⊆ F
  rw [interSet_V_of_isClosed H hcl]
  refine union_subset inter_subset_right ?_
  exact iUnion₂_subset fun e he => hcl.closure_subset_iff.mpr he.1.2

/-- Graph Minors XV, (7.11), page 143: use the established (3.4) in the transaction argument. -/
theorem theorem_7_11_proof : GM15Theorem711Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ' lam lam' π beta μ τ₂ k T_star T d r
    S₀ α₀_disc α₀_pt i D_i P X
    hFlat hMetric hμ2 hlam'4 hθ'_ge hθ'_even hτ₂_eq hlam_ge hbeta_ge hθ_ge
    hr_inj hr_eye hr_dist hTransP hPathsP hX_sub hEndsP hFreeX hCardτ₂ hDouble
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  obtain ⟨_, hd_refl, hd_le_θ, hd_symm, hd_tri, hd_inc⟩ :=
    gm11_theorem_9_1 H θ T d hS hConn hMetric
  rcases hDouble with ⟨A_f, B_f, _, p, _, P_idx, a_idx, b_idx, hP_inj, hP_range, hEnds_idx, hcw⟩
  have hp_eq : p = τ₂ := by
    rw [← hCardτ₂, ← hP_range, Set.ncard_range_of_injective hP_inj, Nat.card_fin]
  subst p
  have hτ₂_ge12 : 12 ≤ τ₂ := by omega
  obtain ⟨inv_v, hinv_v, hNat⟩ := D_i.soc_Λ_natural
  have hinv_mem_X : ∀ x ∈ D_i.soc_Λ.transactionEnds P,
      inv_v x ∈ X ∧ D_i.η_Λ.vMap (inv_v x) = x := by
    intro x hx
    have hx_img : x ∈ D_i.η_Λ.vMap '' X := hEndsP ▸ hx
    obtain ⟨y, hyX, hyx⟩ := hx_img
    rcases hx with ⟨P₀, hP₀, z, hPath⟩
    obtain ⟨hinv_mem, hinv_eq⟩ := hinv_v x hPath.2.2.1
    have hy_eq : inv_v x = y :=
      D_i.η_Λ.bijOn_v.injOn hinv_mem.1 (hX_sub hyX).1 (hinv_eq.trans hyx.symm)
    exact ⟨hy_eq ▸ hyX, hinv_eq⟩
  obtain ⟨w_α, hNodup_w, hOrder_w, hw_α_ab, hw_α_lt, hw_α_m2, hw_α_m1,
      hw_α_mid, hw_α_last4, hw_α_last3, hw_α_last2, hw_α_last1⟩ :=
    exists_doublecross_rotated_seq hτ₂_ge12 a_idx b_idx hinv_v hNat hcw
  let w : Fin (2 * τ₂) → S := inv_v ∘ w_α
  have hw_α_ends : ∀ m : Fin (2 * τ₂), w_α m ∈ D_i.soc_Λ.transactionEnds P := by
    intro m
    rcases hw_α_ab m with ⟨idx, hEq⟩ | ⟨idx, hEq⟩
    · rw [hEq]
      exact ⟨P_idx idx, hP_range ▸ mem_range_self idx, b_idx idx, (hEnds_idx idx).2.2⟩
    · rw [hEq]
      have hP_idx := (hEnds_idx idx).2.2
      exact ⟨P_idx idx, hP_range ▸ mem_range_self idx, a_idx idx,
        ⟨hP_idx.1.symm, hP_idx.2.1.symm, hP_idx.2.2.2, hP_idx.2.2.1⟩⟩
  have hw_mem : ∀ m : Fin (2 * τ₂), w m ∈ (clearedSubdrawing H D_i.Λ).V ∩ subBd D_i.Λ :=
    fun m => hX_sub (hinv_mem_X (w_α m) (hw_α_ends m)).1
  have hw_vMap : ∀ m : Fin (2 * τ₂), D_i.η_Λ.vMap (w m) = w_α m :=
    fun m => (hinv_mem_X (w_α m) (hw_α_ends m)).2
  -- Now set up the `2 * k_34` vertices `v_34` and `k_34 - 1` paths `P_sub` for (3.4) with `k_34 =
  -- τ₂ - 3`.
  let k_34 : ℕ := τ₂ - 3
  have hk_34_ge : 3 ≤ k_34 := by omega
  let f_34 : Fin (2 * k_34) → Fin (2 * τ₂) := fun j =>
    if hj1 : j.val < k_34 then ⟨j.val, by omega⟩
    else if hj2 : j.val < 2 * k_34 - 1 then ⟨j.val + 3, by omega⟩
    else ⟨2 * τ₂ - 4, by omega⟩
  have hf_34_mono : StrictMono f_34 := by
    intro j₁ j₂ hj
    change (f_34 j₁).val < (f_34 j₂).val
    dsimp only [f_34]
    split_ifs <;> dsimp <;> omega
  let v_34 : Fin (2 * k_34) → S := w ∘ f_34
  have hNodup_v34 : (List.ofFn v_34).Nodup := by
    rw [List.nodup_ofFn]
    exact (List.nodup_ofFn.mp hNodup_w).comp hf_34_mono.injective
  have hOrder_v34 : GM12.IsListedInOrderOn (subBd D_i.Λ) (List.ofFn v_34) :=
    isListedInOrderOn_of_strictMono (by omega) hf_34_mono hOrder_w
  have hv34_mem : ∀ j : Fin (2 * k_34), v_34 j ∈ (clearedSubdrawing H D_i.Λ).V ∩ subBd D_i.Λ :=
    fun j => hw_mem (f_34 j)
  have hv34_free : IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁
      (θ - 4 * (3 * beta + 3) - 2) (range v_34) := by
    refine hFreeX.subset D_i.isCleared.hasMetric.1.2.1 ?_
    rintro _ ⟨j, rfl⟩
    exact (hinv_mem_X (w_α (f_34 j)) (hw_α_ends (f_34 j))).1
  let P_sub : Fin (k_34 - 1) → Graph α β := fun j => P_idx ⟨τ₂ - 3 - j.val, by omega⟩
  have hP_sub_paths : ∀ j : Fin (k_34 - 1), ∃ i₁ i₂ : Fin (2 * k_34),
      i₁.val = j.val ∧ i₂.val = 2 * k_34 - 2 - j.val ∧
      IsHPathWithEnds G D_i.η_Λ.imageGraph (P_sub j)
        (D_i.η_Λ.vMap (v_34 i₁)) (D_i.η_Λ.vMap (v_34 i₂)) := by
    intro j
    let i₁ : Fin (2 * k_34) := ⟨j.val, by omega⟩
    let i₂ : Fin (2 * k_34) := ⟨2 * k_34 - 2 - j.val, by omega⟩
    refine ⟨i₁, i₂, rfl, rfl, ?_⟩
    change IsHPathWithEnds G D_i.η_Λ.imageGraph (P_sub j)
      (D_i.η_Λ.vMap (w (f_34 i₁))) (D_i.η_Λ.vMap (w (f_34 i₂)))
    rw [hw_vMap (f_34 i₁), hw_vMap (f_34 i₂)]
    have hf_i₁ : f_34 i₁ = ⟨j.val, by omega⟩ := by
      dsimp only [f_34, i₁]; rw [dite_eq_left (by omega)]
    have hf_i₂ : f_34 i₂ = ⟨2 * k_34 - 2 - j.val + 3, by omega⟩ := by
      dsimp only [f_34, i₂]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    have hi₁_eq : w_α (f_34 i₁) = a_idx ⟨τ₂ - 3 - j.val, by omega⟩ := by
      rw [hf_i₁, hw_α_lt ⟨j.val, by omega⟩ (by dsimp; omega)]
    have hi₂_eq : w_α (f_34 i₂) = b_idx ⟨τ₂ - 3 - j.val, by omega⟩ := by
      rw [hf_i₂, hw_α_mid ⟨2 * k_34 - 2 - j.val + 3, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      congr 1; ext; dsimp; omega
    rw [hi₁_eq, hi₂_eq]
    exact hPathsP (P_sub j) (hP_range ▸ mem_range_self _) _ _ (hEnds_idx _).2.2
  have hP_sub_disj : Pairwise (fun j₁ j₂ => Disjoint V(P_sub j₁) V(P_sub j₂)) := by
    intro j₁ j₂ hj
    rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
    refine hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _) (fun hEq => hj ?_)
    have hidx := congrArg Fin.val (hP_inj hEq)
    dsimp only at hidx
    ext; omega
  let i_k : Fin (2 * k_34) := ⟨k_34 - 1, by omega⟩
  let i_last : Fin (2 * k_34) := ⟨2 * k_34 - 1, by omega⟩
  have hEq_θ₁ : θ - 4 * (3 * beta + 3) - 2 = θ - (4 * (3 * beta + 3) + 2) := by omega
  have hSpan_Λ : IsSigmaSpan G (clearedSubdrawing H D_i.Λ) D_i.η_Λ θ_star
      (θ - 4 * (3 * beta + 3) - 2) T_star D_i.T₁ := hEq_θ₁ ▸ D_i.isRearranged.isSpan'
  have hM_Λ : HasTangleMetric (clearedSubdrawing H D_i.Λ)
      (θ - 4 * (3 * beta + 3) - 2) D_i.T₁ D_i.d₁ :=
    hEq_θ₁ ▸ D_i.isRearranged.isCompression.hasMetric'
  obtain ⟨H', η', T', d', r₁, r₂, hSpan', hM', hr₁_R, hr₂_R, hr₁_sub, hr₂_sub, _,
      hU_diff, hSub, hvMap, heMap, hImg, hInd, _, hOArc_r₁, hOArc_r₂, hCirc_r₁, hCirc_r₂,
      _, _, hOrd_r₁, hOrd_r₂, hdist_r₁r₂, _⟩ :=
    PaperLib.GraphMinor.GM15.theorem_3_4_drawn.{u, v, w} G (clearedSubdrawing H D_i.Λ) D_i.η_Λ
        θ_star (θ - 4 * (3 * beta + 3) - 2) k_34
      T_star D_i.T₁ D_i.d₁ D_i.Λ v_34 P_sub i_k i_last
      hSpan_Λ hM_Λ D_i.mem_R_cleared D_i.isZone.isOArc_bd D_i.isCircuit_bd
      hk_34_ge hNodup_v34 hOrder_v34 hv34_mem hv34_free hP_sub_paths hP_sub_disj rfl rfl
  rw [hEq_θ₁] at hSpan' hM' hInd
  -- Claim (1): `H', η', T'` is obtained from `H, η, T` by rearranging within `3 * beta + 3` of `r
  -- i`,
  -- and `d' r₁ r₂ ≥ θ'`.
  have hRearr' : IsRearrangedWithin G H H' η η' θ_star θ (3 * beta + 3) T_star T T' d d' (r i) :=
    isRearrangedWithin_of_cleared_extension D_i hSpan' hM' hU_diff hSub hvMap heMap hInd
      (by omega)
  have hdist_r₁r₂_θ' : θ' ≤ d' r₁ r₂ := by
    change 2 * (τ₂ - 3) - 6 ≤ d' r₁ r₂ at hdist_r₁r₂
    have h2 : 2 * (θ' / 2) = θ' := Nat.mul_div_cancel' (even_iff_two_dvd.mp hθ'_even)
    omega
  have hSub_le_mem : ∀ Q ∈ range P_sub, Q ≤ G := by
    rintro _ ⟨j, rfl⟩
    exact (hP_sub_paths j).choose_spec.choose_spec.2.2.2.1.le
  -- Claim (2): `r₁` and `r₂` are eyes of `G, H', η', θ₁, T'`.
  let θ₁ := θ - (4 * (3 * beta + 3) + 2)
  have hT₁_tangle : IsTangle (clearedSubdrawing H D_i.Λ).toHypergraph θ₁ D_i.T₁ := by
    change IsTangle _ (θ - (4 * (3 * beta + 3) + 2)) _
    rw [← hEq_θ₁]
    exact D_i.isCleared.hasMetric.1.2.1
  have hFreeX_θ₁ : IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁ θ₁ X := by
    change IsFreeSet _ _ (θ - (4 * (3 * beta + 3) + 2)) _
    rw [← hEq_θ₁]
    exact hFreeX
  have hFreeX_T' : IsFreeSet H'.toHypergraph T' θ₁ X :=
    isFreeSet_inducedTangle_of_isFreeSet hSub hT₁_tangle hInd (by omega) hFreeX_θ₁
  have hcl_bd_r₁ : IsClosed (subBd r₁) := isClosed_closure.inter isClosed_closure
  have hcl_bd_r₂ : IsClosed (subBd r₂) := isClosed_closure.inter isClosed_closure
  have hr₁_eye : IsDrawingEye G H' η' θ₁ T' r₁ := by
    let w₁ := w ⟨τ₂ - 4, by omega⟩
    let w₂ := w ⟨τ₂ - 3, by omega⟩
    let w₃ := w ⟨τ₂ - 2, by omega⟩
    let w₄ := w ⟨τ₂ - 1, by omega⟩
    let f_r₁ : Fin (2 * τ₂ - 3) → Fin (2 * τ₂) := fun j => ⟨j.val, by omega⟩
    have hf_r₁_mono : StrictMono f_r₁ := fun _ _ h => h
    have hList_r₁_eq :
        (List.ofFn fun j : Fin (k_34 - 1) => v_34 ⟨j.val, by omega⟩) ++
          [w₁, w₂, w₃, w₄] ++
          (List.ofFn fun j : Fin k_34 => v_34 ⟨k_34 + j.val, by omega⟩) =
        List.ofFn (w ∘ f_r₁) := by
      apply List.ext_getElem (by simp [k_34]; omega)
      intro m hm1 hm2
      simp only [List.length_ofFn] at hm2
      simp only [List.getElem_ofFn, Function.comp_apply, f_r₁]
      by_cases hm_left : m < k_34 - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_ofFn, v_34, Function.comp_apply, f_34]
        split_ifs <;> try omega
        rfl
      · by_cases hm_mid : m < k_34 - 1 + 4
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn]
          rcases (by omega : m - (k_34 - 1) = 0 ∨ m - (k_34 - 1) = 1 ∨
              m - (k_34 - 1) = 2 ∨ m - (k_34 - 1) = 3) with h0 | h1 | h2 | h3
          · simp only [h0, List.getElem_cons_zero, w₁]; congr 1; ext; dsimp; omega
          · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, w₂]
            congr 1; ext; dsimp; omega
          · simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero, w₃]
            congr 1; ext; dsimp; omega
          · simp only [h3, List.getElem_cons_succ, List.getElem_cons_zero, w₄]
            congr 1; ext; dsimp; omega
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil,
            List.getElem_ofFn, v_34, Function.comp_apply, f_34]
          split_ifs <;> try omega
          · congr 1; ext; dsimp; omega
          · congr 1; ext; dsimp; omega
    have hNodup_r₁ : ((List.ofFn fun j : Fin (k_34 - 1) => v_34 ⟨j.val, by omega⟩) ++
        [w₁, w₂, w₃, w₄] ++
        (List.ofFn fun j : Fin k_34 => v_34 ⟨k_34 + j.val, by omega⟩)).Nodup := by
      rw [hList_r₁_eq, List.nodup_ofFn]
      exact (List.nodup_ofFn.mp hNodup_w).comp hf_r₁_mono.injective
    have hOrder_r₁ : GM12.IsListedInOrderOn (subBd D_i.Λ)
        ((List.ofFn fun j : Fin (k_34 - 1) => v_34 ⟨j.val, by omega⟩) ++
          [w₁, w₂, w₃, w₄] ++
          (List.ofFn fun j : Fin k_34 => v_34 ⟨k_34 + j.val, by omega⟩)) := by
      rw [hList_r₁_eq]
      exact isListedInOrderOn_of_strictMono (by omega) hf_r₁_mono hOrder_w
    obtain ⟨hw₁_V, hw₂_V, hw₃_V, hw₄_V, hOcc_r₁⟩ :=
      hOrd_r₁ w₁ w₂ w₃ w₄ (hw_mem _) (hw_mem _) (hw_mem _) (hw_mem _) hNodup_r₁ hOrder_r₁
    have hNodup4_r₁ : [w₁, w₂, w₃, w₄].Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hNodup_r₁).1).2.1
    have hFree4_r₁ : IsFreeSet H'.toHypergraph T' θ₁ {w₁, w₂, w₃, w₄} := by
      refine hFreeX_T'.subset hM'.1.2.1 ?_
      rintro x (rfl | rfl | rfl | rfl) <;> exact (hinv_mem_X _ (hw_α_ends _)).1
    let P₁_r₁ := P_idx ⟨1, by omega⟩
    let P₂_r₁ := P_idx ⟨0, by omega⟩
    have hDisj_P₁₂_r₁ : Disjoint V(P₁_r₁) V(P₂_r₁) := by
      rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
      exact hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _)
        (fun hEq => by have := congrArg Fin.val (hP_inj hEq); dsimp at this; omega)
    have hP₁_r₁_H' : IsHPathWithEnds G η'.imageGraph P₁_r₁ (η'.vMap w₁) (η'.vMap w₃) := by
      rw [hImg, hvMap w₁ (hw_mem _).1, hvMap w₃ (hw_mem _).1, hw_vMap, hw_vMap]
      refine isHPathWithEnds_subgraphUnion_of_disjoint D_i.η_Λ.imageGraph_le hSub_le_mem ?_ ?_
      · have hw₁_eq : w_α ⟨τ₂ - 4, by omega⟩ = a_idx ⟨1, by omega⟩ := by
          rw [hw_α_lt ⟨τ₂ - 4, by omega⟩ (by dsimp; omega)]
          congr 1; ext; dsimp; omega
        rw [hw₁_eq, hw_α_m2]
        exact hPathsP P₁_r₁ (hP_range ▸ mem_range_self _) _ _ (hEnds_idx ⟨1, by omega⟩).2.2
      · intro j
        rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
        exact hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _)
          (fun hEq => by have := congrArg Fin.val (hP_inj hEq); dsimp at this; omega)
    have hP₂_r₁_H' : IsHPathWithEnds G η'.imageGraph P₂_r₁ (η'.vMap w₂) (η'.vMap w₄) := by
      rw [hImg, hvMap w₂ (hw_mem _).1, hvMap w₄ (hw_mem _).1, hw_vMap, hw_vMap]
      refine isHPathWithEnds_subgraphUnion_of_disjoint D_i.η_Λ.imageGraph_le hSub_le_mem ?_ ?_
      · have hw₂_eq : w_α ⟨τ₂ - 3, by omega⟩ = a_idx ⟨0, by omega⟩ := by
          rw [hw_α_lt ⟨τ₂ - 3, by omega⟩ (by dsimp; omega)]
          congr 1; ext; dsimp; omega
        rw [hw₂_eq, hw_α_m1]
        exact hPathsP P₂_r₁ (hP_range ▸ mem_range_self _) _ _ (hEnds_idx ⟨0, by omega⟩).2.2
      · intro j
        rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
        exact hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _)
          (fun hEq => by have := congrArg Fin.val (hP_inj hEq); dsimp at this; omega)
    exact ⟨hr₁_R, H'.interSet (subBd r₁), w₁, w₂, w₃, w₄, P₁_r₁, P₂_r₁,
      hCirc_r₁, H'.span_isSubdrawing _ _,
      GM11.eq_of_oArc_subset (GM11.IsCircuit.isOArc_U hCirc_r₁) hOArc_r₁
        (interSet_U_subset_of_isClosed H' hcl_bd_r₁),
      hw₁_V, hw₂_V, hw₃_V, hw₄_V, hNodup4_r₁, hOcc_r₁, hFree4_r₁,
      hDisj_P₁₂_r₁, hP₁_r₁_H', hP₂_r₁_H'⟩
  have hr₂_eye : IsDrawingEye G H' η' θ₁ T' r₂ := by
    let u₁ := w ⟨2 * τ₂ - 4, by omega⟩
    let u₂ := w ⟨2 * τ₂ - 3, by omega⟩
    let u₃ := w ⟨2 * τ₂ - 2, by omega⟩
    let u₄ := w ⟨2 * τ₂ - 1, by omega⟩
    let f_r₂ : Fin (2 * k_34 + 3) → Fin (2 * τ₂) := fun j =>
      if hj1 : j.val < k_34 then ⟨j.val, by omega⟩
      else ⟨j.val + 3, by omega⟩
    have hf_r₂_mono : StrictMono f_r₂ := by
      intro j₁ j₂ hj
      change (f_r₂ j₁).val < (f_r₂ j₂).val
      dsimp only [f_r₂]
      split_ifs <;> dsimp <;> omega
    have hList_r₂_eq :
        (List.ofFn fun j : Fin (2 * k_34 - 1) => v_34 ⟨j.val, by omega⟩) ++
          [u₁, u₂, u₃, u₄] =
        List.ofFn (w ∘ f_r₂) := by
      apply List.ext_getElem (by simp [k_34]; omega)
      intro m hm1 hm2
      simp only [List.length_ofFn] at hm2
      simp only [List.getElem_ofFn, Function.comp_apply, f_r₂]
      by_cases hm_left : m < 2 * k_34 - 1
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_ofFn, v_34, Function.comp_apply, f_34]
        split_ifs <;> try omega
        all_goals rfl
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn]
        rcases (by omega : m - (2 * k_34 - 1) = 0 ∨ m - (2 * k_34 - 1) = 1 ∨
            m - (2 * k_34 - 1) = 2 ∨ m - (2 * k_34 - 1) = 3) with h0 | h1 | h2 | h3
        · simp only [h0, List.getElem_cons_zero, u₁]
          rw [dite_eq_right (by omega)]
          exact congrArg w (Fin.ext (by dsimp; omega))
        · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, u₂]
          rw [dite_eq_right (by omega)]
          exact congrArg w (Fin.ext (by dsimp; omega))
        · simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero, u₃]
          rw [dite_eq_right (by omega)]
          exact congrArg w (Fin.ext (by dsimp; omega))
        · simp only [h3, List.getElem_cons_succ, List.getElem_cons_zero, u₄]
          rw [dite_eq_right (by omega)]
          exact congrArg w (Fin.ext (by dsimp; omega))
    have hNodup_r₂ : ((List.ofFn fun j : Fin (2 * k_34 - 1) => v_34 ⟨j.val, by omega⟩) ++
        [u₁, u₂, u₃, u₄]).Nodup := by
      rw [hList_r₂_eq, List.nodup_ofFn]
      exact (List.nodup_ofFn.mp hNodup_w).comp hf_r₂_mono.injective
    have hOrder_r₂ : GM12.IsListedInOrderOn (subBd D_i.Λ)
        ((List.ofFn fun j : Fin (2 * k_34 - 1) => v_34 ⟨j.val, by omega⟩) ++
          [u₁, u₂, u₃, u₄]) := by
      rw [hList_r₂_eq]
      exact isListedInOrderOn_of_strictMono (by omega) hf_r₂_mono hOrder_w
    obtain ⟨hu₁_V, hu₂_V, hu₃_V, hu₄_V, hOcc_r₂⟩ :=
      hOrd_r₂ u₁ u₂ u₃ u₄ (hw_mem _) (hw_mem _) (hw_mem _) (hw_mem _) hNodup_r₂ hOrder_r₂
    have hNodup4_r₂ : [u₁, u₂, u₃, u₄].Nodup := (List.nodup_append.mp hNodup_r₂).2.1
    have hFree4_r₂ : IsFreeSet H'.toHypergraph T' θ₁ {u₁, u₂, u₃, u₄} := by
      refine hFreeX_T'.subset hM'.1.2.1 ?_
      rintro x (rfl | rfl | rfl | rfl) <;> exact (hinv_mem_X _ (hw_α_ends _)).1
    let P₁_r₂ := P_idx ⟨τ₂ - 1, by omega⟩
    let P₂_r₂ := P_idx ⟨τ₂ - 2, by omega⟩
    have hDisj_P₁₂_r₂ : Disjoint V(P₁_r₂) V(P₂_r₂) := by
      rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
      exact hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _)
        (fun hEq => by have := congrArg Fin.val (hP_inj hEq); dsimp at this; omega)
    have hP₁_r₂_H' : IsHPathWithEnds G η'.imageGraph P₁_r₂ (η'.vMap u₁) (η'.vMap u₃) := by
      rw [hImg, hvMap u₁ (hw_mem _).1, hvMap u₃ (hw_mem _).1, hw_vMap, hw_vMap]
      refine isHPathWithEnds_subgraphUnion_of_disjoint D_i.η_Λ.imageGraph_le hSub_le_mem ?_ ?_
      · rw [hw_α_last4, hw_α_last2]
        have hP_end := (hEnds_idx ⟨τ₂ - 1, by omega⟩).2.2
        exact hPathsP P₁_r₂ (hP_range ▸ mem_range_self _) _ _
          ⟨hP_end.1.symm, hP_end.2.1.symm, hP_end.2.2.2, hP_end.2.2.1⟩
      · intro j
        rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
        exact hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _)
          (fun hEq => by have := congrArg Fin.val (hP_inj hEq); dsimp at this; omega)
    have hP₂_r₂_H' : IsHPathWithEnds G η'.imageGraph P₂_r₂ (η'.vMap u₂) (η'.vMap u₄) := by
      rw [hImg, hvMap u₂ (hw_mem _).1, hvMap u₄ (hw_mem _).1, hw_vMap, hw_vMap]
      refine isHPathWithEnds_subgraphUnion_of_disjoint D_i.η_Λ.imageGraph_le hSub_le_mem ?_ ?_
      · rw [hw_α_last3, hw_α_last1]
        have hP_end := (hEnds_idx ⟨τ₂ - 2, by omega⟩).2.2
        exact hPathsP P₂_r₂ (hP_range ▸ mem_range_self _) _ _
          ⟨hP_end.1.symm, hP_end.2.1.symm, hP_end.2.2.2, hP_end.2.2.1⟩
      · intro j
        rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
        exact hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _)
          (fun hEq => by have := congrArg Fin.val (hP_inj hEq); dsimp at this; omega)
    exact ⟨hr₂_R, H'.interSet (subBd r₂), u₁, u₂, u₃, u₄, P₁_r₂, P₂_r₂,
      hCirc_r₂, H'.span_isSubdrawing _ _,
      GM11.eq_of_oArc_subset (GM11.IsCircuit.isOArc_U hCirc_r₂) hOArc_r₂
        (interSet_U_subset_of_isClosed H' hcl_bd_r₂),
      hu₁_V, hu₂_V, hu₃_V, hu₄_V, hNodup4_r₂, hOcc_r₂, hFree4_r₂,
      hDisj_P₁₂_r₂, hP₁_r₂_H', hP₂_r₂_H'⟩
  -- Claims (3) and (4): for `j ≠ i`, `r j` is an eye of `G, H', η', θ₁, T'`.
  have hFlat_beta : IsFlatSpan G H η θ_star θ (3 * beta + 3) μ T_star T := by
    have hTrunc_eq : GM10.truncation T θ = T := by
      ext ⟨A, B⟩
      exact ⟨fun h => h.1, fun h => ⟨h, hFlat.isSpan.isControlling.isTangle_H.order_lt h⟩⟩
    have hord := hFlat.order_ge
    have h := theorem_5_1_proof G H η θ_star θ θ lam (3 * beta + 3) μ μ T_star T
      hFlat (by omega) le_rfl (by omega) le_rfl (by omega) (fun _ => by omega) (by omega)
    rwa [hTrunc_eq] at h
  have hSub_cleared : (clearedSubdrawing H D_i.Λ).IsSubdrawing H :=
    clearedSubdrawing_isSubdrawing H D_i.Λ
  have hImg_sub_V : V(D_i.η_Λ.imageGraph) ⊆ V(η.imageGraph) := by
    rw [← D_i.η_Λ.bijOn_v.image_eq, ← η.bijOn_v.image_eq]
    rintro _ ⟨x, hx₁, rfl⟩
    exact ⟨x, hSub_cleared.1 hx₁, (D_i.vMap_eq x hx₁).symm⟩
  have hImg_sub_E : E(D_i.η_Λ.imageGraph) ⊆ E(η.imageGraph) := by
    rw [← D_i.η_Λ.bijOn_e.image_eq, ← η.bijOn_e.image_eq]
    rintro _ ⟨e, he₁, rfl⟩
    exact ⟨e, hSub_cleared.2 he₁, (D_i.eMap_eq e he₁).symm⟩
  have hE_ne : H.E.Nonempty := edges_nonempty_of_tangle hS hMetric.1 (by omega)
  have hr_other_eye : ∀ j : Fin k, j ≠ i → IsDrawingEye G H' η' θ₁ T' (r j) := by
    intro j hj_ne
    have hd_ij : d (r i) (r j) = θ := hr_dist i j hj_ne.symm
    rcases hr_eye j with ⟨hrj_R, C, a, b, c, d_v, P₁, P₂, hC_circ, hC_sub, hC_U,
      haC, hbC, hcC, hdvC, hnodup4, hord4, hFree4, hdisj_P₁₂, hP₁, hP₂⟩
    have hrj_A : r j ∈ H.A := Or.inr hrj_R
    have hri_A : r i ∈ H.A := Or.inr (hr_eye i).1
    have hC_vert_dist : ∀ v ∈ C.V, θ - 1 ≤ d (r i) {v} := by
      intro v hvC
      have hv_bd : v ∈ subBd (r j) := hC_U ▸ C.V_subset_U hvC
      have hvA : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hC_sub.1 hvC, rfl⟩)
      have hd_v_rj : d {v} (r j) ≤ 1 := hd_inc.1 hE_ne v (hC_sub.1 hvC) (r j) hrj_R hv_bd.1
      have htri := hd_tri (r i) hri_A {v} hvA (r j) hrj_A
      omega
    have hrj_R' : r j ∈ H'.R :=
      region_mem_R_of_mem_A hS hrj_R (hRearr'.atom_mem (r j) hrj_A (by omega))
    have hCV_H₁ : ∀ v ∈ C.V, v ∈ (clearedSubdrawing H D_i.Λ).V ∧ D_i.η_Λ.vMap v = η.vMap v := by
      intro v hvC
      have hd_v := hC_vert_dist v hvC
      exact D_i.isRearranged.vMap_eq v (hC_sub.1 hvC) (by omega)
    have hCE_H₁ : ∀ e ∈ C.E, e ∈ (clearedSubdrawing H D_i.Λ).E ∧ D_i.η_Λ.eMap e = η.eMap e := by
      intro e heC
      have ⟨v, hve, hvC⟩ : ∃ v, v ∈ closure e ∧ v ∈ C.V := by
        rcases C.edge_cond e heC with ⟨u, w, _, hcap, _⟩ | ⟨u, hcap, _⟩ <;>
          exact ⟨u, by rw [← mem_inter_iff, hcap]; simp⟩
      have hvA : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hC_sub.1 hvC, rfl⟩)
      have heA : e ∈ H.A := Or.inl (Or.inr (hC_sub.2 heC))
      have hd_v := hC_vert_dist v hvC
      have hd_v_e : d {v} e ≤ 2 := hd_inc.2 v (hC_sub.1 hvC) e (hC_sub.2 heC) hve
      have htri := hd_tri (r i) hri_A e heA {v} hvA
      have hsym := hd_symm {v} hvA e heA
      exact D_i.isRearranged.eMap_eq e (hC_sub.2 heC) (by omega)
    have hC_sub_H' : C.IsSubdrawing H' :=
      ⟨fun v hv => hSub.1 (hCV_H₁ v hv).1, fun e he => hSub.2 (hCE_H₁ e he).1⟩
    have hcard4 : ({a, b, c, d_v} : Set S).ncard ≤ 4 := by
      have h1 := ncard_insert_le a ({b, c, d_v} : Set S)
      have h2 := ncard_insert_le b ({c, d_v} : Set S)
      have h3 := ncard_insert_le c ({d_v} : Set S)
      have h4' : ({d_v} : Set S).ncard = 1 := ncard_singleton d_v
      omega
    have hFree4_H₁ : IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁ θ₁ {a, b, c, d_v} :=
        by
      refine theorem_4_7_proof H (clearedSubdrawing H D_i.Λ)
        θ (3 * beta + 3) T D_i.T₁ d D_i.d₁ (r i) {a, b, c, d_v}
        hS hConn hMetric hri_A (by omega) hFree4 ?_
        D_i.isCleared.hasMetric.1.1 D_i.isRearranged.atom_mem D_i.isRearranged.isCompression
      intro v hv
      have hvC : v ∈ C.V := by rcases hv with rfl | rfl | rfl | rfl <;> assumption
      have hd_v := hC_vert_dist v hvC
      omega
    have hFree4_H' : IsFreeSet H'.toHypergraph T' θ₁ {a, b, c, d_v} :=
      isFreeSet_inducedTangle_of_isFreeSet hSub hT₁_tangle hInd (by omega) hFree4_H₁
    have h_ne_v34 : ∀ u ∈ C.V, ∀ idx : Fin (2 * k_34),
        D_i.η_Λ.vMap u ≠ D_i.η_Λ.vMap (v_34 idx) := by
      intro u huC idx hEq
      have huv : u = v_34 idx :=
        D_i.η_Λ.bijOn_v.injOn (hCV_H₁ u huC).1 (hv34_mem idx).1 hEq
      have hd1 := hC_vert_dist u huC
      have hd2 := D_i.isZone.dist_le {v_34 idx}
        (Or.inl (Or.inl ⟨v_34 idx, hSub_cleared.1 (hv34_mem idx).1, rfl⟩))
        (by rw [singleton_subset_iff]; exact (hv34_mem idx).2.1)
      rw [huv] at hd1
      omega
    have hPath_to_H' : ∀ {P₀ : Graph α β} {u₀ w₀ : S},
        u₀ ∈ C.V → w₀ ∈ C.V →
        IsHPathWithEnds G η.imageGraph P₀ (η.vMap u₀) (η.vMap w₀) →
        IsHPathWithEnds G η'.imageGraph P₀ (η'.vMap u₀) (η'.vMap w₀) := by
      intro P₀ u₀ w₀ hu₀C hw₀C hP₀
      have hu₀_eq : η'.vMap u₀ = D_i.η_Λ.vMap u₀ := hvMap u₀ (hCV_H₁ u₀ hu₀C).1
      have hw₀_eq : η'.vMap w₀ = D_i.η_Λ.vMap w₀ := hvMap w₀ (hCV_H₁ w₀ hw₀C).1
      have hu₀_Λ : D_i.η_Λ.vMap u₀ = η.vMap u₀ := (hCV_H₁ u₀ hu₀C).2
      have hw₀_Λ : D_i.η_Λ.vMap w₀ = η.vMap w₀ := (hCV_H₁ w₀ hw₀C).2
      have hP₀_H₁ : IsHPathWithEnds G D_i.η_Λ.imageGraph P₀
          (D_i.η_Λ.vMap u₀) (D_i.η_Λ.vMap w₀) := by
        refine ⟨D_i.η_Λ.imageGraph_le, hu₀_Λ.symm ▸ hw₀_Λ.symm ▸ hP₀.2.1,
          by rw [hu₀_Λ, hw₀_Λ]; exact hP₀.2.2.1,
          D_i.η_Λ.bijOn_v.mapsTo (hCV_H₁ u₀ hu₀C).1,
          D_i.η_Λ.bijOn_v.mapsTo (hCV_H₁ w₀ hw₀C).1, ?_, ?_⟩
        · apply subset_antisymm
          · intro x ⟨hxP, hx₁⟩
            have hx_pair : x ∈ ({η.vMap u₀, η.vMap w₀} : Set α) :=
              hP₀.2.2.2.2.2.1 ▸ ⟨hxP, hImg_sub_V hx₁⟩
            rwa [← hu₀_Λ, ← hw₀_Λ] at hx_pair
          · rintro x (rfl | rfl)
            · exact ⟨hu₀_Λ ▸ hP₀.2.1.left_mem, D_i.η_Λ.bijOn_v.mapsTo (hCV_H₁ u₀ hu₀C).1⟩
            · exact ⟨hw₀_Λ ▸ hP₀.2.1.right_mem, D_i.η_Λ.bijOn_v.mapsTo (hCV_H₁ w₀ hw₀C).1⟩
        · exact hP₀.2.2.2.2.2.2.mono_right hImg_sub_E
      rw [hImg, hu₀_eq, hw₀_eq]
      refine isHPathWithEnds_subgraphUnion_of_disjoint D_i.η_Λ.imageGraph_le hSub_le_mem hP₀_H₁ ?_
      intro m
      by_contra hnot_disj
      have hne_inter : (V(P₀) ∩ V(P_sub m)).Nonempty :=
        Set.not_disjoint_iff_nonempty_inter.mp hnot_disj
      obtain ⟨i₁, i₂, _, _, hPm_path⟩ := hP_sub_paths m
      have hdisj_ends : Disjoint ({D_i.η_Λ.vMap u₀, D_i.η_Λ.vMap w₀} : Set α)
          {D_i.η_Λ.vMap (v_34 i₁), D_i.η_Λ.vMap (v_34 i₂)} := by
        refine Set.disjoint_left.mpr ?_
        intro x hx₁ hx₂
        simp only [mem_insert_iff, mem_singleton_iff] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with hEq | hEq
        · exact h_ne_v34 u₀ hu₀C i₁ hEq
        · exact h_ne_v34 u₀ hu₀C i₂ hEq
        · exact h_ne_v34 w₀ hw₀C i₁ hEq
        · exact h_ne_v34 w₀ hw₀C i₂ hEq
      obtain ⟨P_join, hP_join, _, _⟩ :=
        exists_isHPathWithEnds_of_inter_nonempty hP₀_H₁ hPm_path hdisj_ends hne_inter
      have hu₀_A : ({u₀} : Set S) ∈ H.A := Or.inl (Or.inl ⟨u₀, hC_sub.1 hu₀C, rfl⟩)
      have hv₂_A : ({v_34 i₂} : Set S) ∈ H.A :=
        Or.inl (Or.inl ⟨v_34 i₂, hSub_cleared.1 (hv34_mem i₂).1, rfl⟩)
      have hd_ri_u₀ : θ - 1 ≤ d (r i) {u₀} := hC_vert_dist u₀ hu₀C
      have hd_ri_v₂ : d (r i) {v_34 i₂} ≤ 3 * beta + 3 :=
        D_i.isZone.dist_le {v_34 i₂} hv₂_A
          (by rw [singleton_subset_iff]; exact (hv34_mem i₂).2.1)
      have htri_u₀_v₂ := hd_tri (r i) hri_A {v_34 i₂} hv₂_A {u₀} hu₀_A
      have hsymm_u₀_v₂ := hd_symm {v_34 i₂} hv₂_A {u₀} hu₀_A
      have hcomp_val : d {u₀} {v_34 i₂} ≤ D_i.d₁ {u₀} {v_34 i₂} + (4 * (3 * beta + 3) + 2) := by
        have hcomp := D_i.isRearranged.isCompression.dist_le u₀ (v_34 i₂)
        rwa [pointDist_eq_of_mem_atom (d := d) hu₀_A hv₂_A (mem_singleton _) (mem_singleton _),
          pointDist_eq_of_mem_atom (d := D_i.d₁)
            (Or.inl (Or.inl ⟨u₀, (hCV_H₁ u₀ hu₀C).1, rfl⟩))
            (Or.inl (Or.inl ⟨v_34 i₂, (hv34_mem i₂).1, rfl⟩))
            (mem_singleton _) (mem_singleton _)] at hcomp
      have hStep_Λ : IsMuSteppedSpan G (clearedSubdrawing H D_i.Λ) D_i.η_Λ D_i.d₁ μ :=
        ⟨P_join, u₀, v_34 i₂, (hCV_H₁ u₀ hu₀C).1, (hv34_mem i₂).1, hP_join, by omega⟩
      exact hFlat_beta.no_stepped_rearrangement D_i.isRearranged hStep_Λ
    exact ⟨hrj_R', C, a, b, c, d_v, P₁, P₂, hC_circ, hC_sub_H', hC_U,
      haC, hbC, hcC, hdvC, hnodup4, hord4, hFree4_H', hdisj_P₁₂,
      hPath_to_H' haC hcC hP₁, hPath_to_H' hbC hdvC hP₂⟩
  -- Claims (5) and (6): distances in `d'` between `r₁, r₂` and `r j` (`j ≠ i`), and between
  -- `r j₁, r j₂` (`j₁ ≠ j₂`, `j₁, j₂ ≠ i`), are all `≥ θ'`.
  obtain ⟨_, hd'_refl, _, hd'_symm, _, _⟩ := gm11_theorem_9_1 H' θ₁ T' d' hS hConn hM'
  have hdist_new_other : ∀ {r_new : Set S}, r_new ∈ H'.R → r_new ⊆ D_i.Λ →
      ∀ j : Fin k, j ≠ i → θ' ≤ d' r_new (r j) := by
    intro r_new hr_new hsub_Λ j hj_ne
    obtain ⟨σ₁, hσ₁⟩ := (hM'.1.1.2 r_new hr_new).isPathConnected.nonempty
    obtain ⟨σ₂, hσ₂⟩ := (hMetric.1.1.2 (r j) (hr_eye j).1).isPathConnected.nonempty
    obtain ⟨a₁, ha₁, hσ₁_a₁⟩ := exists_atom_of_point H σ₁
    have ha₁_sub_Λ : a₁ ⊆ D_i.Λ :=
      atom_subset_of_isSubdrawing hSub_cleared ha₁ (Or.inr D_i.mem_R_cleared) hσ₁_a₁ (hsub_Λ hσ₁)
    have hd_ri_a₁ : d (r i) a₁ ≤ 3 * beta + 3 :=
      D_i.isZone.dist_le a₁ ha₁ (ha₁_sub_Λ.trans subset_closure)
    have hd_ri_rj : d (r i) (r j) = θ := hr_dist i j hj_ne.symm
    have htri := hd_tri (r i) (Or.inr (hr_eye i).1) a₁ ha₁ (r j) (Or.inr (hr_eye j).1)
    have hrj_R' : r j ∈ H'.R := (hr_other_eye j hj_ne).1
    have hcomp_val : d a₁ (r j) ≤ d' r_new (r j) + (4 * (3 * beta + 3) + 2) := by
      have hcomp := hRearr'.isCompression.dist_le σ₁ σ₂
      rwa [pointDist_eq_of_mem_atom (d := d) ha₁ (Or.inr (hr_eye j).1) hσ₁_a₁ hσ₂,
        pointDist_eq_of_mem_atom (d := d') (Or.inr hr_new) (Or.inr hrj_R') hσ₁ hσ₂] at hcomp
    omega
  have hdist_other_other : ∀ j₁ j₂ : Fin k, j₁ ≠ i → j₂ ≠ i → j₁ ≠ j₂ →
      θ' ≤ d' (r j₁) (r j₂) := by
    intro j₁ j₂ hj₁ hj₂ hj₁₂
    obtain ⟨σ₁, hσ₁⟩ := (hMetric.1.1.2 (r j₁) (hr_eye j₁).1).isPathConnected.nonempty
    obtain ⟨σ₂, hσ₂⟩ := (hMetric.1.1.2 (r j₂) (hr_eye j₂).1).isPathConnected.nonempty
    have hd_j₁j₂ : d (r j₁) (r j₂) = θ := hr_dist j₁ j₂ hj₁₂
    have hrj₁_R' : r j₁ ∈ H'.R := (hr_other_eye j₁ hj₁).1
    have hrj₂_R' : r j₂ ∈ H'.R := (hr_other_eye j₂ hj₂).1
    have hcomp_val : d (r j₁) (r j₂) ≤ d' (r j₁) (r j₂) + (4 * (3 * beta + 3) + 2) := by
      have hcomp := hRearr'.isCompression.dist_le σ₁ σ₂
      rwa [pointDist_eq_of_mem_atom (d := d) (Or.inr (hr_eye j₁).1) (Or.inr (hr_eye j₂).1) hσ₁ hσ₂,
        pointDist_eq_of_mem_atom (d := d') (Or.inr hrj₁_R') (Or.inr hrj₂_R') hσ₁ hσ₂] at hcomp
    omega
  -- Claim (7): `H', η', T'` is `(lam', μ)`-flat.
  have hFlat' : IsFlatSpan G H' η' θ_star θ₁ lam' μ T_star T' :=
    theorem_5_2_proof G H H' η η' θ_star θ lam (3 * beta + 3) lam' μ
      T_star T T' d d' (r i) hFlat (by omega) (by omega) hlam'4 hlam_ge hRearr'
  -- Assemble the `k + 1` eyes `r'` of `H', η', T'` at distance `≥ θ'` and apply (7.1).
  let r' : Fin (k + 1) → Set S := fun m =>
    if hm : m.val < k then
      if m.val = i.val then r₁ else r ⟨m.val, hm⟩
    else r₂
  have hr'_eye : ∀ m : Fin (k + 1), IsDrawingEye G H' η' θ₁ T' (r' m) := by
    intro m
    dsimp only [r']
    split_ifs with hm hmi
    · exact hr₁_eye
    · exact hr_other_eye ⟨m.val, hm⟩ (fun h => hmi (congrArg Fin.val h))
    · exact hr₂_eye
  have hr'_dist : ∀ m₁ m₂ : Fin (k + 1), m₁ ≠ m₂ → θ' ≤ d' (r' m₁) (r' m₂) := by
    intro m₁ m₂ hm_ne
    have hm_val_ne : m₁.val ≠ m₂.val := fun h => hm_ne (Fin.ext h)
    by_cases hm₁ : m₁.val < k
    · by_cases hmi₁ : m₁.val = i.val
      · by_cases hm₂ : m₂.val < k
        · have hmi₂ : m₂.val ≠ i.val := by omega
          simp only [r', hmi₁, hm₂, hmi₂, i.isLt, ↓reduceDIte, ↓reduceIte]
          exact hdist_new_other hr₁_R hr₁_sub ⟨m₂.val, hm₂⟩ (fun h => hmi₂ (congrArg Fin.val h))
        · simp only [r', hmi₁, hm₂, i.isLt, ↓reduceDIte, ↓reduceIte]
          exact hdist_r₁r₂_θ'
      · by_cases hm₂ : m₂.val < k
        · by_cases hmi₂ : m₂.val = i.val
          · simp only [r', hm₁, hmi₁, hmi₂, i.isLt, ↓reduceDIte, ↓reduceIte]
            rw [hd'_symm (r ⟨m₁.val, hm₁⟩) (Or.inr (hr_other_eye ⟨m₁.val, hm₁⟩
              (fun h => hmi₁ (congrArg Fin.val h))).1) r₁ (Or.inr hr₁_R)]
            exact hdist_new_other hr₁_R hr₁_sub ⟨m₁.val, hm₁⟩ (fun h => hmi₁ (congrArg Fin.val h))
          · simp only [r', hm₁, hmi₁, hm₂, hmi₂, ↓reduceDIte, ↓reduceIte]
            exact hdist_other_other ⟨m₁.val, hm₁⟩ ⟨m₂.val, hm₂⟩
              (fun h => hmi₁ (congrArg Fin.val h)) (fun h => hmi₂ (congrArg Fin.val h))
              (fun h => hm_val_ne (Fin.mk.inj h))
        · simp only [r', hm₁, hmi₁, hm₂, ↓reduceDIte, ↓reduceIte]
          rw [hd'_symm (r ⟨m₁.val, hm₁⟩) (Or.inr (hr_other_eye ⟨m₁.val, hm₁⟩
            (fun h => hmi₁ (congrArg Fin.val h))).1) r₂ (Or.inr hr₂_R)]
          exact hdist_new_other hr₂_R hr₂_sub ⟨m₁.val, hm₁⟩ (fun h => hmi₁ (congrArg Fin.val h))
    · have hm₂ : m₂.val < k := by omega
      by_cases hmi₂ : m₂.val = i.val
      · simp only [r', hm₁, hmi₂, i.isLt, ↓reduceDIte, ↓reduceIte]
        rw [hd'_symm r₂ (Or.inr hr₂_R) r₁ (Or.inr hr₁_R)]
        exact hdist_r₁r₂_θ'
      · simp only [r', hm₁, hm₂, hmi₂, ↓reduceDIte, ↓reduceIte]
        exact hdist_new_other hr₂_R hr₂_sub ⟨m₂.val, hm₂⟩ (fun h => hmi₂ (congrArg Fin.val h))
  have hr'_inj : Injective r' := by
    intro m₁ m₂ hEq
    by_contra hm_ne
    have hge := hr'_dist m₁ m₂ hm_ne
    rw [hEq, hd'_refl (r' m₂) (Or.inr (hr'_eye m₂).1)] at hge
    omega
  exact theorem_7_1_proof G H' η' θ_star θ₁ θ' lam' μ (k + 1) T_star T' d'
    hFlat' hM' (by omega) hθ'_ge (by omega) (by omega) ⟨r', hr'_inj, hr'_eye, hr'_dist⟩

/-- **Graph Minors XV, (7.11)** (pages 143–145):
"If $\mathscr{P}$ is a doublecross transaction of cardinality $\tau_2$ then (S1) holds."
Proved from `(3.4)`, `(4.7)`, `(5.1)`, `(5.2)`, and `(7.1)`. -/
theorem Section7.theorem_7_11_proof
     :
    GM15Theorem711Statement.{u, v, w} := by
  have h34 : GM15Theorem34Statement.{u, v, w} := theorem_3_4_proof
  intro S _ _ α β G H η θ_star θ θ' lam lam' π beta μ τ₂ k T_star T d r S₀ α₀_disc α₀_pt i D_i P X
  exact _root_.PaperLib.GraphMinor.GM15.theorem_7_11_proof
    G H η θ_star θ θ' lam lam' π beta μ τ₂ k T_star T d r S₀ α₀_disc α₀_pt i D_i P X

/-! ## Proof of Graph Minors XV, (1.2) -/

/-- Helper lemma: the canonical embedding of `H` into `G₀ = η(H) ∪ J₀` agrees with `η` and is not
`μ`-stepped when `(H, η, T)` is `(λ, μ)`-flat and `1 ≤ μ`
(Graph Minors XV, Section 7, proof of (7.4), page 137). -/
theorem exists_section7G0_embedding
    {S : Type w} [TopologicalSpace S] [T2Space S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' lam μ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (hFlat : IsFlatSpan G H η θ_star θ lam μ T_star T)
    (hMetric : HasTangleMetric H θ T d)
    (hμ1 : 1 ≤ μ) :
    ∃ η₀ : SpanEmbedding H (section7G0 G H η d θ' μ r),
      (∀ v ∈ H.V, η₀.vMap v = η.vMap v) ∧
      (∀ e ∈ H.E, η₀.eMap e = η.eMap e) ∧
      ¬ IsMuSteppedSpan (section7G0 G H η d θ' μ r) H η₀ d μ := by
  have hJ0_le : remainingBridgeUnion G H η d θ' μ r ≤ G :=
    subgraphSUnion_le (fun _ hB => hB.1.2.1)
  have hPair_le : ∀ Q ∈ ({η.imageGraph, remainingBridgeUnion G H η d θ' μ r} : Set (Graph α β)),
      Q ≤ G := by
    rintro Q (rfl | rfl)
    · exact η.imageGraph_le
    · exact hJ0_le
  have hG0_le : section7G0 G H η d θ' μ r ≤ G := subgraphSUnion_le hPair_le
  have hImg_le : η.imageGraph ≤ section7G0 G H η d θ' μ r :=
    le_subgraphSUnion hPair_le (mem_insert _ _)
  let η₀ : SpanEmbedding H (section7G0 G H η d θ' μ r) :=
    { imageGraph := η.imageGraph
      vMap := η.vMap
      eMap := η.eMap
      imageGraph_le := hImg_le
      bijOn_v := η.bijOn_v
      bijOn_e := η.bijOn_e
      inc_iff := η.inc_iff }
  refine ⟨η₀, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rintro ⟨P, u, v, hu, hv, ⟨_, hP_path, hne, ha, hb, hVP, hEP⟩, hdist⟩
  have hP_G : IsGraphPathWithEnds G P (η.vMap u) (η.vMap v) :=
    ⟨hP_path.1.trans hG0_le, hP_path.2⟩
  have hStepG : IsMuSteppedSpan G H η d μ :=
    ⟨P, u, v, hu, hv, ⟨η.imageGraph_le, hP_G, hne, ha, hb, hVP, hEP⟩, hdist⟩
  exact not_isMuSteppedSpan_of_isFlatSpan hFlat hMetric (by have := hFlat.order_ge; omega) hStepG

/-- Arithmetic bounds for the Section 7 parameters `θ'', τ₁, τ₂, π, beta, θ_k, lam_k, p_k`
(Graph Minors XV, Section 7, page 135). -/
private lemma section7_param_bounds {φ μ lam' θ' : ℕ}
    (hφ8 : 8 ≤ φ) (hμ12 : 12 ≤ μ) (hlam'4 : 4 ≤ lam') (hθ'_ge : 4 * lam' + μ + 2 ≤ θ') :
    let θ'' := 2 * (θ' + 3 * μ + 8)
    let τ₁ := 4 + μ / 2
    let τ₂ := 6 + θ'' / 2
    let π := (φ - 1) * (2 * τ₁ + τ₂ - 7)
    let beta := 2 * π + 8
    let θ_k := 100 * beta
    let lam_k := 20 * beta
    Even θ'' ∧ θ' ≤ θ'' ∧ 4 ≤ θ' ∧ 4 ≤ θ_k ∧
    4 * lam' + μ + 2 ≤ θ'' ∧ 6 * μ + 14 < θ'' ∧
    2 ≤ φ ∧ 3 ≤ φ ∧ 3 ≤ τ₁ ∧ 4 ≤ τ₂ ∧
    2 ≤ π ∧ π ≠ 3 ∧
    4 * lam_k + μ + 2 ≤ θ_k ∧
    6 * (3 * μ + 3) + 5 * lam' + 3 * μ + 4 ≤ lam_k ∧
    θ'' + 16 * μ + 17 ≤ θ_k ∧
    θ'' + 13 * μ + 14 ≤ beta ∧
    16 * beta + 17 ≤ θ_k ∧
    6 * beta + 12 < θ_k ∧
    φ ≤ θ_k - 4 * (3 * beta + 3) - 2 ∧
    3 * beta + 3 ≤ lam_k ∧
    2 * τ₁ < θ_k - 4 * (3 * beta + 3) - 2 ∧
    6 * (3 * beta + 3) + 5 * lam' + 3 * μ + 4 ≤ lam_k := by
  intro θ'' τ₁ τ₂ π beta θ_k lam_k
  have hθ''_even : Even θ'' := ⟨θ' + 3 * μ + 8, by ring⟩
  have hθ''_div : θ'' / 2 = θ' + 3 * μ + 8 := by omega
  have hτ_sum : θ' + 4 * μ + 11 ≤ 2 * τ₁ + τ₂ - 7 := by omega
  have hφ_sub : 7 ≤ φ - 1 := by omega
  have hπ_ge : 7 * (θ' + 4 * μ + 11) ≤ π := Nat.mul_le_mul hφ_sub hτ_sum
  have hπ_ge_φ : φ ≤ π := by
    have h2 : 2 ≤ 2 * τ₁ + τ₂ - 7 := (by omega : 2 ≤ θ' + 4 * μ + 11).trans hτ_sum
    have h3 : (φ - 1) * 2 ≤ π := Nat.mul_le_mul_left (φ - 1) h2
    omega
  refine ⟨hθ''_even, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Statement of Graph Minors XV, (1.2) (pages 115–116):
"For any surface $\Sigma$ with $bd(\Sigma) = \emptyset$, and any integers $k \ge 0$, $\phi \ge 8$,
$\mu \ge 12$ and even, $\lambda_{k+1} \ge 4$, and $\theta_{k+1} \ge 4\lambda_{k+1} + \mu + 2$,
there are integers $\rho_k, \lambda_k \ge 0$ and $\theta_k \ge 4\lambda_k + \mu + 2$ such that the
following holds. Let $\mathscr{T}^*$ be a tangle in a graph $G$, and suppose that there is a
$(\lambda_k, \mu)$-flat $\Sigma$-span of order $\ge \theta_k$ with $k$ eyes mutually at distance
$\ge \theta_k$. Then either
(i) there is a $(\lambda_{k+1}, \mu)$-flat $\Sigma$-span of order $\theta_{k+1}$ with $k+1$ eyes,
mutually at distance $\theta_{k+1}$, or ...
(ii) there is a $\Sigma'$-span of order $\phi$, where $\Sigma'$ is a surface obtained by adding a
crosscap to $\Sigma$, or
(iii) there is a $\mathscr{T}^*$-central segregation of $G$ of type $(\rho_k, k)$ with an
arrangement in $\Sigma$." -/
def GM15Theorem12Statement : Prop :=
  ∀ (S : Type w) [TopologicalSpace S] [T2Space S],
    IsSurface S → ConnectedSpace S → bd S = ∅ →
    ∀ (k φ μ lam_next θ_next : ℕ),
      8 ≤ φ → 12 ≤ μ → Even μ → 4 ≤ lam_next →
      4 * lam_next + μ + 2 ≤ θ_next →
      ∃ (p_k lam_k θ_k : ℕ),
        4 * lam_k + μ + 2 ≤ θ_k ∧
        ∀ {α : Type u} {β : Type v} (G : Graph α β) (θ_star : ℕ)
          (T_star : Set (Hypergraph α β × Hypergraph α β))
          (H₀ : Drawing S) (η₀ : SpanEmbedding H₀ G) (θ₀ : ℕ)
          (T₀ : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
          (d₀ : Set S → Set S → ℕ),
          IsFlatSpan G H₀ η₀ θ_star θ₀ lam_k μ T_star T₀ →
          HasTangleMetric H₀ θ₀ T₀ d₀ →
          θ_k ≤ θ₀ →
          HasEyesAtDistance G H₀ η₀ θ₀ T₀ d₀ k θ_k →
          Section7S1 S G θ_star T_star k μ lam_next θ_next ∨
          Section7S2 S G θ_star T_star φ ∨
          Section7S3 S G T_star p_k k

/-- **Graph Minors XV, (1.2)** (pages 115–116, proved in Section 7, pages 134–145):
For any connected surface `Σ` with `bd(Σ) = ∅` and any `k ≥ 0`, `φ ≥ 8`, `μ ≥ 12` even,
`λ_{k+1} ≥ 4`, and `θ_{k+1} ≥ 4λ_{k+1} + μ + 2`, there exist `p_k, λ_k, θ_k` with
`θ_k ≥ 4λ_k + μ + 2` such that every `(λ_k, μ)`-flat `Σ`-span of order `≥ θ_k` with `k` eyes at
distance `≥ θ_k` yields one of `(S1)`, `(S2)`, or `(S3)`. -/
theorem theorem_1_2_proof
     :
    GM15Theorem12Statement.{u, v, w} := by
  have h71 : GM15Theorem71Statement.{u, v, w} :=
    theorem_7_1_proof
  have h75 : GM15Theorem75Statement.{u, v, w} :=
    theorem_7_5_proof
  have h77 : GM15Theorem77Statement.{u, v, w} :=
    theorem_7_7_proof
  have h79 : GM15Theorem79Statement.{u, v, w} := Section7.theorem_7_9_proof
  have h710 : GM15Theorem710Statement.{u, v, w} :=
    Section7.theorem_7_10_proof
  have h711 : GM15Theorem711Statement.{u, v, w} :=
    Section7.theorem_7_11_proof
  intro S _ _ _ _ _ k φ μ lam' θ' hφ8 hμ12 hμ_even hlam'4 hθ'_ge
  let θ'' : ℕ := 2 * (θ' + 3 * μ + 8)
  let τ₁ : ℕ := 4 + μ / 2
  let τ₂ : ℕ := 6 + θ'' / 2
  let π : ℕ := (φ - 1) * (2 * τ₁ + τ₂ - 7)
  let beta : ℕ := 2 * π + 8
  let θ_k : ℕ := 100 * beta
  let lam_k : ℕ := 20 * beta
  let p_k : ℕ := 3 * π + 9
  rcases section7_param_bounds hφ8 hμ12 hlam'4 hθ'_ge with
    ⟨hθ''_even, hθ'_le_θ'', h4_θ', h4_θ_k, hθ''_ge, hθ''_gt, hφ2, hφ3, hτ₁_ge, hτ₂_ge,
      hπ2, hπ3, hθ_k_ge, hlam_bound_μ, hθ_bound_μ, hθ''_beta, h16beta, h6beta,
      hφ_le, hbeta_lam, h2τ₁_lt, hlam_bound_beta⟩
  refine ⟨p_k, lam_k, θ_k, hθ_k_ge, ?_⟩
  intro α β G θ_star T_star H₀ η₀ θ₀ T₀ d₀ hFlat₀ hMetric₀ hθ₀_ge hEyes₀
  -- Step 1: Apply (7.1) to obtain a `(lam_k, μ)`-flat `Σ`-span `H, η, T` of order `θ_k` with `k`
  -- eyes `r` mutually at distance `θ_k`.
  obtain ⟨H, η, T, d, r, hFlat, hMetric, hr_inj, hr_eye, hr_dist⟩ :=
    h71 G H₀ η₀ θ_star θ₀ θ_k lam_k μ k T_star T₀ d₀ hFlat₀ hMetric₀
      (by omega) hθ_k_ge h4_θ_k hθ₀_ge hEyes₀
  -- Step 2: Check whether `(S1)` holds for `θ''` (which implies `(S1)` for `θ'` by (7.1)).
  by_cases hS1_θ'' : Section7S1 S G θ_star T_star k μ lam' θ''
  · left
    rcases hS1_θ'' with ⟨H₁, η₁, T₁, d₁, r₁, hFlat₁, hMetric₁, hr₁_inj, hr₁_eye, hr₁_dist⟩
    have hEyes_θ' : HasEyesAtDistance G H₁ η₁ θ'' T₁ d₁ (k + 1) θ' :=
      ⟨r₁, hr₁_inj, hr₁_eye, fun i j hij =>
        hθ'_le_θ''.trans (le_of_eq (hr₁_dist i j hij).symm)⟩
    exact h71 G H₁ η₁ θ_star θ'' θ' lam' μ (k + 1) T_star T₁ d₁ hFlat₁ hMetric₁
      (by omega) hθ'_ge h4_θ' hθ'_le_θ'' hEyes_θ'
  · -- Step 3: Since `(S1)` does not hold for `θ''`, apply (7.4) to obtain `S₀, α₀`.
    obtain ⟨η_G0, hη_G0_v, hη_G0_e, hnot_step_G0⟩ :=
      exists_section7G0_embedding G H η θ_star θ_k θ'' lam_k μ k T_star T d r hFlat hMetric
        (by omega)
    obtain ⟨S₀, α₀_disc, α₀_pt, hThree, hLocal, hArr₀, hCompat₀⟩ :=
      theorem_7_4_proof G H η
        θ_star θ_k θ'' lam_k lam' μ k T_star T d r η_G0
        hFlat hMetric hμ12 hμ_even hlam'4 hθ''_ge hθ''_gt hlam_bound_μ hθ_bound_μ
        hr_inj hr_eye hr_dist hη_G0_v hη_G0_e hnot_step_G0 hS1_θ''
    -- Step 4: Apply (7.5) to obtain the eye data `D i` for `i : Fin k`.
    obtain ⟨D, hDisj_Δ⟩ :=
      h75 G H η θ_star θ_k θ'' lam_k π beta μ k T_star T d r η_G0 S₀ α₀_disc α₀_pt
        hFlat hMetric (by omega) hπ2 hπ3 rfl hθ''_beta h16beta h6beta
        hr_inj hr_eye hr_dist hη_G0_v hη_G0_e hThree hLocal hArr₀ hCompat₀
    -- Step 5: Either no `(G_i*, Ω_i*)` has a crooked transaction of size `π`, or some `i` does.
    by_cases hAllNoCrook :
        ∀ i : Fin k, ∀ P_set : Set (Graph α β),
          (D i).soc_star.IsCrookedTransaction P_set → P_set.ncard ≠ π
    · -- By (7.7), `(S3)` holds.
      right; right
      exact h77 G H η θ_star θ_k θ'' lam_k π beta μ k T_star T d r η_G0 S₀ α₀_disc α₀_pt D
        hFlat hMetric (by omega) hπ2 hπ3 rfl hθ''_beta le_rfl
        hr_inj hr_eye hr_dist hη_G0_v hη_G0_e hThree hLocal hArr₀ hCompat₀ hDisj_Δ hAllNoCrook
    · -- Some `i : Fin k` has a crooked transaction `P_star` of cardinality `π`.
      push Not at hAllNoCrook
      rcases hAllNoCrook with ⟨i, P_star, hCrook_star, hCard_star⟩
      -- By (7.8), obtain `P, X` in `(G₀ ∪ J_i, Ω_i)`.
      obtain ⟨P, X, hTransP, hPathsP, hX_sub, hEndsP, hFreeX, hCases⟩ :=
        theorem_7_8_proof G H η θ_star θ_k θ'' π beta μ φ τ₁ τ₂ k T_star T d r
          S₀ α₀_disc α₀_pt i (D i) P_star hφ2 hτ₁_ge hτ₂_ge le_rfl hCrook_star hCard_star
      rcases hCases with ⟨hCardφ, hCross⟩ | ⟨hCardτ₁, hLeap⟩ | ⟨hCardτ₂, hDouble⟩
      · -- Case (i): `P` is a crosscap transaction of size `φ`; by (7.9), `(S2)` holds.
        right; left
        exact h79 G H η θ_star θ_k θ'' π beta μ φ k T_star T d r S₀ α₀_disc α₀_pt i (D i) P X
          hφ3 hφ_le hTransP hPathsP hX_sub hEndsP hFreeX hCardφ hCross
      · -- Case (ii): `P` is a leap transaction of size `τ₁`; impossible by (7.10).
        exfalso
        exact h710 G H η θ_star θ_k θ'' lam_k π beta μ τ₁ k T_star T d r
          S₀ α₀_disc α₀_pt i (D i) P X hFlat hμ12 hμ_even rfl hbeta_lam h2τ₁_lt
          hTransP hPathsP hX_sub hEndsP hFreeX hCardτ₁ hLeap
      -- Case (iii): `P` is a doublecross transaction of size `τ₂`; by (7.11), `(S1)` holds for
      -- `θ''`.
      · exfalso
        exact hS1_θ'' (h711 G H η θ_star θ_k θ'' lam_k lam' π beta μ τ₂ k T_star T d r
          S₀ α₀_disc α₀_pt i (D i) P X hFlat hMetric (by omega) hlam'4 hθ''_ge hθ''_even rfl
          hlam_bound_beta hθ''_beta le_rfl hr_inj hr_eye hr_dist
          hTransP hPathsP hX_sub hEndsP hFreeX hCardτ₂ hDouble)

end PaperLib.GraphMinor.GM15
