module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

import PaperLib.Combinatorics.Regularity.EnergyIncrement
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Strongly Uniform Pairs, Path Embedding, Two-Color Regularity, and Almost-Complete Structure

This module formalizes Szemerédi regularity and dense extremal-graph lemmas for two-color
monochromatic path and cycle embedding: strongly uniform pairs (`SimpleGraph.IsStronglyUniform`),
strongly uniform extraction and odd-path embedding (`exists_isStronglyUniform_subset`,
`exists_walk_isPath_of_isStronglyUniform`), simultaneous two-color Szemerédi regularity
(`twoColorRegularityBound`, `szemeredi_regularity_two_color`), almost-complete degree concentration
and induced structure (`almostComplete_minDegree_subset`, `IsHamiltonian.exists_isPerfectMatching`,
`exists_clique_three_and_hamiltonian_of_almostComplete`), and witnesses (`K_2`, `K_11 - e`).

## Main declarations

* `SimpleGraph.IsStronglyUniform` (with `_def`, `_iff`, `.disjoint`, `.isUniform`, `.pos`,
  `.card_neighborFinset_inter_left`, `.card_neighborFinset_inter_right`, `.symm`, `_comm`,
  `.mono`, `not_isStronglyUniform_zero`, `isStronglyUniform_empty_left`,
  `isStronglyUniform_empty_right`).
* `SimpleGraph.exists_isStronglyUniform_subset`, `exists_walk_isPath_of_isStronglyUniform`.
* `SimpleGraph.twoColorRegularityBound`, `twoColorRegularityBound_def`,
  `le_twoColorRegularityBound`, `twoColorRegularityBound_pos`,
  `szemeredi_regularity_two_color_le_bound`, `szemeredi_regularity_two_color`.
* `SimpleGraph.card_compl_edgeFinset`, `almostComplete_minDegree_subset`,
  `almostComplete_minDegree_subset_choose`, `IsHamiltonian.exists_isPerfectMatching`,
  `exists_clique_three_and_hamiltonian_of_almostComplete`.
* `SimpleGraph.isStronglyUniform_completeBipartite`, `not_isStronglyUniform_with_isolated`,
  `exists_walk_isPath_completeBipartite_witness`, `almostComplete_small_s_counterexample_fin2`,
  `almostComplete_fin11_minus_edge_witness`.
-/

public section

open Finset Finpartition Function SzemerediRegularity

namespace SimpleGraph

/-! ### Section 1: Strongly Uniform Pairs -/

section StronglyUniform

variable {α 𝕜 : Type*} [DecidableEq α] [Field 𝕜] [LinearOrder 𝕜]
  (G : SimpleGraph α) [DecidableRel G.Adj] [G.LocallyFinite]

/-- A pair of finsets `(s, t)` is **strongly `ε`-uniform** in `G` if `s` and `t` are disjoint,
`(s, t)` is `ε`-uniform in `G`, every vertex in `s` has at least `(G.edgeDensity s t : 𝕜) * #t / 10`
neighbors in `t`, and every vertex in `t` has at least `(G.edgeDensity s t : 𝕜) * #s / 10`
neighbors in `s`. -/
def IsStronglyUniform (ε : 𝕜) (s t : Finset α) : Prop :=
  Disjoint s t ∧ G.IsUniform ε s t ∧
    (∀ v ∈ s, (G.edgeDensity s t : 𝕜) * #t / 10 ≤ #(G.neighborFinset v ∩ t)) ∧
    (∀ w ∈ t, (G.edgeDensity s t : 𝕜) * #s / 10 ≤ #(G.neighborFinset w ∩ s))

/-- Definitional equality for `SimpleGraph.IsStronglyUniform`. -/
theorem isStronglyUniform_def (ε : 𝕜) (s t : Finset α) :
    G.IsStronglyUniform ε s t =
      (Disjoint s t ∧ G.IsUniform ε s t ∧
        (∀ v ∈ s, (G.edgeDensity s t : 𝕜) * #t / 10 ≤ #(G.neighborFinset v ∩ t)) ∧
        (∀ w ∈ t, (G.edgeDensity s t : 𝕜) * #s / 10 ≤ #(G.neighborFinset w ∩ s))) := by
  rfl

/-- Characterization of `SimpleGraph.IsStronglyUniform`. -/
@[simp, grind =]
theorem isStronglyUniform_iff (ε : 𝕜) (s t : Finset α) :
    G.IsStronglyUniform ε s t ↔
      Disjoint s t ∧ G.IsUniform ε s t ∧
        (∀ v ∈ s, (G.edgeDensity s t : 𝕜) * #t / 10 ≤ #(G.neighborFinset v ∩ t)) ∧
        (∀ w ∈ t, (G.edgeDensity s t : 𝕜) * #s / 10 ≤ #(G.neighborFinset w ∩ s)) := by
  rfl

variable {G} {ε : 𝕜} {s t : Finset α}

/-- A strongly `ε`-uniform pair of finsets is disjoint. -/
theorem IsStronglyUniform.disjoint (h : G.IsStronglyUniform ε s t) : Disjoint s t := h.1

/-- A strongly `ε`-uniform pair of finsets is `ε`-uniform. -/
theorem IsStronglyUniform.isUniform (h : G.IsStronglyUniform ε s t) : G.IsUniform ε s t := h.2.1

/-- Every vertex in the left part of a strongly `ε`-uniform pair `(s, t)` has at least
`(G.edgeDensity s t : 𝕜) * #t / 10` neighbors in `t`. -/
theorem IsStronglyUniform.card_neighborFinset_inter_left (h : G.IsStronglyUniform ε s t)
    {v : α} (hv : v ∈ s) :
    (G.edgeDensity s t : 𝕜) * #t / 10 ≤ #(G.neighborFinset v ∩ t) :=
  h.2.2.1 v hv

/-- Every vertex in the right part of a strongly `ε`-uniform pair `(s, t)` has at least
`(G.edgeDensity s t : 𝕜) * #s / 10` neighbors in `s`. -/
theorem IsStronglyUniform.card_neighborFinset_inter_right (h : G.IsStronglyUniform ε s t)
    {w : α} (hw : w ∈ t) :
    (G.edgeDensity s t : 𝕜) * #s / 10 ≤ #(G.neighborFinset w ∩ s) :=
  h.2.2.2 w hw

/-- Strong `ε`-uniformity is symmetric in the pair `(s, t)`. -/
theorem IsStronglyUniform.symm (h : G.IsStronglyUniform ε s t) : G.IsStronglyUniform ε t s := by
  refine ⟨h.disjoint.symm, h.isUniform.symm, ?_, ?_⟩
  · intro w hw; rw [edgeDensity_comm]; exact h.card_neighborFinset_inter_right hw
  · intro v hv; rw [edgeDensity_comm]; exact h.card_neighborFinset_inter_left hv

variable (G ε s t) in
/-- Symmetry characterization of `SimpleGraph.IsStronglyUniform`. -/
theorem isStronglyUniform_comm : G.IsStronglyUniform ε s t ↔ G.IsStronglyUniform ε t s :=
  ⟨IsStronglyUniform.symm, IsStronglyUniform.symm⟩

section OrderedRing

variable [IsStrictOrderedRing 𝕜]

/-- If `(s, t)` is strongly `ε`-uniform in `G`, then `0 < ε`. -/
theorem IsStronglyUniform.pos (h : G.IsStronglyUniform ε s t) : 0 < ε := h.isUniform.pos

/-- Monotonicity of strong uniformity in the parameter `ε`. -/
theorem IsStronglyUniform.mono {ε' : 𝕜} (hε : ε ≤ ε') (h : G.IsStronglyUniform ε s t) :
    G.IsStronglyUniform ε' s t := ⟨h.disjoint, h.isUniform.mono hε, h.2.2.1, h.2.2.2⟩

/-- No pair is strongly `0`-uniform. -/
theorem not_isStronglyUniform_zero : ¬G.IsStronglyUniform (0 : 𝕜) s t :=
  fun h ↦ not_isUniform_zero h.isUniform

/-- The empty set on the left is strongly `ε`-uniform with any finset `t` iff `0 < ε`. -/
theorem isStronglyUniform_empty_left : G.IsStronglyUniform ε ∅ t ↔ 0 < ε := by
  refine ⟨IsStronglyUniform.pos, fun hε ↦ ⟨disjoint_empty_left t, ?_, fun v hv ↦ ?_, fun _ _ ↦ ?_⟩⟩
  · intro s' hs' t' _ _ _; obtain rfl := subset_empty.mp hs'; simpa using hε
  · simp at hv
  · simp

/-- The empty set on the right is strongly `ε`-uniform with any finset `s` iff `0 < ε`. -/
theorem isStronglyUniform_empty_right : G.IsStronglyUniform ε s ∅ ↔ 0 < ε := by
  rw [isStronglyUniform_comm, isStronglyUniform_empty_left]

end OrderedRing

end StronglyUniform

/-! ### Section 2: Strongly Uniform Subset Extraction and Odd-Path Embedding -/

section StronglyUniformPath

private lemma card_le_card_erase_add_one {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    #S ≤ #(S.erase x) + 1 := by
  by_cases hx : x ∈ S
  · rw [card_erase_of_mem hx]; omega
  · rw [erase_eq_of_notMem hx]; omega

private lemma card_interedges_comm {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (A B : Finset α) : #(G.interedges B A) = #(G.interedges A B) :=
  card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by simp only [mem_interedges_iff] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp ↦ by
      simp only [mem_interedges_iff] at hp
      exact ⟨(p.2, p.1), by simp only [mem_interedges_iff]; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩, rfl⟩)

private lemma card_interedges_eq_sum_neighborFinset {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] [G.LocallyFinite] (A B : Finset α) :
    #(G.interedges A B) = ∑ v ∈ A, #(G.neighborFinset v ∩ B) := by
  let f : α → α ↪ α × α := fun v ↦ ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have heq : G.interedges A B = A.biUnion fun v ↦ (G.neighborFinset v ∩ B).map (f v) := by
    ext ⟨v, w⟩
    simp only [f, mem_interedges_iff, mem_biUnion, mem_map, mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨hv, hw, hvw⟩ ↦ ⟨v, hv, w, ⟨hvw, hw⟩, rfl⟩,
      fun ⟨_, hu, _, ⟨huw, hw'⟩, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hu, hw', huw⟩⟩
  rw [heq, card_biUnion]
  · exact sum_congr rfl fun v _ ↦ card_map _
  · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb; simp only [f, mem_map] at ha hb
    obtain ⟨_, _, ha_eq⟩ := ha; obtain ⟨_, _, hb_eq⟩ := hb
    exact huv ((Prod.mk.inj ha_eq).1.trans (Prod.mk.inj hb_eq).1.symm)

private lemma exists_good_neighbor_of_isUniform {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {s t A B : Finset α}
    (hu : G.IsUniform ε s t) (hA : A ⊆ t) (hB : B ⊆ s)
    (hA_card : (#t : ℝ) * ε ≤ #A) (hB_card : (#s : ℝ) * ε ≤ #B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) :
    ∃ y ∈ A, ((G.edgeDensity s t : ℝ) - ε) * #B ≤ #(G.neighborFinset y ∩ B) := by
  by_contra! hbad
  have hsum : (#(G.interedges B A) : ℝ) < (#B : ℝ) * #A * ((G.edgeDensity s t : ℝ) - ε) := by
    rw [card_interedges_comm, card_interedges_eq_sum_neighborFinset, Nat.cast_sum]
    have hlt := sum_lt_sum_of_nonempty hA_ne fun y hy ↦ hbad y hy
    have hconst : ∑ _y ∈ A, ((G.edgeDensity s t : ℝ) - ε) * #B =
        (#B : ℝ) * #A * ((G.edgeDensity s t : ℝ) - ε) := by rw [sum_const, nsmul_eq_mul]; ring
    linarith
  have hBA_pos : (0 : ℝ) < (#B : ℝ) * #A :=
    mul_pos (Nat.cast_pos.mpr hB_ne.card_pos) (Nat.cast_pos.mpr hA_ne.card_pos)
  rw [← G.card_mul_card_mul_edgeDensity_real B A] at hsum
  have hdens : (G.edgeDensity B A : ℝ) < (G.edgeDensity s t : ℝ) - ε := by nlinarith
  have habs := hu hB hA hB_card hA_card; rw [abs_sub_lt_iff] at habs; linarith

private lemma exists_adj_of_isUniform {α : Type*} {G : SimpleGraph α} [DecidableRel G.Adj]
    {ε : ℝ} {s t B A : Finset α} (hu : G.IsUniform ε s t) (hB : B ⊆ s) (hA : A ⊆ t)
    (hB_card : (#s : ℝ) * ε ≤ #B) (hA_card : (#t : ℝ) * ε ≤ #A)
    (hd : ε < (G.edgeDensity s t : ℝ)) : ∃ x ∈ B, ∃ y ∈ A, G.Adj x y := by
  have habs := hu hB hA hB_card hA_card; rw [abs_sub_lt_iff] at habs
  have hpos : (0 : ℝ) < G.edgeDensity B A := by linarith
  have hne : (G.interedges B A).Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [edgeDensity_def, hem, card_empty] at hpos; simp at hpos
  obtain ⟨⟨x, y⟩, hxy⟩ := hne; rw [mem_interedges_iff] at hxy; exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2⟩

private lemma exists_isStronglyUniform_subset_bad_card {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε d : ℝ} {s t : Finset α}
    (hε : 0 < ε) (hεd : ε < d / 100) (hu : G.IsUniform ε s t)
    (hd : (G.edgeDensity s t : ℝ) = d) :
    (#(s.filter fun v ↦ (#(G.neighborFinset v ∩ t) : ℝ) < (d - ε) * #t) : ℝ) < #s * ε := by
  set B := s.filter fun v ↦ (#(G.neighborFinset v ∩ t) : ℝ) < (d - ε) * #t
  have hd_le1 : d ≤ 1 := hd ▸ mod_cast G.edgeDensity_le_one s t
  have hε1 : ε ≤ 1 := by linarith
  have ht_pos : 0 < #t := Nat.pos_of_ne_zero fun h ↦ by
    rw [card_eq_zero.mp h, edgeDensity_empty_right] at hd; norm_num at hd; linarith
  by_contra! hB
  have hs_pos : 0 < #s := Nat.pos_of_ne_zero fun h ↦ by
    rw [card_eq_zero.mp h, edgeDensity_empty_left] at hd; norm_num at hd; linarith
  have hB_pos : 0 < #B := Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hs_pos) hε).trans_le hB)
  have habs := hu (filter_subset _ _) Subset.rfl hB
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hε1)
  have hsum : (#(G.interedges B t) : ℝ) < #B * #t * (d - ε) := by
    rw [card_interedges_eq_sum_neighborFinset, Nat.cast_sum]
    have hlt := sum_lt_sum_of_nonempty (card_pos.mp hB_pos) fun v hv ↦ (mem_filter.mp hv).2
    have hconst : ∑ _v ∈ B, (d - ε) * #t = #B * #t * (d - ε) := by
      rw [sum_const, nsmul_eq_mul]; ring
    linarith
  have hBt_pos : (0 : ℝ) < #B * #t :=
    mul_pos (Nat.cast_pos.mpr hB_pos) (Nat.cast_pos.mpr ht_pos)
  rw [← G.card_mul_card_mul_edgeDensity_real B t] at hsum
  have hdens : (G.edgeDensity B t : ℝ) < d - ε := by nlinarith
  rw [hd, abs_sub_lt_iff] at habs; linarith

private lemma stronglyUniform_subset_deg_side {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε d : ℝ} {s t s' t' : Finset α} {v : α}
    (hεd : ε < d / 100) (ht'_sub : t' ⊆ t)
    (hbad_t : (#(t.filter fun w ↦ (#(G.neighborFinset w ∩ s) : ℝ) < (d - ε) * #s) : ℝ) <
      #t * ε)
    (ht'_def : ∀ w ∈ t, w ∈ t' ↔ (d - ε) * #s ≤ (#(G.neighborFinset w ∩ s) : ℝ))
    (hdens_ub : (G.edgeDensity s' t' : ℝ) ≤ d + ε)
    (hv_deg : (d - ε) * #t ≤ (#(G.neighborFinset v ∩ t) : ℝ)) :
    (G.edgeDensity s' t' : ℝ) * #t' / 10 ≤ #(G.neighborFinset v ∩ t') := by
  let Bt := t.filter fun w ↦ (#(G.neighborFinset w ∩ s) : ℝ) < (d - ε) * #s
  have hcov : G.neighborFinset v ∩ t ⊆ (G.neighborFinset v ∩ t') ∪ Bt := by
    intro w hw; rw [mem_inter] at hw; rw [mem_union, mem_inter, mem_filter]
    by_cases hw_deg : (d - ε) * #s ≤ (#(G.neighborFinset w ∩ s) : ℝ)
    · exact .inl ⟨hw.1, (ht'_def w hw.2).mpr hw_deg⟩
    · exact .inr ⟨hw.2, lt_of_not_ge hw_deg⟩
  have hle_r : (#(G.neighborFinset v ∩ t) : ℝ) ≤ #(G.neighborFinset v ∩ t') + #Bt := by
    exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
  have ht'_le : (#t' : ℝ) ≤ #t := Nat.cast_le.mpr (card_le_card ht'_sub)
  have hdens_nn : (0 : ℝ) ≤ G.edgeDensity s' t' := mod_cast G.edgeDensity_nonneg s' t'
  have hd_nn : 0 ≤ d + ε := by linarith
  have hstep1 : (G.edgeDensity s' t' : ℝ) * #t' / 10 ≤ (d + ε) * #t / 10 := by gcongr
  have hstep2 : (d + ε) * #t / 10 ≤ (d - 2 * ε) * #t := by
    have hcoef : (d + ε) / 10 ≤ d - 2 * ε := by linarith
    calc (d + ε) * #t / 10 = ((d + ε) / 10) * #t := by ring
      _ ≤ (d - 2 * ε) * #t := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  linarith

/-- **Extraction of a strongly uniform pair.** Given `0 < ε < d / 100` and a disjoint `ε`-uniform
pair `(s, t)` of edge density `d`, removing the low-degree vertices from both parts produces
`s' ⊆ s` and `t' ⊆ t` with `#s' ≥ (1 - 2 * ε) * #s`, `#t' ≥ (1 - 2 * ε) * #t`,
`|d_G(s', t') - d| < ε`, and `G.IsStronglyUniform (2 * ε) s' t'`. -/
theorem exists_isStronglyUniform_subset {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] [G.LocallyFinite]
    {ε d : ℝ} {s t : Finset α}
    (hε : 0 < ε) (hεd : ε < d / 100) (hdisj : Disjoint s t)
    (hu : G.IsUniform ε s t) (hd : (G.edgeDensity s t : ℝ) = d) :
    ∃ s' ⊆ s, ∃ t' ⊆ t,
      (1 - 2 * ε) * #s ≤ #s' ∧ (1 - 2 * ε) * #t ≤ #t' ∧
      |(G.edgeDensity s' t' : ℝ) - d| < ε ∧ G.IsStronglyUniform (2 * ε) s' t' := by
  have hd_le1 : d ≤ 1 := hd ▸ mod_cast G.edgeDensity_le_one s t
  have hε100 : ε < 1 / 100 := by linarith
  let s' : Finset α := s.filter fun v ↦ (d - ε) * #t ≤ #(G.neighborFinset v ∩ t)
  let t' : Finset α := t.filter fun w ↦ (d - ε) * #s ≤ #(G.neighborFinset w ∩ s)
  let Bs : Finset α := s.filter fun v ↦ (#(G.neighborFinset v ∩ t) : ℝ) < (d - ε) * #t
  let Bt : Finset α := t.filter fun w ↦ (#(G.neighborFinset w ∩ s) : ℝ) < (d - ε) * #s
  have hBs_lt : (#Bs : ℝ) < #s * ε := exists_isStronglyUniform_subset_bad_card hε hεd hu hd
  have hBt_lt : (#Bt : ℝ) < #t * ε :=
    exists_isStronglyUniform_subset_bad_card hε hεd hu.symm (by rw [G.edgeDensity_comm]; exact hd)
  have hs'_split : #s' + #Bs = #s := by
    simpa only [Bs, not_le] using card_filter_add_card_filter_not (s := s)
      (fun v ↦ (d - ε) * #t ≤ (#(G.neighborFinset v ∩ t) : ℝ))
  have ht'_split : #t' + #Bt = #t := by
    simpa only [Bt, not_le] using card_filter_add_card_filter_not (s := t)
      (fun w ↦ (d - ε) * #s ≤ (#(G.neighborFinset w ∩ s) : ℝ))
  have hs'_gt : (1 - ε) * #s < #s' := by
    have : (#s' : ℝ) + #Bs = #s := by exact_mod_cast hs'_split
    linarith
  have ht'_gt : (1 - ε) * #t < #t' := by
    have : (#t' : ℝ) + #Bt = #t := by exact_mod_cast ht'_split
    linarith
  have hs'_ge2 : (1 - 2 * ε) * #s ≤ #s' := by nlinarith [Nat.cast_nonneg (α := ℝ) #s]
  have ht'_ge2 : (1 - 2 * ε) * #t ≤ #t' := by nlinarith [Nat.cast_nonneg (α := ℝ) #t]
  have hs'_eps : (#s : ℝ) * ε ≤ #s' := by nlinarith [Nat.cast_nonneg (α := ℝ) #s]
  have ht'_eps : (#t : ℝ) * ε ≤ #t' := by nlinarith [Nat.cast_nonneg (α := ℝ) #t]
  have hdens : |(G.edgeDensity s' t' : ℝ) - d| < ε := by
    simpa [hd] using hu (filter_subset _ _) (filter_subset _ _) hs'_eps ht'_eps
  have hdens_ub : (G.edgeDensity s' t' : ℝ) ≤ d + ε := by linarith [(abs_sub_lt_iff.mp hdens).1]
  have hdens_ub' : (G.edgeDensity t' s' : ℝ) ≤ d + ε := by rw [G.edgeDensity_comm]; exact hdens_ub
  have hu' : G.IsUniform (2 * ε) s' t' := by
    intro s'' hs'' t'' ht'' hs''_card ht''_card
    have hs''_eps : (#s : ℝ) * ε ≤ #s'' := by
      have h1 : ε ≤ (1 - ε) * (2 * ε) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) #s]
    have ht''_eps : (#t : ℝ) * ε ≤ #t'' := by
      have h1 : ε ≤ (1 - ε) * (2 * ε) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) #t]
    have h1 := hu (hs''.trans (filter_subset _ _)) (ht''.trans (filter_subset _ _))
      hs''_eps ht''_eps
    have h2 := hu (filter_subset _ _) (filter_subset _ _) hs'_eps ht'_eps
    calc |(G.edgeDensity s'' t'' : ℝ) - G.edgeDensity s' t'|
        = |((G.edgeDensity s'' t'' : ℝ) - G.edgeDensity s t) -
            ((G.edgeDensity s' t' : ℝ) - G.edgeDensity s t)| := by ring_nf
      _ ≤ |(G.edgeDensity s'' t'' : ℝ) - G.edgeDensity s t| +
            |(G.edgeDensity s' t' : ℝ) - G.edgeDensity s t| := abs_sub _ _
      _ < ε + ε := add_lt_add h1 h2
      _ = 2 * ε := by ring
  refine ⟨s', filter_subset _ _, t', filter_subset _ _, hs'_ge2, ht'_ge2, hdens,
    ⟨hdisj.mono (filter_subset _ _) (filter_subset _ _), hu', ?_, ?_⟩⟩
  · intro v hv
    exact stronglyUniform_subset_deg_side hεd (filter_subset _ _) hBt_lt
      (fun w hw ↦ by simp [t', hw]) hdens_ub (mem_filter.mp hv).2
  · intro w hw
    rw [G.edgeDensity_comm]
    exact stronglyUniform_subset_deg_side hεd (filter_subset _ _) hBs_lt
      (fun v hv ↦ by simp [s', hv]) hdens_ub' (mem_filter.mp hw).2

private lemma exists_good_neighbor_dense {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε d : ℝ} {s t A' T_next : Finset α}
    (hε : 0 < ε) (hεd : ε < d / 100) (hd_dense : 1 - 3 * ε < d)
    (hu : G.IsUniform ε s t) (hd : (G.edgeDensity s t : ℝ) = d)
    (hA' : A' ⊆ s) (hT : T_next ⊆ t)
    (hA'_size : (1 - 4 * ε) * ε * #s ≤ #A') (hT_size : 2 * ε * #t ≤ #T_next)
    (hs_large : ⌈20 / ε⌉₊ ≤ #s) :
    ∃ x ∈ A', ε * #t ≤ #(G.neighborFinset x ∩ T_next) := by
  have hd_le1 : d ≤ 1 := hd ▸ mod_cast G.edgeDensity_le_one s t
  have hε100 : ε < 1 / 100 := by linarith
  have hs_pos : 0 < #s := lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) hs_large
  have ht_pos : 0 < #t := by
    by_contra ht0
    have hte : t = ∅ := card_eq_zero.mp (by omega)
    rw [hte, edgeDensity_empty_right] at hd; norm_num at hd; linarith
  have hT_pos : 0 < #T_next := by
    have ht_r : (0 : ℝ) < 2 * ε * #t := mul_pos (by positivity) (Nat.cast_pos.mpr ht_pos)
    exact Nat.cast_pos.mp (ht_r.trans_le hT_size)
  by_cases hbig : (#s : ℝ) * ε ≤ #A'
  · have hT_eps : (#t : ℝ) * ε ≤ #T_next := by nlinarith [Nat.cast_nonneg (α := ℝ) #t]
    have hA'_pos : 0 < #A' := Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hs_pos) hε).trans_le hbig)
    obtain ⟨x, hxA, hxdeg⟩ := exists_good_neighbor_of_isUniform hu.symm hA' hT
      hbig hT_eps (card_pos.mp hA'_pos) (card_pos.mp hT_pos)
    rw [edgeDensity_comm, hd] at hxdeg
    have h1 : ε * #t ≤ (d - ε) * #T_next := by nlinarith [Nat.cast_nonneg (α := ℝ) #t]
    exact ⟨x, hxA, h1.trans hxdeg⟩
  · push Not at hbig
    by_contra! hbad
    set k_target : ℕ := ⌈ε * #s⌉₊
    have hs_r : 20 / ε ≤ #s := Nat.ceil_le.mp hs_large
    have h20 : (20 : ℝ) ≤ ε * #s := by rw [div_le_iff₀ hε] at hs_r; linarith
    have hk_lt : (k_target : ℝ) < ε * #s + 1 := Nat.ceil_lt_add_one (by positivity)
    have hA'_lt_k : #A' < k_target := by
      exact_mod_cast (by linarith [Nat.le_ceil (ε * #s)] : (#A' : ℝ) < k_target)
    have hk_le_s : k_target ≤ #s := by exact_mod_cast (show (k_target : ℝ) ≤ #s by nlinarith)
    have hrem_ge : k_target - #A' ≤ #(s \ A') := by rw [card_sdiff_of_subset hA']; omega
    obtain ⟨C, hC_sub, hC_card⟩ := exists_subset_card_eq hrem_ge
    have hCA'_disj : Disjoint A' C := disjoint_sdiff_self_right.mono_right hC_sub
    set s' := A' ∪ C
    have hs'_card : #s' = k_target := by rw [card_union_of_disjoint hCA'_disj, hC_card]; omega
    have hs'_eps : (#s : ℝ) * ε ≤ #s' := by rw [hs'_card, mul_comm]; exact Nat.le_ceil _
    have hT_eps : (#t : ℝ) * ε ≤ #T_next := by nlinarith [Nat.cast_nonneg (α := ℝ) #t]
    have habs := hu (union_subset hA' (hC_sub.trans sdiff_subset)) hT hs'_eps hT_eps
    have hdens_lb : d - ε < (G.edgeDensity s' T_next : ℝ) := by
      rw [hd, abs_sub_lt_iff] at habs; linarith
    have hC_ub : (#C : ℝ) ≤ 0.1 * #s' := by
      have h4 : (#C : ℝ) = (k_target : ℝ) - #A' := by rw [hC_card, Nat.cast_sub hA'_lt_k.le]
      have h5 : (0.96 : ℝ) * (ε * #s) ≤ #A' := by nlinarith [Nat.cast_nonneg (α := ℝ) #s]
      have h6 : (ε * #s : ℝ) ≤ #s' := by rw [hs'_card]; exact Nat.le_ceil _
      linarith
    have hinter_ub : (#(G.interedges s' T_next) : ℝ) ≤ (#A' / 2 + #C) * #T_next := by
      have hsplit : G.interedges s' T_next = G.interedges A' T_next ∪ G.interedges C T_next := by
        ext ⟨x, y⟩; simp only [s', mem_interedges_iff, mem_union]; tauto
      have hle_u : (#(G.interedges s' T_next) : ℝ) ≤
          #(G.interedges A' T_next) + #(G.interedges C T_next) := by
        exact_mod_cast (hsplit ▸ card_union_le _ _)
      have hA_edges : (#(G.interedges A' T_next) : ℝ) ≤ #A' * (ε * #t) := by
        rw [card_interedges_eq_sum_neighborFinset, Nat.cast_sum]
        calc ∑ x ∈ A', (#(G.neighborFinset x ∩ T_next) : ℝ)
            ≤ ∑ _x ∈ A', (ε * #t) := sum_le_sum fun x hx ↦ (hbad x hx).le
          _ = #A' * (ε * #t) := by rw [sum_const, nsmul_eq_mul]
      have hC_edges : (#(G.interedges C T_next) : ℝ) ≤ #C * #T_next := by
        exact_mod_cast G.card_interedges_le_mul C T_next
      have h_et : ε * #t ≤ #T_next / 2 := by linarith
      have hA_half : (#A' : ℝ) * (ε * #t) ≤ (#A' / 2) * #T_next :=
        (mul_le_mul_of_nonneg_left h_et (Nat.cast_nonneg _)).trans_eq (by ring)
      linarith
    have hs'_pos : 0 < #s' := by
      rw [hs'_card]; exact Nat.ceil_pos.mpr (mul_pos hε (Nat.cast_pos.mpr hs_pos))
    have hs'T_pos : (0 : ℝ) < #s' * #T_next :=
      mul_pos (Nat.cast_pos.mpr hs'_pos) (Nat.cast_pos.mpr hT_pos)
    have hs'_eq : (#A' : ℝ) + #C = #s' := by exact_mod_cast (card_union_of_disjoint hCA'_disj).symm
    have hdens_ub : (G.edgeDensity s' T_next : ℝ) ≤ 0.55 := by
      rw [← G.card_mul_card_mul_edgeDensity_real s' T_next] at hinter_ub
      have : ((#A' : ℝ) / 2 + #C) * #T_next ≤ (0.55 * #s') * #T_next :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      nlinarith
    linarith

private lemma stronglyUniform_extend_step {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε d : ℝ} {s t R_s : Finset α} {v₁ v₂ u : α} {X Y : Finset α}
    {m r : ℕ} (hε : 0 < ε) (hεd : ε < d / 100)
    (hsu : G.IsStronglyUniform ε s t) (hd : (G.edgeDensity s t : ℝ) = d)
    (hs_n2 : ⌈20 / ε⌉₊ ≤ #s) (hs_pos : 0 < #s) (ht_pos : 0 < #t)
    (hR_s_s : R_s ⊆ s) (hR_s_ub : (#R_s : ℝ) < ε * #s + 1)
    (hs_m_rem : (2 * ε / d) * #s + 1 / 2 ≤ (#s : ℝ) - m)
    (ht_m_rem : (2 * ε / d) * #t + 1 / 2 ≤ (#t : ℝ) - m)
    (hv₂ : v₂ ∈ t) (hm_ge1 : 1 ≤ m) (hrm : r + 1 ≤ m - 1)
    (hXs : X ⊆ s \ R_s) (hYt : Y ⊆ t.erase v₂) (hXcard : #X = r + 1) (hYcard : #Y = r)
    (p : G.Walk v₁ u) (hp_path : p.IsPath) (hp_len : p.length = 2 * r)
    (hp_sup : ∀ z ∈ p.support, z ∈ X ∨ z ∈ Y)
    (hu_deg : ε * #t ≤ #(G.neighborFinset u ∩ (t \ insert v₂ Y))) :
    ∃ (u' : α) (X' Y' : Finset α) (p' : G.Walk v₁ u'),
      u' ∈ X' ∧ X' ⊆ s \ R_s ∧ Y' ⊆ t.erase v₂ ∧ #X' = r + 2 ∧ #Y' = r + 1 ∧
      p'.IsPath ∧ p'.length = 2 * (r + 1) ∧ (∀ z ∈ p'.support, z ∈ X' ∨ z ∈ Y') ∧
      ε * #t ≤ #(G.neighborFinset u' ∩ (t \ insert v₂ Y')) := by
  have hd_pos : 0 < d := by linarith only [hε, hεd]
  have hd_le1 : d ≤ 1 := hd ▸ mod_cast G.edgeDensity_le_one s t
  have hε100 : ε < 1 / 100 := by linarith only [hεd, hd_le1]
  have hd_sub_nn : 0 ≤ d - ε := by linarith only [hε, hεd]
  let T_avail := t \ insert v₂ Y
  let S_avail := s \ (R_s ∪ X)
  have hS_avail_size : (2 * ε / d - ε) * #s ≤ #S_avail := by
    have hsub : R_s ∪ X ⊆ s := union_subset hR_s_s (hXs.trans sdiff_subset)
    have h_cast : (#S_avail : ℝ) = (#s : ℝ) - #(R_s ∪ X) := by
      rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    have hu_le_r : (#(R_s ∪ X) : ℝ) ≤ #R_s + #X := by exact_mod_cast card_union_le R_s X
    have hX_le : (#X : ℝ) ≤ m - 1 := by
      rw [hXcard]
      have hm1 : ((r + 1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : r + 1 + 1 ≤ m)
      linarith only [hm1]
    linarith only [h_cast, hu_le_r, hR_s_ub, hX_le, hs_m_rem]
  have hS_avail_eps : (#s : ℝ) * ε ≤ #S_avail := by
    have h2d : 2 * ε ≤ 2 * ε / d := (le_div_iff₀ hd_pos).mpr
      (mul_le_of_le_one_right (by positivity) hd_le1)
    have h_le : ε ≤ 2 * ε / d - ε := by linarith only [h2d]
    have h1 : ε * #s ≤ (2 * ε / d - ε) * #s := mul_le_mul_of_nonneg_right h_le (Nat.cast_nonneg _)
    linarith only [h1, hS_avail_size]
  have hS_avail_ne : S_avail.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hs_pos) hε).trans_le hS_avail_eps))
  have hT_avail_ne : (G.neighborFinset u ∩ T_avail).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((mul_pos hε (Nat.cast_pos.mpr ht_pos)).trans_le hu_deg))
  obtain ⟨y, hy_mem, hy_deg⟩ := exists_good_neighbor_of_isUniform hsu.isUniform
    (inter_subset_right.trans sdiff_subset) sdiff_subset
    (by rw [mul_comm]; exact hu_deg) hS_avail_eps hT_avail_ne hS_avail_ne
  rw [hd] at hy_deg
  have hy_adj : G.Adj u y := (mem_neighborFinset G u y).mp (mem_inter.mp hy_mem).1
  have hy_T : y ∈ T_avail := (mem_inter.mp hy_mem).2
  have hy_t : y ∈ t := sdiff_subset hy_T
  have hy_not_v₂Y : y ∉ insert v₂ Y := (mem_sdiff.mp hy_T).2
  have hy_not_Y : y ∉ Y := fun h ↦ hy_not_v₂Y (mem_insert_of_mem h)
  have hy_ne_v₂ : y ≠ v₂ := fun h ↦ hy_not_v₂Y (mem_insert.mpr (.inl h))
  let Y' := insert y Y
  let T_next := t \ insert v₂ Y'
  have hT_next_size : (2 * ε / d) * #t ≤ #T_next := by
    have hsub : insert v₂ Y' ⊆ t :=
      insert_subset_iff.mpr ⟨hv₂, insert_subset_iff.mpr ⟨hy_t, hYt.trans (erase_subset _ _)⟩⟩
    have hY'c : #Y' ≤ #Y + 1 := card_insert_le y Y
    have hv₂c : #(insert v₂ Y') ≤ #Y' + 1 := card_insert_le v₂ Y'
    have hle_m : (#(insert v₂ Y') : ℝ) ≤ m := by exact_mod_cast (by omega : #(insert v₂ Y') ≤ m)
    have hcast : (#T_next : ℝ) = (#t : ℝ) - #(insert v₂ Y') := by
      rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    linarith only [hcast, hle_m, ht_m_rem]
  have hT_next_2eps : 2 * ε * #t ≤ #T_next := by
    have h2d : 2 * ε ≤ 2 * ε / d := (le_div_iff₀ hd_pos).mpr
      (mul_le_of_le_one_right (by positivity) hd_le1)
    have h1 : 2 * ε * #t ≤ (2 * ε / d) * #t := mul_le_mul_of_nonneg_right h2d (Nat.cast_nonneg _)
    linarith only [h1, hT_next_size]
  have hT_next_eps : (#t : ℝ) * ε ≤ #T_next := by
    have h1 : ε * #t ≤ 2 * ε * #t := by nlinarith only [hε, Nat.cast_nonneg (α := ℝ) #t]
    linarith only [h1, hT_next_2eps]
  have hT_next_ne : T_next.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr ht_pos) hε).trans_le hT_next_eps))
  have hx'_ex : ∃ x' ∈ G.neighborFinset y ∩ S_avail,
      ε * #t ≤ #(G.neighborFinset x' ∩ T_next) := by
    by_cases hd_case : d ≤ 1 - 3 * ε
    · have hcoef : 1 ≤ (d - ε) * (2 / d - 1) := by
        have hpos_num : 0 ≤ d * (1 - d) - (2 - d) * ε := by
          by_cases hd34 : d ≤ 3 / 4 <;> nlinarith only [hd_pos, hd_le1, hε, hεd, hd_case, hd34]
        have heq : (d - ε) * (2 / d - 1) - 1 = (d * (1 - d) - (2 - d) * ε) / d := by
          field_simp; ring
        linarith only [div_nonneg hpos_num hd_pos.le, heq]
      have hyS_eps : (#s : ℝ) * ε ≤ #(G.neighborFinset y ∩ S_avail) := by
        have h2 : ε ≤ (d - ε) * (2 * ε / d - ε) := by
          have h2' : 1 * ε ≤ (d - ε) * (2 / d - 1) * ε := mul_le_mul_of_nonneg_right hcoef hε.le
          linarith only [h2', show (d - ε) * (2 * ε / d - ε) = (d - ε) * (2 / d - 1) * ε by ring]
        calc (#s : ℝ) * ε = ε * #s := by ring
          _ ≤ (d - ε) * (2 * ε / d - ε) * #s := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
          _ = (d - ε) * ((2 * ε / d - ε) * #s) := by ring
          _ ≤ (d - ε) * #S_avail := mul_le_mul_of_nonneg_left hS_avail_size hd_sub_nn
          _ ≤ #(G.neighborFinset y ∩ S_avail) := hy_deg
      have hyS_ne : (G.neighborFinset y ∩ S_avail).Nonempty :=
        card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hs_pos) hε).trans_le hyS_eps))
      obtain ⟨x', hx'_mem, hx'_deg⟩ := exists_good_neighbor_of_isUniform hsu.isUniform.symm
        (inter_subset_right.trans sdiff_subset) sdiff_subset hyS_eps hT_next_eps hyS_ne hT_next_ne
      rw [edgeDensity_comm, hd] at hx'_deg
      have h1 : ε * #t ≤ (d - ε) * #T_next := by
        have hcoef2 : 1 ≤ (d - ε) * (2 / d) := by
          have heq : (d - ε) * (2 / d) = 2 - 2 * ε / d := by field_simp
          have h2ed : 2 * ε / d ≤ 1 := (div_le_one hd_pos).mpr (by linarith only [hεd, hd_pos])
          linarith only [heq, h2ed]
        calc ε * #t ≤ ((d - ε) * (2 / d)) * (ε * #t) := le_mul_of_one_le_left (by positivity) hcoef2
          _ = (d - ε) * ((2 * ε / d) * #t) := by ring
          _ ≤ (d - ε) * #T_next := mul_le_mul_of_nonneg_left hT_next_size hd_sub_nn
      exact ⟨x', hx'_mem, h1.trans hx'_deg⟩
    · have hd_dense : 1 - 3 * ε < d := lt_of_not_ge hd_case
      have hyS_size : (1 - 4 * ε) * ε * #s ≤ #(G.neighborFinset y ∩ S_avail) := by
        have h2d : ε ≤ 2 * ε / d - ε := by
          have : 2 * ε ≤ 2 * ε / d := (le_div_iff₀ hd_pos).mpr
            (mul_le_of_le_one_right (by positivity) hd_le1)
          linarith only [this]
        have h_le : (1 - 4 * ε) * ε ≤ (d - ε) * (2 * ε / d - ε) :=
          mul_le_mul (by linarith only [hd_dense]) h2d hε.le hd_sub_nn
        calc (1 - 4 * ε) * ε * #s ≤ (d - ε) * (2 * ε / d - ε) * #s :=
              mul_le_mul_of_nonneg_right h_le (Nat.cast_nonneg _)
          _ = (d - ε) * ((2 * ε / d - ε) * #s) := by ring
          _ ≤ (d - ε) * #S_avail := mul_le_mul_of_nonneg_left hS_avail_size hd_sub_nn
          _ ≤ #(G.neighborFinset y ∩ S_avail) := hy_deg
      exact exists_good_neighbor_dense hε hεd hd_dense hsu.isUniform hd
        (inter_subset_right.trans sdiff_subset) sdiff_subset hyS_size hT_next_2eps hs_n2
  obtain ⟨x', hx'_mem, hx'_deg⟩ := hx'_ex
  have hx'_adj : G.Adj y x' := (mem_neighborFinset G y x').mp (mem_inter.mp hx'_mem).1
  have hx'_S : x' ∈ S_avail := (mem_inter.mp hx'_mem).2
  have hx'_s : x' ∈ s := (mem_sdiff.mp hx'_S).1
  have hx'_not_RX : x' ∉ R_s ∪ X := (mem_sdiff.mp hx'_S).2
  have hx'_not_R : x' ∉ R_s := fun h ↦ hx'_not_RX (mem_union_left _ h)
  have hx'_not_X : x' ∉ X := fun h ↦ hx'_not_RX (mem_union_right _ h)
  have hy_not_p : y ∉ p.support := fun h ↦ by
    rcases hp_sup y h with hyX | hyY
    · exact (Finset.disjoint_left.mp hsu.disjoint) (mem_sdiff.mp (hXs hyX)).1 hy_t
    · exact hy_not_Y hyY
  have hp1 : (p.concat hy_adj).IsPath := hp_path.concat hy_not_p hy_adj
  have hx'_not_p1 : x' ∉ (p.concat hy_adj).support := fun h ↦ by
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
    rcases h with hx'p | rfl
    · rcases hp_sup x' hx'p with hx'X | hx'Y
      · exact hx'_not_X hx'X
      · exact (Finset.disjoint_left.mp hsu.disjoint) hx'_s (erase_subset _ _ (hYt hx'Y))
    · exact (Finset.disjoint_left.mp hsu.disjoint) hx'_s hy_t
  refine ⟨x', insert x' X, Y', (p.concat hy_adj).concat hx'_adj, mem_insert_self x' X,
    insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hx'_s, hx'_not_R⟩, hXs⟩,
    insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hy_ne_v₂, hy_t⟩, hYt⟩,
    by rw [card_insert_of_notMem hx'_not_X, hXcard],
    by rw [card_insert_of_notMem hy_not_Y, hYcard],
    hp1.concat hx'_not_p1 hx'_adj, by simp [hp_len]; ring, ?_, hx'_deg⟩
  intro z hz
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with (hzp | rfl) | rfl
  · rcases hp_sup z hzp with hzX | hzY
    · exact .inl (mem_insert_of_mem hzX)
    · exact .inr (mem_insert_of_mem hzY)
  · exact .inr (mem_insert_self z Y)
  · exact .inl (mem_insert_self z X)

/-- **Odd-length path embedding with uniform density lower bound.** For every `0 < ε < d₀ / 100`
there exists `n' : ℕ` (depending only on `ε, d₀`) such that in any locally finite simple graph `G`,
any strongly `ε`-uniform pair `(s, t)` with `d₀ ≤ (G.edgeDensity s t : ℝ)` and `#s, #t ≥ n'`, any
`v₁ ∈ s` and `v₂ ∈ t`, and any odd `k` with `3 ≤ k ≤ 2 * (1 - 2 * ε / d₀) * min #s #t`, there is a
path `p` from `v₁` to `v₂` in `G` of length `k` supported in `s ∪ t`. -/
theorem exists_walk_isPath_of_isStronglyUniform_le {ε d₀ : ℝ} (hε : 0 < ε) (hεd₀ : ε < d₀ / 100) :
    ∃ n' : ℕ, ∀ {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      [G.LocallyFinite] {s t : Finset α},
      G.IsStronglyUniform ε s t → d₀ ≤ (G.edgeDensity s t : ℝ) →
      n' ≤ #s → n' ≤ #t → ∀ {v₁ v₂ : α}, v₁ ∈ s → v₂ ∈ t →
      ∀ {k : ℕ}, Odd k → 3 ≤ k → (k : ℝ) ≤ 2 * (1 - 2 * ε / d₀) * min #s #t →
      ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = k ∧ ∀ z ∈ p.support, z ∈ s ∪ t := by
  have hd₀_pos : 0 < d₀ := by linarith
  have hde₀_pos : 0 < d₀ / 10 - ε := by linarith
  refine ⟨max ⌈2 / (d₀ / 10 - ε)⌉₊ ⌈20 / ε⌉₊, ?_⟩
  intro α _ G _ _ s t hsu hd_ge hs_n' ht_n' v₁ v₂ hv₁ hv₂ k hk_odd hk3 hkub₀
  set d : ℝ := (G.edgeDensity s t : ℝ)
  have hd : (G.edgeDensity s t : ℝ) = d := rfl
  have hεd : ε < d / 100 := by linarith
  have hd_pos : 0 < d := by linarith
  have hde_pos : 0 < d / 10 - ε := by linarith
  have hdiv_le : 2 / (d / 10 - ε) ≤ 2 / (d₀ / 10 - ε) :=
    div_le_div_of_nonneg_left (by norm_num) hde₀_pos (by linarith)
  have hs_de : 2 ≤ (d / 10 - ε) * #s :=
    (div_le_iff₀' hde_pos).mp (hdiv_le.trans (Nat.ceil_le.mp ((le_max_left _ _).trans hs_n')))
  have ht_de : 2 ≤ (d / 10 - ε) * #t :=
    (div_le_iff₀' hde_pos).mp (hdiv_le.trans (Nat.ceil_le.mp ((le_max_left _ _).trans ht_n')))
  have hs_n2 : ⌈20 / ε⌉₊ ≤ #s := (le_max_right _ _).trans hs_n'
  have hs_pos : 0 < #s := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs_de; linarith
  have ht_pos : 0 < #t := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ht_de; linarith
  have hkub : (k : ℝ) ≤ 2 * (1 - 2 * ε / d) * min #s #t := by
    have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * ε) hd₀_pos hd_ge
    exact hkub₀.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  obtain ⟨m, rfl⟩ := hk_odd
  have hm_ge1 : 1 ≤ m := by omega
  have h2ed_le : 2 * ε / d ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
  have hm_s : (m : ℝ) + 1 / 2 ≤ (1 - 2 * ε / d) * #s := by
    have h1 := hkub.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_left #s #t)) (by linarith))
    push_cast at h1; linarith
  have hm_t : (m : ℝ) + 1 / 2 ≤ (1 - 2 * ε / d) * #t := by
    have h1 := hkub.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_right #s #t)) (by linarith))
    push_cast at h1; linarith
  have hs_m_rem : (2 * ε / d) * #s + 1 / 2 ≤ (#s : ℝ) - m := by linarith
  have ht_m_rem : (2 * ε / d) * #t + 1 / 2 ≤ (#t : ℝ) - m := by linarith
  set R_cand := (G.neighborFinset v₂ ∩ s).erase v₁
  have hR_cand_card : (⌈ε * #s⌉₊ : ℝ) ≤ #R_cand := by
    have hv₂_deg := hsu.card_neighborFinset_inter_right hv₂; rw [hd] at hv₂_deg
    have h_erase : (#(G.neighborFinset v₂ ∩ s) : ℝ) ≤ #R_cand + 1 :=
      by exact_mod_cast card_le_card_erase_add_one _ v₁
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε * #s by positivity)]
  obtain ⟨R_s, hR_s_sub, hR_s_card⟩ :=
    exists_subset_card_eq (Nat.cast_le (α := ℝ).mp hR_cand_card)
  have hR_s_s : R_s ⊆ s := hR_s_sub.trans ((erase_subset _ _).trans inter_subset_right)
  have hv₁_not_R : v₁ ∉ R_s := fun h ↦ notMem_erase v₁ _ (hR_s_sub h)
  have hR_s_adj : ∀ x ∈ R_s, G.Adj x v₂ := fun x hx ↦
    ((mem_neighborFinset G v₂ x).mp (mem_inter.mp (mem_of_mem_erase (hR_s_sub hx))).1).symm
  have hR_s_eps : (#s : ℝ) * ε ≤ #R_s := by rw [hR_s_card, mul_comm]; exact Nat.le_ceil _
  have hR_s_ub : (#R_s : ℝ) < ε * #s + 1 := hR_s_card ▸ Nat.ceil_lt_add_one (by positivity)
  have hprefix : ∀ r ≤ m - 1, ∃ (u : α) (X Y : Finset α) (p : G.Walk v₁ u),
      u ∈ X ∧ X ⊆ s \ R_s ∧ Y ⊆ t.erase v₂ ∧ #X = r + 1 ∧ #Y = r ∧
      p.IsPath ∧ p.length = 2 * r ∧ (∀ z ∈ p.support, z ∈ X ∨ z ∈ Y) ∧
      ε * #t ≤ #(G.neighborFinset u ∩ (t \ insert v₂ Y)) := by
    intro r hr; induction r with
    | zero =>
      refine ⟨v₁, {v₁}, ∅, .nil, mem_singleton_self v₁,
        singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv₁, hv₁_not_R⟩), empty_subset _,
        card_singleton v₁, card_empty, Walk.IsPath.nil, rfl,
        fun z hz ↦ .inl (by simpa using hz), ?_⟩
      have hv₁_deg := hsu.card_neighborFinset_inter_left hv₁; rw [hd] at hv₁_deg
      rw [show t \ insert v₂ ∅ = t.erase v₂ by ext w; simp [and_comm]]
      have h1 := card_le_card_erase_add_one (G.neighborFinset v₁ ∩ t) v₂
      rw [show (G.neighborFinset v₁ ∩ t).erase v₂ = G.neighborFinset v₁ ∩ t.erase v₂ by
        ext w; simp [and_left_comm]] at h1
      linarith [show (#(G.neighborFinset v₁ ∩ t) : ℝ) ≤
        #(G.neighborFinset v₁ ∩ t.erase v₂) + 1 by exact_mod_cast h1]
    | succ r ih =>
      obtain ⟨u, X, Y, p, _, hXs, hYt, hXcard, hYcard, hp_path, hp_len, hp_sup, hu_deg⟩ :=
        ih (Nat.le_of_succ_le hr)
      exact stronglyUniform_extend_step hε hεd hsu hd hs_n2 hs_pos ht_pos hR_s_s hR_s_ub
        hs_m_rem ht_m_rem hv₂ hm_ge1 hr hXs hYt hXcard hYcard p hp_path hp_len hp_sup hu_deg
  obtain ⟨u, X, Y, p, _, hXs, hYt, _, _, hp_path, hp_len, hp_sup, hu_deg⟩ :=
    hprefix (m - 1) le_rfl
  set T_avail := t \ insert v₂ Y
  obtain ⟨x_m, hx_m_R, y, hy_mem, hxy⟩ := exists_adj_of_isUniform hsu.isUniform hR_s_s
    (inter_subset_right.trans sdiff_subset) hR_s_eps (mul_comm ε (#t : ℝ) ▸ hu_deg) (by linarith)
  have hy_adj_u : G.Adj u y := (mem_neighborFinset G u y).mp (mem_inter.mp hy_mem).1
  have hy_T : y ∈ T_avail := (mem_inter.mp hy_mem).2
  have hy_t : y ∈ t := sdiff_subset hy_T
  have hy_not_v₂Y : y ∉ insert v₂ Y := (mem_sdiff.mp hy_T).2
  have hy_not_Y : y ∉ Y := fun h ↦ hy_not_v₂Y (mem_insert_of_mem h)
  have hy_ne_v₂ : y ≠ v₂ := fun h ↦ hy_not_v₂Y (mem_insert.mpr (.inl h))
  have hy_not_p : y ∉ p.support := fun h ↦ (hp_sup y h).elim
    (fun hyX ↦ (Finset.disjoint_left.mp hsu.disjoint) (mem_sdiff.mp (hXs hyX)).1 hy_t) hy_not_Y
  have hp1 : (p.concat hy_adj_u).IsPath := hp_path.concat hy_not_p hy_adj_u
  have hx_m_s : x_m ∈ s := hR_s_s hx_m_R
  have hx_m_not_p1 : x_m ∉ (p.concat hy_adj_u).support := fun h ↦ by
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
    rcases h with hx_m_p | rfl
    · exact (hp_sup x_m hx_m_p).elim (fun hX ↦ (mem_sdiff.mp (hXs hX)).2 hx_m_R)
        (fun hY ↦ (Finset.disjoint_left.mp hsu.disjoint) hx_m_s (erase_subset _ _ (hYt hY)))
    · exact (Finset.disjoint_left.mp hsu.disjoint) hx_m_s hy_t
  have hp2 : ((p.concat hy_adj_u).concat hxy.symm).IsPath := hp1.concat hx_m_not_p1 hxy.symm
  have hv₂_not_p2 : v₂ ∉ ((p.concat hy_adj_u).concat hxy.symm).support := fun h ↦ by
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h
    rcases h with (hv₂_p | rfl) | rfl
    · exact (hp_sup v₂ hv₂_p).elim
        (fun hX ↦ (Finset.disjoint_left.mp hsu.disjoint) (mem_sdiff.mp (hXs hX)).1 hv₂)
        (fun hY ↦ notMem_erase v₂ t (hYt hY))
    · exact hy_ne_v₂.symm rfl
    · exact (Finset.disjoint_left.mp hsu.disjoint) hx_m_s hv₂
  refine ⟨((p.concat hy_adj_u).concat hxy.symm).concat (hR_s_adj x_m hx_m_R),
    hp2.concat hv₂_not_p2 (hR_s_adj x_m hx_m_R), by simp only [Walk.length_concat, hp_len]; omega,
    fun z hz ↦ ?_⟩
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with ((hzp | rfl) | rfl) | rfl
  · exact (hp_sup z hzp).elim (fun hX ↦ mem_union_left _ (sdiff_subset (hXs hX)))
      (fun hY ↦ mem_union_right _ (erase_subset _ _ (hYt hY)))
  · exact mem_union_right _ hy_t
  · exact mem_union_left _ hx_m_s
  · exact mem_union_right _ hv₂

/-- **Odd-length path embedding in a strongly uniform pair.** For every `0 < ε < d / 100` there
exists `n' : ℕ` (depending only on `ε, d`) such that in any locally finite simple graph `G`, any
strongly `ε`-uniform pair `(s, t)` of density `d` with `#s, #t ≥ n'`, any `v₁ ∈ s` and `v₂ ∈ t`,
and any odd integer `k` satisfying `3 ≤ k ≤ 2 * (1 - 2 * ε / d) * min #s #t`, there is a path from
`v₁` to `v₂` in `G` of exact length `k`. -/
theorem exists_walk_isPath_of_isStronglyUniform {ε d : ℝ} (hε : 0 < ε) (hεd : ε < d / 100) :
    ∃ n' : ℕ, ∀ {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      [G.LocallyFinite] {s t : Finset α},
      G.IsStronglyUniform ε s t → (G.edgeDensity s t : ℝ) = d →
      n' ≤ #s → n' ≤ #t → ∀ {v₁ v₂ : α}, v₁ ∈ s → v₂ ∈ t →
      ∀ {k : ℕ}, Odd k → 3 ≤ k → (k : ℝ) ≤ 2 * (1 - 2 * ε / d) * min #s #t →
      ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = k := by
  obtain ⟨n', hn'⟩ := exists_walk_isPath_of_isStronglyUniform_le hε hεd
  refine ⟨n', ?_⟩; intro α _ G _ _ s t hsu hd hs ht v₁ v₂ hv₁ hv₂ k hk_odd hk3 hkub
  obtain ⟨p, hp, hlen, _⟩ := hn' G hsu hd.ge hs ht hv₁ hv₂ hk_odd hk3 hkub; exact ⟨p, hp, hlen⟩

end StronglyUniformPath

/-! ### Section 3: Simultaneous Two-Color Szemerédi Regularity Lemma -/

section TwoColorSzemeredi

/-- Explicit upper bound on the number of parts produced by
`SimpleGraph.szemeredi_regularity_two_color`. -/
noncomputable def twoColorRegularityBound (ε : ℝ) (l : ℕ) : ℕ :=
  let ε₀ := min ε 1
  let t₀ := max 7 (max l ⌈200 / ε₀ ^ 5⌉₊)
  stepBound^[⌊12 / ε₀ ^ 5⌋₊ + 1] t₀ * 16 ^ (stepBound^[⌊12 / ε₀ ^ 5⌋₊ + 1] t₀)

/-- Definitional unfolding of `SimpleGraph.twoColorRegularityBound`. -/
theorem twoColorRegularityBound_def (ε : ℝ) (l : ℕ) :
    twoColorRegularityBound ε l =
      let ε₀ := min ε 1
      let t₀ := max 7 (max l ⌈200 / ε₀ ^ 5⌉₊)
      stepBound^[⌊12 / ε₀ ^ 5⌋₊ + 1] t₀ * 16 ^ (stepBound^[⌊12 / ε₀ ^ 5⌋₊ + 1] t₀) := by
  rfl

/-- `l ≤ twoColorRegularityBound ε l` for all `ε` and `l`. -/
theorem le_twoColorRegularityBound (ε : ℝ) (l : ℕ) : l ≤ twoColorRegularityBound ε l := by
  dsimp only [twoColorRegularityBound]
  have ht₀ : l ≤ max 7 (max l ⌈200 / (min ε 1) ^ 5⌉₊) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hstep : max 7 (max l ⌈200 / (min ε 1) ^ 5⌉₊) ≤
      stepBound^[⌊12 / (min ε 1) ^ 5⌋₊ + 1] (max 7 (max l ⌈200 / (min ε 1) ^ 5⌉₊)) :=
    id_le_iterate_of_id_le le_stepBound _ _
  exact (ht₀.trans hstep).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))

/-- `twoColorRegularityBound ε l` is always positive. -/
theorem twoColorRegularityBound_pos (ε : ℝ) (l : ℕ) : 0 < twoColorRegularityBound ε l := by
  dsimp only [twoColorRegularityBound]
  have ht₀ : 0 < max 7 (max l ⌈200 / (min ε 1) ^ 5⌉₊) :=
    lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hstep : 0 < stepBound^[⌊12 / (min ε 1) ^ 5⌋₊ + 1]
      (max 7 (max l ⌈200 / (min ε 1) ^ 5⌉₊)) :=
    ht₀.trans_le (id_le_iterate_of_id_le le_stepBound _ _)
  exact mul_pos hstep (Nat.pow_pos (by norm_num))

private lemma stepBound_iterate_mono {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    stepBound^[a] n ≤ stepBound^[b] n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_stepBound _)

private lemma card_part_bounds_two {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    {A : Finset V} (hA : A ∈ P.parts) :
    (Fintype.card V : ℝ) / (#P.parts : ℝ) - 1 ≤ (#A : ℝ) ∧
      (#A : ℝ) ≤ (Fintype.card V : ℝ) / (#P.parts : ℝ) + 1 := by
  have h1 : ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤ (#A : ℝ) :=
    Nat.cast_le.mpr (by simpa [card_univ] using hP.average_le_card_part hA)
  have h2 : (#A : ℝ) ≤ ((Fintype.card V / #P.parts : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by simpa [card_univ] using hP.card_part_le_average_add_one hA)
  have hp : 0 < #P.parts := Finset.card_pos.mpr ⟨A, hA⟩
  have hp_r : (0 : ℝ) < (#P.parts : ℝ) := Nat.cast_pos.mpr hp
  have hdiv : ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / (#P.parts : ℝ) := by
    rw [le_div_iff₀ hp_r]; exact_mod_cast Nat.div_mul_le_self (Fintype.card V) #P.parts
  have hlt : (Fintype.card V : ℝ) / (#P.parts : ℝ) - 1 < ((Fintype.card V / #P.parts : ℕ) : ℝ) := by
    have h3 : (#P.parts : ℝ) * ((Fintype.card V / #P.parts : ℕ) : ℝ) +
        ((Fintype.card V % #P.parts : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.div_add_mod (Fintype.card V) #P.parts
    have h4 : ((Fintype.card V % #P.parts : ℕ) : ℝ) < (#P.parts : ℝ) :=
      Nat.cast_lt.mpr (Nat.mod_lt _ hp)
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_r]; nlinarith
  exact ⟨hlt.le.trans h1, h2.trans (by linarith)⟩

private lemma energy_weightedEnergy_sandwich_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : Finpartition (univ : Finset V)}
    (hP : P.IsEquipartition) (h3 : 0 < #P.parts) (h5 : #P.parts ≤ Fintype.card V) :
    (P.energy G : ℝ) - 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) ≤ G.weightedEnergy P ∧
      G.weightedEnergy P ≤
        (P.energy G : ℝ) + 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) + 2 / (#P.parts : ℝ) := by
  set k : ℝ := (#P.parts : ℝ); set n : ℝ := (Fintype.card V : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr h3; have hkn : k ≤ n := Nat.cast_le.mpr h5
  have hn : 0 < n := hk.trans_le hkn
  have hoff : |G.offDiagWeightedEnergy P - (P.energy G : ℝ)| ≤ 3 * k / n := by
    rw [G.offDiagWeightedEnergy_def P, Finpartition.coe_energy, sum_div, ← sum_sub_distrib]
    have hc : ∀ uv ∈ P.parts.offDiag,
        |(#uv.1 * #uv.2 / n ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
          (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / k ^ 2| ≤ 3 / (k * n) := fun uv huv ↦ by
      obtain ⟨hu, hv, -⟩ := mem_offDiag.mp huv
      obtain ⟨hn1, hm1⟩ := card_part_bounds_two hP hu
      obtain ⟨hp1, ho1⟩ := card_part_bounds_two hP hv
      have h7 : (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 ≤ 1 :=
        pow_le_one₀ (mod_cast G.edgeDensity_nonneg _ _) (mod_cast G.edgeDensity_le_one _ _)
      have hb : (#uv.1 * #uv.2 / n ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
          (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / k ^ 2 =
          (#uv.1 * #uv.2 / n ^ 2 - 1 / k ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 := by ring
      rw [hb, abs_mul, abs_of_nonneg (sq_nonneg (G.edgeDensity uv.1 uv.2 : ℝ))]
      have h1nk : (1 : ℝ) ≤ n / k := (one_le_div hk).mpr hkn
      have h9 : (#uv.1 : ℝ) * (#uv.2 : ℝ) ≤ (n / k + 1) ^ 2 := by nlinarith
      have ha : (n / k - 1) ^ 2 ≤ (#uv.1 : ℝ) * (#uv.2 : ℝ) := by nlinarith
      have he : |(#uv.1 : ℝ) * (#uv.2 : ℝ) / n ^ 2 - 1 / k ^ 2| ≤ 3 / (k * n) := by
        have hf : (n / k + 1) ^ 2 / n ^ 2 - 1 / k ^ 2 = 2 / (k * n) + 1 / n ^ 2 := by
          field_simp; ring
        have hj : (n / k - 1) ^ 2 / n ^ 2 - 1 / k ^ 2 = -(2 / (k * n)) + 1 / n ^ 2 := by
          field_simp; ring
        have h1 : 1 / n ^ 2 ≤ 1 / (k * n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hi := div_le_div_of_nonneg_right ha (sq_nonneg n)
        have hh := div_le_div_of_nonneg_right h9 (sq_nonneg n)
        have : (0 : ℝ) ≤ 1 / n ^ 2 := by positivity
        have : (0 : ℝ) ≤ 1 / (k * n) := by positivity
        have : 2 / (k * n) + 1 / (k * n) = 3 / (k * n) := by ring
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_left h7 (abs_nonneg _)).trans (by linarith)
    calc |∑ uv ∈ P.parts.offDiag, _| ≤ ∑ uv ∈ P.parts.offDiag, _ := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _uv ∈ P.parts.offDiag, (3 / (k * n)) := sum_le_sum hc
      _ = (#P.parts.offDiag : ℝ) * (3 / (k * n)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k ^ 2 * (3 / (k * n)) := mul_le_mul_of_nonneg_right (by
          simpa [k, sq, offDiag_card] using
            Nat.cast_le (α := ℝ).mpr (Nat.sub_le (#P.parts * #P.parts) #P.parts)) (by positivity)
      _ = 3 * k / n := by field_simp
  have hdiag_ub : G.diagWeightedEnergy P ≤ 2 / k := by
    have hm : ∀ A ∈ P.parts, #A ≤ Fintype.card V / #P.parts + 1 := fun A hA ↦ by
      simpa [card_univ] using hP.card_part_le_average_add_one hA
    have h4 : ((Fintype.card V / #P.parts + 1 : ℕ) : ℝ) / n ≤ 2 / k := by
      have ha : ((Fintype.card V / #P.parts : ℕ) : ℝ) * (#P.parts : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (Fintype.card V) #P.parts
      rw [div_le_div_iff₀ hn hk]; push_cast; nlinarith
    exact (G.diagWeightedEnergy_le_of_card_le P hm).trans h4
  have hb := abs_le.mp hoff
  have hc := G.weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy P
  have h8 := G.diagWeightedEnergy_nonneg P; exact ⟨by linarith, by linarith⟩

private lemma two_graph_szemeredi_regularity_core {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {P₀ : Finpartition (univ : Finset V)} (hP₀ : P₀.IsEquipartition) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (h7 : 7 ≤ #P₀.parts) (h200 : 200 / ε ^ 5 ≤ (#P₀.parts : ℝ))
    (hV : stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts *
      16 ^ stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts ≤ Fintype.card V) :
    ∃ P : Finpartition (univ : Finset V),
      P ≤ P₀ ∧ P.IsEquipartition ∧ P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε ∧
        #P.parts ≤ stepBound^[⌊12 / ε ^ 5⌋₊ + 1] #P₀.parts := by
  have hpow4 : ∀ m : ℕ, (m : ℝ) ≤ (4 : ℝ) ^ m := fun m ↦ by
    exact_mod_cast (Nat.rec (by norm_num) (fun n ih ↦ by
      have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by omega); rw [pow_succ]; omega) m : m ≤ 4 ^ m)
  have hb : 100 ≤ (4 : ℝ) ^ #P₀.parts * ε ^ 5 := by
    have h1 : (200 : ℝ) ≤ (#P₀.parts : ℝ) * ε ^ 5 := (div_le_iff₀ (pow_pos hε 5)).mp h200
    nlinarith [hpow4 #P₀.parts, pow_pos hε 5]
  suffices he : ∀ i : ℕ, ∃ P : Finpartition (univ : Finset V),
      P ≤ P₀ ∧ P.IsEquipartition ∧ #P.parts ≤ stepBound^[i] #P₀.parts ∧
        ((P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε) ∨
          ε ^ 5 / 6 * (i : ℝ) ≤ G₁.weightedEnergy P + G₂.weightedEnergy P) by
    obtain ⟨P, hPP₀, hPeq, hPcard, hPor⟩ := he (⌊12 / ε ^ 5⌋₊ + 1)
    rcases hPor with ⟨hU₁, hU₂⟩ | hE
    · exact ⟨P, hPP₀, hPeq, hU₁, hU₂, hPcard⟩
    · exfalso
      have hle2 : G₁.weightedEnergy P + G₂.weightedEnergy P ≤ 2 := by
        linarith [G₁.weightedEnergy_le_one P, G₂.weightedEnergy_le_one P]
      have hk : ε ^ 5 / 6 * (12 / ε ^ 5) = 2 := by field_simp [(pow_pos hε 5).ne']; ring
      have hi : 12 / ε ^ 5 < (⌊12 / ε ^ 5⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast at hE; nlinarith [pow_pos hε 5]
  intro i
  induction i with
  | zero =>
    exact ⟨P₀, le_rfl, hP₀, le_rfl, Or.inr (by
      simp only [Nat.cast_zero, mul_zero]
      exact add_nonneg (G₁.weightedEnergy_nonneg P₀) (G₂.weightedEnergy_nonneg P₀))⟩
  | succ i ih =>
    obtain ⟨P, hPP₀, hPeq, hPcard, hPor⟩ := ih
    by_cases hU : P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε
    · exact ⟨P, hPP₀, hPeq,
        (by rw [Function.iterate_succ_apply']; exact hPcard.trans (le_stepBound _)), Or.inl hU⟩
    · have hE := hPor.resolve_left hU; have h4 : #P₀.parts ≤ #P.parts := Finpartition.card_mono hPP₀
      have h8 : 7 ≤ #P.parts := h7.trans h4
      have h5 : 200 / ε ^ 5 ≤ (#P.parts : ℝ) := h200.trans (Nat.cast_le.mpr h4)
      have h7' : 100 ≤ (4 : ℝ) ^ #P.parts * ε ^ 5 := hb.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) h4) (by positivity))
      have hd : i ≤ ⌊12 / ε ^ 5⌋₊ := Nat.le_floor ((le_div_iff₀ (pow_pos hε 5)).mpr (by
        linarith [G₁.weightedEnergy_le_one P, G₂.weightedEnergy_le_one P]))
      have h9 : #P.parts ≤ stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts :=
        hPcard.trans (stepBound_iterate_mono hd _)
      have h6 : #P.parts * 16 ^ #P.parts ≤ Fintype.card V :=
        (Nat.mul_le_mul h9 (Nat.pow_le_pow_right (by omega) h9)).trans hV
      have hinc_step : ∀ (Ga Gb : SimpleGraph V) [DecidableRel Ga.Adj] [DecidableRel Gb.Adj],
          ¬ P.IsUniform Ga ε → let Q := increment hPeq Ga ε
          Q ≤ P ∧ Q.IsEquipartition ∧ #Q.parts = stepBound #P.parts ∧
            Ga.weightedEnergy P + Gb.weightedEnergy P + ε ^ 5 / 6 ≤
              Ga.weightedEnergy Q + Gb.weightedEnergy Q := fun Ga Gb _ _ hnot ↦ by
        intro Q; have hPpos : 0 < #P.parts := by omega
        have hP_V : #P.parts ≤ Fintype.card V :=
          (Nat.le_mul_of_pos_right _ (by positivity)).trans h6
        have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le hPpos hP_V)
        have hQP : Q ≤ P := Finpartition.bind_le _ _
        have hQeq : Q.IsEquipartition := increment_isEquipartition hPeq Ga ε
        have hQcard : #Q.parts = stepBound #P.parts := card_increment h6 hnot
        have hQpos : 0 < #Q.parts := by rw [hQcard]; exact stepBound_pos hPpos
        have hbV : stepBound #P.parts ≤ Fintype.card V :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans h6
        have hQ_V : #Q.parts ≤ Fintype.card V := hQcard ▸ hbV
        have hs : (P.energy Ga : ℝ) + ε ^ 5 / 4 ≤ (Q.energy Ga : ℝ) :=
          energy_increment hPeq h8 h7' h6 hnot hε.le hε1
        have hl : Gb.weightedEnergy P ≤ Gb.weightedEnergy Q := Gb.weightedEnergy_mono_of_refines hQP
        have hn := (energy_weightedEnergy_sandwich_two Ga hPeq hPpos hP_V).2
        have hp := (energy_weightedEnergy_sandwich_two Ga hQeq hQpos hQ_V).1
        have hPpos_r : (0 : ℝ) < (#P.parts : ℝ) := Nat.cast_pos.mpr hPpos
        have hVpos_r : (0 : ℝ) < (Fintype.card V : ℝ) := hPpos_r.trans_le (Nat.cast_le.mpr hP_V)
        have hj : 2 / (#P.parts : ℝ) ≤ ε ^ 5 / 100 := by
          have := (div_le_iff₀ (pow_pos hε 5)).mp h5
          rw [div_le_div_iff₀ hPpos_r (by positivity)]; linarith
        have hQd : 3 * (#Q.parts : ℝ) / (Fintype.card V : ℝ) ≤ 3 * ε ^ 5 / 100 := by
          have hq : (#P.parts : ℝ) * (16 : ℝ) ^ #P.parts ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast h6
          have hh : (#Q.parts : ℝ) = (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts := by
            rw [hQcard, coe_stepBound]
          have hc : (16 : ℝ) ^ #P.parts = (4 : ℝ) ^ #P.parts * (4 : ℝ) ^ #P.parts := by
            rw [← mul_pow]; norm_num
          rw [hh, div_le_div_iff₀ hVpos_r (by positivity)]
          have hu := mul_le_mul_of_nonneg_left h7'
            (by positivity : 0 ≤ (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts)
          nlinarith [pow_pos hε 5,
            show (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts * ((4 : ℝ) ^ #P.parts * ε ^ 5) =
              ((#P.parts : ℝ) * (16 : ℝ) ^ #P.parts) * ε ^ 5 by rw [hc]; ring]
        have hPd : 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) ≤ 3 * ε ^ 5 / 100 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by exact_mod_cast (hQcard ▸ le_stepBound #P.parts))
            (by norm_num)) hVpos_r.le).trans hQd
        exact ⟨hQP, hQeq, hQcard, by linarith [pow_pos hε 5]⟩
      by_cases hU₁ : P.IsUniform G₁ ε
      · obtain ⟨hQP, hQeq, hQcard, hQE⟩ := hinc_step G₂ G₁ (fun h₂ ↦ hU ⟨hU₁, h₂⟩)
        exact ⟨increment hPeq G₂ ε, hQP.trans hPP₀, hQeq,
          (by rw [hQcard, Function.iterate_succ_apply']; exact stepBound_mono hPcard),
          Or.inr (by rw [Nat.cast_succ, mul_add, mul_one]; linarith)⟩
      · obtain ⟨hQP, hQeq, hQcard, hQE⟩ := hinc_step G₁ G₂ hU₁
        exact ⟨increment hPeq G₁ ε, hQP.trans hPP₀, hQeq,
          (by rw [hQcard, Function.iterate_succ_apply']; exact stepBound_mono hPcard),
          Or.inr (by rw [Nat.cast_succ, mul_add, mul_one]; linarith)⟩

/-- **Simultaneous two-color Szemerédi regularity lemma** (with explicit bound
`SimpleGraph.twoColorRegularityBound`): for every `0 < ε` and `l : ℕ`, any pair of simple graphs
`G₁, G₂` on a finite vertex set `α` with `l ≤ Fintype.card α` admits an equipartition
`P : Finpartition univ` with `l ≤ #P.parts ≤ twoColorRegularityBound ε l` that is simultaneously
`ε`-uniform for both `G₁` and `G₂`. -/
theorem szemeredi_regularity_two_color_le_bound {α : Type*} [Fintype α] [DecidableEq α]
    (G₁ G₂ : SimpleGraph α) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {ε : ℝ} (hε : 0 < ε) {l : ℕ} (hl : l ≤ Fintype.card α) :
    ∃ P : Finpartition (univ : Finset α),
      P.IsEquipartition ∧ l ≤ #P.parts ∧ #P.parts ≤ twoColorRegularityBound ε l ∧
      P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε := by
  obtain hα | hα := le_total (Fintype.card α) (twoColorRegularityBound ε l)
  · refine ⟨⊥, bot_isEquipartition _, ?_⟩
    rw [card_bot, card_univ]
    exact ⟨hl, hα, bot_isUniform G₁ hε, bot_isUniform G₂ hε⟩
  let ε₀ := min ε 1; let t₀ := max 7 (max l ⌈200 / ε₀ ^ 5⌉₊)
  have ht₀_7 : 7 ≤ t₀ := le_max_left _ _
  have ht₀_l : l ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by omega) ht₀_7
  have ht₀_bound : t₀ ≤ twoColorRegularityBound ε l :=
    (id_le_iterate_of_id_le le_stepBound _ _).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  have ht₀_univ : t₀ ≤ #(univ : Finset α) := by rw [card_univ]; exact ht₀_bound.trans hα
  obtain ⟨P₀, hP₀_eq, hP₀_card⟩ :=
    exists_equipartition_card_eq (univ : Finset α) ht₀_pos.ne' ht₀_univ
  obtain hε1 | hε1 := le_total 1 ε
  · exact ⟨P₀, hP₀_eq, ht₀_l.trans hP₀_card.ge, hP₀_card.le.trans ht₀_bound,
      (P₀.isUniform_one G₁).mono hε1, (P₀.isUniform_one G₂).mono hε1⟩
  · have hε₀ : min ε 1 = ε := min_eq_left hε1
    have ht₀_eq : t₀ = max 7 (max l ⌈200 / ε ^ 5⌉₊) := by simp [t₀, ε₀, hε₀]
    have h200 : 200 / ε ^ 5 ≤ (#P₀.parts : ℝ) := by
      rw [hP₀_card, ht₀_eq]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right l _).trans (le_max_right 7 _)))
    have hV : stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts *
        16 ^ stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts ≤ Fintype.card α := by
      rw [hP₀_card]
      have hstep : stepBound^[⌊12 / ε ^ 5⌋₊] t₀ ≤ stepBound^[⌊12 / ε ^ 5⌋₊ + 1] t₀ := by
        rw [Function.iterate_succ_apply']; exact le_stepBound _
      have hle_b : stepBound^[⌊12 / ε ^ 5⌋₊] t₀ * 16 ^ stepBound^[⌊12 / ε ^ 5⌋₊] t₀ ≤
          twoColorRegularityBound ε l := by
        dsimp only [twoColorRegularityBound]; rw [hε₀, ← ht₀_eq]
        exact Nat.mul_le_mul hstep (Nat.pow_le_pow_right (by omega) hstep)
      exact hle_b.trans hα
    obtain ⟨P, hPP₀, hPeq, hU₁, hU₂, hPcard⟩ :=
      two_graph_szemeredi_regularity_core G₁ G₂ hP₀_eq hε hε1 (ht₀_7.trans hP₀_card.ge) h200 hV
    have hPb : #P.parts ≤ twoColorRegularityBound ε l := by
      refine hPcard.trans ?_; rw [hP₀_card]
      dsimp only [twoColorRegularityBound]; rw [hε₀, ← ht₀_eq]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
    exact ⟨P, hPeq, ht₀_l.trans (hP₀_card.ge.trans (Finpartition.card_mono hPP₀)), hPb, hU₁, hU₂⟩

/-- **Simultaneous two-color Szemerédi regularity lemma.** For every `ε > 0` and `l : ℕ`, there
exists `S : ℕ` (depending only on `ε, l`) such that any two simple graphs `G₁, G₂` on a finite
vertex set `α` with `l ≤ Fintype.card α` admit a common `ε`-uniform equipartition with between
`l` and `S` parts. -/
theorem szemeredi_regularity_two_color {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    ∃ S : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] (G₁ G₂ : SimpleGraph α)
      [DecidableRel G₁.Adj] [DecidableRel G₂.Adj], l ≤ Fintype.card α →
      ∃ P : Finpartition (univ : Finset α),
        P.IsEquipartition ∧ l ≤ #P.parts ∧ #P.parts ≤ S ∧
        P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε :=
  ⟨twoColorRegularityBound ε l, fun G₁ G₂ _ _ hl ↦
    szemeredi_regularity_two_color_le_bound G₁ G₂ hε hl⟩

end TwoColorSzemeredi

/-! ### Section 4: Almost-Complete Graphs — Degree Concentration and Induced Subgraphs -/

section AlmostComplete

/-- The number of missing edges `#(Kᶜ.edgeFinset)` equals
`(Fintype.card V).choose 2 - #K.edgeFinset`. -/
theorem card_compl_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] :
    #Kᶜ.edgeFinset = (Fintype.card V).choose 2 - #K.edgeFinset := by
  have hdisj : Disjoint K.edgeFinset Kᶜ.edgeFinset :=
    disjoint_edgeFinset.mpr disjoint_compl_right
  have hunion : K.edgeFinset ∪ Kᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      have := K.ne_of_adj (a := u) (b := v)
      simp only [mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]; tauto
  have hsum : #K.edgeFinset + #Kᶜ.edgeFinset = (Fintype.card V).choose 2 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]
  omega

private lemma two_mul_card_edgeFinset_ge_of_subset_min_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (B : Finset V) (d : ℕ)
    (hd : ∀ v ∈ B, d ≤ H.degree v) :
    2 * #B * d - #B * (#B - 1) ≤ 2 * #H.edgeFinset := by
  classical
  have hsum_all : #(H.interedges univ univ) = 2 * #H.edgeFinset := by
    rw [card_interedges_eq_sum_neighborFinset, ← H.sum_degrees_eq_twice_card_edges]
    exact sum_congr rfl fun v _ ↦ by rw [inter_univ, card_neighborFinset_eq_degree]
  have hsum_B : #(H.interedges B univ) = ∑ v ∈ B, H.degree v := by
    rw [card_interedges_eq_sum_neighborFinset]
    exact sum_congr rfl fun v _ ↦ by rw [inter_univ, card_neighborFinset_eq_degree]
  have hsplit_B : H.interedges B univ = H.interedges B B ∪ H.interedges B (univ \ B) := by
    ext ⟨u, v⟩; simp only [mem_interedges_iff, mem_union, mem_univ, mem_sdiff, true_and]; tauto
  have hdisj_B : Disjoint (H.interedges B B) (H.interedges B (univ \ B)) :=
    Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
      simp only [mem_interedges_iff, mem_sdiff] at h1 h2; exact h2.2.1.2 h1.2.1
  have hcard_B_split : #(H.interedges B univ) =
      #(H.interedges B B) + #(H.interedges B (univ \ B)) := by
    rw [hsplit_B, card_union_of_disjoint hdisj_B]
  have hcomm_B : #(H.interedges (univ \ B) B) = #(H.interedges B (univ \ B)) :=
    card_interedges_comm H B (univ \ B)
  have hdisj12 : Disjoint (H.interedges B B) (H.interedges (univ \ B) B) :=
    Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
      simp only [mem_interedges_iff, mem_sdiff] at h1 h2; exact h2.1.2 h1.1
  have hdisj23 : Disjoint (H.interedges B (univ \ B)) (H.interedges (univ \ B) B) :=
    Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
      simp only [mem_interedges_iff, mem_sdiff] at h1 h2; exact h2.1.2 h1.1
  have hsub_all : H.interedges B B ∪ H.interedges B (univ \ B) ∪ H.interedges (univ \ B) B ⊆
      H.interedges univ univ := fun ⟨_, _⟩ h ↦ by
    simp only [mem_union, mem_interedges_iff, mem_univ, true_and] at h ⊢
    rcases h with (h | h) | h <;> exact h.2.2
  have hcard_tri : #(H.interedges B B) + #(H.interedges B (univ \ B)) +
      #(H.interedges (univ \ B) B) ≤ #(H.interedges univ univ) := by
    rw [← card_union_of_disjoint hdisj_B,
      ← card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj12, hdisj23⟩)]
    exact card_le_card hsub_all
  have hBB_le : #(H.interedges B B) ≤ #B * (#B - 1) := by
    have hle := card_le_card (show H.interedges B B ⊆ B.offDiag from fun ⟨_, _⟩ h ↦ by
      rw [mem_interedges_iff] at h; exact mem_offDiag.mpr ⟨h.1, h.2.1, H.ne_of_adj h.2.2⟩)
    rwa [offDiag_card, ← Nat.mul_sub_one] at hle
  have hsum_lb : #B * d ≤ ∑ v ∈ B, H.degree v := by
    calc #B * d = ∑ _v ∈ B, d := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ B, H.degree v := sum_le_sum hd
  have h2Bd : 2 * #B * d = 2 * (#B * d) := by ring
  omega

/-- **Almost-complete graph degree concentration.** If `K` is a simple graph on `s = Fintype.card V`
vertices missing at most `ε * s ^ 2` edges (`0 ≤ ε`, `1 ≤ 2 * √ε * s`), then at most `√ε * s`
vertices have `K`-degree strictly less than `(1 - 2 * √ε) * s`. -/
theorem almostComplete_minDegree_subset {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 1 ≤ 2 * √ε * Fintype.card V)
    (hmiss : (#(Kᶜ.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2) :
    (#(univ.filter fun v : V ↦ (K.degree v : ℝ) < (1 - 2 * √ε) * Fintype.card V) : ℝ) ≤
      √ε * Fintype.card V := by
  set s : ℕ := Fintype.card V
  set x : ℝ := √ε * s
  have hx_ge : 1 / 2 ≤ x := by linarith
  have hx_nn : 0 ≤ x := by positivity
  set B_all := univ.filter fun v : V ↦ (K.degree v : ℝ) < (1 - 2 * √ε) * s
  by_contra! hlt
  have hfloor_lt : (⌊x⌋₊ : ℝ) < #B_all := (Nat.floor_le hx_nn).trans_lt hlt
  have hb_le : ⌊x⌋₊ + 1 ≤ #B_all := by
    have : ⌊x⌋₊ < #B_all := by exact_mod_cast hfloor_lt
    omega
  obtain ⟨B, hB_sub, hB_card⟩ := exists_subset_card_eq hb_le
  set b : ℕ := ⌊x⌋₊ + 1
  have hd_min : ∀ v ∈ B, ⌊2 * x⌋₊ ≤ Kᶜ.degree v := fun v hv ↦ by
    have hv_deg : (K.degree v : ℝ) < (1 - 2 * √ε) * s := (mem_filter.mp (hB_sub hv)).2
    have hcomp_s : Kᶜ.degree v = s - 1 - K.degree v := K.degree_compl v
    have hkv_lt : K.degree v < s := K.degree_lt_card_verts v
    have hc_r : (Kᶜ.degree v : ℝ) = (s : ℝ) - 1 - K.degree v := by
      rw [hcomp_s, Nat.cast_sub (by omega : K.degree v ≤ s - 1),
        Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    have hgt : 2 * x - 1 < (Kᶜ.degree v : ℝ) := by
      have : (1 - 2 * √ε) * s = s - 2 * x := by simp only [x]; ring
      linarith
    have hfl_lt : (⌊2 * x⌋₊ : ℝ) < Kᶜ.degree v + 1 := by
      have : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity); linarith
    have hfl_lt_nat : ⌊2 * x⌋₊ < Kᶜ.degree v + 1 := by exact_mod_cast hfl_lt
    omega
  have hedge := two_mul_card_edgeFinset_ge_of_subset_min_degree Kᶜ B ⌊2 * x⌋₊ hd_min
  rw [hB_card] at hedge
  have hedge_r : (2 * b * ⌊2 * x⌋₊ : ℝ) - b * (b - 1) ≤ 2 * #(Kᶜ.edgeFinset) := by
    have hfl_ge : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    have hle_b : b * (b - 1) ≤ 2 * b * ⌊2 * x⌋₊ := by
      have h1 : b - 1 ≤ 2 * ⌊2 * x⌋₊ := by dsimp [b]; omega
      exact (Nat.mul_le_mul_left b h1).trans_eq (by ring)
    have h_r : ((2 * b * ⌊2 * x⌋₊ - b * (b - 1) : ℕ) : ℝ) ≤ 2 * #(Kᶜ.edgeFinset) :=
      by exact_mod_cast hedge
    rw [Nat.cast_sub hle_b] at h_r
    push_cast [Nat.cast_sub (by omega : 1 ≤ b)] at h_r; linarith
  have hstrict : 2 * x ^ 2 < (2 * b * ⌊2 * x⌋₊ : ℝ) - b * (b - 1) := by
    set n : ℕ := ⌊x⌋₊
    have hb_eq : (b : ℝ) = n + 1 := by simp [b, n]
    have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx_nn
    have hx_lt : x < n + 1 := Nat.lt_floor_add_one x
    by_cases hhalf : 2 * x < 2 * (n : ℝ) + 1
    · have hn_ge1 : 1 ≤ n := by
        by_contra hn0; have hn_eq0 : n = 0 := by omega
        rw [hn_eq0, Nat.cast_zero, mul_zero, zero_add] at hhalf; linarith
      have hfloor2 : (2 * n : ℝ) ≤ ⌊2 * x⌋₊ := by
        exact_mod_cast Nat.le_floor (show (↑(2 * n) : ℝ) ≤ 2 * x by push_cast; linarith)
      have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn_ge1
      have hmul_b : (2 * b * (2 * n) : ℝ) ≤ 2 * b * ⌊2 * x⌋₊ := by gcongr
      rw [hb_eq] at hmul_b ⊢
      have h_alg : 2 * ((n : ℝ) + 1) * (2 * n) - ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) =
          3 * (n : ℝ) ^ 2 + 3 * n := by ring
      have h_xsq : 2 * x ^ 2 < 2 * ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
      nlinarith
    · push Not at hhalf
      have hfloor2 : (2 * n + 1 : ℝ) ≤ ⌊2 * x⌋₊ := by
        exact_mod_cast Nat.le_floor (show (↑(2 * n + 1) : ℝ) ≤ 2 * x by push_cast; linarith)
      have hmul_b : (2 * b * (2 * n + 1) : ℝ) ≤ 2 * b * ⌊2 * x⌋₊ := by gcongr
      rw [hb_eq] at hmul_b ⊢
      have h_alg : 2 * ((n : ℝ) + 1) * (2 * n + 1) - ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) =
          3 * (n : ℝ) ^ 2 + 5 * n + 2 := by ring
      have h_xsq : 2 * x ^ 2 < 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
  have hxsq_eq : x ^ 2 = ε * (s : ℝ) ^ 2 := by simp only [x, mul_pow, Real.sq_sqrt hε]
  linarith

/-- Choose-two missing-edge formulation of `SimpleGraph.almostComplete_minDegree_subset`. -/
theorem almostComplete_minDegree_subset_choose {V : Type*} [Fintype V]
    (K : SimpleGraph V) [DecidableRel K.Adj] {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 1 ≤ 2 * √ε * Fintype.card V)
    (hmiss : (((Fintype.card V).choose 2 : ℝ) - #K.edgeFinset) ≤ ε * (Fintype.card V : ℝ) ^ 2) :
    (#(univ.filter fun v : V ↦ (K.degree v : ℝ) < (1 - 2 * √ε) * Fintype.card V) : ℝ) ≤
      √ε * Fintype.card V := by
  classical
  refine almostComplete_minDegree_subset K hε hs ?_
  rw [card_compl_edgeFinset, Nat.cast_sub (K.card_edgeFinset_le_card_choose_two)]; exact hmiss

/-- Every Hamiltonian graph on an even number of vertices admits a perfect matching. -/
theorem IsHamiltonian.exists_isPerfectMatching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) (heven : Even (Fintype.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨m, hm⟩ := heven; have hm2 : Fintype.card V = 2 * m := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun v ↦
      (Fintype.card_eq_zero_iff.mp (by omega)).elim v⟩
  obtain ⟨a, c, hc⟩ := hG (by omega)
  let p := c.tail; have hp : p.IsHamiltonian := hc.isHamiltonian_tail
  have hlen_sup : p.support.length = 2 * m := hp.length_support.trans hm2
  let e : Fin (2 * m) ≃ V := (finCongr hlen_sup.symm).trans hp.getVertEquiv
  have hadj_succ : ∀ i : ℕ, (hi : i + 1 < 2 * m) →
      G.Adj (e ⟨i, by omega⟩) (e ⟨i + 1, hi⟩) := fun i hi ↦ by
    have hi_len : i < p.length := by have := hp.length_eq; omega
    simpa [e] using p.adj_getVert_succ hi_len
  let pair : Fin (2 * m) → Fin (2 * m) := fun i ↦
    ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1,
      by have hi := i.isLt; by_cases h : i.val % 2 = 0 <;> simp [h] <;> omega⟩
  have hpair_invol : ∀ i : Fin (2 * m), pair (pair i) = i := fun i ↦ by
    ext; dsimp [pair]; split_ifs <;> omega
  have hpair_adj : ∀ i : Fin (2 * m), G.Adj (e i) (e (pair i)) := fun i ↦ by
    dsimp [pair]; split_ifs with h0
    · exact hadj_succ i.val (by have := i.isLt; omega)
    · have hi1 : 1 ≤ i.val := by omega
      simpa [Nat.sub_add_cancel hi1] using (hadj_succ (i.val - 1) (by omega)).symm
  let M : G.Subgraph :=
    { verts := Set.univ, Adj := fun u v ↦ v = e (pair (e.symm u))
      adj_sub := fun huv ↦ by subst huv; simpa using hpair_adj (e.symm _)
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v huv ↦ by
        rw [huv, Equiv.symm_apply_apply, hpair_invol, Equiv.apply_symm_apply]⟩ }
  refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun v ↦ ⟨e (pair (e.symm v)), rfl, fun _ h ↦ h⟩⟩

/-- **Almost-complete induced subgraph structure.** For `0 < ε`, `1 / √ε ≤ s`, `K` missing at most
`ε * s ^ 2` edges (`s = Fintype.card V`), and `W ⊆ univ` with `#W ≥ 11 * √ε * s`, there is an
even-order `W' ⊆ W` with `#W' ≥ #W - 2 * √ε * s` whose induced subgraph `K.induce (W' : Set V)` is
Hamiltonian, has a triangle, is connected, and has a perfect matching. -/
theorem exists_clique_three_and_hamiltonian_of_almostComplete {V : Type*} [Fintype V]
    [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj] {ε : ℝ}
    (hε : 0 < ε) (hs : 1 / √ε ≤ Fintype.card V)
    (hmiss : (#(Kᶜ.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2)
    {W : Finset V} (hW : 11 * √ε * Fintype.card V ≤ #W) :
    ∃ W' ⊆ W, (#W : ℝ) - 2 * √ε * Fintype.card V ≤ #W' ∧ Even #W' ∧
      (K.induce (W' : Set V)).IsHamiltonian ∧
      ¬(K.induce (W' : Set V)).CliqueFree 3 ∧
      (K.induce (W' : Set V)).Connected ∧
      ∃ M : (K.induce (W' : Set V)).Subgraph, M.IsPerfectMatching := by
  set s : ℕ := Fintype.card V
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hxs_ge1 : 1 ≤ √ε * s := (div_le_iff₀' hsqrt_pos).mp hs
  have hW_s : 11 * √ε * s ≤ #W := hW
  have hbad : (#(univ.filter fun v : V ↦ (K.degree v : ℝ) < (1 - 2 * √ε) * s) : ℝ) ≤
      √ε * s := almostComplete_minDegree_subset K hε.le (by linarith) hmiss
  let W₀ := W.filter fun v ↦ (1 - 2 * √ε) * s ≤ K.degree v
  have hW_split : #W₀ + #(W.filter fun v ↦ ¬((1 - 2 * √ε) * s ≤ (K.degree v : ℝ))) = #W :=
    card_filter_add_card_filter_not (s := W) (fun v ↦ (1 - 2 * √ε) * s ≤ (K.degree v : ℝ))
  have hW_bad_r : (#(W.filter fun v ↦ ¬((1 - 2 * √ε) * s ≤ (K.degree v : ℝ))) : ℝ) ≤ √ε * s := by
    have hle : #(W.filter fun v ↦ ¬((1 - 2 * √ε) * s ≤ (K.degree v : ℝ))) ≤
        #(univ.filter fun v : V ↦ (K.degree v : ℝ) < (1 - 2 * √ε) * s) :=
      card_le_card fun v hv ↦ by
        rw [mem_filter] at hv ⊢; exact ⟨mem_univ _, lt_of_not_ge hv.2⟩
    exact (Nat.cast_le.mpr hle).trans hbad
  have hW₀_ge : (#W : ℝ) - √ε * s ≤ #W₀ := by
    have hsplit_r : (#W₀ : ℝ) +
        #(W.filter fun v ↦ ¬((1 - 2 * √ε) * s ≤ (K.degree v : ℝ))) = #W := by
      exact_mod_cast hW_split
    linarith
  have hW₀_ne : W₀.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by
    have h11 : 11 * (√ε * s) ≤ #W := by convert hW_s using 1; ring
    linarith only [h11, hW₀_ge, hxs_ge1]))
  have heven_choice : ∃ W' ⊆ W₀, Even #W' ∧ (#W₀ : ℝ) - 1 ≤ #W' := by
    by_cases hev : Even #W₀
    · exact ⟨W₀, Subset.rfl, hev, by linarith⟩
    · have hpos : 1 ≤ #W₀ := card_pos.mpr hW₀_ne
      obtain ⟨v₀, hv₀⟩ := hW₀_ne
      have hcard : #(W₀.erase v₀) = #W₀ - 1 := card_erase_of_mem hv₀
      refine ⟨W₀.erase v₀, erase_subset _ _, ?_, by rw [hcard, Nat.cast_sub hpos, Nat.cast_one]⟩
      rw [hcard]; rcases Nat.even_or_odd #W₀ with h | ⟨k, hk⟩
      · exact (hev h).elim
      · exact ⟨k, by omega⟩
  obtain ⟨W', hW'_sub, hW'_even, hW'_card⟩ := heven_choice
  have hW'_W : W' ⊆ W := hW'_sub.trans (filter_subset _ _)
  have hW'_lb_W : (#W : ℝ) - 2 * √ε * s ≤ #W' := by linarith
  have hW'_lb_9 : 9 * √ε * s ≤ #W' := by linarith
  have hW'_9 : 9 ≤ #W' := by exact_mod_cast (by linarith : (9 : ℝ) ≤ #W')
  let H := K.induce (W' : Set V)
  have hcard_H : Fintype.card (W' : Set V) = #W' := Fintype.card_coe W'
  have hdeg_H : ∀ v : (W' : Set V), (#W' : ℝ) - 2 * √ε * s ≤ H.degree v := fun ⟨v, hv⟩ ↦ by
    have hv_K : (1 - 2 * √ε) * s ≤ K.degree v := (mem_filter.mp (hW'_sub hv)).2
    have hdeg_eq : H.degree ⟨v, hv⟩ = #(K.neighborFinset v ∩ W') := by
      rw [← card_neighborFinset_eq_degree]
      refine card_bij (fun w _ ↦ w.val)
        (fun w hw ↦ mem_inter.mpr ⟨(mem_neighborFinset K v w.val).mpr
          ((mem_neighborFinset H ⟨v, hv⟩ w).mp hw), w.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (mem_inter.mp hw).2⟩, (mem_neighborFinset H ⟨v, hv⟩ _).mpr
          ((mem_neighborFinset K v w).mp (mem_inter.mp hw).1), rfl⟩)
    have hcov : K.neighborFinset v ⊆ (K.neighborFinset v ∩ W') ∪ (univ \ W') := fun u hu ↦ by
      rw [mem_union, mem_inter, mem_sdiff]
      by_cases huW : u ∈ W' <;> [exact .inl ⟨hu, huW⟩; exact .inr ⟨mem_univ _, huW⟩]
    have hcard_cov : K.degree v ≤ #(K.neighborFinset v ∩ W') + #(univ \ W') := by
      rw [← card_neighborFinset_eq_degree]; exact (card_le_card hcov).trans (card_union_le _ _)
    have hW'_le_s : #W' ≤ s := by simpa [s] using card_le_univ W'
    have hcast_cov : (K.degree v : ℝ) ≤ H.degree ⟨v, hv⟩ + ((s : ℝ) - #W') := by
      have hcast_comp : (#(univ \ W') : ℝ) = (s : ℝ) - #W' := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub hW'_le_s]
      rw [hdeg_eq, ← hcast_comp]; exact_mod_cast hcard_cov
    linarith
  have hdirac : ∀ v : (W' : Set V), Fintype.card (W' : Set V) ≤ 2 * H.degree v := fun v ↦ by
    have hv := hdeg_H v
    have hnat : #W' < 2 * H.degree v := by
      exact_mod_cast (by nlinarith : (#W' : ℝ) < 2 * H.degree v)
    rw [hcard_H]; exact hnat.le
  have hHam : H.IsHamiltonian := isHamiltonian_of_dirac (by omega) hdirac
  have hTri : ¬H.CliqueFree 3 := by
    intro hcf
    obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < #W')
    let u : (W' : Set V) := ⟨u₀, hu₀⟩
    obtain ⟨v, hv_adj⟩ := (H.degree_pos_iff_exists_adj u).mp (by
      have := hdirac u; rw [hcard_H] at this; omega)
    have hinter_pos : 0 < #(H.neighborFinset u ∩ H.neighborFinset v) := by
      have hu_lt : #W' < 2 * H.degree u := by
        have hv := hdeg_H u; exact_mod_cast (by nlinarith : (#W' : ℝ) < 2 * H.degree u)
      have hv_lt : #W' < 2 * H.degree v := by
        have hv := hdeg_H v; exact_mod_cast (by nlinarith : (#W' : ℝ) < 2 * H.degree v)
      have hunion_le : #(H.neighborFinset u ∪ H.neighborFinset v) ≤ #W' := by
        rw [← hcard_H]; exact card_le_univ _
      have hinc := card_union_add_card_inter (H.neighborFinset u) (H.neighborFinset v)
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hinc; omega
    obtain ⟨w, hw⟩ := card_pos.mp hinter_pos
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    refine hcf {u, v, w} ⟨fun a ha b hb hab ↦ ?_,
      by rw [card_insert_of_notMem (by simp [hv_adj.ne, hw.1.ne]), card_pair hw.2.ne]⟩
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | exact hv_adj | exact hv_adj.symm | exact hw.1 |
        exact hw.1.symm | exact hw.2 | exact hw.2.symm
  exact ⟨W', hW'_W, hW'_lb_W, hW'_even, hHam, hTri, hHam.connected,
    hHam.exists_isPerfectMatching (by rw [hcard_H]; exact hW'_even)⟩

end AlmostComplete

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On any nonempty finite types `U` and `V`, the two parts of `completeBipartiteGraph U V` form
a strongly `ε`-uniform pair for every `0 < ε`. -/
theorem isStronglyUniform_completeBipartite (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    [DecidableRel (completeBipartiteGraph U V).Adj] {ε : ℝ} (hε : 0 < ε) :
    (completeBipartiteGraph U V).IsStronglyUniform ε
      (univ.image Sum.inl) (univ.image Sum.inr) := by
  let s : Finset (U ⊕ V) := univ.image Sum.inl; let t : Finset (U ⊕ V) := univ.image Sum.inr
  have hdisj : Disjoint s t := Finset.disjoint_left.mpr fun _ hs ht ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp hs; obtain ⟨_, _, h⟩ := mem_image.mp ht; cases h
  have hed_one : ∀ {s' t' : Finset (U ⊕ V)}, s' ⊆ s → t' ⊆ t → s'.Nonempty → t'.Nonempty →
      (completeBipartiteGraph U V).edgeDensity s' t' = 1 := fun {s' t'} hs' ht' hs'_ne ht'_ne ↦ by
    have hinter : (completeBipartiteGraph U V).interedges s' t' = s' ×ˢ t' := by
      ext ⟨x, y⟩; simp only [mem_interedges_iff, mem_product]
      refine ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, ?_⟩⟩
      obtain ⟨_, _, rfl⟩ := mem_image.mp (hs' hx); obtain ⟨_, _, rfl⟩ := mem_image.mp (ht' hy); simp
    rw [edgeDensity_def, hinter, card_product, Nat.cast_mul]
    exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hs'_ne.card_pos.ne')
      (Nat.cast_ne_zero.mpr ht'_ne.card_pos.ne'))
  have hs_ne : s.Nonempty := Nonempty.image ⟨Classical.arbitrary U, mem_univ _⟩ _
  have ht_ne : t.Nonempty := Nonempty.image ⟨Classical.arbitrary V, mem_univ _⟩ _
  have hst_one : (completeBipartiteGraph U V).edgeDensity s t = 1 :=
    hed_one Subset.rfl Subset.rfl hs_ne ht_ne
  refine ⟨hdisj, fun s' hs' t' ht' hs'_card ht'_card ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hs'_ne : s'.Nonempty := card_pos.mp
      (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hs_ne.card_pos) hε).trans_le hs'_card))
    have ht'_ne : t'.Nonempty := card_pos.mp
      (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr ht_ne.card_pos) hε).trans_le ht'_card))
    rw [hed_one hs' ht' hs'_ne ht'_ne, hst_one, sub_self, abs_zero]; exact hε
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    have hsub : (completeBipartiteGraph U V).neighborFinset (Sum.inl u) ∩ t = t := by
      rw [inter_eq_right]; intro y hy; obtain ⟨_, _, rfl⟩ := mem_image.mp hy; simp
    rw [hsub, hst_one, Rat.cast_one, one_mul]; exact div_le_self (Nat.cast_nonneg _) (by norm_num)
  · obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    have hsub : (completeBipartiteGraph U V).neighborFinset (Sum.inr v) ∩ s = s := by
      rw [inter_eq_right]; intro x hx; obtain ⟨_, _, rfl⟩ := mem_image.mp hx; simp
    rw [hsub, hst_one, Rat.cast_one, one_mul]; exact div_le_self (Nat.cast_nonneg _) (by norm_num)

/-- Negative witness: a bipartite pair with positive edge density `1 / 2` fails to be strongly
uniform when one vertex in `s` is isolated. -/
theorem not_isStronglyUniform_with_isolated :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 2)) (_ : DecidableRel G.Adj),
      (G.edgeDensity (univ.image Sum.inl) (univ.image Sum.inr) : ℝ) = 1 / 2 ∧
      ¬G.IsStronglyUniform (1 / 2 : ℝ) (univ.image Sum.inl) (univ.image Sum.inr) := by
  classical
  let G : SimpleGraph (Fin 2 ⊕ Fin 2) :=
    { Adj := fun a b ↦
        (a = Sum.inl 0 ∧ ∃ y, b = Sum.inr y) ∨ (b = Sum.inl 0 ∧ ∃ x, a = Sum.inr x)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;> cases h⟩ }
  have hed : G.edgeDensity (univ.image Sum.inl) (univ.image Sum.inr) = 1 / 2 := by
    rw [edgeDensity_def]
    have hinter : G.interedges (univ.image Sum.inl) (univ.image Sum.inr) =
        {(Sum.inl 0, Sum.inr 0), (Sum.inl 0, Sum.inr 1)} := by
      ext ⟨a, b⟩
      simp only [mem_interedges_iff, mem_image, mem_univ, true_and, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩, hab⟩; fin_cases a' <;> fin_cases b' <;> simp_all [G]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, Or.inl ⟨rfl, 0, rfl⟩⟩
        · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩, Or.inl ⟨rfl, 1, rfl⟩⟩
    rw [show #(G.interedges (univ.image Sum.inl) (univ.image Sum.inr)) = 2 by rw [hinter]; decide,
      show #(univ.image Sum.inl : Finset (Fin 2 ⊕ Fin 2)) = 2 by decide,
      show #(univ.image Sum.inr : Finset (Fin 2 ⊕ Fin 2)) = 2 by decide]; norm_num
  refine ⟨G, inferInstance, by rw [hed]; norm_num, fun hsu ↦ ?_⟩
  have hdeg := hsu.card_neighborFinset_inter_left (by simp : Sum.inl (1 : Fin 2) ∈ _)
  have h0 : G.neighborFinset (Sum.inl (1 : Fin 2)) ∩ univ.image Sum.inr = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      rw [mem_inter, mem_neighborFinset] at hy; rcases hy.1 with ⟨h, _⟩ | ⟨_, _, h⟩ <;> cases h
  rw [hed, h0, card_empty, show #(univ.image Sum.inr : Finset (Fin 2 ⊕ Fin 2)) = 2 by decide]
    at hdeg; norm_num at hdeg

/-- Non-vacuity witness for `SimpleGraph.exists_walk_isPath_of_isStronglyUniform`: `K_{N, N}` at
`ε = 1 / 200`, `d = 1`, `N = max n' 3` gives an explicit length-`3` path between the two parts. -/
theorem exists_walk_isPath_completeBipartite_witness :
    ∃ (N : ℕ) (_ : 0 < N) (_ : DecidableRel (completeBipartiteGraph (Fin N) (Fin N)).Adj),
      (completeBipartiteGraph (Fin N) (Fin N)).IsStronglyUniform (1 / 200 : ℝ)
        (univ.image Sum.inl) (univ.image Sum.inr) ∧
      ∃ p : (completeBipartiteGraph (Fin N) (Fin N)).Walk
          (Sum.inl ⟨0, ‹0 < N›⟩) (Sum.inr ⟨0, ‹0 < N›⟩),
        p.IsPath ∧ p.length = 3 := by
  classical
  obtain ⟨n', hn'⟩ := exists_walk_isPath_of_isStronglyUniform (ε := 1 / 200) (d := 1)
    (by norm_num) (by norm_num)
  set N := max n' 3; have hN_pos : 0 < N := lt_of_lt_of_le (by omega) (le_max_right _ _)
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  let s : Finset (Fin N ⊕ Fin N) := univ.image Sum.inl
  let t : Finset (Fin N ⊕ Fin N) := univ.image Sum.inr
  have hsu : (completeBipartiteGraph (Fin N) (Fin N)).IsStronglyUniform (1 / 200 : ℝ) s t :=
    isStronglyUniform_completeBipartite (Fin N) (Fin N) (ε := 1 / 200) (by norm_num)
  have hs_card : #s = N := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  have ht_card : #t = N := by
    rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hd : ((completeBipartiteGraph (Fin N) (Fin N)).edgeDensity s t : ℝ) = 1 := by
    have hinter : (completeBipartiteGraph (Fin N) (Fin N)).interedges s t = s ×ˢ t := by
      ext ⟨x, y⟩; simp only [mem_interedges_iff, mem_product]
      refine ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, ?_⟩⟩
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx; obtain ⟨_, _, rfl⟩ := mem_image.mp hy; simp
    rw [edgeDensity_def, hinter, card_product, hs_card, ht_card]
    push_cast; have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'; field_simp
  have hkub : (3 : ℝ) ≤ 2 * (1 - 2 * (1 / 200 : ℝ) / 1) * min #s #t := by
    rw [hs_card, ht_card, min_self]
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_max_right n' 3
    linarith only [hN3]
  obtain ⟨p, hp, hlen⟩ := hn' (completeBipartiteGraph (Fin N) (Fin N)) hsu hd
    (by rw [hs_card]; exact le_max_left _ _) (by rw [ht_card]; exact le_max_left _ _)
    (v₁ := Sum.inl ⟨0, hN_pos⟩) (v₂ := Sum.inr ⟨0, hN_pos⟩)
    (by simp [s]) (by simp [t]) ⟨1, rfl⟩ le_rfl hkub
  exact ⟨N, hN_pos, inferInstance, hsu, p, hp, hlen⟩

/-- Erratum sharpness witness for `SimpleGraph.almostComplete_minDegree_subset`: on `K_2 = ⊤`
with `ε = 1 / 100`, `K_2` misses `0 ≤ ε * 2 ^ 2` edges, yet every vertex has degree `1 < 8 / 5`, so
the low-degree set has cardinality `2 > √ε * 2 = 1 / 5`. Thus `1 ≤ 2 * √ε * s` cannot be dropped. -/
theorem almostComplete_small_s_counterexample_fin2 :
    (#(((⊤ : SimpleGraph (Fin 2))ᶜ).edgeFinset) : ℝ) ≤
        (1 / 100 : ℝ) * (Fintype.card (Fin 2) : ℝ) ^ 2 ∧
      √(1 / 100 : ℝ) * Fintype.card (Fin 2) <
        #(univ.filter fun v : Fin 2 ↦
          ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ) <
            (1 - 2 * √(1 / 100 : ℝ)) * Fintype.card (Fin 2)) := by
  have hsqrt : √(1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcompl : ((⊤ : SimpleGraph (Fin 2))ᶜ).edgeFinset = ∅ := by ext e; simp
  have hfilt : (univ.filter fun v : Fin 2 ↦ ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ) <
      (1 - 2 * √(1 / 100 : ℝ)) * Fintype.card (Fin 2)) = univ := by
    ext v
    simp only [mem_filter, mem_univ, true_and, complete_graph_degree, Fintype.card_fin, hsqrt]
    norm_num
  rw [hcompl, card_empty, hfilt, card_univ, Fintype.card_fin, hsqrt]; norm_num

/-- Non-vacuity witness for `SimpleGraph.exists_clique_three_and_hamiltonian_of_almostComplete`:
`K = ⊤ \ SimpleGraph.edge 0 1` on `Fin 11` at `ε = 1 / 121` and `W = univ` yields an even-order
induced subgraph of order ≥ 9 that is Hamiltonian, connected, has a triangle, and has a perfect
matching. -/
theorem almostComplete_fin11_minus_edge_witness :
    ∃ (K : SimpleGraph (Fin 11)) (_ : DecidableRel K.Adj),
      K = (⊤ : SimpleGraph (Fin 11)) \ SimpleGraph.edge 0 1 ∧
      ∃ W' ⊆ (univ : Finset (Fin 11)),
        (9 : ℝ) ≤ #W' ∧ Even #W' ∧
        (K.induce (W' : Set (Fin 11))).IsHamiltonian ∧
        ¬(K.induce (W' : Set (Fin 11))).CliqueFree 3 ∧
        (K.induce (W' : Set (Fin 11))).Connected ∧
        ∃ M : (K.induce (W' : Set (Fin 11))).Subgraph, M.IsPerfectMatching := by
  classical
  let K : SimpleGraph (Fin 11) := (⊤ : SimpleGraph (Fin 11)) \ SimpleGraph.edge 0 1
  have hsqrt : √(1 / 121 : ℝ) = 1 / 11 := by
    rw [show (1 / 121 : ℝ) = (1 / 11) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hK_compl : Kᶜ = SimpleGraph.edge (0 : Fin 11) 1 := by
    ext u v; by_cases huv : u = v <;> simp [K]
  have hedge_card : #(Kᶜ.edgeFinset) = 1 := by
    have h01 : (0 : Fin 11) ≠ 1 := by decide
    have heq : Kᶜ.edgeFinset = {s(0, 1)} := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, hK_compl, edge_adj, Sym2.eq_iff, mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h.elim (fun ⟨a, b⟩ ↦ .inl ⟨a, b⟩) (fun ⟨a, b⟩ ↦ .inr ⟨a, b⟩),
        fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨.inl ⟨a, b⟩, by simp [a, b, h01]⟩)
          (fun ⟨a, b⟩ ↦ ⟨.inr ⟨a, b⟩, by simp [a, b, h01.symm]⟩)⟩
    rw [heq, card_singleton]
  have hs : 1 / √(1 / 121 : ℝ) ≤ Fintype.card (Fin 11) := by rw [hsqrt, Fintype.card_fin]; norm_num
  have hmiss : (#(Kᶜ.edgeFinset) : ℝ) ≤ (1 / 121 : ℝ) * (Fintype.card (Fin 11) : ℝ) ^ 2 := by
    rw [hedge_card, Fintype.card_fin]; norm_num
  have hW : 11 * √(1 / 121 : ℝ) * Fintype.card (Fin 11) ≤ #(univ : Finset (Fin 11)) := by
    rw [hsqrt, card_univ, Fintype.card_fin]; norm_num
  obtain ⟨W', hW'_sub, hW'_lb, hW'_ev, hHam, hTri, hConn, hMatch⟩ :=
    exists_clique_three_and_hamiltonian_of_almostComplete K (by norm_num) hs hmiss hW
  refine ⟨K, inferInstance, rfl, W', hW'_sub, ?_, hW'_ev, hHam, hTri, hConn, hMatch⟩
  rw [card_univ, Fintype.card_fin, hsqrt] at hW'_lb; linarith

end Witnesses

end SimpleGraph
