/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.SignedPrism
public import PaperLib.Combinatorics.StructuralDecomposition.SignedLift

import TauCeti.Combinatorics.Graph.Connectivity.Menger.SetToSet
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Excluded Minors from Two Vertex-Disjoint Odd Cycles

This module proves that if a finite loopless `3`-vertex-connected multigraph `G` contains two
vertex-disjoint `sig`-odd cycles `C₁, C₂` of length at least `3`, then the signed binary
coextension `signedCoext G sig` contains a minor isomorphic to either `M*(K₅)` or
`fanoMatroid✶` (`Matroid.exists_k5_or_fanoDual_of_two_disjoint_odd_cycles`).

As an immediate corollary (`Matroid.OddCyclePair.hasIsoMinor_bondK5_or_fanoDual`), every
`OddCyclePair` in a finite `3`-connected simple graph yields a minor isomorphic to `M*(K₅)` or
`fanoMatroid✶`.

## Proof Overview

1. By Menger's theorem (`Graph.forall_exists_reachable_deleteVerts_iff_exists_paths`) with `k = 3`,
   `3`-vertex-connectivity yields three pairwise vertex-disjoint paths `P₀, P₁, P₂` from
   `V(C₁)` to `V(C₂)` internally disjoint from `V(C₁) ∪ V(C₂)`.
2. Splitting `C₁` at the three attachment vertices `a₀, a₁, a₂` and `C₂` at `b₀, b₁, b₂` produces a
   subdivision of `triangularPrism` consisting of `9` internally disjoint, edge-disjoint paths.
3. Deleting all edges outside the subdivision and contracting all but one representative edge per
   path yields a minor of `signedCoext G sig` isomorphic to `signedCoext triangularPrism sig'`
   with `IsOddPrismSig sig'`, whence `Matroid.signedPrism_hasIsoMinor_k5_or_fanoDual` concludes.
-/

@[expose] public section

open Set Function
open scoped Graph Matroid

namespace Matroid

variable {α β : Type*}

/-! ### 1. Walk Incidence & Cycle-Space Path Helpers -/

section WalkHelpers

private lemma walk_mem_support_of_inc_of_mem_edges {G : Graph α β} {x y w : α} {e : β}
    (p : G.Walk x y) (he : e ∈ p.edges) (hw : G.Inc e w) : w ∈ p.support := by
  induction p with
  | nil => simp at he
  | cons f hf q ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons] at he
    simp only [Graph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | heq
    · rcases hw.eq_or_eq_of_isLink hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr q.start_mem_support
    · exact Or.inr (ih heq)

private lemma walk_mem_edgeSet_of_mem_edges {G : Graph α β} {x y : α} {e : β}
    (p : G.Walk x y) (he : e ∈ p.edges) : e ∈ E(G) := by
  induction p with
  | nil => simp at he
  | cons f hf q ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | heq
    · exact hf.edge_mem
    · exact ih heq

private lemma walk_mem_vertexSet_of_mem_support {G : Graph α β} {x y w : α}
    (p : G.Walk x y) (hx : x ∈ V(G)) (hw : w ∈ p.support) : w ∈ V(G) := by
  induction p with
  | nil =>
    rw [Graph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hx
  | cons f hf q ih =>
    simp only [Graph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact hf.left_mem
    · exact ih hf.right_mem hwq

private lemma sum_graphIncVec_path {G : Graph α β} [DecidableEq α] [DecidableEq β]
    {x y : α} (p : G.Walk x y) (hp : p.IsPath) (v : α) :
    (∑ e ∈ p.edges.toFinset, graphIncVec G e v) =
      (if v = x then (1 : ZMod 2) else 0) + (if v = y then 1 else 0) := by
  induction p with
  | nil =>
    simp only [Graph.Walk.edges_nil, List.toFinset_nil, Finset.sum_empty]
    have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
    exact (h2 _).symm
  | @cons a b c f hf q ih =>
    have htr := hp.isTrail
    have ⟨hq_path, ha_not⟩ := (Graph.Walk.isPath_cons f hf q).mp hp
    have hf_not : f ∉ q.edges := ((Graph.Walk.isTrail_cons f hf q).mp htr).2
    rw [Graph.Walk.edges_cons, List.toFinset_cons,
      Finset.sum_insert (by rwa [List.mem_toFinset]), ih hq_path,
      graphIncVec_of_isLink hf v]
    have hlhs : ∀ (P Q R : Prop) (d1 : Decidable P) (d2 : Decidable Q)
        (d3 : Decidable Q) (d4 : Decidable R) (d5 : Decidable P) (d6 : Decidable R),
        ((@ite _ P d1 (1 : ZMod 2) 0 + @ite _ Q d2 1 0) +
          (@ite _ Q d3 1 0 + @ite _ R d4 1 0)) =
        @ite _ P d5 1 0 + @ite _ R d6 1 0 := by
      intro P Q R d1 d2 d3 d4 d5 d6
      by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
        simp only [hP, hQ, hR, ↓reduceIte] <;> decide
    exact hlhs (v = a) (v = b) (v = c) _ _ _ _ _ _

private lemma graphIncVec_eq_zero_of_not_inc {G : Graph α β} {e : β} {v : α}
    (h : ¬ G.Inc e v) : graphIncVec G e v = 0 := by
  by_contra hne
  have h1 : graphIncVec G e v = 1 := by
    generalize graphIncVec G e v = t at hne ⊢; revert t hne; decide
  exact h (graphIncVec_eq_one_iff.mp h1).1

private lemma const_on_path_step {G : Graph α β} [Finite E(G)]
    {z : G.cycleMatroid.E → ZMod 2} (hz : z ∈ G.cycleMatroid.binaryCycleSpace)
    {Esub : Set β} (hsupp : ∀ e : G.cycleMatroid.E, e.val ∉ Esub → z e = 0)
    {a b c : α} {f : β} (hf : G.IsLink f a b) (q : G.Walk b c)
    (hp : (Graph.Walk.cons f hf q).IsPath)
    (hint : ∀ w ∈ (Graph.Walk.cons f hf q).support, w ≠ a → w ≠ c →
      ∀ e ∈ Esub, G.Inc e w → e ∈ (Graph.Walk.cons f hf q).edges)
    (hq_const : ∀ e₁ e₂ : G.cycleMatroid.E, e₁.val ∈ q.edges → e₂.val ∈ q.edges → z e₁ = z e₂) :
    ∀ e₁ e₂ : G.cycleMatroid.E,
      e₁.val ∈ (Graph.Walk.cons f hf q).edges → e₂.val ∈ (Graph.Walk.cons f hf q).edges →
      z e₁ = z e₂ := by
  classical
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  have hdeg := (mem_cycleMatroid_binaryCycleSpace_iff G).mp hz
  cases q with
  | nil =>
    intro e₁ e₂ h1 h2
    simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_singleton] at h1 h2
    exact congr_arg z (Subtype.ext (h1.trans h2.symm))
  | cons f' hf' q' =>
    rename_i d
    have htr := hp.isTrail
    have ⟨hq_path, ha_not⟩ := (Graph.Walk.isPath_cons f hf _).mp hp
    have hf_not : f ∉ (Graph.Walk.cons f' hf' q').edges :=
      ((Graph.Walk.isTrail_cons f hf _).mp htr).2
    have hab : a ≠ b := fun h ↦ by rw [h] at ha_not; exact ha_not (Graph.Walk.start_mem_support _)
    have ⟨_, hb_not⟩ := (Graph.Walk.isPath_cons f' hf' q').mp hq_path
    have hbc : b ≠ c := fun h ↦ by rw [h] at hb_not; exact hb_not q'.end_mem_support
    have hbd : b ≠ d := fun h ↦ by rw [h] at hb_not; exact hb_not q'.start_mem_support
    have hfM : f ∈ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact hf.edge_mem
    have hf'M : f' ∈ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact hf'.edge_mem
    have hff'_ne : (⟨f, hfM⟩ : G.cycleMatroid.E) ≠ ⟨f', hf'M⟩ := fun h ↦
      hf_not (by rw [Graph.Walk.edges_cons, List.mem_cons]; exact Or.inl (Subtype.mk.inj h))
    have hdeg_b := hdeg b
    have hterm_zero : ∀ e : G.cycleMatroid.E,
        e ≠ ⟨f, hfM⟩ → e ≠ ⟨f', hf'M⟩ → z e * graphIncVec G e.val b = 0 := fun e he1 he2 ↦ by
      by_cases heSub : e.val ∈ Esub
      · by_cases hinc : G.Inc e.val b
        · have hbp : b ∈ (Graph.Walk.cons f hf (Graph.Walk.cons f' hf' q')).support := by simp
          have hep := hint b hbp hab.symm hbc e.val heSub hinc
          simp only [Graph.Walk.edges_cons, List.mem_cons] at hep
          rcases hep with hEq | hEq | hq'
          · exact (he1 (Subtype.ext hEq)).elim
          · exact (he2 (Subtype.ext hEq)).elim
          · exact (hb_not (walk_mem_support_of_inc_of_mem_edges q' hq' hinc)).elim
        · rw [graphIncVec_eq_zero_of_not_inc hinc, mul_zero]
      · rw [hsupp e heSub, zero_mul]
    have hsum2 : (∑ e : G.cycleMatroid.E, z e * graphIncVec G e.val b) =
        z ⟨f, hfM⟩ * graphIncVec G f b + z ⟨f', hf'M⟩ * graphIncVec G f' b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨f, hfM⟩)]
      congr 1
      exact Finset.sum_eq_single ⟨f', hf'M⟩
        (fun e he hne ↦ hterm_zero e (Finset.mem_erase.mp he).1 hne)
        (fun hm ↦ (hm (Finset.mem_erase.mpr ⟨hff'_ne.symm, Finset.mem_univ _⟩)).elim)
    rw [hsum2, graphIncVec_of_isLink hf b, graphIncVec_of_isLink hf' b] at hdeg_b
    simp only [hab.symm, hbd, ↓reduceIte, zero_add, add_zero, mul_one] at hdeg_b
    have hzf : z ⟨f, hfM⟩ = z ⟨f', hf'M⟩ := by
      generalize z ⟨f, hfM⟩ = t1 at hdeg_b ⊢; generalize z ⟨f', hf'M⟩ = t2 at hdeg_b ⊢
      revert t1 t2 hdeg_b; decide
    intro e₁ e₂ h1 h2
    rw [Graph.Walk.edges_cons, List.mem_cons] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact congr_arg z (Subtype.ext (h1.trans h2.symm))
    · rw [show e₁ = ⟨f, hfM⟩ from Subtype.ext h1, hzf]
      exact hq_const ⟨f', hf'M⟩ e₂ (by simp) h2
    · rw [show e₂ = ⟨f, hfM⟩ from Subtype.ext h2, hzf]
      exact hq_const e₁ ⟨f', hf'M⟩ h1 (by simp)
    · exact hq_const e₁ e₂ h1 h2

private lemma const_on_path_of_degree_zero {G : Graph α β} [Finite E(G)]
    {z : G.cycleMatroid.E → ZMod 2} (hz : z ∈ G.cycleMatroid.binaryCycleSpace)
    {Esub : Set β} (hsupp : ∀ e : G.cycleMatroid.E, e.val ∉ Esub → z e = 0)
    {x y : α} (p : G.Walk x y) (hp : p.IsPath)
    (hp_sub : ∀ e ∈ p.edges, e ∈ Esub)
    (hint : ∀ w ∈ p.support, w ≠ x → w ≠ y → ∀ e ∈ Esub, G.Inc e w → e ∈ p.edges) :
    ∀ e₁ e₂ : G.cycleMatroid.E, e₁.val ∈ p.edges → e₂.val ∈ p.edges → z e₁ = z e₂ := by
  induction p with
  | nil => intro _ _ h1; simp at h1
  | @cons a b c f hf q ih =>
    have ⟨hq_path, ha_not⟩ := (Graph.Walk.isPath_cons f hf q).mp hp
    have hq_sub : ∀ e ∈ q.edges, e ∈ Esub := fun e he ↦
      hp_sub e (by rw [Graph.Walk.edges_cons, List.mem_cons]; exact Or.inr he)
    refine const_on_path_step hz hsupp hf q hp hint
      (ih hq_path hq_sub fun w hw hwb hwc e heSub heInc ↦ ?_)
    have hwa : w ≠ a := fun h ↦ ha_not (h ▸ hw)
    have hep := hint w (by rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem a hw)
      hwa hwc e heSub heInc
    rw [Graph.Walk.edges_cons, List.mem_cons] at hep
    rcases hep with rfl | hrest
    · exact (heInc.eq_or_eq_of_isLink hf).elim (fun h ↦ (hwa h).elim) (fun h ↦ (hwb h).elim)
    · exact hrest

end WalkHelpers

/-! ### 2. Cycle Rotation and Three-Way Splitting -/

section CycleSplit

private lemma cycle_split_two {G : Graph α β} {u x : α} (C : G.Walk u u) (hC : C.IsCycle)
    (hx : x ∈ C.support) (hux : u ≠ x) :
    ∃ (p₁ : G.Walk u x) (p₂ : G.Walk x u),
      p₁.IsPath ∧ p₂.IsPath ∧
      p₁.append p₂ = C ∧
      p₁.edges.Disjoint p₂.edges ∧
      p₁.support.tail.Disjoint p₂.support.tail ∧
      (∀ w ∈ p₁.support, w ∈ p₂.support → w = u ∨ w = x) := by
  classical
  let p₁ := C.takeUntil x hx
  let p₂ := C.dropUntil x hx
  have happ : p₁.append p₂ = C := Graph.Walk.takeUntil_append_dropUntil C hx
  have hsup : C.support = p₁.support ++ p₂.support.tail := by
    rw [← happ, Graph.Walk.support_append]
  have hedg : C.edges = p₁.edges ++ p₂.edges := by
    rw [← happ, Graph.Walk.edges_append]
  have htail_eq : C.support.tail = p₁.support.tail ++ p₂.support.tail := by
    rw [hsup]
    cases hp1 : p₁ with
    | nil => exact (hux rfl).elim
    | cons _ _ _ => simp
  have hnodup : (p₁.support.tail ++ p₂.support.tail).Nodup := htail_eq ▸ hC.support_tail_nodup
  have ⟨hnd1, hnd2, hdisj_t0⟩ := List.nodup_append.mp hnodup
  have hdisj_t : p₁.support.tail.Disjoint p₂.support.tail := fun _ h1 h2 ↦ hdisj_t0 _ h1 _ h2 rfl
  have hdisj_e : p₁.edges.Disjoint p₂.edges := fun _ h1 h2 ↦
    (List.nodup_append.mp (hedg ▸ (Graph.Walk.isTrail_def C).mp hC.isTrail)).2.2 _ h1 _ h2 rfl
  have hu_mem_t2 : u ∈ p₂.support.tail := by
    cases hp2 : p₂ with
    | nil => exact (hux rfl).elim
    | cons _ _ q => simp [Graph.Walk.end_mem_support]
  have hx_mem_t1 : x ∈ p₁.support.tail := by
    cases hp1 : p₁ with
    | nil => exact (hux rfl).elim
    | cons _ _ q => simp [Graph.Walk.end_mem_support]
  have hp₁_path : p₁.IsPath := by
    rw [Graph.Walk.isPath_def]
    cases hp1 : p₁ with
    | nil => simp
    | cons e h q =>
      rw [Graph.Walk.support_cons, List.nodup_cons]
      refine ⟨fun hu_in ↦ hdisj_t (by simpa [hp1] using hu_in) hu_mem_t2, by simpa [hp1] using hnd1⟩
  have hp₂_path : p₂.IsPath := by
    rw [Graph.Walk.isPath_def]
    cases hp2 : p₂ with
    | nil => simp
    | cons e h q =>
      rw [Graph.Walk.support_cons, List.nodup_cons]
      refine ⟨fun hx_in ↦ hdisj_t hx_mem_t1 (by simpa [hp2] using hx_in), by simpa [hp2] using hnd2⟩
  refine ⟨p₁, p₂, hp₁_path, hp₂_path, happ, hdisj_e, hdisj_t, fun w hw1 hw2 ↦ ?_⟩
  have hw1' : w = u ∨ w ∈ p₁.support.tail := by
    cases hp1 : p₁ with
    | nil => exact (hux rfl).elim
    | cons _ _ q => simpa [hp1] using hw1
  have hw2' : w = x ∨ w ∈ p₂.support.tail := by
    cases hp2 : p₂ with
    | nil => exact (hux rfl).elim
    | cons _ _ q => simpa [hp2] using hw2
  rcases hw1' with rfl | h1
  · exact Or.inl rfl
  · rcases hw2' with rfl | h2
    · exact Or.inr rfl
    · exact (hdisj_t h1 h2).elim

private lemma cycle_rotate {G : Graph α β} {u x : α} (C : G.Walk u u) (hC : C.IsCycle)
    (hx : x ∈ C.support) :
    ∃ C' : G.Walk x x, C'.IsCycle ∧
      (∀ w, w ∈ C'.support ↔ w ∈ C.support) ∧
      (∀ e, e ∈ C'.edges ↔ e ∈ C.edges) := by
  by_cases hux : u = x
  · subst hux; exact ⟨C, hC, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  · obtain ⟨p₁, p₂, hp₁, hp₂, happ, hde, hdt, _⟩ := cycle_split_two C hC hx hux
    have hpos : 0 < p₂.length ∨ 0 < p₁.length := Or.inr (by
      cases hp1 : p₁ with
      | nil => exact (hux rfl).elim
      | cons _ _ _ => simp)
    refine ⟨p₂.append p₁, hp₂.isCycle_append hp₁ hdt.symm hde.symm hpos, fun w ↦ ?_, fun e ↦ ?_⟩
    · rw [← happ, Graph.Walk.support_append, Graph.Walk.support_append]
      constructor
      · intro hw
        simp only [List.mem_append] at hw ⊢
        rcases hw with hw | hw
        · by_cases hwx : w = x
          · exact Or.inl (hwx ▸ p₁.end_mem_support)
          · exact Or.inr (by
              cases hp2 : p₂ with
              | nil => exact (hux rfl).elim
              | cons _ _ _ =>
                rw [hp2, Graph.Walk.support_cons, List.mem_cons] at hw
                simpa [hp2] using hw.resolve_left hwx)
        · exact Or.inl (List.mem_of_mem_tail hw)
      · intro hw
        simp only [List.mem_append] at hw ⊢
        rcases hw with hw | hw
        · by_cases hwu : w = u
          · exact Or.inl (hwu ▸ p₂.end_mem_support)
          · exact Or.inr (by
              cases hp1 : p₁ with
              | nil => exact (hux rfl).elim
              | cons _ _ _ =>
                rw [hp1, Graph.Walk.support_cons, List.mem_cons] at hw
                simpa [hp1] using hw.resolve_left hwu)
        · exact Or.inl (List.mem_of_mem_tail hw)
    · rw [← happ, Graph.Walk.edges_append, Graph.Walk.edges_append,
        List.mem_append, List.mem_append, or_comm]

private lemma path_split_at {G : Graph α β} {x y z : α} (p : G.Walk x y) (hp : p.IsPath)
    (hz : z ∈ p.support) :
    ∃ (p₁ : G.Walk x z) (p₂ : G.Walk z y),
      p₁.IsPath ∧ p₂.IsPath ∧
      p₁.append p₂ = p ∧
      p₁.edges.Disjoint p₂.edges ∧
      (∀ w ∈ p₁.support, w ∈ p₂.support → w = z) := by
  classical
  let p₁ := p.takeUntil z hz
  let p₂ := p.dropUntil z hz
  have happ : p₁.append p₂ = p := Graph.Walk.takeUntil_append_dropUntil p hz
  have hsup : p.support = p₁.support ++ p₂.support.tail := by
    rw [← happ, Graph.Walk.support_append]
  have hedg : p.edges = p₁.edges ++ p₂.edges := by
    rw [← happ, Graph.Walk.edges_append]
  have ⟨hnd1, hnd2t, hdisj0⟩ := List.nodup_append.mp (hsup ▸ hp.support_nodup)
  have hdisj : p₁.support.Disjoint p₂.support.tail := fun _ h1 h2 ↦ hdisj0 _ h1 _ h2 rfl
  have hp₁_path : p₁.IsPath := (Graph.Walk.isPath_def p₁).mpr hnd1
  have hp₂_path : p₂.IsPath := by
    rw [Graph.Walk.isPath_def]
    cases hp2 : p₂ with
    | nil => simp
    | cons _ _ q =>
      rw [Graph.Walk.support_cons, List.nodup_cons]
      refine ⟨fun hz_in ↦ hdisj p₁.end_mem_support (by simpa [hp2] using hz_in),
        by simpa [hp2] using hnd2t⟩
  have hdisj_e : p₁.edges.Disjoint p₂.edges := fun _ h1 h2 ↦
    (List.nodup_append.mp (hedg ▸ (Graph.Walk.isTrail_def p).mp hp.isTrail)).2.2 _ h1 _ h2 rfl
  refine ⟨p₁, p₂, hp₁_path, hp₂_path, happ, hdisj_e, fun w hw1 hw2 ↦ ?_⟩
  cases hp2 : p₂ with
  | nil => simpa [hp2] using hw2
  | cons _ _ q =>
    rw [hp2, Graph.Walk.support_cons, List.mem_cons] at hw2
    rcases hw2 with rfl | hw2t
    · rfl
    · exact (hdisj hw1 (by simpa [hp2] using hw2t)).elim

private lemma cycle_split_three {G : Graph α β} {u : α} (C : G.Walk u u) (hC : C.IsCycle)
    {x₀ x₁ x₂ : α} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hx₀ : x₀ ∈ C.support) (hx₁ : x₁ ∈ C.support) (hx₂ : x₂ ∈ C.support) :
    ∃ (Q₀₁ : G.Walk x₀ x₁) (Q₁₂ : G.Walk x₁ x₂) (Q₀₂ : G.Walk x₀ x₂),
      Q₀₁.IsPath ∧ Q₁₂.IsPath ∧ Q₀₂.IsPath ∧
      Q₀₁.edges.Disjoint Q₁₂.edges ∧
      Q₀₁.edges.Disjoint Q₀₂.edges ∧
      Q₁₂.edges.Disjoint Q₀₂.edges ∧
      (∀ e, e ∈ C.edges ↔ e ∈ Q₀₁.edges ∨ e ∈ Q₁₂.edges ∨ e ∈ Q₀₂.edges) ∧
      (∀ w ∈ Q₀₁.support, w ∈ C.support) ∧
      (∀ w ∈ Q₁₂.support, w ∈ C.support) ∧
      (∀ w ∈ Q₀₂.support, w ∈ C.support) ∧
      (∀ w ∈ Q₀₁.support, w ≠ x₀ → w ≠ x₁ → w ∉ Q₁₂.support ∧ w ∉ Q₀₂.support) ∧
      (∀ w ∈ Q₁₂.support, w ≠ x₁ → w ≠ x₂ → w ∉ Q₀₁.support ∧ w ∉ Q₀₂.support) ∧
      (∀ w ∈ Q₀₂.support, w ≠ x₀ → w ≠ x₂ → w ∉ Q₀₁.support ∧ w ∉ Q₁₂.support) := by
  obtain ⟨C', hC', hsupC', hedgC'⟩ := cycle_rotate C hC hx₀
  obtain ⟨q, r, hq, hr, hqr, hde_qr, _, hmeet_qr⟩ :=
    cycle_split_two C' hC' ((hsupC' x₁).mpr hx₁) h01
  have hsup_qr : ∀ w, w ∈ C.support ↔ w ∈ q.support ∨ w ∈ r.support := fun w ↦ by
    rw [← hsupC', ← hqr, Graph.Walk.support_append, List.mem_append]
    exact ⟨fun h ↦ h.elim Or.inl (fun ht ↦ Or.inr (List.mem_of_mem_tail ht)),
      fun h ↦ h.elim Or.inl fun hrw ↦ by
        by_cases hwx : w = x₁
        · exact Or.inl (hwx ▸ q.end_mem_support)
        · exact Or.inr (by
            cases hr' : r with
            | nil => exact (h01 rfl).elim
            | cons _ _ _ =>
              rw [hr', Graph.Walk.support_cons, List.mem_cons] at hrw
              simpa [hr'] using hrw.resolve_left hwx)⟩
  have hedg_qr : ∀ e, e ∈ C.edges ↔ e ∈ q.edges ∨ e ∈ r.edges := fun e ↦ by
    rw [← hedgC', ← hqr, Graph.Walk.edges_append, List.mem_append]
  rcases (hsup_qr x₂).mp hx₂ with hx₂q | hx₂r
  · obtain ⟨q₁, q₂, hq₁, hq₂, hq12, hde12, hmeet12⟩ := path_split_at q hq hx₂q
    have hq_sub1 : ∀ w ∈ q₁.support, w ∈ q.support := fun w hw ↦ by
      rw [← hq12, Graph.Walk.support_append, List.mem_append]; exact Or.inl hw
    have hq_sub2 : ∀ w ∈ q₂.support, w ∈ q.support := fun w hw ↦ by
      rw [← hq12, Graph.Walk.support_append, List.mem_append]
      by_cases hwz : w = x₂
      · exact Or.inl (hwz ▸ q₁.end_mem_support)
      · exact Or.inr (by
          cases hq2' : q₂ with
          | nil => exact (h12 rfl).elim
          | cons _ _ _ =>
            rw [hq2', Graph.Walk.support_cons, List.mem_cons] at hw
            simpa [hq2'] using hw.resolve_left hwz)
    have hq_edg : ∀ e, e ∈ q.edges ↔ e ∈ q₁.edges ∨ e ∈ q₂.edges := fun e ↦ by
      rw [← hq12, Graph.Walk.edges_append, List.mem_append]
    refine ⟨r.reverse, q₂.reverse, q₁,
      (Graph.Walk.isPath_reverse r).mpr hr, (Graph.Walk.isPath_reverse q₂).mpr hq₂, hq₁, ?_, ?_, ?_,
      fun e ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_,
      fun w hw h0 h1 ↦ ?_, fun w hw h1 h2 ↦ ?_, fun w hw h0 h2 ↦ ?_⟩
    · intro e he1 he2
      rw [Graph.Walk.edges_reverse, List.mem_reverse] at he1 he2
      exact hde_qr ((hq_edg e).mpr (Or.inr he2)) he1
    · intro e he1 he2
      rw [Graph.Walk.edges_reverse, List.mem_reverse] at he1
      exact hde_qr ((hq_edg e).mpr (Or.inl he2)) he1
    · intro e he1 he2
      rw [Graph.Walk.edges_reverse, List.mem_reverse] at he1
      exact hde12 he2 he1
    · rw [hedg_qr, hq_edg, Graph.Walk.edges_reverse, Graph.Walk.edges_reverse,
        List.mem_reverse, List.mem_reverse]; tauto
    · rw [Graph.Walk.support_reverse, List.mem_reverse] at hw
      exact (hsup_qr w).mpr (Or.inr hw)
    · rw [Graph.Walk.support_reverse, List.mem_reverse] at hw
      exact (hsup_qr w).mpr (Or.inl (hq_sub2 w hw))
    · exact (hsup_qr w).mpr (Or.inl (hq_sub1 w hw))
    · rw [Graph.Walk.support_reverse, List.mem_reverse] at hw
      refine ⟨fun hq2w ↦ ?_, fun hq1w ↦ ?_⟩
      · rw [Graph.Walk.support_reverse, List.mem_reverse] at hq2w
        rcases hmeet_qr w (hq_sub2 w hq2w) hw with hEq | hEq <;> exact absurd hEq (by assumption)
      · rcases hmeet_qr w (hq_sub1 w hq1w) hw with hEq | hEq <;> exact absurd hEq (by assumption)
    · rw [Graph.Walk.support_reverse, List.mem_reverse] at hw
      refine ⟨fun hrw ↦ ?_, fun hq1w ↦ ?_⟩
      · rw [Graph.Walk.support_reverse, List.mem_reverse] at hrw
        rcases hmeet_qr w (hq_sub2 w hw) hrw with hEq | hEq
        · exact h02 (hmeet12 x₀ q₁.start_mem_support (hEq ▸ hw))
        · exact h1 hEq
      · exact h2 (hmeet12 w hq1w hw)
    · refine ⟨fun hrw ↦ ?_, fun hq2w ↦ ?_⟩
      · rw [Graph.Walk.support_reverse, List.mem_reverse] at hrw
        rcases hmeet_qr w (hq_sub1 w hw) hrw with hEq | hEq
        · exact h0 hEq
        · exact h12 (hmeet12 x₁ (hEq ▸ hw) q₂.end_mem_support)
      · rw [Graph.Walk.support_reverse, List.mem_reverse] at hq2w
        exact h2 (hmeet12 w hw hq2w)
  · obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hde12, hmeet12⟩ := path_split_at r hr hx₂r
    have hr_sub1 : ∀ w ∈ r₁.support, w ∈ r.support := fun w hw ↦ by
      rw [← hr12, Graph.Walk.support_append, List.mem_append]; exact Or.inl hw
    have hr_sub2 : ∀ w ∈ r₂.support, w ∈ r.support := fun w hw ↦ by
      rw [← hr12, Graph.Walk.support_append, List.mem_append]
      by_cases hwz : w = x₂
      · exact Or.inl (hwz ▸ r₁.end_mem_support)
      · exact Or.inr (by
          cases hr2' : r₂ with
          | nil => exact (h02 rfl).elim
          | cons _ _ _ =>
            rw [hr2', Graph.Walk.support_cons, List.mem_cons] at hw
            simpa [hr2'] using hw.resolve_left hwz)
    have hr_edg : ∀ e, e ∈ r.edges ↔ e ∈ r₁.edges ∨ e ∈ r₂.edges := fun e ↦ by
      rw [← hr12, Graph.Walk.edges_append, List.mem_append]
    refine ⟨q, r₁, r₂.reverse, hq, hr₁, (Graph.Walk.isPath_reverse r₂).mpr hr₂, ?_, ?_, ?_,
      fun e ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_,
      fun w hw h0 h1 ↦ ?_, fun w hw h1 h2 ↦ ?_, fun w hw h0 h2 ↦ ?_⟩
    · intro e he1 he2; exact hde_qr he1 ((hr_edg e).mpr (Or.inl he2))
    · intro e he1 he2
      rw [Graph.Walk.edges_reverse, List.mem_reverse] at he2
      exact hde_qr he1 ((hr_edg e).mpr (Or.inr he2))
    · intro e he1 he2
      rw [Graph.Walk.edges_reverse, List.mem_reverse] at he2
      exact hde12 he1 he2
    · rw [hedg_qr, hr_edg, Graph.Walk.edges_reverse, List.mem_reverse]
    · exact (hsup_qr w).mpr (Or.inl hw)
    · exact (hsup_qr w).mpr (Or.inr (hr_sub1 w hw))
    · rw [Graph.Walk.support_reverse, List.mem_reverse] at hw
      exact (hsup_qr w).mpr (Or.inr (hr_sub2 w hw))
    · refine ⟨fun hr1w ↦ ?_, fun hr2w ↦ ?_⟩
      · rcases hmeet_qr w hw (hr_sub1 w hr1w) with hEq | hEq <;> exact absurd hEq (by assumption)
      · rw [Graph.Walk.support_reverse, List.mem_reverse] at hr2w
        rcases hmeet_qr w hw (hr_sub2 w hr2w) with hEq | hEq <;> exact absurd hEq (by assumption)
    · refine ⟨fun hqw ↦ ?_, fun hr2w ↦ ?_⟩
      · rcases hmeet_qr w hqw (hr_sub1 w hw) with hEq | hEq
        · exact h02 (hmeet12 x₀ (hEq ▸ hw) r₂.end_mem_support)
        · exact h1 hEq
      · rw [Graph.Walk.support_reverse, List.mem_reverse] at hr2w
        exact h2 (hmeet12 w hw hr2w)
    · rw [Graph.Walk.support_reverse, List.mem_reverse] at hw
      refine ⟨fun hqw ↦ ?_, fun hr1w ↦ ?_⟩
      · rcases hmeet_qr w hqw (hr_sub2 w hw) with hEq | hEq
        · exact h0 hEq
        · exact h12 (hmeet12 x₁ r₁.start_mem_support (hEq ▸ hw))
      · exact h2 (hmeet12 w hr1w hw)

end CycleSplit

/-! ### 3. Triangular Prism Subdivision Minor -/

section PrismSubdivision

private def prismSrc : Fin 9 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 3 | 6 => 0 | 7 => 1 | 8 => 2

private def prismDst : Fin 9 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 5 | 6 => 3 | 7 => 4 | 8 => 5

private def prismSymEdge (k : Fin 9) : Sym2 (Fin 6) := s(prismSrc k, prismDst k)

private lemma prismSymEdge_mem (k : Fin 9) : prismSymEdge k ∈ E(triangularPrism) := by
  rw [triangularPrism_def]
  change ((prismSrc k).val / 3 = (prismDst k).val / 3 ∨
    (prismSrc k).val % 3 = (prismDst k).val % 3) ∧ prismSrc k ≠ prismDst k
  fin_cases k <;> decide

private lemma prismSymEdge_isLink (k : Fin 9) :
    triangularPrism.IsLink (prismSymEdge k) (prismSrc k) (prismDst k) := by
  rw [triangularPrism_def, Graph.ofSimpleGraph_isLink]
  refine ⟨rfl, ?_⟩
  change ((prismSrc k).val / 3 = (prismDst k).val / 3 ∨
    (prismSrc k).val % 3 = (prismDst k).val % 3) ∧ prismSrc k ≠ prismDst k
  fin_cases k <;> decide

private lemma prismSymEdge_inj : Injective prismSymEdge := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [prismSymEdge, prismSrc, prismDst]

private lemma prismSymEdge_surj {e : Sym2 (Fin 6)} (he : e ∈ E(triangularPrism)) :
    ∃ k : Fin 9, prismSymEdge k = e := by
  refine e.ind (fun a b hab ↦ ?_) he
  have hdec : ∀ a b : Fin 6, (a.val / 3 = b.val / 3 ∨ a.val % 3 = b.val % 3) ∧ a ≠ b →
      ∃ k : Fin 9, prismSymEdge k = s(a, b) := by decide
  exact hdec a b hab

private lemma prism_subdivision_minor {G : Graph α β} [Finite E(G)] (sig : Set β)
    (v : Fin 6 → α) (hv_inj : Injective v)
    (W : ∀ k : Fin 9, G.Walk (v (prismSrc k)) (v (prismDst k)))
    (hW_path : ∀ k, (W k).IsPath)
    (hW_edisj : Pairwise fun k l ↦ (W k).edges.Disjoint (W l).edges)
    (hW_int : ∀ k w, w ∈ (W k).support → w ≠ v (prismSrc k) → w ≠ v (prismDst k) →
      (∀ i : Fin 6, w ≠ v i) ∧ ∀ l : Fin 9, l ≠ k → w ∉ (W l).support) :
    ∃ (sig' : Set (Sym2 (Fin 6))) (N : Matroid (Option β)),
      (∀ k : Fin 9, prismSymEdge k ∈ sig' ↔ Odd (({e | e ∈ (W k).edges} ∩ sig).ncard)) ∧
      N ≤m signedCoext G sig ∧
      N.IsIso (signedCoext triangularPrism sig') := by
  classical
  have hW_ne_nil : ∀ k : Fin 9, (W k).edges ≠ [] := fun k hnil ↦ by
    have hsd : prismSrc k ≠ prismDst k := by fin_cases k <;> decide
    have haux : ∀ {x y : α} (p : G.Walk x y), p.edges = [] → x = y := fun p hp ↦ by
      cases p with
      | nil => rfl
      | cons _ _ _ => simp at hp
    exact hsd (hv_inj (haux (W k) hnil))
  let rep : Fin 9 → β := fun k ↦ (W k).edges.head (hW_ne_nil k)
  have hrep_mem : ∀ k : Fin 9, rep k ∈ (W k).edges := fun k ↦ List.head_mem (hW_ne_nil k)
  have hrep_inj : Injective rep := fun k l hkl ↦ by
    by_contra hne
    exact hW_edisj hne (hrep_mem k) (hkl ▸ hrep_mem l)
  let Esub : Set β := ⋃ k : Fin 9, {e | e ∈ (W k).edges}
  have hEsub_sub : Esub ⊆ E(G) := by
    rintro e ⟨_, ⟨k, rfl⟩, he⟩; exact walk_mem_edgeSet_of_mem_edges (W k) he
  let D : Set (Option β) := some '' (E(G) \ Esub)
  let C : Set (Option β) := some '' (Esub \ Set.range rep)
  set M := signedCoext G sig
  set N := (M ＼ D) ／ C
  have hCD : Disjoint C D := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, ⟨he₁, _⟩, rfl⟩ ⟨e₂, ⟨_, he₂⟩, hEq⟩
    exact he₂ ((Option.some.inj hEq) ▸ he₁)
  have hNM : N ≤m M := by
    have hcomm : (M ＼ D) ／ C = (M ／ C) ＼ D := (contract_delete_comm M hCD).symm
    rw [show N = (M ／ C) ＼ D from hcomm]
    exact contract_delete_isMinor M C D
  let sig' : Set (Sym2 (Fin 6)) :=
    {e | ∃ k : Fin 9, e = prismSymEdge k ∧ Odd (({f | f ∈ (W k).edges} ∩ sig).ncard)}
  have hsig'_iff : ∀ k : Fin 9, prismSymEdge k ∈ sig' ↔
      Odd (({e | e ∈ (W k).edges} ∩ sig).ncard) := fun k ↦ by
    refine ⟨fun ⟨l, hl, hodd⟩ ↦ ?_, fun hodd ↦ ⟨k, rfl, hodd⟩⟩
    exact (prismSymEdge_inj hl.symm) ▸ hodd
  have hNE : N.E = insert none (some '' Set.range rep) := by
    rw [contract_ground, delete_ground, signedCoext_ground, signedCoextGround_def]
    ext x; cases x with
    | none => simp [D, C]
    | some e =>
      simp only [mem_sdiff, mem_insert_iff, Option.some_ne_none, false_or, mem_image,
        Option.some.injEq, exists_eq_right, mem_range, D, C]
      constructor
      · rintro ⟨⟨heG, hnotD⟩, hnotC⟩
        have heSub : e ∈ Esub := by_contra fun h ↦ hnotD ⟨heG, h⟩
        exact by_contra fun h ↦ hnotC ⟨heSub, h⟩
      · rintro ⟨k, rfl⟩
        have hkSub : rep k ∈ Esub := mem_iUnion.mpr ⟨k, hrep_mem k⟩
        exact ⟨⟨hEsub_sub hkSub, fun h ↦ h.2 hkSub⟩, fun h ↦ h.2 ⟨k, rfl⟩⟩
  let ePrism : (signedCoext triangularPrism sig').E ≃ N.E :=
    Equiv.ofBijective
      (fun x ↦ ⟨match hx1 : x.val with
          | none => none
          | some e => some (rep (Classical.choose (prismSymEdge_surj (by
              have hx : some e ∈ signedCoextGround triangularPrism :=
                hx1 ▸ (signedCoext_ground triangularPrism sig') ▸ x.property
              rw [signedCoextGround_def] at hx
              simpa using hx)))), by
        rcases x with ⟨x, hx⟩
        cases x with
        | none => rw [hNE]; exact mem_insert _ _
        | some e => rw [hNE]; exact mem_insert_of_mem _ ⟨_, ⟨_, rfl⟩, rfl⟩⟩)
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
          apply Subtype.ext
          have h1 := Subtype.mk.inj hxy
          cases x with
          | none =>
            cases y with
            | none => rfl
            | some e => simp at h1
          | some e₁ =>
            cases y with
            | none => simp at h1
            | some e₂ =>
              simp only [Option.some.injEq] at h1
              have hk := hrep_inj h1
              have he₁ : e₁ ∈ E(triangularPrism) := by
                rw [signedCoext_ground, signedCoextGround_def] at hx; simpa using hx
              have he₂ : e₂ ∈ E(triangularPrism) := by
                rw [signedCoext_ground, signedCoextGround_def] at hy; simpa using hy
              have hEq1 := Classical.choose_spec (prismSymEdge_surj he₁)
              have hEq2 := Classical.choose_spec (prismSymEdge_surj he₂)
              change some e₁ = some e₂
              rw [← hEq1, ← hEq2, hk],
       fun ⟨y, hy⟩ ↦ by
          rw [hNE] at hy
          rcases hy with rfl | ⟨_, ⟨k, rfl⟩, rfl⟩
          · exact ⟨⟨none, by rw [signedCoext_ground]; exact mem_insert _ _⟩, rfl⟩
          · refine ⟨⟨some (prismSymEdge k), by
                rw [signedCoext_ground, signedCoextGround_def]
                exact mem_insert_of_mem _ ⟨_, prismSymEdge_mem k, rfl⟩⟩, Subtype.ext ?_⟩
            simp only [Option.some.injEq]
            congr 1
            exact prismSymEdge_inj (Classical.choose_spec
              (prismSymEdge_surj (prismSymEdge_mem k)))⟩
  have hfinP : (signedCoext triangularPrism sig').Finite := ⟨by
    rw [signedCoext_ground]; exact Set.toFinite _⟩
  have hbinP : (signedCoext triangularPrism sig').IsBinary :=
    signedCoext_isBinary triangularPrism sig'
  have hbinN : N.IsBinary := ((signedCoext_isBinary G sig).delete D).contract C
  have hiso : N.IsIso (signedCoext triangularPrism sig') :=
    ⟨(isoOfBinaryCycleSpaceEquiv hbinP hbinN ePrism fun w ↦ ?_).symm⟩
  · exact ⟨sig', N, hsig'_iff, hNM, hiso⟩
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  let _ : Fintype triangularPrism.cycleMatroid.E := Fintype.ofFinite _
  have hmem_P : ∀ (k : Fin 9), some (prismSymEdge k) ∈ (signedCoext triangularPrism sig').E :=
    fun k ↦ by
      rw [signedCoext_ground, signedCoextGround_def]
      exact mem_insert_of_mem _ ⟨_, prismSymEdge_mem k, rfl⟩
  have hmem_N : ∀ (k : Fin 9), some (rep k) ∈ N.E := fun k ↦ by
    rw [hNE]; exact mem_insert_of_mem _ ⟨_, ⟨k, rfl⟩, rfl⟩
  have hePrism_none : ePrism ⟨none, by rw [signedCoext_ground]; exact mem_insert _ _⟩ =
      ⟨none, by rw [hNE]; exact mem_insert _ _⟩ := rfl
  have hePrism_some : ∀ k : Fin 9,
      ePrism ⟨some (prismSymEdge k), hmem_P k⟩ = ⟨some (rep k), hmem_N k⟩ := fun k ↦ by
    apply Subtype.ext
    change some (rep (Classical.choose _)) = some (rep k)
    congr 2
    exact prismSymEdge_inj (Classical.choose_spec (prismSymEdge_surj (prismSymEdge_mem k)))
  have hgenP : ∀ (P : Matroid (Option (Sym2 (Fin 6)))) (hP : P = signedCoext triangularPrism sig')
      (hE : P.E = signedCoextGround triangularPrism) (u : P.E → ZMod 2),
      u ∈ P.binaryCycleSpace ↔
        (fun y : signedCoextGround triangularPrism ↦ u ⟨y.val, hE.symm ▸ y.property⟩) ∈
          signedCoextSpace triangularPrism sig' := by
    rintro _ rfl _ u; rw [signedCoext_binaryCycleSpace]; rfl
  have hgenM : ∀ (P : Matroid (Option β)) (hP : P = signedCoext G sig)
      (hE : P.E = signedCoextGround G) (u : P.E → ZMod 2),
      u ∈ P.binaryCycleSpace ↔
        (fun y : signedCoextGround G ↦ u ⟨y.val, hE.symm ▸ y.property⟩) ∈
          signedCoextSpace G sig := by
    rintro _ rfl _ u; rw [signedCoext_binaryCycleSpace]; rfl
  have hN_iff : (fun y : N.E ↦ w (ePrism.symm y)) ∈ N.binaryCycleSpace ↔
      ∃ z ∈ signedCoextSpace G sig,
        (∀ e : G.cycleMatroid.E, e.val ∉ Esub → z ⟨some e.val, mem_signedCoextGround_some e⟩ = 0) ∧
        z ⟨none, mem_insert _ _⟩ = w ⟨none, by rw [signedCoext_ground]; exact mem_insert _ _⟩ ∧
        ∀ k : Fin 9, z ⟨some (rep k), by
            rw [signedCoextGround_def]
            exact mem_insert_of_mem _ ⟨_, hEsub_sub (mem_iUnion.mpr ⟨k, hrep_mem k⟩), rfl⟩⟩ =
          w ⟨some (prismSymEdge k), hmem_P k⟩ := by
    rw [mem_contract_binaryCycleSpace_iff ((signedCoext_isBinary G sig).delete D) C]
    constructor
    · rintro ⟨u, hu, hueq⟩
      rw [mem_delete_binaryCycleSpace_iff (signedCoext_isBinary G sig) D,
        hgenM M rfl (signedCoext_ground G sig)] at hu
      let z : signedCoextGround G → ZMod 2 := fun e ↦
        if h : e.val ∈ (M ＼ D).E then u ⟨e.val, h⟩ else 0
      refine ⟨z, hu, fun e heNot ↦ ?_, ?_, fun k ↦ ?_⟩
      · have hnot : some e.val ∉ (M ＼ D).E := fun h ↦
          h.2 ⟨e.val, ⟨by rw [← Graph.cycleMatroid_ground]; exact e.property, heNot⟩, rfl⟩
        simp only [z, hnot, ↓reduceDIte]
      · have hnm : none ∈ N.E := by rw [hNE]; exact mem_insert _ _
        have h1 := hueq ⟨none, hnm⟩
        have h2 : ePrism.symm ⟨none, hnm⟩ =
            ⟨none, by rw [signedCoext_ground]; exact mem_insert _ _⟩ := by
          rw [← hePrism_none, Equiv.symm_apply_apply]
        rw [h2] at h1
        have hdm : none ∈ (M ＼ D).E := hnm.1
        simpa only [z, hdm, ↓reduceDIte] using h1
      · have h1 := hueq ⟨some (rep k), hmem_N k⟩
        have h2 : ePrism.symm ⟨some (rep k), hmem_N k⟩ = ⟨some (prismSymEdge k), hmem_P k⟩ := by
          rw [← hePrism_some k, Equiv.symm_apply_apply]
        rw [h2] at h1
        have hdm : some (rep k) ∈ (M ＼ D).E := (hmem_N k).1
        simpa only [z, hdm, ↓reduceDIte] using h1
    · rintro ⟨z, hz, hz0, hzn, hzk⟩
      let u : (M ＼ D).E → ZMod 2 := fun x ↦ z ⟨x.val, (signedCoext_ground G sig) ▸ x.property.1⟩
      have hu : u ∈ (M ＼ D).binaryCycleSpace := by
        rw [mem_delete_binaryCycleSpace_iff (signedCoext_isBinary G sig) D,
          hgenM M rfl (signedCoext_ground G sig)]
        have hEq : (fun y : signedCoextGround G ↦
            if h : y.val ∈ (M ＼ D).E then u ⟨y.val, h⟩ else 0) = z := by
          ext ⟨y, hy⟩
          by_cases hm : y ∈ (M ＼ D).E
          · simp only [u, hm, ↓reduceDIte]
          · simp only [hm, ↓reduceDIte]
            cases y with
            | none =>
              exfalso; exact hm ⟨(signedCoext_ground G sig).symm ▸ hy, by simp [D]⟩
            | some e =>
              have heG : e ∈ E(G) := by
                rw [signedCoextGround_def] at hy; simpa using hy
              have heNot : e ∉ Esub := fun hIn ↦
                hm ⟨(signedCoext_ground G sig).symm ▸ hy, by
                  rintro ⟨e', ⟨_, hnot⟩, hEq⟩; exact hnot ((Option.some.inj hEq) ▸ hIn)⟩
              exact (hz0 ⟨e, by rw [Graph.cycleMatroid_ground]; exact heG⟩ heNot).symm
        rw [hEq]; exact hz
      refine ⟨u, hu, fun y ↦ ?_⟩
      obtain ⟨x, rfl⟩ := ePrism.surjective y
      rw [Equiv.symm_apply_apply]
      rcases x with ⟨none | e, hx⟩
      · exact hzn
      · have heP : e ∈ E(triangularPrism) := by
          rw [signedCoext_ground, signedCoextGround_def] at hx; simpa using hx
        obtain ⟨k, rfl⟩ := prismSymEdge_surj heP
        have hEq_e : (ePrism ⟨some (prismSymEdge k), hx⟩).val = some (rep k) :=
          congr_arg Subtype.val (hePrism_some k)
        change z ⟨(ePrism ⟨some (prismSymEdge k), hx⟩).val, _⟩ = _
        have hsub : (⟨(ePrism ⟨some (prismSymEdge k), hx⟩).val,
            (signedCoext_ground G sig) ▸ (ePrism ⟨some (prismSymEdge k), hx⟩).property.1.1⟩ :
            signedCoextGround G) =
            ⟨some (rep k), by
              rw [signedCoextGround_def]
              exact mem_insert_of_mem _ ⟨_, hEsub_sub (mem_iUnion.mpr ⟨k, hrep_mem k⟩), rfl⟩⟩ :=
          Subtype.ext hEq_e
        rw [hsub]; exact hzk k
  have hsum_prism_edges : ∀ (g : triangularPrism.cycleMatroid.E → ZMod 2),
      (∑ e : triangularPrism.cycleMatroid.E, g e) =
        ∑ k : Fin 9, g ⟨prismSymEdge k, by
          rw [Graph.cycleMatroid_ground]; exact prismSymEdge_mem k⟩ := fun g ↦ by
    let e9 : Fin 9 ≃ triangularPrism.cycleMatroid.E :=
      Equiv.ofBijective (fun k ↦ ⟨prismSymEdge k, by
          rw [Graph.cycleMatroid_ground]; exact prismSymEdge_mem k⟩)
        ⟨fun i j h ↦ prismSymEdge_inj (Subtype.mk.inj h),
         fun ⟨e, he⟩ ↦ by
           rw [Graph.cycleMatroid_ground] at he
           obtain ⟨k, rfl⟩ := prismSymEdge_surj he
           exact ⟨k, rfl⟩⟩
    rw [← Equiv.sum_comp e9]; rfl
  have hparity_sum : ∀ (k : Fin 9) (c : ZMod 2),
      (∑ e ∈ (W k).edges.toFinset, if e ∈ sig then c else 0) =
        if prismSymEdge k ∈ sig' then c else 0 := fun k c ↦ by
    have hcard_eq : (({e | e ∈ (W k).edges} ∩ sig).ncard) =
        ((W k).edges.toFinset.filter (· ∈ sig)).card := by
      have hset : {e | e ∈ (W k).edges} ∩ sig =
          (((W k).edges.toFinset.filter (· ∈ sig)) : Set β) := by
        ext e; simp
      rw [hset, ncard_coe_finset]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hnat : ∀ n : ℕ, (n : ZMod 2) = if Odd n then 1 else 0 := fun n ↦ by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hnot : ¬ Odd (m + m) := by rintro ⟨r, hr⟩; omega
        have hz : ((m + m : ℕ) : ZMod 2) = 0 := by push_cast; exact CharTwo.add_self_eq_zero _
        simp only [hnot, ↓reduceIte, hz]
      · have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
        have h1 : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
          push_cast
          have : (2 : ZMod 2) = 0 := by decide
          rw [this, zero_mul, zero_add]
        simp only [ho, ↓reduceIte, h1]
    rw [hnat]
    by_cases hmem : prismSymEdge k ∈ sig'
    · have hodd : Odd ((W k).edges.toFinset.filter (· ∈ sig)).card :=
        hcard_eq ▸ (hsig'_iff k).mp hmem
      simp only [hmem, hodd, ↓reduceIte, one_mul]
    · have hnot : ¬ Odd ((W k).edges.toFinset.filter (· ∈ sig)).card := fun ho ↦
        hmem ((hsig'_iff k).mpr (hcard_eq.symm ▸ ho))
      simp only [hmem, hnot, ↓reduceIte, zero_mul]
  have hsum_G_split : ∀ (f : G.cycleMatroid.E → ZMod 2),
      (∀ e : G.cycleMatroid.E, e.val ∉ Esub → f e = 0) →
      (∑ e : G.cycleMatroid.E, f e) =
        ∑ k : Fin 9, ∑ e ∈ (W k).edges.toFinset,
          if h : e ∈ G.cycleMatroid.E then f ⟨e, h⟩ else 0 := fun f hf0 ↦ by
    have hdisjF : Pairwise fun k l : Fin 9 ↦
        Disjoint (W k).edges.toFinset (W l).edges.toFinset := fun k l hkl ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro e hk hl
      exact hW_edisj hkl (List.mem_toFinset.mp hk) (List.mem_toFinset.mp hl)
    have hbiUnion : (Finset.univ.biUnion fun k : Fin 9 ↦ (W k).edges.toFinset) =
        (Finset.univ.filter (fun e : G.cycleMatroid.E ↦ e.val ∈ Esub)).image Subtype.val := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, true_and,
        Finset.mem_image, Finset.mem_filter, Subtype.exists]
      constructor
      · rintro ⟨k, hk⟩
        have heG : e ∈ G.cycleMatroid.E := by
          rw [Graph.cycleMatroid_ground]; exact walk_mem_edgeSet_of_mem_edges (W k) hk
        exact ⟨e, heG, mem_iUnion.mpr ⟨k, hk⟩, rfl⟩
      · rintro ⟨_, _, heSub, rfl⟩
        exact mem_iUnion.mp heSub
    rw [← Finset.sum_biUnion (fun k _ l _ hkl ↦ hdisjF hkl), hbiUnion,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun e : G.cycleMatroid.E ↦ e.val ∈ Esub)]
    have hzero : ∑ e ∈ Finset.univ.filter (fun e : G.cycleMatroid.E ↦ ¬ e.val ∈ Esub), f e = 0 :=
      Finset.sum_eq_zero fun e he ↦ hf0 e (Finset.mem_filter.mp he).2
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun e _ ↦ by simp only [e.property, ↓reduceDIte]
  rw [hgenP (signedCoext triangularPrism sig') rfl (signedCoext_ground triangularPrism sig'),
    hN_iff, mem_signedCoextSpace_iff, mem_cycleMatroid_binaryCycleSpace_iff triangularPrism]
  constructor
  · rintro ⟨hPdeg, hPnone⟩
    let wK : Fin 9 → ZMod 2 := fun k ↦ w ⟨some (prismSymEdge k), hmem_P k⟩
    let z : signedCoextGround G → ZMod 2 := fun x ↦
      match x.val with
      | none => w ⟨none, by rw [signedCoext_ground]; exact mem_insert _ _⟩
      | some e => if h : ∃ k : Fin 9, e ∈ (W k).edges then wK (Classical.choose h) else 0
    have hz_on_k : ∀ (k : Fin 9) (e : β) (he : e ∈ (W k).edges)
        (hG : some e ∈ signedCoextGround G), z ⟨some e, hG⟩ = wK k := fun k e he hG ↦ by
      have hex : ∃ l : Fin 9, e ∈ (W l).edges := ⟨k, he⟩
      simp only [z, hex, ↓reduceDIte]
      have hkl : Classical.choose hex = k := by
        by_contra hne
        exact hW_edisj hne (Classical.choose_spec hex) he
      rw [hkl]
    have hz_off : ∀ e : G.cycleMatroid.E, e.val ∉ Esub →
        z ⟨some e.val, mem_signedCoextGround_some e⟩ = 0 := fun e heNot ↦ by
      have hnot : ¬ ∃ k : Fin 9, e.val ∈ (W k).edges := fun ⟨k, hk⟩ ↦
        heNot (mem_iUnion.mpr ⟨k, hk⟩)
      simp only [z, hnot, ↓reduceDIte]
    refine ⟨z, (mem_signedCoextSpace_iff G sig).mpr
      ⟨(mem_cycleMatroid_binaryCycleSpace_iff G).mpr fun x ↦ ?_, ?_⟩, hz_off, rfl, fun k ↦ ?_⟩
    · rw [hsum_G_split _ fun e heNot ↦ by rw [hz_off e heNot, zero_mul]]
      have hpath_sum : ∀ k : Fin 9,
          (∑ e ∈ (W k).edges.toFinset,
            if h : e ∈ G.cycleMatroid.E then
              z ⟨some e, mem_signedCoextGround_some ⟨e, h⟩⟩ * graphIncVec G e x else 0) =
          wK k * ((if x = v (prismSrc k) then (1 : ZMod 2) else 0) +
            (if x = v (prismDst k) then 1 else 0)) := fun k ↦ by
        rw [← sum_graphIncVec_path (W k) (hW_path k) x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heW : e ∈ (W k).edges := List.mem_toFinset.mp he
        have heG : e ∈ G.cycleMatroid.E := by
          rw [Graph.cycleMatroid_ground]; exact walk_mem_edgeSet_of_mem_edges (W k) heW
        simp only [heG, ↓reduceDIte, hz_on_k k e heW]
      simp_rw [hpath_sum]
      by_cases hx : ∃ i : Fin 6, x = v i
      · obtain ⟨i, rfl⟩ := hx
        have hPdi := hPdeg i
        rw [hsum_prism_edges] at hPdi
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hPdi
        rw [graphIncVec_of_isLink (prismSymEdge_isLink k) i]
        change wK k * _ = wK k * _
        congr 1
        by_cases h1 : i = prismSrc k <;> by_cases h2 : i = prismDst k <;>
          simp only [h1, h2, hv_inj.eq_iff, ↓reduceIte]
      · push Not at hx
        exact Finset.sum_eq_zero fun k _ ↦ by
          simp [hx (prismSrc k), hx (prismDst k)]
    · rw [hsum_G_split _ fun e heNot ↦ by simp [hz_off e heNot]]
      have hsig_k : ∀ k : Fin 9,
          (∑ e ∈ (W k).edges.toFinset,
            if h : e ∈ G.cycleMatroid.E then
              (if e ∈ sig then z ⟨some e, mem_signedCoextGround_some ⟨e, h⟩⟩ else 0) else 0) =
          if prismSymEdge k ∈ sig' then wK k else 0 := fun k ↦ by
        rw [← hparity_sum k (wK k)]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heW : e ∈ (W k).edges := List.mem_toFinset.mp he
        have heG : e ∈ G.cycleMatroid.E := by
          rw [Graph.cycleMatroid_ground]; exact walk_mem_edgeSet_of_mem_edges (W k) heW
        simp only [heG, ↓reduceDIte, hz_on_k k e heW]
      simp_rw [hsig_k]
      rw [hsum_prism_edges] at hPnone
      exact hPnone
    · exact hz_on_k k (rep k) (hrep_mem k) (by
        rw [signedCoextGround_def]
        exact mem_insert_of_mem _ ⟨_, hEsub_sub (mem_iUnion.mpr ⟨k, hrep_mem k⟩), rfl⟩)
  · rintro ⟨z, hz, hz0, hzn, hzk⟩
    obtain ⟨hz_cyc, hz_none⟩ := (mem_signedCoextSpace_iff G sig).mp hz
    have hconst : ∀ (k : Fin 9) (e : G.cycleMatroid.E), e.val ∈ (W k).edges →
        z ⟨some e.val, mem_signedCoextGround_some e⟩ = w ⟨some (prismSymEdge k), hmem_P k⟩ := by
      intro k e heW
      have hrepM : rep k ∈ G.cycleMatroid.E := by
        rw [Graph.cycleMatroid_ground]; exact walk_mem_edgeSet_of_mem_edges (W k) (hrep_mem k)
      have heq := const_on_path_of_degree_zero hz_cyc hz0 (W k) (hW_path k)
        (fun f hf ↦ mem_iUnion.mpr ⟨k, hf⟩)
        (fun x hx hxs hxd f hfSub hfInc ↦ by
          obtain ⟨l, hl⟩ := mem_iUnion.mp hfSub
          by_cases hlk : l = k
          · exact hlk ▸ hl
          · exact ((hW_int k x hx hxs hxd).2 l hlk
              (walk_mem_support_of_inc_of_mem_edges (W l) hl hfInc)).elim)
        e ⟨rep k, hrepM⟩ heW (hrep_mem k)
      exact heq.trans (hzk k)
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hGdeg := (mem_cycleMatroid_binaryCycleSpace_iff G).mp hz_cyc (v i)
      rw [hsum_G_split _ fun e heNot ↦ by rw [hz0 e heNot, zero_mul]] at hGdeg
      rw [hsum_prism_edges, ← hGdeg]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpath_k : (∑ e ∈ (W k).edges.toFinset,
            if h : e ∈ G.cycleMatroid.E then
              z ⟨some e, mem_signedCoextGround_some ⟨e, h⟩⟩ * graphIncVec G e (v i) else 0) =
          w ⟨some (prismSymEdge k), hmem_P k⟩ *
            ((if v i = v (prismSrc k) then (1 : ZMod 2) else 0) +
              (if v i = v (prismDst k) then 1 else 0)) := by
        rw [← sum_graphIncVec_path (W k) (hW_path k) (v i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heW : e ∈ (W k).edges := List.mem_toFinset.mp he
        have heG : e ∈ G.cycleMatroid.E := by
          rw [Graph.cycleMatroid_ground]; exact walk_mem_edgeSet_of_mem_edges (W k) heW
        simp only [heG, ↓reduceDIte, hconst k ⟨e, heG⟩ heW]
      rw [hpath_k, graphIncVec_of_isLink (prismSymEdge_isLink k) i]
      change w ⟨some (prismSymEdge k), hmem_P k⟩ * _ = w ⟨some (prismSymEdge k), hmem_P k⟩ * _
      congr 1; congr 1
      · by_cases h : i = prismSrc k <;> simp [h, hv_inj.eq_iff]
      · by_cases h : i = prismDst k <;> simp [h, hv_inj.eq_iff]
    · rw [hsum_prism_edges]
      rw [hzn, hsum_G_split _ fun e heNot ↦ by simp [hz0 e heNot]] at hz_none
      rw [hz_none]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hparity_sum k (w ⟨some (prismSymEdge k), hmem_P k⟩)]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heW : e ∈ (W k).edges := List.mem_toFinset.mp he
      have heG : e ∈ G.cycleMatroid.E := by
        rw [Graph.cycleMatroid_ground]; exact walk_mem_edgeSet_of_mem_edges (W k) heW
      simp only [heG, ↓reduceDIte, hconst k ⟨e, heG⟩ heW]

end PrismSubdivision

/-! ### 4. Main Theorems -/

section Main

private lemma isIsoMinor_trans {α β γ : Type*} {M : Matroid α} {M' : Matroid β} {K : Matroid γ}
    (h1 : ∃ N, N ≤m M ∧ N.IsIso M') (h2 : ∃ N', N' ≤m M' ∧ N'.IsIso K) :
    ∃ N, N ≤m M ∧ N.IsIso K := by
  obtain ⟨N, hNM, ⟨φ⟩⟩ := h1
  obtain ⟨N', hN'M', ⟨ψ⟩⟩ := h2
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hN'M'.exists_eq_contract_delete_disjoint
  let eC := φ.symm.contract hC
  have hD' : D ⊆ (M' ／ C).E := by rw [contract_ground]; exact subset_sdiff.mpr ⟨hD, hCD.symm⟩
  exact ⟨N ／ φ.symm.image C ＼ eC.image D, (contract_delete_isMinor _ _ _).trans hNM,
    ⟨(eC.delete hD').symm.trans ψ⟩⟩

private lemma cycle_ncard_ge_three {G : Graph α β} [DecidableEq α] {u : α}
    (C : G.Walk u u) (hC : C.IsCycle) (hlen : 3 ≤ C.length) :
    3 ≤ C.support.toFinset.card := by
  have htail_len : C.support.tail.length = C.length := by
    cases C with
    | nil => exact (hC.ne_nil rfl).elim
    | cons _ _ q => simp [Graph.Walk.length_support]
  have hsub : C.support.tail.toFinset ⊆ C.support.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
  calc 3 ≤ C.length := hlen
    _ = C.support.tail.length := htail_len.symm
    _ = C.support.tail.toFinset.card := (List.toFinset_card_of_nodup hC.support_tail_nodup).symm
    _ ≤ C.support.toFinset.card := Finset.card_le_card hsub

private lemma odd_tri_of_partition {α γ : Type*} {S S₁ S₂ S₃ : Set α} {sig' : Set γ}
    {e₁ e₂ e₃ : γ} (h12e : e₁ ≠ e₂) (h13e : e₁ ≠ e₃) (h23e : e₂ ≠ e₃)
    (hfin : S.Finite)
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃)
    (hu : S = S₁ ∪ S₂ ∪ S₃) (hodd : Odd S.ncard)
    (he₁ : e₁ ∈ sig' ↔ Odd S₁.ncard) (he₂ : e₂ ∈ sig' ↔ Odd S₂.ncard)
    (he₃ : e₃ ∈ sig' ↔ Odd S₃.ncard) :
    Odd (({e₁, e₂, e₃} ∩ sig').ncard) := by
  classical
  have hfin1 : S₁.Finite := hfin.subset (by rw [hu]; intro x hx; exact Or.inl (Or.inl hx))
  have hfin2 : S₂.Finite := hfin.subset (by rw [hu]; intro x hx; exact Or.inl (Or.inr hx))
  have hfin3 : S₃.Finite := hfin.subset (by rw [hu]; intro x hx; exact Or.inr hx)
  have hcard : S.ncard = S₁.ncard + S₂.ncard + S₃.ncard := by
    rw [hu, Set.ncard_union_eq (Disjoint.union_left h13 h23) (hfin1.union hfin2) hfin3,
      Set.ncard_union_eq h12 hfin1 hfin2]
  rw [hcard] at hodd
  have hset : ({e₁, e₂, e₃} ∩ sig' : Set γ) =
      ({e₁} ∩ sig') ∪ ({e₂} ∩ sig') ∪ ({e₃} ∩ sig') := by
    ext x; simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have hd12 : Disjoint ({e₁} ∩ sig') ({e₂} ∩ sig') :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ h12e (h1.1.symm.trans h2.1)
  have hd13 : Disjoint ({e₁} ∩ sig') ({e₃} ∩ sig') :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ h13e (h1.1.symm.trans h2.1)
  have hd23 : Disjoint ({e₂} ∩ sig') ({e₃} ∩ sig') :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ h23e (h1.1.symm.trans h2.1)
  have hsing : ∀ (e : γ), ({e} ∩ sig' : Set γ).ncard = if e ∈ sig' then 1 else 0 := fun e ↦ by
    by_cases h : e ∈ sig'
    · have : ({e} ∩ sig' : Set γ) = {e} := by ext x; simp [h]
      rw [this, Set.ncard_singleton]; simp [h]
    · have : ({e} ∩ sig' : Set γ) = ∅ := by ext x; simp [h]
      rw [this, Set.ncard_empty]; simp [h]
  rw [hset,
    Set.ncard_union_eq (Disjoint.union_left hd13 hd23) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _),
    hsing e₁, hsing e₂, hsing e₃]
  by_cases h1 : e₁ ∈ sig' <;> by_cases h2 : e₂ ∈ sig' <;> by_cases h3 : e₃ ∈ sig'
  · simp only [h1, h2, h3, ↓reduceIte]; exact ⟨1, rfl⟩
  · exfalso
    have o1 := he₁.mp h1; have o2 := he₂.mp h2; have e3 := Nat.not_odd_iff_even.mp (mt he₃.mpr h3)
    obtain ⟨k, hk⟩ := o1; obtain ⟨l, hl⟩ := o2; obtain ⟨m, hm⟩ := e3; obtain ⟨n, hn⟩ := hodd; omega
  · exfalso
    have o1 := he₁.mp h1; have e2 := Nat.not_odd_iff_even.mp (mt he₂.mpr h2); have o3 := he₃.mp h3
    obtain ⟨k, hk⟩ := o1; obtain ⟨l, hl⟩ := e2; obtain ⟨m, hm⟩ := o3; obtain ⟨n, hn⟩ := hodd; omega
  · simp only [h1, h2, h3, ↓reduceIte]; exact ⟨0, rfl⟩
  · exfalso
    have e1 := Nat.not_odd_iff_even.mp (mt he₁.mpr h1); have o2 := he₂.mp h2; have o3 := he₃.mp h3
    obtain ⟨k, hk⟩ := e1; obtain ⟨l, hl⟩ := o2; obtain ⟨m, hm⟩ := o3; obtain ⟨n, hn⟩ := hodd; omega
  · simp only [h1, h2, h3, ↓reduceIte]; exact ⟨0, rfl⟩
  · simp only [h1, h2, h3, ↓reduceIte]; exact ⟨0, rfl⟩
  · exfalso
    have e1 := Nat.not_odd_iff_even.mp (mt he₁.mpr h1)
    have e2 := Nat.not_odd_iff_even.mp (mt he₂.mpr h2)
    have e3 := Nat.not_odd_iff_even.mp (mt he₃.mpr h3)
    obtain ⟨k, hk⟩ := e1; obtain ⟨l, hl⟩ := e2; obtain ⟨m, hm⟩ := e3; obtain ⟨n, hn⟩ := hodd; omega

/-- **Two vertex-disjoint odd cycles excluded minor**: if a finite loopless `3`-vertex-connected
multigraph `G` contains two vertex-disjoint `sig`-odd cycles `C₁` and `C₂` of length at least `3`,
then `signedCoext G sig` has a minor isomorphic to either `M*(K₅)` or `fanoMatroid✶`. -/
theorem exists_k5_or_fanoDual_of_two_disjoint_odd_cycles {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hG : G.IsLooplessThreeConn) (sig : Set β)
    {u₁ u₂ : α} (C₁ : G.Walk u₁ u₁) (C₂ : G.Walk u₂ u₂)
    (hC₁ : C₁.IsCycle) (hC₂ : C₂.IsCycle)
    (hC₁_len : 3 ≤ C₁.length) (hC₂_len : 3 ≤ C₂.length)
    (hC₁_odd : Odd (({e | e ∈ C₁.edges} ∩ sig).ncard))
    (hC₂_odd : Odd (({e | e ∈ C₂.edges} ∩ sig).ncard))
    (hdisj : C₁.support.Disjoint C₂.support) :
    (∃ N : Matroid (Option β),
        N ≤m signedCoext G sig ∧
        N.IsIso (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 5))).cycleMatroid✶) ∨
      (∃ N : Matroid (Option β),
        N ≤m signedCoext G sig ∧ N.IsIso fanoMatroid✶) := by
  classical
  have hu₁V : u₁ ∈ V(G) := by
    cases hC : C₁ with
    | nil => exact (hC₁.ne_nil hC).elim
    | cons _ h _ => exact h.left_mem
  have hu₂V : u₂ ∈ V(G) := by
    cases hC : C₂ with
    | nil => exact (hC₂.ne_nil hC).elim
    | cons _ h _ => exact h.left_mem
  let A : Finset α := C₁.support.toFinset
  let B : Finset α := C₂.support.toFinset
  have hAV : (A : Set α) ⊆ V(G) := fun x hx ↦
    walk_mem_vertexSet_of_mem_support C₁ hu₁V (List.mem_toFinset.mp (Finset.mem_coe.mp hx))
  have hBV : (B : Set α) ⊆ V(G) := fun x hx ↦
    walk_mem_vertexSet_of_mem_support C₂ hu₂V (List.mem_toFinset.mp (Finset.mem_coe.mp hx))
  have hA3 : 3 ≤ A.card := cycle_ncard_ge_three C₁ hC₁ hC₁_len
  have hB3 : 3 ≤ B.card := cycle_ncard_ge_three C₂ hC₂ hC₂_len
  have hmenger_hyp : ∀ X : Finset α, X.card < 3 →
      ∃ a ∈ A, ∃ b ∈ B, (G.deleteVerts (X : Set α)).Reachable a b := by
    intro X hX
    have hAn : (A \ X).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter A X
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := X))
      omega)
    have hBn : (B \ X).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter B X
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := B) (s₂ := X))
      omega)
    obtain ⟨a, ha⟩ := hAn; obtain ⟨b, hb⟩ := hBn
    rw [Finset.mem_sdiff] at ha hb
    have hXenc : ((X : Set α)).encard < (3 : ℕ) := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_lt.mpr hX
    exact ⟨a, ha.1, b, hb.1,
      Graph.isVertexReachable_iff.mp
        (hG.isVertexConnected_three.isVertexReachable ⟨a, hAV ha.1⟩ ⟨b, hBV hb.1⟩)
        hXenc ha.2 hb.2⟩
  obtain ⟨a, b, P, ha, hb, hP_path, hP_int, hP_disj⟩ :=
    (Graph.forall_exists_reachable_deleteVerts_iff_exists_paths (G := G) A B hAV hBV 3).mp
      hmenger_hyp
  have ha_inj : Injective a := fun i j hij ↦ by
    by_contra hne
    have h1 : a i ∈ (P j).support := by rw [hij]; exact (P j).start_mem_support
    exact hP_disj hne (P i).start_mem_support h1
  have hb_inj : Injective b := fun i j hij ↦ by
    by_contra hne
    have h1 : b i ∈ (P j).support := by rw [hij]; exact (P j).end_mem_support
    exact hP_disj hne (P i).end_mem_support h1
  obtain ⟨Q₁_01, Q₁_12, Q₁_02, hQ₁01, hQ₁12, hQ₁02, hde1_01_12, hde1_01_02, hde1_12_02,
      hedgC₁, hsup1_01, hsup1_12, hsup1_02, hint1_01, hint1_12, hint1_02⟩ :=
    cycle_split_three C₁ hC₁ (ha_inj.ne (by decide : (0 : Fin 3) ≠ 1))
      (ha_inj.ne (by decide : (0 : Fin 3) ≠ 2)) (ha_inj.ne (by decide : (1 : Fin 3) ≠ 2))
      (List.mem_toFinset.mp (ha 0)) (List.mem_toFinset.mp (ha 1)) (List.mem_toFinset.mp (ha 2))
  obtain ⟨Q₂_01, Q₂_12, Q₂_02, hQ₂01, hQ₂12, hQ₂02, hde2_01_12, hde2_01_02, hde2_12_02,
      hedgC₂, hsup2_01, hsup2_12, hsup2_02, hint2_01, hint2_12, hint2_02⟩ :=
    cycle_split_three C₂ hC₂ (hb_inj.ne (by decide : (0 : Fin 3) ≠ 1))
      (hb_inj.ne (by decide : (0 : Fin 3) ≠ 2)) (hb_inj.ne (by decide : (1 : Fin 3) ≠ 2))
      (List.mem_toFinset.mp (hb 0)) (List.mem_toFinset.mp (hb 1)) (List.mem_toFinset.mp (hb 2))
  let v : Fin 6 → α := fun i ↦
    match i with
    | 0 => a 0 | 1 => a 1 | 2 => a 2 | 3 => b 0 | 4 => b 1 | 5 => b 2
  have hv_inj : Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [v] at hij ⊢
    all_goals first
      | exact absurd (ha_inj hij) (by decide)
      | exact absurd (hb_inj hij) (by decide)
      | exact absurd (hij ▸ List.mem_toFinset.mp (hb _)) (hdisj (List.mem_toFinset.mp (ha _)))
  let W : ∀ k : Fin 9, G.Walk (v (prismSrc k)) (v (prismDst k)) := fun k ↦
    match k with
    | 0 => Q₁_01 | 1 => Q₁_12 | 2 => Q₁_02
    | 3 => Q₂_01 | 4 => Q₂_12 | 5 => Q₂_02
    | 6 => P 0 | 7 => P 1 | 8 => P 2
  have hW_path : ∀ k, (W k).IsPath := fun k ↦ by
    match k with
    | 0 => exact hQ₁01 | 1 => exact hQ₁12 | 2 => exact hQ₁02
    | 3 => exact hQ₂01 | 4 => exact hQ₂12 | 5 => exact hQ₂02
    | 6 => exact hP_path 0 | 7 => exact hP_path 1 | 8 => exact hP_path 2
  have hP_edisj_C : ∀ (i : Fin 3) (e : β), e ∈ (P i).edges →
      e ∉ C₁.edges ∧ e ∉ C₂.edges := fun i e heP ↦ by
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (walk_mem_edgeSet_of_mem_edges (P i) heP)
    have hxP : x ∈ (P i).support := walk_mem_support_of_inc_of_mem_edges (P i) heP hxy.inc_left
    have hyP : y ∈ (P i).support := walk_mem_support_of_inc_of_mem_edges (P i) heP hxy.inc_right
    have hxy_ne : x ≠ y := fun hEq ↦ hG.loopless.not_isLoopAt e x (hEq ▸ hxy)
    refine ⟨fun heC₁ ↦ ?_, fun heC₂ ↦ ?_⟩
    · have hxA : x ∈ A := List.mem_toFinset.mpr
        (walk_mem_support_of_inc_of_mem_edges C₁ heC₁ hxy.inc_left)
      have hyA : y ∈ A := List.mem_toFinset.mpr
        (walk_mem_support_of_inc_of_mem_edges C₁ heC₁ hxy.inc_right)
      have hx_end : x = a i ∨ x = b i := by_contra fun h ↦ by
        push Not at h; exact (hP_int i x hxP h.1 h.2).1 hxA
      have hy_end : y = a i ∨ y = b i := by_contra fun h ↦ by
        push Not at h; exact (hP_int i y hyP h.1 h.2).1 hyA
      have hbi_notA : b i ∉ A := fun h ↦
        hdisj (List.mem_toFinset.mp h) (List.mem_toFinset.mp (hb i))
      rcases hx_end with rfl | rfl <;> rcases hy_end with hEq | rfl
      · exact hxy_ne hEq.symm
      · exact hbi_notA hyA
      · exact hbi_notA hxA
      · exact hbi_notA hxA
    · have hxB : x ∈ B := List.mem_toFinset.mpr
        (walk_mem_support_of_inc_of_mem_edges C₂ heC₂ hxy.inc_left)
      have hyB : y ∈ B := List.mem_toFinset.mpr
        (walk_mem_support_of_inc_of_mem_edges C₂ heC₂ hxy.inc_right)
      have hx_end : x = a i ∨ x = b i := by_contra fun h ↦ by
        push Not at h; exact (hP_int i x hxP h.1 h.2).2 hxB
      have hy_end : y = a i ∨ y = b i := by_contra fun h ↦ by
        push Not at h; exact (hP_int i y hyP h.1 h.2).2 hyB
      have hai_notB : a i ∉ B := fun h ↦
        hdisj (List.mem_toFinset.mp (ha i)) (List.mem_toFinset.mp h)
      rcases hx_end with rfl | rfl <;> rcases hy_end with rfl | hEq
      · exact hai_notB hxB
      · exact hai_notB hxB
      · exact hai_notB hyB
      · exact hxy_ne hEq.symm
  have hC₁C₂_edisj : C₁.edges.Disjoint C₂.edges := fun e he1 he2 ↦ by
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet (walk_mem_edgeSet_of_mem_edges C₁ he1)
    exact hdisj (walk_mem_support_of_inc_of_mem_edges C₁ he1 hxy.inc_left)
      (walk_mem_support_of_inc_of_mem_edges C₂ he2 hxy.inc_left)
  have hP_edisj : Pairwise fun i j : Fin 3 ↦ (P i).edges.Disjoint (P j).edges :=
    fun i j hij e hi hj ↦ by
      obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet (walk_mem_edgeSet_of_mem_edges (P i) hi)
      exact hP_disj hij (walk_mem_support_of_inc_of_mem_edges (P i) hi hxy.inc_left)
        (walk_mem_support_of_inc_of_mem_edges (P j) hj hxy.inc_left)
  have hfin3 : ∀ k : Fin 9, k.val < 3 → k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hfin36 : ∀ k : Fin 9, 3 ≤ k.val → k.val < 6 → k = 3 ∨ k = 4 ∨ k = 5 := by decide
  have hfin69 : ∀ k : Fin 9, 6 ≤ k.val → k = 6 ∨ k = 7 ∨ k = 8 := by decide
  have hW_subC₁ : ∀ (k : Fin 9), k.val < 3 → ∀ e ∈ (W k).edges, e ∈ C₁.edges := fun k hk e he ↦ by
    rcases hfin3 k hk with rfl | rfl | rfl
    · exact (hedgC₁ e).mpr (Or.inl he)
    · exact (hedgC₁ e).mpr (Or.inr (Or.inl he))
    · exact (hedgC₁ e).mpr (Or.inr (Or.inr he))
  have hW_subC₂ : ∀ (k : Fin 9), 3 ≤ k.val → k.val < 6 → ∀ e ∈ (W k).edges, e ∈ C₂.edges :=
    fun k hk1 hk2 e he ↦ by
      rcases hfin36 k hk1 hk2 with rfl | rfl | rfl
      · exact (hedgC₂ e).mpr (Or.inl he)
      · exact (hedgC₂ e).mpr (Or.inr (Or.inl he))
      · exact (hedgC₂ e).mpr (Or.inr (Or.inr he))
  have hW_edisj_P : ∀ (k : Fin 9) (e : β), 6 ≤ k.val → e ∈ (W k).edges →
      e ∉ C₁.edges ∧ e ∉ C₂.edges := fun k e hk he ↦ by
    rcases hfin69 k hk with rfl | rfl | rfl
    · exact hP_edisj_C 0 e he
    · exact hP_edisj_C 1 e he
    · exact hP_edisj_C 2 e he
  have hW_edisj : Pairwise fun k l : Fin 9 ↦ (W k).edges.Disjoint (W l).edges := by
    intro k l hkl e h1 h2
    by_cases hk1 : k.val < 3
    · by_cases hl1 : l.val < 3
      · rcases hfin3 k hk1 with rfl | rfl | rfl <;> rcases hfin3 l hl1 with rfl | rfl | rfl
        all_goals first
          | exact hkl rfl | exact hde1_01_12 h1 h2 | exact hde1_01_12 h2 h1
          | exact hde1_01_02 h1 h2 | exact hde1_01_02 h2 h1
          | exact hde1_12_02 h1 h2 | exact hde1_12_02 h2 h1
      · by_cases hl2 : l.val < 6
        · exact hC₁C₂_edisj (hW_subC₁ k hk1 e h1) (hW_subC₂ l (by omega) hl2 e h2)
        · exact (hW_edisj_P l e (by omega) h2).1 (hW_subC₁ k hk1 e h1)
    · by_cases hk2 : k.val < 6
      · by_cases hl1 : l.val < 3
        · exact hC₁C₂_edisj (hW_subC₁ l hl1 e h2) (hW_subC₂ k (by omega) hk2 e h1)
        · by_cases hl2 : l.val < 6
          · rcases hfin36 k (by omega) hk2 with rfl | rfl | rfl <;>
              rcases hfin36 l (by omega) hl2 with rfl | rfl | rfl
            all_goals first
              | exact hkl rfl | exact hde2_01_12 h1 h2 | exact hde2_01_12 h2 h1
              | exact hde2_01_02 h1 h2 | exact hde2_01_02 h2 h1
              | exact hde2_12_02 h1 h2 | exact hde2_12_02 h2 h1
          · exact (hW_edisj_P l e (by omega) h2).2 (hW_subC₂ k (by omega) hk2 e h1)
      · by_cases hl1 : l.val < 3
        · exact (hW_edisj_P k e (by omega) h1).1 (hW_subC₁ l hl1 e h2)
        · by_cases hl2 : l.val < 6
          · exact (hW_edisj_P k e (by omega) h1).2 (hW_subC₂ l (by omega) hl2 e h2)
          · rcases hfin69 k (by omega) with rfl | rfl | rfl <;>
              rcases hfin69 l (by omega) with rfl | rfl | rfl
            all_goals first | exact hkl rfl | exact hP_edisj (by decide) h1 h2
  have hW_supC₁ : ∀ (k : Fin 9), k.val < 3 → ∀ w ∈ (W k).support, w ∈ C₁.support :=
    fun k hk w hw ↦ by
      rcases hfin3 k hk with rfl | rfl | rfl
      · exact hsup1_01 w hw
      · exact hsup1_12 w hw
      · exact hsup1_02 w hw
  have hW_supC₂ : ∀ (k : Fin 9), 3 ≤ k.val → k.val < 6 → ∀ w ∈ (W k).support, w ∈ C₂.support :=
    fun k hk1 hk2 w hw ↦ by
      rcases hfin36 k hk1 hk2 with rfl | rfl | rfl
      · exact hsup2_01 w hw
      · exact hsup2_12 w hw
      · exact hsup2_02 w hw
  have hnot_P1 : ∀ (w : α) (j : Fin 3), w ∈ C₁.support → w ≠ a j → w ∉ (P j).support :=
    fun w j hw hne hwP ↦
      (hP_int j w hwP hne (fun h ↦ hdisj hw (h ▸ List.mem_toFinset.mp (hb j)))).1
        (List.mem_toFinset.mpr hw)
  have hnot_P2 : ∀ (w : α) (j : Fin 3), w ∈ C₂.support → w ≠ b j → w ∉ (P j).support :=
    fun w j hw hne hwP ↦
      (hP_int j w hwP (fun h ↦ hdisj (h ▸ List.mem_toFinset.mp (ha j)) hw) hne).2
        (List.mem_toFinset.mpr hw)
  have hC₁_arc_int : ∀ (k : Fin 9) (w : α), k.val < 3 → w ∈ (W k).support →
      w ≠ v (prismSrc k) → w ≠ v (prismDst k) →
      (∀ i : Fin 6, w ≠ v i) ∧ ∀ l : Fin 9, l ≠ k → w ∉ (W l).support := by
    intro k w hk hw hws hwd
    have hwC₁ : w ∈ C₁.support := hW_supC₁ k hk w hw
    have hw_not_other : ∀ l : Fin 9, l.val < 3 → l ≠ k → w ∉ (W l).support := fun l hl hlk ↦ by
      rcases hfin3 k hk with rfl | rfl | rfl <;> rcases hfin3 l hl with rfl | rfl | rfl
      all_goals first
        | exact (hlk rfl).elim
        | exact (hint1_01 w hw hws hwd).1 | exact (hint1_01 w hw hws hwd).2
        | exact (hint1_12 w hw hws hwd).1 | exact (hint1_12 w hw hws hwd).2
        | exact (hint1_02 w hw hws hwd).1 | exact (hint1_02 w hw hws hwd).2
    have hwa : ∀ j : Fin 3, w ≠ a j := fun j hEq ↦ by
      rcases hfin3 k hk with rfl | rfl | rfl <;> fin_cases j
      all_goals first
        | exact hws hEq | exact hwd hEq
        | exact hw_not_other 1 (by decide) (by decide) (hEq ▸ Q₁_12.end_mem_support)
        | exact hw_not_other 0 (by decide) (by decide) (hEq ▸ Q₁_01.start_mem_support)
        | exact hw_not_other 0 (by decide) (by decide) (hEq ▸ Q₁_01.end_mem_support)
    refine ⟨fun i ↦ by
        match i with
        | 0 => exact hwa 0 | 1 => exact hwa 1 | 2 => exact hwa 2
        | 3 => exact fun h ↦ hdisj hwC₁ (h ▸ List.mem_toFinset.mp (hb 0))
        | 4 => exact fun h ↦ hdisj hwC₁ (h ▸ List.mem_toFinset.mp (hb 1))
        | 5 => exact fun h ↦ hdisj hwC₁ (h ▸ List.mem_toFinset.mp (hb 2)),
      fun l hlk ↦ ?_⟩
    by_cases hl1 : l.val < 3
    · exact hw_not_other l hl1 hlk
    · by_cases hl2 : l.val < 6
      · exact fun h ↦ hdisj hwC₁ (hW_supC₂ l (by omega) hl2 w h)
      · rcases hfin69 l (by omega) with rfl | rfl | rfl
        · exact hnot_P1 w 0 hwC₁ (hwa 0)
        · exact hnot_P1 w 1 hwC₁ (hwa 1)
        · exact hnot_P1 w 2 hwC₁ (hwa 2)
  have hC₂_arc_int : ∀ (k : Fin 9) (w : α), 3 ≤ k.val → k.val < 6 → w ∈ (W k).support →
      w ≠ v (prismSrc k) → w ≠ v (prismDst k) →
      (∀ i : Fin 6, w ≠ v i) ∧ ∀ l : Fin 9, l ≠ k → w ∉ (W l).support := by
    intro k w hk1 hk2 hw hws hwd
    have hwC₂ : w ∈ C₂.support := hW_supC₂ k hk1 hk2 w hw
    have hw_not_other : ∀ l : Fin 9, 3 ≤ l.val → l.val < 6 → l ≠ k → w ∉ (W l).support :=
      fun l hl1 hl2 hlk ↦ by
        rcases hfin36 k hk1 hk2 with rfl | rfl | rfl <;>
          rcases hfin36 l hl1 hl2 with rfl | rfl | rfl
        all_goals first
          | exact (hlk rfl).elim
          | exact (hint2_01 w hw hws hwd).1 | exact (hint2_01 w hw hws hwd).2
          | exact (hint2_12 w hw hws hwd).1 | exact (hint2_12 w hw hws hwd).2
          | exact (hint2_02 w hw hws hwd).1 | exact (hint2_02 w hw hws hwd).2
    have hwb : ∀ j : Fin 3, w ≠ b j := fun j hEq ↦ by
      rcases hfin36 k hk1 hk2 with rfl | rfl | rfl <;> fin_cases j
      all_goals first
        | exact hws hEq | exact hwd hEq
        | exact hw_not_other 4 (by decide) (by decide) (by decide) (hEq ▸ Q₂_12.end_mem_support)
        | exact hw_not_other 3 (by decide) (by decide) (by decide) (hEq ▸ Q₂_01.start_mem_support)
        | exact hw_not_other 3 (by decide) (by decide) (by decide) (hEq ▸ Q₂_01.end_mem_support)
    refine ⟨fun i ↦ by
        match i with
        | 0 => exact fun h ↦ hdisj (h ▸ List.mem_toFinset.mp (ha 0)) hwC₂
        | 1 => exact fun h ↦ hdisj (h ▸ List.mem_toFinset.mp (ha 1)) hwC₂
        | 2 => exact fun h ↦ hdisj (h ▸ List.mem_toFinset.mp (ha 2)) hwC₂
        | 3 => exact hwb 0 | 4 => exact hwb 1 | 5 => exact hwb 2,
      fun l hlk ↦ ?_⟩
    by_cases hl1 : l.val < 3
    · exact fun h ↦ hdisj (hW_supC₁ l hl1 w h) hwC₂
    · by_cases hl2 : l.val < 6
      · exact hw_not_other l (by omega) hl2 hlk
      · rcases hfin69 l (by omega) with rfl | rfl | rfl
        · exact hnot_P2 w 0 hwC₂ (hwb 0)
        · exact hnot_P2 w 1 hwC₂ (hwb 1)
        · exact hnot_P2 w 2 hwC₂ (hwb 2)
  have hP_arc_int : ∀ (k : Fin 9) (w : α), 6 ≤ k.val → w ∈ (W k).support →
      w ≠ v (prismSrc k) → w ≠ v (prismDst k) →
      (∀ i : Fin 6, w ≠ v i) ∧ ∀ l : Fin 9, l ≠ k → w ∉ (W l).support := by
    intro k w hk hw hws hwd
    have ⟨hnotA, hnotB⟩ : w ∉ A ∧ w ∉ B := by
      rcases hfin69 k hk with rfl | rfl | rfl
      · exact hP_int 0 w hw hws hwd
      · exact hP_int 1 w hw hws hwd
      · exact hP_int 2 w hw hws hwd
    refine ⟨fun i ↦ by
        match i with
        | 0 => exact fun h ↦ hnotA (h ▸ ha 0) | 1 => exact fun h ↦ hnotA (h ▸ ha 1)
        | 2 => exact fun h ↦ hnotA (h ▸ ha 2) | 3 => exact fun h ↦ hnotB (h ▸ hb 0)
        | 4 => exact fun h ↦ hnotB (h ▸ hb 1) | 5 => exact fun h ↦ hnotB (h ▸ hb 2),
      fun l hlk ↦ ?_⟩
    by_cases hl1 : l.val < 3
    · exact fun h ↦ hnotA (List.mem_toFinset.mpr (hW_supC₁ l hl1 w h))
    · by_cases hl2 : l.val < 6
      · exact fun h ↦ hnotB (List.mem_toFinset.mpr (hW_supC₂ l (by omega) hl2 w h))
      · rcases hfin69 k hk with rfl | rfl | rfl <;> rcases hfin69 l (by omega) with rfl | rfl | rfl
        all_goals first | exact (hlk rfl).elim | exact hP_disj (by decide) hw
  have hW_int : ∀ k w, w ∈ (W k).support → w ≠ v (prismSrc k) → w ≠ v (prismDst k) →
      (∀ i : Fin 6, w ≠ v i) ∧ ∀ l : Fin 9, l ≠ k → w ∉ (W l).support := fun k w hw hws hwd ↦ by
    by_cases hk1 : k.val < 3
    · exact hC₁_arc_int k w hk1 hw hws hwd
    · by_cases hk2 : k.val < 6
      · exact hC₂_arc_int k w (by omega) hk2 hw hws hwd
      · exact hP_arc_int k w (by omega) hw hws hwd
  obtain ⟨sig', N, hsig'_iff, hNM, hNIso⟩ :=
    prism_subdivision_minor sig v hv_inj W hW_path hW_edisj hW_int
  have hodd_sig' : IsOddPrismSig sig' := by
    refine ⟨?_, ?_⟩
    · exact odd_tri_of_partition
        (S₁ := {e | e ∈ Q₁_01.edges} ∩ sig) (S₂ := {e | e ∈ Q₁_12.edges} ∩ sig)
        (S₃ := {e | e ∈ Q₁_02.edges} ∩ sig)
        (by decide : s((0 : Fin 6), 1) ≠ s(1, 2))
        (by decide : s((0 : Fin 6), 1) ≠ s(0, 2))
        (by decide : s((1 : Fin 6), 2) ≠ s(0, 2))
        (C₁.edges.finite_toSet.inter_of_left sig)
        (Set.disjoint_left.mpr fun e h1 h2 ↦ hde1_01_12 h1.1 h2.1)
        (Set.disjoint_left.mpr fun e h1 h2 ↦ hde1_01_02 h1.1 h2.1)
        (Set.disjoint_left.mpr fun e h1 h2 ↦ hde1_12_02 h1.1 h2.1)
        (by ext e; simp only [mem_inter_iff, mem_union, Set.mem_ofPred_eq, hedgC₁]; tauto)
        hC₁_odd (hsig'_iff 0) (hsig'_iff 1) (hsig'_iff 2)
    · exact odd_tri_of_partition
        (S₁ := {e | e ∈ Q₂_01.edges} ∩ sig) (S₂ := {e | e ∈ Q₂_12.edges} ∩ sig)
        (S₃ := {e | e ∈ Q₂_02.edges} ∩ sig)
        (by decide : s((3 : Fin 6), 4) ≠ s(4, 5))
        (by decide : s((3 : Fin 6), 4) ≠ s(3, 5))
        (by decide : s((4 : Fin 6), 5) ≠ s(3, 5))
        (C₂.edges.finite_toSet.inter_of_left sig)
        (Set.disjoint_left.mpr fun e h1 h2 ↦ hde2_01_12 h1.1 h2.1)
        (Set.disjoint_left.mpr fun e h1 h2 ↦ hde2_01_02 h1.1 h2.1)
        (Set.disjoint_left.mpr fun e h1 h2 ↦ hde2_12_02 h1.1 h2.1)
        (by ext e; simp only [mem_inter_iff, mem_union, Set.mem_ofPred_eq, hedgC₂]; tauto)
        hC₂_odd (hsig'_iff 3) (hsig'_iff 4) (hsig'_iff 5)
  rcases signedPrism_hasIsoMinor_k5_or_fanoDual sig' hodd_sig' with hk5 | hf7
  · exact Or.inl (isIsoMinor_trans ⟨N, hNM, hNIso⟩ hk5)
  · exact Or.inr (isIsoMinor_trans ⟨N, hNM, hNIso⟩ hf7)

/-- Every `OddCyclePair` in a finite `3`-connected simple graph yields a minor of
`signedCoext G sig` isomorphic to either `M*(K₅)` or `fanoMatroid✶`. -/
theorem OddCyclePair.hasIsoMinor_bondK5_or_fanoDual {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hG : G.IsThreeConnSimple) {sig : Set β} (P : OddCyclePair G sig) :
    (∃ N : Matroid (Option β),
        N ≤m signedCoext G sig ∧
        N.IsIso (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 5))).cycleMatroid✶) ∨
      (∃ N : Matroid (Option β),
        N ≤m signedCoext G sig ∧ N.IsIso fanoMatroid✶) := by
  have hG3 : G.IsLooplessThreeConn := ⟨hG.loopless, hG.four_le_ncard_vertexSet,
    hG.isVertexConnected_three⟩
  have hlen3 : ∀ {u : α} (C : G.Walk u u), C.IsCycle → 3 ≤ C.length := fun C hC ↦ by
    cases C with
    | nil => exact (hC.ne_nil rfl).elim
    | cons e₁ h₁ q₁ =>
      cases q₁ with
      | nil => exact (hG.loopless.not_isLoopAt e₁ _ h₁).elim
      | cons e₂ h₂ q₂ =>
        cases q₂ with
        | nil =>
          have heq : e₁ = e₂ := hG.simple.eq_of_isLink h₁ h₂.symm
          exact (((Graph.Walk.isTrail_cons e₁ h₁ _).mp hC.isTrail).2 (by simp [heq])).elim
        | cons _ _ _ => simp
  have hodd₁ : Odd (({e | e ∈ P.C₁.edges} ∩ sig).ncard) := by
    have hEq : {e | e ∈ P.C₁.edges} ∩ sig = {P.e₁} := by
      ext e; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨he, hs⟩ ↦ (P.huniq₁ e he).mp hs,
        fun h ↦ h ▸ ⟨P.he₁, (P.huniq₁ P.e₁ P.he₁).mpr rfl⟩⟩
    rw [hEq, Set.ncard_singleton]; exact ⟨0, rfl⟩
  have hodd₂ : Odd (({e | e ∈ P.C₂.edges} ∩ sig).ncard) := by
    have hEq : {e | e ∈ P.C₂.edges} ∩ sig = {P.e₂} := by
      ext e; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨he, hs⟩ ↦ (P.huniq₂ e he).mp hs,
        fun h ↦ h ▸ ⟨P.he₂, (P.huniq₂ P.e₂ P.he₂).mpr rfl⟩⟩
    rw [hEq, Set.ncard_singleton]; exact ⟨0, rfl⟩
  exact exists_k5_or_fanoDual_of_two_disjoint_odd_cycles hG3 sig P.C₁ P.C₂ P.hC₁ P.hC₂
    (hlen3 P.C₁ P.hC₁) (hlen3 P.C₂ P.hC₂) hodd₁ hodd₂ P.hdisj

end Main

end Matroid
