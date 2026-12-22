/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Matching Polynomial Recurrences and the Heilmann–Lieb Real-Rootedness Theorem

Deletion recurrences for `SimpleGraph.edgeMatchingCount` and `SimpleGraph.matchingPoly`, the
edge-matching expansion, degree, monicity, and isomorphism invariance of `SimpleGraph.matchingPoly`,
the Heilmann–Lieb real-rootedness theorem (proved via the upper half-plane inductive ratio
invariant), the squared even-polynomial factorization identity over the roots of `matchingPoly`,
and concrete nontrivial witnesses on `⊥, ⊤ : SimpleGraph (Fin 2)`.

## Main declarations

* `SimpleGraph.edgeMatchingCount_eq_deleteEdges_add_induce`,
  `SimpleGraph.edgeMatchingCount_eq_induce_add_sum_neighbors`:
  edge-deletion and vertex-deletion recurrences for `SimpleGraph.edgeMatchingCount`.
* `SimpleGraph.matchingPoly_eq_sum_edgeMatchingCount`, `SimpleGraph.natDegree_matchingPoly`,
  `SimpleGraph.monic_matchingPoly`, `SimpleGraph.Iso.matchingPoly_eq`:
  edge-matching expansion, degree, monicity, and isomorphism invariance of
  `SimpleGraph.matchingPoly`.
* `SimpleGraph.matchingPoly_eq_deleteEdges_sub_induce`,
  `SimpleGraph.matchingPoly_eq_X_mul_induce_sub_sum_neighbors`:
  edge-deletion and vertex-deletion recurrences for `SimpleGraph.matchingPoly`.
* `SimpleGraph.im_aeval_matchingPoly_div_induce_pos`,
  `SimpleGraph.aeval_matchingPoly_ne_zero_of_im_pos`,
  `SimpleGraph.aeval_matchingPoly_ne_zero_of_im_ne_zero`,
  `SimpleGraph.splits_matchingPoly`, `SimpleGraph.card_roots_matchingPoly`:
  Heilmann–Lieb real-rootedness theorem and its corollaries.
* `SimpleGraph.sq_sum_edgeMatchingCount_eq_prod_roots`:
  squared even-polynomial factorization identity `(∑ m_t(G) x^{2t})^2 = ∏ (1 + μ^2 x^2)`.
* `SimpleGraph.matchingPoly_bot_fin_two`, `SimpleGraph.matchingPoly_top_fin_two`,
  `SimpleGraph.roots_bot_fin_two`, `SimpleGraph.roots_top_fin_two`,
  `SimpleGraph.aeval_I_matchingPoly_top_fin_two`:
  concrete nontrivial witnesses on `Fin 2`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Deletion Recurrences for `edgeMatchingCount` -/

section EdgeMatchingRecurrences

private lemma disjoint_toFinset_sym2Map_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (e₁ e₂ : Sym2 V) :
    Disjoint (f.sym2Map e₁).toFinset (f.sym2Map e₂).toFinset ↔
      Disjoint e₁.toFinset e₂.toFinset := by
  refine ⟨fun hd ↦ Finset.disjoint_left.mpr fun u h₁ h₂ ↦ Finset.disjoint_left.mp hd
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp h₁, rfl⟩))
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp h₂, rfl⟩)),
    fun hd ↦ Finset.disjoint_left.mpr fun w h₁ h₂ ↦ ?_⟩
  obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp h₁)
  obtain ⟨u₂, hu₂, hu_eq⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp h₂)
  exact Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr hu₁)
    (Sym2.mem_toFinset.mpr (f.injective hu_eq ▸ hu₂))

private lemma isEdgeMatching_map_emb {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) {ℓ : ℕ} {M : Finset (Sym2 V)}
    (hM : G.IsEdgeMatching ℓ M) : H.IsEdgeMatching ℓ (M.map f.sym2Map) := by
  classical
  rw [isEdgeMatching_iff_card] at hM ⊢
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, by rw [Finset.card_map, hM.2.2]⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    have hadj := hM.1 a ha
    induction a using Sym2.ind with | _ x y => exact hf x y hadj
  · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp h₂
    exact (disjoint_toFinset_sym2Map_iff f a₁ a₂).mpr
      (hM.2.1 ha₁ ha₂ fun h ↦ hne (congrArg _ h))

private lemma isEdgeMatching_preimage_emb {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ u v, H.Adj (f u) (f v) → G.Adj u v) {M : Finset (Sym2 W)} {k : ℕ}
    (hM : H.IsEdgeMatching k M) :
    G.IsEdgeMatching #(M.preimage f.sym2Map f.sym2Map.injective.injOn)
      (M.preimage f.sym2Map f.sym2Map.injective.injOn) := by
  classical
  have hM' := isEdgeMatching_iff_card.mp hM
  refine isEdgeMatching_iff_card.mpr ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hn ↦ ?_, rfl⟩
  · have hadj := hM'.1 _ (Finset.mem_preimage.mp he)
    induction e using Sym2.ind with | _ a b => exact hf a b hadj
  · exact (disjoint_toFinset_sym2Map_iff f e₁ e₂).mp
      (hM'.2.1 (Finset.mem_preimage.mp h₁) (Finset.mem_preimage.mp h₂)
        fun h ↦ hn (f.sym2Map.injective h))

private lemma map_preimage_subtype_sym2 {V : Type*} {P : V → Prop} {M : Finset (Sym2 V)}
    (hP : ∀ e ∈ M, ∀ x ∈ e, P x) :
    (M.preimage (Function.Embedding.subtype P).sym2Map
        (Function.Embedding.subtype P).sym2Map.injective.injOn).map
      (Function.Embedding.subtype P).sym2Map = M := by
  classical
  ext e; simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
    exact ⟨s(⟨a, hP _ he a (Sym2.mem_mk_left a b)⟩, ⟨b, hP _ he b (Sym2.mem_mk_right a b)⟩),
      he, rfl⟩

private lemma card_filter_notMem_edgeMatchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e₀ : Sym2 V) (ℓ : ℕ) :
    #((G.edgeMatchings ℓ).filter fun M ↦ e₀ ∉ M) = (G.deleteEdges {e₀}).edgeMatchingCount ℓ := by
  rw [edgeMatchingCount_eq_card_edgeMatchings]; congr 1; ext M
  simp only [Finset.mem_filter, mem_edgeMatchings_iff, isEdgeMatching_iff_card,
    edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨fun e he ↦ ⟨h1 e he, fun heq ↦ h4 (heq ▸ he)⟩, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨fun e he ↦ (h1 e he).1, h2, h3⟩, fun he₀ ↦ (h1 e₀ he₀).2 rfl⟩⟩

private lemma card_split_mem_edgeMatchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e₀ : Sym2 V) (ℓ : ℕ) :
    G.edgeMatchingCount ℓ =
      #((G.edgeMatchings ℓ).filter fun M ↦ e₀ ∉ M) +
        #((G.edgeMatchings ℓ).filter fun M ↦ e₀ ∈ M) := by
  rw [edgeMatchingCount_eq_card_edgeMatchings, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
  congr 1; ext M; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-- Edge-deletion recurrence for `SimpleGraph.edgeMatchingCount`: for any adjacent vertices
`u` and `v`, `m_{t+1}(G) = m_{t+1}(G - uv) + m_t(G - u - v)`. -/
theorem edgeMatchingCount_eq_deleteEdges_add_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) (t : ℕ) :
    G.edgeMatchingCount (t + 1) =
      (G.deleteEdges {s(u, v)}).edgeMatchingCount (t + 1) +
        (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeMatchingCount t := by
  let e₀ : Sym2 V := s(u, v)
  rw [card_split_mem_edgeMatchings G e₀ (t + 1), card_filter_notMem_edgeMatchings G e₀ (t + 1)]
  congr 1
  rw [edgeMatchingCount_eq_card_edgeMatchings]
  let inc : {w : V | w ≠ u ∧ w ≠ v} ↪ V := Function.Embedding.subtype _
  have hdisj : ∀ e', Disjoint e₀.toFinset (inc.sym2Map e').toFinset := fun e' ↦
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx₂)
      exact (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx₁)).elim y.property.1 y.property.2
  have hnm : ∀ N : Finset (Sym2 {w : V | w ≠ u ∧ w ≠ v}), e₀ ∉ N.map inc.sym2Map :=
    fun N hm ↦ by
      obtain ⟨e', _, he'⟩ := Finset.mem_map.mp hm
      exact Finset.disjoint_left.mp (hdisj e') (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
        (he' ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
  refine (Finset.card_bij (fun N _ ↦ insert e₀ (N.map inc.sym2Map)) ?_ ?_ ?_).symm
  · intro N hN
    have hN' := mem_edgeMatchings_iff.mp hN
    have hmap := isEdgeMatching_map_emb (G := G.induce {w : V | w ≠ u ∧ w ≠ v}) (H := G)
      inc (fun _ _ h ↦ h) hN'
    have hmap' := isEdgeMatching_iff_card.mp hmap
    refine Finset.mem_filter.mpr ⟨mem_edgeMatchings_iff.mpr (isEdgeMatching_iff_card.mpr
        ⟨fun _ he ↦ (Finset.mem_insert.mp he).elim (· ▸ huv) (hmap'.1 _),
          fun _ he₁ _ he₂ hne ↦ ?_,
          by rw [Finset.card_insert_of_notMem (hnm N), hmap'.2.2]⟩),
      Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.mp he₁ with rfl | h₁ <;>
      rcases Finset.mem_insert.mp he₂ with rfl | h₂
    · exact (hne rfl).elim
    · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h₂; exact hdisj e'
    · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h₁; exact (hdisj e').symm
    · exact hmap'.2.1 h₁ h₂ hne
  · intro N₁ _ N₂ _ heq
    exact Finset.map_injective inc.sym2Map (by
      simpa [Finset.erase_insert (hnm N₁), Finset.erase_insert (hnm N₂)] using
        congrArg (fun S ↦ S.erase e₀) heq)
  · intro M hM; obtain ⟨hM_mem, he₀⟩ := Finset.mem_filter.mp hM
    have hMm := mem_edgeMatchings_iff.mp hM_mem
    have hM' := isEdgeMatching_iff_card.mp hMm
    have herase_match : G.IsEdgeMatching t (M.erase e₀) := isEdgeMatching_iff_card.mpr
      ⟨fun e he ↦ hM'.1 e (Finset.mem_of_mem_erase he),
        fun _ h₁ _ h₂ hne ↦ hM'.2.1 (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂) hne,
        by rw [Finset.card_erase_of_mem he₀, hM'.2.2]; omega⟩
    let N := (M.erase e₀).preimage inc.sym2Map inc.sym2Map.injective.injOn
    have hmapN : N.map inc.sym2Map = M.erase e₀ := map_preimage_subtype_sym2 fun e he x hx ↦ by
      have hd := Finset.disjoint_left.mp (hM'.2.1 (Finset.mem_erase.mp he).2 he₀
        (Finset.mem_erase.mp he).1) (Sym2.mem_toFinset.mpr hx)
      exact ⟨fun h ↦ hd (Sym2.mem_toFinset.mpr (h ▸ Sym2.mem_mk_left u v)),
        fun h ↦ hd (Sym2.mem_toFinset.mpr (h ▸ Sym2.mem_mk_right u v))⟩
    have hcardN : #N = t := by
      have hc := congrArg Finset.card hmapN
      rw [Finset.card_map, Finset.card_erase_of_mem he₀, hM'.2.2] at hc; omega
    refine ⟨N, mem_edgeMatchings_iff.mpr ?_, by rw [hmapN, Finset.insert_erase he₀]⟩
    have hpre := isEdgeMatching_preimage_emb (G := G.induce {w : V | w ≠ u ∧ w ≠ v}) (H := G)
      inc (fun _ _ h ↦ h) herase_match
    rwa [hcardN] at hpre

/-- Vertex-deletion recurrence for `SimpleGraph.edgeMatchingCount`: for any vertex `v`,
`m_{t+1}(G) = m_{t+1}(G - v) + ∑ u ∈ G.neighborFinset v, m_t(G - v - u)`. -/
theorem edgeMatchingCount_eq_induce_add_sum_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (t : ℕ) :
    G.edgeMatchingCount (t + 1) =
      (G.induce {w : V | w ≠ v}).edgeMatchingCount (t + 1) +
        ∑ u ∈ G.neighborFinset v, (G.induce {w : V | w ≠ v ∧ w ≠ u}).edgeMatchingCount t := by
  let A := (G.edgeMatchings (t + 1)).filter fun M ↦ ∀ e ∈ M, v ∉ e
  let B (u : V) := (G.edgeMatchings (t + 1)).filter fun M ↦ s(v, u) ∈ M
  have hcov : G.edgeMatchings (t + 1) = A ∪ (G.neighborFinset v).biUnion B := by
    ext M; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      mem_neighborFinset]
    refine ⟨fun hM ↦ ?_, fun h ↦ h.elim And.left fun ⟨_, _, hM, _⟩ ↦ hM⟩
    by_cases hv : ∀ e ∈ M, v ∉ e
    · exact Or.inl ⟨hM, hv⟩
    · right; push Not at hv; obtain ⟨e, heM, hve⟩ := hv
      have hadj := (isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hM)).1 e heM
      induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨b, hadj, hM, heM⟩
        · exact ⟨a, hadj.symm, hM, by rwa [Sym2.eq_swap]⟩
  have hdisjA : Disjoint A ((G.neighborFinset v).biUnion B) :=
    Finset.disjoint_left.mpr fun _ hA hB ↦ by
      obtain ⟨u, _, hBu⟩ := Finset.mem_biUnion.mp hB
      exact (Finset.mem_filter.mp hA).2 s(v, u) (Finset.mem_filter.mp hBu).2 (Sym2.mem_mk_left v u)
  have hdisjB : (G.neighborFinset v : Set V).PairwiseDisjoint B := by
    intro u₁ hu₁ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro M h₁ h₂
    have hene : s(v, u₁) ≠ s(v, u₂) := fun h ↦ (Sym2.eq_iff.mp h).elim
      (fun ⟨_, h2⟩ ↦ hne h2) (fun ⟨_, h2⟩ ↦ ((G.mem_neighborFinset v u₁).mp hu₁).ne h2.symm)
    exact Finset.disjoint_left.mp
      ((isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp (Finset.mem_filter.mp h₁).1)).2.1
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hene)
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left v u₁))
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left v u₂))
  have hA : #A = (G.induce {w : V | w ≠ v}).edgeMatchingCount (t + 1) := by
    rw [edgeMatchingCount_eq_card_edgeMatchings]
    let inc : {w : V | w ≠ v} ↪ V := Function.Embedding.subtype _
    refine (Finset.card_bij (fun N _ ↦ N.map inc.sym2Map)
      (fun N hN ↦ Finset.mem_filter.mpr ⟨mem_edgeMatchings_iff.mpr
          (isEdgeMatching_map_emb (G := G.induce {w : V | w ≠ v}) (H := G)
            inc (fun _ _ h ↦ h) (mem_edgeMatchings_iff.mp hN)),
        fun _ he hv ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he; obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hv
          exact y.property hy⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective _ h)
      (fun M hM ↦ by
        obtain ⟨hM_mem, hno⟩ := Finset.mem_filter.mp hM
        have hMm := mem_edgeMatchings_iff.mp hM_mem
        let N := M.preimage inc.sym2Map inc.sym2Map.injective.injOn
        have hmapN : N.map inc.sym2Map = M :=
          map_preimage_subtype_sym2 fun e he x hx h ↦ hno e he (h ▸ hx)
        have hcardN : #N = t + 1 := by
          have hc := congrArg Finset.card hmapN
          rw [Finset.card_map, hMm.2] at hc; exact hc
        have hpre := isEdgeMatching_preimage_emb (G := G.induce {w : V | w ≠ v}) (H := G)
          inc (fun _ _ h ↦ h) hMm
        rw [hcardN] at hpre
        exact ⟨N, mem_edgeMatchings_iff.mpr hpre, hmapN⟩)).symm
  have hB : ∀ u ∈ G.neighborFinset v,
      #(B u) = (G.induce {w : V | w ≠ v ∧ w ≠ u}).edgeMatchingCount t := fun u hu ↦ by
    have hdel := G.edgeMatchingCount_eq_deleteEdges_add_induce ((G.mem_neighborFinset v u).mp hu) t
    have hsp := card_split_mem_edgeMatchings G s(v, u) (t + 1)
    rw [card_filter_notMem_edgeMatchings] at hsp
    change #((G.edgeMatchings (t + 1)).filter fun M ↦ s(v, u) ∈ M) = _; omega
  rw [edgeMatchingCount_eq_card_edgeMatchings, hcov, Finset.card_union_of_disjoint hdisjA,
    Finset.card_biUnion hdisjB, hA]
  exact congrArg _ (Finset.sum_congr rfl hB)

end EdgeMatchingRecurrences

/-! ### 2. Matching Polynomial Expansion, Degree, Monicity, and Recurrences -/

section MatchingPolyProperties

variable {V W : Type*}

/-- Expansion of `SimpleGraph.matchingPoly` in terms of `SimpleGraph.edgeMatchingCount`. -/
theorem matchingPoly_eq_sum_edgeMatchingCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.matchingPoly =
      ∑ t ∈ Finset.range (Fintype.card V / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ t * (G.edgeMatchingCount t : ℝ)) *
          Polynomial.X ^ (Fintype.card V - 2 * t) := by
  ext m
  rw [coeff_matchingPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  set n := Fintype.card V
  by_cases hm : m ≤ n
  · simp only [hm, ↓reduceIte]
    rcases Nat.even_or_odd (n - m) with ⟨t₀, ht₀⟩ | hodd
    · have h2t₀ : 2 * t₀ = n - m := by omega
      have ht₀_mem : t₀ ∈ Finset.range (n / 2 + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single t₀]
      · rw [G.edgeMatchingCount_eq_matchingCount, h2t₀, show (n - m) / 2 = t₀ by omega,
          show n - (n - m) = m by omega]
        simp
      · intro t ht hne
        have ht_le : 2 * t ≤ n := by rw [Finset.mem_range] at ht; omega
        simp [show m ≠ n - 2 * t from fun h ↦ hne (by omega)]
      · intro hnot; exact (hnot ht₀_mem).elim
    · rw [G.matchingCount_eq_zero_of_odd hodd, Nat.cast_zero, mul_zero]
      exact (Finset.sum_eq_zero fun t ht ↦ by
        have ht_le : 2 * t ≤ n := by rw [Finset.mem_range] at ht; omega
        have hne : m ≠ n - 2 * t := fun h ↦ by
          have : n - m = 2 * t := by omega
          exact Nat.not_even_iff_odd.mpr hodd ⟨t, by omega⟩
        simp [hne]).symm
  · simp only [hm, ↓reduceIte]
    exact (Finset.sum_eq_zero fun t _ ↦ by
      have hne : m ≠ n - 2 * t := fun h ↦ hm (h ▸ Nat.sub_le n (2 * t))
      simp [hne]).symm

/-- The natural degree of `G.matchingPoly` equals `Fintype.card V`. -/
theorem natDegree_matchingPoly [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.matchingPoly.natDegree = Fintype.card V := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_matchingPoly]
    simp [not_le.mpr hm]
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [coeff_matchingPoly]; simp)

/-- The matching polynomial `G.matchingPoly` is monic. -/
theorem monic_matchingPoly [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.matchingPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_matchingPoly, coeff_matchingPoly]
  simp

/-- Isomorphic finite graphs have equal matching polynomials. -/
theorem Iso.matchingPoly_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.matchingPoly = H.matchingPoly := by
  rw [G.matchingPoly_eq_sum_edgeMatchingCount, H.matchingPoly_eq_sum_edgeMatchingCount,
    Fintype.card_congr e.toEquiv]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [e.edgeMatchingCount_eq t]

private lemma card_subtype_ne [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun w ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_subtype_ne_pair [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {w : V | w ≠ u ∧ w ≠ v} = Fintype.card V - 2 := by
  rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v)
    (fun w ↦ by simp [and_comm]),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

private lemma coeff_matchingPoly_of_even [Fintype V] [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (hm : m ≤ Fintype.card V) (hev : Even (Fintype.card V - m)) :
    G.matchingPoly.coeff m =
      (-1 : ℝ) ^ ((Fintype.card V - m) / 2) *
        (G.edgeMatchingCount ((Fintype.card V - m) / 2) : ℝ) := by
  simp only [coeff_matchingPoly, hm, ↓reduceIte, edgeMatchingCount_eq_matchingCount]
  rcases hev with ⟨t, ht⟩
  rw [show 2 * ((Fintype.card V - m) / 2) = Fintype.card V - m by omega]

private lemma coeff_matchingPoly_of_odd [Fintype V] [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (hm : m ≤ Fintype.card V) (hodd : Odd (Fintype.card V - m)) :
    G.matchingPoly.coeff m = 0 := by
  simp only [coeff_matchingPoly, hm, ↓reduceIte, G.matchingCount_eq_zero_of_odd hodd,
    Nat.cast_zero, mul_zero]

private lemma coeff_matchingPoly_of_gt [Fintype V] [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (hm : Fintype.card V < m) : G.matchingPoly.coeff m = 0 := by
  rw [coeff_matchingPoly]
  simp [not_le.mpr hm]

/-- Edge-deletion recurrence for `SimpleGraph.matchingPoly`: for any adjacent vertices `u` and
`v`, `m(G, X) = m(G - uv, X) - m(G - u - v, X)`. -/
theorem matchingPoly_eq_deleteEdges_sub_induce [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) :
    G.matchingPoly =
      (G.deleteEdges {s(u, v)}).matchingPoly -
        (G.induce {w : V | w ≠ u ∧ w ≠ v}).matchingPoly := by
  ext m
  rw [Polynomial.coeff_sub]
  set n := Fintype.card V
  have hc2 : Fintype.card {w : V | w ≠ u ∧ w ≠ v} = n - 2 :=
    card_subtype_ne_pair (G.ne_of_adj huv)
  have h2le : 2 ≤ n := Fintype.one_lt_card_iff.mpr ⟨u, v, G.ne_of_adj huv⟩
  by_cases hm_gt : n < m
  · rw [coeff_matchingPoly_of_gt _ hm_gt, coeff_matchingPoly_of_gt _ hm_gt,
      coeff_matchingPoly_of_gt _ (by omega : Fintype.card {w : V | w ≠ u ∧ w ≠ v} < m), sub_zero]
  · have hm : m ≤ n := not_lt.mp hm_gt
    rcases Nat.even_or_odd (n - m) with hev | hodd
    · by_cases hm2 : m ≤ n - 2
      · have ht : 1 ≤ (n - m) / 2 := by omega
        set t := (n - m) / 2 - 1
        have ht1 : (n - m) / 2 = t + 1 := by omega
        have hev2 : Even (Fintype.card {w : V | w ≠ u ∧ w ≠ v} - m) := by
          rw [hc2]; rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        have hdiv2 : (Fintype.card {w : V | w ≠ u ∧ w ≠ v} - m) / 2 = t := by
          rw [hc2]; omega
        rw [coeff_matchingPoly_of_even _ hm hev, coeff_matchingPoly_of_even _ hm hev,
          coeff_matchingPoly_of_even _ (by omega) hev2, ht1, hdiv2,
          G.edgeMatchingCount_eq_deleteEdges_add_induce huv t, Nat.cast_add, pow_succ', neg_one_mul]
        ring
      · have hmn : m = n := by rcases hev with ⟨k, hk⟩; omega
        subst hmn
        rw [coeff_matchingPoly_of_even _ le_rfl (by simp),
          coeff_matchingPoly_of_even _ le_rfl (by simp),
          coeff_matchingPoly_of_gt _ (by omega : Fintype.card {w : V | w ≠ u ∧ w ≠ v} < n)]
        simp
    · rw [coeff_matchingPoly_of_odd _ hm hodd, coeff_matchingPoly_of_odd _ hm hodd]
      by_cases hm2 : m ≤ n - 2
      · have hodd2 : Odd (Fintype.card {w : V | w ≠ u ∧ w ≠ v} - m) := by
          rw [hc2]; rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        rw [coeff_matchingPoly_of_odd _ (by omega) hodd2, sub_zero]
      · rw [coeff_matchingPoly_of_gt _ (by omega : Fintype.card {w : V | w ≠ u ∧ w ≠ v} < m),
          sub_zero]

/-- Vertex-deletion recurrence for `SimpleGraph.matchingPoly`: for any vertex `v`,
`m(G, X) = X * m(G - v, X) - ∑ u ∈ G.neighborFinset v, m(G - v - u, X)`. -/
theorem matchingPoly_eq_X_mul_induce_sub_sum_neighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.matchingPoly =
      Polynomial.X * (G.induce {w : V | w ≠ v}).matchingPoly -
        ∑ u ∈ G.neighborFinset v, (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly := by
  ext m
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  set n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcv : Fintype.card {w : V | w ≠ v} = n - 1 := card_subtype_ne v
  have hcvu : ∀ u ∈ G.neighborFinset v, Fintype.card {w : V | w ≠ v ∧ w ≠ u} = n - 2 :=
    fun u hu ↦ card_subtype_ne_pair ((G.mem_neighborFinset v u).mp hu).ne
  by_cases hm_gt : n < m
  · have hm_pos : m ≠ 0 := by omega
    rw [coeff_matchingPoly_of_gt _ hm_gt,
      show m = (m - 1) + 1 by omega, Polynomial.coeff_X_mul,
      coeff_matchingPoly_of_gt _ (by rw [hcv]; omega),
      Finset.sum_eq_zero fun u hu ↦ coeff_matchingPoly_of_gt _ (by rw [hcvu u hu]; omega),
      sub_zero]
  · have hm : m ≤ n := not_lt.mp hm_gt
    rcases Nat.even_or_odd (n - m) with hev | hodd
    · by_cases hmn : m = n
      · subst hmn
        rw [coeff_matchingPoly_of_even _ le_rfl (by simp),
          show n = (n - 1) + 1 by omega, Polynomial.coeff_X_mul,
          coeff_matchingPoly_of_even _ (by rw [hcv]) (by rw [hcv, Nat.sub_self]; exact Even.zero),
          Finset.sum_eq_zero fun u hu ↦ coeff_matchingPoly_of_gt _ (by rw [hcvu u hu]; omega)]
        simp [hcv]
      · have hlt : m < n := lt_of_le_of_ne hm hmn
        have h2le : 2 ≤ n := by rcases hev with ⟨k, hk⟩; omega
        set t := (n - m) / 2 - 1
        have ht1 : (n - m) / 2 = t + 1 := by rcases hev with ⟨k, hk⟩; omega
        have h2t : 2 * (t + 1) = n - m := by dsimp [t]; rcases hev with ⟨k, hk⟩; omega
        have hm2 : m ≤ n - 2 := by omega
        have hrec := G.edgeMatchingCount_eq_induce_add_sum_neighbors v t
        have hev_vu : ∀ u ∈ G.neighborFinset v,
            Even (Fintype.card {w : V | w ≠ v ∧ w ≠ u} - m) := fun u hu ↦ by
          rw [hcvu u hu]; exact ⟨t, by omega⟩
        have hdiv_vu : ∀ u ∈ G.neighborFinset v,
            (Fintype.card {w : V | w ≠ v ∧ w ≠ u} - m) / 2 = t := fun u hu ↦ by
          rw [hcvu u hu]; omega
        have hsum_vu : ∑ u ∈ G.neighborFinset v,
            (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly.coeff m =
            ∑ u ∈ G.neighborFinset v,
              (-1 : ℝ) ^ t * ((G.induce {w : V | w ≠ v ∧ w ≠ u}).edgeMatchingCount t : ℝ) :=
          Finset.sum_congr rfl fun u hu ↦ by
            rw [coeff_matchingPoly_of_even _ (by rw [hcvu u hu]; exact hm2) (hev_vu u hu),
              hdiv_vu u hu]
        rw [coeff_matchingPoly_of_even _ hm hev, ht1, hsum_vu, ← Finset.mul_sum]
        cases m with
        | zero =>
          have hgv0 : (G.induce {w : V | w ≠ v}).edgeMatchingCount (t + 1) = 0 :=
            edgeMatchingCount_eq_zero_of_gt _ (by rw [hcv]; omega)
          rw [hgv0, zero_add] at hrec
          rw [Polynomial.coeff_X_mul_zero, zero_sub, hrec, Nat.cast_sum, pow_succ', neg_one_mul]
          ring
        | succ m' =>
          have hev_v : Even (Fintype.card {w : V | w ≠ v} - m') := by
            rw [hcv]; exact ⟨t + 1, by omega⟩
          have hdiv_v : (Fintype.card {w : V | w ≠ v} - m') / 2 = t + 1 := by
            rw [hcv]; omega
          rw [Polynomial.coeff_X_mul,
            coeff_matchingPoly_of_even _ (by rw [hcv]; omega) hev_v, hdiv_v, hrec,
            Nat.cast_add, Nat.cast_sum, pow_succ', neg_one_mul]
          ring
    · rw [coeff_matchingPoly_of_odd _ hm hodd]
      have hx_term : (Polynomial.X * (G.induce {w : V | w ≠ v}).matchingPoly).coeff m = 0 := by
        cases m with
        | zero => exact Polynomial.coeff_X_mul_zero _
        | succ m' =>
          rw [Polynomial.coeff_X_mul]
          exact coeff_matchingPoly_of_odd _ (by rw [hcv]; omega)
            (by rw [hcv]; rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩)
      have hvu_term : ∑ u ∈ G.neighborFinset v,
          (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly.coeff m = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have h2le : 2 ≤ n := Fintype.one_lt_card_iff.mpr
          ⟨v, u, ((G.mem_neighborFinset v u).mp hu).ne⟩
        by_cases hm2 : m ≤ n - 2
        · exact coeff_matchingPoly_of_odd _ (by rw [hcvu u hu]; exact hm2)
            (by rw [hcvu u hu]; rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
        · have hgt2 : Fintype.card {w : V | w ≠ v ∧ w ≠ u} < m := by
            rw [hcvu u hu]; omega
          exact coeff_matchingPoly_of_gt _ hgt2
      rw [hx_term, hvu_term, sub_zero]

end MatchingPolyProperties

/-! ### 3. Heilmann–Lieb Real-Rootedness Theorem and Root Factorization -/

section HeilmannLieb

private def induceErasePairIso {V : Type*} (G : SimpleGraph V) (v u : V) (huv : u ≠ v) :
    (G.induce {w : V | w ≠ v}).induce {w : {w : V | w ≠ v} | w ≠ ⟨u, huv⟩} ≃g
      G.induce {w : V | w ≠ v ∧ w ≠ u} where
  toFun w := ⟨w.val.val, w.val.property, fun h ↦ w.property (Subtype.ext h)⟩
  invFun w := ⟨⟨w.val, w.property.1⟩, fun h ↦ w.property.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma neg_inv_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-w⁻¹).im := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hw (Complex.normSq_pos.mpr hw0)

private lemma heilmannLieb_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → ∀ {z : ℂ}, 0 < z.im →
        Polynomial.aeval z G.matchingPoly ≠ 0 ∧
          ∀ v : V, 0 < (Polynomial.aeval z G.matchingPoly /
            Polynomial.aeval z (G.induce {w : V | w ≠ v}).matchingPoly).im := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G hn z hz
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      refine ⟨?_, fun v ↦ (IsEmpty.false v).elim⟩
      have hpoly : G.matchingPoly = 1 := by
        rw [matchingPoly_def, hn]; simp
      rw [hpoly, map_one]; exact one_ne_zero
    · have hratio : ∀ v : V, 0 < (Polynomial.aeval z G.matchingPoly /
          Polynomial.aeval z (G.induce {w : V | w ≠ v}).matchingPoly).im := by
        intro v
        let Gv := G.induce {w : V | w ≠ v}
        have hcv : Fintype.card {w : V | w ≠ v} < n := by
          rw [card_subtype_ne v, hn]; omega
        obtain ⟨hpv_ne, hih_v⟩ := ih (Fintype.card {w : V | w ≠ v}) hcv Gv rfl hz
        have hrec := G.matchingPoly_eq_X_mul_induce_sub_sum_neighbors v
        have haeval : Polynomial.aeval z G.matchingPoly =
            z * Polynomial.aeval z Gv.matchingPoly -
              ∑ u ∈ G.neighborFinset v,
                Polynomial.aeval z (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly := by
          simpa only [map_sub, map_mul, Polynomial.aeval_X, map_sum] using
            congrArg (Polynomial.aeval z) hrec
        have hdiv : Polynomial.aeval z G.matchingPoly / Polynomial.aeval z Gv.matchingPoly =
            z + ∑ u ∈ G.neighborFinset v,
              -(Polynomial.aeval z (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly /
                Polynomial.aeval z Gv.matchingPoly) := by
          rw [haeval, sub_div, mul_div_cancel_right₀ _ hpv_ne, Finset.sum_div,
            sub_eq_add_neg, ← Finset.sum_neg_distrib]
        have hterm : ∀ u ∈ G.neighborFinset v,
            0 < (-(Polynomial.aeval z (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly /
              Polynomial.aeval z Gv.matchingPoly)).im := by
          intro u hu
          have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne.symm
          have hiso := Iso.matchingPoly_eq (induceErasePairIso G v u huv)
          have hpos_vu : 0 < (Polynomial.aeval z Gv.matchingPoly /
              Polynomial.aeval z (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly).im := by
            rw [← hiso]; exact hih_v ⟨u, huv⟩
          have hdiv_inv : Polynomial.aeval z (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly /
              Polynomial.aeval z Gv.matchingPoly =
              (Polynomial.aeval z Gv.matchingPoly /
                Polynomial.aeval z (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly)⁻¹ := by
            rw [inv_div]
          rw [hdiv_inv]
          exact neg_inv_im_pos hpos_vu
        rw [hdiv, Complex.add_im, Complex.im_sum]
        exact add_pos_of_pos_of_nonneg hz (Finset.sum_nonneg fun u hu ↦ (hterm u hu).le)
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (hn.symm ▸ hn_pos)
      refine ⟨fun h0 ↦ ?_, hratio⟩
      have hpos0 := hratio v₀
      rw [h0, zero_div, Complex.zero_im] at hpos0
      exact lt_irrefl 0 hpos0

/-- **Heilmann–Lieb interlacing imaginary-part positivity**: for every finite simple graph `G`,
every vertex `v`, and every `z : ℂ` with `0 < z.im`, the ratio
`m(G, z) / m(G - v, z)` lies strictly in the open upper half-plane. -/
theorem im_aeval_matchingPoly_div_induce_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) {z : ℂ} (hz : 0 < z.im) :
    0 < (Polynomial.aeval z G.matchingPoly /
      Polynomial.aeval z (G.induce {w : V | w ≠ v}).matchingPoly).im :=
  (heilmannLieb_aux (Fintype.card V) G rfl hz).2 v

/-- For every finite simple graph `G`, `G.matchingPoly` has no zeros in the open upper
half-plane `{z : ℂ | 0 < z.im}`. -/
theorem aeval_matchingPoly_ne_zero_of_im_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {z : ℂ} (hz : 0 < z.im) : Polynomial.aeval z G.matchingPoly ≠ 0 :=
  (heilmannLieb_aux (Fintype.card V) G rfl hz).1

/-- For every finite simple graph `G`, `G.matchingPoly` has no non-real complex roots:
`z.im ≠ 0 → Polynomial.aeval z G.matchingPoly ≠ 0`. -/
theorem aeval_matchingPoly_ne_zero_of_im_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {z : ℂ} (hz : z.im ≠ 0) : Polynomial.aeval z G.matchingPoly ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have him : 0 < (starRingEnd ℂ z).im := by simp [hlt]
    intro h0
    have hconj := G.aeval_matchingPoly_ne_zero_of_im_pos him
    rw [Polynomial.aeval_conj, h0, map_zero] at hconj
    exact hconj rfl
  · exact G.aeval_matchingPoly_ne_zero_of_im_pos hgt

/-- **Heilmann–Lieb Real-Rootedness Theorem**: the matching polynomial `G.matchingPoly` splits
over `ℝ` for every finite simple graph `G`. -/
theorem splits_matchingPoly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.matchingPoly.Splits := by
  refine Polynomial.Splits.of_splits_algebraMap
    (IsAlgClosed.splits (G.matchingPoly.map (algebraMap ℝ ℂ))) fun z hz ↦ ?_
  have hz0 : Polynomial.aeval z G.matchingPoly = 0 :=
    (Polynomial.mem_rootSet_of_ne G.monic_matchingPoly.ne_zero).mp hz
  have him : z.im = 0 := by_contra fun hne ↦ G.aeval_matchingPoly_ne_zero_of_im_ne_zero hne hz0
  exact ⟨z.re, Complex.ext rfl (by simp [him])⟩

/-- The matching polynomial `G.matchingPoly` has `Fintype.card V` real roots counted with
multiplicity. -/
theorem card_roots_matchingPoly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.matchingPoly.roots.card = Fintype.card V := by
  rw [← G.splits_matchingPoly.natDegree_eq_card_roots, G.natDegree_matchingPoly]

private lemma const_pow_card_mul_prod_map {α R : Type*} [CommRing R] (c : R) (f : α → R)
    (m : Multiset α) : c ^ m.card * (m.map f).prod = (m.map fun a ↦ c * f a).prod := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, ← ih]
    ring

/-- **Squared even-polynomial factorization identity**: for any finite simple graph `G` and
every `x : ℝ`,
`(∑ t ∈ range (|V| / 2 + 1), m_t(G) * x ^ (2 * t)) ^ 2 = ∏ μ ∈ roots(m(G)), (1 + μ^2 * x^2)`. -/
theorem sq_sum_edgeMatchingCount_eq_prod_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : ℝ) :
    (∑ t ∈ Finset.range (Fintype.card V / 2 + 1),
      (G.edgeMatchingCount t : ℝ) * x ^ (2 * t)) ^ 2 =
      (G.matchingPoly.roots.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod := by
  by_cases hx : x = 0
  · subst hx
    have h0 : 0 ∈ Finset.range (Fintype.card V / 2 + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    rw [Finset.sum_eq_single 0 (fun t _ ht ↦ by simp [ht]) (fun hnot ↦ (hnot h0).elim)]
    simp
  · let n := Fintype.card V
    let S : ℝ := ∑ t ∈ Finset.range (n / 2 + 1), (G.edgeMatchingCount t : ℝ) * x ^ (2 * t)
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    let z : ℂ := Complex.I * (x : ℂ)⁻¹
    have hlhs_sum : (-Complex.I * (x : ℂ)) ^ n * Polynomial.aeval z G.matchingPoly = (S : ℂ) := by
      rw [G.matchingPoly_eq_sum_edgeMatchingCount, map_sum, Finset.mul_sum]
      push_cast [S]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht2 : 2 * t ≤ n := by rw [Finset.mem_range] at ht; omega
      simp only [map_mul, map_pow, map_neg, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
        Complex.coe_algebraMap, Complex.ofReal_natCast]
      have hsplit : n = 2 * t + (n - 2 * t) := by omega
      have hpow_even : (-Complex.I * (x : ℂ)) ^ (2 * t) * (-1 : ℂ) ^ t = (x : ℂ) ^ (2 * t) := by
        rw [mul_pow, pow_mul, neg_sq, Complex.I_sq, mul_right_comm, ← mul_pow]
        simp
      have hpow_tail : (-Complex.I * (x : ℂ)) ^ (n - 2 * t) * z ^ (n - 2 * t) = 1 := by
        rw [← mul_pow]
        have h1 : (-Complex.I * (x : ℂ)) * z = 1 := by
          dsimp [z]
          rw [show (-Complex.I * (x : ℂ)) * (Complex.I * (x : ℂ)⁻¹) =
              (-(Complex.I * Complex.I)) * ((x : ℂ) * (x : ℂ)⁻¹) by ring,
            Complex.I_mul_I, neg_neg, mul_inv_cancel₀ hxC, mul_one]
        rw [h1, one_pow]
      calc (-Complex.I * (x : ℂ)) ^ n *
            ((-1 : ℂ) ^ t * (G.edgeMatchingCount t : ℂ) * z ^ (n - 2 * t))
          = (G.edgeMatchingCount t : ℂ) *
              (((-Complex.I * (x : ℂ)) ^ (2 * t) * (-1 : ℂ) ^ t) *
                ((-Complex.I * (x : ℂ)) ^ (n - 2 * t) * z ^ (n - 2 * t))) := by
              rw [show (-Complex.I * (x : ℂ)) ^ n =
                (-Complex.I * (x : ℂ)) ^ (2 * t) * (-Complex.I * (x : ℂ)) ^ (n - 2 * t) by
                  rw [← pow_add, Nat.add_sub_cancel' ht2]]
              ring
        _ = (G.edgeMatchingCount t : ℂ) * (x : ℂ) ^ (2 * t) := by
              rw [hpow_even, hpow_tail, mul_one]
    have hsplitC : (G.matchingPoly.map (algebraMap ℝ ℂ)).Splits :=
      G.splits_matchingPoly.map (algebraMap ℝ ℂ)
    have hrootsC : (G.matchingPoly.map (algebraMap ℝ ℂ)).roots =
        G.matchingPoly.roots.map (algebraMap ℝ ℂ) :=
      G.splits_matchingPoly.roots_map (algebraMap ℝ ℂ)
    have haeval_prod : Polynomial.aeval z G.matchingPoly =
        (G.matchingPoly.roots.map fun μ : ℝ ↦ z - (μ : ℂ)).prod := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map,
        hsplitC.eval_eq_prod_roots_of_monic (G.monic_matchingPoly.map _), hrootsC,
        Multiset.map_map]
      rfl
    have hprodC : (S : ℂ) =
        (G.matchingPoly.roots.map fun μ : ℝ ↦ (1 : ℂ) + Complex.I * (μ : ℂ) * (x : ℂ)).prod := by
      rw [← hlhs_sum, haeval_prod,
        show n = G.matchingPoly.roots.card from G.card_roots_matchingPoly.symm,
        const_pow_card_mul_prod_map]
      congr 1; refine Multiset.map_congr rfl fun μ _ ↦ ?_
      dsimp [z]
      calc (-Complex.I * (x : ℂ)) * (Complex.I * (x : ℂ)⁻¹ - (μ : ℂ))
          = -(Complex.I * Complex.I) * ((x : ℂ) * (x : ℂ)⁻¹) +
              Complex.I * (μ : ℂ) * (x : ℂ) := by ring
        _ = 1 + Complex.I * (μ : ℂ) * (x : ℂ) := by
              rw [Complex.I_mul_I, neg_neg, mul_inv_cancel₀ hxC, mul_one]
    have hnorm := congrArg Complex.normSq hprodC
    rw [Complex.normSq_ofReal, ← sq, map_multiset_prod, Multiset.map_map] at hnorm
    refine hnorm.trans ?_
    congr 1; refine Multiset.map_congr rfl fun μ _ ↦ ?_
    simp only [Function.comp_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
      Complex.add_im, Complex.one_im, Complex.mul_im, one_mul, zero_add]
    ring

end HeilmannLieb

/-! ### 4. Concrete Nontrivial Witnesses on `Fin 2` -/

section Witnesses

/-- Matching polynomial of the edgeless graph on `2` vertices: `m(⊥, X) = X^2`. -/
theorem matchingPoly_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).matchingPoly = Polynomial.X ^ 2 := by
  rw [matchingPoly_eq_sum_edgeMatchingCount, Fintype.card_fin]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, one_mul, edgeMatchingCount_zero, Nat.cast_one,
    map_one, Nat.mul_zero, Nat.sub_zero, pow_one, mul_one, Nat.sub_self]
  have h1 : (⊥ : SimpleGraph (Fin 2)).edgeMatchingCount 1 = 0 := by
    rw [edgeMatchingCount_one]; simp
  simp [h1]

/-- Root multiset of `(⊥ : SimpleGraph (Fin 2)).matchingPoly`: `{0, 0}`. -/
theorem roots_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).matchingPoly.roots = {0, 0} := by
  rw [matchingPoly_bot_fin_two, Polynomial.roots_X_pow]
  rfl

/-- Matching polynomial of `K_2` (`⊤ : SimpleGraph (Fin 2)`): `m(K_2, X) = X^2 - 1`. -/
theorem matchingPoly_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).matchingPoly = Polynomial.X ^ 2 - 1 := by
  rw [matchingPoly_eq_sum_edgeMatchingCount, Fintype.card_fin]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, one_mul, edgeMatchingCount_zero, Nat.cast_one,
    map_one, Nat.mul_zero, Nat.sub_zero, pow_one, Nat.sub_self]
  have h1 : (⊤ : SimpleGraph (Fin 2)).edgeMatchingCount 1 = 1 := by
    rw [edgeMatchingCount_one, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  rw [h1]
  simp [sub_eq_add_neg]

/-- Root multiset of `(⊤ : SimpleGraph (Fin 2)).matchingPoly`: `{1, -1}`. -/
theorem roots_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).matchingPoly.roots = {1, -1} := by
  have hfac : (⊤ : SimpleGraph (Fin 2)).matchingPoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    rw [matchingPoly_top_fin_two]; simp only [map_one, map_neg]; ring
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)),
    show (Polynomial.X - Polynomial.C (-1 : ℝ)) = Polynomial.X - Polynomial.C (-1 : ℝ) from rfl]
  simp only [Polynomial.roots_X_sub_C]
  exact Multiset.singleton_add 1 {-1}

/-- Evaluation of `m(K_2, X)` at `i`: `m(K_2, i) = -2 ≠ 0`. -/
theorem aeval_I_matchingPoly_top_fin_two :
    Polynomial.aeval Complex.I (⊤ : SimpleGraph (Fin 2)).matchingPoly = -2 := by
  rw [matchingPoly_top_fin_two]
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, Complex.I_sq]
  norm_num

end Witnesses

end SimpleGraph
