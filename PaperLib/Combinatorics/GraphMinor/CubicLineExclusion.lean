module

public import PaperLib.Combinatorics.GraphMinor.VertexSplit
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.GraphMinor.PlanarCubicLine
import PaperLib.Combinatorics.GraphMinor.InterlaceTenObstruction

/-!
# Bridge Dichotomy and Excluded-Minor Characterization of Non-Planar Cubic Line Graphs

This module proves that $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) is the unique finite
cyclically $4$-connected $3$-regular simple graph whose line graph is non-planar and excludes
$K_{3,3}+v$ (`SimpleGraph.k33PlusV`) as a minor:

1. **Residual bridge structure over a $K_{3,3}$-subdivision (`K33Subdiv.remGraph`)**:
   in `R.deleteEdges S.edgeSetS`, branch vertices are isolated, subdivision internal vertices have
   degree `1`, and every non-trivial bridge attaches to `S` at internal vertices of at least two
   distinct subdivision paths (after ruling out single-path bridges via vertex `3`-connectivity).
2. **Cross-bridge, interlacing arch-chain, and `3`-edge-cut exclusion**:
   bridges meeting two vertex-disjoint edges of $K_{3,3}$ yield `v8Graph` subdivisions; minimal
   single-path arch chains reaching an interlacing shore bridge yield `k33PlusV` line-graph minors
   via `K33Subdiv.k33PlusV_of_arch_chain`; and non-interlacing star-bridge configurations admit a
   `3`-edge cut separating two cycles, contradicting cyclic `4`-connectivity.

## Main declarations

* `nonempty_iso_k33_of_cubic_lineGraph_not_isMinor_k33PlusV`: every finite cyclically $4$-connected
  $3$-regular simple graph with non-planar, $K_{3,3}+v$-minor-free line graph is isomorphic to
  `completeBipartiteGraph (Fin 3) (Fin 3)`.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

open _root_.SimpleGraph

/-! ### 1. Disjoint-Path Cycles, Bridge Degrees, and Connectivity Cuts -/

section BridgeExclusion

/-- Two internally disjoint simple paths `qA, qB : G.Walk u v` (`u ≠ v`) of combined length at
least `3` form a simple cycle `qA.append qB.reverse`. -/
private lemma isCycle_append_reverse_of_disjoint_paths {W : Type*} {G : SimpleGraph W} {u v : W}
    {qA qB : G.Walk u v} (hqA : qA.IsPath) (hqB : qB.IsPath) (hne : u ≠ v)
    (hlen3 : 3 ≤ qA.length + qB.length)
    (hinter : ∀ z, z ∈ qA.support → z ∈ qB.support → z = u ∨ z = v) :
    (qA.append qB.reverse).IsCycle := by
  let c := qA.append qB.reverse
  have hposA : 0 < qA.length := by
    cases h : qA with
    | nil => exact (hne (Walk.Nil.eq (h ▸ Walk.Nil.nil))).elim
    | cons _ _ => simp
  have hsupp_tail : c.support.tail = qA.support.tail.dropLast ++ qB.reverse.support := by
    rw [Walk.support_append_eq_support_dropLast_append]
    cases hs : qA.support with
    | nil => exact (Walk.support_ne_nil qA hs).elim
    | cons hd tl =>
      have htl_ne : tl ≠ [] := fun h0 ↦ by
        have hl := qA.length_support
        rw [hs, h0] at hl
        simp only [List.length_cons, List.length_nil] at hl
        omega
      rw [List.dropLast_cons_of_ne_nil htl_ne, List.cons_append, List.tail_cons, List.tail_cons]
  have hndA : qA.support.Nodup := hqA.support_nodup
  have hconcatA : qA.support.dropLast ++ [v] = qA.support := by
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil qA)
    rwa [Walk.getLast_support] at happ
  have hnd_tail : c.support.tail.Nodup := by
    rw [hsupp_tail]
    have hsubA : qA.support.tail.dropLast.Sublist qA.support :=
      (List.dropLast_sublist _).trans (List.tail_sublist _)
    refine List.nodup_append'.mpr ⟨hndA.sublist hsubA, hqB.reverse.support_nodup, fun z h1 h2 ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at h2
    rcases hinter z (hsubA.subset h1) h2 with rfl | rfl
    · cases hs : qA.support with
      | nil => exact (Walk.support_ne_nil qA hs).elim
      | cons hd tl =>
        have hhd : hd = z := by simpa [hs] using Walk.head_support qA
        rw [hs, hhd, List.nodup_cons] at hndA; rw [hs] at h1
        exact hndA.1 (List.mem_of_mem_dropLast h1)
    · rw [← hconcatA, List.nodup_append'] at hndA
      have hz_dl : z ∈ qA.support.dropLast := by
        cases hs : qA.support with
        | nil => exact (Walk.support_ne_nil qA hs).elim
        | cons hd tl =>
          rw [hs] at h1
          by_cases htl : tl = []
          · subst htl; simp at h1
          · rw [List.dropLast_cons_of_ne_nil htl]; exact List.mem_cons_of_mem _ h1
      exact hndA.2.2 hz_dl (List.mem_singleton.mpr rfl)
  have hc_len : 3 ≤ c.length := by
    simp only [c, Walk.length_append, Walk.length_reverse]; omega
  have hedges_nd : c.edges.Nodup := by
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, c.length_support, Nat.add_sub_cancel]
    have hget_tail : ∀ i (hi : i < c.length),
        c.support.tail[i]'(htail_len ▸ hi) = c.getVert (i + 1) := by
      intro i hi
      have hs : c.support.tail[i]'(htail_len ▸ hi) =
          c.support[i + 1]'(by rw [c.length_support]; omega) :=
        List.getElem_tail (htail_len ▸ hi)
      rw [hs, ← c.getVert_eq_support_getElem (by omega)]
    have hinj_pos : ∀ {i j : ℕ}, 0 < i → i ≤ c.length → 0 < j → j ≤ c.length →
        c.getVert i = c.getVert j → i = j := by
      intro i j hi0 hiL hj0 hjL heq
      have h1 := hget_tail (i - 1) (by omega)
      have h2 := hget_tail (j - 1) (by omega)
      rw [Nat.sub_add_cancel hi0] at h1; rw [Nat.sub_add_cancel hj0] at h2
      have hij := (List.nodup_iff_injective_getElem.mp hnd_tail)
        (a₁ := ⟨i - 1, by rw [htail_len]; omega⟩)
        (a₂ := ⟨j - 1, by rw [htail_len]; omega⟩)
        (h1.trans (heq.trans h2.symm))
      have hv := Fin.mk.inj hij; omega
    have h0_eq_L : c.getVert 0 = c.getVert c.length :=
      c.getVert_zero.trans c.getVert_length.symm
    have hinj_mod : ∀ {i j : ℕ}, i < c.length → j < c.length →
        c.getVert i = c.getVert j → i = j := by
      intro i j hi hj heq
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · omega
        · have := hinj_pos (Nat.pos_of_ne_zero hj0) hj.le (by omega) le_rfl (heq.symm.trans h0_eq_L)
          omega
      · by_cases hj0 : j = 0
        · subst hj0
          have := hinj_pos (Nat.pos_of_ne_zero hi0) hi.le (by omega) le_rfl (heq.trans h0_eq_L)
          omega
        · exact hinj_pos (Nat.pos_of_ne_zero hi0) hi.le (Nat.pos_of_ne_zero hj0) hj.le heq
    have hedges_get : ∀ {x y : W} (w : G.Walk x y) (i : ℕ) (hi : i < w.edges.length),
        w.edges[i] = s(w.getVert i, w.getVert (i + 1)) := by
      intro x y w; induction w with
      | nil => intro _ hi; simp at hi
      | cons _ _ ih =>
        intro i hi; cases i with
        | zero => simp
        | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
    change c.edges[i] = c.edges[j] at heq
    rw [hedges_get c i hi, hedges_get c j hj] at heq
    rw [Walk.length_edges] at hi hj
    apply Fin.ext
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hinj_mod hi hj h1
    · by_cases hjL : j + 1 = c.length
      · have hi0 : i = 0 := hinj_mod hi (by omega) (h1.trans (hjL ▸ h0_eq_L.symm))
        have h1j : c.getVert 1 = c.getVert j := by simpa [hi0] using h2
        have hj1 : j = 1 := (hinj_mod (by omega : 1 < c.length) hj h1j).symm
        omega
      · have hij1 : i = j + 1 := hinj_mod hi (by omega) h1
        by_cases hiL : i + 1 = c.length
        · have h0j : c.getVert 0 = c.getVert j := h0_eq_L.trans (hiL ▸ h2)
          have hj0 : j = 0 := (hinj_mod (by omega) hj h0j).symm
          omega
        · have := hinj_mod (by omega) hj h2; omega
  exact { edges_nodup := hedges_nd
          ne_nil := fun hnil ↦ by
            have h0 : c.length = 0 := congrArg Walk.length hnil
            omega
          support_nodup := hnd_tail }

private abbrev K33 := completeBipartiteGraph (Fin 3) (Fin 3)

private lemma k33_adj_inl_inr (i j : Fin 3) : K33.Adj (.inl i) (.inr j) := by simp [K33]

private def K33Subdiv.rev {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R) : K33Subdiv R where
  f x := S.f (Equiv.sumComm (Fin 3) (Fin 3) x)
  hf := S.hf.comp (Equiv.sumComm (Fin 3) (Fin 3)).injective
  path i j := (S.path j i).reverse
  isPath i j := (S.isPath j i).reverse
  avoid i j w hw := by
    rcases w with k | k
    · change S.f (.inr k) ∈ (S.path j i).reverse.support at hw
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact (S.avoid j i (.inr k) hw).elim (fun h ↦ (Sum.inr_ne_inl h).elim)
        (fun h ↦ Or.inl (congrArg Sum.inl (Sum.inr.inj h)))
    · change S.f (.inl k) ∈ (S.path j i).reverse.support at hw
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact (S.avoid j i (.inl k) hw).elim (fun h ↦ Or.inr (congrArg Sum.inr (Sum.inl.inj h)))
        (fun h ↦ (Sum.inl_ne_inr h).elim)
  disj i₁ j₁ i₂ j₂ hne z hz₁ hz₂ := by
    change z ∈ (S.path j₁ i₁).reverse.support at hz₁
    change z ∈ (S.path j₂ i₂).reverse.support at hz₂
    rw [Walk.support_reverse, List.mem_reverse] at hz₁ hz₂
    obtain ⟨e₁, e₂⟩ := S.disj j₁ i₁ j₂ i₂
      (fun h ↦ hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)) z hz₁ hz₂
    exact ⟨e₁.symm, e₂.symm⟩

private def K33Subdiv.edgeSetS {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R) :
    Set (Sym2 W) :=
  {e | ∃ i j : Fin 3, e ∈ (S.path i j).edges}

private def K33Subdiv.vertSetS {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R) :
    Set W :=
  {z | ∃ i j : Fin 3, z ∈ (S.path i j).support}

private def K33Subdiv.remGraph {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R) :
    SimpleGraph W :=
  R.deleteEdges S.edgeSetS

private lemma mem_edges_of_path_adj_internal {W : Type*} {R : SimpleGraph W} {u v : W}
    {p : R.Walk u v} (hp : p.IsPath) {k : ℕ} (hk0 : 0 < k) (hkL : k < p.length)
    {w : W} (hmem : s(p.getVert k, w) ∈ p.edges) :
    w = p.getVert (k - 1) ∨ w = p.getVert (k + 1) := by
  have hex_idx : ∀ {a b : W} (q : R.Walk a b) {e : Sym2 W},
      e ∈ q.edges → ∃ m < q.length, e = s(q.getVert m, q.getVert (m + 1)) := by
    intro a b q; induction q with
    | nil => intro _ h; simp at h
    | cons _ _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | htail
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨m, hm, rfl⟩ := ih htail
        exact ⟨m + 1, Nat.add_lt_add_right hm 1, rfl⟩
  obtain ⟨m, hmL, hsym⟩ := hex_idx p hmem
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hkm : k = m := path_getVert_inj hp hkL.le hmL.le h1
    exact Or.inr (hkm ▸ h2)
  · have hkm : k = m + 1 := path_getVert_inj hp hkL.le (by omega) h1
    exact Or.inl (by rw [h2]; congr 1; omega)

private lemma K33Subdiv.branch_no_rem_adj {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (S : K33Subdiv R)
    (w : Fin 3 ⊕ Fin 3) (y : W) : ¬ S.remGraph.Adj (S.f w) y := by
  have hinl : ∀ (S₀ : K33Subdiv R) (i : Fin 3) (z : W),
      R.Adj (S₀.f (.inl i)) z → ∃ j : Fin 3, s(S₀.f (.inl i), z) ∈ (S₀.path i j).edges := by
    intro S₀ i z hadj
    have hnn : ∀ j : Fin 3, ¬ (S₀.path i j).Nil :=
      fun j hnil ↦ S₀.hf.ne Sum.inl_ne_inr hnil.eq
    let emb : Fin 3 → R.neighborSet (S₀.f (.inl i)) :=
      fun j ↦ ⟨(S₀.path i j).snd, Walk.adj_snd (hnn j)⟩
    have hemb_inj : Function.Injective emb := by
      intro j₁ j₂ heq
      by_contra hne
      have hsnd : (S₀.path i j₁).snd = (S₀.path i j₂).snd := Subtype.mk.inj heq
      have hne_u : (S₀.path i j₁).snd ≠ S₀.f (.inl i) := (Walk.adj_snd (hnn j₁)).ne.symm
      obtain ⟨e₁, e₂⟩ := S₀.disj i j₁ i j₂ (fun h ↦ hne (Prod.mk.inj h).2)
        (S₀.path i j₁).snd ((S₀.path i j₁).getVert_mem_support 1)
        (hsnd ▸ (S₀.path i j₂).getVert_mem_support 1)
      exact hne (Sum.inr.inj (S₀.hf ((e₁.resolve_left hne_u).symm.trans (e₂.resolve_left hne_u))))
    have hsurj : Function.Surjective emb := by
      classical
      have _ : Fintype (R.neighborSet (S₀.f (.inl i))) := Fintype.ofFinite _
      refine ((Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, ?_⟩).2
      rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hreg]
    obtain ⟨j, hj⟩ := hsurj ⟨z, hadj⟩
    refine ⟨j, ?_⟩
    rw [← Subtype.mk.inj hj]
    have hsnd_edge : ∀ {a b : W} (w : R.Walk a b), ¬ w.Nil → s(a, w.snd) ∈ w.edges := by
      intro a b w hnw; cases w with
      | nil => exact (hnw Walk.Nil.nil).elim
      | cons _ _ => simp [Walk.snd]
    exact hsnd_edge (S₀.path i j) (hnn j)
  intro hrem
  obtain ⟨hadj, hnotE⟩ := deleteEdges_adj.mp hrem
  rcases w with i | j
  · obtain ⟨j, hj⟩ := hinl S i y hadj
    exact hnotE ⟨i, j, hj⟩
  · obtain ⟨i, hi⟩ := hinl S.rev j y hadj
    change s(S.f (.inr j), y) ∈ (S.path i j).reverse.edges at hi
    rw [Walk.edges_reverse, List.mem_reverse] at hi
    exact hnotE ⟨i, j, hi⟩

private lemma K33Subdiv.internal_unique_rem_adj {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (S : K33Subdiv R)
    {i j : Fin 3} {k : ℕ} (hk0 : 0 < k) (hkL : k < (S.path i j).length) :
    ∃! y : W, S.remGraph.Adj ((S.path i j).getVert k) y := by
  let z := (S.path i j).getVert k
  let u₁ := (S.path i j).getVert (k - 1)
  let u₂ := (S.path i j).getVert (k + 1)
  have hu₁_adj : R.Adj z u₁ := by
    have h := (S.path i j).adj_getVert_succ (i := k - 1) (by omega)
    rw [Nat.sub_add_cancel hk0] at h; exact h.symm
  have hu₂_adj : R.Adj z u₂ := (S.path i j).adj_getVert_succ hkL
  have hu12_ne : u₁ ≠ u₂ := fun h ↦ by
    have := path_getVert_inj (S.isPath i j) (by omega) (by omega) h; omega
  have hmem_succ : ∀ {a b : W} (q : R.Walk a b) {m : ℕ}, m < q.length →
      s(q.getVert m, q.getVert (m + 1)) ∈ q.edges := by
    intro a b q; induction q with
    | nil => intro _ hm; simp at hm
    | cons _ _ ih =>
      intro m hm; cases m with
      | zero => simp
      | succ m' => exact List.mem_cons_of_mem _ (ih (Nat.lt_of_succ_lt_succ hm))
  have hu₁_E : s(z, u₁) ∈ S.edgeSetS := by
    refine ⟨i, j, ?_⟩
    rw [Sym2.eq_swap]
    have h := hmem_succ (S.path i j) (m := k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk0] at h
  have hu₂_E : s(z, u₂) ∈ S.edgeSetS := ⟨i, j, hmem_succ (S.path i j) hkL⟩
  have hrem_iff : ∀ y : W, S.remGraph.Adj z y ↔ y ∈ R.neighborSet z \ {u₁, u₂} := by
    intro y
    rw [K33Subdiv.remGraph, deleteEdges_adj]
    refine ⟨fun ⟨hzy, hnE⟩ ↦ ⟨hzy, ?_⟩, fun ⟨hzy, hny⟩ ↦ ⟨hzy, ?_⟩⟩
    · rintro (rfl | rfl) <;> [exact hnE hu₁_E; exact hnE hu₂_E]
    · rintro ⟨i', j', hmem'⟩
      rcases Prod.mk.inj (S.internal_not_other_path hk0 hkL
        ((S.path i' j').fst_mem_support_of_mem_edges hmem')) with ⟨rfl, rfl⟩
      rcases mem_edges_of_path_adj_internal (S.isPath _ _) hk0 hkL hmem' with rfl | rfl
      · exact hny (Or.inl rfl)
      · exact hny (Or.inr rfl)
  have hpair_sub : ({u₁, u₂} : Set W) ⊆ R.neighborSet z := by
    rintro w (rfl | rfl) <;> assumption
  have hdiff_card : (R.neighborSet z \ {u₁, u₂}).ncard = 1 := by
    have h := Set.ncard_sdiff_add_ncard_of_subset hpair_sub (Set.toFinite _)
    rw [Set.ncard_pair hu12_ne, hreg z] at h; omega
  obtain ⟨y₀, hy₀⟩ := Set.ncard_eq_one.mp hdiff_card
  exact ⟨y₀, (hrem_iff y₀).mpr (hy₀ ▸ Set.mem_singleton y₀),
    fun y hy ↦ Set.mem_singleton_iff.mp (hy₀ ▸ (hrem_iff y).mp hy)⟩

private lemma K33Subdiv.rem_path_avoid_vertSetS {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (S : K33Subdiv R)
    {x y : W} {q : S.remGraph.Walk x y} (hq : q.IsPath)
    {z : W} (hz : z ∈ q.support) (hzS : z ∈ S.vertSetS) :
    z = x ∨ z = y := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hz
  have hr_le : r ≤ q.length := by have := q.length_support; omega
  have hzr : q.getVert r = z := (q.getVert_eq_support_getElem hr_le).trans hget
  have hr0 : 0 < r := by
    by_contra h0; have : r = 0 := by omega
    subst this; exact hnot.1 (hzr.symm.trans q.getVert_zero)
  have hrL : r < q.length := by
    by_contra hL; have : r = q.length := by omega
    subst this; exact hnot.2 (hzr.symm.trans q.getVert_length)
  have ha₁ : S.remGraph.Adj z (q.getVert (r - 1)) := by
    have h := q.adj_getVert_succ (i := r - 1) (by omega)
    rw [Nat.sub_add_cancel hr0, hzr] at h; exact h.symm
  have ha₂ : S.remGraph.Adj z (q.getVert (r + 1)) := hzr ▸ q.adj_getVert_succ hrL
  have hne12 : q.getVert (r - 1) ≠ q.getVert (r + 1) := fun h ↦ by
    have := path_getVert_inj hq (by omega) (by omega) h; omega
  obtain ⟨i, j, hzs⟩ := hzS
  obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hzs
  have hk_le : k ≤ (S.path i j).length := by have := (S.path i j).length_support; omega
  have hzk : (S.path i j).getVert k = z :=
    ((S.path i j).getVert_eq_support_getElem hk_le).trans hgk
  by_cases hk0 : k = 0
  · subst hk0
    exact S.branch_no_rem_adj hreg (.inl i) _ ((hzk.symm.trans (S.path i j).getVert_zero) ▸ ha₁)
  · by_cases hkL : k = (S.path i j).length
    · subst hkL
      exact S.branch_no_rem_adj hreg (.inr j) _ ((hzk.symm.trans (S.path i j).getVert_length) ▸ ha₁)
    · obtain ⟨_, _, huniq⟩ := S.internal_unique_rem_adj hreg (i := i) (j := j) (k := k)
        (by omega) (by omega)
      exact hne12 ((huniq _ (hzk ▸ ha₁)).trans (huniq _ (hzk ▸ ha₂)).symm)

private lemma K33Subdiv.iso_of_all_length_one {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (hconn : R.Connected)
    (S : K33Subdiv R) (hlen1 : ∀ i j : Fin 3, (S.path i j).length = 1) :
    Nonempty (R ≃g K33) := by
  have hadj_ij : ∀ i j : Fin 3, R.Adj (S.f (.inl i)) (S.f (.inr j)) := fun i j ↦ by
    have h := (S.path i j).adj_getVert_succ (i := 0) (by rw [hlen1 i j]; omega)
    have h1 : (S.path i j).getVert 1 = S.f (.inr j) := by
      rw [← hlen1 i j]; exact (S.path i j).getVert_length
    rwa [Nat.zero_add, h1, Walk.getVert_zero] at h
  have hrem_bot : ∀ w : Fin 3 ⊕ Fin 3, ∀ y : W, R.Adj (S.f w) y → y ∈ Set.range S.f := by
    intro w y hadj
    by_contra hny
    apply S.branch_no_rem_adj hreg w y (deleteEdges_adj.mpr ⟨hadj, ?_⟩)
    rintro ⟨i, j, he⟩
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp ((S.path i j).snd_mem_support_of_mem_edges he)
    have hk_le : k ≤ 1 := by have := (S.path i j).length_support; rw [hlen1 i j] at this; omega
    have hyk := ((S.path i j).getVert_eq_support_getElem (hlen1 i j ▸ hk_le)).trans hgk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hny ⟨.inl i, (S.path i j).getVert_zero.symm.trans hyk⟩
    · have hy_end : (S.path i j).getVert 1 = S.f (.inr j) := by
        rw [← hlen1 i j]; exact (S.path i j).getVert_length
      exact hny ⟨.inr j, hy_end.symm.trans hyk⟩
  have hsurj : Function.Surjective S.f := by
    intro z
    obtain ⟨p⟩ := hconn.preconnected (S.f (.inl 0)) z
    have hwalk : ∀ {a b : W}, R.Walk a b → a ∈ Set.range S.f → b ∈ Set.range S.f := by
      intro a b q; induction q with
      | nil => exact id
      | @cons u v _ huv _ ih => rintro ⟨w, rfl⟩; exact ih (hrem_bot w v huv)
    exact hwalk p ⟨.inl 0, rfl⟩
  let eqv : Fin 3 ⊕ Fin 3 ≃ W := Equiv.ofBijective S.f ⟨S.hf, hsurj⟩
  let isoKR : K33 ≃g R :=
    { toEquiv := eqv
      map_rel_iff' := fun {w₁ w₂} ↦ ⟨fun hadjR ↦ ?_, fun hadjK ↦ ?_⟩ }
  · exact ⟨isoKR.symm⟩
  · by_contra hnK
    refine S.branch_no_rem_adj hreg w₁ (S.f w₂) (deleteEdges_adj.mpr ⟨hadjR, ?_⟩)
    rintro ⟨i, j, he⟩
    have hw1 : ∀ {a b : W} (q : R.Walk a b), q.length = 1 → q.edges = [s(a, b)] := by
      intro a b q hq; cases q with
      | nil => simp at hq
      | cons _ rest => cases rest with | nil => rfl | cons _ _ => simp at hq
    have hedge_eq : (S.path i j).edges = [s(S.f (.inl i), S.f (.inr j))] :=
      hw1 (S.path i j) (hlen1 i j)
    rw [hedge_eq, List.mem_singleton] at he
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [S.hf h1, S.hf h2] at hnK; exact hnK (k33_adj_inl_inr i j)
    · rw [S.hf h1, S.hf h2] at hnK; exact hnK (k33_adj_inl_inr i j).symm
  · rcases w₁ with i | j <;> rcases w₂ with i' | j'
    · simp [K33] at hadjK
    · exact hadj_ij i j'
    · exact (hadj_ij i' j).symm
    · simp [K33] at hadjK

private lemma K33Subdiv.exists_fourCycle_one_two {W : Type*} {R : SimpleGraph W}
    (S : K33Subdiv R) :
    ∃ c : R.Walk (S.f (.inl 1)) (S.f (.inl 1)), c.IsCycle ∧
      ∀ z ∈ c.support,
        z ∈ (S.path 1 1).support ∨ z ∈ (S.path 2 1).support ∨
          z ∈ (S.path 2 2).support ∨ z ∈ (S.path 1 2).support := by
  let qA := (S.path 1 1).append (S.path 2 1).reverse
  let qB := (S.path 1 2).append (S.path 2 2).reverse
  have hqA : qA.IsPath := by
    refine isPath_append_of_inter (S.isPath 1 1) (S.isPath 2 1).reverse fun z h1 h2 ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at h2
    obtain ⟨e1 | e1, e2 | e2⟩ := S.disj 1 1 2 1 (by decide) z h1 h2
    · exact absurd (Sum.inl.inj (S.hf (e1.symm.trans e2))) (by decide)
    · exact (Sum.inl_ne_inr (S.hf (e1.symm.trans e2))).elim
    · exact e1
    · exact e1
  have hqB : qB.IsPath := by
    refine isPath_append_of_inter (S.isPath 1 2) (S.isPath 2 2).reverse fun z h1 h2 ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at h2
    obtain ⟨e1 | e1, e2 | e2⟩ := S.disj 1 2 2 2 (by decide) z h1 h2
    · exact absurd (Sum.inl.inj (S.hf (e1.symm.trans e2))) (by decide)
    · exact (Sum.inl_ne_inr (S.hf (e1.symm.trans e2))).elim
    · exact e1
    · exact e1
  have h12_ne : S.f (.inl 1) ≠ S.f (.inl 2) := S.hf.ne (by decide)
  have hlen3 : 3 ≤ qA.length + qB.length := by
    simp only [qA, qB, Walk.length_append, Walk.length_reverse]
    have := S.length_pos 1 1; have := S.length_pos 2 1
    have := S.length_pos 1 2; have := S.length_pos 2 2
    omega
  refine ⟨qA.append qB.reverse,
    isCycle_append_reverse_of_disjoint_paths hqA hqB h12_ne hlen3 fun z hzA hzB ↦ ?_,
    fun z hz ↦ ?_⟩
  · have hA : z ∈ (S.path 1 1).support ∨ z ∈ (S.path 2 1).support := by
      rcases walk_mem_support_append_iff.mp hzA with h | h
      · exact Or.inl h
      · rw [Walk.support_reverse, List.mem_reverse] at h; exact Or.inr h
    have hB : z ∈ (S.path 1 2).support ∨ z ∈ (S.path 2 2).support := by
      rcases walk_mem_support_append_iff.mp hzB with h | h
      · exact Or.inl h
      · rw [Walk.support_reverse, List.mem_reverse] at h; exact Or.inr h
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · obtain ⟨e1 | rfl, e2 | e2⟩ := S.disj 1 1 1 2 (by decide) z hA hB
      · exact Or.inl e1
      · exact Or.inl e1
      · exact (Sum.inr_ne_inl (S.hf e2)).elim
      · exact absurd (Sum.inr.inj (S.hf e2)) (by decide)
    · exfalso
      obtain ⟨rfl | rfl, h | h⟩ := S.disj 1 1 2 2 (by decide) z hA hB <;>
        (have h' := S.hf h; revert h'; decide)
    · exfalso
      obtain ⟨rfl | rfl, h | h⟩ := S.disj 2 1 1 2 (by decide) z hA hB <;>
        (have h' := S.hf h; revert h'; decide)
    · obtain ⟨e1 | rfl, e2 | e2⟩ := S.disj 2 1 2 2 (by decide) z hA hB
      · exact Or.inr e1
      · exact Or.inr e1
      · exact (Sum.inr_ne_inl (S.hf e2)).elim
      · exact absurd (Sum.inr.inj (S.hf e2)) (by decide)
  · rcases walk_mem_support_append_iff.mp hz with hA | hB
    · rcases walk_mem_support_append_iff.mp hA with h | h
      · exact Or.inl h
      · rw [Walk.support_reverse, List.mem_reverse] at h; exact Or.inr (Or.inl h)
    · rw [Walk.support_reverse, List.mem_reverse] at hB
      rcases walk_mem_support_append_iff.mp hB with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · rw [Walk.support_reverse, List.mem_reverse] at h; exact Or.inr (Or.inr (Or.inl h))

private lemma not_isAcyclic_component_of_cycle {W : Type*} {R : SimpleGraph W}
    {F : Set (Sym2 W)} {x : W} {c : R.Walk x x} (hc : c.IsCycle)
    (havoidF : ∀ e ∈ c.edges, e ∉ F) :
    ¬ ((R.deleteEdges F).connectedComponentMk x).toSimpleGraph.IsAcyclic := by
  intro hacyc
  let H := R.deleteEdges F
  let C := H.connectedComponentMk x
  have hlift : ∀ {a b : W} (p : R.Walk a b), (∀ e ∈ p.edges, e ∉ F) →
      (ha : a ∈ C) → ∃ hb : b ∈ C, ∃ q : C.toSimpleGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩,
        q.support.map Subtype.val = p.support ∧ q.edges.map (Sym2.map Subtype.val) = p.edges := by
    intro a b p; induction p with
    | nil => exact fun _ ha ↦ ⟨ha, .nil, rfl, rfl⟩
    | @cons u v _ huv _ ih =>
      intro hpF hu
      have hadjH : H.Adj u v := deleteEdges_adj.mpr ⟨huv, hpF _ List.mem_cons_self⟩
      have hv : v ∈ C := (C.mem_supp_iff v).mpr
        ((ConnectedComponent.eq.mpr hadjH.symm.reachable).trans ((C.mem_supp_iff u).mp hu))
      obtain ⟨hz, q, hqs, hqe⟩ := ih (fun e he ↦ hpF e (List.mem_cons_of_mem _ he)) hv
      exact ⟨hz, .cons ((C.toSimpleGraph_adj hu hv).mpr hadjH) q, by simp [hqs], by simp [hqe]⟩
  obtain ⟨_, q, hqs, hqe⟩ := hlift c havoidF ((C.mem_supp_iff x).mpr rfl)
  refine hacyc q
    { edges_nodup := (hqe ▸ hc.edges_nodup).of_map _
      ne_nil := by
        cases q with
        | nil =>
          have hl := c.length_support
          rw [← hqs, List.length_map, Walk.support_nil, List.length_singleton] at hl
          cases c with
          | nil => exact False.elim (hc.ne_nil rfl)
          | cons _ _ => simp at hl
        | cons _ _ => rintro ⟨⟩
      support_nodup := by
        have hnd := hc.support_nodup
        rw [← hqs, ← List.map_tail] at hnd
        exact hnd.of_map _ }

private def K33Subdiv.BridgeMeets {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (K : S.remGraph.ConnectedComponent) (i j : Fin 3) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < (S.path i j).length ∧ (S.path i j).getVert k ∈ K.supp

private lemma K33Subdiv.mem_TK_iff_internal {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (S : K33Subdiv R)
    {K : S.remGraph.ConnectedComponent} (hedge : ∃ a b : W, a ∈ K ∧ S.remGraph.Adj a b)
    {z : W} (hzK : z ∈ K.supp) (hzS : z ∈ S.vertSetS) :
    ∃ i j : Fin 3, ∃ k : ℕ, 0 < k ∧ k < (S.path i j).length ∧ (S.path i j).getVert k = z := by
  have hnot_br : ∀ w, z ≠ S.f w := by
    rintro w rfl
    obtain ⟨a₀, b₀, ha₀K, hab₀⟩ := hedge
    have hiso := S.branch_no_rem_adj hreg w
    obtain ⟨p⟩ := ConnectedComponent.exact
      (((K.mem_supp_iff _).mp hzK).trans ((K.mem_supp_iff a₀).mp ha₀K).symm)
    cases p with
    | nil => exact hiso b₀ hab₀
    | cons hadj _ => exact hiso _ hadj
  obtain ⟨i, j, hzs⟩ := hzS
  obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hzs
  have hk_le : k ≤ (S.path i j).length := by have := (S.path i j).length_support; omega
  have hzk : (S.path i j).getVert k = z :=
    ((S.path i j).getVert_eq_support_getElem hk_le).trans hgk
  have hk0 : 0 < k := by
    by_contra h0; have : k = 0 := by omega
    subst this; exact hnot_br (.inl i) (hzk.symm.trans (S.path i j).getVert_zero)
  have hkL : k < (S.path i j).length := by
    by_contra hL; have : k = (S.path i j).length := by omega
    subst this; exact hnot_br (.inr j) (hzk.symm.trans (S.path i j).getVert_length)
  exact ⟨i, j, k, hk0, hkL, hzk⟩

private lemma K33Subdiv.exists_lifted_bridge_path {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (S : K33Subdiv R)
    {K : S.remGraph.ConnectedComponent} {t₁ t₂ : W}
    (ht₁K : t₁ ∈ K.supp) (ht₂K : t₂ ∈ K.supp) :
    ∃ Q : R.Walk t₁ t₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ K.supp) ∧
      (∀ i j z, z ∈ Q.support → z ∈ (S.path i j).support → z = t₁ ∨ z = t₂) ∧
      ∀ e ∈ Q.edges, e ∉ S.edgeSetS := by
  classical
  obtain ⟨w⟩ := ConnectedComponent.exact
    (((K.mem_supp_iff t₁).mp ht₁K).trans ((K.mem_supp_iff t₂).mp ht₂K).symm)
  let q : S.remGraph.Walk t₁ t₂ := w.toPath.val
  have hq : q.IsPath := w.toPath.property
  let hom : S.remGraph →g R := ⟨id, fun h ↦ (deleteEdges_adj.mp h).1⟩
  have hno_edge : ∀ {a b : W} (p : S.remGraph.Walk a b) (e : Sym2 W),
      e ∈ (p.map hom).edges → e ∉ S.edgeSetS := by
    intro a b p; induction p with
    | nil => intro _ h; simp at h
    | @cons x y _ hxy _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact (deleteEdges_adj.mp hxy).2
      · exact ih e htl
  have hsupp : (q.map hom).support = q.support := by simp [Walk.support_map, hom]
  refine ⟨q.map hom, by rw [Walk.isPath_def, hsupp]; exact hq.support_nodup,
    fun z hz ↦ ?_, fun i j z hz hzP ↦ ?_, hno_edge q⟩
  · rw [hsupp] at hz
    exact (K.mem_supp_iff z).mpr
      ((ConnectedComponent.eq.mpr ⟨q.takeUntil z hz⟩).symm.trans ((K.mem_supp_iff t₁).mp ht₁K))
  · rw [hsupp] at hz
    exact S.rem_path_avoid_vertSetS hreg hq hz ⟨i, j, hzP⟩

private lemma K33Subdiv.bridge_edge_of_meets {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (S : K33Subdiv R)
    {K : S.remGraph.ConnectedComponent} {i j : Fin 3} (hm : S.BridgeMeets K i j) :
    ∃ a b : W, a ∈ K ∧ S.remGraph.Adj a b := by
  obtain ⟨k, hk0, hkL, hkK⟩ := hm
  obtain ⟨y, hy, _⟩ := S.internal_unique_rem_adj hreg hk0 hkL
  exact ⟨(S.path i j).getVert k, y, hkK, hy⟩

private def K33Subdiv.IsU0 {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (K : S.remGraph.ConnectedComponent) : Prop :=
  (∃ j₁ j₂, j₁ ≠ j₂ ∧ S.BridgeMeets K 0 j₁ ∧ S.BridgeMeets K 0 j₂) ∧
    ∀ i' j', S.BridgeMeets K i' j' → i' = 0

private def K33Subdiv.IsSingle0 {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (j : Fin 3) (K : S.remGraph.ConnectedComponent) : Prop :=
  S.BridgeMeets K 0 j ∧ ∀ i' j', S.BridgeMeets K i' j' → (i', j') = (0, j)

private def K33Subdiv.ReachIdx {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (j : Fin 3) : ℕ → ℕ → Prop
  | 0, k =>
    k = 0 ∨ ∃ K x, S.IsU0 K ∧ 0 < x ∧ x < (S.path 0 j).length ∧
      (S.path 0 j).getVert x ∈ K.supp ∧ k ≤ x
  | m + 1, k =>
    S.ReachIdx j m k ∨ ∃ K p q, S.IsSingle0 j K ∧
      0 < p ∧ p < (S.path 0 j).length ∧ 0 < q ∧ q < (S.path 0 j).length ∧
      (S.path 0 j).getVert p ∈ K.supp ∧ (S.path 0 j).getVert q ∈ K.supp ∧
      S.ReachIdx j m p ∧ k ≤ q

/-- **Theorem (Main Excluded-Minor Characterization)**: every finite cyclically `4`-connected
`3`-regular simple graph whose line graph is non-planar and excludes `k33PlusV` as a minor is
isomorphic to `completeBipartiteGraph (Fin 3) (Fin 3)`. -/
theorem nonempty_iso_k33_of_cubic_lineGraph_not_isMinor_k33PlusV
    {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (hcyc : R.IsCyclicallyFourConnected)
    (hnonplan : ¬ R.lineGraph.IsTopologicallyPlanar)
    (hfree : ¬ SimpleGraph.IsMinor SimpleGraph.k33PlusV R.lineGraph) :
    Nonempty (R ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  have h6 : 6 ≤ Nat.card W :=
    six_le_natCard_of_cubic_isCyclicallyFourConnected_not_planar_lineGraph hreg hcyc hnonplan
  have h3 : R.IsVertexConnected 3 :=
    isVertexConnected_three_of_cubic_isCyclicallyFourConnected hreg hcyc (by omega)
  have hconn : R.Connected := (isCyclicallyFourConnected_iff.mp hcyc).1
  obtain ⟨f₀, hf₀⟩ := (isTopologicalMinor_iff K33 R).mp
    (isTopologicalMinor_k33_of_cubic_isCyclicallyFourConnected_not_planar_lineGraph
      hreg hcyc hnonplan)
  obtain ⟨hf₀_inj, P₀, _, hP₀_path, hP₀_av, hP₀_disj⟩ :=
    (isTopologicalMinorModel_iff K33 R f₀).mp hf₀
  let S₀ : K33Subdiv R :=
    { f := f₀
      hf := hf₀_inj
      path := fun i j ↦ P₀ (k33_adj_inl_inr i j)
      isPath := fun i j ↦ hP₀_path (k33_adj_inl_inr i j)
      avoid := fun i j w hw ↦ hP₀_av (k33_adj_inl_inr i j) w hw
      disj := fun i₁ j₁ i₂ j₂ hne z hz₁ hz₂ ↦ hP₀_disj (k33_adj_inl_inr i₁ j₁)
        (k33_adj_inl_inr i₂ j₂) (fun hs ↦ hne (by
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
          · exact (Sum.inl_ne_inr h1).elim)) z hz₁ hz₂ }
  by_cases hall1 : ∀ i j : Fin 3, (S₀.path i j).length = 1
  · exact S₀.iso_of_all_length_one hreg hconn hall1
  exfalso
  push Not at hall1
  obtain ⟨i_init, j_init, hne1_init⟩ := hall1
  have hlen2_init : 2 ≤ (S₀.path i_init j_init).length := by
    have := S₀.length_pos i_init j_init; omega
  -- Step 1: No bridge of any `S : K33Subdiv R` can meet two vertex-disjoint edges (`V_8` case).
  have hno_cross : ∀ (S : K33Subdiv R) (K : S.remGraph.ConnectedComponent) i₁ j₁ i₂ j₂,
      S.BridgeMeets K i₁ j₁ → S.BridgeMeets K i₂ j₂ → i₁ = i₂ ∨ j₁ = j₂ := by
    intro S K i₁ j₁ i₂ j₂ ⟨a, ha0, haL, haK⟩ ⟨b, hb0, hbL, hbK⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hi12, hj12⟩ := hnot
    obtain ⟨Q, hQp, _, hQav, _⟩ := S.exists_lifted_bridge_path hreg haK hbK
    let σL := permFin3OfPair i₁ i₂
    let σR := permFin3OfPair j₁ j₂
    obtain ⟨hL0, hL1⟩ := permFin3OfPair_zero_one hi12
    obtain ⟨hR0, hR1⟩ := permFin3OfPair_zero_one hj12
    let S' := S.permute σL σR
    have hP00 := S.permute_path_props σL σR hL0 hR0
    have hP11 := S.permute_path_props σL σR hL1 hR1
    let Q' : R.Walk ((S'.path 0 0).getVert a) ((S'.path 1 1).getVert b) :=
      Q.copy (hP00.2.1 a).symm (hP11.2.1 b).symm
    refine hfree (isMinor_k33PlusV_lineGraph_v8Graph.trans
      (isMinor_lineGraph_of_isTopologicalMinor
        (S'.isTopologicalMinor_v8Graph (Q := Q') ha0 (hP00.1.symm ▸ haL) hb0 (hP11.1.symm ▸ hbL)
          ((Walk.isPath_copy _ _ _).mpr hQp) fun i j z hzQ hzS' ↦ ?_)))
    rw [Walk.support_copy] at hzQ
    rw [(S.permute_path_props σL σR (i := i) (j := j) rfl rfl).2.2.1] at hzS'
    rw [hP00.2.1 a, hP11.2.1 b]
    exact hQav (σL i) (σR j) z hzQ hzS'
  -- Step 2: Some bridge of `S₀` meets two distinct edges of `K_{3,3}` (by 3-connectivity `h3`).
  have hex_multi : ∃ (K : S₀.remGraph.ConnectedComponent) (i₁ j₁ i₂ j₂ : Fin 3),
      (i₁, j₁) ≠ (i₂, j₂) ∧ S₀.BridgeMeets K i₁ j₁ ∧ S₀.BridgeMeets K i₂ j₂ := by
    by_contra hnot_multi
    push Not at hnot_multi
    let s : Set W := {S₀.f (.inl i_init), S₀.f (.inr j_init)}
    have hs_lt : s.encard < 3 := by
      rw [← (Set.toFinite s).cast_ncard_eq]
      have hle : s.ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      exact_mod_cast Nat.lt_succ_of_le hle
    let z₀ := (S₀.path i_init j_init).getVert 1
    have hz₀_sc : z₀ ∈ sᶜ := by
      rintro (h | h) <;> exact S₀.internal_not_branch (by omega) (by omega) _ h
    let u_out := S₀.f (.inl (i_init + 1))
    have hi_succ_ne : i_init + 1 ≠ i_init := by fin_cases i_init <;> decide
    have hu_sc : u_out ∈ sᶜ := by
      rintro (h | h)
      · exact hi_succ_ne (Sum.inl.inj (S₀.hf h))
      · exact Sum.inl_ne_inr (S₀.hf h)
    let X : Set W := {w |
      (∃ k, 0 < k ∧ k < (S₀.path i_init j_init).length ∧ (S₀.path i_init j_init).getVert k = w) ∨
        ∃ K : S₀.remGraph.ConnectedComponent, S₀.BridgeMeets K i_init j_init ∧ w ∈ K.supp}
    have hz₀_X : z₀ ∈ X := Or.inl ⟨1, by omega, by omega, rfl⟩
    have hu_notX : u_out ∉ X := by
      rintro (⟨k, hk0, hkL, hku⟩ | ⟨K, hmK, huK⟩)
      · exact S₀.internal_not_branch hk0 hkL _ hku
      · obtain ⟨a₀, b₀, ha₀K, hab₀⟩ := S₀.bridge_edge_of_meets hreg hmK
        have hiso := S₀.branch_no_rem_adj hreg (.inl (i_init + 1))
        obtain ⟨p⟩ := ConnectedComponent.exact
          (((K.mem_supp_iff _).mp huK).trans ((K.mem_supp_iff a₀).mp ha₀K).symm)
        cases p with
        | nil => exact hiso b₀ hab₀
        | cons hadj _ => exact hiso _ hadj
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h3).2 hs_lt ⟨z₀, hz₀_sc⟩ ⟨u_out, hu_sc⟩
    have hstay : ∀ {a b : ↥sᶜ}, (R.induce sᶜ).Walk a b → a.val ∈ X → b.val ∈ X := by
      intro a b q; induction q with
      | nil => exact id
      | @cons x y _ hxy _ ih =>
        intro hxX; apply ih
        by_cases hE : s(x.val, y.val) ∈ S₀.edgeSetS
        · obtain ⟨i', j', he'⟩ := hE
          have hx_int : ∃ k, 0 < k ∧ k < (S₀.path i_init j_init).length ∧
              (S₀.path i_init j_init).getVert k = x.val := by
            rcases hxX with h | ⟨K, hmK, hxK⟩
            · exact h
            · obtain ⟨i'', j'', k'', hk0, hkL, hkx⟩ := S₀.mem_TK_iff_internal hreg
                (S₀.bridge_edge_of_meets hreg hmK) hxK
                ⟨i', j', (S₀.path i' j').fst_mem_support_of_mem_edges he'⟩
              have heq_ij : (i_init, j_init) = (i'', j'') := by
                by_contra hne_ij
                exact hnot_multi K i_init j_init i'' j'' hne_ij hmK ⟨k'', hk0, hkL, hkx ▸ hxK⟩
              obtain ⟨hi'', hj''⟩ := Prod.mk.inj heq_ij; subst hi''; subst hj''
              exact ⟨k'', hk0, hkL, hkx⟩
          obtain ⟨k, hk0, hkL, hkx⟩ := hx_int
          obtain ⟨hi', hj'⟩ := Prod.mk.inj (S₀.internal_not_other_path hk0 hkL
            (hkx ▸ (S₀.path i' j').fst_mem_support_of_mem_edges he'))
          rw [hi', hj'] at he'
          obtain ⟨m, hm, hgm⟩ := List.mem_iff_getElem.mp
            ((S₀.path i_init j_init).snd_mem_support_of_mem_edges he')
          have hm_le : m ≤ (S₀.path i_init j_init).length := by
            have := (S₀.path i_init j_init).length_support; omega
          have hym := ((S₀.path i_init j_init).getVert_eq_support_getElem hm_le).trans hgm
          have hm0 : 0 < m := by
            by_contra h0; have : m = 0 := by omega
            subst this; exact y.property (Or.inl (hym.symm.trans
                (S₀.path i_init j_init).getVert_zero))
          have hmL : m < (S₀.path i_init j_init).length := by
            by_contra hL; have : m = (S₀.path i_init j_init).length := by omega
            subst this; exact y.property (Or.inr (hym.symm.trans
                (S₀.path i_init j_init).getVert_length))
          exact Or.inl ⟨m, hm0, hmL, hym⟩
        · have hrem : S₀.remGraph.Adj x.val y.val := deleteEdges_adj.mpr ⟨hxy, hE⟩
          rcases hxX with ⟨k, hk0, hkL, hkx⟩ | ⟨K, hmK, hxK⟩
          · let K := S₀.remGraph.connectedComponentMk x.val
            exact Or.inr ⟨K, ⟨k, hk0, hkL, hkx ▸ (K.mem_supp_iff x.val).mpr rfl⟩,
              (K.mem_supp_iff y.val).mpr (ConnectedComponent.eq.mpr hrem.symm.reachable)⟩
          · exact Or.inr ⟨K, hmK, (K.mem_supp_iff y.val).mpr
              ((ConnectedComponent.eq.mpr hrem.symm.reachable).trans
                ((K.mem_supp_iff x.val).mp hxK))⟩
    exact hu_notX (hstay p hz₀_X)
  -- Step 3: Normalize to `S₁` possessing a `u_0`-bridge `K₀` meeting `(0, 0)` and `(0, 1)`.
  have hex_S₁ : ∃ (S₁ : K33Subdiv R) (K₀ : S₁.remGraph.ConnectedComponent),
      S₁.BridgeMeets K₀ 0 0 ∧ S₁.BridgeMeets K₀ 0 1 := by
    obtain ⟨K, i₁, j₁, i₂, j₂, hne12, ⟨k₁, hk1_0, hk1_L, hk1K⟩, ⟨k₂, hk2_0, hk2_L, hk2K⟩⟩ :=
      hex_multi
    have hreach₀ : S₀.remGraph.Reachable ((S₀.path i₁ j₁).getVert k₁)
        ((S₀.path i₂ j₂).getVert k₂) :=
      ConnectedComponent.exact
        (((K.mem_supp_iff _).mp hk1K).trans ((K.mem_supp_iff _).mp hk2K).symm)
    rcases hno_cross S₀ K i₁ j₁ i₂ j₂ ⟨k₁, hk1_0, hk1_L, hk1K⟩ ⟨k₂, hk2_0, hk2_L, hk2K⟩ with
      rfl | rfl
    · have hj12 : j₁ ≠ j₂ := fun h ↦ hne12 (Prod.ext rfl h)
      let σL := Equiv.swap 0 i₁
      let σR := permFin3OfPair j₁ j₂
      obtain ⟨hR0, hR1⟩ := permFin3OfPair_zero_one hj12
      let S₁ := S₀.permute σL σR
      have hsub : S₁.edgeSetS ⊆ S₀.edgeSetS := fun e ⟨i, j, he⟩ ↦ by
        rw [(S₀.permute_path_props σL σR (i := i) (j := j) rfl rfl).2.2.2] at he
        exact ⟨σL i, σR j, he⟩
      let hom : S₀.remGraph →g S₁.remGraph :=
        ⟨id, fun h ↦ deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h).1,
          fun he ↦ (deleteEdges_adj.mp h).2 (hsub he)⟩⟩
      have hreach₁ : S₁.remGraph.Reachable ((S₀.path i₁ j₁).getVert k₁)
          ((S₀.path i₁ j₂).getVert k₂) := Reachable.map hom hreach₀
      let K₀ := S₁.remGraph.connectedComponentMk ((S₀.path i₁ j₁).getVert k₁)
      have hP00 := S₀.permute_path_props σL σR (Equiv.swap_apply_left 0 i₁) hR0
      have hP01 := S₀.permute_path_props σL σR (Equiv.swap_apply_left 0 i₁) hR1
      exact ⟨S₁, K₀,
        ⟨k₁, hk1_0, hP00.1.symm ▸ hk1_L, (hP00.2.1 k₁).symm ▸ (K₀.mem_supp_iff _).mpr rfl⟩,
        ⟨k₂, hk2_0, hP01.1.symm ▸ hk2_L, (hP01.2.1 k₂).symm ▸ (K₀.mem_supp_iff _).mpr
          (ConnectedComponent.eq.mpr hreach₁.symm)⟩⟩
    · have hi12 : i₁ ≠ i₂ := fun h ↦ hne12 (Prod.ext h rfl)
      let σL := Equiv.swap 0 j₁
      let σR := permFin3OfPair i₁ i₂
      obtain ⟨hR0, hR1⟩ := permFin3OfPair_zero_one hi12
      let S₁ := S₀.rev.permute σL σR
      have hsub : S₁.edgeSetS ⊆ S₀.edgeSetS := by
        rintro e ⟨i, j, he⟩
        rw [(S₀.rev.permute_path_props σL σR (i := i) (j := j) rfl rfl).2.2.2] at he
        change e ∈ (S₀.path (σR j) (σL i)).reverse.edges at he
        rw [Walk.edges_reverse, List.mem_reverse] at he
        exact ⟨σR j, σL i, he⟩
      let hom : S₀.remGraph →g S₁.remGraph :=
        ⟨id, fun h ↦ deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h).1,
          fun he ↦ (deleteEdges_adj.mp h).2 (hsub he)⟩⟩
      have hreach₁ : S₁.remGraph.Reachable ((S₀.path i₁ j₁).getVert k₁)
          ((S₀.path i₂ j₁).getVert k₂) := Reachable.map hom hreach₀
      let K₀ := S₁.remGraph.connectedComponentMk ((S₀.path i₁ j₁).getVert k₁)
      obtain ⟨y₁, hy₁, _⟩ := S₀.internal_unique_rem_adj hreg hk1_0 hk1_L
      have hedge₁ : ∃ a b : W, a ∈ K₀ ∧ S₁.remGraph.Adj a b :=
        ⟨_, y₁, (K₀.mem_supp_iff _).mpr rfl, hom.map_rel hy₁⟩
      have hP00 := S₀.rev.permute_path_props σL σR (Equiv.swap_apply_left 0 j₁) hR0
      have hP01 := S₀.rev.permute_path_props σL σR (Equiv.swap_apply_left 0 j₁) hR1
      have hm1 : (S₀.path i₁ j₁).getVert k₁ ∈ (S₁.path 0 0).support := by
        rw [hP00.2.2.1]; change _ ∈ (S₀.path i₁ j₁).reverse.support
        rw [Walk.support_reverse, List.mem_reverse]; exact Walk.getVert_mem_support _ _
      have hm2 : (S₀.path i₂ j₁).getVert k₂ ∈ (S₁.path 0 1).support := by
        rw [hP01.2.2.1]; change _ ∈ (S₀.path i₂ j₁).reverse.support
        rw [Walk.support_reverse, List.mem_reverse]; exact Walk.getVert_mem_support _ _
      obtain ⟨ia, ja, ma, hma0, hmaL, hma_eq⟩ := S₁.mem_TK_iff_internal hreg hedge₁
        ((K₀.mem_supp_iff _).mpr rfl) ⟨0, 0, hm1⟩
      rcases Prod.mk.inj (S₁.internal_not_other_path hma0 hmaL (hma_eq ▸ hm1)) with ⟨rfl, rfl⟩
      obtain ⟨ib, jb, mb, hmb0, hmbL, hmb_eq⟩ := S₁.mem_TK_iff_internal hreg hedge₁
        ((K₀.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr hreach₁.symm)) ⟨0, 1, hm2⟩
      rcases Prod.mk.inj (S₁.internal_not_other_path hmb0 hmbL (hmb_eq ▸ hm2)) with ⟨rfl, rfl⟩
      exact ⟨S₁, K₀, ⟨ma, hma0, hmaL, hma_eq.symm ▸ (K₀.mem_supp_iff _).mpr rfl⟩,
        ⟨mb, hmb0, hmbL, hmb_eq.symm ▸ (K₀.mem_supp_iff _).mpr
          (ConnectedComponent.eq.mpr hreach₁.symm)⟩⟩
  obtain ⟨S₁, K₀, hm00, hm01⟩ := hex_S₁
  let IsU0 := S₁.IsU0
  let IsSingle0 := S₁.IsSingle0
  have hbridge_tri : ∀ (K : S₁.remGraph.ConnectedComponent) (j : Fin 3),
      S₁.BridgeMeets K 0 j →
        IsSingle0 j K ∨ IsU0 K ∨ ∃ i₁ : Fin 3, i₁ ≠ 0 ∧ S₁.BridgeMeets K i₁ j := by
    intro K j hmj
    by_cases hsingle : ∀ i' j', S₁.BridgeMeets K i' j' → (i', j') = (0, j)
    · exact Or.inl ⟨hmj, hsingle⟩
    · push Not at hsingle
      obtain ⟨i', j', hm', hne'⟩ := hsingle
      rcases hno_cross S₁ K 0 j i' j' hmj hm' with hi0 | hj_eq
      · subst hi0
        have hj' : j ≠ j' := fun h ↦ hne' (Prod.ext rfl h.symm)
        refine Or.inr (Or.inl ⟨⟨j, j', hj', hmj, hm'⟩, fun i₃ j₃ hm₃ ↦ ?_⟩)
        by_contra hi3
        have h1 := (hno_cross S₁ K 0 j i₃ j₃ hmj hm₃).resolve_left (Ne.symm hi3)
        have h2 := (hno_cross S₁ K 0 j' i₃ j₃ hm' hm₃).resolve_left (Ne.symm hi3)
        exact hj' (h1.trans h2.symm)
      · subst hj_eq
        exact Or.inr (Or.inr ⟨i', fun h ↦ hne' (Prod.ext h rfl), hm'⟩)
  have hK₀_u0 : IsU0 K₀ := by
    rcases hbridge_tri K₀ 0 hm00 with ⟨_, hs⟩ | hu0 | ⟨i₁, hi₁, hm_i1⟩
    · exact absurd (Prod.mk.inj (hs 0 1 hm01)).2 (by decide)
    · exact hu0
    · rcases hno_cross S₁ K₀ 0 1 i₁ 0 hm01 hm_i1 with h | h
      · exact (hi₁ h.symm).elim
      · exact absurd h (by decide)
  -- Step 4: Inductive reachability `ReachIdx j m k` along `(0, j)` for `j : Fin 3`.
  let ReachIdx := S₁.ReachIdx
  have hReach_down : ∀ j m {k k'}, k' ≤ k → ReachIdx j m k → ReachIdx j m k' := by
    intro j m; induction m with
    | zero =>
      rintro k k' hle (rfl | ⟨K, x, h1, h2, h3, h4, hkx⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨K, x, h1, h2, h3, h4, hle.trans hkx⟩
    | succ m' ih =>
      rintro k k' hle (hr | ⟨K, p, q, h1, h2, h3, h4, h5, h6, h7, hp, hkq⟩)
      · exact Or.inl (ih hle hr)
      · exact Or.inr ⟨K, p, q, h1, h2, h3, h4, h5, h6, h7, hp, hle.trans hkq⟩
  have hReach_mono : ∀ j {m₁ m₂ k}, m₁ ≤ m₂ → ReachIdx j m₁ k → ReachIdx j m₂ k := by
    intro j m₁ m₂ k hle hr; induction hle with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  have hReach_lt : ∀ j m k, ReachIdx j m k → k < (S₁.path 0 j).length := by
    intro j m; induction m with
    | zero =>
      rintro k (rfl | ⟨_, x, _, _, hxL, _, hkx⟩)
      · exact S₁.length_pos 0 j
      · omega
    | succ m' ih =>
      rintro k (hr | ⟨_, _, q, _, _, _, _, hqL, _, _, _, hkq⟩)
      · exact ih k hr
      · omega
  have hfilt_ne : ∀ j : Fin 3, (P : ℕ → Prop) → [DecidablePred P] → P 0 →
      ((Finset.range (S₁.path 0 j).length).filter P).Nonempty := fun j P _ h0 ↦
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (S₁.length_pos 0 j), h0⟩⟩
  let aStep (j : Fin 3) (m : ℕ) : ℕ :=
    ((Finset.range (S₁.path 0 j).length).filter (fun k ↦ ReachIdx j m k)).max'
      (hfilt_ne j _ (hReach_mono j (Nat.zero_le m) (Or.inl rfl)))
  have haStep_iff : ∀ j m k, ReachIdx j m k ↔ k ≤ aStep j m := by
    intro j m k
    have hmem_max := Finset.max'_mem
      ((Finset.range (S₁.path 0 j).length).filter (fun k ↦ ReachIdx j m k))
      (hfilt_ne j _ (hReach_mono j (Nat.zero_le m) (Or.inl rfl)))
    have hr_max : ReachIdx j m (aStep j m) := (Finset.mem_filter.mp hmem_max).2
    exact ⟨fun hr ↦ Finset.le_max' _ k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hReach_lt j m k hr), hr⟩),
      fun hle ↦ hReach_down j m hle hr_max⟩
  let aStar (j : Fin 3) : ℕ :=
    ((Finset.range (S₁.path 0 j).length).filter (fun k ↦ ∃ m, ReachIdx j m k)).max'
      (hfilt_ne j _ ⟨0, Or.inl rfl⟩)
  have haStar_lt : ∀ j, aStar j < (S₁.path 0 j).length := fun j ↦
    Finset.mem_range.mp (Finset.mem_of_mem_filter _ (Finset.max'_mem _ _))
  have haStar_iff : ∀ j k, (∃ m, ReachIdx j m k) ↔ k ≤ aStar j := by
    intro j k
    have hmem_max := Finset.max'_mem
      ((Finset.range (S₁.path 0 j).length).filter (fun k ↦ ∃ m, ReachIdx j m k))
      (hfilt_ne j _ ⟨0, Or.inl rfl⟩)
    obtain ⟨m₀, hr₀⟩ := (Finset.mem_filter.mp hmem_max).2
    exact ⟨fun ⟨m, hr⟩ ↦ Finset.le_max' _ k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hReach_lt j m k hr), m, hr⟩),
      fun hle ↦ ⟨m₀, hReach_down j m₀ hle hr₀⟩⟩
  by_cases hinterlace : ∃ (j₀ : Fin 3) (K' : S₁.remGraph.ConnectedComponent) (i₁ : Fin 3) (y : ℕ),
      i₁ ≠ 0 ∧ S₁.BridgeMeets K' i₁ j₀ ∧ 0 < y ∧ y ≤ aStar j₀ ∧ (S₁.path 0 j₀).getVert y ∈ K'.supp
  · -- **Interlacing Star-Bridge Case**: unwind minimal `m` and invoke `k33PlusV_of_arch_chain`!
    obtain ⟨j₀, K', i₁, y, hi₁, ⟨c, hc0, hcL, hcK'⟩, hy0, hy_le, hyK'⟩ := hinterlace
    have hex_m : ∃ m, ReachIdx j₀ m y := (haStar_iff j₀ y).mpr hy_le
    obtain ⟨m, hm_y, hm_min⟩ : ∃ m, ReachIdx j₀ m y ∧ ∀ μ < m, ¬ ReachIdx j₀ μ y :=
      ⟨Nat.find hex_m, Nat.find_spec hex_m, fun μ hμ ↦ Nat.find_min hex_m hμ⟩
    have hK'_not_u0 : ¬ IsU0 K' := fun hu ↦ hi₁ (hu.2 i₁ j₀ ⟨c, hc0, hcL, hcK'⟩)
    have hK'_not_s0 : ¬ IsSingle0 j₀ K' :=
      fun hs ↦ hi₁ (Prod.mk.inj (hs.2 i₁ j₀ ⟨c, hc0, hcL, hcK'⟩)).1
    have hu0_not_s0 : ∀ K, IsU0 K → ¬ IsSingle0 j₀ K := by
      rintro K ⟨⟨ja, jb, hjab, hma, hmb⟩, _⟩ ⟨_, hs⟩
      exact hjab ((Prod.mk.inj (hs 0 ja hma)).2.trans (Prod.mk.inj (hs 0 jb hmb)).2.symm)
    have hunwind : ∀ (n : ℕ) {z : ℕ}, 0 < z → ReachIdx j₀ n z → (∀ μ < n, ¬ ReachIdx j₀ μ z) →
        ∃ (Ku : S₁.remGraph.ConnectedComponent) (x : ℕ)
          (Ks : Fin n → S₁.remGraph.ConnectedComponent) (pIdx qIdx : Fin n → ℕ),
          IsU0 Ku ∧ 0 < x ∧ x < (S₁.path 0 j₀).length ∧ (S₁.path 0 j₀).getVert x ∈ Ku.supp ∧
            x ≤ aStep j₀ 0 ∧
            (∀ r : Fin n, IsSingle0 j₀ (Ks r) ∧
              0 < pIdx r ∧ pIdx r < (S₁.path 0 j₀).length ∧
              0 < qIdx r ∧ qIdx r < (S₁.path 0 j₀).length ∧
              (S₁.path 0 j₀).getVert (pIdx r) ∈ (Ks r).supp ∧
              (S₁.path 0 j₀).getVert (qIdx r) ∈ (Ks r).supp ∧
              pIdx r ≤ aStep j₀ r.val ∧ qIdx r ≤ aStep j₀ (r.val + 1) ∧
              (0 < r.val → aStep j₀ (r.val - 1) < pIdx r) ∧
              (∀ hr' : r.val + 1 < n, pIdx ⟨r.val + 1, hr'⟩ ≤ qIdx r)) ∧
            (n = 0 → z ≤ x) ∧
            (∀ hn : 0 < n, pIdx ⟨0, hn⟩ ≤ x ∧
              aStep j₀ (n - 1) < z ∧ z ≤ qIdx ⟨n - 1, by omega⟩) := by
      intro n; induction n with
      | zero =>
        intro z hz0 hrz _
        rcases hrz with rfl | ⟨Ku, x, hu0, hx0, hxL, hxK, hzx⟩
        · omega
        · have hx_le : x ≤ aStep j₀ 0 :=
            (haStep_iff j₀ 0 x).mp (Or.inr ⟨Ku, x, hu0, hx0, hxL, hxK, le_rfl⟩)
          exact ⟨Ku, x, Fin.elim0, Fin.elim0, Fin.elim0, hu0, hx0, hxL, hxK, hx_le,
            fun r ↦ r.elim0, fun _ ↦ hzx, fun h ↦ by omega⟩
      | succ n' ih =>
        intro z _hz0 hrz hmin_z
        have hnot_prev : ¬ ReachIdx j₀ n' z := hmin_z n' (Nat.lt_succ_self n')
        have ha_lt_z : aStep j₀ n' < z := by
          by_contra hle; exact hnot_prev ((haStep_iff j₀ n' z).mpr (by omega))
        rcases hrz with hprev | ⟨K_top, p_top, q_top, hs_top, hp0, hpL, hq0, hqL,
            hpK, hqK, hr_p, hzq⟩
        · exact (hnot_prev hprev).elim
        · have hp_min : ∀ μ < n', ¬ ReachIdx j₀ μ p_top := fun μ hμ hrμ ↦
            hmin_z (μ + 1) (Nat.succ_lt_succ hμ)
              (Or.inr ⟨K_top, p_top, q_top, hs_top, hp0, hpL, hq0, hqL, hpK, hqK, hrμ, hzq⟩)
          obtain ⟨Ku, x, Ks₀, p₀, q₀, hu0, hx0, hxL, hxK, hx_le, hr₀, hz0_case, hzn_case⟩ :=
            ih hp0 hr_p hp_min
          let Ks : Fin (n' + 1) → S₁.remGraph.ConnectedComponent :=
            fun r ↦ if h : r.val < n' then Ks₀ ⟨r.val, h⟩ else K_top
          let pIdx : Fin (n' + 1) → ℕ := fun r ↦ if h : r.val < n' then p₀ ⟨r.val, h⟩ else p_top
          let qIdx : Fin (n' + 1) → ℕ := fun r ↦ if h : r.val < n' then q₀ ⟨r.val, h⟩ else q_top
          have hp_le : p_top ≤ aStep j₀ n' := (haStep_iff j₀ n' p_top).mp hr_p
          have hq_le : q_top ≤ aStep j₀ (n' + 1) := (haStep_iff j₀ (n' + 1) q_top).mp
            (Or.inr ⟨K_top, p_top, q_top, hs_top, hp0, hpL, hq0, hqL, hpK, hqK, hr_p, le_rfl⟩)
          have hp0_x : pIdx ⟨0, Nat.succ_pos n'⟩ ≤ x := by
            by_cases hn0 : 0 < n'
            · simp only [pIdx, hn0, ↓reduceDIte]; exact (hzn_case hn0).1
            · have hn_eq : n' = 0 := by omega
              subst hn_eq; simp only [pIdx, Nat.lt_irrefl, ↓reduceDIte]; exact hz0_case rfl
          refine ⟨Ku, x, Ks, pIdx, qIdx, hu0, hx0, hxL, hxK, hx_le, fun r ↦ ?_,
            fun h ↦ by omega, fun _ ↦ ⟨hp0_x, ha_lt_z, by simp [qIdx, hzq]⟩⟩
          by_cases hrlt : r.val < n'
          · obtain ⟨hs', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr₀ ⟨r.val, hrlt⟩
            simp only [Ks, pIdx, qIdx, hrlt, ↓reduceDIte]
            refine ⟨hs', h1, h2, h3, h4, h5, h6, h7, h8, h9, fun hr' ↦ ?_⟩
            by_cases hr1 : r.val + 1 < n'
            · simp only [hr1, ↓reduceDIte]; exact h10 hr1
            · simp only [hr1, ↓reduceDIte]
              have _hr_lt_n : (r : ℕ) < n' := hrlt
              have _hr_nlt : ¬ ((r : ℕ) + 1 < n') := hr1
              have hr_eq : (⟨r.val, hrlt⟩ : Fin n') = ⟨n' - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hr_eq]; exact (hzn_case (by omega)).2.2
          · have hreq : r.val = n' := by omega
            simp only [Ks, pIdx, qIdx, hreq, Nat.lt_irrefl, ↓reduceDIte]
            exact ⟨hs_top, hp0, hpL, hq0, hqL, hpK, hqK, hp_le, hq_le,
              fun hn0 ↦ (hzn_case hn0).2.1, fun hr' ↦ hr'.elim⟩
    obtain ⟨Ku, x, Ks, pIdx, qIdx, hu0, hx0, hxL, hxKu, _, hr_spec, hm0_yx, hmn_y⟩ :=
      hunwind m hy0 hm_y hm_min
    obtain ⟨j₁, hj₁, b, hb0, hbL, hbKu⟩ :
        ∃ j₁ : Fin 3, j₁ ≠ j₀ ∧ ∃ b, 0 < b ∧ b < (S₁.path 0 j₁).length ∧
          (S₁.path 0 j₁).getVert b ∈ Ku.supp := by
      obtain ⟨⟨ja, jb, hjab, hma, hmb⟩, _⟩ := hu0
      exact if hja : ja = j₀ then ⟨jb, fun h ↦ hjab (hja.trans h.symm), hmb⟩ else ⟨ja, hja, hma⟩
    have haStep_mono : ∀ {μ₁ μ₂}, μ₁ ≤ μ₂ → aStep j₀ μ₁ ≤ aStep j₀ μ₂ := fun hle ↦
      (haStep_iff j₀ _ _).mp (hReach_mono j₀ hle ((haStep_iff j₀ _ _).mpr le_rfl))
    have hKu_ne_K' : Ku ≠ K' := fun h ↦ hK'_not_u0 (h ▸ hu0)
    have hKs_ne_Ku : ∀ r, Ks r ≠ Ku := fun r h ↦ hu0_not_s0 Ku hu0 (h ▸ (hr_spec r).1)
    have hKs_ne_K' : ∀ r, Ks r ≠ K' := fun r h ↦ hK'_not_s0 (h ▸ (hr_spec r).1)
    have hKs_inj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → Ks r₁ ≠ Ks r₂ := by
      suffices hlt : ∀ r₁ r₂ : Fin m, r₁.val < r₂.val → Ks r₁ ≠ Ks r₂ by
        intro r₁ r₂ hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact hlt r₁ r₂ h
        · exact (hlt r₂ r₁ h).symm
      intro r₁ r₂ hr12 heq
      obtain ⟨hs1, hp1_0, hp1_L, _, _, hp1K, _, hp1_le, _, _, _⟩ := hr_spec r₁
      obtain ⟨_, _, _, hq2_0, hq2_L, _, hq2K, _, _, _, hnext2⟩ := hr_spec r₂
      have hq2_in1 : (S₁.path 0 j₀).getVert (qIdx r₂) ∈ (Ks r₁).supp := heq ▸ hq2K
      have hr_q2 : ReachIdx j₀ (r₁.val + 1) (qIdx r₂) :=
        Or.inr ⟨Ks r₁, pIdx r₁, qIdx r₂, hs1, hp1_0, hp1_L, hq2_0, hq2_L, hp1K, hq2_in1,
          (haStep_iff j₀ r₁.val _).mpr hp1_le, le_rfl⟩
      have hq2_le : qIdx r₂ ≤ aStep j₀ r₂.val :=
        ((haStep_iff j₀ (r₁.val + 1) _).mp hr_q2).trans (haStep_mono (Nat.succ_le_of_lt hr12))
      by_cases hr2_last : r₂.val + 1 < m
      · have hp_next_gt : aStep j₀ r₂.val < pIdx ⟨r₂.val + 1, hr2_last⟩ := by
          simpa only [Nat.add_sub_cancel] using
            (hr_spec ⟨r₂.val + 1, hr2_last⟩).2.2.2.2.2.2.2.2.2.1 (Nat.succ_pos _)
        have hp_next_le := hnext2 hr2_last
        omega
      · have _hr2_lt : (r₂ : ℕ) < m := r₂.isLt
        have _hr2_nlt : ¬ ((r₂ : ℕ) + 1 < m) := hr2_last
        obtain ⟨_, ha_lt_y, hy_le_q⟩ := hmn_y (by omega)
        have hr2_eq : r₂ = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hr2_eq] at hy_le_q
        have hstep_eq : aStep j₀ (m - 1) = aStep j₀ r₂.val := congrArg (aStep j₀) (by omega)
        omega
    have hidx_ne_of_comp_ne : ∀ {K₁ K₂ : S₁.remGraph.ConnectedComponent} {u₁ u₂ : ℕ},
        u₁ ≤ (S₁.path 0 j₀).length → u₂ ≤ (S₁.path 0 j₀).length →
        (S₁.path 0 j₀).getVert u₁ ∈ K₁.supp → (S₁.path 0 j₀).getVert u₂ ∈ K₂.supp →
        K₁ ≠ K₂ → u₁ ≠ u₂ := by
      rintro K₁ K₂ u₁ u₂ _ _ h1 h2 hne rfl
      exact hne (((K₁.mem_supp_iff _).mp h1).symm.trans ((K₂.mem_supp_iff _).mp h2))
    obtain ⟨Qu₀, hQu₀_p, hQu₀_K, hQu₀_av, _⟩ := S₁.exists_lifted_bridge_path hreg hxKu hbKu
    obtain ⟨Qv₀, hQv₀_p, hQv₀_K, hQv₀_av, _⟩ := S₁.exists_lifted_bridge_path hreg hyK' hcK'
    have hQa_ex : ∀ r : Fin m, ∃ Q : R.Walk ((S₁.path 0 j₀).getVert (pIdx r))
        ((S₁.path 0 j₀).getVert (qIdx r)),
        Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ (Ks r).supp) ∧
        ∀ i j z, z ∈ Q.support → z ∈ (S₁.path i j).support →
          z = (S₁.path 0 j₀).getVert (pIdx r) ∨ z = (S₁.path 0 j₀).getVert (qIdx r) := by
      intro r
      obtain ⟨_, _, _, _, _, hpK, hqK, _⟩ := hr_spec r
      obtain ⟨Q, hQp, hQK, hQav, _⟩ := S₁.exists_lifted_bridge_path hreg hpK hqK
      exact ⟨Q, hQp, hQK, hQav⟩
    let Qa₀ : ∀ r : Fin m, R.Walk ((S₁.path 0 j₀).getVert (pIdx r))
        ((S₁.path 0 j₀).getVert (qIdx r)) := fun r ↦ Classical.choose (hQa_ex r)
    have hQa₀_spec := fun r ↦ Classical.choose_spec (hQa_ex r)
    let σL := permFin3OfPair 0 i₁
    let σR := permFin3OfPair j₀ j₁
    obtain ⟨hL0, hL1⟩ := permFin3OfPair_zero_one (Ne.symm hi₁)
    obtain ⟨hR0, hR1⟩ := permFin3OfPair_zero_one (Ne.symm hj₁)
    let S₂ := S₁.permute σL σR
    have hP00 := S₁.permute_path_props σL σR hL0 hR0
    have hP01 := S₁.permute_path_props σL σR hL0 hR1
    have hP10 := S₁.permute_path_props σL σR hL1 hR0
    have hdisj_comp : ∀ {K₁ K₂ : S₁.remGraph.ConnectedComponent} {z : W},
        K₁ ≠ K₂ → z ∈ K₁.supp → z ∈ K₂.supp → False := by
      intro K₁ K₂ z hne h1 h2
      exact hne (((K₁.mem_supp_iff z).mp h1).symm.trans ((K₂.mem_supp_iff z).mp h2))
    let Qu₂ : R.Walk ((S₂.path 0 0).getVert x) ((S₂.path 0 1).getVert b) :=
      Qu₀.copy (hP00.2.1 x).symm (hP01.2.1 b).symm
    let Qv₂ : R.Walk ((S₂.path 0 0).getVert y) ((S₂.path 1 0).getVert c) :=
      Qv₀.copy (hP00.2.1 y).symm (hP10.2.1 c).symm
    let Qa₂ : ∀ r : Fin m, R.Walk ((S₂.path 0 0).getVert (pIdx r))
        ((S₂.path 0 0).getVert (qIdx r)) :=
      fun r ↦ (Qa₀ r).copy (hP00.2.1 (pIdx r)).symm (hP00.2.1 (qIdx r)).symm
    refine hfree (S₂.k33PlusV_of_arch_chain m
      hb0 (hP01.1.symm ▸ hbL) hc0 (hP10.1.symm ▸ hcL)
      hx0 (hP00.1.symm ▸ hxL) hy0 (hP00.1.symm ▸ hy_le.trans_lt (haStar_lt j₀))
      (Qu := Qu₂) ((Walk.isPath_copy _ _ _).mpr hQu₀_p)
      (Qv := Qv₂) ((Walk.isPath_copy _ _ _).mpr hQv₀_p)
      (fun i j z hz hS₂ ↦ by
        rw [Walk.support_copy] at hz
        rw [(S₁.permute_path_props σL σR (i := i) (j := j) rfl rfl).2.2.1] at hS₂
        rw [hP00.2.1 x, hP01.2.1 b]
        exact hQu₀_av (σL i) (σR j) z hz hS₂)
      (fun i j z hz hS₂ ↦ by
        rw [Walk.support_copy] at hz
        rw [(S₁.permute_path_props σL σR (i := i) (j := j) rfl rfl).2.2.1] at hS₂
        rw [hP00.2.1 y, hP10.2.1 c]
        exact hQv₀_av (σL i) (σR j) z hz hS₂)
      (fun z hzv hzu ↦ by
        rw [Walk.support_copy] at hzv hzu
        exact hdisj_comp hKu_ne_K'.symm (hQv₀_K z hzv) (hQu₀_K z hzu))
      pIdx qIdx ?_ Qa₂
      (fun r ↦ (Walk.isPath_copy _ _ _).mpr (hQa₀_spec r).1)
      (fun r i j z hz hS₂ ↦ by
        rw [Walk.support_copy] at hz
        rw [(S₁.permute_path_props σL σR (i := i) (j := j) rfl rfl).2.2.1] at hS₂
        rw [hP00.2.1 (pIdx r), hP00.2.1 (qIdx r)]
        exact (hQa₀_spec r).2.2 (σL i) (σR j) z hz hS₂)
      (fun r₁ r₂ hne z h1 h2 ↦ by
        rw [Walk.support_copy] at h1 h2
        exact hdisj_comp (hKs_inj r₁ r₂ hne) ((hQa₀_spec r₁).2.1 z h1) ((hQa₀_spec r₂).2.1 z h2))
      (fun r z h1 h2 ↦ by
        rw [Walk.support_copy] at h1 h2
        exact hdisj_comp (hKs_ne_Ku r) ((hQa₀_spec r).2.1 z h1) (hQu₀_K z h2))
      (fun r z h1 h2 ↦ by
        rw [Walk.support_copy] at h1 h2
        exact hdisj_comp (hKs_ne_K' r) ((hQa₀_spec r).2.1 z h1) (hQv₀_K z h2)))
    cases m with
    | zero =>
      have hyx_le := hm0_yx rfl
      have hyx_ne := hidx_ne_of_comp_ne (hy_le.trans_lt (haStar_lt j₀)).le hxL.le
        hyK' hxKu hKu_ne_K'.symm
      omega
    | succ m' =>
      have hz0_eq : (0 : Fin (m' + 1)) = ⟨0, Nat.succ_pos m'⟩ := Fin.ext (Nat.zero_mod _)
      obtain ⟨hp0_le_x, ha_lt_y, hy_le_qm⟩ := hmn_y (Nat.succ_pos m')
      change aStep j₀ m' < y at ha_lt_y
      change y ≤ qIdx ⟨m', Nat.lt_succ_self m'⟩ at hy_le_qm
      obtain ⟨_, hp0_pos, hp0_L, _, _, hp0_K, _⟩ := hr_spec ⟨0, Nat.succ_pos m'⟩
      have hp0_ne_x := hidx_ne_of_comp_ne hp0_L.le hxL.le hp0_K hxKu
        (hKs_ne_Ku ⟨0, Nat.succ_pos m'⟩)
      obtain ⟨_, _, _, _, hqm_L, _, hqm_K, _⟩ := hr_spec ⟨m', Nat.lt_succ_self m'⟩
      have hy_ne_qm := hidx_ne_of_comp_ne (hy_le.trans_lt (haStar_lt j₀)).le hqm_L.le
        hyK' hqm_K (hKs_ne_K' ⟨m', Nat.lt_succ_self m'⟩).symm
      have hx_le_a0 : x ≤ aStep j₀ 0 :=
        (haStep_iff j₀ 0 x).mp (Or.inr ⟨Ku, x, hu0, hx0, hxL, hxKu, le_rfl⟩)
      refine ⟨hz0_eq.symm ▸ hp0_pos,
        hz0_eq.symm ▸ lt_of_le_of_ne hp0_le_x hp0_ne_x,
        lt_of_le_of_ne hy_le_qm hy_ne_qm,
        hP00.1.symm ▸ hqm_L, fun r ↦ ?_,
        fun hm0 ↦ lt_of_le_of_lt hx_le_a0 (hm0 ▸ ha_lt_y),
        fun hpos ↦ ⟨?_, ?_⟩, fun r₁ r₂ hr12 ↦ ?_⟩
      · obtain ⟨_, _, hpA_L, _, _, hpA_K, _⟩ :=
          hr_spec ⟨r.val + 1, Nat.add_lt_add_right r.isLt 1⟩
        obtain ⟨_, _, _, _, hqB_L, _, hqB_K, _, _, _, hnextB⟩ :=
          hr_spec ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
        have hle := hnextB (Nat.add_lt_add_right r.isLt 1)
        have hne := hidx_ne_of_comp_ne hpA_L.le hqB_L.le hpA_K hqB_K
          (hKs_inj ⟨r.val + 1, Nat.add_lt_add_right r.isLt 1⟩ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
            (Fin.ne_of_val_ne (by dsimp; omega)))
        exact lt_of_le_of_ne hle hne
      · have hp1_gt : aStep j₀ 0 < pIdx ⟨1, Nat.succ_lt_succ hpos⟩ :=
          (hr_spec ⟨1, Nat.succ_lt_succ hpos⟩).2.2.2.2.2.2.2.2.2.1 Nat.zero_lt_one
        exact lt_of_le_of_lt hx_le_a0 hp1_gt
      · have hq_le := (hr_spec ⟨m' - 1, by omega⟩).2.2.2.2.2.2.2.2.1
        dsimp only at hq_le
        have heq_step : aStep j₀ (m' - 1 + 1) = aStep j₀ m' := congrArg (aStep j₀) (by omega)
        exact lt_of_le_of_lt (heq_step ▸ hq_le) ha_lt_y
      · have hq1_le := (hr_spec r₁).2.2.2.2.2.2.2.2.1
        have hp2_gt := (hr_spec r₂).2.2.2.2.2.2.2.2.2.1 (by omega)
        have hmon := haStep_mono (μ₁ := r₁.val + 1) (μ₂ := r₂.val - 1) (by omega)
        exact lt_of_le_of_lt (hq1_le.trans hmon) hp2_gt
  · -- **Non-Interlacing 3-Edge Cut Case**:
    push Not at hinterlace
    let uCut (j : Fin 3) : W := (S₁.path 0 j).getVert (aStar j)
    let vCut (j : Fin 3) : W := (S₁.path 0 j).getVert (aStar j + 1)
    let eCut (j : Fin 3) : Sym2 W := s(uCut j, vCut j)
    let F : Set (Sym2 W) := {eCut 0, eCut 1, eCut 2}
    have hF_sub : F ⊆ R.edgeSet := by
      rintro e (rfl | rfl | rfl) <;>
        exact R.mem_edgeSet.mpr ((S₁.path 0 _).adj_getVert_succ (haStar_lt _))
    have hF_lt : F.ncard < 4 := by
      have h1 : F.ncard ≤ ({eCut 1, eCut 2} : Set (Sym2 W)).ncard + 1 := Set.ncard_insert_le _ _
      have h2 : ({eCut 1, eCut 2} : Set (Sym2 W)).ncard ≤ ({eCut 2} : Set (Sym2 W)).ncard + 1 :=
        Set.ncard_insert_le _ _
      rw [Set.ncard_singleton] at h2; omega
    let X : Set W := {w |
      (∃ (j : Fin 3) (k : ℕ), k ≤ aStar j ∧ (S₁.path 0 j).getVert k = w) ∨
      (∃ K, IsU0 K ∧ w ∈ K.supp) ∨
      ∃ (j : Fin 3) (K : S₁.remGraph.ConnectedComponent) (p : ℕ),
        IsSingle0 j K ∧ 0 < p ∧ p ≤ aStar j ∧ (S₁.path 0 j).getVert p ∈ K.supp ∧ w ∈ K.supp}
    have hbr_not_X : ∀ w : Fin 3 ⊕ Fin 3, w ≠ .inl 0 → S₁.f w ∉ X := by
      rintro w hne (⟨j, k, hk_le, hfk⟩ | ⟨K, hu0, hfK⟩ | ⟨j, K, _, hs0, _, _, _, hfK⟩)
      · by_cases hk0 : k = 0
        · subst hk0; exact hne (S₁.hf (hfk.symm.trans (S₁.path 0 j).getVert_zero))
        · exact S₁.internal_not_branch (Nat.pos_of_ne_zero hk0)
            (hk_le.trans_lt (haStar_lt j)) w hfk
      · obtain ⟨⟨j_u, _, _, hm_u, _⟩, _⟩ := hu0
        obtain ⟨a₀, b₀, ha₀K, hab₀⟩ := S₁.bridge_edge_of_meets hreg hm_u
        obtain ⟨p⟩ := ConnectedComponent.exact
          (((K.mem_supp_iff _).mp hfK).trans ((K.mem_supp_iff a₀).mp ha₀K).symm)
        cases p with
        | nil => exact S₁.branch_no_rem_adj hreg w b₀ hab₀
        | cons hadj _ => exact S₁.branch_no_rem_adj hreg w _ hadj
      · obtain ⟨a₀, b₀, ha₀K, hab₀⟩ := S₁.bridge_edge_of_meets hreg hs0.1
        obtain ⟨p⟩ := ConnectedComponent.exact
          (((K.mem_supp_iff _).mp hfK).trans ((K.mem_supp_iff a₀).mp ha₀K).symm)
        cases p with
        | nil => exact S₁.branch_no_rem_adj hreg w b₀ hab₀
        | cons hadj _ => exact S₁.branch_no_rem_adj hreg w _ hadj
    have huCut_X : ∀ j, uCut j ∈ X := fun j ↦ Or.inl ⟨j, aStar j, le_rfl, rfl⟩
    have hvCut_notX : ∀ j, vCut j ∉ X := by
      intro j hvX
      have haL := haStar_lt j
      by_cases hlast : aStar j + 1 = (S₁.path 0 j).length
      · have hv_eq : vCut j = S₁.f (.inr j) := by
          dsimp only [vCut]; rw [hlast, Walk.getVert_length]
        exact hbr_not_X (.inr j) Sum.inr_ne_inl (hv_eq ▸ hvX)
      · have hv_lt : aStar j + 1 < (S₁.path 0 j).length := by omega
        rcases hvX with ⟨j', k, hk_le, heq⟩ | ⟨K, hu0, hvK⟩ | ⟨j', K, p, hs0, hp0, hp_le, hpK, hvK⟩
        · obtain ⟨_, hj'⟩ := Prod.mk.inj (S₁.internal_not_other_path (by omega) hv_lt
            (heq ▸ (S₁.path 0 j').getVert_mem_support k))
          rw [hj'] at heq hk_le
          have := path_getVert_inj (S₁.isPath 0 j) (hk_le.trans haL.le) hv_lt.le heq; omega
        · have hr : ReachIdx j 0 (aStar j + 1) :=
            Or.inr ⟨K, aStar j + 1, hu0, by omega, hv_lt, hvK, le_rfl⟩
          have := (haStar_iff j (aStar j + 1)).mp ⟨0, hr⟩; omega
        · have hj_eq : j' = j :=
            (Prod.mk.inj (hs0.2 0 j ⟨aStar j + 1, by omega, hv_lt, hvK⟩)).2.symm
          rw [hj_eq] at hs0 hp_le hpK
          obtain ⟨m, hrm⟩ := (haStar_iff j p).mpr hp_le
          have hr : ReachIdx j (m + 1) (aStar j + 1) :=
            Or.inr ⟨K, p, aStar j + 1, hs0, hp0, hp_le.trans_lt haL, by omega, hv_lt,
              hpK, hvK, hrm, le_rfl⟩
          have := (haStar_iff j (aStar j + 1)).mp ⟨m + 1, hr⟩; omega
    let H := R.deleteEdges F
    have hX_closed : ∀ {x y : W}, H.Adj x y → x ∈ X → y ∈ X := by
      intro x y hH hxX
      obtain ⟨hadj, hnF⟩ := deleteEdges_adj.mp hH
      by_cases hE : s(x, y) ∈ S₁.edgeSetS
      · obtain ⟨i', j', he'⟩ := hE
        have hx_vert : ∃ (j : Fin 3) (k : ℕ), k ≤ aStar j ∧ (S₁.path 0 j).getVert k = x := by
          rcases hxX with h | ⟨K, hu0, hxK⟩ | ⟨j, K, p, hs0, hp0, hp_le, hpK, hxK⟩
          · exact h
          · obtain ⟨⟨j_u, _, _, hm_u, _⟩, hu0_only⟩ := id hu0
            obtain ⟨ia, ja, ka, hka0, hkaL, hkax⟩ := S₁.mem_TK_iff_internal hreg
              (S₁.bridge_edge_of_meets hreg hm_u)
              hxK ⟨i', j', (S₁.path i' j').fst_mem_support_of_mem_edges he'⟩
            have hia : ia = 0 := hu0_only ia ja ⟨ka, hka0, hkaL, hkax ▸ hxK⟩
            rw [hia] at hkaL hkax
            exact ⟨ja, ka, (haStar_iff ja ka).mp
              ⟨0, Or.inr ⟨K, ka, hu0, hka0, hkaL, hkax ▸ hxK, le_rfl⟩⟩, hkax⟩
          · obtain ⟨ia, ja, ka, hka0, hkaL, hkax⟩ := S₁.mem_TK_iff_internal hreg
              (S₁.bridge_edge_of_meets hreg hs0.1)
              hxK ⟨i', j', (S₁.path i' j').fst_mem_support_of_mem_edges he'⟩
            obtain ⟨hia, hja⟩ := Prod.mk.inj (hs0.2 ia ja ⟨ka, hka0, hkaL, hkax ▸ hxK⟩)
            rw [hia, hja] at hkaL hkax
            obtain ⟨m, hrm⟩ := (haStar_iff j p).mpr hp_le
            exact ⟨j, ka, (haStar_iff j ka).mp
              ⟨m + 1, Or.inr ⟨K, p, ka, hs0, hp0, hp_le.trans_lt (haStar_lt j), hka0, hkaL,
                hpK, hkax ▸ hxK, hrm, le_rfl⟩⟩, hkax⟩
        obtain ⟨j, k, hk_le, rfl⟩ := hx_vert
        have heCut_mem : ∀ j₂ : Fin 3, eCut j₂ ∈ F := by intro j₂; fin_cases j₂ <;> simp [F]
        by_cases hk0 : k = 0
        · subst hk0
          have hx0 : (S₁.path 0 j).getVert 0 = S₁.f (.inl 0) := (S₁.path 0 j).getVert_zero
          rw [hx0] at he' hnF
          rcases S₁.avoid i' j' (.inl 0) ((S₁.path i' j').fst_mem_support_of_mem_edges he') with
            hi' | h
          · have hi'0 : i' = 0 := (Sum.inl.inj hi').symm
            rw [hi'0] at he'
            have hedge_start : ∀ {a b : W} (q : R.Walk a b), q.IsPath → s(a, y) ∈ q.edges →
                y = q.getVert 1 := by
              intro a b q hqp he; cases q with
              | nil => simp at he
              | @cons _ w _ h1 rest =>
                rcases List.mem_cons.mp he with hsym | htl
                · change s(a, y) = s(a, w) at hsym
                  rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h, _⟩
                  · simpa using h
                  · exact (h1.ne h).elim
                · exact ((List.nodup_cons.mp hqp.support_nodup).1
                    (rest.fst_mem_support_of_mem_edges htl)).elim
            have hy1 : y = (S₁.path 0 j').getVert 1 :=
              hedge_start (S₁.path 0 j') (S₁.isPath 0 j') he'
            by_cases ha0 : aStar j' = 0
            · exfalso; apply hnF
              have heq : s(S₁.f (.inl 0), y) = eCut j' := by
                dsimp only [eCut, uCut, vCut]
                rw [hy1, ha0, Walk.getVert_zero]
              rw [heq]; exact heCut_mem j'
            · exact Or.inl ⟨j', 1, by omega, hy1.symm⟩
          · exact (Sum.inl_ne_inr h).elim
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          have hk_lt : k < (S₁.path 0 j).length := hk_le.trans_lt (haStar_lt j)
          obtain ⟨hi', hj'⟩ := Prod.mk.inj (S₁.internal_not_other_path hk_pos hk_lt
            ((S₁.path i' j').fst_mem_support_of_mem_edges he'))
          rw [hi', hj'] at he'
          rcases mem_edges_of_path_adj_internal (S₁.isPath 0 j) hk_pos hk_lt he' with rfl | rfl
          · exact Or.inl ⟨j, k - 1, by omega, rfl⟩
          · by_cases hk_eq : k = aStar j
            · subst hk_eq; exact (hnF (heCut_mem j)).elim
            · exact Or.inl ⟨j, k + 1, by omega, rfl⟩
      · have hrem : S₁.remGraph.Adj x y := deleteEdges_adj.mpr ⟨hadj, hE⟩
        rcases hxX with ⟨j, k, hk_le, rfl⟩ | ⟨K, hu0, hxK⟩ | ⟨j, K, p, hs0, hp0, hp_le, hpK, hxK⟩
        · by_cases hk0 : k = 0
          · subst hk0
            exact (S₁.branch_no_rem_adj hreg (.inl 0) y
              ((S₁.path 0 j).getVert_zero ▸ hrem)).elim
          · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
            have hk_lt : k < (S₁.path 0 j).length := hk_le.trans_lt (haStar_lt j)
            let K := S₁.remGraph.connectedComponentMk ((S₁.path 0 j).getVert k)
            have hxK : (S₁.path 0 j).getVert k ∈ K.supp := (K.mem_supp_iff _).mpr rfl
            have hyK : y ∈ K.supp :=
              (K.mem_supp_iff y).mpr (ConnectedComponent.eq.mpr hrem.symm.reachable)
            rcases hbridge_tri K j ⟨k, hk_pos, hk_lt, hxK⟩ with hs0 | hu0 | ⟨i₁, hi₁, hm_i1⟩
            · exact Or.inr (Or.inr ⟨j, K, k, hs0, hk_pos, hk_le, hxK, hyK⟩)
            · exact Or.inr (Or.inl ⟨K, hu0, hyK⟩)
            · exact (hinterlace j K i₁ k hi₁ hm_i1 hk_pos hk_le hxK).elim
        · exact Or.inr (Or.inl ⟨K, hu0, (K.mem_supp_iff y).mpr
            ((ConnectedComponent.eq.mpr hrem.symm.reachable).trans ((K.mem_supp_iff x).mp hxK))⟩)
        · exact Or.inr (Or.inr ⟨j, K, p, hs0, hp0, hp_le, hpK, (K.mem_supp_iff y).mpr
            ((ConnectedComponent.eq.mpr hrem.symm.reachable).trans ((K.mem_supp_iff x).mp hxK))⟩)
    let C₁ := H.connectedComponentMk (S₁.f (.inl 0))
    let C₂ := H.connectedComponentMk (S₁.f (.inl 1))
    have hf0_X : S₁.f (.inl 0) ∈ X := Or.inl ⟨0, 0, Nat.zero_le _, (S₁.path 0 0).getVert_zero⟩
    have hf1_notX : S₁.f (.inl 1) ∉ X := hbr_not_X (.inl 1) (by decide)
    have hC12 : C₁ ≠ C₂ := by
      intro heq
      obtain ⟨p⟩ := ConnectedComponent.exact heq
      have hwalk : ∀ {a b : W}, H.Walk a b → a ∈ X → b ∈ X := by
        intro a b q; induction q with
        | nil => exact id
        | cons hxy _ ih => exact fun ha ↦ ih (hX_closed hxy ha)
      exact hf1_notX (hwalk p hf0_X)
    obtain ⟨a₀, ha₀_0, ha₀_L, ha₀_K⟩ := hm00
    obtain ⟨b₀, hb₀_0, hb₀_L, hb₀_K⟩ := hm01
    have ha₀_le : a₀ ≤ aStar 0 :=
      (haStar_iff 0 a₀).mp ⟨0, Or.inr ⟨K₀, a₀, hK₀_u0, ha₀_0, ha₀_L, ha₀_K, le_rfl⟩⟩
    have hb₀_le : b₀ ≤ aStar 1 :=
      (haStar_iff 1 b₀).mp ⟨0, Or.inr ⟨K₀, b₀, hK₀_u0, hb₀_0, hb₀_L, hb₀_K, le_rfl⟩⟩
    obtain ⟨Q₀, hQ₀_p, hQ₀_K, hQ₀_av, _⟩ := S₁.exists_lifted_bridge_path hreg ha₀_K hb₀_K
    let pA₀ : R.Walk (S₁.f (.inl 0)) ((S₁.path 0 0).getVert a₀) :=
      (walkSlice (S₁.path 0 0) 0 a₀ (Nat.zero_le _)).copy (S₁.path 0 0).getVert_zero rfl
    let qA := pA₀.append Q₀
    let qB : R.Walk (S₁.f (.inl 0)) ((S₁.path 0 1).getVert b₀) :=
      (walkSlice (S₁.path 0 1) 0 b₀ (Nat.zero_le _)).copy (S₁.path 0 1).getVert_zero rfl
    have hpA₀_path : pA₀.IsPath :=
      (Walk.isPath_copy _ _ _).mpr (isPath_walkSlice (S₁.isPath 0 0) (Nat.zero_le _) ha₀_L.le)
    have hqA_path : qA.IsPath := by
      refine isPath_append_of_inter hpA₀_path hQ₀_p fun z h1 h2 ↦ ?_
      rw [Walk.support_copy] at h1
      obtain ⟨k, _, hka, rfl⟩ := (mem_support_walkSlice_iff _ (Nat.zero_le _) ha₀_L.le z).mp h1
      rcases hQ₀_av 0 0 _ h2 ((S₁.path 0 0).getVert_mem_support k) with heq | heq
      · exact heq
      · exact (S₁.internal_ne_of_ne_pair (by decide) hb₀_0 hb₀_L (hka.trans ha₀_L.le) heq.symm).elim
    have hqB_path : qB.IsPath :=
      (Walk.isPath_copy _ _ _).mpr (isPath_walkSlice (S₁.isPath 0 1) (Nat.zero_le _) hb₀_L.le)
    have hQ₀_pos : 0 < Q₀.length := by
      by_contra h0
      exact S₁.internal_ne_of_ne_pair (by decide) ha₀_0 ha₀_L hb₀_L.le
        (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))
    have hlen_c1 : 3 ≤ qA.length + qB.length := by
      simp only [qA, pA₀, qB, Walk.length_append, Walk.length_copy,
        length_walkSlice (S₁.path 0 0) (Nat.zero_le _) ha₀_L.le,
        length_walkSlice (S₁.path 0 1) (Nat.zero_le _) hb₀_L.le]
      omega
    have hc₁ : (qA.append qB.reverse).IsCycle := by
      refine isCycle_append_reverse_of_disjoint_paths hqA_path hqB_path
        (S₁.internal_not_branch hb₀_0 hb₀_L (.inl 0)).symm hlen_c1 fun z hzA hzB ↦ ?_
      rw [Walk.support_copy] at hzB
      obtain ⟨kb, _, hkb, rfl⟩ := (mem_support_walkSlice_iff _ (Nat.zero_le _) hb₀_L.le z).mp hzB
      rcases walk_mem_support_append_iff.mp hzA with hzA₀ | hzQ₀
      · rw [Walk.support_copy] at hzA₀
        obtain ⟨ka, _, _, heq⟩ :=
          (mem_support_walkSlice_iff _ (Nat.zero_le _) ha₀_L.le _).mp hzA₀
        obtain ⟨hbr | hbr, _⟩ := S₁.disj 0 1 0 0 (by decide) _
          ((S₁.path 0 1).getVert_mem_support kb) (heq ▸ (S₁.path 0 0).getVert_mem_support ka)
        · exact Or.inl hbr
        · exact (S₁.internal_not_branch (by omega) hb₀_L (.inr 1) (by
            have := path_getVert_inj (S₁.isPath 0 1) (hkb.trans hb₀_L.le) le_rfl
              (hbr.trans (S₁.path 0 1).getVert_length.symm); omega)).elim
      · rcases hQ₀_av 0 1 _ hzQ₀ ((S₁.path 0 1).getVert_mem_support kb) with heq | heq
        · exact (S₁.internal_ne_of_ne_pair (by decide) ha₀_0 ha₀_L
            (hkb.trans hb₀_L.le) heq.symm).elim
        · exact Or.inr heq
    have hc₁_in_X : ∀ z ∈ (qA.append qB.reverse).support, z ∈ X := by
      intro z hz
      rcases walk_mem_support_append_iff.mp hz with hzA | hzB
      · rcases walk_mem_support_append_iff.mp hzA with hzA₀ | hzQ₀
        · rw [Walk.support_copy] at hzA₀
          obtain ⟨k, _, hka, rfl⟩ :=
            (mem_support_walkSlice_iff _ (Nat.zero_le _) ha₀_L.le z).mp hzA₀
          exact Or.inl ⟨0, k, hka.trans ha₀_le, rfl⟩
        · exact Or.inr (Or.inl ⟨K₀, hK₀_u0, hQ₀_K z hzQ₀⟩)
      · rw [Walk.support_reverse, List.mem_reverse] at hzB
        rw [Walk.support_copy] at hzB
        obtain ⟨k, _, hkb, rfl⟩ := (mem_support_walkSlice_iff _ (Nat.zero_le _) hb₀_L.le z).mp hzB
        exact Or.inl ⟨1, k, hkb.trans hb₀_le, rfl⟩
    have hc₁_noF : ∀ e ∈ (qA.append qB.reverse).edges, e ∉ F := by
      rintro e he (rfl | rfl | rfl) <;>
        [exact hvCut_notX 0 (hc₁_in_X _ (Walk.snd_mem_support_of_mem_edges _ he));
         exact hvCut_notX 1 (hc₁_in_X _ (Walk.snd_mem_support_of_mem_edges _ he));
         exact hvCut_notX 2 (hc₁_in_X _ (Walk.snd_mem_support_of_mem_edges _ he))]
    obtain ⟨c₂, hc₂, hc₂_supp⟩ := S₁.exists_fourCycle_one_two
    have hc₂_notX : ∀ z ∈ c₂.support, z ∉ X := by
      intro z hz hzX
      have hz_12 : ∃ i j : Fin 3, i ≠ 0 ∧ z ∈ (S₁.path i j).support := by
        rcases hc₂_supp z hz with h | h | h | h
        · exact ⟨1, 1, by decide, h⟩
        · exact ⟨2, 1, by decide, h⟩
        · exact ⟨2, 2, by decide, h⟩
        · exact ⟨1, 2, by decide, h⟩
      obtain ⟨i₂, j₂, hi₂_ne, hzP₂⟩ := hz_12
      rcases hzX with ⟨j, k, hk_le, rfl⟩ | ⟨K, hu0, hzK⟩ | ⟨j, K, _, hs0, _, _, _, hzK⟩
      · by_cases hk0 : k = 0
        · subst hk0
          rcases S₁.avoid i₂ j₂ (.inl 0) ((S₁.path 0 j).getVert_zero ▸ hzP₂) with h | h
          · exact hi₂_ne (Sum.inl.inj h).symm
          · exact Sum.inl_ne_inr h
        · exact hi₂_ne (Prod.mk.inj (S₁.internal_not_other_path (Nat.pos_of_ne_zero hk0)
            (hk_le.trans_lt (haStar_lt j)) hzP₂)).1
      · have hedge_u0 : ∃ a b : W, a ∈ K ∧ S₁.remGraph.Adj a b := by
          obtain ⟨⟨j1, _, _, hm, _⟩, _⟩ := id hu0
          exact S₁.bridge_edge_of_meets hreg hm
        obtain ⟨ia, ja, ka, hka0, hkaL, hkax⟩ := S₁.mem_TK_iff_internal hreg
          hedge_u0 hzK ⟨i₂, j₂, hzP₂⟩
        obtain ⟨hi2_ia, _⟩ := Prod.mk.inj (S₁.internal_not_other_path hka0 hkaL (hkax ▸ hzP₂))
        exact hi₂_ne (hi2_ia.trans (hu0.2 ia ja ⟨ka, hka0, hkaL, hkax ▸ hzK⟩))
      · obtain ⟨ia, ja, ka, hka0, hkaL, hkax⟩ := S₁.mem_TK_iff_internal hreg
          (S₁.bridge_edge_of_meets hreg hs0.1) hzK ⟨i₂, j₂, hzP₂⟩
        obtain ⟨hi2_ia, _⟩ := Prod.mk.inj (S₁.internal_not_other_path hka0 hkaL (hkax ▸ hzP₂))
        exact hi₂_ne (hi2_ia.trans (Prod.mk.inj (hs0.2 ia ja ⟨ka, hka0, hkaL, hkax ▸ hzK⟩)).1)
    have hc₂_noF : ∀ e ∈ c₂.edges, e ∉ F := by
      rintro e he (rfl | rfl | rfl) <;>
        [exact hc₂_notX _ (Walk.fst_mem_support_of_mem_edges _ he) (huCut_X 0);
         exact hc₂_notX _ (Walk.fst_mem_support_of_mem_edges _ he) (huCut_X 1);
         exact hc₂_notX _ (Walk.fst_mem_support_of_mem_edges _ he) (huCut_X 2)]
    rcases (isCyclicallyFourConnected_iff.mp hcyc).2 F hF_sub hF_lt C₁ C₂ hC12 with h1 | h2
    · exact not_isAcyclic_component_of_cycle hc₁ hc₁_noF h1
    · exact not_isAcyclic_component_of_cycle hc₂ hc₂_noF h2

end BridgeExclusion

end PaperLib.Combinatorics.GraphMinor
