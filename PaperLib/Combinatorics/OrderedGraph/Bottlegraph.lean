module

public import PaperLib.Combinatorics.ExtremalGraphTheory.KomlosFractional
public import PaperLib.Combinatorics.OrderedGraph.IntervalColoring
public import PaperLib.Combinatorics.OrderedGraph.Tiling
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bottlegraphs and Ordered Critical Chromatic Numbers

This module develops the bottlegraph theory of ordered graphs (Balogh, Li, and Treglown, 2022) on
canonical `SimpleGraph` carriers:

- **Interval labellings and blow-ups**: `IsIntervalLabelling` for a complete `k`-partite unordered
  graph `completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))` with respect to a part
  permutation `σ : Equiv.Perm (Fin k)`, with order-isomorphism equivalences
  `isIntervalLabelling_orderIso` and `orderedBlowup_isIntervalLabelling_orderIso` to
  `orderedCompleteMultipartite (sizes ∘ σ.symm)` and its `t`-blow-ups.
- **Bottlegraphs and simple bottlegraphs**: `IsBottlegraph` and `IsSimpleBottlegraph`, together
  with graph-level equivalences via `IsIntervalLabelling` and uniform blow-up extraction
  (`IsBottlegraph.exists_uniform_blowup`).
- **Ordered critical chromatic number**: `orderedCriticalChromaticNumber` (`χ_cr^*(H)`), basic
  bounds `χ_<(H) - 1 ≤ χ_cr^*(H) ≤ h`, `IsBottlegraph.intervalChromaticNumber_le`, and invariance
  under `reverseOrderedGraph`.

## Main declarations

- `SimpleGraph.IsIntervalLabelling`, `SimpleGraph.isIntervalLabelling_def`,
  `SimpleGraph.isIntervalLabelling_iff`, `SimpleGraph.isIntervalLabelling_orderIso`,
  `SimpleGraph.orderedBlowup_isIntervalLabelling_orderIso`.
- `SimpleGraph.IsBottlegraph`, `SimpleGraph.isBottlegraph_def`, `SimpleGraph.isBottlegraph_iff`,
  `SimpleGraph.isBottlegraph_iff_forall_intervalLabelling`,
  `SimpleGraph.IsBottlegraph.exists_uniform_blowup`.
- `SimpleGraph.IsSimpleBottlegraph`, `SimpleGraph.isSimpleBottlegraph_def`,
  `SimpleGraph.isSimpleBottlegraph_iff`, `SimpleGraph.IsSimpleBottlegraph.isBottlegraph`,
  `SimpleGraph.isSimpleBottlegraph_iff_forall_intervalLabelling`.
- `SimpleGraph.orderedCriticalChromaticNumber`, `SimpleGraph.orderedCriticalChromaticNumber_def`,
  `SimpleGraph.isSimpleBottlegraph_const_one`,
  `SimpleGraph.IsBottlegraph.intervalChromaticNumber_le`,
  `SimpleGraph.orderedCriticalChromaticNumber_le_of_isBottlegraph`,
  `SimpleGraph.orderedCriticalChromaticNumber_le_card`,
  `SimpleGraph.intervalChromaticNumber_sub_one_le_orderedCriticalChromaticNumber`,
  `SimpleGraph.isBottlegraph_reverseOrderedGraph_iff`,
  `SimpleGraph.orderedCriticalChromaticNumber_reverseOrderedGraph`.

## Source correspondence

* J. Balogh, L. Li, and A. Treglown, *Tilings in vertex ordered graphs*, J. Combin. Theory Ser. B
  **155** (2022), 171–201 (bottlegraphs, simple bottlegraphs, and ordered critical chromatic
  number).

## References

* Andrea Freschi, Andrew Treglown, *Dirac-type results for tilings and coverings in ordered
  graphs*, arXiv:2112.02909 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Auxiliary tiling transfer lemmas for ordered complete multipartite graphs -/

section MultipartiteTilingHelpers

private lemma map_equiv_adj {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) (x y : W) :
    (G.map e).Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by
  rw [SimpleGraph.map_adj']
  refine ⟨fun ⟨_, a, b, hab, ha, hb⟩ ↦ by simpa [← ha, ← hb] using hab, fun h ↦
    ⟨fun hxy ↦ h.ne (by rw [hxy]), e.symm x, e.symm y, h, e.apply_symm_apply x,
      e.apply_symm_apply y⟩⟩

private lemma map_eq_of_orderIso {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)}
    {G₂ : SimpleGraph (Fin n₂)} (e : Fin n₁ ≃o Fin n₂)
    (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) : G₁.map e.toEquiv = G₂ := by
  ext x y; rw [map_equiv_adj, hadj]; simp

private lemma orderedCompleteMultipartite_castOrderIso {k : ℕ} {s₁ s₂ : Fin k → ℕ} (h : s₁ = s₂) :
    ∀ u v, (orderedCompleteMultipartite s₁).Adj u v ↔
      (orderedCompleteMultipartite s₂).Adj
        (Fin.castOrderIso (congrArg (fun f ↦ ∑ j, f j) h) u)
        (Fin.castOrderIso (congrArg (fun f ↦ ∑ j, f j) h) v) := by
  subst h; intro u v; rfl

private lemma hasPerfectOrderedTiling_of_orderIso {h n₁ n₂ : ℕ} {H : SimpleGraph (Fin h)}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)} (e : Fin n₁ ≃o Fin n₂)
    (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (htil : H.HasPerfectOrderedTiling G₁) : H.HasPerfectOrderedTiling G₂ := by
  rw [← map_eq_of_orderIso e hadj]
  exact (hasPerfectOrderedTiling_mapOrderIso_iff (H := H) (G := G₁) e).mpr htil

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_congr {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s₁ s₂ : Fin k → ℕ} (heq : ∀ i, s₁ i = s₂ i)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₁)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₂) :=
  funext heq ▸ htil

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_zero {h k : ℕ}
    (H : SimpleGraph (Fin h)) {s : Fin k → ℕ} (hs : ∀ i, s i = 0) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite s) :=
  ⟨∅, isOrderedTiling_empty H _, by ext v; have hv := v.isLt; simp [hs] at hv⟩

private lemma hasPerfectOrderedTilingOn_image_of_strictMono {h k : ℕ} {H : SimpleGraph (Fin h)}
    {s s' : Fin k → ℕ} (emb : Fin (∑ i, s' i) → Fin (∑ i, s i)) (hmono : StrictMono emb)
    (hpart : ∀ u, intervalPart s (emb u) = intervalPart s' u)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s')) :
    H.HasPerfectOrderedTilingOn (orderedCompleteMultipartite s) (Finset.univ.image emb) := by
  rcases htil with ⟨ℳ, hℳ, hℳu⟩
  refine ⟨ℳ.image (Finset.image emb), ⟨?_, ?_⟩, ?_⟩
  · intro A hA B hB hne
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rcases mem_image.mp hw₁ with ⟨a, ha, rfl⟩; rcases mem_image.mp hw₂ with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp (hℳ.1 hS hT fun hST ↦ hne (by subst hST; rfl))
      ha (hmono.injective hEq ▸ hb)
  · intro A hA
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases hℳ.2 S hS with ⟨f, hf⟩
    refine ⟨OrderedCopy.ofStrictMono (emb ∘ f) (hmono.comp f.strictMono) fun {u v} hadj ↦ ?_, ?_⟩
    · simp only [orderedCompleteMultipartite_adj, Function.comp_apply, hpart]
      exact (orderedCompleteMultipartite_adj s').mp (f.map_adj hadj)
    · ext w; simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u, Finset.mem_coe.mp (hf ▸ Set.mem_range_self u), hu⟩,
        fun ⟨x, hx, hxw⟩ ↦ let ⟨u, hu⟩ := hf.symm ▸ Finset.mem_coe.mpr hx
          ⟨u, by simpa [hu] using hxw⟩⟩
  · ext w; simp only [mem_biUnion, mem_image, id_eq, mem_univ, true_and]
    refine ⟨fun ⟨_, ⟨S, _, rfl⟩, hw⟩ ↦ let ⟨u, _, hu⟩ := mem_image.mp hw; ⟨u, hu⟩,
      fun ⟨u, hu⟩ ↦ ?_⟩
    rcases mem_biUnion.mp (hℳu.symm ▸ mem_univ u) with ⟨S, hS, huS⟩
    exact ⟨S.image emb, ⟨S, hS, rfl⟩, mem_image.mpr ⟨u, huS, hu⟩⟩

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_add {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s₁ s₂ : Fin k → ℕ}
    (h₁ : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₁))
    (h₂ : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₂)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ s₁ i + s₂ i)) := by
  set s : Fin k → ℕ := fun i ↦ s₁ i + s₂ i
  let emb₁ : Fin (∑ i, s₁ i) → Fin (∑ i, s i) := fun u ↦
    let p := (intervalSigmaEquiv s₁).symm u
    intervalSigmaEquiv s ⟨p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt (Nat.le_add_right _ _)⟩⟩
  let emb₂ : Fin (∑ i, s₂ i) → Fin (∑ i, s i) := fun u ↦
    let p := (intervalSigmaEquiv s₂).symm u
    intervalSigmaEquiv s ⟨p.1, ⟨s₁ p.1 + p.2.val, Nat.add_lt_add_left p.2.isLt _⟩⟩
  have hmono_aux : ∀ (s' : Fin k → ℕ) (off : Fin k → ℕ)
      (hbound : ∀ i a, a < s' i → off i + a < s i),
      StrictMono (fun u : Fin (∑ i, s' i) ↦
        let p := (intervalSigmaEquiv s').symm u
        intervalSigmaEquiv s ⟨p.1, ⟨off p.1 + p.2.val, hbound p.1 p.2.val p.2.isLt⟩⟩) := by
    intro s' off hbound u v huv
    have hpu := (intervalPart_eq_iff s' u (intervalPart s' u)).mp rfl
    have hpv := (intervalPart_eq_iff s' v (intervalPart s' v)).mp rfl
    rcases eq_or_lt_of_le (monotone_intervalPart s' huv.le) with hpart | hpart
    · rw [Fin.lt_def]; simp only [intervalSigmaEquiv_apply_val, intervalSigmaEquiv_symm_fst]
      have hu' : (u : ℕ) < (v : ℕ) := huv
      change intervalPrefixSum s (intervalPart s' u) +
          (off (intervalPart s' u) + (u.val - intervalPrefixSum s' (intervalPart s' u))) <
        intervalPrefixSum s (intervalPart s' v) +
          (off (intervalPart s' v) + (v.val - intervalPrefixSum s' (intervalPart s' v)))
      rw [hpart] at hpu ⊢; omega
    · exact lt_of_mem_intervalBlock s hpart
        ((mem_intervalBlock s _ _).mpr (intervalPart_intervalSigmaEquiv s _))
        ((mem_intervalBlock s _ _).mpr (intervalPart_intervalSigmaEquiv s _))
  have hemb₁_mono : StrictMono emb₁ := by
    simpa only [emb₁, zero_add] using hmono_aux s₁ (fun _ ↦ 0) (fun i a ha ↦ by simp [s]; omega)
  have hemb₂_mono : StrictMono emb₂ := hmono_aux s₂ s₁ (fun i a ha ↦ Nat.add_lt_add_left ha _)
  have hdisj : Disjoint (Finset.univ.image emb₁) (Finset.univ.image emb₂) := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rcases mem_image.mp hw₁ with ⟨u, -, rfl⟩; rcases mem_image.mp hw₂ with ⟨v, -, hEq⟩
    have hsig := (intervalSigmaEquiv s).injective hEq
    have hfst : intervalPart s₂ v = intervalPart s₁ u := congrArg Sigma.fst hsig
    have hval := congrArg Fin.val hEq
    simp only [emb₁, emb₂, intervalSigmaEquiv_apply_val, intervalSigmaEquiv_symm_fst, hfst] at hval
    have hpu := (intervalPart_eq_iff s₁ u (intervalPart s₁ u)).mp rfl
    change intervalPrefixSum s (intervalPart s₁ u) +
        (s₁ (intervalPart s₁ u) + (v.val - intervalPrefixSum s₂ (intervalPart s₂ v))) =
      intervalPrefixSum s (intervalPart s₁ u) + (u.val - intervalPrefixSum s₁ (intervalPart s₁ u))
      at hval
    omega
  have hunion : Finset.univ.image emb₁ ∪ Finset.univ.image emb₂ = Finset.univ := by
    ext w; simp only [mem_union, mem_univ, iff_true, mem_image, true_and]
    set p := (intervalSigmaEquiv s).symm w
    by_cases hlt : p.2.val < s₁ p.1
    · left; refine ⟨intervalSigmaEquiv s₁ ⟨p.1, ⟨p.2.val, hlt⟩⟩, ?_⟩
      dsimp only [emb₁]; rw [Equiv.symm_apply_apply]
      exact (intervalSigmaEquiv s).apply_symm_apply w
    · right
      have hsub : p.2.val - s₁ p.1 < s₂ p.1 := by have hp := p.2.isLt; dsimp only [s] at hp; omega
      refine ⟨intervalSigmaEquiv s₂ ⟨p.1, ⟨p.2.val - s₁ p.1, hsub⟩⟩, ?_⟩
      dsimp only [emb₂]; rw [Equiv.symm_apply_apply]
      have hge : s₁ p.1 ≤ p.2.val := not_lt.mp hlt
      rw [show (⟨p.1, ⟨s₁ p.1 + (p.2.val - s₁ p.1), Nat.add_lt_add_left hsub _⟩⟩ :
          Σ i, Fin (s i)) = p from
        Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_of_le hge)))]
      exact (intervalSigmaEquiv s).apply_symm_apply w
  rw [hasPerfectOrderedTiling_iff, ← hunion]
  exact (hasPerfectOrderedTilingOn_image_of_strictMono emb₁ hemb₁_mono
      (fun _ ↦ intervalPart_intervalSigmaEquiv s _) h₁).union
    (hasPerfectOrderedTilingOn_image_of_strictMono emb₂ hemb₂_mono
      (fun _ ↦ intervalPart_intervalSigmaEquiv s _) h₂) hdisj

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_mul {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s : Fin k → ℕ} (m : ℕ)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ m * s i)) := by
  induction m with
  | zero => exact hasPerfectOrderedTiling_orderedCompleteMultipartite_zero H (fun _ ↦ zero_mul _)
  | succ m ih =>
    exact hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (fun i ↦ by ring)
      (hasPerfectOrderedTiling_orderedCompleteMultipartite_add ih htil)

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_of_isIntervalColoring
    {h r : ℕ} {H : SimpleGraph (Fin h)} {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c) :
    H.HasPerfectOrderedTiling
      (orderedCompleteMultipartite (fun i : Fin r ↦ #(Finset.univ.filter fun u : Fin h ↦ c u = i)))
    := by
  obtain ⟨f, hsurj⟩ := exists_surjective_orderedCopy_orderedCompleteMultipartite hc (fun _ ↦ rfl)
  rw [hasPerfectOrderedTiling_iff]
  exact HasPerfectOrderedTilingOn.of_spansOrderedCopy
    ⟨f, by rw [Set.range_eq_univ.mpr hsurj, Finset.coe_univ]⟩

private lemma reverseOrderedGraph_orderedCompleteMultipartite_orderIso {k : ℕ} (s : Fin k → ℕ) :
    ∃ e : Fin (∑ i : Fin k, s i) ≃o Fin (∑ i : Fin k, s i.rev),
      ∀ u v, (reverseOrderedGraph (orderedCompleteMultipartite s)).Adj u v ↔
        (orderedCompleteMultipartite (fun i : Fin k ↦ s i.rev)).Adj (e u) (e v) := by
  let V : Fin k → Finset (Fin (∑ i : Fin k, s i)) := fun j ↦
    (intervalBlock s j.rev).map Fin.revPerm.toEmbedding
  have hmemV : ∀ u j, u ∈ V j ↔ intervalPart s u.rev = j.rev := fun u j ↦ by
    simp only [V, mem_map, mem_intervalBlock, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ by simpa [← hEq] using ha, fun hu ↦ ⟨u.rev, hu, by simp⟩⟩
  have hcov : Finset.univ.biUnion V = Finset.univ := by
    ext u; simp only [mem_biUnion, mem_univ, true_and, iff_true, hmemV]
    exact ⟨(intervalPart s u.rev).rev, by simp⟩
  have hord : ∀ i j : Fin k, i < j → ∀ x ∈ V i, ∀ y ∈ V j, x < y := by
    intro i j hij x hx y hy; rw [hmemV] at hx hy
    exact Fin.rev_lt_rev.mp (lt_of_mem_intervalBlock s (Fin.rev_lt_rev.mpr hij)
      ((mem_intervalBlock s _ _).mpr hy) ((mem_intervalBlock s _ _).mpr hx))
  have hadj : ∀ u v, (reverseOrderedGraph (orderedCompleteMultipartite s)).Adj u v ↔
      ∀ j : Fin k, ¬ (u ∈ V j ∧ v ∈ V j) := fun u v ↦ by
    simp only [reverseOrderedGraph_adj, orderedCompleteMultipartite_adj, hmemV]
    exact ⟨fun h j ⟨hu, hv⟩ ↦ h (hu.trans hv.symm),
      fun h hEq ↦ h (intervalPart s u.rev).rev ⟨by simp, by simp [← hEq]⟩⟩
  obtain ⟨e₀, he₀⟩ := orderedCompleteMultipartite_orderIso_of_partition _ V hcov hord hadj
  have hfun : (fun j : Fin k ↦ #(V j)) = fun j : Fin k ↦ s j.rev := funext fun j ↦ by simp [V]
  exact ⟨e₀.trans (Fin.castOrderIso (congrArg (fun f ↦ ∑ j, f j) hfun)),
    fun u v ↦ (he₀ u v).trans (orderedCompleteMultipartite_castOrderIso hfun (e₀ u) (e₀ v))⟩

private lemma isOrderedTiling_reverse {h n : ℕ} {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)}
    {ℳ : Finset (Finset (Fin n))} (hℳ : H.IsOrderedTiling G ℳ) :
    (reverseOrderedGraph H).IsOrderedTiling (reverseOrderedGraph G)
      (ℳ.image (Finset.map Fin.revPerm.toEmbedding)) := by
  refine ⟨?_, ?_⟩
  · intro A hA B hB hne
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_map.mp hv₁ with ⟨a, ha, rfl⟩; rcases mem_map.mp hv₂ with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp (hℳ.1 hS hT fun hST ↦ hne (by subst hST; rfl))
      ha (Fin.revPerm.injective hEq ▸ hb)
  · intro A hA
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases hℳ.2 S hS with ⟨f, hf⟩
    refine ⟨f.reverse, ?_⟩
    ext v; simp only [Set.mem_range, OrderedCopy.reverse_apply, Finset.coe_map,
      Equiv.coe_toEmbedding, Fin.revPerm_apply, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u.rev, Finset.mem_coe.mp (hf ▸ Set.mem_range_self _), hu⟩,
      fun ⟨x, hx, hxv⟩ ↦ let ⟨u, hu⟩ := hf.symm ▸ Finset.mem_coe.mpr hx; ⟨u.rev, by simp [hu, hxv]⟩⟩

private lemma biUnion_image_rev {n : ℕ} (ℳ : Finset (Finset (Fin n))) :
    (ℳ.image (Finset.map Fin.revPerm.toEmbedding)).biUnion id =
      (ℳ.biUnion id).map Fin.revPerm.toEmbedding := by
  ext v; simp only [mem_biUnion, mem_image, id_eq, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦ let ⟨u, hu, hEq⟩ := mem_map.mp hv; ⟨u, ⟨S, hS, hu⟩, hEq⟩,
    fun ⟨u, ⟨S, hS, hu⟩, hEq⟩ ↦ ⟨S.map Fin.revPerm.toEmbedding, ⟨S, hS, rfl⟩,
      mem_map.mpr ⟨u, hu, hEq⟩⟩⟩

private lemma hasPerfectOrderedTiling_reverseOrderedGraph_iff {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} :
    (reverseOrderedGraph H).HasPerfectOrderedTiling (reverseOrderedGraph G) ↔
      H.HasPerfectOrderedTiling G := by
  have hfwd : ∀ {H' : SimpleGraph (Fin h)} {G' : SimpleGraph (Fin n)},
      H'.HasPerfectOrderedTiling G' →
      (reverseOrderedGraph H').HasPerfectOrderedTiling (reverseOrderedGraph G') :=
    fun ⟨ℳ, hℳ, hℳu⟩ ↦ ⟨ℳ.image (Finset.map Fin.revPerm.toEmbedding), isOrderedTiling_reverse hℳ,
      by rw [biUnion_image_rev, hℳu]; ext v; simp only [mem_map, mem_univ, true_and, iff_true,
        Equiv.coe_toEmbedding, Fin.revPerm_apply]; exact ⟨v.rev, by simp⟩⟩
  exact ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hfwd h, hfwd⟩

end MultipartiteTilingHelpers

/-! ### 2. Interval labellings, bottlegraphs, and ordered critical chromatic numbers -/

section Bottlegraphs

/-- An interval labelling of `completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))` with
respect to a part permutation `σ : Equiv.Perm (Fin k)`: a bijection to `Fin (∑ i, sizes i)` placing
all vertices of part `i` strictly before all vertices of part `j` whenever `σ i < σ j`. -/
def IsIntervalLabelling {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (φ : (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i)) : Prop :=
  ∀ i j : Fin k, σ i < σ j → ∀ (a : Fin (sizes i)) (b : Fin (sizes j)), φ ⟨i, a⟩ < φ ⟨j, b⟩

theorem isIntervalLabelling_def {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (φ : (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i)) :
    IsIntervalLabelling sizes σ φ =
      (∀ i j : Fin k, σ i < σ j →
        ∀ (a : Fin (sizes i)) (b : Fin (sizes j)), φ ⟨i, a⟩ < φ ⟨j, b⟩) := rfl

@[simp, grind =]
theorem isIntervalLabelling_iff {k : ℕ} {sizes : Fin k → ℕ} {σ : Equiv.Perm (Fin k)}
    {φ : (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i)} :
    IsIntervalLabelling sizes σ φ ↔
      ∀ i j : Fin k, σ i < σ j →
        ∀ (a : Fin (sizes i)) (b : Fin (sizes j)), φ ⟨i, a⟩ < φ ⟨j, b⟩ := Iff.rfl

/-- Every interval labelling `φ` with respect to `σ` turns the complete `k`-partite unordered graph
into an ordered graph order- and graph-isomorphic to `orderedCompleteMultipartite (sizes ∘ σ.symm)`.
-/
theorem isIntervalLabelling_orderIso {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    {φ : (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i)}
    (hφ : IsIntervalLabelling sizes σ φ) :
    ∃ e : Fin (∑ i : Fin k, sizes i) ≃o Fin (∑ i : Fin k, sizes (σ.symm i)),
      ∀ u v, ((completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).map φ).Adj u v ↔
        (orderedCompleteMultipartite (fun i : Fin k ↦ sizes (σ.symm i))).Adj (e u) (e v) := by
  let B := completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))
  let V : Fin k → Finset (Fin (∑ i : Fin k, sizes i)) := fun j ↦
    Finset.univ.image fun a : Fin (sizes (σ.symm j)) ↦ φ ⟨σ.symm j, a⟩
  have hmemV : ∀ w j, w ∈ V j ↔ (φ.symm w).1 = σ.symm j := fun w j ↦ by
    simp only [V, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨a, ha⟩ ↦ by rw [← ha]; simp, fun hfst ↦ ?_⟩
    rcases hp : φ.symm w with ⟨i, a⟩; rw [hp] at hfst; dsimp only at hfst; subst hfst
    exact ⟨a, by rw [← hp, φ.apply_symm_apply]⟩
  have hcardV : ∀ j : Fin k, #(V j) = sizes (σ.symm j) := fun j ↦ by
    have hinj : Function.Injective (fun a : Fin (sizes (σ.symm j)) ↦ φ ⟨σ.symm j, a⟩) :=
      fun _ _ hab ↦ eq_of_heq (Sigma.ext_iff.mp (φ.injective hab)).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcov : Finset.univ.biUnion V = Finset.univ := by
    ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true, hmemV]
    exact ⟨σ (φ.symm v).1, by simp⟩
  have hord : ∀ i j : Fin k, i < j → ∀ x ∈ V i, ∀ y ∈ V j, x < y := by
    intro i j hij x hx y hy
    rcases mem_image.mp hx with ⟨a, -, rfl⟩; rcases mem_image.mp hy with ⟨b, -, rfl⟩
    exact hφ (σ.symm i) (σ.symm j) (by simpa using hij) a b
  have hadj : ∀ u v, (B.map φ).Adj u v ↔ ∀ j : Fin k, ¬ (u ∈ V j ∧ v ∈ V j) := fun u v ↦ by
    rw [map_equiv_adj]; simp only [hmemV]
    change (φ.symm u).1 ≠ (φ.symm v).1 ↔ _
    exact ⟨fun h j ⟨hu, hv⟩ ↦ h (hu.trans hv.symm),
      fun h hEq ↦ h (σ (φ.symm u).1) ⟨by simp, by simp [← hEq]⟩⟩
  obtain ⟨e₀, he₀⟩ := orderedCompleteMultipartite_orderIso_of_partition (B.map φ) V hcov hord hadj
  have hfun : (fun j : Fin k ↦ #(V j)) = fun j : Fin k ↦ sizes (σ.symm j) := funext hcardV
  exact ⟨e₀.trans (Fin.castOrderIso (congrArg (fun f ↦ ∑ j, f j) hfun)),
    fun u v ↦ (he₀ u v).trans (orderedCompleteMultipartite_castOrderIso hfun (e₀ u) (e₀ v))⟩

/-- Every `t`-blow-up of an interval-labelled complete `k`-partite graph is order- and
graph-isomorphic to `orderedCompleteMultipartite (fun i ↦ t * sizes (σ.symm i))`. -/
theorem orderedBlowup_isIntervalLabelling_orderIso {k : ℕ} (sizes : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k))
    {φ : (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i)}
    (hφ : IsIntervalLabelling sizes σ φ) (t : ℕ) :
    ∃ e : Fin ((∑ i : Fin k, sizes i) * t) ≃o Fin (∑ i : Fin k, t * sizes (σ.symm i)),
      ∀ u v,
        (orderedBlowup ((completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).map φ) t).Adj
            u v ↔
          (orderedCompleteMultipartite (fun i : Fin k ↦ t * sizes (σ.symm i))).Adj (e u) (e v) := by
  obtain ⟨e₁, he₁⟩ := isIntervalLabelling_orderIso sizes σ hφ
  obtain ⟨e₂, he₂⟩ := orderedBlowup_orderedCompleteMultipartite_orderIso
    (fun i : Fin k ↦ sizes (σ.symm i)) t
  have hsum : ∑ i : Fin k, sizes i = ∑ i : Fin k, sizes (σ.symm i) :=
    Fintype.sum_equiv σ _ _ (fun i ↦ by simp)
  have he₁_val : ∀ w, (e₁ w : ℕ) = w.val := fun w ↦ by
    have hEq : e₁ = Fin.castOrderIso hsum := Subsingleton.elim _ _; rw [hEq]; rfl
  let e₀ : Fin ((∑ i : Fin k, sizes i) * t) ≃o Fin ((∑ i : Fin k, sizes (σ.symm i)) * t) :=
    Fin.castOrderIso (congrArg (· * t) hsum)
  refine ⟨e₀.trans e₂, fun u v ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hu : u.val < 0 := by simpa only [mul_zero] using u.isLt
    omega
  · dsimp only [OrderIso.trans_apply]
    rw [orderedBlowup_adj_of_pos _ ht, he₁, ← he₂, orderedBlowup_adj_of_pos _ ht]
    have hdiv : ∀ w : Fin ((∑ i : Fin k, sizes i) * t),
        e₁ ⟨w.val / t, Nat.div_lt_of_lt_mul (mul_comm _ t ▸ w.isLt)⟩ =
          ⟨(e₀ w).val / t, Nat.div_lt_of_lt_mul (mul_comm _ t ▸ (e₀ w).isLt)⟩ :=
      fun w ↦ Fin.ext (by rw [he₁_val]; rfl)
    rw [hdiv u, hdiv v]

private def canonicalIntervalLabelling {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i) :=
  let hsum : ∑ i : Fin k, sizes (σ.symm i) = ∑ i : Fin k, sizes i :=
    Fintype.sum_equiv σ.symm _ _ (fun _ ↦ rfl)
  { toFun := fun ⟨i, a⟩ ↦
      Fin.cast hsum (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j))
        ⟨σ i, Fin.cast (congrArg sizes (σ.symm_apply_apply i).symm) a⟩)
    invFun := fun v ↦
      let p := (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j))).symm (Fin.cast hsum.symm v)
      ⟨σ.symm p.1, p.2⟩
    left_inv := fun ⟨i, a⟩ ↦ by
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      have h := (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j))).symm_apply_apply
        ⟨σ i, Fin.cast (congrArg sizes (σ.symm_apply_apply i).symm) a⟩
      rw [h]
      exact Sigma.ext (σ.symm_apply_apply i)
        ((Fin.heq_ext_iff (congrArg sizes (σ.symm_apply_apply i))).mpr rfl)
    right_inv := fun v ↦ by
      set p := (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j))).symm (Fin.cast hsum.symm v)
      have hpair : (⟨σ (σ.symm p.1),
          Fin.cast (congrArg sizes (σ.symm_apply_apply (σ.symm p.1)).symm) p.2⟩ :
          Σ j, Fin (sizes (σ.symm j))) = p :=
        Sigma.ext (σ.apply_symm_apply p.1)
          ((Fin.heq_ext_iff (congrArg (fun j ↦ sizes (σ.symm j)) (σ.apply_symm_apply p.1))).mpr rfl)
      change Fin.cast hsum (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j)) _) = v
      rw [hpair, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self] }

private lemma isIntervalLabelling_canonicalIntervalLabelling {k : ℕ} (sizes : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    IsIntervalLabelling sizes σ (canonicalIntervalLabelling sizes σ) :=
  fun _ _ hij _ _ ↦ lt_of_mem_intervalBlock (fun l ↦ sizes (σ.symm l)) hij
    ((mem_intervalBlock _ _ _).mpr (intervalPart_intervalSigmaEquiv _ _))
    ((mem_intervalBlock _ _ _).mpr (intervalPart_intervalSigmaEquiv _ _))

/-- A complete `k`-partite unordered graph with part sizes `sizes : Fin k → ℕ` (`1 ≤ k` and every
part nonempty) is a *bottlegraph* of an ordered graph `H` on `Fin h` if, for every ordering `σ` of
its parts, some positive uniform blow-up of the resulting ordered complete `k`-partite graph admits
a perfect ordered `H`-tiling. -/
def IsBottlegraph {h k : ℕ} (H : SimpleGraph (Fin h)) (sizes : Fin k → ℕ) : Prop :=
  1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
    ∀ σ : Equiv.Perm (Fin k), ∃ t : ℕ, 1 ≤ t ∧
      H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ t * sizes (σ i)))

theorem isBottlegraph_def {h k : ℕ} (H : SimpleGraph (Fin h)) (sizes : Fin k → ℕ) :
    H.IsBottlegraph sizes =
      (1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
        ∀ σ : Equiv.Perm (Fin k), ∃ t : ℕ, 1 ≤ t ∧
          H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ t * sizes (σ i)))) := rfl

@[simp, grind =]
theorem isBottlegraph_iff {h k : ℕ} {H : SimpleGraph (Fin h)} {sizes : Fin k → ℕ} :
    H.IsBottlegraph sizes ↔
      1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
        ∀ σ : Equiv.Perm (Fin k), ∃ t : ℕ, 1 ≤ t ∧
          H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ t * sizes (σ i))) :=
  Iff.rfl

/-- Graph-level equivalence for `SimpleGraph.IsBottlegraph` in terms of all interval labellings. -/
theorem isBottlegraph_iff_forall_intervalLabelling {h k : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} :
    H.IsBottlegraph sizes ↔
      1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
        ∀ (σ : Equiv.Perm (Fin k))
          (φ : (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i)),
          IsIntervalLabelling sizes σ φ →
          ∃ t : ℕ, 1 ≤ t ∧
            H.HasPerfectOrderedTiling
              (orderedBlowup ((completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).map φ)
                t) := by
  constructor
  · rintro ⟨hk, hpos, hbot⟩
    refine ⟨hk, hpos, fun σ φ hφ ↦ ?_⟩
    obtain ⟨t, ht, htil⟩ := hbot σ.symm
    obtain ⟨e, he⟩ := orderedBlowup_isIntervalLabelling_orderIso sizes σ hφ t
    exact ⟨t, ht, hasPerfectOrderedTiling_of_orderIso e.symm
      (fun u v ↦ by simpa using (he (e.symm u) (e.symm v)).symm) htil⟩
  · rintro ⟨hk, hpos, hlab⟩
    refine ⟨hk, hpos, fun σ ↦ ?_⟩
    let φ := canonicalIntervalLabelling sizes σ.symm
    have hφ := isIntervalLabelling_canonicalIntervalLabelling sizes σ.symm
    obtain ⟨t, ht, htil⟩ := hlab σ.symm φ hφ
    obtain ⟨e, he⟩ := orderedBlowup_isIntervalLabelling_orderIso sizes σ.symm hφ t
    exact ⟨t, ht,
      by simpa only [Equiv.symm_symm] using hasPerfectOrderedTiling_of_orderIso e he htil⟩

/-- Every bottlegraph admits a single uniform blow-up factor `t ≥ 1` working simultaneously for all
permutations of its parts. -/
theorem IsBottlegraph.exists_uniform_blowup {h k : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} (hb : H.IsBottlegraph sizes) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ σ : Equiv.Perm (Fin k),
      H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ t * sizes (σ i))) := by
  classical
  choose f hf₁ hf₂ using hb.2.2
  refine ⟨∏ σ : Equiv.Perm (Fin k), f σ, Finset.one_le_prod fun σ _ ↦ hf₁ σ, fun σ ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem f (mem_univ σ)
  exact hasPerfectOrderedTiling_orderedCompleteMultipartite_congr
    (fun i ↦ by rw [hm]; ring) (hasPerfectOrderedTiling_orderedCompleteMultipartite_mul m (hf₂ σ))

/-- A complete `k`-partite unordered graph with part sizes `sizes : Fin k → ℕ` (`1 ≤ k` and every
part nonempty) is a *simple bottlegraph* of `H` if every interval ordering of its parts directly
admits a perfect ordered `H`-tiling (blow-up factor `t = 1`). -/
def IsSimpleBottlegraph {h k : ℕ} (H : SimpleGraph (Fin h)) (sizes : Fin k → ℕ) : Prop :=
  1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
    ∀ σ : Equiv.Perm (Fin k),
      H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ sizes (σ i)))

theorem isSimpleBottlegraph_def {h k : ℕ} (H : SimpleGraph (Fin h)) (sizes : Fin k → ℕ) :
    H.IsSimpleBottlegraph sizes =
      (1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
        ∀ σ : Equiv.Perm (Fin k),
          H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ sizes (σ i)))) := rfl

@[simp, grind =]
theorem isSimpleBottlegraph_iff {h k : ℕ} {H : SimpleGraph (Fin h)} {sizes : Fin k → ℕ} :
    H.IsSimpleBottlegraph sizes ↔
      1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
        ∀ σ : Equiv.Perm (Fin k),
          H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ sizes (σ i))) := Iff.rfl

/-- Every simple bottlegraph is a bottlegraph (taking `t = 1`). -/
theorem IsSimpleBottlegraph.isBottlegraph {h k : ℕ} {H : SimpleGraph (Fin h)} {sizes : Fin k → ℕ}
    (hs : H.IsSimpleBottlegraph sizes) : H.IsBottlegraph sizes :=
  ⟨hs.1, hs.2.1, fun σ ↦ ⟨1, le_rfl,
    hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (fun _ ↦ (one_mul _).symm)
      (hs.2.2 σ)⟩⟩

/-- Graph-level equivalence for `SimpleGraph.IsSimpleBottlegraph` in terms of all interval
labellings. -/
theorem isSimpleBottlegraph_iff_forall_intervalLabelling {h k : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} :
    H.IsSimpleBottlegraph sizes ↔
      1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
        ∀ (σ : Equiv.Perm (Fin k))
          (φ : (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i)),
          IsIntervalLabelling sizes σ φ →
          H.HasPerfectOrderedTiling
            ((completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).map φ) := by
  constructor
  · rintro ⟨hk, hpos, hbot⟩
    refine ⟨hk, hpos, fun σ φ hφ ↦ ?_⟩
    obtain ⟨e, he⟩ := isIntervalLabelling_orderIso sizes σ hφ
    exact hasPerfectOrderedTiling_of_orderIso e.symm
      (fun u v ↦ by simpa using (he (e.symm u) (e.symm v)).symm) (hbot σ.symm)
  · rintro ⟨hk, hpos, hlab⟩
    refine ⟨hk, hpos, fun σ ↦ ?_⟩
    let φ := canonicalIntervalLabelling sizes σ.symm
    have hφ := isIntervalLabelling_canonicalIntervalLabelling sizes σ.symm
    obtain ⟨e, he⟩ := isIntervalLabelling_orderIso sizes σ.symm hφ
    simpa only [Equiv.symm_symm] using hasPerfectOrderedTiling_of_orderIso e he (hlab σ.symm φ hφ)

/-- The ordered critical chromatic number `χ_cr^*(H)`: the infimum of `χ_cr(B)` over all
bottlegraphs `B` of `H`. -/
noncomputable def orderedCriticalChromaticNumber {h : ℕ} (H : SimpleGraph (Fin h)) : ℝ :=
  sInf {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), H.IsBottlegraph sizes ∧
    c = (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber}

theorem orderedCriticalChromaticNumber_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    H.orderedCriticalChromaticNumber =
      sInf {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), H.IsBottlegraph sizes ∧
        c = (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber} :=
  rfl

/-- The complete graph `K_h` (all `h` parts of size `1`) is a simple bottlegraph of any ordered
graph `H` on `Fin h` (`1 ≤ h`). -/
theorem isSimpleBottlegraph_const_one {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h)) :
    H.IsSimpleBottlegraph (fun _ : Fin h ↦ 1) := by
  refine ⟨hh, fun _ ↦ Nat.zero_lt_one, fun _ ↦ ?_⟩
  have hcard : ∀ i : Fin h, #(Finset.univ.filter fun u : Fin h ↦ u = i) = 1 := fun i ↦ by
    rw [Finset.filter_eq', ite_eq_left (mem_univ i), card_singleton]
  exact hasPerfectOrderedTiling_orderedCompleteMultipartite_congr hcard
    (hasPerfectOrderedTiling_orderedCompleteMultipartite_of_isIntervalColoring
      (c := id) ⟨monotone_id, fun _ _ hadj ↦ hadj.ne⟩)

private lemma criticalChromaticNumber_completeMultipartite_const_one {h : ℕ} (hh : 2 ≤ h) :
    (completeMultipartiteGraph (fun _ : Fin h ↦ Fin 1)).criticalChromaticNumber = (h : ℝ) := by
  simpa using criticalChromaticNumber_completeMultipartite_bottlegraph hh (⟨0, by omega⟩ : Fin h)
    (fun _ : Fin h ↦ 1) Nat.zero_lt_one Nat.zero_lt_one le_rfl (fun _ _ ↦ rfl)

/-- Every bottlegraph of `H` has at least `H.intervalChromaticNumber` parts. -/
theorem IsBottlegraph.intervalChromaticNumber_le {h k : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} (hb : H.IsBottlegraph sizes) :
    H.intervalChromaticNumber ≤ k := by
  obtain ⟨t, ht, ℳ, hℳ, hℳu⟩ := hb.2.2 (Equiv.refl (Fin k))
  let i₀ : Fin k := ⟨0, hb.1⟩
  have hsum_pos : 0 < ∑ i : Fin k, t * sizes ((Equiv.refl (Fin k)) i) :=
    lt_of_lt_of_le (Nat.mul_pos ht (hb.2.1 i₀))
      (Finset.single_le_sum (f := fun i : Fin k ↦ t * sizes ((Equiv.refl (Fin k)) i))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀))
  rcases mem_biUnion.mp (hℳu.symm ▸ mem_univ (⟨0, hsum_pos⟩ : Fin _)) with ⟨S, hS, _⟩
  rcases hℳ.2 S hS with ⟨f, _⟩
  have hle := intervalChromaticNumber_mono_of_isOrderedContained (⟨f⟩ : H ⊑ₒ _)
  rwa [intervalChromaticNumber_orderedCompleteMultipartite_of_pos
    (fun i ↦ Nat.mul_pos ht (hb.2.1 _))] at hle

private lemma criticalChromaticNumber_ge_of_le_parts {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {sizes : Fin k → ℕ} (hpos : ∀ i : Fin k, 0 < sizes i) :
    (r : ℝ) - 1 <
      (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber := by
  have hχB := chromaticNumber_toNat_completeMultipartite sizes hpos
  have hlt := chromaticNumber_sub_one_lt_criticalChromaticNumber
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))) (by omega)
  rw [hχB] at hlt
  have hkr : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  linarith

private lemma bddBelow_bottlegraph_set {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    BddBelow {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), H.IsBottlegraph sizes ∧
      c = (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber} :=
  ⟨(H.intervalChromaticNumber : ℝ) - 1, fun _ ⟨_, _, hb, hEq⟩ ↦
    hEq ▸ (criticalChromaticNumber_ge_of_le_parts hχ hb.intervalChromaticNumber_le hb.2.1).le⟩

/-- If `sizes` is a bottlegraph of `H` (`2 ≤ H.intervalChromaticNumber`), then
`H.orderedCriticalChromaticNumber ≤ χ_cr(sizes)`. -/
theorem orderedCriticalChromaticNumber_le_of_isBottlegraph {h k : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) {sizes : Fin k → ℕ} (hb : H.IsBottlegraph sizes) :
    H.orderedCriticalChromaticNumber ≤
      (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber :=
  csInf_le (bddBelow_bottlegraph_set hχ) ⟨k, sizes, hb, rfl⟩

/-- Upper bound `H.orderedCriticalChromaticNumber ≤ h` for every ordered graph `H` on `Fin h`
with `2 ≤ H.intervalChromaticNumber`. -/
theorem orderedCriticalChromaticNumber_le_card {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    H.orderedCriticalChromaticNumber ≤ (h : ℝ) := by
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  rw [← criticalChromaticNumber_completeMultipartite_const_one hh2]
  exact orderedCriticalChromaticNumber_le_of_isBottlegraph hχ
    (isSimpleBottlegraph_const_one (by omega) H).isBottlegraph

/-- Lower bound `χ_<(H) - 1 ≤ χ_cr^*(H)` for `2 ≤ H.intervalChromaticNumber`. -/
theorem intervalChromaticNumber_sub_one_le_orderedCriticalChromaticNumber {h : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) :
    (H.intervalChromaticNumber : ℝ) - 1 ≤ H.orderedCriticalChromaticNumber := by
  have hh1 : 1 ≤ h :=
    by have := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h)); omega
  exact le_csInf ⟨_, h, fun _ ↦ 1, (isSimpleBottlegraph_const_one hh1 H).isBottlegraph, rfl⟩
    fun _ ⟨_, _, hb, hEq⟩ ↦
      hEq ▸ (criticalChromaticNumber_ge_of_le_parts hχ hb.intervalChromaticNumber_le hb.2.1).le

/-- Order reversal preserves the bottlegraph property. -/
theorem isBottlegraph_reverseOrderedGraph_iff {h k : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} :
    (reverseOrderedGraph H).IsBottlegraph sizes ↔ H.IsBottlegraph sizes := by
  have hstep : ∀ {H' : SimpleGraph (Fin h)},
      H'.IsBottlegraph sizes → (reverseOrderedGraph H').IsBottlegraph sizes := by
    intro H' ⟨hk, hpos, hbot⟩
    refine ⟨hk, hpos, fun σ ↦ ?_⟩
    obtain ⟨t, ht, htil⟩ := hbot (Fin.revPerm.trans σ)
    obtain ⟨e, he⟩ := reverseOrderedGraph_orderedCompleteMultipartite_orderIso
      (fun i ↦ t * sizes ((Fin.revPerm.trans σ) i))
    exact ⟨t, ht, hasPerfectOrderedTiling_orderedCompleteMultipartite_congr
      (fun i ↦ by simp) (hasPerfectOrderedTiling_of_orderIso e he
        (hasPerfectOrderedTiling_reverseOrderedGraph_iff.mpr htil))⟩
  exact ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hstep h, hstep⟩

/-- Order reversal preserves `SimpleGraph.orderedCriticalChromaticNumber`. -/
theorem orderedCriticalChromaticNumber_reverseOrderedGraph {h : ℕ} (H : SimpleGraph (Fin h)) :
    (reverseOrderedGraph H).orderedCriticalChromaticNumber = H.orderedCriticalChromaticNumber := by
  simp only [orderedCriticalChromaticNumber_def, isBottlegraph_reverseOrderedGraph_iff]

end Bottlegraphs

end SimpleGraph
