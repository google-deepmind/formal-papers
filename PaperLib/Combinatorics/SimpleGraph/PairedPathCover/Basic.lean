/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases

/-!
# Basic Properties, Path Splitting, Monotonicity, and Witnesses for Paired Path Covers

This module develops foundational properties of paired $k$-to-$k$ disjoint path covers (`k`-PDPCs)
and their balanced and side-prescribed bipartite variants: symmetry, index reindexing,
isomorphism invariance, the $k = 1$ equivalence between side-prescribed and balanced coverability on
equitable bipartitions, preconnectedness and Hamiltonian laceability implications, path gluing and
splitting lemmas, monotonicity (descent from $k$ to $\ell$ under $2k \le |V|$ or $k \le |V_1|$), and
positive and sharpness witnesses on complete graphs and `pathGraph 4`.

## Main declarations

* Symmetry and isomorphism invariance: `SimpleGraph.HasPairedPathCover.symm`,
  `SimpleGraph.hasPairedPathCover_comm`, `SimpleGraph.HasPairedPathCover.comp_equiv`,
  `SimpleGraph.HasPairedPathCover.map`, `SimpleGraph.IsBipartitePairedPathCoverableWith.symm`,
  `SimpleGraph.isBipartitePairedPathCoverableWith_comm`, `SimpleGraph.Iso.*` invariance theorems,
  `SimpleGraph.isBipartitePairedPathCoverableWith_one_iff_isBalancedPairedPathCoverableWith`.
* Connectedness, laceability, and walk splitting: `SimpleGraph.IsHamiltonianConnected.preconnected`,
  `SimpleGraph.IsBalancedPairedPathCoverableWith.preconnected`,
  `SimpleGraph.IsHamiltonianLaceable.preconnected`,
  `SimpleGraph.IsBipartitePairedPathCoverableWith.preconnected_of_le`,
  `SimpleGraph.IsHamiltonianConnected.isBalancedPairedPathCoverableWith`,
  `SimpleGraph.IsHamiltonianConnected.isHamiltonianLaceable`,
  `SimpleGraph.Walk.IsPath.append_cons_of_disjoint`, `SimpleGraph.Walk.mem_support_append_cons_iff`,
  `SimpleGraph.Walk.IsPath.split_before_mem`, `SimpleGraph.Walk.IsPath.split_after_mem`,
  `SimpleGraph.Walk.IsPath.split_at_interior`.
* Monotonicity and witnesses: `SimpleGraph.IsPairedPathCoverable.mono_of_le`,
  `SimpleGraph.IsBalancedPairedPathCoverableWith.mono_of_le`,
  `SimpleGraph.IsBalancedPairedPathCoverable.mono_of_le_of_connected`,
  `SimpleGraph.IsBipartitePairedPathCoverableWith.mono_of_le`,
  `SimpleGraph.IsBipartitePairedPathCoverable.mono_of_le`, `SimpleGraph.connected_pathGraph_four`.

## References

* Anna Coleman, Gabrielle Fischberg, Charles Gong, Joshua Harrington, Tony W. H. Wong, *Paired
  $(n-1)$-to-$(n-1)$ disjoint path covers in bipartite transposition-like graphs*,
  arXiv:2402.11381 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

private lemma inter_pair_left_right {V : Type*} {V₁ V₂ : Set V} (hd : Disjoint V₁ V₂)
    {a b : V} (ha : a ∈ V₁) (hb : b ∈ V₂) :
    ({a, b} : Set V) ∩ V₁ = {a} ∧ ({a, b} : Set V) ∩ V₂ = {b} := by
  refine ⟨Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_⟩
  · simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, h⟩; exacts [rfl, absurd h (Set.disjoint_right.mp hd hb)],
      by rintro rfl; exact ⟨Or.inl rfl, ha⟩⟩
  · simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, h⟩; exacts [absurd h (Set.disjoint_left.mp hd ha), rfl],
      by rintro rfl; exact ⟨Or.inr rfl, hb⟩⟩

private lemma inter_pair_same_left {V : Type*} {V₁ V₂ : Set V} (hd : Disjoint V₁ V₂)
    {a b : V} (ha : a ∈ V₁) (hb : b ∈ V₁) :
    ({a, b} : Set V) ∩ V₁ = {a, b} ∧ ({a, b} : Set V) ∩ V₂ = ∅ :=
  ⟨Set.inter_eq_left.mpr (Set.pair_subset ha hb), Set.eq_empty_of_forall_notMem fun _ hx ↦
    Set.disjoint_left.mp hd (Set.pair_subset ha hb hx.1) hx.2⟩

section SymmetryAndIso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Reversing every path in a paired disjoint path cover reverses the endpoint tuples. -/
theorem HasPairedPathCover.symm {k : ℕ} {s t : Fin k → V}
    (h : G.HasPairedPathCover s t) : G.HasPairedPathCover t s := by
  rw [hasPairedPathCover_def] at h ⊢; rcases h with ⟨hs, ht, hst, P, hP, hdisj, hcov⟩
  refine ⟨ht, hs, fun i j ↦ (hst j i).symm, fun i ↦ (P i).reverse, fun i ↦ (hP i).reverse,
    fun i j hij x hx₁ hx₂ ↦ ?_, fun v ↦ ?_⟩
  · simp only [Walk.support_reverse, List.mem_reverse] at hx₁ hx₂; exact hdisj hij hx₁ hx₂
  · obtain ⟨i, hi⟩ := hcov v
    exact ⟨i, by simpa only [Walk.support_reverse, List.mem_reverse] using hi⟩

/-- Symmetry of `SimpleGraph.HasPairedPathCover` under swapping source and target tuples. -/
theorem hasPairedPathCover_comm {k : ℕ} (s t : Fin k → V) :
    G.HasPairedPathCover s t ↔ G.HasPairedPathCover t s :=
  ⟨HasPairedPathCover.symm, HasPairedPathCover.symm⟩

/-- Reindexing the endpoint tuples by an equivalence of `Fin k` preserves `HasPairedPathCover`. -/
theorem HasPairedPathCover.comp_equiv {k : ℕ} {s t : Fin k → V}
    (h : G.HasPairedPathCover s t) (e : Fin k ≃ Fin k) : G.HasPairedPathCover (s ∘ e) (t ∘ e) := by
  rw [hasPairedPathCover_def] at h ⊢; rcases h with ⟨hs, ht, hst, P, hP, hdisj, hcov⟩
  refine ⟨hs.comp e.injective, ht.comp e.injective, fun i j ↦ hst (e i) (e j),
    fun i ↦ P (e i), fun i ↦ hP (e i), fun i j hij ↦ hdisj (e.injective.ne hij), fun v ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcov v
  exact ⟨e.symm j, (congrArg (fun x ↦ v ∈ (P x).support) (e.apply_symm_apply j)).mpr hj⟩

/-- Pushing a paired disjoint path cover forward along a graph isomorphism. -/
theorem HasPairedPathCover.map {k : ℕ} {s t : Fin k → V}
    (h : G.HasPairedPathCover s t) (e : G ≃g H) : H.HasPairedPathCover (e ∘ s) (e ∘ t) := by
  rw [hasPairedPathCover_def] at h ⊢; rcases h with ⟨hs, ht, hst, P, hP, hdisj, hcov⟩
  refine ⟨e.injective.comp hs, e.injective.comp ht, fun i j ↦ e.injective.ne (hst i j),
    fun i ↦ (P i).map e.toHom, fun i ↦ (hP i).map e.injective, fun i j hij x hx₁ hx₂ ↦ ?_,
    fun w ↦ ?_⟩
  · simp only [Walk.support_map, List.mem_map] at hx₁ hx₂
    obtain ⟨y₁, hy₁, rfl⟩ := hx₁; obtain ⟨y₂, hy₂, heq⟩ := hx₂
    exact hdisj hij hy₁ ((e.injective heq) ▸ hy₂)
  · obtain ⟨i, hi⟩ := hcov (e.symm w)
    exact ⟨i, by rw [Walk.support_map, List.mem_map]; exact ⟨e.symm w, hi, e.apply_symm_apply w⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.HasPairedPathCover`. -/
theorem Iso.hasPairedPathCover_iff (e : G ≃g H) {k : ℕ} (s t : Fin k → V) :
    H.HasPairedPathCover (e ∘ s) (e ∘ t) ↔ G.HasPairedPathCover s t :=
  ⟨fun h ↦ by
    have h' := h.map e.symm
    rwa [show e.symm ∘ (e ∘ s) = s from funext fun i ↦ e.symm_apply_apply (s i),
      show e.symm ∘ (e ∘ t) = t from funext fun i ↦ e.symm_apply_apply (t i)] at h',
    fun h ↦ h.map e⟩

private lemma isPairedPathCoverable_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (h : G.IsPairedPathCoverable k) (e : G ≃g H) : H.IsPairedPathCoverable k := by
  rw [isPairedPathCoverable_def] at h ⊢; intro s t hs ht hst
  have hcov := (h (e.symm ∘ s) (e.symm ∘ t) (e.symm.injective.comp hs)
    (e.symm.injective.comp ht) fun i j ↦ e.symm.injective.ne (hst i j)).map e
  rwa [show e ∘ (e.symm ∘ s) = s from funext fun i ↦ e.apply_symm_apply (s i),
    show e ∘ (e.symm ∘ t) = t from funext fun i ↦ e.apply_symm_apply (t i)] at hcov

/-- Graph isomorphisms preserve `SimpleGraph.IsPairedPathCoverable`. -/
theorem Iso.isPairedPathCoverable_iff (e : G ≃g H) (k : ℕ) :
    G.IsPairedPathCoverable k ↔ H.IsPairedPathCoverable k :=
  ⟨fun h ↦ isPairedPathCoverable_map h e, fun h ↦ isPairedPathCoverable_map h e.symm⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsHamiltonianConnected`. -/
theorem Iso.isHamiltonianConnected_iff (e : G ≃g H) :
    G.IsHamiltonianConnected ↔ H.IsHamiltonianConnected :=
  by simp only [isHamiltonianConnected_def]; exact e.isPairedPathCoverable_iff 1

/-- Graph isomorphisms preserve `SimpleGraph.IsBalancedEndpoints`. -/
theorem Iso.isBalancedEndpoints_iff (e : G ≃g H) (V₁ V₂ : Set V) {k : ℕ} (s t : Fin k → V) :
    IsBalancedEndpoints (e '' V₁) (e '' V₂) (e ∘ s) (e ∘ t) ↔ IsBalancedEndpoints V₁ V₂ s t := by
  rw [isBalancedEndpoints_def, isBalancedEndpoints_def]
  simp only [Set.range_comp, ← Set.image_union, ← Set.image_inter e.injective,
    Set.ncard_image_of_injective _ e.injective]
  exact and_congr_left fun _ ↦
    ⟨fun _ ↦ Finite.of_equiv W e.toEquiv.symm, fun _ ↦ Finite.of_equiv V e.toEquiv⟩

private lemma isBalancedPairedPathCoverableWith_map {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {V₁ V₂ : Set V} {k : ℕ} (e : G ≃g H)
    (h : G.IsBalancedPairedPathCoverableWith V₁ V₂ k) :
    H.IsBalancedPairedPathCoverableWith (e '' V₁) (e '' V₂) k := by
  rw [isBalancedPairedPathCoverableWith_def] at h ⊢; rcases h with ⟨_, hBip, hdiff, hcov⟩
  refine ⟨Finite.of_equiv V e.toEquiv, (e.isFullBipartition_iff).mpr hBip,
    by simpa only [Set.ncard_image_of_injective _ e.injective] using hdiff,
    fun s' t' hs' ht' hst' hbal' ↦ ?_⟩
  have hs : e ∘ (e.symm ∘ s') = s' := funext fun i ↦ e.apply_symm_apply (s' i)
  have ht : e ∘ (e.symm ∘ t') = t' := funext fun i ↦ e.apply_symm_apply (t' i)
  have hcov' := (hcov (e.symm ∘ s') (e.symm ∘ t') (e.symm.injective.comp hs')
    (e.symm.injective.comp ht') (fun i j ↦ e.symm.injective.ne (hst' i j)) (by
      rw [← e.isBalancedEndpoints_iff, hs, ht]; exact hbal')).map e
  rwa [hs, ht] at hcov'

/-- Graph isomorphisms preserve `SimpleGraph.IsBalancedPairedPathCoverableWith`. -/
theorem Iso.isBalancedPairedPathCoverableWith_iff (e : G ≃g H) (V₁ V₂ : Set V) (k : ℕ) :
    H.IsBalancedPairedPathCoverableWith (e '' V₁) (e '' V₂) k ↔
      G.IsBalancedPairedPathCoverableWith V₁ V₂ k :=
  ⟨fun h ↦ by simpa only [Set.image_image, e.symm_apply_apply, Set.image_id'] using
    isBalancedPairedPathCoverableWith_map e.symm h, isBalancedPairedPathCoverableWith_map e⟩

private lemma isBalancedPairedPathCoverable_map {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (h : G.IsBalancedPairedPathCoverable k) (e : G ≃g H) :
    H.IsBalancedPairedPathCoverable k := by
  rw [isBalancedPairedPathCoverable_def] at h ⊢; obtain ⟨V₁, V₂, hW⟩ := h
  exact ⟨e '' V₁, e '' V₂, (e.isBalancedPairedPathCoverableWith_iff V₁ V₂ k).mpr hW⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsBalancedPairedPathCoverable`. -/
theorem Iso.isBalancedPairedPathCoverable_iff (e : G ≃g H) (k : ℕ) :
    G.IsBalancedPairedPathCoverable k ↔ H.IsBalancedPairedPathCoverable k :=
  ⟨fun h ↦ isBalancedPairedPathCoverable_map h e,
    fun h ↦ isBalancedPairedPathCoverable_map h e.symm⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsHamiltonianLaceable`. -/
theorem Iso.isHamiltonianLaceable_iff (e : G ≃g H) :
    G.IsHamiltonianLaceable ↔ H.IsHamiltonianLaceable := by
  simp only [isHamiltonianLaceable_def]; exact e.isBalancedPairedPathCoverable_iff 1

/-- Reversing the two color classes preserves `SimpleGraph.IsBipartitePairedPathCoverableWith`. -/
theorem IsBipartitePairedPathCoverableWith.symm {V₁ V₂ : Set V} {k : ℕ}
    (h : G.IsBipartitePairedPathCoverableWith V₁ V₂ k) :
    G.IsBipartitePairedPathCoverableWith V₂ V₁ k := by
  rw [isBipartitePairedPathCoverableWith_def] at h ⊢
  exact ⟨h.1.symm, fun s t hs ht hsV₂ htV₁ ↦ (h.2 t s ht hs htV₁ hsV₂).symm⟩

/-- Symmetry of `SimpleGraph.IsBipartitePairedPathCoverableWith` in its two color classes. -/
theorem isBipartitePairedPathCoverableWith_comm (V₁ V₂ : Set V) (k : ℕ) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ k ↔ G.IsBipartitePairedPathCoverableWith V₂ V₁ k :=
  ⟨IsBipartitePairedPathCoverableWith.symm, IsBipartitePairedPathCoverableWith.symm⟩

private lemma isBipartitePairedPathCoverableWith_map {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {V₁ V₂ : Set V} {k : ℕ} (e : G ≃g H)
    (h : G.IsBipartitePairedPathCoverableWith V₁ V₂ k) :
    H.IsBipartitePairedPathCoverableWith (e '' V₁) (e '' V₂) k := by
  rw [isBipartitePairedPathCoverableWith_def] at h ⊢
  refine ⟨(e.isFullBipartition_iff).mpr h.1, fun s' t' hs' ht' hsV₁ htV₂ ↦ ?_⟩
  have hs₁ : ∀ i, (e.symm ∘ s') i ∈ V₁ := fun i ↦ by
    obtain ⟨x, hx, hxe⟩ := hsV₁ i; rw [Function.comp_apply, e.symm_apply_eq.mpr hxe.symm]; exact hx
  have ht₂ : ∀ i, (e.symm ∘ t') i ∈ V₂ := fun i ↦ by
    obtain ⟨x, hx, hxe⟩ := htV₂ i; rw [Function.comp_apply, e.symm_apply_eq.mpr hxe.symm]; exact hx
  have hcov' := (h.2 (e.symm ∘ s') (e.symm ∘ t') (e.symm.injective.comp hs')
    (e.symm.injective.comp ht') hs₁ ht₂).map e
  rwa [show e ∘ (e.symm ∘ s') = s' from funext fun i ↦ e.apply_symm_apply (s' i),
    show e ∘ (e.symm ∘ t') = t' from funext fun i ↦ e.apply_symm_apply (t' i)] at hcov'

/-- Graph isomorphisms preserve `SimpleGraph.IsBipartitePairedPathCoverableWith`. -/
theorem Iso.isBipartitePairedPathCoverableWith_iff (e : G ≃g H) (V₁ V₂ : Set V) (k : ℕ) :
    H.IsBipartitePairedPathCoverableWith (e '' V₁) (e '' V₂) k ↔
      G.IsBipartitePairedPathCoverableWith V₁ V₂ k :=
  ⟨fun h ↦ by simpa only [Set.image_image, e.symm_apply_apply, Set.image_id'] using
    isBipartitePairedPathCoverableWith_map e.symm h, isBipartitePairedPathCoverableWith_map e⟩

private lemma isBipartitePairedPathCoverable_map {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (h : G.IsBipartitePairedPathCoverable k) (e : G ≃g H) :
    H.IsBipartitePairedPathCoverable k := by
  rw [isBipartitePairedPathCoverable_def] at h ⊢; obtain ⟨V₁, V₂, hEq, hBip⟩ := h
  exact ⟨e '' V₁, e '' V₂, (e.isEquitableBipartition_iff).mpr hEq,
    (e.isBipartitePairedPathCoverableWith_iff V₁ V₂ k).mpr hBip⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsBipartitePairedPathCoverable`. -/
theorem Iso.isBipartitePairedPathCoverable_iff (e : G ≃g H) (k : ℕ) :
    G.IsBipartitePairedPathCoverable k ↔ H.IsBipartitePairedPathCoverable k :=
  ⟨fun h ↦ isBipartitePairedPathCoverable_map h e,
    fun h ↦ isBipartitePairedPathCoverable_map h e.symm⟩

/-- On an equitable bipartition, side-prescribed `1`-to-`1` paired path coverability coincides
with balanced `1`-to-`1` paired path coverability. -/
theorem isBipartitePairedPathCoverableWith_one_iff_isBalancedPairedPathCoverableWith
    {V₁ V₂ : Set V} (hEq : G.IsEquitableBipartition V₁ V₂) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ 1 ↔ G.IsBalancedPairedPathCoverableWith V₁ V₂ 1 := by
  have : Finite V := hEq.finite; have hBip : G.IsFullBipartition V₁ V₂ := hEq.isFullBipartition
  have hrange : ∀ f : Fin 1 → V, Set.range f = {f 0} := fun f ↦ Set.ext fun x ↦
    ⟨fun ⟨i, hi⟩ ↦ by rw [Subsingleton.elim i 0] at hi; exact hi.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
  constructor
  · intro h
    rw [isBipartitePairedPathCoverableWith_def] at h; rw [isBalancedPairedPathCoverableWith_def]
    refine ⟨hEq.finite, hBip, by rw [hEq.ncard_eq, sub_self, Int.natAbs_zero]; exact Nat.zero_le 1,
      fun s t hs ht hst hbal ↦ ?_⟩
    have hcard := (hEq.isBalancedEndpoints_iff s t).mp hbal; have hst0 : s 0 ≠ t 0 := hst 0 0
    rw [hrange s, hrange t, Set.singleton_union] at hcard
    rcases hBip.mem_or_mem (s 0) with hs1 | hs2 <;> rcases hBip.mem_or_mem (t 0) with ht1 | ht2
    · obtain ⟨h1, h2⟩ := inter_pair_same_left hBip.disjoint hs1 ht1
      rw [h1, h2, Set.ncard_pair hst0, Set.ncard_empty] at hcard; omega
    · exact h.2 s t hs ht (fun i ↦ (Subsingleton.elim i 0).symm ▸ hs1)
        (fun i ↦ (Subsingleton.elim i 0).symm ▸ ht2)
    · exact (h.2 t s ht hs (fun i ↦ (Subsingleton.elim i 0).symm ▸ ht1)
        (fun i ↦ (Subsingleton.elim i 0).symm ▸ hs2)).symm
    · obtain ⟨h1, h2⟩ := inter_pair_same_left hBip.disjoint.symm hs2 ht2
      rw [h1, h2, Set.ncard_pair hst0, Set.ncard_empty] at hcard; omega
  · intro h
    rw [isBalancedPairedPathCoverableWith_def] at h; rw [isBipartitePairedPathCoverableWith_def]
    refine ⟨hBip, fun s t hs ht hsV₁ htV₂ ↦ h.2.2.2 s t hs ht
      (fun i j hij ↦ Set.disjoint_left.mp hBip.disjoint (hsV₁ i) (hij ▸ htV₂ j)) ?_⟩
    rw [hEq.isBalancedEndpoints_iff, hrange s, hrange t, Set.singleton_union]
    obtain ⟨h1, h2⟩ := inter_pair_left_right hBip.disjoint (hsV₁ 0) (htV₂ 0)
    rw [h1, h2, Set.ncard_singleton, Set.ncard_singleton]

end SymmetryAndIso

section ConnectednessAndLaceability

variable {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V}

/-- Every Hamiltonian-connected graph is preconnected. -/
theorem IsHamiltonianConnected.preconnected (h : G.IsHamiltonianConnected) : G.Preconnected := by
  rw [isHamiltonianConnected_iff] at h; intro u v
  by_cases huv : u = v
  · exact huv ▸ Reachable.refl u
  · obtain ⟨p, _, _⟩ := h u v huv; exact p.reachable

/-- Every nonempty Hamiltonian-connected graph is connected. -/
theorem IsHamiltonianConnected.connected_of_nonempty [Nonempty V]
    (h : G.IsHamiltonianConnected) : G.Connected := ⟨h.preconnected⟩

/-- A bipartite graph admitting balanced $1$-to-$1$ paired path coverability is preconnected. -/
theorem IsBalancedPairedPathCoverableWith.preconnected {V₁ V₂ : Set V}
    (h : G.IsBalancedPairedPathCoverableWith V₁ V₂ 1) : G.Preconnected := by
  have hfin : Finite V := h.finite; have hBip : G.IsFullBipartition V₁ V₂ := h.isFullBipartition
  have hdiff : Int.natAbs ((V₁.ncard : ℤ) - (V₂.ncard : ℤ)) ≤ 1 := h.natAbs_sub_le
  rw [isBalancedPairedPathCoverableWith_def] at h
  by_cases hcard : Nat.card V ≤ 1
  · have : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hcard
    exact Preconnected.of_subsingleton
  · have hsum : V₁.ncard + V₂.ncard = Nat.card V := by
      rw [← Set.ncard_union_eq hBip.disjoint (Set.toFinite V₁) (Set.toFinite V₂),
        hBip.union_eq, Set.ncard_univ]
    have hrange : ∀ a : V, Set.range (fun _ : Fin 1 ↦ a) = {a} := fun a ↦
      Set.ext fun z ↦ ⟨fun ⟨_, hz⟩ ↦ hz.symm, fun hz ↦ ⟨0, hz.symm⟩⟩
    have hxy : ∃ x y : V,
        x ≠ y ∧ IsBalancedEndpoints V₁ V₂ (k := 1) (fun _ ↦ x) (fun _ ↦ y) := by
      rcases (by omega : (V₁.ncard : ℤ) - (V₂.ncard : ℤ) = 0 ∨
          (V₁.ncard : ℤ) - (V₂.ncard : ℤ) = 1 ∨ (V₁.ncard : ℤ) - (V₂.ncard : ℤ) = -1) with
          h0 | h1 | hm1
      · obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite V₁)).mp (by omega : 0 < V₁.ncard)
        obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite V₂)).mp (by omega : 0 < V₂.ncard)
        obtain ⟨hi1, hi2⟩ := inter_pair_left_right hBip.disjoint hx hy
        refine ⟨x, y, fun heq ↦ Set.disjoint_left.mp hBip.disjoint hx (heq ▸ hy), hfin, ?_⟩
        rw [hrange x, hrange y, Set.singleton_union, hi1, hi2, Set.ncard_singleton,
          Set.ncard_singleton]; omega
      · obtain ⟨x, y, hx, hy, hne⟩ :=
          (Set.one_lt_ncard_iff (Set.toFinite V₁)).mp (by omega : 1 < V₁.ncard)
        obtain ⟨hi1, hi2⟩ := inter_pair_same_left hBip.disjoint hx hy
        refine ⟨x, y, hne, hfin, ?_⟩
        rw [hrange x, hrange y, Set.singleton_union, hi1, hi2, Set.ncard_pair hne, Set.ncard_empty]
        omega
      · obtain ⟨x, y, hx, hy, hne⟩ :=
          (Set.one_lt_ncard_iff (Set.toFinite V₂)).mp (by omega : 1 < V₂.ncard)
        obtain ⟨hi2, hi1⟩ := inter_pair_same_left hBip.disjoint.symm hx hy
        refine ⟨x, y, hne, hfin, ?_⟩
        rw [hrange x, hrange y, Set.singleton_union, hi1, hi2, Set.ncard_empty, Set.ncard_pair hne]
        omega
    obtain ⟨x, y, hne, hbal⟩ := hxy
    have hcov := h.2.2.2 (fun _ ↦ x) (fun _ ↦ y) (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _) (fun _ _ ↦ hne) hbal
    rw [hasPairedPathCover_def] at hcov; rcases hcov with ⟨_, _, _, P, _, _, hsupp⟩
    intro u v; obtain ⟨i, hi⟩ := hsupp u; obtain ⟨j, hj⟩ := hsupp v
    rw [Subsingleton.elim i 0] at hi; rw [Subsingleton.elim j 0] at hj
    exact Walk.reachable_of_mem_support hi hj

/-- Every Hamiltonian-laceable graph is preconnected. -/
theorem IsHamiltonianLaceable.preconnected (h : G.IsHamiltonianLaceable) : G.Preconnected := by
  rw [isHamiltonianLaceable_def, isBalancedPairedPathCoverable_def] at h
  exact h.choose_spec.choose_spec.preconnected

/-- On an equitable bipartition `(V₁, V₂)` with `1 ≤ k ≤ V₁.ncard`, side-prescribed `k`-PDPC
coverability implies preconnectedness. -/
theorem IsBipartitePairedPathCoverableWith.preconnected_of_le {V₁ V₂ : Set V} {k : ℕ}
    (h : G.IsBipartitePairedPathCoverableWith V₁ V₂ k) (hk : 1 ≤ k)
    (hEq : G.IsEquitableBipartition V₁ V₂) (hle : k ≤ V₁.ncard) : G.Preconnected := by
  have : Finite V := hEq.finite; have hBip : G.IsFullBipartition V₁ V₂ := hEq.isFullBipartition
  rw [isBipartitePairedPathCoverableWith_def] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hemb : ∀ {A : Set V} {z : V}, z ∈ A → m + 1 ≤ A.ncard →
      ∃ f : Fin m ↪ ↥(A \ {z}), (Fin.cases z (fun j ↦ (f j).val) : Fin (m + 1) → V).Injective := by
    intro A z hz hA
    have hc : Fintype.card (Fin m) ≤ (A \ {z}).ncard := by
      rw [Fintype.card_fin, Set.ncard_sdiff_singleton_of_mem hz]; omega
    have : Fintype ↥(A \ {z}) := Fintype.ofFinite _
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hc
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨f, fun i j hij ↦ ?_⟩; induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => rfl | succ j => exact absurd hij.symm (f j).property.2
    | succ i => induction j using Fin.cases with
      | zero => exact absurd hij (f i).property.2
      | succ j => exact congrArg Fin.succ (f.injective (Subtype.ext hij))
  have hreach : ∀ x ∈ V₁, ∀ y ∈ V₂, G.Reachable x y := fun x hx y hy ↦ by
    obtain ⟨f₁, hf₁⟩ := hemb hx hle; obtain ⟨f₂, hf₂⟩ := hemb hy (hEq.ncard_eq ▸ hle)
    have hcov := h.2 _ _ hf₁ hf₂
      (Fin.cases hx fun j ↦ (f₁ j).property.1) (Fin.cases hy fun j ↦ (f₂ j).property.1)
    rw [hasPairedPathCover_def] at hcov; rcases hcov with ⟨_, _, _, P, _, _, _⟩
    exact (P 0).reachable
  obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite V₁)).mp (by omega : 0 < V₁.ncard)
  obtain ⟨y₀, hy₀⟩ := (Set.ncard_pos (Set.toFinite V₂)).mp (by rw [← hEq.ncard_eq]; omega)
  intro u v; rcases hBip.mem_or_mem u with hu1 | hu2 <;> rcases hBip.mem_or_mem v with hv1 | hv2
  exacts [(hreach u hu1 y₀ hy₀).trans (hreach v hv1 y₀ hy₀).symm, hreach u hu1 v hv2,
    (hreach v hv1 u hu2).symm, (hreach x₀ hx₀ u hu2).symm.trans (hreach x₀ hx₀ v hv2)]

/-- Every Hamiltonian-connected graph equipped with a bipartition `(V₁, V₂)` is balanced
paired $1$-to-$1$ path coverable with respect to `(V₁, V₂)`. -/
theorem IsHamiltonianConnected.isBalancedPairedPathCoverableWith {V₁ V₂ : Set V}
    (h : G.IsHamiltonianConnected) (hBip : G.IsFullBipartition V₁ V₂) :
    G.IsBalancedPairedPathCoverableWith V₁ V₂ 1 := by
  rw [isHamiltonianConnected_def, isPairedPathCoverable_def] at h
  have hfin_diff : Finite V ∧ Int.natAbs ((V₁.ncard : ℤ) - (V₂.ncard : ℤ)) ≤ 1 := by
    by_cases hsub : Subsingleton V
    · have hle1 : ∀ A : Set V, A.ncard ≤ 1 := fun A ↦
        (Set.ncard_le_ncard (Set.subset_univ A) Set.finite_univ).trans
          ((Set.ncard_univ V).symm ▸ Finite.card_le_one_iff_subsingleton.mpr hsub)
      have h1 := hle1 V₁; have h2 := hle1 V₂; exact ⟨Finite.of_subsingleton, by omega⟩
    · obtain ⟨u, v, huv⟩ := nontrivial_iff.mp (not_subsingleton_iff_nontrivial.mp hsub)
      have hcov := h (fun _ ↦ u) (fun _ ↦ v) (Function.injective_of_subsingleton _)
        (Function.injective_of_subsingleton _) fun _ _ ↦ huv
      exact ⟨hcov.finite, hcov.natAbs_sub_le hBip⟩
  rw [isBalancedPairedPathCoverableWith_def]
  exact ⟨hfin_diff.1, hBip, hfin_diff.2, fun s t hs ht hst _ ↦ h s t hs ht hst⟩

/-- Every bipartite Hamiltonian-connected graph is Hamiltonian-laceable. -/
theorem IsHamiltonianConnected.isHamiltonianLaceable
    (h : G.IsHamiltonianConnected) (hb : G.IsBipartite) : G.IsHamiltonianLaceable := by
  obtain ⟨V₁, V₂, hBip⟩ := hb.exists_isFullBipartition
  exact ⟨V₁, V₂, h.isBalancedPairedPathCoverableWith hBip⟩

end ConnectednessAndLaceability

section WalkGluingAndSplitting

variable {V : Type*} {G : SimpleGraph V}

/-- Concatenating two vertex-disjoint simple paths across an edge `G.Adj b c` yields a simple
path. -/
theorem Walk.IsPath.append_cons_of_disjoint {a b c d : V} {p : G.Walk a b}
    {q : G.Walk c d} (hp : p.IsPath) (hq : q.IsPath) (hadj : G.Adj b c)
    (hdisj : p.support.Disjoint q.support) : (p.append (.cons hadj q)).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append']
  exact ⟨hp.support_nodup, hq.support_nodup, hdisj⟩

/-- Vertex membership in the support of `p.append (.cons hadj q)`. -/
theorem Walk.mem_support_append_cons_iff {a b c d : V} (p : G.Walk a b) (hadj : G.Adj b c)
    (q : G.Walk c d) {v : V} :
    v ∈ (p.append (.cons hadj q)).support ↔ v ∈ p.support ∨ v ∈ q.support := by
  rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append]

/-- Split a path `p : G.Walk a b` immediately before any non-initial vertex `x ∈ p.support`. -/
theorem Walk.IsPath.split_before_mem {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (hxa : x ≠ a) :
    ∃ (y : V) (hyx : G.Adj y x) (p₁ : G.Walk a y) (p₂ : G.Walk x b),
      p = p₁.append (.cons hyx p₂) ∧ p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support ∧
        ∀ v : V, v ∈ p.support ↔ v ∈ p₁.support ∨ v ∈ p₂.support := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; exact absurd hx hxa
  | @cons a b' b hab' q ih =>
    have hxq : x ∈ q.support := by
      simp only [Walk.support_cons, List.mem_cons] at hx; exact hx.resolve_left hxa
    have haq : a ∉ q.support := ((Walk.cons_isPath_iff hab' q).mp hp).2
    by_cases hxb' : x = b'
    · subst hxb'
      exact ⟨a, hab', Walk.nil, q, rfl, Walk.IsPath.nil, hp.of_cons,
        by simpa [Walk.support_nil] using haq,
        fun v ↦ by simp [Walk.support_cons, Walk.support_nil]⟩
    · obtain ⟨y, hyx, p₁', p₂, hqeq, hp₁', hp₂, hdisj', hsupp'⟩ := ih hp.of_cons hxq hxb'
      have hap₁' : a ∉ p₁'.support := fun ha ↦ haq ((hsupp' a).mpr (Or.inl ha))
      have hap₂ : a ∉ p₂.support := fun ha ↦ haq ((hsupp' a).mpr (Or.inr ha))
      refine ⟨y, hyx, Walk.cons hab' p₁', p₂, by rw [hqeq, Walk.cons_append], hp₁'.cons hap₁',
        hp₂, fun v hv₁ hv₂ ↦ ?_,
        fun v ↦ by simp only [Walk.support_cons, List.mem_cons, hsupp', or_assoc]⟩
      simp only [Walk.support_cons, List.mem_cons] at hv₁
      exact hv₁.elim (fun h ↦ hap₂ (h ▸ hv₂)) (fun h ↦ hdisj' h hv₂)

/-- Split a path `p : G.Walk a b` immediately after any non-terminal vertex `x ∈ p.support`. -/
theorem Walk.IsPath.split_after_mem {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (hxb : x ≠ b) :
    ∃ (z : V) (hxz : G.Adj x z) (p₁ : G.Walk a x) (p₂ : G.Walk z b),
      p = p₁.append (.cons hxz p₂) ∧ p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support ∧
        ∀ v : V, v ∈ p.support ↔ v ∈ p₁.support ∨ v ∈ p₂.support := by
  have hxrev : x ∈ p.reverse.support := by
    simpa only [Walk.support_reverse, List.mem_reverse] using hx
  obtain ⟨z, hzx, q₁, q₂, hrev, hq₁, hq₂, hdisj, hsupp⟩ := hp.reverse.split_before_mem hxrev hxb
  refine ⟨z, hzx.symm, q₂.reverse, q₁.reverse, ?_, hq₂.reverse, hq₁.reverse, fun v hv₁ hv₂ ↦ ?_,
    fun v ↦ ?_⟩
  · have h := congrArg Walk.reverse hrev
    rwa [Walk.reverse_reverse, Walk.reverse_append, Walk.reverse_cons, ← Walk.append_assoc,
      Walk.cons_nil_append] at h
  · simp only [Walk.support_reverse, List.mem_reverse] at hv₁ hv₂; exact hdisj hv₂ hv₁
  · have hv := hsupp v; simp only [Walk.support_reverse, List.mem_reverse] at hv ⊢; tauto

/-- Split a path `p : G.Walk a b` at any interior vertex `x ∈ p.support` (`x ≠ a`, `x ≠ b`) into
the adjacent predecessor `y`, successor `z`, and disjoint subpaths `p₁ : G.Walk a y` and
`p₂ : G.Walk z b` avoiding `x`. -/
theorem Walk.IsPath.split_at_interior {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    ∃ (y z : V) (_ : G.Adj y x) (_ : G.Adj x z) (p₁ : G.Walk a y) (p₂ : G.Walk z b),
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support ∧
        x ∉ p₁.support ∧ x ∉ p₂.support ∧
        ∀ v : V, v ∈ p.support ↔ v = x ∨ v ∈ p₁.support ∨ v ∈ p₂.support := by
  obtain ⟨y, hyx, p₁, q, -, hp₁, hq, hdisj, hsupp⟩ := hp.split_before_mem hx hxa
  cases q with
  | nil => exact absurd rfl hxb
  | @cons _ z _ hxz p₂ =>
    refine ⟨y, z, hyx, hxz, p₁, p₂, hp₁, hq.of_cons,
      fun v hv₁ hv₂ ↦ hdisj hv₁ (by simp [Walk.support_cons, hv₂]),
      fun hx₁ ↦ hdisj hx₁ (Walk.start_mem_support _),
      ((Walk.cons_isPath_iff hxz p₂).mp hq).2,
      fun v ↦ by rw [hsupp v, Walk.support_cons, List.mem_cons]; tauto⟩

end WalkGluingAndSplitting

section Monotonicity

variable {V : Type*} {G : SimpleGraph V}

private lemma injective_snoc {V : Type*} {k : ℕ} {f : Fin k → V} (hf : f.Injective)
    {x : V} (hx : x ∉ Set.range f) : (Fin.snoc f x : Fin (k + 1) → V).Injective := by
  intro i j hij; induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => rfl
    | cast j => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd ⟨j, hij.symm⟩ hx
  | cast i => induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact absurd ⟨i, hij⟩ hx
    | cast j => simp only [Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hf hij)

private lemma injective_update {V : Type*} {k : ℕ} {t : Fin k → V} (ht : t.Injective)
    (i₀ : Fin k) {u : V} (hu : u ∉ Set.range t) : (Function.update t i₀ u).Injective := by
  intro i j hij; by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;>
    simp only [Function.update_apply, hi, ↓reduceIte, hj] at hij
  exacts [hi.trans hj.symm, absurd ⟨j, hij.symm⟩ hu, absurd ⟨i, hij⟩ hu, ht hij]

private lemma notMem_range_update {V : Type*} {k : ℕ} {t : Fin k → V} (ht : t.Injective)
    (i₀ : Fin k) {u : V} (hu : u ∉ Set.range t) : t i₀ ∉ Set.range (Function.update t i₀ u) := by
  rintro ⟨j, hj⟩; by_cases hji : j = i₀ <;> simp only [Function.update_apply, hji, ↓reduceIte] at hj
  · exact hu ⟨i₀, hj.symm⟩
  · exact hji (ht hj)

private lemma range_snoc {V : Type*} {k : ℕ} (f : Fin k → V) (x : V) :
    Set.range (Fin.snoc f x : Fin (k + 1) → V) = insert x (Set.range f) := by
  ext v; simp only [Set.mem_range, Set.mem_insert_iff]; constructor
  · rintro ⟨i, rfl⟩; induction i using Fin.lastCases with
    | last => exact Or.inl (by simp only [Fin.snoc_last])
    | cast j => exact Or.inr ⟨j, by simp only [Fin.snoc_castSucc]⟩
  · rintro (rfl | ⟨j, rfl⟩)
    exacts [⟨Fin.last k, by simp only [Fin.snoc_last]⟩,
      ⟨j.castSucc, by simp only [Fin.snoc_castSucc]⟩]

private lemma range_snoc_update {V : Type*} {k : ℕ} (t : Fin k → V) (i₀ : Fin k) (u : V) :
    Set.range (Fin.snoc (Function.update t i₀ u) (t i₀) : Fin (k + 1) → V) =
      insert u (Set.range t) := by
  rw [range_snoc]; ext v; simp only [Set.mem_insert_iff, Set.mem_range]; constructor
  · rintro (rfl | ⟨j, hj⟩)
    · exact Or.inr ⟨i₀, rfl⟩
    · by_cases hji : j = i₀ <;> simp only [Function.update_apply, hji, ↓reduceIte] at hj
      exacts [Or.inl hj.symm, Or.inr ⟨j, hj⟩]
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inr ⟨i₀, by simp only [Function.update_apply, ↓reduceIte]⟩
    · by_cases hji : j = i₀
      exacts [Or.inl (congrArg t hji),
        Or.inr ⟨j, by simp only [Function.update_apply, hji, ↓reduceIte]⟩]

private lemma disjoint_of_range_insert {V : Type*} {k m : ℕ} {s t : Fin k → V}
    {f₁ f₂ : Fin m → V} {v u : V} (hst : ∀ i j, s i ≠ t j) (hvu : v ≠ u)
    (hv : v ∉ Set.range t) (hu : u ∉ Set.range s) (hf₁ : Set.range f₁ ⊆ insert v (Set.range s))
    (hf₂ : Set.range f₂ ⊆ insert u (Set.range t)) : ∀ i j, f₁ i ≠ f₂ j := by
  intro i j hEq; have hi := hf₁ ⟨i, rfl⟩; have hj := hf₂ ⟨j, rfl⟩; rw [hEq] at hi
  rcases hi with h1 | ⟨a, ha⟩ <;> rcases hj with h2 | ⟨b, hb⟩
  exacts [hvu (h1.symm.trans h2), hv (h1 ▸ ⟨b, hb⟩), hu (h2 ▸ ⟨a, ha⟩), hst a b (ha.trans hb.symm)]

private lemma ncard_range_union_range {V : Type*} {k : ℕ} {s t : Fin k → V}
    (hs : s.Injective) (ht : t.Injective) (hst : ∀ i j, s i ≠ t j) :
    (Set.range s ∪ Set.range t).ncard = 2 * k := by
  have hd : Disjoint (Set.range s) (Set.range t) :=
    Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ hst i j (hi.trans hj.symm)
  rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective hs, Set.ncard_range_of_injective ht, Nat.card_fin, two_mul]

private lemma exists_mem_sdiff_of_inter_lt {V : Type*} [Finite V] {A S : Set V}
    (h : (A ∩ S).ncard < A.ncard) : ∃ x ∈ A, x ∉ S := by
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A S (Set.toFinite A)
  exact (Set.ncard_pos (Set.toFinite (A \ S))).mp (by omega)

private lemma nat_descend {P : ℕ → Prop} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hstep : ∀ m, 1 ≤ m → m + 1 ≤ k → P (m + 1) → P m) (hk : P k) : P ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓk; clear hℓk; induction d with
  | zero => simpa using hk
  | succ d ih =>
    exact ih (fun m hm hmk ↦ hstep m hm (by omega)) (hstep (ℓ + d) (by omega) (by omega) hk)

private lemma exists_adj_of_hasPairedPathCover_snoc {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {s t : Fin k → V} {x₀ y₀ : V} (hne : x₀ ≠ y₀)
    (hcov : G.HasPairedPathCover (Fin.snoc s x₀ : Fin (k + 1) → V)
      (Fin.snoc t y₀ : Fin (k + 1) → V)) :
    ∃ z : V, G.Adj x₀ z ∧ z ∉ Set.range s ∧ z ∉ Set.range t := by
  rw [hasPairedPathCover_def] at hcov; rcases hcov with ⟨_, _, _, P, _, hdisj, _⟩
  let s₀ : Fin (k + 1) → V := Fin.snoc s x₀; let t₀ : Fin (k + 1) → V := Fin.snoc t y₀
  have hxlast : s₀ (Fin.last k) = x₀ := by simp only [s₀, Fin.snoc_last]
  have hylast : t₀ (Fin.last k) = y₀ := by simp only [t₀, Fin.snoc_last]
  generalize hq_eq : (P (Fin.last k)).copy hxlast hylast = q
  cases q with
  | nil => exact absurd rfl hne
  | @cons _ z _ hadj q' =>
    have hzP : z ∈ (P (Fin.last k)).support := by
      have hz' : z ∈ ((P (Fin.last k)).copy hxlast hylast).support := by
        rw [hq_eq, Walk.support_cons, List.mem_cons]; exact Or.inr (Walk.start_mem_support q')
      simpa only [Walk.support_copy] using hz'
    refine ⟨z, hadj, fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · have hm : s₀ i.castSucc ∈ (P i.castSucc).support := Walk.start_mem_support _
      rw [show s₀ i.castSucc = s i from by simp only [s₀, Fin.snoc_castSucc], hi] at hm
      exact hdisj (Fin.castSucc_ne_last i) hm hzP
    · have hm : t₀ i.castSucc ∈ (P i.castSucc).support := Walk.end_mem_support _
      rw [show t₀ i.castSucc = t i from by simp only [t₀, Fin.snoc_castSucc], hi] at hm
      exact hdisj (Fin.castSucc_ne_last i) hm hzP

private lemma hasPairedPathCover_of_snoc_splice {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → V} {u v : V} (hadj : G.Adj u v)
    (hcov : G.HasPairedPathCover (Fin.snoc s v : Fin (k + 1) → V)
      (Fin.snoc (Function.update t ⟨0, hk⟩ u) (t ⟨0, hk⟩) : Fin (k + 1) → V)) :
    G.HasPairedPathCover s t := by
  rw [hasPairedPathCover_def] at hcov ⊢; rcases hcov with ⟨hs', ht', hst', P', hP', hdisj', hcov'⟩
  let i₀ : Fin k := ⟨0, hk⟩; let s' : Fin (k + 1) → V := Fin.snoc s v
  let t' : Fin (k + 1) → V := Fin.snoc (Function.update t i₀ u) (t i₀)
  let idx : Fin k → Fin (k + 1) := fun i ↦ if i = i₀ then Fin.last k else i.castSucc
  have hidx_t : ∀ i, t' (idx i) = t i := fun i ↦ by by_cases hi : i = i₀ <;>
    simp only [t', idx, hi, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, Function.update_apply]
  have hidx_inj : idx.Injective := fun i j hij ↦ by
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp only [idx, hi, ↓reduceIte, hj] at hij
    exacts [hi.trans hj.symm, absurd hij.symm (Fin.castSucc_ne_last j),
      absurd hij (Fin.castSucc_ne_last i), Fin.castSucc_injective k hij]
  have hs : s.Injective := fun i j hij ↦
    Fin.castSucc_injective k <| hs' <| by simpa only [s', Fin.snoc_castSucc] using hij
  have ht : t.Injective := fun i j hij ↦
    hidx_inj <| ht' <| show t' (idx i) = t' (idx j) by rw [hidx_t, hidx_t, hij]
  have hst : ∀ i j, s i ≠ t j := fun i j ↦ by
    rw [show s i = s' i.castSucc from by simp only [s', Fin.snoc_castSucc], ← hidx_t j]
    exact hst' i.castSucc (idx j)
  have hs_cast : ∀ i : Fin k, s' i.castSucc = s i := fun i ↦ by simp only [s', Fin.snoc_castSucc]
  have ht0_end : t' i₀.castSucc = u := by
    simp only [t', Fin.snoc_castSucc, Function.update_apply, ↓reduceIte]
  have hslast : s' (Fin.last k) = v := by simp only [s', Fin.snoc_last]
  have htlast : t' (Fin.last k) = t i₀ := by simp only [t', Fin.snoc_last]
  let P₀ : G.Walk (s i₀) (t i₀) := ((P' i₀.castSucc).copy (hs_cast i₀) ht0_end).append
    (.cons hadj ((P' (Fin.last k)).copy hslast htlast))
  let P : ∀ i : Fin k, G.Walk (s i) (t i) := fun i ↦
    if hi : i = i₀ then P₀.copy (by subst hi; rfl) (by subst hi; rfl)
    else (P' i.castSucc).copy (hs_cast i) (by
      simp only [Fin.snoc_castSucc, Function.update_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h hi)
  have hsupp₀ : ∀ i (hi : i = i₀) (w : V), w ∈ (P i).support ↔
      w ∈ (P' i₀.castSucc).support ∨ w ∈ (P' (Fin.last k)).support := fun i hi w ↦ by
    simp only [P, P₀, hi, ↓reduceDIte, Walk.support_copy, Walk.mem_support_append_cons_iff]
  have hsupp_ne : ∀ i (hi : i ≠ i₀) (w : V), w ∈ (P i).support ↔ w ∈ (P' i.castSucc).support :=
    fun i hi w ↦ by simp only [P, hi, ↓reduceDIte, Walk.support_copy]
  refine ⟨hs, ht, hst, P, fun i ↦ ?_, fun i j hij w hw₁ hw₂ ↦ ?_, fun w ↦ ?_⟩
  · by_cases hi : i = i₀
    · simp only [P, P₀, hi, ↓reduceDIte, Walk.isPath_copy]
      exact Walk.IsPath.append_cons_of_disjoint
        (by simpa only [Walk.isPath_copy] using hP' i₀.castSucc)
        (by simpa only [Walk.isPath_copy] using hP' (Fin.last k)) hadj
        (by simpa only [Walk.support_copy] using hdisj' (Fin.castSucc_ne_last i₀))
    · simp only [P, hi, ↓reduceDIte, Walk.isPath_copy]; exact hP' i.castSucc
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact absurd (hi.trans hj.symm) hij
    · rw [hsupp₀ i hi w] at hw₁; rw [hsupp_ne j hj w] at hw₂
      exact hw₁.elim (hdisj' (fun h ↦ hj ((Fin.castSucc_injective k h).symm)) · hw₂)
        (hdisj' (Fin.castSucc_ne_last j).symm · hw₂)
    · rw [hsupp_ne i hi w] at hw₁; rw [hsupp₀ j hj w] at hw₂
      exact hw₂.elim (hdisj' (fun h ↦ hi (Fin.castSucc_injective k h)) hw₁ ·)
        (hdisj' (Fin.castSucc_ne_last i) hw₁ ·)
    · rw [hsupp_ne i hi w] at hw₁; rw [hsupp_ne j hj w] at hw₂
      exact hdisj' (fun h ↦ hij (Fin.castSucc_injective k h)) hw₁ hw₂
  · obtain ⟨m, hm⟩ := hcov' w; induction m using Fin.lastCases with
    | last => exact ⟨i₀, (hsupp₀ i₀ rfl w).mpr (Or.inr hm)⟩
    | cast j =>
      rcases eq_or_ne j i₀ with rfl | hj
      · exact ⟨i₀, (hsupp₀ i₀ rfl w).mpr (Or.inl hm)⟩
      · exact ⟨j, (hsupp_ne j hj w).mpr hm⟩

private lemma isPairedPathCoverable_step_down {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (hcard : 2 * (k + 1) ≤ Nat.card V)
    (h : G.IsPairedPathCoverable (k + 1)) : G.IsPairedPathCoverable k := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  rw [isPairedPathCoverable_def] at h ⊢; intro s t hs ht hst
  let S : Set V := Set.range s ∪ Set.range t
  have hS : S.ncard = 2 * k := ncard_range_union_range hs ht hst
  have hSc : 1 < (Sᶜ).ncard := by have := Set.ncard_add_ncard_compl S (Set.toFinite _); omega
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy⟩ := (Set.one_lt_ncard_iff (Set.toFinite Sᶜ)).mp hSc
  have hx₀s : x₀ ∉ Set.range s := fun hm ↦ hx₀ (Or.inl hm)
  have hx₀t : x₀ ∉ Set.range t := fun hm ↦ hx₀ (Or.inr hm)
  obtain ⟨z, hadj, hzs, hzt⟩ := exists_adj_of_hasPairedPathCover_snoc hxy <|
    h (Fin.snoc s x₀) (Fin.snoc t y₀) (injective_snoc hs hx₀s)
      (injective_snoc ht fun hm ↦ hy₀ (Or.inr hm))
      (disjoint_of_range_insert hst hxy hx₀t (fun hm ↦ hy₀ (Or.inl hm))
        (range_snoc s x₀).le (range_snoc t y₀).le)
  let i₀ : Fin k := ⟨0, hk⟩; let t' : Fin (k + 1) → V := Fin.snoc (Function.update t i₀ x₀) (t i₀)
  exact hasPairedPathCover_of_snoc_splice hk hadj <| h (Fin.snoc s z) t' (injective_snoc hs hzs)
    (injective_snoc (injective_update ht i₀ hx₀t) (notMem_range_update ht i₀ hx₀t))
    (disjoint_of_range_insert hst hadj.ne.symm hzt hx₀s
      (range_snoc s z).le (range_snoc_update t i₀ x₀).le)

/-- Monotonicity (descent) for `SimpleGraph.IsPairedPathCoverable`: if `1 ≤ ℓ ≤ k` and
`2 * k ≤ Nat.card V`, then `k`-PDPC coverability implies `ℓ`-PDPC coverability. -/
theorem IsPairedPathCoverable.mono_of_le {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hk : 2 * k ≤ Nat.card V) (h : G.IsPairedPathCoverable k) : G.IsPairedPathCoverable ℓ :=
  nat_descend hℓ hℓk (fun _ hm hmk ↦ isPairedPathCoverable_step_down hm (by omega)) h

private lemma isBalancedEndpoints_of_insert_pair {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hEq : G.IsEquitableBipartition V₁ V₂) {k : ℕ} {s t : Fin k → V}
    (hbal : IsBalancedEndpoints V₁ V₂ s t) {m : ℕ} {s' t' : Fin m → V} {a b : V}
    (ha₁ : a ∈ V₁) (hb₂ : b ∈ V₂)
    (haS : a ∉ Set.range s ∪ Set.range t) (hbS : b ∉ Set.range s ∪ Set.range t)
    (hunion : Set.range s' ∪ Set.range t' = insert a (insert b (Set.range s ∪ Set.range t))) :
    IsBalancedEndpoints V₁ V₂ s' t' := by
  have : Finite V := hEq.finite; have hBip : G.IsFullBipartition V₁ V₂ := hEq.isFullBipartition
  rw [hEq.isBalancedEndpoints_iff] at hbal ⊢; let S := Set.range s ∪ Set.range t
  have hinter : ∀ {C D : Set V} {c d : V}, Disjoint C D → c ∈ C → d ∈ D →
      insert c (insert d S) ∩ C = insert c (S ∩ C) := fun hcd hc hd ↦ by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    exact ⟨by rintro ⟨rfl | rfl | hS, hx⟩; exacts [Or.inl rfl,
        absurd hx (Set.disjoint_right.mp hcd hd), Or.inr ⟨hS, hx⟩],
      by rintro (rfl | ⟨hS, hx⟩); exacts [⟨Or.inl rfl, hc⟩, ⟨Or.inr (Or.inr hS), hx⟩]⟩
  have haSV : a ∉ S ∩ V₁ := fun hx ↦ haS hx.1; have hbSV : b ∉ S ∩ V₂ := fun hx ↦ hbS hx.1
  rw [show (Set.range s' ∪ Set.range t') ∩ V₁ = insert a (S ∩ V₁) from
      hunion ▸ hinter hBip.disjoint ha₁ hb₂,
    show (Set.range s' ∪ Set.range t') ∩ V₂ = insert b (S ∩ V₂) from by
      rw [hunion, Set.insert_comm a b]; exact hinter hBip.disjoint.symm hb₂ ha₁,
    Set.ncard_insert_of_notMem haSV (Set.toFinite _),
    Set.ncard_insert_of_notMem hbSV (Set.toFinite _), hbal]

private lemma isBalancedPairedPathCoverableWith_step_down {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Set V} {k : ℕ} (hk : 1 ≤ k) (hcard : 2 * (k + 1) ≤ Nat.card V)
    (hEq : G.IsEquitableBipartition V₁ V₂) (h : G.IsBalancedPairedPathCoverableWith V₁ V₂ (k + 1)) :
    G.IsBalancedPairedPathCoverableWith V₁ V₂ k := by
  have : Finite V := hEq.finite; have hBip : G.IsFullBipartition V₁ V₂ := hEq.isFullBipartition
  rw [isBalancedPairedPathCoverableWith_def] at h ⊢
  refine ⟨hEq.finite, hBip, by rw [hEq.ncard_eq, sub_self, Int.natAbs_zero]; exact Nat.zero_le k,
    fun s t hs ht hst hbal ↦ ?_⟩
  let S : Set V := Set.range s ∪ Set.range t
  have hSpart : (S ∩ V₁).ncard + (S ∩ V₂).ncard = 2 * k := by
    have hd : Disjoint (S ∩ V₁) (S ∩ V₂) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hBip.disjoint h1.2 h2.2
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
      ← Set.inter_union_distrib_left, hBip.union_eq, Set.inter_univ,
      ncard_range_union_range hs ht hst]
  have hSV : (S ∩ V₁).ncard = k ∧ (S ∩ V₂).ncard = k := by
    have hSeq : (S ∩ V₁).ncard = (S ∩ V₂).ncard := (hEq.isBalancedEndpoints_iff s t).mp hbal
    exact ⟨by omega, by omega⟩
  have hV₁le : k + 1 ≤ V₁.ncard := by have := hEq.natCard_eq_two_mul; omega
  have hV₂le : k + 1 ≤ V₂.ncard := by rw [← hEq.ncard_eq]; exact hV₁le
  obtain ⟨x₀, hx₀₁, hx₀S⟩ := exists_mem_sdiff_of_inter_lt (by
    rw [Set.inter_comm]; omega : (V₁ ∩ S).ncard < V₁.ncard)
  obtain ⟨y₀, hy₀₂, hy₀S⟩ := exists_mem_sdiff_of_inter_lt (by
    rw [Set.inter_comm]; omega : (V₂ ∩ S).ncard < V₂.ncard)
  have hxy : x₀ ≠ y₀ := fun heq ↦ Set.disjoint_left.mp hBip.disjoint hx₀₁ (heq ▸ hy₀₂)
  obtain ⟨z, hadj, hzs, hzt⟩ := exists_adj_of_hasPairedPathCover_snoc hxy <|
    h.2.2.2 (Fin.snoc s x₀) (Fin.snoc t y₀) (injective_snoc hs fun hm ↦ hx₀S (Or.inl hm))
      (injective_snoc ht fun hm ↦ hy₀S (Or.inr hm))
      (disjoint_of_range_insert hst hxy (fun hm ↦ hx₀S (Or.inr hm)) (fun hm ↦ hy₀S (Or.inl hm))
        (range_snoc s x₀).le (range_snoc t y₀).le)
      (isBalancedEndpoints_of_insert_pair hEq hbal hx₀₁ hy₀₂ hx₀S hy₀S (by
        rw [range_snoc, range_snoc]; ext v; simp only [Set.mem_union, Set.mem_insert_iff]; tauto))
  let i₀ : Fin k := ⟨0, hk⟩; let t' : Fin (k + 1) → V := Fin.snoc (Function.update t i₀ x₀) (t i₀)
  exact hasPairedPathCover_of_snoc_splice hk hadj <| h.2.2.2 (Fin.snoc s z) t'
    (injective_snoc hs hzs) (injective_snoc (injective_update ht i₀ fun hm ↦ hx₀S (Or.inr hm))
      (notMem_range_update ht i₀ fun hm ↦ hx₀S (Or.inr hm)))
    (disjoint_of_range_insert hst hadj.ne.symm hzt (fun hm ↦ hx₀S (Or.inl hm))
      (range_snoc s z).le (range_snoc_update t i₀ x₀).le)
    (isBalancedEndpoints_of_insert_pair hEq hbal hx₀₁ (hBip.mem_of_mem_adj hx₀₁ hadj) hx₀S
      (fun hm ↦ hm.elim hzs hzt) (by
        rw [range_snoc, range_snoc_update]; ext v
        simp only [Set.mem_union, Set.mem_insert_iff]; tauto))

/-- Monotonicity (descent) for `SimpleGraph.IsBalancedPairedPathCoverableWith` on equitable
bipartitions: if `1 ≤ ℓ ≤ k` and `2 * k ≤ Nat.card V`, then `k`-coverability implies
`ℓ`-coverability. -/
theorem IsBalancedPairedPathCoverableWith.mono_of_le {V₁ V₂ : Set V} {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hk : 2 * k ≤ Nat.card V)
    (hEq : G.IsEquitableBipartition V₁ V₂) (h : G.IsBalancedPairedPathCoverableWith V₁ V₂ k) :
    G.IsBalancedPairedPathCoverableWith V₁ V₂ ℓ :=
  nat_descend hℓ hℓk (fun _ hm _ ↦ isBalancedPairedPathCoverableWith_step_down hm (by omega) hEq) h

/-- Monotonicity (descent) for `SimpleGraph.IsBalancedPairedPathCoverable` on connected graphs
admitting an equitable bipartition `(V₁, V₂)` when `1 ≤ ℓ ≤ k` and `2 * k ≤ Nat.card V`. -/
theorem IsBalancedPairedPathCoverable.mono_of_le_of_connected {V₁ V₂ : Set V} {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hk : 2 * k ≤ Nat.card V) (hconn : G.Connected)
    (hEq : G.IsEquitableBipartition V₁ V₂) (h : G.IsBalancedPairedPathCoverable k) :
    G.IsBalancedPairedPathCoverable ℓ := by
  rw [isBalancedPairedPathCoverable_def] at h ⊢; obtain ⟨A₁, A₂, hW⟩ := h
  have hEqA : G.IsEquitableBipartition A₁ A₂ := by
    rcases hW.isFullBipartition.eq_or_swap_of_preconnected hconn.preconnected
        hEq.isFullBipartition with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hEq, hEq.symm]
  exact ⟨A₁, A₂, IsBalancedPairedPathCoverableWith.mono_of_le hℓ hℓk hk hEqA hW⟩

private lemma isBipartitePairedPathCoverableWith_step_down {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Set V} {k : ℕ} (hk : 1 ≤ k) (hle : k + 1 ≤ V₁.ncard)
    (hEq : G.IsEquitableBipartition V₁ V₂)
    (h : G.IsBipartitePairedPathCoverableWith V₁ V₂ (k + 1)) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ k := by
  have : Finite V := hEq.finite; have hBip : G.IsFullBipartition V₁ V₂ := hEq.isFullBipartition
  rw [isBipartitePairedPathCoverableWith_def] at h ⊢; refine ⟨hBip, fun s t hs ht hsV₁ htV₂ ↦ ?_⟩
  obtain ⟨x₀, hx₀₁, hx₀s⟩ := exists_mem_sdiff_of_inter_lt (show (V₁ ∩ Set.range s).ncard < V₁.ncard
    by rw [Set.inter_eq_right.mpr (by rintro _ ⟨i, rfl⟩; exact hsV₁ i),
      Set.ncard_range_of_injective hs, Nat.card_fin]; omega)
  obtain ⟨y₀, hy₀₂, hy₀t⟩ := exists_mem_sdiff_of_inter_lt (show (V₂ ∩ Set.range t).ncard < V₂.ncard
    by rw [Set.inter_eq_right.mpr (by rintro _ ⟨i, rfl⟩; exact htV₂ i),
      Set.ncard_range_of_injective ht, Nat.card_fin, ← hEq.ncard_eq]; omega)
  have hxy : x₀ ≠ y₀ := fun heq ↦ Set.disjoint_left.mp hBip.disjoint hx₀₁ (heq ▸ hy₀₂)
  let s₀ : Fin (k + 1) → V := Fin.snoc s x₀; let t₀ : Fin (k + 1) → V := Fin.snoc t y₀
  obtain ⟨z, hadj, _, hzt⟩ := exists_adj_of_hasPairedPathCover_snoc hxy <|
    h.2 s₀ t₀ (injective_snoc hs hx₀s) (injective_snoc ht hy₀t)
      (fun i ↦ i.lastCases (by simp only [s₀, Fin.snoc_last]; exact hx₀₁) fun j ↦ by
        simp only [s₀, Fin.snoc_castSucc]; exact hsV₁ j)
      (fun i ↦ i.lastCases (by simp only [t₀, Fin.snoc_last]; exact hy₀₂) fun j ↦ by
        simp only [t₀, Fin.snoc_castSucc]; exact htV₂ j)
  let i₀ : Fin k := ⟨0, hk⟩; let t' : Fin (k + 1) → V := Fin.snoc (Function.update t i₀ z) (t i₀)
  exact hasPairedPathCover_of_snoc_splice hk hadj.symm <| h.2 s₀ t' (injective_snoc hs hx₀s)
    (injective_snoc (injective_update ht i₀ hzt) (notMem_range_update ht i₀ hzt))
    (fun i ↦ i.lastCases (by simp only [s₀, Fin.snoc_last]; exact hx₀₁) fun j ↦ by
      simp only [s₀, Fin.snoc_castSucc]; exact hsV₁ j)
    (fun i ↦ ((show t' i ∈ insert z (Set.range t) from by
      rw [← range_snoc_update]; exact ⟨i, rfl⟩)).elim
        (· ▸ hBip.mem_of_mem_adj hx₀₁ hadj) fun ⟨j, hj⟩ ↦ hj ▸ htV₂ j)

/-- Monotonicity (descent) for `SimpleGraph.IsBipartitePairedPathCoverableWith` on equitable
bipartitions: if `1 ≤ ℓ ≤ k` and `k ≤ V₁.ncard`, then `k`-coverability implies
`ℓ`-coverability. -/
theorem IsBipartitePairedPathCoverableWith.mono_of_le {V₁ V₂ : Set V} {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hk : k ≤ V₁.ncard)
    (hEq : G.IsEquitableBipartition V₁ V₂) (h : G.IsBipartitePairedPathCoverableWith V₁ V₂ k) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ ℓ :=
  nat_descend hℓ hℓk (fun _ hm _ ↦ isBipartitePairedPathCoverableWith_step_down hm (by omega) hEq) h

/-- Monotonicity (descent) for `SimpleGraph.IsBipartitePairedPathCoverable`: if `1 ≤ ℓ ≤ k` and
`2 * k ≤ Nat.card V`, then `k`-coverability implies `ℓ`-coverability. -/
theorem IsBipartitePairedPathCoverable.mono_of_le {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hk : 2 * k ≤ Nat.card V)
    (h : G.IsBipartitePairedPathCoverable k) : G.IsBipartitePairedPathCoverable ℓ := by
  rw [isBipartitePairedPathCoverable_def] at h ⊢; obtain ⟨V₁, V₂, hEq, hBip⟩ := h
  have hle : k ≤ V₁.ncard := by have hnat := hEq.natCard_eq_two_mul; omega
  exact ⟨V₁, V₂, hEq, IsBipartitePairedPathCoverableWith.mono_of_le hℓ hℓk hle hEq hBip⟩

end Monotonicity

section Witnesses

private lemma sum_elim_injective {V : Type*} {k : ℕ} {s t : Fin k → V}
    (hs : s.Injective) (ht : t.Injective) (hst : ∀ i j, s i ≠ t j) :
    Function.Injective (Sum.elim s t) := by
  rintro (i | i) (j | j) h
  exacts [congrArg Sum.inl (hs h), absurd h (hst i j), absurd h.symm (hst j i),
    congrArg Sum.inr (ht h)]

/-- The 1-vertex complete graph is vacuously Hamiltonian-connected. -/
theorem isHamiltonianConnected_completeGraph_one :
    (completeGraph (Fin 1)).IsHamiltonianConnected := by
  rw [isHamiltonianConnected_iff]; intro u v huv; exact absurd (Subsingleton.elim u v) huv

/-- The 1-vertex complete graph is Hamiltonian-laceable. -/
theorem isHamiltonianLaceable_completeGraph_one :
    (completeGraph (Fin 1)).IsHamiltonianLaceable :=
  isHamiltonianConnected_completeGraph_one.isHamiltonianLaceable
    (isFullBipartition_univ_empty_iff.mpr (by ext u v; simp [Subsingleton.elim u v])).isBipartite

/-- The 2-vertex complete graph is Hamiltonian-laceable. -/
theorem isHamiltonianLaceable_completeGraph_two :
    (completeGraph (Fin 2)).IsHamiltonianLaceable := by
  have hHC : (completeGraph (Fin 2)).IsHamiltonianConnected := by
    rw [isHamiltonianConnected_iff]; intro u v huv
    have hadj : (completeGraph (Fin 2)).Adj u v := huv
    refine ⟨Walk.cons hadj Walk.nil, hadj.isPath_toWalk, fun w ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  have hBip : (completeGraph (Fin 2)).IsFullBipartition {(0 : Fin 2)} {(1 : Fin 2)} := by
    rw [isFullBipartition_def]
    exact ⟨⟨by rw [Set.disjoint_left]; intro x; fin_cases x <;> simp_all,
      fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩, by ext x; fin_cases x <;> simp⟩
  exact hHC.isHamiltonianLaceable hBip.isBipartite

/-- The 4-vertex complete graph is paired `2`-to-`2` disjoint path coverable. -/
theorem isPairedPathCoverable_completeGraph_four_two :
    (completeGraph (Fin 4)).IsPairedPathCoverable 2 := by
  rw [isPairedPathCoverable_def]; intro s t hs ht hst; rw [hasPairedPathCover_def]
  let P : ∀ i : Fin 2, (completeGraph (Fin 4)).Walk (s i) (t i) := fun i ↦ Walk.cons (hst i i) .nil
  refine ⟨hs, ht, hst, P, fun i ↦ SimpleGraph.Adj.isPath_toWalk (hst i i),
    fun i j hij x hx₁ hx₂ ↦ ?_, fun v ↦ ?_⟩
  · simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h1 | h2
    exacts [hij (hs h1), hst i j h2, hst j i h1.symm, hij (ht h2)]
  · obtain ⟨(i | i), rfl⟩ := ((Fintype.bijective_iff_injective_and_card (Sum.elim s t)).mpr
      ⟨sum_elim_injective hs ht hst, by simp⟩).2 v
    exacts [⟨i, Walk.start_mem_support (P i)⟩, ⟨i, Walk.end_mem_support (P i)⟩]

/-- The 4-vertex path graph `pathGraph 4` is connected. -/
theorem connected_pathGraph_four : (pathGraph 4).Connected := connected_pathGraph_add_one 3

/-- The parity classes `{0, 2}` and `{1, 3}` form an equitable bipartition of `pathGraph 4`. -/
theorem isEquitableBipartition_pathGraph_four :
    (pathGraph 4).IsEquitableBipartition {(0 : Fin 4), 2} {(1 : Fin 4), 3} := by
  rw [isEquitableBipartition_def, isFullBipartition_def]
  refine ⟨inferInstance, ⟨⟨by rw [Set.disjoint_left]; intro x; fin_cases x <;> simp_all,
    fun u v huv ↦ by rw [pathGraph_adj] at huv; fin_cases u <;> fin_cases v <;> simp_all⟩,
    by ext x; fin_cases x <;> simp⟩, ?_⟩
  rw [Set.ncard_pair (by decide : (0 : Fin 4) ≠ 2), Set.ncard_pair (by decide : (1 : Fin 4) ≠ 3)]

private lemma pathGraph_four_exists_bad_pair :
    ∃ s t : Fin 2 → Fin 4, s.Injective ∧ t.Injective ∧ (∀ i j, s i ≠ t j) ∧
      (∀ i, s i ∈ ({(0 : Fin 4), 2} : Set (Fin 4))) ∧
      (∀ i, t i ∈ ({(1 : Fin 4), 3} : Set (Fin 4))) ∧
      (Set.range s ∪ Set.range t = Set.univ) ∧ ¬ (pathGraph 4).HasPairedPathCover s t := by
  refine ⟨fun i ↦ if i = 0 then 0 else 2, fun i ↦ if i = 0 then 3 else 1,
    by decide, by decide, by decide, by decide, by decide, ?_, fun hcov ↦ ?_⟩
  · ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]; fin_cases x <;> decide
  · rw [hasPairedPathCover_def] at hcov; rcases hcov with ⟨_, _, _, P, _, hdisj, _⟩
    exact hdisj (by decide : (0 : Fin 2) ≠ 1)
      (Walk.mem_support_hasse_of_ge_of_le (P 0) (by decide) (by decide))
      (Walk.end_mem_support (P 1))

private lemma false_of_fin_three_disjoint_fin_four {s t : Fin 3 → Fin 4}
    (hs : s.Injective) (ht : t.Injective) (hst : ∀ i j, s i ≠ t j) : False :=
  by have hle := Fintype.card_le_of_injective _ (sum_elim_injective hs ht hst); simp at hle

/-- `pathGraph 4` is vacuously paired `3`-to-`3` disjoint path coverable since `6 > 4`. -/
theorem isPairedPathCoverable_pathGraph_four_three : (pathGraph 4).IsPairedPathCoverable 3 := by
  rw [isPairedPathCoverable_def]
  exact fun _ _ hs ht hst ↦ (false_of_fin_three_disjoint_fin_four hs ht hst).elim

/-- `pathGraph 4` is not paired `2`-to-`2` disjoint path coverable, witnessing sharpness of the
cardinality guard `2 * k ≤ Nat.card V` in monotonicity. -/
theorem not_isPairedPathCoverable_pathGraph_four_two : ¬ (pathGraph 4).IsPairedPathCoverable 2 := by
  intro h; obtain ⟨s, t, hs, ht, hst, _, _, _, hbad⟩ := pathGraph_four_exists_bad_pair
  rw [isPairedPathCoverable_def] at h; exact hbad (h s t hs ht hst)

/-- `pathGraph 4` is vacuously balanced paired `3`-to-`3` disjoint path coverable. -/
theorem isBalancedPairedPathCoverable_pathGraph_four_three :
    (pathGraph 4).IsBalancedPairedPathCoverable 3 := by
  rw [isBalancedPairedPathCoverable_def]; have hEq := isEquitableBipartition_pathGraph_four
  refine ⟨{(0 : Fin 4), 2}, {(1 : Fin 4), 3}, ?_⟩; rw [isBalancedPairedPathCoverableWith_def]
  exact ⟨hEq.finite, hEq.isFullBipartition,
    by rw [hEq.ncard_eq, sub_self, Int.natAbs_zero]; exact Nat.zero_le 3,
    fun s t hs ht hst _ ↦ (false_of_fin_three_disjoint_fin_four hs ht hst).elim⟩

/-- `pathGraph 4` is not balanced paired `2`-to-`2` disjoint path coverable. -/
theorem not_isBalancedPairedPathCoverable_pathGraph_four_two :
    ¬ (pathGraph 4).IsBalancedPairedPathCoverable 2 := by
  intro h; rw [isBalancedPairedPathCoverable_def] at h; obtain ⟨A₁, A₂, hW⟩ := h
  have hEq := isEquitableBipartition_pathGraph_four
  obtain ⟨s, t, hs, ht, hst, _, _, huniv, hbad⟩ := pathGraph_four_exists_bad_pair
  have hEqA : (pathGraph 4).IsEquitableBipartition A₁ A₂ := by
    rcases hW.isFullBipartition.eq_or_swap_of_preconnected connected_pathGraph_four.preconnected
        hEq.isFullBipartition with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hEq; exact hEq.symm]
  rw [isBalancedPairedPathCoverableWith_def] at hW
  exact hbad (hW.2.2.2 s t hs ht hst (by
    rw [hEqA.isBalancedEndpoints_iff, huniv, Set.univ_inter, Set.univ_inter, hEqA.ncard_eq]))

/-- `pathGraph 4` is vacuously equitable side-prescribed `3`-to-`3` paired path coverable. -/
theorem isBipartitePairedPathCoverable_pathGraph_four_three :
    (pathGraph 4).IsBipartitePairedPathCoverable 3 := by
  rw [isBipartitePairedPathCoverable_def]; have hEq := isEquitableBipartition_pathGraph_four
  refine ⟨{(0 : Fin 4), 2}, {(1 : Fin 4), 3}, hEq, ?_⟩; rw [isBipartitePairedPathCoverableWith_def]
  refine ⟨hEq.isFullBipartition, fun s _ hs _ hsV₁ _ ↦ ?_⟩
  have hle := Fintype.card_le_of_injective (fun i : Fin 3 ↦ (⟨s i, hsV₁ i⟩ : ↥({(0 : Fin 4), 2} :
    Set (Fin 4)))) fun i j hij ↦ hs (congrArg Subtype.val hij)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_pair (by decide : (0 : Fin 4) ≠ 2), Nat.card_fin] at hle; omega

/-- `pathGraph 4` is not equitable side-prescribed `2`-to-`2` paired path coverable. -/
theorem not_isBipartitePairedPathCoverable_pathGraph_four_two :
    ¬ (pathGraph 4).IsBipartitePairedPathCoverable 2 := by
  intro h; rw [isBipartitePairedPathCoverable_def] at h; obtain ⟨A₁, A₂, _, hBip⟩ := h
  have hEq := isEquitableBipartition_pathGraph_four
  rw [isBipartitePairedPathCoverableWith_def] at hBip
  obtain ⟨s, t, hs, ht, _, hsV, htV, _, hbad⟩ := pathGraph_four_exists_bad_pair
  rcases hBip.1.eq_or_swap_of_preconnected connected_pathGraph_four.preconnected
      hEq.isFullBipartition with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hbad (hBip.2 s t hs ht hsV htV), hbad (hBip.2 t s ht hs htV hsV).symm]

end Witnesses

end SimpleGraph
