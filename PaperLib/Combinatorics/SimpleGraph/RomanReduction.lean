module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.StrongRoman
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning

import Mathlib.Tactic.Linarith

/-!
# Pendant Reductions for Roman and Strong Roman $k$-Domination

Reusable pendant-attachment, leaf-deletion, and pendant-subdivision optimal-weight
lemmas for Roman $k$-domination ($\gamma_k$) and strong Roman $k$-domination ($\gamma_k^s$) on
canonical `Mathlib` `SimpleGraph` carriers.

## Main declarations

- **Pendant attachment and leaf deletion**:
  `SimpleGraph.exists_isRomanDomFunc_eq_and_leaf_eq_zero`,
  `SimpleGraph.exists_isStrongRomanDomFunc_eq_and_leaf_eq_zero`,
  `SimpleGraph.romanKDominationNumber_attachPendants_eq`,
  `SimpleGraph.strongRomanDominationNumber_attachPendants_eq`,
  `SimpleGraph.romanKDominationNumber_induce_compl_leaf_eq`,
  `SimpleGraph.strongRomanDominationNumber_induce_compl_leaf_eq`.
- **Pendant subdivision**: `SimpleGraph.subdivideLeafNeighbors`,
  `SimpleGraph.subdivideLeafNeighbors_def`, `SimpleGraph.subdivideLeafNeighbors_adj_inl_inl`,
  `SimpleGraph.subdivideLeafNeighbors_adj_inl_inr`,
  `SimpleGraph.subdivideLeafNeighbors_adj_inr_inl`,
  `SimpleGraph.subdivideLeafNeighbors_adj_inr_inr`,
  `SimpleGraph.ncard_leafNeighbors_eq_zero_of_subdivideLeafNeighbors`,
  `SimpleGraph.ncard_leafNeighbors_le_one_of_subdivideLeafNeighbors`.

## References

* Fahimeh Khosh-Ahang Ghasr, *Bounds for (strong) Roman k-dominations*, arXiv:2604.06818 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Pendant Attachment and Leaf-Deletion Invariance -/

section PendantAttachment

variable {V : Type*}

private theorem le_val_add_sum_leafNeighbors [Fintype V] (G : SimpleGraph V)
    {k : ℕ} {g : V → ℕ} (hg : G.IsRomanDomFunc k g) {v : V}
    (L : Finset V) (hL : ∀ w, w ∈ L ↔ w ∈ G.leafNeighbors v) (hL_card : 2 ≤ L.card) :
    k ≤ g v + ∑ w ∈ L, g w := by
  classical
  by_cases hlt : ∃ w ∈ L, 2 * g w < k
  · obtain ⟨w, hwL, hgw⟩ := hlt
    have hw : w ∈ G.leafNeighbors v := (hL w).mp hwL
    have hnb : G.neighborFinset w = {v} := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hwx ↦ hw.2.eq_of_adj hwx hw.1.symm, fun hxv ↦ hxv ▸ hw.1.symm⟩
    have hdom := (isRomanDomFunc_iff.mp hg).2 w hgw
    rw [hnb, Finset.sum_singleton] at hdom
    calc k ≤ g w + g v := hdom
      _ = g v + g w := add_comm _ _
      _ ≤ g v + ∑ x ∈ L, g x := Nat.add_le_add_left
          (Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) hwL) _
  · push Not at hlt
    have h2sum : 2 * k ≤ 2 * ∑ w ∈ L, g w := by
      calc 2 * k ≤ L.card * k := Nat.mul_le_mul_right k hL_card
        _ = ∑ _w ∈ L, k := by simp [mul_comm]
        _ ≤ ∑ w ∈ L, 2 * g w := Finset.sum_le_sum fun w hw ↦ hlt w hw
        _ = 2 * ∑ w ∈ L, g w := (Finset.mul_sum L g 2).symm
    omega

private theorem sum_replace_leafNeighbors_le [Fintype V] [DecidableEq V]
    {v : V} (L : Finset V) (hv_not_L : v ∉ L) {k : ℕ} {g : V → ℕ}
    (hg_sum_ge : k ≤ g v + ∑ w ∈ L, g w) :
    ∑ x : V, (if x = v then k else if x ∈ L then 0 else g x) ≤ ∑ x : V, g x := by
  let f : V → ℕ := fun x ↦ if x = v then k else if x ∈ L then 0 else g x
  let S : Finset V := insert v L
  have hout : ∀ x ∉ S, f x = g x := fun x hx ↦ by
    simp only [S, Finset.mem_insert, not_or] at hx
    simp [f, hx.1, hx.2]
  have hfS : ∑ x ∈ S, f x = k := by
    rw [Finset.sum_insert hv_not_L, show f v = k by simp [f]]
    have hz : ∑ x ∈ L, f x = 0 := Finset.sum_eq_zero fun x hx ↦ by
      have hxv : x ≠ v := fun h ↦ hv_not_L (h ▸ hx)
      simp [f, hxv, hx]
    rw [hz, add_zero]
  have hgS : k ≤ ∑ x ∈ S, g x := by
    rw [Finset.sum_insert hv_not_L]
    exact hg_sum_ge
  rw [← Finset.sum_sdiff (Finset.subset_univ S),
    ← Finset.sum_sdiff (Finset.subset_univ S) (f := g)]
  have hsdiff : ∑ x ∈ Finset.univ \ S, f x = ∑ x ∈ Finset.univ \ S, g x :=
    Finset.sum_congr rfl fun x hx ↦ hout x (Finset.mem_sdiff.mp hx).2
  change ∑ x ∈ Finset.univ \ S, f x + ∑ x ∈ S, f x ≤
    ∑ x ∈ Finset.univ \ S, g x + ∑ x ∈ S, g x
  rw [hsdiff, hfS]
  omega

/-- If vertex `v` has at least two leaf neighbors in `G`, then there is an optimal $k$-RDF `f`
assigning `k` to `v` and `0` to all leaf neighbors of `v`. -/
theorem exists_isRomanDomFunc_eq_and_leaf_eq_zero [Fintype V] (G : SimpleGraph V) (k : ℕ) {v : V}
    (hr : 2 ≤ (G.leafNeighbors v).ncard) :
    ∃ f : V → ℕ, G.IsRomanDomFunc k f ∧ ∑ x : V, f x = G.romanKDominationNumber k ∧
      f v = k ∧ ∀ w ∈ G.leafNeighbors v, f w = 0 := by
  classical
  obtain ⟨g, hg, hsum⟩ := G.exists_isRomanDomFunc_sum_eq k
  let L : Finset V := (G.leafNeighbors v).toFinset
  have hL : ∀ w, w ∈ L ↔ w ∈ G.leafNeighbors v := fun _ ↦ Set.mem_toFinset
  have hL_card : 2 ≤ L.card := by simpa [L, Set.ncard_eq_toFinset_card'] using hr
  have hv_not_L : v ∉ L := fun hv ↦ G.loopless.irrefl v ((hL v).mp hv).1
  have hg_sum_ge := le_val_add_sum_leafNeighbors G hg L hL hL_card
  let f : V → ℕ := fun x ↦ if x = v then k else if x ∈ L then 0 else g x
  have hf_dom : G.IsRomanDomFunc k f := by
    rw [isRomanDomFunc_iff]
    refine ⟨fun x ↦ by dsimp [f]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _; exact hg.le x],
      fun x hx ↦ ?_⟩
    by_cases hxv : x = v
    · subst hxv
      simp only [f, ↓reduceIte] at hx
      omega
    · by_cases hxL : x ∈ L
      · have hv_mem : v ∈ G.neighborFinset x :=
          (mem_neighborFinset G x v).mpr ((hL x).mp hxL).1.symm
        calc k = f v := by simp [f]
          _ ≤ ∑ y ∈ G.neighborFinset x, f y :=
              Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hv_mem
          _ ≤ f x + ∑ y ∈ G.neighborFinset x, f y := Nat.le_add_left _ _
      · have hfx : f x = g x := by simp [f, hxv, hxL]
        rw [hfx] at hx ⊢
        refine ((isRomanDomFunc_iff.mp hg).2 x hx).trans
          (Nat.add_le_add_left (Finset.sum_le_sum fun y hy ↦ ?_) _)
        by_cases hyv : y = v
        · subst hyv
          simp [f, hg.le y]
        · have hyL : y ∉ L := fun hm ↦ by
            have hy_leaf := (hL y).mp hm
            exact hxv (hy_leaf.2.eq_of_adj ((mem_neighborFinset G x y).mp hy).symm hy_leaf.1.symm)
          simp [f, hyv, hyL]
  have hweight_eq : ∑ x : V, f x = G.romanKDominationNumber k :=
    le_antisymm ((sum_replace_leafNeighbors_le L hv_not_L hg_sum_ge).trans_eq hsum)
      (romanKDominationNumber_le_of_isRomanDomFunc hf_dom)
  refine ⟨f, hf_dom, hweight_eq, by simp [f], fun w hw ↦ ?_⟩
  have hwL : w ∈ L := (hL w).mpr hw
  have hwv : w ≠ v := fun h ↦ hv_not_L (h ▸ hwL)
  simp [f, hwv, hwL]

/-- If vertex `v` has at least two leaf neighbors in `G`, then there is an optimal $k$-SRDF `f`
assigning `k` to `v` and `0` to all leaf neighbors of `v`. -/
theorem exists_isStrongRomanDomFunc_eq_and_leaf_eq_zero [Fintype V] (G : SimpleGraph V) (k : ℕ)
    {v : V} (hr : 2 ≤ (G.leafNeighbors v).ncard) :
    ∃ f : V → ℕ, G.IsStrongRomanDomFunc k f ∧ ∑ x : V, f x = G.strongRomanDominationNumber k ∧
      f v = k ∧ ∀ w ∈ G.leafNeighbors v, f w = 0 := by
  classical
  obtain ⟨g, hg, hsum⟩ := G.exists_isStrongRomanDomFunc_sum_eq k
  let L : Finset V := (G.leafNeighbors v).toFinset
  have hL : ∀ w, w ∈ L ↔ w ∈ G.leafNeighbors v := fun _ ↦ Set.mem_toFinset
  have hL_card : 2 ≤ L.card := by simpa [L, Set.ncard_eq_toFinset_card'] using hr
  have hv_not_L : v ∉ L := fun hv ↦ G.loopless.irrefl v ((hL v).mp hv).1
  have hg_sum_ge := le_val_add_sum_leafNeighbors G hg.isRomanDomFunc L hL hL_card
  let f : V → ℕ := fun x ↦ if x = v then k else if x ∈ L then 0 else g x
  have hf_dom : G.IsStrongRomanDomFunc k f := by
    rw [isStrongRomanDomFunc_iff]
    refine ⟨fun x ↦ by dsimp [f]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _; exact hg.le x],
      fun x hx ↦ ?_⟩
    by_cases hxv : x = v
    · subst hxv
      simp only [f, ↓reduceIte] at hx
      omega
    · by_cases hxL : x ∈ L
      · have hv_mem : v ∈ G.neighborFinset x :=
          (mem_neighborFinset G x v).mpr ((hL x).mp hxL).1.symm
        have hpos_k : 0 < k := by
          have : f x = 0 := by simp [f, hxv, hxL]
          omega
        calc k = if k < 2 * f v then f v else 0 := by simp [f, show k < 2 * k by omega]
          _ ≤ ∑ y ∈ G.neighborFinset x, (if k < 2 * f y then f y else 0) :=
              Finset.single_le_sum (f := fun y ↦ if k < 2 * f y then f y else 0)
                (fun _ _ ↦ Nat.zero_le _) hv_mem
          _ ≤ f x + ∑ y ∈ G.neighborFinset x, (if k < 2 * f y then f y else 0) :=
              Nat.le_add_left _ _
      · have hfx : f x = g x := by simp [f, hxv, hxL]
        rw [hfx] at hx ⊢
        refine ((isStrongRomanDomFunc_iff.mp hg).2 x hx).trans
          (Nat.add_le_add_left (Finset.sum_le_sum fun y hy ↦ ?_) _)
        by_cases hyv : y = v
        · subst hyv
          by_cases hgy : k < 2 * g y
          · have hkpos : 0 < k := by have := hg.le y; omega
            simp [f, hgy, show k < 2 * k by omega, hg.le y]
          · simp [f, hgy]
        · have hyL : y ∉ L := fun hm ↦ by
            have hy_leaf := (hL y).mp hm
            exact hxv (hy_leaf.2.eq_of_adj ((mem_neighborFinset G x y).mp hy).symm hy_leaf.1.symm)
          simp [f, hyv, hyL]
  have hweight_eq : ∑ x : V, f x = G.strongRomanDominationNumber k :=
    le_antisymm ((sum_replace_leafNeighbors_le L hv_not_L hg_sum_ge).trans_eq hsum)
      (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf_dom)
  refine ⟨f, hf_dom, hweight_eq, by simp [f], fun w hw ↦ ?_⟩
  have hwL : w ∈ L := (hL w).mpr hw
  have hwv : w ≠ v := fun h ↦ hv_not_L (h ▸ hwL)
  simp [f, hwv, hwL]

private theorem isLeaf_attachPendants_single_inl [DecidableEq V] {G : SimpleGraph V} {v w : V}
    (m : ℕ) (hw : w ∈ G.leafNeighbors v) :
    (G.attachPendants (fun x ↦ if x = v then m else 0)).IsLeaf (Sum.inl w) := by
  have hwv : w ≠ v := G.ne_of_adj hw.1.symm
  refine ⟨Sum.inl v, hw.1.symm, fun z hz ↦ ?_⟩
  rcases z with y | ⟨y, i⟩
  · exact congrArg Sum.inl (hw.2.eq_of_adj hz hw.1.symm)
  · simp only [attachPendants_adj_inl_inr] at hz
    subst hz
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwv] at i
    exact Fin.elim0 i

private theorem two_le_ncard_leafNeighbors_attachPendants [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (m : ℕ) (hr : 2 ≤ (G.leafNeighbors v).ncard) :
    2 ≤ ((G.attachPendants (fun x ↦ if x = v then m else 0)).leafNeighbors
      (Sum.inl v)).ncard := by
  have himg : Sum.inl '' G.leafNeighbors v ⊆
      (G.attachPendants (fun x ↦ if x = v then m else 0)).leafNeighbors (Sum.inl v) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hw.1, isLeaf_attachPendants_single_inl m hw⟩
  calc 2 ≤ (G.leafNeighbors v).ncard := hr
    _ = (Sum.inl '' G.leafNeighbors v).ncard :=
        (Set.ncard_image_of_injective _ Sum.inl_injective).symm
    _ ≤ _ := Set.ncard_le_ncard himg (Set.toFinite _)

private theorem eq_zero_inr_of_leafNeighbors_attachPendants [DecidableEq V] {G : SimpleGraph V}
    {v : V} {m : ℕ} {f' : V ⊕ (Σ x : V, Fin (if x = v then m else 0)) → ℕ}
    (hleaf' : ∀ w ∈ (G.attachPendants (fun x ↦ if x = v then m else 0)).leafNeighbors
      (Sum.inl v), f' w = 0) (p : Σ x : V, Fin (if x = v then m else 0)) :
    f' (Sum.inr p) = 0 := by
  rcases p with ⟨x, i⟩
  have hxv : x = v := by
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at i
    exact Fin.elim0 i
  refine hleaf' (Sum.inr ⟨x, i⟩) ⟨by simpa using hxv.symm, ?_⟩
  refine ⟨Sum.inl x, by simp, fun z hz ↦ ?_⟩
  rcases z with y | q
  · exact congrArg Sum.inl (by simpa using hz.symm)
  · simp at hz

private theorem neighborFinset_sum_attachPendants_le (G : SimpleGraph V) (count : V → ℕ)
    (g : V → ℕ) (g' : V ⊕ (Σ x : V, Fin (count x)) → ℕ) (hval : ∀ x : V, g x = g' (Sum.inl x))
    (u : V) [Fintype (G.neighborSet u)]
    [Fintype ((G.attachPendants count).neighborSet (Sum.inl u))] :
    ∑ y ∈ G.neighborFinset u, g y ≤
      ∑ y ∈ (G.attachPendants count).neighborFinset (Sum.inl u), g' y := by
  classical
  have hmap := Finset.sum_map (G.neighborFinset u) ⟨Sum.inl, Sum.inl_injective⟩ g'
  simp only [Function.Embedding.coeFn_mk] at hmap
  calc ∑ y ∈ G.neighborFinset u, g y
      = ∑ y ∈ G.neighborFinset u, g' (Sum.inl y) := Finset.sum_congr rfl fun y _ ↦ hval y
    _ = ∑ z ∈ (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩, g' z := hmap.symm
    _ ≤ ∑ z ∈ (G.attachPendants count).neighborFinset (Sum.inl u), g' z := by
        refine Finset.sum_le_sum_of_subset fun z hz ↦ ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
        exact (mem_neighborFinset _ _ _).mpr
          ((attachPendants_adj_inl_inl G count u y).mpr ((mem_neighborFinset _ _ _).mp hy))

private theorem neighborFinset_sum_attachPendants_eq (G : SimpleGraph V) (count : V → ℕ)
    (g' : V ⊕ (Σ x : V, Fin (count x)) → ℕ)
    (hz : ∀ p : Σ x : V, Fin (count x), g' (Sum.inr p) = 0) (u : V) [Fintype (G.neighborSet u)]
    [Fintype ((G.attachPendants count).neighborSet (Sum.inl u))] :
    ∑ y ∈ G.neighborFinset u, g' (Sum.inl y) =
      ∑ y ∈ (G.attachPendants count).neighborFinset (Sum.inl u), g' y := by
  classical
  have hmap := Finset.sum_map (G.neighborFinset u) ⟨Sum.inl, Sum.inl_injective⟩ g'
  simp only [Function.Embedding.coeFn_mk] at hmap
  rw [← hmap]
  refine Finset.sum_subset_zero_on_sdiff (fun z hz' ↦ ?_) (fun z hz' ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz'
    exact (mem_neighborFinset _ _ _).mpr
      ((attachPendants_adj_inl_inl G count u y).mpr ((mem_neighborFinset _ _ _).mp hy))
  · rcases Finset.mem_sdiff.mp hz' with ⟨hzH, hzG⟩
    rcases z with y | p
    · exact absurd (Finset.mem_map.mpr ⟨y, (mem_neighborFinset G u y).mpr
        ((attachPendants_adj_inl_inl G count u y).mp ((mem_neighborFinset _ _ _).mp hzH)),
        rfl⟩) hzG
    · exact hz p

private theorem sum_attachPendants_eq_inl [Fintype V] (count : V → ℕ)
    (f' : V ⊕ (Σ x : V, Fin (count x)) → ℕ)
    (hz : ∀ p : Σ x : V, Fin (count x), f' (Sum.inr p) = 0) :
    ∑ x : V, f' (Sum.inl x) = ∑ z : V ⊕ (Σ x : V, Fin (count x)), f' z := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun p _ ↦ hz p, add_zero]

/-- Attaching `m` pendant edges at a vertex `v` that already has `≥ 2` leaf neighbors preserves
`romanKDominationNumber`. -/
theorem romanKDominationNumber_attachPendants_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) {v : V} (m : ℕ) (hr : 2 ≤ (G.leafNeighbors v).ncard) :
    (G.attachPendants (fun x ↦ if x = v then m else 0)).romanKDominationNumber k =
      G.romanKDominationNumber k := by
  classical
  let count : V → ℕ := fun x ↦ if x = v then m else 0
  let H := G.attachPendants count
  apply le_antisymm
  · obtain ⟨f, hf, hsum, hfv, _⟩ := G.exists_isRomanDomFunc_eq_and_leaf_eq_zero k hr
    let f' : V ⊕ (Σ x : V, Fin (count x)) → ℕ
      | Sum.inl x => f x
      | Sum.inr _ => 0
    have hf' : H.IsRomanDomFunc k f' := by
      rw [isRomanDomFunc_iff]
      refine ⟨fun | Sum.inl x => hf.le x | Sum.inr _ => Nat.zero_le _, fun z hz ↦ ?_⟩
      rcases z with u | ⟨x, i⟩
      · exact ((isRomanDomFunc_iff.mp hf).2 u hz).trans (Nat.add_le_add_left
          (neighborFinset_sum_attachPendants_le G count f f' (fun _ ↦ rfl) u) _)
      · have hxv : x = v := by
          by_contra hne
          dsimp [count] at i
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at i
          exact Fin.elim0 i
        have hmem : Sum.inl v ∈ H.neighborFinset (Sum.inr ⟨x, i⟩) :=
          (mem_neighborFinset H _ _).mpr (by simpa [H, count] using hxv.symm)
        calc k = f' (Sum.inl v) := by simp [f', hfv]
          _ ≤ ∑ y ∈ H.neighborFinset (Sum.inr ⟨x, i⟩), f' y :=
              Finset.single_le_sum (f := f') (fun _ _ ↦ Nat.zero_le _) hmem
          _ ≤ f' (Sum.inr ⟨x, i⟩) + ∑ y ∈ H.neighborFinset (Sum.inr ⟨x, i⟩), f' y :=
              Nat.le_add_left _ _
    refine (romanKDominationNumber_le_of_isRomanDomFunc hf').trans_eq ?_
    simp [f', hsum]
  · have hH_r := two_le_ncard_leafNeighbors_attachPendants m hr
    obtain ⟨f', hf', hsum', _, hleaf'⟩ := H.exists_isRomanDomFunc_eq_and_leaf_eq_zero k hH_r
    let f : V → ℕ := fun x ↦ f' (Sum.inl x)
    have hzero_inr := eq_zero_inr_of_leafNeighbors_attachPendants hleaf'
    have hf : G.IsRomanDomFunc k f := by
      rw [isRomanDomFunc_iff]
      refine ⟨fun x ↦ hf'.le (Sum.inl x), fun u hu ↦ ?_⟩
      have hdom := (isRomanDomFunc_iff.mp hf').2 (Sum.inl u) hu
      rw [← neighborFinset_sum_attachPendants_eq G count f' hzero_inr u] at hdom
      exact hdom
    exact (romanKDominationNumber_le_of_isRomanDomFunc hf).trans_eq
      ((sum_attachPendants_eq_inl count f' hzero_inr).trans hsum')

/-- Attaching `m` pendant edges at a vertex `v` that already has `≥ 2` leaf neighbors preserves
`strongRomanDominationNumber`. -/
theorem strongRomanDominationNumber_attachPendants_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {v : V} (m : ℕ) (hr : 2 ≤ (G.leafNeighbors v).ncard) :
    (G.attachPendants (fun x ↦ if x = v then m else 0)).strongRomanDominationNumber k =
      G.strongRomanDominationNumber k := by
  classical
  let count : V → ℕ := fun x ↦ if x = v then m else 0
  let H := G.attachPendants count
  apply le_antisymm
  · obtain ⟨f, hf, hsum, hfv, _⟩ := G.exists_isStrongRomanDomFunc_eq_and_leaf_eq_zero k hr
    let f' : V ⊕ (Σ x : V, Fin (count x)) → ℕ
      | Sum.inl x => f x
      | Sum.inr _ => 0
    have hf' : H.IsStrongRomanDomFunc k f' := by
      rw [isStrongRomanDomFunc_iff]
      refine ⟨fun | Sum.inl x => hf.le x | Sum.inr _ => Nat.zero_le _, fun z hz ↦ ?_⟩
      rcases z with u | ⟨x, i⟩
      · exact ((isStrongRomanDomFunc_iff.mp hf).2 u hz).trans (Nat.add_le_add_left
          (neighborFinset_sum_attachPendants_le G count (fun y ↦ if k < 2 * f y then f y else 0)
            (fun y ↦ if k < 2 * f' y then f' y else 0) (fun _ ↦ rfl) u) _)
      · have hxv : x = v := by
          by_contra hne
          dsimp [count] at i
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at i
          exact Fin.elim0 i
        have hkpos : 0 < k := by
          have : f' (Sum.inr ⟨x, i⟩) = 0 := rfl
          omega
        have hmem : Sum.inl v ∈ H.neighborFinset (Sum.inr ⟨x, i⟩) :=
          (mem_neighborFinset H _ _).mpr (by simpa [H, count] using hxv.symm)
        calc k = if k < 2 * f' (Sum.inl v) then f' (Sum.inl v) else 0 := by
              simp [f', hfv, show k < 2 * k by omega]
          _ ≤ ∑ y ∈ H.neighborFinset (Sum.inr ⟨x, i⟩), (if k < 2 * f' y then f' y else 0) :=
              Finset.single_le_sum (f := fun y ↦ if k < 2 * f' y then f' y else 0)
                (fun _ _ ↦ Nat.zero_le _) hmem
          _ ≤ f' (Sum.inr ⟨x, i⟩) +
              ∑ y ∈ H.neighborFinset (Sum.inr ⟨x, i⟩), (if k < 2 * f' y then f' y else 0) :=
              Nat.le_add_left _ _
    refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf').trans_eq ?_
    simp [f', hsum]
  · have hH_r := two_le_ncard_leafNeighbors_attachPendants m hr
    obtain ⟨f', hf', hsum', _, hleaf'⟩ := H.exists_isStrongRomanDomFunc_eq_and_leaf_eq_zero k hH_r
    let f : V → ℕ := fun x ↦ f' (Sum.inl x)
    have hzero_inr := eq_zero_inr_of_leafNeighbors_attachPendants hleaf'
    have hf : G.IsStrongRomanDomFunc k f := by
      rw [isStrongRomanDomFunc_iff]
      refine ⟨fun x ↦ hf'.le (Sum.inl x), fun u hu ↦ ?_⟩
      have hdom := (isStrongRomanDomFunc_iff.mp hf').2 (Sum.inl u) hu
      have hz' : ∀ p : Σ x : V, Fin (count x),
          (if k < 2 * f' (Sum.inr p) then f' (Sum.inr p) else 0) = 0 := fun p ↦ by
        simp [hzero_inr p]
      rw [← neighborFinset_sum_attachPendants_eq G count
        (fun y ↦ if k < 2 * f' y then f' y else 0) hz' u] at hdom
      exact hdom
    exact (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq
      ((sum_attachPendants_eq_inl count f' hzero_inr).trans hsum')

private theorem two_le_ncard_leafNeighbors_induce_compl [Finite V] {G : SimpleGraph V} {v w : V}
    (hw : w ∈ G.leafNeighbors v) (hr : 3 ≤ (G.leafNeighbors v).ncard) :
    ∃ hv : v ∈ ({w} : Set V)ᶜ,
      2 ≤ ((G.induce ({w} : Set V)ᶜ).leafNeighbors ⟨v, hv⟩).ncard := by
  classical
  have hv_mem : v ∈ ({w} : Set V)ᶜ := G.ne_of_adj hw.1
  refine ⟨hv_mem, ?_⟩
  let f : V → ↥({w} : Set V)ᶜ := fun x ↦ if hx : x = w then ⟨v, hv_mem⟩ else ⟨x, hx⟩
  have hf_ne : ∀ x (hx : x ∈ ({w} : Set V)ᶜ), f x = ⟨x, hx⟩ := fun x hx ↦ by
    dsimp [f]
    split_ifs with h
    · exact absurd h hx
    · rfl
  let S : Set V := G.leafNeighbors v \ {w}
  have hS_ncard : 2 ≤ S.ncard := by
    have hsub : (G.leafNeighbors v \ {w}) ∪ {w} = G.leafNeighbors v :=
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hw)
    have hcard : S.ncard + ({w} : Set V).ncard = (G.leafNeighbors v).ncard := by
      rw [← hsub, Set.ncard_union_eq Set.disjoint_sdiff_left]
    simp only [Set.ncard_singleton] at hcard
    omega
  have himg : f '' S ⊆ (G.induce ({w} : Set V)ᶜ).leafNeighbors ⟨v, hv_mem⟩ := by
    rintro _ ⟨x, ⟨hxL, hxw⟩, rfl⟩
    rw [hf_ne x hxw]
    refine ⟨hxL.1, ⟨⟨v, hv_mem⟩, hxL.1.symm,
      fun z hz ↦ Subtype.ext (hxL.2.eq_of_adj hz hxL.1.symm)⟩⟩
  have hinj : Set.InjOn f S := fun x hx y hy hxy ↦ by
    rw [hf_ne x hx.2, hf_ne y hy.2] at hxy
    exact congrArg Subtype.val hxy
  calc 2 ≤ S.ncard := hS_ncard
    _ = (f '' S).ncard := (hinj.ncard_image).symm
    _ ≤ _ := Set.ncard_le_ncard himg (Set.toFinite _)

private theorem neighborFinset_sum_induce_compl_eq (G : SimpleGraph V) (w : V) (g : V → ℕ)
    (hgw : g w = 0) (u : ↥({w} : Set V)ᶜ) [Fintype (G.neighborSet u.val)]
    [Fintype ((G.induce ({w} : Set V)ᶜ).neighborSet u)] :
    ∑ y ∈ G.neighborFinset u.val, g y =
      ∑ y ∈ (G.induce ({w} : Set V)ᶜ).neighborFinset u, g y.val := by
  classical
  let H := G.induce ({w} : Set V)ᶜ
  have hmap := Finset.sum_map (H.neighborFinset u) ⟨Subtype.val, Subtype.val_injective⟩ g
  simp only [Function.Embedding.coeFn_mk] at hmap
  rw [← hmap]
  refine (Finset.sum_subset_zero_on_sdiff (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact (mem_neighborFinset G u.val y.val).mpr ((mem_neighborFinset H u y).mp hy)
  · rcases Finset.mem_sdiff.mp hz with ⟨hzG, hzH⟩
    by_cases hzw : z = w
    · exact hzw ▸ hgw
    · exact absurd (Finset.mem_map.mpr ⟨(⟨z, hzw⟩ : ↥({w} : Set V)ᶜ),
        (mem_neighborFinset H u ⟨z, hzw⟩).mpr ((mem_neighborFinset G u.val z).mp hzG), rfl⟩) hzH

private theorem sum_induce_compl_eq_sum [Fintype V] [DecidableEq V] (w : V) (f : V → ℕ)
    (hfw : f w = 0) : ∑ x : ↥({w} : Set V)ᶜ, f x.val = ∑ x : V, f x := by
  have hsub := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ w)).symm
  rw [hfw, zero_add] at hsub
  rw [hsub]
  refine Finset.sum_bij (fun x _ ↦ x.val)
      (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Deleting a leaf neighbor `w` of a vertex `v` that has `≥ 3` leaf neighbors preserves
`romanKDominationNumber`. -/
theorem romanKDominationNumber_induce_compl_leaf_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) {v w : V} (hw : w ∈ G.leafNeighbors v) (hr : 3 ≤ (G.leafNeighbors v).ncard) :
    (G.induce ({w} : Set V)ᶜ).romanKDominationNumber k = G.romanKDominationNumber k := by
  classical
  let H := G.induce ({w} : Set V)ᶜ
  obtain ⟨hv_mem, hH_r⟩ := two_le_ncard_leafNeighbors_induce_compl hw hr
  have hr2 : 2 ≤ (G.leafNeighbors v).ncard := by omega
  apply le_antisymm
  · obtain ⟨f, hf, hsum, _, hfw⟩ := G.exists_isRomanDomFunc_eq_and_leaf_eq_zero k hr2
    let f' : ↥({w} : Set V)ᶜ → ℕ := fun x ↦ f x.val
    have hf' : H.IsRomanDomFunc k f' := by
      rw [isRomanDomFunc_iff]
      refine ⟨fun x ↦ hf.le x.val, fun u hu ↦ ?_⟩
      have hdom := (isRomanDomFunc_iff.mp hf).2 u.val hu
      rwa [neighborFinset_sum_induce_compl_eq G w f (hfw w hw) u] at hdom
    exact (romanKDominationNumber_le_of_isRomanDomFunc hf').trans_eq
      ((sum_induce_compl_eq_sum w f (hfw w hw)).trans hsum)
  · obtain ⟨f', hf', hsum', hfv', _⟩ := H.exists_isRomanDomFunc_eq_and_leaf_eq_zero k hH_r
    let f : V → ℕ := fun x ↦ if hx : x = w then 0 else f' ⟨x, hx⟩
    have hf_val : ∀ x : ↥({w} : Set V)ᶜ, f x.val = f' x := fun x ↦ by
      dsimp [f]; split_ifs with h <;> [exact absurd h x.property; rfl]
    have hf : G.IsRomanDomFunc k f := by
      rw [isRomanDomFunc_iff]
      refine ⟨fun x ↦ by dsimp [f]; split_ifs <;> [exact Nat.zero_le _; exact hf'.le _],
        fun u hu ↦ ?_⟩
      by_cases huw : u = w
      · subst huw
        have hv_memG : v ∈ G.neighborFinset u := (mem_neighborFinset G _ _).mpr hw.1.symm
        calc k = f v := by simp [f, G.ne_of_adj hw.1, hfv']
          _ ≤ ∑ y ∈ G.neighborFinset u, f y :=
              Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hv_memG
          _ ≤ f u + ∑ y ∈ G.neighborFinset u, f y := Nat.le_add_left _ _
      · have hfu : f u = f' ⟨u, huw⟩ := hf_val ⟨u, huw⟩
        rw [hfu] at hu
        have hdom := (isRomanDomFunc_iff.mp hf').2 ⟨u, huw⟩ hu
        have hsum_eq := (neighborFinset_sum_induce_compl_eq G w f (by simp [f]) ⟨u, huw⟩).trans
          (Finset.sum_congr rfl fun y _ ↦ hf_val y)
        rw [← hsum_eq, ← hfu] at hdom
        exact hdom
    refine (romanKDominationNumber_le_of_isRomanDomFunc hf).trans_eq ?_
    calc ∑ x : V, f x = ∑ x : ↥({w} : Set V)ᶜ, f x.val :=
          (sum_induce_compl_eq_sum w f (by simp [f])).symm
      _ = ∑ x : ↥({w} : Set V)ᶜ, f' x := Finset.sum_congr rfl fun x _ ↦ hf_val x
      _ = H.romanKDominationNumber k := hsum'

/-- Deleting a leaf neighbor `w` of a vertex `v` that has `≥ 3` leaf neighbors preserves
`strongRomanDominationNumber`. -/
theorem strongRomanDominationNumber_induce_compl_leaf_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {v w : V} (hw : w ∈ G.leafNeighbors v)
    (hr : 3 ≤ (G.leafNeighbors v).ncard) :
    (G.induce ({w} : Set V)ᶜ).strongRomanDominationNumber k =
      G.strongRomanDominationNumber k := by
  classical
  let H := G.induce ({w} : Set V)ᶜ
  obtain ⟨hv_mem, hH_r⟩ := two_le_ncard_leafNeighbors_induce_compl hw hr
  have hr2 : 2 ≤ (G.leafNeighbors v).ncard := by omega
  apply le_antisymm
  · obtain ⟨f, hf, hsum, _, hfw⟩ := G.exists_isStrongRomanDomFunc_eq_and_leaf_eq_zero k hr2
    let f' : ↥({w} : Set V)ᶜ → ℕ := fun x ↦ f x.val
    have hf' : H.IsStrongRomanDomFunc k f' := by
      rw [isStrongRomanDomFunc_iff]
      refine ⟨fun x ↦ hf.le x.val, fun u hu ↦ ?_⟩
      have hdom := (isStrongRomanDomFunc_iff.mp hf).2 u.val hu
      rwa [neighborFinset_sum_induce_compl_eq G w (fun y ↦ if k < 2 * f y then f y else 0)
        (by simp [hfw w hw]) u] at hdom
    exact (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf').trans_eq
      ((sum_induce_compl_eq_sum w f (hfw w hw)).trans hsum)
  · obtain ⟨f', hf', hsum', hfv', _⟩ := H.exists_isStrongRomanDomFunc_eq_and_leaf_eq_zero k hH_r
    let f : V → ℕ := fun x ↦ if hx : x = w then 0 else f' ⟨x, hx⟩
    have hf_val : ∀ x : ↥({w} : Set V)ᶜ, f x.val = f' x := fun x ↦ by
      dsimp [f]; split_ifs with h <;> [exact absurd h x.property; rfl]
    have hf : G.IsStrongRomanDomFunc k f := by
      rw [isStrongRomanDomFunc_iff]
      refine ⟨fun x ↦ by dsimp [f]; split_ifs <;> [exact Nat.zero_le _; exact hf'.le _],
        fun u hu ↦ ?_⟩
      by_cases huw : u = w
      · subst huw
        have hkpos : 0 < k := by
          have : f u = 0 := by simp [f]
          omega
        have hv_memG : v ∈ G.neighborFinset u := (mem_neighborFinset G _ _).mpr hw.1.symm
        calc k = if k < 2 * f v then f v else 0 := by
              simp [f, G.ne_of_adj hw.1, hfv', show k < 2 * k by omega]
          _ ≤ ∑ y ∈ G.neighborFinset u, (if k < 2 * f y then f y else 0) :=
              Finset.single_le_sum (f := fun y ↦ if k < 2 * f y then f y else 0)
                (fun _ _ ↦ Nat.zero_le _) hv_memG
          _ ≤ f u + ∑ y ∈ G.neighborFinset u, (if k < 2 * f y then f y else 0) :=
              Nat.le_add_left _ _
      · have hfu : f u = f' ⟨u, huw⟩ := hf_val ⟨u, huw⟩
        rw [hfu] at hu
        have hdom := (isStrongRomanDomFunc_iff.mp hf').2 ⟨u, huw⟩ hu
        have hsum_eq := (neighborFinset_sum_induce_compl_eq G w
          (fun y ↦ if k < 2 * f y then f y else 0) (by simp [f]) ⟨u, huw⟩).trans
          (Finset.sum_congr rfl fun y _ ↦ by rw [hf_val y])
        rw [← hsum_eq, ← hfu] at hdom
        exact hdom
    refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
    calc ∑ x : V, f x = ∑ x : ↥({w} : Set V)ᶜ, f x.val :=
          (sum_induce_compl_eq_sum w f (by simp [f])).symm
      _ = ∑ x : ↥({w} : Set V)ᶜ, f' x := Finset.sum_congr rfl fun x _ ↦ hf_val x
      _ = H.strongRomanDominationNumber k := hsum'

end PendantAttachment

/-! ### 2. Subdividing Pendant Edges and Optimal-Weight Lower Bounds -/

section PendantSubdivision

variable {W : Type*}

/-- The graph obtained from `H` by subdividing every pendant edge `{u, w}` (`w ∈ H.leafNeighbors u`)
with a fresh degree-2 vertex `Sum.inr ⟨w, hw⟩`. -/
def subdivideLeafNeighbors (H : SimpleGraph W) (u : W) :
    SimpleGraph (W ⊕ H.leafNeighbors u) where
  Adj
    | Sum.inl x, Sum.inl y =>
        H.Adj x y ∧ ¬ (x = u ∧ y ∈ H.leafNeighbors u) ∧ ¬ (y = u ∧ x ∈ H.leafNeighbors u)
    | Sum.inl x, Sum.inr w => x = u ∨ x = w.val
    | Sum.inr w, Sum.inl x => x = u ∨ x = w.val
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (x | w) (y | z) h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x | w) h
    · exact H.loopless.irrefl x h.1
    · exact h⟩

theorem subdivideLeafNeighbors_def (H : SimpleGraph W) (u : W) :
    (H.subdivideLeafNeighbors u).Adj = fun x y ↦ match x, y with
      | Sum.inl a, Sum.inl b =>
          H.Adj a b ∧ ¬ (a = u ∧ b ∈ H.leafNeighbors u) ∧ ¬ (b = u ∧ a ∈ H.leafNeighbors u)
      | Sum.inl a, Sum.inr w => a = u ∨ a = w.val
      | Sum.inr w, Sum.inl a => a = u ∨ a = w.val
      | Sum.inr _, Sum.inr _ => False := rfl

@[simp, grind =]
theorem subdivideLeafNeighbors_adj_inl_inl (H : SimpleGraph W) (u x y : W) :
    (H.subdivideLeafNeighbors u).Adj (Sum.inl x) (Sum.inl y) ↔
      H.Adj x y ∧ ¬ (x = u ∧ y ∈ H.leafNeighbors u) ∧ ¬ (y = u ∧ x ∈ H.leafNeighbors u) :=
  Iff.rfl

@[simp, grind =]
theorem subdivideLeafNeighbors_adj_inl_inr (H : SimpleGraph W) (u x : W)
    (w : H.leafNeighbors u) :
    (H.subdivideLeafNeighbors u).Adj (Sum.inl x) (Sum.inr w) ↔ x = u ∨ x = w.val := Iff.rfl

@[simp, grind =]
theorem subdivideLeafNeighbors_adj_inr_inl (H : SimpleGraph W) (u : W)
    (w : H.leafNeighbors u) (x : W) :
    (H.subdivideLeafNeighbors u).Adj (Sum.inr w) (Sum.inl x) ↔ x = u ∨ x = w.val := Iff.rfl

@[simp, grind =]
theorem subdivideLeafNeighbors_adj_inr_inr (H : SimpleGraph W) (u : W)
    (w₁ w₂ : H.leafNeighbors u) :
    (H.subdivideLeafNeighbors u).Adj (Sum.inr w₁) (Sum.inr w₂) ↔ False := Iff.rfl

private theorem neighborFinset_subdivideLeafNeighbors_inl_leaf (H : SimpleGraph W) (u : W)
    (w : H.leafNeighbors u)
    [Fintype ((H.subdivideLeafNeighbors u).neighborSet (Sum.inl w.val))] :
    (H.subdivideLeafNeighbors u).neighborFinset (Sum.inl w.val) = {Sum.inr w} := by
  classical
  ext (x | q)
  · simp only [mem_neighborFinset, subdivideLeafNeighbors_adj_inl_inl, Finset.mem_singleton,
      reduceCtorEq, iff_false, not_and]
    intro hwx _ h
    exact h (w.property.2.eq_of_adj hwx w.property.1.symm) w.property
  · simp only [mem_neighborFinset, subdivideLeafNeighbors_adj_inl_inr, Finset.mem_singleton,
      Sum.inr.injEq, Subtype.ext_iff]
    exact ⟨fun h ↦ h.elim (fun hwu ↦ absurd hwu (H.ne_of_adj w.property.1.symm)) Eq.symm,
      fun h ↦ Or.inr h.symm⟩

private theorem neighborFinset_subdivideLeafNeighbors_inr [DecidableEq W]
    (H : SimpleGraph W) (u : W) (w : H.leafNeighbors u)
    [Fintype ((H.subdivideLeafNeighbors u).neighborSet (Sum.inr w))] :
    (H.subdivideLeafNeighbors u).neighborFinset (Sum.inr w) = {Sum.inl u, Sum.inl w.val} := by
  ext (x | q) <;> simp only [mem_neighborFinset, subdivideLeafNeighbors_adj_inr_inl,
    subdivideLeafNeighbors_adj_inr_inr, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    reduceCtorEq, or_self]

private theorem sum_subdivideLeafNeighbors_split [Fintype W] (H : SimpleGraph W) (u : W)
    [Fintype (H.leafNeighbors u)] (sRest : Finset W)
    (hsRest : ∀ x : W, x ∈ sRest ↔ x ≠ u ∧ x ∉ H.leafNeighbors u)
    (g : W ⊕ H.leafNeighbors u → ℕ) :
    ∑ z : W ⊕ H.leafNeighbors u, g z =
      g (Sum.inl u) + ∑ w : H.leafNeighbors u, (g (Sum.inr w) + g (Sum.inl w.val)) +
        ∑ x ∈ sRest, g (Sum.inl x) := by
  classical
  rw [Fintype.sum_sum_type]
  let sL : Finset W := (H.leafNeighbors u).toFinset
  have hdisj_uL : u ∉ sL := fun hm ↦
    H.loopless.irrefl u ((Set.mem_toFinset.mp hm : u ∈ H.leafNeighbors u).1)
  have hdisj_uR : u ∉ sRest := fun hm ↦ ((hsRest u).mp hm).1 rfl
  have hdisj_LR : Disjoint sL sRest := Finset.disjoint_left.mpr fun x h1 h2 ↦
    ((hsRest x).mp h2).2 ((Set.mem_toFinset).mp h1)
  have huniv : insert u sL ∪ sRest = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, sL, Set.mem_toFinset, hsRest,
      Finset.mem_univ, iff_true]
    tauto
  have hW : ∑ x : W, g (Sum.inl x) =
      g (Sum.inl u) + (∑ x ∈ sL, g (Sum.inl x)) + ∑ x ∈ sRest, g (Sum.inl x) := by
    rw [← huniv, Finset.sum_union (Finset.disjoint_insert_left.mpr ⟨hdisj_uR, hdisj_LR⟩),
      Finset.sum_insert hdisj_uL]
  have hL : ∑ w : H.leafNeighbors u, g (Sum.inl w.val) = ∑ x ∈ sL, g (Sum.inl x) := by
    refine Finset.sum_bij (fun w _ ↦ w.val) (fun w _ ↦ (Set.mem_toFinset).mpr w.property)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Set.mem_toFinset).mp hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hW, ← hL, Finset.sum_add_distrib]
  ring

/-- **Subdivided Pendant Vanishing (Even `k`)**: if `k` is even and every optimal $k$-RDF of
`H.subdivideLeafNeighbors u` assigns `< k / 2` to `Sum.inl u`, then `u` has no leaf neighbors
in `H`. -/
theorem ncard_leafNeighbors_eq_zero_of_subdivideLeafNeighbors [Fintype W]
    (H : SimpleGraph W) (u : W) [Fintype (H.leafNeighbors u)] {k : ℕ} (hk : Even k)
    (hu : ∀ f : W ⊕ H.leafNeighbors u → ℕ,
      (H.subdivideLeafNeighbors u).IsRomanDomFunc k f →
      ∑ x : W ⊕ H.leafNeighbors u, f x = (H.subdivideLeafNeighbors u).romanKDominationNumber k →
      2 * f (Sum.inl u) < k) :
    (H.leafNeighbors u).ncard = 0 := by
  classical
  let G := H.subdivideLeafNeighbors u
  by_contra hne
  have hnc : (H.leafNeighbors u).ncard = Fintype.card (H.leafNeighbors u) := by
    rw [← Nat.card_coe_set_eq (H.leafNeighbors u), Nat.card_eq_fintype_card]
  have hr_pos : 1 ≤ Fintype.card (H.leafNeighbors u) := by omega
  obtain ⟨m, hm⟩ := hk
  have hk_eq : k = 2 * m := by omega
  obtain ⟨f, hf, hsum⟩ := G.exists_isRomanDomFunc_sum_eq k
  have hfu_lt : 2 * f (Sum.inl u) < k := hu f hf hsum
  have hfu_le : f (Sum.inl u) ≤ m := by omega
  have hpair : ∀ w : H.leafNeighbors u, k - f (Sum.inl u) ≤ f (Sum.inr w) + f (Sum.inl w.val) := by
    intro w
    have hnb_w := neighborFinset_subdivideLeafNeighbors_inl_leaf H u w
    have hnb_v := neighborFinset_subdivideLeafNeighbors_inr H u w
    have hne_uw : Sum.inl u ≠ (Sum.inl w.val : W ⊕ H.leafNeighbors u) := fun h ↦
      H.ne_of_adj w.property.1 (Sum.inl.inj h)
    by_cases hw_lt : 2 * f (Sum.inl w.val) < k
    · have hd := (isRomanDomFunc_iff.mp hf).2 (Sum.inl w.val) hw_lt
      rw [hnb_w, Finset.sum_singleton] at hd
      omega
    · by_cases hv_lt : 2 * f (Sum.inr w) < k
      · have hd := (isRomanDomFunc_iff.mp hf).2 (Sum.inr w) hv_lt
        rw [hnb_v, Finset.sum_pair hne_uw] at hd
        omega
      · omega
  let f' : W ⊕ H.leafNeighbors u → ℕ
    | Sum.inl x => if x = u ∨ x ∈ H.leafNeighbors u then m else f (Sum.inl x)
    | Sum.inr _ => 0
  have hf'_u : f' (Sum.inl u) = m :=
    ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
  have hf'_L : ∀ x ∈ H.leafNeighbors u, f' (Sum.inl x) = m := fun x hx ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hx) h
  have hf'_out : ∀ x, x ≠ u → x ∉ H.leafNeighbors u → f' (Sum.inl x) = f (Sum.inl x) :=
    fun x h1 h2 ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨h1, h2⟩)
  have hf'_dom : G.IsRomanDomFunc k f' := by
    rw [isRomanDomFunc_iff]
    refine ⟨fun z ↦ ?_, fun z hz ↦ ?_⟩
    · rcases z with x | _
      · dsimp [f']; split_ifs <;> [omega; exact hf.le (Sum.inl x)]
      · exact Nat.zero_le k
    · rcases z with x | w
      · have hne_u : x ≠ u := fun h ↦ by subst h; rw [hf'_u] at hz; omega
        have hne_L : x ∉ H.leafNeighbors u := fun h ↦ by rw [hf'_L x h] at hz; omega
        have hfx : f' (Sum.inl x) = f (Sum.inl x) := hf'_out x hne_u hne_L
        rw [hfx] at hz ⊢
        refine ((isRomanDomFunc_iff.mp hf).2 (Sum.inl x) hz).trans
          (Nat.add_le_add_left (Finset.sum_le_sum fun y hy ↦ ?_) _)
        rw [mem_neighborFinset] at hy
        rcases y with y | q
        · simp only [G, subdivideLeafNeighbors_adj_inl_inl] at hy
          have hy_not_L : y ∉ H.leafNeighbors u := fun hq ↦
            hne_u (hq.2.eq_of_adj hy.1.symm hq.1.symm)
          by_cases hyu : y = u
          · subst hyu
            rw [hf'_u]
            omega
          · rw [hf'_out y hyu hy_not_L]
        · simp only [G, subdivideLeafNeighbors_adj_inl_inr] at hy
          rcases hy with rfl | rfl
          · exact absurd rfl hne_u
          · exact absurd q.property hne_L
      · have hne_uw : Sum.inl u ≠ (Sum.inl w.val : W ⊕ H.leafNeighbors u) := fun h ↦
          H.ne_of_adj w.property.1 (Sum.inl.inj h)
        rw [neighborFinset_subdivideLeafNeighbors_inr H u w, Finset.sum_pair hne_uw, hf'_u,
          hf'_L w.val w.property]
        omega
  have hsum_le : ∑ z : W ⊕ H.leafNeighbors u, f' z ≤ ∑ z : W ⊕ H.leafNeighbors u, f z := by
    let sRest : Finset W := Finset.univ.filter fun x : W ↦ x ≠ u ∧ x ∉ H.leafNeighbors u
    have hsRest : ∀ x : W, x ∈ sRest ↔ x ≠ u ∧ x ∉ H.leafNeighbors u := fun _ ↦ by
      simp [sRest]
    rw [sum_subdivideLeafNeighbors_split H u sRest hsRest f',
      sum_subdivideLeafNeighbors_split H u sRest hsRest f]
    have hrest : ∑ x ∈ sRest, f' (Sum.inl x) = ∑ x ∈ sRest, f (Sum.inl x) :=
      Finset.sum_congr rfl fun x hx ↦ hf'_out x ((hsRest x).mp hx).1 ((hsRest x).mp hx).2
    have hsub_f' : f' (Sum.inl u) +
        ∑ w : H.leafNeighbors u, (f' (Sum.inr w) + f' (Sum.inl w.val)) =
        m + Fintype.card (H.leafNeighbors u) * m := by
      rw [hf'_u]
      have hsum_w : ∑ w : H.leafNeighbors u, (f' (Sum.inr w) + f' (Sum.inl w.val)) =
          ∑ _w : H.leafNeighbors u, m := Finset.sum_congr rfl fun w _ ↦ by
        change 0 + f' (Sum.inl w.val) = m
        rw [zero_add, hf'_L w.val w.property]
      rw [hsum_w, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hsub_f : m + Fintype.card (H.leafNeighbors u) * m ≤
        f (Sum.inl u) + ∑ w : H.leafNeighbors u, (f (Sum.inr w) + f (Sum.inl w.val)) := by
      have hsum_ge : Fintype.card (H.leafNeighbors u) * (k - f (Sum.inl u)) ≤
          ∑ w : H.leafNeighbors u, (f (Sum.inr w) + f (Sum.inl w.val)) := by
        calc Fintype.card (H.leafNeighbors u) * (k - f (Sum.inl u))
            = ∑ _w : H.leafNeighbors u, (k - f (Sum.inl u)) := by simp
          _ ≤ ∑ w : H.leafNeighbors u, (f (Sum.inr w) + f (Sum.inl w.val)) :=
              Finset.sum_le_sum fun w _ ↦ hpair w
      have halg : m + Fintype.card (H.leafNeighbors u) * m ≤
          f (Sum.inl u) + Fintype.card (H.leafNeighbors u) * (k - f (Sum.inl u)) := by
        zify [hfu_le, show f (Sum.inl u) ≤ k by omega]
        nlinarith [hr_pos, hk_eq]
      omega
    rw [hrest, hsub_f']
    omega
  have hsum_eq : ∑ z : W ⊕ H.leafNeighbors u, f' z = G.romanKDominationNumber k :=
    le_antisymm (hsum_le.trans_eq hsum) (romanKDominationNumber_le_of_isRomanDomFunc hf'_dom)
  have hbad := hu f' hf'_dom hsum_eq
  rw [hf'_u] at hbad
  omega

/-- **Subdivided Pendant Bound (Odd `k`)**: if `k ≥ 2` is odd and every optimal $k$-SRDF of
`H.subdivideLeafNeighbors u` assigns `< k / 2` to `Sum.inl u`, then `u` has at most one leaf
neighbor in `H`. -/
theorem ncard_leafNeighbors_le_one_of_subdivideLeafNeighbors [Fintype W]
    (H : SimpleGraph W) (u : W) [Fintype (H.leafNeighbors u)] {k : ℕ}
    (hk2 : 2 ≤ k) (hk : Odd k)
    (hu : ∀ f : W ⊕ H.leafNeighbors u → ℕ,
      (H.subdivideLeafNeighbors u).IsStrongRomanDomFunc k f →
      ∑ x : W ⊕ H.leafNeighbors u, f x =
        (H.subdivideLeafNeighbors u).strongRomanDominationNumber k →
      2 * f (Sum.inl u) < k) :
    (H.leafNeighbors u).ncard ≤ 1 := by
  classical
  let G := H.subdivideLeafNeighbors u
  by_contra hgt
  have hnc : (H.leafNeighbors u).ncard = Fintype.card (H.leafNeighbors u) := by
    rw [← Nat.card_coe_set_eq (H.leafNeighbors u), Nat.card_eq_fintype_card]
  have hr_ge2 : 2 ≤ Fintype.card (H.leafNeighbors u) := by omega
  obtain ⟨m, hm⟩ := hk
  have hm_pos : 1 ≤ m := by omega
  let h := m + 1
  have hk_eq : k = 2 * m + 1 := by omega
  have h_le_k : h ≤ k := by omega
  have hk_lt_2h : k < 2 * h := by omega
  obtain ⟨f, hf, hsum, hnorm⟩ := G.exists_isStrongRomanDomFunc_zero_or_two_mul_ge k
  have hfu_lt : 2 * f (Sum.inl u) < k := hu f hf hsum
  have hfu0 : f (Sum.inl u) = 0 := (hnorm (Sum.inl u)).resolve_right (by omega)
  have hpair : ∀ w : H.leafNeighbors u, k ≤ f (Sum.inr w) + f (Sum.inl w.val) := by
    intro w
    have hnb_w := neighborFinset_subdivideLeafNeighbors_inl_leaf H u w
    have hnb_v := neighborFinset_subdivideLeafNeighbors_inr H u w
    have hne_uw : Sum.inl u ≠ (Sum.inl w.val : W ⊕ H.leafNeighbors u) := fun h' ↦
      H.ne_of_adj w.property.1 (Sum.inl.inj h')
    by_cases hw_lt : 2 * f (Sum.inl w.val) < k
    · have hd := (isStrongRomanDomFunc_iff.mp hf).2 (Sum.inl w.val) hw_lt
      rw [hnb_w, Finset.sum_singleton] at hd
      split_ifs at hd <;> omega
    · by_cases hv_lt : 2 * f (Sum.inr w) < k
      · have hd := (isStrongRomanDomFunc_iff.mp hf).2 (Sum.inr w) hv_lt
        rw [hnb_v, Finset.sum_pair hne_uw, hfu0] at hd
        simp only [mul_zero, show ¬ k < 0 by omega] at hd
        split_ifs at hd <;> omega
      · omega
  let f' : W ⊕ H.leafNeighbors u → ℕ
    | Sum.inl x => if x = u ∨ x ∈ H.leafNeighbors u then h else f (Sum.inl x)
    | Sum.inr _ => 0
  have hf'_u : f' (Sum.inl u) = h :=
    ite_eq_left_iff.mpr fun h' ↦ absurd (Or.inl rfl) h'
  have hf'_L : ∀ x ∈ H.leafNeighbors u, f' (Sum.inl x) = h := fun x hx ↦
    ite_eq_left_iff.mpr fun h' ↦ absurd (Or.inr hx) h'
  have hf'_out : ∀ x, x ≠ u → x ∉ H.leafNeighbors u → f' (Sum.inl x) = f (Sum.inl x) :=
    fun x h1 h2 ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_or.mpr ⟨h1, h2⟩)
  have hf'_dom : G.IsStrongRomanDomFunc k f' := by
    rw [isStrongRomanDomFunc_iff]
    refine ⟨fun z ↦ ?_, fun z hz ↦ ?_⟩
    · rcases z with x | _
      · dsimp [f']; split_ifs <;> [exact h_le_k; exact hf.le (Sum.inl x)]
      · exact Nat.zero_le k
    · rcases z with x | w
      · have hne_u : x ≠ u := fun h' ↦ by subst h'; rw [hf'_u] at hz; omega
        have hne_L : x ∉ H.leafNeighbors u := fun h' ↦ by rw [hf'_L x h'] at hz; omega
        have hfx : f' (Sum.inl x) = f (Sum.inl x) := hf'_out x hne_u hne_L
        rw [hfx] at hz ⊢
        refine ((isStrongRomanDomFunc_iff.mp hf).2 (Sum.inl x) hz).trans
          (Nat.add_le_add_left (Finset.sum_le_sum fun y hy ↦ ?_) _)
        rw [mem_neighborFinset] at hy
        rcases y with y | q
        · simp only [G, subdivideLeafNeighbors_adj_inl_inl] at hy
          have hy_not_L : y ∉ H.leafNeighbors u := fun hq ↦
            hne_u (hq.2.eq_of_adj hy.1.symm hq.1.symm)
          by_cases hyu : y = u
          · subst hyu
            simp [hfu0]
          · rw [hf'_out y hyu hy_not_L]
        · simp only [G, subdivideLeafNeighbors_adj_inl_inr] at hy
          rcases hy with rfl | rfl
          · exact absurd rfl hne_u
          · exact absurd q.property hne_L
      · have hne_uw : Sum.inl u ≠ (Sum.inl w.val : W ⊕ H.leafNeighbors u) := fun h' ↦
          H.ne_of_adj w.property.1 (Sum.inl.inj h')
        rw [neighborFinset_subdivideLeafNeighbors_inr H u w, Finset.sum_pair hne_uw, hf'_u,
          hf'_L w.val w.property]
        simp only [hk_lt_2h, ↓reduceIte]
        dsimp [h]
        omega
  have hsum_le : ∑ z : W ⊕ H.leafNeighbors u, f' z ≤ ∑ z : W ⊕ H.leafNeighbors u, f z := by
    let sRest : Finset W := Finset.univ.filter fun x : W ↦ x ≠ u ∧ x ∉ H.leafNeighbors u
    have hsRest : ∀ x : W, x ∈ sRest ↔ x ≠ u ∧ x ∉ H.leafNeighbors u := fun _ ↦ by
      simp [sRest]
    rw [sum_subdivideLeafNeighbors_split H u sRest hsRest f',
      sum_subdivideLeafNeighbors_split H u sRest hsRest f]
    have hrest : ∑ x ∈ sRest, f' (Sum.inl x) = ∑ x ∈ sRest, f (Sum.inl x) :=
      Finset.sum_congr rfl fun x hx ↦ hf'_out x ((hsRest x).mp hx).1 ((hsRest x).mp hx).2
    have hsub_f' : f' (Sum.inl u) +
        ∑ w : H.leafNeighbors u, (f' (Sum.inr w) + f' (Sum.inl w.val)) =
        h + Fintype.card (H.leafNeighbors u) * h := by
      rw [hf'_u]
      have hsum_w : ∑ w : H.leafNeighbors u, (f' (Sum.inr w) + f' (Sum.inl w.val)) =
          ∑ _w : H.leafNeighbors u, h := Finset.sum_congr rfl fun w _ ↦ by
        change 0 + f' (Sum.inl w.val) = h
        rw [zero_add, hf'_L w.val w.property]
      rw [hsum_w, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hsub_f : h + Fintype.card (H.leafNeighbors u) * h ≤
        f (Sum.inl u) + ∑ w : H.leafNeighbors u, (f (Sum.inr w) + f (Sum.inl w.val)) := by
      have hsum_ge : Fintype.card (H.leafNeighbors u) * k ≤
          ∑ w : H.leafNeighbors u, (f (Sum.inr w) + f (Sum.inl w.val)) := by
        calc Fintype.card (H.leafNeighbors u) * k
            = ∑ _w : H.leafNeighbors u, k := by simp
          _ ≤ ∑ w : H.leafNeighbors u, (f (Sum.inr w) + f (Sum.inl w.val)) :=
              Finset.sum_le_sum fun w _ ↦ hpair w
      have halg : h + Fintype.card (H.leafNeighbors u) * h ≤
          Fintype.card (H.leafNeighbors u) * k := by
        dsimp [h]
        nlinarith [hr_ge2, hm_pos, hk_eq]
      omega
    rw [hrest, hsub_f']
    omega
  have hsum_eq : ∑ z : W ⊕ H.leafNeighbors u, f' z = G.strongRomanDominationNumber k :=
    le_antisymm (hsum_le.trans_eq hsum)
      (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf'_dom)
  have hbad := hu f' hf'_dom hsum_eq
  rw [hf'_u] at hbad
  omega

end PendantSubdivision

end SimpleGraph
