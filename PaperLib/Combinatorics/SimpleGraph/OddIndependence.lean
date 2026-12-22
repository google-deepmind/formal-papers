module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Odd Independence, Strong Odd Colorings, and Graph Squares

Reusable Layer-3 foundations for odd independent sets, the odd independence number
$\alpha_{\mathrm{od}}(G)$, strong odd colorings, the strong odd chromatic number
$\chi_{\mathrm{so}}(G)$, graph squares and claw-freeness, and forbidden/forcing pairs on
canonical Mathlib `SimpleGraph` carriers (finite or infinite).

## Main declarations

- **Graph square & claw-freeness**: `SimpleGraph.square`,
  `SimpleGraph.square_eq_top_of_ediam_le_two`, `SimpleGraph.Iso.square`, `SimpleGraph.IsClawFree`,
  `SimpleGraph.IsIndepSet.ncard_neighborSet_inter_le_of_subset_iUnion_isClique`,
  `SimpleGraph.indepSetFreeOn_neighborSet_of_subset_iUnion_isClique`.
- **Odd independence**: `SimpleGraph.IsOddIndepSet`,
  `SimpleGraph.isOddIndepSet_iff_ncard_mem_zero_one_three`, `SimpleGraph.oddIndepNumberENat`,
  `SimpleGraph.oddIndepNumber`, `SimpleGraph.oddIndepNumberENat_eq_top_or_eq_one_of_forall_finite`,
  `SimpleGraph.oddIndepNumber_eq_one_of_forall_finite_of_forall_not_infinite`,
  `SimpleGraph.IsClawFree.isOddIndepSet_iff_square_isIndepSet`,
  `SimpleGraph.IsClawFree.oddIndepNumber_eq_indepNum_square`.
- **Strong odd colorings**: `SimpleGraph.IsStrongOddColoring`,
  `SimpleGraph.strongOddChromaticNumberENat`, `SimpleGraph.strongOddChromaticNumber`,
  `SimpleGraph.card_le_oddIndepNumber_mul_strongOddChromaticNumber`,
  `SimpleGraph.strongOddChromaticNumber_eq_card_iff_oddIndepNumber_eq_one`,
  `SimpleGraph.strongOddChromaticNumberENat_eq_top_of_infinite_isClique`.
- **Forbidden & forcing pairs**: `SimpleGraph.IsForbiddenPair`, `SimpleGraph.IsForcingPair`,
  `SimpleGraph.IsOddIndepSet.not_mem_or_not_mem_of_isForbiddenPair`,
  `SimpleGraph.IsOddIndepSet.not_mem_or_not_mem_of_isForcingPair`,
  `SimpleGraph.not_isForbiddenPair_of_infinite_diff`,
  `SimpleGraph.not_isForcingPair_of_infinite_diff`.
- **Witnesses**: `SimpleGraph.forcingWitnessGraph` and positive/negative witnesses on `Fin 2`–`5`.

## References

* Yoshimi Egawa, Mikio Kano, Kenta Ozeki, *Spanning path-cycle systems with given end-vertices
  in regular graphs (full version)*, arXiv:2508.11302 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Graph Square and Claw-Freeness -/

section SquareAndClawFree

variable {V W : Type*}

/-- The **square** $G^2$ of a simple graph `G`: two distinct vertices are adjacent in `G.square`
iff they are adjacent in `G` or share a common neighbor in `G`. -/
def square (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.elim (fun ha ↦ Or.inl ha.symm) fun ⟨w, h1, h2⟩ ↦ Or.inr ⟨w, h2.symm, h1.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma square_def (G : SimpleGraph V) :
    G.square.Adj = fun u v ↦ u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) := rfl

@[simp, grind =] lemma square_adj_iff (G : SimpleGraph V) (u v : V) :
    G.square.Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) := Iff.rfl

lemma le_square (G : SimpleGraph V) : G ≤ G.square := fun _ _ h ↦ ⟨h.ne, Or.inl h⟩

lemma square_eq_top_iff (G : SimpleGraph V) :
    G.square = ⊤ ↔ ∀ ⦃u v : V⦄, u ≠ v → G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  simp only [SimpleGraph.ext_iff, funext_iff, eq_iff_iff, square_adj_iff, top_adj]
  exact ⟨fun h u v huv ↦ ((h u v).mpr huv).2, fun h u v ↦ ⟨fun hu ↦ hu.1, fun huv ↦ ⟨huv, h huv⟩⟩⟩

/-- Any graph of extended diameter at most `2` has complete square. -/
theorem square_eq_top_of_ediam_le_two (G : SimpleGraph V) (h : G.ediam ≤ 2) : G.square = ⊤ :=
  G.square_eq_top_iff.mpr fun u v huv ↦ by
    by_cases hadj : G.Adj u v
    · exact Or.inl hadj
    · obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp fun hempty ↦
        not_lt_of_ge (G.edist_le_ediam.trans h) (G.two_lt_edist_iff.mpr ⟨huv, hadj, hempty⟩)
      exact Or.inr ⟨w, hw.1, hw.2.symm⟩

/-- A graph isomorphism induces an isomorphism between the graph squares. -/
def Iso.square {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.square ≃g H.square where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [RelIso.coe_fn_toEquiv, square_adj_iff, e.injective.ne_iff, e.map_adj_iff]
    refine and_congr_right fun _ ↦ or_congr_right
      ⟨fun ⟨w, h1, h2⟩ ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using h1),
        e.map_adj_iff.mp (by simpa using h2)⟩,
      fun ⟨w, h1, h2⟩ ↦ ⟨e w, e.map_adj_iff.mpr h1, e.map_adj_iff.mpr h2⟩⟩

@[simp] lemma Iso.square_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    e.square v = e v := rfl

/-- A graph `G` is **claw-free** if no vertex has three pairwise nonadjacent neighbors,
equivalently `G.IndepSetFreeOn (G.neighborSet v) 3` for every vertex `v`. -/
def IsClawFree (G : SimpleGraph V) : Prop := ∀ v, G.IndepSetFreeOn (G.neighborSet v) 3

lemma isClawFree_def (G : SimpleGraph V) :
    G.IsClawFree = ∀ v, G.IndepSetFreeOn (G.neighborSet v) 3 := rfl

@[simp, grind =] lemma isClawFree_iff (G : SimpleGraph V) :
    G.IsClawFree ↔ ∀ v (t : Finset V), (t : Set V) ⊆ G.neighborSet v → ¬ G.IsNIndepSet 3 t :=
  Iff.rfl

private lemma isClawFree_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsClawFree) : H.IsClawFree := fun w t ht hnt ↦ by
  let t' : Finset V := t.map e.symm.toEquiv.toEmbedding
  refine hG (e.symm w) (t := t') (fun _ hx ↦ ?_) ⟨fun _ hx _ hy hxy hadj ↦ ?_,
    by simpa [t'] using hnt.card_eq⟩
  · obtain ⟨y, hy, rfl⟩ := by simpa [t'] using hx
    exact e.symm.map_adj_iff.mpr (ht hy)
  · obtain ⟨a, ha, rfl⟩ := by simpa [t'] using hx
    obtain ⟨b, hb, rfl⟩ := by simpa [t'] using hy
    exact hnt.isIndepSet ha hb (fun h ↦ hxy (congrArg e.symm h)) (e.symm.map_adj_iff.mp hadj)

lemma Iso.isClawFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsClawFree ↔ H.IsClawFree := ⟨isClawFree_of_iso e, isClawFree_of_iso e.symm⟩

/-- A clique and an independent set meet in at most one vertex. -/
lemma IsClique.subsingleton_inter_isIndepSet {G : SimpleGraph V} {C S : Set V}
    (hC : G.IsClique C) (hS : G.IsIndepSet S) : (C ∩ S).Subsingleton := fun _ hx _ hy ↦
  by_contra fun hxy ↦ hS hx.2 hy.2 hxy (hC hx.1 hy.1 hxy)

/-- If `G.neighborSet v` is covered by finitely many cliques, it meets every independent set in a
finite set. -/
lemma IsIndepSet.finite_neighborSet_inter_of_subset_iUnion_isClique {G : SimpleGraph V}
    {ι : Type*} [Finite ι] {C : ι → Set V} {v : V} {S : Set V} (hS : G.IsIndepSet S)
    (hC : ∀ i, G.IsClique (C i)) (hsub : G.neighborSet v ⊆ ⋃ i, C i) :
    (G.neighborSet v ∩ S).Finite :=
  (Set.finite_iUnion fun i ↦ ((hC i).subsingleton_inter_isIndepSet hS).finite).subset fun _ hu ↦
    let ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hu.1); Set.mem_iUnion.mpr ⟨i, hi, hu.2⟩

/-- If `G.neighborSet v` is covered by `Fintype.card ι` cliques, then it meets every independent
set in at most `Fintype.card ι` vertices. -/
theorem IsIndepSet.ncard_neighborSet_inter_le_of_subset_iUnion_isClique {G : SimpleGraph V}
    {ι : Type*} [Fintype ι] {C : ι → Set V} {v : V} {S : Set V} (hS : G.IsIndepSet S)
    (hC : ∀ i, G.IsClique (C i)) (hsub : G.neighborSet v ⊆ ⋃ i, C i) :
    (G.neighborSet v ∩ S).ncard ≤ Fintype.card ι := by
  classical
  have hfin := hS.finite_neighborSet_inter_of_subset_iUnion_isClique hC hsub
  have hfinI : ∀ i, (C i ∩ S).Finite := fun i ↦ ((hC i).subsingleton_inter_isIndepSet hS).finite
  have hsubF : hfin.toFinset ⊆ Finset.univ.biUnion fun i ↦ (hfinI i).toFinset := fun _ hu ↦ by
    obtain ⟨hnu, huS⟩ := hfin.mem_toFinset.mp hu
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hnu)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hfinI i).mem_toFinset.mpr ⟨hi, huS⟩⟩
  calc (G.neighborSet v ∩ S).ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
    _ ≤ (Finset.univ.biUnion fun i ↦ (hfinI i).toFinset).card := Finset.card_le_card hsubF
    _ ≤ ∑ i : ι, (hfinI i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦
        Finset.card_le_one.mpr fun _ ha _ hb ↦ (hC i).subsingleton_inter_isIndepSet hS
          ((hfinI i).mem_toFinset.mp ha) ((hfinI i).mem_toFinset.mp hb)
    _ = Fintype.card ι := by simp

/-- If `G.neighborSet v` is covered by `Fintype.card ι` cliques, then `G` has no independent set
of size `Fintype.card ι + 1` inside `G.neighborSet v`. -/
theorem indepSetFreeOn_neighborSet_of_subset_iUnion_isClique {G : SimpleGraph V}
    {ι : Type*} [Fintype ι] {C : ι → Set V} {v : V} (hC : ∀ i, G.IsClique (C i))
    (hsub : G.neighborSet v ⊆ ⋃ i, C i) :
    G.IndepSetFreeOn (G.neighborSet v) (Fintype.card ι + 1) := fun t ht hnt ↦ by
  have hle := hnt.isIndepSet.ncard_neighborSet_inter_le_of_subset_iUnion_isClique hC hsub
  rw [Set.inter_eq_right.mpr ht, Set.ncard_coe_finset, hnt.card_eq] at hle; omega

end SquareAndClawFree

/-! ### 2. Odd Independent Sets and Odd Independence Number -/

section OddIndependence

variable {V W : Type*}

/-- A set of vertices `S` is an **odd independent set** of `G` if `S` is independent and every
vertex `v ∉ S` has either zero or an odd (hence finite) number of neighbors in `S`. -/
def IsOddIndepSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ ∀ v ∉ S, G.neighborSet v ∩ S = ∅ ∨ Odd (G.neighborSet v ∩ S).ncard

lemma isOddIndepSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsOddIndepSet S =
      (G.IsIndepSet S ∧ ∀ v ∉ S, G.neighborSet v ∩ S = ∅ ∨ Odd (G.neighborSet v ∩ S).ncard) := rfl

@[grind =] lemma isOddIndepSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsOddIndepSet S ↔
      G.IsIndepSet S ∧ ∀ v ∉ S, G.neighborSet v ∩ S = ∅ ∨ Odd (G.neighborSet v ∩ S).ncard :=
  Iff.rfl

lemma IsOddIndepSet.isIndepSet {G : SimpleGraph V} {S : Set V} (hS : G.IsOddIndepSet S) :
    G.IsIndepSet S := hS.1

lemma IsOddIndepSet.eq_empty_or_odd_ncard {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOddIndepSet S) {v : V} (hv : v ∉ S) :
    G.neighborSet v ∩ S = ∅ ∨ Odd (G.neighborSet v ∩ S).ncard := hS.2 v hv

lemma IsOddIndepSet.odd_ncard_of_nonempty {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOddIndepSet S) {v : V} (hv : v ∉ S) (hne : (G.neighborSet v ∩ S).Nonempty) :
    Odd (G.neighborSet v ∩ S).ncard := (hS.2 v hv).resolve_left hne.ne_empty

lemma IsOddIndepSet.finite_neighborSet_inter {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOddIndepSet S) (v : V) : (G.neighborSet v ∩ S).Finite := by
  by_cases hv : v ∈ S
  · have h0 : G.neighborSet v ∩ S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hu ↦
      hS.1 hv hu.2 hu.1.ne hu.1
    rw [h0]; exact Set.finite_empty
  · rcases hS.2 v hv with h | hodd
    · rw [h]; exact Set.finite_empty
    · exact Set.finite_of_ncard_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)

lemma isOddIndepSet_iff_nonempty_imp (G : SimpleGraph V) (S : Set V) :
    G.IsOddIndepSet S ↔
      G.IsIndepSet S ∧ ∀ v ∉ S, (G.neighborSet v ∩ S).Nonempty → Odd (G.neighborSet v ∩ S).ncard :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by
    rw [or_iff_not_imp_left, ← ne_eq, Set.ne_empty_iff_nonempty]

@[simp] lemma isOddIndepSet_empty (G : SimpleGraph V) : G.IsOddIndepSet ∅ :=
  ⟨Set.pairwise_empty _, fun _ _ ↦ Or.inl (Set.inter_empty _)⟩

@[simp] lemma isOddIndepSet_singleton (G : SimpleGraph V) (v : V) : G.IsOddIndepSet {v} := by
  refine ⟨Set.pairwise_singleton v _, fun u _ ↦ ?_⟩
  by_cases hadj : G.Adj u v
  · exact Or.inr (by rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hadj),
      Set.ncard_singleton]; exact odd_one)
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hw1, hw2⟩ ↦ hadj (hw2 ▸ hw1))

lemma IsIndepSet.isOddIndepSet_of_subsingleton_neighborSet_inter {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hsub : ∀ v ∉ S, (G.neighborSet v ∩ S).Subsingleton) :
    G.IsOddIndepSet S :=
  ⟨hS, fun v hv ↦ (hsub v hv).eq_empty_or_singleton.elim Or.inl
    fun ⟨_, hx⟩ ↦ Or.inr (by rw [hx, Set.ncard_singleton]; exact odd_one)⟩

lemma IsIndepSet.isOddIndepSet_of_ncard_neighborSet_inter_le_one {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hfin : ∀ v ∉ S, (G.neighborSet v ∩ S).Finite)
    (hle : ∀ v ∉ S, (G.neighborSet v ∩ S).ncard ≤ 1) : G.IsOddIndepSet S :=
  hS.isOddIndepSet_of_subsingleton_neighborSet_inter fun v hv ↦
    (Set.ncard_le_one (hfin v hv)).mp (hle v hv)

/-- Under explicit finiteness and upper-bound-`4` guards on `G.neighborSet v ∩ S`, odd independence
reduces to every vertex outside `S` having `0`, `1`, or `3` neighbors in `S`. -/
theorem isOddIndepSet_iff_ncard_mem_zero_one_three {G : SimpleGraph V} {S : Set V}
    (hfin : ∀ v ∉ S, (G.neighborSet v ∩ S).Finite)
    (hle : ∀ v ∉ S, (G.neighborSet v ∩ S).ncard ≤ 4) :
    G.IsOddIndepSet S ↔ G.IsIndepSet S ∧ ∀ v ∉ S,
      (G.neighborSet v ∩ S).ncard = 0 ∨ (G.neighborSet v ∩ S).ncard = 1 ∨
      (G.neighborSet v ∩ S).ncard = 3 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h0 | ⟨k, hk⟩
    · exact Or.inl (by simp [h0])
    · have := hle v hv; omega
  · rcases h with h0 | h1 | h3
    · exact Or.inl ((Set.ncard_eq_zero (hfin v hv)).mp h0)
    · exact Or.inr (by rw [h1]; exact odd_one)
    · exact Or.inr (by rw [h3]; exact ⟨1, rfl⟩)

private lemma Iso.image_neighborSet_inter {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (S : Set V) : e '' (G.neighborSet v ∩ S) = H.neighborSet (e v) ∩ e '' S :=
  Set.ext fun _ ↦ ⟨fun ⟨u, ⟨hadj, hu⟩, hw⟩ ↦ hw ▸ ⟨e.map_adj_iff.mpr hadj, u, hu, rfl⟩,
    fun ⟨hadj, u, hu, hw⟩ ↦ ⟨u, ⟨e.map_adj_iff.mp (hw ▸ hadj), hu⟩, hw⟩⟩

lemma Iso.isOddIndepSet_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {S : Set V}
    (hS : G.IsOddIndepSet S) : H.IsOddIndepSet (e '' S) := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv hadj
    exact hS.1 hu hv (fun h ↦ huv (congrArg e h)) (e.map_adj_iff.mp hadj)
  · have hv : e.symm w ∉ S := fun h ↦ hw ⟨e.symm w, h, e.apply_symm_apply w⟩
    have hinter : H.neighborSet w ∩ e '' S = e '' (G.neighborSet (e.symm w) ∩ S) := by
      simpa using (e.image_neighborSet_inter (e.symm w) S).symm
    rw [hinter, Set.ncard_image_of_injective _ e.injective]
    exact (hS.2 (e.symm w) hv).imp (fun h0 ↦ by simp [h0]) id

lemma Iso.isOddIndepSet_preimage {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {T : Set W}
    (hT : H.IsOddIndepSet T) : G.IsOddIndepSet (e ⁻¹' T) := by
  have heq : e ⁻¹' T = e.symm '' T := Set.ext fun v ↦
    ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, fun ⟨_, hw, h⟩ ↦ h ▸ by simpa using hw⟩
  rw [heq]; exact e.symm.isOddIndepSet_image hT

lemma isOddIndepSet_coe_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Finset V) :
    H.IsOddIndepSet ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔
      G.IsOddIndepSet (S : Set V) := by
  rw [Finset.coe_map]
  exact ⟨fun h ↦ by simpa [Set.preimage_image_eq _ e.injective] using e.isOddIndepSet_preimage h,
    fun h ↦ e.isOddIndepSet_image h⟩

/-- The extended-natural **odd independence number**
$\alpha_{\mathrm{od}}(G) \in \mathbb{N}_\infty$: the supremum of `S.encard` over all odd
independent sets `S`. -/
noncomputable def oddIndepNumberENat (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (S : Set V) (_ : G.IsOddIndepSet S), S.encard

/-- The natural-valued **odd independence number** $\alpha_{\mathrm{od}}(G) \in \mathbb{N}$,
defined as `G.oddIndepNumberENat.toNat`. -/
noncomputable def oddIndepNumber (G : SimpleGraph V) : ℕ := G.oddIndepNumberENat.toNat

lemma oddIndepNumberENat_def (G : SimpleGraph V) :
    G.oddIndepNumberENat = ⨆ (S : Set V) (_ : G.IsOddIndepSet S), S.encard := rfl

lemma oddIndepNumber_def (G : SimpleGraph V) : G.oddIndepNumber = G.oddIndepNumberENat.toNat := rfl

lemma le_oddIndepNumberENat_of_isOddIndepSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOddIndepSet S) : S.encard ≤ G.oddIndepNumberENat := le_iSup₂_of_le S hS le_rfl

lemma oddIndepNumberENat_le_iff {G : SimpleGraph V} {n : ℕ∞} :
    G.oddIndepNumberENat ≤ n ↔ ∀ S, G.IsOddIndepSet S → S.encard ≤ n := by
  simp [oddIndepNumberENat_def]

lemma one_le_oddIndepNumberENat [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.oddIndepNumberENat := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using G.le_oddIndepNumberENat_of_isOddIndepSet (G.isOddIndepSet_singleton v)

lemma oddIndepNumberENat_eq_one_iff_subsingleton [Nonempty V] (G : SimpleGraph V) :
    G.oddIndepNumberENat = 1 ↔ ∀ S, G.IsOddIndepSet S → S.Subsingleton := by
  rw [le_antisymm_iff, and_iff_left G.one_le_oddIndepNumberENat, oddIndepNumberENat_le_iff]
  exact forall₂_congr fun _ _ ↦ Set.encard_le_one_iff_subsingleton

lemma oddIndepNumberENat_ne_top [Finite V] (G : SimpleGraph V) : G.oddIndepNumberENat ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.finite_univ (α := V)).encard_lt_top.ne
    (oddIndepNumberENat_le_iff.mpr fun S _ ↦ Set.encard_le_encard (Set.subset_univ S))

lemma coe_oddIndepNumber_eq_oddIndepNumberENat [Finite V] (G : SimpleGraph V) :
    (G.oddIndepNumber : ℕ∞) = G.oddIndepNumberENat := ENat.natCast_toNat G.oddIndepNumberENat_ne_top

lemma IsOddIndepSet.ncard_le_oddIndepNumber [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOddIndepSet S) : S.ncard ≤ G.oddIndepNumber := by
  rw [← ENat.natCast_le_natCast, G.coe_oddIndepNumber_eq_oddIndepNumberENat,
    (Set.toFinite S).cast_ncard_eq]
  exact G.le_oddIndepNumberENat_of_isOddIndepSet hS

lemma one_le_oddIndepNumber [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.oddIndepNumber := by
  rw [← ENat.natCast_le_natCast, Nat.cast_one, G.coe_oddIndepNumber_eq_oddIndepNumberENat]
  exact G.one_le_oddIndepNumberENat

lemma oddIndepNumber_eq_one_iff [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.oddIndepNumber = 1 ↔ ∀ S, G.IsOddIndepSet S → S.Subsingleton := by
  rw [← ENat.natCast_inj (a := G.oddIndepNumber) (b := 1), Nat.cast_one,
    G.coe_oddIndepNumber_eq_oddIndepNumberENat, G.oddIndepNumberENat_eq_one_iff_subsingleton]

lemma Iso.oddIndepNumberENat_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.oddIndepNumberENat = H.oddIndepNumberENat :=
  le_antisymm
    (oddIndepNumberENat_le_iff.mpr fun S hS ↦ by
      rw [← e.injective.encard_image S]
      exact H.le_oddIndepNumberENat_of_isOddIndepSet (e.isOddIndepSet_image hS))
    (oddIndepNumberENat_le_iff.mpr fun T hT ↦ by
      rw [← e.symm.injective.encard_image T]
      exact G.le_oddIndepNumberENat_of_isOddIndepSet (e.symm.isOddIndepSet_image hT))

lemma Iso.oddIndepNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.oddIndepNumber = H.oddIndepNumber := by
  rw [oddIndepNumber_def, oddIndepNumber_def, e.oddIndepNumberENat_eq]

/-- Dichotomy for individual odd independent sets: if every finite odd independent set is a
subsingleton, then every odd independent set is empty, a singleton, or infinite. -/
lemma eq_empty_or_exists_eq_singleton_or_infinite_of_isOddIndepSet {G : SimpleGraph V}
    (hfin : ∀ S, G.IsOddIndepSet S → S.Finite → S.Subsingleton) {S : Set V}
    (hS : G.IsOddIndepSet S) : S = ∅ ∨ (∃ v, S = {v}) ∨ S.Infinite := by
  by_cases h : S.Finite
  · exact (hfin S hS h).eq_empty_or_singleton.imp id Or.inl
  · exact Or.inr (Or.inr h)

/-- If every finite odd independent set of a nonempty graph `G` has cardinality at most `1`, then
$\alpha_{\mathrm{od}}(G) \in \{1, \infty\}$. -/
theorem oddIndepNumberENat_eq_top_or_eq_one_of_forall_finite [Nonempty V] {G : SimpleGraph V}
    (hfin : ∀ S, G.IsOddIndepSet S → S.Finite → S.Subsingleton) :
    G.oddIndepNumberENat = ⊤ ∨ G.oddIndepNumberENat = 1 := by
  by_cases hinf : ∃ S, G.IsOddIndepSet S ∧ S.Infinite
  · obtain ⟨S, hS, hSinf⟩ := hinf
    exact Or.inl (top_le_iff.mp (hSinf.encard_eq ▸ G.le_oddIndepNumberENat_of_isOddIndepSet hS))
  · exact Or.inr (G.oddIndepNumberENat_eq_one_iff_subsingleton.mpr fun S hS ↦
      hfin S hS (Set.not_infinite.mp fun h ↦ hinf ⟨S, hS, h⟩))

/-- If every finite odd independent set of a nonempty graph `G` is a subsingleton and `G` admits
no infinite odd independent set, then $\alpha_{\mathrm{od}}(G) = 1$ in `ℕ∞`. -/
theorem oddIndepNumberENat_eq_one_of_forall_finite_of_forall_not_infinite [Nonempty V]
    {G : SimpleGraph V} (hfin : ∀ S, G.IsOddIndepSet S → S.Finite → S.Subsingleton)
    (hinf : ∀ S, G.IsOddIndepSet S → ¬ S.Infinite) : G.oddIndepNumberENat = 1 :=
  G.oddIndepNumberENat_eq_one_iff_subsingleton.mpr fun S hS ↦
    hfin S hS (Set.not_infinite.mp (hinf S hS))

/-- Natural-valued version of
`oddIndepNumberENat_eq_one_of_forall_finite_of_forall_not_infinite`. -/
theorem oddIndepNumber_eq_one_of_forall_finite_of_forall_not_infinite [Nonempty V]
    {G : SimpleGraph V} (hfin : ∀ S, G.IsOddIndepSet S → S.Finite → S.Subsingleton)
    (hinf : ∀ S, G.IsOddIndepSet S → ¬ S.Infinite) : G.oddIndepNumber = 1 := by
  rw [oddIndepNumber_def,
    oddIndepNumberENat_eq_one_of_forall_finite_of_forall_not_infinite hfin hinf]; rfl

lemma IsIndepSet.subsingleton_neighborSet_inter_of_square {G : SimpleGraph V} {S : Set V}
    (hS : G.square.IsIndepSet S) (v : V) : (G.neighborSet v ∩ S).Subsingleton := fun _ hx _ hy ↦
  by_contra fun hxy ↦ hS hx.2 hy.2 hxy ⟨hxy, Or.inr ⟨v, hx.1.symm, hy.1⟩⟩

lemma IsIndepSet.isOddIndepSet_of_square {G : SimpleGraph V} {S : Set V}
    (hS : G.square.IsIndepSet S) : G.IsOddIndepSet S :=
  IsIndepSet.isOddIndepSet_of_subsingleton_neighborSet_inter
    (fun _ hx _ hy hxy hadj ↦ hS hx hy hxy (G.le_square hadj))
    fun v _ ↦ hS.subsingleton_neighborSet_inter_of_square v

/-- In a claw-free graph, the odd independent sets coincide with the independent sets of
`G.square`. -/
theorem IsClawFree.isOddIndepSet_iff_square_isIndepSet {G : SimpleGraph V} (hG : G.IsClawFree)
    (S : Set V) : G.IsOddIndepSet S ↔ G.square.IsIndepSet S := by
  refine ⟨fun hS x hx y hy hxy hadj ↦ ?_, IsIndepSet.isOddIndepSet_of_square⟩
  rcases hadj.2 with h1 | ⟨v, hxv, hvy⟩
  · exact hS.1 hx hy hxy h1
  · have hfin := hS.finite_neighborSet_inter v
    have hodd := hS.odd_ncard_of_nonempty (fun hvS ↦ hS.1 hx hvS hxv.ne hxv) ⟨x, hxv.symm, hx⟩
    have hgt : 1 < (G.neighborSet v ∩ S).ncard :=
      (Set.one_lt_ncard hfin).mpr ⟨x, ⟨hxv.symm, hx⟩, y, ⟨hvy, hy⟩, hxy⟩
    obtain ⟨t, htF, htcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ hfin.toFinset.card by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; rcases hodd with ⟨k, hk⟩; omega)
    have htsub : (t : Set V) ⊆ G.neighborSet v ∩ S := fun _ hu ↦ hfin.mem_toFinset.mp (htF hu)
    exact hG v (htsub.trans Set.inter_subset_left)
      ⟨hS.1.mono (htsub.trans Set.inter_subset_right), htcard⟩

/-- For a claw-free graph `G`, `G.oddIndepNumberENat` equals the supremum of `S.encard` over
independent sets `S` of `G.square`. -/
theorem IsClawFree.oddIndepNumberENat_eq {G : SimpleGraph V} (hG : G.IsClawFree) :
    G.oddIndepNumberENat = ⨆ (S : Set V) (_ : G.square.IsIndepSet S), S.encard := by
  simp_rw [oddIndepNumberENat_def, hG.isOddIndepSet_iff_square_isIndepSet]

/-- For a finite claw-free graph `G`, $\alpha_{\mathrm{od}}(G) = \alpha(G^2)$. -/
theorem IsClawFree.oddIndepNumber_eq_indepNum_square [Finite V] {G : SimpleGraph V}
    (hG : G.IsClawFree) : G.oddIndepNumber = G.square.indepNum := by
  refine le_antisymm ?_ (let ⟨s, hs⟩ := G.square.exists_isNIndepSet_indepNum; by
    simpa [Set.ncard_coe_finset, hs.card_eq] using
        hs.isIndepSet.isOddIndepSet_of_square.ncard_le_oddIndepNumber)
  rw [← ENat.natCast_le_natCast, G.coe_oddIndepNumber_eq_oddIndepNumberENat,
    oddIndepNumberENat_le_iff]
  intro S hS
  have hF : G.square.IsIndepSet ((Set.toFinite S).toFinset : Set V) := by
    simpa using (hG.isOddIndepSet_iff_square_isIndepSet S).mp hS
  rw [← (Set.toFinite S).coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  exact ENat.natCast_le_natCast.mpr hF.card_le_indepNum

end OddIndependence

/-! ### 3. Strong Odd Colorings and Strong Odd Chromatic Number -/

section StrongOddColoring

variable {V W : Type*}

/-- A coloring `c : V → α` of `G` is a **strong odd coloring** if it is proper and, for every
vertex `v` and every color `a` appearing in `G.neighborSet v`, the color `a` occurs an odd (hence
finite) number of times in `G.neighborSet v`. -/
def IsStrongOddColoring (G : SimpleGraph V) {α : Type*} (c : V → α) : Prop :=
  (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) ∧
    ∀ v a, (G.neighborSet v ∩ c ⁻¹' {a}).Nonempty → Odd (G.neighborSet v ∩ c ⁻¹' {a}).ncard

lemma isStrongOddColoring_def (G : SimpleGraph V) {α : Type*} (c : V → α) :
    G.IsStrongOddColoring c = ((∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) ∧
      ∀ v a, (G.neighborSet v ∩ c ⁻¹' {a}).Nonempty → Odd (G.neighborSet v ∩ c ⁻¹' {a}).ncard) :=
  rfl

@[simp, grind =] lemma isStrongOddColoring_iff (G : SimpleGraph V) {α : Type*} (c : V → α) :
    G.IsStrongOddColoring c ↔ (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) ∧
      ∀ v a, (G.neighborSet v ∩ c ⁻¹' {a}).Nonempty → Odd (G.neighborSet v ∩ c ⁻¹' {a}).ncard :=
  Iff.rfl

lemma IsStrongOddColoring.adj_ne {G : SimpleGraph V} {α : Type*} {c : V → α}
    (hc : G.IsStrongOddColoring c) {u v : V} (h : G.Adj u v) : c u ≠ c v := hc.1 h

lemma IsStrongOddColoring.of_injective (G : SimpleGraph V) {α : Type*} {c : V → α}
    (hinj : Function.Injective c) : G.IsStrongOddColoring c :=
  ⟨fun _ _ h ↦ hinj.ne h.ne, fun v a ⟨u, hu⟩ ↦ by
    have heq : G.neighborSet v ∩ c ⁻¹' {a} = {u} :=
      Set.ext fun _ ↦ ⟨fun hw ↦ hinj (hw.2.trans hu.2.symm), fun hw ↦ hw ▸ hu⟩
    rw [heq, Set.ncard_singleton]; exact odd_one⟩

lemma isStrongOddColoring_id (G : SimpleGraph V) : G.IsStrongOddColoring id :=
  IsStrongOddColoring.of_injective G Function.injective_id

lemma IsStrongOddColoring.isOddIndepSet_preimage_singleton {G : SimpleGraph V} {α : Type*}
    {c : V → α} (hc : G.IsStrongOddColoring c) (a : α) : G.IsOddIndepSet (c ⁻¹' {a}) :=
  ⟨fun _ hu _ hv _ hadj ↦ hc.adj_ne hadj (hu.trans hv.symm), fun v _ ↦
    (Set.eq_empty_or_nonempty _).imp id (hc.2 v a)⟩

lemma Iso.isStrongOddColoring_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {α : Type*} (c : W → α) : G.IsStrongOddColoring (c ∘ e) ↔ H.IsStrongOddColoring c := by
  have hinter : ∀ v a,
      e '' (G.neighborSet v ∩ (c ∘ e) ⁻¹' {a}) = H.neighborSet (e v) ∩ c ⁻¹' {a} := fun v a ↦
    Set.ext fun w ↦ ⟨fun ⟨u, ⟨hadj, hcu⟩, hw⟩ ↦ hw ▸ ⟨e.map_adj_iff.mpr hadj, hcu⟩,
      fun ⟨hadj, hcw⟩ ↦ ⟨e.symm w, ⟨e.map_adj_iff.mp (by simpa using hadj), by simpa using hcw⟩,
        e.apply_symm_apply w⟩⟩
  refine ⟨fun ⟨hprop, hodd⟩ ↦ ⟨fun u v hadj ↦ ?_, fun w a hne ↦ ?_⟩,
    fun ⟨hprop, hodd⟩ ↦ ⟨fun _ _ hadj ↦ hprop (e.map_adj_iff.mpr hadj), fun v a hne ↦ ?_⟩⟩
  · simpa using hprop (e.map_adj_iff.mp (by simpa using hadj :
      H.Adj (e (e.symm u)) (e (e.symm v))))
  · have heq := hinter (e.symm w) a; simp only [RelIso.apply_symm_apply] at heq
    rw [← heq, Set.ncard_image_of_injective _ e.injective]
    exact hodd (e.symm w) a (by rwa [← heq, Set.image_nonempty] at hne)
  · rw [← Set.ncard_image_of_injective _ e.injective, hinter v a]
    exact hodd (e v) a (by rw [← hinter v a]; exact hne.image e)

/-- The extended-natural **strong odd chromatic number**
$\chi_{\mathrm{so}}(G) \in \mathbb{N}_\infty$: the infimum of `n` such that `G` admits a strong
odd coloring with `Fin n`. -/
noncomputable def strongOddChromaticNumberENat (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ c : V → Fin n, G.IsStrongOddColoring c), (n : ℕ∞)

/-- The natural-valued **strong odd chromatic number** $\chi_{\mathrm{so}}(G) \in \mathbb{N}$,
defined as `G.strongOddChromaticNumberENat.toNat`. -/
noncomputable def strongOddChromaticNumber (G : SimpleGraph V) : ℕ :=
  G.strongOddChromaticNumberENat.toNat

lemma strongOddChromaticNumberENat_def (G : SimpleGraph V) :
    G.strongOddChromaticNumberENat =
      ⨅ (n : ℕ) (_ : ∃ c : V → Fin n, G.IsStrongOddColoring c), (n : ℕ∞) := rfl

lemma strongOddChromaticNumber_def (G : SimpleGraph V) :
    G.strongOddChromaticNumber = G.strongOddChromaticNumberENat.toNat := rfl

lemma strongOddChromaticNumberENat_le_of_isStrongOddColoring {G : SimpleGraph V} {n : ℕ}
    {c : V → Fin n} (hc : G.IsStrongOddColoring c) : G.strongOddChromaticNumberENat ≤ n :=
  iInf₂_le n ⟨c, hc⟩

lemma strongOddChromaticNumberENat_le_card [Fintype V] (G : SimpleGraph V) :
    G.strongOddChromaticNumberENat ≤ Fintype.card V :=
  G.strongOddChromaticNumberENat_le_of_isStrongOddColoring
    (IsStrongOddColoring.of_injective G (Fintype.equivFin V).injective)

lemma strongOddChromaticNumberENat_ne_top [Finite V] (G : SimpleGraph V) :
    G.strongOddChromaticNumberENat ≠ ⊤ := by
  cases nonempty_fintype V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.strongOddChromaticNumberENat_le_card

lemma coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat [Finite V] (G : SimpleGraph V) :
    (G.strongOddChromaticNumber : ℕ∞) = G.strongOddChromaticNumberENat :=
  ENat.natCast_toNat G.strongOddChromaticNumberENat_ne_top

lemma strongOddChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.strongOddChromaticNumber ≤ Fintype.card V := by
  rw [← ENat.natCast_le_natCast, G.coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat]
  exact G.strongOddChromaticNumberENat_le_card

/-- Every finite graph admits a strong odd coloring using `G.strongOddChromaticNumber` colors. -/
theorem exists_isStrongOddColoring_strongOddChromaticNumber [Finite V] (G : SimpleGraph V) :
    ∃ c : V → Fin G.strongOddChromaticNumber, G.IsStrongOddColoring c := by
  cases nonempty_fintype V
  let S : Set ℕ := {n | ∃ c : V → Fin n, G.IsStrongOddColoring c}
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨Fintype.card V, Fintype.equivFin V,
    IsStrongOddColoring.of_injective G (Fintype.equivFin V).injective⟩
  have heq : G.strongOddChromaticNumberENat = ((sInf S : ℕ) : ℕ∞) := le_antisymm
    (let ⟨_, hc⟩ := hmem; G.strongOddChromaticNumberENat_le_of_isStrongOddColoring hc)
    (le_iInf₂ fun _ hn ↦ ENat.natCast_le_natCast.mpr (Nat.sInf_le hn))
  rwa [show G.strongOddChromaticNumber = sInf S by
    rw [strongOddChromaticNumber_def, heq, ENat.toNat_natCast]]

/-- Fundamental packing inequality: $|V(G)| \le \alpha_{\mathrm{od}}(G) \cdot \chi_{\mathrm{so}}(G)$
for every finite graph `G`. -/
theorem card_le_oddIndepNumber_mul_strongOddChromaticNumber [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.oddIndepNumber * G.strongOddChromaticNumber := by
  classical
  obtain ⟨c, hc⟩ := G.exists_isStrongOddColoring_strongOddChromaticNumber
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = ∑ a : Fin G.strongOddChromaticNumber, (Finset.univ.filter fun v ↦ c v = a).card :=
        Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    _ ≤ ∑ _a : Fin G.strongOddChromaticNumber, G.oddIndepNumber := Finset.sum_le_sum fun a _ ↦ by
        rw [← Set.ncard_coe_finset,
          show ((Finset.univ.filter fun v ↦ c v = a : Finset V) : Set V) = c ⁻¹' {a} by ext; simp]
        exact (hc.isOddIndepSet_preimage_singleton a).ncard_le_oddIndepNumber
    _ = G.oddIndepNumber * G.strongOddChromaticNumber := by simp [mul_comm]

/-- A finite graph with $\alpha_{\mathrm{od}}(G) \le 1$ satisfies
$\chi_{\mathrm{so}}(G) = |V(G)|$. -/
theorem strongOddChromaticNumber_eq_card_of_oddIndepNumber_le_one [Fintype V] {G : SimpleGraph V}
    (h : G.oddIndepNumber ≤ 1) : G.strongOddChromaticNumber = Fintype.card V :=
  le_antisymm G.strongOddChromaticNumber_le_card <|
    (G.card_le_oddIndepNumber_mul_strongOddChromaticNumber.trans
      (Nat.mul_le_mul_right _ h)).trans_eq (one_mul _)

/-- A finite graph with $\alpha_{\mathrm{od}}(G) = 1$ satisfies $\chi_{\mathrm{so}}(G) = |V(G)|$. -/
theorem strongOddChromaticNumber_eq_card_of_oddIndepNumber_eq_one [Fintype V] {G : SimpleGraph V}
    (h : G.oddIndepNumber = 1) : G.strongOddChromaticNumber = Fintype.card V :=
  strongOddChromaticNumber_eq_card_of_oddIndepNumber_le_one h.le

/-- Any odd independent set containing at least two distinct vertices yields a strong odd coloring
with strictly fewer than $|V(G)|$ colors. -/
theorem strongOddChromaticNumber_lt_card_of_isOddIndepSet_of_ne [Fintype V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsOddIndepSet S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    G.strongOddChromaticNumber < Fintype.card V := by
  classical
  let e : {v : V // v ∉ S} ≃ Fin (Fintype.card {v : V // v ∉ S}) := Fintype.equivFin _
  let k : ℕ := Fintype.card {v : V // v ∉ S}
  let c : V → Fin (k + 1) := fun v ↦ if hv : v ∈ S then 0 else (e ⟨v, hv⟩).succ
  have hc0 : c ⁻¹' {0} = S := by ext v; by_cases hv : v ∈ S <;> simp [c, hv]
  have hcsucc : ∀ i : Fin k, c ⁻¹' {i.succ} = {(e.symm i).val} := fun i ↦ Set.ext fun v ↦ by
    by_cases hv : v ∈ S
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, c, dite_eq_left hv]
      exact ⟨fun h ↦ absurd h.symm (Fin.succ_ne_zero _), fun h ↦ absurd (h ▸ hv)
          (e.symm i).property⟩
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, c, dite_eq_right hv, Fin.succ_inj]
      exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by
        rw [show (⟨v, hv⟩ : {u : V // u ∉ S}) = e.symm i from Subtype.ext h, e.apply_symm_apply]⟩
  have hcol : G.IsStrongOddColoring c := ⟨fun u v hadj ↦ by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact absurd hadj (hS.1 hu hv hadj.ne)
    · simp only [c, dite_eq_left hu, dite_eq_right hv]; exact (Fin.succ_ne_zero _).symm
    · simp only [c, dite_eq_right hu, dite_eq_left hv]; exact Fin.succ_ne_zero _
    · simp only [c, dite_eq_right hu, dite_eq_right hv, ne_eq, Fin.succ_inj]
      exact fun h ↦ hadj.ne (congrArg Subtype.val (e.injective h)),
    fun v a hne ↦ Fin.cases (fun hne0 ↦ by
      rw [hc0] at hne0 ⊢
      exact hS.odd_ncard_of_nonempty
        (fun hvS ↦ let ⟨_, hadj, hu⟩ := hne0; hS.1 hvS hu hadj.ne hadj) hne0)
      (fun i hnei ↦ by
        rw [hcsucc i] at hnei ⊢; obtain ⟨_, hu1, hu2⟩ := hnei
        have heq : G.neighborSet v ∩ {(e.symm i).val} = {(e.symm i).val} :=
          Set.ext fun _ ↦ ⟨fun hw ↦ hw.2, fun hw ↦ ⟨(hu2.trans hw.symm) ▸ hu1, hw⟩⟩
        rw [heq, Set.ncard_singleton]; exact odd_one) a hne⟩
  have hle : G.strongOddChromaticNumber ≤ k + 1 := by
    rw [← ENat.natCast_le_natCast, G.coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat]
    exact G.strongOddChromaticNumberENat_le_of_isStrongOddColoring hcol
  have hk : k = Fintype.card V - Fintype.card {v : V // v ∈ S} :=
    Fintype.card_subtype_compl (· ∈ S)
  have hge2 : 2 ≤ Fintype.card {v : V // v ∈ S} :=
    (Finset.card_pair (fun h ↦ hxy (congrArg Subtype.val h)) :
      ({⟨x, hx⟩, ⟨y, hy⟩} : Finset {v : V // v ∈ S}).card = 2) ▸ Finset.card_le_univ _
  have hleV : Fintype.card {v : V // v ∈ S} ≤ Fintype.card V := Fintype.card_subtype_le _
  omega

/-- For a nonempty finite graph `G`, $\chi_{\mathrm{so}}(G) = |V(G)|$ iff
$\alpha_{\mathrm{od}}(G) = 1$. -/
theorem strongOddChromaticNumber_eq_card_iff_oddIndepNumber_eq_one [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : G.strongOddChromaticNumber = Fintype.card V ↔ G.oddIndepNumber = 1 :=
  ⟨fun h ↦ G.oddIndepNumber_eq_one_iff.mpr fun _ hS _ hx _ hy ↦ by_contra fun hxy ↦
      (strongOddChromaticNumber_lt_card_of_isOddIndepSet_of_ne hS hx hy hxy).ne h,
    strongOddChromaticNumber_eq_card_of_oddIndepNumber_eq_one⟩

lemma Iso.strongOddChromaticNumberENat_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.strongOddChromaticNumberENat = H.strongOddChromaticNumberENat := by
  simp only [strongOddChromaticNumberENat_def]
  refine iInf_congr fun n ↦ iInf_congr_Prop
    ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (e.symm.isStrongOddColoring_comp_iff c).mpr hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨c ∘ e, (e.isStrongOddColoring_comp_iff c).mpr hc⟩⟩ fun _ ↦ rfl

lemma Iso.strongOddChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.strongOddChromaticNumber = H.strongOddChromaticNumber := by
  rw [strongOddChromaticNumber_def, strongOddChromaticNumber_def, e.strongOddChromaticNumberENat_eq]

lemma not_isStrongOddColoring_fin_of_infinite_isClique {G : SimpleGraph V} {K : Set V}
    (hK : G.IsClique K) (hinf : K.Infinite) (n : ℕ) (c : V → Fin n) :
    ¬ G.IsStrongOddColoring c := fun hc ↦
  (hinf.image fun _ hu _ hv hEq ↦ by_contra fun hne ↦ hc.adj_ne (hK hu hv hne) hEq)
    (Set.toFinite (c '' K))

/-- Every graph containing an infinite clique has infinite strong odd chromatic number. -/
theorem strongOddChromaticNumberENat_eq_top_of_infinite_isClique {G : SimpleGraph V} {K : Set V}
    (hK : G.IsClique K) (hinf : K.Infinite) : G.strongOddChromaticNumberENat = ⊤ := by
  simp only [strongOddChromaticNumberENat_def, iInf_eq_top]
  rintro n ⟨c, hc⟩; exact absurd hc (not_isStrongOddColoring_fin_of_infinite_isClique hK hinf n c)

end StrongOddColoring

/-! ### 4. Forbidden Pairs and Forcing Pairs -/

section ForbiddenAndForcingPairs

variable {V : Type*}

/-- Two distinct nonadjacent vertices `x` and `y` form a **forbidden pair** in `G` if they have a
common neighbor `z` whose closed neighborhood is contained in `N[x] ∪ N[y]`. -/
def IsForbiddenPair (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G.Adj x y ∧
    ∃ z, G.Adj x z ∧ G.Adj y z ∧
      G.closedNeighborSet z ⊆ G.closedNeighborSet x ∪ G.closedNeighborSet y

lemma isForbiddenPair_def (G : SimpleGraph V) (x y : V) :
    G.IsForbiddenPair x y = (x ≠ y ∧ ¬ G.Adj x y ∧
      ∃ z, G.Adj x z ∧ G.Adj y z ∧
        G.closedNeighborSet z ⊆ G.closedNeighborSet x ∪ G.closedNeighborSet y) := rfl

@[simp, grind =] lemma isForbiddenPair_iff (G : SimpleGraph V) (x y : V) :
    G.IsForbiddenPair x y ↔ x ≠ y ∧ ¬ G.Adj x y ∧
      ∃ z, G.Adj x z ∧ G.Adj y z ∧
        G.closedNeighborSet z ⊆ G.closedNeighborSet x ∪ G.closedNeighborSet y := Iff.rfl

lemma IsForbiddenPair.symm {G : SimpleGraph V} {x y : V} (h : G.IsForbiddenPair x y) :
    G.IsForbiddenPair y x :=
  let ⟨hne, hnadj, z, hxz, hyz, hsub⟩ := h
  ⟨hne.symm, fun ha ↦ hnadj ha.symm, z, hyz, hxz, by rwa [Set.union_comm]⟩

/-- Two distinct nonadjacent vertices `x` and `y` form a **forcing pair** in `G` if they have a
common neighbor `z` such that `N[z] \ (N[x] ∪ N[y]) = {w}` for a vertex `w` that cannot coexist
with both `x` and `y` in an odd independent set. -/
def IsForcingPair (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G.Adj x y ∧
    ∃ z w, G.Adj x z ∧ G.Adj y z ∧
      G.closedNeighborSet z \ (G.closedNeighborSet x ∪ G.closedNeighborSet y) = {w} ∧
      (G.Adj w x ∨ G.Adj w y ∨ G.IsForbiddenPair w x ∨ G.IsForbiddenPair w y)

lemma isForcingPair_def (G : SimpleGraph V) (x y : V) :
    G.IsForcingPair x y = (x ≠ y ∧ ¬ G.Adj x y ∧
      ∃ z w, G.Adj x z ∧ G.Adj y z ∧
        G.closedNeighborSet z \ (G.closedNeighborSet x ∪ G.closedNeighborSet y) = {w} ∧
        (G.Adj w x ∨ G.Adj w y ∨ G.IsForbiddenPair w x ∨ G.IsForbiddenPair w y)) := rfl

@[simp, grind =] lemma isForcingPair_iff (G : SimpleGraph V) (x y : V) :
    G.IsForcingPair x y ↔ x ≠ y ∧ ¬ G.Adj x y ∧
      ∃ z w, G.Adj x z ∧ G.Adj y z ∧
        G.closedNeighborSet z \ (G.closedNeighborSet x ∪ G.closedNeighborSet y) = {w} ∧
        (G.Adj w x ∨ G.Adj w y ∨ G.IsForbiddenPair w x ∨ G.IsForbiddenPair w y) := Iff.rfl

lemma IsForcingPair.symm {G : SimpleGraph V} {x y : V} (h : G.IsForcingPair x y) :
    G.IsForcingPair y x :=
  let ⟨hne, hnadj, z, w, hxz, hyz, hdiff, hcond⟩ := h
  ⟨hne.symm, fun ha ↦ hnadj ha.symm, z, w, hyz, hxz, by rwa [Set.union_comm],
    hcond.elim (Or.inr ∘ Or.inl) fun h' ↦ h'.elim Or.inl fun h'' ↦
      Or.inr (Or.inr (h''.elim Or.inr Or.inl))⟩

private lemma not_mem_of_neighborSet_inter_eq_pair {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOddIndepSet S) {x y z : V} (hxy : x ≠ y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hx : x ∈ S) (hy : y ∈ S)
    (hsub : ∀ u ∈ G.neighborSet z ∩ S, u ∈ G.closedNeighborSet x ∪ G.closedNeighborSet y) :
    False := by
  have heq : G.neighborSet z ∩ S = {x, y} := Set.ext fun u ↦
    ⟨fun hu ↦ (hsub u hu).elim
      (fun hux ↦ ((G.mem_closedNeighborSet x u).mp hux).elim Or.inl
        fun hadj ↦ absurd hadj (hS.1 hx hu.2 hadj.ne))
      (fun huy ↦ ((G.mem_closedNeighborSet y u).mp huy).elim Or.inr
        fun hadj ↦ absurd hadj (hS.1 hy hu.2 hadj.ne)),
    fun hu ↦ hu.elim (fun h ↦ h ▸ ⟨hxz.symm, hx⟩) fun h ↦ h ▸ ⟨hyz.symm, hy⟩⟩
  have hodd := hS.odd_ncard_of_nonempty (fun hzS ↦ hS.1 hx hzS hxz.ne hxz) ⟨x, hxz.symm, hx⟩
  rw [heq, Set.ncard_pair hxy] at hodd
  exact Nat.not_odd_iff_even.mpr even_two hodd

/-- No odd independent set contains both vertices of a forbidden pair. -/
theorem IsOddIndepSet.not_mem_or_not_mem_of_isForbiddenPair {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOddIndepSet S) {x y : V} (hxy : G.IsForbiddenPair x y) : x ∉ S ∨ y ∉ S := by
  by_contra h; push Not at h
  obtain ⟨hx, hy⟩ := h; obtain ⟨hne, _, z, hxz, hyz, hsub⟩ := hxy
  exact not_mem_of_neighborSet_inter_eq_pair hS hne hxz hyz hx hy fun _ hu ↦
    hsub (G.neighborSet_subset_closedNeighborSet z hu.1)

/-- No odd independent set contains both vertices of a forcing pair. -/
theorem IsOddIndepSet.not_mem_or_not_mem_of_isForcingPair {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOddIndepSet S) {x y : V} (hxy : G.IsForcingPair x y) : x ∉ S ∨ y ∉ S := by
  by_contra h; push Not at h
  obtain ⟨hx, hy⟩ := h; obtain ⟨hne, _, z, w, hxz, hyz, hdiff, hcond⟩ := hxy
  have hw : w ∉ S := fun hwS ↦ by
    rcases hcond with hwx | hwy | hfx | hfy
    · exact hS.1 hwS hx hwx.ne hwx
    · exact hS.1 hwS hy hwy.ne hwy
    · exact (hS.not_mem_or_not_mem_of_isForbiddenPair hfx).elim (· hwS) (· hx)
    · exact (hS.not_mem_or_not_mem_of_isForbiddenPair hfy).elim (· hwS) (· hy)
  refine not_mem_of_neighborSet_inter_eq_pair hS hne hxz hyz hx hy fun u hu ↦ by_contra fun hn ↦ ?_
  have huw : u ∈ G.closedNeighborSet z \ (G.closedNeighborSet x ∪ G.closedNeighborSet y) :=
    ⟨G.neighborSet_subset_closedNeighborSet z hu.1, hn⟩
  rw [hdiff, Set.mem_singleton_iff] at huw; exact hw (huw ▸ hu.2)

lemma not_isForbiddenPair_of_nonempty_diff {G : SimpleGraph V} {x y : V}
    (h : ∀ z, G.Adj x z → G.Adj y z →
      (G.closedNeighborSet z \ (G.closedNeighborSet x ∪ G.closedNeighborSet y)).Nonempty) :
    ¬ G.IsForbiddenPair x y := fun ⟨_, _, z, hxz, hyz, hsub⟩ ↦
  let ⟨_, hu1, hu2⟩ := h z hxz hyz; hu2 (hsub hu1)

lemma not_isForbiddenPair_of_two_le_ncard_diff {G : SimpleGraph V} {x y : V}
    (h : ∀ z, G.Adj x z → G.Adj y z →
      2 ≤ (G.closedNeighborSet z \ (G.closedNeighborSet x ∪ G.closedNeighborSet y)).ncard) :
    ¬ G.IsForbiddenPair x y :=
  not_isForbiddenPair_of_nonempty_diff fun z hxz hyz ↦
    Set.nonempty_of_ncard_ne_zero (by have := h z hxz hyz; omega)

lemma not_isForbiddenPair_of_infinite_diff {G : SimpleGraph V} {x y : V}
    (h : ∀ z, G.Adj x z → G.Adj y z →
      (G.closedNeighborSet z \ (G.closedNeighborSet x ∪ G.closedNeighborSet y)).Infinite) :
    ¬ G.IsForbiddenPair x y :=
  not_isForbiddenPair_of_nonempty_diff fun z hxz hyz ↦ (h z hxz hyz).nonempty

lemma not_isForcingPair_of_two_le_ncard_diff {G : SimpleGraph V} {x y : V}
    (h : ∀ z, G.Adj x z → G.Adj y z →
      2 ≤ (G.closedNeighborSet z \ (G.closedNeighborSet x ∪ G.closedNeighborSet y)).ncard) :
    ¬ G.IsForcingPair x y := fun ⟨_, _, z, _, hxz, hyz, hdiff, _⟩ ↦ by
  have hle := h z hxz hyz; rw [hdiff, Set.ncard_singleton] at hle; omega

lemma not_isForcingPair_of_infinite_diff {G : SimpleGraph V} {x y : V}
    (h : ∀ z, G.Adj x z → G.Adj y z →
      (G.closedNeighborSet z \ (G.closedNeighborSet x ∪ G.closedNeighborSet y)).Infinite) :
    ¬ G.IsForcingPair x y := fun ⟨_, _, z, w, hxz, hyz, hdiff, _⟩ ↦
  (hdiff ▸ h z hxz hyz) (Set.finite_singleton w)

end ForbiddenAndForcingPairs

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

private def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 1 ∧ v ≠ 1) ∨ (v = 1 ∧ u ≠ 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ha ↦ ha.2 ha.1) (fun ha ↦ ha.2 ha.1)⟩

private def clawGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ha ↦ ha.2 ha.1) (fun ha ↦ ha.2 ha.1)⟩

/-- Concrete 5-vertex graph with edges `0-2`, `1-2`, `2-3`, `3-4`, `4-0`, witnessing a genuine
forcing pair `(0, 1)` that is not itself a forbidden pair. -/
def forcingWitnessGraph : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4)
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

lemma forcingWitnessGraph_adj_iff (u v : Fin 5) :
    forcingWitnessGraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) := Iff.rfl

/-- Positive witness for `IsOddIndepSet` on `Fin 2`. -/
theorem exists_isOddIndepSet_nontrivial :
    ∃ (G : SimpleGraph (Fin 2)) (S : Set (Fin 2)), S.Nontrivial ∧ G.IsOddIndepSet S :=
  ⟨⊥, Set.univ, ⟨0, trivial, 1, trivial, by decide⟩,
    ⟨fun _ _ _ _ _ h ↦ h, fun _ hv ↦ absurd (Set.mem_univ _) hv⟩⟩

/-- Negative witness for `IsOddIndepSet`: leaves `{0, 2}` of $P_3$ are independent but not odd
independent. -/
theorem exists_not_isOddIndepSet_nontrivial :
    ∃ (G : SimpleGraph (Fin 3)) (S : Set (Fin 3)), G.IsIndepSet S ∧ ¬ G.IsOddIndepSet S := by
  refine ⟨pathThreeGraph, {0, 2}, fun u hu v hv _ hadj ↦ ?_, fun hodd ↦ ?_⟩
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [pathThreeGraph] at hadj
  · have hinter : pathThreeGraph.neighborSet 1 ∩ {0, 2} = {0, 2} := by
      ext u; fin_cases u <;> simp [pathThreeGraph]
    have h2 := hodd.odd_ncard_of_nonempty (by decide : (1 : Fin 3) ∉ ({0, 2} : Set (Fin 3)))
      ⟨0, by simp [pathThreeGraph]⟩
    rw [hinter, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)] at h2
    exact Nat.not_odd_iff_even.mpr even_two h2

/-- Positive witness for `IsStrongOddColoring` on `Fin 2`. -/
theorem exists_isStrongOddColoring_nontrivial :
    ∃ (G : SimpleGraph (Fin 2)) (c : Fin 2 → Fin 2), G.IsStrongOddColoring c :=
  ⟨⊤, id, isStrongOddColoring_id ⊤⟩

/-- Negative witness for `IsStrongOddColoring` on `Fin 2`. -/
theorem exists_not_isStrongOddColoring_nontrivial :
    ∃ (G : SimpleGraph (Fin 2)) (c : Fin 2 → Fin 1), ¬ G.IsStrongOddColoring c :=
  ⟨⊤, fun _ ↦ 0, fun hc ↦ hc.adj_ne (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) rfl⟩

/-- Positive witness for `IsClawFree`: $K_4$ is claw-free. -/
theorem exists_isClawFree_nontrivial : ∃ G : SimpleGraph (Fin 4), G.IsClawFree :=
  ⟨⊤, fun _ t _ hnt ↦ by
    have hle : t.card ≤ 1 := Finset.card_le_one.mpr fun _ ha _ hb ↦
      by_contra fun hab ↦ hnt.isIndepSet ha hb hab hab
    rw [hnt.card_eq] at hle; omega⟩

/-- Negative witness for `IsClawFree`: the claw $K_{1,3}$ on `Fin 4` is not claw-free. -/
theorem exists_not_isClawFree_nontrivial : ∃ G : SimpleGraph (Fin 4), ¬ G.IsClawFree :=
  ⟨clawGraph, fun hcf ↦ hcf 0 (t := {1, 2, 3})
    (fun u hu ↦ by fin_cases u <;> simp [clawGraph] at hu ⊢)
    ⟨fun u hu v hv _ hadj ↦ by fin_cases u <;> fin_cases v <;> simp [clawGraph] at hu hv hadj,
      by decide⟩⟩

/-- Positive witness for `IsForbiddenPair`: endpoints `(0, 2)` of $P_3$. -/
theorem exists_isForbiddenPair_nontrivial :
    ∃ (G : SimpleGraph (Fin 3)) (x y : Fin 3), G.IsForbiddenPair x y :=
  ⟨pathThreeGraph, 0, 2, by decide, by simp [pathThreeGraph], 1,
    by simp [pathThreeGraph], by simp [pathThreeGraph], fun u _ ↦ by
      fin_cases u <;> simp [mem_closedNeighborSet, pathThreeGraph]⟩

/-- Negative witness for `IsForbiddenPair` on `Fin 3`. -/
theorem exists_not_isForbiddenPair_nontrivial :
    ∃ (G : SimpleGraph (Fin 3)) (x y : Fin 3), x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.IsForbiddenPair x y :=
  ⟨⊥, 0, 1, by decide, by simp, fun ⟨_, _, _, h, _, _⟩ ↦ h⟩

/-- In `forcingWitnessGraph`, `(0, 1)` is a genuine forcing pair. -/
theorem forcingWitnessGraph_isForcingPair : forcingWitnessGraph.IsForcingPair 0 1 := by
  have hforb : forcingWitnessGraph.IsForbiddenPair 3 0 :=
    ⟨by decide, by simp [forcingWitnessGraph_adj_iff], 4,
      by simp [forcingWitnessGraph_adj_iff], by simp [forcingWitnessGraph_adj_iff], fun u hu ↦ by
        fin_cases u <;> simp [mem_closedNeighborSet, forcingWitnessGraph_adj_iff] at hu ⊢⟩
  refine ⟨by decide, by simp [forcingWitnessGraph_adj_iff], 2, 3,
    by simp [forcingWitnessGraph_adj_iff], by simp [forcingWitnessGraph_adj_iff], ?_,
    Or.inr (Or.inr (Or.inl hforb))⟩
  ext u; fin_cases u <;> simp [mem_closedNeighborSet, forcingWitnessGraph_adj_iff]

/-- In `forcingWitnessGraph`, `(0, 1)` is not a forbidden pair. -/
theorem forcingWitnessGraph_not_isForbiddenPair : ¬ forcingWitnessGraph.IsForbiddenPair 0 1 :=
  not_isForbiddenPair_of_nonempty_diff fun z h0z h1z ↦ by
    have hz : z = 2 := by fin_cases z <;> simp [forcingWitnessGraph_adj_iff] at h0z h1z ⊢
    exact ⟨3, by subst hz; simp [mem_closedNeighborSet, forcingWitnessGraph_adj_iff]⟩

/-- Positive witness for `IsForcingPair` on `Fin 5`. -/
theorem exists_isForcingPair_nontrivial :
    ∃ (G : SimpleGraph (Fin 5)) (x y : Fin 5), G.IsForcingPair x y :=
  ⟨forcingWitnessGraph, 0, 1, forcingWitnessGraph_isForcingPair⟩

/-- Negative witness for `IsForcingPair` on `Fin 3`. -/
theorem exists_not_isForcingPair_nontrivial :
    ∃ (G : SimpleGraph (Fin 3)) (x y : Fin 3), x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.IsForcingPair x y :=
  ⟨⊥, 0, 1, by decide, by simp, fun ⟨_, _, _, _, h, _, _, _⟩ ↦ h⟩

end Witnesses

end SimpleGraph
