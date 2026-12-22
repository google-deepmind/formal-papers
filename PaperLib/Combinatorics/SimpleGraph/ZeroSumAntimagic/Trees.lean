module

public import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.RootedLabeling

import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.Partition

/-!
# Antimagic Trees with at Most One Degree-Two Vertex and the Hartsfield–Ringel Conjecture

This module proves the Kaplan–Lev–Roditty (2009) and Liang–Wong–Zhu (2014) antimagic tree theorems
via rooted zero-sum edge labelings and formalizes the Hartsfield–Ringel (1990) antimagic graph
conjecture:

1. **Even-edge trees (`IsTree.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even`)**: every
   finite tree `T` with an even number of edges and at most one vertex of degree `2` admits a root
   `o` and a zero-sum labeling `f` of `(T, o)` that is an antimagic labeling of `T` (proved from
   the fixed-root outgoing-degree criterion
   `IsTree.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even_of_forall_two_le_outDegree`,
   reusable directly on root-identification quotients of forests).
2. **Kaplan–Lev–Roditty & Liang–Wong–Zhu antimagic tree theorem
   (`IsTree.isAntimagic_of_ncard_degree_two_le_one`)**: every finite tree `T` not isomorphic to
   `K_2` (`completeGraph (Fin 2)`) and having at most one vertex of degree `2` is antimagic.
3. **Hartsfield–Ringel conjecture (`HartsfieldRingelConjecture`)**: canonical open-conjecture
   predicate asserting that every finite connected simple graph not isomorphic to `K_2`
   (equivalently, with `|E(G)| ≠ 1`) is antimagic, together with universe-polymorphic elimination
   and finite-type characterizations.
4. **Concrete witnesses (`isAntimagic_pathGraph_one`, `isAntimagic_pathGraph_four`,
   `ncard_degree_two_pathGraph_four`)**: `P_1` (`K_1`) and `P_4` are antimagic, with `P_4` having
   two vertices of degree `2` (showing that `{v | deg v = 2}.ncard ≤ 1` is sufficient, not
   necessary, for a tree to be antimagic).

## Main declarations

- `IsTree.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even_of_forall_two_le_outDegree`
- `SimpleGraph.IsTree.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even`
- `SimpleGraph.IsTree.isAntimagic_of_ncard_degree_two_le_one`
- `SimpleGraph.Connected.nonempty_iso_completeGraph_fin_two_iff_ncard_edgeSet_eq_one`
- `SimpleGraph.HartsfieldRingelConjecture`, `SimpleGraph.hartsfieldRingelConjecture_def`,
  `SimpleGraph.HartsfieldRingelConjecture.isAntimagic`,
  `SimpleGraph.hartsfieldRingelConjecture_iff_forall_finite`,
  `SimpleGraph.hartsfieldRingelConjecture_iff_ncard_edgeSet_ne_one`
- `SimpleGraph.isAntimagic_pathGraph_one`, `SimpleGraph.isAntimagic_pathGraph_four`,
  `SimpleGraph.ncard_degree_two_pathGraph_four`

## References

* Johnny Sierra, Daphne Der-Fen Liu, Jessica Toy, *Antimagic Labelings of Forests*,
  arXiv:2307.16836 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Even-Edge Antimagic Trees via Zero-Sum Labelings -/

section EvenTrees

/-- **Fixed-root even-edge antimagic tree criterion**: if `(T, o)` is a finite rooted tree with
`Even T.edgeSet.ncard` such that every vertex `v` with `1 ≤ hT.outDegree o v` satisfies
`2 ≤ hT.outDegree o v`, then `(T, o)` admits a zero-sum labeling that is also an antimagic
labeling of `T`. -/
theorem IsTree.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even_of_forall_two_le_outDegree
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    (heven : Even T.edgeSet.ncard)
    (hout : ∀ v : V, 1 ≤ hT.outDegree o v → 2 ≤ hT.outDegree o v) :
    ∃ f : T.EdgeLabeling ℕ, hT.IsZeroSumLabeling o f ∧ T.IsAntimagicLabeling f := by
  let I := (Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset
  have hsum : ∑ v ∈ I, hT.outDegree o v = T.edgeSet.ncard :=
    hT.sum_outDegree_eq_ncard_edgeSet o
  have hr : ∀ v ∈ I, 2 ≤ hT.outDegree o v := fun v hv ↦
    hout v (by simpa only [I, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hv)
  obtain ⟨D, hdisj, hbi, hempty, hD⟩ :=
    Nat.exists_even_zerosum_partition_finset I (hT.outDegree o) hr (hsum.symm ▸ heven)
  obtain ⟨f, hf_bij, himg⟩ := hT.exists_bijectiveEdgeLabeling_of_partition o D
    hdisj (hsum ▸ hbi) hempty (fun v hv ↦ (hD v hv).1)
  have hf_zs : hT.IsZeroSumLabeling o f := by
    rw [hT.isZeroSumLabeling_iff, ite_eq_left heven]
    refine ⟨hf_bij, fun v hv ↦ ?_⟩
    have hvI : v ∈ I := (Set.Finite.mem_toFinset _).mpr hv
    rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg v) hf_bij]
    simpa only [hsum] using (hD v hvI).2.1
  refine ⟨f, hf_zs, isAntimagicLabeling_iff.mpr ⟨hf_bij, fun u v huv ↦ ?_⟩⟩
  let m := T.edgeSet.ncard
  have hmod_root : T.inducedWeight f o % (m + 1) = 0 := by
    have h0 := (hT.isZeroSumLabeling_iff_forall.mp hf_zs).2 o
    rw [ite_eq_left heven] at h0
    rwa [hT.inducedWeight_root_eq_sum_outEdgeFinset o f]
  have hmod_ne : ∀ {x : V} (hx : x ≠ o),
      T.inducedWeight f x % (m + 1) = f (hT.parentEdge o hx) := fun {x} hx ↦ by
    have h1 := hf_zs.inducedWeight_mod_eq_parentEdge hx
    rw [ite_eq_left heven] at h1
    have hle : f (hT.parentEdge o hx) ≤ m := hf_bij.le_ncard_edgeSet (hT.parentEdge o hx)
    exact h1.trans (Nat.mod_eq_of_lt (by omega))
  have hmod_eq : T.inducedWeight f u % (m + 1) = T.inducedWeight f v % (m + 1) :=
    congrArg (· % (m + 1)) huv
  by_cases hu : u = o <;> by_cases hv : v = o
  · exact hu.trans hv.symm
  · subst hu; rw [hmod_root, hmod_ne hv] at hmod_eq
    have := hf_bij.one_le (hT.parentEdge u hv); omega
  · subst hv; rw [hmod_ne hu, hmod_root] at hmod_eq
    have := hf_bij.one_le (hT.parentEdge v hu); omega
  · rw [hmod_ne hu, hmod_ne hv] at hmod_eq
    exact hT.parentEdge_injective o hu hv (hf_bij.injective hmod_eq)

/-- **Even-edge antimagic trees via zero-sum labelings** (Kaplan–Lev–Roditty 2009;
Liang–Wong–Zhu 2014): every finite tree `T` with `Even T.edgeSet.ncard` and at most one vertex of
degree `2` admits a choice of root `o` and a zero-sum labeling `f` of `(T, o)` that is an
antimagic labeling of `T`. -/
theorem IsTree.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (heven : Even T.edgeSet.ncard)
    (hdeg2 : {v : V | (T.neighborSet v).ncard = 2}.ncard ≤ 1) :
    ∃ (o : V) (f : T.EdgeLabeling ℕ), hT.IsZeroSumLabeling o f ∧ T.IsAntimagicLabeling f := by
  have hroot_choice : ∃ o : V,
      (T.edgeSet.ncard = 0 ∨ 2 ≤ (T.neighborSet o).ncard) ∧
        ∀ v : V, v ≠ o → (T.neighborSet v).ncard ≠ 2 := by
    by_cases hex2 : ∃ o : V, (T.neighborSet o).ncard = 2
    · obtain ⟨o, ho⟩ := hex2
      refine ⟨o, Or.inr (by omega), fun v hv h2 ↦ ?_⟩
      have hsub : ({v, o} : Set V) ⊆ {w : V | (T.neighborSet w).ncard = 2} := by
        rintro w (rfl | rfl) <;> assumption
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hv] at hle
      omega
    · push Not at hex2
      by_cases hm0 : T.edgeSet.ncard = 0
      · exact ⟨hT.connected.nonempty.some, Or.inl hm0, fun v _ ↦ hex2 v⟩
      · obtain ⟨k, hk⟩ := heven
        have hcard : 3 ≤ Nat.card V := by
          have := hT.ncard_edgeSet_add_one; omega
        obtain ⟨o, ho_nl⟩ := hT.connected.exists_isNonLeaf hcard
        have ho2 : 2 ≤ (T.neighborSet o).ncard :=
          Set.one_lt_ncard_iff_nontrivial.mpr (isNonLeaf_iff.mp ho_nl)
        exact ⟨o, Or.inr ho2, fun v _ ↦ hex2 v⟩
  obtain ⟨o, hro, hne2⟩ := hroot_choice
  have hout : ∀ v : V, 1 ≤ hT.outDegree o v → 2 ≤ hT.outDegree o v := fun v hv1 ↦ by
    rcases hro with hm0 | ho2
    · have hsum := hT.sum_outDegree_eq_ncard_edgeSet o
      have hvI : v ∈ (Set.toFinite {w : V | 1 ≤ hT.outDegree o w}).toFinset :=
        (Set.Finite.mem_toFinset _).mpr hv1
      have hle := Finset.single_le_sum (f := hT.outDegree o) (fun _ _ ↦ Nat.zero_le _) hvI
      omega
    · by_cases hvo : v = o
      · subst hvo; rwa [hT.outDegree_root_eq_ncard_neighborSet]
      · have := hT.outDegree_add_one_eq_ncard_neighborSet hvo; have := hne2 v hvo; omega
  obtain ⟨f, hf_zs, hf_am⟩ :=
    hT.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even_of_forall_two_le_outDegree
      o heven hout
  exact ⟨o, f, hf_zs, hf_am⟩

end EvenTrees

/-! ### 2. Kaplan–Lev–Roditty & Liang–Wong–Zhu Antimagic Tree Theorem -/

section OddTrees

private lemma two_le_ncard_neighborSet_of_not_isLeaf {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V) {u : V} (hu : ¬ G.IsLeaf u) :
    2 ≤ (G.neighborSet u).ncard := by
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hnl : G.IsNonLeaf u := (isNonLeaf_iff_not_isLeaf hG).mpr hu
  exact Set.one_lt_ncard_iff_nontrivial.mpr (isNonLeaf_iff.mp hnl)

private lemma isAntimagicLabeling_of_isZeroSumLabeling_odd {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hodd : Odd T.edgeSet.ncard) {o z : V} (hz : z ≠ o)
    {f : T.EdgeLabeling ℕ} (hf : hT.IsZeroSumLabeling o f)
    (hmax : f (hT.parentEdge o hz) = T.edgeSet.ncard)
    (hne_oz : T.inducedWeight f o ≠ T.inducedWeight f z) :
    T.IsAntimagicLabeling f := by
  let m := T.edgeSet.ncard
  have hne_even : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
  have hf_bij : T.IsBijectiveEdgeLabeling f := hf.isBijectiveEdgeLabeling
  have hmod_o : T.inducedWeight f o % m = 0 := by
    have h0 := (hT.isZeroSumLabeling_iff_forall.mp hf).2 o
    rw [ite_eq_right hne_even] at h0
    rwa [hT.inducedWeight_root_eq_sum_outEdgeFinset o f]
  have hmod_z : T.inducedWeight f z % m = 0 := by
    have hz0 := hf.inducedWeight_mod_eq_parentEdge hz
    rw [ite_eq_right hne_even, hmax, Nat.mod_self] at hz0
    exact hz0
  have hmod_other : ∀ {x : V} (hx : x ≠ o), x ≠ z →
      T.inducedWeight f x % m = f (hT.parentEdge o hx) ∧ 1 ≤ f (hT.parentEdge o hx) :=
    fun {x} hx hxz ↦ by
      have hx0 := hf.inducedWeight_mod_eq_parentEdge hx
      rw [ite_eq_right hne_even] at hx0
      have hle : f (hT.parentEdge o hx) ≤ m := hf_bij.le_ncard_edgeSet (hT.parentEdge o hx)
      have hne_m : f (hT.parentEdge o hx) ≠ m := fun heq ↦
        hxz (hT.parentEdge_injective o hx hz (hf_bij.injective (heq.trans hmax.symm)))
      exact ⟨hx0.trans (Nat.mod_eq_of_lt (by omega)), hf_bij.one_le _⟩
  have hzero_iff : ∀ x : V, T.inducedWeight f x % m = 0 ↔ x = o ∨ x = z := fun x ↦ by
    refine ⟨fun h0 ↦ ?_, fun h ↦ h.elim (fun hxo ↦ hxo ▸ hmod_o) (fun hxz ↦ hxz ▸ hmod_z)⟩
    by_contra hnot
    obtain ⟨hxo, hxz⟩ := not_or.mp hnot
    obtain ⟨hm_eq, h1⟩ := hmod_other hxo hxz
    omega
  refine isAntimagicLabeling_iff.mpr ⟨hf_bij, fun u v huv ↦ ?_⟩
  have hmod_eq : T.inducedWeight f u % m = T.inducedWeight f v % m := congrArg (· % m) huv
  by_cases hu0 : T.inducedWeight f u % m = 0
  · have hv0 : T.inducedWeight f v % m = 0 := hmod_eq ▸ hu0
    rcases (hzero_iff u).mp hu0 with rfl | rfl <;> rcases (hzero_iff v).mp hv0 with rfl | rfl
    · rfl
    · exact absurd huv hne_oz
    · exact absurd huv.symm hne_oz
    · rfl
  · have hv0 : T.inducedWeight f v % m ≠ 0 := hmod_eq ▸ hu0
    obtain ⟨huo, huz⟩ := not_or.mp ((hzero_iff u).not.mp hu0)
    obtain ⟨hvo, hvz⟩ := not_or.mp ((hzero_iff v).not.mp hv0)
    rw [(hmod_other huo huz).1, (hmod_other hvo hvz).1] at hmod_eq
    exact hT.parentEdge_injective o huo hvo (hf_bij.injective hmod_eq)

private lemma parentEdge_mem_outEdgeSet_and_inducedWeight_of_isLeaf {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {o p ℓ : V} (hℓ : T.IsLeaf ℓ) (hpℓ : T.Adj p ℓ)
    (hℓo : ℓ ≠ o) (f : T.EdgeLabeling ℕ) :
    hT.parentEdge o hℓo ∈ hT.outEdgeSet o p ∧
      T.inducedWeight f ℓ = f (hT.parentEdge o hℓo) := by
  have hc : hT.IsChild o p ℓ := by
    rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hpℓ with h | h
    · exact h
    · exfalso
      have h0 : hT.outDegree o ℓ = 0 := (hT.outDegree_eq_zero_iff_isLeaf_of_ne hℓo).mpr hℓ
      have hpos : 0 < (hT.children o ℓ).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨p, h⟩
      rw [hT.outDegree_eq_ncard_children] at h0
      omega
  have hp_eq : hT.treeParent o ℓ = p := hT.isAncestor_treeParent_of_isChild hc
  refine ⟨⟨ℓ, hc, by simp [hp_eq]⟩, ?_⟩
  rw [inducedWeight_of_isLeaf f hℓ hpℓ.symm]
  exact congrArg f (Subtype.ext (by simp [hp_eq, Sym2.eq_swap]))

private lemma insert_max_into_partition {ι : Type*} [DecidableEq ι] {I I' : Finset ι} {j : ι}
    (hj : j ∈ I) (hsub₁ : I.erase j ⊆ I') (hsub₂ : I' ⊆ I) {m : ℕ} (hm : 1 ≤ m)
    {D' : ι → Finset ℕ} (hpd' : (I' : Set ι).PairwiseDisjoint D')
    (hbi' : I'.biUnion D' = Finset.Icc 1 (m - 1)) (hempty' : ∀ i ∉ I', D' i = ∅) :
    let D := Function.update D' j (insert m (D' j))
    (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 m ∧
      (∀ i ∉ I, D i = ∅) ∧
      m ∈ D j ∧
      (D j).card = (D' j).card + 1 ∧
      ∑ a ∈ D j, a = m + ∑ a ∈ D' j, a ∧
      ∀ i, i ≠ j → D i = D' i := by
  intro D
  have hm_notMem : ∀ i, m ∉ D' i := fun i hm_in ↦ by
    by_cases hi : i ∈ I'
    · have hmem : m ∈ Finset.Icc 1 (m - 1) := hbi' ▸ Finset.mem_biUnion.mpr ⟨i, hi, hm_in⟩
      rw [Finset.mem_Icc] at hmem; omega
    · rw [hempty' i hi] at hm_in; exact Finset.notMem_empty m hm_in
  have hdisj_j : ∀ i ∈ I, i ≠ j → Disjoint (D' j) (D' i) := fun i hi hij ↦ by
    by_cases hj' : j ∈ I'
    · exact hpd' hj' (hsub₁ (Finset.mem_erase.mpr ⟨hij, hi⟩)) hij.symm
    · rw [hempty' j hj']; exact Finset.disjoint_empty_left _
  refine ⟨?_, ?_, ?_, by simp [D], ?_, ?_, fun i hij ↦ Function.update_of_ne hij _ _⟩
  · intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun, D]
    by_cases h1 : i₁ = j
    · subst h1
      rw [Function.update_self, Function.update_of_ne hne.symm]
      exact Finset.disjoint_insert_left.mpr ⟨hm_notMem i₂, hdisj_j i₂ hi₂ hne.symm⟩
    · by_cases h2 : i₂ = j
      · subst h2
        rw [Function.update_of_ne h1, Function.update_self]
        exact Finset.disjoint_insert_right.mpr ⟨hm_notMem i₁, (hdisj_j i₁ hi₁ h1).symm⟩
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hpd' (hsub₁ (Finset.mem_erase.mpr ⟨h1, hi₁⟩))
          (hsub₁ (Finset.mem_erase.mpr ⟨h2, hi₂⟩)) hne
  · have hbi_eq : I.biUnion D = insert m (I'.biUnion D') := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, hxi⟩
        by_cases hij : i = j
        · subst hij
          simp only [D, Function.update_self, Finset.mem_insert] at hxi
          rcases hxi with rfl | hxj
          · exact Or.inl rfl
          · have hj' : i ∈ I' := by
              by_contra hn; rw [hempty' i hn] at hxj; exact Finset.notMem_empty x hxj
            exact Or.inr ⟨i, hj', hxj⟩
        · rw [show D i = D' i from Function.update_of_ne hij _ _] at hxi
          exact Or.inr ⟨i, hsub₁ (Finset.mem_erase.mpr ⟨hij, hi⟩), hxi⟩
      · rintro (rfl | ⟨i, hi', hxi⟩)
        · exact ⟨j, hj, by simp [D]⟩
        · refine ⟨i, hsub₂ hi', ?_⟩
          by_cases hij : i = j
          · subst hij; simp [D, hxi]
          · simpa only [D, Function.update_of_ne hij] using hxi
    rw [hbi_eq, hbi']
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  · intro i hi
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    have hi' : i ∉ I' := fun h ↦ hi (hsub₂ h)
    simpa only [D, Function.update_of_ne hij] using hempty' i hi'
  · dsimp only [D]
    rw [Function.update_self, Finset.card_insert_of_notMem (hm_notMem j)]
  · dsimp only [D]
    rw [Function.update_self, Finset.sum_insert (hm_notMem j)]

private lemma exists_two_nonLeaf_with_leaf_neighbors {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (h2 : 2 ≤ {u : V | T.IsNonLeaf u}.ncard) :
    ∃ p₁ p₂ v₁ v₂ : V, p₁ ≠ p₂ ∧ T.IsNonLeaf p₁ ∧ T.IsNonLeaf p₂ ∧
      T.Adj p₁ v₁ ∧ T.IsLeaf v₁ ∧ T.Adj p₂ v₂ ∧ T.IsLeaf v₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨w₀, hw₀⟩ :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < {u : V | T.IsNonLeaf u}.ncard)
  have h3 : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hw₀
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcompl : T.leafSetᶜ = {u : V | T.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.connected).symm
  have _ : Nontrivial (T.leafSetᶜ : Set V) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_coe_set_eq, hcompl]; omega)
  have hT' : (T.induce T.leafSetᶜ).IsTree := hT.isTree_induce_compl_leafSet h3
  obtain ⟨x₁, x₂, hxne, hd₁, hd₂⟩ := hT'.exists_ne_and_degree_eq_one
  have hex_leaf : ∀ x : (T.leafSetᶜ : Set V), (T.induce T.leafSetᶜ).degree x = 1 →
      T.IsNonLeaf x.val ∧ ∃ v : V, T.Adj x.val v ∧ T.IsLeaf v := fun x hd ↦ by
    obtain ⟨u, _, huniq⟩ := isLeaf_iff_degree_eq_one.mpr hd
    have hx_nl : T.IsNonLeaf x.val := (isNonLeaf_iff_not_isLeaf hT.connected).mpr x.property
    obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_iff.mp hx_nl
    refine ⟨hx_nl, ?_⟩
    by_cases hau : a = u.val
    · refine ⟨b, hb, ?_⟩
      by_contra hbl
      have hbu : (⟨b, hbl⟩ : (T.leafSetᶜ : Set V)) = u := huniq ⟨b, hbl⟩ hb
      exact hab (hau.trans (congrArg Subtype.val hbu).symm)
    · refine ⟨a, ha, ?_⟩
      by_contra hal
      have hau' : (⟨a, hal⟩ : (T.leafSetᶜ : Set V)) = u := huniq ⟨a, hal⟩ ha
      exact hau (congrArg Subtype.val hau')
  obtain ⟨hnl₁, v₁, hadj₁, hl₁⟩ := hex_leaf x₁ hd₁
  obtain ⟨hnl₂, v₂, hadj₂, hl₂⟩ := hex_leaf x₂ hd₂
  exact ⟨x₁.val, x₂.val, v₁, v₂, Subtype.coe_ne_coe.mpr hxne, hnl₁, hnl₂, hadj₁, hl₁, hadj₂, hl₂⟩

private lemma isAntimagic_of_no_deg_two_odd_root {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hm : 3 ≤ T.edgeSet.ncard) (hodd : Odd T.edgeSet.ncard)
    (hno2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) {o z : V}
    (ho_nl : T.IsNonLeaf o) (ho_odd : Odd (T.neighborSet o).ncard)
    (hoz : T.Adj o z) (hz_leaf : T.IsLeaf z) : T.IsAntimagic := by
  let m := T.edgeSet.ncard
  let I := (Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset
  have hz_ne : z ≠ o := fun h ↦ ho_nl.not_isLeaf (h ▸ hz_leaf)
  have ho_ge2 : 2 ≤ (T.neighborSet o).ncard :=
    Set.one_lt_ncard_iff_nontrivial.mpr (isNonLeaf_iff.mp ho_nl)
  have hsum : ∑ v ∈ I, hT.outDegree o v = m := hT.sum_outDegree_eq_ncard_edgeSet o
  have hr : ∀ v ∈ I, 2 ≤ hT.outDegree o v := fun v hv ↦ by
    have hv1 : 1 ≤ hT.outDegree o v := (Set.Finite.mem_toFinset _).mp hv
    by_cases hvo : v = o
    · subst hvo; rwa [hT.outDegree_root_eq_ncard_neighborSet]
    · have := hT.outDegree_add_one_eq_ncard_neighborSet hvo; have := hno2 v; omega
  have hoI : o ∈ I := (Set.Finite.mem_toFinset _).mpr (by
    rw [Set.mem_ofPred_eq, hT.outDegree_root_eq_ncard_neighborSet]; omega)
  have ho_out_odd : Odd (hT.outDegree o o) := by
    rwa [hT.outDegree_root_eq_ncard_neighborSet]
  obtain ⟨D, hdisj, hbi, hempty, hm_mem, hge_2m, hD⟩ :=
    Nat.exists_odd_zerosum_partition_with_max I (hT.outDegree o) hr
      (hsum.symm ▸ hodd) hoI ho_out_odd
  rw [hsum] at hbi hm_mem hge_2m
  have he_mem : hT.parentEdge o hz_ne ∈ hT.outEdgeSet o o :=
    (parentEdge_mem_outEdgeSet_and_inducedWeight_of_isLeaf hT hz_leaf hoz hz_ne (fun _ ↦ 0)).1
  obtain ⟨f, hf_bij, himg, hf_max⟩ := hT.exists_bijectiveEdgeLabeling_of_partition_pin_edge
    o D hdisj hbi hempty (fun v hv ↦ (hD v hv).1) he_mem hm_mem
  have hf_zs : hT.IsZeroSumLabeling o f := by
    rw [hT.isZeroSumLabeling_iff, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    refine ⟨hf_bij, fun v hv ↦ ?_⟩
    rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg v) hf_bij]
    simpa only [hsum] using (hD v ((Set.Finite.mem_toFinset _).mpr hv)).2.1
  have hwo : 2 * m ≤ T.inducedWeight f o := by
    rw [hT.inducedWeight_root_eq_sum_outEdgeFinset o f,
      hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg o) hf_bij]
    exact hge_2m
  have hwz : T.inducedWeight f z = m := by
    rw [(parentEdge_mem_outEdgeSet_and_inducedWeight_of_isLeaf hT hz_leaf hoz hz_ne f).2, hf_max]
  exact isAntimagic_iff.mpr ⟨f, isAntimagicLabeling_of_isZeroSumLabeling_odd
    hT hodd hz_ne hf_zs hf_max (by omega)⟩

private lemma isAntimagic_of_no_deg_two_even_even {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hm : 3 ≤ T.edgeSet.ncard) (hodd : Odd T.edgeSet.ncard)
    (hno2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) {p₁ p₂ v₁ : V} (hpne : p₁ ≠ p₂)
    (hp₁_nl : T.IsNonLeaf p₁) (hp₂_nl : T.IsNonLeaf p₂)
    (hp₁_even : Even (T.neighborSet p₁).ncard) (hp₂_even : Even (T.neighborSet p₂).ncard)
    (hadj₁ : T.Adj p₁ v₁) (hl₁ : T.IsLeaf v₁) : T.IsAntimagic := by
  classical
  let m := T.edgeSet.ncard
  let I := (Set.toFinite {v : V | 1 ≤ hT.outDegree p₂ v}).toFinset
  have hv₁_ne : v₁ ≠ p₂ := fun h ↦ hp₂_nl.not_isLeaf (h ▸ hl₁)
  have hd₁_ge4 : 4 ≤ (T.neighborSet p₁).ncard := by
    have h2 : 2 ≤ (T.neighborSet p₁).ncard :=
      Set.one_lt_ncard_iff_nontrivial.mpr (isNonLeaf_iff.mp hp₁_nl)
    have hne := hno2 p₁; obtain ⟨k, hk⟩ := hp₁_even; omega
  have hd₂_ge4 : 4 ≤ (T.neighborSet p₂).ncard := by
    have h2 : 2 ≤ (T.neighborSet p₂).ncard :=
      Set.one_lt_ncard_iff_nontrivial.mpr (isNonLeaf_iff.mp hp₂_nl)
    have hne := hno2 p₂; obtain ⟨k, hk⟩ := hp₂_even; omega
  have hout_p₁ : hT.outDegree p₂ p₁ + 1 = (T.neighborSet p₁).ncard :=
    hT.outDegree_add_one_eq_ncard_neighborSet hpne
  have hout_p₂ : hT.outDegree p₂ p₂ = (T.neighborSet p₂).ncard :=
    hT.outDegree_root_eq_ncard_neighborSet p₂
  have hp₁I : p₁ ∈ I := (Set.Finite.mem_toFinset _).mpr (by rw [Set.mem_ofPred_eq]; omega)
  have hp₂I : p₂ ∈ I := (Set.Finite.mem_toFinset _).mpr (by rw [Set.mem_ofPred_eq]; omega)
  have hsum : ∑ v ∈ I, hT.outDegree p₂ v = m := hT.sum_outDegree_eq_ncard_edgeSet p₂
  let r : V → ℕ := Function.update (hT.outDegree p₂) p₁ (hT.outDegree p₂ p₁ - 1)
  have hr : ∀ v ∈ I, 2 ≤ r v := fun v hv ↦ by
    by_cases hvp₁ : v = p₁
    · subst hvp₁; simp only [r, Function.update_self]; omega
    · simp only [r, Function.update_of_ne hvp₁]
      have hv1 : 1 ≤ hT.outDegree p₂ v := (Set.Finite.mem_toFinset _).mp hv
      by_cases hvp₂ : v = p₂
      · subst hvp₂; omega
      · have := hT.outDegree_add_one_eq_ncard_neighborSet hvp₂
        have := hno2 v; omega
  have hsum_r : ∑ v ∈ I, r v = m - 1 := by
    have h1 := Finset.add_sum_erase I (hT.outDegree p₂) hp₁I
    have h2 := Finset.add_sum_erase I r hp₁I
    have her : ∑ v ∈ I.erase p₁, r v = ∑ v ∈ I.erase p₁, hT.outDegree p₂ v :=
      Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
    have hr_p₁ : r p₁ = hT.outDegree p₂ p₁ - 1 := Function.update_self p₁ _ _
    rw [hsum] at h1; rw [her, hr_p₁] at h2; dsimp only [m] at h1 ⊢; omega
  have heven_r : Even (∑ v ∈ I, r v) := by
    rw [hsum_r]; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by dsimp only [m] at hk ⊢; omega⟩
  obtain ⟨D', hpd', hbi', hempty', hD'⟩ :=
    Nat.exists_even_zerosum_partition_finset I r hr heven_r
  have hm_eq : ∑ v ∈ I, r v + 1 = m := by rw [hsum_r]; omega
  rw [hsum_r] at hbi'
  obtain ⟨hpd, hbi, hempty, hm_mem, hcard_p₁, hsum_p₁, hD_ne⟩ :=
    insert_max_into_partition hp₁I (Finset.erase_subset p₁ I) (Finset.Subset.refl _)
      (by omega : 1 ≤ m) hpd' hbi' hempty'
  let D := Function.update D' p₁ (insert m (D' p₁))
  have hcard : ∀ v ∈ I, (D v).card = hT.outDegree p₂ v := fun v hv ↦ by
    dsimp only [D]
    by_cases hvp₁ : v = p₁
    · subst hvp₁
      have hc' := (hD' v hv).1; simp only [r, Function.update_self] at hc'
      rw [hcard_p₁, hc']; omega
    · rw [hD_ne v hvp₁, (hD' v hv).1]; simp [r, hvp₁]
  have he_mem : hT.parentEdge p₂ hv₁_ne ∈ hT.outEdgeSet p₂ p₁ :=
    (parentEdge_mem_outEdgeSet_and_inducedWeight_of_isLeaf hT hl₁ hadj₁ hv₁_ne (fun _ ↦ 0)).1
  obtain ⟨f, hf_bij, himg, hf_max⟩ := hT.exists_bijectiveEdgeLabeling_of_partition_pin_edge
    p₂ D hpd hbi hempty hcard he_mem hm_mem
  have hf_zs : hT.IsZeroSumLabeling p₂ f := by
    rw [hT.isZeroSumLabeling_iff, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    refine ⟨hf_bij, fun v hv ↦ ?_⟩
    have hvI : v ∈ I := (Set.Finite.mem_toFinset _).mpr hv
    rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg v) hf_bij]
    have hm' : (∑ a ∈ D' v, a) % m = 0 := by simpa only [hm_eq, m] using (hD' v hvI).2.1
    dsimp only [D]
    by_cases hvp₁ : v = p₁
    · subst hvp₁; rw [hsum_p₁, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, hm']
    · rw [hD_ne v hvp₁, hm']
  have hr_p₂_even : Even (r p₂) := by
    simpa only [r, Function.update_of_ne hpne.symm, hout_p₂] using hp₂_even
  have hwp₂ : 2 * m ≤ T.inducedWeight f p₂ := by
    rw [hT.inducedWeight_root_eq_sum_outEdgeFinset p₂ f,
      hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg p₂) hf_bij]
    dsimp only [D]
    rw [hD_ne p₂ hpne.symm, (hD' p₂ hp₂I).2.2.2.1 hr_p₂_even, hm_eq,
      show r p₂ = (T.neighborSet p₂).ncard by simp [r, Function.update_of_ne hpne.symm, hout_p₂]]
    exact Nat.mul_le_mul_right m (by omega)
  have hwv₁ : T.inducedWeight f v₁ = m := by
    rw [(parentEdge_mem_outEdgeSet_and_inducedWeight_of_isLeaf hT hl₁ hadj₁ hv₁_ne f).2, hf_max]
  exact isAntimagic_iff.mpr ⟨f, isAntimagicLabeling_of_isZeroSumLabeling_odd
    hT hodd hv₁_ne hf_zs hf_max (by omega)⟩

private lemma isAntimagic_of_no_deg_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hm : 3 ≤ T.edgeSet.ncard) (hodd : Odd T.edgeSet.ncard)
    (hno2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) : T.IsAntimagic := by
  have hcard : 4 ≤ Nat.card V := by have := hT.ncard_edgeSet_add_one; omega
  by_cases hnl_le1 : {u : V | T.IsNonLeaf u}.ncard ≤ 1
  · obtain ⟨w₀, hw₀⟩ := hT.connected.exists_isNonLeaf (by omega)
    have hpos : 0 < {u : V | T.IsNonLeaf u}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨w₀, hw₀⟩
    have h1 : {u : V | T.IsNonLeaf u}.ncard = 1 := by omega
    obtain ⟨c, hc_nl, hstar, _, _⟩ := hT.eq_starGraph_of_ncard_isNonLeaf_eq_one h1
    have hneigh_c : T.neighborSet c = {c}ᶜ := by
      ext x
      rw [mem_neighborSet, hstar, starGraph_adj, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨Ne.symm h, Or.inl rfl⟩⟩
    have hdeg_c : (T.neighborSet c).ncard = T.edgeSet.ncard := by
      have hu : (Set.univ : Set V) = insert c {c}ᶜ := by ext x; simp [em]
      have hc_ncard : ({c}ᶜ : Set V).ncard + 1 = Nat.card V := by
        have h := Set.ncard_insert_of_notMem (Set.notMem_compl_iff.mpr rfl) (Set.toFinite {c}ᶜ)
        rw [← hu, Set.ncard_univ] at h; omega
      have hm_card := hT.ncard_edgeSet_add_one
      rw [hneigh_c]; omega
    have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨z, hzc⟩ := exists_ne c
    have hoz : T.Adj c z := by rw [hstar, starGraph_adj]; exact ⟨hzc.symm, Or.inl rfl⟩
    have hz_leaf : T.IsLeaf z := by
      refine ⟨c, hoz.symm, fun w hw ↦ ?_⟩
      rw [hstar, starGraph_adj] at hw
      exact hw.2.resolve_left hzc
    exact isAntimagic_of_no_deg_two_odd_root hT hm hodd hno2 hc_nl (hdeg_c ▸ hodd) hoz hz_leaf
  · obtain ⟨p₁, p₂, v₁, v₂, hpne, hp₁_nl, hp₂_nl, hadj₁, hl₁, hadj₂, hl₂⟩ :=
      exists_two_nonLeaf_with_leaf_neighbors hT (by omega)
    rcases Nat.even_or_odd (T.neighborSet p₁).ncard with hp₁_ev | hp₁_od
    · rcases Nat.even_or_odd (T.neighborSet p₂).ncard with hp₂_ev | hp₂_od
      · exact isAntimagic_of_no_deg_two_even_even hT hm hodd hno2
          hpne hp₁_nl hp₂_nl hp₁_ev hp₂_ev hadj₁ hl₁
      · exact isAntimagic_of_no_deg_two_odd_root hT hm hodd hno2 hp₂_nl hp₂_od hadj₂ hl₂
    · exact isAntimagic_of_no_deg_two_odd_root hT hm hodd hno2 hp₁_nl hp₁_od hadj₁ hl₁

private lemma deg_two_outDegree_setup {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hm : 3 ≤ T.edgeSet.ncard) (hodd : Odd T.edgeSet.ncard)
    {v' z₁ z₂ : V} (hne2 : ∀ v : V, v ≠ v' → (T.neighborSet v).ncard ≠ 2)
    (hzne : z₁ ≠ z₂) (hN_v' : T.neighborSet v' = {z₁, z₂})
    (hd₁ : 3 ≤ (T.neighborSet z₁).ncard) :
    let I' := (Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v ∧ v ≠ v'}).toFinset
    have hz₂_ne : z₂ ≠ z₁ := hzne.symm
    v' ≠ z₁ ∧ z₂ ≠ v' ∧
      hT.outDegree z₁ v' = 1 ∧
      hT.outEdgeFinset z₁ v' = {hT.parentEdge z₁ hz₂_ne} ∧
      z₁ ∈ I' ∧
      (∀ x ∈ I', 2 ≤ hT.outDegree z₁ x) ∧
      ∑ x ∈ I', hT.outDegree z₁ x = T.edgeSet.ncard - 1 ∧
      Even (∑ x ∈ I', hT.outDegree z₁ x) := by
  classical
  intro I' hz₂_ne
  have hadj_z₁ : T.Adj z₁ v' := by
    have : z₁ ∈ T.neighborSet v' := by rw [hN_v']; simp
    exact this.symm
  have hadj_z₂ : T.Adj v' z₂ := by
    have : z₂ ∈ T.neighborSet v' := by rw [hN_v']; simp
    exact this
  have hv'_ne : v' ≠ z₁ := T.ne_of_adj hadj_z₁.symm
  have hz₂_ne_v' : z₂ ≠ v' := T.ne_of_adj hadj_z₂.symm
  have hc_v' : hT.IsChild z₁ z₁ v' := ⟨hadj_z₁, hT.isAncestor_root z₁ v'⟩
  have hc_z₂ : hT.IsChild z₁ v' z₂ := by
    rcases (hT.adj_iff_isChild_or_isChild (o := z₁)).mp hadj_z₂ with h | h
    · exact h
    · exact absurd (h.unique_parent hc_v') hz₂_ne
  have hp_z₂ : hT.treeParent z₁ z₂ = v' := hT.isAncestor_treeParent_of_isChild hc_z₂
  have hchild_v' : hT.children z₁ v' = {z₂} := by
    ext w
    simp only [IsTree.mem_children_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hc_z₂⟩
    have hwN : w ∈ ({z₁, z₂} : Set V) := hN_v' ▸ hw.adj
    exact hwN.resolve_left hw.ne_root
  have hout_v' : hT.outDegree z₁ v' = 1 := by
    rw [hT.outDegree_eq_ncard_children, hchild_v', Set.ncard_singleton]
  have hout_finset : hT.outEdgeFinset z₁ v' = {hT.parentEdge z₁ hz₂_ne} := by
    ext e
    simp only [hT.mem_outEdgeFinset_iff, hT.mem_outEdgeSet_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨z₂, hc_z₂, by simp [hp_z₂]⟩⟩
    rintro ⟨c, hc, he⟩
    have hc_eq : c = z₂ := by
      have : c ∈ hT.children z₁ v' := hc
      rwa [hchild_v', Set.mem_singleton_iff] at this
    subst hc_eq
    exact Subtype.ext (he.trans (by simp [hp_z₂]))
  let I := (Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v}).toFinset
  have hI'_eq : I' = I.erase v' := by
    ext x
    simp [I', I, Finset.mem_erase, Set.mem_ofPred_eq, and_comm]
  have hv'I : v' ∈ I := (Set.Finite.mem_toFinset _).mpr (by rw [Set.mem_ofPred_eq]; omega)
  have hsum_I : ∑ x ∈ I, hT.outDegree z₁ x = T.edgeSet.ncard :=
    hT.sum_outDegree_eq_ncard_edgeSet z₁
  have hsum_I' : ∑ x ∈ I', hT.outDegree z₁ x = T.edgeSet.ncard - 1 := by
    have hadd := Finset.add_sum_erase I (hT.outDegree z₁) hv'I
    rw [hI'_eq]; omega
  have heven_I' : Even (∑ x ∈ I', hT.outDegree z₁ x) := by
    rw [hsum_I']; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  have hz₁I' : z₁ ∈ I' := (Set.Finite.mem_toFinset _).mpr
    ⟨by rw [hT.outDegree_root_eq_ncard_neighborSet]; omega, hv'_ne.symm⟩
  have hr_I' : ∀ x ∈ I', 2 ≤ hT.outDegree z₁ x := fun x hx ↦ by
    obtain ⟨hx1, hxv'⟩ : 1 ≤ hT.outDegree z₁ x ∧ x ≠ v' := (Set.Finite.mem_toFinset _).mp hx
    by_cases hxz₁ : x = z₁
    · subst hxz₁; rw [hT.outDegree_root_eq_ncard_neighborSet]; omega
    · have := hT.outDegree_add_one_eq_ncard_neighborSet hxz₁
      have := hne2 x hxv'
      omega
  exact ⟨hv'_ne, hz₂_ne_v', hout_v', hout_finset, hz₁I', hr_I', hsum_I', heven_I'⟩

private lemma isAntimagic_of_deg_two_partition {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hm : 3 ≤ T.edgeSet.ncard) (hodd : Odd T.edgeSet.ncard)
    {v' z₁ z₂ : V} (hne2 : ∀ v : V, v ≠ v' → (T.neighborSet v).ncard ≠ 2)
    (hzne : z₁ ≠ z₂) (hN_v' : T.neighborSet v' = {z₁, z₂})
    (hd₁ : 3 ≤ (T.neighborSet z₁).ncard)
    (D' : V → Finset ℕ)
    (hpd' : (((Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v ∧ v ≠ v'}).toFinset : Set V)
      ).PairwiseDisjoint D')
    (hbi' : ((Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v ∧ v ≠ v'}).toFinset).biUnion D' =
      Finset.Icc 1 (T.edgeSet.ncard - 1))
    (hempty' : ∀ x ∉ (Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v ∧ v ≠ v'}).toFinset, D' x = ∅)
    (hcard' : ∀ x ∈ (Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v ∧ v ≠ v'}).toFinset,
      (D' x).card = hT.outDegree z₁ x ∧ (∑ a ∈ D' x, a) % T.edgeSet.ncard = 0)
    (hsep : ∑ a ∈ D' z₁, a ≠ T.edgeSet.ncard + ∑ a ∈ D' z₂, a) :
    T.IsAntimagic := by
  classical
  let m := T.edgeSet.ncard
  let I := (Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v}).toFinset
  let I' := (Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v ∧ v ≠ v'}).toFinset
  have hz₂_ne : z₂ ≠ z₁ := hzne.symm
  obtain ⟨hv'_ne, hz₂_ne_v', hout_v', hout_finset, _, _, _, _⟩ :=
    deg_two_outDegree_setup hT hm hodd hne2 hzne hN_v' hd₁
  have hv'I : v' ∈ I := (Set.Finite.mem_toFinset _).mpr (by rw [Set.mem_ofPred_eq]; omega)
  have hI'_eq : I' = I.erase v' := by
    ext x; simp [I', I, Finset.mem_erase, Set.mem_ofPred_eq, and_comm]
  have hv'_notMem : v' ∉ I' := by simp [hI'_eq]
  have hD'_v' : D' v' = ∅ := hempty' v' hv'_notMem
  have hsub₁ : I.erase v' ⊆ I' := hI'_eq.symm.subset
  have hsub₂ : I' ⊆ I := hI'_eq ▸ Finset.erase_subset v' I
  obtain ⟨hpd, hbi, hempty, _, hcard_v', hsum_v', hD_ne⟩ :=
    insert_max_into_partition hv'I hsub₁ hsub₂ (by omega : 1 ≤ m) hpd' hbi' hempty'
  let D := Function.update D' v' (insert m (D' v'))
  have hcard : ∀ x ∈ I, (D x).card = hT.outDegree z₁ x := fun x hx ↦ by
    dsimp only [D]
    by_cases hxv' : x = v'
    · subst hxv'
      rw [hcard_v', hD'_v', Finset.card_empty, zero_add, hout_v']
    · have hxI' : x ∈ I' := by rw [hI'_eq]; exact Finset.mem_erase.mpr ⟨hxv', hx⟩
      rw [hD_ne x hxv', (hcard' x hxI').1]
  obtain ⟨f, hf_bij, himg⟩ :=
    hT.exists_bijectiveEdgeLabeling_of_partition z₁ D hpd hbi hempty hcard
  have hf_max : f (hT.parentEdge z₁ hz₂_ne) = m := by
    have himg_v' := himg v'
    rw [hout_finset, Finset.image_singleton (f := (f : T.edgeSet → ℕ))] at himg_v'
    have hDv' : D v' = {m} := by simp [D, hD'_v']
    rw [hDv', Finset.singleton_inj] at himg_v'
    exact himg_v'
  have hf_zs : hT.IsZeroSumLabeling z₁ f := by
    rw [hT.isZeroSumLabeling_iff, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    refine ⟨hf_bij, fun x hx ↦ ?_⟩
    have hxI : x ∈ I := (Set.Finite.mem_toFinset _).mpr hx
    rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg x) hf_bij]
    dsimp only [D]
    by_cases hxv' : x = v'
    · subst hxv'
      rw [hsum_v', hD'_v', Finset.sum_empty, add_zero, Nat.mod_self]
    · have hxI' : x ∈ I' := by rw [hI'_eq]; exact Finset.mem_erase.mpr ⟨hxv', hxI⟩
      rw [hD_ne x hxv', (hcard' x hxI').2]
  have hwz₁ : T.inducedWeight f z₁ = ∑ a ∈ D' z₁, a := by
    rw [hT.inducedWeight_root_eq_sum_outEdgeFinset z₁ f,
      hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg z₁) hf_bij]
    exact congrArg (fun S ↦ ∑ a ∈ S, a) (hD_ne z₁ hv'_ne.symm)
  have hwz₂ : T.inducedWeight f z₂ = m + ∑ a ∈ D' z₂, a := by
    rw [hT.inducedWeight_ne_root_eq_parentEdge_add_sum_outEdgeFinset hz₂_ne f, hf_max,
      hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg z₂) hf_bij]
    exact congrArg (fun S ↦ m + ∑ a ∈ S, a) (hD_ne z₂ hz₂_ne_v')
  exact isAntimagic_iff.mpr ⟨f, isAntimagicLabeling_of_isZeroSumLabeling_odd
    hT hodd hz₂_ne hf_zs hf_max (by rw [hwz₁, hwz₂]; exact hsep)⟩

private lemma isAntimagic_of_deg_two_leaf_neighbor {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hm : 3 ≤ T.edgeSet.ncard) (hodd : Odd T.edgeSet.ncard)
    {v' z₁ z₂ : V} (hne2 : ∀ v : V, v ≠ v' → (T.neighborSet v).ncard ≠ 2)
    (hzne : z₁ ≠ z₂) (hN_v' : T.neighborSet v' = {z₁, z₂})
    (hd₁ : 3 ≤ (T.neighborSet z₁).ncard) (hl₂ : T.IsLeaf z₂) : T.IsAntimagic := by
  let m := T.edgeSet.ncard
  let I' := (Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v ∧ v ≠ v'}).toFinset
  obtain ⟨_, _, _, _, hz₁I', hr_I', hsum_I', heven_I'⟩ :=
    deg_two_outDegree_setup hT hm hodd hne2 hzne hN_v' hd₁
  have hm_eq : ∑ x ∈ I', hT.outDegree z₁ x + 1 = m := by rw [hsum_I']; omega
  have hz₂_notMem : z₂ ∉ I' := fun hz₂I' ↦ by
    have hz₂_1 : 1 ≤ hT.outDegree z₁ z₂ := ((Set.Finite.mem_toFinset _).mp hz₂I').1
    have hz₂_0 : hT.outDegree z₁ z₂ = 0 :=
      (hT.outDegree_eq_zero_iff_isLeaf_of_ne hzne.symm).mpr hl₂
    omega
  have hr₁_eq : hT.outDegree z₁ z₁ = (T.neighborSet z₁).ncard :=
    hT.outDegree_root_eq_ncard_neighborSet z₁
  rcases Nat.even_or_odd (hT.outDegree z₁ z₁) with hr₁_ev | hr₁_od
  · obtain ⟨D', hpd', hbi', hempty', hD'⟩ :=
      Nat.exists_even_zerosum_partition_finset I' (hT.outDegree z₁) hr_I' heven_I'
    have hw₁_ge : 2 * m ≤ ∑ a ∈ D' z₁, a := by
      rw [(hD' z₁ hz₁I').2.2.2.1 hr₁_ev, hm_eq]
      obtain ⟨k, hk⟩ := hr₁_ev
      exact Nat.mul_le_mul_right m (by omega)
    refine isAntimagic_of_deg_two_partition hT hm hodd hne2 hzne hN_v' hd₁ D'
      hpd' (hsum_I' ▸ hbi') hempty'
      (fun x hx ↦ ⟨(hD' x hx).1, by simpa only [hm_eq, m] using (hD' x hx).2.1⟩) ?_
    rw [hempty' z₂ hz₂_notMem, Finset.sum_empty]
    omega
  · obtain ⟨D', hpd', hbi', hempty', _, hw₁_ge, hD'⟩ :=
      Nat.exists_even_zerosum_partition_with_setC I' (hT.outDegree z₁) hr_I' heven_I' hz₁I' hr₁_od
    rw [hm_eq] at hw₁_ge
    refine isAntimagic_of_deg_two_partition hT hm hodd hne2 hzne hN_v' hd₁ D'
      hpd' (hsum_I' ▸ hbi') hempty'
      (fun x hx ↦ ⟨(hD' x hx).1, by simpa only [hm_eq, m] using (hD' x hx).2.1⟩) ?_
    rw [hempty' z₂ hz₂_notMem, Finset.sum_empty]
    omega

private lemma isAntimagic_of_deg_two_both_ge_three {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hm : 3 ≤ T.edgeSet.ncard) (hodd : Odd T.edgeSet.ncard)
    {v' z₁ z₂ : V} (hne2 : ∀ v : V, v ≠ v' → (T.neighborSet v).ncard ≠ 2)
    (hzne : z₁ ≠ z₂) (hN_v' : T.neighborSet v' = {z₁, z₂})
    (hd₁ : 3 ≤ (T.neighborSet z₁).ncard)
    (hd_le : (T.neighborSet z₁).ncard ≤ (T.neighborSet z₂).ncard) : T.IsAntimagic := by
  classical
  let m := T.edgeSet.ncard
  let I' := (Set.toFinite {v : V | 1 ≤ hT.outDegree z₁ v ∧ v ≠ v'}).toFinset
  obtain ⟨_, hz₂_ne_v', _, _, hz₁I', hr_I', hsum_I', heven_I'⟩ :=
    deg_two_outDegree_setup hT hm hodd hne2 hzne hN_v' hd₁
  have hm_eq : ∑ x ∈ I', hT.outDegree z₁ x + 1 = m := by rw [hsum_I']; omega
  have hr₁_eq : hT.outDegree z₁ z₁ = (T.neighborSet z₁).ncard :=
    hT.outDegree_root_eq_ncard_neighborSet z₁
  have hr₂_add : hT.outDegree z₁ z₂ + 1 = (T.neighborSet z₂).ncard :=
    hT.outDegree_add_one_eq_ncard_neighborSet hzne.symm
  have hz₂I' : z₂ ∈ I' := (Set.Finite.mem_toFinset _).mpr ⟨by omega, hz₂_ne_v'⟩
  rcases Nat.even_or_odd (hT.outDegree z₁ z₁) with hr₁_ev | hr₁_od
  · rcases Nat.even_or_odd (hT.outDegree z₁ z₂) with hr₂_ev | hr₂_od
    · obtain ⟨D', hpd', hbi', hempty', hD'⟩ :=
        Nat.exists_even_zerosum_partition_finset I' (hT.outDegree z₁) hr_I' heven_I'
      refine isAntimagic_of_deg_two_partition hT hm hodd hne2 hzne hN_v' hd₁ D'
        hpd' (hsum_I' ▸ hbi') hempty'
        (fun x hx ↦ ⟨(hD' x hx).1, by simpa only [hm_eq, m] using (hD' x hx).2.1⟩) ?_
      rw [(hD' z₁ hz₁I').2.2.2.1 hr₁_ev, (hD' z₂ hz₂I').2.2.2.1 hr₂_ev, hm_eq]
      obtain ⟨k₁, hk₁⟩ := hr₁_ev; obtain ⟨k₂, hk₂⟩ := hr₂_ev
      have hmul_le := Nat.mul_le_mul_right m (show hT.outDegree z₁ z₁ / 2 ≤ hT.outDegree z₁ z₂ / 2
        by omega)
      omega
    · obtain ⟨D', hpd', hbi', hempty', hsum₂, _, hD'⟩ :=
        Nat.exists_even_zerosum_partition_with_setC I' (hT.outDegree z₁) hr_I' heven_I' hz₂I' hr₂_od
      refine isAntimagic_of_deg_two_partition hT hm hodd hne2 hzne hN_v' hd₁ D'
        hpd' (hsum_I' ▸ hbi') hempty'
        (fun x hx ↦ ⟨(hD' x hx).1, by simpa only [hm_eq, m] using (hD' x hx).2.1⟩) ?_
      rw [(hD' z₁ hz₁I').2.2.2.1 hr₁_ev, hsum₂, hm_eq]
      have hmul_le := Nat.mul_le_mul_right m
        (show hT.outDegree z₁ z₁ / 2 ≤ (hT.outDegree z₁ z₂ + 1) / 2 by omega)
      omega
  · rcases Nat.even_or_odd (hT.outDegree z₁ z₂) with hr₂_ev | hr₂_od
    · let F := I'.filter (fun x ↦ Odd (hT.outDegree z₁ x))
      have hz₁F : z₁ ∈ F := Finset.mem_filter.mpr ⟨hz₁I', hr₁_od⟩
      obtain ⟨l, hl⟩ := Nat.even_card_filter_odd_of_even_sum I' (hT.outDegree z₁) heven_I'
      change F.card = l + l at hl
      have hposF : 0 < F.card := Finset.card_pos.mpr ⟨z₁, hz₁F⟩
      have hpos_er : 0 < (F.erase z₁).card := by rw [Finset.card_erase_of_mem hz₁F]; omega
      obtain ⟨u₀, hu₀_er⟩ := Finset.card_pos.mp hpos_er
      obtain ⟨hu₀_ne, hu₀F⟩ := Finset.mem_erase.mp hu₀_er
      obtain ⟨hu₀I', hu₀_od⟩ := Finset.mem_filter.mp hu₀F
      obtain ⟨D', hpd', hbi', hempty', hsum₁, _, hD'⟩ :=
        Nat.exists_even_zerosum_partition_with_setA_setC I' (hT.outDegree z₁) hr_I' heven_I'
          hz₁I' hu₀I' hu₀_ne.symm hr₁_od hu₀_od
      refine isAntimagic_of_deg_two_partition hT hm hodd hne2 hzne hN_v' hd₁ D'
        hpd' (hsum_I' ▸ hbi') hempty'
        (fun x hx ↦ ⟨(hD' x hx).1, by simpa only [hm_eq, m] using (hD' x hx).2.1⟩) ?_
      rw [hsum₁, (hD' z₂ hz₂I').2.2.2.1 hr₂_ev, hm_eq]
      have hmul_le := Nat.mul_le_mul_right m
        (show (hT.outDegree z₁ z₁ - 1) / 2 ≤ hT.outDegree z₁ z₂ / 2 by omega)
      omega
    · obtain ⟨D', hpd', hbi', hempty', hsum₁, hsum₂, hD'⟩ :=
        Nat.exists_even_zerosum_partition_with_setA_setC I' (hT.outDegree z₁) hr_I' heven_I'
          hz₁I' hz₂I' hzne hr₁_od hr₂_od
      refine isAntimagic_of_deg_two_partition hT hm hodd hne2 hzne hN_v' hd₁ D'
        hpd' (hsum_I' ▸ hbi') hempty'
        (fun x hx ↦ ⟨(hD' x hx).1, by simpa only [hm_eq, m] using (hD' x hx).2.1⟩) ?_
      rw [hsum₁, hsum₂, hm_eq]
      have hmul_le := Nat.mul_le_mul_right m
        (show (hT.outDegree z₁ z₁ - 1) / 2 ≤ (hT.outDegree z₁ z₂ + 1) / 2 by omega)
      omega

/-- **Kaplan–Lev–Roditty (2009) & Liang–Wong–Zhu (2014) Antimagic Tree Theorem**: every finite tree
`T` not isomorphic to `completeGraph (Fin 2)` (`K_2`) and having at most one vertex of degree `2`
is antimagic. -/
theorem IsTree.isAntimagic_of_ncard_degree_two_le_one {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hK2 : ¬ Nonempty (T ≃g completeGraph (Fin 2)))
    (hdeg2 : {v : V | (T.neighborSet v).ncard = 2}.ncard ≤ 1) : T.IsAntimagic := by
  rcases Nat.even_or_odd T.edgeSet.ncard with heven | hodd
  · obtain ⟨_, f, _, hf⟩ := hT.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even heven hdeg2
    exact isAntimagic_iff.mpr ⟨f, hf⟩
  · have hm_ne1 : T.edgeSet.ncard ≠ 1 := fun h1 ↦
      hK2 (hT.nonempty_iso_completeGraph_fin_two_iff_ncard_edgeSet_eq_one.mpr h1)
    have hm : 3 ≤ T.edgeSet.ncard := by obtain ⟨k, hk⟩ := hodd; omega
    have hcard : 4 ≤ Nat.card V := by have := hT.ncard_edgeSet_add_one; omega
    by_cases hex2 : ∃ v' : V, (T.neighborSet v').ncard = 2
    · obtain ⟨v', hv'2⟩ := hex2
      have hne2 : ∀ v : V, v ≠ v' → (T.neighborSet v).ncard ≠ 2 := fun v hvv' h2 ↦ by
        have hsub : ({v, v'} : Set V) ⊆ {w : V | (T.neighborSet w).ncard = 2} := by
          rintro w (rfl | rfl) <;> assumption
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair hvv'] at hle
        omega
      obtain ⟨u₁, u₂, hu12, hN_v'⟩ := Set.ncard_eq_two.mp hv'2
      have hadj₁ : T.Adj v' u₁ := by
        have : u₁ ∈ T.neighborSet v' := by rw [hN_v']; simp
        exact this
      have hadj₂ : T.Adj v' u₂ := by
        have : u₂ ∈ T.neighborSet v' := by rw [hN_v']; simp
        exact this
      have hu₁_ne_v' : u₁ ≠ v' := (T.ne_of_adj hadj₁).symm
      have hu₂_ne_v' : u₂ ≠ v' := (T.ne_of_adj hadj₂).symm
      have hnot_both_leaves : ¬ (T.IsLeaf u₁ ∧ T.IsLeaf u₂) := by
        rintro ⟨hl₁, hl₂⟩
        have hall : ∀ w : V, w ∈ ({v', u₁, u₂} : Set V) := fun w ↦ by
          obtain ⟨p⟩ := hT.connected.preconnected v' w
          suffices ∀ {x y : V} (q : T.Walk x y),
              x ∈ ({v', u₁, u₂} : Set V) → y ∈ ({v', u₁, u₂} : Set V) from
            this p (Or.inl rfl)
          intro x y q
          induction q with
          | nil => exact id
          | @cons a b c hab _ ih =>
            refine fun ha ↦ ih ?_
            rcases ha with rfl | rfl | rfl
            · have hb : b ∈ ({u₁, u₂} : Set V) := hN_v' ▸ hab
              exact Or.inr hb
            · exact Or.inl (hl₁.eq_of_adj hab hadj₁.symm)
            · exact Or.inl (hl₂.eq_of_adj hab hadj₂.symm)
        have huniv : (Set.univ : Set V).ncard ≤ ({v', u₁, u₂} : Set V).ncard :=
          Set.ncard_le_ncard (fun w _ ↦ hall w) (Set.toFinite _)
        rw [Set.ncard_univ] at huniv
        have hle3 : ({v', u₁, u₂} : Set V).ncard ≤ 3 :=
          (Set.ncard_insert_le v' {u₁, u₂}).trans
            (Nat.add_le_add_right ((Set.ncard_insert_le u₁ {u₂}).trans (by simp)) 1)
        omega
      by_cases hl₁ : T.IsLeaf u₁
      · have hnl₂ : ¬ T.IsLeaf u₂ := fun hl₂ ↦ hnot_both_leaves ⟨hl₁, hl₂⟩
        have hd₂ : 3 ≤ (T.neighborSet u₂).ncard := by
          have := two_le_ncard_neighborSet_of_not_isLeaf hT.connected (by omega) hnl₂
          have := hne2 u₂ hu₂_ne_v'; omega
        exact isAntimagic_of_deg_two_leaf_neighbor hT hm hodd hne2 hu12.symm
          (by rw [hN_v', Set.pair_comm]) hd₂ hl₁
      · have hd₁ : 3 ≤ (T.neighborSet u₁).ncard := by
          have := two_le_ncard_neighborSet_of_not_isLeaf hT.connected (by omega) hl₁
          have := hne2 u₁ hu₁_ne_v'; omega
        by_cases hl₂ : T.IsLeaf u₂
        · exact isAntimagic_of_deg_two_leaf_neighbor hT hm hodd hne2 hu12 hN_v' hd₁ hl₂
        · have hd₂ : 3 ≤ (T.neighborSet u₂).ncard := by
            have := two_le_ncard_neighborSet_of_not_isLeaf hT.connected (by omega) hl₂
            have := hne2 u₂ hu₂_ne_v'; omega
          rcases le_total (T.neighborSet u₁).ncard (T.neighborSet u₂).ncard with hle | hle
          · exact isAntimagic_of_deg_two_both_ge_three hT hm hodd hne2 hu12 hN_v' hd₁ hle
          · exact isAntimagic_of_deg_two_both_ge_three hT hm hodd hne2 hu12.symm
              (by rw [hN_v', Set.pair_comm]) hd₂ hle
    · push Not at hex2
      exact isAntimagic_of_no_deg_two hT hm hodd hex2

end OddTrees

/-! ### 3. The Hartsfield–Ringel Antimagic Graph Conjecture -/

section HartsfieldRingel

/-- A connected finite graph `G` is isomorphic to `completeGraph (Fin 2)` (`K_2`) if and only if
`G.edgeSet.ncard = 1`. -/
theorem Connected.nonempty_iso_completeGraph_fin_two_iff_ncard_edgeSet_eq_one
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    Nonempty (G ≃g completeGraph (Fin 2)) ↔ G.edgeSet.ncard = 1 := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have hcard : G.edgeSet.ncard = (completeGraph (Fin 2)).edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr φ.mapEdgeSet
    have hK2 : (completeGraph (Fin 2)).IsTree := by
      have hiso : pathGraph 2 ≃g completeGraph (Fin 2) :=
        { toEquiv := Equiv.refl (Fin 2)
          map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide }
      have hp2 : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
      exact ⟨hiso.connected_iff.mp hp2.connected, hiso.isAcyclic_iff.mp hp2.isAcyclic⟩
    have hn := hK2.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hn
    omega
  · rw [hG.nonempty_iso_completeGraph_fin_two_iff]
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    have hle : T.edgeSet.ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard (edgeSet_mono hTG) (Set.toFinite _)
    have hcard := hT.ncard_edgeSet_add_one
    by_cases hT0 : T.edgeSet.ncard = 0
    · exfalso
      have hss : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hempty : G.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b => exact G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim a b)
      rw [hempty, Set.ncard_empty] at h1
      omega
    · omega

/-- The **Hartsfield–Ringel Antimagic Graph Conjecture** (Hartsfield & Ringel, *Pearls in Graph
Theory*, Academic Press, 1990, pp. 108–109): every finite connected simple graph not isomorphic to
`K_2` (`completeGraph (Fin 2)`) is antimagic. -/
def HartsfieldRingelConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected → ¬ Nonempty (G ≃g completeGraph (Fin 2)) → G.IsAntimagic

/-- Definitional unfolding of `SimpleGraph.HartsfieldRingelConjecture`. -/
lemma hartsfieldRingelConjecture_def :
    HartsfieldRingelConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected → ¬ Nonempty (G ≃g completeGraph (Fin 2)) → G.IsAntimagic) := rfl

/-- Universe-polymorphic elimination of `HartsfieldRingelConjecture` onto any finite vertex type
`V` and connected graph `G : SimpleGraph V` not isomorphic to `K_2`. -/
theorem HartsfieldRingelConjecture.isAntimagic (hHR : HartsfieldRingelConjecture)
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hK2 : ¬ Nonempty (G ≃g completeGraph (Fin 2))) : G.IsAntimagic := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let φ : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
  have hconn' : (G.comap e.symm).Connected := φ.connected_iff.mp hconn
  have hK2' : ¬ Nonempty (G.comap e.symm ≃g completeGraph (Fin 2)) :=
    fun ⟨ψ⟩ ↦ hK2 ⟨φ.trans ψ⟩
  exact φ.isAntimagic_iff.mpr (hHR (Nat.card V) (G.comap e.symm) hconn' hK2')

/-- Equivalence of `HartsfieldRingelConjecture` with quantification over all finite types
`V : Type` and connected graphs `G : SimpleGraph V`. -/
theorem hartsfieldRingelConjecture_iff_forall_finite :
    HartsfieldRingelConjecture ↔
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.Connected → ¬ Nonempty (G ≃g completeGraph (Fin 2)) → G.IsAntimagic :=
  ⟨fun hHR _ _ _ hconn hK2 ↦ hHR.isAntimagic hconn hK2,
    fun h n G hconn hK2 ↦ h (Fin n) G hconn hK2⟩

/-- Edge-cardinality characterization of `HartsfieldRingelConjecture`: a finite connected simple
graph `G` is antimagic if and only if `G.edgeSet.ncard ≠ 1`. -/
theorem hartsfieldRingelConjecture_iff_ncard_edgeSet_ne_one :
    HartsfieldRingelConjecture ↔
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.Connected → (G.IsAntimagic ↔ G.edgeSet.ncard ≠ 1) := by
  rw [hartsfieldRingelConjecture_iff_forall_finite]
  refine ⟨fun h V _ G hconn ↦ ⟨fun ham h1 ↦ ?_, fun hne ↦ h V G hconn ?_⟩,
    fun h V _ G hconn hK2 ↦ (h V G hconn).mpr ?_⟩
  · obtain ⟨φ⟩ := hconn.nonempty_iso_completeGraph_fin_two_iff_ncard_edgeSet_eq_one.mpr h1
    exact ZeroSumAntimagic.not_isAntimagic_completeGraph_fin_two (φ.isAntimagic_iff.mp ham)
  · exact mt hconn.nonempty_iso_completeGraph_fin_two_iff_ncard_edgeSet_eq_one.mp hne
  · exact mt hconn.nonempty_iso_completeGraph_fin_two_iff_ncard_edgeSet_eq_one.mpr hK2

end HartsfieldRingel

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- The single-vertex tree `pathGraph 1` (`K_1`, `0` edges) is antimagic. -/
theorem isAntimagic_pathGraph_one : (pathGraph 1).IsAntimagic := by
  have hT : (pathGraph 1).IsTree := isTree_pathGraph.mpr (by decide)
  have hK2 : ¬ Nonempty (pathGraph 1 ≃g completeGraph (Fin 2)) := by
    rw [hT.connected.nonempty_iso_completeGraph_fin_two_iff, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    decide
  have hdeg2 : {v : Fin 1 | ((pathGraph 1).neighborSet v).ncard = 2}.ncard ≤ 1 :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
  exact hT.isAntimagic_of_ncard_degree_two_le_one hK2 hdeg2

private def pathGraphFourLabelFn : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun x y ↦ match min x.val y.val with | 0 => 1 | 1 => 3 | _ => 2,
    fun x y ↦ by dsimp only; rw [Nat.min_comm]⟩

private def pathGraphFourAntimagicLabeling : (pathGraph 4).EdgeLabeling ℕ :=
  fun e ↦ pathGraphFourLabelFn e.val

/-- The `4`-vertex path graph `pathGraph 4` (`P_4`) is antimagic (witnessed by edge labels `1, 3, 2`
inducing distinct vertex weights `1, 4, 5, 2`), showing that the degree-`2` count bound
`{v | (T.neighborSet v).ncard = 2}.ncard ≤ 1` in `IsTree.isAntimagic_of_ncard_degree_two_le_one` is
sufficient rather than necessary. -/
theorem isAntimagic_pathGraph_four : (pathGraph 4).IsAntimagic := by
  have hcard_e : (pathGraph 4).edgeSet.ncard = 3 := by
    have h := (isTree_pathGraph.mpr (by decide : 4 ≠ 0)).ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h; omega
  have hbij : (pathGraph 4).IsBijectiveEdgeLabeling pathGraphFourAntimagicLabeling := by
    rw [isBijectiveEdgeLabeling_iff, hcard_e]
    refine ⟨fun ⟨e, he⟩ _ ↦ ?_, fun ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq ↦ ?_, fun k hk ↦ ?_⟩
    · change pathGraphFourLabelFn e ∈ Set.Icc 1 3; rw [Set.mem_Icc]
      induction e using Sym2.ind with
      | _ a b =>
        have hab : (pathGraph 4).Adj a b := (pathGraph 4).mem_edgeSet.mp he
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
    · change pathGraphFourLabelFn e₁ = pathGraphFourLabelFn e₂ at heq
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hab₁ : (pathGraph 4).Adj a₁ b₁ := (pathGraph 4).mem_edgeSet.mp he₁
          have hab₂ : (pathGraph 4).Adj a₂ b₂ := (pathGraph 4).mem_edgeSet.mp he₂
          apply Subtype.ext; rw [Sym2.eq_iff]
          fin_cases a₁ <;> fin_cases b₁ <;>
            first | exact absurd hab₁ (by decide) |
              (fin_cases a₂ <;> fin_cases b₂ <;>
                first | exact absurd hab₂ (by decide) | decide | (exfalso; revert heq; decide))
    · obtain ⟨hk1, hk3⟩ := hk
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · exact ⟨⟨s(0, 1), (pathGraph 4).mem_edgeSet.mpr (by decide)⟩, Set.mem_univ _, rfl⟩
      · exact ⟨⟨s(2, 3), (pathGraph 4).mem_edgeSet.mpr (by decide)⟩, Set.mem_univ _, rfl⟩
      · exact ⟨⟨s(1, 2), (pathGraph 4).mem_edgeSet.mpr (by decide)⟩, Set.mem_univ _, rfl⟩
  refine isAntimagic_iff.mpr ⟨pathGraphFourAntimagicLabeling,
    isAntimagicLabeling_iff.mpr ⟨hbij, fun u v huv ↦ ?_⟩⟩
  rw [inducedWeight_eq_sum_neighborFinset, inducedWeight_eq_sum_neighborFinset] at huv
  fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; revert huv; decide)

/-- The `4`-vertex path graph `pathGraph 4` has exactly `2` vertices of degree `2` (`1` and `2`),
so it lies outside the hypothesis `{v | (T.neighborSet v).ncard = 2}.ncard ≤ 1` while still being
antimagic (`isAntimagic_pathGraph_four`). -/
theorem ncard_degree_two_pathGraph_four :
    {v : Fin 4 | ((pathGraph 4).neighborSet v).ncard = 2}.ncard = 2 := by
  have hset : {v : Fin 4 | ((pathGraph 4).neighborSet v).ncard = 2} = ({1, 2} : Set (Fin 4)) := by
    ext v; simp only [Set.mem_ofPred_eq, ← coe_neighborFinset, Set.ncard_coe_finset]
    fin_cases v <;> decide
  rw [hset, Set.ncard_pair (by decide : (1 : Fin 4) ≠ 2)]

end Witnesses

end SimpleGraph
