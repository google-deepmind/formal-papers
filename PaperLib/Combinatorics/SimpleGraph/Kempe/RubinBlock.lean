module

public import PaperLib.Combinatorics.SimpleGraph.GallaiTree

import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.BlockMetric

/-!
# Good Cycles, Endblock Connectivity, and Rubin's Block Lemma

Good cycles (`SimpleGraph.IsGoodCycle`), block-cut endblock connectivity and iterated
induced-subgraph isomorphism (`SimpleGraph.isoInduceImage`), and Rubin's block lemma
(`SimpleGraph.exists_induce_isGoodCycle_of_not_isGallaiTree`,
`SimpleGraph.exists_induce_isGoodCycle_iff_not_isGallaiTree`).

## Main declarations

- **Good cycles**: `SimpleGraph.IsGoodCycle`, `SimpleGraph.isGoodCycle_def`,
  `SimpleGraph.isGoodCycle_iff`, `SimpleGraph.Iso.isGoodCycle_iff`,
  `SimpleGraph.IsGoodCycle.four_le_card`, `SimpleGraph.IsGoodCycle.even_card`,
  `SimpleGraph.IsGoodCycle.connected`, `SimpleGraph.IsGoodCycle.not_isCutVertex`,
  `SimpleGraph.IsGoodCycle.two_le_degree`, `SimpleGraph.IsGoodCycle.degree_le_three`,
  `SimpleGraph.IsGoodCycle.not_isGallaiTree`,
  `SimpleGraph.IsGoodCycle.iso_cycleGraph_or_exists_unique_chord`,
  `SimpleGraph.isGoodCycle_cycleGraph_four`, `SimpleGraph.isGoodCycle_diamondGraph`,
  `SimpleGraph.not_isGoodCycle_cycleGraph_three`, `SimpleGraph.not_isGoodCycle_top_four`.
- **Block-cut endblock API**: `SimpleGraph.isoInduceImage`, `SimpleGraph.coe_isoInduceImage_apply`,
  `SimpleGraph.coe_isoInduceImage_symm_apply`,
  `SimpleGraph.forall_adj_mem_isBlock_of_not_isCutVertex`,
  `SimpleGraph.exists_two_endblocks_of_exists_isCutVertex`,
  `SimpleGraph.connected_induce_compl_endblock_noncut`.
- **Rubin's Block Lemma**: `SimpleGraph.exists_induce_isGoodCycle_of_connected_of_not_isCutVertex`,
  `SimpleGraph.exists_induce_isGoodCycle_of_not_isGallaiTree`,
  `SimpleGraph.not_isGallaiForest_of_induce_isGoodCycle`,
  `SimpleGraph.exists_induce_isGoodCycle_iff_not_isGallaiTree`.

## References

* Daniel W. Cranston, Reem Mahmoud, *Kempe Equivalent List Colorings*, arXiv:2112.07439 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Good Cycles -/

section GoodCycle

variable {V W : Type*}

private lemma cycleGraph_adj_iff_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i - j = 1 ∨ j - i = 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩; exact cycleGraph_adj

private lemma cycleGraph_adj_of_succ_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i j : Fin n}
    (h : j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = n - 1)) : (cycleGraph n).Adj i j := by
  rw [cycleGraph_adj_iff_two_le hn]; rcases h with h | ⟨hi, hj⟩
  · exact Or.inr <| Fin.ext <| by
      rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by omega)), Fin.val_one' n,
        Nat.mod_eq_of_lt (by omega)]; omega
  · exact Or.inl <| Fin.ext <| by
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)), Fin.val_one' n,
        Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycleGraph_adj_val_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i j : Fin n}
    (hij : i.val < j.val) (hadj : (cycleGraph n).Adj i j) :
    j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = n - 1) := by
  rw [cycleGraph_adj_iff_two_le hn] at hadj
  rcases hadj with h | h <;> have hv := congrArg Fin.val h
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij), Fin.val_one' n,
      Nat.mod_eq_of_lt (by omega)] at hv; right; omega
  · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (le_of_lt hij)), Fin.val_one' n,
      Nat.mod_eq_of_lt (by omega)] at hv; left; omega

/-- A simple graph `G` is a **good cycle** (`IsGoodCycle G`) if it is a spanning supergraph of an
even cycle `cycleGraph n` (`4 ≤ n`, `Even n`) with at most one chord. -/
def IsGoodCycle (G : SimpleGraph V) : Prop :=
  ∃ n, 4 ≤ n ∧ Even n ∧ ∃ e : V ≃ Fin n,
    (∀ i j, (cycleGraph n).Adj i j → G.Adj (e.symm i) (e.symm j)) ∧ ∃ u v, ∀ x y,
      G.Adj (e.symm x) (e.symm y) → (cycleGraph n).Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- Definitional expansion of `SimpleGraph.IsGoodCycle`. -/
lemma isGoodCycle_def (G : SimpleGraph V) :
    G.IsGoodCycle = ∃ n, 4 ≤ n ∧ Even n ∧ ∃ e : V ≃ Fin n,
      (∀ i j, (cycleGraph n).Adj i j → G.Adj (e.symm i) (e.symm j)) ∧ ∃ u v, ∀ x y,
        G.Adj (e.symm x) (e.symm y) →
          (cycleGraph n).Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := rfl

/-- Logical characterization of `SimpleGraph.IsGoodCycle`. -/
@[simp, grind =]
theorem isGoodCycle_iff {G : SimpleGraph V} :
    G.IsGoodCycle ↔ ∃ n, 4 ≤ n ∧ Even n ∧ ∃ e : V ≃ Fin n,
      (∀ i j, (cycleGraph n).Adj i j → G.Adj (e.symm i) (e.symm j)) ∧ ∃ u v, ∀ x y,
        G.Adj (e.symm x) (e.symm y) →
          (cycleGraph n).Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := Iff.rfl

private lemma isGoodCycle_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsGoodCycle) : H.IsGoodCycle := by
  obtain ⟨n, hn, he, φ, hc, u, v, hch⟩ := hG
  exact ⟨n, hn, he, e.symm.toEquiv.trans φ, fun i j h ↦ e.map_rel_iff.mpr (hc i j h),
    u, v, fun x y h ↦ hch x y (e.map_rel_iff.mp h)⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsGoodCycle`. -/
theorem Iso.isGoodCycle_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsGoodCycle ↔ H.IsGoodCycle := ⟨isGoodCycle_of_iso e, isGoodCycle_of_iso e.symm⟩

/-- Every finite good cycle has at least `4` vertices. -/
theorem IsGoodCycle.four_le_card [Fintype V] {G : SimpleGraph V} (hG : G.IsGoodCycle) :
    4 ≤ Fintype.card V := by obtain ⟨n, hn, -, e, -⟩ := hG; simpa [Fintype.card_congr e] using hn

/-- Every finite good cycle has an even number of vertices. -/
theorem IsGoodCycle.even_card [Fintype V] {G : SimpleGraph V} (hG : G.IsGoodCycle) :
    Even (Fintype.card V) := by obtain ⟨_, -, he, e, -⟩ := hG; simpa [Fintype.card_congr e] using he

/-- Every good cycle is connected. -/
theorem IsGoodCycle.connected {G : SimpleGraph V} (hG : G.IsGoodCycle) : G.Connected := by
  obtain ⟨n, hn, -, e, hcyc, -⟩ := hG; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Nonempty V := ⟨e.symm 0⟩
  exact Connected.mk fun x y ↦ let ⟨p⟩ := connected_cycleGraph_add_one (n := m) (e x) (e y)
    ⟨(p.map ⟨e.symm, @hcyc⟩).copy (e.symm_apply_apply x) (e.symm_apply_apply y)⟩

/-- No vertex of a good cycle is a cut vertex. -/
theorem IsGoodCycle.not_isCutVertex {G : SimpleGraph V} (hG : G.IsGoodCycle) (v : V) :
    ¬ G.IsCutVertex v := by
  obtain ⟨n, hn, -, e, hcyc, -⟩ := hG; intro hcut
  apply not_isCutVertex_cycleGraph (n := n) (by omega) (e v)
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut ⊢
  obtain ⟨x, y, hxv, hyv, -, hall⟩ := hcut
  refine ⟨e x, e y, fun h ↦ hxv (e.injective h), fun h ↦ hyv (e.injective h), ?_, fun p ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact connected_cycleGraph_add_one _ _
  · have hv := hall ((p.map ⟨e.symm, @hcyc⟩).copy (e.symm_apply_apply x) (e.symm_apply_apply y))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hv
    obtain ⟨i, hi, hiv⟩ := hv; exact (e.symm_apply_eq.mp hiv) ▸ hi

/-- Every vertex of a finite good cycle has degree at least `2`. -/
theorem IsGoodCycle.two_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsGoodCycle) (v : V) : 2 ≤ G.degree v := by
  classical
  obtain ⟨n, hn, -, e, hcyc, -⟩ := hG; obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hle := Finset.card_le_card (s := ((cycleGraph (m + 3)).neighborFinset (e v)).map
    e.symm.toEmbedding) (t := G.neighborFinset v) fun w hw ↦ by
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_neighborFinset] at hw ⊢
      obtain ⟨i, hi, rfl⟩ := hw; simpa using hcyc (e v) i hi
  rwa [Finset.card_map, card_neighborFinset_eq_degree, cycleGraph_degree_three_le,
    card_neighborFinset_eq_degree] at hle

/-- Every vertex of a finite good cycle has degree at most `3`. -/
theorem IsGoodCycle.degree_le_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsGoodCycle) (v : V) : G.degree v ≤ 3 := by
  classical
  obtain ⟨n, hn, -, e, -, u, w, hc⟩ := hG; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let extra : Finset (Fin (m + 2)) := (if e v = u then {w} else ∅) ∪ (if e v = w then {u} else ∅)
  have hsub : (G.neighborFinset v).map e.toEmbedding ⊆
      (cycleGraph (m + 2)).neighborFinset (e v) ∪ extra := fun y hy ↦ by
    obtain ⟨z, hvz, rfl⟩ := Finset.mem_map.mp hy
    rcases hc (e v) (e z) (by simpa using (mem_neighborFinset _ _ _).mp hvz) with
      h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    exacts [Finset.mem_union_left _ ((mem_neighborFinset _ _ _).mpr h),
      Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [h1])),
      Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [h1]))]
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, card_neighborFinset_eq_degree, cycleGraph_neighborFinset] at hle
  exact hle.trans (Nat.add_le_add Finset.card_le_two
    (show extra.card ≤ 1 by by_cases hu : e v = u <;> by_cases hw : e v = w <;> simp_all [extra]))

/-- No good cycle is a Gallai tree. -/
theorem IsGoodCycle.not_isGallaiTree {G : SimpleGraph V} (hG : G.IsGoodCycle) :
    ¬ G.IsGallaiTree := by
  intro hgt; have hB := isBlock_univ_of_forall_not_isCutVertex hG.connected hG.not_isCutVertex
  obtain ⟨n, hn, heven, e, -, u, v, hchord⟩ := hG; have : NeZero n := ⟨by omega⟩
  have : Fintype V := Fintype.ofEquiv (Fin n) e.symm
  rcases hgt.2 Set.univ hB with hcl | hodd
  · have hnad : ∀ a b : Fin n, b.val = a.val + 2 → ¬ (cycleGraph n).Adj a b := fun a b hab h ↦ by
      rcases cycleGraph_adj_val_lt (by omega) (by omega) h with h1 | ⟨_, h2⟩ <;> omega
    have h02 := hcl (Set.mem_univ (e.symm ⟨0, by omega⟩)) (Set.mem_univ (e.symm ⟨2, by omega⟩))
      (e.symm.injective.ne (by simp [Fin.ext_iff]))
    have h13 := hcl (Set.mem_univ (e.symm ⟨1, by omega⟩)) (Set.mem_univ (e.symm ⟨3, by omega⟩))
      (e.symm.injective.ne (by simp [Fin.ext_iff]))
    rcases (hchord _ _ h02).resolve_left (hnad _ _ rfl) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases (hchord _ _ h13).resolve_left (hnad _ _ rfl) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      simp [Fin.ext_iff] at h1
  · exact Nat.not_odd_iff_even.mpr (by simpa [Fintype.card_congr e] using heven)
      ((G.induceUnivIso.isOddCycle_iff).mp hodd).card_odd_and_three_le.2

/-- Structure theorem for good cycles: every finite good cycle is either isomorphic to
`cycleGraph n` (`4 ≤ n`, `Even n`) or is `cycleGraph n` plus a unique chord `{u, v}` with exact
degrees `3` at `u, v` and `2` elsewhere. -/
theorem IsGoodCycle.iso_cycleGraph_or_exists_unique_chord [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsGoodCycle) :
    ∃ n : ℕ, 4 ≤ n ∧ Even n ∧ ∃ e : V ≃ Fin n,
      (∀ x y : Fin n, (cycleGraph n).Adj x y → G.Adj (e.symm x) (e.symm y)) ∧
      (Nonempty (G ≃g cycleGraph n) ∨
        ∃ u v : Fin n, u ≠ v ∧ ¬ (cycleGraph n).Adj u v ∧ G.Adj (e.symm u) (e.symm v) ∧
          (∀ x y : Fin n, G.Adj (e.symm x) (e.symm y) ↔
            (cycleGraph n).Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧
          G.degree (e.symm u) = 3 ∧ G.degree (e.symm v) = 3 ∧
          ∀ x : Fin n, x ≠ u → x ≠ v → G.degree (e.symm x) = 2) := by
  obtain ⟨n, hn, heven, e, hcyc, u, v, hchord⟩ := hG; refine ⟨n, hn, heven, e, hcyc, ?_⟩
  by_cases hch : u ≠ v ∧ ¬ (cycleGraph n).Adj u v ∧ G.Adj (e.symm u) (e.symm v)
  · right; rcases hch with ⟨huv, hncyc, hadj⟩
    have hadj_iff : ∀ x y : Fin n, G.Adj (e.symm x) (e.symm y) ↔
        (cycleGraph n).Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := fun x y ↦
      ⟨hchord x y, fun h ↦ h.elim (hcyc x y)
        (fun h' ↦ h'.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hadj) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hadj.symm))⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hdeg_eq : ∀ x : Fin (m + 3), G.degree (e.symm x) =
        ((cycleGraph (m + 3)).neighborFinset x ∪
          (if x = u then {v} else if x = v then {u} else ∅)).card := fun x ↦ by
      rw [← card_neighborFinset_eq_degree,
        ← Finset.card_map e.toEmbedding (s := G.neighborFinset (e.symm x))]; congr 1; ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_neighborFinset, Finset.mem_union]
      refine ⟨fun ⟨w, hxw, hw⟩ ↦ ?_,
        fun h ↦ ⟨e.symm y, (hadj_iff x y).mpr ?_, e.apply_symm_apply y⟩⟩
      · subst hw; rcases (hadj_iff x (e w)).mp (by simpa using hxw) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl h, Or.inr (by simp), Or.inr (by simp [huv.symm])]
      · refine h.imp id fun h' ↦ ?_; split_ifs at h' with hxu hxv
        exacts [Or.inl ⟨hxu, Finset.mem_singleton.mp h'⟩, Or.inr ⟨hxv, Finset.mem_singleton.mp h'⟩,
          (Finset.notMem_empty y h').elim]
    refine ⟨u, v, huv, hncyc, hadj, hadj_iff, ?_, ?_, fun x hxu hxv ↦ ?_⟩
    · rw [hdeg_eq u, ite_eq_left rfl, Finset.union_comm, Finset.singleton_union,
        Finset.card_insert_of_notMem (by simp [mem_neighborFinset, hncyc]),
        card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
    · rw [hdeg_eq v, ite_eq_right huv.symm, ite_eq_left rfl, Finset.union_comm,
        Finset.singleton_union, Finset.card_insert_of_notMem
          (by simp [mem_neighborFinset, adj_comm, hncyc]),
        card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
    · rw [hdeg_eq x, ite_eq_right hxu, ite_eq_right hxv, Finset.union_empty,
        card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
  · left; refine ⟨⟨e, fun {a b} ↦ ⟨fun h ↦ by simpa using hcyc (e a) (e b) h, fun hab ↦ ?_⟩⟩⟩
    have hab' : G.Adj (e.symm (e a)) (e.symm (e b)) := by simpa using hab
    rcases hchord (e a) (e b) hab' with hc | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hc
    · by_contra hnc; exact hch ⟨fun h ↦ by simp [ha, hb, h] at hab', ha ▸ hb ▸ hnc, ha ▸ hb ▸ hab'⟩
    · by_contra hnc; exact hch ⟨fun h ↦ by simp [ha, hb, h] at hab',
        fun h ↦ hnc (hb ▸ ha ▸ h.symm), (hb ▸ ha ▸ hab').symm⟩

/-- Positive witness: `cycleGraph 4` is a good cycle. -/
theorem isGoodCycle_cycleGraph_four : (cycleGraph 4).IsGoodCycle :=
  ⟨4, le_rfl, ⟨2, rfl⟩, Equiv.refl _, fun _ _ h ↦ h, 0, 0, fun _ _ h ↦ Or.inl h⟩

/-- Positive witness: `diamondGraph` (`cycleGraph 4` plus one chord) is a good cycle. -/
theorem isGoodCycle_diamondGraph : diamondGraph.IsGoodCycle := by
  refine ⟨4, le_rfl, ⟨2, rfl⟩, Equiv.swap 2 3, ?_, 1, 3, ?_⟩ <;>
    (intro x y h; fin_cases x <;> fin_cases y <;> revert h <;> decide)

/-- Negative witness: `cycleGraph 3` is not a good cycle. -/
theorem not_isGoodCycle_cycleGraph_three : ¬ (cycleGraph 3).IsGoodCycle := fun h ↦ by
  have := h.four_le_card; simp at this

/-- Negative witness: `⊤ : SimpleGraph (Fin 4)` is not a good cycle. -/
theorem not_isGoodCycle_top_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsGoodCycle := fun h ↦
  h.not_isGallaiTree isGallaiTree_top

end GoodCycle

/-! ### 2. Block-Cut Endblock API -/

section EndblockAPI

variable {V : Type*}

/-- Graph isomorphism between an iterated induced subgraph `(G.induce U).induce S` and the
single induced subgraph `G.induce (Subtype.val '' S)`. -/
def isoInduceImage (G : SimpleGraph V) (U : Set V) (S : Set U) :
    (G.induce U).induce S ≃g G.induce (Subtype.val '' S) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨⟨y.val, by obtain ⟨u, _, hu⟩ := y.property; exact hu ▸ u.property⟩,
    by obtain ⟨u, huS, hu⟩ := y.property; exact (Subtype.ext hu : u = ⟨y.val, _⟩) ▸ huS⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `SimpleGraph.isoInduceImage` on underlying vertices. -/
@[simp, grind =]
theorem coe_isoInduceImage_apply (G : SimpleGraph V) (U : Set V) (S : Set U) (x : S) :
    (isoInduceImage G U S x : V) = x.val.val := rfl

/-- Inverse evaluation of `SimpleGraph.isoInduceImage` on underlying vertices. -/
@[simp, grind =]
theorem coe_isoInduceImage_symm_apply (G : SimpleGraph V) (U : Set V) (S : Set U)
    (y : Subtype.val '' S) : (((isoInduceImage G U S).symm y : U) : V) = y.val := rfl

/-- If `x` belongs to a block `B` of `G` and is not a cut vertex of `G`, then every neighbor `y`
of `x` in `G` also belongs to `B`. -/
theorem forall_adj_mem_isBlock_of_not_isCutVertex {G : SimpleGraph V} {B : Set V} {x y : V}
    (hB : G.IsBlock B) (hxB : x ∈ B) (hcut : ¬ G.IsCutVertex x) (hadj : G.Adj x y) : y ∈ B := by
  classical
  by_cases hyB : y ∈ B; · exact hyB
  by_cases hnt : ∃ z ∈ B, z ≠ x
  · obtain ⟨z, hzB, hzx⟩ := hnt
    have hreach : G.Reachable y z := hadj.symm.reachable.trans
      ((hB.connected.preconnected ⟨x, hxB⟩ ⟨z, hzB⟩).map (Embedding.induce B).toHom)
    obtain ⟨p, hp⟩ := hreach.exists_walk_notMem_support_of_not_isCutVertex hcut hadj.ne' hzx
    let q : G.Walk x z := Walk.cons hadj p.bypass
    have hq_path : q.IsPath := p.bypass_isPath.cons fun h ↦ hp (p.support_bypass_subset_support h)
    have hconn : (G.induce (B ∪ {w | w ∈ q.support})).Connected :=
      induce_union_connected hB.connected.preconnected q.connected_induce_support.preconnected
        ⟨x, hxB, q.start_mem_support⟩
    exact hB.eq_of_subset hconn
      (hq_path.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex hxB hzB)
      Set.subset_union_left ▸ Or.inr (by simp [q])
  · push Not at hnt
    exact ((G.isBlock_singleton_iff_isIsolated x).mp
      (Set.eq_singleton_iff_unique_mem.mpr ⟨hxB, hnt⟩ ▸ hB) y hadj).elim

/-- Every finite connected simple graph with at least one cut vertex has at least two distinct
endblocks (blocks each containing a unique cut vertex of `G`). -/
theorem exists_two_endblocks_of_exists_isCutVertex [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcut : ∃ v, G.IsCutVertex v) :
    ∃ B₁ B₂ : Set V, B₁ ≠ B₂ ∧ G.IsBlock B₁ ∧ G.IsBlock B₂ ∧
      (∃! v, v ∈ B₁ ∧ G.IsCutVertex v) ∧ (∃! v, v ∈ B₂ ∧ G.IsCutVertex v) := by
  obtain ⟨v, hv⟩ := hcut
  obtain ⟨B₁, B₂, hne, hL₁, hL₂⟩ :=
    PaperLib.SimpleGraph.exists_two_isLeafBlock_of_isCutVertex hconn hv
  obtain ⟨c₁, hc₁, hu₁⟩ := hL₁.existsUnique_cutVertex
  obtain ⟨c₂, hc₂, hu₂⟩ := hL₂.existsUnique_cutVertex
  exact ⟨B₁, B₂, hne, hL₁.isBlock, hL₂.isBlock,
    ⟨c₁, hc₁.symm, fun w hw ↦ hu₁ w hw.symm⟩, ⟨c₂, hc₂.symm, fun w hw ↦ hu₂ w hw.symm⟩⟩

private lemma reachable_endblock_compl_of_walk {G : SimpleGraph V} {B : Set V} {c : V}
    (hB : G.IsBlock B) (hc : c ∈ B) (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c) :
    ∀ {y : V} (hy : y ∉ B), G.Walk y c →
      (G.induce ((B \ {c})ᶜ : Set V)).Reachable ⟨y, fun h ↦ hy h.1⟩ ⟨c, fun h ↦ h.2 rfl⟩
  | _, hy, .nil => (hy hc).elim
  | _, hy, .cons (v := v) hadj q => by
    by_cases hvB : v ∈ B
    · by_cases hvc : v = c
      · exact Adj.reachable (show (G.induce ((B \ {c})ᶜ : Set V)).Adj
          ⟨_, fun h ↦ hy h.1⟩ ⟨c, fun h ↦ h.2 rfl⟩ from hvc ▸ hadj)
      · exact (hy (forall_adj_mem_isBlock_of_not_isCutVertex hB hvB
          (fun hcut ↦ hvc (huniq v hvB hcut)) hadj.symm)).elim
    · exact (Adj.reachable (show (G.induce ((B \ {c})ᶜ : Set V)).Adj
        ⟨_, fun h ↦ hy h.1⟩ ⟨v, fun h ↦ hvB h.1⟩ from hadj)).trans
        (reachable_endblock_compl_of_walk hB hc huniq hvB q)

/-- Deleting the non-cut vertices of an endblock `B` (having at most one cut vertex `c ∈ B`)
from a connected graph leaves a connected induced subgraph. -/
theorem connected_induce_compl_endblock_noncut {G : SimpleGraph V} (hconn : G.Connected)
    {B : Set V} {c : V} (hB : G.IsBlock B) (hc : c ∈ B)
    (huniq : ∀ v ∈ B, G.IsCutVertex v → v = c) :
    (G.induce ((B \ {c})ᶜ : Set V)).Connected := by
  classical
  let S : Set V := (B \ {c})ᶜ; have hcS : c ∈ S := fun h ↦ h.2 rfl
  have : Nonempty S := ⟨⟨c, hcS⟩⟩; refine Connected.mk fun a b ↦ ?_
  have hto_c : ∀ x : S, (G.induce S).Reachable x ⟨c, hcS⟩ := fun x ↦
    if hxc : x.val = c then (Subtype.ext hxc : x = ⟨c, hcS⟩).symm ▸ Reachable.refl _
    else let ⟨p⟩ := hconn x.val c
      reachable_endblock_compl_of_walk hB hc huniq (fun hxB ↦ x.property ⟨hxB, hxc⟩) p
  exact (hto_c a).trans (hto_c b).symm

end EndblockAPI

/-! ### 3. Rubin's Block Lemma -/

section RubinBlockLemma

variable {V W : Type*}

private lemma cycleArc_props {G : SimpleGraph V} {N : ℕ} [NeZero N] (hN : 2 ≤ N) (γ : Fin N → V)
    (hγ_inj : Function.Injective γ)
    (hγ_adj : ∀ i j : Fin N, G.Adj (γ i) (γ j) ↔ (cycleGraph N).Adj i j)
    (i₀ : Fin N) {k : ℕ} (hkN : k < N) :
    let q : Fin (k + 1) → V := fun t ↦ γ (i₀ + ⟨t.val, by omega⟩)
    Function.Injective q ∧ (∀ t : Fin k, G.Adj (q t.castSucc) (q t.succ)) ∧
      (∀ t₁ t₂ : Fin (k + 1), t₁.val < t₂.val → G.Adj (q t₁) (q t₂) →
        t₂.val = t₁.val + 1 ∨ (t₁.val = 0 ∧ t₂.val = k ∧ k + 1 = N)) := by
  intro q; refine ⟨fun a b hab ↦ Fin.ext (Fin.mk.inj_iff.mp (add_left_cancel (hγ_inj hab))),
    fun t ↦ ?_, fun t₁ t₂ ht₁₂ hadj ↦ ?_⟩
  · have h1 : (⟨t.succ.val, by omega⟩ : Fin N) = ⟨t.castSucc.val, by omega⟩ + 1 :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N),
        Nat.mod_eq_of_lt (by omega : t.val + 1 < N)])
    refine (hγ_adj _ _).mpr ?_; rw [h1, ← add_assoc, cycleGraph_adj_iff_two_le hN]; right; simp
  · have hcyc := (cycleGraph_adj_iff_two_le hN _ _).mp ((hγ_adj _ _).mp hadj)
    let u : Fin N := ⟨t₁.val, by omega⟩; let v : Fin N := ⟨t₂.val, by omega⟩
    have hcyc' : (i₀ + u) - (i₀ + v) = 1 ∨ (i₀ + v) - (i₀ + u) = 1 := hcyc
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at hcyc'
    rcases hcyc' with h | h <;> have hv := congrArg Fin.val h
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (show u.val < v.val from ht₁₂)), Fin.val_one' N,
        Nat.mod_eq_of_lt (by omega)] at hv; right; dsimp [u, v] at hv; omega
    · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (show u.val ≤ v.val from le_of_lt ht₁₂)),
        Fin.val_one' N, Nat.mod_eq_of_lt (by omega)] at hv; left; dsimp [u, v] at hv; omega

private lemma exists_isGoodCycle_two_paths {G : SimpleGraph V} {k ℓ : ℕ} (hk1 : 1 ≤ k)
    (hℓ2 : 2 ≤ ℓ) (h4 : 4 ≤ k + ℓ) (heven : Even (k + ℓ)) (a : Fin (k + 1) → V)
    (q : Fin (ℓ + 1) → V) (ha_inj : Function.Injective a) (hq_inj : Function.Injective q)
    (h0 : a 0 = q 0) (hk : a (Fin.last k) = q (Fin.last ℓ))
    (hdisj : ∀ (i : Fin (k + 1)) (j : Fin (ℓ + 1)), 0 < j.val → j.val < ℓ → a i ≠ q j)
    (ha_step : ∀ i : Fin k, G.Adj (a i.castSucc) (a i.succ))
    (hq_step : ∀ j : Fin ℓ, G.Adj (q j.castSucc) (q j.succ)) (u v : Fin (k + ℓ))
    (ha_adj : ∀ i₁ i₂ : Fin (k + 1), i₁.val < i₂.val → G.Adj (a i₁) (a i₂) →
      i₂.val = i₁.val + 1 ∨ (⟨i₁.val, by omega⟩ = u ∧ ⟨i₂.val, by omega⟩ = v))
    (hq_adj : ∀ j₁ j₂ : Fin (ℓ + 1), j₁.val < j₂.val → G.Adj (q j₁) (q j₂) →
      j₂.val = j₁.val + 1 ∨ (j₁.val = 0 ∧ j₂.val = ℓ))
    (hcross : ∀ (i : Fin (k + 1)) (j : Fin (ℓ + 1)), (hj0 : 0 < j.val) → j.val < ℓ →
      G.Adj (a i) (q j) → (i.val = 0 ∧ j.val = 1) ∨ (i.val = k ∧ j.val = ℓ - 1) ∨
        (⟨i.val, by omega⟩ = u ∧ ⟨k + ℓ - j.val, by omega⟩ = v)) :
    ∃ S : Set V, (G.induce S).IsGoodCycle := by
  have : NeZero (k + ℓ) := ⟨by omega⟩; have : NeZero ℓ := ⟨by omega⟩
  let f : Fin (k + ℓ) → V := fun t ↦
    if ht : t.val ≤ k then a ⟨t.val, by omega⟩ else q ⟨k + ℓ - t.val, by omega⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    by_cases hx : x.val ≤ k <;> by_cases hy : y.val ≤ k <;>
      simp only [f, hx, hy, ↓reduceDIte] at hxy
    exacts [Fin.ext (by have := Fin.ext_iff.mp (ha_inj hxy); dsimp at this; omega),
      (hdisj _ _ (by dsimp; omega) (by dsimp; omega) hxy).elim,
      (hdisj _ _ (by dsimp; omega) (by dsimp; omega) hxy.symm).elim,
      Fin.ext (by have := Fin.ext_iff.mp (hq_inj hxy); dsimp at this; omega)]
  have hstep : ∀ i : Fin (k + ℓ), G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hilast : i.val + 1 = k + ℓ
    · have hi1 : i + 1 = 0 := Fin.ext (by
        rw [Fin.val_add, Fin.val_one' (k + ℓ), Nat.mod_eq_of_lt (by omega : 1 < k + ℓ), hilast,
          Nat.mod_self, Fin.val_zero])
      rw [hi1, show f i = q ⟨1, by omega⟩ from by
          simp only [f, show ¬ (i.val ≤ k) by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega,
        show f 0 = q 0 from by simp only [f, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact h0]
      exact (hq_step (0 : Fin ℓ)).symm
    · have hi1 : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one' (k + ℓ), Nat.mod_eq_of_lt (by omega : 1 < k + ℓ),
          Nat.mod_eq_of_lt (by omega : i.val + 1 < k + ℓ)]
      by_cases hi : i.val < k
      · rw [show f i = a ⟨i.val, by omega⟩ from dite_eq_left (le_of_lt hi),
          show f (i + 1) = a ⟨i.val + 1, by omega⟩ from by
            simp only [f, hi1, show i.val + 1 ≤ k by omega, ↓reduceDIte]]; exact ha_step ⟨i.val, hi⟩
      · by_cases hik : i.val = k
        · rw [show f i = q (Fin.last ℓ) by rw [← hk]; simp only [f, hik, le_rfl, ↓reduceDIte]; rfl,
            ← (Fin.ext (by dsimp; omega) : (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ = Fin.last ℓ),
            show f (i + 1) = q (⟨ℓ - 1, by omega⟩ : Fin ℓ).castSucc by
              simp only [f, hi1, hik, show ¬ (k + 1 ≤ k) by omega, ↓reduceDIte]
              congr 1; ext; dsimp; omega]
          exact (hq_step ⟨ℓ - 1, by omega⟩).symm
        · let j₀ : Fin ℓ := ⟨k + ℓ - (i.val + 1), by omega⟩
          have h1 : f i = q j₀.succ := by
            simp only [f, show ¬ (i.val ≤ k) by omega, ↓reduceDIte]; congr 1; ext; dsimp [j₀]; omega
          have h2 : f (i + 1) = q j₀.castSucc := by
            simp only [f, hi1, show ¬ (i.val + 1 ≤ k) by omega, ↓reduceDIte]; rfl
          rw [h1, h2]; exact (hq_step j₀).symm
  have hord : ∀ x y : Fin (k + ℓ), x.val < y.val → G.Adj (f x) (f y) →
      (cycleGraph (k + ℓ)).Adj x y ∨ (x = u ∧ y = v) := fun x y hxy hadj ↦ by
    by_cases hx : x.val ≤ k <;> by_cases hy : y.val ≤ k
    · simp only [f, hx, hy, ↓reduceDIte] at hadj
      rcases ha_adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ hxy hadj with hst | ⟨hu, hv⟩
      · exact Or.inl <| cycleGraph_adj_of_succ_val (by omega) (Or.inl (by dsimp at hst; omega))
      · exact Or.inr ⟨by simpa [Fin.ext_iff] using hu, by simpa [Fin.ext_iff] using hv⟩
    · simp only [f, hx, hy, ↓reduceDIte] at hadj
      rcases hcross ⟨x.val, by omega⟩ ⟨k + ℓ - y.val, by omega⟩ (by dsimp; omega)
        (by dsimp; omega) hadj with ⟨hx0, hy1⟩ | ⟨hxk, hyℓ⟩ | ⟨hu, hv⟩
      · exact Or.inl <| cycleGraph_adj_of_succ_val (by omega) (Or.inr ⟨hx0, by dsimp at hy1; omega⟩)
      · exact Or.inl <| cycleGraph_adj_of_succ_val (by omega) (Or.inl (by dsimp at hxk hyℓ; omega))
      · exact Or.inr ⟨by simpa [Fin.ext_iff] using hu,
          Fin.ext (by have := congrArg Fin.val hv; dsimp at this; omega)⟩
    · omega
    · simp only [f, hx, hy, ↓reduceDIte] at hadj
      rcases hq_adj ⟨k + ℓ - y.val, by omega⟩ ⟨k + ℓ - x.val, by omega⟩ (by dsimp; omega)
        hadj.symm with hst | ⟨h1, h2⟩
      · exact Or.inl <| cycleGraph_adj_of_succ_val (by omega) (Or.inl (by dsimp at hst; omega))
      · dsimp at h1 h2; omega
  refine ⟨Set.range f, k + ℓ, h4, heven, (Equiv.ofInjective f hf_inj).symm,
    fun i j hij ↦ ?_, u, v, fun x y hxy ↦ ?_⟩
  · simp only [Equiv.symm_symm, Equiv.ofInjective_apply]
    rcases (cycleGraph_adj_iff_two_le (by omega) i j).mp hij with h | h
    exacts [sub_eq_iff_eq_add'.mp h ▸ (hstep j).symm, sub_eq_iff_eq_add'.mp h ▸ hstep i]
  · have hxy' : G.Adj (f x) (f y) := by simpa using hxy
    rcases lt_trichotomy x.val y.val with hlt | heq | hgt
    exacts [(hord x y hlt hxy').imp id Or.inl, absurd (Fin.ext heq ▸ hxy') (G.loopless.irrefl _),
      (hord y x hgt hxy'.symm).imp (·.symm) fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩]

private def apexMap (w : V) {k : ℕ} (q : Fin (k + 1) → V) (t : Fin (k + 2)) : V :=
  if ht : t.val = 0 then w else q ⟨t.val - 1, by omega⟩

private lemma apexMap_inj_and_cyc {G : SimpleGraph V} {k : ℕ} (hk1 : 1 ≤ k) (w : V)
    (q : Fin (k + 1) → V) (hq_inj : Function.Injective q) (hw_not : w ∉ Set.range q)
    (hq_step : ∀ i : Fin k, G.Adj (q i.castSucc) (q i.succ))
    (hw0 : G.Adj w (q 0)) (hwk : G.Adj w (q (Fin.last k))) :
    Function.Injective (apexMap w q) ∧ ∀ i j : Fin (k + 2),
      (cycleGraph (k + 2)).Adj i j → G.Adj (apexMap w q i) (apexMap w q j) := by
  have : NeZero (k + 2) := ⟨by omega⟩; refine ⟨fun x y hxy ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;>
      simp only [apexMap, hx, hy, ↓reduceDIte] at hxy
    exacts [Fin.ext (hx.trans hy.symm), (hw_not ⟨_, hxy.symm⟩).elim, (hw_not ⟨_, hxy⟩).elim,
      Fin.ext (by have := congrArg Fin.val (hq_inj hxy); dsimp at this; omega)]
  · have hord : ∀ a b : Fin (k + 2), a.val < b.val → (cycleGraph (k + 2)).Adj a b →
        G.Adj (apexMap w q a) (apexMap w q b) := fun a b hab hc ↦ by
      rcases cycleGraph_adj_val_lt (by omega) hab hc with hst | ⟨ha0, hbk⟩
      · by_cases ha0 : a.val = 0
        · simp only [apexMap, ha0, ↓reduceDIte, show b.val ≠ 0 by omega]
          exact (congrArg q (Fin.ext (by dsimp; omega)) : q ⟨b.val - 1, _⟩ = q 0) ▸ hw0
        · simp only [apexMap, ha0, show b.val ≠ 0 by omega, ↓reduceDIte]
          let ia : Fin k := ⟨a.val - 1, by omega⟩
          exact (Fin.ext (by dsimp [ia]; omega) : (⟨b.val - 1, _⟩ : Fin (k + 1)) = ia.succ) ▸
            hq_step ia
      · simp only [apexMap, ha0, ↓reduceDIte, show b.val ≠ 0 by omega]
        exact (congrArg q (Fin.ext (by dsimp; omega)) : q ⟨b.val - 1, _⟩ = q (Fin.last k)) ▸ hwk
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    exacts [hord i j hlt hij, absurd (Fin.ext heq ▸ hij) ((cycleGraph (k + 2)).loopless.irrefl _),
      (hord j i hgt hij.symm).symm]

private lemma exists_isGoodCycle_apex {G : SimpleGraph V} {k : ℕ} (hk2 : 2 ≤ k) (hkeven : Even k)
    (w : V) (q : Fin (k + 1) → V) (hq_inj : Function.Injective q) (hw_not : w ∉ Set.range q)
    (hq_step : ∀ i : Fin k, G.Adj (q i.castSucc) (q i.succ))
    (hq_adj : ∀ i j : Fin (k + 1), i.val < j.val → G.Adj (q i) (q j) →
      j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = k))
    (hw0 : G.Adj w (q 0)) (hwk : G.Adj w (q (Fin.last k))) (u v : Fin (k + 2))
    (hchord : (G.Adj (q 0) (q (Fin.last k)) → u.val = 1 ∧ v.val = k + 1) ∧
      ∀ j : Fin (k + 1), 0 < j.val → j.val < k → G.Adj w (q j) → u.val = 0 ∧ v.val = j.val + 1) :
    ∃ S : Set V, (G.induce S).IsGoodCycle := by
  have : NeZero (k + 2) := ⟨by omega⟩
  obtain ⟨hinj, hcyc⟩ := apexMap_inj_and_cyc (by omega) w q hq_inj hw_not hq_step hw0 hwk
  have hord : ∀ x y : Fin (k + 2), x.val < y.val → G.Adj (apexMap w q x) (apexMap w q y) →
      (cycleGraph (k + 2)).Adj x y ∨ (x = u ∧ y = v) := fun x y hxy hadj ↦ by
    by_cases hx0 : x.val = 0
    · simp only [apexMap, hx0, show y.val ≠ 0 by omega, ↓reduceDIte] at hadj
      by_cases hy1 : y.val = 1
      · exact Or.inl <| cycleGraph_adj_of_succ_val (by omega) (Or.inl (by omega))
      · by_cases hyk : y.val = k + 1
        · exact Or.inl <| cycleGraph_adj_of_succ_val (by omega) (Or.inr ⟨hx0, by omega⟩)
        · obtain ⟨hu, hv⟩ := hchord.2 ⟨y.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hadj
          exact Or.inr ⟨Fin.ext (hx0.trans hu.symm), Fin.ext (by dsimp at hv; omega)⟩
    · simp only [apexMap, hx0, show y.val ≠ 0 by omega, ↓reduceDIte] at hadj
      rcases hq_adj ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ (by dsimp; omega) hadj
        with hst | ⟨h1, h2⟩
      · exact Or.inl <| cycleGraph_adj_of_succ_val (by omega) (Or.inl (by dsimp at hst; omega))
      · dsimp at h1 h2
        have hx' : (⟨x.val - 1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext h1
        have hy' : (⟨y.val - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext h2
        rw [hx', hy'] at hadj; obtain ⟨hu, hv⟩ := hchord.1 hadj
        exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  refine ⟨Set.range (apexMap w q), k + 2, by omega, hkeven.add (by decide),
    (Equiv.ofInjective _ hinj).symm, fun i j hij ↦ by simpa using hcyc i j hij, u, v,
    fun x y hxy ↦ ?_⟩
  have hxy' : G.Adj (apexMap w q x) (apexMap w q y) := by simpa using hxy
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  exacts [(hord x y hlt hxy').imp id Or.inl, absurd (Fin.ext heq ▸ hxy') (G.loopless.irrefl _),
    (hord y x hgt hxy'.symm).imp (·.symm) fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩]

private lemma induced_of_length_eq_dist {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) (hp : p.length = H.dist u v) :
    p.IsPath ∧ ∀ i j : ℕ, i < j → j ≤ p.length → H.Adj (p.getVert i) (p.getVert j) → j = i + 1 :=
  ⟨p.isPath_of_length_eq_dist hp, fun i j hij hj hadj ↦ by
    by_contra hne; have hq := dist_le ((p.take i).append (Walk.cons hadj (p.drop j)))
    rw [Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length,
      min_eq_left (by omega)] at hq; omega⟩

private lemma walk_getVert_inj_of_isPath {H : SimpleGraph W} {u v : W} {p : H.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hij : p.getVert i = p.getVert j) : i = j := by
  have h := Walk.isPath_iff_injective_get_support p |>.mp hp
  exact congrArg Fin.val (@h ⟨i, by rw [Walk.length_support]; omega⟩
    ⟨j, by rw [Walk.length_support]; omega⟩ (by simpa [Walk.support_getElem_eq_getVert] using hij))

private lemma exists_isGoodCycle_odd_cycle_apex {G : SimpleGraph V} {N : ℕ} (hN5 : 5 ≤ N)
    (hNodd : Odd N) (γ : Fin N → V) (hγ_inj : Function.Injective γ)
    (hγ_adj : ∀ i j : Fin N, G.Adj (γ i) (γ j) ↔ (cycleGraph N).Adj i j) (w : V)
    (hw_not : w ∉ Set.range γ) {ix iy : Fin N} (hixy : ix ≠ iy)
    (hwx : G.Adj w (γ ix)) (hwy : G.Adj w (γ iy)) : ∃ S : Set V, (G.induce S).IsGoodCycle := by
  classical
  have : NeZero N := ⟨by omega⟩; let I_set : Finset (Fin N) := Finset.univ.filter (G.Adj w <| γ ·)
  have hix_mem : ix ∈ I_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩
  have hiy_mem : iy ∈ I_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩
  have hI_nontriv : ∀ i ∈ I_set, ∃ k, ∃ hk : k < N, 1 ≤ k ∧ i + ⟨k, hk⟩ ∈ I_set := fun i _ ↦
    let ⟨j, hj, hji⟩ : ∃ j ∈ I_set, j ≠ i :=
      if hij : i = ix then ⟨iy, hiy_mem, fun h ↦ hixy (hij ▸ h.symm)⟩
      else ⟨ix, hix_mem, Ne.symm hij⟩
    ⟨(j - i).val, (j - i).isLt,
      Nat.pos_of_ne_zero fun h0 ↦ hji (sub_eq_zero.mp (Fin.ext h0)), by simpa using hj⟩
  let gap (i : Fin N) : ℕ := if hi : i ∈ I_set then Nat.find (hI_nontriv i hi) else 0
  have hgap_lt : ∀ i ∈ I_set, gap i < N := fun i hi ↦ by
    simpa [gap, hi] using (Nat.find_spec (hI_nontriv i hi)).1
  have hgap_spec : ∀ i (hi : i ∈ I_set), 1 ≤ gap i ∧ i + ⟨gap i, hgap_lt i hi⟩ ∈ I_set ∧
      ∀ t : ℕ, 0 < t → (ht : t < gap i) → i + ⟨t, lt_trans ht (hgap_lt i hi)⟩ ∉ I_set :=
    fun i hi ↦ by
      obtain ⟨hlt, h1, hmem⟩ := Nat.find_spec (hI_nontriv i hi)
      exact ⟨by simp [gap, hi], by convert hmem using 2; simp [gap, hi], fun t ht0 ht hm ↦
        Nat.find_min (hI_nontriv i hi) (by simpa [gap, hi] using ht)
          ⟨lt_trans ht (hgap_lt i hi), ht0, hm⟩⟩
  by_cases heven_gap : ∃ i ∈ I_set, Even (gap i)
  · obtain ⟨i₀, hi₀, hkeven⟩ := heven_gap; have hkN := hgap_lt i₀ hi₀
    obtain ⟨hk1, hnext, hmin_gap⟩ := hgap_spec i₀ hi₀; set k := gap i₀
    obtain ⟨hq_inj, hq_step, hq_adj⟩ := cycleArc_props (by omega) γ hγ_inj hγ_adj i₀ hkN
    let q := fun t : Fin (k + 1) ↦ γ (i₀ + ⟨t.val, by omega⟩)
    exact exists_isGoodCycle_apex (by rcases hkeven with ⟨r, hr⟩; omega) hkeven w q hq_inj
      (by rintro ⟨t, ht⟩; exact hw_not ⟨_, ht⟩) hq_step
      (fun t₁ t₂ h12 hadj ↦ (hq_adj t₁ t₂ h12 hadj).imp id fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
      (by simpa [q] using (Finset.mem_filter.mp hi₀).2)
      (by simpa [q] using (Finset.mem_filter.mp hnext).2) ⟨1, by omega⟩ ⟨k + 1, by omega⟩
      ⟨fun _ ↦ ⟨rfl, rfl⟩, fun t ht0 htk hadj ↦
        (hmin_gap t.val ht0 htk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)).elim⟩
  · push Not at heven_gap; obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image I_set gap ⟨ix, hix_mem⟩
    have hgN := hgap_lt i₀ hi₀; obtain ⟨hg1, hi₁_mem, _⟩ := hgap_spec i₀ hi₀
    set g_max := gap i₀; have hg_odd : Odd g_max := heven_gap i₀ hi₀
    let i₁ := i₀ + ⟨g_max, hgN⟩; have hL₁N := hgap_lt i₁ hi₁_mem
    obtain ⟨hL₁1, hi₂_mem, hL₁_min⟩ := hgap_spec i₁ hi₁_mem
    set L₁ := gap i₁; have hL₁_odd : Odd L₁ := heven_gap i₁ hi₁_mem
    let i₂ := i₁ + ⟨L₁, hL₁N⟩; have hL₂N := hgap_lt i₂ hi₂_mem
    obtain ⟨hL₂1, hi₃_mem, hL₂_min⟩ := hgap_spec i₂ hi₂_mem
    set L₂ := gap i₂; have hL₂_odd : Odd L₂ := heven_gap i₂ hi₂_mem
    have hi₀_from_i₁ : i₁ + ⟨N - g_max, by omega⟩ = i₀ := Fin.ext (by
      simp only [i₁, Fin.val_add, Nat.mod_add_mod]; rw [add_assoc,
        show g_max + (N - g_max) = N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt])
    have hL₁_lt : L₁ < N - g_max := lt_of_le_of_ne
      (by by_contra hgt; exact hL₁_min (N - g_max) (by omega) (by omega) (hi₀_from_i₁ ▸ hi₀))
      fun heq ↦ Nat.not_even_iff_odd.mpr hNodd
        (show N = g_max + L₁ by omega ▸ hg_odd.add_odd hL₁_odd)
    have hi₀_from_i₂ : i₂ + ⟨N - g_max - L₁, by omega⟩ = i₀ := Fin.ext (by
      simp only [i₂, i₁, Fin.val_add, Nat.mod_add_mod]; rw [add_assoc, add_assoc,
        show g_max + (L₁ + (N - g_max - L₁)) = N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i₀.isLt])
    have hL₂_le : L₂ ≤ N - g_max - L₁ := by
      by_contra hgt; exact hL₂_min (N - g_max - L₁) (by omega) (by omega) (hi₀_from_i₂ ▸ hi₀)
    have hk_bound : L₁ + L₂ ≤ N - 3 := by
      rcases eq_or_lt_of_le hL₂_le with heq | hlt
      · have h1 := hmax i₁ hi₁_mem; have h2 := hmax i₂ hi₂_mem; rcases hg_odd with ⟨r, hr⟩; omega
      · rcases hNodd with ⟨a, ha⟩; rcases hg_odd with ⟨b, hb⟩
        rcases hL₁_odd with ⟨c, hc⟩; rcases hL₂_odd with ⟨d, hd⟩
        rcases (⟨a - b - c - d - 1, by omega⟩ : Even (N - g_max - (L₁ + L₂))) with ⟨r, hr⟩; omega
    set k := L₁ + L₂; obtain ⟨hq_inj, hq_step, hq_adj⟩ :=
      cycleArc_props (by omega) γ hγ_inj hγ_adj i₁ (by omega : k < N)
    let q := fun t : Fin (k + 1) ↦ γ (i₁ + ⟨t.val, by omega⟩)
    have hqk : q (Fin.last k) = γ (i₂ + ⟨L₂, hL₂N⟩) := by
      change γ (i₁ + ⟨k, by omega⟩) = γ (i₂ + ⟨L₂, hL₂N⟩)
      congr 1; ext; simp only [i₂, k, Fin.val_add, Nat.mod_add_mod]; congr 1; omega
    refine exists_isGoodCycle_apex (by omega) (hL₁_odd.add_odd hL₂_odd) w q hq_inj
      (by rintro ⟨t, ht⟩; exact hw_not ⟨_, ht⟩) hq_step
      (fun t₁ t₂ h12 hadj ↦ (hq_adj t₁ t₂ h12 hadj).imp id fun ⟨_, _, hkN⟩ ↦ by omega)
      (by simpa [q] using (Finset.mem_filter.mp hi₁_mem).2)
      (by rw [hqk]; exact (Finset.mem_filter.mp hi₃_mem).2)
      ⟨0, by omega⟩ ⟨L₁ + 1, by omega⟩ ⟨fun hadj ↦ ?_, fun t ht0 htk hadj ↦ ?_⟩
    · rcases hq_adj 0 (Fin.last k) (by simp only [Fin.val_zero, Fin.val_last]; omega) hadj
        with hst | ⟨_, _, hkN⟩ <;> (simp only [Fin.val_zero, Fin.val_last] at *; omega)
    · by_cases htL₁ : t.val = L₁
      · exact ⟨rfl, by dsimp; omega⟩
      · exfalso; by_cases hlt : t.val < L₁
        · exact hL₁_min t.val ht0 hlt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
        · have h1 : i₁ + ⟨t.val, by omega⟩ = i₂ + ⟨t.val - L₁, by omega⟩ :=
            Fin.ext (by simp only [i₂, Fin.val_add, Nat.mod_add_mod]; congr 1; omega)
          exact hL₂_min (t.val - L₁) (by omega) (by omega)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [q, h1] using hadj⟩)

private lemma exists_isGoodCycle_odd_cycle_ear {G : SimpleGraph V} {N : ℕ} (hN5 : 5 ≤ N)
    (hNodd : Odd N) (γ : Fin N → V) (hγ_inj : Function.Injective γ)
    (hγ_adj : ∀ i j : Fin N, G.Adj (γ i) (γ j) ↔ (cycleGraph N).Adj i j)
    {ix iy : Fin N} (hixy : ix ≠ iy) {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (Q : G.Walk (γ ix) (γ iy))
    (hQlen : Q.length = ℓ) (hQout : ∀ i, 0 < i → i < ℓ → Q.getVert i ∉ Set.range γ)
    (hQ_inj : ∀ i j, i ≤ ℓ → j ≤ ℓ → Q.getVert i = Q.getVert j → i = j)
    (hQ_adj : ∀ i j, i < j → j ≤ ℓ → G.Adj (Q.getVert i) (Q.getVert j) →
      j = i + 1 ∨ (i = 0 ∧ j = ℓ))
    (hcross : ∀ (i : ℕ) (z : V), 0 < i → i < ℓ → z ∈ Set.range γ → G.Adj z (Q.getVert i) →
      (z = γ ix ∧ i = 1) ∨ (z = γ iy ∧ i = ℓ - 1)) : ∃ S : Set V, (G.induce S).IsGoodCycle := by
  have : NeZero N := ⟨by omega⟩; let k₁ := (iy - ix).val; let k₂ := (ix - iy).val
  have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero fun h ↦ hixy (sub_eq_zero.mp (Fin.ext h)).symm
  have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero fun h ↦ hixy (sub_eq_zero.mp (Fin.ext h))
  have hk₁_lt : k₁ < N := (iy - ix).isLt; have hk₂_lt : k₂ < N := (ix - iy).isLt
  have hk_sum : k₁ + k₂ = N := by
    have hv : (k₁ + k₂) % N = 0 := by
      rw [← Fin.val_add, show (iy - ix) + (ix - iy) = 0 by abel, Fin.val_zero]
    rcases lt_or_ge (k₁ + k₂) N with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hex_arc : ∃ (γ' : Fin N → V) (k : ℕ) (hkN : k < N), 1 ≤ k ∧ Even (k + ℓ) ∧
      Function.Injective γ' ∧ (∀ u v : Fin N, G.Adj (γ' u) (γ' v) ↔ (cycleGraph N).Adj u v) ∧
      (∀ u : Fin N, γ' u ∈ Set.range γ) ∧ γ' 0 = γ ix ∧ γ' ⟨k, hkN⟩ = γ iy := by
    by_cases hpar : Even (k₁ + ℓ)
    · exact ⟨fun t ↦ γ (ix + t), k₁, hk₁_lt, hk₁_pos, hpar,
        fun u v h ↦ add_left_cancel (show ix + u = ix + v from hγ_inj h), fun u v ↦ by
          rw [hγ_adj, cycleGraph_adj_iff_two_le (by omega), cycleGraph_adj_iff_two_le (by omega),
            add_sub_add_left_eq_sub, add_sub_add_left_eq_sub],
        fun u ↦ ⟨_, rfl⟩, by simp, by simp [k₁]⟩
    · rcases hNodd with ⟨m, hm⟩; rcases Nat.not_even_iff_odd.mp hpar with ⟨r, hr⟩
      exact ⟨fun t ↦ γ (ix - t), k₂, hk₂_lt, hk₂_pos, ⟨m + ℓ - r, by omega⟩,
        fun u v h ↦ sub_right_injective (show ix - u = ix - v from hγ_inj h), fun u v ↦ by
          rw [hγ_adj, cycleGraph_adj_iff_two_le (by omega), cycleGraph_adj_iff_two_le (by omega),
            sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, or_comm],
        fun u ↦ ⟨_, rfl⟩, by simp, by simp [k₂]⟩
  obtain ⟨γ', k, hkN, hk1, hpar, hγ'_inj, hγ'_adj, hγ'_mem, hγ'0, hγ'k⟩ := hex_arc
  obtain ⟨ha_inj, ha_step, ha_adj⟩ := cycleArc_props (by omega) γ' hγ'_inj hγ'_adj 0 hkN
  let a : Fin (k + 1) → V := fun i ↦ γ' (0 + ⟨i.val, by omega⟩)
  let q : Fin (ℓ + 1) → V := fun j ↦ Q.getVert j.val
  refine exists_isGoodCycle_two_paths hk1 (by omega) (by omega) hpar a q ha_inj
    (fun j₁ j₂ h ↦ Fin.ext (hQ_inj j₁.val j₂.val (by omega) (by omega) h))
    (by simpa [a, q] using hγ'0) (by simp [a, q, ← hQlen, hγ'k])
    (fun i j hj0 hjℓ heq ↦
      hQout j.val hj0 hjℓ (by change q j ∈ Set.range γ; rw [← heq]; exact hγ'_mem _))
    ha_step (fun j ↦ Q.adj_getVert_succ (by rw [hQlen]; exact j.isLt)) ⟨0, by omega⟩ ⟨k, by omega⟩
    (fun i₁ i₂ h12 hadj ↦ (ha_adj i₁ i₂ h12 hadj).imp id fun ⟨h1, h2, _⟩ ↦ ⟨Fin.ext h1, Fin.ext h2⟩)
    (fun j₁ j₂ h12 hadj ↦ hQ_adj j₁.val j₂.val h12 (by omega) hadj) fun i j hj0 hjℓ hadj ↦ by
      rcases hcross j.val (a i) hj0 hjℓ (hγ'_mem _)
        (show G.Adj (a i) (Q.getVert j.val) from hadj) with ⟨hax, hj1⟩ | ⟨hay, hjℓ'⟩
      · exact Or.inl ⟨by simpa [a] using congrArg Fin.val (hγ'_inj (hax.trans hγ'0.symm)), hj1⟩
      · exact Or.inr (Or.inl
          ⟨by simpa [a] using congrArg Fin.val (hγ'_inj (hay.trans hγ'k.symm)), hjℓ'⟩)

private lemma rubin_from_induced_odd_cycle {G : SimpleGraph V}
    (hconn : G.Connected) (hcut : ∀ v, ¬ G.IsCutVertex v) (hnodd : ¬ G.IsOddCycle)
    {N : ℕ} (hN5 : 5 ≤ N) (hNodd : Odd N) (γ : Fin N → V) (hγ_inj : Function.Injective γ)
    (hγ_adj : ∀ i j : Fin N, G.Adj (γ i) (γ j) ↔ (cycleGraph N).Adj i j) :
    ∃ S : Set V, (G.induce S).IsGoodCycle := by
  classical
  have : NeZero N := ⟨by omega⟩; let C₀ : Set V := Set.range γ
  have hC₀_ne : C₀ ≠ Set.univ := fun huniv ↦ by
    let e := Equiv.ofBijective γ ⟨hγ_inj, fun v ↦ (huniv ▸ Set.mem_univ v : v ∈ C₀)⟩
    exact hnodd ⟨N, by omega, hNodd, ⟨⟨e.symm, fun {x y} ↦ by
      have h := (hγ_adj (e.symm x) (e.symm y)).symm
      rwa [show γ (e.symm x) = x from e.apply_symm_apply x,
        show γ (e.symm y) = y from e.apply_symm_apply y] at h⟩⟩⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : V, z₀ ∉ C₀ := by
    by_contra h; push Not at h; exact hC₀_ne (Set.eq_univ_of_forall h)
  have first_hit : ∀ {v : V} (p : G.Walk z₀ v), v ∈ C₀ →
      ∃ x ∈ C₀, x ∈ p.support ∧ ∃ q : G.Walk z₀ x,
        1 ≤ q.length ∧ ∀ i, i < q.length → q.getVert i ∉ C₀ := fun {v} p hv ↦ by
    let hex : ∃ i, i ≤ p.length ∧ p.getVert i ∈ C₀ := ⟨p.length, le_rfl, by simpa using hv⟩
    let i₀ := Nat.find hex; have hi₀ := Nat.find_spec hex
    refine ⟨p.getVert i₀, hi₀.2, p.getVert_mem_support i₀, p.take i₀, ?_, fun i hi ↦ ?_⟩
    · rw [Walk.take_length, min_eq_left hi₀.1]
      exact Nat.pos_of_ne_zero fun h0 ↦ hz₀ (by simpa [i₀, h0] using hi₀.2)
    · rw [Walk.take_length, min_eq_left hi₀.1] at hi
      rw [Walk.take_getVert, min_eq_right (le_of_lt hi)]
      exact fun hmem ↦ Nat.find_min hex hi ⟨(le_of_lt hi).trans hi₀.1, hmem⟩
  obtain ⟨p₁⟩ := hconn z₀ (γ ⟨0, by omega⟩)
  obtain ⟨x₀, hx₀, -, q₁, hq₁_len, hq₁_out⟩ := first_hit p₁ ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨y₁, hy₁, hy₁x₀⟩ : ∃ y₁ ∈ C₀, y₁ ≠ x₀ :=
    if h : x₀ = γ ⟨0, by omega⟩ then ⟨γ ⟨1, by omega⟩, ⟨_, rfl⟩, fun h1 ↦ by
      have := hγ_inj (h1.trans h); simp [Fin.ext_iff] at this⟩
    else ⟨γ ⟨0, by omega⟩, ⟨_, rfl⟩, Ne.symm h⟩
  obtain ⟨p₂_walk, hp₂_not⟩ := (hconn z₀ y₁).exists_walk_notMem_support_of_not_isCutVertex
    (hcut x₀) (fun h ↦ hz₀ (h ▸ hx₀)) hy₁x₀
  obtain ⟨y₀, hy₀, hy₀_supp, q₂, hq₂_len, hq₂_out⟩ := first_hit p₂_walk hy₁
  let P_min (ℓ : ℕ) : Prop := ∃ x ∈ C₀, ∃ y ∈ C₀, x ≠ y ∧
    ∃ Q : G.Walk x y, Q.length = ℓ ∧ 2 ≤ ℓ ∧ ∀ i, 0 < i → i < ℓ → Q.getVert i ∉ C₀
  have hex_min : ∃ ℓ, P_min ℓ := by
    refine ⟨q₁.reverse.length + q₂.length, x₀, hx₀, y₀, hy₀,
      fun heq ↦ hp₂_not (heq ▸ hy₀_supp), q₁.reverse.append q₂,
      Walk.length_append _ _, by rw [Walk.length_reverse]; omega, fun i hi0 hi ↦ ?_⟩
    rw [Walk.length_reverse] at hi; rw [Walk.getVert_append', Walk.length_reverse]
    split_ifs with hiq
    · rw [Walk.getVert_reverse]; exact hq₁_out (q₁.length - i) (by omega)
    · exact hq₂_out (i - q₁.length) (by omega)
  let ℓ := Nat.find hex_min
  obtain ⟨x, hx, y, hy, hxy, Q, hQlen', hℓ2', hQout'⟩ := show P_min ℓ from Nat.find_spec hex_min
  have hQ_inj : ∀ i j, i ≤ ℓ → j ≤ ℓ → Q.getVert i = Q.getVert j → i = j := by
    have hlt : ∀ i j, i < j → j ≤ ℓ → Q.getVert i = Q.getVert j → False := fun i j hij hj heq ↦ by
      by_cases hi0 : i = 0
      · subst hi0; by_cases hjℓ : j = ℓ
        · subst hjℓ; exact hxy (by simpa [← hQlen'] using heq)
        · exact hQout' j hij (by omega) (by rw [← heq]; simpa using hx)
      · by_cases hjℓ : j = ℓ
        · subst hjℓ; exact hQout' i (by omega) hij (by rw [heq, ← hQlen']; simpa using hy)
        · let Q' : G.Walk x y := ((Q.take i).copy rfl heq).append (Q.drop j)
          have hQ'len : Q'.length = i + (ℓ - j) := by
            simp [Q', Walk.length_append, Walk.take_length, Walk.drop_length, hQlen',
              min_eq_left (by omega : i ≤ ℓ)]
          have hQ'out : ∀ t, 0 < t → t < i + (ℓ - j) → Q'.getVert t ∉ C₀ := fun t ht0 ht ↦ by
            simp only [Q', Walk.getVert_append', Walk.length_copy, Walk.take_length, hQlen',
              min_eq_left (by omega : i ≤ ℓ)]; split_ifs with hti
            · rw [Walk.getVert_copy, Walk.take_getVert, min_eq_right hti]
              exact hQout' t ht0 (by omega)
            · rw [Walk.drop_getVert]; exact hQout' (j + (t - i)) (by omega) (by omega)
          exact Nat.find_min hex_min (by omega : i + (ℓ - j) < ℓ)
            ⟨x, hx, y, hy, hxy, Q', hQ'len, by omega, hQ'out⟩
    intro i j hi hj heq; rcases lt_trichotomy i j with h | rfl | h
    exacts [(hlt i j h hj heq).elim, rfl, (hlt j i h hi heq.symm).elim]
  have hQ_adj : ∀ i j, i < j → j ≤ ℓ → G.Adj (Q.getVert i) (Q.getVert j) →
      j = i + 1 ∨ (i = 0 ∧ j = ℓ) := fun i j hij hj hadj ↦ by
    by_contra hnot; push Not at hnot
    have hne0ℓ : 0 < i ∨ j < ℓ := by
      by_contra h0ℓ; push Not at h0ℓ; exact hnot.2 (by omega) (by omega)
    let Q' : G.Walk x y := (Q.take i).append (Walk.cons hadj (Q.drop j))
    have hQ'len : Q'.length = i + 1 + (ℓ - j) := by
      simp only [Q', Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length,
        hQlen']; omega
    have hQ'out : ∀ t, 0 < t → t < i + 1 + (ℓ - j) → Q'.getVert t ∉ C₀ := fun t ht0 ht ↦ by
      simp only [Q', Walk.getVert_append', Walk.take_length, hQlen', min_eq_left (by omega : i ≤ ℓ)]
      split_ifs with hti
      · rw [Walk.take_getVert, min_eq_right hti]; exact hQout' t ht0 (by omega)
      · obtain ⟨s, hs⟩ : ∃ s, t - i = s + 1 := ⟨t - i - 1, by omega⟩
        rw [hs, Walk.getVert_cons_succ, Walk.drop_getVert]
        exact hQout' (j + s) (by omega) (by omega)
    exact Nat.find_min hex_min (by omega : i + 1 + (ℓ - j) < ℓ)
      ⟨x, hx, y, hy, hxy, Q', hQ'len, by omega, hQ'out⟩
  obtain ⟨ix, rfl⟩ := hx; obtain ⟨iy, rfl⟩ := hy
  have hixy : ix ≠ iy := fun h ↦ hxy (congrArg γ h)
  rcases Nat.eq_or_lt_of_le hℓ2' with hℓ_eq | hℓ3
  · have hQlen2 : Q.length = 2 := hQlen'.trans hℓ_eq.symm
    exact exists_isGoodCycle_odd_cycle_apex hN5 hNodd γ hγ_inj hγ_adj (Q.getVert 1)
      (hQout' 1 (by omega) (by omega)) hixy
      (by simpa using (Q.adj_getVert_succ (by omega : 0 < Q.length)).symm)
      (by simpa [← hQlen2] using Q.adj_getVert_succ (by omega : 1 < Q.length))
  · refine exists_isGoodCycle_odd_cycle_ear hN5 hNodd γ hγ_inj hγ_adj hixy hℓ3 Q hQlen' hQout'
      hQ_inj hQ_adj fun i z hi0 hiℓ hz hadj ↦ ?_
    have hzx_imp : z ≠ γ ix → i = ℓ - 1 := fun hzx ↦ by
      let Q' : G.Walk (γ ix) z := (Q.take i).append (Walk.cons hadj.symm .nil)
      have hQ'len : Q'.length = i + 1 := by
        rw [Walk.length_append, Walk.length_cons, Walk.length_nil, Walk.take_length, hQlen',
          min_eq_left (by omega)]
      have hQ'out : ∀ t, 0 < t → t < i + 1 → Q'.getVert t ∉ C₀ := fun t ht0 ht ↦ by
        simp only [Q', Walk.getVert_append', Walk.take_length, hQlen',
          min_eq_left (by omega : i ≤ ℓ), ite_eq_left (by omega : t ≤ i), Walk.take_getVert,
          min_eq_right (by omega : t ≤ i)]; exact hQout' t ht0 (by omega)
      by_contra hne; exact Nat.find_min hex_min (by omega : i + 1 < ℓ)
        ⟨γ ix, ⟨ix, rfl⟩, z, hz, hzx.symm, Q', hQ'len, by omega, hQ'out⟩
    have hzy_imp : z ≠ γ iy → i = 1 := fun hzy ↦ by
      let Q' : G.Walk z (γ iy) := Walk.cons hadj (Q.drop i)
      have hQ'len : Q'.length = (ℓ - i) + 1 := by rw [Walk.length_cons, Walk.drop_length, hQlen']
      have hQ'out : ∀ t, 0 < t → t < (ℓ - i) + 1 → Q'.getVert t ∉ C₀ := fun t ht0 ht ↦ by
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rw [Walk.getVert_cons_succ, Walk.drop_getVert]; exact hQout' (i + s) (by omega) (by omega)
      by_contra hne; exact Nat.find_min hex_min (by omega : (ℓ - i) + 1 < ℓ)
        ⟨z, hz, γ iy, ⟨iy, rfl⟩, hzy, Q', hQ'len, by omega, hQ'out⟩
    by_cases hzx : z = γ ix
    · exact Or.inl ⟨hzx, hzy_imp (hzx ▸ hxy)⟩
    · exact Or.inr ⟨by_contra fun hzy ↦ by have := hzx_imp hzx; have := hzy_imp hzy; omega,
        hzx_imp hzx⟩

/-- **Rubin's Block Lemma (2-connected form)**: every connected graph with no cut vertices
that is neither complete nor an odd cycle contains an induced good cycle. -/
theorem exists_induce_isGoodCycle_of_connected_of_not_isCutVertex {G : SimpleGraph V}
    (hconn : G.Connected) (hcut : ∀ v, ¬ G.IsCutVertex v) (hntop : G ≠ ⊤)
    (hnodd : ¬ G.IsOddCycle) : ∃ S : Set V, (G.induce S).IsGoodCycle := by
  classical
  obtain ⟨u, v, huv, hnuv⟩ := ne_top_iff_exists_not_adj.mp hntop
  obtain ⟨p0, hp0⟩ := hconn.exists_walk_length_eq_dist u v
  have hp0_len : 2 ≤ p0.length := by
    by_contra hlt; rcases (by omega : p0.length = 0 ∨ p0.length = 1) with hl | hl
    exacts [huv (Walk.Nil.eq (Walk.length_eq_zero_iff.mp hl)), hnuv (p0.adj_of_length_eq_one hl)]
  let a := p0.getVert 0; let b := p0.getVert 1; let c := p0.getVert 2
  have ha_eq : a = u := Walk.getVert_zero p0; have hab : G.Adj a b := p0.adj_getVert_succ (by omega)
  have hbc : G.Adj b c := p0.adj_getVert_succ (by omega)
  have hac_ne : a ≠ c := fun h ↦ by
    have hq := dist_le ((p0.drop 2).copy (h.symm.trans ha_eq) rfl)
    simp only [Walk.length_copy, Walk.drop_length] at hq; omega
  have hnac : ¬ G.Adj a c := fun hadj ↦ by
    have hq := dist_le (Walk.cons (ha_eq ▸ hadj) (p0.drop 2))
    simp only [Walk.length_cons, Walk.drop_length] at hq; omega
  obtain ⟨p_raw, hp_raw⟩ := (hconn a c).exists_walk_notMem_support_of_not_isCutVertex
    (hcut b) hab.ne hbc.ne'
  have hreach_b : (G.induce ({b}ᶜ : Set V)).Reachable ⟨a, hab.ne⟩ ⟨c, hbc.ne'⟩ :=
    ⟨p_raw.induce ({b}ᶜ : Set V) fun z hz hzb ↦ hp_raw (hzb ▸ hz)⟩
  obtain ⟨P₀, hP₀⟩ := hreach_b.exists_walk_length_eq_dist
  obtain ⟨hP₀_path, hP₀_ind⟩ := induced_of_length_eq_dist P₀ hP₀
  let P : G.Walk a c := P₀.map (Embedding.induce ({b}ᶜ : Set V)).toHom
  have hP_len : P.length = P₀.length := Walk.length_map _ _
  have hP_getVert (i) : P.getVert i = (P₀.getVert i).val := Walk.getVert_map _ P₀ i
  have hP_not_b (i) : P.getVert i ≠ b := hP_getVert i ▸ (P₀.getVert i).property
  have hP_inj : ∀ i j, i ≤ P.length → j ≤ P.length → P.getVert i = P.getVert j → i = j :=
    fun i j hi hj heq ↦ walk_getVert_inj_of_isPath hP₀_path (by omega) (by omega)
      (Subtype.ext (by simpa [hP_getVert] using heq))
  have hP_ind : ∀ i j, i < j → j ≤ P.length → G.Adj (P.getVert i) (P.getVert j) → j = i + 1 :=
    fun i j hij hj hadj ↦ hP₀_ind i j hij (by omega) (by simpa [hP_getVert] using hadj)
  have hP_2 : 2 ≤ P.length := by
    by_contra hlt; rcases (by omega : P.length = 0 ∨ P.length = 1) with hlen | hlen
    exacts [hac_ne (Walk.Nil.eq (Walk.length_eq_zero_iff.mp hlen)),
      hnac (P.adj_of_length_eq_one hlen)]
  set L := P.length
  have hex_next : ∀ i, i < L → ∃ j, i < j ∧ j ≤ L ∧ G.Adj b (P.getVert j) := fun i hi ↦
    ⟨L, hi, le_rfl, by simpa [L, Walk.getVert_length] using hbc⟩
  let next (i : ℕ) (hi : i < L) : ℕ := Nat.find (hex_next i hi)
  have hnext_spec : ∀ i (hi : i < L), i < next i hi ∧ next i hi ≤ L ∧
      G.Adj b (P.getVert (next i hi)) ∧ ∀ t, i < t → t < next i hi → ¬ G.Adj b (P.getVert t) :=
    fun i hi ↦ let ⟨h1, h2, h3⟩ := Nat.find_spec (hex_next i hi)
      ⟨h1, h2, h3, fun t ht1 ht2 hadj ↦
        Nat.find_min (hex_next i hi) ht2 ⟨ht1, (le_of_lt ht2).trans h2, hadj⟩⟩
  by_cases heven : ∃ (i : ℕ) (hi : i < L), G.Adj b (P.getVert i) ∧ Even (next i hi - i)
  · obtain ⟨i, hi, hbi, hkeven⟩ := heven; obtain ⟨hlt, hle, hbn, hmin⟩ := hnext_spec i hi
    have hle' : next i hi ≤ L := hle; have hlt' : i < next i hi := hlt
    let k := next i hi - i; let q : Fin (k + 1) → V := fun t ↦ P.getVert (i + t.val)
    exact exists_isGoodCycle_apex (by rcases hkeven with ⟨r, hr⟩; omega) hkeven b q
      (fun x y h ↦ Fin.ext (by
        have := hP_inj (i + x.val) (i + y.val) (by have := x.isLt; omega)
          (by have := y.isLt; omega) h; omega))
      (by rintro ⟨t, ht⟩; exact hP_not_b (i + t.val) ht)
      (fun t ↦ by
        change G.Adj (P.getVert (i + t.val)) (P.getVert (i + (t.val + 1)))
        rw [← add_assoc]; exact P.adj_getVert_succ (by have := t.isLt; omega))
      (fun x y hxy hadj ↦ Or.inl (by
        have := hP_ind (i + x.val) (i + y.val) (by omega) (by have := y.isLt; omega) hadj; omega))
      hbi (by change G.Adj b (P.getVert (i + k)); rwa [show i + k = next i hi by omega])
      ⟨1, by omega⟩ ⟨k + 1, by omega⟩
      ⟨fun _ ↦ ⟨rfl, rfl⟩, fun t ht0 htk hadj ↦ (hmin (i + t.val) (by omega) (by omega) hadj).elim⟩
  · push Not at heven; have h0L : 0 < L := by omega
    have hb0 : G.Adj b (P.getVert 0) := by simpa using hab.symm
    let t₁ := next 0 h0L; obtain ⟨ht₁0, ht₁L, hbt₁, ht₁_min⟩ := hnext_spec 0 h0L
    have ht₁L' : t₁ ≤ L := ht₁L
    have ht₁_odd : Odd t₁ := by simpa [t₁] using heven 0 h0L hb0
    by_cases ht₁_lt : t₁ < L
    · let t₂ := next t₁ ht₁_lt; obtain ⟨ht₂1, ht₂L, hbt₂, ht₂_min⟩ := hnext_spec t₁ ht₁_lt
      have ht₂L' : t₂ ≤ L := ht₂L; have ht₂1' : t₁ < t₂ := ht₂1
      have ht₂_diff_odd : Odd (t₂ - t₁) := heven t₁ ht₁_lt hbt₁
      have ht₂_even : Even t₂ := by
        simpa [show t₁ + (t₂ - t₁) = t₂ by omega] using ht₁_odd.add_odd ht₂_diff_odd
      let q : Fin (t₂ + 1) → V := fun t ↦ P.getVert t.val
      refine exists_isGoodCycle_apex (by omega) ht₂_even b q
        (fun x y h ↦ Fin.ext (hP_inj x.val y.val (by have := x.isLt; omega)
          (by have := y.isLt; omega) h))
        (by rintro ⟨t, ht⟩; exact hP_not_b t.val ht)
        (fun t ↦ P.adj_getVert_succ (by dsimp; have := t.isLt; omega))
        (fun x y hxy hadj ↦ Or.inl (hP_ind x.val y.val hxy (by have := y.isLt; omega) hadj))
        hb0 (by simpa [q] using hbt₂) ⟨0, by omega⟩ ⟨t₁ + 1, by omega⟩
        ⟨fun hadj ↦ by have := hP_ind 0 t₂ (by omega) ht₂L' hadj; omega, fun t ht0 htt₂ hadj ↦ ?_⟩
      by_cases htt₁ : t.val = t₁
      · exact ⟨rfl, by dsimp; omega⟩
      · exfalso; rcases lt_or_gt_of_ne htt₁ with hlt | hgt
        exacts [ht₁_min t.val ht0 hlt hadj, ht₂_min t.val hgt htt₂ hadj]
    · have hL_odd : Odd L := le_antisymm ht₁L' (Nat.le_of_not_lt ht₁_lt) ▸ ht₁_odd
      have hL3 : 3 ≤ L := by rcases hL_odd with ⟨r, hr⟩; omega
      let q : Fin (L + 1) → V := fun t ↦ P.getVert t.val
      obtain ⟨hγ_inj, hγ_cyc⟩ := apexMap_inj_and_cyc (by omega) b q
        (fun x y h ↦ Fin.ext (hP_inj x.val y.val (by omega) (by omega) h))
        (by rintro ⟨t, ht⟩; exact hP_not_b t.val ht)
        (fun t ↦ P.adj_getVert_succ (by dsimp; have := t.isLt; omega))
        hb0 (by simpa [q, L, Walk.getVert_length] using hbc)
      have : NeZero (L + 2) := ⟨by omega⟩
      have hγ_adj : ∀ x y : Fin (L + 2),
          G.Adj (apexMap b q x) (apexMap b q y) ↔ (cycleGraph (L + 2)).Adj x y := by
        have hord : ∀ x y : Fin (L + 2), x.val < y.val → G.Adj (apexMap b q x) (apexMap b q y) →
            (cycleGraph (L + 2)).Adj x y := fun x y hxy hadj ↦ by
          by_cases hx0 : x.val = 0
          · simp only [apexMap, hx0, show y.val ≠ 0 by omega, ↓reduceDIte] at hadj
            rcases (by by_contra hnot; push Not at hnot
                       exact ht₁_min (y.val - 1) (by omega) (by omega) hadj :
              y.val = 1 ∨ y.val = L + 1) with hy1 | hyL
            · exact cycleGraph_adj_of_succ_val (by omega) (Or.inl (by omega))
            · exact cycleGraph_adj_of_succ_val (by omega) (Or.inr ⟨hx0, by omega⟩)
          · simp only [apexMap, hx0, show y.val ≠ 0 by omega, ↓reduceDIte] at hadj
            have hst := hP_ind (x.val - 1) (y.val - 1) (by omega) (by omega) hadj
            exact cycleGraph_adj_of_succ_val (by omega) (Or.inl (by omega))
        intro x y; refine ⟨fun hadj ↦ ?_, hγ_cyc x y⟩
        rcases lt_trichotomy x.val y.val with hlt | heq | hgt
        exacts [hord x y hlt hadj, absurd (Fin.ext heq ▸ hadj) (G.loopless.irrefl _),
          (hord y x hgt hadj.symm).symm]
      exact rubin_from_induced_odd_cycle hconn hcut hnodd (by omega)
        (by rcases hL_odd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩) (apexMap b q) hγ_inj hγ_adj

/-- **Rubin's Block Lemma**: every connected graph that is not a Gallai tree contains an induced
good cycle. -/
theorem exists_induce_isGoodCycle_of_not_isGallaiTree {G : SimpleGraph V}
    (hconn : G.Connected) (hng : ¬ G.IsGallaiTree) : ∃ S : Set V, (G.induce S).IsGoodCycle := by
  classical
  have hnf : ¬ G.IsGallaiForest := fun hf ↦ hng ⟨hconn, hf⟩
  rw [isGallaiForest_iff] at hnf; push Not at hnf; obtain ⟨B, hB, hncl, hnodd⟩ := hnf
  have hntop : G.induce B ≠ ⊤ := fun htop ↦ hncl fun x hx y hy hxy ↦
    show (G.induce B).Adj ⟨x, hx⟩ ⟨y, hy⟩ by rw [htop]; exact fun h ↦ hxy (congrArg Subtype.val h)
  obtain ⟨S₀, hS₀⟩ := exists_induce_isGoodCycle_of_connected_of_not_isCutVertex
    hB.connected hB.not_isCutVertex hntop hnodd
  exact ⟨Subtype.val '' S₀, ((isoInduceImage G B S₀).isGoodCycle_iff).mp hS₀⟩

/-- No finite simple graph containing an induced good cycle is a Gallai forest. -/
theorem not_isGallaiForest_of_induce_isGoodCycle [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).IsGoodCycle) : ¬ G.IsGallaiForest := fun hf ↦ by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨B, hB, hSB⟩ := exists_isBlock_superset hS.connected hS.not_isCutVertex
  rcases hf B hB with hcl | hodd
  · have htop : G.induce S = ⊤ := eq_top_iff.mpr fun x y hxy ↦
      hcl (hSB x.property) (hSB y.property) (Subtype.val_injective.ne hxy)
    have : Nonempty S := hS.connected.nonempty; exact hS.not_isGallaiTree (htop ▸ isGallaiTree_top)
  · obtain ⟨m, hm3, hmodd, ⟨e⟩⟩ := hodd; obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
    let φ : G.induce S ↪g cycleGraph (r + 3) :=
      ⟨⟨fun x ↦ e ⟨x.val, hSB x.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj
          (e.injective h))⟩,
        e.map_rel_iff⟩
    have hnbr (x : S) (y : Fin (r + 3)) (hxy : (cycleGraph (r + 3)).Adj (φ x) y) :
        y ∈ Set.range φ := by
      have heq := Finset.eq_of_subset_of_card_le (s := ((G.induce S).neighborFinset x).map
          φ.toEmbedding) (t := (cycleGraph (r + 3)).neighborFinset (φ x))
        (fun w hw ↦ by
          simp only [Finset.mem_map, mem_neighborFinset] at hw ⊢
          obtain ⟨u, hu, rfl⟩ := hw; exact φ.map_rel_iff.mpr hu)
        (by rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
              cycleGraph_degree_three_le]; exact hS.two_le_degree x)
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (heq ▸ (mem_neighborFinset _ _ _).mpr hxy)
      exact ⟨u, rfl⟩
    have hwalk {a b : Fin (r + 3)} (p : (cycleGraph (r + 3)).Walk a b) :
        a ∈ Set.range φ → b ∈ Set.range φ := by
      induction p with
      | nil => exact id
      | cons h _ ih => rintro ⟨x, rfl⟩; exact ih (hnbr x _ h)
    obtain ⟨x₀⟩ := hS.connected.nonempty
    have hsurj : Function.Surjective φ := fun z ↦
      let ⟨p⟩ := connected_cycleGraph_add_one (φ x₀) z; hwalk p ⟨x₀, rfl⟩
    have hcard : Fintype.card S = r + 3 := by
      simpa [Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective φ ⟨φ.injective, hsurj⟩)
    exact Nat.not_odd_iff_even.mpr hS.even_card (hcard ▸ hmodd)

/-- **Rubin's Block Lemma (finite equivalence)**: a finite connected simple graph contains an
induced good cycle if and only if it is not a Gallai tree. -/
theorem exists_induce_isGoodCycle_iff_not_isGallaiTree [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : (∃ S : Set V, (G.induce S).IsGoodCycle) ↔ ¬ G.IsGallaiTree :=
  ⟨fun ⟨_, hS⟩ hgt ↦ not_isGallaiForest_of_induce_isGoodCycle hS hgt.2,
    exists_induce_isGoodCycle_of_not_isGallaiTree hconn⟩

end RubinBlockLemma

end SimpleGraph
