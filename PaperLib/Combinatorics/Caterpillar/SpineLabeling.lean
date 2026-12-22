module

public import PaperLib.Combinatorics.Caterpillar.Basic

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Path-Cover Characterization and Spine Labelings of Caterpillars and Caterpillar Forests

This module establishes the classical path-cover characterization of finite caterpillars and
constructs canonical spine-and-leaf indexings for finite caterpillars and caterpillar forests:

1. **Path-cover characterization**:
   - `SimpleGraph.isCaterpillar_iff_isTree_and_exists_path_edge_cover`: a finite simple graph is a
     caterpillar if and only if it is a tree admitting a path containing at least one endpoint of
     every edge.
2. **Spine-and-leaf indexings**:
   - `SimpleGraph.IsCaterpillar.exists_spine_labeling`: every finite caterpillar admits a
     positive-length spine indexing (`1 ≤ m`, `0 ≤ idx v < m`) and Boolean leaf tag with
     injective spine indices and exact spine/leaf adjacency matching `G`.
   - `SimpleGraph.IsCaterpillarForest.exists_spine_labeling`: every finite caterpillar forest
     admits a global spine-and-leaf indexing (`1 ≤ idx v` for all `v`) with injective spine
     indices and exact adjacency matching `G` across all components.

## Main declarations

- `SimpleGraph.isCaterpillar_iff_isTree_and_exists_path_edge_cover`
- `SimpleGraph.IsCaterpillar.exists_spine_labeling`
- `SimpleGraph.IsCaterpillarForest.exists_spine_labeling`

## References

* Sean Bailey, David Brown, Michael Snyder, Nicole Turner, *Dot Product Representations of
  Graphs Using Tropical Arithmetic*, arXiv:2402.14953 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

variable {V : Type*}

private def pathGraphWalkTo {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k : ℕ) (_ : k < m), (pathGraph m).Walk ⟨0, hm⟩ ⟨k, by omega⟩
  | 0, _ => .nil
  | k + 1, hk => (pathGraphWalkTo hm k (by omega)).concat (pathGraph_adj.mpr (.inl rfl))

private lemma mem_support_pathGraphWalkTo {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k : ℕ) (hk : k < m) (x : Fin m),
      x ∈ (pathGraphWalkTo hm k hk).support ↔ x.val ≤ k
  | 0, _, x => by
    simp only [pathGraphWalkTo, Walk.support_nil, List.mem_singleton, Fin.ext_iff, Nat.le_zero]
  | k + 1, hk, x => by
    rw [pathGraphWalkTo, Walk.support_concat, List.mem_append, List.mem_singleton,
      mem_support_pathGraphWalkTo hm k (by omega) x, Fin.ext_iff]
    dsimp
    omega

private lemma isPath_pathGraphWalkTo {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k : ℕ) (hk : k < m), (pathGraphWalkTo hm k hk).IsPath
  | 0, _ => Walk.IsPath.nil
  | k + 1, hk => by
    rw [pathGraphWalkTo, Walk.isPath_concat]
    refine ⟨isPath_pathGraphWalkTo hm k (by omega), fun hmem ↦ ?_⟩
    have := (mem_support_pathGraphWalkTo hm k (by omega) ⟨k + 1, hk⟩).mp hmem
    dsimp at this
    omega

private lemma exists_path_covering_all_of_iso_pathGraph {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m)
    (S : Set V) (f : G.induce S ≃g pathGraph m) :
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ ∀ x : S, x.val ∈ p.support := by
  let q := pathGraphWalkTo hm (m - 1) (by omega)
  have hq : q.IsPath := isPath_pathGraphWalkTo hm (m - 1) (by omega)
  let emb : pathGraph m ↪g G := (Embedding.induce S).comp f.symm.toEmbedding
  let p := q.map emb.toHom
  refine ⟨emb ⟨0, hm⟩, emb ⟨m - 1, by omega⟩, p, hq.map emb.injective, fun x ↦ ?_⟩
  rw [Walk.support_map, List.mem_map]
  refine ⟨f x, (mem_support_pathGraphWalkTo hm (m - 1) (by omega) (f x)).mpr (by omega), ?_⟩
  simp [emb]

private lemma exists_isPath_support_subset_of_mem_support {G : SimpleGraph V} {a b x y : V}
    {p : G.Walk a b} (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : G.Walk x y, q.IsPath ∧ ∀ z ∈ q.support, z ∈ p.support := by
  classical
  have hreach_a : ∀ z : {w | w ∈ p.support},
      (G.induce {w | w ∈ p.support}).Reachable ⟨a, p.start_mem_support⟩ z := fun ⟨z, hz⟩ ↦ by
    let w := (p.takeUntil z hz).induce {u | u ∈ p.support} fun u hu ↦
      Walk.support_takeUntil_subset_support p hz hu
    exact ⟨w.copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  obtain ⟨r⟩ := (hreach_a ⟨x, hx⟩).symm.trans (hreach_a ⟨y, hy⟩)
  let f : G.induce {w | w ∈ p.support} →g G := (Embedding.induce _).toHom
  refine ⟨r.bypass.map f, r.bypass_isPath.map Subtype.val_injective, fun z hz ↦ ?_⟩
  have hmem_sub : ∀ {u v : {w | w ∈ p.support}} (q : (G.induce {w | w ∈ p.support}).Walk u v),
      z ∈ (q.map f).support → z ∈ p.support := by
    intro u v q hzq
    induction q with
    | @nil u =>
      simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hzq
      exact hzq ▸ u.property
    | @cons u _ _ _ q' ih =>
      simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hzq
      exact hzq.elim (fun h ↦ h ▸ u.property) ih
  exact hmem_sub r.bypass hz

private lemma ne_of_adj_of_notMem_support_isPath_subset {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {u x y : V} {S : Set V} {q : G.Walk x y} (hq : q.IsPath) (hqS : ∀ z ∈ q.support, z ∈ S)
    (huS : u ∉ S) (hux : G.Adj u x) (huy : G.Adj u y) : x = y := by
  by_contra hxy
  have huq : u ∉ q.support := fun h ↦ huS (hqS u h)
  let p₁ : G.Walk u y := Walk.cons hux q
  let p₂ : G.Walk y u := Walk.cons huy.symm .nil
  have hp₁ : p₁.IsPath := (Walk.cons_isPath_iff hux q).mpr ⟨hq, huq⟩
  have hp₂ : p₂.IsPath := (Walk.cons_isPath_iff huy.symm .nil).mpr
    ⟨Walk.IsPath.nil, by simp [G.ne_of_adj huy.symm]⟩
  have hdisj : p₁.support.tail.Disjoint p₂.support.tail := by
    intro z hz1 hz2
    simp only [p₁, p₂, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_singleton] at hz1 hz2
    exact huq (hz2 ▸ hz1)
  have hlen : 1 < p₁.length := by
    have hq0 : q.length ≠ 0 := fun h0 ↦ hxy (Walk.eq_of_length_eq_zero h0)
    simp only [p₁, Walk.length_cons]
    omega
  exact hacyc (p₁.append p₂) (hp₁.isCycle_append hp₂ hdisj (.inl hlen))

/-- **Path-cover characterization of finite caterpillars**: a finite simple graph `G` is a
caterpillar if and only if it is a tree admitting a path `p` containing at least one endpoint of
every edge of `G`. -/
theorem isCaterpillar_iff_isTree_and_exists_path_edge_cover [Finite V] (G : SimpleGraph V) :
    G.IsCaterpillar ↔
      G.IsTree ∧ ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧
        ∀ u v : V, G.Adj u v → u ∈ p.support ∨ v ∈ p.support := by
  classical
  constructor
  · intro hcat
    refine ⟨hcat.isTree, ?_⟩
    by_cases h3 : 3 ≤ Nat.card V
    · obtain ⟨f⟩ := ((isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet G).mp
        hcat).2
      have hnl : ∃ v : V, G.IsNonLeaf v := hcat.isTree.connected.exists_isNonLeaf h3
      have hm : 1 ≤ G.leafSetᶜ.ncard := by
        obtain ⟨v, hv⟩ := hnl
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv.not_isLeaf⟩
      obtain ⟨a, b, p, hp, hsupp⟩ := exists_path_covering_all_of_iso_pathGraph hm G.leafSetᶜ f
      refine ⟨a, b, p, hp, fun u v huv ↦ ?_⟩
      by_cases hu : G.IsLeaf u
      · exact Or.inr
          (hsupp ⟨v, (hcat.isTree.connected.isNonLeaf_of_adj_isLeaf h3 huv.symm hu).not_isLeaf⟩)
      · exact Or.inl (hsupp ⟨u, hu⟩)
    · have hpos : 0 < Nat.card V :=
        Nat.card_pos_iff.mpr ⟨hcat.isTree.connected.nonempty, inferInstance⟩
      rcases (by omega : Nat.card V = 1 ∨ Nat.card V = 2) with h1 | h2
      · obtain ⟨a⟩ := hcat.isTree.connected.nonempty
        have hss : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact ⟨a, a, .nil, Walk.IsPath.nil, fun u v huv ↦
          absurd (Subsingleton.elim u v) (G.ne_of_adj huv)⟩
      · obtain ⟨u, v, huv⟩ := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card V)
        let _ := Fintype.ofFinite V
        let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans h2)
        have hss2 : ∀ x y : V, x ≠ y → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := fun x y hxy ↦ by
          have he_uv : e u ≠ e v := e.injective.ne huv
          have hne : e x ≠ e y := e.injective.ne hxy
          have hx_lt := (e x).isLt
          have hy_lt := (e y).isLt
          have hu_lt := (e u).isLt
          have hv_lt := (e v).isLt
          rcases (by omega : (e x = e u ∧ e y = e v) ∨ (e x = e v ∧ e y = e u)) with
            ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inl ⟨e.injective hx, e.injective hy⟩
          · exact Or.inr ⟨e.injective hx, e.injective hy⟩
        have hadj : G.Adj u v := by
          obtain ⟨q, _⟩ := hcat.isTree.connected.exists_isPath u v
          cases q with
          | nil => exact absurd rfl huv
          | @cons _ w _ huw _ =>
            rcases hss2 u w (G.ne_of_adj huw) with ⟨_, rfl⟩ | ⟨huv', _⟩
            · exact huw
            · exact absurd huv' huv
        refine ⟨u, v, .cons hadj .nil, ?_, fun a b hab ↦ ?_⟩
        · simp [Walk.cons_isPath_iff, huv]
        · rcases hss2 a b (G.ne_of_adj hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro ⟨htree, a, b, p, hp, hcov⟩
    refine ⟨htree, htree.isAcyclic, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
    have hmem_nl : ∀ {w : V}, (G.neighborSet w).Nontrivial → w ∈ p.support := fun {w} hw ↦ by
      by_contra hw_not
      obtain ⟨x, hx, y, hy, hxy⟩ := hw
      have hx_mem : x ∈ p.support := (hcov w x hx).resolve_left hw_not
      have hy_mem : y ∈ p.support := (hcov w y hy).resolve_left hw_not
      obtain ⟨q, hq, hqS⟩ := exists_isPath_support_subset_of_mem_support hx_mem hy_mem
      exact hxy (ne_of_adj_of_notMem_support_isPath_subset htree.isAcyclic hq
        (S := {w | w ∈ p.support}) hqS hw_not hx hy)
    have hu₁ := hmem_nl hn1
    have hu₂ := hmem_nl hn2
    have hu₃ := hmem_nl hn3
    by_cases hv : v ∈ p.support
    · have hnbr : ∀ {u : V}, u ∈ p.support → G.Adj v u →
          p.support.idxOf u + 1 = p.support.idxOf v ∨
            p.support.idxOf v + 1 = p.support.idxOf u := fun {u} hu hvu ↦ by
        obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hv
        obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hu
        have hi_lt : i < p.support.length := by rw [Walk.length_support]; omega
        have hj_lt : j < p.support.length := by rw [Walk.length_support]; omega
        have hi_sup : p.support[i]'hi_lt = v := by
          rw [← p.getVert_eq_support_getElem hile]; exact hi
        have hj_sup : p.support[j]'hj_lt = u := by
          rw [← p.getVert_eq_support_getElem hjle]; exact hj
        have hi_idx : p.support.idxOf v = i := by
          rw [← hi_sup]; exact hp.support_nodup.idxOf_getElem i hi_lt
        have hj_idx : p.support.idxOf u = j := by
          rw [← hj_sup]; exact hp.support_nodup.idxOf_getElem j hj_lt
        rw [hi_idx, hj_idx]
        have hnot1 : ¬ i + 1 < j := fun hlt ↦
          htree.isAcyclic.not_adj_getVert_of_add_one_lt hp hlt hjle (hi ▸ hj ▸ hvu)
        have hnot2 : ¬ j + 1 < i := fun hlt ↦
          htree.isAcyclic.not_adj_getVert_of_add_one_lt hp hlt hile (hi ▸ hj ▸ hvu.symm)
        have hne : i ≠ j := fun heq ↦ G.ne_of_adj hvu (by rw [← hi, ← hj, heq])
        omega
      have hinj : ∀ {x y : V}, x ∈ p.support → y ∈ p.support →
          p.support.idxOf x = p.support.idxOf y → x = y := fun {x y} hx hy hxy ↦ by
        have hxlt : p.support.idxOf x < p.support.length := List.idxOf_lt_length_iff.mpr hx
        have hylt : p.support.idxOf y < p.support.length := List.idxOf_lt_length_iff.mpr hy
        have hget : p.support[p.support.idxOf x]? = some x := by
          rw [List.getElem?_eq_getElem hxlt, List.getElem_idxOf hxlt]
        rw [hxy, List.getElem?_eq_getElem hylt, List.getElem_idxOf hylt] at hget
        exact Option.some.inj hget.symm
      rcases hnbr hu₁ h1 with h1a | h1b <;> rcases hnbr hu₂ h2 with h2a | h2b <;>
        rcases hnbr hu₃ h3 with h3a | h3b
      · exact Or.inl (hinj hu₁ hu₂ (by omega))
      · exact Or.inl (hinj hu₁ hu₂ (by omega))
      · exact Or.inr (Or.inl (hinj hu₁ hu₃ (by omega)))
      · exact Or.inr (Or.inr (hinj hu₂ hu₃ (by omega)))
      · exact Or.inr (Or.inr (hinj hu₂ hu₃ (by omega)))
      · exact Or.inr (Or.inl (hinj hu₁ hu₃ (by omega)))
      · exact Or.inl (hinj hu₁ hu₂ (by omega))
      · exact Or.inl (hinj hu₁ hu₂ (by omega))
    · obtain ⟨q, hq, hqS⟩ := exists_isPath_support_subset_of_mem_support hu₁ hu₂
      exact Or.inl (ne_of_adj_of_notMem_support_isPath_subset htree.isAcyclic hq
        (S := {w | w ∈ p.support}) hqS hv h1 h2)

/-- Every finite caterpillar `G` admits a positive-length spine indexing (`1 ≤ m`) and Boolean
leaf tag with injective spine indices and exact spine/leaf adjacency matching `G`. -/
theorem IsCaterpillar.exists_spine_labeling [Finite V] {G : SimpleGraph V} (hG : G.IsCaterpillar) :
    ∃ (m : ℕ) (idx : V → ℕ) (isLeaf : V → Bool), 1 ≤ m ∧ (∀ v, idx v < m) ∧
      (∀ u v, isLeaf u = false → isLeaf v = false → idx u = idx v → u = v) ∧
      (∀ u v, u ≠ v → (G.Adj u v ↔
        (isLeaf u = false ∧ isLeaf v = false ∧ (idx u + 1 = idx v ∨ idx v + 1 = idx u)) ∨
        (isLeaf u ≠ isLeaf v ∧ idx u = idx v))) := by
  classical
  by_cases h3 : 3 ≤ Nat.card V
  · obtain ⟨f⟩ := ((isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet G).mp hG).2
    let m := G.leafSetᶜ.ncard
    obtain ⟨v₀, hv₀⟩ := hG.isTree.connected.exists_isNonLeaf h3
    have hm : 1 ≤ m := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀.not_isLeaf⟩
    have hleaf_adj : ∀ w : V, G.IsLeaf w → ∃ p : V, p ∉ G.leafSet ∧ G.Adj w p ∧
        ∀ z, G.Adj w z → z = p := fun w hw ↦ by
      obtain ⟨p, hwp, huniq⟩ := hw
      exact ⟨p, (hG.isTree.connected.isNonLeaf_of_adj_isLeaf h3 hwp.symm
        ⟨p, hwp, huniq⟩).not_isLeaf, hwp, huniq⟩
    let isLeaf : V → Bool := fun v ↦ decide (v ∈ G.leafSet)
    let idx : V → ℕ := fun v ↦
      if hv : v ∈ G.leafSet then (f ⟨(hleaf_adj v hv).choose, (hleaf_adj v hv).choose_spec.1⟩).val
      else (f ⟨v, hv⟩).val
    refine ⟨m, idx, isLeaf, hm, fun v ↦ ?_, fun u v hu hv heq ↦ ?_, fun u v _ ↦ ?_⟩
    · by_cases hv : v ∈ G.leafSet
      · simp only [idx, hv, ↓reduceDIte]; exact (f _).isLt
      · simp only [idx, hv, ↓reduceDIte]; exact (f _).isLt
    · have hu' : u ∉ G.leafSet := fun h ↦ by
        have htrue : isLeaf u = true := decide_eq_true h
        rw [htrue] at hu; exact Bool.false_ne_true hu.symm
      have hv' : v ∉ G.leafSet := fun h ↦ by
        have htrue : isLeaf v = true := decide_eq_true h
        rw [htrue] at hv; exact Bool.false_ne_true hv.symm
      simp only [idx, hu', hv', ↓reduceDIte] at heq
      exact congrArg Subtype.val (f.injective (Fin.ext heq))
    · by_cases hu : u ∈ G.leafSet <;> by_cases hv : v ∈ G.leafSet
      · have hlu : isLeaf u = true := decide_eq_true hu
        have hlv : isLeaf v = true := decide_eq_true hv
        rw [hlu, hlv]
        simp only [Bool.true_eq_false, false_and, ne_eq, not_true_eq_false, or_self, iff_false]
        exact hG.isTree.connected.not_adj_of_isLeaf_of_isLeaf h3 hu hv
      · have hlu : isLeaf u = true := decide_eq_true hu
        have hlv : isLeaf v = false := decide_eq_false hv
        rw [hlu, hlv]
        simp only [Bool.true_eq_false, false_and, ne_eq, not_false_eq_true, true_and, false_or]
        have hsp := (hleaf_adj u hu).choose_spec
        simp only [idx, hu, hv, ↓reduceDIte]
        constructor
        · intro huv_adj
          have heq_p : v = (hleaf_adj u hu).choose := hsp.2.2 v huv_adj
          simp [heq_p]
        · intro heq_idx
          have heq_sub : (⟨(hleaf_adj u hu).choose, hsp.1⟩ : (G.leafSetᶜ : Set V)) = ⟨v, hv⟩ :=
            f.injective (Fin.ext heq_idx)
          have heq_p : (hleaf_adj u hu).choose = v := congrArg Subtype.val heq_sub
          exact heq_p ▸ hsp.2.1
      · have hlu : isLeaf u = false := decide_eq_false hu
        have hlv : isLeaf v = true := decide_eq_true hv
        rw [hlu, hlv]
        simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, ne_eq, not_false_eq_true,
          true_and, false_or]
        have hsp := (hleaf_adj v hv).choose_spec
        simp only [idx, hu, hv, ↓reduceDIte]
        constructor
        · intro huv_adj
          have heq_p : u = (hleaf_adj v hv).choose := hsp.2.2 u huv_adj.symm
          simp [heq_p]
        · intro heq_idx
          have heq_sub : (⟨u, hu⟩ : (G.leafSetᶜ : Set V)) = ⟨(hleaf_adj v hv).choose, hsp.1⟩ :=
            f.injective (Fin.ext heq_idx)
          have heq_p : u = (hleaf_adj v hv).choose := congrArg Subtype.val heq_sub
          exact heq_p ▸ hsp.2.1.symm
      · have hlu : isLeaf u = false := decide_eq_false hu
        have hlv : isLeaf v = false := decide_eq_false hv
        rw [hlu, hlv]
        simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
        simp only [idx, hu, hv, ↓reduceDIte]
        exact f.adj_iff_of_pathGraph ⟨u, hu⟩ ⟨v, hv⟩
  · have hpos : 0 < Nat.card V :=
      Nat.card_pos_iff.mpr ⟨hG.isTree.connected.nonempty, inferInstance⟩
    let _ := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card] at h3 hpos
    rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2) with h1 | h2
    · let e := Fintype.equivFinOfCardEq h1
      refine ⟨1, fun v ↦ (e v).val, fun _ ↦ false, le_rfl, fun v ↦ (e v).isLt,
        fun u v _ _ heq ↦ e.injective (Fin.ext heq), fun u v huv ↦ by
        exfalso; exact huv (e.injective (Subsingleton.elim (e u) (e v)))⟩
    · let e := Fintype.equivFinOfCardEq h2
      have hadj_ne : ∀ u v : V, u ≠ v → G.Adj u v := fun u v huv ↦ by
        obtain ⟨q, _⟩ := hG.isTree.connected.exists_isPath u v
        cases q with
        | nil => exact absurd rfl huv
        | @cons _ w _ huw _ =>
          have hwe : w = v := by
            by_contra hwv
            have hlt : ({u, v, w} : Finset V).card ≤ 2 := (Finset.card_le_univ _).trans_eq h2
            rw [Finset.card_insert_of_notMem (by simp [huv, G.ne_of_adj huw]),
              Finset.card_pair (Ne.symm hwv)] at hlt
            omega
          exact hwe ▸ huw
      refine ⟨2, fun v ↦ (e v).val, fun _ ↦ false, by omega, fun v ↦ (e v).isLt,
        fun u v _ _ heq ↦ e.injective (Fin.ext heq), fun u v huv ↦ ?_⟩
      simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
      have hne_val : (e u).val ≠ (e v).val := fun h ↦ huv (e.injective (Fin.ext h))
      have hu_lt := (e u).isLt
      have hv_lt := (e v).isLt
      exact iff_of_true (hadj_ne u v huv) (by omega)

/-- Every finite caterpillar forest `G` admits a global spine-and-leaf labeling `(idx, isLeaf)` with
`1 ≤ idx v` for all `v`, injective spine indices, and exact adjacency matching `G` across all
components. -/
theorem IsCaterpillarForest.exists_spine_labeling [Finite V] {G : SimpleGraph V}
    (hG : G.IsCaterpillarForest) :
    ∃ (idx : V → ℕ) (isLeaf : V → Bool), (∀ v, 1 ≤ idx v) ∧
      (∀ u v, isLeaf u = false → isLeaf v = false → idx u = idx v → u = v) ∧
      (∀ u v, u ≠ v → (G.Adj u v ↔
        (isLeaf u = false ∧ isLeaf v = false ∧ (idx u + 1 = idx v ∨ idx v + 1 = idx u)) ∨
        (isLeaf u ≠ isLeaf v ∧ idx u = idx v))) := by
  classical
  let _ := Fintype.ofFinite V
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk Quot.mk_surjective
  let _ := Fintype.ofFinite G.ConnectedComponent
  let r := Fintype.card G.ConnectedComponent
  let cEquiv : Fin r ≃ G.ConnectedComponent := (Fintype.equivFin G.ConnectedComponent).symm
  have hcomp_cat : ∀ j : Fin r, (G.induce (cEquiv j).supp).IsCaterpillar := fun j ↦
    ⟨⟨(cEquiv j).connected_toSimpleGraph, hG.isAcyclic.induce _⟩, hG.induce _⟩
  choose m idx_c isLeaf_c hm_pos hidx_lt hsp_inj hadj_c using
    fun j : Fin r ↦ (hcomp_cat j).exists_spine_labeling
  let offset : Fin r → ℕ := fun j ↦ 1 + ∑ l : Fin r, if l < j then m l + 1 else 0
  have hoffset_pos : ∀ j : Fin r, 1 ≤ offset j := fun j ↦ by simp [offset]
  have hoffset_sep : ∀ {j₁ j₂ : Fin r}, j₁ < j₂ → offset j₁ + m j₁ + 1 ≤ offset j₂ := by
    intro j₁ j₂ hj
    have hle : (∑ l : Fin r, if l < j₁ then m l + 1 else 0) + (m j₁ + 1) ≤
        ∑ l : Fin r, if l < j₂ then m l + 1 else 0 := by
      have hterm : ∑ l : Fin r, (if l = j₁ then m l + 1 else 0) = m j₁ + 1 := by simp
      rw [← hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      by_cases h2 : l = j₁
      · subst h2
        simp only [lt_irrefl, hj, ↓reduceIte]
        omega
      · by_cases h1 : l < j₁ <;> by_cases h3 : l < j₂ <;> simp only [h1, h2, h3, ↓reduceIte]
        · omega
        · exact absurd (lt_trans h1 hj) h3
        · omega
        · omega
    dsimp [offset]
    omega
  let compOf : V → Fin r := fun v ↦ cEquiv.symm (G.connectedComponentMk v)
  have hmem_comp : ∀ v : V, v ∈ (cEquiv (compOf v)).supp := fun v ↦ by
    rw [cEquiv.apply_symm_apply]
    exact ConnectedComponent.connectedComponentMk_mem
  let idx : V → ℕ := fun v ↦ offset (compOf v) + idx_c (compOf v) ⟨v, hmem_comp v⟩
  let isLeaf : V → Bool := fun v ↦ isLeaf_c (compOf v) ⟨v, hmem_comp v⟩
  have hsupp_eq : ∀ {j₁ j₂ : Fin r} (hj : j₁ = j₂) (x : V)
      (hx₁ : x ∈ (cEquiv j₁).supp) (hx₂ : x ∈ (cEquiv j₂).supp),
      isLeaf_c j₁ ⟨x, hx₁⟩ = isLeaf_c j₂ ⟨x, hx₂⟩ ∧
        idx_c j₁ ⟨x, hx₁⟩ = idx_c j₂ ⟨x, hx₂⟩ := fun hj x hx₁ hx₂ ↦ by
    subst hj; exact ⟨rfl, rfl⟩
  refine ⟨idx, isLeaf, fun v ↦ le_trans (hoffset_pos _) (Nat.le_add_right _ _),
    fun u v hu hv heq ↦ ?_, fun u v huv ↦ ?_⟩
  · by_cases hcomp : compOf u = compOf v
    · have hc_eq : cEquiv (compOf u) = cEquiv (compOf v) := congrArg cEquiv hcomp
      let u' : (cEquiv (compOf u)).supp := ⟨u, hmem_comp u⟩
      let v' : (cEquiv (compOf u)).supp := ⟨v, hc_eq ▸ hmem_comp v⟩
      have hpair := hsupp_eq hcomp v (hc_eq ▸ hmem_comp v) (hmem_comp v)
      have hu'_l : isLeaf_c (compOf u) u' = false := hu
      have hv'_l : isLeaf_c (compOf u) v' = false := hpair.1.trans hv
      have heq_idx : idx_c (compOf u) u' = idx_c (compOf u) v' := by
        have hoff : offset (compOf u) = offset (compOf v) := congrArg offset hcomp
        have hidx_v : idx_c (compOf u) v' = idx_c (compOf v) ⟨v, hmem_comp v⟩ := hpair.2
        dsimp only [idx] at heq
        dsimp only [u']
        omega
      exact congrArg Subtype.val (hsp_inj (compOf u) u' v' hu'_l hv'_l heq_idx)
    · exfalso
      rcases lt_or_gt_of_ne hcomp with hlt | hgt
      · have hsep := hoffset_sep hlt
        have h1 := hidx_lt (compOf u) ⟨u, hmem_comp u⟩
        dsimp [idx] at heq
        omega
      · have hsep := hoffset_sep hgt
        have h2 := hidx_lt (compOf v) ⟨v, hmem_comp v⟩
        dsimp [idx] at heq
        omega
  · by_cases hcomp : compOf u = compOf v
    · have hc_eq : cEquiv (compOf u) = cEquiv (compOf v) := congrArg cEquiv hcomp
      let u' : (cEquiv (compOf u)).supp := ⟨u, hmem_comp u⟩
      let v' : (cEquiv (compOf u)).supp := ⟨v, hc_eq ▸ hmem_comp v⟩
      have hne' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
      have hpair := hsupp_eq hcomp v (hc_eq ▸ hmem_comp v) (hmem_comp v)
      have hoff : offset (compOf u) = offset (compOf v) := congrArg offset hcomp
      have hleaf_u : isLeaf u = isLeaf_c (compOf u) u' := rfl
      have hleaf_v : isLeaf v = isLeaf_c (compOf u) v' := hpair.1.symm
      have hidx_u : idx u = offset (compOf u) + idx_c (compOf u) u' := rfl
      have hidx_v : idx v = offset (compOf u) + idx_c (compOf u) v' := by
        dsimp only [idx]
        rw [← hpair.2, ← hoff]
      have hsub := hadj_c (compOf u) u' v' hne'
      change G.Adj u v ↔ _ at hsub
      rw [hsub, hleaf_u, hleaf_v, hidx_u, hidx_v]
      simp only [Nat.add_assoc, Nat.add_left_cancel_iff]
    · have hnadj : ¬ G.Adj u v := fun hadj ↦ hcomp (congrArg cEquiv.symm (by
        rw [ConnectedComponent.connectedComponentMk_eq_of_adj hadj]))
      refine iff_of_false hnadj ?_
      rcases lt_or_gt_of_ne hcomp with hlt | hgt
      · have hsep := hoffset_sep hlt
        have h1 := hidx_lt (compOf u) ⟨u, hmem_comp u⟩
        dsimp [idx]
        omega
      · have hsep := hoffset_sep hgt
        have h2 := hidx_lt (compOf v) ⟨v, hmem_comp v⟩
        dsimp [idx]
        omega

end SimpleGraph
