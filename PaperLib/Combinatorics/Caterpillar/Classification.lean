module

public import PaperLib.Combinatorics.Caterpillar.Parameterized

/-!
# Classification of Finite Caterpillars as Parameterized Caterpillars

This module proves the representation theorem for finite caterpillars on arbitrary finite vertex
types (`SimpleGraph.IsCaterpillar.exists_iso_caterpillarGraph` and
`SimpleGraph.isCaterpillar_iff_exists_iso_caterpillarGraph`): a finite simple graph `G` is a
caterpillar (`SimpleGraph.IsCaterpillar`) if and only if there exist `r ≥ 1` and a pendant-leaf
profile `p : Fin r → ℕ` such that `G` is isomorphic to `SimpleGraph.caterpillarGraph p`.

## Main declarations

- `SimpleGraph.IsCaterpillar.exists_iso_caterpillarGraph`:
  every finite caterpillar `G` is isomorphic to `caterpillarGraph p` for some `1 ≤ r` and
  `p : Fin r → ℕ`.
- `SimpleGraph.isCaterpillar_iff_exists_iso_caterpillarGraph`:
  iff characterization of finite caterpillars as graphs isomorphic to `caterpillarGraph p`
  (`1 ≤ r`).

## References

* Arsen Hambardzumyan, Levon Muradyan, *On interval edge-colorings of planar graphs*,
  arXiv:2303.11466 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Function

section Classification

variable {V : Type*}

private lemma exists_iso_caterpillarGraph_of_card_eq_one [Finite V] {G : SimpleGraph V}
    (h1 : Nat.card V = 1) :
    ∃ (r : ℕ) (p : Fin r → ℕ), 1 ≤ r ∧ Nonempty (G ≃g caterpillarGraph p) := by
  let p : Fin 1 → ℕ := ![0]
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card V = 1 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have hsubV : Subsingleton V := ⟨fun a b ↦ (hv₀ a).trans (hv₀ b).symm⟩
  have hp0 : ∀ i : Fin 1, p i = 0 := fun i ↦ by fin_cases i; rfl
  have hsubC : Subsingleton (Fin 1 ⊕ (Σ i : Fin 1, Fin (p i))) :=
    ⟨by
      rintro (a | ⟨i, k⟩) (b | ⟨j, l⟩)
      · exact congrArg Sum.inl (Subsingleton.elim a b)
      · exact absurd (lt_of_lt_of_eq l.isLt (hp0 j)) (Nat.not_lt_zero _)
      · exact absurd (lt_of_lt_of_eq k.isLt (hp0 i)) (Nat.not_lt_zero _)
      · exact absurd (lt_of_lt_of_eq k.isLt (hp0 i)) (Nat.not_lt_zero _)⟩
  let e : V ≃ Fin 1 ⊕ (Σ i : Fin 1, Fin (p i)) :=
    { toFun := fun _ ↦ .inl 0
      invFun := fun _ ↦ v₀
      left_inv := fun x ↦ (hv₀ x).symm
      right_inv := fun y ↦ Subsingleton.elim _ y }
  refine ⟨1, p, le_rfl, ⟨e, fun {a b} ↦ ?_⟩⟩
  obtain rfl : a = b := Subsingleton.elim a b
  simp

private lemma exists_iso_caterpillarGraph_of_card_eq_two [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (h2 : Nat.card V = 2) :
    ∃ (r : ℕ) (p : Fin r → ℕ), 1 ≤ r ∧ Nonempty (G ≃g caterpillarGraph p) := by
  classical
  let p : Fin 1 → ℕ := ![1]
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : (Finset.univ : Finset V).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact h2
  obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hcard
  have hall : ∀ x : V, x = u ∨ x = v := fun x ↦ by
    have : x ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ x
    simpa using this
  have hadj : G.Adj u v := by
    obtain ⟨w⟩ := hG.preconnected u v
    cases w with
    | nil => exact (huv rfl).elim
    | @cons _ y _ huy _ =>
      have hy : y = v := (hall y).resolve_left (G.ne_of_adj huy).symm
      rwa [← hy]
  let e : V ≃ Fin 1 ⊕ (Σ i : Fin 1, Fin (p i)) :=
    { toFun := fun x ↦ if x = u then .inl 0 else .inr ⟨0, ⟨0, by simp [p]⟩⟩
      invFun
        | .inl _ => u
        | .inr _ => v
      left_inv := fun x ↦ by
        rcases hall x with rfl | rfl
        · simp
        · simp [huv.symm]
      right_inv := by
        rintro (i | ⟨i, k⟩)
        · simp [Subsingleton.elim i 0]
        · obtain rfl : i = 0 := Subsingleton.elim i 0
          have hk : k = ⟨0, by simp [p]⟩ := by
            ext
            have := k.isLt
            simp [p] at this
            omega
          rw [hk]
          simp [huv.symm] }
  refine ⟨1, p, le_rfl, ⟨e, fun {a b} ↦ ?_⟩⟩
  rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
  · simp [e]
  · simp [e, huv.symm, hadj]
  · simp [e, huv.symm, hadj.symm]
  · simp [e]

private lemma exists_iso_caterpillarGraph_of_three_le_card [Finite V] {G : SimpleGraph V}
    (hG : G.IsCaterpillar) (h3 : 3 ≤ Nat.card V) :
    ∃ (r : ℕ) (p : Fin r → ℕ), 1 ≤ r ∧ Nonempty (G ≃g caterpillarGraph p) := by
  classical
  obtain ⟨htree, ⟨f⟩⟩ :=
    (isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet G).mp hG
  set r : ℕ := G.leafSetᶜ.ncard
  have hr : 1 ≤ r := by
    obtain ⟨v, hv⟩ := htree.connected.exists_isNonLeaf h3
    have hv_mem : v ∈ G.leafSetᶜ := hv.not_isLeaf
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_mem⟩
  let p : Fin r → ℕ := fun i ↦ (G.leafNeighbors (f.symm i).val).ncard
  let eFiber : ∀ i : Fin r, (G.leafNeighbors (f.symm i).val : Set V) ≃ Fin (p i) := fun i ↦
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let φ : Fin r ⊕ (Σ i : Fin r, Fin (p i)) → V
    | .inl i => (f.symm i).val
    | .inr ⟨i, k⟩ => ((eFiber i).symm k).val
  have hφ_inj : Injective φ := by
    rintro (i | ⟨i, k⟩) (j | ⟨j, l⟩) h
    · dsimp [φ] at h
      exact congrArg Sum.inl (f.symm.injective (Subtype.ext h))
    · exfalso
      dsimp [φ] at h
      have hnl : ¬ G.IsLeaf (f.symm i).val := (f.symm i).property
      have hl : G.IsLeaf ((eFiber j).symm l).val := ((eFiber j).symm l).property.2
      exact hnl (h ▸ hl)
    · exfalso
      dsimp [φ] at h
      have hl : G.IsLeaf ((eFiber i).symm k).val := ((eFiber i).symm k).property.2
      have hnl : ¬ G.IsLeaf (f.symm j).val := (f.symm j).property
      exact hnl (h.symm ▸ hl)
    · dsimp [φ] at h
      have hl₁ : G.IsLeaf ((eFiber i).symm k).val := ((eFiber i).symm k).property.2
      have hadj₁ : G.Adj ((eFiber i).symm k).val (f.symm i).val :=
          ((eFiber i).symm k).property.1.symm
      have hadj₂ : G.Adj ((eFiber i).symm k).val (f.symm j).val := by
        rw [h]
        exact ((eFiber j).symm l).property.1.symm
      have hspine_eq : (f.symm i).val = (f.symm j).val := hl₁.eq_of_adj hadj₁ hadj₂
      have hij : i = j := f.symm.injective (Subtype.ext hspine_eq)
      subst hij
      have hk : k = l := (eFiber i).symm.injective (Subtype.ext h)
      rw [hk]
  have hφ_surj : Surjective φ := by
    intro v
    by_cases hv : G.IsLeaf v
    · obtain ⟨u, hvu, _⟩ := id hv
      have hu_nl : G.IsNonLeaf u := htree.connected.isNonLeaf_of_adj_isLeaf h3 hvu.symm hv
      let i : Fin r := f ⟨u, hu_nl.not_isLeaf⟩
      have hu_eq : (f.symm i).val = u := by
        change (f.symm (f ⟨u, hu_nl.not_isLeaf⟩)).val = u
        simp
      have hv_mem : v ∈ G.leafNeighbors (f.symm i).val := ⟨hu_eq ▸ hvu.symm, hv⟩
      let k : Fin (p i) := eFiber i ⟨v, hv_mem⟩
      refine ⟨.inr ⟨i, k⟩, ?_⟩
      change ((eFiber i).symm (eFiber i ⟨v, hv_mem⟩)).val = v
      simp
    · refine ⟨.inl (f ⟨v, hv⟩), ?_⟩
      change (f.symm (f ⟨v, hv⟩)).val = v
      simp
  let eEquiv : Fin r ⊕ (Σ i : Fin r, Fin (p i)) ≃ V :=
    Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have he_adj : ∀ a b : Fin r ⊕ (Σ i : Fin r, Fin (p i)),
      (caterpillarGraph p).Adj a b ↔ G.Adj (eEquiv a) (eEquiv b) := by
    intro a b
    change (caterpillarGraph p).Adj a b ↔ G.Adj (φ a) (φ b)
    rcases a with i | ⟨i, k⟩ <;> rcases b with j | ⟨j, l⟩
    · rw [caterpillarGraph_adj_inl_inl]
      change (pathGraph r).Adj i j ↔ G.Adj (f.symm i).val (f.symm j).val
      exact f.symm.map_adj_iff.symm
    · rw [caterpillarGraph_adj_inl_inr]
      change i = j ↔ G.Adj (f.symm i).val ((eFiber j).symm l).val
      refine ⟨fun hij ↦ hij ▸ ((eFiber j).symm l).property.1, fun hadj ↦ ?_⟩
      have hl : G.IsLeaf ((eFiber j).symm l).val := ((eFiber j).symm l).property.2
      have hspine_eq : (f.symm i).val = (f.symm j).val :=
        hl.eq_of_adj hadj.symm ((eFiber j).symm l).property.1.symm
      exact f.symm.injective (Subtype.ext hspine_eq)
    · rw [caterpillarGraph_adj_inr_inl]
      change i = j ↔ G.Adj ((eFiber i).symm k).val (f.symm j).val
      refine ⟨fun hij ↦ hij ▸ ((eFiber i).symm k).property.1.symm, fun hadj ↦ ?_⟩
      have hk : G.IsLeaf ((eFiber i).symm k).val := ((eFiber i).symm k).property.2
      have hspine_eq : (f.symm i).val = (f.symm j).val :=
        hk.eq_of_adj ((eFiber i).symm k).property.1.symm hadj
      exact f.symm.injective (Subtype.ext hspine_eq)
    · rw [caterpillarGraph_adj_inr_inr]
      simp only [false_iff]
      exact htree.connected.not_adj_of_isLeaf_of_isLeaf h3
        ((eFiber i).symm k).property.2 ((eFiber j).symm l).property.2
  let iso : caterpillarGraph p ≃g G := ⟨eEquiv, fun {a b} ↦ (he_adj a b).symm⟩
  exact ⟨r, p, hr, ⟨iso.symm⟩⟩

/-- **Classification of finite caterpillars**: every finite caterpillar `G`
(`SimpleGraph.IsCaterpillar`) is isomorphic to a parameterized caterpillar
`SimpleGraph.caterpillarGraph p` for some `1 ≤ r` and leaf profile `p : Fin r → ℕ`. -/
theorem IsCaterpillar.exists_iso_caterpillarGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsCaterpillar) :
    ∃ (r : ℕ) (p : Fin r → ℕ), 1 ≤ r ∧ Nonempty (G ≃g caterpillarGraph p) := by
  have : Nonempty V := hG.isTree.connected.nonempty
  have hpos : 0 < Nat.card V := Nat.card_pos
  rcases (by omega : Nat.card V = 1 ∨ Nat.card V = 2 ∨ 3 ≤ Nat.card V) with h1 | h2 | h3
  · exact exists_iso_caterpillarGraph_of_card_eq_one h1
  · exact exists_iso_caterpillarGraph_of_card_eq_two hG.isTree.connected h2
  · exact exists_iso_caterpillarGraph_of_three_le_card hG h3

/-- Characterization of finite caterpillars: a finite simple graph `G` is a caterpillar if and
only if it is isomorphic to `SimpleGraph.caterpillarGraph p` for some `1 ≤ r` and
`p : Fin r → ℕ`. -/
theorem isCaterpillar_iff_exists_iso_caterpillarGraph [Finite V] (G : SimpleGraph V) :
    G.IsCaterpillar ↔
      ∃ (r : ℕ) (p : Fin r → ℕ), 1 ≤ r ∧ Nonempty (G ≃g caterpillarGraph p) :=
  ⟨fun hG ↦ hG.exists_iso_caterpillarGraph,
    fun ⟨_, _, hr, ⟨e⟩⟩ ↦ e.isCaterpillar_iff.mpr (isCaterpillar_caterpillarGraph _ hr)⟩

end Classification

end SimpleGraph
