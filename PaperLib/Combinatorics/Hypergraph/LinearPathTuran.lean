module

public import PaperLib.Combinatorics.Hypergraph.CopyPacking
public import PaperLib.Combinatorics.Hypergraph.Linear
public import PaperLib.Combinatorics.Hypergraph.LinearTuran
public import PaperLib.Combinatorics.Hypergraph.LooseForest
public import PaperLib.Combinatorics.Hypergraph.Saturation

/-!
# Loose Stars, Loose Cycle Connectedness, and the Győri–Salia Conjecture

This module extends `TauCeti.UniformHypergraph` with the canonical `r`-uniform loose stars
`TauCeti.UniformHypergraph.looseStarUniform`, proves connectedness of the canonical loose cycles
`TauCeti.UniformHypergraph.looseCycle` (`PaperLib.Combinatorics.Hypergraph.Saturation`),
provides base-case sharpness witnesses for `TauCeti.UniformHypergraph.linearExtremalNumber`, and
formalizes the Győri–Salia linear path Turán conjecture
(`TauCeti.UniformHypergraph.LinearPathTuranConjecture`).

## Main declarations

- `TauCeti.UniformHypergraph.looseStarEdge`, `TauCeti.UniformHypergraph.looseStarUniform`,
  `TauCeti.UniformHypergraph.card_looseStarEdge`, `TauCeti.UniformHypergraph.mem_looseStarEdge_iff`,
  `TauCeti.UniformHypergraph.looseStarEdge_injective`,
  `TauCeti.UniformHypergraph.mem_edges_looseStarUniform_iff`,
  `TauCeti.UniformHypergraph.card_edges_looseStarUniform`,
  `TauCeti.UniformHypergraph.isLinear_looseStarUniform`,
  `TauCeti.UniformHypergraph.isConnected_looseStarUniform`,
  `TauCeti.UniformHypergraph.looseStarUniform_two_isIso_loosePath_two`
- `TauCeti.UniformHypergraph.isConnected_looseCycle`
- `TauCeti.UniformHypergraph.exists_isLinear_and_not_isLinear_uniform_three`,
  `TauCeti.UniformHypergraph.linearExtremalNumber_loosePath_three_one`
- `TauCeti.UniformHypergraph.LinearPathTuranConjecture`,
  `TauCeti.UniformHypergraph.linearPathTuranConjecture_def`,
  `TauCeti.UniformHypergraph.linearPathTuranConjecture_iff`,
  `TauCeti.UniformHypergraph.LinearPathTuranConjecture.bound_of_fintype`

## References

* Chaoliang Tang, Hehui Wu, Junchi Zhang, *The linear Turán number of the 3-graph $P_5$*,
  arXiv:2601.19068 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Canonical Loose Stars and Loose Cycle Connectedness -/

section StarsAndCycles

private def looseStarVertex (r k : ℕ) (j : Fin k) : Fin r ↪ Fin (1 + (r - 1) * k) where
  toFun i :=
    if hi0 : i.val = 0 then
      ⟨0, by omega⟩
    else
      ⟨1 + (r - 1) * j.val + (i.val - 1), by
        have hj : j.val + 1 ≤ k := j.isLt
        have hi : i.val < r := i.isLt
        have hmul : (r - 1) * j.val + (r - 1) = (r - 1) * (j.val + 1) := by ring
        have hle : (r - 1) * (j.val + 1) ≤ (r - 1) * k := Nat.mul_le_mul_left _ hj
        omega⟩
  inj' a b hab := by
    have hv := congrArg Fin.val hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp only [ha, hb, ↓reduceDIte] at hv
    · exact Fin.ext (ha.trans hb.symm)
    · omega
    · omega
    · exact Fin.ext (by omega)

private lemma looseStarVertex_val (r k : ℕ) (j : Fin k) (i : Fin r) :
    (looseStarVertex r k j i).val =
      if i.val = 0 then 0 else 1 + (r - 1) * j.val + (i.val - 1) := by
  change (if hi0 : i.val =
      0 then (⟨0, _⟩ : Fin _) else ⟨1 + (r - 1) * j.val + (i.val - 1), _⟩).val = _
  split_ifs <;> rfl

/-- The `j`-th hyperedge `{0} ∪ {1 + (r - 1) * j, ..., (r - 1) * (j + 1)}` of the canonical
`r`-uniform loose star `looseStarUniform r k`. -/
def looseStarEdge (r k : ℕ) (j : Fin k) : Finset (Fin (1 + (r - 1) * k)) :=
  Finset.univ.map (looseStarVertex r k j)

@[simp]
theorem card_looseStarEdge (r k : ℕ) (j : Fin k) : #(looseStarEdge r k j) = r := by
  rw [looseStarEdge, card_map, card_univ, Fintype.card_fin]

@[simp, grind =]
theorem mem_looseStarEdge_iff {r k : ℕ} (hr : 1 ≤ r) {j : Fin k} {v : Fin (1 + (r - 1) * k)} :
    v ∈ looseStarEdge r k j ↔
      v.val = 0 ∨ (1 + (r - 1) * j.val ≤ v.val ∧ v.val < 1 + (r - 1) * j.val + (r - 1)) := by
  rw [looseStarEdge, mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    have hv := (looseStarVertex_val r k j i).symm.trans (congrArg Fin.val hi)
    have := i.isLt
    split_ifs at hv with hi0
    · exact Or.inl hv.symm
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (hv0 | ⟨h1, h2⟩)
    · refine ⟨⟨0, by omega⟩, mem_univ _, Fin.ext ?_⟩
      rw [looseStarVertex_val]; simp [hv0]
    · refine ⟨⟨v.val - (1 + (r - 1) * j.val) + 1, by omega⟩, mem_univ _, Fin.ext ?_⟩
      rw [looseStarVertex_val]
      have hne : v.val - (1 + (r - 1) * j.val) + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      omega

/-- Distinct hyperedge indices of `looseStarUniform r k` map to distinct hyperedges whenever
`2 ≤ r`. -/
theorem looseStarEdge_injective {r k : ℕ} (hr : 2 ≤ r) :
    Function.Injective (looseStarEdge r k) := by
  intro j₁ j₂ heq
  by_contra hne
  have hj1 : 1 ≤ r := by omega
  have hv_mem : (⟨1 + (r - 1) * j₁.val, by
      have : (r - 1) * j₁.val + (r - 1) = (r - 1) * (j₁.val + 1) := by ring
      have : (r - 1) * (j₁.val + 1) ≤ (r - 1) * k := Nat.mul_le_mul_left _ j₁.isLt
      omega⟩ : Fin (1 + (r - 1) * k)) ∈ looseStarEdge r k j₁ :=
    (mem_looseStarEdge_iff hj1).mpr (Or.inr ⟨le_rfl, by dsimp; omega⟩)
  rw [heq, mem_looseStarEdge_iff hj1] at hv_mem
  rcases hv_mem with hv0 | ⟨h1, h2⟩
  · dsimp at hv0; omega
  · dsimp at h1 h2
    have hne_val : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hne
    rcases Nat.lt_or_gt.mp hne_val with hlt | hgt
    · have : (r - 1) * (j₁.val + 1) ≤ (r - 1) * j₂.val := Nat.mul_le_mul_left _ hlt
      have : (r - 1) * j₁.val + (r - 1) = (r - 1) * (j₁.val + 1) := by ring
      omega
    · have : (r - 1) * (j₂.val + 1) ≤ (r - 1) * j₁.val := Nat.mul_le_mul_left _ hgt
      have : (r - 1) * j₂.val + (r - 1) = (r - 1) * (j₂.val + 1) := by ring
      omega

/-- The canonical `k`-edge `r`-uniform **loose star** `S_k^{(r)}` on `Fin (1 + (r - 1) * k)`,
centered at vertex `0`. -/
def looseStarUniform (r k : ℕ) : UniformHypergraph r (Fin (1 + (r - 1) * k)) where
  edges := Finset.univ.image (looseStarEdge r k)
  edge_card _ he := by
    rcases mem_image.mp he with ⟨j, _, rfl⟩
    exact card_looseStarEdge r k j

/-- Definitional unfolding of `(looseStarUniform r k).edges`. -/
lemma looseStarUniform_def (r k : ℕ) :
    (looseStarUniform r k).edges = Finset.univ.image (looseStarEdge r k) := by rfl

@[simp, grind =]
theorem mem_edges_looseStarUniform_iff {r k : ℕ} {e : Finset (Fin (1 + (r - 1) * k))} :
    e ∈ (looseStarUniform r k).edges ↔ ∃ j : Fin k, looseStarEdge r k j = e := by
  simp [looseStarUniform_def]

@[simp]
theorem card_edges_looseStarUniform {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    #(looseStarUniform r k).edges = k := by
  rw [looseStarUniform_def, card_image_of_injective _ (looseStarEdge_injective hr), card_univ,
    Fintype.card_fin]

/-- For `2 ≤ r` and any `k : ℕ`, the canonical loose star `looseStarUniform r k` is linear. -/
theorem isLinear_looseStarUniform {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (looseStarUniform r k).IsLinear := by
  have hr1 : 1 ≤ r := by omega
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_edges_looseStarUniform_iff.mp he₁ with ⟨j₁, rfl⟩
  rcases mem_edges_looseStarUniform_iff.mp he₂ with ⟨j₂, rfl⟩
  have hj_ne : j₁.val ≠ j₂.val := fun h ↦ hne (congrArg _ (Fin.ext h))
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  have hx0 : x.val = 0 := by
    rcases (mem_looseStarEdge_iff hr1).mp (mem_inter.mp hx).1 with hx0 | ⟨hx1, hx2⟩
    · exact hx0
    · rcases (mem_looseStarEdge_iff hr1).mp (mem_inter.mp hx).2 with hx0 | ⟨hx1', hx2'⟩
      · exact hx0
      · exfalso
        rcases Nat.lt_or_gt.mp hj_ne with hlt | hgt
        · have : (r - 1) * (j₁.val + 1) ≤ (r - 1) * j₂.val := Nat.mul_le_mul_left _ hlt
          have : (r - 1) * j₁.val + (r - 1) = (r - 1) * (j₁.val + 1) := by ring
          omega
        · have : (r - 1) * (j₂.val + 1) ≤ (r - 1) * j₁.val := Nat.mul_le_mul_left _ hgt
          have : (r - 1) * j₂.val + (r - 1) = (r - 1) * (j₂.val + 1) := by ring
          omega
  have hy0 : y.val = 0 := by
    rcases (mem_looseStarEdge_iff hr1).mp (mem_inter.mp hy).1 with hy0 | ⟨hy1, hy2⟩
    · exact hy0
    · rcases (mem_looseStarEdge_iff hr1).mp (mem_inter.mp hy).2 with hy0 | ⟨hy1', hy2'⟩
      · exact hy0
      · exfalso
        rcases Nat.lt_or_gt.mp hj_ne with hlt | hgt
        · have : (r - 1) * (j₁.val + 1) ≤ (r - 1) * j₂.val := Nat.mul_le_mul_left _ hlt
          have : (r - 1) * j₁.val + (r - 1) = (r - 1) * (j₁.val + 1) := by ring
          omega
        · have : (r - 1) * (j₂.val + 1) ≤ (r - 1) * j₁.val := Nat.mul_le_mul_left _ hgt
          have : (r - 1) * j₂.val + (r - 1) = (r - 1) * (j₂.val + 1) := by ring
          omega
  exact Fin.ext (hx0.trans hy0.symm)

/-- For `2 ≤ r` and any `k : ℕ`, `(looseStarUniform r k).toHypergraph` is connected. -/
theorem isConnected_looseStarUniform {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (looseStarUniform r k).toHypergraph.IsConnected := by
  have hr1 : 1 ≤ r := by omega
  let v0 : Fin (1 + (r - 1) * k) := ⟨0, by omega⟩
  have hv0_mem : v0 ∈ (looseStarUniform r k).toHypergraph.vertexSet := by simp
  have hreach0 : ∀ v : Fin (1 + (r - 1) * k),
      (looseStarUniform r k).toHypergraph.VertReachable v0 v := fun v ↦ by
    by_cases hv : v.val = 0
    · have hveq : v = v0 := Fin.ext hv
      rw [hveq]; exact Hypergraph.VertReachable.refl hv0_mem
    · let vn : ℕ := v.val
      have hvn_ne : vn ≠ 0 := hv
      have hvn_lt : vn < 1 + (r - 1) * k := v.isLt
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0'] at hvn_lt
        omega
      let q := (vn - 1) / (r - 1)
      have hq_lt : q < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        have hlt : vn - 1 < (r - 1) * k := by omega
        rwa [mul_comm] at hlt)
      let j : Fin k := ⟨q, hq_lt⟩
      have he : ((looseStarEdge r k j : Finset _) : Set _) ∈
          (looseStarUniform r k).toHypergraph.edgeSet :=
        coe_mem_toHypergraph_edgeSet.mpr (mem_edges_looseStarUniform_iff.mpr ⟨j, rfl⟩)
      have hv0_in : v0 ∈ looseStarEdge r k j := (mem_looseStarEdge_iff hr1).mpr (Or.inl rfl)
      have hv_in : v ∈ looseStarEdge r k j := by
        rw [mem_looseStarEdge_iff hr1]
        right
        have hdiv := Nat.div_add_mod (vn - 1) (r - 1)
        have hmod := Nat.mod_lt (vn - 1) (by omega : 0 < r - 1)
        dsimp only [j, q, vn] at hdiv hmod ⊢
        omega
      exact Hypergraph.VertReachable.of_mem_edgeSet he hv0_in hv_in
  exact ⟨⟨v0, hv0_mem⟩, fun u _ v _ ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- A `2`-edge loose star `S_2^{(r)}` (`2 ≤ r`) is isomorphic to the `2`-edge loose path
`P_2^{(r)}`. -/
theorem looseStarUniform_two_isIso_loosePath_two {r : ℕ} (hr : 2 ≤ r) :
    (looseStarUniform r 2).IsIso (loosePath r 2) := by
  have hr1 : 1 ≤ r := by omega
  -- Swap `0` (center of star) with `r - 1` (shared vertex of `loosePath r 2`).
  let c0 : Fin (1 + (r - 1) * 2) := ⟨0, by omega⟩
  let cm : Fin (1 + (r - 1) * 2) := ⟨r - 1, by omega⟩
  let φ : Fin (1 + (r - 1) * 2) ≃ Fin (1 + (r - 1) * 2) := Equiv.swap c0 cm
  have he0 : (looseStarEdge r 2 ⟨0, by decide⟩).map φ.toEmbedding =
      loosePathEdge r 2 ⟨0, by decide⟩ := by
    ext x
    rw [mem_map_equiv, mem_loosePathEdge_iff, mem_looseStarEdge_iff hr1]
    simp only [φ, Equiv.symm_swap]
    by_cases hx0 : x = c0
    · subst hx0; rw [Equiv.swap_apply_left]; dsimp [c0, cm]; omega
    · by_cases hxm : x = cm
      · subst hxm; rw [Equiv.swap_apply_right]; dsimp [c0, cm]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hx0 hxm]
        have hx0' : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have hxm' : x.val ≠ r - 1 := fun h ↦ hxm (Fin.ext h)
        omega
  have he1 : (looseStarEdge r 2 ⟨1, by decide⟩).map φ.toEmbedding =
      loosePathEdge r 2 ⟨1, by decide⟩ := by
    ext x
    rw [mem_map_equiv, mem_loosePathEdge_iff, mem_looseStarEdge_iff hr1]
    simp only [φ, Equiv.symm_swap]
    by_cases hx0 : x = c0
    · subst hx0; rw [Equiv.swap_apply_left]; dsimp [c0, cm]; omega
    · by_cases hxm : x = cm
      · subst hxm; rw [Equiv.swap_apply_right]; dsimp [c0, cm]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hx0 hxm]
        have hx0' : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have hxm' : x.val ≠ r - 1 := fun h ↦ hxm (Fin.ext h)
        have := x.isLt
        omega
  refine isIso_iff.mpr ⟨⟨φ, fun e _ ↦ ?_⟩⟩
  constructor
  · intro he
    rcases mem_edges_looseStarUniform_iff.mp he with ⟨j, rfl⟩
    fin_cases j
    · rw [he0]; exact mem_edges_loosePath_iff.mpr ⟨⟨0, by decide⟩, rfl⟩
    · rw [he1]; exact mem_edges_loosePath_iff.mpr ⟨⟨1, by decide⟩, rfl⟩
  · intro he
    rcases mem_edges_loosePath_iff.mp he with ⟨j, hj⟩
    fin_cases j
    · rw [← he0] at hj
      exact (Finset.map_injective φ.toEmbedding hj) ▸
        mem_edges_looseStarUniform_iff.mpr ⟨⟨0, by decide⟩, rfl⟩
    · rw [← he1] at hj
      exact (Finset.map_injective φ.toEmbedding hj) ▸
        mem_edges_looseStarUniform_iff.mpr ⟨⟨1, by decide⟩, rfl⟩

/-- For `2 ≤ k` and `2 ≤ l`, the canonical `l`-edge `k`-uniform loose cycle
`(looseCycle k l).toHypergraph` is connected. -/
theorem isConnected_looseCycle {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    (looseCycle k l).toHypergraph.IsConnected := by
  have hkl : k ≤ l * (k - 1) := by
    have h2 : k ≤ 2 * (k - 1) := by omega
    exact h2.trans (Nat.mul_le_mul_right _ hl)
  have hpos : 0 < l * (k - 1) := lt_of_lt_of_le (by omega) hkl
  let v0 : Fin (l * (k - 1)) := ⟨0, hpos⟩
  have hv0_mem : v0 ∈ (looseCycle k l).toHypergraph.vertexSet := by simp
  have hmul_lt : ∀ x, x < l → (k - 1) * x < l * (k - 1) := fun x hx ↦ by
    rw [Nat.mul_comm]
    exact (Nat.mul_lt_mul_right (by omega : 0 < k - 1)).mpr hx
  have hbase : ∀ m : ℕ, (hm : m < l) →
      (looseCycle k l).toHypergraph.VertReachable v0
        ⟨(k - 1) * m, hmul_lt m hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Hypergraph.VertReachable.refl hv0_mem
    | succ m ih =>
      intro hm
      have he : ((overlappingCycleEdge k 1 l m : Finset _) : Set _) ∈
          (looseCycle k l).toHypergraph.edgeSet :=
        coe_mem_toHypergraph_edgeSet.mpr (mem_looseCycle_edges_iff.mpr ⟨hkl, m, by omega, rfl⟩)
      have ha : (⟨(k - 1) * m, hmul_lt m (by omega)⟩ : Fin (l * (k - 1))) ∈
          overlappingCycleEdge k 1 l m :=
        mem_overlappingCycleEdge_iff.mpr ⟨0, by omega, by
          rw [add_zero]
          exact Nat.mod_eq_of_lt (hmul_lt m (by omega))⟩
      have hb : (⟨(k - 1) * (m + 1), hmul_lt (m + 1) hm⟩ : Fin (l * (k - 1))) ∈
          overlappingCycleEdge k 1 l m :=
        mem_overlappingCycleEdge_iff.mpr ⟨k - 1, by omega, by
          have hmul : (k - 1) * m + (k - 1) = (k - 1) * (m + 1) := by ring
          rw [hmul]
          exact Nat.mod_eq_of_lt (hmul_lt (m + 1) hm)⟩
      exact (ih (by omega)).trans (Hypergraph.VertReachable.of_mem_edgeSet he ha hb)
  have hreach0 : ∀ v : Fin (l * (k - 1)),
      (looseCycle k l).toHypergraph.VertReachable v0 v := fun v ↦ by
    let vn : ℕ := v.val
    have hvn_lt : vn < l * (k - 1) := v.isLt
    let q := vn / (k - 1)
    have hq_lt : q < l := (Nat.div_lt_iff_lt_mul (by omega)).mpr hvn_lt
    have he : ((overlappingCycleEdge k 1 l q : Finset _) : Set _) ∈
        (looseCycle k l).toHypergraph.edgeSet :=
      coe_mem_toHypergraph_edgeSet.mpr (mem_looseCycle_edges_iff.mpr ⟨hkl, q, hq_lt, rfl⟩)
    have ha : (⟨(k - 1) * q, hmul_lt q hq_lt⟩ : Fin (l * (k - 1))) ∈
        overlappingCycleEdge k 1 l q :=
      mem_overlappingCycleEdge_iff.mpr ⟨0, by omega, by
        rw [add_zero]
        exact Nat.mod_eq_of_lt (hmul_lt q hq_lt)⟩
    have hv_in : v ∈ overlappingCycleEdge k 1 l q := by
      rw [mem_overlappingCycleEdge_iff]
      have hdiv := Nat.div_add_mod vn (k - 1)
      have hmod := Nat.mod_lt vn (by omega : 0 < k - 1)
      refine ⟨vn % (k - 1), by omega, ?_⟩
      change ((k - 1) * (vn / (k - 1)) + vn % (k - 1)) % (l * (k - 1)) = v.val
      rw [hdiv]
      exact Nat.mod_eq_of_lt hvn_lt
    exact (hbase q hq_lt).trans (Hypergraph.VertReachable.of_mem_edgeSet he ha hv_in)
  exact ⟨⟨v0, hv0_mem⟩, fun u _ v _ ↦ (hreach0 u).symm.trans (hreach0 v)⟩

end StarsAndCycles

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `TauCeti.UniformHypergraph.IsLinear` on `3`-uniform
hypergraphs: `loosePath 3 2` is linear with `2` edges, whereas two `3`-edges sharing `2` vertices
on `Fin 4` are not linear. -/
theorem exists_isLinear_and_not_isLinear_uniform_three :
    (loosePath 3 2).IsLinear ∧ #(loosePath 3 2).edges = 2 ∧
      ∃ H : UniformHypergraph 3 (Fin 4), #H.edges = 2 ∧ ¬ H.IsLinear := by
  refine ⟨isLinear_toHypergraph_iff.mp (isLooseHypertree_loosePath (by decide) 2).isLinear,
    card_edges_loosePath (by decide) 2, ?_⟩
  let e₁ : Finset (Fin 4) := {0, 1, 2}
  let e₂ : Finset (Fin 4) := {0, 1, 3}
  let H : UniformHypergraph 3 (Fin 4) :=
    { edges := {e₁, e₂}
      edge_card := fun e he ↦ by
        rcases mem_insert.mp he with rfl | he2
        · decide
        · rw [mem_singleton.mp he2]; decide }
  refine ⟨H, by decide, fun hlin ↦ ?_⟩
  have hne : e₁ ≠ e₂ := by decide
  have hinter : #(e₁ ∩ e₂) ≤ 1 :=
    isLinear_iff_card_inter_le_one.mp hlin (by simp [H]) (by simp [H]) hne
  have hcard2 : #(e₁ ∩ e₂) = 2 := by decide
  omega

/-- Exact evaluation witness: a `1`-edge `3`-uniform path embeds into every nonempty `3`-uniform
hypergraph, so `(loosePath 3 1).linearExtremalNumber n = 0` for all `n : ℕ`. -/
theorem linearExtremalNumber_loosePath_three_one (n : ℕ) :
    (loosePath 3 1).linearExtremalNumber n = 0 := by
  rw [linearExtremalNumber_def, linearTuranNumber_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦ ?_)
  rcases mem_linearFreeHypergraphs_iff.mp hG with ⟨hfree, _⟩
  rw [isFree_singletonFamily_iff] at hfree
  refine Nat.le_zero.mpr ?_
  by_contra hne
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  have he3 : #e = 3 := G.edge_card e he
  let ψ : Fin (1 + (3 - 1) * 1) ≃ ↥e :=
    (Fintype.equivFinOfCardEq (by simp [he3])).symm
  refine hfree (embeds_iff.mpr ⟨fun i ↦ (ψ i).val, isEmbed_iff.mpr
    ⟨fun _ _ h ↦ ψ.injective (Subtype.ext h), isHom_iff.mpr fun f hf ↦ ?_⟩⟩)
  rcases mem_edges_loosePath_iff.mp hf with ⟨j, rfl⟩
  have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hj0
  have hfull : loosePathEdge 3 1 ⟨0, by decide⟩ = univ := by
    ext x; simp only [mem_univ, iff_true]
    rw [mem_loosePathEdge_iff]
    exact ⟨Nat.zero_le _, by have := x.isLt; omega⟩
  rw [hfull]
  have himg : (univ : Finset (Fin 3)).image (fun i ↦ (ψ i).val) = e := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (ψ i).property, fun hv ↦ ⟨ψ.symm ⟨v, hv⟩, by simp⟩⟩
  rwa [himg]

end Witnesses

/-! ### 3. Győri–Salia Linear Path Turán Conjecture -/

section Conjecture

/-- **Győri–Salia Linear Path Turán Conjecture** (E. Győri and N. Salia, *Linear three-uniform
hypergraphs with no Berge path of given length*, J. Combin. Theory Ser. B **171** (2025), 36–48,
Conjecture 3.4): there exists a universal constant `c : ℝ` such that for every `k ≥ 5` and every
`n : ℕ`, every `P_k`-free linear `3`-uniform hypergraph on `n` vertices has at most
`(k / 3) * n + c * n` hyperedges. -/
def LinearPathTuranConjecture : Prop :=
  ∃ c : ℝ, ∀ ⦃k : ℕ⦄, 5 ≤ k → ∀ n : ℕ,
    ((loosePath 3 k).linearExtremalNumber n : ℝ) ≤ (k : ℝ) / 3 * (n : ℝ) + c * (n : ℝ)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.LinearPathTuranConjecture`. -/
lemma linearPathTuranConjecture_def :
    LinearPathTuranConjecture =
      (∃ c : ℝ, ∀ ⦃k : ℕ⦄, 5 ≤ k → ∀ n : ℕ,
        ((loosePath 3 k).linearExtremalNumber n : ℝ) ≤ (k : ℝ) / 3 * (n : ℝ) + c * (n : ℝ)) := by
  rfl

/-- Universal hypergraph formulation of `TauCeti.UniformHypergraph.LinearPathTuranConjecture`
across arbitrary finite vertex types `V : Type u`. -/
theorem linearPathTuranConjecture_iff.{u} :
    LinearPathTuranConjecture ↔
      ∃ c : ℝ, ∀ ⦃k : ℕ⦄, 5 ≤ k → ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : UniformHypergraph 3 V),
        G.IsLinear → ¬ (loosePath 3 k).Embeds G →
        (#G.edges : ℝ) ≤ (k : ℝ) / 3 * (Fintype.card V : ℝ) + c * (Fintype.card V : ℝ) := by
  rw [linearPathTuranConjecture_def]
  refine exists_congr fun c ↦ forall₂_congr fun k _ ↦ ⟨fun h V _ _ G hlin hfree ↦ ?_, fun h n ↦ ?_⟩
  · exact (Nat.cast_le.mpr (card_edges_le_linearExtremalNumber_of_fintype hfree hlin)).trans
      (h (Fintype.card V))
  · have hno_empty : ¬ (loosePath 3 k).Embeds (empty 3 (Fin n)) := fun hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have hmem := (isEmbed_iff.mp hf).2.image_mem
        (mem_edges_loosePath_iff.mpr ⟨⟨0, by omega⟩, rfl⟩)
      simp at hmem
    obtain ⟨G, hlin, hfree, hcard⟩ :=
      exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hno_empty
    let φ : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let G' := G.mapEquiv φ
    have hlin' : G'.IsLinear := (isLinear_mapEquiv φ G).mpr hlin
    have hfree' : ¬ (loosePath 3 k).Embeds G' := fun hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      exact hfree (((G.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.comp hf).embeds)
    simpa [G', card_edges_mapEquiv, hcard] using h G' hlin' hfree'

/-- Conditional universe-polymorphic bound under
`TauCeti.UniformHypergraph.LinearPathTuranConjecture`: for any universe `u` and finite vertex type
`V : Type u`, every `P_k`-free (`5 ≤ k`) linear `3`-uniform hypergraph `G` on `V` obeys
`#G.edges ≤ (k / 3) * |V| + c * |V|` for a universal constant `c`. -/
theorem LinearPathTuranConjecture.bound_of_fintype (h : LinearPathTuranConjecture) :
    ∃ c : ℝ, ∀ ⦃k : ℕ⦄, 5 ≤ k → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : UniformHypergraph 3 V),
      G.IsLinear → ¬ (loosePath 3 k).Embeds G →
      (#G.edges : ℝ) ≤ (k : ℝ) / 3 * (Fintype.card V : ℝ) + c * (Fintype.card V : ℝ) := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, fun k hk V _ _ G hlin hfree ↦
    (Nat.cast_le.mpr (card_edges_le_linearExtremalNumber_of_fintype hfree hlin)).trans
      (hc hk (Fintype.card V))⟩

end Conjecture

end TauCeti.UniformHypergraph
