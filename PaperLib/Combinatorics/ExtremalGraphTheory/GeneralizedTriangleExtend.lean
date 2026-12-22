module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTriangle
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTriangleStability
public import PaperLib.Combinatorics.Hypergraph.TuranDensity

/-!
# Tripartite 3-Graphs and Vertex-Extendability of the Generalized Triangle

This module bridges `singleTuranNumber`/`singleTuranDensity` with
`extremalNumber`/`extremalDensity`, develops the structural API for tripartite 3-uniform
hypergraphs (`IsTripartite3`), and proves vertex-extendability of `generalizedTriangle` (`F_5`)
with respect to tripartitions (following Liu–Mubayi–Reiher 2023):

1. **Bridge and tripartite 3-graphs**:
   `singleTuranNumber_eq_extremalNumber`, `singleTuranDensity_eq_extremalDensity`,
   `singleTuranDensity_generalizedTriangle`, `IsTripartite3`,
   `not_embeds_generalizedTriangle_of_isTripartite3`,
   `card_edges_le_balancedTripartiteCount_of_isTripartite3`, and
   `isIso_balancedTripartite3_of_isTripartite3_card_edges_eq`.
2. **Vertex-extendability of `F_5`**:
   `isTripartite3_of_induce_erase_isTripartite3_minDegree_ge` and its quantitative threshold form
   `isTripartite3_of_induce_erase_isTripartite3_minDegree_ge_threshold`.
3. **Non-vacuity witnesses**:
   positive and negative witnesses for `IsTripartite3` on `Fin 6`.

## Main declarations

- `TauCeti.UniformHypergraph.singleTuranNumber_eq_extremalNumber`,
  `singleTuranDensity_eq_extremalDensity`, `singleTuranDensity_generalizedTriangle`
- `TauCeti.UniformHypergraph.IsTripartite3`, `isTripartite3_def`, `isTripartite3_iff`,
  `isTripartite3_congr`, `isTripartite3_balancedTripartite3`,
  `not_embeds_generalizedTriangle_of_isTripartite3`,
  `card_edges_le_balancedTripartiteCount_of_isTripartite3`,
  `isIso_balancedTripartite3_of_isTripartite3_card_edges_eq`
- `TauCeti.UniformHypergraph.isTripartite3_of_induce_erase_isTripartite3_minDegree_ge_threshold`,
  `isTripartite3_of_induce_erase_isTripartite3_minDegree_ge`
- `TauCeti.UniformHypergraph.isTripartite3_balancedTripartite3_six`,
  `not_isTripartite3_complete_fin6`

## References

- P. Frankl and Z. Füredi, *A new generalization of the Erdős–Ko–Rado theorem*, Combinatorica
  **3** (1983), 341–349.
- X. Liu, D. Mubayi, and C. Reiher, *A unified approach to hypergraph stability*, J. Combin.
  Theory Ser. B **158** (2023), 36–62.
* Jianfeng Hou, Heng Li, Xizhi Liu, Long-Tu Yuan, Yixiao Zhang, *A step towards a general
  density Corr\'{a}di--Hajnal Theorem*, arXiv:2302.09849 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Finset Filter
open scoped Topology

namespace TauCeti.UniformHypergraph

/-! ### 1. Bridge and Tripartite 3-Graphs -/

/-- The single-hypergraph Turán number `singleTuranNumber F n` coincides with
`extremalNumber r n F`. -/
theorem singleTuranNumber_eq_extremalNumber {r : ℕ} {V : Type*} [Fintype V]
    (F : UniformHypergraph r V) (n : ℕ) :
    singleTuranNumber F n = extremalNumber r n F := by
  by_cases hne : ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H
  · refine le_antisymm ?_ ?_
    · rcases hne with ⟨H₀, hH₀⟩
      rw [singleTuranNumber_def, turanNumber_def]
      obtain ⟨H, hHfree, hHeq⟩ := Finset.exists_mem_eq_sup
        (freeHypergraphs r (singletonFamily F) n)
        ⟨H₀, mem_freeHypergraphs_iff.mpr (isFree_singletonFamily_iff.mpr hH₀)⟩ (fun G ↦ #G.edges)
      rw [hHeq]
      simpa using card_edges_le_extremalNumber
        (isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hHfree))
    · obtain ⟨H, hHfree, hHcard⟩ := exists_not_embeds_card_edges_eq_extremalNumber hne
      exact hHcard ▸ card_edges_le_singleTuranNumber hHfree
  · have h1 : singleTuranNumber F n = 0 := by
      rw [singleTuranNumber_def, turanNumber_def]
      have hemp : freeHypergraphs r (singletonFamily F) n = ∅ := by
        ext H; simp only [mem_freeHypergraphs_iff, isFree_singletonFamily_iff, notMem_empty,
          iff_false, not_not]; by_contra hnot; exact hne ⟨H, hnot⟩
      rw [hemp, Finset.sup_empty, Nat.bot_eq_zero]
    have h2 : extremalNumber r n F = 0 := by
      rw [extremalNumber_def]
      have hemp : {m : ℕ | ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H ∧ #H.edges = m} = ∅ := by
        ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]; exact fun H hH ↦ absurd ⟨H, hH⟩ hne
      rw [hemp, sSup_empty, Nat.bot_eq_zero]
    rw [h1, h2]

/-- The single-hypergraph Turán density `singleTuranDensity F` coincides with
`extremalDensity r F`. -/
theorem singleTuranDensity_eq_extremalDensity {r : ℕ} {V : Type*} [Fintype V]
    (F : UniformHypergraph r V) :
    singleTuranDensity F = extremalDensity r F :=
  tendsto_nhds_unique
    (by simpa only [singleTuranNumber_eq_extremalNumber] using
      tendsto_singleTuranNumber_div_choose F)
    (tendsto_extremalNumber_div_choose (F := F))

/-- The single-hypergraph Turán density of the generalized triangle `F_5` is `2 / 9`. -/
theorem singleTuranDensity_generalizedTriangle :
    singleTuranDensity generalizedTriangle = 2 / 9 := by
  rw [singleTuranDensity_eq_extremalDensity, extremalDensity_generalizedTriangle]

/-- A 3-uniform hypergraph `H` on a finite vertex type `V` is **tripartite** (`H.IsTripartite3`) if
there exists a vertex tripartition `(U₁, U₂, U₃)` of `V` such that every hyperedge of `H` is a
cross triple of `(U₁, U₂, U₃)`. -/
def IsTripartite3 {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V) : Prop :=
  ∃ U₁ U₂ U₃ : Finset V, IsTripartition U₁ U₂ U₃ ∧ ∀ e ∈ H.edges, IsCrossTriple U₁ U₂ U₃ e

/-- Definitional unfolding of `H.IsTripartite3`. -/
lemma isTripartite3_def {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V) :
    H.IsTripartite3 =
      (∃ U₁ U₂ U₃ : Finset V, IsTripartition U₁ U₂ U₃ ∧ ∀ e ∈ H.edges, IsCrossTriple U₁ U₂ U₃ e) :=
  by rfl

/-- Normal-form equivalence for `H.IsTripartite3`. -/
@[simp, grind =]
lemma isTripartite3_iff {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} :
    H.IsTripartite3 ↔
      ∃ U₁ U₂ U₃ : Finset V, IsTripartition U₁ U₂ U₃ ∧ ∀ e ∈ H.edges, IsCrossTriple U₁ U₂ U₃ e :=
  Iff.rfl

private lemma eq_triple_of_mem {V : Type*} [DecidableEq V] {e : Finset V} {a b c : V}
    (he3 : #e = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e) : ({a, b, c} : Finset V) = e :=
  eq_of_subset_of_card_le
    (fun w hw ↦ by simp only [mem_insert, mem_singleton] at hw
                   rcases hw with rfl | rfl | rfl <;> assumption)
    (by rw [he3, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])

private lemma isTripartite3_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {H : UniformHypergraph 3 V} {K : UniformHypergraph 3 W}
    (φ : H.Iso K) (hH : H.IsTripartite3) : K.IsTripartite3 := by
  rcases isTripartite3_iff.mp hH with ⟨U₁, U₂, U₃, hpart, hcross⟩
  rcases isTripartition_iff.mp hpart with ⟨h12, h13, h23, hunion⟩
  let e : V ≃ W := φ.toEquiv
  have hd : ∀ {A B : Finset V}, Disjoint A B → Disjoint (A.map e.toEmbedding) (B.map e.toEmbedding)
    := fun hAB ↦ Finset.disjoint_left.mpr fun _ hwA hwB ↦ by
      rcases Finset.mem_map.mp hwA with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hwB with ⟨b, hb, hEq⟩
      exact Finset.disjoint_left.mp hAB ha (e.injective hEq ▸ hb)
  refine isTripartite3_iff.mpr ⟨U₁.map e.toEmbedding, U₂.map e.toEmbedding, U₃.map e.toEmbedding,
    isTripartition_iff.mpr ⟨hd h12, hd h13, hd h23, ?_⟩, fun f hf ↦ ?_⟩
  · ext w; simp only [mem_union, Finset.mem_map, mem_univ, iff_true]
    have hm : e.symm w ∈ U₁ ∪ U₂ ∪ U₃ := hunion.symm ▸ mem_univ (e.symm w)
    simp only [mem_union] at hm; rcases hm with (h | h) | h
    exacts [Or.inl (Or.inl ⟨e.symm w, h, e.apply_symm_apply w⟩),
      Or.inl (Or.inr ⟨e.symm w, h, e.apply_symm_apply w⟩),
      Or.inr ⟨e.symm w, h, e.apply_symm_apply w⟩]
  · have hpre : f.map e.symm.toEmbedding ∈ H.edges := by
      simpa using φ.symm.map_mem_edges_iff.mpr hf
    have hinter : ∀ U : Finset V,
        #(f ∩ U.map e.toEmbedding) = #(f.map e.symm.toEmbedding ∩ U) := fun U ↦
      card_bij (fun x _ ↦ e.symm x)
        (fun x hx ↦ by
          rcases mem_inter.mp hx with ⟨hxf, hxU⟩; rcases Finset.mem_map.mp hxU with ⟨y, hyU, rfl⟩
          exact mem_inter.mpr ⟨Finset.mem_map.mpr ⟨e y, hxf, by simp⟩, by simpa using hyU⟩)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun y hy ↦ by
          rcases mem_inter.mp hy with ⟨hyf, hyU⟩; rcases Finset.mem_map.mp hyf with ⟨x, hxf, rfl⟩
          exact ⟨x, mem_inter.mpr ⟨hxf, Finset.mem_map.mpr ⟨e.symm x, hyU, by simp⟩⟩, rfl⟩)
    rw [isCrossTriple_iff, hinter U₁, hinter U₂, hinter U₃]
    exact isCrossTriple_iff.mp (hcross _ hpre)

/-- Isomorphic 3-uniform hypergraphs agree on `IsTripartite3`. -/
lemma isTripartite3_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : UniformHypergraph 3 V} {K : UniformHypergraph 3 W} (hiso : H.IsIso K) :
    H.IsTripartite3 ↔ K.IsTripartite3 := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact ⟨isTripartite3_of_iso φ, isTripartite3_of_iso φ.symm⟩

private lemma card_fin_mod3 (n r : ℕ) (hr : r < 3) :
    #(univ.filter fun x : Fin n ↦ x.val % 3 = r) = (n + 2 - r) / 3 := by
  rw [← card_range ((n + 2 - r) / 3)]
  refine card_bij (fun x _ ↦ x.val / 3)
    (fun x hx ↦ by rw [mem_filter] at hx; rw [mem_range]; have := x.isLt; omega)
    (fun x₁ hx₁ x₂ hx₂ hEq ↦ by rw [mem_filter] at hx₁ hx₂; apply Fin.ext; omega)
    fun k hk ↦ ⟨⟨3 * k + r, by rw [mem_range] at hk; omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩

/-- Every balanced complete tripartite 3-graph `balancedTripartite3 n` is tripartite. -/
theorem isTripartite3_balancedTripartite3 (n : ℕ) : (balancedTripartite3 n).IsTripartite3 := by
  let P : ℕ → Finset (Fin n) := fun r ↦ univ.filter fun x ↦ x.val % 3 = r
  have hpart : IsTripartition (P 0) (P 1) (P 2) := isTripartition_iff.mpr
    ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [P, mem_filter] at h1 h2; omega,
     Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [P, mem_filter] at h1 h2; omega,
     Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [P, mem_filter] at h1 h2; omega,
     by ext x; simp only [P, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega⟩
  refine isTripartite3_iff.mpr ⟨P 0, P 1, P 2, hpart, fun e he ↦ ?_⟩
  rcases mem_balancedTripartite3_edges_iff.mp he with ⟨hcard, hmod⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hcard
  have := hmod x (by simp) y (by simp) hxy; have := hmod x (by simp) z (by simp) hxz
  have := hmod y (by simp) z (by simp) hyz
  have hpick : ∀ r < 3, ∃ v ∈ ({x, y, z} : Finset (Fin n)), v ∈ P r := fun r _ ↦ by
    by_cases hx : x.val % 3 = r; · exact ⟨x, by simp, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    by_cases hy : y.val % 3 = r; · exact ⟨y, by simp, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    exact ⟨z, by simp, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  obtain ⟨a, ha_m, ha0⟩ := hpick 0 (by decide)
  obtain ⟨b, hb_m, hb1⟩ := hpick 1 (by decide)
  obtain ⟨c, hc_m, hc2⟩ := hpick 2 (by decide)
  have hab : a ≠ b := fun h ↦ by simp only [P, mem_filter] at ha0 hb1; omega
  have hac : a ≠ c := fun h ↦ by simp only [P, mem_filter] at ha0 hc2; omega
  have hbc : b ≠ c := fun h ↦ by simp only [P, mem_filter] at hb1 hc2; omega
  exact (eq_triple_of_mem hcard hab hac hbc ha_m hb_m hc_m) ▸
    (isCrossTriple_iff_exists_mem hpart).mpr ⟨a, ha0, b, hb1, c, hc2, rfl⟩

private lemma mem_same_part_not_cross {V : Type*} [DecidableEq V] {U₁ U₂ U₃ e : Finset V}
    {u v : V} (hne : u ≠ v) (hu : u ∈ e) (hv : v ∈ e)
    (hsame : (u ∈ U₁ ∧ v ∈ U₁) ∨ (u ∈ U₂ ∧ v ∈ U₂) ∨ (u ∈ U₃ ∧ v ∈ U₃)) :
    ¬ IsCrossTriple U₁ U₂ U₃ e := fun hcr ↦ by
  rcases isCrossTriple_iff.mp hcr with ⟨h1, h2, h3⟩
  have hle : ∀ U : Finset V, u ∈ U → v ∈ U → #(e ∩ U) ≤ 1 → False := fun U huU hvU hU1 ↦ by
    have h2le := card_le_card (show ({u, v} : Finset V) ⊆ e ∩ U from fun w hw ↦ by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨‹_›, ‹_›⟩)
    rw [card_pair hne] at h2le; omega
  rcases hsame with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩
  exacts [hle U₁ hu1 hv1 (by omega), hle U₂ hu2 hv2 (by omega), hle U₃ hu3 hv3 (by omega)]

private lemma third_part_of_cross {V : Type*} [DecidableEq V] {U₁ U₂ U₃ : Finset V}
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcr : IsCrossTriple U₁ U₂ U₃ {a, b, c}) :
    (c ∈ U₁ → a ∉ U₁ ∧ b ∉ U₁) ∧ (c ∈ U₂ → a ∉ U₂ ∧ b ∉ U₂) ∧ (c ∈ U₃ → a ∉ U₃ ∧ b ∉ U₃) ∧
      (a ∉ U₁ → b ∉ U₁ → c ∈ U₁) ∧ (a ∉ U₂ → b ∉ U₂ → c ∈ U₂) ∧
      (a ∉ U₃ → b ∉ U₃ → c ∈ U₃) := by
  have hnot : ∀ x : V, x ≠ c → x ∈ ({a, b, c} : Finset V) →
      ¬ (c ∈ U₁ ∧ x ∈ U₁) ∧ ¬ (c ∈ U₂ ∧ x ∈ U₂) ∧ ¬ (c ∈ U₃ ∧ x ∈ U₃) := fun x hxc hx ↦
    ⟨fun h ↦ mem_same_part_not_cross hxc.symm (by simp) hx (Or.inl h) hcr,
     fun h ↦ mem_same_part_not_cross hxc.symm (by simp) hx (Or.inr (Or.inl h)) hcr,
     fun h ↦ mem_same_part_not_cross hxc.symm (by simp) hx (Or.inr (Or.inr h)) hcr⟩
  have hca := hnot a hac (by simp); have hcb := hnot b hbc (by simp)
  have hU_mem : ∀ U : Finset V, #(({a, b, c} : Finset V) ∩ U) = 1 →
      a ∉ U → b ∉ U → c ∈ U := fun U hcard haU hbU ↦ by
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have hw_m := mem_inter.mp (hw.symm ▸ mem_singleton_self w)
    simp only [mem_insert, mem_singleton] at hw_m
    rcases hw_m.1 with rfl | rfl | rfl
    exacts [absurd hw_m.2 haU, absurd hw_m.2 hbU, hw_m.2]
  rcases isCrossTriple_iff.mp hcr with ⟨h1, h2, h3⟩
  exact ⟨fun hc ↦ ⟨fun ha ↦ hca.1 ⟨hc, ha⟩, fun hb ↦ hcb.1 ⟨hc, hb⟩⟩,
    fun hc ↦ ⟨fun ha ↦ hca.2.1 ⟨hc, ha⟩, fun hb ↦ hcb.2.1 ⟨hc, hb⟩⟩,
    fun hc ↦ ⟨fun ha ↦ hca.2.2 ⟨hc, ha⟩, fun hb ↦ hcb.2.2 ⟨hc, hb⟩⟩,
    hU_mem U₁ h1, hU_mem U₂ h2, hU_mem U₃ h3⟩

/-- Every tripartite 3-uniform hypergraph `H` is `F_5`-free. -/
theorem not_embeds_generalizedTriangle_of_isTripartite3 {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsTripartite3) :
    ¬ generalizedTriangle.Embeds H := fun hemb ↦ by
  rcases isTripartite3_iff.mp hH with ⟨U₁, U₂, U₃, hpart, hcross⟩
  rcases isTripartition_iff.mp hpart with ⟨_, _, _, hunion⟩
  rcases (embeds_generalizedTriangle_iff H).mp hemb with
    ⟨a, b, c, d, _, hab, hac, had, _, hbc, hbd, _, hcd, _, _, h1, h2, h3⟩
  have hA := third_part_of_cross hab hac hbc (hcross _ h1)
  have hB := third_part_of_cross hab had hbd (hcross _ h2)
  have hca : c ∈ U₁ ∨ c ∈ U₂ ∨ c ∈ U₃ := by
    simpa [mem_union, or_assoc] using (hunion.symm ▸ mem_univ c : c ∈ U₁ ∪ U₂ ∪ U₃)
  have hcd_same : (c ∈ U₁ ∧ d ∈ U₁) ∨ (c ∈ U₂ ∧ d ∈ U₂) ∨ (c ∈ U₃ ∧ d ∈ U₃) := by
    rcases hca with hc1 | hc2 | hc3
    exacts [Or.inl ⟨hc1, hB.2.2.2.1 (hA.1 hc1).1 (hA.1 hc1).2⟩,
      Or.inr (Or.inl ⟨hc2, hB.2.2.2.2.1 (hA.2.1 hc2).1 (hA.2.1 hc2).2⟩),
      Or.inr (Or.inr ⟨hc3, hB.2.2.2.2.2 (hA.2.2.1 hc3).1 (hA.2.2.1 hc3).2⟩)]
  exact mem_same_part_not_cross hcd (by simp) (by simp) hcd_same (hcross _ h3)

/-- Any tripartite 3-uniform hypergraph `H` on `V` has at most `balancedTripartiteCount |V|`
hyperedges. -/
theorem card_edges_le_balancedTripartiteCount_of_isTripartite3 {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V} (hH : H.IsTripartite3) :
    #H.edges ≤ balancedTripartiteCount (Fintype.card V) := by
  rcases isTripartite3_iff.mp hH with ⟨U₁, U₂, U₃, hpart, hcross⟩
  calc #H.edges
      ≤ #((Finset.univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃)) :=
        card_le_card fun e he ↦
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, H.edge_card e he⟩, hcross e he⟩
    _ = #U₁ * #U₂ * #U₃ := card_crossTriples_eq_mul_mul hpart
    _ ≤ balancedTripartiteCount (Fintype.card V) :=
        mul_mul_le_balancedTripartiteCount (card_add_card_add_card_of_isTripartition hpart)

private lemma eq_parts_of_mul_mul_eq_balancedTripartiteCount {a b c n : ℕ}
    (hn : 3 ≤ n) (hab : a ≤ b) (hbc : b ≤ c) (hsum : a + b + c = n)
    (hprod : a * b * c = balancedTripartiteCount n) :
    a = n / 3 ∧ b = (n + 1) / 3 ∧ c = (n + 2) / 3 := by
  have hpos : 0 < balancedTripartiteCount n := by
    rw [balancedTripartiteCount_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.div_pos hn (by decide))
      (Nat.div_pos (by omega) (by decide))) (Nat.div_pos (by omega) (by decide))
  have hb_pos : 0 < b := by
    by_contra hb0; have : b = 0 := by omega
    rw [this, mul_zero, zero_mul] at hprod; omega
  have hgap : c ≤ a + 1 := by
    by_contra hlt
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hmul_strict : a * b * (c' + 1) < (a + 1) * b * c' := by
      calc a * b * (c' + 1) = a * (c' + 1) * b := by ring
        _ < (a + 1) * c' * b := Nat.mul_lt_mul_of_pos_right (by nlinarith) hb_pos
        _ = (a + 1) * b * c' := by ring
    have := mul_mul_le_balancedTripartiteCount (a := a + 1) (b := b) (c := c') (n := n) (by omega)
    omega
  exact ⟨by omega, by omega, by omega⟩

private lemma exists_perm_card_eq_of_tripartition_max {V : Type*} [Fintype V] [DecidableEq V]
    {U₁ U₂ U₃ : Finset V} (hpart : IsTripartition U₁ U₂ U₃) (hn : 3 ≤ Fintype.card V)
    (hprod : #U₁ * #U₂ * #U₃ = balancedTripartiteCount (Fintype.card V)) :
    ∃ A B C : Finset V, IsTripartition A B C ∧
      (∀ e : Finset V, IsCrossTriple U₁ U₂ U₃ e ↔ IsCrossTriple A B C e) ∧
      #A = Fintype.card V / 3 ∧ #B = (Fintype.card V + 1) / 3 ∧ #C = (Fintype.card V + 2) / 3 := by
  rcases isTripartition_iff.mp hpart with ⟨h12, h13, h23, hunion⟩
  have mk_perm : ∀ {X Y Z : Finset V},
      Disjoint X Y → Disjoint X Z → Disjoint Y Z → X ∪ Y ∪ Z = univ →
      (∀ e : Finset V, IsCrossTriple U₁ U₂ U₃ e ↔ IsCrossTriple X Y Z e) → #X ≤ #Y → #Y ≤ #Z →
      ∃ A B C : Finset V, IsTripartition A B C ∧
        (∀ e : Finset V, IsCrossTriple U₁ U₂ U₃ e ↔ IsCrossTriple A B C e) ∧
        #A = Fintype.card V / 3 ∧ #B = (Fintype.card V + 1) / 3 ∧
        #C = (Fintype.card V + 2) / 3 := fun {X Y Z} d12 d13 d23 hu heqv hxy hyz ↦ by
    have hpX : IsTripartition X Y Z := isTripartition_iff.mpr ⟨d12, d13, d23, hu⟩
    have hfilt : (univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃) =
        (univ.powersetCard 3).filter (IsCrossTriple X Y Z) := by ext e; simp only [mem_filter, heqv]
    have hprod' : #X * #Y * #Z = balancedTripartiteCount (Fintype.card V) := by
      rw [← card_crossTriples_eq_mul_mul hpX, ← hfilt, card_crossTriples_eq_mul_mul hpart, hprod]
    obtain ⟨ha, hb, hc⟩ := eq_parts_of_mul_mul_eq_balancedTripartiteCount hn hxy hyz
      (card_add_card_add_card_of_isTripartition hpX) hprod'
    exact ⟨X, Y, Z, hpX, heqv, ha, hb, hc⟩
  have hu_perm : ∀ {X Y Z : Finset V}, (∀ w, w ∈ U₁ ∪ U₂ ∪ U₃ ↔ w ∈ X ∪ Y ∪ Z) →
      X ∪ Y ∪ Z = univ := fun h ↦ by ext w; rw [← h w, hunion]
  rcases le_total #U₁ #U₂ with h12le | h21le <;>
    rcases le_total #U₂ #U₃ with h23le | h32le <;> rcases le_total #U₁ #U₃ with h13le | h31le
  · exact mk_perm h12 h13 h23 hunion (fun _ ↦ Iff.rfl) h12le h23le
  · exact mk_perm h12 h13 h23 hunion (fun _ ↦ Iff.rfl) h12le h23le
  · exact mk_perm h13 h12 h23.symm (hu_perm fun _ ↦ by simp only [mem_union]; tauto)
      (fun _ ↦ by simp only [isCrossTriple_iff]; tauto) h13le h32le
  · exact mk_perm h13.symm h23.symm h12 (hu_perm fun _ ↦ by simp only [mem_union]; tauto)
      (fun _ ↦ by simp only [isCrossTriple_iff]; tauto) h31le h12le
  · exact mk_perm h12.symm h23 h13 (hu_perm fun _ ↦ by simp only [mem_union]; tauto)
      (fun _ ↦ by simp only [isCrossTriple_iff]; tauto) h21le h13le
  · exact mk_perm h23 h12.symm h13.symm (hu_perm fun _ ↦ by simp only [mem_union]; tauto)
      (fun _ ↦ by simp only [isCrossTriple_iff]; tauto) h23le h31le
  · exact mk_perm h12.symm h23 h13 (hu_perm fun _ ↦ by simp only [mem_union]; tauto)
      (fun _ ↦ by simp only [isCrossTriple_iff]; tauto) h21le h13le
  · exact mk_perm h23.symm h13.symm h12.symm (hu_perm fun _ ↦ by simp only [mem_union]; tauto)
      (fun _ ↦ by simp only [isCrossTriple_iff]; tauto) h32le h21le

/-- **Exact uniqueness for tripartite 3-graphs**: any tripartite 3-uniform hypergraph `H` on
`Fin n` with `#H.edges = balancedTripartiteCount n` is isomorphic to `balancedTripartite3 n`. -/
theorem isIso_balancedTripartite3_of_isTripartite3_card_edges_eq {n : ℕ}
    {H : UniformHypergraph 3 (Fin n)} (hH : H.IsTripartite3)
    (hcard : #H.edges = balancedTripartiteCount n) :
    H.IsIso (balancedTripartite3 n) := by
  by_cases hn3 : n < 3
  · refine isIso_iff.mpr ⟨⟨Equiv.refl (Fin n), fun e he ↦ ?_⟩⟩
    have hle : #e ≤ n := (card_le_card (subset_univ e)).trans_eq (by simp); omega
  rcases isTripartite3_iff.mp hH with ⟨U₁, U₂, U₃, hpart, hcross⟩
  let K : Finset (Finset (Fin n)) := (univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃)
  have hsubK : H.edges ⊆ K := fun e he ↦
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, H.edge_card e he⟩, hcross e he⟩
  have hKcard : #K = #U₁ * #U₂ * #U₃ := card_crossTriples_eq_mul_mul hpart
  have hmul_le : #U₁ * #U₂ * #U₃ ≤ balancedTripartiteCount n := by
    simpa using mul_mul_le_balancedTripartiteCount (card_add_card_add_card_of_isTripartition hpart)
  have hcard_le : #H.edges ≤ #K := card_le_card hsubK
  have hH_eq_K : H.edges = K := eq_of_subset_of_card_le hsubK (by omega)
  obtain ⟨A, B, C, hpart', heqv, hA, hB, hC⟩ :=
    exists_perm_card_eq_of_tripartition_max hpart (by simpa using (by omega : 3 ≤ n))
      (by simpa [Fintype.card_fin] using (by omega : #U₁ * #U₂ * #U₃ = balancedTripartiteCount n))
  let P : ℕ → Finset (Fin n) := fun r ↦ univ.filter fun x ↦ x.val % 3 = r
  have hP0 : #(P 0) = (n + 2) / 3 := card_fin_mod3 n 0 (by decide)
  have hP1 : #(P 1) = (n + 1) / 3 := card_fin_mod3 n 1 (by decide)
  have hP2 : #(P 2) = n / 3 := card_fin_mod3 n 2 (by decide)
  have eA : ↥A ≃ ↥(P 2) := Fintype.equivOfCardEq (by simp [hA, hP2])
  have eB : ↥B ≃ ↥(P 1) := Fintype.equivOfCardEq (by simp [hB, hP1])
  have eC : ↥C ≃ ↥(P 0) := Fintype.equivOfCardEq (by simp [hC, hP0])
  rcases isTripartition_iff.mp hpart' with ⟨dAB, dAC, dBC, huABC⟩
  have hPd : Disjoint (P 2) (P 1) ∧ Disjoint (P 2) (P 0) ∧ Disjoint (P 1) (P 0) :=
    ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [P, mem_filter] at h1 h2; omega,
     Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [P, mem_filter] at h1 h2; omega,
     Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [P, mem_filter] at h1 h2; omega⟩
  let toFun : Fin n → Fin n := fun x ↦
    if hxA : x ∈ A then (eA ⟨x, hxA⟩).val else if hxB : x ∈ B then (eB ⟨x, hxB⟩).val
    else (eC ⟨x, by
      have hx : x ∈ A ∪ B ∪ C := huABC.symm ▸ mem_univ x; simp only [mem_union] at hx; tauto⟩).val
  let invFun : Fin n → Fin n := fun y ↦
    if hy2 : y ∈ P 2 then (eA.symm ⟨y, hy2⟩).val else if hy1 : y ∈ P 1 then (eB.symm ⟨y, hy1⟩).val
    else (eC.symm ⟨y, by simp only [P, mem_filter, mem_univ, true_and] at hy2 hy1 ⊢; omega⟩).val
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    dsimp only [toFun, invFun]; by_cases hxA : x ∈ A
    · simp only [hxA, ↓reduceDIte, (eA ⟨x, hxA⟩).property]
      exact congrArg Subtype.val (eA.symm_apply_apply ⟨x, hxA⟩)
    by_cases hxB : x ∈ B
    · have hm := (eB ⟨x, hxB⟩).property
      simp only [hxA, hxB, ↓reduceDIte, Finset.disjoint_right.mp hPd.1 hm, hm]
      exact congrArg Subtype.val (eB.symm_apply_apply ⟨x, hxB⟩)
    have hxC : x ∈ C := by
      have hx : x ∈ A ∪ B ∪ C := huABC.symm ▸ mem_univ x; simp only [mem_union] at hx; tauto
    have hm := (eC ⟨x, hxC⟩).property
    simp only [hxA, hxB, ↓reduceDIte, Finset.disjoint_right.mp hPd.2.1 hm,
      Finset.disjoint_right.mp hPd.2.2 hm]
    exact congrArg Subtype.val (eC.symm_apply_apply ⟨x, hxC⟩)
  have hright : Function.RightInverse invFun toFun := fun y ↦ by
    dsimp only [toFun, invFun]; by_cases hy2 : y ∈ P 2
    · simp only [hy2, ↓reduceDIte, (eA.symm ⟨y, hy2⟩).property]
      exact congrArg Subtype.val (eA.apply_symm_apply ⟨y, hy2⟩)
    by_cases hy1 : y ∈ P 1
    · have hm := (eB.symm ⟨y, hy1⟩).property
      simp only [hy2, hy1, ↓reduceDIte, Finset.disjoint_right.mp dAB hm, hm]
      exact congrArg Subtype.val (eB.apply_symm_apply ⟨y, hy1⟩)
    have hy0 : y ∈ P 0 := by simp only [P, mem_filter, mem_univ, true_and] at hy2 hy1 ⊢; omega
    have hm := (eC.symm ⟨y, hy0⟩).property
    simp only [hy2, hy1, ↓reduceDIte, Finset.disjoint_right.mp dAC hm,
      Finset.disjoint_right.mp dBC hm]
    exact congrArg Subtype.val (eC.apply_symm_apply ⟨y, hy0⟩)
  let φ : Fin n ≃ Fin n := ⟨toFun, invFun, hleft, hright⟩
  have hmap_sets : ∀ x : Fin n,
      (x ∈ A ↔ φ x ∈ P 2) ∧ (x ∈ B ↔ φ x ∈ P 1) ∧ (x ∈ C ↔ φ x ∈ P 0) := fun x ↦ by
    have hx_univ : x ∈ A ∪ B ∪ C := huABC.symm ▸ mem_univ x
    simp only [mem_union] at hx_univ; rcases hx_univ with (hxA | hxB) | hxC
    · have hm : φ x ∈ P 2 := by
        change toFun x ∈ P 2; simp only [toFun, hxA, ↓reduceDIte]; exact (eA ⟨x, hxA⟩).property
      exact ⟨⟨fun _ ↦ hm, fun _ ↦ hxA⟩,
        ⟨fun h ↦ absurd h (Finset.disjoint_left.mp dAB hxA),
         fun h ↦ absurd h (Finset.disjoint_left.mp hPd.1 hm)⟩,
        ⟨fun h ↦ absurd h (Finset.disjoint_left.mp dAC hxA),
         fun h ↦ absurd h (Finset.disjoint_left.mp hPd.2.1 hm)⟩⟩
    · have hnotA := Finset.disjoint_right.mp dAB hxB
      have hm : φ x ∈ P 1 := by
        change toFun x ∈ P 1; simp only [toFun, hnotA, hxB, ↓reduceDIte]; exact
            (eB ⟨x, hxB⟩).property
      exact ⟨⟨fun h ↦ absurd h hnotA, fun h ↦ absurd h (Finset.disjoint_right.mp hPd.1 hm)⟩,
        ⟨fun _ ↦ hm, fun _ ↦ hxB⟩,
        ⟨fun h ↦ absurd h (Finset.disjoint_left.mp dBC hxB),
         fun h ↦ absurd h (Finset.disjoint_left.mp hPd.2.2 hm)⟩⟩
    · have hnotA := Finset.disjoint_right.mp dAC hxC; have hnotB := Finset.disjoint_right.mp dBC hxC
      have hm : φ x ∈ P 0 := by
        change toFun x ∈ P 0; simp only [toFun, hnotA, hnotB, ↓reduceDIte]; exact
            (eC ⟨x, hxC⟩).property
      exact ⟨⟨fun h ↦ absurd h hnotA, fun h ↦ absurd h (Finset.disjoint_right.mp hPd.2.1 hm)⟩,
        ⟨fun h ↦ absurd h hnotB, fun h ↦ absurd h (Finset.disjoint_right.mp hPd.2.2 hm)⟩,
        ⟨fun _ ↦ hm, fun _ ↦ hxC⟩⟩
  refine isIso_iff.mpr ⟨⟨φ, fun f hf ↦ ?_⟩⟩
  rw [hH_eq_K, mem_filter, mem_powersetCard, heqv, isCrossTriple_iff_exists_mem hpart',
    mem_balancedTripartite3_edges_iff]
  constructor
  · rintro ⟨_, a, haA, b, hbB, c, hcC, rfl⟩
    have hfa := (hmap_sets a).1.mp haA; have hfb := (hmap_sets b).2.1.mp hbB
    have hfc := (hmap_sets c).2.2.mp hcC
    refine ⟨by rw [card_map]; exact hf, fun x hx y hy hxy ↦ ?_⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_insert, mem_singleton] at hx hy
    rcases hx with ⟨u, rfl | rfl | rfl, rfl⟩ <;> rcases hy with ⟨v, rfl | rfl | rfl, rfl⟩ <;>
      simp only [P, mem_filter] at hfa hfb hfc <;> first | exact absurd rfl hxy | omega
  · rintro ⟨hcard_map, hmod⟩
    have hcard_f : #f = 3 := by simpa using hcard_map
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hcard_f
    have := hmod (φ x) (mem_map_of_mem _ (by simp)) (φ y) (mem_map_of_mem _ (by simp))
      (φ.injective.ne hxy)
    have := hmod (φ x) (mem_map_of_mem _ (by simp)) (φ z) (mem_map_of_mem _ (by simp))
      (φ.injective.ne hxz)
    have := hmod (φ y) (mem_map_of_mem _ (by simp)) (φ z) (mem_map_of_mem _ (by simp))
      (φ.injective.ne hyz)
    have hpick : ∀ r < 3, ∃ w ∈ ({x, y, z} : Finset (Fin n)), (φ w).val % 3 = r := fun r _ ↦ by
      by_cases hx : (φ x).val % 3 = r; · exact ⟨x, by simp, hx⟩
      by_cases hy : (φ y).val % 3 = r; · exact ⟨y, by simp, hy⟩
      exact ⟨z, by simp, by omega⟩
    obtain ⟨a, ha_m, ha2⟩ := hpick 2 (by decide)
    obtain ⟨b, hb_m, hb1⟩ := hpick 1 (by decide)
    obtain ⟨c, hc_m, hc0⟩ := hpick 0 (by decide)
    have hab : a ≠ b := fun h ↦ by subst h; omega
    have hac : a ≠ c := fun h ↦ by subst h; omega
    have hbc : b ≠ c := fun h ↦ by subst h; omega
    exact ⟨⟨subset_univ _, hcard_f⟩, a, (hmap_sets a).1.mpr (mem_filter.mpr ⟨mem_univ _, ha2⟩),
      b, (hmap_sets b).2.1.mpr (mem_filter.mpr ⟨mem_univ _, hb1⟩),
      c, (hmap_sets c).2.2.mpr (mem_filter.mpr ⟨mem_univ _, hc0⟩),
      (eq_triple_of_mem hcard_f hab hac hbc ha_m hb_m hc_m).symm⟩

/-! ### 2. Vertex-Extendability of the Generalized Triangle -/

private lemma cast_choose_two_exact (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hreal : (2 * (n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_two_right n ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd)
  rcases n.eq_zero_or_pos with rfl | hn1; · simp
  push_cast [hn1] at hreal; linarith

private lemma abs_sub_div_three_le_of_mul_ge {a b c m γ ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 < m) (hε : 0 ≤ ε)
    (hsum : a + b + c = m) (hprod : (1 / 27 - γ) * m ^ 3 ≤ a * b * c) (hγ : 12 * γ ≤ ε ^ 2) :
    |a - m / 3| ≤ ε * m := by
  have hbc : 4 * b * c ≤ (m - a) ^ 2 := by nlinarith [sq_nonneg (b - c)]
  have h4 : 4 * (1 / 27 - γ) * m ^ 3 ≤ a * (m - a) ^ 2 := by nlinarith
  have hpoly : (3 * a - m) ^ 2 * (4 * m - 3 * a) = 4 * m ^ 3 - 27 * a * (m - a) ^ 2 := by ring
  have hstep : m * (3 * a - m) ^ 2 ≤ (3 * a - m) ^ 2 * (4 * m - 3 * a) := by
    nlinarith [sq_nonneg (3 * a - m)]
  have hsq1 : m * (3 * a - m) ^ 2 ≤ 108 * γ * m ^ 3 := by linarith
  have hdiv : (3 * a - m) ^ 2 ≤ 108 * γ * m ^ 2 := by nlinarith
  have hsq2 : (a - m / 3) ^ 2 ≤ (ε * m) ^ 2 := by nlinarith [sq_nonneg m]
  have hεm : 0 ≤ ε * m := mul_nonneg hε hm.le
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg ((a - m / 3) + ε * m)],
    by nlinarith [sq_nonneg ((a - m / 3) - ε * m)]⟩

private lemma erase_tripartition_of_induce_erase_isTripartite3 {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V} {v : V}
    (hH : (H.induce (Finset.univ.erase v)).IsTripartite3) :
    ∃ U₁ U₂ U₃ : Finset V,
      Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃ ∧ U₁ ∪ U₂ ∪ U₃ = Finset.univ.erase v ∧
      ∀ e ∈ (H.induce (Finset.univ.erase v)).edges, IsCrossTriple U₁ U₂ U₃ e := by
  rcases isTripartite3_iff.mp hH with ⟨A₁, A₂, A₃, hpart, hcross⟩
  rcases isTripartition_iff.mp hpart with ⟨h12, h13, h23, hunion⟩
  refine ⟨A₁.erase v, A₂.erase v, A₃.erase v,
    Disjoint.mono (erase_subset _ _) (erase_subset _ _) h12,
    Disjoint.mono (erase_subset _ _) (erase_subset _ _) h13,
    Disjoint.mono (erase_subset _ _) (erase_subset _ _) h23, ?_, fun e he ↦ ?_⟩
  · ext w; simp only [mem_union, mem_erase, mem_univ, and_true]
    have hw : w ∈ A₁ ∪ A₂ ∪ A₃ := hunion.symm ▸ mem_univ w; simp only [mem_union] at hw; tauto
  · have hnotv : v ∉ e := fun hv ↦ (mem_erase.mp ((mem_induce_edges_iff.mp he).2 hv)).1 rfl
    have hinter : ∀ A : Finset V, e ∩ A.erase v = e ∩ A := fun A ↦ by
      ext w; simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨hw, _, hwA⟩ ↦ ⟨hw, hwA⟩, fun ⟨hw, hwA⟩ ↦ ⟨hw, fun h ↦ hnotv (h ▸ hw), hwA⟩⟩
    rw [isCrossTriple_iff, hinter A₁, hinter A₂, hinter A₃]
    exact isCrossTriple_iff.mp (hcross e he)

private lemma card_edges_induce_erase_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    #(H.induce (Finset.univ.erase v)).edges + H.degree v = #H.edges := by
  have h1 : H.edges.filter (· ⊆ Finset.univ.erase v) =
      (H.induce (Finset.univ.erase v)).edges := by ext e; simp
  have h2 : H.edges.filter (fun e ↦ ¬ e ⊆ Finset.univ.erase v) = H.incEdges v := by
    ext e; simp only [mem_filter, mem_incEdges_iff, subset_erase, subset_univ, true_and, not_not]
  rw [← h1, degree_def, ← h2]
  exact card_filter_add_card_filter_not (fun e ↦ e ⊆ Finset.univ.erase v)

private lemma degree_le_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) : H.degree v ≤ (Fintype.card V - 1).choose 2 := by
  rw [degree_def]
  refine (card_le_card_of_injOn (·.erase v) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)).trans_eq
    (by rw [card_powersetCard, card_erase_of_mem (mem_univ v), card_univ])
  · rcases mem_incEdges_iff.mp (mem_coe.mp he) with ⟨heH, hve⟩
    exact mem_coe.mpr (mem_powersetCard.mpr ⟨erase_subset_erase v (subset_univ e),
      by rw [card_erase_of_mem hve, H.edge_card e heH]⟩)
  · change e₁.erase v = e₂.erase v at hEq
    rw [← insert_erase (mem_incEdges_iff.mp (mem_coe.mp he₁)).2,
      ← insert_erase (mem_incEdges_iff.mp (mem_coe.mp he₂)).2, hEq]

private lemma degree_le_induce_erase_add_codegree {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {u v : V} :
    H.degree u ≤ (H.induce (Finset.univ.erase v)).degree u + H.codegree {u, v} := by
  rw [degree_def, degree_def, codegree_def]
  have hsub : H.incEdges u ⊆
      (H.induce (Finset.univ.erase v)).incEdges u ∪ H.edges.filter ({u, v} ⊆ ·) := fun e he ↦ by
    rcases mem_incEdges_iff.mp he with ⟨heH, hue⟩
    by_cases hve : v ∈ e
    · exact mem_union_right _ (mem_filter.mpr ⟨heH, fun w hw ↦ by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption⟩)
    · exact mem_union_left _ (mem_incEdges_iff.mpr
        ⟨mem_induce_edges_iff.mpr ⟨heH, subset_erase.mpr ⟨subset_univ e, hve⟩⟩, hue⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

private lemma card_crossTriples_of_disjoint_le {V : Type*} [DecidableEq V]
    {E : Finset (Finset V)} {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hE : ∀ e ∈ E, #e = 3 ∧ IsCrossTriple A B C e) : #E ≤ #A * #B * #C := by
  refine (card_le_card (show E ⊆ ((A ×ˢ B) ×ˢ C).image fun t ↦ ({t.1.1, t.1.2, t.2} : Finset V)
      from fun e he ↦ ?_)).trans (card_image_le.trans_eq (by rw [card_product, card_product]))
  rcases hE e he with ⟨hcard, hcr⟩; rcases isCrossTriple_iff.mp hcr with ⟨hA1, hB1, hC1⟩
  obtain ⟨a, ha⟩ := card_eq_one.mp hA1; obtain ⟨b, hb⟩ := card_eq_one.mp hB1
  obtain ⟨c, hc⟩ := card_eq_one.mp hC1
  have ha' := mem_inter.mp (ha.symm ▸ mem_singleton_self a)
  have hb' := mem_inter.mp (hb.symm ▸ mem_singleton_self b)
  have hc' := mem_inter.mp (hc.symm ▸ mem_singleton_self c)
  have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB ha'.2 (by subst h; exact hb'.2)
  have hac : a ≠ c := fun h ↦ Finset.disjoint_left.mp hAC ha'.2 (by subst h; exact hc'.2)
  have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp hBC hb'.2 (by subst h; exact hc'.2)
  exact mem_image.mpr ⟨((a, b), c), mem_product.mpr ⟨mem_product.mpr ⟨ha'.2, hb'.2⟩, hc'.2⟩,
    eq_triple_of_mem hcard hab hac hbc ha'.1 hb'.1 hc'.1⟩

private lemma card_incEdges_filter_part_le {V : Type*} [DecidableEq V]
    {H K : UniformHypergraph 3 V} (hKH : K.edges ⊆ H.edges) {v : V} {A B : Finset V}
    (dAB : Disjoint A B) (hvA : v ∉ A) (hvB : v ∉ B) :
    #((K.incEdges v).filter fun e ↦ #(e ∩ A) = 1 ∧ #(e ∩ B) = 1) ≤
      #((A ×ˢ B).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) := by
  refine (card_le_card (show (K.incEdges v).filter (fun e ↦ #(e ∩ A) = 1 ∧ #(e ∩ B) = 1) ⊆
      ((A ×ˢ B).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges).image
        fun p ↦ ({v, p.1, p.2} : Finset V) from fun e he ↦ ?_)).trans card_image_le
  rcases mem_filter.mp he with ⟨he_inc, hA1, hB1⟩
  rcases mem_incEdges_iff.mp he_inc with ⟨heK, hve⟩
  obtain ⟨a, ha⟩ := card_eq_one.mp hA1; obtain ⟨b, hb⟩ := card_eq_one.mp hB1
  have ha' := mem_inter.mp (ha.symm ▸ mem_singleton_self a)
  have hb' := mem_inter.mp (hb.symm ▸ mem_singleton_self b)
  have hva : v ≠ a := fun h ↦ hvA (by subst h; exact ha'.2)
  have hvb : v ≠ b := fun h ↦ hvB (by subst h; exact hb'.2)
  have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp dAB ha'.2 (by subst h; exact hb'.2)
  have he_eq := eq_triple_of_mem (K.edge_card e heK) hva hvb hab hve ha'.1 hb'.1
  exact mem_image.mpr ⟨(a, b), mem_filter.mpr
    ⟨mem_product.mpr ⟨ha'.2, hb'.2⟩, he_eq.symm ▸ hKH heK⟩, he_eq⟩

private lemma card_miss_pairs_add_degree_le {V : Type*} [DecidableEq V]
    {H K : UniformHypergraph 3 V} (hKH : K.edges ⊆ H.edges) {B C : Finset V} {u : V}
    (dBC : Disjoint B C) (huB : u ∉ B) (huC : u ∉ C)
    (hcr : ∀ e ∈ K.incEdges u, #(e ∩ B) = 1 ∧ #(e ∩ C) = 1) :
    #((B ×ˢ C).filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) + K.degree u ≤ #B * #C := by
  have heq : (K.incEdges u).filter (fun e ↦ #(e ∩ B) = 1 ∧ #(e ∩ C) = 1) = K.incEdges u :=
    filter_true_of_mem hcr
  have hdeg := heq ▸ card_incEdges_filter_part_le hKH dBC huB huC
  have hpart := card_filter_add_card_filter_not (s := B ×ˢ C)
    (fun p : V × V ↦ ({u, p.1, p.2} : Finset V) ∈ H.edges)
  rw [card_product] at hpart; rw [degree_def]; omega

private lemma no_same_part_edge_of_miss_lt {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ generalizedTriangle.Embeds H)
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {x y z : V} (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : ({x, y, z} : Finset V) ∈ H.edges)
    (hlt : #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) +
        #((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) + #B + #C <
      #B * #C) : False := by
  let M₁ := (B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges
  let M₂ := (B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges
  let M₃ := (B ×ˢ C).filter fun p ↦ p.1 = z
  let M₄ := (B ×ˢ C).filter fun p ↦ p.2 = z
  have hM3 : #M₃ ≤ #C := card_le_card_of_injOn Prod.snd
    (fun p hp ↦ mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).2)
    (fun _ hp₁ _ hp₂ hEq ↦ Prod.ext
      ((mem_filter.mp (mem_coe.mp hp₁)).2.trans (mem_filter.mp (mem_coe.mp hp₂)).2.symm) hEq)
  have hM4 : #M₄ ≤ #B := card_le_card_of_injOn Prod.fst
    (fun p hp ↦ mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1)
    (fun _ hp₁ _ hp₂ hEq ↦ Prod.ext hEq
      ((mem_filter.mp (mem_coe.mp hp₁)).2.trans (mem_filter.mp (mem_coe.mp hp₂)).2.symm))
  have hne : ((B ×ˢ C) \ (M₁ ∪ M₂ ∪ M₃ ∪ M₄)).Nonempty := by
    rw [← card_pos]
    have hsub := card_sdiff_add_card_inter (B ×ˢ C) (M₁ ∪ M₂ ∪ M₃ ∪ M₄)
    have hinter := card_le_card (inter_subset_right (s₁ := B ×ˢ C) (s₂ := M₁ ∪ M₂ ∪ M₃ ∪ M₄))
    have hu1 := card_union_le (M₁ ∪ M₂ ∪ M₃) M₄
    have hu2 := card_union_le (M₁ ∪ M₂) M₃; have hu3 := card_union_le M₁ M₂
    have hM1 : #M₁ = #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) := rfl
    have hM2 : #M₂ = #((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) := rfl
    rw [card_product] at hsub; omega
  rcases hne with ⟨⟨b, c⟩, hp⟩
  rcases mem_sdiff.mp hp with ⟨hpBC, hpNot⟩; rcases mem_product.mp hpBC with ⟨hbB, hcC⟩
  have hxbc : ({b, c, x} : Finset V) ∈ H.edges := by
    have hx' : ({x, b, c} : Finset V) ∈ H.edges := by
      by_contra hm
      exact hpNot (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨hpBC, hm⟩))))
    convert hx' using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
  have hybc : ({b, c, y} : Finset V) ∈ H.edges := by
    have hy' : ({y, b, c} : Finset V) ∈ H.edges := by
      by_contra hm
      exact hpNot (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨hpBC, hm⟩))))
    convert hy' using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
  have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp hBC hbB (by subst h; exact hcC)
  have hbx : b ≠ x := fun h ↦ Finset.disjoint_left.mp hAB hxA (by subst h; exact hbB)
  have hby : b ≠ y := fun h ↦ Finset.disjoint_left.mp hAB hyA (by subst h; exact hbB)
  have hbz : b ≠ z := fun h ↦
    hpNot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpBC, h⟩)))
  have hcx : c ≠ x := fun h ↦ Finset.disjoint_left.mp hAC hxA (by subst h; exact hcC)
  have hcy : c ≠ y := fun h ↦ Finset.disjoint_left.mp hAC hyA (by subst h; exact hcC)
  have hcz : c ≠ z := fun h ↦ hpNot (mem_union_right _ (mem_filter.mpr ⟨hpBC, h⟩))
  exact not_embeds_generalizedTriangle_elim hfree hbc hbx hby hbz hcx hcy hcz hxy hxz hyz
    hxbc hybc he

private lemma card_inter_le_one_of_miss_le {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ generalizedTriangle.Embeds H)
    {A B C e : Finset V} {m : ℕ} (hm : (349999 : ℝ) ≤ (m : ℝ)) (heH : e ∈ H.edges)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (hBlo : (9 / 30 : ℝ) * (m : ℝ) ≤ (#B : ℝ)) (hClo : (9 / 30 : ℝ) * (m : ℝ) ≤ (#C : ℝ))
    (hBhi : (#B : ℝ) ≤ (11 / 30 : ℝ) * (m : ℝ)) (hChi : (#C : ℝ) ≤ (11 / 30 : ℝ) * (m : ℝ))
    (hmiss : ∀ u ∈ A, (#((B ×ˢ C).filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
      (1 / 100 : ℝ) * (m : ℝ) ^ 2) : #(e ∩ A) ≤ 1 := by
  by_contra hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < #(e ∩ A))
  rcases mem_inter.mp hx with ⟨hxe, hxA⟩; rcases mem_inter.mp hy with ⟨hye, hyA⟩
  have hsub_xy : ({x, y} : Finset V) ⊆ e := fun w hw ↦ by
    simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  obtain ⟨z, hz⟩ := card_eq_one.mp
    (by rw [card_sdiff_of_subset hsub_xy, H.edge_card e heH, card_pair hxy] : #(e \ {x, y}) = 1)
  rcases mem_sdiff.mp (hz.symm ▸ mem_singleton_self z) with ⟨hze, hz_not⟩
  have hxz : x ≠ z := fun h ↦ hz_not (by subst h; simp)
  have hyz : y ≠ z := fun h ↦ hz_not (by subst h; simp)
  have he_eq := eq_triple_of_mem (H.edge_card e heH) hxy hxz hyz hxe hye hze
  have hlt_r : (#((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) +
      (#((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) +
      (#B : ℝ) + (#C : ℝ) < (#B : ℝ) * (#C : ℝ) := by
    have := hmiss x hxA; have := hmiss y hyA; nlinarith
  exact no_same_part_edge_of_miss_lt hfree dAB dAC dBC hxA hyA hxy hxz hyz (he_eq ▸ heH)
    (by exact_mod_cast hlt_r)

private lemma no_cross_part_link_edge_of_dense_link {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ generalizedTriangle.Embeds H)
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {v x y : V} (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C)
    (hxA : x ∈ A) (hyB : y ∈ B) (he : ({x, y, v} : Finset V) ∈ H.edges)
    (hlt : #C + #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) <
      #((B ×ˢ C).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges)) : False := by
  let L := (B ×ˢ C).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges
  let M₁ := L.filter fun p ↦ p.1 = y
  let M₂ := L.filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges
  have hM1 : #M₁ ≤ #C := card_le_card_of_injOn Prod.snd
    (fun p hp ↦ mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hp)).1).1).2)
    (fun _ hp₁ _ hp₂ hEq ↦ Prod.ext
      ((mem_filter.mp (mem_coe.mp hp₁)).2.trans (mem_filter.mp (mem_coe.mp hp₂)).2.symm) hEq)
  have hM2 : #M₂ ≤ #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) :=
    card_le_card fun p hp ↦ mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hne : (L \ (M₁ ∪ M₂)).Nonempty := by
    rw [← card_pos]
    have hsub := card_sdiff_add_card_inter L (M₁ ∪ M₂)
    have hinter := card_le_card (inter_subset_right (s₁ := L) (s₂ := M₁ ∪ M₂))
    have hu := card_union_le M₁ M₂
    have hL_eq : #L = #((B ×ˢ C).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) := rfl
    omega
  rcases hne with ⟨⟨b, c⟩, hp⟩
  rcases mem_sdiff.mp hp with ⟨hpL, hpNot⟩; rcases mem_filter.mp hpL with ⟨hpBC, hvbc⟩
  rcases mem_product.mp hpBC with ⟨hbB, hcC⟩
  have hxbc : ({b, c, x} : Finset V) ∈ H.edges := by
    have hx' : ({x, b, c} : Finset V) ∈ H.edges := by
      by_contra hm; exact hpNot (mem_union_right _ (mem_filter.mpr ⟨hpL, hm⟩))
    convert hx' using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
  have hvbc' : ({b, c, v} : Finset V) ∈ H.edges := by
    convert hvbc using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
  have hvxy : ({v, x, y} : Finset V) ∈ H.edges := by
    convert he using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
  have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp hBC hbB (by subst h; exact hcC)
  have hbv : b ≠ v := fun h ↦ hvB (by subst h; exact hbB)
  have hbx : b ≠ x := fun h ↦ Finset.disjoint_left.mp hAB hxA (by subst h; exact hbB)
  have hby : b ≠ y := fun h ↦ hpNot (mem_union_left _ (mem_filter.mpr ⟨hpL, h⟩))
  have hcv : c ≠ v := fun h ↦ hvC (by subst h; exact hcC)
  have hcx : c ≠ x := fun h ↦ Finset.disjoint_left.mp hAC hxA (by subst h; exact hcC)
  have hcy : c ≠ y := fun h ↦ Finset.disjoint_left.mp hBC hyB (by subst h; exact hcC)
  have hvx : v ≠ x := fun h ↦ hvA (by subst h; exact hxA)
  have hvy : v ≠ y := fun h ↦ hvB (by subst h; exact hyB)
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hAB hxA (by subst h; exact hyB)
  exact not_embeds_generalizedTriangle_elim hfree hbc hbv hbx hby hcv hcx hcy hvx hvy hxy
    hvbc' hxbc hvxy

private lemma card_filter_swap_prod {V : Type*} (P : V × V → Prop) [DecidablePred P]
    (B C : Finset V) (hP : ∀ b c, P (b, c) ↔ P (c, b)) :
    #((B ×ˢ C).filter P) = #((C ×ˢ B).filter P) :=
  card_bij (fun p _ ↦ (p.2, p.1))
    (fun ⟨b, c⟩ hp ↦ mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).2,
      (mem_product.mp (mem_filter.mp hp).1).1⟩, (hP b c).mp (mem_filter.mp hp).2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hEq ↦ by cases hEq; rfl)
    (fun ⟨c, b⟩ hp ↦ ⟨(b, c), mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_product.mp (mem_filter.mp hp).1).2, (mem_product.mp (mem_filter.mp hp).1).1⟩,
      (hP b c).mpr (mem_filter.mp hp).2⟩, rfl⟩)

private lemma card_inter_add_eq_two_of_erase_subset {V : Type*} [DecidableEq V]
    {A B C e : Finset V} {v : V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C) (hve : v ∈ e) (he3 : #e = 3)
    (hsub : e.erase v ⊆ A ∪ B ∪ C) : #(e ∩ A) + #(e ∩ B) + #(e ∩ C) = 2 := by
  have hd1 : Disjoint (e ∩ A) (e ∩ B) := Disjoint.mono inter_subset_right inter_subset_right hAB
  have hd2 : Disjoint (e ∩ A ∪ e ∩ B) (e ∩ C) := disjoint_union_left.mpr
    ⟨Disjoint.mono inter_subset_right inter_subset_right hAC,
     Disjoint.mono inter_subset_right inter_subset_right hBC⟩
  have heq : (e ∩ A) ∪ (e ∩ B) ∪ (e ∩ C) = e.erase v := by
    ext w; simp only [mem_union, mem_inter, mem_erase]
    refine ⟨?_, fun ⟨hwv, hwe⟩ ↦ ?_⟩
    · rintro ((⟨hwe, hw⟩ | ⟨hwe, hw⟩) | ⟨hwe, hw⟩)
      exacts [⟨fun h ↦ hvA (h ▸ hw), hwe⟩, ⟨fun h ↦ hvB (h ▸ hw), hwe⟩, ⟨fun h ↦ hvC (h ▸ hw), hwe⟩]
    · have hw := hsub (mem_erase.mpr ⟨hwv, hwe⟩); simp only [mem_union] at hw; tauto
  rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, heq, card_erase_of_mem hve, he3]

private lemma extend_tripartition_of_dense_link {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ generalizedTriangle.Embeds H)
    {v : V} {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hunion : A ∪ B ∪ C = Finset.univ.erase v)
    (havoid : ∀ e ∈ H.edges, v ∉ e → IsCrossTriple A B C e)
    (hclaimA : ∀ e ∈ H.incEdges v, #(e ∩ A) ≤ 1 ∧ #(e ∩ B) ≤ 1 ∧ #(e ∩ C) ≤ 1)
    (hdense : ∀ x ∈ A,
      max #B #C + #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) <
        #((B ×ˢ C).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges)) :
    H.IsTripartite3 := by
  have hv_not : v ∉ A ∧ v ∉ B ∧ v ∉ C := by
    have h := hunion.symm ▸ notMem_erase v univ; simp only [mem_union, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hpart : IsTripartition (insert v A) B C := by
    refine isTripartition_iff.mpr ⟨disjoint_insert_left.mpr ⟨hv_not.2.1, hAB⟩,
      disjoint_insert_left.mpr ⟨hv_not.2.2, hAC⟩, hBC, ?_⟩
    ext w; simp only [mem_union, mem_insert, mem_univ, iff_true]
    by_cases hwv : w = v; · left; left; left; exact hwv
    have hw : w ∈ A ∪ B ∪ C := hunion.symm ▸ mem_erase.mpr ⟨hwv, mem_univ w⟩
    simp only [mem_union] at hw; tauto
  refine isTripartite3_iff.mpr ⟨insert v A, B, C, hpart, fun e he ↦ ?_⟩
  by_cases hve : v ∈ e
  · rcases hclaimA e (mem_incEdges_iff.mpr ⟨he, hve⟩) with ⟨hA1, hB1, hC1⟩
    have hsum := card_inter_add_eq_two_of_erase_subset hAB hAC hBC hv_not.1 hv_not.2.1 hv_not.2.2
      hve (H.edge_card e he) (hunion ▸ erase_subset_erase v (subset_univ e))
    have hA0 : #(e ∩ A) = 0 := by
      by_contra hpos
      obtain ⟨x, hx⟩ := card_eq_one.mp (by omega : #(e ∩ A) = 1)
      have hx_mem := mem_inter.mp (hx.symm ▸ mem_singleton_self x)
      have hxd := hdense x hx_mem.2
      have hxv : x ≠ v := fun h ↦ hv_not.1 (by subst h; exact hx_mem.2)
      by_cases hBpos : #(e ∩ B) = 1
      · obtain ⟨y, hy⟩ := card_eq_one.mp hBpos
        have hy_mem := mem_inter.mp (hy.symm ▸ mem_singleton_self y)
        have hxy : x ≠ y := fun h ↦
          Finset.disjoint_left.mp hAB hx_mem.2 (by subst h; exact hy_mem.2)
        have hyv : y ≠ v := fun h ↦ hv_not.2.1 (by subst h; exact hy_mem.2)
        have he_eq := (eq_triple_of_mem (H.edge_card e he) hxy hxv hyv hx_mem.1 hy_mem.1 hve).symm
        exact no_cross_part_link_edge_of_dense_link hfree hAB hAC hBC hv_not.1 hv_not.2.1 hv_not.2.2
          hx_mem.2 hy_mem.2 (he_eq ▸ he) (by have := le_max_right #B #C; omega)
      · obtain ⟨z, hz⟩ := card_eq_one.mp (by omega : #(e ∩ C) = 1)
        have hz_mem := mem_inter.mp (hz.symm ▸ mem_singleton_self z)
        have hxz : x ≠ z := fun h ↦
          Finset.disjoint_left.mp hAC hx_mem.2 (by subst h; exact hz_mem.2)
        have hzv : z ≠ v := fun h ↦ hv_not.2.2 (by subst h; exact hz_mem.2)
        have he_eq := (eq_triple_of_mem (H.edge_card e he) hxz hxv hzv hx_mem.1 hz_mem.1 hve).symm
        have hsw1 := card_filter_swap_prod (fun p : V × V ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges)
          C B fun b c ↦ by
            have : ({x, b, c} : Finset V) = {x, c, b} := by
              ext w; simp only [mem_insert, mem_singleton]; tauto
            rw [this]
        have hsw2 := card_filter_swap_prod (fun p : V × V ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges)
          C B fun b c ↦ by
            have : ({v, b, c} : Finset V) = {v, c, b} := by
              ext w; simp only [mem_insert, mem_singleton]; tauto
            rw [this]
        exact no_cross_part_link_edge_of_dense_link hfree hAC hAB hBC.symm
          hv_not.1 hv_not.2.2 hv_not.2.1 hx_mem.2 hz_mem.2 (he_eq ▸ he)
          (by rw [hsw1, hsw2]; have := le_max_left #B #C; omega)
    have heA_eq : e ∩ insert v A = {v} := by
      ext w; simp only [mem_inter, mem_insert, mem_singleton]
      refine ⟨fun ⟨hwe, hw⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hve, Or.inl rfl⟩⟩
      rcases hw with rfl | hwA
      exacts [rfl, absurd (card_pos.mpr ⟨w, mem_inter.mpr ⟨hwe, hwA⟩⟩) (by omega)]
    rw [isCrossTriple_iff, heA_eq, card_singleton]; omega
  · have heA_eq : e ∩ insert v A = e ∩ A := by
      ext w; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hwe, hw⟩ ↦ hw.elim (fun h ↦ absurd (h ▸ hwe) hve) (fun h ↦ ⟨hwe, h⟩),
        fun ⟨hwe, hw⟩ ↦ ⟨hwe, Or.inr hw⟩⟩
    rw [isCrossTriple_iff, heA_eq]; exact isCrossTriple_iff.mp (havoid e he hve)

private lemma miss_bound_of_degree_lower {V : Type*} [DecidableEq V]
    {H H₀ : UniformHypergraph 3 V} (hH₀_sub : H₀.edges ⊆ H.edges)
    {v : V} {A B C : Finset V} {m : ℕ}
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C) (hvA : v ∉ A)
    (hcr : ∀ e ∈ H₀.edges, IsCrossTriple A B C e)
    (hB_le : (#B : ℝ) ≤ (103 / 300 : ℝ) * (m : ℝ)) (hC_le : (#C : ℝ) ≤ (103 / 300 : ℝ) * (m : ℝ))
    (hdeg_u : ∀ u : V, u ≠ v →
      (1 / 9 - 1 / 100000 : ℝ) * (m : ℝ) ^ 2 - 2 * (m : ℝ) ≤ (H₀.degree u : ℝ))
    (hm_real : (349999 : ℝ) ≤ (m : ℝ)) :
    ∀ u ∈ A, (#((B ×ˢ C).filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
      (1 / 100 : ℝ) * (m : ℝ) ^ 2 := fun u huA ↦ by
  have h1 := card_miss_pairs_add_degree_le hH₀_sub dBC
    (Finset.disjoint_left.mp dAB huA) (Finset.disjoint_left.mp dAC huA)
    fun e he ↦ ⟨(isCrossTriple_iff.mp (hcr e (mem_incEdges_iff.mp he).1)).2.1,
      (isCrossTriple_iff.mp (hcr e (mem_incEdges_iff.mp he).1)).2.2⟩
  have hle_r : ((#((B ×ˢ C).filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) +
      H₀.degree u : ℕ) : ℝ) ≤ ((#B * #C : ℕ) : ℝ) := Nat.cast_le.mpr h1
  push_cast at hle_r
  have h3 := hdeg_u u fun h ↦ hvA (by subst h; exact huA)
  have hB0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ (#C : ℝ) := Nat.cast_nonneg _
  nlinarith

universe u in
/-- **Quantitative vertex-extendability of `F_5`**: if `H` is an `F_5`-free 3-uniform hypergraph
on `|V| ≥ 350000` vertices with `δ(H) ≥ (2 / 9 - 1 / 50000) * C(|V| - 1, 2)` and `H[V \ {v}]` is
tripartite for some vertex `v : V`, then `H` itself is tripartite. -/
theorem isTripartite3_of_induce_erase_isTripartite3_minDegree_ge_threshold
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (hN : 350000 ≤ Fintype.card V) (H : UniformHypergraph 3 V)
    (hfree : ¬ generalizedTriangle.Embeds H)
    (hdeg : (2 / 9 - 1 / 50000 : ℝ) * (((Fintype.card V - 1).choose 2 : ℕ) : ℝ) ≤
      (H.minDegree : ℝ))
    (v : V) (htri : (H.induce (Finset.univ.erase v)).IsTripartite3) : H.IsTripartite3 := by
  set n : ℕ := Fintype.card V
  set m : ℕ := n - 1
  have hm_ge : 349999 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_real : (349999 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hn_eq : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (by omega : n = m + 1)
  obtain ⟨U₁, U₂, U₃, h12, h13, h23, hunion, hcross⟩ :=
    erase_tripartition_of_induce_erase_isTripartite3 htri
  let H₀ := H.induce (Finset.univ.erase v)
  have hH₀_sub : H₀.edges ⊆ H.edges := fun _ he ↦ (mem_induce_edges_iff.mp he).1
  have hsum_parts : (#U₁ : ℝ) + (#U₂ : ℝ) + (#U₃ : ℝ) = (m : ℝ) := by
    have hu : #(U₁ ∪ U₂ ∪ U₃) = #U₁ + #U₂ + #U₃ := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩), card_union_of_disjoint h12]
    have hcard_u : #(U₁ ∪ U₂ ∪ U₃) = m := by
      rw [hunion, card_erase_of_mem (mem_univ v), card_univ]
    exact_mod_cast hu.symm.trans hcard_u
  have hH₀_le_prod : (#H₀.edges : ℝ) ≤ (#U₁ : ℝ) * (#U₂ : ℝ) * (#U₃ : ℝ) := by
    exact_mod_cast card_crossTriples_of_disjoint_le h12 h13 h23
      fun e he ↦ ⟨H₀.edge_card e he, hcross e he⟩
  have hH₀_lower : (1 / 27 - 1 / 150000 : ℝ) * (m : ℝ) ^ 3 ≤ (#H₀.edges : ℝ) := by
    have hhand : n * H.minDegree ≤ 3 * #H.edges := H.card_mul_minDegree_le
    have hsplit : #H₀.edges + H.degree v = #H.edges := card_edges_induce_erase_add_degree H v
    have hdegv : H.degree v ≤ m.choose 2 := degree_le_choose_two H v
    have h1 : (n : ℝ) * (H.minDegree : ℝ) ≤ 3 * (#H₀.edges : ℝ) + 3 * (m.choose 2 : ℝ) := by
      exact_mod_cast (by omega : n * H.minDegree ≤ 3 * #H₀.edges + 3 * m.choose 2)
    have h2 := (mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg n)).trans h1
    rw [cast_choose_two_exact m, hn_eq] at h2; nlinarith
  have hprod_lower := hH₀_lower.trans hH₀_le_prod
  have hU1_bal := abs_sub_div_three_le_of_mul_ge (a := (#U₁ : ℝ)) (b := (#U₂ : ℝ))
    (c := (#U₃ : ℝ)) (γ := 1 / 150000) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hm_pos (by norm_num : (0 : ℝ) ≤ 1 / 100) hsum_parts hprod_lower
    (by norm_num)
  have hU2_bal := abs_sub_div_three_le_of_mul_ge (a := (#U₂ : ℝ)) (b := (#U₁ : ℝ))
    (c := (#U₃ : ℝ)) (γ := 1 / 150000) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hm_pos (by norm_num : (0 : ℝ) ≤ 1 / 100)
    (by linarith) (by linarith) (by norm_num)
  have hU3_bal := abs_sub_div_three_le_of_mul_ge (a := (#U₃ : ℝ)) (b := (#U₁ : ℝ))
    (c := (#U₂ : ℝ)) (γ := 1 / 150000) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hm_pos (by norm_num : (0 : ℝ) ≤ 1 / 100)
    (by linarith) (by linarith) (by norm_num)
  rw [abs_le] at hU1_bal hU2_bal hU3_bal
  have hU1_lo : (97 / 300 : ℝ) * (m : ℝ) ≤ (#U₁ : ℝ) := by linarith only [hU1_bal.1]
  have hU1_hi : (#U₁ : ℝ) ≤ (103 / 300 : ℝ) * (m : ℝ) := by linarith only [hU1_bal.2]
  have hU2_lo : (97 / 300 : ℝ) * (m : ℝ) ≤ (#U₂ : ℝ) := by linarith only [hU2_bal.1]
  have hU2_hi : (#U₂ : ℝ) ≤ (103 / 300 : ℝ) * (m : ℝ) := by linarith only [hU2_bal.2]
  have hU3_lo : (97 / 300 : ℝ) * (m : ℝ) ≤ (#U₃ : ℝ) := by linarith only [hU3_bal.1]
  have hU3_hi : (#U₃ : ℝ) ≤ (103 / 300 : ℝ) * (m : ℝ) := by linarith only [hU3_bal.2]
  have hv_not : v ∉ U₁ ∧ v ∉ U₂ ∧ v ∉ U₃ := by
    have h := hunion.symm ▸ notMem_erase v univ; simp only [mem_union, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hdeg_u_lower : ∀ u : V, u ≠ v →
      (1 / 9 - 1 / 100000 : ℝ) * (m : ℝ) ^ 2 - 2 * (m : ℝ) ≤ (H₀.degree u : ℝ) := fun u huv ↦ by
    have hsplit : H.degree u ≤ H₀.degree u + H.codegree {u, v} :=
      degree_le_induce_erase_add_codegree H
    have hco : H.codegree {u, v} ≤ m - 1 := by
      simpa [n, m, show n - 2 = m - 1 by omega] using H.codegree_pair_le_choose (by decide) huv
    have hmin := H.minDegree_le_degree u
    have h2 := hdeg.trans (by exact_mod_cast (by omega : H.minDegree ≤ H₀.degree u + m) :
      (H.minDegree : ℝ) ≤ (H₀.degree u : ℝ) + (m : ℝ))
    rw [cast_choose_two_exact m] at h2; linarith only [h2, hm_pos.le]
  have hmiss1 := miss_bound_of_degree_lower hH₀_sub h12 h13 h23 hv_not.1 hcross
    hU2_hi hU3_hi hdeg_u_lower hm_real
  have hmiss2 := miss_bound_of_degree_lower hH₀_sub h12.symm h23 h13 hv_not.2.1
    (fun e he ↦ by have := hcross e he; simp only [isCrossTriple_iff] at this ⊢; tauto)
    hU1_hi hU3_hi hdeg_u_lower hm_real
  have hmiss3 := miss_bound_of_degree_lower hH₀_sub h13.symm h23.symm h12 hv_not.2.2
    (fun e he ↦ by have := hcross e he; simp only [isCrossTriple_iff] at this ⊢; tauto)
    hU1_hi hU2_hi hdeg_u_lower hm_real
  have hclaimA_all : ∀ e ∈ H.incEdges v, #(e ∩ U₁) ≤ 1 ∧ #(e ∩ U₂) ≤ 1 ∧ #(e ∩ U₃) ≤ 1 :=
    fun e he ↦
      ⟨card_inter_le_one_of_miss_le hfree hm_real (mem_incEdges_iff.mp he).1 h12 h13 h23
        (by linarith) (by linarith) (by linarith) (by linarith) hmiss1,
       card_inter_le_one_of_miss_le hfree hm_real (mem_incEdges_iff.mp he).1 h12.symm h23 h13
        (by linarith) (by linarith) (by linarith) (by linarith) hmiss2,
       card_inter_le_one_of_miss_le hfree hm_real (mem_incEdges_iff.mp he).1 h13.symm h23.symm h12
        (by linarith) (by linarith) (by linarith) (by linarith) hmiss3⟩
  have hdegv_ge : (1 / 10 : ℝ) * (m : ℝ) ^ 2 ≤ (H.degree v : ℝ) := by
    have h2 := hdeg.trans (by exact_mod_cast H.minDegree_le_degree v :
      (H.minDegree : ℝ) ≤ (H.degree v : ℝ))
    rw [cast_choose_two_exact m] at h2
    have hsub : 0 ≤ ((m : ℝ) - 349999) * (m : ℝ) := mul_nonneg (by linarith) hm_pos.le
    linarith only [h2, hsub]
  have hcov : H.degree v ≤
      #((U₂ ×ˢ U₃).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) +
      #((U₁ ×ˢ U₃).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) +
      #((U₁ ×ˢ U₂).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) := by
    have hsub_inc : H.incEdges v ⊆
        ((H.incEdges v).filter fun e ↦ #(e ∩ U₂) = 1 ∧ #(e ∩ U₃) = 1) ∪
        ((H.incEdges v).filter fun e ↦ #(e ∩ U₁) = 1 ∧ #(e ∩ U₃) = 1) ∪
        ((H.incEdges v).filter fun e ↦ #(e ∩ U₁) = 1 ∧ #(e ∩ U₂) = 1) := fun e he ↦ by
      rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
      rcases hclaimA_all e he with ⟨h1, h2, h3⟩
      have hsum := card_inter_add_eq_two_of_erase_subset h12 h13 h23 hv_not.1 hv_not.2.1 hv_not.2.2
        hve (H.edge_card e heH) (hunion ▸ erase_subset_erase v (subset_univ e))
      by_cases h10 : #(e ∩ U₁) = 0
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he, by omega, by omega⟩))
      · by_cases h20 : #(e ∩ U₂) = 0
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he, by omega, by omega⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨he, by omega, by omega⟩)
    rw [degree_def]
    exact ((card_le_card hsub_inc).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))).trans
      (Nat.add_le_add (Nat.add_le_add
        (card_incEdges_filter_part_le Subset.rfl h23 hv_not.2.1 hv_not.2.2)
        (card_incEdges_filter_part_le Subset.rfl h13 hv_not.1 hv_not.2.2))
        (card_incEdges_filter_part_le Subset.rfl h12 hv_not.1 hv_not.2.1))
  have hcov_r : (1 / 10 : ℝ) * (m : ℝ) ^ 2 ≤
      (#((U₂ ×ˢ U₃).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) : ℝ) +
      (#((U₁ ×ˢ U₃).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) : ℝ) +
      (#((U₁ ×ˢ U₂).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) : ℝ) :=
    hdegv_ge.trans (by exact_mod_cast hcov)
  have h1_lt : ∀ {A B C : Finset V},
      (#B : ℝ) ≤ (103 / 300 : ℝ) * (m : ℝ) → (#C : ℝ) ≤ (103 / 300 : ℝ) * (m : ℝ) →
      (1 / 30 : ℝ) * (m : ℝ) ^ 2 ≤
        (#((B ×ˢ C).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) : ℝ) →
      (∀ u ∈ A, (#((B ×ˢ C).filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
        (1 / 100 : ℝ) * (m : ℝ) ^ 2) →
      ∀ x ∈ A, max #B #C + #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) <
        #((B ×ˢ C).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) := by
    intro A B C hBlo hClo hL hmiss x hx
    have hmiss_x := hmiss x hx
    have hmax_r : max (#B : ℝ) (#C : ℝ) ≤ (103 / 300 : ℝ) * (m : ℝ) := max_le hBlo hClo
    have hsq : (0 : ℝ) ≤ ((m : ℝ) - 349999) * (m : ℝ) := mul_nonneg (by linarith) hm_pos.le
    exact_mod_cast (by linarith only [hmiss_x, hmax_r, hsq, hm_real, hL] :
      max (#B : ℝ) (#C : ℝ) +
        (#((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) <
      (#((B ×ˢ C).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) : ℝ))
  have h_orig_avoid : ∀ e ∈ H.edges, v ∉ e → IsCrossTriple U₁ U₂ U₃ e := fun e he hve ↦
    hcross e (mem_induce_edges_iff.mpr ⟨he, subset_erase.mpr ⟨subset_univ e, hve⟩⟩)
  by_cases hL23 : (1 / 30 : ℝ) * (m : ℝ) ^ 2 ≤
      (#((U₂ ×ˢ U₃).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) : ℝ)
  · exact extend_tripartition_of_dense_link hfree h12 h13 h23 hunion h_orig_avoid hclaimA_all
      (h1_lt hU2_hi hU3_hi hL23 hmiss1)
  · by_cases hL13 : (1 / 30 : ℝ) * (m : ℝ) ^ 2 ≤
        (#((U₁ ×ˢ U₃).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) : ℝ)
    · exact extend_tripartition_of_dense_link hfree h12.symm h23 h13
        (by ext w; simp only [mem_union]; rw [← hunion]; simp only [mem_union]; tauto)
        (fun e he hve ↦ by have := h_orig_avoid e he hve; simp only [isCrossTriple_iff] at *; tauto)
        (fun e he ↦ ⟨(hclaimA_all e he).2.1, (hclaimA_all e he).1, (hclaimA_all e he).2.2⟩)
        (h1_lt hU1_hi hU3_hi hL13 hmiss2)
    · have hL12 : (1 / 30 : ℝ) * (m : ℝ) ^ 2 ≤
          (#((U₁ ×ˢ U₂).filter fun p ↦ ({v, p.1, p.2} : Finset V) ∈ H.edges) : ℝ) := by
        linarith only [hcov_r, not_le.mp hL23, not_le.mp hL13]
      exact extend_tripartition_of_dense_link hfree h13.symm h23.symm h12
        (by ext w; simp only [mem_union]; rw [← hunion]; simp only [mem_union]; tauto)
        (fun e he hve ↦ by have := h_orig_avoid e he hve; simp only [isCrossTriple_iff] at *; tauto)
        (fun e he ↦ ⟨(hclaimA_all e he).2.2, (hclaimA_all e he).1, (hclaimA_all e he).2.1⟩)
        (h1_lt hU1_hi hU2_hi hL12 hmiss3)

universe u in
/-- **Vertex-extendability of `F_5` (Liu–Mubayi–Reiher 2023)**: there exist `N₀ : ℕ` and `ζ > 0`
such that if `H` is an `F_5`-free 3-uniform hypergraph on `|V| ≥ N₀` vertices with
`δ(H) ≥ (2 / 9 - ζ) * C(|V| - 1, 2)` and `H[V \ {v}]` is tripartite for some vertex `v : V`, then
`H` itself is tripartite. -/
theorem isTripartite3_of_induce_erase_isTripartite3_minDegree_ge :
    ∃ N₀ : ℕ, ∃ ζ > 0, ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V],
      N₀ ≤ Fintype.card V →
      ∀ H : UniformHypergraph 3 V,
        ¬ generalizedTriangle.Embeds H →
        (2 / 9 - ζ) * (((Fintype.card V - 1).choose 2 : ℕ) : ℝ) ≤ (H.minDegree : ℝ) →
        ∀ v : V, (H.induce (Finset.univ.erase v)).IsTripartite3 → H.IsTripartite3 :=
  ⟨350000, 1 / 50000, by norm_num, fun hN H hfree hdeg v htri ↦
    isTripartite3_of_induce_erase_isTripartite3_minDegree_ge_threshold hN H hfree hdeg v htri⟩

/-! ### 3. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `balancedTripartite3 6` on `Fin 6` (a `[Nontrivial]` vertex type) is
tripartite (`IsTripartite3`) and achieves `balancedTripartiteCount 6 = 8` hyperedges. -/
theorem isTripartite3_balancedTripartite3_six :
    (balancedTripartite3 6).IsTripartite3 ∧ #(balancedTripartite3 6).edges = 8 :=
  ⟨isTripartite3_balancedTripartite3 6, by
    rw [card_edges_balancedTripartite3, balancedTripartiteCount_def]⟩

/-- Negative witness: the complete 3-uniform hypergraph `complete 3 (Fin 6)` on `Fin 6` is not
tripartite (`¬ IsTripartite3`), since it has `20 > 8` hyperedges. -/
theorem not_isTripartite3_complete_fin6 : ¬ (complete 3 (Fin 6)).IsTripartite3 := fun h ↦ by
  have hle := card_edges_le_balancedTripartiteCount_of_isTripartite3 h
  rw [card_edges_complete, Fintype.card_fin, balancedTripartiteCount_def] at hle
  revert hle; decide

end Witnesses

end TauCeti.UniformHypergraph
