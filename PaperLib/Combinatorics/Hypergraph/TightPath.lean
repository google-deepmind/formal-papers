module

public import PaperLib.Combinatorics.Hypergraph.Uniform

/-!
# Tight Paths and Tight Cycles in Finite Uniform Hypergraphs

This module develops the canonical finite `r`-uniform tight paths $P_\ell^{(r)}$ on `Fin l` and
tight cycles $C_m^{(r)}$ on `Fin m` on top of `TauCeti.UniformHypergraph`, together with the cyclic
covering embedding on arbitrary finite sets:

1. **`r`-uniform tight paths on `Fin l`**: contiguous length-`r` windows `tightPathEdge r l i`,
   membership and cardinality characterizations (`mem_tightPathEdge_iff`, `card_tightPathEdge`),
   window injectivity (`tightPathEdge_injective`), consecutive-edge overlap
   (`tightPathEdge_inter_succ`, `card_inter_tightPathEdge_succ`), the `r`-uniform tight-path
   hypergraph `tightPath r l`, exact edge count (`card_edges_tightPath`), neighboring-edge overlap
   (`exists_other_edge_inter_eq_sub_one_tightPath`, `exists_other_edge_inter_ge_tightPath`), and
   the companion `Hypergraph` `Set.ncard` overlap theorem on `(tightPath r l).toHypergraph`
   (`exists_other_edge_ncard_inter_ge_toHypergraph_tightPath`).
2. **Cyclic arcs, `r`-uniform tight cycles on `Fin m`, and cyclic covering embeddings**:
   length-`q` cyclic arcs `cyclicArcFinset m q i`, cardinality and injectivity
   (`card_cyclicArcFinset`, `cyclicArcFinset_injective`), consecutive-arc overlap
   (`cyclicArcFinset_inter_succ`, `card_inter_cyclicArcFinset_succ`), the `r`-uniform tight-cycle
   hypergraph `tightCycle r m hrm`, its exact edge count (`card_edges_tightCycle`), and the general
   cyclic covering embedding `exists_emb_powersetCard_mem` on arbitrary finite sets.
3. **Non-vacuity and sharpness witnesses**: concrete witnesses on `Fin 3`, `Fin 4`, and `Fin 5`
   verifying positive counts, neighbor overlaps, and sharpness of the strict bounds `r < l`,
   `r < m`, and `q < #S`.

## Main declarations

- `TauCeti.UniformHypergraph.tightPathEdge`, `tightPath`
- `TauCeti.UniformHypergraph.card_tightPathEdge`, `tightPathEdge_injective`,
  `card_inter_tightPathEdge_succ`, `tightPath_eq_empty_of_lt`, `card_edges_tightPath`,
  `edges_tightPath_nonempty`, `exists_other_edge_inter_eq_sub_one_tightPath`,
  `exists_other_edge_inter_ge_tightPath`,
  `exists_other_edge_ncard_inter_ge_toHypergraph_tightPath`
- `TauCeti.UniformHypergraph.cyclicArcFinset`, `tightCycle`
- `TauCeti.UniformHypergraph.mem_cyclicArcFinset_self`, `card_cyclicArcFinset`,
  `cyclicArcFinset_injective`, `card_inter_cyclicArcFinset_succ`, `card_edges_tightCycle`,
  `exists_other_edge_inter_eq_sub_one_tightCycle`, `exists_emb_powersetCard_mem`
- `TauCeti.UniformHypergraph.tightPath_three_five_witness`,
  `not_exists_other_edge_tightPath_three_three`, `tightCycle_two_four_witness`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### `r`-uniform tight paths on `Fin l` -/

section TightPath

/-- The contiguous length-`r` vertex window `{j : Fin l | i ≤ j < i + r}` starting at index `i`. -/
def tightPathEdge (r l i : ℕ) : Finset (Fin l) :=
  univ.filter (fun j : Fin l ↦ i ≤ j.val ∧ j.val < i + r)

/-- Definitional unfolding of `tightPathEdge r l i`. -/
lemma tightPathEdge_def (r l i : ℕ) :
    tightPathEdge r l i = univ.filter (fun j : Fin l ↦ i ≤ j.val ∧ j.val < i + r) := by rfl

/-- Membership characterization of `tightPathEdge r l i`. -/
@[simp, grind =] lemma mem_tightPathEdge_iff {r l i : ℕ} {j : Fin l} :
    j ∈ tightPathEdge r l i ↔ i ≤ j.val ∧ j.val < i + r := by
  simp [tightPathEdge_def]

/-- A width-`0` tight-path window is empty. -/
@[simp, grind =] lemma tightPathEdge_zero (l i : ℕ) : tightPathEdge 0 l i = ∅ := by
  ext j
  simp

/-- A tight-path window `tightPathEdge r l i` lying inside `Fin l` (`i + r ≤ l`) has cardinality
`r`. -/
theorem card_tightPathEdge {r l i : ℕ} (hi : i + r ≤ l) : #(tightPathEdge r l i) = r := by
  have hbij : #(tightPathEdge r l i) = #(range r) := by
    refine card_bij (fun j _ ↦ j.val - i) ?_ ?_ ?_
    · intro j hj
      have hj' := mem_tightPathEdge_iff.mp hj
      exact mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := mem_tightPathEdge_iff.mp hj₁
      have h2 := mem_tightPathEdge_iff.mp hj₂
      exact Fin.ext (by omega)
    · intro k hk
      have hkr : k < r := mem_range.mp hk
      exact ⟨⟨i + k, by omega⟩, mem_tightPathEdge_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        by simp⟩
  rw [hbij, card_range]

/-- For `1 ≤ r`, distinct starting positions within `Fin l` yield distinct tight-path edges. -/
theorem tightPathEdge_injective {r l i₁ i₂ : ℕ} (hr : 1 ≤ r) (hi₁ : i₁ + r ≤ l)
    (hi₂ : i₂ + r ≤ l) (h : tightPathEdge r l i₁ = tightPathEdge r l i₂) : i₁ = i₂ := by
  have h1 : (⟨i₁, by omega⟩ : Fin l) ∈ tightPathEdge r l i₂ :=
    h ▸ mem_tightPathEdge_iff.mpr ⟨le_rfl, by dsimp; omega⟩
  have h2 : (⟨i₂, by omega⟩ : Fin l) ∈ tightPathEdge r l i₁ :=
    h.symm ▸ mem_tightPathEdge_iff.mpr ⟨le_rfl, by dsimp; omega⟩
  have hle₁ : i₂ ≤ i₁ := (mem_tightPathEdge_iff.mp h1).1
  have hle₂ : i₁ ≤ i₂ := (mem_tightPathEdge_iff.mp h2).1
  omega

/-- Consecutive tight-path windows intersect in the shifted window of width `r - 1`. -/
lemma tightPathEdge_inter_succ (r l i : ℕ) :
    tightPathEdge r l i ∩ tightPathEdge r l (i + 1) = tightPathEdge (r - 1) l (i + 1) := by
  ext j
  simp only [mem_inter, mem_tightPathEdge_iff]
  omega

/-- Consecutive tight-path edges starting at `i` and `i + 1` share exactly `r - 1` vertices
whenever `i + r ≤ l`. -/
theorem card_inter_tightPathEdge_succ {r l i : ℕ} (hi : i + r ≤ l) :
    #(tightPathEdge r l i ∩ tightPathEdge r l (i + 1)) = r - 1 := by
  rw [tightPathEdge_inter_succ]
  rcases r with _ | r
  · simp
  · exact card_tightPathEdge (by omega)

/-- The canonical **`r`-uniform tight path** $P_\ell^{(r)}$ on `Fin l`, whose hyperedges are the
contiguous `r`-element windows `tightPathEdge r l i` for `i + r ≤ l` (and empty when `l < r`). -/
def tightPath (r l : ℕ) : UniformHypergraph r (Fin l) where
  edges := if r ≤ l then (range (l + 1 - r)).image (tightPathEdge r l) else ∅
  edge_card e he := by
    split_ifs at he with hrl
    · rcases mem_image.mp he with ⟨i, hi, rfl⟩
      exact card_tightPathEdge (by rw [mem_range] at hi; omega)
    · exact absurd he (notMem_empty e)

/-- Definitional unfolding of `tightPath r l`. -/
lemma tightPath_def (r l : ℕ) :
    tightPath r l =
      ⟨if r ≤ l then (range (l + 1 - r)).image (tightPathEdge r l) else ∅,
        fun e he ↦ by
          split_ifs at he with hrl
          · rcases mem_image.mp he with ⟨i, hi, rfl⟩
            exact card_tightPathEdge (by rw [mem_range] at hi; omega)
          · exact absurd he (notMem_empty e)⟩ := by
  rfl

/-- The hyperedge finset of `tightPath r l`. -/
lemma edges_tightPath (r l : ℕ) :
    (tightPath r l).edges =
      if r ≤ l then (range (l + 1 - r)).image (tightPathEdge r l) else ∅ := by
  rfl

/-- Membership characterization of `(tightPath r l).edges`. -/
@[simp, grind =] lemma mem_tightPath_edges_iff {r l : ℕ} {e : Finset (Fin l)} :
    e ∈ (tightPath r l).edges ↔ ∃ i : ℕ, i + r ≤ l ∧ e = tightPathEdge r l i := by
  rw [edges_tightPath]
  split_ifs with hrl
  · rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [mem_range] at hi; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, mem_range.mpr (by omega), rfl⟩
  · simp only [notMem_empty, false_iff]
    rintro ⟨i, hi, _⟩
    omega

/-- When `l < r`, `tightPath r l` has no edges and equals `empty r (Fin l)`. -/
theorem tightPath_eq_empty_of_lt {r l : ℕ} (h : l < r) :
    tightPath r l = empty r (Fin l) := by
  ext e
  rw [edges_tightPath, edges_empty]
  split_ifs with hrl
  · omega
  · rfl

/-- For `1 ≤ r ≤ l`, the tight path `tightPath r l` has exactly `l + 1 - r` hyperedges. -/
theorem card_edges_tightPath {r l : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) :
    #(tightPath r l).edges = l + 1 - r := by
  rw [edges_tightPath]
  split_ifs
  rw [card_image_of_injOn, card_range]
  intro i₁ hi₁ i₂ hi₂ hEq
  rw [mem_coe, mem_range] at hi₁ hi₂
  exact tightPathEdge_injective hr (by omega) (by omega) hEq

/-- Whenever `r ≤ l`, the tight path `tightPath r l` has at least one hyperedge. -/
theorem edges_tightPath_nonempty {r l : ℕ} (hrl : r ≤ l) : (tightPath r l).edges.Nonempty :=
  ⟨tightPathEdge r l 0, mem_tightPath_edges_iff.mpr ⟨0, by omega, rfl⟩⟩

/-- In a nontrivial tight path (`1 ≤ r < l`), every hyperedge shares exactly `r - 1` vertices with
another hyperedge of the path. -/
theorem exists_other_edge_inter_eq_sub_one_tightPath {r l : ℕ} (hr : 1 ≤ r) (hrl : r < l)
    {e : Finset (Fin l)} (he : e ∈ (tightPath r l).edges) :
    ∃ e' ∈ (tightPath r l).edges, e' ≠ e ∧ #(e ∩ e') = r - 1 := by
  rcases mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
  by_cases hsucc : i + 1 + r ≤ l
  · refine ⟨tightPathEdge r l (i + 1), mem_tightPath_edges_iff.mpr ⟨i + 1, hsucc, rfl⟩,
      fun hEq ↦ ?_, card_inter_tightPathEdge_succ hi⟩
    have := tightPathEdge_injective hr hsucc hi hEq
    omega
  · have hi_pos : 1 ≤ i := by omega
    refine ⟨tightPathEdge r l (i - 1), mem_tightPath_edges_iff.mpr ⟨i - 1, by omega, rfl⟩,
      fun hEq ↦ ?_, ?_⟩
    · have := tightPathEdge_injective hr (by omega) hi hEq
      omega
    · have hstep : i = i - 1 + 1 := by omega
      rw [inter_comm, hstep]
      exact card_inter_tightPathEdge_succ (by omega)

/-- In a nontrivial tight path (`1 ≤ r < l`), every hyperedge shares at least `r - 1` vertices with
another hyperedge of the path. -/
theorem exists_other_edge_inter_ge_tightPath {r l : ℕ} (hr : 1 ≤ r) (hrl : r < l)
    {e : Finset (Fin l)} (he : e ∈ (tightPath r l).edges) :
    ∃ e' ∈ (tightPath r l).edges, e' ≠ e ∧ r - 1 ≤ #(e ∩ e') := by
  rcases exists_other_edge_inter_eq_sub_one_tightPath hr hrl he with ⟨e', he', hne, hcard⟩
  exact ⟨e', he', hne, hcard.symm.le⟩

/-- Companion `Hypergraph` statement: in `(tightPath r l).toHypergraph` with `1 ≤ r < l`, every
edge intersects another edge in at least `r - 1` vertices (measured by `Set.ncard`). -/
theorem exists_other_edge_ncard_inter_ge_toHypergraph_tightPath {r l : ℕ} (hr : 1 ≤ r)
    (hrl : r < l) {e : Set (Fin l)} (he : e ∈ (tightPath r l).toHypergraph.edgeSet) :
    ∃ e' ∈ (tightPath r l).toHypergraph.edgeSet, e' ≠ e ∧ r - 1 ≤ (e ∩ e').ncard := by
  rw [toHypergraph_edgeSet] at he
  rcases he with ⟨f, hf, rfl⟩
  rcases exists_other_edge_inter_ge_tightPath hr hrl hf with ⟨f', hf', hne, hcard⟩
  refine ⟨(f' : Set (Fin l)), coe_mem_toHypergraph_edgeSet.mpr hf',
    fun hEq ↦ hne (Finset.coe_injective hEq), ?_⟩
  rw [← Finset.coe_inter, Set.ncard_coe_finset]
  exact hcard

end TightPath

/-! ### Cyclic arcs, `r`-uniform tight cycles, and cyclic covering embeddings -/

section TightCycle

private lemma eq_of_add_mod_eq {m a b c : ℕ} (hb : b < m) (hc : c < m)
    (h : (a + b) % m = (a + c) % m) : b = c := by
  have h1 : (a + b) % m = (a % m + b) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  have h2 : (a + c) % m = (a % m + c) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hc]
  have hlt : a % m < m := Nat.mod_lt a (by omega)
  have hmod : ∀ x < m, (a % m + x) % m = if a % m + x < m then a % m + x else a % m + x - m := by
    intro x hx
    split_ifs with hsum
    · exact Nat.mod_eq_of_lt hsum
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, hmod b hb, hmod c hc] at h
  split_ifs at h <;> omega

/-- The length-`q` cyclic arc `{(i + j) mod m | j < q}` in `Fin m` starting at `i`. -/
def cyclicArcFinset (m q : ℕ) (i : Fin m) : Finset (Fin m) :=
  (range q).image (fun j ↦ ⟨(i.val + j) % m, Nat.mod_lt _ (Fin.pos i)⟩)

/-- Definitional unfolding of `cyclicArcFinset m q i`. -/
lemma cyclicArcFinset_def (m q : ℕ) (i : Fin m) :
    cyclicArcFinset m q i =
      (range q).image (fun j ↦ ⟨(i.val + j) % m, Nat.mod_lt _ (Fin.pos i)⟩) := by
  rfl

/-- Membership characterization of `cyclicArcFinset m q i`. -/
@[simp, grind =] lemma mem_cyclicArcFinset_iff {m q : ℕ} {i x : Fin m} :
    x ∈ cyclicArcFinset m q i ↔ ∃ j < q, (i.val + j) % m = x.val := by
  rw [cyclicArcFinset_def, mem_image]
  exact ⟨fun ⟨j, hj, hEq⟩ ↦ ⟨j, mem_range.mp hj, congrArg Fin.val hEq⟩,
    fun ⟨j, hj, hEq⟩ ↦ ⟨j, mem_range.mpr hj, Fin.ext hEq⟩⟩

/-- A length-`0` cyclic arc is empty. -/
@[simp, grind =] lemma cyclicArcFinset_zero (m : ℕ) (i : Fin m) :
    cyclicArcFinset m 0 i = ∅ := by
  ext x
  simp

/-- A length-`1` cyclic arc starting at `i` is the singleton `{i}`. -/
@[simp, grind =] lemma cyclicArcFinset_one (m : ℕ) (i : Fin m) :
    cyclicArcFinset m 1 i = {i} := by
  ext x
  simp only [mem_cyclicArcFinset_iff, mem_singleton, Nat.lt_one_iff]
  constructor
  · rintro ⟨j, rfl, hj⟩
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at hj
    exact Fin.ext hj.symm
  · rintro rfl
    exact ⟨0, rfl, by rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]⟩

/-- For `1 ≤ q`, every starting point `i : Fin m` belongs to its own cyclic arc
`cyclicArcFinset m q i`. -/
lemma mem_cyclicArcFinset_self {m q : ℕ} (hq : 1 ≤ q) (i : Fin m) :
    i ∈ cyclicArcFinset m q i :=
  mem_cyclicArcFinset_iff.mpr ⟨0, hq, by rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]⟩

/-- Whenever `q ≤ m`, the cyclic arc `cyclicArcFinset m q i` has cardinality `q`. -/
theorem card_cyclicArcFinset {m q : ℕ} (hqm : q ≤ m) (i : Fin m) :
    #(cyclicArcFinset m q i) = q := by
  rw [cyclicArcFinset_def, card_image_of_injOn, card_range]
  intro j₁ hj₁ j₂ hj₂ hEq
  exact eq_of_add_mod_eq (lt_of_lt_of_le (mem_range.mp hj₁) hqm)
    (lt_of_lt_of_le (mem_range.mp hj₂) hqm) (congrArg Fin.val hEq)

/-- A full-length cyclic arc `cyclicArcFinset m m i` covers all of `Fin m`. -/
@[simp, grind =] lemma cyclicArcFinset_self (m : ℕ) (i : Fin m) :
    cyclicArcFinset m m i = univ :=
  eq_univ_of_card _ (by rw [card_cyclicArcFinset le_rfl i, Fintype.card_fin])

/-- For `1 ≤ q < m`, distinct starting points in `Fin m` produce distinct length-`q` cyclic
arcs. -/
theorem cyclicArcFinset_injective {m q : ℕ} (hq : 1 ≤ q) (hqm : q < m) :
    Function.Injective (cyclicArcFinset m q) := by
  intro i₁ i₂ hEq
  have hi₁ : i₁ ∈ cyclicArcFinset m q i₂ := hEq ▸ mem_cyclicArcFinset_self hq i₁
  rcases mem_cyclicArcFinset_iff.mp hi₁ with ⟨j, hjq, hj⟩
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [Nat.add_zero, Nat.mod_eq_of_lt i₂.isLt] at hj
    exact Fin.ext hj.symm
  · let p : Fin m := ⟨(i₂.val + (j - 1)) % m, Nat.mod_lt _ (Fin.pos i₁)⟩
    have hp₂ : p ∈ cyclicArcFinset m q i₂ :=
      mem_cyclicArcFinset_iff.mpr ⟨j - 1, by omega, rfl⟩
    have hp₁ : p ∈ cyclicArcFinset m q i₁ := hEq.symm ▸ hp₂
    rcases mem_cyclicArcFinset_iff.mp hp₁ with ⟨k, hkq, hk⟩
    have hmod : (i₂.val + (j - 1) + (k + 1)) % m = (i₂.val + (j - 1) + 0) % m := by
      calc (i₂.val + (j - 1) + (k + 1)) % m
          = (i₂.val + j + k) % m := by congr 1; omega
        _ = ((i₂.val + j) % m + k) % m := by rw [Nat.mod_add_mod]
        _ = (i₁.val + k) % m := by rw [hj]
        _ = (i₂.val + (j - 1) + 0) % m := by rw [hk, Nat.add_zero]
    have hzero : k + 1 = 0 := eq_of_add_mod_eq (by omega) (Fin.pos i₁) hmod
    omega

/-- For `q < m`, consecutive cyclic arcs starting at `i` and `(i + 1) mod m` intersect in the
shifted cyclic arc of length `q - 1`. -/
lemma cyclicArcFinset_inter_succ {m q : ℕ} (hqm : q < m) (i : Fin m) :
    cyclicArcFinset m q i ∩
        cyclicArcFinset m q ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ =
      cyclicArcFinset m (q - 1) ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ := by
  ext x
  simp only [mem_inter, mem_cyclicArcFinset_iff]
  constructor
  · rintro ⟨⟨j₁, hj₁, h₁⟩, ⟨j₂, hj₂, h₂⟩⟩
    have h₂' : (i.val + (1 + j₂)) % m = x.val := by
      calc (i.val + (1 + j₂)) % m
          = (i.val + 1 + j₂) % m := by congr 1; omega
        _ = ((i.val + 1) % m + j₂) % m := by rw [Nat.mod_add_mod]
        _ = x.val := h₂
    have heq : j₁ = 1 + j₂ := eq_of_add_mod_eq (by omega) (by omega) (h₁.trans h₂'.symm)
    exact ⟨j₂, by omega, h₂⟩
  · rintro ⟨j, hj, hx⟩
    refine ⟨⟨j + 1, by omega, ?_⟩, ⟨j, by omega, hx⟩⟩
    calc (i.val + (j + 1)) % m
        = (i.val + 1 + j) % m := by congr 1; omega
      _ = ((i.val + 1) % m + j) % m := by rw [Nat.mod_add_mod]
      _ = x.val := hx

/-- For `q < m`, consecutive length-`q` cyclic arcs in `Fin m` overlap in exactly `q - 1`
elements. -/
theorem card_inter_cyclicArcFinset_succ {m q : ℕ} (hqm : q < m) (i : Fin m) :
    #(cyclicArcFinset m q i ∩
        cyclicArcFinset m q ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩) = q - 1 := by
  rw [cyclicArcFinset_inter_succ hqm i, card_cyclicArcFinset (by omega)]

/-- The canonical **`r`-uniform tight cycle** $C_m^{(r)}$ on `Fin m` (with `r ≤ m`), whose
hyperedges are all length-`r` cyclic arcs `cyclicArcFinset m r i`. -/
def tightCycle (r m : ℕ) (hrm : r ≤ m) : UniformHypergraph r (Fin m) where
  edges := univ.image (cyclicArcFinset m r)
  edge_card e he := by
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact card_cyclicArcFinset hrm i

/-- Definitional unfolding of `tightCycle r m hrm`. -/
lemma tightCycle_def (r m : ℕ) (hrm : r ≤ m) :
    tightCycle r m hrm =
      ⟨univ.image (cyclicArcFinset m r),
        fun e he ↦ by
          rcases mem_image.mp he with ⟨i, _, rfl⟩
          exact card_cyclicArcFinset hrm i⟩ := by
  rfl

/-- The hyperedge finset of `tightCycle r m hrm`. -/
lemma edges_tightCycle (r m : ℕ) (hrm : r ≤ m) :
    (tightCycle r m hrm).edges = univ.image (cyclicArcFinset m r) := by
  rfl

/-- Membership characterization of `(tightCycle r m hrm).edges`. -/
@[simp, grind =] lemma mem_tightCycle_edges_iff {r m : ℕ} (hrm : r ≤ m) {e : Finset (Fin m)} :
    e ∈ (tightCycle r m hrm).edges ↔ ∃ i : Fin m, e = cyclicArcFinset m r i := by
  rw [edges_tightCycle, mem_image]
  exact ⟨fun ⟨i, _, hEq⟩ ↦ ⟨i, hEq.symm⟩, fun ⟨i, hEq⟩ ↦ ⟨i, mem_univ i, hEq.symm⟩⟩

/-- For `1 ≤ r < m`, the tight cycle `tightCycle r m hrm.le` has exactly `m` hyperedges. -/
theorem card_edges_tightCycle {r m : ℕ} (hr : 1 ≤ r) (hrm : r < m) :
    #(tightCycle r m hrm.le).edges = m := by
  rw [edges_tightCycle, card_image_of_injective _ (cyclicArcFinset_injective hr hrm),
    card_univ, Fintype.card_fin]

/-- Whenever `1 ≤ m` and `r ≤ m`, the tight cycle `tightCycle r m hrm` has at least one
hyperedge. -/
theorem edges_tightCycle_nonempty {r m : ℕ} (hm : 1 ≤ m) (hrm : r ≤ m) :
    (tightCycle r m hrm).edges.Nonempty :=
  ⟨cyclicArcFinset m r ⟨0, hm⟩, (mem_tightCycle_edges_iff hrm).mpr ⟨⟨0, hm⟩, rfl⟩⟩

/-- When `1 ≤ m` and `r = m`, the tight cycle `tightCycle m m le_rfl` has only the single full
hyperedge `univ`. -/
theorem card_edges_tightCycle_self {m : ℕ} (hm : 1 ≤ m) :
    #(tightCycle m m le_rfl).edges = 1 := by
  have huniv : (tightCycle m m le_rfl).edges = {univ} := by
    ext e
    rw [mem_tightCycle_edges_iff, mem_singleton]
    exact ⟨fun ⟨i, hEq⟩ ↦ hEq.trans (cyclicArcFinset_self m i),
      fun hEq ↦ ⟨⟨0, hm⟩, hEq.trans (cyclicArcFinset_self m ⟨0, hm⟩).symm⟩⟩
  rw [huniv, card_singleton]

/-- In a tight cycle with `1 ≤ r < m`, every hyperedge shares exactly `r - 1` vertices with
another hyperedge of the cycle. -/
theorem exists_other_edge_inter_eq_sub_one_tightCycle {r m : ℕ} (hr : 1 ≤ r) (hrm : r < m)
    {e : Finset (Fin m)} (he : e ∈ (tightCycle r m hrm.le).edges) :
    ∃ e' ∈ (tightCycle r m hrm.le).edges, e' ≠ e ∧ #(e ∩ e') = r - 1 := by
  rcases (mem_tightCycle_edges_iff hrm.le).mp he with ⟨i, rfl⟩
  let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩
  have hji : j ≠ i := by
    intro hEq
    have hval : (i.val + 1) % m = (i.val + 0) % m := by
      simpa [j, Nat.mod_eq_of_lt i.isLt] using congrArg Fin.val hEq
    have h10 : 1 = 0 := eq_of_add_mod_eq (by omega) (Fin.pos i) hval
    omega
  refine ⟨cyclicArcFinset m r j, (mem_tightCycle_edges_iff hrm.le).mpr ⟨j, rfl⟩,
    fun hEq ↦ hji (cyclicArcFinset_injective hr hrm hEq),
    card_inter_cyclicArcFinset_succ hrm i⟩

/-- **Cyclic covering embedding**: for any finite set `S : Finset V` and integer `q ≥ 1` with
either `q = 1 ∧ 1 ≤ #S` or `q < #S`, there exists an injective map `f : S ↪ S.powersetCard q`
such that `x.1 ∈ (f x).1` for every `x : S`. -/
theorem exists_emb_powersetCard_mem {V : Type*} (S : Finset V) {q : ℕ}
    (hq : 1 ≤ q) (hqS : (q = 1 ∧ 1 ≤ #S) ∨ q < #S) :
    ∃ f : S ↪ S.powersetCard q, ∀ x : S, x.val ∈ (f x).val := by
  rcases hqS with ⟨rfl, _⟩ | hlt
  · refine ⟨⟨fun x ↦ ⟨{x.val}, mem_powersetCard.mpr ⟨singleton_subset_iff.mpr x.property,
        card_singleton x.val⟩⟩, ?_⟩, fun x ↦ mem_singleton_self x.val⟩
    intro x y hEq
    exact Subtype.ext (singleton_injective (congrArg Subtype.val hEq))
  · let e : S ≃ Fin #S := S.equivFin
    let g : Fin #S ↪ V := ⟨fun i ↦ (e.symm i).val, Subtype.val_injective.comp e.symm.injective⟩
    have hmem : ∀ x : S, (cyclicArcFinset #S q (e x)).map g ∈ S.powersetCard q := by
      intro x
      refine mem_powersetCard.mpr ⟨fun v hv ↦ ?_, by rw [card_map, card_cyclicArcFinset hlt.le]⟩
      rcases mem_map.mp hv with ⟨i, _, rfl⟩
      exact (e.symm i).property
    refine ⟨⟨fun x ↦ ⟨(cyclicArcFinset #S q (e x)).map g, hmem x⟩, ?_⟩, fun x ↦ ?_⟩
    · intro x y hEq
      have hsub : (cyclicArcFinset #S q (e x)).map g = (cyclicArcFinset #S q (e y)).map g :=
        congrArg Subtype.val hEq
      exact e.injective (cyclicArcFinset_injective hq hlt (Finset.map_injective g hsub))
    · exact mem_map.mpr ⟨e x, mem_cyclicArcFinset_self hq (e x), by simp [g]⟩

end TightCycle

/-! ### Non-vacuity and sharpness witnesses on `Fin 3`, `Fin 4`, and `Fin 5` -/

section Witnesses

/-- Non-vacuity witness on `Fin 5`: the `3`-uniform tight path `tightPath 3 5` has `3` hyperedges,
and every hyperedge shares `2` vertices with another hyperedge. -/
theorem tightPath_three_five_witness :
    #(tightPath 3 5).edges = 3 ∧
      ∀ e ∈ (tightPath 3 5).edges,
        ∃ e' ∈ (tightPath 3 5).edges, e' ≠ e ∧ #(e ∩ e') = 2 :=
  ⟨card_edges_tightPath (by decide) (by decide), fun _ he ↦
    exists_other_edge_inter_eq_sub_one_tightPath (by decide) (by decide) he⟩

/-- Sharpness witness on `Fin 3`: `tightPath 3 3` has a single hyperedge, showing that the strict
inequality `r < l` in `exists_other_edge_inter_eq_sub_one_tightPath` cannot be weakened to
`r ≤ l`. -/
theorem not_exists_other_edge_tightPath_three_three :
    #(tightPath 3 3).edges = 1 ∧
      ∃ e ∈ (tightPath 3 3).edges, ¬ ∃ e' ∈ (tightPath 3 3).edges, e' ≠ e := by
  refine ⟨card_edges_tightPath (by decide) (by decide), tightPathEdge 3 3 0,
    mem_tightPath_edges_iff.mpr ⟨0, by decide, rfl⟩, ?_⟩
  rintro ⟨e', he', hne⟩
  rcases mem_tightPath_edges_iff.mp he' with ⟨i, hi, rfl⟩
  have hi0 : i = 0 := by omega
  exact hne (by rw [hi0])

/-- Non-vacuity witness on `Fin 4`: the `2`-uniform tight cycle `tightCycle 2 4` has `4`
hyperedges. -/
theorem tightCycle_two_four_witness :
    #(tightCycle 2 4 (by decide)).edges = 4 :=
  card_edges_tightCycle (by decide) (by decide)

/-- Sharpness witness on `Fin 3`: `tightCycle 3 3` has only `1` hyperedge (not `3`), showing that
the strict inequality `r < m` in `card_edges_tightCycle` is sharp. -/
theorem tightCycle_three_three_witness :
    #(tightCycle 3 3 (by decide)).edges = 1 :=
  card_edges_tightCycle_self (by decide)

/-- Sharpness witness on `Fin 3`: for `S = univ : Finset (Fin 3)` and `q = 3`, there is no
injective map `S ↪ S.powersetCard 3`, showing that `q < #S` in `exists_emb_powersetCard_mem` is
sharp when `q ≥ 2`. -/
theorem not_exists_emb_powersetCard_mem_three_three :
    ¬ ∃ f : (univ : Finset (Fin 3)) ↪ (univ : Finset (Fin 3)).powersetCard 3,
        ∀ x : (univ : Finset (Fin 3)), x.val ∈ (f x).val := by
  rintro ⟨f, _⟩
  have hle : Fintype.card (univ : Finset (Fin 3)) ≤
      Fintype.card ((univ : Finset (Fin 3)).powersetCard 3) :=
    Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_coe, card_univ, card_powersetCard, Fintype.card_fin,
    Nat.choose_self] at hle
  omega

end Witnesses

end TauCeti.UniformHypergraph
