module

public import PaperLib.Combinatorics.Hypergraph.TuranDensity

/-!
# Codegree-Squared Turán Density of `3`-Uniform Hypergraphs

This module develops the general theory of the codegree-squared functional and the
Balogh–Clemen–Lidický codegree-squared Turán density for `3`-uniform hypergraphs on
`TauCeti.UniformHypergraph`:

1. **Codegree-squared and falling-square functionals**: `co2`, `co2Fall`, isomorphism invariance,
   pair handshaking (`sum_codegree_powersetCard_two`), `co2_eq_co2Fall_add_three_mul_edges`,
   the exact `4`-vertex induced-subgraph expansion (`co2Fall_eq_sum_powersetCard_four`), and its
   bucketed and normalized forms (`co2Fall_eq_weighted_four_sets`,
   `co2Fall_div_eq_weighted_four_sets`).
2. **Codegree-squared extremal numbers and Balogh–Clemen–Lidický limit existence**:
   `co2TuranNumber`, `co2FallTuranNumber`, `co2TuranDensity`, subset-averaging for `co2Fall`
   (`co2Fall_sum_induce_powersetCard`), step monotonicity (`co2FallTuranNumber_div_succ_le`),
   convergence (`tendsto_co2FallTuranNumber_div_co2TuranDensity`,
   `tendsto_co2TuranNumber_div_choose_mul_sq`, `tendsto_two_mul_co2TuranNumber_div_pow_four`),
   single-hypergraph API (`singleCo2TuranNumber`, `singleCo2TuranDensity`), and sequence
   lower-bound criteria (`le_singleTuranDensity_of_seq`, `le_singleTuranDensity_of_eventually_ge`,
   `le_singleCo2TuranDensity_of_seq`, `le_singleCo2TuranDensity_of_eventually_ge`).
3. **Non-vacuity witnesses**: concrete `co2` and `co2Fall` witnesses on `Fin 4`.

## Main declarations

- `TauCeti.UniformHypergraph.co2`, `co2Fall`, `sum_codegree_powersetCard_two`,
  `co2_eq_co2Fall_add_three_mul_edges`, `co2_le`, `co2Fall_le`,
  `co2Fall_eq_sum_powersetCard_four`, `co2Fall_eq_weighted_four_sets`,
  `co2Fall_div_eq_weighted_four_sets`
- `TauCeti.UniformHypergraph.co2TuranNumber`, `co2FallTuranNumber`, `co2TuranDensity`,
  `co2Fall_sum_induce_powersetCard`, `co2FallTuranNumber_div_succ_le`,
  `antitoneOn_co2FallTuranNumber_div`, `tendsto_co2FallTuranNumber_div_co2TuranDensity`,
  `tendsto_co2TuranNumber_div_choose_mul_sq`, `tendsto_two_mul_co2TuranNumber_div_pow_four`
- `TauCeti.UniformHypergraph.singleCo2TuranNumber`, `singleCo2TuranDensity`,
  `co2_le_singleCo2TuranNumber_of_fintype`, `tendsto_singleCo2TuranNumber_div`,
  `tendsto_two_mul_singleCo2TuranNumber_div_pow_four`, `singleCo2TuranNumber_mono_of_embeds`,
  `singleCo2TuranDensity_mono_of_embeds`, `singleCo2TuranNumber_congr`,
  `singleCo2TuranDensity_congr`, `le_singleTuranDensity_of_seq`,
  `le_singleTuranDensity_of_eventually_ge`, `le_singleCo2TuranDensity_of_seq`,
  `le_singleCo2TuranDensity_of_eventually_ge`
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### Codegree-squared and falling-square functionals -/

section CodegreeSquaredFunctional

variable {U V : Type*} [Fintype V] [DecidableEq V]

/-- The **codegree-squared functional** `co_2(G) = ∑_{X ∈ V^{(2)}} d_G(X)^2` of a `3`-uniform
hypergraph `G` on a finite vertex type `V`. -/
def co2 (G : UniformHypergraph 3 V) : ℕ :=
  ∑ X ∈ (univ : Finset V).powersetCard 2, (G.codegree X) ^ 2

/-- Definitional unfolding of `G.co2`. -/
lemma co2_def (G : UniformHypergraph 3 V) :
    G.co2 = ∑ X ∈ (univ : Finset V).powersetCard 2, (G.codegree X) ^ 2 := by rfl

/-- The **falling-square codegree functional** `∑_{X ∈ V^{(2)}} d_G(X) * (d_G(X) - 1)` of a
`3`-uniform hypergraph `G` on a finite vertex type `V`. -/
def co2Fall (G : UniformHypergraph 3 V) : ℕ :=
  ∑ X ∈ (univ : Finset V).powersetCard 2, G.codegree X * (G.codegree X - 1)

/-- Definitional unfolding of `G.co2Fall`. -/
lemma co2Fall_def (G : UniformHypergraph 3 V) :
    G.co2Fall = ∑ X ∈ (univ : Finset V).powersetCard 2, G.codegree X * (G.codegree X - 1) := by
  rfl

/-- The empty `3`-uniform hypergraph has `co2 = 0`. -/
@[simp, grind =] lemma co2_empty : (empty 3 V).co2 = 0 := by simp [co2_def, codegree_def]

/-- The empty `3`-uniform hypergraph has `co2Fall = 0`. -/
@[simp, grind =] lemma co2Fall_empty : (empty 3 V).co2Fall = 0 := by
  simp [co2Fall_def, codegree_def]

private lemma sum_codegree_fn_mapEquiv [Fintype U] [DecidableEq U] (φ : U ≃ V)
    (G : UniformHypergraph 3 U) (f : ℕ → ℕ) :
    ∑ X ∈ (univ : Finset V).powersetCard 2, f ((G.mapEquiv φ).codegree X) =
      ∑ Y ∈ (univ : Finset U).powersetCard 2, f (G.codegree Y) := by
  refine sum_nbij (fun X ↦ X.map φ.symm.toEmbedding)
    (fun X hX ↦ mem_powersetCard.mpr ⟨subset_univ _, by simpa using (mem_powersetCard.mp hX).2⟩)
    (fun _ _ _ _ hEq ↦ (Finset.mapEmbedding φ.symm.toEmbedding).injective hEq)
    (fun Y hY ↦ ⟨Y.map φ.toEmbedding, mem_powersetCard.mpr
      ⟨subset_univ _, by simpa using (mem_powersetCard.mp hY).2⟩, by ext u; simp⟩)
    (fun X _ ↦ ?_)
  have hX : (X.map φ.symm.toEmbedding).map φ.toEmbedding = X := by ext v; simp
  have hcg := codegree_mapEquiv φ G (X.map φ.symm.toEmbedding)
  rw [hX] at hcg; rw [hcg]

/-- Pushing forward along a bijection `φ : U ≃ V` preserves `co2`. -/
@[simp] theorem co2_mapEquiv [Fintype U] [DecidableEq U] (φ : U ≃ V)
    (G : UniformHypergraph 3 U) : (G.mapEquiv φ).co2 = G.co2 :=
  sum_codegree_fn_mapEquiv φ G (· ^ 2)

/-- Pushing forward along a bijection `φ : U ≃ V` preserves `co2Fall`. -/
@[simp] theorem co2Fall_mapEquiv [Fintype U] [DecidableEq U] (φ : U ≃ V)
    (G : UniformHypergraph 3 U) : (G.mapEquiv φ).co2Fall = G.co2Fall :=
  sum_codegree_fn_mapEquiv φ G (fun d ↦ d * (d - 1))

/-- Isomorphic `3`-uniform hypergraphs have equal `co2`. -/
theorem Iso.co2_eq [Fintype U] [DecidableEq U] {F : UniformHypergraph 3 U}
    {H : UniformHypergraph 3 V} (φ : F.Iso H) : F.co2 = H.co2 := by
  rw [← φ.mapEquiv_eq, co2_mapEquiv]

/-- Isomorphic `3`-uniform hypergraphs have equal `co2Fall`. -/
theorem Iso.co2Fall_eq [Fintype U] [DecidableEq U] {F : UniformHypergraph 3 U}
    {H : UniformHypergraph 3 V} (φ : F.Iso H) : F.co2Fall = H.co2Fall := by
  rw [← φ.mapEquiv_eq, co2Fall_mapEquiv]

/-- **Pair handshaking identity** for `3`-uniform hypergraphs:
`∑_{X ∈ V^{(2)}} d_G(X) = 3 * #G.edges`. -/
theorem sum_codegree_powersetCard_two (G : UniformHypergraph 3 V) :
    ∑ X ∈ (univ : Finset V).powersetCard 2, G.codegree X = 3 * #G.edges := by
  have hcg : ∀ X ∈ (univ : Finset V).powersetCard 2,
      G.codegree X = ∑ e ∈ G.edges, if X ⊆ e then 1 else 0 := fun X _ ↦ by
    rw [codegree_def, card_eq_sum_ones, sum_filter]
  rw [sum_congr rfl hcg, sum_comm]
  have he : ∀ e ∈ G.edges,
      (∑ X ∈ (univ : Finset V).powersetCard 2, if X ⊆ e then 1 else 0) = 3 := fun e heG ↦ by
    rw [← sum_filter, ← card_eq_sum_ones]
    have hfilt : ((univ : Finset V).powersetCard 2).filter (· ⊆ e) = e.powersetCard 2 := by
      ext X; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun ⟨hX, hXe⟩ ↦ ⟨hXe, hX⟩, fun ⟨hXe, hX⟩ ↦ ⟨hX, hXe⟩⟩
    rw [hfilt, card_powersetCard, G.edge_card e heG]; decide
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]

/-- Exact relation between `co2` and `co2Fall`: `G.co2 = G.co2Fall + 3 * #G.edges`. -/
theorem co2_eq_co2Fall_add_three_mul_edges (G : UniformHypergraph 3 V) :
    G.co2 = G.co2Fall + 3 * #G.edges := by
  rw [co2_def, co2Fall_def, ← sum_codegree_powersetCard_two, ← sum_add_distrib]
  refine sum_congr rfl fun X _ ↦ ?_
  cases G.codegree X with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel]; ring

/-- Trivial upper bound on `co2`: `G.co2 ≤ (|V|.choose 2) * (|V| - 2) ^ 2`. -/
theorem co2_le (G : UniformHypergraph 3 V) :
    G.co2 ≤ (Fintype.card V).choose 2 * (Fintype.card V - 2) ^ 2 := by
  rw [co2_def]
  calc ∑ X ∈ (univ : Finset V).powersetCard 2, (G.codegree X) ^ 2
      ≤ ∑ _X ∈ (univ : Finset V).powersetCard 2, (Fintype.card V - 2) ^ 2 :=
        sum_le_sum fun X hX ↦ Nat.pow_le_pow_left (by
          rcases card_eq_two.mp (mem_powersetCard.mp hX).2 with ⟨x, y, hxy, rfl⟩
          simpa using G.codegree_pair_le_choose (by omega) hxy) 2
    _ = (Fintype.card V).choose 2 * (Fintype.card V - 2) ^ 2 := by
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]

private lemma card_offDiag_eq_mul_pred {α : Type*} (s : Finset α) :
    #s.offDiag = #s * (#s - 1) := by
  rw [Finset.offDiag_card]
  cases #s with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]

/-- **Exact `4`-vertex induced-subgraph expansion** of `co2Fall`:
`G.co2Fall = ∑_{S ∈ V^{(4)}} #(G[S]).edges * (#(G[S]).edges - 1)`. -/
theorem co2Fall_eq_sum_powersetCard_four (G : UniformHypergraph 3 V) :
    G.co2Fall =
      ∑ S ∈ (univ : Finset V).powersetCard 4, #(G.induce S).edges * (#(G.induce S).edges - 1) := by
  let P : Finset (Finset V × Finset V) := G.edges.offDiag.filter fun p ↦ #(p.1 ∪ p.2) = 4
  have hP_inter : ∀ p ∈ P, #(p.1 ∩ p.2) = 2 := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hoff, hunion⟩; rcases mem_offDiag.mp hoff with ⟨h1, h2, _⟩
    have hcard := card_union_add_card_inter p.1 p.2
    rw [G.edge_card p.1 h1, G.edge_card p.2 h2, hunion] at hcard; omega
  have hlhs : #P = G.co2Fall := by
    rw [co2Fall_def, card_eq_sum_card_fiberwise (s := P) (f := fun p ↦ p.1 ∩ p.2)
      (t := (univ : Finset V).powersetCard 2)
      (fun p hp ↦ mem_powersetCard.mpr ⟨subset_univ _, hP_inter p hp⟩)]
    refine sum_congr rfl fun X hX ↦ ?_
    have hX2 : #X = 2 := (mem_powersetCard.mp hX).2
    rw [codegree_def, ← card_offDiag_eq_mul_pred]
    congr 1; ext p; simp only [P, mem_filter, mem_offDiag]
    refine ⟨fun ⟨⟨⟨h1, h2, hne⟩, _⟩, hcap⟩ ↦
        ⟨⟨h1, hcap ▸ inter_subset_left⟩, ⟨h2, hcap ▸ inter_subset_right⟩, hne⟩,
      fun ⟨⟨h1, hX1⟩, ⟨h2, hX2sub⟩, hne⟩ ↦ ?_⟩
    have hlt : #(p.1 ∩ p.2) < 3 := by
      have hle : #(p.1 ∩ p.2) ≤ 3 := (card_le_card inter_subset_left).trans_eq (G.edge_card _ h1)
      by_contra hge
      have h1eq : p.1 ∩ p.2 = p.1 :=
        eq_of_subset_of_card_le inter_subset_left (by rw [G.edge_card _ h1]; omega)
      have h2eq : p.1 ∩ p.2 = p.2 :=
        eq_of_subset_of_card_le inter_subset_right (by rw [G.edge_card _ h2]; omega)
      exact hne (h1eq.symm.trans h2eq)
    have hcap : p.1 ∩ p.2 = X := (eq_of_subset_of_card_le (subset_inter hX1 hX2sub) (by omega)).symm
    have hcard := card_union_add_card_inter p.1 p.2
    rw [G.edge_card _ h1, G.edge_card _ h2, hcap, hX2] at hcard
    exact ⟨⟨⟨h1, h2, hne⟩, by omega⟩, hcap⟩
  have hrhs : #P = ∑ S ∈ (univ : Finset V).powersetCard 4,
      #(G.induce S).edges * (#(G.induce S).edges - 1) := by
    rw [card_eq_sum_card_fiberwise (s := P) (f := fun p ↦ p.1 ∪ p.2)
      (t := (univ : Finset V).powersetCard 4)
      (fun p hp ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hp).2⟩)]
    refine sum_congr rfl fun S hS ↦ ?_
    have hS4 : #S = 4 := (mem_powersetCard.mp hS).2
    rw [← card_offDiag_eq_mul_pred]
    congr 1; ext p; simp only [P, mem_filter, mem_offDiag, mem_induce_edges_iff]
    refine ⟨fun ⟨⟨⟨h1, h2, hne⟩, _⟩, hunion⟩ ↦
        ⟨⟨h1, hunion ▸ subset_union_left⟩, ⟨h2, hunion ▸ subset_union_right⟩, hne⟩,
      fun ⟨⟨h1, h1S⟩, ⟨h2, h2S⟩, hne⟩ ↦ ?_⟩
    have hgt : 3 < #(p.1 ∪ p.2) := by
      have hge : 3 ≤ #(p.1 ∪ p.2) :=
        (G.edge_card _ h1).symm.trans_le (card_le_card subset_union_left)
      by_contra hle
      have h1eq : p.1 = p.1 ∪ p.2 :=
        eq_of_subset_of_card_le subset_union_left (by rw [G.edge_card _ h1]; omega)
      have h2eq : p.2 = p.1 ∪ p.2 :=
        eq_of_subset_of_card_le subset_union_right (by rw [G.edge_card _ h2]; omega)
      exact hne (h1eq.trans h2eq.symm)
    have hunion : p.1 ∪ p.2 = S := eq_of_subset_of_card_le (union_subset h1S h2S) (by omega)
    exact ⟨⟨⟨h1, h2, hne⟩, hunion ▸ hS4⟩, hunion⟩
  exact hlhs.symm.trans hrhs

omit [Fintype V] in
private lemma card_edges_induce_le_four (G : UniformHypergraph 3 V) {S : Finset V} (hS : #S = 4) :
    #(G.induce S).edges ≤ 4 := by
  have hsub : (G.induce S).edges ⊆ S.powersetCard 3 := fun e he ↦
    mem_powersetCard.mpr ⟨(mem_induce_edges_iff.mp he).2,
      G.edge_card e (mem_induce_edges_iff.mp he).1⟩
  exact (card_le_card hsub).trans (by rw [card_powersetCard, hS]; decide)

/-- Sharp upper bound on `co2Fall`: `G.co2Fall ≤ 12 * |V|.choose 4`. -/
theorem co2Fall_le (G : UniformHypergraph 3 V) : G.co2Fall ≤ 12 * (Fintype.card V).choose 4 := by
  rw [co2Fall_eq_sum_powersetCard_four]
  calc ∑ S ∈ (univ : Finset V).powersetCard 4, #(G.induce S).edges * (#(G.induce S).edges - 1)
      ≤ ∑ _S ∈ (univ : Finset V).powersetCard 4, 12 := sum_le_sum fun S hS ↦ by
        have hle := card_edges_induce_le_four G (mem_powersetCard.mp hS).2
        exact (Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)).trans (by decide)
    _ = 12 * (Fintype.card V).choose 4 := by
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_comm]

/-- **Bucketed `4`-vertex expansion** of `co2Fall` according to induced edge count `2, 3, 4`. -/
theorem co2Fall_eq_weighted_four_sets (G : UniformHypergraph 3 V) :
    G.co2Fall =
      2 * #(((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = 2)) +
      6 * #(((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = 3)) +
      12 * #(((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = 4)) := by
  rw [co2Fall_eq_sum_powersetCard_four, ← sum_fiberwise_of_maps_to
    (s := (univ : Finset V).powersetCard 4) (t := range 5)
    (g := fun S ↦ #(G.induce S).edges)
    (f := fun S ↦ #(G.induce S).edges * (#(G.induce S).edges - 1))
    (fun S hS ↦ mem_range.mpr (Nat.lt_succ_of_le
      (card_edges_induce_le_four G (mem_powersetCard.mp hS).2)))]
  have hfib : ∀ k ∈ range 5,
      ∑ S ∈ ((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = k),
        #(G.induce S).edges * (#(G.induce S).edges - 1) =
      k * (k - 1) * #(((univ : Finset V).powersetCard 4).filter
        (fun S ↦ #(G.induce S).edges = k)) := fun k _ ↦ by
    rw [sum_congr rfl fun S hS ↦ by rw [(mem_filter.mp hS).2], sum_const, smul_eq_mul, mul_comm]
  rw [sum_congr rfl hfib]
  simp only [sum_range_succ, sum_range_zero, zero_mul, zero_add, Nat.sub_self, mul_zero]

/-- **Normalized `4`-vertex bucketed expansion** of `co2Fall`: dividing by `12 * |V|.choose 4`
yields exact flag-algebra weights `1/6`, `1/2`, `1` on `4`-sets spanning `2`, `3`, `4` edges. -/
theorem co2Fall_div_eq_weighted_four_sets (G : UniformHypergraph 3 V) :
    (G.co2Fall : ℝ) / (12 * ((Fintype.card V).choose 4 : ℝ)) =
      (1 / 6 : ℝ) *
        (#(((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = 2)) : ℝ) /
        ((Fintype.card V).choose 4 : ℝ) +
      (1 / 2 : ℝ) *
        (#(((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = 3)) : ℝ) /
        ((Fintype.card V).choose 4 : ℝ) +
      (#(((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = 4)) : ℝ) /
        ((Fintype.card V).choose 4 : ℝ) := by
  by_cases h4 : Fintype.card V < 4
  · rw [Nat.choose_eq_zero_of_lt h4, Nat.cast_zero, mul_zero, div_zero, div_zero, div_zero,
      div_zero, add_zero, add_zero]
  · have hpos : ((Fintype.card V).choose 4 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (not_lt.mp h4)).ne'
    have hcast : (G.co2Fall : ℝ) =
        2 * (#(((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = 2)) : ℝ) +
        6 * (#(((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = 3)) : ℝ) +
        12 * (#(((univ : Finset V).powersetCard 4).filter (fun S ↦ #(G.induce S).edges = 4)) : ℝ) :=
      by exact_mod_cast G.co2Fall_eq_weighted_four_sets
    rw [hcast]; field_simp [hpos]; ring

end CodegreeSquaredFunctional

/-! ### Codegree-squared extremal numbers and Balogh–Clemen–Lidický limit existence -/

section BaloghClemenLidicky

variable {U V W : Type*}

private lemma subtype_image_val_eq' {V : Type*} [DecidableEq V] {U f : Finset V} (hfU : f ⊆ U) :
    (f.subtype (· ∈ U)).image Subtype.val = f := by
  ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfU hx, hx⟩⟩

private def restrictToFinset3 {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) : UniformHypergraph 3 ↥U where
  edges := (H.induce U).edges.image (Finset.subtype (· ∈ U))
  edge_card e he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩; rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq' hfU]
    exact H.edge_card f hfH

private lemma restrictToFinset3_embeds {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) : (restrictToFinset3 H U).Embeds H :=
  embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun _ he ↦ by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩; rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rwa [subtype_image_val_eq' hfU]⟩⟩

private lemma co2Fall_induce_eq_sum_powersetCard_four [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (U : Finset V) :
    (G.induce U).co2Fall =
      ∑ S ∈ U.powersetCard 4, #(G.induce S).edges * (#(G.induce S).edges - 1) := by
  rw [co2Fall_eq_sum_powersetCard_four]
  have hzero : ∀ S ∈ (univ : Finset V).powersetCard 4, S ∉ U.powersetCard 4 →
      #((G.induce U).induce S).edges * (#((G.induce U).induce S).edges - 1) = 0 := by
    intro S hS hnot
    have hS4 : #S = 4 := (mem_powersetCard.mp hS).2
    have hlt : #(U ∩ S) < 4 := by
      by_contra hge
      have hUS : U ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hnot (mem_powersetCard.mpr ⟨hUS ▸ inter_subset_left, hS4⟩)
    have hle1 : #((G.induce U).induce S).edges ≤ 1 := by
      rw [induce_induce]
      have hsub : (G.induce (U ∩ S)).edges ⊆ (U ∩ S).powersetCard 3 := fun e he ↦
        mem_powersetCard.mpr ⟨(mem_induce_edges_iff.mp he).2,
          G.edge_card e (mem_induce_edges_iff.mp he).1⟩
      refine (card_le_card hsub).trans ?_; rw [card_powersetCard]
      match h : #(U ∩ S) with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
    have h01 : #((G.induce U).induce S).edges = 0 ∨ #((G.induce U).induce S).edges = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0]
    · rw [h1]
  rw [← sum_subset (powersetCard_mono (subset_univ U)) hzero]
  exact sum_congr rfl fun S hS ↦ by
    rw [induce_induce, inter_eq_right.mpr (mem_powersetCard.mp hS).1]

private lemma co2Fall_restrictToFinset3 [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (U : Finset V) :
    (restrictToFinset3 G U).co2Fall = (G.induce U).co2Fall := by
  rw [co2Fall_eq_sum_powersetCard_four, co2Fall_induce_eq_sum_powersetCard_four]
  refine sum_nbij (fun T ↦ T.image Subtype.val)
    (fun T hT ↦ mem_powersetCard.mpr
      ⟨fun v hv ↦ by rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact x.property,
       by rw [card_image_of_injective _ Subtype.val_injective, (mem_powersetCard.mp hT).2]⟩)
    (fun _ _ _ _ hEq ↦ Finset.image_injective Subtype.val_injective hEq)
    (fun S hS ↦ let ⟨hSU, hS4⟩ := mem_powersetCard.mp hS
      ⟨S.subtype (· ∈ U), mem_powersetCard.mpr ⟨subset_univ _, by
        rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq' hSU, hS4]⟩,
       subtype_image_val_eq' hSU⟩)
    (fun T _ ↦ ?_)
  have hcard : #((restrictToFinset3 G U).induce T).edges =
      #(G.induce (T.image Subtype.val)).edges := by
    refine card_bij (fun e _ ↦ e.image Subtype.val)
      (fun e he ↦ by
        rcases mem_induce_edges_iff.mp he with ⟨heR, heT⟩
        rcases mem_image.mp heR with ⟨f, hf, rfl⟩; rcases mem_induce_edges_iff.mp hf with ⟨hfG, hfU⟩
        rw [subtype_image_val_eq' hfU]
        exact mem_induce_edges_iff.mpr
          ⟨hfG, (subtype_image_val_eq' hfU).symm ▸ image_subset_image heT⟩)
      (fun _ _ _ _ hEq ↦ Finset.image_injective Subtype.val_injective hEq)
      (fun f hf ↦ by
        rcases mem_induce_edges_iff.mp hf with ⟨hfG, hfT⟩
        have hfU : f ⊆ U :=
            fun v hv ↦ by rcases mem_image.mp (hfT hv) with ⟨x, _, rfl⟩; exact x.property
        refine ⟨f.subtype (· ∈ U), mem_induce_edges_iff.mpr
          ⟨mem_image_of_mem _ (mem_induce_edges_iff.mpr ⟨hfG, hfU⟩), fun x hx ↦ ?_⟩,
          subtype_image_val_eq' hfU⟩
        rcases mem_image.mp (hfT (mem_subtype.mp hx)) with ⟨y, hyT, hyx⟩
        exact Subtype.ext hyx ▸ hyT)
  rw [hcard]

/-- **Subset-averaging identity** for `co2Fall`: for every `4 ≤ m`, summing `(G.induce U).co2Fall`
over all `m`-element subsets `U ⊆ V` equals `G.co2Fall * (|V| - 4).choose (m - 4)`. -/
theorem co2Fall_sum_induce_powersetCard [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) {m : ℕ} (h4m : 4 ≤ m) :
    ∑ U ∈ (univ : Finset V).powersetCard m, (G.induce U).co2Fall =
      G.co2Fall * (Fintype.card V - 4).choose (m - 4) := by
  simp_rw [co2Fall_induce_eq_sum_powersetCard_four]
  have h1 : ∀ U ∈ (univ : Finset V).powersetCard m,
      ∑ S ∈ U.powersetCard 4, #(G.induce S).edges * (#(G.induce S).edges - 1) =
        ∑ S ∈ (univ : Finset V).powersetCard 4,
          if S ⊆ U then #(G.induce S).edges * (#(G.induce S).edges - 1) else 0 := fun U _ ↦ by
    rw [← sum_filter]; congr 1; ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun ⟨hSU, hS4⟩ ↦ ⟨hS4, hSU⟩, fun ⟨hS4, hSU⟩ ↦ ⟨hSU, hS4⟩⟩
  rw [sum_congr rfl h1, sum_comm, co2Fall_eq_sum_powersetCard_four, sum_mul]
  refine sum_congr rfl fun S hS ↦ ?_
  have hS4 : #S = 4 := (mem_powersetCard.mp hS).2
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; congr 1
  have hbij : #{U ∈ (univ : Finset V).powersetCard m | S ⊆ U} =
      #((univ \ S).powersetCard (m - 4)) := by
    refine card_bij (fun U _ ↦ U \ S)
      (fun U hU ↦ let ⟨hUm, hSU⟩ := mem_filter.mp hU
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ U) Subset.rfl,
          by rw [card_sdiff_of_subset hSU, (mem_powersetCard.mp hUm).2, hS4]⟩)
      (fun U₁ hU₁ U₂ hU₂ hEq ↦ by
        rw [← union_sdiff_of_subset (mem_filter.mp hU₁).2,
          ← union_sdiff_of_subset (mem_filter.mp hU₂).2, hEq])
      (fun W hW ↦ by
        rcases mem_powersetCard.mp hW with ⟨hWsub, hWcard⟩
        have hdisj : Disjoint S W := Disjoint.mono_right hWsub disjoint_sdiff_self_right
        exact ⟨S ∪ W, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_union_of_disjoint hdisj, hS4, hWcard, Nat.add_sub_of_le h4m]⟩,
          subset_union_left⟩, union_sdiff_cancel_left hdisj⟩)
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ S), card_univ, hS4]

/-- The **codegree-squared Turán number** `exco_2(n, ℱ) = max { co_2(G) | G is ℱ-free on Fin n }`
for a forbidden family `ℱ` of `3`-uniform hypergraphs. -/
noncomputable def co2TuranNumber (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) (n : ℕ) : ℕ :=
  (freeHypergraphs 3 ℱ n).sup co2

/-- Definitional unfolding of `co2TuranNumber ℱ n`. -/
lemma co2TuranNumber_def (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) (n : ℕ) :
    co2TuranNumber ℱ n = (freeHypergraphs 3 ℱ n).sup co2 := by rfl

/-- The **falling-square codegree Turán number** `max { co2Fall(G) | G is ℱ-free on Fin n }`. -/
noncomputable def co2FallTuranNumber (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) (n : ℕ) :
    ℕ := (freeHypergraphs 3 ℱ n).sup co2Fall

/-- Definitional unfolding of `co2FallTuranNumber ℱ n`. -/
lemma co2FallTuranNumber_def (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) (n : ℕ) :
    co2FallTuranNumber ℱ n = (freeHypergraphs 3 ℱ n).sup co2Fall := by rfl

/-- The **codegree-squared Turán density** `σ(ℱ) = inf_{n ≥ 4} co2FallTuranNumber ℱ n / (12 C(n,4))`
of a forbidden family `ℱ` of `3`-uniform hypergraphs. -/
noncomputable def co2TuranDensity (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) : ℝ :=
  sInf ((fun n : ℕ ↦ (co2FallTuranNumber ℱ n : ℝ) / (12 * (n.choose 4 : ℝ))) '' Set.Ici 4)

/-- Definitional unfolding of `co2TuranDensity ℱ`. -/
lemma co2TuranDensity_def (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) :
    co2TuranDensity ℱ =
      sInf ((fun n : ℕ ↦ (co2FallTuranNumber ℱ n : ℝ) / (12 * (n.choose 4 : ℝ))) '' Set.Ici 4) := by
  rfl

private lemma embeds_trans3 {A B C : Type*} [DecidableEq B] [DecidableEq C]
    {F : UniformHypergraph 3 A} {G : UniformHypergraph 3 B} {H : UniformHypergraph 3 C}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩; rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

private lemma isFree_of_embeds3 {A B : Type*} [DecidableEq A] [DecidableEq B]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))}
    {H₁ : UniformHypergraph 3 A} {H₂ : UniformHypergraph 3 B}
    (h : H₂.IsFree ℱ) (hemb : H₁.Embeds H₂) : H₁.IsFree ℱ :=
  isFree_iff.mpr fun F hF hF₁ ↦ (isFree_iff.mp h) F hF (embeds_trans3 hF₁ hemb)

/-- Any `ℱ`-free `3`-uniform hypergraph on `Fin n` satisfies `G.co2 ≤ co2TuranNumber ℱ n`. -/
theorem co2_le_co2TuranNumber {n : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))}
    {G : UniformHypergraph 3 (Fin n)} (hG : G.IsFree ℱ) : G.co2 ≤ co2TuranNumber ℱ n :=
  co2TuranNumber_def ℱ n ▸ Finset.le_sup (f := co2) (mem_freeHypergraphs_iff.mpr hG)

/-- Any `ℱ`-free `3`-uniform hypergraph on `V` satisfies `G.co2 ≤ co2TuranNumber ℱ |V|`. -/
theorem co2_le_co2TuranNumber_of_fintype [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))}
    {G : UniformHypergraph 3 V} (hG : G.IsFree ℱ) :
    G.co2 ≤ co2TuranNumber ℱ (Fintype.card V) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← co2_mapEquiv φ G]
  exact co2_le_co2TuranNumber
    (isFree_of_embeds3 hG (G.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds)

/-- Any `ℱ`-free `3`-uniform hypergraph on `Fin n` satisfies
`G.co2Fall ≤ co2FallTuranNumber ℱ n`. -/
theorem co2Fall_le_co2FallTuranNumber {n : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))}
    {G : UniformHypergraph 3 (Fin n)} (hG : G.IsFree ℱ) : G.co2Fall ≤ co2FallTuranNumber ℱ n :=
  co2FallTuranNumber_def ℱ n ▸ Finset.le_sup (f := co2Fall) (mem_freeHypergraphs_iff.mpr hG)

/-- Any `ℱ`-free `3`-uniform hypergraph on `V` satisfies
`G.co2Fall ≤ co2FallTuranNumber ℱ |V|`. -/
theorem co2Fall_le_co2FallTuranNumber_of_fintype [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))}
    {G : UniformHypergraph 3 V} (hG : G.IsFree ℱ) :
    G.co2Fall ≤ co2FallTuranNumber ℱ (Fintype.card V) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← co2Fall_mapEquiv φ G]
  exact co2Fall_le_co2FallTuranNumber
    (isFree_of_embeds3 hG (G.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds)

/-- `co2FallTuranNumber ℱ n` never exceeds `12 * n.choose 4`. -/
theorem co2FallTuranNumber_le (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) (n : ℕ) :
    co2FallTuranNumber ℱ n ≤ 12 * n.choose 4 := by
  rw [co2FallTuranNumber_def]; exact Finset.sup_le fun G _ ↦ by simpa using G.co2Fall_le

/-- `co2FallTuranNumber ℱ n ≤ co2TuranNumber ℱ n` for every `n`. -/
theorem co2FallTuranNumber_le_co2TuranNumber (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m)))
    (n : ℕ) : co2FallTuranNumber ℱ n ≤ co2TuranNumber ℱ n := by
  rw [co2FallTuranNumber_def, co2TuranNumber_def]
  exact Finset.sup_le fun G hG ↦
    (by rw [G.co2_eq_co2Fall_add_three_mul_edges]; omega : G.co2Fall ≤ G.co2).trans
      (Finset.le_sup (f := co2) hG)

/-- `co2TuranNumber ℱ n ≤ co2FallTuranNumber ℱ n + 3 * n.choose 3` for every `n`. -/
theorem co2TuranNumber_le_co2FallTuranNumber_add (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m)))
    (n : ℕ) : co2TuranNumber ℱ n ≤ co2FallTuranNumber ℱ n + 3 * n.choose 3 := by
  rw [co2TuranNumber_def]
  refine Finset.sup_le fun G hG ↦ ?_
  rw [G.co2_eq_co2Fall_add_three_mul_edges]
  exact Nat.add_le_add (co2Fall_le_co2FallTuranNumber (mem_freeHypergraphs_iff.mp hG))
    (Nat.mul_le_mul_left 3 (by simpa using G.card_edges_le))

/-- The codegree-squared Turán density `co2TuranDensity ℱ` is nonnegative. -/
theorem co2TuranDensity_nonneg (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) :
    0 ≤ co2TuranDensity ℱ :=
  co2TuranDensity_def ℱ ▸ le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
    fun _ ⟨_, _, h⟩ ↦ h ▸ by positivity

/-- For every `4 ≤ n`, `co2TuranDensity ℱ ≤ co2FallTuranNumber ℱ n / (12 * n.choose 4)`. -/
theorem co2TuranDensity_le_co2FallTuranNumber_div {n : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) (h4n : 4 ≤ n) :
    co2TuranDensity ℱ ≤ (co2FallTuranNumber ℱ n : ℝ) / (12 * (n.choose 4 : ℝ)) :=
  co2TuranDensity_def ℱ ▸ csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ by positivity⟩
    (Set.mem_image_of_mem _ h4n)

/-- The codegree-squared Turán density `co2TuranDensity ℱ` is at most `1`. -/
theorem co2TuranDensity_le_one (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) :
    co2TuranDensity ℱ ≤ 1 :=
  (co2TuranDensity_le_co2FallTuranNumber_div ℱ le_rfl).trans <| by
    rw [Nat.choose_self, Nat.cast_one, mul_one, div_le_one (by norm_num)]
    exact_mod_cast (co2FallTuranNumber_le ℱ 4).trans_eq (by decide)

private lemma succ_mul_choose4_eq {n : ℕ} (h4n : 4 ≤ n) :
    (n + 1) * n.choose 4 = (n + 1).choose 4 * (n + 1 - 4) := by
  refine Nat.eq_of_mul_eq_mul_right
    (show 0 < (4 : ℕ).factorial * (n - 4).factorial by positivity) ?_
  calc (n + 1) * n.choose 4 * ((4 : ℕ).factorial * (n - 4).factorial)
      = (n + 1) * (n.choose 4 * (4 : ℕ).factorial * (n - 4).factorial) := by ring
    _ = (n + 1).factorial := by rw [Nat.choose_mul_factorial_mul_factorial h4n, Nat.factorial_succ]
    _ = (n + 1).choose 4 * (4 : ℕ).factorial * (n + 1 - 4).factorial :=
          (Nat.choose_mul_factorial_mul_factorial (show 4 ≤ n + 1 by omega)).symm
    _ = (n + 1).choose 4 * (n + 1 - 4) * ((4 : ℕ).factorial * (n - 4).factorial) := by
          have hsub : n + 1 - 4 = (n - 4) + 1 := by omega
          rw [hsub, Nat.factorial_succ (n - 4)]; ring

/-- **Balogh–Clemen–Lidický step monotonicity**: for every `4 ≤ n`,
`co2FallTuranNumber ℱ (n + 1) / (12 * (n + 1).choose 4) ≤
  co2FallTuranNumber ℱ n / (12 * n.choose 4)`. -/
theorem co2FallTuranNumber_div_succ_le (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m)))
    {n : ℕ} (h4n : 4 ≤ n) :
    (co2FallTuranNumber ℱ (n + 1) : ℝ) / (12 * ((n + 1).choose 4 : ℝ)) ≤
      (co2FallTuranNumber ℱ n : ℝ) / (12 * (n.choose 4 : ℝ)) := by
  by_cases hempty : (empty 3 (Fin (n + 1))).IsFree ℱ
  · rcases Finset.exists_mem_eq_sup (freeHypergraphs 3 ℱ (n + 1))
      ⟨empty 3 (Fin (n + 1)), mem_freeHypergraphs_iff.mpr hempty⟩ co2Fall with ⟨H, hHmem, hHval⟩
    have hHfree : H.IsFree ℱ := mem_freeHypergraphs_iff.mp hHmem
    have havg := H.co2Fall_sum_induce_powersetCard (m := n) h4n
    have hsum_le : ∑ U ∈ (univ : Finset (Fin (n + 1))).powersetCard n, (H.induce U).co2Fall ≤
        (n + 1) * co2FallTuranNumber ℱ n := by
      calc ∑ U ∈ (univ : Finset (Fin (n + 1))).powersetCard n, (H.induce U).co2Fall
          ≤ ∑ _U ∈ (univ : Finset (Fin (n + 1))).powersetCard n, co2FallTuranNumber ℱ n :=
            sum_le_sum fun U hU ↦ by
              calc (H.induce U).co2Fall = (restrictToFinset3 H U).co2Fall :=
                    (co2Fall_restrictToFinset3 H U).symm
                _ ≤ co2FallTuranNumber ℱ (Fintype.card ↥U) :=
                    co2Fall_le_co2FallTuranNumber_of_fintype
                      (isFree_of_embeds3 hHfree (restrictToFinset3_embeds H U))
                _ = co2FallTuranNumber ℱ n := by rw [Fintype.card_coe, (mem_powersetCard.mp hU).2]
        _ = (n + 1) * co2FallTuranNumber ℱ n := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin,
              Nat.choose_succ_self_right, smul_eq_mul]
    have hnat_step :
        co2FallTuranNumber ℱ (n + 1) * (n + 1 - 4) ≤ (n + 1) * co2FallTuranNumber ℱ n := by
      rw [co2FallTuranNumber_def, hHval,
        ← show (n + 1 - 4).choose (n - 4) = n + 1 - 4 by
          rw [show n + 1 - 4 = (n - 4) + 1 by omega, Nat.choose_succ_self_right]]
      simpa [Fintype.card_fin] using havg.symm.trans_le hsum_le
    have hnat_mul :
        co2FallTuranNumber ℱ (n + 1) * n.choose 4 ≤ co2FallTuranNumber ℱ n * (n + 1).choose 4 :=
      Nat.le_of_mul_le_mul_right (by
        calc co2FallTuranNumber ℱ (n + 1) * n.choose 4 * (n + 1 - 4)
            = co2FallTuranNumber ℱ (n + 1) * (n + 1 - 4) * n.choose 4 := by ring
          _ ≤ (n + 1) * co2FallTuranNumber ℱ n * n.choose 4 := Nat.mul_le_mul_right _ hnat_step
          _ = co2FallTuranNumber ℱ n * ((n + 1) * n.choose 4) := by ring
          _ = co2FallTuranNumber ℱ n * (n + 1).choose 4 * (n + 1 - 4) := by
              rw [succ_mul_choose4_eq h4n]; ring) (by omega)
    have hpos1 : (0 : ℝ) < ((n + 1).choose 4 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n + 1)
    have hpos2 : (0 : ℝ) < (n.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos h4n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : (co2FallTuranNumber ℱ (n + 1) : ℝ) * (n.choose 4 : ℝ) ≤
        (co2FallTuranNumber ℱ n : ℝ) * ((n + 1).choose 4 : ℝ) := by exact_mod_cast hnat_mul
    linarith
  · have hzero : co2FallTuranNumber ℱ (n + 1) = 0 := by
      rw [co2FallTuranNumber_def]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦
        absurd ((mem_freeHypergraphs_iff.mp hG).mono_edges (by simp)) hempty)
    rw [hzero, Nat.cast_zero, zero_div]; positivity

/-- The normalized falling-square sequence `n ↦ co2FallTuranNumber ℱ n / (12 * n.choose 4)` is
antitone on `Set.Ici 4`. -/
theorem antitoneOn_co2FallTuranNumber_div (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) :
    AntitoneOn (fun n : ℕ ↦ (co2FallTuranNumber ℱ n : ℝ) / (12 * (n.choose 4 : ℝ)))
      (Set.Ici 4) := by
  intro a ha b _ hab
  induction hab with
  | refl => exact le_rfl
  | @step m ham ih =>
      exact (co2FallTuranNumber_div_succ_le ℱ (ha.trans ham)).trans
        (ih (Set.mem_Ici.mpr (ha.trans ham)))

/-- Convergence of the normalized falling-square codegree Turán number to `co2TuranDensity ℱ`. -/
theorem tendsto_co2FallTuranNumber_div_co2TuranDensity
    (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) :
    Tendsto (fun n : ℕ ↦ (co2FallTuranNumber ℱ n : ℝ) / (12 * (n.choose 4 : ℝ)))
      atTop (nhds (co2TuranDensity ℱ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hne : ((fun n : ℕ ↦ (co2FallTuranNumber ℱ n : ℝ) / (12 * (n.choose 4 : ℝ))) ''
      Set.Ici 4).Nonempty := ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
  rcases exists_lt_of_csInf_lt hne (show sInf _ < co2TuranDensity ℱ + ε by
    rw [← co2TuranDensity_def ℱ]; linarith) with ⟨_, ⟨N, hN, rfl⟩, hNlt⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlo := co2TuranDensity_le_co2FallTuranNumber_div ℱ (hN.trans hn)
  have hhi := antitoneOn_co2FallTuranNumber_div ℱ hN (hN.trans hn) hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

/-- **Power-normalized Balogh–Clemen–Lidický limit theorem**:
`2 * co2TuranNumber ℱ n / n ^ 4 → co2TuranDensity ℱ` as `n → ∞`. -/
theorem tendsto_two_mul_co2TuranNumber_div_pow_four
    (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) :
    Tendsto (fun n : ℕ ↦ 2 * (co2TuranNumber ℱ n : ℝ) / (n : ℝ) ^ 4)
      atTop (nhds (co2TuranDensity ℱ)) := by
  have hfall : Tendsto (fun n : ℕ ↦ 2 * (co2FallTuranNumber ℱ n : ℝ) / (n : ℝ) ^ 4)
      atTop (nhds (co2TuranDensity ℱ)) := by
    have hmul := (tendsto_co2FallTuranNumber_div_co2TuranDensity ℱ).mul
      (tendsto_factorial_mul_choose_div_pow 4)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hc0 : (n.choose 4 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac]; field_simp [hc0]; ring
  have herr : Tendsto (fun n : ℕ ↦ 6 * (n.choose 3 : ℝ) / (n : ℝ) ^ 4) atTop (nhds 0) := by
    have hmul := (tendsto_factorial_mul_choose_div_pow 3).mul
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac]; field_simp [hn0]
  have hhi : Tendsto (fun n : ℕ ↦
      2 * (co2FallTuranNumber ℱ n : ℝ) / (n : ℝ) ^ 4 + 6 * (n.choose 3 : ℝ) / (n : ℝ) ^ 4)
      atTop (nhds (co2TuranDensity ℱ)) := by simpa only [add_zero] using hfall.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfall hhi
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast co2FallTuranNumber_le_co2TuranNumber ℱ n)
        (by norm_num)) (by positivity))
    (Eventually.of_forall fun n ↦ ?_)
  have hle : (co2TuranNumber ℱ n : ℝ) ≤ (co2FallTuranNumber ℱ n : ℝ) + 3 * (n.choose 3 : ℝ) := by
    exact_mod_cast co2TuranNumber_le_co2FallTuranNumber_add ℱ n
  rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Balogh–Clemen–Lidický limit theorem** in exact binomial-square normalization:
`co2TuranNumber ℱ n / (n.choose 2 * (n - 2) ^ 2) → co2TuranDensity ℱ` as `n → ∞`. -/
theorem tendsto_co2TuranNumber_div_choose_mul_sq
    (ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) :
    Tendsto (fun n : ℕ ↦ (co2TuranNumber ℱ n : ℝ) / ((n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) ^ 2))
      atTop (nhds (co2TuranDensity ℱ)) := by
  have hsub : Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub
      (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hn, Nat.cast_ofNat, sub_div, div_self hn0]
  have hden : Tendsto (fun n : ℕ ↦
      2 * (n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 4) atTop (nhds 1) := by
    have hmul := (tendsto_factorial_mul_choose_div_pow 2).mul (hsub.pow 2)
    rw [one_pow, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac]; field_simp [hn0]
  have hdiv := (tendsto_two_mul_co2TuranNumber_div_pow_four ℱ).div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hc0 : (n.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n)).ne'
  have hspos : 0 < n - 2 := by omega
  have hs0 : ((n - 2 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]; field_simp [hn0, hc0, hs0]

end BaloghClemenLidicky

/-! ### Single-hypergraph codegree-squared Turán API and sequence lower bounds -/

section SingleCo2Turan

variable {U V W : Type*} [Fintype V]

/-- The **codegree-squared Turán number** `exco_2(n, F)` of a single `3`-uniform hypergraph `F`. -/
noncomputable def singleCo2TuranNumber (F : UniformHypergraph 3 V) (n : ℕ) : ℕ :=
  co2TuranNumber (singletonFamily F) n

/-- Definitional unfolding of `singleCo2TuranNumber F n`. -/
lemma singleCo2TuranNumber_def (F : UniformHypergraph 3 V) (n : ℕ) :
    singleCo2TuranNumber F n = co2TuranNumber (singletonFamily F) n := by rfl

/-- The **codegree-squared Turán density** `σ(F)` of a single `3`-uniform hypergraph `F`. -/
noncomputable def singleCo2TuranDensity (F : UniformHypergraph 3 V) : ℝ :=
  co2TuranDensity (singletonFamily F)

/-- Definitional unfolding of `singleCo2TuranDensity F`. -/
lemma singleCo2TuranDensity_def (F : UniformHypergraph 3 V) :
    singleCo2TuranDensity F = co2TuranDensity (singletonFamily F) := by rfl

/-- The single-hypergraph codegree-squared Turán density is nonnegative. -/
theorem singleCo2TuranDensity_nonneg (F : UniformHypergraph 3 V) :
    0 ≤ singleCo2TuranDensity F := co2TuranDensity_nonneg (singletonFamily F)

/-- The single-hypergraph codegree-squared Turán density is at most `1`. -/
theorem singleCo2TuranDensity_le_one (F : UniformHypergraph 3 V) :
    singleCo2TuranDensity F ≤ 1 := co2TuranDensity_le_one (singletonFamily F)

/-- Any `F`-free `3`-uniform hypergraph `G` on `W` satisfies
`G.co2 ≤ singleCo2TuranNumber F |W|`. -/
theorem co2_le_singleCo2TuranNumber_of_fintype [Fintype W] [DecidableEq W]
    {F : UniformHypergraph 3 V} {G : UniformHypergraph 3 W} (hG : ¬ F.Embeds G) :
    G.co2 ≤ singleCo2TuranNumber F (Fintype.card W) :=
  singleCo2TuranNumber_def F _ ▸
    co2_le_co2TuranNumber_of_fintype (isFree_singletonFamily_iff.mpr hG)

/-- Convergence of `singleCo2TuranNumber F n / (n.choose 2 * (n - 2) ^ 2)` to
`singleCo2TuranDensity F`. -/
theorem tendsto_singleCo2TuranNumber_div (F : UniformHypergraph 3 V) :
    Tendsto (fun n : ℕ ↦
        (singleCo2TuranNumber F n : ℝ) / ((n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) ^ 2))
      atTop (nhds (singleCo2TuranDensity F)) :=
  tendsto_co2TuranNumber_div_choose_mul_sq (singletonFamily F)

/-- Convergence of `2 * singleCo2TuranNumber F n / n ^ 4` to `singleCo2TuranDensity F`. -/
theorem tendsto_two_mul_singleCo2TuranNumber_div_pow_four (F : UniformHypergraph 3 V) :
    Tendsto (fun n : ℕ ↦ 2 * (singleCo2TuranNumber F n : ℝ) / (n : ℝ) ^ 4)
      atTop (nhds (singleCo2TuranDensity F)) :=
  tendsto_two_mul_co2TuranNumber_div_pow_four (singletonFamily F)

/-- If `F₁.Embeds F₂`, then `singleCo2TuranNumber F₁ n ≤ singleCo2TuranNumber F₂ n`. -/
theorem singleCo2TuranNumber_mono_of_embeds [Fintype U] [DecidableEq V]
    {F₁ : UniformHypergraph 3 U} {F₂ : UniformHypergraph 3 V} (h : F₁.Embeds F₂) (n : ℕ) :
    singleCo2TuranNumber F₁ n ≤ singleCo2TuranNumber F₂ n := by
  rw [singleCo2TuranNumber_def, singleCo2TuranNumber_def, co2TuranNumber_def, co2TuranNumber_def]
  refine Finset.sup_mono fun H hH ↦ ?_
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH ⊢
  exact fun h₂ ↦ hH (embeds_trans3 h h₂)

/-- If `F₁.Embeds F₂`, then `singleCo2TuranDensity F₁ ≤ singleCo2TuranDensity F₂`. -/
theorem singleCo2TuranDensity_mono_of_embeds [Fintype U] [DecidableEq V]
    {F₁ : UniformHypergraph 3 U} {F₂ : UniformHypergraph 3 V} (h : F₁.Embeds F₂) :
    singleCo2TuranDensity F₁ ≤ singleCo2TuranDensity F₂ :=
  le_of_tendsto_of_tendsto (tendsto_two_mul_singleCo2TuranNumber_div_pow_four F₁)
    (tendsto_two_mul_singleCo2TuranNumber_div_pow_four F₂) <|
    Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast singleCo2TuranNumber_mono_of_embeds h n)
        (by norm_num)) (by positivity)

private lemma singletonFamily_congr3 [Fintype U] {F₁ : UniformHypergraph 3 U}
    {F₂ : UniformHypergraph 3 V} (h : F₁.IsIso F₂) : singletonFamily F₁ = singletonFamily F₂ := by
  rcases isIso_iff.mp h with ⟨φ⟩
  ext G; simp only [singletonFamily_def, Set.mem_ofPred_eq, Fintype.card_congr φ.toEquiv]
  exact ⟨fun ⟨hm, hG⟩ ↦ ⟨hm, h.symm.trans hG⟩, fun ⟨hm, hG⟩ ↦ ⟨hm, h.trans hG⟩⟩

/-- Isomorphic `3`-uniform hypergraphs have equal codegree-squared Turán numbers. -/
theorem singleCo2TuranNumber_congr [Fintype U] {F₁ : UniformHypergraph 3 U}
    {F₂ : UniformHypergraph 3 V} (h : F₁.IsIso F₂) (n : ℕ) :
    singleCo2TuranNumber F₁ n = singleCo2TuranNumber F₂ n := by
  rw [singleCo2TuranNumber_def, singleCo2TuranNumber_def, singletonFamily_congr3 h]

/-- Isomorphic `3`-uniform hypergraphs have equal codegree-squared Turán densities. -/
theorem singleCo2TuranDensity_congr [Fintype U] {F₁ : UniformHypergraph 3 U}
    {F₂ : UniformHypergraph 3 V} (h : F₁.IsIso F₂) :
    singleCo2TuranDensity F₁ = singleCo2TuranDensity F₂ := by
  rw [singleCo2TuranDensity_def, singleCo2TuranDensity_def, singletonFamily_congr3 h]

/-- **Sequence lower bound for `3`-uniform Turán density**: if `(G k)` is a sequence of `F`-free
`3`-uniform hypergraphs with `|W k| → ∞` and `6 * #(G k).edges / |W k| ^ 3 → c`, then
`c ≤ singleTuranDensity F`. -/
theorem le_singleTuranDensity_of_seq {F : UniformHypergraph 3 V}
    {W : ℕ → Type*} [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (G : ∀ k, UniformHypergraph 3 (W k)) (hfree : ∀ k, ¬ F.Embeds (G k))
    (hcard : Tendsto (fun k ↦ Fintype.card (W k)) atTop atTop) {c : ℝ}
    (hlim : Tendsto (fun k ↦ 6 * (#(G k).edges : ℝ) / (Fintype.card (W k) : ℝ) ^ 3)
      atTop (nhds c)) : c ≤ singleTuranDensity F := by
  have hcomp : Tendsto
      (fun k ↦ 6 * (singleTuranNumber F (Fintype.card (W k)) : ℝ) / (Fintype.card (W k) : ℝ) ^ 3)
      atTop (nhds (singleTuranDensity F)) := by
    simpa [Function.comp_def, Nat.factorial] using
      (tendsto_factorial_mul_singleTuranNumber_div_pow F).comp hcard
  exact le_of_tendsto_of_tendsto hlim hcomp <| Eventually.of_forall fun k ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_edges_le_singleTuranNumber_of_fintype (hfree k)) (by norm_num))
      (by positivity)

/-- **Eventually-bounded sequence lower bound for `3`-uniform Turán density**: if `(G k)` is
`F`-free with `|W k| → ∞` and eventually `c ≤ 6 * #(G k).edges / |W k| ^ 3`, then
`c ≤ singleTuranDensity F`. -/
theorem le_singleTuranDensity_of_eventually_ge {F : UniformHypergraph 3 V}
    {W : ℕ → Type*} [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (G : ∀ k, UniformHypergraph 3 (W k)) (hfree : ∀ k, ¬ F.Embeds (G k))
    (hcard : Tendsto (fun k ↦ Fintype.card (W k)) atTop atTop) {c : ℝ}
    (hge : ∀ᶠ k in atTop, c ≤ 6 * (#(G k).edges : ℝ) / (Fintype.card (W k) : ℝ) ^ 3) :
    c ≤ singleTuranDensity F := by
  have hcomp : Tendsto
      (fun k ↦ 6 * (singleTuranNumber F (Fintype.card (W k)) : ℝ) / (Fintype.card (W k) : ℝ) ^ 3)
      atTop (nhds (singleTuranDensity F)) := by
    simpa [Function.comp_def, Nat.factorial] using
      (tendsto_factorial_mul_singleTuranNumber_div_pow F).comp hcard
  refine ge_of_tendsto hcomp ?_
  filter_upwards [hge] with k hk
  exact hk.trans <| div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast card_edges_le_singleTuranNumber_of_fintype (hfree k)) (by norm_num))
    (by positivity)

/-- **Sequence lower bound for codegree-squared Turán density**: if `(G k)` is a sequence of
`F`-free `3`-uniform hypergraphs with `|W k| → ∞` and `2 * (G k).co2 / |W k| ^ 4 → c`, then
`c ≤ singleCo2TuranDensity F`. -/
theorem le_singleCo2TuranDensity_of_seq {F : UniformHypergraph 3 V}
    {W : ℕ → Type*} [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (G : ∀ k, UniformHypergraph 3 (W k)) (hfree : ∀ k, ¬ F.Embeds (G k))
    (hcard : Tendsto (fun k ↦ Fintype.card (W k)) atTop atTop) {c : ℝ}
    (hlim : Tendsto (fun k ↦ 2 * ((G k).co2 : ℝ) / (Fintype.card (W k) : ℝ) ^ 4)
      atTop (nhds c)) : c ≤ singleCo2TuranDensity F :=
  le_of_tendsto_of_tendsto hlim
    ((tendsto_two_mul_singleCo2TuranNumber_div_pow_four F).comp hcard) <|
    Eventually.of_forall fun k ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast co2_le_singleCo2TuranNumber_of_fintype (hfree k)) (by norm_num))
      (by positivity)

/-- **Eventually-bounded sequence lower bound for codegree-squared Turán density**: if `(G k)` is
`F`-free with `|W k| → ∞` and eventually `c ≤ 2 * (G k).co2 / |W k| ^ 4`, then
`c ≤ singleCo2TuranDensity F`. -/
theorem le_singleCo2TuranDensity_of_eventually_ge {F : UniformHypergraph 3 V}
    {W : ℕ → Type*} [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (G : ∀ k, UniformHypergraph 3 (W k)) (hfree : ∀ k, ¬ F.Embeds (G k))
    (hcard : Tendsto (fun k ↦ Fintype.card (W k)) atTop atTop) {c : ℝ}
    (hge : ∀ᶠ k in atTop, c ≤ 2 * ((G k).co2 : ℝ) / (Fintype.card (W k) : ℝ) ^ 4) :
    c ≤ singleCo2TuranDensity F := by
  refine ge_of_tendsto ((tendsto_two_mul_singleCo2TuranNumber_div_pow_four F).comp hcard) ?_
  filter_upwards [hge] with k hk
  exact hk.trans <| div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast co2_le_singleCo2TuranNumber_of_fintype (hfree k)) (by norm_num))
    (by positivity)

end SingleCo2Turan

/-! ### Non-vacuity witnesses -/

section Witnesses

private lemma codegree_complete_pair {n : ℕ} {X : Finset (Fin n)} (hX : #X = 2) :
    (complete 3 (Fin n)).codegree X = n - 2 := by
  rw [codegree_def]
  have hbij : #((complete 3 (Fin n)).edges.filter (X ⊆ ·)) = #((univ \ X).powersetCard 1) := by
    refine card_bij (fun e _ ↦ e \ X)
      (fun e he ↦ let ⟨heC, hXe⟩ := mem_filter.mp he
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ e) Subset.rfl,
          by rw [card_sdiff_of_subset hXe, mem_edges_complete.mp heC, hX]⟩)
      (fun e₁ h₁ e₂ h₂ hEq ↦ by
        rw [← union_sdiff_of_subset (mem_filter.mp h₁).2,
          ← union_sdiff_of_subset (mem_filter.mp h₂).2, hEq])
      (fun W hW ↦ by
        rcases mem_powersetCard.mp hW with ⟨hWsub, hW1⟩
        have hdisj : Disjoint X W := Disjoint.mono_right hWsub disjoint_sdiff_self_right
        exact ⟨X ∪ W, mem_filter.mpr ⟨mem_edges_complete.mpr
          (by rw [card_union_of_disjoint hdisj, hX, hW1]), subset_union_left⟩,
          union_sdiff_cancel_left hdisj⟩)
  rw [hbij, card_powersetCard, Nat.choose_one_right, card_sdiff_of_subset (subset_univ X),
    card_univ, Fintype.card_fin, hX]

/-- Non-vacuity witness: `co2 (complete 3 (Fin 4)) = 24`. -/
theorem co2_complete_fin4 : (complete 3 (Fin 4)).co2 = 24 := by
  rw [co2_def, sum_congr rfl fun X hX ↦ by rw [codegree_complete_pair (mem_powersetCard.mp hX).2]]
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin]; decide

/-- Non-vacuity witness: `co2Fall (complete 3 (Fin 4)) = 12`. -/
theorem co2Fall_complete_fin4 : (complete 3 (Fin 4)).co2Fall = 12 := by
  rw [co2Fall_def,
    sum_congr rfl fun X hX ↦ by rw [codegree_complete_pair (mem_powersetCard.mp hX).2]]
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin]; decide

/-- Non-vacuity witness: `co2 (empty 3 (Fin 4)) = 0`. -/
theorem co2_empty_fin4 : (empty 3 (Fin 4)).co2 = 0 := co2_empty

end Witnesses

end TauCeti.UniformHypergraph
