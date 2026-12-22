module

public import PaperLib.Combinatorics.Hypergraph.Girth
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import PaperLib.Combinatorics.Hypergraph.TuranDensity

/-!
# Linear Uniform Hypergraph Extraction and Linear Turán Numbers

This module extends the linear uniform hypergraph infrastructure in
`PaperLib.Combinatorics.Hypergraph.LinearBerge` (`TauCeti.UniformHypergraph.IsLinear`) with
decidability, hypergraph-embedding invariance, Berge/Levi girth bridges, greedy maximal linear
subhypergraph extraction under bounded pair codegree, and linear Turán numbers
(`linearTuranNumber`, `linearExtremalNumber`):

1. **Decidability, embedding invariance, and girth bridges**: `instDecidablePredIsLinear`,
   `IsEmbed.isLinear`, `IsLinear.three_le_egirth_toHypergraph`, and
   `IsLinear.six_le_egirth_leviGraph_toHypergraph`.
2. **`3`-uniform Steiner specializations and maximal linear subhypergraph extraction**:
   `IsLinear.three_mul_card_edges_le`, `IsLinear.six_mul_card_edges_le`, and greedy maximal linear
   subhypergraph extraction under bounded pair codegree
   (`exists_isLinear_subhypergraph_of_maxCodegree_le`,
   `exists_isLinear_subhypergraph_of_maxCodegree_two_le`).
3. **Linear Turán numbers**: `linearHypergraphs`, `linearFreeHypergraphs`, `linearTuranNumber`,
   and `linearExtremalNumber`, together with edge-count upper bounds on `Fin n` and arbitrary
   finite types, attainment, comparison with `singleTuranNumber` and `n.choose 2 / r.choose 2`,
   embedding monotonicity, and isomorphism invariance.
4. **Domain-authentic witnesses**: the Fano plane `fanoLinearHypergraph` on `Fin 7`,
   non-linearity of `complete 3 (Fin 4)` ($K_4^{(3)}$), `¬ (complete 3 (Fin 4)).Embeds H` for every
   linear `3`-uniform hypergraph `H`, and the exact value
   `linearExtremalNumber (complete 3 (Fin 4)) 7 = 7`.

## Main declarations

- `TauCeti.UniformHypergraph.instDecidablePredIsLinear`, `IsEmbed.isLinear`,
  `IsLinear.three_le_egirth_toHypergraph`, `IsLinear.six_le_egirth_leviGraph_toHypergraph`
- `TauCeti.UniformHypergraph.IsLinear.codegree_pair_le_one`, `IsLinear.eq_of_pair_subset`,
  `IsLinear.three_mul_card_edges_le`, `IsLinear.six_mul_card_edges_le`,
  `exists_isLinear_subhypergraph_of_maxCodegree_le`,
  `exists_isLinear_subhypergraph_of_maxCodegree_two_le`
- `TauCeti.UniformHypergraph.linearHypergraphs`, `linearFreeHypergraphs`, `linearTuranNumber`,
  `linearExtremalNumber`, `card_edges_le_linearTuranNumber`, `card_edges_le_linearExtremalNumber`,
  `card_edges_le_linearExtremalNumber_of_fintype`,
  `exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber`,
  `linearTuranNumber_le_turanNumber`, `linearExtremalNumber_le_singleTuranNumber`,
  `linearExtremalNumber_le_choose_div`, `linearExtremalNumber_mono_of_embeds`,
  `linearExtremalNumber_congr`
- `TauCeti.UniformHypergraph.fanoLinearHypergraph`, `isLinear_fanoLinearHypergraph`,
  `card_edges_fanoLinearHypergraph`, `not_isLinear_complete_three_fin_four`,
  `not_embeds_complete_three_fin_four_of_isLinear`,
  `linearExtremalNumber_complete_three_fin_four_seven`

## References

* Jozsef Solymosi, *Wickets in 3-uniform Hypergraphs*, arXiv:2305.01193 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Decidability, Embedding Invariance, and Girth Bridges -/

section IsLinear

variable {r : ℕ} {U V : Type*}

/-- Decidability of `H.IsLinear`. -/
instance instDecidablePredIsLinear [DecidableEq V] :
    DecidablePred (IsLinear (k := r) (V := V)) :=
  fun H ↦ decidable_of_iff
    (∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1)
    isLinear_iff_card_inter_le_one.symm

/-- Any `r`-uniform hypergraph embedding into a linear hypergraph is itself linear. -/
theorem IsEmbed.isLinear [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} {f : U → V}
    (hf : F.IsEmbed H f) (hH : H.IsLinear) : F.IsLinear := by
  classical
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  have h1 : e₁.image f ∈ H.edges := hhom.image_mem he₁
  have h2 : e₂.image f ∈ H.edges := hhom.image_mem he₂
  have himg_ne : e₁.image f ≠ e₂.image f := fun hEq ↦ hne (image_injective hinj hEq)
  have hcard : #((e₁.image f) ∩ (e₂.image f)) ≤ 1 := hH.card_inter_le_one h1 h2 himg_ne
  rwa [← image_inter _ _ hinj, card_image_of_injective _ hinj] at hcard

/-- A linear `r`-uniform hypergraph has extended Berge girth at least `3`. -/
theorem IsLinear.three_le_egirth_toHypergraph {H : UniformHypergraph r V}
    (hH : H.IsLinear) : (3 : ℕ∞) ≤ H.toHypergraph.egirth :=
  Hypergraph.three_le_egirth_iff_isLinear.mpr (isLinear_toHypergraph_iff.mpr hH)

/-- The Levi incidence graph of a linear `r`-uniform hypergraph has extended girth at least `6`. -/
theorem IsLinear.six_le_egirth_leviGraph_toHypergraph {H : UniformHypergraph r V}
    (hH : H.IsLinear) : 6 ≤ H.toHypergraph.leviGraph.egirth :=
  (Hypergraph.six_le_egirth_leviGraph_iff_isLinear H.toHypergraph).mpr
    (isLinear_toHypergraph_iff.mpr hH)

end IsLinear

/-! ### 2. Pair Codegrees, `3`-Uniform Steiner Bounds, and Maximal Linear Extraction -/

section CountingAndExtraction

variable {r : ℕ} {V : Type*}

/-- In a linear hypergraph, any two hyperedges containing a pair `{x, y}` (`x ≠ y`) must
coincide. -/
theorem IsLinear.eq_of_pair_subset {H : UniformHypergraph r V} (hH : H.IsLinear)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges)
    {x y : V} (hxy : x ≠ y) (hx₁ : x ∈ e₁) (hy₁ : y ∈ e₁) (hx₂ : x ∈ e₂) (hy₂ : y ∈ e₂) :
    e₁ = e₂ :=
  hH.eq_of_mem_of_ne hxy he₁ he₂ hx₁ hy₁ hx₂ hy₂

/-- Every distinct pair `{x, y}` (`x ≠ y`) in a linear hypergraph has codegree at most `1`. -/
theorem IsLinear.codegree_pair_le_one [DecidableEq V] {H : UniformHypergraph r V} (hH : H.IsLinear)
    {x y : V} (hxy : x ≠ y) : H.codegree {x, y} ≤ 1 :=
  isLinear_iff_codegree_pair_le_one.mp hH hxy

/-- For `3`-uniform linear hypergraphs on `V`, `3 * #H.edges ≤ (Fintype.card V).choose 2`. -/
theorem IsLinear.three_mul_card_edges_le [Fintype V] {H : UniformHypergraph 3 V}
    (hH : H.IsLinear) : 3 * #H.edges ≤ (Fintype.card V).choose 2 := by
  simpa using hH.choose_two_mul_card_edges_le

/-- For `3`-uniform linear hypergraphs on `V`, `6 * #H.edges ≤ |V| * (|V| - 1)`. -/
theorem IsLinear.six_mul_card_edges_le [Fintype V] {H : UniformHypergraph 3 V}
    (hH : H.IsLinear) : 6 * #H.edges ≤ Fintype.card V * (Fintype.card V - 1) := by
  simpa using hH.mul_card_edges_le_card_mul_pred

/-- **Greedy maximal linear subhypergraph extraction under bounded pair codegree**: if every pair
`p` of `2` vertices in `H : UniformHypergraph r V` has `H.codegree p ≤ k`, then `H` contains a
linear subhypergraph `H'` satisfying `#H.edges ≤ (1 + r.choose 2 * (k - 1)) * #H'.edges`. -/
theorem exists_isLinear_subhypergraph_of_maxCodegree_le [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) {k : ℕ}
    (hk : ∀ p ∈ (univ : Finset V).powersetCard 2, H.codegree p ≤ k) :
    ∃ H' : UniformHypergraph r V,
      H'.edges ⊆ H.edges ∧
      H'.IsLinear ∧
      #H.edges ≤ (1 + r.choose 2 * (k - 1)) * #H'.edges := by
  let P : Finset (Finset (Finset V)) :=
    H.edges.powerset.filter fun E ↦ (E : Set (Finset V)).Pairwise fun e₁ e₂ ↦ #(e₁ ∩ e₂) ≤ 1
  have hPne : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨E', hE'P, hE'max⟩ := exists_max_image P Finset.card hPne
  rcases mem_filter.mp hE'P with ⟨hE'pow, hE'lin⟩
  have hE'sub : E' ⊆ H.edges := mem_powerset.mp hE'pow
  let cover (g : Finset V) : Finset (Finset V) :=
    (g.powersetCard 2).biUnion fun p ↦ (H.edges.filter (p ⊆ ·)).erase g
  have hcov_sub : H.edges \ E' ⊆ E'.biUnion cover := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heH, heE'⟩
    have hnotP : insert e E' ∉ P := fun hmem ↦ by
      have hle := hE'max (insert e E') hmem
      rw [card_insert_of_notMem heE'] at hle
      omega
    have hpow : insert e E' ∈ H.edges.powerset := mem_powerset.mpr (insert_subset heH hE'sub)
    have hnotlin :
        ¬ (insert e (E' : Set (Finset V))).Pairwise fun e₁ e₂ ↦ #(e₁ ∩ e₂) ≤ 1 :=
      fun hlin ↦ hnotP (mem_filter.mpr ⟨hpow, by simpa only [coe_insert] using hlin⟩)
    simp only [Set.Pairwise, Set.mem_insert_iff, mem_coe, ne_eq, not_forall, not_le] at hnotlin
    rcases hnotlin with ⟨a, ha, b, hb, hab, hcard⟩
    have hpair : ∃ g ∈ E', g ≠ e ∧ 2 ≤ #(g ∩ e) := by
      rcases ha with rfl | haE' <;> rcases hb with rfl | hbE'
      · exact (hab rfl).elim
      · exact ⟨b, hbE', fun h ↦ hab h.symm, by rw [inter_comm]; omega⟩
      · exact ⟨a, haE', hab, by omega⟩
      · exact absurd (hE'lin (mem_coe.mpr haE') (mem_coe.mpr hbE') hab) (by omega)
    rcases hpair with ⟨g, hgE', hge, hge2⟩
    obtain ⟨p, hpsub, hpcard⟩ := Finset.exists_subset_card_eq hge2
    refine mem_biUnion.mpr ⟨g, hgE', mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
    · exact mem_powersetCard.mpr ⟨hpsub.trans inter_subset_left, hpcard⟩
    · exact mem_erase.mpr ⟨hge.symm, mem_filter.mpr ⟨heH, hpsub.trans inter_subset_right⟩⟩
  have hcov_card : ∀ g ∈ E', #(cover g) ≤ r.choose 2 * (k - 1) := by
    intro g hgE'
    have hgH : g ∈ H.edges := hE'sub hgE'
    calc #(cover g)
        ≤ ∑ p ∈ g.powersetCard 2, #((H.edges.filter (p ⊆ ·)).erase g) := card_biUnion_le
      _ ≤ ∑ _p ∈ g.powersetCard 2, (k - 1) := by
          refine sum_le_sum fun p hp ↦ ?_
          rcases mem_powersetCard.mp hp with ⟨hpg, hp2⟩
          have hgmem : g ∈ H.edges.filter (p ⊆ ·) := mem_filter.mpr ⟨hgH, hpg⟩
          rw [card_erase_of_mem hgmem, ← codegree_def]
          exact Nat.sub_le_sub_right
            (hk p (mem_powersetCard.mpr ⟨subset_univ _, hp2⟩)) 1
      _ = r.choose 2 * (k - 1) := by
          rw [sum_const, card_powersetCard, H.edge_card g hgH, smul_eq_mul]
  have hsdiff_le : #(H.edges \ E') ≤ r.choose 2 * (k - 1) * #E' := by
    calc #(H.edges \ E')
        ≤ #(E'.biUnion cover) := card_le_card hcov_sub
      _ ≤ ∑ g ∈ E', #(cover g) := card_biUnion_le
      _ ≤ ∑ _g ∈ E', r.choose 2 * (k - 1) := sum_le_sum hcov_card
      _ = r.choose 2 * (k - 1) * #E' := by rw [sum_const, smul_eq_mul, mul_comm]
  refine ⟨⟨E', fun e he ↦ H.edge_card e (hE'sub he)⟩, hE'sub,
    isLinear_iff_card_inter_le_one.mpr hE'lin, ?_⟩
  have hadd : #(H.edges \ E') + #E' = #H.edges := card_sdiff_add_card_eq_card hE'sub
  dsimp only
  linarith

/-- Specialization of `exists_isLinear_subhypergraph_of_maxCodegree_le` expressed via
`H.maxCodegree 2 ≤ k`. -/
theorem exists_isLinear_subhypergraph_of_maxCodegree_two_le [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) {k : ℕ} (hk : H.maxCodegree 2 ≤ k) :
    ∃ H' : UniformHypergraph r V,
      H'.edges ⊆ H.edges ∧
      H'.IsLinear ∧
      #H.edges ≤ (1 + r.choose 2 * (k - 1)) * #H'.edges :=
  exists_isLinear_subhypergraph_of_maxCodegree_le H fun _ hp ↦
    (H.codegree_le_maxCodegree (mem_powersetCard.mp hp).2).trans hk

end CountingAndExtraction

/-! ### 3. Linear Turán Numbers -/

section LinearTuran

variable {r : ℕ} {U V W : Type*}

/-- The finite set of all linear `r`-uniform hypergraphs on `Fin n`. -/
noncomputable def linearHypergraphs (r n : ℕ) : Finset (UniformHypergraph r (Fin n)) :=
  (freeHypergraphs r ∅ n).filter IsLinear

/-- Definitional unfolding of `linearHypergraphs r n`. -/
lemma linearHypergraphs_def (r n : ℕ) :
    linearHypergraphs r n = (freeHypergraphs r ∅ n).filter IsLinear := rfl

/-- Membership characterization of `linearHypergraphs r n`. -/
@[simp, grind =]
lemma mem_linearHypergraphs_iff {n : ℕ} {H : UniformHypergraph r (Fin n)} :
    H ∈ linearHypergraphs r n ↔ H.IsLinear := by
  simp [linearHypergraphs_def, mem_freeHypergraphs_iff, isFree_iff]

/-- The finite set of all `ℱ`-free linear `r`-uniform hypergraphs on `Fin n`. -/
noncomputable def linearFreeHypergraphs (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    Finset (UniformHypergraph r (Fin n)) :=
  by classical exact (freeHypergraphs r ℱ n).filter IsLinear

/-- Definitional unfolding of `linearFreeHypergraphs`. -/
lemma linearFreeHypergraphs_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    linearFreeHypergraphs r ℱ n =
      (by classical exact (freeHypergraphs r ℱ n).filter IsLinear) := rfl

/-- Membership characterization of `linearFreeHypergraphs`. -/
@[simp, grind =]
lemma mem_linearFreeHypergraphs_iff {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r (Fin n)} :
    H ∈ linearFreeHypergraphs r ℱ n ↔ H.IsFree ℱ ∧ H.IsLinear := by
  classical
  simp [linearFreeHypergraphs_def, mem_freeHypergraphs_iff]

/-- The **linear Turán number** `ex_L(n, ℱ)` of a forbidden family `ℱ`: the maximum number of
hyperedges in an `ℱ`-free linear `r`-uniform hypergraph on `Fin n`. -/
noncomputable def linearTuranNumber (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) : ℕ :=
  (linearFreeHypergraphs r ℱ n).sup fun H ↦ #H.edges

/-- Definitional unfolding of `linearTuranNumber`. -/
lemma linearTuranNumber_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    linearTuranNumber r ℱ n = (linearFreeHypergraphs r ℱ n).sup fun H ↦ #H.edges := rfl

/-- Any `ℱ`-free linear `r`-uniform hypergraph on `Fin n` has at most `linearTuranNumber r ℱ n`
edges. -/
theorem card_edges_le_linearTuranNumber {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r (Fin n)}
    (hfree : H.IsFree ℱ) (hlin : H.IsLinear) :
    #H.edges ≤ linearTuranNumber r ℱ n :=
  linearTuranNumber_def r ℱ n ▸ Finset.le_sup
    (f := fun G : UniformHypergraph r (Fin n) ↦ #G.edges)
    (mem_linearFreeHypergraphs_iff.mpr ⟨hfree, hlin⟩)

/-- Every `ℱ`-free linear `r`-uniform hypergraph on a finite type `V` has at most
`linearTuranNumber r ℱ |V|` edges. -/
theorem card_edges_le_linearTuranNumber_of_fintype [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r V}
    (hfree : H.IsFree ℱ) (hlin : H.IsLinear) :
    #H.edges ≤ linearTuranNumber r ℱ (Fintype.card V) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← card_edges_mapEquiv φ H]
  have hfree' : (H.mapEquiv φ).IsFree ℱ := isFree_iff.mpr fun F hF hFemb ↦ by
    rcases embeds_iff.mp hFemb with ⟨f, hf⟩
    have hF_H : F.2.Embeds H := ((H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.comp hf).embeds
    exact isFree_iff.mp hfree F hF hF_H
  exact card_edges_le_linearTuranNumber hfree' (hlin.mapEquiv φ)

/-- The **linear Turán number** `ex_L(n, F)` of a single `r`-uniform hypergraph `F` on a finite
vertex type `V`. -/
noncomputable def linearExtremalNumber [Fintype V] (F : UniformHypergraph r V) (n : ℕ) : ℕ :=
  linearTuranNumber r (singletonFamily F) n

/-- Definitional unfolding of `linearExtremalNumber F n`. -/
lemma linearExtremalNumber_def [Fintype V] (F : UniformHypergraph r V) (n : ℕ) :
    linearExtremalNumber F n = linearTuranNumber r (singletonFamily F) n := rfl

/-- Any `F`-free linear `r`-uniform hypergraph on `Fin n` has at most
`linearExtremalNumber F n` edges. -/
theorem card_edges_le_linearExtremalNumber [Fintype V] {n : ℕ} {F : UniformHypergraph r V}
    {H : UniformHypergraph r (Fin n)} (hfree : ¬ F.Embeds H) (hlin : H.IsLinear) :
    #H.edges ≤ linearExtremalNumber F n := by
  rw [linearExtremalNumber_def]
  exact card_edges_le_linearTuranNumber (isFree_singletonFamily_iff.mpr hfree) hlin

/-- Any `F`-free linear `r`-uniform hypergraph on a finite type `W` has at most
`linearExtremalNumber F |W|` edges. -/
theorem card_edges_le_linearExtremalNumber_of_fintype [Fintype V] [Fintype W] [DecidableEq W]
    {F : UniformHypergraph r V} {H : UniformHypergraph r W}
    (hfree : ¬ F.Embeds H) (hlin : H.IsLinear) :
    #H.edges ≤ linearExtremalNumber F (Fintype.card W) := by
  rw [linearExtremalNumber_def]
  exact card_edges_le_linearTuranNumber_of_fintype (isFree_singletonFamily_iff.mpr hfree) hlin

/-- If `¬ F.Embeds (empty r (Fin n))`, some `F`-free linear `r`-uniform hypergraph on `Fin n`
attains `linearExtremalNumber F n`. -/
theorem exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber [Fintype V] {n : ℕ}
    {F : UniformHypergraph r V} (hF : ¬ F.Embeds (empty r (Fin n))) :
    ∃ H : UniformHypergraph r (Fin n), H.IsLinear ∧ ¬ F.Embeds H ∧
      #H.edges = linearExtremalNumber F n := by
  have hempty : empty r (Fin n) ∈ linearFreeHypergraphs r (singletonFamily F) n :=
    mem_linearFreeHypergraphs_iff.mpr ⟨isFree_singletonFamily_iff.mpr hF, isLinear_empty⟩
  obtain ⟨H, hH, hEq⟩ := Finset.exists_mem_eq_sup
    (linearFreeHypergraphs r (singletonFamily F) n) ⟨empty r (Fin n), hempty⟩ fun G ↦ #G.edges
  rcases mem_linearFreeHypergraphs_iff.mp hH with ⟨hfree, hlin⟩
  exact ⟨H, hlin, isFree_singletonFamily_iff.mp hfree, by rw [linearExtremalNumber_def,
    linearTuranNumber_def, hEq]⟩

/-- The linear Turán number never exceeds the unrestricted Turán number. -/
theorem linearTuranNumber_le_turanNumber (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    linearTuranNumber r ℱ n ≤ turanNumber r ℱ n := by
  rw [linearTuranNumber_def, turanNumber_def]
  refine Finset.sup_mono fun H hH ↦ ?_
  rw [mem_linearFreeHypergraphs_iff] at hH
  exact mem_freeHypergraphs_iff.mpr hH.1

/-- The single-hypergraph linear Turán number never exceeds `singleTuranNumber F n`. -/
theorem linearExtremalNumber_le_singleTuranNumber [Fintype V] (F : UniformHypergraph r V)
    (n : ℕ) : linearExtremalNumber F n ≤ singleTuranNumber F n := by
  rw [linearExtremalNumber_def, singleTuranNumber_def]
  exact linearTuranNumber_le_turanNumber r (singletonFamily F) n

/-- Steiner pair-packing upper bound on the linear Turán number:
`r.choose 2 * linearExtremalNumber F n ≤ n.choose 2`. -/
theorem linearExtremalNumber_le_choose_div [Fintype V] (F : UniformHypergraph r V) (n : ℕ) :
    r.choose 2 * linearExtremalNumber F n ≤ n.choose 2 := by
  rcases (linearFreeHypergraphs r (singletonFamily F) n).eq_empty_or_nonempty with hemp | hne
  · simp [linearExtremalNumber_def, linearTuranNumber_def, hemp]
  · obtain ⟨H, hH, hEq⟩ := Finset.exists_mem_eq_sup _ hne fun G ↦ #G.edges
    rcases mem_linearFreeHypergraphs_iff.mp hH with ⟨_, hlin⟩
    rw [linearExtremalNumber_def, linearTuranNumber_def, hEq]
    simpa using hlin.choose_two_mul_card_edges_le

/-- If `F₁` embeds into `F₂`, then `linearExtremalNumber F₁ n ≤ linearExtremalNumber F₂ n`. -/
theorem linearExtremalNumber_mono_of_embeds [Fintype U] [Fintype V] [DecidableEq V]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} (h : F₁.Embeds F₂) (n : ℕ) :
    linearExtremalNumber F₁ n ≤ linearExtremalNumber F₂ n := by
  rw [linearExtremalNumber_def, linearExtremalNumber_def,
    linearTuranNumber_def, linearTuranNumber_def]
  refine Finset.sup_mono fun H hH ↦ ?_
  rcases mem_linearFreeHypergraphs_iff.mp hH with ⟨hfree, hlin⟩
  rw [isFree_singletonFamily_iff] at hfree
  refine mem_linearFreeHypergraphs_iff.mpr ⟨isFree_singletonFamily_iff.mpr ?_, hlin⟩
  intro hF₂
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases embeds_iff.mp hF₂ with ⟨g, hg⟩
  exact hfree (hg.comp hf).embeds

/-- Isomorphic hypergraphs have equal linear Turán numbers for every `n`. -/
theorem linearExtremalNumber_congr [Fintype U] [Fintype V]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} (h : F₁.IsIso F₂) (n : ℕ) :
    linearExtremalNumber F₁ n = linearExtremalNumber F₂ n := by
  classical
  rcases isIso_iff.mp h with ⟨φ⟩
  have h12 : F₁.Embeds F₂ := φ.isInducedEmbed.isEmbed.embeds
  have h21 : F₂.Embeds F₁ := φ.symm.isInducedEmbed.isEmbed.embeds
  exact le_antisymm (linearExtremalNumber_mono_of_embeds h12 n)
    (linearExtremalNumber_mono_of_embeds h21 n)

end LinearTuran

/-! ### 4. Concrete Linear Witnesses and Extremal Base Cases -/

section Witnesses

private def fanoEdge (i : Fin 7) : Finset (Fin 7) := {i, i + 1, i + 3}

private lemma fanoEdge_pairwise :
    ∀ i j : Fin 7, i ≠ j → #(fanoEdge i ∩ fanoEdge j) ≤ 1 := by
  decide

private lemma exists_fanoEdge_eq_of_mem {e : Finset (Fin 7)}
    (he : e ∈ ({{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6},
      {4, 5, 0}, {5, 6, 1}, {6, 0, 2}} : Finset (Finset (Fin 7)))) :
    ∃ i : Fin 7, e = fanoEdge i := by
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩

/-- The **Fano plane** `STS(7)` as a linear `3`-uniform hypergraph on `Fin 7` with `7` lines. -/
def fanoLinearHypergraph : UniformHypergraph 3 (Fin 7) where
  edges := {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of the edge set of `fanoLinearHypergraph`. -/
lemma fanoLinearHypergraph_edges_def :
    fanoLinearHypergraph.edges =
      {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}} := rfl

/-- The Fano plane hypergraph has `7` hyperedges. -/
@[simp]
theorem card_edges_fanoLinearHypergraph : #fanoLinearHypergraph.edges = 7 := by
  rw [fanoLinearHypergraph_edges_def]
  decide

/-- The Fano plane hypergraph is linear (`3 * 7 = 21 = 7.choose 2` pairs saturated). -/
theorem isLinear_fanoLinearHypergraph : fanoLinearHypergraph.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rw [fanoLinearHypergraph_edges_def] at he₁ he₂
  obtain ⟨i, rfl⟩ := exists_fanoEdge_eq_of_mem he₁
  obtain ⟨j, rfl⟩ := exists_fanoEdge_eq_of_mem he₂
  exact fanoEdge_pairwise i j (fun h ↦ hne (congrArg fanoEdge h))

/-- The complete `3`-uniform tetrahedron `K_4^3 = complete 3 (Fin 4)` is not linear. -/
theorem not_isLinear_complete_three_fin_four : ¬ (complete 3 (Fin 4)).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  push Not
  exact ⟨{0, 1, 2}, mem_edges_complete.mpr (by decide),
    {0, 1, 3}, mem_edges_complete.mpr (by decide), by decide, by decide⟩

/-- No linear `3`-uniform hypergraph can embed the complete tetrahedron `complete 3 (Fin 4)`. -/
theorem not_embeds_complete_three_fin_four_of_isLinear {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) : ¬ (complete 3 (Fin 4)).Embeds H := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  exact not_isLinear_complete_three_fin_four (hf.isLinear hH)

/-- Exact base case for `linearExtremalNumber`: every linear `3`-uniform hypergraph avoids
`complete 3 (Fin 4)` and the Fano plane saturates `3 * e ≤ 7.choose 2`, so
`linearExtremalNumber (complete 3 (Fin 4)) 7 = 7`. -/
theorem linearExtremalNumber_complete_three_fin_four_seven :
    linearExtremalNumber (complete 3 (Fin 4)) 7 = 7 := by
  have hle : linearExtremalNumber (complete 3 (Fin 4)) 7 ≤ 7 := by
    have h := linearExtremalNumber_le_choose_div (complete 3 (Fin 4)) 7
    have h3 : Nat.choose 3 2 = 3 := by decide
    have h7 : Nat.choose 7 2 = 21 := by decide
    rw [h3, h7] at h
    omega
  have hge : 7 ≤ linearExtremalNumber (complete 3 (Fin 4)) 7 := by
    calc 7
        = #fanoLinearHypergraph.edges := card_edges_fanoLinearHypergraph.symm
      _ ≤ linearExtremalNumber (complete 3 (Fin 4)) 7 :=
          card_edges_le_linearExtremalNumber
            (not_embeds_complete_three_fin_four_of_isLinear isLinear_fanoLinearHypergraph)
            isLinear_fanoLinearHypergraph
  omega

end Witnesses

end TauCeti.UniformHypergraph
