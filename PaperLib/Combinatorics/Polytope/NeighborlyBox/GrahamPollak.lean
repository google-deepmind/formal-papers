module

public import PaperLib.Combinatorics.Polytope.NeighborlyBox.Conjectures
public import PaperLib.Combinatorics.SimpleGraph.BipartiteCover

/-!
# Bipartite Clique $k$-Coverings, Graham–Pollak Theorem, and Zaks' Theorem

This module develops bipartite clique $k$-coverings of simple graphs, proves the Graham–Pollak
theorem via Tverberg's linear-algebraic argument, establishes Alon's equivalence between
$k$-neighborly cuboid families and bipartite clique $k$-coverings of complete graphs, deduces Zaks'
theorem $n_{\mathrm{code}}(1, d) = n_{\mathrm{box}}(1, d) = d + 1$ together with the unconditional
$k = 1$ Pascal and Limit conjectures, and evaluates concrete witnesses including
$n_{\mathrm{box}}(2, 3) = 6$, proved under standard Lean axioms:

1. **Bipartite clique $k$-coverings** (`PaperLib.SimpleGraph.IsBipartiteKCover`,
   `PaperLib.SimpleGraph.bipartiteKCoverNumber`): indexed families of nonempty complete bipartite
   subgraphs covering every edge between $1$ and $k$ times, bridge to
   `SimpleGraph.IsBipartiteCover`, infimal covering number in `ℕ∞`, base evaluations on edgeless and
   small complete graphs, antitonicity in $k$, and monotonicity under graph embeddings and
   complete-graph inclusions.
2. **Graham–Pollak theorem** (`PaperLib.SimpleGraph.le_card_of_isBipartiteKCover_top_one`,
   `PaperLib.SimpleGraph.bipartiteKCoverNumber_top_one`,
   `PaperLib.SimpleGraph.bipartiteKCoverNumber_top_fin_one`): Tverberg's 1982 rank-nullity and
   quadratic-form proof showing $\mathrm{bp}_1(K_n) = n - 1$ for every nonempty finite vertex type
   and every $n \ge 1$.
3. **Alon's bipartite-covering characterization**
   (`PaperLib.NeighborlyBox.le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le`,
   `PaperLib.NeighborlyBox.isGreatest_bipartiteKCoverNumber_le`,
   `PaperLib.NeighborlyBox.card_le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le`): exact
   equivalence between $N \le n_{\mathrm{box}}(k, d)$ and $\mathrm{bp}_k(K_N) \le d$ for $N \ge 1$.
4. **Zaks' theorem, $k = 1$ conjectures, and witnesses**
   (`PaperLib.NeighborlyBox.neighborlyCodeNumber_one`,
   `PaperLib.NeighborlyBox.neighborlyBoxNumber_one`,
   `PaperLib.NeighborlyBox.neighborlyPascal_one`,
   `PaperLib.NeighborlyBox.tendsto_neighborlyBoxNumber_one_div`,
   `PaperLib.NeighborlyBox.neighborlyLimitConjectureAt_one`,
   `PaperLib.NeighborlyBox.bipartiteCoverWitnessFour`,
   `PaperLib.NeighborlyBox.neighborlyCodeNumber_two_three`,
   `PaperLib.NeighborlyBox.neighborlyBoxNumber_two_three`).

## Main definitions

- `PaperLib.SimpleGraph.IsBipartiteKCover`, `PaperLib.SimpleGraph.bipartiteKCoverNumber`:
  bipartite clique $k$-coverings and the infimal bipartite clique $k$-covering number
  $\mathrm{bp}_k$.
- `PaperLib.NeighborlyBox.witnessFourLeft`, `PaperLib.NeighborlyBox.witnessFourRight`: explicit
  $3$-part bipartite clique partition of $K_4$ induced by a $1$-neighborly ternary code.

## Main results

- `PaperLib.SimpleGraph.isBipartiteKCover_def`, `PaperLib.SimpleGraph.isBipartiteKCover_iff`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.isBipartiteCover`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.mono`,
  `PaperLib.SimpleGraph.Iso.isBipartiteKCover_iff`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_def`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_le_card`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_le_natCard`,
  `PaperLib.SimpleGraph.exists_isBipartiteKCover_of_bipartiteKCoverNumber_le`: structural API for
  bipartite clique $k$-coverings.
- `PaperLib.SimpleGraph.bipartiteKCoverNumber_bot`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_top_fin_zero`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_top_fin_one_pt`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_zero_of_ne_bot`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_top_zero_of_nontrivial`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_top_fin_zero_of_two_le`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_anti`,
  `PaperLib.SimpleGraph.Iso.bipartiteKCoverNumber_eq`,
  `PaperLib.SimpleGraph.Embedding.bipartiteKCoverNumber_le`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_top_fin_mono`: base cases, antitonicity, and embedding
  monotonicity.
- `PaperLib.SimpleGraph.le_card_of_isBipartiteKCover_top_one`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_top_one`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_top_fin_one`: the Graham–Pollak theorem.
- `PaperLib.NeighborlyBox.le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le`,
  `PaperLib.NeighborlyBox.isGreatest_bipartiteKCoverNumber_le`,
  `PaperLib.NeighborlyBox.card_le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le`: Alon's
  bipartite-covering characterization.
- `PaperLib.NeighborlyBox.neighborlyCodeNumber_one`,
  `PaperLib.NeighborlyBox.neighborlyBoxNumber_one`, `PaperLib.NeighborlyBox.neighborlyPascal_one`,
  `PaperLib.NeighborlyBox.tendsto_neighborlyBoxNumber_one_div`,
  `PaperLib.NeighborlyBox.neighborlyLimitConjectureAt_one`: Zaks' theorem and $k = 1$ conjectures.
- `PaperLib.NeighborlyBox.bipartiteCoverWitnessFour`,
  `PaperLib.NeighborlyBox.neighborlyBoxNumber_one_three`,
  `PaperLib.NeighborlyBox.not_isKNeighborlyCode_one_three_of_card_five`,
  `PaperLib.NeighborlyBox.not_isKNeighborlyBox_one_three_of_card_five`,
  `PaperLib.NeighborlyBox.bipartiteKCoverNumber_top_fin4_one`,
  `PaperLib.NeighborlyBox.bipartiteKCoverNumber_top_fin5_one`,
  `PaperLib.NeighborlyBox.not_isBipartiteKCover_top_fin4_fin2`,
  `PaperLib.NeighborlyBox.not_isBipartiteKCover_top_fin5_fin3`: dimension-$3$ and $K_4$/$K_5$
  witnesses.
- `PaperLib.NeighborlyBox.neighborlyCodeNumber_two_three`,
  `PaperLib.NeighborlyBox.neighborlyBoxNumber_two_three`,
  `PaperLib.NeighborlyBox.bipartiteKCoverNumber_top_fin6_two_le_three`,
  `PaperLib.NeighborlyBox.three_lt_bipartiteKCoverNumber_top_fin7_two`: exact evaluation at
  $(k, d) = (2, 3)$.

## References

- H. Tverberg, *On the decomposition of $K_n$ into complete bipartite graphs*, J. Graph Theory 6
  (1982), no. 4, 493–494. DOI: 10.1002/jgt.3190060414.
- J. Zaks, *How does a complete graph split into bipartite graphs and how are neighborly cubes
  arranged?*, Amer. Math. Monthly 92 (1985), no. 8, 568–571.
- N. Alon, *Neighborly families of boxes and bipartite coverings*, in *The Mathematics of Paul
  Erdős II*, Algorithms and Combinatorics, vol. 14, Springer, 1997, pp. 27–31.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer, New York, 2002.
  DOI: 10.1007/978-1-4613-0039-7.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, New York, 2011.
  DOI: 10.1007/978-1-4614-1939-6.
* Jarosław Grytczuk, Andrzej P. Kisielewicz, Krzysztof Przesławski, *Neighborly boxes and
  bipartite coverings; constructions and conjectures*, arXiv:2402.02199 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

/-! ### 1. Bipartite Clique $k$-Coverings and Basic Properties -/

section BipartiteKCover

/-- An indexed family `(X i, Y i)` of pairs of vertex subsets is a **bipartite clique
`k`-covering** of `G` if each `(X i, Y i)` is a nonempty complete bipartite subgraph of `G` and
every edge `{u, v}` of `G` is covered by at least `1` and at most `k` pairs. -/
def IsBipartiteKCover {V ι : Type*} (G : SimpleGraph V) (k : ℕ) (X Y : ι → Set V) : Prop :=
  (∀ i, (X i).Nonempty ∧ (Y i).Nonempty ∧ G.IsCompleteBetween (X i) (Y i)) ∧
    ∀ ⦃u v : V⦄, G.Adj u v →
      let S : Set ι := {i | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)}
      1 ≤ S.encard ∧ S.encard ≤ k

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsBipartiteKCover`. -/
theorem isBipartiteKCover_def {V ι : Type*} (G : SimpleGraph V) (k : ℕ) (X Y : ι → Set V) :
    IsBipartiteKCover G k X Y =
      ((∀ i, (X i).Nonempty ∧ (Y i).Nonempty ∧ G.IsCompleteBetween (X i) (Y i)) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          let S : Set ι := {i | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)}
          1 ≤ S.encard ∧ S.encard ≤ k) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsBipartiteKCover`. -/
@[grind =]
theorem isBipartiteKCover_iff {V ι : Type*} (G : SimpleGraph V) (k : ℕ) (X Y : ι → Set V) :
    IsBipartiteKCover G k X Y ↔
      (∀ i, (X i).Nonempty ∧ (Y i).Nonempty ∧ G.IsCompleteBetween (X i) (Y i)) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          let S : Set ι := {i | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)}
          1 ≤ S.encard ∧ S.encard ≤ k := by rfl

/-- Every part `(X i, Y i)` in a bipartite clique `k`-covering has nonempty left side. -/
theorem IsBipartiteKCover.nonempty_left {V ι : Type*} {G : SimpleGraph V} {k : ℕ}
    {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) (i : ι) : (X i).Nonempty :=
  (h.1 i).1

/-- Every part `(X i, Y i)` in a bipartite clique `k`-covering has nonempty right side. -/
theorem IsBipartiteKCover.nonempty_right {V ι : Type*} {G : SimpleGraph V} {k : ℕ}
    {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) (i : ι) : (Y i).Nonempty :=
  (h.1 i).2.1

/-- Every part `(X i, Y i)` in a bipartite clique `k`-covering is complete between `X i` and
`Y i` in `G`. -/
theorem IsBipartiteKCover.isCompleteBetween {V ι : Type*} {G : SimpleGraph V} {k : ℕ}
    {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) (i : ι) :
    G.IsCompleteBetween (X i) (Y i) :=
  (h.1 i).2.2

/-- Every part `(X i, Y i)` in a bipartite clique `k`-covering has disjoint sides. -/
theorem IsBipartiteKCover.disjoint {V ι : Type*} {G : SimpleGraph V} {k : ℕ}
    {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) (i : ι) : Disjoint (X i) (Y i) :=
  (h.isCompleteBetween i).disjoint

/-- Every bipartite clique `k`-covering of `G` is in particular a `SimpleGraph.IsBipartiteCover`
of `G`. -/
theorem IsBipartiteKCover.isBipartiteCover {V ι : Type*} {G : SimpleGraph V} {k : ℕ}
    {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) : G.IsBipartiteCover X Y := by
  rw [_root_.SimpleGraph.isBipartiteCover_iff]
  refine ⟨fun i ↦ h.disjoint i, fun u v huv ↦ ?_⟩
  have h1 : 1 ≤ ({i : ι | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)} : Set ι).encard :=
    (h.2 huv).1
  exact Set.nonempty_of_encard_ne_zero (by intro h0; rw [h0] at h1; exact absurd h1 (by decide))

/-- Monotonicity of `PaperLib.SimpleGraph.IsBipartiteKCover` in the multiplicity bound `k`. -/
theorem IsBipartiteKCover.mono {V ι : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    {X Y : ι → Set V} (hk : k₁ ≤ k₂) (h : IsBipartiteKCover G k₁ X Y) :
    IsBipartiteKCover G k₂ X Y := by
  rw [isBipartiteKCover_iff] at h ⊢
  refine ⟨h.1, fun u v huv ↦ ?_⟩
  have hcov := h.2 huv
  exact ⟨hcov.1, hcov.2.trans (Nat.cast_le.mpr hk)⟩

/-- Reindexing a bipartite clique `k`-covering along an equivalence of index types preserves
`PaperLib.SimpleGraph.IsBipartiteKCover`. -/
theorem IsBipartiteKCover.comp_equiv {V ι ι' : Type*} {G : SimpleGraph V} {k : ℕ}
    {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) (e : ι' ≃ ι) :
    IsBipartiteKCover G k (X ∘ e) (Y ∘ e) := by
  rw [isBipartiteKCover_iff] at h ⊢
  refine ⟨fun i ↦ h.1 (e i), fun u v huv ↦ ?_⟩
  have heq :
      ({i : ι' | (u ∈ (X ∘ e) i ∧ v ∈ (Y ∘ e) i) ∨ (v ∈ (X ∘ e) i ∧ u ∈ (Y ∘ e) i)} : Set ι') =
        e ⁻¹' {i : ι | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)} := rfl
  change 1 ≤ _ ∧ _ ≤ (k : ℕ∞)
  rw [heq, Set.encard_preimage_of_bijective e.bijective]
  exact h.2 huv

/-- Graph isomorphisms preserve bipartite clique `k`-coverings via forward image of parts. -/
theorem Iso.isBipartiteKCover_iff {V W ι : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (X Y : ι → Set V) :
    IsBipartiteKCover G k X Y ↔
      IsBipartiteKCover H k (fun i ↦ e '' X i) (fun i ↦ e '' Y i) := by
  rw [PaperLib.SimpleGraph.isBipartiteKCover_iff, PaperLib.SimpleGraph.isBipartiteKCover_iff]
  constructor
  · rintro ⟨hparts, hcov⟩
    refine ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩
    · refine ⟨(hparts i).1.image e, (hparts i).2.1.image e, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact e.map_rel_iff.mpr ((hparts i).2.2 ha hb)
    · have huv' : G.Adj (e.symm u) (e.symm v) := by
        simpa [e.apply_symm_apply] using e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using huv)
      have hset :
          ({i : ι | (u ∈ e '' X i ∧ v ∈ e '' Y i) ∨ (v ∈ e '' X i ∧ u ∈ e '' Y i)} : Set ι) =
            {i : ι | (e.symm u ∈ X i ∧ e.symm v ∈ Y i) ∨
              (e.symm v ∈ X i ∧ e.symm u ∈ Y i)} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro (⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ | ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩)
          · exact Or.inl ⟨by simpa using ha, by simpa using hb⟩
          · exact Or.inr ⟨by simpa using ha, by simpa using hb⟩
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · exact Or.inl ⟨⟨e.symm u, ha, e.apply_symm_apply u⟩,
              ⟨e.symm v, hb, e.apply_symm_apply v⟩⟩
          · exact Or.inr ⟨⟨e.symm v, ha, e.apply_symm_apply v⟩,
              ⟨e.symm u, hb, e.apply_symm_apply u⟩⟩
      change 1 ≤ _ ∧ _ ≤ (k : ℕ∞)
      rw [hset]
      exact hcov huv'
  · rintro ⟨hparts, hcov⟩
    refine ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩
    · refine ⟨Set.Nonempty.of_image (hparts i).1, Set.Nonempty.of_image (hparts i).2.1, ?_⟩
      intro a ha b hb
      exact e.map_rel_iff.mp ((hparts i).2.2 ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
    · have huv' : H.Adj (e u) (e v) := e.map_rel_iff.mpr huv
      have hset :
          ({i : ι | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)} : Set ι) =
            {i : ι | (e u ∈ e '' X i ∧ e v ∈ e '' Y i) ∨
              (e v ∈ e '' X i ∧ e u ∈ e '' Y i)} := by
        ext i
        simp [e.injective.mem_set_image]
      change 1 ≤ _ ∧ _ ≤ (k : ℕ∞)
      rw [hset]
      exact hcov huv'

/-- An indexed family `(X i, Y i)` is a bipartite clique `k`-covering of the edgeless graph `⊥`
iff the index type `ι` is empty. -/
@[simp]
theorem isBipartiteKCover_bot {V ι : Type*} (k : ℕ) (X Y : ι → Set V) :
    IsBipartiteKCover (⊥ : SimpleGraph V) k X Y ↔ IsEmpty ι := by
  rw [isBipartiteKCover_iff]
  constructor
  · rintro ⟨hparts, _⟩
    refine ⟨fun i ↦ ?_⟩
    obtain ⟨x, hx⟩ := (hparts i).1
    obtain ⟨y, hy⟩ := (hparts i).2.1
    exact ((hparts i).2.2 hx hy).elim
  · intro hempty
    exact ⟨fun i ↦ (IsEmpty.false i).elim, fun _ _ h ↦ h.elim⟩

/-- The **bipartite clique `k`-covering number** `bp_k(G)` in `ℕ∞`: the infimum of cardinalities
`d : ℕ` of finite bipartite clique `k`-coverings of `G` (returning `⊤` if no finite covering
exists). -/
noncomputable def bipartiteKCoverNumber {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ X Y : Fin d → Set V, IsBipartiteKCover G k X Y), (d : ℕ∞)

/-- Definitional unfolding of `PaperLib.SimpleGraph.bipartiteKCoverNumber`. -/
theorem bipartiteKCoverNumber_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    bipartiteKCoverNumber G k =
      ⨅ (d : ℕ) (_ : ∃ X Y : Fin d → Set V, IsBipartiteKCover G k X Y), (d : ℕ∞) := by rfl

/-- Any `Fin d`-indexed bipartite clique `k`-covering of `G` witnesses
`bipartiteKCoverNumber G k ≤ d`. -/
theorem bipartiteKCoverNumber_le_coe {V : Type*} {G : SimpleGraph V} {k d : ℕ}
    {X Y : Fin d → Set V} (h : IsBipartiteKCover G k X Y) :
    bipartiteKCoverNumber G k ≤ (d : ℕ∞) := by
  rw [bipartiteKCoverNumber_def]
  exact iInf₂_le d ⟨X, Y, h⟩

/-- Any finite bipartite clique `k`-covering of `G` indexed by `[Fintype ι]` witnesses
`bipartiteKCoverNumber G k ≤ Fintype.card ι`. -/
theorem bipartiteKCoverNumber_le_card {V ι : Type*} [Fintype ι] {G : SimpleGraph V} {k : ℕ}
    {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) :
    bipartiteKCoverNumber G k ≤ (Fintype.card ι : ℕ∞) :=
  bipartiteKCoverNumber_le_coe (h.comp_equiv (Fintype.equivFin ι).symm)

/-- Any finite bipartite clique `k`-covering of `G` indexed by `[Finite ι]` witnesses
`bipartiteKCoverNumber G k ≤ Nat.card ι`. -/
theorem bipartiteKCoverNumber_le_natCard {V ι : Type*} [Finite ι] {G : SimpleGraph V} {k : ℕ}
    {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) :
    bipartiteKCoverNumber G k ≤ (Nat.card ι : ℕ∞) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact bipartiteKCoverNumber_le_card h

/-- If `bipartiteKCoverNumber G k ≤ d`, then `G` admits a `Fin m`-indexed bipartite clique
`k`-covering with `m ≤ d`. -/
theorem exists_isBipartiteKCover_of_bipartiteKCoverNumber_le {V : Type*} {G : SimpleGraph V}
    {k d : ℕ} (h : bipartiteKCoverNumber G k ≤ (d : ℕ∞)) :
    ∃ m ≤ d, ∃ X Y : Fin m → Set V, IsBipartiteKCover G k X Y := by
  by_contra hnone
  push Not at hnone
  have hge : ((d + 1 : ℕ) : ℕ∞) ≤ bipartiteKCoverNumber G k := by
    rw [bipartiteKCoverNumber_def]
    refine le_iInf₂ fun m hm ↦ ?_
    have hlt : d < m := by
      by_contra hle
      exact hnone m (Nat.le_of_not_lt hle)
        hm.choose hm.choose_spec.choose hm.choose_spec.choose_spec
    exact Nat.cast_le.mpr hlt
  have hle : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := hge.trans h
  have hnat : d + 1 ≤ d := Nat.cast_le.mp hle
  omega

/-- Every edgeless graph `⊥` has bipartite clique `k`-covering number `0`. -/
@[simp]
theorem bipartiteKCoverNumber_bot {V : Type*} (k : ℕ) :
    bipartiteKCoverNumber (⊥ : SimpleGraph V) k = 0 := by
  refine le_antisymm ?_ bot_le
  have hcov : IsBipartiteKCover (⊥ : SimpleGraph V) k
      (Fin.elim0 : Fin 0 → Set V) (Fin.elim0 : Fin 0 → Set V) :=
    (isBipartiteKCover_bot k _ _).mpr inferInstance
  simpa using bipartiteKCoverNumber_le_coe hcov

/-- Any complete graph on a `Subsingleton` vertex type has bipartite clique `k`-covering number
`0`. -/
theorem bipartiteKCoverNumber_top_of_subsingleton {V : Type*} [Subsingleton V] (k : ℕ) :
    bipartiteKCoverNumber (⊤ : SimpleGraph V) k = 0 := by
  have htop : (⊤ : SimpleGraph V) = ⊥ := Subsingleton.elim _ _
  rw [htop, bipartiteKCoverNumber_bot]

/-- The empty complete graph `K₀` has bipartite clique `k`-covering number `0`. -/
@[simp]
theorem bipartiteKCoverNumber_top_fin_zero (k : ℕ) :
    bipartiteKCoverNumber (⊤ : SimpleGraph (Fin 0)) k = 0 :=
  bipartiteKCoverNumber_top_of_subsingleton k

/-- The one-vertex complete graph `K₁` has bipartite clique `k`-covering number `0`. -/
@[simp]
theorem bipartiteKCoverNumber_top_fin_one_pt (k : ℕ) :
    bipartiteKCoverNumber (⊤ : SimpleGraph (Fin 1)) k = 0 :=
  bipartiteKCoverNumber_top_of_subsingleton k

/-- Any simple graph with at least one edge has bipartite clique `0`-covering number `⊤`. -/
theorem bipartiteKCoverNumber_zero_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) :
    bipartiteKCoverNumber G 0 = ⊤ := by
  have hadj : ∃ u v : V, G.Adj u v := by
    by_contra hnone
    push Not at hnone
    apply hG
    ext u v
    simp [hnone u v]
  obtain ⟨u, v, huv⟩ := hadj
  rw [bipartiteKCoverNumber_def, eq_top_iff]
  refine le_iInf₂ fun d ⟨X, Y, hcov⟩ ↦ ?_
  have hbounds := hcov.2 huv
  have h1 := hbounds.1
  have h0 := hbounds.2
  rw [Nat.cast_zero] at h0
  have hbot : (1 : ℕ∞) ≤ 0 := h1.trans h0
  exact absurd hbot (by decide)

/-- Every complete graph on a `Nontrivial` vertex type has bipartite clique `0`-covering number
`⊤`. -/
theorem bipartiteKCoverNumber_top_zero_of_nontrivial {V : Type*} [Nontrivial V] :
    bipartiteKCoverNumber (⊤ : SimpleGraph V) 0 = ⊤ := by
  refine bipartiteKCoverNumber_zero_of_ne_bot fun hbot ↦ ?_
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hadj : (⊤ : SimpleGraph V).Adj u v := huv
  rw [hbot] at hadj
  exact hadj.elim

/-- Every complete graph `K_n` with `2 ≤ n` has bipartite clique `0`-covering number `⊤`. -/
theorem bipartiteKCoverNumber_top_fin_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    bipartiteKCoverNumber (⊤ : SimpleGraph (Fin n)) 0 = ⊤ := by
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact bipartiteKCoverNumber_top_zero_of_nontrivial

/-- Antitonicity of `PaperLib.SimpleGraph.bipartiteKCoverNumber` in `k`: if `k₁ ≤ k₂`, then
`bipartiteKCoverNumber G k₂ ≤ bipartiteKCoverNumber G k₁`. -/
theorem bipartiteKCoverNumber_anti {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    bipartiteKCoverNumber G k₂ ≤ bipartiteKCoverNumber G k₁ := by
  rw [bipartiteKCoverNumber_def]
  refine le_iInf₂ fun d ⟨X, Y, hcov⟩ ↦ ?_
  exact bipartiteKCoverNumber_le_coe (hcov.mono hk)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.bipartiteKCoverNumber`. -/
theorem Iso.bipartiteKCoverNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    bipartiteKCoverNumber G k = bipartiteKCoverNumber H k := by
  refine le_antisymm ?_ ?_
  · rw [bipartiteKCoverNumber_def]
    refine le_iInf₂ fun d ⟨X, Y, hcov⟩ ↦ ?_
    exact bipartiteKCoverNumber_le_coe ((Iso.isBipartiteKCover_iff e.symm k X Y).mp hcov)
  · rw [bipartiteKCoverNumber_def]
    refine le_iInf₂ fun d ⟨X, Y, hcov⟩ ↦ ?_
    exact bipartiteKCoverNumber_le_coe ((Iso.isBipartiteKCover_iff e k X Y).mp hcov)

/-- Induced subgraph embeddings are monotone with respect to
`PaperLib.SimpleGraph.bipartiteKCoverNumber`. -/
theorem Embedding.bipartiteKCoverNumber_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (k : ℕ) :
    bipartiteKCoverNumber G k ≤ bipartiteKCoverNumber H k := by
  classical
  rw [bipartiteKCoverNumber_def]
  refine le_iInf₂ fun d ⟨X, Y, hcov⟩ ↦ ?_
  let X' : Fin d → Set V := fun i ↦ f ⁻¹' X i
  let Y' : Fin d → Set V := fun i ↦ f ⁻¹' Y i
  let I := {i : Fin d // (X' i).Nonempty ∧ (Y' i).Nonempty}
  have hcov' : IsBipartiteKCover G k (fun i : I ↦ X' i.val) (fun i : I ↦ Y' i.val) := by
    rw [isBipartiteKCover_iff]
    refine ⟨fun i ↦ ⟨i.property.1, i.property.2, ?_⟩, fun u v huv ↦ ?_⟩
    · intro a ha b hb
      exact f.map_rel_iff.mp (hcov.isCompleteBetween i.val ha hb)
    · have huvH : H.Adj (f u) (f v) := f.map_rel_iff.mpr huv
      have hH := hcov.2 huvH
      let S' : Set I :=
        {i : I | (u ∈ X' i.val ∧ v ∈ Y' i.val) ∨ (v ∈ X' i.val ∧ u ∈ Y' i.val)}
      let S : Set (Fin d) :=
        {i : Fin d | (f u ∈ X i ∧ f v ∈ Y i) ∨ (f v ∈ X i ∧ f u ∈ Y i)}
      have hsub : S ⊆ Set.range (Subtype.val : I → Fin d) := by
        intro i hi
        rcases hi with ⟨huX, hvY⟩ | ⟨hvX, huY⟩
        · exact ⟨⟨i, ⟨u, huX⟩, ⟨v, hvY⟩⟩, rfl⟩
        · exact ⟨⟨i, ⟨v, hvX⟩, ⟨u, huY⟩⟩, rfl⟩
      have hpre : (Subtype.val : I → Fin d) ⁻¹' S = S' := by
        ext i; rfl
      have hencard : S'.encard = S.encard := by
        rw [← hpre]
        exact Set.encard_preimage_of_injective_subset_range Subtype.val_injective hsub
      change 1 ≤ S'.encard ∧ S'.encard ≤ k
      rw [hencard]
      exact hH
  have hle_I := bipartiteKCoverNumber_le_card hcov'
  have hcard_le : Fintype.card I ≤ d := by
    calc Fintype.card I ≤ Fintype.card (Fin d) := Fintype.card_subtype_le _
      _ = d := Fintype.card_fin d
  exact hle_I.trans (Nat.cast_le.mpr hcard_le)

/-- Monotonicity of `bipartiteKCoverNumber` on finite complete graphs: if `m ≤ n`, then
`bp_k(K_m) ≤ bp_k(K_n)`. -/
theorem bipartiteKCoverNumber_top_fin_mono {m n k : ℕ} (hmn : m ≤ n) :
    bipartiteKCoverNumber (⊤ : SimpleGraph (Fin m)) k ≤
      bipartiteKCoverNumber (⊤ : SimpleGraph (Fin n)) k :=
  Embedding.bipartiteKCoverNumber_le
    (_root_.SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hmn)) k

end BipartiteKCover

/-! ### 2. Graham–Pollak Theorem via Tverberg (1982) -/

section GrahamPollak

/-- **Tverberg's lower bound for Graham–Pollak**: every finite bipartite clique `1`-covering
`(X, Y)` of the complete graph `⊤ : SimpleGraph V` on a nonempty finite vertex set `V` uses at
least `Fintype.card V - 1` parts. -/
theorem le_card_of_isBipartiteKCover_top_one {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {X Y : ι → Set V} (h : IsBipartiteKCover (⊤ : SimpleGraph V) 1 X Y) :
    Fintype.card V - 1 ≤ Fintype.card ι := by
  classical
  by_contra hlt
  have hcard_lt : Fintype.card ι + 1 < Fintype.card V := by
    have hpos := Fintype.card_pos (α := V)
    omega
  let T : (V → ℝ) →ₗ[ℝ] ℝ × (ι → ℝ) :=
    { toFun := fun x ↦ (∑ u : V, x u, fun i ↦ ∑ u ∈ (X i).toFinset, x u)
      map_add' := fun x y ↦ by
        ext
        · simp [Finset.sum_add_distrib]
        · simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext
        · simp [Finset.mul_sum]
        · simp [Finset.mul_sum] }
  have hfinrank_lt : Module.finrank ℝ (ℝ × (ι → ℝ)) < Module.finrank ℝ (V → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
    omega
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have hrk := T.finrank_range_add_finrank_ker
    have hle := Submodule.finrank_le (LinearMap.range T)
    omega
  have hker_ne_bot : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hTx : T x = 0 := hxker
  have hsum_all : ∑ u : V, x u = 0 := congrArg Prod.fst hTx
  have hsum_X : ∀ i : ι, ∑ u ∈ (X i).toFinset, x u = 0 := fun i ↦
    congrFun (congrArg Prod.snd hTx) i
  let P : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2
  let D : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 = p.2
  have hsq :
      (∑ u : V, x u) ^ 2 = (∑ u : V, x u ^ 2) + ∑ p ∈ P, x p.1 * x p.2 := by
    have hsplit :
        ∑ p : V × V, x p.1 * x p.2 =
          (∑ p ∈ D, x p.1 * x p.2) + ∑ p ∈ P, x p.1 * x p.2 := by
      have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (V × V)))
        (p := fun p : V × V ↦ p.1 = p.2) (f := fun p : V × V ↦ x p.1 * x p.2)
      exact h.symm
    have hdiag : ∑ p ∈ D, x p.1 * x p.2 = ∑ u : V, x u ^ 2 := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p hp q hq hpq ↦ ?_) (fun u _ ↦ ⟨(u, u), by simp [D], rfl⟩)
        (fun p hp ↦ ?_)
      · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        exact Prod.ext hpq (hp.symm.trans (hpq.trans hq))
      · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp, sq]
    calc
      (∑ u : V, x u) ^ 2 = (∑ u : V, x u) * (∑ v : V, x v) := sq _
      _ = ∑ u : V, ∑ v : V, x u * x v := Finset.sum_mul_sum _ _ _ _
      _ = ∑ p : V × V, x p.1 * x p.2 := (Fintype.sum_prod_type fun p : V × V ↦ x p.1 * x p.2).symm
      _ = (∑ p ∈ D, x p.1 * x p.2) + ∑ p ∈ P, x p.1 * x p.2 := hsplit
      _ = (∑ u : V, x u ^ 2) + ∑ p ∈ P, x p.1 * x p.2 := by rw [hdiag]
  let A : ι → Finset (V × V) := fun i ↦ (X i).toFinset ×ˢ (Y i).toFinset
  let B : ι → Finset (V × V) := fun i ↦ (Y i).toFinset ×ˢ (X i).toFinset
  have hP_eq : P = Finset.univ.biUnion fun i : ι ↦ A i ∪ B i := by
    ext ⟨u, v⟩
    simp only [P, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_union, Finset.mem_product, Set.mem_toFinset]
    constructor
    · intro huv
      have hcov := (h.2 huv).1
      obtain ⟨i, hi⟩ := Set.nonempty_of_encard_ne_zero (by
        intro h0; rw [h0] at hcov; exact absurd hcov (by decide))
      rcases hi with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact ⟨i, Or.inl ⟨hu, hv⟩⟩
      · exact ⟨i, Or.inr ⟨hu, hv⟩⟩
    · rintro ⟨i, ⟨huX, hvY⟩ | ⟨huY, hvX⟩⟩
      · exact (h.isCompleteBetween i huX hvY).ne
      · exact (h.isCompleteBetween i hvX huY).ne.symm
  have hP_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun i ↦ A i ∪ B i) := by
    intro i _ j _ hij
    change Disjoint (A i ∪ B i) (A j ∪ B j)
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hpi hpj
    simp only [A, B, Finset.mem_union, Finset.mem_product, Set.mem_toFinset] at hpi hpj
    have huv : (⊤ : SimpleGraph V).Adj u v := by
      rcases hpi with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · exact h.isCompleteBetween i huX hvY
      · exact (h.isCompleteBetween i hvX huY).symm
    have hle1 := (h.2 huv).2
    rw [Nat.cast_one, Set.encard_le_one_iff] at hle1
    have hpi' : i ∈ {k : ι | (u ∈ X k ∧ v ∈ Y k) ∨ (v ∈ X k ∧ u ∈ Y k)} := by
      rcases hpi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
    have hpj' : j ∈ {k : ι | (u ∈ X k ∧ v ∈ Y k) ∨ (v ∈ X k ∧ u ∈ Y k)} := by
      rcases hpj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
    exact hij (hle1 i j hpi' hpj')
  have hAB_disj : ∀ i : ι, Disjoint (A i) (B i) := by
    intro i
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hA hB
    simp only [A, B, Finset.mem_product, Set.mem_toFinset] at hA hB
    exact Set.disjoint_left.mp (h.disjoint i) hA.1 hB.1
  have hcross_zero : ∑ p ∈ P, x p.1 * x p.2 = 0 := by
    rw [hP_eq, Finset.sum_biUnion hP_disj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_union (hAB_disj i)]
    have hA_sum : ∑ p ∈ A i, x p.1 * x p.2 = 0 := by
      rw [Finset.sum_product, ← Finset.sum_mul_sum, hsum_X i, zero_mul]
    have hB_sum : ∑ p ∈ B i, x p.1 * x p.2 = 0 := by
      rw [Finset.sum_product, ← Finset.sum_mul_sum, hsum_X i, mul_zero]
    rw [hA_sum, hB_sum, add_zero]
  have hsq_zero : ∑ u : V, x u ^ 2 = 0 := by
    have h0 : (∑ u : V, x u) ^ 2 = 0 := by rw [hsum_all]; norm_num
    linarith [hsq, hcross_zero, h0]
  have hx_zero : ∀ u ∈ (Finset.univ : Finset V), x u ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sq_nonneg (x u)).mp hsq_zero
  apply hxne
  ext u
  exact sq_eq_zero_iff.mp (hx_zero u (Finset.mem_univ u))

/-- Explicit star bipartite clique `1`-covering of `⊤ : SimpleGraph (Fin n)` using `n - 1`
stars `({i}, {j | i < j})`. -/
private lemma exists_isBipartiteKCover_top_fin_one (n : ℕ) :
    ∃ X Y : Fin (n - 1) → Set (Fin n), IsBipartiteKCover (⊤ : SimpleGraph (Fin n)) 1 X Y := by
  let X : Fin (n - 1) → Set (Fin n) := fun i ↦ {⟨i.val, by omega⟩}
  let Y : Fin (n - 1) → Set (Fin n) := fun i ↦ {j : Fin n | i.val < j.val}
  refine ⟨X, Y, ?_⟩
  rw [isBipartiteKCover_iff]
  refine ⟨fun i ↦ ⟨⟨⟨i.val, by omega⟩, rfl⟩, ⟨⟨i.val + 1, by omega⟩, by simp [Y]⟩, ?_⟩, ?_⟩
  · intro u hu v hv huv
    simp only [X, Set.mem_singleton_iff] at hu
    simp only [Y, Set.mem_ofPred_eq] at hv
    subst hu
    rw [← huv] at hv
    exact Nat.lt_irrefl _ hv
  · intro u v huv
    have huv_ne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    let m : ℕ := min u.val v.val
    have hm_lt : m < n - 1 := by omega
    let i₀ : Fin (n - 1) := ⟨m, hm_lt⟩
    have hS :
        ({i : Fin (n - 1) | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)} : Set (Fin (n - 1))) =
          {i₀} := by
      ext i
      simp only [X, Y, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
        · apply Fin.ext
          have hu' : u.val = i.val := congrArg Fin.val hu
          change i.val = min u.val v.val
          omega
        · apply Fin.ext
          have hv' : v.val = i.val := congrArg Fin.val hv
          change i.val = min u.val v.val
          omega
      · intro hi
        subst hi
        rcases lt_or_gt_of_ne huv_ne with hlt | hgt
        · left
          refine ⟨Fin.ext (by simp [i₀, m, min_eq_left hlt.le]), ?_⟩
          simp [i₀, m, min_eq_left hlt.le, hlt]
        · right
          refine ⟨Fin.ext (by simp [i₀, m, min_eq_right hgt.le]), ?_⟩
          simp [i₀, m, min_eq_right hgt.le, hgt]
    change 1 ≤ _ ∧ _ ≤ (1 : ℕ∞)
    rw [hS, Set.encard_singleton]
    exact ⟨le_rfl, le_rfl⟩

/-- **Graham–Pollak theorem**: for every nonempty finite vertex type `V`, the bipartite clique
`1`-covering number of the complete graph `⊤ : SimpleGraph V` equals `Fintype.card V - 1`. -/
theorem bipartiteKCoverNumber_top_one {V : Type*} [Fintype V] [Nonempty V] :
    bipartiteKCoverNumber (⊤ : SimpleGraph V) 1 = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, Y, hcov⟩ := exists_isBipartiteKCover_top_fin_one (Fintype.card V)
    have hle := bipartiteKCoverNumber_le_coe hcov
    have heq :=
      Iso.bipartiteKCoverNumber_eq (_root_.SimpleGraph.Iso.completeGraph (Fintype.equivFin V)) 1
    simpa [heq] using hle
  · rw [bipartiteKCoverNumber_def]
    refine le_iInf₂ fun d ⟨X, Y, hcov⟩ ↦ ?_
    exact Nat.cast_le.mpr (by simpa using le_card_of_isBipartiteKCover_top_one hcov)

/-- **Graham–Pollak theorem on `Fin n`**: for every `n ≥ 1`, the bipartite clique `1`-covering
number of `⊤ : SimpleGraph (Fin n)` equals `n - 1`. -/
theorem bipartiteKCoverNumber_top_fin_one {n : ℕ} (hn : 1 ≤ n) :
    bipartiteKCoverNumber (⊤ : SimpleGraph (Fin n)) 1 = ((n - 1 : ℕ) : ℕ∞) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using bipartiteKCoverNumber_top_one (V := Fin n)

end GrahamPollak

end PaperLib.SimpleGraph

namespace PaperLib.NeighborlyBox

open PaperLib.SimpleGraph

/-! ### 3. Alon's Bipartite-Covering Characterization -/

section AlonCharacterization

/-- **Alon's bipartite-covering characterization**: for all `k, d : ℕ` and `N ≥ 1`,
`N ≤ neighborlyBoxNumber k d` holds iff the complete graph `K_N` admits a bipartite clique
`k`-covering of size at most `d`. -/
theorem le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le {k d N : ℕ} (hN : 1 ≤ N) :
    N ≤ neighborlyBoxNumber k d ↔
      bipartiteKCoverNumber (⊤ : SimpleGraph (Fin N)) k ≤ (d : ℕ∞) := by
  classical
  rcases eq_or_lt_of_le hN with rfl | _
  · simp [one_le_neighborlyBoxNumber]
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  constructor
  · intro hle
    obtain ⟨U, hU, hcard⟩ := le_neighborlyCodeNumber_iff.mp hle
    let e : U ≃ Fin N := U.equivFinOfCardEq hcard
    let X₀ : Fin d → Set (Fin N) := fun i ↦ {j : Fin N | (e.symm j).val i = .zero}
    let Y₀ : Fin d → Set (Fin N) := fun i ↦ {j : Fin N | (e.symm j).val i = .one}
    let I := {i : Fin d // (X₀ i).Nonempty ∧ (Y₀ i).Nonempty}
    have hcov : IsBipartiteKCover (⊤ : SimpleGraph (Fin N)) k
        (fun i : I ↦ X₀ i.val) (fun i : I ↦ Y₀ i.val) := by
      rw [isBipartiteKCover_iff]
      refine ⟨fun i ↦ ⟨i.property.1, i.property.2, ?_⟩, fun a b hab ↦ ?_⟩
      · intro a ha b hb heq
        simp only [X₀, Set.mem_ofPred_eq] at ha
        simp only [Y₀, Set.mem_ofPred_eq] at hb
        rw [heq, hb] at ha
        cases ha
      · have hne_uv : (e.symm a).val ≠ (e.symm b).val := fun heq ↦
          hab (e.symm.injective (Subtype.ext heq))
        have hdist := (isKNeighborlyCode_iff.mp hU) (e.symm a).property (e.symm b).property hne_uv
        let u := (e.symm a).val
        let v := (e.symm b).val
        let F : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦
          (u i = .zero ∧ v i = .one) ∨ (u i = .one ∧ v i = .zero)
        let S : Set I := {i : I | (a ∈ X₀ i.val ∧ b ∈ Y₀ i.val) ∨ (b ∈ X₀ i.val ∧ a ∈ Y₀ i.val)}
        have hsub : (F : Set (Fin d)) ⊆ Set.range (Subtype.val : I → Fin d) := by
          intro i hi
          simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rcases hi with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
          · exact ⟨⟨i, ⟨a, hu0⟩, ⟨b, hv1⟩⟩, rfl⟩
          · exact ⟨⟨i, ⟨b, hv0⟩, ⟨a, hu1⟩⟩, rfl⟩
        have hpre : (Subtype.val : I → Fin d) ⁻¹' (F : Set (Fin d)) = S := by
          ext i
          simp only [F, S, X₀, Y₀, u, v, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
        have hencard : S.encard = (ternaryDist u v : ℕ∞) := by
          rw [← hpre, Set.encard_preimage_of_injective_subset_range Subtype.val_injective hsub,
            Set.encard_coe_eq_coe_finsetCard, ternaryDist_eq_card_opposite]
        change 1 ≤ S.encard ∧ S.encard ≤ k
        rw [hencard]
        exact ⟨Nat.cast_le.mpr hdist.1, Nat.cast_le.mpr hdist.2⟩
    have hle_I := bipartiteKCoverNumber_le_card hcov
    have hcard_le : Fintype.card I ≤ d := by
      calc Fintype.card I ≤ Fintype.card (Fin d) := Fintype.card_subtype_le _
        _ = d := Fintype.card_fin d
    exact hle_I.trans (Nat.cast_le.mpr hcard_le)
  · intro hbp
    obtain ⟨m, hm, X, Y, hcov⟩ :=
      exists_isBipartiteKCover_of_bipartiteKCoverNumber_le hbp
    let encode : Fin N → TernaryWord m := fun u i ↦
      if u ∈ X i then .zero else if u ∈ Y i then .one else .joker
    have hdist_bounds : ∀ u v : Fin N, u ≠ v →
        1 ≤ ternaryDist (encode u) (encode v) ∧ ternaryDist (encode u) (encode v) ≤ k := by
      intro u v huv
      have hcov_uv := hcov.2 huv
      let S : Set (Fin m) := {i : Fin m | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)}
      have hS_eq : S = (Finset.univ.filter fun i : Fin m ↦
          (encode u i = .zero ∧ encode v i = .one) ∨
            (encode u i = .one ∧ encode v i = .zero) : Set (Fin m)) := by
        ext i
        have hdisj := Set.disjoint_left.mp (hcov.disjoint i)
        simp only [S, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, encode]
        by_cases huX : u ∈ X i <;> by_cases hvX : v ∈ X i <;>
          by_cases huY : u ∈ Y i <;> by_cases hvY : v ∈ Y i <;>
          simp_all
      have hencard : S.encard = (ternaryDist (encode u) (encode v) : ℕ∞) := by
        rw [hS_eq, Set.encard_coe_eq_coe_finsetCard, ternaryDist_eq_card_opposite]
      change 1 ≤ S.encard ∧ S.encard ≤ k at hcov_uv
      rw [hencard] at hcov_uv
      exact ⟨Nat.cast_le.mp hcov_uv.1, Nat.cast_le.mp hcov_uv.2⟩
    have hinj : Function.Injective encode := by
      intro u v huv
      by_contra hne
      have h1 := (hdist_bounds u v hne).1
      rw [huv, ternaryDist_self] at h1
      omega
    let U : Finset (TernaryWord m) := Finset.univ.image encode
    have hU : IsKNeighborlyCode k U := by
      rw [isKNeighborlyCode_iff]
      intro a ha b hb hab
      rw [Finset.mem_image] at ha hb
      obtain ⟨u, _, rfl⟩ := ha
      obtain ⟨v, _, rfl⟩ := hb
      exact hdist_bounds u v fun h ↦ hab (congrArg encode h)
    have hcard : #U = N := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hm_le : N ≤ neighborlyCodeNumber k m := le_neighborlyCodeNumber_iff.mpr ⟨U, hU, hcard⟩
    exact hm_le.trans (neighborlyCodeNumber_mono_right hm)

/-- Extremal characterization: `neighborlyBoxNumber k d` is the greatest positive integer `N ≥ 1`
such that `K_N` admits a bipartite clique `k`-covering of size at most `d`. -/
theorem isGreatest_bipartiteKCoverNumber_le (k d : ℕ) :
    IsGreatest
      {N : ℕ | 1 ≤ N ∧ bipartiteKCoverNumber (⊤ : SimpleGraph (Fin N)) k ≤ (d : ℕ∞)}
      (neighborlyBoxNumber k d) := by
  have h1 : 1 ≤ neighborlyBoxNumber k d := one_le_neighborlyBoxNumber k d
  refine ⟨⟨h1, (le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le h1).mp le_rfl⟩, ?_⟩
  rintro N ⟨hN1, hNbp⟩
  exact (le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le hN1).mpr hNbp

/-- Arbitrary finite vertex type version of Alon's bipartite-covering characterization: for any
nonempty `[Fintype V]`, `Fintype.card V ≤ neighborlyBoxNumber k d` holds iff
`bipartiteKCoverNumber (⊤ : SimpleGraph V) k ≤ d`. -/
theorem card_le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le {V : Type*}
    [Fintype V] [Nonempty V] {k d : ℕ} :
    Fintype.card V ≤ neighborlyBoxNumber k d ↔
      bipartiteKCoverNumber (⊤ : SimpleGraph V) k ≤ (d : ℕ∞) := by
  have heq : bipartiteKCoverNumber (⊤ : SimpleGraph V) k =
      bipartiteKCoverNumber (⊤ : SimpleGraph (Fin (Fintype.card V))) k :=
    PaperLib.SimpleGraph.Iso.bipartiteKCoverNumber_eq
      (_root_.SimpleGraph.Iso.completeGraph (Fintype.equivFin V)) k
  rw [heq]
  exact le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le Fintype.card_pos

end AlonCharacterization

/-! ### 4. Zaks' Theorem, $k = 1$ Conjectures, and Concrete Witnesses -/

section ZaksAndWitnesses

/-- **Zaks' theorem (box form)**: `neighborlyBoxNumber 1 d = d + 1` for every `d : ℕ`. -/
theorem neighborlyBoxNumber_one (d : ℕ) : neighborlyBoxNumber 1 d = d + 1 := by
  refine le_antisymm ?_ ?_
  · set N := neighborlyBoxNumber 1 d
    have hN : 1 ≤ N := one_le_neighborlyBoxNumber 1 d
    have hbp : bipartiteKCoverNumber (⊤ : SimpleGraph (Fin N)) 1 ≤ (d : ℕ∞) :=
      (le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le hN).mp le_rfl
    rw [bipartiteKCoverNumber_top_fin_one hN] at hbp
    have hnat : N - 1 ≤ d := Nat.cast_le.mp hbp
    omega
  · simpa using pow_le_neighborlyBoxNumber (k := 1) (d := d) le_rfl

/-- **Zaks' theorem (code form)**: `neighborlyCodeNumber 1 d = d + 1` for every `d : ℕ`. -/
theorem neighborlyCodeNumber_one (d : ℕ) : neighborlyCodeNumber 1 d = d + 1 := by
  rw [← neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact neighborlyBoxNumber_one d

/-- Unconditional $k = 1$ case of the Pascal recurrence (`1 ≤ d`), holding with equality. -/
theorem neighborlyPascal_one {d : ℕ} (hd : 1 ≤ d) :
    neighborlyBoxNumber 1 d =
      neighborlyBoxNumber 0 (d - 1) + neighborlyBoxNumber 1 (d - 1) := by
  rw [neighborlyBoxNumber_one d, neighborlyBoxNumber_zero (d - 1), neighborlyBoxNumber_one (d - 1)]
  omega

/-- Convergence `n(1, d) / d → 1` as `d → ∞`. -/
theorem tendsto_neighborlyBoxNumber_one_div :
    Filter.Tendsto (fun d : ℕ ↦ (neighborlyBoxNumber 1 d : ℝ) / (d : ℝ))
      Filter.atTop (nhds 1) := by
  have hev : ∀ᶠ d : ℕ in Filter.atTop,
      (neighborlyBoxNumber 1 d : ℝ) / (d : ℝ) = 1 + ((d : ℝ))⁻¹ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [neighborlyBoxNumber_one d]
    push_cast
    field_simp
  have htend : Filter.Tendsto (fun d : ℕ ↦ (1 : ℝ) + ((d : ℝ))⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  exact htend.congr' (hev.mono fun _ h ↦ h.symm)

/-- Unconditional proof of the Limit Conjecture at `k = 1`. -/
theorem neighborlyLimitConjectureAt_one : NeighborlyLimitConjectureAt 1 := by
  rw [neighborlyLimitConjectureAt_def]
  exact ⟨1, by simpa only [pow_one] using tendsto_neighborlyBoxNumber_one_div⟩

/-- Exact box number in `(k, d) = (1, 3)`: `neighborlyBoxNumber 1 3 = 4`. -/
theorem neighborlyBoxNumber_one_three : neighborlyBoxNumber 1 3 = 4 :=
  neighborlyBoxNumber_one 3

/-- Negative cardinality witness: no `5`-element ternary code in `TernaryWord 3` is
`1`-neighborly. -/
theorem not_isKNeighborlyCode_one_three_of_card_five {U : Finset (TernaryWord 3)}
    (hcard : #U = 5) : ¬ IsKNeighborlyCode 1 U := by
  intro hU
  have hle : #U ≤ neighborlyCodeNumber 1 3 := hU.card_le_neighborlyCodeNumber
  rw [neighborlyCodeNumber_one 3, hcard] at hle
  omega

/-- Negative cardinality witness: no `5`-element family of cuboids in `ℝ³` is `1`-neighborly. -/
theorem not_isKNeighborlyBox_one_three_of_card_five {ℬ : Finset (ClosedCuboid 3)}
    (hcard : #ℬ = 5) : ¬ IsKNeighborlyBox 1 ℬ := by
  intro hℬ
  have hle : #ℬ ≤ neighborlyBoxNumber 1 3 := hℬ.card_le_neighborlyBoxNumber
  rw [neighborlyBoxNumber_one_three, hcard] at hle
  omega

/-- Left side `X i` of the bipartite clique partition of `K₄` induced by coordinate `i` of
`witnessCodeFour` (`*0*, 011, 010, 11*`). -/
def witnessFourLeft (i : Fin 3) : Set (Fin 4) :=
  {j : Fin 4 | witnessWordFour j i = .zero}

/-- Right side `Y i` of the bipartite clique partition of `K₄` induced by coordinate `i` of
`witnessCodeFour` (`*0*, 011, 010, 11*`). -/
def witnessFourRight (i : Fin 3) : Set (Fin 4) :=
  {j : Fin 4 | witnessWordFour j i = .one}

private lemma mem_witnessFourLeft_iff (j : Fin 4) (i : Fin 3) :
    j ∈ witnessFourLeft i ↔ witnessWordFour j i = .zero := by rfl

private lemma mem_witnessFourRight_iff (j : Fin 4) (i : Fin 3) :
    j ∈ witnessFourRight i ↔ witnessWordFour j i = .one := by rfl

/-- Explicit bipartite clique partition of `⊤ : SimpleGraph (Fin 4)` of size `3` induced by
`witnessCodeFour`. -/
theorem bipartiteCoverWitnessFour :
    IsBipartiteKCover (⊤ : SimpleGraph (Fin 4)) 1 witnessFourLeft witnessFourRight := by
  have hS : ∀ u v : Fin 4, u ≠ v →
      ∃ i₀ : Fin 3,
        ({i : Fin 3 | (u ∈ witnessFourLeft i ∧ v ∈ witnessFourRight i) ∨
          (v ∈ witnessFourLeft i ∧ u ∈ witnessFourRight i)} : Set (Fin 3)) = {i₀} := by
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | exact False.elim (huv rfl)
      | exact ⟨0, Set.ext fun i ↦ by
          revert i
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
            mem_witnessFourLeft_iff, mem_witnessFourRight_iff]
          decide⟩
      | exact ⟨1, Set.ext fun i ↦ by
          revert i
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
            mem_witnessFourLeft_iff, mem_witnessFourRight_iff]
          decide⟩
      | exact ⟨2, Set.ext fun i ↦ by
          revert i
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
            mem_witnessFourLeft_iff, mem_witnessFourRight_iff]
          decide⟩
  rw [isBipartiteKCover_iff]
  refine ⟨fun i ↦ ⟨?_, ?_, ?_⟩, fun u v huv ↦ ?_⟩
  · fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · fin_cases i
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
  · intro u hu v hv heq
    subst heq
    have h01 : TernarySymbol.zero = TernarySymbol.one := hu.symm.trans hv
    cases h01
  · obtain ⟨i₀, hi₀⟩ := hS u v huv
    change 1 ≤ _ ∧ _ ≤ (1 : ℕ∞)
    rw [hi₀, Set.encard_singleton]
    exact ⟨le_rfl, le_rfl⟩

/-- Graham–Pollak witness on `K₄`: `bp₁(K₄) = 3`. -/
theorem bipartiteKCoverNumber_top_fin4_one :
    bipartiteKCoverNumber (⊤ : SimpleGraph (Fin 4)) 1 = 3 := by
  simpa using bipartiteKCoverNumber_top_fin_one (n := 4) (by omega)

/-- Graham–Pollak witness on `K₅`: `bp₁(K₅) = 4`. -/
theorem bipartiteKCoverNumber_top_fin5_one :
    bipartiteKCoverNumber (⊤ : SimpleGraph (Fin 5)) 1 = 4 := by
  simpa using bipartiteKCoverNumber_top_fin_one (n := 5) (by omega)

/-- Negative witness on `K₄`: no `2`-part bipartite clique partition covers `K₄`. -/
theorem not_isBipartiteKCover_top_fin4_fin2 (X Y : Fin 2 → Set (Fin 4)) :
    ¬ IsBipartiteKCover (⊤ : SimpleGraph (Fin 4)) 1 X Y := by
  intro hcov
  have hle := le_card_of_isBipartiteKCover_top_one hcov
  simp at hle

/-- Negative witness on `K₅`: no `3`-part bipartite clique partition covers `K₅`. -/
theorem not_isBipartiteKCover_top_fin5_fin3 (X Y : Fin 3 → Set (Fin 5)) :
    ¬ IsBipartiteKCover (⊤ : SimpleGraph (Fin 5)) 1 X Y := by
  intro hcov
  have hle := le_card_of_isBipartiteKCover_top_one hcov
  simp at hle

private def witnessTwoThree : Fin 6 → TernaryWord 3
  | 0 => ![.zero, .zero, .joker]
  | 1 => ![.zero, .one, .zero]
  | 2 => ![.zero, .one, .one]
  | 3 => ![.one, .zero, .joker]
  | 4 => ![.one, .one, .zero]
  | 5 => ![.one, .one, .one]

private lemma witnessTwoThree_injective : Function.Injective witnessTwoThree := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> solve
    | rfl
    | (have h0 := congrFun hij 0; simp [witnessTwoThree] at h0)
    | (have h1 := congrFun hij 1; simp [witnessTwoThree] at h1)
    | (have h2 := congrFun hij 2; simp [witnessTwoThree] at h2)

private noncomputable def matchSetFin3 (u : TernaryWord 3) : Finset (Fin 3 → Bool) :=
  let _ := Classical.decEq (Fin 3 → Bool)
  Fintype.piFinset fun i ↦
    if u i = .zero then {false} else if u i = .one then {true} else {false, true}

private def jokerCountFin3 (u : TernaryWord 3) : ℕ :=
  #{i : Fin 3 | u i = .joker}

private lemma card_matchSetFin3 (u : TernaryWord 3) :
    #(matchSetFin3 u) = 2 ^ jokerCountFin3 u := by
  classical
  have hprod : #(matchSetFin3 u) = ∏ i : Fin 3, if u i = .joker then 2 else 1 := by
    change #(Fintype.piFinset _) = _
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases u i <;> decide
  rw [hprod, jokerCountFin3]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun i : Fin 3 ↦ u i = .joker)]
  have h1 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ u i = .joker),
          (if u i = .joker then (2 : ℕ) else 1) = 2 ^ #{i : Fin 3 | u i = .joker} := by
    trans (∏ _i ∈ Finset.univ.filter (fun i : Fin 3 ↦ u i = .joker), 2)
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
    · rw [Finset.prod_const]
  have h2 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ ¬ (u i = .joker)),
          (if u i = .joker then (2 : ℕ) else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2, mul_one]

private lemma sum_two_pow_jokerCountFin3_le {U : Finset (TernaryWord 3)}
    (hU : IsKNeighborlyCode 2 U) :
    ∑ u ∈ U, 2 ^ jokerCountFin3 u ≤ 8 := by
  classical
  have hdisj : (U : Set (TernaryWord 3)).PairwiseDisjoint matchSetFin3 := by
    intro u hu v hv huv
    change Disjoint (matchSetFin3 u) (matchSetFin3 v)
    rw [Finset.disjoint_left]
    intro w hwu hwv
    have hdist := ((isKNeighborlyCode_iff.mp hU) hu hv huv).1
    rw [ternaryDist_eq_card_opposite, Nat.one_le_iff_ne_zero, Finset.card_ne_zero] at hdist
    obtain ⟨i, hi⟩ := hdist
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    change w ∈ Fintype.piFinset _ at hwu hwv
    rw [Fintype.mem_piFinset] at hwu hwv
    have hwu_i := hwu i
    have hwv_i := hwv i
    rcases hi with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
    · have hwf : w i = false := by simpa [hu0] using hwu_i
      have hwt : w i = true := by simpa [hv1] using hwv_i
      exact Bool.false_ne_true (hwf.symm.trans hwt)
    · have hwt : w i = true := by simpa [hu1] using hwu_i
      have hwf : w i = false := by simpa [hv0] using hwv_i
      exact Bool.false_ne_true (hwf.symm.trans hwt)
  calc ∑ u ∈ U, 2 ^ jokerCountFin3 u = ∑ u ∈ U, #(matchSetFin3 u) := by
        refine Finset.sum_congr rfl fun u _ ↦ (card_matchSetFin3 u).symm
    _ = #(U.biUnion matchSetFin3) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(Finset.univ : Finset (Fin 3 → Bool)) := Finset.card_le_univ _
    _ = 8 := by decide

private lemma card_noJoker_two_three_le_four {U : Finset (TernaryWord 3)}
    (hU : IsKNeighborlyCode 2 U) :
    #(U.filter fun u ↦ jokerCountFin3 u = 0) ≤ 4 := by
  classical
  let B : Finset (TernaryWord 3) := U.filter fun u ↦ jokerCountFin3 u = 0
  let toBool : TernaryWord 3 → (Fin 3 → Bool) := fun u i ↦ decide (u i = .one)
  let canon : (Fin 3 → Bool) → (Fin 3 → Bool) := fun b i ↦ if b 0 then !b i else b i
  let halfCube : Finset (Fin 3 → Bool) := Finset.univ.filter fun b : Fin 3 → Bool ↦ b 0 = false
  have hhalf_card : #halfCube = 4 := by decide
  have hB_nojoker : ∀ u ∈ B, ∀ i : Fin 3, u i ≠ .joker := by
    intro u hu i
    have h0 : jokerCountFin3 u = 0 := (Finset.mem_filter.mp hu).2
    have hempty : (Finset.univ.filter fun j : Fin 3 ↦ u j = .joker) = ∅ :=
      Finset.card_eq_zero.mp h0
    intro hj
    have hmem : i ∈ Finset.univ.filter fun j : Fin 3 ↦ u j = .joker :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  have hB_maps : ∀ u ∈ B, canon (toBool u) ∈ halfCube := by
    intro u _
    simp only [halfCube, Finset.mem_filter, Finset.mem_univ, true_and, canon]
    cases toBool u 0 <;> rfl
  have hB_inj : Set.InjOn (fun u ↦ canon (toBool u)) (B : Set (TernaryWord 3)) := by
    intro u hu v hv heq
    have hno_u := hB_nojoker u hu
    have hno_v := hB_nojoker v hv
    by_cases h0 : toBool u 0 = toBool v 0
    · have hbool : toBool u = toBool v := by
        ext i
        have hi := congrFun heq i
        simp only [canon] at hi
        cases hbu : toBool u 0 <;> cases hbv : toBool v 0
        · simp_all
        · rw [hbu, hbv] at h0; exact (Bool.false_ne_true h0).elim
        · rw [hbu, hbv] at h0; exact (Bool.false_ne_true h0.symm).elim
        · simp_all
      ext i
      have hbi := congrFun hbool i
      have hnu := hno_u i
      have hnv := hno_v i
      cases hui : u i <;> cases hvi : v i <;> simp_all [toBool]
    · exfalso
      have hanti : ∀ i : Fin 3, toBool u i ≠ toBool v i := by
        intro i
        have hi := congrFun heq i
        simp only [canon] at hi
        cases hbu : toBool u 0 <;> cases hbv : toBool v 0
        · exact (h0 (hbu.trans hbv.symm)).elim
        · simp only [hbu, hbv, Bool.false_eq_true, ↓reduceIte] at hi
          cases hbi : toBool v i <;> simp_all
        · simp only [hbu, hbv, Bool.false_eq_true, ↓reduceIte] at hi
          cases hbi : toBool u i <;> simp_all
        · exact (h0 (hbu.trans hbv.symm)).elim
      have hne_uv : u ≠ v := fun huv ↦ h0 (by rw [huv])
      have hdist_le : ternaryDist u v ≤ 2 :=
        ((isKNeighborlyCode_iff.mp hU) (Finset.mem_filter.mp hu).1
          (Finset.mem_filter.mp hv).1 hne_uv).2
      have hdist_eq3 : ternaryDist u v = 3 := by
        rw [ternaryDist_eq_card_filter]
        have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
            u i ≠ v i ∧ u i ≠ .joker ∧ v i ≠ .joker) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hai := hanti i
          have hnu := hno_u i
          have hnv := hno_v i
          cases hui : u i <;> cases hvi : v i <;> simp_all [toBool]
        change #(Finset.univ.filter _) = 3
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
      omega
  calc #B = #(B.image fun u ↦ canon (toBool u)) := (Finset.card_image_of_injOn hB_inj).symm
    _ ≤ #halfCube := Finset.card_le_card (Finset.image_subset_iff.mpr hB_maps)
    _ = 4 := hhalf_card

/-- Exact evaluation `neighborlyCodeNumber 2 3 = 6`. -/
theorem neighborlyCodeNumber_two_three : neighborlyCodeNumber 2 3 = 6 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hcard⟩ := exists_isKNeighborlyCode_card_eq 2 3
    rw [← hcard]
    by_cases hle1 : #U ≤ 1
    · omega
    have hge2 : 2 ≤ #U := by omega
    have hsum_le : ∑ u ∈ U, 2 ^ jokerCountFin3 u ≤ 8 := sum_two_pow_jokerCountFin3_le hU
    have hno3 : ∀ u ∈ U, jokerCountFin3 u ≠ 3 := by
      intro u hu hj3
      have hj_all : ∀ i : Fin 3, u i = .joker := by
        have hsub : Finset.univ.filter (fun i : Fin 3 ↦ u i = .joker) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [jokerCountFin3] using hj3)
        intro i
        have hi : i ∈ Finset.univ.filter (fun i : Fin 3 ↦ u i = .joker) := by
          rw [hsub]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne hge2 u
      have hdist := ((isKNeighborlyCode_iff.mp hU) hv hu hvu).1
      rw [ternaryDist_eq_card_filter] at hdist
      have h0 : (Finset.univ.filter fun i : Fin 3 ↦
          v i ≠ u i ∧ v i ≠ .joker ∧ u i ≠ .joker) = ∅ := by
        ext i; simp [hj_all i]
      rw [h0, Finset.card_empty] at hdist
      omega
    by_cases h2 : ∃ u ∈ U, jokerCountFin3 u = 2
    · obtain ⟨u₀, hu₀, hj2⟩ := h2
      have hpow : 2 ^ jokerCountFin3 u₀ = 4 := by rw [hj2]; norm_num
      have hsplit : ∑ u ∈ U, 2 ^ jokerCountFin3 u =
          2 ^ jokerCountFin3 u₀ + ∑ v ∈ U.erase u₀, 2 ^ jokerCountFin3 v :=
        (Finset.add_sum_erase U (fun u ↦ 2 ^ jokerCountFin3 u) hu₀).symm
      have hcard_erase : #(U.erase u₀) ≤ ∑ v ∈ U.erase u₀, 2 ^ jokerCountFin3 v := by
        calc #(U.erase u₀) = ∑ _v ∈ U.erase u₀, 1 := by simp
          _ ≤ ∑ v ∈ U.erase u₀, 2 ^ jokerCountFin3 v :=
            Finset.sum_le_sum fun v _ ↦ Nat.one_le_two_pow
      have hU_eq : #U = #(U.erase u₀) + 1 := (Finset.card_erase_add_one hu₀).symm
      omega
    · push Not at h2
      have hj_le1 : ∀ u ∈ U, jokerCountFin3 u ≤ 1 := by
        intro u hu
        have hle3 : jokerCountFin3 u ≤ 3 :=
          (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 3)
        have hne3 := hno3 u hu
        have hne2 := h2 u hu
        omega
      let B : Finset (TernaryWord 3) := U.filter fun u ↦ jokerCountFin3 u = 0
      let J : Finset (TernaryWord 3) := U.filter fun u ↦ jokerCountFin3 u = 1
      have hdisj_BJ : Disjoint B J := by
        rw [Finset.disjoint_left]
        intro u huB huJ
        have h0 := (Finset.mem_filter.mp huB).2
        have h1 := (Finset.mem_filter.mp huJ).2
        omega
      have hunion : B ∪ J = U := by
        ext u
        simp only [B, J, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        · intro hu
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hj_le1 u hu) with h0 | h1
          · exact Or.inl ⟨hu, h0⟩
          · exact Or.inr ⟨hu, h1⟩
      have hpart : #B + #J = #U := by rw [← hunion, Finset.card_union_of_disjoint hdisj_BJ]
      have hB2J : #B + 2 * #J ≤ 8 := by
        have hsplit : ∑ u ∈ U, 2 ^ jokerCountFin3 u =
            (∑ u ∈ B, 2 ^ jokerCountFin3 u) + ∑ u ∈ J, 2 ^ jokerCountFin3 u := by
          rw [← Finset.sum_union hdisj_BJ, hunion]
        have hB_sum : ∑ u ∈ B, 2 ^ jokerCountFin3 u = #B := by
          trans ∑ _u ∈ B, 1
          · exact Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
          · simp
        have hJ_sum : ∑ u ∈ J, 2 ^ jokerCountFin3 u = 2 * #J := by
          trans ∑ _u ∈ J, 2
          · exact Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
          · simp [mul_comm]
        omega
      have hB_le : #B ≤ 4 := card_noJoker_two_three_le_four hU
      omega
  · let U : Finset (TernaryWord 3) := Finset.univ.image witnessTwoThree
    have hU : IsKNeighborlyCode 2 U := by
      rw [isKNeighborlyCode_iff]
      intro a ha b hb hab
      rw [Finset.mem_image] at ha hb
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨j, _, rfl⟩ := hb
      rw [ternaryDist_eq_card_filter, Finset.card_filter, Fin.sum_univ_three, add_assoc]
      fin_cases i <;> fin_cases j <;> simp [witnessTwoThree] at hab ⊢
    have hcard : #U = 6 := by
      rw [Finset.card_image_of_injective _ witnessTwoThree_injective, Finset.card_univ,
        Fintype.card_fin]
    exact le_neighborlyCodeNumber_iff.mpr ⟨U, hU, hcard⟩

/-- Exact evaluation `neighborlyBoxNumber 2 3 = 6`. -/
theorem neighborlyBoxNumber_two_three : neighborlyBoxNumber 2 3 = 6 := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact neighborlyCodeNumber_two_three

/-- Positive bipartite covering bound for `(k, d) = (2, 3)`: `bp₂(K₆) ≤ 3`. -/
theorem bipartiteKCoverNumber_top_fin6_two_le_three :
    bipartiteKCoverNumber (⊤ : SimpleGraph (Fin 6)) 2 ≤ 3 := by
  refine (le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le (k := 2) (d := 3) (N := 6)
    (by omega)).mp ?_
  rw [neighborlyBoxNumber_two_three]

/-- Sharpness witness for `(k, d) = (2, 3)`: `3 < bp₂(K₇)`. -/
theorem three_lt_bipartiteKCoverNumber_top_fin7_two :
    (3 : ℕ∞) < bipartiteKCoverNumber (⊤ : SimpleGraph (Fin 7)) 2 := by
  refine not_le.mp fun hle ↦ ?_
  have h7 : 7 ≤ neighborlyBoxNumber 2 3 :=
    (le_neighborlyBoxNumber_iff_bipartiteKCoverNumber_le (k := 2) (d := 3) (N := 7)
      (by omega)).mpr hle
  rw [neighborlyBoxNumber_two_three] at h7
  omega

end ZaksAndWitnesses

end PaperLib.NeighborlyBox
