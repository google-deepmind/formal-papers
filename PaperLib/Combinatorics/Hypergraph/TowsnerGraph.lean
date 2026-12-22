module

public import PaperLib.Combinatorics.Hypergraph.CutNorm

/-!
# Linear and Simple Hypergraphs, Counting Lemma, and Towsner's Hypergraph $\mathrm{M}^{(k)}_d$

This module develops `d`-linear and `s`-simple `k`-uniform hypergraphs, the `d`-linear counting
lemma for symmetric `k`-uniform tuple hypergraphs, `k`-partite `I`-doubling, and Towsner's complete
`d`-linear `k`-uniform hypergraph `towsnerGraph k d` ($\mathrm{M}^{(k)}_d$).

## Main declarations

- `TauCeti.UniformHypergraph.IsLinearOfOrder`, `TauCeti.UniformHypergraph.IsSimpleOfOrder`,
  `TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph`: `d`-linear and `s`-simple uniform
  hypergraphs, inclusion $\mathcal{L}^{(k)}_d \subseteq \mathcal{S}^{(k)}_{d + 1}$, `s`-simplicity
  of squashed octahedra, and the two-edge separation hypergraph on `2k - d` vertices.
- `Hypergraph.SymUniform.abs_homDensity_sub_pow_le_card_edges_mul_discrepancy`: the `d`-linear
  counting lemma $|t(F, H) - \delta^{e(F)}| \le e(F)\,\mathrm{disc}_d(H)$.
- `Hypergraph.PartiteHypergraph`, `Hypergraph.PartiteHypergraph.doubling`,
  `Hypergraph.PartiteHypergraph.iteratedDoubling`: `k`-partite `I`-doubling and iterated doubling.
- `TauCeti.UniformHypergraph.towsnerVertex`, `TauCeti.UniformHypergraph.towsnerEdge`,
  `TauCeti.UniformHypergraph.towsnerGraph`,
  `Hypergraph.PartiteHypergraph.iteratedDoubling_isIso_towsnerGraph`: Towsner's complete `d`-linear
  `k`-graph $\mathrm{M}^{(k)}_d$ with $k 2^{\binom{k - 1}{d}}$ vertices and $2^{\binom{k}{d}}$
  edges, `d`-linearity, and isomorphism with iterated `I`-doubling.

## References

* Davi Castro-Silva, *Quasirandom additive sets and Cayley hypergraphs*, arXiv:2305.03012 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

/-! ### Section 1: `d`-linear and `s`-simple uniform hypergraphs -/

namespace TauCeti.UniformHypergraph
section LinearAndSimple
variable {k : ℕ} {U V : Type*}

/-- A `k`-uniform hypergraph `F` is `d`-linear ($F \in \mathcal{L}^{(k)}_d$) if every two distinct
edges intersect in at most `d` vertices. -/
def IsLinearOfOrder (d : ℕ) (F : UniformHypergraph k U) : Prop :=
  ∀ ⦃e₁ : Finset U⦄, e₁ ∈ F.edges → ∀ ⦃e₂ : Finset U⦄, e₂ ∈ F.edges →
    e₁ ≠ e₂ → by classical exact #(e₁ ∩ e₂) ≤ d

lemma isLinearOfOrder_def (d : ℕ) (F : UniformHypergraph k U) :
    F.IsLinearOfOrder d ↔ ∀ ⦃e₁ : Finset U⦄, e₁ ∈ F.edges →
      ∀ ⦃e₂ : Finset U⦄, e₂ ∈ F.edges → e₁ ≠ e₂ → by classical exact #(e₁ ∩ e₂) ≤ d := by rfl

/-- Characterization of `IsLinearOfOrder` when `[DecidableEq U]` is available. -/
@[grind =] theorem isLinearOfOrder_iff [DecidableEq U] {d : ℕ} {F : UniformHypergraph k U} :
    F.IsLinearOfOrder d ↔ ∀ ⦃e₁ : Finset U⦄, e₁ ∈ F.edges →
      ∀ ⦃e₂ : Finset U⦄, e₂ ∈ F.edges → e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ d := by
  rw [isLinearOfOrder_def]; congr!

/-- Distinct edges of a `d`-linear hypergraph intersect in at most `d` vertices. -/
theorem IsLinearOfOrder.card_inter_le [DecidableEq U] {d : ℕ} {F : UniformHypergraph k U}
    (hF : F.IsLinearOfOrder d) {e₁ e₂ : Finset U} (he₁ : e₁ ∈ F.edges) (he₂ : e₂ ∈ F.edges)
    (hne : e₁ ≠ e₂) : #(e₁ ∩ e₂) ≤ d := isLinearOfOrder_iff.mp hF he₁ he₂ hne

/-- Monotonicity of `d`-linearity in `d`. -/
theorem IsLinearOfOrder.mono {d d' : ℕ} (hdd' : d ≤ d') {F : UniformHypergraph k U}
    (hF : F.IsLinearOfOrder d) : F.IsLinearOfOrder d' := by
  classical exact isLinearOfOrder_iff.mpr fun _ he₁ _ he₂ hne ↦
    (hF.card_inter_le he₁ he₂ hne).trans hdd'

@[simp] theorem isLinearOfOrder_empty (d : ℕ) : (empty k U).IsLinearOfOrder d := by
  classical exact isLinearOfOrder_iff.mpr fun _ he ↦ by simp at he

/-- Invariance of `IsLinearOfOrder` under vertex equivalence pushforward `mapEquiv`. -/
@[simp] theorem isLinearOfOrder_mapEquiv_iff {d : ℕ} (φ : U ≃ V) (F : UniformHypergraph k U) :
    (F.mapEquiv φ).IsLinearOfOrder d ↔ F.IsLinearOfOrder d := by
  classical
  simp only [isLinearOfOrder_iff]
  refine ⟨fun h e₁ he₁ e₂ he₂ hne ↦ ?_, fun h e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · have h1 : e₁.map φ.toEmbedding ∈ (F.mapEquiv φ).edges := map_mem_mapEquiv_edges_iff.mpr he₁
    have h2 : e₂.map φ.toEmbedding ∈ (F.mapEquiv φ).edges := map_mem_mapEquiv_edges_iff.mpr he₂
    have hne' : e₁.map φ.toEmbedding ≠ e₂.map φ.toEmbedding :=
      fun heq ↦ hne ((Finset.map_inj).mp heq)
    have hinter : e₁.map φ.toEmbedding ∩ e₂.map φ.toEmbedding = (e₁ ∩ e₂).map φ.toEmbedding := by
      ext x; simp
    simpa [hinter] using h h1 h2 hne'
  · have h1 : e₁.map φ.symm.toEmbedding ∈ F.edges := mem_mapEquiv_edges_iff.mp he₁
    have h2 : e₂.map φ.symm.toEmbedding ∈ F.edges := mem_mapEquiv_edges_iff.mp he₂
    have hne' : e₁.map φ.symm.toEmbedding ≠ e₂.map φ.symm.toEmbedding :=
      fun heq ↦ hne ((Finset.map_inj).mp heq)
    have hinter : e₁.map φ.symm.toEmbedding ∩ e₂.map φ.symm.toEmbedding =
        (e₁ ∩ e₂).map φ.symm.toEmbedding := by ext x; simp
    simpa [hinter] using h h1 h2 hne'

/-- A `k`-uniform hypergraph `F` is `s`-simple ($F \in \mathcal{S}^{(k)}_s$) if every edge `e`
contains an `s`-element subset `f ⊆ e` contained in no other edge of `F`. -/
def IsSimpleOfOrder (s : ℕ) (F : UniformHypergraph k U) : Prop :=
  ∀ ⦃e : Finset U⦄, e ∈ F.edges →
    ∃ f ⊆ e, #f = s ∧ ∀ ⦃e' : Finset U⦄, e' ∈ F.edges → e' ≠ e → ¬ f ⊆ e'

lemma isSimpleOfOrder_def (s : ℕ) (F : UniformHypergraph k U) :
    F.IsSimpleOfOrder s ↔ ∀ ⦃e : Finset U⦄, e ∈ F.edges →
      ∃ f ⊆ e, #f = s ∧ ∀ ⦃e' : Finset U⦄, e' ∈ F.edges → e' ≠ e → ¬ f ⊆ e' := by rfl

/-- Characterization of `IsSimpleOfOrder`. -/
@[grind =] theorem isSimpleOfOrder_iff {s : ℕ} {F : UniformHypergraph k U} :
    F.IsSimpleOfOrder s ↔ ∀ ⦃e : Finset U⦄, e ∈ F.edges →
      ∃ f ⊆ e, #f = s ∧ ∀ ⦃e' : Finset U⦄, e' ∈ F.edges → e' ≠ e → ¬ f ⊆ e' := by rfl

@[simp] theorem isSimpleOfOrder_empty (s : ℕ) : (empty k U).IsSimpleOfOrder s :=
  fun _ he ↦ by simp at he

/-- Upward monotonicity of `s`-simplicity: if `s ≤ s' ≤ k`, any `s`-simple `k`-uniform hypergraph is
`s'`-simple. -/
theorem IsSimpleOfOrder.mono_up {s s' : ℕ} (hss' : s ≤ s') (hs'k : s' ≤ k)
    {F : UniformHypergraph k U} (hF : F.IsSimpleOfOrder s) : F.IsSimpleOfOrder s' := by
  intro e he; obtain ⟨f, hfe, hfs, huniq⟩ := hF he
  obtain ⟨f', hff', hf'e, hf's⟩ := Finset.exists_subsuperset_card_eq (s := f) (t := e) (n := s')
    hfe (by rw [hfs]; exact hss') (by rw [F.edge_card e he]; exact hs'k)
  exact ⟨f', hf'e, hf's, fun e' he' hne hf'e' ↦ huniq he' hne (hff'.trans hf'e')⟩

/-- Pushforward along a bijection preserves `s`-simplicity. -/
theorem IsSimpleOfOrder.mapEquiv {s : ℕ} (φ : U ≃ V) {F : UniformHypergraph k U}
    (hF : F.IsSimpleOfOrder s) : (F.mapEquiv φ).IsSimpleOfOrder s := by
  intro e he; obtain ⟨f₀, hf₀e, hf₀s, huniq⟩ := hF (mem_mapEquiv_edges_iff.mp he)
  refine ⟨f₀.map φ.toEmbedding, ?_, by simpa using hf₀s, fun e' he' hne hsub ↦ ?_⟩
  · intro v hv; rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (hf₀e hu) with ⟨v', hv', huv'⟩
    exact (φ.symm_apply_eq.mp huv').symm ▸ hv'
  · refine huniq (mem_mapEquiv_edges_iff.mp he') (fun heq ↦ hne ((Finset.map_inj).mp heq))
      fun u hu ↦ Finset.mem_map.mpr ⟨φ u, hsub (Finset.mem_map.mpr ⟨u, hu, rfl⟩),
        φ.symm_apply_apply u⟩

/-- Invariance of `IsSimpleOfOrder` under vertex equivalence pushforward `mapEquiv`. -/
@[simp] theorem isSimpleOfOrder_mapEquiv_iff {s : ℕ} (φ : U ≃ V) (F : UniformHypergraph k U) :
    (F.mapEquiv φ).IsSimpleOfOrder s ↔ F.IsSimpleOfOrder s :=
  ⟨fun h ↦ by simpa using h.mapEquiv φ.symm, fun h ↦ h.mapEquiv φ⟩

/-- Every `d`-linear `k`-uniform hypergraph with `d + 1 ≤ k` is `(d + 1)`-simple. -/
theorem IsLinearOfOrder.isSimpleOfOrder_succ {d : ℕ} (hdk : d + 1 ≤ k)
    {F : UniformHypergraph k U} (hF : F.IsLinearOfOrder d) : F.IsSimpleOfOrder (d + 1) := by
  classical
  intro e he
  obtain ⟨f, _, hfe, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset e)
    (Nat.zero_le (d + 1)) (by rw [F.edge_card e he]; exact hdk)
  refine ⟨f, hfe, hcard, fun e' he' hne hfe' ↦ ?_⟩
  have hinter : #(e' ∩ e) ≤ d := hF.card_inter_le he' he hne
  have hf_le : #f ≤ #(e' ∩ e) := Finset.card_le_card (Finset.subset_inter hfe' hfe)
  omega

/-- Every squashed octahedron `squashedOctahedron k s hsk` is `s`-simple. -/
theorem squashedOctahedron_isSimpleOfOrder {s : ℕ} (hsk : s ≤ k) :
    (squashedOctahedron k s hsk).IsSimpleOfOrder s := by
  intro e he; rcases mem_edges_squashedOctahedron_iff.mp he with ⟨ω, rfl⟩
  let f : Finset ((Fin s × Bool) ⊕ Fin (k - s)) :=
    Finset.univ.image fun i : Fin s ↦ (Sum.inl (i, ω i) : (Fin s × Bool) ⊕ Fin (k - s))
  have hfe : f ⊆ squashedOctEdge k s ω := by
    rw [squashedOctEdge_def]; exact Finset.subset_union_left
  have hinj : Function.Injective
      (fun i : Fin s ↦ (Sum.inl (i, ω i) : (Fin s × Bool) ⊕ Fin (k - s))) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1
  have hfs : #f = s := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨f, hfe, hfs, fun e' he' hne hsub ↦ hne ?_⟩
  rcases mem_edges_squashedOctahedron_iff.mp he' with ⟨ω', rfl⟩
  congr 1; funext i
  have hmem : (Sum.inl (i, ω i) : (Fin s × Bool) ⊕ Fin (k - s)) ∈ squashedOctEdge k s ω' :=
    hsub (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  rcases mem_squashedOctEdge_iff.mp hmem with ⟨i', hi'⟩ | ⟨_, hj⟩
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at hi'; exact hi'.1 ▸ hi'.2
  · simp at hj

/-- First hyperedge `{0, …, k - 1}` of `twoEdgeOverlapHypergraph k d hdk`. -/
def twoEdgeFirst (k d : ℕ) (hdk : d < k) : Finset (Fin (2 * k - d)) :=
  Finset.univ.image fun i : Fin k ↦ ⟨i.val, by omega⟩

/-- Second hyperedge `{k - d, …, 2k - d - 1}` of `twoEdgeOverlapHypergraph k d hdk`. -/
def twoEdgeSecond (k d : ℕ) (hdk : d < k) : Finset (Fin (2 * k - d)) :=
  Finset.univ.image fun i : Fin k ↦ ⟨(k - d) + i.val, by omega⟩

@[simp, grind =] theorem mem_twoEdgeFirst_iff {k d : ℕ} {hdk : d < k} {v : Fin (2 * k - d)} :
    v ∈ twoEdgeFirst k d hdk ↔ v.val < k := by
  simp only [twoEdgeFirst, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩

@[simp, grind =] theorem mem_twoEdgeSecond_iff {k d : ℕ} {hdk : d < k} {v : Fin (2 * k - d)} :
    v ∈ twoEdgeSecond k d hdk ↔ k - d ≤ v.val := by
  simp only [twoEdgeSecond, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ by have hval := congrArg Fin.val hi; dsimp at hval; omega,
    fun hv ↦ ⟨⟨v.val - (k - d), by omega⟩, Fin.ext (by dsimp; omega)⟩⟩

@[simp] theorem card_twoEdgeFirst {k d : ℕ} (hdk : d < k) : #(twoEdgeFirst k d hdk) = k := by
  have hinj : Function.Injective (fun i : Fin k ↦ (⟨i.val, by omega⟩ : Fin (2 * k - d))) :=
    fun _ _ h ↦ Fin.ext (congrArg (@Fin.val (2 * k - d)) h)
  rw [twoEdgeFirst, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

@[simp] theorem card_twoEdgeSecond {k d : ℕ} (hdk : d < k) : #(twoEdgeSecond k d hdk) = k := by
  have hinj : Function.Injective
      (fun i : Fin k ↦ (⟨(k - d) + i.val, by omega⟩ : Fin (2 * k - d))) :=
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (2 * k - d)) h))
  rw [twoEdgeSecond, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The connected two-edge `k`-uniform hypergraph on `2k - d` vertices whose two edges overlap in
exactly `d` vertices (`1 ≤ d < k`), separating `d`-linearity from `1`-simplicity. -/
def twoEdgeOverlapHypergraph (k d : ℕ) (hdk : d < k) : UniformHypergraph k (Fin (2 * k - d)) where
  edges := {twoEdgeFirst k d hdk, twoEdgeSecond k d hdk}
  edge_card e he := by
    rcases Finset.mem_insert.mp he with rfl | he₂
    · exact card_twoEdgeFirst hdk
    · rw [Finset.mem_singleton.mp he₂]; exact card_twoEdgeSecond hdk

lemma twoEdgeOverlapHypergraph_def (k d : ℕ) (hdk : d < k) :
    (twoEdgeOverlapHypergraph k d hdk).edges =
      {twoEdgeFirst k d hdk, twoEdgeSecond k d hdk} := by rfl

/-- Full specification of `twoEdgeOverlapHypergraph`: `2` edges intersecting in `d` vertices,
`d`-linear, not `(d - 1)`-linear (when `1 ≤ d`), and `1`-simple. -/
theorem twoEdgeOverlapHypergraph_spec {k d : ℕ} (hd : 1 ≤ d) (hdk : d < k) :
    #(twoEdgeOverlapHypergraph k d hdk).edges = 2 ∧
      #(twoEdgeFirst k d hdk ∩ twoEdgeSecond k d hdk) = d ∧
      (twoEdgeOverlapHypergraph k d hdk).IsLinearOfOrder d ∧
      ¬ (twoEdgeOverlapHypergraph k d hdk).IsLinearOfOrder (d - 1) ∧
      (twoEdgeOverlapHypergraph k d hdk).IsSimpleOfOrder 1 := by
  set e₁ := twoEdgeFirst k d hdk; set e₂ := twoEdgeSecond k d hdk
  let v₀ : Fin (2 * k - d) := ⟨0, by omega⟩; let v₁ : Fin (2 * k - d) := ⟨k, by omega⟩
  have hv₀₁ : v₀ ∈ e₁ := mem_twoEdgeFirst_iff.mpr (by dsimp [v₀]; omega)
  have hv₀₂ : v₀ ∉ e₂ := fun h ↦ by have := mem_twoEdgeSecond_iff.mp h; dsimp [v₀] at this; omega
  have hv₁₂ : v₁ ∈ e₂ := mem_twoEdgeSecond_iff.mpr (by dsimp [v₁]; omega)
  have hv₁₁ : v₁ ∉ e₁ := fun h ↦ by have := mem_twoEdgeFirst_iff.mp h; dsimp [v₁] at this; omega
  have hne : e₁ ≠ e₂ := fun heq ↦ hv₀₂ (heq ▸ hv₀₁)
  have hcard_edges : #(twoEdgeOverlapHypergraph k d hdk).edges = 2 := Finset.card_pair hne
  have hinter : #(e₁ ∩ e₂) = d := by
    let g : Fin d → Fin (2 * k - d) := fun j ↦ ⟨(k - d) + j.val, by omega⟩
    have hg_inj : Function.Injective g :=
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (2 * k - d)) h))
    have heq : e₁ ∩ e₂ = Finset.univ.image g := by
      ext v
      simp only [Finset.mem_inter, mem_twoEdgeFirst_iff, mem_twoEdgeSecond_iff, Finset.mem_image,
        Finset.mem_univ, true_and, e₁, e₂, g]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨v.val - (k - d), by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
      rintro ⟨j, rfl⟩; dsimp; omega
    rw [heq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hlin : (twoEdgeOverlapHypergraph k d hdk).IsLinearOfOrder d := by
    rw [isLinearOfOrder_iff]; intro a ha b hb hab
    rw [twoEdgeOverlapHypergraph_def] at ha hb
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · rw [Finset.mem_singleton.mp hb', hinter]
    · rw [Finset.mem_singleton.mp ha', Finset.inter_comm, hinter]
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab; exact (hab rfl).elim
  have hnot_lin : ¬ (twoEdgeOverlapHypergraph k d hdk).IsLinearOfOrder (d - 1) := by
    rw [isLinearOfOrder_iff]; intro h
    have hle := h (by simp [twoEdgeOverlapHypergraph_def, e₁])
      (by simp [twoEdgeOverlapHypergraph_def, e₂]) hne
    rw [hinter] at hle; omega
  have hsimp : (twoEdgeOverlapHypergraph k d hdk).IsSimpleOfOrder 1 := by
    intro e he; rw [twoEdgeOverlapHypergraph_def] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · refine ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀₁, Finset.card_singleton v₀,
        fun e' he' hne' hsub ↦ ?_⟩
      rw [twoEdgeOverlapHypergraph_def] at he'
      rcases Finset.mem_insert.mp he' with rfl | he''
      · exact hne' rfl
      · rw [Finset.mem_singleton.mp he''] at hsub; exact hv₀₂ (Finset.singleton_subset_iff.mp hsub)
    · rw [Finset.mem_singleton.mp he']
      refine ⟨{v₁}, Finset.singleton_subset_iff.mpr hv₁₂, Finset.card_singleton v₁,
        fun e' he' hne' hsub ↦ ?_⟩
      rw [twoEdgeOverlapHypergraph_def] at he'
      rcases Finset.mem_insert.mp he' with rfl | he''
      · exact hv₁₁ (Finset.singleton_subset_iff.mp hsub)
      · exact hne' (Finset.mem_singleton.mp he'')
  exact ⟨hcard_edges, hinter, hlin, hnot_lin, hsimp⟩

end LinearAndSimple
end TauCeti.UniformHypergraph

/-! ### Section 2: The `d`-linear counting lemma -/

namespace Hypergraph.SymUniform
section LinearCounting

/-- **The `d`-linear counting lemma**: for every `d`-linear `k`-uniform hypergraph `F` (`d < k`)
and every symmetric `k`-uniform tuple hypergraph `H` on a nonempty finite vertex set `V`,
`|H.homDensity F - H.edgeDensity ^ #F.edges| ≤ #F.edges * H.discrepancy d`. -/
theorem abs_homDensity_sub_pow_le_card_edges_mul_discrepancy
    {k d : ℕ} (hdk : d < k) {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (F : TauCeti.UniformHypergraph k U) (hF : F.IsLinearOfOrder d) (H : SymUniform k V) :
    |H.homDensity F - H.edgeDensity ^ #F.edges| ≤ (#F.edges : ℝ) * H.discrepancy d := by
  classical
  let δ := H.edgeDensity
  suffices hind : ∀ (S : Finset (Finset U)), S ⊆ F.edges →
      |(𝔼 ϕ : U → V, ∏ e ∈ S, evalOnFinset H.indicator e ϕ) - δ ^ #S| ≤
        (#S : ℝ) * H.discrepancy d by
    rw [homDensity_def, weightedHomDensity_eq_expect]; exact hind F.edges Finset.Subset.rfl
  intro S; refine Finset.induction_on S ?_ ?_
  · intro _
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Fintype.expect_one, sub_self,
      abs_zero, Nat.cast_zero, zero_mul, le_rfl]
  · intro e₀ S he₀S ih hsub
    have he₀ : e₀ ∈ F.edges := hsub (Finset.mem_insert_self e₀ S)
    have hS : S ⊆ F.edges := (Finset.subset_insert e₀ S).trans hsub
    have hcard_ins : #(insert e₀ S) = #S + 1 := Finset.card_insert_of_notMem he₀S
    have htele :
        (𝔼 ϕ : U → V, ∏ e ∈ insert e₀ S, evalOnFinset H.indicator e ϕ) - δ ^ #(insert e₀ S) =
          (𝔼 ϕ : U → V, (evalOnFinset H.indicator e₀ ϕ - δ) *
              ∏ e ∈ S, evalOnFinset H.indicator e ϕ) +
            δ * ((𝔼 ϕ : U → V, ∏ e ∈ S, evalOnFinset H.indicator e ϕ) - δ ^ #S) := by
      symm
      rw [← Fintype.expect_const (ι := U → V) (δ ^ #S), ← Finset.expect_sub_distrib,
        Finset.mul_expect, ← Finset.expect_add_distrib, hcard_ins, pow_succ',
        ← Fintype.expect_const (ι := U → V) (δ * δ ^ #S), ← Finset.expect_sub_distrib]
      refine Finset.expect_congr rfl fun ϕ _ ↦ ?_; rw [Finset.prod_insert he₀S]; ring
    have htail : |δ * ((𝔼 ϕ : U → V, ∏ e ∈ S, evalOnFinset H.indicator e ϕ) - δ ^ #S)| ≤
        (#S : ℝ) * H.discrepancy d := by
      rw [abs_mul, abs_of_nonneg H.edgeDensity_nonneg]
      calc δ * |(𝔼 ϕ : U → V, ∏ e ∈ S, evalOnFinset H.indicator e ϕ) - δ ^ #S|
          ≤ 1 * ((#S : ℝ) * H.discrepancy d) :=
            mul_le_mul H.edgeDensity_le_one (ih hS) (abs_nonneg _) zero_le_one
        _ = (#S : ℝ) * H.discrepancy d := one_mul _
    have hhead : |𝔼 ϕ : U → V, (evalOnFinset H.indicator e₀ ϕ - δ) *
          ∏ e ∈ S, evalOnFinset H.indicator e ϕ| ≤ H.discrepancy d := by
      have he₀_card : #e₀ = k := F.edge_card e₀ he₀
      let α : Fin k ≃ ↥e₀ := (Fintype.equivFinOfCardEq (by simp [he₀_card])).symm
      let Out := ↥(Finset.univ \ e₀) → V
      let glue : (Fin k → V) → Out → U → V := fun x y u ↦
        if hu : u ∈ e₀ then x (α.symm ⟨u, hu⟩)
        else y ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
      let eSplit : ((Fin k → V) × Out) ≃ (U → V) :=
        { toFun := fun p ↦ glue p.1 p.2
          invFun := fun ϕ ↦ (fun i ↦ ϕ (α i), fun u ↦ ϕ u.val)
          left_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext fun i ↦ by simp [glue, (α i).property])
            (funext fun u ↦ by
              have hu : u.val ∉ e₀ := (Finset.mem_sdiff.mp u.property).2
              simp [glue, hu])
          right_inv := fun ϕ ↦ funext fun u ↦ by by_cases hu : u ∈ e₀ <;> simp [glue, hu] }
      have heval₀ (x : Fin k → V) (y : Out) :
          evalOnFinset H.indicator e₀ (glue x y) = H.indicator x := by
        rw [evalOnFinset_eq_of_equiv H.isSymmetricTupleFun_indicator α (glue x y)]
        congr 1; funext i; simp [glue, (α i).property]
      let A : Finset U → Finset (Fin k) := fun e ↦ Finset.univ.filter fun i : Fin k ↦ (α i).val ∈ e
      have hA_card (e : Finset U) (heS : e ∈ S) : #(A e) ≤ d := by
        have hne : e ≠ e₀ := fun heq ↦ he₀S (heq ▸ heS)
        have hsub_inter : (A e).image (fun i : Fin k ↦ (α i).val) ⊆ e ∩ e₀ := by
          intro u hu; rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (α i).property⟩
        have hinj : Function.Injective (fun i : Fin k ↦ (α i).val) :=
          Subtype.val_injective.comp α.injective
        calc #(A e) = #((A e).image fun i : Fin k ↦ (α i).val) :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ #(e ∩ e₀) := Finset.card_le_card hsub_inter
          _ ≤ d := hF.card_inter_le (hS heS) he₀ hne
      have hexB (e : ↥S) : ∃ B : {B : Finset (Fin k) // B.card = d}, A e.val ⊆ B.val := by
        obtain ⟨t, hsubB, _, hcardB⟩ := Finset.exists_subsuperset_card_eq (s := A e.val)
          (t := Finset.univ) (n := d) (Finset.subset_univ _) (hA_card e.val e.property)
          (by simpa using hdk.le)
        exact ⟨⟨t, hcardB⟩, hsubB⟩
      choose φB hφB using hexB
      let v₀ : V := Classical.arbitrary V
      let extZ : (B : {B : Finset (Fin k) // B.card = d}) → (↥B.val → V) → (Fin k → V) :=
        fun B z i ↦ if hi : i ∈ B.val then z ⟨i, hi⟩ else v₀
      have heval_e (x : Fin k → V) (y : Out) (e : ↥S) :
          evalOnFinset H.indicator e.val (glue x y) =
            evalOnFinset H.indicator e.val (glue (extZ (φB e) (fun j ↦ x j.val)) y) := by
        have he_card : #e.val = k := F.edge_card e.val (hS e.property)
        let β : Fin k ≃ ↥e.val := (Fintype.equivFinOfCardEq (by simp [he_card])).symm
        rw [evalOnFinset_eq_of_equiv H.isSymmetricTupleFun_indicator β (glue x y),
          evalOnFinset_eq_of_equiv H.isSymmetricTupleFun_indicator β]
        congr 1; funext j; by_cases hj : (β j).val ∈ e₀
        · have hmemA : α.symm ⟨(β j).val, hj⟩ ∈ A e.val := by simp [A, (β j).property]
          have hmemB : α.symm ⟨(β j).val, hj⟩ ∈ (φB e).val := hφB e hmemA
          simp [glue, hj, extZ, hmemB]
        · simp [glue, hj]
      have hinner_y (y : Out) :
          |𝔼 x : Fin k → V, (H.indicator x - δ) *
              ∏ e ∈ S, evalOnFinset H.indicator e (glue x y)| ≤ H.discrepancy d := by
        let u_y : ∀ B : {B : Finset (Fin k) // B.card = d}, (↥B.val → V) → ℝ := fun B z ↦
          ∏ e ∈ S.attach.filter (fun e ↦ φB e = B),
            evalOnFinset H.indicator e.val (glue (extZ B z) y)
        have hu_mem (B : {B : Finset (Fin k) // B.card = d}) (z : ↥B.val → V) :
            u_y B z ∈ Set.Icc 0 1 := by
          refine ⟨Finset.prod_nonneg fun e _ ↦ ?_, Finset.prod_le_one₀ (fun e _ ↦ ?_) fun e _ ↦ ?_⟩
          · rw [evalOnFinset_def]; split_ifs <;> [exact H.indicator_nonneg _; exact le_rfl]
          · rw [evalOnFinset_def]; split_ifs <;> [exact H.indicator_nonneg _; exact le_rfl]
          · rw [evalOnFinset_def]; split_ifs <;> [exact H.indicator_le_one _; exact zero_le_one]
        have hprod_eq (x : Fin k → V) :
            (∏ e ∈ S, evalOnFinset H.indicator e (glue x y)) =
              ∏ B : {B : Finset (Fin k) // B.card = d}, u_y B (fun j ↦ x j.val) := by
          rw [← Finset.prod_attach S]; simp_rw [heval_e x y]
          rw [← Finset.prod_fiberwise_of_maps_to (g := φB) (fun _ _ ↦ Finset.mem_univ _)
            (fun e ↦ evalOnFinset H.indicator e.val (glue (extZ (φB e) fun j ↦ x j.val) y))]
          exact Finset.prod_congr rfl fun B _ ↦ Finset.prod_congr rfl fun e he ↦ by
            rw [(Finset.mem_filter.mp he).2]
        simp_rw [hprod_eq]; rw [discrepancy_def]
        exact abs_expect_mul_prod_Icc_zero_one_le_cutNorm d _ u_y hu_mem
      have hsplit :
          (𝔼 ϕ : U → V, (evalOnFinset H.indicator e₀ ϕ - δ) *
              ∏ e ∈ S, evalOnFinset H.indicator e ϕ) =
            𝔼 y : Out, 𝔼 x : Fin k → V, (H.indicator x - δ) *
              ∏ e ∈ S, evalOnFinset H.indicator e (glue x y) := by
        have heqv_exp :
            (𝔼 ϕ : U → V, (evalOnFinset H.indicator e₀ ϕ - δ) *
                ∏ e ∈ S, evalOnFinset H.indicator e ϕ) =
              𝔼 p : (Fin k → V) × Out, (H.indicator p.1 - δ) *
                ∏ e ∈ S, evalOnFinset H.indicator e (glue p.1 p.2) :=
          (Fintype.expect_equiv eSplit _ _ fun p ↦ by simp [eSplit, heval₀]).symm
        rw [heqv_exp, ← Finset.univ_product_univ, Finset.expect_product]
        dsimp only; rw [Finset.expect_comm]
      rw [hsplit]
      exact (Finset.abs_expect_le _ _).trans
        (Finset.expect_le Finset.univ_nonempty fun y _ ↦ hinner_y y)
    rw [htele, hcard_ins, Nat.cast_add, Nat.cast_one]
    calc |(𝔼 ϕ : U → V, (evalOnFinset H.indicator e₀ ϕ - δ) *
            ∏ e ∈ S, evalOnFinset H.indicator e ϕ) +
          δ * ((𝔼 ϕ : U → V, ∏ e ∈ S, evalOnFinset H.indicator e ϕ) - δ ^ #S)|
        ≤ |𝔼 ϕ : U → V, (evalOnFinset H.indicator e₀ ϕ - δ) *
            ∏ e ∈ S, evalOnFinset H.indicator e ϕ| +
          |δ * ((𝔼 ϕ : U → V, ∏ e ∈ S, evalOnFinset H.indicator e ϕ) - δ ^ #S)| := abs_add_le _ _
      _ ≤ H.discrepancy d + (#S : ℝ) * H.discrepancy d := add_le_add hhead htail
      _ = ((#S : ℝ) + 1) * H.discrepancy d := by ring

end LinearCounting
end Hypergraph.SymUniform

/-! ### Section 3: `I`-doubling and Towsner's complete `d`-linear `k`-graph $\mathrm{M}^{(k)}_d$ -/

namespace Hypergraph
section PartiteDoubling

/-- A `k`-partite `k`-uniform hypergraph with vertex parts `X : Fin k → Type*`, represented by its
transversal edges in `∀ i : Fin k, X i`. -/
@[ext] structure PartiteHypergraph (k : ℕ) (X : Fin k → Type*) where
  /-- The finset of transversal hyperedges. -/
  edges : Finset (∀ i : Fin k, X i)

namespace PartiteHypergraph
variable {k : ℕ}

/-- Converts a transversal `x : ∀ i : Fin k, X i` to a `k`-element finset in `Σ i : Fin k, X i`. -/
def edgeToFinset {X : Fin k → Type*} (x : ∀ i : Fin k, X i) : Finset (Σ i : Fin k, X i) :=
  Finset.univ.map ⟨fun i : Fin k ↦ ⟨i, x i⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩

theorem edgeToFinset_injective {X : Fin k → Type*} :
    Function.Injective (edgeToFinset (X := X)) := by
  intro x₁ x₂ h; funext i
  have hmem : (⟨i, x₁ i⟩ : Σ j : Fin k, X j) ∈ edgeToFinset x₂ := by
    rw [← h]; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
  rcases Sigma.mk.inj hj with ⟨rfl, hval⟩; exact (eq_of_heq hval).symm

/-- Canonical embedding of `P : PartiteHypergraph k X` as a `TauCeti.UniformHypergraph`. -/
def toUniformHypergraph {X : Fin k → Type*} (P : PartiteHypergraph k X) :
    TauCeti.UniformHypergraph k (Σ i : Fin k, X i) where
  edges := P.edges.map ⟨edgeToFinset, edgeToFinset_injective⟩
  edge_card e he := by rcases Finset.mem_map.mp he with ⟨x, _, rfl⟩; simp [edgeToFinset]

lemma toUniformHypergraph_def {X : Fin k → Type*} (P : PartiteHypergraph k X) :
    P.toUniformHypergraph.edges = P.edges.map ⟨edgeToFinset, edgeToFinset_injective⟩ := by rfl

@[simp] theorem card_edges_toUniformHypergraph {X : Fin k → Type*} (P : PartiteHypergraph k X) :
    #P.toUniformHypergraph.edges = #P.edges := Finset.card_map _

/-- The single-edge `k`-partite `k`-uniform hypergraph with singleton parts `Unit`. -/
def singleEdge (k : ℕ) : PartiteHypergraph k (fun _ ↦ Unit) := ⟨{fun _ ↦ ()}⟩

lemma singleEdge_def (k : ℕ) : (singleEdge k).edges = {fun _ ↦ ()} := by rfl

/-- Auxiliary part-doubling type constructor: `A` when `true` (`i ∈ I`), `A × Bool` when `false`. -/
abbrev doubledPartAux.{u} (A : Type u) : Bool → Type u | true => A | false => A × Bool

/-- Auxiliary tuple-doubling constructor matching `doubledPartAux`. -/
@[expose] def doubledTupleAux.{u} {A : Type u} (x : A) (a : Bool) :
    (b : Bool) → doubledPartAux A b | true => x | false => (x, a)

/-- Vertex parts of the `I`-doubling of `X`: `X i` for `i ∈ I` and `X i × Bool` for `i ∉ I`. -/
abbrev doubledParts.{u} (X : Fin k → Type u) (I : Finset (Fin k)) (i : Fin k) : Type u :=
  doubledPartAux (X i) (decide (i ∈ I))

/-- Transversal edge of `doubledParts X I` obtained from `x : ∀ i, X i` and copy index `a`. -/
@[expose] def doubledTuple.{u} {X : Fin k → Type u} (I : Finset (Fin k)) (x : ∀ i : Fin k, X i)
    (a : Bool) (i : Fin k) : doubledParts X I i :=
  doubledTupleAux (x i) a (decide (i ∈ I))

/-- The `I`-doubling $\mathrm{db}_I(P)$ of a `k`-partite `k`-uniform hypergraph `P`. -/
noncomputable def doubling {X : Fin k → Type*} (I : Finset (Fin k)) (P : PartiteHypergraph k X) :
    PartiteHypergraph k (doubledParts X I) where
  edges := by
    classical exact (P.edges ×ˢ (Finset.univ : Finset Bool)).image fun p ↦ doubledTuple I p.1 p.2

lemma doubling_def {X : Fin k → Type*} (I : Finset (Fin k)) (P : PartiteHypergraph k X) :
    (P.doubling I).edges = (by
      classical
      exact (P.edges ×ˢ (Finset.univ : Finset Bool)).image fun p ↦ doubledTuple I p.1 p.2) := by rfl

/-- Vertex parts obtained by iteratively applying `doubledParts` along a list `L`. -/
abbrev iteratedDoublingParts (k : ℕ) : List (Finset (Fin k)) → Fin k → Type
  | [] => fun _ ↦ Unit
  | I :: L => doubledParts (iteratedDoublingParts k L) I

/-- `k`-partite `k`-uniform hypergraph obtained by iteratively applying `doubling` along `L`. -/
noncomputable def iteratedDoubling (k : ℕ) :
    (L : List (Finset (Fin k))) → PartiteHypergraph k (iteratedDoublingParts k L)
  | [] => singleEdge k
  | I :: L => (iteratedDoubling k L).doubling I

end PartiteHypergraph
end PartiteDoubling
end Hypergraph

namespace TauCeti.UniformHypergraph
section TowsnerGraph

/-- Vertex set $\mathcal{J}_{k, d}$ of Towsner's hypergraph $\mathrm{M}^{(k)}_d$: disjoint union
over `j : Fin k` of `{0, 1}`-labelings of `d`-subsets of `Fin k` avoiding `j`. -/
abbrev towsnerVertex (k d : ℕ) : Type :=
  Σ j : Fin k, ({B : Finset (Fin k) // B.card = d ∧ j ∉ B.val} → Bool)

/-- Vertex count $|\mathcal{J}_{k, d}| = k \cdot 2^{\binom{k - 1}{d}}$. -/
theorem card_towsnerVertex (k d : ℕ) :
    Fintype.card (towsnerVertex k d) = k * 2 ^ ((k - 1).choose d) := by
  rw [Fintype.card_sigma]
  have hfiber (j : Fin k) :
      Fintype.card ({B : Finset (Fin k) // B.card = d ∧ j ∉ B.val} → Bool) =
        2 ^ ((k - 1).choose d) := by
    let heqv : {B : Finset (Fin k) // B.card = d ∧ j ∉ B.val} ≃
        ↥((Finset.univ.erase j).powersetCard d) :=
      { toFun := fun B ↦ ⟨B.val, Finset.mem_powersetCard.mpr
          ⟨fun x hx ↦ Finset.mem_erase.mpr
            ⟨fun hxj ↦ B.property.2 (hxj ▸ hx), Finset.mem_univ x⟩, B.property.1⟩⟩
        invFun := fun B ↦ ⟨B.val, (Finset.mem_powersetCard.mp B.property).2,
          fun hjB ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp B.property).1 hjB)).1 rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_congr heqv, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
  simp_rw [hfiber]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The `σ`-indexed hyperedge of $\mathrm{M}^{(k)}_d$, choosing `(j, σ|_{...})` in part `j`. -/
def towsnerEdge (k d : ℕ) (σ : {B : Finset (Fin k) // B.card = d} → Bool) :
    Finset (towsnerVertex k d) :=
  Finset.univ.map
    ⟨fun j : Fin k ↦ ⟨j, fun B ↦ σ ⟨B.val, B.property.1⟩⟩, fun _ _ h ↦ congrArg Sigma.fst h⟩

lemma towsnerEdge_def (k d : ℕ) (σ : {B : Finset (Fin k) // B.card = d} → Bool) :
    towsnerEdge k d σ = Finset.univ.map
      ⟨fun j : Fin k ↦ ⟨j, fun B ↦ σ ⟨B.val, B.property.1⟩⟩,
        fun _ _ h ↦ congrArg Sigma.fst h⟩ := by rfl

@[simp, grind =] theorem mem_towsnerEdge_iff {k d : ℕ}
    {σ : {B : Finset (Fin k) // B.card = d} → Bool} {v : towsnerVertex k d} :
    v ∈ towsnerEdge k d σ ↔ v.2 = fun B ↦ σ ⟨B.val, B.property.1⟩ := by
  rw [towsnerEdge_def, Finset.mem_map]
  refine ⟨?_, fun hv ↦ ⟨v.1, Finset.mem_univ v.1, Sigma.ext rfl (heq_of_eq hv.symm)⟩⟩
  · rintro ⟨j, _, rfl⟩; rfl

@[simp] theorem card_towsnerEdge (k d : ℕ) (σ : {B : Finset (Fin k) // B.card = d} → Bool) :
    #(towsnerEdge k d σ) = k := by simp [towsnerEdge_def]

/-- For `d < k`, distinct maps `σ` determine distinct hyperedges `towsnerEdge k d σ`. -/
theorem towsnerEdge_injective {k d : ℕ} (hdk : d < k) :
    Function.Injective (towsnerEdge k d) := by
  intro σ₁ σ₂ h; funext B
  have hex : ∃ j : Fin k, j ∉ B.val := by
    by_contra! hall
    have heq : B.val = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hc := B.property; rw [heq, Finset.card_univ, Fintype.card_fin] at hc; omega
  rcases hex with ⟨j, hj⟩
  have hmem : (⟨j, fun B' ↦ σ₁ ⟨B'.val, B'.property.1⟩⟩ : towsnerVertex k d) ∈
      towsnerEdge k d σ₂ := by
    rw [← h, mem_towsnerEdge_iff]
  exact congrFun (mem_towsnerEdge_iff.mp hmem) ⟨B.val, B.property, hj⟩

/-- Towsner's complete `d`-linear `k`-uniform hypergraph $\mathrm{M}^{(k)}_d$. -/
def towsnerGraph (k d : ℕ) : UniformHypergraph k (towsnerVertex k d) where
  edges := Finset.univ.image (towsnerEdge k d)
  edge_card e he := by rcases Finset.mem_image.mp he with ⟨σ, _, rfl⟩; exact card_towsnerEdge k d σ

lemma towsnerGraph_def (k d : ℕ) :
    (towsnerGraph k d).edges = Finset.univ.image (towsnerEdge k d) := by rfl

@[simp, grind =] theorem mem_edges_towsnerGraph_iff {k d : ℕ} {e : Finset (towsnerVertex k d)} :
    e ∈ (towsnerGraph k d).edges ↔
      ∃ σ : {B : Finset (Fin k) // B.card = d} → Bool, towsnerEdge k d σ = e := by
  simp [towsnerGraph_def]

/-- For `d < k`, `towsnerGraph k d` has `2 ^ (k.choose d)` hyperedges. -/
theorem card_edges_towsnerGraph {k d : ℕ} (hdk : d < k) :
    #(towsnerGraph k d).edges = 2 ^ (k.choose d) := by
  have hcardB : Fintype.card {B : Finset (Fin k) // B.card = d} = k.choose d := by
    let heqv : {B : Finset (Fin k) // B.card = d} ≃
        ↥((Finset.univ : Finset (Fin k)).powersetCard d) :=
      ⟨fun B ↦ ⟨B.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B.val, B.property⟩⟩,
       fun B ↦ ⟨B.val, (Finset.mem_powersetCard.mp B.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [towsnerGraph_def, Finset.card_image_of_injective _ (towsnerEdge_injective hdk),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcardB]

/-- Towsner's hypergraph `towsnerGraph k d` is `d`-linear for all `k, d : ℕ`. -/
theorem towsnerGraph_isLinearOfOrder (k d : ℕ) : (towsnerGraph k d).IsLinearOfOrder d := by
  rw [isLinearOfOrder_iff]; intro e₁ he₁ e₂ he₂ hne
  rcases mem_edges_towsnerGraph_iff.mp he₁ with ⟨σ₁, rfl⟩
  rcases mem_edges_towsnerGraph_iff.mp he₂ with ⟨σ₂, rfl⟩
  have hσ_ne : σ₁ ≠ σ₂ := fun heq ↦ hne (congrArg (towsnerEdge k d) heq)
  have hexB : ∃ B₀ : {B : Finset (Fin k) // B.card = d}, σ₁ B₀ ≠ σ₂ B₀ := by
    contrapose! hσ_ne; exact funext hσ_ne
  rcases hexB with ⟨B₀, hB₀⟩
  have hsub : towsnerEdge k d σ₁ ∩ towsnerEdge k d σ₂ ⊆
      B₀.val.image (fun j : Fin k ↦
        (⟨j, fun B' ↦ σ₁ ⟨B'.val, B'.property.1⟩⟩ : towsnerVertex k d)) := by
    intro v hv; rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
    have h1 := mem_towsnerEdge_iff.mp hv₁; have h2 := mem_towsnerEdge_iff.mp hv₂
    have hjB₀ : v.1 ∈ B₀.val := by
      by_contra hj; exact hB₀ (congrFun (h1.symm.trans h2) ⟨B₀.val, B₀.property, hj⟩)
    refine Finset.mem_image.mpr ⟨v.1, hjB₀, ?_⟩
    rcases v with ⟨j, τ⟩; dsimp at h1 ⊢; rw [h1]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq B₀.property)

end TowsnerGraph
end TauCeti.UniformHypergraph

namespace Hypergraph.PartiteHypergraph
section DoublingIsoTowsner

private def partEquivStep {k : ℕ} {A : Type} (I₀ : Finset (Fin k)) (L : List (Finset (Fin k)))
    (hI₀ : I₀ ∉ L) (j : Fin k) (eL : A ≃ ({I : Finset (Fin k) // I ∈ L ∧ j ∉ I} → Bool)) :
    ∀ (b : Bool), decide (j ∈ I₀) = b →
      doubledPartAux A b ≃ ({I : Finset (Fin k) // I ∈ I₀ :: L ∧ j ∉ I} → Bool)
  | true, hb =>
      have hj : j ∈ I₀ := of_decide_eq_true hb
      eL.trans
        { toFun := fun f I ↦ f ⟨I.val, (List.mem_cons.mp I.property.1).resolve_left
            (fun heq ↦ I.property.2 (by rwa [heq])), I.property.2⟩
          invFun := fun g I ↦ g ⟨I.val, List.mem_cons_of_mem I₀ I.property.1, I.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
  | false, hb =>
      have hj : j ∉ I₀ := of_decide_eq_false hb
      (Equiv.prodCongr eL (Equiv.refl Bool)).trans
        { toFun := fun p I ↦ if h : I.val = I₀ then p.2 else
            p.1 ⟨I.val, (List.mem_cons.mp I.property.1).resolve_left h, I.property.2⟩
          invFun := fun g ↦
            (fun I ↦ g ⟨I.val, List.mem_cons_of_mem I₀ I.property.1, I.property.2⟩,
             g ⟨I₀, List.mem_cons_self, hj⟩)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext
            (funext fun I ↦ by
              have hne : I.val ≠ I₀ := fun heq ↦ hI₀ (heq ▸ I.property.1)
              simp [hne])
            (by simp)
          right_inv := fun g ↦ funext fun I ↦ by
            by_cases h : I.val = I₀
            · simp only [h, ↓reduceDIte]; congr 1; exact Subtype.ext h.symm
            · simp [h] }

private lemma partEquivStep_doubledTupleAux {k : ℕ} {A : Type} (I₀ : Finset (Fin k))
    (L : List (Finset (Fin k))) (hI₀ : I₀ ∉ L) (j : Fin k)
    (eL : A ≃ ({I : Finset (Fin k) // I ∈ L ∧ j ∉ I} → Bool)) (y : A) (a : Bool) :
    ∀ (b : Bool) (hb : decide (j ∈ I₀) = b),
      partEquivStep I₀ L hI₀ j eL b hb (doubledTupleAux y a b) = fun I ↦
        if h : I.val = I₀ then a
        else eL y ⟨I.val, (List.mem_cons.mp I.property.1).resolve_left h, I.property.2⟩
  | true, hb => by
      have hj : j ∈ I₀ := of_decide_eq_true hb
      ext I; have hne : I.val ≠ I₀ := fun heq ↦ I.property.2 (by rwa [heq])
      simp [partEquivStep, doubledTupleAux, hne]
  | false, _ => by
      ext I; by_cases h : I.val = I₀
      · simp [partEquivStep, doubledTupleAux, h]
      · simp [partEquivStep, doubledTupleAux, h]

/-- Canonical part-by-part equivalence between `iteratedDoublingParts k L j` for any duplicate-free
list `L` and `{I : Finset (Fin k) // I ∈ L ∧ j ∉ I} → Bool`. -/
def iteratedDoublingPartEquiv {k : ℕ} :
    ∀ (L : List (Finset (Fin k))), L.Nodup → ∀ (j : Fin k),
      iteratedDoublingParts k L j ≃ ({I : Finset (Fin k) // I ∈ L ∧ j ∉ I} → Bool)
  | [], _, _ =>
      { toFun := fun _ b ↦ nomatch b.property.1
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ funext fun b ↦ nomatch b.property.1 }
  | I₀ :: L, hnodup, j =>
      partEquivStep I₀ L (List.nodup_cons.mp hnodup).1 j
        (iteratedDoublingPartEquiv L (List.nodup_cons.mp hnodup).2 j) (decide (j ∈ I₀)) rfl

private lemma mem_iteratedDoubling_edges_iff {k : ℕ} :
    ∀ (L : List (Finset (Fin k))) (hnodup : L.Nodup)
      (x : ∀ j : Fin k, iteratedDoublingParts k L j),
      x ∈ (iteratedDoubling k L).edges ↔
        ∃ σ : ({I : Finset (Fin k) // I ∈ L} → Bool), ∀ j : Fin k,
          iteratedDoublingPartEquiv L hnodup j (x j) = fun I ↦ σ ⟨I.val, I.property.1⟩
  | [], _, x => by
      rw [show iteratedDoubling k [] = singleEdge k from rfl, singleEdge_def, Finset.mem_singleton]
      let σ₀ : {I : Finset (Fin k) // I ∈ []} → Bool := fun b ↦ nomatch b.property
      exact ⟨fun _ ↦ ⟨σ₀, fun _ ↦ funext fun b ↦ nomatch b.property.1⟩,
        fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
  | I₀ :: L, hnodup, x => by
      classical
      have hI₀ : I₀ ∉ L := (List.nodup_cons.mp hnodup).1
      have hL : L.Nodup := (List.nodup_cons.mp hnodup).2
      have hdbl : (iteratedDoubling k (I₀ :: L)).edges =
          ((iteratedDoubling k L).edges ×ˢ (Finset.univ : Finset Bool)).image
            (fun p ↦ doubledTuple I₀ p.1 p.2) := by
        rw [show iteratedDoubling k (I₀ :: L) = (iteratedDoubling k L).doubling I₀ from rfl,
          doubling_def]
      rw [hdbl, Finset.mem_image]
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
      constructor
      · rintro ⟨x', a, hx', rfl⟩
        obtain ⟨σ', hσ'⟩ := (mem_iteratedDoubling_edges_iff L hL x').mp hx'
        refine ⟨fun I ↦ if h : I.val = I₀ then a
            else σ' ⟨I.val, (List.mem_cons.mp I.property).resolve_left h⟩,
          fun j ↦ ?_⟩
        change partEquivStep I₀ L hI₀ j (iteratedDoublingPartEquiv L hL j) (decide (j ∈ I₀)) rfl
          (doubledTupleAux (x' j) a (decide (j ∈ I₀))) = _
        rw [partEquivStep_doubledTupleAux, hσ' j]
      · rintro ⟨σ, hσ⟩
        let σ' : {I : Finset (Fin k) // I ∈ L} → Bool :=
          fun I ↦ σ ⟨I.val, List.mem_cons_of_mem I₀ I.property⟩
        let a : Bool := σ ⟨I₀, List.mem_cons_self⟩
        let x' : ∀ j : Fin k, iteratedDoublingParts k L j := fun j ↦
          (iteratedDoublingPartEquiv L hL j).symm (fun I ↦ σ' ⟨I.val, I.property.1⟩)
        have hx' : x' ∈ (iteratedDoubling k L).edges :=
          (mem_iteratedDoubling_edges_iff L hL x').mpr
            ⟨σ', fun j ↦ (iteratedDoublingPartEquiv L hL j).apply_symm_apply _⟩
        refine ⟨x', a, hx',
          funext fun j ↦ (iteratedDoublingPartEquiv (I₀ :: L) hnodup j).injective ?_⟩
        rw [hσ j]
        change partEquivStep I₀ L hI₀ j (iteratedDoublingPartEquiv L hL j) (decide (j ∈ I₀)) rfl
          (doubledTupleAux (x' j) a (decide (j ∈ I₀))) = _
        rw [partEquivStep_doubledTupleAux]
        ext I; by_cases h : I.val = I₀
        · simp only [h, ↓reduceDIte, a]
        · have happ : iteratedDoublingPartEquiv L hL j (x' j) =
              fun I ↦ σ' ⟨I.val, I.property.1⟩ :=
            (iteratedDoublingPartEquiv L hL j).apply_symm_apply _
          have hmem : I.val ∈ L := (List.mem_cons.mp I.property.1).resolve_left h
          simp only [h, ↓reduceDIte]
          exact congrFun happ ⟨I.val, hmem, I.property.2⟩

/-- Applying `iteratedDoubling` along any duplicate-free enumeration `L` of all `d`-element subsets
of `Fin k` produces a `k`-uniform hypergraph isomorphic to `towsnerGraph k d`. -/
noncomputable def iteratedDoublingIsoTowsnerGraph {k d : ℕ} (L : List (Finset (Fin k)))
    (hL : L.Nodup) (hmem : ∀ B : Finset (Fin k), B ∈ L ↔ #B = d) :
    (iteratedDoubling k L).toUniformHypergraph.Iso
      (TauCeti.UniformHypergraph.towsnerGraph k d) := by
  let idxEqv (j : Fin k) : {I : Finset (Fin k) // I ∈ L ∧ j ∉ I} ≃
      {B : Finset (Fin k) // B.card = d ∧ j ∉ B.val} :=
    { toFun := fun I ↦ ⟨I.val, (hmem I.val).mp I.property.1, I.property.2⟩
      invFun := fun B ↦ ⟨B.val, (hmem B.val).mpr B.property.1, B.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eqvJ (j : Fin k) : iteratedDoublingParts k L j ≃
      ({B : Finset (Fin k) // B.card = d ∧ j ∉ B.val} → Bool) :=
    (iteratedDoublingPartEquiv L hL j).trans (Equiv.arrowCongr (idxEqv j) (Equiv.refl Bool))
  let ψ : (Σ j : Fin k, iteratedDoublingParts k L j) ≃
      TauCeti.UniformHypergraph.towsnerVertex k d := Equiv.sigmaCongrRight eqvJ
  refine ⟨ψ, fun e _ ↦ ?_⟩
  have hmap_eq (x : ∀ j : Fin k, iteratedDoublingParts k L j) :
      (edgeToFinset x).map ψ.toEmbedding =
        Finset.univ.map ⟨fun j : Fin k ↦ (⟨j, eqvJ j (x j)⟩ :
          TauCeti.UniformHypergraph.towsnerVertex k d), fun _ _ h ↦ congrArg Sigma.fst h⟩ := by
    rw [edgeToFinset, Finset.map_map]; rfl
  rw [toUniformHypergraph_def, Finset.mem_map,
    TauCeti.UniformHypergraph.mem_edges_towsnerGraph_iff]
  simp only [Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨σL, hσL⟩ := (mem_iteratedDoubling_edges_iff L hL x).mp hx
    refine ⟨fun B ↦ σL ⟨B.val, (hmem B.val).mpr B.property⟩, ?_⟩
    symm; rw [hmap_eq x, TauCeti.UniformHypergraph.towsnerEdge_def]
    congr 1; ext j; · rfl
    · refine heq_of_eq (funext fun B ↦ ?_); exact congrFun (hσL j) _
  · rintro ⟨σ, hσ⟩
    let σL : {I : Finset (Fin k) // I ∈ L} → Bool :=
      fun I ↦ σ ⟨I.val, (hmem I.val).mp I.property⟩
    let x : ∀ j : Fin k, iteratedDoublingParts k L j := fun j ↦
      (iteratedDoublingPartEquiv L hL j).symm (fun I ↦ σL ⟨I.val, I.property.1⟩)
    have hx : x ∈ (iteratedDoubling k L).edges :=
      (mem_iteratedDoubling_edges_iff L hL x).mpr
        ⟨σL, fun j ↦ (iteratedDoublingPartEquiv L hL j).apply_symm_apply _⟩
    have hedge : (edgeToFinset x).map ψ.toEmbedding =
        TauCeti.UniformHypergraph.towsnerEdge k d σ := by
      rw [hmap_eq x, TauCeti.UniformHypergraph.towsnerEdge_def]
      congr 1; ext j; · rfl
      · refine heq_of_eq (funext fun B ↦ ?_)
        change (iteratedDoublingPartEquiv L hL j (x j)) _ = _
        rw [(iteratedDoublingPartEquiv L hL j).apply_symm_apply]; rfl
    exact ⟨x, hx, (Finset.map_inj).mp (hedge.trans hσ)⟩

/-- Iterated `I`-doubling over any duplicate-free enumeration of the `d`-element subsets of `Fin k`
is isomorphic (`IsIso`) to `towsnerGraph k d`. -/
theorem iteratedDoubling_isIso_towsnerGraph {k d : ℕ} (L : List (Finset (Fin k)))
    (hL : L.Nodup) (hmem : ∀ B : Finset (Fin k), B ∈ L ↔ #B = d) :
    (iteratedDoubling k L).toUniformHypergraph.IsIso
      (TauCeti.UniformHypergraph.towsnerGraph k d) :=
  TauCeti.UniformHypergraph.isIso_iff.mpr ⟨iteratedDoublingIsoTowsnerGraph L hL hmem⟩

end DoublingIsoTowsner
end Hypergraph.PartiteHypergraph
