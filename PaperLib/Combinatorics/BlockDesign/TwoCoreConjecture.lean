module

public import PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence
public import PaperLib.Combinatorics.Hypergraph.LinearBerge

/-!
# Nine-Vertex `2`-Core Conjecture for Steiner Triple Systems

This module connects Steiner triple designs (`IsSteinerTriple`) to linear `3`-uniform hypergraphs
(`TauCeti.UniformHypergraph 3 V`), defines the nine-vertex `2`-core containment predicate
(`SteinerTriple.HasNineVertexTwoCore`), and formalizes Solymosi's nine-vertex `2`-core conjecture
(`SteinerTriple.NineVertexTwoCoreConjecture`) following the canonical `Prop`-predicate pattern
alongside unconditional small-order witnesses:

1. **Uniform hypergraph bridge**: `SteinerTriple.toUniformHypergraph`, `toUniformHypergraph_def`,
   `edges_toUniformHypergraph`, and `isLinear_toUniformHypergraph`.
2. **Nine-vertex `2`-core containment**: `SteinerTriple.HasNineVertexTwoCore`,
   `hasNineVertexTwoCore_def`, `hasNineVertexTwoCore_iff`, `hasNineVertexTwoCore_iff_card_filter`,
   `hasNineVertexTwoCore_iff_exists_embeds`, `six_le_card_edges_of_hasNineVertexTwoCore`,
   `six_le_card_blocks_of_hasNineVertexTwoCore`, `Iso.hasNineVertexTwoCore_iff`, and
   `not_hasNineVertexTwoCore_of_card_lt_nine`.
3. **Canonical open conjecture**: `SteinerTriple.NineVertexTwoCoreConjecture`,
   `nineVertexTwoCoreConjecture_def`, `nineVertexTwoCoreConjecture_iff`,
   `nineVertexTwoCoreConjecture_iff_fin`, `nineVertexTwoCoreConjecture_iff_forall_fintype`, and
   `NineVertexTwoCoreConjecture.exists_embeds_of_large`.
4. **Small-order unconditional witnesses**: `hasNineVertexTwoCore_boseBlocks_one` on the `9`-point
   Bose system `boseBlocks 1`, `not_hasNineVertexTwoCore_fanoBlocks` on the `7`-point Fano plane
   `fanoBlocks`, and `exists_nontrivial_hasNineVertexTwoCore_and_not`.

## Main declarations

- `SteinerTriple.toUniformHypergraph`, `SteinerTriple.isLinear_toUniformHypergraph`
- `SteinerTriple.HasNineVertexTwoCore`, `SteinerTriple.hasNineVertexTwoCore_iff_card_filter`,
  `SteinerTriple.hasNineVertexTwoCore_iff_exists_embeds`,
  `SteinerTriple.six_le_card_edges_of_hasNineVertexTwoCore`,
  `SteinerTriple.Iso.hasNineVertexTwoCore_iff`,
  `SteinerTriple.not_hasNineVertexTwoCore_of_card_lt_nine`
- `SteinerTriple.NineVertexTwoCoreConjecture`,
  `SteinerTriple.nineVertexTwoCoreConjecture_iff_fin`,
  `SteinerTriple.nineVertexTwoCoreConjecture_iff_forall_fintype`,
  `SteinerTriple.NineVertexTwoCoreConjecture.exists_embeds_of_large`
- `SteinerTriple.hasNineVertexTwoCore_boseBlocks_one`,
  `SteinerTriple.not_hasNineVertexTwoCore_fanoBlocks`,
  `SteinerTriple.exists_nontrivial_hasNineVertexTwoCore_and_not`
-/

@[expose] public section

open Finset

namespace SteinerTriple

section UniformBridge

variable {V : Type*}

/-- View a Steiner triple design `blocks` as a `3`-uniform hypergraph
`TauCeti.UniformHypergraph 3 V`. -/
def toUniformHypergraph (blocks : Finset (Finset V)) [hS : IsSteinerTriple blocks] :
    TauCeti.UniformHypergraph 3 V where
  edges := blocks
  edge_card _ hB := hS.card_eq_three _ hB

/-- Definitional unfolding of `SteinerTriple.toUniformHypergraph`. -/
lemma toUniformHypergraph_def (blocks : Finset (Finset V)) [hS : IsSteinerTriple blocks] :
    toUniformHypergraph blocks =
      ⟨blocks, fun _ hB ↦ hS.card_eq_three _ hB⟩ := rfl

/-- The hyperedge finset of `SteinerTriple.toUniformHypergraph blocks` is `blocks`. -/
@[simp, grind =] lemma edges_toUniformHypergraph (blocks : Finset (Finset V))
    [IsSteinerTriple blocks] :
    (toUniformHypergraph blocks).edges = blocks := rfl

/-- The `3`-uniform hypergraph `SteinerTriple.toUniformHypergraph blocks` of a Steiner triple
design is linear. -/
theorem isLinear_toUniformHypergraph (blocks : Finset (Finset V)) [IsSteinerTriple blocks] :
    (toUniformHypergraph blocks).IsLinear := by
  rw [TauCeti.UniformHypergraph.isLinear_iff_forall_ne_not_mem_both]
  intro e₁ he₁ e₂ he₂ hne u v huv ⟨hu₁, hv₁, hu₂, hv₂⟩
  rw [edges_toUniformHypergraph] at he₁ he₂
  exact hne (eq_of_mem_of_mem he₁ he₂ huv hu₁ hv₁ hu₂ hv₂)

end UniformBridge

section NineVertexTwoCore

variable {V : Type*}

/-- A block family `blocks` contains a *nine-vertex `2`-core* if there exist a `9`-element
vertex subset `S` and a subcollection `edges ⊆ blocks` supported on `S` such that every vertex in
`S` belongs to at least two distinct blocks of `edges`. -/
def HasNineVertexTwoCore (blocks : Finset (Finset V)) : Prop :=
  ∃ (S : Finset V) (edges : Finset (Finset V)),
    #S = 9 ∧ edges ⊆ blocks ∧ (∀ e ∈ edges, e ⊆ S) ∧
      ∀ v ∈ S, ∃ e₁ ∈ edges, ∃ e₂ ∈ edges, e₁ ≠ e₂ ∧ v ∈ e₁ ∧ v ∈ e₂

/-- Definitional unfolding of `SteinerTriple.HasNineVertexTwoCore`. -/
lemma hasNineVertexTwoCore_def (blocks : Finset (Finset V)) :
    HasNineVertexTwoCore blocks =
      (∃ (S : Finset V) (edges : Finset (Finset V)),
        #S = 9 ∧ edges ⊆ blocks ∧ (∀ e ∈ edges, e ⊆ S) ∧
          ∀ v ∈ S, ∃ e₁ ∈ edges, ∃ e₂ ∈ edges, e₁ ≠ e₂ ∧ v ∈ e₁ ∧ v ∈ e₂) := rfl

/-- Characterization of `SteinerTriple.HasNineVertexTwoCore`. -/
@[simp, grind =] lemma hasNineVertexTwoCore_iff (blocks : Finset (Finset V)) :
    HasNineVertexTwoCore blocks ↔
      ∃ (S : Finset V) (edges : Finset (Finset V)),
        #S = 9 ∧ edges ⊆ blocks ∧ (∀ e ∈ edges, e ⊆ S) ∧
          ∀ v ∈ S, ∃ e₁ ∈ edges, ∃ e₂ ∈ edges, e₁ ≠ e₂ ∧ v ∈ e₁ ∧ v ∈ e₂ := Iff.rfl

/-- Degree-filter characterization of `SteinerTriple.HasNineVertexTwoCore` using
`2 ≤ #(edges.filter (v ∈ ·))`. -/
theorem hasNineVertexTwoCore_iff_card_filter [DecidableEq V] (blocks : Finset (Finset V)) :
    HasNineVertexTwoCore blocks ↔
      ∃ (S : Finset V) (edges : Finset (Finset V)),
        #S = 9 ∧ edges ⊆ blocks ∧ (∀ e ∈ edges, e ⊆ S) ∧
          ∀ v ∈ S, 2 ≤ #(edges.filter (v ∈ ·)) := by
  rw [hasNineVertexTwoCore_iff]
  refine exists_congr fun S ↦ exists_congr fun edges ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun v _ ↦ ?_
  rw [show (2 ≤ #(edges.filter (v ∈ ·))) ↔ 1 < #(edges.filter (v ∈ ·)) from Nat.succ_le_iff,
    Finset.one_lt_card_iff]
  constructor
  · rintro ⟨e₁, he₁, e₂, he₂, hne, hv₁, hv₂⟩
    exact ⟨e₁, e₂, mem_filter.mpr ⟨he₁, hv₁⟩, mem_filter.mpr ⟨he₂, hv₂⟩, hne⟩
  · rintro ⟨e₁, e₂, he₁, he₂, hne⟩
    rw [mem_filter] at he₁ he₂
    exact ⟨e₁, he₁.1, e₂, he₂.1, hne, he₁.2, he₂.2⟩

/-- A Steiner triple design `blocks` contains a nine-vertex `2`-core if and only if some
`3`-uniform hypergraph `F` on `Fin 9` with `2 ≤ F.minDegree` embeds into
`toUniformHypergraph blocks`. -/
theorem hasNineVertexTwoCore_iff_exists_embeds [DecidableEq V] (blocks : Finset (Finset V))
    [hS : IsSteinerTriple blocks] :
    HasNineVertexTwoCore blocks ↔
      ∃ F : TauCeti.UniformHypergraph 3 (Fin 9),
        2 ≤ F.minDegree ∧ F.Embeds (toUniformHypergraph blocks) := by
  constructor
  · rw [hasNineVertexTwoCore_iff_card_filter]
    rintro ⟨S, edges, hS_card, hsub, hsupp, hdeg⟩
    have hcardS : Fintype.card S = 9 := by simpa using hS_card
    let φ : Fin 9 ≃ S := (Fintype.equivFinOfCardEq hcardS).symm
    let emb : Fin 9 ↪ V := ⟨fun i ↦ (φ i).val, Subtype.val_injective.comp φ.injective⟩
    let F_edges : Finset (Finset (Fin 9)) :=
      edges.preimage (Finset.map emb) (Finset.map_injective emb).injOn
    let F : TauCeti.UniformHypergraph 3 (Fin 9) := {
      edges := F_edges
      edge_card := fun e he ↦ by
        have he' : e.map emb ∈ edges := mem_preimage.mp he
        simpa using hS.card_eq_three _ (hsub he') }
    refine ⟨F, TauCeti.UniformHypergraph.le_minDegree_of_forall_le_degree fun i ↦ ?_,
      TauCeti.UniformHypergraph.embeds_iff.mpr ⟨emb, ?_⟩⟩
    · have hmap_eq : ∀ B ∈ edges, (B.preimage emb emb.injective.injOn).map emb = B := fun B hB ↦ by
        ext x
        simp only [mem_map, mem_preimage, emb]
        refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
        refine ⟨φ.symm ⟨x, hsupp B hB hx⟩, ?_, by simp [φ]⟩
        simpa [φ] using hx
      have hdeg_eq : F.degree i = #(edges.filter (emb i ∈ ·)) := by
        rw [TauCeti.UniformHypergraph.degree_def]
        refine card_bij (fun e _ ↦ e.map emb) ?_
          (fun _ _ _ _ h ↦ Finset.map_injective emb h) ?_
        · intro e he
          rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he with ⟨heF, hi⟩
          change e ∈ F_edges at heF
          exact mem_filter.mpr ⟨mem_preimage.mp heF, mem_map.mpr ⟨i, hi, rfl⟩⟩
        · intro B hB
          rcases mem_filter.mp hB with ⟨hBe, hvB⟩
          have hpre := hmap_eq B hBe
          refine ⟨B.preimage emb emb.injective.injOn, ?_, hpre⟩
          refine TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨?_, mem_preimage.mpr hvB⟩
          change B.preimage emb emb.injective.injOn ∈ F_edges
          exact mem_preimage.mpr (hpre.symm ▸ hBe)
      rw [hdeg_eq]
      exact hdeg (emb i) (φ i).property
    · rw [TauCeti.UniformHypergraph.isEmbed_iff]
      refine ⟨emb.injective, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩
      change e ∈ F_edges at he
      rw [← Finset.map_eq_image, edges_toUniformHypergraph]
      exact hsub (mem_preimage.mp he)
  · rintro ⟨F, hmin, hemb⟩
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    rw [TauCeti.UniformHypergraph.isEmbed_iff] at hf
    rcases hf with ⟨hf_inj, hf_hom⟩
    refine ⟨univ.image f, F.edges.image (Finset.image f), ?_, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
    · intro B hB
      rcases mem_image.mp hB with ⟨e, he, rfl⟩
      simpa using hf_hom.image_mem he
    · intro B hB v hv
      rcases mem_image.mp hB with ⟨e, _, rfl⟩
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      exact mem_image_of_mem f (mem_univ i)
    · intro v hv
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      have hdeg : 1 < #(F.incEdges i) := by
        have hle := F.minDegree_le_degree i
        rw [TauCeti.UniformHypergraph.degree_def] at hle
        omega
      rcases one_lt_card_iff.mp hdeg with ⟨e₁, e₂, he₁, he₂, hne⟩
      rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₁ with ⟨he₁F, hi₁⟩
      rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₂ with ⟨he₂F, hi₂⟩
      refine ⟨e₁.image f, mem_image_of_mem _ he₁F, e₂.image f, mem_image_of_mem _ he₂F, ?_,
        mem_image_of_mem _ hi₁, mem_image_of_mem _ hi₂⟩
      intro hEq
      exact hne (Finset.ext fun j ↦ by
        simpa [hf_inj.eq_iff] using Finset.ext_iff.mp hEq (f j))

/-- Every nine-vertex `2`-core witness `(S, edges)` inside a Steiner triple design has at least
`6` hyperedges (`2 * 9 ≤ 3 * #edges`). -/
theorem six_le_card_edges_of_hasNineVertexTwoCore {blocks : Finset (Finset V)}
    [hS : IsSteinerTriple blocks] (h : HasNineVertexTwoCore blocks) :
    ∃ (S : Finset V) (edges : Finset (Finset V)),
      #S = 9 ∧ edges ⊆ blocks ∧ (∀ e ∈ edges, e ⊆ S) ∧
        (∀ v ∈ S, ∃ e₁ ∈ edges, ∃ e₂ ∈ edges, e₁ ≠ e₂ ∧ v ∈ e₁ ∧ v ∈ e₂) ∧
        6 ≤ #edges := by
  classical
  rcases (hasNineVertexTwoCore_iff_card_filter blocks).mp h with
    ⟨S, edges, hS_card, hsub, hsupp, hdeg⟩
  have hsum_deg : 18 ≤ ∑ v ∈ S, #(edges.filter (v ∈ ·)) := by
    calc 18 = ∑ _v ∈ S, 2 := by rw [sum_const, hS_card]; norm_num
      _ ≤ ∑ v ∈ S, #(edges.filter (v ∈ ·)) := sum_le_sum fun v hv ↦ hdeg v hv
  have hhand : ∑ v ∈ S, #(edges.filter (v ∈ ·)) = 3 * #edges := by
    have h1 : ∀ v : V, #(edges.filter (v ∈ ·)) = ∑ e ∈ edges, if v ∈ e then 1 else 0 :=
      fun v ↦ by rw [card_eq_sum_ones, sum_filter]
    simp_rw [h1]
    rw [sum_comm]
    have h2 : ∀ e ∈ edges, (∑ v ∈ S, if v ∈ e then 1 else 0) = 3 := fun e he ↦ by
      rw [← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter,
        inter_eq_right.mpr (hsupp e he), hS.card_eq_three e (hsub he)]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hedge : 6 ≤ #edges := by omega
  refine ⟨S, edges, hS_card, hsub, hsupp, fun v hv ↦ ?_, hedge⟩
  have h1 : 1 < #(edges.filter (v ∈ ·)) := hdeg v hv
  rcases one_lt_card_iff.mp h1 with ⟨e₁, e₂, he₁, he₂, hne⟩
  rcases mem_filter.mp he₁ with ⟨he₁E, hv₁⟩
  rcases mem_filter.mp he₂ with ⟨he₂E, hv₂⟩
  exact ⟨e₁, he₁E, e₂, he₂E, hne, hv₁, hv₂⟩

/-- Any Steiner triple design containing a nine-vertex `2`-core has at least `6` blocks. -/
theorem six_le_card_blocks_of_hasNineVertexTwoCore {blocks : Finset (Finset V)}
    [IsSteinerTriple blocks] (h : HasNineVertexTwoCore blocks) : 6 ≤ #blocks := by
  rcases six_le_card_edges_of_hasNineVertexTwoCore h with ⟨_, _, _, hsub, _, _, hedge⟩
  exact hedge.trans (card_le_card hsub)

private lemma Iso.hasNineVertexTwoCore_mp {X Y : Type*} {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} (f : Iso blocks₁ blocks₂)
    (h : HasNineVertexTwoCore blocks₁) : HasNineVertexTwoCore blocks₂ := by
  rcases (hasNineVertexTwoCore_iff blocks₁).mp h with ⟨S, edges, hS, hsub, hsupp, hdeg⟩
  refine ⟨S.map f.toEquiv.toEmbedding,
    edges.map (Finset.mapEmbedding f.toEquiv.toEmbedding).toEmbedding,
    by simpa using hS, ?_, ?_, ?_⟩
  · intro B' hB'
    rcases mem_map.mp hB' with ⟨B, hB, rfl⟩
    exact f.map_mem_iff.mpr (hsub hB)
  · intro B' hB'
    rcases mem_map.mp hB' with ⟨B, hB, rfl⟩
    exact Finset.map_subset_map.mpr (hsupp B hB)
  · intro w hw
    rcases mem_map.mp hw with ⟨v, hv, rfl⟩
    rcases hdeg v hv with ⟨e₁, he₁, e₂, he₂, hne, hv₁, hv₂⟩
    refine ⟨e₁.map f.toEquiv.toEmbedding, mem_map.mpr ⟨e₁, he₁, rfl⟩,
      e₂.map f.toEquiv.toEmbedding, mem_map.mpr ⟨e₂, he₂, rfl⟩, ?_,
      mem_map.mpr ⟨v, hv₁, rfl⟩, mem_map.mpr ⟨v, hv₂, rfl⟩⟩
    intro hEq
    exact hne ((Finset.mapEmbedding f.toEquiv.toEmbedding).injective hEq)

/-- Isomorphisms of block families preserve and reflect `SteinerTriple.HasNineVertexTwoCore`. -/
theorem Iso.hasNineVertexTwoCore_iff {X Y : Type*} {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} (f : Iso blocks₁ blocks₂) :
    HasNineVertexTwoCore blocks₁ ↔ HasNineVertexTwoCore blocks₂ :=
  ⟨Iso.hasNineVertexTwoCore_mp f, Iso.hasNineVertexTwoCore_mp f.symm⟩

/-- No block family on a finite ground type of cardinality strictly less than `9` contains a
nine-vertex `2`-core. -/
theorem not_hasNineVertexTwoCore_of_card_lt_nine [Fintype V] {blocks : Finset (Finset V)}
    (hcard : Fintype.card V < 9) : ¬ HasNineVertexTwoCore blocks := by
  rintro ⟨S, _, hS, _⟩
  have hle : #S ≤ Fintype.card V := card_le_univ S
  omega

end NineVertexTwoCore

section Conjecture

/-- **Solymosi's nine-vertex `2`-core conjecture for Steiner triple systems**
(Solymosi, *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*, 2025): every
sufficiently large Steiner triple system contains a `2`-core on nine vertices (a sub-collection of
blocks supported on `9` vertices in which each of the `9` vertices lies in at least `2` blocks). -/
def NineVertexTwoCoreConjecture : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (blocks : Finset (Finset V)),
    IsSteinerTriple blocks → n₀ ≤ Fintype.card V → HasNineVertexTwoCore blocks

/-- Definitional unfolding of `SteinerTriple.NineVertexTwoCoreConjecture`. -/
lemma nineVertexTwoCoreConjecture_def :
    NineVertexTwoCoreConjecture =
      (∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (blocks : Finset (Finset V)),
        IsSteinerTriple blocks → n₀ ≤ Fintype.card V → HasNineVertexTwoCore blocks) := rfl

/-- Characterization of `SteinerTriple.NineVertexTwoCoreConjecture`. -/
@[simp, grind =] lemma nineVertexTwoCoreConjecture_iff :
    NineVertexTwoCoreConjecture ↔
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (blocks : Finset (Finset V)),
        IsSteinerTriple blocks → n₀ ≤ Fintype.card V → HasNineVertexTwoCore blocks := Iff.rfl

/-- `SteinerTriple.NineVertexTwoCoreConjecture` holds iff it holds over `Fin n` for all
sufficiently large `n`. -/
theorem nineVertexTwoCoreConjecture_iff_fin :
    NineVertexTwoCoreConjecture ↔
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ blocks : Finset (Finset (Fin n)),
        IsSteinerTriple blocks → HasNineVertexTwoCore blocks := by
  constructor
  · rintro ⟨n₀, h⟩
    exact ⟨n₀, fun n hn blocks _ ↦ h (Fin n) blocks inferInstance (by simpa using hn)⟩
  · rintro ⟨n₀, h⟩
    refine ⟨n₀, fun V _ blocks _ hn₀ ↦ ?_⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    exact (Iso.ofMap e blocks).hasNineVertexTwoCore_iff.mpr
      (h (Fintype.card V) hn₀ (map e blocks) inferInstance)

/-- Universe-polymorphic characterization of `SteinerTriple.NineVertexTwoCoreConjecture` across
all finite types in universe `u`. -/
theorem nineVertexTwoCoreConjecture_iff_forall_fintype.{u} :
    NineVertexTwoCoreConjecture ↔
      ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (blocks : Finset (Finset V)),
        IsSteinerTriple blocks → n₀ ≤ Fintype.card V → HasNineVertexTwoCore blocks := by
  constructor
  · intro hconj
    obtain ⟨n₀, h⟩ := nineVertexTwoCoreConjecture_iff_fin.mp hconj
    refine ⟨n₀, fun V _ blocks _ hn₀ ↦ ?_⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    exact (Iso.ofMap e blocks).hasNineVertexTwoCore_iff.mpr
      (h (Fintype.card V) hn₀ (map e blocks) inferInstance)
  · rintro ⟨n₀, h⟩
    refine ⟨n₀, fun V _ blocks _ hn₀ ↦ ?_⟩
    let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    exact (Iso.ofMap e blocks).hasNineVertexTwoCore_iff.mpr
      (h (ULift.{u} V) (map e blocks) inferInstance (by simpa using hn₀))

/-- Under `SteinerTriple.NineVertexTwoCoreConjecture`, every sufficiently large Steiner triple
design embeds a `3`-uniform hypergraph on `Fin 9` of minimum degree at least `2`. -/
theorem NineVertexTwoCoreConjecture.exists_embeds_of_large.{u}
    (hconj : NineVertexTwoCoreConjecture) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (blocks : Finset (Finset V))
      [IsSteinerTriple blocks], n₀ ≤ Fintype.card V →
        ∃ F : TauCeti.UniformHypergraph 3 (Fin 9),
          2 ≤ F.minDegree ∧ F.Embeds (toUniformHypergraph blocks) := by
  obtain ⟨n₀, h⟩ := nineVertexTwoCoreConjecture_iff_forall_fintype.{u}.mp hconj
  exact ⟨n₀, fun V _ _ blocks _ hn₀ ↦
    (hasNineVertexTwoCore_iff_exists_embeds blocks).mp (h V blocks inferInstance hn₀)⟩

end Conjecture

section Witnesses

/-- Unconditional positive witness: the `9`-point Bose Steiner triple system `boseBlocks 1`
(with `12` blocks and uniform vertex degree `4 ≥ 2`) contains a nine-vertex `2`-core. -/
theorem hasNineVertexTwoCore_boseBlocks_one : HasNineVertexTwoCore (boseBlocks 1) := by
  rw [hasNineVertexTwoCore_iff_card_filter]
  refine ⟨univ, boseBlocks 1, ?_, Subset.rfl, fun _ _ ↦ subset_univ _, fun v _ ↦ ?_⟩
  · rw [card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  · have hdeg := two_mul_card_blocksContaining (boseBlocks 1) v
    have hcard : Fintype.card (ZMod (2 * 1 + 1) × Fin 3) = 9 := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    rw [hcard] at hdeg
    have hblocks : (boseBlocks 1).filter (v ∈ ·) = blocksContaining (boseBlocks 1) v := by
      ext B
      simp
    rw [hblocks]
    omega

/-- Unconditional negative witness: the `7`-point Fano plane `fanoBlocks` does not contain a
nine-vertex `2`-core. -/
theorem not_hasNineVertexTwoCore_fanoBlocks : ¬ HasNineVertexTwoCore fanoBlocks :=
  not_hasNineVertexTwoCore_of_card_lt_nine (by decide : Fintype.card (Fin 7) < 9)

/-- Positive and negative `[Nontrivial]` Steiner triple design witnesses separating
`SteinerTriple.HasNineVertexTwoCore`. -/
theorem exists_nontrivial_hasNineVertexTwoCore_and_not :
    (∃ (V₁ : Type) (_ : Nontrivial V₁) (_ : Fintype V₁) (blocks₁ : Finset (Finset V₁)),
      IsSteinerTriple blocks₁ ∧ HasNineVertexTwoCore blocks₁) ∧
    (∃ (V₂ : Type) (_ : Nontrivial V₂) (_ : Fintype V₂) (blocks₂ : Finset (Finset V₂)),
      IsSteinerTriple blocks₂ ∧ ¬ HasNineVertexTwoCore blocks₂) :=
  ⟨⟨ZMod (2 * 1 + 1) × Fin 3, inferInstance, inferInstance, boseBlocks 1, inferInstance,
      hasNineVertexTwoCore_boseBlocks_one⟩,
    ⟨Fin 7, inferInstance, inferInstance, fanoBlocks, inferInstance,
      not_hasNineVertexTwoCore_fanoBlocks⟩⟩

end Witnesses

end SteinerTriple
