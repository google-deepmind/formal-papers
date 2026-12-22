module

public import PaperLib.Combinatorics.Hypergraph.Degeneracy
public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Hypergraph.TuranDensity

/-!
# Single-Hypergraph Saturation, Overlapping Cycles, and Loose Cycles

This module develops single-hypergraph saturation for finite `k`-uniform hypergraphs
(`TauCeti.UniformHypergraph k V`), overlapping and loose cycles, exact characterizations of the
`3`-uniform loose triangle `C_3^{(3)}`, and concrete saturation constructions and witnesses:

1. **Single-hypergraph saturation (`IsSaturated`, `saturationSet`, `saturationNumber`)**:
   maximal `F`-free hypergraphs (`isSaturated_iff_maximal_not_embeds`), greedy saturation extension
   (`exists_subset_isSaturated_of_not_embeds`), attainment
   (`exists_isSaturated_card_edges_eq_saturationNumber`), complete-hypergraph collapse
   (`isSaturated_iff_eq_complete_of_forall_not_embeds`, `saturationNumber_eq_choose_of_lt`), Turán
   and binomial bounds (`saturationNumber_le_singleTuranNumber`, `saturationNumber_le_choose`,
   `saturationNumber_complete_self`), and isomorphism and active-core invariance
   (`Iso.isSaturated_iff`, `IsSaturated.congr_right`, `saturationNumber_congr`,
   `saturationNumber_activeCore_eq_of_le`).
2. **Overlapping cycles and loose cycles (`overlappingCycle`, `looseCycle`)**:
   cyclic arc edges `overlappingCycleEdge`, nonemptiness and exact edge counts
   (`edges_overlappingCycle_nonempty`, `card_edges_overlappingCycle`, `edges_looseCycle_nonempty`,
   `card_edges_looseCycle`), linearity of loose cycles (`looseCycle_isLinear`), and coincidence of
   `(k - 1)`-overlapping cycles with tight cycles (`overlappingCycleIsoTightCycle`).
3. **Structural characterizations of `C_3^{(3)}` (`looseCycle 3 3`)**:
   six-vertex realization (`looseCycle_three_three_embeds_iff_six_vertices`), three-edge
   pairwise-intersection characterization (`looseCycle_three_three_embeds_iff_three_edges`), and
   external `2`-link edge-insertion criterion (`looseCycle_three_three_embeds_insertEdge_iff`).
4. **Constructions and non-vacuity witnesses**:
   `k = 3` star saturation (`starCenter`, `saturationNumber_looseCycle_three_three_le_choose`), the
   `6`-edge `3 × 3` grid construction on `9` vertices (`gridThreeThree`,
   `saturationNumber_looseCycle_three_three_nine_le_six`), small evaluations on `Fin 3` and `Fin 5`,
   non-saturation of empty and complete hypergraphs on `Fin 6`, and an isolated-vertex separation
   witness for active-core invariance.

## Main declarations

- `TauCeti.UniformHypergraph.IsSaturated`, `saturationSet`, `saturationNumber`,
  `exists_subset_isSaturated_of_not_embeds`, `exists_isSaturated_card_edges_eq_saturationNumber`,
  `saturationNumber_le_singleTuranNumber`, `saturationNumber_congr`,
  `saturationNumber_activeCore_eq_of_le`
- `TauCeti.UniformHypergraph.overlappingCycleEdge`, `overlappingCycle`, `looseCycle`,
  `card_edges_overlappingCycle`, `card_edges_looseCycle`, `looseCycle_isLinear`,
  `overlappingCycleIsoTightCycle`
- `TauCeti.UniformHypergraph.looseCycle_three_three_embeds_iff_six_vertices`,
  `looseCycle_three_three_embeds_iff_three_edges`,
  `looseCycle_three_three_embeds_insertEdge_iff`
- `TauCeti.UniformHypergraph.starCenter`, `gridThreeThree`,
  `saturationNumber_looseCycle_three_three_le_choose`,
  `saturationNumber_looseCycle_three_three_nine_le_six`,
  `exists_nontrivial_saturation_witnesses`

## References

* Sean English, Alexandr Kostochka, Dara Zirlin, *Saturation for the $3$-uniform loose
  $3$-cycle*, arXiv:2202.07149 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Single-Hypergraph Saturation and Saturation Numbers -/

section Saturation

/-- A `k`-uniform hypergraph `H` on `V` is **`F`-saturated** if `F` does not embed into `H` and
inserting any missing `k`-element hyperedge `e ∉ H.edges` creates an embedded copy of `F`. -/
def IsSaturated {k : ℕ} {U V : Type*} [DecidableEq V] (H : UniformHypergraph k V)
    (F : UniformHypergraph k U) : Prop :=
  ¬ F.Embeds H ∧ ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → F.Embeds (H.insertEdge e he)

/-- Definitional unfolding of `H.IsSaturated F`. -/
lemma isSaturated_def {k : ℕ} {U V : Type*} [DecidableEq V] (H : UniformHypergraph k V)
    (F : UniformHypergraph k U) :
    H.IsSaturated F = (¬ F.Embeds H ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → F.Embeds (H.insertEdge e he)) := by
  rfl

/-- Characterization of `H.IsSaturated F`. -/
lemma isSaturated_iff {k : ℕ} {U V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U} :
    H.IsSaturated F ↔ ¬ F.Embeds H ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → F.Embeds (H.insertEdge e he) := by
  rfl

/-- An `F`-saturated hypergraph does not admit an embedding of `F`. -/
lemma IsSaturated.not_embeds {k : ℕ} {U V : Type*} [DecidableEq V] {H : UniformHypergraph k V}
    {F : UniformHypergraph k U} (h : H.IsSaturated F) : ¬ F.Embeds H := h.1

/-- Inserting a missing `k`-element hyperedge into an `F`-saturated hypergraph creates an embedding
of `F`. -/
lemma IsSaturated.embeds_insertEdge {k : ℕ} {U V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U} (h : H.IsSaturated F)
    {e : Finset V} (he : #e = k) (hnot : e ∉ H.edges) : F.Embeds (H.insertEdge e he) :=
  h.2 e he hnot

/-- Any embedding `F.Embeds H` yields `#F.edges ≤ #H.edges`. -/
theorem card_edges_le_of_embeds {k : ℕ} {U V : Type*} [DecidableEq V] {F : UniformHypergraph k U}
    {H : UniformHypergraph k V} (h : F.Embeds H) : #F.edges ≤ #H.edges := by
  classical
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hinj : Set.InjOn (Finset.image f) F.edges := fun e₁ _ e₂ _ hEq ↦ by
    ext x
    have hx := Finset.ext_iff.mp hEq (f x)
    simpa [hfinj.eq_iff] using hx
  calc #F.edges = #(F.edges.image (Finset.image f)) := (card_image_of_injOn hinj).symm
    _ ≤ #H.edges := card_le_card fun _ he ↦ by
        rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
        exact (isHom_iff.mp hfhom) e₀ he₀

/-- An `F`-saturated hypergraph is edge-maximal among `F`-free hypergraphs on `V`. -/
theorem isSaturated_iff_maximal_not_embeds {k : ℕ} {U V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U} :
    H.IsSaturated F ↔
      ¬ F.Embeds H ∧ ∀ H' : UniformHypergraph k V, H.edges ⊂ H'.edges → F.Embeds H' := by
  refine ⟨fun h ↦ ⟨h.not_embeds, fun H' hssub ↦ ?_⟩, fun ⟨hfree, hmax⟩ ↦ ⟨hfree, fun e he hn ↦ ?_⟩⟩
  · rcases Finset.exists_of_ssubset hssub with ⟨e, heH', hnot⟩
    have he : #e = k := H'.edge_card e heH'
    rcases embeds_iff.mp (h.embeds_insertEdge he hnot) with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, hfhom.mono_right fun g hg ↦ ?_⟩⟩
    rw [mem_insertEdge_edges_iff] at hg
    rcases hg with rfl | hgH
    · exact heH'
    · exact hssub.subset hgH
  · refine hmax (H.insertEdge e he) ?_
    rw [edges_insertEdge]
    exact ssubset_insert hn

/-- **Greedy saturation extension**: every `F`-free `k`-uniform hypergraph `H₀` on a finite vertex
type `V` extends to a spanning `F`-saturated `k`-uniform hypergraph `H` on `V`. -/
theorem exists_subset_isSaturated_of_not_embeds {k : ℕ} {U V : Type*} [Finite V] [DecidableEq V]
    {H₀ : UniformHypergraph k V} {F : UniformHypergraph k U} (hfree : ¬ F.Embeds H₀) :
    ∃ H : UniformHypergraph k V, H₀.edges ⊆ H.edges ∧ H.IsSaturated F := by
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ m (H : UniformHypergraph k V), (Fintype.card V).choose k - #H.edges = m →
      ¬ F.Embeds H → ∃ H' : UniformHypergraph k V, H.edges ⊆ H'.edges ∧ H'.IsSaturated F from
    this _ H₀ rfl hfree
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hm hHfree
    by_cases hsat : ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → F.Embeds (H.insertEdge e he)
    · exact ⟨H, Subset.rfl, hHfree, hsat⟩
    · push Not at hsat
      rcases hsat with ⟨e, he, hnot, hfree'⟩
      have hcard' := card_edges_insertEdge_of_notMem (H := H) he hnot
      have hle' := (H.insertEdge e he).card_edges_le
      rcases ih _ (by omega) (H.insertEdge e he) rfl hfree' with ⟨H', hsub', hsat'⟩
      exact ⟨H', (edges_subset_insertEdge H e he).trans hsub', hsat'⟩

private lemma not_embeds_empty_of_edges_nonempty {k : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph k U} (hne : F.edges.Nonempty) : ¬ F.Embeds (empty k V) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases hne with ⟨e, he⟩
  have himg := (isEmbed_iff.mp hf).2.image_mem he
  rw [edges_empty] at himg
  exact notMem_empty _ himg

/-- Whenever `F` has at least one hyperedge, there exists an `F`-saturated `k`-uniform hypergraph
on any finite vertex type `V`. -/
theorem exists_isSaturated_of_edges_nonempty {k : ℕ} {U V : Type*} [Finite V] [DecidableEq V]
    {F : UniformHypergraph k U} (hne : F.edges.Nonempty) :
    ∃ H : UniformHypergraph k V, H.IsSaturated F :=
  let ⟨H, _, hsat⟩ :=
    exists_subset_isSaturated_of_not_embeds (not_embeds_empty_of_edges_nonempty hne)
  ⟨H, hsat⟩

/-- If no `k`-uniform hypergraph on `V` embeds `F`, then `H` is `F`-saturated iff
`H = complete k V`. -/
theorem isSaturated_iff_eq_complete_of_forall_not_embeds {k : ℕ} {U V : Type*} [Fintype V]
    [DecidableEq V] {F : UniformHypergraph k U}
    (hno : ∀ H' : UniformHypergraph k V, ¬ F.Embeds H') {H : UniformHypergraph k V} :
    H.IsSaturated F ↔ H = complete k V := by
  refine ⟨fun h ↦ UniformHypergraph.ext (Subset.antisymm (fun e he ↦ ?_) (fun e he ↦ ?_)),
    fun hEq ↦ hEq ▸ ⟨hno (complete k V), fun e he hnot ↦
      absurd (mem_edges_complete.mpr he) hnot⟩⟩
  · exact mem_edges_complete.mpr (H.edge_card e he)
  · by_contra hnot
    exact hno (H.insertEdge e (mem_edges_complete.mp he))
      (h.embeds_insertEdge (mem_edges_complete.mp he) hnot)

/-- The set of hyperedge counts of `F`-saturated `k`-uniform hypergraphs on `Fin n`. -/
def saturationSet {k : ℕ} {U : Type*} (F : UniformHypergraph k U) (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsSaturated F ∧ #H.edges = m}

/-- Definitional unfolding of `F.saturationSet n`. -/
lemma saturationSet_def {k : ℕ} {U : Type*} (F : UniformHypergraph k U) (n : ℕ) :
    F.saturationSet n =
      {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsSaturated F ∧ #H.edges = m} := by
  rfl

/-- Membership characterization for `F.saturationSet n`. -/
lemma mem_saturationSet_iff {k : ℕ} {U : Type*} {F : UniformHypergraph k U}
    {n m : ℕ} :
    m ∈ F.saturationSet n ↔
      ∃ H : UniformHypergraph k (Fin n), H.IsSaturated F ∧ #H.edges = m := by
  rfl

/-- The **saturation number** $\mathrm{sat}_k(n, F)$: the minimum number of hyperedges in an
`F`-saturated `k`-uniform hypergraph on `Fin n` (taking the `ℕ`-infimum `0` when the saturation
set is empty). -/
noncomputable def saturationNumber {k : ℕ} {U : Type*} (F : UniformHypergraph k U) (n : ℕ) : ℕ :=
  sInf (F.saturationSet n)

/-- Definitional unfolding of `F.saturationNumber n`. -/
lemma saturationNumber_def {k : ℕ} {U : Type*} (F : UniformHypergraph k U) (n : ℕ) :
    F.saturationNumber n = sInf (F.saturationSet n) := by
  rfl

/-- Whenever `F.edges.Nonempty`, `F.saturationSet n` is nonempty for every `n : ℕ`. -/
theorem saturationSet_nonempty {k : ℕ} {U : Type*} {F : UniformHypergraph k U}
    (hne : F.edges.Nonempty) (n : ℕ) : (F.saturationSet n).Nonempty :=
  let ⟨H, hsat⟩ := exists_isSaturated_of_edges_nonempty (V := Fin n) hne
  ⟨#H.edges, H, hsat, rfl⟩

/-- Whenever `F.edges.Nonempty`, `F.saturationNumber n` belongs to `F.saturationSet n`. -/
theorem saturationNumber_mem_saturationSet {k : ℕ} {U : Type*} {F : UniformHypergraph k U}
    (hne : F.edges.Nonempty) (n : ℕ) : F.saturationNumber n ∈ F.saturationSet n :=
  Nat.sInf_mem (saturationSet_nonempty hne n)

/-- Whenever `F.edges.Nonempty`, `F.saturationNumber n` is attained by an actual `F`-saturated
`k`-uniform hypergraph on `Fin n`. -/
theorem exists_isSaturated_card_edges_eq_saturationNumber {k : ℕ} {U : Type*}
    {F : UniformHypergraph k U} (hne : F.edges.Nonempty) (n : ℕ) :
    ∃ H : UniformHypergraph k (Fin n), H.IsSaturated F ∧ #H.edges = F.saturationNumber n :=
  saturationNumber_mem_saturationSet hne n

/-- Every `F`-saturated `k`-uniform hypergraph on `Fin n` upper-bounds `F.saturationNumber n`. -/
lemma saturationNumber_le_of_isSaturated {k : ℕ} {U : Type*} {F : UniformHypergraph k U}
    {n : ℕ} {H : UniformHypergraph k (Fin n)} (h : H.IsSaturated F) :
    F.saturationNumber n ≤ #H.edges :=
  Nat.sInf_le ⟨H, h, rfl⟩

/-- Lower-bound characterization for `F.saturationNumber n` when `F.edges.Nonempty`. -/
theorem le_saturationNumber_iff {k : ℕ} {U : Type*} {F : UniformHypergraph k U}
    (hne : F.edges.Nonempty) {n m : ℕ} :
    m ≤ F.saturationNumber n ↔ ∀ H : UniformHypergraph k (Fin n), H.IsSaturated F → m ≤ #H.edges :=
  ⟨fun h _ hsat ↦ h.trans (saturationNumber_le_of_isSaturated hsat), fun hall ↦ by
    rcases exists_isSaturated_card_edges_eq_saturationNumber hne n with ⟨H, hsat, hc⟩
    exact hc ▸ hall H hsat⟩

private lemma embeds_congr_left_mp {k : ℕ} {A B V : Type*} [DecidableEq V]
    {FA : UniformHypergraph k A} {FB : UniformHypergraph k B} {H : UniformHypergraph k V}
    (ψ : FA.Iso FB) (hA : FA.Embeds H) : FB.Embeds H := by
  rcases embeds_iff.mp hA with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine embeds_iff.mpr ⟨f ∘ ψ.symm, isEmbed_iff.mpr
    ⟨hfinj.comp ψ.symm.toEquiv.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have heA : e.map ψ.symm.toEquiv.toEmbedding ∈ FA.edges := ψ.symm.map_mem_edges_iff.mpr he
  have himg : e.image (f ∘ ψ.symm) = (e.map ψ.symm.toEquiv.toEmbedding).image f := by
    ext v
    simp only [mem_image, mem_map, Equiv.coe_toEmbedding, Function.comp_apply,
      ← Iso.coe_toEquiv]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ ⟨ψ.symm a, ⟨a, ha, rfl⟩, hfa⟩,
      fun ⟨b, ⟨a, ha, hab⟩, hfb⟩ ↦ ⟨a, ha, hab ▸ hfb⟩⟩
  rw [himg]
  exact (isHom_iff.mp hfhom) _ heA

/-- Left isomorphism invariance of `Embeds`. -/
theorem Iso.embeds_iff_left {k : ℕ} {U₁ U₂ V : Type*} [DecidableEq V]
    {F₁ : UniformHypergraph k U₁} {F₂ : UniformHypergraph k U₂} {H : UniformHypergraph k V}
    (φ : F₁.Iso F₂) : F₁.Embeds H ↔ F₂.Embeds H :=
  ⟨embeds_congr_left_mp φ, embeds_congr_left_mp φ.symm⟩

/-- Right isomorphism invariance of `Embeds`. -/
theorem Iso.embeds_iff_right {k : ℕ} {U V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {F : UniformHypergraph k U} {H₁ : UniformHypergraph k V₁} {H₂ : UniformHypergraph k V₂}
    (φ : H₁.Iso H₂) : F.Embeds H₁ ↔ F.Embeds H₂ :=
  ⟨fun h ↦ let ⟨f, hf⟩ := embeds_iff.mp h; embeds_iff.mpr ⟨φ ∘ f, φ.isInducedEmbed.isEmbed.comp hf⟩,
   fun h ↦ let ⟨f, hf⟩ := embeds_iff.mp h
     embeds_iff.mpr ⟨φ.symm ∘ f, φ.symm.isInducedEmbed.isEmbed.comp hf⟩⟩

private def Iso.insertEdgeIso {k : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph k V₁} {H₂ : UniformHypergraph k V₂} (φ : H₁.Iso H₂)
    (e : Finset V₁) (he : #e = k) :
    (H₁.insertEdge e he).Iso
      (H₂.insertEdge (e.map φ.toEquiv.toEmbedding) (by simpa using he)) where
  toEquiv := φ.toEquiv
  mem_edges_iff f hf := by
    simp only [mem_insertEdge_edges_iff]
    exact or_congr (Finset.map_injective φ.toEquiv.toEmbedding).eq_iff.symm (φ.mem_edges_iff hf)

private lemma iso_isSaturated_mp {k : ℕ} {U A B : Type*} [DecidableEq A] [DecidableEq B]
    {HA : UniformHypergraph k A} {HB : UniformHypergraph k B} {F : UniformHypergraph k U}
    (ψ : HA.Iso HB) (hsat : HA.IsSaturated F) : HB.IsSaturated F := by
  refine ⟨fun h ↦ hsat.not_embeds (ψ.embeds_iff_right.mpr h), fun e he hnot ↦ ?_⟩
  let e₀ : Finset A := e.map ψ.symm.toEquiv.toEmbedding
  have he₀ : #e₀ = k := by simpa [e₀] using he
  have hnot₀ : e₀ ∉ HA.edges := fun hmem ↦ hnot (ψ.symm.map_mem_edges_iff.mp hmem)
  have hmap : e₀.map ψ.toEquiv.toEmbedding = e := by
    simp only [e₀, Iso.symm_toEquiv]; ext v; simp
  have hC := ((ψ.insertEdgeIso e₀ he₀).embeds_iff_right).mp (hsat.embeds_insertEdge he₀ hnot₀)
  have hEq : HB.insertEdge (e₀.map ψ.toEquiv.toEmbedding) (by simpa using he₀) =
      HB.insertEdge e he := UniformHypergraph.ext (by simp [hmap])
  rwa [hEq] at hC

/-- Host hypergraph isomorphisms preserve `IsSaturated`. -/
theorem Iso.isSaturated_iff {k : ℕ} {U V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph k V₁} {H₂ : UniformHypergraph k V₂} (φ : H₁.Iso H₂)
    {F : UniformHypergraph k U} : H₁.IsSaturated F ↔ H₂.IsSaturated F :=
  ⟨iso_isSaturated_mp φ, iso_isSaturated_mp φ.symm⟩

/-- Pattern hypergraph isomorphisms preserve `IsSaturated`. -/
theorem isSaturated_congr_right {k : ℕ} {U₁ U₂ V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {F₁ : UniformHypergraph k U₁} {F₂ : UniformHypergraph k U₂}
    (hiso : F₁.IsIso F₂) : H.IsSaturated F₁ ↔ H.IsSaturated F₂ := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  simp only [isSaturated_iff]
  exact and_congr (not_congr φ.embeds_iff_left)
    (forall₃_congr fun _ _ _ ↦ φ.embeds_iff_left)

/-- Pattern isomorphism transport in dot-notation on `IsSaturated`. -/
theorem IsSaturated.congr_right {k : ℕ} {U₁ U₂ V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {F₁ : UniformHypergraph k U₁} {F₂ : UniformHypergraph k U₂}
    (h : H.IsSaturated F₁) (hiso : F₁.IsIso F₂) : H.IsSaturated F₂ :=
  (isSaturated_congr_right hiso).mp h

/-- Isomorphic pattern hypergraphs have the same saturation number. -/
theorem saturationNumber_congr {k : ℕ} {U₁ U₂ : Type*}
    {F₁ : UniformHypergraph k U₁} {F₂ : UniformHypergraph k U₂} (hiso : F₁.IsIso F₂) (n : ℕ) :
    F₁.saturationNumber n = F₂.saturationNumber n := by
  rw [saturationNumber_def, saturationNumber_def]
  congr 1; ext m
  simp only [mem_saturationSet_iff]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ isSaturated_congr_right hiso

/-- Any `F`-saturated `k`-uniform hypergraph on a finite type `V` gives
`F.saturationNumber (Fintype.card V) ≤ #H.edges`. -/
theorem saturationNumber_le_card_edges_of_isSaturated {k : ℕ} {U V : Type*} [Fintype V]
    [DecidableEq V] {F : UniformHypergraph k U} {H : UniformHypergraph k V} (h : H.IsSaturated F) :
    F.saturationNumber (Fintype.card V) ≤ #H.edges := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hsat' : (H.mapEquiv φ).IsSaturated F := (H.isoMapEquiv φ).isSaturated_iff.mp h
  simpa [card_edges_mapEquiv] using saturationNumber_le_of_isSaturated hsat'

/-- Whenever `F.edges.Nonempty`, `F.saturationNumber n ≤ F.singleTuranNumber n`. -/
theorem saturationNumber_le_singleTuranNumber {k : ℕ} {U : Type*} [Fintype U]
    {F : UniformHypergraph k U} (hne : F.edges.Nonempty) (n : ℕ) :
    F.saturationNumber n ≤ F.singleTuranNumber n := by
  rcases exists_isSaturated_card_edges_eq_saturationNumber hne n with ⟨H, hsat, hcard⟩
  exact hcard ▸ card_edges_le_singleTuranNumber hsat.not_embeds

/-- Whenever `F.edges.Nonempty`, `F.saturationNumber n ≤ n.choose k`. -/
theorem saturationNumber_le_choose {k : ℕ} {U : Type*} {F : UniformHypergraph k U}
    (hne : F.edges.Nonempty) (n : ℕ) : F.saturationNumber n ≤ n.choose k := by
  rcases exists_isSaturated_card_edges_eq_saturationNumber hne n with ⟨H, _, hcard⟩
  exact hcard ▸ by simpa using H.card_edges_le

/-- For every `k, n : ℕ`, the single-edge hypergraph `complete k (Fin k)` has saturation number
`0` on `Fin n`. -/
theorem saturationNumber_complete_self (k n : ℕ) :
    (complete k (Fin k)).saturationNumber n = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hne : (complete k (Fin k)).edges.Nonempty := ⟨univ, mem_edges_complete.mpr (card_fin k)⟩
  have hsat : (empty k (Fin n)).IsSaturated (complete k (Fin k)) := by
    refine ⟨not_embeds_empty_of_edges_nonempty hne, fun e he _ ↦ ?_⟩
    let φ : Fin k ≃ ↥e := (e.equivFinOfCardEq he).symm
    refine embeds_iff.mpr ⟨fun i ↦ (φ i).val, isEmbed_iff.mpr
      ⟨Subtype.val_injective.comp φ.injective, isHom_iff.mpr fun a ha ↦ ?_⟩⟩
    have hauniv : a = univ := eq_univ_of_card a (by simpa using mem_edges_complete.mp ha)
    have himg : a.image (fun i ↦ (φ i).val) = e := by
      rw [hauniv]
      ext x
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).property, fun hx ↦ ⟨φ.symm ⟨x, hx⟩, by simp⟩⟩
    rw [himg, mem_insertEdge_edges_iff]
    exact Or.inl rfl
  simpa [edges_empty] using saturationNumber_le_of_isSaturated hsat

/-- When `n < k`, every `k`-uniform hypergraph on `Fin n` has `0` edges, so
`F.saturationNumber n = 0`. -/
theorem saturationNumber_eq_zero_of_lt {k : ℕ} {U : Type*} (F : UniformHypergraph k U) {n : ℕ}
    (hn : n < k) : F.saturationNumber n = 0 := by
  by_cases hne : (F.saturationSet n).Nonempty
  · rcases hne with ⟨m, H, hsat, rfl⟩
    have hle : #H.edges ≤ 0 := by
      simpa [Nat.choose_eq_zero_of_lt hn] using H.card_edges_le
    exact Nat.eq_zero_of_le_zero ((saturationNumber_le_of_isSaturated hsat).trans hle)
  · rw [saturationNumber_def, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]

/-- When `n < Fintype.card U`, no hypergraph on `Fin n` embeds `F`, so
`F.saturationNumber n = n.choose k`. -/
theorem saturationNumber_eq_choose_of_lt {k : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph k U) {n : ℕ} (hn : n < Fintype.card U) :
    F.saturationNumber n = n.choose k := by
  have hno : ∀ H : UniformHypergraph k (Fin n), ¬ F.Embeds H := by
    intro H hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hle := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
    rw [Fintype.card_fin] at hle
    omega
  have hset : F.saturationSet n = {n.choose k} := by
    ext m
    simp only [mem_saturationSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hm ↦ ⟨complete k (Fin n),
      (isSaturated_iff_eq_complete_of_forall_not_embeds hno).mpr rfl,
      by simpa [card_edges_complete] using hm.symm⟩⟩
    rintro ⟨H, hsat, rfl⟩
    rw [(isSaturated_iff_eq_complete_of_forall_not_embeds hno).mp hsat, card_edges_complete,
      Fintype.card_fin]
  rw [saturationNumber_def, hset, csInf_singleton]

/-- When `Fintype.card U ≤ n`, passing to the active core `F.activeCore` preserves saturation
on `Fin n`. -/
theorem isSaturated_activeCore_iff_of_card_le {k : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {F : UniformHypergraph k U} {H : UniformHypergraph k V}
    (hcard : Fintype.card U ≤ Fintype.card V) :
    H.IsSaturated F.activeCore ↔ H.IsSaturated F := by
  simp only [isSaturated_iff]
  exact and_congr (not_congr (embeds_iff_activeCore_embeds_of_card_le hcard).symm)
    (forall₃_congr fun _ _ _ ↦ (embeds_iff_activeCore_embeds_of_card_le hcard).symm)

/-- When `Fintype.card U ≤ n`, `F.activeCore.saturationNumber n = F.saturationNumber n`. -/
theorem saturationNumber_activeCore_eq_of_le {k : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph k U) {n : ℕ} (hn : Fintype.card U ≤ n) :
    F.activeCore.saturationNumber n = F.saturationNumber n := by
  rw [saturationNumber_def, saturationNumber_def]
  congr 1; ext m
  simp only [mem_saturationSet_iff]
  exact exists_congr fun H ↦ and_congr_left fun _ ↦
    isSaturated_activeCore_iff_of_card_le (by simpa using hn)

/-- If `F` has no isolated vertices (`F.activeVertices = univ`) and `#F.activeVertices ≤ n`, then
`F.activeCore.saturationNumber n = F.saturationNumber n`. -/
theorem saturationNumber_activeCore_eq_of_activeVertices_eq_univ {k : ℕ} {U : Type*} [Fintype U]
    [DecidableEq U] {F : UniformHypergraph k U} (hact : F.activeVertices = univ) {n : ℕ}
    (hn : #F.activeVertices ≤ n) :
    F.activeCore.saturationNumber n = F.saturationNumber n :=
  saturationNumber_activeCore_eq_of_le F (by simpa [hact] using hn)

end Saturation

/-! ### 2. Overlapping Cycles and Loose Cycles -/

section OverlappingLooseCycles

/-- The `i`-th hyperedge of the `k`-uniform `r`-overlapping cycle on `l` hyperedges, realized as a
length-`k` cyclic arc starting at `(k - r) * i` modulo `l * (k - r)` (or `∅` when
`l * (k - r) = 0`). -/
def overlappingCycleEdge (k r l i : ℕ) : Finset (Fin (l * (k - r))) :=
  if h : 0 < l * (k - r) then
    cyclicArcFinset (l * (k - r)) k ⟨((k - r) * i) % (l * (k - r)), Nat.mod_lt _ h⟩
  else ∅

/-- Definitional unfolding of `overlappingCycleEdge k r l i`. -/
lemma overlappingCycleEdge_def (k r l i : ℕ) :
    overlappingCycleEdge k r l i =
      if h : 0 < l * (k - r) then
        cyclicArcFinset (l * (k - r)) k ⟨((k - r) * i) % (l * (k - r)), Nat.mod_lt _ h⟩
      else ∅ := by
  rfl

/-- Membership characterization for `overlappingCycleEdge k r l i`. -/
lemma mem_overlappingCycleEdge_iff {k r l i : ℕ} {x : Fin (l * (k - r))} :
    x ∈ overlappingCycleEdge k r l i ↔ ∃ j < k, ((k - r) * i + j) % (l * (k - r)) = x.val := by
  have hpos : 0 < l * (k - r) := Fin.pos x
  rw [overlappingCycleEdge_def]
  split_ifs
  rw [mem_cyclicArcFinset_iff]
  simp only [Nat.mod_add_mod]

/-- Whenever `k ≤ l * (k - r)`, each `overlappingCycleEdge k r l i` has cardinality `k`. -/
theorem card_overlappingCycleEdge {k r l : ℕ} (hkl : k ≤ l * (k - r)) (i : ℕ) :
    #(overlappingCycleEdge k r l i) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [overlappingCycleEdge_def]
    split_ifs <;> simp
  · have hpos : 0 < l * (k - r) := lt_of_lt_of_le hk hkl
    rw [overlappingCycleEdge_def]
    split_ifs
    exact card_cyclicArcFinset hkl _

/-- The **`k`-uniform `r`-overlapping cycle** $C_l^{(k, r)}$ on `Fin (l * (k - r))` with `l`
cyclic hyperedges when `k ≤ l * (k - r)` (and empty otherwise). -/
def overlappingCycle (k r l : ℕ) : UniformHypergraph k (Fin (l * (k - r))) where
  edges := if k ≤ l * (k - r) then (range l).image (overlappingCycleEdge k r l) else ∅
  edge_card e he := by
    split_ifs at he with hkl
    · rcases mem_image.mp he with ⟨i, _, rfl⟩
      exact card_overlappingCycleEdge hkl i
    · exact absurd he (notMem_empty e)

/-- Definitional unfolding of `overlappingCycle k r l`. -/
lemma overlappingCycle_def (k r l : ℕ) :
    overlappingCycle k r l =
      ⟨if k ≤ l * (k - r) then (range l).image (overlappingCycleEdge k r l) else ∅,
        fun e he ↦ by
          split_ifs at he with hkl
          · rcases mem_image.mp he with ⟨i, _, rfl⟩
            exact card_overlappingCycleEdge hkl i
          · exact absurd he (notMem_empty e)⟩ := by
  rfl

/-- The hyperedge finset of `overlappingCycle k r l`. -/
lemma edges_overlappingCycle (k r l : ℕ) :
    (overlappingCycle k r l).edges =
      if k ≤ l * (k - r) then (range l).image (overlappingCycleEdge k r l) else ∅ := by
  rfl

/-- Membership characterization for `(overlappingCycle k r l).edges`. -/
lemma mem_overlappingCycle_edges_iff {k r l : ℕ}
    {e : Finset (Fin (l * (k - r)))} :
    e ∈ (overlappingCycle k r l).edges ↔
      k ≤ l * (k - r) ∧ ∃ i < l, e = overlappingCycleEdge k r l i := by
  rw [edges_overlappingCycle]
  split_ifs with hkl
  · simp only [mem_image, mem_range, hkl, true_and]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨i, hi, hEq.symm⟩, fun ⟨i, hi, hEq⟩ ↦ ⟨i, hi, hEq.symm⟩⟩
  · simp [hkl]

/-- When `l * (k - r) < k`, `overlappingCycle k r l` is the empty hypergraph. -/
lemma overlappingCycle_eq_empty_of_lt {k r l : ℕ} (hlt : l * (k - r) < k) :
    overlappingCycle k r l = empty k (Fin (l * (k - r))) := by
  ext e
  simp [mem_overlappingCycle_edges_iff, not_le.mpr hlt]

/-- Whenever `1 ≤ l` and `k ≤ l * (k - r)`, `(overlappingCycle k r l).edges` is nonempty. -/
theorem edges_overlappingCycle_nonempty {k r l : ℕ} (hl : 1 ≤ l) (hkl : k ≤ l * (k - r)) :
    (overlappingCycle k r l).edges.Nonempty :=
  ⟨overlappingCycleEdge k r l 0, mem_overlappingCycle_edges_iff.mpr ⟨hkl, 0, hl, rfl⟩⟩

/-- Whenever `k < l * (k - r)`, `overlappingCycleEdge k r l` is injective on `range l`. -/
theorem overlappingCycleEdge_injOn {k r l : ℕ} (hlt : k < l * (k - r)) :
    Set.InjOn (overlappingCycleEdge k r l) (range l) := by
  have hpos : 0 < l * (k - r) := Nat.zero_lt_of_lt hlt
  have hd : 1 ≤ k - r := by
    by_contra h0
    have hz : k - r = 0 := by omega
    rw [hz, Nat.mul_zero] at hlt
    omega
  have hkpos : 1 ≤ k := by omega
  intro i₁ hi₁ i₂ hi₂ hEq
  rw [mem_coe, mem_range] at hi₁ hi₂
  have hEq' :
      cyclicArcFinset (l * (k - r)) k ⟨((k - r) * i₁) % (l * (k - r)), Nat.mod_lt _ hpos⟩ =
      cyclicArcFinset (l * (k - r)) k ⟨((k - r) * i₂) % (l * (k - r)), Nat.mod_lt _ hpos⟩ := by
    simpa [overlappingCycleEdge_def, hpos] using hEq
  have hfin := congrArg Fin.val (cyclicArcFinset_injective hkpos hlt hEq')
  dsimp only at hfin
  have hb₁ : (k - r) * i₁ < l * (k - r) := by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hi₁ hd
  have hb₂ : (k - r) * i₂ < l * (k - r) := by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hi₂ hd
  rw [Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hfin
  exact Nat.eq_of_mul_eq_mul_left hd hfin

/-- Whenever `k < l * (k - r)`, `overlappingCycle k r l` has exactly `l` distinct hyperedges. -/
theorem card_edges_overlappingCycle {k r l : ℕ} (hlt : k < l * (k - r)) :
    #(overlappingCycle k r l).edges = l := by
  rw [edges_overlappingCycle]
  split_ifs with h
  · rw [card_image_of_injOn (overlappingCycleEdge_injOn hlt), card_range]
  · exact absurd hlt.le h

/-- Whenever `1 ≤ k` and `k ≤ l`, the `(k - 1)`-overlapping cycle `overlappingCycle k (k - 1) l`
is isomorphic to the tight cycle `tightCycle k l hk`. -/
def overlappingCycleIsoTightCycle {k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ l) :
    (overlappingCycle k (k - 1) l).Iso (tightCycle k l hk) where
  toEquiv := finCongr (by rw [show k - (k - 1) = 1 by omega, mul_one])
  mem_edges_iff e _ := by
    have hm : l * (k - (k - 1)) = l := by rw [show k - (k - 1) = 1 by omega, mul_one]
    have hkl : k ≤ l * (k - (k - 1)) := by simpa [hm] using hk
    have hpos : 0 < l * (k - (k - 1)) := by omega
    rw [mem_overlappingCycle_edges_iff, mem_tightCycle_edges_iff]
    constructor
    · rintro ⟨_, i, hi, rfl⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      ext y
      simp only [mem_map, mem_overlappingCycleEdge_iff, Equiv.coe_toEmbedding, finCongr_apply,
        mem_cyclicArcFinset_iff]
      constructor
      · rintro ⟨x, ⟨j, hj, hx⟩, hxy⟩
        have hval : x.val = y.val := by simpa using congrArg Fin.val hxy
        refine ⟨j, hj, ?_⟩
        rw [← hval]; simpa [hm, show k - (k - 1) = 1 by omega] using hx
      · rintro ⟨j, hj, hy⟩
        refine ⟨⟨(1 * i + j) % (l * (k - (k - 1))), Nat.mod_lt _ hpos⟩, ⟨j, hj, ?_⟩, ?_⟩
        · simp [show k - (k - 1) = 1 by omega]
        · exact Fin.ext (by simpa [hm] using hy)
    · rintro ⟨i, himg⟩
      refine ⟨hkl, i.val, i.isLt, ?_⟩
      ext x
      have hx_iff : x.cast hm ∈ e.map (finCongr hm).toEmbedding ↔
          x.cast hm ∈ cyclicArcFinset l k i := by rw [himg]
      simp only [mem_map, Equiv.coe_toEmbedding, finCongr_apply, Fin.cast_inj, exists_eq_right,
        mem_cyclicArcFinset_iff, Fin.val_cast] at hx_iff
      rw [hx_iff, mem_overlappingCycleEdge_iff]
      simp [show k - (k - 1) = 1 by omega]

/-- For `1 ≤ k` and `k ≤ l`, `overlappingCycle k (k - 1) l` and `tightCycle k l hk` are
isomorphic. -/
theorem isIso_tightCycle {k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ l) :
    (overlappingCycle k (k - 1) l).IsIso (tightCycle k l hk) :=
  isIso_iff.mpr ⟨overlappingCycleIsoTightCycle hk1 hk⟩

/-- The **`k`-uniform loose cycle** $C_l^{(k)}$ on `l` hyperedges, defined as the `1`-overlapping
cycle `overlappingCycle k 1 l` on `Fin (l * (k - 1))`. -/
def looseCycle (k l : ℕ) : UniformHypergraph k (Fin (l * (k - 1))) := overlappingCycle k 1 l

/-- Definitional unfolding of `looseCycle k l`. -/
lemma looseCycle_def (k l : ℕ) : looseCycle k l = overlappingCycle k 1 l := by rfl

/-- Membership characterization for `(looseCycle k l).edges`. -/
lemma mem_looseCycle_edges_iff {k l : ℕ} {e : Finset (Fin (l * (k - 1)))} :
    e ∈ (looseCycle k l).edges ↔
      k ≤ l * (k - 1) ∧ ∃ i < l, e = overlappingCycleEdge k 1 l i := by
  rw [looseCycle_def, mem_overlappingCycle_edges_iff]

/-- Whenever `2 ≤ k` and `2 ≤ l`, `(looseCycle k l).edges` is nonempty. -/
theorem edges_looseCycle_nonempty {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    (looseCycle k l).edges.Nonempty := by
  have h1 : 1 ≤ k - 1 := by omega
  have h2 : 2 * (k - 1) ≤ l * (k - 1) := Nat.mul_le_mul_right _ hl
  have h3 : k ≤ 2 * (k - 1) := by omega
  exact edges_overlappingCycle_nonempty (by omega) (h3.trans h2)

/-- Whenever `2 ≤ k` and `3 ≤ l`, `looseCycle k l` has exactly `l` hyperedges. -/
theorem card_edges_looseCycle {k l : ℕ} (hk : 2 ≤ k) (hl : 3 ≤ l) :
    #(looseCycle k l).edges = l := by
  have h1 : 1 ≤ k - 1 := by omega
  have h2 : 3 * (k - 1) ≤ l * (k - 1) := Nat.mul_le_mul_right _ hl
  have h3 : k < 3 * (k - 1) := by omega
  exact card_edges_overlappingCycle (h3.trans_le h2)

/-- The canonical `3`-uniform loose triangle `looseCycle 3 3` has at least one hyperedge. -/
theorem edges_looseCycle_three_three_nonempty : (looseCycle 3 3).edges.Nonempty :=
  edges_looseCycle_nonempty (by decide) (by decide)

private lemma eq_of_add_mod_eq_local {m a b c : ℕ} (hb : b < m) (hc : c < m)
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

private lemma looseCycle_inter_val_eq {k l i₁ i₂ : ℕ} (hk : 2 ≤ k) (hl : 3 ≤ l)
    (hi₁ : i₁ < i₂) (hi₂ : i₂ < l) {x : Fin (l * (k - 1))}
    (hx₁ : x ∈ overlappingCycleEdge k 1 l i₁) (hx₂ : x ∈ overlappingCycleEdge k 1 l i₂) :
    (i₂ - i₁ = 1 ∧ x.val = ((k - 1) * i₁ + (k - 1)) % (l * (k - 1))) ∨
      (i₂ - i₁ = l - 1 ∧ x.val = ((k - 1) * i₁) % (l * (k - 1))) := by
  rcases mem_overlappingCycleEdge_iff.mp hx₁ with ⟨j₁, hj₁, h₁⟩
  rcases mem_overlappingCycleEdge_iff.mp hx₂ with ⟨j₂, hj₂, h₂⟩
  let d := k - 1
  let m := l * d
  let Δ := i₂ - i₁
  have hd : 1 ≤ d := by omega
  have hm : 0 < m := Nat.mul_pos (by omega) hd
  have h3m : 3 * d ≤ m := Nat.mul_le_mul_right d hl
  have hjm : j₁ < m := by omega
  have hi₂eq : i₂ = i₁ + Δ := by omega
  have hmod_eq : (d * i₁ + j₁) % m = (d * i₁ + (d * Δ + j₂)) % m := by
    calc (d * i₁ + j₁) % m = x.val := h₁
      _ = (d * i₂ + j₂) % m := h₂.symm
      _ = (d * i₁ + (d * Δ + j₂)) % m := by rw [hi₂eq, Nat.mul_add, Nat.add_assoc]
  rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ Δ) with hΔ1 | hΔgt1
  · have hsum : d * Δ + j₂ < m := by rw [← hΔ1, Nat.mul_one]; omega
    have hj_eq := eq_of_add_mod_eq_local hjm hsum hmod_eq
    have hj : j₁ = d := by rw [← hΔ1, Nat.mul_one] at hj_eq; omega
    exact Or.inl ⟨hΔ1.symm, by rw [← h₁, hj]⟩
  · have hΔle : Δ ≤ l - 1 := by omega
    have h2_le : 2 ≤ Δ := by omega
    have h2d : 2 * d ≤ d * Δ := by
      rw [Nat.mul_comm 2 d]; exact Nat.mul_le_mul_left d h2_le
    rcases Nat.eq_or_lt_of_le hΔle with hΔlast | hΔmid
    · have hm_eq : m = d * (l - 1) + d := by
        calc m = ((l - 1) + 1) * d := by rw [Nat.sub_add_cancel (by omega)]
          _ = (l - 1) * d + d := by rw [Nat.add_mul, Nat.one_mul]
          _ = d * (l - 1) + d := by rw [Nat.mul_comm]
      rcases Nat.lt_or_ge j₂ d with hj₂d | hj₂ge
      · have hsum : d * Δ + j₂ < m := by rw [hΔlast, hm_eq]; omega
        have hj_eq := eq_of_add_mod_eq_local hjm hsum hmod_eq
        omega
      · have hj₂d : j₂ = d := by omega
        have hsum : d * Δ + j₂ = m := by rw [hΔlast, hj₂d, hm_eq]
        have hmod0 : (d * i₁ + j₁) % m = (d * i₁ + 0) % m := by
          rw [hmod_eq, hsum, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.add_zero]
        have hj1 : j₁ = 0 := eq_of_add_mod_eq_local hjm hm hmod0
        exact Or.inr ⟨hΔlast, by rw [← h₁, hj1, Nat.add_zero]⟩
    · exfalso
      have hup : d * Δ + j₂ < m := by
        have hle1 : d * Δ ≤ d * (l - 2) := Nat.mul_le_mul_left d (by omega)
        have hlt1 : d * (l - 2) + d < l * d := by
          calc d * (l - 2) + d = d * (l - 2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = d * (l - 1) := by rw [show l - 2 + 1 = l - 1 by omega]
            _ < d * (l - 1) + d := by omega
            _ = d * ((l - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = l * d := by rw [Nat.sub_add_cancel (by omega), Nat.mul_comm]
        omega
      have hj_eq := eq_of_add_mod_eq_local hjm hup hmod_eq
      omega

/-- In a loose cycle with `2 ≤ k` and `3 ≤ l`, any two distinct edge indices share at most one
vertex. -/
theorem card_inter_looseCycleEdge_le_one {k l i₁ i₂ : ℕ} (hk : 2 ≤ k) (hl : 3 ≤ l)
    (hi₁ : i₁ < l) (hi₂ : i₂ < l) (hne : i₁ ≠ i₂) :
    #(overlappingCycleEdge k 1 l i₁ ∩ overlappingCycleEdge k 1 l i₂) ≤ 1 := by
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · rw [inter_comm]
    exact this hi₂ hi₁ hne.symm (by omega)
  refine card_le_one.mpr fun x hx y hy ↦ Fin.ext ?_
  rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
  rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
  rcases looseCycle_inter_val_eq hk hl hlt hi₂ hx₁ hx₂ with ⟨hΔ, hxEq⟩ | ⟨hΔ, hxEq⟩ <;>
    rcases looseCycle_inter_val_eq hk hl hlt hi₂ hy₁ hy₂ with ⟨hΔ', hyEq⟩ | ⟨hΔ', hyEq⟩
  · exact hxEq.trans hyEq.symm
  · omega
  · omega
  · exact hxEq.trans hyEq.symm

/-- Whenever `2 ≤ k` and `3 ≤ l`, `looseCycle k l` is linear. -/
theorem looseCycle_isLinear {k l : ℕ} (hk : 2 ≤ k) (hl : 3 ≤ l) :
    (looseCycle k l).toHypergraph.IsLinear := by
  rw [Hypergraph.isLinear_def, toHypergraph_edgeSet]
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne x hx y hy
  have hfne : f₁ ≠ f₂ := by rintro rfl; exact hne rfl
  rcases mem_looseCycle_edges_iff.mp hf₁ with ⟨_, i₁, hi₁, rfl⟩
  rcases mem_looseCycle_edges_iff.mp hf₂ with ⟨_, i₂, hi₂, rfl⟩
  have hine : i₁ ≠ i₂ := fun hEq ↦ hfne (congrArg (overlappingCycleEdge k 1 l) hEq)
  have hle := card_inter_looseCycleEdge_le_one hk hl hi₁ hi₂ hine
  exact card_le_one.mp hle x (mem_inter.mpr ⟨hx.1, hx.2⟩) y (mem_inter.mpr ⟨hy.1, hy.2⟩)

/-- The `3`-uniform loose triangle `looseCycle 3 3` is linear. -/
theorem looseCycle_three_three_isLinear : (looseCycle 3 3).toHypergraph.IsLinear :=
  looseCycle_isLinear (by decide) (by decide)

end OverlappingLooseCycles

/-! ### 3. Structural Characterizations of `looseCycle 3 3` -/

section LooseTriangleChar

private lemma overlappingCycleEdge_three_one_three_0 :
    overlappingCycleEdge 3 1 3 0 = ({0, 1, 2} : Finset (Fin 6)) := by
  ext x; rw [mem_overlappingCycleEdge_iff]; fin_cases x <;> decide

private lemma overlappingCycleEdge_three_one_three_1 :
    overlappingCycleEdge 3 1 3 1 = ({2, 3, 4} : Finset (Fin 6)) := by
  ext x; rw [mem_overlappingCycleEdge_iff]; fin_cases x <;> decide

private lemma overlappingCycleEdge_three_one_three_2 :
    overlappingCycleEdge 3 1 3 2 = ({4, 5, 0} : Finset (Fin 6)) := by
  ext x; rw [mem_overlappingCycleEdge_iff]; fin_cases x <;> decide

/-- Explicit hyperedge finset of `looseCycle 3 3`. -/
lemma edges_looseCycle_three_three :
    (looseCycle 3 3).edges = ({({0, 1, 2} : Finset (Fin 6)), {2, 3, 4}, {4, 5, 0}} :
      Finset (Finset (Fin 6))) := by
  ext e
  rw [mem_looseCycle_edges_iff]
  constructor
  · rintro ⟨_, i, hi, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp [overlappingCycleEdge_three_one_three_0]
    · simp [overlappingCycleEdge_three_one_three_1]
    · simp [overlappingCycleEdge_three_one_three_2]
  · intro he
    rcases mem_insert.mp he with rfl | he'
    · exact ⟨by decide, 0, by decide, overlappingCycleEdge_three_one_three_0.symm⟩
    · rcases mem_insert.mp he' with rfl | he''
      · exact ⟨by decide, 1, by decide, overlappingCycleEdge_three_one_three_1.symm⟩
      · rw [mem_singleton.mp he'']
        exact ⟨by decide, 2, by decide, overlappingCycleEdge_three_one_three_2.symm⟩

private lemma card_three_split {V : Type*} [DecidableEq V] {e : Finset V} (he : #e = 3)
    {x y : V} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    ∃ z ∈ e, z ≠ x ∧ z ≠ y ∧ e = {x, y, z} := by
  have hsub : {x, y} ⊆ e := fun w hw ↦ by
    rcases mem_insert.mp hw with rfl | hw'
    · exact hx
    · rw [mem_singleton.mp hw']; exact hy
  have hcard : #(e \ {x, y}) = 1 := by
    rw [card_sdiff_of_subset hsub, he, card_pair hxy]
  rcases card_eq_one.mp hcard with ⟨z, hz⟩
  have hzs : z ∈ e \ {x, y} := hz ▸ mem_singleton_self z
  rcases mem_sdiff.mp hzs with ⟨hze, hzn⟩
  have hzx : z ≠ x := fun h ↦ hzn (by simp [h])
  have hzy : z ≠ y := fun h ↦ hzn (by simp [h])
  refine ⟨z, hze, hzx, hzy, ?_⟩
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · by_cases hwx : w = x
    · simp [hwx]
    · by_cases hwy : w = y
      · simp [hwy]
      · have hw' : w ∈ e \ {x, y} := mem_sdiff.mpr ⟨hw, by simp [hwx, hwy]⟩
        rw [hz, mem_singleton] at hw'
        simp [hw']
  · rcases mem_insert.mp hw with rfl | hw'
    · exact hx
    · rcases mem_insert.mp hw' with rfl | hw''
      · exact hy
      · rw [mem_singleton.mp hw'']; exact hze

private lemma mem_inter_of_card_inter_eq_one {V : Type*} [DecidableEq V] {A B : Finset V}
    (h : #(A ∩ B) = 1) : ∃ v : V, A ∩ B = {v} :=
  card_eq_one.mp h

private lemma pairwise_six_iff {α : Type*} (x y z a b c : α) :
    List.Pairwise (· ≠ ·) [x, y, z, a, b, c] ↔
      (x ≠ y ∧ x ≠ z ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c) ∧
      (y ≠ z ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c) ∧
      (z ≠ a ∧ z ≠ b ∧ z ≠ c) ∧ (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by
  simp [List.pairwise_cons]

/-- **Six-vertex realization of `C_3^{(3)}`**: `looseCycle 3 3` embeds into `H` iff `H` contains
three hyperedges `{x, y, a}`, `{y, z, b}`, `{z, x, c}` on six pairwise distinct vertices
`x, y, z, a, b, c`. -/
theorem looseCycle_three_three_embeds_iff_six_vertices {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} :
    (looseCycle 3 3).Embeds H ↔
      ∃ x y z a b c : V, List.Pairwise (· ≠ ·) [x, y, z, a, b, c] ∧
        ({x, y, a} : Finset V) ∈ H.edges ∧
        ({y, z, b} : Finset V) ∈ H.edges ∧
        ({z, x, c} : Finset V) ∈ H.edges := by
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine ⟨f 0, f 2, f 4, f 1, f 3, f 5, ?_, ?_, ?_, ?_⟩
    · rw [pairwise_six_iff]
      exact ⟨⟨hfinj.ne (by decide), hfinj.ne (by decide), hfinj.ne (by decide),
          hfinj.ne (by decide), hfinj.ne (by decide)⟩,
        ⟨hfinj.ne (by decide), hfinj.ne (by decide), hfinj.ne (by decide),
          hfinj.ne (by decide)⟩,
        ⟨hfinj.ne (by decide), hfinj.ne (by decide), hfinj.ne (by decide)⟩,
        ⟨hfinj.ne (by decide), hfinj.ne (by decide)⟩,
        hfinj.ne (by decide)⟩
    · have h0 : ({0, 1, 2} : Finset (Fin 6)) ∈ (looseCycle 3 3).edges := by
        rw [edges_looseCycle_three_three]; simp
      have himg := (isHom_iff.mp hfhom) _ h0
      rwa [show ({0, 1, 2} : Finset (Fin 6)).image f = {f 0, f 2, f 1} by
        ext v; simp [or_comm]] at himg
    · have h1 : ({2, 3, 4} : Finset (Fin 6)) ∈ (looseCycle 3 3).edges := by
        rw [edges_looseCycle_three_three]; simp
      have himg := (isHom_iff.mp hfhom) _ h1
      rwa [show ({2, 3, 4} : Finset (Fin 6)).image f = {f 2, f 4, f 3} by
        ext v; simp [or_comm]] at himg
    · have h2 : ({4, 5, 0} : Finset (Fin 6)) ∈ (looseCycle 3 3).edges := by
        rw [edges_looseCycle_three_three]; simp
      have himg := (isHom_iff.mp hfhom) _ h2
      rwa [show ({4, 5, 0} : Finset (Fin 6)).image f = {f 4, f 0, f 5} by
        ext v; simp; tauto] at himg
  · rintro ⟨x, y, z, a, b, c, hp, h1, h2, h3⟩
    rw [pairwise_six_iff] at hp
    rcases hp with ⟨⟨hxy, hxz, hxa, hxb, hxc⟩, ⟨hyz, hya, hyb, hyc⟩, ⟨hza, hzb, hzc⟩,
      ⟨hab, hac⟩, hbc⟩
    let f : Fin 6 → V := fun i ↦ match i with
      | 0 => x
      | 1 => a
      | 2 => y
      | 3 => b
      | 4 => z
      | 5 => c
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [edges_looseCycle_three_three] at he
    rcases mem_insert.mp he with rfl | he'
    · have himg : ({0, 1, 2} : Finset (Fin 6)).image f = {x, y, a} := by
        ext v; simp [f, or_comm]
      rwa [himg]
    · rcases mem_insert.mp he' with rfl | he''
      · have himg : ({2, 3, 4} : Finset (Fin 6)).image f = {y, z, b} := by
          ext v; simp [f, or_comm]
        rwa [himg]
      · rw [mem_singleton.mp he'']
        have himg : ({4, 5, 0} : Finset (Fin 6)).image f = {z, x, c} := by
          ext v; simp [f]; tauto
        rwa [himg]

/-- **Three-edge pairwise-intersection characterization of `C_3^{(3)}`**: `looseCycle 3 3` embeds
into `H` iff `H` contains three hyperedges `e₁, e₂, e₃` with pairwise intersection cardinality `1`
and empty triple intersection. -/
theorem looseCycle_three_three_embeds_iff_three_edges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} :
    (looseCycle 3 3).Embeds H ↔
      ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, ∃ e₃ ∈ H.edges,
        #(e₁ ∩ e₂) = 1 ∧ #(e₂ ∩ e₃) = 1 ∧ #(e₃ ∩ e₁) = 1 ∧ e₁ ∩ e₂ ∩ e₃ = ∅ := by
  rw [looseCycle_three_three_embeds_iff_six_vertices]
  constructor
  · rintro ⟨x, y, z, a, b, c, hp, h1, h2, h3⟩
    rw [pairwise_six_iff] at hp
    rcases hp with ⟨⟨hxy, hxz, hxa, hxb, hxc⟩, ⟨hyz, hya, hyb, hyc⟩, ⟨hza, hzb, hzc⟩,
      ⟨hab, hac⟩, hbc⟩
    refine ⟨{x, y, a}, h1, {y, z, b}, h2, {z, x, c}, h3, ?_, ?_, ?_, ?_⟩
    · have : ({x, y, a} : Finset V) ∩ {y, z, b} = {y} := by
        ext v; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩ <;> simp_all [Ne.symm]
        · rintro rfl; simp
      rw [this, card_singleton]
    · have : ({y, z, b} : Finset V) ∩ {z, x, c} = {z} := by
        ext v; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩ <;> simp_all [Ne.symm]
        · rintro rfl; simp
      rw [this, card_singleton]
    · have : ({z, x, c} : Finset V) ∩ {x, y, a} = {x} := by
        ext v; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩ <;> simp_all [Ne.symm]
        · rintro rfl; simp
      rw [this, card_singleton]
    · ext v
      simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro ⟨rfl | rfl | rfl, h2'⟩ h3' <;> simp_all [Ne.symm]
  · rintro ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h23, h31, hemp⟩
    rcases mem_inter_of_card_inter_eq_one h12 with ⟨y, hy⟩
    rcases mem_inter_of_card_inter_eq_one h23 with ⟨z, hz⟩
    rcases mem_inter_of_card_inter_eq_one h31 with ⟨x, hx⟩
    have hy1 : y ∈ e₁ := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
    have hy2 : y ∈ e₂ := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
    have hz2 : z ∈ e₂ := (mem_inter.mp (hz ▸ mem_singleton_self z)).1
    have hz3 : z ∈ e₃ := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
    have hx3 : x ∈ e₃ := (mem_inter.mp (hx ▸ mem_singleton_self x)).1
    have hx1 : x ∈ e₁ := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
    have hxy : x ≠ y := fun h ↦ by
      have : x ∈ e₁ ∩ e₂ ∩ e₃ := mem_inter.mpr ⟨mem_inter.mpr ⟨hx1, h ▸ hy2⟩, hx3⟩
      rw [hemp] at this; exact notMem_empty _ this
    have hyz : y ≠ z := fun h ↦ by
      have : y ∈ e₁ ∩ e₂ ∩ e₃ := mem_inter.mpr ⟨mem_inter.mpr ⟨hy1, hy2⟩, h ▸ hz3⟩
      rw [hemp] at this; exact notMem_empty _ this
    have hzx : z ≠ x := fun h ↦ by
      have : z ∈ e₁ ∩ e₂ ∩ e₃ := mem_inter.mpr ⟨mem_inter.mpr ⟨h ▸ hx1, hz2⟩, hz3⟩
      rw [hemp] at this; exact notMem_empty _ this
    rcases card_three_split (H.edge_card e₁ he₁) hx1 hy1 hxy with ⟨a, ha1, hax, hay, he1eq⟩
    rcases card_three_split (H.edge_card e₂ he₂) hy2 hz2 hyz with ⟨b, hb2, hby, hbz, he2eq⟩
    rcases card_three_split (H.edge_card e₃ he₃) hz3 hx3 hzx with ⟨c, hc3, hcz, hcx, he3eq⟩
    have haz : a ≠ z := fun h ↦ by
      have hmem : z ∈ e₁ ∩ e₂ := mem_inter.mpr ⟨h ▸ ha1, hz2⟩
      rw [hy, mem_singleton] at hmem; exact hyz hmem.symm
    have hbx : b ≠ x := fun h ↦ by
      have hmem : x ∈ e₂ ∩ e₃ := mem_inter.mpr ⟨h ▸ hb2, hx3⟩
      rw [hz, mem_singleton] at hmem; exact hzx hmem.symm
    have hcy : c ≠ y := fun h ↦ by
      have hmem : y ∈ e₃ ∩ e₁ := mem_inter.mpr ⟨h ▸ hc3, hy1⟩
      rw [hx, mem_singleton] at hmem; exact hxy hmem.symm
    have hab : a ≠ b := fun h ↦ by
      have hmem : a ∈ e₁ ∩ e₂ := mem_inter.mpr ⟨ha1, h ▸ hb2⟩
      rw [hy, mem_singleton] at hmem; exact hay hmem
    have hbc : b ≠ c := fun h ↦ by
      have hmem : b ∈ e₂ ∩ e₃ := mem_inter.mpr ⟨hb2, h ▸ hc3⟩
      rw [hz, mem_singleton] at hmem; exact hbz hmem
    have hca : c ≠ a := fun h ↦ by
      have hmem : c ∈ e₃ ∩ e₁ := mem_inter.mpr ⟨hc3, h ▸ ha1⟩
      rw [hx, mem_singleton] at hmem; exact hcx hmem
    refine ⟨x, y, z, a, b, c, ?_, he1eq ▸ he₁, he2eq ▸ he₂, he3eq ▸ he₃⟩
    rw [pairwise_six_iff]
    exact ⟨⟨hxy, hzx.symm, hax.symm, hbx.symm, hcx.symm⟩,
      ⟨hyz, hay.symm, hby.symm, hcy.symm⟩,
      ⟨haz.symm, hbz.symm, hcz.symm⟩, ⟨hab, hca.symm⟩, hbc⟩

private lemma insertEdge_three_edges_rot {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {e : Finset V} (he : #e = 3) (hfree : ¬ (looseCycle 3 3).Embeds H)
    (hins : (looseCycle 3 3).Embeds (H.insertEdge e he)) :
    ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges,
      #(e₁ ∩ e₂) = 1 ∧ #(e₂ ∩ e) = 1 ∧ #(e ∩ e₁) = 1 ∧ e₁ ∩ e₂ ∩ e = ∅ := by
  rcases looseCycle_three_three_embeds_iff_three_edges.mp hins with
    ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h23, h31, hemp⟩
  rw [mem_insertEdge_edges_iff] at he₁ he₂ he₃
  have hnot_all : ¬ (e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧ e₃ ∈ H.edges) := fun ⟨h1, h2, h3⟩ ↦
    hfree (looseCycle_three_three_embeds_iff_three_edges.mpr ⟨e₁, h1, e₂, h2, e₃, h3,
      h12, h23, h31, hemp⟩)
  have hne_self : ∀ {a b : Finset V}, #(a ∩ b) = 1 → a = e → b ≠ e := by
    rintro a b hab rfl rfl
    rw [inter_self, he] at hab
    omega
  rcases he₁ with he1eq | h1
  · have h2ne : e₂ ≠ e := hne_self h12 he1eq
    have h3ne : e₃ ≠ e := hne_self (by rwa [inter_comm]) he1eq
    refine ⟨e₂, he₂.resolve_left h2ne, e₃, he₃.resolve_left h3ne, h23, ?_, ?_, ?_⟩
    · rw [← he1eq]; exact h31
    · rw [← he1eq]; exact h12
    · ext v; simp only [mem_inter, notMem_empty, iff_false, not_and]
      rintro ⟨hv2, hv3⟩ hve
      have : v ∈ e₁ ∩ e₂ ∩ e₃ := mem_inter.mpr ⟨mem_inter.mpr ⟨he1eq.symm ▸ hve, hv2⟩, hv3⟩
      rw [hemp] at this; exact notMem_empty _ this
  · rcases he₂ with he2eq | h2
    · have h3ne : e₃ ≠ e := hne_self h23 he2eq
      refine ⟨e₃, he₃.resolve_left h3ne, e₁, h1, h31, ?_, ?_, ?_⟩
      · rw [← he2eq]; exact h12
      · rw [← he2eq]; exact h23
      · ext v; simp only [mem_inter, notMem_empty, iff_false, not_and]
        rintro ⟨hv3, hv1⟩ hve
        have : v ∈ e₁ ∩ e₂ ∩ e₃ := mem_inter.mpr ⟨mem_inter.mpr ⟨hv1, he2eq.symm ▸ hve⟩, hv3⟩
        rw [hemp] at this; exact notMem_empty _ this
    · rcases he₃ with he3eq | h3
      · refine ⟨e₁, h1, e₂, h2, h12, ?_, ?_, ?_⟩
        · rw [← he3eq]; exact h23
        · rw [← he3eq]; exact h31
        · rw [← he3eq]; exact hemp
      · exact absurd ⟨h1, h2, h3⟩ hnot_all

/-- **External `2`-link insertion criterion for `C_3^{(3)}`**: if `H` is `C_3^{(3)}`-free and
`#e = 3`, then inserting `e` creates a copy of `C_3^{(3)}` iff `e` contains two distinct vertices
`u, v` joined externally by two edges `{u, c, w₁}, {v, c, w₂} ∈ H.edges` with `c, w₁, w₂ ∉ e`
pairwise distinct. -/
theorem looseCycle_three_three_embeds_insertEdge_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ (looseCycle 3 3).Embeds H)
    {e : Finset V} (he : #e = 3) :
    (looseCycle 3 3).Embeds (H.insertEdge e he) ↔
      ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ ∃ c w₁ w₂ : V,
        c ∉ e ∧ w₁ ∉ e ∧ w₂ ∉ e ∧ w₁ ≠ w₂ ∧ c ≠ w₁ ∧ c ≠ w₂ ∧
        ({u, c, w₁} : Finset V) ∈ H.edges ∧ ({v, c, w₂} : Finset V) ∈ H.edges := by
  constructor
  · intro hins
    rcases insertEdge_three_edges_rot he hfree hins with
      ⟨e₁, he₁, e₂, he₂, h12, h2e, he1, hemp⟩
    rcases mem_inter_of_card_inter_eq_one h12 with ⟨c, hc⟩
    rcases mem_inter_of_card_inter_eq_one he1 with ⟨u, hu⟩
    rcases mem_inter_of_card_inter_eq_one h2e with ⟨v, hv⟩
    have hc1 : c ∈ e₁ := (mem_inter.mp (hc ▸ mem_singleton_self c)).1
    have hc2 : c ∈ e₂ := (mem_inter.mp (hc ▸ mem_singleton_self c)).2
    have hue : u ∈ e := (mem_inter.mp (hu ▸ mem_singleton_self u)).1
    have hu1 : u ∈ e₁ := (mem_inter.mp (hu ▸ mem_singleton_self u)).2
    have hv2 : v ∈ e₂ := (mem_inter.mp (hv ▸ mem_singleton_self v)).1
    have hve : v ∈ e := (mem_inter.mp (hv ▸ mem_singleton_self v)).2
    have hce : c ∉ e := by
      intro hmem
      have : c ∈ e₁ ∩ e₂ ∩ e := mem_inter.mpr ⟨mem_inter.mpr ⟨hc1, hc2⟩, hmem⟩
      rw [hemp] at this; exact notMem_empty _ this
    have huv : u ≠ v := by
      rintro rfl
      have : u ∈ e₁ ∩ e₂ ∩ e := mem_inter.mpr ⟨mem_inter.mpr ⟨hu1, hv2⟩, hue⟩
      rw [hemp] at this; exact notMem_empty _ this
    have huc : u ≠ c := fun h ↦ hce (h ▸ hue)
    have hvc : v ≠ c := fun h ↦ hce (h ▸ hve)
    rcases card_three_split (H.edge_card e₁ he₁) hu1 hc1 huc with ⟨w₁, hw1_mem, hw1u, hw1c, he1eq⟩
    rcases card_three_split (H.edge_card e₂ he₂) hv2 hc2 hvc with ⟨w₂, hw2_mem, hw2v, hw2c, he2eq⟩
    have hw1e : w₁ ∉ e := by
      intro hmem
      have : w₁ ∈ e ∩ e₁ := mem_inter.mpr ⟨hmem, hw1_mem⟩
      rw [hu, mem_singleton] at this; exact hw1u this
    have hw2e : w₂ ∉ e := by
      intro hmem
      have : w₂ ∈ e₂ ∩ e := mem_inter.mpr ⟨hw2_mem, hmem⟩
      rw [hv, mem_singleton] at this; exact hw2v this
    have hw12 : w₁ ≠ w₂ := by
      rintro rfl
      have : w₁ ∈ e₁ ∩ e₂ := mem_inter.mpr ⟨hw1_mem, hw2_mem⟩
      rw [hc, mem_singleton] at this; exact hw1c this
    exact ⟨u, hue, v, hve, huv, c, w₁, w₂, hce, hw1e, hw2e, hw12, hw1c.symm, hw2c.symm,
      he1eq ▸ he₁, he2eq ▸ he₂⟩
  · rintro ⟨u, hue, v, hve, huv, c, w₁, w₂, hce, hw1e, hw2e, hw12, hcw1, hcw2, h1, h2⟩
    rcases card_three_split he hue hve huv with ⟨z, hze, hzu, hzv, heeq⟩
    refine looseCycle_three_three_embeds_iff_six_vertices.mpr
      ⟨u, c, v, w₁, w₂, z, ?_, ?_, ?_, ?_⟩
    · rw [pairwise_six_iff]
      exact ⟨⟨fun h ↦ hce (h ▸ hue), huv, fun h ↦ hw1e (h ▸ hue),
          fun h ↦ hw2e (h ▸ hue), hzu.symm⟩,
        ⟨fun h ↦ hce (h ▸ hve), hcw1, hcw2, fun h ↦ hce (h ▸ hze)⟩,
        ⟨fun h ↦ hw1e (h ▸ hve), fun h ↦ hw2e (h ▸ hve), hzv.symm⟩,
        ⟨hw12, fun h ↦ hw1e (h ▸ hze)⟩,
        fun h ↦ hw2e (h ▸ hze)⟩
    · rw [mem_insertEdge_edges_iff]; exact Or.inr h1
    · rw [mem_insertEdge_edges_iff,
        show ({c, v, w₂} : Finset V) = {v, c, w₂} by ext x; simp; tauto]
      exact Or.inr h2
    · rw [mem_insertEdge_edges_iff,
        show ({v, u, z} : Finset V) = e by rw [heeq]; ext x; simp; tauto]
      exact Or.inl rfl

end LooseTriangleChar

/-! ### 4. Star and `3 × 3` Grid Constructions and Non-Vacuity Witnesses -/

section Witnesses

/-- The `3`-uniform star `starCenter n v₀` on `Fin n` consisting of all `3`-element subsets
containing `v₀`. -/
def starCenter (n : ℕ) (v₀ : Fin n) : UniformHypergraph 3 (Fin n) where
  edges := ((univ : Finset (Fin n)).powersetCard 3).filter (v₀ ∈ ·)
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `starCenter n v₀`. -/
lemma starCenter_def (n : ℕ) (v₀ : Fin n) :
    starCenter n v₀ = ⟨((univ : Finset (Fin n)).powersetCard 3).filter (v₀ ∈ ·),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  rfl

/-- Membership characterization for `(starCenter n v₀).edges`. -/
@[simp, grind =] lemma mem_starCenter_edges_iff {n : ℕ} {v₀ : Fin n} {e : Finset (Fin n)} :
    e ∈ (starCenter n v₀).edges ↔ #e = 3 ∧ v₀ ∈ e := by
  rw [starCenter_def, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, hv⟩ ↦ ⟨hc, hv⟩, fun ⟨hc, hv⟩ ↦ ⟨⟨subset_univ _, hc⟩, hv⟩⟩

/-- Exact hyperedge count `#(starCenter n v₀).edges = (n - 1).choose 2`. -/
theorem card_edges_starCenter (n : ℕ) (v₀ : Fin n) :
    #(starCenter n v₀).edges = (n - 1).choose 2 := by
  have hbij : #(starCenter n v₀).edges = #((univ.erase v₀).powersetCard 2) := by
    refine card_bij (fun e _ ↦ e.erase v₀) ?_ ?_ ?_
    · intro e he
      rcases mem_starCenter_edges_iff.mp he with ⟨hc, hv⟩
      exact mem_powersetCard.mpr ⟨erase_subset_erase v₀ (subset_univ e),
        by rw [card_erase_of_mem hv, hc]⟩
    · intro e₁ he₁ e₂ he₂ hEq
      rw [← insert_erase (mem_starCenter_edges_iff.mp he₁).2,
        ← insert_erase (mem_starCenter_edges_iff.mp he₂).2, hEq]
    · intro s hs
      rcases mem_powersetCard.mp hs with ⟨hsub, hc⟩
      have hvnot : v₀ ∉ s := fun hv ↦ (mem_erase.mp (hsub hv)).1 rfl
      refine ⟨insert v₀ s, mem_starCenter_edges_iff.mpr ⟨?_, mem_insert_self v₀ s⟩,
        erase_insert hvnot⟩
      rw [card_insert_of_notMem hvnot, hc]
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]

/-- For every `n ≥ 6`, the star `starCenter n v₀` is `C_3^{(3)}`-saturated. -/
theorem starCenter_isSaturated_looseCycle_three_three {n : ℕ} (hn : 6 ≤ n) (v₀ : Fin n) :
    (starCenter n v₀).IsSaturated (looseCycle 3 3) := by
  have hfree : ¬ (looseCycle 3 3).Embeds (starCenter n v₀) := by
    intro hemb
    rcases looseCycle_three_three_embeds_iff_three_edges.mp hemb with
      ⟨e₁, he₁, e₂, he₂, e₃, he₃, -, -, -, hemp⟩
    have hv₀ : v₀ ∈ e₁ ∩ e₂ ∩ e₃ := mem_inter.mpr
      ⟨mem_inter.mpr ⟨(mem_starCenter_edges_iff.mp he₁).2, (mem_starCenter_edges_iff.mp he₂).2⟩,
        (mem_starCenter_edges_iff.mp he₃).2⟩
    rw [hemp] at hv₀
    exact notMem_empty _ hv₀
  refine ⟨hfree, fun e he hnot ↦ ?_⟩
  rw [looseCycle_three_three_embeds_insertEdge_iff hfree he]
  have hv₀not : v₀ ∉ e := fun hv ↦ hnot (mem_starCenter_edges_iff.mpr ⟨he, hv⟩)
  obtain ⟨u, hue, v, hve, huv⟩ := one_lt_card.mp (by omega : 1 < #e)
  let R : Finset (Fin n) := univ \ insert v₀ e
  have hRcard : 2 ≤ #R := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hv₀not, he]
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ := one_lt_card.mp (by omega : 1 < #R)
  have hw₁_s : w₁ ∉ insert v₀ e := (mem_sdiff.mp hw₁).2
  have hw₂_s : w₂ ∉ insert v₀ e := (mem_sdiff.mp hw₂).2
  have hw₁ne : w₁ ≠ v₀ := fun h ↦ hw₁_s (h ▸ mem_insert_self v₀ e)
  have hw₂ne : w₂ ≠ v₀ := fun h ↦ hw₂_s (h ▸ mem_insert_self v₀ e)
  have hw₁e : w₁ ∉ e := fun h ↦ hw₁_s (mem_insert_of_mem h)
  have hw₂e : w₂ ∉ e := fun h ↦ hw₂_s (mem_insert_of_mem h)
  have huv₀ : u ≠ v₀ := fun h ↦ hv₀not (h ▸ hue)
  have huw₁ : u ≠ w₁ := fun h ↦ hw₁e (h ▸ hue)
  have hvv₀ : v ≠ v₀ := fun h ↦ hv₀not (h ▸ hve)
  have hvw₂ : v ≠ w₂ := fun h ↦ hw₂e (h ▸ hve)
  have hcard₁ : #({u, v₀, w₁} : Finset (Fin n)) = 3 := by
    rw [card_insert_of_notMem (by simp [huv₀, huw₁]), card_pair hw₁ne.symm]
  have hcard₂ : #({v, v₀, w₂} : Finset (Fin n)) = 3 := by
    rw [card_insert_of_notMem (by simp [hvv₀, hvw₂]), card_pair hw₂ne.symm]
  exact ⟨u, hue, v, hve, huv, v₀, w₁, w₂, hv₀not, hw₁e, hw₂e, hw₁₂, hw₁ne.symm, hw₂ne.symm,
    mem_starCenter_edges_iff.mpr ⟨hcard₁, by simp⟩,
    mem_starCenter_edges_iff.mpr ⟨hcard₂, by simp⟩⟩

/-- For every `n ≥ 6`, `saturationNumber (looseCycle 3 3) n ≤ (n - 1).choose 2`. -/
theorem saturationNumber_looseCycle_three_three_le_choose {n : ℕ} (hn : 6 ≤ n) :
    (looseCycle 3 3).saturationNumber n ≤ (n - 1).choose 2 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  simpa [card_edges_starCenter n v₀] using
    saturationNumber_le_of_isSaturated (starCenter_isSaturated_looseCycle_three_three hn v₀)

/-- Row edge `{(i, j) | j : Fin 3}` in `Fin 3 × Fin 3`. -/
def gridRow (i : Fin 3) : Finset (Fin 3 × Fin 3) := univ.image fun j ↦ (i, j)

/-- Column edge `{(i, j) | i : Fin 3}` in `Fin 3 × Fin 3`. -/
def gridCol (j : Fin 3) : Finset (Fin 3 × Fin 3) := univ.image fun i ↦ (i, j)

private lemma card_gridRow (i : Fin 3) : #(gridRow i) = 3 := by
  rw [gridRow, card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), card_univ,
    Fintype.card_fin]

private lemma card_gridCol (j : Fin 3) : #(gridCol j) = 3 := by
  rw [gridCol, card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1), card_univ,
    Fintype.card_fin]

/-- The `6`-edge `3`-uniform hypergraph on `Fin 3 × Fin 3` whose hyperedges are the three rows
and three columns. -/
def gridThreeThree : UniformHypergraph 3 (Fin 3 × Fin 3) where
  edges := (univ.image gridRow) ∪ (univ.image gridCol)
  edge_card e he := by
    rcases mem_union.mp he with h | h <;> rcases mem_image.mp h with ⟨_, _, rfl⟩
    · exact card_gridRow _
    · exact card_gridCol _

/-- Definitional unfolding of `gridThreeThree`. -/
lemma gridThreeThree_def :
    gridThreeThree = ⟨(univ.image gridRow) ∪ (univ.image gridCol), fun e he ↦ by
      rcases mem_union.mp he with h | h <;> rcases mem_image.mp h with ⟨_, _, rfl⟩
      · exact card_gridRow _
      · exact card_gridCol _⟩ := by
  rfl

/-- Membership characterization for `gridThreeThree.edges`. -/
@[simp, grind =] lemma mem_gridThreeThree_edges_iff {e : Finset (Fin 3 × Fin 3)} :
    e ∈ gridThreeThree.edges ↔ (∃ i : Fin 3, e = gridRow i) ∨ (∃ j : Fin 3, e = gridCol j) := by
  rw [gridThreeThree_def, mem_union, mem_image, mem_image]
  refine or_congr ?_ ?_
  · exact ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, mem_univ i, h.symm⟩⟩
  · exact ⟨fun ⟨j, _, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, mem_univ j, h.symm⟩⟩

/-- `gridThreeThree` has exactly `6` hyperedges. -/
theorem card_edges_gridThreeThree : #gridThreeThree.edges = 6 := by
  have hdisj : Disjoint (univ.image gridRow) (univ.image gridCol) := by
    rw [Finset.disjoint_left]
    intro e hr hc
    rcases mem_image.mp hr with ⟨i, _, rfl⟩
    rcases mem_image.mp hc with ⟨j, _, hEq⟩
    have hmem : (i, j + 1) ∈ gridRow i := mem_image.mpr ⟨j + 1, mem_univ _, rfl⟩
    rw [← hEq] at hmem
    rcases mem_image.mp hmem with ⟨_, _, hpair⟩
    have hjj := (Prod.ext_iff.mp hpair).2
    have hne : j ≠ j + 1 := by fin_cases j <;> decide
    exact hne hjj
  have hr_inj : Function.Injective gridRow := fun i₁ i₂ hEq ↦ by
    have hmem : (i₁, 0) ∈ gridRow i₁ := mem_image.mpr ⟨0, mem_univ _, rfl⟩
    rw [hEq] at hmem
    rcases mem_image.mp hmem with ⟨_, _, hpair⟩
    exact (Prod.ext_iff.mp hpair).1.symm
  have hc_inj : Function.Injective gridCol := fun j₁ j₂ hEq ↦ by
    have hmem : (0, j₁) ∈ gridCol j₁ := mem_image.mpr ⟨0, mem_univ _, rfl⟩
    rw [hEq] at hmem
    rcases mem_image.mp hmem with ⟨_, _, hpair⟩
    exact (Prod.ext_iff.mp hpair).2.symm
  rw [gridThreeThree_def, card_union_of_disjoint hdisj, card_image_of_injective _ hr_inj,
    card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]

private lemma card_inter_gridRow_ne_one {i₁ i₂ : Fin 3} : #(gridRow i₁ ∩ gridRow i₂) ≠ 1 := by
  by_cases h : i₁ = i₂
  · subst h; rw [inter_self, card_gridRow]; decide
  · have hdisj : gridRow i₁ ∩ gridRow i₂ = ∅ := by
      ext p; simp only [gridRow, mem_inter, mem_image, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩; exact h ((Prod.ext_iff.mp (hj₁.trans hj₂.symm)).1)
    rw [hdisj, card_empty]; decide

private lemma card_inter_gridCol_ne_one {j₁ j₂ : Fin 3} : #(gridCol j₁ ∩ gridCol j₂) ≠ 1 := by
  by_cases h : j₁ = j₂
  · subst h; rw [inter_self, card_gridCol]; decide
  · have hdisj : gridCol j₁ ∩ gridCol j₂ = ∅ := by
      ext p; simp only [gridCol, mem_inter, mem_image, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩; exact h ((Prod.ext_iff.mp (hi₁.trans hi₂.symm)).2)
    rw [hdisj, card_empty]; decide

private lemma grid_triple_unique_pair {p q r : Fin 3 × Fin 3}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrow : ¬ (p.1 = q.1 ∧ p.1 = r.1)) (hcol : ¬ (p.2 = q.2 ∧ p.2 = r.2)) :
    ∃ a b c : Fin 3 × Fin 3, (a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧
      (c = p ∨ c = q ∨ c = r) ∧
      a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.2 ≠ a.2 ∧ b.2 ≠ c.2 := by
  have aux_same : ∀ a b c : Fin 3 × Fin 3, (a = p ∨ a = q ∨ a = r) → (b = p ∨ b = q ∨ b = r) →
      (c = p ∨ c = q ∨ c = r) → a ≠ b → a.1 = b.1 → c.1 ≠ a.1 →
      ∃ u v w : Fin 3 × Fin 3, (u = p ∨ u = q ∨ u = r) ∧ (v = p ∨ v = q ∨ v = r) ∧
        (w = p ∨ w = q ∨ w = r) ∧ u.1 ≠ v.1 ∧ u.1 ≠ w.1 ∧ v.2 ≠ u.2 ∧ v.2 ≠ w.2 := by
    intro a b c ha hb hc hab h1 h2
    have h12 : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext h1 h)
    by_cases hac2 : a.2 = c.2
    · exact ⟨c, b, a, hc, hb, ha, fun h ↦ h2 (h.trans h1.symm), h2,
        fun h ↦ h12 (hac2.trans h.symm), h12.symm⟩
    · exact ⟨c, a, b, hc, ha, hb, h2, fun h ↦ h2 (h.trans h1.symm), hac2, h12⟩
  by_cases h1pq : p.1 = q.1
  · exact aux_same p q r (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) hpq h1pq
      fun h ↦ hrow ⟨h1pq, h.symm⟩
  · by_cases h1pr : p.1 = r.1
    · exact aux_same p r q (.inl rfl) (.inr (.inr rfl)) (.inr (.inl rfl)) hpr h1pr
        fun h ↦ h1pq h.symm
    · by_cases h1qr : q.1 = r.1
      · exact aux_same q r p (.inr (.inl rfl)) (.inr (.inr rfl)) (.inl rfl) hqr h1qr h1pq
      · by_cases h2pq : p.2 = q.2
        · have h2r : r.2 ≠ p.2 := fun h ↦ hcol ⟨h2pq, h.symm⟩
          exact ⟨p, r, q, .inl rfl, .inr (.inr rfl), .inr (.inl rfl), h1pr, h1pq, h2r,
            fun h ↦ h2r (h.trans h2pq.symm)⟩
        · by_cases h2pr : p.2 = r.2
          · exact ⟨p, q, r, .inl rfl, .inr (.inl rfl), .inr (.inr rfl), h1pq, h1pr,
              fun h ↦ h2pq h.symm, fun h ↦ h2pq (h2pr.trans h.symm)⟩
          · exact ⟨q, p, r, .inr (.inl rfl), .inl rfl, .inr (.inr rfl), fun h ↦ h1pq h.symm, h1qr,
              h2pq, h2pr⟩

private lemma grid_missing_exists_unique_pair {e : Finset (Fin 3 × Fin 3)} (he : #e = 3)
    (hnot : e ∉ gridThreeThree.edges) :
    ∃ u ∈ e, ∃ v ∈ e, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
      (∀ x ∈ e, x.1 = u.1 → x = u) ∧ (∀ x ∈ e, x.2 = v.2 → x = v) := by
  have hnot_row : ¬ ∃ i : Fin 3, ∀ x ∈ e, x.1 = i := by
    rintro ⟨i, hi⟩
    have hsub : e ⊆ gridRow i := fun x hx ↦
      mem_image.mpr ⟨x.2, mem_univ _, Prod.ext (hi x hx).symm rfl⟩
    exact hnot (mem_gridThreeThree_edges_iff.mpr (Or.inl ⟨i,
      eq_of_subset_of_card_le hsub (by rw [he, card_gridRow])⟩))
  have hnot_col : ¬ ∃ j : Fin 3, ∀ x ∈ e, x.2 = j := by
    rintro ⟨j, hj⟩
    have hsub : e ⊆ gridCol j := fun x hx ↦
      mem_image.mpr ⟨x.1, mem_univ _, Prod.ext rfl (hj x hx).symm⟩
    exact hnot (mem_gridThreeThree_edges_iff.mpr (Or.inr ⟨j,
      eq_of_subset_of_card_le hsub (by rw [he, card_gridCol])⟩))
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < #e)
  rcases card_three_split he hp hq hpq with ⟨r, hr, hrp, hrq, heeq⟩
  have hrow' : ¬ (p.1 = q.1 ∧ p.1 = r.1) := fun ⟨h1, h2⟩ ↦ hnot_row ⟨p.1, fun x hx ↦ by
    rw [heeq] at hx
    rcases mem_insert.mp hx with rfl | hx' <;> [rfl; rcases mem_insert.mp hx' with rfl | hx'']
    · exact h1.symm
    · rw [mem_singleton.mp hx'']; exact h2.symm⟩
  have hcol' : ¬ (p.2 = q.2 ∧ p.2 = r.2) := fun ⟨h1, h2⟩ ↦ hnot_col ⟨p.2, fun x hx ↦ by
    rw [heeq] at hx
    rcases mem_insert.mp hx with rfl | hx' <;> [rfl; rcases mem_insert.mp hx' with rfl | hx'']
    · exact h1.symm
    · rw [mem_singleton.mp hx'']; exact h2.symm⟩
  rcases grid_triple_unique_pair hpq hrp.symm hrq.symm hrow' hcol' with
    ⟨u, v, w, hu, hv, hw, huv1, huw1, hvu2, hvw2⟩
  have hmem : ∀ a : Fin 3 × Fin 3, (a = p ∨ a = q ∨ a = r) → a ∈ e := by
    rintro a (rfl | rfl | rfl) <;> assumption
  have hsub : ∀ x ∈ e, x = u ∨ x = v ∨ x = w := by
    intro x hx; rw [heeq] at hx
    have hmem3 : ∀ s, (s = p ∨ s = q ∨ s = r) → s = u ∨ s = v ∨ s = w := by
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl <;> intro s hs <;> tauto
    rcases mem_insert.mp hx with rfl | hx'
    · exact hmem3 _ (.inl rfl)
    · rcases mem_insert.mp hx' with rfl | hx''
      · exact hmem3 _ (.inr (.inl rfl))
      · rw [mem_singleton.mp hx'']; exact hmem3 _ (.inr (.inr rfl))
  refine ⟨u, hmem u hu, v, hmem v hv, huv1, hvu2.symm, fun x hx hx1 ↦ ?_, fun x hx hx2 ↦ ?_⟩
  · rcases hsub x hx with rfl | rfl | rfl
    · rfl
    · exact absurd hx1.symm huv1
    · exact absurd hx1.symm huw1
  · rcases hsub x hx with rfl | rfl | rfl
    · exact absurd hx2 hvu2.symm
    · rfl
    · exact absurd hx2 hvw2.symm

private lemma exists_fin3_ne_two {a b : Fin 3} : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- `gridThreeThree` is `C_3^{(3)}`-saturated on `Fin 3 × Fin 3`. -/
theorem gridThreeThree_isSaturated : gridThreeThree.IsSaturated (looseCycle 3 3) := by
  have hfree : ¬ (looseCycle 3 3).Embeds gridThreeThree := by
    intro hemb
    rcases looseCycle_three_three_embeds_iff_three_edges.mp hemb with
      ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h23, h31, -⟩
    rcases mem_gridThreeThree_edges_iff.mp he₁ with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
      rcases mem_gridThreeThree_edges_iff.mp he₂ with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩ <;>
      rcases mem_gridThreeThree_edges_iff.mp he₃ with ⟨i₃, rfl⟩ | ⟨j₃, rfl⟩
    · exact card_inter_gridRow_ne_one h12
    · exact card_inter_gridRow_ne_one h12
    · exact card_inter_gridRow_ne_one h31
    · exact card_inter_gridCol_ne_one h23
    · exact card_inter_gridRow_ne_one h23
    · exact card_inter_gridCol_ne_one h31
    · exact card_inter_gridCol_ne_one h12
    · exact card_inter_gridCol_ne_one h12
  refine ⟨hfree, fun e he hnot ↦ ?_⟩
  rw [looseCycle_three_three_embeds_insertEdge_iff hfree he]
  rcases grid_missing_exists_unique_pair he hnot with ⟨u, hue, v, hve, huv1, huv2, hu_unq, hv_unq⟩
  rcases exists_fin3_ne_two (a := u.2) (b := v.2) with ⟨c₃, hc₃u, hc₃v⟩
  rcases exists_fin3_ne_two (a := u.1) (b := v.1) with ⟨r₃, hr₃u, hr₃v⟩
  let c : Fin 3 × Fin 3 := (u.1, v.2)
  let w₁ : Fin 3 × Fin 3 := (u.1, c₃)
  let w₂ : Fin 3 × Fin 3 := (r₃, v.2)
  have hce : c ∉ e := fun h ↦ huv2 (congrArg Prod.snd (hu_unq c h rfl)).symm
  have hw₁e : w₁ ∉ e := fun h ↦ hc₃u (congrArg Prod.snd (hu_unq w₁ h rfl))
  have hw₂e : w₂ ∉ e := fun h ↦ hr₃v (congrArg Prod.fst (hv_unq w₂ h rfl))
  have huv : u ≠ v := fun h ↦ huv1 (congrArg Prod.fst h)
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hr₃u (congrArg Prod.fst h).symm
  have hcw₁ : c ≠ w₁ := fun h ↦ hc₃v (congrArg Prod.snd h).symm
  have hcw₂ : c ≠ w₂ := fun h ↦ hr₃u (congrArg Prod.fst h).symm
  have huc : u ≠ c := fun h ↦ huv2 (by simpa [c] using congrArg Prod.snd h)
  have huw₁ : u ≠ w₁ := fun h ↦ hc₃u (by simpa [w₁] using (congrArg Prod.snd h).symm)
  have hvc : v ≠ c := fun h ↦ huv1 (by simpa [c] using (congrArg Prod.fst h).symm)
  have hvw₂ : v ≠ w₂ := fun h ↦ hr₃v (by simpa [w₂] using (congrArg Prod.fst h).symm)
  have hrow_eq : ({u, c, w₁} : Finset (Fin 3 × Fin 3)) = gridRow u.1 := by
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_insert.mp hx with hxu | hx'
      · rw [hxu]; exact mem_image.mpr ⟨u.2, mem_univ _, Prod.ext rfl rfl⟩
      · rcases mem_insert.mp hx' with hxc | hx''
        · rw [hxc]; exact mem_image.mpr ⟨v.2, mem_univ _, rfl⟩
        · rw [mem_singleton.mp hx'']; exact mem_image.mpr ⟨c₃, mem_univ _, rfl⟩
    · rw [card_gridRow, card_insert_of_notMem (by simp [huc, huw₁]), card_pair hcw₁]
  have hcol_eq : ({v, c, w₂} : Finset (Fin 3 × Fin 3)) = gridCol v.2 := by
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_insert.mp hx with hxv | hx'
      · rw [hxv]; exact mem_image.mpr ⟨v.1, mem_univ _, Prod.ext rfl rfl⟩
      · rcases mem_insert.mp hx' with hxc | hx''
        · rw [hxc]; exact mem_image.mpr ⟨u.1, mem_univ _, rfl⟩
        · rw [mem_singleton.mp hx'']; exact mem_image.mpr ⟨r₃, mem_univ _, rfl⟩
    · rw [card_gridCol, card_insert_of_notMem (by simp [hvc, hvw₂]), card_pair hcw₂]
  exact ⟨u, hue, v, hve, huv, c, w₁, w₂, hce, hw₁e, hw₂e, hw₁₂, hcw₁, hcw₂,
    hrow_eq ▸ mem_gridThreeThree_edges_iff.mpr (Or.inl ⟨u.1, rfl⟩),
    hcol_eq ▸ mem_gridThreeThree_edges_iff.mpr (Or.inr ⟨v.2, rfl⟩)⟩

/-- Optimal `6`-edge saturation upper bound at `n = 9`: `saturationNumber (looseCycle 3 3) 9 ≤ 6`.
-/
theorem saturationNumber_looseCycle_three_three_nine_le_six :
    (looseCycle 3 3).saturationNumber 9 ≤ 6 := by
  have hle := saturationNumber_le_card_edges_of_isSaturated gridThreeThree_isSaturated
  simpa [card_edges_gridThreeThree] using hle

/-- The `4`-vertex single-edge `3`-uniform hypergraph `{{0, 1, 2}}` on `Fin 4`, exhibiting an
isolated vertex `3`. -/
def isolatedSingleEdgeFin4 : UniformHypergraph 3 (Fin 4) where
  edges := {({0, 1, 2} : Finset (Fin 4))}
  edge_card e he := by rw [mem_singleton.mp he]; decide

/-- The hyperedge finset of `isolatedSingleEdgeFin4` is `{{0, 1, 2}}`. -/
@[simp] lemma edges_isolatedSingleEdgeFin4 :
    isolatedSingleEdgeFin4.edges = {({0, 1, 2} : Finset (Fin 4))} := by
  rfl

/-- Positive and negative non-vacuity and sharpness witnesses for `IsSaturated`, `saturationNumber`,
`looseCycle 3 3`, `starCenter`, `gridThreeThree`, and active-core cardinality sharpness. -/
theorem exists_nontrivial_saturation_witnesses :
    #(looseCycle 3 3).edges = 3 ∧
      (looseCycle 3 3).toHypergraph.IsLinear ∧
      (looseCycle 3 3).saturationNumber 3 = 1 ∧
      (looseCycle 3 3).saturationNumber 5 = 10 ∧
      ¬ (empty 3 (Fin 6)).IsSaturated (looseCycle 3 3) ∧
      ¬ (complete 3 (Fin 6)).IsSaturated (looseCycle 3 3) ∧
      (starCenter 6 0).IsSaturated (looseCycle 3 3) ∧
      #(starCenter 6 0).edges = 10 ∧
      (looseCycle 3 3).saturationNumber 6 ≤ 10 ∧
      (looseCycle 3 3).saturationNumber 9 ≤ 6 ∧
      #isolatedSingleEdgeFin4.activeVertices = 3 ∧
      isolatedSingleEdgeFin4.activeCore.saturationNumber 3 = 0 ∧
      isolatedSingleEdgeFin4.saturationNumber 3 = 1 := by
  refine ⟨card_edges_looseCycle (by decide) (by decide), looseCycle_three_three_isLinear,
    ?_, ?_, ?_, ?_, starCenter_isSaturated_looseCycle_three_three le_rfl 0, ?_, ?_,
    saturationNumber_looseCycle_three_three_nine_le_six, ?_, ?_, ?_⟩
  · rw [saturationNumber_eq_choose_of_lt _ (by decide)]; decide
  · rw [saturationNumber_eq_choose_of_lt _ (by decide)]; decide
  · intro hsat
    have hemb := hsat.embeds_insertEdge (e := ({0, 1, 2} : Finset (Fin 6))) (by decide)
      (by simp)
    have hcard := card_edges_le_of_embeds hemb
    rw [card_edges_looseCycle (by decide) (by decide), edges_insertEdge, edges_empty,
      insert_empty_eq, card_singleton] at hcard
    omega
  · intro hsat
    exact hsat.not_embeds (embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id,
      isHom_complete_right_of_injective Function.injective_id⟩⟩)
  · rw [card_edges_starCenter]; decide
  · simpa using (saturationNumber_looseCycle_three_three_le_choose (n := 6) le_rfl).trans
      (by decide : (6 - 1).choose 2 ≤ 10)
  · have hact : isolatedSingleEdgeFin4.activeVertices = {0, 1, 2} := by
      rw [activeVertices_def, edges_isolatedSingleEdgeFin4]; decide
    rw [hact]; decide
  · have hact : isolatedSingleEdgeFin4.activeVertices = {0, 1, 2} := by
      rw [activeVertices_def, edges_isolatedSingleEdgeFin4]; decide
    have hact_card : Fintype.card ↥isolatedSingleEdgeFin4.activeVertices = 3 := by
      rw [Fintype.card_coe, hact]; decide
    have hiso : isolatedSingleEdgeFin4.activeCore.IsIso (complete 3 (Fin 3)) := by
      let φ : ↥isolatedSingleEdgeFin4.activeVertices ≃ Fin 3 :=
        Fintype.equivFinOfCardEq hact_card
      refine isIso_iff.mpr ⟨⟨φ, fun {e} he ↦ ?_⟩⟩
      rw [edges_activeCore, mem_image, mem_edges_complete, card_map, he]
      refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨{0, 1, 2}, mem_singleton.mpr rfl, ?_⟩⟩
      have he_eq : e.map (Function.Embedding.subtype _) = {0, 1, 2} := by
        have hsub : e.map (Function.Embedding.subtype _) ⊆ {0, 1, 2} := by
          intro x hx
          rcases mem_map.mp hx with ⟨y, _, rfl⟩
          exact hact ▸ y.property
        exact eq_of_subset_of_card_le hsub (by rw [card_map, he]; decide)
      ext ⟨x, hx⟩
      have hx' : x ∈ ({0, 1, 2} : Finset (Fin 4)) := hact ▸ hx
      have hx'' : x ∈ e.map (Function.Embedding.subtype _) := he_eq.symm ▸ hx'
      simp only [mem_subtype]
      rcases mem_map.mp hx'' with ⟨⟨y, _⟩, hye, hyx⟩
      simp only [Function.Embedding.coe_subtype] at hyx
      subst hyx
      exact ⟨fun _ ↦ hye, fun _ ↦ hx'⟩
    rw [saturationNumber_congr hiso 3, saturationNumber_complete_self]
  · rw [isolatedSingleEdgeFin4.saturationNumber_eq_choose_of_lt (n := 3) (by decide)]; decide

end Witnesses

end TauCeti.UniformHypergraph
