module

public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import PaperLib.Combinatorics.HereditaryGraph.Speed

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Minimal Forbidden Induced Subgraphs and the Edge-Apex Operator

Reusable theory of minimal forbidden induced subgraphs, finite simple graph isomorphism
classes, finite forbidden induced subgraph characterizations, and the edge-apex graph class
operator $\mathcal{X}^{\mathrm{epex}}$ on hereditary graph classes.

## Main declarations
- `SimpleGraph.inducedEdges`, `mem_inducedEdges_iff`, `mk_mem_inducedEdges_iff`,
  `inducedEdges_inter`, `ncard_inducedEdges`, `induce_deleteEdges_singleton_of_notMem`,
  `induce_deleteEdges_singleton_of_mem`.
- `SimpleGraph.IsForbiddenInducedSubgraph`, `isForbiddenInducedSubgraph_tfae`,
  `IsForbiddenInducedSubgraph.not_subset_of_ne`, `IsForbiddenInducedSubgraph.ncard_inter_lt_of_ne`,
  `IsForbiddenInducedSubgraph.nonempty_iso_of_isIndContained`,
  `exists_isForbiddenInducedSubgraph_induce_of_not_mem`,
  `mem_iff_forall_isForbiddenInducedSubgraph_free`.
- `SimpleGraph.forbiddenInducedIsoClasses`, `IsGraphClass.mk_mem_forbiddenInducedIsoClasses_iff`,
  `IsGraphClass.toFinGraphIso_mem_forbiddenInducedIsoClasses_iff`,
  `SimpleGraph.HasFiniteForbiddenInducedSubgraphs`, `hasFiniteForbiddenInducedSubgraphs_tfae`,
  `SimpleGraph.forbiddenInducedVertexCounts`, `SimpleGraph.forbiddenInducedEdgeCounts`,
  `exists_isGreatest_forbiddenInducedVertexCounts`, `exists_isGreatest_forbiddenInducedEdgeCounts`.
- `SimpleGraph.EdgeApexClass`, `IsHereditaryGraphClass.edgeApexClass`,
  `eq_univ_of_edgeDisjoint_not_mem`, `natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass`,
  `intCast_natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass`,
  `natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_distinct_pair`,
  `natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_pair_eq`,
  `intCast_natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_pair_eq`,
  `hasFiniteForbiddenInducedSubgraphs_edgeApexClass`,
  `isForbiddenInducedSubgraph_edgeApexClass_two_kTwo`.

## References

* Jagdeep Singh, Vaidy Sivaraman, *Edge-apexing in hereditary classes of graphs*,
  arXiv:2403.09456 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Induced Edge Sets and Edge-Deletion Bridges -/

section InducedEdges
variable {V : Type*} (G : SimpleGraph V)

/-- The set $E_G(S)$ of edges of `G` with both endpoints in `S`, defined as the image of
`(G.induce S).edgeSet` under `Sym2.map Subtype.val`. -/
@[expose] def inducedEdges (S : Set V) : Set (Sym2 V) :=
  Sym2.map (Subtype.val : S → V) '' (G.induce S).edgeSet

lemma inducedEdges_def (S : Set V) :
    G.inducedEdges S = Sym2.map (Subtype.val : S → V) '' (G.induce S).edgeSet := rfl

lemma mem_inducedEdges_iff (S : Set V) (e : Sym2 V) :
    e ∈ G.inducedEdges S ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S := by
  rw [inducedEdges_def]; refine ⟨?_, fun ⟨he, hS⟩ ↦ ?_⟩
  · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with
    | _ u v => exact ⟨he', fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ u.property) (· ▸ v.property)⟩
  · induction e using Sym2.ind with | _ u v =>
      exact ⟨s(⟨u, hS u (Sym2.mem_mk_left u v)⟩, ⟨v, hS v (Sym2.mem_mk_right u v)⟩), he, rfl⟩

@[simp, grind =] lemma mk_mem_inducedEdges_iff (S : Set V) (u v : V) :
    s(u, v) ∈ G.inducedEdges S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp only [mem_inducedEdges_iff, mem_edgeSet, Sym2.mem_iff]
  exact ⟨fun ⟨h, hS⟩ ↦ ⟨h, hS u (Or.inl rfl), hS v (Or.inr rfl)⟩,
    fun ⟨h, hu, hv⟩ ↦ ⟨h, fun w hw ↦ hw.elim (· ▸ hu) (· ▸ hv)⟩⟩

lemma inducedEdges_subset_edgeSet (S : Set V) : G.inducedEdges S ⊆ G.edgeSet :=
  fun _ he ↦ ((G.mem_inducedEdges_iff S _).mp he).1

lemma inducedEdges_mono {S T : Set V} (hST : S ⊆ T) : G.inducedEdges S ⊆ G.inducedEdges T :=
  fun _ he ↦ let ⟨h1, h2⟩ := (G.mem_inducedEdges_iff S _).mp he
    (G.mem_inducedEdges_iff T _).mpr ⟨h1, fun v hv ↦ hST (h2 v hv)⟩

@[simp] lemma inducedEdges_empty : G.inducedEdges ∅ = ∅ := by
  ext e; simp only [mem_inducedEdges_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _; induction e using Sym2.ind with | _ u v => exact fun h ↦ h u (Sym2.mem_mk_left u v)

@[simp] lemma inducedEdges_univ : G.inducedEdges Set.univ = G.edgeSet := by
  ext e; simp [mem_inducedEdges_iff]

/-- The induced edges on `S ∩ T` equal the intersection of the induced edge sets on `S` and `T`. -/
lemma inducedEdges_inter (S T : Set V) :
    G.inducedEdges S ∩ G.inducedEdges T = G.inducedEdges (S ∩ T) := by
  ext e; simp only [Set.mem_inter_iff, mem_inducedEdges_iff]
  exact ⟨fun ⟨⟨he, hS⟩, _, hT⟩ ↦ ⟨he, fun v hv ↦ ⟨hS v hv, hT v hv⟩⟩,
    fun ⟨he, hST⟩ ↦ ⟨⟨he, fun v hv ↦ (hST v hv).1⟩, ⟨he, fun v hv ↦ (hST v hv).2⟩⟩⟩

/-- The cardinality of `G.inducedEdges S` equals `(G.induce S).edgeSet.ncard`. -/
lemma ncard_inducedEdges (S : Set V) : (G.inducedEdges S).ncard = (G.induce S).edgeSet.ncard :=
  Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

/-- Inducing on `S` after deleting `s` deletes `Sym2.map Subtype.val ⁻¹' s` from `G.induce S`. -/
lemma induce_deleteEdges_eq_deleteEdges_preimage (s : Set (Sym2 V)) (S : Set V) :
    (G.deleteEdges s).induce S =
      (G.induce S).deleteEdges (Sym2.map (Subtype.val : S → V) ⁻¹' s) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; simp

/-- Deleting edges disjoint from `G.inducedEdges S` leaves `G.induce S` unchanged. -/
lemma induce_deleteEdges_of_disjoint {s : Set (Sym2 V)} {S : Set V}
    (h : Disjoint s (G.inducedEdges S)) : (G.deleteEdges s).induce S = G.induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj, and_iff_left_iff_imp]
  exact fun hadj hs ↦ h.le_bot ⟨hs, (G.mk_mem_inducedEdges_iff S u v).mpr ⟨hadj, hu, hv⟩⟩

/-- Deleting a single edge `e ∉ G.inducedEdges S` leaves `G.induce S` unchanged. -/
lemma induce_deleteEdges_singleton_of_notMem {e : Sym2 V} {S : Set V}
    (he : e ∉ G.inducedEdges S) : (G.deleteEdges {e}).induce S = G.induce S :=
  G.induce_deleteEdges_of_disjoint (Set.disjoint_singleton_left.mpr he)

/-- Deleting an edge `s(u, v)` whose endpoints lie in `S` commutes with inducing on `S`. -/
lemma induce_deleteEdges_singleton_of_mem {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.deleteEdges {s(u, v)}).induce S = (G.induce S).deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)} := by
  rw [induce_deleteEdges_eq_deleteEdges_preimage]; congr 1; ext e
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact (Sym2.map.injective Subtype.val_injective).eq_iff (b := s(⟨u, hu⟩, ⟨v, hv⟩))
end InducedEdges

/-! ### 2. Minimal Forbidden Induced Subgraphs -/

private lemma exists_notMem_of_ne_univ {α : Type*} {S : Set α} (hS : S ≠ Set.univ) :
    ∃ x : α, x ∉ S := not_forall.mp (mt Set.eq_univ_of_forall hS)

private noncomputable def induceInduceIso {V : Type*} (G : SimpleGraph V) (S : Set V) (U : Set S) :
    (G.induce S).induce U ≃g G.induce ((Subtype.val : S → V) '' U) :=
  { toEquiv := Equiv.Set.image (Subtype.val : S → V) U Subtype.val_injective, map_rel_iff' := .rfl }

private def induceSubsetIso {V : Type*} (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    G.induce S ≃g (G.induce T).induce {x : T | (x : V) ∈ S} :=
  { toEquiv := ⟨fun x ↦ ⟨⟨x.val, hST x.property⟩, x.property⟩, fun y ↦ ⟨y.val.val, y.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    map_rel_iff' := .rfl }

private def isoInducePreimage {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (S : Set V₂) : G₁.induce (e ⁻¹' S) ≃g G₂.induce S :=
  { toEquiv := ⟨fun x ↦ ⟨e x.val, x.property⟩, fun y ↦ ⟨e.symm y.val, by simp [y.property]⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.val), fun y ↦ Subtype.ext
          (e.apply_symm_apply y.val)⟩
    map_rel_iff' := e.map_rel_iff' }

private def comapSymmIso {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : G ≃g G.comap e.symm :=
  { toEquiv := e, map_rel_iff' := by simp }

private noncomputable def isoOfEmbeddingRangeUniv {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) (hr : Set.range f = Set.univ) : G ≃g H :=
  { toEquiv := Equiv.ofBijective f ⟨f.injective, Set.range_eq_univ.mp hr⟩
    map_rel_iff' := f.map_rel_iff' }

private def deleteEdgesSingletonIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a : Sym2 V) : G.deleteEdges {a} ≃g H.deleteEdges {Sym2.map e a} where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {u v} ↦ by
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, e.map_rel_iff, Set.mem_singleton_iff]
    exact and_congr_right' (not_congr ((Sym2.map.injective e.injective).eq_iff (a := s(u, v))))

private def induceDeleteEdgesSubsetIso {V : Type*} (G : SimpleGraph V) {A U : Set V} (hAU : A ⊆ U)
    (eU : Sym2 U) : ((G.induce U).deleteEdges {eU}).induce {x : U | (x : V) ∈ A} ≃g
      (G.deleteEdges {Sym2.map (Subtype.val : U → V) eU}).induce A where
  toEquiv := ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, hAU y.property⟩, y.property⟩, fun
      _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' := fun {x y} ↦ by
    dsimp only [Equiv.coe_fn_mk]
    simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj, Set.mem_singleton_iff]
    exact and_congr_right' (not_congr
      ((Sym2.map.injective Subtype.val_injective).eq_iff (a := s(x.val, y.val)) (b := eU)))

/-- A simple graph `H` is a **minimal forbidden induced subgraph** for `X` if `H ∉ X` and every
proper vertex subset of `H` induces a graph in `X`. -/
def IsForbiddenInducedSubgraph (X : GraphClass) {W : Type} (H : SimpleGraph W) : Prop :=
  ¬ X H ∧ ∀ (S : Set W), S ≠ Set.univ → X (H.induce S)

lemma isForbiddenInducedSubgraph_def (X : GraphClass) {W : Type} (H : SimpleGraph W) :
    IsForbiddenInducedSubgraph X H ↔ ¬ X H ∧ ∀ (S : Set W), S ≠ Set.univ → X (H.induce S) := Iff.rfl

lemma IsForbiddenInducedSubgraph.not_mem {X : GraphClass} {W : Type} {H : SimpleGraph W}
    (hH : IsForbiddenInducedSubgraph X H) : ¬ X H := hH.1

lemma IsForbiddenInducedSubgraph.induce_of_ne_univ {X : GraphClass} {W : Type}
    {H : SimpleGraph W} (hH : IsForbiddenInducedSubgraph X H) {S : Set W} (hS : S ≠ Set.univ) :
    X (H.induce S) := hH.2 S hS

/-- Isomorphism invariance of minimal forbidden induced subgraphs under `IsGraphClass X`. -/
lemma IsGraphClass.isForbiddenInducedSubgraph_iff {X : GraphClass} (hX : IsGraphClass X)
    {W₁ W₂ : Type} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    IsForbiddenInducedSubgraph X H₁ ↔ IsForbiddenInducedSubgraph X H₂ := by
  suffices ∀ {U₁ U₂ : Type} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂},
      G₁ ≃g G₂ → IsForbiddenInducedSubgraph X G₁ → IsForbiddenInducedSubgraph X G₂ from
    ⟨this e, this e.symm⟩
  intro U₁ U₂ G₁ G₂ φ hG₁; refine ⟨fun hG₂ ↦ hG₁.1 (hX.of_iso φ.symm hG₂), fun S hS ↦ ?_⟩
  have hpre : φ ⁻¹' S ≠ Set.univ := fun huniv ↦ hS (Set.eq_univ_of_forall fun y ↦ by
    simpa using (huniv ▸ Set.mem_univ (φ.symm y) : φ.symm y ∈ φ ⁻¹' S))
  exact hX.of_iso (isoInducePreimage φ S) (hG₁.2 (φ ⁻¹' S) hpre)

/-- For hereditary `X`, `H` is minimal forbidden iff `H ∉ X` and `H.induce {v}ᶜ ∈ X` for all `v`. -/
theorem isForbiddenInducedSubgraph_iff_induce_compl_singleton {X : GraphClass}
    (hX : IsHereditaryGraphClass X) {W : Type} (H : SimpleGraph W) :
    IsForbiddenInducedSubgraph X H ↔ ¬ X H ∧ ∀ v : W, X (H.induce {v}ᶜ) := by
  rw [isForbiddenInducedSubgraph_def]
  refine and_congr_right' ⟨fun h v ↦ h {v}ᶜ (fun huniv ↦ ?_), fun h S hS ↦ ?_⟩
  · exact (huniv ▸ Set.mem_univ v : v ∈ ({v}ᶜ : Set W)) (Set.mem_singleton v)
  · obtain ⟨v, hv⟩ := exists_notMem_of_ne_univ hS
    have hsub : S ⊆ {v}ᶜ := fun x hx hxv ↦ hv (Set.mem_singleton_iff.mp hxv ▸ hx)
    exact hX.isGraphClass.of_iso (induceSubsetIso H hsub).symm (hX.induce (H.induce {v}ᶜ) _ (h v))

/-- For hereditary `X`, finite `H` is minimal forbidden iff `H ∉ X` and every non-isomorphic finite
induced subgraph `K ⊴ H` lies in `X`. -/
theorem isForbiddenInducedSubgraph_iff_forall_isIndContained_of_finite {X : GraphClass}
    (hX : IsHereditaryGraphClass X) {W : Type} [Finite W] (H : SimpleGraph W) :
    IsForbiddenInducedSubgraph X H ↔
      ¬ X H ∧ ∀ ⦃U : Type⦄ [Finite U] (K : SimpleGraph U), (K ⊴ H) → IsEmpty (K ≃g H) → X K := by
  rw [isForbiddenInducedSubgraph_def]
  refine and_congr_right' ⟨fun h U _ K ⟨f⟩ hne ↦ ?_, fun h S hS ↦ ?_⟩
  · have hrange : Set.range f ≠ Set.univ := fun hr ↦ hne.false (isoOfEmbeddingRangeUniv f hr)
    have hiso : K ≃g H.induce (Set.range f) :=
      ⟨Equiv.ofInjective f f.injective, fun {_ _} ↦ f.map_rel_iff'⟩
    exact hX.isGraphClass.of_iso hiso.symm (h (Set.range f) hrange)
  · refine h (H.induce S) ⟨Embedding.induce S⟩ ⟨fun e ↦ hS ?_⟩
    have hsurj : Function.Surjective ((Subtype.val : S → W) ∘ e.symm) :=
      Finite.surjective_of_injective (Subtype.val_injective.comp e.symm.injective)
    exact Set.eq_univ_of_forall fun w ↦ by obtain ⟨x, rfl⟩ := hsurj w; exact (e.symm x).property

/-- Three equivalent characterizations of minimal forbidden induced subgraphs on finite graphs. -/
theorem isForbiddenInducedSubgraph_tfae {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {W : Type} [Finite W] (H : SimpleGraph W) :
    [IsForbiddenInducedSubgraph X H, ¬ X H ∧ ∀ v : W, X (H.induce {v}ᶜ),
      ¬ X H ∧ ∀ ⦃U : Type⦄ [Finite U] (K : SimpleGraph U),
        (K ⊴ H) → IsEmpty (K ≃g H) → X K].TFAE := by
  tfae_have 1 ↔ 2 := isForbiddenInducedSubgraph_iff_induce_compl_singleton hX H
  tfae_have 1 ↔ 3 := isForbiddenInducedSubgraph_iff_forall_isIndContained_of_finite hX H
  tfae_finish

/-- Proper-subset minimality: if `G.induce S ∉ X`, `G.induce T` is minimal forbidden for `X`, and
`S ⊆ T`, then `S = T`. -/
theorem eq_of_not_mem_induce_of_isForbiddenInducedSubgraph {X : GraphClass} (hX : IsGraphClass X)
    {V : Type} {G : SimpleGraph V} {S T : Set V} (hS : ¬ X (G.induce S))
    (hT : IsForbiddenInducedSubgraph X (G.induce T)) (hST : S ⊆ T) : S = T := by
  by_contra hne; refine hS (hX.of_iso (induceSubsetIso G hST).symm (hT.induce_of_ne_univ ?_))
  exact fun huniv ↦ hne (Set.Subset.antisymm hST fun v hvT ↦
    (huniv ▸ Set.mem_univ (⟨v, hvT⟩ : T) : (⟨v, hvT⟩ : T) ∈ {x : T | (x : V) ∈ S}))

/-- Distinct subsets inducing minimal forbidden induced subgraphs are inclusion-incomparable. -/
theorem IsForbiddenInducedSubgraph.not_subset_of_ne {X : GraphClass} (hX : IsGraphClass X)
    {V : Type} {G : SimpleGraph V} {S T : Set V} (hS : IsForbiddenInducedSubgraph X (G.induce S))
    (hT : IsForbiddenInducedSubgraph X (G.induce T)) (hST : S ≠ T) : ¬ (S ⊆ T) :=
  fun hsub ↦ hST (eq_of_not_mem_induce_of_isForbiddenInducedSubgraph hX hS.not_mem hT hsub)

/-- Distinct subsets inducing minimal forbidden subgraphs meet in strictly fewer vertices. -/
theorem IsForbiddenInducedSubgraph.ncard_inter_lt_of_ne {X : GraphClass} (hX : IsGraphClass X)
    {V : Type} [Finite V] {G : SimpleGraph V} {S T : Set V}
    (hS : IsForbiddenInducedSubgraph X (G.induce S))
    (hT : IsForbiddenInducedSubgraph X (G.induce T)) (hST : S ≠ T) : (S ∩ T).ncard < S.ncard :=
  Set.ncard_lt_ncard (Set.inter_subset_left.ssubset_of_ne fun heq ↦
    hS.not_subset_of_ne hX hT hST (heq ▸ Set.inter_subset_right)) (Set.toFinite S)

/-- Antichain property: any induced containment from `H₁ ∉ X` into a minimal forbidden `H₂` is an
isomorphism. -/
theorem IsForbiddenInducedSubgraph.nonempty_iso_of_isIndContained {X : GraphClass}
    (hX : IsGraphClass X) {W₁ W₂ : Type} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hH₁ : ¬ X H₁) (hH₂ : IsForbiddenInducedSubgraph X H₂) (h : H₁ ⊴ H₂) : Nonempty (H₁ ≃g H₂) := by
  obtain ⟨f⟩ := h; have hiso : H₁ ≃g H₂.induce (Set.range f) :=
    ⟨Equiv.ofInjective f f.injective, fun {_ _} ↦ f.map_rel_iff'⟩
  exact ⟨isoOfEmbeddingRangeUniv f (Classical.byContradiction fun hne ↦
    hH₁ (hX.of_iso hiso.symm (hH₂.induce_of_ne_univ hne)))⟩

/-- Every finite graph outside hereditary `X` contains an induced minimal forbidden subgraph. -/
theorem exists_isForbiddenInducedSubgraph_induce_of_not_mem {X : GraphClass}
    (hX : IsHereditaryGraphClass X) {V : Type} [Finite V] {G : SimpleGraph V} (hG : ¬ X G) :
    ∃ S : Set V, IsForbiddenInducedSubgraph X (G.induce S) := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Set V, S.ncard = n ∧ ¬ X (G.induce S) :=
    ⟨(Set.univ : Set V).ncard, Set.univ, rfl,
      fun huniv ↦ hG (hX.isGraphClass.of_iso (induceUnivIso G) huniv)⟩
  obtain ⟨S, hScard, hSnot⟩ := Nat.find_spec hex; refine ⟨S, hSnot, fun U hU ↦ ?_⟩
  have hssub : (Subtype.val : S → V) '' U ⊂ S := by
    refine (show (Subtype.val : S →
        V) '' U ⊆ S from fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property).ssubset_of_ne
      fun heq ↦ ?_
    obtain ⟨x, hx⟩ := exists_notMem_of_ne_univ hU
    rcases (heq.symm ▸ x.property : (x : V) ∈ (Subtype.val : S → V) '' U) with ⟨y, hy, hyx⟩
    exact hx (Subtype.ext hyx ▸ hy)
  have hlt : ((Subtype.val : S → V) '' U).ncard < Nat.find hex :=
    hScard ▸ Set.ncard_lt_ncard hssub (Set.toFinite S)
  exact hX.isGraphClass.of_iso (induceInduceIso G S U).symm
    (Classical.byContradiction fun hnotU' ↦ Nat.find_min hex hlt ⟨_, rfl, hnotU'⟩)

/-- A finite graph lies in hereditary `X` iff no subset induces a minimal forbidden subgraph. -/
theorem mem_iff_not_exists_isForbiddenInducedSubgraph_induce {X : GraphClass}
    (hX : IsHereditaryGraphClass X) {V : Type} [Finite V] (G : SimpleGraph V) :
    X G ↔ ¬ ∃ S : Set V, IsForbiddenInducedSubgraph X (G.induce S) :=
  ⟨fun hG ⟨S, hS⟩ ↦ hS.not_mem (hX.induce G S hG), fun hno ↦ Classical.byContradiction
    fun hG ↦ hno (exists_isForbiddenInducedSubgraph_induce_of_not_mem hX hG)⟩

/-- A finite graph lies in hereditary `X` iff it is induced-`H`-free for all finite minimal
forbidden induced subgraphs `H` for `X`. -/
theorem mem_iff_forall_isForbiddenInducedSubgraph_free {X : GraphClass}
    (hX : IsHereditaryGraphClass X) {V : Type} [Finite V] (G : SimpleGraph V) :
    X G ↔ ∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H → G.IsInducedSubgraphFree H := by
  rw [mem_iff_not_exists_isForbiddenInducedSubgraph_induce hX]
  refine ⟨fun hno W _ H hH hcont ↦ hno (exists_isForbiddenInducedSubgraph_induce_of_not_mem hX
    (fun hG ↦ hH.not_mem (hX.of_isIndContained hcont hG))),
    fun hfree ⟨S, hS⟩ ↦ hfree (G.induce S) hS ⟨Embedding.induce S⟩⟩

/-! ### 3. Isomorphism Classes of Finite Simple Graphs and Finite Forbidden Families -/

/-- The set of isomorphism classes of finite minimal forbidden induced subgraphs for `X`. -/
@[expose] def forbiddenInducedIsoClasses (X : GraphClass) : Set FinGraphIso :=
  {C | ∃ A : Σ n : ℕ, SimpleGraph (Fin n),
    FinGraphIso.mk A = C ∧ IsForbiddenInducedSubgraph X A.2}

lemma forbiddenInducedIsoClasses_def (X : GraphClass) : forbiddenInducedIsoClasses X =
    {C | ∃ A : Σ n : ℕ, SimpleGraph (Fin n),
      FinGraphIso.mk A = C ∧ IsForbiddenInducedSubgraph X A.2} := rfl

lemma mem_forbiddenInducedIsoClasses_iff (X : GraphClass) (C : FinGraphIso) :
    C ∈ forbiddenInducedIsoClasses X ↔
      ∃ A : Σ n : ℕ, SimpleGraph (Fin n),
        FinGraphIso.mk A = C ∧ IsForbiddenInducedSubgraph X A.2 := Iff.rfl

lemma IsGraphClass.mk_mem_forbiddenInducedIsoClasses_iff {X : GraphClass} (hX : IsGraphClass X)
    (A : Σ n : ℕ, SimpleGraph (Fin n)) :
    FinGraphIso.mk A ∈ forbiddenInducedIsoClasses X ↔ IsForbiddenInducedSubgraph X A.2 :=
  ⟨fun ⟨_, hBA, hB⟩ ↦ let ⟨e⟩ := mk_eq_mk_finGraphIso_iff.mp hBA
    (hX.isForbiddenInducedSubgraph_iff e).mp hB, fun hA ↦ ⟨A, rfl, hA⟩⟩

lemma IsGraphClass.toFinGraphIso_mem_forbiddenInducedIsoClasses_iff {X : GraphClass}
    (hX : IsGraphClass X) {W : Type} [Finite W] (H : SimpleGraph W) :
    toFinGraphIso H ∈ forbiddenInducedIsoClasses X ↔ IsForbiddenInducedSubgraph X H := by
  rw [toFinGraphIso_def, hX.mk_mem_forbiddenInducedIsoClasses_iff]
  exact hX.isForbiddenInducedSubgraph_iff (Iso.comap (Finite.equivFin W).symm H)

/-- A graph class `X` **has finitely many minimal forbidden induced subgraphs** if the set of
isomorphism classes of its finite minimal forbidden induced subgraphs is finite. -/
def HasFiniteForbiddenInducedSubgraphs (X : GraphClass) : Prop :=
  (forbiddenInducedIsoClasses X).Finite

lemma hasFiniteForbiddenInducedSubgraphs_def (X : GraphClass) :
    HasFiniteForbiddenInducedSubgraphs X ↔ (forbiddenInducedIsoClasses X).Finite := Iff.rfl

private def finGraphIsoOrder : FinGraphIso → ℕ :=
  Quotient.lift (s := finGraphIsoSetoid) (fun A : Σ n : ℕ, SimpleGraph (Fin n) ↦ A.1)
    fun _ _ ⟨e⟩ ↦ by simpa using Fintype.card_congr e.toEquiv

private instance instFiniteSimpleGraph {W : Type*} [Finite W] : Finite (SimpleGraph W) :=
  Finite.of_injective (fun G : SimpleGraph W ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h

private lemma to_sigmaFinGraph {W : Type} [Finite W] (H : SimpleGraph W) :
    ∃ A : Σ n : ℕ, SimpleGraph (Fin n), A.1 = Nat.card W ∧ Nonempty (H ≃g A.2) := by
  let _ := Fintype.ofFinite W
  let e : W ≃ Fin (Nat.card W) := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  exact ⟨⟨Nat.card W, H.comap e.symm⟩, rfl, ⟨comapSymmIso H e⟩⟩

/-- Equivalent characterizations of `HasFiniteForbiddenInducedSubgraphs X` for hereditary `X`. -/
theorem hasFiniteForbiddenInducedSubgraphs_tfae {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    [HasFiniteForbiddenInducedSubgraphs X,
      ∃ N : ℕ, ∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W),
        IsForbiddenInducedSubgraph X H → Nat.card W ≤ N,
      ∃ (k : ℕ) (F : Fin k → Σ n : ℕ, SimpleGraph (Fin n)),
        (∀ i, IsForbiddenInducedSubgraph X (F i).2) ∧
        ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G ↔ ∀ i, G.IsInducedSubgraphFree (F i).2,
      ∃ (ι : Type) (_ : Finite ι) (W : ι → Type) (_ : ∀ i, Finite (W i))
        (F : ∀ i, SimpleGraph (W i)), ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
          X G ↔ ∀ i, G.IsInducedSubgraphFree (F i)].TFAE := by
  tfae_have 1 → 2 := by
    intro hfin; obtain ⟨N, hN⟩ := (hfin.image finGraphIsoOrder).bddAbove
    refine ⟨N, fun W _ H hH ↦ ?_⟩; obtain ⟨A, hAcard, ⟨e⟩⟩ := to_sigmaFinGraph H
    have hmem : FinGraphIso.mk A ∈ forbiddenInducedIsoClasses X :=
      ⟨A, rfl, (hX.isGraphClass.isForbiddenInducedSubgraph_iff e).mp hH⟩
    simpa [finGraphIsoOrder, FinGraphIso.mk_def, hAcard] using hN ⟨FinGraphIso.mk A, hmem, rfl⟩
  tfae_have 2 → 1 := by
    rintro ⟨N, hN⟩
    refine (Set.finite_range (fun b : Σ m : Fin (N + 1), SimpleGraph (Fin m.val) ↦
      FinGraphIso.mk ⟨b.1.val, b.2⟩)).subset fun C ⟨A, hC, hA⟩ ↦ ?_
    exact hC ▸ ⟨⟨⟨A.1, Nat.lt_succ_of_le (by simpa using hN A.2 hA)⟩, A.2⟩, rfl⟩
  tfae_have 2 → 3 := by
    rintro ⟨N, hN⟩
    let P := {b : Σ m : Fin (N + 1), SimpleGraph (Fin m.val) // IsForbiddenInducedSubgraph X b.2}
    let _ := Fintype.ofFinite P; let eP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
    refine ⟨Fintype.card P, fun i ↦ ⟨(eP i).val.1.val, (eP i).val.2⟩, fun i ↦
        (eP i).property, fun V _ G ↦ ?_⟩
    rw [mem_iff_forall_isForbiddenInducedSubgraph_free hX]
    refine ⟨fun h i ↦ h (eP i).val.2 (eP i).property, fun h W _ H hH ↦ ?_⟩
    obtain ⟨A, hAcard, ⟨e⟩⟩ := to_sigmaFinGraph H
    let p : P := ⟨⟨⟨A.1, Nat.lt_succ_of_le (hAcard ▸ hN H hH)⟩, A.2⟩,
      (hX.isGraphClass.isForbiddenInducedSubgraph_iff e).mp hH⟩
    have hp := h (eP.symm p); dsimp only at hp; rw [Equiv.apply_symm_apply] at hp
    exact (e.isInducedSubgraphFree_iff_right G).mpr hp
  tfae_have 3 → 4 := fun ⟨k, F, _, hiff⟩ ↦
    ⟨Fin k, inferInstance, fun i ↦ Fin (F i).1, fun _ ↦ inferInstance, fun i ↦ (F i).2, hiff⟩
  tfae_have 4 → 2 := by
    rintro ⟨ι, hι, W, hW, F, hiff⟩
    obtain ⟨N, hN⟩ := (Set.finite_range (fun i : ι ↦ Nat.card (W i))).bddAbove
    refine ⟨N, fun U _ H hH ↦ ?_⟩
    have hnot : ¬ ∀ i, H.IsInducedSubgraphFree (F i) := mt (hiff H).mpr hH.not_mem
    push Not at hnot; obtain ⟨i, hi⟩ := hnot; rw [isInducedSubgraphFree_def, not_not] at hi
    have hnotFi : ¬ X (F i) := fun hFi ↦ ((hiff (F i)).mp hFi i) ⟨Embedding.refl⟩
    obtain ⟨e⟩ := hH.nonempty_iso_of_isIndContained hX.isGraphClass hnotFi hi
    exact (Nat.card_congr e.toEquiv).symm ▸ hN ⟨i, rfl⟩
  tfae_finish

/-- Hereditary `X` has finitely many minimal forbidden induced subgraphs iff their orders are
uniformly bounded. -/
theorem hasFiniteForbiddenInducedSubgraphs_iff_exists_natCard_bound {X : GraphClass}
    (hX : IsHereditaryGraphClass X) :
    HasFiniteForbiddenInducedSubgraphs X ↔ ∃ N : ℕ, ∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H → Nat.card W ≤ N :=
  (hasFiniteForbiddenInducedSubgraphs_tfae hX).out 1 2

/-- Hereditary `X` has finitely many minimal forbidden induced subgraphs iff it is characterized on
finite graphs by finitely many minimal forbidden induced subgraphs on `Fin n`. -/
theorem hasFiniteForbiddenInducedSubgraphs_iff_exists_fin_forbidden_family {X : GraphClass}
    (hX : IsHereditaryGraphClass X) : HasFiniteForbiddenInducedSubgraphs X ↔
      ∃ (k : ℕ) (F : Fin k → Σ n : ℕ, SimpleGraph (Fin n)),
        (∀ i, IsForbiddenInducedSubgraph X (F i).2) ∧
        ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G ↔ ∀ i, G.IsInducedSubgraphFree (F i).2 :=
  (hasFiniteForbiddenInducedSubgraphs_tfae hX).out 1 3

/-- Hereditary `X` has finitely many minimal forbidden induced subgraphs iff it agrees on finite
graphs with `Free(F)` for a finite family of finite graphs. -/
theorem hasFiniteForbiddenInducedSubgraphs_iff_exists_finite_free_family {X : GraphClass}
    (hX : IsHereditaryGraphClass X) : HasFiniteForbiddenInducedSubgraphs X ↔
      ∃ (ι : Type) (_ : Finite ι) (W : ι → Type) (_ : ∀ i, Finite (W i))
        (F : ∀ i, SimpleGraph (W i)),
        ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G ↔ ∀ i, G.IsInducedSubgraphFree (F i) :=
  (hasFiniteForbiddenInducedSubgraphs_tfae hX).out 1 4

/-- The set of vertex counts of finite minimal forbidden induced subgraphs for `X`. -/
@[expose] def forbiddenInducedVertexCounts (X : GraphClass) : Set ℕ :=
  {n | ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
    IsForbiddenInducedSubgraph X H ∧ Nat.card W = n}

lemma forbiddenInducedVertexCounts_def (X : GraphClass) :
    forbiddenInducedVertexCounts X = {n | ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H ∧ Nat.card W = n} := rfl

lemma mem_forbiddenInducedVertexCounts_iff (X : GraphClass) (n : ℕ) :
    n ∈ forbiddenInducedVertexCounts X ↔ ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H ∧ Nat.card W = n := Iff.rfl

/-- The set of edge counts of finite minimal forbidden induced subgraphs for `X`. -/
@[expose] def forbiddenInducedEdgeCounts (X : GraphClass) : Set ℕ :=
  {m | ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
    IsForbiddenInducedSubgraph X H ∧ H.edgeSet.ncard = m}

lemma forbiddenInducedEdgeCounts_def (X : GraphClass) :
    forbiddenInducedEdgeCounts X = {m | ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H ∧ H.edgeSet.ncard = m} := rfl

lemma mem_forbiddenInducedEdgeCounts_iff (X : GraphClass) (m : ℕ) :
    m ∈ forbiddenInducedEdgeCounts X ↔ ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H ∧ H.edgeSet.ncard = m := Iff.rfl

private lemma ncard_edgeSet_le_sq_natCard {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.edgeSet.ncard ≤ Nat.card W * Nat.card W := by
  have hsurj : Function.Surjective (fun p : W × W ↦ s(p.1, p.2)) :=
    fun e ↦ Sym2.ind (fun u v ↦ ⟨(u, v), rfl⟩) e
  calc H.edgeSet.ncard ≤ (Set.univ : Set (Sym2 W)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Nat.card (Sym2 W) := Set.ncard_univ (Sym2 W)
    _ ≤ Nat.card (W × W) := Nat.card_le_card_of_surjective _ hsurj
    _ = Nat.card W * Nat.card W := Nat.card_prod W W

/-- Finiteness of vertex counts under `HasFiniteForbiddenInducedSubgraphs X`. -/
theorem finite_forbiddenInducedVertexCounts {X : GraphClass} (hX : IsHereditaryGraphClass X)
    (hfin : HasFiniteForbiddenInducedSubgraphs X) : (forbiddenInducedVertexCounts X).Finite := by
  obtain ⟨N, hN⟩ := (hasFiniteForbiddenInducedSubgraphs_iff_exists_natCard_bound hX).mp hfin
  exact (Set.finite_Iic N).subset fun _ ⟨_, _, H, hH, hcard⟩ ↦ hcard ▸ hN H hH

/-- Finiteness of edge counts under `HasFiniteForbiddenInducedSubgraphs X`. -/
theorem finite_forbiddenInducedEdgeCounts {X : GraphClass} (hX : IsHereditaryGraphClass X)
    (hfin : HasFiniteForbiddenInducedSubgraphs X) : (forbiddenInducedEdgeCounts X).Finite := by
  obtain ⟨N, hN⟩ := (hasFiniteForbiddenInducedSubgraphs_iff_exists_natCard_bound hX).mp hfin
  refine (Set.finite_Iic (N * N)).subset fun _ ⟨_, _, H, hH, hcard⟩ ↦ ?_
  rw [Set.mem_Iic, ← hcard]
  exact (ncard_edgeSet_le_sq_natCard H).trans (Nat.mul_le_mul (hN H hH) (hN H hH))

lemma nonempty_forbiddenInducedEdgeCounts_iff (X : GraphClass) :
    (forbiddenInducedEdgeCounts X).Nonempty ↔ (forbiddenInducedVertexCounts X).Nonempty :=
  ⟨fun ⟨_, W, hW, H, hH, _⟩ ↦ ⟨Nat.card W, W, hW, H, hH, rfl⟩,
    fun ⟨_, W, hW, H, hH, _⟩ ↦ ⟨H.edgeSet.ncard, W, hW, H, hH, rfl⟩⟩

lemma nonempty_forbiddenInducedVertexCounts_iff_exists_not_mem {X : GraphClass}
    (hX : IsHereditaryGraphClass X) : (forbiddenInducedVertexCounts X).Nonempty ↔
      ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), ¬ X G := by
  refine ⟨fun ⟨_, W, hW, H, hH, _⟩ ↦ ⟨W, hW, H, hH.not_mem⟩, fun ⟨_, _, G, hG⟩ ↦ ?_⟩
  obtain ⟨S, hS⟩ := exists_isForbiddenInducedSubgraph_induce_of_not_mem hX hG
  exact ⟨Nat.card S, S, inferInstance, G.induce S, hS, rfl⟩

/-- Existence of a greatest vertex count `c` among finite minimal forbidden induced subgraphs. -/
theorem exists_isGreatest_forbiddenInducedVertexCounts {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (hfin : HasFiniteForbiddenInducedSubgraphs X)
    (hne : (forbiddenInducedVertexCounts X).Nonempty) :
    ∃ c : ℕ, IsGreatest (forbiddenInducedVertexCounts X) c :=
  ⟨_, hne.isGreatest_csSup (finite_forbiddenInducedVertexCounts hX hfin)⟩

/-- Existence of a greatest edge count `k` among finite minimal forbidden induced subgraphs. -/
theorem exists_isGreatest_forbiddenInducedEdgeCounts {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (hfin : HasFiniteForbiddenInducedSubgraphs X)
    (hne : (forbiddenInducedVertexCounts X).Nonempty) :
    ∃ k : ℕ, IsGreatest (forbiddenInducedEdgeCounts X) k :=
  ⟨_, ((nonempty_forbiddenInducedEdgeCounts_iff X).mpr hne).isGreatest_csSup
    (finite_forbiddenInducedEdgeCounts hX hfin)⟩

/-- If the maximum vertex count `c` is at most `1`, then the maximum edge count `k` is `0`. -/
theorem eq_zero_of_isGreatest_forbiddenInducedEdgeCounts_of_le_one {X : GraphClass} {c k : ℕ}
    (hc : IsGreatest (forbiddenInducedVertexCounts X) c)
    (hk : IsGreatest (forbiddenInducedEdgeCounts X) k) (hc1 : c ≤ 1) : k = 0 := by
  obtain ⟨W, hW, H, hH, rfl⟩ := hk.1
  have := Finite.card_le_one_iff_subsingleton.mp ((hc.2 ⟨W, hW, H, hH, rfl⟩).trans hc1)
  have hemp : H.edgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
      exact fun hadj ↦ H.ne_of_adj hadj (Subsingleton.elim u v)
  simp [hemp]

/-! ### 4. The Edge-Apex Operator and Forbidden Induced Subgraph Order Bounds -/

/-- The **edge-apex graph class** $\mathcal{X}^{\mathrm{epex}}$ consists of all graphs `G` that
either belong to `X` or yield a graph in `X` upon deleting a single edge of `G`. -/
@[expose] def EdgeApexClass (X : GraphClass) : GraphClass :=
  fun ⦃_⦄ G ↦ X G ∨ ∃ e ∈ G.edgeSet, X (G.deleteEdges {e})

lemma edgeApexClass_def (X : GraphClass) :
    EdgeApexClass X = fun ⦃_⦄ G ↦ X G ∨ ∃ e ∈ G.edgeSet, X (G.deleteEdges {e}) := rfl

@[simp, grind =] lemma edgeApexClass_apply (X : GraphClass) {V : Type} (G : SimpleGraph V) :
    EdgeApexClass X G ↔ X G ∨ ∃ e ∈ G.edgeSet, X (G.deleteEdges {e}) := Iff.rfl

lemma subset_edgeApexClass (X : GraphClass) : X.Subset (EdgeApexClass X) := fun _ _ h ↦ Or.inl h

lemma EdgeApexClass.mono {X Y : GraphClass} (hXY : X.Subset Y) :
    (EdgeApexClass X).Subset (EdgeApexClass Y) :=
  fun _ G h ↦ h.elim (fun hG ↦ Or.inl (hXY G hG))
    (fun ⟨e, he, hdel⟩ ↦ Or.inr ⟨e, he, hXY _ hdel⟩)

/-- Characterization of `EdgeApexClass X G` via deleting an explicit adjacent pair `s(u, v)`. -/
lemma edgeApexClass_iff_or_exists_adj (X : GraphClass) {V : Type} (G : SimpleGraph V) :
    EdgeApexClass X G ↔ X G ∨ ∃ u v : V, G.Adj u v ∧ X (G.deleteEdges {s(u, v)}) := by
  rw [edgeApexClass_apply]
  refine or_congr_right ⟨fun ⟨e, he, hdel⟩ ↦ ?_, fun ⟨u, v, hadj, hdel⟩ ↦ ⟨s(u, v), hadj, hdel⟩⟩
  induction e using Sym2.ind with | _ u v => exact ⟨u, v, he, hdel⟩

/-- If `X` is isomorphism-closed, then `EdgeApexClass X` is isomorphism-closed. -/
lemma IsGraphClass.edgeApexClass {X : GraphClass} (hX : IsGraphClass X) :
    IsGraphClass (EdgeApexClass X) := by
  intro V W G H φ hG; rcases hG with hG | ⟨e, he, hdel⟩
  · exact Or.inl (hX.of_iso φ hG)
  · refine Or.inr ⟨Sym2.map φ e, ?_, hX.of_iso (deleteEdgesSingletonIso φ e) hdel⟩
    induction e using Sym2.ind with | _ u v => exact φ.map_rel_iff.mpr he

/-- If `X` is a hereditary graph class, then `EdgeApexClass X` is a hereditary graph class. -/
theorem IsHereditaryGraphClass.edgeApexClass {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    IsHereditaryGraphClass (EdgeApexClass X) := by
  refine ⟨hX.isGraphClass.edgeApexClass, fun V G S hG ↦ ?_⟩; rcases hG with hG | ⟨e, _, hdel⟩
  · exact Or.inl (hX.induce G S hG)
  · have hind : X ((G.deleteEdges {e}).induce S) := hX.induce (G.deleteEdges {e}) S hdel
    by_cases heS : e ∈ G.inducedEdges S
    · induction e using Sym2.ind with | _ u v =>
        obtain ⟨hadj, hu, hv⟩ := (G.mk_mem_inducedEdges_iff S u v).mp heS
        rw [G.induce_deleteEdges_singleton_of_mem hu hv] at hind
        exact Or.inr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, hind⟩
    · exact Or.inl (G.induce_deleteEdges_singleton_of_notMem heS ▸ hind)

private lemma union_iUnion_eq_univ_of_deleteEdges_not_mem {X : GraphClass}
    (hX : IsHereditaryGraphClass X) {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) {S T : Set V}
    (hS : ¬ X (G.induce S)) (hT : ¬ X (G.induce T))
    (F : ↑(G.inducedEdges S ∩ G.inducedEdges T) → Set V)
    (hF : ∀ e, ¬ X ((G.deleteEdges {e.val}).induce (F e))) : (S ∪ T) ∪ (⋃ e, F e) = Set.univ := by
  by_contra hne; let U : Set V := (S ∪ T) ∪ (⋃ e, F e)
  have hSU : S ⊆ U := Set.subset_union_left.trans Set.subset_union_left
  have hTU : T ⊆ U := Set.subset_union_right.trans Set.subset_union_left
  rcases hG.induce_of_ne_univ hne with hXU | ⟨eU, _, hdelU⟩
  · exact hS (hX.isGraphClass.of_iso (induceSubsetIso G hSU).symm (hX.induce _ _ hXU))
  · let e₀ : Sym2 V := Sym2.map (Subtype.val : U → V) eU
    by_cases heS : e₀ ∈ G.inducedEdges S
    · by_cases heT : e₀ ∈ G.inducedEdges T
      · let idx : ↑(G.inducedEdges S ∩ G.inducedEdges T) := ⟨e₀, heS, heT⟩
        have hFU : F idx ⊆ U := (Set.subset_iUnion F idx).trans Set.subset_union_right
        exact hF idx (hX.isGraphClass.of_iso (induceDeleteEdgesSubsetIso G hFU eU)
          (hX.induce _ _ hdelU))
      · have hmem : X ((G.deleteEdges {e₀}).induce T) :=
          hX.isGraphClass.of_iso (induceDeleteEdgesSubsetIso G hTU eU) (hX.induce _ _ hdelU)
        exact hT (G.induce_deleteEdges_singleton_of_notMem heT ▸ hmem)
    · have hmem : X ((G.deleteEdges {e₀}).induce S) :=
        hX.isGraphClass.of_iso (induceDeleteEdgesSubsetIso G hSU eU) (hX.induce _ _ hdelU)
      exact hS (G.induce_deleteEdges_singleton_of_notMem heS ▸ hmem)

/-- In a minimal forbidden induced subgraph `G` for `EdgeApexClass X` (with `X` hereditary), any
two subsets `S, T` with `G.induce S ∉ X`, `G.induce T ∉ X`, and edge-disjoint induced subgraphs
cover `Set.univ`. -/
theorem eq_univ_of_edgeDisjoint_not_mem {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {V : Type} {G : SimpleGraph V} (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G)
    {S T : Set V} (hS : ¬ X (G.induce S)) (hT : ¬ X (G.induce T))
    (hdisj : Disjoint (G.inducedEdges S) (G.inducedEdges T)) : S ∪ T = Set.univ := by
  simpa using union_iUnion_eq_univ_of_deleteEdges_not_mem hX hG hS hT (fun _ ↦ ∅)
    fun e ↦ False.elim (hdisj.le_bot e.property)

private lemma two_le_ncard_of_mem_inducedEdges {V : Type*} [Finite V] {G : SimpleGraph V}
    {A : Set V} {e : Sym2 V} (he : e ∈ G.inducedEdges A) : 2 ≤ A.ncard := by
  induction e using Sym2.ind with | _ u v =>
    obtain ⟨hadj, hu, hv⟩ := (G.mk_mem_inducedEdges_iff A u v).mp he
    calc 2 = ({u, v} : Set V).ncard := (Set.ncard_pair (G.ne_of_adj hadj)).symm
      _ ≤ A.ncard := Set.ncard_le_ncard (fun _ hw ↦ hw.elim (· ▸ hu) (· ▸ hv)) (Set.toFinite A)

private lemma two_le_ncard_inter_or_union_eq_univ {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) {S F : Set V} {e : Sym2 V}
    (hS : ¬ X (G.induce S)) (heS : e ∈ G.inducedEdges S)
    (hF : IsForbiddenInducedSubgraph X ((G.deleteEdges {e}).induce F)) :
    2 ≤ (F ∩ S).ncard ∨ (IsForbiddenInducedSubgraph X (G.induce F) ∧ S ∪ F = Set.univ) := by
  by_cases heF : e ∈ G.inducedEdges F
  · have heFS : e ∈ G.inducedEdges (F ∩ S) := G.inducedEdges_inter F S ▸ ⟨heF, heS⟩
    exact Or.inl (two_le_ncard_of_mem_inducedEdges heFS)
  · have hFG : IsForbiddenInducedSubgraph X (G.induce F) :=
      G.induce_deleteEdges_singleton_of_notMem heF ▸ hF
    by_cases hdisj : Disjoint (G.inducedEdges S) (G.inducedEdges F)
    · exact Or.inr ⟨hFG, eq_univ_of_edgeDisjoint_not_mem hX hG hS hFG.not_mem hdisj⟩
    · obtain ⟨e', he'S, he'F⟩ := Set.not_disjoint_iff.mp hdisj
      have he'FS : e' ∈ G.inducedEdges (F ∩ S) := G.inducedEdges_inter F S ▸ ⟨he'F, he'S⟩
      exact Or.inl (two_le_ncard_of_mem_inducedEdges he'FS)

private lemma union_iUnion_sdiff_eq {V ι : Type*} (B : Set V) (F : ι → Set V) :
    B ∪ (⋃ i, F i \ B) = B ∪ (⋃ i, F i) := by
  ext v; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨i, hi, _⟩ ↦ Or.inr ⟨i, hi⟩,
    fun h ↦ h.elim Or.inl fun ⟨i, hi⟩ ↦ by_cases Or.inl fun hvB ↦ Or.inr ⟨i, hi, hvB⟩⟩

private lemma ncard_iUnion_sdiff_le {ι V : Type*} [Finite ι] [Finite V] (F : ι → Set V) (B : Set V)
    {c : ℕ} (hFc : ∀ i, (F i).ncard ≤ c) (h2 : ∀ i, 2 ≤ (F i ∩ B).ncard) :
    (⋃ i, F i \ B).ncard ≤ Nat.card ι * (c - 2) := by
  let _ := Fintype.ofFinite ι; have hle : ∀ i, (F i \ B).ncard ≤ c - 2 := fun i ↦ by
    have heq : F i \ B = F i \ (F i ∩ B) := by ext; simp
    rw [heq, Set.ncard_sdiff Set.inter_subset_left]; have := hFc i; have := h2 i; omega
  calc (⋃ i, F i \ B).ncard ≤ ∑ i : ι, (F i \ B).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : ι, (c - 2) := Finset.sum_le_sum fun i _ ↦ hle i
    _ = Nat.card ι * (c - 2) := by simp [Nat.card_eq_fintype_card]

private lemma edge_cover_dichotomy {X : GraphClass} (hX : IsHereditaryGraphClass X) {c : ℕ}
    (hc : ∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H → Nat.card W ≤ c)
    {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) {S T : Set V}
    (hS : ¬ X (G.induce S)) (hT : ¬ X (G.induce T)) :
    (∃ e ∈ G.inducedEdges S ∩ G.inducedEdges T, ∃ F : Set V,
      IsForbiddenInducedSubgraph X ((G.deleteEdges {e}).induce F) ∧ F.ncard ≤ c ∧
      S ∪ F = Set.univ) ∨
    Nat.card V ≤ (S ∪ T).ncard + (G.inducedEdges S ∩ G.inducedEdges T).ncard * (c - 2) := by
  classical
  let E₀ : Set (Sym2 V) := G.inducedEdges S ∩ G.inducedEdges T
  choose F hF using fun e : E₀ ↦ exists_isForbiddenInducedSubgraph_induce_of_not_mem hX
    (fun hd ↦ hG.not_mem (Or.inr ⟨e.val, G.inducedEdges_subset_edgeSet S e.property.1, hd⟩))
  have hFc : ∀ e : E₀, (F e).ncard ≤ c := fun e ↦ hc _ (hF e)
  by_cases hex : ∃ e : E₀, ¬ (2 ≤ (F e ∩ S).ncard)
  · obtain ⟨e, he⟩ := hex
    rcases two_le_ncard_inter_or_union_eq_univ hX hG hS e.property.1 (hF e) with h2 | ⟨_, huniv⟩
    · exact absurd h2 he
    · exact Or.inl ⟨e.val, e.property, F e, hF e, hFc e, huniv⟩
  · push Not at hex; right
    have huniv : (S ∪ T) ∪ (⋃ e : E₀, F e \ (S ∪ T)) = Set.univ := by
      rw [union_iUnion_sdiff_eq]
      exact union_iUnion_eq_univ_of_deleteEdges_not_mem hX hG hS hT F fun e ↦ (hF e).not_mem
    have h2ST : ∀ e : E₀, 2 ≤ (F e ∩ (S ∪ T)).ncard := fun e ↦ (hex e).trans (Set.ncard_le_ncard
      (Set.inter_subset_inter_right (F e) Set.subset_union_left) (Set.toFinite _))
    calc Nat.card V = ((S ∪ T) ∪ (⋃ e : E₀, F e \ (S ∪ T))).ncard := by rw [huniv, Set.ncard_univ]
      _ ≤ (S ∪ T).ncard + (⋃ e : E₀, F e \ (S ∪ T)).ncard := Set.ncard_union_le _ _
      _ ≤ (S ∪ T).ncard + E₀.ncard * (c - 2) :=
        Nat.add_le_add_left (ncard_iUnion_sdiff_le F (S ∪ T) hFc h2ST) _

/-- General upper-bound form of the order bound on minimal forbidden induced subgraphs for
`EdgeApexClass X`. -/
theorem natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_le {X : GraphClass}
    (hX : IsHereditaryGraphClass X) {c k : ℕ}
    (hc : ∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H → Nat.card W ≤ c)
    (hk : ∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H → H.edgeSet.ncard ≤ k)
    {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) :
    Nat.card V ≤ max (2 * c) (c + k * (c - 2)) := by
  obtain ⟨S, hS⟩ := exists_isForbiddenInducedSubgraph_induce_of_not_mem hX
    (fun hXG ↦ hG.not_mem (Or.inl hXG))
  have hSc : S.ncard ≤ c := hc (G.induce S) hS
  have hSk : (G.inducedEdges S).ncard ≤ k := G.ncard_inducedEdges S ▸ hk (G.induce S) hS
  rcases edge_cover_dichotomy hX hc hG hS.not_mem hS.not_mem with ⟨_, _, F, _, hFc, huniv⟩ | hcov
  · refine (?_ : Nat.card V ≤ 2 * c).trans (le_max_left _ _)
    calc Nat.card V = (S ∪ F).ncard := by rw [huniv, Set.ncard_univ]
      _ ≤ S.ncard + F.ncard := Set.ncard_union_le S F
      _ ≤ 2 * c := by omega
  · rw [Set.union_self, Set.inter_self] at hcov
    exact (hcov.trans (Nat.add_le_add hSc (Nat.mul_le_mul_right (c - 2) hSk))).trans
      (le_max_right _ _)

/-- Order bound for minimal forbidden induced subgraphs of `EdgeApexClass X`: if `c` and `k` are
the greatest vertex and edge counts among finite minimal forbidden induced subgraphs for a
hereditary graph class `X`, then every finite minimal forbidden induced subgraph `G` for
`EdgeApexClass X` has at most `max (2 * c) (c + k * (c - 2))` vertices. -/
theorem natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass
    {X : GraphClass} (hX : IsHereditaryGraphClass X) {c k : ℕ}
    (hc : IsGreatest (forbiddenInducedVertexCounts X) c)
    (hk : IsGreatest (forbiddenInducedEdgeCounts X) k) {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) :
    Nat.card V ≤ max (2 * c) (c + k * (c - 2)) :=
  natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_le hX
    (fun W _ H hH ↦ hc.2 ⟨W, inferInstance, H, hH, rfl⟩)
    (fun W _ H hH ↦ hk.2 ⟨W, inferInstance, H, hH, rfl⟩) hG

/-- Integer-cast formulation of `natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass`. -/
theorem intCast_natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass
    {X : GraphClass} (hX : IsHereditaryGraphClass X) {c k : ℕ}
    (hc : IsGreatest (forbiddenInducedVertexCounts X) c)
    (hk : IsGreatest (forbiddenInducedEdgeCounts X) k) {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) :
    (Nat.card V : ℤ) ≤ max (2 * (c : ℤ)) ((c : ℤ) + (k : ℤ) * ((c : ℤ) - 2)) := by
  have hnat := natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass hX hc hk hG
  by_cases hc2 : 2 ≤ c
  · have hcast : ((max (2 * c) (c + k * (c - 2)) : ℕ) : ℤ) =
        max (2 * (c : ℤ)) ((c : ℤ) + (k : ℤ) * ((c : ℤ) - 2)) := by
      push_cast [Nat.cast_sub hc2]; rfl
    exact hcast ▸ Nat.cast_le.mpr hnat
  · have hk0 := eq_zero_of_isGreatest_forbiddenInducedEdgeCounts_of_le_one hc hk (by omega)
    subst hk0; exact (Nat.cast_le.mpr (by omega : Nat.card V ≤ 2 * c)).trans (by simp)

private lemma two_le_ncard_of_distinct_forbidden_pair {X : GraphClass}
    (hX : IsHereditaryGraphClass X) {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) {S T : Set V} (hST : S ≠ T)
    (hS : IsForbiddenInducedSubgraph X (G.induce S))
    (hT : IsForbiddenInducedSubgraph X (G.induce T)) : 2 ≤ S.ncard := by
  have hSne : (G.inducedEdges S).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hunivS : S = Set.univ := by
      simpa using eq_univ_of_edgeDisjoint_not_mem hX hG hS.not_mem hS.not_mem (by simp [hemp])
    exact hT.not_subset_of_ne hX.isGraphClass hS hST.symm (hunivS ▸ Set.subset_univ T)
  obtain ⟨e, he⟩ := hSne; exact two_le_ncard_of_mem_inducedEdges he

/-- General upper-bound form of the pair-intersection order bound for `EdgeApexClass X`. -/
theorem natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_distinct_pair_of_le
    {X : GraphClass} (hX : IsHereditaryGraphClass X) {c : ℕ}
    (hc : ∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W),
      IsForbiddenInducedSubgraph X H → Nat.card W ≤ c)
    {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) {S T : Set V} (hST : S ≠ T)
    (hS : IsForbiddenInducedSubgraph X (G.induce S))
    (hT : IsForbiddenInducedSubgraph X (G.induce T)) :
    Nat.card V ≤ c + (c - (S ∩ T).ncard) +
      (G.inducedEdges S ∩ G.inducedEdges T).ncard * (c - 2) := by
  have hSc : S.ncard ≤ c := hc (G.induce S) hS; have hTc : T.ncard ≤ c := hc (G.induce T) hT
  have hnotST : ¬ (S ⊆ T) := hS.not_subset_of_ne hX.isGraphClass hT hST
  have hq_lt_S : (S ∩ T).ncard < S.ncard := hS.ncard_inter_lt_of_ne hX.isGraphClass hT hST
  have hc2 : 2 ≤ c := (two_le_ncard_of_distinct_forbidden_pair hX hG hST hS hT).trans hSc
  have hST_union : (S ∪ T).ncard ≤ c + (c - (S ∩ T).ncard) := by
    have := Set.ncard_union_add_ncard_inter S T; omega
  rcases edge_cover_dichotomy hX hc hG hS.not_mem hT.not_mem with
    ⟨e, he, F, hF, hFc, hunivS⟩ | hcov
  · have hkc : c - 2 ≤ (G.inducedEdges S ∩ G.inducedEdges T).ncard * (c - 2) :=
      Nat.le_mul_of_pos_left (c - 2) ((Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he⟩)
    by_cases hq2 : (S ∩ T).ncard + 2 ≤ c
    · calc Nat.card V = (S ∪ F).ncard := by rw [hunivS, Set.ncard_univ]
        _ ≤ S.ncard + F.ncard := Set.ncard_union_le S F
        _ ≤ c + (c - (S ∩ T).ncard) + (G.inducedEdges S ∩ G.inducedEdges T).ncard * (c - 2) := by
          omega
    · have hcq : c = (S ∩ T).ncard + 1 := by omega
      have hFS_ne : (S ∩ F).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hnoSF : ∀ x, x ∈ S → x ∈ F → False := fun x hxS hxF ↦ by
          have hmem : x ∈ S ∩ F := ⟨hxS, hxF⟩; rw [hemp] at hmem; exact hmem
        have hFT_le : (F ∩ T).ncard ≤ 1 := by
          calc (F ∩ T).ncard ≤ (T \ (S ∩ T)).ncard := Set.ncard_le_ncard
                (fun x ⟨hxF, hxT⟩ ↦ ⟨hxT, fun ⟨hxS, _⟩ ↦ hnoSF x hxS hxF⟩) (Set.toFinite _)
            _ = T.ncard - (S ∩ T).ncard := Set.ncard_sdiff Set.inter_subset_right
            _ ≤ 1 := by omega
        rcases two_le_ncard_inter_or_union_eq_univ hX hG hT.not_mem he.2 hF with h2T | ⟨_, hunivT⟩
        · omega
        · exact hnotST fun x hxS ↦ (hunivT ▸ Set.mem_univ x : x ∈ T ∪ F).elim id
            fun hxF ↦ (hnoSF x hxS hxF).elim
      have hFS_pos : 1 ≤ (S ∩ F).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hFS_ne
      have hadd := Set.ncard_union_add_ncard_inter S F
      calc Nat.card V = (S ∪ F).ncard := by rw [hunivS, Set.ncard_univ]
        _ ≤ c + (c - (S ∩ T).ncard) + (G.inducedEdges S ∩ G.inducedEdges T).ncard * (c - 2) := by
          omega
  · exact hcov.trans (Nat.add_le_add_right hST_union _)

/-- Pair-intersection order bound for `EdgeApexClass X`: if `c` is the greatest vertex count among
finite minimal forbidden induced subgraphs for hereditary `X`, and `S ≠ T` induce minimal
forbidden induced subgraphs for `X` inside a finite minimal forbidden induced subgraph `G` for
`EdgeApexClass X`, then
`Nat.card V ≤ c + (c - (S ∩ T).ncard) + (G.inducedEdges S ∩ G.inducedEdges T).ncard * (c - 2)`. -/
theorem natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_distinct_pair
    {X : GraphClass} (hX : IsHereditaryGraphClass X) {c : ℕ}
    (hc : IsGreatest (forbiddenInducedVertexCounts X) c) {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) {S T : Set V} (hST : S ≠ T)
    (hS : IsForbiddenInducedSubgraph X (G.induce S))
    (hT : IsForbiddenInducedSubgraph X (G.induce T)) :
    Nat.card V ≤ c + (c - (S ∩ T).ncard) +
      (G.inducedEdges S ∩ G.inducedEdges T).ncard * (c - 2) :=
  natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_distinct_pair_of_le hX
    (fun W _ H hH ↦ hc.2 ⟨W, inferInstance, H, hH, rfl⟩) hG hST hS hT

/-- Named-parameter form of
`natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_distinct_pair`. -/
theorem natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_pair_eq
    {X : GraphClass} (hX : IsHereditaryGraphClass X) {c q k : ℕ}
    (hc : IsGreatest (forbiddenInducedVertexCounts X) c) {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) {S T : Set V} (hST : S ≠ T)
    (hS : IsForbiddenInducedSubgraph X (G.induce S))
    (hT : IsForbiddenInducedSubgraph X (G.induce T))
    (hq : (S ∩ T).ncard = q) (hk : (G.inducedEdges S ∩ G.inducedEdges T).ncard = k) :
    Nat.card V ≤ c + (c - q) + k * (c - 2) := by
  subst hq hk
  exact natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_distinct_pair hX hc hG hST hS hT

/-- Unconditional integer-cast formulation of the pair-intersection order bound. -/
theorem intCast_natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_pair_eq
    {X : GraphClass} (hX : IsHereditaryGraphClass X) {c q k : ℕ}
    (hc : IsGreatest (forbiddenInducedVertexCounts X) c) {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass X) G) {S T : Set V} (hST : S ≠ T)
    (hS : IsForbiddenInducedSubgraph X (G.induce S))
    (hT : IsForbiddenInducedSubgraph X (G.induce T))
    (hq : (S ∩ T).ncard = q) (hk : (G.inducedEdges S ∩ G.inducedEdges T).ncard = k) :
    (Nat.card V : ℤ) ≤ (c : ℤ) + ((c : ℤ) - (q : ℤ)) + (k : ℤ) * ((c : ℤ) - 2) := by
  have hnat := natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_pair_eq
    hX hc hG hST hS hT hq hk
  have hSc : S.ncard ≤ c := hc.2 ⟨S, inferInstance, G.induce S, hS, rfl⟩
  have hqc : q < c := hq ▸ (hS.ncard_inter_lt_of_ne hX.isGraphClass hT hST).trans_le hSc
  have hc2 : 2 ≤ c := (two_le_ncard_of_distinct_forbidden_pair hX hG hST hS hT).trans hSc
  have hcast : ((c + (c - q) + k * (c - 2) : ℕ) : ℤ) =
      (c : ℤ) + ((c : ℤ) - (q : ℤ)) + (k : ℤ) * ((c : ℤ) - 2) := by
    push_cast [Nat.cast_sub hqc.le, Nat.cast_sub hc2]; rfl
  exact hcast ▸ Nat.cast_le.mpr hnat

/-- Hereditary closure and preservation of finite minimal forbidden induced subgraph sets under
`EdgeApexClass`. -/
theorem hasFiniteForbiddenInducedSubgraphs_edgeApexClass {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (hfin : HasFiniteForbiddenInducedSubgraphs X) :
    IsHereditaryGraphClass (EdgeApexClass X) ∧
      HasFiniteForbiddenInducedSubgraphs (EdgeApexClass X) := by
  refine ⟨hX.edgeApexClass, ?_⟩
  rw [hasFiniteForbiddenInducedSubgraphs_iff_exists_natCard_bound hX.edgeApexClass]
  obtain ⟨c, hc⟩ := (hasFiniteForbiddenInducedSubgraphs_iff_exists_natCard_bound hX).mp hfin
  exact ⟨max (2 * c) (c + (c * c) * (c - 2)), fun V _ G hG ↦
    natCard_le_of_isForbiddenInducedSubgraph_edgeApexClass_of_le hX hc
      (fun _ _ H hH ↦ (ncard_edgeSet_le_sq_natCard H).trans (Nat.mul_le_mul (hc H hH) (hc H hH)))
      hG⟩

/-- Dot-notation projection of `hasFiniteForbiddenInducedSubgraphs_edgeApexClass`. -/
theorem HasFiniteForbiddenInducedSubgraphs.edgeApexClass {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (hfin : HasFiniteForbiddenInducedSubgraphs X) :
    HasFiniteForbiddenInducedSubgraphs (EdgeApexClass X) :=
  (hasFiniteForbiddenInducedSubgraphs_edgeApexClass hX hfin).2

/-! ### 5. Concrete Non-Degenerate Witnesses (`Free(K_2)` and `2 K_2`) -/

private abbrev kTwoFreeClass : GraphClass :=
  FreeGraphClass (fun ⦃_⦄ H ↦ Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2))))

private def topFinTwoEmbedding {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (⊤ : SimpleGraph (Fin 2)) ↪g G where
  toFun i := if i = 0 then u else v
  inj' a b hab := by have := G.ne_of_adj hadj; fin_cases a <;> fin_cases b <;> simp_all
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      first | (simp; done) | exact iff_of_true hadj (by decide) |
        exact iff_of_true hadj.symm (by decide)

private lemma kTwoFreeClass_iff {V : Type} (G : SimpleGraph V) : kTwoFreeClass G ↔ G = ⊥ := by
  dsimp only [kTwoFreeClass]; rw [freeGraphClass_apply]
  refine ⟨fun hfree ↦ ?_, fun hbot W H ⟨e⟩ ⟨f⟩ ↦ ?_⟩
  · ext u v; simp only [bot_adj, iff_false]
    exact fun hadj ↦ hfree (⊤ : SimpleGraph (Fin 2)) ⟨Iso.refl⟩ ⟨topFinTwoEmbedding hadj⟩
  · subst hbot; exact (f.map_rel_iff.mpr
      (e.symm.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1))).elim

private lemma isForbiddenInducedSubgraph_kTwoFreeClass_iff {W : Type} (H : SimpleGraph W) :
    IsForbiddenInducedSubgraph kTwoFreeClass H ↔ Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2))) := by
  have hX : IsHereditaryGraphClass kTwoFreeClass := isHereditaryGraphClass_freeGraphClass _
  have hK2 : IsForbiddenInducedSubgraph kTwoFreeClass (⊤ : SimpleGraph (Fin 2)) := by
    refine ⟨?_, fun S hS ↦ ?_⟩
    · rw [kTwoFreeClass_iff]; intro hbot
      have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      rw [hbot] at hadj; exact hadj
    · rw [kTwoFreeClass_iff]; obtain ⟨x, hx⟩ := exists_notMem_of_ne_univ hS
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, top_adj, bot_adj, iff_false, not_not]
      fin_cases x <;> fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨fun hH ↦ ?_, fun ⟨e⟩ ↦ (hX.isGraphClass.isForbiddenInducedSubgraph_iff e).mpr hK2⟩
  have hnebot : H ≠ ⊥ := by have hnot := hH.not_mem; rwa [kTwoFreeClass_iff] at hnot
  have hex : ∃ u v : W, H.Adj u v := by
    by_contra hno; push Not at hno; exact hnebot (SimpleGraph.ext (funext fun u ↦ funext fun v ↦
      propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩))
  obtain ⟨u, v, hadj⟩ := hex
  obtain ⟨e⟩ := hH.nonempty_iso_of_isIndContained hX.isGraphClass hK2.not_mem
    ⟨topFinTwoEmbedding hadj⟩
  exact ⟨e.symm⟩

private lemma sym2_eq_zero_one_of_ne {a b : Fin 2} (h : a ≠ b) : s(a, b) = s(0, 1) := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl | exact Sym2.eq_swap

private lemma eq_or_eq_of_ne_fin_two {a b : Fin 2} (h : a ≠ b) (i : Fin 2) : i = a ∨ i = b := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all

private lemma edgeSet_top_fin_two : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s(0, 1)} := by
  ext e; induction e using Sym2.ind with
  | _ a b => fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]

/-- For `Free(K_2)` (edgeless graphs), the maximum vertex count among minimal forbidden induced
subgraphs is `2`. -/
theorem isGreatest_forbiddenInducedVertexCounts_freeGraphClass_top_fin_two :
    IsGreatest (forbiddenInducedVertexCounts
      (FreeGraphClass (fun ⦃_⦄ H ↦ Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2)))))) 2 := by
  refine ⟨⟨Fin 2, inferInstance, ⊤, (isForbiddenInducedSubgraph_kTwoFreeClass_iff _).mpr ⟨Iso.refl⟩,
    by simp⟩, fun n ⟨W, _, H, hH, hcard⟩ ↦ ?_⟩
  obtain ⟨e⟩ := (isForbiddenInducedSubgraph_kTwoFreeClass_iff H).mp hH
  simpa [← hcard] using (Nat.card_congr e.toEquiv).le

/-- For `Free(K_2)` (edgeless graphs), the maximum edge count among minimal forbidden induced
subgraphs is `1`. -/
theorem isGreatest_forbiddenInducedEdgeCounts_freeGraphClass_top_fin_two :
    IsGreatest (forbiddenInducedEdgeCounts
      (FreeGraphClass (fun ⦃_⦄ H ↦ Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2)))))) 1 := by
  refine ⟨⟨Fin 2, inferInstance, ⊤, (isForbiddenInducedSubgraph_kTwoFreeClass_iff _).mpr ⟨Iso.refl⟩,
    by rw [edgeSet_top_fin_two, Set.ncard_singleton]⟩, fun m ⟨W, _, H, hH, hcard⟩ ↦ ?_⟩
  obtain ⟨e⟩ := (isForbiddenInducedSubgraph_kTwoFreeClass_iff H).mp hH
  have himg : Sym2.map e '' H.edgeSet = (⊤ : SimpleGraph (Fin 2)).edgeSet := by
    ext z; induction z using Sym2.ind with | _ a b =>
      refine ⟨fun ⟨w, hw, hwz⟩ ↦ Sym2.ind (fun u v hw hwz ↦ ?_) w hw hwz,
        fun hz ↦ ⟨s(e.symm a, e.symm b), e.symm.map_rel_iff.mpr hz, by simp⟩⟩
      simpa [← hwz] using (e.map_rel_iff.mpr hw : (⊤ : SimpleGraph (Fin 2)).Adj (e u) (e v))
  rw [← hcard, ← Set.ncard_image_of_injective H.edgeSet (Sym2.map.injective e.injective),
    himg, edgeSet_top_fin_two, Set.ncard_singleton]

private lemma edgeApexClass_kTwoFreeClass_iff {V : Type} (G : SimpleGraph V) :
    EdgeApexClass kTwoFreeClass G ↔ G.edgeSet.Subsingleton := by
  rw [edgeApexClass_apply, kTwoFreeClass_iff]; simp_rw [kTwoFreeClass_iff, deleteEdges_eq_bot]
  refine ⟨fun h ↦ h.elim (fun h ↦ by simp [h]) fun ⟨_, _, hs⟩ ↦ Set.subsingleton_singleton.anti hs,
    fun hsub ↦ hsub.eq_empty_or_singleton.elim
      (fun hemp ↦ Or.inl (by ext u v; simp [← mem_edgeSet, hemp]))
      fun ⟨e, he⟩ ↦ Or.inr ⟨e, he ▸ Set.mem_singleton e, he.subset⟩⟩

/-- Concrete sharpness witness: for `X = Free(K_2)` (`c = 2, k = 1`), `2 K_2 = K_2 ⊕g K_2` is a
minimal forbidden induced subgraph for `EdgeApexClass X` of order `4 = max (2 * 2) (2 + 1 * 0)`. -/
theorem isForbiddenInducedSubgraph_edgeApexClass_two_kTwo :
    IsForbiddenInducedSubgraph
      (EdgeApexClass (FreeGraphClass (fun ⦃_⦄ H ↦ Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2))))))
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ∧
    Nat.card (Fin 2 ⊕ Fin 2) = 4 ∧
    Nat.card (Fin 2 ⊕ Fin 2) = max (2 * 2) (2 + 1 * (2 - 2)) := by
  let G₂ : SimpleGraph (Fin 2 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
  refine ⟨⟨?_, fun S hS ↦ ?_⟩, by simp, by simp⟩
  · rw [edgeApexClass_kTwoFreeClass_iff]; intro hsub
    have heq := hsub (show s(Sum.inl 0, Sum.inl 1) ∈ G₂.edgeSet by simp [G₂])
      (show s(Sum.inr 0, Sum.inr 1) ∈ G₂.edgeSet by simp [G₂])
    simp at heq
  · rw [edgeApexClass_kTwoFreeClass_iff]; obtain ⟨w, hw⟩ := exists_notMem_of_ne_univ hS
    intro e₁ he₁ e₂ he₂; apply Sym2.map.injective Subtype.val_injective
    have h_uniq : ∀ e ∈ (G₂.induce S).edgeSet, Sym2.map (Subtype.val : S → Fin 2 ⊕ Fin 2) e =
        Sum.elim (fun _ ↦ s(Sum.inr 0, Sum.inr 1)) (fun _ ↦ s(Sum.inl 0, Sum.inl 1)) w := by
      intro e he; induction e using Sym2.ind with | _ a b =>
        rcases a with ⟨a | a, ha⟩ <;> rcases b with ⟨b | b, hb⟩
        · have hab : a ≠ b := by simpa [G₂] using he
          rcases w with i | i
          · exact ((eq_or_eq_of_ne_fin_two hab i).elim (fun h ↦ hw (h ▸ ha))
              (fun h ↦ hw (h ▸ hb))).elim
          · exact congrArg (Sym2.map Sum.inl) (sym2_eq_zero_one_of_ne hab)
        · simp [G₂] at he
        · simp [G₂] at he
        · have hab : a ≠ b := by simpa [G₂] using he
          rcases w with i | i
          · exact congrArg (Sym2.map Sum.inr) (sym2_eq_zero_one_of_ne hab)
          · exact ((eq_or_eq_of_ne_fin_two hab i).elim (fun h ↦ hw (h ▸ ha))
              (fun h ↦ hw (h ▸ hb))).elim
    rw [h_uniq e₁ he₁, h_uniq e₂ he₂]

end SimpleGraph
