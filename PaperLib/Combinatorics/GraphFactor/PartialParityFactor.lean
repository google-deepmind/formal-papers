module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import Mathlib.Data.Int.ModEq

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Partial Parity $(g, f)$-Factors, Deficit Function $\delta_G(A, B)$, Necessity, and Duality

This module develops partial parity $(g, f)$-factors of simple graphs with respect to a vertex
subset `W : Set V`, the Kano–Matsuda deficit function `SimpleGraph.partialParityDelta`,
complement duality `(g, f) ↦ (d_G - f, d_G - g)`, and necessity of the deficit condition
`δ_G(A, B) ≥ 0` for all disjoint vertex subsets `A` and `B`.

## Main declarations

- `SimpleGraph.IsPartialParityFactor`, `SimpleGraph.HasPartialParityFactor`: spanning subgraphs
  `F ≤ G` satisfying `g v ≤ d_F(v) ≤ f v` everywhere and `d_F(v) ≡ g v ≡ f v [ZMOD 2]` on `W`,
  together with monotonicity, isomorphism invariance, bridges to `SimpleGraph.IsGFParityFactor`
  and `SimpleGraph.IsGFFactor`, and complement duality `SimpleGraph.IsPartialParityFactor.sdiff`
  and `SimpleGraph.hasPartialParityFactor_sdiff_iff`.
- `SimpleGraph.crossEdgeCount`, `SimpleGraph.partialParityCompWeight`,
  `SimpleGraph.IsPartialParityOddComponent`, `SimpleGraph.partialParityOddComponents`,
  `SimpleGraph.partialParityOddComponentsCard`, `SimpleGraph.partialParityDelta`: finite-graph
  cross-edge counts, $(W, g, f)$-odd components of $G - (A \cup B)$, and the deficit
  $\delta_G(A, B)$.
- `SimpleGraph.partialParityDelta_dual`: complement duality swapping `(A, B)` under
  `(g, f) ↦ (d_G - f, d_G - g)`.
- `SimpleGraph.HasPartialParityFactor.partialParityDelta_nonneg`: necessity of
  $\delta_G(A, B) \ge 0$ for all disjoint $A, B \subseteq V$.
- `SimpleGraph.hasPartialParityFactor_top_fin_two`,
  `SimpleGraph.not_hasPartialParityFactor_bot_fin_two`: `[Nontrivial]` positive and negative
  witnesses on `Fin 2`.

## References

* Yuping Gao, Songling Shan, Gexin Yu, *A sufficient condition for a hypergraph to have a
  Berge-$k$-factor*, arXiv:2304.14172 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

section PartialParityFactors

variable {V W' : Type*}

private theorem map_le_of_le_iso {G : SimpleGraph V} {G' : SimpleGraph W'} {F : SimpleGraph V}
    (hFG : F ≤ G) (e : G ≃g G') : F.map e.toEquiv.toEmbedding ≤ G' := by
  intro x y hxy
  obtain ⟨u, v, huv, rfl, rfl⟩ := (F.map_adj e.toEquiv.toEmbedding x y).mp hxy
  exact e.map_adj_iff.mpr (hFG huv)

private theorem ncard_neighborSet_map_iso {G : SimpleGraph V} {G' : SimpleGraph W'}
    (F : SimpleGraph V) (e : G ≃g G') (w : W') :
    ((F.map e.toEquiv.toEmbedding).neighborSet w).ncard = (F.neighborSet (e.symm w)).ncard := by
  have hw : w = e.toEquiv.toEmbedding (e.symm w) := (e.apply_symm_apply w).symm
  conv_lhs => rw [hw]
  rw [F.neighborSet_map e.toEquiv.toEmbedding (e.symm w),
    Set.ncard_image_of_injective _ e.toEquiv.toEmbedding.injective]

/-- A spanning subgraph `F` of `G` is a **partial parity `(g, f)`-factor** with respect to
`W : Set V` if `F ≤ G`, every vertex `v` satisfies `g v ≤ (F.neighborSet v).ncard ≤ f v`, and
every vertex `v ∈ W` satisfies `(F.neighborSet v).ncard ≡ g v [ZMOD 2]` and `g v ≡ f v [ZMOD 2]`. -/
def IsPartialParityFactor (F : SimpleGraph V) (W : Set V) (g f : V → ℤ)
    (G : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ v, g v ≤ ((F.neighborSet v).ncard : ℤ) ∧ ((F.neighborSet v).ncard : ℤ) ≤ f v ∧
    (v ∈ W → ((F.neighborSet v).ncard : ℤ) ≡ g v [ZMOD 2] ∧ g v ≡ f v [ZMOD 2])

theorem isPartialParityFactor_def (F : SimpleGraph V) (W : Set V) (g f : V → ℤ)
    (G : SimpleGraph V) :
    F.IsPartialParityFactor W g f G =
      (F ≤ G ∧ ∀ v, g v ≤ ((F.neighborSet v).ncard : ℤ) ∧
        ((F.neighborSet v).ncard : ℤ) ≤ f v ∧
        (v ∈ W → ((F.neighborSet v).ncard : ℤ) ≡ g v [ZMOD 2] ∧ g v ≡ f v [ZMOD 2])) := rfl

@[simp, grind =]
theorem isPartialParityFactor_iff {F G : SimpleGraph V} {W : Set V} {g f : V → ℤ} :
    F.IsPartialParityFactor W g f G ↔
      F ≤ G ∧ ∀ v, g v ≤ ((F.neighborSet v).ncard : ℤ) ∧ ((F.neighborSet v).ncard : ℤ) ≤ f v ∧
        (v ∈ W → ((F.neighborSet v).ncard : ℤ) ≡ g v [ZMOD 2] ∧ g v ≡ f v [ZMOD 2]) := Iff.rfl

/-- Degree characterization of `SimpleGraph.IsPartialParityFactor` for a locally finite
subgraph `F`. -/
theorem isPartialParityFactor_iff_degree {F G : SimpleGraph V} {W : Set V} {g f : V → ℤ}
    [F.LocallyFinite] :
    F.IsPartialParityFactor W g f G ↔
      F ≤ G ∧ ∀ v, g v ≤ (F.degree v : ℤ) ∧ (F.degree v : ℤ) ≤ f v ∧
        (v ∈ W → (F.degree v : ℤ) ≡ g v [ZMOD 2] ∧ g v ≡ f v [ZMOD 2]) := by
  simp_rw [isPartialParityFactor_iff, F.ncard_neighborSet]

theorem IsPartialParityFactor.le {F G : SimpleGraph V} {W : Set V} {g f : V → ℤ}
    (h : F.IsPartialParityFactor W g f G) : F ≤ G := h.1

theorem IsPartialParityFactor.le_ncard_neighborSet {F G : SimpleGraph V} {W : Set V} {g f : V → ℤ}
    (h : F.IsPartialParityFactor W g f G) (v : V) : g v ≤ ((F.neighborSet v).ncard : ℤ) :=
  (h.2 v).1

theorem IsPartialParityFactor.ncard_neighborSet_le {F G : SimpleGraph V} {W : Set V} {g f : V → ℤ}
    (h : F.IsPartialParityFactor W g f G) (v : V) : ((F.neighborSet v).ncard : ℤ) ≤ f v :=
  (h.2 v).2.1

theorem IsPartialParityFactor.ncard_neighborSet_modEq_two {F G : SimpleGraph V} {W : Set V}
    {g f : V → ℤ} (h : F.IsPartialParityFactor W g f G) {v : V} (hv : v ∈ W) :
    ((F.neighborSet v).ncard : ℤ) ≡ g v [ZMOD 2] :=
  ((h.2 v).2.2 hv).1

theorem IsPartialParityFactor.bounds_modEq_two {F G : SimpleGraph V} {W : Set V} {g f : V → ℤ}
    (h : F.IsPartialParityFactor W g f G) {v : V} (hv : v ∈ W) : g v ≡ f v [ZMOD 2] :=
  ((h.2 v).2.2 hv).2

/-- Monotonicity of `SimpleGraph.IsPartialParityFactor` in the ambient graph. -/
theorem IsPartialParityFactor.mono {F G G' : SimpleGraph V} {W : Set V} {g f : V → ℤ}
    (h : F.IsPartialParityFactor W g f G) (hGG' : G ≤ G') :
    F.IsPartialParityFactor W g f G' := ⟨h.le.trans hGG', h.2⟩

/-- Transporting a partial parity `(g, f)`-factor along a graph isomorphism `e : G ≃g G'`. -/
theorem IsPartialParityFactor.congr {F G : SimpleGraph V} {G' : SimpleGraph W'} {W : Set V}
    {g f : V → ℤ} (h : F.IsPartialParityFactor W g f G) (e : G ≃g G') :
    (F.map e.toEquiv.toEmbedding).IsPartialParityFactor (e.symm ⁻¹' W) (g ∘ e.symm)
      (f ∘ e.symm) G' := by
  refine ⟨map_le_of_le_iso h.le e, fun w ↦ ?_⟩
  rw [ncard_neighborSet_map_iso F e w]
  exact h.2 (e.symm w)

/-- A graph `G` **has a partial parity `(g, f)`-factor** with respect to `W` if there exists a
spanning subgraph `F` satisfying `F.IsPartialParityFactor W g f G`. -/
def HasPartialParityFactor (G : SimpleGraph V) (W : Set V) (g f : V → ℤ) : Prop :=
  ∃ F : SimpleGraph V, F.IsPartialParityFactor W g f G

theorem hasPartialParityFactor_def (G : SimpleGraph V) (W : Set V) (g f : V → ℤ) :
    G.HasPartialParityFactor W g f = ∃ F : SimpleGraph V, F.IsPartialParityFactor W g f G := rfl

@[simp, grind =]
theorem hasPartialParityFactor_iff {G : SimpleGraph V} {W : Set V} {g f : V → ℤ} :
    G.HasPartialParityFactor W g f ↔ ∃ F : SimpleGraph V, F.IsPartialParityFactor W g f G :=
  Iff.rfl

/-- Monotonicity of `SimpleGraph.HasPartialParityFactor` in the ambient graph. -/
theorem HasPartialParityFactor.mono {G G' : SimpleGraph V} {W : Set V} {g f : V → ℤ}
    (h : G.HasPartialParityFactor W g f) (hGG' : G ≤ G') :
    G'.HasPartialParityFactor W g f :=
  let ⟨F, hF⟩ := h; ⟨F, hF.mono hGG'⟩

/-- Graph isomorphisms preserve and reflect the existence of a partial parity `(g, f)`-factor. -/
theorem Iso.hasPartialParityFactor_iff {G : SimpleGraph V} {G' : SimpleGraph W'} (e : G ≃g G')
    {W : Set V} {g f : V → ℤ} :
    G.HasPartialParityFactor W g f ↔
      G'.HasPartialParityFactor (e.symm ⁻¹' W) (g ∘ e.symm) (f ∘ e.symm) := by
  constructor
  · rintro ⟨F, hF⟩; exact ⟨_, hF.congr e⟩
  · rintro ⟨F', hF'⟩
    refine ⟨F'.map e.symm.toEquiv.toEmbedding, ?_⟩
    have hpre : (e.symm.symm ⁻¹' (e.symm ⁻¹' W)) = W := by ext x; simp
    simpa [Function.comp_def, hpre] using hF'.congr e.symm

/-- For natural-number bounds, partial parity `(g, f)`-factors with respect to `Set.univ` coincide
with `(g, f)`-parity factors. -/
theorem isPartialParityFactor_univ_iff_isGFParityFactor {F G : SimpleGraph V} {g f : V → ℕ} :
    F.IsPartialParityFactor Set.univ (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ)) G ↔
      F.IsGFParityFactor g f G := by
  simp only [isPartialParityFactor_iff, isGFParityFactor_iff, Set.mem_univ, forall_true_left,
    Int.ofNat_le]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have h1 : (((F.neighborSet v).ncard : ℤ) ≡ (g v : ℤ) [ZMOD 2]) ↔
      (F.neighborSet v).ncard ≡ g v [MOD 2] := Int.natCast_modEq_iff
  have h2 : ((g v : ℤ) ≡ (f v : ℤ) [ZMOD 2]) ↔ g v ≡ f v [MOD 2] := Int.natCast_modEq_iff
  rw [h1, h2]

/-- Existence of a partial parity `(g, f)`-factor with respect to `Set.univ` coincides with
`SimpleGraph.HasGFParityFactor` for natural-number bounds. -/
theorem hasPartialParityFactor_univ_iff_hasGFParityFactor {G : SimpleGraph V} {g f : V → ℕ} :
    G.HasPartialParityFactor Set.univ (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ)) ↔
      G.HasGFParityFactor g f := by
  simp only [hasPartialParityFactor_iff, hasGFParityFactor_iff,
    isPartialParityFactor_univ_iff_isGFParityFactor]

/-- For natural-number bounds, partial parity `(g, f)`-factors with respect to `∅` coincide with
`(g, f)`-factors. -/
theorem isPartialParityFactor_empty_iff_isGFFactor {F G : SimpleGraph V} {g f : V → ℕ} :
    F.IsPartialParityFactor ∅ (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ)) G ↔
      F.IsGFFactor g f G := by
  simp [isPartialParityFactor_iff, isGFFactor_iff]

/-- Existence of a partial parity `(g, f)`-factor with respect to `∅` coincides with
`SimpleGraph.HasGFFactor` for natural-number bounds. -/
theorem hasPartialParityFactor_empty_iff_hasGFFactor {G : SimpleGraph V} {g f : V → ℕ} :
    G.HasPartialParityFactor ∅ (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ)) ↔
      G.HasGFFactor g f := by
  simp only [hasPartialParityFactor_iff, hasGFFactor_iff,
    isPartialParityFactor_empty_iff_isGFFactor]

/-- Complement duality for partial parity factors: if `F ≤ G` is a partial parity `(g, f)`-factor
of a locally finite graph `G` with respect to `W`, then `G \ F` is a partial parity
`(d_G - f, d_G - g)`-factor with respect to `W`. -/
theorem IsPartialParityFactor.sdiff {F G : SimpleGraph V} [G.LocallyFinite] {W : Set V}
    {g f : V → ℤ} (hF : F.IsPartialParityFactor W g f G) :
    (G \ F).IsPartialParityFactor W (fun v ↦ (G.degree v : ℤ) - f v)
      (fun v ↦ (G.degree v : ℤ) - g v) G := by
  classical
  have hF_fin : ∀ v, (F.neighborSet v).Finite := fun v ↦
    (G.neighborFinset v).finite_toSet.subset fun w hw ↦
      (G.mem_neighborFinset v w).mpr (hF.le hw)
  have hsdiff_fin : ∀ v, ((G \ F).neighborSet v).Finite := fun v ↦
    (G.neighborFinset v).finite_toSet.subset fun w hw ↦
      (G.mem_neighborFinset v w).mpr hw.1
  let _ : F.LocallyFinite := fun v ↦ (hF_fin v).fintype
  let _ : (G \ F).LocallyFinite := fun v ↦ (hsdiff_fin v).fintype
  rw [isPartialParityFactor_iff_degree]
  refine ⟨sdiff_le, fun v ↦ ?_⟩
  have hsub : F.neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦
    (G.mem_neighborFinset v w).mpr (hF.le ((F.mem_neighborFinset v w).mp hw))
  have hdeg_add : F.degree v + (G \ F).degree v = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree,
      ← (G \ F).card_neighborFinset_eq_degree, neighborFinset_sdiff, add_comm]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hFdeg := (isPartialParityFactor_iff_degree.mp hF).2 v
  refine ⟨by omega, by omega, fun hv ↦ ?_⟩
  obtain ⟨hmod1, hmod2⟩ := hFdeg.2.2 hv
  refine ⟨?_, ?_⟩
  · have hdeg_eq : ((G \ F).degree v : ℤ) = (G.degree v : ℤ) - (F.degree v : ℤ) := by omega
    rw [hdeg_eq]
    exact (Int.ModEq.sub_left _ hmod1).trans (Int.ModEq.sub_left _ hmod2)
  · exact Int.ModEq.sub_left _ hmod2.symm

/-- Existence of a partial parity `(g, f)`-factor of a locally finite graph `G` is invariant under
the degree-complement involution `(g, f) ↦ (d_G - f, d_G - g)`. -/
theorem hasPartialParityFactor_sdiff_iff {G : SimpleGraph V} [G.LocallyFinite] {W : Set V}
    {g f : V → ℤ} :
    G.HasPartialParityFactor W (fun v ↦ (G.degree v : ℤ) - f v)
      (fun v ↦ (G.degree v : ℤ) - g v) ↔ G.HasPartialParityFactor W g f := by
  constructor
  · rintro ⟨J, hJ⟩
    have hcomp := hJ.sdiff
    refine ⟨G \ J, isPartialParityFactor_iff.mpr ⟨hcomp.le, fun v ↦ ?_⟩⟩
    have hv := hcomp.2 v
    dsimp only at hv
    refine ⟨by omega, by omega, fun hW ↦ ?_⟩
    obtain ⟨hm1, hm2⟩ := hv.2.2 hW
    have h1 : (G.degree v : ℤ) - ((G.degree v : ℤ) - g v) = g v := by omega
    have h2 : (G.degree v : ℤ) - ((G.degree v : ℤ) - f v) = f v := by omega
    rw [h1] at hm1 hm2
    rw [h2] at hm2
    exact ⟨hm1, hm2⟩
  · rintro ⟨F, hF⟩
    exact ⟨G \ F, hF.sdiff⟩

end PartialParityFactors

section CrossEdgeCount

variable {V : Type*}

/-- The directed edge-incidence count of edges in `G` from `S : Finset V` to `T : Finset V`
(agreeing with the undirected cross-edge count whenever `S` and `T` are disjoint). -/
noncomputable def crossEdgeCount (G : SimpleGraph V) (S T : Finset V) : ℕ := by
  classical exact ∑ v ∈ S, ∑ w ∈ T, if G.Adj v w then 1 else 0

theorem crossEdgeCount_def (G : SimpleGraph V) (S T : Finset V) :
    G.crossEdgeCount S T = by
      classical exact ∑ v ∈ S, ∑ w ∈ T, if G.Adj v w then 1 else 0 := rfl

theorem crossEdgeCount_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    G.crossEdgeCount S T = ∑ v ∈ S, ∑ w ∈ T, if G.Adj v w then 1 else 0 := by
  classical
  rw [crossEdgeCount_def]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> rfl

theorem crossEdgeCount_eq_sum_neighborFinset (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] (S T : Finset V) :
    G.crossEdgeCount S T = ∑ v ∈ S, (G.neighborFinset v ∩ T).card := by
  classical
  rw [crossEdgeCount_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1; ext w
  simp [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, and_comm]

@[simp]
theorem crossEdgeCount_empty_left (G : SimpleGraph V) (T : Finset V) :
    G.crossEdgeCount ∅ T = 0 := by
  classical simp [crossEdgeCount_def]

@[simp]
theorem crossEdgeCount_empty_right (G : SimpleGraph V) (S : Finset V) :
    G.crossEdgeCount S ∅ = 0 := by
  classical simp [crossEdgeCount_def]

/-- Symmetry of `SimpleGraph.crossEdgeCount`. -/
theorem crossEdgeCount_comm (G : SimpleGraph V) (S T : Finset V) :
    G.crossEdgeCount S T = G.crossEdgeCount T S := by
  classical
  simp only [crossEdgeCount_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp [G.adj_comm]

theorem crossEdgeCount_union_left [DecidableEq V] (G : SimpleGraph V) {S₁ S₂ T : Finset V}
    (hdisj : Disjoint S₁ S₂) :
    G.crossEdgeCount (S₁ ∪ S₂) T = G.crossEdgeCount S₁ T + G.crossEdgeCount S₂ T := by
  classical
  simp only [crossEdgeCount_def]
  exact Finset.sum_union hdisj

theorem crossEdgeCount_union_right [DecidableEq V] (G : SimpleGraph V) {S T₁ T₂ : Finset V}
    (hdisj : Disjoint T₁ T₂) :
    G.crossEdgeCount S (T₁ ∪ T₂) = G.crossEdgeCount S T₁ + G.crossEdgeCount S T₂ := by
  rw [crossEdgeCount_comm, crossEdgeCount_union_left G hdisj,
    crossEdgeCount_comm G T₁ S, crossEdgeCount_comm G T₂ S]

theorem crossEdgeCount_mono_graph {G F : SimpleGraph V} (hFG : F ≤ G) (S T : Finset V) :
    F.crossEdgeCount S T ≤ G.crossEdgeCount S T := by
  classical
  simp only [crossEdgeCount_def]
  refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (hFG h1)).elim
  · exact Nat.zero_le 1
  · exact le_rfl

theorem crossEdgeCount_le_sum_degree (G : SimpleGraph V) [G.LocallyFinite] (S T : Finset V) :
    G.crossEdgeCount S T ≤ ∑ v ∈ S, G.degree v := by
  classical
  rw [crossEdgeCount_eq_sum_neighborFinset]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

end CrossEdgeCount

section PartialParityDelta

variable {V : Type*} [Finite V]

private noncomputable def compVertsAB (G : SimpleGraph V) (A B : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) : Finset V := by
  classical exact (Set.toFinite C.supp).toFinset.image Subtype.val

private theorem mem_compVertsAB_iff {G : SimpleGraph V} {A B : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent} {v : V} :
    v ∈ compVertsAB G A B C ↔
      ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).verts, ⟨v, h⟩ ∈ C.supp := by
  classical
  unfold compVertsAB
  simp only [Finset.mem_image, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨⟨u, hu⟩, hmem, heq⟩ ↦ ⟨heq ▸ hu, heq ▸ hmem⟩,
    fun ⟨hv, hmem⟩ ↦ ⟨⟨v, hv⟩, hmem, rfl⟩⟩

private theorem notMem_of_mem_compVertsAB {G : SimpleGraph V} {A B : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent} {v : V}
    (hv : v ∈ compVertsAB G A B C) : v ∉ A ∪ B :=
  (mem_compVertsAB_iff.mp hv).choose.2

private theorem eq_of_mem_compVertsAB {G : SimpleGraph V} {A B : Set V}
    {C₁ C₂ : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent} {v : V}
    (h₁ : v ∈ compVertsAB G A B C₁) (h₂ : v ∈ compVertsAB G A B C₂) : C₁ = C₂ :=
  ConnectedComponent.eq_of_common_vertex (mem_compVertsAB_iff.mp h₁).choose_spec
    (mem_compVertsAB_iff.mp h₂).choose_spec

private theorem disjoint_compVertsAB {G : SimpleGraph V} {A B : Set V}
    {C₁ C₂ : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent}
    (hne : C₁ ≠ C₂) : Disjoint (compVertsAB G A B C₁) (compVertsAB G A B C₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_compVertsAB h₁ h₂)

private theorem biUnion_compVertsAB_eq_sdiff [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V)
    [Fintype ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent] :
    Finset.univ.biUnion (compVertsAB G (A : Set V) (B : Set V)) =
      (Set.toFinite (Set.univ : Set V)).toFinset \ (A ∪ B) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Set.Finite.mem_toFinset, Set.mem_univ, Finset.mem_union]
  constructor
  · rintro ⟨C, hvC⟩
    have hnot := notMem_of_mem_compVertsAB hvC
    simpa [Set.mem_union] using hnot
  · intro hv
    have hv' : v ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
      ⟨Set.mem_univ v, by simpa [Set.mem_union] using hv⟩
    exact ⟨((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.connectedComponentMk
      ⟨v, hv'⟩, mem_compVertsAB_iff.mpr ⟨hv', (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩

omit [Finite V] in
private theorem deleteVerts_top_coe_adj {G : SimpleGraph V} {S : Set V}
    {a b : ((⊤ : G.Subgraph).deleteVerts S).verts} :
    ((⊤ : G.Subgraph).deleteVerts S).coe.Adj a b ↔ G.Adj a.val b.val := by
  change ((⊤ : G.Subgraph).deleteVerts S).Adj a.val b.val ↔ G.Adj a.val b.val
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨Set.mem_univ _, a.property.2, Set.mem_univ _, b.property.2, hadj⟩⟩

private theorem mem_compVertsAB_of_adj {G : SimpleGraph V} {A B : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent} {u w : V}
    (hu : u ∈ compVertsAB G A B C) (hadj : G.Adj u w) (hw : w ∉ A ∪ B) :
    w ∈ compVertsAB G A B C := by
  obtain ⟨huV, huC⟩ := mem_compVertsAB_iff.mp hu
  have hwV : w ∈ ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).verts := ⟨Set.mem_univ w, hw⟩
  refine mem_compVertsAB_iff.mpr ⟨hwV, ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at huC ⊢
  exact (ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr hadj).reachable).symm.trans huC

/-- The integer weight $\sum_{v \in V(C)} f(v) + e_G(C, B)$ of a connected component `C` of
$G - (A \cup B)$ entering the Kano–Matsuda odd-component parity condition. -/
noncomputable def partialParityCompWeight (G : SimpleGraph V) (f : V → ℤ) (A B : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) : ℤ := by
  classical
  exact ∑ v ∈ (Set.toFinite C.supp).toFinset, f v.val +
    (G.crossEdgeCount ((Set.toFinite C.supp).toFinset.image Subtype.val)
      (Set.toFinite B).toFinset : ℤ)

theorem partialParityCompWeight_eq (G : SimpleGraph V) [DecidableEq V] (f : V → ℤ) (A B : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) :
    G.partialParityCompWeight f A B C =
      ∑ v ∈ (Set.toFinite C.supp).toFinset, f v.val +
        (G.crossEdgeCount ((Set.toFinite C.supp).toFinset.image Subtype.val)
          (Set.toFinite B).toFinset : ℤ) := by
  unfold partialParityCompWeight
  convert rfl

private theorem partialParityCompWeight_eq_sum_compVertsAB (G : SimpleGraph V)
    (f : V → ℤ) (A B : Finset V)
    (C : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent) :
    G.partialParityCompWeight f (A : Set V) (B : Set V) C =
      ∑ v ∈ compVertsAB G (A : Set V) (B : Set V) C, f v +
        (G.crossEdgeCount (compVertsAB G (A : Set V) (B : Set V) C) B : ℤ) := by
  classical
  unfold partialParityCompWeight compVertsAB
  have h1 : ∑ v ∈ (Set.toFinite C.supp).toFinset, f v.val =
      ∑ v ∈ (Set.toFinite C.supp).toFinset.image Subtype.val, f v :=
    (Finset.sum_image (fun _ _ _ _ heq ↦ Subtype.ext heq)).symm
  have h2 : (Set.toFinite (B : Set V)).toFinset = B := by ext x; simp
  rw [h1, h2]

/-- A connected component `C` of $G - (A \cup B)$ is a **$(W, g, f)$-odd component** if
`g v = f v` for all `v ∈ V(C) \ W` and `∑ v ∈ V(C), f v + e_G(C, B) ≡ 1 [ZMOD 2]`. -/
def IsPartialParityOddComponent (G : SimpleGraph V) (W : Set V) (g f : V → ℤ) (A B : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) : Prop :=
  (∀ v ∈ C.supp, v.val ∉ W → g v.val = f v.val) ∧
    G.partialParityCompWeight f A B C ≡ 1 [ZMOD 2]

theorem isPartialParityOddComponent_def (G : SimpleGraph V) (W : Set V) (g f : V → ℤ)
    (A B : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) :
    G.IsPartialParityOddComponent W g f A B C =
      ((∀ v ∈ C.supp, v.val ∉ W → g v.val = f v.val) ∧
        G.partialParityCompWeight f A B C ≡ 1 [ZMOD 2]) := rfl

@[simp, grind =]
theorem isPartialParityOddComponent_iff (G : SimpleGraph V) (W : Set V) (g f : V → ℤ)
    (A B : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) :
    G.IsPartialParityOddComponent W g f A B C ↔
      (∀ v ∈ C.supp, v.val ∉ W → g v.val = f v.val) ∧
        G.partialParityCompWeight f A B C ≡ 1 [ZMOD 2] := Iff.rfl

/-- The set of $(W, g, f)$-odd connected components of $G - (A \cup B)$. -/
def partialParityOddComponents (G : SimpleGraph V) (W : Set V) (g f : V → ℤ) (A B : Set V) :
    Set ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent :=
  {C | G.IsPartialParityOddComponent W g f A B C}

theorem partialParityOddComponents_def (G : SimpleGraph V) (W : Set V) (g f : V → ℤ)
    (A B : Set V) :
    G.partialParityOddComponents W g f A B =
      {C | G.IsPartialParityOddComponent W g f A B C} := rfl

@[simp, grind =]
theorem mem_partialParityOddComponents_iff (G : SimpleGraph V) (W : Set V) (g f : V → ℤ)
    (A B : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) :
    C ∈ G.partialParityOddComponents W g f A B ↔
      G.IsPartialParityOddComponent W g f A B C := Iff.rfl

/-- The number $h_W(A, B)$ of $(W, g, f)$-odd connected components of $G - (A \cup B)$. -/
noncomputable def partialParityOddComponentsCard (G : SimpleGraph V) (W : Set V) (g f : V → ℤ)
    (A B : Set V) : ℕ :=
  (G.partialParityOddComponents W g f A B).ncard

theorem partialParityOddComponentsCard_def (G : SimpleGraph V) (W : Set V) (g f : V → ℤ)
    (A B : Set V) :
    G.partialParityOddComponentsCard W g f A B =
      (G.partialParityOddComponents W g f A B).ncard := rfl

theorem partialParityOddComponentsCard_le_componentsCard (G : SimpleGraph V) (W : Set V)
    (g f : V → ℤ) (A B : Set V) :
    G.partialParityOddComponentsCard W g f A B ≤ G.componentsCard (A ∪ B) := by
  have : Finite ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  rw [partialParityOddComponentsCard_def, componentsCard_eq_natCard_deleteVerts, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- The Kano–Matsuda deficit function
$\delta_G(A, B) = \sum_{v \in A} f(v) - \sum_{v \in B} g(v) +
\sum_{v \in B} d_{G - A}(v) - h_W(A, B)$. -/
noncomputable def partialParityDelta (G : SimpleGraph V) (W : Set V) (g f : V → ℤ)
    (A B : Finset V) : ℤ :=
  ∑ v ∈ A, f v - ∑ v ∈ B, g v + ∑ v ∈ B, ((G.neighborSet v \ (A : Set V)).ncard : ℤ) -
    (G.partialParityOddComponentsCard W g f (A : Set V) (B : Set V) : ℤ)

theorem partialParityDelta_def (G : SimpleGraph V) (W : Set V) (g f : V → ℤ) (A B : Finset V) :
    G.partialParityDelta W g f A B =
      ∑ v ∈ A, f v - ∑ v ∈ B, g v + ∑ v ∈ B, ((G.neighborSet v \ (A : Set V)).ncard : ℤ) -
        (G.partialParityOddComponentsCard W g f (A : Set V) (B : Set V) : ℤ) := rfl

theorem partialParityDelta_eq (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (W : Set V) (g f : V → ℤ) (A B : Finset V) :
    G.partialParityDelta W g f A B =
      ∑ v ∈ A, f v - ∑ v ∈ B, g v + ∑ v ∈ B, ((G.neighborFinset v \ A).card : ℤ) -
        (G.partialParityOddComponentsCard W g f (A : Set V) (B : Set V) : ℤ) := by
  unfold partialParityDelta
  have hsum : ∑ v ∈ B, ((G.neighborSet v \ (A : Set V)).ncard : ℤ) =
      ∑ v ∈ B, ((G.neighborFinset v \ A).card : ℤ) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← G.coe_neighborFinset v, ← Finset.coe_sdiff, Set.ncard_coe_finset]
  rw [hsum]

private theorem even_crossEdgeCount_self (G : SimpleGraph V) (S : Finset V) :
    Even (G.crossEdgeCount S S) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G' := G.induce (S : Set V)
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let _ : G'.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  have hcard : G.crossEdgeCount S S = ∑ u : (S : Set V), G'.degree u := by
    rw [crossEdgeCount_eq_sum_neighborFinset G S S]
    trans ∑ u ∈ S.attach, (G.neighborFinset u.val ∩ S).card
    · exact (Finset.sum_attach S fun u ↦ (G.neighborFinset u ∩ S).card).symm
    rw [← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← G'.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ ↦ w.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw, w.property⟩
    · intro w hw
      rw [Finset.mem_inter, mem_neighborFinset] at hw
      exact ⟨⟨w, hw.2⟩, (G'.mem_neighborFinset _ _).mpr hw.1, rfl⟩
  have hdeg2 : ∑ u : (S : Set V), G'.degree u = 2 * G'.edgeFinset.card := by
    convert G'.sum_degrees_eq_twice_card_edges
  rw [hcard, hdeg2]
  exact even_two_mul _

private theorem crossEdgeCount_sum_degree_compVertsAB {G F : SimpleGraph V} (hFG : F ≤ G)
    {A B : Finset V} (hdisj : Disjoint A B) [F.LocallyFinite]
    (C : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent) :
    ∑ u ∈ compVertsAB G (A : Set V) (B : Set V) C, F.degree u =
      F.crossEdgeCount (compVertsAB G (A : Set V) (B : Set V) C)
        (compVertsAB G (A : Set V) (B : Set V) C) +
      F.crossEdgeCount (compVertsAB G (A : Set V) (B : Set V) C) A +
      F.crossEdgeCount (compVertsAB G (A : Set V) (B : Set V) C) B := by
  classical
  let S := compVertsAB G (A : Set V) (B : Set V) C
  change ∑ u ∈ S, F.degree u = F.crossEdgeCount S S + F.crossEdgeCount S A + F.crossEdgeCount S B
  rw [crossEdgeCount_eq_sum_neighborFinset, crossEdgeCount_eq_sum_neighborFinset,
    crossEdgeCount_eq_sum_neighborFinset, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hS_disj_A : Disjoint S A := Finset.disjoint_left.mpr fun x hxS hxA ↦
    notMem_of_mem_compVertsAB hxS (Set.mem_union_left _ hxA)
  have hS_disj_B : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB ↦
    notMem_of_mem_compVertsAB hxS (Set.mem_union_right _ hxB)
  have hpart : F.neighborFinset u =
      (F.neighborFinset u ∩ S) ∪ (F.neighborFinset u ∩ A) ∪ (F.neighborFinset u ∩ B) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    constructor
    · intro hadj
      by_cases hwAB : w ∈ (A : Set V) ∪ (B : Set V)
      · rcases hwAB with hwA | hwB
        · exact Or.inl (Or.inr ⟨hadj, hwA⟩)
        · exact Or.inr ⟨hadj, hwB⟩
      · exact Or.inl (Or.inl ⟨hadj, mem_compVertsAB_of_adj hu (hFG hadj) hwAB⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  conv_lhs => rw [← F.card_neighborFinset_eq_degree, hpart]
  have hd1 : Disjoint (F.neighborFinset u ∩ S) (F.neighborFinset u ∩ A) :=
    hS_disj_A.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd2 : Disjoint ((F.neighborFinset u ∩ S) ∪ (F.neighborFinset u ∩ A))
      (F.neighborFinset u ∩ B) :=
    Finset.disjoint_union_left.mpr
      ⟨hS_disj_B.mono Finset.inter_subset_right Finset.inter_subset_right,
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

omit [Finite V] in
private theorem sum_degree_sdiff_eq (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (A B : Finset V) :
    ∑ v ∈ B, ((G.neighborFinset v \ A).card : ℤ) =
      ∑ v ∈ B, (G.degree v : ℤ) - (G.crossEdgeCount B A : ℤ) := by
  rw [crossEdgeCount_eq_sum_neighborFinset, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h := Finset.card_sdiff_add_card_inter (G.neighborFinset v) A
  rw [G.card_neighborFinset_eq_degree] at h
  omega

private theorem sum_modEq_two_of_forall {U : Type*} (S : Finset U) (W : Set U)
    {a b : U → ℤ} (hW : ∀ v ∈ S, v ∈ W → a v ≡ b v [ZMOD 2])
    (hnW : ∀ v ∈ S, v ∉ W → a v ≡ b v [ZMOD 2]) :
    ∑ v ∈ S, a v ≡ ∑ v ∈ S, b v [ZMOD 2] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    refine Int.ModEq.add ?_ (ih (fun v hv ↦ hW v (Finset.mem_insert_of_mem hv))
      (fun v hv ↦ hnW v (Finset.mem_insert_of_mem hv)))
    by_cases hxW : x ∈ W
    · exact hW x (Finset.mem_insert_self x s) hxW
    · exact hnW x (Finset.mem_insert_self x s) hxW

private theorem modEq_two_iff_odd_iff {a b : ℤ} :
    a ≡ b [ZMOD 2] → (a ≡ 1 [ZMOD 2] ↔ b ≡ 1 [ZMOD 2]) :=
  fun hab ↦ ⟨fun h ↦ hab.symm.trans h, fun h ↦ hab.trans h⟩

omit [Finite V] in
private theorem crossEdgeCount_biUnion_right {ι : Type*} (G : SimpleGraph V)
    [DecidableEq V] (S : Finset V) (t : Finset ι) (f : ι → Finset V)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (f i) (f j)) :
    G.crossEdgeCount S (t.biUnion f) = ∑ i ∈ t, G.crossEdgeCount S (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, crossEdgeCount_empty_right, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hdisj_i : Disjoint (f i) (s.biUnion f) := by
      refine Finset.disjoint_left.mpr fun x hx hbi ↦ ?_
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hbi
      exact (Finset.disjoint_left.mp (hdisj i (Finset.mem_insert_self i s) j
        (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))) hx) hxj
    rw [crossEdgeCount_union_right G hdisj_i]
    congr 1
    exact ih (fun a ha b hb hab ↦
      hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)

private theorem sum_degree_eq_crossEdgeCount_univ (K : SimpleGraph V) [K.LocallyFinite]
    (S : Finset V) :
    ∑ v ∈ S, K.degree v = K.crossEdgeCount S (Set.toFinite (Set.univ : Set V)).toFinset := by
  classical
  rw [crossEdgeCount_eq_sum_neighborFinset]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have huniv : K.neighborFinset v ∩ (Set.toFinite (Set.univ : Set V)).toFinset =
      K.neighborFinset v := by
    ext w; simp
  rw [huniv, K.card_neighborFinset_eq_degree]

/-- Complement duality for the Kano–Matsuda deficit function: replacing `(g, f)` by
`(d_G - f, d_G - g)` swaps the arguments `(A, B)` whenever `g v ≡ f v [ZMOD 2]` on `W`. -/
theorem partialParityDelta_dual (G : SimpleGraph V) [G.LocallyFinite] {W : Set V} {g f : V → ℤ}
    (hmod : ∀ v ∈ W, g v ≡ f v [ZMOD 2]) {A B : Finset V} (hdisj : Disjoint A B) :
    G.partialParityDelta W (fun v ↦ (G.degree v : ℤ) - f v)
        (fun v ↦ (G.degree v : ℤ) - g v) A B =
      G.partialParityDelta W g f B A := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [partialParityDelta_eq, partialParityDelta_eq, sum_degree_sdiff_eq G A B,
    sum_degree_sdiff_eq G B A, crossEdgeCount_comm G B A]
  let eH : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe ≃g
      ((⊤ : G.Subgraph).deleteVerts ((B : Set V) ∪ (A : Set V))).coe :=
    { toFun := fun x ↦ ⟨x.val, ⟨x.property.1, by simpa [Set.mem_union, or_comm] using x.property.2⟩⟩
      invFun := fun x ↦ ⟨x.val, ⟨x.property.1, by simpa [Set.mem_union, or_comm] using
          x.property.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        change ((⊤ : G.Subgraph).deleteVerts _).Adj _ _ ↔
          ((⊤ : G.Subgraph).deleteVerts _).Adj _ _
        simp only [Subgraph.deleteVerts_adj, Subgraph.top_adj, Set.mem_union, not_or]
        tauto }
  let eC := SimpleGraph.Iso.connectedComponentEquiv eH
  have hmem_eC : ∀ C w, w ∈ (eC C).supp ↔ eH.symm w ∈ C.supp := by
    intro C w
    induction C using ConnectedComponent.ind with
    | _ u =>
      change w ∈ ConnectedComponent.supp (SimpleGraph.connectedComponentMk _ (eH u)) ↔
        eH.symm w ∈ ConnectedComponent.supp (SimpleGraph.connectedComponentMk _ u)
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      constructor
      · rintro ⟨p⟩
        simpa using (p.map eH.symm.toHom).reachable
      · rintro ⟨p⟩
        simpa using (p.map eH.toHom).reachable
  have hsupp_eq : ∀ C,
      compVertsAB G (B : Set V) (A : Set V) (eC C) =
        compVertsAB G (A : Set V) (B : Set V) C := by
    intro C; ext v
    simp only [mem_compVertsAB_iff]
    constructor
    · rintro ⟨hv, hmem⟩
      exact ⟨⟨hv.1, by simpa [Set.mem_union, or_comm] using hv.2⟩, (hmem_eC C _).mp hmem⟩
    · rintro ⟨hv, hmem⟩
      refine ⟨⟨hv.1, by simpa [Set.mem_union, or_comm] using hv.2⟩, (hmem_eC C _).mpr ?_⟩
      exact hmem
  have hodd_iff : ∀ C,
      G.IsPartialParityOddComponent W (fun v ↦ (G.degree v : ℤ) - f v)
          (fun v ↦ (G.degree v : ℤ) - g v) (A : Set V) (B : Set V) C ↔
        G.IsPartialParityOddComponent W g f (B : Set V) (A : Set V) (eC C) := by
    intro C
    rw [isPartialParityOddComponent_iff, isPartialParityOddComponent_iff]
    have hp : (∀ v ∈ C.supp, v.val ∉ W →
          (G.degree v.val : ℤ) - f v.val = (G.degree v.val : ℤ) - g v.val) ↔
        (∀ w ∈ (eC C).supp, w.val ∉ W → g w.val = f w.val) := by
      constructor
      · intro h w hw hwW
        have hw' := (hmem_eC C w).mp hw
        have hgf := h (eH.symm w) hw' hwW
        change (G.degree w.val : ℤ) - f w.val = (G.degree w.val : ℤ) - g w.val at hgf
        omega
      · intro h v hv hvW
        have hv' : eH v ∈ (eC C).supp := (hmem_eC C (eH v)).mpr (by simpa using hv)
        have hgf := h (eH v) hv' hvW
        change g v.val = f v.val at hgf
        change (G.degree v.val : ℤ) - f v.val = (G.degree v.val : ℤ) - g v.val
        omega
    set S := compVertsAB G (A : Set V) (B : Set V) C
    have hweight_mod :
        (∀ v ∈ S, v ∉ W → g v = f v) →
          (∑ v ∈ S, ((G.degree v : ℤ) - g v) + (G.crossEdgeCount S B : ℤ) ≡
            ∑ v ∈ S, f v + (G.crossEdgeCount S A : ℤ) [ZMOD 2]) := by
      intro hS
      have hdeg := crossEdgeCount_sum_degree_compVertsAB (le_rfl : G ≤ G) hdisj C
      change ∑ x ∈ S, G.degree x =
        G.crossEdgeCount S S + G.crossEdgeCount S A + G.crossEdgeCount S B at hdeg
      obtain ⟨k, hk⟩ := even_crossEdgeCount_self G S
      have hfg : ∑ v ∈ S, g v ≡ ∑ v ∈ S, f v [ZMOD 2] :=
        sum_modEq_two_of_forall S W (fun v _ hvW ↦ hmod v hvW)
          (fun v hv hvW ↦ by rw [hS v hv hvW])
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hdeg, hk]
      have hstep : ((k + k + G.crossEdgeCount S A + G.crossEdgeCount S B : ℕ) : ℤ) -
          ∑ v ∈ S, g v + (G.crossEdgeCount S B : ℤ) =
          2 * ((k : ℤ) + (G.crossEdgeCount S B : ℤ) - ∑ v ∈ S, g v) +
            (∑ v ∈ S, g v + (G.crossEdgeCount S A : ℤ)) := by
        push_cast; ring
      rw [hstep]
      have h2zero : 2 * ((k : ℤ) + (G.crossEdgeCount S B : ℤ) - ∑ v ∈ S, g v) ≡ 0 [ZMOD 2] :=
        Int.modEq_iff_dvd.mpr ⟨-((k : ℤ) + (G.crossEdgeCount S B : ℤ) - ∑ v ∈ S, g v), by ring⟩
      have hres := h2zero.add (hfg.add_right (G.crossEdgeCount S A : ℤ))
      rwa [zero_add] at hres
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hp.mp h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hp.mpr h1, ?_⟩⟩
    · rw [partialParityCompWeight_eq_sum_compVertsAB] at h2 ⊢
      rw [hsupp_eq C]
      have hS : ∀ v ∈ S, v ∉ W → g v = f v := fun v hv hvW ↦ by
        have h1v := h1 ⟨v, (mem_compVertsAB_iff.mp hv).choose⟩
          (mem_compVertsAB_iff.mp hv).choose_spec hvW
        change (G.degree v : ℤ) - f v = (G.degree v : ℤ) - g v at h1v
        omega
      exact (modEq_two_iff_odd_iff (hweight_mod hS)).mp h2
    · rw [partialParityCompWeight_eq_sum_compVertsAB] at h2 ⊢
      rw [hsupp_eq C] at h2
      have hS : ∀ v ∈ S, v ∉ W → g v = f v := fun v hv hvW ↦ by
        have h1v := (hp.mpr h1) ⟨v, (mem_compVertsAB_iff.mp hv).choose⟩
          (mem_compVertsAB_iff.mp hv).choose_spec hvW
        change (G.degree v : ℤ) - f v = (G.degree v : ℤ) - g v at h1v
        omega
      exact (modEq_two_iff_odd_iff (hweight_mod hS)).mpr h2
  have hcard :
      G.partialParityOddComponentsCard W (fun v ↦ (G.degree v : ℤ) - f v)
          (fun v ↦ (G.degree v : ℤ) - g v) (A : Set V) (B : Set V) =
        G.partialParityOddComponentsCard W g f (B : Set V) (A : Set V) := by
    rw [partialParityOddComponentsCard_def, partialParityOddComponentsCard_def]
    refine Set.ncard_congr (fun C _ ↦ eC C)
      (fun C hC ↦ (hodd_iff C).mp hC)
      (fun _ _ _ _ h ↦ eC.injective h)
      (fun D hD ↦ ⟨eC.symm D, (hodd_iff (eC.symm D)).mpr (by simpa using hD),
        eC.apply_symm_apply D⟩)
  rw [hcard]
  simp only [Finset.sum_sub_distrib]
  ring

/-- **Necessity of Kano–Matsuda's criterion**: if `G` has a partial parity `(g, f)`-factor with
respect to `W`, then `δ_G(A, B) ≥ 0` for all disjoint `A, B : Finset V`. -/
theorem HasPartialParityFactor.partialParityDelta_nonneg {G : SimpleGraph V} {W : Set V}
    {g f : V → ℤ} (hG : G.HasPartialParityFactor W g f) {A B : Finset V} (hdisj : Disjoint A B) :
    0 ≤ G.partialParityDelta W g f A B := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨F, hF⟩ := hG
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let _ : F.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  rw [partialParityDelta_eq]
  have hA_le : ∑ v ∈ A, (F.degree v : ℤ) ≤ ∑ v ∈ A, f v := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    simpa [F.ncard_neighborSet] using hF.ncard_neighborSet_le v
  have hB_le : ∑ v ∈ B, g v ≤ ∑ v ∈ B, (F.degree v : ℤ) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    simpa [F.ncard_neighborSet] using hF.le_ncard_neighborSet v
  set U := (Set.toFinite (Set.univ : Set V)).toFinset
  have hF_univA : ∑ v ∈ A, F.degree v = F.crossEdgeCount A U :=
    sum_degree_eq_crossEdgeCount_univ F A
  have hF_univB : ∑ v ∈ B, F.degree v = F.crossEdgeCount B U :=
    sum_degree_eq_crossEdgeCount_univ F B
  have hG_complA : ∑ v ∈ B, (G.neighborFinset v \ A).card = G.crossEdgeCount B (U \ A) := by
    rw [crossEdgeCount_eq_sum_neighborFinset]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1; ext w; simp [U, Finset.mem_sdiff, Finset.mem_inter]
  have hcomp_union : U =
      (A ∪ B) ∪ Finset.univ.biUnion (compVertsAB G (A : Set V) (B : Set V)) := by
    rw [biUnion_compVertsAB_eq_sdiff]
    ext v
    simp only [U, Set.Finite.mem_toFinset, Set.mem_univ, Finset.mem_union, Finset.mem_sdiff,
      true_and, true_iff]
    tauto
  have hAc_eq : U \ A = B ∪ Finset.univ.biUnion (compVertsAB G (A : Set V) (B : Set V)) := by
    rw [biUnion_compVertsAB_eq_sdiff]
    ext v
    simp only [U, Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
      Finset.mem_union, not_or]
    constructor
    · intro hv
      by_cases hvB : v ∈ B
      · exact Or.inl hvB
      · exact Or.inr ⟨hv, hvB⟩
    · rintro (hvB | ⟨hvA, _⟩)
      · exact Finset.disjoint_right.mp hdisj hvB
      · exact hvA
  have hdisj_AB_comp : Disjoint (A ∪ B)
      (Finset.univ.biUnion (compVertsAB G (A : Set V) (B : Set V))) := by
    rw [biUnion_compVertsAB_eq_sdiff]
    exact Finset.disjoint_sdiff
  have hdisj_B_comp : Disjoint B
      (Finset.univ.biUnion (compVertsAB G (A : Set V) (B : Set V))) := by
    rw [biUnion_compVertsAB_eq_sdiff]
    exact Finset.disjoint_left.mpr fun x hx h ↦ by simp_all
  have hcomp_pair : ∀ C₁ ∈ (Finset.univ : Finset _), ∀ C₂ ∈ (Finset.univ : Finset _),
      C₁ ≠ C₂ → Disjoint (compVertsAB G (A : Set V) (B : Set V) C₁)
        (compVertsAB G (A : Set V) (B : Set V) C₂) :=
    fun _ _ _ _ hne ↦ disjoint_compVertsAB hne
  rw [hcomp_union, crossEdgeCount_union_right F hdisj_AB_comp,
    crossEdgeCount_union_right F hdisj] at hF_univA hF_univB
  rw [crossEdgeCount_biUnion_right F A Finset.univ _ hcomp_pair] at hF_univA
  rw [crossEdgeCount_biUnion_right F B Finset.univ _ hcomp_pair] at hF_univB
  rw [hAc_eq, crossEdgeCount_union_right G hdisj_B_comp,
    crossEdgeCount_biUnion_right G B Finset.univ _ hcomp_pair] at hG_complA
  have hB_mono : F.crossEdgeCount B B ≤ G.crossEdgeCount B B :=
    crossEdgeCount_mono_graph hF.le B B
  let oddComps : Finset
      ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent :=
    Finset.univ.filter (fun C ↦ G.IsPartialParityOddComponent W g f (A : Set V) (B : Set V) C)
  have hcard_odd : (G.partialParityOddComponentsCard W g f (A : Set V) (B : Set V) : ℤ) =
      (oddComps.card : ℤ) := by
    rw [partialParityOddComponentsCard_def, Set.ncard_eq_toFinset_card']
    congr 1; congr 1
    ext C; simp [oddComps]
  have hcomp_term : ∀ C ∈ oddComps,
      (1 : ℤ) ≤ (F.crossEdgeCount A (compVertsAB G (A : Set V) (B : Set V) C) : ℤ) +
        ((G.crossEdgeCount B (compVertsAB G (A : Set V) (B : Set V) C) : ℤ) -
          (F.crossEdgeCount B (compVertsAB G (A : Set V) (B : Set V) C) : ℤ)) := by
    intro C hC
    have hC' : G.IsPartialParityOddComponent W g f (A : Set V) (B : Set V) C := by
      simpa [oddComps] using hC
    set S := compVertsAB G (A : Set V) (B : Set V) C
    have hF_le_G_BC : F.crossEdgeCount B S ≤ G.crossEdgeCount B S :=
      crossEdgeCount_mono_graph hF.le B S
    have hpos_sum : (0 : ℤ) ≤ (F.crossEdgeCount A S : ℤ) +
        ((G.crossEdgeCount B S : ℤ) - (F.crossEdgeCount B S : ℤ)) := by omega
    have hFdeg_sum : ∑ v ∈ S, (F.degree v : ℤ) ≡ ∑ v ∈ S, f v [ZMOD 2] := by
      refine sum_modEq_two_of_forall S W ?_ ?_
      · intro v _ hvW
        simpa [F.ncard_neighborSet] using
          (hF.ncard_neighborSet_modEq_two hvW).trans (hF.bounds_modEq_two hvW)
      · intro v hv hvW
        have hv_supp := (mem_compVertsAB_iff.mp hv).choose_spec
        have hgf : g v = f v := hC'.1 ⟨v, (mem_compVertsAB_iff.mp hv).choose⟩ hv_supp hvW
        have hlo := hF.le_ncard_neighborSet v
        have hhi := hF.ncard_neighborSet_le v
        rw [F.ncard_neighborSet] at hlo hhi
        have heq : (F.degree v : ℤ) = f v := by omega
        rw [heq]
    have hFdeg_cross := crossEdgeCount_sum_degree_compVertsAB hF.le hdisj C
    change ∑ x ∈ S, F.degree x =
      F.crossEdgeCount S S + F.crossEdgeCount S A + F.crossEdgeCount S B at hFdeg_cross
    obtain ⟨k, hk⟩ := even_crossEdgeCount_self F S
    have hmod_F : ∑ v ∈ S, (F.degree v : ℤ) ≡
        (F.crossEdgeCount S A : ℤ) + (F.crossEdgeCount S B : ℤ) [ZMOD 2] := by
      rw [← Nat.cast_sum, hFdeg_cross, hk]
      have hstep : ((k + k + F.crossEdgeCount S A + F.crossEdgeCount S B : ℕ) : ℤ) =
          2 * (k : ℤ) + ((F.crossEdgeCount S A : ℤ) + (F.crossEdgeCount S B : ℤ)) := by
        push_cast; ring
      rw [hstep]
      have h2zero : 2 * (k : ℤ) ≡ 0 [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by ring⟩
      have hres := h2zero.add_right ((F.crossEdgeCount S A : ℤ) + (F.crossEdgeCount S B : ℤ))
      rwa [zero_add] at hres
    have hC_odd := hC'.2
    rw [partialParityCompWeight_eq_sum_compVertsAB] at hC_odd
    have hcross_eq : (F.crossEdgeCount S A : ℤ) + (F.crossEdgeCount S B : ℤ) ≡
        ∑ v ∈ S, f v [ZMOD 2] := hmod_F.symm.trans hFdeg_sum
    have hterm_odd :
        (F.crossEdgeCount A S : ℤ) + ((G.crossEdgeCount B S : ℤ) - (F.crossEdgeCount B S : ℤ)) ≡
          1 [ZMOD 2] := by
      rw [crossEdgeCount_comm F A S, crossEdgeCount_comm G B S, crossEdgeCount_comm F B S]
      have hid : (F.crossEdgeCount S A : ℤ) +
          ((G.crossEdgeCount S B : ℤ) - (F.crossEdgeCount S B : ℤ)) =
          ((F.crossEdgeCount S A : ℤ) + (F.crossEdgeCount S B : ℤ)) +
            (G.crossEdgeCount S B : ℤ) - 2 * (F.crossEdgeCount S B : ℤ) := by ring
      rw [hid]
      have h2zero : (2 : ℤ) * (F.crossEdgeCount S B : ℤ) ≡ 0 [ZMOD 2] :=
        Int.modEq_iff_dvd.mpr ⟨-(F.crossEdgeCount S B : ℤ), by ring⟩
      have hcomb := (hcross_eq.add_right (G.crossEdgeCount S B : ℤ)).sub h2zero
      rw [sub_zero] at hcomb
      exact hcomb.trans hC_odd
    by_contra hlt
    have hzero : (F.crossEdgeCount A S : ℤ) +
        ((G.crossEdgeCount B S : ℤ) - (F.crossEdgeCount B S : ℤ)) = 0 := by omega
    rw [hzero] at hterm_odd
    norm_num [Int.ModEq] at hterm_odd
  have hsum_ge_odd : (oddComps.card : ℤ) ≤
      ∑ C ∈ Finset.univ, ((F.crossEdgeCount A (compVertsAB G (A : Set V) (B : Set V) C) : ℤ) +
        ((G.crossEdgeCount B (compVertsAB G (A : Set V) (B : Set V) C) : ℤ) -
          (F.crossEdgeCount B (compVertsAB G (A : Set V) (B : Set V) C) : ℤ))) := by
    trans ∑ _C ∈ oddComps, (1 : ℤ)
    · simp
    trans ∑ C ∈ oddComps, ((F.crossEdgeCount A (compVertsAB G (A : Set V) (B : Set V) C) : ℤ) +
        ((G.crossEdgeCount B (compVertsAB G (A : Set V) (B : Set V) C) : ℤ) -
          (F.crossEdgeCount B (compVertsAB G (A : Set V) (B : Set V) C) : ℤ)))
    · exact Finset.sum_le_sum hcomp_term
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun C _ _ ↦ ?_
      have := crossEdgeCount_mono_graph hF.le B (compVertsAB G (A : Set V) (B : Set V) C)
      omega
  have h1 : (∑ v ∈ A, (F.degree v : ℤ)) - ∑ v ∈ B, (F.degree v : ℤ) +
      ∑ v ∈ B, ((G.neighborFinset v \ A).card : ℤ) =
      (F.crossEdgeCount A A : ℤ) + ((G.crossEdgeCount B B : ℤ) - (F.crossEdgeCount B B : ℤ)) +
        ∑ C ∈ Finset.univ,
          ((F.crossEdgeCount A (compVertsAB G (A : Set V) (B : Set V) C) : ℤ) +
            ((G.crossEdgeCount B (compVertsAB G (A : Set V) (B : Set V) C) : ℤ) -
              (F.crossEdgeCount B (compVertsAB G (A : Set V) (B : Set V) C) : ℤ))) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, hF_univA, hF_univB, hG_complA]
    push_cast
    rw [crossEdgeCount_comm F B A, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hcard_odd]
  omega

end PartialParityDelta

section Witnesses

/-- Positive witness: `K₂` has a partial parity `(1, 1)`-factor with respect to `{0}`. -/
theorem hasPartialParityFactor_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).HasPartialParityFactor ({0} : Set (Fin 2))
      (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine ⟨⊤, le_rfl, fun v ↦ ?_⟩
  have hcard : ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard = 1 := by
    have hset : (⊤ : SimpleGraph (Fin 2)).neighborSet v = {1 - v} := by
      ext w; fin_cases v <;> fin_cases w <;> simp
    rw [hset, Set.ncard_singleton]
  rw [hcard]
  exact ⟨le_rfl, le_rfl, fun _ ↦ ⟨Int.ModEq.rfl, Int.ModEq.rfl⟩⟩

/-- Negative witness: the edgeless graph on `Fin 2` has negative Kano–Matsuda deficit at
`(∅, ∅)` for `(1, 1)`-bounds and therefore no partial parity `(1, 1)`-factor. -/
theorem not_hasPartialParityFactor_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).HasPartialParityFactor ({0} : Set (Fin 2))
      (fun _ ↦ 1) (fun _ ↦ 1) := by
  rintro ⟨F, hF⟩
  have hbot : F = ⊥ := le_bot_iff.mp hF.le
  subst hbot
  have hle := hF.le_ncard_neighborSet 0
  simp at hle

end Witnesses

end SimpleGraph
