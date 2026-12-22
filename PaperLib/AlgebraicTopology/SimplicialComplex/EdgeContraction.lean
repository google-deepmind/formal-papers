module

public import PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.PL

import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SideCollar
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Star
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# Edge Contractions, Link Conditions, and Preservation of Strong Inducedness

This module develops combinatorial edge contraction on `PreAbstractSimplicialComplex` along an
edge `e = {u, v}` (`PreAbstractSimplicialComplex.edgeContract`), the validity / link condition
(`PreAbstractSimplicialComplex.IsContractibleEdge`), its equivalence with the absence of missing
simplices containing `e` (`isContractibleEdge_iff_not_exists_isMissingSimplex`), the preservation of
strong inducedness and validity under edge contraction (`IsStronglyInduced.edgeContract`),
edge subdivision followed by biased derived subdivision (`IsStronglyInduced.edgeSubdBiased`), and
stellar equivalence and combinatorial sphere-link preservation under interior valid edge
contractions (`PaperLib.PreAbstractSimplicialComplex.stellarEquivalentUpToRelabeling_edgeContract`,
`PaperLib.PreAbstractSimplicialComplex.isCombinatorialSphere_link_edgeContract`).

## Main declarations

- `PreAbstractSimplicialComplex.contractVertex`: vertex quotient map sending `v ↦ u` and fixing
  all other vertices.
- `PreAbstractSimplicialComplex.edgeContract`: simplicial image `K.map (contractVertex u v)`
  contracting an edge `{u, v}` to `u`.
- `PreAbstractSimplicialComplex.IsContractibleEdge`: link condition
  `link K {u} ⊓ link K {v} = link K {u, v}` together with `u ≠ v` and `{u, v} ∈ K`.
- `PreAbstractSimplicialComplex.isContractibleEdge_iff_not_exists_isMissingSimplex`: equivalence
  between `IsContractibleEdge K u v` and `{u, v} ∈ K` (`u ≠ v`) avoiding missing simplices.
- `PreAbstractSimplicialComplex.IsStronglyInduced.isContractibleEdge_ambient`: if `Γ` is strongly
  induced in `Δ` and `{u, v}` is a valid edge of `Γ`, then `{u, v}` is a valid edge of `Δ`.
- `PreAbstractSimplicialComplex.IsStronglyInduced.edgeContract`: if `Γ` is strongly induced in
  `Δ` and `{u, v}` is a valid edge of `Γ`, then `edgeContract Γ u v` is strongly induced in
  `edgeContract Δ u v`.
- `PreAbstractSimplicialComplex.IsStronglyInduced.edgeSubdBiased`: if `Γ` is strongly induced in
  `Δ`, `{u, v} ∈ Γ` with `u ≠ v`, and `w` is fresh in `Δ`, then
  `(stellarSubdivision Γ {u, v} w).map Sum.inl` is strongly induced in
  `biasedDerivedSubdivision (stellarSubdivision Γ {u, v} w) (stellarSubdivision Δ {u, v} w)`.
- `PreAbstractSimplicialComplex.IsEdgeMove`: elementary Alexander--Newman edge move (edge
  subdivision or valid edge contraction, up to injective relabeling).
- `PreAbstractSimplicialComplex.isContractibleEdge_stellarSubdivision_edge` and
  `PreAbstractSimplicialComplex.edgeContract_stellarSubdivision_edge`: every inverse elementary
  edge subdivision is a valid edge contraction.
- `PaperLib.PreAbstractSimplicialComplex.stellarEquivalentUpToRelabeling_edgeContract`,
  `PaperLib.PreAbstractSimplicialComplex.isCombinatorialSphere_link_edgeContract`, and
  `PaperLib.PreAbstractSimplicialComplex.isCombinatorialManifold_edgeContract`: intrinsic
  stellar equivalence, preservation of combinatorial sphere links, and combinatorial manifold
  preservation under interior valid edge contractions.
- Concrete positive and negative witnesses on `Fin 4` (empty triangle / missing simplex vs.
  valid edge contraction).

## References

* Karim Adiprasito, Zuzana Patáková, *A higher-dimensional version of Fáry's theorem*,
  arXiv:2404.12265 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace PreAbstractSimplicialComplex

/-! ### 1. Edge Contraction and the Link Condition -/

section EdgeContraction

variable {ι : Type*} [DecidableEq ι]

/-- The vertex identification map contracting `v` onto `u` and fixing all other vertices. -/
def contractVertex (u v : ι) (x : ι) : ι :=
  if x = v then u else x

@[simp] theorem contractVertex_self_right (u v : ι) : contractVertex u v v = u := by
  simp [contractVertex]

@[simp] theorem contractVertex_self_left (u v : ι) : contractVertex u v u = u := by
  by_cases huv : u = v <;> simp [contractVertex, huv]

@[simp] theorem contractVertex_of_ne {u v x : ι} (hxv : x ≠ v) : contractVertex u v x = x := by
  simp [contractVertex, hxv]

theorem contractVertex_eq_iff {u v x y : ι} :
    contractVertex u v x = y ↔ (x = v ∧ y = u) ∨ (x ≠ v ∧ x = y) := by
  by_cases hxv : x = v
  · subst hxv; simp [eq_comm]
  · simp [hxv]

theorem contractVertex_image_eq_of_notMem {u v : ι} {σ : Finset ι} (hvσ : v ∉ σ) :
    σ.image (contractVertex u v) = σ := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨y, hyσ, rfl⟩
    have hyv : y ≠ v := fun h ↦ hvσ (h ▸ hyσ)
    rwa [contractVertex_of_ne hyv]
  · intro hxσ
    exact ⟨x, hxσ, contractVertex_of_ne (fun h ↦ hvσ (h ▸ hxσ))⟩

theorem contractVertex_image_pair (u v : ι) :
    ({u, v} : Finset ι).image (contractVertex u v) = {u} := by
  ext x
  simp only [mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩ <;> simp
  · rintro rfl; exact ⟨x, Or.inl rfl, by simp⟩

/-- The **edge contraction** of `K` along the edge `{u, v}`, obtained by identifying `v` with `u`
via `contractVertex u v`. -/
def edgeContract (K : PreAbstractSimplicialComplex ι) (u v : ι) :
    PreAbstractSimplicialComplex ι :=
  K.map (contractVertex u v)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.edgeContract`. -/
theorem edgeContract_def (K : PreAbstractSimplicialComplex ι) (u v : ι) :
    edgeContract K u v = K.map (contractVertex u v) :=
  rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.edgeContract`. -/
@[simp, grind =]
theorem mem_edgeContract_iff {K : PreAbstractSimplicialComplex ι} {u v : ι} {σ : Finset ι} :
    σ ∈ edgeContract K u v ↔ ∃ τ ∈ K, τ.image (contractVertex u v) = σ :=
  mem_map_iff

/-- Edge contraction is monotone in the complex. -/
theorem edgeContract_mono {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) (u v : ι) :
    edgeContract K u v ≤ edgeContract L u v :=
  map_mono_complex (contractVertex u v) h

/-- Vertex `v` never appears in any face of `edgeContract K u v` when `u ≠ v`. -/
theorem notMem_of_mem_edgeContract {K : PreAbstractSimplicialComplex ι} {u v : ι} (huv : u ≠ v)
    {σ : Finset ι} (hσ : σ ∈ edgeContract K u v) : v ∉ σ := by
  obtain ⟨τ, -, rfl⟩ := mem_edgeContract_iff.mp hσ
  intro hvmem
  obtain ⟨x, -, hx⟩ := mem_image.mp hvmem
  by_cases hxv : x = v
  · rw [hxv, contractVertex_self_right] at hx; exact huv hx
  · rw [contractVertex_of_ne hxv] at hx; exact hxv hx

/-- Finiteness of faces is preserved by edge contraction. -/
theorem finite_faces_edgeContract {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (u v : ι) :
    (edgeContract K u v).faces.Finite := by
  have hsub : (edgeContract K u v).faces ⊆
      (fun τ : Finset ι ↦ τ.image (contractVertex u v)) '' K.faces := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := mem_edgeContract_iff.mp hσ
    exact ⟨τ, hτ, rfl⟩
  exact (hfin.image _).subset hsub

/-- An edge `{u, v}` of `K` is **valid** (satisfies the **link condition**) if `u ≠ v`,
`{u, v} ∈ K`, and `link K {u} ⊓ link K {v} = link K {u, v}`.

Equivalently (`isContractibleEdge_iff_not_exists_isMissingSimplex`), `{u, v}` is not contained in
any missing simplex of `K`, so contracting `{u, v}` produces a genuine simplicial complex (without
creating unintended identifications across the boundary of the edge star). -/
def IsContractibleEdge (K : PreAbstractSimplicialComplex ι) (u v : ι) : Prop :=
  u ≠ v ∧ ({u, v} : Finset ι) ∈ K ∧ link K {u} ⊓ link K {v} = link K {u, v}

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsContractibleEdge`. -/
theorem isContractibleEdge_def (K : PreAbstractSimplicialComplex ι) (u v : ι) :
    IsContractibleEdge K u v ↔
      u ≠ v ∧ ({u, v} : Finset ι) ∈ K ∧ link K {u} ⊓ link K {v} = link K {u, v} :=
  Iff.rfl

/-- `IsContractibleEdge` is symmetric in `u` and `v`. -/
theorem IsContractibleEdge.symm {K : PreAbstractSimplicialComplex ι} {u v : ι}
    (h : IsContractibleEdge K u v) : IsContractibleEdge K v u := by
  refine ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2.1, ?_⟩
  rw [inf_comm, Finset.pair_comm]
  exact h.2.2

/-- The inclusion `link K {u, v} ≤ link K {u} ⊓ link K {v}` always holds. -/
theorem link_pair_le_inf (K : PreAbstractSimplicialComplex ι) (u v : ι) :
    link K {u, v} ≤ link K {u} ⊓ link K {v} := by
  intro ρ hρ
  obtain ⟨hρK, hdisj, hunion⟩ := mem_link.mp hρ
  have hρne : ρ.Nonempty := (K.isRelLowerSet_faces hρK).1
  have hu : u ∉ ρ := fun h ↦ Finset.disjoint_left.mp hdisj h (by simp)
  have hv : v ∉ ρ := fun h ↦ Finset.disjoint_left.mp hdisj h (by simp)
  refine ⟨mem_link.mpr ⟨hρK, Finset.disjoint_singleton_right.mpr hu, ?_⟩,
    mem_link.mpr ⟨hρK, Finset.disjoint_singleton_right.mpr hv, ?_⟩⟩
  · exact (K.isRelLowerSet_faces hunion).2
      (union_subset_union Subset.rfl (by simp)) (hρne.mono subset_union_left)
  · exact (K.isRelLowerSet_faces hunion).2
      (union_subset_union Subset.rfl (by simp)) (hρne.mono subset_union_left)

/-- **Missing-simplex characterization of valid edge contractions**: an edge `{u, v} ∈ K`
(`u ≠ v`) satisfies the link condition `IsContractibleEdge K u v` if and only if `{u, v}` is not
contained in any missing simplex of `K`. -/
theorem isContractibleEdge_iff_not_exists_isMissingSimplex
    {K : PreAbstractSimplicialComplex ι} {u v : ι} (huv : u ≠ v) (he : ({u, v} : Finset ι) ∈ K) :
    IsContractibleEdge K u v ↔
      ¬ ∃ σ : Finset ι, IsMissingSimplex K σ ∧ ({u, v} : Finset ι) ⊆ σ := by
  classical
  constructor
  · rintro ⟨-, -, hlink⟩ ⟨σ, hmiss, hsub⟩
    let ρ := σ \ {u, v}
    have hρne : ρ.Nonempty := by
      rw [sdiff_nonempty]
      intro hσsub
      have heq : σ = {u, v} := Subset.antisymm hσsub hsub
      exact hmiss.2.1 (heq ▸ he)
    have hdisj : Disjoint ρ {u, v} := sdiff_disjoint
    have huρ : u ∉ ρ := fun h ↦ Finset.disjoint_left.mp hdisj h (by simp)
    have hvρ : v ∉ ρ := fun h ↦ Finset.disjoint_left.mp hdisj h (by simp)
    have hρu_ssub : ρ ∪ {u} ⊂ σ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset sdiff_subset
        (singleton_subset_iff.mpr (hsub (by simp))), fun heq ↦ ?_⟩
      have hv_in : v ∈ ρ ∪ {u} := heq.symm ▸ hsub (by simp)
      rcases mem_union.mp hv_in with hv' | hvu
      · exact hvρ hv'
      · exact huv (mem_singleton.mp hvu).symm
    have hρv_ssub : ρ ∪ {v} ⊂ σ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset sdiff_subset
        (singleton_subset_iff.mpr (hsub (by simp))), fun heq ↦ ?_⟩
      have hu_in : u ∈ ρ ∪ {v} := heq.symm ▸ hsub (by simp)
      rcases mem_union.mp hu_in with hu' | huv'
      · exact huρ hu'
      · exact huv (mem_singleton.mp huv')
    have hρu : ρ ∪ {u} ∈ K := hmiss.2.2 _ (hρne.mono subset_union_left) hρu_ssub
    have hρv : ρ ∪ {v} ∈ K := hmiss.2.2 _ (hρne.mono subset_union_left) hρv_ssub
    have hρK : ρ ∈ K := (K.isRelLowerSet_faces hρu).2 subset_union_left hρne
    have hρ_inf : ρ ∈ link K {u} ⊓ link K {v} :=
      ⟨mem_link.mpr ⟨hρK, Finset.disjoint_singleton_right.mpr huρ, hρu⟩,
       mem_link.mpr ⟨hρK, Finset.disjoint_singleton_right.mpr hvρ, hρv⟩⟩
    rw [hlink] at hρ_inf
    have hunion : ρ ∪ {u, v} = σ := sdiff_union_of_subset hsub
    exact hmiss.2.1 (hunion ▸ (mem_link.mp hρ_inf).2.2)
  · intro hnomiss
    refine ⟨huv, he, le_antisymm ?_ (link_pair_le_inf K u v)⟩
    intro ρ hρ
    by_contra hnotlink
    obtain ⟨hρu, hρv⟩ := hρ
    obtain ⟨hρK, hu_disj, hρuK⟩ := mem_link.mp hρu
    obtain ⟨-, hv_disj, hρvK⟩ := mem_link.mp hρv
    have hdisj : Disjoint ρ {u, v} := by
      rw [Finset.disjoint_insert_right]
      exact ⟨Finset.disjoint_singleton_right.mp hu_disj, hv_disj⟩
    have hnotface : ρ ∪ {u, v} ∉ K := fun hf ↦
      hnotlink (mem_link.mpr ⟨hρK, hdisj, hf⟩)
    let bad := ρ.powerset.filter fun ρ' ↦ ρ' ∪ {u, v} ∉ K
    have hbad_ne : bad.Nonempty := ⟨ρ, mem_filter.mpr ⟨mem_powerset_self ρ, hnotface⟩⟩
    obtain ⟨ρ', hρ'bad, hρ'min⟩ := bad.exists_min_image Finset.card hbad_ne
    have hρ'sub : ρ' ⊆ ρ := mem_powerset.mp (mem_filter.mp hρ'bad).1
    have hρ'notK : ρ' ∪ {u, v} ∉ K := (mem_filter.mp hρ'bad).2
    apply hnomiss
    refine ⟨ρ' ∪ {u, v}, ⟨(singleton_nonempty u).mono
      (by intro x hx; exact mem_union_right _ (by simp [mem_singleton.mp hx])), hρ'notK, ?_⟩,
      subset_union_right⟩
    intro τ hτne hτssub
    by_cases huτ : u ∈ τ
    · by_cases hvτ : v ∈ τ
      · have hτ'_sub : τ \ {u, v} ⊆ ρ' := by
          intro x hx
          obtain ⟨hxτ, hxnot⟩ := mem_sdiff.mp hx
          rcases mem_union.mp (hτssub.1 hxτ) with hxρ' | hxuv
          · exact hxρ'
          · exact (hxnot hxuv).elim
        have hτ'_card : (τ \ {u, v}).card < ρ'.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hτ'_sub, fun heq ↦ ?_⟩)
          apply hτssub.2
          intro x hx
          rcases mem_union.mp hx with hxρ' | hxuv
          · rw [← heq] at hxρ'; exact (mem_sdiff.mp hxρ').1
          · rcases mem_insert.mp hxuv with rfl | hxv
            · exact huτ
            · rw [mem_singleton.mp hxv]; exact hvτ
        have hτ'_notbad : τ \ {u, v} ∉ bad := fun hmem ↦
          not_le_of_gt hτ'_card (hρ'min _ hmem)
        have hτ'_mem_K : (τ \ {u, v}) ∪ {u, v} ∈ K := by
          by_contra hnot
          exact hτ'_notbad (mem_filter.mpr ⟨mem_powerset.mpr (hτ'_sub.trans hρ'sub), hnot⟩)
        have huvτ : ({u, v} : Finset ι) ⊆ τ := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hxv
          · exact huτ
          · rwa [mem_singleton.mp hxv]
        rwa [sdiff_union_of_subset huvτ] at hτ'_mem_K
      · have hτsub : τ ⊆ ρ ∪ {u} := fun x hx ↦ by
          rcases mem_union.mp (hτssub.1 hx) with hxρ' | hxuv
          · exact mem_union_left _ (hρ'sub hxρ')
          · rcases mem_insert.mp hxuv with rfl | hxv
            · exact mem_union_right _ (mem_singleton_self x)
            · exact (hvτ (mem_singleton.mp hxv ▸ hx)).elim
        exact (K.isRelLowerSet_faces hρuK).2 hτsub hτne
    · have hτsub : τ ⊆ ρ ∪ {v} := fun x hx ↦ by
        rcases mem_union.mp (hτssub.1 hx) with hxρ' | hxuv
        · exact mem_union_left _ (hρ'sub hxρ')
        · rcases mem_insert.mp hxuv with rfl | hxv
          · exact (huτ hx).elim
          · exact mem_union_right _ hxv
      exact (K.isRelLowerSet_faces hρvK).2 hτsub hτne

end EdgeContraction

/-! ### 2. Strong Inducedness under Edge Contraction and Edge Subdivision -/

section StronglyInducedOperations

variable {ι : Type*} [DecidableEq ι] {Γ Δ : PreAbstractSimplicialComplex ι}

/-- **Validity transfer (Lemma 4, part 1, Adiprasito--Patáková, )**:
if `Γ` is a strongly induced subcomplex of `Δ` and `{u, v}` is a valid edge of `Γ`, then `{u, v}`
is also a valid edge of `Δ`. -/
theorem IsStronglyInduced.isContractibleEdge_ambient
    (h : IsStronglyInduced Γ Δ) {u v : ι} (hvalid : IsContractibleEdge Γ u v) :
    IsContractibleEdge Δ u v := by
  classical
  have huv : u ≠ v := hvalid.1
  have heΓ : ({u, v} : Finset ι) ∈ Γ := hvalid.2.1
  have heΔ : ({u, v} : Finset ι) ∈ Δ := h.1 heΓ
  rw [isContractibleEdge_iff_not_exists_isMissingSimplex huv heΔ]
  rintro ⟨σ, hmissΔ, hsub⟩
  have hinter : 2 ≤ (σ.filter fun w ↦ ({w} : Finset ι) ∈ Γ).card := by
    have hpair_sub : ({u, v} : Finset ι) ⊆ σ.filter fun w ↦ ({w} : Finset ι) ∈ Γ := by
      intro w hw
      refine mem_filter.mpr ⟨hsub hw, singleton_mem_of_mem heΓ hw⟩
    calc
      2 = ({u, v} : Finset ι).card := (Finset.card_pair huv).symm
      _ ≤ (σ.filter fun w ↦ ({w} : Finset ι) ∈ Γ).card := Finset.card_le_card hpair_sub
  have hmissΓ : IsMissingSimplex Γ σ := h.isMissingSimplex_of_two_le_card_inter hmissΔ hinter
  exact (isContractibleEdge_iff_not_exists_isMissingSimplex huv heΓ).mp hvalid ⟨σ, hmissΓ, hsub⟩

private lemma mem_edgeContract_iff_of_notMem_pair {K : PreAbstractSimplicialComplex ι}
    {u v : ι} {σ : Finset ι} (hu : u ∉ σ) (hv : v ∉ σ) :
    σ ∈ edgeContract K u v ↔ σ ∈ K := by
  rw [mem_edgeContract_iff]
  constructor
  · rintro ⟨τ, hτK, hτeq⟩
    have hvτ : v ∉ τ := fun hvmem ↦
      hu (hτeq ▸ mem_image.mpr ⟨v, hvmem, contractVertex_self_right u v⟩)
    rw [contractVertex_image_eq_of_notMem hvτ] at hτeq
    exact hτeq ▸ hτK
  · intro hσK
    exact ⟨σ, hσK, contractVertex_image_eq_of_notMem hv⟩

private lemma edgeContract_inf_closedStar_of_notMem_pair
    (h : IsStronglyInduced Γ Δ) {u v : ι} (hvalid : IsContractibleEdge Γ u v)
    {σ : Finset ι} (hσΔ : σ ∈ Δ) (hσΓ : σ ∉ Γ) (huσ : u ∉ σ) (hvσ : v ∉ σ) :
    ∃ τ' : Finset ι, (τ'.Nonempty → τ' ∈ edgeContract Γ u v) ∧
      edgeContract Γ u v ⊓ closedStar (edgeContract Δ u v) σ = simplex τ' := by
  have huΓ : ({u} : Finset ι) ∈ Γ := singleton_mem_of_mem hvalid.2.1 (by simp)
  have hvΓ : ({v} : Finset ι) ∈ Γ := singleton_mem_of_mem hvalid.2.1 (by simp)
  obtain ⟨τ, hτΓ, hτeq⟩ := h.2 σ hσΔ hσΓ
  refine ⟨τ.image (contractVertex u v), ?_, SetLike.ext fun ρ ↦ ?_⟩
  · intro hne
    exact mem_edgeContract_iff.mpr ⟨τ, hτΓ (Finset.Nonempty.of_image hne), rfl⟩
  · rw [mem_inf, mem_closedStar, mem_simplex]
    constructor
    · rintro ⟨hρΓ, _, hρσΔ⟩
      have hρne : ρ.Nonempty := ((edgeContract Γ u v).isRelLowerSet_faces hρΓ).1
      obtain ⟨ω, hωΔ, hωeq⟩ := mem_edgeContract_iff.mp hρσΔ
      have hσsubω : σ ⊆ ω := fun x hx ↦ by
        have hximg : x ∈ ω.image (contractVertex u v) := hωeq.symm ▸ mem_union_right _ hx
        obtain ⟨y, hyω, hyx⟩ := mem_image.mp hximg
        by_cases hyv : y = v
        · rw [hyv, contractVertex_self_right] at hyx
          exact (huσ (hyx ▸ hx)).elim
        · rw [contractVertex_of_ne hyv] at hyx
          exact hyx ▸ hyω
      refine ⟨hρne, fun x hxρ ↦ ?_⟩
      have hximg : x ∈ ω.image (contractVertex u v) := hωeq.symm ▸ mem_union_left _ hxρ
      obtain ⟨y, hyω, hyx⟩ := mem_image.mp hximg
      have hyΓ : ({y} : Finset ι) ∈ Γ := by
        by_cases hyv : y = v
        · exact hyv ▸ hvΓ
        · rw [contractVertex_of_ne hyv] at hyx
          subst hyx
          obtain ⟨η, hηΓ, hηeq⟩ := mem_edgeContract_iff.mp hρΓ
          have hxη : y ∈ η.image (contractVertex u v) := hηeq.symm ▸ hxρ
          obtain ⟨z, hzη, hzy⟩ := mem_image.mp hxη
          by_cases hzv : z = v
          · rw [hzv, contractVertex_self_right] at hzy
            exact hzy ▸ huΓ
          · rw [contractVertex_of_ne hzv] at hzy
            exact hzy ▸ singleton_mem_of_mem hηΓ hzη
      have hyσ : ({y} : Finset ι) ∪ σ ∈ Δ :=
        (Δ.isRelLowerSet_faces hωΔ).2 (union_subset (singleton_subset_iff.mpr hyω) hσsubω)
          (Nonempty.mono subset_union_left (singleton_nonempty y))
      have hymem : ({y} : Finset ι) ∈ Γ ⊓ closedStar Δ σ :=
        ⟨hyΓ, mem_closedStar.mpr ⟨h.1 hyΓ, hyσ⟩⟩
      rw [hτeq, mem_simplex] at hymem
      exact mem_image.mpr ⟨y, hymem.2 (mem_singleton_self y), hyx⟩
    · rintro ⟨hρne, hρsub⟩
      obtain ⟨ω, hωsubτ, rfl⟩ := Finset.subset_image_iff.mp hρsub
      have hωne : ω.Nonempty := Finset.Nonempty.of_image hρne
      have hωmem : ω ∈ Γ ⊓ closedStar Δ σ := by
        rw [hτeq, mem_simplex]
        exact ⟨hωne, hωsubτ⟩
      have hωΓ : ω ∈ Γ := hωmem.1
      have hωσΔ : ω ∪ σ ∈ Δ := (mem_closedStar.mp hωmem.2).2
      have himg_eq : (ω ∪ σ).image (contractVertex u v) = ω.image (contractVertex u v) ∪ σ := by
        rw [Finset.image_union, contractVertex_image_eq_of_notMem hvσ]
      refine ⟨mem_edgeContract_iff.mpr ⟨ω, hωΓ, rfl⟩,
        mem_edgeContract_iff.mpr ⟨ω, h.1 hωΓ, rfl⟩,
        mem_edgeContract_iff.mpr ⟨ω ∪ σ, hωσΔ, himg_eq⟩⟩

/-- If `Γ` is a strongly induced subcomplex of `Δ` and `{u, v}` is a valid edge of `Γ`, then
`edgeContract Γ u v` is a strongly induced subcomplex of `edgeContract Δ u v` (and `{u, v}` is
also a valid edge of `Δ`). -/
theorem IsStronglyInduced.edgeContract
    (h : IsStronglyInduced Γ Δ) {u v : ι} (hvalid : IsContractibleEdge Γ u v) :
    IsStronglyInduced (PreAbstractSimplicialComplex.edgeContract Γ u v)
      (PreAbstractSimplicialComplex.edgeContract Δ u v) := by
  classical
  have huv : u ≠ v := hvalid.1
  have huΓ : ({u} : Finset ι) ∈ Γ := singleton_mem_of_mem hvalid.2.1 (by simp)
  have hvΓ : ({v} : Finset ι) ∈ Γ := singleton_mem_of_mem hvalid.2.1 (by simp)
  refine ⟨edgeContract_mono h.1 u v, fun σ hσΔ hσΓ ↦ ?_⟩
  have hvσ : v ∉ σ := notMem_of_mem_edgeContract huv hσΔ
  let σ_out : Finset ι :=
    σ.filter fun w ↦ ({w} : Finset ι) ∉ PreAbstractSimplicialComplex.edgeContract Γ u v
  let σ_in : Finset ι :=
    σ.filter fun w ↦ ({w} : Finset ι) ∈ PreAbstractSimplicialComplex.edgeContract Γ u v
  have h_out_ne : σ_out.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hverts : ∀ w ∈ σ, ({w} : Finset ι) ∈ PreAbstractSimplicialComplex.edgeContract Γ u v :=
      fun w hw ↦ by
        by_contra hnot
        have : w ∈ σ_out := mem_filter.mpr ⟨hw, hnot⟩
        rw [hempty] at this
        exact notMem_empty w this
    obtain ⟨ω, hωΔ, hωeq⟩ := mem_edgeContract_iff.mp hσΔ
    have hω_verts : ∀ x ∈ ω, ({x} : Finset ι) ∈ Γ := fun x hx ↦ by
      by_cases hxv : x = v
      · exact hxv ▸ hvΓ
      · have hxσ : x ∈ σ := hωeq ▸ mem_image.mpr ⟨x, hx, contractVertex_of_ne hxv⟩
        obtain ⟨η, hηΓ, hηeq⟩ := mem_edgeContract_iff.mp (hverts x hxσ)
        have hxη : x ∈ η.image (contractVertex u v) := hηeq.symm ▸ mem_singleton_self x
        obtain ⟨z, hzη, hzx⟩ := mem_image.mp hxη
        by_cases hzv : z = v
        · rw [hzv, contractVertex_self_right] at hzx
          exact hzx ▸ huΓ
        · rw [contractVertex_of_ne hzv] at hzx
          exact hzx ▸ singleton_mem_of_mem hηΓ hzη
    have hωΓ : ω ∈ Γ := h.isInduced.2 ω hωΔ hω_verts
    exact hσΓ (mem_edgeContract_iff.mpr ⟨ω, hωΓ, hωeq⟩)
  have hv_out : v ∉ σ_out := fun hmem ↦ hvσ (mem_filter.mp hmem).1
  have hu_out : u ∉ σ_out := fun hmem ↦ by
    have hnot := (mem_filter.mp hmem).2
    exact hnot (mem_edgeContract_iff.mpr ⟨{u}, huΓ, by simp⟩)
  have h_out_mem_cΔ : σ_out ∈ PreAbstractSimplicialComplex.edgeContract Δ u v :=
    ((PreAbstractSimplicialComplex.edgeContract Δ u v).isRelLowerSet_faces hσΔ).2
      (filter_subset _ _) h_out_ne
  have h_out_mem_Δ : σ_out ∈ Δ :=
    (mem_edgeContract_iff_of_notMem_pair hu_out hv_out).mp h_out_mem_cΔ
  have h_out_not_Γ : σ_out ∉ Γ := fun hmem ↦ by
    obtain ⟨w, hw⟩ := h_out_ne
    have hwΓ : ({w} : Finset ι) ∈ Γ := singleton_mem_of_mem hmem hw
    have hwne : w ≠ v := fun h' ↦ hv_out (h' ▸ hw)
    have hwcΓ : ({w} : Finset ι) ∈ PreAbstractSimplicialComplex.edgeContract Γ u v :=
      mem_edgeContract_iff.mpr ⟨{w}, hwΓ, by simp [hwne]⟩
    exact (mem_filter.mp hw).2 hwcΓ
  obtain ⟨τ', hτ'Γ, hτ'eq⟩ :=
    edgeContract_inf_closedStar_of_notMem_pair h hvalid h_out_mem_Δ h_out_not_Γ hu_out hv_out
  refine ⟨τ', hτ'Γ, SetLike.ext fun ρ ↦ ?_⟩
  rw [mem_inf, mem_closedStar, mem_simplex]
  constructor
  · rintro ⟨hρΓ, hρΔ, hρσΔ⟩
    have hρ_sub : ρ ∪ σ_out ⊆ ρ ∪ σ := union_subset_union Subset.rfl (filter_subset _ _)
    have hρne : ρ.Nonempty :=
      ((PreAbstractSimplicialComplex.edgeContract Γ u v).isRelLowerSet_faces hρΓ).1
    have hρoutΔ : ρ ∪ σ_out ∈ PreAbstractSimplicialComplex.edgeContract Δ u v :=
      ((PreAbstractSimplicialComplex.edgeContract Δ u v).isRelLowerSet_faces hρσΔ).2
        hρ_sub (hρne.mono subset_union_left)
    have hmem : ρ ∈ PreAbstractSimplicialComplex.edgeContract Γ u v ⊓
        closedStar (PreAbstractSimplicialComplex.edgeContract Δ u v) σ_out :=
      ⟨hρΓ, mem_closedStar.mpr ⟨hρΔ, hρoutΔ⟩⟩
    rw [hτ'eq, mem_simplex] at hmem
    exact hmem
  · rintro ⟨hρne, hρsub⟩
    have h_in_sub_τ' : σ_in ⊆ τ' := fun w hw ↦ by
      have hwσ : w ∈ σ := (mem_filter.mp hw).1
      have hwcΓ : ({w} : Finset ι) ∈ PreAbstractSimplicialComplex.edgeContract Γ u v :=
        (mem_filter.mp hw).2
      have hsub : ({w} : Finset ι) ∪ σ_out ⊆ σ :=
        union_subset (singleton_subset_iff.mpr hwσ) (filter_subset _ _)
      have hwout : ({w} : Finset ι) ∪ σ_out ∈ PreAbstractSimplicialComplex.edgeContract Δ u v :=
        ((PreAbstractSimplicialComplex.edgeContract Δ u v).isRelLowerSet_faces hσΔ).2 hsub
          (Nonempty.mono subset_union_left (singleton_nonempty w))
      have hmem : ({w} : Finset ι) ∈ PreAbstractSimplicialComplex.edgeContract Γ u v ⊓
          closedStar (PreAbstractSimplicialComplex.edgeContract Δ u v) σ_out :=
        ⟨hwcΓ, mem_closedStar.mpr ⟨edgeContract_mono h.1 u v hwcΓ, hwout⟩⟩
      rw [hτ'eq, mem_simplex] at hmem
      exact hmem.2 (mem_singleton_self w)
    have hρ_in_mem : ρ ∪ σ_in ∈ PreAbstractSimplicialComplex.edgeContract Γ u v ⊓
        closedStar (PreAbstractSimplicialComplex.edgeContract Δ u v) σ_out := by
      rw [hτ'eq, mem_simplex]
      exact ⟨hρne.mono subset_union_left, union_subset hρsub h_in_sub_τ'⟩
    have hunion_eq : (ρ ∪ σ_in) ∪ σ_out = ρ ∪ σ := by
      rw [union_assoc]
      congr 1
      ext x
      simp only [σ_in, σ_out, mem_union, mem_filter]
      tauto
    have hρΓ : ρ ∈ PreAbstractSimplicialComplex.edgeContract Γ u v :=
      ((PreAbstractSimplicialComplex.edgeContract Γ u v).isRelLowerSet_faces hρ_in_mem.1).2
        subset_union_left hρne
    exact ⟨hρΓ, edgeContract_mono h.1 u v hρΓ, hunion_eq ▸ (mem_closedStar.mp hρ_in_mem.2).2⟩

/-- If `Γ` is a strongly induced subcomplex of `Δ`, `{u, v}` is an edge of `Γ`, and `w` is a
vertex, then the edge subdivision `stellarSubdivision Γ {u, v} w` (embedded via `Sum.inl`) is a
strongly induced subcomplex of the biased derived subdivision of the pair
`stellarSubdivision Γ {u, v} w ≤ stellarSubdivision Δ {u, v} w`. -/
theorem IsStronglyInduced.edgeSubdBiased
    (h : IsStronglyInduced Γ Δ) {u v w : ι} (he : ({u, v} : Finset ι) ∈ Γ) :
    IsStronglyInduced
      ((stellarSubdivision Γ {u, v} w).map (Sum.inl : ι → ι ⊕ Finset ι))
      (biasedDerivedSubdivision (stellarSubdivision Γ {u, v} w) (stellarSubdivision Δ {u, v} w)) :=
  isStronglyInduced_biasedDerivedSubdivision (h.isInduced.stellarSubdivision (v := w) he)

end StronglyInducedOperations

/-! ### 3. Alexander--Newman Edge Moves -/

section EdgeMoves

variable {ι : Type*} [DecidableEq ι]

/-- Elementary edge subdivision move on a fixed vertex type `ι`: starring a `1`-simplex `{u, v}`
(`u ≠ v`) at a fresh vertex `w`. -/
def IsEdgeSubdMove (K L : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ u v w : ι, u ≠ v ∧ ({u, v} : Finset ι) ∈ K ∧ ({w} : Finset ι) ∉ K ∧
    L = stellarSubdivision K {u, v} w

/-- Elementary valid edge contraction move on a fixed vertex type `ι`: contracting a valid edge
`{u, v}` of `K`. -/
def IsContractibleEdgeMove (K L : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ u v : ι, IsContractibleEdge K u v ∧ L = edgeContract K u v

/-- A single Alexander--Newman edge move (either an edge subdivision or a valid edge contraction)
on a fixed vertex type `ι`. -/
def IsEdgeMove (K L : PreAbstractSimplicialComplex ι) : Prop :=
  IsEdgeSubdMove K L ∨ IsContractibleEdgeMove K L

/-- Reflexive-transitive closure of Alexander--Newman edge moves on a fixed vertex type `ι`. -/
def EdgeMoveReachable (K L : PreAbstractSimplicialComplex ι) : Prop :=
  Relation.ReflTransGen IsEdgeMove K L

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsEdgeSubdMove`. -/
theorem isEdgeSubdMove_iff {K L : PreAbstractSimplicialComplex ι} :
    IsEdgeSubdMove K L ↔
      ∃ u v w : ι, u ≠ v ∧ ({u, v} : Finset ι) ∈ K ∧ ({w} : Finset ι) ∉ K ∧
        L = stellarSubdivision K {u, v} w :=
  Iff.rfl

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsContractibleEdgeMove`. -/
theorem isContractibleEdgeMove_iff {K L : PreAbstractSimplicialComplex ι} :
    IsContractibleEdgeMove K L ↔ ∃ u v : ι, IsContractibleEdge K u v ∧ L = edgeContract K u v :=
  Iff.rfl

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsEdgeMove`. -/
theorem isEdgeMove_iff {K L : PreAbstractSimplicialComplex ι} :
    IsEdgeMove K L ↔ IsEdgeSubdMove K L ∨ IsContractibleEdgeMove K L :=
  Iff.rfl

/-- An edge subdivision is a stellar move. -/
theorem IsEdgeSubdMove.isStellarMove {K L : PreAbstractSimplicialComplex ι}
    (h : IsEdgeSubdMove K L) : IsStellarMove K L := by
  obtain ⟨u, v, w, -, he, hw, rfl⟩ := h
  exact isStellarMove_stellarSubdivision he hw

/-- An injective vertex relabeling carries an edge subdivision to an edge subdivision. -/
theorem IsEdgeSubdMove.map {κ : Type*} [DecidableEq κ]
    {K L : PreAbstractSimplicialComplex ι} (h : IsEdgeSubdMove K L)
    (f : ι → κ) (hf : Function.Injective f) :
    IsEdgeSubdMove (K.map f) (L.map f) := by
  obtain ⟨u, v, w, huv, he, hw, rfl⟩ := h
  refine ⟨f u, f v, f w, hf.ne huv, ?_, ?_, ?_⟩
  · simpa [Finset.image_insert, Finset.image_singleton] using
      (mem_map_iff.mpr ⟨{u, v}, he, rfl⟩ : ({u, v} : Finset ι).image f ∈ K.map f)
  · intro hfw
    obtain ⟨τ, hτ, hτeq⟩ := mem_map_iff.mp hfw
    have hwτ : w ∈ τ := hf.mem_finset_image.mp (hτeq ▸ mem_singleton_self (f w))
    exact hw (singleton_mem_of_mem hτ hwτ)
  · rw [map_stellarSubdivision f hf, Finset.image_insert, Finset.image_singleton]

/-- An injective vertex relabeling preserves `IsContractibleEdge`. -/
theorem IsContractibleEdge.map {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {u v : ι} (h : IsContractibleEdge K u v)
    (f : ι → κ) (hf : Function.Injective f) :
    IsContractibleEdge (K.map f) (f u) (f v) := by
  have he' : ({f u, f v} : Finset κ) ∈ K.map f := by
    simpa [Finset.image_insert, Finset.image_singleton] using
      (mem_map_iff.mpr ⟨{u, v}, h.2.1, rfl⟩ : ({u, v} : Finset ι).image f ∈ K.map f)
  rw [isContractibleEdge_iff_not_exists_isMissingSimplex (hf.ne h.1) he']
  rintro ⟨σ', hmiss', hsub'⟩
  have hcard : 2 ≤ σ'.card := by
    calc
      2 = ({f u, f v} : Finset κ).card := (Finset.card_pair (hf.ne h.1)).symm
      _ ≤ σ'.card := Finset.card_le_card hsub'
  have hrange : ∀ y ∈ σ', ∃ x : ι, f x = y := fun y hy ↦ by
    have hyK := hmiss'.singleton_mem hcard hy
    obtain ⟨τ, -, hτeq⟩ := mem_map_iff.mp hyK
    obtain ⟨x, -, hx⟩ := mem_image.mp (hτeq.symm ▸ mem_singleton_self y)
    exact ⟨x, hx⟩
  let σ := σ'.preimage f hf.injOn
  have hσimg : σ.image f = σ' := by
    ext y
    simp only [mem_image, σ, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; obtain ⟨x, rfl⟩ := hrange y hy; exact ⟨x, hy, rfl⟩
  have hσsub : ({u, v} : Finset ι) ⊆ σ := by
    intro x hx
    refine mem_preimage.mpr (hsub' ?_)
    rcases mem_insert.mp hx with rfl | hxv
    · simp
    · simp [mem_singleton.mp hxv]
  have hmiss : IsMissingSimplex K σ := by
    refine ⟨Finset.Nonempty.of_image (hσimg.symm ▸ hmiss'.1),
      fun hσK ↦ hmiss'.2.1 (mem_map_iff.mpr ⟨σ, hσK, hσimg⟩), fun τ hτne hτσ ↦ ?_⟩
    have hτimg : τ.image f ⊂ σ' := by
      rw [← hσimg]
      exact (Finset.image_ssubset_image hf).mpr hτσ
    have hτ'K : τ.image f ∈ K.map f := hmiss'.2.2 _ (hτne.image f) hτimg
    obtain ⟨ρ, hρK, hρeq⟩ := mem_map_iff.mp hτ'K
    rwa [(Finset.image_inj hf).mp hρeq] at hρK
  exact (isContractibleEdge_iff_not_exists_isMissingSimplex h.1 h.2.1).mp h ⟨σ, hmiss, hσsub⟩

/-- An injective vertex relabeling commutes with edge contraction. -/
theorem map_edgeContract {κ : Type*} [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) (u v : ι) (f : ι → κ) (hf : Function.Injective f) :
    (edgeContract K u v).map f = edgeContract (K.map f) (f u) (f v) := by
  rw [edgeContract_def, edgeContract_def, map_map, map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, contractVertex]
  by_cases hxv : x = v
  · simp [hxv]
  · simp [hxv, hf.ne hxv]

/-- An injective vertex relabeling carries a valid edge contraction to a valid edge contraction. -/
theorem IsContractibleEdgeMove.map {κ : Type*} [DecidableEq κ]
    {K L : PreAbstractSimplicialComplex ι} (h : IsContractibleEdgeMove K L)
    (f : ι → κ) (hf : Function.Injective f) :
    IsContractibleEdgeMove (K.map f) (L.map f) := by
  obtain ⟨u, v, hvalid, rfl⟩ := h
  exact ⟨f u, f v, hvalid.map f hf, map_edgeContract K u v f hf⟩

/-- An injective vertex relabeling preserves `IsEdgeMove`. -/
theorem IsEdgeMove.map {κ : Type*} [DecidableEq κ]
    {K L : PreAbstractSimplicialComplex ι} (h : IsEdgeMove K L)
    (f : ι → κ) (hf : Function.Injective f) :
    IsEdgeMove (K.map f) (L.map f) :=
  h.elim (fun h1 ↦ Or.inl (h1.map f hf)) (fun h2 ↦ Or.inr (h2.map f hf))

/-- After subdividing an edge `{u, v} ∈ K` (`u ≠ v`) at a fresh vertex `w` (`{w} ∉ K`), the new
half-edge `{u, w}` is valid (`IsContractibleEdge`). -/
theorem isContractibleEdge_stellarSubdivision_edge {K : PreAbstractSimplicialComplex ι}
    {u v w : ι} (huv : u ≠ v) (he : ({u, v} : Finset ι) ∈ K) (hw : ({w} : Finset ι) ∉ K) :
    IsContractibleEdge (stellarSubdivision K {u, v} w) u w := by
  have huK : ({u} : Finset ι) ∈ K := singleton_mem_of_mem he (by simp)
  have huw : u ≠ w := fun h ↦ hw (h ▸ huK)
  have huw_not : ¬ ({u, v} : Finset ι) ⊆ ({u} : Finset ι) := fun h ↦
    huv (mem_singleton.mp (h (by simp))).symm
  have huw_mem : ({u, w} : Finset ι) ∈ stellarSubdivision K {u, v} w := by
    rw [Finset.pair_comm u w]
    refine (insert_mem_stellarSubdivision_iff
      (Finset.notMem_singleton.mpr huw.symm)).mpr ⟨huw_not, ?_⟩
    simpa [Finset.singleton_union] using he
  refine ⟨huw, huw_mem, le_antisymm ?_ (link_pair_le_inf _ u w)⟩
  intro ρ hρ
  obtain ⟨hρu, hρw⟩ := hρ
  obtain ⟨hρL, hu_disj, hρuL⟩ := mem_link.mp hρu
  obtain ⟨-, hw_disj, hρwL⟩ := mem_link.mp hρw
  have huρ : u ∉ ρ := Finset.disjoint_singleton_right.mp hu_disj
  have hwρ : w ∉ ρ := Finset.disjoint_singleton_right.mp hw_disj
  have hρw_mem : insert w ρ ∈ stellarSubdivision K {u, v} w := by
    rwa [show insert w ρ = ρ ∪ {w} by rw [Finset.union_comm, Finset.singleton_union]]
  obtain ⟨-, hρuvK⟩ := (insert_mem_stellarSubdivision_iff hwρ).mp hρw_mem
  have hw_not_ρu : w ∉ ρ ∪ {u} := by simp [hwρ, huw.symm]
  obtain ⟨-, hnot_uv⟩ := (mem_stellarSubdivision_iff_of_notMem hw_not_ρu).mp hρuL
  have hdisj : Disjoint ρ {u, w} := by
    rw [Finset.disjoint_insert_right]
    exact ⟨huρ, hw_disj⟩
  refine mem_link.mpr ⟨hρL, hdisj, ?_⟩
  have heq : ρ ∪ {u, w} = insert w (ρ ∪ {u}) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [heq, insert_mem_stellarSubdivision_iff hw_not_ρu]
  refine ⟨hnot_uv, ?_⟩
  have hunion : (ρ ∪ {u}) ∪ {u, v} = ρ ∪ {u, v} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rwa [hunion]

/-- Contracting the new half-edge `{u, w}` onto `u` after subdividing `{u, v} ∈ K` (`u ≠ v`) at a
fresh vertex `w` (`{w} ∉ K`) recovers `K` on the nose. In particular, every inverse elementary edge
subdivision is a valid edge contraction (`IsContractibleEdgeMove`). -/
theorem edgeContract_stellarSubdivision_edge {K : PreAbstractSimplicialComplex ι}
    {u v w : ι} (huv : u ≠ v) (he : ({u, v} : Finset ι) ∈ K) (hw : ({w} : Finset ι) ∉ K) :
    edgeContract (stellarSubdivision K {u, v} w) u w = K ∧
    IsContractibleEdgeMove (stellarSubdivision K {u, v} w) K := by
  have hvalid := isContractibleEdge_stellarSubdivision_edge huv he hw
  have heq : edgeContract (stellarSubdivision K {u, v} w) u w = K := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_edgeContract_iff]
    constructor
    · rintro ⟨τ, hτL, rfl⟩
      have hτne : τ.Nonempty := ((stellarSubdivision K {u, v} w).isRelLowerSet_faces hτL).1
      by_cases hwτ : w ∈ τ
      · let ρ := τ.erase w
        have hwρ : w ∉ ρ := Finset.notMem_erase w τ
        have hτ_eq : τ = insert w ρ := (Finset.insert_erase hwτ).symm
        obtain ⟨-, hρuv⟩ := (insert_mem_stellarSubdivision_iff hwρ).mp (hτ_eq ▸ hτL)
        have himg : τ.image (contractVertex u w) = insert u ρ := by
          rw [hτ_eq, Finset.image_insert, contractVertex_self_right,
            contractVertex_image_eq_of_notMem hwρ]
        rw [himg]
        refine (K.isRelLowerSet_faces hρuv).2 ?_ (Finset.insert_nonempty u ρ)
        exact Finset.insert_subset (Finset.mem_union_right _ (by simp)) Finset.subset_union_left
      · obtain ⟨hτK, -⟩ := (mem_stellarSubdivision_iff_of_notMem hwτ).mp hτL
        rwa [contractVertex_image_eq_of_notMem hwτ]
    · intro hσK
      have hwσ : w ∉ σ := notMem_of_singleton_notMem hw hσK
      by_cases huvσ : ({u, v} : Finset ι) ⊆ σ
      · let ρ := σ.erase u
        have huσ : u ∈ σ := huvσ (by simp)
        have hwρ : w ∉ ρ := fun h ↦ hwσ (Finset.mem_of_mem_erase h)
        have hnotuv : ¬ ({u, v} : Finset ι) ⊆ ρ := fun h ↦
          Finset.notMem_erase u σ (h (by simp))
        have hρuv : ρ ∪ {u, v} = σ := by
          ext x
          simp only [ρ, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨-, hx⟩ | rfl | rfl)
            · exact hx
            · exact huσ
            · exact huvσ (by simp)
          · intro hx
            by_cases hxu : x = u
            · exact Or.inr (Or.inl hxu)
            · exact Or.inl ⟨hxu, hx⟩
        have hinsL : insert w ρ ∈ stellarSubdivision K {u, v} w :=
          (insert_mem_stellarSubdivision_iff hwρ).mpr ⟨hnotuv, hρuv.symm ▸ hσK⟩
        refine ⟨insert w ρ, hinsL, ?_⟩
        rw [Finset.image_insert, contractVertex_self_right,
          contractVertex_image_eq_of_notMem hwρ, Finset.insert_erase huσ]
      · refine ⟨σ, (mem_stellarSubdivision_iff_of_notMem hwσ).mpr ⟨hσK, huvσ⟩, ?_⟩
        exact contractVertex_image_eq_of_notMem hwσ
  exact ⟨heq, ⟨u, w, hvalid, heq.symm⟩⟩

end EdgeMoves

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The hollow triangle (boundary of 2-simplex) on `Fin 3`: edge `{0, 1}` is NOT valid because
`{0, 1, 2}` is a missing simplex containing `{0, 1}`. -/
theorem not_isContractibleEdge_simplexBoundary_fin_three :
    ¬ IsContractibleEdge (simplexBoundary (Finset.univ : Finset (Fin 3))) 0 1 := by
  have he : ({0, 1} : Finset (Fin 3)) ∈ simplexBoundary Finset.univ := by
    rw [mem_simplexBoundary]
    exact ⟨by decide, by decide⟩
  rw [isContractibleEdge_iff_not_exists_isMissingSimplex (by decide) he]
  push Not
  refine ⟨Finset.univ, ⟨by decide, ?_, fun τ hτne hτssub ↦ ?_⟩, by decide⟩
  · rw [mem_simplexBoundary]; simp
  · exact mem_simplexBoundary.mpr ⟨hτne, hτssub⟩

/-- In the filled 2-simplex on `Fin 3`, edge `{0, 1}` IS valid (there are no missing simplices
inside `simplex univ`), and contracting `{0, 1}` yields the 1-simplex `{0, 2}`. -/
theorem isContractibleEdge_simplex_fin_three :
    IsContractibleEdge (simplex (Finset.univ : Finset (Fin 3))) 0 1 ∧
    edgeContract (simplex (Finset.univ : Finset (Fin 3))) 0 1 =
      simplex ({0, 2} : Finset (Fin 3)) := by
  have he : ({0, 1} : Finset (Fin 3)) ∈ simplex (Finset.univ : Finset (Fin 3)) := by
    rw [mem_simplex]; exact ⟨by decide, subset_univ _⟩
  refine ⟨(isContractibleEdge_iff_not_exists_isMissingSimplex (by decide) he).mpr ?_, ?_⟩
  · rintro ⟨σ, hmiss, -⟩
    exact hmiss.2.1 (mem_simplex.mpr ⟨hmiss.1, subset_univ _⟩)
  · rw [edgeContract_def, map_simplex]
    have hset : (Finset.univ : Finset (Fin 3)).image (contractVertex 0 1) = {0, 2} := by
      decide
    rw [hset]

end Witnesses

end PreAbstractSimplicialComplex

/-! ### 5. Stellar Equivalence and Sphere-Link Preservation under Interior Edge Contraction -/

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

private lemma link_link_singleton_eq_pair {ι : Type*} [DecidableEq ι]
    (K : _root_.PreAbstractSimplicialComplex ι) {u v : ι} (huv : u ≠ v) :
    link (link K {v}) {u} = link K {u, v} := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_link, mem_link, mem_link, mem_link]
  constructor
  · rintro ⟨⟨hρK, hdv, -⟩, hdu, -, -, hρuv⟩
    have hdisj : Disjoint ρ {u, v} := by
      rw [Finset.disjoint_insert_right]
      exact ⟨Finset.disjoint_singleton_right.mp hdu, hdv⟩
    have hunion : (ρ ∪ {u}) ∪ {v} = ρ ∪ {u, v} := by
      ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    exact ⟨hρK, hdisj, hunion ▸ hρuv⟩
  · rintro ⟨hρK, hdisj, hρuv⟩
    have hρne : ρ.Nonempty := (K.isRelLowerSet_faces hρK).1
    have hu : u ∉ ρ := fun h ↦ Finset.disjoint_left.mp hdisj h (by simp)
    have hv : v ∉ ρ := fun h ↦ Finset.disjoint_left.mp hdisj h (by simp)
    have hρu : ρ ∪ {u} ∈ K :=
      (K.isRelLowerSet_faces hρuv).2 (union_subset_union Subset.rfl (by simp))
        (hρne.mono subset_union_left)
    have hρv : ρ ∪ {v} ∈ K :=
      (K.isRelLowerSet_faces hρuv).2 (union_subset_union Subset.rfl (by simp))
        (hρne.mono subset_union_left)
    have hunion : (ρ ∪ {u}) ∪ {v} = ρ ∪ {u, v} := by
      ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    exact ⟨⟨hρK, Finset.disjoint_singleton_right.mpr hv, hρv⟩,
      Finset.disjoint_singleton_right.mpr hu,
      ⟨hρu, Finset.disjoint_singleton_right.mpr (by simp [hv, huv.symm]), hunion.symm ▸ hρuv⟩⟩

private lemma sdiffFacets_closedStar_eq_deletion {ι : Type*} [DecidableEq ι]
    {S : _root_.PreAbstractSimplicialComplex ι} {x : ι} {k : ℕ}
    (hS : IsCombinatorialSphere S (k + 1)) (hx : ({x} : Finset ι) ∈ S) :
    sdiffFacets S (closedStar S {x}) (k + 1) = deletion S {x} := by
  refine le_antisymm ?_ ?_
  · intro σ hσ
    obtain ⟨hne, F, hFS, -, hFnot, hσF⟩ := mem_sdiffFacets_iff.mp hσ
    refine mem_deletion.mpr ⟨(S.isRelLowerSet_faces hFS).2 hσF hne, fun hsub ↦ ?_⟩
    have hxF : x ∈ F := hσF (hsub (mem_singleton_self x))
    have hFun : F ∪ {x} = F := Finset.union_eq_left.mpr (singleton_subset_iff.mpr hxF)
    exact hFnot (mem_closedStar.mpr ⟨hFS, hFun.symm ▸ hFS⟩)
  · intro σ hσ
    obtain ⟨hσS, hnotx⟩ := mem_deletion.mp hσ
    have hσne : σ.Nonempty := (S.isRelLowerSet_faces hσS).1
    have hxσ : x ∉ σ := fun h ↦ hnotx (singleton_subset_iff.mpr h)
    by_cases hσx : σ ∪ {x} ∈ S
    · have hσlk : σ ∈ link S {x} :=
        mem_link.mpr ⟨hσS, Finset.disjoint_singleton_right.mpr hxσ, hσx⟩
      have hlk_sph : IsCombinatorialSphere (link S {x}) k := by
        simpa using hS.link_isCombinatorialSphere hx (by simp)
      obtain ⟨ρ, hρlk, hσρ, hρc⟩ := hlk_sph.isPure.exists_coface hσlk
      obtain ⟨hρS, hρdisj, hρxS⟩ := mem_link.mp hρlk
      have hρxc : (ρ ∪ {x}).card = k + 2 := by
        rw [Finset.card_union_of_disjoint hρdisj, hρc, Finset.card_singleton]
      obtain ⟨y, hy_not, hyS⟩ := hS.isClosedWeakPseudomanifold.exists_other_facet
        (Nat.succ_pos k) hρxS hρxc (mem_union_right _ (mem_singleton_self x))
      have hxρ : x ∉ ρ := Finset.disjoint_singleton_right.mp hρdisj
      have herase : (ρ ∪ {x}).erase x = ρ := by
        rw [Finset.union_comm, Finset.singleton_union, Finset.erase_insert hxρ]
      rw [herase] at hyS
      have hyρ : y ∉ ρ := fun h ↦ hy_not (mem_union_left _ h)
      have hyx : y ≠ x := fun h ↦ hy_not (mem_union_right _ (mem_singleton.mpr h))
      have hxF₂ : x ∉ insert y ρ := by simp [hyx.symm, hxρ]
      have hF₂c : (insert y ρ).card = k + 2 := by rw [Finset.card_insert_of_notMem hyρ, hρc]
      have hF₂not : insert y ρ ∉ closedStar S {x} := fun hcs ↦ by
        have hle := hS.isPure.card_le (mem_closedStar.mp hcs).2
        have hcard : (insert y ρ ∪ {x}).card = k + 3 := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hxF₂),
            hF₂c, Finset.card_singleton]
        omega
      exact mem_sdiffFacets_iff.mpr
        ⟨hσne, insert y ρ, hyS, hF₂c, hF₂not, hσρ.trans (Finset.subset_insert y ρ)⟩
    · obtain ⟨F, hFS, hσF, hFc⟩ := hS.isPure.exists_coface hσS
      have hFnot : F ∉ closedStar S {x} := fun hcs ↦
        hσx ((S.isRelLowerSet_faces (mem_closedStar.mp hcs).2).2
          (union_subset_union hσF Subset.rfl) (hσne.mono subset_union_left))
      exact mem_sdiffFacets_iff.mpr ⟨hσne, F, hFS, hFc, hFnot, hσF⟩

private lemma deletion_isCombinatorialBall_and_ballBoundary {ι : Type*} [DecidableEq ι]
    {S : _root_.PreAbstractSimplicialComplex ι} {x : ι} {n : ℕ}
    (hS : IsCombinatorialSphere S n) (hx : ({x} : Finset ι) ∈ S) :
    IsCombinatorialBall (deletion S {x}) n ∧
      ballBoundary (deletion S {x}) n = link S {x} := by
  cases n with
  | zero =>
    obtain ⟨a, b, hab, rfl⟩ := isCombinatorialSphere_zero_iff.mp hS
    have hxmem : x ∈ ({a, b} : Finset ι) :=
      (mem_simplexBoundary.mp hx).2.1 (mem_singleton_self x)
    let z : ι := if x = a then b else a
    have hzx : z ≠ x := by
      rcases mem_insert.mp hxmem with rfl | hxb
      · simp [z, hab.symm]
      · simp [z, mem_singleton.mp hxb, hab, hab.symm]
    have hzmem : z ∈ ({a, b} : Finset ι) := by
      by_cases hxa : x = a <;> simp [z, hxa]
    have hdel : deletion (simplexBoundary ({a, b} : Finset ι)) {x} = simplex {z} := by
      refine SetLike.ext fun σ ↦ ?_
      rw [mem_deletion, mem_simplexBoundary, mem_simplex]
      constructor
      · rintro ⟨⟨hne, hssub⟩, hnotx⟩
        have hxσ : x ∉ σ := fun h ↦ hnotx (singleton_subset_iff.mpr h)
        refine ⟨hne, fun y hy ↦ mem_singleton.mpr ?_⟩
        rcases mem_insert.mp hxmem with rfl | hxb
        · rcases mem_insert.mp (hssub.1 hy) with rfl | hyb
          · exact (hxσ hy).elim
          · simp [z, mem_singleton.mp hyb]
        · have hxe : x = b := mem_singleton.mp hxb
          rcases mem_insert.mp (hssub.1 hy) with rfl | hyb
          · simp [z, hxe, hab.symm]
          · exact (hxσ (hxe.symm ▸ mem_singleton.mp hyb ▸ hy)).elim
      · rintro ⟨hne, hsub⟩
        have hσeq : σ = {z} := Subset.antisymm hsub (singleton_subset_iff.mpr <| by
          obtain ⟨y, hy⟩ := hne; rwa [← mem_singleton.mp (hsub hy)])
        subst hσeq
        refine ⟨⟨singleton_nonempty z, Finset.ssubset_iff_subset_ne.mpr
          ⟨singleton_subset_iff.mpr hzmem, fun heq ↦ hzx (mem_singleton.mp (heq ▸ hxmem)).symm⟩⟩,
          fun hsub' ↦ hzx (mem_singleton.mp (hsub' (mem_singleton_self x))).symm⟩
    have hlk : link (simplexBoundary ({a, b} : Finset ι)) {x} = ⊥ := by
      refine SetLike.ext fun ρ ↦ ⟨fun hρ ↦ ?_, False.elim⟩
      obtain ⟨hρS, hdisj, hρx⟩ := mem_link.mp hρ
      have hρne : ρ.Nonempty := ((simplexBoundary ({a, b} : Finset ι)).isRelLowerSet_faces hρS).1
      have hlt := Finset.card_lt_card (mem_simplexBoundary.mp hρx).2
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_pair hab] at hlt
      have hpos : 0 < ρ.card := Finset.card_pos.mpr hρne
      omega
    exact ⟨isCombinatorialBall_zero_iff.mpr ⟨z, hdel⟩, by rw [ballBoundary_zero, hlk]⟩
  | succ k =>
    have hB : IsCombinatorialBall (closedStar S {x}) (k + 1) :=
      (isCombinatorialBall_map_iff
        (TauCeti.partitionEmbedding (· ∈ ({x} : Finset ι))).injective).mp
        (hS.isCombinatorialManifold.isCombinatorialBall_map_closedStar hx)
    have hsdiff : sdiffFacets S (closedStar S {x}) (k + 1) = deletion S {x} :=
      sdiffFacets_closedStar_eq_deletion hS hx
    have hball : IsCombinatorialBall (deletion S {x}) (k + 1) := by
      rw [← hsdiff]
      exact hS.isCombinatorialBall_eraseFacets (Nat.succ_pos k) hB closedStar_le
    have hbdry : ballBoundary (deletion S {x}) (k + 1) = link S {x} := by
      rw [ballBoundary_of_ne_zero _ (Nat.succ_ne_zero k), ← hsdiff,
        pseudomanifoldBoundary_eraseFacets (Nat.succ_pos k) hS closedStar_le,
        ← inf_eraseFacets_eq_pseudomanifoldBoundary (Nat.succ_pos k) hS
          (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hB)
          closedStar_le,
        hsdiff, inf_comm, closedStar_inf_deletion_eq_disjJoin hx,
        simplexBoundary_singleton, disjJoin_bot_left]
    exact ⟨hball, hbdry⟩

private lemma stellarEquivalent_edgeContract_infinite {κ : Type*} [DecidableEq κ] [Infinite κ]
    {Δ : _root_.PreAbstractSimplicialComplex κ} {u v : κ} {n : ℕ}
    (hΔfin : Δ.faces.Finite) (hvalid : IsContractibleEdge Δ u v)
    (hv_sph : IsCombinatorialSphere (link Δ {v}) n) :
    StellarEquivalent (edgeContract Δ u v) Δ := by
  have huv : u ≠ v := hvalid.1
  have huv_mem : ({u, v} : Finset κ) ∈ Δ := hvalid.2.1
  have hu_mem : ({u} : Finset κ) ∈ Δ := singleton_mem_of_mem huv_mem (by simp)
  have hv_mem : ({v} : Finset κ) ∈ Δ := singleton_mem_of_mem huv_mem (by simp)
  have hu_lk : ({u} : Finset κ) ∈ link Δ {v} := by
    refine mem_link.mpr ⟨hu_mem, Finset.disjoint_singleton.mpr huv, ?_⟩
    simpa [Finset.singleton_union] using huv_mem
  let Fixed := deletion Δ {v}
  let D := deletion (link Δ {v}) {u}
  obtain ⟨hD, hbdry_lk⟩ := deletion_isCombinatorialBall_and_ballBoundary hv_sph hu_lk
  have hbdry : ballBoundary D n = link Δ {u, v} :=
    hbdry_lk.trans (link_link_singleton_eq_pair Δ huv)
  have hFixed : Fixed.faces.Finite := hΔfin.subset (fun _ h ↦ (mem_deletion.mp h).1)
  have hsub : disjJoin (⊥ : _root_.PreAbstractSimplicialComplex κ) D ≤ Fixed := by
    rw [disjJoin_bot_left]
    intro σ hσ
    obtain ⟨hσΔ, hdv, -⟩ := mem_link.mp (mem_deletion.mp hσ).1
    exact mem_deletion.mpr ⟨hσΔ, fun hsub' ↦
      Finset.disjoint_singleton_right.mp hdv (hsub' (mem_singleton_self v))⟩
  have hw : ({u} : Finset κ) ∉ (⊥ : _root_.PreAbstractSimplicialComplex κ) ⊔ D := by
    rw [bot_sup_eq]; exact fun hmem ↦ (mem_deletion.mp hmem).2 Subset.rfl
  have hq : ({v} : Finset κ) ∉ Fixed ⊔ (⊥ : _root_.PreAbstractSimplicialComplex κ) := by
    rw [sup_bot_eq]; exact fun hmem ↦ (mem_deletion.mp hmem).2 Subset.rfl
  have hw_bdry : ∀ τ ∈ D, insert u τ ∈ Fixed → τ ∈ ballBoundary D n := by
    intro τ hτ hins
    obtain ⟨hτlk, hnotu⟩ := mem_deletion.mp hτ
    have hτuΔ : τ ∪ {u} ∈ Δ := by
      have h1 := (mem_deletion.mp hins).1
      rwa [show insert u τ = τ ∪ {u} by rw [Finset.union_comm, Finset.singleton_union]] at h1
    have hτlku : τ ∈ link Δ {u} := mem_link.mpr ⟨(mem_link.mp hτlk).1,
      Finset.disjoint_singleton_right.mpr (fun h ↦ hnotu (singleton_subset_iff.mpr h)), hτuΔ⟩
    rw [hbdry, ← hvalid.2.2]
    exact ⟨hτlku, hτlk⟩
  have hsc := sideCollar_stellarEquivalent hD hFixed Set.finite_empty hsub (bot_inf_eq D)
    hw hq huv hw_bdry
  rw [disjJoin_bot_left, disjJoin_bot_left] at hsc
  have hlhs : Fixed ⊔ disjJoin (point u) D = edgeContract Δ u v := by
    refine SetLike.ext fun σ ↦ ?_
    rw [_root_.PreAbstractSimplicialComplex.mem_sup, mem_disjJoin_iff]
    constructor
    · rintro (hF | hpt | hDmem | ⟨α, hα, β, hβ, rfl⟩)
      · obtain ⟨hσΔ, hnotv⟩ := mem_deletion.mp hF
        exact mem_edgeContract_iff.mpr ⟨σ, hσΔ,
          contractVertex_image_eq_of_notMem (fun h ↦ hnotv (singleton_subset_iff.mpr h))⟩
      · rw [mem_point.mp hpt]
        exact mem_edgeContract_iff.mpr ⟨{u}, hu_mem, by simp⟩
      · obtain ⟨hσΔ, hnotv⟩ := mem_deletion.mp
          ((by simpa only [disjJoin_bot_left] using hsub : D ≤ Fixed) hDmem)
        exact mem_edgeContract_iff.mpr ⟨σ, hσΔ,
          contractVertex_image_eq_of_notMem (fun h ↦ hnotv (singleton_subset_iff.mpr h))⟩
      · rw [mem_point.mp hα]
        obtain ⟨-, hdv, hβvΔ⟩ := mem_link.mp (mem_deletion.mp hβ).1
        refine mem_edgeContract_iff.mpr ⟨β ∪ {v}, hβvΔ, ?_⟩
        rw [Finset.image_union,
          contractVertex_image_eq_of_notMem (Finset.disjoint_singleton_right.mp hdv),
          Finset.image_singleton, contractVertex_self_right, Finset.union_comm]
    · intro hσ
      obtain ⟨τ, hτΔ, rfl⟩ := mem_edgeContract_iff.mp hσ
      by_cases hvτ : v ∈ τ
      · let β := τ.erase v
        have hvβ : v ∉ β := Finset.notMem_erase v τ
        have hτeq : τ = insert v β := (Finset.insert_erase hvτ).symm
        have himg : τ.image (contractVertex u v) = insert u β := by
          rw [hτeq, Finset.image_insert, contractVertex_self_right,
            contractVertex_image_eq_of_notMem hvβ]
        rcases β.eq_empty_or_nonempty with hβe | hβne
        · rw [himg, hβe]; exact Or.inr (Or.inl (mem_point.mpr rfl))
        · by_cases huβ : u ∈ β
          · rw [himg, Finset.insert_eq_of_mem huβ]
            exact Or.inl (mem_deletion.mpr ⟨(Δ.isRelLowerSet_faces hτΔ).2
              (Finset.erase_subset v τ) hβne, fun hsub' ↦ hvβ (hsub' (mem_singleton_self v))⟩)
          · have hβΔ : β ∈ Δ := (Δ.isRelLowerSet_faces hτΔ).2 (Finset.erase_subset v τ) hβne
            have hβv : β ∪ {v} ∈ Δ := by
              rwa [Finset.union_comm, Finset.singleton_union, ← hτeq]
            have hβD : β ∈ D := mem_deletion.mpr
              ⟨mem_link.mpr ⟨hβΔ, Finset.disjoint_singleton_right.mpr hvβ, hβv⟩,
                fun hsub' ↦ huβ (hsub' (mem_singleton_self u))⟩
            rw [himg]
            exact Or.inr (Or.inr (Or.inr ⟨{u}, mem_point.mpr rfl, β, hβD,
              Finset.singleton_union u β⟩))
      · rw [contractVertex_image_eq_of_notMem hvτ]
        exact Or.inl (mem_deletion.mpr ⟨hτΔ, fun hsub' ↦ hvτ (hsub' (mem_singleton_self v))⟩)
  have hrhs : Fixed ⊔ (disjJoin (point v) D ⊔ disjJoin (simplex {v, u}) (ballBoundary D n)) =
      Δ := by
    rw [hbdry]
    refine SetLike.ext fun σ ↦ ?_
    rw [_root_.PreAbstractSimplicialComplex.mem_sup, _root_.PreAbstractSimplicialComplex.mem_sup,
      mem_disjJoin_iff, mem_disjJoin_iff]
    constructor
    · rintro (hF | (hpt | hDmem | ⟨α, hα, β, hβ, rfl⟩) | (hsm | hlk | ⟨α, hα, β, hβ, rfl⟩))
      · exact (mem_deletion.mp hF).1
      · rw [mem_point.mp hpt]; exact hv_mem
      · exact (mem_link.mp (mem_deletion.mp hDmem).1).1
      · rw [mem_point.mp hα, Finset.union_comm]; exact (mem_link.mp (mem_deletion.mp hβ).1).2.2
      · obtain ⟨hne, hsub'⟩ := mem_simplex.mp hsm
        rw [Finset.pair_comm] at hsub'
        exact (Δ.isRelLowerSet_faces huv_mem).2 hsub' hne
      · exact (mem_link.mp hlk).1
      · obtain ⟨hαne, hαsub⟩ := mem_simplex.mp hα
        rw [Finset.pair_comm] at hαsub
        exact (Δ.isRelLowerSet_faces (mem_link.mp hβ).2.2).2
          (union_subset (hαsub.trans subset_union_right) subset_union_left)
          (hαne.mono subset_union_left)
    · intro hσΔ
      by_cases hvσ : v ∈ σ
      · let β := σ.erase v
        have hvβ : v ∉ β := Finset.notMem_erase v σ
        have hσeq : σ = insert v β := (Finset.insert_erase hvσ).symm
        rcases β.eq_empty_or_nonempty with hβe | hβne
        · rw [hσeq, hβe]; exact Or.inr (Or.inl (Or.inl (mem_point.mpr rfl)))
        · have hβΔ : β ∈ Δ := (Δ.isRelLowerSet_faces hσΔ).2 (Finset.erase_subset v σ) hβne
          have hβv : β ∪ {v} ∈ Δ := by
            rwa [Finset.union_comm, Finset.singleton_union, ← hσeq]
          by_cases huβ : u ∈ β
          · let γ := β.erase u
            have hσγ : σ = {v, u} ∪ γ := by
              rw [hσeq, ← Finset.insert_erase huβ]
              ext x; simp only [mem_insert, mem_union, mem_singleton]; tauto
            rcases γ.eq_empty_or_nonempty with hγe | hγne
            · rw [hσγ, hγe, Finset.union_empty]
              exact Or.inr (Or.inr (Or.inl (mem_simplex.mpr
                ⟨Finset.insert_nonempty v {u}, Subset.rfl⟩)))
            · have hγΔ : γ ∈ Δ := (Δ.isRelLowerSet_faces hσΔ).2
                ((Finset.erase_subset u β).trans (Finset.erase_subset v σ)) hγne
              have hdisj : Disjoint γ {u, v} := by
                rw [Finset.disjoint_insert_right]
                exact ⟨Finset.notMem_erase u β, Finset.disjoint_singleton_right.mpr
                  (fun h ↦ hvβ (Finset.mem_of_mem_erase h))⟩
              have hγuv : γ ∪ {u, v} = σ := by rw [hσγ, Finset.union_comm, Finset.pair_comm]
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨{v, u},
                mem_simplex.mpr ⟨Finset.insert_nonempty v {u}, Subset.rfl⟩, γ,
                mem_link.mpr ⟨hγΔ, hdisj, hγuv.symm ▸ hσΔ⟩, hσγ.symm⟩)))
          · have hβD : β ∈ D := mem_deletion.mpr
              ⟨mem_link.mpr ⟨hβΔ, Finset.disjoint_singleton_right.mpr hvβ, hβv⟩,
                fun hsub' ↦ huβ (hsub' (mem_singleton_self u))⟩
            exact Or.inr (Or.inl (Or.inr (Or.inr ⟨{v}, mem_point.mpr rfl, β, hβD,
              by rw [Finset.singleton_union, ← hσeq]⟩)))
      · exact Or.inl (mem_deletion.mpr ⟨hσΔ, fun hsub' ↦ hvσ (hsub' (mem_singleton_self v))⟩)
  rwa [hlhs, hrhs] at hsc

/-- **Stellar Equivalence of Interior Valid Edge Contractions** (Alexander 1930; Newman 1931;
Rourke--Sanderson 1972; Edelsbrunner--Harer 2009):

Let `Δ` be a finite simplicial complex and `{u, v}` a valid edge (`IsContractibleEdge Δ u v`)
whose endpoint `v` has a combinatorial `n`-sphere link (`IsCombinatorialSphere (link Δ {v}) n`).
Then the contracted complex `edgeContract Δ u v` is intrinsically stellar equivalent to `Δ`
(`StellarEquivalentUpToRelabeling (edgeContract Δ u v) Δ`). -/
theorem stellarEquivalentUpToRelabeling_edgeContract {ι : Type*} [DecidableEq ι]
    {Δ : _root_.PreAbstractSimplicialComplex ι} {u v : ι} {n : ℕ}
    (hΔfin : Δ.faces.Finite) (hvalid : IsContractibleEdge Δ u v)
    (hv_sph : IsCombinatorialSphere (link Δ {v}) n) :
    StellarEquivalentUpToRelabeling (edgeContract Δ u v) Δ := by
  let f : ι ↪ ι ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
  have hΔ'fin : (Δ.map f).faces.Finite :=
    (finite_faces_map_iff_of_injOn f f.injective.injOn).mpr hΔfin
  have hvalid' : IsContractibleEdge (Δ.map f) (f u) (f v) := hvalid.map f f.injective
  have hv_sph' : IsCombinatorialSphere (link (Δ.map f) {f v}) n := by
    have hlk : link (Δ.map f) {f v} = (link Δ {v}).map f := by
      simpa only [Finset.image_singleton] using (map_link (K := Δ) (σ := {v}) f f.injective).symm
    rw [hlk]
    exact hv_sph.map f f.injective
  have hse := stellarEquivalent_edgeContract_infinite hΔ'fin hvalid' hv_sph'
  rw [← map_edgeContract Δ u v f f.injective] at hse
  exact StellarEquivalentUpToRelabeling.of_common_relabeling f f hse

private lemma link_edgeContract_of_ne {ι : Type*} [DecidableEq ι]
    (Δ : _root_.PreAbstractSimplicialComplex ι) {u v w : ι} (hwu : w ≠ u) (hwv : w ≠ v) :
    link (edgeContract Δ u v) {w} = edgeContract (link Δ {w}) u v := by
  refine SetLike.ext fun σ ↦ ?_
  constructor
  · intro hσ
    obtain ⟨hσc, hdw, hσwc⟩ := mem_link.mp hσ
    have hwσ : w ∉ σ := Finset.disjoint_singleton_right.mp hdw
    have hσne : σ.Nonempty := ((edgeContract Δ u v).isRelLowerSet_faces hσc).1
    obtain ⟨τ, hτΔ, hτeq⟩ := mem_edgeContract_iff.mp hσwc
    have hwimg : w ∈ τ.image (contractVertex u v) :=
      hτeq.symm ▸ mem_union_right _ (mem_singleton_self w)
    obtain ⟨y, hyτ, hyw⟩ := mem_image.mp hwimg
    have hwτ : w ∈ τ := by
      by_cases hyv : y = v
      · rw [hyv, contractVertex_self_right] at hyw; exact (hwu hyw.symm).elim
      · rw [contractVertex_of_ne hyv] at hyw; exact hyw ▸ hyτ
    let ρ := τ.erase w
    have hwρ : w ∉ ρ := Finset.notMem_erase w τ
    have hτins : τ = insert w ρ := (Finset.insert_erase hwτ).symm
    have himg_ins : insert w (ρ.image (contractVertex u v)) = insert w σ := by
      have h1 : τ.image (contractVertex u v) = insert w (ρ.image (contractVertex u v)) := by
        rw [hτins, Finset.image_insert, contractVertex_of_ne hwv]
      rw [← h1, hτeq, Finset.union_comm, Finset.singleton_union]
    have hw_not_img : w ∉ ρ.image (contractVertex u v) := by
      intro hm
      obtain ⟨z, hzρ, hzw⟩ := mem_image.mp hm
      by_cases hzv : z = v
      · rw [hzv, contractVertex_self_right] at hzw; exact hwu hzw.symm
      · rw [contractVertex_of_ne hzv] at hzw; exact hwρ (hzw ▸ hzρ)
    have hρimg : ρ.image (contractVertex u v) = σ := by
      have := congrArg (fun s ↦ s.erase w) himg_ins
      simpa [Finset.erase_insert hw_not_img, Finset.erase_insert hwσ] using this
    have hρne : ρ.Nonempty := Finset.Nonempty.of_image (hρimg.symm ▸ hσne)
    have hρΔ : ρ ∈ Δ := (Δ.isRelLowerSet_faces hτΔ).2 (Finset.erase_subset w τ) hρne
    have hρw : ρ ∪ {w} ∈ Δ := by rwa [Finset.union_comm, Finset.singleton_union, ← hτins]
    exact mem_edgeContract_iff.mpr
      ⟨ρ, mem_link.mpr ⟨hρΔ, Finset.disjoint_singleton_right.mpr hwρ, hρw⟩, hρimg⟩
  · intro hσ
    obtain ⟨ρ, hρlk, rfl⟩ := mem_edgeContract_iff.mp hσ
    obtain ⟨hρΔ, hdw, hρwΔ⟩ := mem_link.mp hρlk
    have hwρ : w ∉ ρ := Finset.disjoint_singleton_right.mp hdw
    have hw_not_img : w ∉ ρ.image (contractVertex u v) := by
      intro hm
      obtain ⟨z, hzρ, hzw⟩ := mem_image.mp hm
      by_cases hzv : z = v
      · rw [hzv, contractVertex_self_right] at hzw; exact hwu hzw.symm
      · rw [contractVertex_of_ne hzv] at hzw; exact hwρ (hzw ▸ hzρ)
    refine mem_link.mpr ⟨mem_edgeContract_iff.mpr ⟨ρ, hρΔ, rfl⟩,
      Finset.disjoint_singleton_right.mpr hw_not_img,
      mem_edgeContract_iff.mpr ⟨ρ ∪ {w}, hρwΔ, ?_⟩⟩
    rw [Finset.image_union, Finset.image_singleton, contractVertex_of_ne hwv]

private lemma stellarEquivalentUpToRelabeling_link_edgeContract_of_ne {ι : Type*} [DecidableEq ι]
    {Δ : _root_.PreAbstractSimplicialComplex ι} {u v w : ι} {n : ℕ}
    (hΔfin : Δ.faces.Finite) (hvalid : IsContractibleEdge Δ u v)
    (hv_sph : IsCombinatorialSphere (link Δ {v}) n) (hwu : w ≠ u) (hwv : w ≠ v) :
    StellarEquivalentUpToRelabeling (link (edgeContract Δ u v) {w}) (link Δ {w}) := by
  rw [link_edgeContract_of_ne Δ hwu hwv]
  by_cases hwv_edge : ({w, v} : Finset ι) ∈ Δ
  · by_cases hwu_edge : ({w, u} : Finset ι) ∈ Δ
    · have hw_lku : ({w} : Finset ι) ∈ link Δ {u} := by
        refine mem_link.mpr ⟨singleton_mem_of_mem hwu_edge (by simp),
          Finset.disjoint_singleton.mpr hwu, ?_⟩
        simpa [Finset.singleton_union] using hwu_edge
      have hw_lkv : ({w} : Finset ι) ∈ link Δ {v} := by
        refine mem_link.mpr ⟨singleton_mem_of_mem hwv_edge (by simp),
          Finset.disjoint_singleton.mpr hwv, ?_⟩
        simpa [Finset.singleton_union] using hwv_edge
      have hw_lkuv : ({w} : Finset ι) ∈ link Δ {u, v} := by
        rw [← hvalid.2.2]; exact ⟨hw_lku, hw_lkv⟩
      have hwu_lkv : ({w, u} : Finset ι) ∈ link Δ {v} := by
        refine mem_link.mpr ⟨hwu_edge,
          by rw [Finset.disjoint_singleton_right]; simp [hwv.symm, hvalid.1.symm], ?_⟩
        have h1 := (mem_link.mp hw_lkuv).2.2
        have hunion : ({w} : Finset ι) ∪ {u, v} = {w, u} ∪ {v} := by
          ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
        rwa [← hunion]
      cases n with
      | zero =>
        obtain ⟨a, b, hab, hlk_eq⟩ := isCombinatorialSphere_zero_iff.mp hv_sph
        rw [hlk_eq, mem_simplexBoundary] at hwu_lkv
        have hlt := Finset.card_lt_card hwu_lkv.2
        rw [Finset.card_pair hwu, Finset.card_pair hab] at hlt
        omega
      | succ k =>
        have huv_lkw : ({u, v} : Finset ι) ∈ link Δ {w} := by
          refine mem_link.mpr ⟨hvalid.2.1,
            by rw [Finset.disjoint_singleton_right]; simp [hwu, hwv], ?_⟩
          have h1 := (mem_link.mp hw_lkuv).2.2; rwa [Finset.union_comm]
        have hvalid_lk : IsContractibleEdge (link Δ {w}) u v := by
          refine ⟨hvalid.1, huv_lkw, le_antisymm ?_ (link_pair_le_inf _ u v)⟩
          intro ρ hρ
          obtain ⟨hρu, hρv⟩ := hρ
          obtain ⟨hρlk, hdu, hρulk⟩ := mem_link.mp hρu
          obtain ⟨-, hdv, hρvlk⟩ := mem_link.mp hρv
          obtain ⟨-, hdw, hρwΔ⟩ := mem_link.mp hρlk
          have huρ : u ∉ ρ := Finset.disjoint_singleton_right.mp hdu
          have hvρ : v ∉ ρ := Finset.disjoint_singleton_right.mp hdv
          have hρwu : (ρ ∪ {w}) ∪ {u} ∈ Δ := by
            have h1 := (mem_link.mp hρulk).2.2
            rwa [Finset.union_assoc, Finset.union_comm {u} {w}, ← Finset.union_assoc] at h1
          have hρwv : (ρ ∪ {w}) ∪ {v} ∈ Δ := by
            have h1 := (mem_link.mp hρvlk).2.2
            rwa [Finset.union_assoc, Finset.union_comm {v} {w}, ← Finset.union_assoc] at h1
          have hρw_inf : ρ ∪ {w} ∈ link Δ {u} ⊓ link Δ {v} :=
            ⟨mem_link.mpr ⟨hρwΔ, Finset.disjoint_singleton_right.mpr (by simp [huρ, hwu.symm]),
               hρwu⟩,
             mem_link.mpr ⟨hρwΔ, Finset.disjoint_singleton_right.mpr (by simp [hvρ, hwv.symm]),
               hρwv⟩⟩
          rw [hvalid.2.2] at hρw_inf
          have hρwuv := (mem_link.mp hρw_inf).2.2
          have hunion : (ρ ∪ {w}) ∪ {u, v} = (ρ ∪ {u, v}) ∪ {w} := by
            ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
          have hρuvΔ : ρ ∪ {u, v} ∈ Δ :=
            (Δ.isRelLowerSet_faces (hunion ▸ hρwuv)).2 subset_union_left
              ((Δ.isRelLowerSet_faces (mem_link.mp hρlk).1).1.mono subset_union_left)
          exact mem_link.mpr ⟨hρlk,
            by rw [Finset.disjoint_insert_right]; exact ⟨huρ, hdv⟩,
            mem_link.mpr ⟨hρuvΔ, Finset.disjoint_singleton_right.mpr
              (by simp [Finset.disjoint_singleton_right.mp hdw, hwu, hwv]), hunion ▸ hρwuv⟩⟩
        have hlk_comm : link (link Δ {w}) {v} = link (link Δ {v}) {w} := by
          rw [link_link_singleton_eq_pair Δ hwv.symm, link_link_singleton_eq_pair Δ hwv,
            Finset.pair_comm]
        have hsph_lk : IsCombinatorialSphere (link (link Δ {w}) {v}) k := by
          rw [hlk_comm]
          simpa using hv_sph.link_isCombinatorialSphere hw_lkv (by simp)
        exact stellarEquivalentUpToRelabeling_edgeContract
          (hΔfin.subset link_le) hvalid_lk hsph_lk
    · let e : ι ≃ ι := Equiv.swap u v
      have heq : edgeContract (link Δ {w}) u v = (link Δ {w}).map e := by
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_edgeContract_iff, mem_map_iff]
        refine exists_congr fun ρ ↦ and_congr_right fun hρlk ↦ ?_
        have huρ : u ∉ ρ := fun humem ↦ hwu_edge <|
          (Δ.isRelLowerSet_faces (mem_link.mp hρlk).2.2).2
            (insert_subset (mem_union_right _ (mem_singleton_self w))
              (singleton_subset_iff.mpr (mem_union_left _ humem)))
            (Finset.insert_nonempty w {u})
        have hcongr : ρ.image (contractVertex u v) = ρ.image e := by
          refine Finset.image_congr fun z hz ↦ ?_
          have hzu : z ≠ u := fun h ↦ huρ (h ▸ hz)
          by_cases hzv : z = v
          · subst hzv; simp [e]
          · simp [e, Equiv.swap_apply_of_ne_of_ne hzu hzv, contractVertex_of_ne hzv]
        rw [hcongr]
      rw [heq]
      let f : ι ↪ ι ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
      let g : ι ↪ ι ⊕ ℕ := e.toEmbedding.trans f
      refine StellarEquivalentUpToRelabeling.of_common_relabeling f g ?_
      have hmap : ((link Δ {w}).map e).map f = (link Δ {w}).map g := by
        rw [_root_.PreAbstractSimplicialComplex.map_map]; rfl
      rw [hmap]
  · have heq : edgeContract (link Δ {w}) u v = link Δ {w} := by
      refine SetLike.ext fun σ ↦ ?_
      rw [mem_edgeContract_iff]
      constructor
      · rintro ⟨ρ, hρlk, rfl⟩
        have hvρ : v ∉ ρ := fun hvmem ↦ hwv_edge <|
          (Δ.isRelLowerSet_faces (mem_link.mp hρlk).2.2).2
            (insert_subset (mem_union_right _ (mem_singleton_self w))
              (singleton_subset_iff.mpr (mem_union_left _ hvmem)))
            (Finset.insert_nonempty w {v})
        rwa [contractVertex_image_eq_of_notMem hvρ]
      · intro hσlk
        have hvσ : v ∉ σ := fun hvmem ↦ hwv_edge <|
          (Δ.isRelLowerSet_faces (mem_link.mp hσlk).2.2).2
            (insert_subset (mem_union_right _ (mem_singleton_self w))
              (singleton_subset_iff.mpr (mem_union_left _ hvmem)))
            (Finset.insert_nonempty w {v})
        exact ⟨σ, hσlk, contractVertex_image_eq_of_notMem hvσ⟩
    rw [heq]

/-- **Combinatorial Sphere-Link Preservation under Interior Valid Edge Contraction**
(Alexander 1930; Newman 1931; Rourke--Sanderson 1972):

Let `Δ` be a finite simplicial complex and `{u, v}` a valid edge (`IsContractibleEdge Δ u v`)
whose endpoints both have combinatorial `n`-sphere links. Then every surviving vertex `w` whose
link in `Δ` is a combinatorial `n`-sphere retains a combinatorial `n`-sphere link in
`edgeContract Δ u v`. -/
theorem isCombinatorialSphere_link_edgeContract {ι : Type*} [DecidableEq ι]
    {Δ : _root_.PreAbstractSimplicialComplex ι} {u v w : ι} {n : ℕ}
    (hΔfin : Δ.faces.Finite) (hvalid : IsContractibleEdge Δ u v)
    (hu_sph : IsCombinatorialSphere (link Δ {u}) n)
    (hv_sph : IsCombinatorialSphere (link Δ {v}) n)
    (hw_sph : IsCombinatorialSphere (link Δ {w}) n)
    (hw_mem : ({w} : Finset ι) ∈ edgeContract Δ u v) :
    IsCombinatorialSphere (link (edgeContract Δ u v) {w}) n := by
  have huv : u ≠ v := hvalid.1
  have hwv : w ≠ v := fun h ↦
    notMem_of_mem_edgeContract huv hw_mem (h ▸ mem_singleton_self w)
  by_cases hwu : w = u
  · subst hwu
    let B₁ := deletion (link Δ {w}) {v}
    let B₂ := deletion (link Δ {v}) {w}
    have hlink_eq : link (edgeContract Δ w v) {w} = B₁ ⊔ B₂ := by
      refine SetLike.ext fun σ ↦ ?_
      rw [_root_.PreAbstractSimplicialComplex.mem_sup]
      constructor
      · intro hσ
        obtain ⟨hσc, hdw, hσwc⟩ := mem_link.mp hσ
        have hwσ : w ∉ σ := Finset.disjoint_singleton_right.mp hdw
        have hvσ : v ∉ σ := notMem_of_mem_edgeContract huv hσc
        have hσne : σ.Nonempty := ((edgeContract Δ w v).isRelLowerSet_faces hσc).1
        obtain ⟨τ, hτΔ, hτeq⟩ := mem_edgeContract_iff.mp hσwc
        have hστ : σ ⊆ τ := fun x hx ↦ by
          obtain ⟨y, hyτ, hyx⟩ := mem_image.mp (hτeq.symm ▸ mem_union_left _ hx)
          by_cases hyv : y = v
          · rw [hyv, contractVertex_self_right] at hyx; exact (hwσ (hyx ▸ hx)).elim
          · rw [contractVertex_of_ne hyv] at hyx; exact hyx ▸ hyτ
        obtain ⟨y, hyτ, hyw⟩ := mem_image.mp (hτeq.symm ▸ mem_union_right _ (mem_singleton_self w))
        by_cases hyv : y = v
        · have hσvΔ : σ ∪ {v} ∈ Δ := (Δ.isRelLowerSet_faces hτΔ).2
            (union_subset hστ (singleton_subset_iff.mpr (hyv ▸ hyτ))) (hσne.mono subset_union_left)
          exact Or.inr (mem_deletion.mpr
            ⟨mem_link.mpr ⟨(Δ.isRelLowerSet_faces hσvΔ).2 subset_union_left hσne,
              Finset.disjoint_singleton_right.mpr hvσ, hσvΔ⟩,
              fun hsub ↦ hwσ (hsub (mem_singleton_self w))⟩)
        · have hwτ : w ∈ τ := by rw [contractVertex_of_ne hyv] at hyw; exact hyw ▸ hyτ
          have hσwΔ : σ ∪ {w} ∈ Δ := (Δ.isRelLowerSet_faces hτΔ).2
            (union_subset hστ (singleton_subset_iff.mpr hwτ)) (hσne.mono subset_union_left)
          exact Or.inl (mem_deletion.mpr
            ⟨mem_link.mpr ⟨(Δ.isRelLowerSet_faces hσwΔ).2 subset_union_left hσne,
              Finset.disjoint_singleton_right.mpr hwσ, hσwΔ⟩,
              fun hsub ↦ hvσ (hsub (mem_singleton_self v))⟩)
      · rintro (hσ₁ | hσ₂)
        · obtain ⟨hσlk, hnotv⟩ := mem_deletion.mp hσ₁
          obtain ⟨hσΔ, hdw, hσwΔ⟩ := mem_link.mp hσlk
          have hvσ : v ∉ σ := fun h ↦ hnotv (singleton_subset_iff.mpr h)
          exact mem_link.mpr ⟨mem_edgeContract_iff.mpr
            ⟨σ, hσΔ, contractVertex_image_eq_of_notMem hvσ⟩, hdw,
            mem_edgeContract_iff.mpr ⟨σ ∪ {w}, hσwΔ,
              contractVertex_image_eq_of_notMem (by simp [hvσ, huv.symm])⟩⟩
        · obtain ⟨hσlk, hnotw⟩ := mem_deletion.mp hσ₂
          obtain ⟨hσΔ, hdv, hσvΔ⟩ := mem_link.mp hσlk
          have hvσ : v ∉ σ := Finset.disjoint_singleton_right.mp hdv
          refine mem_link.mpr ⟨mem_edgeContract_iff.mpr
            ⟨σ, hσΔ, contractVertex_image_eq_of_notMem hvσ⟩,
            Finset.disjoint_singleton_right.mpr (fun h ↦ hnotw (singleton_subset_iff.mpr h)),
            mem_edgeContract_iff.mpr ⟨σ ∪ {v}, hσvΔ, ?_⟩⟩
          rw [Finset.image_union, contractVertex_image_eq_of_notMem hvσ,
            Finset.image_singleton, contractVertex_self_right]
    have hv_lkw : ({v} : Finset ι) ∈ link Δ {w} := by
      refine mem_link.mpr ⟨singleton_mem_of_mem hvalid.2.1 (by simp),
        Finset.disjoint_singleton.mpr huv.symm, ?_⟩
      simpa [Finset.singleton_union, Finset.pair_comm] using hvalid.2.1
    have hw_lkv : ({w} : Finset ι) ∈ link Δ {v} := by
      refine mem_link.mpr ⟨singleton_mem_of_mem hvalid.2.1 (by simp),
        Finset.disjoint_singleton.mpr huv, ?_⟩
      simpa [Finset.singleton_union] using hvalid.2.1
    obtain ⟨hB₁, hbdry₁⟩ := deletion_isCombinatorialBall_and_ballBoundary hu_sph hv_lkw
    obtain ⟨hB₂, hbdry₂⟩ := deletion_isCombinatorialBall_and_ballBoundary hv_sph hw_lkv
    have hbdry₁' : ballBoundary B₁ n = link Δ {w, v} := by
      rw [hbdry₁, link_link_singleton_eq_pair Δ huv.symm, Finset.pair_comm]
    have hbdry₂' : ballBoundary B₂ n = link Δ {w, v} :=
      hbdry₂.trans (link_link_singleton_eq_pair Δ huv)
    have hinf : B₁ ⊓ B₂ = link Δ {w, v} := by
      rw [← hvalid.2.2]
      refine SetLike.ext fun σ ↦ ?_
      rw [mem_inf, mem_inf, mem_deletion, mem_deletion]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨⟨h1, fun hs ↦ Finset.disjoint_singleton_right.mp (mem_link.mp h2).2.1
            (hs (mem_singleton_self v))⟩,
         ⟨h2, fun hs ↦ Finset.disjoint_singleton_right.mp (mem_link.mp h1).2.1
            (hs (mem_singleton_self w))⟩⟩⟩
    rw [hlink_eq]
    cases n with
    | zero =>
      obtain ⟨a, ha⟩ := isCombinatorialBall_zero_iff.mp hB₁
      obtain ⟨b, hb⟩ := isCombinatorialBall_zero_iff.mp hB₂
      have hab : a ≠ b := by
        intro h; subst h
        have ha_mem : ({a} : Finset ι) ∈ B₁ ⊓ B₂ := by
          dsimp only [B₁, B₂]; rw [ha, hb]
          exact ⟨mem_simplex.mpr ⟨singleton_nonempty a, Subset.rfl⟩,
            mem_simplex.mpr ⟨singleton_nonempty a, Subset.rfl⟩⟩
        rw [hinf, ← hbdry₁', ballBoundary_zero] at ha_mem
        exact ha_mem
      refine isCombinatorialSphere_zero_iff.mpr ⟨a, b, hab, ?_⟩
      dsimp only [B₁, B₂]; rw [ha, hb]
      refine SetLike.ext fun σ ↦ ?_
      rw [_root_.PreAbstractSimplicialComplex.mem_sup, mem_simplex, mem_simplex,
        mem_simplexBoundary]
      constructor
      · rintro (⟨hne, hsub⟩ | ⟨hne, hsub⟩)
        · exact ⟨hne, Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub.trans (by simp), fun heq ↦ hab (mem_singleton.mp (hsub (heq ▸ by simp))).symm⟩⟩
        · exact ⟨hne, Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub.trans (by simp), fun heq ↦ hab (mem_singleton.mp (hsub (heq ▸ by simp)))⟩⟩
      · rintro ⟨hne, hssub⟩
        have hcard : σ.card < 2 := by
          simpa [Finset.card_pair hab] using Finset.card_lt_card hssub
        have hpos : 0 < σ.card := Finset.card_pos.mpr hne
        have hcard1 : σ.card = 1 := by omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
        rcases mem_insert.mp (hssub.1 (mem_singleton_self x)) with rfl | hxb
        · exact Or.inl ⟨singleton_nonempty x, Subset.rfl⟩
        · exact Or.inr ⟨singleton_nonempty x, singleton_subset_iff.mpr hxb⟩
    | succ k =>
      rw [ballBoundary_of_ne_zero _ (Nat.succ_ne_zero k)] at hbdry₁' hbdry₂'
      exact IsCombinatorialSphere.of_sup_isCombinatorialBall (Nat.succ_pos k) hB₁ hB₂
        (hinf.trans hbdry₁'.symm) (hinf.trans hbdry₂'.symm)
  · exact (stellarEquivalentUpToRelabeling_link_edgeContract_of_ne hΔfin hvalid hv_sph hwu hwv)
      |>.isCombinatorialSphere_iff.mpr hw_sph

/-- **Combinatorial Manifold Preservation under Interior Valid Edge Contraction**:
if `Δ` is a finite combinatorial `(n + 1)`-manifold and `{u, v}` is a valid edge whose endpoints
both have combinatorial `n`-sphere links, then `edgeContract Δ u v` is a combinatorial
`(n + 1)`-manifold. -/
theorem isCombinatorialManifold_edgeContract {ι : Type*} [DecidableEq ι]
    {Δ : _root_.PreAbstractSimplicialComplex ι} {u v : ι} {n : ℕ}
    (hΔfin : Δ.faces.Finite) (hΔman : Δ.IsCombinatorialManifold (n + 1))
    (hvalid : IsContractibleEdge Δ u v)
    (hu_sph : IsCombinatorialSphere (link Δ {u}) n)
    (hv_sph : IsCombinatorialSphere (link Δ {v}) n) :
    (edgeContract Δ u v).IsCombinatorialManifold (n + 1) := by
  refine isCombinatorialManifold_succ_iff.mpr fun w hw ↦ ?_
  have hwv : w ≠ v := fun h ↦
    notMem_of_mem_edgeContract hvalid.1 hw (h ▸ mem_singleton_self w)
  by_cases hwu : w = u
  · subst hwu
    exact Or.inl (isCombinatorialSphere_link_edgeContract hΔfin hvalid hu_sph hv_sph hu_sph hw)
  · obtain ⟨τ, hτΔ, hτeq⟩ := mem_edgeContract_iff.mp hw
    obtain ⟨y, hyτ, hyw⟩ := mem_image.mp (hτeq.symm ▸ mem_singleton_self w)
    have hwτ : w ∈ τ := by
      by_cases hyv : y = v
      · rw [hyv, contractVertex_self_right] at hyw; exact (hwu hyw.symm).elim
      · rw [contractVertex_of_ne hyv] at hyw; exact hyw ▸ hyτ
    have hwΔ : ({w} : Finset ι) ∈ Δ := singleton_mem_of_mem hτΔ hwτ
    have hse := stellarEquivalentUpToRelabeling_link_edgeContract_of_ne hΔfin hvalid hv_sph hwu hwv
    rcases isCombinatorialManifold_succ_iff.mp hΔman hwΔ with hs | hb
    · exact Or.inl (hse.isCombinatorialSphere_iff.mpr hs)
    · exact Or.inr (hse.isCombinatorialBall_iff.mpr hb)

end PaperLib.PreAbstractSimplicialComplex

