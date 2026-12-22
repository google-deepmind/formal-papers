module

public import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Join
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link

/-!
# Boundary Cones, Zeeman Subface Commutation, and Internal Disjoint Joins

Foundational stellar-subdivision algebra for combinatorial balls and spheres on
`PreAbstractSimplicialComplex`: binary-supremum distributivity of stellar subdivision, the
boundary-cone combinatorial sphere theorem, Zeeman's subface stellar commutation identity,
reduction of stellar equivalence over an infinite vertex supply to edge-and-vertex stellar moves,
and internal unital joins (`disjJoin`) together with their stellar-subdivision decompositions.

## Main declarations

- `PreAbstractSimplicialComplex.stellarSubdivision_sup`,
  `PreAbstractSimplicialComplex.boundaryCone`,
  `PreAbstractSimplicialComplex.boundaryCone_stellarSubdivision`,
  `PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialSphere_boundaryCone`,
  `PreAbstractSimplicialComplex.boundaryCone_simplex_fin_three_witness`:
  distributivity of stellar subdivision over binary suprema and the boundary-cone combinatorial
  sphere theorem for combinatorial $k$-balls ($1 \le k$), with a concrete witness on `Fin 3`.
- `PreAbstractSimplicialComplex.stellarSubdivision_comm_erase`,
  `PreAbstractSimplicialComplex.IsEdgeOrVertexStellarMove`,
  `PreAbstractSimplicialComplex.stellarEquivalent_card_le_two`,
  `PreAbstractSimplicialComplex.IsCombinatorialBall.exists_simplex_stellarEquivalent`:
  Zeeman's subface stellar commutation identity, reduction of stellar equivalence over an infinite
  vertex type to moves on faces of cardinality at most $2$, and realization of combinatorial balls
  by standard simplices inside any infinite ambient vertex type.
- `PreAbstractSimplicialComplex.disjJoin`,
  `PreAbstractSimplicialComplex.stellarSubdivision_disjJoin_right`,
  `PreAbstractSimplicialComplex.stellarSubdivision_disjJoin_left`,
  `PreAbstractSimplicialComplex.closedStar_inf_deletion_eq_disjJoin`,
  `PreAbstractSimplicialComplex.stellarSubdivision_eq_deletion_sup_disjJoin`:
  internal unital join on `PreAbstractSimplicialComplex κ` and its interaction with stellar
  subdivision, closed stars, deletions, and simplex boundaries.
-/

@[expose] public section

open Finset

namespace PreAbstractSimplicialComplex

/-! ### 1. Lattice distributivity and the boundary-cone combinatorial sphere theorem -/

section BoundaryCone

/-- Stellar subdivision distributes over binary suprema of simplicial precomplexes. -/
@[simp]
theorem stellarSubdivision_sup {ι : Type*} [DecidableEq ι]
    (K L : PreAbstractSimplicialComplex ι) (σ : Finset ι) (v : ι) :
    stellarSubdivision (K ⊔ L) σ v = stellarSubdivision K σ v ⊔ stellarSubdivision L σ v := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_sup, mem_stellarSubdivision_iff]
  tauto

private lemma map_sup_precomplex {α β : Type*} [DecidableEq β]
    (K L : PreAbstractSimplicialComplex α) (f : α → β) :
    (K ⊔ L).map f = K.map f ⊔ L.map f := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_sup, mem_map_iff]
  exact ⟨fun ⟨σ, hσ, hEq⟩ ↦ hσ.elim (fun h ↦ Or.inl ⟨σ, h, hEq⟩) (fun h ↦ Or.inr ⟨σ, h, hEq⟩),
    fun h ↦ h.elim (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inl h, hEq⟩) (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inr h, hEq⟩)⟩

/-- The **boundary cone** of a precomplex `B` at dimension `k`, obtained on `Unit ⊕ ι` by gluing
`B` (tagged on the right) to the cone with apex `Sum.inl ()` over `B.pseudomanifoldBoundary k`. -/
def boundaryCone {ι : Type*} [DecidableEq ι] (B : PreAbstractSimplicialComplex ι) (k : ℕ) :
    PreAbstractSimplicialComplex (Unit ⊕ ι) :=
  B.map Sum.inr ⊔ join (point ()) (B.pseudomanifoldBoundary k)

/-- Definitional equation for `PreAbstractSimplicialComplex.boundaryCone`. -/
theorem boundaryCone_def {ι : Type*} [DecidableEq ι] (B : PreAbstractSimplicialComplex ι) (k : ℕ) :
    boundaryCone B k = B.map Sum.inr ⊔ join (point ()) (B.pseudomanifoldBoundary k) := by
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.boundaryCone`. -/
@[simp]
theorem mem_boundaryCone_iff {ι : Type*} [DecidableEq ι] {B : PreAbstractSimplicialComplex ι}
    {k : ℕ} {ω : Finset (Unit ⊕ ι)} :
    ω ∈ boundaryCone B k ↔
      ω ∈ B.map Sum.inr ∨ ω ∈ join (point ()) (B.pseudomanifoldBoundary k) := by
  rfl

/-- For a pure `k`-complex `X` (`1 ≤ k`), taking `boundaryCone` commutes with stellar subdivision
at any face `σ ∈ X` and fresh vertex `v`. -/
theorem boundaryCone_stellarSubdivision {ι : Type*} [DecidableEq ι]
    {X : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι} {k : ℕ}
    (hk : 1 ≤ k) (hpure : X.IsPure k) (hσ : σ ∈ X) (hv : ({v} : Finset ι) ∉ X) :
    boundaryCone (stellarSubdivision X σ v) k =
      stellarSubdivision (boundaryCone X k) (σ.image Sum.inr) (Sum.inr v) := by
  have hσne : σ.Nonempty := (X.isRelLowerSet_faces hσ).1
  have himg : σ.image (Sum.inr : ι → Unit ⊕ ι) = σ.map Function.Embedding.inr := by
    ext z
    simp
  rw [boundaryCone_def, boundaryCone_def, stellarSubdivision_sup,
    ← map_stellarSubdivision Sum.inr Sum.inr_injective, himg,
    stellarSubdivision_join_inr hσne v,
    ← PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision hk hpure hv]

private lemma map_boundaryCone {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (B : PreAbstractSimplicialComplex ι) (k : ℕ) {f : ι → κ} (hf : Function.Injective f) :
    (boundaryCone B k).map (Sum.map id f) = boundaryCone (B.map f) k := by
  rw [boundaryCone_def, boundaryCone_def, map_sup_precomplex, map_map,
    show Sum.map id f ∘ (Sum.inr : ι → Unit ⊕ ι) = Sum.inr ∘ f from rfl, ← map_map,
    map_join, map_point, id_eq,
    PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary B k hf]

private lemma singleton_inr_notMem_boundaryCone {ι : Type*} [DecidableEq ι]
    {X : PreAbstractSimplicialComplex ι} {k : ℕ} {v : ι} (hv : ({v} : Finset ι) ∉ X) :
    ({Sum.inr v} : Finset (Unit ⊕ ι)) ∉ boundaryCone X k := by
  intro hmem
  rcases mem_boundaryCone_iff.mp hmem with hmap | hjoin
  · obtain ⟨τ, hτX, hEq⟩ := mem_map_iff.mp hmap
    obtain ⟨x, hxτ, hxv⟩ := mem_image.mp (hEq.symm ▸ mem_singleton_self (Sum.inr v))
    exact hv (Sum.inr.inj hxv ▸ singleton_mem_of_mem hτX hxτ)
  · have h : ({Sum.inr v} : Finset (Unit ⊕ ι)) = (∅ : Finset Unit).disjSum {v} := by
      simp
    have hjoin' : (∅ : Finset Unit).disjSum {v} ∈ join (point ()) (X.pseudomanifoldBoundary k) :=
      h ▸ hjoin
    rw [disjSum_mem_join_iff] at hjoin'
    exact hjoin'.2.2.elim (singleton_nonempty v).ne_empty fun hv_bdry ↦
      hv (pseudomanifoldBoundary_le X k hv_bdry)

private lemma stellarEquivalent_boundaryCone {ι : Type*} [DecidableEq ι]
    {A B : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (h : StellarEquivalent A B) (hA : A.IsPure k) :
    StellarEquivalent (boundaryCone A k) (boundaryCone B k) := by
  refine (h.induction_on
    (P := fun X Y ↦ (X.IsPure k ↔ Y.IsPure k) ∧
      (X.IsPure k → StellarEquivalent (boundaryCone X k) (boundaryCone Y k)))
    (fun X Y hM ↦ ⟨hM.stellarEquivalent.isPure_iff, fun hXp ↦ ?_⟩)
    (fun _ ↦ ⟨Iff.rfl, fun _ ↦ .refl _⟩)
    (fun _ _ ih ↦ ⟨ih.1.symm, fun hYp ↦ (ih.2 (ih.1.mpr hYp)).symm⟩)
    (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, fun hXp ↦ (h1.2 hXp).trans (h2.2 (h1.1.mp hXp))⟩)).2 hA
  obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.mp hM
  rw [boundaryCone_stellarSubdivision hk hXp hσ hv]
  exact stellarEquivalent_stellarSubdivision
    (mem_boundaryCone_iff.mpr (Or.inl (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)))
    (singleton_inr_notMem_boundaryCone hv)

private lemma stellarEquivalentUpToRelabeling_boundaryCone {ι : Type*} [DecidableEq ι]
    {A B : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (h : StellarEquivalentUpToRelabeling A B) (hA : A.IsPure k) :
    StellarEquivalentUpToRelabeling (boundaryCone A k) (boundaryCone B k) := by
  let e : Unit ⊕ (ι ⊕ ℕ) ≃ (Unit ⊕ ι) ⊕ ℕ := (Equiv.sumAssoc Unit ι ℕ).symm
  refine (h.induction_on
    (P := fun X Y ↦ (X.IsPure k ↔ Y.IsPure k) ∧
      (X.IsPure k → StellarEquivalentUpToRelabeling (boundaryCone X k) (boundaryCone Y k)))
    (fun X Y f g he ↦ ⟨(isPure_map_iff f f.injective).symm.trans
      (he.isPure_iff.trans (isPure_map_iff g g.injective)), fun hXp ↦ ?_⟩)
    (fun _ ↦ ⟨Iff.rfl, fun _ ↦ .refl _⟩)
    (fun _ _ ih ↦ ⟨ih.1.symm, fun hYp ↦ (ih.2 (ih.1.mpr hYp)).symm⟩)
    (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, fun hXp ↦ (h1.2 hXp).trans (h2.2 (h1.1.mp hXp))⟩)).2 hA
  have hse := stellarEquivalent_boundaryCone hk he ((isPure_map_iff f f.injective).mpr hXp)
  rw [← map_boundaryCone X k f.injective, ← map_boundaryCone Y k g.injective] at hse
  have hse' := hse.map e e.injective
  rw [map_map, map_map] at hse'
  exact StellarEquivalentUpToRelabeling.of_common_relabeling
    ⟨e ∘ Sum.map id f, e.injective.comp (Function.injective_id.sumMap f.injective)⟩
    ⟨e ∘ Sum.map id g, e.injective.comp (Function.injective_id.sumMap g.injective)⟩
    hse'

private lemma boundaryCone_simplex_eq {ι : Type*} [DecidableEq ι] {V : Finset ι} {k : ℕ}
    (hk : 1 ≤ k) (hV : V.card = k + 1) :
    boundaryCone (simplex V) k = simplexBoundary (({()} : Finset Unit).disjSum V) := by
  have hVne : V.Nonempty := card_pos.mp (by omega)
  rw [boundaryCone_def, pseudomanifoldBoundary_simplex hk hV]
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_sup, mem_map_iff, mem_join_iff, mem_simplexBoundary, mem_simplexBoundary]
  constructor
  · rintro (⟨τ, hτ, rfl⟩ | ⟨hωne, -, hr⟩)
    · obtain ⟨hτne, hτV⟩ := mem_simplex.mp hτ
      refine ⟨hτne.image Sum.inr, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact mem_disjSum.mpr (Or.inr ⟨x, hτV hx, rfl⟩)
      · intro hEq
        have hmem : Sum.inl () ∈ τ.image (Sum.inr : ι → Unit ⊕ ι) :=
          hEq ▸ mem_disjSum.mpr (Or.inl ⟨(), mem_singleton_self (), rfl⟩)
        obtain ⟨_, -, hx⟩ := mem_image.mp hmem
        exact Sum.inr_ne_inl hx
    · have hl_sub : ω.toLeft ⊆ ({()} : Finset Unit) := fun u _ ↦ mem_singleton_self u
      have hr_ssub : ω.toRight ⊂ V :=
        hr.elim (fun hr0 ↦ hr0 ▸ empty_ssubset.mpr hVne) And.right
      rw [← ω.toLeft_disjSum_toRight]
      exact ⟨ω.toLeft_disjSum_toRight.symm ▸ hωne,
        disjSum_ssubset_disjSum_of_subset_of_ssubset hl_sub hr_ssub⟩
  · rintro ⟨hωne, hωss⟩
    have hr_sub : ω.toRight ⊆ V := fun x hx ↦ by
      rcases mem_disjSum.mp (hωss.subset (mem_toRight.mp hx)) with ⟨_, -, hu⟩ | ⟨y, hyV, hy⟩
      · exact absurd hu Sum.inl_ne_inr
      · exact Sum.inr.inj hy ▸ hyV
    by_cases hl0 : ω.toLeft = ∅
    · left
      have hrne : ω.toRight.Nonempty := by
        by_contra hnot
        rw [not_nonempty_iff_eq_empty] at hnot
        have hEq := ω.toLeft_disjSum_toRight
        rw [hl0, hnot, empty_disjSum, map_empty] at hEq
        exact hωne.ne_empty hEq.symm
      refine ⟨ω.toRight, mem_simplex.mpr ⟨hrne, hr_sub⟩, ?_⟩
      have hEq := ω.toLeft_disjSum_toRight
      rwa [hl0, empty_disjSum, map_eq_image] at hEq
    · right
      have hl_eq : ω.toLeft = {()} := by
        obtain ⟨u₀, hu₀⟩ := ne_empty_iff_nonempty.mp hl0
        ext u
        exact ⟨fun _ ↦ mem_singleton_self u, fun _ ↦ Subsingleton.elim u₀ u ▸ hu₀⟩
      have hr_ne_V : ω.toRight ≠ V := fun hEqV ↦ hωss.ne (by
        rw [← ω.toLeft_disjSum_toRight, hl_eq, hEqV])
      refine ⟨hωne, Or.inr (mem_point.mpr hl_eq), ?_⟩
      exact ω.toRight.eq_empty_or_nonempty.imp id fun hrne ↦
        ⟨hrne, Finset.ssubset_iff_subset_ne.mpr ⟨hr_sub, hr_ne_V⟩⟩

/-- **Boundary-Cone Combinatorial Sphere Theorem**: for `1 ≤ k`, coning off the pseudomanifold
boundary `B.pseudomanifoldBoundary k` of any combinatorial `k`-ball `B` produces a combinatorial
`k`-sphere. -/
theorem IsCombinatorialBall.isCombinatorialSphere_boundaryCone {ι : Type*} [DecidableEq ι]
    {B : PreAbstractSimplicialComplex ι} {k : ℕ} (hB : IsCombinatorialBall B k) (hk : 1 ≤ k) :
    IsCombinatorialSphere (boundaryCone B k) k := by
  obtain ⟨V, hV, he⟩ := isCombinatorialBall_iff.mp hB
  have hse := stellarEquivalentUpToRelabeling_boundaryCone hk he hB.isPure
  rw [boundaryCone_simplex_eq hk hV] at hse
  refine IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling hse ?_
  apply isCombinatorialSphere_simplexBoundary
  rw [card_disjSum, card_singleton, hV]
  omega

/-- Concrete `[Nontrivial]` witness on `Fin 3`: the boundary cone of the standard `2`-simplex
`simplex {0, 1, 2}` is a combinatorial `2`-sphere. -/
theorem boundaryCone_simplex_fin_three_witness :
    IsCombinatorialSphere (boundaryCone (simplex ({0, 1, 2} : Finset (Fin 3))) 2) 2 :=
  (isCombinatorialBall_simplex (by decide)).isCombinatorialSphere_boundaryCone (by decide)

end BoundaryCone

/-! ### 2. Zeeman subface commutation and edge-or-vertex move reduction -/

section ZeemanCommutation

/-- **Zeeman's subface stellar commutation identity**: for any face `τ ∈ K`, any vertex `x₀ ∈ τ`,
and distinct fresh vertices `z ≠ u`, starring `τ` at `z` and then `τ.erase x₀` at `u` yields the
exact same complex as starring `τ.erase x₀` at `u` and then the edge `{x₀, u}` at `z`. -/
theorem stellarSubdivision_comm_erase {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex κ} {τ : Finset κ} {x₀ z u : κ}
    (hτ : τ ∈ K) (hx₀ : x₀ ∈ τ)
    (hz : ({z} : Finset κ) ∉ K) (hu : ({u} : Finset κ) ∉ K) (hzu : z ≠ u) :
    stellarSubdivision (stellarSubdivision K τ z) (τ.erase x₀) u =
      stellarSubdivision (stellarSubdivision K (τ.erase x₀) u) {x₀, u} z := by
  have hzτ : z ∉ τ := notMem_of_singleton_notMem hz hτ
  have huτ : u ∉ τ := notMem_of_singleton_notMem hu hτ
  have hux₀ : u ≠ x₀ := fun e ↦ huτ (e ▸ hx₀)
  have hzτ' : z ∉ τ.erase x₀ := fun h ↦ hzτ (mem_of_mem_erase h)
  have hτ_eq : insert x₀ (τ.erase x₀) = τ := insert_erase hx₀
  have hτ'_sub_τ : τ.erase x₀ ⊆ τ := erase_subset x₀ τ
  have hsub_union_iff : ∀ γ : Finset κ, τ ⊆ γ ∪ τ.erase x₀ ↔ x₀ ∈ γ := fun γ ↦ by
    refine ⟨fun h ↦ (mem_union.mp (h hx₀)).resolve_right (notMem_erase x₀ τ), fun hxγ y hy ↦ ?_⟩
    by_cases hyx : y = x₀
    · exact mem_union_left _ (hyx ▸ hxγ)
    · exact mem_union_right _ (mem_erase.mpr ⟨hyx, hy⟩)
  have hpair_sub_ins : ∀ γ : Finset κ, ({x₀, u} : Finset κ) ⊆ insert u γ ↔ x₀ ∈ γ := fun γ ↦ by
    refine ⟨fun h ↦ (mem_insert.mp (h (mem_insert_self x₀ {u}))).resolve_left hux₀.symm,
      fun hxγ y hy ↦ ?_⟩
    exact (mem_insert.mp hy).elim (fun e ↦ e ▸ mem_insert_of_mem hxγ)
      (fun e ↦ mem_singleton.mp e ▸ mem_insert_self u γ)
  have hunion_pair_eq : ∀ γ : Finset κ, γ ∪ {x₀, u} = insert u (insert x₀ γ) := fun γ ↦ by
    ext y
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  refine SetLike.ext fun ω ↦ ?_
  by_cases hzω : z ∈ ω
  · by_cases huω : u ∈ ω
    · obtain ⟨β, rfl, hzβ, huβ⟩ : ∃ β : Finset κ,
          ω = insert z (insert u β) ∧ z ∉ β ∧ u ∉ β :=
        ⟨(ω.erase z).erase u,
          by rw [insert_erase (mem_erase.mpr ⟨hzu.symm, huω⟩), insert_erase hzω],
          fun h ↦ notMem_erase z ω (mem_of_mem_erase h), notMem_erase u (ω.erase z)⟩
      have hnu1 : u ∉ insert z β := fun h ↦ (mem_insert.mp h).elim hzu.symm huβ
      have hnz2 : z ∉ insert u β := fun h ↦ (mem_insert.mp h).elim hzu hzβ
      have hnu_ins : u ∉ insert x₀ β := fun h ↦ (mem_insert.mp h).elim hux₀ huβ
      have hunion_ins : insert u β ∪ {x₀, u} = insert u (insert x₀ β) := by
        ext y
        simp only [mem_union, mem_insert, mem_singleton]
        tauto
      have h1 : insert z (insert u β) ∈
            stellarSubdivision (stellarSubdivision K τ z) (τ.erase x₀) u ↔
          ¬ τ.erase x₀ ⊆ β ∧ x₀ ∉ β ∧ β ∪ τ ∈ K := by
        rw [insert_comm z u β, insert_mem_stellarSubdivision_iff hnu1,
          subset_insert_iff_of_notMem hzτ', insert_union,
          insert_mem_stellarSubdivision_iff (fun h ↦ (mem_union.mp h).elim hzβ hzτ'),
          hsub_union_iff, union_assoc, union_eq_right.mpr hτ'_sub_τ]
      have h2 : insert z (insert u β) ∈
            stellarSubdivision (stellarSubdivision K (τ.erase x₀) u) {x₀, u} z ↔
          ¬ τ.erase x₀ ⊆ β ∧ x₀ ∉ β ∧ β ∪ τ ∈ K := by
        rw [insert_mem_stellarSubdivision_iff hnz2, hpair_sub_ins, hunion_ins,
          insert_mem_stellarSubdivision_iff hnu_ins,
          subset_insert_iff_of_notMem (notMem_erase x₀ τ), insert_union, ← union_insert, hτ_eq]
        tauto
      rw [h1, h2]
    · obtain ⟨α, rfl, hzα, huα⟩ : ∃ α : Finset κ, ω = insert z α ∧ z ∉ α ∧ u ∉ α :=
        ⟨ω.erase z, (insert_erase hzω).symm, notMem_erase z ω, fun h ↦ huω (mem_of_mem_erase h)⟩
      have hnu_ins : u ∉ insert x₀ α := fun h ↦ (mem_insert.mp h).elim hux₀ huα
      have hnot_pair : ¬ ({x₀, u} : Finset κ) ⊆ α := fun h ↦
        huα (h (mem_insert_of_mem (mem_singleton_self u)))
      have h1 : insert z α ∈ stellarSubdivision (stellarSubdivision K τ z) (τ.erase x₀) u ↔
          ¬ τ.erase x₀ ⊆ α ∧ α ∪ τ ∈ K := by
        rw [mem_stellarSubdivision_iff_of_notMem huω, insert_mem_stellarSubdivision_iff hzα,
          subset_insert_iff_of_notMem hzτ']
        exact ⟨fun ⟨⟨_, hK⟩, hnot⟩ ↦ ⟨hnot, hK⟩,
          fun ⟨hnot, hK⟩ ↦ ⟨⟨fun h ↦ hnot (hτ'_sub_τ.trans h), hK⟩, hnot⟩⟩
      have h2 : insert z α ∈
            stellarSubdivision (stellarSubdivision K (τ.erase x₀) u) {x₀, u} z ↔
          ¬ τ.erase x₀ ⊆ α ∧ α ∪ τ ∈ K := by
        rw [insert_mem_stellarSubdivision_iff hzα, and_iff_right hnot_pair, hunion_pair_eq,
          insert_mem_stellarSubdivision_iff hnu_ins,
          subset_insert_iff_of_notMem (notMem_erase x₀ τ), insert_union, ← union_insert, hτ_eq]
      rw [h1, h2]
  · by_cases huω : u ∈ ω
    · obtain ⟨α, rfl, huα, hzα⟩ : ∃ α : Finset κ, ω = insert u α ∧ u ∉ α ∧ z ∉ α :=
        ⟨ω.erase u, (insert_erase huω).symm, notMem_erase u ω, fun h ↦ hzω (mem_of_mem_erase h)⟩
      have h1 : insert u α ∈ stellarSubdivision (stellarSubdivision K τ z) (τ.erase x₀) u ↔
          ¬ τ.erase x₀ ⊆ α ∧ α ∪ τ.erase x₀ ∈ K ∧ x₀ ∉ α := by
        rw [insert_mem_stellarSubdivision_iff huα,
          mem_stellarSubdivision_iff_of_notMem (fun h ↦ (mem_union.mp h).elim hzα hzτ'),
          hsub_union_iff]
      have h2 : insert u α ∈
            stellarSubdivision (stellarSubdivision K (τ.erase x₀) u) {x₀, u} z ↔
          ¬ τ.erase x₀ ⊆ α ∧ α ∪ τ.erase x₀ ∈ K ∧ x₀ ∉ α := by
        rw [mem_stellarSubdivision_iff_of_notMem hzω, insert_mem_stellarSubdivision_iff huα,
          hpair_sub_ins, and_assoc]
      rw [h1, h2]
    · rw [mem_stellarSubdivision_iff_of_notMem huω, mem_stellarSubdivision_iff_of_notMem hzω,
        mem_stellarSubdivision_iff_of_notMem hzω, mem_stellarSubdivision_iff_of_notMem huω]
      have hnot_pair : ¬ ({x₀, u} : Finset κ) ⊆ ω := fun h ↦
        huω (h (mem_insert_of_mem (mem_singleton_self u)))
      exact ⟨fun ⟨⟨hK, _⟩, hnot⟩ ↦ ⟨⟨hK, hnot⟩, hnot_pair⟩,
        fun ⟨⟨hK, hnot⟩, _⟩ ↦ ⟨⟨hK, fun h ↦ hnot (hτ'_sub_τ.trans h)⟩, hnot⟩⟩

/-- One **edge-or-vertex stellar move**: starring a face `σ ∈ K` of cardinality at most `2` at a
fresh vertex `v`. -/
def IsEdgeOrVertexStellarMove {κ : Type*} [DecidableEq κ]
    (K L : PreAbstractSimplicialComplex κ) : Prop :=
  ∃ σ : Finset κ, ∃ v : κ,
    σ ∈ K ∧ σ.card ≤ 2 ∧ ({v} : Finset κ) ∉ K ∧ L = stellarSubdivision K σ v

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsEdgeOrVertexStellarMove`. -/
theorem isEdgeOrVertexStellarMove_def {κ : Type*} [DecidableEq κ]
    (K L : PreAbstractSimplicialComplex κ) :
    IsEdgeOrVertexStellarMove K L ↔
      ∃ σ : Finset κ, ∃ v : κ,
        σ ∈ K ∧ σ.card ≤ 2 ∧ ({v} : Finset κ) ∉ K ∧ L = stellarSubdivision K σ v := by
  rfl

/-- Witness equivalence for `PreAbstractSimplicialComplex.IsEdgeOrVertexStellarMove`. -/
@[simp]
theorem isEdgeOrVertexStellarMove_iff {κ : Type*} [DecidableEq κ]
    {K L : PreAbstractSimplicialComplex κ} :
    IsEdgeOrVertexStellarMove K L ↔
      ∃ σ : Finset κ, ∃ v : κ,
        σ ∈ K ∧ σ.card ≤ 2 ∧ ({v} : Finset κ) ∉ K ∧ L = stellarSubdivision K σ v := by
  rfl

/-- Over an infinite ambient vertex type `κ`, any finite-face precomplex `K` and finite exclusion
set `avoid` admit a fresh vertex `u ∉ avoid` with `{u} ∉ K`. -/
theorem exists_fresh_vertex {κ : Type*} [Infinite κ]
    {K : PreAbstractSimplicialComplex κ} (hfin : K.faces.Finite) (avoid : Finset κ) :
    ∃ u : κ, u ∉ avoid ∧ ({u} : Finset κ) ∉ K := by
  classical
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (avoid ∪ hfin.toFinset.biUnion id)
  refine ⟨u, fun h ↦ hu (mem_union_left _ h), fun h ↦ hu (mem_union_right _ ?_)⟩
  exact mem_biUnion.mpr ⟨{u}, hfin.mem_toFinset.mpr h, mem_singleton_self u⟩

private lemma eqvGen_edgeOrVertex_stellarSubdivision {κ : Type*} [DecidableEq κ] [Infinite κ] :
    ∀ (n : ℕ) {K : PreAbstractSimplicialComplex κ} {σ : Finset κ} {z : κ},
      K.faces.Finite → σ ∈ K → σ.card = n → ({z} : Finset κ) ∉ K →
        Relation.EqvGen IsEdgeOrVertexStellarMove K (stellarSubdivision K σ z) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K σ z hfin hσ hcard hz
    by_cases hle : n ≤ 2
    · exact Relation.EqvGen.rel _ _ ⟨σ, z, hσ, hcard ▸ hle, hz, rfl⟩
    · obtain ⟨x₀, hx₀⟩ := (K.isRelLowerSet_faces hσ).1
      have hσ'c : (σ.erase x₀).card = n - 1 := by
        rw [card_erase_of_mem hx₀, hcard]
      have hσ'ne : (σ.erase x₀).Nonempty := card_pos.mp (by omega)
      have hσ'K : σ.erase x₀ ∈ K := (K.isRelLowerSet_faces hσ).2 (erase_subset x₀ σ) hσ'ne
      obtain ⟨u, huz, huK⟩ := exists_fresh_vertex hfin {z}
      have hzu : z ≠ u := fun e ↦ huz (mem_singleton.mpr e.symm)
      have h1 := ih (n - 1) (by omega) hfin hσ'K hσ'c huK
      have hu_x₀ : u ≠ x₀ := fun e ↦ notMem_of_singleton_notMem huK hσ (e ▸ hx₀)
      have hpair_mem : ({x₀, u} : Finset κ) ∈ stellarSubdivision K (σ.erase x₀) u := by
        rw [pair_comm, insert_mem_stellarSubdivision_iff (by simpa [eq_comm] using hu_x₀)]
        refine ⟨fun hsub ↦ ?_, ?_⟩
        · have hc := card_le_card hsub
          rw [card_singleton, hσ'c] at hc
          omega
        · rw [singleton_union, insert_erase hx₀]
          exact hσ
      have hz_not_Ku : ({z} : Finset κ) ∉ stellarSubdivision K (σ.erase x₀) u := by
        rw [mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hzu)]
        exact fun h ↦ hz h.1
      have h2 : Relation.EqvGen IsEdgeOrVertexStellarMove
          (stellarSubdivision K (σ.erase x₀) u)
          (stellarSubdivision (stellarSubdivision K (σ.erase x₀) u) {x₀, u} z) :=
        Relation.EqvGen.rel _ _ ⟨{x₀, u}, z, hpair_mem, card_insert_le x₀ {u}, hz_not_Ku, rfl⟩
      have hcomm := stellarSubdivision_comm_erase hσ hx₀ hz huK hzu
      have hσ'_Kz : σ.erase x₀ ∈ stellarSubdivision K σ z := by
        rw [mem_stellarSubdivision_iff_of_notMem
          (fun h ↦ notMem_of_singleton_notMem hz hσ (mem_of_mem_erase h))]
        exact ⟨hσ'K, fun hsub ↦ absurd (card_le_card hsub) (by omega)⟩
      have hu_not_Kz : ({u} : Finset κ) ∉ stellarSubdivision K σ z := by
        rw [mem_stellarSubdivision_iff_of_notMem (by simpa using hzu)]
        exact fun h ↦ huK h.1
      have h3 := ih (n - 1) (by omega) (finite_faces_stellarSubdivision hfin) hσ'_Kz hσ'c hu_not_Kz
      exact Relation.EqvGen.trans _ _ _ h1
        (Relation.EqvGen.trans _ _ _ h2 (hcomm ▸ Relation.EqvGen.symm _ _ h3))

/-- **Edge-move reduction of stellar equivalence**: over an infinite ambient vertex type `κ`, two
finite-face precomplexes are stellar equivalent if and only if they are connected by stellar moves
on faces of cardinality at most `2` (edges and vertices). -/
theorem stellarEquivalent_card_le_two {κ : Type*} [DecidableEq κ] [Infinite κ]
    {K₁ K₂ : PreAbstractSimplicialComplex κ} (hfin : K₁.faces.Finite) :
    StellarEquivalent K₁ K₂ ↔ Relation.EqvGen IsEdgeOrVertexStellarMove K₁ K₂ := by
  constructor
  · intro h
    refine (h.induction_on
      (P := fun A B ↦ (A.faces.Finite ↔ B.faces.Finite) ∧
        (A.faces.Finite → Relation.EqvGen IsEdgeOrVertexStellarMove A B))
      (fun A B hM ↦ ⟨hM.finite_faces_iff, fun hAf ↦ ?_⟩)
      (fun _ ↦ ⟨Iff.rfl, fun _ ↦ Relation.EqvGen.refl _⟩)
      (fun _ _ ih ↦ ⟨ih.1.symm, fun hBf ↦ Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr hBf))⟩)
      (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1,
        fun hAf ↦ Relation.EqvGen.trans _ _ _ (h1.2 hAf) (h2.2 (h1.1.mp hAf))⟩)).2 hfin
    obtain ⟨σ, z, hσ, hz, rfl⟩ := isStellarMove_iff.mp hM
    exact eqvGen_edgeOrVertex_stellarSubdivision σ.card hAf hσ rfl hz
  · clear hfin
    intro h
    induction h with
    | rel _ _ hM =>
      obtain ⟨σ, v, hσ, -, hv, rfl⟩ := isEdgeOrVertexStellarMove_iff.mp hM
      exact stellarEquivalent_stellarSubdivision hσ hv
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end ZeemanCommutation

/-! ### 3. Internal disjoint joins (`disjJoin`) and stellar-subdivision decompositions -/

section DisjJoinAlgebra

/-- Internal join of two precomplexes inside the same ambient vertex type `κ`: its faces are the
faces of `X`, the faces of `Y`, and all pairwise unions `α ∪ β` for `α ∈ X` and `β ∈ Y`. Notice
that `⊥` acts as the two-sided identity (`disjJoin ⊥ Y = Y`, `disjJoin X ⊥ = X`). -/
def disjJoin {κ : Type*} [DecidableEq κ]
    (X Y : PreAbstractSimplicialComplex κ) : PreAbstractSimplicialComplex κ where
  faces := X.faces ∪ Y.faces ∪ {σ : Finset κ | ∃ α ∈ X, ∃ β ∈ Y, α ∪ β = σ}
  isRelLowerSet_faces := by
    rintro σ ((hX | hY) | ⟨α, hα, β, hβ, rfl⟩)
    · exact ⟨(X.isRelLowerSet_faces hX).1,
        fun {_} hτσ hτ ↦ Or.inl (Or.inl ((X.isRelLowerSet_faces hX).2 hτσ hτ))⟩
    · exact ⟨(Y.isRelLowerSet_faces hY).1,
        fun {_} hτσ hτ ↦ Or.inl (Or.inr ((Y.isRelLowerSet_faces hY).2 hτσ hτ))⟩
    · refine ⟨(X.isRelLowerSet_faces hα).1.mono subset_union_left, fun {τ} hτσ hτ ↦ ?_⟩
      have hunion : (τ ∩ α) ∪ (τ ∩ β) = τ := by
        rw [← inter_union_distrib_left, inter_eq_left.mpr hτσ]
      rcases (τ ∩ α).eq_empty_or_nonempty with hα0 | hαne
      · rw [hα0, empty_union] at hunion
        exact Or.inl (Or.inr ((Y.isRelLowerSet_faces hβ).2 (hunion ▸ inter_subset_right) hτ))
      · rcases (τ ∩ β).eq_empty_or_nonempty with hβ0 | hβne
        · rw [hβ0, union_empty] at hunion
          exact Or.inl (Or.inl ((X.isRelLowerSet_faces hα).2 (hunion ▸ inter_subset_right) hτ))
        · exact Or.inr ⟨τ ∩ α, (X.isRelLowerSet_faces hα).2 inter_subset_right hαne,
            τ ∩ β, (Y.isRelLowerSet_faces hβ).2 inter_subset_right hβne, hunion⟩

/-- Definitional face set of `PreAbstractSimplicialComplex.disjJoin`. -/
theorem disjJoin_def {κ : Type*} [DecidableEq κ] (X Y : PreAbstractSimplicialComplex κ) :
    (disjJoin X Y).faces = X.faces ∪ Y.faces ∪ {σ : Finset κ | ∃ α ∈ X, ∃ β ∈ Y, α ∪ β = σ} := by
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.disjJoin`. -/
@[simp]
theorem mem_disjJoin_iff {κ : Type*} [DecidableEq κ] {X Y : PreAbstractSimplicialComplex κ}
    {σ : Finset κ} :
    σ ∈ disjJoin X Y ↔ σ ∈ X ∨ σ ∈ Y ∨ ∃ α ∈ X, ∃ β ∈ Y, α ∪ β = σ := by
  change (σ ∈ X ∨ σ ∈ Y) ∨ (∃ α ∈ X, ∃ β ∈ Y, α ∪ β = σ) ↔ _
  tauto

private lemma mem_disjJoin_iff_exists_union {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} {σ : Finset κ} :
    σ ∈ disjJoin X Y ↔
      σ.Nonempty ∧ ∃ α β : Finset κ, (α = ∅ ∨ α ∈ X) ∧ (β = ∅ ∨ β ∈ Y) ∧ α ∪ β = σ := by
  rw [mem_disjJoin_iff]
  constructor
  · rintro (hX | hY | ⟨α, hα, β, hβ, rfl⟩)
    · exact ⟨(X.isRelLowerSet_faces hX).1, σ, ∅, Or.inr hX, Or.inl rfl, union_empty σ⟩
    · exact ⟨(Y.isRelLowerSet_faces hY).1, ∅, σ, Or.inl rfl, Or.inr hY, empty_union σ⟩
    · exact ⟨(X.isRelLowerSet_faces hα).1.mono subset_union_left,
        α, β, Or.inr hα, Or.inr hβ, rfl⟩
  · rintro ⟨hne, α, β, rfl | hα, rfl | hβ, rfl⟩
    · exact absurd rfl hne.ne_empty
    · rw [empty_union]
      exact Or.inr (Or.inl hβ)
    · rw [union_empty]
      exact Or.inl hα
    · exact Or.inr (Or.inr ⟨α, hα, β, hβ, rfl⟩)

/-- The bottom precomplex is a left identity for `disjJoin`. -/
@[simp]
theorem disjJoin_bot_left {κ : Type*} [DecidableEq κ] (Y : PreAbstractSimplicialComplex κ) :
    disjJoin ⊥ Y = Y := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_disjJoin_iff]
  exact ⟨fun h ↦ h.elim False.elim (fun h' ↦ h'.elim id fun ⟨_, h0, _⟩ ↦ h0.elim),
    fun h ↦ Or.inr (Or.inl h)⟩

/-- The bottom precomplex is a right identity for `disjJoin`. -/
@[simp]
theorem disjJoin_bot_right {κ : Type*} [DecidableEq κ] (X : PreAbstractSimplicialComplex κ) :
    disjJoin X ⊥ = X := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_disjJoin_iff]
  exact ⟨fun h ↦ h.elim id (fun h' ↦ h'.elim False.elim fun ⟨_, _, _, h0, _⟩ ↦ h0.elim),
    fun h ↦ Or.inl h⟩

/-- Commutativity of `PreAbstractSimplicialComplex.disjJoin`. -/
theorem disjJoin_comm {κ : Type*} [DecidableEq κ] (X Y : PreAbstractSimplicialComplex κ) :
    disjJoin X Y = disjJoin Y X := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_disjJoin_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hX | hY | ⟨α, hα, β, hβ, rfl⟩
    · exact Or.inr (Or.inl hX)
    · exact Or.inl hY
    · exact Or.inr (Or.inr ⟨β, hβ, α, hα, union_comm β α⟩)
  · rcases h with hY | hX | ⟨β, hβ, α, hα, rfl⟩
    · exact Or.inr (Or.inl hY)
    · exact Or.inl hX
    · exact Or.inr (Or.inr ⟨α, hα, β, hβ, union_comm α β⟩)

/-- Associativity of `PreAbstractSimplicialComplex.disjJoin`. -/
theorem disjJoin_assoc {κ : Type*} [DecidableEq κ]
    (X Y Z : PreAbstractSimplicialComplex κ) :
    disjJoin (disjJoin X Y) Z = disjJoin X (disjJoin Y Z) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_disjJoin_iff_exists_union, mem_disjJoin_iff_exists_union]
  refine and_congr_right fun _ ↦ ⟨fun ⟨μ, γ, hμ, hγ, hEq⟩ ↦ ?_, fun ⟨α, ν, hα, hν, hEq⟩ ↦ ?_⟩
  · rcases hμ with rfl | hμXY
    · rw [empty_union] at hEq
      refine ⟨∅, γ, Or.inl rfl, ?_, by rw [empty_union, hEq]⟩
      exact hγ.imp id (fun hZ ↦ mem_disjJoin_iff.mpr (Or.inr (Or.inl hZ)))
    · obtain ⟨-, α, β, hα, hβ, rfl⟩ := mem_disjJoin_iff_exists_union.mp hμXY
      refine ⟨α, β ∪ γ, hα, ?_, by rwa [← union_assoc]⟩
      exact (β ∪ γ).eq_empty_or_nonempty.imp id fun hne ↦
        mem_disjJoin_iff_exists_union.mpr ⟨hne, β, γ, hβ, hγ, rfl⟩
  · rcases hν with rfl | hνYZ
    · rw [union_empty] at hEq
      refine ⟨α, ∅, ?_, Or.inl rfl, by rw [union_empty, hEq]⟩
      exact hα.imp id (fun hX ↦ mem_disjJoin_iff.mpr (Or.inl hX))
    · obtain ⟨-, β, γ, hβ, hγ, rfl⟩ := mem_disjJoin_iff_exists_union.mp hνYZ
      refine ⟨α ∪ β, γ, ?_, hγ, by rwa [union_assoc]⟩
      exact (α ∪ β).eq_empty_or_nonempty.imp id fun hne ↦
        mem_disjJoin_iff_exists_union.mpr ⟨hne, α, β, hα, hβ, rfl⟩

/-- Right distributivity of `disjJoin` over binary suprema `⊔`. -/
theorem disjJoin_sup_right {κ : Type*} [DecidableEq κ]
    (X A B : PreAbstractSimplicialComplex κ) :
    disjJoin X (A ⊔ B) = disjJoin X A ⊔ disjJoin X B := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_sup, mem_disjJoin_iff]
  constructor
  · rintro (hX | (hA | hB) | ⟨α, hα, β, hA | hB, rfl⟩)
    · exact Or.inl (Or.inl hX)
    · exact Or.inl (Or.inr (Or.inl hA))
    · exact Or.inr (Or.inr (Or.inl hB))
    · exact Or.inl (Or.inr (Or.inr ⟨α, hα, β, hA, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨α, hα, β, hB, rfl⟩))
  · rintro ((hX | hA | ⟨α, hα, β, hA, rfl⟩) | (hX | hB | ⟨α, hα, β, hB, rfl⟩))
    · exact Or.inl hX
    · exact Or.inr (Or.inl (Or.inl hA))
    · exact Or.inr (Or.inr ⟨α, hα, β, Or.inl hA, rfl⟩)
    · exact Or.inl hX
    · exact Or.inr (Or.inl (Or.inr hB))
    · exact Or.inr (Or.inr ⟨α, hα, β, Or.inr hB, rfl⟩)

/-- Left distributivity of `disjJoin` over binary suprema `⊔`. -/
theorem disjJoin_sup_left {κ : Type*} [DecidableEq κ]
    (A B Y : PreAbstractSimplicialComplex κ) :
    disjJoin (A ⊔ B) Y = disjJoin A Y ⊔ disjJoin B Y := by
  rw [disjJoin_comm, disjJoin_sup_right, disjJoin_comm Y A, disjJoin_comm Y B]

/-- Every left factor embeds as a subcomplex of `disjJoin X Y`. -/
theorem left_le_disjJoin {κ : Type*} [DecidableEq κ] (X Y : PreAbstractSimplicialComplex κ) :
    X ≤ disjJoin X Y :=
  fun _ h ↦ mem_disjJoin_iff.mpr (Or.inl h)

/-- Every right factor embeds as a subcomplex of `disjJoin X Y`. -/
theorem right_le_disjJoin {κ : Type*} [DecidableEq κ]
    (X Y : PreAbstractSimplicialComplex κ) : Y ≤ disjJoin X Y :=
  fun _ h ↦ mem_disjJoin_iff.mpr (Or.inr (Or.inl h))

/-- Monotonicity of `disjJoin` in both arguments. -/
theorem disjJoin_mono {κ : Type*} [DecidableEq κ]
    {X₁ X₂ Y₁ Y₂ : PreAbstractSimplicialComplex κ} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    disjJoin X₁ Y₁ ≤ disjJoin X₂ Y₂ := by
  intro σ hσ
  rcases mem_disjJoin_iff.mp hσ with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
  · exact mem_disjJoin_iff.mpr (Or.inl (hX h1))
  · exact mem_disjJoin_iff.mpr (Or.inr (Or.inl (hY h2)))
  · exact mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨α, hX hα, β, hY hβ, rfl⟩))

/-- `disjJoin` preserves finiteness of face sets. -/
theorem finite_faces_disjJoin {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} (hX : X.faces.Finite) (hY : Y.faces.Finite) :
    (disjJoin X Y).faces.Finite := by
  rw [disjJoin_def]
  refine (hX.union hY).union ?_
  exact ((hX.prod hY).image fun p : Finset κ × Finset κ ↦ p.1 ∪ p.2).subset
    fun _ ⟨α, hα, β, hβ, hEq⟩ ↦ ⟨(α, β), ⟨hα, hβ⟩, hEq⟩

/-- A singleton `{v}` belongs to `disjJoin X Y` iff it belongs to `X` or `Y`. -/
theorem singleton_mem_disjJoin_iff {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} {v : κ} :
    ({v} : Finset κ) ∈ disjJoin X Y ↔ ({v} : Finset κ) ∈ X ∨ ({v} : Finset κ) ∈ Y := by
  rw [mem_disjJoin_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim Or.inl (fun hY ↦ Or.inr (Or.inl hY))⟩
  rcases h with hX | hY | ⟨α, hα, β, -, hEq⟩
  · exact Or.inl hX
  · exact Or.inr hY
  · have hα_eq : α = {v} := (X.isRelLowerSet_faces hα).1.subset_singleton_iff.mp
      (hEq ▸ subset_union_left)
    exact Or.inl (hα_eq ▸ hα)

/-- The internal join of two simplices is the simplex on the union of their vertex sets. -/
@[simp]
theorem disjJoin_simplex {κ : Type*} [DecidableEq κ] (U V : Finset κ) :
    disjJoin (simplex U) (simplex V) = simplex (U ∪ V) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_disjJoin_iff_exists_union, mem_simplex]
  refine and_congr_right fun _ ↦ ⟨fun ⟨α, β, hα, hβ, hEq⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · rw [← hEq]
    exact union_subset
      (hα.elim (fun h0 ↦ h0 ▸ empty_subset _)
        (fun hU ↦ (mem_simplex.mp hU).2.trans subset_union_left))
      (hβ.elim (fun h0 ↦ h0 ▸ empty_subset _)
        (fun hV ↦ (mem_simplex.mp hV).2.trans subset_union_right))
  · refine ⟨σ ∩ U, σ ∩ V, ?_, ?_, by rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]⟩
    · exact (σ ∩ U).eq_empty_or_nonempty.imp id fun h ↦ mem_simplex.mpr ⟨h, inter_subset_right⟩
    · exact (σ ∩ V).eq_empty_or_nonempty.imp id fun h ↦ mem_simplex.mpr ⟨h, inter_subset_right⟩

/-- Coning a simplex `simplex V` at `point w` via `disjJoin` yields `simplex (insert w V)`. -/
theorem disjJoin_point_simplex {κ : Type*} [DecidableEq κ] (w : κ) (V : Finset κ) :
    disjJoin (point w) (simplex V) = simplex (insert w V) := by
  rw [← simplex_singleton, disjJoin_simplex, singleton_union]

/-- Joining two singleton complexes `point u` and `point v` yields `simplex {u, v}`. -/
theorem disjJoin_point_point {κ : Type*} [DecidableEq κ] (u v : κ) :
    disjJoin (point u) (point v) = simplex {u, v} := by
  rw [← simplex_singleton v, disjJoin_point_simplex]

/-- Vertex mapping distributes over `disjJoin`. -/
theorem map_disjJoin {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X Y : PreAbstractSimplicialComplex α) (f : α → β) :
    (disjJoin X Y).map f = disjJoin (X.map f) (Y.map f) := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_map_iff, mem_disjJoin_iff]
  constructor
  · rintro ⟨σ, hX | hY | ⟨α, hα, β, hβ, rfl⟩, rfl⟩
    · exact Or.inl ⟨σ, hX, rfl⟩
    · exact Or.inr (Or.inl ⟨σ, hY, rfl⟩)
    · exact Or.inr (Or.inr
        ⟨α.image f, ⟨α, hα, rfl⟩, β.image f, ⟨β, hβ, rfl⟩, (image_union α β).symm⟩)
  · rintro (⟨σ, hX, rfl⟩ | ⟨σ, hY, rfl⟩ | ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩)
    · exact ⟨σ, Or.inl hX, rfl⟩
    · exact ⟨σ, Or.inr (Or.inl hY), rfl⟩
    · exact ⟨α ∪ β, Or.inr (Or.inr ⟨α, hα, β, hβ, rfl⟩), image_union α β⟩

/-- Two precomplexes have trivial lattice infimum iff they share no active singleton vertices. -/
theorem inf_eq_bot_iff_forall_singleton {κ : Type*}
    {X Y : PreAbstractSimplicialComplex κ} :
    X ⊓ Y = ⊥ ↔ ∀ x : κ, ({x} : Finset κ) ∈ X → ({x} : Finset κ) ∉ Y := by
  rw [eq_bot_iff]
  refine ⟨fun h x hxX hxY ↦ h (mem_inf.mpr ⟨hxX, hxY⟩), fun h σ hσ ↦ ?_⟩
  obtain ⟨hσX, hσY⟩ := mem_inf.mp hσ
  obtain ⟨x, hx⟩ := (X.isRelLowerSet_faces hσX).1
  exact (h x (singleton_mem_of_mem hσX hx) (singleton_mem_of_mem hσY hx)).elim

/-- `point v` is vertex-disjoint from `Y` iff `{v} ∉ Y`. -/
@[simp]
theorem point_inf_eq_bot_iff {κ : Type*} {v : κ} {Y : PreAbstractSimplicialComplex κ} :
    point v ⊓ Y = ⊥ ↔ ({v} : Finset κ) ∉ Y := by
  rw [inf_eq_bot_iff_forall_singleton]
  exact ⟨fun h ↦ h v (mem_point.mpr rfl), fun hv x hx ↦ singleton_inj.mp (mem_point.mp hx) ▸ hv⟩

private lemma disjoint_of_inf_eq_bot {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (hdis : X ⊓ Y = ⊥) {α β : Finset κ} (hα : α ∈ X) (hβ : β ∈ Y) : Disjoint α β :=
  disjoint_left.mpr fun x hxα hxβ ↦
    inf_eq_bot_iff_forall_singleton.mp hdis x
      (singleton_mem_of_mem hα hxα) (singleton_mem_of_mem hβ hxβ)

/-- `disjJoin X₁ X₂` is vertex-disjoint from `Y` iff both `X₁` and `X₂` are. -/
@[simp]
theorem disjJoin_inf_eq_bot_iff {κ : Type*} [DecidableEq κ]
    {X₁ X₂ Y : PreAbstractSimplicialComplex κ} :
    disjJoin X₁ X₂ ⊓ Y = ⊥ ↔ X₁ ⊓ Y = ⊥ ∧ X₂ ⊓ Y = ⊥ := by
  simp only [inf_eq_bot_iff_forall_singleton, singleton_mem_disjJoin_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h1, h2⟩ x hx ↦ hx.elim (h1 x) (h2 x)⟩

/-- If `τ` is nonempty, avoids all vertices of `X`, and is not a face of `Y`, then
`τ ∉ disjJoin X Y`. -/
theorem notMem_disjJoin_of_inf_eq_bot {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} {τ : Finset κ}
    (hτne : τ.Nonempty) (hτX : simplex τ ⊓ X = ⊥) (hnotY : τ ∉ Y) :
    τ ∉ disjJoin X Y := by
  intro hmem
  rcases mem_disjJoin_iff.mp hmem with hX | hY | ⟨α, hα, β, -, hEq⟩
  · obtain ⟨x, hx⟩ := hτne
    exact inf_eq_bot_iff_forall_singleton.mp hτX x
      (singleton_mem_simplex.mpr hx) (singleton_mem_of_mem hX hx)
  · exact hnotY hY
  · obtain ⟨x, hx⟩ := (X.isRelLowerSet_faces hα).1
    exact inf_eq_bot_iff_forall_singleton.mp hτX x
      (singleton_mem_simplex.mpr (hEq ▸ mem_union_left β hx)) (singleton_mem_of_mem hα hx)

/-- Stellar subdivision on the right factor of a vertex-disjoint `disjJoin`. -/
theorem stellarSubdivision_disjJoin_right {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ}
    (hXY : X ⊓ Y = ⊥) (hτne : τ.Nonempty) (hτX : simplex τ ⊓ X = ⊥)
    (hzX : ({z} : Finset κ) ∉ X) :
    stellarSubdivision (disjJoin X Y) τ z = disjJoin X (stellarSubdivision Y τ z) := by
  have hdis_τ_X : ∀ {α : Finset κ}, α ∈ X → Disjoint τ α :=
    fun hα ↦ disjoint_of_inf_eq_bot hτX (self_mem_simplex.mpr hτne) hα
  refine SetLike.ext fun ω ↦ ?_
  by_cases hzω : z ∈ ω
  · obtain ⟨ρ, rfl, hzρ⟩ : ∃ ρ : Finset κ, ω = insert z ρ ∧ z ∉ ρ :=
      ⟨ω.erase z, (insert_erase hzω).symm, notMem_erase z ω⟩
    rw [insert_mem_stellarSubdivision_iff hzρ, mem_disjJoin_iff_exists_union,
      mem_disjJoin_iff_exists_union]
    constructor
    · rintro ⟨hnotτ, ⟨-, α, β', hα, hβ', hEq⟩⟩
      have hdis_τα : Disjoint τ α :=
        hα.elim (fun h0 ↦ h0 ▸ disjoint_empty_right τ) (fun hαX ↦ hdis_τ_X hαX)
      have hτ_sub_β' : τ ⊆ β' := fun x hxτ ↦
        (mem_union.mp (hEq ▸ mem_union_right ρ hxτ)).resolve_left (disjoint_left.mp hdis_τα hxτ)
      have hβ'Y : β' ∈ Y := hβ'.resolve_left (hτne.mono hτ_sub_β').ne_empty
      have hzβ₀ : z ∉ ρ ∩ β' := fun h ↦ hzρ (mem_inter.mp h).1
      have hα_sub_ρ : α ⊆ ρ := fun x hxα ↦
        (mem_union.mp (hEq.symm ▸ mem_union_left β' hxα)).resolve_right
          (disjoint_right.mp hdis_τα hxα)
      have hρ_eq : α ∪ (ρ ∩ β') = ρ := Subset.antisymm
        (union_subset hα_sub_ρ inter_subset_left)
        (fun x hxρ ↦ (mem_union.mp (hEq ▸ mem_union_left τ hxρ)).elim (mem_union_left _)
          (fun hxβ' ↦ mem_union_right α (mem_inter.mpr ⟨hxρ, hxβ'⟩)))
      have hβ₀_union : (ρ ∩ β') ∪ τ = β' := Subset.antisymm
        (union_subset inter_subset_right hτ_sub_β')
        (fun x hxβ' ↦ (mem_union.mp (hEq.symm ▸ mem_union_right α hxβ')).elim
          (fun hxρ ↦ mem_union_left τ (mem_inter.mpr ⟨hxρ, hxβ'⟩)) (mem_union_right _))
      refine ⟨insert_nonempty z ρ, α, insert z (ρ ∩ β'), hα, Or.inr ?_, ?_⟩
      · exact (insert_mem_stellarSubdivision_iff hzβ₀).mpr
          ⟨fun h ↦ hnotτ (h.trans inter_subset_left), hβ₀_union.symm ▸ hβ'Y⟩
      · rw [union_insert, hρ_eq]
    · rintro ⟨-, α, γ, hα, hγ, hEq⟩
      have hzα : z ∉ α := hα.elim (fun h0 ↦ h0 ▸ notMem_empty z)
        (fun hαX ↦ notMem_of_singleton_notMem hzX hαX)
      have hzγ : z ∈ γ :=
        (mem_union.mp (hEq.symm ▸ mem_insert_self z ρ)).resolve_left hzα
      have hγ_mem : γ ∈ stellarSubdivision Y τ z :=
        hγ.resolve_left (Finset.nonempty_of_ne_empty fun h0 ↦ notMem_empty z (h0 ▸ hzγ)).ne_empty
      have hzβ₀ : z ∉ γ.erase z := notMem_erase z γ
      have hγ_eq : γ = insert z (γ.erase z) := (insert_erase hzγ).symm
      obtain ⟨hnot_β₀, hβ₀τY⟩ := (insert_mem_stellarSubdivision_iff hzβ₀).mp (hγ_eq ▸ hγ_mem)
      have hρ_eq : α ∪ γ.erase z = ρ := by
        have h1 : insert z (α ∪ γ.erase z) = insert z ρ := by
          rw [← union_insert, ← hγ_eq, hEq]
        rw [← erase_insert (fun h ↦ (mem_union.mp h).elim hzα hzβ₀), h1, erase_insert hzρ]
      have hdis_α_β₀τ : Disjoint α (γ.erase z ∪ τ) :=
        hα.elim (fun h0 ↦ h0 ▸ disjoint_empty_left _)
          (fun hαX ↦ disjoint_of_inf_eq_bot hXY hαX hβ₀τY)
      refine ⟨fun hτ_sub ↦ hnot_β₀ fun x hxτ ↦ ?_,
        hτne.mono subset_union_right, α, γ.erase z ∪ τ, hα, Or.inr hβ₀τY, ?_⟩
      · exact (mem_union.mp (hρ_eq ▸ hτ_sub hxτ)).resolve_left fun hxα ↦
          disjoint_left.mp hdis_α_β₀τ hxα (mem_union_right _ hxτ)
      · rw [← union_assoc, hρ_eq]
  · rw [mem_stellarSubdivision_iff_of_notMem hzω, mem_disjJoin_iff_exists_union,
      mem_disjJoin_iff_exists_union]
    constructor
    · rintro ⟨⟨hne, α, β, hα, hβ, rfl⟩, hnotτ⟩
      refine ⟨hne, α, β, hα, hβ.imp id fun hβY ↦ ?_, rfl⟩
      exact (mem_stellarSubdivision_iff_of_notMem (fun h ↦ hzω (mem_union_right α h))).mpr
        ⟨hβY, fun hsub ↦ hnotτ (hsub.trans subset_union_right)⟩
    · rintro ⟨hne, α, β, hα, hβ, rfl⟩
      have hdis_τα : Disjoint τ α :=
        hα.elim (fun h0 ↦ h0 ▸ disjoint_empty_right τ) (fun hαX ↦ hdis_τ_X hαX)
      rcases hβ with rfl | hβsd
      · refine ⟨⟨hne, α, ∅, hα, Or.inl rfl, rfl⟩, fun hsub ↦ ?_⟩
        rw [union_empty] at hsub
        obtain ⟨x, hx⟩ := hτne
        exact disjoint_left.mp hdis_τα hx (hsub hx)
      · obtain ⟨hβY, hnot_β⟩ :=
          (mem_stellarSubdivision_iff_of_notMem (fun h ↦ hzω (mem_union_right α h))).mp hβsd
        refine ⟨⟨hne, α, β, hα, Or.inr hβY, rfl⟩, fun hsub ↦ hnot_β fun x hxτ ↦ ?_⟩
        exact (mem_union.mp (hsub hxτ)).resolve_left (disjoint_left.mp hdis_τα hxτ)

/-- Stellar subdivision on the left factor of a vertex-disjoint `disjJoin`. -/
theorem stellarSubdivision_disjJoin_left {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ}
    (hXY : X ⊓ Y = ⊥) (hτne : τ.Nonempty) (hτY : simplex τ ⊓ Y = ⊥)
    (hzY : ({z} : Finset κ) ∉ Y) :
    stellarSubdivision (disjJoin X Y) τ z = disjJoin (stellarSubdivision X τ z) Y := by
  have hYX : Y ⊓ X = ⊥ := (inf_comm Y X).trans hXY
  rw [disjJoin_comm X Y, stellarSubdivision_disjJoin_right hYX hτne hτY hzY, disjJoin_comm]

/-- For `σ ∈ K`, the closed-star boundary `closedStar K σ ⊓ deletion K σ` equals the internal join
`disjJoin (simplexBoundary σ) (link K σ)`. -/
theorem closedStar_inf_deletion_eq_disjJoin {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex κ} {σ : Finset κ} (hσ : σ ∈ K) :
    closedStar K σ ⊓ deletion K σ = disjJoin (simplexBoundary σ) (link K σ) := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_inf, mem_closedStar_nonempty, mem_deletion, mem_disjJoin_iff_exists_union]
  constructor
  · rintro ⟨⟨hne, hρσK⟩, -, hnotσ⟩
    have hsplit : (ρ ∩ σ) ∪ (ρ \ σ) = ρ := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    refine ⟨hne, ρ ∩ σ, ρ \ σ, ?_, ?_, hsplit⟩
    · exact (ρ ∩ σ).eq_empty_or_nonempty.imp id fun h ↦ mem_simplexBoundary.mpr
        ⟨h, Finset.ssubset_iff_subset_ne.mpr
          ⟨inter_subset_right, fun e ↦ hnotσ (e ▸ inter_subset_left)⟩⟩
    · exact (ρ \ σ).eq_empty_or_nonempty.imp id fun h ↦ mem_link_nonempty.mpr
        ⟨h, sdiff_disjoint, by rwa [sdiff_union_self_eq_union]⟩
  · rintro ⟨hne, α, β, hα, hβ, rfl⟩
    have hα_sub : α ⊆ σ := hα.elim (fun h0 ↦ h0 ▸ empty_subset σ)
      (fun h ↦ (mem_simplexBoundary.mp h).2.subset)
    have hα_ne_σ : α ≠ σ := hα.elim
      (fun h0 e ↦ (K.isRelLowerSet_faces hσ).1.ne_empty (e.symm.trans h0))
      (fun h ↦ (mem_simplexBoundary.mp h).2.ne)
    have hdis_βσ : Disjoint β σ := hβ.elim (fun h0 ↦ h0 ▸ disjoint_empty_left σ)
      (fun h ↦ (mem_link_nonempty.mp h).2.1)
    have hβσ_K : β ∪ σ ∈ K := hβ.elim (fun h0 ↦ by rwa [h0, empty_union])
      (fun h ↦ (mem_link_nonempty.mp h).2.2)
    have hunion : (α ∪ β) ∪ σ = β ∪ σ := by
      rw [union_right_comm, union_eq_right.mpr hα_sub, union_comm σ β]
    refine ⟨⟨hne, hunion ▸ hβσ_K⟩,
      (K.isRelLowerSet_faces (hunion ▸ hβσ_K)).2 subset_union_left hne, fun hsub ↦ hα_ne_σ ?_⟩
    exact Subset.antisymm hα_sub fun x hxσ ↦
      (mem_union.mp (hsub hxσ)).resolve_right fun hxβ ↦ disjoint_right.mp hdis_βσ hxσ hxβ

/-- Starring `σ ∈ K` at a fresh vertex `z` decomposes as `deletion K σ` glued to the internal cone
`disjJoin (point z) (closedStar K σ ⊓ deletion K σ)`. -/
theorem stellarSubdivision_eq_deletion_sup_disjJoin {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex κ} {σ : Finset κ} {z : κ}
    (hσ : σ ∈ K) (hz : ({z} : Finset κ) ∉ K) :
    stellarSubdivision K σ z =
      deletion K σ ⊔ disjJoin (point z) (closedStar K σ ⊓ deletion K σ) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_sup, mem_deletion, mem_disjJoin_iff_exists_union]
  by_cases hzω : z ∈ ω
  · obtain ⟨ρ, rfl, hzρ⟩ : ∃ ρ : Finset κ, ω = insert z ρ ∧ z ∉ ρ :=
      ⟨ω.erase z, (insert_erase hzω).symm, notMem_erase z ω⟩
    have hnot_del : ¬ (insert z ρ ∈ K ∧ ¬ σ ⊆ insert z ρ) := fun ⟨hωK, _⟩ ↦
      notMem_of_singleton_notMem hz hωK (mem_insert_self z ρ)
    rw [or_iff_right hnot_del, insert_mem_stellarSubdivision_iff hzρ]
    constructor
    · rintro ⟨hnotσ, hρσK⟩
      refine ⟨insert_nonempty z ρ, {z}, ρ, Or.inr (mem_point.mpr rfl), ?_, singleton_union z ρ⟩
      exact ρ.eq_empty_or_nonempty.imp id fun hρne ↦
        mem_inf.mpr ⟨mem_closedStar_nonempty.mpr ⟨hρne, hρσK⟩,
          mem_deletion.mpr ⟨(K.isRelLowerSet_faces hρσK).2 subset_union_left hρne, hnotσ⟩⟩
    · rintro ⟨-, α, β, hα, hβ, hEq⟩
      have hzβ : z ∉ β := hβ.elim (fun h0 ↦ h0 ▸ notMem_empty z)
        (fun hb ↦ notMem_of_singleton_notMem hz (deletion_le (mem_inf.mp hb).2))
      have hαz : α = {z} := hα.elim
        (fun h0 ↦ absurd ((empty_union β).symm.trans (h0 ▸ hEq) ▸ mem_insert_self z ρ) hzβ)
        mem_point.mp
      have hβρ : β = ρ := by
        have h1 : insert z β = insert z ρ := by rwa [hαz, singleton_union] at hEq
        rw [← erase_insert hzβ, h1, erase_insert hzρ]
      subst hβρ
      rcases hβ with rfl | hb
      · exact ⟨fun h ↦ (K.isRelLowerSet_faces hσ).1.ne_empty (subset_empty.mp h),
          by rwa [empty_union]⟩
      · exact ⟨(mem_deletion.mp (mem_inf.mp hb).2).2,
          (mem_closedStar_nonempty.mp (mem_inf.mp hb).1).2⟩
  · rw [mem_stellarSubdivision_iff_of_notMem hzω]
    refine ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun ⟨hne, α, β, hα, hβ, hEq⟩ ↦ ?_⟩
    have hα0 : α = ∅ := hα.elim id fun hp ↦
      absurd (hEq ▸ mem_point.mp hp ▸ mem_union_left β (mem_singleton_self z)) hzω
    rw [hα0, empty_union] at hEq
    subst hEq
    exact mem_deletion.mp (mem_inf.mp (hβ.resolve_left hne.ne_empty)).2

/-- Starring `closedStar K τ` at `τ` and a fresh vertex `z` yields the cone over the closed-star
boundary `closedStar K τ ⊓ deletion K τ`. -/
theorem stellarSubdivision_closedStar_self {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ}
    (hτ : τ ∈ K) (hz : ({z} : Finset κ) ∉ K) :
    stellarSubdivision (closedStar K τ) τ z =
      disjJoin (point z) (closedStar K τ ⊓ deletion K τ) := by
  have hτ_cs : τ ∈ closedStar K τ := mem_closedStar.mpr ⟨hτ, by rwa [union_self]⟩
  have hz_cs : ({z} : Finset κ) ∉ closedStar K τ := fun h ↦ hz (closedStar_le h)
  have hdel : deletion (closedStar K τ) τ = closedStar K τ ⊓ deletion K τ := by
    refine SetLike.ext fun ρ ↦ ?_
    rw [mem_deletion, mem_inf, mem_deletion]
    exact ⟨fun ⟨hcs, hnot⟩ ↦ ⟨hcs, closedStar_le hcs, hnot⟩, fun ⟨hcs, _, hnot⟩ ↦ ⟨hcs, hnot⟩⟩
  have hcs_cs : closedStar (closedStar K τ) τ = closedStar K τ := by
    refine le_antisymm closedStar_le (le_iff_mem_imp_mem.mpr fun ρ hρ ↦ ?_)
    have hρ' := mem_closedStar.mp hρ
    have hρ2 : (ρ ∪ τ) ∪ τ ∈ K := by
      rw [union_assoc, union_self]
      exact hρ'.2
    exact mem_closedStar.mpr ⟨hρ, mem_closedStar.mpr ⟨hρ'.2, hρ2⟩⟩
  rw [stellarSubdivision_eq_deletion_sup_disjJoin hτ_cs hz_cs, hcs_cs, hdel, ← inf_assoc, inf_idem,
    sup_eq_right.mpr (right_le_disjJoin _ _)]

/-- Starring a nonempty simplex `simplex σ` at `σ` and `u ∉ σ` yields
`disjJoin (simplexBoundary σ) (point u)`. -/
theorem stellarSubdivision_simplex_self {κ : Type*} [DecidableEq κ]
    {σ : Finset κ} {u : κ} (hσne : σ.Nonempty) (hu : u ∉ σ) :
    stellarSubdivision (simplex σ) σ u = disjJoin (simplexBoundary σ) (point u) := by
  have hσ_mem : σ ∈ simplex σ := self_mem_simplex.mpr hσne
  have hu_not : ({u} : Finset κ) ∉ simplex σ := fun h ↦ hu (singleton_mem_simplex.mp h)
  rw [stellarSubdivision_eq_deletion_sup_disjJoin hσ_mem hu_not,
    closedStar_simplex Subset.rfl, deletion_simplex_self,
    inf_eq_right.mpr simplexBoundary_le_simplex,
    sup_eq_right.mpr (right_le_disjJoin _ _), disjJoin_comm]

/-- For nonempty `V` and `w ∉ V`, `simplexBoundary (insert w V)` decomposes as `simplex V` glued to
`disjJoin (point w) (simplexBoundary V)`. -/
theorem simplexBoundary_insert_eq_sup_disjJoin {κ : Type*} [DecidableEq κ]
    {V : Finset κ} {w : κ} (hVne : V.Nonempty) (hw : w ∉ V) :
    simplexBoundary (insert w V) = simplex V ⊔ disjJoin (point w) (simplexBoundary V) := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_simplexBoundary, mem_sup, mem_simplex, mem_disjJoin_iff_exists_union]
  by_cases hwτ : w ∈ τ
  · obtain ⟨α, rfl, hwα⟩ : ∃ α : Finset κ, τ = insert w α ∧ w ∉ α :=
      ⟨τ.erase w, (insert_erase hwτ).symm, notMem_erase w τ⟩
    have hnot_V : ¬ ((insert w α).Nonempty ∧ insert w α ⊆ V) :=
      fun ⟨_, hsub⟩ ↦ hw (hsub (mem_insert_self w α))
    rw [or_iff_right hnot_V]
    constructor
    · rintro ⟨-, hss⟩
      have hαV : α ⊆ V := fun x hx ↦
        (mem_insert.mp (hss.subset (mem_insert_of_mem hx))).resolve_left (fun xw ↦ hwα (xw ▸ hx))
      refine ⟨insert_nonempty w α, {w}, α, Or.inr (mem_point.mpr rfl), ?_, singleton_union w α⟩
      exact α.eq_empty_or_nonempty.imp id fun hne ↦ mem_simplexBoundary.mpr
        ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hαV, fun e ↦ hss.ne (e ▸ rfl)⟩⟩
    · rintro ⟨-, γ, β, hγ, hβ, hEq⟩
      have hwβ : w ∉ β := hβ.elim (fun h0 ↦ h0 ▸ notMem_empty w)
        (fun hb hwb ↦ hw ((mem_simplexBoundary.mp hb).2.subset hwb))
      have hγw : γ = {w} := hγ.elim
        (fun h0 ↦ absurd ((empty_union β).symm.trans (h0 ▸ hEq) ▸ mem_insert_self w α) hwβ)
        mem_point.mp
      have hβα : β = α := by
        have h1 : insert w β = insert w α := by rwa [hγw, singleton_union] at hEq
        rw [← erase_insert hwβ, h1, erase_insert hwα]
      subst hβα
      refine ⟨insert_nonempty w β, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
      · exact insert_subset_insert w (hβ.elim (fun h0 ↦ h0 ▸ empty_subset V)
          (fun hb ↦ (mem_simplexBoundary.mp hb).2.subset))
      · intro hEq'
        have hβV : β = V := by
          rw [← erase_insert hwβ, hEq', erase_insert hw]
        exact hβ.elim (fun h0 ↦ hVne.ne_empty (h0 ▸ hβV).symm)
          (fun hb ↦ (mem_simplexBoundary.mp hb).2.ne hβV)
  · constructor
    · rintro ⟨hne, hss⟩
      exact Or.inl ⟨hne, (subset_insert_iff_of_notMem hwτ).mp hss.subset⟩
    · rintro (⟨hne, hsub⟩ | ⟨hne, γ, β, hγ, hβ, rfl⟩)
      · exact ⟨hne, Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub.trans (subset_insert w V), fun e ↦ hwτ (e ▸ mem_insert_self w V)⟩⟩
      · have hγ0 : γ = ∅ := hγ.elim id fun hp ↦
          absurd (mem_point.mp hp ▸ mem_union_left β (mem_singleton_self w)) hwτ
        rw [hγ0, empty_union] at hne ⊢
        exact ⟨hne, (mem_simplexBoundary.mp (hβ.resolve_left hne.ne_empty)).2.trans_subset
          (subset_insert w V)⟩

/-- For distinct vertices `z ≠ w`, `simplexBoundary {z, w}` is `point z ⊔ point w`. -/
theorem simplexBoundary_pair_eq_sup_point {κ : Type*} [DecidableEq κ]
    {z w : κ} (hzw : z ≠ w) :
    simplexBoundary {z, w} = point z ⊔ point w := by
  rw [simplexBoundary_insert_eq_sup_disjJoin (singleton_nonempty w) (by simpa using hzw),
    simplexBoundary_singleton, disjJoin_bot_right, simplex_singleton, sup_comm]

end DisjJoinAlgebra

/-! ### 4. Intrinsic stellar equivalence to a standard simplex over an infinite vertex type -/

section InfiniteBallModel

private lemma injOn_ite_fresh_active {α δ : Type*} {p : α → Prop} [DecidablePred p]
    {S : Set α} {k : α → δ} {y : δ} (huniq : ∀ a b, p a → p b → a = b)
    (hk : Set.InjOn k {x ∈ S | ¬ p x}) (hy : ∀ x ∈ S, ¬ p x → k x ≠ y) :
    Set.InjOn (fun x ↦ if p x then y else k x) S := fun a ha b hb hab ↦ by
  by_cases hpa : p a
  · by_cases hpb : p b
    · exact huniq a b hpa hpb
    · simp only [hpa, hpb, ↓reduceIte] at hab
      exact absurd hab.symm (hy b hb hpb)
  · by_cases hpb : p b
    · simp only [hpa, hpb, ↓reduceIte] at hab
      exact absurd hab (hy a ha hpa)
    · simp only [hpa, hpb, ↓reduceIte] at hab
      exact hk ⟨ha, hpa⟩ ⟨hb, hpb⟩ hab

private def ActiveMapRel {α δ : Type*} [DecidableEq δ]
    (A B : PreAbstractSimplicialComplex α) : Prop :=
  (A.faces.Finite ↔ B.faces.Finite) ∧
    ∀ f : α → δ, A.faces.Finite → Set.InjOn f {v : α | ({v} : Finset α) ∈ A} →
      ∃ g : α → δ, Set.InjOn g {v : α | ({v} : Finset α) ∈ B} ∧
        StellarEquivalent (A.map f) (B.map g)

private lemma activeMapRel_trans {α δ : Type*} [DecidableEq δ]
    {A B C : PreAbstractSimplicialComplex α} (h1 : ActiveMapRel (δ := δ) A B)
    (h2 : ActiveMapRel (δ := δ) B C) : ActiveMapRel (δ := δ) A C :=
  ⟨h1.1.trans h2.1, fun f hA hf ↦
    let ⟨g, hg, hse1⟩ := h1.2 f hA hf
    let ⟨k, hk, hse2⟩ := h2.2 g (h1.1.mp hA) hg
    ⟨k, hk, hse1.trans hse2⟩⟩

private lemma stellarEquivalent_activeMap_exists {α δ : Type*} [DecidableEq α] [DecidableEq δ]
    [Infinite δ] {K L : PreAbstractSimplicialComplex α} (h : StellarEquivalent K L) :
    ActiveMapRel (δ := δ) K L ∧ ActiveMapRel (δ := δ) L K := by
  refine h.induction_on (P := fun A B ↦ ActiveMapRel (δ := δ) A B ∧ ActiveMapRel (δ := δ) B A)
    (fun A B hM ↦ ?_) (fun _ ↦ ⟨⟨Iff.rfl, fun f _ hf ↦ ⟨f, hf, .refl _⟩⟩,
      ⟨Iff.rfl, fun f _ hf ↦ ⟨f, hf, .refl _⟩⟩⟩)
    (fun _ _ ih ↦ ⟨ih.2, ih.1⟩)
    (fun _ _ _ h1 h2 ↦ ⟨activeMapRel_trans h1.1 h2.1, activeMapRel_trans h2.2 h1.2⟩)
  obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.mp hM
  have hfin := (isStellarMove_stellarSubdivision hσ hv).finite_faces_iff
  have hvB : ({v} : Finset α) ∈ stellarSubdivision A σ v :=
    singleton_mem_stellarSubdivision_iff.mpr hσ
  have hfresh : ∀ {k : α → δ}, Set.InjOn k ({x : α | ({x} : Finset α) ∈ A} ∪ {v}) →
      ({k v} : Finset δ) ∉ A.map k := fun hk hmem ↦ by
    obtain ⟨_, hρA, hρ⟩ := mem_map_iff.mp hmem
    obtain ⟨_, haρ, hav⟩ := mem_image.mp (hρ.symm ▸ mem_singleton_self _)
    exact hv (hk (Or.inl (singleton_mem_of_mem hρA haρ)) (Or.inr rfl) hav ▸
      singleton_mem_of_mem hρA haρ)
  have hex_fresh : ∀ {M : PreAbstractSimplicialComplex α} (hM : M.faces.Finite) (k : α → δ),
      ∃ y : δ, ∀ x : α, ({x} : Finset α) ∈ M → k x ≠ y := fun hM k ↦
    let ⟨y, hy⟩ := Infinite.exists_notMem_finset ((hM.toFinset.biUnion id).image k)
    ⟨y, fun x hx e ↦ hy (e ▸ mem_image_of_mem k (mem_biUnion.mpr
      ⟨{x}, hM.mem_toFinset.mpr hx, mem_singleton_self x⟩))⟩
  refine ⟨⟨hfin, fun f₁ hAf hf₁ ↦ ?_⟩, ⟨hfin.symm, fun g₁ hBf hg₁ ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := hex_fresh hAf f₁
    let g : α → δ := fun x ↦ if x = v then y else f₁ x
    have hg_inj : Set.InjOn g ({x : α | ({x} : Finset α) ∈ A} ∪ {v}) :=
      injOn_ite_fresh_active (fun _ _ ha hb ↦ ha.trans hb.symm)
        (hf₁.mono fun _ ⟨hx, hxv⟩ ↦ hx.resolve_right hxv)
        (fun x hx hxv ↦ hy x (hx.resolve_right hxv))
    refine ⟨g, hg_inj.mono fun x hx ↦ if hxv : x = v then Or.inr hxv else
      Or.inl ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hxv)).mp hx).1, ?_⟩
    rw [map_stellarSubdivision_of_injOn hg_inj (fun _ ↦ Or.inl)
        (fun _ hx ↦ Or.inl (singleton_mem_of_mem hσ hx)) (Or.inr rfl),
      map_congr (g := g) fun _ hx ↦ by simp [g, show _ ≠ v from fun e ↦ hv (e ▸ hx)]]
    exact stellarEquivalent_stellarSubdivision (mem_map_iff.mpr ⟨σ, hσ, rfl⟩) (hfresh hg_inj)
  · obtain ⟨y, hy⟩ := hex_fresh hBf g₁
    let f₁ : α → δ := fun z ↦ if σ = {z} then y else g₁ z
    have hnotB : ∀ {z : α}, σ = {z} → ({z} : Finset α) ∉ stellarSubdivision A σ v := fun e h ↦
      ((mem_stellarSubdivision_iff_of_notMem fun hzv ↦ by
        rw [mem_singleton.mp hzv] at hv
        exact hv (e ▸ hσ)).mp h).2 (e ▸ Subset.rfl)
    have hmemB : ∀ {z : α}, z ∈ ({x : α | ({x} : Finset α) ∈ A} ∪ {v}) → σ ≠ {z} →
        ({z} : Finset α) ∈ stellarSubdivision A σ v := fun hz hne ↦ hz.elim
      (fun hA ↦ (mem_stellarSubdivision_iff_of_notMem fun hzv ↦ by
        rw [mem_singleton.mp hzv] at hv
        exact hv hA).mpr ⟨hA, fun hs ↦ hne
          (eq_of_subset_of_card_le hs
            ((card_singleton _).symm ▸ card_pos.mpr (A.isRelLowerSet_faces hσ).1))⟩)
      (fun e ↦ e ▸ hvB)
    have hf₁ : Set.InjOn f₁ ({x : α | ({x} : Finset α) ∈ A} ∪ {v}) :=
      injOn_ite_fresh_active (fun _ _ ha hb ↦ singleton_injective (ha.symm.trans hb))
        (hg₁.mono fun _ ⟨hx, hne⟩ ↦ hmemB hx hne) (fun _ hx hne ↦ hy _ (hmemB hx hne))
    refine ⟨f₁, hf₁.mono Set.subset_union_left, ?_⟩
    rw [← map_congr (f := f₁) (g := g₁) fun _ hz ↦
        by simp [f₁, show σ ≠ _ from fun e ↦ hnotB e hz],
      map_stellarSubdivision_of_injOn hf₁ (fun _ ↦ Or.inl)
        (fun _ hx ↦ Or.inl (singleton_mem_of_mem hσ hx)) (Or.inr rfl)]
    exact (stellarEquivalent_stellarSubdivision (mem_map_iff.mpr ⟨σ, hσ, rfl⟩) (hfresh hf₁)).symm

/-- Over an infinite ambient vertex type `κ`, every combinatorial `m`-ball `D` is stellar
equivalent inside `κ` itself (with no vertex-type enlargement) to a standard `m`-simplex
`simplex V₁` (`V₁.card = m + 1`). -/
theorem IsCombinatorialBall.exists_simplex_stellarEquivalent
    {κ : Type*} [DecidableEq κ] [Infinite κ] {D : PreAbstractSimplicialComplex κ} {m : ℕ}
    (hD : IsCombinatorialBall D m) :
    ∃ V₁ : Finset κ, V₁.card = m + 1 ∧ StellarEquivalent D (simplex V₁) := by
  obtain ⟨V₀, hV₀, he⟩ := isCombinatorialBall_iff.mp hD
  have hgen : ∀ (A B : PreAbstractSimplicialComplex κ) (a b : κ ↪ κ ⊕ ℕ),
      StellarEquivalent (A.map a) (B.map b) → ActiveMapRel (δ := κ) A B := fun A B a b hse ↦
    ⟨(finite_faces_map_iff_of_injOn a a.injective.injOn).symm.trans
        (hse.finite_faces_iff.trans (finite_faces_map_iff_of_injOn b b.injective.injOn)),
      fun f₁ hAf hf₁ ↦ by
        obtain ⟨d₀⟩ := ‹Infinite κ›.nonempty
        have hinj_ext : Set.InjOn (Function.extend a f₁ fun _ ↦ d₀)
            {w : κ ⊕ ℕ | ({w} : Finset (κ ⊕ ℕ)) ∈ A.map a} := fun _ hx _ hy hxy ↦ by
          obtain ⟨_, hρ₁, h1⟩ := mem_map_iff.mp hx
          obtain ⟨_, hρ₂, h2⟩ := mem_map_iff.mp hy
          obtain ⟨_, hx₀, rfl⟩ := mem_image.mp (h1.symm ▸ mem_singleton_self _)
          obtain ⟨_, hy₀, rfl⟩ := mem_image.mp (h2.symm ▸ mem_singleton_self _)
          exact congrArg a (hf₁ (singleton_mem_of_mem hρ₁ hx₀) (singleton_mem_of_mem hρ₂ hy₀)
            (by simpa only [a.injective.extend_apply] using hxy))
        obtain ⟨g', hg', hse'⟩ := (stellarEquivalent_activeMap_exists (δ := κ) hse).1.2 _
          ((finite_faces_map_iff_of_injOn a a.injective.injOn).mpr hAf) hinj_ext
        refine ⟨g' ∘ b, fun x hx y hy hxy ↦ b.injective
          (hg' (mem_map_iff.mpr ⟨{x}, hx, by simp⟩) (mem_map_iff.mpr ⟨{y}, hy, by simp⟩) hxy), ?_⟩
        simpa only [map_map, Function.extend_comp a.injective] using hse'⟩
  have hrel : ActiveMapRel (δ := κ) D (simplex V₀) :=
    (he.induction_on (P := fun A B ↦ ActiveMapRel (δ := κ) A B ∧ ActiveMapRel (δ := κ) B A)
      (fun A B a b hse ↦ ⟨hgen A B a b hse, hgen B A b a hse.symm⟩)
      (fun _ ↦ ⟨⟨Iff.rfl, fun f _ hf ↦ ⟨f, hf, .refl _⟩⟩,
        ⟨Iff.rfl, fun f _ hf ↦ ⟨f, hf, .refl _⟩⟩⟩)
      (fun _ _ ih ↦ ⟨ih.2, ih.1⟩)
      (fun _ _ _ h1 h2 ↦ ⟨activeMapRel_trans h1.1 h2.1, activeMapRel_trans h2.2 h1.2⟩)).1
  obtain ⟨g, hg, hse⟩ := hrel.2 id hD.finite_faces (Set.injOn_id _)
  have hgV₀ : Set.InjOn g V₀ := hg.mono fun _ hx ↦ singleton_mem_simplex.mpr hx
  rw [map_id, map_simplex] at hse
  exact ⟨V₀.image g, by rw [card_image_of_injOn hgV₀, hV₀], hse⟩

end InfiniteBallModel

end PreAbstractSimplicialComplex
