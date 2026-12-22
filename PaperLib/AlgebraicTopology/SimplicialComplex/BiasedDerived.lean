module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.PL

import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Star
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link

/-!
# Induced Subcomplexes, Strongly Induced Subcomplexes, and Biased Derived Subdivision

This module develops the combinatorial theory of induced (full) subcomplexes, strongly induced
subcomplexes, missing simplices, derived subcomplexes, and the biased derived subdivision of a
simplicial pair `Γ ≤ Δ` on `PreAbstractSimplicialComplex`, together with the proof that the biased
derived subdivision of a finite pair `Γ ≤ Δ` is obtained by a finite sequence of stellar
subdivisions at the faces of `Δ \ Γ` in reverse order of inclusion (and hence is stellar
equivalent to `Δ.map Sum.inl`), preserving combinatorial sphere links at surviving interior
vertices.

## Main declarations

- `PreAbstractSimplicialComplex.IsInduced`: full/induced subcomplex predicate and API, including
  `IsInduced.stellarSubdivision`.
- `PreAbstractSimplicialComplex.IsMissingSimplex`: minimal non-faces (missing simplices).
- `PreAbstractSimplicialComplex.IsStronglyInduced`: strongly induced subcomplex predicate,
  `IsStronglyInduced.isInduced`, and `IsStronglyInduced.isMissingSimplex_of_two_le_card_inter`.
- `PreAbstractSimplicialComplex.derivedSubcomplex`,
  `PreAbstractSimplicialComplex.isInduced_derivedSubcomplex`,
  `PreAbstractSimplicialComplex.derivedSubcomplexEquiv`: derived (barycentric) subdivision of a
  subcomplex `Γ ≤ Δ` inside `barycentricSubdivision Δ`.
- `PreAbstractSimplicialComplex.biasedDerivedSubdivision`: biased derived subdivision of a pair
  `Γ ≤ Δ` on `ι ⊕ Finset ι`, with `map_inl_le_biasedDerivedSubdivision`,
  `isStronglyInduced_biasedDerivedSubdivision`, `finite_faces_biasedDerivedSubdivision`,
  `stellarEquivalent_biasedDerivedSubdivision`, and `plHomeomorphic_biasedDerivedSubdivision`.
- `PreAbstractSimplicialComplex.IsCombinatorialSphere.link_stellarSubdivision_old`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.link_stellarSubdivision_new`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.link_biasedDerivedSubdivision`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.link_barycentricSubdivision`:
  preservation of combinatorial `n`-sphere vertex links across stellar, biased derived, and
  barycentric subdivisions.
- Concrete positive and negative witnesses on `Fin 3` and `Fin 4`.

## References

* Karim Adiprasito, Zuzana Patáková, *A higher-dimensional version of Fáry's theorem*,
  arXiv:2404.12265 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace PreAbstractSimplicialComplex

/-! ### 1. Induced Subcomplexes and Missing Simplices -/

section InducedAndMissing

variable {ι : Type*} {Γ Δ : PreAbstractSimplicialComplex ι}

/-- A subcomplex `Γ ≤ Δ` is an **induced** (or **full**) subcomplex of `Δ` if every face of `Δ`
all of whose vertices are vertices of `Γ` is already a face of `Γ`. -/
def IsInduced (Γ Δ : PreAbstractSimplicialComplex ι) : Prop :=
  Γ ≤ Δ ∧ ∀ σ : Finset ι, σ ∈ Δ → (∀ v ∈ σ, ({v} : Finset ι) ∈ Γ) → σ ∈ Γ

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsInduced`. -/
theorem isInduced_def (Γ Δ : PreAbstractSimplicialComplex ι) :
    IsInduced Γ Δ ↔ Γ ≤ Δ ∧ ∀ σ : Finset ι, σ ∈ Δ → (∀ v ∈ σ, ({v} : Finset ι) ∈ Γ) → σ ∈ Γ :=
  Iff.rfl

/-- Characterization of induced subcomplexes in terms of `PreAbstractSimplicialComplex.restrict`. -/
theorem isInduced_iff_eq_restrict :
    IsInduced Γ Δ ↔ Γ ≤ Δ ∧ Γ = Δ.induceOn Γ.vertices := by
  constructor
  · rintro ⟨hle, hind⟩
    refine ⟨hle, SetLike.ext fun σ ↦ ?_⟩
    rw [mem_induceOn_iff]
    refine ⟨fun hσ ↦ ⟨hle hσ, fun v hv ↦ singleton_mem_of_mem hσ hv⟩,
      fun ⟨hσΔ, hσV⟩ ↦ hind σ hσΔ fun v hv ↦ hσV hv⟩
  · rintro ⟨hle, heq⟩
    refine ⟨hle, fun σ hσΔ hσV ↦ ?_⟩
    rw [heq, mem_induceOn_iff]
    exact ⟨hσΔ, fun v hv ↦ hσV v hv⟩

/-- Every complex is an induced subcomplex of itself. -/
theorem isInduced_self (Δ : PreAbstractSimplicialComplex ι) : IsInduced Δ Δ :=
  ⟨le_rfl, fun _ hσ _ ↦ hσ⟩

/-- The empty complex `⊥` is an induced subcomplex of every complex. -/
theorem isInduced_bot (Δ : PreAbstractSimplicialComplex ι) : IsInduced ⊥ Δ :=
  ⟨bot_le, fun σ hσ hv ↦ by
    obtain ⟨v, hvσ⟩ := (Δ.isRelLowerSet_faces hσ).1
    exact (hv v hvσ).elim⟩

/-- Inducedness is transitive. -/
theorem IsInduced.trans {Λ : PreAbstractSimplicialComplex ι}
    (h₁ : IsInduced Γ Δ) (h₂ : IsInduced Δ Λ) : IsInduced Γ Λ :=
  ⟨h₁.1.trans h₂.1, fun σ hσΛ hσΓ ↦
    h₁.2 σ (h₂.2 σ hσΛ fun v hv ↦ h₁.1 (hσΓ v hv)) hσΓ⟩

/-- `PreAbstractSimplicialComplex.map` is monotone in the complex. -/
theorem map_mono_complex {κ : Type*} [DecidableEq κ] (f : ι → κ) (h : Γ ≤ Δ) :
    Γ.map f ≤ Δ.map f := fun _ hσ ↦ by
  obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
  exact mem_map_iff.mpr ⟨τ, h hτ, rfl⟩

/-- Inducedness is preserved by injective vertex relabelings. -/
theorem IsInduced.map {κ : Type*} [DecidableEq κ]
    (h : IsInduced Γ Δ) {f : ι → κ} (hf : Function.Injective f) :
    IsInduced (Γ.map f) (Δ.map f) := by
  refine ⟨map_mono_complex f h.1, fun τ hτΔ hτΓ ↦ ?_⟩
  obtain ⟨σ, hσΔ, rfl⟩ := mem_map_iff.mp hτΔ
  refine mem_map_iff.mpr ⟨σ, h.2 σ hσΔ fun v hv ↦ ?_, rfl⟩
  have hfv : ({f v} : Finset κ) ∈ Γ.map f := hτΓ (f v) (mem_image_of_mem f hv)
  obtain ⟨ρ, hρΓ, hρeq⟩ := mem_map_iff.mp hfv
  have hvρ : v ∈ ρ := hf.mem_finset_image.mp (hρeq ▸ mem_singleton_self (f v))
  exact singleton_mem_of_mem hρΓ hvρ

/-- The intersection of a face `σ ∈ Δ` with the vertex set of an induced subcomplex `Γ ≤ Δ`
is a face of `Γ` whenever it is nonempty. -/
theorem IsInduced.filter_mem_of_nonempty [DecidablePred fun v : ι ↦ ({v} : Finset ι) ∈ Γ]
    (h : IsInduced Γ Δ) {σ : Finset ι} (hσ : σ ∈ Δ)
    (hne : (σ.filter fun v ↦ ({v} : Finset ι) ∈ Γ).Nonempty) :
    σ.filter (fun v ↦ ({v} : Finset ι) ∈ Γ) ∈ Γ := by
  have hsub : σ.filter (fun v ↦ ({v} : Finset ι) ∈ Γ) ⊆ σ := filter_subset _ _
  exact h.2 _ ((Δ.isRelLowerSet_faces hσ).2 hsub hne) fun v hv ↦ (mem_filter.mp hv).2

/-- A nonempty finite set `σ` is a **missing simplex** (minimal non-face) of `Δ` if `σ ∉ Δ`
and every nonempty proper subset of `σ` belongs to `Δ`. -/
def IsMissingSimplex (Δ : PreAbstractSimplicialComplex ι) (σ : Finset ι) : Prop :=
  σ.Nonempty ∧ σ ∉ Δ ∧ ∀ τ : Finset ι, τ.Nonempty → τ ⊂ σ → τ ∈ Δ

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsMissingSimplex`. -/
theorem isMissingSimplex_def (Δ : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    IsMissingSimplex Δ σ ↔ σ.Nonempty ∧ σ ∉ Δ ∧ ∀ τ : Finset ι, τ.Nonempty → τ ⊂ σ → τ ∈ Δ :=
  Iff.rfl

/-- Every proper nonempty subset of a missing simplex is a face. -/
theorem IsMissingSimplex.subset_mem {σ τ : Finset ι}
    (h : IsMissingSimplex Δ σ) (hτne : τ.Nonempty) (hτσ : τ ⊂ σ) : τ ∈ Δ :=
  h.2.2 τ hτne hτσ

/-- Every vertex of a missing simplex of cardinality `≥ 2` is an active vertex of `Δ`. -/
theorem IsMissingSimplex.singleton_mem {σ : Finset ι}
    (h : IsMissingSimplex Δ σ) (hcard : 2 ≤ σ.card) {v : ι} (hv : v ∈ σ) :
    ({v} : Finset ι) ∈ Δ := by
  refine h.2.2 {v} (singleton_nonempty v)
    (Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hv, ?_⟩)
  intro heq
  rw [← heq, card_singleton] at hcard
  omega

/-- For an induced subcomplex `Γ ≤ Δ`, any missing simplex of `Δ` whose vertices all lie in `Γ`
is also a missing simplex of `Γ`. -/
theorem IsInduced.isMissingSimplex_of_subset_vertices
    (h : IsInduced Γ Δ) {σ : Finset ι} (hmiss : IsMissingSimplex Δ σ)
    (hverts : ∀ v ∈ σ, ({v} : Finset ι) ∈ Γ) :
    IsMissingSimplex Γ σ :=
  ⟨hmiss.1, fun hσΓ ↦ hmiss.2.1 (h.1 hσΓ), fun τ hτne hτσ ↦
    h.2 τ (hmiss.2.2 τ hτne hτσ) fun v hv ↦ hverts v (hτσ.1 hv)⟩

/-- Stellar subdivision at a face `e` with a fresh vertex `v` preserves inducedness of a
subcomplex `Γ ≤ Δ` whenever `e ∈ Γ`. -/
theorem IsInduced.stellarSubdivision [DecidableEq ι]
    (h : IsInduced Γ Δ) {e : Finset ι} (he : e ∈ Γ) {v : ι} :
    IsInduced (PreAbstractSimplicialComplex.stellarSubdivision Γ e v)
      (PreAbstractSimplicialComplex.stellarSubdivision Δ e v) := by
  refine ⟨stellarSubdivision_mono h.1, fun σ hσ hverts ↦ ?_⟩
  by_cases hvσ : v ∈ σ
  · have hσ' := (mem_stellarSubdivision_iff.mp hσ).resolve_left fun h1 ↦ h1.1 hvσ
    obtain ⟨_, he_not, hunionΔ⟩ := hσ'
    refine mem_stellarSubdivision_iff.mpr (Or.inr ⟨hvσ, he_not, ?_⟩)
    refine h.2 (σ.erase v ∪ e) hunionΔ fun w hw ↦ ?_
    rcases mem_union.mp hw with hwσ | hwe
    · have hwne : w ≠ v := (mem_erase.mp hwσ).1
      have hwmem : ({w} : Finset ι) ∈ PreAbstractSimplicialComplex.stellarSubdivision Γ e v :=
        hverts w (mem_of_mem_erase hwσ)
      exact ((mem_stellarSubdivision_iff_of_notMem (by simp [hwne.symm])).mp hwmem).1
    · exact singleton_mem_of_mem he hwe
  · obtain ⟨hσΔ, he_not⟩ := (mem_stellarSubdivision_iff_of_notMem hvσ).mp hσ
    refine (mem_stellarSubdivision_iff_of_notMem hvσ).mpr ⟨h.2 σ hσΔ fun w hw ↦ ?_, he_not⟩
    have hwne : w ≠ v := fun hwv ↦ hvσ (hwv ▸ hw)
    exact ((mem_stellarSubdivision_iff_of_notMem (by simp [hwne.symm])).mp (hverts w hw)).1

end InducedAndMissing

/-! ### 2. Strongly Induced Subcomplexes -/

section StronglyInduced

variable {ι : Type*} [DecidableEq ι] {Γ Δ : PreAbstractSimplicialComplex ι}

/-- A subcomplex `Γ ≤ Δ` is a **strongly induced** subcomplex of `Δ` if for every face
`σ ∈ Δ` with `σ ∉ Γ`, the intersection `Γ ⊓ closedStar Δ σ` is generated by a single
(possibly empty) simplex of `Γ`: there is a finite set `τ` (a face of `Γ` whenever nonempty)
whose nonempty subsets are precisely the faces of `Γ ⊓ closedStar Δ σ`. -/
def IsStronglyInduced (Γ Δ : PreAbstractSimplicialComplex ι) : Prop :=
  Γ ≤ Δ ∧ ∀ σ : Finset ι, σ ∈ Δ → σ ∉ Γ →
    ∃ τ : Finset ι, (τ.Nonempty → τ ∈ Γ) ∧ Γ ⊓ closedStar Δ σ = simplex τ

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsStronglyInduced`. -/
theorem isStronglyInduced_def (Γ Δ : PreAbstractSimplicialComplex ι) :
    IsStronglyInduced Γ Δ ↔
      Γ ≤ Δ ∧ ∀ σ : Finset ι, σ ∈ Δ → σ ∉ Γ →
        ∃ τ : Finset ι, (τ.Nonempty → τ ∈ Γ) ∧ Γ ⊓ closedStar Δ σ = simplex τ :=
  Iff.rfl

/-- Equivalent characterization of `IsStronglyInduced`: for every `σ ∈ Δ \ Γ`, either
`Γ ⊓ closedStar Δ σ = ⊥` or there exists `τ ∈ Γ` with `Γ ⊓ closedStar Δ σ = simplex τ`. -/
theorem isStronglyInduced_iff_bot_or_simplex :
    IsStronglyInduced Γ Δ ↔
      Γ ≤ Δ ∧ ∀ σ : Finset ι, σ ∈ Δ → σ ∉ Γ →
        Γ ⊓ closedStar Δ σ = ⊥ ∨ ∃ τ : Finset ι, τ ∈ Γ ∧ Γ ⊓ closedStar Δ σ = simplex τ := by
  refine ⟨fun ⟨hle, hsi⟩ ↦ ⟨hle, fun σ hσΔ hσΓ ↦ ?_⟩, fun ⟨hle, hsi⟩ ↦ ⟨hle, fun σ hσΔ hσΓ ↦ ?_⟩⟩
  · obtain ⟨τ, hτΓ, hτeq⟩ := hsi σ hσΔ hσΓ
    rcases τ.eq_empty_or_nonempty with rfl | hτne
    · exact Or.inl (by simpa using hτeq)
    · exact Or.inr ⟨τ, hτΓ hτne, hτeq⟩
  · rcases hsi σ hσΔ hσΓ with hbot | ⟨τ, hτΓ, hτeq⟩
    · exact ⟨∅, fun h ↦ (Finset.not_nonempty_empty h).elim, by simpa using hbot⟩
    · exact ⟨τ, fun _ ↦ hτΓ, hτeq⟩

/-- In a strongly induced subcomplex `Γ ≤ Δ`, the generating simplex `τ` for `σ ∈ Δ \ Γ` is
actually a face of `Γ ⊓ closedStar Δ σ` whenever it is nonempty; in particular `τ ∪ σ ∈ Δ`. -/
theorem IsStronglyInduced.union_mem_of_eq_simplex
    {σ τ : Finset ι} (hτeq : Γ ⊓ closedStar Δ σ = simplex τ) (hτne : τ.Nonempty) :
    τ ∈ Γ ∧ τ ∪ σ ∈ Δ := by
  have hmem : τ ∈ Γ ⊓ closedStar Δ σ := by
    rw [hτeq]
    exact self_mem_simplex.mpr hτne
  exact ⟨hmem.1, (mem_closedStar.mp hmem.2).2⟩

/-- Every strongly induced subcomplex is an induced subcomplex. -/
theorem IsStronglyInduced.isInduced (h : IsStronglyInduced Γ Δ) : IsInduced Γ Δ := by
  refine ⟨h.1, fun σ hσΔ hverts ↦ ?_⟩
  by_contra hσΓ
  obtain ⟨τ, hτΓ, hτeq⟩ := h.2 σ hσΔ hσΓ
  have hσsub : σ ⊆ τ := fun v hv ↦ by
    have hvmem : ({v} : Finset ι) ∈ Γ ⊓ closedStar Δ σ := by
      refine ⟨hverts v hv, mem_closedStar.mpr ⟨h.1 (hverts v hv), ?_⟩⟩
      rwa [Finset.singleton_union, Finset.insert_eq_of_mem hv]
    rw [hτeq, mem_simplex] at hvmem
    exact hvmem.2 (mem_singleton_self v)
  have hσne : σ.Nonempty := (Δ.isRelLowerSet_faces hσΔ).1
  have hτne : τ.Nonempty := hσne.mono hσsub
  exact hσΓ ((Γ.isRelLowerSet_faces (hτΓ hτne)).2 hσsub hσne)

/-- Every complex is strongly induced in itself. -/
theorem isStronglyInduced_self (Δ : PreAbstractSimplicialComplex ι) : IsStronglyInduced Δ Δ :=
  ⟨le_rfl, fun _ hσ hnot ↦ (hnot hσ).elim⟩

/-- The empty complex `⊥` is strongly induced in every complex. -/
theorem isStronglyInduced_bot (Δ : PreAbstractSimplicialComplex ι) : IsStronglyInduced ⊥ Δ :=
  ⟨bot_le, fun _ _ _ ↦ ⟨∅, fun h ↦ (Finset.not_nonempty_empty h).elim, by simp⟩⟩

/-- Strong inducedness is preserved by injective vertex relabelings. -/
theorem IsStronglyInduced.map {κ : Type*} [DecidableEq κ]
    (h : IsStronglyInduced Γ Δ) {f : ι → κ} (hf : Function.Injective f) :
    IsStronglyInduced (Γ.map f) (Δ.map f) := by
  refine ⟨map_mono_complex f h.1, fun σ' hσ'Δ hσ'Γ ↦ ?_⟩
  obtain ⟨σ, hσΔ, rfl⟩ := mem_map_iff.mp hσ'Δ
  have hσΓ : σ ∉ Γ := fun hmem ↦ hσ'Γ (mem_map_iff.mpr ⟨σ, hmem, rfl⟩)
  obtain ⟨τ, hτΓ, hτeq⟩ := h.2 σ hσΔ hσΓ
  refine ⟨τ.image f, fun hne ↦ mem_map_iff.mpr ⟨τ, hτΓ (Finset.Nonempty.of_image hne), rfl⟩,
    SetLike.ext fun ρ' ↦ ?_⟩
  rw [mem_inf, mem_closedStar, mem_simplex]
  constructor
  · rintro ⟨hρ'Γ, _, hρ'σ⟩
    obtain ⟨ρ, hρΓ, rfl⟩ := mem_map_iff.mp hρ'Γ
    obtain ⟨ω, hωΔ, hωeq⟩ := mem_map_iff.mp hρ'σ
    have hρω : ρ ∪ σ = ω := (Finset.image_inj hf).mp (by rw [Finset.image_union, hωeq])
    have hρmem : ρ ∈ Γ ⊓ closedStar Δ σ :=
      ⟨hρΓ, mem_closedStar.mpr ⟨h.1 hρΓ, hρω ▸ hωΔ⟩⟩
    rw [hτeq, mem_simplex] at hρmem
    exact ⟨hρmem.1.image f, Finset.image_subset_image hρmem.2⟩
  · rintro ⟨hρ'ne, hρ'sub⟩
    obtain ⟨ρ, hρsub, rfl⟩ := Finset.subset_image_iff.mp hρ'sub
    have hρne : ρ.Nonempty := Finset.Nonempty.of_image hρ'ne
    have hρmem : ρ ∈ Γ ⊓ closedStar Δ σ := by
      rw [hτeq, mem_simplex]
      exact ⟨hρne, hρsub⟩
    refine ⟨mem_map_iff.mpr ⟨ρ, hρmem.1, rfl⟩,
      mem_map_iff.mpr ⟨ρ, h.1 hρmem.1, rfl⟩,
      mem_map_iff.mpr ⟨ρ ∪ σ, (mem_closedStar.mp hρmem.2).2, Finset.image_union _ _⟩⟩

/-- If `Γ` is a strongly induced subcomplex of `Δ`, then every missing simplex `σ` of `Δ` that
meets `Γ` in at least two vertices is wholly contained in `Γ` and is a missing simplex of `Γ`. -/
theorem IsStronglyInduced.isMissingSimplex_of_two_le_card_inter
    [DecidablePred fun v : ι ↦ ({v} : Finset ι) ∈ Γ]
    (h : IsStronglyInduced Γ Δ) {σ : Finset ι} (hmiss : IsMissingSimplex Δ σ)
    (hinter : 2 ≤ (σ.filter fun v ↦ ({v} : Finset ι) ∈ Γ).card) :
    IsMissingSimplex Γ σ := by
  have hsub : ∀ v ∈ σ, ({v} : Finset ι) ∈ Γ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hwσ, hwΓ⟩ := hnot
    let σ_out : Finset ι := σ.filter fun v ↦ ({v} : Finset ι) ∉ Γ
    let σ_in : Finset ι := σ.filter fun v ↦ ({v} : Finset ι) ∈ Γ
    have h_in_card : 2 ≤ σ_in.card := hinter
    have h_out_ne : σ_out.Nonempty := ⟨w, mem_filter.mpr ⟨hwσ, hwΓ⟩⟩
    have h_in_ne : σ_in.Nonempty := card_pos.mp (by omega)
    have h_out_ssub : σ_out ⊂ σ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun heq ↦ ?_⟩
      obtain ⟨u, hu⟩ := h_in_ne
      have huσ : u ∈ σ := (mem_filter.mp hu).1
      have huΓ : ({u} : Finset ι) ∈ Γ := (mem_filter.mp hu).2
      rw [← heq] at huσ
      exact (mem_filter.mp huσ).2 huΓ
    have h_out_mem : σ_out ∈ Δ := hmiss.2.2 σ_out h_out_ne h_out_ssub
    have h_out_notΓ : σ_out ∉ Γ := fun hmem ↦
      hwΓ (singleton_mem_of_mem hmem (mem_filter.mpr ⟨hwσ, hwΓ⟩))
    obtain ⟨τ, _, hτeq⟩ := h.2 σ_out h_out_mem h_out_notΓ
    have h_in_sub_τ : σ_in ⊆ τ := fun u hu ↦ by
      have huσ : u ∈ σ := (mem_filter.mp hu).1
      have huΓ : ({u} : Finset ι) ∈ Γ := (mem_filter.mp hu).2
      have hssub : ({u} : Finset ι) ∪ σ_out ⊂ σ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset (singleton_subset_iff.mpr huσ)
          (filter_subset _ _), fun heq ↦ ?_⟩
        obtain ⟨u', hu', hu'ne⟩ := exists_mem_ne (by omega : 1 < σ_in.card) u
        have hu'σ : u' ∈ σ := (mem_filter.mp hu').1
        have hu'Γ : ({u'} : Finset ι) ∈ Γ := (mem_filter.mp hu').2
        rw [← heq] at hu'σ
        rcases mem_union.mp hu'σ with hu'eq | hu'out
        · exact hu'ne (mem_singleton.mp hu'eq)
        · exact (mem_filter.mp hu'out).2 hu'Γ
      have hu_union : ({u} : Finset ι) ∪ σ_out ∈ Δ :=
        hmiss.2.2 _ (Nonempty.mono subset_union_left (singleton_nonempty u)) hssub
      have humem : ({u} : Finset ι) ∈ Γ ⊓ closedStar Δ σ_out :=
        ⟨huΓ, mem_closedStar.mpr ⟨h.1 huΓ, hu_union⟩⟩
      rw [hτeq, mem_simplex] at humem
      exact humem.2 (mem_singleton_self u)
    have h_in_mem : σ_in ∈ Γ ⊓ closedStar Δ σ_out := by
      rw [hτeq, mem_simplex]
      exact ⟨h_in_ne, h_in_sub_τ⟩
    have hunion_eq : σ_in ∪ σ_out = σ := by
      ext x
      simp only [σ_in, σ_out, mem_union, mem_filter]
      tauto
    have hσΔ : σ ∈ Δ := hunion_eq ▸ (mem_closedStar.mp h_in_mem.2).2
    exact hmiss.2.1 hσΔ
  exact h.isInduced.isMissingSimplex_of_subset_vertices hmiss hsub

end StronglyInduced

/-! ### 3. Derived (Barycentric) Subdivision of a Simplicial Pair -/

section DerivedSubcomplex

variable {ι : Type*}

/-- For a subcomplex `Γ ≤ Δ`, the derived (barycentric) subdivision of `Γ` viewed as a
subcomplex of `barycentricSubdivision Δ`: its faces are the nonempty chains of faces of `Δ`
all of whose elements belong to `Γ`. -/
def derivedSubcomplex (Γ Δ : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex (TauCeti.SetLike.Face Δ) where
  faces := {ρ | ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision Δ ∧
    ∀ σ ∈ ρ, σ.val ∈ Γ}
  isRelLowerSet_faces := by
    rintro ρ ⟨hρΔ, hρΓ⟩
    have h := (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision Δ).isRelLowerSet_faces
    exact ⟨h.prop_of_mem hρΔ, fun τ hτρ hτne ↦
      ⟨h.mem_of_le hρΔ hτρ hτne, fun σ hσ ↦ hρΓ σ (hτρ hσ)⟩⟩

/-- Membership characterization for `PreAbstractSimplicialComplex.derivedSubcomplex`. -/
@[simp, grind =]
theorem mem_derivedSubcomplex_iff {Γ Δ : PreAbstractSimplicialComplex ι}
    {ρ : Finset (TauCeti.SetLike.Face Δ)} :
    ρ ∈ derivedSubcomplex Γ Δ ↔
      ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision Δ ∧ ∀ σ ∈ ρ, σ.val ∈ Γ :=
  Iff.rfl

/-- `derivedSubcomplex Γ Δ` is a subcomplex of `barycentricSubdivision Δ`. -/
theorem derivedSubcomplex_le (Γ Δ : PreAbstractSimplicialComplex ι) :
    derivedSubcomplex Γ Δ ≤
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex :=
  fun _ h ↦ h.1

/-- Every subcomplex `Γ ≤ Δ` becomes an **induced** subcomplex after one derived (barycentric)
subdivision: `derivedSubcomplex Γ Δ` is an induced subcomplex of `barycentricSubdivision Δ`. -/
theorem isInduced_derivedSubcomplex (Γ Δ : PreAbstractSimplicialComplex ι) :
    IsInduced (derivedSubcomplex Γ Δ)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex := by
  refine ⟨derivedSubcomplex_le Γ Δ, fun ρ hρΔ hverts ↦ ⟨hρΔ, fun σ hσρ ↦ ?_⟩⟩
  have hsing := (mem_derivedSubcomplex_iff.mp (hverts σ hσρ)).2
  exact hsing σ (mem_singleton_self σ)

/-- For `Γ ≤ Δ`, `derivedSubcomplex Γ Δ` is canonically simplicially isomorphic to
`barycentricSubdivision Γ` via the face inclusion `Face Γ ↪ Face Δ`. -/
def derivedSubcomplexEquiv [DecidableEq ι] {Γ Δ : PreAbstractSimplicialComplex ι} (h : Γ ≤ Δ) :
    SimplicialEquiv
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Γ).toPreAbstractSimplicialComplex
      (derivedSubcomplex Γ Δ).vertexComplex.toPreAbstractSimplicialComplex := by
  let f : TauCeti.SetLike.Face Γ ≃ (derivedSubcomplex Γ Δ).vertices :=
    { toFun := fun σ ↦ ⟨⟨σ.val, h σ.property⟩, by
        change ({⟨σ.val, h σ.property⟩} : Finset (TauCeti.SetLike.Face Δ)) ∈ derivedSubcomplex Γ Δ
        rw [mem_derivedSubcomplex_iff]
        refine ⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision Δ).singleton_mem _, ?_⟩
        intro τ hτ
        rw [mem_singleton.mp hτ]
        exact σ.property⟩
      invFun := fun σ ↦ ⟨σ.val.val, by
        have hmem : ({σ.val} : Finset (TauCeti.SetLike.Face Δ)) ∈ derivedSubcomplex Γ Δ :=
            σ.property
        exact (mem_derivedSubcomplex_iff.mp hmem).2 σ.val (mem_singleton_self σ.val)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  refine ⟨f, fun ρ ↦ ?_⟩
  rw [Finset.map_eq_image]
  change (ρ.image f).image Subtype.val ∈ derivedSubcomplex Γ Δ ↔
    ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision Γ
  rw [mem_derivedSubcomplex_iff,
    TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff',
    TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
  constructor
  · rintro ⟨⟨hρne, hchain⟩, _⟩
    refine ⟨Finset.Nonempty.of_image (Finset.Nonempty.of_image hρne), fun a ha b hb ↦ ?_⟩
    exact hchain _ (mem_image_of_mem _ (mem_image_of_mem _ ha)) _
      (mem_image_of_mem _ (mem_image_of_mem _ hb))
  · rintro ⟨hρne, hchain⟩
    refine ⟨⟨(hρne.image _).image _, ?_⟩, ?_⟩
    · intro σ hσ τ hτ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hσ
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hτ
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact hchain a ha b hb
    · intro σ hσ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hσ
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact a.property

end DerivedSubcomplex

/-! ### 4. Biased Derived Subdivision of a Simplicial Pair -/

section BiasedDerived

variable {ι : Type*}

/-- The **biased derived subdivision** of a simplicial pair `Γ ≤ Δ` on the disjoint vertex type
`ι ⊕ Finset ι`, where `Sum.inl v` represents a vertex `v` of `Γ` and `Sum.inr σ` represents the
barycenter of a face `σ ∈ Δ \ Γ`. -/
def biasedDerivedSubdivision (Γ Δ : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex (ι ⊕ Finset ι) where
  faces := {s | s.Nonempty ∧
    ((s.preimage Sum.inl Sum.inl_injective.injOn).Nonempty →
      s.preimage Sum.inl Sum.inl_injective.injOn ∈ Γ) ∧
    (∀ τ ∈ s.preimage Sum.inr Sum.inr_injective.injOn, τ ∈ Δ ∧ τ ∉ Γ) ∧
    (∀ a ∈ s.preimage Sum.inr Sum.inr_injective.injOn,
      ∀ b ∈ s.preimage Sum.inr Sum.inr_injective.injOn, a ⊆ b ∨ b ⊆ a) ∧
    (∀ τ ∈ s.preimage Sum.inr Sum.inr_injective.injOn,
      s.preimage Sum.inl Sum.inl_injective.injOn ⊆ τ)}
  isRelLowerSet_faces := by
    rintro s ⟨hsne, hsL, hsR, hchain, hsub⟩
    refine ⟨hsne, fun {t} hts htne ↦ ?_⟩
    have hpreL : t.preimage Sum.inl Sum.inl_injective.injOn ⊆
        s.preimage Sum.inl Sum.inl_injective.injOn :=
      fun x hx ↦ mem_preimage.mpr (hts (mem_preimage.mp hx))
    have hpreR : t.preimage Sum.inr Sum.inr_injective.injOn ⊆
        s.preimage Sum.inr Sum.inr_injective.injOn :=
      fun x hx ↦ mem_preimage.mpr (hts (mem_preimage.mp hx))
    refine ⟨htne, ?_, fun τ hτ ↦ hsR τ (hpreR hτ),
      fun a ha b hb ↦ hchain a (hpreR ha) b (hpreR hb),
      fun τ hτ ↦ hpreL.trans (hsub τ (hpreR hτ))⟩
    intro htLne
    exact (Γ.isRelLowerSet_faces (hsL (htLne.mono hpreL))).2 hpreL htLne

/-- Membership characterization for `PreAbstractSimplicialComplex.biasedDerivedSubdivision`. -/
@[simp, grind =]
theorem mem_biasedDerivedSubdivision_iff {Γ Δ : PreAbstractSimplicialComplex ι}
    {s : Finset (ι ⊕ Finset ι)} :
    s ∈ biasedDerivedSubdivision Γ Δ ↔
      s.Nonempty ∧
      ((s.preimage Sum.inl Sum.inl_injective.injOn).Nonempty →
        s.preimage Sum.inl Sum.inl_injective.injOn ∈ Γ) ∧
      (∀ τ ∈ s.preimage Sum.inr Sum.inr_injective.injOn, τ ∈ Δ ∧ τ ∉ Γ) ∧
      (∀ a ∈ s.preimage Sum.inr Sum.inr_injective.injOn,
        ∀ b ∈ s.preimage Sum.inr Sum.inr_injective.injOn, a ⊆ b ∨ b ⊆ a) ∧
      (∀ τ ∈ s.preimage Sum.inr Sum.inr_injective.injOn,
        s.preimage Sum.inl Sum.inl_injective.injOn ⊆ τ) :=
  Iff.rfl

/-- `Γ` embedded on the left summand (`Γ.map Sum.inl`) is a subcomplex of
`biasedDerivedSubdivision Γ Δ`. -/
theorem map_inl_le_biasedDerivedSubdivision [DecidableEq ι]
    (Γ Δ : PreAbstractSimplicialComplex ι) :
    Γ.map (Sum.inl : ι → ι ⊕ Finset ι) ≤ biasedDerivedSubdivision Γ Δ := by
  intro s hs
  obtain ⟨σ, hσΓ, rfl⟩ := mem_map_iff.mp hs
  have hpreL : (σ.image (Sum.inl : ι → ι ⊕ Finset ι)).preimage Sum.inl Sum.inl_injective.injOn =
      σ := by ext v; simp
  have hpreR : (σ.image (Sum.inl : ι → ι ⊕ Finset ι)).preimage Sum.inr Sum.inr_injective.injOn =
      ∅ := by ext τ; simp
  change σ.image Sum.inl ∈ biasedDerivedSubdivision Γ Δ
  rw [mem_biasedDerivedSubdivision_iff, hpreL, hpreR]
  exact ⟨(Γ.isRelLowerSet_faces hσΓ).1.image _, fun _ ↦ hσΓ, by simp, by simp, by simp⟩

/-- A face `s` of `biasedDerivedSubdivision Γ Δ` lies in `Γ.map Sum.inl` iff its right
projection `s.preimage Sum.inr` is empty. -/
theorem mem_map_inl_iff_preimage_inr_eq_empty [DecidableEq ι]
    {Γ Δ : PreAbstractSimplicialComplex ι}
    {s : Finset (ι ⊕ Finset ι)} (hs : s ∈ biasedDerivedSubdivision Γ Δ) :
    s ∈ Γ.map (Sum.inl : ι → ι ⊕ Finset ι) ↔
      s.preimage Sum.inr Sum.inr_injective.injOn = ∅ := by
  obtain ⟨hsne, hsL, -, -, -⟩ := mem_biasedDerivedSubdivision_iff.mp hs
  constructor
  · intro hmem
    obtain ⟨σ, _, rfl⟩ := mem_map_iff.mp hmem
    ext τ; simp
  · intro hRempty
    have hsEq : s = (s.preimage Sum.inl Sum.inl_injective.injOn).image Sum.inl := by
      ext x
      cases x with
      | inl v => simp
      | inr τ =>
        simp only [mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        intro hmem
        have : τ ∈ s.preimage Sum.inr Sum.inr_injective.injOn := mem_preimage.mpr hmem
        rw [hRempty] at this
        exact notMem_empty τ this
    have hLne : (s.preimage Sum.inl Sum.inl_injective.injOn).Nonempty := by
      obtain ⟨x, hx⟩ := hsne
      rw [hsEq] at hx
      obtain ⟨v, hv, _⟩ := mem_image.mp hx
      exact ⟨v, hv⟩
    exact mem_map_iff.mpr ⟨s.preimage Sum.inl Sum.inl_injective.injOn, hsL hLne, hsEq.symm⟩

/-- If `Γ` is an induced subcomplex of `Δ`, then `Γ.map Sum.inl` is a **strongly induced**
subcomplex of the biased derived subdivision `biasedDerivedSubdivision Γ Δ`. -/
theorem isStronglyInduced_biasedDerivedSubdivision [DecidableEq ι]
    {Γ Δ : PreAbstractSimplicialComplex ι} (h : IsInduced Γ Δ) :
    IsStronglyInduced (Γ.map (Sum.inl : ι → ι ⊕ Finset ι)) (biasedDerivedSubdivision Γ Δ) := by
  classical
  refine ⟨map_inl_le_biasedDerivedSubdivision Γ Δ, fun s hsΔ hsΓ ↦ ?_⟩
  obtain ⟨hsne, hsL, hsR, hchain, hsub⟩ := mem_biasedDerivedSubdivision_iff.mp hsΔ
  let sR := s.preimage Sum.inr Sum.inr_injective.injOn
  have hsRne : sR.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hsΓ ((mem_map_inl_iff_preimage_inr_eq_empty hsΔ).mpr hempty)
  obtain ⟨σ₁, hσ₁sR, hσ₁min⟩ := sR.exists_min_image Finset.card hsRne
  have hσ₁le : ∀ τ ∈ sR, σ₁ ⊆ τ := fun τ hτ ↦ by
    rcases hchain σ₁ hσ₁sR τ hτ with hle | hge
    · exact hle
    · exact (Finset.eq_of_subset_of_card_le hge (hσ₁min τ hτ)).symm.subset
  have hσ₁Δ : σ₁ ∈ Δ := (hsR σ₁ hσ₁sR).1
  let τ₀ : Finset ι := σ₁.filter fun v ↦ ({v} : Finset ι) ∈ Γ
  refine ⟨τ₀.image Sum.inl, ?_, SetLike.ext fun ρ ↦ ?_⟩
  · intro hne
    have hτ₀ne : τ₀.Nonempty := Finset.Nonempty.of_image hne
    exact mem_map_iff.mpr ⟨τ₀, h.filter_mem_of_nonempty hσ₁Δ hτ₀ne, rfl⟩
  · rw [mem_inf, mem_closedStar, mem_simplex]
    constructor
    · rintro ⟨hρΓ, _, hρs⟩
      obtain ⟨ω, hωΓ, rfl⟩ := mem_map_iff.mp hρΓ
      refine ⟨(Γ.isRelLowerSet_faces hωΓ).1.image _, Finset.image_subset_image fun v hv ↦ ?_⟩
      refine mem_filter.mpr ⟨?_, singleton_mem_of_mem hωΓ hv⟩
      have hρs_sub := (mem_biasedDerivedSubdivision_iff.mp hρs).2.2.2.2
      have hσ₁in : σ₁ ∈ (ω.image Sum.inl ∪ s).preimage Sum.inr Sum.inr_injective.injOn :=
        mem_preimage.mpr (mem_union_right _ (mem_preimage.mp hσ₁sR))
      have hvin : v ∈ (ω.image Sum.inl ∪ s).preimage Sum.inl Sum.inl_injective.injOn :=
        mem_preimage.mpr (mem_union_left _ (mem_image_of_mem _ hv))
      exact hρs_sub σ₁ hσ₁in hvin
    · rintro ⟨hρne, hρsub⟩
      obtain ⟨ω, hωsub, rfl⟩ := Finset.subset_image_iff.mp hρsub
      have hωne : ω.Nonempty := Finset.Nonempty.of_image hρne
      have hωΓ : ω ∈ Γ := by
        have hτ₀ne : τ₀.Nonempty := hωne.mono hωsub
        exact (Γ.isRelLowerSet_faces (h.filter_mem_of_nonempty hσ₁Δ hτ₀ne)).2 hωsub hωne
      have hωmap : ω.image Sum.inl ∈ Γ.map (Sum.inl : ι → ι ⊕ Finset ι) :=
        mem_map_iff.mpr ⟨ω, hωΓ, rfl⟩
      refine ⟨hωmap, map_inl_le_biasedDerivedSubdivision Γ Δ hωmap, ?_⟩
      have hpreL : (ω.image Sum.inl ∪ s).preimage Sum.inl Sum.inl_injective.injOn =
          ω ∪ s.preimage Sum.inl Sum.inl_injective.injOn := by
        ext v; simp
      have hpreR : (ω.image Sum.inl ∪ s).preimage Sum.inr Sum.inr_injective.injOn = sR := by
        ext τ; simp [sR]
      rw [mem_biasedDerivedSubdivision_iff, hpreL, hpreR]
      refine ⟨hρne.mono subset_union_left, ?_, hsR, hchain, ?_⟩
      · intro hne
        have h_in_τ₀ : ω ∪ s.preimage Sum.inl Sum.inl_injective.injOn ⊆ τ₀ := by
          intro v hv
          rcases mem_union.mp hv with hvω | hvsL
          · exact hωsub hvω
          · refine mem_filter.mpr ⟨hsub σ₁ hσ₁sR hvsL, ?_⟩
            exact singleton_mem_of_mem (hsL ⟨v, hvsL⟩) hvsL
        exact (Γ.isRelLowerSet_faces (h.filter_mem_of_nonempty hσ₁Δ (hne.mono h_in_τ₀))).2
          h_in_τ₀ hne
      · intro τ hτ
        exact union_subset (hωsub.trans ((filter_subset _ _).trans (hσ₁le τ hτ))) (hsub τ hτ)

/-- Finiteness of faces is preserved by `biasedDerivedSubdivision`. -/
theorem finite_faces_biasedDerivedSubdivision {Γ Δ : PreAbstractSimplicialComplex ι}
    (hΓ : Γ.faces.Finite) (hΔ : Δ.faces.Finite) :
    (biasedDerivedSubdivision Γ Δ).faces.Finite := by
  have hV : (biasedDerivedSubdivision Γ Δ).vertices.Finite := by
    have hVΓ : Γ.vertices.Finite := isFinite_iff_faces_finite.mpr hΓ
    have hsub : (biasedDerivedSubdivision Γ Δ).vertices ⊆
        (Sum.inl '' Γ.vertices) ∪ (Sum.inr '' Δ.faces) := by
      intro x hx
      rw [mem_vertices, mem_biasedDerivedSubdivision_iff] at hx
      cases x with
      | inl v =>
        refine Or.inl ⟨v, ?_, rfl⟩
        have hpre : ({Sum.inl v} : Finset (ι ⊕ Finset ι)).preimage Sum.inl
            Sum.inl_injective.injOn = {v} := by ext w; simp
        have := hx.2.1 (by rw [hpre]; exact singleton_nonempty v)
        rwa [hpre] at this
      | inr τ =>
        refine Or.inr ⟨τ, ?_, rfl⟩
        have hpre : ({Sum.inr τ} : Finset (ι ⊕ Finset ι)).preimage Sum.inr
            Sum.inr_injective.injOn = {τ} := by ext w; simp
        exact (hx.2.2.1 τ (by rw [hpre]; exact mem_singleton_self τ)).1
    exact ((hVΓ.image _).union (hΔ.image _)).subset hsub
  exact isFinite_iff_faces_finite.mp hV

/-! ### 5. Equivalence with Iterated Stellar Subdivisions and Sphere-Link Preservation -/

/-- General intermediate complex obtained from `Δ.map Sum.inl` by starring an upward-closed
family `U` of faces of `Δ`. -/
private def biasedUpper (Δ : PreAbstractSimplicialComplex ι) (U : Set (Finset ι)) :
    PreAbstractSimplicialComplex (ι ⊕ Finset ι) where
  faces := {s | s.Nonempty ∧
    (∀ τ ∈ s.preimage Sum.inr Sum.inr_injective.injOn, τ ∈ Δ ∧ τ ∈ U) ∧
    (∀ a ∈ s.preimage Sum.inr Sum.inr_injective.injOn,
      ∀ b ∈ s.preimage Sum.inr Sum.inr_injective.injOn, a ⊆ b ∨ b ⊆ a) ∧
    (∀ τ ∈ s.preimage Sum.inr Sum.inr_injective.injOn,
      s.preimage Sum.inl Sum.inl_injective.injOn ⊆ τ) ∧
    ((s.preimage Sum.inl Sum.inl_injective.injOn).Nonempty →
      s.preimage Sum.inl Sum.inl_injective.injOn ∈ Δ ∧
      ∀ σ ∈ U, ¬ σ ⊆ s.preimage Sum.inl Sum.inl_injective.injOn)}
  isRelLowerSet_faces := by
    rintro s ⟨hsne, hsR, hchain, hsub, hsL⟩
    refine ⟨hsne, fun {t} hts htne ↦ ?_⟩
    have hpreL : t.preimage Sum.inl Sum.inl_injective.injOn ⊆
        s.preimage Sum.inl Sum.inl_injective.injOn :=
      fun x hx ↦ mem_preimage.mpr (hts (mem_preimage.mp hx))
    have hpreR : t.preimage Sum.inr Sum.inr_injective.injOn ⊆
        s.preimage Sum.inr Sum.inr_injective.injOn :=
      fun x hx ↦ mem_preimage.mpr (hts (mem_preimage.mp hx))
    refine ⟨htne, fun τ hτ ↦ hsR τ (hpreR hτ),
      fun a ha b hb ↦ hchain a (hpreR ha) b (hpreR hb),
      fun τ hτ ↦ hpreL.trans (hsub τ (hpreR hτ)), fun htLne ↦ ?_⟩
    obtain ⟨hsLΔ, hsLnot⟩ := hsL (htLne.mono hpreL)
    exact ⟨(Δ.isRelLowerSet_faces hsLΔ).2 hpreL htLne,
      fun σ hσ hsub' ↦ hsLnot σ hσ (hsub'.trans hpreL)⟩

private lemma biasedUpper_empty [DecidableEq ι] (Δ : PreAbstractSimplicialComplex ι) :
    biasedUpper Δ ∅ = Δ.map (Sum.inl : ι → ι ⊕ Finset ι) := by
  refine SetLike.ext fun s ↦ ?_
  change (s.Nonempty ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨hsne, hsR, -, -, hsL⟩
    have hRempty : s.preimage Sum.inr Sum.inr_injective.injOn = ∅ := by
      ext τ; simp only [Finset.notMem_empty, iff_false]; intro hτ; exact (hsR τ hτ).2
    have hsEq : s = (s.preimage Sum.inl Sum.inl_injective.injOn).image Sum.inl := by
      ext x
      cases x with
      | inl v => simp
      | inr τ =>
        simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        intro hmem
        have : τ ∈ s.preimage Sum.inr Sum.inr_injective.injOn := mem_preimage.mpr hmem
        rw [hRempty] at this
        exact Finset.notMem_empty τ this
    have hLne : (s.preimage Sum.inl Sum.inl_injective.injOn).Nonempty := by
      obtain ⟨x, hx⟩ := hsne; rw [hsEq] at hx
      obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx; exact ⟨v, hv⟩
    exact mem_map_iff.mpr ⟨_, (hsL hLne).1, hsEq.symm⟩
  · intro hs
    obtain ⟨σ, hσΔ, rfl⟩ := mem_map_iff.mp hs
    have hpreL : (σ.image (Sum.inl : ι → ι ⊕ Finset ι)).preimage Sum.inl Sum.inl_injective.injOn =
        σ := by ext v; simp
    have hpreR : (σ.image (Sum.inl : ι → ι ⊕ Finset ι)).preimage Sum.inr Sum.inr_injective.injOn =
        ∅ := by ext τ; simp
    rw [hpreL, hpreR]
    exact ⟨(Δ.isRelLowerSet_faces hσΔ).1.image _, by simp, by simp, by simp,
      fun _ ↦ ⟨hσΔ, by simp⟩⟩

private lemma biasedUpper_diff {Γ Δ : PreAbstractSimplicialComplex ι} (h : Γ ≤ Δ) :
    biasedUpper Δ {σ | σ ∈ Δ ∧ σ ∉ Γ} = biasedDerivedSubdivision Γ Δ := by
  refine SetLike.ext fun s ↦ ?_
  change (s.Nonempty ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  rw [mem_biasedDerivedSubdivision_iff]
  constructor
  · rintro ⟨hsne, hsR, hchain, hsub, hsL⟩
    refine ⟨hsne, fun hLne ↦ ?_, fun τ hτ ↦ (hsR τ hτ).2, hchain, hsub⟩
    by_contra hnotΓ
    exact (hsL hLne).2 _ ⟨(hsL hLne).1, hnotΓ⟩ Finset.Subset.rfl
  · rintro ⟨hsne, hsL, hsR, hchain, hsub⟩
    refine ⟨hsne, fun τ hτ ↦ ⟨(hsR τ hτ).1, hsR τ hτ⟩, hchain, hsub, fun hLne ↦ ?_⟩
    refine ⟨h (hsL hLne), fun σ ⟨hσΔ, hσnotΓ⟩ hsub' ↦ ?_⟩
    exact hσnotΓ ((Γ.isRelLowerSet_faces (hsL hLne)).2 hsub' (Δ.isRelLowerSet_faces hσΔ).1)

/-- Adding a maximal face `σ₀ ∈ Δ \ U` to an upward-closed subset `U ⊆ Δ.faces` is **literally**
one stellar subdivision of `biasedUpper Δ U` at `σ₀.image Sum.inl` using the fresh vertex
`Sum.inr σ₀`. -/
private lemma stellarSubdivision_biasedUpper_eq [DecidableEq ι]
    {Δ : PreAbstractSimplicialComplex ι} {U : Set (Finset ι)}
    (hUp : ∀ σ ∈ U, ∀ τ ∈ Δ, σ ⊆ τ → τ ∈ U)
    {σ₀ : Finset ι} (hσ₀Δ : σ₀ ∈ Δ) (hσ₀notU : σ₀ ∉ U)
    (hmax : ∀ τ ∈ Δ, σ₀ ⊂ τ → τ ∈ U) :
    PreAbstractSimplicialComplex.stellarSubdivision (biasedUpper Δ U) (σ₀.image Sum.inl)
        (Sum.inr σ₀) =
      biasedUpper Δ (insert σ₀ U) := by
  have hσ₀ne : σ₀.Nonempty := (Δ.isRelLowerSet_faces hσ₀Δ).1
  refine SetLike.ext fun s ↦ ?_
  by_cases hv : Sum.inr σ₀ ∈ s
  · have hv_not : Sum.inr σ₀ ∉ s.erase (Sum.inr σ₀) := notMem_erase _ _
    have hs_eq : s = insert (Sum.inr σ₀) (s.erase (Sum.inr σ₀)) := (insert_erase hv).symm
    conv_lhs => rw [hs_eq]
    rw [insert_mem_stellarSubdivision_iff hv_not]
    let t := s.erase (Sum.inr σ₀)
    have htL : t.preimage Sum.inl Sum.inl_injective.injOn =
        s.preimage Sum.inl Sum.inl_injective.injOn := by ext v; simp [t]
    have htR : t.preimage Sum.inr Sum.inr_injective.injOn =
        (s.preimage Sum.inr Sum.inr_injective.injOn).erase σ₀ := by ext τ; simp [t]
    have hunionL : (t ∪ σ₀.image Sum.inl).preimage Sum.inl Sum.inl_injective.injOn =
        s.preimage Sum.inl Sum.inl_injective.injOn ∪ σ₀ := by ext v; simp [t]
    have hunionR : (t ∪ σ₀.image Sum.inl).preimage Sum.inr Sum.inr_injective.injOn =
        (s.preimage Sum.inr Sum.inr_injective.injOn).erase σ₀ := by ext τ; simp [t]
    have hnot_sub_iff :
        ¬ σ₀.image Sum.inl ⊆ t ↔ ¬ σ₀ ⊆ s.preimage Sum.inl Sum.inl_injective.injOn := by
      rw [← htL]
      constructor
      · intro h hsub
        apply h
        intro x hx
        obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hx
        exact mem_preimage.mp (hsub hv')
      · intro h hsub
        apply h
        intro v hv'
        exact mem_preimage.mpr (hsub (mem_image_of_mem _ hv'))
    rw [hnot_sub_iff]
    change (¬ σ₀ ⊆ s.preimage Sum.inl Sum.inl_injective.injOn ∧
      ((t ∪ σ₀.image Sum.inl).Nonempty ∧ _ ∧ _ ∧ _ ∧ _)) ↔
      (s.Nonempty ∧ _ ∧ _ ∧ _ ∧ _)
    rw [hunionL, hunionR]
    constructor
    · rintro ⟨hnotσ₀, -, hR, hchain, hsub, hL⟩
      have hLne : (s.preimage Sum.inl Sum.inl_injective.injOn ∪ σ₀).Nonempty :=
        hσ₀ne.mono subset_union_right
      obtain ⟨hLΔ, hLnotU⟩ := hL hLne
      have hσ₀_le_R : ∀ τ ∈ s.preimage Sum.inr Sum.inr_injective.injOn, σ₀ ⊆ τ := by
        intro τ hτ
        by_cases hτeq : τ = σ₀
        · exact hτeq ▸ Finset.Subset.rfl
        · exact subset_union_right.trans (hsub τ (mem_erase.mpr ⟨hτeq, hτ⟩))
      refine ⟨⟨Sum.inr σ₀, hv⟩, ?_, ?_, ?_, ?_⟩
      · intro τ hτ
        by_cases hτeq : τ = σ₀
        · subst hτeq; exact ⟨hσ₀Δ, Or.inl rfl⟩
        · have hmem := hR τ (mem_erase.mpr ⟨hτeq, hτ⟩)
          exact ⟨hmem.1, Or.inr hmem.2⟩
      · intro a ha b hb
        by_cases haeq : a = σ₀
        · exact Or.inl (haeq ▸ hσ₀_le_R b hb)
        · by_cases hbeq : b = σ₀
          · exact Or.inr (hbeq ▸ hσ₀_le_R a ha)
          · exact hchain a (mem_erase.mpr ⟨haeq, ha⟩) b (mem_erase.mpr ⟨hbeq, hb⟩)
      · intro τ hτ
        by_cases hτeq : τ = σ₀
        · have heq : s.preimage Sum.inl Sum.inl_injective.injOn ∪ σ₀ = σ₀ := by
            by_contra hne
            have hssub : σ₀ ⊂ s.preimage Sum.inl Sum.inl_injective.injOn ∪ σ₀ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, fun h' ↦ hne h'.symm⟩
            have hmemU : s.preimage Sum.inl Sum.inl_injective.injOn ∪ σ₀ ∈ U := hmax _ hLΔ hssub
            exact hLnotU _ hmemU Finset.Subset.rfl
          rw [hτeq, ← heq]
          exact subset_union_left
        · exact subset_union_left.trans (hsub τ (mem_erase.mpr ⟨hτeq, hτ⟩))
      · intro hsLne
        refine ⟨(Δ.isRelLowerSet_faces hLΔ).2 subset_union_left hsLne, ?_⟩
        rintro σ (rfl | hσU) hσsub
        · exact hnotσ₀ hσsub
        · exact hLnotU σ hσU (hσsub.trans subset_union_left)
    · rintro ⟨-, hR, hchain, hsub, hL⟩
      have hσ₀sR : σ₀ ∈ s.preimage Sum.inr Sum.inr_injective.injOn := mem_preimage.mpr hv
      have hsL_sub_σ₀ : s.preimage Sum.inl Sum.inl_injective.injOn ⊆ σ₀ := hsub σ₀ hσ₀sR
      have hnotσ₀ : ¬ σ₀ ⊆ s.preimage Sum.inl Sum.inl_injective.injOn := by
        intro hsub'
        have hsLne : (s.preimage Sum.inl Sum.inl_injective.injOn).Nonempty := hσ₀ne.mono hsub'
        exact (hL hsLne).2 σ₀ (Or.inl rfl) hsub'
      have hunion_eq : s.preimage Sum.inl Sum.inl_injective.injOn ∪ σ₀ = σ₀ :=
        union_eq_right.mpr hsL_sub_σ₀
      refine ⟨hnotσ₀, (hσ₀ne.image Sum.inl).mono subset_union_right, ?_, ?_, ?_, ?_⟩
      · intro τ hτ
        obtain ⟨hτne, hτsR⟩ := mem_erase.mp hτ
        obtain ⟨hτΔ, hτmem⟩ := hR τ hτsR
        exact ⟨hτΔ, hτmem.resolve_left hτne⟩
      · intro a ha b hb
        exact hchain a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      · intro τ hτ
        rw [hunion_eq]
        obtain ⟨hτne, hτsR⟩ := mem_erase.mp hτ
        rcases hchain σ₀ hσ₀sR τ hτsR with hle | hge
        · exact hle
        · have hτU : τ ∈ U := (hR τ hτsR).2.resolve_left hτne
          exact (hσ₀notU (hUp τ hτU σ₀ hσ₀Δ hge)).elim
      · intro _
        rw [hunion_eq]
        exact ⟨hσ₀Δ, fun σ hσU hsub' ↦ hσ₀notU (hUp σ hσU σ₀ hσ₀Δ hsub')⟩
  · rw [mem_stellarSubdivision_iff_of_notMem hv]
    have hnot_sub_iff :
        ¬ σ₀.image Sum.inl ⊆ s ↔ ¬ σ₀ ⊆ s.preimage Sum.inl Sum.inl_injective.injOn := by
      constructor
      · intro h hsub
        apply h
        intro x hx
        obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hx
        exact mem_preimage.mp (hsub hv')
      · intro h hsub
        apply h
        intro v hv'
        exact mem_preimage.mpr (hsub (mem_image_of_mem _ hv'))
    rw [hnot_sub_iff]
    change ((s.Nonempty ∧ _ ∧ _ ∧ _ ∧ _) ∧ ¬ σ₀ ⊆ s.preimage Sum.inl Sum.inl_injective.injOn) ↔
      (s.Nonempty ∧ _ ∧ _ ∧ _ ∧ _)
    constructor
    · rintro ⟨⟨hsne, hR, hchain, hsub, hL⟩, hnotσ₀⟩
      refine ⟨hsne, fun τ hτ ↦ ⟨(hR τ hτ).1, Or.inr (hR τ hτ).2⟩, hchain, hsub, fun hsLne ↦ ?_⟩
      refine ⟨(hL hsLne).1, ?_⟩
      rintro σ (rfl | hσU) hsub'
      · exact hnotσ₀ hsub'
      · exact (hL hsLne).2 σ hσU hsub'
    · rintro ⟨hsne, hR, hchain, hsub, hL⟩
      have hnotσ₀ : ¬ σ₀ ⊆ s.preimage Sum.inl Sum.inl_injective.injOn := fun hsub' ↦
        (hL (hσ₀ne.mono hsub')).2 σ₀ (Or.inl rfl) hsub'
      refine ⟨⟨hsne, fun τ hτ ↦ ?_, hchain, hsub, fun hsLne ↦
        ⟨(hL hsLne).1, fun σ hσU ↦ (hL hsLne).2 σ (Or.inr hσU)⟩⟩, hnotσ₀⟩
      have hτne : τ ≠ σ₀ := fun heq ↦ hv (heq ▸ mem_preimage.mp hτ)
      exact ⟨(hR τ hτ).1, (hR τ hτ).2.resolve_left hτne⟩

/-- An old surviving vertex `w ≠ v` whose link in `K` is a combinatorial `n`-sphere retains a
combinatorial `n`-sphere link in `stellarSubdivision K σ v` whenever `v` is fresh in `K`. -/
theorem IsCombinatorialSphere.link_stellarSubdivision_old [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v w : ι} {n : ℕ}
    (hv : ({v} : Finset ι) ∉ K) (hwv : w ≠ v)
    (hw : ({w} : Finset ι) ∈ PreAbstractSimplicialComplex.stellarSubdivision K σ v)
    (hs : IsCombinatorialSphere (link K {w}) n) :
    IsCombinatorialSphere
      (link (PreAbstractSimplicialComplex.stellarSubdivision K σ v) {w}) n := by
  have hvw : v ∉ ({w} : Finset ι) := by simpa [eq_comm] using hwv
  obtain ⟨-, havoid⟩ := (mem_stellarSubdivision_iff_of_notMem hvw).mp hw
  have hvlink : ({v} : Finset ι) ∉ link K {w} := fun hmem ↦ hv (link_le hmem)
  have heq := stellarEquivalent_link_stellarSubdivision_of_notMem hvlink hvw
    (Finset.sdiff_nonempty.mpr havoid)
  exact hs.of_stellarEquivalentUpToRelabeling heq.symm.stellarEquivalentUpToRelabeling

/-- If `σ ∈ K` contains a vertex `u` whose link `link K {u}` is a combinatorial `n`-sphere and
`v` is fresh in `K`, then the new vertex `v` of `stellarSubdivision K σ v` also has a
combinatorial `n`-sphere link. -/
theorem IsCombinatorialSphere.link_stellarSubdivision_new [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v u : ι} {n : ℕ}
    (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K) (huσ : u ∈ σ)
    (hu : IsCombinatorialSphere (link K {u}) n) :
    IsCombinatorialSphere
      (link (PreAbstractSimplicialComplex.stellarSubdivision K σ v) {v}) n := by
  rw [link_stellarSubdivision_singleton hv]
  by_cases hcard1 : σ.card = 1
  · have hσ_eq : σ = {u} := Finset.card_eq_one.mp hcard1 |>.elim fun a ha ↦ by
      rw [ha] at huσ ⊢; rw [mem_singleton.mp huσ]
    rw [hσ_eq]
    have hlink_eq : closedStar K {u} ⊓ deletion K {u} = link K {u} := by
      refine SetLike.ext fun ρ ↦ ?_
      rw [mem_inf, mem_closedStar, mem_deletion, mem_link, Finset.singleton_subset_iff,
        Finset.disjoint_singleton_right]
      tauto
    rwa [hlink_eq]
  · have hσne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
    have hcard_ge2 : 2 ≤ σ.card := by
      have : 1 ≤ σ.card := Finset.card_pos.mpr hσne
      omega
    let τ := σ.erase u
    have hτne : τ.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem huσ]
      omega)
    have huτ : u ∉ τ := Finset.notMem_erase u σ
    have hτu_eq : τ ∪ {u} = σ := by
      rw [Finset.union_singleton, Finset.insert_erase huσ]
    have hτ_link : τ ∈ link K {u} :=
      mem_link.mpr ⟨(K.isRelLowerSet_faces hσ).2 (Finset.erase_subset u σ) hτne,
        Finset.disjoint_singleton_right.mpr huτ, hτu_eq ▸ hσ⟩
    have hlink_eq : link K σ = link (link K {u}) τ := by
      rw [link_link (Finset.disjoint_singleton_left.mpr huτ), Finset.singleton_union,
        Finset.insert_erase huσ]
    have hτcard_le : τ.card ≤ n + 1 := hu.isPure.card_le hτ_link
    by_cases htop : τ.card = n + 1
    · have hlink_bot : link K σ = ⊥ := by
        rw [hlink_eq]
        exact (hu.isPure.link_eq_bot_iff hτ_link).mpr htop
      have hbd_eq : closedStar K σ ⊓ deletion K σ = simplexBoundary σ := by
        refine SetLike.ext fun ρ ↦ ?_
        rw [mem_inf, mem_closedStar, mem_deletion, mem_simplexBoundary]
        constructor
        · rintro ⟨⟨hρK, hρσ⟩, -, hnotσ⟩
          have hρne : ρ.Nonempty := (K.isRelLowerSet_faces hρK).1
          have hsub : ρ ⊆ σ := by
            by_contra hnot_sub
            have hsne : (ρ \ σ).Nonempty := Finset.sdiff_nonempty.mpr hnot_sub
            have hmem : ρ \ σ ∈ link K σ := by
              refine mem_link.mpr ⟨(K.isRelLowerSet_faces hρK).2 sdiff_subset hsne,
                sdiff_disjoint, ?_⟩
              have heq : (ρ \ σ) ∪ σ = ρ ∪ σ := sdiff_union_self_eq_union
              rwa [heq]
            rw [hlink_bot] at hmem
            exact hmem
          exact ⟨hρne, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnotσ (h ▸ Subset.rfl)⟩⟩
        · rintro ⟨hρne, hρssub⟩
          have hρK : ρ ∈ K := (K.isRelLowerSet_faces hσ).2 hρssub.1 hρne
          refine ⟨⟨hρK, ?_⟩, ⟨hρK, hρssub.2⟩⟩
          rwa [Finset.union_eq_right.mpr hρssub.1]
      rw [hbd_eq]
      exact isCombinatorialSphere_simplexBoundary (by
        rw [Finset.card_erase_of_mem huσ] at htop; omega)
    · have hτcard_lt : τ.card ≤ n := by omega
      have hlink_sph : IsCombinatorialSphere (link K σ) (n - τ.card) := by
        rw [hlink_eq]
        exact hu.link_isCombinatorialSphere hτ_link hτcard_lt
      have hbd_sph : IsCombinatorialSphere (simplexBoundary σ) (σ.card - 2) :=
        isCombinatorialSphere_simplexBoundary (by omega)
      let p := TauCeti.partitionEmbedding (· ∈ σ)
      have hjoin := hbd_sph.join hlink_sph
      rw [← map_closedStar_inf_deletion_eq_join hσ] at hjoin
      have hτcard_eq : τ.card = σ.card - 1 := Finset.card_erase_of_mem huσ
      have hdim : σ.card - 2 + (n - τ.card) + 1 = n := by omega
      rw [hdim] at hjoin
      exact hjoin.of_map p.injective

private lemma biasedUpper_ind [DecidableEq ι] {Δ : PreAbstractSimplicialComplex ι}
    (U : Finset (Finset ι)) (hUΔ : ∀ σ ∈ U, σ ∈ Δ)
    (hUup : ∀ σ ∈ U, ∀ τ ∈ Δ, σ ⊆ τ → τ ∈ U) :
    Relation.ReflTransGen IsStellarMove
      (Δ.map (Sum.inl : ι → ι ⊕ Finset ι)) (biasedUpper Δ (U : Set (Finset ι))) ∧
    (∀ (n : ℕ) (w : ι), ({w} : Finset ι) ∈ Δ → ({w} : Finset ι) ∉ U →
      IsCombinatorialSphere (link Δ {w}) n →
      ({Sum.inl w} : Finset (ι ⊕ Finset ι)) ∈ biasedUpper Δ (U : Set (Finset ι)) ∧
      IsCombinatorialSphere
        (link (biasedUpper Δ (U : Set (Finset ι))) {Sum.inl w}) n) ∧
    (∀ (n : ℕ) (τ : Finset ι), τ ∈ U →
      (∃ u ∈ τ, IsCombinatorialSphere (link Δ {u}) n) →
      ({Sum.inr τ} : Finset (ι ⊕ Finset ι)) ∈ biasedUpper Δ (U : Set (Finset ι)) ∧
      IsCombinatorialSphere
        (link (biasedUpper Δ (U : Set (Finset ι))) {Sum.inr τ}) n) := by
  classical
  induction hcard : U.card generalizing U with
  | zero =>
    have hUempty : U = ∅ := card_eq_zero.mp hcard
    subst hUempty
    rw [Finset.coe_empty, biasedUpper_empty]
    refine ⟨Relation.ReflTransGen.refl, fun n w hwΔ _ hwsph ↦ ?_,
      fun _ τ hτ _ ↦ (notMem_empty τ hτ).elim⟩
    have hwmap : ({Sum.inl w} : Finset (ι ⊕ Finset ι)) ∈ Δ.map (Sum.inl : ι → ι ⊕ Finset ι) :=
      mem_map_iff.mpr ⟨{w}, hwΔ, by simp⟩
    refine ⟨hwmap, ?_⟩
    have hlink_eq : link (Δ.map (Sum.inl : ι → ι ⊕ Finset ι)) {Sum.inl w} =
        (link Δ {w}).map Sum.inl := by
      simpa only [Finset.image_singleton] using
        (map_link (K := Δ) (σ := {w}) Sum.inl Sum.inl_injective).symm
    rw [hlink_eq]
    exact hwsph.map Sum.inl Sum.inl_injective
  | succ m ih =>
    have hUne : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨σ₀, hσ₀U, hσ₀min⟩ := U.exists_min_image Finset.card hUne
    let U' := U.erase σ₀
    have hU'card : U'.card = m := by rw [card_erase_of_mem hσ₀U, hcard]; omega
    have hU'Δ : ∀ σ ∈ U', σ ∈ Δ := fun σ hσ ↦ hUΔ σ (mem_of_mem_erase hσ)
    have hU'up : ∀ σ ∈ U', ∀ τ ∈ Δ, σ ⊆ τ → τ ∈ U' := fun σ hσ τ hτ hστ ↦ by
      obtain ⟨hσne, hσU⟩ := mem_erase.mp hσ
      refine mem_erase.mpr ⟨?_, hUup σ hσU τ hτ hστ⟩
      intro hτeq
      subst hτeq
      exact hσne (Finset.eq_of_subset_of_card_le hστ (hσ₀min σ hσU))
    obtain ⟨ih_reach, ih_old, ih_new⟩ := ih U' hU'Δ hU'up hU'card
    have hσ₀Δ : σ₀ ∈ Δ := hUΔ σ₀ hσ₀U
    have hσ₀notU' : σ₀ ∉ (U' : Set (Finset ι)) := by simp [U']
    have hmax : ∀ τ ∈ Δ, σ₀ ⊂ τ → τ ∈ (U' : Set (Finset ι)) := fun τ hτ hssub ↦ by
      have hτU : τ ∈ U := hUup σ₀ hσ₀U τ hτ hssub.1
      have hτne : τ ≠ σ₀ := fun heq ↦ hssub.2 (heq ▸ Finset.Subset.rfl)
      exact mem_coe.mpr (mem_erase.mpr ⟨hτne, hτU⟩)
    have hU'_up_set :
        ∀ σ ∈ (U' : Set (Finset ι)), ∀ τ ∈ Δ, σ ⊆ τ → τ ∈ (U' : Set (Finset ι)) :=
      fun σ hσ τ hτ hστ ↦ mem_coe.mpr (hU'up σ (mem_coe.mp hσ) τ hτ hστ)
    have hins : insert σ₀ (U' : Set (Finset ι)) = (U : Set (Finset ι)) := by
      ext τ
      simp only [Set.mem_insert_iff, mem_coe, U', mem_erase]
      by_cases hτeq : τ = σ₀
      · subst hτeq; simp [hσ₀U]
      · simp [hτeq]
    let K' := biasedUpper Δ (U' : Set (Finset ι))
    let K := PreAbstractSimplicialComplex.stellarSubdivision K' (σ₀.image Sum.inl) (Sum.inr σ₀)
    have hK_eq : K = biasedUpper Δ (U : Set (Finset ι)) := by
      rw [← hins]
      exact stellarSubdivision_biasedUpper_eq hU'_up_set hσ₀Δ hσ₀notU' hmax
    have hσ₀_mem : σ₀.image Sum.inl ∈ K' := by
      change (σ₀.image Sum.inl).Nonempty ∧ _ ∧ _ ∧ _ ∧ _
      have hpreL : (σ₀.image (Sum.inl : ι → ι ⊕ Finset ι)).preimage Sum.inl
          Sum.inl_injective.injOn = σ₀ := by ext v; simp
      have hpreR : (σ₀.image (Sum.inl : ι → ι ⊕ Finset ι)).preimage Sum.inr
          Sum.inr_injective.injOn = ∅ := by ext τ; simp
      rw [hpreL, hpreR]
      refine ⟨(Δ.isRelLowerSet_faces hσ₀Δ).1.image _, by simp, by simp, by simp, fun _ ↦ ?_⟩
      exact ⟨hσ₀Δ, fun σ hσU' hsub ↦ hσ₀notU' (hU'_up_set σ hσU' σ₀ hσ₀Δ hsub)⟩
    have hv_fresh : ({Sum.inr σ₀} : Finset (ι ⊕ Finset ι)) ∉ K' := by
      intro hmem
      have hR := hmem.2.1
      have hpre : ({Sum.inr σ₀} : Finset (ι ⊕ Finset ι)).preimage Sum.inr
          Sum.inr_injective.injOn = {σ₀} := by ext τ; simp
      exact hσ₀notU' (hR σ₀ (by rw [hpre]; exact mem_singleton_self σ₀)).2
    have hstep : IsStellarMove K' K := isStellarMove_stellarSubdivision hσ₀_mem hv_fresh
    rw [← hK_eq]
    refine ⟨ih_reach.tail hstep, fun n w hwΔ hwnotU hwsph ↦ ?_,
      fun n τ hτU ⟨u, huτ, husph⟩ ↦ ?_⟩
    · have hwU' : ({w} : Finset ι) ∉ U' := fun h ↦ hwnotU (mem_of_mem_erase h)
      have hprev := ih_old n w hwΔ hwU' hwsph
      have hwne : Sum.inl w ≠ Sum.inr σ₀ := Sum.inl_ne_inr
      have hnot_sub : ¬ σ₀.image Sum.inl ⊆ ({Sum.inl w} : Finset (ι ⊕ Finset ι)) := by
        intro hsub
        have hσ₀_eq : σ₀ = {w} := by
          ext x
          constructor
          · intro hx
            simpa using mem_singleton.mp (hsub (mem_image_of_mem _ hx))
          · intro hx
            rw [mem_singleton.mp hx]
            obtain ⟨a, ha⟩ := (Δ.isRelLowerSet_faces hσ₀Δ).1
            have haw : a = w := Sum.inl.inj (mem_singleton.mp (hsub (mem_image_of_mem _ ha)))
            exact haw ▸ ha
        exact hwnotU (hσ₀_eq ▸ hσ₀U)
      have hwK : ({Sum.inl w} : Finset (ι ⊕ Finset ι)) ∈ K :=
        (mem_stellarSubdivision_iff_of_notMem (by simp)).mpr ⟨hprev.1, hnot_sub⟩
      exact ⟨hwK, hprev.2.link_stellarSubdivision_old hv_fresh hwne hwK⟩
    · by_cases hτeq : τ = σ₀
      · have hu_not_U' : ({u} : Finset ι) ∉ U' := by
          intro hmem
          have hle : σ₀.card ≤ ({u} : Finset ι).card := hσ₀min {u} (mem_of_mem_erase hmem)
          rw [Finset.card_singleton] at hle
          have hsub := Finset.card_le_one.mp hle
          have hσ₀_eq : σ₀ = {u} := by
            ext x
            exact ⟨fun hx ↦ mem_singleton.mpr (hsub x hx u (hτeq ▸ huτ)),
              fun hx ↦ (mem_singleton.mp hx) ▸ (hτeq ▸ huτ)⟩
          exact (mem_erase.mp hmem).1 hσ₀_eq.symm
        have huΔ : ({u} : Finset ι) ∈ Δ := singleton_mem_of_mem hσ₀Δ (hτeq ▸ huτ)
        have hu_prev := (ih_old n u huΔ hu_not_U' husph).2
        have hK_mem : ({Sum.inr σ₀} : Finset (ι ⊕ Finset ι)) ∈ K :=
          singleton_mem_stellarSubdivision_iff.mpr hσ₀_mem
        rw [hτeq]
        exact ⟨hK_mem, hu_prev.link_stellarSubdivision_new hσ₀_mem hv_fresh
          (mem_image_of_mem _ (hτeq ▸ huτ))⟩
      · have hτU' : τ ∈ U' := mem_erase.mpr ⟨hτeq, hτU⟩
        have hprev := ih_new n τ hτU' ⟨u, huτ, husph⟩
        have hne : (Sum.inr τ : ι ⊕ Finset ι) ≠ Sum.inr σ₀ := fun h ↦ hτeq (Sum.inr.inj h)
        have hnot_sub : ¬ σ₀.image Sum.inl ⊆ ({Sum.inr τ} : Finset (ι ⊕ Finset ι)) := by
          intro hsub
          obtain ⟨a, ha⟩ := (Δ.isRelLowerSet_faces hσ₀Δ).1
          exact absurd (mem_singleton.mp (hsub (mem_image_of_mem _ ha))) Sum.inl_ne_inr
        have hK_mem : ({Sum.inr τ} : Finset (ι ⊕ Finset ι)) ∈ K :=
          (mem_stellarSubdivision_iff_of_notMem (by simp [ne_comm.mp hτeq])).mpr ⟨hprev.1, hnot_sub⟩
        exact ⟨hK_mem, hprev.2.link_stellarSubdivision_old hv_fresh hne hK_mem⟩

private lemma biasedUpper_ind_diff [DecidableEq ι]
    {Γ Δ : PreAbstractSimplicialComplex ι} (h : Γ ≤ Δ) (hfin : Δ.faces.Finite) :
    Relation.ReflTransGen IsStellarMove
      (Δ.map (Sum.inl : ι → ι ⊕ Finset ι)) (biasedDerivedSubdivision Γ Δ) ∧
    (∀ (n : ℕ) (w : ι), ({w} : Finset ι) ∈ Γ →
      IsCombinatorialSphere (link Δ {w}) n →
      IsCombinatorialSphere (link (biasedDerivedSubdivision Γ Δ) {Sum.inl w}) n) ∧
    (∀ (n : ℕ) (τ : Finset ι), τ ∈ Δ → τ ∉ Γ →
      (∃ u ∈ τ, IsCombinatorialSphere (link Δ {u}) n) →
      IsCombinatorialSphere (link (biasedDerivedSubdivision Γ Δ) {Sum.inr τ}) n) := by
  classical
  let U₀ : Finset (Finset ι) := hfin.toFinset.filter fun σ ↦ σ ∉ Γ
  have hU₀_coe : (U₀ : Set (Finset ι)) = {σ | σ ∈ Δ ∧ σ ∉ Γ} := by
    ext σ
    simp only [U₀, mem_coe, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rfl
  have hU₀_mem : ∀ σ ∈ U₀, σ ∈ Δ := fun σ hσ ↦ hfin.mem_toFinset.mp (mem_filter.mp hσ).1
  have hU₀_up : ∀ σ ∈ U₀, ∀ τ ∈ Δ, σ ⊆ τ → τ ∈ U₀ := fun σ hσ τ hτ hστ ↦ by
    have hσ' : σ ∈ (U₀ : Set (Finset ι)) := hσ
    rw [hU₀_coe] at hσ'
    change τ ∈ (U₀ : Set (Finset ι))
    rw [hU₀_coe]
    exact ⟨hτ, fun hτΓ ↦ hσ'.2 ((Γ.isRelLowerSet_faces hτΓ).2 hστ
      (Δ.isRelLowerSet_faces hσ'.1).1)⟩
  obtain ⟨hreach, hold, hnew⟩ := biasedUpper_ind U₀ hU₀_mem hU₀_up
  rw [hU₀_coe, biasedUpper_diff h] at hreach hold hnew
  refine ⟨hreach, fun n w hwΓ hwsph ↦ ?_, fun n τ hτΔ hτΓ hu ↦ ?_⟩
  · have hnotU₀ : ({w} : Finset ι) ∉ U₀ := fun hm ↦ (mem_filter.mp hm).2 hwΓ
    exact (hold n w (h hwΓ) hnotU₀ hwsph).2
  · have hτU₀ : τ ∈ U₀ := mem_filter.mpr ⟨hfin.mem_toFinset.mpr hτΔ, hτΓ⟩
    exact (hnew n τ hτU₀ hu).2

/-- When `Δ` is finite and `Γ ≤ Δ`, `biasedDerivedSubdivision Γ Δ` is obtained from
`Δ.map Sum.inl` by a finite sequence of forward stellar subdivisions (`IsStellarMove`). -/
theorem stellarMoveReachable_biasedDerivedSubdivision [DecidableEq ι]
    {Γ Δ : PreAbstractSimplicialComplex ι} (h : Γ ≤ Δ) (hfin : Δ.faces.Finite) :
    Relation.ReflTransGen IsStellarMove
      (Δ.map (Sum.inl : ι → ι ⊕ Finset ι)) (biasedDerivedSubdivision Γ Δ) :=
  (biasedUpper_ind_diff h hfin).1

/-- When `Δ` is finite and `Γ ≤ Δ`, `biasedDerivedSubdivision Γ Δ` is stellar equivalent
(via stellar subdivisions on `ι ⊕ Finset ι`) to `Δ.map Sum.inl`. -/
theorem stellarEquivalent_biasedDerivedSubdivision [DecidableEq ι]
    {Γ Δ : PreAbstractSimplicialComplex ι} (h : Γ ≤ Δ) (hfin : Δ.faces.Finite) :
    StellarEquivalent (Δ.map (Sum.inl : ι → ι ⊕ Finset ι)) (biasedDerivedSubdivision Γ Δ) := by
  have hgen : ∀ {A B : PreAbstractSimplicialComplex (ι ⊕ Finset ι)},
      Relation.ReflTransGen IsStellarMove A B → StellarEquivalent A B := by
    intro A B hr
    induction hr with
    | refl => exact StellarEquivalent.refl _
    | tail _ hstep ih => exact ih.trans hstep.stellarEquivalent
  exact hgen (stellarMoveReachable_biasedDerivedSubdivision h hfin)

/-- PL homeomorphism between `Δ` and `biasedDerivedSubdivision Γ Δ` for any finite simplicial
complex `Δ` and subcomplex `Γ ≤ Δ`. -/
theorem plHomeomorphic_biasedDerivedSubdivision {Γ Δ : PreAbstractSimplicialComplex ι}
    (h : Γ ≤ Δ) (hfin : Δ.faces.Finite) :
    PLHomeomorphic Δ (biasedDerivedSubdivision Γ Δ) := by
  classical
  let e : ι ↪ ι ⊕ Finset ι := ⟨Sum.inl, Sum.inl_injective⟩
  have hrelabel : PLHomeomorphic Δ (Δ.map e) := PLHomeomorphic.relabeling Δ e
  exact hrelabel.trans (stellarEquivalent_biasedDerivedSubdivision h hfin).plHomeomorphic

/-- The barycentric (derived) subdivision of `Δ`, injectively relabeled into `ι ⊕ Finset ι`
via `σ ↦ Sum.inr σ.1`, coincides with `biasedDerivedSubdivision ⊥ Δ`. -/
theorem map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot [DecidableEq ι]
    (Δ : PreAbstractSimplicialComplex ι) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex.map (fun σ : TauCeti.SetLike.Face Δ ↦
          (Sum.inr σ.val : ι ⊕ Finset ι)) =
      biasedDerivedSubdivision ⊥ Δ := by
  refine SetLike.ext fun s ↦ ?_
  constructor
  · intro hs
    obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hs
    obtain ⟨hρne, hchain⟩ :=
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρ
    have hpreL : (ρ.image fun σ : TauCeti.SetLike.Face Δ ↦
        (Sum.inr σ.val : ι ⊕ Finset ι)).preimage Sum.inl Sum.inl_injective.injOn = ∅ := by
      ext v; simp
    have hpreR : (ρ.image fun σ : TauCeti.SetLike.Face Δ ↦
        (Sum.inr σ.val : ι ⊕ Finset ι)).preimage Sum.inr Sum.inr_injective.injOn =
        ρ.image Subtype.val := by
      ext τ; simp
    change _ ∈ biasedDerivedSubdivision ⊥ Δ
    rw [mem_biasedDerivedSubdivision_iff, hpreL, hpreR]
    refine ⟨hρne.image _, by simp, ?_, ?_, by simp⟩
    · intro τ hτ
      obtain ⟨σ, _, rfl⟩ := mem_image.mp hτ
      exact ⟨σ.property, fun hbot ↦ hbot⟩
    · intro a ha b hb
      obtain ⟨σa, hσa, rfl⟩ := mem_image.mp ha
      obtain ⟨σb, hσb, rfl⟩ := mem_image.mp hb
      exact hchain σa hσa σb hσb
  · intro hs
    obtain ⟨hsne, hsL, hsR, hchain, -⟩ := mem_biasedDerivedSubdivision_iff.mp hs
    have hLempty : s.preimage Sum.inl Sum.inl_injective.injOn = ∅ := by
      by_contra hne
      exact hsL (Finset.ne_empty_iff_nonempty.mp hne)
    let sR := s.preimage Sum.inr Sum.inr_injective.injOn
    have hsEq : s = sR.image Sum.inr := by
      ext x
      cases x with
      | inl v =>
        simp only [mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        intro hv
        have : v ∈ s.preimage Sum.inl Sum.inl_injective.injOn := mem_preimage.mpr hv
        rw [hLempty] at this
        exact Finset.notMem_empty v this
      | inr τ => simp [sR]
    have hsRne : sR.Nonempty := by
      obtain ⟨x, hx⟩ := hsne
      rw [hsEq] at hx
      obtain ⟨τ, hτ, _⟩ := mem_image.mp hx
      exact ⟨τ, hτ⟩
    let ρ : Finset (TauCeti.SetLike.Face Δ) :=
      sR.attach.image fun τ ↦ ⟨τ.val, (hsR τ.val τ.property).1⟩
    refine mem_map_iff.mpr ⟨ρ, ?_, ?_⟩
    · change ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision Δ
      rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
      refine ⟨hsRne.attach.image _, fun a ha b hb ↦ ?_⟩
      obtain ⟨τa, _, rfl⟩ := mem_image.mp ha
      obtain ⟨τb, _, rfl⟩ := mem_image.mp hb
      exact hchain τa.val τa.property τb.val τb.property
    · rw [hsEq, Finset.image_image]
      have hfn : ((fun σ : TauCeti.SetLike.Face Δ ↦ (Sum.inr σ.val : ι ⊕ Finset ι)) ∘
          fun τ : {x // x ∈ sR} ↦ ⟨τ.val, (hsR τ.val τ.property).1⟩) =
          (Sum.inr ∘ Subtype.val) := rfl
      rw [hfn, ← Finset.image_image, Finset.attach_image_val]

/-- For any finite simplicial precomplex `Δ`, `barycentricSubdivision Δ` is PL-homeomorphic
to `Δ` and obtained from `Δ.map Sum.inl` (up to injective relabeling `σ ↦ Sum.inr σ.1`) by
forward stellar moves. -/
theorem plHomeomorphic_barycentricSubdivision {Δ : PreAbstractSimplicialComplex ι}
    (hfin : Δ.faces.Finite) :
    PLHomeomorphic Δ
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex := by
  classical
  let g : TauCeti.SetLike.Face Δ ↪ ι ⊕ Finset ι :=
    ⟨fun σ ↦ Sum.inr σ.val, fun a b h ↦ Subtype.ext (Sum.inr.inj h)⟩
  have h1 : PLHomeomorphic Δ (biasedDerivedSubdivision ⊥ Δ) :=
    plHomeomorphic_biasedDerivedSubdivision bot_le hfin
  have h2 : PLHomeomorphic
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex
      ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex.map g) :=
    PLHomeomorphic.relabeling _ g
  have heq : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Δ).toPreAbstractSimplicialComplex.map g = biasedDerivedSubdivision ⊥ Δ :=
    map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot Δ
  exact h1.trans (heq ▸ h2.symm)

/-- Every vertex `w` of `Γ ≤ Δ` whose ambient link `link Δ {w}` is a combinatorial `n`-sphere
retains a combinatorial `n`-sphere link at `Sum.inl w` in `biasedDerivedSubdivision Γ Δ`. -/
theorem IsCombinatorialSphere.link_biasedDerivedSubdivision [DecidableEq ι]
    {Γ Δ : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : Γ ≤ Δ) (hfin : Δ.faces.Finite) {w : ι} (hwΓ : ({w} : Finset ι) ∈ Γ)
    (hs : IsCombinatorialSphere (link Δ {w}) n) :
    IsCombinatorialSphere (link (biasedDerivedSubdivision Γ Δ) {Sum.inl w}) n :=
  (biasedUpper_ind_diff h hfin).2.1 n w hwΓ hs

/-- Every face-vertex `σ` of `barycentricSubdivision Δ` containing a vertex `u ∈ σ.1` whose
link `link Δ {u}` is a combinatorial `n`-sphere has a combinatorial `n`-sphere link in
`barycentricSubdivision Δ`. -/
theorem IsCombinatorialSphere.link_barycentricSubdivision [DecidableEq ι]
    {Δ : PreAbstractSimplicialComplex ι} {n : ℕ} (hfin : Δ.faces.Finite)
    (σ : TauCeti.SetLike.Face Δ) {u : ι} (huσ : u ∈ σ.val)
    (hs : IsCombinatorialSphere (link Δ {u}) n) :
    IsCombinatorialSphere
      (link (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex {σ}) n := by
  have hs_biased :=
    (biasedUpper_ind_diff (bot_le : ⊥ ≤
        Δ) hfin).2.2 n σ.val σ.property (fun hbot ↦ hbot) ⟨u, huσ, hs⟩
  let g : TauCeti.SetLike.Face Δ ↪ ι ⊕ Finset ι :=
    ⟨fun τ ↦ Sum.inr τ.val, fun a b h ↦ Subtype.ext (Sum.inr.inj h)⟩
  have hmap_link :
      (link (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex {σ}).map g =
      link (biasedDerivedSubdivision ⊥ Δ) {Sum.inr σ.val} := by
    rw [map_link g g.injective, Finset.image_singleton]
    congr 1
    exact map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot Δ
  exact (hmap_link ▸ hs_biased).of_map g.injective

end BiasedDerived

/-! ### 7. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The 4-cycle complex on `Fin 4` with edges `{0,1}, {1,2}, {2,3}, {3,0}`. -/
def fourCycleComplex : PreAbstractSimplicialComplex (Fin 4) :=
  ofFacetFinset {{0, 1}, {1, 2}, {2, 3}, {3, 0}}

/-- Definitional unfolding of `PreAbstractSimplicialComplex.fourCycleComplex`. -/
theorem fourCycleComplex_def :
    fourCycleComplex = ofFacetFinset ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))) :=
  rfl

@[simp, grind =]
theorem mem_fourCycleComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ fourCycleComplex ↔
      σ.Nonempty ∧ ∃ φ ∈ ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))), σ ⊆ φ :=
  mem_ofFacetFinset_iff

/-- The 4-cycle with an extra diagonal `{1, 3}`. -/
def fourCycleDiagComplex : PreAbstractSimplicialComplex (Fin 4) :=
  ofFacetFinset {{0, 1}, {1, 2}, {2, 3}, {3, 0}, {1, 3}}

/-- Definitional unfolding of `PreAbstractSimplicialComplex.fourCycleDiagComplex`. -/
theorem fourCycleDiagComplex_def :
    fourCycleDiagComplex =
      ofFacetFinset ({{0, 1}, {1, 2}, {2, 3}, {3, 0}, {1, 3}} : Finset (Finset (Fin 4))) :=
  rfl

@[simp, grind =]
theorem mem_fourCycleDiagComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ fourCycleDiagComplex ↔
      σ.Nonempty ∧
        ∃ φ ∈ ({{0, 1}, {1, 2}, {2, 3}, {3, 0}, {1, 3}} : Finset (Finset (Fin 4))), σ ⊆ φ :=
  mem_ofFacetFinset_iff

private lemma pair_one_three_notMem_fourCycle :
    ({1, 3} : Finset (Fin 4)) ∉ fourCycleComplex := by
  intro hmem
  rw [fourCycleComplex, mem_ofFacetFinset_iff] at hmem
  obtain ⟨_, φ, hφ, hsub⟩ := hmem
  simp only [mem_insert, mem_singleton] at hφ
  rcases hφ with rfl | rfl | rfl | rfl <;> exact absurd hsub (by decide)

/-- The 4-cycle is NOT an induced subcomplex of the 4-cycle with diagonal `{1, 3}`: vertices `1`
and `3` belong to the 4-cycle, `{1, 3}` is a face of the ambient complex, yet `{1, 3}` is not a
face of the 4-cycle. -/
theorem not_isInduced_fourCycle_fourCycleDiag :
    ¬ IsInduced fourCycleComplex fourCycleDiagComplex := by
  intro h
  have h13_in : ({1, 3} : Finset (Fin 4)) ∈ fourCycleDiagComplex := by
    rw [fourCycleDiagComplex, mem_ofFacetFinset_iff]
    exact ⟨by decide, {1, 3}, by decide, Finset.Subset.rfl⟩
  have hv : ∀ v ∈ ({1, 3} : Finset (Fin 4)), ({v} : Finset (Fin 4)) ∈ fourCycleComplex := by
    intro v hv
    rw [fourCycleComplex, mem_ofFacetFinset_iff]
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨by decide, {0, 1}, by decide, by decide⟩
    · exact ⟨by decide, {2, 3}, by decide, by decide⟩
  exact pair_one_three_notMem_fourCycle (h.2 {1, 3} h13_in hv)

/-- After one derived (barycentric) subdivision, `fourCycleComplex` becomes an induced
subcomplex of `barycentricSubdivision fourCycleDiagComplex`, yet it is NOT strongly induced
because the star of the vertex `{1, 3}` meets the derived 4-cycle in the two isolated vertices
`{1}` and `{3}`, which do not span a face. -/
theorem isInduced_and_not_isStronglyInduced_derived_fourCycle :
    IsInduced (derivedSubcomplex fourCycleComplex fourCycleDiagComplex)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        fourCycleDiagComplex).toPreAbstractSimplicialComplex ∧
    ¬ IsStronglyInduced (derivedSubcomplex fourCycleComplex fourCycleDiagComplex)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        fourCycleDiagComplex).toPreAbstractSimplicialComplex := by
  refine ⟨isInduced_derivedSubcomplex _ _, fun hsi ↦ ?_⟩
  have h13_mem : ({1, 3} : Finset (Fin 4)) ∈ fourCycleDiagComplex := by
    rw [fourCycleDiagComplex, mem_ofFacetFinset_iff]
    exact ⟨by decide, {1, 3}, by decide, Finset.Subset.rfl⟩
  have h1_mem : ({1} : Finset (Fin 4)) ∈ fourCycleComplex := by
    rw [fourCycleComplex, mem_ofFacetFinset_iff]
    exact ⟨by decide, {0, 1}, by decide, by decide⟩
  have h3_mem : ({3} : Finset (Fin 4)) ∈ fourCycleComplex := by
    rw [fourCycleComplex, mem_ofFacetFinset_iff]
    exact ⟨by decide, {2, 3}, by decide, by decide⟩
  have hle : fourCycleComplex ≤ fourCycleDiagComplex := by
    intro σ hσ
    change σ ∈ fourCycleComplex at hσ
    change σ ∈ fourCycleDiagComplex
    rw [fourCycleComplex, mem_ofFacetFinset_iff] at hσ
    rw [fourCycleDiagComplex, mem_ofFacetFinset_iff]
    obtain ⟨hne, φ, hφ, hsub⟩ := hσ
    refine ⟨hne, φ, ?_, hsub⟩
    simp only [mem_insert, mem_singleton] at hφ ⊢
    rcases hφ with rfl | rfl | rfl | rfl <;> tauto
  let v13 : TauCeti.SetLike.Face fourCycleDiagComplex := ⟨{1, 3}, h13_mem⟩
  let v1 : TauCeti.SetLike.Face fourCycleDiagComplex := ⟨{1}, hle h1_mem⟩
  let v3 : TauCeti.SetLike.Face fourCycleDiagComplex := ⟨{3}, hle h3_mem⟩
  have hv13_in : ({v13} : Finset _) ∈
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        fourCycleDiagComplex).toPreAbstractSimplicialComplex :=
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision _).singleton_mem v13
  have hv13_not : ({v13} : Finset _) ∉ derivedSubcomplex fourCycleComplex fourCycleDiagComplex := by
    intro hmem
    exact pair_one_three_notMem_fourCycle
      ((mem_derivedSubcomplex_iff.mp hmem).2 v13 (mem_singleton_self v13))
  obtain ⟨τ, hτΓ, hτeq⟩ := hsi.2 {v13} hv13_in hv13_not
  have hv1_in : ({v1} : Finset _) ∈
      derivedSubcomplex fourCycleComplex fourCycleDiagComplex ⊓
        closedStar (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          fourCycleDiagComplex).toPreAbstractSimplicialComplex {v13} := by
    refine ⟨⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision _).singleton_mem v1,
      fun σ hσ ↦ (mem_singleton.mp hσ) ▸ h1_mem⟩,
      mem_closedStar.mpr ⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        _).singleton_mem v1, ?_⟩⟩
    change ({v1, v13} : Finset _) ∈
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision fourCycleDiagComplex
    rw [TauCeti.PreAbstractSimplicialComplex.pair_mem_barycentricSubdivision_iff]
    exact Or.inl (show ({1} : Finset (Fin 4)) ⊆ {1, 3} by decide)
  have hv3_in : ({v3} : Finset _) ∈
      derivedSubcomplex fourCycleComplex fourCycleDiagComplex ⊓
        closedStar (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          fourCycleDiagComplex).toPreAbstractSimplicialComplex {v13} := by
    refine ⟨⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision _).singleton_mem v3,
      fun σ hσ ↦ (mem_singleton.mp hσ) ▸ h3_mem⟩,
      mem_closedStar.mpr ⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        _).singleton_mem v3, ?_⟩⟩
    change ({v3, v13} : Finset _) ∈
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision fourCycleDiagComplex
    rw [TauCeti.PreAbstractSimplicialComplex.pair_mem_barycentricSubdivision_iff]
    exact Or.inl (show ({3} : Finset (Fin 4)) ⊆ {1, 3} by decide)
  rw [hτeq, mem_simplex] at hv1_in hv3_in
  have hv1_τ : v1 ∈ τ := hv1_in.2 (mem_singleton_self v1)
  have hv3_τ : v3 ∈ τ := hv3_in.2 (mem_singleton_self v3)
  have hτ_mem := hτΓ ⟨v1, hv1_τ⟩
  have hchain := TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
    (mem_derivedSubcomplex_iff.mp hτ_mem).1 hv1_τ hv3_τ
  rcases hchain with h13 | h31
  · exact absurd (show ({1} : Finset (Fin 4)) ⊆ {3} from h13) (by decide)
  · exact absurd (show ({3} : Finset (Fin 4)) ⊆ {1} from h31) (by decide)

/-- Positive witness: the edge `{0, 1}` is an induced subcomplex of the 2-simplex on `Fin 3`,
and becomes a strongly induced subcomplex of the biased derived subdivision
`biasedDerivedSubdivision (simplex {0, 1}) (simplex univ)`. -/
theorem isStronglyInduced_biasedDerived_edge_triangle :
    IsStronglyInduced ((simplex ({0, 1} : Finset (Fin 3))).map Sum.inl)
      (biasedDerivedSubdivision (simplex ({0, 1} : Finset (Fin 3)))
        (simplex (Finset.univ : Finset (Fin 3)))) := by
  refine isStronglyInduced_biasedDerivedSubdivision ⟨?_, fun σ hσΔ hverts ↦ ?_⟩
  · exact simplex_mono (subset_univ _)
  · refine mem_simplex.mpr ⟨(mem_simplex.mp hσΔ).1, fun v hv ↦ ?_⟩
    exact singleton_mem_simplex.mp (hverts v hv)

end Witnesses

end PreAbstractSimplicialComplex

