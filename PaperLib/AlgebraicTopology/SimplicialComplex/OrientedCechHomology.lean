/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedCohomology
public import PaperLib.AlgebraicTopology.Singular.SteenrodHomology.LimitDuality
public import TauCeti.Topology.Sheaves.CoverSystems

/-!
# Order-Free Simplicial Čech Homology and Cohomology

This module constructs order-free simplicial Čech homology `CechHomology Y G q` and Čech
cohomology `CechCohomology Y G q` of a topological space `Y` with coefficients in an arbitrary
abelian group `G`, using finite indexed open covers `TauCeti.Topology.FiniteOpenCover Y` ordered
by refinement, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

It establishes contiguity-canonical cover refinement homomorphisms on nerves of arbitrary subset
families, general cofinality isomorphisms for inverse and direct limits of modules over preorders,
degree-zero identification `Ȟ_0(Y; G) ≃ₗ[ℤ] G` on connected spaces, and point benchmarks on
`PUnit`.

## Main definitions

* `PreAbstractSimplicialComplex.coverNerve`, `PreAbstractSimplicialComplex.coverNerveMap`,
  `PreAbstractSimplicialComplex.IsCoverRefinement`: nerves of arbitrary indexed subset families,
  refinement-induced simplicial maps, and the cover refinement relation.
* `PreAbstractSimplicialComplex.coverRefinementHomologyMap`,
  `PreAbstractSimplicialComplex.coverRefinementCohomologyMap`,
  `PreAbstractSimplicialComplex.coverMutualRefinementHomologyEquiv`,
  `PreAbstractSimplicialComplex.coverMutualRefinementCohomologyEquiv`: contiguity-canonical
  refinement homomorphisms and mutual-refinement equivalences on oriented homology and cohomology.
* `TauCeti.Topology.FiniteOpenCover.nerve`, `AlgebraicTopology.cechHomologyTransition`,
  `AlgebraicTopology.CechHomology`, `AlgebraicTopology.cechCohomologyTransition`,
  `AlgebraicTopology.CechCohomology`: finite-open-cover nerves, refinement transition maps, and
  Čech homology and cohomology groups.

## Main results

* `PreAbstractSimplicialComplex.areContiguous_coverNerveMap`,
  `PreAbstractSimplicialComplex.coverRefinementHomologyMap_eq`,
  `PreAbstractSimplicialComplex.coverRefinementCohomologyMap_eq`: any two refinement functions
  induce contiguous nerve maps, so refinement homomorphisms are independent of the choice of
  refinement function and functorial under identity and composition.
* `AlgebraicTopology.InverseLimit.cofinalEquiv`, `AlgebraicTopology.directLimitCofinalEquiv`,
  `AlgebraicTopology.cechHomologyCofinalEquiv`, `AlgebraicTopology.cechCohomologyCofinalEquiv`:
  cofinality `R`-linear equivalences for inverse and direct limits of modules and for Čech
  (co)homology.
* `TauCeti.Topology.FiniteOpenCover.isConnectedComplex_nerve`,
  `AlgebraicTopology.cechHomologyZeroConnectedEquiv`: every finite open cover of a connected space
  has edge-path connected nerve, yielding `Ȟ_0(Y; G) ≃ₗ[ℤ] G`.
* `AlgebraicTopology.subsingleton_cechHomology_punit_succ`,
  `AlgebraicTopology.subsingleton_cechCohomology_punit_succ`,
  `AlgebraicTopology.finrank_cechHomology_punit_zero`: dimension-axiom benchmarks on `PUnit`.

## References

* S. Eilenberg and N. E. Steenrod, *Foundations of Algebraic Topology*, Princeton University Press,
  1952, doi:10.1515/9781400877492.
* E. H. Spanier, *Algebraic Topology*, Springer-Verlag, New York, 1981,
  doi:10.1007/978-1-4684-9322-1.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0.
* A. H. Wallace, *Algebraic Topology: Homology and Cohomology*, W. A. Benjamin, New York, 1970.
* Yuto Nakajima, Takayuki Watanabe, *On the topology of the limit sets of non-autonomous
  iterated function systems*, arXiv:2510.23255 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v w z

/-! ### 1. General subset-family nerves and contiguity-canonical refinement maps -/

namespace PreAbstractSimplicialComplex

section CoverNerve

variable {Y : Type*} {ι : Type u} {κ : Type v} {μ : Type z}

/-- Nerve `N(U)` of an arbitrary indexed family `U : ι → Set Y` of (possibly empty) subsets of `Y`,
consisting of finite nonempty `σ : Finset ι` with nonempty intersection `⋂ i ∈ σ, U i`. -/
def coverNerve (U : ι → Set Y) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty}
  isRelLowerSet_faces := fun {_} ⟨hσ, y, hy⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦
      ⟨hτ, y, Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hy i (hτσ hi)⟩⟩

/-- Membership criterion for faces of the cover nerve `coverNerve U`. -/
@[simp] theorem mem_coverNerve_iff {U : ι → Set Y} {σ : Finset ι} :
    σ ∈ coverNerve U ↔ σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty :=
  Iff.rfl

/-- An index `i` is a vertex of `coverNerve U` if and only if `U i` is nonempty. -/
theorem mem_vertices_coverNerve_iff {U : ι → Set Y} {i : ι} :
    i ∈ (coverNerve U).vertices ↔ (U i).Nonempty := by
  change ({i} : Finset ι) ∈ coverNerve U ↔ (U i).Nonempty
  simp

/-- When every `U i` is nonempty, `coverNerve U` coincides with `AbstractSimplicialComplex.nerve`.
-/
theorem coverNerve_eq_nerve (U : ι → Set Y) (hU : ∀ i, (U i).Nonempty) :
    coverNerve U = (AbstractSimplicialComplex.nerve U hU).toPreAbstractSimplicialComplex := by
  ext σ
  change σ ∈ coverNerve U ↔ σ ∈ AbstractSimplicialComplex.nerve U hU
  rw [mem_coverNerve_iff, AbstractSimplicialComplex.mem_nerve_iff]

/-- Simplicial map `N(U) → N(V)` induced by a refinement function `φ : ι → κ` satisfying
`∀ i, U i ⊆ V (φ i)`. -/
def coverNerveMap [DecidableEq κ] {U : ι → Set Y} {V : κ → Set Y} (φ : ι → κ)
    (hφ : ∀ i, U i ⊆ V (φ i)) : SimplicialMap (coverNerve U) (coverNerve V) where
  toFun := φ
  map_face' := fun {_} ⟨hσ, y, hy⟩ ↦
    ⟨hσ.image φ, y, Set.mem_iInter₂.mpr fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact hφ i (Set.mem_iInter₂.mp hy i hi)⟩

/-- Evaluation of `coverNerveMap φ hφ` on a vertex index. -/
@[simp] theorem coverNerveMap_apply [DecidableEq κ] {U : ι → Set Y} {V : κ → Set Y} (φ : ι → κ)
    (hφ : ∀ i, U i ⊆ V (φ i)) (i : ι) : coverNerveMap φ hφ i = φ i := by
  simp [coverNerveMap]

/-- Any two refinement functions `φ₁, φ₂ : ι → κ` from `U` to `V` induce simplicially contiguous
maps `N(U) → N(V)`. -/
theorem areContiguous_coverNerveMap [DecidableEq κ] {U : ι → Set Y} {V : κ → Set Y}
    {φ₁ φ₂ : ι → κ} (hφ₁ : ∀ i, U i ⊆ V (φ₁ i)) (hφ₂ : ∀ i, U i ⊆ V (φ₂ i)) :
    AreContiguous (coverNerveMap φ₁ hφ₁) (coverNerveMap φ₂ hφ₂) := by
  rintro σ ⟨hσ, y, hy⟩
  refine ⟨Finset.Nonempty.mono Finset.subset_union_left (hσ.image φ₁), y,
    Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
  rcases Finset.mem_union.mp hk with hk₁ | hk₂
  · rcases Finset.mem_image.mp hk₁ with ⟨i, hi, rfl⟩
    exact hφ₁ i (Set.mem_iInter₂.mp hy i hi)
  · rcases Finset.mem_image.mp hk₂ with ⟨i, hi, rfl⟩
    exact hφ₂ i (Set.mem_iInter₂.mp hy i hi)

/-- Cover refinement predicate: every set `U i` is contained in some `V k`. -/
abbrev IsCoverRefinement (U : ι → Set Y) (V : κ → Set Y) : Prop :=
  ∀ i : ι, ∃ k : κ, U i ⊆ V k

/-- Reflexivity of cover refinement. -/
theorem IsCoverRefinement.refl (U : ι → Set Y) : IsCoverRefinement U U :=
  fun i ↦ ⟨i, Set.Subset.rfl⟩

/-- Transitivity of cover refinement. -/
theorem IsCoverRefinement.trans {U : ι → Set Y} {V : κ → Set Y} {W : μ → Set Y}
    (hUV : IsCoverRefinement U V) (hVW : IsCoverRefinement V W) : IsCoverRefinement U W :=
  fun i ↦
    let ⟨k, hk⟩ := hUV i
    let ⟨m, hm⟩ := hVW k
    ⟨m, hk.trans hm⟩

/-- Canonical refinement homomorphism `H_q(N(U); G) → H_q(N(V); G)` determined uniquely by
`IsCoverRefinement U V`. -/
def coverRefinementHomologyMap {U : ι → Set Y} {V : κ → Set Y} (hUV : IsCoverRefinement U V)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (coverNerve U).OrientedHomology G q →ₗ[ℤ] (coverNerve V).OrientedHomology G q :=
  let _ : DecidableEq κ := Classical.typeDecidableEq κ
  orientedHomologyMap
    (coverNerveMap (fun i ↦ Classical.choose (hUV i)) (fun i ↦ Classical.choose_spec (hUV i))) G q

/-- Independence of `coverRefinementHomologyMap` from the chosen refinement function `φ`. -/
theorem coverRefinementHomologyMap_eq [inst : DecidableEq κ] {U : ι → Set Y} {V : κ → Set Y}
    (hUV : IsCoverRefinement U V) (φ : ι → κ) (hφ : ∀ i, U i ⊆ V (φ i))
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    coverRefinementHomologyMap hUV G q = orientedHomologyMap (coverNerveMap φ hφ) G q := by
  let ψ : ι → κ := fun i ↦ Classical.choose (hUV i)
  have hψ : ∀ i, U i ⊆ V (ψ i) := fun i ↦ Classical.choose_spec (hUV i)
  have hd : Classical.typeDecidableEq κ = inst := Subsingleton.elim _ _
  dsimp only [coverRefinementHomologyMap]
  rw [hd]
  exact (areContiguous_coverNerveMap hψ hφ).orientedHomologyMap_eq G q

/-- The self-refinement homology map is the identity. -/
@[simp] theorem coverRefinementHomologyMap_id (U : ι → Set Y) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    coverRefinementHomologyMap (IsCoverRefinement.refl U) G q = LinearMap.id := by
  classical
  rw [coverRefinementHomologyMap_eq (IsCoverRefinement.refl U) id (fun _ ↦ Set.Subset.rfl)]
  have hid : coverNerveMap (U := U) (V := U) id (fun _ ↦ Set.Subset.rfl) =
      SimplicialMap.id (coverNerve U) := DFunLike.ext _ _ fun _ ↦ by simp
  rw [hid, orientedHomologyMap_id]

/-- Functoriality of `coverRefinementHomologyMap` under composition of refinements. -/
theorem coverRefinementHomologyMap_comp {U : ι → Set Y} {V : κ → Set Y} {W : μ → Set Y}
    (hUV : IsCoverRefinement U V) (hVW : IsCoverRefinement V W) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    (coverRefinementHomologyMap hVW G q).comp (coverRefinementHomologyMap hUV G q) =
      coverRefinementHomologyMap (hUV.trans hVW) G q := by
  classical
  let φ : ι → κ := fun i ↦ Classical.choose (hUV i)
  have hφ : ∀ i, U i ⊆ V (φ i) := fun i ↦ Classical.choose_spec (hUV i)
  let ψ : κ → μ := fun k ↦ Classical.choose (hVW k)
  have hψ : ∀ k, V k ⊆ W (ψ k) := fun k ↦ Classical.choose_spec (hVW k)
  rw [coverRefinementHomologyMap_eq hUV φ hφ, coverRefinementHomologyMap_eq hVW ψ hψ,
    coverRefinementHomologyMap_eq (hUV.trans hVW) (ψ ∘ φ) (fun i ↦ (hφ i).trans (hψ (φ i))),
    ← orientedHomologyMap_comp]
  congr 1
  exact DFunLike.ext _ _ fun _ ↦ by simp

/-- Canonical contravariant refinement homomorphism `H^q(N(V); G) → H^q(N(U); G)` determined
uniquely by `IsCoverRefinement U V`. -/
def coverRefinementCohomologyMap {U : ι → Set Y} {V : κ → Set Y} (hUV : IsCoverRefinement U V)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (coverNerve V).OrientedCohomology G q →ₗ[ℤ] (coverNerve U).OrientedCohomology G q :=
  let _ : DecidableEq κ := Classical.typeDecidableEq κ
  orientedCohomologyMap
    (coverNerveMap (fun i ↦ Classical.choose (hUV i)) (fun i ↦ Classical.choose_spec (hUV i))) G q

/-- Independence of `coverRefinementCohomologyMap` from the chosen refinement function `φ`. -/
theorem coverRefinementCohomologyMap_eq [inst : DecidableEq κ] {U : ι → Set Y} {V : κ → Set Y}
    (hUV : IsCoverRefinement U V) (φ : ι → κ) (hφ : ∀ i, U i ⊆ V (φ i))
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    coverRefinementCohomologyMap hUV G q = orientedCohomologyMap (coverNerveMap φ hφ) G q := by
  let ψ : ι → κ := fun i ↦ Classical.choose (hUV i)
  have hψ : ∀ i, U i ⊆ V (ψ i) := fun i ↦ Classical.choose_spec (hUV i)
  have hd : Classical.typeDecidableEq κ = inst := Subsingleton.elim _ _
  dsimp only [coverRefinementCohomologyMap]
  rw [hd]
  exact (areContiguous_coverNerveMap hψ hφ).orientedCohomologyMap_eq G q

/-- The self-refinement cohomology map is the identity. -/
@[simp] theorem coverRefinementCohomologyMap_id (U : ι → Set Y) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    coverRefinementCohomologyMap (IsCoverRefinement.refl U) G q = LinearMap.id := by
  classical
  rw [coverRefinementCohomologyMap_eq (IsCoverRefinement.refl U) id (fun _ ↦ Set.Subset.rfl)]
  have hid : coverNerveMap (U := U) (V := U) id (fun _ ↦ Set.Subset.rfl) =
      SimplicialMap.id (coverNerve U) := DFunLike.ext _ _ fun _ ↦ by simp
  rw [hid, orientedCohomologyMap_id]

/-- Contravariant functoriality of `coverRefinementCohomologyMap` under composition of refinements.
-/
theorem coverRefinementCohomologyMap_comp {U : ι → Set Y} {V : κ → Set Y} {W : μ → Set Y}
    (hUV : IsCoverRefinement U V) (hVW : IsCoverRefinement V W) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    (coverRefinementCohomologyMap hUV G q).comp (coverRefinementCohomologyMap hVW G q) =
      coverRefinementCohomologyMap (hUV.trans hVW) G q := by
  classical
  let φ : ι → κ := fun i ↦ Classical.choose (hUV i)
  have hφ : ∀ i, U i ⊆ V (φ i) := fun i ↦ Classical.choose_spec (hUV i)
  let ψ : κ → μ := fun k ↦ Classical.choose (hVW k)
  have hψ : ∀ k, V k ⊆ W (ψ k) := fun k ↦ Classical.choose_spec (hVW k)
  rw [coverRefinementCohomologyMap_eq hUV φ hφ, coverRefinementCohomologyMap_eq hVW ψ hψ,
    coverRefinementCohomologyMap_eq (hUV.trans hVW) (ψ ∘ φ) (fun i ↦ (hφ i).trans (hψ (φ i))),
    ← orientedCohomologyMap_comp]
  congr 1
  exact DFunLike.ext _ _ fun _ ↦ by simp

/-- Mutual cover refinement induces a canonical `ℤ`-linear isomorphism on oriented homology. -/
def coverMutualRefinementHomologyEquiv {U : ι → Set Y} {V : κ → Set Y}
    (hUV : IsCoverRefinement U V) (hVU : IsCoverRefinement V U) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    (coverNerve U).OrientedHomology G q ≃ₗ[ℤ] (coverNerve V).OrientedHomology G q :=
  LinearEquiv.ofLinearMap
    (coverRefinementHomologyMap hUV G q)
    (coverRefinementHomologyMap hVU G q)
    (by
      rw [coverRefinementHomologyMap_comp]
      exact coverRefinementHomologyMap_id V G q)
    (by
      rw [coverRefinementHomologyMap_comp]
      exact coverRefinementHomologyMap_id U G q)

/-- Mutual cover refinement induces a canonical `ℤ`-linear isomorphism on oriented cohomology. -/
def coverMutualRefinementCohomologyEquiv {U : ι → Set Y} {V : κ → Set Y}
    (hUV : IsCoverRefinement U V) (hVU : IsCoverRefinement V U) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    (coverNerve V).OrientedCohomology G q ≃ₗ[ℤ] (coverNerve U).OrientedCohomology G q :=
  LinearEquiv.ofLinearMap
    (coverRefinementCohomologyMap hUV G q)
    (coverRefinementCohomologyMap hVU G q)
    (by
      rw [coverRefinementCohomologyMap_comp]
      exact coverRefinementCohomologyMap_id U G q)
    (by
      rw [coverRefinementCohomologyMap_comp]
      exact coverRefinementCohomologyMap_id V G q)

end CoverNerve

end PreAbstractSimplicialComplex

/-! ### 2. Cofinality isomorphisms for module inverse and direct limits -/

namespace AlgebraicTopology

open PaperLib.AlgebraicTopology (InverseLimit inverseLimitProj)

section CofinalLimits

/-- Cofinality `R`-linear isomorphism `varprojlim_i M_i ≃ₗ[R] varprojlim_j M_{c(j)}` along a
monotone cofinal map `c : J → I` from a directed preorder `J`. -/
def InverseLimit.cofinalEquiv {R I J : Type*} [Semiring R] [Preorder I] [Preorder J]
    [IsDirectedOrder J] {M : I → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (π : ∀ ⦃i₁ i₂ : I⦄, i₁ ≤ i₂ → M i₂ →ₗ[R] M i₁)
    (hπ_id : ∀ i : I, π (le_refl i) = LinearMap.id)
    (hπ_comp : ∀ ⦃i₁ i₂ i₃ : I⦄ (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃),
      (π h₁₂).comp (π h₂₃) = π (h₁₂.trans h₂₃))
    {c : J → I} (hc_mono : Monotone c) (hc_cofinal : ∀ i : I, ∃ j : J, i ≤ c j) :
    InverseLimit π ≃ₗ[R]
      InverseLimit (M := fun j ↦ M (c j)) (fun ⦃_ _⦄ h ↦ π (hc_mono h)) := by
  -- Step 1: Define restriction `res` along `c` and show cofinal transition independence.
  let πc : ∀ ⦃j₁ j₂ : J⦄, j₁ ≤ j₂ → M (c j₂) →ₗ[R] M (c j₁) := fun ⦃_ _⦄ h ↦ π (hc_mono h)
  let res : InverseLimit π →ₗ[R] InverseLimit πc :=
    { toFun := fun x ↦ ⟨fun j ↦ x.val (c j), fun _ _ h ↦ x.property (hc_mono h)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hindep : ∀ (y : InverseLimit πc) {i : I} {j₁ j₂ : J} (h₁ : i ≤ c j₁) (h₂ : i ≤ c j₂),
      π h₁ (y.val j₁) = π h₂ (y.val j₂) := by
    intro y i j₁ j₂ h₁ h₂
    obtain ⟨j₃, hj₁₃, hj₂₃⟩ := exists_ge_ge j₁ j₂
    have e₁ := LinearMap.congr_fun (hπ_comp h₁ (hc_mono hj₁₃)) (y.val j₃)
    have e₂ := LinearMap.congr_fun (hπ_comp h₂ (hc_mono hj₂₃)) (y.val j₃)
    simp only [LinearMap.comp_apply] at e₁ e₂
    rw [← y.property hj₁₃, ← y.property hj₂₃, e₁, e₂]
  -- Step 2: Construct the inverse extension map via cofinal indices.
  let extMap : InverseLimit πc →ₗ[R] InverseLimit π :=
    { toFun := fun y ↦
        ⟨fun i ↦ π (Classical.choose_spec (hc_cofinal i)) (y.val (Classical.choose (hc_cofinal i))),
          fun i₁ i₂ h₁₂ ↦ by
            let j₁ := Classical.choose (hc_cofinal i₁)
            have hj₁ : i₁ ≤ c j₁ := Classical.choose_spec (hc_cofinal i₁)
            let j₂ := Classical.choose (hc_cofinal i₂)
            have hj₂ : i₂ ≤ c j₂ := Classical.choose_spec (hc_cofinal i₂)
            have hcomp := LinearMap.congr_fun (hπ_comp h₁₂ hj₂) (y.val j₂)
            simp only [LinearMap.comp_apply] at hcomp
            exact hcomp.trans (hindep y (h₁₂.trans hj₂) hj₁)⟩
      map_add' := fun y₁ y₂ ↦ by
        ext i; exact map_add (π (Classical.choose_spec (hc_cofinal i))) _ _
      map_smul' := fun r y ↦ by
        ext i; exact map_smul (π (Classical.choose_spec (hc_cofinal i))) r _ }
  -- Step 3: Verify both compositions equal the identity.
  refine LinearEquiv.ofLinearMap res extMap ?_ ?_
  · apply LinearMap.ext; intro y; ext j
    change π (Classical.choose_spec (hc_cofinal (c j)))
      (y.val (Classical.choose (hc_cofinal (c j)))) = y.val j
    rw [hindep y (Classical.choose_spec (hc_cofinal (c j))) (le_refl (c j)), hπ_id,
      LinearMap.id_apply]
  · apply LinearMap.ext; intro x; ext i
    exact x.property (Classical.choose_spec (hc_cofinal i))

/-- Evaluation of `InverseLimit.cofinalEquiv` at an index `j : J`. -/
@[simp] theorem InverseLimit.cofinalEquiv_val {R I J : Type*} [Semiring R] [Preorder I]
    [Preorder J] [IsDirectedOrder J] {M : I → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (π : ∀ ⦃i₁ i₂ : I⦄, i₁ ≤ i₂ → M i₂ →ₗ[R] M i₁)
    (hπ_id : ∀ i : I, π (le_refl i) = LinearMap.id)
    (hπ_comp : ∀ ⦃i₁ i₂ i₃ : I⦄ (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃),
      (π h₁₂).comp (π h₂₃) = π (h₁₂.trans h₂₃))
    {c : J → I} (hc_mono : Monotone c) (hc_cofinal : ∀ i : I, ∃ j : J, i ≤ c j)
    (x : InverseLimit π) (j : J) :
    (InverseLimit.cofinalEquiv π hπ_id hπ_comp hc_mono hc_cofinal x).val j = x.val (c j) := by
  simp [InverseLimit.cofinalEquiv]

/-- Cofinality `R`-linear isomorphism `varinjlim_j M_{c(j)} ≃ₗ[R] varinjlim_i M_i` along a
monotone cofinal map `c : J → I` from a directed preorder `J`. -/
def directLimitCofinalEquiv {R I J : Type*} [Semiring R] [Preorder I] [DecidableEq I]
    [Preorder J] [DecidableEq J] [IsDirectedOrder J] {M : I → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (f : ∀ i₁ i₂ : I, i₁ ≤ i₂ → M i₁ →ₗ[R] M i₂)
    (_hf_id : ∀ i : I, f i i (le_refl i) = LinearMap.id)
    (hf_comp : ∀ (i₁ i₂ i₃ : I) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃),
      (f i₂ i₃ h₂₃).comp (f i₁ i₂ h₁₂) = f i₁ i₃ (h₁₂.trans h₂₃))
    {c : J → I} (hc_mono : Monotone c) (hc_cofinal : ∀ i : I, ∃ j : J, i ≤ c j) :
    Module.DirectLimit (fun j ↦ M (c j)) (fun j₁ j₂ h ↦ f (c j₁) (c j₂) (hc_mono h)) ≃ₗ[R]
      Module.DirectLimit M f := by
  -- Step 1: Define the canonical forward colimit map along `c`.
  let fc : ∀ j₁ j₂ : J, j₁ ≤ j₂ → M (c j₁) →ₗ[R] M (c j₂) :=
    fun j₁ j₂ h ↦ f (c j₁) (c j₂) (hc_mono h)
  let fwd : Module.DirectLimit (fun j ↦ M (c j)) fc →ₗ[R] Module.DirectLimit M f :=
    Module.DirectLimit.lift R J (fun j ↦ M (c j)) fc
      (fun j ↦ Module.DirectLimit.of R I M f (c j))
      (fun j₁ j₂ h x ↦ Module.DirectLimit.of_f)
  -- Step 2: Construct the backward colimit map using cofinal majorants and directedness of `J`.
  let bwdComp (i : I) : M i →ₗ[R] Module.DirectLimit (fun j ↦ M (c j)) fc :=
    (Module.DirectLimit.of R J (fun j ↦ M (c j)) fc (Classical.choose (hc_cofinal i))).comp
      (f i (c (Classical.choose (hc_cofinal i))) (Classical.choose_spec (hc_cofinal i)))
  have hbwd_compat : ∀ (i₁ i₂ : I) (h₁₂ : i₁ ≤ i₂) (x : M i₁),
      bwdComp i₂ (f i₁ i₂ h₁₂ x) = bwdComp i₁ x := by
    intro i₁ i₂ h₁₂ x
    let j₁ := Classical.choose (hc_cofinal i₁)
    have hj₁ : i₁ ≤ c j₁ := Classical.choose_spec (hc_cofinal i₁)
    let j₂ := Classical.choose (hc_cofinal i₂)
    have hj₂ : i₂ ≤ c j₂ := Classical.choose_spec (hc_cofinal i₂)
    obtain ⟨j₃, hj₁₃, hj₂₃⟩ := exists_ge_ge j₁ j₂
    dsimp only [bwdComp, LinearMap.comp_apply]
    have e₁ := Module.DirectLimit.of_f (R := R) (ι := J) (G := fun j ↦ M (c j)) (f := fc)
      (i := j₁) (j := j₃) (hij := hj₁₃) (x := f i₁ (c j₁) hj₁ x)
    have e₂ := Module.DirectLimit.of_f (R := R) (ι := J) (G := fun j ↦ M (c j)) (f := fc)
      (i := j₂) (j := j₃) (hij := hj₂₃) (x := f i₂ (c j₂) hj₂ (f i₁ i₂ h₁₂ x))
    rw [← e₁, ← e₂]
    congr 1
    have c₁ := LinearMap.congr_fun (hf_comp i₁ (c j₁) (c j₃) hj₁ (hc_mono hj₁₃)) x
    have c₂ := LinearMap.congr_fun (hf_comp i₂ (c j₂) (c j₃) hj₂ (hc_mono hj₂₃)) (f i₁ i₂ h₁₂ x)
    have c₃ := LinearMap.congr_fun (hf_comp i₁ i₂ (c j₃) h₁₂ (hj₂.trans (hc_mono hj₂₃))) x
    simp only [LinearMap.comp_apply] at c₁ c₂ c₃
    exact c₂.trans (c₃.trans c₁.symm)
  let bwd : Module.DirectLimit M f →ₗ[R] Module.DirectLimit (fun j ↦ M (c j)) fc :=
    Module.DirectLimit.lift R I M f bwdComp hbwd_compat
  -- Step 3: Verify `fwd ∘ bwd = id` and `bwd ∘ fwd = id` on colimit generators.
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine Module.DirectLimit.hom_ext fun i ↦ LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    dsimp only [bwd, fwd]
    rw [Module.DirectLimit.lift_of]
    dsimp only [bwdComp, LinearMap.comp_apply]
    rw [Module.DirectLimit.lift_of]
    exact Module.DirectLimit.of_f
  · refine Module.DirectLimit.hom_ext fun j ↦ LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    dsimp only [fwd, bwd]
    rw [Module.DirectLimit.lift_of, Module.DirectLimit.lift_of]
    dsimp only [bwdComp, LinearMap.comp_apply]
    let j₀ := Classical.choose (hc_cofinal (c j))
    have hj₀ : c j ≤ c j₀ := Classical.choose_spec (hc_cofinal (c j))
    obtain ⟨j₃, hj₃, hj₀₃⟩ := exists_ge_ge j j₀
    have e₀ := Module.DirectLimit.of_f (R := R) (ι := J) (G := fun k ↦ M (c k)) (f := fc)
      (i := j₀) (j := j₃) (hij := hj₀₃) (x := f (c j) (c j₀) hj₀ x)
    have ej := Module.DirectLimit.of_f (R := R) (ι := J) (G := fun k ↦ M (c k)) (f := fc)
      (i := j) (j := j₃) (hij := hj₃) (x := x)
    rw [← e₀, ← ej]
    congr 1
    have c₀ := LinearMap.congr_fun (hf_comp (c j) (c j₀) (c j₃) hj₀ (hc_mono hj₀₃)) x
    simp only [LinearMap.comp_apply] at c₀
    exact c₀

/-- Action of `directLimitCofinalEquiv` on canonical colimit generators. -/
@[simp] theorem directLimitCofinalEquiv_of {R I J : Type*} [Semiring R] [Preorder I]
    [DecidableEq I] [Preorder J] [DecidableEq J] [IsDirectedOrder J]
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (f : ∀ i₁ i₂ : I, i₁ ≤ i₂ → M i₁ →ₗ[R] M i₂)
    (hf_id : ∀ i : I, f i i (le_refl i) = LinearMap.id)
    (hf_comp : ∀ (i₁ i₂ i₃ : I) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃),
      (f i₂ i₃ h₂₃).comp (f i₁ i₂ h₁₂) = f i₁ i₃ (h₁₂.trans h₂₃))
    {c : J → I} (hc_mono : Monotone c) (hc_cofinal : ∀ i : I, ∃ j : J, i ≤ c j)
    (j : J) (x : M (c j)) :
    directLimitCofinalEquiv f hf_id hf_comp hc_mono hc_cofinal
        (Module.DirectLimit.of R J (fun k ↦ M (c k))
          (fun j₁ j₂ h ↦ f (c j₁) (c j₂) (hc_mono h)) j x) =
      Module.DirectLimit.of R I M f (c j) x := by
  simp [directLimitCofinalEquiv]

end CofinalLimits

end AlgebraicTopology

/-! ### 3. Finite-open-cover Čech homology and cohomology -/

namespace TauCeti.Topology.FiniteOpenCover

variable {Y : Type u} [TopologicalSpace Y]

/-- Simplicial nerve `N(U)` of a finite indexed open cover `U : FiniteOpenCover Y`. -/
abbrev nerve (U : FiniteOpenCover Y) : PreAbstractSimplicialComplex (ULift.{u} (Fin U.n)) :=
  PreAbstractSimplicialComplex.coverNerve fun i ↦ (U.opens i : Set Y)

/-- Equivalence between `U ≤ V` in `FiniteOpenCover Y` and set-level cover refinement. -/
theorem le_iff_isCoverRefinement (U V : FiniteOpenCover Y) :
    U ≤ V ↔ PreAbstractSimplicialComplex.IsCoverRefinement
      (fun j ↦ (V.opens j : Set Y)) (fun i ↦ (U.opens i : Set Y)) := by
  rw [FiniteOpenCover.le_iff]
  exact ⟨fun ⟨α⟩ j ↦ ⟨α.f j, CategoryTheory.leOfHom (α.φ j)⟩,
    fun href ↦ ⟨⟨fun j ↦ Classical.choose (href j),
      fun j ↦ CategoryTheory.homOfLE (Classical.choose_spec (href j))⟩⟩⟩

/-- On a connected topological space `Y`, the nerve `U.nerve` of every `U : FiniteOpenCover Y` is
an edge-path connected complex. -/
theorem isConnectedComplex_nerve [ConnectedSpace Y] (U : FiniteOpenCover Y) :
    U.nerve.IsConnectedComplex := by
  -- Step 1: Pick a basepoint `y₀ : Y` and a covering open `U.opens i₀` with base component `c₀`.
  have hcov : ∀ y : Y, ∃ i : ULift.{u} (Fin U.n), y ∈ U.opens i := fun y ↦ by
    have hy : y ∈ (⊤ : TopologicalSpace.Opens Y) := trivial
    rw [← U.isOpenCover.iSup_eq_top, TopologicalSpace.Opens.mem_iSup] at hy
    exact hy
  obtain ⟨y₀⟩ := ‹ConnectedSpace Y›.toNonempty
  obtain ⟨i₀, hi₀⟩ := hcov y₀
  have hv₀ : i₀ ∈ U.nerve.vertices :=
    PreAbstractSimplicialComplex.mem_vertices_coverNerve_iff.mpr ⟨y₀, hi₀⟩
  let a₀ : U.nerve.vertices := ⟨i₀, hv₀⟩
  let c₀ : U.nerve.SimplicialComponents := Quot.mk U.nerve.EdgePathRel a₀
  rw [PreAbstractSimplicialComplex.isConnectedComplex_iff]
  refine ⟨⟨a₀⟩, ⟨fun c₁ c₂ ↦ ?_⟩⟩
  suffices hall : ∀ b : U.nerve.vertices, Quot.mk U.nerve.EdgePathRel b = c₀ by
    rcases Quot.exists_rep c₁ with ⟨u₁, rfl⟩
    rcases Quot.exists_rep c₂ with ⟨u₂, rfl⟩
    exact (hall u₁).trans (hall u₂).symm
  -- Step 2: Partition `Y` into the union `A` of opens in component `c₀` and `B` of all others.
  intro b
  let A : Set Y := ⋃ (u : U.nerve.vertices) (_ : Quot.mk U.nerve.EdgePathRel u = c₀),
    (U.opens u.val : Set Y)
  let B : Set Y := ⋃ (u : U.nerve.vertices) (_ : Quot.mk U.nerve.EdgePathRel u ≠ c₀),
    (U.opens u.val : Set Y)
  have hA_open : IsOpen A :=
    isOpen_iUnion fun u : U.nerve.vertices ↦ isOpen_iUnion fun _ ↦ (U.opens u.val).isOpen
  have hB_open : IsOpen B :=
    isOpen_iUnion fun u : U.nerve.vertices ↦ isOpen_iUnion fun _ ↦ (U.opens u.val).isOpen
  have hAB_univ : (Set.univ : Set Y) ⊆ A ∪ B := by
    intro y _
    obtain ⟨k, hk⟩ := hcov y
    let uk : U.nerve.vertices :=
      ⟨k, PreAbstractSimplicialComplex.mem_vertices_coverNerve_iff.mpr ⟨y, hk⟩⟩
    by_cases hck : Quot.mk U.nerve.EdgePathRel uk = c₀
    · exact Or.inl (Set.mem_iUnion.mpr ⟨uk, Set.mem_iUnion.mpr ⟨hck, hk⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨uk, Set.mem_iUnion.mpr ⟨hck, hk⟩⟩)
  have hA_ne : (Set.univ ∩ A).Nonempty :=
    ⟨y₀, Set.mem_univ y₀, Set.mem_iUnion.mpr ⟨a₀, Set.mem_iUnion.mpr ⟨rfl, hi₀⟩⟩⟩
  have hdisj : Set.univ ∩ (A ∩ B) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨-, hyA, hyB⟩
    obtain ⟨u, hu_rest⟩ := Set.mem_iUnion.mp hyA
    obtain ⟨hu_eq, hyu⟩ := Set.mem_iUnion.mp hu_rest
    obtain ⟨v, hv_rest⟩ := Set.mem_iUnion.mp hyB
    obtain ⟨hv_ne, hyv⟩ := Set.mem_iUnion.mp hv_rest
    have hface : ({u.val, v.val} : Finset _) ∈ U.nerve :=
      ⟨Finset.insert_nonempty _ _, y, Set.mem_iInter₂.mpr fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hyu
        · rw [Finset.mem_singleton.mp hk']; exact hyv⟩
    have hsame := U.nerve.component_eq_of_mem_face hface (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact hv_ne (hsame.symm.trans hu_eq)
  -- Step 3: Connectedness of `Y` forces `B` to be empty, so every vertex lies in component `c₀`.
  by_contra hb_ne
  obtain ⟨yb, hyb⟩ := PreAbstractSimplicialComplex.mem_vertices_coverNerve_iff.mp b.property
  have hB_ne : (Set.univ ∩ B).Nonempty :=
    ⟨yb, Set.mem_univ yb, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb_ne, hyb⟩⟩⟩
  obtain ⟨z, hz⟩ := isPreconnected_univ A B hA_open hB_open hAB_univ hA_ne hB_ne
  exact Set.eq_empty_iff_forall_notMem.mp hdisj z hz

end TauCeti.Topology.FiniteOpenCover

namespace AlgebraicTopology

open PreAbstractSimplicialComplex TauCeti.Topology
open PaperLib.AlgebraicTopology (InverseLimit inverseLimitProj)

section CechHomologyCohomology

variable {Y : Type u} [TopologicalSpace Y]

/-- Transition map `H_q(N(V); G) → H_q(N(U); G)` induced by cover refinement `U ≤ V`. -/
abbrev cechHomologyTransition (G : Type w) [AddCommGroup G] (q : ℕ)
    ⦃U V : FiniteOpenCover Y⦄ (hUV : U ≤ V) :
    V.nerve.OrientedHomology G q →ₗ[ℤ] U.nerve.OrientedHomology G q :=
  coverRefinementHomologyMap ((FiniteOpenCover.le_iff_isCoverRefinement U V).mp hUV) G q

/-- Reflexive Čech homology transition maps are the identity. -/
theorem cechHomologyTransition_id (G : Type w) [AddCommGroup G] (q : ℕ)
    (U : FiniteOpenCover Y) :
    cechHomologyTransition G q (le_refl U) = LinearMap.id :=
  coverRefinementHomologyMap_id _ G q

/-- Composition law for Čech homology transition maps. -/
theorem cechHomologyTransition_comp (G : Type w) [AddCommGroup G] (q : ℕ)
    ⦃U₁ U₂ U₃ : FiniteOpenCover Y⦄ (h₁₂ : U₁ ≤ U₂) (h₂₃ : U₂ ≤ U₃) :
    (cechHomologyTransition G q h₁₂).comp (cechHomologyTransition G q h₂₃) =
      cechHomologyTransition G q (h₁₂.trans h₂₃) :=
  coverRefinementHomologyMap_comp _ _ G q

/-- Transition map `H^q(N(U); G) → H^q(N(V); G)` induced by cover refinement `U ≤ V`. -/
abbrev cechCohomologyTransition (G : Type w) [AddCommGroup G] (q : ℕ)
    (U V : FiniteOpenCover Y) (hUV : U ≤ V) :
    U.nerve.OrientedCohomology G q →ₗ[ℤ] V.nerve.OrientedCohomology G q :=
  coverRefinementCohomologyMap ((FiniteOpenCover.le_iff_isCoverRefinement U V).mp hUV) G q

/-- Reflexive Čech cohomology transition maps are the identity. -/
theorem cechCohomologyTransition_id (G : Type w) [AddCommGroup G] (q : ℕ)
    (U : FiniteOpenCover Y) :
    cechCohomologyTransition G q U U (le_refl U) = LinearMap.id :=
  coverRefinementCohomologyMap_id _ G q

/-- Composition law for Čech cohomology transition maps. -/
theorem cechCohomologyTransition_comp (G : Type w) [AddCommGroup G] (q : ℕ)
    (U₁ U₂ U₃ : FiniteOpenCover Y) (h₁₂ : U₁ ≤ U₂) (h₂₃ : U₂ ≤ U₃) :
    (cechCohomologyTransition G q U₂ U₃ h₂₃).comp (cechCohomologyTransition G q U₁ U₂ h₁₂) =
      cechCohomologyTransition G q U₁ U₃ (h₁₂.trans h₂₃) :=
  coverRefinementCohomologyMap_comp _ _ G q

end CechHomologyCohomology

section CechCohomologyDefs

/-- Wallace's finite-open-cover `q`-th Čech homology `Ȟ_q(Y; G) = varprojlim_U H_q(N(U); G)`. -/
abbrev CechHomology (Y : Type u) [TopologicalSpace Y] (G : Type w) [AddCommGroup G] (q : ℕ) :
    Type (max u w) :=
  InverseLimit (cechHomologyTransition (Y := Y) G q)

/-- Cofinal-subfamily isomorphism for `CechHomology Y G q` along any monotone cofinal family
`c : J → FiniteOpenCover Y`. -/
def cechHomologyCofinalEquiv {Y : Type u} [TopologicalSpace Y] {J : Type*} [Preorder J]
    [IsDirectedOrder J] {c : J → FiniteOpenCover Y} (hc_mono : Monotone c)
    (hc_cofinal : ∀ U : FiniteOpenCover Y, ∃ j : J, U ≤ c j)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    CechHomology Y G q ≃ₗ[ℤ]
      InverseLimit (M := fun j ↦ (c j).nerve.OrientedHomology G q)
        (fun ⦃_ _⦄ h ↦ cechHomologyTransition G q (hc_mono h)) :=
  InverseLimit.cofinalEquiv (cechHomologyTransition G q) (cechHomologyTransition_id G q)
    (cechHomologyTransition_comp G q) hc_mono hc_cofinal

/-- Finite-open-cover `q`-th Čech cohomology group `Ȟ^q(Y; G) = varinjlim_U H^q(N(U); G)`. -/
abbrev CechCohomology (Y : Type u) [TopologicalSpace Y] (G : Type w) [AddCommGroup G] (q : ℕ) :
    Type (max u w) :=
  @Module.DirectLimit ℤ _ (FiniteOpenCover Y) _
    (fun U : FiniteOpenCover Y ↦ U.nerve.OrientedCohomology G q) _ _
    (cechCohomologyTransition (Y := Y) G q)
    (Classical.typeDecidableEq (FiniteOpenCover Y))

/-- Cofinal-subfamily isomorphism for `CechCohomology Y G q` along any monotone cofinal family
`c : J → FiniteOpenCover Y`. -/
def cechCohomologyCofinalEquiv {Y : Type u} [TopologicalSpace Y] {J : Type*} [Preorder J]
    [DecidableEq J] [IsDirectedOrder J] {c : J → FiniteOpenCover Y}
    (hc_mono : Monotone c) (hc_cofinal : ∀ U : FiniteOpenCover Y, ∃ j : J, U ≤ c j)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    Module.DirectLimit (fun j ↦ (c j).nerve.OrientedCohomology G q)
        (fun j₁ j₂ h ↦ cechCohomologyTransition G q (c j₁) (c j₂) (hc_mono h)) ≃ₗ[ℤ]
      CechCohomology Y G q :=
  let _ : DecidableEq (FiniteOpenCover Y) := Classical.typeDecidableEq (FiniteOpenCover Y)
  directLimitCofinalEquiv (cechCohomologyTransition G q)
    (cechCohomologyTransition_id G q) (cechCohomologyTransition_comp G q) hc_mono hc_cofinal

end CechCohomologyDefs

/-! ### 4. Connected-space zeroth Čech homology and `PUnit` benchmarks -/

section ConnectedAndBenchmarks

open PreAbstractSimplicialComplex TauCeti.Topology

private lemma isConnectedComplex_orientedHomologyZeroEquiv_map {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.IsConnectedComplex) (hL : L.IsConnectedComplex) (f : SimplicialMap K L)
    (G : Type w) [AddCommGroup G] (x : K.OrientedHomology G 0) :
    hL.orientedHomologyZeroEquiv G (orientedHomologyMap f G 0 x) =
      hK.orientedHomologyZeroEquiv G x := by
  have hl : (hL.orientedHomologyZeroEquiv G).toLinearMap.comp
      ((orientedHomologyMap f G 0).comp (K.orientedHomologyZeroEquiv G).symm.toLinearMap) =
      (hK.orientedHomologyZeroEquiv G).toLinearMap.comp
        (K.orientedHomologyZeroEquiv G).symm.toLinearMap :=
    Finsupp.lhom_ext fun c g ↦ by
      rcases Quot.exists_rep c with ⟨u, rfl⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [K.orientedHomologyZeroEquiv_symm_single G u g,
        hK.orientedHomologyZeroEquiv_mk_orientedSimplexChain G (OrderedSimplex.ofVertex u) g,
        orientedHomologyMap_mk, orientedChainMap_orientedSimplexChain]
      let fu : L.OrderedSimplex 0 :=
          OrderedSimplex.ofVertex ⟨f u.val, f.map_mem_vertices u.property⟩
      have hfu : f ∘ (OrderedSimplex.ofVertex u : K.OrderedSimplex 0) = fu := by
        ext i; fin_cases i; simp [fu]
      have hmk : (⟨L.orientedTupleChain G (f ∘ OrderedSimplex.ofVertex u) g,
          map_mem_ker_orientedOutBoundary f G
            (x := K.orientedSimplexChain G (OrderedSimplex.ofVertex u) g)
            (LinearMap.mem_ker.mpr rfl)⟩ :
            LinearMap.ker (L.orientedOutBoundary G 0)) =
          ⟨L.orientedSimplexChain G fu g, LinearMap.mem_ker.mpr rfl⟩ := by
        apply Subtype.ext; rw [hfu, orientedTupleChain_coe_orderedSimplex]
      rw [hmk, hL.orientedHomologyZeroEquiv_mk_orientedSimplexChain G fu g]
  have happ := LinearMap.congr_fun hl (K.orientedHomologyZeroEquiv G x)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      using happ

/-- On any connected topological space `Y`, `Ȟ_0(Y; G) ≃ₗ[ℤ] G`. -/
def cechHomologyZeroConnectedEquiv (Y : Type u) [TopologicalSpace Y] [ConnectedSpace Y]
    (G : Type w) [AddCommGroup G] : CechHomology Y G 0 ≃ₗ[ℤ] G := by
  -- Step 1: Identify each cover's `H_0(N(U); G)` with `G` compatibly with transitions.
  let U₀ : FiniteOpenCover Y := default
  let e (U : FiniteOpenCover Y) : U.nerve.OrientedHomology G 0 ≃ₗ[ℤ] G :=
    (U.isConnectedComplex_nerve).orientedHomologyZeroEquiv G
  have he : ∀ ⦃U V : FiniteOpenCover Y⦄ (hUV : U ≤ V) (x : V.nerve.OrientedHomology G 0),
      e U (cechHomologyTransition G 0 hUV x) = e V x := by
    intro U V hUV x
    classical
    let href := (FiniteOpenCover.le_iff_isCoverRefinement U V).mp hUV
    let φ := fun j ↦ Classical.choose (href j)
    have hφ := fun j ↦ Classical.choose_spec (href j)
    dsimp only [cechHomologyTransition, e]
    rw [coverRefinementHomologyMap_eq href φ hφ]
    exact isConnectedComplex_orientedHomologyZeroEquiv_map V.isConnectedComplex_nerve
      U.isConnectedComplex_nerve (coverNerveMap φ hφ) G x
  -- Step 2: Project onto the default cover `U₀` and build the constant-thread inverse.
  exact LinearEquiv.ofLinearMap
    ((e U₀).toLinearMap.comp (inverseLimitProj _ U₀))
    { toFun := fun g ↦ ⟨fun U ↦ (e U).symm g, fun U V hUV ↦
        (e U).injective (by rw [he hUV, (e V).apply_symm_apply, (e U).apply_symm_apply])⟩
      map_add' := fun a b ↦ by ext U; exact map_add (e U).symm a b
      map_smul' := fun n a ↦ by ext U; exact map_smul (e U).symm n a }
    (LinearMap.ext fun g ↦ by simp)
    (LinearMap.ext fun x ↦ by
      ext U
      obtain ⟨W, hUW, hU₀W⟩ := exists_ge_ge U U₀
      apply (e U).injective
      change e U ((e U).symm (e U₀ (x.val U₀))) = e U (x.val U)
      rw [(e U).apply_symm_apply, ← x.property hU₀W, ← x.property hUW, he hU₀W, he hUW])

private lemma punit_default_cofinal (U : FiniteOpenCover PUnit.{u + 1}) :
    U ≤ (default : FiniteOpenCover PUnit.{u + 1}) := by
  rw [FiniteOpenCover.le_iff_isCoverRefinement]
  intro _
  have hy : PUnit.unit ∈ (⊤ : TopologicalSpace.Opens PUnit.{u + 1}) := trivial
  rw [← U.isOpenCover.iSup_eq_top, TopologicalSpace.Opens.mem_iSup] at hy
  obtain ⟨i₀, hi₀⟩ := hy
  refine ⟨i₀, fun p _ ↦ ?_⟩
  cases p; exact hi₀

private lemma subsingleton_default_nerve_punit_succ (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton (((default : FiniteOpenCover PUnit.{u + 1}).nerve).OrientedHomology G (q + 1)) ∧
      Subsingleton
        (((default : FiniteOpenCover PUnit.{u + 1}).nerve).OrientedCohomology G (q + 1)) := by
  have hdim : ∀ σ ∈ (default : FiniteOpenCover PUnit.{u + 1}).nerve, σ.card ≤ q + 1 := by
    intro σ _
    have hle : σ.card ≤ Fintype.card (ULift (Fin 1)) := Finset.card_le_univ σ
    rw [Fintype.card_ulift, Fintype.card_fin] at hle
    omega
  exact ⟨subsingleton_orientedHomology_of_card_le G hdim,
    subsingleton_orientedCohomology_of_card_le G hdim⟩

/-- Positive-degree Čech homology of `PUnit` vanishes. -/
theorem subsingleton_cechHomology_punit_succ (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton (CechHomology PUnit.{u + 1} G (q + 1)) := by
  let e := cechHomologyCofinalEquiv (J := Unit)
    (c := fun _ ↦ (default : FiniteOpenCover PUnit.{u + 1}))
    (fun _ _ _ ↦ le_rfl) (fun U ↦ ⟨(), punit_default_cofinal U⟩) G (q + 1)
  have instSub : Subsingleton
      (((default : FiniteOpenCover PUnit.{u + 1}).nerve).OrientedHomology G (q + 1)) :=
    (subsingleton_default_nerve_punit_succ G q).1
  refine e.toEquiv.subsingleton_congr.mpr ⟨fun x y ↦ ?_⟩
  ext u; exact Subsingleton.elim _ _

/-- Positive-degree Čech cohomology of `PUnit` vanishes. -/
theorem subsingleton_cechCohomology_punit_succ (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton (CechCohomology PUnit.{u + 1} G (q + 1)) := by
  let e := cechCohomologyCofinalEquiv (J := Unit)
    (c := fun _ ↦ (default : FiniteOpenCover PUnit.{u + 1}))
    (fun _ _ _ ↦ le_rfl) (fun U ↦ ⟨(), punit_default_cofinal U⟩) G (q + 1)
  have instSub : Subsingleton
      (((default : FiniteOpenCover PUnit.{u + 1}).nerve).OrientedCohomology G (q + 1)) :=
    (subsingleton_default_nerve_punit_succ G q).2
  refine e.symm.toEquiv.subsingleton_congr.mpr ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨⟩, a, rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨⟨⟩, b, rfl⟩ := Module.DirectLimit.exists_of y
  rw [Subsingleton.elim a b]

/-- Zeroth integral Čech homology of `PUnit` has rank `1`. -/
theorem finrank_cechHomology_punit_zero :
    Module.finrank ℤ (CechHomology PUnit.{u + 1} ℤ 0) = 1 := by
  rw [(cechHomologyZeroConnectedEquiv PUnit.{u + 1} ℤ).finrank_eq, Module.finrank_self]

end ConnectedAndBenchmarks

end AlgebraicTopology
