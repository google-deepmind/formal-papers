/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Singular.CompactSupport.EulerChar
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
public import TauCeti.Topology.Algebra.Projectivization

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SemialgebraicTriangulation
import PaperLib.AlgebraicTopology.Singular.CompactSupport.SimplicialComplement
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import TauCeti.Geometry.RealAlgebraic.HermitianProjectorEmbedding
import TauCeti.Geometry.RealAlgebraic.ProjectorEmbedding

/-!
# Locally closed semialgebraic spaces and compactly supported Euler characteristic

A topological space `X` is **locally closed semialgebraic**
(`PaperLib.TopCat.IsLocallyClosedSemialgebraic X`)
if it is homeomorphic to a difference `S \ T` of a compact semialgebraic subset `S ⊆ (Fin n → ℝ)`
and a closed semialgebraic subset `T ⊆ S`.

Using compact semialgebraic triangulation
(`AlgebraicGeometry.exists_triangulation_compact_semialgebraic`)
and the compactly supported cohomology of simplicial complements
(`PaperLib.AbstractSimplicialComplex.compactSupportCohomologyComplementIso`), every locally closed
semialgebraic space is cohomologically tame
(`PaperLib.TopCat.IsLocallyClosedSemialgebraic.isCohomologicallyTame`)
and satisfies closed–open scissor additivity (`PaperLib.TopCat.compactSupportEulerChar_diff_eq_add`,
`PaperLib.TopCat.compactSupportEulerChar_eq_add_of_isClosed_semialgebraic`).

We further show that the locally closed semialgebraic class is closed under disjoint unions (`⊕`)
and products (`×`) with product multiplicativity `χ_c(X × Y) = χ_c(X) * χ_c(Y)`, and contains
`ℝ^d`, `ℂ^d`, `ℙ ℝ (Fin N → ℝ)`, and `ℙ ℂ (Fin N → ℂ)` with their standard compactly supported
Euler characteristics.

## Main definitions

* `PaperLib.TopCat.IsLocallyClosedSemialgebraic`: predicate asserting `X ≃ₜ ↥(S \ T)` for compact
  semialgebraic `S ⊆ (Fin n → ℝ)` and closed semialgebraic `T ⊆ S`.

## Main results

* `PaperLib.TopCat.isLocallyClosedSemialgebraic_def`,
  `PaperLib.Homeomorph.isLocallyClosedSemialgebraic_iff`,
  `PaperLib.TopCat.IsLocallyClosedSemialgebraic.of_homeomorph`,
  `PaperLib.TopCat.IsLocallyClosedSemialgebraic.t2Space`,
  `PaperLib.TopCat.IsLocallyClosedSemialgebraic.finiteCWType`: definition, homeomorphism invariance,
  Hausdorff property, and finite CW type in the compact case.
* `PaperLib.TopCat.IsLocallyClosedSemialgebraic.isCohomologicallyTame`: every locally closed
  semialgebraic space is cohomologically tame.
* `PaperLib.TopCat.compactSupportEulerChar_diff_eq_add` and
  `PaperLib.TopCat.compactSupportEulerChar_eq_add_of_isClosed_semialgebraic`: scissor additivity.
* `PaperLib.TopCat.IsLocallyClosedSemialgebraic.sum`,
  `PaperLib.TopCat.compactSupportEulerChar_sum_of_isLocallyClosedSemialgebraic`,
  `PaperLib.TopCat.IsLocallyClosedSemialgebraic.prod`, and
  `PaperLib.TopCat.IsLocallyClosedSemialgebraic.compactSupportEulerChar_prod`: closure under sums
  and products and additivity/multiplicativity of `χ_c`.
* `PaperLib.TopCat.isLocallyClosedSemialgebraic_real`,
  `PaperLib.TopCat.compactSupportEulerChar_real`,
  `PaperLib.TopCat.isLocallyClosedSemialgebraic_complex`,
  `PaperLib.TopCat.compactSupportEulerChar_complex`,
  `PaperLib.TopCat.isLocallyClosedSemialgebraic_pi_real`,
  `PaperLib.TopCat.compactSupportEulerChar_pi_real`,
  `PaperLib.TopCat.isLocallyClosedSemialgebraic_pi_complex`,
  `PaperLib.TopCat.compactSupportEulerChar_pi_complex`,
  `PaperLib.TopCat.isLocallyClosedSemialgebraic_projectivization_real`,
  `PaperLib.TopCat.compactSupportEulerChar_projectivization_real`,
  `PaperLib.TopCat.isLocallyClosedSemialgebraic_projectivization_complex`,
  `PaperLib.TopCat.compactSupportEulerChar_projectivization_complex`: affine and projective spaces.

## References

* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* L. van den Dries, *Tame Topology and o-Minimal Structures*, Cambridge University Press, 1998,
  DOI `10.1017/cbo9780511525919`.
* W. Fulton, *Introduction to Toric Varieties*, Princeton University Press, 1993,
  DOI `10.1515/9781400882526`.
* Trevor Hyde, *Euler characteristic of the space of real multivariate irreducible polynomials*,
  arXiv:2011.05572 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Module Set TopologicalSpace Topology TauCeti
open scoped LinearAlgebra.Projectivization

namespace PaperLib

open _root_.AbstractSimplicialComplex

namespace TopCat

/-! ### 1. Definition and homeomorphism invariance -/

/-- A topological space `X` is **locally closed semialgebraic** if it is homeomorphic to `S \ T`
for some compact semialgebraic subset `S ⊆ (Fin n → ℝ)` and closed semialgebraic subset `T ⊆ S`. -/
@[expose]
def IsLocallyClosedSemialgebraic (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (n : ℕ) (S T : Set (Fin n → ℝ)),
    IsCompact S ∧ IsSemialgebraic S ∧ T ⊆ S ∧ IsClosed T ∧ IsSemialgebraic T ∧
      Nonempty (X ≃ₜ ↥(S \ T))

/-- Definitional unfolding of `PaperLib.TopCat.IsLocallyClosedSemialgebraic`. -/
theorem isLocallyClosedSemialgebraic_def (X : Type) [TopologicalSpace X] :
    IsLocallyClosedSemialgebraic X ↔
      ∃ (n : ℕ) (S T : Set (Fin n → ℝ)),
        IsCompact S ∧ IsSemialgebraic S ∧ T ⊆ S ∧ IsClosed T ∧ IsSemialgebraic T ∧
          Nonempty (X ≃ₜ ↥(S \ T)) :=
  Iff.rfl

/-- A difference `S \ T` of a compact semialgebraic set `S` and a closed semialgebraic subset
`T ⊆ S` is locally closed semialgebraic. -/
theorem isLocallyClosedSemialgebraic_diff {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S) (hTsub : T ⊆ S) (hTclosed : IsClosed T)
    (hTsa : IsSemialgebraic T) :
    IsLocallyClosedSemialgebraic ↥(S \ T) :=
  ⟨n, S, T, hScomp, hSsa, hTsub, hTclosed, hTsa, ⟨Homeomorph.refl _⟩⟩

/-- Any compact semialgebraic subset `S ⊆ (Fin n → ℝ)` is locally closed semialgebraic. -/
theorem isLocallyClosedSemialgebraic_of_isCompact_isSemialgebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S) : IsLocallyClosedSemialgebraic ↥S :=
  ⟨n, S, ∅, hScomp, hSsa, empty_subset S, isClosed_empty, isSemialgebraic_empty,
    ⟨Homeomorph.setCongr Set.sdiff_empty.symm⟩⟩

end TopCat

namespace Homeomorph

/-- Homeomorphic spaces have the same `PaperLib.TopCat.IsLocallyClosedSemialgebraic` property. -/
theorem isLocallyClosedSemialgebraic_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopCat.IsLocallyClosedSemialgebraic X ↔ TopCat.IsLocallyClosedSemialgebraic Y :=
  ⟨fun ⟨n, S, T, h1, h2, h3, h4, h5, ⟨Φ⟩⟩ ↦ ⟨n, S, T, h1, h2, h3, h4, h5, ⟨e.symm.trans Φ⟩⟩,
   fun ⟨n, S, T, h1, h2, h3, h4, h5, ⟨Φ⟩⟩ ↦ ⟨n, S, T, h1, h2, h3, h4, h5, ⟨e.trans Φ⟩⟩⟩

end Homeomorph

namespace TopCat

/-- Transport `IsLocallyClosedSemialgebraic` along a homeomorphism. -/
theorem IsLocallyClosedSemialgebraic.of_homeomorph {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsLocallyClosedSemialgebraic X)
    (e : X ≃ₜ Y) : IsLocallyClosedSemialgebraic Y :=
  (Homeomorph.isLocallyClosedSemialgebraic_iff e).mp hX

/-- Every locally closed semialgebraic space is Hausdorff. -/
theorem IsLocallyClosedSemialgebraic.t2Space {X : Type} [TopologicalSpace X]
    (hX : IsLocallyClosedSemialgebraic X) : T2Space X := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨Φ⟩⟩ := hX
  exact Φ.isEmbedding.t2Space

private theorem finiteCWType_of_isCompact_isSemialgebraic {n : ℕ} {A : Set (Fin n → ℝ)}
    (hAcomp : IsCompact A) (hAsa : IsSemialgebraic A) : TauCeti.FiniteCWType ↥A := by
  obtain ⟨m, K, Ψ, _, _, _⟩ := AlgebraicGeometry.exists_triangulation_compact_semialgebraic
    hAcomp hAsa (k := 0) (T := Fin.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  exact Ψ.symm.finiteCWType

/-- Every compact locally closed semialgebraic space has `TauCeti.FiniteCWType`. -/
theorem IsLocallyClosedSemialgebraic.finiteCWType {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : IsLocallyClosedSemialgebraic X) : TauCeti.FiniteCWType X := by
  obtain ⟨_, S, T, _, hSsa, _, _, hTsa, ⟨Φ⟩⟩ := hX
  have hSTcomp : IsCompact (S \ T) := by
    rw [← Subtype.range_coe (s := S \ T), ← Φ.surjective.range_comp Subtype.val]
    exact isCompact_range (continuous_subtypeVal.comp Φ.continuous)
  have : TauCeti.FiniteCWType ↥(S \ T) :=
    finiteCWType_of_isCompact_isSemialgebraic hSTcomp (hSsa.sdiff hTsa)
  exact Φ.finiteCWType

/-! ### 2. Triangulation, tameness, and scissor additivity -/

private def simplicialComplementHomeomorphOfTriangulation {n : ℕ} {S T : Set (Fin n → ℝ)}
    {m : ℕ} {K : AbstractSimplicialComplex (Fin m)} (Φ : Realization K ≃ₜ S)
    {P : PreAbstractSimplicialComplex (Fin m)}
    (hP_iff : ∀ x : Realization K, (Φ x : Fin n → ℝ) ∈ T ↔ x.val.support ∈ P) :
    ↥{y : Realization K | y.val.support ∉ P} ≃ₜ ↥(S \ T) where
  toFun y := ⟨(Φ y.val).val, (Φ y.val).property, fun hT ↦ y.property ((hP_iff y.val).mp hT)⟩
  invFun z := ⟨Φ.symm ⟨z.val, z.property.1⟩, fun hP ↦ z.property.2 (by
    have hmem := (hP_iff (Φ.symm ⟨z.val, z.property.1⟩)).mpr hP
    rwa [Φ.apply_symm_apply] at hmem)⟩
  left_inv y := Subtype.ext (Φ.symm_apply_apply y.val)
  right_inv z := Subtype.ext (by
    dsimp only
    exact congrArg Subtype.val (Φ.apply_symm_apply ⟨z.val, z.property.1⟩))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def simplicialDiffHomeomorphOfTriangulation {n : ℕ} {S T₁ T₂ : Set (Fin n → ℝ)}
    (hT₁S : T₁ ⊆ S) {m : ℕ} {K : AbstractSimplicialComplex (Fin m)} (Φ : Realization K ≃ₜ S)
    {P₁ P₂ : PreAbstractSimplicialComplex (Fin m)}
    (hP₁_iff : ∀ x : Realization K, (Φ x : Fin n → ℝ) ∈ T₁ ↔ x.val.support ∈ P₁)
    (hP₂_iff : ∀ x : Realization K, (Φ x : Fin n → ℝ) ∈ T₂ ↔ x.val.support ∈ P₂) :
    ↥{y : Realization K | y.val.support ∈ P₁ ∧ y.val.support ∉ P₂} ≃ₜ ↥(T₁ \ T₂) where
  toFun y := ⟨(Φ y.val).val, (hP₁_iff y.val).mpr y.property.1, fun hT₂ ↦ y.property.2
      ((hP₂_iff y.val).mp hT₂)⟩
  invFun z := ⟨Φ.symm ⟨z.val, hT₁S z.property.1⟩,
    (hP₁_iff (Φ.symm ⟨z.val, hT₁S z.property.1⟩)).mp (by
      have hval : (Φ (Φ.symm ⟨z.val, hT₁S z.property.1⟩) : Fin n → ℝ) = z.val :=
        congrArg Subtype.val (Φ.apply_symm_apply ⟨z.val, hT₁S z.property.1⟩)
      rw [hval]
      exact z.property.1),
    fun hP₂ ↦ z.property.2 (by
      have hmem := (hP₂_iff (Φ.symm ⟨z.val, hT₁S z.property.1⟩)).mpr hP₂
      rwa [Φ.apply_symm_apply] at hmem)⟩
  left_inv y := Subtype.ext (Φ.symm_apply_apply y.val)
  right_inv z := Subtype.ext (by
    dsimp only
    exact congrArg Subtype.val (Φ.apply_symm_apply ⟨z.val, hT₁S z.property.1⟩))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Every locally closed semialgebraic space is cohomologically tame. -/
theorem IsLocallyClosedSemialgebraic.isCohomologicallyTame {X : Type} [TopologicalSpace X]
    (hX : IsLocallyClosedSemialgebraic X) : IsCohomologicallyTame X := by
  obtain ⟨n, S, T, hScomp, hSsa, hTsub, hTclosed, hTsa, ⟨Φ_X⟩⟩ := hX
  obtain ⟨m, K, Ψ, P, _, hP_iff⟩ := AlgebraicGeometry.exists_triangulation_compact_semialgebraic
    hScomp hSsa (k := 1) (T := fun _ ↦ T) (fun _ ↦ hTsub) (fun _ ↦ hTclosed) (fun _ ↦ hTsa)
  let e := simplicialComplementHomeomorphOfTriangulation Ψ (hP_iff 0)
  have htame_sim : IsCohomologicallyTame ↥{y : Realization K | y.val.support ∉ P 0} :=
    ⟨fun k ↦
      AbstractSimplicialComplex.finite_compactSupportCohomology_complement K (P 0) ℚ k,
     AbstractSimplicialComplex.eventually_isZero_compactSupportCohomology_complement K (P 0) ℚ⟩
  exact (Homeomorph.isCohomologicallyTame_iff (Φ_X.trans e.symm)).mpr htame_sim

/-- **Scissor additivity for nested closed semialgebraic subsets**: for `T₂ ⊆ T₁ ⊆ S` with `S`
compact semialgebraic and `T₁, T₂` closed semialgebraic,
`χ_c(S \ T₂) = χ_c(T₁ \ T₂) + χ_c(S \ T₁)`. -/
theorem compactSupportEulerChar_diff_eq_add {n : ℕ} {S T₁ T₂ : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hT₂T₁ : T₂ ⊆ T₁) (hT₁S : T₁ ⊆ S) (hT₁closed : IsClosed T₁) (hT₂closed : IsClosed T₂)
    (hT₁sa : IsSemialgebraic T₁) (hT₂sa : IsSemialgebraic T₂) :
    compactSupportEulerChar ↥(S \ T₂) =
      compactSupportEulerChar ↥(T₁ \ T₂) + compactSupportEulerChar ↥(S \ T₁) := by
  let T : Fin 2 → Set (Fin n → ℝ) := ![T₁, T₂]
  have hTsub : ∀ j : Fin 2, T j ⊆ S := fun j ↦ by
    fin_cases j
    · exact hT₁S
    · exact hT₂T₁.trans hT₁S
  have hTclosed : ∀ j : Fin 2, IsClosed (T j) := fun j ↦ by
    fin_cases j
    · exact hT₁closed
    · exact hT₂closed
  have hTsa : ∀ j : Fin 2, IsSemialgebraic (T j) := fun j ↦ by
    fin_cases j
    · exact hT₁sa
    · exact hT₂sa
  obtain ⟨m, K, Ψ, P, hP_sub, hP_iff⟩ :=
    AlgebraicGeometry.exists_triangulation_compact_semialgebraic
    hScomp hSsa hTsub hTclosed hTsa
  have hP_le : P 1 ≤ P 0 := by
    intro σ hσ
    have hσK : σ ∈ K := hP_sub 1 hσ
    let b := AlgebraicGeometry.simplexBarycenter (K.isRelLowerSet_faces hσK).1
    let x : Realization K := faceInclusion K ⟨σ, hσK⟩ b
    have hx : x.val.support = σ := by
      rw [faceInclusion_val]
      exact AlgebraicGeometry.support_simplexBarycenter (K.isRelLowerSet_faces hσK).1
    have hmem2 : (Ψ x : Fin n → ℝ) ∈ T₂ := (hP_iff 1 x).mpr (hx ▸ hσ)
    have hmem1 : (Ψ x : Fin n → ℝ) ∈ T₁ := hT₂T₁ hmem2
    have h0 := (hP_iff 0 x).mp hmem1
    rwa [hx] at h0
  let e₂ := simplicialComplementHomeomorphOfTriangulation Ψ (hP_iff 1)
  let e₁ := simplicialComplementHomeomorphOfTriangulation Ψ (hP_iff 0)
  let e₁₂ := simplicialDiffHomeomorphOfTriangulation hT₁S Ψ (hP_iff 0) (hP_iff 1)
  change compactSupportEulerChar ↥(S \ T 1) =
    compactSupportEulerChar ↥(T₁ \ T 1) + compactSupportEulerChar ↥(S \ T 0)
  rw [← Homeomorph.compactSupportEulerChar_eq e₂, ← Homeomorph.compactSupportEulerChar_eq e₁,
    ← Homeomorph.compactSupportEulerChar_eq e₁₂, compactSupportEulerChar_def,
    compactSupportEulerChar_def, compactSupportEulerChar_def]
  exact AbstractSimplicialComplex.finsum_finrank_compactSupportCohomology_compl_eq_add_of_le
    K hP_le ℚ

/-- **Closed–open scissor additivity** in a locally closed semialgebraic model: if
`Φ : X ≃ₜ ↥(S \ T)` models `X` and `Z : Set X` is closed in `X` with `Subtype.val '' (Φ '' Z)`
semialgebraic in `Fin n → ℝ`, then `Z` and `(Zᶜ : Set X)` are locally closed semialgebraic and
`χ_c(X) = χ_c(Z) + χ_c(Zᶜ)`. -/
theorem compactSupportEulerChar_eq_add_of_isClosed_semialgebraic {X : Type} [TopologicalSpace X]
    {n : ℕ} {S T : Set (Fin n → ℝ)} (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hTsub : T ⊆ S) (hTclosed : IsClosed T) (hTsa : IsSemialgebraic T)
    (Φ : X ≃ₜ ↥(S \ T)) {Z : Set X} (hZclosed : IsClosed Z)
    (hZsa : IsSemialgebraic (Subtype.val '' (Φ '' Z))) :
    IsLocallyClosedSemialgebraic Z ∧ IsLocallyClosedSemialgebraic (Zᶜ : Set X) ∧
      compactSupportEulerChar X =
        compactSupportEulerChar Z + compactSupportEulerChar (Zᶜ : Set X) := by
  let A : Set (Fin n → ℝ) := Subtype.val '' (Φ '' Z)
  let T₁ : Set (Fin n → ℝ) := closure A ∪ T
  have hA_sub : A ⊆ S \ T := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hT₁_sub : T₁ ⊆ S :=
    union_subset (hScomp.isClosed.closure_subset_iff.mpr (hA_sub.trans sdiff_subset)) hTsub
  have hT₁_closed : IsClosed T₁ := isClosed_closure.union hTclosed
  have hT₁_sa : IsSemialgebraic T₁ := (TauCeti.IsSemialgebraic.closure hZsa).union hTsa
  have hΦZ_closed : IsClosed (Φ '' Z) := Φ.isClosedMap _ hZclosed
  obtain ⟨C, hCclosed, hCeq⟩ := isClosed_induced_iff.mp hΦZ_closed
  have hA_eq_C : A = C ∩ (S \ T) := by
    ext x
    simp only [A, mem_image, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hyZ, rfl⟩
      have hyC : y ∈ Subtype.val ⁻¹' C := hCeq ▸ hyZ
      exact ⟨hyC, y.property⟩
    · rintro ⟨hxC, hxST⟩
      have hyZ : (⟨x, hxST⟩ : ↥(S \ T)) ∈ Φ '' Z := by
        rw [← hCeq]; exact hxC
      exact ⟨⟨x, hxST⟩, hyZ, rfl⟩
  have hT₁_diff : T₁ \ T = A := by
    ext x
    simp only [T₁, union_sdiff_right, mem_sdiff]
    refine ⟨fun ⟨hcl, hxT⟩ ↦ ?_, fun hxA ↦ ⟨subset_closure hxA, (hA_sub hxA).2⟩⟩
    have hxC : x ∈ C := hCclosed.closure_subset_iff.mpr (hA_eq_C ▸ inter_subset_left) hcl
    have hxS : x ∈ S := hScomp.isClosed.closure_subset_iff.mpr (hA_sub.trans sdiff_subset) hcl
    rw [hA_eq_C]
    exact ⟨hxC, hxS, hxT⟩
  have hS_diff_T₁ : S \ T₁ = (S \ T) \ A := by
    ext x
    simp only [T₁, mem_sdiff, mem_union, not_or]
    refine ⟨fun ⟨hxS, hcl, hxT⟩ ↦ ⟨⟨hxS, hxT⟩, fun hxA ↦ hcl (subset_closure hxA)⟩,
      fun ⟨⟨hxS, hxT⟩, hxA⟩ ↦ ⟨hxS, fun hcl ↦ hxA ?_, hxT⟩⟩
    rw [← hT₁_diff]
    exact ⟨Or.inl hcl, hxT⟩
  let eZ_inv : ↥(T₁ \ T) → X := fun y ↦ Φ.symm ⟨y.val, hA_sub (hT₁_diff ▸ y.property : y.val ∈ A)⟩
  let eZ : Z ≃ₜ ↥(T₁ \ T) :=
    { toFun z := ⟨(Φ z.val).val, by rw [hT₁_diff]; exact ⟨Φ z.val, ⟨z.val, z.property, rfl⟩, rfl⟩⟩
      invFun y := ⟨eZ_inv y, by
        obtain ⟨_, ⟨z, hz, rfl⟩, hwy⟩ := (hT₁_diff ▸ y.property : y.val ∈ A)
        have hw : Φ z = ⟨y.val, hA_sub (hT₁_diff ▸ y.property : y.val ∈ A)⟩ := Subtype.ext hwy
        dsimp only [eZ_inv]
        rwa [← hw, Φ.symm_apply_apply]⟩
      left_inv z := Subtype.ext (Φ.symm_apply_apply z.val)
      right_inv y := Subtype.ext (by
        dsimp only [eZ_inv]; exact congrArg Subtype.val (Φ.apply_symm_apply _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eU_inv : ↥(S \ T₁) → X :=
      fun y ↦ Φ.symm ⟨y.val, (hS_diff_T₁ ▸ y.property : y.val ∈ (S \ T) \ A).1⟩
  let eU : (Zᶜ : Set X) ≃ₜ ↥(S \ T₁) :=
    { toFun u := ⟨(Φ u.val).val, by
        rw [hS_diff_T₁]
        exact ⟨(Φ u.val).property, fun ⟨w, ⟨z, hz, hzw⟩, hwu⟩ ↦
          u.property ((Φ.injective (hzw.trans (Subtype.ext hwu))) ▸ hz)⟩⟩
      invFun y := ⟨eU_inv y, fun hz ↦ (hS_diff_T₁ ▸ y.property : y.val ∈ (S \ T) \ A).2 ⟨Φ
          (eU_inv y),
        ⟨eU_inv y, hz, rfl⟩, congrArg Subtype.val (Φ.apply_symm_apply _)⟩⟩
      left_inv u := Subtype.ext (Φ.symm_apply_apply u.val)
      right_inv y := Subtype.ext (by
        dsimp only [eU_inv]; exact congrArg Subtype.val (Φ.apply_symm_apply _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨isLocallyClosedSemialgebraic_diff (hScomp.of_isClosed_subset hT₁_closed hT₁_sub)
      hT₁_sa subset_union_right hTclosed hTsa |>.of_homeomorph eZ.symm,
    isLocallyClosedSemialgebraic_diff hScomp hSsa hT₁_sub hT₁_closed hT₁_sa
      |>.of_homeomorph eU.symm, ?_⟩
  rw [Homeomorph.compactSupportEulerChar_eq Φ, Homeomorph.compactSupportEulerChar_eq eZ,
    Homeomorph.compactSupportEulerChar_eq eU]
  exact compactSupportEulerChar_diff_eq_add hScomp hSsa subset_union_right hT₁_sub
    hT₁_closed hTclosed hT₁_sa hTsa

/-! ### 3. Elementary spaces, `ℝ^d`, `ℂ^d`, and projective spaces -/

private theorem isSemialgebraic_coord_eq_zero {n : ℕ} (k : Fin n) :
    IsSemialgebraic {x : Fin n → ℝ | x k = 0} := by
  have heq : ({x : Fin n → ℝ | x k = 0}) =
      {x | MvPolynomial.eval x (MvPolynomial.X k) = MvPolynomial.eval x 0} := by
    ext x; simp
  rw [heq]
  exact isSemialgebraic_eval_eq (MvPolynomial.X k) 0

private theorem isSemialgebraic_coord_eq_one {n : ℕ} (k : Fin n) :
    IsSemialgebraic {x : Fin n → ℝ | x k = 1} := by
  have heq : ({x : Fin n → ℝ | x k = 1}) =
      {x | MvPolynomial.eval x (MvPolynomial.X k) = MvPolynomial.eval x (MvPolynomial.C 1)} := by
    ext x; simp
  rw [heq]
  exact isSemialgebraic_eval_eq (MvPolynomial.X k) (MvPolynomial.C 1)

/-- The empty space is locally closed semialgebraic. -/
theorem isLocallyClosedSemialgebraic_empty : IsLocallyClosedSemialgebraic Empty := by
  let e : Empty ≃ₜ ↥((∅ : Set (Fin 0 → ℝ)) \ ∅) :=
    { toFun e := e.elim
      invFun x := absurd x.property.1 (Set.notMem_empty _)
      left_inv e := e.elim
      right_inv x := absurd x.property.1 (Set.notMem_empty _)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact ⟨0, ∅, ∅, isCompact_empty, isSemialgebraic_empty, empty_subset _, isClosed_empty,
    isSemialgebraic_empty, ⟨e⟩⟩

/-- `PUnit` is locally closed semialgebraic. -/
theorem isLocallyClosedSemialgebraic_punit : IsLocallyClosedSemialgebraic PUnit := by
  let e : PUnit ≃ₜ ↥((Set.univ : Set (Fin 0 → ℝ)) \ ∅) :=
    { toFun _ := ⟨0, Set.mem_univ _, Set.notMem_empty _⟩
      invFun _ := PUnit.unit
      left_inv _ := rfl
      right_inv x := Subtype.ext (Subsingleton.elim _ _)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact ⟨0, Set.univ, ∅, isCompact_univ, isSemialgebraic_univ, empty_subset _, isClosed_empty,
    isSemialgebraic_empty, ⟨e⟩⟩

private def openUnitIntervalEquivReal : Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ where
  toFun x := Real.tan (Real.pi * (x.val - 1 / 2))
  invFun y := ⟨Real.arctan y / Real.pi + 1 / 2,
    Set.mem_Ioo.mpr (by
      have h1 := Real.neg_pi_div_two_lt_arctan y
      have h2 := Real.arctan_lt_pi_div_two y
      have hpi := Real.pi_pos
      constructor
      · have : -(1 / 2 : ℝ) < Real.arctan y / Real.pi := by
          rw [lt_div_iff₀ hpi]
          linarith
        linarith
      · have : Real.arctan y / Real.pi < 1 / 2 := by
          rw [div_lt_iff₀ hpi]
          linarith
        linarith)⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    have hpi := Real.pi_pos
    have hlo : -(Real.pi / 2) < Real.pi * (x.val - 1 / 2) := by nlinarith [x.property.1]
    have hhi : Real.pi * (x.val - 1 / 2) < Real.pi / 2 := by nlinarith [x.property.2]
    rw [Real.arctan_tan hlo hhi, mul_div_cancel_left₀ _ hpi.ne']
    ring
  right_inv y := by
    dsimp only
    have hpi := Real.pi_pos
    have hsimp : Real.pi * (Real.arctan y / Real.pi + 1 / 2 - 1 / 2) = Real.arctan y := by
      field_simp [hpi.ne']
      ring
    rw [hsimp, Real.tan_arctan]
  continuous_toFun := by
    refine Real.continuousOn_tan.comp_continuous (by fun_prop) fun x ↦ ?_
    have hpi := Real.pi_pos
    have hlo : -(Real.pi / 2) < Real.pi * (x.val - 1 / 2) := by nlinarith [x.property.1]
    have hhi : Real.pi * (x.val - 1 / 2) < Real.pi / 2 := by nlinarith [x.property.2]
    exact (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

private def unitOpenIntervalModelHomeomorph :
    Set.Ioo (0 : ℝ) 1 ≃ₜ
      ↥((Set.Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)) \ {fun _ ↦ 0, fun _ ↦ 1}) where
  toFun x := ⟨fun _ ↦ x.val,
    ⟨⟨fun _ ↦ x.property.1.le, fun _ ↦ x.property.2.le⟩, by
      rintro (h0 | h1)
      · exact x.property.1.ne' (congrFun h0 0)
      · exact x.property.2.ne (congrFun h1 0)⟩⟩
  invFun y := ⟨y.val 0,
    lt_of_le_of_ne (y.property.1.1 0) fun h0 ↦
      y.property.2 (Or.inl (funext fun i ↦ by fin_cases i; exact h0.symm)),
    lt_of_le_of_ne (y.property.1.2 0) fun h1 ↦
      y.property.2 (Or.inr (funext fun i ↦ by fin_cases i; exact h1))⟩
  left_inv x := Subtype.ext rfl
  right_inv y := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  continuous_toFun := (continuous_pi fun _ ↦ continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _

/-- `ℝ` is locally closed semialgebraic (via `(0, 1) = [0, 1] \ {0, 1}`). -/
theorem isLocallyClosedSemialgebraic_real : IsLocallyClosedSemialgebraic ℝ := by
  let S : Set (Fin 1 → ℝ) := Set.Icc (fun _ ↦ 0) (fun _ ↦ 1)
  let T : Set (Fin 1 → ℝ) := {fun _ ↦ 0, fun _ ↦ 1}
  have hSsa : IsSemialgebraic S := by
    have hSeq : S = {x | 0 ≤ MvPolynomial.eval x (MvPolynomial.X (0 : Fin 1))} ∩
        {x | MvPolynomial.eval x (MvPolynomial.X (0 : Fin 1)) ≤
          MvPolynomial.eval x (MvPolynomial.C 1)} := by
      ext x
      simp only [S, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one, Set.mem_inter_iff,
        Set.mem_ofPred_eq, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [hSeq]
    exact (isSemialgebraic_eval_nonneg (MvPolynomial.X (0 : Fin 1))).inter
      (isSemialgebraic_eval_le (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C 1))
  have hTsub : T ⊆ S := by
    rintro x (rfl | rfl) <;> simp [S, Pi.le_def]
  have hTsa : IsSemialgebraic T := by
    have h0eq : ({fun _ : Fin 1 ↦ (0 : ℝ)} : Set (Fin 1 → ℝ)) = {x | x 0 = 0} := by
      ext x; simp [funext_iff, Fin.forall_fin_one]
    have h1eq : ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ)) = {x | x 0 = 1} := by
      ext x; simp [funext_iff, Fin.forall_fin_one]
    have h0 : IsSemialgebraic ({fun _ : Fin 1 ↦ (0 : ℝ)} : Set (Fin 1 → ℝ)) := by
      rw [h0eq]; exact isSemialgebraic_coord_eq_zero (0 : Fin 1)
    have h1 : IsSemialgebraic ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ)) := by
      rw [h1eq]; exact isSemialgebraic_coord_eq_one (0 : Fin 1)
    exact h0.union h1
  exact (isLocallyClosedSemialgebraic_diff isCompact_Icc hSsa hTsub
    (isClosed_singleton.union isClosed_singleton) hTsa).of_homeomorph
    (unitOpenIntervalModelHomeomorph.symm.trans openUnitIntervalEquivReal)

/-! ### 4. Disjoint unions, products, and product multiplicativity -/

private def sumProj (n₁ n₂ : ℕ) : (Fin (1 + max n₁ n₂) → ℝ) → (Fin n₁ → ℝ) :=
  fun z i ↦ z ⟨i.val + 1, by omega⟩

private def sumEmbed (n₁ n₂ : ℕ) (c : ℝ) : (Fin n₁ → ℝ) → (Fin (1 + max n₁ n₂) → ℝ) :=
  fun v k ↦ if k.val = 0 then c
    else if hk : k.val - 1 < n₁ then v ⟨k.val - 1, hk⟩ else 0

private lemma sumProj_sumEmbed (n₁ n₂ : ℕ) (c : ℝ) (v : Fin n₁ → ℝ) :
    sumProj n₁ n₂ (sumEmbed n₁ n₂ c v) = v := by
  ext i; simp [sumProj, sumEmbed]

private lemma isClosedEmbedding_sumEmbed (n₁ n₂ : ℕ) (c : ℝ) :
    IsClosedEmbedding (sumEmbed n₁ n₂ c) := by
  have hcont : Continuous (sumEmbed n₁ n₂ c) :=
    continuous_pi fun k ↦ by dsimp only [sumEmbed]; split_ifs <;> fun_prop
  exact Function.LeftInverse.isClosedEmbedding (sumProj_sumEmbed n₁ n₂ c)
    (continuous_pi fun i ↦ continuous_apply _) hcont

private lemma isSemialgebraic_image_sumEmbed (n₁ n₂ : ℕ) {c : ℝ}
    (hc : IsSemialgebraic {z : Fin (1 + max n₁ n₂) → ℝ | z 0 = c})
    {A : Set (Fin n₁ → ℝ)} (hA : IsSemialgebraic A) :
    IsSemialgebraic (sumEmbed n₁ n₂ c '' A) := by
  let restIdx : Set (Fin (1 + max n₁ n₂)) := {k | 0 < k.val ∧ ¬ k.val - 1 < n₁}
  have heq : sumEmbed n₁ n₂ c '' A =
      (sumProj n₁ n₂ ⁻¹' A) ∩ ({z | z 0 = c} ∩ ⋂ k ∈ restIdx, {z | z k = 0}) := by
    ext z
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iInter]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · convert hv using 1; exact sumProj_sumEmbed n₁ n₂ c v
      · simp [sumEmbed]
      · intro k ⟨hpos, hnot⟩
        simp [sumEmbed, Nat.ne_of_gt hpos, hnot]
    · rintro ⟨hv, hz0, hzrest⟩
      refine ⟨sumProj n₁ n₂ z, hv, ?_⟩
      ext k
      dsimp only [sumEmbed, sumProj]
      split_ifs with h0 hk
      · have hk0 : k = 0 := Fin.ext h0
        rw [hk0, hz0]
      · have hidx : (⟨(⟨k.val - 1, hk⟩ : Fin n₁).val + 1, by omega⟩ : Fin (1 + max n₁ n₂)) = k := by
          ext; dsimp only; omega
        rw [hidx]
      · exact (hzrest k ⟨Nat.pos_of_ne_zero h0, hk⟩).symm
  rw [heq]
  have hproj : IsSemialgebraic (sumProj n₁ n₂ ⁻¹' A) :=
    hA.preimage_comp fun i : Fin n₁ ↦ (⟨i.val + 1, by omega⟩ : Fin (1 + max n₁ n₂))
  have hrest : IsSemialgebraic (⋂ k ∈ restIdx, {z : Fin (1 + max n₁ n₂) → ℝ | z k = 0}) :=
    IsSemialgebraic.biInter restIdx.toFinite fun k _ ↦ isSemialgebraic_coord_eq_zero k
  exact hproj.inter (hc.inter hrest)

/-- Disjoint unions of locally closed semialgebraic spaces are locally closed semialgebraic. -/
theorem IsLocallyClosedSemialgebraic.sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyClosedSemialgebraic X) (hY : IsLocallyClosedSemialgebraic Y) :
    IsLocallyClosedSemialgebraic (X ⊕ Y) := by
  obtain ⟨n₁, S₁, T₁, hS₁c, hS₁sa, hT₁S₁, hT₁cl, hT₁sa, ⟨Φ₁⟩⟩ := hX
  obtain ⟨n₂, S₂, T₂, hS₂c, hS₂sa, hT₂S₂, hT₂cl, hT₂sa, ⟨Φ₂⟩⟩ := hY
  let f₁ := sumEmbed n₁ n₂ 0
  let f₂ := sumEmbed n₂ n₁ 1
  let emb₁ := isClosedEmbedding_sumEmbed n₁ n₂ 0
  let emb₂ := isClosedEmbedding_sumEmbed n₂ n₁ 1
  have hN : 1 + max n₂ n₁ = 1 + max n₁ n₂ := by omega
  let eSwap : (Fin (1 + max n₂ n₁) → ℝ) ≃ₜ (Fin (1 + max n₁ n₂) → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) (finCongr hN)
  let g₂ : (Fin n₂ → ℝ) → (Fin (1 + max n₁ n₂) → ℝ) := eSwap ∘ f₂
  have hg₂_emb : IsClosedEmbedding g₂ := eSwap.isClosedEmbedding.comp emb₂
  have hg₂_sa : ∀ {B : Set (Fin n₂ → ℝ)}, IsSemialgebraic B → IsSemialgebraic (g₂ '' B) := by
    intro B hB
    have hpre : g₂ '' B = (fun z : Fin (1 + max n₁ n₂) → ℝ ↦ z ∘ finCongr hN) ⁻¹'
        (f₂ '' B) := by
      ext z
      simp only [g₂, Function.comp_apply, mem_image, mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, hEq⟩
        refine ⟨w, hw, ?_⟩
        rw [← hEq]
        ext k
        simp [eSwap, Homeomorph.piCongrLeft_apply]
      · rintro ⟨w, hw, hEq⟩
        refine ⟨w, hw, ?_⟩
        ext k
        have hk := congrFun hEq ((finCongr hN).symm k)
        simpa [eSwap, Homeomorph.piCongrLeft_apply] using hk
    rw [hpre]
    exact (isSemialgebraic_image_sumEmbed n₂ n₁ (isSemialgebraic_coord_eq_one 0) hB).preimage_comp
      (finCongr hN)
  have hg₂_zero : ∀ w : Fin n₂ → ℝ, g₂ w 0 = 1 := fun w ↦ by
    change eSwap (f₂ w) 0 = 1
    simp [eSwap, Homeomorph.piCongrLeft_apply, f₂, sumEmbed]
  have hproj₂_g₂ : ∀ w : Fin n₂ → ℝ, sumProj n₂ n₁ (eSwap.symm (g₂ w)) = w := fun w ↦ by
    change sumProj n₂ n₁ (eSwap.symm (eSwap (f₂ w))) = w
    rw [eSwap.symm_apply_apply]
    exact sumProj_sumEmbed n₂ n₁ 1 w
  let S : Set (Fin (1 + max n₁ n₂) → ℝ) := (f₁ '' S₁) ∪ (g₂ '' S₂)
  let T : Set (Fin (1 + max n₁ n₂) → ℝ) := (f₁ '' T₁) ∪ (g₂ '' T₂)
  have hdisj : Disjoint (f₁ '' S₁) (g₂ '' S₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, _, rfl⟩ ⟨w, _, hw⟩
    have h0 := congrFun hw 0
    simp [f₁, sumEmbed, hg₂_zero] at h0
  have hScomp : IsCompact S :=
    (hS₁c.image emb₁.continuous).union (hS₂c.image hg₂_emb.continuous)
  have hSsa : IsSemialgebraic S :=
    (isSemialgebraic_image_sumEmbed n₁ n₂ (isSemialgebraic_coord_eq_zero 0) hS₁sa).union
      (hg₂_sa hS₂sa)
  have hTsub : T ⊆ S :=
    union_subset_union (image_mono hT₁S₁) (image_mono hT₂S₂)
  have hTclosed : IsClosed T :=
    (emb₁.isClosedMap _ hT₁cl).union (hg₂_emb.isClosedMap _ hT₂cl)
  have hTsa : IsSemialgebraic T :=
    (isSemialgebraic_image_sumEmbed n₁ n₂ (isSemialgebraic_coord_eq_zero 0) hT₁sa).union
      (hg₂_sa hT₂sa)
  have hdiff : S \ T = (f₁ '' (S₁ \ T₁)) ∪ (g₂ '' (S₂ \ T₂)) := by
    ext z
    simp only [S, T, Set.mem_sdiff, mem_union, mem_image, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩, hnot1, hnot2⟩
      · exact Or.inl ⟨v, ⟨hv, fun hvT ↦ hnot1 ⟨v, hvT, rfl⟩⟩, rfl⟩
      · exact Or.inr ⟨w, ⟨hw, fun hwT ↦ hnot2 ⟨w, hwT, rfl⟩⟩, rfl⟩
    · rintro (⟨v, ⟨hvS, hvT⟩, rfl⟩ | ⟨w, ⟨hwS, hwT⟩, rfl⟩)
      · refine ⟨Or.inl ⟨v, hvS, rfl⟩, ?_, ?_⟩
        · rintro ⟨v', hv'T, hEq⟩
          obtain rfl := emb₁.injective hEq
          exact hvT hv'T
        · rintro ⟨w', hw'T, hEq⟩
          exact Set.disjoint_left.mp hdisj ⟨v, hvS, rfl⟩ ⟨w', hT₂S₂ hw'T, hEq⟩
      · refine ⟨Or.inr ⟨w, hwS, rfl⟩, ?_, ?_⟩
        · rintro ⟨v', hv'T, hEq⟩
          exact Set.disjoint_left.mp hdisj ⟨v', hT₁S₁ hv'T, hEq⟩ ⟨w, hwS, rfl⟩
        · rintro ⟨w', hw'T, hEq⟩
          obtain rfl := hg₂_emb.injective hEq
          exact hwT hw'T
  let proj₁ : (Fin (1 + max n₁ n₂) → ℝ) → (Fin n₁ → ℝ) := sumProj n₁ n₂
  let proj₂ : (Fin (1 + max n₁ n₂) → ℝ) → (Fin n₂ → ℝ) := fun z ↦ sumProj n₂ n₁ (eSwap.symm z)
  have hmem_inv : ∀ z : ↥(S \ T),
      (z.val 0 < 1 / 2 → proj₁ z.val ∈ S₁ \ T₁) ∧ (¬ z.val 0 < 1 / 2 → proj₂ z.val ∈ S₂ \ T₂) := by
    intro z
    have hz : z.val ∈ (f₁ '' (S₁ \ T₁)) ∪ (g₂ '' (S₂ \ T₂)) := hdiff ▸ z.property
    rcases hz with ⟨v, hv, hEq⟩ | ⟨w, hw, hEq⟩
    · have hz0 : z.val 0 = 0 := by rw [← hEq]; simp [f₁, sumEmbed]
      refine ⟨fun _ ↦ ?_, fun hnot ↦ absurd (by linarith) hnot⟩
      have hproj : proj₁ z.val = v := by rw [← hEq]; exact sumProj_sumEmbed n₁ n₂ 0 v
      rwa [hproj]
    · have hz0 : z.val 0 = 1 := by rw [← hEq]; exact hg₂_zero w
      refine ⟨fun hlt ↦ absurd hlt (by linarith), fun _ ↦ ?_⟩
      have hproj : proj₂ z.val = w := by rw [← hEq]; exact hproj₂_g₂ w
      rwa [hproj]
  let inv : ↥(S \ T) → X ⊕ Y := fun z ↦
    if h : z.val 0 < 1 / 2 then Sum.inl (Φ₁.symm ⟨proj₁ z.val, (hmem_inv z).1 h⟩)
    else Sum.inr (Φ₂.symm ⟨proj₂ z.val, (hmem_inv z).2 h⟩)
  have hinv_cont : Continuous inv := by
    rw [← continuousOn_univ]
    let U₁ : Set ↥(S \ T) := {z | z.val 0 < 1 / 2}
    let U₂ : Set ↥(S \ T) := {z | (1 : ℝ) / 2 < z.val 0}
    have hU₁_open : IsOpen U₁ :=
      isOpen_lt ((continuous_apply 0).comp continuous_subtypeVal) continuous_const
    have hU₂_open : IsOpen U₂ :=
      isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtypeVal)
    have hcover : (Set.univ : Set ↥(S \ T)) ⊆ U₁ ∪ U₂ := by
      intro z _
      have hz : z.val ∈ (f₁ '' (S₁ \ T₁)) ∪ (g₂ '' (S₂ \ T₂)) := hdiff ▸ z.property
      rcases hz with ⟨v, _, hEq⟩ | ⟨w, _, hEq⟩
      · left; have hz0 : z.val 0 = 0 := by rw [← hEq]; simp [f₁, sumEmbed]
        change z.val 0 < 1 / 2; linarith
      · right; have hz0 : z.val 0 = 1 := by rw [← hEq]; exact hg₂_zero w
        change (1 : ℝ) / 2 < z.val 0; linarith
    refine ContinuousOn.mono (ContinuousOn.union_of_isOpen ?_ ?_ hU₁_open hU₂_open) hcover
    · rw [continuousOn_iff_continuous_domRestrict]
      have hres₁ : U₁.domRestrict inv =
          fun z : U₁ ↦ Sum.inl (Φ₁.symm ⟨proj₁ z.val.val, (hmem_inv z.val).1 z.property⟩) := by
        ext z
        have hz : z.val.val 0 < 1 / 2 := z.property
        simp only [Set.domRestrict_apply, inv, hz, ↓reduceDIte]
      rw [hres₁]
      refine continuous_inl.comp (Φ₁.symm.continuous.comp ?_)
      change Continuous fun z : U₁ ↦ (⟨fun i : Fin n₁ ↦ z.val.val ⟨i.val +
          1, by omega⟩, _⟩ : ↥(S₁ \ T₁))
      exact (continuous_pi fun i : Fin n₁ ↦ (continuous_apply ⟨i.val + 1, by omega⟩).comp
        (continuous_subtypeVal.comp (continuous_subtypeVal (p := (· ∈ U₁))))).subtype_mk _
    · rw [continuousOn_iff_continuous_domRestrict]
      have hres₂ : U₂.domRestrict inv =
          fun z : U₂ ↦ Sum.inr (Φ₂.symm ⟨proj₂ z.val.val,
            (hmem_inv z.val).2 (not_lt.mpr (le_of_lt (show
                (1 : ℝ) / 2 < z.val.val 0 from z.property)))⟩) := by
        ext z
        have hnot : ¬ (z.val.val 0 < 1 / 2) :=
          not_lt.mpr (le_of_lt (show (1 : ℝ) / 2 < z.val.val 0 from z.property))
        simp only [Set.domRestrict_apply, inv, hnot, ↓reduceDIte]
      rw [hres₂]
      refine continuous_inr.comp (Φ₂.symm.continuous.comp ?_)
      change Continuous fun z : U₂ ↦
        (⟨fun i : Fin n₂ ↦ (eSwap.symm z.val.val) ⟨i.val + 1, by omega⟩, _⟩ : ↥(S₂ \ T₂))
      exact (continuous_pi fun i : Fin n₂ ↦ (continuous_apply ⟨i.val + 1, by omega⟩).comp
        (eSwap.symm.continuous.comp
          (continuous_subtypeVal.comp (continuous_subtypeVal (p := (· ∈ U₂)))))).subtype_mk _
  let e : X ⊕ Y ≃ₜ ↥(S \ T) :=
    { toFun := Sum.elim
        (fun x ↦ ⟨f₁ (Φ₁ x).val, hdiff ▸ Or.inl ⟨(Φ₁ x).val, (Φ₁ x).property, rfl⟩⟩)
        (fun y ↦ ⟨g₂ (Φ₂ y).val, hdiff ▸ Or.inr ⟨(Φ₂ y).val, (Φ₂ y).property, rfl⟩⟩)
      invFun := inv
      left_inv := fun s ↦ by
        rcases s with x | y
        · dsimp only [inv, Sum.elim_inl]
          have hz0 : f₁ (Φ₁ x).val 0 < 1 / 2 := by simp [f₁, sumEmbed]
          simp only [hz0, ↓reduceDIte]
          congr 1
          have hsub : (⟨proj₁ (f₁ (Φ₁ x).val),
              (hmem_inv ⟨f₁ (Φ₁ x).val, hdiff ▸ Or.inl ⟨(Φ₁ x).val, (Φ₁ x).property, rfl⟩⟩).1 hz0⟩ :
              ↥(S₁ \ T₁)) = Φ₁ x := Subtype.ext (sumProj_sumEmbed n₁ n₂ 0 (Φ₁ x).val)
          rw [hsub, Φ₁.symm_apply_apply]
        · dsimp only [inv, Sum.elim_inr]
          have hz0 : ¬ g₂ (Φ₂ y).val 0 < (1 : ℝ) / 2 := by
            rw [hg₂_zero]; norm_num
          simp only [hz0, ↓reduceDIte]
          congr 1
          have hsub : (⟨proj₂ (g₂ (Φ₂ y).val),
              (hmem_inv ⟨g₂ (Φ₂ y).val, hdiff ▸ Or.inr ⟨(Φ₂ y).val, (Φ₂ y).property, rfl⟩⟩).2 hz0⟩ :
              ↥(S₂ \ T₂)) = Φ₂ y := Subtype.ext (hproj₂_g₂ (Φ₂ y).val)
          rw [hsub, Φ₂.symm_apply_apply]
      right_inv := fun z ↦ by
        dsimp only [inv]
        split_ifs with h
        · simp only [Sum.elim_inl]
          apply Subtype.ext
          dsimp only
          have hval : (Φ₁ (Φ₁.symm ⟨proj₁ z.val, (hmem_inv z).1 h⟩) : Fin n₁ → ℝ) = proj₁ z.val :=
            congrArg Subtype.val (Φ₁.apply_symm_apply _)
          rw [hval]
          have hz : z.val ∈ (f₁ '' (S₁ \ T₁)) ∪ (g₂ '' (S₂ \ T₂)) := hdiff ▸ z.property
          rcases hz with ⟨v, _, hEq⟩ | ⟨w, _, hEq⟩
          · rw [← hEq]; exact congrArg f₁ (sumProj_sumEmbed n₁ n₂ 0 v)
          · have hz0 : z.val 0 = 1 := by rw [← hEq]; exact hg₂_zero w
            linarith
        · simp only [Sum.elim_inr]
          apply Subtype.ext
          dsimp only
          have hval : (Φ₂ (Φ₂.symm ⟨proj₂ z.val, (hmem_inv z).2 h⟩) : Fin n₂ → ℝ) = proj₂ z.val :=
            congrArg Subtype.val (Φ₂.apply_symm_apply _)
          rw [hval]
          have hz : z.val ∈ (f₁ '' (S₁ \ T₁)) ∪ (g₂ '' (S₂ \ T₂)) := hdiff ▸ z.property
          rcases hz with ⟨v, _, hEq⟩ | ⟨w, _, hEq⟩
          · have hz0 : z.val 0 = 0 := by rw [← hEq]; simp [f₁, sumEmbed]
            exact absurd (by linarith : z.val 0 < 1 / 2) h
          · rw [← hEq]; exact congrArg g₂ (hproj₂_g₂ w)
      continuous_toFun := continuous_sum_dom.mpr
        ⟨(emb₁.continuous.comp (continuous_subtypeVal.comp Φ₁.continuous)).subtype_mk _,
         (hg₂_emb.continuous.comp (continuous_subtypeVal.comp Φ₂.continuous)).subtype_mk _⟩
      continuous_invFun := hinv_cont }
  exact ⟨1 + max n₁ n₂, S, T, hScomp, hSsa, hTsub, hTclosed, hTsa, ⟨e⟩⟩

/-- Compactly supported Euler characteristic is additive on disjoint unions of locally closed
semialgebraic spaces. -/
theorem compactSupportEulerChar_sum_of_isLocallyClosedSemialgebraic {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyClosedSemialgebraic X) (hY : IsLocallyClosedSemialgebraic Y) :
    compactSupportEulerChar (X ⊕ Y) = compactSupportEulerChar X + compactSupportEulerChar Y := by
  have := hX.t2Space
  have := hY.t2Space
  exact compactSupportEulerChar_sum hX.isCohomologicallyTame hY.isCohomologicallyTame

private def prodModelHomeomorph {n₁ n₂ : ℕ} (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)) :
    ↥A × ↥B ≃ₜ ↥(Fin.appendEquiv n₁ n₂ '' (A ×ˢ B)) where
  toFun p := ⟨Fin.appendEquiv n₁ n₂
      (p.1.val, p.2.val), ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩, rfl⟩⟩
  invFun z :=
    let q := (Fin.appendEquiv n₁ n₂).symm z.val
    have hq : q ∈ A ×ˢ B := by
      obtain ⟨p, hp, hEq⟩ := z.property
      have hqp : q = p := (Fin.appendEquiv n₁ n₂).symm_apply_eq.mpr hEq.symm
      rwa [hqp]
    (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
  left_inv p := by ext <;> simp
  right_inv z := Subtype.ext ((Fin.appendEquiv n₁ n₂).apply_symm_apply z.val)
  continuous_toFun :=
    ((Fin.appendHomeomorph n₁ n₂).continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  continuous_invFun := Continuous.prodMk
    ((continuous_fst.comp ((Fin.appendHomeomorph n₁ n₂).symm.continuous.comp
      continuous_subtypeVal)).subtype_mk _)
    ((continuous_snd.comp ((Fin.appendHomeomorph n₁ n₂).symm.continuous.comp
      continuous_subtypeVal)).subtype_mk _)

private theorem compactSupportEulerChar_prod_compact_semialgebraic {n₁ n₂ : ℕ}
    {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    (hAcomp : IsCompact A) (hAsa : IsSemialgebraic A)
    (hBcomp : IsCompact B) (hBsa : IsSemialgebraic B) :
    compactSupportEulerChar ↥(Fin.appendEquiv n₁ n₂ '' (A ×ˢ B)) =
      compactSupportEulerChar ↥A * compactSupportEulerChar ↥B := by
  have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hAcomp
  have : CompactSpace ↥B := isCompact_iff_compactSpace.mp hBcomp
  have : TauCeti.FiniteCWType ↥A := finiteCWType_of_isCompact_isSemialgebraic hAcomp hAsa
  have : TauCeti.FiniteCWType ↥B := finiteCWType_of_isCompact_isSemialgebraic hBcomp hBsa
  rw [← Homeomorph.compactSupportEulerChar_eq (prodModelHomeomorph A B)]
  exact compactSupportEulerChar_prod_of_compactSpace ↥A ↥B

private theorem compactSupportEulerChar_compact_semialgebraic_diff_empty {n : ℕ}
    {A : Set (Fin n → ℝ)} :
    compactSupportEulerChar ↥(A \ ∅) = compactSupportEulerChar ↥A :=
  Homeomorph.compactSupportEulerChar_eq (Homeomorph.setCongr Set.sdiff_empty)

/-- Products of locally closed semialgebraic spaces are locally closed semialgebraic. -/
theorem IsLocallyClosedSemialgebraic.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyClosedSemialgebraic X) (hY : IsLocallyClosedSemialgebraic Y) :
    IsLocallyClosedSemialgebraic (X × Y) := by
  obtain ⟨n₁, S₁, T₁, hS₁c, hS₁sa, hT₁S₁, hT₁cl, hT₁sa, ⟨Φ₁⟩⟩ := hX
  obtain ⟨n₂, S₂, T₂, hS₂c, hS₂sa, hT₂S₂, hT₂cl, hT₂sa, ⟨Φ₂⟩⟩ := hY
  let f : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ≃ (Fin (n₁ + n₂) → ℝ) := Fin.appendEquiv n₁ n₂
  let fh : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ≃ₜ (Fin (n₁ + n₂) → ℝ) := Fin.appendHomeomorph n₁ n₂
  let S : Set (Fin (n₁ + n₂) → ℝ) := f '' (S₁ ×ˢ S₂)
  let T : Set (Fin (n₁ + n₂) → ℝ) := (f '' (T₁ ×ˢ S₂)) ∪ (f '' (S₁ ×ˢ T₂))
  have hScomp : IsCompact S := (hS₁c.prod hS₂c).image fh.continuous
  have hSsa : IsSemialgebraic S := hS₁sa.image_appendEquiv_prod hS₂sa
  have hTsub : T ⊆ S :=
    union_subset (image_mono (prod_mono_left hT₁S₁)) (image_mono (prod_mono_right hT₂S₂))
  have hTclosed : IsClosed T :=
    (fh.isClosedMap _ (hT₁cl.prod hS₂c.isClosed)).union
      (fh.isClosedMap _ (hS₁c.isClosed.prod hT₂cl))
  have hTsa : IsSemialgebraic T :=
    (hT₁sa.image_appendEquiv_prod hS₂sa).union (hS₁sa.image_appendEquiv_prod hT₂sa)
  have hdiff : f '' ((S₁ \ T₁) ×ˢ (S₂ \ T₂)) = S \ T := by
    have hprod_diff : (S₁ \ T₁) ×ˢ (S₂ \ T₂) = (S₁ ×ˢ S₂) \ ((T₁ ×ˢ S₂) ∪ (S₁ ×ˢ T₂)) := by
      ext ⟨a, b⟩
      simp only [mem_prod, Set.mem_sdiff, mem_union, not_or]
      tauto
    rw [hprod_diff, Set.image_sdiff f.injective, Set.image_union]
  refine ⟨n₁ + n₂, S, T, hScomp, hSsa, hTsub, hTclosed, hTsa, ?_⟩
  exact ⟨(Φ₁.prodCongr Φ₂).trans ((prodModelHomeomorph (S₁ \ T₁) (S₂ \ T₂)).trans
    (Homeomorph.setCongr hdiff))⟩

/-- **Product multiplicativity** of the compactly supported Euler characteristic on locally
closed semialgebraic spaces: `χ_c(X × Y) = χ_c(X) * χ_c(Y)`. -/
theorem IsLocallyClosedSemialgebraic.compactSupportEulerChar_prod {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyClosedSemialgebraic X) (hY : IsLocallyClosedSemialgebraic Y) :
    compactSupportEulerChar (X × Y) = compactSupportEulerChar X * compactSupportEulerChar Y := by
  obtain ⟨n₁, S₁, T₁, hS₁c, hS₁sa, hT₁S₁, hT₁cl, hT₁sa, ⟨Φ₁⟩⟩ := hX
  obtain ⟨n₂, S₂, T₂, hS₂c, hS₂sa, hT₂S₂, hT₂cl, hT₂sa, ⟨Φ₂⟩⟩ := hY
  rw [Homeomorph.compactSupportEulerChar_eq Φ₁, Homeomorph.compactSupportEulerChar_eq Φ₂,
    Homeomorph.compactSupportEulerChar_eq (Φ₁.prodCongr Φ₂)]
  let f : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ≃ (Fin (n₁ + n₂) → ℝ) := Fin.appendEquiv n₁ n₂
  let fh : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ≃ₜ (Fin (n₁ + n₂) → ℝ) := Fin.appendHomeomorph n₁ n₂
  let S : Set (Fin (n₁ + n₂) → ℝ) := f '' (S₁ ×ˢ S₂)
  let B₁ : Set (Fin (n₁ + n₂) → ℝ) := f '' (T₁ ×ˢ S₂)
  let B₂ : Set (Fin (n₁ + n₂) → ℝ) := f '' (S₁ ×ˢ T₂)
  let B₁₂ : Set (Fin (n₁ + n₂) → ℝ) := f '' (T₁ ×ˢ T₂)
  let T : Set (Fin (n₁ + n₂) → ℝ) := B₁ ∪ B₂
  have hScomp : IsCompact S := (hS₁c.prod hS₂c).image fh.continuous
  have hSsa : IsSemialgebraic S := hS₁sa.image_appendEquiv_prod hS₂sa
  have hT₁c : IsCompact T₁ := hS₁c.of_isClosed_subset hT₁cl hT₁S₁
  have hT₂c : IsCompact T₂ := hS₂c.of_isClosed_subset hT₂cl hT₂S₂
  have hB₁comp : IsCompact B₁ := (hT₁c.prod hS₂c).image fh.continuous
  have hB₁sa : IsSemialgebraic B₁ := hT₁sa.image_appendEquiv_prod hS₂sa
  have hB₂comp : IsCompact B₂ := (hS₁c.prod hT₂c).image fh.continuous
  have hB₂sa : IsSemialgebraic B₂ := hS₁sa.image_appendEquiv_prod hT₂sa
  have hB₁₂comp : IsCompact B₁₂ := (hT₁c.prod hT₂c).image fh.continuous
  have hB₁₂sa : IsSemialgebraic B₁₂ := hT₁sa.image_appendEquiv_prod hT₂sa
  have hTsub : T ⊆ S :=
    union_subset (image_mono (prod_mono_left hT₁S₁)) (image_mono (prod_mono_right hT₂S₂))
  have hTclosed : IsClosed T := hB₁comp.isClosed.union hB₂comp.isClosed
  have hTsa : IsSemialgebraic T := hB₁sa.union hB₂sa
  have hB₁₂B₁ : B₁₂ ⊆ B₁ := image_mono (prod_mono_right hT₂S₂)
  have hB₁₂B₂ : B₁₂ ⊆ B₂ := image_mono (prod_mono_left hT₁S₁)
  have hB₁T : B₁ ⊆ T := subset_union_left
  have hdiff : f '' ((S₁ \ T₁) ×ˢ (S₂ \ T₂)) = S \ T := by
    have hprod_diff : (S₁ \ T₁) ×ˢ (S₂ \ T₂) = (S₁ ×ˢ S₂) \ ((T₁ ×ˢ S₂) ∪ (S₁ ×ˢ T₂)) := by
      ext ⟨a, b⟩
      simp only [mem_prod, Set.mem_sdiff, mem_union, not_or]
      tauto
    rw [hprod_diff, Set.image_sdiff f.injective, Set.image_union]
  have hB₂B₁₂_eq : B₂ \ B₁₂ = T \ B₁ := by
    ext z
    simp only [T, B₁, B₂, B₁₂, mem_image, mem_union, Set.mem_sdiff, mem_prod]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨a, b⟩, ⟨haS, hbT⟩, rfl⟩, hnot⟩
      refine ⟨Or.inr ⟨⟨a, b⟩, ⟨haS, hbT⟩, rfl⟩, fun ⟨⟨a', b'⟩, ⟨ha'T, _⟩, hEq⟩ ↦ hnot ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (f.injective hEq)
      exact ⟨⟨a', b'⟩, ⟨ha'T, hbT⟩, rfl⟩
    · rintro ⟨⟨⟨a, b⟩, ⟨haT, hbS⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨haS, hbT⟩, rfl⟩, hnot⟩
      · exact absurd ⟨⟨a, b⟩, ⟨haT, hbS⟩, rfl⟩ hnot
      · refine ⟨⟨⟨a, b⟩, ⟨haS, hbT⟩, rfl⟩, fun ⟨⟨a', b'⟩, ⟨ha'T, _⟩, hEq⟩ ↦ hnot ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (f.injective hEq)
        exact ⟨⟨a', b'⟩, ⟨ha'T, hT₂S₂ hbT⟩, rfl⟩
  have hsc₁ := compactSupportEulerChar_diff_eq_add hScomp hSsa (empty_subset T) hTsub
    hTclosed isClosed_empty hTsa isSemialgebraic_empty
  have hsc₂ := compactSupportEulerChar_diff_eq_add hScomp hSsa (empty_subset B₁)
    (hB₁T.trans hTsub) hB₁comp.isClosed isClosed_empty hB₁sa isSemialgebraic_empty
  have hsc₃ := compactSupportEulerChar_diff_eq_add hB₁comp hB₁sa (empty_subset B₁₂) hB₁₂B₁
    hB₁₂comp.isClosed isClosed_empty hB₁₂sa isSemialgebraic_empty
  have hsc₃' := compactSupportEulerChar_diff_eq_add hB₂comp hB₂sa (empty_subset B₁₂) hB₁₂B₂
    hB₁₂comp.isClosed isClosed_empty hB₁₂sa isSemialgebraic_empty
  have hsc₄ := compactSupportEulerChar_diff_eq_add hS₁c hS₁sa (empty_subset T₁) hT₁S₁
    hT₁cl isClosed_empty hT₁sa isSemialgebraic_empty
  have hsc₅ := compactSupportEulerChar_diff_eq_add hS₂c hS₂sa (empty_subset T₂) hT₂S₂
    hT₂cl isClosed_empty hT₂sa isSemialgebraic_empty
  have hsc_T := compactSupportEulerChar_diff_eq_add
    (hScomp.of_isClosed_subset hTclosed hTsub) hTsa (empty_subset B₁) hB₁T
    hB₁comp.isClosed isClosed_empty hB₁sa isSemialgebraic_empty
  simp only [compactSupportEulerChar_compact_semialgebraic_diff_empty]
    at hsc₁ hsc₂ hsc₃ hsc₃' hsc₄ hsc₅ hsc_T
  rw [Homeomorph.compactSupportEulerChar_eq (Homeomorph.setCongr hB₂B₁₂_eq)] at hsc₃'
  rw [Homeomorph.compactSupportEulerChar_eq (prodModelHomeomorph (S₁ \ T₁) (S₂ \ T₂)),
    Homeomorph.compactSupportEulerChar_eq (Homeomorph.setCongr hdiff)]
  have hχS : compactSupportEulerChar ↥S =
      compactSupportEulerChar ↥S₁ * compactSupportEulerChar ↥S₂ :=
    compactSupportEulerChar_prod_compact_semialgebraic hS₁c hS₁sa hS₂c hS₂sa
  have hχB₁ : compactSupportEulerChar ↥B₁ =
      compactSupportEulerChar ↥T₁ * compactSupportEulerChar ↥S₂ :=
    compactSupportEulerChar_prod_compact_semialgebraic hT₁c hT₁sa hS₂c hS₂sa
  have hχB₂ : compactSupportEulerChar ↥B₂ =
      compactSupportEulerChar ↥S₁ * compactSupportEulerChar ↥T₂ :=
    compactSupportEulerChar_prod_compact_semialgebraic hS₁c hS₁sa hT₂c hT₂sa
  have hχB₁₂ : compactSupportEulerChar ↥B₁₂ =
      compactSupportEulerChar ↥T₁ * compactSupportEulerChar ↥T₂ :=
    compactSupportEulerChar_prod_compact_semialgebraic hT₁c hT₁sa hT₂c hT₂sa
  have hS₁ : compactSupportEulerChar ↥S₁ =
      compactSupportEulerChar ↥T₁ + compactSupportEulerChar ↥(S₁ \ T₁) := by linarith [hsc₄]
  have hS₂ : compactSupportEulerChar ↥S₂ =
      compactSupportEulerChar ↥T₂ + compactSupportEulerChar ↥(S₂ \ T₂) := by linarith [hsc₅]
  have hT_eq : compactSupportEulerChar ↥T =
      compactSupportEulerChar ↥T₁ * compactSupportEulerChar ↥S₂ +
        (compactSupportEulerChar ↥S₁ * compactSupportEulerChar ↥T₂ -
          compactSupportEulerChar ↥T₁ * compactSupportEulerChar ↥T₂) := by
    linarith [hsc_T, hsc₃', hχB₁, hχB₂, hχB₁₂]
  calc compactSupportEulerChar ↥(S \ T)
      = compactSupportEulerChar ↥S - compactSupportEulerChar ↥T := by linarith [hsc₁]
    _ = compactSupportEulerChar ↥S₁ * compactSupportEulerChar ↥S₂ -
          (compactSupportEulerChar ↥T₁ * compactSupportEulerChar ↥S₂ +
            (compactSupportEulerChar ↥S₁ * compactSupportEulerChar ↥T₂ -
              compactSupportEulerChar ↥T₁ * compactSupportEulerChar ↥T₂)) := by rw [hχS, hT_eq]
    _ = (compactSupportEulerChar ↥S₁ - compactSupportEulerChar ↥T₁) *
          (compactSupportEulerChar ↥S₂ - compactSupportEulerChar ↥T₂) := by ring
    _ = compactSupportEulerChar ↥(S₁ \ T₁) * compactSupportEulerChar ↥(S₂ \ T₂) := by
          rw [hS₁, hS₂]; ring

/-! ### 5. Affine and projective spaces over `ℝ` and `ℂ` -/

/-- The compactly supported Euler characteristic of `ℝ` is `-1`. -/
@[simp]
theorem compactSupportEulerChar_real : compactSupportEulerChar ℝ = -1 := by
  let S : Set (Fin 1 → ℝ) := Set.Icc (fun _ ↦ 0) (fun _ ↦ 1)
  let T₀ : Set (Fin 1 → ℝ) := {fun _ ↦ 0}
  let T₁ : Set (Fin 1 → ℝ) := {fun _ ↦ 0, fun _ ↦ 1}
  have hSsa : IsSemialgebraic S := by
    have hSeq : S = {x | 0 ≤ MvPolynomial.eval x (MvPolynomial.X (0 : Fin 1))} ∩
        {x | MvPolynomial.eval x (MvPolynomial.X (0 : Fin 1)) ≤
          MvPolynomial.eval x (MvPolynomial.C 1)} := by
      ext x
      simp only [S, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one, Set.mem_inter_iff,
        Set.mem_ofPred_eq, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [hSeq]
    exact (isSemialgebraic_eval_nonneg (MvPolynomial.X (0 : Fin 1))).inter
      (isSemialgebraic_eval_le (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C 1))
  have hT₀sa : IsSemialgebraic T₀ := by
    have h0eq : T₀ = {x | x 0 = 0} := by ext x; simp [T₀, funext_iff, Fin.forall_fin_one]
    rw [h0eq]; exact isSemialgebraic_coord_eq_zero (0 : Fin 1)
  have hT₁sa : IsSemialgebraic T₁ := by
    have h1eq : ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ)) = {x | x 0 = 1} := by
      ext x; simp [funext_iff, Fin.forall_fin_one]
    have h1 : IsSemialgebraic ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ)) := by
      rw [h1eq]; exact isSemialgebraic_coord_eq_one (0 : Fin 1)
    exact hT₀sa.union h1
  have hT₀T₁ : T₀ ⊆ T₁ := singleton_subset_iff.mpr (mem_insert _ _)
  have hT₁S : T₁ ⊆ S := by rintro x (rfl | rfl) <;> simp [S, Pi.le_def]
  have hT₁cl : IsClosed T₁ := isClosed_singleton.union isClosed_singleton
  let eI : ↥S ≃ₜ ↥(Set.Icc (0 : ℝ) 1) :=
    { toFun x := ⟨x.val 0, x.property.1 0, x.property.2 0⟩
      invFun t := ⟨fun _ ↦ t.val, fun _ ↦ t.property.1, fun _ ↦ t.property.2⟩
      left_inv x := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv t := Subtype.ext rfl
      continuous_toFun := ((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_pi fun _ ↦ continuous_subtypeVal).subtype_mk _ }
  have : ContractibleSpace ↥(Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)
  have : ContractibleSpace ↥S := eI.contractibleSpace
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp isCompact_Icc
  have : TauCeti.FiniteCWType ↥S :=
    finiteCWType_of_isCompact_isSemialgebraic isCompact_Icc hSsa
  have hχS : compactSupportEulerChar ↥S = 1 := by
    rw [compactSupportEulerChar_eq_eulerChar, TauCeti.eulerChar_of_contractibleSpace]
  have hT₀_uniq : Unique ↥T₀ :=
    { default := ⟨fun _ ↦ 0, mem_singleton _⟩
      uniq := fun x ↦ Subtype.ext (mem_singleton_iff.mp x.property) }
  have hT₁₀_uniq : Unique ↥(T₁ \ T₀) :=
    { default := ⟨fun _ ↦ 1, Or.inr (mem_singleton _), fun h ↦ by
        have := congrFun (mem_singleton_iff.mp h) 0; norm_num at this⟩
      uniq := fun x ↦ by
        rcases x.property.1 with h0 | h1
        · exact absurd h0 x.property.2
        · exact Subtype.ext h1 }
  have hsc₁ := compactSupportEulerChar_diff_eq_add
    (isCompact_Icc.of_isClosed_subset hT₁cl hT₁S) hT₁sa (empty_subset T₀) hT₀T₁
    isClosed_singleton isClosed_empty hT₀sa isSemialgebraic_empty
  have hsc₂ := compactSupportEulerChar_diff_eq_add isCompact_Icc hSsa (empty_subset T₁) hT₁S
    hT₁cl isClosed_empty hT₁sa isSemialgebraic_empty
  simp only [compactSupportEulerChar_compact_semialgebraic_diff_empty] at hsc₁ hsc₂
  rw [compactSupportEulerChar_of_unique ↥T₀, compactSupportEulerChar_of_unique ↥(T₁ \ T₀)] at hsc₁
  rw [← Homeomorph.compactSupportEulerChar_eq
    (unitOpenIntervalModelHomeomorph.symm.trans openUnitIntervalEquivReal)]
  linarith

/-- `ℂ` is locally closed semialgebraic. -/
theorem isLocallyClosedSemialgebraic_complex : IsLocallyClosedSemialgebraic ℂ :=
  (isLocallyClosedSemialgebraic_real.prod isLocallyClosedSemialgebraic_real).of_homeomorph
    Complex.equivRealProdCLM.toHomeomorph.symm

/-- The compactly supported Euler characteristic of `ℂ` is `1`. -/
@[simp]
theorem compactSupportEulerChar_complex : compactSupportEulerChar ℂ = 1 := by
  rw [Homeomorph.compactSupportEulerChar_eq Complex.equivRealProdCLM.toHomeomorph,
    isLocallyClosedSemialgebraic_real.compactSupportEulerChar_prod
      isLocallyClosedSemialgebraic_real,
    compactSupportEulerChar_real]
  norm_num

private def piFinSuccHomeomorph (α : Type*) [TopologicalSpace α] (d : ℕ) :
    (Fin (d + 1) → α) ≃ₜ α × (Fin d → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by ext <;> simp
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun :=
    continuous_pi fun k ↦ Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp
      continuous_snd) k

/-- `Fin d → ℝ` is locally closed semialgebraic for every `d : ℕ`. -/
theorem isLocallyClosedSemialgebraic_pi_real (d : ℕ) :
    IsLocallyClosedSemialgebraic (Fin d → ℝ) := by
  induction d with
  | zero =>
    exact isLocallyClosedSemialgebraic_punit.of_homeomorph
      { toEquiv := (Equiv.equivPUnit (Fin 0 → ℝ)).symm
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
  | succ d ih =>
    exact (isLocallyClosedSemialgebraic_real.prod ih).of_homeomorph
      (piFinSuccHomeomorph ℝ d).symm

/-- The compactly supported Euler characteristic of `Fin d → ℝ` is `(-1) ^ d`. -/
@[simp]
theorem compactSupportEulerChar_pi_real (d : ℕ) :
    compactSupportEulerChar (Fin d → ℝ) = (-1 : ℤ) ^ d := by
  induction d with
  | zero => rw [compactSupportEulerChar_of_unique, pow_zero]
  | succ d ih =>
    rw [Homeomorph.compactSupportEulerChar_eq (piFinSuccHomeomorph ℝ d),
      isLocallyClosedSemialgebraic_real.compactSupportEulerChar_prod
        (isLocallyClosedSemialgebraic_pi_real d),
      compactSupportEulerChar_real, ih, pow_succ']

/-- `Fin d → ℂ` is locally closed semialgebraic for every `d : ℕ`. -/
theorem isLocallyClosedSemialgebraic_pi_complex (d : ℕ) :
    IsLocallyClosedSemialgebraic (Fin d → ℂ) := by
  induction d with
  | zero =>
    exact isLocallyClosedSemialgebraic_punit.of_homeomorph
      { toEquiv := (Equiv.equivPUnit (Fin 0 → ℂ)).symm
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
  | succ d ih =>
    exact (isLocallyClosedSemialgebraic_complex.prod ih).of_homeomorph
      (piFinSuccHomeomorph ℂ d).symm

/-- The compactly supported Euler characteristic of `Fin d → ℂ` is `1`. -/
@[simp]
theorem compactSupportEulerChar_pi_complex (d : ℕ) :
    compactSupportEulerChar (Fin d → ℂ) = 1 := by
  induction d with
  | zero => exact compactSupportEulerChar_of_unique _
  | succ d ih =>
    rw [Homeomorph.compactSupportEulerChar_eq (piFinSuccHomeomorph ℂ d),
      isLocallyClosedSemialgebraic_complex.compactSupportEulerChar_prod
        (isLocallyClosedSemialgebraic_pi_complex d),
      compactSupportEulerChar_complex, ih, one_mul]

private def realMatrixHomeomorph (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ ≃ₜ (Fin (N * N) → ℝ) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun a := Matrix.of fun i j ↦ a (finProdFinEquiv (i, j))
  left_inv A := by ext i j; dsimp only [Matrix.of_apply]; rw [finProdFinEquiv.symm_apply_apply]
  right_inv a := by ext k; dsimp only [Matrix.of_apply]; rw [finProdFinEquiv.apply_symm_apply]
  continuous_toFun := continuous_pi fun k ↦
    (continuous_apply (finProdFinEquiv.symm k).2).comp
      ((continuous_apply (finProdFinEquiv.symm k).1).comp continuous_id)
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply _

private theorem isSemialgebraic_image_realMatrixHomeomorph (N : ℕ)
    {M : Set (Matrix (Fin N) (Fin N) ℝ)}
    (hM : IsSemialgebraic {a : Fin N × Fin N → ℝ | Matrix.of (Function.curry a) ∈ M}) :
    IsSemialgebraic (realMatrixHomeomorph N '' M) := by
  have hpre : realMatrixHomeomorph N '' M =
      (fun a : Fin (N * N) → ℝ ↦ a ∘ finProdFinEquiv) ⁻¹'
        {a : Fin N × Fin N → ℝ | Matrix.of (Function.curry a) ∈ M} := by
    ext a
    simp only [mem_image, mem_preimage, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, hA, rfl⟩
      convert hA using 1
      ext i j
      change A (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = A i j
      rw [finProdFinEquiv.symm_apply_apply]
    · intro ha
      refine ⟨Matrix.of fun i j ↦ a (finProdFinEquiv (i, j)), ha, ?_⟩
      ext k
      change a (finProdFinEquiv (finProdFinEquiv.symm k)) = a k
      rw [finProdFinEquiv.apply_symm_apply]
  rw [hpre]
  exact hM.preimage_comp finProdFinEquiv

private def complexMatrixIdx (N : ℕ) :
    (Fin N × Fin N) ⊕ (Fin N × Fin N) ≃ Fin (N * N + N * N) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private def complexMatrixHomeomorph (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ ≃ₜ (Fin (N * N + N * N) → ℝ) where
  toFun A k := TauCeti.complexToRealPi (Fin N × Fin N)
    (fun q ↦ A q.1 q.2) ((complexMatrixIdx N).symm k)
  invFun a := Matrix.of fun i j ↦
    (TauCeti.complexToRealPi (Fin N × Fin N)).symm (fun q ↦ a (complexMatrixIdx N q)) (i, j)
  left_inv A := by
    ext i j
    have h : (fun q : (Fin N × Fin N) ⊕ (Fin N × Fin N) ↦
        TauCeti.complexToRealPi (Fin N × Fin N) (fun r ↦ A r.1 r.2)
          ((complexMatrixIdx N).symm (complexMatrixIdx N q))) =
        TauCeti.complexToRealPi (Fin N × Fin N) (fun r ↦ A r.1 r.2) :=
      funext fun q ↦ by rw [(complexMatrixIdx N).symm_apply_apply]
    change (TauCeti.complexToRealPi (Fin N × Fin N)).symm
      (fun q ↦ TauCeti.complexToRealPi (Fin N × Fin N) (fun r ↦ A r.1 r.2)
        ((complexMatrixIdx N).symm (complexMatrixIdx N q))) (i, j) = A i j
    rw [h, (TauCeti.complexToRealPi (Fin N × Fin N)).symm_apply_apply]
  right_inv a := by
    ext k
    change (TauCeti.complexToRealPi (Fin N × Fin N))
      ((TauCeti.complexToRealPi (Fin N × Fin N)).symm (fun r ↦ a (complexMatrixIdx N r)))
      ((complexMatrixIdx N).symm k) = a k
    rw [(TauCeti.complexToRealPi (Fin N × Fin N)).apply_symm_apply]
    exact congrArg a ((complexMatrixIdx N).apply_symm_apply k)
  continuous_toFun := continuous_pi fun k ↦
    (continuous_apply ((complexMatrixIdx N).symm k)).comp
      ((TauCeti.complexToRealPi (Fin N × Fin N)).continuous.comp
        (continuous_pi fun q ↦ (continuous_apply q.2).comp
          ((continuous_apply q.1).comp continuous_id)))
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (i, j)).comp
      ((TauCeti.complexToRealPi (Fin N × Fin N)).symm.continuous.comp
        (continuous_pi fun q ↦ continuous_apply (complexMatrixIdx N q)))

private theorem isSemialgebraic_image_complexMatrixHomeomorph (N : ℕ)
    {M : Set (Matrix (Fin N) (Fin N) ℂ)}
    (hM : IsSemialgebraic {b : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ |
      Matrix.of (fun i j ↦ (TauCeti.complexToRealPi (Fin N × Fin N)).symm b (i, j)) ∈ M}) :
    IsSemialgebraic (complexMatrixHomeomorph N '' M) := by
  have hpre : complexMatrixHomeomorph N '' M =
      (fun a : Fin (N * N + N * N) → ℝ ↦ a ∘ complexMatrixIdx N) ⁻¹'
        {b : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ |
          Matrix.of (fun i j ↦ (TauCeti.complexToRealPi (Fin N × Fin N)).symm b (i, j)) ∈ M} := by
    ext a
    simp only [mem_image, mem_preimage, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, hA, rfl⟩
      convert hA using 1
      ext i j
      have h : ((complexMatrixHomeomorph N A) ∘ complexMatrixIdx N) =
          TauCeti.complexToRealPi (Fin N × Fin N) (fun r ↦ A r.1 r.2) :=
        funext fun q ↦ by
          change TauCeti.complexToRealPi (Fin N × Fin N) (fun r ↦ A r.1 r.2)
            ((complexMatrixIdx N).symm (complexMatrixIdx N q)) = _
          rw [(complexMatrixIdx N).symm_apply_apply]
      change (TauCeti.complexToRealPi (Fin N × Fin N)).symm
        ((complexMatrixHomeomorph N A) ∘ complexMatrixIdx N) (i, j) = A i j
      rw [h, (TauCeti.complexToRealPi (Fin N × Fin N)).symm_apply_apply]
    · intro ha
      refine ⟨Matrix.of fun i j ↦
        (TauCeti.complexToRealPi (Fin N × Fin N)).symm (a ∘ complexMatrixIdx N) (i, j), ha, ?_⟩
      ext k
      change (TauCeti.complexToRealPi (Fin N × Fin N))
        ((TauCeti.complexToRealPi (Fin N × Fin N)).symm (a ∘ complexMatrixIdx N))
        ((complexMatrixIdx N).symm k) = a k
      rw [(TauCeti.complexToRealPi (Fin N × Fin N)).apply_symm_apply]
      exact congrArg a ((complexMatrixIdx N).apply_symm_apply k)
  rw [hpre]
  exact hM.preimage_comp (complexMatrixIdx N)

private theorem realProjectivizationModel (N : ℕ) :
    ∃ (S : Set (Fin (N * N) → ℝ)),
      IsCompact S ∧ IsSemialgebraic S ∧ Nonempty (ℙ ℝ (Fin N → ℝ) ≃ₜ ↥S) := by
  let S : Set (Fin (N * N) → ℝ) :=
    realMatrixHomeomorph N '' TauCeti.projectorLocus (Fin N) ℝ
  have hEmb : IsClosedEmbedding (Projectivization.projector : ℙ ℝ (Fin N → ℝ) → _) :=
    Projectivization.hermitianProjector_eq_projector (ι := Fin N) (K := ℝ) ▸
      Projectivization.isClosedEmbedding_hermitianProjector
  have hComp : IsCompact (TauCeti.projectorLocus (Fin N) ℝ) :=
    TauCeti.hermitianProjectorLocus_eq_projectorLocus (ι := Fin N) (K := ℝ) ▸
      TauCeti.isCompact_hermitianProjectorLocus
  let eProj : ℙ ℝ (Fin N → ℝ) ≃ₜ ↥(TauCeti.projectorLocus (Fin N) ℝ) :=
    hEmb.toHomeomorph.trans (Homeomorph.setCongr Projectivization.range_projector)
  refine ⟨S, hComp.image (realMatrixHomeomorph N).continuous,
    isSemialgebraic_image_realMatrixHomeomorph N TauCeti.isSemialgebraic_projectorLocus,
    ⟨eProj.trans ((realMatrixHomeomorph N).image _)⟩⟩

/-- Real projective space `ℙ ℝ (Fin N → ℝ)` is locally closed semialgebraic for every `N : ℕ`. -/
theorem isLocallyClosedSemialgebraic_projectivization_real (N : ℕ) :
    IsLocallyClosedSemialgebraic (ℙ ℝ (Fin N → ℝ)) := by
  obtain ⟨S, hScomp, hSsa, ⟨Φ⟩⟩ := realProjectivizationModel N
  exact (isLocallyClosedSemialgebraic_of_isCompact_isSemialgebraic hScomp hSsa).of_homeomorph
    Φ.symm

private theorem complexProjectivizationModel (N : ℕ) :
    ∃ (S : Set (Fin (N * N + N * N) → ℝ)),
      IsCompact S ∧ IsSemialgebraic S ∧ Nonempty (ℙ ℂ (Fin N → ℂ) ≃ₜ ↥S) := by
  let S : Set (Fin (N * N + N * N) → ℝ) :=
    complexMatrixHomeomorph N '' TauCeti.hermitianProjectorLocus (Fin N) ℂ
  let eProj : ℙ ℂ (Fin N → ℂ) ≃ₜ ↥(TauCeti.hermitianProjectorLocus (Fin N) ℂ) :=
    Projectivization.isClosedEmbedding_hermitianProjector.toHomeomorph.trans
      (Homeomorph.setCongr Projectivization.range_hermitianProjector)
  refine ⟨S, TauCeti.isCompact_hermitianProjectorLocus.image (complexMatrixHomeomorph N).continuous,
    isSemialgebraic_image_complexMatrixHomeomorph N TauCeti.isSemialgebraic_hermitianProjectorLocus,
    ⟨eProj.trans ((complexMatrixHomeomorph N).image _)⟩⟩

/-- Complex projective space `ℙ ℂ (Fin N → ℂ)` is locally closed semialgebraic for every `N : ℕ`. -/
theorem isLocallyClosedSemialgebraic_projectivization_complex (N : ℕ) :
    IsLocallyClosedSemialgebraic (ℙ ℂ (Fin N → ℂ)) := by
  obtain ⟨S, hScomp, hSsa, ⟨Φ⟩⟩ := complexProjectivizationModel N
  exact (isLocallyClosedSemialgebraic_of_isCompact_isSemialgebraic hScomp hSsa).of_homeomorph
    Φ.symm

private def hyperplaneProjectivizationHomeomorph (K : Type*) [RCLike K] (n : ℕ) :
    ℙ K (Fin n → K) ≃ₜ ↥(Projectivization.affineOpen (K := K) (0 : Fin (n + 1)))ᶜ := by
  let f : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) :=
    { toFun v := Fin.cons 0 v
      map_add' u v := by ext k; refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp
      map_smul' c v := by ext k; refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp }
  have hf_inj : Function.Injective f := fun u v h ↦ by
    ext i; simpa [f] using congrFun h i.succ
  let g : ℙ K (Fin n → K) → ↥(Projectivization.affineOpen (K := K) (0 : Fin (n + 1)))ᶜ :=
    fun p ↦ ⟨Projectivization.map f hf_inj p, by
      induction p using Projectivization.ind with | h v hv =>
      rw [Projectivization.map_mk, mem_compl_iff, Projectivization.mk_mem_affineOpen_iff]
      simp [f]⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    rw [Projectivization.isOpenQuotientMap_mk'.isQuotientMap.continuous_iff]
    have hcomp : Projectivization.map f hf_inj ∘ Projectivization.mk' K =
        fun v : {v : Fin n → K // v ≠ 0} ↦
          Projectivization.mk K (f v.val) (map_ne_zero_iff f hf_inj |>.mpr v.property) := by
      ext v; rfl
    rw [hcomp]
    refine Projectivization.continuous_mk ?_ _
    refine continuous_pi fun k ↦ Fin.cases ?_ (fun i ↦ ?_) k
    · exact continuous_const
    · exact (continuous_apply i).comp continuous_subtypeVal
  have hg_bij : Function.Bijective g := by
    refine ⟨fun p q h ↦ Projectivization.map_injective f hf_inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    induction y using Projectivization.ind with | h w hw =>
    rw [mem_compl_iff, Projectivization.mk_mem_affineOpen_iff, not_not] at hy
    have hw_tail : Fin.tail w ≠ 0 := fun htail ↦ hw <| by
      ext k; refine Fin.cases hy (fun i ↦ congrFun htail i) k
    refine ⟨Projectivization.mk K (Fin.tail w) hw_tail, Subtype.ext ?_⟩
    dsimp only [g]
    rw [Projectivization.map_mk]
    congr 1
    ext k; refine Fin.cases hy.symm (fun i ↦ rfl) k
  have : IsClosed (Projectivization.affineOpen (K := K) (0 : Fin (n + 1)))ᶜ :=
    (Projectivization.isOpen_affineOpen (0 : Fin (n + 1))).isClosed_compl
  have : T2Space ↥(Projectivization.affineOpen (K := K) (0 : Fin (n + 1)))ᶜ := inferInstance
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont

private def affineOpenComplComplementHomeomorph (K : Type*) [Field K] [TopologicalSpace K]
    [ContinuousMul K] [ContinuousInv₀ K] [T1Space K] (n : ℕ) :
    ↥((Projectivization.affineOpen (K := K) (0 : Fin (n + 1)))ᶜ)ᶜ ≃ₜ (Fin n → K) :=
  ((Homeomorph.setCongr ((compl_compl _).trans (Set.univ_inter _).symm)).trans
    (Projectivization.interAffineOpenHomeomorph (K := K) (X := Set.univ) (i := (0 : Fin (n + 1)))
      (Z := Set.univ) (by
        rw [Set.univ_inter]
        ext z
        simp only [mem_image, mem_univ, iff_true]
        have hz : z ∈ (Projectivization.affineChart (K := K) (0 : Fin (n + 1))).target := by
          rw [Projectivization.affineChart_target]; exact mem_univ z
        exact ⟨(Projectivization.affineChart (K := K) (0 : Fin (n + 1))).symm z,
          Projectivization.affineChart_source (K := K) (0 : Fin (n + 1)) ▸
            (Projectivization.affineChart (K := K) (0 : Fin (n + 1))).map_target hz,
          (Projectivization.affineChart (K := K) (0 : Fin (n + 1))).right_inv hz⟩))).trans
    (Homeomorph.Set.univ (Fin n → K))

private theorem compactSupportEulerChar_projectivization_succ (K : Type) [RCLike K] {M : ℕ}
    (n : ℕ) (eMat : Matrix (Fin (n + 1)) (Fin (n + 1)) K ≃ₜ (Fin M → ℝ))
    (locus : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) K))
    (proj : ℙ K (Fin (n + 1) → K) → Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hLcomp : IsCompact locus) (hLsa : IsSemialgebraic (eMat '' locus))
    (hEmb : IsClosedEmbedding proj) (hRange : Set.range proj = locus)
    (hInj : Function.Injective proj) (hMem : ∀ p, proj p ∈ locus)
    (hOpenSa : IsSemialgebraic
      (eMat '' (proj '' (Projectivization.affineOpen (K := K) (0 : Fin (n + 1)))))) :
    compactSupportEulerChar (ℙ K (Fin (n + 1) → K)) =
      compactSupportEulerChar (ℙ K (Fin n → K)) + compactSupportEulerChar (Fin n → K) := by
  let S : Set (Fin M → ℝ) := eMat '' locus
  have hScomp : IsCompact S := hLcomp.image eMat.continuous
  let Φ : ℙ K (Fin (n + 1) → K) ≃ₜ ↥(S \ ∅) :=
    ((hEmb.toHomeomorph.trans (Homeomorph.setCongr hRange)).trans
      (eMat.image _)).trans (Homeomorph.setCongr Set.sdiff_empty.symm)
  let U := Projectivization.affineOpen (K := K) (0 : Fin (n + 1))
  let Z : Set (ℙ K (Fin (n + 1) → K)) := Uᶜ
  have hZclosed : IsClosed Z :=
    (Projectivization.isOpen_affineOpen (0 : Fin (n + 1))).isClosed_compl
  have hZsa : IsSemialgebraic (Subtype.val '' (Φ '' Z)) := by
    let Uimg : Set (Fin M → ℝ) := eMat '' (proj '' U)
    have hZeq : Subtype.val '' (Φ '' Z) = S \ Uimg := by
      ext a
      simp only [Z, Uimg, Φ, S, mem_image, mem_compl_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨_, ⟨p, hpU, rfl⟩, rfl⟩
        refine ⟨⟨proj p, hMem p, rfl⟩, ?_⟩
        rintro ⟨_, ⟨q, hqU, rfl⟩, hq⟩
        obtain rfl := hInj (eMat.injective hq)
        exact hpU hqU
      · rintro ⟨⟨A, hA, rfl⟩, hnotU⟩
        obtain ⟨p, rfl⟩ := hRange.symm.subset hA
        refine ⟨Φ p, ⟨p, fun hpU ↦ hnotU ⟨_, ⟨p, hpU, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rw [hZeq]
    exact hLsa.sdiff hOpenSa
  have hsc := (compactSupportEulerChar_eq_add_of_isClosed_semialgebraic
    hScomp hLsa (empty_subset S) isClosed_empty isSemialgebraic_empty Φ hZclosed hZsa).2.2
  rw [hsc,
    Homeomorph.compactSupportEulerChar_eq (hyperplaneProjectivizationHomeomorph K n).symm,
    Homeomorph.compactSupportEulerChar_eq (affineOpenComplComplementHomeomorph K n)]

/-- The compactly supported Euler characteristic of real projective space `ℙ ℝ (Fin N → ℝ)` is
`∑ j ∈ Finset.range N, (-1 : ℤ) ^ j`. -/
@[simp]
theorem compactSupportEulerChar_projectivization_real (N : ℕ) :
    compactSupportEulerChar (ℙ ℝ (Fin N → ℝ)) = ∑ j ∈ Finset.range N, (-1 : ℤ) ^ j := by
  induction N with
  | zero =>
    have : IsEmpty (ℙ ℝ (Fin 0 → ℝ)) :=
      ⟨fun p ↦ p.rep_ne_zero (Subsingleton.elim _ _)⟩
    rw [compactSupportEulerChar_of_isEmpty, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [compactSupportEulerChar_projectivization_succ ℝ n (realMatrixHomeomorph (n + 1))
      (TauCeti.projectorLocus (Fin (n + 1)) ℝ) Projectivization.projector
      (TauCeti.hermitianProjectorLocus_eq_projectorLocus (ι := Fin (n + 1)) (K := ℝ) ▸
        TauCeti.isCompact_hermitianProjectorLocus)
      (isSemialgebraic_image_realMatrixHomeomorph (n + 1) TauCeti.isSemialgebraic_projectorLocus)
      (Projectivization.hermitianProjector_eq_projector (ι := Fin (n + 1)) (K := ℝ) ▸
        Projectivization.isClosedEmbedding_hermitianProjector)
      Projectivization.range_projector
      Projectivization.projector_injective Projectivization.projector_mem_projectorLocus
      (isSemialgebraic_image_realMatrixHomeomorph (n + 1)
        (TauCeti.isSemialgebraic_image_projector_affineOpen (0 : Fin (n + 1)))),
      ih, compactSupportEulerChar_pi_real, Finset.sum_range_succ]

/-- The compactly supported Euler characteristic of complex projective space `ℙ ℂ (Fin N → ℂ)` is
`(N : ℤ)`. -/
@[simp]
theorem compactSupportEulerChar_projectivization_complex (N : ℕ) :
    compactSupportEulerChar (ℙ ℂ (Fin N → ℂ)) = (N : ℤ) := by
  induction N with
  | zero =>
    have : IsEmpty (ℙ ℂ (Fin 0 → ℂ)) :=
      ⟨fun p ↦ p.rep_ne_zero (Subsingleton.elim _ _)⟩
    rw [compactSupportEulerChar_of_isEmpty, Nat.cast_zero]
  | succ n ih =>
    rw [compactSupportEulerChar_projectivization_succ ℂ n (complexMatrixHomeomorph (n + 1))
      (TauCeti.hermitianProjectorLocus (Fin (n + 1)) ℂ) Projectivization.hermitianProjector
      TauCeti.isCompact_hermitianProjectorLocus
      (isSemialgebraic_image_complexMatrixHomeomorph (n + 1)
        TauCeti.isSemialgebraic_hermitianProjectorLocus)
      Projectivization.isClosedEmbedding_hermitianProjector
      Projectivization.range_hermitianProjector
      Projectivization.hermitianProjector_injective
      Projectivization.hermitianProjector_mem_hermitianProjectorLocus
      (isSemialgebraic_image_complexMatrixHomeomorph (n + 1)
        (TauCeti.isSemialgebraic_image_hermitianProjector_affineOpen (0 : Fin (n + 1)))),
      ih, compactSupportEulerChar_pi_complex, Nat.cast_succ]

end TopCat

end PaperLib
