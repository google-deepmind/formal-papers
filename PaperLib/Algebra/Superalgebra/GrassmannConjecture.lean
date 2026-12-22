/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.GradedAlgebra.Equiv
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Homogeneous Grassmann Gradings and the Grassmann Grading Conjecture

This module formalizes the notion of a homogeneous $\mathbb{Z}/2\mathbb{Z}$-grading on an exterior
algebra `ExteriorAlgebra F L`, states the canonical open Grassmann homogeneous grading conjecture
of Fideles, Gomes, Grishkov, and Guimarães (2024, *Linear Algebra Appl.* 680, 93–107), proves its
independence of the chosen countable-rank vector space, establishes base cases for standard
gradings, and constructs an explicit sheared grading on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` witnessing
sharpness of graded isomorphism versus equality.

## Main definitions

* `Superalgebra.IsHomogeneousGrassmannGrading`: predicate characterizing `ZMod 2`-gradings on
  `ExteriorAlgebra F L` for which some vector-space basis of `L` consists of homogeneous linear
  generators.
* `Superalgebra.gradedAlgebraComapGrading`, `Superalgebra.gradedAlgEquivComapGrading`,
  `Superalgebra.exteriorAlgEquivOfLinearEquiv`: pullback of `GradedAlgebra` structures along
  algebra equivalences and functorial exterior-algebra equivalences induced by linear equivalences.
* `Superalgebra.GrassmannHomogeneousGradingConjectureAt`,
  `Superalgebra.GrassmannHomogeneousGradingConjecture`: canonical open conjecture that every
  `ZMod 2`-grading on the countably infinitely generated Grassmann algebra over a field of
  characteristic not `2` is graded-algebra isomorphic to a homogeneous Grassmann grading.
* `Superalgebra.grassmannTailProj`, `Superalgebra.grassmannShearLinMap`,
  `Superalgebra.grassmannShearHom`, `Superalgebra.grassmannShearAlgEquiv`,
  `Superalgebra.grassmannShearGrading`, `Superalgebra.instGradedAlgebraGrassmannShearGrading`:
  explicit unipotent shear automorphism and pulled-back grading on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)`.

## Main results

* `Superalgebra.IsHomogeneousGrassmannGrading.of_basis`,
  `Superalgebra.isHomogeneousGrassmannGrading_iff_exists_basis`,
  `Superalgebra.isHomogeneousGrassmannGrading_comap_iff`: basis characterizations and transport of
  homogeneous Grassmann gradings along linear equivalences.
* `Superalgebra.GrassmannHomogeneousGradingConjecture.at`,
  `Superalgebra.exists_gradedAlgEquiv_homogeneous_iff_of_linearEquiv`,
  `Superalgebra.grassmannHomogeneousGradingConjectureAt_iff_basis`,
  `Superalgebra.grassmannHomogeneousGradingConjectureAt_iff_nat`: specialization and invariance of
  the conjecture across arbitrary countable-basis spaces (`Module.Basis ℕ+ F L` and `ℕ →₀ F`).
* `Superalgebra.isHomogeneousGrassmannGrading_evenOdd`,
  `Superalgebra.isHomogeneousGrassmannGrading_purelyEvenGrading`,
  `Superalgebra.exists_gradedAlgEquiv_homogeneous_of_isHomogeneous`: base cases for canonical and
  homogeneous gradings.
* `Superalgebra.nonempty_gradedAlgEquiv_evenOdd_grassmannShearGrading`,
  `Superalgebra.mem_span_single_one_of_ι_mem_grassmannShearGrading`,
  `Superalgebra.not_isHomogeneousGrassmannGrading_grassmannShearGrading`,
  `Superalgebra.exists_gradedAlgebra_gradedAlgEquiv_evenOdd_not_isHomogeneous`: sharpness witness
  showing `grassmannShearGrading` is graded-algebra isomorphic to `CliffordAlgebra.evenOdd 0` yet
  not a homogeneous Grassmann grading.

## References

* C. Fideles, A. P. Gomes, A. Grishkov, and A. Guimarães, *Linear Algebra Appl.* **680** (2024),
  93–107 (homogeneous $\mathbb{Z}/2\mathbb{Z}$-grading conjecture on the countably infinitely
  generated Grassmann algebra).
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  §7 (Exterior algebras and gradings), ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. XIX
  (Exterior algebras), doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Alan Guimarães, *Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann
  algebra: a survey*, arXiv:2508.15628 (2025) (source licensed under CC BY 4.0).

## Tags

superalgebra, exterior algebra, Grassmann algebra, graded algebra, homogeneous grading
-/

public section

open scoped GradedAlgebra

namespace Superalgebra

/-! ### Homogeneous Grassmann gradings -/

section HomogeneousGrassmannGrading

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- A `ZMod 2`-grading `𝒜` on the exterior algebra `ExteriorAlgebra F L` is *homogeneous* (with
respect to linear generators) if `L` admits a vector-space basis `B : Set L` whose exterior
generators `ExteriorAlgebra.ι F v` (`v ∈ B`) are each homogeneous for `𝒜`. -/
@[expose]
def IsHomogeneousGrassmannGrading (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)) : Prop :=
  ∃ (B : Set L), LinearIndependent F ((↑) : B → L) ∧ Submodule.span F B = ⊤ ∧
    ∀ v ∈ B, ∃ d : ZMod 2, ExteriorAlgebra.ι F v ∈ 𝒜 d

/-- Definitional unfolding of `IsHomogeneousGrassmannGrading`. -/
theorem isHomogeneousGrassmannGrading_def
    (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)) :
    IsHomogeneousGrassmannGrading 𝒜 =
      (∃ (B : Set L), LinearIndependent F ((↑) : B → L) ∧ Submodule.span F B = ⊤ ∧
        ∀ v ∈ B, ∃ d : ZMod 2, ExteriorAlgebra.ι F v ∈ 𝒜 d) := rfl

/-- Characterization of `IsHomogeneousGrassmannGrading`. -/
theorem isHomogeneousGrassmannGrading_iff
    {𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)} :
    IsHomogeneousGrassmannGrading 𝒜 ↔
      ∃ (B : Set L), LinearIndependent F ((↑) : B → L) ∧ Submodule.span F B = ⊤ ∧
        ∀ v ∈ B, ∃ d : ZMod 2, ExteriorAlgebra.ι F v ∈ 𝒜 d := Iff.rfl

/-- If `b : Module.Basis ι F L` is a basis of `L` such that every `ExteriorAlgebra.ι F (b i)` is
homogeneous for `𝒜`, then `IsHomogeneousGrassmannGrading 𝒜` holds. -/
theorem IsHomogeneousGrassmannGrading.of_basis {ι : Type*}
    {𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)} (b : Module.Basis ι F L)
    (h : ∀ i : ι, ∃ d : ZMod 2, ExteriorAlgebra.ι F (b i) ∈ 𝒜 d) :
    IsHomogeneousGrassmannGrading 𝒜 := by
  refine ⟨Set.range b, ?_, b.span_eq, fun _ ⟨i, hi⟩ ↦ hi ▸ h i⟩
  let e : ι ≃ Set.range b := Equiv.ofInjective b b.injective
  exact (linearIndependent_equiv e (f := ((↑) : Set.range b → L))).mp b.linearIndependent

end HomogeneousGrassmannGrading

/-- A `ZMod 2`-grading `𝒜` on `ExteriorAlgebra F L` is homogeneous if and only if there exists a
basis `b : Module.Basis ι F L` indexed by some `ι : Type u` whose exterior images
`ExteriorAlgebra.ι F (b i)` are all homogeneous for `𝒜`. -/
theorem isHomogeneousGrassmannGrading_iff_exists_basis.{u} {F : Type*} {L : Type u} [Field F]
    [AddCommGroup L] [Module F L] (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)) :
    IsHomogeneousGrassmannGrading 𝒜 ↔
      ∃ (ι : Type u) (b : Module.Basis ι F L),
        ∀ i : ι, ∃ d : ZMod 2, ExteriorAlgebra.ι F (b i) ∈ 𝒜 d := by
  refine ⟨fun h ↦ ?_, fun ⟨_, b, hb⟩ ↦ IsHomogeneousGrassmannGrading.of_basis b hb⟩
  obtain ⟨B, hli, hsp, hhom⟩ := isHomogeneousGrassmannGrading_iff.mp h
  refine ⟨↥B, Module.Basis.mk hli (by simpa using hsp.ge), fun i ↦ ?_⟩
  rw [Module.Basis.mk_apply]
  exact hhom i.val i.property

/-! ### Pullback of graded algebra structures and linear-equivalence transfer -/

section ComapAlgebra

variable {R A B : Type*} [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- Pullback of a `GradedAlgebra` structure `ℬ` along an `R`-algebra equivalence `e : A ≃ₐ[R] B`.
Reuses `instDecompositionComapGrading` to avoid decomposition diamonds. -/
@[expose, instance_reducible]
def gradedAlgebraComapGrading (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B) :
    GradedAlgebra (comapGrading ℬ e.toLinearEquiv) :=
  { instDecompositionComapGrading ℬ e.toLinearEquiv with
    one_mem := by
      rw [mem_comapGrading_iff, AlgEquiv.toLinearEquiv_apply, map_one]
      exact SetLike.one_mem_graded ℬ
    mul_mem := fun {i j x y} hx hy ↦ by
      rw [mem_comapGrading_iff, AlgEquiv.toLinearEquiv_apply, map_mul]
      exact SetLike.mul_mem_graded
        (mem_comapGrading_iff.mp hx) (mem_comapGrading_iff.mp hy) }

/-- Definitional unfolding of `gradedAlgebraComapGrading`. -/
theorem gradedAlgebraComapGrading_def (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]
    (e : A ≃ₐ[R] B) :
    gradedAlgebraComapGrading ℬ e =
      { instDecompositionComapGrading ℬ e.toLinearEquiv with
        one_mem := by
          rw [mem_comapGrading_iff, AlgEquiv.toLinearEquiv_apply, map_one]
          exact SetLike.one_mem_graded ℬ
        mul_mem := fun {i j x y} hx hy ↦ by
          rw [mem_comapGrading_iff, AlgEquiv.toLinearEquiv_apply, map_mul]
          exact SetLike.mul_mem_graded
            (mem_comapGrading_iff.mp hx) (mem_comapGrading_iff.mp hy) } := rfl

/-- The canonical graded `R`-algebra equivalence `(comapGrading ℬ e.toLinearEquiv) ≃ₐᵍ[R] ℬ`
induced by an `R`-algebra equivalence `e : A ≃ₐ[R] B`. -/
@[expose]
def gradedAlgEquivComapGrading (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    [GradedAlgebra (comapGrading ℬ e.toLinearEquiv)] :
    (comapGrading ℬ e.toLinearEquiv) ≃ₐᵍ[R] ℬ :=
  { e, e.toAlgHom with map_mem := fun hx ↦ mem_comapGrading_iff.mp hx }

/-- Definitional unfolding of `gradedAlgEquivComapGrading`. -/
theorem gradedAlgEquivComapGrading_def (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]
    (e : A ≃ₐ[R] B) [GradedAlgebra (comapGrading ℬ e.toLinearEquiv)] :
    gradedAlgEquivComapGrading ℬ e =
      { e, e.toAlgHom with map_mem := fun hx ↦ mem_comapGrading_iff.mp hx } := rfl

/-- Evaluation of `gradedAlgEquivComapGrading ℬ e` on an element `x : A`. -/
@[simp, grind =]
theorem gradedAlgEquivComapGrading_apply (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]
    (e : A ≃ₐ[R] B) [GradedAlgebra (comapGrading ℬ e.toLinearEquiv)] (x : A) :
    gradedAlgEquivComapGrading ℬ e x = e x := rfl

/-- Evaluation of `(gradedAlgEquivComapGrading ℬ e).symm` on an element `y : B`. -/
@[simp, grind =]
theorem gradedAlgEquivComapGrading_symm_apply (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]
    (e : A ≃ₐ[R] B) [GradedAlgebra (comapGrading ℬ e.toLinearEquiv)] (y : B) :
    GradedAlgEquiv.symm (gradedAlgEquivComapGrading ℬ e) y = e.symm y := rfl

end ComapAlgebra

section ExteriorLinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The `R`-algebra equivalence `ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R N` induced by an
`R`-linear equivalence `e : M ≃ₗ[R] N`. -/
@[expose]
def exteriorAlgEquivOfLinearEquiv (e : M ≃ₗ[R] N) :
    ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R N :=
  CliffordAlgebra.equivOfIsometry
    { toLinearEquiv := e
      map_app' := fun _ ↦ rfl }

/-- Definitional unfolding of `exteriorAlgEquivOfLinearEquiv`. -/
theorem exteriorAlgEquivOfLinearEquiv_def (e : M ≃ₗ[R] N) :
    exteriorAlgEquivOfLinearEquiv e =
      CliffordAlgebra.equivOfIsometry
        { toLinearEquiv := e
          map_app' := fun _ ↦ rfl } := rfl

/-- Evaluation of `exteriorAlgEquivOfLinearEquiv e` on `ExteriorAlgebra.ι R m`. -/
@[simp, grind =]
theorem exteriorAlgEquivOfLinearEquiv_ι (e : M ≃ₗ[R] N) (m : M) :
    exteriorAlgEquivOfLinearEquiv e (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (e m) := by
  rw [exteriorAlgEquivOfLinearEquiv_def, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.map_apply_ι]
  rfl

/-- Evaluation of `(exteriorAlgEquivOfLinearEquiv e).symm` on `ExteriorAlgebra.ι R n`. -/
@[simp, grind =]
theorem exteriorAlgEquivOfLinearEquiv_symm_ι (e : M ≃ₗ[R] N) (n : N) :
    (exteriorAlgEquivOfLinearEquiv e).symm (ExteriorAlgebra.ι R n) =
      ExteriorAlgebra.ι R (e.symm n) := by
  rw [exteriorAlgEquivOfLinearEquiv_def, CliffordAlgebra.equivOfIsometry_symm,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  rfl

end ExteriorLinearEquiv

/-- Pulling back a `ZMod 2`-grading `ℬ` on `ExteriorAlgebra F L₂` along
`exteriorAlgEquivOfLinearEquiv e` preserves the `IsHomogeneousGrassmannGrading` predicate. -/
@[simp, grind =]
theorem isHomogeneousGrassmannGrading_comap_iff {F L₁ L₂ : Type*} [Field F]
    [AddCommGroup L₁] [Module F L₁] [AddCommGroup L₂] [Module F L₂]
    (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L₂)) (e : L₁ ≃ₗ[F] L₂) :
    IsHomogeneousGrassmannGrading
        (comapGrading ℬ (exteriorAlgEquivOfLinearEquiv e).toLinearEquiv) ↔
      IsHomogeneousGrassmannGrading ℬ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨B, hli, hsp, hhom⟩ := isHomogeneousGrassmannGrading_iff.mp h
    let b₁ : Module.Basis ↥B F L₁ := Module.Basis.mk hli (by simpa using hsp.ge)
    refine IsHomogeneousGrassmannGrading.of_basis (b₁.map e) fun i ↦ ?_
    obtain ⟨d, hd⟩ := hhom i.val i.property
    refine ⟨d, ?_⟩
    rw [mem_comapGrading_iff, AlgEquiv.toLinearEquiv_apply,
      exteriorAlgEquivOfLinearEquiv_ι] at hd
    simpa [b₁] using hd
  · obtain ⟨B, hli, hsp, hhom⟩ := isHomogeneousGrassmannGrading_iff.mp h
    let b₂ : Module.Basis ↥B F L₂ := Module.Basis.mk hli (by simpa using hsp.ge)
    refine IsHomogeneousGrassmannGrading.of_basis (b₂.map e.symm) fun i ↦ ?_
    obtain ⟨d, hd⟩ := hhom i.val i.property
    refine ⟨d, ?_⟩
    rw [mem_comapGrading_iff, AlgEquiv.toLinearEquiv_apply, exteriorAlgEquivOfLinearEquiv_ι]
    simpa [b₂] using hd

/-! ### Canonical Open Conjecture: Grassmann Homogeneous Grading Conjecture -/

section OpenConjecture

/-- The Grassmann homogeneous grading conjecture specialized to a fixed field `F`: every
`ZMod 2`-grading (`GradedAlgebra`) on `ExteriorAlgebra F (ℕ+ →₀ F)` is graded-algebra isomorphic
to a homogeneous Grassmann grading (Fideles, Gomes, Grishkov, and Guimarães 2024,
*Linear Algebra Appl.* 680, 93–107). -/
@[expose]
def GrassmannHomogeneousGradingConjectureAt.{u} (F : Type u) [Field F] : Prop :=
  ∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) [GradedAlgebra 𝒜],
    ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) (_ : GradedAlgebra ℬ),
      IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ)

/-- Definitional unfolding of `GrassmannHomogeneousGradingConjectureAt`. -/
theorem grassmannHomogeneousGradingConjectureAt_def.{u} (F : Type u) [Field F] :
    GrassmannHomogeneousGradingConjectureAt F =
      (∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) [GradedAlgebra 𝒜],
        ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) (_ : GradedAlgebra ℬ),
          IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ)) := rfl

/-- Characterization of `GrassmannHomogeneousGradingConjectureAt`. -/
theorem grassmannHomogeneousGradingConjectureAt_iff.{u} (F : Type u) [Field F] :
    GrassmannHomogeneousGradingConjectureAt F ↔
      (∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) [GradedAlgebra 𝒜],
        ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) (_ : GradedAlgebra ℬ),
          IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ)) := Iff.rfl

/-- Canonical open conjecture of Fideles, Gomes, Grishkov, and Guimarães (2024,
*Linear Algebra Appl.* 680, 93–107): over every field `F` with `(2 : F) ≠ 0`, every
`ZMod 2`-grading (`GradedAlgebra`) on the countably infinitely generated Grassmann algebra
`ExteriorAlgebra F (ℕ+ →₀ F)` is graded-algebra isomorphic to a homogeneous Grassmann grading
`ℬ`. -/
@[expose]
def GrassmannHomogeneousGradingConjecture.{u} : Prop :=
  ∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
    ∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) [GradedAlgebra 𝒜],
      ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) (_ : GradedAlgebra ℬ),
        IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ)

/-- Definitional unfolding of `GrassmannHomogeneousGradingConjecture`. -/
theorem grassmannHomogeneousGradingConjecture_def.{u} :
    GrassmannHomogeneousGradingConjecture.{u} =
      (∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
        ∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) [GradedAlgebra 𝒜],
          ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) (_ : GradedAlgebra ℬ),
            IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ)) := rfl

/-- Characterization of `GrassmannHomogeneousGradingConjecture`. -/
theorem grassmannHomogeneousGradingConjecture_iff.{u} :
    GrassmannHomogeneousGradingConjecture.{u} ↔
      (∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
        ∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) [GradedAlgebra 𝒜],
          ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ+ →₀ F))) (_ : GradedAlgebra ℬ),
            IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ)) := Iff.rfl

/-- Specialization of `GrassmannHomogeneousGradingConjecture` to any field `F` satisfying
`(2 : F) ≠ 0`. -/
theorem GrassmannHomogeneousGradingConjecture.at.{u}
    (h : GrassmannHomogeneousGradingConjecture.{u}) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    GrassmannHomogeneousGradingConjectureAt F :=
  h F h2

private lemma exists_gradedAlgEquiv_homogeneous_of_linearEquiv {F L₁ L₂ : Type*} [Field F]
    [AddCommGroup L₁] [Module F L₁] [AddCommGroup L₂] [Module F L₂] (e : L₁ ≃ₗ[F] L₂)
    (h : ∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L₂)) [GradedAlgebra 𝒜],
      ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L₂)) (_ : GradedAlgebra ℬ),
        IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ)) :
    ∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L₁)) [GradedAlgebra 𝒜],
      ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L₁)) (_ : GradedAlgebra ℬ),
        IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ) := by
  intro 𝒜₁ _
  let E : ExteriorAlgebra F L₁ ≃ₐ[F] ExteriorAlgebra F L₂ := exteriorAlgEquivOfLinearEquiv e
  let 𝒜₂ := comapGrading 𝒜₁ E.symm.toLinearEquiv
  let _ : GradedAlgebra 𝒜₂ := gradedAlgebraComapGrading 𝒜₁ E.symm
  let φ₁ : 𝒜₂ ≃ₐᵍ[F] 𝒜₁ := gradedAlgEquivComapGrading 𝒜₁ E.symm
  obtain ⟨ℬ₂, _, hhom₂, ⟨φ₂⟩⟩ := h 𝒜₂
  let ℬ₁ := comapGrading ℬ₂ E.toLinearEquiv
  let _ : GradedAlgebra ℬ₁ := gradedAlgebraComapGrading ℬ₂ E
  let φ₃ : ℬ₁ ≃ₐᵍ[F] ℬ₂ := gradedAlgEquivComapGrading ℬ₂ E
  refine ⟨ℬ₁, inferInstance, (isHomogeneousGrassmannGrading_comap_iff ℬ₂ e).mpr hhom₂,
    ⟨(φ₁.symm.trans φ₂).trans φ₃.symm⟩⟩

/-- Existence of a graded-algebra isomorphism to a homogeneous Grassmann grading transfers across
any `F`-linear equivalence `e : L₁ ≃ₗ[F] L₂`. -/
theorem exists_gradedAlgEquiv_homogeneous_iff_of_linearEquiv {F L₁ L₂ : Type*} [Field F]
    [AddCommGroup L₁] [Module F L₁] [AddCommGroup L₂] [Module F L₂] (e : L₁ ≃ₗ[F] L₂) :
    (∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L₁)) [GradedAlgebra 𝒜],
      ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L₁)) (_ : GradedAlgebra ℬ),
        IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ)) ↔
    (∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L₂)) [GradedAlgebra 𝒜],
      ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L₂)) (_ : GradedAlgebra ℬ),
        IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ)) :=
  ⟨exists_gradedAlgEquiv_homogeneous_of_linearEquiv e.symm,
    exists_gradedAlgEquiv_homogeneous_of_linearEquiv e⟩

/-- Independence of the countable-rank vector space: for any `F`-vector space `L` equipped with a
basis `b : Module.Basis ℕ+ F L`, `GrassmannHomogeneousGradingConjectureAt F` holds if and only if
every `ZMod 2`-grading on `ExteriorAlgebra F L` is graded-algebra isomorphic to a homogeneous
Grassmann grading. -/
theorem grassmannHomogeneousGradingConjectureAt_iff_basis.{u} {F : Type u} {L : Type*} [Field F]
    [AddCommGroup L] [Module F L] (b : Module.Basis ℕ+ F L) :
    GrassmannHomogeneousGradingConjectureAt F ↔
      ∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)) [GradedAlgebra 𝒜],
        ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L)) (_ : GradedAlgebra ℬ),
          IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ) :=
  (exists_gradedAlgEquiv_homogeneous_iff_of_linearEquiv b.repr).symm

/-- `GrassmannHomogeneousGradingConjectureAt F` is equivalently formulated on the `ℕ`-indexed
free space `ℕ →₀ F` via `Equiv.pnatEquivNat`. -/
theorem grassmannHomogeneousGradingConjectureAt_iff_nat.{u} (F : Type u) [Field F] :
    GrassmannHomogeneousGradingConjectureAt F ↔
      ∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ →₀ F))) [GradedAlgebra 𝒜],
        ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F (ℕ →₀ F))) (_ : GradedAlgebra ℬ),
          IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ) :=
  grassmannHomogeneousGradingConjectureAt_iff_basis
    (Finsupp.basisSingleOne.reindex Equiv.pnatEquivNat.symm)

end OpenConjecture

/-! ### Base cases -/

section BaseCases

/-- For any vector space `L` over a field `F`, the canonical `ZMod 2`-grading
`CliffordAlgebra.evenOdd (0 : QuadraticForm F L)` on `ExteriorAlgebra F L` is a homogeneous
Grassmann grading. -/
theorem isHomogeneousGrassmannGrading_evenOdd {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] :
    IsHomogeneousGrassmannGrading (CliffordAlgebra.evenOdd (0 : QuadraticForm F L)) :=
  IsHomogeneousGrassmannGrading.of_basis (Module.Basis.ofVectorSpace F L) fun _ ↦
    ⟨1, CliffordAlgebra.ι_mem_evenOdd_one _ _⟩

/-- For any vector space `L` over a field `F`, the purely even `ZMod 2`-grading
`purelyEvenGrading F (ExteriorAlgebra F L)` on `ExteriorAlgebra F L` is a homogeneous Grassmann
grading. -/
theorem isHomogeneousGrassmannGrading_purelyEvenGrading {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] :
    IsHomogeneousGrassmannGrading (purelyEvenGrading F (ExteriorAlgebra F L)) :=
  IsHomogeneousGrassmannGrading.of_basis (Module.Basis.ofVectorSpace F L) fun _ ↦
    ⟨0, mem_purelyEvenGrading_zero F (ExteriorAlgebra F L) _⟩

/-- Any `ZMod 2`-graded algebra `𝒜` on `ExteriorAlgebra F L` that satisfies
`IsHomogeneousGrassmannGrading 𝒜` admits a homogeneous Grassmann grading graded-algebra isomorphic
to `𝒜` (namely `𝒜` itself). -/
theorem exists_gradedAlgEquiv_homogeneous_of_isHomogeneous {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)) [GradedAlgebra 𝒜]
    (h𝒜 : IsHomogeneousGrassmannGrading 𝒜) :
    ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L)) (_ : GradedAlgebra ℬ),
      IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ) :=
  ⟨𝒜, inferInstance, h𝒜, ⟨GradedAlgEquiv.refl F 𝒜⟩⟩

end BaseCases

/-! ### Sharpness witness: graded-algebra equivalence does not imply homogeneity -/

section SharpnessWitness

/-- Linear projection on `ℕ+ →₀ ℚ` killing the first coordinate `1 : ℕ+`, sending
`v ↦ v - v 1 • Finsupp.single 1 1`. -/
@[expose]
noncomputable def grassmannTailProj : (ℕ+ →₀ ℚ) →ₗ[ℚ] (ℕ+ →₀ ℚ) where
  toFun v := v - v 1 • Finsupp.single (1 : ℕ+) (1 : ℚ)
  map_add' u v := by
    simp only [add_apply, add_smul]
    abel
  map_smul' c v := by
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]

/-- Definitional unfolding of `grassmannTailProj`. -/
theorem grassmannTailProj_def (v : ℕ+ →₀ ℚ) :
    grassmannTailProj v = v - v 1 • Finsupp.single (1 : ℕ+) (1 : ℚ) := rfl

/-- `grassmannTailProj v` vanishes at coordinate `1 : ℕ+`. -/
@[simp, grind =]
theorem grassmannTailProj_apply_one (v : ℕ+ →₀ ℚ) : grassmannTailProj v 1 = 0 := by
  simp [grassmannTailProj_def]

/-- `grassmannTailProj` annihilates the first basis vector `Finsupp.single 1 1`. -/
@[simp, grind =]
theorem grassmannTailProj_single_one :
    grassmannTailProj (Finsupp.single (1 : ℕ+) (1 : ℚ)) = 0 := by
  ext n
  simp [grassmannTailProj_def]

/-- `grassmannTailProj` is idempotent. -/
@[simp, grind =]
theorem grassmannTailProj_idem (v : ℕ+ →₀ ℚ) :
    grassmannTailProj (grassmannTailProj v) = grassmannTailProj v := by
  simp [grassmannTailProj_def]

/-- Decomposition `v 1 • Finsupp.single 1 1 + grassmannTailProj v = v`. -/
@[grind =]
theorem apply_one_smul_add_grassmannTailProj (v : ℕ+ →₀ ℚ) :
    v 1 • Finsupp.single (1 : ℕ+) (1 : ℚ) + grassmannTailProj v = v := by
  rw [grassmannTailProj_def, add_sub_cancel]

/-- Linear map `(ℕ+ →₀ ℚ) →ₗ[ℚ] ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` sending `v` to
`ι ℚ v + s • (ι ℚ (Finsupp.single 1 1) * ι ℚ (grassmannTailProj v))`. -/
@[expose]
noncomputable def grassmannShearLinMap (s : ℚ) :
    (ℕ+ →₀ ℚ) →ₗ[ℚ] ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) where
  toFun v :=
    ExteriorAlgebra.ι ℚ v +
      s • (ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
        ExteriorAlgebra.ι ℚ (grassmannTailProj v))
  map_add' u v := by
    simp only [map_add, mul_add, smul_add]
    abel
  map_smul' c v := by
    simp only [map_smul, mul_smul_comm, smul_add, RingHom.id_apply, smul_comm c s]

/-- Definitional unfolding of `grassmannShearLinMap`. -/
theorem grassmannShearLinMap_def (s : ℚ) (v : ℕ+ →₀ ℚ) :
    grassmannShearLinMap s v =
      ExteriorAlgebra.ι ℚ v +
        s • (ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
          ExteriorAlgebra.ι ℚ (grassmannTailProj v)) := rfl

/-- Every vector image `grassmannShearLinMap s v` squares to zero in
`ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)`. -/
theorem grassmannShearLinMap_sq_zero (s : ℚ) (v : ℕ+ →₀ ℚ) :
    grassmannShearLinMap s v * grassmannShearLinMap s v = 0 := by
  let e₁ : ℕ+ →₀ ℚ := Finsupp.single (1 : ℕ+) (1 : ℚ)
  let x : ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) := ExteriorAlgebra.ι ℚ e₁
  let y : ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) := ExteriorAlgebra.ι ℚ (grassmannTailProj v)
  let a : ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) := ExteriorAlgebra.ι ℚ v
  have hx : x * x = 0 := ExteriorAlgebra.ι_sq_zero e₁
  have hy : y * y = 0 := ExteriorAlgebra.ι_sq_zero (grassmannTailProj v)
  have ha : a * a = 0 := ExteriorAlgebra.ι_sq_zero v
  have hyx : y * x = -(x * y) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact ExteriorAlgebra.ι_add_mul_swap e₁ (grassmannTailProj v)
  have hadecomp : a = v 1 • x + y := by
    change ExteriorAlgebra.ι ℚ v = v 1 • ExteriorAlgebra.ι ℚ e₁ + ExteriorAlgebra.ι ℚ _
    rw [← map_smul, ← map_add, apply_one_smul_add_grassmannTailProj]
  -- Step 1: Cross-products of `x * y` with `x`, `y`, `a`, and itself vanish by `x^2 = y^2 = 0`.
  have hxy_x : (x * y) * x = 0 := by
    rw [mul_assoc, hyx, mul_neg, ← mul_assoc, hx, zero_mul, neg_zero]
  have hxy_y : (x * y) * y = 0 := by
    rw [mul_assoc, hy, mul_zero]
  have hx_xy : x * (x * y) = 0 := by
    rw [← mul_assoc, hx, zero_mul]
  have hy_xy : y * (x * y) = 0 := by
    rw [← mul_assoc, hyx, neg_mul, mul_assoc, hy, mul_zero, neg_zero]
  have ha_xy : a * (x * y) = 0 := by
    rw [hadecomp, add_mul, smul_mul_assoc, hx_xy, hy_xy, smul_zero, add_zero]
  have hxy_a : (x * y) * a = 0 := by
    rw [hadecomp, mul_add, mul_smul_comm, hxy_x, hxy_y, smul_zero, add_zero]
  have hxy_sq : (x * y) * (x * y) = 0 := by
    rw [← mul_assoc, hxy_x, zero_mul]
  -- Step 2: Expand `(a + s • (x * y)) ^ 2`.
  change (a + s • (x * y)) * (a + s • (x * y)) = 0
  simp only [add_mul, mul_add, ha, smul_mul_assoc, mul_smul_comm, ha_xy, hxy_a, hxy_sq,
    smul_zero, add_zero]

/-- One-parameter family of unipotent shear `ℚ`-algebra endomorphisms of
`ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)`, sending `ι ℚ v` to
`ι ℚ v + s • (ι ℚ (Finsupp.single 1 1) * ι ℚ (grassmannTailProj v))`. -/
@[expose]
noncomputable def grassmannShearHom (s : ℚ) :
    ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) →ₐ[ℚ] ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) :=
  ExteriorAlgebra.lift ℚ ⟨grassmannShearLinMap s, grassmannShearLinMap_sq_zero s⟩

/-- Definitional unfolding of `grassmannShearHom`. -/
theorem grassmannShearHom_def (s : ℚ) :
    grassmannShearHom s =
      ExteriorAlgebra.lift ℚ ⟨grassmannShearLinMap s, grassmannShearLinMap_sq_zero s⟩ := rfl

/-- Evaluation of `grassmannShearHom s` on a linear generator `ExteriorAlgebra.ι ℚ v`. -/
@[grind =]
theorem grassmannShearHom_ι (s : ℚ) (v : ℕ+ →₀ ℚ) :
    grassmannShearHom s (ExteriorAlgebra.ι ℚ v) =
      ExteriorAlgebra.ι ℚ v +
        s • (ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
          ExteriorAlgebra.ι ℚ (grassmannTailProj v)) := by
  rw [grassmannShearHom_def, ExteriorAlgebra.lift_ι_apply, grassmannShearLinMap_def]

/-- Composing `grassmannShearHom s` with `grassmannShearHom (-s)` yields the identity algebra
homomorphism. -/
theorem grassmannShearHom_comp_neg (s : ℚ) :
    (grassmannShearHom s).comp (grassmannShearHom (-s)) =
      AlgHom.id ℚ (ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.coe_id, id_eq, grassmannShearHom_ι, map_add, map_smul, map_mul,
    grassmannTailProj_single_one, map_zero, mul_zero, smul_zero, add_zero, grassmannTailProj_idem]
  have hsq : ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
      ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  rw [mul_add, mul_smul_comm, ← mul_assoc, hsq, zero_mul, smul_zero, add_zero, neg_smul,
    add_assoc, add_neg_cancel, add_zero]

/-- Explicit unipotent `ℚ`-algebra automorphism `Φ : ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) ≃ₐ[ℚ] ...`
sending `e₁ ↦ e₁` and `eₙ ↦ eₙ - e₁ * eₙ` for `n > 1`, with inverse `e₁ ↦ e₁`,
`eₙ ↦ eₙ + e₁ * eₙ`. -/
@[expose]
noncomputable def grassmannShearAlgEquiv :
    ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) ≃ₐ[ℚ] ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) :=
  AlgEquiv.ofAlgHom (grassmannShearHom (-1)) (grassmannShearHom 1)
    (by simpa using grassmannShearHom_comp_neg (-1 : ℚ))
    (by simpa using grassmannShearHom_comp_neg (1 : ℚ))

/-- Definitional unfolding of `grassmannShearAlgEquiv`. -/
theorem grassmannShearAlgEquiv_def :
    grassmannShearAlgEquiv =
      AlgEquiv.ofAlgHom (grassmannShearHom (-1)) (grassmannShearHom 1)
        (by simpa using grassmannShearHom_comp_neg (-1 : ℚ))
        (by simpa using grassmannShearHom_comp_neg (1 : ℚ)) := rfl

/-- Evaluation of `grassmannShearAlgEquiv` on a linear generator `ExteriorAlgebra.ι ℚ v`. -/
@[simp, grind =]
theorem grassmannShearAlgEquiv_ι (v : ℕ+ →₀ ℚ) :
    grassmannShearAlgEquiv (ExteriorAlgebra.ι ℚ v) =
      ExteriorAlgebra.ι ℚ v -
        ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
          ExteriorAlgebra.ι ℚ (grassmannTailProj v) := by
  change grassmannShearHom (-1) (ExteriorAlgebra.ι ℚ v) = _
  rw [grassmannShearHom_ι, neg_smul, one_smul, sub_eq_add_neg]

/-- Evaluation of `grassmannShearAlgEquiv.symm` on a linear generator `ExteriorAlgebra.ι ℚ v`. -/
@[simp, grind =]
theorem grassmannShearAlgEquiv_symm_ι (v : ℕ+ →₀ ℚ) :
    grassmannShearAlgEquiv.symm (ExteriorAlgebra.ι ℚ v) =
      ExteriorAlgebra.ι ℚ v +
        ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
          ExteriorAlgebra.ι ℚ (grassmannTailProj v) := by
  change grassmannShearHom 1 (ExteriorAlgebra.ι ℚ v) = _
  rw [grassmannShearHom_ι, one_smul]

/-- The sheared `ZMod 2`-grading on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` obtained by pulling back the
canonical grading `CliffordAlgebra.evenOdd 0` along `grassmannShearAlgEquiv`. -/
@[expose]
noncomputable def grassmannShearGrading :
    ZMod 2 → Submodule ℚ (ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)) :=
  comapGrading (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)))
    grassmannShearAlgEquiv.toLinearEquiv

/-- Definitional unfolding of `grassmannShearGrading`. -/
theorem grassmannShearGrading_def :
    grassmannShearGrading =
      comapGrading (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)))
        grassmannShearAlgEquiv.toLinearEquiv := rfl

/-- Membership characterization for `grassmannShearGrading`. -/
@[simp, grind =]
theorem mem_grassmannShearGrading_iff {d : ZMod 2} {x : ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)} :
    x ∈ grassmannShearGrading d ↔
      grassmannShearAlgEquiv x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)) d :=
  Iff.rfl

/-- Canonical `GradedAlgebra` instance on `grassmannShearGrading`. -/
noncomputable instance instGradedAlgebraGrassmannShearGrading :
    GradedAlgebra grassmannShearGrading :=
  gradedAlgebraComapGrading (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)))
    grassmannShearAlgEquiv

/-- The canonical grading `CliffordAlgebra.evenOdd 0` and the sheared grading
`grassmannShearGrading` on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` are graded-algebra isomorphic. -/
theorem nonempty_gradedAlgEquiv_evenOdd_grassmannShearGrading :
    Nonempty
      ((CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ))) ≃ₐᵍ[ℚ]
        grassmannShearGrading) := by
  let φ : grassmannShearGrading ≃ₐᵍ[ℚ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)) :=
    { grassmannShearAlgEquiv, grassmannShearAlgEquiv.toAlgHom with
      map_mem := fun hx ↦ mem_grassmannShearGrading_iff.mp hx }
  exact ⟨φ.symm⟩

/-- Every vector `v : ℕ+ →₀ ℚ` whose exterior generator `ExteriorAlgebra.ι ℚ v` is homogeneous
for `grassmannShearGrading` lies in the one-dimensional span `ℚ ∙ Finsupp.single 1 1`. -/
theorem mem_span_single_one_of_ι_mem_grassmannShearGrading {v : ℕ+ →₀ ℚ} {d : ZMod 2}
    (hv : ExteriorAlgebra.ι ℚ v ∈ grassmannShearGrading d) :
    v ∈ Submodule.span ℚ {Finsupp.single (1 : ℕ+) (1 : ℚ)} := by
  rw [mem_grassmannShearGrading_iff, grassmannShearAlgEquiv_ι] at hv
  have hodd : ExteriorAlgebra.ι ℚ v ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)) 1 :=
    CliffordAlgebra.ι_mem_evenOdd_one _ _
  have heven : ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
        ExteriorAlgebra.ι ℚ (grassmannTailProj v) ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)) 0 :=
    CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _
  rcases eq_zero_or_eq_one d with rfl | rfl
  · -- Step 1: Even case (`d = 0`) forces `ι ℚ v` into `evenOdd 0 ⊓ evenOdd 1 = ⊥`, so `v = 0`.
    have hboth : ExteriorAlgebra.ι ℚ v ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)) 0 ⊓
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)) 1 :=
      ⟨by simpa using Submodule.add_mem _ hv heven, hodd⟩
    rw [(CliffordAlgebra.evenOdd_isCompl _).inf_eq_bot, Submodule.mem_bot,
      ExteriorAlgebra.ι_eq_zero_iff] at hboth
    rw [hboth]
    exact Submodule.zero_mem _
  · -- Step 2: Odd case (`d = 1`) forces the even quadratic term `ι e₁ * ι (tail v)` to vanish;
    -- left contraction by the first coordinate functional then kills `grassmannTailProj v`.
    have hprod_odd : ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
          ExteriorAlgebra.ι ℚ (grassmannTailProj v) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)) 1 := by
      simpa using Submodule.sub_mem _ hodd hv
    have hprod_zero : ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
        ExteriorAlgebra.ι ℚ (grassmannTailProj v) = 0 := by
      have hboth : ExteriorAlgebra.ι ℚ (Finsupp.single (1 : ℕ+) (1 : ℚ)) *
            ExteriorAlgebra.ι ℚ (grassmannTailProj v) ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)) 0 ⊓
            CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)) 1 :=
        ⟨heven, hprod_odd⟩
      rwa [(CliffordAlgebra.evenOdd_isCompl _).inf_eq_bot, Submodule.mem_bot] at hboth
    have hcon := congrArg
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ)))
        (FunLike.evalLinearMap ℚ (ℕ+ →₀ ℚ) (1 : ℕ+)))
      hprod_zero
    rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, map_zero] at hcon
    have hl1 : FunLike.evalLinearMap ℚ (ℕ+ →₀ ℚ) (1 : ℕ+)
        (Finsupp.single (1 : ℕ+) (1 : ℚ)) = 1 :=
      Finsupp.single_eq_same
    have hl_tail : FunLike.evalLinearMap ℚ (ℕ+ →₀ ℚ) (1 : ℕ+)
        (grassmannTailProj v) = 0 :=
      grassmannTailProj_apply_one v
    rw [hl1, hl_tail, one_smul, map_zero, mul_zero, sub_zero,
      ExteriorAlgebra.ι_eq_zero_iff] at hcon
    rw [← apply_one_smul_add_grassmannTailProj v, hcon, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- The sheared grading `grassmannShearGrading` is not a homogeneous Grassmann grading: no
spanning subset of `ℕ+ →₀ ℚ` consists of vectors whose exterior images are homogeneous. -/
theorem not_isHomogeneousGrassmannGrading_grassmannShearGrading :
    ¬ IsHomogeneousGrassmannGrading grassmannShearGrading := by
  intro h
  obtain ⟨B, _, hspan, hhom⟩ := isHomogeneousGrassmannGrading_iff.mp h
  have hle : Submodule.span ℚ B ≤ Submodule.span ℚ {Finsupp.single (1 : ℕ+) (1 : ℚ)} :=
    Submodule.span_le.mpr fun v hv ↦ by
      obtain ⟨d, hd⟩ := hhom v hv
      exact mem_span_single_one_of_ι_mem_grassmannShearGrading hd
  have hmem : Finsupp.single (2 : ℕ+) (1 : ℚ) ∈
      Submodule.span ℚ {Finsupp.single (1 : ℕ+) (1 : ℚ)} := by
    rw [hspan] at hle
    exact hle Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h2 := DFunLike.congr_fun hc (2 : ℕ+)
  simp at h2

/-- Sharpness witness for `GrassmannHomogeneousGradingConjecture`: `grassmannShearGrading` is a
`ZMod 2`-grading (`GradedAlgebra`) on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` that is graded-algebra
isomorphic to the canonical homogeneous grading `CliffordAlgebra.evenOdd 0` yet is not itself a
homogeneous Grassmann grading. -/
theorem exists_gradedAlgebra_gradedAlgEquiv_evenOdd_not_isHomogeneous :
    ∃ (ℬ : ZMod 2 → Submodule ℚ (ExteriorAlgebra ℚ (ℕ+ →₀ ℚ))) (_ : GradedAlgebra ℬ),
      Nonempty ((CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℕ+ →₀ ℚ))) ≃ₐᵍ[ℚ] ℬ) ∧
        ¬ IsHomogeneousGrassmannGrading ℬ :=
  ⟨grassmannShearGrading, instGradedAlgebraGrassmannShearGrading,
    nonempty_gradedAlgEquiv_evenOdd_grassmannShearGrading,
    not_isHomogeneousGrassmannGrading_grassmannShearGrading⟩

end SharpnessWitness

end Superalgebra
