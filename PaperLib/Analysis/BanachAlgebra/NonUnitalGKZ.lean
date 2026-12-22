/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.KaplanskyAupetit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# Non-Unital Gleason–Kahane–Żelazko Theorem, C⋆-Characters, and `C₀(L, ℂ)`

This module extends the unital Gleason–Kahane–Żelazko theorem from
`PaperLib.Analysis.BanachAlgebra.KaplanskyAupetit` to non-unital complex Banach algebras,
non-unital C⋆-algebras, and `C₀(L, ℂ)` on locally compact Hausdorff spaces, together with a
real-scalar sharpness counterexample on `C([0, 1], ℝ)`:

1. **Żelazko's non-unital spectral-selection theorem**:
   For any non-unital complex Banach algebra `A`, a complex-linear functional `φ : A →ₗ[ℂ] ℂ`
   satisfying `∀ a : A, φ a ∈ quasispectrum ℂ a` is multiplicative
   (`LinearMap.map_mul_of_forall_mem_quasispectrum`, `LinearMap.toNonUnitalAlgHomOfQuasispectrum`).
   In particular, every local homomorphism (`∀ a : A, ∃ ψ : A →ₙₐ[ℂ] ℂ, φ a = ψ a`) is
   multiplicative (`LinearMap.map_mul_of_local_nonUnitalAlgHom_complex`), contractive
   (`‖φ a‖ ≤ ‖a‖`), and continuous (`LinearMap.continuous_of_local_nonUnitalAlgHom_complex`).
2. **Automatic `⋆`-preservation of characters on non-unital C⋆-algebras**:
   Every non-unital algebra homomorphism `φ : A →ₙₐ[ℂ] ℂ` on a non-unital complex C⋆-algebra `A`
   preserves `star` (`NonUnitalAlgHom.map_star_complex`,
   `NonUnitalAlgHom.toNonUnitalStarAlgHomComplex`). Consequently, every complex-linear local
   homomorphism on a non-unital C⋆-algebra is a non-unital `⋆`-homomorphism
   (`LinearMap.toNonUnitalStarAlgHomOfLocalComplex`).
3. **Characters of `C₀(L, ℂ)` on locally compact Hausdorff spaces**:
   Via Mathlib's unitization isomorphism `Unitization ℂ C₀(L, ℂ) ≃⋆ₐ[ℂ] C(OnePoint L, ℂ)` and
   `WeakDual.CharacterSpace.homeoEval`, every nonzero `φ : C₀(L, ℂ) →ₙₐ[ℂ] ℂ` is uniquely a point
   evaluation `f ↦ f t` (`ZeroAtInftyContinuousMap.existsUnique_eval_of_ne_zero`,
   `ZeroAtInftyContinuousMap.eq_zero_or_existsUnique_eval`). Combining this with Żelazko's theorem
   characterizes nonzero complex-linear local homomorphisms on `C₀(L, ℂ)` as unique point
   evaluations (`ZeroAtInftyContinuousMap.existsUnique_eval_of_local_ne_zero`).
4. **Real-scalar sharpness witness on `C([0, 1], ℝ)`**:
   The integration functional `realUnitIntervalIntegral : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ`
   satisfies the mean-value / local-homomorphism property
   (`realUnitIntervalIntegral_exists_eval`, `realUnitIntervalIntegral_isLocalHom`) yet fails
   multiplicativity (`realUnitIntervalIntegral_not_multiplicative`), demonstrating that the
   complex scalar field cannot be replaced by `ℝ`.

## Main declarations

* `LinearMap.map_mul_of_forall_mem_quasispectrum`,
  `LinearMap.toNonUnitalAlgHomOfQuasispectrum`,
  `LinearMap.map_mul_of_local_nonUnitalAlgHom_complex`,
  `LinearMap.norm_apply_le_self_of_local_nonUnitalAlgHom_complex`,
  `LinearMap.continuous_of_local_nonUnitalAlgHom_complex`.
* `NonUnitalAlgHom.map_star_complex`,
  `NonUnitalAlgHom.toNonUnitalStarAlgHomComplex`,
  `LinearMap.map_star_of_local_nonUnitalAlgHom_complex`,
  `LinearMap.toNonUnitalStarAlgHomOfLocalComplex`.
* `ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom`,
  `ZeroAtInftyContinuousMap.unitizationStarAlgEquivOnePoint`,
  `ZeroAtInftyContinuousMap.existsUnique_eval_of_ne_zero`,
  `ZeroAtInftyContinuousMap.eq_zero_or_existsUnique_eval`,
  `ZeroAtInftyContinuousMap.existsUnique_eval_of_local_ne_zero`.
* `realUnitIntervalIntegral`,
  `realUnitIntervalIntegral_exists_eval`,
  `realUnitIntervalIntegral_isLocalHom`,
  `realUnitIntervalIntegral_not_multiplicative`.

## References

* Antonio M. Peralta, *A note on 2-local representations of C$^*$-algebras*, arXiv:1312.6850
  (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open scoped ZeroAtInfty

/-! ### 1. Żelazko's Non-Unital Spectral-Selection Theorem -/

namespace LinearMap

section NonUnitalGKZ

/-- Lift a complex-linear functional `φ : A →ₗ[ℂ] ℂ` to `WithLp 1 (Unitization ℂ A) →ₗ[ℂ] ℂ` by
`(λ, a) ↦ λ + φ a`. -/
private def unitizationLiftL1 {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (φ : A →ₗ[ℂ] ℂ) : WithLp 1 (Unitization ℂ A) →ₗ[ℂ] ℂ where
  toFun x := (WithLp.ofLp x).fst + φ (WithLp.ofLp x).snd
  map_add' x y := by
    simp only [WithLp.ofLp_add, Unitization.fst_add, Unitization.snd_add, map_add]
    ring
  map_smul' c x := by
    simp only [WithLp.ofLp_smul, Unitization.fst_smul, Unitization.snd_smul, map_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

private lemma unitizationLiftL1_apply {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (x : WithLp 1 (Unitization ℂ A)) :
    unitizationLiftL1 φ x = (WithLp.ofLp x).fst + φ (WithLp.ofLp x).snd := rfl

private lemma unitizationLiftL1_one {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (φ : A →ₗ[ℂ] ℂ) :
    unitizationLiftL1 φ 1 = 1 := by
  simp [unitizationLiftL1_apply]

private lemma unitizationLiftL1_toLp_inr {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (a : A) :
    unitizationLiftL1 φ (WithLp.toLp 1 (a : Unitization ℂ A)) = φ a := by
  simp [unitizationLiftL1_apply]

private lemma unitizationLiftL1_ne_zero_of_isUnit {A : Type*} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {φ : A →ₗ[ℂ] ℂ}
    (hspec : ∀ a : A, φ a ∈ quasispectrum ℂ a)
    {u : WithLp 1 (Unitization ℂ A)} (hu : IsUnit u) :
    unitizationLiftL1 φ u ≠ 0 := by
  intro hzero
  have hu' : IsUnit (WithLp.ofLp u) :=
    hu.map ((WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := A) ℂ).toRingEquiv :
      WithLp 1 (Unitization ℂ A) →+* Unitization ℂ A)
  set r : ℂ := (WithLp.ofLp u).fst
  set a : A := (WithLp.ofLp u).snd
  have hφa : φ a = -r := eq_neg_of_add_eq_zero_right hzero
  have hmem : -r ∈ spectrum ℂ (a : Unitization ℂ A) := by
    rw [← Unitization.quasispectrum_eq_spectrum_inr ℂ a, ← hφa]
    exact hspec a
  rw [spectrum.mem_iff] at hmem
  have heq : algebraMap ℂ (Unitization ℂ A) (-r) - (a : Unitization ℂ A) = -(WithLp.ofLp u) := by
    apply Unitization.ext
    · simp [r, Unitization.algebraMap_eq_inl]
    · simp [a, Unitization.algebraMap_eq_inl]
  exact hmem (heq ▸ hu'.neg)

section CompleteTower

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A]

/-- **Żelazko's non-unital spectral-selection theorem**: on any non-unital complex Banach algebra
`A`, a `ℂ`-linear functional `φ : A →ₗ[ℂ] ℂ` (not assumed continuous) satisfying
`φ a ∈ quasispectrum ℂ a` for every `a : A` is multiplicative. -/
theorem map_mul_of_forall_mem_quasispectrum {φ : A →ₗ[ℂ] ℂ}
    (hspec : ∀ a : A, φ a ∈ quasispectrum ℂ a) (a b : A) :
    φ (a * b) = φ a * φ b := by
  have hmul := gleason_kahane_zelazko (A := WithLp 1 (Unitization ℂ A))
    (φ := unitizationLiftL1 φ) (unitizationLiftL1_one φ)
    (fun u hu ↦ unitizationLiftL1_ne_zero_of_isUnit hspec hu)
    (WithLp.toLp 1 (a : Unitization ℂ A)) (WithLp.toLp 1 (b : Unitization ℂ A))
  have hprod : WithLp.toLp 1 (a : Unitization ℂ A) * WithLp.toLp 1 (b : Unitization ℂ A) =
      WithLp.toLp 1 ((a * b : A) : Unitization ℂ A) := by
    apply (WithLp.unitizationAlgEquiv ℂ).injective
    simp [Unitization.inr_mul]
  rw [hprod, unitizationLiftL1_toLp_inr, unitizationLiftL1_toLp_inr,
    unitizationLiftL1_toLp_inr] at hmul
  exact hmul

/-- Bundle a complex-linear functional `φ : A →ₗ[ℂ] ℂ` on a non-unital complex Banach algebra
satisfying `∀ a, φ a ∈ quasispectrum ℂ a` as a non-unital algebra homomorphism `A →ₙₐ[ℂ] ℂ`. -/
def toNonUnitalAlgHomOfQuasispectrum {φ : A →ₗ[ℂ] ℂ}
    (hspec : ∀ a : A, φ a ∈ quasispectrum ℂ a) : A →ₙₐ[ℂ] ℂ where
  toFun := φ
  map_zero' := map_zero φ
  map_add' := map_add φ
  map_smul' := map_smul φ
  map_mul' := map_mul_of_forall_mem_quasispectrum hspec

/-- Definitional unfolding of `LinearMap.toNonUnitalAlgHomOfQuasispectrum`. -/
theorem toNonUnitalAlgHomOfQuasispectrum_def {φ : A →ₗ[ℂ] ℂ}
    (hspec : ∀ a : A, φ a ∈ quasispectrum ℂ a) (a : A) :
    toNonUnitalAlgHomOfQuasispectrum hspec a = φ a := rfl

@[simp, grind =]
theorem toNonUnitalAlgHomOfQuasispectrum_apply {φ : A →ₗ[ℂ] ℂ}
    (hspec : ∀ a : A, φ a ∈ quasispectrum ℂ a) (a : A) :
    toNonUnitalAlgHomOfQuasispectrum hspec a = φ a := rfl

/-- **Local homomorphisms on non-unital complex Banach algebras are multiplicative**: if
`φ : A →ₗ[ℂ] ℂ` agrees pointwise with some non-unital character `ψ : A →ₙₐ[ℂ] ℂ` at each `a : A`,
then `φ` is multiplicative. -/
theorem map_mul_of_local_nonUnitalAlgHom_complex {φ : A →ₗ[ℂ] ℂ}
    (hloc : ∀ a : A, ∃ ψ : A →ₙₐ[ℂ] ℂ, φ a = ψ a) (a b : A) :
    φ (a * b) = φ a * φ b := by
  refine map_mul_of_forall_mem_quasispectrum (fun x ↦ ?_) a b
  obtain ⟨ψ, hψ⟩ := hloc x
  rw [hψ]
  exact NonUnitalAlgHom.apply_mem_quasispectrum ψ x

end CompleteTower

section CompleteOnly

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]

/-- Every complex-linear local homomorphism `φ : A →ₗ[ℂ] ℂ` on a non-unital complex Banach algebra
is contractive: `‖φ a‖ ≤ ‖a‖` for all `a : A`. -/
theorem norm_apply_le_self_of_local_nonUnitalAlgHom_complex {φ : A →ₗ[ℂ] ℂ}
    (hloc : ∀ a : A, ∃ ψ : A →ₙₐ[ℂ] ℂ, φ a = ψ a) (a : A) :
    ‖φ a‖ ≤ ‖a‖ := by
  obtain ⟨ψ, hψ⟩ := hloc a
  rw [hψ]
  exact NonUnitalAlgHom.norm_apply_le_self ψ a

/-- Every complex-linear local homomorphism `φ : A →ₗ[ℂ] ℂ` on a non-unital complex Banach algebra
is automatically continuous. -/
theorem continuous_of_local_nonUnitalAlgHom_complex {φ : A →ₗ[ℂ] ℂ}
    (hloc : ∀ a : A, ∃ ψ : A →ₙₐ[ℂ] ℂ, φ a = ψ a) :
    Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun a ↦ by
    simpa using norm_apply_le_self_of_local_nonUnitalAlgHom_complex hloc a

end CompleteOnly

end NonUnitalGKZ

end LinearMap

/-! ### 2. Automatic `⋆`-Preservation of Characters on Non-Unital C⋆-Algebras -/

section NonUnitalCStarCharacters

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- **Automatic `⋆`-preservation on non-unital C⋆-algebras**: every non-unital complex algebra
homomorphism `φ : A →ₙₐ[ℂ] ℂ` from a non-unital complex C⋆-algebra preserves `star`. -/
theorem NonUnitalAlgHom.map_star_complex (φ : A →ₙₐ[ℂ] ℂ) (a : A) :
    φ (star a) = star (φ a) := by
  let ψ : WeakDual.characterSpace ℂ (Unitization ℂ A) :=
    WeakDual.CharacterSpace.equivAlgHom.symm (Unitization.lift φ)
  have hstar := map_star ψ (a : Unitization ℂ A)
  simpa only [ψ, ← Unitization.inr_star, WeakDual.CharacterSpace.equivAlgHom_symm_coe,
    Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, map_zero,
    Unitization.snd_inr, zero_add] using hstar

/-- Upgrade any non-unital character `φ : A →ₙₐ[ℂ] ℂ` on a non-unital complex C⋆-algebra to a
non-unital `⋆`-algebra homomorphism `A →⋆ₙₐ[ℂ] ℂ`. -/
def NonUnitalAlgHom.toNonUnitalStarAlgHomComplex (φ : A →ₙₐ[ℂ] ℂ) : A →⋆ₙₐ[ℂ] ℂ where
  __ := φ
  map_star' := φ.map_star_complex

/-- Definitional unfolding of `NonUnitalAlgHom.toNonUnitalStarAlgHomComplex`. -/
theorem NonUnitalAlgHom.toNonUnitalStarAlgHomComplex_def (φ : A →ₙₐ[ℂ] ℂ) (a : A) :
    φ.toNonUnitalStarAlgHomComplex a = φ a := rfl

@[simp, grind =]
theorem NonUnitalAlgHom.toNonUnitalStarAlgHomComplex_apply (φ : A →ₙₐ[ℂ] ℂ) (a : A) :
    φ.toNonUnitalStarAlgHomComplex a = φ a := rfl

/-- Every complex-linear local homomorphism `φ : A →ₗ[ℂ] ℂ` on a non-unital complex C⋆-algebra
preserves `star`. -/
theorem LinearMap.map_star_of_local_nonUnitalAlgHom_complex {φ : A →ₗ[ℂ] ℂ}
    (hloc : ∀ a : A, ∃ ψ : A →ₙₐ[ℂ] ℂ, φ a = ψ a) (a : A) :
    φ (star a) = star (φ a) :=
  (LinearMap.toNonUnitalAlgHomOfQuasispectrum (φ := φ) fun x ↦ by
    obtain ⟨ψ, hψ⟩ := hloc x
    rw [hψ]
    exact NonUnitalAlgHom.apply_mem_quasispectrum ψ x).map_star_complex a

/-- Bundle a complex-linear local homomorphism `φ : A →ₗ[ℂ] ℂ` on a non-unital complex C⋆-algebra
as a non-unital `⋆`-algebra homomorphism `A →⋆ₙₐ[ℂ] ℂ`. -/
def LinearMap.toNonUnitalStarAlgHomOfLocalComplex {φ : A →ₗ[ℂ] ℂ}
    (hloc : ∀ a : A, ∃ ψ : A →ₙₐ[ℂ] ℂ, φ a = ψ a) : A →⋆ₙₐ[ℂ] ℂ :=
  (LinearMap.toNonUnitalAlgHomOfQuasispectrum (φ := φ) fun a ↦ by
    obtain ⟨ψ, hψ⟩ := hloc a
    rw [hψ]
    exact NonUnitalAlgHom.apply_mem_quasispectrum ψ a).toNonUnitalStarAlgHomComplex

/-- Definitional unfolding of `LinearMap.toNonUnitalStarAlgHomOfLocalComplex`. -/
theorem LinearMap.toNonUnitalStarAlgHomOfLocalComplex_def {φ : A →ₗ[ℂ] ℂ}
    (hloc : ∀ a : A, ∃ ψ : A →ₙₐ[ℂ] ℂ, φ a = ψ a) (a : A) :
    LinearMap.toNonUnitalStarAlgHomOfLocalComplex hloc a = φ a := rfl

@[simp, grind =]
theorem LinearMap.toNonUnitalStarAlgHomOfLocalComplex_apply {φ : A →ₗ[ℂ] ℂ}
    (hloc : ∀ a : A, ∃ ψ : A →ₙₐ[ℂ] ℂ, φ a = ψ a) (a : A) :
    LinearMap.toNonUnitalStarAlgHomOfLocalComplex hloc a = φ a := rfl

end NonUnitalCStarCharacters

/-! ### 3. Characters of `C₀(L, ℂ)` on Locally Compact Hausdorff Spaces -/

namespace ZeroAtInftyContinuousMap

section Characters

variable {L : Type*} [TopologicalSpace L]

/-- Point evaluation at `s : L` as a non-unital `⋆`-algebra homomorphism `C₀(L, ℂ) →⋆ₙₐ[ℂ] ℂ`. -/
def evalNonUnitalStarAlgHom (s : L) : C₀(L, ℂ) →⋆ₙₐ[ℂ] ℂ where
  toFun f := f s
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom`. -/
theorem evalNonUnitalStarAlgHom_def (s : L) (f : C₀(L, ℂ)) :
    evalNonUnitalStarAlgHom s f = f s := rfl

@[simp, grind =]
theorem evalNonUnitalStarAlgHom_apply (s : L) (f : C₀(L, ℂ)) :
    evalNonUnitalStarAlgHom s f = f s := rfl

section OnePointIso

variable [R1Space L]

/-- Complex `⋆`-algebra isomorphism `Unitization ℂ C₀(L, ℂ) ≃⋆ₐ[ℂ] C(OnePoint L, ℂ)` between the
minimal unitization of `C₀(L, ℂ)` and continuous functions on the one-point compactification
`OnePoint L`. -/
noncomputable def unitizationStarAlgEquivOnePoint :
    Unitization ℂ C₀(L, ℂ) ≃⋆ₐ[ℂ] C(OnePoint L, ℂ) :=
  unitizationStarAlgEquiv L ℂ ℂ

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.unitizationStarAlgEquivOnePoint`. -/
theorem unitizationStarAlgEquivOnePoint_def :
    unitizationStarAlgEquivOnePoint (L := L) = unitizationStarAlgEquiv L ℂ ℂ := rfl

@[simp, grind =]
theorem unitizationStarAlgEquivOnePoint_apply_infty (u : Unitization ℂ C₀(L, ℂ)) :
    unitizationStarAlgEquivOnePoint u (OnePoint.infty : OnePoint L) = u.fst :=
  unitizationEquiv_apply_infty u

@[simp, grind =]
theorem unitizationStarAlgEquivOnePoint_apply_coe (u : Unitization ℂ C₀(L, ℂ)) (s : L) :
    unitizationStarAlgEquivOnePoint u (s : OnePoint L) = u.fst + u.snd s :=
  unitizationEquiv_apply_coe u s

@[simp, grind =]
theorem unitizationStarAlgEquivOnePoint_inr (f : C₀(L, ℂ)) :
    unitizationStarAlgEquivOnePoint (f : Unitization ℂ C₀(L, ℂ)) = f.toOnePoint :=
  unitizationEquiv_inr f

@[simp, grind =]
theorem unitizationStarAlgEquivOnePoint_symm_apply (g : C(OnePoint L, ℂ)) :
    unitizationStarAlgEquivOnePoint.symm g =
      Unitization.mk (g OnePoint.infty, g.toZeroAtInfty) := rfl

end OnePointIso

variable [LocallyCompactSpace L] [T2Space L]

/-- **Characters of `C₀(L, ℂ)`**: on a locally compact Hausdorff space `L`, every nonzero
non-unital algebra homomorphism `φ : C₀(L, ℂ) →ₙₐ[ℂ] ℂ` is given by evaluation at a unique point
`t : L`. -/
theorem existsUnique_eval_of_ne_zero {φ : C₀(L, ℂ) →ₙₐ[ℂ] ℂ} (hφ : φ ≠ 0) :
    ∃! t : L, ∀ f : C₀(L, ℂ), φ f = f t := by
  let e : Unitization ℂ C₀(L, ℂ) ≃ₐ[ℂ] C(OnePoint L, ℂ) :=
    (unitizationStarAlgEquivOnePoint (L := L)).toAlgEquiv
  let Φ : C(OnePoint L, ℂ) →ₐ[ℂ] ℂ := (Unitization.lift φ).comp e.symm.toAlgHom
  let χ : WeakDual.characterSpace ℂ C(OnePoint L, ℂ) :=
    WeakDual.CharacterSpace.equivAlgHom.symm Φ
  obtain ⟨x, hx⟩ := (WeakDual.CharacterSpace.continuousMapEval_bijective (OnePoint L) ℂ).2 χ
  have hΦ_eval (g : C(OnePoint L, ℂ)) : Φ g = g x := by
    have h1 : WeakDual.CharacterSpace.continuousMapEval (OnePoint L) ℂ x g = χ g :=
      congrArg (fun ψ : WeakDual.characterSpace ℂ C(OnePoint L, ℂ) ↦ ψ g) hx
    simpa only [WeakDual.CharacterSpace.continuousMapEval_apply_apply, χ,
      WeakDual.CharacterSpace.equivAlgHom_symm_coe] using h1.symm
  have hφ_eval (f : C₀(L, ℂ)) : φ f = f.toOnePoint x := by
    have h2 := hΦ_eval f.toOnePoint
    have he_inv : e.symm f.toOnePoint = (f : Unitization ℂ C₀(L, ℂ)) :=
      e.injective ((e.apply_symm_apply f.toOnePoint).trans (by simp [e]))
    simpa only [Φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, he_inv, Unitization.lift_apply,
      NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, map_zero, Unitization.snd_inr,
      zero_add] using h2
  cases x with
  | infty =>
    exfalso
    apply hφ
    ext f
    simpa using hφ_eval f
  | coe t =>
    refine ⟨t, fun f ↦ by simpa using hφ_eval f, fun s hs ↦ ?_⟩
    have hEq : WeakDual.CharacterSpace.continuousMapEval (OnePoint L) ℂ (s : OnePoint L) =
        WeakDual.CharacterSpace.continuousMapEval (OnePoint L) ℂ (t : OnePoint L) := by
      ext g
      have hgs : Φ g = g s := by
        have hdecomp := e.apply_symm_apply g
        set u := e.symm g
        have hΦu : Φ (e u) = u.fst + φ u.snd := by
          simp [Φ, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]
        have heu : e u (s : OnePoint L) = u.fst + u.snd s := by
          simp [e]
        rw [← hdecomp, hΦu, heu, hs u.snd]
      have hgt : Φ g = g t := hΦ_eval g
      simpa only [WeakDual.CharacterSpace.continuousMapEval_apply_apply] using hgs.symm.trans hgt
    exact OnePoint.coe_injective
      ((WeakDual.CharacterSpace.continuousMapEval_bijective (OnePoint L) ℂ).1 hEq)

/-- Dichotomy for non-unital characters of `C₀(L, ℂ)` on a locally compact Hausdorff space `L`:
every `φ : C₀(L, ℂ) →ₙₐ[ℂ] ℂ` is either `0` or point evaluation at a unique `t : L`. -/
theorem eq_zero_or_existsUnique_eval (φ : C₀(L, ℂ) →ₙₐ[ℂ] ℂ) :
    φ = 0 ∨ ∃! t : L, ∀ f : C₀(L, ℂ), φ f = f t := by
  by_cases hφ : φ = 0
  · exact Or.inl hφ
  · exact Or.inr (existsUnique_eval_of_ne_zero hφ)

/-- **Local homomorphisms on `C₀(L, ℂ)`**: on a locally compact Hausdorff space `L`, every nonzero
complex-linear local homomorphism `φ : C₀(L, ℂ) →ₗ[ℂ] ℂ` is point evaluation at a unique `t : L`. -/
theorem existsUnique_eval_of_local_ne_zero {φ : C₀(L, ℂ) →ₗ[ℂ] ℂ}
    (hloc : ∀ f : C₀(L, ℂ), ∃ ψ : C₀(L, ℂ) →ₙₐ[ℂ] ℂ, φ f = ψ f) (hφ : φ ≠ 0) :
    ∃! t : L, ∀ f : C₀(L, ℂ), φ f = f t := by
  let Φ : C₀(L, ℂ) →ₙₐ[ℂ] ℂ :=
    LinearMap.toNonUnitalAlgHomOfQuasispectrum fun f ↦ by
      obtain ⟨ψ, hψ⟩ := hloc f
      rw [hψ]
      exact NonUnitalAlgHom.apply_mem_quasispectrum ψ f
  have hΦ : Φ ≠ 0 := by
    intro h0
    apply hφ
    ext f
    have hf := DFunLike.congr_fun h0 f
    simpa [Φ] using hf
  simpa [Φ] using existsUnique_eval_of_ne_zero hΦ

end Characters

end ZeroAtInftyContinuousMap

/-! ### 4. Real-Scalar Sharpness Witness on `C([0, 1], ℝ)` -/

section RealScalarSharpness

/-- Integration over `[0, 1]` as an `ℝ`-linear functional on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
noncomputable def realUnitIntervalIntegral : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ t in (0 : ℝ)..1, f (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  map_add' f g := by
    have hf : IntervalIntegrable (fun t ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one t))
        MeasureTheory.volume 0 1 :=
      (f.continuous.comp continuous_projIcc).intervalIntegrable 0 1
    have hg : IntervalIntegrable (fun t ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one t))
        MeasureTheory.volume 0 1 :=
      (g.continuous.comp continuous_projIcc).intervalIntegrable 0 1
    simpa only [add_apply] using intervalIntegral.integral_add hf hg
  map_smul' c f := by
    simpa only [smul_apply, smul_eq_mul, RingHom.id_apply] using
      intervalIntegral.integral_const_mul c (fun t ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one t))

/-- Definitional unfolding of `realUnitIntervalIntegral`. -/
theorem realUnitIntervalIntegral_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    realUnitIntervalIntegral f =
      ∫ t in (0 : ℝ)..1, f (Set.projIcc (0 : ℝ) 1 zero_le_one t) := rfl

@[simp, grind =]
theorem realUnitIntervalIntegral_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    realUnitIntervalIntegral f =
      ∫ t in (0 : ℝ)..1, f (Set.projIcc (0 : ℝ) 1 zero_le_one t) := rfl

/-- By the mean value theorem for integrals, `realUnitIntervalIntegral f` equals `f t` for some
`t ∈ [0, 1]`. -/
theorem realUnitIntervalIntegral_exists_eval (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃ t : Set.Icc (0 : ℝ) 1, realUnitIntervalIntegral f = f t := by
  let g : ℝ → ℝ := fun x ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hg_cont : ContinuousOn g (Set.uIcc (0 : ℝ) 1) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  have h1_int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  obtain ⟨c, hc, hmean⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg (μ := MeasureTheory.volume)
      hg_cont h1_int (fun _ _ ↦ zero_le_one)
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := by
    rwa [Set.uIcc_of_le zero_le_one] at hc
  refine ⟨⟨c, hc_mem⟩, ?_⟩
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one c = ⟨c, hc_mem⟩ :=
    Set.projIcc_of_mem zero_le_one hc_mem
  simpa only [realUnitIntervalIntegral_apply, g, mul_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, hproj] using hmean

/-- `realUnitIntervalIntegral` is a real-linear local algebra homomorphism on
`C(Set.Icc (0 : ℝ) 1, ℝ)`: at every `f`, it agrees with a unital `ℝ`-algebra homomorphism
`C(Set.Icc (0 : ℝ) 1, ℝ) →ₐ[ℝ] ℝ`. -/
theorem realUnitIntervalIntegral_isLocalHom (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃ Φ : C(Set.Icc (0 : ℝ) 1, ℝ) →ₐ[ℝ] ℝ, realUnitIntervalIntegral f = Φ f := by
  obtain ⟨t, ht⟩ := realUnitIntervalIntegral_exists_eval f
  exact ⟨ContinuousMap.evalAlgHom ℝ ℝ t, ht⟩

/-- **Real-scalar sharpness witness**: `realUnitIntervalIntegral` is not multiplicative, as
witnessed by `f(t) = t` (`1 / 3 ≠ (1 / 2) * (1 / 2)`). Thus the Gleason–Kahane–Żelazko and
local-homomorphism theorems fail over `ℝ`. -/
theorem realUnitIntervalIntegral_not_multiplicative :
    ∃ f : C(Set.Icc (0 : ℝ) 1, ℝ),
      realUnitIntervalIntegral (f * f) ≠
        realUnitIntervalIntegral f * realUnitIntervalIntegral f := by
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  refine ⟨f, ?_⟩
  have hf1 : realUnitIntervalIntegral f = 1 / 2 := by
    rw [realUnitIntervalIntegral_apply]
    have hcongr :
        ∫ t in (0 : ℝ)..1, f (Set.projIcc (0 : ℝ) 1 zero_le_one t) = ∫ t in (0 : ℝ)..1, t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
      simp [f, Set.projIcc_of_mem zero_le_one ht']
    rw [hcongr, integral_id]
    norm_num
  have hf2 : realUnitIntervalIntegral (f * f) = 1 / 3 := by
    rw [realUnitIntervalIntegral_apply]
    have hcongr :
        ∫ t in (0 : ℝ)..1, (f * f) (Set.projIcc (0 : ℝ) 1 zero_le_one t) =
          ∫ t in (0 : ℝ)..1, t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
      simp [f, Set.projIcc_of_mem zero_le_one ht', sq]
    rw [hcongr, integral_pow]
    norm_num
  rw [hf1, hf2]
  norm_num

end RealScalarSharpness
