module

public import PaperLib.LinearAlgebra.LinearMap.CommutingSquare
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.LinearAlgebra.Trace.Projective

import TauCeti.LinearAlgebra.Trace.Prod

/-!
# Intertwining Subquotient Endomorphisms and Fowler–Guest Trace Identities

Given an `R`-linear map `T : V →ₗ[R] W` intertwining endomorphisms `A : Module.End R V` and
`B : Module.End R W` (`LinearMap.IsIntertwining A B T`, i.e., `B ∘ₗ T = T ∘ₗ A`), `A`
restricts to `hf.kerEndo` on `LinearMap.ker T`, `B` restricts to `hf.rangeEndo` on
`LinearMap.range T` and descends (over a ring) to `hf.cokerEndo` on `W ⧸ LinearMap.range T`,
and—modulo an `A`-invariant submodule `R₀ ≤ V`—`hf.kerEndo` descends to `hf.relKerEndo` on
`LinearMap.ker T ⧸ R₀.submoduleOf (LinearMap.ker T)`.

This module develops endomorphism-pair closure and subquotient power compatibility, inner-product
orthogonal-complement and Hilbert-adjoint-kernel realizations and conjugacies, and projective and
free short-exact trace additivity together with the Fowler–Guest intertwining rank–nullity trace
identities.

## Main declarations

* `LinearMap.IsIntertwining.relKerEndo`: induced endomorphism on
  `LinearMap.ker T ⧸ R₀.submoduleOf (LinearMap.ker T)` for an `A`-invariant submodule
  `R₀ ≤ V`.
* `LinearMap.rangeOrthogonalEndo`, `LinearMap.kerAdjointEndo`, `LinearMap.cokerEquivKerAdjoint`,
  `LinearMap.IsIntertwining.relKerOrthogonalEndo`, `LinearMap.relKerEquivInfOrthogonal`:
  orthogonal-complement and Hilbert-adjoint-kernel realizations and quotient equivalences.
* `Module.Projective.of_exact`, `Module.Projective.of_submodule_quotient`,
  `Module.Free.of_exact`, `Module.Free.of_submodule_quotient`,
  `LinearMap.projectiveTrace_prodMap_add_inl_comp_snd`,
  `LinearMap.projectiveTrace_eq_add_of_exact`, `LinearMap.projectiveTrace_quotient_add_restrict`,
  `LinearMap.trace_quotient_add_restrict`: projective/free short-exact permanence and trace
  additivity.
* `LinearMap.IsIntertwining.trace_kerEndo_sub_cokerEndo`,
  `LinearMap.IsIntertwining.trace_relKerEndo_sub_cokerEndo`,
  `LinearMap.IsIntertwining.trace_relKerOrthogonalEndo_sub_kerAdjointEndo`: Fowler–Guest
  intertwining rank–nullity trace identities.

## References

* John Owen, Bernd Schulze, *Mobility of geometric constraint systems with extrusion symmetry*,
  arXiv:2304.12740 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap

/-! ### Endomorphism-pair closure, power compatibility, and relative kernel endomorphisms -/

section EndPairSemiring

variable {R V W : Type*} [Semiring R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Every `R`-linear map `T : V →ₗ[R] W` intertwines the zero endomorphisms on `V` and `W`. -/
@[simp]
theorem isIntertwining_zero_end (T : V →ₗ[R] W) :
    IsIntertwining (0 : V →ₗ[R] V) (0 : W →ₗ[R] W) T := by
  rw [isIntertwining_def, zero_comp, comp_zero]

/-- Every `R`-linear map `T : V →ₗ[R] W` intertwines the identity endomorphisms on `V` and
`W`. -/
@[simp]
theorem isIntertwining_id_end (T : V →ₗ[R] W) :
    IsIntertwining (.id : V →ₗ[R] V) (.id : W →ₗ[R] W) T := by
  rw [isIntertwining_def, id_comp, comp_id]

/-- Every `R`-linear map `T : V →ₗ[R] W` intertwines `1 : Module.End R V` and
`1 : Module.End R W`. -/
@[simp]
theorem isIntertwining_one_end (T : V →ₗ[R] W) :
    IsIntertwining (1 : Module.End R V) (1 : Module.End R W) T :=
  isIntertwining_id_end T

/-- If `T` intertwines `(A₁, B₁)` and `(A₂, B₂)`, then `T` intertwines
`(A₁ + A₂, B₁ + B₂)`. -/
theorem IsIntertwining.add_end {A₁ A₂ : V →ₗ[R] V} {B₁ B₂ : W →ₗ[R] W}
    {T : V →ₗ[R] W} (h₁ : IsIntertwining A₁ B₁ T) (h₂ : IsIntertwining A₂ B₂ T) :
    IsIntertwining (A₁ + A₂) (B₁ + B₂) T := by
  rw [isIntertwining_def, add_comp, comp_add, h₁, h₂]

/-- If `T` intertwines `(A₁, B₁)` and `(A₂, B₂)`, then `T` intertwines
`(A₁ ∘ₗ A₂, B₁ ∘ₗ B₂)`. -/
theorem IsIntertwining.comp_end {A₁ A₂ : V →ₗ[R] V} {B₁ B₂ : W →ₗ[R] W}
    {T : V →ₗ[R] W} (h₁ : IsIntertwining A₁ B₁ T) (h₂ : IsIntertwining A₂ B₂ T) :
    IsIntertwining (A₁ ∘ₗ A₂) (B₁ ∘ₗ B₂) T := by
  rw [isIntertwining_def, comp_assoc, h₂, ← comp_assoc, h₁, comp_assoc]

/-- Multiplicative endomorphism-pair closure in `Module.End`. -/
theorem IsIntertwining.mul_end {A₁ A₂ : Module.End R V} {B₁ B₂ : Module.End R W}
    {T : V →ₗ[R] W} (h₁ : IsIntertwining A₁ B₁ T) (h₂ : IsIntertwining A₂ B₂ T) :
    IsIntertwining (A₁ * A₂) (B₁ * B₂) T :=
  h₁.comp_end h₂

/-- Compatibility of `LinearMap.IsIntertwining.kerEndo` with operator powers. -/
theorem IsIntertwining.kerEndo_pow {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W}
    (hf : IsIntertwining A B T) (n : ℕ) :
    (hf.pow n).kerEndo = hf.kerEndo ^ n :=
  (Module.End.pow_restrict n (p := ker T) (f' := A)
    (fun _ hx ↦ hf.map_ker_le (Submodule.mem_map_of_mem hx))).symm

/-- Compatibility of `LinearMap.IsIntertwining.rangeEndo` with operator powers. -/
theorem IsIntertwining.rangeEndo_pow {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W}
    (hf : IsIntertwining A B T) (n : ℕ) :
    (hf.pow n).rangeEndo = hf.rangeEndo ^ n :=
  (Module.End.pow_restrict n (p := range T) (f' := B)
    (fun _ hy ↦ hf.map_range_le (Submodule.mem_map_of_mem hy))).symm

/-- Every `A`-invariant subsemimodule `R₀ ≤ V` is invariant under all powers `A ^ n`
(`n : ℕ`). -/
theorem mapsTo_pow_of_mapsTo {A : Module.End R V} {R₀ : Submodule R V}
    (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀) (n : ℕ) :
    ∀ x ∈ R₀, (A ^ n) x ∈ R₀ :=
  Submodule.le_comap_pow_of_le_comap R₀ hAR₀ n

end EndPairSemiring

section EndPairRing

variable {R V W : Type*} [Ring R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- If `T` intertwines `(A, B)`, then `T` intertwines `(-A, -B)`. -/
theorem IsIntertwining.neg_end {A : V →ₗ[R] V} {B : W →ₗ[R] W} {T : V →ₗ[R] W}
    (hf : IsIntertwining A B T) : IsIntertwining (-A) (-B) T := by
  rw [isIntertwining_def, neg_comp, comp_neg, hf]

/-- Over a ring `R`, an `R`-linear map `T : V →ₗ[R] W` intertwines `(-A, -B)` if and only if
it intertwines `(A, B)`. -/
@[simp, grind =]
theorem isIntertwining_neg_end_iff {A : V →ₗ[R] V} {B : W →ₗ[R] W} {T : V →ₗ[R] W} :
    IsIntertwining (-A) (-B) T ↔ IsIntertwining A B T :=
  ⟨fun h ↦ neg_neg A ▸ neg_neg B ▸ h.neg_end, fun h ↦ h.neg_end⟩

/-- If `T` intertwines `(A₁, B₁)` and `(A₂, B₂)`, then `T` intertwines
`(A₁ - A₂, B₁ - B₂)`. -/
theorem IsIntertwining.sub_end {A₁ A₂ : V →ₗ[R] V} {B₁ B₂ : W →ₗ[R] W}
    {T : V →ₗ[R] W} (h₁ : IsIntertwining A₁ B₁ T) (h₂ : IsIntertwining A₂ B₂ T) :
    IsIntertwining (A₁ - A₂) (B₁ - B₂) T := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add_end h₂.neg_end

/-- Compatibility of `LinearMap.IsIntertwining.cokerEndo` with operator powers. -/
theorem IsIntertwining.cokerEndo_pow {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W}
    (hf : IsIntertwining A B T) (n : ℕ) : (hf.pow n).cokerEndo = hf.cokerEndo ^ n := by
  rw [cokerEndo_def, cokerMapOfCompEq_def, cokerEndo_def, cokerMapOfCompEq_def]
  exact Submodule.mapQ_pow (range T) (Submodule.map_le_iff_le_comap.mp hf.map_range_le) n _

/-- If `R₀ ≤ V` is `A`-invariant and `T` intertwines `(A, B)`, then `hf.kerEndo` maps
`R₀.submoduleOf (ker T)` into itself. -/
theorem IsIntertwining.submoduleOf_ker_le_comap {A : Module.End R V} {B : Module.End R W}
    {T : V →ₗ[R] W} (hf : IsIntertwining A B T) {R₀ : Submodule R V}
    (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀) :
    R₀.submoduleOf (ker T) ≤ (R₀.submoduleOf (ker T)).comap hf.kerEndo :=
  fun x hx ↦ hAR₀ x.val hx

/-- Relative kernel endomorphism induced by `A` on `ker T ⧸ R₀.submoduleOf (ker T)` when `T`
intertwines `(A, B)` and `R₀ ≤ V` is `A`-invariant. -/
def IsIntertwining.relKerEndo {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W}
    (hf : IsIntertwining A B T) {R₀ : Submodule R V} (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀) :
    Module.End R (ker T ⧸ R₀.submoduleOf (ker T)) :=
  (R₀.submoduleOf (ker T)).mapQ (R₀.submoduleOf (ker T)) hf.kerEndo
    (hf.submoduleOf_ker_le_comap hAR₀)

/-- Explicit `Submodule.mapQ` formula for `LinearMap.IsIntertwining.relKerEndo`. -/
theorem IsIntertwining.relKerEndo_def {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W}
    (hf : IsIntertwining A B T) {R₀ : Submodule R V} (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀) :
    hf.relKerEndo hAR₀ =
      (R₀.submoduleOf (ker T)).mapQ (R₀.submoduleOf (ker T)) hf.kerEndo
        (hf.submoduleOf_ker_le_comap hAR₀) := rfl

/-- On a quotient coset `Submodule.Quotient.mk x` (`x : ker T`), `hf.relKerEndo hAR₀` acts by
applying `hf.kerEndo` to the representative `x`. -/
@[simp, grind =]
theorem IsIntertwining.relKerEndo_mk {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W}
    (hf : IsIntertwining A B T) {R₀ : Submodule R V} (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀)
    (x : ker T) :
    hf.relKerEndo hAR₀ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (hf.kerEndo x) := rfl

/-- The quotient projection `(R₀.submoduleOf (ker T)).mkQ` intertwines `hf.kerEndo` with
`hf.relKerEndo hAR₀`. -/
@[simp]
theorem IsIntertwining.relKerEndo_comp_mkQ {A : Module.End R V} {B : Module.End R W}
    {T : V →ₗ[R] W} (hf : IsIntertwining A B T) {R₀ : Submodule R V}
    (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀) :
    hf.relKerEndo hAR₀ ∘ₗ (R₀.submoduleOf (ker T)).mkQ =
      (R₀.submoduleOf (ker T)).mkQ ∘ₗ hf.kerEndo := rfl

/-- Compatibility of `LinearMap.IsIntertwining.relKerEndo` with operator powers. -/
theorem IsIntertwining.relKerEndo_pow {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W}
    (hf : IsIntertwining A B T) {R₀ : Submodule R V} (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀)
    (n : ℕ) (hAn : ∀ x ∈ R₀, (A ^ n) x ∈ R₀ := mapsTo_pow_of_mapsTo hAR₀ n) :
    (hf.pow n).relKerEndo hAn = hf.relKerEndo hAR₀ ^ n := by
  rw [relKerEndo_def, relKerEndo_def,
    ← Submodule.mapQ_pow _ (hf.submoduleOf_ker_le_comap hAR₀) n]
  simp only [hf.kerEndo_pow n]

end EndPairRing

section EndPairCommSemiring

variable {R V W : Type*} [CommSemiring R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Over a commutative semiring `R`, if `T` intertwines `(A, B)`, then `T` intertwines
`(c • A, c • B)` for every `c : R`. -/
theorem IsIntertwining.smul_end {A : V →ₗ[R] V} {B : W →ₗ[R] W} {T : V →ₗ[R] W}
    (hf : IsIntertwining A B T) (c : R) : IsIntertwining (c • A) (c • B) T := by
  ext v; simp [hf.apply v]

end EndPairCommSemiring

section IntWitnesses

private def intWitnessDomEndo : Module.End ℤ (ℤ × ℤ) :=
  prod ((2 : ℤ) • fst ℤ ℤ ℤ + snd ℤ ℤ ℤ)
    (fst ℤ ℤ ℤ + (2 : ℤ) • snd ℤ ℤ ℤ)

private def intWitnessCodEndo : Module.End ℤ (ℤ × ℤ) :=
  prod ((3 : ℤ) • fst ℤ ℤ ℤ + snd ℤ ℤ ℤ) ((2 : ℤ) • snd ℤ ℤ ℤ)

private def intWitnessMap : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  inl ℤ ℤ ℤ ∘ₗ (fst ℤ ℤ ℤ + snd ℤ ℤ ℤ)

private theorem intWitnessDomEndo_ne_smul_one (c : ℤ) :
    intWitnessDomEndo ≠ c • (1 : Module.End ℤ (ℤ × ℤ)) := fun h ↦ by
  have h1 := congrArg Prod.snd (DFunLike.congr_fun h (1, 0))
  simp [intWitnessDomEndo] at h1

private theorem intWitnessMap_ne_zero : intWitnessMap ≠ 0 := fun h ↦ by
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
  simp [intWitnessMap] at h1

/-- On `ℤ × ℤ`, there exist a nonzero `ℤ`-linear map `T` and endomorphisms `A, B` such that
`A` is not a scalar multiple of `1` and `T` intertwines `(A, B)`. -/
theorem exists_isIntertwining_ne_smul_one_int :
    ∃ (A B : Module.End ℤ (ℤ × ℤ)) (T : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)),
      T ≠ 0 ∧ (∀ c : ℤ, A ≠ c • 1) ∧ IsIntertwining A B T := by
  refine ⟨intWitnessDomEndo, intWitnessCodEndo, intWitnessMap, intWitnessMap_ne_zero,
    intWitnessDomEndo_ne_smul_one, LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
  ext <;> simp [intWitnessDomEndo, intWitnessCodEndo, intWitnessMap]
  ring

/-- On `ℤ × ℤ`, there exist a nonzero `ℤ`-linear map `T` and endomorphisms `A, B` such that
`A` is not a scalar multiple of `1` and `T` does not intertwine `(A, B)`. -/
theorem exists_not_isIntertwining_ne_smul_one_int :
    ∃ (A B : Module.End ℤ (ℤ × ℤ)) (T : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)),
      T ≠ 0 ∧ (∀ c : ℤ, A ≠ c • 1) ∧ ¬ IsIntertwining A B T := by
  refine ⟨intWitnessDomEndo, .id, intWitnessMap, intWitnessMap_ne_zero,
    intWitnessDomEndo_ne_smul_one, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst (h.apply (1, 0))
  simp [intWitnessDomEndo, intWitnessMap] at h1

end IntWitnesses

/-! ### Inner-product orthogonal-complement and Hilbert-adjoint-kernel conjugacies -/

section InnerProductIsometry

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Every `𝕜`-linear isometric equivalence `U : V ≃ₗᵢ[𝕜] V` maps `Sᗮ` into `Sᗮ`
whenever `U.symm` maps `S` into `S`. -/
theorem mapsTo_orthogonal_of_linearIsometryEquiv (U : V ≃ₗᵢ[𝕜] V) (S : Submodule 𝕜 V)
    (hS : ∀ x ∈ S, U.symm x ∈ S) :
    ∀ y ∈ Sᗮ, U.toLinearEquiv.toLinearMap y ∈ Sᗮ := fun y hy s hs ↦
  (U.symm.inner_map_eq_flip s y).symm.trans (hy (U.symm s) (hS s hs))

end InnerProductIsometry

section InnerProductCoker

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- Restriction of `B : Module.End 𝕜 W` to `(range T)ᗮ` when `B` maps `(range T)ᗮ` into
itself. -/
def rangeOrthogonalEndo (T : V →ₗ[𝕜] W) (B : Module.End 𝕜 W)
    (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ) : Module.End 𝕜 (range T)ᗮ :=
  B.restrict hBperp

/-- Explicit `LinearMap.restrict` formula for `LinearMap.rangeOrthogonalEndo`. -/
theorem rangeOrthogonalEndo_def (T : V →ₗ[𝕜] W) (B : Module.End 𝕜 W)
    (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ) :
    T.rangeOrthogonalEndo B hBperp = B.restrict hBperp := rfl

/-- Coercing `T.rangeOrthogonalEndo B hBperp y` to `W` evaluates `B` at `y`. -/
@[simp, grind =]
theorem coe_rangeOrthogonalEndo_apply (T : V →ₗ[𝕜] W) (B : Module.End 𝕜 W)
    (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ) (y : (range T)ᗮ) :
    (T.rangeOrthogonalEndo B hBperp y : W) = B y := rfl

/-- On a finite-dimensional inner product space `W`, conjugating `hf.cokerEndo` on `W ⧸ range T`
by the orthogonal-complement isomorphism yields `T.rangeOrthogonalEndo B hBperp`. -/
theorem IsIntertwining.conj_cokerEndo_eq_rangeOrthogonalEndo [FiniteDimensional 𝕜 W]
    {A : Module.End 𝕜 V} {B : Module.End 𝕜 W} {T : V →ₗ[𝕜] W}
    (hf : IsIntertwining A B T) (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ) :
    ((range T).quotientEquivOfIsCompl (range T)ᗮ
      (range T).isCompl_orthogonal).conj hf.cokerEndo =
      T.rangeOrthogonalEndo B hBperp := by
  ext y
  have hsymm :
      ((range T).quotientEquivOfIsCompl (range T)ᗮ (range T).isCompl_orthogonal).symm y =
        Submodule.Quotient.mk (y : W) := rfl
  have heq := congrArg Subtype.val
    (Submodule.quotientEquivOfIsCompl_apply_mk_right (range T).isCompl_orthogonal
      ⟨B y, hBperp y.val y.property⟩)
  simpa [LinearEquiv.conj_apply, hsymm] using heq

end InnerProductCoker

section InnerProductAdjoint

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-- Restriction of `B : Module.End 𝕜 W` to `ker (adjoint T)` when `B` preserves `(range T)ᗮ` on
finite-dimensional inner product spaces. -/
noncomputable def kerAdjointEndo (T : V →ₗ[𝕜] W) (B : Module.End 𝕜 W)
    (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ) : Module.End 𝕜 (ker (adjoint T)) :=
  B.restrict (T.orthogonal_range ▸ hBperp)

/-- Explicit `LinearMap.restrict` formula for `LinearMap.kerAdjointEndo`. -/
theorem kerAdjointEndo_def (T : V →ₗ[𝕜] W) (B : Module.End 𝕜 W)
    (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ) :
    T.kerAdjointEndo B hBperp = B.restrict (T.orthogonal_range ▸ hBperp) := rfl

/-- Coercing `T.kerAdjointEndo B hBperp y` to `W` evaluates `B` at `y`. -/
@[simp, grind =]
theorem coe_kerAdjointEndo_apply (T : V →ₗ[𝕜] W) (B : Module.End 𝕜 W)
    (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ) (y : ker (adjoint T)) :
    (T.kerAdjointEndo B hBperp y : W) = B y := rfl

/-- Canonical `𝕜`-linear isomorphism `(W ⧸ range T) ≃ₗ[𝕜] ker (adjoint T)` induced by
orthogonal decomposition and `(range T)ᗮ = ker (adjoint T)`. -/
noncomputable def cokerEquivKerAdjoint (T : V →ₗ[𝕜] W) :
    (W ⧸ range T) ≃ₗ[𝕜] ker (adjoint T) :=
  ((range T).quotientEquivOfIsCompl (range T)ᗮ (range T).isCompl_orthogonal).trans
    (LinearEquiv.ofEq _ _ T.orthogonal_range)

/-- Explicit decomposition of `LinearMap.cokerEquivKerAdjoint`. -/
theorem cokerEquivKerAdjoint_def (T : V →ₗ[𝕜] W) :
    cokerEquivKerAdjoint T =
      ((range T).quotientEquivOfIsCompl (range T)ᗮ (range T).isCompl_orthogonal).trans
        (LinearEquiv.ofEq _ _ T.orthogonal_range) := rfl

/-- Coercing `LinearMap.cokerEquivKerAdjoint T q` to `W` agrees with the orthogonal-complement
isomorphism `((range T).quotientEquivOfIsCompl (range T)ᗮ (range T).isCompl_orthogonal) q`. -/
@[simp, grind =]
theorem coe_cokerEquivKerAdjoint_apply (T : V →ₗ[𝕜] W) (q : W ⧸ range T) :
    (cokerEquivKerAdjoint T q : W) =
      (((range T).quotientEquivOfIsCompl (range T)ᗮ (range T).isCompl_orthogonal) q : W) := rfl

/-- The inverse of `LinearMap.cokerEquivKerAdjoint T` sends `y : ker (adjoint T)` to its coset
`Submodule.Quotient.mk (y : W)` in `W ⧸ range T`. -/
@[simp, grind =]
theorem cokerEquivKerAdjoint_symm_apply (T : V →ₗ[𝕜] W) (y : ker (adjoint T)) :
    (cokerEquivKerAdjoint T).symm y = Submodule.Quotient.mk (y : W) := rfl

/-- Conjugating `hf.cokerEndo` on `W ⧸ range T` by `LinearMap.cokerEquivKerAdjoint` yields
`T.kerAdjointEndo B hBperp` on `ker (adjoint T)`. -/
theorem IsIntertwining.conj_cokerEndo_eq_kerAdjointEndo
    {A : Module.End 𝕜 V} {B : Module.End 𝕜 W} {T : V →ₗ[𝕜] W}
    (hf : IsIntertwining A B T) (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ) :
    (cokerEquivKerAdjoint T).conj hf.cokerEndo = T.kerAdjointEndo B hBperp := by
  ext y
  have hperp := congrArg (fun f ↦ (f ⟨y.val, T.orthogonal_range.symm ▸ y.property⟩ : W))
    (hf.conj_cokerEndo_eq_rangeOrthogonalEndo hBperp)
  simpa [LinearEquiv.conj_apply] using hperp

end InnerProductAdjoint

section InnerProductRelKer

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- If `T` intertwines `(A, B)` and `A` maps `R₀ᗮ` into itself, then `A` maps
`ker T ⊓ R₀ᗮ` into itself. -/
theorem IsIntertwining.mapsTo_ker_inf_orthogonal {A : Module.End 𝕜 V} {B : Module.End 𝕜 W}
    {T : V →ₗ[𝕜] W} (hf : IsIntertwining A B T) {R₀ : Submodule 𝕜 V}
    (hAperp : ∀ x ∈ R₀ᗮ, A x ∈ R₀ᗮ) :
    ∀ x ∈ ker T ⊓ R₀ᗮ, A x ∈ ker T ⊓ R₀ᗮ :=
  fun x hx ↦ Submodule.mem_inf.mpr
    ⟨hf.map_ker_le (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hx).1),
      hAperp x (Submodule.mem_inf.mp hx).2⟩

/-- Restriction of `A : Module.End 𝕜 V` to `ker T ⊓ R₀ᗮ` when `T` intertwines `(A, B)` and
`A` maps `R₀ᗮ` into itself. -/
def IsIntertwining.relKerOrthogonalEndo {A : Module.End 𝕜 V} {B : Module.End 𝕜 W}
    {T : V →ₗ[𝕜] W} (hf : IsIntertwining A B T) {R₀ : Submodule 𝕜 V}
    (hAperp : ∀ x ∈ R₀ᗮ, A x ∈ R₀ᗮ) : Module.End 𝕜 ↥(ker T ⊓ R₀ᗮ) :=
  A.restrict (hf.mapsTo_ker_inf_orthogonal hAperp)

/-- Explicit `LinearMap.restrict` formula for `LinearMap.IsIntertwining.relKerOrthogonalEndo`. -/
theorem IsIntertwining.relKerOrthogonalEndo_def {A : Module.End 𝕜 V} {B : Module.End 𝕜 W}
    {T : V →ₗ[𝕜] W} (hf : IsIntertwining A B T) {R₀ : Submodule 𝕜 V}
    (hAperp : ∀ x ∈ R₀ᗮ, A x ∈ R₀ᗮ) :
    hf.relKerOrthogonalEndo hAperp = A.restrict (hf.mapsTo_ker_inf_orthogonal hAperp) := rfl

/-- Coercing `hf.relKerOrthogonalEndo hAperp x` to `V` evaluates `A` at `x`. -/
@[simp, grind =]
theorem IsIntertwining.coe_relKerOrthogonalEndo_apply {A : Module.End 𝕜 V}
    {B : Module.End 𝕜 W} {T : V →ₗ[𝕜] W} (hf : IsIntertwining A B T)
    {R₀ : Submodule 𝕜 V} (hAperp : ∀ x ∈ R₀ᗮ, A x ∈ R₀ᗮ) (x : ↥(ker T ⊓ R₀ᗮ)) :
    (hf.relKerOrthogonalEndo hAperp x : V) = A x := rfl

/-- In a finite-dimensional inner product space `V`, if `R₀ ≤ ker T`, then
`R₀.submoduleOf (ker T)` and `R₀ᗮ.submoduleOf (ker T)` are complementary subspaces of
`ker T`. -/
theorem isCompl_submoduleOf_ker_orthogonal [FiniteDimensional 𝕜 V]
    {T : V →ₗ[𝕜] W} {R₀ : Submodule 𝕜 V} (hR₀ : R₀ ≤ ker T) :
    IsCompl (R₀.submoduleOf (ker T)) (R₀ᗮ.submoduleOf (ker T)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.submoduleOf, Submodule.submoduleOf, ← Submodule.comap_inf,
      R₀.isCompl_orthogonal.inf_eq_bot, Submodule.comap_bot, Submodule.ker_subtype]
  · apply Submodule.map_injective_of_injective (ker T).subtype_injective
    simp only [Submodule.submoduleOf, Submodule.map_sup, Submodule.map_comap_eq,
      Submodule.map_top, Submodule.range_subtype, inf_eq_right.mpr hR₀]
    rw [inf_comm (ker T) R₀ᗮ, ← sup_inf_assoc_of_le _ hR₀,
      R₀.isCompl_orthogonal.sup_eq_top, top_inf_eq]

/-- Canonical `𝕜`-linear isomorphism
`(ker T ⧸ R₀.submoduleOf (ker T)) ≃ₗ[𝕜] ↥(ker T ⊓ R₀ᗮ)` when `R₀ ≤ ker T` inside a
finite-dimensional inner product space `V`. -/
noncomputable def relKerEquivInfOrthogonal [FiniteDimensional 𝕜 V]
    {T : V →ₗ[𝕜] W} {R₀ : Submodule 𝕜 V} (hR₀ : R₀ ≤ ker T) :
    (ker T ⧸ R₀.submoduleOf (ker T)) ≃ₗ[𝕜] ↥(ker T ⊓ R₀ᗮ) :=
  ((R₀.submoduleOf (ker T)).quotientEquivOfIsCompl (R₀ᗮ.submoduleOf (ker T))
    (isCompl_submoduleOf_ker_orthogonal hR₀)).trans
    { toFun := fun x ↦ ⟨x.val.val, Submodule.mem_inf.mpr ⟨x.val.property, x.property⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦
        ⟨⟨y.val, ((Submodule.mem_inf (p := ker T) (q := R₀ᗮ)).mp y.property).1⟩,
          ((Submodule.mem_inf (p := ker T) (q := R₀ᗮ)).mp y.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Explicit decomposition of `LinearMap.relKerEquivInfOrthogonal`. -/
theorem relKerEquivInfOrthogonal_def [FiniteDimensional 𝕜 V]
    {T : V →ₗ[𝕜] W} {R₀ : Submodule 𝕜 V} (hR₀ : R₀ ≤ ker T) :
    relKerEquivInfOrthogonal hR₀ =
      ((R₀.submoduleOf (ker T)).quotientEquivOfIsCompl (R₀ᗮ.submoduleOf (ker T))
        (isCompl_submoduleOf_ker_orthogonal hR₀)).trans
        { toFun := fun x ↦ ⟨x.val.val, Submodule.mem_inf.mpr ⟨x.val.property, x.property⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun y ↦
            ⟨⟨y.val, ((Submodule.mem_inf (p := ker T) (q := R₀ᗮ)).mp y.property).1⟩,
              ((Submodule.mem_inf (p := ker T) (q := R₀ᗮ)).mp y.property).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } := rfl

/-- Coercing `LinearMap.relKerEquivInfOrthogonal hR₀ q` to `V` agrees with the
orthogonal-complement isomorphism inside `ker T`. -/
@[simp, grind =]
theorem coe_relKerEquivInfOrthogonal_apply [FiniteDimensional 𝕜 V]
    {T : V →ₗ[𝕜] W} {R₀ : Submodule 𝕜 V} (hR₀ : R₀ ≤ ker T)
    (q : ker T ⧸ R₀.submoduleOf (ker T)) :
    (relKerEquivInfOrthogonal hR₀ q : V) =
      ((((R₀.submoduleOf (ker T)).quotientEquivOfIsCompl (R₀ᗮ.submoduleOf (ker T))
        (isCompl_submoduleOf_ker_orthogonal hR₀)) q).val : V) := rfl

/-- The inverse of `LinearMap.relKerEquivInfOrthogonal hR₀` sends `y : ↥(ker T ⊓ R₀ᗮ)` to its
coset in `ker T ⧸ R₀.submoduleOf (ker T)`. -/
@[simp, grind =]
theorem relKerEquivInfOrthogonal_symm_apply [FiniteDimensional 𝕜 V]
    {T : V →ₗ[𝕜] W} {R₀ : Submodule 𝕜 V} (hR₀ : R₀ ≤ ker T)
    (y : ↥(ker T ⊓ R₀ᗮ)) :
    (relKerEquivInfOrthogonal hR₀).symm y =
      Submodule.Quotient.mk
        ⟨y.val, ((Submodule.mem_inf (p := ker T) (q := R₀ᗮ)).mp y.property).1⟩ := rfl

/-- Conjugating `hf.relKerEndo hAR₀` by `LinearMap.relKerEquivInfOrthogonal hR₀` yields
`hf.relKerOrthogonalEndo hAperp` on `ker T ⊓ R₀ᗮ`. -/
theorem IsIntertwining.conj_relKerEndo_eq_relKerOrthogonalEndo [FiniteDimensional 𝕜 V]
    {A : Module.End 𝕜 V} {B : Module.End 𝕜 W} {T : V →ₗ[𝕜] W}
    (hf : IsIntertwining A B T) {R₀ : Submodule 𝕜 V} (hR₀ : R₀ ≤ ker T)
    (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀) (hAperp : ∀ x ∈ R₀ᗮ, A x ∈ R₀ᗮ) :
    (relKerEquivInfOrthogonal hR₀).conj (hf.relKerEndo hAR₀) =
      hf.relKerOrthogonalEndo hAperp := by
  ext y
  have hy := (Submodule.mem_inf (p := ker T) (q := R₀ᗮ)).mp y.property
  have he₁ :=
    Submodule.quotientEquivOfIsCompl_apply_mk_right (isCompl_submoduleOf_ker_orthogonal hR₀)
      ⟨hf.kerEndo ⟨y.val, hy.1⟩, hAperp y.val hy.2⟩
  simpa [LinearEquiv.conj_apply] using congrArg (fun z ↦ (z.val : V)) he₁

end InnerProductRelKer

end LinearMap

/-! ### Projective and free short-exact trace additivity and Fowler–Guest identities -/

section ExactModuleTransfer

variable {R M N Q : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]

/-- In a short exact sequence `0 → N → M → Q → 0` over a ring `R`, if `N` and `Q` are
projective `R`-modules, then `M` is a projective `R`-module. -/
theorem Module.Projective.of_exact [Module.Projective R N] [Module.Projective R Q]
    {i : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π) :
    Module.Projective R M := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  obtain ⟨E, -, -⟩ := hex.splitSurjectiveEquiv hi ⟨s, hs⟩
  exact .of_equiv E.symm

/-- If `U ≤ M` and `M ⧸ U` are projective `R`-modules over a ring `R`, then `M` is
projective. -/
theorem Module.Projective.of_submodule_quotient (U : Submodule R M)
    [Module.Projective R U] [Module.Projective R (M ⧸ U)] : Module.Projective R M :=
  .of_exact U.injective_subtype U.mkQ_surjective (LinearMap.exact_subtype_mkQ U)

/-- In a short exact sequence `0 → N → M → Q → 0` over a ring `R`, if `N` and `Q` are free
`R`-modules, then `M` is a free `R`-module. -/
theorem Module.Free.of_exact [Module.Free R N] [Module.Free R Q]
    {i : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π) :
    Module.Free R M := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  obtain ⟨E, -, -⟩ := hex.splitSurjectiveEquiv hi ⟨s, hs⟩
  exact .of_equiv E.symm

/-- If `U ≤ M` and `M ⧸ U` are free `R`-modules over a ring `R`, then `M` is free. -/
theorem Module.Free.of_submodule_quotient (U : Submodule R M)
    [Module.Free R U] [Module.Free R (M ⧸ U)] : Module.Free R M :=
  .of_exact U.injective_subtype U.mkQ_surjective (LinearMap.exact_subtype_mkQ U)

end ExactModuleTransfer

namespace LinearMap

section ProjectiveBlockTrace

variable {R A C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [Module.Finite R A] [Module.Projective R A]
  [AddCommMonoid C] [Module R C] [Module.Finite R C] [Module.Projective R C]

/-- Over a commutative semiring, the projective trace of a block upper-triangular endomorphism on
`A × C` equals the sum of the projective traces of its diagonal blocks `fA` and `fC`. -/
theorem projectiveTrace_prodMap_add_inl_comp_snd
    (fA : A →ₗ[R] A) (fC : C →ₗ[R] C) (u : C →ₗ[R] A) :
    projectiveTrace R (A × C) (prodMap fA fC + inl R A C ∘ₗ u ∘ₗ snd R A C) =
      projectiveTrace R A fA + projectiveTrace R C fC := by
  rw [map_add, projectiveTrace_prodMap, projectiveTrace_cyclic]; simp [comp_assoc]

end ProjectiveBlockTrace

section ExactTraceAdditivity

variable {R : Type*} [CommRing R]

/-- **Projective trace additivity along a short exact sequence.** If
`0 → N --i--> M --π--> Q → 0` is exact with `N` and `Q` finitely generated projective
`R`-modules and endomorphisms `fN`, `f`, `fQ` intertwined by `i` and `π`, then `M` is finitely
generated projective and
`projectiveTrace R M f = projectiveTrace R N fN + projectiveTrace R Q fQ`. -/
theorem projectiveTrace_eq_add_of_exact {M N Q : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    [Module.Finite R N] [Module.Projective R N] [Module.Finite R Q] [Module.Projective R Q]
    {i : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    {f : M →ₗ[R] M} {fN : N →ₗ[R] N} {fQ : Q →ₗ[R] Q}
    (hN : f ∘ₗ i = i ∘ₗ fN) (hQ : π ∘ₗ f = fQ ∘ₗ π)
    (hM_fin : Module.Finite R M := .of_exact hex hπ)
    (hM_proj : Module.Projective R M := .of_exact hi hπ hex) :
    projectiveTrace R M f = projectiveTrace R N fN + projectiveTrace R Q fQ := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr hπ)
  obtain ⟨E, hiE, hπE⟩ := hex.splitSurjectiveEquiv hi ⟨s, hs⟩
  have hi_apply (n : N) : E.symm (n, 0) = i n := by simpa using congr($hiE n).symm
  set F : (N × Q) →ₗ[R] N × Q := E.conj f with hF
  have hFapply (x : N × Q) : F x = E (f (E.symm x)) := by simp [hF, LinearEquiv.conj_apply]
  have hsnd (m : M) : (E m).2 = π m := by simpa using congr($hπE m).symm
  have hinl : F ∘ₗ inl R N Q = inl R N Q ∘ₗ fN := by
    refine ext fun n ↦ E.symm.injective ?_
    simp only [comp_apply, inl_apply, hFapply, E.symm_apply_apply, hi_apply]
    exact congr($hN n)
  have hsnd' : snd R N Q ∘ₗ F = fQ ∘ₗ snd R N Q := by
    refine ext fun x ↦ ?_
    have h₃ : π (f (E.symm x)) = fQ (π (E.symm x)) := congr($hQ (E.symm x))
    simp only [comp_apply, snd_apply, hFapply, hsnd, h₃]
    rw [← hsnd (E.symm x), E.apply_symm_apply]
  rw [← projectiveTrace_conj f E, ← hF,
    eq_prodMap_add_inl_comp_snd (fA := fN) (fC := fQ) F hinl hsnd',
    projectiveTrace_prodMap_add_inl_comp_snd]

/-- **Projective quotient-restriction trace additivity.** If `U ≤ M` is an `f`-invariant submodule
with `U` and `M ⧸ U` finitely generated projective, then `M` is finitely generated projective and
`projectiveTrace R (M ⧸ U) (U.mapQ U f hU) + projectiveTrace R U (f.restrict hU) =
projectiveTrace R M f`. -/
theorem projectiveTrace_quotient_add_restrict {M : Type*} [AddCommGroup M] [Module R M]
    (U : Submodule R M) (f : Module.End R M) (hU : ∀ x ∈ U, f x ∈ U)
    [Module.Finite R U] [Module.Projective R U]
    [Module.Finite R (M ⧸ U)] [Module.Projective R (M ⧸ U)]
    (hM_fin : Module.Finite R M := .of_submodule_quotient U)
    (hM_proj : Module.Projective R M := .of_submodule_quotient U) :
    projectiveTrace R (M ⧸ U) (U.mapQ U f hU) + projectiveTrace R U (f.restrict hU) =
      projectiveTrace R M f := by
  rw [add_comm]
  exact (projectiveTrace_eq_add_of_exact U.injective_subtype U.mkQ_surjective (exact_subtype_mkQ U)
    (f := f) (fN := f.restrict hU) (fQ := U.mapQ U f hU) (by ext; rfl) (by ext; rfl)).symm

/-- **Free quotient-restriction trace additivity** without assuming `M` finite or free a priori. -/
theorem trace_quotient_add_restrict {M : Type*} [AddCommGroup M] [Module R M]
    (U : Submodule R M) (f : Module.End R M) (hU : ∀ x ∈ U, f x ∈ U)
    [Module.Free R U] [Module.Finite R U]
    [Module.Free R (M ⧸ U)] [Module.Finite R (M ⧸ U)] :
    trace R (M ⧸ U) (U.mapQ U f hU) + trace R U (f.restrict hU) = trace R M f := by
  have : Module.Finite R M := .of_submodule_quotient U
  have : Module.Free R M := .of_submodule_quotient U
  simp only [← projectiveTrace_eq_trace]
  exact projectiveTrace_quotient_add_restrict U f hU

end ExactTraceAdditivity

section FowlerGuestCommRing

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Conjugating the quotient endomorphism induced by `A` on `V ⧸ ker T` along the first
isomorphism `T.quotKerEquivRange` yields `hf.rangeEndo` on `range T`. -/
theorem IsIntertwining.conj_quotKerEquivRange_eq_rangeEndo
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T) :
    T.quotKerEquivRange.conj
      ((ker T).mapQ (ker T) A (Submodule.map_le_iff_le_comap.mp hf.map_ker_le)) =
      hf.rangeEndo := by
  ext ⟨_, v, rfl⟩
  have hsymm : T.quotKerEquivRange.symm ⟨T v, v, rfl⟩ = Submodule.Quotient.mk v :=
    T.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  simp [LinearEquiv.conj_apply, hsymm, hf.apply v]

/-- Equivariant domain rank-nullity trace identity: when `ker T` and `range T` are finite free,
`trace R (ker T) hf.kerEndo + trace R (range T) hf.rangeEndo = trace R V A`. -/
theorem IsIntertwining.trace_kerEndo_add_rangeEndo
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    [Module.Free R (ker T)] [Module.Finite R (ker T)]
    [Module.Free R (range T)] [Module.Finite R (range T)] :
    trace R (ker T) hf.kerEndo + trace R (range T) hf.rangeEndo = trace R V A := by
  have : Module.Free R (V ⧸ ker T) := .of_equiv T.quotKerEquivRange.symm
  have : Module.Finite R (V ⧸ ker T) := .equiv T.quotKerEquivRange.symm
  have hker_res :
      A.restrict (fun x hx ↦ hf.map_ker_le (Submodule.mem_map_of_mem hx)) = hf.kerEndo := by
    ext; rfl
  have htr : trace R (range T) hf.rangeEndo =
      trace R (V ⧸ ker T)
        ((ker T).mapQ (ker T) A (Submodule.map_le_iff_le_comap.mp hf.map_ker_le)) := by
    rw [← hf.conj_quotKerEquivRange_eq_rangeEndo, trace_conj']
  rw [htr, ← hker_res, add_comm]
  exact trace_quotient_add_restrict (ker T) A
    (fun x hx ↦ hf.map_ker_le (Submodule.mem_map_of_mem hx))

/-- Equivariant codomain quotient-range trace identity: when `range T` and `W ⧸ range T` are
finite free,
`trace R (W ⧸ range T) hf.cokerEndo + trace R (range T) hf.rangeEndo = trace R W B`. -/
theorem IsIntertwining.trace_cokerEndo_add_rangeEndo
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    [Module.Free R (range T)] [Module.Finite R (range T)]
    [Module.Free R (W ⧸ range T)] [Module.Finite R (W ⧸ range T)] :
    trace R (W ⧸ range T) hf.cokerEndo + trace R (range T) hf.rangeEndo = trace R W B := by
  have hrng_res :
      B.restrict (fun y hy ↦ hf.map_range_le (Submodule.mem_map_of_mem hy)) = hf.rangeEndo := by
    ext; rfl
  have hcoker_eq :
      (range T).mapQ (range T) B (Submodule.map_le_iff_le_comap.mp hf.map_range_le) =
        hf.cokerEndo := by ext; rfl
  rw [← hcoker_eq, ← hrng_res]
  exact trace_quotient_add_restrict (range T) B
    (fun y hy ↦ hf.map_range_le (Submodule.mem_map_of_mem hy))

/-- Kernel–cokernel intertwining trace identity:
`trace R (ker T) hf.kerEndo - trace R (W ⧸ range T) hf.cokerEndo = trace R V A - trace R W B`. -/
theorem IsIntertwining.trace_kerEndo_sub_cokerEndo
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    [Module.Free R (ker T)] [Module.Finite R (ker T)]
    [Module.Free R (range T)] [Module.Finite R (range T)]
    [Module.Free R (W ⧸ range T)] [Module.Finite R (W ⧸ range T)] :
    trace R (ker T) hf.kerEndo - trace R (W ⧸ range T) hf.cokerEndo =
      trace R V A - trace R W B := by
  linear_combination hf.trace_kerEndo_add_rangeEndo - hf.trace_cokerEndo_add_rangeEndo

/-- Over a commutative ring, when `R₀ ≤ ker T` is `A`-invariant, conjugating the restriction of
`hf.kerEndo` to `R₀.submoduleOf (ker T)` by `Submodule.submoduleOfEquivOfLe hR₀` yields
`A.restrict hAR₀`. -/
theorem IsIntertwining.conj_submoduleOfEquivOfLe
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    {R₀ : Submodule R V} (hR₀ : R₀ ≤ ker T) (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀) :
    (Submodule.submoduleOfEquivOfLe hR₀).conj
      (hf.kerEndo.restrict (hf.submoduleOf_ker_le_comap hAR₀)) = A.restrict hAR₀ := by
  ext; rfl

/-- Relative kernel trace decomposition modulo an `A`-invariant submodule `R₀ ≤ ker T`. -/
theorem IsIntertwining.trace_relKerEndo_add_restrict
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    {R₀ : Submodule R V} (hR₀ : R₀ ≤ ker T) (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀)
    [Module.Free R R₀] [Module.Finite R R₀]
    [Module.Free R (ker T ⧸ R₀.submoduleOf (ker T))]
    [Module.Finite R (ker T ⧸ R₀.submoduleOf (ker T))] :
    trace R (ker T ⧸ R₀.submoduleOf (ker T)) (hf.relKerEndo hAR₀) +
      trace R R₀ (A.restrict hAR₀) = trace R (ker T) hf.kerEndo := by
  have : Module.Free R (R₀.submoduleOf (ker T)) :=
    .of_equiv (Submodule.submoduleOfEquivOfLe hR₀).symm
  have : Module.Finite R (R₀.submoduleOf (ker T)) :=
    .equiv (Submodule.submoduleOfEquivOfLe hR₀).symm
  have htr : trace R R₀ (A.restrict hAR₀) =
      trace R (R₀.submoduleOf (ker T))
        (hf.kerEndo.restrict (hf.submoduleOf_ker_le_comap hAR₀)) := by
    rw [← hf.conj_submoduleOfEquivOfLe hR₀ hAR₀, trace_conj']
  rw [htr]
  exact trace_quotient_add_restrict (R₀.submoduleOf (ker T)) hf.kerEndo
    (hf.submoduleOf_ker_le_comap hAR₀)

/-- Fowler–Guest relative kernel–cokernel intertwining trace identity modulo an `A`-invariant
submodule `R₀ ≤ ker T`. -/
theorem IsIntertwining.trace_relKerEndo_sub_cokerEndo
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    {R₀ : Submodule R V} (hR₀ : R₀ ≤ ker T) (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀)
    [Module.Free R R₀] [Module.Finite R R₀]
    [Module.Free R (ker T)] [Module.Finite R (ker T)]
    [Module.Free R (ker T ⧸ R₀.submoduleOf (ker T))]
    [Module.Finite R (ker T ⧸ R₀.submoduleOf (ker T))]
    [Module.Free R (range T)] [Module.Finite R (range T)]
    [Module.Free R (W ⧸ range T)] [Module.Finite R (W ⧸ range T)] :
    trace R (ker T ⧸ R₀.submoduleOf (ker T)) (hf.relKerEndo hAR₀) -
      trace R (W ⧸ range T) hf.cokerEndo =
      trace R V A - trace R W B - trace R R₀ (A.restrict hAR₀) := by
  linear_combination hf.trace_kerEndo_sub_cokerEndo + hf.trace_relKerEndo_add_restrict hR₀ hAR₀

end FowlerGuestCommRing

section FowlerGuestInnerProduct

/-- Inner-product / Hilbert-adjoint-kernel form of the Fowler–Guest intertwining trace identity on
finite-dimensional inner product spaces over `𝕜` (`RCLike 𝕜`). -/
theorem IsIntertwining.trace_relKerOrthogonalEndo_sub_kerAdjointEndo
    {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {A : Module.End 𝕜 V} {B : Module.End 𝕜 W} {T : V →ₗ[𝕜] W}
    (hf : IsIntertwining A B T) {R₀ : Submodule 𝕜 V} (hR₀ : R₀ ≤ ker T)
    (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀) (hAperp : ∀ x ∈ R₀ᗮ, A x ∈ R₀ᗮ)
    (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ) :
    trace 𝕜 ↥(ker T ⊓ R₀ᗮ) (hf.relKerOrthogonalEndo hAperp) -
      trace 𝕜 (ker (adjoint T)) (T.kerAdjointEndo B hBperp) =
      trace 𝕜 V A - trace 𝕜 W B - trace 𝕜 R₀ (A.restrict hAR₀) := by
  rw [← hf.conj_relKerEndo_eq_relKerOrthogonalEndo hR₀ hAR₀ hAperp,
    ← hf.conj_cokerEndo_eq_kerAdjointEndo hBperp, trace_conj', trace_conj']
  exact hf.trace_relKerEndo_sub_cokerEndo hR₀ hAR₀

end FowlerGuestInnerProduct

end LinearMap
