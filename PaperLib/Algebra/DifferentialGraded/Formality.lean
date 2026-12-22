/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.BaseChange
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Formality of Differential Graded Algebras and Polynomial-Cohomology Descent

This module develops formality of internally `ℤ`-graded differential graded `R`-algebras
(`TauCeti.IsDGAlgebra.IsFormal`), `ℤ`-graded multivariate polynomial DG algebras with zero
differential (`TauCeti.mvPolynomialIntGrading`, `TauCeti.isDGAlgebra_mvPolynomial`), the
polynomial-cohomology formality theorem, and the surjective descent formality criterion:

1. **Formality (`TauCeti.IsDGAlgebra.IsFormal`)**:
   a DG `R`-algebra `hA : IsDGAlgebra 𝒜 dA` is formal when it is connected to its zero-differential
   cohomology DG algebra `(H*(A), 0)` by a zig-zag of DG quasi-isomorphisms
   (`TauCeti.HasDGQuasiIsoZigZag`). Zero-differential DG algebras are formal, and formality is
   invariant under DG quasi-isomorphisms and zig-zags.
2. **`ℤ`-graded polynomial DG algebras (`TauCeti.mvPolynomialIntGrading`)**:
   for any commutative ring `R`, index type `σ`, and degree function `deg : σ → ℕ`,
   `MvPolynomial σ R` carries the `ℤ`-grading agreeing with
   `MvPolynomial.weightedHomogeneousSubmodule R deg n.toNat` for `0 ≤ n` and `⊥` for `n < 0`,
   making `(MvPolynomial σ R, 0)` a DG `R`-algebra.
3. **Polynomial-cohomology formality theorem**:
   if a commutative DG `R`-algebra `hA` has cohomology graded-isomorphic to `MvPolynomial σ R` with
   generator degrees `deg : σ → ℕ`, lifting each generator to a homogeneous cocycle yields a direct
   DG quasi-isomorphism `(MvPolynomial σ R, 0) → hA` inducing the given equivalence on cohomology,
   proving `hA.IsFormal`.
4. **Surjective descent formality criterion**:
   for arbitrary (not necessarily commutative) DG `R`-algebras `hA` and `hB`, a DG algebra morphism
   `φ : DGAlgHom hA hB` surjective on cohomology, a direct formality quasi-isomorphism
   `q : (H*(A), 0) → hA` whose cohomology is commutative (more generally, central in the generator
   degrees), and a graded equivalence `MvPolynomial σ R ≃ₐ[R] hB.Cohomology`, lifting generators
   through `φ.cohomologyMap` and `q.cohomologyMap` produces a DG quasi-isomorphism
   `(MvPolynomial σ R, 0) → hB` and proves `hB.IsFormal`. When `A` is commutative, no `q` is needed.

## Main declarations

* `TauCeti.dgAlgEquivCohomologyOfZero`, `TauCeti.DGAlgHom.cohomologyZeroHom`,
  `TauCeti.HasDGQuasiIsoZigZag.cohomologyZero`.
* `TauCeti.IsDGAlgebra.IsFormal`, `TauCeti.IsDGAlgebra.isFormal_def`,
  `TauCeti.IsDGAlgebra.isFormal_iff`, `TauCeti.IsDGAlgebra.IsFormal.of_zero`,
  `TauCeti.IsDGAlgebra.IsFormal.of_hasDGQuasiIsoZigZag`,
  `TauCeti.IsDGAlgebra.isFormal_congr_of_hasDGQuasiIsoZigZag`,
  `TauCeti.IsDGAlgebra.IsFormal.of_isQuasiIso_left`,
  `TauCeti.IsDGAlgebra.IsFormal.of_isQuasiIso_right`.
* `TauCeti.mvPolynomialIntGrading`, `TauCeti.mvPolynomialIntGrading_of_nonneg`,
  `TauCeti.mvPolynomialIntGrading_of_neg`, `TauCeti.instGradedAlgebraMvPolynomialIntGrading`,
  `TauCeti.isDGAlgebra_mvPolynomial`, `TauCeti.mvPolynomial_map_mem_of_X_mem`.
* `TauCeti.exists_quasiIso_mvPolynomial_of_cohomologyEquiv`,
  `TauCeti.isFormal_of_cohomologyEquiv_mvPolynomial`.
* `TauCeti.exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_of_central`,
  `TauCeti.exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap`,
  `TauCeti.isFormal_of_surjective_cohomologyMap_mvPolynomial`,
  `TauCeti.exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_comm`,
  `TauCeti.isFormal_of_surjective_cohomologyMap_mvPolynomial_comm`.
* `TauCeti.mvPolynomial_fin1_deg2_isFormal_witness`,
  `TauCeti.exists_not_surjective_cohomologyMap_not_isQuasiIso_witness`.

## References

* Tsao-Hsien Chen, Mark Macerato, David Nadler, John O'Brien, *Quaternionic Satake equivalence*,
  arXiv:2207.04078 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum
open PaperLib.Algebra.DifferentialGraded

namespace TauCeti

universe uR uA uB uσ

/-! ### Formality of differential graded algebras -/

section Formality

variable {R : Type uR} [CommRing R]

/-- Upgrade the canonical equivalence `algEquivCohomologyOfZero 𝒜` between a graded algebra with
zero differential and its cohomology algebra to a DG algebra equivalence. -/
noncomputable def dgAlgEquivCohomologyOfZero {A : Type uA} [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    DGAlgEquiv (isDGAlgebra_zero 𝒜) (isDGAlgebra_zero (isDGAlgebra_zero 𝒜).cohomologyGrading) where
  toAlgEquiv := algEquivCohomologyOfZero 𝒜
  map_mem' {p a} ha := by
    rw [← map_algEquivCohomologyOfZero_eq_cohomologyGrading 𝒜 p]
    exact Submodule.mem_map_of_mem ha
  map_d' _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

@[simp, grind =]
theorem dgAlgEquivCohomologyOfZero_apply {A : Type uA} [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (a : A) :
    dgAlgEquivCohomologyOfZero 𝒜 a = algEquivCohomologyOfZero 𝒜 a := by
  rw [← DGAlgEquiv.coe_toAlgEquiv]
  rfl

/-- Any DG algebra morphism `f : DGAlgHom hA hB` induces a DG algebra morphism between the
zero-differential cohomology DG algebras `(H*(A), 0) → (H*(B), 0)`. -/
noncomputable def DGAlgHom.cohomologyZeroHom {A : Type uA} {B : Type uB} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} (f : DGAlgHom hA hB) :
    DGAlgHom (isDGAlgebra_zero hA.cohomologyGrading) (isDGAlgebra_zero hB.cohomologyGrading) where
  toGradedAlgHom := f.cohomologyMap
  map_d' _ := by simp

@[simp, grind =]
theorem DGAlgHom.cohomologyZeroHom_apply {A : Type uA} {B : Type uB} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} (f : DGAlgHom hA hB) (x : hA.Cohomology) :
    f.cohomologyZeroHom x = f.cohomologyMap x := by
  rw [← DGAlgHom.coe_toGradedAlgHom]
  rfl

/-- Naturality of `algEquivCohomologyOfZero` with respect to any zero-differential DG morphism. -/
theorem DGAlgHom.cohomologyMap_algEquivCohomologyOfZero {A : Type uA} {B : Type uB}
    [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (f : DGAlgHom (isDGAlgebra_zero 𝒜) (isDGAlgebra_zero ℬ)) (a : A) :
    f.cohomologyMap (algEquivCohomologyOfZero 𝒜 a) = algEquivCohomologyOfZero ℬ (f a) := by
  rw [algEquivCohomologyOfZero_apply, algEquivCohomologyOfZero_apply, DGAlgHom.cohomologyMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (f.cyclesMap_apply_coe _))

/-- A zero-differential DG algebra morphism is a quasi-isomorphism if and only if its underlying
function is bijective. -/
theorem DGAlgHom.isQuasiIso_of_zero_iff {A : Type uA} {B : Type uB}
    [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (f : DGAlgHom (isDGAlgebra_zero 𝒜) (isDGAlgebra_zero ℬ)) :
    DGAlgHom.IsQuasiIso f ↔ Function.Bijective f := by
  rw [DGAlgHom.isQuasiIso_iff]
  have hcomm : (f.cohomologyMap ∘ algEquivCohomologyOfZero 𝒜) =
      algEquivCohomologyOfZero ℬ ∘ f := funext f.cohomologyMap_algEquivCohomologyOfZero
  constructor
  · intro hf
    have hcomp : Function.Bijective (algEquivCohomologyOfZero ℬ ∘ f) := by
      rw [← hcomm]
      exact hf.comp (algEquivCohomologyOfZero 𝒜).bijective
    exact (Function.Bijective.of_comp_iff' (algEquivCohomologyOfZero ℬ).bijective f).mp hcomp
  · intro hf
    have hcomp : Function.Bijective (f.cohomologyMap ∘ algEquivCohomologyOfZero 𝒜) := by
      rw [hcomm]
      exact (algEquivCohomologyOfZero ℬ).bijective.comp hf
    exact (Function.Bijective.of_comp_iff f.cohomologyMap
      (algEquivCohomologyOfZero 𝒜).bijective).mp hcomp

/-- `f.cohomologyZeroHom` is a quasi-isomorphism if and only if `f` is a quasi-isomorphism. -/
theorem DGAlgHom.cohomologyZeroHom_isQuasiIso_iff {A : Type uA} {B : Type uB}
    [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) :
    DGAlgHom.IsQuasiIso f.cohomologyZeroHom ↔ DGAlgHom.IsQuasiIso f := by
  rw [DGAlgHom.isQuasiIso_of_zero_iff, DGAlgHom.isQuasiIso_iff]
  have hfn : ⇑f.cohomologyZeroHom = ⇑f.cohomologyMap := funext f.cohomologyZeroHom_apply
  rw [hfn]

/-- A zig-zag of DG quasi-isomorphisms between `hA` and `hB` induces a zig-zag of DG
quasi-isomorphisms between their zero-differential cohomology DG algebras. -/
theorem HasDGQuasiIsoZigZag.cohomologyZero {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (h : HasDGQuasiIsoZigZag hA hB) :
    HasDGQuasiIsoZigZag (isDGAlgebra_zero hA.cohomologyGrading)
      (isDGAlgebra_zero hB.cohomologyGrading) := by
  induction h with
  | refl _ => exact HasDGQuasiIsoZigZag.refl _
  | of_hom f hf =>
    exact HasDGQuasiIsoZigZag.of_hom f.cohomologyZeroHom
      (f.cohomologyZeroHom_isQuasiIso_iff.mpr hf)
  | symm _ ih => exact HasDGQuasiIsoZigZag.symm ih
  | trans _ _ ih₁ ih₂ => exact HasDGQuasiIsoZigZag.trans ih₁ ih₂

namespace IsDGAlgebra

/-- A differential graded `R`-algebra `hA` is **formal** if it is connected to its zero-differential
cohomology DG algebra `(H*(A), 0)` by a zig-zag of DG quasi-isomorphisms. -/
def IsFormal {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) : Prop :=
  HasDGQuasiIsoZigZag hA (isDGAlgebra_zero hA.cohomologyGrading)

/-- Definitional equality for `IsDGAlgebra.IsFormal`. -/
theorem isFormal_def {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
    [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) :
    hA.IsFormal = HasDGQuasiIsoZigZag hA (isDGAlgebra_zero hA.cohomologyGrading) := rfl

/-- A DG algebra is formal if and only if it is connected by a zig-zag of DG quasi-isomorphisms
to its cohomology algebra with zero differential. -/
@[simp, grind =]
theorem isFormal_iff {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
    [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) :
    hA.IsFormal ↔ HasDGQuasiIsoZigZag hA (isDGAlgebra_zero hA.cohomologyGrading) := Iff.rfl

/-- Every graded algebra equipped with zero differential is formal. -/
theorem IsFormal.of_zero {A : Type uA} [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    (isDGAlgebra_zero 𝒜).IsFormal :=
  HasDGQuasiIsoZigZag.of_equiv (dgAlgEquivCohomologyOfZero 𝒜)

/-- Formality transfers along any zig-zag of DG quasi-isomorphisms. -/
theorem IsFormal.of_hasDGQuasiIsoZigZag {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (hz : HasDGQuasiIsoZigZag hA hB) (hf : hA.IsFormal) :
    hB.IsFormal :=
  HasDGQuasiIsoZigZag.trans (HasDGQuasiIsoZigZag.symm hz)
    (HasDGQuasiIsoZigZag.trans hf hz.cohomologyZero)

/-- Formality is invariant under zig-zags of DG quasi-isomorphisms. -/
theorem isFormal_congr_of_hasDGQuasiIsoZigZag {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (hz : HasDGQuasiIsoZigZag hA hB) :
    hA.IsFormal ↔ hB.IsFormal :=
  ⟨fun h ↦ h.of_hasDGQuasiIsoZigZag hz,
   fun h ↦ h.of_hasDGQuasiIsoZigZag (HasDGQuasiIsoZigZag.symm hz)⟩

/-- Formality pulls back along a DG quasi-isomorphism `f : hA → hB`. -/
theorem IsFormal.of_isQuasiIso_left {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) (hf : DGAlgHom.IsQuasiIso f) (hBf : hB.IsFormal) :
    hA.IsFormal :=
  (isFormal_congr_of_hasDGQuasiIsoZigZag (HasDGQuasiIsoZigZag.of_hom f hf)).mpr hBf

/-- Formality pushes forward along a DG quasi-isomorphism `f : hA → hB`. -/
theorem IsFormal.of_isQuasiIso_right {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) (hf : DGAlgHom.IsQuasiIso f) (hAf : hA.IsFormal) :
    hB.IsFormal :=
  (isFormal_congr_of_hasDGQuasiIsoZigZag (HasDGQuasiIsoZigZag.of_hom f hf)).mp hAf

end IsDGAlgebra

end Formality

/-! ### `ℤ`-graded multivariate polynomial DG algebras -/

section MvPolynomialDG

variable (R : Type uR) [CommRing R] {σ : Type uσ}

/-- The `ℤ`-grading on `MvPolynomial σ R` determined by a generator degree function `deg : σ → ℕ`,
concentrated in nonnegative degrees and agreeing with `MvPolynomial.weightedHomogeneousSubmodule`
at every nonnegative integer. -/
noncomputable def mvPolynomialIntGrading (deg : σ → ℕ) (n : ℤ) :
    Submodule R (MvPolynomial σ R) :=
  MvPolynomial.weightedHomogeneousSubmodule R (fun i ↦ (deg i : ℤ)) n

/-- Definitional equality for `mvPolynomialIntGrading`. -/
theorem mvPolynomialIntGrading_def (deg : σ → ℕ) (n : ℤ) :
    mvPolynomialIntGrading R deg n =
      MvPolynomial.weightedHomogeneousSubmodule R (fun i ↦ (deg i : ℤ)) n := rfl

private theorem weight_intCast_eq_natCast (deg : σ → ℕ) (d : σ →₀ ℕ) :
    Finsupp.weight (fun i ↦ (deg i : ℤ)) d = ((Finsupp.weight deg d : ℕ) : ℤ) := by
  simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
    Finsupp.sum, Nat.cast_sum, Nat.cast_mul, smul_eq_mul, nsmul_eq_mul]

/-- Membership characterization for `mvPolynomialIntGrading`. -/
@[simp, grind =]
theorem mem_mvPolynomialIntGrading_iff (deg : σ → ℕ) {n : ℤ} {p : MvPolynomial σ R} :
    p ∈ mvPolynomialIntGrading R deg n ↔
      ∀ d : σ →₀ ℕ, p.coeff d ≠ 0 → ((Finsupp.weight deg d : ℕ) : ℤ) = n := by
  rw [mvPolynomialIntGrading_def, MvPolynomial.mem_weightedHomogeneousSubmodule,
    MvPolynomial.IsWeightedHomogeneous]
  exact forall_congr' fun d ↦ by rw [weight_intCast_eq_natCast]

/-- In every nonnegative integer degree `0 ≤ n`, `mvPolynomialIntGrading R deg n` equals
`MvPolynomial.weightedHomogeneousSubmodule R deg n.toNat`. -/
theorem mvPolynomialIntGrading_of_nonneg (deg : σ → ℕ) {n : ℤ} (hn : 0 ≤ n) :
    mvPolynomialIntGrading R deg n =
      MvPolynomial.weightedHomogeneousSubmodule R deg n.toNat := by
  ext p
  rw [mem_mvPolynomialIntGrading_iff, MvPolynomial.mem_weightedHomogeneousSubmodule,
    MvPolynomial.IsWeightedHomogeneous]
  refine forall_congr' fun d ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro h
    omega
  · intro h
    rw [h, Int.toNat_of_nonneg hn]

/-- At every natural number degree `k : ℕ`, `mvPolynomialIntGrading R deg k` equals
`MvPolynomial.weightedHomogeneousSubmodule R deg k`. -/
@[simp]
theorem mvPolynomialIntGrading_natCast (deg : σ → ℕ) (k : ℕ) :
    mvPolynomialIntGrading R deg (k : ℤ) = MvPolynomial.weightedHomogeneousSubmodule R deg k := by
  simpa using mvPolynomialIntGrading_of_nonneg R deg (Int.natCast_nonneg k)

/-- In every strictly negative integer degree `n < 0`, `mvPolynomialIntGrading R deg n = ⊥`. -/
theorem mvPolynomialIntGrading_of_neg (deg : σ → ℕ) {n : ℤ} (hn : n < 0) :
    mvPolynomialIntGrading R deg n = ⊥ := by
  ext p
  rw [mem_mvPolynomialIntGrading_iff, Submodule.mem_bot]
  constructor
  · intro hp
    ext d
    simp only [AddMonoidAlgebra.coeff_zero]
    by_contra hne
    have h := hp d hne
    omega
  · rintro rfl d hd
    simp at hd

/-- Every indeterminate `MvPolynomial.X i` lies in `mvPolynomialIntGrading R deg (deg i : ℤ)`. -/
theorem X_mem_mvPolynomialIntGrading (deg : σ → ℕ) (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ mvPolynomialIntGrading R deg (deg i : ℤ) :=
  MvPolynomial.isWeightedHomogeneous_X R (fun j ↦ (deg j : ℤ)) i

/-- Every constant polynomial `MvPolynomial.C r` lies in degree `0`. -/
theorem C_mem_mvPolynomialIntGrading (deg : σ → ℕ) (r : R) :
    (MvPolynomial.C r : MvPolynomial σ R) ∈ mvPolynomialIntGrading R deg 0 :=
  MvPolynomial.isWeightedHomogeneous_C (fun j ↦ (deg j : ℤ)) r

/-- `mvPolynomialIntGrading R deg` equips `MvPolynomial σ R` with a `ℤ`-graded `R`-algebra
structure. -/
noncomputable instance instGradedAlgebraMvPolynomialIntGrading (deg : σ → ℕ) :
    GradedAlgebra (mvPolynomialIntGrading R deg) :=
  MvPolynomial.weightedGradedAlgebra R (fun i ↦ (deg i : ℤ))

/-- The `ℤ`-graded polynomial DG `R`-algebra `(MvPolynomial σ R, 0)` with generator degrees
`deg : σ → ℕ`. -/
theorem isDGAlgebra_mvPolynomial (deg : σ → ℕ) :
    IsDGAlgebra (mvPolynomialIntGrading R deg)
      (0 : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  isDGAlgebra_zero (mvPolynomialIntGrading R deg)

variable {R}

/-- Any `R`-algebra homomorphism `φ : MvPolynomial σ R →ₐ[R] B` into a `ℤ`-graded `R`-algebra `ℬ`
(not necessarily commutative) sending each indeterminate `X i` into `ℬ (deg i : ℤ)` preserves
every homogeneous piece of `mvPolynomialIntGrading R deg`. -/
theorem mvPolynomial_map_mem_of_X_mem {B : Type uB} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {deg : σ → ℕ}
    (φ : MvPolynomial σ R →ₐ[R] B) (hX : ∀ i : σ, φ (MvPolynomial.X i) ∈ ℬ (deg i : ℤ))
    {n : ℤ} {p : MvPolynomial σ R} (hp : p ∈ mvPolynomialIntGrading R deg n) :
    φ p ∈ ℬ n := by
  have hmon : ∀ (d : σ →₀ ℕ) (r : R),
      φ (MvPolynomial.monomial d r) ∈ ℬ ((Finsupp.weight deg d : ℕ) : ℤ) := by
    intro d
    induction d using Finsupp.induction with
    | zero =>
      intro r
      rw [MvPolynomial.monomial_zero', map_zero, Nat.cast_zero, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (SetLike.one_mem_graded ℬ)
    | single_add i k d' _ _ ih =>
      intro r
      have hdecomp : MvPolynomial.monomial (Finsupp.single i k + d') r =
          (MvPolynomial.X i : MvPolynomial σ R) ^ k * MvPolynomial.monomial d' r := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hdecomp, map_mul, map_pow]
      have h1 : φ (MvPolynomial.X i) ^ k ∈ ℬ (k • (deg i : ℤ)) :=
        SetLike.pow_mem_graded k (hX i)
      have h2 := ih r
      have hprod := SetLike.mul_mem_graded h1 h2
      have hdeg : k • (deg i : ℤ) + ((Finsupp.weight deg d' : ℕ) : ℤ) =
          ((Finsupp.weight deg (Finsupp.single i k + d') : ℕ) : ℤ) := by
        simp only [map_add, Finsupp.weight, LinearMap.toAddMonoidHom_coe,
          Finsupp.linearCombination_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
      rwa [hdeg] at hprod
  rw [MvPolynomial.as_sum p, map_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hd_deg : ((Finsupp.weight deg d : ℕ) : ℤ) = n :=
    (mem_mvPolynomialIntGrading_iff R deg).mp hp d (MvPolynomial.mem_support_iff.mp hd)
  rw [← hd_deg]
  exact hmon d (p.coeff d)

/-- Upgrade an `R`-algebra equivalence `e : MvPolynomial σ R ≃ₐ[R] B` into a `ℤ`-graded `R`-algebra
`ℬ` sending each `X i` into `ℬ (deg i : ℤ)` to a DG algebra equivalence between zero-differential
DG algebras. -/
@[nolint defsWithUnderscore]
noncomputable def dgAlgEquiv_mvPolynomial_of_X_mem {B : Type uB} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {deg : σ → ℕ}
    (e : MvPolynomial σ R ≃ₐ[R] B) (hX : ∀ i : σ, e (MvPolynomial.X i) ∈ ℬ (deg i : ℤ)) :
    DGAlgEquiv (isDGAlgebra_mvPolynomial R deg) (isDGAlgebra_zero ℬ) where
  toAlgEquiv := e
  map_mem' hp := mvPolynomial_map_mem_of_X_mem e.toAlgHom hX hp
  map_d' _ := by simp

@[simp, grind =]
theorem dgAlgEquiv_mvPolynomial_of_X_mem_apply {B : Type uB} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {deg : σ → ℕ}
    (e : MvPolynomial σ R ≃ₐ[R] B) (hX : ∀ i : σ, e (MvPolynomial.X i) ∈ ℬ (deg i : ℤ))
    (p : MvPolynomial σ R) :
    dgAlgEquiv_mvPolynomial_of_X_mem e hX p = e p := by
  rw [← DGAlgEquiv.coe_toAlgEquiv]
  rfl

end MvPolynomialDG

/-! ### Polynomial-cohomology formality and surjective descent -/

section PolynomialFormality

variable {R : Type uR} [CommRing R] {σ : Type uσ}

/-- Helper: given a quasi-isomorphism `f : (MvPolynomial σ R, 0) → hB` and a graded `R`-algebra
equivalence `e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology` sending `X i` into degree `deg i`,
`hB` is formal (with no universe constraint between `σ`, `R`, and `B`). -/
private theorem isFormal_of_quasiIso_mvPolynomial {B : Type uB} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B} {hB : IsDGAlgebra ℬ dB}
    {deg : σ → ℕ} (e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology)
    (he : ∀ i : σ, e (MvPolynomial.X i) ∈ hB.cohomologyGrading (deg i : ℤ))
    (f : DGAlgHom (isDGAlgebra_mvPolynomial R deg) hB) (hf : DGAlgHom.IsQuasiIso f) :
    hB.IsFormal := by
  let eDG := dgAlgEquiv_mvPolynomial_of_X_mem e he
  let g : DGAlgHom (isDGAlgebra_zero hB.cohomologyGrading) hB := f.comp eDG.symm.toDGAlgHom
  have hg : DGAlgHom.IsQuasiIso g := hf.comp eDG.symm.isQuasiIso
  exact HasDGQuasiIsoZigZag.symm (HasDGQuasiIsoZigZag.of_hom g hg)

/-- Helper: given a surjective graded `R`-algebra morphism `φ : DGAlgHom hA hB` on cohomology,
every homogeneous class `y ∈ hB.cohomologyGrading p` lifts to a homogeneous class
`x ∈ hA.cohomologyGrading p` with `φ.cohomologyMap x = y`. -/
private theorem exists_mem_cohomologyGrading_of_surjective {A : Type uA} {B : Type uB}
    [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hφ : Function.Surjective φ.cohomologyMap)
    {p : ℤ} {y : hB.Cohomology} (hy : y ∈ hB.cohomologyGrading p) :
    ∃ x ∈ hA.cohomologyGrading p, φ.cohomologyMap x = y := by
  obtain ⟨u, hu⟩ := hφ y
  refine ⟨(DirectSum.decompose hA.cohomologyGrading u p : hA.Cohomology),
    (DirectSum.decompose hA.cohomologyGrading u p).property, ?_⟩
  have hmap : φ.cohomologyMap (DirectSum.decompose hA.cohomologyGrading u p : hA.Cohomology) =
      (DirectSum.decompose hB.cohomologyGrading (φ.cohomologyMap u) p : hB.Cohomology) :=
    DirectSum.map_decompose_shift hA.cohomologyGrading hB.cohomologyGrading
      φ.cohomologyMap.toAlgHom.toAddMonoidHom _root_.id Function.injective_id
      (fun _ _ hx ↦ GradedFunLike.map_mem φ.cohomologyMap hx) p u
  rw [hmap, hu, DirectSum.decompose_of_mem_same hB.cohomologyGrading hy]

/-- **Surjective descent from a commutative DG algebra**: if `A` is a commutative DG `R`-algebra,
`φ : DGAlgHom hA hB` induces a surjective map on cohomology, and `hB.Cohomology` is graded
isomorphic to `MvPolynomial σ R` with generator degrees `deg : σ → ℕ`, then lifting the
generators to homogeneous cocycles in `A` and composing with `φ` produces a DG quasi-isomorphism
`f : (MvPolynomial σ R, 0) → hB` inducing `e` on cohomology. -/
theorem exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_comm
    {A : Type uA} {B : Type uB} [CommRing A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hφ : Function.Surjective φ.cohomologyMap)
    {deg : σ → ℕ} (e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology)
    (he : ∀ i : σ, e (MvPolynomial.X i) ∈ hB.cohomologyGrading (deg i : ℤ)) :
    ∃ f : DGAlgHom (isDGAlgebra_mvPolynomial R deg) hB, DGAlgHom.IsQuasiIso f ∧
      ∀ p : MvPolynomial σ R,
        f.cohomologyMap (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) p) = e p := by
  have hrep : ∀ i : σ, ∃ z : hA.cycles, (z : A) ∈ 𝒜 (deg i : ℤ) ∧
      φ.cohomologyMap (Ideal.Quotient.mk hA.boundaries.asIdeal z) = e (MvPolynomial.X i) := by
    intro i
    obtain ⟨a, ha_deg, ha_eq⟩ := exists_mem_cohomologyGrading_of_surjective φ hφ (he i)
    obtain ⟨z, hz_deg, hz_mk⟩ := hA.mem_cohomologyGrading.mp ha_deg
    exact ⟨z, hz_deg, by rw [hz_mk, ha_eq]⟩
  choose z hz_deg hz_eq using hrep
  let gCyc : MvPolynomial σ R →ₐ[R] hA.cycles := MvPolynomial.aeval z
  let gAlg : MvPolynomial σ R →ₐ[R] A := hA.cycles.val.comp gCyc
  have hgX : ∀ i : σ, gAlg (MvPolynomial.X i) ∈ 𝒜 (deg i : ℤ) := by
    intro i
    simpa [gAlg, gCyc] using hz_deg i
  let gDG : DGAlgHom (isDGAlgebra_mvPolynomial R deg) hA :=
    { toGradedAlgHom :=
        { toAlgHom := gAlg
          map_mem := fun hp ↦ mvPolynomial_map_mem_of_X_mem gAlg hgX hp }
      map_d' := fun p ↦ by
        change dA (gCyc p : A) = gAlg 0
        rw [hA.mem_cycles.mp (gCyc p).property, map_zero] }
  let f : DGAlgHom (isDGAlgebra_mvPolynomial R deg) hB := φ.comp gDG
  have hcohom : ∀ p : MvPolynomial σ R,
      f.cohomologyMap (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) p) = e p := by
    let lhs : MvPolynomial σ R →ₐ[R] hB.Cohomology :=
      f.cohomologyMap.toAlgHom.comp
        (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg)).toAlgHom
    have hEq : lhs = e.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      change f.cohomologyMap (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg)
        (MvPolynomial.X i)) = e (MvPolynomial.X i)
      rw [algEquivCohomologyOfZero_apply, DGAlgHom.cohomologyMap_mk]
      have hcyc : f.cyclesMap
          ⟨MvPolynomial.X i, (isDGAlgebra_mvPolynomial R deg).mem_cycles.mpr rfl⟩ =
          φ.cyclesMap (z i) := by
        apply Subtype.ext
        rw [DGAlgHom.cyclesMap_apply_coe, DGAlgHom.cyclesMap_apply_coe]
        simp only [f, DGAlgHom.comp_apply]
        congr 1
        rw [← DGAlgHom.coe_toGradedAlgHom]
        simp [gDG, gAlg, gCyc]
      rw [hcyc, ← DGAlgHom.cohomologyMap_mk, hz_eq i]
    intro p
    exact DFunLike.congr_fun hEq p
  have hbij : Function.Bijective f.cohomologyMap := by
    have hcomp : f.cohomologyMap ∘ algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) = e :=
      funext hcohom
    exact (Function.Bijective.of_comp_iff f.cohomologyMap
      (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg)).bijective).mp
      (hcomp ▸ e.bijective)
  exact ⟨f, hbij, hcohom⟩

/-- **Surjective descent formality from a commutative DG algebra**: under the hypotheses of
`exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_comm`, `hB` is formal. -/
theorem isFormal_of_surjective_cohomologyMap_mvPolynomial_comm
    {A : Type uA} {B : Type uB} [CommRing A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hφ : Function.Surjective φ.cohomologyMap)
    {deg : σ → ℕ} (e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology)
    (he : ∀ i : σ, e (MvPolynomial.X i) ∈ hB.cohomologyGrading (deg i : ℤ)) :
    hB.IsFormal := by
  obtain ⟨f, hf, _⟩ := exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_comm φ hφ e he
  exact isFormal_of_quasiIso_mvPolynomial e he f hf

/-- **Polynomial-cohomology formality theorem (explicit quasi-isomorphism)**: if `A` is a
commutative DG `R`-algebra whose cohomology algebra is graded-isomorphic to `MvPolynomial σ R`
with generator degrees `deg : σ → ℕ`, then there exists an explicit DG quasi-isomorphism
`f : (MvPolynomial σ R, 0) → hA` inducing `e` on cohomology. -/
theorem exists_quasiIso_mvPolynomial_of_cohomologyEquiv
    {A : Type uA} [CommRing A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA)
    {deg : σ → ℕ} (e : MvPolynomial σ R ≃ₐ[R] hA.Cohomology)
    (he : ∀ i : σ, e (MvPolynomial.X i) ∈ hA.cohomologyGrading (deg i : ℤ)) :
    ∃ f : DGAlgHom (isDGAlgebra_mvPolynomial R deg) hA, DGAlgHom.IsQuasiIso f ∧
      ∀ p : MvPolynomial σ R,
        f.cohomologyMap (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) p) = e p :=
  exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_comm (DGAlgHom.id hA)
    (by rw [DGAlgHom.cohomologyMap_id, GradedAlgHom.coe_id]; exact Function.surjective_id) e he

/-- **Polynomial-cohomology formality theorem**: every commutative DG `R`-algebra whose cohomology
is graded-isomorphic to a `ℤ`-graded polynomial algebra `MvPolynomial σ R` is formal. -/
theorem isFormal_of_cohomologyEquiv_mvPolynomial
    {A : Type uA} [CommRing A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA)
    {deg : σ → ℕ} (e : MvPolynomial σ R ≃ₐ[R] hA.Cohomology)
    (he : ∀ i : σ, e (MvPolynomial.X i) ∈ hA.cohomologyGrading (deg i : ℤ)) :
    hA.IsFormal :=
  isFormal_of_surjective_cohomologyMap_mvPolynomial_comm (DGAlgHom.id hA)
    (by rw [DGAlgHom.cohomologyMap_id, GradedAlgHom.coe_id]; exact Function.surjective_id) e he

/-- **Surjective descent formality criterion (arbitrary zero-differential model)**: given arbitrary
(not necessarily commutative) DG `R`-algebras `hA` and `hB`, a DG algebra morphism
`φ : DGAlgHom hA hB` surjective on cohomology, a DG quasi-isomorphism
`q : (C, 0) → hA` from a `ℤ`-graded `R`-algebra `𝒞` whose homogeneous elements in every generator
degree `deg i` are central, and a graded equivalence `e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology`,
there exists a graded section `s : (MvPolynomial σ R, 0) → (C, 0)` such that `φ.comp (q.comp s)`
is a DG quasi-isomorphism inducing `e` on cohomology. -/
theorem exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_of_zero_model
    {A : Type uA} {B : Type uB} {C : Type*} [Ring A] [Ring B] [Ring C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hφ : Function.Surjective φ.cohomologyMap)
    (q : DGAlgHom (isDGAlgebra_zero 𝒞) hA) (hq : DGAlgHom.IsQuasiIso q)
    {deg : σ → ℕ}
    (hcent : ∀ i : σ, ∀ x ∈ 𝒞 (deg i : ℤ), x ∈ Subalgebra.center R C)
    (e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology)
    (he : ∀ i : σ, e (MvPolynomial.X i) ∈ hB.cohomologyGrading (deg i : ℤ)) :
    ∃ s : DGAlgHom (isDGAlgebra_mvPolynomial R deg) (isDGAlgebra_zero 𝒞),
      DGAlgHom.IsQuasiIso (φ.comp (q.comp s)) ∧
      ∀ p : MvPolynomial σ R,
        (φ.comp (q.comp s)).cohomologyMap
          (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) p) = e p := by
  have hq_bij : Function.Bijective q.cohomologyZeroHom := by
    have hfn : ⇑q.cohomologyZeroHom = ⇑q.cohomologyMap := funext q.cohomologyZeroHom_apply
    rw [hfn]
    exact DGAlgHom.isQuasiIso_iff.mp hq
  let αDG : DGAlgEquiv (isDGAlgebra_zero 𝒞) (isDGAlgebra_zero hA.cohomologyGrading) :=
    (dgAlgEquivCohomologyOfZero 𝒞).trans (DGAlgEquiv.ofBijective q.cohomologyZeroHom hq_bij)
  have hlift : ∀ i : σ, ∃ a ∈ hA.cohomologyGrading (deg i : ℤ),
      φ.cohomologyMap a = e (MvPolynomial.X i) := fun i ↦
    exists_mem_cohomologyGrading_of_surjective φ hφ (he i)
  choose a ha_deg ha_eq using hlift
  let c : σ → C := fun i ↦ αDG.symm (a i)
  have hc_deg : ∀ i : σ, c i ∈ 𝒞 (deg i : ℤ) := fun i ↦
    αDG.symm_map_mem (ha_deg i)
  let sCent : MvPolynomial σ R →ₐ[R] Subalgebra.center R C :=
    MvPolynomial.aeval (fun i ↦ ⟨c i, hcent i (c i) (hc_deg i)⟩)
  let sAlg : MvPolynomial σ R →ₐ[R] C :=
    (Subalgebra.center R C).val.comp sCent
  have hsX : ∀ i : σ, sAlg (MvPolynomial.X i) ∈ 𝒞 (deg i : ℤ) := by
    intro i
    simpa [sAlg, sCent] using hc_deg i
  let sDG : DGAlgHom (isDGAlgebra_mvPolynomial R deg) (isDGAlgebra_zero 𝒞) :=
    { toGradedAlgHom :=
        { toAlgHom := sAlg
          map_mem := fun hp ↦ mvPolynomial_map_mem_of_X_mem sAlg hsX hp }
      map_d' := fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero] }
  have hcohom : ∀ p : MvPolynomial σ R,
      (φ.comp (q.comp sDG)).cohomologyMap
        (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) p) = e p := by
    let lhs : MvPolynomial σ R →ₐ[R] hB.Cohomology :=
      (φ.comp (q.comp sDG)).cohomologyMap.toAlgHom.comp
        (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg)).toAlgHom
    have hEq : lhs = e.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      change (φ.comp (q.comp sDG)).cohomologyMap
        (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) (MvPolynomial.X i)) =
        e (MvPolynomial.X i)
      have hsXi : sDG (MvPolynomial.X i) = c i := by
        rw [← DGAlgHom.coe_toGradedAlgHom]
        change sAlg (MvPolynomial.X i) = c i
        simp only [sAlg, sCent, AlgHom.comp_apply, MvPolynomial.aeval_X, Subalgebra.coe_val]
      have hαc : q.cohomologyMap (algEquivCohomologyOfZero 𝒞 (c i)) = a i := by
        rw [← dgAlgEquivCohomologyOfZero_apply, ← DGAlgHom.cohomologyZeroHom_apply,
          ← DGAlgEquiv.ofBijective_apply q.cohomologyZeroHom hq_bij,
          ← DGAlgEquiv.trans_apply]
        exact αDG.apply_symm_apply (a i)
      calc
        (φ.comp (q.comp sDG)).cohomologyMap
            (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) (MvPolynomial.X i))
          = φ.cohomologyMap (q.cohomologyMap
              (sDG.cohomologyMap (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg)
                (MvPolynomial.X i)))) := by
            rw [DGAlgHom.cohomologyMap_comp, DGAlgHom.cohomologyMap_comp,
              GradedAlgHom.comp_apply, GradedAlgHom.comp_apply]
        _ = φ.cohomologyMap (q.cohomologyMap
              (algEquivCohomologyOfZero 𝒞 (sDG (MvPolynomial.X i)))) :=
            congrArg (fun x ↦ φ.cohomologyMap (q.cohomologyMap x))
              (sDG.cohomologyMap_algEquivCohomologyOfZero (MvPolynomial.X i))
        _ = φ.cohomologyMap (q.cohomologyMap (algEquivCohomologyOfZero 𝒞 (c i))) :=
            congrArg (fun x ↦ φ.cohomologyMap (q.cohomologyMap
              (algEquivCohomologyOfZero 𝒞 x))) hsXi
        _ = φ.cohomologyMap (a i) := congrArg φ.cohomologyMap hαc
        _ = e (MvPolynomial.X i) := ha_eq i
    intro p
    exact DFunLike.congr_fun hEq p
  have hbij : Function.Bijective (φ.comp (q.comp sDG)).cohomologyMap := by
    have hcomp : (φ.comp (q.comp sDG)).cohomologyMap ∘
        algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) = e := funext hcohom
    exact (Function.Bijective.of_comp_iff (φ.comp (q.comp sDG)).cohomologyMap
      (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg)).bijective).mp
      (hcomp ▸ e.bijective)
  exact ⟨sDG, hbij, hcohom⟩

/-- **Surjective descent formality criterion (central homogeneous generators)**: given arbitrary
(not necessarily commutative) DG `R`-algebras `hA` and `hB`, a DG algebra morphism
`φ : DGAlgHom hA hB` surjective on cohomology, a direct formality quasi-isomorphism
`q : (H*(A), 0) → hA` such that homogeneous classes of `hA.Cohomology` in every generator degree
`deg i` are central, and a graded equivalence `e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology`, there
exists a graded section `s : (MvPolynomial σ R, 0) → (H*(A), 0)` such that `φ.comp (q.comp s)` is
a DG quasi-isomorphism inducing `e` on cohomology. -/
theorem exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_of_central
    {A : Type uA} {B : Type uB} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hφ : Function.Surjective φ.cohomologyMap)
    (q : DGAlgHom (isDGAlgebra_zero hA.cohomologyGrading) hA) (hq : DGAlgHom.IsQuasiIso q)
    {deg : σ → ℕ}
    (hcent : ∀ i : σ, ∀ x ∈ hA.cohomologyGrading (deg i : ℤ), x ∈ Subalgebra.center R hA.Cohomology)
    (e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology)
    (he : ∀ i : σ, e (MvPolynomial.X i) ∈ hB.cohomologyGrading (deg i : ℤ)) :
    ∃ s : DGAlgHom (isDGAlgebra_mvPolynomial R deg) (isDGAlgebra_zero hA.cohomologyGrading),
      DGAlgHom.IsQuasiIso (φ.comp (q.comp s)) ∧
      ∀ p : MvPolynomial σ R,
        (φ.comp (q.comp s)).cohomologyMap
          (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) p) = e p :=
  exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_of_zero_model φ hφ q hq hcent e he

/-- **Surjective descent formality criterion (commutative source cohomology)**: given arbitrary
(not necessarily commutative) DG `R`-algebras `hA` and `hB`, a DG algebra morphism
`φ : DGAlgHom hA hB` surjective on cohomology, a direct formality quasi-isomorphism
`q : (H*(A), 0) → hA` with commutative `hA.Cohomology`, and a graded equivalence
`e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology`, there exists a graded section
`s : (MvPolynomial σ R, 0) → (H*(A), 0)` such that `φ.comp (q.comp s)` is a DG quasi-isomorphism
inducing `e` on cohomology. -/
theorem exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap
    {A : Type uA} {B : Type uB} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hφ : Function.Surjective φ.cohomologyMap)
    (q : DGAlgHom (isDGAlgebra_zero hA.cohomologyGrading) hA) (hq : DGAlgHom.IsQuasiIso q)
    (hcomm : ∀ x y : hA.Cohomology, x * y = y * x)
    {deg : σ → ℕ} (e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology)
    (he : ∀ i : σ, e (MvPolynomial.X i) ∈ hB.cohomologyGrading (deg i : ℤ)) :
    ∃ s : DGAlgHom (isDGAlgebra_mvPolynomial R deg) (isDGAlgebra_zero hA.cohomologyGrading),
      DGAlgHom.IsQuasiIso (φ.comp (q.comp s)) ∧
      ∀ p : MvPolynomial σ R,
        (φ.comp (q.comp s)).cohomologyMap
          (algEquivCohomologyOfZero (mvPolynomialIntGrading R deg) p) = e p :=
  exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap_of_central φ hφ q hq
    (fun _ x _ ↦ Subalgebra.mem_center_iff.mpr fun y ↦ hcomm y x) e he

/-- **Surjective descent formality theorem**: under the hypotheses of
`exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap`, the target DG `R`-algebra `hB` is
formal. -/
theorem isFormal_of_surjective_cohomologyMap_mvPolynomial
    {A : Type uA} {B : Type uB} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hφ : Function.Surjective φ.cohomologyMap)
    (q : DGAlgHom (isDGAlgebra_zero hA.cohomologyGrading) hA) (hq : DGAlgHom.IsQuasiIso q)
    (hcomm : ∀ x y : hA.Cohomology, x * y = y * x)
    {deg : σ → ℕ} (e : MvPolynomial σ R ≃ₐ[R] hB.Cohomology)
    (he : ∀ i : σ, e (MvPolynomial.X i) ∈ hB.cohomologyGrading (deg i : ℤ)) :
    hB.IsFormal := by
  obtain ⟨s, hqi, _⟩ :=
    exists_quasiIso_mvPolynomial_of_surjective_cohomologyMap φ hφ q hq hcomm e he
  exact isFormal_of_quasiIso_mvPolynomial e he (φ.comp (q.comp s)) hqi

end PolynomialFormality

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- **Positive witness**: over `ℚ`, the polynomial DG algebra `MvPolynomial (Fin 1) ℚ` with
generator `X 0` in degree `2` and zero differential has nontrivial cohomology, places `X 0 ≠ 0`
in degree `2`, and is formal (witnessed both directly and via
`isFormal_of_cohomologyEquiv_mvPolynomial`). -/
theorem mvPolynomial_fin1_deg2_isFormal_witness :
    let deg : Fin 1 → ℕ := fun _ ↦ 2
    let h := isDGAlgebra_mvPolynomial ℚ deg
    Nontrivial h.Cohomology ∧
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ≠ 0 ∧
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∈ mvPolynomialIntGrading ℚ deg 2 ∧
      h.IsFormal := by
  let deg : Fin 1 → ℕ := fun _ ↦ 2
  let h := isDGAlgebra_mvPolynomial ℚ deg
  have hnt : Nontrivial h.Cohomology :=
    (algEquivCohomologyOfZero (mvPolynomialIntGrading ℚ deg)).toEquiv.symm.nontrivial
  have hXne : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hXmem : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∈
      mvPolynomialIntGrading ℚ deg 2 := X_mem_mvPolynomialIntGrading ℚ deg 0
  have hform : h.IsFormal := isFormal_of_cohomologyEquiv_mvPolynomial h
    (algEquivCohomologyOfZero (mvPolynomialIntGrading ℚ deg))
    (fun i ↦ by
      rw [← map_algEquivCohomologyOfZero_eq_cohomologyGrading (mvPolynomialIntGrading ℚ deg)
        (deg i : ℤ)]
      exact Submodule.mem_map_of_mem (X_mem_mvPolynomialIntGrading ℚ deg i))
  exact ⟨hnt, hXne, hXmem, hform⟩

/-- **Negative witness (non-surjective cohomology map and failure of quasi-isomorphism)**:
the scalar inclusion `ℚ → MvPolynomial (Fin 1) ℚ` (with `ℚ` in degree `0` and `X 0` in degree `2`,
both with zero differential) is a DG algebra morphism between nontrivial formal DG algebras that
is injective on cohomology yet fails surjectivity on cohomology (missing `[X 0]` in degree `2`)
and hence is not a quasi-isomorphism. -/
theorem exists_not_surjective_cohomologyMap_not_isQuasiIso_witness :
    let deg : Fin 1 → ℕ := fun _ ↦ 2
    ∃ φ : DGAlgHom (isDGAlgebra_trivialGrading ℚ) (isDGAlgebra_mvPolynomial ℚ deg),
      Nontrivial (isDGAlgebra_trivialGrading ℚ).Cohomology ∧
      Nontrivial (isDGAlgebra_mvPolynomial ℚ deg).Cohomology ∧
      Function.Injective φ.cohomologyMap ∧
      ¬ Function.Surjective φ.cohomologyMap ∧
      ¬ DGAlgHom.IsQuasiIso φ := by
  let deg : Fin 1 → ℕ := fun _ ↦ 2
  let φ : DGAlgHom (isDGAlgebra_trivialGrading ℚ) (isDGAlgebra_mvPolynomial ℚ deg) :=
    { toGradedAlgHom :=
        { toAlgHom := Algebra.ofId ℚ (MvPolynomial (Fin 1) ℚ)
          map_mem := fun {p r} hr ↦ by
            rcases eq_or_ne p 0 with rfl | hp0
            · simp [MvPolynomial.algebraMap_eq]
            · have hr0 : r = 0 := by
                rw [trivialGrading_eq_bot ℚ ℚ hp0] at hr
                exact hr
              subst hr0
              simp }
      map_d' := fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero] }
  have hφ_apply : ∀ r : ℚ, φ r = MvPolynomial.C r := fun r ↦ by
    rw [← DGAlgHom.coe_toGradedAlgHom]
    simp [φ, MvPolynomial.algebraMap_eq]
  have hntA : Nontrivial (isDGAlgebra_trivialGrading ℚ).Cohomology :=
    (algEquivCohomologyOfZero (trivialGrading ℚ ℚ)).toEquiv.symm.nontrivial
  have hntB : Nontrivial (isDGAlgebra_mvPolynomial ℚ deg).Cohomology :=
    (algEquivCohomologyOfZero (mvPolynomialIntGrading ℚ deg)).toEquiv.symm.nontrivial
  have hinj : Function.Injective φ.cohomologyMap := by
    intro x y hxy
    obtain ⟨r, rfl⟩ := (algEquivCohomologyOfZero (trivialGrading ℚ ℚ)).surjective x
    obtain ⟨s, rfl⟩ := (algEquivCohomologyOfZero (trivialGrading ℚ ℚ)).surjective y
    rw [φ.cohomologyMap_algEquivCohomologyOfZero, φ.cohomologyMap_algEquivCohomologyOfZero,
      hφ_apply, hφ_apply] at hxy
    have hC : MvPolynomial.C r = (MvPolynomial.C s : MvPolynomial (Fin 1) ℚ) :=
      (algEquivCohomologyOfZero (mvPolynomialIntGrading ℚ deg)).injective hxy
    have hrs := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℚ))) hC
    simp only [MvPolynomial.eval_C] at hrs
    rw [hrs]
  have hnsurj : ¬ Function.Surjective φ.cohomologyMap := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj (algEquivCohomologyOfZero (mvPolynomialIntGrading ℚ deg)
      (MvPolynomial.X (0 : Fin 1)))
    obtain ⟨r, rfl⟩ := (algEquivCohomologyOfZero (trivialGrading ℚ ℚ)).surjective x
    rw [φ.cohomologyMap_algEquivCohomologyOfZero, hφ_apply] at hx
    have hC : (MvPolynomial.C r : MvPolynomial (Fin 1) ℚ) = MvPolynomial.X 0 :=
      (algEquivCohomologyOfZero (mvPolynomialIntGrading ℚ deg)).injective hx
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℚ))) hC
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℚ))) hC
    simp only [MvPolynomial.eval_C, MvPolynomial.eval_X] at h0 h1
    norm_num [h0] at h1
  exact ⟨φ, hntA, hntB, hinj, hnsurj, fun hqi ↦ hnsurj hqi.2⟩

end Witnesses

end TauCeti
