module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.MakarLimanov
public import PaperLib.RingTheory.Etale.Infinitesimal
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Smooth.Retract

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.AffineLineDescent
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneFormDescent
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PolynomialLuroth
import Mathlib.Data.Rat.Encodable
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Arbitrary-Field Form Descent, Normal Subcurves of $\mathbb{A}^1$, and Slice Smoothness

This module extends characteristic-zero Galois descent for $\mathbb{A}^1$- and $\mathbb{A}^2$-forms
from algebraic closures to **arbitrary field extensions** (including uncountable transcendental
extensions), characterizes integrally closed domains admitting a non-constant embedding into a
univariate polynomial ring in characteristic zero, and establishes retraction, finite-generation,
smoothness, and transcendence-degree splitting for locally nilpotent derivations admitting a slice:

1. **Spreading out, Zariski specialization, and arbitrary-field descent**: any polynomial
   trivialization $L \otimes_K B \simeq_L L[X_0, \dots, X_{n-1}]$ over an arbitrary field extension
   $L/K$ spreads out to a finitely generated $K$-subalgebra $R \subseteq L$, specializes modulo a
   maximal ideal via Zariski's Lemma to an embedding $R / \mathfrak{m} \hookrightarrow
   \overline{K}$, and hence yields $\overline{K} \otimes_K B \simeq_{\overline{K}}
   \overline{K}[X_0, \dots, X_{n-1}]$ in arbitrary characteristic. In characteristic zero,
   combining this with Kambayashi's theorem and Hilbert-90 $\mathbb{A}^1$-descent yields descent of
   $\mathbb{A}^2$-forms and $\mathbb{A}^1$-forms along arbitrary field extensions $L/K$, paired
   with an explicit universe-preserving uncountable algebraically closed extension of any field.
2. **Characteristic-zero normal affine curves in $\mathbb{A}^1$**: over a characteristic-zero field
   $K$, every integrally closed integral domain $A$ admitting an injective $K$-algebra homomorphism
   $\varphi : A \to K[T]$ whose image is not contained in $K$ satisfies $A \simeq_K K[T]$ (proved
   under standard Lean axioms via the Polynomial Lüroth theorem and monic integrality), together
   with arbitrary
   field-extension base-change descent and a cuspidal sharpness counterexample $K[T^2, T^3]$.
3. **Locally nilpotent derivation slice retractions, smoothness, and transcendence degree**: using
   retract permanence of finite type, finite presentation, formal smoothness, and smoothness
   (`Algebra.FormallySmooth.of_retract` from `TauCeti.RingTheory.Smooth.Retract` and
   `Algebra.Smooth.of_retract` from `PaperLib.RingTheory.Etale.Infinitesimal`) together with the
   Algebraic Slice Theorem (`Derivation.slicePolyAlgEquiv`), the kernel subalgebra $\ker(D)$ of a
   locally nilpotent derivation $D$ with a slice is an explicit algebra retract of $A$, inherits
   finite generation and smoothness from $A$, and satisfies
   $\mathrm{trdeg}_K\,\mathrm{Frac}(\ker D) + 1 = \mathrm{trdeg}_K\,\mathrm{Frac}(A)$ on domains.

## Main declarations

- **Spreading out, Zariski specialization, and arbitrary-field form descent**:
  `Algebra.exists_finiteType_subalgebra_algEquiv_mvPolynomial`,
  `Algebra.exists_finiteType_subalgebra_algEquiv_mvPolynomial_of_field`,
  `Algebra.nonempty_algEquiv_mvPolynomial_algebraicClosure_of_baseChange_field`,
  `MvPolynomial.PlaneFormDescent.nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_field`,
  `Algebra.isPolynomialAlgebra_two_of_baseChange_field`,
  `Algebra.isPolynomialAlgebra_two_baseChange_field_iff`,
  `Algebra.nonempty_algEquiv_polynomial_of_baseChange_field`,
  `Algebra.isPolynomialAlgebra_one_of_baseChange_field`,
  `Algebra.isPolynomialAlgebra_one_baseChange_field_iff`,
  `Algebra.UncountableAlgClosedExt`,
  `Algebra.not_countable_uncountableAlgClosedExt`,
  `Algebra.exists_uncountable_algClosed_field_extension`,
  `Algebra.exists_uncountable_algClosed_charZero_field_extension`.
- **Characteristic-zero normal affine curve characterization**:
  `Algebra.nonempty_algEquiv_polynomial_of_injective_polynomial`,
  `Algebra.isPolynomialAlgebra_one_of_injective_polynomial`,
  `Algebra.nonempty_algEquiv_polynomial_of_baseChange_injective_polynomial`.
- **Slice retractions, smoothness, and transcendence degree** (re-exporting
  `Algebra.FormallySmooth.of_retract` and `Algebra.Smooth.of_retract`):
  `Derivation.kerRetractionOfRatAlgebra`,
  `Derivation.kerRetraction`,
  `Derivation.exists_kerSubalgebra_retract_of_exists_apply_eq_one`,
  `Derivation.finiteType_kerSubalgebra_of_exists_apply_eq_one`,
  `Derivation.finiteType_kerSubalgebra_iff_of_exists_apply_eq_one`,
  `Derivation.finitePresentation_kerSubalgebra_of_exists_apply_eq_one`,
  `Derivation.formallySmooth_kerSubalgebra_of_exists_apply_eq_one`,
  `Derivation.smooth_kerSubalgebra_of_exists_apply_eq_one`,
  `Derivation.smooth_kerSubalgebra_iff_of_exists_apply_eq_one`,
  `Derivation.trdeg_kerSubalgebra_add_one_eq`,
  `Derivation.trdeg_kerSubalgebra_add_one`.
- **Nontrivial witnesses and hypothesis-sharpness counterexamples over $\mathbb{Q}$**:
  `Algebra.exists_nontrivial_uncountable_planeFormDescent_witness_rat`,
  `Algebra.exists_nontrivial_injective_polynomial_curve_witness_rat`,
  `Algebra.exists_nontrivial_cuspidal_curve_sharpness_rat`,
  `Derivation.exists_nontrivial_slice_smooth_kerSubalgebra_witness_rat`.

## References

* Utsav Choudhury, Biman Roy, *$\mathbb{A}^1$-connected components and characterisation of
  $\mathbb{A}^2$*, arXiv:2112.13089 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct Polynomial

/-! ### 1. Spreading out, Zariski specialization, and arbitrary-field form descent -/

namespace Algebra

section SpreadingOut

/-- **Spreading out for polynomial trivializations**: over a field `K`, if `B` is a finitely
generated commutative `K`-algebra, `L` is any commutative `K`-algebra, and
`e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin n) L`, then there exists a finitely generated `K`-subalgebra
`R : Subalgebra K L` (`Algebra.FiniteType K R`) such that
`Nonempty (R ⊗[K] B ≃ₐ[R] MvPolynomial (Fin n) R)`. -/
theorem exists_finiteType_subalgebra_algEquiv_mvPolynomial
    {K L B : Type*} [Field K] [CommRing L] [Algebra K L] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {n : ℕ} (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin n) L) :
    ∃ R : Subalgebra K L,
      Algebra.FiniteType K R ∧ Nonempty (R ⊗[K] B ≃ₐ[R] MvPolynomial (Fin n) R) := by
  classical
  obtain ⟨S_B, hS_B⟩ := Algebra.FiniteType.out (R := K) (A := B)
  choose k cX bX hx using fun i : Fin n ↦
    TensorProduct.exists_sum_tmul_eq (e.symm (MvPolynomial.X i))
  let T : Finset L :=
    ((Finset.univ : Finset (Fin n)).biUnion fun i ↦ Finset.univ.image (cX i)) ∪
      (S_B.biUnion fun b ↦ (e (1 ⊗ₜ[K] b)).support.image fun d ↦ (e (1 ⊗ₜ[K] b)).coeff d)
  let R : Subalgebra K L := Algebra.adjoin K (T : Set L)
  have hR_ft : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite T.finite_toSet
  have hT_R : ∀ c ∈ T, c ∈ R := fun c hc ↦ Algebra.subset_adjoin hc
  have hcoeff_R : ∀ (b : B) (d : Fin n →₀ ℕ), (e (1 ⊗ₜ[K] b)).coeff d ∈ R := by
    let B₁ : Subalgebra K B :=
      { carrier := {b | ∀ d : Fin n →₀ ℕ, (e (1 ⊗ₜ[K] b)).coeff d ∈ R}
        mul_mem' := fun {b₁ b₂} h₁ h₂ d ↦ by
          have htmul : (1 : L) ⊗ₜ[K] (b₁ * b₂) = (1 ⊗ₜ[K] b₁) * (1 ⊗ₜ[K] b₂) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          rw [htmul, map_mul, MvPolynomial.coeff_mul]
          exact R.toSubring.sum_mem fun x _ ↦ R.mul_mem (h₁ x.1) (h₂ x.2)
        one_mem' := fun d ↦ by
          have h1 : (1 : L) ⊗ₜ[K] (1 : B) = 1 := rfl
          rw [h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · exact R.one_mem
          · exact R.zero_mem
        add_mem' := fun {b₁ b₂} h₁ h₂ d ↦ by
          rw [TensorProduct.tmul_add, map_add, ← MvPolynomial.lcoeff_apply, map_add,
            MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
          exact R.add_mem (h₁ d) (h₂ d)
        zero_mem' := fun d ↦ by
          rw [TensorProduct.tmul_zero, map_zero, ← MvPolynomial.lcoeff_apply, map_zero]
          exact R.zero_mem
        algebraMap_mem' := fun r d ↦ by
          have hr : (1 : L) ⊗ₜ[K] algebraMap K B r =
              algebraMap L (L ⊗[K] B) (algebraMap K L r) := by
            rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
              ← Algebra.algebraMap_eq_smul_one]
            rfl
          rw [hr, e.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
          split_ifs
          · exact R.algebraMap_mem r
          · exact R.zero_mem }
    have hle : (⊤ : Subalgebra K B) ≤ B₁ := by
      rw [← hS_B]
      refine Algebra.adjoin_le fun b hb d ↦ ?_
      by_cases hd : d ∈ (e (1 ⊗ₜ[K] b)).support
      · apply hT_R
        simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
        exact Or.inr ⟨b, hb, d, hd, rfl⟩
      · rw [MvPolynomial.notMem_support_iff.mp hd]
        exact R.zero_mem
    exact fun b d ↦ hle trivial d
  let liftPoly (p : MvPolynomial (Fin n) L) (hp : ∀ d, p.coeff d ∈ R) : MvPolynomial (Fin n) R :=
    ∑ d ∈ p.support, MvPolynomial.monomial d (⟨p.coeff d, hp d⟩ : R)
  have hmap_liftPoly : ∀ (p : MvPolynomial (Fin n) L) (hp : ∀ d, p.coeff d ∈ R),
      MvPolynomial.map R.val.toRingHom (liftPoly p hp) = p := fun p hp ↦ by
    change MvPolynomial.map R.val.toRingHom
      (∑ d ∈ p.support, MvPolynomial.monomial d (⟨p.coeff d, hp d⟩ : R)) = p
    rw [map_sum]
    simp_rw [MvPolynomial.map_monomial]
    exact (MvPolynomial.as_sum p).symm
  have hmapR_inj : Function.Injective
      (MvPolynomial.map R.val.toRingHom : MvPolynomial (Fin n) R → MvPolynomial (Fin n) L) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  let fB : B →ₐ[K] MvPolynomial (Fin n) R :=
    { toFun := fun b ↦ liftPoly (e (1 ⊗ₜ[K] b)) (hcoeff_R b)
      map_one' := hmapR_inj (by rw [hmap_liftPoly, map_one]; exact map_one e)
      map_mul' := fun b₁ b₂ ↦ hmapR_inj (by
        rw [hmap_liftPoly, map_mul, hmap_liftPoly, hmap_liftPoly, ← map_mul]
        simp [Algebra.TensorProduct.tmul_mul_tmul])
      map_zero' := hmapR_inj (by
        rw [hmap_liftPoly, map_zero, TensorProduct.tmul_zero, map_zero])
      map_add' := fun b₁ b₂ ↦ hmapR_inj (by
        rw [hmap_liftPoly, map_add, hmap_liftPoly, hmap_liftPoly, ← map_add,
          TensorProduct.tmul_add])
      commutes' := fun r ↦ hmapR_inj (by
        rw [hmap_liftPoly]
        have hr : (1 : L) ⊗ₜ[K] algebraMap K B r =
            algebraMap L (L ⊗[K] B) (algebraMap K L r) := by
          rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
            ← Algebra.algebraMap_eq_smul_one]
          rfl
        rw [hr, e.commutes]
        ext d
        simp [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]) }
  let fwd : R ⊗[K] B →ₐ[R] MvPolynomial (Fin n) R :=
    Algebra.TensorProduct.lift (Algebra.ofId R _) fB (fun _ _ ↦ Commute.all _ _)
  let incRB : R ⊗[K] B →ₐ[K] L ⊗[K] B :=
    Algebra.TensorProduct.map R.val (AlgHom.id K B)
  have hincRB_inj : Function.Injective incRB := by
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
      R.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    intro w₁ w₂ h
    have hret : ∀ w : R ⊗[K] B, π.rTensor B (incRB w) = w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul r b =>
        change (π (R.val r)) ⊗ₜ[K] b = r ⊗ₜ[K] b
        have hr := LinearMap.congr_fun hπ r
        simpa using congrArg (· ⊗ₜ[K] b) hr
      | add x y hx hy => simp [map_add, hx, hy]
    rw [← hret w₁, ← hret w₂, h]
  have hfwd_compat : ∀ w : R ⊗[K] B,
      MvPolynomial.map R.val.toRingHom (fwd w) = e (incRB w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul r b =>
      change MvPolynomial.map R.val.toRingHom
        (MvPolynomial.C r * liftPoly (e (1 ⊗ₜ[K] b)) (hcoeff_R b)) = e ((r : L) ⊗ₜ[K] b)
      rw [map_mul, MvPolynomial.map_C, hmap_liftPoly]
      have htmul : (r : L) ⊗ₜ[K] b = algebraMap L (L ⊗[K] B) (r : L) * (1 ⊗ₜ[K] b) := by
        simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rw [htmul, map_mul, e.commutes, MvPolynomial.algebraMap_eq]
      rfl
  have hcX_R : ∀ (i : Fin n) (j : Fin (k i)), cX i j ∈ R := fun i j ↦ hT_R (cX i j) (by
    simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      true_and]
    exact Or.inl ⟨i, j, rfl⟩)
  let z : Fin n → R ⊗[K] B := fun i ↦ ∑ j : Fin (k i), (⟨cX i j, hcX_R i j⟩ : R) ⊗ₜ[K] bX i j
  let bwd : MvPolynomial (Fin n) R →ₐ[R] R ⊗[K] B := MvPolynomial.aeval z
  have hbwd_compat : ∀ p : MvPolynomial (Fin n) R,
      incRB (bwd p) = e.symm (MvPolynomial.map R.val.toRingHom p) := by
    let lhs : MvPolynomial (Fin n) R →ₐ[K] L ⊗[K] B := incRB.comp (bwd.restrictScalars K)
    let rhs : MvPolynomial (Fin n) R →ₐ[K] L ⊗[K] B :=
      (e.symm.toAlgHom.restrictScalars K).comp (MvPolynomial.mapAlgHom R.val)
    change ∀ p, lhs p = rhs p
    intro p
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext' ?_ fun i ↦ ?_) p
    · ext r
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq,
        lhs, rhs, AlgHom.restrictScalars_apply, bwd, MvPolynomial.aeval_C,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]
      have hr : incRB (algebraMap R (R ⊗[K] B) r) = algebraMap L (L ⊗[K] B) (r : L) := rfl
      rw [hr, ← MvPolynomial.algebraMap_eq]
      exact (e.symm.commutes (r : L)).symm
    · simp only [lhs, rhs, AlgHom.comp_apply, AlgHom.restrictScalars_apply, bwd,
        MvPolynomial.aeval_X, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, z, map_sum,
        AlgEquiv.coe_toAlgHom]
      rw [hx i]
      rfl
  refine ⟨R, hR_ft, ⟨AlgEquiv.ofAlgHom fwd bwd ?_ ?_⟩⟩
  · refine AlgHom.ext fun p ↦ hmapR_inj ?_
    change MvPolynomial.map R.val.toRingHom (fwd (bwd p)) = MvPolynomial.map R.val.toRingHom p
    rw [hfwd_compat, hbwd_compat, AlgEquiv.apply_symm_apply]
  · refine AlgHom.ext fun w ↦ hincRB_inj ?_
    change incRB (bwd (fwd w)) = incRB w
    rw [hbwd_compat, hfwd_compat, AlgEquiv.symm_apply_apply]

/-- **Spreading out over an arbitrary field extension**: over a field `K`, for any field extension
`L / K` and any commutative `K`-algebra `B` with `e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin n) L`, `B`
is automatically finitely generated over `K` and there exists a finitely generated `K`-subalgebra
`R : Subalgebra K L` such that `Nonempty (R ⊗[K] B ≃ₐ[R] MvPolynomial (Fin n) R)`. -/
theorem exists_finiteType_subalgebra_algEquiv_mvPolynomial_of_field
    {K L B : Type*} [Field K] [Field L] [Algebra K L] [CommRing B] [Algebra K B]
    {n : ℕ} (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin n) L) :
    ∃ R : Subalgebra K L,
      Algebra.FiniteType K R ∧ Nonempty (R ⊗[K] B ≃ₐ[R] MvPolynomial (Fin n) R) := by
  have : Algebra.FiniteType L (L ⊗[K] B) :=
    Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType L (MvPolynomial (Fin n) L)) e.symm
  have : Algebra.FiniteType K B :=
    Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat L
  exact exists_finiteType_subalgebra_algEquiv_mvPolynomial e

/-- **Zariski specialization of $\mathbb{A}^n$-forms from arbitrary field extensions to the
algebraic closure** (arbitrary characteristic): if `K` is any field, `L / K` is any field extension,
and `L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin n) L`, then
`AlgebraicClosure K ⊗[K] B ≃ₐ[AlgebraicClosure K] MvPolynomial (Fin n) (AlgebraicClosure K)`. -/
theorem nonempty_algEquiv_mvPolynomial_algebraicClosure_of_baseChange_field
    {K L B : Type*} [Field K] [Field L] [Algebra K L] [CommRing B] [Algebra K B]
    {n : ℕ} (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin n) L) :
    Nonempty (AlgebraicClosure K ⊗[K] B ≃ₐ[AlgebraicClosure K]
      MvPolynomial (Fin n) (AlgebraicClosure K)) := by
  obtain ⟨R, _, ⟨eR⟩⟩ := exists_finiteType_subalgebra_algEquiv_mvPolynomial_of_field e
  obtain ⟨m, _⟩ := Ideal.exists_maximal R
  let E := R ⧸ m
  let _ : Field E := Ideal.Quotient.field m
  have : Algebra.FiniteType K E :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
  have : Module.Finite K E := finite_of_finite_type_of_isJacobsonRing K E
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  let ιE : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let φ : R →ₐ[K] AlgebraicClosure K := ιE.comp (Ideal.Quotient.mkₐ K m)
  let Kbar := AlgebraicClosure K
  let _ : Algebra R Kbar := φ.toRingHom.toAlgebra
  have : IsScalarTower K R Kbar := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  exact ⟨(Algebra.TensorProduct.cancelBaseChange K R Kbar Kbar B).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : Kbar ≃ₐ[Kbar] Kbar) eR).trans
      (MvPolynomial.algebraTensorAlgEquiv R Kbar))⟩

end SpreadingOut

end Algebra

namespace MvPolynomial.PlaneFormDescent

/-- **Kambayashi's Theorem over arbitrary field extensions**: over a field `K` of characteristic
zero, if `L` is any field extension of `K` (not necessarily algebraic or finitely generated) and
`B` is a commutative `K`-algebra with `L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L`, then
`Nonempty (B ≃ₐ[K] MvPolynomial (Fin 2) K)`. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_field
    {K L B : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing B] [Algebra K B]
    (e : L ⊗[K] B ≃ₐ[L] MvPolynomial (Fin 2) L) :
    Nonempty (B ≃ₐ[K] MvPolynomial (Fin 2) K) := by
  obtain ⟨eKbar⟩ := Algebra.nonempty_algEquiv_mvPolynomial_algebraicClosure_of_baseChange_field e
  exact nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_algebraicClosure eKbar

end MvPolynomial.PlaneFormDescent

namespace Algebra

section ArbitraryFieldDescent

/-- **Arbitrary-field descent for `Algebra.IsPolynomialAlgebra` in dimension two**: over a field `K`
of characteristic zero, if `L / K` is any field extension and `IsPolynomialAlgebra L 2 (L ⊗[K] B)`,
then `IsPolynomialAlgebra K 2 B`. -/
theorem isPolynomialAlgebra_two_of_baseChange_field
    {K L B : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing B] [Algebra K B]
    (h : IsPolynomialAlgebra L 2 (L ⊗[K] B)) :
    IsPolynomialAlgebra K 2 B := by
  rw [isPolynomialAlgebra_iff] at h ⊢
  obtain ⟨e⟩ := h
  exact MvPolynomial.PlaneFormDescent.nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_field e

/-- Over a characteristic-zero field `K` and any field extension `L / K`, `L ⊗[K] B` is a bivariate
polynomial algebra over `L` if and only if `B` is a bivariate polynomial algebra over `K`. -/
theorem isPolynomialAlgebra_two_baseChange_field_iff
    {K L B : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing B] [Algebra K B] :
    IsPolynomialAlgebra L 2 (L ⊗[K] B) ↔ IsPolynomialAlgebra K 2 B :=
  ⟨isPolynomialAlgebra_two_of_baseChange_field, fun h ↦ h.baseChange L⟩

private noncomputable def polyEquivMvPolynomialFinOne (R : Type*) [CommSemiring R] :
    Polynomial R ≃ₐ[R] MvPolynomial (Fin 1) R :=
  (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm

/-- **Arbitrary-field descent for $\mathbb{A}^1$-forms**: over a field `K` of characteristic zero,
if `L` is any field extension of `K` and `B` is a commutative `K`-algebra with
`L ⊗[K] B ≃ₐ[L] Polynomial L`, then `Nonempty (B ≃ₐ[K] Polynomial K)`. -/
theorem nonempty_algEquiv_polynomial_of_baseChange_field
    {K L B : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing B] [Algebra K B]
    (e : L ⊗[K] B ≃ₐ[L] Polynomial L) :
    Nonempty (B ≃ₐ[K] Polynomial K) := by
  obtain ⟨eKbar⟩ := nonempty_algEquiv_mvPolynomial_algebraicClosure_of_baseChange_field
    (e.trans (polyEquivMvPolynomialFinOne L))
  exact nonempty_algEquiv_polynomial_of_algebraicClosure
    (eKbar.trans (polyEquivMvPolynomialFinOne (AlgebraicClosure K)).symm)

/-- **Arbitrary-field descent for `Algebra.IsPolynomialAlgebra` in dimension one**: over a field `K`
of characteristic zero, if `L / K` is any field extension and `IsPolynomialAlgebra L 1 (L ⊗[K] B)`,
then `IsPolynomialAlgebra K 1 B`. -/
theorem isPolynomialAlgebra_one_of_baseChange_field
    {K L B : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing B] [Algebra K B]
    (h : IsPolynomialAlgebra L 1 (L ⊗[K] B)) :
    IsPolynomialAlgebra K 1 B := by
  rw [isPolynomialAlgebra_iff] at h ⊢
  obtain ⟨e⟩ := h
  obtain ⟨eK⟩ := nonempty_algEquiv_polynomial_of_baseChange_field
    (e.trans (polyEquivMvPolynomialFinOne L).symm)
  exact ⟨eK.trans (polyEquivMvPolynomialFinOne K)⟩

/-- Over a characteristic-zero field `K` and any field extension `L / K`, `L ⊗[K] B` is a univariate
polynomial algebra over `L` if and only if `B` is a univariate polynomial algebra over `K`. -/
theorem isPolynomialAlgebra_one_baseChange_field_iff
    {K L B : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing B] [Algebra K B] :
    IsPolynomialAlgebra L 1 (L ⊗[K] B) ↔ IsPolynomialAlgebra K 1 B :=
  ⟨isPolynomialAlgebra_one_of_baseChange_field, fun h ↦ h.baseChange L⟩

end ArbitraryFieldDescent

section UncountableAlgClosedExt

universe u

/-- Explicit universe-preserving uncountable algebraically closed field extension of any field
`K : Type u`, constructed as the algebraic closure of the rational function field over `K` in
`ULift.{u} (Set ℕ)`-many indeterminates. -/
@[expose] noncomputable def UncountableAlgClosedExt (K : Type u) [Field K] : Type u :=
  AlgebraicClosure (FractionRing (MvPolynomial (ULift.{u} (Set ℕ)) K))

/-- Field structure on `Algebra.UncountableAlgClosedExt K`. -/
noncomputable instance instFieldUncountableAlgClosedExt (K : Type u) [Field K] :
    Field (UncountableAlgClosedExt K) :=
  inferInstanceAs (Field (AlgebraicClosure (FractionRing (MvPolynomial (ULift.{u} (Set ℕ)) K))))

/-- Canonical `K`-algebra structure on `Algebra.UncountableAlgClosedExt K`. -/
noncomputable instance instAlgebraUncountableAlgClosedExt (K : Type u) [Field K] :
    Algebra K (UncountableAlgClosedExt K) :=
  inferInstanceAs (Algebra K (AlgebraicClosure (FractionRing (MvPolynomial (ULift.{u} (Set ℕ)) K))))

/-- `Algebra.UncountableAlgClosedExt K` is algebraically closed. -/
instance instIsAlgClosedUncountableAlgClosedExt (K : Type u) [Field K] :
    IsAlgClosed (UncountableAlgClosedExt K) :=
  inferInstanceAs
    (IsAlgClosed (AlgebraicClosure (FractionRing (MvPolynomial (ULift.{u} (Set ℕ)) K))))

/-- `Algebra.UncountableAlgClosedExt K` inherits characteristic zero from `K`. -/
instance instCharZeroUncountableAlgClosedExt (K : Type u) [Field K] [CharZero K] :
    CharZero (UncountableAlgClosedExt K) :=
  charZero_of_injective_algebraMap (algebraMap K (UncountableAlgClosedExt K)).injective

/-- `Algebra.UncountableAlgClosedExt K` inherits characteristic `p` from `K`. -/
instance instCharPUncountableAlgClosedExt (K : Type u) [Field K] {p : ℕ} [CharP K p] :
    CharP (UncountableAlgClosedExt K) p :=
  charP_of_injective_algebraMap (algebraMap K (UncountableAlgClosedExt K)).injective p

/-- `Algebra.UncountableAlgClosedExt K` is uncountable. -/
instance instUncountableUncountableAlgClosedExt (K : Type u) [Field K] :
    Uncountable (UncountableAlgClosedExt K) := by
  let P := MvPolynomial (ULift.{u} (Set ℕ)) K
  let F := FractionRing P
  let L := AlgebraicClosure F
  let ι : Set ℕ → L := fun s ↦ algebraMap F L (algebraMap P F (MvPolynomial.X (ULift.up s)))
  have hι : Function.Injective ι :=
    (algebraMap F L).injective.comp
      ((IsFractionRing.injective P F).comp (MvPolynomial.X_injective.comp ULift.up_injective))
  have : Uncountable (Set ℕ) :=
    ⟨fun _ ↦ let ⟨f, hf⟩ := exists_surjective_nat (Set ℕ); Function.cantor_surjective f hf⟩
  exact Function.Injective.uncountable hι

/-- `Algebra.UncountableAlgClosedExt K` is not countable. -/
theorem not_countable_uncountableAlgClosedExt (K : Type u) [Field K] :
    ¬ Countable (UncountableAlgClosedExt K) :=
  not_countable

/-- **Universe-preserving uncountable algebraically closed field extension**: every field
`K : Type u` admits an uncountable algebraically closed field extension `L : Type u` in the same
universe. -/
theorem exists_uncountable_algClosed_field_extension (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), IsAlgClosed L ∧ ¬ Countable L :=
  ⟨UncountableAlgClosedExt K, inferInstance, inferInstance, inferInstance,
    not_countable_uncountableAlgClosedExt K⟩

/-- **Universe-preserving uncountable algebraically closed characteristic-zero field extension**:
every characteristic-zero field `K : Type u` admits an uncountable algebraically closed
characteristic-zero field extension `L : Type u` in the same universe. -/
theorem exists_uncountable_algClosed_charZero_field_extension (K : Type u) [Field K] [CharZero K] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), IsAlgClosed L ∧ CharZero L ∧ ¬ Countable L :=
  ⟨UncountableAlgClosedExt K, inferInstance, inferInstance, inferInstance, inferInstance,
    not_countable_uncountableAlgClosedExt K⟩

end UncountableAlgClosedExt

/-! ### 2. Characteristic-zero normal affine curves in $\mathbb{A}^1$ -/

section SmoothCurveCharacterization

/-- **Characteristic-zero smooth/normal affine curve characterization**: let `K` be a field of
characteristic zero and `A` an integrally closed integral domain over `K`. If `φ : A →ₐ[K] K[X]` is
an injective `K`-algebra homomorphism admitting an element `a : A` with `1 ≤ (φ a).natDegree`, then
`Nonempty (A ≃ₐ[K] Polynomial K)`. -/
theorem nonempty_algEquiv_polynomial_of_injective_polynomial
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra K A] (φ : A →ₐ[K] Polynomial K) (hφ : Function.Injective φ)
    (hdeg : ∃ a : A, 1 ≤ (φ a).natDegree) :
    Nonempty (A ≃ₐ[K] Polynomial K) := by
  obtain ⟨a, ha_deg⟩ := hdeg
  let j : A →ₐ[K] RatFunc K := (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)).comp φ
  have hj_inj : Function.Injective j :=
    (IsFractionRing.injective (Polynomial K) (RatFunc K)).comp hφ
  let ψ : FractionRing A →ₐ[K] RatFunc K := IsFractionRing.liftAlgHom (K := FractionRing A) hj_inj
  let K₀ : IntermediateField K (RatFunc K) := ψ.fieldRange
  have hψ_alg : ∀ b : A, ψ (algebraMap A (FractionRing A) b) =
      algebraMap (Polynomial K) (RatFunc K) (φ b) := fun b ↦
    IsFractionRing.lift_algebraMap hj_inj b
  have hφa_mem : algebraMap (Polynomial K) (RatFunc K) (φ a) ∈ K₀ :=
    ⟨algebraMap A (FractionRing A) a, hψ_alg a⟩
  obtain ⟨w, hw_pos, hw_mem, hw_gen⟩ :=
    Polynomial.PlaneFibration.exists_poly_generator_of_intermediateField_ratFunc K₀
      (by omega : 0 < (φ a).natDegree) hφa_mem
  obtain ⟨z_w, hzw⟩ := hw_mem
  change ψ z_w = algebraMap (Polynomial K) (RatFunc K) w at hzw
  have hφa_adjoin : φ a ∈ Algebra.adjoin K ({w} : Set (Polynomial K)) :=
    (hw_gen (φ a)).mp hφa_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hφa_adjoin
  obtain ⟨q, hq_aeval⟩ := hφa_adjoin
  have hq_comp : q.comp w = φ a := by
    rw [Polynomial.comp_eq_aeval]
    exact hq_aeval
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra hq0
    have hq_deg0 : q.natDegree = 0 := by omega
    have hcomp0 : (q.comp w).natDegree = 0 := by
      rw [Polynomial.natDegree_comp, hq_deg0, zero_mul]
    rw [hq_comp] at hcomp0
    omega
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hq_pos; omega
  let lc : K := q.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  let q₁ : Polynomial K := Polynomial.C lc⁻¹ * q
  have hq₁_monic : q₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hq₁_deg : q₁.natDegree = q.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)
  let Q₁ : Polynomial A := q₁.map (algebraMap K A) - Polynomial.C (lc⁻¹ • a)
  have hQ₁_monic : Q₁.Monic := by
    have hmap_monic : (q₁.map (algebraMap K A)).Monic := hq₁_monic.map (algebraMap K A)
    have hmap_deg : (q₁.map (algebraMap K A)).natDegree = q.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K A).injective, hq₁_deg]
    have hlt : (Polynomial.C (lc⁻¹ • a)).degree < (q₁.map (algebraMap K A)).degree := by
      rw [Polynomial.degree_eq_natDegree hmap_monic.ne_zero, hmap_deg]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hq_pos)
    exact hmap_monic.sub_of_left hlt
  have hQ₁_eval : Polynomial.aeval z_w Q₁ = 0 := by
    apply ψ.injective
    change ψ (Polynomial.aeval z_w Q₁) = ψ 0
    rw [map_zero]
    have hmap_q₁ : ∀ p : Polynomial K,
        ψ (Polynomial.aeval z_w (p.map (algebraMap K A))) =
          algebraMap (Polynomial K) (RatFunc K) (p.comp w) := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [Polynomial.map_add, map_add, map_add, hp₁, hp₂, Polynomial.add_comp, map_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, map_mul, map_pow, hzw,
          ← IsScalarTower.algebraMap_apply K A (FractionRing A) c, ψ.commutes c,
          Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp,
          map_mul, map_pow, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) c]
    simp only [Q₁, map_sub, Polynomial.aeval_C, hmap_q₁, hψ_alg, map_smul]
    have hcomp_q₁ : q₁.comp w = lc⁻¹ • φ a := by
      dsimp only [q₁]
      rw [Polynomial.mul_comp, Polynomial.C_comp, hq_comp, Algebra.smul_def,
        Polynomial.algebraMap_eq]
    rw [hcomp_q₁, sub_self]
  have hz_int : IsIntegral A z_w := ⟨Q₁, hQ₁_monic, hQ₁_eval⟩
  obtain ⟨a_w, haw⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp ‹IsIntegrallyClosed A› hz_int
  have hφ_aw : φ a_w = w := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    rw [← hψ_alg a_w, haw, hzw]
  let g : Polynomial K →ₐ[K] A := Polynomial.aeval a_w
  have hφg : ∀ p : Polynomial K, φ (g p) = p.comp w := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, Polynomial.add_comp]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      simp only [g, Polynomial.aeval_C, Polynomial.aeval_X, AlgHom.commutes, hφ_aw,
        Polynomial.algebraMap_eq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
        Polynomial.X_comp]
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hcomp0 : p.comp w = 0 := by rw [← hφg p, hp, map_zero]
    by_contra hp0
    rcases eq_or_ne p.natDegree 0 with hp_deg0 | hp_deg_ne
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg0] at hp0 hcomp0
      rw [Polynomial.C_comp] at hcomp0
      exact hp0 hcomp0
    · have hpos_comp : 0 < (p.comp w).natDegree := by
        rw [Polynomial.natDegree_comp]
        exact Nat.mul_pos (Nat.pos_of_ne_zero hp_deg_ne) hw_pos
      rw [hcomp0, Polynomial.natDegree_zero] at hpos_comp
      exact lt_irrefl 0 hpos_comp
  have hg_surj : Function.Surjective g := fun b ↦ by
    have hφb_mem : algebraMap (Polynomial K) (RatFunc K) (φ b) ∈ K₀ :=
      ⟨algebraMap A (FractionRing A) b, hψ_alg b⟩
    have hφb_adj : φ b ∈ Algebra.adjoin K ({w} : Set (Polynomial K)) :=
      (hw_gen (φ b)).mp hφb_mem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hφb_adj
    obtain ⟨p, hp⟩ := hφb_adj
    refine ⟨p, hφ ?_⟩
    rw [hφg p, Polynomial.comp_eq_aeval]
    exact hp
  exact ⟨(AlgEquiv.ofBijective g ⟨hg_inj, hg_surj⟩).symm⟩

/-- `Algebra.IsPolynomialAlgebra` formulation of
`Algebra.nonempty_algEquiv_polynomial_of_injective_polynomial`. -/
theorem isPolynomialAlgebra_one_of_injective_polynomial
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra K A] (φ : A →ₐ[K] Polynomial K) (hφ : Function.Injective φ)
    (hdeg : ∃ a : A, 1 ≤ (φ a).natDegree) :
    IsPolynomialAlgebra K 1 A := by
  obtain ⟨e⟩ := nonempty_algEquiv_polynomial_of_injective_polynomial φ hφ hdeg
  exact ⟨e.trans (polyEquivMvPolynomialFinOne K)⟩

/-- **Base-change descent for normal affine subcurves of $\mathbb{A}^1$**: over a field `K` of
characteristic zero, if `L / K` is any field extension such that `L ⊗[K] A` is an integrally closed
integral domain admitting an injective `L`-algebra homomorphism `φ : L ⊗[K] A →ₐ[L] Polynomial L`
with `∃ x : L ⊗[K] A, 1 ≤ (φ x).natDegree`, then `Nonempty (A ≃ₐ[K] Polynomial K)`. -/
theorem nonempty_algEquiv_polynomial_of_baseChange_injective_polynomial
    {K L A : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [IsDomain (L ⊗[K] A)] [IsIntegrallyClosed (L ⊗[K] A)]
    (φ : L ⊗[K] A →ₐ[L] Polynomial L) (hφ : Function.Injective φ)
    (hdeg : ∃ x : L ⊗[K] A, 1 ≤ (φ x).natDegree) :
    Nonempty (A ≃ₐ[K] Polynomial K) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨eL⟩ := nonempty_algEquiv_polynomial_of_injective_polynomial φ hφ hdeg
  exact nonempty_algEquiv_polynomial_of_baseChange_field eL

end SmoothCurveCharacterization

end Algebra

/-! ### 3. Locally nilpotent derivation slice retractions, smoothness, and transcendence degree -/

namespace Derivation

section SliceRetractionRatAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]

/-- Explicit `R`-algebra retraction `A →ₐ[R] D.kerSubalgebra` attached to a locally nilpotent
`R`-derivation `D` on a `ℚ`-algebra `A` and a slice `s : A` (`D s = 1`), sending `s ↦ 0` via the
inverse of `Derivation.slicePolyAlgEquivOfRatAlgebra` followed by evaluation at `0`. -/
@[expose] noncomputable def kerRetractionOfRatAlgebra {D : Derivation R A A}
    (hD : D.IsLocallyNilpotent) {s : A} (hs : D s = 1) : A →ₐ[R] D.kerSubalgebra :=
  ((Polynomial.aeval (0 : D.kerSubalgebra)).comp
    (D.slicePolyAlgEquivOfRatAlgebra hD hs).symm.toAlgHom).restrictScalars R

theorem kerRetractionOfRatAlgebra_def {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) :
    D.kerRetractionOfRatAlgebra hD hs =
      ((Polynomial.aeval (0 : D.kerSubalgebra)).comp
        (D.slicePolyAlgEquivOfRatAlgebra hD hs).symm.toAlgHom).restrictScalars R :=
  rfl

@[simp, grind =]
theorem kerRetractionOfRatAlgebra_val {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) (c : D.kerSubalgebra) :
    D.kerRetractionOfRatAlgebra hD hs (c : A) = c := by
  have hsymm : (D.slicePolyAlgEquivOfRatAlgebra hD hs).symm (c : A) = Polynomial.C c :=
    (D.slicePolyAlgEquivOfRatAlgebra hD hs).injective (by simp)
  change Polynomial.aeval (0 : D.kerSubalgebra)
    ((D.slicePolyAlgEquivOfRatAlgebra hD hs).symm (c : A)) = c
  rw [hsymm, Polynomial.aeval_C]
  rfl

@[simp, grind =]
theorem kerRetractionOfRatAlgebra_comp_val {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) :
    (D.kerRetractionOfRatAlgebra hD hs).comp D.kerSubalgebra.val =
      AlgHom.id R D.kerSubalgebra :=
  AlgHom.ext (D.kerRetractionOfRatAlgebra_val hD hs)

@[simp, grind =]
theorem kerRetractionOfRatAlgebra_self {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) :
    D.kerRetractionOfRatAlgebra hD hs s = 0 := by
  change Polynomial.aeval (0 : D.kerSubalgebra)
    ((D.slicePolyAlgEquivOfRatAlgebra hD hs).symm s) = 0
  rw [D.slicePolyAlgEquivOfRatAlgebra_symm_self hD hs, Polynomial.aeval_X]

end SliceRetractionRatAlgebra

section SliceSmoothnessCharZeroField

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

/-- Explicit `K`-algebra retraction `A →ₐ[K] D.kerSubalgebra` attached to a locally nilpotent
`K`-derivation `D` over a characteristic-zero field `K` and a slice `s : A` (`D s = 1`). -/
@[expose] noncomputable def kerRetraction {D : Derivation K A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) : A →ₐ[K] D.kerSubalgebra :=
  ((Polynomial.aeval (0 : D.kerSubalgebra)).comp
    (D.slicePolyAlgEquiv hD hs).symm.toAlgHom).restrictScalars K

theorem kerRetraction_def {D : Derivation K A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) :
    D.kerRetraction hD hs =
      ((Polynomial.aeval (0 : D.kerSubalgebra)).comp
        (D.slicePolyAlgEquiv hD hs).symm.toAlgHom).restrictScalars K :=
  rfl

@[simp, grind =]
theorem kerRetraction_val {D : Derivation K A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) (c : D.kerSubalgebra) :
    D.kerRetraction hD hs (c : A) = c := by
  have hsymm : (D.slicePolyAlgEquiv hD hs).symm (c : A) = Polynomial.C c :=
    (D.slicePolyAlgEquiv hD hs).injective (by simp)
  change Polynomial.aeval (0 : D.kerSubalgebra) ((D.slicePolyAlgEquiv hD hs).symm (c : A)) = c
  rw [hsymm, Polynomial.aeval_C]
  rfl

@[simp, grind =]
theorem kerRetraction_comp_val {D : Derivation K A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) :
    (D.kerRetraction hD hs).comp D.kerSubalgebra.val = AlgHom.id K D.kerSubalgebra :=
  AlgHom.ext (D.kerRetraction_val hD hs)

@[simp, grind =]
theorem kerRetraction_self {D : Derivation K A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) :
    D.kerRetraction hD hs s = 0 := by
  change Polynomial.aeval (0 : D.kerSubalgebra) ((D.slicePolyAlgEquiv hD hs).symm s) = 0
  rw [D.slicePolyAlgEquiv_symm_self hD hs, Polynomial.aeval_X]

/-- Over a characteristic-zero field `K`, if a locally nilpotent `K`-derivation `D` on `A` admits a
slice (`∃ s : A, D s = 1`), then the inclusion `D.kerSubalgebra.val : D.kerSubalgebra →ₐ[K] A`
admits a `K`-algebra retraction `r : A →ₐ[K] D.kerSubalgebra` with
`r.comp D.kerSubalgebra.val = AlgHom.id K D.kerSubalgebra`. -/
theorem exists_kerSubalgebra_retract_of_exists_apply_eq_one {D : Derivation K A A}
    (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    ∃ r : A →ₐ[K] D.kerSubalgebra, r.comp D.kerSubalgebra.val = AlgHom.id K D.kerSubalgebra := by
  obtain ⟨s, hs⟩ := hs
  exact ⟨D.kerRetraction hD hs, D.kerRetraction_comp_val hD hs⟩

/-- Over a characteristic-zero field `K`, if `A` is a finitely generated `K`-algebra and `D` is a
locally nilpotent `K`-derivation on `A` admitting a slice (`∃ s : A, D s = 1`), then
`D.kerSubalgebra` is a finitely generated `K`-algebra. -/
theorem finiteType_kerSubalgebra_of_exists_apply_eq_one [Algebra.FiniteType K A]
    {D : Derivation K A A} (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    Algebra.FiniteType K D.kerSubalgebra := by
  obtain ⟨s, hs⟩ := hs
  exact Algebra.FiniteType.of_retract D.kerSubalgebra.val (D.kerRetraction hD hs)
    (D.kerRetraction_comp_val hD hs)

/-- Over a characteristic-zero field `K`, for a locally nilpotent `K`-derivation `D` admitting a
slice (`∃ s : A, D s = 1`), `D.kerSubalgebra` is of finite type over `K` if and only if `A` is of
finite type over `K`. -/
theorem finiteType_kerSubalgebra_iff_of_exists_apply_eq_one {D : Derivation K A A}
    (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    Algebra.FiniteType K D.kerSubalgebra ↔ Algebra.FiniteType K A := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ finiteType_kerSubalgebra_of_exists_apply_eq_one hD hs⟩
  obtain ⟨s, hs⟩ := hs
  have hft : Algebra.FiniteType K (Polynomial D.kerSubalgebra) :=
    Algebra.FiniteType.trans (R := K) (S := D.kerSubalgebra) (A := Polynomial D.kerSubalgebra)
      inferInstance inferInstance
  exact Algebra.FiniteType.equiv hft ((D.slicePolyAlgEquiv hD hs).restrictScalars K)

/-- Over a characteristic-zero field `K`, if `A` is finitely presented over `K` and `D` is a
locally nilpotent `K`-derivation on `A` admitting a slice (`∃ s : A, D s = 1`), then
`D.kerSubalgebra` is finitely presented over `K`. -/
theorem finitePresentation_kerSubalgebra_of_exists_apply_eq_one [Algebra.FinitePresentation K A]
    {D : Derivation K A A} (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    Algebra.FinitePresentation K D.kerSubalgebra := by
  obtain ⟨s, hs⟩ := hs
  exact Algebra.FinitePresentation.of_retract D.kerSubalgebra.val (D.kerRetraction hD hs)
    (D.kerRetraction_comp_val hD hs)

/-- Over a characteristic-zero field `K`, if `A` is formally smooth over `K` and `D` is a locally
nilpotent `K`-derivation on `A` admitting a slice (`∃ s : A, D s = 1`), then `D.kerSubalgebra` is
formally smooth over `K`. -/
theorem formallySmooth_kerSubalgebra_of_exists_apply_eq_one [Algebra.FormallySmooth K A]
    {D : Derivation K A A} (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    Algebra.FormallySmooth K D.kerSubalgebra := by
  obtain ⟨s, hs⟩ := hs
  exact Algebra.FormallySmooth.of_retract D.kerSubalgebra.val (D.kerRetraction hD hs)
    (D.kerRetraction_comp_val hD hs)

/-- Over a characteristic-zero field `K`, if `A` is a smooth `K`-algebra and `D` is a locally
nilpotent `K`-derivation on `A` admitting a slice (`∃ s : A, D s = 1`), then `D.kerSubalgebra` is a
smooth `K`-algebra. -/
theorem smooth_kerSubalgebra_of_exists_apply_eq_one [Algebra.Smooth K A]
    {D : Derivation K A A} (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    Algebra.Smooth K D.kerSubalgebra := by
  obtain ⟨s, hs⟩ := hs
  exact Algebra.Smooth.of_retract D.kerSubalgebra.val (D.kerRetraction hD hs)
    (D.kerRetraction_comp_val hD hs)

/-- Over a characteristic-zero field `K`, for a locally nilpotent `K`-derivation `D` admitting a
slice (`∃ s : A, D s = 1`), `D.kerSubalgebra` is smooth over `K` if and only if `A` is smooth over
`K`. -/
theorem smooth_kerSubalgebra_iff_of_exists_apply_eq_one {D : Derivation K A A}
    (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    Algebra.Smooth K D.kerSubalgebra ↔ Algebra.Smooth K A := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ smooth_kerSubalgebra_of_exists_apply_eq_one hD hs⟩
  obtain ⟨s, hs⟩ := hs
  have : Algebra.Smooth D.kerSubalgebra (Polynomial D.kerSubalgebra) := {}
  have : Algebra.Smooth K (Polynomial D.kerSubalgebra) :=
    Algebra.Smooth.comp K D.kerSubalgebra (Polynomial D.kerSubalgebra)
  exact Algebra.Smooth.of_equiv ((D.slicePolyAlgEquiv hD hs).restrictScalars K)

end SliceSmoothnessCharZeroField

section SliceTranscendenceDegree

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [IsDomain A] [Algebra K A]

private theorem trdeg_fractionRing_eq {R D : Type*} [Field R] [CommRing D] [IsDomain D]
    [Algebra R D] :
    Algebra.trdeg R (FractionRing D) = Algebra.trdeg R D := by
  have : FaithfulSMul R D := ⟨fun h ↦ by simpa [Algebra.smul_def] using h 1⟩
  have : Algebra.IsAlgebraic D (FractionRing D) := by
    refine ⟨fun q ↦ ?_⟩
    obtain ⟨c, d, hd_mem, rfl⟩ := IsFractionRing.div_surjective (A := D) q
    refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C c, ?_, ?_⟩
    · intro h0
      have hc1 := congrArg (fun p : Polynomial D ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc1
      exact nonZeroDivisors.ne_zero hd_mem hc1
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [mul_div_cancel₀ _ (fun h0 ↦ nonZeroDivisors.ne_zero hd_mem
        (IsFractionRing.injective D (FractionRing D) (h0.trans (map_zero _).symm))), sub_self]
  have h0 : Algebra.trdeg D (FractionRing D) = 0 := _root_.trdeg_eq_zero
  have hadd := _root_.trdeg_add_eq R D (A := FractionRing D)
  rw [h0, add_zero] at hadd
  exact hadd.symm

/-- **Transcendence-degree slice formula (domain form)**: over a characteristic-zero field `K`, if
`A` is an integral domain over `K` and `D : Derivation K A A` is a locally nilpotent `K`-derivation
admitting a slice (`∃ s : A, D s = 1`), then `Algebra.trdeg K D.kerSubalgebra + 1 =
Algebra.trdeg K A`. -/
theorem trdeg_kerSubalgebra_add_one_eq {D : Derivation K A A}
    (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    Algebra.trdeg K D.kerSubalgebra + 1 = Algebra.trdeg K A := by
  obtain ⟨s, hs⟩ := hs
  have : FaithfulSMul K D.kerSubalgebra := ⟨fun h ↦ by simpa [Algebra.smul_def] using h 1⟩
  have : FaithfulSMul D.kerSubalgebra A :=
    ⟨fun h ↦ Subtype.val_injective (by simpa [Algebra.smul_def] using h 1)⟩
  have hrel : Algebra.trdeg D.kerSubalgebra A = 1 := by
    rw [← (D.slicePolyAlgEquiv hD hs).trdeg_eq, Polynomial.trdeg_of_isDomain]
  rw [← hrel]
  exact _root_.trdeg_add_eq K D.kerSubalgebra (A := A)

/-- **Transcendence-degree slice formula (`FractionRing` form)**: over a characteristic-zero field
`K`, if `A` is an integral domain over `K` and `D : Derivation K A A` is a locally nilpotent
`K`-derivation admitting a slice (`∃ s : A, D s = 1`), then
`Algebra.trdeg K (FractionRing D.kerSubalgebra) + 1 = Algebra.trdeg K (FractionRing A)`. -/
theorem trdeg_kerSubalgebra_add_one {D : Derivation K A A}
    (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    Algebra.trdeg K (FractionRing D.kerSubalgebra) + 1 = Algebra.trdeg K (FractionRing A) := by
  rw [trdeg_fractionRing_eq, trdeg_fractionRing_eq]
  exact D.trdeg_kerSubalgebra_add_one_eq hD hs

end SliceTranscendenceDegree

end Derivation

/-! ### 4. Nontrivial witnesses and hypothesis-sharpness counterexamples over $\mathbb{Q}$ -/

namespace Algebra

/-- **Nontrivial witness over $\mathbb{Q}$ for uncountable field descent of $\mathbb{A}^2$-forms**:
there exist an uncountable algebraically closed characteristic-zero extension `L` of the countable
field `ℚ` and a nontrivial `ℚ`-algebra `B` admitting an `L`-plane isomorphism
`L ⊗[ℚ] B ≃ₐ[L] MvPolynomial (Fin 2) L` whose descent yields
`Nonempty (B ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ)`. -/
theorem exists_nontrivial_uncountable_planeFormDescent_witness_rat :
    Countable ℚ ∧
      ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (B : Type) (_ : CommRing B) (_ : Algebra ℚ B)
        (_ : Nontrivial B),
        IsAlgClosed L ∧ CharZero L ∧ ¬ Countable L ∧
          Nonempty (L ⊗[ℚ] B ≃ₐ[L] MvPolynomial (Fin 2) L) ∧
          Nonempty (B ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ) := by
  let L := UncountableAlgClosedExt ℚ
  let B := MvPolynomial (Fin 2) ℚ
  let eL : L ⊗[ℚ] B ≃ₐ[L] MvPolynomial (Fin 2) L :=
    MvPolynomial.algebraTensorAlgEquiv ℚ L
  exact ⟨inferInstance, L, inferInstance, inferInstance, B, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, not_countable_uncountableAlgClosedExt ℚ, ⟨eL⟩,
    MvPolynomial.PlaneFormDescent.nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_field eL⟩

/-- **Nontrivial witness over $\mathbb{Q}$ for normal affine subcurves of $\mathbb{A}^1$**: the
non-surjective injective `ℚ`-algebra endomorphism `X ↦ X ^ 2 + 1` on `Polynomial ℚ` satisfies all
hypotheses of `Algebra.nonempty_algEquiv_polynomial_of_injective_polynomial`. -/
theorem exists_nontrivial_injective_polynomial_curve_witness_rat :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsIntegrallyClosed A) (_ : Algebra ℚ A)
      (φ : A →ₐ[ℚ] Polynomial ℚ),
      Function.Injective φ ∧ ¬ Function.Surjective φ ∧ (∃ a : A, 1 ≤ (φ a).natDegree) ∧
        Nonempty (A ≃ₐ[ℚ] Polynomial ℚ) := by
  let φ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval (Polynomial.X ^ 2 + 1)
  have hdeg_base : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
  have hφ_eq : ∀ p : Polynomial ℚ, φ p = p.comp (Polynomial.X ^ 2 + 1) := fun p ↦
    (Polynomial.comp_eq_aeval (p := p) (q := Polynomial.X ^ 2 + 1)).symm
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hφ_eq] at hp
    by_contra hp0
    rcases eq_or_ne p.natDegree 0 with h0 | hne
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hp0 hp
      rw [Polynomial.C_comp] at hp
      exact hp0 hp
    · have hpos : 0 < (p.comp (Polynomial.X ^ 2 + 1)).natDegree := by
        rw [Polynomial.natDegree_comp, hdeg_base]
        exact Nat.mul_pos (Nat.pos_of_ne_zero hne) (by decide)
      rw [hp, Polynomial.natDegree_zero] at hpos
      exact lt_irrefl 0 hpos
  have hφ_not_surj : ¬ Function.Surjective φ := by
    intro hsurj
    obtain ⟨p, hp⟩ := hsurj Polynomial.X
    have hd := congrArg Polynomial.natDegree hp
    rw [hφ_eq, Polynomial.natDegree_comp, hdeg_base, Polynomial.natDegree_X] at hd
    omega
  have hφX_deg : 1 ≤ (φ Polynomial.X).natDegree := by
    rw [show φ Polynomial.X = Polynomial.X ^ 2 + 1 by simp [φ]]
    omega
  exact ⟨Polynomial ℚ, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ_inj,
    hφ_not_surj, ⟨Polynomial.X, hφX_deg⟩,
    nonempty_algEquiv_polynomial_of_injective_polynomial φ hφ_inj ⟨Polynomial.X, hφX_deg⟩⟩

/-- **Hypothesis-sharpness counterexample over $\mathbb{Q}$ (`IsIntegrallyClosed` cannot be
dropped)**: the cuspidal subalgebra `ℚ[X^2, X^3] ⊆ ℚ[X]` is a nontrivial integral domain over `ℚ`
admitting a non-constant injective `ℚ`-algebra homomorphism into `Polynomial ℚ`, yet it is not
integrally closed and is not isomorphic over `ℚ` to `Polynomial ℚ`. -/
theorem exists_nontrivial_cuspidal_curve_sharpness_rat :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ℚ A) (φ : A →ₐ[ℚ] Polynomial ℚ),
      Function.Injective φ ∧ (∃ a : A, 1 ≤ (φ a).natDegree) ∧ ¬ IsIntegrallyClosed A ∧
        ¬ Nonempty (A ≃ₐ[ℚ] Polynomial ℚ) := by
  let A := Algebra.adjoin ℚ ({(Polynomial.X : Polynomial ℚ) ^ 2, Polynomial.X ^ 3} :
    Set (Polynomial ℚ))
  let S₁ : Subalgebra ℚ (Polynomial ℚ) :=
    { carrier := {p : Polynomial ℚ | p.coeff 1 = 0}
      mul_mem' := fun {p q} hp hq ↦ by
        change (p * q).coeff 1 = 0
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp [show p.coeff 1 = 0 from hp, show q.coeff 1 = 0 from hq]
      one_mem' := by change (1 : Polynomial ℚ).coeff 1 = 0; simp [Polynomial.coeff_one]
      add_mem' := fun {p q} hp hq ↦ by simp [show p.coeff 1 = 0 from hp, show q.coeff 1 = 0 from hq]
      zero_mem' := by simp
      algebraMap_mem' := fun r ↦ by simp [Polynomial.algebraMap_eq] }
  have hA_le : A ≤ S₁ := Algebra.adjoin_le (by
    rintro p (rfl | rfl)
    · change ((Polynomial.X : Polynomial ℚ) ^ 2).coeff 1 = 0
      simp
    · change ((Polynomial.X : Polynomial ℚ) ^ 3).coeff 1 = 0
      simp)
  have hcoeff1 : ∀ x : A, (x : Polynomial ℚ).coeff 1 = 0 := fun x ↦ hA_le x.property
  let u₂ : A := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (Or.inl rfl)⟩
  let u₃ : A := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (Or.inr rfl)⟩
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) (congrArg Subtype.val h)
    simp [u₂] at hc
  have hdeg_u₂ : 1 ≤ (A.val u₂).natDegree := by
    change 1 ≤ ((Polynomial.X : Polynomial ℚ) ^ 2).natDegree
    simp
  have hnot_ic : ¬ IsIntegrallyClosed A := by
    intro hic
    have hu₂_map_ne : algebraMap A (FractionRing A) u₂ ≠ 0 := fun h0 ↦
      hu₂_ne (IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm))
    let z : FractionRing A :=
      algebraMap A (FractionRing A) u₃ / algebraMap A (FractionRing A) u₂
    have hz_sq : z ^ 2 = algebraMap A (FractionRing A) u₂ := by
      dsimp only [z]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hu₂_map_ne), ← map_pow, ← map_pow, ← map_mul]
      congr 1
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, u₂, u₃]
      ring
    have hz_int : IsIntegral A z := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C u₂, Polynomial.monic_X_pow_sub_C u₂ (by decide), ?_⟩
      simp [hz_sq]
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp hic hz_int
    have hy_eq : y * u₂ = u₃ := by
      apply IsFractionRing.injective A (FractionRing A)
      rw [map_mul, hy]
      exact div_mul_cancel₀ _ hu₂_map_ne
    have hy_poly : (y : Polynomial ℚ) * Polynomial.X ^ 2 = Polynomial.X ^ 3 :=
      congrArg Subtype.val hy_eq
    have hc3 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 3) hy_poly
    have hcoeff_mul : ((y : Polynomial ℚ) * Polynomial.X ^ 2).coeff 3 =
        (y : Polynomial ℚ).coeff 1 := by
      simpa using Polynomial.coeff_mul_X_pow (y : Polynomial ℚ) 2 1
    rw [hcoeff_mul, hcoeff1 y] at hc3
    simp at hc3
  have hnot_iso : ¬ Nonempty (A ≃ₐ[ℚ] Polynomial ℚ) := by
    rintro ⟨e⟩
    have : UniqueFactorizationMonoid A :=
      MulEquiv.uniqueFactorizationMonoid e.symm.toMulEquiv inferInstance
    exact hnot_ic inferInstance
  exact ⟨A, inferInstance, inferInstance, inferInstance, A.val, Subtype.val_injective,
    ⟨u₂, hdeg_u₂⟩, hnot_ic, hnot_iso⟩

end Algebra

namespace Derivation

/-- **Nontrivial witness over $\mathbb{Q}$ for slice smoothness, finite generation, retraction, and
transcendence degree**: on `MvPolynomial (Fin 3) ℚ`, the partial derivative `∂ / ∂ X_2` is locally
nilpotent with slice `X_2`, and its kernel subalgebra is nontrivial, finitely generated over `ℚ`,
smooth over `ℚ`, a `ℚ`-algebra retract of `MvPolynomial (Fin 3) ℚ`, and has transcendence degree
satisfying `trdeg ℚ (Frac (ker D)) + 1 = trdeg ℚ (Frac (MvPolynomial (Fin 3) ℚ))`. -/
theorem exists_nontrivial_slice_smooth_kerSubalgebra_witness_rat :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ℚ A) (_ : Algebra.Smooth ℚ A)
      (D : Derivation ℚ A A),
      D.IsLocallyNilpotent ∧ (∃ s : A, D s = 1) ∧ Nontrivial D.kerSubalgebra ∧
        Algebra.FiniteType ℚ D.kerSubalgebra ∧ Algebra.Smooth ℚ D.kerSubalgebra ∧
        (∃ r : A →ₐ[ℚ] D.kerSubalgebra, r.comp D.kerSubalgebra.val = AlgHom.id ℚ D.kerSubalgebra) ∧
        Algebra.trdeg ℚ (FractionRing D.kerSubalgebra) + 1 = Algebra.trdeg ℚ (FractionRing A) := by
  let A := MvPolynomial (Fin 3) ℚ
  let D : Derivation ℚ A A := MvPolynomial.pderiv (2 : Fin 3)
  have hD : D.IsLocallyNilpotent := isLocallyNilpotent_pderiv ℚ (2 : Fin 3)
  have hs : ∃ s : A, D s = 1 := ⟨MvPolynomial.X (2 : Fin 3), MvPolynomial.pderiv_X_self (2 : Fin 3)⟩
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, D, hD, hs, inferInstance,
    finiteType_kerSubalgebra_of_exists_apply_eq_one hD hs,
    smooth_kerSubalgebra_of_exists_apply_eq_one hD hs,
    exists_kerSubalgebra_retract_of_exists_apply_eq_one hD hs,
    trdeg_kerSubalgebra_add_one hD hs⟩

end Derivation
