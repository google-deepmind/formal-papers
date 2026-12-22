module

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# The Reduced Norm Polynomial of a Central Simple Algebra

For a finite-dimensional central simple `K`-algebra `A` of degree `d = TauCeti.Algebra.deg K A ≥ 1`
and any finite `K`-basis `b : Module.Basis ι K A`, splitting `A` over `SeparableClosure K` and
applying Skolem–Noether conjugation invariance + Galois descent produces a canonical homogeneous
polynomial `Algebra.reducedNormPoly K b : MvPolynomial ι K` of degree `d`. Under any
splitting `Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F` over any field extension `F / K`, its
base change to `MvPolynomial ι F` equals the determinant of the generic matrix
`∑ i : ι, MvPolynomial.X i • (Ψ (1 ⊗ₜ b i)).map MvPolynomial.C`.

## Main declarations

* `Algebra.reducedNormPoly`: the reduced norm polynomial in `MvPolynomial ι K` attached to
  a finite `K`-basis `b : Module.Basis ι K A` of a central simple `K`-algebra `A`.
* `Algebra.map_reducedNormPoly_eq_det`, `Algebra.reducedNormPoly_eq_of_map_eq_det`:
  universal splitting characterization and uniqueness via any splitting `Ψ` over any field
  extension `F / K`.
* `Algebra.isHomogeneous_reducedNormPoly`, `Algebra.reducedNormPoly_ne_zero`,
  `Algebra.reducedNormPoly_map_algEquiv`: homogeneity of degree `deg K A`, nonvanishing,
  and invariance under `K`-algebra isomorphisms.
* `Algebra.eval_reducedNormPoly`, `Algebra.eval_reducedNormPoly_sum`,
  `Algebra.aeval_reducedNormPoly_smul`, `Algebra.aeval_reducedNormPoly_one`,
  `Algebra.aeval_reducedNormPoly_mul_one`,
  `Algebra.aeval_reducedNormPoly_mem_ideal`: evaluation at `K`-points and `S`-points of
  commutative `K`-algebras, scaling law, unit normalization, and ideal preservation.
* `Algebra.reducedNormPoly_self`, `Algebra.reducedNormPoly_matrix_fin_two_rat`,
  `Algebra.reducedNormPoly_quaternion_real`: concrete witnesses on `K`,
  `Matrix (Fin 2) (Fin 2) ℚ`, and Hamilton's real quaternions `ℍ[ℝ]`.

## References

* Zhengheng Bao, Zinovy Reichstein, *A non-commutative Nullstellensatz*, arXiv:2108.03306 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Matrix MvPolynomial IntermediateField TauCeti.Algebra
open scoped TensorProduct _root_.Quaternion

namespace Algebra

section Construction

private noncomputable def sepClosureSplitting (K : Type*) [Field K] (A : Type*) [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    SeparableClosure K ⊗[K] A ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K A)) (Fin (deg K A)) (SeparableClosure K) :=
  Classical.choice (IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K
    (SeparableClosure K) A)

private noncomputable def extendSplitting {K L Ω A : Type*} [Field K] [Field L] [Algebra K L]
    [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Ring A] [Algebra K A] {n : ℕ}
    (Φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) : Ω ⊗[K] A ≃ₐ[Ω] Matrix (Fin n) (Fin n) Ω :=
  (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv K L A Ω).symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := Ω) (A₁ := Ω)) Φ).trans <|
      matrixBaseChangeAlgEquiv L Ω (Fin n)

private theorem extendSplitting_tmul_one {K L Ω A : Type*} [Field K] [Field L] [Algebra K L]
    [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Ring A] [Algebra K A] {n : ℕ}
    (Φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) (a : A) :
    extendSplitting (Ω := Ω) Φ (1 ⊗ₜ a) = (Φ (1 ⊗ₜ a)).map (algebraMap L Ω) := by
  simp only [extendSplitting, AlgEquiv.trans_apply,
    TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, matrixBaseChangeAlgEquiv_tmul, map_one, one_smul]

private theorem genericMatrix_map {L Ω ι : Type*} [CommRing L] [CommRing Ω] [Fintype ι] {n : ℕ}
    (f : L →+* Ω) (M : ι → Matrix (Fin n) (Fin n) L) :
    (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι L) •
        (M i).map (MvPolynomial.C (σ := ι))).map (MvPolynomial.map f) =
      ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι Ω) •
        ((M i).map f).map (MvPolynomial.C (σ := ι)) := by
  ext r s
  simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]

private theorem det_genericMatrix_algEquiv {E ι : Type*} [Field E] [Fintype ι] {n : ℕ}
    (ψ : Matrix (Fin n) (Fin n) E ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (M : ι → Matrix (Fin n) (Fin n) E) :
    (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
        (ψ (M i)).map (MvPolynomial.C (σ := ι))).det =
      (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
        (M i).map (MvPolynomial.C (σ := ι))).det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv E ψ
    let U : Matrix (Fin n) (Fin n) (MvPolynomial ι E) :=
      (u : Matrix (Fin n) (Fin n) E).map (MvPolynomial.C (σ := ι))
    let Uinv : Matrix (Fin n) (Fin n) (MvPolynomial ι E) :=
      (↑u⁻¹ : Matrix (Fin n) (Fin n) E).map (MvPolynomial.C (σ := ι))
    have hU : U * Uinv = 1 := by
      rw [← Matrix.map_mul, u.mul_inv, Matrix.map_one C (map_zero C) (map_one C)]
    have hconj :
        ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
            (ψ (M i)).map (MvPolynomial.C (σ := ι)) =
          U * (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
            (M i).map (MvPolynomial.C (σ := ι))) * Uinv := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hu (M i), Matrix.map_mul, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU,
      Matrix.det_one, one_mul]

private theorem det_genericMatrix_algEquiv_eq {E B ι : Type*} [Field E] [Ring B] [Algebra E B]
    [Fintype ι] {n : ℕ} (Φ₁ Φ₂ : B ≃ₐ[E] Matrix (Fin n) (Fin n) E) (z : ι → B) :
    (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
        (Φ₁ (z i)).map (MvPolynomial.C (σ := ι))).det =
      (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
        (Φ₂ (z i)).map (MvPolynomial.C (σ := ι))).det := by
  simpa using det_genericMatrix_algEquiv (Φ₂.symm.trans Φ₁) (fun i ↦ Φ₂ (z i))

private theorem exists_reducedNormPoly_of_isGalois {K E A ι : Type*} [Field K] [Field E]
    [Algebra K E] [IsGalois K E] [Ring A] [Algebra K A] [Fintype ι] {n : ℕ}
    (Φ : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (v : ι → A) :
    ∃ p : MvPolynomial ι K, p.map (algebraMap K E) =
      (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
        (Φ (1 ⊗ₜ v i)).map (MvPolynomial.C (σ := ι))).det := by
  classical
  set Q : MvPolynomial ι E :=
    (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
      (Φ (1 ⊗ₜ v i)).map (MvPolynomial.C (σ := ι))).det
  have hfixed : ∀ d : ι →₀ ℕ, Q.coeff d ∈ Set.range (algebraMap K E) := fun d ↦
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (Q.coeff d)).mpr fun σ ↦ by
      let σM := σ.toRingEquiv.mapMatrix (m := Fin n)
      let σT := Algebra.TensorProduct.congr σ.symm (AlgEquiv.refl (R := K) (A₁ := A))
      let ψ : Matrix (Fin n) (Fin n) E ≃ₐ[E] Matrix (Fin n) (Fin n) E :=
        AlgEquiv.ofCommutes
          (e := Φ.symm.toRingEquiv.trans (σT.toRingEquiv.trans (Φ.toRingEquiv.trans σM)))
          fun e ↦ by
            have h1 : Φ.symm (algebraMap E (Matrix (Fin n) (Fin n) E) e) = e ⊗ₜ[K] 1 := by
              rw [Φ.symm.commutes, Algebra.TensorProduct.algebraMap_apply,
                Algebra.algebraMap_self_apply]
            have h3 : Φ ((σ.symm e) ⊗ₜ[K] 1) =
                algebraMap E (Matrix (Fin n) (Fin n) E) (σ.symm e) := by
              rw [← Φ.commutes (σ.symm e), Algebra.TensorProduct.algebraMap_apply,
                Algebra.algebraMap_self_apply]
            change σM (Φ (σT (Φ.symm (algebraMap E _ e)))) = _
            rw [h1, show σT (e ⊗ₜ[K] 1) = (σ.symm e) ⊗ₜ[K] 1 by simp [σT], h3]
            ext r s
            simp only [σM, RingEquiv.mapMatrix_apply, Matrix.map_apply,
              Matrix.algebraMap_matrix_apply, AlgEquiv.coe_toRingEquiv]
            split_ifs <;> [exact σ.apply_symm_apply e; exact map_zero σ]
      have hψv : ∀ i : ι, ψ (Φ (1 ⊗ₜ v i)) = (Φ (1 ⊗ₜ v i)).map σ.toRingHom := fun i ↦ by
        change σM (Φ (σT (Φ.symm (Φ (1 ⊗ₜ v i))))) = _
        rw [Φ.symm_apply_apply, show σT (1 ⊗ₜ v i) = 1 ⊗ₜ v i by simp [σT]]; rfl
      have hQmap : Q.map σ.toRingHom = Q := by
        calc Q.map σ.toRingHom
            = ((∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
                (Φ (1 ⊗ₜ v i)).map (MvPolynomial.C (σ := ι))).map
                (MvPolynomial.map σ.toRingHom)).det :=
              (MvPolynomial.map σ.toRingHom).map_det _
          _ = (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
                ((Φ (1 ⊗ₜ v i)).map σ.toRingHom).map (MvPolynomial.C (σ := ι))).det := by
              rw [genericMatrix_map]
          _ = (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
                (ψ (Φ (1 ⊗ₜ v i))).map (MvPolynomial.C (σ := ι))).det := by
              simp_rw [hψv]
          _ = Q := det_genericMatrix_algEquiv ψ (fun i ↦ Φ (1 ⊗ₜ v i))
      simpa [MvPolynomial.coeff_map] using congrArg (fun p : MvPolynomial ι E ↦ p.coeff d) hQmap
  refine ⟨∑ d ∈ Q.support, MvPolynomial.monomial d (hfixed d).choose, ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.map_monomial, (hfixed d).choose_spec]

private theorem map_reducedNormPoly_of_tower {K L F Ω A ι : Type*} [Field K] [Field L]
    [Algebra K L] [Field F] [Algebra K F] [Field Ω] [Algebra K Ω] [Algebra L Ω] [Algebra F Ω]
    [IsScalarTower K L Ω] [IsScalarTower K F Ω] [Ring A] [Algebra K A] [Fintype ι] {n : ℕ}
    (Φ : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (v : ι → A) {p : MvPolynomial ι K}
    (hp : p.map (algebraMap K L) =
      (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι L) •
        (Φ (1 ⊗ₜ v i)).map (MvPolynomial.C (σ := ι))).det) :
    p.map (algebraMap K F) =
      (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι F) •
        (Ψ (1 ⊗ₜ v i)).map (MvPolynomial.C (σ := ι))).det := by
  have hΩeq := det_genericMatrix_algEquiv_eq (extendSplitting (Ω := Ω) Φ)
    (extendSplitting (Ω := Ω) Ψ) (fun i ↦ ((1 : Ω) ⊗ₜ[K] v i))
  simp_rw [extendSplitting_tmul_one] at hΩeq
  refine MvPolynomial.map_injective (algebraMap F Ω) (RingHom.injective _) ?_
  calc (p.map (algebraMap K F)).map (algebraMap F Ω)
      = (p.map (algebraMap K L)).map (algebraMap L Ω) := by
        rw [MvPolynomial.map_map, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq K L Ω,
          ← IsScalarTower.algebraMap_eq K F Ω]
    _ = ((∑ i : ι, (MvPolynomial.X i : MvPolynomial ι L) •
          (Φ (1 ⊗ₜ v i)).map (MvPolynomial.C (σ := ι))).map
          (MvPolynomial.map (algebraMap L Ω))).det := by
        rw [hp]
        exact (MvPolynomial.map (algebraMap L Ω)).map_det _
    _ = (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι Ω) •
          ((Φ (1 ⊗ₜ v i)).map (algebraMap L Ω)).map (MvPolynomial.C (σ := ι))).det := by
        rw [genericMatrix_map]
    _ = (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι Ω) •
          ((Ψ (1 ⊗ₜ v i)).map (algebraMap F Ω)).map (MvPolynomial.C (σ := ι))).det := hΩeq
    _ = ((∑ i : ι, (MvPolynomial.X i : MvPolynomial ι F) •
          (Ψ (1 ⊗ₜ v i)).map (MvPolynomial.C (σ := ι))).map
          (MvPolynomial.map (algebraMap F Ω))).det := by
        rw [genericMatrix_map]
    _ = ((∑ i : ι, (MvPolynomial.X i : MvPolynomial ι F) •
          (Ψ (1 ⊗ₜ v i)).map (MvPolynomial.C (σ := ι))).det).map (algebraMap F Ω) :=
        ((MvPolynomial.map (algebraMap F Ω)).map_det _).symm

variable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- **Reduced norm polynomial** $N_{A/K, b} \in K[X_i]_{i \in \iota}$ of a finite-dimensional
central simple `K`-algebra `A` with respect to a finite `K`-basis `b : Module.Basis ι K A`.

Under any splitting `Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F` over any field extension
`F / K`, its coefficient extension to `MvPolynomial ι F` equals the determinant of the generic
matrix `∑ i : ι, MvPolynomial.X i • (Ψ (1 ⊗ₜ b i)).map MvPolynomial.C`. -/
noncomputable def reducedNormPoly {ι : Type*} [Fintype ι] (b : Module.Basis ι K A) :
    MvPolynomial ι K :=
  (exists_reducedNormPoly_of_isGalois (sepClosureSplitting K A) b).choose

private theorem map_reducedNormPoly_sepClosure {ι : Type*} [Fintype ι] (b : Module.Basis ι K A) :
    (reducedNormPoly K b).map (algebraMap K (SeparableClosure K)) =
      (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι (SeparableClosure K)) •
        (sepClosureSplitting K A (1 ⊗ₜ b i)).map MvPolynomial.C).det :=
  (exists_reducedNormPoly_of_isGalois (sepClosureSplitting K A) b).choose_spec

/-- **Universal splitting characterization of `reducedNormPoly`.** For any field extension `F / K`
and any splitting `Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F`, the image of `reducedNormPoly K b`
in `MvPolynomial ι F` is the determinant of the generic matrix
`∑ i : ι, MvPolynomial.X i • (Ψ (1 ⊗ₜ b i)).map MvPolynomial.C`. -/
theorem map_reducedNormPoly_eq_det {ι F : Type*} [Fintype ι] [Field F] [Algebra K F] {n : ℕ}
    (Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F) (b : Module.Basis ι K A) :
    (reducedNormPoly K b).map (algebraMap K F) =
      (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι F) •
        (Ψ (1 ⊗ₜ b i)).map MvPolynomial.C).det := by
  have hn : deg K A = n := deg_eq_of_finrank_eq_sq (finrank_eq_sq_of_algEquiv_matrix K A F Ψ)
  have hp := map_reducedNormPoly_sepClosure K b
  let Φ := sepClosureSplitting K A
  subst hn
  let ιE : SeparableClosure K →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  let _ : _root_.Algebra (SeparableClosure K) (AlgebraicClosure F) := ιE.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (AlgebraicClosure F) := IsScalarTower.of_algHom ιE
  exact map_reducedNormPoly_of_tower (Ω := AlgebraicClosure F) Φ Ψ b hp

/-- Uniqueness of `reducedNormPoly K b` via any splitting `Ψ : F ⊗[K] A ≃ₐ[F] M_n(F)`. -/
theorem reducedNormPoly_eq_of_map_eq_det {ι F : Type*} [Fintype ι] [Field F] [Algebra K F] {n : ℕ}
    (Ψ : F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F) (b : Module.Basis ι K A) {p : MvPolynomial ι K}
    (hp : p.map (algebraMap K F) =
      (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι F) •
        (Ψ (1 ⊗ₜ b i)).map MvPolynomial.C).det) :
    reducedNormPoly K b = p :=
  MvPolynomial.map_injective (algebraMap K F) (RingHom.injective _) <|
    (map_reducedNormPoly_eq_det K Ψ b).trans hp.symm

end Construction

section Properties

variable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- `reducedNormPoly K b` is homogeneous of degree `deg K A`. -/
theorem isHomogeneous_reducedNormPoly {ι : Type*} [Fintype ι] (b : Module.Basis ι K A) :
    (reducedNormPoly K b).IsHomogeneous (deg K A) := by
  let E := SeparableClosure K
  let M : Matrix (Fin (deg K A)) (Fin (deg K A)) (MvPolynomial ι E) :=
    ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι E) •
      (sepClosureSplitting K A (1 ⊗ₜ b i)).map (MvPolynomial.C (σ := ι))
  have hM : ∀ r s : Fin (deg K A), (M r s).IsHomogeneous 1 := fun r s ↦ by
    have hEntry : M r s = ∑ i : ι, MvPolynomial.C ((sepClosureSplitting K A (1 ⊗ₜ b i)) r s) *
        MvPolynomial.X i := by
      simp [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [hEntry]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _
  have hdet : M.det.IsHomogeneous (deg K A) := by
    rw [Matrix.det_apply']
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
    have hprod : (∏ r : Fin (deg K A), M (σ r) r).IsHomogeneous (deg K A) := by
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun r : Fin (deg K A) ↦ M (σ r) r) (fun _ ↦ 1) (fun r _ ↦ hM (σ r) r)
    rw [show (((Equiv.Perm.sign σ : ℤ) : MvPolynomial ι E)) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : E) by simp]
    exact hprod.C_mul _
  refine MvPolynomial.IsHomogeneous.of_map (RingHom.injective (algebraMap K E)) ?_
  rw [map_reducedNormPoly_sepClosure]
  exact hdet

/-- Evaluating `reducedNormPoly K b` at the basis coordinates `b.repr a` recovers
`reducedNorm K A a`. -/
@[grind =]
theorem eval_reducedNormPoly {ι : Type*} [Fintype ι] (b : Module.Basis ι K A) (a : A) :
    MvPolynomial.eval (b.repr a) (reducedNormPoly K b) = reducedNorm K A a := by
  let E := SeparableClosure K
  let Φ := sepClosureSplitting K A
  apply RingHom.injective (algebraMap K E)
  rw [algebraMap_reducedNorm_eq_det K Φ a, MvPolynomial.map_eval,
    map_reducedNormPoly_sepClosure K b, (MvPolynomial.eval (algebraMap K E ∘ b.repr a)).map_det]
  congr 1
  have hsum : ((1 : E) ⊗ₜ[K] a) =
      ∑ i : ι, algebraMap K E (b.repr a i) • ((1 : E) ⊗ₜ[K] b i) := by
    conv_lhs => rw [← b.sum_repr a]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, smul_one_smul]
  have hΦa : Φ (1 ⊗ₜ a) = ∑ i : ι, algebraMap K E (b.repr a i) • Φ (1 ⊗ₜ b i) := by
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ _root_.map_smul Φ _ _
  rw [hΦa]
  ext r s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Function.comp_apply,
    Φ]

/-- Evaluating `reducedNormPoly K b` at a coordinate tuple `c : ι → K` recovers the reduced norm of
`∑ i, c i • b i`. -/
@[simp, grind =]
theorem eval_reducedNormPoly_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι K A) (c : ι → K) :
    MvPolynomial.eval c (reducedNormPoly K b) = reducedNorm K A (∑ i, c i • b i) := by
  classical
  have hc : (b.repr (∑ i, c i • b i) : ι → K) = c := by
    ext i
    simp [map_sum, Finsupp.single_apply]
  rw [← eval_reducedNormPoly K b (∑ i, c i • b i), hc]

/-- Scaling law: for any commutative `K`-algebra `S`, scalar `s : S`, and `c : ι → S`,
`aeval (fun i ↦ s * c i) (reducedNormPoly K b) = s ^ deg K A * aeval c (reducedNormPoly K b)`. -/
theorem aeval_reducedNormPoly_smul {ι S : Type*} [Fintype ι] [CommRing S] [Algebra K S]
    (b : Module.Basis ι K A) (s : S) (c : ι → S) :
    MvPolynomial.aeval (fun i ↦ s * c i) (reducedNormPoly K b) =
      s ^ deg K A * MvPolynomial.aeval c (reducedNormPoly K b) := by
  have hhom := isHomogeneous_reducedNormPoly K b
  set p := reducedNormPoly K b
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  have hdeg : ∑ i ∈ d.support, d i = deg K A := by
    have hmem := hhom (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hmem
  calc algebraMap K S (p.coeff d) * ∏ i ∈ d.support, (s * c i) ^ d i
      = algebraMap K S (p.coeff d) * ((∏ i ∈ d.support, s ^ d i) * ∏ i ∈ d.support, c i ^ d i) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib]
    _ = algebraMap K S (p.coeff d) * (s ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, c i ^ d i) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = s ^ deg K A * (algebraMap K S (p.coeff d) * ∏ i ∈ d.support, c i ^ d i) := by
        rw [hdeg]; ring

/-- Unit normalization: evaluating `reducedNormPoly K b` at the coordinates of `1 : A` mapped into
any commutative `K`-algebra `S` yields `1`. -/
@[simp]
theorem aeval_reducedNormPoly_one {ι S : Type*} [Fintype ι] [CommRing S] [Algebra K S]
    (b : Module.Basis ι K A) :
    MvPolynomial.aeval (fun i ↦ algebraMap K S (b.repr 1 i)) (reducedNormPoly K b) = 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom,
    show (fun i ↦ algebraMap K S (b.repr 1 i)) = algebraMap K S ∘ b.repr 1 from rfl,
    ← MvPolynomial.eval₂_comp, eval_reducedNormPoly, map_one, map_one]

/-- Evaluating `reducedNormPoly K b` at `s` times the coordinates of `1 : A` in a commutative
`K`-algebra `S` yields `s ^ deg K A`. -/
@[simp]
theorem aeval_reducedNormPoly_mul_one {ι S : Type*} [Fintype ι] [CommRing S] [Algebra K S]
    (b : Module.Basis ι K A) (s : S) :
    MvPolynomial.aeval (fun i ↦ s * algebraMap K S (b.repr 1 i)) (reducedNormPoly K b) =
      s ^ deg K A := by
  rw [aeval_reducedNormPoly_smul, aeval_reducedNormPoly_one, mul_one]

/-- Ideal preservation: if every coordinate `c i` lies in an ideal `I` of a commutative
`K`-algebra `S`, then `aeval c (reducedNormPoly K b) ∈ I`. -/
theorem aeval_reducedNormPoly_mem_ideal {ι S : Type*} [Fintype ι] [CommRing S] [Algebra K S]
    (b : Module.Basis ι K A) (I : Ideal S) {c : ι → S} (hc : ∀ i, c i ∈ I) :
    MvPolynomial.aeval c (reducedNormPoly K b) ∈ I := by
  have hhom := isHomogeneous_reducedNormPoly K b
  set p := reducedNormPoly K b
  rw [p.as_sum, map_sum]
  refine I.sum_mem fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  refine I.mul_mem_left _ ?_
  have hdeg : ∑ i ∈ d.support, d i = deg K A := by
    have hmem := hhom (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hmem
  have hne : d.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hdeg
    exact (deg_pos K A).ne hdeg
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_pos : 0 < d i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
  classical
  rw [Finsupp.prod, ← Finset.mul_prod_erase d.support (fun i ↦ c i ^ d i) hi₀]
  exact I.mul_mem_right _ (I.pow_mem_of_mem (hc i₀) (d i₀) hi₀_pos)

/-- The reduced norm polynomial `reducedNormPoly K b` is nonzero. -/
theorem reducedNormPoly_ne_zero {ι : Type*} [Fintype ι] (b : Module.Basis ι K A) :
    reducedNormPoly K b ≠ 0 := by
  intro h
  have h1 := eval_reducedNormPoly K b 1
  rw [h, map_zero, map_one] at h1
  exact zero_ne_one h1

/-- Invariance of `reducedNormPoly` under `K`-algebra isomorphisms `f : A ≃ₐ[K] B`. -/
@[simp]
theorem reducedNormPoly_map_algEquiv {ι B : Type*} [Fintype ι] [Ring B] [Algebra K B]
    [Algebra.IsCentral K B] [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B)
    (b : Module.Basis ι K A) :
    reducedNormPoly K (b.map f.toLinearEquiv) = reducedNormPoly K b := by
  let ΦB := sepClosureSplitting K B
  let ΦA : SeparableClosure K ⊗[K] A ≃ₐ[SeparableClosure K]
      Matrix (Fin (deg K B)) (Fin (deg K B)) (SeparableClosure K) :=
    (Algebra.TensorProduct.congr
      (AlgEquiv.refl (R := SeparableClosure K) (A₁ := SeparableClosure K)) f).trans ΦB
  refine (reducedNormPoly_eq_of_map_eq_det K ΦA b ?_).symm
  rw [map_reducedNormPoly_eq_det K ΦB (b.map f.toLinearEquiv)]
  congr 1

end Properties

section Witnesses

/-- Concrete witness on `A = K` with `Module.Basis.singleton Unit K`:
`reducedNormPoly K (Module.Basis.singleton Unit K) = MvPolynomial.X ()`. -/
theorem reducedNormPoly_self (K : Type*) [Field K] :
    reducedNormPoly K (Module.Basis.singleton Unit K) = MvPolynomial.X () := by
  let e1 : K ≃ₐ[K] Matrix (Fin 1) (Fin 1) K :=
    { toFun := fun k ↦ Matrix.of fun _ _ ↦ k
      invFun := fun M ↦ M 0 0
      left_inv := fun _ ↦ rfl
      right_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl
      map_mul' := fun _ _ ↦ by ext i j; simp [Matrix.mul_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Ψ : K ⊗[K] K ≃ₐ[K] Matrix (Fin 1) (Fin 1) K :=
    (Algebra.TensorProduct.lid K K).trans e1
  refine reducedNormPoly_eq_of_map_eq_det K Ψ (Module.Basis.singleton Unit K) ?_
  rw [MvPolynomial.map_X, Fintype.sum_unique, Matrix.det_fin_one]
  simp [Ψ, e1, Matrix.smul_apply, smul_eq_mul]

/-- Concrete witness on `Matrix (Fin 2) (Fin 2) ℚ` with `Matrix.stdBasis ℚ (Fin 2) (Fin 2)`:
`reducedNormPoly` equals `X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)`. -/
theorem reducedNormPoly_matrix_fin_two_rat :
    reducedNormPoly ℚ (Matrix.stdBasis ℚ (Fin 2) (Fin 2)) =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
  let Ψ : ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    Algebra.TensorProduct.lid ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  refine reducedNormPoly_eq_of_map_eq_det ℚ Ψ (Matrix.stdBasis ℚ (Fin 2) (Fin 2)) ?_
  have hmat :
      (∑ i : Fin 2 × Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2 × Fin 2) ℚ) •
        (Ψ (1 ⊗ₜ Matrix.stdBasis ℚ (Fin 2) (Fin 2) i)).map (MvPolynomial.C (σ := Fin 2 × Fin 2))) =
        Matrix.of fun r s : Fin 2 ↦ (MvPolynomial.X (r, s) : MvPolynomial (Fin 2 × Fin 2) ℚ) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.of_apply, Ψ, Algebra.TensorProduct.lid_tmul, one_smul]
    rw [Fintype.sum_prod_type]
    simp_rw [Matrix.stdBasis_eq_single, Matrix.single_apply]
    fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_two]
  rw [hmat, Matrix.det_fin_two]
  simp

/-- Concrete witness on Hamilton's real quaternions `ℍ[ℝ]` with the canonical basis
`QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)`:
`reducedNormPoly` equals `X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2`. -/
theorem reducedNormPoly_quaternion_real :
    reducedNormPoly ℝ (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 := by
  have hdeg : deg ℝ ℍ[ℝ] = 2 :=
    deg_eq_of_finrank_eq_sq (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num)
  have hL : (reducedNormPoly ℝ (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))).IsHomogeneous 2 :=
    hdeg ▸ isHomogeneous_reducedNormPoly ℝ (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
  have hR : ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 : MvPolynomial (Fin 4) ℝ)).IsHomogeneous 2 :=
    (((MvPolynomial.isHomogeneous_X_pow 0 2).add (MvPolynomial.isHomogeneous_X_pow 1 2)).add
      (MvPolynomial.isHomogeneous_X_pow 2 2)).add (MvPolynomial.isHomogeneous_X_pow 3 2)
  refine MvPolynomial.IsHomogeneous.funext hL hR fun c ↦ ?_
  have hsum : ∑ i : Fin 4, c i • QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) i =
      (⟨c 0, c 1, c 2, c 3⟩ : ℍ[ℝ]) := by
    conv_rhs =>
      rw [← (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).sum_repr (⟨c 0, c 1, c 2, c 3⟩ : ℍ[ℝ])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [QuaternionAlgebra.coe_basisOneIJK_repr]
    fin_cases i <;> rfl
  rw [eval_reducedNormPoly_sum, hsum, reducedNorm_quaternionAlgebra,
    QuaternionAlgebra.normForm_apply_coordinates]
  simp only [map_add, map_pow, MvPolynomial.eval_X]
  ring

end Witnesses

end Algebra
