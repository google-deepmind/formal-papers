module

public import PaperLib.Algebra.Quaternion.Biquaternion
public import PaperLib.RingTheory.OreLocalization.CentralPolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Algebra.Quaternion.ComplexMatrix

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Complexification Matrix Representations, Central Evaluation, and Quaternionic Left Ideals

This module develops the matrix-algebraic and evaluation machinery underlying the Alon--Paran weak
and strong quaternionic Nullstellensätze over `AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)`:

* **Complexification splitting `ℍ[ℂ] ≃ₐ[ℂ] M₂(ℂ)`**:
  `Quaternion.complexQuaternionEquivMatrix`, matching `Quaternion.toComplexMatrix` on
  `Quaternion.toComplex`.
* **Proper left ideals of $2 \times 2$ matrix algebras**:
  `Matrix.exists_mulVec_eq_zero_and_ne_zero_of_ne_top` and `Matrix.exists_mulVec_eq_zero_of_ne_top`.
* **Central-variable evaluation homomorphisms and `SU(2)` point extraction**:
  `AddMonoidAlgebra.centralPolyAlgHom`, `AddMonoidAlgebra.evalQuaternion`,
  `AddMonoidAlgebra.evalToComplexMatrix`, `AddMonoidAlgebra.ker_evalQuaternion_le_of_comap`,
  `AddMonoidAlgebra.ker_evalToComplexMatrix_le_of_comap`, and
  `AddMonoidAlgebra.exists_commPointSet_commEval_eq_zero_iff_mulVec_eq_zero`.
* **Left ideals of quaternion algebras over fields of characteristic `≠ 2`**:
  `Quaternion.finrank_quaternion_eq_four`, `Quaternion.finrank_leftIdeal_le_two`,
  `Quaternion.finrank_leftIdeal_eq_two_of_ne_bot`, `Quaternion.isMaximal_of_isCompletelyPrimeLeft`,
  and `Quaternion.normSq_smul_add_smul_eq_zero_of_add`.

## Main declarations

* `Quaternion.complexQuaternionEquivMatrix`, `Quaternion.complexQuaternionEquivMatrix_toComplex`:
  explicit splitting `ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` extending `toComplexMatrix`.
* `Matrix.exists_mulVec_eq_zero_and_ne_zero_of_ne_top`, `Matrix.exists_mulVec_eq_zero_of_ne_top`:
  common column-vector annihilation for proper left ideals of `M₂(K)`.
* `AddMonoidAlgebra.centralPolyAlgHom`, `AddMonoidAlgebra.centralPolyAlgHom_mem_center`,
  `AddMonoidAlgebra.exists_coordMvPoly_eq_sum_centralPolyAlgHom_mul`: canonical central inclusion
  `MvPolynomial σ ℝ →ₐ[ℝ] AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)` and finite basis decomposition.
* `AddMonoidAlgebra.evalQuaternion`, `AddMonoidAlgebra.evalToComplexMatrix`,
  `AddMonoidAlgebra.ker_evalQuaternion_le_of_comap`,
  `AddMonoidAlgebra.ker_evalToComplexMatrix_le_of_comap`,
  `AddMonoidAlgebra.commEval_coe_eq_evalQuaternion`: central-variable evaluation homomorphisms into
  `ℍ[R]` and `M₂(ℂ)`, left-ideal kernel containment, and real specialization compatibility.
* `AddMonoidAlgebra.exists_commPointSet_commEval_eq_zero_iff_mulVec_eq_zero`: `SU(2)` point
  extraction equating commuting quaternionic vanishing with matrix column annihilation.
* `Quaternion.finrank_quaternion_eq_four`, `Quaternion.finrank_leftIdeal_le_two`,
  `Quaternion.finrank_leftIdeal_eq_two_of_ne_bot`, `Quaternion.isMaximal_of_isCompletelyPrimeLeft`,
  `Quaternion.normSq_smul_add_smul_eq_zero_of_add`: reduced-norm isotropy, dimension bounds, and
  maximality of completely prime left ideals in `ℍ[K]`.

## References

* Masood Aryapoor, *Hilbert's Nullstellensatz over quaternions*, arXiv:2312.10799 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Quaternion

namespace Quaternion

/-! ### Complexification Isomorphism `ℍ[ℂ] ≃ₐ[ℂ] M₂(ℂ)` -/

section ComplexMatrixEquiv

/-- Canonical `ℂ`-algebra isomorphism `ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` extending
`Quaternion.toComplexMatrix`. -/
noncomputable def complexQuaternionEquivMatrix : ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := Matrix.of
    ![ ![q.re + q.imI * Complex.I, q.imJ + q.imK * Complex.I],
       ![-q.imJ + q.imK * Complex.I, q.re - q.imI * Complex.I] ]
  invFun M :=
    ⟨2⁻¹ * (M 0 0 + M 1 1), (-2⁻¹ * Complex.I) * (M 0 0 - M 1 1),
      2⁻¹ * (M 0 1 - M 1 0), (-2⁻¹ * Complex.I) * (M 0 1 + M 1 0)⟩
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' z q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add, mul_sub, mul_assoc]
  left_inv q := by
    ext <;> simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  right_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Matrix formula for `Quaternion.complexQuaternionEquivMatrix`. -/
theorem complexQuaternionEquivMatrix_def (q : ℍ[ℂ]) :
    complexQuaternionEquivMatrix q = Matrix.of
      ![ ![q.re + q.imI * Complex.I, q.imJ + q.imK * Complex.I],
         ![-q.imJ + q.imK * Complex.I, q.re - q.imI * Complex.I] ] :=
  rfl

/-- Inverse entry formula for `(Quaternion.complexQuaternionEquivMatrix).symm`. -/
@[simp]
theorem complexQuaternionEquivMatrix_symm_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    complexQuaternionEquivMatrix.symm M =
      ⟨2⁻¹ * (M 0 0 + M 1 1), (-2⁻¹ * Complex.I) * (M 0 0 - M 1 1),
        2⁻¹ * (M 0 1 - M 1 0), (-2⁻¹ * Complex.I) * (M 0 1 + M 1 0)⟩ :=
  rfl

/-- `Quaternion.complexQuaternionEquivMatrix` agrees with `Quaternion.toComplexMatrix` on
`Quaternion.toComplex q`. -/
@[simp]
theorem complexQuaternionEquivMatrix_toComplex (q : ℍ[ℝ]) :
    complexQuaternionEquivMatrix (toComplex q) = toComplexMatrix q := by
  rw [complexQuaternionEquivMatrix_def, toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [re_toComplex, imI_toComplex, imJ_toComplex, imK_toComplex]

end ComplexMatrixEquiv

end Quaternion

/-! ### Proper Left Ideals of `Matrix (Fin 2) (Fin 2) K` -/

namespace Matrix

/-- Over a field `K`, every proper left ideal `N` of `Matrix (Fin 2) (Fin 2) K` together with an
element `B₀ ∉ N` admits a nonzero column vector `v : Fin 2 → K` annihilated by every `B ∈ N` with
`B₀ *ᵥ v ≠ 0`. -/
theorem exists_mulVec_eq_zero_and_ne_zero_of_ne_top {K : Type*} [Field K]
    {N : Ideal (Matrix (Fin 2) (Fin 2) K)} (hN : N ≠ ⊤)
    {B₀ : Matrix (Fin 2) (Fin 2) K} (hB₀ : B₀ ∉ N) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ (∀ B ∈ N, B *ᵥ v = 0) ∧ B₀ *ᵥ v ≠ 0 := by
  have hdet_zero : ∀ A ∈ N, A.det = 0 := by
    intro A hA
    by_contra hne
    obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.mk0 _ hne)
    exact hN ((Ideal.eq_top_iff_one N).mpr (by simpa using N.mul_mem_left (u⁻¹ : _) hA))
  by_cases hbot : N = ⊥
  · have hne0 : B₀ ≠ 0 := fun h0 ↦ hB₀ (by rw [h0]; exact N.zero_mem)
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2, B₀ i j ≠ 0 := by
      by_contra hall
      exact hne0 (by ext i j; exact not_ne_iff.mp fun h ↦ hall ⟨i, j, h⟩)
    refine ⟨Pi.single j (1 : K), fun hv ↦ ?_, fun B hB ↦ ?_, fun h0 ↦ ?_⟩
    · simpa using congrFun hv j
    · rw [hbot] at hB
      rw [Ideal.mem_bot.mp hB, Matrix.zero_mulVec]
    · have hi := congrFun h0 i
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.zero_apply] at hi
      exact hij hi
  · obtain ⟨A₁, hA₁N, hA₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i₁, j₁, hij⟩ : ∃ i j : Fin 2, A₁ i j ≠ 0 := by
      by_contra hall
      exact hA₁0 (by ext i j; exact not_ne_iff.mp fun h ↦ hall ⟨i, j, h⟩)
    let v : Fin 2 → K := ![-(A₁ i₁ 1), A₁ i₁ 0]
    have hv0 : v ≠ 0 := by
      intro hv
      fin_cases j₁
      · exact hij (congrFun hv 1)
      · exact hij (neg_eq_zero.mp (congrFun hv 0))
    have hkill : ∀ B ∈ N, B *ᵥ v = 0 := by
      intro B hBN
      by_contra hBv
      obtain ⟨i₂, hi₂⟩ : ∃ i₂ : Fin 2, (B *ᵥ v) i₂ ≠ 0 := by
        by_contra hall
        exact hBv (by ext i₂; exact not_ne_iff.mp fun h ↦ hall ⟨i₂, h⟩)
      let C : Matrix (Fin 2) (Fin 2) K :=
        Matrix.single 0 i₁ 1 * A₁ + Matrix.single 1 i₂ 1 * B
      have hCdet : C.det = 0 :=
        hdet_zero C (N.add_mem (N.mul_mem_left _ hA₁N) (N.mul_mem_left _ hBN))
      have hC00 : C 0 0 = A₁ i₁ 0 := by simp [C, Matrix.mul_apply, Matrix.single_apply]
      have hC01 : C 0 1 = A₁ i₁ 1 := by simp [C, Matrix.mul_apply, Matrix.single_apply]
      have hC10 : C 1 0 = B i₂ 0 := by simp [C, Matrix.mul_apply, Matrix.single_apply]
      have hC11 : C 1 1 = B i₂ 1 := by simp [C, Matrix.mul_apply, Matrix.single_apply]
      rw [Matrix.det_fin_two, hC00, hC01, hC10, hC11] at hCdet
      apply hi₂
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change B i₂ 0 * (-(A₁ i₁ 1)) + B i₂ 1 * A₁ i₁ 0 = 0
      linear_combination hCdet
    refine ⟨v, hv0, hkill, fun hB₀v ↦ hB₀ ?_⟩
    let L : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of fun k i ↦ if i = i₁ then B₀ k j₁ * (A₁ i₁ j₁)⁻¹ else 0
    have hLA₁ : L * A₁ = B₀ := by
      ext k m
      rw [Matrix.mul_apply, Finset.sum_eq_single i₁
        (fun i _ hi ↦ by simp [L, hi]) (fun hi ↦ absurd (Finset.mem_univ i₁) hi)]
      simp only [L, Matrix.of_apply, ite_true]
      have hk := congrFun hB₀v k
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hk
      change B₀ k 0 * -(A₁ i₁ 1) + B₀ k 1 * A₁ i₁ 0 = 0 at hk
      fin_cases j₁ <;> fin_cases m
      · rw [mul_assoc, inv_mul_cancel₀ hij, mul_one]
      · calc
          B₀ k 0 * (A₁ i₁ 0)⁻¹ * A₁ i₁ 1
              = (B₀ k 0 * A₁ i₁ 1) * (A₁ i₁ 0)⁻¹ := by ring
          _ = (B₀ k 1 * A₁ i₁ 0) * (A₁ i₁ 0)⁻¹ := by
                congr 1; linear_combination -hk
          _ = B₀ k 1 := mul_inv_cancel_right₀ hij _
      · calc
          B₀ k 1 * (A₁ i₁ 1)⁻¹ * A₁ i₁ 0
              = (B₀ k 1 * A₁ i₁ 0) * (A₁ i₁ 1)⁻¹ := by ring
          _ = (B₀ k 0 * A₁ i₁ 1) * (A₁ i₁ 1)⁻¹ := by
                congr 1; linear_combination hk
          _ = B₀ k 0 := mul_inv_cancel_right₀ hij _
      · rw [mul_assoc, inv_mul_cancel₀ hij, mul_one]
    exact hLA₁ ▸ N.mul_mem_left L hA₁N

/-- Every proper left ideal `N` of `Matrix (Fin 2) (Fin 2) K` annihilates a nonzero vector
`v : Fin 2 → K`. -/
theorem exists_mulVec_eq_zero_of_ne_top {K : Type*} [Field K]
    {N : Ideal (Matrix (Fin 2) (Fin 2) K)} (hN : N ≠ ⊤) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ B ∈ N, B *ᵥ v = 0 := by
  obtain ⟨v, hv0, hkill, _⟩ :=
    exists_mulVec_eq_zero_and_ne_zero_of_ne_top hN (B₀ := 1) ((Ideal.ne_top_iff_one N).mp hN)
  exact ⟨v, hv0, hkill⟩

end Matrix

/-! ### Central Evaluation Homomorphisms and `SU(2)` Point Extraction -/

namespace AddMonoidAlgebra

section EvalHom

/-- Canonical `ℝ`-algebra embedding of central real polynomials `MvPolynomial σ ℝ` into
`AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)`. -/
noncomputable def centralPolyAlgHom (σ : Type*) :
    MvPolynomial σ ℝ →ₐ[ℝ] AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ) :=
  AddMonoidAlgebra.mapAlgHom (σ →₀ ℕ) (Algebra.ofId ℝ ℍ[ℝ])

/-- `AddMonoidAlgebra.centralPolyAlgHom` sends `MvPolynomial.X s` to `centralX ℍ[ℝ] s`. -/
@[simp]
theorem centralPolyAlgHom_X {σ : Type*} (s : σ) :
    centralPolyAlgHom σ (MvPolynomial.X s) = centralX ℍ[ℝ] s := by
  change AddMonoidAlgebra.mapAlgHom (σ →₀ ℕ) (Algebra.ofId ℝ ℍ[ℝ])
    (single (Finsupp.single s 1) (1 : ℝ)) = _
  rw [AddMonoidAlgebra.mapAlgHom_single, map_one, centralX_def]

/-- `AddMonoidAlgebra.centralPolyAlgHom` sends `MvPolynomial.monomial m r` to
`single m (r : ℍ[ℝ])`. -/
@[simp]
theorem centralPolyAlgHom_monomial {σ : Type*} (m : σ →₀ ℕ) (r : ℝ) :
    centralPolyAlgHom σ (MvPolynomial.monomial m r) = single m (r : ℍ[ℝ]) := by
  change AddMonoidAlgebra.mapAlgHom (σ →₀ ℕ) (Algebra.ofId ℝ ℍ[ℝ]) (single m r) = _
  rw [AddMonoidAlgebra.mapAlgHom_single]
  rfl

/-- Every element of the image of `AddMonoidAlgebra.centralPolyAlgHom σ` is central in
`AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)`. -/
theorem centralPolyAlgHom_mem_center {σ : Type*} (c : MvPolynomial σ ℝ)
    (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) :
    centralPolyAlgHom σ c * F = F * centralPolyAlgHom σ c := by
  induction c using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Algebra.commutes r F
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | mul_X a s ha =>
    rw [map_mul, centralPolyAlgHom_X, mul_assoc, (centralX_commute s F).eq, ← mul_assoc, ha,
      mul_assoc]

private noncomputable def basisQuat (R : Type*) [CommRing R] {σ : Type*} :
    Fin 4 → AddMonoidAlgebra ℍ[R] (σ →₀ ℕ) :=
  ![1, single 0 (Quaternion.basisI R), single 0 (Quaternion.basisJ R),
    single 0 (Quaternion.basisK R)]

private def quatCoordFun (l : Fin 4) (q : ℍ[ℝ]) : ℝ :=
  match l with
  | 0 => q.re
  | 1 => q.imI
  | 2 => q.imJ
  | 3 => q.imK

private lemma quatCoordFun_zero (l : Fin 4) : quatCoordFun l 0 = 0 := by
  fin_cases l <;> rfl

private lemma quatCoordFun_add (l : Fin 4) (p q : ℍ[ℝ]) :
    quatCoordFun l (p + q) = quatCoordFun l p + quatCoordFun l q := by
  fin_cases l <;> simp [quatCoordFun]

private noncomputable def coordMvPoly {σ : Type*} (l : Fin 4)
    (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) : MvPolynomial σ ℝ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (quatCoordFun l) (quatCoordFun_zero l) F.coeff)

private lemma coordMvPoly_zero {σ : Type*} (l : Fin 4) :
    coordMvPoly l (0 : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) = 0 := by
  ext m
  simp [coordMvPoly]

private lemma coordMvPoly_add {σ : Type*} (l : Fin 4)
    (f g : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) :
    coordMvPoly l (f + g) = coordMvPoly l f + coordMvPoly l g := by
  ext m
  simp [coordMvPoly, quatCoordFun_add]

private lemma coordMvPoly_single {σ : Type*} (l : Fin 4) (m : σ →₀ ℕ) (q : ℍ[ℝ]) :
    coordMvPoly l (single m q) = MvPolynomial.monomial m (quatCoordFun l q) := by
  ext k
  change quatCoordFun l (Finsupp.single m q k) = Finsupp.single m (quatCoordFun l q) k
  by_cases h : m = k <;> simp [h, quatCoordFun_zero]

private lemma eq_sum_centralPolyAlgHom_coordMvPoly_mul {σ : Type*}
    (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) :
    F = ∑ l : Fin 4, centralPolyAlgHom σ (coordMvPoly l F) * basisQuat ℝ l := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [coordMvPoly_zero]
  | add f g hf hg =>
    conv_lhs => rw [hf, hg]
    simp only [coordMvPoly_add, map_add, add_mul, Finset.sum_add_distrib]
  | single m q =>
    rw [Fin.sum_univ_four]
    simp only [coordMvPoly_single, centralPolyAlgHom_monomial, basisQuat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, single_mul_single, add_zero, mul_one, quatCoordFun]
    have hmul1 : ((q.imI : ℝ) : ℍ[ℝ]) * Quaternion.basisI ℝ = ⟨0, q.imI, 0, 0⟩ := by
      ext <;> simp
    have hmul2 : ((q.imJ : ℝ) : ℍ[ℝ]) * Quaternion.basisJ ℝ = ⟨0, 0, q.imJ, 0⟩ := by
      ext <;> simp
    have hmul3 : ((q.imK : ℝ) : ℍ[ℝ]) * Quaternion.basisK ℝ = ⟨0, 0, 0, q.imK⟩ := by
      ext <;> simp
    rw [hmul1, hmul2, hmul3, ← single_add, ← single_add, ← single_add]
    congr 1; ext <;> simp

/-- Every polynomial `F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)` expands as a central
`MvPolynomial σ ℝ`-linear combination of the standard quaternion basis `1, i, j, k`. -/
theorem exists_coordMvPoly_eq_sum_centralPolyAlgHom_mul {σ : Type*}
    (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) :
    ∃ c : Fin 4 → MvPolynomial σ ℝ,
      F = centralPolyAlgHom σ (c 0) * 1 +
          centralPolyAlgHom σ (c 1) * single 0 (Quaternion.basisI ℝ) +
          centralPolyAlgHom σ (c 2) * single 0 (Quaternion.basisJ ℝ) +
          centralPolyAlgHom σ (c 3) * single 0 (Quaternion.basisK ℝ) := by
  refine ⟨fun l ↦ coordMvPoly l F, ?_⟩
  have h := eq_sum_centralPolyAlgHom_coordMvPoly_mul F
  rw [Fin.sum_univ_four] at h
  simpa only [basisQuat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

/-- Central-variable evaluation `AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ) →ₐ[ℝ] ℍ[R]` induced by any
`ℝ`-algebra homomorphism `g : MvPolynomial σ ℝ →ₐ[ℝ] R`. -/
noncomputable def evalQuaternion {R σ : Type*} [CommRing R] [Algebra ℝ R]
    (g : MvPolynomial σ ℝ →ₐ[ℝ] R) :
    AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ) →ₐ[ℝ] ℍ[R] :=
  liftNCAlgHom
    { toRingHom := Quaternion.mapRingHom (algebraMap ℝ R)
      commutes' r := by ext <;> simp [Algebra.algebraMap_eq_smul_one] }
    { toFun m := ((g (MvPolynomial.monomial m.toAdd 1) : R) : ℍ[R])
      map_one' := by
        change ((g (MvPolynomial.monomial 0 1) : R) : ℍ[R]) = 1
        rw [← MvPolynomial.one_def, map_one, Quaternion.coe_one]
      map_mul' x y := by
        change ((g (MvPolynomial.monomial (x.toAdd + y.toAdd) 1) : R) : ℍ[R]) = _
        have hmul : MvPolynomial.monomial (x.toAdd + y.toAdd) (1 : ℝ) =
            MvPolynomial.monomial x.toAdd 1 * MvPolynomial.monomial y.toAdd 1 := by
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmul, map_mul, Quaternion.coe_mul] }
    fun q m ↦ by
      ext <;> simp [mul_comm]

/-- Definitional characterization of `AddMonoidAlgebra.evalQuaternion` via `liftNCAlgHom`. -/
theorem evalQuaternion_def {R σ : Type*} [CommRing R] [Algebra ℝ R]
    (g : MvPolynomial σ ℝ →ₐ[ℝ] R) :
    evalQuaternion g =
      liftNCAlgHom
        { toRingHom := Quaternion.mapRingHom (algebraMap ℝ R)
          commutes' r := by ext <;> simp [Algebra.algebraMap_eq_smul_one] }
        { toFun m := ((g (MvPolynomial.monomial m.toAdd 1) : R) : ℍ[R])
          map_one' := by
            change ((g (MvPolynomial.monomial 0 1) : R) : ℍ[R]) = 1
            rw [← MvPolynomial.one_def, map_one, Quaternion.coe_one]
          map_mul' x y := by
            change ((g (MvPolynomial.monomial (x.toAdd + y.toAdd) 1) : R) : ℍ[R]) = _
            have hmul : MvPolynomial.monomial (x.toAdd + y.toAdd) (1 : ℝ) =
                MvPolynomial.monomial x.toAdd 1 * MvPolynomial.monomial y.toAdd 1 := by
              rw [MvPolynomial.monomial_mul_monomial, mul_one]
            rw [hmul, map_mul, Quaternion.coe_mul] }
        fun q m ↦ by ext <;> simp [mul_comm] :=
  rfl

/-- Definitional expansion of `AddMonoidAlgebra.evalQuaternion` on `single m q`. -/
@[simp]
theorem evalQuaternion_single {R σ : Type*} [CommRing R] [Algebra ℝ R]
    (g : MvPolynomial σ ℝ →ₐ[ℝ] R) (m : σ →₀ ℕ) (q : ℍ[ℝ]) :
    evalQuaternion g (single m q) =
      ((g (MvPolynomial.monomial m 1) : R) : ℍ[R]) * Quaternion.mapRingHom (algebraMap ℝ R) q := by
  change liftNCAlgHom _ _ _ (single m q) = _
  rw [coe_liftNCAlgHom, liftNC_single]
  ext <;> simp [mul_comm]

/-- Action of `AddMonoidAlgebra.evalQuaternion g` on `centralPolyAlgHom σ c`. -/
@[simp]
theorem evalQuaternion_centralPolyAlgHom {R σ : Type*} [CommRing R] [Algebra ℝ R]
    (g : MvPolynomial σ ℝ →ₐ[ℝ] R) (c : MvPolynomial σ ℝ) :
    evalQuaternion g (centralPolyAlgHom σ c) = ((g c : R) : ℍ[R]) := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, Quaternion.coe_add, ha, hb]
  | single m r =>
    rw [MvPolynomial.single_eq_monomial, centralPolyAlgHom_monomial, evalQuaternion_single]
    have hq : Quaternion.mapRingHom (algebraMap ℝ R) (r : ℍ[ℝ]) =
        ((algebraMap ℝ R r : R) : ℍ[R]) :=
      Quaternion.mapRingHom_apply_coe (algebraMap ℝ R) r
    rw [hq, ← Quaternion.coe_mul, mul_comm, ← Algebra.smul_def, ← map_smul,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private theorem evalQuaternion_eq_mk_coordMvPoly {R σ : Type*} [CommRing R] [Algebra ℝ R]
    (g : MvPolynomial σ ℝ →ₐ[ℝ] R) (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) :
    evalQuaternion g F =
      ⟨g (coordMvPoly 0 F), g (coordMvPoly 1 F), g (coordMvPoly 2 F), g (coordMvPoly 3 F)⟩ := by
  conv_lhs => rw [eq_sum_centralPolyAlgHom_coordMvPoly_mul F]
  rw [Fin.sum_univ_four, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    evalQuaternion_centralPolyAlgHom, evalQuaternion_centralPolyAlgHom,
    evalQuaternion_centralPolyAlgHom, evalQuaternion_centralPolyAlgHom]
  simp only [basisQuat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_one, evalQuaternion_single, ← MvPolynomial.one_def, Quaternion.coe_one,
    one_mul, Quaternion.mapRingHom_basisI, Quaternion.mapRingHom_basisJ,
    Quaternion.mapRingHom_basisK]
  ext <;> simp

/-- If `g : MvPolynomial σ ℝ →ₐ[ℝ] R` is surjective, then so is
`AddMonoidAlgebra.evalQuaternion g`. -/
theorem evalQuaternion_surjective {R σ : Type*} [CommRing R] [Algebra ℝ R]
    {g : MvPolynomial σ ℝ →ₐ[ℝ] R} (hg : Function.Surjective g) :
    Function.Surjective (evalQuaternion g) := by
  rintro ⟨r₀, r₁, r₂, r₃⟩
  obtain ⟨c₀, rfl⟩ := hg r₀
  obtain ⟨c₁, rfl⟩ := hg r₁
  obtain ⟨c₂, rfl⟩ := hg r₂
  obtain ⟨c₃, rfl⟩ := hg r₃
  refine ⟨∑ l : Fin 4,
    centralPolyAlgHom σ (![c₀, c₁, c₂, c₃] l) * basisQuat ℝ l, ?_⟩
  rw [Fin.sum_univ_four, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    evalQuaternion_centralPolyAlgHom, evalQuaternion_centralPolyAlgHom,
    evalQuaternion_centralPolyAlgHom, evalQuaternion_centralPolyAlgHom]
  simp only [basisQuat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_one, evalQuaternion_single, ← MvPolynomial.one_def, Quaternion.coe_one,
    one_mul, Quaternion.mapRingHom_basisI, Quaternion.mapRingHom_basisJ,
    Quaternion.mapRingHom_basisK]
  ext <;> simp

/-- If the kernel of `g : MvPolynomial σ ℝ →ₐ[ℝ] R` contracts into a left ideal `P` of
`AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)` along `centralPolyAlgHom`, then
`RingHom.ker (evalQuaternion g).toRingHom ≤ P`. -/
theorem ker_evalQuaternion_le_of_comap {R σ : Type*} [CommRing R] [Algebra ℝ R]
    (P : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (g : MvPolynomial σ ℝ →ₐ[ℝ] R)
    (hker : RingHom.ker g.toRingHom ≤ P.comap (centralPolyAlgHom σ).toRingHom) :
    RingHom.ker (evalQuaternion g).toRingHom ≤ P := by
  intro F hF
  rw [RingHom.mem_ker] at hF
  change evalQuaternion g F = 0 at hF
  rw [evalQuaternion_eq_mk_coordMvPoly] at hF
  have hc : ∀ l : Fin 4, coordMvPoly l F ∈ P.comap (centralPolyAlgHom σ).toRingHom := fun l ↦ by
    apply hker
    rw [RingHom.mem_ker]
    fin_cases l
    · exact congrArg QuaternionAlgebra.re hF
    · exact congrArg QuaternionAlgebra.imI hF
    · exact congrArg QuaternionAlgebra.imJ hF
    · exact congrArg QuaternionAlgebra.imK hF
  rw [eq_sum_centralPolyAlgHom_coordMvPoly_mul F, Fin.sum_univ_four]
  refine P.add_mem (P.add_mem (P.add_mem ?_ ?_) ?_) ?_ <;>
    · rw [centralPolyAlgHom_mem_center]; exact P.mul_mem_left _ (hc _)

/-- On real scalar tuples `fun s ↦ (r s : ℍ[ℝ])`, `commEval` agrees with `evalQuaternion` at
`MvPolynomial.aeval r`. -/
theorem commEval_coe_eq_evalQuaternion {σ : Type*} (r : σ → ℝ)
    (F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)) :
    commEval (fun s ↦ (r s : ℍ[ℝ])) F = evalQuaternion (MvPolynomial.aeval r) F := by
  have hp : (fun s ↦ (r s : ℍ[ℝ])) ∈ commPointSet ℍ[ℝ] σ := fun a b ↦ by
    rw [← Quaternion.coe_mul, mul_comm, Quaternion.coe_mul]
  have hmon : ∀ m : σ →₀ ℕ,
      (((m.prod fun s k ↦ r s ^ k : ℝ) : ℍ[ℝ])) =
        commMonomialEval (fun s ↦ (r s : ℍ[ℝ])) hp m := by
    intro m
    induction m using Finsupp.induction with
    | zero =>
      rw [Finsupp.prod_zero_index, Quaternion.coe_one, commMonomialEval_zero]
    | single_add a b m ha hb ih =>
      have hs : (Finsupp.single a b).prod (fun s k ↦ r s ^ k) = r a ^ b :=
        Finsupp.prod_single_index (pow_zero (r a))
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        hs, Quaternion.coe_mul, Quaternion.coe_pow, ih,
        commMonomialEval_add, commMonomialEval_single]
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [commEval_add, map_add, hf, hg]
  | single m q =>
    rw [commEval_single hp, evalQuaternion_single, MvPolynomial.aeval_monomial,
      Algebra.algebraMap_self, RingHom.id_apply, one_mul]
    have hq : Quaternion.mapRingHom (RingHom.id ℝ) q = q := by ext <;> simp
    rw [hq, ← hmon m]
    ext <;> simp [mul_comm]

/-- Complex $2 \times 2$ matrix evaluation homomorphism `AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ) →ₐ[ℝ]
Matrix (Fin 2) (Fin 2) ℂ` at a tuple `z : σ → ℂ`. -/
noncomputable def evalToComplexMatrix {σ : Type*} (z : σ → ℂ) :
    AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (Quaternion.complexQuaternionEquivMatrix.toAlgHom.restrictScalars ℝ).comp
    (evalQuaternion (MvPolynomial.aeval z))

/-- Factorization of `AddMonoidAlgebra.evalToComplexMatrix` through `ℍ[ℂ]`. -/
theorem evalToComplexMatrix_def {σ : Type*} (z : σ → ℂ) :
    evalToComplexMatrix z =
      (Quaternion.complexQuaternionEquivMatrix.toAlgHom.restrictScalars ℝ).comp
        (evalQuaternion (MvPolynomial.aeval z)) :=
  rfl

/-- Evaluation of `single m q` under `AddMonoidAlgebra.evalToComplexMatrix z`. -/
@[simp]
theorem evalToComplexMatrix_single {σ : Type*} (z : σ → ℂ) (m : σ →₀ ℕ) (q : ℍ[ℝ]) :
    evalToComplexMatrix z (single m q) =
      (∏ s ∈ m.support, z s ^ m s) • Quaternion.toComplexMatrix q := by
  change Quaternion.complexQuaternionEquivMatrix
    (evalQuaternion (MvPolynomial.aeval z) (single m q)) = _
  rw [evalQuaternion_single, MvPolynomial.aeval_monomial, map_one, one_mul]
  have h1 : (((m.prod fun i k ↦ z i ^ k : ℂ) : ℍ[ℂ]) *
      Quaternion.mapRingHom (algebraMap ℝ ℂ) q) =
      (∏ s ∈ m.support, z s ^ m s) • Quaternion.toComplex q := by
    rw [← Quaternion.toComplex_def]
    ext <;> simp [Finsupp.prod, zero_mul, sub_zero, add_zero]
  rw [h1, map_smul, Quaternion.complexQuaternionEquivMatrix_toComplex]

/-- Kernel containment for `AddMonoidAlgebra.evalToComplexMatrix` from central contraction. -/
theorem ker_evalToComplexMatrix_le_of_comap {σ : Type*}
    (P : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) (z : σ → ℂ)
    (hker : RingHom.ker (MvPolynomial.aeval (R := ℝ) z).toRingHom ≤
      P.comap (centralPolyAlgHom σ).toRingHom) :
    RingHom.ker (evalToComplexMatrix z).toRingHom ≤ P := by
  intro F hF
  apply ker_evalQuaternion_le_of_comap P (MvPolynomial.aeval (R := ℝ) z) hker
  rw [RingHom.mem_ker] at hF ⊢
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalToComplexMatrix_def, AlgHom.comp_apply] at hF
  exact Quaternion.complexQuaternionEquivMatrix.injective (by simpa using hF)

/-- Surjectivity of `AddMonoidAlgebra.evalToComplexMatrix z` whenever some coordinate `z s₀` has
nonzero imaginary part. -/
theorem evalToComplexMatrix_surjective {σ : Type*} {z : σ → ℂ} {s₀ : σ} (hs₀ : (z s₀).im ≠ 0) :
    Function.Surjective (evalToComplexMatrix z) := by
  have hg : Function.Surjective (MvPolynomial.aeval (R := ℝ) z) := by
    intro w
    have hI : Complex.I ∈ (MvPolynomial.aeval (R := ℝ) z).range := by
      let r : ℝ := (z s₀).re
      let imv : ℝ := (z s₀).im
      have hx : z s₀ ∈ (MvPolynomial.aeval (R := ℝ) z).range :=
        ⟨MvPolynomial.X s₀, MvPolynomial.aeval_X z s₀⟩
      have hr : (r : ℂ) ∈ (MvPolynomial.aeval (R := ℝ) z).range :=
        ⟨MvPolynomial.C r, MvPolynomial.aeval_C z r⟩
      have him_range : ((imv⁻¹ : ℝ) : ℂ) • (z s₀ - (r : ℂ)) ∈
          (MvPolynomial.aeval (R := ℝ) z).range :=
        Subalgebra.smul_mem _ ((MvPolynomial.aeval (R := ℝ) z).range.sub_mem hx hr) imv⁻¹
      have heq : ((imv⁻¹ : ℝ) : ℂ) • (z s₀ - (r : ℂ)) = Complex.I := by
        apply Complex.ext
        · simp [r, Complex.mul_re]
        · simp [imv, hs₀]
      rwa [heq] at him_range
    have hw : w = algebraMap ℝ ℂ w.re + w.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [hw]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ w.re) (Subalgebra.smul_mem _ hI w.im)
  intro M
  obtain ⟨q, hq⟩ := Quaternion.complexQuaternionEquivMatrix.surjective M
  obtain ⟨F, rfl⟩ := evalQuaternion_surjective hg q
  refine ⟨F, ?_⟩
  rw [evalToComplexMatrix_def, AlgHom.comp_apply]
  exact hq

private lemma exists_specialUnitary_unit_quaternion_mulVec {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ (r : ℝ) (u : ℍ[ℝ]) (U : Matrix (Fin 2) (Fin 2) ℂ),
      0 < r ∧ u ∈ unitary ℍ[ℝ] ∧ U = Quaternion.toComplexMatrix u ∧
        U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        U *ᵥ (![1, 0] : Fin 2 → ℂ) = ((r⁻¹ : ℝ) : ℂ) • v := by
  let r : ℝ := Real.sqrt (Complex.normSq (v 0) + Complex.normSq (v 1))
  have hr_pos : 0 < r := by
    refine Real.sqrt_pos.mpr ?_
    have hne : Complex.normSq (v 0) + Complex.normSq (v 1) ≠ 0 := by
      intro h0
      have hnonneg0 := Complex.normSq_nonneg (v 0)
      have hnonneg1 := Complex.normSq_nonneg (v 1)
      have hv0 : v 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have hv1 : v 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      exact hv (by ext i; fin_cases i <;> simp [hv0, hv1])
    exact lt_of_le_of_ne
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hne.symm
  have hr0 : r ≠ 0 := hr_pos.ne'
  let w : Fin 2 → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
  have hw_norm : star (w 0) * w 0 + star (w 1) * w 1 = 1 := by
    have hsum : Complex.normSq (v 0) + Complex.normSq (v 1) = r ^ 2 :=
      (Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))).symm
    have hmul : ∀ i : Fin 2, star (w i) * w i = ((r⁻¹ ^ 2 * Complex.normSq (v i) : ℝ) : ℂ) :=
      fun i ↦ by
        have hwi : w i = ((r⁻¹ : ℝ) : ℂ) * v i := rfl
        rw [hwi, star_mul, Complex.star_def, Complex.conj_ofReal]
        rw [show (starRingEnd ℂ (v i) * ((r⁻¹ : ℝ) : ℂ)) * (((r⁻¹ : ℝ) : ℂ) * v i) =
            ((r⁻¹ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (v i) * v i) by
          rw [Complex.ofReal_pow]; ring]
        rw [Complex.ofReal_mul]
        congr 1
        apply Complex.ext
        · simp [Complex.normSq_apply]
        · simp; ring
    rw [hmul 0, hmul 1, ← Complex.ofReal_add, ← mul_add, hsum, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hr0), Complex.ofReal_one]
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![ ![w 0, -star (w 1)], ![w 1, star (w 0)] ]
  have hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.mul_apply,
          Matrix.star_apply, Fin.sum_univ_two, U, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, star_neg, star_star] <;>
        first
        | linear_combination hw_norm
        | ring
    · rw [Matrix.det_fin_two]
      simp only [U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hw_norm
  obtain ⟨u, hu_mem, hu⟩ := Quaternion.exists_eq_toComplexMatrix_of_mem_specialUnitaryGroup hU
  refine ⟨r, u, U, hr_pos, hu_mem, hu.symm, hU, ?_⟩
  ext i
  fin_cases i <;> simp [U, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **SU(2) point extraction.** Given any complex tuple `z : σ → ℂ` and nonzero vector
`v : Fin 2 → ℂ`, normalizing `v` and lifting to `u ∈ unitary ℍ[ℝ]` yields a commuting point
`p ∈ commPointSet ℍ[ℝ] σ` such that `commEval p F = 0 ↔ evalToComplexMatrix z F *ᵥ v = 0` for
every polynomial `F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ)`. -/
theorem exists_commPointSet_commEval_eq_zero_iff_mulVec_eq_zero {σ : Type*} (z : σ → ℂ)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ p ∈ commPointSet ℍ[ℝ] σ,
      ∀ F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ),
        commEval p F = 0 ↔ evalToComplexMatrix z F *ᵥ v = 0 := by
  classical
  obtain ⟨r, u, U, hr_pos, hu_mem, hUu, hU, hUe₀⟩ :=
    exists_specialUnitary_unit_quaternion_mulVec hv
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hu0 : u ≠ 0 := fun h0 ↦
    (one_ne_zero (α := ℝ)) (by
      have h1 := (Quaternion.mem_unitary_iff_normSq_eq_one u).mp hu_mem
      simp [h0] at h1)
  let w : Fin 2 → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
  have hw0 : w ≠ 0 := fun h0 ↦ hv <| (smul_eq_zero.mp h0).resolve_left
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr0))
  let qz : σ → ℍ[ℝ] := fun s ↦ ⟨(z s).re, (z s).im, 0, 0⟩
  let p : σ → ℍ[ℝ] := fun s ↦ u * qz s * u⁻¹
  have hp_comm : p ∈ commPointSet ℍ[ℝ] σ := by
    intro a b
    have hqz : qz a * qz b = qz b * qz a := by ext <;> simp [qz] <;> ring
    calc
      p a * p b = u * qz a * (u⁻¹ * u) * qz b * u⁻¹ := by simp only [p, mul_assoc]
      _ = u * (qz a * qz b) * u⁻¹ := by simp [inv_mul_cancel₀ hu0, mul_assoc]
      _ = u * (qz b * qz a) * u⁻¹ := by rw [hqz]
      _ = u * qz b * (u⁻¹ * u) * qz a * u⁻¹ := by simp [inv_mul_cancel₀ hu0, mul_assoc]
      _ = p b * p a := by simp only [p, mul_assoc]
  have hUi : Quaternion.toComplexMatrix u⁻¹ = U⁻¹ := by
    have hmat : U * Quaternion.toComplexMatrix u⁻¹ = 1 := by
      rw [hUu, ← map_mul, mul_inv_cancel₀ hu0, map_one]
    exact (Matrix.inv_eq_right_inv hmat).symm
  have hp_mulVec : ∀ s : σ, Quaternion.toComplexMatrix (p s) *ᵥ w = z s • w := by
    intro s
    have hqz_e₀ : Quaternion.toComplexMatrix (qz s) *ᵥ ![1, 0] = z s • (![1, 0] : Fin 2 → ℂ) := by
      rw [Quaternion.toComplexMatrix_apply]
      ext i
      fin_cases i <;>
        simp [qz, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.re_add_im]
    have hUdet : U.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hU).2
    have hUinvU : U⁻¹ *ᵥ (U *ᵥ ![1, 0]) = ![1, 0] := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hUdet ▸ isUnit_one), Matrix.one_mulVec]
    calc
      Quaternion.toComplexMatrix (p s) *ᵥ w
          = (U * Quaternion.toComplexMatrix (qz s) * U⁻¹) *ᵥ (U *ᵥ ![1, 0]) := by
            rw [show w = U *ᵥ ![1, 0] from hUe₀.symm]
            simp only [p, map_mul, ← hUu, hUi]
      _ = (U * Quaternion.toComplexMatrix (qz s)) *ᵥ (U⁻¹ *ᵥ (U *ᵥ ![1, 0])) := by
            rw [← Matrix.mulVec_mulVec]
      _ = (U * Quaternion.toComplexMatrix (qz s)) *ᵥ ![1, 0] := by rw [hUinvU]
      _ = U *ᵥ (Quaternion.toComplexMatrix (qz s) *ᵥ ![1, 0]) := by
            rw [← Matrix.mulVec_mulVec]
      _ = U *ᵥ (z s • (![1, 0] : Fin 2 → ℂ)) := by rw [hqz_e₀]
      _ = z s • (U *ᵥ ![1, 0]) := Matrix.mulVec_smul U (z s) ![1, 0]
      _ = z s • w := by rw [hUe₀]
  have hmon_mulVec : ∀ m : σ →₀ ℕ,
      Quaternion.toComplexMatrix (commMonomialEval p hp_comm m) *ᵥ w =
        (∏ s ∈ m.support, z s ^ m s) • w := by
    intro m
    induction m using Finsupp.induction with
    | zero => simp
    | single_add s n m hs hns ih =>
      rw [commMonomialEval_add, commMonomialEval_single, map_mul, ← Matrix.mulVec_mulVec]
      have hpow : ∀ k : ℕ, Quaternion.toComplexMatrix (p s ^ k) *ᵥ w = z s ^ k • w := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec, ihk, Matrix.mulVec_smul, hp_mulVec,
            smul_smul, mul_comm (z s ^ k), ← pow_succ']
      rw [ih, Matrix.mulVec_smul, hpow n, smul_smul]
      congr 1
      have hdisj : Disjoint (Finsupp.single s n).support m.support := by
        rw [Finsupp.support_single s hns]
        exact Finset.disjoint_singleton_left.mpr hs
      have hsup : (Finsupp.single s n + m).support = insert s m.support := by
        rw [Finsupp.support_add_eq hdisj, Finsupp.support_single s hns]
        rfl
      rw [hsup, Finset.prod_insert hs, add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hs, add_zero, mul_comm (z s ^ n)]
      refine congrArg (· * z s ^ n) (Finset.prod_congr rfl fun t ht ↦ ?_)
      have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
      simp [hts.symm]
  have heval_eq : ∀ F : AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ),
      evalToComplexMatrix z F *ᵥ w = Quaternion.toComplexMatrix (commEval p F) *ᵥ w := by
    intro F
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Matrix.add_mulVec, hf, hg, commEval_add, map_add, Matrix.add_mulVec]
    | single m q =>
      rw [evalToComplexMatrix_single, Matrix.smul_mulVec, commEval_single hp_comm,
        map_mul, ← Matrix.mulVec_mulVec, hmon_mulVec]
      exact (Matrix.mulVec_smul (Quaternion.toComplexMatrix q) (∏ s ∈ m.support, z s ^ m s) w).symm
  refine ⟨p, hp_comm, fun F ↦ ?_⟩
  constructor
  · intro h0
    rw [show v = ((r : ℝ) : ℂ) • w by simp [w, smul_smul, mul_inv_cancel₀ hr0]]
    rw [Matrix.mulVec_smul, heval_eq F, h0, map_zero, Matrix.zero_mulVec, smul_zero]
  · intro hFv
    have hFw : Quaternion.toComplexMatrix (commEval p F) *ᵥ w = 0 := by
      rw [← heval_eq F, show w = ((r⁻¹ : ℝ) : ℂ) • v from rfl, Matrix.mulVec_smul, hFv, smul_zero]
    by_contra hq0
    have hdet : (Quaternion.toComplexMatrix (commEval p F)).det ≠ 0 := by
      rw [Quaternion.det_toComplexMatrix, Complex.ofReal_ne_zero]
      exact mt Quaternion.normSq_eq_zero.mp hq0
    have h0' := congrArg (fun u' ↦ (Quaternion.toComplexMatrix (commEval p F))⁻¹ *ᵥ u') hFw
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0'
    exact hw0 h0'

end EvalHom

end AddMonoidAlgebra

/-! ### Left Ideals of Quaternion Algebras Over Fields of Characteristic `≠ 2` -/

namespace Quaternion

section LeftIdealDim

private def quatEquivFin4 (R : Type*) [CommRing R] : ℍ[R] ≃ₗ[R] (Fin 4 → R) where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv q := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- Over any field `K`, the Hamilton quaternion algebra `ℍ[K]` has `K`-dimension `4`. -/
theorem finrank_quaternion_eq_four (K : Type*) [Field K] :
    Module.finrank K ℍ[K] = 4 :=
  (quatEquivFin4 K).finrank_eq.trans (Module.finrank_fin_fun K)

private def dot4Bilin (K : Type*) [Field K] : ℍ[K] →ₗ[K] Module.Dual K ℍ[K] where
  toFun x :=
    { toFun := fun y ↦ x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK
      map_add' y₁ y₂ := by simp; ring
      map_smul' c y := by simp; ring }
  map_add' x₁ x₂ := by ext y; simp; ring
  map_smul' c x := by ext y; simp; ring

private lemma dot4Bilin_apply_self {K : Type*} [Field K] (x : ℍ[K]) :
    dot4Bilin K x x = x.normSq := by
  simp only [dot4Bilin, LinearMap.coe_mk, AddHom.coe_mk, normSq_def']
  ring

private lemma dot4Bilin_injective {K : Type*} [Field K] : Function.Injective (dot4Bilin K) := by
  intro x₁ x₂ h
  have h1 := LinearMap.congr_fun h 1
  have hi := LinearMap.congr_fun h (basisI K)
  have hj := LinearMap.congr_fun h (basisJ K)
  have hk := LinearMap.congr_fun h (basisK K)
  simp only [dot4Bilin, LinearMap.coe_mk, AddHom.coe_mk, re_one, imI_one, imJ_one, imK_one,
    re_basisI, imI_basisI, imJ_basisI, imK_basisI, re_basisJ, imI_basisJ, imJ_basisJ, imK_basisJ,
    re_basisK, imI_basisK, imJ_basisK, imK_basisK, mul_one, mul_zero, add_zero, zero_add]
    at h1 hi hj hk
  ext <;> assumption

private lemma dot4Bilin_eq_zero_of_normSq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {x y : ℍ[K]} (hx : x.normSq = 0) (hy : y.normSq = 0) (hxy : (x + y).normSq = 0) :
    dot4Bilin K x y = 0 := by
  rw [← dot4Bilin_apply_self] at hxy
  simp only [map_add, LinearMap.add_apply, dot4Bilin_apply_self, hx, hy] at hxy
  have hsym : dot4Bilin K y x = dot4Bilin K x y := by
    simp only [dot4Bilin, LinearMap.coe_mk, AddHom.coe_mk]; ring
  rw [hsym] at hxy
  have htwo : 2 * dot4Bilin K x y = 0 := by linear_combination hxy
  exact (mul_eq_zero.mp htwo).resolve_left h2

/-- Over a field `K` with `2 ≠ 0`, if `x`, `y`, and `x + y` are isotropic (`normSq = 0`), then every
`K`-linear combination `a • x + b • y` has reduced norm `0`. -/
theorem normSq_smul_add_smul_eq_zero_of_add {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {x y : ℍ[K]} (hx : x.normSq = 0) (hy : y.normSq = 0) (hxy : (x + y).normSq = 0) (a b : K) :
    (a • x + b • y).normSq = 0 := by
  have hdot := dot4Bilin_eq_zero_of_normSq h2 hx hy hxy
  have hsym : dot4Bilin K y x = 0 := by
    rw [show dot4Bilin K y x = dot4Bilin K x y from by
      simp only [dot4Bilin, LinearMap.coe_mk, AddHom.coe_mk]; ring, hdot]
  rw [← dot4Bilin_apply_self]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    dot4Bilin_apply_self, hdot, hsym, hx, hy, mul_zero, add_zero]

private lemma finrank_isotropic_le_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {W : Submodule K ℍ[K]} (hiso : ∀ w ∈ W, w.normSq = 0) :
    Module.finrank K W ≤ 2 := by
  have hdot : ∀ x ∈ W, ∀ y ∈ W, dot4Bilin K x y = 0 := fun x hx y hy ↦
    dot4Bilin_eq_zero_of_normSq h2 (hiso x hx) (hiso y hy) (hiso (x + y) (W.add_mem hx hy))
  let Φ : ℍ[K] →ₗ[K] Module.Dual K W := W.subtype.dualMap.comp (dot4Bilin K)
  have hW_ker : W ≤ LinearMap.ker Φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext y
    exact hdot x hx y.val y.property
  have hbij : Function.Bijective (dot4Bilin K) :=
    ⟨dot4Bilin_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp dot4Bilin_injective⟩
  have hsurj : Function.Surjective Φ := by
    obtain ⟨U, hWU⟩ := W.exists_isCompl
    intro g
    obtain ⟨x, hx⟩ := hbij.2 (g.comp (W.projectionOnto U hWU))
    refine ⟨x, ?_⟩
    ext w
    change dot4Bilin K x w.val = g w
    rw [hx]
    change g (W.projectionOnto U hWU w.val) = g w
    rw [Submodule.projectionOnto_apply_left hWU w]
  have hrk : Module.finrank K (LinearMap.range Φ) = Module.finrank K W := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrk, finrank_quaternion_eq_four] at hrn
  have hle := Submodule.finrank_mono hW_ker
  omega

/-- Over a field `K` with `2 ≠ 0`, every proper left ideal `J` of `ℍ[K]` satisfies
`Module.finrank K J ≤ 2`. -/
theorem finrank_leftIdeal_le_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {J : Ideal ℍ[K]} (hJ : J ≠ ⊤) :
    Module.finrank K (J.restrictScalars K) ≤ 2 := by
  refine finrank_isotropic_le_two h2 fun w hw ↦ ?_
  by_contra hnorm
  obtain ⟨u, rfl⟩ := isUnit_iff_normSq_ne_zero.mpr hnorm
  exact hJ ((Ideal.eq_top_iff_one J).mpr (by simpa using J.mul_mem_left (u⁻¹ : _) hw))

/-- Over a field `K` with `2 ≠ 0`, every nonzero proper left ideal `J` of `ℍ[K]` satisfies
`Module.finrank K J = 2`. -/
theorem finrank_leftIdeal_eq_two_of_ne_bot {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {J : Ideal ℍ[K]} (hbot : J ≠ ⊥) (htop : J ≠ ⊤) :
    Module.finrank K (J.restrictScalars K) = 2 := by
  have hle : Module.finrank K (J.restrictScalars K) ≤ 2 := finrank_leftIdeal_le_two h2 htop
  obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let mulRightX : ℍ[K] →ₗ[K] ℍ[K] :=
    { toFun := fun y ↦ y * x
      map_add' y₁ y₂ := add_mul y₁ y₂ x
      map_smul' c y := by simp }
  let Kx : Ideal ℍ[K] :=
    { carrier := {y : ℍ[K] | y * x = 0}
      zero_mem' := zero_mul x
      add_mem' ha hb := by change (_ + _) * x = 0; rw [add_mul, ha, hb, add_zero]
      smul_mem' r y hy := by
        change (r • y) * x = 0
        rw [smul_eq_mul, mul_assoc, hy, mul_zero] }
  have hKx_top : Kx ≠ ⊤ := by
    intro htop'
    have h1 : (1 : ℍ[K]) ∈ Kx := htop' ▸ Submodule.mem_top
    exact hx0 (by simpa [Kx] using h1)
  have hker_le : Module.finrank K (LinearMap.ker mulRightX) ≤ 2 := by
    change Module.finrank K (Kx.restrictScalars K) ≤ 2
    exact finrank_leftIdeal_le_two h2 hKx_top
  have hrn := LinearMap.finrank_range_add_finrank_ker mulRightX
  rw [finrank_quaternion_eq_four] at hrn
  have hrange_le : LinearMap.range mulRightX ≤ J.restrictScalars K := by
    rintro _ ⟨y, rfl⟩
    exact J.mul_mem_left y hxJ
  have hge : 2 ≤ Module.finrank K (J.restrictScalars K) := by
    have h1 := Submodule.finrank_mono hrange_le
    omega
  omega

/-- Over a field `K` with `2 ≠ 0`, every completely prime left ideal `P` of `ℍ[K]` is a maximal
left ideal. -/
theorem isMaximal_of_isCompletelyPrimeLeft {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {P : Ideal ℍ[K]} (hP : P.IsCompletelyPrimeLeft) : P.IsMaximal := by
  by_cases hbot : P = ⊥
  · rw [hbot]
    refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ zero_ne_one (Ideal.mem_bot.mp h1).symm, ?_⟩
    intro J z _ hz hJ
    have hznorm : z.normSq ≠ 0 := by
      intro h0
      have hmul : z * star z = 0 := by rw [self_mul_star, h0, Quaternion.coe_zero]
      have hid : ∀ p ∈ P, p * star z ∈ P := fun p hp ↦ by
        rw [hbot, Submodule.mem_bot] at hp ⊢
        rw [hp, zero_mul]
      have hmulP : z * star z ∈ P := by
        rw [hmul, hbot]
        exact Submodule.zero_mem ⊥
      rcases hP.mem_or_mem_of_rightMul hid hmulP with h1 | h2'
      · exact hz (hbot ▸ h1)
      · rw [hbot] at h2'
        exact hz (by simpa [Ideal.mem_bot] using congrArg star h2')
    obtain ⟨u, rfl⟩ := isUnit_iff_normSq_ne_zero.mpr hznorm
    simpa using J.mul_mem_left (u⁻¹ : _) hJ
  · refine Ideal.isMaximal_iff.mpr ⟨(Ideal.ne_top_iff_one P).mp hP.ne_top, ?_⟩
    intro J x hPJ hxP hxJ
    by_contra h1J
    have hP2 := finrank_leftIdeal_eq_two_of_ne_bot h2 hbot hP.ne_top
    have hJbot : J ≠ ⊥ := fun hb ↦
      hxP (by rw [hb] at hxJ; rw [Ideal.mem_bot.mp hxJ]; exact P.zero_mem)
    have hJ2 := finrank_leftIdeal_eq_two_of_ne_bot h2 hJbot ((Ideal.ne_top_iff_one J).mpr h1J)
    have hle : P.restrictScalars K ≤ J.restrictScalars K := hPJ
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hP2, hJ2])
    exact hxP (show x ∈ P.restrictScalars K from heq ▸ hxJ)

end LeftIdealDim

end Quaternion
