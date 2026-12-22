module

public import PaperLib.Algebra.BrauerGroup.Involution
public import TauCeti.Algebra.Quaternion.CentralSimple
public import TauCeti.FieldTheory.Galois.Complex

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.LinearAlgebra.Matrix.Hermitian
import TauCeti.Algebra.CrossedProduct.BaseChange.Naturality
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.Algebra.Subalgebra.Center.DividedCommutator

/-!
# Orthogonal, Symplectic, and Unitary Involutions on Central Simple Algebras

Symmetrized dimensions, Skolem--Noether matrix adjoint classification, scalar-extension and
tensor-product parity laws, degree-parity obstructions, matrix and quaternion witnesses, and
characteristic-free unitary Galois descent.

## Main declarations

* `PaperLib.Matrix.finrank_selfAdjoint`, `PaperLib.Matrix.finrank_skewAdjoint`,
  `PaperLib.Matrix.exists_unit_transpose_eq_of_starModule`,
  `PaperLib.Matrix.transpose_eq_iff_finrank_selfAdjoint`,
  `PaperLib.Matrix.transpose_eq_neg_iff_finrank_selfAdjoint`: matrix symmetrized dimensions and
  Skolem--Noether classification of first-kind matrix involutions.
* `PaperLib.Algebra.IsOrthogonalInvolution`, `PaperLib.Algebra.IsSymplecticInvolution`,
  `PaperLib.Algebra.IsUnitaryInvolution`: orthogonal, symplectic, and unitary involutions.
* `PaperLib.Algebra.isOrthogonalInvolution_or_isSymplecticInvolution`,
  `PaperLib.Algebra.not_isOrthogonalInvolution_and_isSymplecticInvolution`,
  `PaperLib.Algebra.isOrthogonalInvolution_baseChange_iff`,
  `PaperLib.Algebra.isSymplecticInvolution_baseChange_iff`,
  `PaperLib.Algebra.even_deg_of_isSymplecticInvolution`,
  `PaperLib.Algebra.deg_eq_one_of_divisionRing_of_odd_deg`: dichotomy, scalar extension,
  even-degree obstruction, and odd-degree division rigidity.
* `PaperLib.Algebra.selfAdjointTensorEquiv`,
  `PaperLib.Algebra.isOrthogonalInvolution_tensorProduct_iff`,
  `PaperLib.Algebra.isSymplecticInvolution_tensorProduct_iff`: tensor-product parity laws.
* `PaperLib.Algebra.isOrthogonalInvolution_matrix`, `PaperLib.Matrix.symplecticStarRing`,
  `PaperLib.Algebra.isSymplecticInvolution_matrix_symplectic`,
  `PaperLib.Algebra.isSymplecticInvolution_quaternionAlgebra`,
  `PaperLib.Algebra.unitarySelfAdjointEquiv`,
  `PaperLib.Algebra.finrank_selfAdjoint_eq_deg_sq_of_isUnitaryInvolution`,
  `PaperLib.Algebra.finrank_real_selfAdjoint_complex_matrix`: matrix/quaternion witnesses and
  characteristic-free unitary Galois descent.
-/

public section

open scoped TensorProduct Matrix Quaternion
section NatHelpers
private lemma nat_div2_sum (d : ℕ) : d * (d + 1) / 2 + d * (d - 1) / 2 = d * d := by
  have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
  rcases d with _ | n; · simp
  simp only [Nat.add_sub_cancel] at h2 ⊢
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [Nat.mul_add, h1, h2]; ring)

private lemma nat_div2_ne (d : ℕ) [NeZero d] : d * (d + 1) / 2 ≠ d * (d - 1) / 2 := by
  have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
  intro heq; have h3 : d * (d - 1) = d * (d + 1) := h2.symm.trans (heq ▸ h1)
  rcases d with _ | n; · exact NeZero.ne 0 rfl
  simp only [Nat.add_sub_cancel] at h3
  exact (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos n)).ne h3

private lemma card_lt_fin_prod (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d * (d - 1) / 2 := by
  let e : {p : Fin d × Fin d // p.1 < p.2} ≃ Σ j : Fin d, Fin j.val :=
    ⟨fun ⟨⟨i, j⟩, h⟩ ↦ ⟨j, ⟨i.val, h⟩⟩, fun ⟨j, i⟩ ↦ ⟨(⟨i.val, i.isLt.trans j.isLt⟩, j), i.isLt⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ n) d, Finset.sum_range_id]
end NatHelpers

/-! ### 1. Adjoint matrix involutions and symmetrized dimensions -/

namespace PaperLib.Matrix
open _root_.Matrix
section TransposeDimensions
attribute [local instance] starRingOfComm
local instance instTrivialStarTransposeDim {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

/-- Over `(2 : E) ≠ 0`, `skewAdjoint (Matrix (Fin d) (Fin d) E)` has dimension `d * (d - 1) / 2`. -/
theorem finrank_skewAdjoint {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) (d : ℕ) :
    Module.finrank E (skewAdjoint (Matrix (Fin d) (Fin d) E)) = d * (d - 1) / 2 := by
  let e : skewAdjoint (Matrix (Fin d) (Fin d) E) ≃ₗ[E] ({p : Fin d × Fin d // p.1 < p.2} → E) :=
    ⟨⟨⟨fun M p ↦ M.val p.val.1 p.val.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
     fun f ↦ ⟨_root_.Matrix.of fun i j ↦
       if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0, by
         rw [skewAdjoint.mem_iff]; ext i j
         change star (if h : j < i then f ⟨(j, i), h⟩
             else if h' : i < j then -f ⟨(i, j), h'⟩ else 0) =
           -(if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0)
         rw [star_trivial]; by_cases hij : i < j
         · simp [hij, not_lt_of_gt hij]
         · by_cases hji : j < i <;> simp [hij, hji]⟩,
     fun M ↦ by
       ext i j; have hM (a b) : M.val b a = -M.val a b :=
           congrFun (congrFun (M.property : M.valᵀ = -M.val) a) b
       change (if h : i < j then M.val i j else if h' : j < i then -M.val j i else 0) = M.val i j
       by_cases hij : i < j; · simp [hij]
       by_cases hji : j < i; · simp [hij, hji, hM i j]
       have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
       subst heq; simp only [lt_irrefl, ↓reduceDIte]
       exact ((mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr (hM i i) :
         (2 : E) * M.val i i = 0)).resolve_left h2).symm,
     fun f ↦ by
       ext ⟨⟨i, j⟩, hij⟩
       change (if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0) = _
       simp [hij]⟩
  rw [e.finrank_eq, Module.finrank_pi, card_lt_fin_prod]

/-- Over `(2 : E) ≠ 0`, `selfAdjoint (Matrix (Fin d) (Fin d) E)` has dimension `d * (d + 1) / 2`. -/
theorem finrank_selfAdjoint {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) (d : ℕ) :
    Module.finrank E (selfAdjoint (Matrix (Fin d) (Fin d) E)) = d * (d + 1) / 2 := by
  let _ : Invertible (2 : E) := invertibleOfNonzero h2
  have _ : FiniteDimensional E (selfAdjoint (Matrix (Fin d) (Fin d) E)) :=
    inferInstanceAs (FiniteDimensional E (selfAdjoint.submodule E (Matrix (Fin d) (Fin d) E)))
  have _ : FiniteDimensional E (skewAdjoint (Matrix (Fin d) (Fin d) E)) :=
    inferInstanceAs (FiniteDimensional E (skewAdjoint.submodule E (Matrix (Fin d) (Fin d) E)))
  have h := (StarModule.decomposeProdAdjoint E (Matrix (Fin d) (Fin d) E)).finrank_eq
  rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one,
    finrank_skewAdjoint h2 d, ← nat_div2_sum d] at h; omega
end TransposeDimensions
section AdjointClassification
attribute [local instance] starRingOfComm
local instance instTrivialStarAdjointClass {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

private def transposeAntiAut (R : Type*) [CommSemiring R] (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n R ≃ₐ[R] (Matrix n n R)ᵐᵒᵖ :=
  let _ : StarModule R R := ⟨fun _ _ ↦ rfl⟩; (AlgEquiv.ofStarAlg R R).antiAutMatrix n

private lemma unop_transposeAntiAut_apply {R : Type*} [CommSemiring R] {n : Type*} [Fintype n]
    [DecidableEq n] (X : Matrix n n R) : (transposeAntiAut R n X).unop = Xᵀ := by
  ext; rw [transposeAntiAut, AlgEquiv.unop_antiAutMatrix_apply, AlgEquiv.unop_ofStarAlg_apply]; rfl
section ArbitraryMatrixStar
attribute [local instance 2000] StarRing.toStarAddMonoid StarAddMonoid.toInvolutiveStar
  InvolutiveStar.toStar
private lemma matrix_eq_smul_of_forall_conj_eq {E : Type*} [Field E] {d : ℕ} [NeZero d]
    {U V : (Matrix (Fin d) (Fin d) E)ˣ}
    (hUV : ∀ X : Matrix (Fin d) (Fin d) E, U.val * Xᵀ * U⁻¹.val = V.val * Xᵀ * V⁻¹.val) :
    ∃ c : Eˣ, (U : Matrix (Fin d) (Fin d) E) = (c : E) • (V : Matrix (Fin d) (Fin d) E) := by
  let eT := transposeAntiAut E (Fin d)
  have _ : Algebra.IsCentral E (Matrix (Fin d) (Fin d) E) := Algebra.IsCentral.matrix E E (Fin d)
  have hconj : AlgEquiv.conjAntiAut eT V = AlgEquiv.conjAntiAut eT U := by
    ext X; apply MulOpposite.unop_injective
    rw [AlgEquiv.unop_conjAntiAut_apply, AlgEquiv.unop_conjAntiAut_apply,
      unop_transposeAntiAut_apply, hUV X]
  obtain ⟨c, hc⟩ := (AlgEquiv.conjAntiAut_eq_conjAntiAut_iff_exists_unit eT V U).mp hconj
  exact ⟨c, by simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using congrArg Units.val hc⟩

/-- **Skolem--Noether classification of matrix involutions of the first kind**: over `(2 : E) ≠ 0`
and `[NeZero d]`, every first-kind involution on `Matrix (Fin d) (Fin d) E` is `X ↦ U * Xᵀ * U⁻¹`
with `Uᵀ = U` (`dim Sym = d * (d + 1) / 2`, `dim Skew = d * (d - 1) / 2`) or `Uᵀ = -U` (`Even d`,
`dim Sym = d * (d - 1) / 2`, `dim Skew = d * (d + 1) / 2`). -/
theorem exists_unit_transpose_eq_of_starModule {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    {d : ℕ} [NeZero d] [StarRing (Matrix (Fin d) (Fin d) E)]
    [StarModule E (Matrix (Fin d) (Fin d) E)] :
    (∃ U : (Matrix (Fin d) (Fin d) E)ˣ, U.valᵀ = U.val ∧
        (∀ X : Matrix (Fin d) (Fin d) E, star X = U.val * Xᵀ * U⁻¹.val) ∧
        Module.finrank E (selfAdjoint (Matrix (Fin d) (Fin d) E)) = d * (d + 1) / 2 ∧
        Module.finrank E (skewAdjoint (Matrix (Fin d) (Fin d) E)) = d * (d - 1) / 2) ∨
      (∃ U : (Matrix (Fin d) (Fin d) E)ˣ, U.valᵀ = -U.val ∧ Even d ∧
        (∀ X : Matrix (Fin d) (Fin d) E, star X = U.val * Xᵀ * U⁻¹.val) ∧
        Module.finrank E (selfAdjoint (Matrix (Fin d) (Fin d) E)) = d * (d - 1) / 2 ∧
        Module.finrank E (skewAdjoint (Matrix (Fin d) (Fin d) E)) = d * (d + 1) / 2) := by
  have _ : Algebra.IsCentral E (Matrix (Fin d) (Fin d) E) := Algebra.IsCentral.matrix E E (Fin d)
  obtain ⟨U, hU⟩ := AlgEquiv.exists_conjAntiAut_eq (transposeAntiAut E (Fin d))
    (AlgEquiv.ofStarAlg E (Matrix (Fin d) (Fin d) E))
  have hstar (X : Matrix (Fin d) (Fin d) E) : star X = U.val * Xᵀ * U⁻¹.val := by
    have h := congrArg MulOpposite.unop (AlgEquiv.congr_fun hU X)
    rwa [AlgEquiv.unop_ofStarAlg_apply, AlgEquiv.unop_conjAntiAut_apply,
      unop_transposeAntiAut_apply] at h
  let UT : (Matrix (Fin d) (Fin d) E)ˣ :=
    ⟨U.valᵀ, U⁻¹.valᵀ, by rw [← transpose_mul, U.inv_mul, transpose_one],
     by rw [← transpose_mul, U.mul_inv, transpose_one]⟩
  have hUT_val : UT.val = U.valᵀ := rfl; have hUT_inv : UT⁻¹.val = U⁻¹.valᵀ := rfl
  obtain ⟨c, hUT_eq⟩ : ∃ c : Eˣ, U.valᵀ = (c : E) • U.val := by
    refine matrix_eq_smul_of_forall_conj_eq (U := UT) (V := U) fun X ↦ ?_
    have h1 := star_star (UT.val * Xᵀ * UT⁻¹.val); rw [hstar (star _), hstar _] at h1
    have htr : (U.val * (UT.val * Xᵀ * UT⁻¹.val)ᵀ * U⁻¹.val)ᵀ = Xᵀ := by
      simp only [transpose_mul, transpose_transpose, ← hUT_val, ← hUT_inv, mul_assoc,
        UT.inv_mul, mul_one, one_mul]
    rw [htr] at h1; exact h1.symm
  have hU_sq : U.val = ((c : E) ^ 2) • U.val := by
    calc U.val = ((c : E) • U.val)ᵀ := by rw [← hUT_eq, transpose_transpose]
      _ = ((c : E) ^ 2) • U.val := by rw [transpose_smul, hUT_eq, smul_smul, sq]
  have hc_sq : (c : E) ^ 2 = 1 :=
    (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hU_sq, sub_self] :
      ((1 : E) - (c : E) ^ 2) • U.val = 0)).resolve_right U.ne_zero)).symm
  let instM0 : @StarModule E (Matrix (Fin d) (Fin d) E) _ _root_.Matrix.instStar _ :=
    _root_.Matrix.instStarModule
  let S0 := @selfAdjoint (Matrix (Fin d) (Fin d) E) _ _root_.Matrix.instStarRing.toStarAddMonoid
  let K0 := @skewAdjoint (Matrix (Fin d) (Fin d) E) _ _root_.Matrix.instStarRing.toStarAddMonoid
  let _ : Module E S0 := @selfAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule E
    (Matrix (Fin d) (Fin d) E) _ _ _ _root_.Matrix.instStarRing.toStarAddMonoid _ _ instM0
  let _ : Module E K0 := @skewAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule E
    (Matrix (Fin d) (Fin d) E) _ _ _ _root_.Matrix.instStarRing.toStarAddMonoid _ _ instM0
  have hshift (s c0 : E) (hc0 : U.valᵀ = c0 • U.val) (hc0_inv : U⁻¹.valᵀ = c0 • U⁻¹.val)
      (Y : Matrix (Fin d) (Fin d) E) : star Y = s • Y ↔
          (U⁻¹.val * Y)ᵀ = (c0 * s) • (U⁻¹.val * Y) := by
    rw [hstar Y, transpose_mul, hc0_inv, mul_smul_comm]; refine ⟨fun hY ↦ ?_, fun hZ ↦ ?_⟩
    · have h1 : Yᵀ = U⁻¹.val * (s • Y) * U.val := by
        rw [← hY]; simp only [mul_assoc, U.inv_mul_cancel_left, U.inv_mul, mul_one]
      rw [h1, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_assoc, U.mul_inv, mul_one,
        smul_smul]
    · have hc0_ne : c0 ≠ 0 := by
        rintro rfl; rw [zero_smul] at hc0
        exact U.ne_zero (transpose_inj.mp (hc0.trans transpose_zero.symm))
      rw [mul_assoc, smul_right_injective _ hc0_ne (hZ.trans (mul_smul ..)), mul_smul_comm,
        ← mul_assoc, U.mul_inv, one_mul]
  let mkEq (P Q : AddSubgroup (Matrix (Fin d) (Fin d) E)) [Module E P] [Module E Q]
      (hva : ∀ (r : E) (X : P), ((r • X : P) : Matrix (Fin d) (Fin d) E) = r • X.val)
      (hvb : ∀ (r : E) (Z : Q), ((r • Z : Q) : Matrix (Fin d) (Fin d) E) = r • Z.val)
      (hPQ : ∀ Y : Matrix (Fin d) (Fin d) E, Y ∈ P ↔ U⁻¹.val * Y ∈ Q) : P ≃ₗ[E] Q :=
    ⟨⟨⟨fun Y ↦ ⟨U⁻¹.val * Y.val, (hPQ Y.val).mp Y.property⟩, fun X Y ↦ Subtype.ext
        (mul_add U⁻¹.val X.val Y.val)⟩,
      fun r X ↦ Subtype.ext <| by
        change U⁻¹.val * ((r • X : P) : Matrix (Fin d) (Fin d) E) =
          ((r • (⟨U⁻¹.val * X.val, (hPQ X.val).mp X.property⟩ : Q) : Q) : Matrix (Fin d) (Fin d) E)
        rw [hva, hvb, mul_smul_comm]⟩,
     fun Z ↦ ⟨U.val * Z.val, (hPQ (U.val * Z.val)).mpr (by simp [Z.property])⟩,
     fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hcn1
  · left
    have hsym : U.valᵀ = U.val := by rw [hUT_eq, hc1, one_smul]
    have hsym_inv : U⁻¹.valᵀ = U⁻¹.val :=
      congrArg Units.val (congrArg Inv.inv (Units.ext hsym : UT = U))
    refine ⟨U, hsym, hstar, ?_, ?_⟩
    · refine (mkEq _ S0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun Y ↦ ?_).finrank_eq.trans
        (finrank_selfAdjoint h2 d)
      change star Y = Y ↔ (U⁻¹.val * Y)ᵀ = U⁻¹.val * Y
      simpa using hshift 1 1 (by rw [one_smul]; exact hsym) (by rw [one_smul]; exact hsym_inv) Y
    · refine (mkEq _ K0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun Y ↦ ?_).finrank_eq.trans
        (finrank_skewAdjoint h2 d)
      change star Y = -Y ↔ (U⁻¹.val * Y)ᵀ = -(U⁻¹.val * Y)
      simpa using hshift (-1) 1 (by rw [one_smul]; exact hsym) (by rw [one_smul]; exact hsym_inv) Y
  · right
    have hskew : U.valᵀ = -U.val := by rw [hUT_eq, hcn1, neg_one_smul]
    have hskew_inv : U⁻¹.valᵀ = -U⁻¹.val := by
      rw [← hUT_inv, show UT = -U from Units.ext hskew, inv_neg, Units.val_neg]
    have heven : Even d := by
      by_contra hodd; have hdet := det_transpose U.val
      rw [hskew, det_neg, Fintype.card_fin, (Nat.not_even_iff_odd.mp hodd).neg_one_pow,
        neg_one_mul] at hdet
      exact (_root_.Matrix.isUnit_iff_isUnit_det _).mp U.isUnit |>.ne_zero
        ((mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hdet.symm :
          (2 : E) * U.val.det = 0)).resolve_left h2)
    refine ⟨U, hskew, heven, hstar, ?_, ?_⟩
    · refine (mkEq _ K0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun Y ↦ ?_).finrank_eq.trans
        (finrank_skewAdjoint h2 d)
      change star Y = Y ↔ (U⁻¹.val * Y)ᵀ = -(U⁻¹.val * Y)
      simpa using hshift 1 (-1) (by simpa using hskew) (by simpa using hskew_inv) Y
    · refine (mkEq _ S0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun Y ↦ ?_).finrank_eq.trans
        (finrank_selfAdjoint h2 d)
      change star Y = -Y ↔ (U⁻¹.val * Y)ᵀ = U⁻¹.val * Y
      simpa using hshift (-1) (-1) (by simpa using hskew) (by simpa using hskew_inv) Y

/-- **Uniqueness of `ε = +1`**: if `star X = U * Xᵀ * U⁻¹` on `Matrix (Fin d) (Fin d) E`
(`(2 : E) ≠ 0`, `[NeZero d]`), then `Uᵀ = U` iff `dim Sym = d * (d + 1) / 2`. -/
theorem transpose_eq_iff_finrank_selfAdjoint {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    {d : ℕ} [NeZero d] [StarRing (Matrix (Fin d) (Fin d) E)]
    [StarModule E (Matrix (Fin d) (Fin d) E)] {U : (Matrix (Fin d) (Fin d) E)ˣ}
    (hU : ∀ X : Matrix (Fin d) (Fin d) E, star X = U.val * Xᵀ * U⁻¹.val) :
    U.valᵀ = U.val ↔
        Module.finrank E (selfAdjoint (Matrix (Fin d) (Fin d) E)) = d * (d + 1) / 2 := by
  rcases exists_unit_transpose_eq_of_starModule h2 (d := d) with
    ⟨V, hV, hVs, hdim, _⟩ | ⟨V, hV, _, hVs, hdim, _⟩ <;>
    obtain ⟨c, hUV⟩ := matrix_eq_smul_of_forall_conj_eq fun X ↦ (hU X).symm.trans (hVs X)
  · exact ⟨fun _ ↦ hdim, fun _ ↦ by rw [hUV, transpose_smul, hV]⟩
  · refine ⟨fun hUs ↦ False.elim ?_, fun hd ↦ False.elim (nat_div2_ne d (hd.symm.trans hdim))⟩
    have hUk : U.valᵀ = -U.val := by rw [hUV, transpose_smul, hV, smul_neg]
    have h2U : (2 : E) • U.val = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hUs.symm.trans hUk)
    exact U.ne_zero ((smul_eq_zero.mp h2U).resolve_left h2)

/-- **Uniqueness of `ε = -1`**: if `star X = U * Xᵀ * U⁻¹` on `Matrix (Fin d) (Fin d) E`
(`(2 : E) ≠ 0`, `[NeZero d]`), then `Uᵀ = -U` iff `dim Sym = d * (d - 1) / 2`. -/
theorem transpose_eq_neg_iff_finrank_selfAdjoint {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    {d : ℕ} [NeZero d] [StarRing (Matrix (Fin d) (Fin d) E)]
    [StarModule E (Matrix (Fin d) (Fin d) E)] {U : (Matrix (Fin d) (Fin d) E)ˣ}
    (hU : ∀ X : Matrix (Fin d) (Fin d) E, star X = U.val * Xᵀ * U⁻¹.val) :
    U.valᵀ = -U.val ↔
        Module.finrank E (selfAdjoint (Matrix (Fin d) (Fin d) E)) = d * (d - 1) / 2 := by
  rcases exists_unit_transpose_eq_of_starModule h2 (d := d) with
    ⟨V, hV, hVs, hdim, _⟩ | ⟨V, hV, _, hVs, hdim, _⟩ <;>
    obtain ⟨c, hUV⟩ := matrix_eq_smul_of_forall_conj_eq fun X ↦ (hU X).symm.trans (hVs X)
  · refine ⟨fun hUk ↦ False.elim ?_, fun hd ↦ False.elim (nat_div2_ne d (hdim.symm.trans hd))⟩
    have hUs : U.valᵀ = U.val := by rw [hUV, transpose_smul, hV]
    have h2U : (2 : E) • U.val = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hUs.symm.trans hUk)
    exact U.ne_zero ((smul_eq_zero.mp h2U).resolve_left h2)
  · exact ⟨fun _ ↦ hdim, fun _ ↦ by rw [hUV, transpose_smul, hV, smul_neg]⟩
end ArbitraryMatrixStar

/-- Standard block-symplectic index equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)`. -/
def symplecticBlockEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm)

/-- The standard `2m × 2m` alternating matrix `J_m = [[0, I_m], [-I_m, 0]]` on `Fin (2 * m)`. -/
def symplecticMatrix (R : Type*) [Ring R] (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  _root_.Matrix.reindex (symplecticBlockEquiv m) (symplecticBlockEquiv m)
    (_root_.Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
      (-1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R))

/-- Definitional formula for `PaperLib.Matrix.symplecticMatrix`. -/
theorem symplecticMatrix_def (R : Type*) [Ring R] (m : ℕ) :
    symplecticMatrix R m =
      _root_.Matrix.reindex (symplecticBlockEquiv m) (symplecticBlockEquiv m)
        (_root_.Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
          (-1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R)) := (rfl)

/-- `PaperLib.Matrix.symplecticMatrix R m` is skew-symmetric: `J_mᵀ = -J_m`. -/
@[simp, grind =]
theorem symplecticMatrix_transpose (R : Type*) [Ring R] (m : ℕ) :
    (symplecticMatrix R m)ᵀ = -symplecticMatrix R m := by
  have hblk : (fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
      (-1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R))ᵀ =
      -fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
        (-1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R) := by
    rw [fromBlocks_transpose, transpose_zero, transpose_one, transpose_neg, transpose_one,
      fromBlocks_neg, neg_zero, neg_neg]
  rw [symplecticMatrix_def, reindex_apply, transpose_submatrix, hblk]; rfl

/-- `PaperLib.Matrix.symplecticMatrix R m` squares to `-1`: `J_m * J_m = -I_{2m}`. -/
@[simp, grind =]
theorem symplecticMatrix_mul_self (R : Type*) [Ring R] (m : ℕ) :
    symplecticMatrix R m * symplecticMatrix R m = -1 := by
  have hblk : fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
        (-1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R) *
      fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
        (-1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R) = -1 := by
    rw [fromBlocks_multiply]; simp only [mul_zero, zero_add, mul_one, mul_neg, add_zero]
    rw [← fromBlocks_one, fromBlocks_neg, neg_zero]
  rw [symplecticMatrix_def, reindex_apply, submatrix_mul_equiv, hblk]
  ext i j; simp [_root_.Matrix.one_apply]

/-- `PaperLib.Matrix.symplecticMatrix R m` bundled as a unit `J_m ∈ GL_{2m}(R)`
with inverse `-J_m`. -/
def symplecticUnit (R : Type*) [Ring R] (m : ℕ) : (Matrix (Fin (2 * m)) (Fin (2 * m)) R)ˣ :=
  ⟨symplecticMatrix R m, -symplecticMatrix R m,
   by rw [mul_neg, symplecticMatrix_mul_self, neg_neg],
   by rw [neg_mul, symplecticMatrix_mul_self, neg_neg]⟩

/-- Underlying matrix of `PaperLib.Matrix.symplecticUnit R m` is
`PaperLib.Matrix.symplecticMatrix R m`. -/
@[simp, grind =] theorem val_symplecticUnit (R : Type*) [Ring R] (m : ℕ) :
    (symplecticUnit R m).val = symplecticMatrix R m := (rfl)

/-- Underlying matrix of `(PaperLib.Matrix.symplecticUnit R m)⁻¹` is
`-PaperLib.Matrix.symplecticMatrix R m`. -/
@[simp, grind =] theorem val_inv_symplecticUnit (R : Type*) [Ring R] (m : ℕ) :
    (symplecticUnit R m)⁻¹.val = -symplecticMatrix R m := (rfl)

/-- The canonical symplectic `J_m`-adjoint `StarRing` structure `X ↦ J_m * Xᵀ * J_m⁻¹`. -/
@[instance_reducible]
def symplecticStarRing (R : Type*) [CommRing R] (m : ℕ) :
    StarRing (Matrix (Fin (2 * m)) (Fin (2 * m)) R) :=
  AlgEquiv.starRingOfAntiAut (AlgEquiv.conjAntiAut (transposeAntiAut R (Fin (2 * m)))
    (symplecticUnit R m)) fun X ↦ by
      simp only [AlgEquiv.unop_conjAntiAut_apply, unop_transposeAntiAut_apply, val_symplecticUnit,
        val_inv_symplecticUnit, transpose_mul, transpose_neg, transpose_transpose,
        symplecticMatrix_transpose, neg_neg]
      have hmul : symplecticMatrix R m * (symplecticMatrix R m * (X * -symplecticMatrix R m)) *
          -symplecticMatrix R m = (symplecticMatrix R m * symplecticMatrix R m) * X *
          (symplecticMatrix R m * symplecticMatrix R m) := by
        simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      rw [hmul, symplecticMatrix_mul_self, neg_one_mul, mul_neg_one, neg_neg]

/-- Evaluation formula for `PaperLib.Matrix.symplecticStarRing`: `star X = J_m * Xᵀ * J_m⁻¹`. -/
theorem symplecticStarRing_star {R : Type*} [CommRing R] (m : ℕ)
    (X : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    @Star.star _ (symplecticStarRing R m).toStar X =
      (symplecticUnit R m).val * Xᵀ * (symplecticUnit R m)⁻¹.val := by
  rw [symplecticStarRing, AlgEquiv.starRingOfAntiAut_star, AlgEquiv.unop_conjAntiAut_apply,
    unop_transposeAntiAut_apply]
section SymplecticStarModule
attribute [local instance 2000] StarRing.toStarAddMonoid StarAddMonoid.toInvolutiveStar
  InvolutiveStar.toStar

/-- `PaperLib.Matrix.symplecticStarRing R m` is an `R`-linear involution of the first kind. -/
theorem symplecticStarModule (R : Type*) [CommRing R] (m : ℕ) :
    let _ : StarRing (Matrix (Fin (2 * m)) (Fin (2 * m)) R) := symplecticStarRing R m
    StarModule R (Matrix (Fin (2 * m)) (Fin (2 * m)) R) := by
  let _ : StarRing (Matrix (Fin (2 * m)) (Fin (2 * m)) R) := symplecticStarRing R m
  exact ⟨fun r X ↦ by
    rw [star_trivial r, symplecticStarRing_star, symplecticStarRing_star, transpose_smul,
      mul_smul_comm, smul_mul_assoc]⟩
end SymplecticStarModule
end AdjointClassification
end PaperLib.Matrix

/-! ### 2. Orthogonal, symplectic, and unitary involutions -/

namespace PaperLib.Algebra
open TauCeti TauCeti.Algebra
section FirstKindDefs
attribute [local instance] starRingOfComm
local instance instTrivialStarFirstKind {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩
variable (K A : Type*) [Field K] [Ring A] [Algebra K A] [StarRing A] [StarModule K A]

/-- A first-kind involution on `A` is **orthogonal** when
`Module.finrank K (selfAdjoint A) = deg K A * (deg K A + 1) / 2`. -/
def IsOrthogonalInvolution : Prop :=
  Module.finrank K (selfAdjoint A) = deg K A * (deg K A + 1) / 2

/-- Definitional equation for `PaperLib.Algebra.IsOrthogonalInvolution`. -/
theorem isOrthogonalInvolution_def :
    IsOrthogonalInvolution K A =
      (Module.finrank K (selfAdjoint A) = deg K A * (deg K A + 1) / 2) := (rfl)

/-- Symmetric-dimension characterization of `PaperLib.Algebra.IsOrthogonalInvolution`. -/
@[grind =] theorem isOrthogonalInvolution_iff :
    IsOrthogonalInvolution K A ↔
      Module.finrank K (selfAdjoint A) = deg K A * (deg K A + 1) / 2 := Iff.rfl

/-- A first-kind involution on `A` is **symplectic** when
`Module.finrank K (selfAdjoint A) = deg K A * (deg K A - 1) / 2`. -/
def IsSymplecticInvolution : Prop :=
  Module.finrank K (selfAdjoint A) = deg K A * (deg K A - 1) / 2

/-- Definitional equation for `PaperLib.Algebra.IsSymplecticInvolution`. -/
theorem isSymplecticInvolution_def :
    IsSymplecticInvolution K A =
      (Module.finrank K (selfAdjoint A) = deg K A * (deg K A - 1) / 2) := (rfl)

/-- Symmetric-dimension characterization of `PaperLib.Algebra.IsSymplecticInvolution`. -/
@[grind =] theorem isSymplecticInvolution_iff :
    IsSymplecticInvolution K A ↔
      Module.finrank K (selfAdjoint A) = deg K A * (deg K A - 1) / 2 := Iff.rfl
end FirstKindDefs
section UnitaryDefs
attribute [local instance] starRingOfComm
local instance instTrivialStarUnitary {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩
variable (K L : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L] (ι : L ≃ₐ[K] L) (B : Type*)
  [Star B] [SMul K B]

/-- An **`L / K`-unitary involution** (involution of the second kind) relative to `ι : L ≃ₐ[K] L`:
`star` is `ι`-semilinear over `L` (`star (l • b) = ι l • star b`) and `K`-linear. -/
class IsUnitaryInvolution [SMul L B] : Prop extends StarModule K B where
  /-- `ι`-semilinearity of `star` with respect to scalar multiplication by `L`. -/
  star_smul_apply : ∀ (l : L) (b : B), star (l • b) = ι l • star b

/-- Construct `IsUnitaryInvolution K L ι B` on `K → L → B` from `ι`-semilinearity alone. -/
theorem IsUnitaryInvolution.of_star_smul [MulAction L B] [IsScalarTower K L B]
    (h : ∀ (l : L) (b : B), star (l • b) = ι l • star b) : IsUnitaryInvolution K L ι B where
  star_smul k b := by
    rw [← IsScalarTower.algebraMap_smul L k b, h, AlgEquiv.commutes,
      IsScalarTower.algebraMap_smul, star_trivial k]
  star_smul_apply := h

/-- Definitional projection for `IsUnitaryInvolution.star_smul_apply`. -/
theorem isUnitaryInvolution_def [SMul L B] [h : IsUnitaryInvolution K L ι B] (l : L) (b : B) :
    star (l • b) = ι l • star b := h.star_smul_apply l b

/-- Characterization of `IsUnitaryInvolution K L ι B` on `K → L → B` by `ι`-semilinearity. -/
@[grind =] theorem isUnitaryInvolution_iff [MulAction L B] [IsScalarTower K L B] :
    IsUnitaryInvolution K L ι B ↔ ∀ (l : L) (b : B), star (l • b) = ι l • star b :=
  ⟨fun h ↦ h.star_smul_apply, IsUnitaryInvolution.of_star_smul K L ι B⟩
end UnitaryDefs

/-! ### 3. Dichotomy, `⋆`-isomorphism invariance, and scalar-extension invariance -/
section ClassificationAndBaseChange
attribute [local instance] starRingOfComm
local instance instTrivialStarBaseChange {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

private def selfAdjointIncl (K A : Type*) [CommSemiring K] [Ring A] [Algebra K A]
    [StarRing A] [StarModule K A] : selfAdjoint A →ₗ[K] A :=
  { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def skewAdjointIncl (K A : Type*) [CommSemiring K] [Ring A] [Algebra K A]
    [StarRing A] [StarModule K A] : skewAdjoint A →ₗ[K] A :=
  { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma selfAdjointIncl_apply {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    [StarRing A] [StarModule K A] (x : selfAdjoint A) : selfAdjointIncl K A x = (x : A) := rfl

private lemma skewAdjointIncl_apply {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    [StarRing A] [StarModule K A] (x : skewAdjoint A) : skewAdjointIncl K A x = (x : A) := rfl

private lemma selfAdjointPart_comp_selfAdjointIncl {K A : Type*} [Field K]
    [Invertible (2 : K)] [Ring A] [Algebra K A] [StarRing A] [StarModule K A] :
    (selfAdjointPart K).comp (selfAdjointIncl K A) = LinearMap.id :=
  LinearMap.ext fun x ↦ x.property.selfAdjointPart_apply K

private lemma skewAdjointPart_comp_selfAdjointIncl {K A : Type*} [Field K]
    [Invertible (2 : K)] [Ring A] [Algebra K A] [StarRing A] [StarModule K A] :
    (skewAdjointPart K).comp (selfAdjointIncl K A) = 0 :=
  LinearMap.ext fun x ↦ x.property.skewAdjointPart_apply K

private lemma selfAdjointPart_comp_skewAdjointIncl {K A : Type*} [Field K]
    [Invertible (2 : K)] [Ring A] [Algebra K A] [StarRing A] [StarModule K A] :
    (selfAdjointPart K).comp (skewAdjointIncl K A) = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    change (⅟2 : K) • ((x : A) + star (x : A)) = 0; rw [x.property, add_neg_cancel, smul_zero]

private lemma skewAdjointPart_comp_skewAdjointIncl {K A : Type*} [Field K]
    [Invertible (2 : K)] [Ring A] [Algebra K A] [StarRing A] [StarModule K A] :
    (skewAdjointPart K).comp (skewAdjointIncl K A) = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    change (⅟2 : K) • ((x : A) - star (x : A)) = (x : A)
    rw [x.property, sub_neg_eq_add, smul_add, invOf_two_smul_add_invOf_two_smul]
section StarAlgCongr
variable {K A A' : Type*} [Ring A] [StarRing A] [Ring A'] [StarRing A']

/-- Restriction of `e : A ≃⋆ₐ[K] A'` to `selfAdjoint A ≃ₗ[K] selfAdjoint A'`. -/
def selfAdjointCongr [CommSemiring K] [Algebra K A] [StarModule K A] [Algebra K A']
    [StarModule K A'] (e : A ≃⋆ₐ[K] A') : selfAdjoint A ≃ₗ[K] selfAdjoint A' :=
  ⟨⟨⟨fun x ↦ ⟨e x.val, x.property.map e⟩, fun x y ↦ Subtype.ext (map_add e x.val y.val)⟩,
    fun r x ↦ Subtype.ext (map_smul e r x.val)⟩, fun y ↦ ⟨e.symm y.val, y.property.map e.symm⟩,
   fun x ↦ Subtype.ext (e.symm_apply_apply x.val), fun y ↦ Subtype.ext (e.apply_symm_apply y.val)⟩

/-- Restriction of `e : A ≃⋆ₐ[K] A'` to `skewAdjoint A ≃ₗ[K] skewAdjoint A'`. -/
def skewAdjointCongr [CommSemiring K] [Algebra K A] [StarModule K A] [Algebra K A']
    [StarModule K A'] (e : A ≃⋆ₐ[K] A') : skewAdjoint A ≃ₗ[K] skewAdjoint A' :=
  ⟨⟨⟨fun x ↦ ⟨e x.val, by rw [skewAdjoint.mem_iff, ← map_star, x.property, map_neg]⟩,
     fun x y ↦ Subtype.ext (map_add e x.val y.val)⟩, fun r x ↦ Subtype.ext (map_smul e r x.val)⟩,
   fun y ↦ ⟨e.symm y.val, by rw [skewAdjoint.mem_iff, ← map_star, y.property, map_neg]⟩,
   fun x ↦ Subtype.ext (e.symm_apply_apply x.val), fun y ↦ Subtype.ext (e.apply_symm_apply y.val)⟩

/-- Invariance of `IsOrthogonalInvolution` under `K`-algebra `⋆`-isomorphisms `A ≃⋆ₐ[K] A'`. -/
theorem isOrthogonalInvolution_congr [Field K] [Algebra K A] [StarModule K A] [Algebra K A']
    [StarModule K A'] (e : A ≃⋆ₐ[K] A') :
    IsOrthogonalInvolution K A ↔ IsOrthogonalInvolution K A' := by
  rw [isOrthogonalInvolution_iff, isOrthogonalInvolution_iff, (selfAdjointCongr e).finrank_eq,
    deg_eq_of_algEquiv e.toAlgEquiv]

/-- Invariance of `IsSymplecticInvolution` under `K`-algebra `⋆`-isomorphisms `A ≃⋆ₐ[K] A'`. -/
theorem isSymplecticInvolution_congr [Field K] [Algebra K A] [StarModule K A] [Algebra K A']
    [StarModule K A'] (e : A ≃⋆ₐ[K] A') :
    IsSymplecticInvolution K A ↔ IsSymplecticInvolution K A' := by
  rw [isSymplecticInvolution_iff, isSymplecticInvolution_iff, (selfAdjointCongr e).finrank_eq,
    deg_eq_of_algEquiv e.toAlgEquiv]
end StarAlgCongr

section BaseChangeStar
variable (K F A : Type*) [CommSemiring K] [CommSemiring F] [Algebra K F]
  [NonUnitalNonAssocSemiring A] [StarRing A] [Module K A] [SMulCommClass K A A]
  [IsScalarTower K A A] [StarModule K A]

/-- Scalar-extended `StarRing` structure `id_F ⊗ star` on `F ⊗[K] A`. -/
@[instance_reducible] noncomputable def baseChangeStarRing : StarRing (F ⊗[K] A) :=
  let _ : StarModule K F := ⟨fun _ _ ↦ by simp [_root_.Algebra.smul_def]⟩; inferInstance

variable {K F A} in
/-- Evaluation of `star` on pure tensors in `F ⊗[K] A` equipped with `baseChangeStarRing`. -/
@[grind =] theorem baseChangeStarRing_tmul (f : F) (a : A) :
    @Star.star (F ⊗[K] A) (baseChangeStarRing K F A).toStar (f ⊗ₜ[K] a) = f ⊗ₜ[K] star a := (rfl)

/-- `baseChangeStarRing K F A` on `F ⊗[K] A` is `F`-linear (`StarModule F (F ⊗[K] A)`). -/
theorem baseChangeStarModule :
    let _ : StarRing (F ⊗[K] A) := baseChangeStarRing K F A
    StarModule F (F ⊗[K] A) := by
  let _ : StarModule K F := ⟨fun _ _ ↦ by simp [_root_.Algebra.smul_def]⟩
  let _ : StarRing (F ⊗[K] A) := baseChangeStarRing K F A
  refine ⟨fun s x ↦ TensorProduct.inductionOn x (fun _ _ ↦ ?_)
    (fun _ _ hx hy ↦ by rw [smul_add, star_add, hx, hy, star_add, smul_add])⟩
  rw [TensorProduct.smul_tmul', smul_eq_mul, baseChangeStarRing_tmul, baseChangeStarRing_tmul,
    star_trivial s, TensorProduct.smul_tmul', smul_eq_mul]
end BaseChangeStar
section BaseChangeField
variable (K F A : Type*) [Field K] [Field F] [Algebra K F] [Ring A] [Algebra K A] [StarRing A]
  [StarModule K A]

/-- Over `(2 : K) ≠ 0`, `F ⊗[K] selfAdjoint A ≃ₗ[F] selfAdjoint (F ⊗[K] A)`. -/
noncomputable def baseChangeSelfAdjointEquiv (h2 : (2 : K) ≠ 0) :
    let _ : StarRing (F ⊗[K] A) := baseChangeStarRing K F A
    let _ : StarModule F (F ⊗[K] A) := baseChangeStarModule K F A
    F ⊗[K] selfAdjoint A ≃ₗ[F] selfAdjoint (F ⊗[K] A) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (2 : F) := invertibleOfNonzero <| by
    rw [← map_ofNat (algebraMap K F) 2]
    exact ((algebraMap K F).injective.ne_iff' (map_zero _)).mpr h2
  let _ : StarRing (F ⊗[K] A) := baseChangeStarRing K F A
  let _ : StarModule F (F ⊗[K] A) := baseChangeStarModule K F A
  let fwd : F ⊗[K] selfAdjoint A →ₗ[F] F ⊗[K] A := LinearMap.baseChange F (selfAdjointIncl K A)
  have hfwd (z : F ⊗[K] selfAdjoint A) : fwd z ∈ selfAdjoint (F ⊗[K] A) := by
    rw [selfAdjoint.mem_iff]
    refine TensorProduct.inductionOn z (fun f x ↦ ?_)
      (fun _ _ hx hy ↦ by rw [map_add, star_add, hx, hy])
    change star (f ⊗ₜ[K] (x : A)) =
        f ⊗ₜ[K] (x : A); rw [baseChangeStarRing_tmul, x.property.star_eq]
  let bwd : F ⊗[K] A →ₗ[F] F ⊗[K] selfAdjoint A :=
    LinearMap.baseChange F (selfAdjointPart K (A := A))
  refine ⟨⟨⟨fun z ↦ ⟨fwd z, hfwd z⟩, fun x y ↦ Subtype.ext (map_add fwd x y)⟩,
    fun s x ↦ Subtype.ext
        (map_smul fwd s x)⟩, fun w ↦ bwd w.val, fun z ↦ ?_, fun w ↦ Subtype.ext ?_⟩
  · change (bwd.comp fwd) z = z
    rw [← LinearMap.baseChange_comp, selfAdjointPart_comp_selfAdjointIncl, LinearMap.baseChange_id,
      LinearMap.id_apply]
  · have hproj (u : F ⊗[K] A) : (fwd.comp bwd) u = (⅟2 : F) • (u + star u) := by
      refine TensorProduct.inductionOn u (fun f a ↦ ?_)
        (fun _ _ hx hy ↦ by rw [map_add, hx, hy, ← smul_add, star_add, add_add_add_comm])
      change f ⊗ₜ[K] ((⅟2 : K) • (a + star a)) = (⅟2 : F) • (f ⊗ₜ[K] a + f ⊗ₜ[K] star a)
      have hinv : algebraMap K F (⅟2 : K) = (⅟2 : F) := (invOf_eq_right_inv
        (by rw [← map_ofNat (algebraMap K F) 2, ← map_mul, mul_invOf_self, map_one])).symm
      rw [← TensorProduct.smul_tmul, _root_.Algebra.smul_def, hinv, ← TensorProduct.tmul_add,
        TensorProduct.smul_tmul', smul_eq_mul]
    change (fwd.comp bwd) w.val = w.val
    rw [hproj w.val, w.property.star_eq, ← two_smul F w.val, smul_smul, invOf_mul_self, one_smul]

/-- Scalar extension preserves the dimension of `selfAdjoint`. -/
theorem finrank_selfAdjoint_baseChange (h2 : (2 : K) ≠ 0) :
    let _ : StarRing (F ⊗[K] A) := baseChangeStarRing K F A
    let _ : StarModule F (F ⊗[K] A) := baseChangeStarModule K F A
    Module.finrank F (selfAdjoint (F ⊗[K] A)) = Module.finrank K (selfAdjoint A) := by
  intro _ _
  exact (baseChangeSelfAdjointEquiv K F A h2).symm.finrank_eq.trans (Module.finrank_baseChange ..)

/-- **Scalar-extension invariance of `IsOrthogonalInvolution`** over any field extension `F / K`. -/
theorem isOrthogonalInvolution_baseChange_iff (h2 : (2 : K) ≠ 0) :
    let _ : StarRing (F ⊗[K] A) := baseChangeStarRing K F A
    let _ : StarModule F (F ⊗[K] A) := baseChangeStarModule K F A
    IsOrthogonalInvolution F (F ⊗[K] A) ↔ IsOrthogonalInvolution K A := by
  intro hSR hSM
  rw [@isOrthogonalInvolution_iff F (F ⊗[K] A) _ _ _ hSR hSM, isOrthogonalInvolution_iff,
    finrank_selfAdjoint_baseChange K F A h2, deg_eq_of_finrank_eq (Module.finrank_baseChange ..)]

/-- **Scalar-extension invariance of `IsSymplecticInvolution`** over any field extension `F / K`. -/
theorem isSymplecticInvolution_baseChange_iff (h2 : (2 : K) ≠ 0) :
    let _ : StarRing (F ⊗[K] A) := baseChangeStarRing K F A
    let _ : StarModule F (F ⊗[K] A) := baseChangeStarModule K F A
    IsSymplecticInvolution F (F ⊗[K] A) ↔ IsSymplecticInvolution K A := by
  intro hSR hSM
  rw [@isSymplecticInvolution_iff F (F ⊗[K] A) _ _ _ hSR hSM, isSymplecticInvolution_iff,
    finrank_selfAdjoint_baseChange K F A h2, deg_eq_of_finrank_eq (Module.finrank_baseChange ..)]
end BaseChangeField

/-- Over `(2 : K) ≠ 0`, `dim_K Sym + dim_K Skew = dim_K A`. -/
theorem finrank_selfAdjoint_add_finrank_skewAdjoint (K A : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Ring A] [Algebra K A] [FiniteDimensional K A] [StarRing A] [StarModule K A] :
    Module.finrank K (selfAdjoint A) + Module.finrank K (skewAdjoint A) = Module.finrank K A := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have _ : FiniteDimensional K (selfAdjoint A) :=
    inferInstanceAs (FiniteDimensional K (selfAdjoint.submodule K A))
  have _ : FiniteDimensional K (skewAdjoint A) :=
    inferInstanceAs (FiniteDimensional K (skewAdjoint.submodule K A))
  rw [← Module.finrank_prod, ← (StarModule.decomposeProdAdjoint K A).finrank_eq]
section DichotomyHelper
attribute [local instance 2000] StarRing.toStarAddMonoid StarAddMonoid.toInvolutiveStar
  InvolutiveStar.toStar
private theorem dichotomy_and_even_of_csa (K A : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [StarRing A] [StarModule K A] :
    IsOrthogonalInvolution K A ∨ (IsSymplecticInvolution K A ∧ Even (deg K A)) := by
  let E := AlgebraicClosure K
  have h2E : (2 : E) ≠ 0 := by
    rw [← map_ofNat (algebraMap K E) 2]
    exact ((algebraMap K E).injective.ne_iff' (map_zero _)).mpr h2
  let _ : StarRing (E ⊗[K] A) := baseChangeStarRing K E A
  let _ : StarModule E (E ⊗[K] A) := baseChangeStarModule K E A
  have _ : NeZero (deg K A) := ⟨deg_ne_zero K A⟩
  obtain ⟨eSplit⟩ := (isSplittingField_of_isSepClosed K A E).nonempty_algEquiv_matrix_deg
  let _ : StarRing (Matrix (Fin (deg K A)) (Fin (deg K A)) E) :=
    { star := fun M ↦ eSplit (star (eSplit.symm M))
      star_involutive := fun M ↦ by
        dsimp; rw [eSplit.symm_apply_apply, star_star, eSplit.apply_symm_apply]
      star_mul := fun _ _ ↦ by
        change eSplit _ = eSplit _ * eSplit _; rw [map_mul, star_mul, map_mul]
      star_add := fun _ _ ↦ by
        change eSplit _ = eSplit _ + eSplit _; rw [map_add, star_add, map_add] }
  have _ : StarModule E (Matrix (Fin (deg K A)) (Fin (deg K A)) E) :=
    ⟨fun c M ↦ by
      change eSplit (star (eSplit.symm (c • M))) = c • eSplit (star (eSplit.symm M))
      rw [map_smul, star_smul, star_trivial c, map_smul]⟩
  let eStar : (E ⊗[K] A) ≃⋆ₐ[E] Matrix (Fin (deg K A)) (Fin (deg K A)) E :=
    StarAlgEquiv.ofAlgEquiv eSplit fun x ↦ by
      change eSplit (star x) = eSplit (star (eSplit.symm (eSplit x))); rw [eSplit.symm_apply_apply]
  have hfin_eq : Module.finrank K (selfAdjoint A) =
      Module.finrank E (selfAdjoint (Matrix (Fin (deg K A)) (Fin (deg K A)) E)) := by
    rw [← finrank_selfAdjoint_baseChange K E A h2, (selfAdjointCongr eStar).finrank_eq]
  rcases PaperLib.Matrix.exists_unit_transpose_eq_of_starModule h2E (d := deg K A) with
    ⟨_, _, _, hdim, _⟩ | ⟨_, _, heven, _, hdim, _⟩
  · exact Or.inl ((isOrthogonalInvolution_iff K A).mpr (hfin_eq.trans hdim))
  · exact Or.inr ⟨(isSymplecticInvolution_iff K A).mpr (hfin_eq.trans hdim), heven⟩
end DichotomyHelper

/-- **Mutual exclusion**: no involution of the first kind on a finite-dimensional nontrivial
`K`-algebra is both orthogonal and symplectic. -/
theorem not_isOrthogonalInvolution_and_isSymplecticInvolution (K A : Type*) [Field K]
    [Ring A] [Algebra K A] [Nontrivial A] [FiniteDimensional K A] [StarRing A] [StarModule K A] :
    ¬ (IsOrthogonalInvolution K A ∧ IsSymplecticInvolution K A) := by
  rintro ⟨horth, hsymp⟩; have _ : NeZero (deg K A) := ⟨deg_ne_zero K A⟩
  exact nat_div2_ne (deg K A) (horth.symm.trans hsymp)
section CSAClassification
variable (K A : Type*) [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A] [StarRing A] [StarModule K A]

/-- **Classification dichotomy**: over `(2 : K) ≠ 0`, every first-kind involution on a central
simple `K`-algebra is orthogonal or symplectic. -/
theorem isOrthogonalInvolution_or_isSymplecticInvolution (h2 : (2 : K) ≠ 0) :
    IsOrthogonalInvolution K A ∨ IsSymplecticInvolution K A :=
  (dichotomy_and_even_of_csa K A h2).imp id And.left

/-- Over `(2 : K) ≠ 0`, a first-kind involution on a CSA is symplectic iff not orthogonal. -/
theorem isSymplecticInvolution_iff_not_isOrthogonalInvolution (h2 : (2 : K) ≠ 0) :
    IsSymplecticInvolution K A ↔ ¬ IsOrthogonalInvolution K A :=
  ⟨fun hs ho ↦ not_isOrthogonalInvolution_and_isSymplecticInvolution K A ⟨ho, hs⟩,
   fun hno ↦ (isOrthogonalInvolution_or_isSymplecticInvolution K A h2).resolve_left hno⟩

/-- Over `(2 : K) ≠ 0`, a first-kind involution on a CSA is orthogonal iff not symplectic. -/
theorem isOrthogonalInvolution_iff_not_isSymplecticInvolution (h2 : (2 : K) ≠ 0) :
    IsOrthogonalInvolution K A ↔ ¬ IsSymplecticInvolution K A :=
  ⟨fun ho hs ↦ not_isOrthogonalInvolution_and_isSymplecticInvolution K A ⟨ho, hs⟩,
   fun hns ↦ (isOrthogonalInvolution_or_isSymplecticInvolution K A h2).resolve_right hns⟩

/-- Skew-symmetric dimension characterization of `IsOrthogonalInvolution`. -/
theorem isOrthogonalInvolution_iff_finrank_skewAdjoint (h2 : (2 : K) ≠ 0) :
    IsOrthogonalInvolution K A ↔
      Module.finrank K (skewAdjoint A) = deg K A * (deg K A - 1) / 2 := by
  have hsum := finrank_selfAdjoint_add_finrank_skewAdjoint K A h2
  rw [← deg_sq K A, sq, ← nat_div2_sum (deg K A)] at hsum; rw [isOrthogonalInvolution_iff]; omega

/-- Skew-symmetric dimension characterization of `IsSymplecticInvolution`. -/
theorem isSymplecticInvolution_iff_finrank_skewAdjoint (h2 : (2 : K) ≠ 0) :
    IsSymplecticInvolution K A ↔
      Module.finrank K (skewAdjoint A) = deg K A * (deg K A + 1) / 2 := by
  have hsum := finrank_selfAdjoint_add_finrank_skewAdjoint K A h2
  rw [← deg_sq K A, sq, ← nat_div2_sum (deg K A)] at hsum; rw [isSymplecticInvolution_iff]; omega

/-! ### 4. Even-degree obstruction for symplectic involutions and odd-degree division rigidity -/

variable {K A}

/-- **Even-degree obstruction**: if a CSA `A` (`(2 : K) ≠ 0`) admits a symplectic involution, then
`deg K A` is even. -/
theorem even_deg_of_isSymplecticInvolution (h2 : (2 : K) ≠ 0) (hs : IsSymplecticInvolution K A) :
    Even (deg K A) :=
  (dichotomy_and_even_of_csa K A h2).elim
    (fun ho ↦ False.elim (not_isOrthogonalInvolution_and_isSymplecticInvolution K A ⟨ho, hs⟩))
    And.right

/-- Divisibility form (`2 ∣ deg K A`) of `even_deg_of_isSymplecticInvolution`. -/
theorem two_dvd_deg_of_isSymplecticInvolution (h2 : (2 : K) ≠ 0)
    (hs : IsSymplecticInvolution K A) : 2 ∣ deg K A :=
  (even_deg_of_isSymplecticInvolution h2 hs).two_dvd

/-- On a CSA (`(2 : K) ≠ 0`) of odd degree, every first-kind involution is orthogonal. -/
theorem isOrthogonalInvolution_of_odd_deg (h2 : (2 : K) ≠ 0) (hodd : Odd (deg K A)) :
    IsOrthogonalInvolution K A :=
  (isOrthogonalInvolution_iff_not_isSymplecticInvolution K A h2).mpr fun hs ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_deg_of_isSymplecticInvolution h2 hs)
end CSAClassification

section OddDegreeDivisionRigidity
universe u v

/-- **Odd-degree central division rigidity**: over `(2 : K) ≠ 0`, any finite-dimensional central
division `K`-algebra `D` of odd degree carrying a first-kind involution satisfies `deg K D = 1`. -/
theorem deg_eq_one_of_divisionRing_of_odd_deg {K : Type u} {D : Type v} [Field K]
    (h2 : (2 : K) ≠ 0) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] [StarRing D] [StarModule K D] (hodd : Odd (deg K D)) :
    deg K D = 1 := by
  have _ : Small.{u} D := Module.Finite.small K D
  let D₀ : Type u := Shrink.{u} D; let eD : D₀ ≃ₐ[K] D := Shrink.algEquiv K D
  have _ : Algebra.IsCentral K D₀ := Algebra.IsCentral.of_algEquiv' K eD.symm
  have _ : FiniteDimensional K D₀ := Module.Finite.equiv eD.symm.toLinearEquiv
  let eD_op : D₀ ≃ₐ[K] D₀ᵐᵒᵖ := eD.trans ((AlgEquiv.ofStarAlg K D).trans (AlgEquiv.op eD.symm))
  have hdegD₀ : deg K D₀ = deg K D := deg_eq_of_algEquiv eD
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨L, hFL, hAL, _, hFinL, hSepL, hdegL, hSplitL⟩ :=
    exists_isSplittingField_isSeparable_finrank_eq_deg K D₀
  let _ := hFL; let _ := hAL; let _ := hFinL; let _ := hSepL
  let _ : Invertible (2 : L) := invertibleOfNonzero <| by
    rw [← map_ofNat (algebraMap K L) 2]
    exact ((algebraMap K L).injective.ne_iff' (map_zero _)).mpr h2
  have hx2 : BrauerGroup.mk (CSA.of K D₀) ∈ BrauerGroup.twoTorsion K :=
    (BrauerGroup.mem_twoTorsion_mk_iff_nonempty_algEquiv_mulOpposite K D₀).mpr ⟨eD_op⟩
  let x : BrauerGroup.twoTorsion K := ⟨BrauerGroup.mk (CSA.of K D₀), hx2⟩
  have hxL : BrauerGroup.twoTorsionBaseChange K L x = 1 := Subtype.ext <| by
    rw [BrauerGroup.coe_twoTorsionBaseChange, Subgroup.coe_one, ← MonoidHom.mem_ker,
      BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField]; exact hSplitL
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let y := brauer2EquivH2 K (Additive.ofMul x)
  have hres0 : galoisRes K L σ 2 y = 0 := by
    rw [← brauer2EquivH2_baseChange σ x, hxL, ofMul_one, map_zero]
  have hcor := galoisCor_galoisRes K L σ 2 y; rw [hres0, map_zero, hdegL, hdegD₀] at hcor
  obtain ⟨k, hk⟩ := hodd
  have h2zero : (2 : ℕ) • y = 0 := by
    change (2 : ℕ) • brauer2EquivH2 K (Additive.ofMul x) = 0
    rw [← map_nsmul, ← ofMul_pow,
      show x ^ 2 = 1 from Subtype.ext (BrauerGroup.mem_twoTorsion.mp hx2), ofMul_one, map_zero]
  rw [hk, add_nsmul, one_nsmul, mul_comm 2 k, ← smul_smul k 2 y, h2zero, smul_zero,
    zero_add] at hcor
  have hx1 : x = 1 :=
    Additive.ofMul.injective ((brauer2EquivH2 K).injective (hcor.symm.trans (map_zero _).symm))
  rw [← hdegD₀]; exact deg_eq_of_finrank_eq_sq
    (by rw [(BrauerGroup.mk_eq_one_iff_finrank_eq_one K D₀).mp (congrArg Subtype.val hx1), one_pow])
end OddDegreeDivisionRigidity

/-! ### 5. Tensor-product symmetric decomposition and parity law -/

/-- Over `(2 : K) ≠ 0`, `selfAdjoint (A₁ ⊗[K] A₂)` decomposes `K`-linearly as
`(selfAdjoint A₁ ⊗[K] selfAdjoint A₂) × (skewAdjoint A₁ ⊗[K] skewAdjoint A₂)`. -/
noncomputable def selfAdjointTensorEquiv (K A₁ A₂ : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Ring A₁] [Algebra K A₁] [StarRing A₁] [StarModule K A₁]
    [Ring A₂] [Algebra K A₂] [StarRing A₂] [StarModule K A₂] :
    selfAdjoint (A₁ ⊗[K] A₂) ≃ₗ[K]
      (selfAdjoint A₁ ⊗[K] selfAdjoint A₂) × (skewAdjoint A₁ ⊗[K] skewAdjoint A₂) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  refine ⟨⟨⟨fun z ↦
      (TensorProduct.map (selfAdjointPart K (A := A₁)) (selfAdjointPart K (A := A₂)) z.val,
       TensorProduct.map (skewAdjointPart K (A := A₁)) (skewAdjointPart K (A := A₂)) z.val),
      fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩,
    fun p ↦ ⟨TensorProduct.map (selfAdjointIncl K A₁) (selfAdjointIncl K A₂) p.1 +
        TensorProduct.map (skewAdjointIncl K A₁) (skewAdjointIncl K A₂) p.2, by
      rw [selfAdjoint.mem_iff, star_add]
      have h1 (u) := TensorProduct.inductionOn u (motive := fun u ↦
        star (TensorProduct.map (selfAdjointIncl K A₁) (selfAdjointIncl K A₂) u) =
          TensorProduct.map (selfAdjointIncl K A₁) (selfAdjointIncl K A₂) u)
        (fun _ _ ↦ by simp [selfAdjointIncl_apply]) (fun _ _ hx hy ↦ by simp [hx, hy])
      have h2' (v) := TensorProduct.inductionOn v (motive := fun v ↦
        star (TensorProduct.map (skewAdjointIncl K A₁) (skewAdjointIncl K A₂) v) =
          TensorProduct.map (skewAdjointIncl K A₁) (skewAdjointIncl K A₂) v)
        (fun _ _ ↦ by
          simp [skewAdjointIncl_apply, TensorProduct.tmul_neg, TensorProduct.neg_tmul])
        (fun _ _ hx hy ↦ by simp [hx, hy])
      rw [h1 p.1, h2' p.2]⟩, fun z ↦ Subtype.ext ?_, fun p ↦ ?_⟩
  · have hproj (w : A₁ ⊗[K] A₂) :
        TensorProduct.map ((selfAdjointIncl K A₁).comp (selfAdjointPart K))
          ((selfAdjointIncl K A₂).comp (selfAdjointPart K)) w +
        TensorProduct.map ((skewAdjointIncl K A₁).comp (skewAdjointPart K))
          ((skewAdjointIncl K A₂).comp (skewAdjointPart K)) w = (⅟2 : K) • (w + star w) := by
      refine TensorProduct.inductionOn w (fun a b ↦ ?_)
        (fun _ _ hx hy ↦ by rw [map_add, map_add, add_add_add_comm, hx, hy, ← smul_add, star_add,
          add_add_add_comm])
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, selfAdjointIncl_apply,
        skewAdjointIncl_apply, selfAdjointPart_apply_coe, skewAdjointPart_apply_coe,
        TensorProduct.star_tmul]
      have hsc (u : A₁) (v : A₂) :
          ((⅟2 : K) • u) ⊗ₜ[K] ((⅟2 : K) • v) = ((⅟2 : K) * (⅟2 : K)) • (u ⊗ₜ[K] v) := by
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← mul_smul,
          TensorProduct.smul_tmul']
      rw [hsc, hsc, ← smul_add, show (a + star a) ⊗ₜ[K] (b + star b) +
          (a - star a) ⊗ₜ[K] (b - star b) = (2 : K) • (a ⊗ₜ[K] b + star a ⊗ₜ[K] star b) by
        simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
          TensorProduct.tmul_sub, two_smul]; abel, ← mul_smul, mul_assoc, invOf_mul_self, mul_one]
    change TensorProduct.map (selfAdjointIncl K A₁) (selfAdjointIncl K A₂)
        (TensorProduct.map (selfAdjointPart K) (selfAdjointPart K) z.val) +
      TensorProduct.map (skewAdjointIncl K A₁) (skewAdjointIncl K A₂)
        (TensorProduct.map (skewAdjointPart K) (skewAdjointPart K) z.val) = z.val
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, hproj z.val, z.property.star_eq, ← two_smul K z.val, ← mul_smul,
      invOf_mul_self, one_smul]
  · ext <;> [change (TensorProduct.map (selfAdjointPart K) (selfAdjointPart K)) _ = p.1;
      change (TensorProduct.map (skewAdjointPart K) (skewAdjointPart K)) _ = p.2] <;>
      (rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        ← TensorProduct.map_comp]
       simp [selfAdjointPart_comp_selfAdjointIncl, selfAdjointPart_comp_skewAdjointIncl,
         skewAdjointPart_comp_selfAdjointIncl, skewAdjointPart_comp_skewAdjointIncl])

/-- Dimension formula:
`dim Sym(A₁ ⊗ A₂) = dim Sym(A₁) * dim Sym(A₂) + dim Skew(A₁) * dim Skew(A₂)`. -/
theorem finrank_selfAdjoint_tensorProduct (K A₁ A₂ : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Ring A₁] [Algebra K A₁] [FiniteDimensional K A₁] [StarRing A₁] [StarModule K A₁]
    [Ring A₂] [Algebra K A₂] [FiniteDimensional K A₂] [StarRing A₂] [StarModule K A₂] :
    Module.finrank K (selfAdjoint (A₁ ⊗[K] A₂)) =
      Module.finrank K (selfAdjoint A₁) * Module.finrank K (selfAdjoint A₂) +
        Module.finrank K (skewAdjoint A₁) * Module.finrank K (skewAdjoint A₂) := by
  have _ : FiniteDimensional K (selfAdjoint A₁) :=
    inferInstanceAs (FiniteDimensional K (selfAdjoint.submodule K A₁))
  have _ : FiniteDimensional K (skewAdjoint A₁) :=
    inferInstanceAs (FiniteDimensional K (skewAdjoint.submodule K A₁))
  have _ : FiniteDimensional K (selfAdjoint A₂) :=
    inferInstanceAs (FiniteDimensional K (selfAdjoint.submodule K A₂))
  have _ : FiniteDimensional K (skewAdjoint A₂) :=
    inferInstanceAs (FiniteDimensional K (skewAdjoint.submodule K A₂))
  rw [(selfAdjointTensorEquiv K A₁ A₂ h2).finrank_eq, Module.finrank_prod,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct]

private lemma tensor_sym_arith (d₁ d₂ : ℕ) :
    ((d₁ * (d₁ + 1) / 2) * (d₂ * (d₂ + 1) / 2) + (d₁ * (d₁ - 1) / 2) * (d₂ * (d₂ - 1) / 2) =
        (d₁ * d₂) * (d₁ * d₂ + 1) / 2) ∧
      ((d₁ * (d₁ + 1) / 2) * (d₂ * (d₂ - 1) / 2) + (d₁ * (d₁ - 1) / 2) * (d₂ * (d₂ + 1) / 2) =
        (d₁ * d₂) * (d₁ * d₂ - 1) / 2) := by
  have h1p := Nat.mul_div_cancel' (Nat.even_mul_succ_self d₁).two_dvd
  have h1m := Nat.mul_div_cancel' (Nat.even_mul_pred_self d₁).two_dvd
  have h2p := Nat.mul_div_cancel' (Nat.even_mul_succ_self d₂).two_dvd
  have h2m := Nat.mul_div_cancel' (Nat.even_mul_pred_self d₂).two_dvd
  have h12p := Nat.mul_div_cancel' (Nat.even_mul_succ_self (d₁ * d₂)).two_dvd
  have h12m := Nat.mul_div_cancel' (Nat.even_mul_pred_self (d₁ * d₂)).two_dvd
  rcases d₁ with _ | n₁; · simp
  rcases d₂ with _ | n₂; · simp
  simp only [Nat.add_sub_cancel] at h1m h2m ⊢
  rw [show (n₁ + 1) * (n₂ + 1) - 1 = n₁ * n₂ + n₁ + n₂ by
    have : (n₁ + 1) * (n₂ + 1) = (n₁ * n₂ + n₁ + n₂) + 1 := by ring
    omega] at h12m ⊢
  refine ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ?_,
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ?_⟩ <;>
    (rw [show ∀ a b c d : ℕ, 4 * (a * b + c * d) = (2 * a) * (2 * b) + (2 * c) * (2 * d) by
      intros; ring, show ∀ x : ℕ, 4 * x = 2 * (2 * x) by intro; ring, h1p, h1m, h2p, h2m]
     first | (rw [h12p]; ring) | (rw [h12m]; ring))
section TensorParity
variable (K A₁ A₂ : Type*) [Field K]
  [Ring A₁] [Algebra K A₁] [Algebra.IsCentral K A₁] [IsSimpleRing A₁] [FiniteDimensional K A₁]
  [StarRing A₁] [StarModule K A₁]
  [Ring A₂] [Algebra K A₂] [Algebra.IsCentral K A₂] [IsSimpleRing A₂] [FiniteDimensional K A₂]
  [StarRing A₂] [StarModule K A₂]

/-- **Tensor-product parity law for orthogonal involutions**: over `(2 : K) ≠ 0`, `star ⊗ star` on
`A₁ ⊗[K] A₂` is orthogonal iff the involutions on `A₁` and `A₂` have the same type. -/
theorem isOrthogonalInvolution_tensorProduct_iff (h2 : (2 : K) ≠ 0) :
    IsOrthogonalInvolution K (A₁ ⊗[K] A₂) ↔
      (IsOrthogonalInvolution K A₁ ↔ IsOrthogonalInvolution K A₂) := by
  have hdeg := deg_tensorProduct K A₁ A₂
  obtain ⟨hsame, hopp⟩ := tensor_sym_arith (deg K A₁) (deg K A₂)
  rcases isOrthogonalInvolution_or_isSymplecticInvolution K A₁ h2 with ho₁ | hs₁ <;>
    rcases isOrthogonalInvolution_or_isSymplecticInvolution K A₂ h2 with ho₂ | hs₂
  · refine ⟨fun _ ↦ ⟨fun _ ↦ ho₂, fun _ ↦ ho₁⟩, fun _ ↦ ?_⟩
    rw [isOrthogonalInvolution_iff, finrank_selfAdjoint_tensorProduct K A₁ A₂ h2,
      (isOrthogonalInvolution_iff K A₁).mp ho₁, (isOrthogonalInvolution_iff K A₂).mp ho₂,
      (isOrthogonalInvolution_iff_finrank_skewAdjoint K A₁ h2).mp ho₁,
      (isOrthogonalInvolution_iff_finrank_skewAdjoint K A₂ h2).mp ho₂, hdeg, hsame]
  · have hno₂ := (isSymplecticInvolution_iff_not_isOrthogonalInvolution K A₂ h2).mp hs₂
    have hs : IsSymplecticInvolution K (A₁ ⊗[K] A₂) := by
      rw [isSymplecticInvolution_iff, finrank_selfAdjoint_tensorProduct K A₁ A₂ h2,
        (isOrthogonalInvolution_iff K A₁).mp ho₁, (isSymplecticInvolution_iff K A₂).mp hs₂,
        (isOrthogonalInvolution_iff_finrank_skewAdjoint K A₁ h2).mp ho₁,
        (isSymplecticInvolution_iff_finrank_skewAdjoint K A₂ h2).mp hs₂, hdeg, hopp]
    exact ⟨fun h ↦ False.elim ((isSymplecticInvolution_iff_not_isOrthogonalInvolution K
      (A₁ ⊗[K] A₂) h2).mp hs h), fun hiff ↦ False.elim (hno₂ (hiff.mp ho₁))⟩
  · have hno₁ := (isSymplecticInvolution_iff_not_isOrthogonalInvolution K A₁ h2).mp hs₁
    have hs : IsSymplecticInvolution K (A₁ ⊗[K] A₂) := by
      rw [isSymplecticInvolution_iff, finrank_selfAdjoint_tensorProduct K A₁ A₂ h2,
        (isSymplecticInvolution_iff K A₁).mp hs₁, (isOrthogonalInvolution_iff K A₂).mp ho₂,
        (isSymplecticInvolution_iff_finrank_skewAdjoint K A₁ h2).mp hs₁,
        (isOrthogonalInvolution_iff_finrank_skewAdjoint K A₂ h2).mp ho₂, hdeg, add_comm, hopp]
    exact ⟨fun h ↦ False.elim ((isSymplecticInvolution_iff_not_isOrthogonalInvolution K
      (A₁ ⊗[K] A₂) h2).mp hs h), fun hiff ↦ False.elim (hno₁ (hiff.mpr ho₂))⟩
  · have hno₁ := (isSymplecticInvolution_iff_not_isOrthogonalInvolution K A₁ h2).mp hs₁
    have hno₂ := (isSymplecticInvolution_iff_not_isOrthogonalInvolution K A₂ h2).mp hs₂
    refine ⟨fun _ ↦ ⟨fun h₁ ↦ False.elim (hno₁ h₁), fun h₂ ↦ False.elim (hno₂ h₂)⟩, fun _ ↦ ?_⟩
    rw [isOrthogonalInvolution_iff, finrank_selfAdjoint_tensorProduct K A₁ A₂ h2,
      (isSymplecticInvolution_iff K A₁).mp hs₁, (isSymplecticInvolution_iff K A₂).mp hs₂,
      (isSymplecticInvolution_iff_finrank_skewAdjoint K A₁ h2).mp hs₁,
      (isSymplecticInvolution_iff_finrank_skewAdjoint K A₂ h2).mp hs₂, hdeg, add_comm, hsame]

/-- **Tensor-product parity law for symplectic involutions**: over `(2 : K) ≠ 0`, `star ⊗ star` on
`A₁ ⊗[K] A₂` is symplectic iff one factor is orthogonal and the other is symplectic. -/
theorem isSymplecticInvolution_tensorProduct_iff (h2 : (2 : K) ≠ 0) :
    IsSymplecticInvolution K (A₁ ⊗[K] A₂) ↔
      (IsOrthogonalInvolution K A₁ ↔ IsSymplecticInvolution K A₂) := by
  rw [isSymplecticInvolution_iff_not_isOrthogonalInvolution K (A₁ ⊗[K] A₂) h2,
    isOrthogonalInvolution_tensorProduct_iff K A₁ A₂ h2,
    isSymplecticInvolution_iff_not_isOrthogonalInvolution K A₂ h2]; tauto
end TensorParity

/-! ### 6. Canonical matrix and quaternion witnesses -/

/-- **Orthogonal matrix witness**: over `(2 : K) ≠ 0`, ordinary transposition on
`Matrix (Fin d) (Fin d) K` is orthogonal (`[Nontrivial]` for `d ≥ 1`). -/
theorem isOrthogonalInvolution_matrix (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (d : ℕ) :
    IsOrthogonalInvolution K (Matrix (Fin d) (Fin d) K) := by
  rw [isOrthogonalInvolution_iff, show deg K (Matrix (Fin d) (Fin d) K) = d by
    rw [deg_matrix, deg_self, mul_one], PaperLib.Matrix.finrank_selfAdjoint h2 d]
section SymplecticMatrixWitness
attribute [local instance 2000] StarRing.toStarAddMonoid StarAddMonoid.toInvolutiveStar
  InvolutiveStar.toStar

/-- **Symplectic matrix witness**: over `(2 : K) ≠ 0` and `[NeZero m]`, the `J_m`-adjoint
involution on `Matrix (Fin (2 * m)) (Fin (2 * m)) K` is symplectic. -/
theorem isSymplecticInvolution_matrix_symplectic (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (m : ℕ) [NeZero m] :
    let _ : StarRing (Matrix (Fin (2 * m)) (Fin (2 * m)) K) :=
      PaperLib.Matrix.symplecticStarRing K m
    let _ : StarModule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K) :=
      PaperLib.Matrix.symplecticStarModule K m
    IsSymplecticInvolution K (Matrix (Fin (2 * m)) (Fin (2 * m)) K) := by
  let _ : StarRing (Matrix (Fin (2 * m)) (Fin (2 * m)) K) :=
    PaperLib.Matrix.symplecticStarRing K m
  let _ : StarModule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K) :=
    PaperLib.Matrix.symplecticStarModule K m
  have _ : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩
  have hfin := (PaperLib.Matrix.transpose_eq_neg_iff_finrank_selfAdjoint h2
    (U := PaperLib.Matrix.symplecticUnit K m)
    (fun X ↦ PaperLib.Matrix.symplecticStarRing_star m X)).mp
    (PaperLib.Matrix.symplecticMatrix_transpose K m)
  exact (isSymplecticInvolution_iff K _).mpr (by rw [hfin, deg_matrix, deg_self, mul_one])
end SymplecticMatrixWitness

/-- Over `(2 : K) ≠ 0`, `selfAdjoint ℍ[K, a, b]` has `K`-dimension `1`. -/
theorem finrank_selfAdjoint_quaternionAlgebra (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (a b : K) : Module.finrank K (selfAdjoint ℍ[K, a, b]) = 1 := by
  let e : selfAdjoint ℍ[K, a, b] ≃ₗ[K] K :=
    ⟨⟨⟨fun q ↦ q.val.re, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
     fun r ↦ ⟨algebraMap K ℍ[K, a, b] r, by
       rw [selfAdjoint.mem_iff, _root_.QuaternionAlgebra.coe_algebraMap,
         _root_.QuaternionAlgebra.star_coe]⟩,
     fun q ↦ Subtype.ext <| by
       have z0 {x : K} (hx : -x = x) : x = 0 :=
         (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hx.symm :
           (2 : K) * x = 0)).resolve_left h2
       ext <;> simp [_root_.QuaternionAlgebra.coe_algebraMap,
         z0 (congrArg _root_.QuaternionAlgebra.imI (q.property : star q.val = q.val)),
         z0 (congrArg _root_.QuaternionAlgebra.imJ (q.property : star q.val = q.val)),
         z0 (congrArg _root_.QuaternionAlgebra.imK (q.property : star q.val = q.val))],
     fun r ↦ by simp [_root_.QuaternionAlgebra.coe_algebraMap]⟩
  rw [e.finrank_eq, Module.finrank_self]

/-- Over `(2 : K) ≠ 0`, `skewAdjoint ℍ[K, a, b]` has `K`-dimension `3`. -/
theorem finrank_skewAdjoint_quaternionAlgebra (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (a b : K) : Module.finrank K (skewAdjoint ℍ[K, a, b]) = 3 := by
  have hsum := finrank_selfAdjoint_add_finrank_skewAdjoint K ℍ[K, a, b] h2
  rw [finrank_selfAdjoint_quaternionAlgebra K h2 a b,
    _root_.QuaternionAlgebra.finrank_eq_four] at hsum; omega

/-- **Symplectic quaternion witness**: over `(2 : K) ≠ 0` with `a ≠ 0` and `b ≠ 0`, `ℍ[K, a, b]`
is a central simple `K`-algebra on which canonical quaternion conjugation is symplectic. -/
theorem isSymplecticInvolution_quaternionAlgebra {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Algebra.IsCentral K ℍ[K, a, b] ∧ IsSimpleRing ℍ[K, a, b] ∧
      IsSymplecticInvolution K ℍ[K, a, b] := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  refine ⟨TauCeti.QuaternionAlgebra.instIsCentral a (Units.mk0 b hb),
    TauCeti.QuaternionAlgebra.instIsSimpleRing (Units.mk0 a ha) (Units.mk0 b hb), ?_⟩
  rw [isSymplecticInvolution_iff, show deg K ℍ[K, a, b] = 2 from
    deg_eq_of_finrank_eq_sq (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num),
    finrank_selfAdjoint_quaternionAlgebra K h2 a b]
end ClassificationAndBaseChange
section ConcreteQuaternionWitnesses
/-- **Concrete `[Nontrivial]` symplectic witness over `ℝ`**: Hamilton's quaternions `ℍ[ℝ]`. -/
theorem isSymplecticInvolution_real_quaternion : IsSymplecticInvolution ℝ ℍ[ℝ] :=
  (isSymplecticInvolution_quaternionAlgebra two_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (neg_ne_zero.mpr one_ne_zero)).2.2

/-- **Concrete `[Nontrivial]` symplectic witness over `ℚ`**: rational quaternions `ℍ[ℚ]`. -/
theorem isSymplecticInvolution_rat_quaternion : IsSymplecticInvolution ℚ ℍ[ℚ] :=
  (isSymplecticInvolution_quaternionAlgebra two_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (neg_ne_zero.mpr one_ne_zero)).2.2
end ConcreteQuaternionWitnesses

/-! ### 7. Characteristic-free unitary Galois descent and Hermitian complex matrix witness -/
section UnitaryGaloisDescent
attribute [local instance] starRingOfComm
local instance instTrivialStarGaloisDescent {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

private def unitaryDescentLinearMap (K L : Type*) [Field K] [Field L] [Algebra K L]
    (ι : L ≃ₐ[K] L) (B : Type*) [Ring B] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
    [StarRing B] [IsUnitaryInvolution K L ι B] : L ⊗[K] selfAdjoint B →ₗ[L] B :=
  TensorProduct.AlgebraTensorModule.lift
    ⟨⟨fun l ↦ ⟨⟨fun x ↦ l •
        (x : B), fun x y ↦ smul_add l x.val y.val⟩, fun k x ↦ smul_comm l k x.val⟩,
      fun l₁ l₂ ↦ LinearMap.ext fun x ↦ add_smul l₁ l₂ x.val⟩,
     fun l₁ l₂ ↦ LinearMap.ext fun x ↦ mul_smul l₁ l₂ x.val⟩

private theorem unitaryDescentLinearMap_bijective (K L : Type*) [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (hdeg : Module.finrank K L = 2) {ι : L ≃ₐ[K] L}
    (hι : ι ≠ AlgEquiv.refl) (B : Type*) [Ring B] [Algebra K B] [Algebra L B]
    [IsScalarTower K L B] [StarRing B] [IsUnitaryInvolution K L ι B] :
    Function.Bijective (unitaryDescentLinearMap K L ι B) := by
  have _ : FiniteDimensional K L := .of_finrank_pos (by omega)
  obtain ⟨v, hv⟩ : ∃ v : L, ι v ≠ v := by by_contra! hall; exact hι (AlgEquiv.ext hall)
  have hli : LinearIndependent K ![1, v] := by
    rw [LinearIndependent.pair_iff]; intro c d hcd; by_cases hd : d = 0
    · subst hd
      rw [zero_smul, add_zero, _root_.Algebra.smul_def, mul_one, map_eq_zero] at hcd
      exact ⟨hcd, rfl⟩
    · refine False.elim (hv ?_)
      rw [show v = algebraMap K L (-d⁻¹ * c) by
        rw [show v = d⁻¹ • (-(c • (1 : L))) by
          rw [← eq_neg_of_add_eq_zero_right hcd, inv_smul_smul₀ hd]]
        simp [_root_.Algebra.smul_def, mul_comm], ι.commutes]
  let bL : Module.Basis (Fin 2) K L :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdeg])
  have hι_sq (x : L) : ι (ι x) = x :=
    AlgEquiv.congr_fun (orderOf_dvd_iff_pow_eq_one.mp
      (((IsGalois.card_aut_eq_finrank K L).trans hdeg) ▸ orderOf_dvd_natCard ι)) x
  let δ : L := v - ι v; have hδ : δ ≠ 0 := sub_ne_zero.mpr hv.symm
  have hι_δ_inv : ι δ⁻¹ = -δ⁻¹ := by
    rw [map_inv₀, show ι δ = -δ by dsimp [δ]; rw [map_sub, hι_sq, neg_sub], inv_neg]
  have hx1 (b : B) : δ⁻¹ • (v • star b - ι v • b) ∈ selfAdjoint B := by
    rw [selfAdjoint.mem_iff, IsUnitaryInvolution.star_smul_apply (K := K) (ι := ι), star_sub,
      IsUnitaryInvolution.star_smul_apply (K := K) (ι := ι),
      IsUnitaryInvolution.star_smul_apply (K := K) (ι := ι),
      star_star, hι_sq, hι_δ_inv, neg_smul, ← smul_neg, neg_sub]
  have hx2 (b : B) : δ⁻¹ • (b - star b) ∈ selfAdjoint B := by
    rw [selfAdjoint.mem_iff, IsUnitaryInvolution.star_smul_apply (K := K) (ι := ι), star_sub,
      star_star, hι_δ_inv, neg_smul, ← smul_neg, neg_sub]
  refine ⟨fun z₁ z₂ hz ↦ ?_, fun b ↦ ⟨(1 : L) ⊗ₜ[K] ⟨_, hx1 b⟩ + v ⊗ₜ[K] ⟨_, hx2 b⟩, ?_⟩⟩
  · rw [← sub_eq_zero, ← map_sub] at hz; rw [← sub_eq_zero]; generalize z₁ - z₂ = z at hz ⊢
    obtain ⟨x₀, x₁, rfl⟩ : ∃ x₀ x₁ : selfAdjoint B, z = (1 : L) ⊗ₜ[K] x₀ + v ⊗ₜ[K] x₁ := by
      refine TensorProduct.inductionOn z (motive := fun w ↦
          ∃ x₀ x₁ : selfAdjoint B, w = (1 : L) ⊗ₜ[K] x₀ + v ⊗ₜ[K] x₁)
        (fun l x ↦ ⟨bL.repr l 0 • x, bL.repr l 1 • x, ?_⟩)
        fun _ _ ⟨a₀, a₁, ha⟩ ⟨b₀, b₁, hb⟩ ↦ ⟨a₀ + b₀, a₁ + b₁, by
          rw [ha, hb, TensorProduct.tmul_add, TensorProduct.tmul_add, add_add_add_comm]⟩
      have hl : l = bL.repr l 0 • (1 : L) + bL.repr l 1 • v := by
        conv_lhs => rw [← bL.sum_repr l, Fin.sum_univ_two]
        simp [bL]
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, ← hl]
    change (1 : L) • (x₀ : B) + v • (x₁ : B) = 0 at hz; rw [one_smul] at hz
    have hstar := congrArg star hz
    rw [star_zero, star_add, x₀.property.star_eq, IsUnitaryInvolution.star_smul_apply (K :=
        K) (ι := ι),
      x₁.property.star_eq] at hstar
    have hsub : δ • (x₁ : B) = 0 := by
      dsimp [δ]; rw [sub_smul]; calc v • (x₁ : B) - ι v • (x₁ : B)
        _ = ((x₀ : B) + v • (x₁ : B)) - ((x₀ : B) + ι v • (x₁ : B)) := by abel
        _ = 0 := by rw [hz, hstar, sub_self]
    have hx₁0 : x₁ = 0 := Subtype.ext (by simpa [hδ] using congrArg (δ⁻¹ • ·) hsub)
    subst hx₁0; simp only [ZeroMemClass.coe_zero, smul_zero, add_zero] at hz
    have hx₀0 : x₀ = 0 := Subtype.ext hz; subst hx₀0; simp
  · change (1 : L) • (δ⁻¹ • (v • star b - ι v • b)) + v • (δ⁻¹ • (b - star b)) = b
    rw [one_smul, smul_comm v δ⁻¹, ← smul_add, smul_sub v b (star b),
      show v • star b - ι v • b + (v • b - v • star b) = δ • b by dsimp [δ]; rw [sub_smul]; abel,
      inv_smul_smul₀ hδ]

section UnitaryAPI
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] {ι : L ≃ₐ[K] L}

/-- **Characteristic-free unitary Galois descent**: in every characteristic (including
`char K = 2`), for a separable quadratic Galois extension `L / K` with `ι ≠ AlgEquiv.refl` and an
`L / K`-unitary involution on `B`, `l ⊗ₜ x ↦ l • (x : B)` gives `L ⊗[K] selfAdjoint B ≃ₗ[L] B`. -/
noncomputable def unitarySelfAdjointEquiv (hdeg : Module.finrank K L = 2) (hι : ι ≠ AlgEquiv.refl)
    (B : Type*) [Ring B] [Algebra K B] [Algebra L B] [IsScalarTower K L B] [StarRing B]
    [IsUnitaryInvolution K L ι B] : L ⊗[K] selfAdjoint B ≃ₗ[L] B :=
  LinearEquiv.ofBijective (unitaryDescentLinearMap K L ι B)
    (unitaryDescentLinearMap_bijective K L hdeg hι B)

/-- Evaluation of `unitarySelfAdjointEquiv` on pure tensors: `l ⊗ₜ x ↦ l • (x : B)`. -/
@[simp, grind =]
theorem unitarySelfAdjointEquiv_tmul (hdeg : Module.finrank K L = 2) (hι : ι ≠ AlgEquiv.refl)
    (B : Type*) [Ring B] [Algebra K B] [Algebra L B] [IsScalarTower K L B] [StarRing B]
    [IsUnitaryInvolution K L ι B] (l : L) (x : selfAdjoint B) :
    unitarySelfAdjointEquiv K L hdeg hι B (l ⊗ₜ[K] x) = l • (x : B) := (rfl)

/-- **Symmetric dimension under a unitary involution**:
`Module.finrank K (selfAdjoint B) = Module.finrank L B`. -/
theorem finrank_selfAdjoint_eq_finrank_of_isUnitaryInvolution (hdeg : Module.finrank K L = 2)
    (hι : ι ≠ AlgEquiv.refl) (B : Type*) [Ring B] [Algebra K B] [Algebra L B]
    [IsScalarTower K L B] [StarRing B] [IsUnitaryInvolution K L ι B] :
    Module.finrank K (selfAdjoint B) = Module.finrank L B := by
  rw [← Module.finrank_baseChange (R := L), (unitarySelfAdjointEquiv K L hdeg hι B).finrank_eq]

/-- **Symmetric dimension of a CSA with a unitary involution**:
`Module.finrank K (selfAdjoint B) = deg L B ^ 2`. -/
theorem finrank_selfAdjoint_eq_deg_sq_of_isUnitaryInvolution (hdeg : Module.finrank K L = 2)
    (hι : ι ≠ AlgEquiv.refl) (B : Type*) [Ring B] [Algebra K B] [Algebra L B]
    [IsScalarTower K L B] [Algebra.IsCentral L B] [IsSimpleRing B] [StarRing B]
    [IsUnitaryInvolution K L ι B] : Module.finrank K (selfAdjoint B) = deg L B ^ 2 := by
  rw [finrank_selfAdjoint_eq_finrank_of_isUnitaryInvolution K L hdeg hι B, deg_sq]
end UnitaryAPI
end UnitaryGaloisDescent
section ComplexHermitianWitness
/-- **Concrete `ℂ / ℝ` unitary involution witness**: conjugate transposition `M ↦ Mᴴ` on
`Matrix (Fin d) (Fin d) ℂ` is `ℂ / ℝ`-unitary relative to `Complex.conjAe`. -/
scoped instance instIsUnitaryInvolutionComplexMatrix (d : ℕ) :
    IsUnitaryInvolution ℝ ℂ Complex.conjAe (Matrix (Fin d) (Fin d) ℂ) where
  star_smul_apply z M := by ext i j; simp [_root_.Matrix.star_eq_conjTranspose]

private lemma complex_conjAe_ne_refl : Complex.conjAe ≠ AlgEquiv.refl := fun h ↦ by
  have hI : (starRingEnd ℂ) Complex.I = Complex.I := AlgEquiv.congr_fun h Complex.I
  rw [Complex.conj_I] at hI
  have h2I : (2 : ℂ) * Complex.I = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hI.symm
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)

/-- **Hermitian matrix dimension witness over `ℂ / ℝ`**: `selfAdjoint (Matrix (Fin d) (Fin d) ℂ)`
(`[NeZero d]`) has real dimension `d ^ 2`. -/
theorem finrank_real_selfAdjoint_complex_matrix (d : ℕ) [NeZero d] :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) = d ^ 2 := by
  have _ : Algebra.IsCentral ℂ (Matrix (Fin d) (Fin d) ℂ) := Algebra.IsCentral.matrix ℂ ℂ (Fin d)
  rw [finrank_selfAdjoint_eq_deg_sq_of_isUnitaryInvolution ℝ ℂ Complex.finrank_real_complex
    complex_conjAe_ne_refl (Matrix (Fin d) (Fin d) ℂ), deg_matrix, deg_self, mul_one]

/-- **Concrete `[Nontrivial]` negative witness for `IsUnitaryInvolution`**: ordinary transposition
`M ↦ Mᵀ` on `Matrix (Fin d) (Fin d) ℂ` (`[NeZero d]`) is not `ℂ / ℝ`-unitary. -/
theorem not_isUnitaryInvolution_complex_trivial (d : ℕ) [NeZero d] :
    let hS : StarRing (Matrix (Fin d) (Fin d) ℂ) :=
      let _ : StarRing ℂ := starRingOfComm
      _root_.Matrix.instStarRing
    ¬ @IsUnitaryInvolution ℝ ℂ _ _ _ Complex.conjAe (Matrix (Fin d) (Fin d) ℂ) hS.toStar _ _ := by
  intro hS hU; let _ : StarRing (Matrix (Fin d) (Fin d) ℂ) := hS
  have h00 := congrFun (congrFun (hU.star_smul_apply Complex.I (1 : Matrix (Fin d) (Fin d) ℂ)) 0) 0
  change Complex.I * 1 = (starRingEnd ℂ) Complex.I * 1 at h00
  rw [mul_one, mul_one, Complex.conj_I] at h00
  have h2I : (2 : ℂ) * Complex.I = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h00
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)
end ComplexHermitianWitness
end PaperLib.Algebra
