module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.KnotTheory.SeifertMatrix.SEquivalence

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Metabolic Seifert Matrices, Algebraic Sliceness, and Algebraic Concordance

This module develops metabolic Seifert matrices over commutative rings and principal ideal domains
together with Levine's algebraic sliceness and algebraic concordance relations on integral square
matrices up to Trotter–Murasugi S-equivalence (`TauCeti.KnotTheory.SeifertMatrix.SEquivalence`):

1. **Block determinant**: `Matrix.det_fromBlocks_zero₁₁_same` over any commutative ring.
2. **Metabolic matrices and PID metabolizers**: `IsMetabolicSeifertMatrix`, size parity, and the
   isotropic direct-summand characterizations over principal ideal domains.
3. **Structural closure and witnesses**: closure under reindexing, congruence, ring maps,
   transpose, negation, orthogonal sums, `V ⊕ (-V)`, and enlargements, plus `Fin 2` witnesses.
4. **Algebraic sliceness and concordance**: `IsAlgebraicallySlice` and `AlgebraicallyConcordant`
   on `IntegralSquareMatrix`, S-equivalence invariance, and orthogonal-sum compatibility.

## Main declarations

* `Matrix.det_fromBlocks_zero₁₁_same`: determinant `(-1) ^ Fintype.card κ * X.det * Y.det` of a
  `2 × 2` block matrix with zero top-left block on equal-sized finite index blocks.
* `TauCeti.KnotTheory.IsMetabolicSeifertMatrix`,
  `TauCeti.KnotTheory.isMetabolicSeifertMatrix_iff_exists_isCompl_free_metabolizer`,
  `TauCeti.KnotTheory.isMetabolicSeifertMatrix_iff_exists_isCompl_metabolizer`: metabolic Seifert
  matrices over commutative rings and their PID direct-summand characterizations.
* `TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.neg`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.transpose`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.map_neg_intCast`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.map_orthogonalSum_intCast`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant`: algebraic sliceness,
  operations, entrywise cast maps, and algebraic concordance on `IntegralSquareMatrix`.
-/

@[expose] public section

open Matrix

/-! ### Block determinant with a half-size zero block -/

namespace Matrix

private lemma sign_sumComm_fin :
    ∀ n : ℕ, Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) = (-1 : ℤˣ) ^ n
  | 0 => by
      have h : Equiv.sumComm (Fin 0) (Fin 0) = 1 := by ext (i | i) <;> exact Fin.elim0 i
      simp [h]
  | n + 1 => by
      let e : (Fin n ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 1) ≃ Fin (n + 1) ⊕ Fin (n + 1) :=
        Equiv.sumCongr finSumFinEquiv finSumFinEquiv
      let σ := Equiv.sumSumSumComm (Fin n) (Fin 1) (Fin n) (Fin 1)
      have hconj : (e.trans (Equiv.sumComm (Fin (n + 1)) (Fin (n + 1)))).trans e.symm =
          Equiv.sumComm (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) := by
        ext ((i | i) | (j | j)) <;> simp [e]
      have hconj₂ : (σ.symm.trans (Equiv.sumComm (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1))).trans σ =
          Equiv.Perm.sumCongr (Equiv.sumComm (Fin n) (Fin n)) (Equiv.sumComm (Fin 1) (Fin 1)) := by
        ext ((i | i) | (j | j)) <;> rfl
      have hfin1 : Equiv.sumComm (Fin 1) (Fin 1) = Equiv.swap (Sum.inl 0) (Sum.inr 0) := by
        ext (i | i) <;> rw [Subsingleton.elim i 0] <;> rfl
      rw [← Equiv.Perm.sign_trans_trans_symm _ e, hconj,
        ← Equiv.Perm.sign_symm_trans_trans _ σ, hconj₂, Equiv.Perm.sign_sumCongr,
        sign_sumComm_fin n, hfin1, Equiv.Perm.sign_swap (by simp), pow_succ]

/-- The determinant of a `2 × 2` block matrix over a commutative ring with zero top-left block on
two copies of a finite index type `κ` equals `(-1) ^ Fintype.card κ * X.det * Y.det`. -/
theorem det_fromBlocks_zero₁₁_same {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (X Y Z : Matrix κ κ R) :
    (Matrix.fromBlocks (0 : Matrix κ κ R) X Y Z).det =
      (-1) ^ Fintype.card κ * X.det * Y.det := by
  let e : κ ⊕ κ ≃ Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ) :=
    Equiv.sumCongr (Fintype.equivFin κ) (Fintype.equivFin κ)
  have hsign : Equiv.Perm.sign (Equiv.sumComm κ κ) = (-1 : ℤˣ) ^ Fintype.card κ := by
    have hconj :
        (e.trans (Equiv.sumComm (Fin (Fintype.card κ)) (Fin (Fintype.card κ)))).trans e.symm =
          Equiv.sumComm κ κ := by ext (i | i) <;> simp [e]
    rw [← hconj, Equiv.Perm.sign_trans_trans_symm, sign_sumComm_fin]
  let U : Matrix (κ ⊕ κ) (κ ⊕ κ) R :=
    (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) R).submatrix (Equiv.sumComm κ κ) id
  have hU_eq : U = Matrix.fromBlocks 0 1 1 0 := by
    ext (i | i) (j | j) <;> simp [U, Matrix.one_apply]
  have hU_det : U.det = (-1 : R) ^ Fintype.card κ := by
    simpa [U, hsign] using Matrix.det_permute (Equiv.sumComm κ κ) (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) R)
  have hmul : Matrix.fromBlocks (0 : Matrix κ κ R) X Y Z * U = Matrix.fromBlocks X 0 Z Y := by
    rw [hU_eq, Matrix.fromBlocks_multiply]; simp
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hU_det, Matrix.det_fromBlocks_zero₁₂] at hdet
  calc (Matrix.fromBlocks (0 : Matrix κ κ R) X Y Z).det
      = (Matrix.fromBlocks (0 : Matrix κ κ R) X Y Z).det * (-1 : R) ^ Fintype.card κ *
          (-1 : R) ^ Fintype.card κ := by
        rw [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    _ = (-1) ^ Fintype.card κ * X.det * Y.det := by rw [hdet]; ring

end Matrix

/-! ### Metabolic Seifert matrices and PID metabolizers -/

namespace TauCeti.KnotTheory

section Metabolic

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A square matrix `V` over a commutative ring `R` is a *metabolic Seifert matrix* if there exist
`g : ℕ`, a bijection `e : ι ≃ Fin g ⊕ Fin g`, and an invertible matrix `P` (`IsUnit P.det`) such
that the top-left `g × g` block `(P * V.submatrix e.symm e.symm * Pᵀ).toBlocks₁₁` vanishes. -/
def IsMetabolicSeifertMatrix (V : Matrix ι ι R) : Prop :=
  ∃ (g : ℕ) (e : ι ≃ Fin g ⊕ Fin g) (P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R),
    IsUnit P.det ∧ (P * V.submatrix e.symm e.symm * Pᵀ).toBlocks₁₁ = 0

/-- Defining formula for `IsMetabolicSeifertMatrix`. -/
theorem isMetabolicSeifertMatrix_def (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix V =
      ∃ (g : ℕ) (e : ι ≃ Fin g ⊕ Fin g) (P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R),
        IsUnit P.det ∧ (P * V.submatrix e.symm e.symm * Pᵀ).toBlocks₁₁ = 0 := rfl

/-- Definitional equivalence for `IsMetabolicSeifertMatrix`. -/
@[grind =] theorem isMetabolicSeifertMatrix_iff (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix V ↔
      ∃ (g : ℕ) (e : ι ≃ Fin g ⊕ Fin g) (P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R),
        IsUnit P.det ∧ (P * V.submatrix e.symm e.symm * Pᵀ).toBlocks₁₁ = 0 := Iff.rfl

/-- Every metabolic Seifert matrix on a finite index set has size `2 * g` for some `g : ℕ`. -/
theorem IsMetabolicSeifertMatrix.exists_card_eq_two_mul [Fintype ι] {V : Matrix ι ι R} :
    IsMetabolicSeifertMatrix V → ∃ g : ℕ, Fintype.card ι = 2 * g := fun ⟨g, e, _, _, _⟩ ↦
  ⟨g, by rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, two_mul]⟩

/-- Every metabolic Seifert matrix on a finite index set has even size. -/
theorem IsMetabolicSeifertMatrix.card_even [Fintype ι] {V : Matrix ι ι R}
    (h : IsMetabolicSeifertMatrix V) : Even (Fintype.card ι) :=
  let ⟨g, hg⟩ := h.exists_card_eq_two_mul; ⟨g, by omega⟩

/-- No square matrix on a finite index set of odd cardinality is metabolic. -/
theorem not_isMetabolicSeifertMatrix_of_odd_card [Fintype ι] (h : Odd (Fintype.card ι))
    (V : Matrix ι ι R) : ¬ IsMetabolicSeifertMatrix V :=
  fun hV ↦ (Nat.not_even_iff_odd.mpr h) hV.card_even

/-- Over a principal ideal domain `R`, a finite square matrix `V` is metabolic if and only if the
free module `ι → R` splits as an internal direct sum `L ⊕ K` of finitely generated free submodules
of equal finite rank (`Module.finrank R L = Module.finrank R K`) such that `L` is isotropic for the
bilinear pairing `(x, y) ↦ x ⬝ᵥ V *ᵥ y`. -/
theorem isMetabolicSeifertMatrix_iff_exists_isCompl_free_metabolizer
    [IsDomain R] [IsPrincipalIdealRing R] [Fintype ι] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix V ↔
      ∃ L K : Submodule R (ι → R),
        IsCompl L K ∧ Module.Free R L ∧ Module.Finite R L ∧ Module.Free R K ∧ Module.Finite R K ∧
          Module.finrank R L = Module.finrank R K ∧
          ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ V *ᵥ y = 0 := by
  constructor
  · rintro ⟨g, e, P, hP, hzero⟩
    have hPT : IsUnit Pᵀ.det := by rwa [det_transpose]
    let eP : (Fin g ⊕ Fin g → R) ≃ₗ[R] (Fin g ⊕ Fin g → R) :=
      { toFun := Pᵀ.mulVecLin
        map_add' := map_add Pᵀ.mulVecLin
        map_smul' := map_smul Pᵀ.mulVecLin
        invFun := (Pᵀ)⁻¹.mulVecLin
        left_inv := fun z ↦ by
          change (Pᵀ)⁻¹ *ᵥ (Pᵀ *ᵥ z) = z
          rw [mulVec_mulVec, Matrix.nonsing_inv_mul Pᵀ hPT, one_mulVec]
        right_inv := fun z ↦ by
          change Pᵀ *ᵥ ((Pᵀ)⁻¹ *ᵥ z) = z
          rw [mulVec_mulVec, Matrix.mul_nonsing_inv Pᵀ hPT, one_mulVec] }
    let φ : (Fin g ⊕ Fin g → R) ≃ₗ[R] (ι → R) := eP.trans (LinearEquiv.funCongrLeft R R e)
    let inlL : (Fin g → R) →ₗ[R] (Fin g ⊕ Fin g → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin g) (Fin g) R R).symm.toLinearMap.comp
        (LinearMap.inl R (Fin g → R) (Fin g → R))
    let inrL : (Fin g → R) →ₗ[R] (Fin g ⊕ Fin g → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin g) (Fin g) R R).symm.toLinearMap.comp
        (LinearMap.inr R (Fin g → R) (Fin g → R))
    have hinl (u : Fin g → R) : inlL u = Sum.elim u (0 : Fin g → R) := by ext (_ | _) <;> rfl
    have hinr (v : Fin g → R) : inrL v = Sum.elim (0 : Fin g → R) v := by ext (_ | _) <;> rfl
    let fL := φ.toLinearMap.comp inlL
    let fK := φ.toLinearMap.comp inrL
    have hfL : Function.Injective fL := φ.injective.comp fun u v h ↦ by
      ext i; exact congrFun (hinl u ▸ hinl v ▸ h) (Sum.inl i)
    have hfK : Function.Injective fK := φ.injective.comp fun u v h ↦ by
      ext i; exact congrFun (hinr u ▸ hinr v ▸ h) (Sum.inr i)
    have eL : (Fin g → R) ≃ₗ[R] LinearMap.range fL := LinearEquiv.ofInjective fL hfL
    have eK : (Fin g → R) ≃ₗ[R] LinearMap.range fK := LinearEquiv.ofInjective fK hfK
    refine ⟨LinearMap.range fL, LinearMap.range fK, IsCompl.of_eq ?_ ?_,
      Module.Free.of_equiv eL, Module.Finite.equiv eL,
      Module.Free.of_equiv eK, Module.Finite.equiv eK,
      eL.symm.finrank_eq.trans eK.finrank_eq, ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      have huv : Sum.elim u (0 : Fin g → R) = Sum.elim (0 : Fin g → R) v := by
        simpa [fL, fK, hinl, hinr] using φ.injective hv.symm
      have hu0 : u = 0 := by ext i; simpa using congrFun huv (Sum.inl i)
      simp [hu0]
    · rw [Submodule.eq_top_iff']
      intro x
      let w := φ.symm x
      have hw : inlL (w ∘ Sum.inl) + inrL (w ∘ Sum.inr) = w := by
        ext (_ | _) <;> simp [hinl, hinr]
      have hx : fL (w ∘ Sum.inl) + fK (w ∘ Sum.inr) = x := by
        change φ (inlL (w ∘ Sum.inl)) + φ (inrL (w ∘ Sum.inr)) = x
        rw [← map_add φ, hw, φ.apply_symm_apply]
      exact hx ▸ Submodule.add_mem_sup ⟨w ∘ Sum.inl, rfl⟩ ⟨w ∘ Sum.inr, rfl⟩
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      have hφ (z : Fin g ⊕ Fin g → R) : φ z = (Pᵀ *ᵥ z) ∘ e := rfl
      have hreindex (x' y' : Fin g ⊕ Fin g → R) :
          (x' ∘ e) ⬝ᵥ V *ᵥ (y' ∘ e) = x' ⬝ᵥ V.submatrix e.symm e.symm *ᵥ y' := by
        simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
        refine (e.symm.sum_comp (fun i ↦ x' (e i) * ∑ j, V i j * y' (e j))).symm.trans ?_
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [e.apply_symm_apply]
        refine congrArg (x' a * ·) ((e.symm.sum_comp _).symm.trans ?_)
        exact Finset.sum_congr rfl fun b _ ↦ by rw [e.apply_symm_apply]
      change φ (inlL u) ⬝ᵥ V *ᵥ φ (inlL v) = 0
      rw [hφ, hφ, hinl, hinl, hreindex, ← vecMul_transpose, transpose_transpose,
        dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]
      set M := P * V.submatrix e.symm e.symm * Pᵀ
      have hM : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
        M.fromBlocks_toBlocks.symm
      rw [hM, hzero, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp
  · rintro ⟨L, K, hLK, _, _, _, _, hrank, hiso⟩
    let bL : Module.Basis (Fin (Module.finrank R L)) R L := Module.finBasis R L
    let bK : Module.Basis (Fin (Module.finrank R L)) R K :=
      (Module.finBasis R K).reindex (finCongr hrank.symm)
    let b : Module.Basis (Fin (Module.finrank R L) ⊕ Fin (Module.finrank R L)) R (ι → R) :=
      (bL.prod bK).map (Submodule.prodEquivOfIsCompl L K hLK)
    let e : ι ≃ Fin (Module.finrank R L) ⊕ Fin (Module.finrank R L) :=
      (Pi.basisFun R ι).indexEquiv b
    let P : Matrix _ _ R := Matrix.of fun p q ↦ b p (e.symm q)
    let Q : Matrix _ _ R := Matrix.of fun q p ↦ b.repr (Pi.basisFun R ι (e.symm q)) p
    have hQP : Q * P = 1 := by
      ext q r
      classical
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum := congrFun (b.sum_repr (Pi.basisFun R ι (e.symm q))) (e.symm r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply,
        Pi.single_apply, e.symm.injective.eq_iff] at hsum
      simpa [P, Q, eq_comm] using hsum
    have hP : IsUnit P.det :=
      IsUnit.of_mul_eq_one Q.det (by rw [mul_comm, ← det_mul, hQP, det_one])
    refine ⟨Module.finrank R L, e, P, hP, Matrix.ext fun i j ↦ ?_⟩
    have hmul : (P * V.submatrix e.symm e.symm * Pᵀ) (Sum.inl i) (Sum.inl j) =
        b (Sum.inl i) ⬝ᵥ V *ᵥ b (Sum.inl j) := by
      simp only [P, Matrix.mul_apply, transpose_apply, submatrix_apply, of_apply, dotProduct,
        mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (e.symm.sum_comp (fun a ↦ ∑ c, b (Sum.inl i) a * V a (e.symm c) *
        b (Sum.inl j) (e.symm c))).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
      exact (e.symm.sum_comp (fun c ↦ b (Sum.inl i) a * V a c * b (Sum.inl j) c)).trans
        (Finset.sum_congr rfl fun c _ ↦ mul_assoc _ _ _)
    have hb (k : Fin (Module.finrank R L)) : b (Sum.inl k) = (bL k : ι → R) := by
      simp [b, Module.Basis.prod_apply]
    simpa [toBlocks₁₁, hmul, hb] using hiso (bL i) (bL i).property (bL j) (bL j).property

/-- Over a principal ideal domain `R`, a finite square matrix `V` is metabolic if and only if the
free module `ι → R` splits as an internal direct sum `L ⊕ K` of equal-rank submodules (which are
automatically free and finitely generated over the PID `R`) such that `L` is isotropic for the
bilinear pairing `(x, y) ↦ x ⬝ᵥ V *ᵥ y`. -/
theorem isMetabolicSeifertMatrix_iff_exists_isCompl_metabolizer
    [IsDomain R] [IsPrincipalIdealRing R] [Fintype ι] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix V ↔
      ∃ L K : Submodule R (ι → R),
        IsCompl L K ∧ Module.finrank R L = Module.finrank R K ∧
          ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ V *ᵥ y = 0 := by
  rw [isMetabolicSeifertMatrix_iff_exists_isCompl_free_metabolizer]
  exact ⟨fun ⟨L, K, hLK, _, _, _, _, hr, hi⟩ ↦ ⟨L, K, hLK, hr, hi⟩,
    fun ⟨L, K, hLK, hr, hi⟩ ↦ ⟨L, K, hLK, inferInstance, inferInstance,
      inferInstance, inferInstance, hr, hi⟩⟩

/-! ### Structural closure of metabolic Seifert matrices -/

/-- Every matrix on an empty index type is metabolic (with `g = 0`). -/
theorem isMetabolicSeifertMatrix_of_isEmpty [IsEmpty ι] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix V :=
  ⟨0, Equiv.equivOfIsEmpty ι (Fin 0 ⊕ Fin 0), 1, by simp, Matrix.ext fun i ↦ Fin.elim0 i⟩

/-- The zero matrix on a finite index set of even cardinality is metabolic. -/
theorem isMetabolicSeifertMatrix_zero_of_even [Fintype ι] :
    Even (Fintype.card ι) → IsMetabolicSeifertMatrix (0 : Matrix ι ι R) := fun ⟨g, hg⟩ ↦
  ⟨g, Fintype.equivOfCardEq (by simp [hg]), 1, by simp, Matrix.ext fun _ _ ↦ by simp [toBlocks₁₁]⟩

/-- Simultaneous bijective reindexing preserves metabolicity. -/
theorem IsMetabolicSeifertMatrix.submatrix_equiv {κ : Type*} (e' : κ ≃ ι) {V : Matrix ι ι R}
    (h : IsMetabolicSeifertMatrix V) : IsMetabolicSeifertMatrix (V.submatrix e' e') := by
  obtain ⟨g, e, P, hP, hzero⟩ := h
  refine ⟨g, e'.trans e, P, hP, ?_⟩
  have hsub : (V.submatrix e' e').submatrix (e'.trans e).symm (e'.trans e).symm =
      V.submatrix e.symm e.symm := by ext; simp
  rwa [hsub]

/-- Simultaneous bijective reindexing preserves and reflects metabolicity of a square matrix. -/
@[simp, grind =]
theorem isMetabolicSeifertMatrix_submatrix_equiv_iff {κ : Type*} (e' : κ ≃ ι) (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix (V.submatrix e' e') ↔ IsMetabolicSeifertMatrix V :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e'.symm, fun h ↦ h.submatrix_equiv e'⟩

/-- Congruence `V ↦ Q * V * Qᵀ` by an invertible matrix `Q` preserves metabolicity. -/
theorem IsMetabolicSeifertMatrix.congr [Fintype ι] [DecidableEq ι] {Q V : Matrix ι ι R}
    (hQ : IsUnit Q.det) (hV : IsMetabolicSeifertMatrix V) :
    IsMetabolicSeifertMatrix (Q * V * Qᵀ) := by
  obtain ⟨g, e, P, hP, hzero⟩ := hV
  let Qe : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := Q.submatrix e.symm e.symm
  have hQe_det : IsUnit Qe.det := by simpa [Qe] using hQ
  have hQe_inv_mul : Qe⁻¹ * Qe = 1 := Matrix.nonsing_inv_mul Qe hQe_det
  have hQe_inv_det : IsUnit Qe⁻¹.det :=
    IsUnit.of_mul_eq_one Qe.det (by rw [← det_mul, hQe_inv_mul, det_one])
  have hsub : (Q * V * Qᵀ).submatrix e.symm e.symm = Qe * V.submatrix e.symm e.symm * Qeᵀ := by
    change _ = Qe * V.submatrix e.symm e.symm * Qᵀ.submatrix e.symm e.symm
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  refine ⟨g, e, P * Qe⁻¹, by rw [det_mul]; exact hP.mul hQe_inv_det, ?_⟩
  have hT : Qeᵀ * (Qe⁻¹)ᵀ = 1 := by rw [← transpose_mul, hQe_inv_mul, transpose_one]
  have hcancel : P * Qe⁻¹ * (Qe * V.submatrix e.symm e.symm * Qeᵀ) * (P * Qe⁻¹)ᵀ =
      P * V.submatrix e.symm e.symm * Pᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qe⁻¹, hQe_inv_mul, Matrix.one_mul,
      ← Matrix.mul_assoc Qeᵀ, hT, Matrix.one_mul]
  rw [hsub, hcancel, hzero]

/-- Congruence by an invertible matrix preserves and reflects metabolicity. -/
theorem isMetabolicSeifertMatrix_congr_iff [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι R}
    (hQ : IsUnit Q.det) (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix (Q * V * Qᵀ) ↔ IsMetabolicSeifertMatrix V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr hQ⟩
  have hQinv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ
  have hQinv_det : IsUnit Q⁻¹.det :=
    IsUnit.of_mul_eq_one Q.det (by rw [← det_mul, hQinv_mul, det_one])
  have hT : Qᵀ * (Q⁻¹)ᵀ = 1 := by rw [← transpose_mul, hQinv_mul, transpose_one]
  have hcancel : Q⁻¹ * (Q * V * Qᵀ) * (Q⁻¹)ᵀ = V := by
    simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hQinv_mul, Matrix.one_mul]
  exact hcancel ▸ h.congr hQinv_det

/-- Ring homomorphisms preserve metabolic Seifert matrices. -/
theorem IsMetabolicSeifertMatrix.map {S : Type*} [CommRing S] (f : R →+* S) {V : Matrix ι ι R}
    (h : IsMetabolicSeifertMatrix V) : IsMetabolicSeifertMatrix (V.map f) := by
  obtain ⟨g, e, P, hP, hzero⟩ := h
  refine ⟨g, e, P.map f, RingHom.map_det f P ▸ hP.map f, Matrix.ext fun i j ↦ ?_⟩
  have hmap : P.map f * (V.map f).submatrix e.symm e.symm * (P.map f)ᵀ =
      (P * V.submatrix e.symm e.symm * Pᵀ).map f := by
    simp [Matrix.map_mul, Matrix.transpose_map, Matrix.submatrix_map]
  simpa [hmap, toBlocks₁₁] using congrArg f (congrFun (congrFun hzero i) j)

/-- Transposing a metabolic Seifert matrix yields a metabolic Seifert matrix. -/
theorem IsMetabolicSeifertMatrix.transpose {V : Matrix ι ι R} (h : IsMetabolicSeifertMatrix V) :
    IsMetabolicSeifertMatrix Vᵀ := by
  obtain ⟨g, e, P, hP, hzero⟩ := h
  refine ⟨g, e, P, hP, Matrix.ext fun i j ↦ ?_⟩
  have hT : P * (Vᵀ).submatrix e.symm e.symm * Pᵀ =
      (P * V.submatrix e.symm e.symm * Pᵀ)ᵀ := by
    change P * (V.submatrix e.symm e.symm)ᵀ * Pᵀ = _
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  simpa [hT, toBlocks₁₁, transpose_apply] using congrFun (congrFun hzero j) i

/-- Transposing a square matrix preserves and reflects metabolicity. -/
@[simp, grind =] theorem isMetabolicSeifertMatrix_transpose_iff (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix Vᵀ ↔ IsMetabolicSeifertMatrix V :=
  ⟨fun h ↦ by simpa using h.transpose, IsMetabolicSeifertMatrix.transpose⟩

/-- Negating a metabolic Seifert matrix yields a metabolic Seifert matrix. -/
theorem IsMetabolicSeifertMatrix.neg {V : Matrix ι ι R} (h : IsMetabolicSeifertMatrix V) :
    IsMetabolicSeifertMatrix (-V) := by
  obtain ⟨g, e, P, hP, hzero⟩ := h
  refine ⟨g, e, P, hP, Matrix.ext fun i j ↦ ?_⟩
  have hneg : P * (-V).submatrix e.symm e.symm * Pᵀ = -(P * V.submatrix e.symm e.symm * Pᵀ) := by
    simp [Matrix.submatrix_neg]
  simpa [hneg, toBlocks₁₁] using congrFun (congrFun hzero i) j

/-- Negating a square matrix preserves and reflects metabolicity. -/
@[simp, grind =] theorem isMetabolicSeifertMatrix_neg_iff (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix (-V) ↔ IsMetabolicSeifertMatrix V :=
  ⟨fun h ↦ by simpa using h.neg, IsMetabolicSeifertMatrix.neg⟩

/-- The orthogonal block sum of two metabolic Seifert matrices is metabolic. -/
theorem IsMetabolicSeifertMatrix.fromBlocks_zero {κ : Type*} {V : Matrix ι ι R} {W : Matrix κ κ R}
    (hV : IsMetabolicSeifertMatrix V) (hW : IsMetabolicSeifertMatrix W) :
    IsMetabolicSeifertMatrix (Matrix.fromBlocks V 0 0 W) := by
  obtain ⟨g₁, e₁, P₁, hP₁, hz₁⟩ := hV
  obtain ⟨g₂, e₂, P₂, hP₂, hz₂⟩ := hW
  let σ : (Fin g₁ ⊕ Fin g₁) ⊕ (Fin g₂ ⊕ Fin g₂) ≃ Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) :=
    (Equiv.sumSumSumComm (Fin g₁) (Fin g₁) (Fin g₂) (Fin g₂)).trans
      (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
  let e : ι ⊕ κ ≃ Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) := (Equiv.sumCongr e₁ e₂).trans σ
  let P : Matrix (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) R :=
    (Matrix.fromBlocks P₁ 0 0 P₂).submatrix σ.symm σ.symm
  have hP : IsUnit P.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
    exact hP₁.mul hP₂
  refine ⟨g₁ + g₂, e, P, hP, Matrix.ext fun p q ↦ ?_⟩
  have hprod : P * (Matrix.fromBlocks V 0 0 W).submatrix e.symm e.symm * Pᵀ =
      (Matrix.fromBlocks (P₁ * V.submatrix e₁.symm e₁.symm * P₁ᵀ) 0 0
        (P₂ * W.submatrix e₂.symm e₂.symm * P₂ᵀ)).submatrix σ.symm σ.symm := by
    have hsub : (Matrix.fromBlocks V 0 0 W).submatrix (Equiv.sumCongr e₁ e₂).symm
        (Equiv.sumCongr e₁ e₂).symm =
        Matrix.fromBlocks (V.submatrix e₁.symm e₁.symm) 0 0 (W.submatrix e₂.symm e₂.symm) := by
      ext (_ | _) (_ | _) <;> rfl
    change P * ((Matrix.fromBlocks V 0 0 W).submatrix (Equiv.sumCongr e₁ e₂).symm
      (Equiv.sumCongr e₁ e₂).symm).submatrix σ.symm σ.symm * Pᵀ = _
    have hPT : Pᵀ = (Matrix.fromBlocks P₁ 0 0 P₂)ᵀ.submatrix σ.symm σ.symm := rfl
    rw [hsub, hPT, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  rw [hprod, toBlocks₁₁, of_apply, submatrix_apply, Matrix.zero_apply]
  obtain ⟨p', rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨q', rfl⟩ := finSumFinEquiv.surjective q
  rcases p' with i | i <;> rcases q' with j | j
  · simpa [σ, toBlocks₁₁] using congrFun (congrFun hz₁ i) j
  · simp [σ]
  · simp [σ]
  · simpa [σ, toBlocks₁₁] using congrFun (congrFun hz₂ i) j

/-- For *every* finite square matrix `V`, the doubled orthogonal difference `fromBlocks V 0 0 (-V)`
is metabolic (even when `V` itself is not metabolic). -/
theorem isMetabolicSeifertMatrix_fromBlocks_neg_self [Finite ι] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix (Matrix.fromBlocks V 0 0 (-V)) := by
  cases nonempty_fintype ι
  let e₀ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e : ι ⊕ ι ≃ Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι) := Equiv.sumCongr e₀ e₀
  let P : Matrix (Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι))
      (Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι)) R := Matrix.fromBlocks 1 1 0 1
  refine ⟨Fintype.card ι, e, P, by simp [P], Matrix.ext fun i j ↦ ?_⟩
  have hsub : (Matrix.fromBlocks V 0 0 (-V)).submatrix e.symm e.symm =
      Matrix.fromBlocks (V.submatrix e₀.symm e₀.symm) 0 0 (-V.submatrix e₀.symm e₀.symm) := by
    ext (_ | _) (_ | _) <;> rfl
  rw [hsub]
  simp [P, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, toBlocks₁₁]

/-- Every elementary column enlargement of a metabolic Seifert matrix is metabolic. -/
theorem IsMetabolicSeifertMatrix.enlargeColumn {V : Matrix ι ι R} (hV : IsMetabolicSeifertMatrix V)
    (ξ : ι → R) : IsMetabolicSeifertMatrix (TauCeti.KnotTheory.enlargeColumn V ξ) := by
  obtain ⟨g, e, P, hP, hzero⟩ := hV
  let swapFin2 : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    (finSumFinEquiv (m := 1) (n := 1)).symm.trans (Equiv.sumComm (Fin 1) (Fin 1))
  let τ : (Fin g ⊕ Fin g) ⊕ Fin 2 ≃ Fin (g + 1) ⊕ Fin (g + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin g ⊕ Fin g)) swapFin2).trans
      ((Equiv.sumSumSumComm (Fin g) (Fin g) (Fin 1) (Fin 1)).trans
        (Equiv.sumCongr finSumFinEquiv finSumFinEquiv))
  let e_new : ι ⊕ Fin 2 ≃ Fin (g + 1) ⊕ Fin (g + 1) :=
    (Equiv.sumCongr e (Equiv.refl (Fin 2))).trans τ
  let Q₀ : Matrix ((Fin g ⊕ Fin g) ⊕ Fin 2) ((Fin g ⊕ Fin g) ⊕ Fin 2) R :=
    Matrix.fromBlocks P 0 0 1
  let P_new : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R :=
    Q₀.submatrix τ.symm τ.symm
  refine ⟨g + 1, e_new, P_new, by simpa [P_new, Q₀] using hP, Matrix.ext fun p q ↦ ?_⟩
  let V' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := V.submatrix e.symm e.symm
  let ξ' : Fin g ⊕ Fin g → R := ξ ∘ e.symm
  have hsub : (TauCeti.KnotTheory.enlargeColumn V ξ).submatrix
      (Equiv.sumCongr e (Equiv.refl (Fin 2))).symm
      (Equiv.sumCongr e (Equiv.refl (Fin 2))).symm =
      TauCeti.KnotTheory.enlargeColumn V' ξ' := by
    ext (a | a) (b | b)
    · simp [V']
    · fin_cases b <;> simp [ξ']
    · fin_cases a <;> simp
    · fin_cases a <;> fin_cases b <;> simp
  have hprod : P_new * (TauCeti.KnotTheory.enlargeColumn V ξ).submatrix e_new.symm e_new.symm *
      P_newᵀ = (Q₀ * TauCeti.KnotTheory.enlargeColumn V' ξ' * Q₀ᵀ).submatrix τ.symm τ.symm := by
    change P_new * ((TauCeti.KnotTheory.enlargeColumn V ξ).submatrix
      (Equiv.sumCongr e (Equiv.refl (Fin 2))).symm
      (Equiv.sumCongr e (Equiv.refl (Fin 2))).symm).submatrix τ.symm τ.symm * P_newᵀ = _
    have hPT : P_newᵀ = Q₀ᵀ.submatrix τ.symm τ.symm := rfl
    rw [hsub, hPT, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hswap0 : swapFin2.symm (Sum.inl 0) = 1 := rfl
  rw [hprod, toBlocks₁₁, of_apply, submatrix_apply, Matrix.zero_apply]
  have hτl (k : Fin g) : τ.symm (Sum.inl (finSumFinEquiv (Sum.inl k))) = Sum.inl (Sum.inl k) := by
    simp [τ]
  have hτr (k : Fin 1) : τ.symm (Sum.inl (finSumFinEquiv (Sum.inr k))) = Sum.inr 1 := by
    rw [Subsingleton.elim k 0]; simp [τ, hswap0]
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective p <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective q
  · have hentry : (Q₀ * TauCeti.KnotTheory.enlargeColumn V' ξ' * Q₀ᵀ)
        (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = (P * V' * Pᵀ) (Sum.inl i) (Sum.inl j) := by
      simp [Q₀, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hτl, hτl, hentry]
    exact congrFun (congrFun hzero i) j
  · rw [hτl, hτr]; simp [Q₀, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rw [hτr, hτl]; simp [Q₀, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rw [hτr, hτr]; simp [Q₀, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Every elementary row enlargement of a metabolic Seifert matrix is metabolic. -/
theorem IsMetabolicSeifertMatrix.enlargeRow {V : Matrix ι ι R} (hV : IsMetabolicSeifertMatrix V)
    (η : ι → R) : IsMetabolicSeifertMatrix (TauCeti.KnotTheory.enlargeRow V η) :=
  enlargeRow_def V η ▸ (hV.transpose.enlargeColumn η).transpose

/-- Every canonically reindexed column enlargement of a metabolic matrix is metabolic. -/
theorem IsMetabolicSeifertMatrix.enlargeColumnFin {n : ℕ} {V : Matrix (Fin n) (Fin n) R}
    (hV : IsMetabolicSeifertMatrix V) (ξ : Fin n → R) :
    IsMetabolicSeifertMatrix (TauCeti.KnotTheory.enlargeColumnFin V ξ) :=
  enlargeColumnFin_def V ξ ▸ (hV.enlargeColumn ξ).submatrix_equiv finSumFinEquiv.symm

/-- Every canonically reindexed row enlargement of a metabolic matrix is metabolic. -/
theorem IsMetabolicSeifertMatrix.enlargeRowFin {n : ℕ} {V : Matrix (Fin n) (Fin n) R}
    (hV : IsMetabolicSeifertMatrix V) (η : Fin n → R) :
    IsMetabolicSeifertMatrix (TauCeti.KnotTheory.enlargeRowFin V η) :=
  enlargeRowFin_def V η ▸ (hV.enlargeRow η).submatrix_equiv finSumFinEquiv.symm

/-- Positive `Fin 2` witness: over any nontrivial commutative ring `R`, there exists a nonzero
metabolic `2 × 2` matrix over `R`. -/
theorem exists_isMetabolicSeifertMatrix_fin_two [Nontrivial R] :
    ∃ V : Matrix (Fin 2) (Fin 2) R, V ≠ 0 ∧ IsMetabolicSeifertMatrix V := by
  let σ : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  refine ⟨(Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 (-1)).submatrix σ σ, fun h ↦ ?_,
    (isMetabolicSeifertMatrix_fromBlocks_neg_self 1).submatrix_equiv σ⟩
  have h00 := congrFun (congrFun h (σ.symm (Sum.inl 0))) (σ.symm (Sum.inl 0))
  simp at h00

end Metabolic

/-- The `2 × 2` identity matrix over `ℤ` is not a metabolic Seifert matrix, because its quadratic
form is strictly positive on every nonzero integer vector. -/
theorem not_isMetabolicSeifertMatrix_one_fin_two_int :
    ¬ IsMetabolicSeifertMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨g, e, P, hP, hzero⟩
  have hg : g = 1 := by
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_sum] at hcard
    omega
  subst hg
  have hsub : (1 : Matrix (Fin 2) (Fin 2) ℤ).submatrix e.symm e.symm = 1 := by
    ext a b; simp [Matrix.one_apply, e.symm.injective.eq_iff]
  rw [hsub, Matrix.mul_one] at hzero
  have h00 := congrFun (congrFun hzero 0) 0
  simp only [toBlocks₁₁, of_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.zero_apply] at h00
  have ha0 : P (Sum.inl 0) (Sum.inl 0) = 0 := by
    have ha2 := mul_self_nonneg (P (Sum.inl 0) (Sum.inl 0))
    have hb2 := mul_self_nonneg (P (Sum.inl 0) (Sum.inr 0))
    exact mul_self_eq_zero.mp (by omega)
  have hb0 : P (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [ha0, zero_mul, zero_add] at h00
    exact mul_self_eq_zero.mp h00
  let σ : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  let Q : Matrix (Fin 2) (Fin 2) ℤ := P.submatrix σ σ
  have hQdet : Q.det = 0 := by
    rw [Matrix.det_fin_two]
    change P (Sum.inl 0) (Sum.inl 0) * _ - P (Sum.inl 0) (Sum.inr 0) * _ = 0
    rw [ha0, hb0]; ring
  rw [← Matrix.det_submatrix_equiv_self σ P, hQdet] at hP
  exact not_isUnit_zero hP

/-- Negative `Fin 2` witness: there exists a `2 × 2` integer matrix that is not metabolic. -/
theorem exists_not_isMetabolicSeifertMatrix_fin_two :
    ∃ V : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsMetabolicSeifertMatrix V :=
  ⟨1, not_isMetabolicSeifertMatrix_one_fin_two_int⟩

/-! ### Algebraic sliceness and algebraic concordance of integral square matrices -/

namespace IntegralSquareMatrix

/-- An integral square matrix `X = (n, V)` is *algebraically slice* if it is S-equivalent to a
metabolic integral square matrix `Y = (m, W)`. -/
def IsAlgebraicallySlice (X : IntegralSquareMatrix) : Prop :=
  ∃ Y : IntegralSquareMatrix, SEquivalent X Y ∧ IsMetabolicSeifertMatrix Y.2

/-- Defining formula for `IsAlgebraicallySlice`. -/
theorem isAlgebraicallySlice_def (X : IntegralSquareMatrix) :
    IsAlgebraicallySlice X =
      ∃ Y : IntegralSquareMatrix, SEquivalent X Y ∧ IsMetabolicSeifertMatrix Y.2 := rfl

/-- Definitional equivalence for `IsAlgebraicallySlice`. -/
@[grind =] theorem isAlgebraicallySlice_iff (X : IntegralSquareMatrix) :
    IsAlgebraicallySlice X ↔
      ∃ Y : IntegralSquareMatrix, SEquivalent X Y ∧ IsMetabolicSeifertMatrix Y.2 := Iff.rfl

/-- Every metabolic integral square matrix is algebraically slice. -/
theorem _root_.TauCeti.KnotTheory.IsMetabolicSeifertMatrix.isAlgebraicallySlice {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℤ} (h : IsMetabolicSeifertMatrix V) :
    IsAlgebraicallySlice ⟨n, V⟩ :=
  ⟨⟨n, V⟩, SEquivalent.refl _, h⟩

/-- Entrywise negation of an integral square matrix. -/
def neg (X : IntegralSquareMatrix) : IntegralSquareMatrix := ⟨X.1, -X.2⟩

/-- Defining formula for `IntegralSquareMatrix.neg`. -/
theorem neg_def (X : IntegralSquareMatrix) : neg X = ⟨X.1, -X.2⟩ := rfl

/-- First-component formula for `IntegralSquareMatrix.neg`. -/
@[simp, grind =] theorem neg_fst (X : IntegralSquareMatrix) : (neg X).1 = X.1 := rfl

/-- Second-component formula for `IntegralSquareMatrix.neg`. -/
theorem neg_snd (X : IntegralSquareMatrix) : (neg X).2 = -X.2 := rfl

/-- Evaluation of `IntegralSquareMatrix.neg` on a pair `⟨n, V⟩`. -/
@[simp, grind =] theorem neg_mk (n : ℕ) (V : Matrix (Fin n) (Fin n) ℤ) : neg ⟨n, V⟩ = ⟨n, -V⟩ := rfl

/-- Entrywise negation of an integral square matrix is an involution. -/
@[simp, grind =]
theorem neg_neg (X : IntegralSquareMatrix) : neg (neg X) = X := by rcases X with ⟨n, V⟩; simp

/-- Mapping `(neg X).2` by `Int.castRingHom S` negates the mapped matrix. -/
theorem map_neg_castRingHom {S : Type*} [NonAssocRing S] (X : IntegralSquareMatrix) :
    (neg X).2.map (Int.castRingHom S) = -X.2.map (Int.castRingHom S) :=
  Matrix.map_neg _ (map_neg (Int.castRingHom S)) X.2

/-- Mapping `(neg X).2` by `((↑) : ℤ → S)` negates the mapped matrix. -/
@[simp] theorem map_neg_intCast {S : Type*} [AddGroupWithOne S] (X : IntegralSquareMatrix) :
    (neg X).2.map ((↑) : ℤ → S) = -X.2.map ((↑) : ℤ → S) :=
  Matrix.map_neg _ Int.cast_neg X.2

/-- Transposition of an integral square matrix. -/
def transpose (X : IntegralSquareMatrix) : IntegralSquareMatrix := ⟨X.1, X.2ᵀ⟩

/-- Defining formula for `IntegralSquareMatrix.transpose`. -/
theorem transpose_def (X : IntegralSquareMatrix) : transpose X = ⟨X.1, X.2ᵀ⟩ := rfl

/-- First-component formula for `IntegralSquareMatrix.transpose`. -/
@[simp, grind =] theorem transpose_fst (X : IntegralSquareMatrix) : (transpose X).1 = X.1 := rfl

/-- Second-component formula for `IntegralSquareMatrix.transpose`. -/
theorem transpose_snd (X : IntegralSquareMatrix) : (transpose X).2 = X.2ᵀ := rfl

/-- Evaluation of `IntegralSquareMatrix.transpose` on a pair `⟨n, V⟩`. -/
@[simp, grind =]
theorem transpose_mk (n : ℕ) (V : Matrix (Fin n) (Fin n) ℤ) : transpose ⟨n, V⟩ = ⟨n, Vᵀ⟩ := rfl

/-- Transposition of an integral square matrix is an involution. -/
@[simp, grind =]
theorem transpose_transpose (X : IntegralSquareMatrix) : transpose (transpose X) = X := by
  rcases X with ⟨n, V⟩; simp

/-- Orthogonal block sum `X ⊕ Y` of two integral square matrices, reindexed onto
`Fin (X.1 + Y.1)` via `finSumFinEquiv`. -/
def orthogonalSum (X Y : IntegralSquareMatrix) : IntegralSquareMatrix :=
  ⟨X.1 + Y.1, (Matrix.fromBlocks X.2 0 0 Y.2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm⟩

/-- Defining formula for `IntegralSquareMatrix.orthogonalSum`. -/
theorem orthogonalSum_def (X Y : IntegralSquareMatrix) :
    orthogonalSum X Y = ⟨X.1 + Y.1,
      (Matrix.fromBlocks X.2 0 0 Y.2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm⟩ := rfl

/-- First-component formula for `IntegralSquareMatrix.orthogonalSum`. -/
@[simp, grind =]
theorem orthogonalSum_fst (X Y : IntegralSquareMatrix) : (orthogonalSum X Y).1 = X.1 + Y.1 := rfl

/-- Second-component formula for `IntegralSquareMatrix.orthogonalSum`. -/
theorem orthogonalSum_snd (X Y : IntegralSquareMatrix) :
    (orthogonalSum X Y).2 =
      (Matrix.fromBlocks X.2 0 0 Y.2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Evaluation of `IntegralSquareMatrix.orthogonalSum` on pairs `⟨m, V⟩` and `⟨n, W⟩`. -/
@[simp, grind =]
theorem orthogonalSum_mk {m n : ℕ} (V : Matrix (Fin m) (Fin m) ℤ) (W : Matrix (Fin n) (Fin n) ℤ) :
    orthogonalSum (⟨m, V⟩ : IntegralSquareMatrix) (⟨n, W⟩ : IntegralSquareMatrix) =
      ⟨m + n, (Matrix.fromBlocks V 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm⟩ := rfl

/-- Mapping `(orthogonalSum X Y).2` by `Int.castRingHom S` distributes over the block sum. -/
theorem map_orthogonalSum_castRingHom {S : Type*} [NonAssocRing S] (X Y : IntegralSquareMatrix) :
    (orthogonalSum X Y).2.map (Int.castRingHom S) =
      (Matrix.fromBlocks (X.2.map (Int.castRingHom S)) 0 0
        (Y.2.map (Int.castRingHom S))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rcases X with ⟨m, V⟩; rcases Y with ⟨n, W⟩
  simp only [orthogonalSum_mk, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero (Int.castRingHom S))]

/-- Mapping `(orthogonalSum X Y).2` by `((↑) : ℤ → S)` distributes over the block sum. -/
@[simp] theorem map_orthogonalSum_intCast {S : Type*} [AddGroupWithOne S]
    (X Y : IntegralSquareMatrix) :
    (orthogonalSum X Y).2.map ((↑) : ℤ → S) =
      (Matrix.fromBlocks (X.2.map ((↑) : ℤ → S)) 0 0 (Y.2.map ((↑) : ℤ → S))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rcases X with ⟨m, V⟩; rcases Y with ⟨n, W⟩
  simp only [orthogonalSum_mk, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ Int.cast_zero]

/-- Two integral square matrices `X` and `Y` are *algebraically concordant* if their orthogonal
difference `X ⊕ (-Y)` is algebraically slice. -/
def AlgebraicallyConcordant (X Y : IntegralSquareMatrix) : Prop :=
  IsAlgebraicallySlice (orthogonalSum X (neg Y))

/-- Defining formula for `AlgebraicallyConcordant`. -/
theorem algebraicallyConcordant_def (X Y : IntegralSquareMatrix) :
    AlgebraicallyConcordant X Y = IsAlgebraicallySlice (orthogonalSum X (neg Y)) := rfl

/-- Definitional equivalence for `AlgebraicallyConcordant`. -/
@[simp, grind =] theorem algebraicallyConcordant_iff (X Y : IntegralSquareMatrix) :
    AlgebraicallyConcordant X Y ↔ IsAlgebraicallySlice (orthogonalSum X (neg Y)) := Iff.rfl

/-- Simultaneous reindexing along a bijection `e : Fin n ≃ Fin m` yields an S-equivalent integral
square matrix via permutation congruence. -/
theorem sEquivalent_of_equiv {m n : ℕ} (e : Fin n ≃ Fin m) (A : Matrix (Fin m) (Fin m) ℤ) :
    SEquivalent ⟨m, A⟩ ⟨n, A.submatrix e e⟩ := by
  have hmn : n = m := by simpa using Fintype.card_congr e
  subst hmn
  let P : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix e id
  have hP : IsUnit P.det := by
    have hp := Matrix.det_permute e (1 : Matrix (Fin n) (Fin n) ℤ)
    rw [Matrix.det_one, mul_one] at hp
    exact hp ▸ Units.isUnit (Equiv.Perm.sign e)
  have hPA : P * A * Pᵀ = A.submatrix e e := by
    ext i j; simp [P, Matrix.mul_apply, Matrix.one_apply]
  exact hPA ▸ sEquivalent_congr A P hP

/-- Transposition preserves elementary S-equivalence moves up to S-equivalence. -/
theorem IsMove.sEquivalent_transpose {X Y : IntegralSquareMatrix} (h : IsMove X Y) :
    SEquivalent (transpose X) (transpose Y) := by
  cases h with
  | congr V P hP =>
      simp only [transpose_mk]
      have hT : (P * V * Pᵀ)ᵀ = P * Vᵀ * Pᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      exact hT ▸ sEquivalent_congr Vᵀ P hP
  | enlargeColumn V ξ =>
      simp only [transpose_mk]
      have hT : (enlargeColumnFin V ξ)ᵀ = enlargeRowFin Vᵀ ξ := by
        rw [enlargeColumnFin_def, enlargeRowFin_def, enlargeRow_def, Matrix.transpose_transpose]
        rfl
      exact hT ▸ sEquivalent_enlargeRow Vᵀ ξ
  | enlargeRow V η =>
      simp only [transpose_mk]
      have hT : (enlargeRowFin V η)ᵀ = enlargeColumnFin Vᵀ η := by
        rw [enlargeRowFin_def, enlargeColumnFin_def, enlargeRow_def,
          ← Matrix.transpose_submatrix, Matrix.transpose_transpose]
      exact hT ▸ sEquivalent_enlargeColumn Vᵀ η

/-- S-equivalence is preserved by transposition. -/
theorem SEquivalent.transpose {X Y : IntegralSquareMatrix} (h : SEquivalent X Y) :
    SEquivalent (IntegralSquareMatrix.transpose X) (IntegralSquareMatrix.transpose Y) :=
  SEquivalent.induction (fun hmove ↦ hmove.sEquivalent_transpose)
    (fun _ ↦ SEquivalent.refl _) (fun _ hAB ↦ hAB.symm) (fun _ _ hAB hBC ↦ hAB.trans hBC) h

private lemma sEquivalent_neg_enlargeColumn {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (ξ : Fin n → ℤ) : SEquivalent ⟨n, -V⟩ ⟨n + 2, -enlargeColumnFin V ξ⟩ := by
  let D₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![-1, 1]
  let D₀ : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ := Matrix.fromBlocks 1 0 0 D₂
  let D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
    D₀.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hD : IsUnit D.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      one_mul, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hcong0 : D₀ * TauCeti.KnotTheory.enlargeColumn (-V) ξ * D₀ᵀ =
      -TauCeti.KnotTheory.enlargeColumn V ξ := by
    ext (i | i) (j | j)
    · simp [D₀, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · fin_cases j <;>
        simp [D₀, D₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
          Matrix.diagonal_apply]
    · fin_cases i <;> simp [D₀, D₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply]
    · fin_cases i <;> fin_cases j <;>
        simp [D₀, D₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply]
  have hcong : D * enlargeColumnFin (-V) ξ * Dᵀ = -enlargeColumnFin V ξ := by
    rw [enlargeColumnFin_def, enlargeColumnFin_def]
    have hDT : Dᵀ = D₀ᵀ.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
    rw [hDT, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hcong0]; rfl
  exact (sEquivalent_enlargeColumn (-V) ξ).trans
    (hcong ▸ sEquivalent_congr (enlargeColumnFin (-V) ξ) D hD)

/-- Negation preserves elementary S-equivalence moves up to S-equivalence. -/
theorem IsMove.sEquivalent_neg {X Y : IntegralSquareMatrix} (h : IsMove X Y) :
    SEquivalent (neg X) (neg Y) := by
  cases h with
  | congr V P hP =>
      simp only [neg_mk]
      have hN : -(P * V * Pᵀ) = P * (-V) * Pᵀ := by simp
      exact hN ▸ sEquivalent_congr (-V) P hP
  | enlargeColumn V ξ => exact sEquivalent_neg_enlargeColumn V ξ
  | enlargeRow V η =>
      simp only [neg_mk]
      have htr := (sEquivalent_neg_enlargeColumn Vᵀ η).transpose
      simp only [transpose_mk, Matrix.transpose_neg, Matrix.transpose_transpose] at htr
      have heq : (enlargeColumnFin Vᵀ η)ᵀ = enlargeRowFin V η := by
        rw [enlargeColumnFin_def, enlargeRowFin_def, enlargeRow_def, ← Matrix.transpose_submatrix]
      rwa [heq] at htr

/-- S-equivalence is preserved by negation. -/
theorem SEquivalent.neg {X Y : IntegralSquareMatrix} (h : SEquivalent X Y) :
    SEquivalent (IntegralSquareMatrix.neg X) (IntegralSquareMatrix.neg Y) :=
  SEquivalent.induction (fun hmove ↦ hmove.sEquivalent_neg)
    (fun _ ↦ SEquivalent.refl _) (fun _ hAB ↦ hAB.symm) (fun _ _ hAB hBC ↦ hAB.trans hBC) h

/-- Orthogonal block sum of integral square matrices is commutative up to S-equivalence. -/
theorem sEquivalent_orthogonalSum_comm (X Y : IntegralSquareMatrix) :
    SEquivalent (orthogonalSum X Y) (orthogonalSum Y X) := by
  rcases X with ⟨m, V⟩; rcases Y with ⟨n, W⟩
  simp only [orthogonalSum_mk]
  let σ : Fin (n + m) ≃ Fin (m + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)
  have hsub :
      ((Matrix.fromBlocks V 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).submatrix
        σ σ = (Matrix.fromBlocks W 0 0 V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext k l
    obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective k <;>
      obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective l <;> simp [σ]
  exact hsub ▸ sEquivalent_of_equiv σ
    ((Matrix.fromBlocks V 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)

private lemma sEquivalent_orthogonalSum_enlargeColumn {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    SEquivalent
      (orthogonalSum (⟨m, U⟩ : IntegralSquareMatrix) (⟨n, V⟩ : IntegralSquareMatrix))
      (orthogonalSum (⟨m, U⟩ : IntegralSquareMatrix)
        (⟨n + 2, enlargeColumnFin V ξ⟩ : IntegralSquareMatrix)) := by
  simp only [orthogonalSum_mk]
  let M₀ : Matrix (Fin (m + n)) (Fin (m + n)) ℤ :=
    (Matrix.fromBlocks U 0 0 V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let ξ' : Fin (m + n) → ℤ := Sum.elim 0 ξ ∘ finSumFinEquiv.symm
  let α : Fin (m + (n + 2)) ≃ Fin (m + n + 2) :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv.symm).trans
        ((Equiv.sumAssoc (Fin m) (Fin n) (Fin 2)).symm.trans
          ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 2))).trans finSumFinEquiv)))
  have heq : (enlargeColumnFin M₀ ξ').submatrix α α =
      (Matrix.fromBlocks U 0 0 (enlargeColumnFin V ξ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext k l
    obtain ⟨k₂ | k₂, rfl⟩ := finSumFinEquiv.surjective k <;>
      obtain ⟨l₂ | l₂, rfl⟩ := finSumFinEquiv.surjective l
    · simp [M₀, α, enlargeColumnFin_def]
    · obtain ⟨l₄ | l₄, rfl⟩ := finSumFinEquiv.surjective l₂
      · simp [M₀, α, enlargeColumnFin_def]
      · fin_cases l₄ <;> simp [M₀, α, ξ', enlargeColumnFin_def]
    · obtain ⟨k₄ | k₄, rfl⟩ := finSumFinEquiv.surjective k₂
      · simp [M₀, α, enlargeColumnFin_def]
      · fin_cases k₄ <;> simp [M₀, α, enlargeColumnFin_def]
    · obtain ⟨k₄ | k₄, rfl⟩ := finSumFinEquiv.surjective k₂ <;>
        obtain ⟨l₄ | l₄, rfl⟩ := finSumFinEquiv.surjective l₂
      · simp [M₀, α, enlargeColumnFin_def]
      · fin_cases l₄ <;> simp [M₀, α, ξ', enlargeColumnFin_def]
      · fin_cases k₄ <;> simp [M₀, α, enlargeColumnFin_def]
      · fin_cases k₄ <;> fin_cases l₄ <;> simp [M₀, α, enlargeColumnFin_def]
  exact (sEquivalent_enlargeColumn M₀ ξ').trans
    (heq ▸ sEquivalent_of_equiv α (enlargeColumnFin M₀ ξ'))

/-- Orthogonal sum on the left preserves elementary S-equivalence moves on the right. -/
theorem IsMove.sEquivalent_orthogonalSum_right (Z : IntegralSquareMatrix)
    {X Y : IntegralSquareMatrix} (h : IsMove X Y) :
    SEquivalent (orthogonalSum Z X) (orthogonalSum Z Y) := by
  rcases Z with ⟨m, U⟩
  cases h with
  | @congr n V P hP =>
      simp only [orthogonalSum_mk]
      let M₀ : Matrix (Fin (m + n)) (Fin (m + n)) ℤ :=
        (Matrix.fromBlocks U 0 0 V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      let Q₀ : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℤ := Matrix.fromBlocks 1 0 0 P
      let Q : Matrix (Fin (m + n)) (Fin (m + n)) ℤ :=
        Q₀.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      have hQ : IsUnit Q.det := by simpa [Q, Q₀] using hP
      have hcong : Q * M₀ * Qᵀ =
          (Matrix.fromBlocks U 0 0 (P * V * Pᵀ)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by
        have hQT : Qᵀ = Q₀ᵀ.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
        rw [hQT, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
        simp [Q₀, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      exact hcong ▸ sEquivalent_congr M₀ Q hQ
  | enlargeColumn V ξ => exact sEquivalent_orthogonalSum_enlargeColumn U V ξ
  | @enlargeRow n V η =>
      have htr := (sEquivalent_orthogonalSum_enlargeColumn Uᵀ Vᵀ η).transpose
      have h1 : transpose (orthogonalSum ⟨m, Uᵀ⟩ ⟨n, Vᵀ⟩) = orthogonalSum ⟨m, U⟩ ⟨n, V⟩ := by
        simp [Matrix.fromBlocks_transpose]
      have h2 : transpose (orthogonalSum ⟨m, Uᵀ⟩ ⟨n + 2, enlargeColumnFin Vᵀ η⟩) =
          orthogonalSum ⟨m, U⟩ ⟨n + 2, enlargeRowFin V η⟩ := by
        have hrow : (enlargeColumnFin Vᵀ η)ᵀ = enlargeRowFin V η := by
          rw [enlargeColumnFin_def, enlargeRowFin_def, enlargeRow_def, ← Matrix.transpose_submatrix]
        simp [Matrix.fromBlocks_transpose, hrow]
      rwa [h1, h2] at htr

/-- Orthogonal sum on the left preserves S-equivalence on the right. -/
theorem SEquivalent.orthogonalSum_right (Z : IntegralSquareMatrix) {X Y : IntegralSquareMatrix}
    (h : SEquivalent X Y) : SEquivalent (orthogonalSum Z X) (orthogonalSum Z Y) :=
  SEquivalent.induction (fun hmove ↦ hmove.sEquivalent_orthogonalSum_right Z)
    (fun _ ↦ SEquivalent.refl _) (fun _ hAB ↦ hAB.symm) (fun _ _ hAB hBC ↦ hAB.trans hBC) h

/-- Orthogonal sum on the right preserves S-equivalence on the left. -/
theorem SEquivalent.orthogonalSum_left {X Y : IntegralSquareMatrix} (h : SEquivalent X Y)
    (Z : IntegralSquareMatrix) : SEquivalent (orthogonalSum X Z) (orthogonalSum Y Z) :=
  (sEquivalent_orthogonalSum_comm X Z).trans
    ((h.orthogonalSum_right Z).trans (sEquivalent_orthogonalSum_comm Z Y))

/-- Orthogonal block sum respects S-equivalence in both arguments. -/
theorem SEquivalent.orthogonalSum {X₁ X₂ Y₁ Y₂ : IntegralSquareMatrix} (hX : SEquivalent X₁ X₂)
    (hY : SEquivalent Y₁ Y₂) : SEquivalent (orthogonalSum X₁ Y₁) (orthogonalSum X₂ Y₂) :=
  (hX.orthogonalSum_left Y₁).trans (hY.orthogonalSum_right X₂)

/-- Algebraic sliceness is invariant under S-equivalence. -/
theorem IsAlgebraicallySlice.of_sEquivalent {X Y : IntegralSquareMatrix} (hXY : SEquivalent X Y)
    (hY : IsAlgebraicallySlice Y) : IsAlgebraicallySlice X :=
  let ⟨Z, hYZ, hZ⟩ := hY; ⟨Z, hXY.trans hYZ, hZ⟩

/-- S-equivalent integral square matrices are simultaneously algebraically slice or not. -/
theorem SEquivalent.isAlgebraicallySlice_iff {X Y : IntegralSquareMatrix} (h : SEquivalent X Y) :
    IsAlgebraicallySlice X ↔ IsAlgebraicallySlice Y :=
  ⟨fun hX ↦ hX.of_sEquivalent h.symm, fun hY ↦ hY.of_sEquivalent h⟩

/-- Transposition preserves algebraic sliceness. -/
theorem IsAlgebraicallySlice.transpose {X : IntegralSquareMatrix} :
    IsAlgebraicallySlice X → IsAlgebraicallySlice (IntegralSquareMatrix.transpose X) :=
  fun ⟨Y, hXY, hY⟩ ↦ ⟨IntegralSquareMatrix.transpose Y, hXY.transpose, hY.transpose⟩

/-- Transposition preserves and reflects algebraic sliceness of an integral square matrix. -/
@[simp, grind =] theorem isAlgebraicallySlice_transpose_iff (X : IntegralSquareMatrix) :
    IsAlgebraicallySlice (transpose X) ↔ IsAlgebraicallySlice X :=
  ⟨fun h ↦ by simpa using h.transpose, IsAlgebraicallySlice.transpose⟩

/-- Negation preserves algebraic sliceness. -/
theorem IsAlgebraicallySlice.neg {X : IntegralSquareMatrix} :
    IsAlgebraicallySlice X → IsAlgebraicallySlice (IntegralSquareMatrix.neg X) :=
  fun ⟨Y, hXY, hY⟩ ↦ ⟨IntegralSquareMatrix.neg Y, hXY.neg, hY.neg⟩

/-- Negation preserves and reflects algebraic sliceness of an integral square matrix. -/
@[simp, grind =] theorem isAlgebraicallySlice_neg_iff (X : IntegralSquareMatrix) :
    IsAlgebraicallySlice (neg X) ↔ IsAlgebraicallySlice X :=
  ⟨fun h ↦ by simpa using h.neg, IsAlgebraicallySlice.neg⟩

/-- Orthogonal block sum preserves algebraic sliceness. -/
theorem IsAlgebraicallySlice.orthogonalSum {X Y : IntegralSquareMatrix} :
    IsAlgebraicallySlice X → IsAlgebraicallySlice Y →
      IsAlgebraicallySlice (IntegralSquareMatrix.orthogonalSum X Y) :=
  fun ⟨X', hXX', hX'⟩ ⟨Y', hYY', hY'⟩ ↦ ⟨IntegralSquareMatrix.orthogonalSum X' Y',
    hXX'.orthogonalSum hYY', (hX'.fromBlocks_zero hY').submatrix_equiv finSumFinEquiv.symm⟩

/-- Every algebraically slice integral square matrix has even size. -/
theorem IsAlgebraicallySlice.even_fst {X : IntegralSquareMatrix} (h : IsAlgebraicallySlice X) :
    Even X.1 := by
  obtain ⟨Y, hXY, hY⟩ := h
  obtain ⟨g, hg⟩ := hY.exists_card_eq_two_mul
  simp only [Fintype.card_fin] at hg
  have hmod : X.1 % 2 = Y.1 % 2 := hXY.size_mod_two_eq
  rw [Nat.even_iff, hmod, hg]
  omega

/-- Positive witness: `(2, 0)` is an algebraically slice `2 × 2` integral square matrix. -/
theorem isAlgebraicallySlice_zero_fin_two :
    IsAlgebraicallySlice ⟨2, (0 : Matrix (Fin 2) (Fin 2) ℤ)⟩ :=
  (isMetabolicSeifertMatrix_zero_of_even (by decide)).isAlgebraicallySlice

/-- Negative witness: `(1, 1)` is not algebraically slice because its size is odd. -/
theorem not_isAlgebraicallySlice_one_fin_one :
    ¬ IsAlgebraicallySlice (⟨1, (1 : Matrix (Fin 1) (Fin 1) ℤ)⟩ : IntegralSquareMatrix) :=
  fun h ↦ by obtain ⟨k, hk⟩ := h.even_fst; change 1 = k + k at hk; omega

/-- Algebraic concordance is reflexive: `X ⊕ (-X)` is metabolic for every `X`. -/
@[refl]
theorem AlgebraicallyConcordant.refl (X : IntegralSquareMatrix) : AlgebraicallyConcordant X X :=
  ⟨orthogonalSum X (neg X), SEquivalent.refl _,
    (isMetabolicSeifertMatrix_fromBlocks_neg_self X.2).submatrix_equiv finSumFinEquiv.symm⟩

/-- Algebraic concordance is symmetric. -/
@[symm] theorem AlgebraicallyConcordant.symm {X Y : IntegralSquareMatrix}
    (h : AlgebraicallyConcordant X Y) : AlgebraicallyConcordant Y X := by
  have hneg_sum : neg (orthogonalSum X (neg Y)) = orthogonalSum (neg X) Y := by
    rcases X with ⟨m, V⟩; rcases Y with ⟨n, W⟩
    simp only [neg_mk, orthogonalSum_mk, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [← Pi.neg_apply, ← Pi.neg_apply, ← Matrix.submatrix_neg, Matrix.fromBlocks_neg]
    simp only [neg_zero, _root_.neg_neg]
  exact (hneg_sum ▸ h.neg).of_sEquivalent (sEquivalent_orthogonalSum_comm Y (neg X))

/-- Algebraic concordance respects S-equivalence in both arguments. -/
theorem AlgebraicallyConcordant.of_sEquivalent {X₁ X₂ Y₁ Y₂ : IntegralSquareMatrix}
    (hX : SEquivalent X₁ X₂) (hY : SEquivalent Y₁ Y₂) (h : AlgebraicallyConcordant X₂ Y₂) :
    AlgebraicallyConcordant X₁ Y₁ :=
  IsAlgebraicallySlice.of_sEquivalent (hX.orthogonalSum hY.neg) h

/-- S-equivalence congruence for algebraic concordance. -/
theorem SEquivalent.algebraicallyConcordant_iff {X₁ X₂ Y₁ Y₂ : IntegralSquareMatrix}
    (hX : SEquivalent X₁ X₂) (hY : SEquivalent Y₁ Y₂) :
    AlgebraicallyConcordant X₁ Y₁ ↔ AlgebraicallyConcordant X₂ Y₂ :=
  ⟨fun h ↦ h.of_sEquivalent hX.symm hY.symm, fun h ↦ h.of_sEquivalent hX hY⟩

/-- Algebraic concordance is compatible with orthogonal sums. -/
theorem AlgebraicallyConcordant.orthogonalSum {X₁ X₂ Y₁ Y₂ : IntegralSquareMatrix}
    (h₁ : AlgebraicallyConcordant X₁ Y₁) (h₂ : AlgebraicallyConcordant X₂ Y₂) :
    AlgebraicallyConcordant (IntegralSquareMatrix.orthogonalSum X₁ X₂)
      (IntegralSquareMatrix.orthogonalSum Y₁ Y₂) := by
  rcases X₁ with ⟨m₁, V₁⟩; rcases X₂ with ⟨m₂, V₂⟩
  rcases Y₁ with ⟨n₁, W₁⟩; rcases Y₂ with ⟨n₂, W₂⟩
  let e : Fin ((m₁ + m₂) + (n₁ + n₂)) ≃ Fin ((m₁ + n₁) + (m₂ + n₂)) :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
        ((Equiv.sumSumSumComm (Fin m₁) (Fin m₂) (Fin n₁) (Fin n₂)).trans
          ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))
  let A₁ := IntegralSquareMatrix.orthogonalSum ⟨m₁, V₁⟩ ⟨n₁, -W₁⟩
  let A₂ := IntegralSquareMatrix.orthogonalSum ⟨m₂, V₂⟩ ⟨n₂, -W₂⟩
  let B₁ := IntegralSquareMatrix.orthogonalSum ⟨m₁, V₁⟩ ⟨m₂, V₂⟩
  let B₂ := IntegralSquareMatrix.orthogonalSum ⟨n₁, W₁⟩ ⟨n₂, W₂⟩
  have hshuffle :
      (IntegralSquareMatrix.orthogonalSum A₁ A₂).2.submatrix e e =
        (IntegralSquareMatrix.orthogonalSum B₁ (neg B₂)).2 := by
    ext k l
    obtain ⟨k₂ | k₂, rfl⟩ := finSumFinEquiv.surjective k <;>
      obtain ⟨l₂ | l₂, rfl⟩ := finSumFinEquiv.surjective l <;>
    · obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective k₂ <;>
        obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective l₂ <;> simp [A₁, A₂, B₁, B₂, e]
  have hsum : IsAlgebraicallySlice (IntegralSquareMatrix.orthogonalSum A₁ A₂) :=
    IsAlgebraicallySlice.orthogonalSum h₁ h₂
  exact hsum.of_sEquivalent
    (hshuffle ▸ sEquivalent_of_equiv e (IntegralSquareMatrix.orthogonalSum A₁ A₂).2).symm

/-- Any two algebraically slice integral square matrices are algebraically concordant. -/
theorem IsAlgebraicallySlice.algebraicallyConcordant {X Y : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) (hY : IsAlgebraicallySlice Y) :
    AlgebraicallyConcordant X Y :=
  hX.orthogonalSum hY.neg

end IntegralSquareMatrix

end TauCeti.KnotTheory
