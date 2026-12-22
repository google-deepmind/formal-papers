module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeClasses
public import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom
public import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity

import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Matrix Isomorphisms and Type $\mathrm{I}_n$ Center-Valued Trace & Determinant

Foundations (under standard Lean axioms) for concrete matrix von Neumann algebra $*$-isomorphisms,
matrix-unit decompositions, Type $\mathrm{I}_n$ reduction to $M_n(Z(M))$, center-valued
determinants on Type $\mathrm{I}_n$ von Neumann algebras, and existence of normal faithful
center-valued traces on Type $\mathrm{I}_n$ algebras.

## Main declarations

* Concrete matrix and matrix-unit isomorphisms:
  `VonNeumannAlgebra.cstarMatrixEquivMatrixVNA`,
  `VonNeumannAlgebra.matrixUnitsEquivCStarMatrix`,
  `VonNeumannAlgebra.matrixUnitsEquivCStarMatrix_apply_diag_of_commute`,
  `VonNeumannAlgebra.exists_matrixUnitSystem_of_orthog_equiv`,
  `VonNeumannAlgebra.centerEquivAbelianCorner`.
* Type $\mathrm{I}_n$ structure, center-valued determinant, and normal trace:
  `VonNeumannAlgebra.typeInEquivCStarMatrixCenter`,
  `VonNeumannAlgebra.IsTypeIn.exists_starAlgEquiv_cstarMatrix_center`,
  `VonNeumannAlgebra.centerValuedDet`,
  `VonNeumannAlgebra.centerValuedDet_conj_unitary`,
  `VonNeumannAlgebra.continuous_centerValuedDet`,
  `VonNeumannAlgebra.IsTypeIn.exists_isCenterValuedTrace`,
  `VonNeumannAlgebra.IsTypeIn.isFinite`,
  `VonNeumannAlgebra.IsProperlyInfinite.hasNoTypeIFiniteSummand`.

## References

* B V Rajarama Bhat, Soumyashant Nayak, P Shankar, *On products of symmetries in von Neumann
  algebras*, arXiv:2204.00009 (2022) (source licensed under CC BY 4.0).
-/

open scoped ComplexOrder ENNReal InnerProductSpace Matrix
open TauCeti

namespace VonNeumannAlgebra

public section

/-! ### Section 1: Matrix Von Neumann Algebras, Matrix Units, and Type $\mathrm{I}_n$ Structure -/

section MatrixUnits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical $*$-isomorphism between $n \times n$ $C^*$-matrices over `M` and the concrete
matrix von Neumann algebra `matrixVNA M n` acting on $H^n$. -/
@[expose] noncomputable def cstarMatrixEquivMatrixVNA (M : VonNeumannAlgebra H) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) M ≃⋆ₐ[ℂ] matrixVNA M n where
  toFun A :=
    ⟨ContinuousLinearMap.ofPiLpEntries fun i j ↦ (A i j : H →L[ℂ] H),
      mem_matrixVNA_iff.mpr fun i j ↦ by
        rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]; exact (A i j).property⟩
  invFun T := CStarMatrix.ofMatrix fun i j ↦ ⟨T.val.piLpEntry i j, mem_matrixVNA_iff.mp T.property
      i j⟩
  left_inv A := by
    refine CStarMatrix.ext fun i j ↦ Subtype.ext ?_
    change (ContinuousLinearMap.ofPiLpEntries fun a b ↦ (A a b : H →L[ℂ] H)).piLpEntry i j =
      (A i j : H →L[ℂ] H)
    exact ContinuousLinearMap.piLpEntry_ofPiLpEntries (fun a b ↦ (A a b : H →L[ℂ] H)) i j
  right_inv T := Subtype.ext (ContinuousLinearMap.ofPiLpEntries_piLpEntry T.val)
  map_mul' A B := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    change (ContinuousLinearMap.ofPiLpEntries fun a b ↦ ((A * B) a b : H →L[ℂ] H)).piLpEntry i j =
      ((ContinuousLinearMap.ofPiLpEntries fun a b ↦ (A a b : H →L[ℂ] H)) *
        (ContinuousLinearMap.ofPiLpEntries fun a b ↦ (B a b : H →L[ℂ] H))).piLpEntry i j
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_mul]
    simp_rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
    rw [CStarMatrix.mul_apply]
    exact map_sum M.toStarSubalgebra.subtype (fun k ↦ A i k * B k j) Finset.univ
  map_add' A B := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    change (ContinuousLinearMap.ofPiLpEntries fun a b ↦ ((A + B) a b : H →L[ℂ] H)).piLpEntry i j =
      ((ContinuousLinearMap.ofPiLpEntries fun a b ↦ (A a b : H →L[ℂ] H)) +
        (ContinuousLinearMap.ofPiLpEntries fun a b ↦ (B a b : H →L[ℂ] H))).piLpEntry i j
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_add,
      ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_ofPiLpEntries]
    rfl
  map_smul' c A := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    change (ContinuousLinearMap.ofPiLpEntries fun a b ↦ ((c • A) a b : H →L[ℂ] H)).piLpEntry i j =
      (c • ContinuousLinearMap.ofPiLpEntries fun a b ↦ (A a b : H →L[ℂ] H)).piLpEntry i j
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_smul,
      ContinuousLinearMap.piLpEntry_ofPiLpEntries]
    rfl
  map_star' A := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    change (ContinuousLinearMap.ofPiLpEntries fun a b ↦ ((star A) a b : H →L[ℂ] H)).piLpEntry i j =
      (star (ContinuousLinearMap.ofPiLpEntries fun a b ↦ (A a b : H →L[ℂ] H))).piLpEntry i j
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_star,
      ContinuousLinearMap.piLpEntry_ofPiLpEntries]
    rfl

/-- Matrix entries of `cstarMatrixEquivMatrixVNA M n A` match the entries of `A`. -/
@[simp, grind =] theorem piLpEntry_cstarMatrixEquivMatrixVNA_apply (M : VonNeumannAlgebra H)
    (n : ℕ) (A : CStarMatrix (Fin n) (Fin n) M) (i j : Fin n) :
    ((cstarMatrixEquivMatrixVNA M n A : matrixVNA M n) :
        Hn H n →L[ℂ] Hn H n).piLpEntry i j = (A i j : H →L[ℂ] H) :=
  ContinuousLinearMap.piLpEntry_ofPiLpEntries (fun i j ↦ (A i j : H →L[ℂ] H)) i j

/-- Entrywise evaluation of `(cstarMatrixEquivMatrixVNA M n).symm`. -/
@[simp, grind =] theorem cstarMatrixEquivMatrixVNA_symm_apply (M : VonNeumannAlgebra H) (n : ℕ)
    (T : matrixVNA M n) (i j : Fin n) :
    (((cstarMatrixEquivMatrixVNA M n).symm T i j : M) : H →L[ℂ] H) =
      (T : Hn H n →L[ℂ] Hn H n).piLpEntry i j := rfl

private lemma liftCornerOp_compressOp_matrixUnit {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V) (a : M) (i j : Fin n) :
    liftCornerOp (V ⟨0, hn⟩ ⟨0, hn⟩).val
      (compressOp (V ⟨0, hn⟩ ⟨0, hn⟩).val (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).val) =
      (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).val := by
  have he0 : IsStarProjection (V ⟨0, hn⟩ ⟨0, hn⟩).val :=
    isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩)
  have hmul := (isMatrixUnitSystem_iff V).mp hV
  rw [liftCornerOp_compressOp he0]
  have hL : V ⟨0, hn⟩ ⟨0, hn⟩ * V ⟨0, hn⟩ i = V ⟨0, hn⟩ i := by
    simpa using hmul.2.1 ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ i
  have hR : V j ⟨0, hn⟩ * V ⟨0, hn⟩ ⟨0, hn⟩ = V j ⟨0, hn⟩ := by
    simpa using hmul.2.1 j ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩
  calc (V ⟨0, hn⟩ ⟨0, hn⟩).val * (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).val * (V ⟨0, hn⟩ ⟨0, hn⟩).val
      = ((V ⟨0, hn⟩ ⟨0, hn⟩ * V ⟨0, hn⟩ i) * a * (V j ⟨0, hn⟩ * V ⟨0, hn⟩ ⟨0, hn⟩)).val := by
        simp [mul_assoc]
    _ = (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).val := by rw [hL, hR]

private noncomputable def matrixUnitsToFun {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V) (a : M) :
    CStarMatrix (Fin n) (Fin n)
      (cornerVonNeumannAlgebra M (V ⟨0, hn⟩ ⟨0, hn⟩).property
        (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩))) :=
  CStarMatrix.ofMatrix fun i j ↦
    ⟨compressOp (V ⟨0, hn⟩ ⟨0, hn⟩).val (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).val,
      compressOp_mem_cornerVonNeumannAlgebra (V ⟨0, hn⟩ ⟨0, hn⟩).property
        (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩))
        (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).property⟩

private lemma cornerEmbed_matrixUnitsToFun {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V) (a : M) (i j : Fin n) :
    cornerEmbed M (V ⟨0, hn⟩ ⟨0, hn⟩).property
        (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩))
        (matrixUnitsToFun hn hV a i j) =
      V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩ :=
  Subtype.ext (liftCornerOp_compressOp_matrixUnit hn hV a i j)

private lemma matrixUnitsToFun_add {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V) (a b : M) :
    matrixUnitsToFun hn hV (a + b) = matrixUnitsToFun hn hV a + matrixUnitsToFun hn hV b := by
  refine CStarMatrix.ext fun i j ↦ ?_
  apply cornerEmbed_injective M (V ⟨0, hn⟩ ⟨0, hn⟩).property
    (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩))
  apply Subtype.ext
  have h1 := liftCornerOp_compressOp_matrixUnit hn hV (a + b) i j
  have h2 := liftCornerOp_compressOp_matrixUnit hn hV a i j
  have h3 := liftCornerOp_compressOp_matrixUnit hn hV b i j
  let e0 := V ⟨0, hn⟩ ⟨0, hn⟩
  change liftCornerOp e0.val (compressOp e0.val (V ⟨0, hn⟩ i * (a + b) * V j ⟨0, hn⟩).val) =
    liftCornerOp e0.val (compressOp e0.val (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).val +
      compressOp e0.val (V ⟨0, hn⟩ i * b * V j ⟨0, hn⟩).val)
  rw [liftCornerOp_add, h1, h2, h3]
  have heq : V ⟨0, hn⟩ i * (a + b) * V j ⟨0, hn⟩ =
      V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩ + V ⟨0, hn⟩ i * b * V j ⟨0, hn⟩ := by
    rw [mul_add, add_mul]
  exact congrArg Subtype.val heq

private lemma matrixUnitsToFun_smul {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V) (c : ℂ) (a : M) :
    matrixUnitsToFun hn hV (c • a) = c • matrixUnitsToFun hn hV a := by
  refine CStarMatrix.ext fun i j ↦ ?_
  apply cornerEmbed_injective M (V ⟨0, hn⟩ ⟨0, hn⟩).property
    (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩))
  apply Subtype.ext
  have h1 := liftCornerOp_compressOp_matrixUnit hn hV (c • a) i j
  have h2 := liftCornerOp_compressOp_matrixUnit hn hV a i j
  let e0 := V ⟨0, hn⟩ ⟨0, hn⟩
  change liftCornerOp e0.val (compressOp e0.val (V ⟨0, hn⟩ i * (c • a) * V j ⟨0, hn⟩).val) =
    liftCornerOp e0.val (c • compressOp e0.val (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).val)
  rw [liftCornerOp_smul, h1, h2]
  have heq : V ⟨0, hn⟩ i * (c • a) * V j ⟨0, hn⟩ = c • (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩) := by
    rw [mul_smul_comm, smul_mul_assoc]
  exact congrArg Subtype.val heq

private lemma matrixUnitsToFun_star {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V) (a : M) :
    matrixUnitsToFun hn hV (star a) = star (matrixUnitsToFun hn hV a) := by
  have hV_spec := (isMatrixUnitSystem_iff V).mp hV
  refine CStarMatrix.ext fun i j ↦ ?_
  apply cornerEmbed_injective M (V ⟨0, hn⟩ ⟨0, hn⟩).property
    (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩))
  apply Subtype.ext
  have h1 := liftCornerOp_compressOp_matrixUnit hn hV (star a) i j
  have h2 := liftCornerOp_compressOp_matrixUnit hn hV a j i
  let e0 := V ⟨0, hn⟩ ⟨0, hn⟩
  change liftCornerOp e0.val (compressOp e0.val (V ⟨0, hn⟩ i * star a * V j ⟨0, hn⟩).val) =
    liftCornerOp e0.val (star (compressOp e0.val (V ⟨0, hn⟩ j * a * V i ⟨0, hn⟩).val))
  rw [liftCornerOp_star, h1, h2]
  have hstar : star (V ⟨0, hn⟩ j * a * V i ⟨0, hn⟩) =
      V ⟨0, hn⟩ i * star a * V j ⟨0, hn⟩ := by
    rw [star_mul, star_mul, hV_spec.1 i ⟨0, hn⟩, hV_spec.1 ⟨0, hn⟩ j, mul_assoc]
  exact (congrArg Subtype.val hstar).symm

private lemma matrixUnitsToFun_mul {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V) (a b : M) :
    matrixUnitsToFun hn hV (a * b) = matrixUnitsToFun hn hV a * matrixUnitsToFun hn hV b := by
  have hV_spec := (isMatrixUnitSystem_iff V).mp hV
  let i0 : Fin n := ⟨0, hn⟩
  let e0 := V i0 i0
  let he0 := isStarProjection_coe (hV.isStarProjection_diag i0)
  let emb := cornerEmbed M e0.property he0
  refine CStarMatrix.ext fun i j ↦ ?_
  apply cornerEmbed_injective M e0.property he0
  apply Subtype.ext
  have h1 : (emb (matrixUnitsToFun hn hV (a * b) i j)).val =
      (V i0 i * (a * b) * V j i0).val :=
    liftCornerOp_compressOp_matrixUnit hn hV (a * b) i j
  have hterm : ∀ k : Fin n,
      (emb (matrixUnitsToFun hn hV a i k * matrixUnitsToFun hn hV b k j)).val =
        (V i0 i * a * V k k * b * V j i0).val := fun k ↦ by
    change liftCornerOp e0.val ((matrixUnitsToFun hn hV a i k).val *
        (matrixUnitsToFun hn hV b k j).val) = (V i0 i * a * V k k * b * V j i0).val
    rw [liftCornerOp_mul]
    have ha : liftCornerOp e0.val (matrixUnitsToFun hn hV a i k).val = (V i0 i * a * V k i0).val :=
      liftCornerOp_compressOp_matrixUnit hn hV a i k
    have hb : liftCornerOp e0.val (matrixUnitsToFun hn hV b k j).val = (V i0 k * b * V j i0).val :=
      liftCornerOp_compressOp_matrixUnit hn hV b k j
    rw [ha, hb]
    have hk : V k i0 * V i0 k = V k k := by simpa using hV_spec.2.1 k i0 i0 k
    have heq : (V i0 i * a * V k i0) * (V i0 k * b * V j i0) =
        V i0 i * a * V k k * b * V j i0 := by
      calc (V i0 i * a * V k i0) * (V i0 k * b * V j i0)
          = V i0 i * a * (V k i0 * V i0 k) * b * V j i0 := by simp [mul_assoc]
        _ = V i0 i * a * V k k * b * V j i0 := by rw [hk]
    exact congrArg Subtype.val heq
  have hrhs_eq :
      (emb ((matrixUnitsToFun hn hV a * matrixUnitsToFun hn hV b) i j)).val =
        ∑ k : Fin n, (emb (matrixUnitsToFun hn hV a i k * matrixUnitsToFun hn hV b k j)).val := by
    have hmul_entry : (matrixUnitsToFun hn hV a * matrixUnitsToFun hn hV b) i j =
        ∑ k : Fin n, matrixUnitsToFun hn hV a i k * matrixUnitsToFun hn hV b k j :=
      CStarMatrix.mul_apply
    rw [hmul_entry]
    have hemb_add : ∀ x y, emb (x + y) = emb x + emb y := fun x y ↦ emb.map_add' x y
    have hemb_zero : emb 0 = 0 := emb.map_zero'
    have hemb_sum : ∀ s : Finset (Fin n),
        emb (∑ k ∈ s, matrixUnitsToFun hn hV a i k * matrixUnitsToFun hn hV b k j) =
          ∑ k ∈ s, emb (matrixUnitsToFun hn hV a i k * matrixUnitsToFun hn hV b k j) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [hemb_zero]
      | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hemb_add, ih]
    rw [hemb_sum Finset.univ]
    exact map_sum M.toStarSubalgebra.subtype _ Finset.univ
  change (emb (matrixUnitsToFun hn hV (a * b) i j)).val = _
  rw [h1, hrhs_eq]
  simp_rw [hterm]
  have hsum_val : (∑ k : Fin n, V i0 i * a * V k k * b * V j i0 : M).val =
      ∑ k : Fin n, (V i0 i * a * V k k * b * V j i0 : M).val :=
    map_sum M.toStarSubalgebra.subtype _ Finset.univ
  rw [← hsum_val]
  congr 1
  calc V i0 i * (a * b) * V j i0
      = (V i0 i * a * ∑ k : Fin n, V k k) * b * V j i0 := by
        rw [hV_spec.2.2, mul_one]; simp [mul_assoc]
    _ = (∑ k : Fin n, V i0 i * a * V k k) * b * V j i0 := by rw [Finset.mul_sum]
    _ = ∑ k : Fin n, V i0 i * a * V k k * b * V j i0 := by rw [Finset.sum_mul, Finset.sum_mul]

/-- Given a matrix unit system `V : Fin n → Fin n → M` ($n > 0$), `M` is $*$-isomorphic to
$n \times n$ matrices over the corner von Neumann algebra $V_{00} M V_{00}$. -/
noncomputable def matrixUnitsEquivCStarMatrix {M : VonNeumannAlgebra H} {n : ℕ}
    (hn : 0 < n) {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V) :
    M ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n)
      (cornerVonNeumannAlgebra M (V ⟨0, hn⟩ ⟨0, hn⟩).property
        (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩))) :=
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : M := V i0 i0
  let he0 : IsStarProjection e0.val := isStarProjection_coe (hV.isStarProjection_diag i0)
  have hV_spec := (isMatrixUnitSystem_iff V).mp hV
  { toFun := matrixUnitsToFun hn hV
    invFun := fun B ↦
      ∑ i : Fin n, ∑ j : Fin n, V i i0 * cornerEmbed M e0.property he0 (B i j) * V i0 j
    left_inv := fun a ↦ by
      have hterm : ∀ i j : Fin n,
          V i i0 * cornerEmbed M e0.property he0 (matrixUnitsToFun hn hV a i j) * V i0 j =
            V i i * a * V j j := fun i j ↦ by
        rw [cornerEmbed_matrixUnitsToFun hn hV a i j]
        have h1 : V i i0 * V i0 i = V i i := by simpa using hV_spec.2.1 i i0 i0 i
        have h2 : V j i0 * V i0 j = V j j := by simpa using hV_spec.2.1 j i0 i0 j
        calc V i i0 * (V i0 i * a * V j i0) * V i0 j
            = (V i i0 * V i0 i) * a * (V j i0 * V i0 j) := by simp [mul_assoc]
          _ = V i i * a * V j j := by rw [h1, h2]
      change ∑ i : Fin n, ∑ j : Fin n,
          V i i0 * cornerEmbed M e0.property he0 (matrixUnitsToFun hn hV a i j) * V i0 j = a
      simp_rw [hterm]
      calc ∑ i : Fin n, ∑ j : Fin n, V i i * a * V j j
          = ∑ i : Fin n, (V i i * a) * ∑ j : Fin n, V j j := by
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ i : Fin n, V i i) * a * (∑ j : Fin n, V j j) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = a := by rw [hV_spec.2.2, one_mul, mul_one]
    right_inv := fun B ↦ by
      refine CStarMatrix.ext fun i j ↦ ?_
      apply cornerEmbed_injective M e0.property he0
      let Bsum : M :=
        ∑ k : Fin n, ∑ l : Fin n, V k i0 * cornerEmbed M e0.property he0 (B k l) * V i0 l
      change cornerEmbed M e0.property he0 (matrixUnitsToFun hn hV Bsum i j) =
        cornerEmbed M e0.property he0 (B i j)
      rw [cornerEmbed_matrixUnitsToFun hn hV Bsum i j]
      dsimp only [Bsum]
      rw [Finset.mul_sum, Finset.sum_mul]
      have hinner : ∀ k : Fin n,
          V i0 i * (∑ l : Fin n, V k i0 * cornerEmbed M e0.property he0 (B k l) * V i0 l) * V j i0 =
            if k = i then cornerEmbed M e0.property he0 (B i j) else 0 := fun k ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
        have hterm : ∀ l : Fin n,
            V i0 i * (V k i0 * cornerEmbed M e0.property he0 (B k l) * V i0 l) * V j i0 =
              if k = i ∧ l = j then cornerEmbed M e0.property he0 (B i j) else 0 := fun l ↦ by
          calc V i0 i * (V k i0 * cornerEmbed M e0.property he0 (B k l) * V i0 l) * V j i0
              = (V i0 i * V k i0) * cornerEmbed M e0.property he0 (B k l) * (V i0 l * V j i0) := by
                simp [mul_assoc]
            _ = (if i = k then e0 else 0) * cornerEmbed M e0.property he0 (B k l) *
                  (if l = j then e0 else 0) := by
                rw [hV_spec.2.1 i0 i k i0, hV_spec.2.1 i0 l j i0]
            _ = if k = i ∧ l = j then cornerEmbed M e0.property he0 (B i j) else 0 := by
                by_cases hki : k = i <;> by_cases hlj : l = j
                · subst hki; subst hlj
                  simp only [ite_true, and_self]
                  apply Subtype.ext
                  have hlr := mul_liftCornerOp_eq he0 (B k l).val
                  change e0.val * liftCornerOp e0.val (B k l).val * e0.val =
                      liftCornerOp e0.val (B k l).val
                  rw [hlr.1, hlr.2]
                · simp [hki, hlj]
                · simp [hki, Ne.symm hki]
                · simp [hki, Ne.symm hki]
        rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
        by_cases hki : k = i
        · subst hki; simp [Finset.sum_ite_eq']
        · simp only [hki, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    map_mul' := matrixUnitsToFun_mul hn hV
    map_add' := matrixUnitsToFun_add hn hV
    map_smul' := matrixUnitsToFun_smul hn hV
    map_star' := matrixUnitsToFun_star hn hV }

/-- Lifting the `(i, j)` entry of `matrixUnitsEquivCStarMatrix hn hV a` recovers
$V_{0i} a V_{j0}$. -/
@[simp, grind =] theorem liftCornerOp_matrixUnitsEquivCStarMatrix_apply
    {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n) {V : Fin n → Fin n → M}
    (hV : IsMatrixUnitSystem V) (a : M) (i j : Fin n) :
    liftCornerOp (V ⟨0, hn⟩ ⟨0, hn⟩).val ((matrixUnitsEquivCStarMatrix hn hV a i j).val) =
      (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).val := by
  change liftCornerOp (V ⟨0, hn⟩ ⟨0, hn⟩).val
    (compressOp (V ⟨0, hn⟩ ⟨0, hn⟩).val (V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩).val) = _
  exact liftCornerOp_compressOp_matrixUnit hn hV a i j

/-- Explicit formula for the inverse of `matrixUnitsEquivCStarMatrix`. -/
@[simp, grind =] theorem matrixUnitsEquivCStarMatrix_symm_apply
    {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n) {V : Fin n → Fin n → M}
    (hV : IsMatrixUnitSystem V)
    (B : CStarMatrix (Fin n) (Fin n)
      (cornerVonNeumannAlgebra M (V ⟨0, hn⟩ ⟨0, hn⟩).property
        (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩)))) :
    (matrixUnitsEquivCStarMatrix hn hV).symm B =
      ∑ i : Fin n, ∑ j : Fin n,
        V i ⟨0, hn⟩ *
          cornerEmbed M (V ⟨0, hn⟩ ⟨0, hn⟩).property
            (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩)) (B i j) *
          V ⟨0, hn⟩ j := by
  change ∑ i : Fin n, ∑ j : Fin n,
    V i ⟨0, hn⟩ * cornerEmbed M (V ⟨0, hn⟩ ⟨0, hn⟩).property
      (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩)) (B i j) * V ⟨0, hn⟩ j = _
  rfl

/-- If `a : M` commutes with every diagonal projection `V k k` of a matrix unit system, then its
image under `matrixUnitsEquivCStarMatrix` is diagonal (all off-diagonal entries vanish). -/
theorem matrixUnitsEquivCStarMatrix_apply_diag_of_commute
    {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n) {V : Fin n → Fin n → M}
    (hV : IsMatrixUnitSystem V) {a : M} (hcomm : ∀ k : Fin n, Commute a (V k k))
    {i j : Fin n} (hij : i ≠ j) :
    matrixUnitsEquivCStarMatrix hn hV a i j = 0 := by
  have hV_spec := (isMatrixUnitSystem_iff V).mp hV
  let e0 := V ⟨0, hn⟩ ⟨0, hn⟩
  let he0 := isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩)
  apply cornerEmbed_injective M e0.property he0
  apply Subtype.ext
  change liftCornerOp e0.val ((matrixUnitsEquivCStarMatrix hn hV a i j).val) = liftCornerOp e0.val 0
  rw [liftCornerOp_matrixUnitsEquivCStarMatrix_apply, liftCornerOp_zero]
  have h0 : V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩ = 0 := by
    have hL : V ⟨0, hn⟩ i = V ⟨0, hn⟩ i * V i i := by
      simpa using (hV_spec.2.1 ⟨0, hn⟩ i i i).symm
    have hR : V i i * V j ⟨0, hn⟩ = 0 := by simpa [hij] using hV_spec.2.1 i i j ⟨0, hn⟩
    calc V ⟨0, hn⟩ i * a * V j ⟨0, hn⟩
        = (V ⟨0, hn⟩ i * V i i) * a * V j ⟨0, hn⟩ := by rw [← hL]
      _ = V ⟨0, hn⟩ i * (V i i * a) * V j ⟨0, hn⟩ := by simp [mul_assoc]
      _ = V ⟨0, hn⟩ i * (a * V i i) * V j ⟨0, hn⟩ := by rw [(hcomm i).symm.eq]
      _ = V ⟨0, hn⟩ i * a * (V i i * V j ⟨0, hn⟩) := by simp [mul_assoc]
      _ = 0 := by rw [hR, mul_zero]
  exact congrArg Subtype.val h0

/-- Any family of $n > 0$ pairwise orthogonal, pairwise Murray--von Neumann equivalent
$*$-projections summing to `1` extends to a matrix unit system with diagonal `e`. -/
theorem exists_matrixUnitSystem_of_orthog_equiv {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {e : Fin n → M} (he_proj : ∀ i, IsStarProjection (e i))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_equiv : ∀ i j, StarProjection.MurrayVonNeumannEquiv (e i) (e j))
    (he_sum : ∑ i : Fin n, e i = 1) :
    ∃ V : Fin n → Fin n → M, IsMatrixUnitSystem V ∧ ∀ i, V i i = e i := by
  let i0 : Fin n := ⟨0, hn⟩
  let w : Fin n → M := fun i ↦ (he_equiv i0 i).normalizedWitness
  have hw_star_mul : ∀ i, star (w i) * w i = e i0 := fun i ↦
    (he_equiv i0 i).star_normalizedWitness_mul_self (he_proj i0) (he_proj i)
  have hw_mul_star : ∀ i, w i * star (w i) = e i := fun i ↦
    (he_equiv i0 i).normalizedWitness_mul_star_self (he_proj i0) (he_proj i)
  have hw_left : ∀ i, e i * w i = w i := fun i ↦
    (he_equiv i0 i).left_mul_normalizedWitness (he_proj i)
  have hw_right : ∀ i, w i * e i0 = w i := fun i ↦
    (he_equiv i0 i).normalizedWitness_mul_right (he_proj i0)
  refine ⟨fun i j ↦ w i * star (w j), ?_, fun i ↦ hw_mul_star i⟩
  rw [isMatrixUnitSystem_iff]
  refine ⟨fun i j ↦ by simp [star_mul], fun i j k l ↦ ?_, by simpa [hw_mul_star] using he_sum⟩
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    calc (w i * star (w j)) * (w j * star (w l))
        = w i * (star (w j) * w j) * star (w l) := by simp [mul_assoc]
      _ = (w i * e i0) * star (w l) := by rw [hw_star_mul j]
      _ = w i * star (w l) := by rw [hw_right i]
  · simp only [hjk, ite_false]
    have hstar_right : star (w j) * e j = star (w j) := by
      have h := congrArg star (hw_left j)
      simpa [star_mul, (he_proj j).isSelfAdjoint.star_eq] using h
    calc (w i * star (w j)) * (w k * star (w l))
        = w i * ((star (w j) * e j) * (e k * w k)) * star (w l) := by
          rw [hstar_right, hw_left k]; simp [mul_assoc]
      _ = w i * (star (w j) * (e j * e k) * w k) * star (w l) := by simp [mul_assoc]
      _ = 0 := by rw [he_orth j k hjk, mul_zero, zero_mul, mul_zero, zero_mul]

private lemma starAlgEquiv_map_mul {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) (x y : A) : e (x * y) = e x * e y := e.map_mul' x y

private lemma starAlgEquiv_map_add {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) (x y : A) : e (x + y) = e x + e y := e.map_add' x y

private lemma starAlgEquiv_map_smul {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) (c : ℂ) (x : A) : e (c • x) = c • e x := e.map_smul' c x

private lemma starAlgEquiv_map_star {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) (x : A) : e (star x) = star (e x) := e.map_star' x

private lemma starAlgEquiv_map_zero {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) : e 0 = 0 := by
  have h := starAlgEquiv_map_add e 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

private lemma starAlgEquiv_map_one {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) : e 1 = 1 :=
  e.toRingEquiv.map_one

private noncomputable def cstarMatrixMapStarAlgEquiv {n : ℕ} {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) :
    CStarMatrix (Fin n) (Fin n) A ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) B where
  toFun M := CStarMatrix.ofMatrix fun i j ↦ e (M i j)
  invFun N := CStarMatrix.ofMatrix fun i j ↦ e.symm (N i j)
  left_inv M := by ext i j; exact e.symm_apply_apply (M i j)
  right_inv N := by ext i j; exact e.apply_symm_apply (N i j)
  map_mul' M₁ M₂ := by
    ext i j
    change e ((M₁ * M₂) i j) =
      (CStarMatrix.ofMatrix (fun a b ↦ e (M₁ a b)) *
        CStarMatrix.ofMatrix (fun a b ↦ e (M₂ a b))) i j
    rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply]
    have he_sum : ∀ (s : Finset (Fin n)) (g : Fin n → A),
        e (∑ k ∈ s, g k) = ∑ k ∈ s, e (g k) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [starAlgEquiv_map_zero e]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, starAlgEquiv_map_add e, ih]
    rw [he_sum Finset.univ (fun k ↦ M₁ i k * M₂ k j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact starAlgEquiv_map_mul e (M₁ i k) (M₂ k j)
  map_add' M₁ M₂ := by
    ext i j
    change e (M₁ i j + M₂ i j) = e (M₁ i j) + e (M₂ i j)
    exact starAlgEquiv_map_add e _ _
  map_smul' c M := by
    ext i j
    change e (c • M i j) = c • e (M i j)
    exact starAlgEquiv_map_smul e c _
  map_star' M := by
    ext i j
    change e (star (M j i)) = star (e (M j i))
    exact starAlgEquiv_map_star e _

/-- For a matrix unit system `V` whose `(0, 0)` projection is abelian, compression to the corner
$V_{00} M V_{00}$ induces a $*$-isomorphism from the center `M.center` onto that corner. -/
noncomputable def centerEquivAbelianCorner {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V)
    (hab : StarProjection.IsAbelianProjection (V ⟨0, hn⟩ ⟨0, hn⟩)) :
    M.center ≃⋆ₐ[ℂ]
      cornerVonNeumannAlgebra M (V ⟨0, hn⟩ ⟨0, hn⟩).property
        (isStarProjection_coe (hV.isStarProjection_diag ⟨0, hn⟩)) :=
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : M := V i0 i0
  let he0 : IsStarProjection e0.val := isStarProjection_coe (hV.isStarProjection_diag i0)
  have hV_spec := (isMatrixUnitSystem_iff V).mp hV
  have hlift_center : ∀ z : M.center,
      liftCornerOp e0.val (compressOp e0.val z.val) = e0.val * z.val := fun z ↦ by
    rw [liftCornerOp_compressOp he0]
    calc e0.val * z.val * e0.val = e0.val * (z.val * e0.val) := mul_assoc _ _ _
      _ = e0.val * (e0.val * z.val) := by rw [mul_comm_of_mem_center z.property e0.property]
      _ = (e0.val * e0.val) * z.val := (mul_assoc _ _ _).symm
      _ = e0.val * z.val := by rw [he0.isIdempotentElem.eq]
  have hinv_center : ∀ b : cornerVonNeumannAlgebra M e0.property he0,
      (∑ i : Fin n, V i i0 * cornerEmbed M e0.property he0 b * V i0 i : M).val ∈ M.center :=
          fun b ↦ by
    rw [mem_center_iff]
    refine ⟨(∑ i : Fin n, V i i0 * cornerEmbed M e0.property he0 b * V i0 i : M).property, ?_⟩
    rw [mem_commutant_iff]
    intro x hx
    let a : M := ⟨x, hx⟩
    let c : M := cornerEmbed M e0.property he0 b
    have hc_corner : e0 * c * e0 = c := Subtype.ext <| by
      have hlr := mul_liftCornerOp_eq he0 b.val
      change e0.val * liftCornerOp e0.val b.val * e0.val = liftCornerOp e0.val b.val
      rw [hlr.1, hlr.2]
    let z : M := ∑ i : Fin n, V i i0 * c * V i0 i
    have ha_decomp : a = ∑ j : Fin n, ∑ k : Fin n,
        V j i0 * (e0 * (V i0 j * a * V k i0) * e0) * V i0 k := by
      have h := (matrixUnitsEquivCStarMatrix hn hV).symm_apply_apply a
      rw [matrixUnitsEquivCStarMatrix_symm_apply] at h
      conv_lhs => rw [← h]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : cornerEmbed M e0.property he0 (matrixUnitsEquivCStarMatrix hn hV a j k) =
          e0 * (V i0 j * a * V k i0) * e0 := Subtype.ext <| by
        change liftCornerOp e0.val ((matrixUnitsEquivCStarMatrix hn hV a j k).val) = _
        rw [liftCornerOp_matrixUnitsEquivCStarMatrix_apply]
        have hlr := mul_liftCornerOp_eq he0 (matrixUnitsEquivCStarMatrix hn hV a j k).val
        rw [liftCornerOp_matrixUnitsEquivCStarMatrix_apply] at hlr
        change (V i0 j * a * V k i0).val = e0.val * (V i0 j * a * V k i0).val * e0.val
        rw [hlr.1, hlr.2]
      rw [heq]
    have hza : z * a = a * z := by
      conv_lhs => rw [ha_decomp]
      conv_rhs => rw [ha_decomp]
      have hL : z * (∑ j : Fin n, ∑ k : Fin n,
          V j i0 * (e0 * (V i0 j * a * V k i0) * e0) * V i0 k) =
          ∑ j : Fin n, ∑ k : Fin n,
            V j i0 * (c * (e0 * (V i0 j * a * V k i0) * e0)) * V i0 k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [z]
        rw [Finset.sum_mul]
        have hterm : ∀ i : Fin n,
            (V i i0 * c * V i0 i) * (V j i0 * (e0 * (V i0 j * a * V k i0) * e0) * V i0 k) =
              if i = j then V j i0 * (c * (e0 * (V i0 j * a * V k i0) * e0)) * V i0 k
              else 0 := fun i ↦ by
          calc (V i i0 * c * V i0 i) * (V j i0 * (e0 * (V i0 j * a * V k i0) * e0) * V i0 k)
              = V i i0 * c * (V i0 i * V j i0) *
                  (e0 * (V i0 j * a * V k i0) * e0) * V i0 k := by
                simp [mul_assoc]
            _ = V i i0 * c * (if i = j then e0 else 0) *
                  (e0 * (V i0 j * a * V k i0) * e0) * V i0 k := by
                rw [hV_spec.2.1 i0 i j i0]
            _ = if i = j then V j i0 * (c * (e0 * (V i0 j * a * V k i0) * e0)) * V i0 k
                else 0 := by
                by_cases hij : i = j
                · subst hij
                  simp only [ite_true]
                  have hc_r : c * e0 = c := by
                    calc c * e0 = (e0 * c * e0) * e0 := by rw [hc_corner]
                      _ = e0 * c * (e0 * e0) := by simp [mul_assoc]
                      _ = e0 * c * e0 := by
                          rw [(hV.isStarProjection_diag i0).isIdempotentElem.eq]
                      _ = c := hc_corner
                  calc V i i0 * c * e0 * (e0 * (V i0 i * a * V k i0) * e0) * V i0 k
                      = V i i0 * ((c * e0) * (e0 * (V i0 i * a * V k i0) * e0)) * V i0 k := by
                        simp [mul_assoc]
                    _ = V i i0 * (c * (e0 * (V i0 i * a * V k i0) * e0)) * V i0 k := by rw [hc_r]
                · simp [hij]
        simp_rw [hterm]; simp
      have hR : (∑ j : Fin n, ∑ k : Fin n,
          V j i0 * (e0 * (V i0 j * a * V k i0) * e0) * V i0 k) * z =
          ∑ j : Fin n, ∑ k : Fin n,
            V j i0 * ((e0 * (V i0 j * a * V k i0) * e0) * c) * V i0 k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [z]
        rw [Finset.mul_sum]
        have hterm : ∀ i : Fin n,
            (V j i0 * (e0 * (V i0 j * a * V k i0) * e0) * V i0 k) * (V i i0 * c * V i0 i) =
              if k = i then V j i0 * ((e0 * (V i0 j * a * V k i0) * e0) * c) * V i0 k
              else 0 := fun i ↦ by
          calc (V j i0 * (e0 * (V i0 j * a * V k i0) * e0) * V i0 k) * (V i i0 * c * V i0 i)
              = V j i0 * (e0 * (V i0 j * a * V k i0) * e0) *
                  (V i0 k * V i i0) * c * V i0 i := by
                simp [mul_assoc]
            _ = V j i0 * (e0 * (V i0 j * a * V k i0) * e0) *
                  (if k = i then e0 else 0) * c * V i0 i := by
                rw [hV_spec.2.1 i0 k i i0]
            _ = if k = i then V j i0 * ((e0 * (V i0 j * a * V k i0) * e0) * c) * V i0 k
                else 0 := by
                by_cases hki : k = i
                · subst hki
                  simp only [ite_true]
                  have hc_l : e0 * c = c := by
                    calc e0 * c = e0 * (e0 * c * e0) := by rw [hc_corner]
                      _ = (e0 * e0) * c * e0 := by simp [mul_assoc]
                      _ = e0 * c * e0 := by
                          rw [(hV.isStarProjection_diag i0).isIdempotentElem.eq]
                      _ = c := hc_corner
                  calc V j i0 * (e0 * (V i0 j * a * V k i0) * e0) * e0 * c * V i0 k
                      = V j i0 * ((e0 * (V i0 j * a * V k i0) * e0) * (e0 * c)) * V i0 k := by
                        simp [mul_assoc]
                    _ = V j i0 * ((e0 * (V i0 j * a * V k i0) * e0) * c) * V i0 k := by rw [hc_l]
                · simp [hki]
        simp_rw [hterm]; simp
      rw [hL, hR]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hcomm_c : c * (e0 * (V i0 j * a * V k i0) * e0) =
          (e0 * (V i0 j * a * V k i0) * e0) * c := by
        rw [← hc_corner]
        exact hab.corner_mul_comm c (V i0 j * a * V k i0)
      rw [hcomm_c]
    exact (congrArg Subtype.val hza).symm
  { toFun := fun z ↦
      ⟨compressOp e0.val z.val, compressOp_mem_cornerVonNeumannAlgebra e0.property he0
          (M.center_le z.property)⟩
    invFun := fun b ↦
      ⟨(∑ i : Fin n, V i i0 * cornerEmbed M e0.property he0 b * V i0 i : M).val, hinv_center b⟩
    left_inv := fun z ↦ Subtype.ext <| by
      have hterm : ∀ i : Fin n,
          (V i i0 * cornerEmbed M e0.property he0
            ⟨compressOp e0.val z.val,
              compressOp_mem_cornerVonNeumannAlgebra e0.property he0
                  (M.center_le z.property)⟩ * V i0 i).val =
            (V i i).val * z.val := fun i ↦ by
        have hlift : (cornerEmbed M e0.property he0
            ⟨compressOp e0.val z.val,
              compressOp_mem_cornerVonNeumannAlgebra e0.property he0
                  (M.center_le z.property)⟩).val =
            e0.val * z.val := hlift_center z
        change (V i i0).val * (cornerEmbed M e0.property he0 _).val * (V i0 i).val =
            (V i i).val * z.val
        rw [hlift]
        have h1 : V i i0 * e0 = V i i0 := by simpa using hV_spec.2.1 i i0 i0 i0
        have h2 : V i i0 * V i0 i = V i i := by simpa using hV_spec.2.1 i i0 i0 i
        calc (V i i0).val * (e0.val * z.val) * (V i0 i).val
            = ((V i i0 * e0).val * z.val) * (V i0 i).val := by simp [mul_assoc]
          _ = (V i i0).val * (z.val * (V i0 i).val) := by rw [h1, mul_assoc]
          _ = (V i i0).val * ((V i0 i).val * z.val) := by
              rw [mul_comm_of_mem_center z.property (V i0 i).property]
          _ = (V i i0 * V i0 i).val * z.val := by simp [mul_assoc]
          _ = (V i i).val * z.val := by rw [h2]
      change (∑ i : Fin n, V i i0 * cornerEmbed M e0.property he0
        ⟨compressOp e0.val z.val,
          compressOp_mem_cornerVonNeumannAlgebra e0.property he0
              (M.center_le z.property)⟩ * V i0 i : M).val = z.val
      change M.toStarSubalgebra.subtype (∑ i : Fin n, V i i0 * cornerEmbed M e0.property he0
        ⟨compressOp e0.val z.val,
          compressOp_mem_cornerVonNeumannAlgebra e0.property he0
              (M.center_le z.property)⟩ * V i0 i) = z.val
      rw [map_sum M.toStarSubalgebra.subtype]
      change ∑ i : Fin n, (V i i0 * cornerEmbed M e0.property he0 _ * V i0 i : M).val = z.val
      simp_rw [hterm]
      have hsum_coe : ∑ i : Fin n, (V i i : H →L[ℂ] H) = ((∑ i : Fin n, V i i : M) : H →L[ℂ] H) :=
        (map_sum M.toStarSubalgebra.subtype (fun i ↦ V i i) Finset.univ).symm
      rw [← Finset.sum_mul, hsum_coe]
      have hsum1 : ((∑ i : Fin n, V i i : M) : H →L[ℂ] H) = 1 :=
        congrArg Subtype.val hV_spec.2.2
      rw [hsum1, one_mul]
    right_inv := fun b ↦ by
      apply cornerEmbed_injective M e0.property he0
      apply Subtype.ext
      change liftCornerOp e0.val (compressOp e0.val
        (∑ i : Fin n, V i i0 * cornerEmbed M e0.property he0 b * V i0 i : M).val) =
        liftCornerOp e0.val b.val
      rw [liftCornerOp_compressOp he0]
      change (e0 * (∑ i : Fin n, V i i0 * cornerEmbed M e0.property he0 b * V i0 i) * e0).val =
        (cornerEmbed M e0.property he0 b).val
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      have hterm : ∀ i : Fin n,
          e0 * (V i i0 * cornerEmbed M e0.property he0 b * V i0 i) * e0 =
            if i = i0 then cornerEmbed M e0.property he0 b else 0 := fun i ↦ by
        calc e0 * (V i i0 * cornerEmbed M e0.property he0 b * V i0 i) * e0
            = (e0 * V i i0) * cornerEmbed M e0.property he0 b * (V i0 i * e0) := by simp [mul_assoc]
          _ = (if i0 = i then e0 else 0) * cornerEmbed M e0.property he0 b *
                (if i = i0 then e0 else 0) := by
              rw [hV_spec.2.1 i0 i0 i i0, hV_spec.2.1 i0 i i0 i0]
          _ = if i = i0 then cornerEmbed M e0.property he0 b else 0 := by
              by_cases hi : i = i0
              · subst hi
                simp only [ite_true]
                apply Subtype.ext
                have hlr := mul_liftCornerOp_eq he0 b.val
                change e0.val * liftCornerOp e0.val b.val * e0.val = liftCornerOp e0.val b.val
                rw [hlr.1, hlr.2]
              · simp [hi, Ne.symm hi]
      simp_rw [hterm]; simp
    map_mul' := fun z₁ z₂ ↦ by
      apply cornerEmbed_injective M e0.property he0
      apply Subtype.ext
      change liftCornerOp e0.val (compressOp e0.val (z₁ * z₂).val) =
        liftCornerOp e0.val (compressOp e0.val z₁.val * compressOp e0.val z₂.val)
      rw [liftCornerOp_mul, hlift_center (z₁ * z₂), hlift_center z₁, hlift_center z₂]
      change e0.val * (z₁.val * z₂.val) = (e0.val * z₁.val) * (e0.val * z₂.val)
      calc e0.val * (z₁.val * z₂.val)
          = (e0.val * e0.val) * z₁.val * z₂.val := by rw [he0.isIdempotentElem.eq, mul_assoc]
        _ = e0.val * (e0.val * z₁.val) * z₂.val := by simp only [mul_assoc]
        _ = e0.val * (z₁.val * e0.val) * z₂.val := by
            rw [← mul_comm_of_mem_center z₁.property e0.property]
        _ = (e0.val * z₁.val) * (e0.val * z₂.val) := by simp only [mul_assoc]
    map_add' := fun z₁ z₂ ↦ by
      apply cornerEmbed_injective M e0.property he0
      apply Subtype.ext
      change liftCornerOp e0.val (compressOp e0.val (z₁ + z₂).val) =
        liftCornerOp e0.val (compressOp e0.val z₁.val + compressOp e0.val z₂.val)
      rw [liftCornerOp_add, hlift_center (z₁ + z₂), hlift_center z₁, hlift_center z₂]
      change e0.val * (z₁.val + z₂.val) = e0.val * z₁.val + e0.val * z₂.val
      rw [mul_add]
    map_smul' := fun c z ↦ by
      apply cornerEmbed_injective M e0.property he0
      apply Subtype.ext
      change liftCornerOp e0.val (compressOp e0.val (c • z).val) =
        liftCornerOp e0.val (c • compressOp e0.val z.val)
      rw [liftCornerOp_smul, hlift_center (c • z), hlift_center z]
      change e0.val * (c • z.val) = c • (e0.val * z.val)
      rw [mul_smul_comm]
    map_star' := fun z ↦ by
      apply cornerEmbed_injective M e0.property he0
      apply Subtype.ext
      change liftCornerOp e0.val (compressOp e0.val (star z).val) =
        liftCornerOp e0.val (star (compressOp e0.val z.val))
      rw [liftCornerOp_star, hlift_center (star z), hlift_center z]
      change e0.val * star z.val = star (e0.val * z.val)
      rw [star_mul, he0.isSelfAdjoint.star_eq, mul_comm_of_mem_center
          (star_mem z.property) e0.property] }

/-- Evaluation of `centerEquivAbelianCorner` on `z : M.center`. -/
@[simp, grind =] theorem centerEquivAbelianCorner_apply {M : VonNeumannAlgebra H} {n : ℕ}
    (hn : 0 < n) {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V)
    (hab : StarProjection.IsAbelianProjection (V ⟨0, hn⟩ ⟨0, hn⟩)) (z : M.center) :
    (centerEquivAbelianCorner hn hV hab z).val = compressOp (V ⟨0, hn⟩ ⟨0, hn⟩).val z.val := by
  change compressOp (V ⟨0, hn⟩ ⟨0, hn⟩).val z.val = compressOp (V ⟨0, hn⟩ ⟨0, hn⟩).val z.val
  rfl

private noncomputable def typeInEquivOfMatrixUnits {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V)
    (hab : StarProjection.IsAbelianProjection (V ⟨0, hn⟩ ⟨0, hn⟩)) :
    M ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) M.center :=
  (matrixUnitsEquivCStarMatrix hn hV).trans
    (cstarMatrixMapStarAlgEquiv (centerEquivAbelianCorner hn hV hab).symm)

private lemma typeInEquivOfMatrixUnits_mem_center {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V)
    (hab : StarProjection.IsAbelianProjection (V ⟨0, hn⟩ ⟨0, hn⟩)) (z : M.center) :
    typeInEquivOfMatrixUnits hn hV hab ⟨z.val, M.center_le z.property⟩ =
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ z) := by
  have hV_spec := (isMatrixUnitSystem_iff V).mp hV
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : M := V i0 i0
  let he0 : IsStarProjection e0.val := isStarProjection_coe (hV.isStarProjection_diag i0)
  refine CStarMatrix.ext fun i j ↦ ?_
  apply (centerEquivAbelianCorner hn hV hab).injective
  have hL_eq : centerEquivAbelianCorner hn hV hab
      (typeInEquivOfMatrixUnits hn hV hab ⟨z.val, M.center_le z.property⟩ i j) =
      matrixUnitsEquivCStarMatrix hn hV ⟨z.val, M.center_le z.property⟩ i j := by
    change centerEquivAbelianCorner hn hV hab
        ((centerEquivAbelianCorner hn hV hab).symm
          (matrixUnitsEquivCStarMatrix hn hV ⟨z.val, M.center_le z.property⟩ i j)) =
      matrixUnitsEquivCStarMatrix hn hV ⟨z.val, M.center_le z.property⟩ i j
    exact (centerEquivAbelianCorner hn hV hab).apply_symm_apply _
  change centerEquivAbelianCorner hn hV hab
      (typeInEquivOfMatrixUnits hn hV hab ⟨z.val, M.center_le z.property⟩ i j) =
    centerEquivAbelianCorner hn hV hab
      (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ z) i j)
  rw [hL_eq]
  apply cornerEmbed_injective M e0.property he0
  apply Subtype.ext
  change liftCornerOp e0.val
      ((matrixUnitsEquivCStarMatrix hn hV ⟨z.val, M.center_le z.property⟩ i j).val) =
    liftCornerOp e0.val ((centerEquivAbelianCorner hn hV hab (if i = j then z else 0)).val)
  rw [liftCornerOp_matrixUnitsEquivCStarMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, centerEquivAbelianCorner_apply]
    change (V i0 i * ⟨z.val, M.center_le z.property⟩ * V i i0).val =
      liftCornerOp e0.val (compressOp e0.val z.val)
    rw [liftCornerOp_compressOp he0]
    have hmul : V i0 i * V i i0 = e0 := by simpa using hV_spec.2.1 i0 i i i0
    have hL_eq' : (V i0 i * ⟨z.val, M.center_le z.property⟩ * V i i0).val = e0.val * z.val := by
      calc (V i0 i * ⟨z.val, M.center_le z.property⟩ * V i i0).val
          = (V i0 i).val * (z.val * (V i i0).val) := by simp [mul_assoc]
        _ = (V i0 i).val * ((V i i0).val * z.val) := by
            rw [mul_comm_of_mem_center z.property (V i i0).property]
        _ = e0.val * z.val := by
            rw [← mul_assoc]
            exact congrArg (· * z.val) (congrArg Subtype.val hmul)
    rw [hL_eq']
    calc e0.val * z.val = (e0.val * e0.val) * z.val := by rw [he0.isIdempotentElem.eq]
      _ = e0.val * (e0.val * z.val) := mul_assoc _ _ _
      _ = e0.val * (z.val * e0.val) := by rw [mul_comm_of_mem_center z.property e0.property]
      _ = e0.val * z.val * e0.val := (mul_assoc _ _ _).symm
  · simp only [hij, ite_false]
    have hcz : (centerEquivAbelianCorner hn hV hab 0 : cornerVonNeumannAlgebra M e0.property he0)
        = 0 :=
      map_zero (centerEquivAbelianCorner hn hV hab)
    rw [hcz]
    change (V i0 i * ⟨z.val, M.center_le z.property⟩ * V j i0).val = liftCornerOp e0.val 0
    rw [liftCornerOp_zero]
    have hmul : V i0 i * V j i0 = 0 := by simpa [hij] using hV_spec.2.1 i0 i j i0
    have h0 : V i0 i * ⟨z.val, M.center_le z.property⟩ * V j i0 = 0 := Subtype.ext <| by
      calc (V i0 i).val * z.val * (V j i0).val
          = (V i0 i).val * (z.val * (V j i0).val) := by rw [mul_assoc]
        _ = (V i0 i).val * ((V j i0).val * z.val) := by
            rw [mul_comm_of_mem_center z.property (V j i0).property]
        _ = (V i0 i * V j i0).val * z.val := by simp [mul_assoc]
        _ = 0 := by rw [hmul]; simp
    exact congrArg Subtype.val h0

/-- A chosen $Z(M)$-linear $*$-isomorphism $M \simeq⋆ₐ[ℂ] M_n(Z(M))$ for any Type $\mathrm{I}_n$
von Neumann algebra `M`. -/
noncomputable def typeInEquivCStarMatrixCenter {M : VonNeumannAlgebra H} {n : ℕ}
    (hM : IsTypeIn M n) : M ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) M.center :=
  let he := (isTypeIn_iff.mp hM).2.2
  let e : Fin n → M := Classical.choose he
  have hspec := Classical.choose_spec he
  have hV_ex := exists_matrixUnitSystem_of_orthog_equiv hM.pos
    (fun i ↦ (hspec.1 i).isStarProjection) hspec.2.1 hspec.2.2.1 hspec.2.2.2
  let V : Fin n → Fin n → M := Classical.choose hV_ex
  have hV_spec := Classical.choose_spec hV_ex
  typeInEquivOfMatrixUnits hM.pos hV_spec.1
    (by rw [hV_spec.2 ⟨0, hM.pos⟩]; exact hspec.1 ⟨0, hM.pos⟩)

/-- Every Type $\mathrm{I}_n$ von Neumann algebra is $*$-isomorphic to $M_n(Z(M))$. -/
theorem IsTypeIn.exists_starAlgEquiv_cstarMatrix_center {M : VonNeumannAlgebra H} {n : ℕ}
    (hM : IsTypeIn M n) : Nonempty (M ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) M.center) :=
  ⟨typeInEquivCStarMatrixCenter hM⟩

/-- `typeInEquivCStarMatrixCenter` maps every central element $z \in Z(M)$ to the scalar diagonal
matrix $\mathrm{diag}(z, \dots, z)$. -/
@[simp, grind =] theorem typeInEquivCStarMatrixCenter_mem_center {M : VonNeumannAlgebra H} {n : ℕ}
    (hM : IsTypeIn M n) (z : M.center) :
    typeInEquivCStarMatrixCenter hM ⟨z.val, M.center_le z.property⟩ =
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ z) := by
  rw [typeInEquivCStarMatrixCenter]
  exact typeInEquivOfMatrixUnits_mem_center _ _ _ z

/-- The inverse of `typeInEquivCStarMatrixCenter` maps scalar diagonal matrices back to central
elements. -/
theorem typeInEquivCStarMatrixCenter_symm_diagonal_const {M : VonNeumannAlgebra H}
    {n : ℕ} (hM : IsTypeIn M n) (z : M.center) :
    (typeInEquivCStarMatrixCenter hM).symm
      (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin n ↦ z)) =
          ⟨z.val, M.center_le z.property⟩ := by
  rw [← typeInEquivCStarMatrixCenter_mem_center hM z, StarAlgEquiv.symm_apply_apply]

/-- The center-valued determinant on a Type $\mathrm{I}_n$ von Neumann algebra, computed via
`typeInEquivCStarMatrixCenter`. -/
noncomputable def centerValuedDet {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n)
    (A : M) : M.center :=
  centerMatrixDet M (typeInEquivCStarMatrixCenter hM A)

/-- Definitional unfolding of `VonNeumannAlgebra.centerValuedDet`. -/
theorem centerValuedDet_def {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n) (A : M) :
    centerValuedDet hM A = centerMatrixDet M (typeInEquivCStarMatrixCenter hM A) := by
  rw [centerValuedDet]

/-- The center-valued determinant of `1` is `1`. -/
@[simp, grind =] theorem centerValuedDet_one {M : VonNeumannAlgebra H} {n : ℕ}
    (hM : IsTypeIn M n) : centerValuedDet hM 1 = 1 := by
  have _ : NeZero n := ⟨hM.pos.ne'⟩
  rw [centerValuedDet_def, starAlgEquiv_map_one, centerMatrixDet_one]

/-- The center-valued determinant is multiplicative. -/
@[simp, grind =] theorem centerValuedDet_mul {M : VonNeumannAlgebra H} {n : ℕ}
    (hM : IsTypeIn M n) (A B : M) :
    centerValuedDet hM (A * B) = centerValuedDet hM A * centerValuedDet hM B := by
  rw [centerValuedDet_def, centerValuedDet_def, centerValuedDet_def]
  rw [starAlgEquiv_map_mul (typeInEquivCStarMatrixCenter hM) A B, centerMatrixDet_mul]

/-- The center-valued determinant commutes with the $*$-involution. -/
@[simp, grind =] theorem centerValuedDet_star {M : VonNeumannAlgebra H} {n : ℕ}
    (hM : IsTypeIn M n) (A : M) :
    centerValuedDet hM (star A) = star (centerValuedDet hM A) := by
  rw [centerValuedDet_def, centerValuedDet_def]
  rw [starAlgEquiv_map_star (typeInEquivCStarMatrixCenter hM) A, centerMatrixDet_star]

/-- Scalar homogeneity of the center-valued determinant. -/
theorem centerValuedDet_smul {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n)
    (c : ℂ) (A : M) : centerValuedDet hM (c • A) = (c ^ n) • centerValuedDet hM A := by
  rw [centerValuedDet_def, centerValuedDet_def]
  rw [starAlgEquiv_map_smul (typeInEquivCStarMatrixCenter hM) c A, centerMatrixDet_smul]

/-- The center-valued determinant of a complex scalar multiple of `1`. -/
theorem centerValuedDet_smul_one {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n) (c : ℂ) :
    centerValuedDet hM (c • (1 : M)) = (c ^ n) • (1 : M.center) := by
  rw [centerValuedDet_smul, centerValuedDet_one]

/-- Central scalar multiplication scales the center-valued determinant by $z^n$. -/
theorem centerValuedDet_smul_center {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n)
    (z : M.center) (A : M) :
    centerValuedDet hM (⟨z.val, M.center_le z.property⟩ * A) = z ^ n * centerValuedDet hM A := by
  rw [centerValuedDet_def, centerValuedDet_def]
  rw [starAlgEquiv_map_mul (typeInEquivCStarMatrixCenter hM) ⟨z.val, M.center_le z.property⟩ A,
    typeInEquivCStarMatrixCenter_mem_center, centerMatrixDet_diagonal_const_mul]

/-- The center-valued determinant is invariant under unitary conjugation in `M`. -/
theorem centerValuedDet_conj_unitary {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n)
    {U : M} (hU : U ∈ unitary M) (A : M) :
    centerValuedDet hM (U * A * star U) = centerValuedDet hM A := by
  let φ := typeInEquivCStarMatrixCenter hM
  rw [centerValuedDet_def, centerValuedDet_def]
  rw [starAlgEquiv_map_mul φ (U * A) (star U), starAlgEquiv_map_mul φ U A,
    starAlgEquiv_map_star φ U]
  have hU' : φ U ∈ unitary (CStarMatrix (Fin n) (Fin n) M.center) := by
    rw [Unitary.mem_iff] at hU ⊢
    exact ⟨by rw [← starAlgEquiv_map_star φ U, ← starAlgEquiv_map_mul φ (star U) U, hU.1,
        starAlgEquiv_map_one φ],
      by rw [← starAlgEquiv_map_star φ U, ← starAlgEquiv_map_mul φ U (star U), hU.2,
        starAlgEquiv_map_one φ]⟩
  exact centerMatrixDet_conj_unitary M hU' _

/-- The center-valued determinant maps unitaries in `M` to unitaries in `M.center`. -/
theorem centerValuedDet_mem_unitary {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n)
    {U : M} (hU : U ∈ unitary M) : centerValuedDet hM U ∈ unitary M.center := by
  rw [Unitary.mem_iff] at hU ⊢
  exact ⟨by rw [← centerValuedDet_star, ← centerValuedDet_mul, hU.1, centerValuedDet_one],
    by rw [← centerValuedDet_star, ← centerValuedDet_mul, hU.2, centerValuedDet_one]⟩

/-- The center-valued determinant on a Type $\mathrm{I}_n$ von Neumann algebra is
norm-continuous. -/
theorem continuous_centerValuedDet {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n) :
    Continuous (centerValuedDet hM) := by
  let φ := typeInEquivCStarMatrixCenter hM
  have hcont_phi : Continuous (φ : M → CStarMatrix (Fin n) (Fin n) M.center) := by
    refine AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦ ?_
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le φ.toStarAlgHom.toNonUnitalStarAlgHom x
  exact (continuous_centerMatrixDet M).comp hcont_phi

/-- If `A` is unitarily diagonalized under `typeInEquivCStarMatrixCenter hM`, then its
center-valued determinant equals the ordered product of its diagonal entries. -/
theorem centerValuedDet_eq_prod_of_diagonal {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n)
    {A W : M} (hW : W ∈ unitary M) {d : Fin n → M.center}
    (hdiag : typeInEquivCStarMatrixCenter hM (W * A * star W) =
      CStarMatrix.ofMatrix (Matrix.diagonal d)) :
    centerValuedDet hM A = (List.ofFn d).prod := by
  rw [← centerValuedDet_conj_unitary hM hW A, centerValuedDet_def, hdiag,
    centerMatrixDet_diagonal]

private lemma sum_nonneg_eq_zero_iff {ι A : Type*}
    [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    {s : Finset ι} {f : ι → A} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hsum : ∑ i ∈ s, f i = 0) : ∀ i ∈ s, f i = 0 := by
  classical
  intro i hi
  have hrest : 0 ≤ ∑ j ∈ s.erase i, f j :=
    Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_of_mem_erase hj)
  have hle : f i ≤ ∑ j ∈ s, f j := by
    rw [← Finset.add_sum_erase s f hi]
    exact le_add_of_nonneg_right hrest
  exact le_antisymm (hsum ▸ hle) (hf i hi)

private lemma nonneg_center_le_iff_inner {M : VonNeumannAlgebra H} {a b : M.center}
    (hsa : IsSelfAdjoint (b - a)) :
    a ≤ b ↔ ∀ ξ : H, (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re ≤ (⟪ξ, (b : H →L[ℂ] H) ξ⟫_ℂ).re := by
  have hle_iff : a ≤ b ↔ (0 : H →L[ℂ] H) ≤ (b : H →L[ℂ] H) - (a : H →L[ℂ] H) := by
    rw [← sub_nonneg]; exact ⟨fun h ↦ h, fun h ↦ h⟩
  have hsa' : IsSelfAdjoint ((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) :=
    congrArg Subtype.val hsa.star_eq
  rw [hle_iff, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  constructor
  · intro ⟨_, hpos⟩ ξ
    have hnn := hpos ξ
    rw [sub_apply, inner_sub_left] at hnn
    have hre_b : (⟪(b : H →L[ℂ] H) ξ, ξ⟫_ℂ).re = (⟪ξ, (b : H →L[ℂ] H) ξ⟫_ℂ).re := by
      rw [← inner_conj_symm]; exact Complex.conj_re _
    have hre_a : (⟪(a : H →L[ℂ] H) ξ, ξ⟫_ℂ).re = (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re := by
      rw [← inner_conj_symm]; exact Complex.conj_re _
    have hre_sub := (Complex.nonneg_iff.mp hnn).1
    rw [Complex.sub_re, hre_b, hre_a] at hre_sub
    linarith
  · intro hξ
    refine ⟨hsa', fun ξ ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩⟩
    · rw [sub_apply, inner_sub_left, Complex.sub_re]
      have hre_b : (⟪(b : H →L[ℂ] H) ξ, ξ⟫_ℂ).re = (⟪ξ, (b : H →L[ℂ] H) ξ⟫_ℂ).re := by
        rw [← inner_conj_symm]; exact Complex.conj_re _
      have hre_a : (⟪(a : H →L[ℂ] H) ξ, ξ⟫_ℂ).re = (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re := by
        rw [← inner_conj_symm]; exact Complex.conj_re _
      linarith [hξ ξ]
    · have him_eq : ⟪((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) ξ, ξ⟫_ℂ =
          star ⟪((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) ξ, ξ⟫_ℂ := by
        calc ⟪((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) ξ, ξ⟫_ℂ
            = ⟪ξ, ((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) ξ⟫_ℂ :=
              ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa' ξ ξ
          _ = star ⟪((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) ξ, ξ⟫_ℂ := (inner_conj_symm _ _).symm
      have him_re := congrArg Complex.im him_eq
      rw [Complex.star_def, Complex.conj_im] at him_re
      linarith

private lemma typeInEquivOfMatrixUnits_symm_diag_coe {M : VonNeumannAlgebra H} {n : ℕ}
    (hn : 0 < n) {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V)
    (hab : StarProjection.IsAbelianProjection (V ⟨0, hn⟩ ⟨0, hn⟩)) (x : M) :
    ((∑ j : Fin n,
        (typeInEquivOfMatrixUnits hn hV hab x j j : M.center) : H →L[ℂ] H)) =
      ∑ k : Fin n, ∑ j : Fin n,
        (V k ⟨0, hn⟩ : H →L[ℂ] H) * ((V ⟨0, hn⟩ ⟨0, hn⟩ : H →L[ℂ] H) *
          ((V ⟨0, hn⟩ j : H →L[ℂ] H) * (x : H →L[ℂ] H) * (V j ⟨0, hn⟩ : H →L[ℂ] H)) *
          (V ⟨0, hn⟩ ⟨0, hn⟩ : H →L[ℂ] H)) * (V ⟨0, hn⟩ k : H →L[ℂ] H) := by
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : M := V i0 i0
  let he0 : IsStarProjection e0.val := isStarProjection_coe (hV.isStarProjection_diag i0)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let b := matrixUnitsEquivCStarMatrix hn hV x j j
  have hinv_j : (typeInEquivOfMatrixUnits hn hV hab x j j : M.center).val =
      (∑ k : Fin n, V k i0 * cornerEmbed M e0.property he0 b * V i0 k : M).val := rfl
  change (typeInEquivOfMatrixUnits hn hV hab x j j : M.center).val = _
  rw [hinv_j]
  change M.toStarSubalgebra.subtype
      (∑ k : Fin n, V k i0 * cornerEmbed M e0.property he0 b * V i0 k) = _
  rw [map_sum M.toStarSubalgebra.subtype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlift : (cornerEmbed M e0.property he0 b : H →L[ℂ] H) =
      (V i0 i0 : H →L[ℂ] H) *
        ((V i0 j : H →L[ℂ] H) * (x : H →L[ℂ] H) * (V j i0 : H →L[ℂ] H)) *
        (V i0 i0 : H →L[ℂ] H) := by
    have h0 := liftCornerOp_matrixUnitsEquivCStarMatrix_apply hn hV x j j
    have hlr := mul_liftCornerOp_eq he0 (matrixUnitsEquivCStarMatrix hn hV x j j).val
    change liftCornerOp e0.val ((matrixUnitsEquivCStarMatrix hn hV x j j).val) = _
    rw [h0] at hlr ⊢
    change (V i0 j * x * V j i0 : M).val = (e0 * (V i0 j * x * V j i0) * e0).val
    exact congrArg Subtype.val (Subtype.ext (by
      change (V i0 j * x * V j i0 : M).val = e0.val * (V i0 j * x * V j i0 : M).val * e0.val
      rw [hlr.1, hlr.2]))
  change (V k i0).val * (cornerEmbed M e0.property he0 b).val * (V i0 k).val = _
  rw [hlift]

private lemma matrixUnit_triple_norm_le {M : VonNeumannAlgebra H} {n : ℕ} (hn : 0 < n)
    {V : Fin n → Fin n → M} (hV : IsMatrixUnitSystem V) (k j : Fin n) :
    ‖((V k ⟨0, hn⟩ * V ⟨0, hn⟩ ⟨0, hn⟩ * V ⟨0, hn⟩ j : M) : H →L[ℂ] H)‖ ≤ 1 := by
  let i0 : Fin n := ⟨0, hn⟩
  let m := V k i0 * V i0 i0 * V i0 j
  have h1 := (isMatrixUnitSystem_iff V).mp hV
  have hm_eq : m = V k j := by
    have h1a : V k i0 * V i0 i0 = V k i0 := by simpa using h1.2.1 k i0 i0 i0
    have h1b : V k i0 * V i0 j = V k j := by simpa using h1.2.1 k i0 i0 j
    dsimp [m]; rw [h1a, h1b]
  have hm_pi : star m * m = V j j := by
    rw [hm_eq, h1.1 k j]
    simpa using h1.2.1 j k k j
  have hnorm_sq : ‖m‖ * ‖m‖ = ‖V j j‖ := by
    rw [← CStarRing.norm_star_mul_self, hm_pi]
  have hproj_norm : ‖V j j‖ ≤ 1 := by
    have hp := hV.isStarProjection_diag j
    have hsq : ‖V j j‖ * ‖V j j‖ = ‖V j j‖ := by
      calc ‖V j j‖ * ‖V j j‖ = ‖star (V j j) * V j j‖ :=
            (CStarRing.norm_star_mul_self (x := V j j)).symm
        _ = ‖V j j * V j j‖ := by rw [hp.isSelfAdjoint.star_eq]
        _ = ‖V j j‖ := by rw [hp.isIdempotentElem.eq]
    nlinarith [norm_nonneg (V j j)]
  change ‖m‖ ≤ 1
  nlinarith [norm_nonneg m]

/-- Every Type $\mathrm{I}_n$ von Neumann algebra admits a normal faithful center-valued trace,
realized as the normalized matrix trace under `typeInEquivCStarMatrixCenter`. -/
theorem IsTypeIn.exists_isCenterValuedTrace {M : VonNeumannAlgebra H} {n : ℕ}
    (hM : IsTypeIn M n) : ∃ τ : M →ₗ[ℂ] M.center, IsCenterValuedTrace M τ := by
  let he := (isTypeIn_iff.mp hM).2.2
  let e : Fin n → M := Classical.choose he
  have hspec := Classical.choose_spec he
  have hV_ex := exists_matrixUnitSystem_of_orthog_equiv hM.pos
    (fun i ↦ (hspec.1 i).isStarProjection) hspec.2.1 hspec.2.2.1 hspec.2.2.2
  let V : Fin n → Fin n → M := Classical.choose hV_ex
  have hV_spec := Classical.choose_spec hV_ex
  have hV_ab : StarProjection.IsAbelianProjection (V ⟨0, hM.pos⟩ ⟨0, hM.pos⟩) := by
    change StarProjection.IsAbelianProjection (Classical.choose hV_ex ⟨0, hM.pos⟩ ⟨0, hM.pos⟩)
    rw [hV_spec.2 ⟨0, hM.pos⟩]; exact hspec.1 ⟨0, hM.pos⟩
  let φ : M ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) M.center :=
    typeInEquivOfMatrixUnits hM.pos hV_spec.1 hV_ab
  have hφ_def : φ = typeInEquivCStarMatrixCenter hM := rfl
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM.pos)
  have hn0R : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM.pos)
  let τ : M →ₗ[ℂ] M.center :=
    { toFun := fun x ↦ ((n : ℂ)⁻¹) • ∑ i : Fin n, φ x i i
      map_add' := fun x y ↦ by
        rw [starAlgEquiv_map_add φ x y]
        simp_rw [CStarMatrix.add_apply, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, starAlgEquiv_map_smul φ c x]
        have hsum : (∑ i : Fin n, (c • φ x) i i) = c • ∑ i : Fin n, φ x i i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact CStarMatrix.smul_apply c (φ x) i i
        rw [hsum, smul_comm] }
  have hτ_pos : ∀ x : M, 0 ≤ x → 0 ≤ τ x := by
    intro x hx
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    have hdiag : ∀ i : Fin n, 0 ≤ φ (star y * y) i i := fun i ↦ by
      rw [starAlgEquiv_map_mul φ (star y) y, starAlgEquiv_map_star φ y, CStarMatrix.mul_apply]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [CStarMatrix.star_apply]
      exact star_mul_self_nonneg (φ y j i)
    have hsum : 0 ≤ ∑ i : Fin n, φ (star y * y) i i := Finset.sum_nonneg fun i _ ↦ hdiag i
    have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hsmul : ((n : ℂ)⁻¹) • ∑ i : Fin n, φ (star y * y) i i =
        ((n : ℝ)⁻¹ : ℝ) • ∑ i : Fin n, φ (star y * y) i i := by
      have hre : (((n : ℝ)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by push_cast; rfl
      rw [← hre]
      rfl
    change 0 ≤ ((n : ℂ)⁻¹) • ∑ i : Fin n, φ (star y * y) i i
    rw [hsmul]
    exact smul_nonneg hinv hsum
  refine ⟨τ, ?_⟩
  rw [isCenterValuedTrace_iff]
  refine ⟨?_, hτ_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((n : ℂ)⁻¹) • ∑ i : Fin n, φ 1 i i = 1
    rw [starAlgEquiv_map_one φ]
    have hsum1 : ∑ i : Fin n, (1 : CStarMatrix (Fin n) (Fin n) M.center) i i =
        (n : ℂ) • (1 : M.center) := by
      simp_rw [CStarMatrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ n (1 : M.center)]
    rw [hsum1, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  · intro x hx
    have hsum0 : ∑ i : Fin n, ∑ j : Fin n, star (φ x j i) * φ x j i = 0 := by
      have h1 : ((n : ℂ)⁻¹) • ∑ i : Fin n, φ (star x * x) i i = 0 := hx
      have h2 := congrArg (fun v : M.center ↦ (n : ℂ) • v) h1
      rw [smul_smul, mul_inv_cancel₀ hn0, one_smul, smul_zero] at h2
      rw [starAlgEquiv_map_mul φ (star x) x, starAlgEquiv_map_star φ x] at h2
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using h2
    have houter := sum_nonneg_eq_zero_iff
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ star_mul_self_nonneg (φ x j i)) hsum0
    have hentry : ∀ j i : Fin n, φ x j i = 0 := fun j i ↦ by
      have hinner := sum_nonneg_eq_zero_iff
        (fun k _ ↦ star_mul_self_nonneg (φ x k i)) (houter i (Finset.mem_univ i))
      have hsq : star (φ x j i) * φ x j i = 0 := hinner j (Finset.mem_univ j)
      have hnorm : ‖φ x j i‖ * ‖φ x j i‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, hsq, norm_zero]
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
    have h0 : φ x = 0 := CStarMatrix.ext fun i j ↦ hentry i j
    exact φ.injective (h0.trans (starAlgEquiv_map_zero φ).symm)
  · intro x y
    change ((n : ℂ)⁻¹) • ∑ i : Fin n, φ (x * y) i i =
      ((n : ℂ)⁻¹) • ∑ i : Fin n, φ (y * x) i i
    congr 1
    simp_rw [starAlgEquiv_map_mul φ, CStarMatrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm_center _ _
  · intro z x
    change ((n : ℂ)⁻¹) • ∑ i : Fin n, φ (⟨z.val, M.center_le z.property⟩ * x) i i =
      z * (((n : ℂ)⁻¹) • ∑ i : Fin n, φ x i i)
    have hdiag : ∀ i : Fin n, φ (⟨z.val, M.center_le z.property⟩ * x) i i = z * φ x i i :=
        fun i ↦ by
      rw [starAlgEquiv_map_mul φ ⟨z.val, M.center_le z.property⟩ x, hφ_def,
        typeInEquivCStarMatrixCenter_mem_center, CStarMatrix.mul_apply]
      simp [Matrix.diagonal_apply]
    simp_rw [hdiag, ← Finset.mul_sum, mul_smul_comm]
  · intro x
    change ‖((n : ℂ)⁻¹) • ∑ i : Fin n, φ x i i‖ ≤ ‖x‖
    have hphi_le : ‖φ x‖ ≤ ‖x‖ :=
      NonUnitalStarAlgHom.norm_apply_le φ.toStarAlgHom.toNonUnitalStarAlgHom x
    calc ‖((n : ℂ)⁻¹) • ∑ i : Fin n, φ x i i‖
        = ‖(n : ℂ)⁻¹‖ * ‖∑ i : Fin n, φ x i i‖ := norm_smul _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ x i i‖ := by
          rw [norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ‖x‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
          exact (CStarMatrix.norm_entry_le_norm (M := φ x)).trans hphi_le
      _ = ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn0R, one_mul]
  · intro x
    change ((n : ℂ)⁻¹) • ∑ i : Fin n, φ (star x) i i =
      star (((n : ℂ)⁻¹) • ∑ i : Fin n, φ x i i)
    rw [star_smul, star_sum]
    have hstar_inv : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
    rw [hstar_inv]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [starAlgEquiv_map_star φ x, CStarMatrix.star_apply]
  · intro S q₀ c hSne hSproj hSdir hq₀ hub hlub hbound
    obtain ⟨q₁, hq₁S⟩ := hSne
    have hq₁_nn : 0 ≤ τ q₁ := by
      have hp : q₁ = star q₁ * q₁ := by
        rw [(hSproj q₁ hq₁S).isSelfAdjoint.star_eq, (hSproj q₁ hq₁S).isIdempotentElem.eq]
      rw [hp]; exact hτ_pos (star q₁ * q₁) (star_mul_self_nonneg q₁)
    have hq₀_nn : 0 ≤ τ q₀ := by
      have hp : q₀ = star q₀ * q₀ := by rw [hq₀.isSelfAdjoint.star_eq, hq₀.isIdempotentElem.eq]
      rw [hp]; exact hτ_pos (star q₀ * q₀) (star_mul_self_nonneg q₀)
    have hc_sa : IsSelfAdjoint c := by
      have h1 : IsSelfAdjoint (c - τ q₁) :=
        IsSelfAdjoint.of_nonneg (sub_nonneg.mpr (hbound q₁ hq₁S))
      have h2 : IsSelfAdjoint (τ q₁) := IsSelfAdjoint.of_nonneg hq₁_nn
      simpa using h1.add h2
    have hsub_sa : IsSelfAdjoint (c - τ q₀) := hc_sa.sub (IsSelfAdjoint.of_nonneg hq₀_nn)
    rw [nonneg_center_le_iff_inner hsub_sa]
    intro ξ
    have hsup_eq : q₀ = projSupSet S := by
      have h1 : StarProjection.ProjLe q₀ (projSupSet S) :=
        hlub (projSupSet S) (isStarProjection_projSupSet S)
          fun q hqS ↦ projLe_projSupSet hqS (hSproj q hqS)
      have h2 : StarProjection.ProjLe (projSupSet S) q₀ :=
        projSupSet_projLe hSproj hq₀ hub
      exact h1.antisymm hq₀ (isStarProjection_projSupSet S) h2
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let i0 : Fin n := ⟨0, hM.pos⟩
    let eps0 : ℝ := δ / (2 * ((n : ℝ) + 1) * (‖ξ‖ + 1))
    have heps0 : 0 < eps0 := div_pos hδ (by positivity)
    have happrox_all : ∀ p : Fin n × Fin n, ∃ q' ∈ S, ∀ q ∈ S, StarProjection.ProjLe q' q →
        ‖((q₀ : H →L[ℂ] H) - (q : H →L[ℂ] H))
          (((V p.2 i0 * V i0 i0 * V i0 p.1 : M) : H →L[ℂ] H) ξ)‖ < eps0 := by
      intro p
      obtain ⟨q', hq'S, hq'⟩ := exists_proj_apply_dist_lt_of_directedOn ⟨q₁, hq₁S⟩ hSproj hSdir
        (((V p.2 i0 * V i0 i0 * V i0 p.1 : M) : H →L[ℂ] H) ξ) heps0
      refine ⟨q', hq'S, fun q hqS hqq' ↦ ?_⟩
      simpa [hsup_eq] using hq' q hqS hqq'
    choose q_of hq_of_mem hq_of_spec using happrox_all
    have hex_upper : ∀ s : Finset (Fin n × Fin n),
        ∃ qu ∈ S, ∀ p ∈ s, StarProjection.ProjLe (q_of p) qu := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨q₁, hq₁S, fun p hp ↦ absurd hp (Finset.notMem_empty _)⟩
      | @insert a s ha ih =>
        obtain ⟨qu1, hqu1S, hqu1⟩ := ih
        obtain ⟨qu, hquS, ha_le, hqu1_le⟩ := hSdir (q_of a) (hq_of_mem a) qu1 hqu1S
        refine ⟨qu, hquS, fun p hp ↦ ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact ha_le
        · exact (hqu1 p hps).trans hqu1_le
    obtain ⟨q, hqS, hq_ge⟩ := hex_upper Finset.univ
    have hτ_dist : ‖((τ q₀ - τ q : M.center) : H →L[ℂ] H) ξ‖ ≤ (n : ℝ) * eps0 := by
      let termOp : Fin n → Fin n → (H →L[ℂ] H) := fun k j ↦
        (V k i0 : H →L[ℂ] H) * ((V i0 i0 : H →L[ℂ] H) *
          ((V i0 j : H →L[ℂ] H) * ((q₀ - q : M) : H →L[ℂ] H) * (V j i0 : H →L[ℂ] H)) *
          (V i0 i0 : H →L[ℂ] H)) * (V i0 k : H →L[ℂ] H)
      have hcoe : ((τ q₀ - τ q : M.center) : H →L[ℂ] H) =
          (n : ℂ)⁻¹ • ∑ k : Fin n, ∑ j : Fin n, termOp k j := by
        have hτdiff : τ q₀ - τ q = τ (q₀ - q) := (map_sub τ q₀ q).symm
        rw [hτdiff]
        change (((n : ℂ)⁻¹ • ∑ j : Fin n, φ (q₀ - q) j j : M.center) : H →L[ℂ] H) = _
        have hsmul_coe : ((n : ℂ)⁻¹ • ∑ j : Fin n, φ (q₀ - q) j j : M.center).val =
            (n : ℂ)⁻¹ • ((∑ j : Fin n, φ (q₀ - q) j j : M.center) : H →L[ℂ] H) := rfl
        have hsum_coe : ((∑ j : Fin n, φ (q₀ - q) j j : M.center) : H →L[ℂ] H) =
            ∑ j : Fin n, ((φ (q₀ - q) j j : M.center) : H →L[ℂ] H) :=
          map_sum M.center.toSubalgebra.subtype _ Finset.univ
        rw [hsmul_coe, hsum_coe]
        congr 1
        exact typeInEquivOfMatrixUnits_symm_diag_coe hM.pos hV_spec.1 hV_ab (q₀ - q)
      rw [hcoe, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
        Finset.sum_apply, norm_smul, norm_inv, Complex.norm_natCast]
      have hterm_le : ∀ k : Fin n, ‖(∑ j : Fin n, termOp k j) ξ‖ ≤ (n : ℝ) * eps0 := by
        intro k
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine (norm_sum_le _ _).trans ?_
        have hsub : ∀ j : Fin n, ‖termOp k j ξ‖ ≤ eps0 := fun j ↦ by
          have hvec : termOp k j ξ =
              ((V k i0 * V i0 i0 * V i0 j : M) : H →L[ℂ] H)
                (((q₀ : H →L[ℂ] H) - (q : H →L[ℂ] H))
                  (((V j i0 * V i0 i0 * V i0 k : M) : H →L[ℂ] H) ξ)) := by
            rfl
          rw [hvec]
          calc ‖((V k i0 * V i0 i0 * V i0 j : M) : H →L[ℂ] H)
                (((q₀ : H →L[ℂ] H) - (q : H →L[ℂ] H))
                  (((V j i0 * V i0 i0 * V i0 k : M) : H →L[ℂ] H) ξ))‖
              ≤ ‖((V k i0 * V i0 i0 * V i0 j : M) : H →L[ℂ] H)‖ *
                  ‖((q₀ : H →L[ℂ] H) - (q : H →L[ℂ] H))
                    (((V j i0 * V i0 i0 * V i0 k : M) : H →L[ℂ] H) ξ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * eps0 := mul_le_mul (matrixUnit_triple_norm_le hM.pos hV_spec.1 k j)
                (hq_of_spec (k, j) q hqS (hq_ge (k, j) (Finset.mem_univ _))).le
                (norm_nonneg _) zero_le_one
            _ = eps0 := one_mul eps0
        calc ∑ j : Fin n, ‖termOp k j ξ‖
            ≤ ∑ _j : Fin n, eps0 := Finset.sum_le_sum fun j _ ↦ hsub j
          _ = (n : ℝ) * eps0 := by simp [nsmul_eq_mul]
      calc (n : ℝ)⁻¹ * ‖∑ k : Fin n, (∑ j : Fin n, termOp k j) ξ‖
          ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, ‖(∑ j : Fin n, termOp k j) ξ‖ := by
              gcongr; exact norm_sum_le _ _
        _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (n : ℝ) * eps0 := by
              gcongr with k; exact hterm_le k
        _ = (n : ℝ) * eps0 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← mul_assoc, inv_mul_cancel₀ hn0R, one_mul]
    have hq_le_c : (⟪ξ, ((τ q : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re ≤
        (⟪ξ, (c : H →L[ℂ] H) ξ⟫_ℂ).re := by
      have hqc_sa : IsSelfAdjoint (c - τ q) :=
        IsSelfAdjoint.of_nonneg (sub_nonneg.mpr (hbound q hqS))
      exact (nonneg_center_le_iff_inner hqc_sa).mp (hbound q hqS) ξ
    have hdiff_re : (⟪ξ, ((τ q₀ : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re -
        (⟪ξ, ((τ q : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re ≤ δ := by
      have hinner_diff : (⟪ξ, ((τ q₀ : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re -
          (⟪ξ, ((τ q : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re =
          (⟪ξ, ((τ q₀ - τ q : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re := by
        rw [← Complex.sub_re, ← inner_sub_right]; rfl
      have hre_norm : (⟪ξ, ((τ q₀ - τ q : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re ≤
          ‖⟪ξ, ((τ q₀ - τ q : M.center) : H →L[ℂ] H) ξ⟫_ℂ‖ := Complex.re_le_norm _
      have hcs : ‖⟪ξ, ((τ q₀ - τ q : M.center) : H →L[ℂ] H) ξ⟫_ℂ‖ ≤
          ‖ξ‖ * ‖((τ q₀ - τ q : M.center) : H →L[ℂ] H) ξ‖ := norm_inner_le_norm _ _
      have hmul : ‖ξ‖ * ‖((τ q₀ - τ q : M.center) : H →L[ℂ] H) ξ‖ ≤ ‖ξ‖ * ((n : ℝ) * eps0) :=
        mul_le_mul_of_nonneg_left hτ_dist (norm_nonneg _)
      have hnum : ‖ξ‖ * (n : ℝ) ≤ 2 * ((n : ℝ) + 1) * (‖ξ‖ + 1) := by
        have h1 : (n : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        have h2 : ‖ξ‖ ≤ ‖ξ‖ + 1 := le_add_of_nonneg_right zero_le_one
        have h3 : ‖ξ‖ * (n : ℝ) ≤ (‖ξ‖ + 1) * ((n : ℝ) + 1) :=
          mul_le_mul h2 h1 (Nat.cast_nonneg n) (by positivity)
        have h4 : (‖ξ‖ + 1) * ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) * (‖ξ‖ + 1) := by
          have hpos : 0 ≤ ((n : ℝ) + 1) * (‖ξ‖ + 1) := by positivity
          calc (‖ξ‖ + 1) * ((n : ℝ) + 1)
              = 1 * (((n : ℝ) + 1) * (‖ξ‖ + 1)) := by ring
            _ ≤ 2 * (((n : ℝ) + 1) * (‖ξ‖ + 1)) := by
                exact mul_le_mul_of_nonneg_right one_le_two hpos
            _ = 2 * ((n : ℝ) + 1) * (‖ξ‖ + 1) := by ring
        exact h3.trans h4
      have hdiv : ‖ξ‖ * ((n : ℝ) * eps0) ≤ δ := by
        have hden : 0 < 2 * ((n : ℝ) + 1) * (‖ξ‖ + 1) := by positivity
        have hle1 : (‖ξ‖ * (n : ℝ)) / (2 * ((n : ℝ) + 1) * (‖ξ‖ + 1)) ≤ 1 :=
          (div_le_one hden).mpr hnum
        calc ‖ξ‖ * ((n : ℝ) * eps0)
            = (‖ξ‖ * (n : ℝ)) / (2 * ((n : ℝ) + 1) * (‖ξ‖ + 1)) * δ := by
                dsimp only [eps0]; ring
          _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ.le
          _ = δ := one_mul δ
      exact hinner_diff.symm ▸ (hre_norm.trans (hcs.trans (hmul.trans hdiv)))
    calc (⟪ξ, ((τ q₀ : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re
        = (⟪ξ, ((τ q : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re +
          ((⟪ξ, ((τ q₀ : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re -
           (⟪ξ, ((τ q : M.center) : H →L[ℂ] H) ξ⟫_ℂ).re) := (add_sub_cancel _ _).symm
      _ ≤ (⟪ξ, (c : H →L[ℂ] H) ξ⟫_ℂ).re + δ := add_le_add hq_le_c hdiff_re

/-- Every Type $\mathrm{I}_n$ von Neumann algebra is finite. -/
theorem IsTypeIn.isFinite {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n) :
  (PaperLib.Analysis.VonNeumannAlgebra.IsFinite M) := by
  obtain ⟨τ, hτ⟩ := hM.exists_isCenterValuedTrace
  exact hτ.isFinite

/-- Every properly infinite von Neumann algebra has no finite Type $\mathrm{I}$ direct summand. -/
theorem IsProperlyInfinite.hasNoTypeIFiniteSummand {M : VonNeumannAlgebra H}
    (hM : M.IsProperlyInfinite) : M.HasNoTypeIFiniteSummand := by
  rw [hasNoTypeIFiniteSummand_iff]
  intro z hz hz0 n hIn
  have hfin := hIn.isFinite
  have hinf := hM.isInfiniteProjection_of_central hz hz0
  let emb := cornerEmbed M z.property (isStarProjection_coe hz.isStarProjection)
  have hemb_one : emb 1 = z :=
    Subtype.ext (liftCornerOp_one (isStarProjection_coe hz.isStarProjection))
  obtain ⟨_, q, hq, hqz, heq, hne⟩ := StarProjection.isInfiniteProjection_iff_exists.mp hinf
  let qC : cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection) :=
    ⟨compressOp z.val q.val,
      compressOp_mem_cornerVonNeumannAlgebra z.property
          (isStarProjection_coe hz.isStarProjection) q.property⟩
  have hqC_emb : emb qC = q := Subtype.ext <| by
    change liftCornerOp z.val (compressOp z.val q.val) = q.val
    rw [liftCornerOp_compressOp (isStarProjection_coe hz.isStarProjection)]
    have hqz' : q * z = q := StarProjection.projLe_iff.mp hqz
    have hzq' : z * q = q := hqz.mul_eq_right hq hz.isStarProjection
    calc z.val * q.val * z.val = (z * q * z).val := rfl
      _ = q.val := by rw [hzq', hqz']
  have hemb_mul : ∀ a b, emb (a * b) = emb a * emb b := fun a b ↦ emb.map_mul' a b
  have hemb_star : ∀ a, emb (star a) = star (emb a) := fun a ↦ emb.map_star' a
  have hqC_proj : IsStarProjection qC := by
    refine ⟨?_, ?_⟩
    · apply cornerEmbed_injective M z.property (isStarProjection_coe hz.isStarProjection)
      rw [hemb_mul, hqC_emb, hq.isIdempotentElem.eq]
    · apply cornerEmbed_injective M z.property (isStarProjection_coe hz.isStarProjection)
      rw [hemb_star, hqC_emb, hq.isSelfAdjoint.star_eq]
  have heqC : StarProjection.MurrayVonNeumannEquiv (1 : cornerVonNeumannAlgebra M z.property
      (isStarProjection_coe hz.isStarProjection)) qC := by
    let v : M := heq.normalizedWitness
    let vC : cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection) :=
      ⟨compressOp z.val v.val,
        compressOp_mem_cornerVonNeumannAlgebra z.property
          (isStarProjection_coe hz.isStarProjection) v.property⟩
    have hvC_emb : emb vC = v := Subtype.ext <| by
      change liftCornerOp z.val (compressOp z.val v.val) = v.val
      rw [liftCornerOp_compressOp (isStarProjection_coe hz.isStarProjection)]
      have hvr : v * z = v := heq.normalizedWitness_mul_right hz.isStarProjection
      have hvq : q * v = v := heq.left_mul_normalizedWitness hq
      have hzq : z * q = q := hqz.mul_eq_right hq hz.isStarProjection
      have hzv : z * v = v := by rw [← hvq, ← mul_assoc, hzq]
      calc z.val * v.val * z.val = (z * v * z).val := rfl
        _ = v.val := by rw [hzv, hvr]
    refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨vC, ?_, ?_⟩
    · apply cornerEmbed_injective M z.property (isStarProjection_coe hz.isStarProjection)
      rw [hemb_mul, hemb_star, hvC_emb, hemb_one]
      exact heq.star_normalizedWitness_mul_self hz.isStarProjection hq
    · apply cornerEmbed_injective M z.property (isStarProjection_coe hz.isStarProjection)
      rw [hemb_mul, hemb_star, hvC_emb, hqC_emb]
      exact heq.normalizedWitness_mul_star_self hz.isStarProjection hq
  have h1 : qC = 1 :=
    (isFinite_iff.mp hfin).eq_of_projLe_of_equiv hqC_proj
      (by rw [StarProjection.projLe_iff, mul_one]) heqC
  exact hne (by rw [← hqC_emb, h1, hemb_one])

end MatrixUnits

end

end VonNeumannAlgebra
