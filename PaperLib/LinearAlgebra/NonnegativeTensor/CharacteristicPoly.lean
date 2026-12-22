module

public import PaperLib.LinearAlgebra.NonnegativeTensor.ShaoConjugation
public import PaperLib.LinearAlgebra.NonnegativeTensor.ZEigenvalue
public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.LinearInvariance
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# Hypermatrix Determinants, Characteristic Polynomials, and E-Characteristic Polynomials

Develops Macaulay-resultant-based hypermatrix determinants (`Hypermatrix.resultantDet`),
Qi–Cooper–Dutle characteristic polynomials (`Hypermatrix.charPoly`), algebraic E-eigenpairs and
E-eigenvalues (`Hypermatrix.IsEEigenpair`, `Hypermatrix.IsEEigenvalue`), and Qi's E-characteristic
polynomials (`Hypermatrix.eCharPoly`) over arbitrary commutative rings and finite index types under
standard Lean axioms.

## Main declarations

* `Hypermatrix.resultantDet`, `Hypermatrix.resultantDet_eq_multivariateResultant`,
  `Hypermatrix.map_resultantDet`, `Hypermatrix.resultantDet_pushforward`,
  `Hypermatrix.resultantDet_unitTensor`, `Hypermatrix.resultantDet_smul`,
  `Hypermatrix.resultantDet_ofMatrix`, `Hypermatrix.resultantDet_shaoConj`,
  `Hypermatrix.resultantDet_eq_zero_iff_exists_nonzero_contract_eq_zero`: order-`r` (`2 ≤ r`,
  `[Nonempty V]`) hypermatrix determinant via `PaperLib.MvPolynomial.multivariateResultant`,
  coinciding with `Matrix.det` at `r = 2`, vanishing iff `contract A x = 0` has a nonzero solution
  over `[IsAlgClosed K]`, and transforming under `shaoConj Q` by
  `Q.det ^ (r * (r - 1) ^ (Fintype.card V - 1))`.
* `Hypermatrix.charPoly`, `Hypermatrix.map_charPoly`, `Hypermatrix.charPoly_pushforward`,
  `Hypermatrix.charPoly_ofMatrix`, `Hypermatrix.eval_charPoly`,
  `Hypermatrix.isEigenvalue_iff_isRoot_charPoly`, `Hypermatrix.IsEigenvalue.isRoot_charPoly`,
  `Hypermatrix.charPoly_shaoConj`: tensor characteristic polynomial
  `resultantDet (X • unitTensor - C A)` whose roots over `[IsAlgClosed K]` are the H-eigenvalues of
  `A`, invariant under `pushforward` and orthogonal conjugations fixing `unitTensor r V`.
* `Hypermatrix.IsEEigenpair`, `Hypermatrix.IsEEigenvalue`,
  `Hypermatrix.isEEigenpair_real_iff_isZ2Eigenpair`, `Hypermatrix.IsEEigenpair.shaoConj`,
  `Hypermatrix.IsEEigenpair.of_shaoConj`, `Hypermatrix.isEEigenvalue_shaoConj_iff`: Qi's algebraic
  E-eigenpairs (`x ⬝ᵥ x = 1 ∧ contract A x = μ • x`) and E-eigenvalues over commutative semirings,
  identifying over `ℝ` with `IsZ2Eigenpair` and invariant under orthogonal Shao conjugation
  `Q * Qᵀ = 1` over commutative rings.
* `Hypermatrix.eCharPoly`, `Hypermatrix.eCharPoly_eq_even`, `Hypermatrix.eCharPoly_eq_odd`,
  `Hypermatrix.map_eCharPoly`, `Hypermatrix.eCharPoly_pushforward`,
  `Hypermatrix.eCharPoly_shaoConj`, `Hypermatrix.isRoot_eCharPoly_of_dotProduct_eq_one`,
  `Hypermatrix.IsEEigenvalue.isRoot_eCharPoly`, `Hypermatrix.eCharPoly_ofMatrix`,
  `Hypermatrix.eCharPoly_two_eq_neg_one_pow_mul_charPoly`,
  `Hypermatrix.exists_eCharPoly_ne_charPoly_matrix_odd`,
  `Hypermatrix.eCharPoly_givens_unitTensor_three_eq`: Qi's even-order and odd-order
  E-characteristic polynomial, invariant under arbitrary orthogonal conjugations `Q * Qᵀ = 1`,
  vanishing at E-eigenvalues over fields, and satisfying
  `eCharPoly = C ((-1) ^ Fintype.card V) * charPoly` at order `r = 2`.

## References

* Aida Abiad, Antonina P. Khramova, *Constructing cospectral hypergraphs*, arXiv:2211.06087
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Hypermatrix

/-! ### 1. Private auxiliary lemmas -/

section PrivateHelpers

private lemma multivariateResultant_cast_fin {n₁ n₂ : ℕ} (h : n₁ = n₂) (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ} (hd₁ : ∀ i, 1 ≤ d₁ i)
    (hd₂ : ∀ i, 1 ≤ d₂ i) (hd_eq : ∀ i : Fin n₁, d₁ i = d₂ (Fin.castOrderIso h i))
    {R : Type*} [CommRing R] (F₁ : Fin n₁ → MvPolynomial (Fin n₁) R)
    (F₂ : Fin n₂ → MvPolynomial (Fin n₂) R)
    (hF : ∀ i : Fin n₁,
      MvPolynomial.rename (Fin.castOrderIso h).toEquiv (F₁ i) = F₂ (Fin.castOrderIso h i)) :
    PaperLib.MvPolynomial.multivariateResultant hn₁ hd₁ F₁ =
      PaperLib.MvPolynomial.multivariateResultant hn₂ hd₂ F₂ := by
  subst h
  have hd_fun : d₁ = d₂ := funext hd_eq
  subst hd_fun
  have hF_fun : F₁ = F₂ := funext fun i ↦ by simpa using hF i
  subst hF_fun
  rfl

private lemma linearSubst_sum_sq_eq {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (hM : Mᵀ * M = 1) :
    MvPolynomial.linearSubst M
      (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ 2) =
      ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) ^ 2 := by
  simp only [map_sum, sq, map_mul, MvPolynomial.linearSubst_X]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin n,
      (∑ j : Fin n, ∑ b : Fin n,
        (MvPolynomial.C (M j a) * MvPolynomial.X a) *
          (MvPolynomial.C (M j b) * MvPolynomial.X b)) =
        MvPolynomial.X a * MvPolynomial.X a := fun a ↦ by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · have h1 : (∑ j : Fin n, M j a * M j a) = 1 := by
        have := congrArg (fun N : Matrix (Fin n) (Fin n) R ↦ N a a) hM
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      calc (∑ j : Fin n,
            (MvPolynomial.C (M j a) * MvPolynomial.X a) *
              (MvPolynomial.C (M j a) * MvPolynomial.X a))
          = MvPolynomial.C (∑ j : Fin n, M j a * M j a) *
              (MvPolynomial.X a * MvPolynomial.X a) := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul]; ring
        _ = MvPolynomial.X a * MvPolynomial.X a := by rw [h1, map_one, one_mul]
    · intro b _ hba
      have h0 : (∑ j : Fin n, M j a * M j b) = 0 := by
        have := congrArg (fun N : Matrix (Fin n) (Fin n) R ↦ N a b) hM
        simpa [Matrix.mul_apply, Matrix.one_apply, Ne.symm hba] using this
      calc (∑ j : Fin n,
            (MvPolynomial.C (M j a) * MvPolynomial.X a) *
              (MvPolynomial.C (M j b) * MvPolynomial.X b))
          = MvPolynomial.C (∑ j : Fin n, M j a * M j b) *
              (MvPolynomial.X a * MvPolynomial.X b) := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul]; ring
        _ = 0 := by rw [h0, map_zero, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ a) habs
  exact Finset.sum_congr rfl fun a _ ↦ hinner a

private lemma sum_C_mul_linearSubst_X_eq {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) (hAB : A * B = 1) (i : Fin n) :
    ∑ a : Fin n, MvPolynomial.C (A i a) * MvPolynomial.linearSubst B (MvPolynomial.X a) =
      MvPolynomial.X i := by
  have hsum :
      MvPolynomial.linearSubst B (MvPolynomial.linearSubst A (MvPolynomial.X i)) =
        ∑ a : Fin n, MvPolynomial.C (A i a) * MvPolynomial.linearSubst B (MvPolynomial.X a) := by
    rw [MvPolynomial.linearSubst_X, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [← hsum, ← MvPolynomial.linearSubst_mul_apply, hAB, MvPolynomial.linearSubst_one,
    AlgHom.id_apply]

private lemma reindex_matrix_mul {n : ℕ} {V R : Type*} [Fintype V] [CommRing R]
    (e : V ≃ Fin n) (P Q : Matrix V V R) :
    Matrix.reindex e e (P * Q) = Matrix.reindex e e P * Matrix.reindex e e Q := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm _).symm

private lemma reindex_matrix_transpose {n : ℕ} {V R : Type*} (e : V ≃ Fin n) (Q : Matrix V V R) :
    Matrix.reindex e e Qᵀ = (Matrix.reindex e e Q)ᵀ := by
  ext a b; rfl

private lemma reindex_matrix_one {n : ℕ} {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (e : V ≃ Fin n) : Matrix.reindex e e (1 : Matrix V V R) = 1 := by
  ext a b; simp [Matrix.one_apply, e.symm.injective.eq_iff]

private lemma det_sq_eq_one_of_mul_transpose_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : M * Mᵀ = 1) : M.det ^ 2 = 1 := by
  calc M.det ^ 2 = M.det * M.det := sq _
    _ = M.det * Mᵀ.det := by rw [Matrix.det_transpose]
    _ = (M * Mᵀ).det := (Matrix.det_mul M Mᵀ).symm
    _ = 1 := by rw [hM, Matrix.det_one]

private lemma pow_even_eq_one_of_sq_eq_one {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = 1)
    {m : ℕ} (hm : Even m) : a ^ m = 1 := by
  obtain ⟨t, rfl⟩ := hm
  rw [← two_mul, pow_mul, ha, one_pow]

private lemma dotProduct_mulVec_self_of_transpose_mul_eq_one {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] {M : Matrix V V R} (hM : Mᵀ * M = 1) (v : V → R) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v := by
  have hvec : (M *ᵥ v) ᵥ* M = Mᵀ *ᵥ (M *ᵥ v) := by
    conv_lhs => rw [← Matrix.transpose_transpose M]
    exact Matrix.vecMul_transpose Mᵀ (M *ᵥ v)
  rw [Matrix.dotProduct_mulVec, hvec, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]

end PrivateHelpers

/-! ### 2. Hypermatrix determinant and characteristic polynomial -/

section DetAndCharPoly

/-- Canonical Macaulay-resultant hypermatrix determinant `det(𝒜)` for order `r ≥ 2` on a
nonempty finite index type `V`, defined as `multivariateResultant` of `contractPoly e A`. -/
noncomputable def resultantDet {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [CommRing R]
    (hr : 2 ≤ r) (A : Hypermatrix r V R) : R :=
  PaperLib.MvPolynomial.multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos)
    (d := fun _ ↦ r - 1) (fun _ ↦ by omega) (contractPoly (Fintype.equivFin V) A)

/-- Definitional unfolding of `Hypermatrix.resultantDet`. -/
theorem resultantDet_def {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [CommRing R]
    (hr : 2 ≤ r) (A : Hypermatrix r V R) :
    A.resultantDet hr =
      PaperLib.MvPolynomial.multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos)
        (d := fun _ ↦ r - 1) (fun _ ↦ by omega) (contractPoly (Fintype.equivFin V) A) := by rfl

/-- Coordinate-free evaluation of `Hypermatrix.resultantDet` via any bijection
`e : V ≃ Fin n`. -/
theorem resultantDet_eq_multivariateResultant {r n : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) {V R : Type*}
    [Fintype V] [Nonempty V] [CommRing R] (e : V ≃ Fin n) (A : Hypermatrix r V R) :
    A.resultantDet hr = PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ r - 1)
      (fun _ ↦ by omega) (contractPoly e A) := by
  have hcard : Fintype.card V = n := (Fintype.card_eq.mpr ⟨e⟩).trans (Fintype.card_fin n)
  let e₀ := Fintype.equivFin V
  let e' : V ≃ Fin (Fintype.card V) := e.trans (Fin.castOrderIso hcard.symm).toEquiv
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e₀.symm.trans e'
  have hperm :
      PaperLib.MvPolynomial.multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos)
          (d := fun _ ↦ r - 1) (fun _ ↦ by omega) (contractPoly e₀ A) =
        PaperLib.MvPolynomial.multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos)
          (d := fun _ ↦ r - 1) (fun _ ↦ by omega) (contractPoly e' A) := by
    have hfun : contractPoly e₀ A = fun i ↦ MvPolynomial.rename σ.symm (contractPoly e' A (σ i)) :=
      funext fun i ↦ (contractPoly_equiv e' e₀ A i).symm
    rw [hfun]
    exact PaperLib.MvPolynomial.multivariateResultant_perm (Nat.succ_le_of_lt Fintype.card_pos)
      (d := fun _ ↦ r - 1) (fun _ ↦ by omega) σ (contractPoly e' A)
  rw [resultantDet_def, hperm]
  refine multivariateResultant_cast_fin hcard (Nat.succ_le_of_lt Fintype.card_pos) hn
    (d₁ := fun _ ↦ r - 1) (d₂ := fun _ ↦ r - 1) (fun _ ↦ by omega) (fun _ ↦ by omega)
    (fun _ ↦ rfl) _ _ fun i ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
  simp only [contractPoly_apply_succ, map_sum, map_mul, MvPolynomial.rename_C, map_prod,
    MvPolynomial.rename_X, e']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsymm : (e.trans (Fin.castOrderIso hcard.symm).toEquiv).symm i =
      e.symm ((Fin.castOrderIso hcard) i) := by simp
  rw [hsymm]
  refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  simp

/-- Base-change functoriality of `Hypermatrix.resultantDet` along any ring homomorphism
`f : R →+* S`. -/
theorem map_resultantDet {r : ℕ} {V R S : Type*} [Fintype V] [Nonempty V] [CommRing R]
    [CommRing S] (hr : 2 ≤ r) (f : R →+* S) (A : Hypermatrix r V R) :
    f (A.resultantDet hr) = resultantDet hr (fun m ↦ f (A m)) := by
  rw [resultantDet_def, resultantDet_def, PaperLib.MvPolynomial.map_multivariateResultant]
  congr 1; funext i; exact map_contractPoly f (Fintype.equivFin V) A i

/-- `Hypermatrix.resultantDet` is invariant under vertex bijection pushforward
`A.pushforward e`. -/
theorem resultantDet_pushforward {r : ℕ} {V W R : Type*} [Fintype V] [Nonempty V] [Fintype W]
    [Nonempty W] [CommRing R] (hr : 2 ≤ r) (e : V ≃ W) (A : Hypermatrix r V R) :
    (A.pushforward e).resultantDet hr = A.resultantDet hr := by
  let eW := Fintype.equivFin W
  rw [resultantDet_eq_multivariateResultant
      (Nat.succ_le_of_lt (Fintype.card_pos (α := W))) hr eW,
    resultantDet_eq_multivariateResultant
      (Nat.succ_le_of_lt (Fintype.card_pos (α := W))) hr (e.trans eW)]
  congr 1; funext i; exact contractPoly_pushforward e eW A i

/-- The Macaulay-resultant determinant of the unit hypermatrix `unitTensor r V` equals `1`. -/
@[simp] theorem resultantDet_unitTensor {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [CommRing R] (hr : 2 ≤ r) :
    resultantDet hr (unitTensor r V : Hypermatrix r V R) = 1 := by
  let e := Fintype.equivFin V
  rw [resultantDet_eq_multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos) hr e]
  rw [show contractPoly e (unitTensor r V : Hypermatrix r V R) =
      fun i ↦ MvPolynomial.X i ^ (r - 1) from
    funext fun i ↦ contractPoly_unitTensor (by omega) e i]
  exact PaperLib.MvPolynomial.multivariateResultant_X_pow _ _ R

/-- Scalar homogeneity of `Hypermatrix.resultantDet`:
`resultantDet (c • A) = c ^ (Fintype.card V * (r - 1) ^ (Fintype.card V - 1)) * resultantDet A`.
-/
theorem resultantDet_smul {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [CommRing R]
    (hr : 2 ≤ r) (c : R) (A : Hypermatrix r V R) :
    (c • A).resultantDet hr =
      c ^ (Fintype.card V * (r - 1) ^ (Fintype.card V - 1)) * A.resultantDet hr := by
  let n := Fintype.card V
  let e := Fintype.equivFin V
  have hn : 1 ≤ n := Nat.succ_le_of_lt Fintype.card_pos
  rw [resultantDet_eq_multivariateResultant hn hr e,
    resultantDet_eq_multivariateResultant hn hr e]
  rw [show contractPoly e (c • A) = fun i ↦ MvPolynomial.C c * contractPoly e A i from
    funext fun i ↦ contractPoly_smul e c A i]
  rw [PaperLib.MvPolynomial.multivariateResultant_smul hn (fun _ ↦ by omega) (fun _ ↦ c)]
  congr 1
  have hprod : (∏ i : Fin n, c ^ (∏ _j ∈ Finset.univ.erase i, (r - 1))) =
      ∏ _i : Fin n, c ^ ((r - 1) ^ (n - 1)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- At order `r = 2`, `Hypermatrix.resultantDet` of `ofMatrix M` equals `Matrix.det M`. -/
@[simp] theorem resultantDet_ofMatrix {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) :
    resultantDet (by decide : 2 ≤ 2) (ofMatrix M) = M.det := by
  let e := Fintype.equivFin V
  rw [resultantDet_eq_multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos) (by decide) e]
  rw [show contractPoly e (ofMatrix M) = (Matrix.reindex e e M).toMvPolynomial from
    funext fun i ↦ contractPoly_ofMatrix e M i]
  rw [PaperLib.MvPolynomial.multivariateResultant_toMvPolynomial_eq_det]
  exact Matrix.det_reindex_self e M

/-- Transformation of `Hypermatrix.resultantDet` under Shao conjugation:
`resultantDet (shaoConj Q A) = Q.det ^ (r * (r - 1) ^ (Fintype.card V - 1)) * resultantDet A`.
-/
theorem resultantDet_shaoConj {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (hr : 2 ≤ r) (Q : Matrix V V R) (A : Hypermatrix r V R) :
    (shaoConj Q A).resultantDet hr =
      Q.det ^ (r * (r - 1) ^ (Fintype.card V - 1)) * A.resultantDet hr := by
  let n := Fintype.card V
  let e := Fintype.equivFin V
  have hn : 1 ≤ n := Nat.succ_le_of_lt Fintype.card_pos
  let Q_e : Matrix (Fin n) (Fin n) R := Matrix.reindex e e Q
  rw [resultantDet_eq_multivariateResultant hn hr e,
    resultantDet_eq_multivariateResultant hn hr e]
  rw [show contractPoly e (shaoConj Q A) =
      fun i ↦ ∑ a : Fin n, MvPolynomial.C (Q_e i a) *
        MvPolynomial.linearSubst Q_eᵀ (contractPoly e A a) from
    funext fun i ↦ contractPoly_shaoConj (by omega) e Q A i]
  rw [PaperLib.MvPolynomial.multivariateResultant_comp_linearForms_left hn (by omega) Q_e,
    PaperLib.MvPolynomial.multivariateResultant_linearSubst hn (fun _ ↦ by omega) Q_eᵀ,
    Matrix.det_transpose, ← mul_assoc, ← pow_add]
  congr 1
  have hQ_det : Q_e.det = Q.det := Matrix.det_reindex_self e Q
  rw [hQ_det]
  congr 1
  have hpow : (r - 1) ^ (n - 1) + ∏ _j : Fin n, (r - 1) = r * (r - 1) ^ (n - 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hexp : (r - 1) ^ n = (r - 1) ^ (n - 1) * (r - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm, pow_succ]
    rw [hexp]
    calc (r - 1) ^ (n - 1) + (r - 1) ^ (n - 1) * (r - 1)
        = (r - 1) ^ (n - 1) * (1 + (r - 1)) := by ring
      _ = r * (r - 1) ^ (n - 1) := by rw [Nat.add_sub_of_le (by omega : 1 ≤ r), mul_comm]
  exact hpow

/-- Over any algebraically closed field `K`, `A.resultantDet hr = 0` iff `contract A x = 0` admits
a nonzero solution `x : V → K`. -/
theorem resultantDet_eq_zero_iff_exists_nonzero_contract_eq_zero {r : ℕ} {V K : Type*}
    [Fintype V] [Nonempty V] [Field K] [IsAlgClosed K] (hr : 2 ≤ r) (A : Hypermatrix r V K) :
    A.resultantDet hr = 0 ↔ ∃ x : V → K, x ≠ 0 ∧ contract A x = 0 := by
  let e := Fintype.equivFin V
  have hn : 1 ≤ Fintype.card V := Nat.succ_le_of_lt Fintype.card_pos
  rw [resultantDet_eq_multivariateResultant hn hr e,
    PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff hn (fun _ ↦ by omega)
      (fun i ↦ isHomogeneous_contractPoly (by omega) e A i)]
  constructor
  · rintro ⟨y, hy_ne, hy_root⟩
    refine ⟨y ∘ e, fun h0 ↦ hy_ne (funext fun i ↦ by simpa using congrFun h0 (e.symm i)), ?_⟩
    funext v
    have hi := hy_root (e v)
    rw [eval_contractPoly (by omega)] at hi
    simpa using hi
  · rintro ⟨x, hx_ne, hx_root⟩
    refine ⟨x ∘ e.symm, fun h0 ↦ hx_ne (funext fun v ↦ by simpa using congrFun h0 (e v)),
      fun i ↦ ?_⟩
    rw [eval_contractPoly (by omega), show (x ∘ e.symm) ∘ e = x from funext fun _ ↦ by simp,
      hx_root]
    rfl

/-- Qi–Cooper–Dutle characteristic polynomial `Φ_𝒜(λ) = resultantDet (λ ℐ - 𝒜)` of an order-`r`
hypermatrix (`2 ≤ r`, `[Nonempty V]`). -/
noncomputable def charPoly {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (hr : 2 ≤ r) (A : Hypermatrix r V R) : Polynomial R :=
  resultantDet hr
    ((Polynomial.X : Polynomial R) • (unitTensor r V : Hypermatrix r V (Polynomial R)) -
      fun m ↦ Polynomial.C (A m))

/-- Definitional unfolding of `Hypermatrix.charPoly`. -/
theorem charPoly_def {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (hr : 2 ≤ r) (A : Hypermatrix r V R) :
    A.charPoly hr =
      resultantDet hr
        ((Polynomial.X : Polynomial R) • (unitTensor r V : Hypermatrix r V (Polynomial R)) -
          fun m ↦ Polynomial.C (A m)) := by rfl

/-- Base-change functoriality of `Hypermatrix.charPoly` along any ring homomorphism `f : R →+* S`.
-/
theorem map_charPoly {r : ℕ} {V R S : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] [CommRing S] (hr : 2 ≤ r) (f : R →+* S) (A : Hypermatrix r V R) :
    (A.charPoly hr).map f = charPoly hr (fun m ↦ f (A m)) := by
  rw [show (A.charPoly hr).map f = Polynomial.mapRingHom f (A.charPoly hr) from rfl,
    charPoly_def, charPoly_def, map_resultantDet hr (Polynomial.mapRingHom f)]
  congr 1
  funext m
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Polynomial.coe_mapRingHom,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
  congr 1
  rw [unitTensor_apply_of_pos (by omega), unitTensor_apply_of_pos (by omega)]
  split_ifs <;> simp

/-- `Hypermatrix.charPoly` is invariant under vertex bijection pushforward `A.pushforward e`. -/
theorem charPoly_pushforward {r : ℕ} {V W R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype W] [Nonempty W] [DecidableEq W] [CommRing R] (hr : 2 ≤ r) (e : V ≃ W)
    (A : Hypermatrix r V R) : (A.pushforward e).charPoly hr = A.charPoly hr := by
  rw [charPoly_def, charPoly_def, ← resultantDet_pushforward hr e]
  congr 1
  funext m
  simp only [pushforward_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [unitTensor_apply_of_pos (by omega), unitTensor_apply_of_pos (by omega)]
  simp

/-- At order `r = 2`, `charPoly` of `ofMatrix M` coincides with `Matrix.charpoly M`. -/
@[simp] theorem charPoly_ofMatrix {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) :
    (ofMatrix M).charPoly (by decide : 2 ≤ 2) = M.charpoly := by
  rw [charPoly_def, Matrix.charpoly, ← resultantDet_ofMatrix (Matrix.charmatrix M)]
  congr 1
  funext m
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    unitTensor_apply_of_pos (by decide : 0 < 2), ofMatrix_apply, Matrix.charmatrix_apply,
    mul_ite, mul_one, mul_zero]
  have hiff : (∀ j : Fin 2, m j = m ⟨0, by decide⟩) ↔ m 0 = m 1 := by
    constructor
    · intro h; exact (h 1).symm
    · intro h j; fin_cases j <;> simp [h]
  split_ifs <;> simp_all

/-- Evaluating `A.charPoly hr` at `μ : R` computes
`resultantDet hr (μ • unitTensor r V - A)`. -/
theorem eval_charPoly {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (hr : 2 ≤ r) (A : Hypermatrix r V R) (μ : R) :
    (A.charPoly hr).eval μ =
      resultantDet hr (μ • (unitTensor r V : Hypermatrix r V R) - A) := by
  rw [charPoly_def, ← Polynomial.coe_evalRingHom,
    map_resultantDet hr (Polynomial.evalRingHom μ)]
  congr 1; funext m
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  rw [unitTensor_apply_of_pos (by omega), unitTensor_apply_of_pos (by omega)]
  split_ifs <;> simp

/-- Over an algebraically closed field `K`, `μ` is an H-eigenvalue of `A` iff `μ` is a root of
`A.charPoly hr`. -/
theorem isEigenvalue_iff_isRoot_charPoly {r : ℕ} {V K : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [Field K] [IsAlgClosed K] (hr : 2 ≤ r) (A : Hypermatrix r V K) (μ : K) :
    A.IsEigenvalue μ ↔ (A.charPoly hr).IsRoot μ := by
  rw [Polynomial.IsRoot, eval_charPoly hr A μ,
    resultantDet_eq_zero_iff_exists_nonzero_contract_eq_zero hr, isEigenvalue_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [contract_sub, contract_smul_left]
  have hunit : contract (unitTensor r V : Hypermatrix r V K) x = powVec (r - 1) x := by
    funext i; exact contract_unitTensor_apply (by omega) x i
  rw [hunit, sub_eq_zero, eq_comm]

/-- Every H-eigenvalue of `A` over a field `K` is a root of `A.charPoly hr`. -/
theorem IsEigenvalue.isRoot_charPoly {r : ℕ} {V K : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Field K] {hr : 2 ≤ r} {A : Hypermatrix r V K} {μ : K} (hμ : A.IsEigenvalue μ) :
    (A.charPoly hr).IsRoot μ := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  have hinj : Function.Injective ι := ι.injective
  have heval : ι ((A.charPoly hr).eval μ) = ((A.charPoly hr).map ι).eval (ι μ) := by
    simp [Polynomial.eval_map]
  rw [Polynomial.IsRoot, ← hinj.eq_iff, map_zero, heval, map_charPoly]
  rw [← Polynomial.IsRoot, ← isEigenvalue_iff_isRoot_charPoly]
  rw [isEigenvalue_iff] at hμ ⊢
  obtain ⟨x, hx_ne, hx_eq⟩ := hμ
  refine ⟨fun v ↦ ι (x v), fun h0 ↦ hx_ne (funext fun v ↦ hinj (by simpa using congrFun h0 v)),
    funext fun i ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
  have hi := congrArg ι (congrFun hx_eq i)
  simpa [contract_apply_succ, powVec_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    map_prod, map_pow] using hi

/-- If `Q * Qᵀ = 1` and `shaoConj Q (unitTensor r V) = unitTensor r V`, then `shaoConj Q A` has
the same characteristic polynomial as `A`. -/
theorem charPoly_shaoConj {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (hr : 2 ≤ r) {Q : Matrix V V R} (hQ : Q * Qᵀ = 1)
    (hI : shaoConj Q (unitTensor r V : Hypermatrix r V R) = unitTensor r V)
    (A : Hypermatrix r V R) : (shaoConj Q A).charPoly hr = A.charPoly hr := by
  let n := Fintype.card V
  let e := Fintype.equivFin V
  let Q_P : Matrix V V (Polynomial R) := Q.map Polynomial.C
  have hshao :
      ((Polynomial.X : Polynomial R) • (unitTensor r V : Hypermatrix r V (Polynomial R)) -
        fun m ↦ Polynomial.C (shaoConj Q A m)) =
      shaoConj Q_P ((Polynomial.X : Polynomial R) •
        (unitTensor r V : Hypermatrix r V (Polynomial R)) -
        fun m ↦ Polynomial.C (A m)) := by
    rw [shaoConj_sub, shaoConj_smul]
    have hI_P : shaoConj Q_P (unitTensor r V : Hypermatrix r V (Polynomial R)) =
        unitTensor r V := by
      have hunit : (unitTensor r V : Hypermatrix r V (Polynomial R)) =
          fun m ↦ Polynomial.C ((unitTensor r V : Hypermatrix r V R) m) := by
        funext m; rw [unitTensor_apply_of_pos (by omega), unitTensor_apply_of_pos (by omega)]
        split_ifs <;> simp
      rw [hunit, ← map_shaoConj Polynomial.C Q, hI]
    have hA_P : shaoConj Q_P (fun m ↦ Polynomial.C (A m)) =
        fun m ↦ Polynomial.C (shaoConj Q A m) := (map_shaoConj Polynomial.C Q A).symm
    rw [hI_P, hA_P]
  rw [charPoly_def, charPoly_def, hshao, resultantDet_shaoConj]
  have hQP_sq : Q_P.det ^ 2 = 1 := by
    let Q_Pe := Matrix.reindex e e Q_P
    have hmul : Q_Pe * Q_Peᵀ = 1 := by
      rw [← reindex_matrix_transpose, ← reindex_matrix_mul, ← reindex_matrix_one e]
      congr 1
      refine Matrix.ext fun i j ↦ ?_
      simp only [Q_P, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
        ← map_mul, ← map_sum]
      have hij := congrArg (fun N : Matrix V V R ↦ N i j) hQ
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg Polynomial.C hij
    rw [← Matrix.det_reindex_self e Q_P]
    exact det_sq_eq_one_of_mul_transpose_eq_one hmul
  have hdet_pow : Q_P.det ^ (r * (r - 1) ^ (n - 1)) = 1 := by
    rcases Nat.even_or_odd r with heven | hodd
    · exact pow_even_eq_one_of_sq_eq_one hQP_sq (heven.mul_right _)
    · by_cases hn2 : 2 ≤ n
      · have h1 : 1 ≤ n - 1 := by omega
        have heven1 : Even (r - 1) := by
          obtain ⟨t, rfl⟩ := hodd; exact ⟨t, by omega⟩
        have heven_pow : Even ((r - 1) ^ (n - 1)) := by
          obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' h1
          rw [hs, pow_succ]
          exact heven1.mul_left _
        exact pow_even_eq_one_of_sq_eq_one hQP_sq (heven_pow.mul_left r)
      · have hn1 : n = 1 := by have : 0 < n := Fintype.card_pos; omega
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1.le
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have hv : ∀ v : V, v = v₀ := fun v ↦ hsub.elim v v₀
        have hQv_sq : Q v₀ v₀ ^ 2 = 1 := by
          have h0 := congrArg (fun N : Matrix V V R ↦ N v₀ v₀) hQ
          rw [Matrix.mul_apply, Matrix.one_apply_eq,
            Finset.sum_eq_single v₀ (fun v _ hne ↦ absurd (hv v) hne)
              (fun habs ↦ absurd (Finset.mem_univ _) habs)] at h0
          simpa [sq] using h0
        have hQv_r : Q v₀ v₀ ^ r = 1 := by
          have h1 := congrFun hI (fun _ ↦ v₀)
          have hall : ∀ θ : Fin r → V, θ = fun _ ↦ v₀ :=
            fun θ ↦ funext fun k ↦ hv (θ k)
          rw [shaoConj_apply, Finset.sum_eq_single (fun _ ↦ v₀)
              (fun θ _ hne ↦ absurd (hall θ) hne)
              (fun habs ↦ absurd (Finset.mem_univ _) habs),
            unitTensor_def, diagonalTensor_const (by omega : 0 < r)] at h1
          simpa [Finset.prod_const] using h1
        have hQv : Q v₀ v₀ = 1 := by
          obtain ⟨t, rfl⟩ := hodd
          rw [pow_add, pow_mul, hQv_sq, one_pow, one_mul, pow_one] at hQv_r
          exact hQv_r
        let e1 : V ≃ Fin 1 := e.trans (Fin.castOrderIso hn1).toEquiv
        have hQPdet : Q_P.det = 1 := by
          rw [← Matrix.det_reindex_self e1 Q_P, Matrix.det_fin_one]
          simp only [Q_P, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
          rw [hv (e1.symm 0), hQv, map_one]
        rw [hQPdet, one_pow]
  rw [hdet_pow, one_mul]

end DetAndCharPoly

/-! ### 3. Qi's E-eigenpairs, E-eigenvalues, and orthogonal conjugation invariance -/

section EEigenvalues

/-- Qi's algebraic E-eigenpair over a commutative semiring `R`: a pair `(μ, x)` satisfying
`x ⬝ᵥ x = 1` and `contract A x = μ • x`. -/
def IsEEigenpair {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) (μ : R) (x : V → R) : Prop :=
  x ⬝ᵥ x = 1 ∧ contract A x = μ • x

/-- Definitional unfolding of `Hypermatrix.IsEEigenpair`. -/
theorem isEEigenpair_def {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) (μ : R) (x : V → R) :
    A.IsEEigenpair μ x = (x ⬝ᵥ x = 1 ∧ contract A x = μ • x) := by rfl

/-- Logical characterization of `Hypermatrix.IsEEigenpair`. -/
@[simp, grind =] theorem isEEigenpair_iff {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) (μ : R) (x : V → R) :
    A.IsEEigenpair μ x ↔ x ⬝ᵥ x = 1 ∧ contract A x = μ • x := by rfl

/-- Over `ℝ`, `Hypermatrix.IsEEigenpair` coincides with `Hypermatrix.IsZ2Eigenpair`. -/
theorem isEEigenpair_real_iff_isZ2Eigenpair {r : ℕ} {V : Type*} [Fintype V]
    (A : Hypermatrix r V ℝ) (μ : ℝ) (x : V → ℝ) :
    A.IsEEigenpair μ x ↔ A.IsZ2Eigenpair μ x := by
  rw [isEEigenpair_iff, isZ2Eigenpair_iff]

/-- Over a nontrivial commutative semiring `R`, every E-eigenpair is an unnormalized Z-eigenpair. -/
theorem IsEEigenpair.isZEigenpair {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    [Nontrivial R] {A : Hypermatrix r V R} {μ : R} {x : V → R} (h : A.IsEEigenpair μ x) :
    A.IsZEigenpair μ x := by
  rw [isEEigenpair_iff] at h
  rw [isZEigenpair_iff]
  refine ⟨fun h0 ↦ zero_ne_one (α := R) (by simpa [h0] using h.1.symm), h.2⟩

/-- Qi's E-eigenvalue over a commutative semiring `R`: `μ` admits a vector `x : V → R` with
`A.IsEEigenpair μ x`. -/
def IsEEigenvalue {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) (μ : R) : Prop :=
  ∃ x : V → R, A.IsEEigenpair μ x

/-- Definitional unfolding of `Hypermatrix.IsEEigenvalue`. -/
theorem isEEigenvalue_def {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) (μ : R) :
    A.IsEEigenvalue μ = ∃ x : V → R, A.IsEEigenpair μ x := by rfl

/-- Logical characterization of `Hypermatrix.IsEEigenvalue`. -/
@[simp, grind =] theorem isEEigenvalue_iff {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) (μ : R) :
    A.IsEEigenvalue μ ↔ ∃ x : V → R, A.IsEEigenpair μ x := by rfl

/-- Transport an E-eigenpair `(μ, y)` of `A` along an orthogonal matrix `Q` (`Q * Qᵀ = 1`) over a
commutative ring `R` to the E-eigenpair `(μ, Q *ᵥ y)` of `shaoConj Q A`. -/
theorem IsEEigenpair.shaoConj {r : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {Q : Matrix V V R} (hQ : Q * Qᵀ = 1) {A : Hypermatrix r V R} {μ : R} {y : V → R}
    (hy : A.IsEEigenpair μ y) : (Hypermatrix.shaoConj Q A).IsEEigenpair μ (Q *ᵥ y) := by
  have hQT : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  rw [isEEigenpair_iff] at hy ⊢
  refine ⟨(dotProduct_mulVec_self_of_transpose_mul_eq_one hQT y).trans hy.1, ?_⟩
  rw [contract_shaoConj, Matrix.mulVec_mulVec, hQT, Matrix.one_mulVec, hy.2, Matrix.mulVec_smul]

/-- Transport an E-eigenpair `(μ, x)` of `shaoConj Q A` along `Q * Qᵀ = 1` over a commutative ring
`R` to the E-eigenpair `(μ, Qᵀ *ᵥ x)` of `A`. -/
theorem IsEEigenpair.of_shaoConj {r : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {Q : Matrix V V R} (hQ : Q * Qᵀ = 1) {A : Hypermatrix r V R} {μ : R} {x : V → R}
    (hx : (Hypermatrix.shaoConj Q A).IsEEigenpair μ x) : A.IsEEigenpair μ (Qᵀ *ᵥ x) := by
  have hQT : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have hQTT : Qᵀᵀ * Qᵀ = 1 := hQ
  rw [isEEigenpair_iff] at hx ⊢
  refine ⟨(dotProduct_mulVec_self_of_transpose_mul_eq_one hQTT x).trans hx.1, ?_⟩
  have hcon := congrArg (Qᵀ *ᵥ ·) hx.2
  rw [contract_shaoConj, Matrix.mulVec_mulVec, hQT, Matrix.one_mulVec, Matrix.mulVec_smul] at hcon
  exact hcon

/-- Orthogonal Shao conjugation (`Q * Qᵀ = 1`) preserves E-eigenvalues over any commutative ring
`R`. -/
theorem isEEigenvalue_shaoConj_iff {r : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {Q : Matrix V V R} (hQ : Q * Qᵀ = 1) (A : Hypermatrix r V R) (μ : R) :
    (Hypermatrix.shaoConj Q A).IsEEigenvalue μ ↔ A.IsEEigenvalue μ :=
  ⟨fun ⟨_, hx⟩ ↦ ⟨_, IsEEigenpair.of_shaoConj hQ hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, IsEEigenpair.shaoConj hQ hy⟩⟩

end EEigenvalues

/-! ### 4. Qi's E-characteristic polynomial and order-2 matrix relation -/

section ECharPoly

private noncomputable def eCharPolyEvenSys {r n : ℕ} {V R : Type*} [Fintype V] [CommRing R]
    (e : V ≃ Fin n) (A : Hypermatrix r V R) (i : Fin n) :
    MvPolynomial (Fin n) (Polynomial R) :=
  contractPoly e (fun m ↦ Polynomial.C (A m)) i -
    MvPolynomial.C Polynomial.X *
      (∑ j : Fin n, MvPolynomial.X j ^ 2) ^ ((r - 2) / 2) * MvPolynomial.X i

private noncomputable def eCharPolyOddSys {r n : ℕ} {V R : Type*} [Fintype V] [CommRing R]
    (e : V ≃ Fin n) (A : Hypermatrix r V R) (k : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) (Polynomial R) :=
  if hk : k.val < n then
    MvPolynomial.rename (Fin.castAdd 1)
        (contractPoly e (fun m ↦ Polynomial.C (A m)) ⟨k.val, hk⟩) -
      MvPolynomial.C Polynomial.X *
        MvPolynomial.X (Fin.natAdd n 0) ^ (r - 2) *
          MvPolynomial.X (Fin.castAdd 1 ⟨k.val, hk⟩)
  else
    (∑ j : Fin n, MvPolynomial.X (Fin.castAdd 1 j) ^ 2) - MvPolynomial.X (Fin.natAdd n 0) ^ 2

private lemma isHomogeneous_eCharPolyEvenSys {r n : ℕ} (hr : 2 ≤ r) (heven : Even r)
    {V R : Type*} [Fintype V] [CommRing R] (e : V ≃ Fin n) (A : Hypermatrix r V R) (i : Fin n) :
    (eCharPolyEvenSys e A i).IsHomogeneous (r - 1) := by
  rw [eCharPolyEvenSys]
  refine (isHomogeneous_contractPoly (by omega) e _ i).sub ?_
  have hsq :
      (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial R)) ^ 2).IsHomogeneous
        2 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
    simpa using (MvPolynomial.isHomogeneous_X (Polynomial R) j).pow 2
  have hpow := (hsq.pow ((r - 2) / 2)).C_mul Polynomial.X
  have hdeg : 2 * ((r - 2) / 2) + 1 = r - 1 := by
    obtain ⟨t, ht⟩ := heven; omega
  rw [← hdeg]
  exact hpow.mul (MvPolynomial.isHomogeneous_X (Polynomial R) i)

private lemma isHomogeneous_eCharPolyOddSys {r n : ℕ} (hr : 2 ≤ r)
    {V R : Type*} [Fintype V] [CommRing R] (e : V ≃ Fin n) (A : Hypermatrix r V R)
    (k : Fin (n + 1)) :
    (eCharPolyOddSys e A k).IsHomogeneous (if k.val < n then r - 1 else 2) := by
  dsimp only [eCharPolyOddSys]
  split_ifs with hk
  · have h1 := (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff
        (Fin.castAdd_injective n 1)).mpr (isHomogeneous_contractPoly (by omega) e
          (fun m ↦ Polynomial.C (A m)) ⟨k.val, hk⟩)
    have hβ := ((MvPolynomial.isHomogeneous_X (Polynomial R)
      (Fin.natAdd n (0 : Fin 1))).pow (r - 2)).C_mul Polynomial.X
    have hx := MvPolynomial.isHomogeneous_X (Polynomial R) (Fin.castAdd 1 ⟨k.val, hk⟩)
    have hdeg : 1 * (r - 2) + 1 = r - 1 := by omega
    exact h1.sub (hdeg ▸ hβ.mul hx)
  · refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_X (Polynomial R) (Fin.castAdd 1 j)).pow 2).sub
      (by simpa using
        (MvPolynomial.isHomogeneous_X (Polynomial R) (Fin.natAdd n (0 : Fin 1))).pow 2)

/-- Qi's E-characteristic polynomial `φ_𝒜(λ)` of an order-`r` hypermatrix (`2 ≤ r`,
`[Nonempty V]`), defined via the degree-`(r - 1)` homogeneous resultant when `r` is even and the
`((r - 1), ..., (r - 1), 2)` resultant with auxiliary variable `β` when `r` is odd. -/
noncomputable def eCharPoly {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [CommRing R]
    (hr : 2 ≤ r) (A : Hypermatrix r V R) : Polynomial R := by
  classical
  exact if Even r then
    PaperLib.MvPolynomial.multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos)
      (d := fun _ ↦ r - 1) (fun _ ↦ by omega) (eCharPolyEvenSys (Fintype.equivFin V) A)
  else
    PaperLib.MvPolynomial.multivariateResultant (Nat.le_add_left 1 (Fintype.card V))
      (d := fun k ↦ if k.val < Fintype.card V then r - 1 else 2) (fun k ↦ by split_ifs <;> omega)
      (eCharPolyOddSys (Fintype.equivFin V) A)

/-- Coordinate-free evaluation of `Hypermatrix.eCharPoly` when `Even r` via any `e : V ≃ Fin n`. -/
theorem eCharPoly_eq_even {r n : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (heven : Even r)
    {V R : Type*} [Fintype V] [Nonempty V] [CommRing R] (e : V ≃ Fin n) (A : Hypermatrix r V R) :
    A.eCharPoly hr =
      PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ r - 1) (fun _ ↦ by omega)
        (fun i ↦ contractPoly e (fun m ↦ Polynomial.C (A m)) i -
          MvPolynomial.C Polynomial.X *
            (∑ j : Fin n, MvPolynomial.X j ^ 2) ^ ((r - 2) / 2) * MvPolynomial.X i) := by
  classical
  rw [eCharPoly, ite_eq_left_iff.mpr fun h ↦ absurd heven h]
  have hcard : Fintype.card V = n := (Fintype.card_eq.mpr ⟨e⟩).trans (Fintype.card_fin n)
  let e₀ := Fintype.equivFin V
  let e' : V ≃ Fin (Fintype.card V) := e.trans (Fin.castOrderIso hcard.symm).toEquiv
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e₀.symm.trans e'
  have hperm :
      PaperLib.MvPolynomial.multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos)
          (d := fun _ ↦ r - 1) (fun _ ↦ by omega) (eCharPolyEvenSys e₀ A) =
        PaperLib.MvPolynomial.multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos)
          (d := fun _ ↦ r - 1) (fun _ ↦ by omega) (eCharPolyEvenSys e' A) := by
    have hfun : eCharPolyEvenSys e₀ A =
        fun i ↦ MvPolynomial.rename σ.symm (eCharPolyEvenSys e' A (σ i)) := by
      funext i
      simp only [eCharPolyEvenSys, map_sub, map_mul, MvPolynomial.rename_C, map_pow, map_sum,
        MvPolynomial.rename_X, Equiv.symm_apply_apply]
      have hcp_eq : MvPolynomial.rename σ.symm
          (contractPoly e' (fun m ↦ Polynomial.C (A m)) (σ i)) =
          contractPoly e₀ (fun m ↦ Polynomial.C (A m)) i :=
        contractPoly_equiv e' e₀ _ i
      rw [hcp_eq]
      congr 2
      refine congrArg (fun p : MvPolynomial (Fin (Fintype.card V)) (Polynomial R) ↦
        MvPolynomial.C Polynomial.X * p ^ ((r - 2) / 2)) ?_
      exact (Equiv.sum_comp σ.symm (fun a ↦
        (MvPolynomial.X a : MvPolynomial (Fin (Fintype.card V)) (Polynomial R)) ^ 2)).symm
    rw [hfun]
    exact PaperLib.MvPolynomial.multivariateResultant_perm (Nat.succ_le_of_lt Fintype.card_pos)
      (d := fun _ ↦ r - 1) (fun _ ↦ by omega) σ (eCharPolyEvenSys e' A)
  rw [hperm]
  refine multivariateResultant_cast_fin hcard (Nat.succ_le_of_lt Fintype.card_pos) hn
    (d₁ := fun _ ↦ r - 1) (d₂ := fun _ ↦ r - 1) (fun _ ↦ by omega) (fun _ ↦ by omega)
    (fun _ ↦ rfl) _ _ fun i ↦ ?_
  simp only [eCharPolyEvenSys, map_sub, map_mul, MvPolynomial.rename_C, map_pow, map_sum,
    MvPolynomial.rename_X]
  have hcp : MvPolynomial.rename (Fin.castOrderIso hcard).toEquiv
      (contractPoly e' (fun m ↦ Polynomial.C (A m)) i) =
      contractPoly e (fun m ↦ Polynomial.C (A m)) ((Fin.castOrderIso hcard) i) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
    simp only [contractPoly_apply_succ, map_sum, map_mul, MvPolynomial.rename_C, map_prod,
      MvPolynomial.rename_X, e']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsymm : (e.trans (Fin.castOrderIso hcard.symm).toEquiv).symm i =
        e.symm ((Fin.castOrderIso hcard) i) := by simp
    rw [hsymm]
    refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_); simp
  have hsum : (∑ x : Fin (Fintype.card V),
      (MvPolynomial.X ((Fin.castOrderIso hcard).toEquiv x) :
        MvPolynomial (Fin n) (Polynomial R)) ^ 2) =
      ∑ j : Fin n, MvPolynomial.X j ^ 2 :=
    Equiv.sum_comp (Fin.castOrderIso hcard).toEquiv
      (fun j : Fin n ↦ (MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial R)) ^ 2)
  rw [hcp, hsum]; rfl

/-- Coordinate-free evaluation of `Hypermatrix.eCharPoly` when `Odd r` via any `e : V ≃ Fin n`. -/
theorem eCharPoly_eq_odd {r n : ℕ} (hr : 2 ≤ r) (hodd : Odd r)
    {V R : Type*} [Fintype V] [Nonempty V] [CommRing R] (e : V ≃ Fin n) (A : Hypermatrix r V R) :
    A.eCharPoly hr =
      PaperLib.MvPolynomial.multivariateResultant (Nat.le_add_left 1 n)
        (d := fun k : Fin (n + 1) ↦ if k.val < n then r - 1 else 2)
        (fun k ↦ by split_ifs <;> omega)
        (fun k ↦ if hk : k.val < n then
          MvPolynomial.rename (Fin.castAdd 1)
              (contractPoly e (fun m ↦ Polynomial.C (A m)) ⟨k.val, hk⟩) -
            MvPolynomial.C Polynomial.X *
              MvPolynomial.X (Fin.natAdd n 0) ^ (r - 2) *
                MvPolynomial.X (Fin.castAdd 1 ⟨k.val, hk⟩)
          else (∑ j : Fin n, MvPolynomial.X (Fin.castAdd 1 j) ^ 2) -
            MvPolynomial.X (Fin.natAdd n 0) ^ 2) := by
  classical
  have hneven : ¬ Even r := Nat.not_even_iff_odd.mpr hodd
  rw [eCharPoly, ite_eq_right_iff.mpr fun h ↦ absurd h hneven]
  have hcard : Fintype.card V = n := (Fintype.card_eq.mpr ⟨e⟩).trans (Fintype.card_fin n)
  let e₀ := Fintype.equivFin V
  let e' : V ≃ Fin (Fintype.card V) := e.trans (Fin.castOrderIso hcard.symm).toEquiv
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e₀.symm.trans e'
  let σ_ext : Equiv.Perm (Fin (Fintype.card V + 1)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr σ (Equiv.refl (Fin 1)))).trans finSumFinEquiv
  let d₀ : Fin (Fintype.card V + 1) → ℕ :=
    fun k ↦ if k.val < Fintype.card V then r - 1 else 2
  have hσ_cast : ∀ i : Fin (Fintype.card V), σ_ext (Fin.castAdd 1 i) = Fin.castAdd 1 (σ i) := by
    intro i; simp [σ_ext]
  have hσ_nat : σ_ext (Fin.natAdd (Fintype.card V) 0) = Fin.natAdd (Fintype.card V) 0 := by
    simp [σ_ext]
  have hσ_symm_cast : ∀ i : Fin (Fintype.card V),
      σ_ext.symm (Fin.castAdd 1 i) = Fin.castAdd 1 (σ.symm i) := by
    intro i; simp [σ_ext]
  have hσ_symm_nat : σ_ext.symm (Fin.natAdd (Fintype.card V) 0) =
      Fin.natAdd (Fintype.card V) 0 := by
    simp [σ_ext]
  have hperm :
      PaperLib.MvPolynomial.multivariateResultant (Nat.le_add_left 1 (Fintype.card V))
          (d := d₀) (fun k ↦ by dsimp only [d₀]; split_ifs <;> omega) (eCharPolyOddSys e₀ A) =
        PaperLib.MvPolynomial.multivariateResultant (Nat.le_add_left 1 (Fintype.card V))
          (d := d₀) (fun k ↦ by dsimp only [d₀]; split_ifs <;> omega) (eCharPolyOddSys e' A) := by
    have hd_eq : (fun k ↦ d₀ (σ_ext k)) = d₀ := funext fun k ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [d₀, hσ_cast i]
      · fin_cases j; simp [d₀, hσ_nat]
    have hfun : eCharPolyOddSys e₀ A =
        fun k ↦ MvPolynomial.rename σ_ext.symm (eCharPolyOddSys e' A (σ_ext k)) :=
      funext fun k ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · rw [hσ_cast i]
          simp only [eCharPolyOddSys, Fin.val_castAdd, i.isLt, (σ i).isLt, ↓reduceDIte, map_sub,
            map_mul, MvPolynomial.rename_C, map_pow, MvPolynomial.rename_X, hσ_symm_cast,
            hσ_symm_nat, Equiv.symm_apply_apply, Fin.eta]
          congr 1
          rw [MvPolynomial.rename_rename,
            show contractPoly e₀ (fun m ↦ Polynomial.C (A m)) i =
              MvPolynomial.rename σ.symm (contractPoly e' (fun m ↦ Polynomial.C (A m)) (σ i)) from
              (contractPoly_equiv e' e₀ _ i).symm,
            MvPolynomial.rename_rename]
          refine congrArg (fun f ↦ MvPolynomial.rename f _) ?_
          ext x; simp [σ_ext]
        · fin_cases j
          have hnot1 : ¬ (Fin.natAdd (Fintype.card V) (0 : Fin 1)).val < Fintype.card V := by simp
          rw [Fin.zero_eta, hσ_nat]
          simp only [eCharPolyOddSys, hnot1, ↓reduceDIte, map_sub, map_sum, map_pow,
            MvPolynomial.rename_X, hσ_symm_cast, hσ_symm_nat]
          congr 1
          exact (Equiv.sum_comp σ.symm (fun a ↦ MvPolynomial.X (Fin.castAdd 1 a) ^ 2)).symm
    have hperm0 :=
      PaperLib.MvPolynomial.multivariateResultant_perm (Nat.le_add_left 1 (Fintype.card V))
        (d := d₀) (fun k ↦ by dsimp only [d₀]; split_ifs <;> omega) σ_ext (eCharPolyOddSys e' A)
    simpa [hd_eq, ← hfun] using hperm0
  rw [hperm]
  refine multivariateResultant_cast_fin (congrArg (· + 1) hcard)
    (Nat.le_add_left 1 (Fintype.card V)) (Nat.le_add_left 1 n)
    (d₁ := d₀) (d₂ := fun k : Fin (n + 1) ↦ if k.val < n then r - 1 else 2)
    (fun k ↦ by dsimp only [d₀]; split_ifs <;> omega)
    (fun k ↦ by split_ifs <;> omega)
    (fun k ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hi1 : (Fin.castAdd 1 i).val < Fintype.card V := i.isLt
        have hi2 : ((Fin.castOrderIso (congrArg (· + 1) hcard)) (Fin.castAdd 1 i)).val < n := by
          simpa [hcard] using i.isLt
        simp only [d₀, hi1, hi2, ↓reduceIte]
      · fin_cases j
        have hn1 : ¬ (Fin.natAdd (Fintype.card V) (0 : Fin 1)).val < Fintype.card V := by simp
        have hn2 : ¬ ((Fin.castOrderIso (congrArg (· + 1) hcard))
            (Fin.natAdd (Fintype.card V) (0 : Fin 1))).val < n := by simp
        simp only [Fin.zero_eta, d₀, hn1, hn2, ↓reduceIte]) _ _ fun k ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hk2 : ((Fin.castOrderIso (congrArg (· + 1) hcard)) (Fin.castAdd 1 i)).val < n := by
      simpa [hcard] using i.isLt
    simp only [eCharPolyOddSys, Fin.val_castAdd, i.isLt, hk2, ↓reduceDIte, Fin.eta, map_sub,
      map_mul, MvPolynomial.rename_C, map_pow, MvPolynomial.rename_X]
    have hcp : MvPolynomial.rename (Fin.castOrderIso (congrArg (· + 1) hcard)).toEquiv
        (MvPolynomial.rename (Fin.castAdd 1) (contractPoly e' (fun m ↦ Polynomial.C (A m)) i)) =
        MvPolynomial.rename (Fin.castAdd 1)
          (contractPoly e (fun m ↦ Polynomial.C (A m)) ⟨_, hk2⟩) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
      rw [MvPolynomial.rename_rename]
      simp only [contractPoly_apply_succ, map_sum, map_mul, MvPolynomial.rename_C, map_prod,
        MvPolynomial.rename_X, e']
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsymm : (e.trans (Fin.castOrderIso hcard.symm).toEquiv).symm i =
          e.symm ⟨((Fin.castOrderIso (congrArg (· + 1) hcard)) (Fin.castAdd 1 i)).val, hk2⟩ := by
        rw [Equiv.symm_trans_apply]; congr 1
      rw [hsymm]
      refine congrArg _ (Finset.prod_congr rfl fun j' _ ↦ ?_)
      congr 1
    have hnat : (Fin.castOrderIso (congrArg (· + 1) hcard)).toEquiv
        (Fin.natAdd (Fintype.card V) 0) = Fin.natAdd n 0 := by
      apply Fin.ext; simp
    have hxi : (Fin.castOrderIso (congrArg (· + 1) hcard)).toEquiv (Fin.castAdd 1 i) =
        Fin.castAdd 1 ⟨_, hk2⟩ := by
      apply Fin.ext; simp
    rw [hcp, hnat, hxi]
  · fin_cases j
    have hk1 : ¬ (Fin.natAdd (Fintype.card V) (0 : Fin 1)).val < Fintype.card V := by simp
    have hk2 : ¬ ((Fin.castOrderIso (congrArg (· + 1) hcard))
        (Fin.natAdd (Fintype.card V) (0 : Fin 1))).val < n := by simp
    simp only [Fin.zero_eta, eCharPolyOddSys, hk1, hk2, ↓reduceDIte, map_sub, map_sum, map_pow,
      MvPolynomial.rename_X]
    have hnat : (Fin.castOrderIso (congrArg (· + 1) hcard)).toEquiv
        (Fin.natAdd (Fintype.card V) 0) = Fin.natAdd n 0 := by
      apply Fin.ext; simp
    rw [hnat]; congr 1
    rw [← Equiv.sum_comp (Fin.castOrderIso hcard).toEquiv]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2

/-- Base-change functoriality of `Hypermatrix.eCharPoly` along any ring homomorphism `f : R →+* S`.
-/
theorem map_eCharPoly {r : ℕ} {V R S : Type*} [Fintype V] [Nonempty V] [CommRing R] [CommRing S]
    (hr : 2 ≤ r) (f : R →+* S) (A : Hypermatrix r V R) :
    (A.eCharPoly hr).map f = eCharPoly hr (fun m ↦ f (A m)) := by
  let n := Fintype.card V
  let e := Fintype.equivFin V
  have hn : 1 ≤ n := Nat.succ_le_of_lt Fintype.card_pos
  rcases Nat.even_or_odd r with heven | hodd
  · rw [eCharPoly_eq_even hn hr heven e, eCharPoly_eq_even hn hr heven e,
      show Polynomial.map f _ = Polynomial.mapRingHom f _ from rfl,
      PaperLib.MvPolynomial.map_multivariateResultant]
    congr 1; funext i
    simp [map_sub, map_mul, map_pow, map_sum, map_contractPoly]
  · rw [eCharPoly_eq_odd hr hodd e, eCharPoly_eq_odd hr hodd e,
      show Polynomial.map f _ = Polynomial.mapRingHom f _ from rfl,
      PaperLib.MvPolynomial.map_multivariateResultant]
    congr 1; funext k
    split_ifs with hk
    · simp only [map_sub, map_mul, map_pow, MvPolynomial.map_C, Polynomial.coe_mapRingHom,
        Polynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_rename, map_contractPoly,
        Polynomial.map_C]
    · simp [map_sub, map_sum, map_pow]

/-- `Hypermatrix.eCharPoly` is invariant under vertex bijection pushforward
`A.pushforward e`. -/
theorem eCharPoly_pushforward {r : ℕ} {V W R : Type*} [Fintype V] [Nonempty V] [Fintype W]
    [Nonempty W] [CommRing R] (hr : 2 ≤ r) (e : V ≃ W) (A : Hypermatrix r V R) :
    (A.pushforward e).eCharPoly hr = A.eCharPoly hr := by
  let eW := Fintype.equivFin W
  have hn : 1 ≤ Fintype.card W := Nat.succ_le_of_lt Fintype.card_pos
  rcases Nat.even_or_odd r with heven | hodd
  · rw [eCharPoly_eq_even hn hr heven eW, eCharPoly_eq_even hn hr heven (e.trans eW)]
    congr 1; funext i
    rw [show (fun m ↦ Polynomial.C ((A.pushforward e) m)) =
          pushforward e (fun m ↦ Polynomial.C (A m)) from funext fun _ ↦ by simp,
      contractPoly_pushforward]
  · rw [eCharPoly_eq_odd hr hodd eW, eCharPoly_eq_odd hr hodd (e.trans eW)]
    congr 1; funext k
    split_ifs with hk
    · rw [show (fun m ↦ Polynomial.C ((A.pushforward e) m)) =
            pushforward e (fun m ↦ Polynomial.C (A m)) from funext fun _ ↦ by simp,
        contractPoly_pushforward]
    · rfl

/-- If `Q * Qᵀ = 1`, then `shaoConj Q A` has the same E-characteristic polynomial as `A` for all
`2 ≤ r` over any commutative ring `R`. -/
theorem eCharPoly_shaoConj {r : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (hr : 2 ≤ r) {Q : Matrix V V R} (hQ : Q * Qᵀ = 1) (A : Hypermatrix r V R) :
    (shaoConj Q A).eCharPoly hr = A.eCharPoly hr := by
  let n := Fintype.card V
  let e := Fintype.equivFin V
  have hn : 1 ≤ n := Nat.succ_le_of_lt Fintype.card_pos
  let Q_P : Matrix (Fin n) (Fin n) (Polynomial R) :=
    (Matrix.reindex e e Q).map Polynomial.C
  have hQP_orth : Q_P * Q_Pᵀ = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Q_P, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, ← map_mul, ← map_sum]
    have hij := congrArg (fun N : Matrix V V R ↦ N (e.symm i) (e.symm j)) hQ
    rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm] at hij
    simpa [Matrix.one_apply, e.symm.injective.eq_iff] using congrArg Polynomial.C hij
  have hQP_sq : Q_P.det ^ 2 = 1 := det_sq_eq_one_of_mul_transpose_eq_one hQP_orth
  have hQT_sq : Q_Pᵀᵀ * Q_Pᵀ = 1 := by simpa using hQP_orth
  have hsum_sq := linearSubst_sum_sq_eq Q_Pᵀ hQT_sq
  have hlinearSubst_C : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial R)) (c : Polynomial R),
      MvPolynomial.linearSubst M (MvPolynomial.C c) = MvPolynomial.C c := fun M c ↦ by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hmap_shao : (fun m ↦ Polynomial.C (shaoConj Q A m)) =
      shaoConj (Q.map Polynomial.C) (fun m ↦ Polynomial.C (A m)) :=
    map_shaoConj Polynomial.C Q A
  have hQ_Pe_eq : Matrix.reindex e e (Q.map Polynomial.C) = Q_P := by
    refine Matrix.ext fun _ _ ↦ rfl
  rcases Nat.even_or_odd r with heven | hodd
  · rw [eCharPoly_eq_even hn hr heven e, eCharPoly_eq_even hn hr heven e]
    let F_A : Fin n → MvPolynomial (Fin n) (Polynomial R) :=
      fun i ↦ contractPoly e (fun m ↦ Polynomial.C (A m)) i -
        MvPolynomial.C Polynomial.X *
          (∑ j : Fin n, MvPolynomial.X j ^ 2) ^ ((r - 2) / 2) * MvPolynomial.X i
    have hsys :
        (fun i ↦ contractPoly e (fun m ↦ Polynomial.C (shaoConj Q A m)) i -
          MvPolynomial.C Polynomial.X *
            (∑ j : Fin n, MvPolynomial.X j ^ 2) ^ ((r - 2) / 2) * MvPolynomial.X i) =
          fun i ↦ ∑ a : Fin n, MvPolynomial.C (Q_P i a) *
            MvPolynomial.linearSubst Q_Pᵀ (F_A a) := by
      funext i
      rw [hmap_shao, contractPoly_shaoConj (by omega) e (Q.map Polynomial.C)
          (fun m ↦ Polynomial.C (A m)) i, hQ_Pe_eq]
      simp only [F_A, map_sub, map_mul, map_pow, hlinearSubst_C, hsum_sq, mul_sub,
        Finset.sum_sub_distrib]
      congr 1
      have hfactor :
          (∑ a : Fin n, MvPolynomial.C (Q_P i a) *
            (MvPolynomial.C Polynomial.X *
              (∑ j : Fin n, MvPolynomial.X j ^ 2) ^ ((r - 2) / 2) *
              MvPolynomial.linearSubst Q_Pᵀ (MvPolynomial.X a))) =
            MvPolynomial.C Polynomial.X *
              (∑ j : Fin n, MvPolynomial.X j ^ 2) ^ ((r - 2) / 2) *
              ∑ a : Fin n, MvPolynomial.C (Q_P i a) *
                MvPolynomial.linearSubst Q_Pᵀ (MvPolynomial.X a) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
      rw [hfactor, sum_C_mul_linearSubst_X_eq Q_P Q_Pᵀ hQP_orth i]
    rw [hsys, PaperLib.MvPolynomial.multivariateResultant_comp_linearForms_left hn (by omega) Q_P,
      PaperLib.MvPolynomial.multivariateResultant_linearSubst hn (fun _ ↦ by omega) Q_Pᵀ,
      Matrix.det_transpose, ← mul_assoc, ← pow_add]
    have hpow_even : Even ((r - 1) ^ (n - 1) + ∏ _j : Fin n, (r - 1)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hexp : (r - 1) ^ n = (r - 1) ^ (n - 1) * (r - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm, pow_succ]
      rw [hexp, show (r - 1) ^ (n - 1) + (r - 1) ^ (n - 1) * (r - 1) =
        r * (r - 1) ^ (n - 1) by
          calc (r - 1) ^ (n - 1) + (r - 1) ^ (n - 1) * (r - 1)
              = (r - 1) ^ (n - 1) * (1 + (r - 1)) := by ring
            _ = r * (r - 1) ^ (n - 1) := by rw [Nat.add_sub_of_le (by omega : 1 ≤ r), mul_comm]]
      exact heven.mul_right _
    rw [pow_even_eq_one_of_sq_eq_one hQP_sq hpow_even, one_mul]
  · rw [eCharPoly_eq_odd (n := n) hr hodd e, eCharPoly_eq_odd (n := n) hr hodd e]
    let G_A : Fin (n + 1) → MvPolynomial (Fin (n + 1)) (Polynomial R) :=
      fun k ↦ if hk : k.val < n then
        MvPolynomial.rename (Fin.castAdd 1)
            (contractPoly e (fun m ↦ Polynomial.C (A m)) ⟨k.val, hk⟩) -
          MvPolynomial.C Polynomial.X * MvPolynomial.X (Fin.natAdd n 0) ^ (r - 2) *
            MvPolynomial.X (Fin.castAdd 1 ⟨k.val, hk⟩)
      else (∑ j : Fin n, MvPolynomial.X (Fin.castAdd 1 j) ^ 2) - MvPolynomial.X (Fin.natAdd n 0) ^ 2
    let M_big : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Q_Pᵀ 0 0 1)
    have hM_det : M_big.det = Q_P.det := by
      dsimp only [M_big]
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
        Matrix.det_transpose]
    have hM_lf_cast : ∀ i : Fin n,
        MvPolynomial.linearSubst M_big (MvPolynomial.X (Fin.castAdd 1 i)) =
          MvPolynomial.rename (Fin.castAdd 1)
            (MvPolynomial.linearSubst Q_Pᵀ (MvPolynomial.X i)) := fun i ↦ by
      rw [MvPolynomial.linearSubst_X, MvPolynomial.linearSubst_X, map_sum,
        ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Fin.sum_univ_one]
      have hzero :
          MvPolynomial.C
              (M_big (Fin.castAdd 1 i) (finSumFinEquiv (Sum.inr 0 : Fin n ⊕ Fin 1))) *
            MvPolynomial.X (finSumFinEquiv (Sum.inr 0 : Fin n ⊕ Fin 1)) = 0 := by
        simp [M_big]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [M_big, finSumFinEquiv_apply_left]
    have hM_lf_nat : MvPolynomial.linearSubst M_big (MvPolynomial.X (Fin.natAdd n 0)) =
        MvPolynomial.X (Fin.natAdd n 0) := by
      rw [MvPolynomial.linearSubst_X, ← Equiv.sum_comp finSumFinEquiv,
        Fintype.sum_sum_type, Fin.sum_univ_one]
      have h0 :
          (∑ x : Fin n,
            MvPolynomial.C (M_big (Fin.natAdd n 0) (finSumFinEquiv (Sum.inl x : Fin n ⊕ Fin 1))) *
              MvPolynomial.X (finSumFinEquiv (Sum.inl x : Fin n ⊕ Fin 1))) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [M_big]
      rw [h0, zero_add]
      simp [M_big, finSumFinEquiv_apply_right]
    have haeval_rename : ∀ p : MvPolynomial (Fin n) (Polynomial R),
        MvPolynomial.linearSubst M_big (MvPolynomial.rename (Fin.castAdd 1) p) =
          MvPolynomial.rename (Fin.castAdd 1) (MvPolynomial.linearSubst Q_Pᵀ p) :=
      fun p ↦ by
        change ((MvPolynomial.linearSubst M_big).comp (MvPolynomial.rename (Fin.castAdd 1))) p =
          ((MvPolynomial.rename (Fin.castAdd 1)).comp (MvPolynomial.linearSubst Q_Pᵀ)) p
        congr 1; apply MvPolynomial.algHom_ext; intro j
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
        exact hM_lf_cast j
    have hsys :
        (fun k : Fin (n + 1) ↦ if hk : k.val < n then
          MvPolynomial.rename (Fin.castAdd 1)
              (contractPoly e (fun m ↦ Polynomial.C (shaoConj Q A m)) ⟨k.val, hk⟩) -
            MvPolynomial.C Polynomial.X * MvPolynomial.X (Fin.natAdd n 0) ^ (r - 2) *
              MvPolynomial.X (Fin.castAdd 1 ⟨k.val, hk⟩)
          else (∑ j : Fin n, MvPolynomial.X (Fin.castAdd 1 j) ^ 2) -
            MvPolynomial.X (Fin.natAdd n 0) ^ 2) =
          PaperLib.MvPolynomial.blockMulForms (p := 1) Q_P
            (fun k ↦ MvPolynomial.linearSubst M_big (G_A k)) := by
      funext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · rw [PaperLib.MvPolynomial.blockMulForms_castAdd]
        simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
        rw [hmap_shao, contractPoly_shaoConj (by omega) e (Q.map Polynomial.C)
            (fun m ↦ Polynomial.C (A m)) i, hQ_Pe_eq]
        simp only [G_A, Fin.val_castAdd, Fin.eta, Fin.isLt, ↓reduceDIte, map_sum, map_mul,
          MvPolynomial.rename_C, map_sub, map_pow, hlinearSubst_C, hM_lf_nat, hM_lf_cast,
          haeval_rename, mul_sub, Finset.sum_sub_distrib]
        congr 1
        have hfactor :
            (∑ a : Fin n, MvPolynomial.C (Q_P i a) *
              (MvPolynomial.C Polynomial.X * MvPolynomial.X (Fin.natAdd n 0) ^ (r - 2) *
                MvPolynomial.rename (Fin.castAdd 1)
                  (MvPolynomial.linearSubst Q_Pᵀ (MvPolynomial.X a)))) =
              MvPolynomial.C Polynomial.X * MvPolynomial.X (Fin.natAdd n 0) ^ (r - 2) *
                MvPolynomial.rename (Fin.castAdd 1)
                  (∑ a : Fin n, MvPolynomial.C (Q_P i a) *
                    MvPolynomial.linearSubst Q_Pᵀ (MvPolynomial.X a)) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [map_mul, MvPolynomial.rename_C]; ring
        rw [hfactor, sum_C_mul_linearSubst_X_eq Q_P Q_Pᵀ hQP_orth i, MvPolynomial.rename_X]
      · fin_cases j
        have hnot : ¬ (Fin.natAdd n (0 : Fin 1)).val < n := by simp
        rw [PaperLib.MvPolynomial.blockMulForms_natAdd]
        simp only [Fin.zero_eta, G_A, hnot, ↓reduceDIte, map_sub, map_sum, map_pow,
          hM_lf_nat, hM_lf_cast]
        congr 1
        have heq_sq : (∑ x : Fin n,
            (MvPolynomial.rename (Fin.castAdd 1)
              (MvPolynomial.linearSubst Q_Pᵀ (MvPolynomial.X x))) ^ 2) =
            MvPolynomial.rename (Fin.castAdd 1)
              (MvPolynomial.linearSubst Q_Pᵀ
                (∑ x : Fin n, (MvPolynomial.X x : MvPolynomial (Fin n) (Polynomial R)) ^ 2)) := by
          simp [map_sum, map_pow]
        rw [heq_sq, hsum_sq, map_sum]
        simp [map_pow]
    rw [hsys,
      PaperLib.MvPolynomial.multivariateResultant_blockMul_left (m := n) (p := 1) (d₀ := r - 1)
        (Nat.le_add_left 1 n) (fun i ↦ by simp) (fun k ↦ by split_ifs <;> omega) Q_P,
      PaperLib.MvPolynomial.multivariateResultant_linearSubst (Nat.le_add_left 1 n)
        (fun k ↦ by split_ifs <;> omega) M_big, hM_det, ← mul_assoc, ← pow_add]
    have heven_exp : Even ((r - 1) ^ (n - 1) * (∏ j : Fin 1, if (Fin.natAdd n j).val < n then
        r - 1 else 2) + ∏ k : Fin (n + 1), if k.val < n then r - 1 else 2) := by
      have h1 : (∏ j : Fin 1, if (Fin.natAdd n j).val < n then r - 1 else 2) = 2 := by
        simp
      have h2 : (∏ k : Fin (n + 1), if k.val < n then r - 1 else 2) = (r - 1) ^ n * 2 := by
        rw [Fin.prod_univ_add (fun k : Fin (n + 1) ↦ if k.val < n then r - 1 else 2)]
        simp [Finset.prod_const]
      rw [h1, h2, ← add_mul, mul_comm _ 2]
      exact even_two_mul _
    rw [pow_even_eq_one_of_sq_eq_one hQP_sq heven_exp, one_mul]

/-- Every E-eigenpair `(μ, x)` (`x ⬝ᵥ x = 1` and `contract A x = μ • x`) over a field `K` yields a
root `μ` of `A.eCharPoly hr`. -/
theorem isRoot_eCharPoly_of_dotProduct_eq_one {r : ℕ} {V K : Type*} [Fintype V] [Nonempty V]
    [Field K] (hr : 2 ≤ r) {A : Hypermatrix r V K} {μ : K} {x : V → K}
    (hx_dot : x ⬝ᵥ x = 1) (hx_eq : contract A x = μ • x) : (A.eCharPoly hr).IsRoot μ := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  have hinj : Function.Injective ι := ι.injective
  let e := Fintype.equivFin V
  let n := Fintype.card V
  have hn : 1 ≤ n := Nat.succ_le_of_lt Fintype.card_pos
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have h1 := hx_dot; rw [h0, dotProduct_zero] at h1; exact zero_ne_one h1
  have heval : ι ((A.eCharPoly hr).eval μ) = ((A.eCharPoly hr).map ι).eval (ι μ) := by
    simp [Polynomial.eval_map]
  rw [Polynomial.IsRoot, ← hinj.eq_iff, map_zero, heval, map_eCharPoly hr ι A]
  let A_L : Hypermatrix r V L := fun m ↦ ι (A m)
  let μ_L : L := ι μ
  let x_L : V → L := fun v ↦ ι (x v)
  have hxL_ne : x_L ≠ 0 :=
    fun h0 ↦ hx_ne (funext fun v ↦ hinj (by simpa [x_L] using congrFun h0 v))
  have hxL_dot : x_L ⬝ᵥ x_L = 1 := by
    have h := congrArg ι hx_dot
    simpa [x_L, dotProduct, map_sum, map_mul] using h
  have hxL_eq : contract A_L x_L = μ_L • x_L := by
    funext v
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
    have hv := congrArg ι (congrFun hx_eq v)
    simpa [A_L, x_L, μ_L, contract_apply_succ, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      map_prod] using hv
  rcases Nat.even_or_odd r with heven | hodd
  · rw [eCharPoly_eq_even hn hr heven e A_L, ← Polynomial.coe_evalRingHom,
      PaperLib.MvPolynomial.map_multivariateResultant]
    refine (PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff hn (fun _ ↦ by omega)
      (fun i ↦ ?_)).mpr ?_
    · exact (isHomogeneous_eCharPolyEvenSys hr heven e A_L i).map _
    · refine ⟨x_L ∘ e.symm, fun h0 ↦ hxL_ne (funext fun v ↦ by simpa using congrFun h0 (e v)),
        fun i ↦ ?_⟩
      simp only [map_sub, map_mul, map_pow, map_sum, MvPolynomial.map_C, MvPolynomial.map_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C, map_contractPoly,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hsum_sq : (∑ j : Fin n, (x_L ∘ e.symm) j ^ 2) = 1 := by
        change (∑ j : Fin n, x_L (e.symm j) ^ 2) = 1
        rw [Equiv.sum_comp e.symm (fun v ↦ x_L v ^ 2)]
        simpa [dotProduct, sq] using hxL_dot
      rw [eval_contractPoly (by omega),
        show (x_L ∘ e.symm) ∘ e = x_L from funext fun _ ↦ by simp, hsum_sq, one_pow, mul_one,
        hxL_eq, Pi.smul_apply, smul_eq_mul, Function.comp_apply, sub_self]
  · rw [eCharPoly_eq_odd (n := n) hr hodd e A_L, ← Polynomial.coe_evalRingHom,
      PaperLib.MvPolynomial.map_multivariateResultant]
    refine (PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff (Nat.le_add_left 1 n)
      (d := fun k : Fin (n + 1) ↦ if k.val < n then r - 1 else 2) (fun k ↦ by split_ifs <;> omega)
      (fun k ↦ ?_)).mpr ?_
    · exact (isHomogeneous_eCharPolyOddSys hr e A_L k).map _
    · let y : Fin (n + 1) → L := fun k ↦ if hk : k.val < n then x_L (e.symm ⟨k.val, hk⟩) else 1
      refine ⟨y, fun h0 ↦ one_ne_zero (α := L) (by
          have hn0 := congrFun h0 (Fin.natAdd n 0)
          simp [y] at hn0), fun k ↦ ?_⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [Fin.val_castAdd, Fin.isLt, ↓reduceDIte, Fin.eta, map_sub, map_mul, map_pow,
          MvPolynomial.map_rename, map_contractPoly, MvPolynomial.map_C, MvPolynomial.map_X,
          Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C, MvPolynomial.eval_C,
          MvPolynomial.eval_X, MvPolynomial.eval_rename]
        have hy_comp : (y ∘ Fin.castAdd 1) ∘ e = x_L := funext fun v ↦ by simp [y]
        have hyn : y (Fin.natAdd n 0) = 1 := by simp [y]
        have hyi : y (Fin.castAdd 1 i) = x_L (e.symm i) := by simp [y]
        rw [eval_contractPoly (by omega), hy_comp, hyn, hyi, one_pow, mul_one, hxL_eq,
          Pi.smul_apply, smul_eq_mul, sub_self]
      · fin_cases j
        have hnot : ¬ (Fin.natAdd n (0 : Fin 1)).val < n := by simp
        simp only [Fin.zero_eta, hnot, ↓reduceDIte, map_sub, map_sum, map_pow,
          MvPolynomial.map_X, MvPolynomial.eval_X]
        have hsum_sq : (∑ j' : Fin n, y (Fin.castAdd 1 j') ^ 2) = 1 := by
          simp only [y, Fin.val_castAdd, Fin.isLt, ↓reduceDIte, Fin.eta]
          rw [Equiv.sum_comp e.symm (fun v ↦ x_L v ^ 2)]
          simpa [dotProduct, sq] using hxL_dot
        have hyn : y (Fin.natAdd n 0) = 1 := by simp [y]
        rw [hsum_sq, hyn, one_pow, sub_self]

/-- Every E-eigenvalue of `A` over a field `K` is a root of `A.eCharPoly hr`. -/
theorem IsEEigenvalue.isRoot_eCharPoly {r : ℕ} {V K : Type*} [Fintype V] [Nonempty V] [Field K]
    {hr : 2 ≤ r} {A : Hypermatrix r V K} {μ : K} (hμ : A.IsEEigenvalue μ) :
    (A.eCharPoly hr).IsRoot μ := by
  rw [isEEigenvalue_iff] at hμ
  obtain ⟨x, hx⟩ := hμ
  rw [isEEigenpair_iff] at hx
  exact isRoot_eCharPoly_of_dotProduct_eq_one hr hx.1 hx.2

/-- At order `r = 2`, `eCharPoly` of `ofMatrix M` equals
`Polynomial.C ((-1 : R) ^ Fintype.card V) * M.charpoly`. -/
@[simp] theorem eCharPoly_ofMatrix {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) :
    (ofMatrix M).eCharPoly (by decide : 2 ≤ 2) =
      Polynomial.C ((-1 : R) ^ Fintype.card V) * M.charpoly := by
  let e := Fintype.equivFin V
  have hn : 1 ≤ Fintype.card V := Nat.succ_le_of_lt Fintype.card_pos
  rw [eCharPoly_eq_even hn (by decide : 2 ≤ 2) even_two e]
  have hsys :
      (fun i : Fin (Fintype.card V) ↦
          contractPoly e (fun m ↦ Polynomial.C (ofMatrix M m)) i -
            MvPolynomial.C Polynomial.X *
              (∑ j : Fin (Fintype.card V), MvPolynomial.X j ^ 2) ^ ((2 - 2) / 2) *
              MvPolynomial.X i) =
        (Matrix.reindex e e (-(Matrix.charmatrix M))).toMvPolynomial := by
    funext i
    have hpow0 :
        (∑ j : Fin (Fintype.card V),
          (MvPolynomial.X j : MvPolynomial (Fin (Fintype.card V)) (Polynomial R)) ^ 2) ^
          ((2 - 2) / 2) = 1 := by simp
    have hof : (fun m ↦ Polynomial.C (ofMatrix M m)) = ofMatrix (M.map Polynomial.C) :=
      funext fun m ↦ by simp [ofMatrix_apply]
    rw [hpow0, mul_one, hof, contractPoly_ofMatrix, Matrix.toMvPolynomial_eq_sum_smul_X,
      Matrix.toMvPolynomial_eq_sum_smul_X]
    simp only [MvPolynomial.smul_eq_C_mul]
    have hdiag :
        MvPolynomial.C (Polynomial.X : Polynomial R) * MvPolynomial.X i =
          ∑ j : Fin (Fintype.card V),
            MvPolynomial.C (if i = j then (Polynomial.X : Polynomial R) else 0) *
              MvPolynomial.X j := by
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by simp [Ne.symm hji])
        (fun habs ↦ absurd (Finset.mem_univ i) habs)]
      simp
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.neg_apply,
      Matrix.charmatrix_apply, Matrix.map_apply, Matrix.diagonal_apply,
      e.symm.injective.eq_iff, neg_sub, map_sub, sub_mul]
  rw [hsys, PaperLib.MvPolynomial.multivariateResultant_toMvPolynomial_eq_det,
    Matrix.det_reindex_self, Matrix.det_neg, Matrix.charpoly]
  congr 1
  rw [map_pow, map_neg, map_one]

/-- For every order-2 hypermatrix `A : Hypermatrix 2 V R`,
`A.eCharPoly = Polynomial.C ((-1 : R) ^ Fintype.card V) * A.charPoly`. -/
theorem eCharPoly_two_eq_neg_one_pow_mul_charPoly {V R : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [CommRing R] (A : Hypermatrix 2 V R) :
    A.eCharPoly (by decide : 2 ≤ 2) =
      Polynomial.C ((-1 : R) ^ Fintype.card V) * A.charPoly (by decide : 2 ≤ 2) := by
  conv_lhs => rw [← ofMatrix_majorizationMatrix A]
  conv_rhs => rw [← ofMatrix_majorizationMatrix A]
  rw [eCharPoly_ofMatrix, charPoly_ofMatrix]

/-! ### 5. Concrete witnesses -/

/-- On `Fin 3` over `ℝ`, the order-2 zero hypermatrix has characteristic polynomial `X ^ 3`. -/
theorem charPoly_zero_two_fin_three :
    (0 : Hypermatrix 2 (Fin 3) ℝ).charPoly (by decide : 2 ≤ 2) = Polynomial.X ^ 3 := by
  have h0 : (0 : Hypermatrix 2 (Fin 3) ℝ) = ofMatrix (0 : Matrix (Fin 3) (Fin 3) ℝ) :=
    funext fun _ ↦ by simp [ofMatrix_apply]
  rw [h0, charPoly_ofMatrix, Matrix.charpoly_zero, Fintype.card_fin]

/-- On `Fin 3` over `ℝ`, the order-2 zero hypermatrix has E-characteristic polynomial `- X ^ 3`. -/
theorem eCharPoly_zero_two_fin_three :
    (0 : Hypermatrix 2 (Fin 3) ℝ).eCharPoly (by decide : 2 ≤ 2) = - Polynomial.X ^ 3 := by
  rw [eCharPoly_two_eq_neg_one_pow_mul_charPoly, charPoly_zero_two_fin_three, Fintype.card_fin]
  have hc : ((-1 : ℝ) ^ 3) = -1 := by norm_num
  rw [hc, map_neg, map_one, neg_one_mul]

/-- Concrete odd-dimension witness on `Fin 3` over `ℝ` where `eCharPoly ≠ charPoly` at `r = 2`. -/
theorem exists_eCharPoly_ne_charPoly_matrix_odd :
    ∃ A : Hypermatrix 2 (Fin 3) ℝ,
      A.eCharPoly (by decide : 2 ≤ 2) ≠ A.charPoly (by decide : 2 ≤ 2) := by
  refine ⟨0, ?_⟩
  rw [eCharPoly_zero_two_fin_three, charPoly_zero_two_fin_three]
  intro heq
  have h1 := congrArg (Polynomial.eval (1 : ℝ)) heq
  norm_num at h1

/-- Conjugating `unitTensor 3 (Fin 2)` over `ℝ` by `Matrix.givensFinTwo` preserves `eCharPoly` even
though `shaoConj Matrix.givensFinTwo (unitTensor 3 (Fin 2)) ≠ unitTensor 3 (Fin 2)`. -/
theorem eCharPoly_givens_unitTensor_three_eq :
    (shaoConj Matrix.givensFinTwo (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ)).eCharPoly
        (by decide : 2 ≤ 3) =
      (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).eCharPoly (by decide : 2 ≤ 3) ∧
    shaoConj Matrix.givensFinTwo (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ) ≠
      unitTensor 3 (Fin 2) :=
  ⟨eCharPoly_shaoConj (by decide : 2 ≤ 3) givensFinTwo_mul_transpose _,
    shaoConj_givensFinTwo_unitTensor_three_ne⟩

end ECharPoly

end Hypermatrix
