module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Tactic.NormNum

/-!
# Contraction Polynomials, Vertex Pushforward, and Shao's Bilateral Conjugation

Develops the multivariate polynomial representation of hypermatrix contractions
(`Hypermatrix.contractPoly`), coordinate-free vertex pushforward (`Hypermatrix.pushforward`), and
Shao's bilateral matrix conjugation `Q 𝒜 Qᵀ` (`Hypermatrix.shaoConj`) over arbitrary commutative
semirings and rings under standard Lean axioms.

## Main declarations

* `Hypermatrix.contractPoly`, `Hypermatrix.contractPoly_def`,
  `Hypermatrix.contractPoly_zero_order`, `Hypermatrix.contractPoly_apply_succ`,
  `Hypermatrix.isHomogeneous_contractPoly`, `Hypermatrix.eval_contractPoly`: multivariate
  polynomial tuple realizing `(contract A x)_i` of degree `r - 1` along `e : V ≃ Fin n`.
* `Hypermatrix.map_contractPoly`, `Hypermatrix.contractPoly_add`, `Hypermatrix.contractPoly_sub`,
  `Hypermatrix.contractPoly_smul`, `Hypermatrix.contractPoly_unitTensor`,
  `Hypermatrix.contractPoly_ofMatrix`, `Hypermatrix.contractPoly_equiv`: functoriality, linearity,
  unit/matrix specializations, and numbering-change covariance.
* `Hypermatrix.pushforward`, `Hypermatrix.contract_pushforward`,
  `Hypermatrix.contractPoly_pushforward`: vertex bijection pushforward along `e : V ≃ W` and
  compatibility with contractions.
* `Hypermatrix.shaoConj`, `Hypermatrix.shaoConj_eq_generalMulTensor`,
  `Hypermatrix.generalMulTensor_vecToTensor_eq`, `Hypermatrix.generalMulTensor_vecToTensor_apply`,
  `Hypermatrix.shaoConj_ofMatrix`, `Hypermatrix.IsSymmetric.shaoConj`,
  `Hypermatrix.contract_shaoConj`, `Hypermatrix.contractPoly_shaoConj`: Shao's bilateral matrix
  conjugation via all-mode multilinear contraction, equivalence with iterated `generalMulTensor`,
  order-1 vector product bridge, matrix congruence at order 2, symmetry preservation, and vector
  and polynomial contraction intertwining laws.
* `Hypermatrix.givensFinTwo_mul_transpose`,
  `Hypermatrix.shaoConj_givensFinTwo_unitTensor_three_ne`,
  `Hypermatrix.exists_orthogonal_shaoConj_unitTensor_three_ne`,
  `Hypermatrix.permMatrix_mul_transpose`, `Hypermatrix.shaoConj_permMatrix`,
  `Hypermatrix.shaoConj_permMatrix_unitTensor`: orthogonal Givens counterexample showing `Q * Qᵀ`
  orthogonality does not preserve `unitTensor 3 (Fin 2)`, contrasted with permutation-matrix
  invariance of `unitTensor r V`.

## References

* Aida Abiad, Antonina P. Khramova, *Constructing cospectral hypergraphs*, arXiv:2211.06087
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Hypermatrix

/-! ### 1. Contraction polynomials and vertex reindexing -/

section ContractionPolyAndReindex

/-- Multivariate polynomial tuple `i ↦ (contract A x)_i` of degree `r - 1` associated to an
order-`r` hypermatrix `A` and vertex numbering `e : V ≃ Fin n` (`0` when `r = 0`). -/
noncomputable def contractPoly {n : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (e : V ≃ Fin n) : {r : ℕ} → Hypermatrix r V R → Fin n → MvPolynomial (Fin n) R
  | 0, _, _ => 0
  | k + 1, A, i =>
      ∑ m : Fin k → V,
        MvPolynomial.C (A (Fin.cons (α := fun _ ↦ V) (e.symm i) m)) *
          ∏ j : Fin k, MvPolynomial.X (e (m j))

/-- Definitional unfolding of `Hypermatrix.contractPoly`. -/
theorem contractPoly_def {r n : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (e : V ≃ Fin n) (A : Hypermatrix r V R) (i : Fin n) :
    contractPoly e A i = match r, A with
      | 0, _ => 0
      | k + 1, A =>
          ∑ m : Fin k → V,
            MvPolynomial.C (A (Fin.cons (α := fun _ ↦ V) (e.symm i) m)) *
              ∏ j : Fin k, MvPolynomial.X (e (m j)) := by
  cases r <;> rfl

/-- `contractPoly` vanishes at order `r = 0`. -/
@[simp, grind =] theorem contractPoly_zero_order {n : ℕ} {V R : Type*} [Fintype V]
    [CommSemiring R] (e : V ≃ Fin n) (A : Hypermatrix 0 V R) (i : Fin n) :
    contractPoly e A i = 0 := by rfl

/-- Entry formula for `contractPoly` at successor order `k + 1`. -/
@[simp, grind =] theorem contractPoly_apply_succ {k n : ℕ} {V R : Type*} [Fintype V]
    [CommSemiring R] (e : V ≃ Fin n) (A : Hypermatrix (k + 1) V R) (i : Fin n) :
    contractPoly e A i =
      ∑ m : Fin k → V,
        MvPolynomial.C (A (Fin.cons (α := fun _ ↦ V) (e.symm i) m)) *
          ∏ j : Fin k, MvPolynomial.X (e (m j)) := by
  rw [contractPoly_def]

/-- For `1 ≤ r`, `contractPoly e A i` is homogeneous of degree `r - 1`. -/
theorem isHomogeneous_contractPoly {r n : ℕ} (hr : 1 ≤ r) {V R : Type*} [Fintype V]
    [CommSemiring R] (e : V ≃ Fin n) (A : Hypermatrix r V R) (i : Fin n) :
    (contractPoly e A i).IsHomogeneous (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, contractPoly_apply_succ]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ ↦ ?_
  have hprod :
      (∏ j : Fin k, (MvPolynomial.X (e (m j)) : MvPolynomial (Fin n) R)).IsHomogeneous k := by
    have h1 := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin k))
      (fun j ↦ (MvPolynomial.X (e (m j)) : MvPolynomial (Fin n) R)) (fun _ ↦ 1)
      (fun j _ ↦ MvPolynomial.isHomogeneous_X R (e (m j)))
    simpa using h1
  exact hprod.C_mul (A (Fin.cons (α := fun _ ↦ V) (e.symm i) m))

/-- Evaluating `contractPoly e A i` at `x : Fin n → R` equals `contract A (x ∘ e) (e.symm i)`
when `1 ≤ r`. -/
theorem eval_contractPoly {r n : ℕ} (hr : 1 ≤ r) {V R : Type*} [Fintype V] [CommSemiring R]
    (e : V ≃ Fin n) (A : Hypermatrix r V R) (x : Fin n → R) (i : Fin n) :
    MvPolynomial.eval x (contractPoly e A i) = contract A (x ∘ e) (e.symm i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp [contractPoly_apply_succ, contract_apply_succ]

/-- Ring-homomorphism base change commutes with `contractPoly`. -/
theorem map_contractPoly {r n : ℕ} {V R S : Type*} [Fintype V] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (e : V ≃ Fin n) (A : Hypermatrix r V R) (i : Fin n) :
    MvPolynomial.map f (contractPoly e A i) = contractPoly e (fun m ↦ f (A m)) i := by
  cases r with
  | zero => simp
  | succ k => simp [contractPoly_apply_succ, map_sum, map_mul, map_prod]

/-- Additivity of `contractPoly` in the hypermatrix argument. -/
theorem contractPoly_add {r n : ℕ} {V R : Type*} [Fintype V] [CommRing R] (e : V ≃ Fin n)
    (A B : Hypermatrix r V R) (i : Fin n) :
    contractPoly e (A + B) i = contractPoly e A i + contractPoly e B i := by
  cases r with
  | zero => simp
  | succ k => simp [contractPoly_apply_succ, add_mul, Finset.sum_add_distrib]

/-- Subtraction law for `contractPoly` in the hypermatrix argument. -/
theorem contractPoly_sub {r n : ℕ} {V R : Type*} [Fintype V] [CommRing R] (e : V ≃ Fin n)
    (A B : Hypermatrix r V R) (i : Fin n) :
    contractPoly e (A - B) i = contractPoly e A i - contractPoly e B i := by
  cases r with
  | zero => simp
  | succ k => simp [contractPoly_apply_succ, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `contractPoly` in the hypermatrix argument. -/
theorem contractPoly_smul {r n : ℕ} {V R : Type*} [Fintype V] [CommSemiring R] (e : V ≃ Fin n)
    (c : R) (A : Hypermatrix r V R) (i : Fin n) :
    contractPoly e (c • A) i = MvPolynomial.C c * contractPoly e A i := by
  cases r with
  | zero => simp
  | succ k =>
    simp only [contractPoly_apply_succ, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- For `1 ≤ r`, `contractPoly e (unitTensor r V) i` equals the monomial `X i ^ (r - 1)`. -/
theorem contractPoly_unitTensor {r n : ℕ} (hr : 1 ≤ r) {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (e : V ≃ Fin n) (i : Fin n) :
    contractPoly e (unitTensor r V : Hypermatrix r V R) i = MvPolynomial.X i ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, contractPoly_apply_succ]
  rw [Finset.sum_eq_single (fun _ : Fin k ↦ e.symm i)]
  · have hconst :
        (Fin.cons (α := fun _ ↦ V) (e.symm i) (fun _ : Fin k ↦ e.symm i) : Fin (k + 1) → V) =
          fun _ ↦ e.symm i := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    rw [hconst, unitTensor_def, diagonalTensor_const (Nat.succ_pos k)]
    simp [Finset.prod_const]
  · intro m _ hne
    have hnot : ¬ ∀ j : Fin (k + 1),
        Fin.cons (α := fun _ ↦ V) (e.symm i) m j =
          Fin.cons (α := fun _ ↦ V) (e.symm i) m ⟨0, Nat.succ_pos k⟩ := by
      have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, ← consIdx_def, forall_consIdx_eq_iff]
      exact fun hall ↦ hne (funext hall)
    rw [unitTensor_apply_of_pos (Nat.succ_pos k), ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      map_zero, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- At order `r = 2`, `contractPoly e (ofMatrix M)` coincides with `Matrix.toMvPolynomial` of
`Matrix.reindex e e M`. -/
theorem contractPoly_ofMatrix {n : ℕ} {V R : Type*} [Fintype V] [CommSemiring R] (e : V ≃ Fin n)
    (M : Matrix V V R) (i : Fin n) :
    contractPoly e (ofMatrix M) i = (Matrix.reindex e e M).toMvPolynomial i := by
  rw [contractPoly_apply_succ, Matrix.toMvPolynomial_eq_sum_smul_X,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) V).symm, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [ofMatrix_apply, MvPolynomial.smul_eq_C_mul]

/-- Compatibility of `contractPoly` with changing the vertex numbering from `e₁` to `e₂` along the
coordinate permutation `e₁.symm.trans e₂ : Fin n ≃ Fin n`. -/
theorem contractPoly_equiv {r n : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (e₁ e₂ : V ≃ Fin n) (A : Hypermatrix r V R) (i : Fin n) :
    MvPolynomial.rename (e₁.symm.trans e₂)
        (contractPoly e₁ A ((e₂.symm.trans e₁) i)) =
      contractPoly e₂ A i := by
  cases r with
  | zero => simp
  | succ k =>
    simp only [contractPoly_apply_succ, map_sum, map_mul, MvPolynomial.rename_C, map_prod,
      MvPolynomial.rename_X, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Push forward an order-`r` hypermatrix `A : Hypermatrix r V R` along a vertex bijection
`e : V ≃ W`. -/
def pushforward {r : ℕ} {V W R : Type*} (e : V ≃ W) (A : Hypermatrix r V R) :
    Hypermatrix r W R :=
  fun m ↦ A (e.symm ∘ m)

/-- Definitional unfolding of `Hypermatrix.pushforward`. -/
theorem pushforward_def {r : ℕ} {V W R : Type*} (e : V ≃ W) (A : Hypermatrix r V R) :
    A.pushforward e = fun m ↦ A (e.symm ∘ m) := by rfl

/-- Entry formula for `Hypermatrix.pushforward`. -/
@[simp, grind =] theorem pushforward_apply {r : ℕ} {V W R : Type*} (e : V ≃ W)
    (A : Hypermatrix r V R) (m : Fin r → W) : A.pushforward e m = A (e.symm ∘ m) := by rfl

/-- Pushing forward along `Equiv.refl V` is the identity. -/
@[simp] theorem pushforward_refl {r : ℕ} {V R : Type*} (A : Hypermatrix r V R) :
    A.pushforward (Equiv.refl V) = A := by rfl

/-- Composition law for vertex pushforward along `e₁ : U ≃ V` and `e₂ : V ≃ W`. -/
theorem pushforward_trans {r : ℕ} {U V W R : Type*} (e₁ : U ≃ V) (e₂ : V ≃ W)
    (A : Hypermatrix r U R) :
    (A.pushforward e₁).pushforward e₂ = A.pushforward (e₁.trans e₂) := by rfl

/-- Vertex pushforward preserves hypermatrix symmetry. -/
theorem IsSymmetric.pushforward {r : ℕ} {V W R : Type*} (e : V ≃ W) {A : Hypermatrix r V R}
    (hA : A.IsSymmetric) : (A.pushforward e).IsSymmetric := by
  intro σ m; simpa [pushforward_apply, Function.comp_assoc] using hA σ (e.symm ∘ m)

/-- Contraction intertwines with `Hypermatrix.pushforward`. -/
theorem contract_pushforward {r : ℕ} {V W R : Type*} [Fintype V] [Fintype W] [CommSemiring R]
    (e : V ≃ W) (A : Hypermatrix r V R) (x : W → R) (w : W) :
    contract (A.pushforward e) x w = contract A (x ∘ e) (e.symm w) := by
  cases r with
  | zero => simp
  | succ k =>
    rw [contract_apply_succ, contract_apply_succ,
      ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin k)) e)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcons :
        (fun t : Fin (k + 1) ↦
          e.symm (Fin.cons (α := fun _ ↦ W) w
            ((Equiv.arrowCongr (Equiv.refl (Fin k)) e) m) t)) =
          Fin.cons (α := fun _ ↦ V) (e.symm w) m := by
      funext t; refine Fin.cases rfl (fun j ↦ ?_) t; simp
    rw [pushforward_apply, Function.comp_def, hcons]
    rfl

/-- `contractPoly` transforms along vertex bijections `e : V ≃ W` via `e.trans eW`. -/
theorem contractPoly_pushforward {r n : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (e : V ≃ W) (eW : W ≃ Fin n) (A : Hypermatrix r V R) (i : Fin n) :
    contractPoly eW (A.pushforward e) i = contractPoly (e.trans eW) A i := by
  cases r with
  | zero => simp
  | succ k =>
    rw [contractPoly_apply_succ, contractPoly_apply_succ,
      ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin k)) e)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcons :
        (fun t : Fin (k + 1) ↦
          e.symm (Fin.cons (α := fun _ ↦ W) (eW.symm i)
            ((Equiv.arrowCongr (Equiv.refl (Fin k)) e) m) t)) =
          Fin.cons (α := fun _ ↦ V) ((e.trans eW).symm i) m := by
      funext t; refine Fin.cases rfl (fun j ↦ ?_) t; simp
    rw [pushforward_apply, Function.comp_def, hcons]
    rfl

end ContractionPolyAndReindex

/-! ### 2. Shao's bilateral conjugation and general tensor product bridges -/

section ShaoConjugation

/-- Shao's bilateral matrix conjugation `Q 𝒜 Qᵀ` of an order-`r` hypermatrix `A` by a square matrix
`Q`, defined via all-mode multilinear contraction `Matrix.multilinearContract (fun _ ↦ Q) A`. -/
def shaoConj {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R] (Q : Matrix V V R)
    (A : Hypermatrix r V R) : Hypermatrix r V R :=
  Matrix.multilinearContract (fun _ : Fin r ↦ Q) A

/-- Definitional unfolding of `Hypermatrix.shaoConj`. -/
theorem shaoConj_def {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R] (Q : Matrix V V R)
    (A : Hypermatrix r V R) :
    shaoConj Q A = Matrix.multilinearContract (fun _ : Fin r ↦ Q) A := by rfl

/-- Entry formula for `Hypermatrix.shaoConj`:
`(shaoConj Q A) ω = ∑ θ : Fin r → V, (∏ k : Fin r, Q (ω k) (θ k)) * A θ`. -/
@[simp, grind =] theorem shaoConj_apply {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (Q : Matrix V V R) (A : Hypermatrix r V R) (ω : Fin r → V) :
    shaoConj Q A ω = ∑ θ : Fin r → V, (∏ k : Fin r, Q (ω k) (θ k)) * A θ :=
  Matrix.multilinearContract_apply _ A ω

/-- Bilateral conjugation maps the zero hypermatrix `0` to `0`. -/
@[simp] theorem shaoConj_zero {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (Q : Matrix V V R) : shaoConj Q (0 : Hypermatrix r V R) = 0 :=
  Matrix.multilinearContract_zero _

/-- Conjugating by the identity matrix `1` leaves `A` invariant. -/
@[simp] theorem shaoConj_one {r : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Hypermatrix r V R) : shaoConj (1 : Matrix V V R) A = A :=
  Matrix.multilinearContract_one A

/-- Composition law for bilateral conjugation: `shaoConj P (shaoConj Q A) = shaoConj (P * Q) A`. -/
theorem shaoConj_mul {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R] (P Q : Matrix V V R)
    (A : Hypermatrix r V R) : shaoConj P (shaoConj Q A) = shaoConj (P * Q) A :=
  Matrix.multilinearContract_multilinearContract _ _ A

/-- Bilateral conjugation commutes with ring-homomorphism base change. -/
theorem map_shaoConj {r : ℕ} {V R S : Type*} [Fintype V] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (Q : Matrix V V R) (A : Hypermatrix r V R) :
    (fun m ↦ f (shaoConj Q A m)) = shaoConj (Q.map f) (fun m ↦ f (A m)) := by
  funext ω; simp [shaoConj_apply, map_sum, map_mul, map_prod]

/-- Bilateral conjugation preserves additivity in `A`. -/
theorem shaoConj_add {r : ℕ} {V R : Type*} [Fintype V] [CommRing R] (Q : Matrix V V R)
    (A B : Hypermatrix r V R) : shaoConj Q (A + B) = shaoConj Q A + shaoConj Q B :=
  Matrix.multilinearContract_add _ A B

/-- Bilateral conjugation preserves subtraction in `A`. -/
theorem shaoConj_sub {r : ℕ} {V R : Type*} [Fintype V] [CommRing R] (Q : Matrix V V R)
    (A B : Hypermatrix r V R) : shaoConj Q (A - B) = shaoConj Q A - shaoConj Q B :=
  Matrix.multilinearContract_sub _ A B

/-- Bilateral conjugation commutes with scalar multiplication in `A`. -/
theorem shaoConj_smul {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R] (Q : Matrix V V R)
    (c : R) (A : Hypermatrix r V R) : shaoConj Q (c • A) = c • shaoConj Q A :=
  Matrix.multilinearContract_smul _ c A

/-- Bilateral conjugation `Q 𝒜 Qᵀ` preserves hypermatrix symmetry. -/
theorem IsSymmetric.shaoConj {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    {Q : Matrix V V R} {A : Hypermatrix r V R} (hA : A.IsSymmetric) :
    (shaoConj Q A).IsSymmetric := by
  intro σ ω
  rw [shaoConj_apply, shaoConj_apply, ← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl V))]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hθ : Equiv.arrowCongr σ.symm (Equiv.refl V) θ = θ ∘ σ := by
    ext k; simp
  have hprod : (∏ k : Fin r, Q (ω (σ k)) (θ (σ k))) = ∏ k : Fin r, Q (ω k) (θ k) :=
    Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)
  rw [hθ, hA σ θ]
  exact congrArg (· * A θ) hprod

/-- At order `r = 2`, bilateral conjugation `shaoConj Q (ofMatrix M)` coincides with matrix
congruence `ofMatrix (Q * M * Qᵀ)`. -/
theorem shaoConj_ofMatrix {V R : Type*} [Fintype V] [CommSemiring R] (Q M : Matrix V V R) :
    shaoConj Q (ofMatrix M) = ofMatrix (Q * M * Qᵀ) := by
  funext m
  rw [shaoConj_apply, ofMatrix_apply, ← Equiv.sum_comp equivCons, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, equivCons_apply,
    consIdx_def, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, ofMatrix_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) V).symm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hb : (Equiv.funUnique (Fin 1) V).symm b 0 = b := rfl
  rw [hb]
  ring

/-- Shao's general product of `A : Hypermatrix (k + 1) V R` with the order-1 vector tensor
`vecToTensor x`, cast from order `k * 0 + 1` to `1`, equals `vecToTensor (contract A x)`. -/
theorem generalMulTensor_vecToTensor_eq {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix (k + 1) V R) (x : V → R) :
    castOrder (by simp : k * 0 + 1 = 1) (generalMulTensor A (vecToTensor x)) =
      vecToTensor (contract A x) := by
  funext m
  have hm0 : m (Fin.cast (by simp : k * 0 + 1 = 1) 0) = m 0 := rfl
  rw [castOrder_apply, generalMulTensor_apply, Function.comp_apply, hm0,
    generalMul_vecToTensor, vecToTensor_apply]

/-- Evaluating Shao's general product of `A : Hypermatrix (k + 1) V R` with the order-1 tensor
`fun m : Fin 1 → V ↦ x (m 0)` (cast from `k * 0 + 1` to `1`) at `fun _ ↦ i` yields
`contract A x i`. -/
theorem generalMulTensor_vecToTensor_apply {k : ℕ} {V R : Type*} [Fintype V]
    [CommSemiring R] (A : Hypermatrix (k + 1) V R) (x : V → R) (i : V) :
    castOrder (by simp : k * 0 + 1 = 1)
        (generalMulTensor A (fun m : Fin 1 → V ↦ x (m 0))) (fun _ ↦ i) =
      contract A x i := by
  rw [← vecToTensor_def, generalMulTensor_vecToTensor_eq, vecToTensor_apply]

/-- For positive order `k + 1`, `shaoConj Q A` coincides with Shao's iterated general tensor
product `(Q * A) * Qᵀ` via `generalMulTensor`. -/
theorem shaoConj_eq_generalMulTensor {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (Q : Matrix V V R) (A : Hypermatrix (k + 1) V R) :
    shaoConj Q A =
      castOrder (by ring : k * 1 + 1 = k + 1)
        (generalMulTensor
          (castOrder (by ring : 1 * k + 1 = k + 1) (generalMulTensor (ofMatrix Q) A))
          (ofMatrix Qᵀ)) := by
  funext ω
  rw [castOrder_apply, generalMulTensor_apply, generalMul_def]
  have h0 : (ω ∘ Fin.cast (by ring : k * 1 + 1 = k + 1)) 0 = ω 0 := rfl
  have hsuc : ∀ t : Fin k,
      (ω ∘ Fin.cast (by ring : k * 1 + 1 = k + 1)) (finProdFinEquiv (t, 0)).succ = ω t.succ := by
    intro t
    simp only [Function.comp_apply]
    congr 1; apply Fin.ext
    change (finProdFinEquiv (t, (0 : Fin 1))).val + 1 = t.val + 1
    simp [finProdFinEquiv]
  have hL : ∀ m : Fin k → V,
      castOrder (by ring : 1 * k + 1 = k + 1) (generalMulTensor (ofMatrix Q) A)
          (Fin.cons (α := fun _ ↦ V) (ω 0) m) =
        ∑ j₀ : V, Q (ω 0) j₀ * A (Fin.cons (α := fun _ ↦ V) j₀ m) := fun m ↦ by
    rw [castOrder_apply, generalMulTensor_apply, generalMul_def,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) V).symm]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    have hhead : (Fin.cons (α := fun _ ↦ V) (ω 0) m ∘ Fin.cast (by ring : 1 * k + 1 = k + 1)) 0 =
        ω 0 := rfl
    rw [hhead, Fin.prod_univ_one]
    simp only [ofMatrix_apply, Function.comp_apply, Equiv.funUnique_symm_apply, Unique.eq_default,
      Fin.cons_zero, Fin.cons_one]
    refine congrArg (Q (ω 0) j₀ * A ·) (funext fun l ↦ ?_)
    refine Fin.cases rfl (fun t ↦ ?_) l
    have hidx : Fin.cast (by ring : 1 * k + 1 = k + 1) (finProdFinEquiv ((0 : Fin 1), t)).succ =
        t.succ := by
      apply Fin.ext; simp [finProdFinEquiv]
    simp only [Fin.cons_succ]
    exact congrArg (Fin.cons (α := fun _ ↦ V) (ω 0) m) hidx
  rw [h0]
  have hrhs : ∀ m : Fin k → V,
      (∏ j : Fin k, ofMatrix Qᵀ
        (Fin.cons (α := fun _ ↦ V) (m j)
          (fun l : Fin 1 ↦ (ω ∘ Fin.cast (by ring : k * 1 + 1 = k + 1))
            (finProdFinEquiv (j, l)).succ))) =
        ∏ j : Fin k, Q (ω j.succ) (m j) := fun m ↦ by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj := hsuc j
    simp only [ofMatrix_apply, Matrix.transpose_apply, Fin.cons_zero, Fin.cons_one]
    rw [show (0 : Fin 1) = (0 : Fin 1) from rfl, hj]
  simp_rw [hL, hrhs, Finset.sum_mul]
  rw [Finset.sum_comm, shaoConj_apply, ← Equiv.sum_comp equivCons, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [equivCons_apply, consIdx_def, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Contraction intertwines with bilateral conjugation via
`contract (shaoConj Q A) x = Q *ᵥ contract A (Qᵀ *ᵥ x)`. -/
theorem contract_shaoConj {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (Q : Matrix V V R) (A : Hypermatrix r V R) (x : V → R) :
    contract (shaoConj Q A) x = Q *ᵥ contract A (Qᵀ *ᵥ x) := by
  cases r with
  | zero => funext i; simp [Matrix.mulVec, dotProduct]
  | succ k =>
    funext i
    rw [contract_apply_succ, Matrix.mulVec, dotProduct]
    simp_rw [shaoConj_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Equiv.sum_comp equivCons, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [contract_apply_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [equivCons_apply, consIdx_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hprod_sum :
        (∑ m : Fin k → V, (∏ t : Fin k, Q (m t) (τ t)) * ∏ t : Fin k, x (m t)) =
          ∏ t : Fin k, (Qᵀ *ᵥ x) (τ t) := by
      have h1 : ∀ m : Fin k → V,
          (∏ t : Fin k, Q (m t) (τ t)) * (∏ t : Fin k, x (m t)) =
            ∏ t : Fin k, Qᵀ (τ t) (m t) * x (m t) := fun m ↦ by
        rw [← Finset.prod_mul_distrib]; rfl
      simp_rw [h1]
      simpa [Fintype.piFinset_univ, Matrix.mulVec, dotProduct] using
        (Fintype.prod_sum fun t v ↦ Qᵀ (τ t) v * x v).symm
    calc (∑ m : Fin k → V,
            (Q i j₀ * ∏ t : Fin k, Q (m t) (τ t)) *
              A (Fin.cons (α := fun _ ↦ V) j₀ τ) * ∏ t : Fin k, x (m t))
        = Q i j₀ * A (Fin.cons (α := fun _ ↦ V) j₀ τ) *
            ∑ m : Fin k → V, (∏ t : Fin k, Q (m t) (τ t)) * ∏ t : Fin k, x (m t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = Q i j₀ *
            (A (Fin.cons (α := fun _ ↦ V) j₀ τ) * ∏ t : Fin k, (Qᵀ *ᵥ x) (τ t)) := by
          rw [hprod_sum]; ring

/-- Polynomial contraction of `shaoConj Q A` transforms via left matrix multiplication by
`Q_e := Matrix.reindex e e Q` and right variable substitution by `Q_eᵀ`. -/
theorem contractPoly_shaoConj {r n : ℕ} (hr : 1 ≤ r) {V R : Type*} [Fintype V] [CommSemiring R]
    (e : V ≃ Fin n) (Q : Matrix V V R) (A : Hypermatrix r V R) (i : Fin n) :
    contractPoly e (shaoConj Q A) i =
      ∑ a : Fin n, MvPolynomial.C ((Matrix.reindex e e Q) i a) *
        MvPolynomial.linearSubst (Matrix.reindex e e Q)ᵀ (contractPoly e A a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [contractPoly_apply_succ]
  simp_rw [shaoConj_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Equiv.sum_comp equivCons, Fintype.sum_prod_type]
  symm
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  simp only [contractPoly_apply_succ, map_sum, map_mul, map_prod, MvPolynomial.linearSubst_eq_aeval,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.symm_apply_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hprod_sum :
      (∏ t : Fin k, ∑ b : Fin n,
          MvPolynomial.C (Q (e.symm b) (τ t)) * MvPolynomial.X b) =
        ∑ m : Fin k → V,
          MvPolynomial.C (∏ t : Fin k, Q (m t) (τ t)) * ∏ t : Fin k, MvPolynomial.X (e (m t)) := by
    rw [Fintype.prod_sum, ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin k)) e)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Function.comp_apply, e.symm_apply_apply, Finset.prod_mul_distrib, map_prod]
  rw [hprod_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [equivCons_apply, consIdx_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [map_prod]
  ring

end ShaoConjugation

/-! ### 3. Permutation invariance vs. orthogonal non-invariance of the unit hypermatrix -/

section UnitTensorWitnesses

/-- The `2 × 2` Givens rotation matrix `Matrix.givensFinTwo` satisfies `Q * Qᵀ = 1`. -/
theorem givensFinTwo_mul_transpose :
    Matrix.givensFinTwo * Matrix.givensFinTwoᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.givensFinTwo_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Conjugating the order-3 unit hypermatrix on `Fin 2` over `ℝ` by `Matrix.givensFinTwo` yields
`-37 / 125` at `(0, 0, 0)` and hence does not preserve `unitTensor 3 (Fin 2)`. -/
theorem shaoConj_givensFinTwo_unitTensor_three_ne :
    shaoConj Matrix.givensFinTwo (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ) ≠
      unitTensor 3 (Fin 2) := by
  intro heq
  have h0 := congrFun heq (fun _ ↦ 0)
  rw [shaoConj_apply] at h0
  conv_rhs at h0 => rw [unitTensor_def, diagonalTensor_const (by decide : 0 < 3)]
  have hsum :
      (∑ θ : Fin 3 → Fin 2,
        (∏ k : Fin 3, Matrix.givensFinTwo 0 (θ k)) *
          (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ) θ) =
        Matrix.givensFinTwo 0 0 ^ 3 + Matrix.givensFinTwo 0 1 ^ 3 := by
    have hsplit : (Finset.univ : Finset (Fin 3 → Fin 2)) =
        insert (fun _ ↦ 0) (insert (fun _ ↦ 1)
          (Finset.univ.filter fun θ : Fin 3 → Fin 2 ↦ θ ≠ (fun _ ↦ 0) ∧ θ ≠ (fun _ ↦ 1))) := by
      ext θ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]; tauto
    rw [hsplit, Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro (h | ⟨h, _⟩); exacts [zero_ne_one (congrFun h 0), h rfl]),
      Finset.sum_insert (by simp)]
    have hrest :
        (∑ θ ∈ Finset.univ.filter (fun θ : Fin 3 → Fin 2 ↦ θ ≠ (fun _ ↦ 0) ∧ θ ≠ (fun _ ↦ 1)),
          (∏ k : Fin 3, Matrix.givensFinTwo 0 (θ k)) *
            (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ) θ) = 0 := by
      refine Finset.sum_eq_zero fun θ hθ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
      have hnot : ¬ ∀ j : Fin 3, θ j = θ ⟨0, by decide⟩ := by
        intro hall
        by_cases hc0 : θ ⟨0, by decide⟩ = 0
        · exact hθ.1 (funext fun j ↦ (hall j).trans hc0)
        · have hc1 : θ ⟨0, by decide⟩ = 1 := by
            apply Fin.ext
            have hlt := (θ ⟨0, by decide⟩).isLt
            have hne0 : (θ ⟨0, by decide⟩ : ℕ) ≠ 0 := fun h ↦ hc0 (Fin.ext h)
            omega
          exact hθ.2 (funext fun j ↦ (hall j).trans hc1)
      rw [unitTensor_apply_of_pos (by decide : 0 < 3),
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
    rw [hrest, add_zero, unitTensor_def, diagonalTensor_const (by decide : 0 < 3),
      diagonalTensor_const (by decide : 0 < 3)]
    simp [Finset.prod_const]
  rw [hsum] at h0
  simp only [Matrix.givensFinTwo_def, Matrix.of_apply, ↓reduceIte] at h0
  norm_num at h0

/-- Concrete real orthogonal matrix `Q` (`Q * Qᵀ = 1`) not fixing `unitTensor 3 (Fin 2)`. -/
theorem exists_orthogonal_shaoConj_unitTensor_three_ne :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q * Qᵀ = 1 ∧
      shaoConj Q (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ) ≠ unitTensor 3 (Fin 2) :=
  ⟨Matrix.givensFinTwo, givensFinTwo_mul_transpose, shaoConj_givensFinTwo_unitTensor_three_ne⟩

/-- Every permutation matrix `σ.permMatrix R` satisfies `P * Pᵀ = 1`. -/
theorem permMatrix_mul_transpose {V R : Type*} [Fintype V] [DecidableEq V] [NonAssocSemiring R]
    (σ : Equiv.Perm V) : σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Conjugating any hypermatrix `A` by a permutation matrix `σ.permMatrix R` acts by index
precomposition `ω ↦ A (σ ∘ ω)`. -/
theorem shaoConj_permMatrix {r : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (σ : Equiv.Perm V) (A : Hypermatrix r V R) :
    shaoConj (σ.permMatrix R) A = A.pushforward σ.symm := by
  funext ω
  rw [shaoConj_apply, pushforward_apply, Equiv.symm_symm]
  rw [Finset.sum_eq_single (σ ∘ ω)]
  · have h1 : (∏ k : Fin r, (σ.permMatrix R) (ω k) ((σ ∘ ω) k)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp [PEquiv.toMatrix_apply]
    rw [h1, one_mul]
  · intro θ _ hne
    have hex : ∃ k : Fin r, θ k ≠ σ (ω k) := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    have h0 : (∏ k : Fin r, (σ.permMatrix R) (ω k) (θ k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [PEquiv.toMatrix_apply, hk₀.symm])
    rw [h0, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Every permutation matrix `σ.permMatrix R` fixes the unit hypermatrix `unitTensor r V` under
Shao conjugation. -/
@[simp] theorem shaoConj_permMatrix_unitTensor {r : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (σ : Equiv.Perm V) :
    shaoConj (σ.permMatrix R) (unitTensor r V : Hypermatrix r V R) = unitTensor r V := by
  funext ω
  rw [shaoConj_permMatrix, pushforward_apply, Equiv.symm_symm]
  by_cases hr : 0 < r
  · rw [unitTensor_apply_of_pos hr, unitTensor_apply_of_pos hr]
    simp
  · simp [unitTensor_apply, hr]

end UnitTensorWitnesses

end Hypermatrix
