module

public import PaperLib.Algebra.Lie.Witt.SemiDirect
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Larsson's Tensor Field Modules over $A \rtimes \mathrm{Der}_K(A)$

Given a commutative ring $K$, $n \in \mathbb{N}$, a $\mathfrak{gl}_n(K)$-module $M$, and a weight
parameter $\alpha \in K^n$, Larsson's tensor field module $F^\alpha(M) = M \otimes_K A$ over the
semidirect product $A \rtimes \mathcal{W}_n$ ($A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$,
$\mathcal{W}_n = \mathrm{Der}_K(A)$) is endowed with the associative $A$-action
$t^r \cdot (v \otimes t^m) = v \otimes t^{m+r}$ and derivation action
$$D(u, r) \cdot (v \otimes t^m) = (u, m + \alpha)(v \otimes t^{m+r}) +
  \sum_{i, j} u_i r_j (E_{j,i} \cdot v) \otimes t^{m+r}.$$

## Main declarations

* `Derivation.LarssonTensorField`: wrapper type around `M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ)`
  carrying the canonical $A \rtimes \mathcal{W}_n$ Lie module and associative $A$-module instances.
* `Derivation.LarssonTensorField.wittMonomial_lie_tmul`,
  `Derivation.LarssonTensorField.wittSemiDirectDeriv_lie_tmul`: explicit action formulas on
  monomial tensors $v \otimes t^m$.
* `Derivation.LarssonTensorField.weightSpaceEquiv`: identification of each $\mathbb{Z}^n$-shifted
  Cartan weight space $F^\alpha(M)_{\lambda_{\alpha+m}}$ with $M$.
* `Derivation.LarssonTensorField.isIrreducible_larssonTensorField`: irreducibility of $F^\alpha(M)$
  when $K$ is a field of characteristic zero and $M$ is irreducible over $\mathfrak{gl}_n(K)$.

## References

* T. A. Larsson, *Conformal fields: A class of representations of $\mathrm{Vect}(N)$*,
  Int. J. Mod. Phys. A **7** (1992), 6493–6508.
* S. Eswara Rao, *Partial classification of modules for Lie-algebra of diffeomorphisms of
  $d$-dimensional torus*, J. Math. Phys. **45** (2004), 3322–3333.
* Priyanshu Chakraborty, S. Eswara Rao, *Partial classification of irreducible modules for
  loop-Witt algebras*, arXiv:2105.03722 (2021) (source licensed under CC0 1.0).
-/

public section
open scoped TensorProduct
namespace Derivation
attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev LAlg (K : Type*) (n : ℕ) [CommSemiring K] := AddMonoidAlgebra K (Fin n → ℤ)

private abbrev WDer (K : Type*) (n : ℕ) [CommRing K] :=
  Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))

/-- Larsson's tensor field module $F^\alpha(M) = M \otimes_K K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$
over `wittSemiDirect K n` associated with a $\mathfrak{gl}_n(K)$-module `M` and shift
`α : Fin n → K`. -/
@[ext]
structure LarssonTensorField (K : Type*) (n : ℕ) (M : Type*) (α : Fin n → K)
    [CommRing K] [AddCommGroup M] [Module K M] where
  /-- Underlying element of the tensor product $M \otimes_K A$. -/
  toTensor : M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ)

namespace LarssonTensorField

noncomputable section

section BasicInstances

variable {K : Type*} {n : ℕ} {M : Type*} {α : Fin n → K}
  [CommRing K] [AddCommGroup M] [Module K M]

instance : Zero (LarssonTensorField K n M α) := ⟨⟨0⟩⟩

instance : Add (LarssonTensorField K n M α) := ⟨fun x y ↦ ⟨x.toTensor + y.toTensor⟩⟩

instance : Neg (LarssonTensorField K n M α) := ⟨fun x ↦ ⟨-x.toTensor⟩⟩

instance : Sub (LarssonTensorField K n M α) := ⟨fun x y ↦ ⟨x.toTensor - y.toTensor⟩⟩

instance : SMul ℕ (LarssonTensorField K n M α) := ⟨fun c x ↦ ⟨c • x.toTensor⟩⟩

instance : SMul ℤ (LarssonTensorField K n M α) := ⟨fun c x ↦ ⟨c • x.toTensor⟩⟩

instance : SMul K (LarssonTensorField K n M α) := ⟨fun c x ↦ ⟨c • x.toTensor⟩⟩

instance : AddCommGroup (LarssonTensorField K n M α) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul z a := z • a
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.toTensor
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.toTensor
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

instance : Module K (LarssonTensorField K n M α) where
  one_smul a := by ext; exact one_smul _ _
  mul_smul c d a := by ext; exact mul_smul _ _ _
  smul_zero c := by ext; exact smul_zero _
  smul_add c a b := by ext; exact smul_add _ _ _
  add_smul c d a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

/-- Elementary tensor $v \otimes f$ inside `LarssonTensorField K n M α`. -/
noncomputable def tmul (v : M) (f : AddMonoidAlgebra K (Fin n → ℤ)) :
    LarssonTensorField K n M α := ⟨v ⊗ₜ[K] f⟩

@[simp] theorem toTensor_tmul (v : M) (f : AddMonoidAlgebra K (Fin n → ℤ)) :
    (tmul (α := α) v f).toTensor = v ⊗ₜ[K] f := by simp [tmul]

@[simp] theorem toTensor_zero : (0 : LarssonTensorField K n M α).toTensor = 0 := rfl

@[simp] theorem toTensor_add (x y : LarssonTensorField K n M α) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp] theorem toTensor_sub (x y : LarssonTensorField K n M α) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

@[simp] theorem toTensor_neg (x : LarssonTensorField K n M α) : (-x).toTensor = -x.toTensor := rfl

@[simp] theorem toTensor_smul (c : K) (x : LarssonTensorField K n M α) :
    (c • x).toTensor = c • x.toTensor := rfl

/-- Canonical `K`-linear equivalence between `LarssonTensorField K n M α` and
`M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ)`. -/
def linearEquiv : LarssonTensorField K n M α ≃ₗ[K] M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ) where
  toFun := toTensor; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun t := ⟨t⟩; left_inv _ := rfl; right_inv _ := rfl

instance [Module.Free K M] : Module.Free K (LarssonTensorField K n M α) :=
  Module.Free.of_equiv linearEquiv.symm

instance : Module (AddMonoidAlgebra K (Fin n → ℤ)) (LarssonTensorField K n M α) where
  smul a x := ⟨LinearMap.lTensor M (LinearMap.mulLeft K a) x.toTensor⟩
  one_smul x := by
    ext; change LinearMap.lTensor M (LinearMap.mulLeft K 1) x.toTensor = x.toTensor
    simp [LinearMap.mulLeft_one]
  mul_smul a b x := by
    ext; rcases x with ⟨t⟩
    change LinearMap.lTensor M (LinearMap.mulLeft K (a * b)) t =
      LinearMap.lTensor M (LinearMap.mulLeft K a) (LinearMap.lTensor M (LinearMap.mulLeft K b) t)
    induction t using TensorProduct.inductionOn with
    | tmul v f => simp
    | add u w hu hw => simp only [_root_.map_add, hu, hw]
  smul_zero a := by ext; change LinearMap.lTensor M (LinearMap.mulLeft K a) 0 = 0; simp
  smul_add a x y := by
    ext; change LinearMap.lTensor M (LinearMap.mulLeft K a) (x.toTensor + y.toTensor) =
      LinearMap.lTensor M (LinearMap.mulLeft K a) x.toTensor +
        LinearMap.lTensor M (LinearMap.mulLeft K a) y.toTensor; simp
  add_smul a b x := by
    ext; rcases x with ⟨t⟩
    change LinearMap.lTensor M (LinearMap.mulLeft K (a + b)) t =
      LinearMap.lTensor M (LinearMap.mulLeft K a) t +
        LinearMap.lTensor M (LinearMap.mulLeft K b) t
    induction t using TensorProduct.inductionOn with
    | tmul v f => simp [add_mul, TensorProduct.tmul_add]
    | add u w hu hw => simp only [_root_.map_add, hu, hw]; abel
  zero_smul x := by
    ext; rcases x with ⟨t⟩
    change LinearMap.lTensor M (LinearMap.mulLeft K 0) t = 0
    induction t using TensorProduct.inductionOn with
    | tmul v f => simp
    | add u w hu hw => simp only [_root_.map_add, hu, hw, add_zero]

instance : IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) (LarssonTensorField K n M α) where
  smul_assoc c a x := by
    ext; rcases x with ⟨t⟩
    change LinearMap.lTensor M (LinearMap.mulLeft K (c • a)) t =
      c • LinearMap.lTensor M (LinearMap.mulLeft K a) t
    induction t using TensorProduct.inductionOn with
    | tmul v f => simp [TensorProduct.smul_tmul']
    | add u w hu hw => simp [hu, hw]

@[simp] theorem smul_laurent_tmul (a f : AddMonoidAlgebra K (Fin n → ℤ)) (v : M) :
    a • tmul (α := α) v f = tmul v (a * f) := by
  ext; change LinearMap.lTensor M (LinearMap.mulLeft K a) (tmul (α := α) v f).toTensor =
    (tmul (α := α) v (a * f)).toTensor; simp [toTensor_tmul]

end BasicInstances

section LieAction

variable {K : Type*} {n : ℕ} {M : Type*} {α : Fin n → K}
  [CommRing K] [AddCommGroup M] [Module K M]
  [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]

private noncomputable def eVec (i : Fin n) : Fin n → ℤ := Pi.single i 1

private noncomputable def derivCoeff (δ : WDer K n) (i : Fin n) : LAlg K n :=
  AddMonoidAlgebra.single (-eVec i) (1 : K) * δ (AddMonoidAlgebra.single (eVec i) 1)

private noncomputable def matOfEnd (A : Matrix (Fin n) (Fin n) K) : M →ₗ[K] M where
  toFun v := ⁅A, v⁆
  map_add' _ _ := lie_add _ _ _
  map_smul' c v := lie_smul c A v

/-- Internal derivation-endomorphism defining the $\mathcal{W}_n$-action on
$M \otimes_K K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$. -/
noncomputable def derivActionEnd (α : Fin n → K)
    (δ : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    (M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ)) →ₗ[K] (M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ)) :=
  LinearMap.lTensor M δ.toLinearMap +
    ∑ i : Fin n, α i • LinearMap.lTensor M (LinearMap.mulLeft K (derivCoeff δ i)) +
    ∑ i : Fin n, ∑ j : Fin n,
      TensorProduct.map (matOfEnd (Matrix.single j i (1 : K)))
        (LinearMap.mulLeft K (wittBasisDeriv j 0 (derivCoeff δ i)))

private theorem derivActionEnd_tmul (α : Fin n → K) (δ : WDer K n) (v : M) (f : LAlg K n) :
    derivActionEnd α δ (v ⊗ₜ[K] f) =
      v ⊗ₜ[K] δ f +
      ∑ i : Fin n, α i • (v ⊗ₜ[K] (derivCoeff δ i * f)) +
      ∑ i : Fin n, ∑ j : Fin n,
        ⁅Matrix.single j i (1 : K), v⁆ ⊗ₜ[K] (wittBasisDeriv j 0 (derivCoeff δ i) * f) := by
  simp [derivActionEnd, LinearMap.sum_apply, matOfEnd]

private theorem derivCoeff_wittDeriv (u : Fin n → K) (r : Fin n → ℤ) (i : Fin n) :
    derivCoeff (wittDeriv u r) i = u i • AddMonoidAlgebra.single r (1 : K) := by
  have hcast : (fun k : Fin n ↦ ((eVec i k : K))) = (Pi.single i 1 : Fin n → K) := by
    ext k; by_cases hki : k = i <;> simp [eVec, hki]
  simp only [derivCoeff, wittDeriv_apply_single, hcast, dotProduct_single, mul_one,
    mul_smul_comm, AddMonoidAlgebra.single_mul_single]
  have h0 : -eVec i + (r + eVec i) = r := by
    rw [add_comm r (eVec i), ← add_assoc, neg_add_cancel, zero_add]
  rw [h0]

private theorem derivActionEnd_wittDeriv_tmul (α : Fin n → K) (u : Fin n → K) (r m : Fin n → ℤ)
    (v : M) :
    derivActionEnd α (wittDeriv u r) (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K)) =
      (u ⬝ᵥ (fun i ↦ (m i : K) + α i)) • (v ⊗ₜ[K] AddMonoidAlgebra.single (m + r) (1 : K)) +
      ∑ i : Fin n, ∑ j : Fin n, (u i * (r j : K)) •
        (⁅Matrix.single j i (1 : K), v⁆ ⊗ₜ[K] AddMonoidAlgebra.single (m + r) (1 : K)) := by
  rw [derivActionEnd_tmul]
  have h1 : v ⊗ₜ[K] wittDeriv u r (AddMonoidAlgebra.single m (1 : K)) =
      (u ⬝ᵥ fun i ↦ (m i : K)) • (v ⊗ₜ[K] AddMonoidAlgebra.single (m + r) (1 : K)) := by
    rw [wittDeriv_apply_single, TensorProduct.tmul_smul, add_comm r m]
  have h2 : ∑ i : Fin n, α i • (v ⊗ₜ[K] (derivCoeff (wittDeriv u r) i *
      AddMonoidAlgebra.single m (1 : K))) =
      (u ⬝ᵥ α) • (v ⊗ₜ[K] AddMonoidAlgebra.single (m + r) (1 : K)) := by
    simp_rw [derivCoeff_wittDeriv, smul_mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul,
      add_comm r m, TensorProduct.tmul_smul, smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ i : Fin n, ∑ j : Fin n,
      ⁅Matrix.single j i (1 : K), v⁆ ⊗ₜ[K]
        (wittBasisDeriv j 0 (derivCoeff (wittDeriv u r) i) * AddMonoidAlgebra.single m (1 : K)) =
      ∑ i : Fin n, ∑ j : Fin n, (u i * (r j : K)) •
        (⁅Matrix.single j i (1 : K), v⁆ ⊗ₜ[K] AddMonoidAlgebra.single (m + r) (1 : K)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [derivCoeff_wittDeriv, Derivation.map_smul, wittBasisDeriv_apply_single, zero_add,
      smul_mul_assoc, smul_mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, add_comm r m,
      ← TensorProduct.tmul_smul, smul_smul]
  rw [h1, h2, h3, ← add_smul]
  congr 2
  simp only [dotProduct]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem derivActionEnd_add (α : Fin n → K) (δ η : WDer K n) (t : M ⊗[K] LAlg K n) :
    derivActionEnd α (δ + η) t = derivActionEnd α δ t + derivActionEnd α η t := by
  induction t using TensorProduct.inductionOn with
  | tmul v f =>
    simp only [derivActionEnd_tmul, derivCoeff, add_apply, mul_add, _root_.map_add,
      TensorProduct.tmul_add, smul_add, Finset.sum_add_distrib, add_mul]
    abel
  | add x y hx hy => simp [hx, hy]; abel

private theorem derivActionEnd_smul (α : Fin n → K) (c : K) (δ : WDer K n) (t : M ⊗[K] LAlg K n) :
    derivActionEnd α (c • δ) t = c • derivActionEnd α δ t := by
  induction t using TensorProduct.inductionOn with
  | tmul v f =>
    simp only [derivActionEnd_tmul, derivCoeff, smul_apply, mul_smul_comm,
      Derivation.map_smul, smul_mul_assoc, TensorProduct.tmul_smul, smul_comm c,
      Finset.smul_sum, smul_add]
  | add x y hx hy => simp [hx, hy]

private theorem derivActionEnd_mul_comm_wittDeriv (α : Fin n → K) (u : Fin n → K)
    (r s : Fin n → ℤ) (v : M) (f : LAlg K n) :
    derivActionEnd α (wittDeriv u r) (v ⊗ₜ[K] (AddMonoidAlgebra.single s (1 : K) * f)) -
      LinearMap.lTensor M (LinearMap.mulLeft K (AddMonoidAlgebra.single s (1 : K)))
        (derivActionEnd α (wittDeriv u r) (v ⊗ₜ[K] f)) =
      v ⊗ₜ[K] (wittDeriv u r (AddMonoidAlgebra.single s (1 : K)) * f) := by
  simp only [derivActionEnd_tmul, leibniz, smul_eq_mul, TensorProduct.tmul_add, ← mul_assoc,
    LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, _root_.map_add, _root_.map_smul, map_sum,
    sub_eq_add_neg, neg_add_rev, mul_comm (AddMonoidAlgebra.single s (1 : K))]
  rw [mul_comm f (wittDeriv u r (AddMonoidAlgebra.single s (1 : K)))]
  abel_nf

private theorem derivActionEnd_lie_wittDeriv_tmul (α : Fin n → K) (u w : Fin n → K)
    (r s m : Fin n → ℤ) (v : M) :
    derivActionEnd α (wittDeriv u r)
        (derivActionEnd α (wittDeriv w s) (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) -
      derivActionEnd α (wittDeriv w s)
        (derivActionEnd α (wittDeriv u r) (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) =
      derivActionEnd α ⁅wittDeriv u r, wittDeriv w s⁆
        (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K)) := by
  have step (a b : Fin n → K) (p q : Fin n → ℤ) :
      derivActionEnd α (wittDeriv a p)
        (derivActionEnd α (wittDeriv b q) (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) =
      ((b ⬝ᵥ fun i ↦ (m i : K) + α i) * (a ⬝ᵥ fun i ↦ ((m + q) i : K) + α i)) •
        (v ⊗ₜ[K] AddMonoidAlgebra.single (m + q + p) (1 : K)) +
      ∑ i : Fin n, ∑ j : Fin n,
        ((b ⬝ᵥ fun k ↦ (m k : K) + α k) * (a i * (p j : K))) •
          (⁅Matrix.single j i (1 : K), v⁆ ⊗ₜ[K] AddMonoidAlgebra.single (m + q + p) (1 : K)) +
      ∑ k : Fin n, ∑ l : Fin n,
        ((b k * (q l : K)) * (a ⬝ᵥ fun i ↦ ((m + q) i : K) + α i)) •
          (⁅Matrix.single l k (1 : K), v⁆ ⊗ₜ[K] AddMonoidAlgebra.single (m + q + p) (1 : K)) +
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (a i * (p j : K) * (b k * (q l : K))) •
          (⁅Matrix.single j i (1 : K), ⁅Matrix.single l k (1 : K), v⁆⁆ ⊗ₜ[K]
            AddMonoidAlgebra.single (m + q + p) (1 : K)) := by
    rw [derivActionEnd_wittDeriv_tmul, _root_.map_add, _root_.map_smul, map_sum]
    simp_rw [map_sum, _root_.map_smul, derivActionEnd_wittDeriv_tmul, smul_add, smul_smul,
      Finset.smul_sum, Finset.sum_add_distrib]
    simp only [add_assoc, smul_smul]
    rw [add_left_cancel_iff, add_left_cancel_iff]
    refine congrArg₂ (· + ·) rfl ?_
    let g : (Fin n × Fin n) → (Fin n × Fin n) → M ⊗[K] LAlg K n :=
      fun u₁ u₂ ↦ (b u₁.1 * (q u₁.2 : K) * (a u₂.1 * (p u₂.2 : K))) •
        (⁅Matrix.single u₂.2 u₂.1 (1 : K), ⁅Matrix.single u₁.2 u₁.1 (1 : K), v⁆⁆ ⊗ₜ[K]
          AddMonoidAlgebra.single (m + (q + p)) (1 : K))
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (b i * (q j : K) * (a k * (p l : K))) •
            (⁅Matrix.single l k (1 : K), ⁅Matrix.single j i (1 : K), v⁆⁆ ⊗ₜ[K]
              AddMonoidAlgebra.single (m + (q + p)) (1 : K)) =
        ∑ u₁ : Fin n × Fin n, ∑ u₂ : Fin n × Fin n, g u₁ u₂ := by
      simp only [g, Fintype.sum_prod_type]
    have h2 :
        ∑ u₂ : Fin n × Fin n, ∑ u₁ : Fin n × Fin n, g u₁ u₂ =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (a i * (p j : K) * (b k * (q l : K))) •
            (⁅Matrix.single j i (1 : K), ⁅Matrix.single l k (1 : K), v⁆⁆ ⊗ₜ[K]
              AddMonoidAlgebra.single (m + (q + p)) (1 : K)) := by
      simp only [g, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1; ring
    rw [h1, Finset.sum_comm, h2]
  have hcomm_add : m + s + r = m + (r + s) := by abel
  have hcomm_add' : m + r + s = m + (r + s) := by abel
  rw [step u w r s, step w u s r, hcomm_add, hcomm_add', lie_wittDeriv,
    derivActionEnd_wittDeriv_tmul]
  have hscal :
      ((w ⬝ᵥ fun i ↦ (m i : K) + α i) * (u ⬝ᵥ fun i ↦ ((m + s) i : K) + α i) -
        (u ⬝ᵥ fun i ↦ (m i : K) + α i) * (w ⬝ᵥ fun i ↦ ((m + r) i : K) + α i)) =
      (((u ⬝ᵥ fun i ↦ (s i : K)) • w - (w ⬝ᵥ fun i ↦ (r i : K)) • u) ⬝ᵥ
        fun i ↦ (m i : K) + α i) := by
    simp only [dotProduct, Pi.add_apply, Int.cast_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit (x : Fin n → K) (q : Fin n → ℤ) :
        ∑ i : Fin n, x i * ((m i : K) + (q i : K) + α i) =
          (∑ i : Fin n, x i * ((m i : K) + α i)) + ∑ i : Fin n, x i * (q i : K) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit u s, hsplit w r]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
  have hmat_comm :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (u i * (r j : K) * (w k * (s l : K))) •
          (⁅Matrix.single j i (1 : K), ⁅Matrix.single l k (1 : K), v⁆⁆ ⊗ₜ[K]
            AddMonoidAlgebra.single (m + (r + s)) (1 : K))) -
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (w i * (s j : K) * (u k * (r l : K))) •
          (⁅Matrix.single j i (1 : K), ⁅Matrix.single l k (1 : K), v⁆⁆ ⊗ₜ[K]
            AddMonoidAlgebra.single (m + (r + s)) (1 : K))) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((u ⬝ᵥ fun k ↦ (s k : K)) * w i * (r j : K) -
          (w ⬝ᵥ fun k ↦ (r k : K)) * u i * (s j : K)) •
          (⁅Matrix.single j i (1 : K), v⁆ ⊗ₜ[K]
            AddMonoidAlgebra.single (m + (r + s)) (1 : K)) := by
    have hreidx :
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (w i * (s j : K) * (u k * (r l : K))) •
            (⁅Matrix.single j i (1 : K), ⁅Matrix.single l k (1 : K), v⁆⁆ ⊗ₜ[K]
              AddMonoidAlgebra.single (m + (r + s)) (1 : K)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (u i * (r j : K) * (w k * (s l : K))) •
            (⁅Matrix.single l k (1 : K), ⁅Matrix.single j i (1 : K), v⁆⁆ ⊗ₜ[K]
              AddMonoidAlgebra.single (m + (r + s)) (1 : K)) := by
      let g : (Fin n × Fin n) → (Fin n × Fin n) → M ⊗[K] LAlg K n :=
        fun p q ↦ (w p.1 * (s p.2 : K) * (u q.1 * (r q.2 : K))) •
          (⁅Matrix.single p.2 p.1 (1 : K), ⁅Matrix.single q.2 q.1 (1 : K), v⁆⁆ ⊗ₜ[K]
            AddMonoidAlgebra.single (m + (r + s)) (1 : K))
      have h1 :
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (w i * (s j : K) * (u k * (r l : K))) •
              (⁅Matrix.single j i (1 : K), ⁅Matrix.single l k (1 : K), v⁆⁆ ⊗ₜ[K]
                AddMonoidAlgebra.single (m + (r + s)) (1 : K)) =
          ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, g p q := by simp only [g, Fintype.sum_prod_type]
      have h2 :
          ∑ q : Fin n × Fin n, ∑ p : Fin n × Fin n, g p q =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (u i * (r j : K) * (w k * (s l : K))) •
              (⁅Matrix.single l k (1 : K), ⁅Matrix.single j i (1 : K), v⁆⁆ ⊗ₜ[K]
                AddMonoidAlgebra.single (m + (r + s)) (1 : K)) := by
        simp only [g, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        congr 1; ring
      rw [h1, Finset.sum_comm, h2]
    rw [hreidx, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← smul_sub, ← TensorProduct.sub_tmul]
    have hjacobi (i j k l : Fin n) :
        ⁅Matrix.single j i (1 : K), ⁅Matrix.single l k (1 : K), v⁆⁆ -
          ⁅Matrix.single l k (1 : K), ⁅Matrix.single j i (1 : K), v⁆⁆ =
        ⁅Matrix.single j i (1 : K) * Matrix.single l k (1 : K) -
          Matrix.single l k (1 : K) * Matrix.single j i (1 : K), v⁆ := by
      rw [sub_eq_iff_eq_add.mpr (leibniz_lie _ _ _), Ring.lie_def]
    simp_rw [hjacobi]
    have hsingle_comm (i j k l : Fin n) :
        Matrix.single j i (1 : K) * Matrix.single l k (1 : K) -
          Matrix.single l k (1 : K) * Matrix.single j i (1 : K) =
        (if i = l then Matrix.single j k (1 : K) else 0) -
          (if k = j then Matrix.single l i (1 : K) else 0) := by
      by_cases hil : i = l <;> by_cases hkj : k = j <;>
        simp [hil, hkj, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]
    simp_rw [hsingle_comm, sub_lie, TensorProduct.sub_tmul, smul_sub, sub_smul,
      Finset.sum_sub_distrib]
    have hcollapse (f g : Fin n → K) (c₁ c₂ : K) (t₀ : M ⊗[K] LAlg K n) :
        (∑ x : Fin n, ∑ y : Fin n, if x = y then
          (f x * c₁ * (g y * c₂)) • t₀ else 0) =
        ((f ⬝ᵥ g) * c₂ * c₁) • t₀ := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_smul]
      congr 1; simp only [dotProduct]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    refine congrArg₂ (· - ·) ?_ ?_
    · simp_rw [apply_ite (fun M₀ : Matrix (Fin n) (Fin n) K ↦ ⁅M₀, v⁆), zero_lie,
        apply_ite (fun x : M ↦ x ⊗ₜ[K] AddMonoidAlgebra.single (m + (r + s)) (1 : K)),
        TensorProduct.zero_tmul, smul_ite, smul_zero]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, j]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_comm (w k) (_ : K)]
      exact hcollapse u (fun l ↦ (s l : K)) (r j : K) (w k) _
    · simp_rw [apply_ite (fun M₀ : Matrix (Fin n) (Fin n) K ↦ ⁅M₀, v⁆), zero_lie,
        apply_ite (fun x : M ↦ x ⊗ₜ[K] AddMonoidAlgebra.single (m + (r + s)) (1 : K)),
        TensorProduct.zero_tmul, smul_ite, smul_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs => enter [2, k]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Eq.trans ?_ (hcollapse w (fun k ↦ (r k : K)) (s l : K) (u i)
        (⁅Matrix.single l i (1 : K), v⁆ ⊗ₜ[K] AddMonoidAlgebra.single (m + (r + s)) (1 : K)))
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hxy
      · congr 1; ring
      · rfl
  have hlin :
      (∑ i : Fin n, ∑ j : Fin n,
        ((w ⬝ᵥ fun k ↦ (m k : K) + α k) * (u i * (r j : K))) •
          (⁅Matrix.single j i (1 : K), v⁆ ⊗ₜ[K] AddMonoidAlgebra.single (m + (r + s)) (1 : K)) +
      ∑ k : Fin n, ∑ l : Fin n,
        ((w k * (s l : K)) * (u ⬝ᵥ fun i ↦ ((m + s) i : K) + α i)) •
          (⁅Matrix.single l k (1 : K), v⁆ ⊗ₜ[K] AddMonoidAlgebra.single (m + (r + s)) (1 : K))) -
      (∑ i : Fin n, ∑ j : Fin n,
        ((u ⬝ᵥ fun k ↦ (m k : K) + α k) * (w i * (s j : K))) •
          (⁅Matrix.single j i (1 : K), v⁆ ⊗ₜ[K] AddMonoidAlgebra.single (m + (r + s)) (1 : K)) +
      ∑ k : Fin n, ∑ l : Fin n,
        ((u k * (r l : K)) * (w ⬝ᵥ fun i ↦ ((m + r) i : K) + α i)) •
          (⁅Matrix.single l k (1 : K), v⁆ ⊗ₜ[K] AddMonoidAlgebra.single (m + (r + s)) (1 : K))) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((u ⬝ᵥ fun k ↦ (s k : K)) * w i * (s j : K) -
          (w ⬝ᵥ fun k ↦ (r k : K)) * u i * (r j : K)) •
          (⁅Matrix.single j i (1 : K), v⁆ ⊗ₜ[K]
            AddMonoidAlgebra.single (m + (r + s)) (1 : K)) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← add_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [dotProduct, Pi.add_apply, Int.cast_add]
    have hsplit (x : Fin n → K) (q : Fin n → ℤ) :
        ∑ k : Fin n, x k * ((m k : K) + (q k : K) + α k) =
          (∑ k : Fin n, x k * ((m k : K) + α k)) + ∑ k : Fin n, x k * (q k : K) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit u s, hsplit w r]
    ring
  have hcomb := congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg (· • (v ⊗ₜ[K] AddMonoidAlgebra.single (m + (r + s)) (1 : K))) hscal)
      hlin)
    hmat_comm
  refine Eq.trans ?_ (hcomb.trans ?_)
  · rw [sub_smul]; abel
  · rw [add_assoc, ← Finset.sum_add_distrib]
    congr 2
    ext i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul]
    congr 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Int.cast_add]
    ring

private theorem derivActionEnd_mul_comm (α : Fin n → K) (δ : WDer K n) (a : LAlg K n)
    (t : M ⊗[K] LAlg K n) :
    derivActionEnd α δ (LinearMap.lTensor M (LinearMap.mulLeft K a) t) -
      LinearMap.lTensor M (LinearMap.mulLeft K a) (derivActionEnd α δ t) =
      LinearMap.lTensor M (LinearMap.mulLeft K (δ a)) t := by
  induction t using TensorProduct.inductionOn with
  | tmul v f =>
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      have h1 : LinearMap.lTensor M (LinearMap.mulLeft K (a₁ + a₂)) (v ⊗ₜ[K] f) =
          LinearMap.lTensor M (LinearMap.mulLeft K a₁) (v ⊗ₜ[K] f) +
            LinearMap.lTensor M (LinearMap.mulLeft K a₂) (v ⊗ₜ[K] f) := by
        simp [add_mul, TensorProduct.tmul_add]
      have h2 : LinearMap.lTensor M (LinearMap.mulLeft K (a₁ + a₂))
          (derivActionEnd α δ (v ⊗ₜ[K] f)) =
          LinearMap.lTensor M (LinearMap.mulLeft K a₁) (derivActionEnd α δ (v ⊗ₜ[K] f)) +
            LinearMap.lTensor M (LinearMap.mulLeft K a₂) (derivActionEnd α δ (v ⊗ₜ[K] f)) := by
        induction derivActionEnd α δ (v ⊗ₜ[K] f) using TensorProduct.inductionOn with
        | tmul u g => simp [add_mul, TensorProduct.tmul_add]
        | add x y hx hy => simp [hx, hy]; abel
      have h3 : LinearMap.lTensor M (LinearMap.mulLeft K (δ (a₁ + a₂))) (v ⊗ₜ[K] f) =
          LinearMap.lTensor M (LinearMap.mulLeft K (δ a₁)) (v ⊗ₜ[K] f) +
            LinearMap.lTensor M (LinearMap.mulLeft K (δ a₂)) (v ⊗ₜ[K] f) := by
        simp [_root_.map_add, add_mul, TensorProduct.tmul_add]
      rw [h1, _root_.map_add, h2, h3, ← ha₁, ← ha₂]
      abel
    | single s c =>
      have hsc : AddMonoidAlgebra.single s c = c • AddMonoidAlgebra.single s (1 : K) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have h1 : LinearMap.lTensor M (LinearMap.mulLeft K (AddMonoidAlgebra.single s c))
          (v ⊗ₜ[K] f) =
          c • LinearMap.lTensor M (LinearMap.mulLeft K (AddMonoidAlgebra.single s (1 : K)))
            (v ⊗ₜ[K] f) := by
        simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
        rw [hsc, smul_mul_assoc, TensorProduct.tmul_smul]
      have h2 : LinearMap.lTensor M (LinearMap.mulLeft K (AddMonoidAlgebra.single s c))
          (derivActionEnd α δ (v ⊗ₜ[K] f)) =
          c • LinearMap.lTensor M (LinearMap.mulLeft K (AddMonoidAlgebra.single s (1 : K)))
            (derivActionEnd α δ (v ⊗ₜ[K] f)) := by
        induction derivActionEnd α δ (v ⊗ₜ[K] f) using TensorProduct.inductionOn with
        | tmul u g =>
          simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
          rw [hsc, smul_mul_assoc, TensorProduct.tmul_smul]
        | add x y hx hy =>
          simp only [_root_.map_add, smul_add]
          rw [hx, hy]
      have h3 : LinearMap.lTensor M (LinearMap.mulLeft K (δ (AddMonoidAlgebra.single s c)))
          (v ⊗ₜ[K] f) =
          c • LinearMap.lTensor M (LinearMap.mulLeft K (δ (AddMonoidAlgebra.single s (1 : K))))
            (v ⊗ₜ[K] f) := by
        simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
        rw [hsc, Derivation.map_smul, smul_mul_assoc, TensorProduct.tmul_smul]
      rw [h1, _root_.map_smul, h2, h3, ← smul_sub]
      congr 1
      simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
      rw [eq_sum_smul_wittBasisDeriv_zero δ]
      have hsum : ∀ S : Finset (Fin n),
          derivActionEnd α (∑ i ∈ S,
              (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                δ (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                wittBasisDeriv (K := K) i 0)
              (v ⊗ₜ[K] (AddMonoidAlgebra.single s (1 : K) * f)) -
            LinearMap.lTensor M (LinearMap.mulLeft K (AddMonoidAlgebra.single s (1 : K)))
              (derivActionEnd α (∑ i ∈ S,
                (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                  δ (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                  wittBasisDeriv (K := K) i 0) (v ⊗ₜ[K] f)) =
            LinearMap.lTensor M (LinearMap.mulLeft K ((∑ i ∈ S,
              (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                δ (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                wittBasisDeriv (K := K) i 0) (AddMonoidAlgebra.single s (1 : K))))
              (v ⊗ₜ[K] f) := fun S ↦ by
        induction S using Finset.cons_induction with
        | empty =>
          have h0 : derivActionEnd (M := M) α (0 : WDer K n) = 0 := by
            refine LinearMap.ext fun t ↦ ?_
            have := derivActionEnd_add α 0 0 t
            simpa using this
          simp [h0]
        | cons i S _ ih =>
          rw [Finset.sum_cons, derivActionEnd_add, derivActionEnd_add]
          have hadd_apply :
              ((AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                  δ (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                  wittBasisDeriv (K := K) i 0 +
                ∑ x ∈ S,
                  (AddMonoidAlgebra.single (-Pi.single x 1 : Fin n → ℤ) (1 : K) *
                    δ (AddMonoidAlgebra.single (Pi.single x 1 : Fin n → ℤ) 1)) •
                    wittBasisDeriv (K := K) x 0)
                (AddMonoidAlgebra.single s (1 : K)) =
              ((AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                  δ (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                  wittBasisDeriv (K := K) i 0)
                (AddMonoidAlgebra.single s (1 : K)) +
              (∑ x ∈ S,
                  (AddMonoidAlgebra.single (-Pi.single x 1 : Fin n → ℤ) (1 : K) *
                    δ (AddMonoidAlgebra.single (Pi.single x 1 : Fin n → ℤ) 1)) •
                    wittBasisDeriv (K := K) x 0)
                (AddMonoidAlgebra.single s (1 : K)) := rfl
          rw [hadd_apply]
          simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, add_mul,
            TensorProduct.tmul_add, _root_.map_add]
          rw [add_sub_add_comm, ih]
          congr 1
          set g : LAlg K n := AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
            δ (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)
          induction g using AddMonoidAlgebra.induction_linear with
          | zero =>
            have h0 : derivActionEnd (M := M) α (0 : WDer K n) = 0 := by
              refine LinearMap.ext fun t ↦ ?_
              have := derivActionEnd_add α 0 0 t
              simpa using this
            simp [h0]
          | add g₁ g₂ hg₁ hg₂ =>
            rw [add_smul, derivActionEnd_add, derivActionEnd_add]
            have hg_apply :
                (g₁ • wittBasisDeriv (K := K) i 0 + g₂ • wittBasisDeriv (K := K) i 0)
                  (AddMonoidAlgebra.single s (1 : K)) =
                (g₁ • wittBasisDeriv (K := K) i 0) (AddMonoidAlgebra.single s (1 : K)) +
                  (g₂ • wittBasisDeriv (K := K) i 0) (AddMonoidAlgebra.single s (1 : K)) := rfl
            rw [hg_apply]
            simp only [add_mul, TensorProduct.tmul_add, _root_.map_add]
            rw [add_sub_add_comm, hg₁, hg₂]
          | single r d =>
            rw [single_smul_wittBasisDeriv, add_zero, derivActionEnd_smul, derivActionEnd_smul]
            have hsmul_apply :
                (d • wittBasisDeriv (K := K) i r) (AddMonoidAlgebra.single s (1 : K)) =
                  d • wittBasisDeriv (K := K) i r (AddMonoidAlgebra.single s (1 : K)) := rfl
            rw [hsmul_apply]
            simp only [smul_mul_assoc, TensorProduct.tmul_smul, _root_.map_smul, ← smul_sub]
            congr 1
            have hbasis : wittBasisDeriv (K := K) i r = wittDeriv (Pi.single i 1) r :=
              wittBasisDeriv_def i r
            rw [hbasis]
            exact derivActionEnd_mul_comm_wittDeriv α (Pi.single i 1) r s v f
      exact hsum Finset.univ
  | add x y hx hy =>
    simp only [_root_.map_add]
    rw [← hx, ← hy]
    abel

private theorem derivActionEnd_lie (α : Fin n → K) (δ η : WDer K n) (t : M ⊗[K] LAlg K n) :
    derivActionEnd α δ (derivActionEnd α η t) - derivActionEnd α η (derivActionEnd α δ t) =
      derivActionEnd α ⁅δ, η⁆ t := by
  induction t using TensorProduct.inductionOn with
  | tmul v f =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ =>
      simp only [TensorProduct.tmul_add, _root_.map_add]
      rw [← hf₁, ← hf₂]
      abel
    | single m c =>
      have hmc : AddMonoidAlgebra.single m c = c • AddMonoidAlgebra.single m (1 : K) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      simp only [hmc, TensorProduct.tmul_smul, _root_.map_smul, ← smul_sub]
      congr 1
      have h0 : derivActionEnd (M := M) α (0 : WDer K n) = 0 := by
        refine LinearMap.ext fun t ↦ ?_
        have := derivActionEnd_add α 0 0 t; simpa using this
      have expand_one (X₀ Y₀ : WDer K n)
          (hX₀ : ∀ (j : Fin n) (s : Fin n → ℤ),
            derivActionEnd α X₀
                (derivActionEnd α (wittBasisDeriv (K := K) j s)
                  (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) -
              derivActionEnd α (wittBasisDeriv j s)
                (derivActionEnd α X₀ (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) =
              derivActionEnd α ⁅X₀, wittBasisDeriv (K := K) j s⁆
                (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) :
          derivActionEnd α X₀
              (derivActionEnd α Y₀ (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) -
            derivActionEnd α Y₀
              (derivActionEnd α X₀ (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) =
          derivActionEnd α ⁅X₀, Y₀⁆ (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K)) := by
        rw [eq_sum_smul_wittBasisDeriv_zero Y₀]
        have hsum : ∀ S : Finset (Fin n),
            derivActionEnd α X₀
                (derivActionEnd α (∑ j ∈ S,
                  (AddMonoidAlgebra.single (-Pi.single j 1 : Fin n → ℤ) (1 : K) *
                    Y₀ (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1)) •
                    wittBasisDeriv (K := K) j 0)
                  (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) -
              derivActionEnd α (∑ j ∈ S,
                  (AddMonoidAlgebra.single (-Pi.single j 1 : Fin n → ℤ) (1 : K) *
                    Y₀ (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1)) •
                    wittBasisDeriv (K := K) j 0)
                (derivActionEnd α X₀ (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K))) =
            derivActionEnd α ⁅X₀, ∑ j ∈ S,
                  (AddMonoidAlgebra.single (-Pi.single j 1 : Fin n → ℤ) (1 : K) *
                    Y₀ (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1)) •
                    wittBasisDeriv (K := K) j 0⁆
              (v ⊗ₜ[K] AddMonoidAlgebra.single m (1 : K)) := fun S ↦ by
          induction S using Finset.cons_induction with
          | empty => simp [h0]
          | cons j S _ ih =>
            rw [Finset.sum_cons, derivActionEnd_add, derivActionEnd_add, _root_.map_add,
              lie_add, derivActionEnd_add, add_sub_add_comm, ih]
            congr 1
            set g : LAlg K n := AddMonoidAlgebra.single (-Pi.single j 1 : Fin n → ℤ) (1 : K) *
              Y₀ (AddMonoidAlgebra.single (Pi.single j 1 : Fin n → ℤ) 1)
            induction g using AddMonoidAlgebra.induction_linear with
            | zero => simp [h0]
            | add g₁ g₂ hg₁ hg₂ =>
              rw [add_smul, derivActionEnd_add, derivActionEnd_add, _root_.map_add,
                lie_add, derivActionEnd_add, add_sub_add_comm, hg₁, hg₂]
            | single s d =>
              rw [single_smul_wittBasisDeriv, add_zero, derivActionEnd_smul,
                derivActionEnd_smul, _root_.map_smul, lie_smul, derivActionEnd_smul,
                ← smul_sub, hX₀]
        exact hsum Finset.univ
      refine expand_one δ η fun j s ↦ ?_
      have hsymm := expand_one (wittBasisDeriv j s) δ fun i r ↦ ?_
      · rw [← neg_sub, hsymm, ← lie_skew, ← neg_one_smul K ⁅δ, wittBasisDeriv j s⁆,
          derivActionEnd_smul, neg_one_smul, neg_neg]
      · rw [wittBasisDeriv_def j s, wittBasisDeriv_def i r]
        exact derivActionEnd_lie_wittDeriv_tmul α _ _ s r m v
  | add x y hx hy =>
    simp only [_root_.map_add]
    rw [← hx, ← hy]
    abel

noncomputable instance : LieRingModule (wittSemiDirect K n) (LarssonTensorField K n M α) where
  bracket x t :=
    ⟨LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor +
      derivActionEnd α x.right t.toTensor⟩
  add_lie x y t := by
    ext
    change LinearMap.lTensor M (LinearMap.mulLeft K (x.left + y.left)) t.toTensor +
        derivActionEnd α (x.right + y.right) t.toTensor =
      (LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor +
        derivActionEnd α x.right t.toTensor) +
      (LinearMap.lTensor M (LinearMap.mulLeft K y.left) t.toTensor +
        derivActionEnd α y.right t.toTensor)
    have hmul : LinearMap.lTensor M (LinearMap.mulLeft K (x.left + y.left)) t.toTensor =
        LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor +
          LinearMap.lTensor M (LinearMap.mulLeft K y.left) t.toTensor := by
      induction t.toTensor using TensorProduct.inductionOn with
      | tmul v f => simp [add_mul, TensorProduct.tmul_add]
      | add u w hu hw => simp [hu, hw]; abel
    rw [hmul, derivActionEnd_add]
    abel
  lie_add x t₁ t₂ := by
    ext
    change LinearMap.lTensor M (LinearMap.mulLeft K x.left) (t₁.toTensor + t₂.toTensor) +
        derivActionEnd α x.right (t₁.toTensor + t₂.toTensor) =
      (LinearMap.lTensor M (LinearMap.mulLeft K x.left) t₁.toTensor +
        derivActionEnd α x.right t₁.toTensor) +
      (LinearMap.lTensor M (LinearMap.mulLeft K x.left) t₂.toTensor +
        derivActionEnd α x.right t₂.toTensor)
    simp only [_root_.map_add]
    abel
  leibniz_lie x y t := by
    ext
    change LinearMap.lTensor M (LinearMap.mulLeft K x.left)
          (LinearMap.lTensor M (LinearMap.mulLeft K y.left) t.toTensor +
            derivActionEnd α y.right t.toTensor) +
        derivActionEnd α x.right
          (LinearMap.lTensor M (LinearMap.mulLeft K y.left) t.toTensor +
            derivActionEnd α y.right t.toTensor) =
      (LinearMap.lTensor M (LinearMap.mulLeft K ⁅x, y⁆.left) t.toTensor +
        derivActionEnd α ⁅x, y⁆.right t.toTensor) +
      (LinearMap.lTensor M (LinearMap.mulLeft K y.left)
          (LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor +
            derivActionEnd α x.right t.toTensor) +
        derivActionEnd α y.right
          (LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor +
            derivActionEnd α x.right t.toTensor))
    simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, wittDerivLieHom_apply, _root_.map_add]
    have hbr : ⁅x.left, y.left⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket]; ring
    rw [hbr, zero_add]
    have hmul_sub : LinearMap.lTensor M (LinearMap.mulLeft K (x.right y.left - y.right x.left))
        t.toTensor =
      LinearMap.lTensor M (LinearMap.mulLeft K (x.right y.left)) t.toTensor -
        LinearMap.lTensor M (LinearMap.mulLeft K (y.right x.left)) t.toTensor := by
      induction t.toTensor using TensorProduct.inductionOn with
      | tmul v f => simp [sub_mul, TensorProduct.tmul_sub]
      | add u w hu hw => simp [hu, hw]; abel
    have hmul_comm :
        LinearMap.lTensor M (LinearMap.mulLeft K x.left)
          (LinearMap.lTensor M (LinearMap.mulLeft K y.left) t.toTensor) =
        LinearMap.lTensor M (LinearMap.mulLeft K y.left)
          (LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor) := by
      induction t.toTensor using TensorProduct.inductionOn with
      | tmul v f => simp [mul_left_comm]
      | add u w hu hw => simp [hu, hw]
    rw [hmul_sub, ← derivActionEnd_mul_comm α x.right y.left t.toTensor,
      ← derivActionEnd_mul_comm α y.right x.left t.toTensor,
      ← derivActionEnd_lie α x.right y.right t.toTensor, hmul_comm]
    abel

noncomputable instance : LieModule K (wittSemiDirect K n) (LarssonTensorField K n M α) where
  smul_lie c x t := by
    ext
    change LinearMap.lTensor M (LinearMap.mulLeft K (c • x.left)) t.toTensor +
        derivActionEnd α (c • x.right) t.toTensor =
      c • (LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor +
        derivActionEnd α x.right t.toTensor)
    have hmul : LinearMap.lTensor M (LinearMap.mulLeft K (c • x.left)) t.toTensor =
        c • LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor := by
      induction t.toTensor using TensorProduct.inductionOn with
      | tmul v f => simp [TensorProduct.tmul_smul]
      | add u w hu hw => simp [hu, hw]
    rw [hmul, derivActionEnd_smul, smul_add]
  lie_smul c x t := by
    ext
    change LinearMap.lTensor M (LinearMap.mulLeft K x.left) (c • t.toTensor) +
        derivActionEnd α x.right (c • t.toTensor) =
      c • (LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor +
        derivActionEnd α x.right t.toTensor)
    simp only [_root_.map_smul, smul_add]

omit [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M] in
private theorem laurent_smul_eq_mk (a : LAlg K n) (t : LarssonTensorField K n M α) :
    a • t = ⟨LinearMap.lTensor M (LinearMap.mulLeft K a) t.toTensor⟩ := by rfl

private theorem bracket_eq_mk (x : wittSemiDirect K n) (t : LarssonTensorField K n M α) :
    ⁅x, t⁆ =
      ⟨LinearMap.lTensor M (LinearMap.mulLeft K x.left) t.toTensor +
        derivActionEnd α x.right t.toTensor⟩ := rfl

instance : IsAssociativeWittSemiDirectModule K n (LarssonTensorField K n M α) where
  wittInl_lie a t := by
    have h0 : derivActionEnd (M := M) α (0 : WDer K n) = 0 :=
      LinearMap.ext fun u ↦ by
        have h : derivActionEnd α (0 + 0 : WDer K n) u =
            derivActionEnd α 0 u + derivActionEnd α 0 u := derivActionEnd_add α 0 0 u
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [bracket_eq_mk, laurent_smul_eq_mk, wittInl_left, wittInl_right, h0,
      LinearMap.zero_apply, add_zero]

/-- Explicit action of $t^r$ on $v \otimes t^m$ in `LarssonTensorField K n M α`. -/
@[simp] theorem wittMonomial_lie_tmul (r m : Fin n → ℤ) (v : M) :
    ⁅wittMonomial (K := K) r, tmul (α := α) v (AddMonoidAlgebra.single m (1 : K))⁆ =
      tmul v (AddMonoidAlgebra.single (m + r) (1 : K)) := by
  rw [lie_wittMonomial_eq_smul, smul_laurent_tmul, AddMonoidAlgebra.single_mul_single, one_mul,
    add_comm r m]

/-- Explicit action of $D(u, r)$ on $v \otimes t^m$ in `LarssonTensorField K n M α`:
$D(u, r)(v \otimes t^m) = (u, m + \alpha)(v \otimes t^{m+r}) +
\sum_{i,j} u_i r_j (E_{j,i} \cdot v) \otimes t^{m+r}$. -/
theorem wittSemiDirectDeriv_lie_tmul (u : Fin n → K) (r m : Fin n → ℤ) (v : M) :
    ⁅wittSemiDirectDeriv (K := K) u r, tmul (α := α) v (AddMonoidAlgebra.single m (1 : K))⁆ =
      (u ⬝ᵥ (fun i ↦ (m i : K) + α i)) • tmul (α := α) v (AddMonoidAlgebra.single (m + r) (1 : K)) +
      ∑ i : Fin n, ∑ j : Fin n, (u i * (r j : K)) •
        tmul (α := α) ⁅Matrix.single j i (1 : K), v⁆ (AddMonoidAlgebra.single (m + r) (1 : K)) := by
  rw [bracket_eq_mk, wittSemiDirectDeriv_def, wittInr_left, wittInr_right]
  ext
  simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, zero_mul, TensorProduct.tmul_zero,
    zero_add, derivActionEnd_wittDeriv_tmul, toTensor_add, toTensor_smul, toTensor_tmul]
  change _ = _ + linearEquiv (∑ i : Fin n, ∑ j : Fin n, (u i * (r j : K)) •
    tmul (α := α) ⁅Matrix.single j i (1 : K), v⁆ (AddMonoidAlgebra.single (m + r) (1 : K)))
  rw [_root_.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_sum]
  rfl

end LieAction

section Irreducibility

variable {K : Type*} {n : ℕ} {M : Type*} {α : Fin n → K}
  [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]

private noncomputable def embedAt (m : Fin n → ℤ) : M →ₗ[K] LarssonTensorField K n M α where
  toFun v := tmul v (AddMonoidAlgebra.single m 1)
  map_add' u v := by ext; exact TensorProduct.add_tmul u v _
  map_smul' c v := by ext; exact TensorProduct.smul_tmul' c v _

omit [CharZero K] in
theorem tmul_mem_weightSpace (v : M) (m : Fin n → ℤ) :
    tmul (α := α) v (AddMonoidAlgebra.single m 1) ∈
      LieModule.weightSpace (LarssonTensorField K n M α)
        (wittCartanWeight K n (α + fun i ↦ (m i : K))) := by
  rw [LieModule.mem_weightSpace]
  intro x
  obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp x.property
  have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ x.property⟩ :=
      Subtype.ext hcu.symm
  rw [LieSubalgebra.coe_bracket_of_module, ← hcu, add_lie, smul_lie, wittMonomial_lie_tmul,
    add_zero, wittSemiDirectDeriv_lie_tmul, add_zero, hx]
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_smul, Finset.sum_const_zero, add_zero,
    wittCartanWeight_apply_mk, add_smul]
  congr 2
  simp only [dotProduct, Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

omit [CharZero K] in
private theorem exists_weight_components_mem_of_sum_mem
    (N : LieSubmodule K (wittSemiDirect K n) (LarssonTensorField K n M α))
    (S : Finset (Module.Dual K (wittSemiDirectCartan K n)))
    (v : Module.Dual K (wittSemiDirectCartan K n) → LarssonTensorField K n M α)
    (hv : ∀ lam ∈ S, v lam ∈ LieModule.weightSpace (LarssonTensorField K n M α) lam)
    (hyN : (∑ lam ∈ S, v lam) ∈ N) :
    ∀ lam ∈ S, v lam ∈ N := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty => intro lam h; exact absurd h (Finset.notMem_empty lam)
  | @insert lam₁ S' hnotMem ih =>
    have hS'_mem : ∀ lam₂ ∈ S', v lam₂ ∈ N := by
      intro lam₂ hlam₂S'
      have hne12 : lam₂ ≠ lam₁ := fun h ↦ hnotMem (h ▸ hlam₂S')
      obtain ⟨h₀, hh₀⟩ : ∃ h₀ : wittSemiDirectCartan K n, lam₂ h₀ ≠ lam₁ h₀ := by
        by_contra! h; exact hne12 (LinearMap.ext h)
      let y' : LarssonTensorField K n M α :=
        ⁅(h₀ : wittSemiDirect K n), ∑ lam ∈ insert lam₁ S', v lam⁆ -
          lam₁ h₀ • ∑ lam ∈ insert lam₁ S', v lam
      have hy'N : y' ∈ N := N.sub_mem (N.lie_mem hyN) (N.smul_mem _ hyN)
      have hact : ∀ lam ∈ insert lam₁ S',
          ⁅(h₀ : wittSemiDirect K n), v lam⁆ - lam₁ h₀ • v lam =
            (lam h₀ - lam₁ h₀) • v lam := fun lam hlam ↦ by
        have hmem := (LieModule.mem_weightSpace lam (v lam)).mp (hv lam hlam) h₀
        rw [LieSubalgebra.coe_bracket_of_module] at hmem
        rw [hmem, sub_smul]
      have hy'_eq : y' = ∑ lam ∈ S', (lam h₀ - lam₁ h₀) • v lam := by
        dsimp only [y']
        rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_insert hnotMem, hact lam₁ (Finset.mem_insert_self _ _), sub_self,
          zero_smul, zero_add]
        exact Finset.sum_congr rfl fun lam hlam ↦
          hact lam (Finset.mem_insert_of_mem hlam)
      have hscaled : (lam₂ h₀ - lam₁ h₀) • v lam₂ ∈ N :=
        ih (fun lam ↦ (lam h₀ - lam₁ h₀) • v lam)
          (fun lam hlam ↦ (LieModule.weightSpace _ lam).smul_mem _
            (hv lam (Finset.mem_insert_of_mem hlam)))
          (hy'_eq ▸ hy'N) lam₂ hlam₂S'
      have hne0 : lam₂ h₀ - lam₁ h₀ ≠ 0 := sub_ne_zero.mpr hh₀
      simpa [inv_smul_smul₀ hne0] using N.smul_mem (lam₂ h₀ - lam₁ h₀)⁻¹ hscaled
    intro lam hlam
    rcases Finset.mem_insert.mp hlam with rfl | hlamS'
    · rw [Finset.sum_insert hnotMem] at hyN
      simpa using N.sub_mem hyN (N.sum_mem hS'_mem)
    · exact hS'_mem lam hlamS'

omit [CharZero K] in
/-- Every `LarssonTensorField K n M α` has a weight decomposition into $\mathbb{Z}^n$-shifted
Cartan weight spaces. -/
theorem isInternal_weightSpace [DecidableEq (Module.Dual K (wittSemiDirectCartan K n))] :
    DirectSum.IsInternal
      (fun lam : Module.Dual K (wittSemiDirectCartan K n) ↦
        LieModule.weightSpace (LarssonTensorField K n M α) lam) := by
  change DirectSum.IsInternal
    (fun lam : Module.Dual K (wittSemiDirectCartan K n) ↦
      (LieModule.weightSpace (LarssonTensorField K n M α) lam).toSubmodule)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro lam
    rw [disjoint_iff_inf_le]
    intro x ⟨hx_lam, hx_sum⟩
    have hex_fin : ∀ {y : LarssonTensorField K n M α},
        y ∈ ⨆ j, ⨆ (_ : j ≠ lam),
          (LieModule.weightSpace (LarssonTensorField K n M α) j).toSubmodule →
        ∃ (S : Finset (Module.Dual K (wittSemiDirectCartan K n)))
          (v : Module.Dual K (wittSemiDirectCartan K n) → LarssonTensorField K n M α),
          lam ∉ S ∧ (∀ l ∈ S, v l ∈ LieModule.weightSpace (LarssonTensorField K n M α) l) ∧
          ∑ l ∈ S, v l = y := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem l z hz =>
        by_cases hll : l = lam
        · subst hll
          have hz0 : z = 0 := by
            have hbot : (⨆ (_ : l ≠ l),
                (LieModule.weightSpace (LarssonTensorField K n M α) l).toSubmodule) = ⊥ := by
              simp
            rw [hbot] at hz
            exact hz
          exact ⟨∅, fun _ ↦ 0, Finset.notMem_empty _, fun _ h ↦ absurd h (Finset.notMem_empty _),
            by simp [hz0]⟩
        · have hpos : (⨆ (_ : l ≠ lam),
              (LieModule.weightSpace (LarssonTensorField K n M α) l).toSubmodule) =
              (LieModule.weightSpace (LarssonTensorField K n M α) l).toSubmodule := iSup_pos hll
          rw [hpos] at hz
          exact ⟨{l}, fun _ ↦ z, Finset.notMem_singleton.mpr (Ne.symm hll),
            fun l' hl' ↦ by rw [Finset.mem_singleton.mp hl']; exact hz, by simp⟩
      | zero =>
        exact ⟨∅, fun _ ↦ 0, Finset.notMem_empty _, fun _ h ↦ absurd h (Finset.notMem_empty _),
          by simp⟩
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨S₁, v₁, hlam₁, hv₁, hsum₁⟩ := h₁
        obtain ⟨S₂, v₂, hlam₂, hv₂, hsum₂⟩ := h₂
        refine ⟨S₁ ∪ S₂, fun l ↦ (if l ∈ S₁ then v₁ l else 0) + (if l ∈ S₂ then v₂ l else 0),
          Finset.notMem_union.mpr ⟨hlam₁, hlam₂⟩, fun l _ ↦ Submodule.add_mem _
            (by split_ifs with hl₁; exacts [hv₁ l hl₁, Submodule.zero_mem _])
            (by split_ifs with hl₂; exacts [hv₂ l hl₂, Submodule.zero_mem _]), ?_⟩
        have hsum₁' : ∑ l ∈ S₁ ∪ S₂, (if l ∈ S₁ then v₁ l else 0) = y₁ := by
          have hcongr : ∑ l ∈ S₁, (if l ∈ S₁ then v₁ l else 0) = ∑ l ∈ S₁, v₁ l :=
            Finset.sum_congr rfl fun l hl ↦ by simp [hl]
          rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
              (fun _ _ h ↦ by simp [h]), hcongr, hsum₁]
        have hsum₂' : ∑ l ∈ S₁ ∪ S₂, (if l ∈ S₂ then v₂ l else 0) = y₂ := by
          have hcongr : ∑ l ∈ S₂, (if l ∈ S₂ then v₂ l else 0) = ∑ l ∈ S₂, v₂ l :=
            Finset.sum_congr rfl fun l hl ↦ by simp [hl]
          rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))
              (fun _ _ h ↦ by simp [h]), hcongr, hsum₂]
        rw [Finset.sum_add_distrib, hsum₁', hsum₂']
    obtain ⟨S, v, hlam_notMem, hv_mem, hv_sum⟩ := hex_fin hx_sum
    let v' : Module.Dual K (wittSemiDirectCartan K n) → LarssonTensorField K n M α :=
      fun l ↦ if l = lam then -x else v l
    have hsum0 : ∑ l ∈ insert lam S, v' l ∈
        (⊥ : LieSubmodule K (wittSemiDirect K n) (LarssonTensorField K n M α)) := by
      have hsum_v' : ∑ l ∈ S, v' l = ∑ l ∈ S, v l :=
        Finset.sum_congr rfl fun l hl ↦ by simp [v', ne_of_mem_of_not_mem hl hlam_notMem]
      rw [Finset.sum_insert hlam_notMem, hsum_v', hv_sum]
      simp [v']
    have hcomp := exists_weight_components_mem_of_sum_mem (α := α)
      (⊥ : LieSubmodule K (wittSemiDirect K n) (LarssonTensorField K n M α))
      (insert lam S) v'
      (fun l hl ↦ by
        by_cases hll : l = lam
        · subst hll; simpa [v'] using Submodule.neg_mem _ hx_lam
        · simpa [v', hll] using hv_mem l ((Finset.mem_insert.mp hl).resolve_left hll))
      hsum0 lam (Finset.mem_insert_self _ _)
    simpa [v'] using hcomp
  · rw [eq_top_iff]
    intro t _
    have hmem_ws : ∀ u : M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ),
        (⟨u⟩ : LarssonTensorField K n M α) ∈
          ⨆ lam : Module.Dual K (wittSemiDirectCartan K n),
            (LieModule.weightSpace (LarssonTensorField K n M α) lam).toSubmodule := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul v f =>
        induction f using AddMonoidAlgebra.induction_linear with
        | zero =>
          have hz : (⟨v ⊗ₜ[K] (0 : AddMonoidAlgebra K (Fin n → ℤ))⟩ :
              LarssonTensorField K n M α) = 0 := by ext; simp
          rw [hz]; exact Submodule.zero_mem _
        | add f₁ f₂ hf₁ hf₂ =>
          have ha : (⟨v ⊗ₜ[K] (f₁ + f₂)⟩ : LarssonTensorField K n M α) =
              ⟨v ⊗ₜ[K] f₁⟩ + ⟨v ⊗ₜ[K] f₂⟩ := by ext; exact TensorProduct.tmul_add _ _ _
          rw [ha]; exact Submodule.add_mem _ hf₁ hf₂
        | single m c =>
          have hs : (⟨v ⊗ₜ[K] AddMonoidAlgebra.single m c⟩ : LarssonTensorField K n M α) =
              c • tmul (α := α) v (AddMonoidAlgebra.single m 1) := by
            ext; rw [toTensor_smul, toTensor_tmul, ← TensorProduct.tmul_smul,
              AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hs]
          exact Submodule.smul_mem _ c
            (Submodule.mem_iSup_of_mem (wittCartanWeight K n (α + fun i ↦ (m i : K)))
              (tmul_mem_weightSpace v m))
      | add a b ha hb => exact Submodule.add_mem _ ha hb
    exact hmem_ws t.toTensor

private noncomputable def evalAtMonomial (m : Fin n → ℤ) :
    AddMonoidAlgebra K (Fin n → ℤ) →ₗ[K] K where
  toFun a := a.coeff m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def coeffAt (m : Fin n → ℤ) : LarssonTensorField K n M α →ₗ[K] M :=
  (TensorProduct.rid K M).toLinearMap.comp
    (LinearMap.lTensor M (evalAtMonomial m)) ∘ₗ linearEquiv.toLinearMap

omit [CharZero K] [LieRingModule (Matrix (Fin n) (Fin n) K) M]
  [LieModule K (Matrix (Fin n) (Fin n) K) M] in
private theorem coeffAt_tmul_single (m r : Fin n → ℤ) (v : M) :
    coeffAt (α := α) m (tmul v (AddMonoidAlgebra.single r 1)) = if r = m then v else 0 := by
  change (TensorProduct.rid K M) (v ⊗ₜ[K] (Finsupp.single r (1 : K) m)) = _
  by_cases hrm : r = m
  · subst hrm; simp [Finsupp.single_eq_same]
  · simp [Finsupp.single_eq_of_ne (Ne.symm hrm), hrm]

private theorem weightSpace_eq_range_embedAt (m : Fin n → ℤ) :
    (LieModule.weightSpace (LarssonTensorField K n M α)
      (wittCartanWeight K n (α + fun i ↦ (m i : K)))).toSubmodule =
      LinearMap.range (embedAt m) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hmem_rng : ∀ u : M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ),
        (⟨u⟩ : LarssonTensorField K n M α) ∈
          ⨆ r : Fin n → ℤ, LinearMap.range (embedAt (α := α) r) := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul v f =>
        induction f using AddMonoidAlgebra.induction_linear with
        | zero =>
          have hz : (⟨v ⊗ₜ[K] (0 : AddMonoidAlgebra K (Fin n → ℤ))⟩ :
              LarssonTensorField K n M α) = 0 := by ext; simp
          rw [hz]; exact Submodule.zero_mem _
        | add f₁ f₂ hf₁ hf₂ =>
          have ha : (⟨v ⊗ₜ[K] (f₁ + f₂)⟩ : LarssonTensorField K n M α) =
              ⟨v ⊗ₜ[K] f₁⟩ + ⟨v ⊗ₜ[K] f₂⟩ := by ext; exact TensorProduct.tmul_add _ _ _
          rw [ha]; exact Submodule.add_mem _ hf₁ hf₂
        | single r c =>
          have hs : (⟨v ⊗ₜ[K] AddMonoidAlgebra.single r c⟩ : LarssonTensorField K n M α) =
              embedAt (α := α) r (c • v) := by
            ext; rw [embedAt, LinearMap.coe_mk, AddHom.coe_mk, toTensor_tmul,
              TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hs]; exact Submodule.mem_iSup_of_mem r ⟨c • v, rfl⟩
      | add a b ha hb => exact Submodule.add_mem _ ha hb
    have hspan : x ∈ ⨆ r : Fin n → ℤ, LinearMap.range (embedAt (α := α) r) :=
      hmem_rng x.toTensor
    have hdecomp : ∀ y ∈ ⨆ r : Fin n → ℤ, LinearMap.range (embedAt (α := α) r),
        ∃ (S : Finset (Fin n → ℤ)) (v : (Fin n → ℤ) → M),
          y = ∑ r ∈ S, embedAt (α := α) r (v r) := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem r z hz =>
        obtain ⟨v₀, rfl⟩ := hz
        exact ⟨{r}, fun _ ↦ v₀, by simp⟩
      | zero => exact ⟨∅, fun _ ↦ 0, by simp⟩
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨S₁, v₁, rfl⟩ := h₁
        obtain ⟨S₂, v₂, rfl⟩ := h₂
        classical
        refine ⟨S₁ ∪ S₂, fun r ↦ (if r ∈ S₁ then v₁ r else 0) + (if r ∈ S₂ then v₂ r else 0), ?_⟩
        have h_ite (S₀ : Finset (Fin n → ℤ)) (v₀ : (Fin n → ℤ) → M) (r : Fin n → ℤ) :
            embedAt (α := α) r (if r ∈ S₀ then v₀ r else 0) =
              if r ∈ S₀ then embedAt (α := α) r (v₀ r) else 0 := by
          split_ifs <;> simp
        simp_rw [_root_.map_add, Finset.sum_add_distrib, h_ite]
        rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
              (fun _ _ h ↦ by simp only [h, ↓reduceIte]),
            ← Finset.sum_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))
              (fun _ _ h ↦ by simp only [h, ↓reduceIte])]
        congr 1 <;> refine Finset.sum_congr rfl fun r hr ↦ by simp only [hr, ↓reduceIte]
    obtain ⟨S, v, hxeq⟩ := hdecomp x hspan
    classical
    let S' := insert m S
    let w : (Fin n → ℤ) → M := fun r ↦ if r ∈ S then v r else 0
    have hxeq' : x = ∑ r ∈ S', embedAt (α := α) r (w r) := by
      rw [hxeq, ← Finset.sum_subset (Finset.subset_insert m S) (fun r _ hr ↦ by simp [w, hr])]
      refine Finset.sum_congr rfl fun r hr ↦ by simp [w, hr]
    have hsum_zero : ∑ r ∈ S', (embedAt (α := α) r (w r) - if r = m then x else 0) = 0 := by
      rw [Finset.sum_sub_distrib, ← hxeq', Finset.sum_ite_eq' S' m (fun _ ↦ x)]
      simp [S']
    have hphi : Function.Injective
        (fun r : Fin n → ℤ ↦ wittCartanWeight K n (α + fun i ↦ (r i : K))) := by
      intro r₁ r₂ hr
      have h1 := wittCartanWeight_injective K n hr
      ext i
      exact Int.cast_injective (add_left_cancel (congrFun h1 i))
    refine ⟨w m, ?_⟩
    have hmem_m := exists_weight_components_mem_of_sum_mem (α := α)
      (⊥ : LieSubmodule K (wittSemiDirect K n) (LarssonTensorField K n M α))
      (S'.image (fun r : Fin n → ℤ ↦ wittCartanWeight K n (α + fun i ↦ (r i : K))))
      (fun lam ↦ if h : ∃ r ∈ S', wittCartanWeight K n (α + fun i ↦ (r i : K)) = lam then
        embedAt (α := α) (Classical.choose h) (w (Classical.choose h)) -
          if Classical.choose h = m then x else 0 else 0)
      (fun lam hlam ↦ by
        obtain ⟨r, hrS', rfl⟩ := Finset.mem_image.mp hlam
        have hex : ∃ r' ∈ S', wittCartanWeight K n (α + fun i ↦ (r' i : K)) =
            wittCartanWeight K n (α + fun i ↦ (r i : K)) := ⟨r, hrS', rfl⟩
        simp only [hex, ↓reduceDIte]
        have hreq : Classical.choose hex = r := hphi (Classical.choose_spec hex).2
        rw [hreq]
        refine Submodule.sub_mem _ (tmul_mem_weightSpace (w r) r) ?_
        by_cases hrm : r = m
        · subst hrm; simp [hx]
        · simp [hrm])
      (by
        rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hphi h)]
        have heq_sum : ∑ r ∈ S',
            (if h : ∃ r' ∈ S', wittCartanWeight K n (α + fun i ↦ (r' i : K)) =
              wittCartanWeight K n (α + fun i ↦ (r i : K)) then
              embedAt (α := α) (Classical.choose h) (w (Classical.choose h)) -
                if Classical.choose h = m then x else 0 else 0) =
            ∑ r ∈ S', (embedAt (α := α) r (w r) - if r = m then x else 0) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hex : ∃ r' ∈ S', wittCartanWeight K n (α + fun i ↦ (r' i : K)) =
              wittCartanWeight K n (α + fun i ↦ (r i : K)) := ⟨r, hr, rfl⟩
          simp only [hex, ↓reduceDIte, hphi (Classical.choose_spec hex).2]
        rw [heq_sum, hsum_zero]; exact Submodule.zero_mem _)
      (wittCartanWeight K n (α + fun i ↦ (m i : K)))
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self m S))
    have hex_m : ∃ r' ∈ S', wittCartanWeight K n (α + fun i ↦ (r' i : K)) =
        wittCartanWeight K n (α + fun i ↦ (m i : K)) := ⟨m, Finset.mem_insert_self m S, rfl⟩
    simp only [hex_m, ↓reduceDIte, hphi (Classical.choose_spec hex_m).2, ↓reduceIte,
      LieSubmodule.mem_bot, sub_eq_zero] at hmem_m
    exact hmem_m
  · rintro _ ⟨v, rfl⟩
    exact tmul_mem_weightSpace v m

/-- `K`-linear equivalence between `M` and the `m`-th Cartan weight space of
`LarssonTensorField K n M α`. -/
noncomputable def weightSpaceEquiv (m : Fin n → ℤ) :
    M ≃ₗ[K] LieModule.weightSpace (LarssonTensorField K n M α)
      (wittCartanWeight K n (α + fun i ↦ (m i : K))) :=
  LinearEquiv.ofBijective
    { toFun := fun v ↦ ⟨embedAt m v, tmul_mem_weightSpace v m⟩
      map_add' := fun u v ↦ Subtype.ext (_root_.map_add (embedAt m) u v)
      map_smul' := fun c v ↦ Subtype.ext (_root_.map_smul (embedAt m) c v) }
    ⟨fun u v huv ↦ by
        have h := congrArg (coeffAt (α := α) m ∘ Subtype.val) huv
        simpa [embedAt, coeffAt_tmul_single] using h,
     fun w ↦ by
        obtain ⟨v, hv⟩ := (weightSpace_eq_range_embedAt (α := α) m).le w.property
        exact ⟨v, Subtype.ext hv⟩⟩

instance [FiniteDimensional K M] (m : Fin n → ℤ) :
    FiniteDimensional K
      (LieModule.weightSpace (LarssonTensorField K n M α)
        (wittCartanWeight K n (α + fun i ↦ (m i : K)))) :=
  (weightSpaceEquiv (α := α) m).finiteDimensional

private theorem hcomp_mem_monomial_sum (S : Finset (Fin n → ℤ)) (w : (Fin n → ℤ) → M)
    {N : LieSubmodule K (wittSemiDirect K n) (LarssonTensorField K n M α)}
    (hyN : (∑ m ∈ S, tmul (α := α) (w m) (AddMonoidAlgebra.single m 1)) ∈ N) :
    ∀ m ∈ S, tmul (α := α) (w m) (AddMonoidAlgebra.single m 1) ∈ N := by
  induction S using Finset.induction_on generalizing w with
  | empty => intro m hm; exact absurd hm (Finset.notMem_empty m)
  | @insert m₁ S' hnotMem ih =>
    have hphi : Function.Injective
        (fun m : Fin n → ℤ ↦ wittCartanWeight K n (α + fun i ↦ (m i : K))) := by
      intro r₁ r₂ hr
      have h1 := wittCartanWeight_injective K n hr
      ext i
      exact Int.cast_injective (add_left_cancel (congrFun h1 i))
    have hS'_mem : ∀ m₂ ∈ S', tmul (α := α) (w m₂) (AddMonoidAlgebra.single m₂ 1) ∈ N := by
      intro m₂ hm₂S'
      have hne12 : m₂ ≠ m₁ := fun h ↦ hnotMem (h ▸ hm₂S')
      have hlam_ne : wittCartanWeight K n (α + fun i ↦ (m₂ i : K)) ≠
          wittCartanWeight K n (α + fun i ↦ (m₁ i : K)) := fun h ↦ hne12 (hphi h)
      obtain ⟨h₀, hh₀⟩ : ∃ h₀ : wittSemiDirectCartan K n,
          wittCartanWeight K n (α + fun i ↦ (m₂ i : K)) h₀ ≠
            wittCartanWeight K n (α + fun i ↦ (m₁ i : K)) h₀ := by
        by_contra! h; exact hlam_ne (LinearMap.ext h)
      let lam₁ := wittCartanWeight K n (α + fun i ↦ (m₁ i : K))
      let y' : LarssonTensorField K n M α :=
        ⁅(h₀ : wittSemiDirect K n),
          ∑ m ∈ insert m₁ S', tmul (α := α) (w m) (AddMonoidAlgebra.single m 1)⁆ -
        lam₁ h₀ • ∑ m ∈ insert m₁ S', tmul (α := α) (w m) (AddMonoidAlgebra.single m 1)
      have hy'N : y' ∈ N := N.sub_mem (N.lie_mem hyN) (N.smul_mem _ hyN)
      have hact : ∀ m : Fin n → ℤ,
          ⁅(h₀ : wittSemiDirect K n), tmul (α := α) (w m) (AddMonoidAlgebra.single m 1)⁆ -
            lam₁ h₀ • tmul (α := α) (w m) (AddMonoidAlgebra.single m 1) =
          tmul (α := α)
            ((wittCartanWeight K n (α + fun i ↦ (m i : K)) h₀ - lam₁ h₀) • w m)
            (AddMonoidAlgebra.single m 1) := fun m ↦ by
        have hmem := (LieModule.mem_weightSpace
          (wittCartanWeight K n (α + fun i ↦ (m i : K)))
          (tmul (α := α) (w m) (AddMonoidAlgebra.single m 1))).mp
          (tmul_mem_weightSpace (w m) m) h₀
        rw [LieSubalgebra.coe_bracket_of_module] at hmem
        rw [hmem, ← sub_smul]
        ext; exact (TensorProduct.smul_tmul' _ _ _).symm
      have hy'_eq : y' = ∑ m ∈ S', tmul (α := α)
          ((wittCartanWeight K n (α + fun i ↦ (m i : K)) h₀ - lam₁ h₀) • w m)
          (AddMonoidAlgebra.single m 1) := by
        dsimp only [y']
        rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_insert hnotMem, hact m₁, sub_self, zero_smul]
        have hz0 : tmul (α := α) (0 : M) (AddMonoidAlgebra.single m₁ 1) = 0 := by
          ext; exact TensorProduct.zero_tmul _ _
        rw [hz0, zero_add]
        exact Finset.sum_congr rfl fun m _ ↦ hact m
      have hscaled := ih (fun m ↦ (wittCartanWeight K n (α + fun i ↦ (m i : K)) h₀ - lam₁ h₀) • w m)
        (hy'_eq ▸ hy'N) m₂ hm₂S'
      have hsmul_eq : tmul (α := α)
          ((wittCartanWeight K n (α + fun i ↦ (m₂ i : K)) h₀ - lam₁ h₀) • w m₂)
          (AddMonoidAlgebra.single m₂ 1) =
          (wittCartanWeight K n (α + fun i ↦ (m₂ i : K)) h₀ - lam₁ h₀) •
            tmul (α := α) (w m₂) (AddMonoidAlgebra.single m₂ 1) := by
        ext; exact TensorProduct.smul_tmul' _ _ _
      rw [hsmul_eq] at hscaled
      have hne0 : wittCartanWeight K n (α + fun i ↦ (m₂ i : K)) h₀ - lam₁ h₀ ≠ 0 :=
        sub_ne_zero.mpr hh₀
      simpa [inv_smul_smul₀ hne0] using N.smul_mem
        (wittCartanWeight K n (α + fun i ↦ (m₂ i : K)) h₀ - lam₁ h₀)⁻¹ hscaled
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hmS'
    · rw [Finset.sum_insert hnotMem] at hyN
      simpa using N.sub_mem hyN (N.sum_mem hS'_mem)
    · exact hS'_mem m hmS'

/-- **Irreducibility of Larsson's tensor field modules.** Over a field $K$ of characteristic
zero, if $M$ is an irreducible $\mathfrak{gl}_n(K)$-module, then $F^\alpha(M)$ is an irreducible
$A \rtimes \mathcal{W}_n$-module for every $\alpha \in K^n$. -/
theorem isIrreducible_larssonTensorField
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M] :
    LieModule.IsIrreducible K (wittSemiDirect K n) (LarssonTensorField K n M α) where
  exists_pair_ne := by
    have hntM : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) M
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : M)
    refine ⟨⊥, ⊤, fun h ↦ ?_⟩
    have hmem : tmul (α := α) v₀ (AddMonoidAlgebra.single 0 (1 : K)) ∈
        (⊥ : LieSubmodule K (wittSemiDirect K n) (LarssonTensorField K n M α)) := by
      rw [h]; exact Submodule.mem_top
    rw [LieSubmodule.mem_bot] at hmem
    have hc := congrArg (coeffAt (α := α) 0) hmem
    simp only [coeffAt_tmul_single, ↓reduceIte, _root_.map_zero] at hc
    exact hv₀ hc
  eq_bot_or_eq_top N := by
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      have hntM : Nontrivial M :=
        LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) M
      obtain ⟨x₀, hx₀N, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show (N : Submodule K (LarssonTensorField K n M α)) ≠ ⊥ from
          fun h ↦ hN (LieSubmodule.toSubmodule_injective h))
      classical
      have hdir := isInternal_weightSpace (K := K) (n := n) (M := M) (α := α)
      obtain ⟨d, hd⟩ := hdir.2 x₀
      have hd_ne : d ≠ 0 := fun h ↦ hx₀_ne (by rw [← hd, h, _root_.map_zero])
      obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀, d lam₀ ≠ 0 := by
        by_contra! h; exact hd_ne (DFinsupp.ext h)
      have hlam₀_mem : (d lam₀ : LarssonTensorField K n M α) ∈ N :=
        exists_weight_components_mem_of_sum_mem N d.support
          (fun l ↦ (d l : LarssonTensorField K n M α))
          (fun l _ ↦ (d l).property)
          (by rw [← hd, ← DirectSum.sum_support_of d, _root_.map_sum] at hx₀N
              simpa [DirectSum.coeAddMonoidHom_of] using hx₀N)
          lam₀ (DFinsupp.mem_support_iff.mpr hlam₀)
      have hlam₀_ne : (d lam₀ : LarssonTensorField K n M α) ≠ 0 := Subtype.coe_ne_coe.mpr hlam₀
      have htmul_add (u₁ u₂ : M) (f : AddMonoidAlgebra K (Fin n → ℤ)) :
          tmul (α := α) (u₁ + u₂) f = tmul (α := α) u₁ f + tmul (α := α) u₂ f := by
        ext; exact TensorProduct.add_tmul u₁ u₂ f
      have htmul_zero (f : AddMonoidAlgebra K (Fin n → ℤ)) :
          tmul (α := α) (0 : M) f = 0 := by ext; exact TensorProduct.zero_tmul _ f
      have htmul_smul (c : K) (u : M) (f : AddMonoidAlgebra K (Fin n → ℤ)) :
          tmul (α := α) (c • u) f = c • tmul (α := α) u f := by
        ext; exact TensorProduct.smul_tmul' c u f
      have hex_tmul : ∃ (v₀ : M) (m₀ : Fin n → ℤ), v₀ ≠ 0 ∧
          tmul (α := α) v₀ (AddMonoidAlgebra.single m₀ 1) ∈ N := by
        have hmerge : ∀ (S₁ S₂ : Finset (Fin n → ℤ)) (w₁ w₂ : (Fin n → ℤ) → M),
            ∃ (S : Finset (Fin n → ℤ)) (w : (Fin n → ℤ) → M),
              (∑ m ∈ S₁, tmul (α := α) (w₁ m) (AddMonoidAlgebra.single m 1)) +
              (∑ m ∈ S₂, tmul (α := α) (w₂ m) (AddMonoidAlgebra.single m 1)) =
              ∑ m ∈ S, tmul (α := α) (w m) (AddMonoidAlgebra.single m 1) := by
          intro S₁ S₂ w₁ w₂
          refine ⟨S₁ ∪ S₂, fun m ↦ (if m ∈ S₁ then w₁ m else 0) + (if m ∈ S₂ then w₂ m else 0), ?_⟩
          have h_ite (S₀ : Finset (Fin n → ℤ)) (w₀ : (Fin n → ℤ) → M) (m : Fin n → ℤ) :
              tmul (α := α) (if m ∈ S₀ then w₀ m else 0) (AddMonoidAlgebra.single m 1) =
                if m ∈ S₀ then tmul (α := α) (w₀ m) (AddMonoidAlgebra.single m 1) else 0 := by
            split_ifs
            · rfl
            · exact htmul_zero _
          simp_rw [htmul_add, Finset.sum_add_distrib, h_ite]
          rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
                (fun _ _ h ↦ by simp only [h, ↓reduceIte]),
              ← Finset.sum_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))
                (fun _ _ h ↦ by simp only [h, ↓reduceIte])]
          congr 1 <;> refine Finset.sum_congr rfl fun m hm ↦ by simp only [hm, ↓reduceIte]
        have hdecomp : ∀ x : M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ),
            ∃ (S : Finset (Fin n → ℤ)) (w : (Fin n → ℤ) → M),
              (⟨x⟩ : LarssonTensorField K n M α) =
                ∑ m ∈ S, tmul (α := α) (w m) (AddMonoidAlgebra.single m 1) := by
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul v f =>
            induction f using AddMonoidAlgebra.induction_linear with
            | zero =>
              refine ⟨∅, fun _ ↦ 0, ?_⟩
              simp only [Finset.sum_empty]; ext; exact TensorProduct.tmul_zero _ _
            | add f₁ f₂ hf₁ hf₂ =>
              obtain ⟨S₁, w₁, hw₁⟩ := hf₁
              obtain ⟨S₂, w₂, hw₂⟩ := hf₂
              obtain ⟨S, w, hmw⟩ := hmerge S₁ S₂ w₁ w₂
              refine ⟨S, w, ?_⟩
              have hsum : (⟨v ⊗ₜ[K] (f₁ + f₂)⟩ : LarssonTensorField K n M α) =
                  ⟨v ⊗ₜ[K] f₁⟩ + ⟨v ⊗ₜ[K] f₂⟩ := by ext; exact TensorProduct.tmul_add _ _ _
              rw [hsum, hw₁, hw₂, hmw]
            | single m c =>
              refine ⟨{m}, fun _ ↦ c • v, ?_⟩
              simp only [Finset.sum_singleton]; ext
              rw [toTensor_tmul, TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single,
                smul_eq_mul, mul_one]
          | add a b ha hb =>
            obtain ⟨S₁, w₁, hw₁⟩ := ha
            obtain ⟨S₂, w₂, hw₂⟩ := hb
            obtain ⟨S, w, hmw⟩ := hmerge S₁ S₂ w₁ w₂
            exact ⟨S, w, by
              have hsum : (⟨a + b⟩ : LarssonTensorField K n M α) = ⟨a⟩ + ⟨b⟩ := rfl
              rw [hsum, hw₁, hw₂, hmw]⟩
        obtain ⟨S, w, hdeq⟩ := hdecomp (d lam₀ : LarssonTensorField K n M α).toTensor
        have hdeq' : (d lam₀ : LarssonTensorField K n M α) =
            ∑ m ∈ S, tmul (α := α) (w m) (AddMonoidAlgebra.single m 1) := hdeq
        have hcomp_S : ∀ m ∈ S, tmul (α := α) (w m) (AddMonoidAlgebra.single m 1) ∈ N :=
          hcomp_mem_monomial_sum S w (hdeq' ▸ hlam₀_mem)
        obtain ⟨m₀, hm₀S, hm₀_ne⟩ : ∃ m₀ ∈ S, w m₀ ≠ 0 := by
          by_contra! hall
          apply hlam₀_ne
          rw [hdeq']
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [hall m hm]; exact htmul_zero _
        exact ⟨w m₀, m₀, hm₀_ne, hcomp_S m₀ hm₀S⟩
      obtain ⟨v₀, m₀, hv₀_ne, hv₀_m₀⟩ := hex_tmul
      have hv₀_zero : tmul (α := α) v₀ (AddMonoidAlgebra.single 0 1) ∈ N := by
        have h := N.lie_mem (x := wittMonomial (-m₀)) hv₀_m₀
        rwa [wittMonomial_lie_tmul, add_neg_cancel] at h
      let M₀ : LieSubmodule K (Matrix (Fin n) (Fin n) K) M :=
        { carrier := {v : M | tmul (α := α) v (AddMonoidAlgebra.single 0 1) ∈ N}
          add_mem' := fun {u w} hu hw ↦ by
            change tmul (α := α) (u + w) (AddMonoidAlgebra.single 0 1) ∈ N
            rw [htmul_add]; exact N.add_mem hu hw
          zero_mem' := by
            change tmul (α := α) (0 : M) (AddMonoidAlgebra.single 0 1) ∈ N
            rw [htmul_zero]; exact N.zero_mem
          smul_mem' := fun c {v} hv ↦ by
            change tmul (α := α) (c • v) (AddMonoidAlgebra.single 0 1) ∈ N
            rw [htmul_smul]; exact N.smul_mem c hv
          lie_mem := fun {A v} hv ↦ by
            change tmul (α := α) ⁅A, v⁆ (AddMonoidAlgebra.single 0 1) ∈ N
            have hA : A = ∑ i : Fin n, ∑ j : Fin n, A j i • Matrix.single j i (1 : K) := by
              ext j₀ i₀
              simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
                mul_boole]
              rw [Fintype.sum_eq_single i₀ (fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]),
                Fintype.sum_eq_single j₀ (fun j hj ↦ by simp [hj])]
              simp
            have hunit : ∀ (i j : Fin n),
                tmul (α := α) ⁅Matrix.single j i (1 : K), v⁆ (AddMonoidAlgebra.single 0 1) ∈ N := by
              intro i j
              have hact1 := N.lie_mem (x := wittSemiDirectDeriv (Pi.single i 1) (eVec j)) hv
              rw [wittSemiDirectDeriv_lie_tmul] at hact1
              have hdot :
                  ((Pi.single i (1 : K)) ⬝ᵥ fun k ↦ (((0 : Fin n → ℤ) k : K) + α k)) = α i := by
                simp
              have hsum_ij :
                  ∑ i' : Fin n, ∑ j' : Fin n,
                    ((Pi.single i (1 : K) : Fin n → K) i' * ((eVec j j' : ℤ) : K)) •
                      tmul (α := α) ⁅Matrix.single j' i' (1 : K), v⁆
                        (AddMonoidAlgebra.single (0 + eVec j) (1 : K)) =
                  tmul (α := α) ⁅Matrix.single j i (1 : K), v⁆
                    (AddMonoidAlgebra.single (0 + eVec j) (1 : K)) := by
                rw [Fintype.sum_eq_single i (fun i' hi' ↦ by simp [Pi.single_eq_of_ne hi']),
                  Fintype.sum_eq_single j (fun j' hj' ↦ by simp [eVec, Pi.single_eq_of_ne hj'])]
                simp [eVec]
              rw [hdot, hsum_ij] at hact1
              have hshift_v :
                  α i • tmul (α := α) v (AddMonoidAlgebra.single (0 + eVec j) (1 : K)) ∈ N := by
                have hmv := N.lie_mem (x := wittMonomial (eVec j)) hv
                rw [wittMonomial_lie_tmul] at hmv
                exact N.smul_mem (α i) hmv
              have hshifted :
                  tmul (α := α) ⁅Matrix.single j i (1 : K), v⁆
                    (AddMonoidAlgebra.single (0 + eVec j) (1 : K)) ∈ N := by
                simpa using N.sub_mem hact1 hshift_v
              have hback := N.lie_mem (x := wittMonomial (-eVec j)) hshifted
              rw [wittMonomial_lie_tmul, add_assoc, add_neg_cancel, add_zero] at hback
              exact hback
            have hlin_m0 : ∀ {u₁ u₂ : M},
                tmul (α := α) u₁ (AddMonoidAlgebra.single 0 1) ∈ N →
                tmul (α := α) u₂ (AddMonoidAlgebra.single 0 1) ∈ N →
                tmul (α := α) (u₁ + u₂) (AddMonoidAlgebra.single 0 1) ∈ N := fun h₁ h₂ ↦ by
              rw [htmul_add]; exact N.add_mem h₁ h₂
            have hzero_m0 : tmul (α := α) (0 : M) (AddMonoidAlgebra.single 0 1) ∈ N := by
              rw [htmul_zero]; exact N.zero_mem
            have hsmul_m0 : ∀ (c : K) {u : M},
                tmul (α := α) u (AddMonoidAlgebra.single 0 1) ∈ N →
                tmul (α := α) (c • u) (AddMonoidAlgebra.single 0 1) ∈ N := fun c {u} hu ↦ by
              rw [htmul_smul]; exact N.smul_mem c hu
            rw [hA, sum_lie]
            refine Finset.sum_induction _
              (fun u ↦ tmul (α := α) u (AddMonoidAlgebra.single 0 1) ∈ N)
              (fun _ _ ↦ hlin_m0) hzero_m0 fun i _ ↦ ?_
            rw [sum_lie]
            refine Finset.sum_induction _
              (fun u ↦ tmul (α := α) u (AddMonoidAlgebra.single 0 1) ∈ N)
              (fun _ _ ↦ hlin_m0) hzero_m0 fun j _ ↦ ?_
            rw [smul_lie]; exact hsmul_m0 (A j i) (hunit i j) }
      have hM₀_top : M₀ = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top M₀).resolve_left fun hbot ↦
        hv₀_ne (by have hm : v₀ ∈ M₀ := hv₀_zero; rw [hbot] at hm; exact hm)
      have hall_tmul : ∀ (v : M) (m : Fin n → ℤ),
          tmul (α := α) v (AddMonoidAlgebra.single m 1) ∈ N := fun v m ↦ by
        have hv₀ : tmul (α := α) v (AddMonoidAlgebra.single 0 1) ∈ N := by
          change v ∈ M₀; rw [hM₀_top]; exact Submodule.mem_top
        have h := N.lie_mem (x := wittMonomial m) hv₀
        rwa [wittMonomial_lie_tmul, zero_add] at h
      have htmul_f : ∀ (v : M) (f : AddMonoidAlgebra K (Fin n → ℤ)),
          tmul (α := α) v f ∈ N := fun v f ↦ by
        induction f using AddMonoidAlgebra.induction_linear with
        | zero =>
          have hz : tmul (α := α) v 0 = 0 := by ext; simp
          rw [hz]; exact N.zero_mem
        | add f₁ f₂ hf₁ hf₂ =>
          have ha : tmul (α := α) v (f₁ + f₂) = tmul (α := α) v f₁ + tmul (α := α) v f₂ := by
            ext; exact TensorProduct.tmul_add _ _ _
          rw [ha]; exact N.add_mem hf₁ hf₂
        | single m c =>
          have hs : tmul (α := α) v (AddMonoidAlgebra.single m c) =
              c • tmul (α := α) v (AddMonoidAlgebra.single m 1) := by
            ext; rw [toTensor_smul, toTensor_tmul, toTensor_tmul, ← TensorProduct.tmul_smul,
              AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hs]; exact N.smul_mem c (hall_tmul v m)
      have hmem_mk : ∀ x : M ⊗[K] AddMonoidAlgebra K (Fin n → ℤ),
          (⟨x⟩ : LarssonTensorField K n M α) ∈ N := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul v f => exact htmul_f v f
        | add a b ha hb => exact N.add_mem ha hb
      rw [eq_top_iff]; intro t _; exact hmem_mk t.toTensor
end Irreducibility
end
end LarssonTensorField
end Derivation
