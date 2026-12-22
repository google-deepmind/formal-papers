module

public import PaperLib.Combinatorics.BooleanFunction.SymplecticCard
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Cardinality of the Orthogonal Group over $\mathbb{F}_2$

Formalizes Janusz's theorem (Theorem 4 of G. J. Janusz, *Parametrization of self-dual codes
by orthogonal matrices over a finite field*, Finite Fields Appl. 13 (2007), 450–491) giving
the exact cardinality of `Matrix.orthogonalGroup (Fin m) (ZMod 2)` for every $m \in \mathbb{N}$.

## Main declarations

* `Matrix.mem_orthogonalGroup_zmodTwo_iff`, `Matrix.mem_orthogonalGroup_zmodTwo_iff_transpose_mul`,
  `Matrix.mem_orthogonalGroup_zmodTwo_iff_dotProduct`, `Matrix.orthogonalGroupToLinearEquiv`,
  `Matrix.orthogonalGroup_zmodTwo_mulVec_ones`: characterizations of binary orthogonal matrices,
  linear isometry bridge, parity preservation, and all-ones invariance $A \mathbf{1} = \mathbf{1}$.
* `Matrix.onesOrthSubmodule`, `Matrix.isCompl_span_ones_onesOrthSubmodule`,
  `Matrix.oddOrthogonalEquiv`, `Matrix.orthogonalGroupOddEquivSymplectic`,
  `Matrix.natCard_orthogonalGroup_zmodTwo_two_mul_add_one`: splitting
  $\mathbb{F}_2^{2k+1} = \mathrm{span}\{\mathbf{1}\} \oplus \mathbf{1}^\perp$ and odd-dimension
  isomorphism $O_{2k+1}(\mathbb{F}_2) \simeq \mathrm{Sp}(2k, 2)$.
* `Matrix.OddDotVec`, `Matrix.orthogonalReflectionZMod2`,
  `Matrix.orthogonalReflectionZMod2_mem_orthogonalGroup`, `Matrix.isPretransitive_oddDotVec`,
  `Matrix.baseOddDotVec`, `Matrix.stabilizerBaseOddDotVecEquiv`,
  `Matrix.natCard_orthogonalGroup_zmodTwo_two_mul_succ`: odd-weight vectors, dot-product
  reflections, pretransitivity in dimension $2k$, stabilizer isomorphism, and even recurrence.
* `Matrix.orthogonalF2Order`, `Matrix.natCard_orthogonalGroup_zmodTwo`,
  `Matrix.card_orthogonalGroup_zmodTwo`, `Matrix.not_isPretransitive_orthogonalGroup_odd`: closed
  product order formula, exact cardinalities, small-$m$ evaluations ($m = 0, \dots, 8$), and
  sharpness checks.

## References

* Minjia Shi, Yaya Li, Wei Cheng, Dean Crnković, Denis Krotov, et al., *Self-dual Hadamard bent
  sequences*, arXiv:2203.16439 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Orthogonal Matrices over $\mathbb{F}_2$ and All-Ones Invariance -/

section OrthogonalZMod2

private lemma zmodTwo_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

private lemma zmodTwo_ne_zero_iff {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  fin_cases a
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h zero_ne_one⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩

/-- Characterization of `Matrix.orthogonalGroup n (ZMod 2)` via $A A^{\mathsf{T}} = I$. -/
theorem mem_orthogonalGroup_zmodTwo_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (ZMod 2)} : A ∈ orthogonalGroup n (ZMod 2) ↔ A * Aᵀ = 1 :=
  mem_orthogonalGroup_iff n (ZMod 2)

/-- Characterization of `Matrix.orthogonalGroup n (ZMod 2)` via $A^{\mathsf{T}} A = I$. -/
theorem mem_orthogonalGroup_zmodTwo_iff_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (ZMod 2)} : A ∈ orthogonalGroup n (ZMod 2) ↔ Aᵀ * A = 1 :=
  mem_orthogonalGroup_iff' n (ZMod 2)

/-- Characterization of `Matrix.orthogonalGroup n (ZMod 2)` via dot-product preservation. -/
theorem mem_orthogonalGroup_zmodTwo_iff_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (ZMod 2)} :
    A ∈ orthogonalGroup n (ZMod 2) ↔
      ∀ x y : n → ZMod 2, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y :=
  mem_orthogonalGroup_iff_dotProduct_mulVec

/-- Orthogonality over $\mathbb{F}_2$ is closed under transposition. -/
theorem transpose_mem_orthogonalGroup_zmodTwo_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (ZMod 2)} :
    Aᵀ ∈ orthogonalGroup n (ZMod 2) ↔ A ∈ orthogonalGroup n (ZMod 2) := by
  rw [mem_orthogonalGroup_zmodTwo_iff, transpose_transpose,
    mem_orthogonalGroup_zmodTwo_iff_transpose_mul]

/-- Scoped `Fintype` instance for `Matrix.orthogonalGroup n (ZMod 2)`. -/
scoped instance instFintypeOrthogonalGroupZMod2 {n : Type*} [Fintype n] [DecidableEq n] :
    Fintype (orthogonalGroup n (ZMod 2)) :=
  Fintype.ofEquiv {A : Matrix n n (ZMod 2) // A * Aᵀ = 1}
    ⟨fun A ↦ ⟨A.val, mem_orthogonalGroup_zmodTwo_iff.mpr A.property⟩,
     fun A ↦ ⟨A.val, mem_orthogonalGroup_zmodTwo_iff.mp A.property⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A linear map on `n → ZMod 2` has orthogonal matrix iff it preserves the dot product. -/
theorem toMatrix'_mem_orthogonalGroup_zmodTwo_iff {n : Type*} [Fintype n] [DecidableEq n]
    (e : (n → ZMod 2) →ₗ[ZMod 2] (n → ZMod 2)) :
    LinearMap.toMatrix' e ∈ orthogonalGroup n (ZMod 2) ↔
      ∀ x y : n → ZMod 2, e x ⬝ᵥ e y = x ⬝ᵥ y := by
  rw [mem_orthogonalGroup_zmodTwo_iff_dotProduct]
  simp_rw [LinearMap.toMatrix'_mulVec]

/-- Linear automorphism of `n → ZMod 2` induced by `A : Matrix.orthogonalGroup n (ZMod 2)`. -/
def orthogonalGroupToLinearEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (A : orthogonalGroup n (ZMod 2)) : (n → ZMod 2) ≃ₗ[ZMod 2] (n → ZMod 2) :=
  Matrix.toLin'OfInv
    (mem_orthogonalGroup_zmodTwo_iff_transpose_mul.mp A.property)
    (mem_orthogonalGroup_zmodTwo_iff.mp A.property)

/-- Underlying linear-map equality for `Matrix.orthogonalGroupToLinearEquiv`. -/
theorem orthogonalGroupToLinearEquiv_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : orthogonalGroup n (ZMod 2)) :
    (orthogonalGroupToLinearEquiv A : (n → ZMod 2) →ₗ[ZMod 2] (n → ZMod 2)) =
      Matrix.toLin' A.val := by rfl

/-- Evaluating `Matrix.orthogonalGroupToLinearEquiv A` on a vector `x`. -/
@[simp, grind =]
theorem orthogonalGroupToLinearEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : orthogonalGroup n (ZMod 2)) (x : n → ZMod 2) :
    orthogonalGroupToLinearEquiv A x = A.val *ᵥ x := by rfl

/-- Evaluating `(Matrix.orthogonalGroupToLinearEquiv A).symm` on a vector `x`. -/
@[simp, grind =]
theorem orthogonalGroupToLinearEquiv_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : orthogonalGroup n (ZMod 2)) (x : n → ZMod 2) :
    (orthogonalGroupToLinearEquiv A).symm x = A.valᵀ *ᵥ x := by rfl

/-- `Matrix.orthogonalGroupToLinearEquiv` sends the identity matrix to `LinearEquiv.refl`. -/
@[simp]
theorem orthogonalGroupToLinearEquiv_one {n : Type*} [Fintype n] [DecidableEq n] :
    orthogonalGroupToLinearEquiv (1 : orthogonalGroup n (ZMod 2)) =
      LinearEquiv.refl (ZMod 2) (n → ZMod 2) := by
  ext x i; simp

/-- `Matrix.orthogonalGroupToLinearEquiv` respects multiplication. -/
theorem orthogonalGroupToLinearEquiv_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : orthogonalGroup n (ZMod 2)) :
    orthogonalGroupToLinearEquiv (A * B) =
      (orthogonalGroupToLinearEquiv B).trans (orthogonalGroupToLinearEquiv A) := by
  ext x i; simp [Matrix.mulVec_mulVec]

/-- Over $\mathbb{F}_2$, the self-dot-product $x \cdot x$ equals $\sum_i x_i$. -/
theorem dotProduct_self_zmodTwo {n : Type*} [Fintype n] (x : n → ZMod 2) :
    x ⬝ᵥ x = ∑ i : n, x i := by
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ zmodTwo_mul_self (x i)

/-- Over $\mathbb{F}_2$, the dot product with the all-ones vector equals $\sum_i x_i$. -/
theorem dotProduct_ones_zmodTwo {n : Type*} [Fintype n] (x : n → ZMod 2) :
    (fun _ : n ↦ (1 : ZMod 2)) ⬝ᵥ x = ∑ i : n, x i := by simp [dotProduct]

/-- On `Fin m → ZMod 2`, the self-dot-product equals `BooleanFunction.allOnesForm`. -/
theorem dotProduct_self_eq_allOnesForm {m : ℕ} (x : Fin m → ZMod 2) :
    x ⬝ᵥ x = BooleanFunction.allOnesForm x := dotProduct_self_zmodTwo x

/-- Every matrix in `Matrix.orthogonalGroup n (ZMod 2)` preserves the coordinate sum. -/
theorem sum_mulVec_of_mem_orthogonalGroup_zmodTwo {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (ZMod 2)} (hA : A ∈ orthogonalGroup n (ZMod 2)) (x : n → ZMod 2) :
    ∑ i : n, (A *ᵥ x) i = ∑ i : n, x i := by
  calc ∑ i : n, (A *ᵥ x) i
      = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := (dotProduct_self_zmodTwo (A *ᵥ x)).symm
    _ = x ⬝ᵥ x := (mem_orthogonalGroup_zmodTwo_iff_dotProduct.mp hA) x x
    _ = ∑ i : n, x i := dotProduct_self_zmodTwo x

/-- Every matrix in `Matrix.orthogonalGroup (Fin m) (ZMod 2)` preserves
`BooleanFunction.allOnesForm`. -/
theorem allOnesForm_mulVec_of_mem_orthogonalGroup {m : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod 2)} (hA : A ∈ orthogonalGroup (Fin m) (ZMod 2))
    (x : Fin m → ZMod 2) :
    BooleanFunction.allOnesForm (A *ᵥ x) = BooleanFunction.allOnesForm x :=
  sum_mulVec_of_mem_orthogonalGroup_zmodTwo hA x

/-- Every matrix in `Matrix.orthogonalGroup n (ZMod 2)` fixes the all-ones vector $\mathbf{1}$. -/
theorem mulVec_ones_of_mem_orthogonalGroup_zmodTwo {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (ZMod 2)} (hA : A ∈ orthogonalGroup n (ZMod 2)) :
    A *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  have hAt : Aᵀ ∈ orthogonalGroup n (ZMod 2) :=
    transpose_mem_orthogonalGroup_zmodTwo_iff.mpr hA
  ext j
  have hdot : (Pi.single j (1 : ZMod 2)) ⬝ᵥ (A *ᵥ fun _ ↦ 1) =
      (Pi.single j (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1) := by
    calc (Pi.single j (1 : ZMod 2)) ⬝ᵥ (A *ᵥ fun _ ↦ 1)
        = (Pi.single j (1 : ZMod 2) ᵥ* A) ⬝ᵥ (fun _ ↦ 1) :=
          dotProduct_mulVec (Pi.single j (1 : ZMod 2)) A (fun _ ↦ 1)
      _ = (Aᵀ *ᵥ Pi.single j (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1) := by rw [mulVec_transpose]
      _ = ∑ i : n, (Aᵀ *ᵥ Pi.single j (1 : ZMod 2)) i := by
          rw [dotProduct_comm, dotProduct_ones_zmodTwo]
      _ = ∑ i : n, (Pi.single j (1 : ZMod 2) : n → ZMod 2) i :=
          sum_mulVec_of_mem_orthogonalGroup_zmodTwo hAt _
      _ = (Pi.single j (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1) := by
          rw [dotProduct_comm, dotProduct_ones_zmodTwo]
  simpa [single_dotProduct] using hdot

/-- Every element of `Matrix.orthogonalGroup n (ZMod 2)` fixes the all-ones vector $\mathbf{1}$. -/
@[simp, grind =]
theorem orthogonalGroup_zmodTwo_mulVec_ones {n : Type*} [Fintype n] [DecidableEq n]
    (A : orthogonalGroup n (ZMod 2)) : A.val *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 :=
  mulVec_ones_of_mem_orthogonalGroup_zmodTwo A.property

end OrthogonalZMod2

/-! ### 2. Odd Dimensions: Isomorphism with `BooleanFunction.offDiagSymplecticGroup` -/

section OddOrthogonalToSymplectic

/-- Orthogonal complement $\mathbf{1}^\perp \subseteq \mathbb{F}_2^m$ of the all-ones vector
with respect to the standard dot product. -/
def onesOrthSubmodule (m : ℕ) : Submodule (ZMod 2) (Fin m → ZMod 2) where
  carrier := {y | (fun _ ↦ 1) ⬝ᵥ y = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, dotProduct_add] at hx hy ⊢; simp [hx, hy]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, dotProduct_smul, smul_eq_mul] at hx ⊢; simp [hx]

/-- Carrier unfolding of `Matrix.onesOrthSubmodule`. -/
theorem onesOrthSubmodule_def (m : ℕ) :
    (onesOrthSubmodule m : Set (Fin m → ZMod 2)) = {y | (fun _ ↦ 1) ⬝ᵥ y = 0} := by rfl

/-- Membership characterization for `Matrix.onesOrthSubmodule`. -/
@[simp, grind =]
theorem mem_onesOrthSubmodule_iff {m : ℕ} {y : Fin m → ZMod 2} :
    y ∈ onesOrthSubmodule m ↔ (fun _ ↦ 1) ⬝ᵥ y = 0 := by rfl

/-- Membership in `Matrix.onesOrthSubmodule m` via `BooleanFunction.allOnesForm`. -/
theorem mem_onesOrthSubmodule_iff_allOnesForm {m : ℕ} {y : Fin m → ZMod 2} :
    y ∈ onesOrthSubmodule m ↔ BooleanFunction.allOnesForm y = 0 := by
  rw [mem_onesOrthSubmodule_iff, dotProduct_ones_zmodTwo, BooleanFunction.allOnesForm_def]

private lemma ones_dotProduct_ones_odd (k : ℕ) :
    (fun _ : Fin (2 * k + 1) ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1) = 1 := by
  rw [dotProduct_ones_zmodTwo]
  simp [(Nat.odd_iff.mpr (by omega : (2 * k + 1) % 2 = 1)).natCast_zmod_two]

private lemma add_ones_dotProduct_mem_onesOrthSubmodule {k : ℕ}
    (v : Fin (2 * k + 1) → ZMod 2) :
    v + ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1) ∈ onesOrthSubmodule (2 * k + 1) := by
  rw [mem_onesOrthSubmodule_iff, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ones_dotProduct_ones_odd, mul_one, CharTwo.add_self_eq_zero]

/-- In odd dimension $2k + 1$, $\mathbb{F}_2^{2k+1}$ splits as the direct sum
$\mathrm{span}\{\mathbf{1}\} \oplus \mathbf{1}^\perp$. -/
theorem isCompl_span_ones_onesOrthSubmodule (k : ℕ) :
    IsCompl
      (Submodule.span (ZMod 2) {(fun _ : Fin (2 * k + 1) ↦ (1 : ZMod 2))})
      (onesOrthSubmodule (2 * k + 1)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨⟨c, rfl⟩, hv2⟩
    rw [mem_onesOrthSubmodule_iff, dotProduct_smul, smul_eq_mul,
      ones_dotProduct_ones_odd, mul_one] at hv2
    simp [hv2]
  · rw [eq_top_iff]
    intro v _
    have hvsplit :
        v = ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1) +
          (v + ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      rw [add_comm (v i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [hvsplit]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      (add_ones_dotProduct_mem_onesOrthSubmodule v)

private lemma allOnesForm_add_allOnesForm_two_mul {k : ℕ} (x : Fin (2 * k) → ZMod 2) :
    BooleanFunction.allOnesForm (fun i : Fin (2 * k) ↦ x i + BooleanFunction.allOnesForm x) =
      BooleanFunction.allOnesForm x := by
  rw [BooleanFunction.allOnesForm_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    (even_two_mul k).natCast_zmod_two, zero_mul, add_zero]
  rfl

private lemma oddOrthogonalEquiv_toFun_mem {k : ℕ} (x : Fin (2 * k) → ZMod 2) :
    Fin.snoc (fun i ↦ x i + BooleanFunction.allOnesForm x)
        (BooleanFunction.allOnesForm x) ∈ onesOrthSubmodule (2 * k + 1) := by
  rw [mem_onesOrthSubmodule_iff, dotProduct_ones_zmodTwo, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← BooleanFunction.allOnesForm_def, allOnesForm_add_allOnesForm_two_mul,
    CharTwo.add_self_eq_zero]

private lemma allOnesForm_oddOrthogonalEquiv_inv {k : ℕ}
    (y : onesOrthSubmodule (2 * k + 1)) :
    BooleanFunction.allOnesForm
        (fun i : Fin (2 * k) ↦ y.val i.castSucc + y.val (Fin.last (2 * k))) =
      y.val (Fin.last (2 * k)) := by
  have hy := mem_onesOrthSubmodule_iff.mp y.property
  rw [dotProduct_ones_zmodTwo, Fin.sum_univ_castSucc] at hy
  rw [BooleanFunction.allOnesForm_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, (even_two_mul k).natCast_zmod_two,
    zero_mul, add_zero]
  simpa [add_assoc, CharTwo.add_self_eq_zero] using
    congr_arg (fun z ↦ z + y.val (Fin.last (2 * k))) hy

/-- Explicit linear isomorphism $\Phi_k : \mathbb{F}_2^{2k} \simeq_{\mathbb{F}_2}
\mathbf{1}^\perp \subseteq \mathbb{F}_2^{2k+1}$ sending $x$ to
$\mathrm{snoc}(i \mapsto x_i + \ell_{2k}(x),\, \ell_{2k}(x))$. -/
def oddOrthogonalEquiv (k : ℕ) :
    (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] onesOrthSubmodule (2 * k + 1) where
  toFun x :=
    ⟨Fin.snoc (fun i ↦ x i + BooleanFunction.allOnesForm x) (BooleanFunction.allOnesForm x),
      oddOrthogonalEquiv_toFun_mem x⟩
  map_add' x z := by
    ext j
    refine Fin.lastCases (by simp [Fin.snoc_last]) (fun i ↦ ?_) j
    simp only [Fin.snoc_castSucc, Submodule.coe_add, Pi.add_apply,
      BooleanFunction.allOnesForm_add]; ring
  map_smul' c x := by
    ext j
    refine Fin.lastCases (by simp [Fin.snoc_last, smul_eq_mul]) (fun i ↦ ?_) j
    simp only [Fin.snoc_castSucc, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      BooleanFunction.allOnesForm_smul, RingHom.id_apply]; ring
  invFun y := fun i ↦ y.val i.castSucc + y.val (Fin.last (2 * k))
  left_inv x := by ext i; simp [Fin.snoc_castSucc, add_assoc, CharTwo.add_self_eq_zero]
  right_inv y := by
    ext j
    refine Fin.lastCases (by simp [Fin.snoc_last, allOnesForm_oddOrthogonalEquiv_inv])
      (fun i ↦ by
        simp [Fin.snoc_castSucc, allOnesForm_oddOrthogonalEquiv_inv, add_assoc,
          CharTwo.add_self_eq_zero]) j

/-- Definitional evaluation of `Matrix.oddOrthogonalEquiv` as a vector in
$\mathbb{F}_2^{2k+1}$. -/
theorem oddOrthogonalEquiv_def (k : ℕ) (x : Fin (2 * k) → ZMod 2) :
    (oddOrthogonalEquiv k x : Fin (2 * k + 1) → ZMod 2) =
      Fin.snoc (fun i ↦ x i + BooleanFunction.allOnesForm x)
        (BooleanFunction.allOnesForm x) := by rfl

/-- Evaluating `Matrix.oddOrthogonalEquiv` on $x \in \mathbb{F}_2^{2k}$. -/
@[simp, grind =]
theorem oddOrthogonalEquiv_apply (k : ℕ) (x : Fin (2 * k) → ZMod 2) :
    (oddOrthogonalEquiv k x : Fin (2 * k + 1) → ZMod 2) =
      Fin.snoc (fun i ↦ x i + BooleanFunction.allOnesForm x)
        (BooleanFunction.allOnesForm x) := by rfl

/-- Evaluating `(Matrix.oddOrthogonalEquiv k).symm` on $y \in \mathbf{1}^\perp$. -/
@[simp, grind =]
theorem oddOrthogonalEquiv_symm_apply (k : ℕ) (y : onesOrthSubmodule (2 * k + 1)) :
    (oddOrthogonalEquiv k).symm y = fun i ↦ y.val i.castSucc + y.val (Fin.last (2 * k)) := by rfl

/-- `Matrix.oddOrthogonalEquiv` transports the standard dot product on $\mathbf{1}^\perp$ to
`BooleanFunction.offDiagSymplecticForm` on $\mathbb{F}_2^{2k}$. -/
theorem dotProduct_oddOrthogonalEquiv_eq_offDiagSymplecticForm (k : ℕ)
    (x z : Fin (2 * k) → ZMod 2) :
    (oddOrthogonalEquiv k x : Fin (2 * k + 1) → ZMod 2) ⬝ᵥ
        (oddOrthogonalEquiv k z : Fin (2 * k + 1) → ZMod 2) =
      BooleanFunction.offDiagSymplecticForm (2 * k) x z := by
  rw [oddOrthogonalEquiv_apply, oddOrthogonalEquiv_apply,
    BooleanFunction.offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct,
    dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsum :
      (∑ i : Fin (2 * k),
          (x i + BooleanFunction.allOnesForm x) * (z i + BooleanFunction.allOnesForm z)) =
        x ⬝ᵥ z := by
    calc (∑ i : Fin (2 * k),
            (x i + BooleanFunction.allOnesForm x) * (z i + BooleanFunction.allOnesForm z))
        = ∑ i : Fin (2 * k),
            (x i * z i + x i * BooleanFunction.allOnesForm z +
              BooleanFunction.allOnesForm x * z i +
              BooleanFunction.allOnesForm x * BooleanFunction.allOnesForm z) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = x ⬝ᵥ z + (∑ i : Fin (2 * k), x i) * BooleanFunction.allOnesForm z +
            BooleanFunction.allOnesForm x * (∑ i : Fin (2 * k), z i) +
            ((2 * k : ℕ) : ZMod 2) *
              (BooleanFunction.allOnesForm x * BooleanFunction.allOnesForm z) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dotProduct]; ring
      _ = x ⬝ᵥ z := by
          rw [← BooleanFunction.allOnesForm_def, ← BooleanFunction.allOnesForm_def,
            (even_two_mul k).natCast_zmod_two, zero_mul, add_zero, add_assoc,
            CharTwo.add_self_eq_zero, add_zero]
  rw [hsum, add_comm]

private lemma orthogonalGroup_mulVec_mem_onesOrthSubmodule {k : ℕ}
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) (ZMod 2)}
    (hA : A ∈ orthogonalGroup (Fin (2 * k + 1)) (ZMod 2))
    (y : onesOrthSubmodule (2 * k + 1)) :
    A *ᵥ y.val ∈ onesOrthSubmodule (2 * k + 1) := by
  rw [mem_onesOrthSubmodule_iff, ← mulVec_ones_of_mem_orthogonalGroup_zmodTwo hA,
    (mem_orthogonalGroup_zmodTwo_iff_dotProduct.mp hA) _ y.val]
  exact mem_onesOrthSubmodule_iff.mp y.property

private def restrictOddOrth {k : ℕ} (A : orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) :
    onesOrthSubmodule (2 * k + 1) ≃ₗ[ZMod 2] onesOrthSubmodule (2 * k + 1) where
  toFun y := ⟨A.val *ᵥ y.val, orthogonalGroup_mulVec_mem_onesOrthSubmodule A.property y⟩
  map_add' x y := Subtype.ext (Matrix.mulVec_add A.val x.val y.val)
  map_smul' c y := Subtype.ext (Matrix.mulVec_smul A.val c y.val)
  invFun y :=
    ⟨A.valᵀ *ᵥ y.val,
      orthogonalGroup_mulVec_mem_onesOrthSubmodule
        (transpose_mem_orthogonalGroup_zmodTwo_iff.mpr A.property) y⟩
  left_inv y := Subtype.ext <| by
    change A.valᵀ *ᵥ (A.val *ᵥ y.val) = y.val
    rw [Matrix.mulVec_mulVec, mem_orthogonalGroup_zmodTwo_iff_transpose_mul.mp A.property,
      Matrix.one_mulVec]
  right_inv y := Subtype.ext <| by
    change A.val *ᵥ (A.valᵀ *ᵥ y.val) = y.val
    rw [Matrix.mulVec_mulVec, mem_orthogonalGroup_zmodTwo_iff.mp A.property, Matrix.one_mulVec]

private def projOnesOrth (k : ℕ) :
    (Fin (2 * k + 1) → ZMod 2) →ₗ[ZMod 2] onesOrthSubmodule (2 * k + 1) where
  toFun v := ⟨v + ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1), add_ones_dotProduct_mem_onesOrthSubmodule v⟩
  map_add' u v := by
    ext i; simp only [Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct_add, mul_one]; ring
  map_smul' c v := by
    ext i; simp only [SetLike.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct_smul, mul_one, RingHom.id_apply]; ring

private lemma projOnesOrth_ones (k : ℕ) : projOnesOrth k (fun _ ↦ 1) = 0 := by
  ext i; simp [projOnesOrth, ones_dotProduct_ones_odd, CharTwo.add_self_eq_zero]

private lemma projOnesOrth_mem {k : ℕ} (y : onesOrthSubmodule (2 * k + 1)) :
    projOnesOrth k y.val = y := by
  ext i; simp [projOnesOrth, mem_onesOrthSubmodule_iff.mp y.property]

private def extendSymplecticLin {k : ℕ}
    (K : (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2)) :
    (Fin (2 * k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * k + 1) → ZMod 2) where
  toFun v :=
    ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1) +
      (oddOrthogonalEquiv k (K ((oddOrthogonalEquiv k).symm (projOnesOrth k v)))).val
  map_add' u v := by
    rw [dotProduct_add, add_smul, map_add, map_add, map_add, map_add, Submodule.coe_add]; abel
  map_smul' c v := by
    rw [dotProduct_smul, smul_eq_mul, mul_smul, map_smul, map_smul, map_smul, map_smul,
      SetLike.val_smul, smul_add, RingHom.id_apply]

private lemma extendSymplecticLin_apply_ones {k : ℕ}
    (K : (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2)) :
    extendSymplecticLin K (fun _ ↦ 1) = fun _ ↦ 1 := by
  change ((fun _ : Fin (2 * k + 1) ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ 1)) • (fun _ ↦ 1) +
      (oddOrthogonalEquiv k (K ((oddOrthogonalEquiv k).symm (projOnesOrth k (fun _ ↦ 1))))).val = _
  rw [projOnesOrth_ones, map_zero, map_zero, map_zero, ZeroMemClass.coe_zero, add_zero,
    ones_dotProduct_ones_odd, one_smul]

private lemma extendSymplecticLin_apply_mem {k : ℕ}
    (K : (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2))
    (y : onesOrthSubmodule (2 * k + 1)) :
    extendSymplecticLin K y.val =
        (oddOrthogonalEquiv k (K ((oddOrthogonalEquiv k).symm y))).val := by
  change ((fun _ ↦ 1) ⬝ᵥ y.val) • (fun _ ↦ 1) +
      (oddOrthogonalEquiv k (K ((oddOrthogonalEquiv k).symm (projOnesOrth k y.val)))).val = _
  rw [projOnesOrth_mem, mem_onesOrthSubmodule_iff.mp y.property, zero_smul, zero_add]

private lemma dotProduct_extendSymplecticLin {k : ℕ}
    (K : BooleanFunction.offDiagSymplecticGroup (2 * k))
    (u v : Fin (2 * k + 1) → ZMod 2) :
    extendSymplecticLin K.val u ⬝ᵥ extendSymplecticLin K.val v = u ⬝ᵥ v := by
  let u₀ := projOnesOrth k u
  let v₀ := projOnesOrth k v
  let w₁ := oddOrthogonalEquiv k (K.val ((oddOrthogonalEquiv k).symm u₀))
  let w₂ := oddOrthogonalEquiv k (K.val ((oddOrthogonalEquiv k).symm v₀))
  have hw₁ : (fun _ ↦ 1) ⬝ᵥ w₁.val = 0 := mem_onesOrthSubmodule_iff.mp w₁.property
  have hw₂ : (fun _ ↦ 1) ⬝ᵥ w₂.val = 0 := mem_onesOrthSubmodule_iff.mp w₂.property
  have h1w₁ : w₁.val ⬝ᵥ (fun _ ↦ 1) = 0 := by rw [dotProduct_comm, hw₁]
  have hw_dot : w₁.val ⬝ᵥ w₂.val = u₀.val ⬝ᵥ v₀.val := by
    calc w₁.val ⬝ᵥ w₂.val
        = BooleanFunction.offDiagSymplecticForm (2 * k)
            (K.val ((oddOrthogonalEquiv k).symm u₀)) (K.val ((oddOrthogonalEquiv k).symm v₀)) :=
          dotProduct_oddOrthogonalEquiv_eq_offDiagSymplecticForm k _ _
      _ = BooleanFunction.offDiagSymplecticForm (2 * k)
            ((oddOrthogonalEquiv k).symm u₀) ((oddOrthogonalEquiv k).symm v₀) :=
          (BooleanFunction.mem_offDiagSymplecticGroup_iff.mp K.property) _ _
      _ = u₀.val ⬝ᵥ v₀.val := by
          simpa only [LinearEquiv.apply_symm_apply] using
            (dotProduct_oddOrthogonalEquiv_eq_offDiagSymplecticForm k
              ((oddOrthogonalEquiv k).symm u₀) ((oddOrthogonalEquiv k).symm v₀)).symm
  have huv₀ : u₀.val ⬝ᵥ v₀.val = u ⬝ᵥ v + ((fun _ ↦ 1) ⬝ᵥ u) * ((fun _ ↦ 1) ⬝ᵥ v) := by
    change (u + ((fun _ ↦ 1) ⬝ᵥ u) • (fun _ ↦ 1)) ⬝ᵥ
        (v + ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1)) = _
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ones_dotProduct_ones_odd, mul_one, dotProduct_comm u (fun _ ↦ 1)]
    generalize u ⬝ᵥ v = d, (fun _ : Fin (2 * k + 1) ↦ (1 : ZMod 2)) ⬝ᵥ u = a,
      (fun _ : Fin (2 * k + 1) ↦ (1 : ZMod 2)) ⬝ᵥ v = b
    rw [CharTwo.add_self_eq_zero, mul_zero, add_zero]
  change (((fun _ ↦ 1) ⬝ᵥ u) • (fun _ ↦ 1) + w₁.val) ⬝ᵥ
      (((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1) + w₂.val) = u ⬝ᵥ v
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    ones_dotProduct_ones_odd, hw₂, h1w₁, mul_zero, add_zero, zero_add, mul_one, hw_dot, huv₀]
  generalize u ⬝ᵥ v = d, (fun _ : Fin (2 * k + 1) ↦ (1 : ZMod 2)) ⬝ᵥ u = a,
    (fun _ : Fin (2 * k + 1) ↦ (1 : ZMod 2)) ⬝ᵥ v = b
  rw [show b * a + (d + a * b) = d + (a * b + a * b) by ring, CharTwo.add_self_eq_zero, add_zero]

/-- Group isomorphism between `Matrix.orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)` and
`BooleanFunction.offDiagSymplecticGroup (2 * k)`. -/
def orthogonalGroupOddEquivSymplectic (k : ℕ) :
    orthogonalGroup (Fin (2 * k + 1)) (ZMod 2) ≃*
      BooleanFunction.offDiagSymplecticGroup (2 * k) where
  toFun A :=
    ⟨(oddOrthogonalEquiv k).trans ((restrictOddOrth A).trans (oddOrthogonalEquiv k).symm), by
      rw [BooleanFunction.mem_offDiagSymplecticGroup_iff]
      intro x z
      simp only [LinearEquiv.trans_apply]
      rw [← dotProduct_oddOrthogonalEquiv_eq_offDiagSymplecticForm,
        ← dotProduct_oddOrthogonalEquiv_eq_offDiagSymplecticForm,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change (A.val *ᵥ (oddOrthogonalEquiv k x).val) ⬝ᵥ (A.val *ᵥ (oddOrthogonalEquiv k z).val) =
        (oddOrthogonalEquiv k x).val ⬝ᵥ (oddOrthogonalEquiv k z).val
      exact (mem_orthogonalGroup_zmodTwo_iff_dotProduct.mp A.property) _ _⟩
  invFun K :=
    ⟨LinearMap.toMatrix' (extendSymplecticLin K.val),
      (toMatrix'_mem_orthogonalGroup_zmodTwo_iff _).mpr (dotProduct_extendSymplecticLin K)⟩
  left_inv A := by
    refine Subtype.ext (Matrix.mulVecLin_injective (LinearMap.ext fun v ↦ ?_))
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
    have hvsplit : v = ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1) + (projOnesOrth k v).val := by
      ext r
      change v r = ((fun _ ↦ 1) ⬝ᵥ v) * 1 + (v r + ((fun _ ↦ 1) ⬝ᵥ v) * 1)
      rw [add_comm (v r), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    conv_lhs => rw [hvsplit]
    rw [map_add, map_smul, extendSymplecticLin_apply_ones]
    dsimp only
    rw [extendSymplecticLin_apply_mem _ (projOnesOrth k v)]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1) +
        A.val *ᵥ (v + ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1)) = A.val *ᵥ v
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, orthogonalGroup_zmodTwo_mulVec_ones,
      add_comm (A.val *ᵥ v), ← add_assoc]
    ext r
    simp [CharTwo.add_self_eq_zero]
  right_inv K := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    simp only [LinearEquiv.trans_apply]
    have hres :
        restrictOddOrth
            ⟨LinearMap.toMatrix' (extendSymplecticLin K.val),
              (toMatrix'_mem_orthogonalGroup_zmodTwo_iff _).mpr
                (dotProduct_extendSymplecticLin K)⟩
            (oddOrthogonalEquiv k x) =
          oddOrthogonalEquiv k (K.val x) := by
      apply Subtype.ext
      change LinearMap.toMatrix' (extendSymplecticLin K.val) *ᵥ (oddOrthogonalEquiv k x).val =
        (oddOrthogonalEquiv k (K.val x)).val
      rw [LinearMap.toMatrix'_mulVec, extendSymplecticLin_apply_mem,
        LinearEquiv.symm_apply_apply]
    exact (congr_arg (oddOrthogonalEquiv k).symm hres).trans (LinearEquiv.symm_apply_apply _ _)
  map_mul' A₁ A₂ := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    simp only [Subgroup.coe_mul, LinearEquiv.trans_apply, mul_apply_eq_comp]
    congr 1
    apply Subtype.ext
    change (A₁.val * A₂.val) *ᵥ (oddOrthogonalEquiv k x).val =
      A₁.val *ᵥ (oddOrthogonalEquiv k ((oddOrthogonalEquiv k).symm
        ⟨A₂.val *ᵥ (oddOrthogonalEquiv k x).val, _⟩)).val
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec]

/-- Function-valued unfolding of `Matrix.orthogonalGroupOddEquivSymplectic`. -/
theorem orthogonalGroupOddEquivSymplectic_def (k : ℕ)
    (A : orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) :
    ((orthogonalGroupOddEquivSymplectic k A :
        BooleanFunction.offDiagSymplecticGroup (2 * k)) :
        (Fin (2 * k) → ZMod 2) → (Fin (2 * k) → ZMod 2)) =
      fun x i ↦
        (A.val *ᵥ (oddOrthogonalEquiv k x).val) i.castSucc +
          (A.val *ᵥ (oddOrthogonalEquiv k x).val) (Fin.last (2 * k)) := by rfl

/-- Evaluating `Matrix.orthogonalGroupOddEquivSymplectic k A` on $x \in \mathbb{F}_2^{2k}$. -/
@[simp, grind =]
theorem orthogonalGroupOddEquivSymplectic_apply (k : ℕ)
    (A : orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) (x : Fin (2 * k) → ZMod 2) :
    ((orthogonalGroupOddEquivSymplectic k A : BooleanFunction.offDiagSymplecticGroup (2 * k)) :
        (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2)) x =
      fun i ↦
        (A.val *ᵥ (oddOrthogonalEquiv k x).val) i.castSucc +
          (A.val *ᵥ (oddOrthogonalEquiv k x).val) (Fin.last (2 * k)) := by rfl

/-- Evaluating `(Matrix.orthogonalGroupOddEquivSymplectic k).symm K` on
$v \in \mathbb{F}_2^{2k+1}$. -/
@[simp, grind =]
theorem orthogonalGroupOddEquivSymplectic_symm_apply (k : ℕ)
    (K : BooleanFunction.offDiagSymplecticGroup (2 * k)) (v : Fin (2 * k + 1) → ZMod 2) :
    ((orthogonalGroupOddEquivSymplectic k).symm K).val *ᵥ v =
      ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1) +
        (oddOrthogonalEquiv k (K.val (fun i ↦ v i.castSucc + v (Fin.last (2 * k))))).val := by
  change LinearMap.toMatrix' (extendSymplecticLin K.val) *ᵥ v = _
  rw [LinearMap.toMatrix'_mulVec]
  change ((fun _ ↦ 1) ⬝ᵥ v) • (fun _ ↦ 1) +
      (oddOrthogonalEquiv k (K.val ((oddOrthogonalEquiv k).symm (projOnesOrth k v)))).val = _
  have harg :
      (oddOrthogonalEquiv k).symm (projOnesOrth k v) =
        fun i ↦ v i.castSucc + v (Fin.last (2 * k)) := by
    ext i
    change v i.castSucc + ((fun _ ↦ 1) ⬝ᵥ v) * 1 + (v (Fin.last (2 * k)) +
      ((fun _ ↦ 1) ⬝ᵥ v) * 1) = _
    generalize (fun _ : Fin (2 * k + 1) ↦ (1 : ZMod 2)) ⬝ᵥ v = c
    rw [show v i.castSucc + c * 1 + (v (Fin.last (2 * k)) + c * 1) =
        v i.castSucc + v (Fin.last (2 * k)) + (c + c) by ring,
      CharTwo.add_self_eq_zero, add_zero]
  rw [harg]

/-- Exact cardinality of `Matrix.orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)` via
`BooleanFunction.offDiagSymplecticGroupOrder (2 * k)`. -/
theorem natCard_orthogonalGroup_zmodTwo_two_mul_add_one (k : ℕ) :
    Nat.card (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) =
      BooleanFunction.offDiagSymplecticGroupOrder (2 * k) := by
  rw [Nat.card_congr (orthogonalGroupOddEquivSymplectic k).toEquiv,
    BooleanFunction.natCard_offDiagSymplecticGroup_eq_order (even_two_mul k)]

end OddOrthogonalToSymplectic

/-! ### 3. Even Dimensions: Odd-Weight Transitivity and Stabilizer -/

section EvenOrthogonalTransitivityAndStabilizer

/-- Vectors $v \in \mathbb{F}_2^n$ with odd self-dot-product $v \cdot v = 1$. -/
@[expose] def OddDotVec (n : ℕ) : Type :=
  {v : Fin n → ZMod 2 // v ⬝ᵥ v = 1}

/-- Definitional unfolding of `Matrix.OddDotVec`. -/
theorem oddDotVec_def (n : ℕ) :
    OddDotVec n = {v : Fin n → ZMod 2 // v ⬝ᵥ v = 1} := by rfl

/-- `Fintype` instance for `Matrix.OddDotVec n`. -/
instance instFintypeOddDotVec (n : ℕ) : Fintype (OddDotVec n) :=
  inferInstanceAs (Fintype {v : Fin n → ZMod 2 // v ⬝ᵥ v = 1})

/-- `DecidableEq` instance for `Matrix.OddDotVec n`. -/
instance instDecidableEqOddDotVec (n : ℕ) : DecidableEq (OddDotVec n) :=
  inferInstanceAs (DecidableEq {v : Fin n → ZMod 2 // v ⬝ᵥ v = 1})

/-- Left action of `Matrix.orthogonalGroup (Fin n) (ZMod 2)` on `Matrix.OddDotVec n`. -/
instance instMulActionOrthogonalGroupOddDotVec (n : ℕ) :
    MulAction (orthogonalGroup (Fin n) (ZMod 2)) (OddDotVec n) where
  smul A v := ⟨A.val *ᵥ v.val, by
    rw [(mem_orthogonalGroup_zmodTwo_iff_dotProduct.mp A.property) v.val v.val, v.property]⟩
  one_smul v := Subtype.ext (Matrix.one_mulVec v.val)
  mul_smul A B v := Subtype.ext (Matrix.mulVec_mulVec v.val A.val B.val).symm

/-- Underlying vector of `A • v` for `A : Matrix.orthogonalGroup (Fin n) (ZMod 2)` and
`v : Matrix.OddDotVec n`. -/
@[simp]
theorem val_smul_oddDotVec {n : ℕ} (A : orthogonalGroup (Fin n) (ZMod 2)) (v : OddDotVec n) :
    (A • v).val = A.val *ᵥ v.val := by rfl

/-- For every $m \ge 1$, `Fintype.card (Matrix.OddDotVec m) = 2 ^ (m - 1)`. -/
theorem card_oddDotVec {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (OddDotVec m) = 2 ^ (m - 1) := by
  let e₀ : Fin m → ZMod 2 := Pi.single ⟨0, hm⟩ 1
  have hflip (v : Fin m → ZMod 2) : (v + e₀) ⬝ᵥ (v + e₀) = v ⬝ᵥ v + 1 := by
    rw [dotProduct_self_zmodTwo, dotProduct_self_zmodTwo]
    simp [Pi.add_apply, Finset.sum_add_distrib, e₀]
  have hbij :
      Finset.card (Finset.univ.filter (fun v : Fin m → ZMod 2 ↦ v ⬝ᵥ v = 0)) =
        Finset.card (Finset.univ.filter (fun v : Fin m → ZMod 2 ↦ v ⬝ᵥ v = 1)) := by
    refine Finset.card_bij (fun v _ ↦ v + e₀)
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [hflip, hv, zero_add])
      (fun _ _ _ _ h ↦ add_right_cancel h) fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨w + e₀, ?_, by ext i; simp [add_assoc, CharTwo.add_self_eq_zero]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hflip, hw, CharTwo.add_self_eq_zero]
  have hnot :
      Finset.univ.filter (fun v : Fin m → ZMod 2 ↦ ¬ v ⬝ᵥ v = 0) =
        Finset.univ.filter (fun v : Fin m → ZMod 2 ↦ v ⬝ᵥ v = 1) := by
    ext v; simp [zmodTwo_ne_zero_iff]
  have hsum := Finset.card_filter_add_card_filter_not (fun v : Fin m → ZMod 2 ↦ v ⬝ᵥ v = 0)
    (s := (Finset.univ : Finset (Fin m → ZMod 2)))
  rw [hnot, hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum
  have hcard :
      Fintype.card (OddDotVec m) =
        Finset.card (Finset.univ.filter (fun v : Fin m → ZMod 2 ↦ v ⬝ᵥ v = 1)) :=
    Fintype.card_subtype _
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_two]
  omega

/-- For $k \ge 1$, `Fintype.card (Matrix.OddDotVec (2 * k)) = 2 ^ (2 * k - 1)`. -/
theorem card_oddDotVec_two_mul {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (OddDotVec (2 * k)) = 2 ^ (2 * k - 1) := card_oddDotVec (by omega)

/-- Dot-product reflection $T_w = I + w w^{\mathsf{T}}$ along an even-weight vector
$w \in \mathbb{F}_2^n$ ($w \cdot w = 0$). -/
def orthogonalReflectionZMod2 {n : ℕ} (w : Fin n → ZMod 2) (_hw : w ⬝ᵥ w = 0) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  1 + vecMulVec w w

/-- Definitional unfolding of `Matrix.orthogonalReflectionZMod2`. -/
theorem orthogonalReflectionZMod2_def {n : ℕ} (w : Fin n → ZMod 2) (hw : w ⬝ᵥ w = 0) :
    orthogonalReflectionZMod2 w hw = 1 + vecMulVec w w := by rfl

/-- Entrywise evaluation of `Matrix.orthogonalReflectionZMod2`. -/
@[simp, grind =]
theorem orthogonalReflectionZMod2_apply {n : ℕ} (w : Fin n → ZMod 2) (hw : w ⬝ᵥ w = 0)
    (i j : Fin n) :
    orthogonalReflectionZMod2 w hw i j =
      (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j + w i * w j := by rfl

/-- Vector action of `Matrix.orthogonalReflectionZMod2`: $T_w x = x + (x \cdot w) w$. -/
@[simp, grind =]
theorem orthogonalReflectionZMod2_mulVec {n : ℕ} (w : Fin n → ZMod 2) (hw : w ⬝ᵥ w = 0)
    (x : Fin n → ZMod 2) :
    orthogonalReflectionZMod2 w hw *ᵥ x = x + (x ⬝ᵥ w) • w := by
  ext i
  rw [orthogonalReflectionZMod2_def, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hterm : (∑ j : Fin n, vecMulVec w w i j * x j) = (x ⬝ᵥ w) * w i := by
    calc (∑ j : Fin n, vecMulVec w w i j * x j)
        = ∑ j : Fin n, w i * (x j * w j) :=
          Finset.sum_congr rfl fun j _ ↦ by simp only [vecMulVec_apply]; ring
      _ = w i * (x ⬝ᵥ w) := by rw [← Finset.mul_sum]; rfl
      _ = (x ⬝ᵥ w) * w i := mul_comm _ _
  rw [hterm]

/-- Every dot-product reflection along $w$ with $w \cdot w = 0$ belongs to
`Matrix.orthogonalGroup (Fin n) (ZMod 2)`. -/
theorem orthogonalReflectionZMod2_mem_orthogonalGroup {n : ℕ} (w : Fin n → ZMod 2)
    (hw : w ⬝ᵥ w = 0) :
    orthogonalReflectionZMod2 w hw ∈ orthogonalGroup (Fin n) (ZMod 2) := by
  rw [mem_orthogonalGroup_zmodTwo_iff_dotProduct]
  intro x y
  rw [orthogonalReflectionZMod2_mulVec, orthogonalReflectionZMod2_mulVec,
    add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw,
    smul_zero, mul_zero, add_zero, dotProduct_comm w y]
  generalize x ⬝ᵥ y = d, x ⬝ᵥ w = a, y ⬝ᵥ w = b
  rw [show d + b * a + a * b = d + (a * b + a * b) by ring, CharTwo.add_self_eq_zero, add_zero]

private lemma add_dot_self_eq_zero {n : ℕ} {u v : Fin n → ZMod 2}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : (u + v) ⬝ᵥ (u + v) = 0 := by
  rw [dotProduct_self_zmodTwo]
  simp_rw [Pi.add_apply]
  rw [Finset.sum_add_distrib, ← dotProduct_self_zmodTwo,
    ← dotProduct_self_zmodTwo, hu, hv, CharTwo.add_self_eq_zero]

private lemma reflection_add_mulVec_of_dot_zero {n : ℕ} {u v : Fin n → ZMod 2}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    orthogonalReflectionZMod2 (u + v) (add_dot_self_eq_zero hu hv) *ᵥ u = v := by
  rw [orthogonalReflectionZMod2_mulVec, dotProduct_add, hu, huv, add_zero, one_smul]
  ext i; simp only [Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private lemma exists_zero_zero_coord_of_even {k : ℕ} {u v : Fin (2 * k) → ZMod 2}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 1) :
    ∃ a : Fin (2 * k), u a = 0 ∧ v a = 0 := by
  have hsum : ∑ i : Fin (2 * k), (1 + u i) * (1 + v i) = 1 := by
    calc (∑ i : Fin (2 * k), (1 + u i) * (1 + v i))
        = ∑ i : Fin (2 * k), (1 + u i + v i + u i * v i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((2 * k : ℕ) : ZMod 2) + (∑ i : Fin (2 * k), u i) +
            (∑ i : Fin (2 * k), v i) + u ⬝ᵥ v := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, dotProduct]
      _ = 0 + u ⬝ᵥ u + v ⬝ᵥ v + u ⬝ᵥ v := by
          rw [(even_two_mul k).natCast_zmod_two, ← dotProduct_self_zmodTwo u,
            ← dotProduct_self_zmodTwo v]
      _ = 1 := by rw [hu, hv, huv]; decide
  have hne : ∃ a : Fin (2 * k), (1 + u a) * (1 + v a) ≠ 0 := by
    by_contra! h0
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ ↦ h0 i).symm.trans hsum)
  rcases hne with ⟨a, ha⟩
  refine ⟨a, ?_, ?_⟩
  · by_contra hne_u
    rw [zmodTwo_ne_zero_iff.mp hne_u, CharTwo.add_self_eq_zero, zero_mul] at ha; exact ha rfl
  · by_contra hne_v
    rw [zmodTwo_ne_zero_iff.mp hne_v, CharTwo.add_self_eq_zero, mul_zero] at ha; exact ha rfl

/-- In even dimension $2k$, `Matrix.orthogonalGroup (Fin (2 * k)) (ZMod 2)` acts
pretransitively on `Matrix.OddDotVec (2 * k)`. -/
theorem isPretransitive_oddDotVec (k : ℕ) :
    MulAction.IsPretransitive (orthogonalGroup (Fin (2 * k)) (ZMod 2)) (OddDotVec (2 * k)) where
  exists_smul_eq u v := by
    by_cases hdot : u.val ⬝ᵥ v.val = 0
    · refine ⟨⟨orthogonalReflectionZMod2 (u.val +
        v.val) (add_dot_self_eq_zero u.property v.property),
        orthogonalReflectionZMod2_mem_orthogonalGroup _ _⟩,
        Subtype.ext (reflection_add_mulVec_of_dot_zero u.property v.property hdot)⟩
    · rcases exists_zero_zero_coord_of_even u.property v.property (zmodTwo_ne_zero_iff.mp hdot) with
        ⟨a, hua, hva⟩
      let z : Fin (2 * k) → ZMod 2 := Pi.single a 1
      have hz : z ⬝ᵥ z = 1 := by simp [z]
      have huz : u.val ⬝ᵥ z = 0 := by simp [z, hua]
      have hzv : z ⬝ᵥ v.val = 0 := by simp [z, hva]
      let g1 : orthogonalGroup (Fin (2 * k)) (ZMod 2) :=
        ⟨orthogonalReflectionZMod2 (u.val + z) (add_dot_self_eq_zero u.property hz),
          orthogonalReflectionZMod2_mem_orthogonalGroup _ _⟩
      let g2 : orthogonalGroup (Fin (2 * k)) (ZMod 2) :=
        ⟨orthogonalReflectionZMod2 (z + v.val) (add_dot_self_eq_zero hz v.property),
          orthogonalReflectionZMod2_mem_orthogonalGroup _ _⟩
      refine ⟨g2 * g1, Subtype.ext ?_⟩
      change (g2.val * g1.val) *ᵥ u.val = v.val
      rw [← Matrix.mulVec_mulVec, reflection_add_mulVec_of_dot_zero u.property hz huz,
        reflection_add_mulVec_of_dot_zero hz v.property hzv]

/-- Canonical first coordinate vector $e_0 \in \mathrm{OddDotVec}(n + 1)$. -/
@[expose] def baseOddDotVec (n : ℕ) : OddDotVec (n + 1) :=
  ⟨Pi.single 0 1, by simp⟩

/-- Definitional unfolding of `Matrix.baseOddDotVec`. -/
theorem baseOddDotVec_def (n : ℕ) :
    baseOddDotVec n = ⟨Pi.single 0 1, by simp⟩ := by rfl

/-- Underlying vector of `Matrix.baseOddDotVec n`. -/
@[simp]
theorem val_baseOddDotVec (n : ℕ) :
    (baseOddDotVec n).val = Pi.single 0 1 := by rfl

private lemma stabilizer_col_zero {n : ℕ}
    (A : MulAction.stabilizer (orthogonalGroup (Fin (n + 1)) (ZMod 2)) (baseOddDotVec n))
    (i : Fin (n + 1)) :
    A.val.val i 0 = (Pi.single 0 1 : Fin (n + 1) → ZMod 2) i := by
  have h : A.val • baseOddDotVec n = baseOddDotVec n := MulAction.mem_stabilizer_iff.mp A.property
  have hv : A.val.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := congr_arg Subtype.val h
  simpa [Matrix.mulVec_single_one] using congr_fun hv i

private lemma stabilizer_row_zero {n : ℕ}
    (A : MulAction.stabilizer (orthogonalGroup (Fin (n + 1)) (ZMod 2)) (baseOddDotVec n))
    (j : Fin (n + 1)) :
    A.val.val 0 j = (Pi.single 0 1 : Fin (n + 1) → ZMod 2) j := by
  have h : A.val • baseOddDotVec n = baseOddDotVec n := MulAction.mem_stabilizer_iff.mp A.property
  have hv : A.val.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := congr_arg Subtype.val h
  have ht : A.val.valᵀ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    calc A.val.valᵀ *ᵥ Pi.single 0 1
        = A.val.valᵀ *ᵥ (A.val.val *ᵥ Pi.single 0 1) := by rw [hv]
      _ = (A.val.valᵀ * A.val.val) *ᵥ Pi.single 0 1 := Matrix.mulVec_mulVec _ _ _
      _ = Pi.single 0 1 := by
          rw [mem_orthogonalGroup_zmodTwo_iff_transpose_mul.mp A.val.property, Matrix.one_mulVec]
  simpa [Matrix.mulVec_single_one] using congr_fun ht j

private lemma stabilizer_submatrix_mem {n : ℕ}
    (A : MulAction.stabilizer (orthogonalGroup (Fin (n + 1)) (ZMod 2)) (baseOddDotVec n)) :
    A.val.val.submatrix Fin.succ Fin.succ ∈ orthogonalGroup (Fin n) (ZMod 2) := by
  rw [mem_orthogonalGroup_zmodTwo_iff]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hAA := congr_fun (congr_fun
      (mem_orthogonalGroup_zmodTwo_iff.mp A.val.property) i.succ) k.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at hAA
  have hi0 : A.val.val i.succ 0 = 0 := by
    rw [stabilizer_col_zero A i.succ, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
  have hk0 : A.val.val k.succ 0 = 0 := by
    rw [stabilizer_col_zero A k.succ, Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, hi0, hk0, mul_zero, zero_add] at hAA ⊢
  simpa [Fin.succ_inj] using hAA

private def liftOrthogonalBlock {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i

private lemma liftOrthogonalBlock_transpose {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (liftOrthogonalBlock B)ᵀ = liftOrthogonalBlock Bᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> rfl

private lemma liftOrthogonalBlock_mul {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    liftOrthogonalBlock B₁ * liftOrthogonalBlock B₂ = liftOrthogonalBlock (B₁ * B₂) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, liftOrthogonalBlock]

private lemma liftOrthogonalBlock_one {n : ℕ} :
    liftOrthogonalBlock (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rfl
  · simp [liftOrthogonalBlock, (Fin.succ_ne_zero j').symm]
  · simp [liftOrthogonalBlock, Fin.succ_ne_zero i']
  · simp [liftOrthogonalBlock, Matrix.one_apply, Fin.succ_inj]

private lemma liftOrthogonalBlock_mem_orthogonalGroup {n : ℕ}
    {B : Matrix (Fin n) (Fin n) (ZMod 2)} (hB : B ∈ orthogonalGroup (Fin n) (ZMod 2)) :
    liftOrthogonalBlock B ∈ orthogonalGroup (Fin (n + 1)) (ZMod 2) := by
  rw [mem_orthogonalGroup_zmodTwo_iff, liftOrthogonalBlock_transpose,
    liftOrthogonalBlock_mul, mem_orthogonalGroup_zmodTwo_iff.mp hB, liftOrthogonalBlock_one]

private lemma liftOrthogonalBlock_mem_stabilizer {n : ℕ} (B : orthogonalGroup (Fin n) (ZMod 2)) :
    (⟨liftOrthogonalBlock B.val, liftOrthogonalBlock_mem_orthogonalGroup B.property⟩ :
        orthogonalGroup (Fin (n + 1)) (ZMod 2)) ∈
      MulAction.stabilizer (orthogonalGroup (Fin (n + 1)) (ZMod 2)) (baseOddDotVec n) := by
  rw [MulAction.mem_stabilizer_iff]
  refine Subtype.ext ?_
  change liftOrthogonalBlock B.val *ᵥ Pi.single 0 1 = Pi.single 0 1
  ext i
  rw [Matrix.mulVec_single_one]
  refine Fin.cases rfl (fun i' ↦ ?_) i
  simp [liftOrthogonalBlock, Fin.succ_ne_zero i']

/-- Canonical group isomorphism between the stabilizer of `Matrix.baseOddDotVec n` in
`Matrix.orthogonalGroup (Fin (n + 1)) (ZMod 2)` and `Matrix.orthogonalGroup (Fin n) (ZMod 2)`. -/
def stabilizerBaseOddDotVecEquiv (n : ℕ) :
    MulAction.stabilizer (orthogonalGroup (Fin (n + 1)) (ZMod 2)) (baseOddDotVec n) ≃*
      orthogonalGroup (Fin n) (ZMod 2) where
  toFun A := ⟨A.val.val.submatrix Fin.succ Fin.succ, stabilizer_submatrix_mem A⟩
  invFun B :=
    ⟨⟨liftOrthogonalBlock B.val, liftOrthogonalBlock_mem_orthogonalGroup B.property⟩,
      liftOrthogonalBlock_mem_stabilizer B⟩
  left_inv A := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    dsimp only
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · change (1 : ZMod 2) = A.val.val 0 0; rw [stabilizer_col_zero A 0]; simp
    · change (0 : ZMod 2) = A.val.val 0 j'.succ
      rw [stabilizer_row_zero A j'.succ, Pi.single_eq_of_ne (Fin.succ_ne_zero j')]
    · change (0 : ZMod 2) = A.val.val i'.succ 0
      rw [stabilizer_col_zero A i'.succ, Pi.single_eq_of_ne (Fin.succ_ne_zero i')]
    · rfl
  right_inv B := Subtype.ext (by ext i j; rfl)
  map_mul' A₁ A₂ := by
    refine Subtype.ext ?_
    ext i j
    simp only [Subgroup.coe_mul, UnitaryGroup.mul_val, Matrix.submatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_succ]
    have h0 : A₁.val.val i.succ 0 = 0 := by
      rw [stabilizer_col_zero A₁ i.succ, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    rw [h0, zero_mul, zero_add]

/-- Underlying matrix equality for `Matrix.stabilizerBaseOddDotVecEquiv`. -/
theorem stabilizerBaseOddDotVecEquiv_def (n : ℕ)
    (A : MulAction.stabilizer (orthogonalGroup (Fin (n + 1)) (ZMod 2)) (baseOddDotVec n)) :
    (stabilizerBaseOddDotVecEquiv n A : Matrix (Fin n) (Fin n) (ZMod 2)) =
      A.val.val.submatrix Fin.succ Fin.succ := by rfl

/-- Entrywise evaluation of `Matrix.stabilizerBaseOddDotVecEquiv`. -/
@[simp, grind =]
theorem stabilizerBaseOddDotVecEquiv_apply (n : ℕ)
    (A : MulAction.stabilizer (orthogonalGroup (Fin (n + 1)) (ZMod 2)) (baseOddDotVec n))
    (i j : Fin n) :
    (stabilizerBaseOddDotVecEquiv n A : Matrix (Fin n) (Fin n) (ZMod 2)) i j =
      A.val.val i.succ j.succ := by rfl

/-- Underlying matrix equality for `(Matrix.stabilizerBaseOddDotVecEquiv n).symm`. -/
@[simp, grind =]
theorem stabilizerBaseOddDotVecEquiv_symm_apply (n : ℕ) (B : orthogonalGroup (Fin n) (ZMod 2)) :
    (((stabilizerBaseOddDotVecEquiv n).symm B :
        MulAction.stabilizer (orthogonalGroup (Fin (n + 1)) (ZMod 2)) (baseOddDotVec n)).val :
        Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) =
      Matrix.of (fun i j ↦
        Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B.val i' j') j) i) :=
  by rfl

/-- Even-dimension orbit-stabilizer recurrence:
$|O_{2(k+1)}(\mathbb{F}_2)| = 2^{2k+1}\, |O_{2k+1}(\mathbb{F}_2)|$. -/
theorem natCard_orthogonalGroup_zmodTwo_two_mul_succ (k : ℕ) :
    Nat.card (orthogonalGroup (Fin (2 * (k + 1))) (ZMod 2)) =
      2 ^ (2 * k + 1) * Nat.card (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) := by
  classical
  have _ : Fintype (orthogonalGroup (Fin (2 * (k + 1))) (ZMod 2)) := Fintype.ofFinite _
  have _ : Fintype (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) := Fintype.ofFinite _
  have _ := isPretransitive_oddDotVec (k + 1)
  let x₀ := baseOddDotVec (2 * k + 1)
  have _ : Fintype (MulAction.orbit (orthogonalGroup (Fin (2 * (k + 1))) (ZMod 2)) x₀) :=
    Fintype.ofFinite _
  have _ : Fintype (MulAction.stabilizer (orthogonalGroup (Fin (2 * (k + 1))) (ZMod 2)) x₀) :=
    Fintype.ofFinite _
  have horbit :
      Fintype.card (MulAction.orbit (orthogonalGroup (Fin (2 * (k + 1))) (ZMod 2)) x₀) =
        Fintype.card (OddDotVec (2 * (k + 1))) :=
    Fintype.card_congr
      ((Set.equivOfEq (MulAction.orbit_eq_univ _ x₀)).trans (Equiv.Set.univ _))
  have hstab :
      Fintype.card (MulAction.stabilizer (orthogonalGroup (Fin (2 * (k + 1))) (ZMod 2)) x₀) =
        Fintype.card (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) :=
    Fintype.card_congr (stabilizerBaseOddDotVecEquiv (2 * k + 1)).toEquiv
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (orthogonalGroup (Fin (2 * (k + 1))) (ZMod 2)) x₀
  rw [horbit, hstab, card_oddDotVec_two_mul (by omega : 1 ≤ k + 1),
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hos
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hos.symm

end EvenOrthogonalTransitivityAndStabilizer

/-! ### 4. Closed Order Formula, Exact Cardinality, Small Evaluations, and Sharpness -/

section ClosedOrderAndWitnesses

/-- Janusz closed product formula for the order of `Matrix.orthogonalGroup (Fin m) (ZMod 2)`:
for $m = 2k$, $2^{k^2} \prod_{i=0}^{k-2} (2^{2(i+1)} - 1)$ (giving $1$ at $m = 0$);
for $m = 2k + 1$, $2^{k^2} \prod_{i=0}^{k-1} (2^{2(i+1)} - 1)$. -/
def orthogonalF2Order (m : ℕ) : ℕ :=
  if m % 2 = 0 then
    2 ^ ((m / 2) ^ 2) * ∏ i ∈ Finset.range (m / 2 - 1), (2 ^ (2 * (i + 1)) - 1)
  else
    2 ^ ((m / 2) ^ 2) * ∏ i ∈ Finset.range (m / 2), (2 ^ (2 * (i + 1)) - 1)

/-- Definitional unfolding of `Matrix.orthogonalF2Order`. -/
theorem orthogonalF2Order_def (m : ℕ) :
    orthogonalF2Order m =
      if m % 2 = 0 then
        2 ^ ((m / 2) ^ 2) * ∏ i ∈ Finset.range (m / 2 - 1), (2 ^ (2 * (i + 1)) - 1)
      else
        2 ^ ((m / 2) ^ 2) * ∏ i ∈ Finset.range (m / 2), (2 ^ (2 * (i + 1)) - 1) := by rfl

/-- At $m = 0$, `Matrix.orthogonalF2Order` equals $1$. -/
@[simp, grind =]
theorem orthogonalF2Order_zero : orthogonalF2Order 0 = 1 := by simp [orthogonalF2Order_def]

/-- Even-dimension formula for `Matrix.orthogonalF2Order`. -/
theorem orthogonalF2Order_two_mul (k : ℕ) :
    orthogonalF2Order (2 * k) =
      2 ^ (k ^ 2) * ∏ i ∈ Finset.range (k - 1), (2 ^ (2 * (i + 1)) - 1) := by
  rw [orthogonalF2Order_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
    show (2 * k) / 2 = k by omega]

/-- Odd-dimension formula for `Matrix.orthogonalF2Order`. -/
theorem orthogonalF2Order_two_mul_add_one (k : ℕ) :
    orthogonalF2Order (2 * k + 1) =
      2 ^ (k ^ 2) * ∏ i ∈ Finset.range k, (2 ^ (2 * (i + 1)) - 1) := by
  rw [orthogonalF2Order_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    show (2 * k + 1) / 2 = k by omega]

/-- `Matrix.orthogonalF2Order m` is strictly positive for every $m \in \mathbb{N}$. -/
theorem orthogonalF2Order_pos (m : ℕ) : 0 < orthogonalF2Order m := by
  rw [orthogonalF2Order_def]
  have hprod_pos (r : ℕ) : 0 < ∏ i ∈ Finset.range r, (2 ^ (2 * (i + 1)) - 1) := by
    refine Finset.prod_pos fun i _ ↦ ?_
    have hpow : 4 ≤ 2 ^ (2 * (i + 1)) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 * (i + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  split_ifs
  · exact Nat.mul_pos (by positivity) (hprod_pos _)
  · exact Nat.mul_pos (by positivity) (hprod_pos _)

private lemma sum_two_mul_add_one_range (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 * j + 1) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma orthogonalF2Order_two_mul_add_one_eq_symplectic (k : ℕ) :
    orthogonalF2Order (2 * k + 1) = BooleanFunction.offDiagSymplecticGroupOrder (2 * k) := by
  rw [orthogonalF2Order_two_mul_add_one, BooleanFunction.offDiagSymplecticGroupOrder_def,
    show (2 * k) / 2 = k by omega, Finset.prod_mul_distrib, mul_comm (2 ^ (k ^ 2))]
  congr 1
  calc 2 ^ (k ^ 2)
      = 2 ^ (∑ j ∈ Finset.range k, (2 * j + 1)) := by rw [sum_two_mul_add_one_range]
    _ = ∏ j ∈ Finset.range k, 2 ^ (2 * j + 1) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ = ∏ j ∈ Finset.range k, 2 ^ (2 * (j + 1) - 1) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [show 2 * j + 1 = 2 * (j + 1) - 1 by omega]

/-- Janusz's theorem (Theorem 4): `Nat.card (Matrix.orthogonalGroup (Fin m) (ZMod 2))` equals
`Matrix.orthogonalF2Order m` for all $m \in \mathbb{N}$. -/
theorem natCard_orthogonalGroup_zmodTwo_eq_order (m : ℕ) :
    Nat.card (orthogonalGroup (Fin m) (ZMod 2)) = orthogonalF2Order m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega]
    cases k with
    | zero => rw [mul_zero, orthogonalF2Order_zero]; exact Nat.card_unique
    | succ k =>
      rw [natCard_orthogonalGroup_zmodTwo_two_mul_succ,
        natCard_orthogonalGroup_zmodTwo_two_mul_add_one,
        ← orthogonalF2Order_two_mul_add_one_eq_symplectic,
        orthogonalF2Order_two_mul_add_one, orthogonalF2Order_two_mul,
        show k + 1 - 1 = k by omega, ← mul_assoc, ← pow_add,
        show 2 * k + 1 + k ^ 2 = (k + 1) ^ 2 by ring]
  · rw [natCard_orthogonalGroup_zmodTwo_two_mul_add_one,
      orthogonalF2Order_two_mul_add_one_eq_symplectic]

/-- Closed product formula for `Nat.card (Matrix.orthogonalGroup (Fin m) (ZMod 2))`. -/
theorem natCard_orthogonalGroup_zmodTwo (m : ℕ) :
    Nat.card (orthogonalGroup (Fin m) (ZMod 2)) =
      if m % 2 = 0 then
        2 ^ ((m / 2) ^ 2) * ∏ i ∈ Finset.range (m / 2 - 1), (2 ^ (2 * (i + 1)) - 1)
      else
        2 ^ ((m / 2) ^ 2) * ∏ i ∈ Finset.range (m / 2), (2 ^ (2 * (i + 1)) - 1) :=
  (natCard_orthogonalGroup_zmodTwo_eq_order m).trans (orthogonalF2Order_def m)

/-- Closed product formula for `Nat.card (Matrix.orthogonalGroup (Fin (2 * k)) (ZMod 2))`. -/
theorem natCard_orthogonalGroup_zmodTwo_two_mul (k : ℕ) :
    Nat.card (orthogonalGroup (Fin (2 * k)) (ZMod 2)) =
      2 ^ (k ^ 2) * ∏ i ∈ Finset.range (k - 1), (2 ^ (2 * (i + 1)) - 1) :=
  (natCard_orthogonalGroup_zmodTwo_eq_order (2 * k)).trans (orthogonalF2Order_two_mul k)

/-- Closed product formula for `Fintype.card (Matrix.orthogonalGroup (Fin m) (ZMod 2))`. -/
theorem card_orthogonalGroup_zmodTwo (m : ℕ)
    [Fintype (orthogonalGroup (Fin m) (ZMod 2))] :
    Fintype.card (orthogonalGroup (Fin m) (ZMod 2)) =
      if m % 2 = 0 then
        2 ^ ((m / 2) ^ 2) * ∏ i ∈ Finset.range (m / 2 - 1), (2 ^ (2 * (i + 1)) - 1)
      else
        2 ^ ((m / 2) ^ 2) * ∏ i ∈ Finset.range (m / 2), (2 ^ (2 * (i + 1)) - 1) := by
  rw [Fintype.card_eq_nat_card]; exact natCard_orthogonalGroup_zmodTwo m

/-- Closed product formula for `Fintype.card (Matrix.orthogonalGroup (Fin (2 * k)) (ZMod 2))`. -/
theorem card_orthogonalGroup_zmodTwo_two_mul (k : ℕ)
    [Fintype (orthogonalGroup (Fin (2 * k)) (ZMod 2))] :
    Fintype.card (orthogonalGroup (Fin (2 * k)) (ZMod 2)) =
      2 ^ (k ^ 2) * ∏ i ∈ Finset.range (k - 1), (2 ^ (2 * (i + 1)) - 1) := by
  rw [Fintype.card_eq_nat_card]; exact natCard_orthogonalGroup_zmodTwo_two_mul k

/-- Closed product formula for
`Fintype.card (Matrix.orthogonalGroup (Fin (2 * k + 1)) (ZMod 2))`. -/
theorem card_orthogonalGroup_zmodTwo_two_mul_add_one (k : ℕ)
    [Fintype (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2))] :
    Fintype.card (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) =
      2 ^ (k ^ 2) * ∏ i ∈ Finset.range k, (2 ^ (2 * (i + 1)) - 1) := by
  rw [Fintype.card_eq_nat_card, natCard_orthogonalGroup_zmodTwo_eq_order,
    orthogonalF2Order_two_mul_add_one]

/-- Strict positivity of `Nat.card (Matrix.orthogonalGroup (Fin m) (ZMod 2))`. -/
theorem zero_lt_natCard_orthogonalGroup_zmodTwo (m : ℕ) :
    0 < Nat.card (orthogonalGroup (Fin m) (ZMod 2)) := by
  rw [natCard_orthogonalGroup_zmodTwo_eq_order]; exact orthogonalF2Order_pos m

/-- Concrete evaluation at $m = 0$: $|O_0(\mathbb{F}_2)| = 1$. -/
theorem card_orthogonalGroup_zmodTwo_zero :
    Fintype.card (orthogonalGroup (Fin 0) (ZMod 2)) = 1 := by
  rw [card_orthogonalGroup_zmodTwo 0]; norm_num

/-- Concrete evaluation at $m = 1$: $|O_1(\mathbb{F}_2)| = 1$. -/
theorem card_orthogonalGroup_zmodTwo_one :
    Fintype.card (orthogonalGroup (Fin 1) (ZMod 2)) = 1 := by
  rw [card_orthogonalGroup_zmodTwo 1]; norm_num

/-- Concrete evaluation at $m = 2$: $|O_2(\mathbb{F}_2)| = 2$. -/
theorem card_orthogonalGroup_zmodTwo_two :
    Fintype.card (orthogonalGroup (Fin 2) (ZMod 2)) = 2 := by
  rw [card_orthogonalGroup_zmodTwo_two_mul 1]; norm_num

/-- Concrete evaluation at $m = 3$: $|O_3(\mathbb{F}_2)| = 6$. -/
theorem card_orthogonalGroup_zmodTwo_three :
    Fintype.card (orthogonalGroup (Fin 3) (ZMod 2)) = 6 := by
  rw [card_orthogonalGroup_zmodTwo_two_mul_add_one 1]; norm_num [Finset.prod_range_succ]

/-- Concrete evaluation at $m = 4$: $|O_4(\mathbb{F}_2)| = 48$. -/
theorem card_orthogonalGroup_zmodTwo_four :
    Fintype.card (orthogonalGroup (Fin 4) (ZMod 2)) = 48 := by
  rw [card_orthogonalGroup_zmodTwo_two_mul 2]; norm_num [Finset.prod_range_succ]

/-- Concrete evaluation at $m = 5$: $|O_5(\mathbb{F}_2)| = 720$. -/
theorem card_orthogonalGroup_zmodTwo_five :
    Fintype.card (orthogonalGroup (Fin 5) (ZMod 2)) = 720 := by
  rw [card_orthogonalGroup_zmodTwo_two_mul_add_one 2]; norm_num [Finset.prod_range_succ]

/-- Concrete evaluation at $m = 6$: $|O_6(\mathbb{F}_2)| = 23040$. -/
theorem card_orthogonalGroup_zmodTwo_six :
    Fintype.card (orthogonalGroup (Fin 6) (ZMod 2)) = 23040 := by
  rw [card_orthogonalGroup_zmodTwo_two_mul 3]; norm_num [Finset.prod_range_succ]

/-- Concrete evaluation at $m = 7$: $|O_7(\mathbb{F}_2)| = 1451520$. -/
theorem card_orthogonalGroup_zmodTwo_seven :
    Fintype.card (orthogonalGroup (Fin 7) (ZMod 2)) = 1451520 := by
  rw [card_orthogonalGroup_zmodTwo_two_mul_add_one 3]; norm_num [Finset.prod_range_succ]

/-- Concrete evaluation at $m = 8$: $|O_8(\mathbb{F}_2)| = 185794560$. -/
theorem card_orthogonalGroup_zmodTwo_eight :
    Fintype.card (orthogonalGroup (Fin 8) (ZMod 2)) = 185794560 := by
  rw [card_orthogonalGroup_zmodTwo_two_mul 4]; norm_num [Finset.prod_range_succ]

/-- Odd-dimension sharpness: for $k \ge 1$, `Matrix.orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)`
does not act pretransitively on `Matrix.OddDotVec (2 * k + 1)` because $\mathbf{1}$ is fixed. -/
theorem not_isPretransitive_orthogonalGroup_odd {k : ℕ} (hk : 1 ≤ k) :
    ¬ MulAction.IsPretransitive (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2))
        (OddDotVec (2 * k + 1)) := by
  intro htrans
  let u : OddDotVec (2 * k + 1) := ⟨fun _ ↦ 1, ones_dotProduct_ones_odd k⟩
  let v : OddDotVec (2 * k + 1) := baseOddDotVec (2 * k)
  rcases htrans.exists_smul_eq u v with ⟨A, hA⟩
  have hfix : (A • u).val = fun _ ↦ 1 := orthogonalGroup_zmodTwo_mulVec_ones A
  have hv1 := congr_fun ((congr_arg Subtype.val hA).symm.trans hfix) ⟨1, by omega⟩
  change (baseOddDotVec (2 * k)).val ⟨1, by omega⟩ = 1 at hv1
  rw [val_baseOddDotVec, Pi.single_eq_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0))] at hv1
  exact zero_ne_one hv1

/-- Odd-dimension ratio identity: for every $k \ge 1$,
$|O_{2k+1}(\mathbb{F}_2)| = (2^{2k} - 1)\, |O_{2k}(\mathbb{F}_2)|$. -/
theorem card_orthogonalGroup_zmodTwo_two_mul_add_one_eq_sub_one_mul {k : ℕ} (hk : 1 ≤ k)
    [Fintype (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2))]
    [Fintype (orthogonalGroup (Fin (2 * k)) (ZMod 2))] :
    Fintype.card (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) =
      (2 ^ (2 * k) - 1) * Fintype.card (orthogonalGroup (Fin (2 * k)) (ZMod 2)) := by
  rw [card_orthogonalGroup_zmodTwo_two_mul_add_one, card_orthogonalGroup_zmodTwo_two_mul]
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk1, Finset.prod_range_succ]
  have h2k : 2 * (k - 1 + 1) = 2 * k := by omega
  rw [h2k, ← hk1]
  ring

/-- Odd-dimension sharpness: for every $k \ge 1$, the even-dimension orbit-stabilizer factor
$2^{2k}$ overcounts $|O_{2k+1}(\mathbb{F}_2)|$. -/
theorem card_orthogonalGroup_zmodTwo_two_mul_add_one_ne_step {k : ℕ} (hk : 1 ≤ k)
    [Fintype (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2))]
    [Fintype (orthogonalGroup (Fin (2 * k)) (ZMod 2))] :
    Fintype.card (orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) ≠
      2 ^ (2 * k) * Fintype.card (orthogonalGroup (Fin (2 * k)) (ZMod 2)) := by
  rw [card_orthogonalGroup_zmodTwo_two_mul_add_one_eq_sub_one_mul hk]
  have hpos : 0 < Fintype.card (orthogonalGroup (Fin (2 * k)) (ZMod 2)) := by
    rw [Fintype.card_eq_nat_card]; exact zero_lt_natCard_orthogonalGroup_zmodTwo (2 * k)
  have hpow : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
  intro heq
  have hlt : 2 ^ (2 * k) - 1 < 2 ^ (2 * k) := by omega
  have hlt_mul := Nat.mul_lt_mul_of_pos_right hlt hpos
  omega

/-- Negative sharpness check at $m = 3$: $|O_3(\mathbb{F}_2)| = 6 \neq 8$. -/
theorem card_orthogonalGroup_zmodTwo_three_ne_eight :
    Fintype.card (orthogonalGroup (Fin 3) (ZMod 2)) ≠ 8 := by
  rw [card_orthogonalGroup_zmodTwo_three]; decide

/-- Negative sharpness check at $m = 5$: $|O_5(\mathbb{F}_2)| = 720 \neq 768$. -/
theorem card_orthogonalGroup_zmodTwo_five_ne_768 :
    Fintype.card (orthogonalGroup (Fin 5) (ZMod 2)) ≠ 768 := by
  rw [card_orthogonalGroup_zmodTwo_five]; decide

/-- Negative sharpness check at $m = 7$: $|O_7(\mathbb{F}_2)| = 1451520 \neq 1474560$. -/
theorem card_orthogonalGroup_zmodTwo_seven_ne_1474560 :
    Fintype.card (orthogonalGroup (Fin 7) (ZMod 2)) ≠ 1474560 := by
  rw [card_orthogonalGroup_zmodTwo_seven]; decide

end ClosedOrderAndWitnesses

end Matrix
