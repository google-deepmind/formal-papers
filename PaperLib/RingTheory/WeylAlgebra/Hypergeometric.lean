module

public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Positivity

/-!
# Euler Operators, Partial Fourier–Laplace Symmetries, and $A$-Hypergeometric Modules

This module develops Euler operators, falling-factorial normal-ordering identities, sign and
partial Fourier–Laplace automorphisms of `WeylAlgebra`, and Gel'fand–Kapranov–Zelevinsky (GKZ)
$A$-hypergeometric left `WeylAlgebra`-modules.

## Main declarations

- `IsWeylPair.commute_euler`, `IsWeylPair.euler_mul_x_pow`, `IsWeylPair.d_pow_mul_euler`,
  `IsWeylPair.euler_mul_d_pow`, `IsWeylPair.x_pow_mul_d_pow_eq_prod_euler`: Euler commutation,
  power-shift, and falling-factorial identities for general Weyl pairs.
- `WeylAlgebra.eulerOp`, `WeylAlgebra.commute_eulerOp`, `WeylAlgebra.eulerOp_mul_X_pow`,
  `WeylAlgebra.eulerOp_mul_D_pow`, `WeylAlgebra.X_pow_mul_D_pow_eq_prod_eulerOp`: Euler operators
  in `WeylAlgebra`.
- `WeylAlgebra.signInvolutionAlgEquiv`, `WeylAlgebra.partialFourierAlgEquiv`: sign involution and
  partial Fourier–Laplace $R$-algebra automorphisms of `WeylAlgebra`.
- `WeylAlgebra.relationLattice`, `WeylAlgebra.gkzBoxOp`, `WeylAlgebra.gkzBoxWeight`,
  `WeylAlgebra.gkzEulerOp`, `WeylAlgebra.gkzIdeal`, `WeylAlgebra.GKZModule`,
  `WeylAlgebra.GKZModule.lift`, `WeylAlgebra.GKZModule.liftEquiv`: GKZ $A$-hypergeometric ideals,
  quotient modules, universal property, and homogeneity shift commutation.
- `WeylAlgebra.extMatrix`, `WeylAlgebra.extRelationEquiv`: homogenized extended matrix and its
  canonical relation-lattice isomorphism.
- `WeylAlgebra.instModuleMvPolynomialOfEnd`, `WeylAlgebra.nontrivial_gkzModule_unit_zero`,
  `WeylAlgebra.eq_zero_of_gkzModule_unit_one_hom`: canonical polynomial Weyl module and sharp
  nontriviality/vanishing witnesses.
-/

public section

/-! ### Euler operators and falling-factorial identities for Weyl pairs -/

section EulerPairSemiring

variable {A σ : Type*} [Semiring A]

namespace IsWeylPair

/-- In any semiring `A`, an Euler element $x_i d_i$ commutes with $x_j$ for $i \neq j$. -/
theorem commute_euler_x_of_ne {x d : σ → A} (h : IsWeylPair x d) {i j : σ} (hij : i ≠ j) :
    Commute (x i * d i) (x j) := by
  change (x i * d i) * x j = x j * (x i * d i)
  rw [mul_assoc, h.d_mul_x_of_ne hij, ← mul_assoc, h.x_mul_x i j, mul_assoc]

/-- In any semiring `A`, an Euler element $x_i d_i$ commutes with $d_j$ for $i \neq j$. -/
theorem commute_euler_d_of_ne {x d : σ → A} (h : IsWeylPair x d) {i j : σ} (hij : i ≠ j) :
    Commute (x i * d i) (d j) := by
  change (x i * d i) * d j = d j * (x i * d i)
  rw [mul_assoc, h.d_mul_d i j, ← mul_assoc, ← h.d_mul_x_of_ne hij.symm, mul_assoc]

/-- In any semiring `A`, the Euler elements $x_i d_i$ of a Weyl pair pairwise commute. -/
theorem commute_euler {x d : σ → A} (h : IsWeylPair x d) (i j : σ) :
    Commute (x i * d i) (x j * d j) := by
  rcases eq_or_ne i j with rfl | hij
  · exact Commute.refl _
  · exact (h.commute_euler_x_of_ne hij).mul_right (h.commute_euler_d_of_ne hij)

/-- In any semiring `A`, $(x_i d_i) x_i^m = x_i^m (x_i d_i + m)$ for all $m \in \mathbb{N}$. -/
theorem euler_mul_x_pow {x d : σ → A} (h : IsWeylPair x d) (i : σ) (m : ℕ) :
    (x i * d i) * x i ^ m = x i ^ m * (x i * d i + (m : A)) := by
  rcases m with _ | n
  · simp
  · calc (x i * d i) * x i ^ (n + 1)
        = x i * (x i ^ (n + 1) * d i + (n + 1) • x i ^ n) := by
            rw [mul_assoc, h.d_mul_x_pow_self i (n + 1), Nat.add_sub_cancel]
      _ = x i ^ (n + 1) * (x i * d i) + x i ^ (n + 1) * ((n + 1 : ℕ) : A) := by
            rw [mul_add, ← mul_assoc, mul_smul_comm, ← pow_succ', pow_succ, mul_assoc, ← pow_succ',
              nsmul_eq_mul, (Nat.cast_commute (n + 1) (x i ^ (n + 1))).eq]
      _ = x i ^ (n + 1) * (x i * d i + ((n + 1 : ℕ) : A)) := (mul_add _ _ _).symm

/-- In any semiring `A`, $d_i^m (x_i d_i) = (x_i d_i + m) d_i^m$ for all $m \in \mathbb{N}$. -/
theorem d_pow_mul_euler {x d : σ → A} (h : IsWeylPair x d) (i : σ) (m : ℕ) :
    d i ^ m * (x i * d i) = (x i * d i + (m : A)) * d i ^ m := by
  rcases m with _ | n
  · simp
  · calc d i ^ (n + 1) * (x i * d i)
        = (x i * d i ^ (n + 1) + (n + 1) • d i ^ n) * d i := by
            rw [← mul_assoc, h.d_pow_mul_x_self i (n + 1), Nat.add_sub_cancel]
      _ = (x i * d i) * d i ^ (n + 1) + ((n + 1 : ℕ) : A) * d i ^ (n + 1) := by
            rw [add_mul, mul_assoc, smul_mul_assoc, ← pow_succ, pow_succ', ← mul_assoc,
              ← pow_succ, nsmul_eq_mul]
      _ = (x i * d i + ((n + 1 : ℕ) : A)) * d i ^ (n + 1) := (add_mul _ _ _).symm

end IsWeylPair

end EulerPairSemiring

section EulerPairRing

variable {A σ : Type*} [Ring A]

private theorem commute_sub_natCast (a : A) (μ ν : ℕ) :
    Commute (a - (μ : A)) (a - (ν : A)) :=
  (Commute.refl a |>.sub_right (Nat.cast_commute ν a).symm).sub_left
    ((Nat.cast_commute μ a).sub_right (Nat.cast_commute μ (ν : A)))

namespace IsWeylPair

/-- In any ring `A`, $(x_i d_i) d_i^m = d_i^m (x_i d_i - m)$ for all $m \in \mathbb{N}$. -/
theorem euler_mul_d_pow {x d : σ → A} (h : IsWeylPair x d) (i : σ) (m : ℕ) :
    (x i * d i) * d i ^ m = d i ^ m * (x i * d i - (m : A)) := by
  have hd := h.d_pow_mul_euler i m
  rw [add_mul, (Nat.cast_commute m (d i ^ m)).eq] at hd
  rw [mul_sub, hd, add_sub_cancel_right]

/-- In any ring `A`, the factors $x_i d_i - \nu$ ($\nu \in \mathbb{N}$) pairwise commute. -/
theorem euler_sub_natCast_pairwise_commute (x d : σ → A) (i : σ) (s : Finset ℕ) :
    (s : Set ℕ).Pairwise (Function.onFun Commute fun ν : ℕ ↦ x i * d i - (ν : A)) :=
  fun _ _ _ _ _ ↦ commute_sub_natCast (x i * d i) _ _

/-- **Falling-factorial normal-ordering identity**: in any ring `A`, for a Weyl pair `(x, d)`,
index `i`, and natural number `m`, $x_i^m d_i^m = \prod_{\nu = 0}^{m - 1} (x_i d_i - \nu)$. -/
theorem x_pow_mul_d_pow_eq_prod_euler {x d : σ → A} (h : IsWeylPair x d) (i : σ) (m : ℕ) :
    x i ^ m * d i ^ m =
      (Finset.range m).noncommProd (fun ν : ℕ ↦ x i * d i - (ν : A))
        (euler_sub_natCast_pairwise_commute x d i (Finset.range m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc x i ^ (m + 1) * d i ^ (m + 1)
        = (x i ^ m * d i ^ m) * (x i * d i - (m : A)) := by
            rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (x i), h.euler_mul_d_pow i m,
              ← mul_assoc]
      _ = (insert m (Finset.range m)).noncommProd (fun ν : ℕ ↦ x i * d i - (ν : A))
            (euler_sub_natCast_pairwise_commute x d i (insert m (Finset.range m))) := by
            rw [ih, Finset.noncommProd_insert_of_notMem' _ _ _ _ Finset.notMem_range_self]
      _ = (Finset.range (m + 1)).noncommProd (fun ν : ℕ ↦ x i * d i - (ν : A))
            (euler_sub_natCast_pairwise_commute x d i (Finset.range (m + 1))) :=
            Finset.noncommProd_congr Finset.range_add_one.symm (fun _ _ ↦ rfl) _

end IsWeylPair

end EulerPairRing

namespace WeylAlgebra

/-! ### Euler operators in `WeylAlgebra` -/

section EulerSemiring

variable (k : Type*) [CommSemiring k] {σ : Type*}

/-- Over `[CommSemiring k]`, the $i$-th Euler operator $\theta_i = X_i D_i$ in `WeylAlgebra k σ`.
-/
@[expose]
def eulerOp (i : σ) : WeylAlgebra k σ := X k i * D k i

/-- Definitional equality for `WeylAlgebra.eulerOp`. -/
theorem eulerOp_def (i : σ) : eulerOp k i = X k i * D k i := rfl

variable {k}

/-- Over `[CommSemiring k]`, Euler operators in `WeylAlgebra k σ` pairwise commute. -/
theorem commute_eulerOp (i j : σ) : Commute (eulerOp k i) (eulerOp k j) :=
  (isWeylPair_X_D k σ).commute_euler i j

/-- Over `[CommSemiring k]`, `eulerOp k i` commutes with `X k j` for $i \neq j$. -/
theorem commute_eulerOp_X_of_ne {i j : σ} (hij : i ≠ j) : Commute (eulerOp k i) (X k j) :=
  (isWeylPair_X_D k σ).commute_euler_x_of_ne hij

/-- Over `[CommSemiring k]`, `eulerOp k i` commutes with `D k j` for $i \neq j$. -/
theorem commute_eulerOp_D_of_ne {i j : σ} (hij : i ≠ j) : Commute (eulerOp k i) (D k j) :=
  (isWeylPair_X_D k σ).commute_euler_d_of_ne hij

/-- Over `[CommSemiring k]`, $\theta_i X_i^m = X_i^m (\theta_i + m)$ in `WeylAlgebra k σ`. -/
theorem eulerOp_mul_X_pow (i : σ) (m : ℕ) :
    eulerOp k i * X k i ^ m = X k i ^ m * (eulerOp k i + (m : WeylAlgebra k σ)) :=
  (isWeylPair_X_D k σ).euler_mul_x_pow i m

/-- Over `[CommSemiring k]`, $D_i^m \theta_i = (\theta_i + m) D_i^m$ in `WeylAlgebra k σ`. -/
theorem D_pow_mul_eulerOp (i : σ) (m : ℕ) :
    D k i ^ m * eulerOp k i = (eulerOp k i + (m : WeylAlgebra k σ)) * D k i ^ m :=
  (isWeylPair_X_D k σ).d_pow_mul_euler i m

variable (k) in
@[simp, grind =]
theorem toPolynomialEndAlgHom_eulerOp (i : σ) :
    toPolynomialEndAlgHom k σ (eulerOp k i) =
      MvPolynomial.weylMulX k i * MvPolynomial.weylPderiv k i := by
  rw [eulerOp_def, map_mul, toPolynomialEndAlgHom_X, toPolynomialEndAlgHom_D]

end EulerSemiring

section EulerRing

variable {R σ : Type*} [CommRing R]

/-- Over `[CommRing R]`, $\theta_i D_i^m = D_i^m (\theta_i - m)$ in `WeylAlgebra R σ`. -/
theorem eulerOp_mul_D_pow (i : σ) (m : ℕ) :
    eulerOp R i * D R i ^ m = D R i ^ m * (eulerOp R i - (m : WeylAlgebra R σ)) :=
  (isWeylPair_X_D R σ).euler_mul_d_pow i m

/-- Over `[CommRing R]`, $X_i^m D_i^m = \prod_{\nu=0}^{m-1} (\theta_i - \nu)$ in
`WeylAlgebra R σ`. -/
theorem X_pow_mul_D_pow_eq_prod_eulerOp (i : σ) (m : ℕ) :
    X R i ^ m * D R i ^ m =
      (Finset.range m).noncommProd (fun ν : ℕ ↦ eulerOp R i - (ν : WeylAlgebra R σ))
        (IsWeylPair.euler_sub_natCast_pairwise_commute (X R) (D R) i (Finset.range m)) :=
  (isWeylPair_X_D R σ).x_pow_mul_d_pow_eq_prod_euler i m

@[simp, grind =]
theorem fourierAlgEquiv_eulerOp (i : σ) :
    fourierAlgEquiv R σ (eulerOp R i) = -(eulerOp R i + 1) := by
  rw [eulerOp_def, map_mul, fourierAlgEquiv_X, fourierAlgEquiv_D, neg_mul, D_mul_X_self]

end EulerRing

/-! ### Sign involution and partial Fourier–Laplace automorphisms -/

section SignAndPartialFourier

variable {R σ α β : Type*} [CommRing R]

variable (R σ) in
private theorem isWeylPair_neg_X_neg_D :
    IsWeylPair (fun i : σ ↦ -X R i) (fun i : σ ↦ -D R i) :=
  ⟨fun i j ↦ by simp [X_mul_X i j], fun i j ↦ by simp [D_mul_D i j],
    fun _ _ hij ↦ by simp [D_mul_X_of_ne hij], fun i ↦ by simp [D_mul_X_self i]⟩

variable (R σ) in
private def signInvolutionHom : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ :=
  lift R ⟨(fun i ↦ -X R i, fun i ↦ -D R i), isWeylPair_neg_X_neg_D R σ⟩

variable (R σ) in
/-- Over `[CommRing R]`, the sign involution $R$-algebra automorphism of `WeylAlgebra R σ`
sending $X_i \mapsto -X_i$ and $D_i \mapsto -D_i$ for all $i \in \sigma$. -/
def signInvolutionAlgEquiv : WeylAlgebra R σ ≃ₐ[R] WeylAlgebra R σ :=
  AlgEquiv.ofAlgHom (signInvolutionHom R σ) (signInvolutionHom R σ)
    (by ext i <;> simp [signInvolutionHom]) (by ext i <;> simp [signInvolutionHom])

@[simp, grind =]
theorem signInvolutionAlgEquiv_X (i : σ) : signInvolutionAlgEquiv R σ (X R i) = -X R i := by
  simp [signInvolutionAlgEquiv, signInvolutionHom]

@[simp, grind =]
theorem signInvolutionAlgEquiv_D (i : σ) : signInvolutionAlgEquiv R σ (D R i) = -D R i := by
  simp [signInvolutionAlgEquiv, signInvolutionHom]

variable (R σ) in
/-- Over `[CommRing R]`, `signInvolutionAlgEquiv R σ` is its own inverse. -/
@[simp, grind =]
theorem signInvolutionAlgEquiv_symm :
    (signInvolutionAlgEquiv R σ).symm = signInvolutionAlgEquiv R σ := by rfl

@[simp, grind =]
theorem signInvolutionAlgEquiv_apply_apply (w : WeylAlgebra R σ) :
    signInvolutionAlgEquiv R σ (signInvolutionAlgEquiv R σ w) = w :=
  (signInvolutionAlgEquiv R σ).symm_apply_apply w

variable (R σ) in
/-- Over `[CommRing R]`, `signInvolutionAlgEquiv R σ` composed with itself is `AlgEquiv.refl`. -/
theorem signInvolutionAlgEquiv_trans_self :
    (signInvolutionAlgEquiv R σ).trans (signInvolutionAlgEquiv R σ) = AlgEquiv.refl := by
  ext i <;> simp

/-- Over `[CommRing R]`, `signInvolutionAlgEquiv R σ` fixes every Euler operator `eulerOp R i`. -/
@[simp, grind =]
theorem signInvolutionAlgEquiv_eulerOp (i : σ) :
    signInvolutionAlgEquiv R σ (eulerOp R i) = eulerOp R i := by
  rw [eulerOp_def, map_mul, signInvolutionAlgEquiv_X, signInvolutionAlgEquiv_D, neg_mul_neg]

/-- Uniqueness of `signInvolutionAlgEquiv R σ` by its action on generators. -/
theorem eq_signInvolutionAlgEquiv {e : WeylAlgebra R σ ≃ₐ[R] WeylAlgebra R σ}
    (hX : ∀ i : σ, e (X R i) = -X R i) (hD : ∀ i : σ, e (D R i) = -D R i) :
    e = signInvolutionAlgEquiv R σ :=
  algEquiv_ext (fun i ↦ (hX i).trans (signInvolutionAlgEquiv_X i).symm)
    (fun i ↦ (hD i).trans (signInvolutionAlgEquiv_D i).symm)

variable (R σ) in
/-- Over `[CommRing R]`, the square of `fourierAlgEquiv R σ` equals `signInvolutionAlgEquiv R σ`.
-/
theorem fourierAlgEquiv_trans_fourierAlgEquiv :
    (fourierAlgEquiv R σ).trans (fourierAlgEquiv R σ) = signInvolutionAlgEquiv R σ := by
  ext i <;> simp

variable (R α β) in
private theorem isWeylPair_partialFourier :
    IsWeylPair
      (Sum.elim (fun a : α ↦ -D R (Sum.inl a)) (fun b : β ↦ X R (Sum.inr b)))
      (Sum.elim (fun a : α ↦ X R (Sum.inl a)) (fun b : β ↦ D R (Sum.inr b))) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rcases i with a₁ | b₁ <;> rcases j with a₂ | b₂
    · simp [D_mul_D]
    · simp [D_mul_X_of_ne (Sum.inl_ne_inr : (Sum.inl a₁ : α ⊕ β) ≠ Sum.inr b₂)]
    · simp [← D_mul_X_of_ne (Sum.inl_ne_inr : (Sum.inl a₂ : α ⊕ β) ≠ Sum.inr b₁)]
    · exact X_mul_X _ _
  · rcases i with a₁ | b₁ <;> rcases j with a₂ | b₂
    · exact X_mul_X _ _
    · exact (D_mul_X_of_ne (Sum.inr_ne_inl : (Sum.inr b₂ : α ⊕ β) ≠ Sum.inl a₁)).symm
    · exact D_mul_X_of_ne (Sum.inr_ne_inl : (Sum.inr b₁ : α ⊕ β) ≠ Sum.inl a₂)
    · exact D_mul_D _ _
  · rcases i with a₁ | b₁ <;> rcases j with a₂ | b₂
    · simp [← D_mul_X_of_ne (fun h ↦ hij h.symm)]
    · exact X_mul_X _ _
    · simp [D_mul_D]
    · exact D_mul_X_of_ne hij
  · rcases i with a | b
    · simp only [Sum.elim_inl, mul_neg, neg_mul]
      rw [D_mul_X_self, neg_add, neg_add_cancel_right]
    · exact D_mul_X_self _

variable (R α β) in
private theorem isWeylPair_partialFourier_symm :
    IsWeylPair
      (Sum.elim (fun a : α ↦ D R (Sum.inl a)) (fun b : β ↦ X R (Sum.inr b)))
      (Sum.elim (fun a : α ↦ -X R (Sum.inl a)) (fun b : β ↦ D R (Sum.inr b))) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rcases i with a₁ | b₁ <;> rcases j with a₂ | b₂
    · exact D_mul_D _ _
    · exact D_mul_X_of_ne (Sum.inl_ne_inr : (Sum.inl a₁ : α ⊕ β) ≠ Sum.inr b₂)
    · exact (D_mul_X_of_ne (Sum.inl_ne_inr : (Sum.inl a₂ : α ⊕ β) ≠ Sum.inr b₁)).symm
    · exact X_mul_X _ _
  · rcases i with a₁ | b₁ <;> rcases j with a₂ | b₂
    · simp [X_mul_X]
    · simp [← D_mul_X_of_ne (Sum.inr_ne_inl : (Sum.inr b₂ : α ⊕ β) ≠ Sum.inl a₁)]
    · simp [D_mul_X_of_ne (Sum.inr_ne_inl : (Sum.inr b₁ : α ⊕ β) ≠ Sum.inl a₂)]
    · exact D_mul_D _ _
  · rcases i with a₁ | b₁ <;> rcases j with a₂ | b₂
    · simp [← D_mul_X_of_ne (fun h ↦ hij h.symm)]
    · simp [X_mul_X]
    · exact D_mul_D _ _
    · exact D_mul_X_of_ne hij
  · rcases i with a | b
    · simp only [Sum.elim_inl, neg_mul, mul_neg]
      rw [D_mul_X_self, neg_add, neg_add_cancel_right]
    · exact D_mul_X_self _

variable (R α β) in
/-- Over `[CommRing R]`, the partial Fourier–Laplace $R$-algebra automorphism of
`WeylAlgebra R (α ⊕ β)` sending $X_{\mathrm{inl}(a)} \mapsto -D_{\mathrm{inl}(a)}$,
$D_{\mathrm{inl}(a)} \mapsto X_{\mathrm{inl}(a)}$ and fixing $X_{\mathrm{inr}(b)}$,
$D_{\mathrm{inr}(b)}$, with inverse sending $X_{\mathrm{inl}(a)} \mapsto D_{\mathrm{inl}(a)}$ and
$D_{\mathrm{inl}(a)} \mapsto -X_{\mathrm{inl}(a)}$. -/
def partialFourierAlgEquiv : WeylAlgebra R (α ⊕ β) ≃ₐ[R] WeylAlgebra R (α ⊕ β) :=
  AlgEquiv.ofAlgHom
    (lift R ⟨(Sum.elim (fun a : α ↦ -D R (Sum.inl a)) (fun b : β ↦ X R (Sum.inr b)),
      Sum.elim (fun a : α ↦ X R (Sum.inl a)) (fun b : β ↦ D R (Sum.inr b))),
      isWeylPair_partialFourier R α β⟩)
    (lift R ⟨(Sum.elim (fun a : α ↦ D R (Sum.inl a)) (fun b : β ↦ X R (Sum.inr b)),
      Sum.elim (fun a : α ↦ -X R (Sum.inl a)) (fun b : β ↦ D R (Sum.inr b))),
      isWeylPair_partialFourier_symm R α β⟩)
    (by ext i <;> rcases i with a | b <;> simp)
    (by ext i <;> rcases i with a | b <;> simp)

@[simp, grind =]
theorem partialFourierAlgEquiv_X_inl (a : α) :
    partialFourierAlgEquiv R α β (X R (Sum.inl a)) = -D R (Sum.inl a) := by
  simp [partialFourierAlgEquiv]

@[simp, grind =]
theorem partialFourierAlgEquiv_X_inr (b : β) :
    partialFourierAlgEquiv R α β (X R (Sum.inr b)) = X R (Sum.inr b) := by
  simp [partialFourierAlgEquiv]

@[simp, grind =]
theorem partialFourierAlgEquiv_D_inl (a : α) :
    partialFourierAlgEquiv R α β (D R (Sum.inl a)) = X R (Sum.inl a) := by
  simp [partialFourierAlgEquiv]

@[simp, grind =]
theorem partialFourierAlgEquiv_D_inr (b : β) :
    partialFourierAlgEquiv R α β (D R (Sum.inr b)) = D R (Sum.inr b) := by
  simp [partialFourierAlgEquiv]

@[simp, grind =]
theorem partialFourierAlgEquiv_symm_X_inl (a : α) :
    (partialFourierAlgEquiv R α β).symm (X R (Sum.inl a)) = D R (Sum.inl a) := by
  simp [partialFourierAlgEquiv]

@[simp, grind =]
theorem partialFourierAlgEquiv_symm_X_inr (b : β) :
    (partialFourierAlgEquiv R α β).symm (X R (Sum.inr b)) = X R (Sum.inr b) := by
  simp [partialFourierAlgEquiv]

@[simp, grind =]
theorem partialFourierAlgEquiv_symm_D_inl (a : α) :
    (partialFourierAlgEquiv R α β).symm (D R (Sum.inl a)) = -X R (Sum.inl a) := by
  simp [partialFourierAlgEquiv]

@[simp, grind =]
theorem partialFourierAlgEquiv_symm_D_inr (b : β) :
    (partialFourierAlgEquiv R α β).symm (D R (Sum.inr b)) = D R (Sum.inr b) := by
  simp [partialFourierAlgEquiv]

/-- Over `[CommRing R]`, `partialFourierAlgEquiv R α β` sends $\theta_{\mathrm{inl}(a)}$ to
$-(\theta_{\mathrm{inl}(a)} + 1)$. -/
@[simp, grind =]
theorem partialFourierAlgEquiv_eulerOp_inl (a : α) :
    partialFourierAlgEquiv R α β (eulerOp R (Sum.inl a)) = -(eulerOp R (Sum.inl a) + 1) := by
  rw [eulerOp_def, map_mul, partialFourierAlgEquiv_X_inl, partialFourierAlgEquiv_D_inl, neg_mul,
    D_mul_X_self]

/-- Over `[CommRing R]`, `partialFourierAlgEquiv R α β` fixes $\theta_{\mathrm{inr}(b)}$. -/
@[simp, grind =]
theorem partialFourierAlgEquiv_eulerOp_inr (b : β) :
    partialFourierAlgEquiv R α β (eulerOp R (Sum.inr b)) = eulerOp R (Sum.inr b) := by
  rw [eulerOp_def, map_mul, partialFourierAlgEquiv_X_inr, partialFourierAlgEquiv_D_inr]

@[simp, grind =]
theorem partialFourierAlgEquiv_symm_eulerOp_inl (a : α) :
    (partialFourierAlgEquiv R α β).symm (eulerOp R (Sum.inl a)) =
      -(eulerOp R (Sum.inl a) + 1) := by
  rw [eulerOp_def, map_mul, partialFourierAlgEquiv_symm_X_inl, partialFourierAlgEquiv_symm_D_inl,
    mul_neg, D_mul_X_self]

@[simp, grind =]
theorem partialFourierAlgEquiv_symm_eulerOp_inr (b : β) :
    (partialFourierAlgEquiv R α β).symm (eulerOp R (Sum.inr b)) = eulerOp R (Sum.inr b) := by
  rw [eulerOp_def, map_mul, partialFourierAlgEquiv_symm_X_inr, partialFourierAlgEquiv_symm_D_inr]

variable (R α β) in
/-- Over `[CommRing R]`, the fourfold iterate of `partialFourierAlgEquiv R α β` is the identity.
-/
theorem partialFourierAlgEquiv_pow_four :
    (partialFourierAlgEquiv R α β).trans
      ((partialFourierAlgEquiv R α β).trans
        ((partialFourierAlgEquiv R α β).trans (partialFourierAlgEquiv R α β))) =
      AlgEquiv.refl := by
  ext i <;> rcases i with a | b <;> simp

/-- Uniqueness of `partialFourierAlgEquiv R α β` by its action on generators. -/
theorem eq_partialFourierAlgEquiv {e : WeylAlgebra R (α ⊕ β) ≃ₐ[R] WeylAlgebra R (α ⊕ β)}
    (hX_inl : ∀ a : α, e (X R (Sum.inl a)) = -D R (Sum.inl a))
    (hX_inr : ∀ b : β, e (X R (Sum.inr b)) = X R (Sum.inr b))
    (hD_inl : ∀ a : α, e (D R (Sum.inl a)) = X R (Sum.inl a))
    (hD_inr : ∀ b : β, e (D R (Sum.inr b)) = D R (Sum.inr b)) :
    e = partialFourierAlgEquiv R α β := by
  refine algEquiv_ext (fun i ↦ ?_) (fun i ↦ ?_)
  · rcases i with a | b
    · exact (hX_inl a).trans (partialFourierAlgEquiv_X_inl a).symm
    · exact (hX_inr b).trans (partialFourierAlgEquiv_X_inr b).symm
  · rcases i with a | b
    · exact (hD_inl a).trans (partialFourierAlgEquiv_D_inl a).symm
    · exact (hD_inr b).trans (partialFourierAlgEquiv_D_inr b).symm

end SignAndPartialFourier

/-! ### General $A$-hypergeometric (GKZ) systems -/

section GKZSystems

/-- The integer relation lattice $\ker_{\mathbb{Z}}(B) \le \mathbb{Z}^s$ of
$B \in M_{t \times s}(\mathbb{Z})$. -/
@[expose]
def relationLattice {t s : ℕ} (B : Matrix (Fin t) (Fin s) ℤ) : AddSubgroup (Fin s → ℤ) where
  carrier := {l | ∀ j : Fin t, ∑ i : Fin s, B j i * l i = 0}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun {a b} ha hb j ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha j, hb j, add_zero]
  neg_mem' := fun {a} ha j ↦ by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, ha j, neg_zero]

/-- Definitional carrier equality for `WeylAlgebra.relationLattice`. -/
theorem relationLattice_def {t s : ℕ} (B : Matrix (Fin t) (Fin s) ℤ) :
    (relationLattice B : Set (Fin s → ℤ)) =
      {l | ∀ j : Fin t, ∑ i : Fin s, B j i * l i = 0} := rfl

@[simp, grind =]
theorem mem_relationLattice_iff {t s : ℕ} (B : Matrix (Fin t) (Fin s) ℤ) (l : Fin s → ℤ) :
    l ∈ relationLattice B ↔ ∀ j : Fin t, ∑ i : Fin s, B j i * l i = 0 := Iff.rfl

/-- Matrix-vector characterization: $l \in \mathrm{relationLattice}\,B$ iff $B l = 0$. -/
theorem mem_relationLattice_iff_mulVec {t s : ℕ} (B : Matrix (Fin t) (Fin s) ℤ) (l : Fin s → ℤ) :
    l ∈ relationLattice B ↔ B.mulVec l = 0 := by
  simp only [mem_relationLattice_iff, funext_iff, Matrix.mulVec, dotProduct, Pi.zero_apply]

private theorem sum_mul_split_pos_neg {s : ℕ} (c l : Fin s → ℤ) :
    ∑ i : Fin s, c i * l i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i), c i * l i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ l i < 0), c i * l i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ 0 < l i)]
  congr 1; symm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hnot
    have h0 : l i = 0 := by omega
    simp [h0]

/-- Over a commutative semiring `k`, powers of differential generators `D k i` pairwise commute on
any finite index set `S : Finset σ`. -/
theorem D_pow_pairwise_commute_finset (k : Type*) [CommSemiring k] {σ : Type*}
    (S : Finset σ) (f : σ → ℕ) :
    (S : Set σ).Pairwise (Function.onFun Commute fun i : σ ↦ D k i ^ f i) :=
  fun i _ j _ _ ↦ Commute.pow_pow (commute_D i j) (f i) (f j)

section DifferentialProducts

variable {R σ : Type*} [CommRing R]

private theorem signInvolutionAlgEquiv_noncommProd_D_pow (S : Finset σ) (f : σ → ℕ) :
    signInvolutionAlgEquiv R σ
        (S.noncommProd (fun i ↦ D R i ^ f i) (D_pow_pairwise_commute_finset R S f)) =
      (-1 : R) ^ (∑ i ∈ S, f i) •
        S.noncommProd (fun i ↦ D R i ^ f i) (D_pow_pairwise_commute_finset R S f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, map_mul, map_pow,
      signInvolutionAlgEquiv_D, ih, Finset.sum_insert ha, pow_add]
    have hneg : (-D R a) ^ f a = (-1 : R) ^ f a • D R a ^ f a := by
      rw [neg_eq_neg_one_mul, (Commute.neg_one_left (D R a)).mul_pow, Algebra.smul_def,
        map_pow, map_neg, map_one]
    rw [hneg, smul_mul_smul_comm]

private theorem eulerOp_mul_noncommProd_D_pow [DecidableEq σ] (S : Finset σ) (f : σ → ℕ) (i : σ) :
    eulerOp R i *
        S.noncommProd (fun j ↦ D R j ^ f j) (D_pow_pairwise_commute_finset R S f) =
      S.noncommProd (fun j ↦ D R j ^ f j) (D_pow_pairwise_commute_finset R S f) *
        (eulerOp R i - if i ∈ S then (f i : WeylAlgebra R σ) else 0) := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    let P' := (S.erase i).noncommProd (fun j ↦ D R j ^ f j)
      (D_pow_pairwise_commute_finset R (S.erase i) f)
    have hP : S.noncommProd (fun j ↦ D R j ^ f j) (D_pow_pairwise_commute_finset R S f) =
        D R i ^ f i * P' :=
      (Finset.mul_noncommProd_erase S hi _ (D_pow_pairwise_commute_finset R S f)).symm
    have hcomm_sub : Commute (eulerOp R i - (f i : WeylAlgebra R σ)) P' :=
      (Finset.noncommProd_commute _ _ _ _ fun j hj ↦
        (commute_eulerOp_D_of_ne (Finset.ne_of_mem_erase hj).symm).pow_right (f j)).sub_left
        (Nat.cast_commute (f i) P')
    rw [hP, ← mul_assoc, eulerOp_mul_D_pow, mul_assoc, hcomm_sub.eq, ← mul_assoc]
  · simp only [hi, ↓reduceIte, sub_zero]
    exact (Finset.noncommProd_commute _ _ _ _ fun j hj ↦
      (commute_eulerOp_D_of_ne (by rintro rfl; exact hi hj)).pow_right (f j)).eq

end DifferentialProducts

section GKZOperators

variable {R : Type*} [CommRing R] {t s : ℕ}

variable (R) in
/-- Over `[CommRing R]`, the GKZ box differential operator
$\square_l = \prod_{l_i < 0} D_i^{-l_i} - \prod_{l_i > 0} D_i^{l_i} \in W_{\mathrm{Fin}\,s}(R)$.
-/
@[expose]
def gkzBoxOp (l : Fin s → ℤ) : WeylAlgebra R (Fin s) :=
  (Finset.univ.filter (fun i : Fin s ↦ l i < 0)).noncommProd
      (fun i ↦ D R i ^ (-l i).toNat) (D_pow_pairwise_commute_finset R _ _) -
    (Finset.univ.filter (fun i : Fin s ↦ 0 < l i)).noncommProd
      (fun i ↦ D R i ^ (l i).toNat) (D_pow_pairwise_commute_finset R _ _)

variable (R) in
/-- Definitional equality for `WeylAlgebra.gkzBoxOp`. -/
theorem gkzBoxOp_def (l : Fin s → ℤ) :
    gkzBoxOp R l =
      (Finset.univ.filter (fun i : Fin s ↦ l i < 0)).noncommProd
          (fun i ↦ D R i ^ (-l i).toNat) (D_pow_pairwise_commute_finset R _ _) -
        (Finset.univ.filter (fun i : Fin s ↦ 0 < l i)).noncommProd
          (fun i ↦ D R i ^ (l i).toNat) (D_pow_pairwise_commute_finset R _ _) := rfl

variable (R) in
@[simp, grind =]
theorem gkzBoxOp_zero : gkzBoxOp R (0 : Fin s → ℤ) = 0 := by simp [gkzBoxOp_def]

variable (R) in
@[simp, grind =]
theorem gkzBoxOp_neg (l : Fin s → ℤ) : gkzBoxOp R (-l) = -gkzBoxOp R l := by
  rw [gkzBoxOp_def, gkzBoxOp_def, neg_sub]
  have h1 : Finset.univ.filter (fun i : Fin s ↦ (-l) i < 0) =
      Finset.univ.filter (fun i : Fin s ↦ 0 < l i) := by ext i; simp
  have h2 : Finset.univ.filter (fun i : Fin s ↦ 0 < (-l) i) =
      Finset.univ.filter (fun i : Fin s ↦ l i < 0) := by ext i; simp
  congr 1
  · exact Finset.noncommProd_congr h1 (fun i _ ↦ by simp) _
  · exact Finset.noncommProd_congr h2 (fun i _ ↦ by simp) _

/-- Over `[CommRing R]`, `signInvolutionAlgEquiv` multiplies the negative-part and positive-part
monomials of `gkzBoxOp R l` by the parities of their total differential orders. -/
theorem signInvolutionAlgEquiv_gkzBoxOp (l : Fin s → ℤ) :
    signInvolutionAlgEquiv R (Fin s) (gkzBoxOp R l) =
      (-1 : R) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ l i < 0), (-l i).toNat) •
          (Finset.univ.filter (fun i : Fin s ↦ l i < 0)).noncommProd
            (fun i ↦ D R i ^ (-l i).toNat) (D_pow_pairwise_commute_finset R _ _) -
        (-1 : R) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i), (l i).toNat) •
          (Finset.univ.filter (fun i : Fin s ↦ 0 < l i)).noncommProd
            (fun i ↦ D R i ^ (l i).toNat) (D_pow_pairwise_commute_finset R _ _) := by
  rw [gkzBoxOp_def, map_sub, signInvolutionAlgEquiv_noncommProd_D_pow,
    signInvolutionAlgEquiv_noncommProd_D_pow]

/-- Over `[CommRing R]`, if $\sum_{i} l_i = 0$, then `signInvolutionAlgEquiv` scales
`gkzBoxOp R l` by $(-1)^{\sum_{l_i > 0} l_i}$. -/
theorem signInvolutionAlgEquiv_gkzBoxOp_of_sum_eq_zero {l : Fin s → ℤ}
    (hsum : ∑ i : Fin s, l i = 0) :
    signInvolutionAlgEquiv R (Fin s) (gkzBoxOp R l) =
      (-1 : R) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i), (l i).toNat) •
        gkzBoxOp R l := by
  have heq_nat :
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ l i < 0), (-l i).toNat =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i), (l i).toNat := by
    apply Int.ofNat.inj
    change ((∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ l i < 0), (-l i).toNat : ℕ) : ℤ) =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i), (l i).toNat : ℕ) : ℤ)
    push_cast
    have hneg : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ l i < 0), ((-l i).toNat : ℤ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ l i < 0), (-l i) :=
      Finset.sum_congr rfl fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
    have hpos : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i), ((l i).toNat : ℤ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i), l i :=
      Finset.sum_congr rfl fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
    have hsplit := sum_mul_split_pos_neg (fun _ : Fin s ↦ (1 : ℤ)) l
    simp only [one_mul] at hsplit
    rw [hneg, hpos, Finset.sum_neg_distrib]; omega
  rw [signInvolutionAlgEquiv_gkzBoxOp, heq_nat, gkzBoxOp_def, smul_sub]

/-- The positive $B_j$-weight $\sum_{l_i > 0} B_{j,i} l_i \in \mathbb{Z}$ of $l$ along row $j$ of
$B \in M_{t \times s}(\mathbb{Z})$. -/
@[expose]
def gkzBoxWeight (B : Matrix (Fin t) (Fin s) ℤ) (l : Fin s → ℤ) (j : Fin t) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i), B j i * l i

/-- Definitional equality for `WeylAlgebra.gkzBoxWeight`. -/
theorem gkzBoxWeight_def (B : Matrix (Fin t) (Fin s) ℤ) (l : Fin s → ℤ) (j : Fin t) :
    gkzBoxWeight B l j = ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i), B j i * l i := rfl

/-- For $l \in \mathrm{relationLattice}\,B$, $\sum_{l_i < 0} B_{j,i}(-l_i) = w_j(B, l)$. -/
theorem gkzBoxWeight_eq_neg_sum {B : Matrix (Fin t) (Fin s) ℤ} {l : Fin s → ℤ}
    (hl : l ∈ relationLattice B) (j : Fin t) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ l i < 0), B j i * (-l i) =
      gkzBoxWeight B l j := by
  have hsum := hl j
  have hsplit := sum_mul_split_pos_neg (fun i ↦ B j i) l
  rw [gkzBoxWeight_def]
  simp only [mul_neg, Finset.sum_neg_distrib]; omega

/-- Over `[CommRing R]`, the $j$-th GKZ Euler operator
$E_j(B, \beta) = \sum_{i=0}^{s-1} B_{j,i} X_i D_i + \beta_j \in W_{\mathrm{Fin}\,s}(R)$. -/
@[expose]
def gkzEulerOp (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (j : Fin t) :
    WeylAlgebra R (Fin s) :=
  ∑ i : Fin s, (B j i : R) • eulerOp R i + algebraMap R (WeylAlgebra R (Fin s)) (β j)

/-- Definitional equality for `WeylAlgebra.gkzEulerOp`. -/
theorem gkzEulerOp_def (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (j : Fin t) :
    gkzEulerOp B β j =
      ∑ i : Fin s, (B j i : R) • eulerOp R i + algebraMap R (WeylAlgebra R (Fin s)) (β j) := rfl

/-- Over `[CommRing R]`, all GKZ Euler operators `gkzEulerOp B β j` pairwise commute. -/
theorem commute_gkzEulerOp (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (j₁ j₂ : Fin t) :
    Commute (gkzEulerOp B β j₁) (gkzEulerOp B β j₂) := by
  rw [gkzEulerOp_def, gkzEulerOp_def]
  refine Commute.add_left ?_ (Algebra.commutes _ _)
  refine Commute.sum_left _ _ _ fun i₁ _ ↦ Commute.smul_left ?_ _
  refine Commute.add_right ?_ (Algebra.commutes _ _).symm
  exact Commute.sum_right _ _ _ fun i₂ _ ↦ (commute_eulerOp i₁ i₂).smul_right _

/-- Over `[CommRing R]`, `signInvolutionAlgEquiv` fixes every `gkzEulerOp B β j`. -/
@[simp, grind =]
theorem signInvolutionAlgEquiv_gkzEulerOp (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R)
    (j : Fin t) :
    signInvolutionAlgEquiv R (Fin s) (gkzEulerOp B β j) = gkzEulerOp B β j := by
  simp [gkzEulerOp_def]

private theorem gkzEulerOp_mul_noncommProd_D_pow (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R)
    (j : Fin t) (S : Finset (Fin s)) (f : Fin s → ℕ) :
    gkzEulerOp B β j *
        S.noncommProd (fun i ↦ D R i ^ f i) (D_pow_pairwise_commute_finset R S f) =
      S.noncommProd (fun i ↦ D R i ^ f i) (D_pow_pairwise_commute_finset R S f) *
        (gkzEulerOp B β j -
          algebraMap R (WeylAlgebra R (Fin s)) (∑ i ∈ S, (B j i : R) * (f i : R))) := by
  have hsum :
      (∑ i : Fin s, (B j i : R) • eulerOp R i) *
          S.noncommProd (fun i ↦ D R i ^ f i) (D_pow_pairwise_commute_finset R S f) =
        S.noncommProd (fun i ↦ D R i ^ f i) (D_pow_pairwise_commute_finset R S f) *
          (∑ i : Fin s, (B j i : R) • eulerOp R i -
            algebraMap R (WeylAlgebra R (Fin s)) (∑ i ∈ S, (B j i : R) * (f i : R))) := by
    rw [Finset.sum_mul, mul_sub, Finset.mul_sum]
    have hterm : ∀ i : Fin s,
        ((B j i : R) • eulerOp R i) *
            S.noncommProd (fun k ↦ D R k ^ f k) (D_pow_pairwise_commute_finset R S f) =
          S.noncommProd (fun k ↦ D R k ^ f k) (D_pow_pairwise_commute_finset R S f) *
              ((B j i : R) • eulerOp R i) -
            S.noncommProd (fun k ↦ D R k ^ f k) (D_pow_pairwise_commute_finset R S f) *
              algebraMap R (WeylAlgebra R (Fin s))
                (if i ∈ S then (B j i : R) * (f i : R) else 0) := by
      intro i
      rw [smul_mul_assoc, eulerOp_mul_noncommProd_D_pow S f i, ← mul_smul_comm, smul_sub, mul_sub]
      congr 1; by_cases hi : i ∈ S <;> simp [hi, Algebra.smul_def]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib]
    congr 1; rw [← Finset.mul_sum, ← map_sum, Finset.sum_ite_mem, Finset.univ_inter]
  rw [gkzEulerOp_def, add_mul, hsum, Algebra.commutes, ← mul_add, ← gkzEulerOp_def]
  congr 1; rw [gkzEulerOp_def]; abel

/-- **GKZ homogeneity shift commutation identity**: over `[CommRing R]`, for every
$l \in \mathrm{relationLattice}\,B$ and $j \in \mathrm{Fin}\,t$,
$E_j(B, \beta)\, \square_l = \square_l (E_j(B, \beta) - w_j(B, l))$. -/
theorem gkzEulerOp_mul_gkzBoxOp (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (j : Fin t)
    {l : Fin s → ℤ} (hl : l ∈ relationLattice B) :
    gkzEulerOp B β j * gkzBoxOp R l =
      gkzBoxOp R l *
        (gkzEulerOp B β j - algebraMap R (WeylAlgebra R (Fin s)) (gkzBoxWeight B l j : R)) := by
  have hneg_w :
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ l i < 0),
          (B j i : R) * ((-l i).toNat : R)) = (gkzBoxWeight B l j : R) := by
    rw [← gkzBoxWeight_eq_neg_sum hl j]; push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : l i < 0 := (Finset.mem_filter.mp hi).2
    have hnat : ((-l i).toNat : ℤ) = -l i := by omega
    rw [← Int.cast_natCast, hnat, Int.cast_neg]
  have hpos_w :
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < l i),
          (B j i : R) * ((l i).toNat : R)) = (gkzBoxWeight B l j : R) := by
    rw [gkzBoxWeight_def]; push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hgt : 0 < l i := (Finset.mem_filter.mp hi).2
    have hnat : ((l i).toNat : ℤ) = l i := by omega
    rw [← Int.cast_natCast, hnat]
  rw [gkzBoxOp_def, mul_sub, sub_mul, gkzEulerOp_mul_noncommProd_D_pow,
    gkzEulerOp_mul_noncommProd_D_pow, hneg_w, hpos_w]

/-- Commutator form of `gkzEulerOp_mul_gkzBoxOp`:
$[E_j(B, \beta), \square_l] = -w_j(B, l) \cdot \square_l$ for $l \in \mathrm{relationLattice}\,B$.
-/
theorem gkzEulerOp_mul_gkzBoxOp_sub (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (j : Fin t)
    {l : Fin s → ℤ} (hl : l ∈ relationLattice B) :
    gkzEulerOp B β j * gkzBoxOp R l - gkzBoxOp R l * gkzEulerOp B β j =
      -(gkzBoxWeight B l j : R) • gkzBoxOp R l := by
  rw [gkzEulerOp_mul_gkzBoxOp B β j hl, mul_sub, sub_sub_cancel_left, ← Algebra.commutes,
    ← Algebra.smul_def, neg_smul]

/-- Exact commutativity criterion: for $l \in \mathrm{relationLattice}\,B$, `gkzEulerOp B β j`
commutes with `gkzBoxOp R l` whenever `(gkzBoxWeight B l j : R) = 0`. -/
theorem commute_gkzEulerOp_gkzBoxOp_of_weight_eq_zero (B : Matrix (Fin t) (Fin s) ℤ)
    (β : Fin t → R) (j : Fin t) {l : Fin s → ℤ} (hl : l ∈ relationLattice B)
    (hw : (gkzBoxWeight B l j : R) = 0) :
    Commute (gkzEulerOp B β j) (gkzBoxOp R l) := by
  change gkzEulerOp B β j * gkzBoxOp R l = gkzBoxOp R l * gkzEulerOp B β j
  rw [gkzEulerOp_mul_gkzBoxOp B β j hl, hw, map_zero, sub_zero]

variable (R) in
/-- Over `[CommRing R]`, the left GKZ ideal $H_B(\beta) \le W_{\mathrm{Fin}\,s}(R)$ generated by
all `gkzBoxOp R l` ($l \in \mathrm{relationLattice}\,B$) and `gkzEulerOp B β j`. -/
@[expose]
def gkzIdeal (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) :
    Submodule (WeylAlgebra R (Fin s)) (WeylAlgebra R (Fin s)) :=
  Submodule.span (WeylAlgebra R (Fin s))
    ({w : WeylAlgebra R (Fin s) | ∃ l ∈ relationLattice B, gkzBoxOp R l = w} ∪
      Set.range (gkzEulerOp B β))

variable (R) in
/-- Definitional equality for `WeylAlgebra.gkzIdeal`. -/
theorem gkzIdeal_def (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) :
    gkzIdeal R B β =
      Submodule.span (WeylAlgebra R (Fin s))
        ({w : WeylAlgebra R (Fin s) | ∃ l ∈ relationLattice B, gkzBoxOp R l = w} ∪
          Set.range (gkzEulerOp B β)) := rfl

/-- Every box operator `gkzBoxOp R l` ($l \in \mathrm{relationLattice}\,B$) lies in `gkzIdeal`. -/
theorem gkzBoxOp_mem_gkzIdeal {B : Matrix (Fin t) (Fin s) ℤ} {β : Fin t → R}
    {l : Fin s → ℤ} (hl : l ∈ relationLattice B) :
    gkzBoxOp R l ∈ gkzIdeal R B β :=
  Submodule.subset_span (Or.inl ⟨l, hl, rfl⟩)

/-- Every Euler operator `gkzEulerOp B β j` lies in `gkzIdeal R B β`. -/
theorem gkzEulerOp_mem_gkzIdeal (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (j : Fin t) :
    gkzEulerOp B β j ∈ gkzIdeal R B β :=
  Submodule.subset_span (Or.inr ⟨j, rfl⟩)

/-- Over `[CommRing R]`, when every relation vector in `relationLattice B` has coordinate sum zero
(the homogeneous case, e.g. `B = extMatrix A`), `signInvolutionAlgEquiv` preserves `gkzIdeal R B β`.
-/
theorem signInvolutionAlgEquiv_mem_gkzIdeal_of_sum_eq_zero {B : Matrix (Fin t) (Fin s) ℤ}
    {β : Fin t → R} (hsum : ∀ l ∈ relationLattice B, ∑ i : Fin s, l i = 0)
    {w : WeylAlgebra R (Fin s)} (hw : w ∈ gkzIdeal R B β) :
    signInvolutionAlgEquiv R (Fin s) w ∈ gkzIdeal R B β := by
  refine Submodule.span_induction (p := fun u _ ↦ signInvolutionAlgEquiv R (Fin s) u ∈
    gkzIdeal R B β) ?_ ?_ ?_ ?_ hw
  · rintro u (⟨l, hl, rfl⟩ | ⟨j, rfl⟩)
    · rw [signInvolutionAlgEquiv_gkzBoxOp_of_sum_eq_zero (hsum l hl), Algebra.smul_def]
      exact Submodule.smul_mem _ _ (gkzBoxOp_mem_gkzIdeal hl)
    · rw [signInvolutionAlgEquiv_gkzEulerOp]
      exact gkzEulerOp_mem_gkzIdeal B β j
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ hx

variable (R) in
/-- Over `[CommRing R]`, the $A$-hypergeometric (GKZ) left `WeylAlgebra`-module
$M_B(\beta) := W_{\mathrm{Fin}\,s}(R) / H_B(\beta)$. -/
abbrev GKZModule (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) : Type _ :=
  WeylAlgebra R (Fin s) ⧸ gkzIdeal R B β

namespace GKZModule

/-- Universal property of `GKZModule R B β`: any `m : M` annihilated by all `gkzBoxOp R l`
($l \in \mathrm{relationLattice}\,B$) and `gkzEulerOp B β j` induces a unique
`WeylAlgebra R (Fin s)`-linear map `GKZModule R B β →ₗ[WeylAlgebra R (Fin s)] M` sending
`(gkzIdeal R B β).mkQ 1` to `m`. -/
def lift {M : Type*} [AddCommGroup M] [Module (WeylAlgebra R (Fin s)) M]
    (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (m : M)
    (hbox : ∀ l ∈ relationLattice B, gkzBoxOp R l • m = 0)
    (heuler : ∀ j : Fin t, gkzEulerOp B β j • m = 0) :
    GKZModule R B β →ₗ[WeylAlgebra R (Fin s)] M :=
  Submodule.liftQ (gkzIdeal R B β) (LinearMap.toSpanSingleton (WeylAlgebra R (Fin s)) M m) <| by
    rw [gkzIdeal_def, Submodule.span_le]
    rintro w (⟨l, hl, rfl⟩ | ⟨j, rfl⟩)
    · simpa [LinearMap.mem_ker] using hbox l hl
    · simpa [LinearMap.mem_ker] using heuler j

@[grind =]
theorem lift_mkQ {M : Type*} [AddCommGroup M] [Module (WeylAlgebra R (Fin s)) M]
    (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (m : M)
    (hbox : ∀ l ∈ relationLattice B, gkzBoxOp R l • m = 0)
    (heuler : ∀ j : Fin t, gkzEulerOp B β j • m = 0) (w : WeylAlgebra R (Fin s)) :
    lift B β m hbox heuler ((gkzIdeal R B β).mkQ w) = w • m := by rfl

@[grind =]
theorem lift_mkQ_one {M : Type*} [AddCommGroup M] [Module (WeylAlgebra R (Fin s)) M]
    (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) (m : M)
    (hbox : ∀ l ∈ relationLattice B, gkzBoxOp R l • m = 0)
    (heuler : ∀ j : Fin t, gkzEulerOp B β j • m = 0) :
    lift B β m hbox heuler ((gkzIdeal R B β).mkQ 1) = m := by rw [lift_mkQ, one_smul]

/-- Extensionality for left `WeylAlgebra R (Fin s)`-linear maps out of `GKZModule R B β`. -/
@[ext]
theorem hom_ext {M : Type*} [AddCommGroup M] [Module (WeylAlgebra R (Fin s)) M]
    {B : Matrix (Fin t) (Fin s) ℤ} {β : Fin t → R}
    {f g : GKZModule R B β →ₗ[WeylAlgebra R (Fin s)] M}
    (h : f ((gkzIdeal R B β).mkQ 1) = g ((gkzIdeal R B β).mkQ 1)) : f = g := by
  apply Submodule.linearMap_qext (gkzIdeal R B β)
  apply LinearMap.ext; intro w
  calc f ((gkzIdeal R B β).mkQ w)
      = w • f ((gkzIdeal R B β).mkQ 1) := by rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    _ = g ((gkzIdeal R B β).mkQ w) := by rw [h, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

/-- Canonical equivalence characterizing left `WeylAlgebra R (Fin s)`-linear maps out of
`GKZModule R B β` as elements of `M` annihilated by all box and Euler operators. -/
def liftEquiv {M : Type*} [AddCommGroup M] [Module (WeylAlgebra R (Fin s)) M]
    (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R) :
    {m : M // (∀ l ∈ relationLattice B, gkzBoxOp R l • m = 0) ∧
        (∀ j : Fin t, gkzEulerOp B β j • m = 0)} ≃
      (GKZModule R B β →ₗ[WeylAlgebra R (Fin s)] M) where
  toFun m := lift B β m.val m.property.1 m.property.2
  invFun f :=
    ⟨f ((gkzIdeal R B β).mkQ 1),
      ⟨fun l hl ↦ by
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).mpr (gkzBoxOp_mem_gkzIdeal hl), map_zero],
      fun j ↦ by
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).mpr (gkzEulerOp_mem_gkzIdeal B β j), map_zero]⟩⟩
  left_inv m := Subtype.ext (lift_mkQ_one B β m.val m.property.1 m.property.2)
  right_inv f := hom_ext (lift_mkQ_one B β _ _ _)

@[simp, grind =]
theorem liftEquiv_apply {M : Type*} [AddCommGroup M] [Module (WeylAlgebra R (Fin s)) M]
    (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R)
    (m : {m : M // (∀ l ∈ relationLattice B, gkzBoxOp R l • m = 0) ∧
      (∀ j : Fin t, gkzEulerOp B β j • m = 0)}) :
    liftEquiv B β m = lift B β m.val m.property.1 m.property.2 := by rfl

@[simp, grind =]
theorem liftEquiv_symm_apply {M : Type*} [AddCommGroup M] [Module (WeylAlgebra R (Fin s)) M]
    (B : Matrix (Fin t) (Fin s) ℤ) (β : Fin t → R)
    (f : GKZModule R B β →ₗ[WeylAlgebra R (Fin s)] M) :
    ((liftEquiv B β).symm f : M) = f ((gkzIdeal R B β).mkQ 1) := by rfl

end GKZModule

end GKZOperators

end GKZSystems

/-! ### Extended homogenized matrix and relation-lattice equivalence -/

section ExtendedMatrix

/-- The homogenized extended matrix $\widehat{A} \in M_{(n+1) \times (m+1)}(\mathbb{Z})$ of
$A \in M_{n \times m}(\mathbb{Z})$, with top row $(1, \dots, 1)$, leading column
$(1, 0, \dots, 0)^T$, and lower-right block $A$. -/
@[expose]
def extMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun j i ↦ Fin.cases 1 (fun j' ↦ Fin.cases 0 (fun i' ↦ A j' i') i) j

/-- Definitional equality for `WeylAlgebra.extMatrix`. -/
theorem extMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    extMatrix A =
      Matrix.of fun j i ↦ Fin.cases 1 (fun j' ↦ Fin.cases 0 (fun i' ↦ A j' i') i) j := rfl

@[simp, grind =]
theorem extMatrix_zero_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (i : Fin (m + 1)) :
    extMatrix A 0 i = 1 := rfl

@[simp, grind =]
theorem extMatrix_succ_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (j : Fin n) :
    extMatrix A j.succ 0 = 0 := rfl

@[simp, grind =]
theorem extMatrix_succ_succ {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (j : Fin n) (i : Fin m) :
    extMatrix A j.succ i.succ = A j i := rfl

/-- Every relation vector in `relationLattice (extMatrix A)` has coordinate sum zero. -/
theorem sum_eq_zero_of_mem_relationLattice_extMatrix {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {l : Fin (m + 1) → ℤ} (hl : l ∈ relationLattice (extMatrix A)) :
    ∑ i : Fin (m + 1), l i = 0 := by
  simpa only [extMatrix_zero_apply, one_mul] using hl 0

/-- Canonical additive group isomorphism `relationLattice A ≃+ relationLattice (extMatrix A)`
sending $l \mapsto (-\sum_i l_i, l_0, \dots, l_{m-1})$. -/
def extRelationEquiv {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    relationLattice A ≃+ relationLattice (extMatrix A) where
  toFun l :=
    ⟨Fin.cons (-∑ i : Fin m, (l : Fin m → ℤ) i) (l : Fin m → ℤ), fun j ↦
      Fin.cases (by simp [Fin.sum_univ_succ])
        (fun j' ↦ by simpa [Fin.sum_univ_succ] using l.property j') j⟩
  invFun l :=
    ⟨Fin.tail (l : Fin (m + 1) → ℤ), fun j' ↦ by
      simpa [Fin.sum_univ_succ, Fin.tail] using l.property j'.succ⟩
  left_inv l := by ext i; simp [Fin.tail]
  right_inv l := by
    ext i
    refine Fin.cases ?_ (fun i' ↦ by simp [Fin.tail]) i
    have h0 : (l : Fin (m + 1) → ℤ) 0 + ∑ k : Fin m, (l : Fin (m + 1) → ℤ) k.succ = 0 := by
      simpa [Fin.sum_univ_succ] using sum_eq_zero_of_mem_relationLattice_extMatrix l.property
    simp only [Fin.cons_zero, Fin.tail]; omega
  map_add' l₁ l₂ := by
    ext i
    refine Fin.cases ?_ (fun i' ↦ by simp) i
    simp only [AddSubgroup.coe_add, Pi.add_apply, Fin.cons_zero, Finset.sum_add_distrib]; abel

@[simp, grind =]
theorem coe_extRelationEquiv_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (l : relationLattice A) :
    (extRelationEquiv A l : Fin (m + 1) → ℤ) =
      Fin.cons (-∑ i : Fin m, (l : Fin m → ℤ) i) (l : Fin m → ℤ) := by rfl

@[simp, grind =]
theorem coe_extRelationEquiv_symm_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (l : relationLattice (extMatrix A)) :
    ((extRelationEquiv A).symm l : Fin m → ℤ) = Fin.tail (l : Fin (m + 1) → ℤ) := by rfl

end ExtendedMatrix

/-! ### Polynomial Weyl module and nontriviality / sharpness witnesses -/

section PolynomialModuleAndWitnesses

section PolynomialModule

variable (k σ : Type*) [CommSemiring k]

/-- Canonical left `WeylAlgebra k σ`-module structure on `MvPolynomial σ k` induced by
`WeylAlgebra.toPolynomialEndAlgHom k σ`. -/
noncomputable instance instModuleMvPolynomialOfEnd : Module (WeylAlgebra k σ) (MvPolynomial σ k) :=
  Module.compHom (MvPolynomial σ k) (toPolynomialEndAlgHom k σ).toRingHom

/-- Scalar tower compatibility between `k`, `WeylAlgebra k σ`, and `MvPolynomial σ k`. -/
noncomputable instance instIsScalarTowerMvPolynomialOfEnd :
    IsScalarTower k (WeylAlgebra k σ) (MvPolynomial σ k) where
  smul_assoc r w p := by
    change toPolynomialEndAlgHom k σ (r • w) p = r • toPolynomialEndAlgHom k σ w p
    rw [map_smul, LinearMap.smul_apply]

variable {k σ}

/-- Evaluation formula for the canonical `WeylAlgebra k σ`-action on `MvPolynomial σ k`. -/
theorem smul_mvPolynomial_def (w : WeylAlgebra k σ) (p : MvPolynomial σ k) :
    w • p = toPolynomialEndAlgHom k σ w p := rfl

@[simp, grind =]
theorem X_smul_mvPolynomial_eq (i : σ) (p : MvPolynomial σ k) :
    X k i • p = MvPolynomial.X i * p := by
  rw [smul_mvPolynomial_def, toPolynomialEndAlgHom_X, MvPolynomial.weylMulX_apply]

@[simp, grind =]
theorem D_smul_mvPolynomial_eq (i : σ) (p : MvPolynomial σ k) :
    D k i • p = MvPolynomial.pderiv i p := by
  rw [smul_mvPolynomial_def, toPolynomialEndAlgHom_D, MvPolynomial.weylPderiv_apply]

@[simp, grind =]
theorem eulerOp_smul_mvPolynomial (i : σ) (p : MvPolynomial σ k) :
    eulerOp k i • p = MvPolynomial.X i * MvPolynomial.pderiv i p := by
  rw [smul_mvPolynomial_def, toPolynomialEndAlgHom_eulerOp, mul_apply_eq_comp,
    MvPolynomial.weylPderiv_apply, MvPolynomial.weylMulX_apply]

@[grind =]
theorem algebraMap_smul_mvPolynomial (r : k) (p : MvPolynomial σ k) :
    algebraMap k (WeylAlgebra k σ) r • p = r • p := by
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

/-- Over any commutative semiring `k`, `eulerOp k i` acts diagonally on monomials of
`MvPolynomial σ k`, scaling the $\alpha$-coefficient by $\alpha(i)$. -/
theorem coeff_eulerOp_smul_mvPolynomial (i : σ) (p : MvPolynomial σ k) (α : σ →₀ ℕ) :
    (eulerOp k i • p).coeff α = (α i : k) * p.coeff α := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [eulerOp_smul_mvPolynomial, MvPolynomial.pderiv_monomial]
    by_cases hβ : β i = 0
    · rw [hβ, Nat.cast_zero, mul_zero, map_zero, mul_zero, AddMonoidAlgebra.coeff_zero,
        zero_apply, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h; simp [hβ]
      · simp
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hadd : Finsupp.single i 1 + (β - Finsupp.single i 1) = β := by
        ext j; by_cases hj : j = i
        · subst hj; have hpos : 1 ≤ β j := Nat.pos_of_ne_zero hβ
          simp only [add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]; omega
        · rw [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj,
            zero_add, tsub_zero]
      rw [hadd]; split_ifs with h
      · subst h; ring
      · simp
  | add p q hp hq =>
    rw [smul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, hp, hq, mul_add]

end PolynomialModule

/-- The $1 \times 1$ unit integer matrix `[1]` for GKZ nontriviality and sharpness witnesses. -/
@[expose]
def unitOneMatrix : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1

/-- Definitional equality for `WeylAlgebra.unitOneMatrix`. -/
theorem unitOneMatrix_def :
    unitOneMatrix = Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℤ)) := rfl

@[simp, grind =]
theorem unitOneMatrix_apply (j i : Fin 1) : unitOneMatrix j i = 1 := rfl

/-- The relation lattice of the $1 \times 1$ unit matrix is trivial. -/
theorem relationLattice_unitOneMatrix : relationLattice unitOneMatrix = ⊥ := by
  ext l
  simp only [mem_relationLattice_iff, unitOneMatrix_apply, one_mul, Fin.sum_univ_one,
    AddSubgroup.mem_bot, funext_iff, Pi.zero_apply, Fin.forall_fin_one]

/-- Positive nontriviality witness: over $\mathbb{Q}$, for $B = [1]$ and $\beta = 0$,
`GKZModule ℚ unitOneMatrix 0` is nontrivial, witnessed by $1 \in \mathbb{Q}[X_0]$. -/
theorem nontrivial_gkzModule_unit_zero : Nontrivial (GKZModule ℚ unitOneMatrix 0) := by
  let f : GKZModule ℚ unitOneMatrix 0 →ₗ[WeylAlgebra ℚ (Fin 1)] MvPolynomial (Fin 1) ℚ :=
    GKZModule.lift unitOneMatrix 0 (1 : MvPolynomial (Fin 1) ℚ)
      (fun l hl ↦ by
        rw [relationLattice_unitOneMatrix, AddSubgroup.mem_bot] at hl
        rw [hl, gkzBoxOp_zero, zero_smul])
      (fun j ↦ by fin_cases j; simp [gkzEulerOp_def])
  refine ⟨⟨(gkzIdeal ℚ unitOneMatrix 0).mkQ 1, 0, fun h ↦ ?_⟩⟩
  have h1 : f ((gkzIdeal ℚ unitOneMatrix 0).mkQ 1) = f 0 := congrArg f h
  simp only [f, GKZModule.lift_mkQ_one, map_zero] at h1
  exact one_ne_zero h1

/-- Sharp parameter-dependence witness: over $\mathbb{Q}$, for $B = [1]$ and $\beta = (1)$, every
left `WeylAlgebra`-linear map `GKZModule ℚ unitOneMatrix (fun _ ↦ 1) →ₗ[...] MvPolynomial (Fin 1) ℚ`
is identically zero. -/
theorem eq_zero_of_gkzModule_unit_one_hom
    (f : GKZModule ℚ unitOneMatrix (fun _ ↦ 1) →ₗ[WeylAlgebra ℚ (Fin 1)]
      MvPolynomial (Fin 1) ℚ) : f = 0 := by
  apply GKZModule.hom_ext
  simp only [LinearMap.zero_apply]
  have heul : gkzEulerOp unitOneMatrix (fun _ : Fin 1 ↦ (1 : ℚ)) 0 •
      f ((gkzIdeal ℚ unitOneMatrix (fun _ ↦ 1)).mkQ 1) = 0 := by
    simpa [GKZModule.liftEquiv_symm_apply] using
      ((GKZModule.liftEquiv unitOneMatrix (fun _ ↦ 1)).symm f).property.2 0
  ext α
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 1) ℚ ↦ p.coeff α) heul
  simp only [gkzEulerOp_def, Fin.sum_univ_one, unitOneMatrix_apply, Int.cast_one, one_smul,
    add_smul, algebraMap_smul_mvPolynomial, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
    add_apply, zero_apply, coeff_eulerOp_smul_mvPolynomial] at hcoeff
  have hfac : ((α 0 : ℚ) + 1) *
      (f ((gkzIdeal ℚ unitOneMatrix (fun _ ↦ 1)).mkQ 1)).coeff α = 0 := by linarith
  have hne : (α 0 : ℚ) + 1 ≠ 0 := by positivity
  simpa [AddMonoidAlgebra.coeff_zero] using (mul_eq_zero.mp hfac).resolve_left hne

/-- Over $\mathbb{Q}$ with $B = [1]$ and $\beta = (1)$, no left `WeylAlgebra`-linear map from
`GKZModule ℚ unitOneMatrix (fun _ ↦ 1)` to `MvPolynomial (Fin 1) ℚ` sends `mkQ 1` to a nonzero
constant polynomial. -/
theorem not_exists_gkzModule_unit_one_hom_const {c : ℚ} (hc : c ≠ 0) :
    ¬ ∃ f : GKZModule ℚ unitOneMatrix (fun _ ↦ 1) →ₗ[WeylAlgebra ℚ (Fin 1)]
        MvPolynomial (Fin 1) ℚ,
      f ((gkzIdeal ℚ unitOneMatrix (fun _ ↦ 1)).mkQ 1) = MvPolynomial.C c := by
  rintro ⟨f, hf⟩
  rw [eq_zero_of_gkzModule_unit_one_hom f, LinearMap.zero_apply, ← map_zero MvPolynomial.C] at hf
  exact hc (MvPolynomial.C_injective _ _ hf.symm)

/-- Sharpness witness for `gkzEulerOp_mul_gkzBoxOp`: for $B = [1, 1]$ over $\mathbb{Q}$,
$l = (1, -1) \in \mathrm{relationLattice}\,B$ yet `gkzEulerOp B 0 0` does not commute with
`gkzBoxOp ℚ l` because `gkzBoxWeight B l 0 = 1 ≠ 0`. -/
theorem not_commute_gkzEulerOp_gkzBoxOp :
    let B : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
    let l : Fin 2 → ℤ := ![1, -1]
    l ∈ relationLattice B ∧ ¬ Commute (gkzEulerOp B (0 : Fin 1 → ℚ) 0) (gkzBoxOp ℚ l) := by
  let B : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
  let l : Fin 2 → ℤ := ![1, -1]
  have hl : l ∈ relationLattice B := fun j ↦ by fin_cases j; simp [B, l, Fin.sum_univ_two]
  refine ⟨hl, fun hcomm ↦ ?_⟩
  have hsub := gkzEulerOp_mul_gkzBoxOp_sub B (0 : Fin 1 → ℚ) 0 hl
  rw [hcomm.eq, sub_self] at hsub
  have hpos_f : Finset.univ.filter (fun i : Fin 2 ↦ 0 < l i) = {0} := by
    ext i; fin_cases i <;> simp [l]
  have hneg_f : Finset.univ.filter (fun i : Fin 2 ↦ l i < 0) = {1} := by
    ext i; fin_cases i <;> simp [l]
  have hw : gkzBoxWeight B l 0 = 1 := by
    rw [gkzBoxWeight_def, hpos_f, Finset.sum_singleton]; simp [B, l]
  rw [hw, Int.cast_one, neg_smul, one_smul] at hsub
  have heval := congrArg (fun w : WeylAlgebra ℚ (Fin 2) ↦ w • (MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℚ)) (neg_eq_zero.mp hsub.symm)
  have hbox_eq : gkzBoxOp ℚ l = D ℚ (1 : Fin 2) - D ℚ (0 : Fin 2) := by
    rw [gkzBoxOp_def, Finset.noncommProd_congr hneg_f (f := fun i : Fin 2 ↦ D ℚ i ^ (-l i).toNat)
      (g := fun i : Fin 2 ↦ D ℚ i ^ (-l i).toNat) (fun _ _ ↦ rfl) _,
      Finset.noncommProd_congr hpos_f (f := fun i : Fin 2 ↦ D ℚ i ^ (l i).toNat)
      (g := fun i : Fin 2 ↦ D ℚ i ^ (l i).toNat) (fun _ _ ↦ rfl) _,
      Finset.noncommProd_singleton, Finset.noncommProd_singleton]
    simp [l]
  rw [hbox_eq, sub_smul, D_smul_mvPolynomial_eq, D_smul_mvPolynomial_eq, zero_smul,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    sub_zero] at heval
  exact one_ne_zero heval

/-- Nontrivial witness for `relationLattice`: on $B = [1, 1] \in M_{1 \times 2}(\mathbb{Z})$,
$(1, -1)$ belongs to `relationLattice B` whereas $(1, 0)$ does not. -/
theorem exists_mem_and_notMem_relationLattice :
    let B : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
    (![1, -1] : Fin 2 → ℤ) ∈ relationLattice B ∧
      (![1, 0] : Fin 2 → ℤ) ∉ relationLattice B := by
  refine ⟨fun j ↦ by fin_cases j; simp [Fin.sum_univ_two], fun h ↦ ?_⟩
  have h0 := h 0; simp [Fin.sum_univ_two] at h0

end PolynomialModuleAndWitnesses

end WeylAlgebra
