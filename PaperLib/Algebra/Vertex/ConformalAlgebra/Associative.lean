module

public import PaperLib.Algebra.Vertex.ConformalAlgebra.OperatorEval
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Associative and Commutative Conformal Algebras and Shifted Associativity Identities

This module builds bivariate operator specialization (`eval2Spec`), pure-spectral trilinear
extension (`lift_pure3`), and the theory of associative and commutative conformal algebras on
top of `PaperLib.Algebra.Vertex.ConformalAlgebra.OperatorEval`, establishing the D'Andrea--Kac
shifted associativity identities and Kolesnikov--Nesterenko left-commutativity.

## Main declarations

- `ConformalAlgebra.lam₂` (`lam₂_def`), `ConformalAlgebra.mu₂` (`mu₂_def`),
  `ConformalAlgebra.partial₂` (`partial₂_def`), `ConformalAlgebra.lam₃` (`lam₃_def`),
  `ConformalAlgebra.mu₃` (`mu₃_def`), `ConformalAlgebra.gam₃` (`gam₃_def`),
  `ConformalAlgebra.partial₃` (`partial₃_def`): canonical `2`- and `3`-parameter spectral and
  translation operators.
- `ConformalAlgebra.eval2Spec`, `ConformalAlgebra.eval2Spec_evalAt_right`,
  `ConformalAlgebra.eval2Spec_evalAt_left`, `ConformalAlgebra.lift_pure3`: bivariate operator
  specialization and pure-spectral multilinear extension.
- `ConformalAlgebra.IsMixedAssociative`, `ConformalAlgebra.ConformalProd.IsAssociative`,
  `ConformalAlgebra.ConformalProd.IsCommutative`,
  `ConformalAlgebra.ConformalProd.IsCommAssociative`,
  `ConformalAlgebra.assoc_neg_partial_right`, `ConformalAlgebra.assoc_neg_partial_left`,
  `ConformalAlgebra.assoc_neg_partial_both`,
  `ConformalAlgebra.ConformalProd.IsCommAssociative.left_comm`: associative and commutative
  conformal algebras, D'Andrea--Kac shifted associativity identities, and left-commutativity.

## References

* Lamei Yuan, Hao Fang, *On transposed Poisson conformal algebras*, arXiv:2603.14735 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace ConformalAlgebra

/-! ### 1. Standard `2`- and `3`-Parameter Operators and Bivariate Specialization -/

/-- First spectral indeterminate `λ` in `2`-parameter conformal space `Fin 2`. -/
def lam₂ (R : Type*) [CommRing R] : (MvPolynomial (Fin 2) R)[X] := C (MvPolynomial.X 0)

/-- Second spectral indeterminate `μ` in `2`-parameter conformal space `Fin 2`. -/
def mu₂ (R : Type*) [CommRing R] : (MvPolynomial (Fin 2) R)[X] := C (MvPolynomial.X 1)

/-- Translation indeterminate `∂` in `2`-parameter conformal space `Fin 2`. -/
def partial₂ (R : Type*) [CommRing R] : (MvPolynomial (Fin 2) R)[X] := Polynomial.X

/-- First spectral indeterminate `λ` in `3`-parameter conformal space `Fin 3`. -/
def lam₃ (R : Type*) [CommRing R] : (MvPolynomial (Fin 3) R)[X] := C (MvPolynomial.X 0)

/-- Second spectral indeterminate `μ` in `3`-parameter conformal space `Fin 3`. -/
def mu₃ (R : Type*) [CommRing R] : (MvPolynomial (Fin 3) R)[X] := C (MvPolynomial.X 1)

/-- Third spectral indeterminate `γ` in `3`-parameter conformal space `Fin 3`. -/
def gam₃ (R : Type*) [CommRing R] : (MvPolynomial (Fin 3) R)[X] := C (MvPolynomial.X 2)

/-- Translation indeterminate `∂` in `3`-parameter conformal space `Fin 3`. -/
def partial₃ (R : Type*) [CommRing R] : (MvPolynomial (Fin 3) R)[X] := Polynomial.X

section StandardOperators

variable {R τ : Type*} [CommRing R]

theorem lam₂_def : lam₂ R = C (MvPolynomial.X 0) := by rfl

theorem mu₂_def : mu₂ R = C (MvPolynomial.X 1) := by rfl

theorem partial₂_def : partial₂ R = Polynomial.X := by rfl

theorem lam₃_def : lam₃ R = C (MvPolynomial.X 0) := by rfl

theorem mu₃_def : mu₃ R = C (MvPolynomial.X 1) := by rfl

theorem gam₃_def : gam₃ R = C (MvPolynomial.X 2) := by rfl

theorem partial₃_def : partial₃ R = Polynomial.X := by rfl

@[simp]
theorem eval₂_C_lam₂ (P : (MvPolynomial (Fin 2) R)[X]) :
    (lam₂ R).eval₂ Polynomial.C P = lam₂ R := by simp [lam₂]

@[simp]
theorem eval₂_C_mu₂ (P : (MvPolynomial (Fin 2) R)[X]) :
    (mu₂ R).eval₂ Polynomial.C P = mu₂ R := by simp [mu₂]

@[simp]
theorem eval₂_C_partial₂ (P : (MvPolynomial (Fin 2) R)[X]) :
    (partial₂ R).eval₂ Polynomial.C P = P := by simp [partial₂]

@[simp]
theorem eval₂_C_lam₃ (P : (MvPolynomial (Fin 3) R)[X]) :
    (lam₃ R).eval₂ Polynomial.C P = lam₃ R := by simp [lam₃]

@[simp]
theorem eval₂_C_mu₃ (P : (MvPolynomial (Fin 3) R)[X]) :
    (mu₃ R).eval₂ Polynomial.C P = mu₃ R := by simp [mu₃]

@[simp]
theorem eval₂_C_gam₃ (P : (MvPolynomial (Fin 3) R)[X]) :
    (gam₃ R).eval₂ Polynomial.C P = gam₃ R := by simp [gam₃]

@[simp]
theorem eval₂_C_partial₃ (P : (MvPolynomial (Fin 3) R)[X]) :
    (partial₃ R).eval₂ Polynomial.C P = P := by simp [partial₃]

@[simp]
theorem map_lam₂ (φ : MvPolynomial (Fin 2) R →+* MvPolynomial τ R) :
    (lam₂ R).map φ = C (φ (MvPolynomial.X 0)) := by simp [lam₂]

@[simp]
theorem map_mu₂ (φ : MvPolynomial (Fin 2) R →+* MvPolynomial τ R) :
    (mu₂ R).map φ = C (φ (MvPolynomial.X 1)) := by simp [mu₂]

@[simp]
theorem map_partial₂ (φ : MvPolynomial (Fin 2) R →+* MvPolynomial τ R) :
    (partial₂ R).map φ = Polynomial.X := by simp [partial₂]

@[simp]
theorem map_lam₃ (φ : MvPolynomial (Fin 3) R →+* MvPolynomial τ R) :
    (lam₃ R).map φ = C (φ (MvPolynomial.X 0)) := by simp [lam₃]

@[simp]
theorem map_mu₃ (φ : MvPolynomial (Fin 3) R →+* MvPolynomial τ R) :
    (mu₃ R).map φ = C (φ (MvPolynomial.X 1)) := by simp [mu₃]

@[simp]
theorem map_gam₃ (φ : MvPolynomial (Fin 3) R →+* MvPolynomial τ R) :
    (gam₃ R).map φ = C (φ (MvPolynomial.X 2)) := by simp [gam₃]

@[simp]
theorem map_partial₃ (φ : MvPolynomial (Fin 3) R →+* MvPolynomial τ R) :
    (partial₃ R).map φ = Polynomial.X := by simp [partial₃]

end StandardOperators

section BivariateSpec

variable {R σ A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- Bivariate operator specialization sending `(λ, μ)` in `ConformalSpace R (Fin 2) A` to arbitrary
commuting operators `(P, Q)` in `(MvPolynomial σ R)[X]`. -/
def eval2Spec (P Q : (MvPolynomial σ R)[X]) :
    ConformalSpace R (Fin 2) A →ₗ[R[X]] ConformalSpace R σ A where
  toFun u := u.coeff.sum fun m a ↦
    ConformalSpace.paramEnd (P ^ (m 0) * Q ^ (m 1)) (ConformalSpace.ofVal R σ a)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])
  map_smul' f u := by
    change ((f • u).coeff.sum fun m a ↦
      ConformalSpace.paramEnd (P ^ (m 0) * Q ^ (m 1)) (ConformalSpace.ofVal R σ a)) =
      f • (u.coeff.sum fun m a ↦
        ConformalSpace.paramEnd (P ^ (m 0) * Q ^ (m 1)) (ConformalSpace.ofVal R σ a))
    rw [ConformalSpace.coeff_smul_poly, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun _ _ ↦ ?_
    rw [← LinearMap.map_smul, ← LinearMap.map_smul]

@[simp, grind =]
theorem eval2Spec_single (P Q : (MvPolynomial σ R)[X]) (m : Fin 2 →₀ ℕ) (a : A) :
    eval2Spec P Q (ConformalSpace.single R m a) =
      ConformalSpace.paramEnd (P ^ (m 0) * Q ^ (m 1)) (ConformalSpace.ofVal R σ a) := by
  simp [eval2Spec]

private lemma fin2_monomial_eval (P Q : (MvPolynomial σ R)[X]) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.aeval ![P, Q]) (MvPolynomial.monomial m (1 : R)) = P ^ (m 0) * Q ^ (m 1) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_of_support_subset _
    (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
  rfl

theorem eval2Spec_specSMul (P Q : (MvPolynomial σ R)[X]) (s : MvPolynomial (Fin 2) R)
    (u : ConformalSpace R (Fin 2) A) :
    eval2Spec P Q (ConformalSpace.specSMul s u) =
      ConformalSpace.paramEnd (MvPolynomial.aeval ![P, Q] s) (eval2Spec P Q u) := by
  induction s using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [ConformalSpace.specSMul_add, map_add, LinearMap.add_apply]
    rw [hp, hq]
  | monomial m₁ r =>
    induction u using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m₂ a =>
      rw [ConformalSpace.specSMul_monomial_single, eval2Spec_single, eval2Spec_single,
        ConformalSpace.ofVal_smul_base, LinearMap.map_smul_of_tower]
      have hmr : MvPolynomial.monomial m₁ r = MvPolynomial.C r * MvPolynomial.monomial m₁ 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hmr, map_mul (MvPolynomial.aeval ![P, Q]), MvPolynomial.aeval_C,
        Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, fin2_monomial_eval,
        map_mul ConformalSpace.paramEnd (C (MvPolynomial.C r)), mul_apply_eq_comp,
        ConformalSpace.paramEnd_C, ConformalSpace.specSMul_C]
      congr 1
      rw [← mul_apply_eq_comp, ← map_mul]
      congr 1
      simp only [add_apply, pow_add]
      ring_nf

/-- Specializing `a ∘_λ (b *_μ c)` along `eval2Spec P Q` yields `a ∘_P (b *_{Q'} c)` whenever
`Q'.eval₂ C (∂ + P) = Q`. -/
theorem eval2Spec_evalAt_right (c₁ c₂ : ConformalProd R A)
    {P Q Q' : (MvPolynomial σ R)[X]} (hQ : Q'.eval₂ Polynomial.C (Polynomial.X + P) = Q)
    (a b c : A) :
    eval2Spec P Q
      (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c))) =
      c₁.evalAt P (ConformalSpace.ofVal R σ a)
        (c₂.evalAt Q' (ConformalSpace.ofVal R σ b) (ConformalSpace.ofVal R σ c)) := by
  rw [c₂.evalAt_ofVal, c₂.evalAt_ofVal]
  induction c₂ b c using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [hx, hy]
  | single n q =>
    rw [evalPolyModuleAt_single, evalPolyModuleAt_single, mu₂, ← Polynomial.C_pow,
      ConformalSpace.paramEnd_C, c₁.evalAt_specSMul_right, eval2Spec_specSMul,
      c₁.evalAt_paramEnd_right, Polynomial.eval₂_pow, hQ]
    have hev : MvPolynomial.aeval ![P, Q] ((MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ n) =
        Q ^ n := by
      simp
    rw [hev, c₁.evalAt_ofVal, c₁.evalAt_ofVal]
    congr 1
    induction c₁ a q using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m r =>
      rw [evalPolyModuleAt_single, evalPolyModuleAt_single, lam₂, ← Polynomial.C_pow,
        ConformalSpace.paramEnd_C, eval2Spec_specSMul]
      have hev0 : MvPolynomial.aeval ![P, Q] ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ m) =
          P ^ m := by
        simp
      rw [hev0]
      simp [ConformalSpace.ofVal_def]

/-- Specializing `(a ∘_λ b) *_{λ + μ} c` along `eval2Spec P Q` yields `(a ∘_{P'} b) *_{P + Q} c`
whenever `P'.eval₂ C (-P - Q) = P`. -/
theorem eval2Spec_evalAt_left (c₁ c₂ : ConformalProd R A)
    {P P' Q : (MvPolynomial σ R)[X]} (hP : P'.eval₂ Polynomial.C (-(P + Q)) = P)
    (a b c : A) :
    eval2Spec P Q
      (c₂.evalAt (lam₂ R + mu₂ R)
        (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) b))
        (ConformalSpace.ofVal R (Fin 2) c)) =
      c₂.evalAt (P + Q)
        (c₁.evalAt P' (ConformalSpace.ofVal R σ a) (ConformalSpace.ofVal R σ b))
        (ConformalSpace.ofVal R σ c) := by
  rw [c₁.evalAt_ofVal, c₁.evalAt_ofVal]
  induction c₁ a b using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  | single m p =>
    rw [evalPolyModuleAt_single, evalPolyModuleAt_single, lam₂, ← Polynomial.C_pow,
      ConformalSpace.paramEnd_C, c₂.evalAt_specSMul_left, eval2Spec_specSMul,
      c₂.evalAt_paramEnd_left, Polynomial.eval₂_pow, hP]
    have hev : MvPolynomial.aeval ![P, Q] ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ m) =
        P ^ m := by
      simp
    rw [hev, c₂.evalAt_ofVal, c₂.evalAt_ofVal]
    congr 1
    induction c₂ p c using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single n r =>
      rw [evalPolyModuleAt_single, evalPolyModuleAt_single, mu₂, ← Polynomial.C_add,
        ← Polynomial.C_pow, ConformalSpace.paramEnd_C, eval2Spec_specSMul]
      have hev1 : MvPolynomial.aeval ![P, Q]
          (((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R)) ^ n) =
          (P + Q) ^ n := by
        simp
      rw [hev1]
      simp [ConformalSpace.ofVal_def]

/-- Extending any `MvPolynomial σ R`-trilinear identity from `ofVal` elements to arbitrary elements
`u, v, w ∈ ConformalSpace R σ A`. -/
theorem lift_pure3
    {F G : ConformalSpace R σ A → ConformalSpace R σ A → ConformalSpace R σ A →
      ConformalSpace R σ A}
    (hadd₁ : ∀ u₁ u₂ v w, F (u₁ + u₂) v w = F u₁ v w + F u₂ v w)
    (hadd₂ : ∀ u v₁ v₂ w, F u (v₁ + v₂) w = F u v₁ w + F u v₂ w)
    (hadd₃ : ∀ u v w₁ w₂, F u v (w₁ + w₂) = F u v w₁ + F u v w₂)
    (hgadd₁ : ∀ u₁ u₂ v w, G (u₁ + u₂) v w = G u₁ v w + G u₂ v w)
    (hgadd₂ : ∀ u v₁ v₂ w, G u (v₁ + v₂) w = G u v₁ w + G u v₂ w)
    (hgadd₃ : ∀ u v w₁ w₂, G u v (w₁ + w₂) = G u v w₁ + G u v w₂)
    (hzeroF : ∀ u v w, (u = 0 ∨ v = 0 ∨ w = 0) → F u v w = 0)
    (hzeroG : ∀ u v w, (u = 0 ∨ v = 0 ∨ w = 0) → G u v w = 0)
    (hspecF : ∀ s₁ s₂ s₃ u v w,
      F (ConformalSpace.specSMul s₁ u) (ConformalSpace.specSMul s₂ v)
        (ConformalSpace.specSMul s₃ w) =
      ConformalSpace.specSMul (s₁ * s₂ * s₃) (F u v w))
    (hspecG : ∀ s₁ s₂ s₃ u v w,
      G (ConformalSpace.specSMul s₁ u) (ConformalSpace.specSMul s₂ v)
        (ConformalSpace.specSMul s₃ w) =
      ConformalSpace.specSMul (s₁ * s₂ * s₃) (G u v w))
    (hbase : ∀ x y z : A,
      F (ConformalSpace.ofVal R σ x) (ConformalSpace.ofVal R σ y) (ConformalSpace.ofVal R σ z) =
        G (ConformalSpace.ofVal R σ x) (ConformalSpace.ofVal R σ y) (ConformalSpace.ofVal R σ z))
    (u v w : ConformalSpace R σ A) :
    F u v w = G u v w := by
  induction u using ConformalSpace.induction_linear with
  | zero => rw [hzeroF _ _ _ (Or.inl rfl), hzeroG _ _ _ (Or.inl rfl)]
  | add x y hx hy => rw [hadd₁, hgadd₁, hx, hy]
  | single m₁ x₀ =>
    induction v using ConformalSpace.induction_linear with
    | zero => rw [hzeroF _ _ _ (Or.inr (Or.inl rfl)), hzeroG _ _ _ (Or.inr (Or.inl rfl))]
    | add x y hx hy => rw [hadd₂, hgadd₂, hx, hy]
    | single m₂ y₀ =>
      induction w using ConformalSpace.induction_linear with
      | zero =>
        rw [hzeroF _ _ _ (Or.inr (Or.inr rfl)), hzeroG _ _ _ (Or.inr (Or.inr rfl))]
      | add x y hx hy => rw [hadd₃, hgadd₃, hx, hy]
      | single m₃ z₀ =>
        have hs : ∀ m (x : A), ConformalSpace.single R m x =
            ConformalSpace.specSMul (MvPolynomial.monomial m 1) (ConformalSpace.ofVal R σ x) := by
          intro m x
          rw [ConformalSpace.ofVal_def, ConformalSpace.specSMul_monomial_single, add_zero,
            one_smul]
        rw [hs m₁ x₀, hs m₂ y₀, hs m₃ z₀, hspecF, hspecG, hbase]

end BivariateSpec

/-! ### 2. Associative and Commutative Conformal Algebras and D'Andrea--Kac Identities -/

section AssocComm

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- Mixed conformal associativity `x ∘_λ (y *_μ z) = (x ∘_λ y) *_{λ + μ} z` in `A[λ, μ]`. -/
def IsMixedAssociative (c₁ c₂ : ConformalProd R A) : Prop :=
  ∀ x y z : A,
    c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
      (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (ConformalSpace.ofVal R (Fin 2) z)) =
    c₂.evalAt (lam₂ R + mu₂ R)
      (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) y))
      (ConformalSpace.ofVal R (Fin 2) z)

theorem isMixedAssociative_def (c₁ c₂ : ConformalProd R A) :
    IsMixedAssociative c₁ c₂ = ∀ x y z : A,
      c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      c₂.evalAt (lam₂ R + mu₂ R)
        (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) := by rfl

@[simp, grind =]
theorem isMixedAssociative_iff {c₁ c₂ : ConformalProd R A} :
    IsMixedAssociative c₁ c₂ ↔ ∀ x y z : A,
      c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      c₂.evalAt (lam₂ R + mu₂ R)
        (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) := Iff.rfl

/-- Pure-spectral multilinear extension of `IsMixedAssociative` to arbitrary elements of
`ConformalSpace R σ A`. -/
theorem IsMixedAssociative.evalAt_pure {σ : Type*} {c₁ c₂ : ConformalProd R A}
    (h : IsMixedAssociative c₁ c₂) (Φ Ψ : MvPolynomial σ R)
    (u v w : ConformalSpace R σ A) :
    c₁.evalAt (C Φ) u (c₂.evalAt (C Ψ) v w) =
      c₂.evalAt (C (Φ + Ψ)) (c₁.evalAt (C Φ) u v) w := by
  refine lift_pure3
    (F := fun x y z ↦ c₁.evalAt (C Φ) x (c₂.evalAt (C Ψ) y z))
    (G := fun x y z ↦ c₂.evalAt (C (Φ + Ψ)) (c₁.evalAt (C Φ) x y) z)
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul]
      congr 2; ring)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul]
      congr 2; ring)
    (fun x y z ↦ ?_) u v w
  let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial σ R := MvPolynomial.aeval ![Φ, Ψ]
  have hm := congr_arg (ConformalSpace.mapSpec φ) (h x y z)
  rw [ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt] at hm
  simpa [φ, lam₂, mu₂, Polynomial.C_add] using hm

/-- First D'Andrea--Kac shifted associativity identity:
`x ∘_λ (y *_{-∂ - μ} z) = (x ∘_λ y) *_{-∂ - μ} z`. -/
theorem assoc_neg_partial_right {c₁ c₂ : ConformalProd R A} (h : IsMixedAssociative c₁ c₂)
    (x y z : A) :
    c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
      (c₂.evalAt (-partial₂ R - mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (ConformalSpace.ofVal R (Fin 2) z)) =
    c₂.evalAt (-partial₂ R - mu₂ R)
      (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) y))
      (ConformalSpace.ofVal R (Fin 2) z) := by
  have hL := eval2Spec_evalAt_right c₁ c₂
    (P := lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R) (Q' := -partial₂ R - mu₂ R)
    (by simp [partial₂, lam₂, mu₂, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; ring) x y z
  have hR := eval2Spec_evalAt_left c₁ c₂
    (P := lam₂ R) (P' := lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R)
    (by simp [lam₂, Polynomial.eval₂_C]) x y z
  have hsum : lam₂ R + (-partial₂ R - lam₂ R - mu₂ R) = -partial₂ R - mu₂ R := by ring
  rw [← hL, h x y z, hR, hsum]

/-- Second D'Andrea--Kac shifted associativity identity:
`x ∘_{-∂ - λ} (y *_μ z) = (x ∘_{-∂ - μ} y) *_{-∂ + μ - λ} z`. -/
theorem assoc_neg_partial_left {c₁ c₂ : ConformalProd R A} (h : IsMixedAssociative c₁ c₂)
    (x y z : A) :
    c₁.evalAt (-partial₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
      (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (ConformalSpace.ofVal R (Fin 2) z)) =
    c₂.evalAt (-partial₂ R + mu₂ R - lam₂ R)
      (c₁.evalAt (-partial₂ R - mu₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) y))
      (ConformalSpace.ofVal R (Fin 2) z) := by
  have hL := eval2Spec_evalAt_right c₁ c₂
    (P := -partial₂ R - lam₂ R) (Q := mu₂ R) (Q' := mu₂ R)
    (by simp [mu₂, Polynomial.eval₂_C]) x y z
  have hR := eval2Spec_evalAt_left c₁ c₂
    (P := -partial₂ R - lam₂ R) (P' := -partial₂ R - mu₂ R) (Q := mu₂ R)
    (by simp [partial₂, lam₂, mu₂, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; ring) x y z
  have hsum : -partial₂ R - lam₂ R + mu₂ R = -partial₂ R + mu₂ R - lam₂ R := by ring
  rw [← hL, h x y z, hR, hsum]

/-- Third D'Andrea--Kac shifted associativity identity:
`x ∘_{-∂ - λ} (y *_{-∂ - μ} z) = (x ∘_{-∂ + μ - λ} y) *_{-∂ - μ} z`. -/
theorem assoc_neg_partial_both {c₁ c₂ : ConformalProd R A} (h : IsMixedAssociative c₁ c₂)
    (x y z : A) :
    c₁.evalAt (-partial₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
      (c₂.evalAt (-partial₂ R - mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (ConformalSpace.ofVal R (Fin 2) z)) =
    c₂.evalAt (-partial₂ R - mu₂ R)
      (c₁.evalAt (-partial₂ R + mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) y))
      (ConformalSpace.ofVal R (Fin 2) z) := by
  have hL := eval2Spec_evalAt_right c₁ c₂
    (P := -partial₂ R - lam₂ R) (Q := lam₂ R - mu₂ R) (Q' := -partial₂ R - mu₂ R)
    (by simp [partial₂, lam₂, mu₂, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
          Polynomial.eval₂_X, Polynomial.eval₂_C]) x y z
  have hR := eval2Spec_evalAt_left c₁ c₂
    (P := -partial₂ R - lam₂ R) (P' := -partial₂ R + mu₂ R - lam₂ R) (Q := lam₂ R - mu₂ R)
    (by simp [partial₂, lam₂, mu₂, Polynomial.eval₂_sub, Polynomial.eval₂_add,
          Polynomial.eval₂_neg, Polynomial.eval₂_X, Polynomial.eval₂_C]) x y z
  have hsum : -partial₂ R - lam₂ R + (lam₂ R - mu₂ R) = -partial₂ R - mu₂ R := by ring
  rw [← hL, h x y z, hR, hsum]

/-- A conformal algebra `(A, c)` is *associative* if
`x ∘_λ (y ∘_μ z) = (x ∘_λ y) ∘_{λ + μ} z` in `A[λ, μ]` for all `x, y, z ∈ A`. -/
def ConformalProd.IsAssociative (c : ConformalProd R A) : Prop :=
  IsMixedAssociative c c

theorem ConformalProd.isAssociative_def (c : ConformalProd R A) :
    c.IsAssociative = IsMixedAssociative c c := by rfl

@[simp, grind =]
theorem ConformalProd.isAssociative_iff {c : ConformalProd R A} :
    c.IsAssociative ↔ ∀ x y z : A,
      c.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (c.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      c.evalAt (lam₂ R + mu₂ R)
        (c.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) := Iff.rfl

theorem ConformalProd.IsAssociative.evalAt_pure {σ : Type*} {c : ConformalProd R A}
    (h : c.IsAssociative) (Φ Ψ : MvPolynomial σ R) (u v w : ConformalSpace R σ A) :
    c.evalAt (C Φ) u (c.evalAt (C Ψ) v w) =
      c.evalAt (C (Φ + Ψ)) (c.evalAt (C Φ) u v) w :=
  IsMixedAssociative.evalAt_pure h Φ Ψ u v w

/-- Zeroth product `h₀_{(0)} -` commutes with arbitrary `λ`-products in an associative conformal
algebra: `(h₀_{(0)} u) ∘_Φ v = h₀_{(0)} (u ∘_Φ v)` for pure spectral `Φ`. -/
theorem ConformalProd.IsAssociative.zerothProd_evalAt_pure {σ : Type*} {c : ConformalProd R A}
    (h : c.IsAssociative) (h₀ : A) (Φ : MvPolynomial σ R) (u v : ConformalSpace R σ A) :
    c.evalAt (C Φ) (ConformalSpace.mapLinear (c.leftZerothEnd h₀) u) v =
      ConformalSpace.mapLinear (c.leftZerothEnd h₀) (c.evalAt (C Φ) u v) := by
  have hz : ∀ w : ConformalSpace R σ A,
      ConformalSpace.mapLinear (c.leftZerothEnd h₀) w =
        c.evalAt 0 (ConformalSpace.ofVal R σ h₀) w := by
    intro w
    induction w using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single m a =>
      have hs : ConformalSpace.single R m a =
          ConformalSpace.specSMul (MvPolynomial.monomial m 1) (ConformalSpace.ofVal R σ a) := by
        rw [ConformalSpace.ofVal_def, ConformalSpace.specSMul_monomial_single, add_zero, one_smul]
      rw [hs, ConformalSpace.mapLinear_specSMul, c.evalAt_specSMul_right,
        ConformalSpace.mapLinear_ofVal, c.leftZerothEnd_apply, c.evalAt_zero_ofVal]
  rw [hz u, hz (c.evalAt (C Φ) u v)]
  have hassoc := h.evalAt_pure (0 : MvPolynomial σ R) Φ (ConformalSpace.ofVal R σ h₀) u v
  simpa using hassoc.symm

/-- A conformal algebra `(A, c)` is *commutative* if `x ∘_λ y = y ∘_{-∂ - λ} x` for all
`x, y ∈ A`, i.e. `c = c.op`. -/
def ConformalProd.IsCommutative (c : ConformalProd R A) : Prop :=
  ∀ x y : A, c x y = c.op x y

theorem ConformalProd.isCommutative_def (c : ConformalProd R A) :
    c.IsCommutative = ∀ x y : A, c x y = c.op x y := by rfl

@[simp, grind =]
theorem ConformalProd.isCommutative_iff {c : ConformalProd R A} :
    c.IsCommutative ↔ ∀ x y : A, c x y = c.op x y := Iff.rfl

theorem ConformalProd.IsCommutative.op_eq {c : ConformalProd R A} (hc : c.IsCommutative) :
    c.op = c :=
  ConformalProd.ext_apply fun x y ↦ (hc x y).symm

theorem ConformalProd.IsCommutative.evalAt_neg_partial_sub {σ : Type*} {c : ConformalProd R A}
    (hc : c.IsCommutative) (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ A) :
    c.evalAt (-Polynomial.X - P) u v = c.evalAt P v u := by
  rw [c.evalAt_neg_partial_sub, hc.op_eq]

/-- A *commutative associative conformal algebra* is both commutative and associative. -/
def ConformalProd.IsCommAssociative (c : ConformalProd R A) : Prop :=
  c.IsCommutative ∧ c.IsAssociative

theorem ConformalProd.isCommAssociative_def (c : ConformalProd R A) :
    c.IsCommAssociative = (c.IsCommutative ∧ c.IsAssociative) := by rfl

@[simp, grind =]
theorem ConformalProd.isCommAssociative_iff {c : ConformalProd R A} :
    c.IsCommAssociative ↔ c.IsCommutative ∧ c.IsAssociative := Iff.rfl

/-- Kolesnikov--Nesterenko left-commutativity in every commutative associative conformal algebra:
`u ∘_Φ (v ∘_Ψ w) = v ∘_Ψ (u ∘_Φ w)` for pure spectral `Φ, Ψ`. -/
theorem ConformalProd.IsCommAssociative.left_comm_pure {σ : Type*} {c : ConformalProd R A}
    (hc : c.IsCommAssociative) (Φ Ψ : MvPolynomial σ R) (u v w : ConformalSpace R σ A) :
    c.evalAt (C Φ) u (c.evalAt (C Ψ) v w) =
      c.evalAt (C Ψ) v (c.evalAt (C Φ) u w) := by
  rw [hc.2.evalAt_pure Φ Ψ u v w, ← hc.1.evalAt_neg_partial_sub (C Φ) v u]
  have hcongr := ConformalProd.evalAt_congr_left c c
    (P₁ := -Polynomial.X - C Φ) (P₂ := C Ψ) (Q := C (Φ + Ψ))
    (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_X,
          Polynomial.eval₂_C, Polynomial.C_add]) v u w
  rw [hcongr]
  have hadd : Φ + Ψ = Ψ + Φ := add_comm Φ Ψ
  rw [hadd, ← hc.2.evalAt_pure Ψ Φ v u w]

/-- Kolesnikov--Nesterenko left-commutativity `x ∘_λ (y ∘_μ z) = y ∘_μ (x ∘_λ z)` in `A[λ, μ]`. -/
theorem ConformalProd.IsCommAssociative.left_comm {c : ConformalProd R A}
    (hc : c.IsCommAssociative) (x y z : A) :
    c.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
      (c.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y) (ConformalSpace.ofVal R (Fin 2) z)) =
    c.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
      (c.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x) (ConformalSpace.ofVal R (Fin 2) z)) :=
  hc.left_comm_pure (MvPolynomial.X 0) (MvPolynomial.X 1) _ _ _

end AssocComm

end ConformalAlgebra
