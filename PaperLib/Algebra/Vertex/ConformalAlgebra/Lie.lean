module

public import PaperLib.Algebra.Vertex.ConformalAlgebra.Associative

/-!
# Lie, Hom-Lie, Left-Symmetric, Novikov, and Poisson Conformal Algebras

This module develops Lie conformal algebras, Hom-Lie conformal algebras, left-symmetric (pre-Lie)
and Novikov conformal algebras, the Hong--Li sub-adjacent Lie conformal bracket construction, and
(noncommutative) Poisson conformal algebras with Kolesnikov's dual conformal Leibniz equivalence
over an arbitrary commutative ring `R`.

## Main declarations

- `ConformalAlgebra.eval2Spec_evalAt_right_swap`, `ConformalAlgebra.eval2Spec_evalAt_left_swap`:
  swapped bivariate operator specialization lemmas complementing `eval2Spec_evalAt_right` and
  `eval2Spec_evalAt_left`.
- `ConformalAlgebra.ConformalProd.IsSkewSymmetric`, `ConformalAlgebra.ConformalProd.IsJacobi`,
  `ConformalAlgebra.ConformalProd.IsLieConformal`,
  `ConformalAlgebra.ConformalProd.IsFiniteLieConformal`,
  `ConformalAlgebra.ConformalProd.IsLieConformal.cyclic_jacobi`,
  `ConformalAlgebra.IsHomLieConformal`, `ConformalAlgebra.isHomLieConformal_id_iff`: Lie and
  Hom-Lie conformal algebras and cyclic Jacobi identity.
- `ConformalAlgebra.ConformalProd.IsLeftSymmetric`, `ConformalAlgebra.ConformalProd.IsNovikov`,
  `ConformalAlgebra.ConformalProd.subadjacentBracket`,
  `ConformalAlgebra.ConformalProd.isSkewSymmetric_subadjacentBracket`,
  `ConformalAlgebra.ConformalProd.IsLeftSymmetric.isLieConformal_subadjacentBracket`:
  left-symmetric and Novikov conformal algebras and the sub-adjacent Lie conformal algebra.
- `ConformalAlgebra.IsConformalLeibniz`, `ConformalAlgebra.IsNoncommPoissonConformal`,
  `ConformalAlgebra.IsPoissonConformal`, `ConformalAlgebra.isConformalLeibniz_iff_dual`:
  Poisson conformal algebras and Kolesnikov's dual conformal Leibniz characterization.

## References

* Lamei Yuan, Hao Fang, *On transposed Poisson conformal algebras*, arXiv:2603.14735 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace ConformalAlgebra

/-! ### 1. Swapped Bivariate Operator Specialization -/

section SwappedBivariateSpec

variable {R σ A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

variable (R) in
private def swapFin2 : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0]

private lemma eval2Spec_mapSpec_swapFin2 (P Q : (MvPolynomial σ R)[X])
    (u : ConformalSpace R (Fin 2) A) :
    eval2Spec P Q (ConformalSpace.mapSpec (swapFin2 R) u) = eval2Spec Q P u := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [hx, hy]
  | single m a =>
    have hs : ConformalSpace.single R m a =
        ConformalSpace.specSMul (MvPolynomial.monomial m 1) (ConformalSpace.ofVal R (Fin 2) a) := by
      rw [ConformalSpace.ofVal_def, ConformalSpace.specSMul_monomial_single, add_zero, one_smul]
    rw [hs, ConformalSpace.mapSpec_specSMul, ConformalSpace.mapSpec_ofVal, eval2Spec_specSMul,
      eval2Spec_specSMul, ConformalSpace.ofVal_def, eval2Spec_single, eval2Spec_single]
    simp only [FunLike.coe_zero, Pi.zero_apply, pow_zero, one_mul, map_one, one_apply_eq_self]
    have hcomp : (MvPolynomial.aeval ![P, Q]).comp (swapFin2 R) = MvPolynomial.aeval ![Q, P] := by
      ext i
      fin_cases i <;> simp [swapFin2]
    have hval := AlgHom.congr_fun hcomp (MvPolynomial.monomial m 1)
    dsimp at hval
    rw [hval]

/-- Specializing `a ∘_μ (b *_λ c)` along `eval2Spec P Q` yields `a ∘_Q (b *_{P'} c)` whenever
`P'.eval₂ C (∂ + Q) = P`. -/
theorem eval2Spec_evalAt_right_swap (c₁ c₂ : ConformalProd R A)
    {P P' Q : (MvPolynomial σ R)[X]} (hP : P'.eval₂ Polynomial.C (Polynomial.X + Q) = P)
    (a b c : A) :
    eval2Spec P Q
      (c₁.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (c₂.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c))) =
      c₁.evalAt Q (ConformalSpace.ofVal R σ a)
        (c₂.evalAt P' (ConformalSpace.ofVal R σ b) (ConformalSpace.ofVal R σ c)) := by
  have hswap :
      c₁.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (c₂.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c)) =
      ConformalSpace.mapSpec (swapFin2 R)
        (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
            (ConformalSpace.ofVal R (Fin 2) c))) := by
    rw [ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt]
    simp [swapFin2, lam₂_def, mu₂_def]
  rw [hswap, eval2Spec_mapSpec_swapFin2]
  exact eval2Spec_evalAt_right c₁ c₂ hP a b c

/-- Specializing `(a ∘_μ b) *_{λ + μ} c` along `eval2Spec P Q` yields `(a ∘_{Q'} b) *_{P + Q} c`
whenever `Q'.eval₂ C (-P - Q) = Q`. -/
theorem eval2Spec_evalAt_left_swap (c₁ c₂ : ConformalProd R A)
    {P Q Q' : (MvPolynomial σ R)[X]} (hQ : Q'.eval₂ Polynomial.C (-(P + Q)) = Q)
    (a b c : A) :
    eval2Spec P Q
      (c₂.evalAt (lam₂ R + mu₂ R)
        (c₁.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) b))
        (ConformalSpace.ofVal R (Fin 2) c)) =
      c₂.evalAt (P + Q)
        (c₁.evalAt Q' (ConformalSpace.ofVal R σ a) (ConformalSpace.ofVal R σ b))
        (ConformalSpace.ofVal R σ c) := by
  have hQ' : Q'.eval₂ Polynomial.C (-(Q + P)) = Q := by
    rw [add_comm Q P]
    exact hQ
  have hswap :
      c₂.evalAt (lam₂ R + mu₂ R)
        (c₁.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) b))
        (ConformalSpace.ofVal R (Fin 2) c) =
      ConformalSpace.mapSpec (swapFin2 R)
        (c₂.evalAt (lam₂ R + mu₂ R)
          (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
            (ConformalSpace.ofVal R (Fin 2) b))
          (ConformalSpace.ofVal R (Fin 2) c)) := by
    rw [ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt]
    nth_rw 1 [add_comm (lam₂ R)]
    simp [swapFin2, lam₂_def, mu₂_def]
  rw [hswap, eval2Spec_mapSpec_swapFin2, add_comm P Q]
  exact eval2Spec_evalAt_left c₁ c₂ hQ' a b c

end SwappedBivariateSpec

/-! ### 2. Lie Conformal Algebras and Hom-Lie Conformal Algebras -/

section LieAndHomLie

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- Conformal skew-symmetry `[x_λ y] = -[y_{-∂ - λ} x]` for all `x, y ∈ A`. -/
def ConformalProd.IsSkewSymmetric (br : ConformalProd R A) : Prop :=
  ∀ x y : A, br x y = -br.op x y

theorem ConformalProd.isSkewSymmetric_def (br : ConformalProd R A) :
    br.IsSkewSymmetric = ∀ x y : A, br x y = -br.op x y := by rfl

@[simp, grind =]
theorem ConformalProd.isSkewSymmetric_iff {br : ConformalProd R A} :
    br.IsSkewSymmetric ↔ ∀ x y : A, br x y = -br.op x y := Iff.rfl

theorem ConformalProd.IsSkewSymmetric.op_eq {br : ConformalProd R A} (h : br.IsSkewSymmetric) :
    br.op = -br :=
  ConformalProd.ext_apply fun x y ↦ by rw [ConformalProd.neg_apply, h x y, neg_neg]

theorem ConformalProd.IsSkewSymmetric.evalAt_neg_partial_sub {σ : Type*} {br : ConformalProd R A}
    (h : br.IsSkewSymmetric) (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ A) :
    br.evalAt (-Polynomial.X - P) u v = -br.evalAt P v u := by
  rw [br.evalAt_neg_partial_sub, h.op_eq, ConformalProd.evalAt_neg_op]

/-- The conformal Jacobi identity `[x_λ [y_μ z]] = [[x_λ y]_{λ + μ} z] + [y_μ [x_λ z]]` in
`A[λ, μ]`. -/
def ConformalProd.IsJacobi (br : ConformalProd R A) : Prop :=
  ∀ x y z : A,
    br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
      (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (ConformalSpace.ofVal R (Fin 2) z)) =
    br.evalAt (lam₂ R + mu₂ R)
      (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) y))
      (ConformalSpace.ofVal R (Fin 2) z) +
    br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
      (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) z))

theorem ConformalProd.isJacobi_def (br : ConformalProd R A) :
    br.IsJacobi = ∀ x y z : A,
      br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      br.evalAt (lam₂ R + mu₂ R)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) +
      br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) z)) := by rfl

@[simp, grind =]
theorem ConformalProd.isJacobi_iff {br : ConformalProd R A} :
    br.IsJacobi ↔ ∀ x y z : A,
      br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      br.evalAt (lam₂ R + mu₂ R)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) +
      br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) z)) := Iff.rfl

/-- Pure-spectral multilinear extension of `ConformalProd.IsJacobi`. -/
theorem ConformalProd.IsJacobi.evalAt_pure {σ : Type*} {br : ConformalProd R A}
    (h : br.IsJacobi) (Φ Ψ : MvPolynomial σ R) (u v w : ConformalSpace R σ A) :
    br.evalAt (C Φ) u (br.evalAt (C Ψ) v w) =
      br.evalAt (C (Φ + Ψ)) (br.evalAt (C Φ) u v) w +
        br.evalAt (C Ψ) v (br.evalAt (C Φ) u w) := by
  refine lift_pure3
    (F := fun x y z ↦ br.evalAt (C Φ) x (br.evalAt (C Ψ) y z))
    (G := fun x y z ↦ br.evalAt (C (Φ + Ψ)) (br.evalAt (C Φ) x y) z +
      br.evalAt (C Ψ) y (br.evalAt (C Φ) x z))
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul]
      congr 2; ring)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul, map_add]
      congr 1 <;> (congr 2; ring))
    (fun x y z ↦ ?_) u v w
  let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial σ R := MvPolynomial.aeval ![Φ, Ψ]
  have hm := congr_arg (ConformalSpace.mapSpec φ) (h x y z)
  rw [map_add, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt] at hm
  simpa [φ, Polynomial.C_add] using hm

/-- A *Lie conformal algebra* `(A, [·_λ ·])` satisfies conformal skew-symmetry and the conformal
Jacobi identity. -/
def ConformalProd.IsLieConformal (br : ConformalProd R A) : Prop :=
  br.IsSkewSymmetric ∧ br.IsJacobi

theorem ConformalProd.isLieConformal_def (br : ConformalProd R A) :
    br.IsLieConformal = (br.IsSkewSymmetric ∧ br.IsJacobi) := by rfl

@[simp, grind =]
theorem ConformalProd.isLieConformal_iff {br : ConformalProd R A} :
    br.IsLieConformal ↔ br.IsSkewSymmetric ∧ br.IsJacobi := Iff.rfl

/-- Cyclic conformal Jacobi identity:
`[[u_Φ v]_{Φ + Ψ} w] + [[v_Ψ w]_{-∂ - Φ} u] + [[w_{-∂ - Φ} u]_{-∂ - Ψ} v] = 0` for pure-spectral
`Φ, Ψ`. -/
theorem ConformalProd.IsLieConformal.cyclic_jacobi {σ : Type*} {br : ConformalProd R A}
    (h : br.IsLieConformal) (Φ Ψ : MvPolynomial σ R) (u v w : ConformalSpace R σ A) :
    br.evalAt (C (Φ + Ψ)) (br.evalAt (C Φ) u v) w +
      br.evalAt (-Polynomial.X - C Φ) (br.evalAt (C Ψ) v w) u +
      br.evalAt (-Polynomial.X - C Ψ) (br.evalAt (-Polynomial.X - C Φ) w u) v = 0 := by
  rw [h.1.evalAt_neg_partial_sub (C Φ) (br.evalAt (C Ψ) v w) u,
    h.1.evalAt_neg_partial_sub (C Φ) w u, map_neg, LinearMap.neg_apply,
    h.1.evalAt_neg_partial_sub (C Ψ) (br.evalAt (C Φ) u w) v, neg_neg,
    h.2.evalAt_pure Φ Ψ u v w]
  abel

/-- A *finite Lie conformal algebra* is a Lie conformal algebra finitely generated as an
`R[∂]`-module. -/
def ConformalProd.IsFiniteLieConformal (br : ConformalProd R A) : Prop :=
  Module.Finite R[X] A ∧ br.IsLieConformal

theorem ConformalProd.isFiniteLieConformal_def (br : ConformalProd R A) :
    br.IsFiniteLieConformal = (Module.Finite R[X] A ∧ br.IsLieConformal) := by rfl

@[simp, grind =]
theorem ConformalProd.isFiniteLieConformal_iff {br : ConformalProd R A} :
    br.IsFiniteLieConformal ↔ Module.Finite R[X] A ∧ br.IsLieConformal := Iff.rfl

/-- A *Hom-Lie conformal algebra* `(A, [·_λ ·], α)` consists of a skew-symmetric conformal bracket
`br` and an `R[∂]`-linear endomorphism `α` satisfying the conformal Hom-Jacobi identity
`[α(x)_λ [y_μ z]] = [[x_λ y]_{λ + μ} α(z)] + [α(y)_μ [x_λ z]]`. -/
def IsHomLieConformal (br : ConformalProd R A) (α : A →ₗ[R[X]] A) : Prop :=
  br.IsSkewSymmetric ∧
  ∀ x y z : A,
    br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) (α x))
      (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (ConformalSpace.ofVal R (Fin 2) z)) =
    br.evalAt (lam₂ R + mu₂ R)
      (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) y))
      (ConformalSpace.ofVal R (Fin 2) (α z)) +
    br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) (α y))
      (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) z))

theorem isHomLieConformal_def (br : ConformalProd R A) (α : A →ₗ[R[X]] A) :
    IsHomLieConformal br α =
      (br.IsSkewSymmetric ∧
      ∀ x y z : A,
        br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) (α x))
          (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
            (ConformalSpace.ofVal R (Fin 2) z)) =
        br.evalAt (lam₂ R + mu₂ R)
          (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) y))
          (ConformalSpace.ofVal R (Fin 2) (α z)) +
        br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) (α y))
          (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) z))) := by rfl

@[simp, grind =]
theorem isHomLieConformal_iff {br : ConformalProd R A} {α : A →ₗ[R[X]] A} :
    IsHomLieConformal br α ↔
      br.IsSkewSymmetric ∧
      ∀ x y z : A,
        br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) (α x))
          (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
            (ConformalSpace.ofVal R (Fin 2) z)) =
        br.evalAt (lam₂ R + mu₂ R)
          (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) y))
          (ConformalSpace.ofVal R (Fin 2) (α z)) +
        br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) (α y))
          (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) z)) := Iff.rfl

/-- A Hom-Lie conformal algebra with twist `α = id` is precisely a Lie conformal algebra. -/
theorem isHomLieConformal_id_iff {br : ConformalProd R A} :
    IsHomLieConformal br (LinearMap.id : A →ₗ[R[X]] A) ↔ br.IsLieConformal := by
  rfl

end LieAndHomLie

/-! ### 3. Left-Symmetric, Novikov, and Sub-adjacent Lie Conformal Algebras -/

section LeftSymmetricAndNovikov

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- A *left-symmetric* (or *pre-Lie*) *conformal algebra* `(A, *_λ)` satisfies
`(x *_λ y) *_{λ + μ} z - x *_λ (y *_μ z) = (y *_μ x) *_{λ + μ} z - y *_μ (x *_λ z)` in `A[λ, μ]`. -/
def ConformalProd.IsLeftSymmetric (s : ConformalProd R A) : Prop :=
  ∀ x y z : A,
    s.evalAt (lam₂ R + mu₂ R)
      (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) y))
      (ConformalSpace.ofVal R (Fin 2) z) -
    s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
      (s.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (ConformalSpace.ofVal R (Fin 2) z)) =
    s.evalAt (lam₂ R + mu₂ R)
      (s.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (ConformalSpace.ofVal R (Fin 2) x))
      (ConformalSpace.ofVal R (Fin 2) z) -
    s.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
      (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) z))

theorem ConformalProd.isLeftSymmetric_def (s : ConformalProd R A) :
    s.IsLeftSymmetric = ∀ x y z : A,
      s.evalAt (lam₂ R + mu₂ R)
        (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) -
      s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (s.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      s.evalAt (lam₂ R + mu₂ R)
        (s.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) x))
        (ConformalSpace.ofVal R (Fin 2) z) -
      s.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) z)) := by rfl

@[simp, grind =]
theorem ConformalProd.isLeftSymmetric_iff {s : ConformalProd R A} :
    s.IsLeftSymmetric ↔ ∀ x y z : A,
      s.evalAt (lam₂ R + mu₂ R)
        (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) -
      s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (s.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      s.evalAt (lam₂ R + mu₂ R)
        (s.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) x))
        (ConformalSpace.ofVal R (Fin 2) z) -
      s.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) z)) := Iff.rfl

/-- Every associative conformal algebra is left-symmetric. -/
theorem ConformalProd.IsAssociative.isLeftSymmetric {c : ConformalProd R A}
    (hc : c.IsAssociative) : c.IsLeftSymmetric := by
  intro x y z
  have h₁ := hc.evalAt_pure (MvPolynomial.X 0) (MvPolynomial.X 1)
    (ConformalSpace.ofVal R (Fin 2) x) (ConformalSpace.ofVal R (Fin 2) y)
    (ConformalSpace.ofVal R (Fin 2) z)
  have h₂ := hc.evalAt_pure (MvPolynomial.X 1) (MvPolynomial.X 0)
    (ConformalSpace.ofVal R (Fin 2) y) (ConformalSpace.ofVal R (Fin 2) x)
    (ConformalSpace.ofVal R (Fin 2) z)
  simp only [Polynomial.C_add, add_comm (C (MvPolynomial.X 1) : (MvPolynomial (Fin 2) R)[X])]
    at h₁ h₂
  change c.evalAt _ (c.evalAt _ _ _) _ - c.evalAt _ _ (c.evalAt _ _ _) =
    c.evalAt _ (c.evalAt _ _ _) _ - c.evalAt _ _ (c.evalAt _ _ _)
  rw [lam₂_def, mu₂_def, h₁, h₂, sub_self, sub_self]

/-- A *Novikov conformal algebra* `(A, *_λ)` is a left-symmetric conformal algebra satisfying
`(x *_λ y) *_{λ + μ} z = (x *_λ z) *_{-∂ - μ} y` for all `x, y, z ∈ A`. -/
def ConformalProd.IsNovikov (s : ConformalProd R A) : Prop :=
  s.IsLeftSymmetric ∧
  ∀ x y z : A,
    s.evalAt (lam₂ R + mu₂ R)
      (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) y))
      (ConformalSpace.ofVal R (Fin 2) z) =
    s.evalAt (-partial₂ R - mu₂ R)
      (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (ConformalSpace.ofVal R (Fin 2) z))
      (ConformalSpace.ofVal R (Fin 2) y)

theorem ConformalProd.isNovikov_def (s : ConformalProd R A) :
    s.IsNovikov =
      (s.IsLeftSymmetric ∧
      ∀ x y z : A,
        s.evalAt (lam₂ R + mu₂ R)
          (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) y))
          (ConformalSpace.ofVal R (Fin 2) z) =
        s.evalAt (-partial₂ R - mu₂ R)
          (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) z))
          (ConformalSpace.ofVal R (Fin 2) y)) := by rfl

@[simp, grind =]
theorem ConformalProd.isNovikov_iff {s : ConformalProd R A} :
    s.IsNovikov ↔
      s.IsLeftSymmetric ∧
      ∀ x y z : A,
        s.evalAt (lam₂ R + mu₂ R)
          (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) y))
          (ConformalSpace.ofVal R (Fin 2) z) =
        s.evalAt (-partial₂ R - mu₂ R)
          (s.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
            (ConformalSpace.ofVal R (Fin 2) z))
          (ConformalSpace.ofVal R (Fin 2) y) := Iff.rfl

/-- The *sub-adjacent conformal bracket* `[x_λ y] = x *_λ y - y *_{-∂ - λ} x` associated to a
conformal `λ`-product `s`. -/
def ConformalProd.subadjacentBracket (s : ConformalProd R A) : ConformalProd R A :=
  s - s.op

theorem ConformalProd.subadjacentBracket_def (s : ConformalProd R A) :
    s.subadjacentBracket = s - s.op := by rfl

@[simp, grind =]
theorem ConformalProd.subadjacentBracket_apply (s : ConformalProd R A) (x y : A) :
    s.subadjacentBracket x y = s x y - s.op x y := by rfl

/-- The sub-adjacent bracket of any conformal `λ`-product is skew-symmetric. -/
theorem ConformalProd.isSkewSymmetric_subadjacentBracket (s : ConformalProd R A) :
    s.subadjacentBracket.IsSkewSymmetric := by
  intro x y
  rw [subadjacentBracket_def, ConformalProd.op_sub, s.op_op]
  simp [sub_eq_add_neg, add_comm]

/-- Hong--Li Theorem: if `(A, *_λ)` is a left-symmetric conformal algebra, then its sub-adjacent
bracket `[x_λ y] = x *_λ y - y *_{-∂ - λ} x` defines a Lie conformal algebra. -/
theorem ConformalProd.IsLeftSymmetric.isLieConformal_subadjacentBracket {s : ConformalProd R A}
    (hs : s.IsLeftSymmetric) : s.subadjacentBracket.IsLieConformal := by
  refine ⟨s.isSkewSymmetric_subadjacentBracket, fun x y z ↦ ?_⟩
  let X₀ := ConformalSpace.ofVal R (Fin 2) x
  let Y₀ := ConformalSpace.ofVal R (Fin 2) y
  let Z₀ := ConformalSpace.ofVal R (Fin 2) z
  have h1 := hs x y z
  have h2raw := congr_arg (eval2Spec (lam₂ R) (-partial₂ R - lam₂ R - mu₂ R)) (hs x z y)
  simp only [map_sub] at h2raw
  have h2L1 := eval2Spec_evalAt_left s s
    (P := lam₂ R) (P' := lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R)
    (by simp) x z y
  have h2L2 := eval2Spec_evalAt_right s s
    (P := lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R) (Q' := -partial₂ R - mu₂ R)
    (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, partial₂_def]; ring) x z y
  have h2R1 := eval2Spec_evalAt_left_swap s s
    (P := lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R) (Q' := -partial₂ R - lam₂ R)
    (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg]) z x y
  have h2R2 := eval2Spec_evalAt_right_swap s s
    (P := lam₂ R) (P' := lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R)
    (by simp) z x y
  have hsum2 : lam₂ R + (-partial₂ R - lam₂ R - mu₂ R) = -partial₂ R - mu₂ R := by ring
  rw [h2L1, h2L2, h2R1, h2R2, hsum2] at h2raw
  have h3raw := congr_arg (eval2Spec (mu₂ R) (-partial₂ R - lam₂ R - mu₂ R)) (hs y z x)
  simp only [map_sub] at h3raw
  have h3L1 := eval2Spec_evalAt_left s s
    (P := mu₂ R) (P' := mu₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R)
    (by simp) y z x
  have h3L2 := eval2Spec_evalAt_right s s
    (P := mu₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R) (Q' := -partial₂ R - lam₂ R)
    (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, partial₂_def]; ring) y z x
  have h3R1 := eval2Spec_evalAt_left_swap s s
    (P := mu₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R) (Q' := -partial₂ R - mu₂ R)
    (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg]; ring) z y x
  have h3R2 := eval2Spec_evalAt_right_swap s s
    (P := mu₂ R) (P' := -partial₂ R - lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R)
    (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, partial₂_def]; ring) z y x
  have hsum3 : mu₂ R + (-partial₂ R - lam₂ R - mu₂ R) = -partial₂ R - lam₂ R := by ring
  rw [h3L1, h3L2, h3R1, h3R2, hsum3] at h3raw
  have hcongr := ConformalProd.evalAt_congr_left s s
    (P₁ := -Polynomial.X - lam₂ R) (P₂ := mu₂ R) (Q := lam₂ R + mu₂ R)
    (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_X]) Y₀ X₀ Z₀
  change s.subadjacentBracket.evalAt (lam₂ R) X₀ (s.subadjacentBracket.evalAt (mu₂ R) Y₀ Z₀) =
    s.subadjacentBracket.evalAt (lam₂ R + mu₂ R) (s.subadjacentBracket.evalAt (lam₂ R) X₀ Y₀) Z₀ +
      s.subadjacentBracket.evalAt (mu₂ R) Y₀ (s.subadjacentBracket.evalAt (lam₂ R) X₀ Z₀)
  simp only [subadjacentBracket_def, ConformalProd.evalAt_sub_op, ConformalProd.op_evalAt,
    map_sub, LinearMap.sub_apply]
  have hp1 : -Polynomial.X - (lam₂ R + mu₂ R) = -partial₂ R - lam₂ R - mu₂ R := by
    rw [partial₂_def]; ring
  have hp2 : -Polynomial.X - lam₂ R = -partial₂ R - lam₂ R := by rw [partial₂_def]
  have hp3 : -Polynomial.X - mu₂ R = -partial₂ R - mu₂ R := by rw [partial₂_def]
  rw [hcongr, hp1, hp2, hp3]
  have e1 : (s.evalAt (lam₂ R + mu₂ R) (s.evalAt (lam₂ R) X₀ Y₀) Z₀ -
      s.evalAt (lam₂ R) X₀ (s.evalAt (mu₂ R) Y₀ Z₀)) -
    (s.evalAt (lam₂ R + mu₂ R) (s.evalAt (mu₂ R) Y₀ X₀) Z₀ -
      s.evalAt (mu₂ R) Y₀ (s.evalAt (lam₂ R) X₀ Z₀)) = 0 := sub_eq_zero.mpr h1
  have e2 : (s.evalAt (-partial₂ R - mu₂ R) (s.evalAt (lam₂ R) X₀ Z₀) Y₀ -
      s.evalAt (lam₂ R) X₀ (s.evalAt (-partial₂ R - mu₂ R) Z₀ Y₀)) -
    (s.evalAt (-partial₂ R - mu₂ R) (s.evalAt (-partial₂ R - lam₂ R) Z₀ X₀) Y₀ -
      s.evalAt (-partial₂ R - lam₂ R - mu₂ R) Z₀ (s.evalAt (lam₂ R) X₀ Y₀)) = 0 :=
    sub_eq_zero.mpr h2raw
  have e3 : (s.evalAt (-partial₂ R - lam₂ R) (s.evalAt (mu₂ R) Y₀ Z₀) X₀ -
      s.evalAt (mu₂ R) Y₀ (s.evalAt (-partial₂ R - lam₂ R) Z₀ X₀)) -
    (s.evalAt (-partial₂ R - lam₂ R) (s.evalAt (-partial₂ R - mu₂ R) Z₀ Y₀) X₀ -
      s.evalAt (-partial₂ R - lam₂ R - mu₂ R) Z₀ (s.evalAt (-partial₂ R - lam₂ R) Y₀ X₀)) = 0 :=
    sub_eq_zero.mpr h3raw
  refine sub_eq_zero.mp ?_
  calc _ = -((s.evalAt (lam₂ R + mu₂ R) (s.evalAt (lam₂ R) X₀ Y₀) Z₀ -
        s.evalAt (lam₂ R) X₀ (s.evalAt (mu₂ R) Y₀ Z₀)) -
      (s.evalAt (lam₂ R + mu₂ R) (s.evalAt (mu₂ R) Y₀ X₀) Z₀ -
        s.evalAt (mu₂ R) Y₀ (s.evalAt (lam₂ R) X₀ Z₀))) +
      ((s.evalAt (-partial₂ R - mu₂ R) (s.evalAt (lam₂ R) X₀ Z₀) Y₀ -
        s.evalAt (lam₂ R) X₀ (s.evalAt (-partial₂ R - mu₂ R) Z₀ Y₀)) -
      (s.evalAt (-partial₂ R - mu₂ R) (s.evalAt (-partial₂ R - lam₂ R) Z₀ X₀) Y₀ -
        s.evalAt (-partial₂ R - lam₂ R - mu₂ R) Z₀ (s.evalAt (lam₂ R) X₀ Y₀))) -
      ((s.evalAt (-partial₂ R - lam₂ R) (s.evalAt (mu₂ R) Y₀ Z₀) X₀ -
        s.evalAt (mu₂ R) Y₀ (s.evalAt (-partial₂ R - lam₂ R) Z₀ X₀)) -
      (s.evalAt (-partial₂ R - lam₂ R) (s.evalAt (-partial₂ R - mu₂ R) Z₀ Y₀) X₀ -
        s.evalAt (-partial₂ R - lam₂ R - mu₂ R) Z₀ (s.evalAt (-partial₂ R - lam₂ R) Y₀ X₀))) := by
          abel
    _ = 0 := by rw [e1, e2, e3]; abel

end LeftSymmetricAndNovikov

/-! ### 4. Poisson Conformal Algebras and Kolesnikov's Dual Conformal Leibniz Rule -/

section PoissonConformal

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- The conformal Leibniz rule `[a_λ (b ∘_μ c)] = [a_λ b] ∘_{λ + μ} c + b ∘_μ [a_λ c]` in
`A[λ, μ]`. -/
def IsConformalLeibniz (circ br : ConformalProd R A) : Prop :=
  ∀ a b c : A,
    br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
      (circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (ConformalSpace.ofVal R (Fin 2) c)) =
    circ.evalAt (lam₂ R + mu₂ R)
      (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (ConformalSpace.ofVal R (Fin 2) b))
      (ConformalSpace.ofVal R (Fin 2) c) +
    circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
      (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (ConformalSpace.ofVal R (Fin 2) c))

theorem isConformalLeibniz_def (circ br : ConformalProd R A) :
    IsConformalLeibniz circ br = ∀ a b c : A,
      br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c)) =
      circ.evalAt (lam₂ R + mu₂ R)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) b))
        (ConformalSpace.ofVal R (Fin 2) c) +
      circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) c)) := by rfl

@[simp, grind =]
theorem isConformalLeibniz_iff {circ br : ConformalProd R A} :
    IsConformalLeibniz circ br ↔ ∀ a b c : A,
      br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
        (circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (ConformalSpace.ofVal R (Fin 2) c)) =
      circ.evalAt (lam₂ R + mu₂ R)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) b))
        (ConformalSpace.ofVal R (Fin 2) c) +
      circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) b)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (ConformalSpace.ofVal R (Fin 2) c)) := Iff.rfl

/-- Pure-spectral multilinear extension of `IsConformalLeibniz`. -/
theorem IsConformalLeibniz.evalAt_pure {σ : Type*} {circ br : ConformalProd R A}
    (h : IsConformalLeibniz circ br) (Φ Ψ : MvPolynomial σ R) (u v w : ConformalSpace R σ A) :
    br.evalAt (C Φ) u (circ.evalAt (C Ψ) v w) =
      circ.evalAt (C (Φ + Ψ)) (br.evalAt (C Φ) u v) w +
        circ.evalAt (C Ψ) v (br.evalAt (C Φ) u w) := by
  refine lift_pure3
    (F := fun x y z ↦ br.evalAt (C Φ) x (circ.evalAt (C Ψ) y z))
    (G := fun x y z ↦ circ.evalAt (C (Φ + Ψ)) (br.evalAt (C Φ) x y) z +
      circ.evalAt (C Ψ) y (br.evalAt (C Φ) x z))
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp [map_add])
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun _ _ _ h0 ↦ by rcases h0 with rfl | rfl | rfl <;> simp)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul]
      congr 2; ring)
    (fun s₁ s₂ s₃ _ _ _ ↦ by
      simp only [ConformalProd.evalAt_specSMul_left, ConformalProd.evalAt_specSMul_right,
        ← ConformalSpace.specSMul_mul, map_add]
      congr 1 <;> (congr 2; ring))
    (fun x y z ↦ ?_) u v w
  let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial σ R := MvPolynomial.aeval ![Φ, Ψ]
  have hm := congr_arg (ConformalSpace.mapSpec φ) (h x y z)
  rw [map_add, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
    ConformalProd.mapSpec_evalAt] at hm
  simpa [φ, Polynomial.C_add] using hm

/-- Kolesnikov's dual conformal Leibniz equivalence: when `circ` is commutative and `br` is
skew-symmetric, `[a_λ (b ∘_μ c)] = [a_λ b] ∘_{λ + μ} c + b ∘_μ [a_λ c]` holds for all `a, b, c` if
and only if `[(a ∘_λ b)_μ c] = b ∘_{μ - λ} [a_λ c] + a ∘_λ [b_{μ - λ} c]` holds for all `a, b, c`.
-/
theorem isConformalLeibniz_iff_dual {circ br : ConformalProd R A}
    (hcomm : circ.IsCommutative) (hskew : br.IsSkewSymmetric) :
    IsConformalLeibniz circ br ↔
      ∀ a b c : A,
        br.evalAt (mu₂ R)
          (circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
            (ConformalSpace.ofVal R (Fin 2) b))
          (ConformalSpace.ofVal R (Fin 2) c) =
        circ.evalAt (mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) b)
          (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
            (ConformalSpace.ofVal R (Fin 2) c)) +
        circ.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) a)
          (br.evalAt (mu₂ R - lam₂ R) (ConformalSpace.ofVal R (Fin 2) b)
            (ConformalSpace.ofVal R (Fin 2) c)) := by
  constructor
  · intro h a b c
    have hsp := congr_arg (eval2Spec (-partial₂ R - mu₂ R) (lam₂ R)) (h c a b)
    rw [map_add,
      eval2Spec_evalAt_right br circ
        (P := -partial₂ R - mu₂ R) (Q := lam₂ R) (Q' := lam₂ R)
        (by simp) c a b,
      eval2Spec_evalAt_left br circ
        (P := -partial₂ R - mu₂ R) (P' := -partial₂ R - lam₂ R) (Q := lam₂ R)
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg]; ring) c a b,
      eval2Spec_evalAt_right_swap circ br
        (P := -partial₂ R - mu₂ R) (P' := -partial₂ R - (mu₂ R - lam₂ R)) (Q := lam₂ R)
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, partial₂_def]; ring) a c b] at hsp
    have hp1 : -partial₂ R - mu₂ R = -Polynomial.X - mu₂ R := by rw [partial₂_def]
    have hp2 : -partial₂ R - lam₂ R = -Polynomial.X - lam₂ R := by rw [partial₂_def]
    have hp3 : -partial₂ R - mu₂ R + lam₂ R = -Polynomial.X - (mu₂ R - lam₂ R) := by
      rw [partial₂_def]; ring
    have hp4 : -partial₂ R - (mu₂ R - lam₂ R) = -Polynomial.X - (mu₂ R - lam₂ R) := by
      rw [partial₂_def]
    rw [hp3, hp1, hp2, hp4,
      hskew.evalAt_neg_partial_sub (mu₂ R),
      hskew.evalAt_neg_partial_sub (lam₂ R),
      hskew.evalAt_neg_partial_sub (mu₂ R - lam₂ R),
      hcomm.evalAt_neg_partial_sub (mu₂ R - lam₂ R),
      map_neg, map_neg, ← neg_add, neg_inj] at hsp
    exact hsp
  · intro hd a b c
    let shift : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1]
    have hshift := congr_arg (ConformalSpace.mapSpec shift) (hd b c a)
    rw [map_add, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
      ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt, ConformalProd.mapSpec_evalAt,
      ConformalProd.mapSpec_evalAt] at hshift
    simp only [shift, Polynomial.map_sub, map_lam₂, map_mu₂, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ConformalSpace.mapSpec_ofVal, Polynomial.C_add] at hshift
    have hsub : C (MvPolynomial.X 0) + C (MvPolynomial.X 1) - C (MvPolynomial.X 0) =
        (C (MvPolynomial.X 1) : (MvPolynomial (Fin 2) R)[X]) := by ring
    rw [hsub, ← lam₂_def, ← mu₂_def] at hshift
    have hsp := congr_arg (eval2Spec (mu₂ R) (-partial₂ R - lam₂ R - mu₂ R)) hshift
    rw [map_add,
      eval2Spec_evalAt_left circ br
        (P := mu₂ R) (P' := mu₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R)
        (by simp) b c a,
      eval2Spec_evalAt_right_swap circ br
        (P := mu₂ R) (P' := -partial₂ R - lam₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R)
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, partial₂_def]; ring) c b a,
      eval2Spec_evalAt_right circ br
        (P := mu₂ R) (Q := -partial₂ R - lam₂ R - mu₂ R) (Q' := -partial₂ R - lam₂ R)
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, partial₂_def]; ring) b c a] at hsp
    have hp1 : mu₂ R + (-partial₂ R - lam₂ R - mu₂ R) = -Polynomial.X - lam₂ R := by
      rw [partial₂_def]; ring
    have hp2 : -partial₂ R - lam₂ R - mu₂ R = -Polynomial.X - (lam₂ R + mu₂ R) := by
      rw [partial₂_def]; ring
    have hp3 : -partial₂ R - lam₂ R = -Polynomial.X - lam₂ R := by rw [partial₂_def]
    rw [hp1, hp2, hp3,
      hskew.evalAt_neg_partial_sub (lam₂ R),
      hskew.evalAt_neg_partial_sub (lam₂ R),
      hskew.evalAt_neg_partial_sub (lam₂ R),
      hcomm.evalAt_neg_partial_sub (lam₂ R + mu₂ R),
      map_neg, LinearMap.neg_apply, map_neg, ← neg_add, neg_inj] at hsp
    exact hsp

/-- A *noncommutative Poisson conformal algebra* `(A, ∘_λ, [·_λ ·])` consists of an associative
conformal product `circ` and a Lie conformal bracket `br` satisfying `IsConformalLeibniz circ br`.
-/
def IsNoncommPoissonConformal (circ br : ConformalProd R A) : Prop :=
  circ.IsAssociative ∧ br.IsLieConformal ∧ IsConformalLeibniz circ br

theorem isNoncommPoissonConformal_def (circ br : ConformalProd R A) :
    IsNoncommPoissonConformal circ br =
      (circ.IsAssociative ∧ br.IsLieConformal ∧ IsConformalLeibniz circ br) := by rfl

@[simp, grind =]
theorem isNoncommPoissonConformal_iff {circ br : ConformalProd R A} :
    IsNoncommPoissonConformal circ br ↔
      circ.IsAssociative ∧ br.IsLieConformal ∧ IsConformalLeibniz circ br := Iff.rfl

/-- A *Poisson conformal algebra* `(A, ∘_λ, [·_λ ·])` consists of a commutative associative
conformal product `circ` and a Lie conformal bracket `br` satisfying `IsConformalLeibniz circ br`.
-/
def IsPoissonConformal (circ br : ConformalProd R A) : Prop :=
  circ.IsCommAssociative ∧ br.IsLieConformal ∧ IsConformalLeibniz circ br

theorem isPoissonConformal_def (circ br : ConformalProd R A) :
    IsPoissonConformal circ br =
      (circ.IsCommAssociative ∧ br.IsLieConformal ∧ IsConformalLeibniz circ br) := by rfl

@[simp, grind =]
theorem isPoissonConformal_iff {circ br : ConformalProd R A} :
    IsPoissonConformal circ br ↔
      circ.IsCommAssociative ∧ br.IsLieConformal ∧ IsConformalLeibniz circ br := Iff.rfl

end PoissonConformal

end ConformalAlgebra
