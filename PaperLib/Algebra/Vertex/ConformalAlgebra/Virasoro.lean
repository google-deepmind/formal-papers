module

public import PaperLib.Algebra.Vertex.ConformalAlgebra.Lie

/-!
# Generator Reduction, Free Rank-`1`/`2` Conformal Algebras, Virasoro, and `W(a, b)`

This module establishes `R[∂]`-generator reduction principles for binary and trilinear conformal
identities, universal conformal sesquilinear constructors and uniqueness on free rank-`1` (`R[X]`)
and free rank-`2` (`R[X] × R[X]`) `R[∂]`-modules, and the Virasoro and `W(a, b)` finite Lie
conformal algebras over an arbitrary commutative ring `R`.

## Main declarations

- `ConformalAlgebra.conformalProd_eq_of_span`, `ConformalAlgebra.isCommutative_of_span`,
  `ConformalAlgebra.isSkewSymmetric_of_span`, `ConformalAlgebra.IsStandardTrilinear`,
  `ConformalAlgebra.trilinear_fin2_eq_of_span`, `ConformalAlgebra.isMixedAssociative_of_span`,
  `ConformalAlgebra.isAssociative_of_span`, `ConformalAlgebra.isJacobi_of_span`,
  `ConformalAlgebra.isConformalLeibniz_of_span`: generator reduction for binary and trilinear
  conformal identities on `R[∂]`-generating sets.
- `ConformalAlgebra.polyEval2`, `ConformalAlgebra.paramEnd_ofVal_one_inj`,
  `ConformalAlgebra.genL` (`genL_def`), `ConformalAlgebra.genM` (`genM_def`),
  `ConformalAlgebra.span_genL_genM`, `ConformalAlgebra.paramEnd_genL_genM_eq_iff`: bivariate
  polynomial evaluation into `(MvPolynomial σ R)[X]` and free basis coefficient injectivity.
- `ConformalAlgebra.mkRank1`, `ConformalAlgebra.eq_mkRank1`, `ConformalAlgebra.virasoroBracket`,
  `ConformalAlgebra.isLieConformal_virasoroBracket`,
  `ConformalAlgebra.isFiniteLieConformal_virasoroBracket`: universal rank-`1` conformal products
  and the Virasoro finite Lie conformal algebra.
- `ConformalAlgebra.Rank2Coeffs`, `ConformalAlgebra.mkRank2`, `ConformalAlgebra.coeffsOfRank2`,
  `ConformalAlgebra.eq_mkRank2`, `ConformalAlgebra.wabBracket`,
  `ConformalAlgebra.isLieConformal_wabBracket`,
  `ConformalAlgebra.isFiniteLieConformal_wabBracket`: universal rank-`2` conformal products and the
  rank-`2` finite Lie conformal algebra `W(a, b)`.

## References

* Lamei Yuan, Hao Fang, *On transposed Poisson conformal algebras*, arXiv:2603.14735 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace ConformalAlgebra

/-! ### 1. Generator Reduction for Binary and Trilinear Conformal Identities -/

section GeneratorReduction

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- Two conformal `λ`-products agreeing on an `R[∂]`-generating set `S` are equal everywhere. -/
theorem conformalProd_eq_of_span {c₁ c₂ : ConformalProd R A} {S : Set A}
    (hS : Submodule.span R[X] S = ⊤) (h : ∀ x ∈ S, ∀ y ∈ S, c₁ x y = c₂ x y) :
    c₁ = c₂ := by
  have hy : ∀ x ∈ S, ∀ y : A, c₁ x y = c₂ x y := by
    intro x hx
    let M : Submodule R[X] A :=
      { carrier := {y : A | c₁ x y = c₂ x y}
        zero_mem' := by simp
        add_mem' := fun {y₁ y₂} h₁ h₂ ↦ by
          change c₁ x (y₁ + y₂) = c₂ x (y₁ + y₂)
          rw [c₁.map_add_right, c₂.map_add_right, h₁, h₂]
        smul_mem' := fun P {y} hy₀ ↦ by
          change c₁ x (P • y) = c₂ x (P • y)
          rw [c₁.map_poly_right, c₂.map_poly_right, hy₀] }
    have htop : M = ⊤ := top_unique (hS ▸ Submodule.span_le.mpr fun y hyS ↦ h x hx y hyS)
    intro y
    exact Set.eq_univ_iff_forall.mp (congr_arg SetLike.coe htop) y
  refine ConformalProd.ext_apply fun x y ↦ ?_
  let N : Submodule R[X] A :=
    { carrier := {x : A | c₁ x y = c₂ x y}
      zero_mem' := by simp
      add_mem' := fun {x₁ x₂} h₁ h₂ ↦ by
        change c₁ (x₁ + x₂) y = c₂ (x₁ + x₂) y
        rw [c₁.map_add_left, c₂.map_add_left, h₁, h₂]
      smul_mem' := fun P {x₀} hx₀ ↦ by
        change c₁ (P • x₀) y = c₂ (P • x₀) y
        rw [c₁.map_poly_left, c₂.map_poly_left, hx₀] }
  have htop : N = ⊤ := top_unique (hS ▸ Submodule.span_le.mpr fun x₀ hxS ↦ hy x₀ hxS y)
  exact Set.eq_univ_iff_forall.mp (congr_arg SetLike.coe htop) x

/-- Commutativity of a conformal product follows from checking an `R[∂]`-generating set. -/
theorem isCommutative_of_span {c : ConformalProd R A} {S : Set A}
    (hS : Submodule.span R[X] S = ⊤) (h : ∀ x ∈ S, ∀ y ∈ S, c x y = c.op x y) :
    c.IsCommutative := by
  have heq := conformalProd_eq_of_span hS h
  exact ConformalProd.isCommutative_iff.mpr fun x y ↦ congr_fun (DFunLike.congr_fun heq x) y

/-- Skew-symmetry of a conformal bracket follows from checking an `R[∂]`-generating set. -/
theorem isSkewSymmetric_of_span {br : ConformalProd R A} {S : Set A}
    (hS : Submodule.span R[X] S = ⊤) (h : ∀ x ∈ S, ∀ y ∈ S, br x y = -br.op x y) :
    br.IsSkewSymmetric := by
  have heq : br = -br.op := conformalProd_eq_of_span hS fun x hx y hy ↦ by
    rw [ConformalProd.neg_apply]
    exact h x hx y hy
  exact ConformalProd.isSkewSymmetric_iff.mpr fun x y ↦ by
    have hxy := congr_fun (DFunLike.congr_fun heq x) y
    rwa [ConformalProd.neg_apply] at hxy

/-- Predicate on `A → A → A → ConformalSpace R (Fin 2) A` capturing `R`-trilinearity and the
canonical conformal sesquilinear pullout laws `-λ` in argument `1`, `-μ` in argument `2`, and
`∂ + λ + μ` in argument `3`. -/
structure IsStandardTrilinear (F : A → A → A → ConformalSpace R (Fin 2) A) : Prop where
  /-- Additivity in the first argument. -/
  map_add₁ : ∀ x₁ x₂ y z, F (x₁ + x₂) y z = F x₁ y z + F x₂ y z
  /-- Additivity in the second argument. -/
  map_add₂ : ∀ x y₁ y₂ z, F x (y₁ + y₂) z = F x y₁ z + F x y₂ z
  /-- Additivity in the third argument. -/
  map_add₃ : ∀ x y z₁ z₂, F x y (z₁ + z₂) = F x y z₁ + F x y z₂
  /-- `R`-linearity in the first argument. -/
  map_smul₁ : ∀ (r : R) x y z, F (r • x) y z = r • F x y z
  /-- `R`-linearity in the second argument. -/
  map_smul₂ : ∀ (r : R) x y z, F x (r • y) z = r • F x y z
  /-- `R`-linearity in the third argument. -/
  map_smul₃ : ∀ (r : R) x y z, F x y (r • z) = r • F x y z
  /-- Left translation pullout `F (∂ x) y z = -λ F x y z`. -/
  map_partial₁ : ∀ x y z,
    F ((X : R[X]) • x) y z = ConformalSpace.paramEnd (-lam₂ R) (F x y z)
  /-- Middle translation pullout `F x (∂ y) z = -μ F x y z`. -/
  map_partial₂ : ∀ x y z,
    F x ((X : R[X]) • y) z = ConformalSpace.paramEnd (-mu₂ R) (F x y z)
  /-- Right translation pullout `F x y (∂ z) = (∂ + λ + μ) F x y z`. -/
  map_partial₃ : ∀ x y z,
    F x y ((X : R[X]) • z) = ConformalSpace.paramEnd (partial₂ R + lam₂ R + mu₂ R) (F x y z)

/-- Closure of `IsStandardTrilinear` under zero. -/
theorem IsStandardTrilinear.zero :
    IsStandardTrilinear (fun (_ _ _ : A) ↦ (0 : ConformalSpace R (Fin 2) A)) where
  map_add₁ _ _ _ _ := by simp
  map_add₂ _ _ _ _ := by simp
  map_add₃ _ _ _ _ := by simp
  map_smul₁ _ _ _ _ := by simp
  map_smul₂ _ _ _ _ := by simp
  map_smul₃ _ _ _ _ := by simp
  map_partial₁ _ _ _ := by simp
  map_partial₂ _ _ _ := by simp
  map_partial₃ _ _ _ := by simp

/-- Closure of `IsStandardTrilinear` under pointwise addition. -/
theorem IsStandardTrilinear.add {F G : A → A → A → ConformalSpace R (Fin 2) A}
    (hF : IsStandardTrilinear F) (hG : IsStandardTrilinear G) :
    IsStandardTrilinear (fun x y z ↦ F x y z + G x y z) where
  map_add₁ x₁ x₂ y z := by rw [hF.map_add₁, hG.map_add₁]; abel
  map_add₂ x y₁ y₂ z := by rw [hF.map_add₂, hG.map_add₂]; abel
  map_add₃ x y z₁ z₂ := by rw [hF.map_add₃, hG.map_add₃]; abel
  map_smul₁ r x y z := by rw [hF.map_smul₁, hG.map_smul₁, smul_add]
  map_smul₂ r x y z := by rw [hF.map_smul₂, hG.map_smul₂, smul_add]
  map_smul₃ r x y z := by rw [hF.map_smul₃, hG.map_smul₃, smul_add]
  map_partial₁ x y z := by rw [hF.map_partial₁, hG.map_partial₁, LinearMap.map_add]
  map_partial₂ x y z := by rw [hF.map_partial₂, hG.map_partial₂, LinearMap.map_add]
  map_partial₃ x y z := by rw [hF.map_partial₃, hG.map_partial₃, LinearMap.map_add]

/-- Closure of `IsStandardTrilinear` under pointwise subtraction. -/
theorem IsStandardTrilinear.sub {F G : A → A → A → ConformalSpace R (Fin 2) A}
    (hF : IsStandardTrilinear F) (hG : IsStandardTrilinear G) :
    IsStandardTrilinear (fun x y z ↦ F x y z - G x y z) where
  map_add₁ x₁ x₂ y z := by rw [hF.map_add₁, hG.map_add₁]; abel
  map_add₂ x y₁ y₂ z := by rw [hF.map_add₂, hG.map_add₂]; abel
  map_add₃ x y z₁ z₂ := by rw [hF.map_add₃, hG.map_add₃]; abel
  map_smul₁ r x y z := by rw [hF.map_smul₁, hG.map_smul₁, smul_sub]
  map_smul₂ r x y z := by rw [hF.map_smul₂, hG.map_smul₂, smul_sub]
  map_smul₃ r x y z := by rw [hF.map_smul₃, hG.map_smul₃, smul_sub]
  map_partial₁ x y z := by rw [hF.map_partial₁, hG.map_partial₁, LinearMap.map_sub]
  map_partial₂ x y z := by rw [hF.map_partial₂, hG.map_partial₂, LinearMap.map_sub]
  map_partial₃ x y z := by rw [hF.map_partial₃, hG.map_partial₃, LinearMap.map_sub]

/-- Closure of `IsStandardTrilinear` under `ℕ`-scalar multiplication. -/
theorem IsStandardTrilinear.nsmul {F : A → A → A → ConformalSpace R (Fin 2) A}
    (hF : IsStandardTrilinear F) (n : ℕ) :
    IsStandardTrilinear (fun x y z ↦ n • F x y z) where
  map_add₁ x₁ x₂ y z := by rw [hF.map_add₁, smul_add]
  map_add₂ x y₁ y₂ z := by rw [hF.map_add₂, smul_add]
  map_add₃ x y z₁ z₂ := by rw [hF.map_add₃, smul_add]
  map_smul₁ r x y z := by rw [hF.map_smul₁, smul_comm]
  map_smul₂ r x y z := by rw [hF.map_smul₂, smul_comm]
  map_smul₃ r x y z := by rw [hF.map_smul₃, smul_comm]
  map_partial₁ x y z := by rw [hF.map_partial₁, map_nsmul]
  map_partial₂ x y z := by rw [hF.map_partial₂, map_nsmul]
  map_partial₃ x y z := by rw [hF.map_partial₃, map_nsmul]

/-- Right-nested conformal product `x ∘_λ (y *_μ z)` satisfies `IsStandardTrilinear`. -/
theorem isStandardTrilinear_right (c₁ c₂ : ConformalProd R A) :
    IsStandardTrilinear (fun x y z ↦
      c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z))) where
  map_add₁ _ _ _ _ := by simp [map_add]
  map_add₂ _ _ _ _ := by simp [map_add]
  map_add₃ _ _ _ _ := by simp [map_add]
  map_smul₁ r x y z := by rw [ConformalSpace.ofVal_smul_base, LinearMap.map_smul,
    LinearMap.smul_apply]
  map_smul₂ r x y z := by rw [ConformalSpace.ofVal_smul_base, LinearMap.map_smul,
    LinearMap.smul_apply, LinearMap.map_smul]
  map_smul₃ r x y z := by rw [ConformalSpace.ofVal_smul_base, LinearMap.map_smul,
    LinearMap.map_smul]
  map_partial₁ x y z := by rw [LinearMap.map_smul, c₁.evalAt_partial_left]
  map_partial₂ x y z := by
    rw [LinearMap.map_smul, c₂.evalAt_partial_left, c₁.evalAt_paramEnd_right]
    simp [Polynomial.eval₂_neg]
  map_partial₃ x y z := by
    rw [LinearMap.map_smul, c₂.evalAt_partial_right, c₁.evalAt_paramEnd_right]
    congr 2
    simp [Polynomial.eval₂_add, Polynomial.eval₂_X, partial₂_def]

/-- Left-nested conformal product `(x ∘_λ y) *_{λ + μ} z` satisfies `IsStandardTrilinear`. -/
theorem isStandardTrilinear_left (c₁ c₂ : ConformalProd R A) :
    IsStandardTrilinear (fun x y z ↦
      c₂.evalAt (lam₂ R + mu₂ R)
        (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z)) where
  map_add₁ _ _ _ _ := by simp [map_add]
  map_add₂ _ _ _ _ := by simp [map_add]
  map_add₃ _ _ _ _ := by simp [map_add]
  map_smul₁ r x y z := by rw [ConformalSpace.ofVal_smul_base, LinearMap.map_smul,
    LinearMap.smul_apply, LinearMap.map_smul, LinearMap.smul_apply]
  map_smul₂ r x y z := by rw [ConformalSpace.ofVal_smul_base, LinearMap.map_smul,
    LinearMap.map_smul, LinearMap.smul_apply]
  map_smul₃ r x y z := by rw [ConformalSpace.ofVal_smul_base, LinearMap.map_smul]
  map_partial₁ x y z := by
    rw [LinearMap.map_smul, c₁.evalAt_partial_left, c₂.evalAt_paramEnd_left]
    simp [Polynomial.eval₂_neg]
  map_partial₂ x y z := by
    rw [LinearMap.map_smul, c₁.evalAt_partial_right, c₂.evalAt_paramEnd_left]
    congr 2
    simp [Polynomial.eval₂_add, Polynomial.eval₂_X]
  map_partial₃ x y z := by
    rw [LinearMap.map_smul, c₂.evalAt_partial_right]
    congr 2
    rw [partial₂_def]
    ring

/-- Flipped right-nested conformal product `y *_μ (x ∘_λ z)` satisfies `IsStandardTrilinear`. -/
theorem isStandardTrilinear_flip (c₁ c₂ : ConformalProd R A) :
    IsStandardTrilinear (fun x y z ↦
      c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) z))) where
  map_add₁ _ _ _ _ := by simp [map_add]
  map_add₂ _ _ _ _ := by simp [map_add]
  map_add₃ _ _ _ _ := by simp [map_add]
  map_smul₁ r x y z := by rw [ConformalSpace.ofVal_smul_base, LinearMap.map_smul,
    LinearMap.smul_apply, LinearMap.map_smul]
  map_smul₂ r x y z := by rw [ConformalSpace.ofVal_smul_base, LinearMap.map_smul,
    LinearMap.smul_apply]
  map_smul₃ r x y z := by rw [ConformalSpace.ofVal_smul_base, LinearMap.map_smul,
    LinearMap.map_smul]
  map_partial₁ x y z := by
    rw [LinearMap.map_smul, c₁.evalAt_partial_left, c₂.evalAt_paramEnd_right]
    simp [Polynomial.eval₂_neg]
  map_partial₂ x y z := by rw [LinearMap.map_smul, c₂.evalAt_partial_left]
  map_partial₃ x y z := by
    rw [LinearMap.map_smul, c₁.evalAt_partial_right, c₂.evalAt_paramEnd_right]
    congr 2
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, eval₂_C_lam₂, partial₂_def]
    ring

private lemma step_poly_eq {f g : A → ConformalSpace R (Fin 2) A} (Q : (MvPolynomial (Fin 2) R)[X])
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hgadd : ∀ a b, g (a + b) = g a + g b)
    (hfsmul : ∀ (r : R) a, f (r • a) = r • f a) (hgsmul : ∀ (r : R) a, g (r • a) = r • g a)
    (hfX : ∀ a, f ((X : R[X]) • a) = ConformalSpace.paramEnd Q (f a))
    (hgX : ∀ a, g ((X : R[X]) • a) = ConformalSpace.paramEnd Q (g a))
    (P : R[X]) {a : A} (ha : f a = g a) :
    f (P • a) = g (P • a) := by
  induction P using Polynomial.induction_on with
  | C r =>
    rw [Polynomial.C_eq_algebraMap, IsScalarTower.algebraMap_smul, hfsmul, hgsmul, ha]
  | add p q hp hq =>
    rw [add_smul, hfadd, hgadd, hp, hq]
  | monomial n r ih =>
    have hmul : C r * (X : R[X]) ^ (n + 1) = X * (C r * X ^ n) := by ring
    rw [hmul, mul_smul, hfX, hgX, ih]

/-- Two `IsStandardTrilinear` expressions agreeing on an `R[∂]`-generating set `S` are equal
everywhere. -/
theorem trilinear_fin2_eq_of_span {F G : A → A → A → ConformalSpace R (Fin 2) A}
    (hF : IsStandardTrilinear F) (hG : IsStandardTrilinear G) {S : Set A}
    (hS : Submodule.span R[X] S = ⊤)
    (hbase : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, F x y z = G x y z) :
    ∀ x y z : A, F x y z = G x y z := by
  have hz : ∀ x ∈ S, ∀ y ∈ S, ∀ z : A, F x y z = G x y z := by
    intro x hx y hy
    let M : Submodule R[X] A :=
      { carrier := {z : A | F x y z = G x y z}
        zero_mem' := by
          have h1 : F x y 0 = 0 := by simpa using hF.map_smul₃ 0 x y 0
          have h2 : G x y 0 = 0 := by simpa using hG.map_smul₃ 0 x y 0
          exact h1.trans h2.symm
        add_mem' := fun {z₁ z₂} h₁ h₂ ↦ by
          change F x y (z₁ + z₂) = G x y (z₁ + z₂)
          rw [hF.map_add₃, hG.map_add₃, h₁, h₂]
        smul_mem' := fun P {z} hz₀ ↦
          step_poly_eq (f := fun a ↦ F x y a) (g := fun a ↦ G x y a)
            (partial₂ R + lam₂ R + mu₂ R)
            (hF.map_add₃ x y) (hG.map_add₃ x y)
            (fun r ↦ hF.map_smul₃ r x y) (fun r ↦ hG.map_smul₃ r x y)
            (hF.map_partial₃ x y) (hG.map_partial₃ x y) P hz₀ }
    have htop : M = ⊤ := top_unique (hS ▸ Submodule.span_le.mpr fun z hzS ↦ hbase x hx y hy z hzS)
    exact fun z ↦ Set.eq_univ_iff_forall.mp (congr_arg SetLike.coe htop) z
  have hy : ∀ x ∈ S, ∀ y z : A, F x y z = G x y z := by
    intro x hx y z
    let M : Submodule R[X] A :=
      { carrier := {y₀ : A | F x y₀ z = G x y₀ z}
        zero_mem' := by
          have h1 : F x 0 z = 0 := by simpa using hF.map_smul₂ 0 x 0 z
          have h2 : G x 0 z = 0 := by simpa using hG.map_smul₂ 0 x 0 z
          exact h1.trans h2.symm
        add_mem' := fun {y₁ y₂} h₁ h₂ ↦ by
          change F x (y₁ + y₂) z = G x (y₁ + y₂) z
          rw [hF.map_add₂, hG.map_add₂, h₁, h₂]
        smul_mem' := fun P {y₀} hy₀ ↦
          step_poly_eq (f := fun a ↦ F x a z) (g := fun a ↦ G x a z) (-mu₂ R)
            (fun a b ↦ hF.map_add₂ x a b z) (fun a b ↦ hG.map_add₂ x a b z)
            (fun r a ↦ hF.map_smul₂ r x a z) (fun r a ↦ hG.map_smul₂ r x a z)
            (fun a ↦ hF.map_partial₂ x a z) (fun a ↦ hG.map_partial₂ x a z) P hy₀ }
    have htop : M = ⊤ := top_unique (hS ▸ Submodule.span_le.mpr fun y₀ hyS ↦ hz x hx y₀ hyS z)
    exact Set.eq_univ_iff_forall.mp (congr_arg SetLike.coe htop) y
  intro x y z
  let M : Submodule R[X] A :=
    { carrier := {x₀ : A | F x₀ y z = G x₀ y z}
      zero_mem' := by
        have h1 : F 0 y z = 0 := by simpa using hF.map_smul₁ 0 0 y z
        have h2 : G 0 y z = 0 := by simpa using hG.map_smul₁ 0 0 y z
        exact h1.trans h2.symm
      add_mem' := fun {x₁ x₂} h₁ h₂ ↦ by
        change F (x₁ + x₂) y z = G (x₁ + x₂) y z
        rw [hF.map_add₁, hG.map_add₁, h₁, h₂]
      smul_mem' := fun P {x₀} hx₀ ↦
        step_poly_eq (f := fun a ↦ F a y z) (g := fun a ↦ G a y z) (-lam₂ R)
          (fun a b ↦ hF.map_add₁ a b y z) (fun a b ↦ hG.map_add₁ a b y z)
          (fun r a ↦ hF.map_smul₁ r a y z) (fun r a ↦ hG.map_smul₁ r a y z)
          (fun a ↦ hF.map_partial₁ a y z) (fun a ↦ hG.map_partial₁ a y z) P hx₀ }
  have htop : M = ⊤ := top_unique (hS ▸ Submodule.span_le.mpr fun x₀ hxS ↦ hy x₀ hxS y z)
  exact Set.eq_univ_iff_forall.mp (congr_arg SetLike.coe htop) x

/-- Generator reduction for `IsMixedAssociative`. -/
theorem isMixedAssociative_of_span {c₁ c₂ : ConformalProd R A} {S : Set A}
    (hS : Submodule.span R[X] S = ⊤)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (c₂.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      c₂.evalAt (lam₂ R + mu₂ R)
        (c₁.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z)) :
    IsMixedAssociative c₁ c₂ :=
  isMixedAssociative_iff.mpr <|
    trilinear_fin2_eq_of_span (isStandardTrilinear_right c₁ c₂) (isStandardTrilinear_left c₁ c₂)
      hS h

/-- Generator reduction for `ConformalProd.IsAssociative`. -/
theorem isAssociative_of_span {c : ConformalProd R A} {S : Set A}
    (hS : Submodule.span R[X] S = ⊤)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      c.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (c.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      c.evalAt (lam₂ R + mu₂ R)
        (c.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z)) :
    c.IsAssociative :=
  ConformalProd.isAssociative_iff.mpr <| isMixedAssociative_iff.mp (isMixedAssociative_of_span hS h)

/-- Generator reduction for `ConformalProd.IsJacobi`. -/
theorem isJacobi_of_span {br : ConformalProd R A} {S : Set A}
    (hS : Submodule.span R[X] S = ⊤)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      br.evalAt (lam₂ R + mu₂ R)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) +
      br.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) z))) :
    br.IsJacobi :=
  ConformalProd.isJacobi_iff.mpr <|
    trilinear_fin2_eq_of_span (isStandardTrilinear_right br br)
      ((isStandardTrilinear_left br br).add (isStandardTrilinear_flip br br)) hS h

/-- Generator reduction for `IsConformalLeibniz`. -/
theorem isConformalLeibniz_of_span {circ br : ConformalProd R A} {S : Set A}
    (hS : Submodule.span R[X] S = ⊤)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
        (circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
          (ConformalSpace.ofVal R (Fin 2) z)) =
      circ.evalAt (lam₂ R + mu₂ R)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) y))
        (ConformalSpace.ofVal R (Fin 2) z) +
      circ.evalAt (mu₂ R) (ConformalSpace.ofVal R (Fin 2) y)
        (br.evalAt (lam₂ R) (ConformalSpace.ofVal R (Fin 2) x)
          (ConformalSpace.ofVal R (Fin 2) z))) :
    IsConformalLeibniz circ br :=
  isConformalLeibniz_iff.mpr <|
    trilinear_fin2_eq_of_span (isStandardTrilinear_right br circ)
      ((isStandardTrilinear_left br circ).add (isStandardTrilinear_flip br circ)) hS h

end GeneratorReduction

/-! ### 2. Bivariate Polynomial Evaluation `polyEval2` and Free Basis Injectivity -/

section PolyEvalAndBasis

variable {R σ : Type*} [CommRing R]

/-- Ring homomorphism `R[∂][λ] = R[X][X] →+* (MvPolynomial σ R)[X]` evaluating `∂` (`C X`) at `D`
and `λ` (`X`) at `P`, defined as `(f.eval₂ (mapRingHom C) P).eval₂ C D`. When `P` is pure-spectral
(`P.eval₂ C D = P`), this sends `C X ↦ D` and `X ↦ P`. -/
def polyEval2 (D P : (MvPolynomial σ R)[X]) : R[X][X] →+* (MvPolynomial σ R)[X] :=
  (Polynomial.eval₂RingHom Polynomial.C D).comp
    (Polynomial.eval₂RingHom (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial σ R)) P)

theorem polyEval2_apply (D P : (MvPolynomial σ R)[X]) (f : R[X][X]) :
    polyEval2 D P f =
      (f.eval₂ (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial σ R)) P).eval₂
        Polynomial.C D := by
  rfl

@[simp]
theorem polyEval2_X_self (P : (MvPolynomial σ R)[X]) (f : R[X][X]) :
    f.eval₂ (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial σ R)) P =
      polyEval2 Polynomial.X P f := by
  rw [polyEval2_apply, Polynomial.eval₂_C_X]

@[simp]
theorem eval₂_C_polyEval2 (D P : (MvPolynomial σ R)[X]) (f : R[X][X]) :
    (polyEval2 Polynomial.X P f).eval₂ Polynomial.C D = polyEval2 D P f := by
  rw [← polyEval2_X_self, polyEval2_apply]

@[simp]
theorem polyEval2_C_X (D P : (MvPolynomial σ R)[X]) :
    polyEval2 D P (C (X : R[X])) = D := by
  simp [polyEval2_apply, Polynomial.eval₂_C, Polynomial.eval₂_X]

@[simp]
theorem polyEval2_C_C (D P : (MvPolynomial σ R)[X]) (r : R) :
    polyEval2 D P (C (C r)) = C (MvPolynomial.C r) := by
  simp [polyEval2_apply, Polynomial.eval₂_C]

@[simp]
theorem polyEval2_outer_X (D P : (MvPolynomial σ R)[X]) :
    polyEval2 D P (X : R[X][X]) = P.eval₂ Polynomial.C D := by
  simp [polyEval2_apply, Polynomial.eval₂_X]

theorem evalPolyModuleAt_smul_single_zero {A : Type*} [AddCommGroup A] [Module R A] [Module R[X] A]
    [IsScalarTower R R[X] A] (P : (MvPolynomial σ R)[X]) (f : R[X][X]) (a : A) :
    evalPolyModuleAt P (f • PolynomialModule.single R[X] 0 a) =
      ConformalSpace.paramEnd (polyEval2 Polynomial.X P f) (ConformalSpace.ofVal R σ a) := by
  rw [evalPolyModuleAt_smul_poly, polyEval2_X_self, evalPolyModuleAt_single, pow_zero, map_one,
    one_apply_eq_self]

private lemma coeff_paramEnd_ofVal_one (Q : (MvPolynomial σ R)[X]) (m : σ →₀ ℕ) (k : ℕ) :
    ((ConformalSpace.paramEnd Q (ConformalSpace.ofVal R σ (1 : R[X]))).coeff m).coeff k =
      (Q.coeff k).coeff m := by
  classical
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, ConformalSpace.coeff_add, add_apply,
      Polynomial.coeff_add]
    rw [hp, hq]
    simp only [← MvPolynomial.lcoeff_apply, map_add]
  | monomial j s =>
    rw [ConformalSpace.paramEnd_monomial, ConformalSpace.coeff_smul_poly, smul_apply,
      smul_eq_mul, Polynomial.coeff_monomial_apply]
    induction s using MvPolynomial.induction_on' with
    | add s₁ s₂ hs₁ hs₂ =>
      simp only [ConformalSpace.specSMul_add, ConformalSpace.coeff_add, add_apply,
        mul_add, Polynomial.coeff_add]
      rw [hs₁, hs₂]
      split_ifs
      · simp only [← MvPolynomial.lcoeff_apply, map_add]
      · simp
    | monomial m₀ r =>
      rw [ConformalSpace.ofVal_def, ConformalSpace.specSMul_monomial_single, add_zero,
        ConformalSpace.coeff_single, Finsupp.single_apply]
      have hr : r • (1 : R[X]) = C r := by
        rw [Algebra.smul_def, mul_one]
        rfl
      rw [hr]
      by_cases hm : m = m₀ <;> by_cases hj : k = j
      · subst hm; subst hj
        simp [mul_comm (X ^ _ : R[X])]
      · subst hm
        simp [hj, mul_comm (X ^ _ : R[X])]
      · simp [hm, hj]
      · simp [hm, hj]

/-- Free rank-`1` operator-action injectivity: `Q₁` and `Q₂` agree on `ofVal (1 : R[X])` if and only
if `Q₁ = Q₂` in `(MvPolynomial σ R)[X]`. -/
theorem paramEnd_ofVal_one_inj {Q₁ Q₂ : (MvPolynomial σ R)[X]} :
    ConformalSpace.paramEnd Q₁ (ConformalSpace.ofVal R σ (1 : R[X])) =
      ConformalSpace.paramEnd Q₂ (ConformalSpace.ofVal R σ (1 : R[X])) ↔ Q₁ = Q₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext k m
  rw [← coeff_paramEnd_ofVal_one Q₁ m k, ← coeff_paramEnd_ofVal_one Q₂ m k, h]

variable (R) in
/-- First free `R[∂]`-basis element `L = (1, 0)` of `R[X] × R[X]`. -/
def genL : R[X] × R[X] := (1, 0)

variable (R) in
/-- Second free `R[∂]`-basis element `M = (0, 1)` of `R[X] × R[X]`. -/
def genM : R[X] × R[X] := (0, 1)

theorem genL_def : genL R = (1, 0) := by rfl

theorem genM_def : genM R = (0, 1) := by rfl

/-- The singleton `{(1 : R[X])}` spans `R[X]` as an `R[∂]`-module. -/
theorem span_singleton_one : Submodule.span R[X] ({(1 : R[X])} : Set R[X]) = ⊤ := by
  refine top_unique fun P _ ↦ ?_
  have hP : P = P • (1 : R[X]) := by simp
  rw [hP]
  exact Submodule.smul_mem _ P (Submodule.subset_span rfl)

/-- The pair `{genL R, genM R}` spans `R[X] × R[X]` as an `R[∂]`-module. -/
theorem span_genL_genM : Submodule.span R[X] ({genL R, genM R} : Set (R[X] × R[X])) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  rcases x with ⟨P, Q⟩
  have hPQ : (P, Q) = P • genL R + Q • genM R := by simp [genL_def, genM_def]
  rw [hPQ]
  exact add_mem
    (Submodule.smul_mem _ P (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ Q (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- Free rank-`2` operator-action injectivity: `Q₁(∂) L + Q₂(∂) M = Q₁'(∂) L + Q₂'(∂) M` in
`ConformalSpace R σ (R[X] × R[X])` if and only if `Q₁ = Q₁'` and `Q₂ = Q₂'`. -/
theorem paramEnd_genL_genM_eq_iff {Q₁ Q₂ Q₁' Q₂' : (MvPolynomial σ R)[X]} :
    ConformalSpace.paramEnd Q₁ (ConformalSpace.ofVal R σ (genL R)) +
        ConformalSpace.paramEnd Q₂ (ConformalSpace.ofVal R σ (genM R)) =
      ConformalSpace.paramEnd Q₁' (ConformalSpace.ofVal R σ (genL R)) +
        ConformalSpace.paramEnd Q₂' (ConformalSpace.ofVal R σ (genM R)) ↔
      Q₁ = Q₁' ∧ Q₂ = Q₂' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · have hfst := congr_arg (ConformalSpace.mapLinear (LinearMap.fst R[X] R[X] R[X])) h
    simp only [map_add, ConformalSpace.mapLinear_paramEnd, ConformalSpace.mapLinear_ofVal,
      genL_def, genM_def, LinearMap.fst_apply, map_zero, add_zero] at hfst
    exact paramEnd_ofVal_one_inj.mp hfst
  · have hsnd := congr_arg (ConformalSpace.mapLinear (LinearMap.snd R[X] R[X] R[X])) h
    simp only [map_add, ConformalSpace.mapLinear_paramEnd, ConformalSpace.mapLinear_ofVal,
      genL_def, genM_def, LinearMap.snd_apply, map_zero, zero_add] at hsnd
    exact paramEnd_ofVal_one_inj.mp hsnd

end PolyEvalAndBasis

/-! ### 3. Universal Rank-`1` Conformal Products and the Virasoro Lie Conformal Algebra -/

section Rank1AndVirasoro

variable {R : Type*} [CommRing R]

private lemma c_c_smul_polyModule {A : Type*} [AddCommGroup A] [Module R A] [Module R[X] A]
    [IsScalarTower R R[X] A] (r : R) (q : PolynomialModule R[X] A) :
    (C (C r) : R[X][X]) • q = r • q := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  | single n a =>
    have hmon : (C (C r) : R[X][X]) = Polynomial.monomial 0 (C r) := rfl
    rw [hmon, PolynomialModule.monomial_smul_single, zero_add, Polynomial.C_eq_algebraMap,
      PolynomialModule.single_smul, IsScalarTower.algebraMap_smul]

private def sesquiBilin {A : Type*} [AddCommGroup A] [Module R A] [Module R[X] A]
    [IsScalarTower R R[X] A] (u : PolynomialModule R[X] A) :
    R[X] →ₗ[R] R[X] →ₗ[R] PolynomialModule R[X] A :=
  LinearMap.mk₂ R
    (fun P Q ↦ (P.aeval (-(X : R[X][X])) * Q.aeval (C (X : R[X]) + X)) • u)
    (fun _ _ _ ↦ by simp [add_mul, add_smul])
    (fun r P Q ↦ by
      have hr : r • P = C r * P := by rw [Algebra.smul_def]; rfl
      rw [hr, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_apply,
        ← Polynomial.C_eq_algebraMap, mul_assoc, mul_smul, c_c_smul_polyModule])
    (fun _ _ _ ↦ by simp [mul_add, add_smul])
    (fun r P Q ↦ by
      have hr : r • Q = C r * Q := by rw [Algebra.smul_def]; rfl
      rw [hr, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_apply,
        ← Polynomial.C_eq_algebraMap, mul_left_comm, mul_smul, c_c_smul_polyModule])

private lemma sesquiBilin_partial_left {A : Type*} [AddCommGroup A] [Module R A] [Module R[X] A]
    [IsScalarTower R R[X] A] (u : PolynomialModule R[X] A) (P Q : R[X]) :
    sesquiBilin u (X * P) Q = -(X : R[X][X]) • sesquiBilin u P Q := by
  dsimp [sesquiBilin]
  rw [map_mul, Polynomial.aeval_X, mul_assoc, mul_smul]

private lemma sesquiBilin_partial_right {A : Type*} [AddCommGroup A] [Module R A] [Module R[X] A]
    [IsScalarTower R R[X] A] (u : PolynomialModule R[X] A) (P Q : R[X]) :
    sesquiBilin u P (X * Q) = (C (X : R[X]) + X : R[X][X]) • sesquiBilin u P Q := by
  dsimp [sesquiBilin]
  rw [map_mul, Polynomial.aeval_X, mul_left_comm, mul_smul]

/-- Universal conformal `λ`-product on the free rank-`1` `R[∂]`-module `R[X]` sending `(1, 1)` to
`f(∂, λ) · 1 = f • single R[X] 0 1`. -/
def mkRank1 (f : R[X][X]) : ConformalProd R R[X] where
  toLinearMap := sesquiBilin (f • PolynomialModule.single R[X] 0 (1 : R[X]))
  map_partial_left' P Q := sesquiBilin_partial_left _ P Q
  map_partial_right' P Q := sesquiBilin_partial_right _ P Q

@[simp, grind =]
theorem mkRank1_one_one (f : R[X][X]) :
    mkRank1 f 1 1 = f • PolynomialModule.single R[X] 0 (1 : R[X]) := by
  change sesquiBilin (f • PolynomialModule.single R[X] 0 (1 : R[X])) 1 1 = _
  simp [sesquiBilin]

/-- Uniqueness of conformal `λ`-products on `R[X]`: every `c : ConformalProd R R[X]` equals
`mkRank1 (PolynomialModule.equivPolynomialSelf (c 1 1))`. -/
theorem eq_mkRank1 (c : ConformalProd R R[X]) :
    c = mkRank1 (PolynomialModule.equivPolynomialSelf (c 1 1)) := by
  refine conformalProd_eq_of_span span_singleton_one ?_
  rintro x rfl y rfl
  rw [mkRank1_one_one]
  have h1 : PolynomialModule.equivPolynomialSelf (PolynomialModule.single R[X] 0 (1 : R[X])) = 1 :=
    by simp
  have hsymm := congr_arg PolynomialModule.equivPolynomialSelf.symm
    (show PolynomialModule.equivPolynomialSelf (c 1 1) • (1 : R[X][X]) =
        PolynomialModule.equivPolynomialSelf (c 1 1) by simp)
  rw [LinearEquiv.map_smul, LinearEquiv.symm_apply_apply] at hsymm
  have h1s : PolynomialModule.equivPolynomialSelf.symm (1 : R[X][X]) =
      PolynomialModule.single R[X] 0 (1 : R[X]) := by
    rw [← h1, LinearEquiv.symm_apply_apply]
  rw [h1s] at hsymm
  exact hsymm.symm

theorem mkRank1_evalAt_one {σ : Type*} (f : R[X][X]) (P : (MvPolynomial σ R)[X]) :
    (mkRank1 f).evalAt P (ConformalSpace.ofVal R σ (1 : R[X]))
        (ConformalSpace.ofVal R σ (1 : R[X])) =
      ConformalSpace.paramEnd (polyEval2 Polynomial.X P f)
        (ConformalSpace.ofVal R σ (1 : R[X])) := by
  rw [ConformalProd.evalAt_ofVal, mkRank1_one_one, evalPolyModuleAt_smul_single_zero]

private lemma comp_smul_single_zero {A : Type*} [AddCommGroup A] [Module R[X] A]
    (p f : R[X][X]) (a : A) :
    PolynomialModule.comp p (f • PolynomialModule.single R[X] 0 a) =
      (f.comp p) • PolynomialModule.single R[X] 0 a := by
  rw [PolynomialModule.comp_smul, PolynomialModule.comp_single, pow_zero, one_smul]

variable (R) in
/-- The *Virasoro Lie conformal bracket* `[L_λ L] = (∂ + 2λ) L` on the free rank-`1` `R[∂]`-module
`R[X]`. -/
def virasoroBracket : ConformalProd R R[X] :=
  mkRank1 (C (X : R[X]) + 2 * X)

theorem virasoroBracket_def : virasoroBracket R = mkRank1 (C (X : R[X]) + 2 * X) := by rfl

@[simp, grind =]
theorem virasoroBracket_one_one :
    virasoroBracket R 1 1 =
      (C (X : R[X]) + 2 * X : R[X][X]) • PolynomialModule.single R[X] 0 (1 : R[X]) :=
  mkRank1_one_one _

/-- The Virasoro conformal bracket satisfies skew-symmetry and the conformal Jacobi identity over
every commutative ring `R`. -/
theorem isLieConformal_virasoroBracket : (virasoroBracket R).IsLieConformal := by
  refine ConformalProd.isLieConformal_iff.mpr
    ⟨isSkewSymmetric_of_span span_singleton_one ?_, isJacobi_of_span span_singleton_one ?_⟩
  · rintro x rfl y rfl
    rw [ConformalProd.op_def, virasoroBracket_one_one, comp_smul_single_zero, ← neg_smul]
    congr 1
    rw [transposePoly_def, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, Polynomial.ofNat_comp]
    ring
  · rintro x rfl y rfl z rfl
    simp only [virasoroBracket_def, mkRank1_evalAt_one, ConformalProd.evalAt_paramEnd_right,
      ConformalProd.evalAt_paramEnd_left, eval₂_C_polyEval2, ← mul_apply_eq_comp, ← map_mul,
      ← LinearMap.add_apply, ← map_add]
    rw [paramEnd_ofVal_one_inj]
    simp only [map_add, map_mul, map_ofNat, polyEval2_C_X, polyEval2_outer_X, eval₂_C_lam₂,
      eval₂_C_mu₂, Polynomial.eval₂_add]
    ring

/-- The Virasoro algebra `(R[X], virasoroBracket R)` is a finite Lie conformal algebra. -/
theorem isFiniteLieConformal_virasoroBracket : (virasoroBracket R).IsFiniteLieConformal :=
  ConformalProd.isFiniteLieConformal_iff.mpr
    ⟨Module.Finite.self R[X], isLieConformal_virasoroBracket⟩

end Rank1AndVirasoro

/-! ### 4. Universal Rank-`2` Conformal Products and the `W(a, b)` Lie Conformal Algebra -/

/-- The `8`-polynomial structure constants `(f₁, f₂, g₁, g₂, h₁, h₂, q₁, q₂)` in `R[∂, λ] = R[X][X]`
defining a conformal `λ`-product on the free rank-`2` `R[∂]`-module `R[X] × R[X]` generated by `L`
and `M`:
- `L ∘_λ L = f₁(∂, λ) L + f₂(∂, λ) M`,
- `L ∘_λ M = g₁(∂, λ) L + g₂(∂, λ) M`,
- `M ∘_λ L = h₁(∂, λ) L + h₂(∂, λ) M`,
- `M ∘_λ M = q₁(∂, λ) L + q₂(∂, λ) M`. -/
@[ext]
structure Rank2Coeffs (R : Type*) [CommRing R] where
  /-- Coefficient `f₁(∂, λ)` of `L` in `L ∘_λ L`. -/
  f₁ : R[X][X]
  /-- Coefficient `f₂(∂, λ)` of `M` in `L ∘_λ L`. -/
  f₂ : R[X][X]
  /-- Coefficient `g₁(∂, λ)` of `L` in `L ∘_λ M`. -/
  g₁ : R[X][X]
  /-- Coefficient `g₂(∂, λ)` of `M` in `L ∘_λ M`. -/
  g₂ : R[X][X]
  /-- Coefficient `h₁(∂, λ)` of `L` in `M ∘_λ L`. -/
  h₁ : R[X][X]
  /-- Coefficient `h₂(∂, λ)` of `M` in `M ∘_λ L`. -/
  h₂ : R[X][X]
  /-- Coefficient `q₁(∂, λ)` of `L` in `M ∘_λ M`. -/
  q₁ : R[X][X]
  /-- Coefficient `q₂(∂, λ)` of `M` in `M ∘_λ M`. -/
  q₂ : R[X][X]

section Rank2AndWab

variable {R : Type*} [CommRing R]

private def rank2Elem (u₁ u₂ : R[X][X]) : PolynomialModule R[X] (R[X] × R[X]) :=
  u₁ • PolynomialModule.single R[X] 0 (genL R) + u₂ • PolynomialModule.single R[X] 0 (genM R)

/-- Universal conformal `λ`-product on the free rank-`2` `R[∂]`-module `R[X] × R[X]` determined by
an `8`-tuple `C : Rank2Coeffs R`. -/
def mkRank2 (C₀ : Rank2Coeffs R) : ConformalProd R (R[X] × R[X]) where
  toLinearMap :=
    LinearMap.mk₂ R
      (fun x y ↦
        sesquiBilin (rank2Elem C₀.f₁ C₀.f₂) x.1 y.1 +
          sesquiBilin (rank2Elem C₀.g₁ C₀.g₂) x.1 y.2 +
          sesquiBilin (rank2Elem C₀.h₁ C₀.h₂) x.2 y.1 +
          sesquiBilin (rank2Elem C₀.q₁ C₀.q₂) x.2 y.2)
      (fun x₁ x₂ y ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (fun r x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        smul_add])
      (fun x y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
      (fun r x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add])
  map_partial_left' x y := by
    dsimp
    rw [sesquiBilin_partial_left, sesquiBilin_partial_left, sesquiBilin_partial_left,
      sesquiBilin_partial_left]
    simp only [smul_add]
  map_partial_right' x y := by
    dsimp
    rw [sesquiBilin_partial_right, sesquiBilin_partial_right, sesquiBilin_partial_right,
      sesquiBilin_partial_right]
    simp only [smul_add]

@[simp, grind =]
theorem mkRank2_genL_genL (C₀ : Rank2Coeffs R) :
    mkRank2 C₀ (genL R) (genL R) =
      C₀.f₁ • PolynomialModule.single R[X] 0 (genL R) +
        C₀.f₂ • PolynomialModule.single R[X] 0 (genM R) := by
  change (mkRank2 C₀).toLinearMap (genL R) (genL R) = _
  simp [mkRank2, genL_def, sesquiBilin, rank2Elem]

@[simp, grind =]
theorem mkRank2_genL_genM (C₀ : Rank2Coeffs R) :
    mkRank2 C₀ (genL R) (genM R) =
      C₀.g₁ • PolynomialModule.single R[X] 0 (genL R) +
        C₀.g₂ • PolynomialModule.single R[X] 0 (genM R) := by
  change (mkRank2 C₀).toLinearMap (genL R) (genM R) = _
  simp [mkRank2, genL_def, genM_def, sesquiBilin, rank2Elem]

@[simp, grind =]
theorem mkRank2_genM_genL (C₀ : Rank2Coeffs R) :
    mkRank2 C₀ (genM R) (genL R) =
      C₀.h₁ • PolynomialModule.single R[X] 0 (genL R) +
        C₀.h₂ • PolynomialModule.single R[X] 0 (genM R) := by
  change (mkRank2 C₀).toLinearMap (genM R) (genL R) = _
  simp [mkRank2, genL_def, genM_def, sesquiBilin, rank2Elem]

@[simp, grind =]
theorem mkRank2_genM_genM (C₀ : Rank2Coeffs R) :
    mkRank2 C₀ (genM R) (genM R) =
      C₀.q₁ • PolynomialModule.single R[X] 0 (genL R) +
        C₀.q₂ • PolynomialModule.single R[X] 0 (genM R) := by
  change (mkRank2 C₀).toLinearMap (genM R) (genM R) = _
  simp [mkRank2, genM_def, sesquiBilin, rank2Elem]

theorem mkRank2_evalAt_genL_genL {σ : Type*} (C₀ : Rank2Coeffs R) (P : (MvPolynomial σ R)[X]) :
    (mkRank2 C₀).evalAt P
        (ConformalSpace.ofVal R σ (genL R)) (ConformalSpace.ofVal R σ (genL R)) =
      ConformalSpace.paramEnd (polyEval2 Polynomial.X P C₀.f₁)
          (ConformalSpace.ofVal R σ (genL R)) +
        ConformalSpace.paramEnd (polyEval2 Polynomial.X P C₀.f₂)
          (ConformalSpace.ofVal R σ (genM R)) := by
  rw [ConformalProd.evalAt_ofVal, mkRank2_genL_genL, map_add, evalPolyModuleAt_smul_single_zero,
    evalPolyModuleAt_smul_single_zero]

theorem mkRank2_evalAt_genL_genM {σ : Type*} (C₀ : Rank2Coeffs R) (P : (MvPolynomial σ R)[X]) :
    (mkRank2 C₀).evalAt P
        (ConformalSpace.ofVal R σ (genL R)) (ConformalSpace.ofVal R σ (genM R)) =
      ConformalSpace.paramEnd (polyEval2 Polynomial.X P C₀.g₁)
          (ConformalSpace.ofVal R σ (genL R)) +
        ConformalSpace.paramEnd (polyEval2 Polynomial.X P C₀.g₂)
          (ConformalSpace.ofVal R σ (genM R)) := by
  rw [ConformalProd.evalAt_ofVal, mkRank2_genL_genM, map_add, evalPolyModuleAt_smul_single_zero,
    evalPolyModuleAt_smul_single_zero]

theorem mkRank2_evalAt_genM_genL {σ : Type*} (C₀ : Rank2Coeffs R) (P : (MvPolynomial σ R)[X]) :
    (mkRank2 C₀).evalAt P
        (ConformalSpace.ofVal R σ (genM R)) (ConformalSpace.ofVal R σ (genL R)) =
      ConformalSpace.paramEnd (polyEval2 Polynomial.X P C₀.h₁)
          (ConformalSpace.ofVal R σ (genL R)) +
        ConformalSpace.paramEnd (polyEval2 Polynomial.X P C₀.h₂)
          (ConformalSpace.ofVal R σ (genM R)) := by
  rw [ConformalProd.evalAt_ofVal, mkRank2_genM_genL, map_add, evalPolyModuleAt_smul_single_zero,
    evalPolyModuleAt_smul_single_zero]

theorem mkRank2_evalAt_genM_genM {σ : Type*} (C₀ : Rank2Coeffs R) (P : (MvPolynomial σ R)[X]) :
    (mkRank2 C₀).evalAt P
        (ConformalSpace.ofVal R σ (genM R)) (ConformalSpace.ofVal R σ (genM R)) =
      ConformalSpace.paramEnd (polyEval2 Polynomial.X P C₀.q₁)
          (ConformalSpace.ofVal R σ (genL R)) +
        ConformalSpace.paramEnd (polyEval2 Polynomial.X P C₀.q₂)
          (ConformalSpace.ofVal R σ (genM R)) := by
  rw [ConformalProd.evalAt_ofVal, mkRank2_genM_genM, map_add, evalPolyModuleAt_smul_single_zero,
    evalPolyModuleAt_smul_single_zero]

/-- Extract the `8`-polynomial structure constants `Rank2Coeffs R` of any conformal `λ`-product `c`
on `R[X] × R[X]`. -/
def coeffsOfRank2 (c : ConformalProd R (R[X] × R[X])) : Rank2Coeffs R where
  f₁ := PolynomialModule.equivPolynomialSelf
    (PolynomialModule.map R[X] (LinearMap.fst R[X] R[X] R[X]) (c (genL R) (genL R)))
  f₂ := PolynomialModule.equivPolynomialSelf
    (PolynomialModule.map R[X] (LinearMap.snd R[X] R[X] R[X]) (c (genL R) (genL R)))
  g₁ := PolynomialModule.equivPolynomialSelf
    (PolynomialModule.map R[X] (LinearMap.fst R[X] R[X] R[X]) (c (genL R) (genM R)))
  g₂ := PolynomialModule.equivPolynomialSelf
    (PolynomialModule.map R[X] (LinearMap.snd R[X] R[X] R[X]) (c (genL R) (genM R)))
  h₁ := PolynomialModule.equivPolynomialSelf
    (PolynomialModule.map R[X] (LinearMap.fst R[X] R[X] R[X]) (c (genM R) (genL R)))
  h₂ := PolynomialModule.equivPolynomialSelf
    (PolynomialModule.map R[X] (LinearMap.snd R[X] R[X] R[X]) (c (genM R) (genL R)))
  q₁ := PolynomialModule.equivPolynomialSelf
    (PolynomialModule.map R[X] (LinearMap.fst R[X] R[X] R[X]) (c (genM R) (genM R)))
  q₂ := PolynomialModule.equivPolynomialSelf
    (PolynomialModule.map R[X] (LinearMap.snd R[X] R[X] R[X]) (c (genM R) (genM R)))

private lemma polyModule_prod_decomp (q : PolynomialModule R[X] (R[X] × R[X])) :
    PolynomialModule.equivPolynomialSelf
        (PolynomialModule.map R[X] (LinearMap.fst R[X] R[X] R[X]) q) •
        PolynomialModule.single R[X] 0 (genL R) +
      PolynomialModule.equivPolynomialSelf
        (PolynomialModule.map R[X] (LinearMap.snd R[X] R[X] R[X]) q) •
        PolynomialModule.single R[X] 0 (genM R) = q := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, add_smul]
    calc _ = (PolynomialModule.equivPolynomialSelf
          (PolynomialModule.map R[X] (LinearMap.fst R[X] R[X] R[X]) x) •
          PolynomialModule.single R[X] 0 (genL R) +
        PolynomialModule.equivPolynomialSelf
          (PolynomialModule.map R[X] (LinearMap.snd R[X] R[X] R[X]) x) •
          PolynomialModule.single R[X] 0 (genM R)) +
        (PolynomialModule.equivPolynomialSelf
          (PolynomialModule.map R[X] (LinearMap.fst R[X] R[X] R[X]) y) •
          PolynomialModule.single R[X] 0 (genL R) +
        PolynomialModule.equivPolynomialSelf
          (PolynomialModule.map R[X] (LinearMap.snd R[X] R[X] R[X]) y) •
          PolynomialModule.single R[X] 0 (genM R)) := by abel
      _ = x + y := by rw [hx, hy]
  | single n w =>
    rcases w with ⟨p₁, p₂⟩
    simp only [PolynomialModule.map_single, LinearMap.fst_apply, LinearMap.snd_apply,
      PolynomialModule.equivPolynomialSelf_apply_eq, PolynomialModule.equivPolynomial_single,
      PolynomialModule.monomial_smul_single, add_zero, genL_def, genM_def, Prod.smul_mk, mul_one,
      mul_zero, smul_eq_mul, ← PolynomialModule.single_add, Prod.mk_add_mk, zero_add]

/-- Every conformal `λ`-product on `R[X] × R[X]` is uniquely represented as
`mkRank2 (coeffsOfRank2 c)`. -/
theorem eq_mkRank2 (c : ConformalProd R (R[X] × R[X])) :
    c = mkRank2 (coeffsOfRank2 c) := by
  refine conformalProd_eq_of_span span_genL_genM ?_
  rintro x (rfl | rfl) y (rfl | rfl)
  · rw [mkRank2_genL_genL]; exact (polyModule_prod_decomp _).symm
  · rw [mkRank2_genL_genM]; exact (polyModule_prod_decomp _).symm
  · rw [mkRank2_genM_genL]; exact (polyModule_prod_decomp _).symm
  · rw [mkRank2_genM_genM]; exact (polyModule_prod_decomp _).symm

/-- The rank-`2` Lie conformal bracket `W(a, b)` on `R[X] × R[X]` generated by `L = (1, 0)` and
`M = (0, 1)` with `[L_λ L] = (∂ + 2λ) L`, `[L_λ M] = (∂ + aλ + b) M`,
`[M_λ L] = ((a - 1)∂ + aλ - b) M`, and `[M_λ M] = 0`. -/
def wabBracket (a b : R) : ConformalProd R (R[X] × R[X]) :=
  mkRank2
    { f₁ := C (X : R[X]) + 2 * X
      f₂ := 0
      g₁ := 0
      g₂ := C (X : R[X]) + C (C a) * X + C (C b)
      h₁ := 0
      h₂ := (C (C a) - 1) * C (X : R[X]) + C (C a) * X - C (C b)
      q₁ := 0
      q₂ := 0 }

theorem wabBracket_def (a b : R) :
    wabBracket a b = mkRank2
      { f₁ := C (X : R[X]) + 2 * X
        f₂ := 0
        g₁ := 0
        g₂ := C (X : R[X]) + C (C a) * X + C (C b)
        h₁ := 0
        h₂ := (C (C a) - 1) * C (X : R[X]) + C (C a) * X - C (C b)
        q₁ := 0
        q₂ := 0 } := by rfl

theorem wabBracket_evalAt_genL_genL {σ : Type*} (a b : R) (P : (MvPolynomial σ R)[X]) :
    (wabBracket a b).evalAt P
        (ConformalSpace.ofVal R σ (genL R)) (ConformalSpace.ofVal R σ (genL R)) =
      ConformalSpace.paramEnd (Polynomial.X + 2 * P) (ConformalSpace.ofVal R σ (genL R)) := by
  rw [wabBracket_def, mkRank2_evalAt_genL_genL]
  dsimp
  rw [map_zero, map_zero, LinearMap.zero_apply, add_zero]
  congr 2
  simp [← polyEval2_X_self, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X]

theorem wabBracket_evalAt_genL_genM {σ : Type*} (a b : R) (P : (MvPolynomial σ R)[X]) :
    (wabBracket a b).evalAt P
        (ConformalSpace.ofVal R σ (genL R)) (ConformalSpace.ofVal R σ (genM R)) =
      ConformalSpace.paramEnd
        (Polynomial.X + C (MvPolynomial.C a) * P + C (MvPolynomial.C b))
        (ConformalSpace.ofVal R σ (genM R)) := by
  rw [wabBracket_def, mkRank2_evalAt_genL_genM]
  dsimp
  rw [map_zero, map_zero, LinearMap.zero_apply, zero_add]
  congr 2
  simp [← polyEval2_X_self, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X]

theorem wabBracket_evalAt_genM_genL {σ : Type*} (a b : R) (P : (MvPolynomial σ R)[X]) :
    (wabBracket a b).evalAt P
        (ConformalSpace.ofVal R σ (genM R)) (ConformalSpace.ofVal R σ (genL R)) =
      ConformalSpace.paramEnd
        ((C (MvPolynomial.C a) - 1) * Polynomial.X + C (MvPolynomial.C a) * P -
          C (MvPolynomial.C b))
        (ConformalSpace.ofVal R σ (genM R)) := by
  rw [wabBracket_def, mkRank2_evalAt_genM_genL]
  dsimp
  rw [map_zero, map_zero, LinearMap.zero_apply, zero_add]
  congr 2
  simp [← polyEval2_X_self, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X]

theorem wabBracket_evalAt_genM_genM {σ : Type*} (a b : R) (P : (MvPolynomial σ R)[X]) :
    (wabBracket a b).evalAt P
        (ConformalSpace.ofVal R σ (genM R)) (ConformalSpace.ofVal R σ (genM R)) = 0 := by
  rw [wabBracket_def, mkRank2_evalAt_genM_genM]
  dsimp
  simp

/-- `(R[X] × R[X], wabBracket a b)` is a Lie conformal algebra over every commutative ring `R` and
parameters `a, b ∈ R`. -/
theorem isLieConformal_wabBracket (a b : R) : (wabBracket a b).IsLieConformal := by
  refine ConformalProd.isLieConformal_iff.mpr
    ⟨isSkewSymmetric_of_span span_genL_genM ?_, isJacobi_of_span span_genL_genM ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl)
    · rw [ConformalProd.op_def, wabBracket_def, mkRank2_genL_genL]
      dsimp
      simp only [zero_smul, add_zero, comp_smul_single_zero, ← neg_smul]
      congr 1
      rw [transposePoly_def, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp, Polynomial.ofNat_comp]
      ring
    · rw [ConformalProd.op_def, wabBracket_def, mkRank2_genL_genM, mkRank2_genM_genL]
      dsimp
      simp only [zero_smul, zero_add, comp_smul_single_zero, ← neg_smul]
      congr 1
      rw [transposePoly_def]
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp, Polynomial.one_comp]
      ring
    · rw [ConformalProd.op_def, wabBracket_def, mkRank2_genM_genL, mkRank2_genL_genM]
      dsimp
      simp only [zero_smul, zero_add, comp_smul_single_zero, ← neg_smul]
      congr 1
      rw [transposePoly_def]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      ring
    · rw [ConformalProd.op_def, wabBracket_def, mkRank2_genM_genM]
      dsimp
      simp
  · rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl)
    · simp only [wabBracket_evalAt_genL_genL, ConformalProd.evalAt_paramEnd_right,
        ConformalProd.evalAt_paramEnd_left, ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply,
        ← map_add]
      congr 2
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_ofNat, eval₂_C_lam₂, eval₂_C_mu₂]
      ring
    · simp only [wabBracket_evalAt_genL_genL, wabBracket_evalAt_genL_genM,
        ConformalProd.evalAt_paramEnd_right, ConformalProd.evalAt_paramEnd_left,
        ← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply, ← map_add]
      congr 2
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C, Polynomial.eval₂_ofNat, eval₂_C_lam₂, eval₂_C_mu₂]
      ring
    · simp only [wabBracket_evalAt_genL_genL, wabBracket_evalAt_genL_genM,
        wabBracket_evalAt_genM_genL, ConformalProd.evalAt_paramEnd_right,
        ConformalProd.evalAt_paramEnd_left, ← mul_apply_eq_comp, ← map_mul,
        ← LinearMap.add_apply, ← map_add]
      congr 2
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one, Polynomial.eval₂_ofNat,
        eval₂_C_lam₂, eval₂_C_mu₂]
      ring
    · simp only [wabBracket_evalAt_genL_genM, wabBracket_evalAt_genM_genM,
        ConformalProd.evalAt_paramEnd_right, ConformalProd.evalAt_paramEnd_left,
        map_zero, add_zero]
    · simp only [wabBracket_evalAt_genL_genL, wabBracket_evalAt_genL_genM,
        wabBracket_evalAt_genM_genL, ConformalProd.evalAt_paramEnd_right,
        ConformalProd.evalAt_paramEnd_left, ← mul_apply_eq_comp, ← map_mul,
        ← LinearMap.add_apply, ← map_add]
      congr 2
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one, Polynomial.eval₂_ofNat,
        eval₂_C_lam₂, eval₂_C_mu₂]
      ring
    · simp only [wabBracket_evalAt_genL_genM, wabBracket_evalAt_genM_genL,
        wabBracket_evalAt_genM_genM, ConformalProd.evalAt_paramEnd_right,
        ConformalProd.evalAt_paramEnd_left, map_zero, add_zero]
    · simp only [wabBracket_evalAt_genM_genL, wabBracket_evalAt_genM_genM,
        ConformalProd.evalAt_paramEnd_right, map_zero, LinearMap.zero_apply, add_zero]
    · simp only [wabBracket_evalAt_genM_genM, map_zero, LinearMap.zero_apply, add_zero]

/-- `(R[X] × R[X], wabBracket a b)` is a finite Lie conformal algebra. -/
theorem isFiniteLieConformal_wabBracket (a b : R) : (wabBracket a b).IsFiniteLieConformal := by
  classical
  exact ConformalProd.isFiniteLieConformal_iff.mpr
    ⟨⟨⟨{genL R, genM R}, by simpa using span_genL_genM⟩⟩, isLieConformal_wabBracket a b⟩

end Rank2AndWab

end ConformalAlgebra
