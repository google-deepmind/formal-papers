module

public import PaperLib.Algebra.Vertex.ConformalAlgebra.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Multi-Parameter Spectral Polynomial Spaces and Operator-Valued Conformal Evaluation

This module develops the multi-parameter spectral polynomial space `ConformalSpace R σ A` with
operator ring `(MvPolynomial σ R)[X]` and operator-valued conformal evaluation `c.evalAt P u v`,
enabling completely algebraic manipulation of nested conformal `λ`-products such as
`a ∘_λ (b ∘_μ c)`, `(a ∘_λ b) ∘_{λ + μ} c`, and conformal transpose shifts `-∂ - P`.

## Main declarations

- `ConformalAlgebra.ConformalSpace`, `ConformalAlgebra.ConformalSpace.single`,
  `ConformalAlgebra.ConformalSpace.ofVal`, `ConformalAlgebra.ConformalSpace.evalZeroAll`,
  `ConformalAlgebra.ConformalSpace.mapLinear`: multi-parameter spectral polynomial space
  `A[λ_i : i ∈ σ]`, constant embedding, evaluation at zero, and `R[∂]`-linear coefficient lift.
- `ConformalAlgebra.ConformalSpace.specSMul`, `ConformalAlgebra.ConformalSpace.paramEnd`,
  `ConformalAlgebra.ConformalSpace.mapSpec`: pure-spectral multiplication, operator action of
  `(MvPolynomial σ R)[X]`, and functorial pure-spectral substitution.
- `ConformalAlgebra.evalPolyModuleAt`, `ConformalAlgebra.ConformalProd.evalAt`,
  `ConformalAlgebra.ConformalProd.evalAt_paramEnd_left`,
  `ConformalAlgebra.ConformalProd.evalAt_paramEnd_right`,
  `ConformalAlgebra.ConformalProd.op_evalAt`, `ConformalAlgebra.ConformalProd.evalAt_congr_left`,
  `ConformalAlgebra.ConformalProd.evalAt_congr_right`,
  `ConformalAlgebra.ConformalProd.mapSpec_evalAt`,
  `ConformalAlgebra.IsConformalDerivation.mapLinear_evalAt`,
  `ConformalAlgebra.ConformalEquiv.mapLinear_evalAt`: operator-valued conformal evaluation, left
  and right operator pullout laws, conformal transpose bridge, parameter congruence, pure-spectral
  compatibility, and derivation/isomorphism transport.

## References

* Lamei Yuan, Hao Fang, *On transposed Poisson conformal algebras*, arXiv:2603.14735 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace ConformalAlgebra

/-! ### 1. Multi-Parameter Spectral Polynomial Space `ConformalSpace` -/

/-- The multi-parameter polynomial module `A[λ_i : i ∈ σ]` of finitely supported `(σ →₀ ℕ)`-indexed
families in `A`, carrying the coefficientwise `R[∂]`-action and operator action of
`(MvPolynomial σ R)[X]`. -/
@[nolint unusedArguments, ext]
structure ConformalSpace (R σ A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- Underlying finitely supported multi-index coefficient map `(σ →₀ ℕ) →₀ A`. -/
  coeff : (σ →₀ ℕ) →₀ A

namespace ConformalSpace

section BasicSpace

variable {R σ A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

instance instZero : Zero (ConformalSpace R σ A) := ⟨⟨0⟩⟩

instance instInhabited : Inhabited (ConformalSpace R σ A) := ⟨0⟩

instance instAdd : Add (ConformalSpace R σ A) := ⟨fun u v ↦ ⟨u.coeff + v.coeff⟩⟩

instance instNeg : Neg (ConformalSpace R σ A) := ⟨fun u ↦ ⟨-u.coeff⟩⟩

instance instSub : Sub (ConformalSpace R σ A) := ⟨fun u v ↦ ⟨u.coeff - v.coeff⟩⟩

instance instSMulNat : SMul ℕ (ConformalSpace R σ A) := ⟨fun n u ↦ ⟨n • u.coeff⟩⟩

instance instSMulInt : SMul ℤ (ConformalSpace R σ A) := ⟨fun z u ↦ ⟨z • u.coeff⟩⟩

instance instSMulR : SMul R (ConformalSpace R σ A) := ⟨fun r u ↦ ⟨r • u.coeff⟩⟩

@[simp, grind =] theorem coeff_zero : (0 : ConformalSpace R σ A).coeff = 0 := by rfl

@[simp, grind =]
theorem coeff_add (u v : ConformalSpace R σ A) : (u + v).coeff = u.coeff + v.coeff := by rfl

@[simp, grind =]
theorem coeff_neg (u : ConformalSpace R σ A) : (-u).coeff = -u.coeff := by rfl

@[simp, grind =]
theorem coeff_sub (u v : ConformalSpace R σ A) : (u - v).coeff = u.coeff - v.coeff := by rfl

@[simp, grind =]
theorem coeff_nsmul (n : ℕ) (u : ConformalSpace R σ A) : (n • u).coeff = n • u.coeff := by rfl

@[simp, grind =]
theorem coeff_zsmul (z : ℤ) (u : ConformalSpace R σ A) : (z • u).coeff = z • u.coeff := by rfl

@[simp, grind =]
theorem coeff_smul_base (r : R) (u : ConformalSpace R σ A) : (r • u).coeff = r • u.coeff := by rfl

instance instAddCommGroup : AddCommGroup (ConformalSpace R σ A) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul n u := n • u
  nsmul_zero _ := by ext; simp
  nsmul_succ n u := by ext; simp [succ_nsmul]
  zsmul z u := z • u
  zsmul_zero' _ := by ext; simp
  zsmul_succ' n u := by ext; simp [Nat.cast_add, add_smul]
  zsmul_neg' n u := by ext; simp [Nat.succ_eq_add_one, Nat.cast_add, add_smul]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  add_comm _ _ := by ext; simp [add_comm]

instance instModuleR : Module R (ConformalSpace R σ A) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

variable (R) in
/-- Monomial constructor `λ^m · a` in `ConformalSpace R σ A`. -/
def single (m : σ →₀ ℕ) (a : A) : ConformalSpace R σ A :=
  ⟨Finsupp.single m a⟩

@[simp, grind =]
theorem coeff_single (m : σ →₀ ℕ) (a : A) : (single R m a).coeff = Finsupp.single m a := by rfl

@[simp]
theorem single_zero (m : σ →₀ ℕ) : single R m (0 : A) = 0 := by ext; simp

@[simp]
theorem single_add (m : σ →₀ ℕ) (a b : A) :
    single R m (a + b) = single R m a + single R m b := by ext; simp

@[simp]
theorem single_neg (m : σ →₀ ℕ) (a : A) : single R m (-a) = -single R m a := by ext; simp

@[simp]
theorem smul_base_single (r : R) (m : σ →₀ ℕ) (a : A) :
    r • single R m a = single R m (r • a) := by ext; simp

/-- Linear induction principle on `ConformalSpace R σ A`. -/
@[induction_eliminator]
theorem induction_linear {motive : ConformalSpace R σ A → Prop} (u : ConformalSpace R σ A)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (single : ∀ m a, motive (single R m a)) : motive u := by
  rcases u with ⟨c⟩
  exact Finsupp.induction_linear c zero (fun f g hf hg ↦ add ⟨f⟩ ⟨g⟩ hf hg)
    (fun m a ↦ single m a)

end BasicSpace

section PolySpace

variable {R σ A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [AddCommGroup B] [Module R B] [Module R[X] B]

instance instSMulPoly : SMul R[X] (ConformalSpace R σ A) := ⟨fun f u ↦ ⟨f • u.coeff⟩⟩

@[simp, grind =]
theorem coeff_smul_poly (f : R[X]) (u : ConformalSpace R σ A) :
    (f • u).coeff = f • u.coeff := by rfl

instance instModulePoly : Module R[X] (ConformalSpace R σ A) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

@[simp]
theorem smul_poly_single (f : R[X]) (m : σ →₀ ℕ) (a : A) :
    f • single R m a = single R m (f • a) := by ext; simp

variable (R σ) in
/-- Constant embedding `A →ₗ[R[X]] ConformalSpace R σ A` sending `a ↦ single 0 a`. -/
def ofVal : A →ₗ[R[X]] ConformalSpace R σ A where
  toFun a := single R 0 a
  map_add' a b := single_add 0 a b
  map_smul' f a := (smul_poly_single f 0 a).symm

theorem ofVal_def (a : A) : ofVal R σ a = single R 0 a := by rfl

@[simp, grind =]
theorem coeff_ofVal_zero (a : A) : (ofVal R σ a).coeff 0 = a := by simp [ofVal_def]

theorem ofVal_injective : Function.Injective (ofVal R σ : A → ConformalSpace R σ A) := by
  intro a b h
  have := congr_arg (fun u ↦ u.coeff 0) h
  simpa using this

@[simp]
theorem ofVal_inj {a b : A} : ofVal R σ a = ofVal R σ b ↔ a = b :=
  ofVal_injective.eq_iff

/-- Evaluation at `λ_i = 0` for all `i ∈ σ`, projecting `ConformalSpace R σ A →ₗ[R[X]] A`. -/
def evalZeroAll : ConformalSpace R σ A →ₗ[R[X]] A where
  toFun u := u.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem evalZeroAll_apply (u : ConformalSpace R σ A) : evalZeroAll u = u.coeff 0 := by rfl

/-- Lift an `R[∂]`-linear map `f : A →ₗ[R[X]] B` coefficientwise to `ConformalSpace R σ`. -/
def mapLinear (f : A →ₗ[R[X]] B) :
    ConformalSpace R σ A →ₗ[R[X]] ConformalSpace R σ B where
  toFun u := ⟨u.coeff.mapRange f f.map_zero⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp, grind =]
theorem mapLinear_single (f : A →ₗ[R[X]] B) (m : σ →₀ ℕ) (a : A) :
    mapLinear f (single R m a) = single R m (f a) := by
  ext; simp [mapLinear]

@[simp, grind =]
theorem mapLinear_ofVal (f : A →ₗ[R[X]] B) (a : A) :
    mapLinear f (ofVal R σ a) = ofVal R σ (f a) :=
  mapLinear_single f 0 a

end PolySpace

section TowerSpace

variable {R σ A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

instance instIsScalarTower : IsScalarTower R R[X] (ConformalSpace R σ A) where
  smul_assoc r f u := by ext; simp [smul_assoc]

theorem ofVal_smul_base (r : R) (a : A) : ofVal R σ (r • a) = r • ofVal R σ a := by
  rw [← IsScalarTower.algebraMap_smul R[X] r a, map_smul, IsScalarTower.algebraMap_smul]

private lemma r_poly_smul_comm (r : R) (f : R[X]) (a : A) : r • (f • a) = f • (r • a) := by
  rw [← IsScalarTower.algebraMap_smul R[X] r (f • a), ← IsScalarTower.algebraMap_smul R[X] r a,
    ← mul_smul, mul_comm, mul_smul]

/-- Action of a pure spectral polynomial `s : MvPolynomial σ R` on `ConformalSpace R σ A` as an
`R[∂]`-linear endomorphism. -/
def specSMul (s : MvPolynomial σ R) : ConformalSpace R σ A →ₗ[R[X]] ConformalSpace R σ A where
  toFun u := ⟨s.coeff.sum fun m₁ r ↦ u.coeff.sum fun m₂ a ↦ Finsupp.single (m₁ + m₂) (r • a)⟩
  map_add' u₁ u₂ := by
    ext : 1
    change (s.coeff.sum fun m₁ r ↦ (u₁.coeff + u₂.coeff).sum fun m₂ a ↦
      Finsupp.single (m₁ + m₂) (r • a)) = _ + _
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun _ _ ↦ ?_
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [smul_add])
  map_smul' f u := by
    ext : 1
    change (s.coeff.sum fun m₁ r ↦ (f • u.coeff).sum fun m₂ a ↦
      Finsupp.single (m₁ + m₂) (r • a)) = f • _
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun m₁ _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun m₂ _ ↦ ?_
    simp [r_poly_smul_comm]

@[simp, grind =]
theorem specSMul_monomial_single (m₁ m₂ : σ →₀ ℕ) (r : R) (a : A) :
    specSMul (MvPolynomial.monomial m₁ r) (single R m₂ a) = single R (m₁ + m₂) (r • a) := by
  ext idx
  have hm : (MvPolynomial.monomial m₁ r).coeff = Finsupp.single m₁ r := rfl
  change ((MvPolynomial.monomial m₁ r).coeff.sum fun k c ↦
    (Finsupp.single m₂ a).sum fun l b ↦ Finsupp.single (k + l) (c • b)) idx = _
  rw [hm]
  simp [Finsupp.sum_single_index]

@[simp]
theorem specSMul_zero (u : ConformalSpace R σ A) :
    specSMul (0 : MvPolynomial σ R) u = 0 := by
  ext idx
  change ((0 : MvPolynomial σ R).coeff.sum fun m₁ r ↦
    u.coeff.sum fun m₂ a ↦ Finsupp.single (m₁ + m₂) (r • a)) idx = 0
  have hz : (0 : MvPolynomial σ R).coeff = 0 := rfl
  rw [hz, Finsupp.sum_zero_index]
  rfl

@[simp]
theorem specSMul_one (u : ConformalSpace R σ A) :
    specSMul (1 : MvPolynomial σ R) u = u := by
  induction u using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single m a =>
    have h1 : (1 : MvPolynomial σ R) = MvPolynomial.monomial 0 1 := rfl
    rw [h1, specSMul_monomial_single, zero_add, one_smul]

@[simp]
theorem specSMul_add (s₁ s₂ : MvPolynomial σ R) (u : ConformalSpace R σ A) :
    specSMul (s₁ + s₂) u = specSMul s₁ u + specSMul s₂ u := by
  ext idx
  have ha : (s₁ + s₂).coeff = s₁.coeff + s₂.coeff := rfl
  change ((s₁ + s₂).coeff.sum fun m₁ r ↦
    u.coeff.sum fun m₂ a ↦ Finsupp.single (m₁ + m₂) (r • a)) idx = _
  rw [ha, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ ↦ by simp [add_smul])]
  rfl

theorem specSMul_mul (s₁ s₂ : MvPolynomial σ R) (u : ConformalSpace R σ A) :
    specSMul (s₁ * s₂) u = specSMul s₁ (specSMul s₂ u) := by
  induction s₁ using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, specSMul_add, specSMul_add, hp, hq]
  | monomial m₁ r₁ =>
    induction s₂ using MvPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, specSMul_add, specSMul_add, map_add, hp, hq]
    | monomial m₂ r₂ =>
      induction u using induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add]; rw [hx, hy]
      | single m₃ a =>
        rw [MvPolynomial.monomial_mul_monomial, specSMul_monomial_single,
          specSMul_monomial_single, specSMul_monomial_single, add_assoc, mul_smul]

@[simp]
theorem specSMul_C (r : R) (u : ConformalSpace R σ A) :
    specSMul (MvPolynomial.C r) u = r • u := by
  induction u using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, smul_add, hx, hy]
  | single m a =>
    have hC : (MvPolynomial.C r : MvPolynomial σ R) = MvPolynomial.monomial 0 r := rfl
    rw [hC, specSMul_monomial_single, zero_add, smul_base_single]

/-- Ring homomorphism `MvPolynomial σ R →+* Module.End R[X] (ConformalSpace R σ A)` sending `s`
to `specSMul s`. -/
def specEndHom : MvPolynomial σ R →+* Module.End R[X] (ConformalSpace R σ A) where
  toFun := specSMul
  map_one' := LinearMap.ext specSMul_one
  map_mul' s₁ s₂ := LinearMap.ext (specSMul_mul s₁ s₂)
  map_zero' := LinearMap.ext specSMul_zero
  map_add' s₁ s₂ := LinearMap.ext (specSMul_add s₁ s₂)

/-- Evaluation of the spectral ring homomorphism agrees with the given spectral action. -/
theorem specEndHom_apply (s : MvPolynomial σ R) (u : ConformalSpace R σ A) :
    specEndHom s u = specSMul s u := by rfl

/-- Ring homomorphism `(MvPolynomial σ R)[X] →+* Module.End R[X] (ConformalSpace R σ A)` sending
pure spectral polynomials `C s` to `specSMul s` and `Polynomial.X` to `∂ = (X : R[X]) • -`. -/
def paramEnd : (MvPolynomial σ R)[X] →+* Module.End R[X] (ConformalSpace R σ A) :=
  Polynomial.eval₂RingHom' specEndHom
    (Algebra.lsmul R[X] R[X] (ConformalSpace R σ A) (X : R[X]))
    (fun s ↦ LinearMap.ext fun u ↦ by
      change specSMul s ((X : R[X]) • u) = (X : R[X]) • specSMul s u
      exact (specSMul s).map_smul (X : R[X]) u)

@[simp, grind =]
theorem paramEnd_C (s : MvPolynomial σ R) (u : ConformalSpace R σ A) :
    paramEnd (Polynomial.C s) u = specSMul s u := by
  change (Polynomial.eval₂ specEndHom
    (Algebra.lsmul R[X] R[X] (ConformalSpace R σ A) (X : R[X])) (Polynomial.C s)) u = _
  simp [specEndHom]

@[simp, grind =]
theorem paramEnd_X (u : ConformalSpace R σ A) :
    paramEnd (Polynomial.X : (MvPolynomial σ R)[X]) u = (X : R[X]) • u := by
  change (Polynomial.eval₂ specEndHom
    (Algebra.lsmul R[X] R[X] (ConformalSpace R σ A) (X : R[X])) Polynomial.X) u = _
  simp

theorem paramEnd_monomial (k : ℕ) (s : MvPolynomial σ R) (u : ConformalSpace R σ A) :
    paramEnd (Polynomial.monomial k s) u = (X ^ k : R[X]) • specSMul s u := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_apply_eq_comp]
  have hpow : ∀ n : ℕ, ∀ v : ConformalSpace R σ A,
      ((paramEnd (Polynomial.X : (MvPolynomial σ R)[X])) ^ n) v = (X ^ n : R[X]) • v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ih, paramEnd_X, ← mul_smul, pow_succ']
  rw [hpow, paramEnd_C, LinearMap.map_smul]

/-- Functorial pure-spectral substitution along an `R`-algebra homomorphism
`φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R`. -/
def mapSpec {τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) :
    ConformalSpace R σ A →ₗ[R[X]] ConformalSpace R τ A where
  toFun u := u.coeff.sum fun m a ↦ specSMul (φ (MvPolynomial.monomial m 1)) (ofVal R τ a)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])
  map_smul' f u := by
    change ((f • u).coeff.sum fun m a ↦ specSMul (φ (MvPolynomial.monomial m 1)) (ofVal R τ a)) =
      f • (u.coeff.sum fun m a ↦ specSMul (φ (MvPolynomial.monomial m 1)) (ofVal R τ a))
    rw [coeff_smul_poly, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun _ _ ↦ ?_
    rw [← LinearMap.map_smul, ← LinearMap.map_smul]

@[simp, grind =]
theorem mapSpec_single {τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (m : σ →₀ ℕ) (a : A) :
    mapSpec φ (single R m a) = specSMul (φ (MvPolynomial.monomial m 1)) (ofVal R τ a) := by
  simp [mapSpec]

@[simp, grind =]
theorem mapSpec_ofVal {τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) (a : A) :
    mapSpec φ (ofVal R σ a) = ofVal R τ a := by
  rw [ofVal_def, mapSpec_single]
  have h1 : MvPolynomial.monomial (0 : σ →₀ ℕ) (1 : R) = 1 := rfl
  rw [h1, map_one, specSMul_one]

theorem mapSpec_specSMul {τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (s : MvPolynomial σ R) (u : ConformalSpace R σ A) :
    mapSpec φ (specSMul s u) = specSMul (φ s) (mapSpec φ u) := by
  induction s using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [specSMul_add, map_add]; rw [hp, hq]
  | monomial m₁ r =>
    induction u using induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m₂ a =>
      rw [specSMul_monomial_single, mapSpec_single, mapSpec_single, ← specSMul_mul, ← map_mul]
      have hmul : MvPolynomial.monomial m₁ r * MvPolynomial.monomial m₂ 1 =
          MvPolynomial.C r * MvPolynomial.monomial (m₁ + m₂) 1 := by
        rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial]
      rw [hmul, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, specSMul_mul,
        specSMul_C, ofVal_smul_base, LinearMap.map_smul_of_tower]

theorem mapSpec_paramEnd {τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (P : (MvPolynomial σ R)[X]) (u : ConformalSpace R σ A) :
    mapSpec φ (paramEnd P u) = paramEnd (P.map φ.toRingHom) (mapSpec φ u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply]
    rw [hp, hq]
  | monomial k s =>
    rw [paramEnd_monomial, LinearMap.map_smul, mapSpec_specSMul, Polynomial.map_monomial,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, paramEnd_monomial]

end TowerSpace

section MapLinearTower

variable {R σ A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A] [AddCommGroup B] [Module R B] [Module R[X] B]
  [IsScalarTower R R[X] B]

theorem mapLinear_specSMul (f : A →ₗ[R[X]] B) (s : MvPolynomial σ R)
    (u : ConformalSpace R σ A) :
    mapLinear f (specSMul s u) = specSMul s (mapLinear f u) := by
  induction s using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [specSMul_add, map_add]; rw [hp, hq]
  | monomial m₁ r =>
    induction u using induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m₂ a =>
      rw [specSMul_monomial_single, mapLinear_single, mapLinear_single, specSMul_monomial_single,
        LinearMap.map_smul_of_tower]

theorem mapLinear_paramEnd (f : A →ₗ[R[X]] B) (P : (MvPolynomial σ R)[X])
    (u : ConformalSpace R σ A) :
    mapLinear f (paramEnd P u) = paramEnd P (mapLinear f u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply]; rw [hp, hq]
  | monomial k s =>
    rw [paramEnd_monomial, LinearMap.map_smul, mapLinear_specSMul, paramEnd_monomial]

end MapLinearTower

end ConformalSpace

/-! ### 2. Operator-Valued Conformal Evaluation, Pullout Laws, and Substitution Bridges -/

section EvalAt

variable {R σ A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- Evaluate a `1`-variable polynomial `q : PolynomialModule R[X] A` at an operator
`P : (MvPolynomial σ R)[X]` in `ConformalSpace R σ A`. -/
def evalPolyModuleAt (P : (MvPolynomial σ R)[X]) :
    PolynomialModule R[X] A →ₗ[R[X]] ConformalSpace R σ A where
  toFun q := q.coeff.sum fun n w ↦ ConformalSpace.paramEnd (P ^ n) (ConformalSpace.ofVal R σ w)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])
  map_smul' f q := by
    have hc : (f • q).coeff = f • q.coeff := rfl
    change ((f • q).coeff.sum fun n w ↦
      ConformalSpace.paramEnd (P ^ n) (ConformalSpace.ofVal R σ w)) =
      f • (q.coeff.sum fun n w ↦ ConformalSpace.paramEnd (P ^ n) (ConformalSpace.ofVal R σ w))
    rw [hc, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun _ _ ↦ ?_
    rw [← LinearMap.map_smul, ← LinearMap.map_smul]

@[simp, grind =]
theorem evalPolyModuleAt_single (P : (MvPolynomial σ R)[X]) (n : ℕ) (w : A) :
    evalPolyModuleAt P (PolynomialModule.single R[X] n w) =
      ConformalSpace.paramEnd (P ^ n) (ConformalSpace.ofVal R σ w) := by
  simp [evalPolyModuleAt]

theorem evalPolyModuleAt_smul_poly (P : (MvPolynomial σ R)[X]) (Q : R[X][X])
    (q : PolynomialModule R[X] A) :
    evalPolyModuleAt P (Q • q) =
      ConformalSpace.paramEnd
        (Q.eval₂ (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial σ R)) P)
        (evalPolyModuleAt P q) := by
  induction Q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [add_smul, Polynomial.eval₂_add, map_add, LinearMap.add_apply]
    rw [h₁, h₂]
  | monomial k f =>
    induction q using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add]; rw [hx, hy]
    | single n w =>
      rw [PolynomialModule.monomial_smul_single, evalPolyModuleAt_single, evalPolyModuleAt_single,
        Polynomial.eval₂_monomial, map_mul, mul_apply_eq_comp]
      have hf : ∀ g : R[X], ∀ u : ConformalSpace R σ A,
          ConformalSpace.paramEnd (Polynomial.mapRingHom MvPolynomial.C g) u = g • u := by
        intro g
        induction g using Polynomial.induction_on' with
        | add g₁ g₂ hg₁ hg₂ =>
          intro u
          simp only [map_add, LinearMap.add_apply, add_smul]
          rw [hg₁, hg₂]
        | monomial j r =>
          intro u
          change ConformalSpace.paramEnd ((Polynomial.monomial j r).map MvPolynomial.C) u = _
          rw [Polynomial.map_monomial, ConformalSpace.paramEnd_monomial,
            ConformalSpace.specSMul_C, ← IsScalarTower.algebraMap_smul R[X] r u, ← mul_smul]
          congr 1
          rw [← Polynomial.C_eq_algebraMap, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
      rw [pow_add, map_mul, mul_apply_eq_comp, hf, (ConformalSpace.ofVal R σ).map_smul,
        (ConformalSpace.paramEnd (P ^ n)).map_smul, (ConformalSpace.paramEnd (P ^ k)).map_smul]

/-- Operator-valued evaluation `u ∘_P v` of `c : ConformalProd R A` at `P : (MvPolynomial σ R)[X]`
on `u, v : ConformalSpace R σ A`. -/
def ConformalProd.evalAt (c : ConformalProd R A) (P : (MvPolynomial σ R)[X]) :
    ConformalSpace R σ A →ₗ[R] ConformalSpace R σ A →ₗ[R] ConformalSpace R σ A :=
  LinearMap.mk₂ R
    (fun u v ↦ u.coeff.sum fun m₁ a ↦ v.coeff.sum fun m₂ b ↦
      ConformalSpace.specSMul (MvPolynomial.monomial (m₁ + m₂) 1) (evalPolyModuleAt P (c a b)))
    (fun _ _ _ ↦
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [Finsupp.sum_add]))
    (fun r u v ↦ by
      change ((r • u.coeff).sum fun m₁ a ↦ v.coeff.sum fun m₂ b ↦
        ConformalSpace.specSMul (MvPolynomial.monomial (m₁ + m₂) 1)
          (evalPolyModuleAt P (c a b))) = _
      rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
      refine Finsupp.sum_congr fun m₁ _ ↦ ?_
      rw [Finsupp.smul_sum]
      refine Finsupp.sum_congr fun m₂ _ ↦ ?_
      rw [c.map_smul_left, ← IsScalarTower.algebraMap_smul R[X] r (c (u.coeff m₁) (v.coeff m₂)),
        LinearMap.map_smul, LinearMap.map_smul, IsScalarTower.algebraMap_smul])
    (fun u v₁ v₂ ↦ by
      change (u.coeff.sum fun m₁ a ↦ (v₁.coeff + v₂.coeff).sum fun m₂ b ↦
        ConformalSpace.specSMul (MvPolynomial.monomial (m₁ + m₂) 1)
          (evalPolyModuleAt P (c a b))) = _
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun _ _ ↦ ?_
      exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (fun r u v ↦ by
      change (u.coeff.sum fun m₁ a ↦ (r • v.coeff).sum fun m₂ b ↦
        ConformalSpace.specSMul (MvPolynomial.monomial (m₁ + m₂) 1)
          (evalPolyModuleAt P (c a b))) = _
      rw [Finsupp.smul_sum]
      refine Finsupp.sum_congr fun m₁ _ ↦ ?_
      rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
      refine Finsupp.sum_congr fun m₂ _ ↦ ?_
      rw [c.map_smul_right, ← IsScalarTower.algebraMap_smul R[X] r (c (u.coeff m₁) (v.coeff m₂)),
        LinearMap.map_smul, LinearMap.map_smul, IsScalarTower.algebraMap_smul])

@[simp, grind =]
theorem ConformalProd.evalAt_single (c : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (m₁ m₂ : σ →₀ ℕ) (a b : A) :
    c.evalAt P (ConformalSpace.single R m₁ a) (ConformalSpace.single R m₂ b) =
      ConformalSpace.specSMul (MvPolynomial.monomial (m₁ + m₂) 1)
        (evalPolyModuleAt P (c a b)) := by
  simp [ConformalProd.evalAt]

@[simp, grind =]
theorem ConformalProd.evalAt_ofVal (c : ConformalProd R A) (P : (MvPolynomial σ R)[X]) (a b : A) :
    c.evalAt P (ConformalSpace.ofVal R σ a) (ConformalSpace.ofVal R σ b) =
      evalPolyModuleAt P (c a b) := by
  rw [ConformalSpace.ofVal_def, ConformalSpace.ofVal_def, c.evalAt_single, add_zero]
  have h1 : MvPolynomial.monomial (0 : σ →₀ ℕ) (1 : R) = 1 := rfl
  rw [h1, ConformalSpace.specSMul_one]

@[simp]
theorem ConformalProd.evalAt_zero_op (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ A) :
    (0 : ConformalProd R A).evalAt P u v = 0 := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy, add_zero]
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy, add_zero]
    | single m₂ b => simp

@[simp]
theorem ConformalProd.evalAt_add_op (c₁ c₂ : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    (c₁ + c₂).evalAt P u v = c₁.evalAt P u v + c₂.evalAt P u v := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]; abel
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]; abel
    | single m₂ b => simp [map_add]

@[simp]
theorem ConformalProd.evalAt_neg_op (c : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    (-c).evalAt P u v = -c.evalAt P u v := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]; abel
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]; abel
    | single m₂ b => simp

@[simp]
theorem ConformalProd.evalAt_sub_op (c₁ c₂ : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    (c₁ - c₂).evalAt P u v = c₁.evalAt P u v - c₂.evalAt P u v := by
  rw [sub_eq_add_neg, evalAt_add_op, evalAt_neg_op, sub_eq_add_neg]

@[simp]
theorem ConformalProd.evalAt_specSMul_left (c : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (s : MvPolynomial σ R) (u v : ConformalSpace R σ A) :
    c.evalAt P (ConformalSpace.specSMul s u) v = ConformalSpace.specSMul s (c.evalAt P u v) := by
  induction s using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [ConformalSpace.specSMul_add, map_add, LinearMap.add_apply]
    rw [hp, hq]
  | monomial m₀ r =>
    induction u using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
    | single m₁ a =>
      induction v using ConformalSpace.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add]; rw [hx, hy]
      | single m₂ b =>
        rw [ConformalSpace.specSMul_monomial_single, ← ConformalSpace.smul_base_single,
          LinearMap.map_smul, LinearMap.smul_apply, c.evalAt_single, c.evalAt_single,
          ← ConformalSpace.specSMul_mul, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc]
        have hmr : MvPolynomial.monomial (m₀ + (m₁ + m₂)) r =
            MvPolynomial.C r * MvPolynomial.monomial (m₀ + (m₁ + m₂)) 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [← ConformalSpace.specSMul_C, ← ConformalSpace.specSMul_mul, ← hmr]

@[simp]
theorem ConformalProd.evalAt_specSMul_right (c : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (s : MvPolynomial σ R) (u v : ConformalSpace R σ A) :
    c.evalAt P u (ConformalSpace.specSMul s v) = ConformalSpace.specSMul s (c.evalAt P u v) := by
  induction s using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [ConformalSpace.specSMul_add, map_add]; rw [hp, hq]
  | monomial m₀ r =>
    induction u using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
    | single m₁ a =>
      induction v using ConformalSpace.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add]; rw [hx, hy]
      | single m₂ b =>
        rw [ConformalSpace.specSMul_monomial_single, ← ConformalSpace.smul_base_single,
          LinearMap.map_smul, c.evalAt_single, c.evalAt_single, ← ConformalSpace.specSMul_mul,
          MvPolynomial.monomial_mul_monomial, mul_one, add_left_comm]
        have hmr : MvPolynomial.monomial (m₀ + (m₁ + m₂)) r =
            MvPolynomial.C r * MvPolynomial.monomial (m₀ + (m₁ + m₂)) 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [← ConformalSpace.specSMul_C, ← ConformalSpace.specSMul_mul, ← hmr]

/-- Left translation pullout `(∂ u) ∘_P v = -P (u ∘_P v)`. -/
@[simp]
theorem ConformalProd.evalAt_partial_left (c : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    c.evalAt P ((X : R[X]) • u) v = ConformalSpace.paramEnd (-P) (c.evalAt P u v) := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, LinearMap.add_apply]; rw [hx, hy]
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m₂ b =>
      rw [ConformalSpace.smul_poly_single, c.evalAt_single, c.evalAt_single, c.map_partial_left,
        evalPolyModuleAt_smul_poly]
      have hev : (-(X : R[X][X])).eval₂
          (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial σ R)) P = -P := by
        simp [Polynomial.eval₂_neg, Polynomial.eval₂_X]
      rw [hev, ← ConformalSpace.paramEnd_C, ← mul_apply_eq_comp, ← map_mul, mul_comm,
        map_mul, mul_apply_eq_comp, ConformalSpace.paramEnd_C]

/-- Right translation pullout `u ∘_P (∂ v) = (∂ + P) (u ∘_P v)`. -/
@[simp]
theorem ConformalProd.evalAt_partial_right (c : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    c.evalAt P u ((X : R[X]) • v) =
      ConformalSpace.paramEnd (Polynomial.X + P) (c.evalAt P u v) := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have hXP : ConformalSpace.paramEnd (Polynomial.X + P) ((c.evalAt P x + c.evalAt P y) v) =
        ConformalSpace.paramEnd (Polynomial.X + P) (c.evalAt P x v) +
          ConformalSpace.paramEnd (Polynomial.X + P) (c.evalAt P y v) := by
      rw [LinearMap.add_apply, LinearMap.map_add]
    rw [map_add, LinearMap.add_apply, hXP, hx, hy]
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [smul_add, ((c.evalAt P) (ConformalSpace.single R m₁ a)).map_add,
        ((c.evalAt P) (ConformalSpace.single R m₁ a)).map_add,
        (ConformalSpace.paramEnd (Polynomial.X + P)).map_add, hx, hy]
    | single m₂ b =>
      rw [ConformalSpace.smul_poly_single, c.evalAt_single, c.evalAt_single, c.map_partial_right,
        evalPolyModuleAt_smul_poly]
      have hev : (C (X : R[X]) + X : R[X][X]).eval₂
          (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial σ R)) P =
          Polynomial.X + P := by
        simp [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [hev, ← ConformalSpace.paramEnd_C, ← mul_apply_eq_comp, ← map_mul, mul_comm,
        map_mul, mul_apply_eq_comp, ConformalSpace.paramEnd_C]

/-- General left operator pullout `(Q(∂) u) ∘_P v = Q(-P) (u ∘_P v)`. -/
theorem ConformalProd.evalAt_paramEnd_left (c : ConformalProd R A) (P Q : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    c.evalAt P (ConformalSpace.paramEnd Q u) v =
      ConformalSpace.paramEnd (Q.eval₂ Polynomial.C (-P)) (c.evalAt P u v) := by
  induction Q using Polynomial.induction_on with
  | C s => simp [Polynomial.eval₂_C]
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, map_add, LinearMap.add_apply]
    rw [hp, hq]
  | monomial n s ih =>
    have hmul : C s * (Polynomial.X : (MvPolynomial σ R)[X]) ^ (n + 1) =
        Polynomial.X * (C s * Polynomial.X ^ n) := by ring
    rw [hmul, map_mul, mul_apply_eq_comp, ConformalSpace.paramEnd_X, c.evalAt_partial_left, ih,
      ← mul_apply_eq_comp, ← map_mul]
    congr 2
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X]

/-- General right operator pullout `u ∘_P (Q(∂) v) = Q(∂ + P) (u ∘_P v)`. -/
theorem ConformalProd.evalAt_paramEnd_right (c : ConformalProd R A) (P Q : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    c.evalAt P u (ConformalSpace.paramEnd Q v) =
      ConformalSpace.paramEnd (Q.eval₂ Polynomial.C (Polynomial.X + P)) (c.evalAt P u v) := by
  induction Q using Polynomial.induction_on with
  | C s => simp [Polynomial.eval₂_C]
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, map_add, LinearMap.add_apply]
    rw [hp, hq]
  | monomial n s ih =>
    have hmul : C s * (Polynomial.X : (MvPolynomial σ R)[X]) ^ (n + 1) =
        Polynomial.X * (C s * Polynomial.X ^ n) := by ring
    rw [hmul, map_mul, mul_apply_eq_comp, ConformalSpace.paramEnd_X, c.evalAt_partial_right, ih,
      ← mul_apply_eq_comp, ← map_mul]
    congr 2
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X]

/-- Universal conformal transpose bridge: `(c.op).evalAt P u v = c.evalAt (-∂ - P) v u` for every
operator `P : (MvPolynomial σ R)[X]`. -/
theorem ConformalProd.op_evalAt (c : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    c.op.evalAt P u v = c.evalAt (-Polynomial.X - P) v u := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
    | single m₂ b =>
      rw [c.op.evalAt_single, c.evalAt_single, add_comm m₁ m₂]
      congr 1
      rw [ConformalProd.op_def]
      induction c b a using PolynomialModule.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add]; rw [hx, hy]
      | single n w =>
        rw [PolynomialModule.comp_single, evalPolyModuleAt_smul_poly, evalPolyModuleAt_single,
          evalPolyModuleAt_single, pow_zero, map_one, one_apply_eq_self]
        congr 1
        rw [Polynomial.eval₂_pow]
        congr 1
        rw [transposePoly_def]
        simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_C, Polynomial.eval₂_X]

/-- Rewriting `c.evalAt (-∂ - P) u v` in terms of `c.op.evalAt P v u`. -/
theorem ConformalProd.evalAt_neg_partial_sub (c : ConformalProd R A) (P : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    c.evalAt (-Polynomial.X - P) u v = c.op.evalAt P v u :=
  (c.op_evalAt P v u).symm

/-- Left parameter congruence: if `P₁` and `P₂` agree after `∂ ↦ -Q`, then
`c₂.evalAt Q (c₁.evalAt P₁ u v) w = c₂.evalAt Q (c₁.evalAt P₂ u v) w`. -/
theorem ConformalProd.evalAt_congr_left (c₁ c₂ : ConformalProd R A)
    {P₁ P₂ Q : (MvPolynomial σ R)[X]}
    (hP : P₁.eval₂ Polynomial.C (-Q) = P₂.eval₂ Polynomial.C (-Q))
    (u v w : ConformalSpace R σ A) :
    c₂.evalAt Q (c₁.evalAt P₁ u v) w = c₂.evalAt Q (c₁.evalAt P₂ u v) w := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
    | single m₂ b =>
      rw [c₁.evalAt_single, c₁.evalAt_single, c₂.evalAt_specSMul_left, c₂.evalAt_specSMul_left]
      congr 1
      induction c₁ a b using PolynomialModule.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
      | single n z =>
        rw [evalPolyModuleAt_single, evalPolyModuleAt_single, c₂.evalAt_paramEnd_left,
          c₂.evalAt_paramEnd_left, Polynomial.eval₂_pow, Polynomial.eval₂_pow, hP]

/-- Right parameter congruence: if `P₁` and `P₂` agree after `∂ ↦ ∂ + Q`, then
`c₂.evalAt Q u (c₁.evalAt P₁ v w) = c₂.evalAt Q u (c₁.evalAt P₂ v w)`. -/
theorem ConformalProd.evalAt_congr_right (c₁ c₂ : ConformalProd R A)
    {P₁ P₂ Q : (MvPolynomial σ R)[X]}
    (hP : P₁.eval₂ Polynomial.C (Polynomial.X + Q) = P₂.eval₂ Polynomial.C (Polynomial.X + Q))
    (u v w : ConformalSpace R σ A) :
    c₂.evalAt Q u (c₁.evalAt P₁ v w) = c₂.evalAt Q u (c₁.evalAt P₂ v w) := by
  induction v using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  | single m₁ a =>
    induction w using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m₂ b =>
      rw [c₁.evalAt_single, c₁.evalAt_single, c₂.evalAt_specSMul_right, c₂.evalAt_specSMul_right]
      congr 1
      induction c₁ a b using PolynomialModule.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add]; rw [hx, hy]
      | single n z =>
        rw [evalPolyModuleAt_single, evalPolyModuleAt_single, c₂.evalAt_paramEnd_right,
          c₂.evalAt_paramEnd_right, Polynomial.eval₂_pow, Polynomial.eval₂_pow, hP]

/-- Pure-spectral substitution commutes with `evalAt` for every operator `P` (including `-∂`
shifts). -/
theorem ConformalProd.mapSpec_evalAt {τ : Type*} (c : ConformalProd R A)
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) (P : (MvPolynomial σ R)[X])
    (u v : ConformalSpace R σ A) :
    ConformalSpace.mapSpec φ (c.evalAt P u v) =
      c.evalAt (P.map φ.toRingHom) (ConformalSpace.mapSpec φ u) (ConformalSpace.mapSpec φ v) := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m₂ b =>
      rw [c.evalAt_single, ConformalSpace.mapSpec_specSMul, ConformalSpace.mapSpec_single,
        ConformalSpace.mapSpec_single, c.evalAt_specSMul_left, c.evalAt_specSMul_right,
        c.evalAt_ofVal, ← ConformalSpace.specSMul_mul, ← map_mul,
        MvPolynomial.monomial_mul_monomial, mul_one]
      congr 1
      induction c a b using PolynomialModule.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add]; rw [hx, hy]
      | single n w =>
        rw [evalPolyModuleAt_single, evalPolyModuleAt_single, ConformalSpace.mapSpec_paramEnd,
          ConformalSpace.mapSpec_ofVal, Polynomial.map_pow]

/-- Evaluation at `0 : (MvPolynomial σ R)[X]` on `ofVal` embeds `c.zerothProd`. -/
theorem ConformalProd.evalAt_zero_ofVal (c : ConformalProd R A) (a b : A) :
    c.evalAt (0 : (MvPolynomial σ R)[X])
      (ConformalSpace.ofVal R σ a) (ConformalSpace.ofVal R σ b) =
      ConformalSpace.ofVal R σ (c.zerothProd a b) := by
  rw [c.evalAt_ofVal, c.zerothProd_apply]
  have hq : ∀ q : PolynomialModule R[X] A,
      evalPolyModuleAt (0 : (MvPolynomial σ R)[X]) q = ConformalSpace.ofVal R σ (q.coeff 0) := by
    intro q
    induction q using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, PolynomialModule.coeff_add, _root_.add_apply, map_add, hx, hy]
    | single n w =>
      cases n with
      | zero => simp
      | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  exact hq (c a b)

end EvalAt

section TransportEvalAt

variable {R σ A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A] [AddCommGroup B] [Module R B] [Module R[X] B]
  [IsScalarTower R R[X] B]

private lemma mapLinear_evalPolyModuleAt (f : A →ₗ[R[X]] B) (P : (MvPolynomial σ R)[X])
    (q : PolynomialModule R[X] A) :
    ConformalSpace.mapLinear f (evalPolyModuleAt P q) =
      evalPolyModuleAt P (PolynomialModule.map R[X] f q) := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [hx, hy]
  | single n w =>
    rw [evalPolyModuleAt_single, PolynomialModule.map_single, evalPolyModuleAt_single,
      ConformalSpace.mapLinear_paramEnd, ConformalSpace.mapLinear_ofVal]

/-- A conformal derivation `D` acts as a derivation on `c.evalAt P u v` for every operator `P`. -/
theorem IsConformalDerivation.mapLinear_evalAt {c : ConformalProd R A} {D : A →ₗ[R[X]] A}
    (hD : IsConformalDerivation c D) (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ A) :
    ConformalSpace.mapLinear D (c.evalAt P u v) =
      c.evalAt P (ConformalSpace.mapLinear D u) v +
        c.evalAt P u (ConformalSpace.mapLinear D v) := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]; abel
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]; abel
    | single m₂ b =>
      rw [c.evalAt_single, ConformalSpace.mapLinear_specSMul, ConformalSpace.mapLinear_single,
        ConformalSpace.mapLinear_single, c.evalAt_single, c.evalAt_single, ← map_add]
      congr 1
      rw [mapLinear_evalPolyModuleAt, isConformalDerivation_iff.mp hD a b, map_add]

/-- Conformal equivalences commute with `evalAt P` for every operator `P`. -/
theorem ConformalEquiv.mapLinear_evalAt {c₁ : ConformalProd R A} {c₂ : ConformalProd R B}
    (e : ConformalEquiv c₁ c₂) (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ A) :
    ConformalSpace.mapLinear e.toLinearEquiv.toLinearMap (c₁.evalAt P u v) =
      c₂.evalAt P (ConformalSpace.mapLinear e.toLinearEquiv.toLinearMap u)
        (ConformalSpace.mapLinear e.toLinearEquiv.toLinearMap v) := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m₂ b =>
      rw [c₁.evalAt_single, ConformalSpace.mapLinear_specSMul, ConformalSpace.mapLinear_single,
        ConformalSpace.mapLinear_single, c₂.evalAt_single]
      congr 1
      rw [mapLinear_evalPolyModuleAt, e.map_prod' a b]
      rfl

end TransportEvalAt

end ConformalAlgebra
