module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
public import TauCeti.LinearAlgebra.FiniteBilinearModule.OrthogonalGroup

import TauCeti.GroupTheory.Coset.Fiber

/-!
# Finite quadratic Fourier transforms and Weil operators

For a finite quadratic module `(A, q)` with polar bilinear pairing `b`, the complex function space
`A → ℂ` carries the positive-definite Hermitian inner product
`weilInner A f g = ∑ᶠ x : A, conj (f x) * g x` and the canonical `ℂ`-linear operators generating
the finite Weil (metaplectic) representation: charge conjugation `chargeConj`, the quadratic phase
operator `weilT` (with inverse `weilTInv`), the unnormalized bilinear Fourier transform
`weilFourier`, and the normalized Fourier operator `weilS = (√|A|)⁻¹ • weilFourier`.

Without any nondegeneracy hypothesis on `A`, `chargeConj` is an involution commuting with `weilT`,
`weilFourier`, and `weilS`, and `weilT` and `weilFourier` satisfy the universal twisted braid
identity `T_A ∘ 𝓕_A ∘ T_A ∘ 𝓕_A ∘ T_A = G(A, q) • 𝓕_A`. When `A` is nondegenerate, `weilT`,
`weilS`, and `chargeConj` are unitary for `weilInner`, `𝓕_A² = |A| • C_A`, `S_A² = C_A`,
`S_A⁴ = 1`, and `(S_A * T_A) ^ 3 = expCircle (toRatAddCircle 8 (gaussSign A)) • C_A`, so the
projective anomaly vanishes if and only if `gaussSign A = 0`. All four operators commute with the
permutation representation `orthogonalAction` of `orthogonalGroup A`, and for every
quadratic-isotropic subgroup `H ≤ A` with subquotient `Q = H⊥ / H`, isotropic induction
`isotropicInd` and coset averaging `isotropicRes` are mutually adjoint and intertwine the Weil
operators of `A` and `Q`.

## Main declarations

* `weilInner`, `chargeConj`, `chargeConjEquiv`, `weilT`, `weilTInv`, `weilTEquiv`, `weilFourier`,
  `weilS`, `orthogonalAction`, `isotropicInd`, `isotropicRes`: Hermitian pairing, Weil operators,
  `O(A)` permutation representation, and isotropic subquotient intertwiners on `A → ℂ`.
* `weilT_comp_weilFourier_braid`: universal twisted braid identity `T ∘ 𝓕 ∘ T ∘ 𝓕 ∘ T = G(A) • 𝓕`.
* `IsNondegenerate.weilFourier_comp_weilFourier`, `IsNondegenerate.weilS_comp_weilS`,
  `IsNondegenerate.weilS_pow_four`, `IsNondegenerate.weilT_comp_weilS_braid`,
  `IsNondegenerate.weilS_mul_weilT_pow_three`,
  `IsNondegenerate.weilS_mul_weilT_pow_three_eq_chargeConj_iff`,
  `weilS_mul_weilT_pow_three_ne_chargeConj_zmodStandard_two`: Fourier inversion, Plancherel
  unitarity, projective `SL₂(ℤ)` modular relation, `gaussSign = 0` criterion, and `A₁` witness.
* `isotropicRes_orthogonalQuotientMk`, `weilInner_isotropicInd`, `isotropicRes_comp_isotropicInd`,
  `weilFourier_comp_isotropicInd`, `isotropicRes_comp_weilFourier`,
  `IsNondegenerate.weilS_comp_isotropicInd`, `IsNondegenerate.isotropicRes_comp_weilS`:
  coset well-definedness, subquotient adjointness, and Weil intertwining.
-/

public section

open Complex ComplexConjugate
open scoped Real

namespace TauCeti.FiniteQuadraticModule

section WeilInner
variable (A : FiniteQuadraticModule)

/-- The standard positive-definite Hermitian sesquilinear pairing
`∑ᶠ x : A, conj (f x) * g x` on complex-valued functions on `A`. -/
noncomputable def weilInner (f g : A → ℂ) : ℂ :=
  ∑ᶠ x : A, starRingEnd ℂ (f x) * g x

/-- Explicit `finsum` formula defining `weilInner`. -/
theorem weilInner_def (f g : A → ℂ) :
    A.weilInner f g = ∑ᶠ x : A, starRingEnd ℂ (f x) * g x := by rfl

/-- When `A` carries `[Fintype A]`, `weilInner` agrees with the finite sum over `A`. -/
theorem weilInner_eq_sum [Fintype A] (f g : A → ℂ) :
    A.weilInner f g = ∑ x : A, starRingEnd ℂ (f x) * g x :=
  finsum_eq_sum_of_fintype _

/-- `weilInner` vanishes when its first argument is zero. -/
@[simp]
theorem weilInner_zero_left (g : A → ℂ) : A.weilInner 0 g = 0 := by
  cases nonempty_fintype A; simp [weilInner_eq_sum]

/-- `weilInner` vanishes when its second argument is zero. -/
@[simp]
theorem weilInner_zero_right (f : A → ℂ) : A.weilInner f 0 = 0 := by
  cases nonempty_fintype A; simp [weilInner_eq_sum]

/-- `weilInner` is additive in its first argument. -/
theorem weilInner_add_left (f₁ f₂ g : A → ℂ) :
    A.weilInner (f₁ + f₂) g = A.weilInner f₁ g + A.weilInner f₂ g := by
  cases nonempty_fintype A; simp [weilInner_eq_sum, add_mul, Finset.sum_add_distrib]

/-- `weilInner` is additive in its second argument. -/
theorem weilInner_add_right (f g₁ g₂ : A → ℂ) :
    A.weilInner f (g₁ + g₂) = A.weilInner f g₁ + A.weilInner f g₂ := by
  cases nonempty_fintype A; simp [weilInner_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Negating the first argument negates `weilInner`. -/
@[simp]
theorem weilInner_neg_left (f g : A → ℂ) : A.weilInner (-f) g = -A.weilInner f g := by
  cases nonempty_fintype A; simp [weilInner_eq_sum]

/-- Negating the second argument negates `weilInner`. -/
@[simp]
theorem weilInner_neg_right (f g : A → ℂ) : A.weilInner f (-g) = -A.weilInner f g := by
  cases nonempty_fintype A; simp [weilInner_eq_sum]

/-- `weilInner` is conjugate-linear in its first argument. -/
theorem weilInner_smul_left (c : ℂ) (f g : A → ℂ) :
    A.weilInner (c • f) g = starRingEnd ℂ c * A.weilInner f g := by
  cases nonempty_fintype A; simp [weilInner_eq_sum, mul_assoc, Finset.mul_sum]

/-- `weilInner` is `ℂ`-linear in its second argument. -/
theorem weilInner_smul_right (c : ℂ) (f g : A → ℂ) :
    A.weilInner f (c • g) = c * A.weilInner f g := by
  cases nonempty_fintype A; simp [weilInner_eq_sum, mul_left_comm, Finset.mul_sum]

/-- Conjugate-symmetry of `weilInner`. -/
@[simp]
theorem conj_weilInner (f g : A → ℂ) : starRingEnd ℂ (A.weilInner f g) = A.weilInner g f := by
  cases nonempty_fintype A; simp [weilInner_eq_sum, mul_comm]

end WeilInner

section WeilInnerNondegenerate
variable {A : FiniteQuadraticModule}

/-- Positive-definiteness of `weilInner`: the self-pairing vanishes if and only if `f = 0`. -/
@[simp] theorem weilInner_self_eq_zero_iff {f : A → ℂ} : A.weilInner f f = 0 ↔ f = 0 := by
  cases nonempty_fintype A
  have hsum : A.weilInner f f = ((∑ x : A, Complex.normSq (f x) : ℝ) : ℂ) := by
    rw [weilInner_eq_sum, ofReal_sum]
    exact Finset.sum_congr rfl fun x _ ↦ (mul_comm _ _).trans (Complex.mul_conj (f x))
  rw [hsum, ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Complex.normSq_nonneg (f x)]
  simp [funext_iff]

/-- Two functions on `A` are equal when they have equal Hermitian pairings against all test
functions on the left. -/
theorem eq_of_forall_weilInner_left_eq {f g : A → ℂ}
    (h : ∀ φ : A → ℂ, A.weilInner φ f = A.weilInner φ g) : f = g := by
  have h0 : A.weilInner (f - g) (f - g) = 0 := by
    rw [sub_eq_add_neg, weilInner_add_right, weilInner_neg_right, h (f + -g), add_neg_cancel]
  exact sub_eq_zero.mp (weilInner_self_eq_zero_iff.mp h0)
end WeilInnerNondegenerate

/-! ## Charge conjugation, quadratic phase, Fourier operators, and group action -/

section Operators
variable (A : FiniteQuadraticModule)

/-- The charge conjugation operator `(C_A f)(x) = f(-x)` on `A → ℂ`. -/
def chargeConj : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun f x := f (-x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit function formula defining `chargeConj`. -/
theorem chargeConj_def (f : A → ℂ) : A.chargeConj f = fun x ↦ f (-x) := by rfl

/-- Pointwise evaluation `(C_A f)(x) = f(-x)` of charge conjugation. -/
@[simp, grind =]
theorem chargeConj_apply (f : A → ℂ) (x : A) : A.chargeConj f x = f (-x) := by rfl

/-- Charge conjugation is an involution under linear-map composition. -/
@[simp] theorem chargeConj_comp_chargeConj : A.chargeConj ∘ₗ A.chargeConj = LinearMap.id :=
  LinearMap.ext fun f ↦ funext fun x ↦ by simp

/-- Applying charge conjugation twice recovers the original function. -/
@[simp] theorem chargeConj_chargeConj (f : A → ℂ) : A.chargeConj (A.chargeConj f) = f :=
  DFunLike.congr_fun A.chargeConj_comp_chargeConj f

/-- Charge conjugation packaged as a `ℂ`-linear self-equivalence of `A → ℂ`. -/
def chargeConjEquiv : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  LinearEquiv.ofLinearMap A.chargeConj A.chargeConj
    A.chargeConj_comp_chargeConj A.chargeConj_comp_chargeConj

/-- Pointwise evaluation of `chargeConjEquiv`. -/
@[simp, grind =]
theorem chargeConjEquiv_apply (f : A → ℂ) (x : A) : A.chargeConjEquiv f x = f (-x) := by rfl

/-- `chargeConjEquiv` is its own inverse. -/
@[simp] theorem chargeConjEquiv_symm : A.chargeConjEquiv.symm = A.chargeConjEquiv := by rfl

/-- The underlying linear map of `chargeConjEquiv` is `chargeConj`. -/
@[simp] theorem chargeConjEquiv_toLinearMap : A.chargeConjEquiv.toLinearMap = A.chargeConj := by rfl

/-- The quadratic phase operator `(T_A f)(x) = expCircle (q x) * f(x)` on `A → ℂ`. -/
noncomputable def weilT : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun f x := expCircle (A.quadratic x) * f x
  map_add' f g := funext fun x ↦ mul_add _ (f x) (g x)
  map_smul' c f := funext fun x ↦ mul_left_comm _ c (f x)

/-- Explicit function formula defining `weilT`. -/
theorem weilT_def (f : A → ℂ) : A.weilT f = fun x ↦ expCircle (A.quadratic x) * f x := by rfl

/-- Pointwise evaluation `(T_A f)(x) = expCircle (q x) * f(x)` of `weilT`. -/
@[simp, grind =]
theorem weilT_apply (f : A → ℂ) (x : A) : A.weilT f x = expCircle (A.quadratic x) * f x := by rfl

/-- The inverse quadratic phase operator `(T_A⁻¹ f)(x) = expCircle (-q x) * f(x)` on `A → ℂ`. -/
noncomputable def weilTInv : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun f x := expCircle (-A.quadratic x) * f x
  map_add' f g := funext fun x ↦ mul_add _ (f x) (g x)
  map_smul' c f := funext fun x ↦ mul_left_comm _ c (f x)

/-- Explicit function formula defining `weilTInv`. -/
theorem weilTInv_def (f : A → ℂ) : A.weilTInv f = fun x ↦ expCircle (-A.quadratic x) * f x := by rfl

/-- Pointwise evaluation `(T_A⁻¹ f)(x) = expCircle (-q x) * f(x)` of `weilTInv`. -/
@[simp, grind =] theorem weilTInv_apply (f : A → ℂ) (x : A) :
    A.weilTInv f x = expCircle (-A.quadratic x) * f x := by rfl

/-- `weilTInv` is a right inverse to `weilT` without any nondegeneracy assumption. -/
@[simp] theorem weilT_comp_weilTInv : A.weilT ∘ₗ A.weilTInv = LinearMap.id :=
  LinearMap.ext fun f ↦ funext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply, weilT_apply, weilTInv_apply, ← mul_assoc,
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]

/-- `weilTInv` is a left inverse to `weilT` without any nondegeneracy assumption. -/
@[simp] theorem weilTInv_comp_weilT : A.weilTInv ∘ₗ A.weilT = LinearMap.id :=
  LinearMap.ext fun f ↦ funext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply, weilTInv_apply, weilT_apply, ← mul_assoc,
      ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]

/-- The quadratic phase operator packaged as a `ℂ`-linear equivalence on `A → ℂ`. -/
noncomputable def weilTEquiv : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  LinearEquiv.ofLinearMap A.weilT A.weilTInv A.weilT_comp_weilTInv A.weilTInv_comp_weilT

/-- Pointwise evaluation of `weilTEquiv`. -/
@[simp, grind =] theorem weilTEquiv_apply (f : A → ℂ) (x : A) :
    A.weilTEquiv f x = expCircle (A.quadratic x) * f x := by rfl

/-- Pointwise evaluation of `weilTEquiv.symm`. -/
@[simp, grind =] theorem weilTEquiv_symm_apply (f : A → ℂ) (x : A) :
    A.weilTEquiv.symm f x = expCircle (-A.quadratic x) * f x := by rfl

/-- The underlying linear map of `weilTEquiv` is `weilT`. -/
@[simp] theorem weilTEquiv_toLinearMap : A.weilTEquiv.toLinearMap = A.weilT := by rfl

/-- The underlying linear map of `weilTEquiv.symm` is `weilTInv`. -/
@[simp] theorem weilTEquiv_symm_toLinearMap : A.weilTEquiv.symm.toLinearMap = A.weilTInv := by rfl

/-- The unnormalized bilinear Fourier operator
`(𝓕_A f)(x) = ∑ᶠ y : A, expCircle (-b(x, y)) * f(y)` on `A → ℂ`. -/
noncomputable def weilFourier : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun f x := ∑ᶠ y : A, expCircle (-A.toFiniteBilinearModule.pairing x y) * f y
  map_add' f g := funext fun x ↦ by
    cases nonempty_fintype A; simp [finsum_eq_sum_of_fintype, mul_add, Finset.sum_add_distrib]
  map_smul' c f := funext fun x ↦ by
    cases nonempty_fintype A; simp [finsum_eq_sum_of_fintype, mul_left_comm, Finset.mul_sum]

/-- Explicit `finsum` function formula defining `weilFourier`. -/
theorem weilFourier_def (f : A → ℂ) : A.weilFourier f =
    fun x ↦ ∑ᶠ y : A, expCircle (-A.toFiniteBilinearModule.pairing x y) * f y := by rfl

/-- Pointwise evaluation of the unnormalized bilinear Fourier operator `weilFourier`. -/
@[simp, grind =] theorem weilFourier_apply (f : A → ℂ) (x : A) :
    A.weilFourier f x =
      ∑ᶠ y : A, expCircle (-A.toFiniteBilinearModule.pairing x y) * f y := by rfl

/-- When `A` carries `[Fintype A]`, `weilFourier` evaluates as a finite sum over `A`. -/
theorem weilFourier_apply_eq_sum [Fintype A] (f : A → ℂ) (x : A) :
    A.weilFourier f x = ∑ y : A, expCircle (-A.toFiniteBilinearModule.pairing x y) * f y :=
  finsum_eq_sum_of_fintype _

/-- The normalized unitary Weil Fourier operator `S_A = (√|A|)⁻¹ • 𝓕_A` on `A → ℂ`.

Because every `A : FiniteQuadraticModule` is finite and nonempty (witnessed by `0 : A`),
`0 < Nat.card A` holds unconditionally, so `0 < √(Nat.card A)` and `(√(Nat.card A) : ℂ)⁻¹` never
hits totalized division by zero or `Real.sqrt` on negative arguments. -/
noncomputable def weilS : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
  ((√(Nat.card A) : ℂ)⁻¹) • A.weilFourier

/-- Explicit scalar-multiple formula defining `weilS` in terms of `weilFourier`. -/
theorem weilS_def : A.weilS = ((√(Nat.card A) : ℂ)⁻¹) • A.weilFourier := by rfl

/-- Pointwise evaluation of the normalized Weil Fourier operator `weilS`. -/
@[simp, grind =] theorem weilS_apply (f : A → ℂ) (x : A) :
    A.weilS f x =
      (√(Nat.card A) : ℂ)⁻¹ *
        ∑ᶠ y : A, expCircle (-A.toFiniteBilinearModule.pairing x y) * f y := by rfl

/-- The left permutation representation `g ↦ (f ↦ (x ↦ f (g⁻¹ • x)))` of `orthogonalGroup A`
on `A → ℂ`. -/
def orthogonalAction : orthogonalGroup A →* ((A → ℂ) →ₗ[ℂ] (A → ℂ)) where
  toFun g :=
    { toFun := fun f x ↦ f (g⁻¹ • x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun f ↦ funext fun x ↦ by simp
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ funext fun x ↦ by simp [mul_inv_rev, mul_smul]

/-- Explicit function formula defining `orthogonalAction`. -/
theorem orthogonalAction_def (g : orthogonalGroup A) (f : A → ℂ) :
    A.orthogonalAction g f = fun x ↦ f (g⁻¹ • x) := by rfl

/-- Pointwise evaluation `(ρ_A(g) f)(x) = f(g⁻¹ • x)` of `orthogonalAction`. -/
@[simp, grind =] theorem orthogonalAction_apply (g : orthogonalGroup A) (f : A → ℂ) (x : A) :
    A.orthogonalAction g f x = f (g⁻¹ • x) := by rfl

end Operators

section IsotropicOperators
variable (A : FiniteQuadraticModule) {H : AddSubgroup A}

/-- Isotropic subquotient induction `Ind_H^A : (H⊥ / H → ℂ) →ₗ[ℂ] (A → ℂ)`, extending the pullback
along `H⊥ ↠ H⊥ / H` by zero outside `H⊥`. -/
noncomputable def isotropicInd (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun φ x :=
    @dite ℂ (x ∈ A.toFiniteBilinearModule.orthogonalComplement H) (Classical.propDecidable _)
      (fun hx ↦ φ (A.orthogonalQuotientMk H hH ⟨x, hx⟩)) (fun _ ↦ 0)
  map_add' φ ψ := funext fun x ↦ by
    by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H <;> simp [hx]
  map_smul' c φ := funext fun x ↦ by
    by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H <;> simp [hx]

/-- Explicit piecewise formula defining `isotropicInd`. -/
theorem isotropicInd_def (hH : A.IsIsotropic H) (φ : A.orthogonalQuotient H hH → ℂ) (x : A) :
    A.isotropicInd hH φ x =
      @dite ℂ (x ∈ A.toFiniteBilinearModule.orthogonalComplement H) (Classical.propDecidable _)
        (fun hx ↦ φ (A.orthogonalQuotientMk H hH ⟨x, hx⟩)) (fun _ ↦ 0) := by rfl

/-- On an element `x ∈ H⊥`, `isotropicInd` evaluates to `φ (π_H x)`. -/
@[simp]
theorem isotropicInd_apply_of_mem (hH : A.IsIsotropic H) (φ : A.orthogonalQuotient H hH → ℂ)
    {x : A} (hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    A.isotropicInd hH φ x = φ (A.orthogonalQuotientMk H hH ⟨x, hx⟩) := by
  rw [isotropicInd_def, dite_eq_left hx]

/-- Outside `H⊥`, `isotropicInd` vanishes. -/
@[simp]
theorem isotropicInd_apply_of_notMem (hH : A.IsIsotropic H) (φ : A.orthogonalQuotient H hH → ℂ)
    {x : A} (hx : x ∉ A.toFiniteBilinearModule.orthogonalComplement H) :
    A.isotropicInd hH φ x = 0 := by
  rw [isotropicInd_def, dite_eq_right hx]

/-- Isotropic subquotient projection `Res_H^A : (A → ℂ) →ₗ[ℂ] (H⊥ / H → ℂ)`, averaging a function
on `A` along `H`-cosets inside `H⊥`. -/
noncomputable def isotropicRes (hH : A.IsIsotropic H) :
    (A → ℂ) →ₗ[ℂ] (A.orthogonalQuotient H hH → ℂ) where
  toFun f q := ∑ᶠ h : H, f (((A.orthogonalQuotientMk_surjective H hH q).choose : A) + h)
  map_add' f g := funext fun q ↦ by
    cases nonempty_fintype H; simp [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' c f := funext fun q ↦ by
    cases nonempty_fintype H; simp [finsum_eq_sum_of_fintype, Finset.mul_sum]

/-- Explicit coset-sum formula defining `isotropicRes`. -/
theorem isotropicRes_def (hH : A.IsIsotropic H) (f : A → ℂ) (q : A.orthogonalQuotient H hH) :
    A.isotropicRes hH f q =
      ∑ᶠ h : H, f (((A.orthogonalQuotientMk_surjective H hH q).choose : A) + h) := by rfl

/-- Coset averaging `isotropicRes` is well-defined on `H⊥ / H`: on any coset representative
`x ∈ H⊥`, it evaluates to the sum of `f (x + h)` over `h ∈ H`. -/
@[simp]
theorem isotropicRes_orthogonalQuotientMk (hH : A.IsIsotropic H) (f : A → ℂ)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.isotropicRes hH f (A.orthogonalQuotientMk H hH x) = ∑ᶠ h : H, f ((x : A) + h) := by
  cases nonempty_fintype H
  rw [isotropicRes_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  set y := (A.orthogonalQuotientMk_surjective H hH (A.orthogonalQuotientMk H hH x)).choose
  have hy : A.orthogonalQuotientMk H hH y = A.orthogonalQuotientMk H hH x :=
    (A.orthogonalQuotientMk_surjective H hH (A.orthogonalQuotientMk H hH x)).choose_spec
  have hsub : (y : A) - x ∈ H := (A.orthogonalQuotientMk_eq_iff H hH y x).mp hy
  exact Fintype.sum_equiv (Equiv.addLeft (⟨(y : A) - x, hsub⟩ : H)) _ _ fun t ↦
    congrArg f (by dsimp; abel)

/-- When `H` carries `[Fintype H]`, `isotropicRes` evaluates on any coset representative as a finite
sum over `H`. -/
theorem isotropicRes_orthogonalQuotientMk_eq_sum [Fintype H] (hH : A.IsIsotropic H) (f : A → ℂ)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.isotropicRes hH f (A.orthogonalQuotientMk H hH x) = ∑ h : H, f ((x : A) + h) := by
  rw [isotropicRes_orthogonalQuotientMk, finsum_eq_sum_of_fintype]

end IsotropicOperators

/-! ## Universal operator identities and the twisted braid relation -/

section UniversalRelations
variable (A : FiniteQuadraticModule)

/-- Charge conjugation commutes with the quadratic phase operator `weilT`. -/
theorem chargeConj_comp_weilT : A.chargeConj ∘ₗ A.weilT = A.weilT ∘ₗ A.chargeConj :=
  LinearMap.ext fun f ↦ funext fun x ↦ by simp [QuadraticMap.map_neg]

/-- Charge conjugation commutes with the unnormalized Fourier operator `weilFourier`. -/
theorem chargeConj_comp_weilFourier :
    A.chargeConj ∘ₗ A.weilFourier = A.weilFourier ∘ₗ A.chargeConj := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  cases nonempty_fintype A
  simp only [LinearMap.comp_apply, chargeConj_apply, weilFourier_apply_eq_sum,
    FiniteBilinearModule.pairing_neg_left, neg_neg]
  exact Fintype.sum_equiv (Equiv.neg A) _ _ fun y ↦ by simp [FiniteBilinearModule.pairing_neg_right]

/-- Charge conjugation commutes with the normalized Weil Fourier operator `weilS`. -/
theorem chargeConj_comp_weilS : A.chargeConj ∘ₗ A.weilS = A.weilS ∘ₗ A.chargeConj := by
  rw [weilS_def, LinearMap.comp_smul, LinearMap.smul_comp, chargeConj_comp_weilFourier]

/-- **Universal twisted braid identity**: for any (possibly degenerate) finite quadratic module
`(A, q)`, `T_A ∘ 𝓕_A ∘ T_A ∘ 𝓕_A ∘ T_A = G(A, q) • 𝓕_A`. -/
theorem weilT_comp_weilFourier_braid :
    A.weilT ∘ₗ A.weilFourier ∘ₗ A.weilT ∘ₗ A.weilFourier ∘ₗ A.weilT =
      A.gaussSum • A.weilFourier := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  cases nonempty_fintype A
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    weilT_apply, weilFourier_apply_eq_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hquad (y : A) :
      A.quadratic x + (-A.toFiniteBilinearModule.pairing x y) +
        A.quadratic y + (-A.toFiniteBilinearModule.pairing y z) + A.quadratic z =
        A.quadratic (y - (x + z)) + (-A.toFiniteBilinearModule.pairing x z) := by
    have hexp : A.quadratic (y - (x + z)) =
        A.quadratic y + A.quadratic x + A.quadratic z + A.toFiniteBilinearModule.pairing x z -
          A.toFiniteBilinearModule.pairing x y - A.toFiniteBilinearModule.pairing y z := by
      rw [sub_eq_add_neg, QuadraticMap.map_add A.quadratic, QuadraticMap.map_neg A.quadratic,
        QuadraticMap.map_add A.quadratic, polar_eq_pairing, polar_eq_pairing,
        FiniteBilinearModule.pairing_neg_right, FiniteBilinearModule.pairing_add_right,
        A.toFiniteBilinearModule.pairing_comm y x]
      abel
    rw [hexp]; abel
  have hterm (y : A) :
      expCircle (A.quadratic x) * (expCircle (-A.toFiniteBilinearModule.pairing x y) *
        (expCircle (A.quadratic y) * (expCircle (-A.toFiniteBilinearModule.pairing y z) *
          (expCircle (A.quadratic z) * f z)))) =
        expCircle (A.quadratic (y - (x + z))) *
          (expCircle (-A.toFiniteBilinearModule.pairing x z) * f z) := by
    have hmul :
        expCircle (A.quadratic x) * expCircle (-A.toFiniteBilinearModule.pairing x y) *
          expCircle (A.quadratic y) * expCircle (-A.toFiniteBilinearModule.pairing y z) *
          expCircle (A.quadratic z) =
          expCircle (A.quadratic (y - (x + z))) *
            expCircle (-A.toFiniteBilinearModule.pairing x z) := by
      simp only [← AddChar.map_add_eq_mul]; exact congrArg expCircle (hquad y)
    calc _ = (expCircle (A.quadratic x) * expCircle (-A.toFiniteBilinearModule.pairing x y) *
            expCircle (A.quadratic y) * expCircle (-A.toFiniteBilinearModule.pairing y z) *
            expCircle (A.quadratic z)) * f z := by ring
      _ = _ := by rw [hmul, mul_assoc]
  simp_rw [hterm, ← Finset.sum_mul]
  have hshift : ∑ y : A, expCircle (A.quadratic (y - (x + z))) = A.gaussSum := by
    rw [A.gaussSum_eq_sum]
    exact Equiv.sum_comp (Equiv.subRight (x + z)) fun u ↦ expCircle (A.quadratic u)
  rw [hshift]
end UniversalRelations

/-! ## Unitarity, Fourier inversion, Plancherel, and projective `SL₂(ℤ)` relations -/

section UnconditionalUnitarity
variable (A : FiniteQuadraticModule)

/-- `chargeConj` is unitary with respect to `weilInner` without any nondegeneracy assumption. -/
@[simp] theorem weilInner_chargeConj (f g : A → ℂ) :
    A.weilInner (A.chargeConj f) (A.chargeConj g) = A.weilInner f g := by
  cases nonempty_fintype A
  rw [weilInner_eq_sum, weilInner_eq_sum]
  exact Equiv.sum_comp (Equiv.neg A) fun x ↦ starRingEnd ℂ (f x) * g x

/-- `weilT` is unitary with respect to `weilInner` without any nondegeneracy assumption. -/
@[simp] theorem weilInner_weilT (f g : A → ℂ) :
    A.weilInner (A.weilT f) (A.weilT g) = A.weilInner f g := by
  cases nonempty_fintype A
  rw [weilInner_eq_sum, weilInner_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hnorm : starRingEnd ℂ (expCircle (A.quadratic x)) * expCircle (A.quadratic x) = 1 := by
    rw [← expCircle_neg, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  calc starRingEnd ℂ (A.weilT f x) * A.weilT g x
      = (starRingEnd ℂ (expCircle (A.quadratic x)) * expCircle (A.quadratic x)) *
          (starRingEnd ℂ (f x) * g x) := by simp only [weilT_apply, map_mul]; ring
    _ = starRingEnd ℂ (f x) * g x := by rw [hnorm, one_mul]

/-- Unconditional Hermitian adjointness identity for `weilFourier`: the adjoint of `𝓕_A` with
respect to `weilInner` is `𝓕_A ∘ C_A`. -/
theorem weilInner_weilFourier_right (f g : A → ℂ) :
    A.weilInner f (A.weilFourier g) = A.weilInner (A.weilFourier (A.chargeConj f)) g := by
  cases nonempty_fintype A
  rw [weilInner_eq_sum, weilInner_eq_sum]
  simp only [weilFourier_apply_eq_sum, chargeConj_apply, Finset.mul_sum, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hconj :
      ∑ x : A, starRingEnd ℂ (expCircle (-A.toFiniteBilinearModule.pairing y x)) *
          starRingEnd ℂ (f (-x)) =
        ∑ x : A, starRingEnd ℂ (f x) * expCircle (-A.toFiniteBilinearModule.pairing x y) :=
    Fintype.sum_equiv (Equiv.neg A) _ _ fun x ↦ by
      simp only [Equiv.neg_apply, FiniteBilinearModule.pairing_neg_left, neg_neg,
        ← expCircle_neg, A.toFiniteBilinearModule.pairing_comm y x]
      ring
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hconj]

private lemma sqrt_natCard_ne_zero : (√(Nat.card A) : ℂ) ≠ 0 := by
  simp [Nat.card_pos.ne']

private lemma inv_sqrt_natCard_mul_self_mul_natCard :
    (√(Nat.card A) : ℂ)⁻¹ * (√(Nat.card A) : ℂ)⁻¹ * (Nat.card A : ℂ) = 1 := by
  have hsq : (√(Nat.card A) : ℂ) * (√(Nat.card A) : ℂ) = (Nat.card A : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]
  have hne := A.sqrt_natCard_ne_zero
  rw [← hsq]; field_simp
end UnconditionalUnitarity

section ModularRelations
variable {A : FiniteQuadraticModule}

private lemma sum_expCircle_pairing_eq [Fintype A] [DecidableEq A]
    (hA : A.IsNondegenerate) (u : A) :
    ∑ y : A, expCircle (A.toFiniteBilinearModule.pairing u y) =
      if u = 0 then (Nat.card A : ℂ) else 0 := by
  classical
  have h := CharacterModule.sum_expCircle (A.toFiniteBilinearModule.pairing u)
  rw [h, Nat.card_eq_fintype_card]
  exact if_congr ⟨fun hu ↦ FiniteBilinearModule.IsNondegenerate.injective hA
    (hu.trans (map_zero _).symm), fun hu ↦ hu ▸ map_zero _⟩ rfl rfl

/-- **Fourier inversion** for a nondegenerate finite quadratic module: `𝓕_A ∘ 𝓕_A = |A| • C_A`. -/
theorem IsNondegenerate.weilFourier_comp_weilFourier (hA : A.IsNondegenerate) :
    A.weilFourier ∘ₗ A.weilFourier = (Nat.card A : ℂ) • A.chargeConj := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  classical
  cases nonempty_fintype A
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    weilFourier_apply_eq_sum, chargeConj_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (z : A) :
      ∑ y : A, expCircle (-A.toFiniteBilinearModule.pairing x y) *
          (expCircle (-A.toFiniteBilinearModule.pairing y z) * f z) =
        (if z = -x then (Nat.card A : ℂ) else 0) * f z := by
    have hrewrite (y : A) :
        expCircle (-A.toFiniteBilinearModule.pairing x y) *
            (expCircle (-A.toFiniteBilinearModule.pairing y z) * f z) =
          expCircle (A.toFiniteBilinearModule.pairing (-(x + z)) y) * f z := by
      rw [← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      rw [FiniteBilinearModule.pairing_neg_left, FiniteBilinearModule.pairing_add_left,
        A.toFiniteBilinearModule.pairing_comm z y, neg_add]
    simp_rw [hrewrite, ← Finset.sum_mul, sum_expCircle_pairing_eq hA (-(x + z))]
    exact congrArg (· * f z) (if_congr (by rw [neg_eq_zero, add_eq_zero_iff_eq_neg']) rfl rfl)
  simp_rw [hinner]; simp

/-- **Plancherel identity** for the unnormalized Fourier operator on a nondegenerate module:
`weilInner A (𝓕_A f) (𝓕_A g) = |A| * weilInner A f g`. -/
theorem IsNondegenerate.weilInner_weilFourier (hA : A.IsNondegenerate) (f g : A → ℂ) :
    A.weilInner (A.weilFourier f) (A.weilFourier g) = Nat.card A * A.weilInner f g := by
  rw [A.weilInner_weilFourier_right (A.weilFourier f) g, ← LinearMap.comp_apply,
    ← A.chargeConj_comp_weilFourier, LinearMap.comp_apply]
  have hff := DFunLike.congr_fun hA.weilFourier_comp_weilFourier f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hff
  rw [hff, map_smul, chargeConj_chargeConj, weilInner_smul_left, conj_natCast]

/-- **Unitarity of `weilS`** on a nondegenerate finite quadratic module:
`weilInner A (S_A f) (S_A g) = weilInner A f g`. -/
theorem IsNondegenerate.weilInner_weilS (hA : A.IsNondegenerate) (f g : A → ℂ) :
    A.weilInner (A.weilS f) (A.weilS g) = A.weilInner f g := by
  rw [weilS_def, LinearMap.smul_apply, LinearMap.smul_apply, weilInner_smul_left,
    weilInner_smul_right, hA.weilInner_weilFourier, map_inv₀, conj_ofReal, ← mul_assoc,
    ← mul_assoc, A.inv_sqrt_natCard_mul_self_mul_natCard, one_mul]

/-- **Normalized Fourier inversion** on a nondegenerate module: `S_A ∘ S_A = C_A`. -/
theorem IsNondegenerate.weilS_comp_weilS (hA : A.IsNondegenerate) :
    A.weilS ∘ₗ A.weilS = A.chargeConj := by
  rw [weilS_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    hA.weilFourier_comp_weilFourier, smul_smul, A.inv_sqrt_natCard_mul_self_mul_natCard, one_smul]

/-- In `Module.End ℂ (A → ℂ)`, `S_A ^ 2 = C_A` for nondegenerate `A`. -/
theorem IsNondegenerate.weilS_sq (hA : A.IsNondegenerate) : A.weilS ^ 2 = A.chargeConj := by
  rw [sq, Module.End.mul_eq_comp, hA.weilS_comp_weilS]

/-- For a nondegenerate finite quadratic module, `S_A ^ 4 = 1` in `Module.End ℂ (A → ℂ)`. -/
theorem IsNondegenerate.weilS_pow_four (hA : A.IsNondegenerate) : A.weilS ^ 4 = 1 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, hA.weilS_sq, Module.End.mul_eq_comp,
    A.chargeConj_comp_chargeConj, Module.End.one_eq_id]

/-- **Normalized twisted braid identity** on a nondegenerate module:
`T_A ∘ S_A ∘ T_A ∘ S_A ∘ T_A = expCircle (toRatAddCircle 8 (gaussSign A)) • S_A`. -/
theorem IsNondegenerate.weilT_comp_weilS_braid (hA : A.IsNondegenerate) :
    A.weilT ∘ₗ A.weilS ∘ₗ A.weilT ∘ₗ A.weilS ∘ₗ A.weilT =
      expCircle (ZMod.toRatAddCircle 8 A.gaussSign) • A.weilS := by
  have hne := A.sqrt_natCard_ne_zero
  conv_lhs => rw [A.weilS_def]
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
  rw [A.weilT_comp_weilFourier_braid, smul_smul, hA.gaussSum_eq, A.weilS_def, smul_smul]
  congr 1; field_simp

/-- **Projective `SL₂(ℤ)` modular relation** (endomorphism power form): for nondegenerate `A`,
`(S_A * T_A) ^ 3 = expCircle (toRatAddCircle 8 (gaussSign A)) • C_A`. -/
theorem IsNondegenerate.weilS_mul_weilT_pow_three (hA : A.IsNondegenerate) :
    (A.weilS * A.weilT) ^ 3 =
      expCircle (ZMod.toRatAddCircle 8 A.gaussSign) • A.chargeConj := by
  have hassoc : (A.weilS * A.weilT) ^ 3 =
      A.weilS ∘ₗ (A.weilT ∘ₗ A.weilS ∘ₗ A.weilT ∘ₗ A.weilS ∘ₗ A.weilT) :=
    LinearMap.ext fun _ ↦ rfl
  rw [hassoc, hA.weilT_comp_weilS_braid, LinearMap.comp_smul, hA.weilS_comp_weilS]

/-- **Sharp modular anomaly-vanishing criterion**: for a nondegenerate finite quadratic module `A`,
`(S_A * T_A) ^ 3 = C_A` if and only if `gaussSign A = 0` in `ZMod 8`. -/
theorem IsNondegenerate.weilS_mul_weilT_pow_three_eq_chargeConj_iff (hA : A.IsNondegenerate) :
    (A.weilS * A.weilT) ^ 3 = A.chargeConj ↔ A.gaussSign = 0 := by
  rw [hA.weilS_mul_weilT_pow_three]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have heval :
      ((expCircle (ZMod.toRatAddCircle 8 A.gaussSign) • A.chargeConj) (fun _ ↦ 1)) 0 =
        A.chargeConj (fun _ ↦ 1) 0 := by rw [h]
  simpa only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, chargeConj_apply, mul_one,
    expCircle_eq_one_iff, ZMod.toRatAddCircle_eq_zero] using heval

/-- On a metabolic nondegenerate finite quadratic module, `(S_A * T_A) ^ 3 = C_A`. -/
theorem IsNondegenerate.weilS_mul_weilT_pow_three_eq_chargeConj_of_isMetabolic
    (hA : A.IsNondegenerate) (hM : A.IsMetabolic) :
    (A.weilS * A.weilT) ^ 3 = A.chargeConj :=
  hA.weilS_mul_weilT_pow_three_eq_chargeConj_iff.mpr (gaussSign_eq_zero_of_isMetabolic hM)
end ModularRelations

/-- Active nontrivial non-tautology witness on `zmodStandard 2 even_two` (`ℤ/2ℤ` with
`q(x) = x² / 4`, which has `Nontrivial` carrier and `gaussSign = 1`): `(S * T) ^ 3 ≠ C`. -/
theorem weilS_mul_weilT_pow_three_ne_chargeConj_zmodStandard_two :
    ((zmodStandard 2 even_two).weilS * (zmodStandard 2 even_two).weilT) ^ 3 ≠
      (zmodStandard 2 even_two).chargeConj := by
  rw [ne_eq, (isNondegenerate_zmodStandard 2 even_two).weilS_mul_weilT_pow_three_eq_chargeConj_iff,
    gaussSign_zmodStandard_two]
  decide

/-- Active `[Nontrivial]` witnesses exhibiting both anomaly-nonvanishing and anomaly-vanishing
nondegenerate finite quadratic modules in `Type`. -/
theorem exists_nontrivial_weilS_mul_weilT_pow_three_dichotomy :
    (∃ A : FiniteQuadraticModule.{0}, Nontrivial A ∧ A.IsNondegenerate ∧
      (A.weilS * A.weilT) ^ 3 ≠ A.chargeConj) ∧
    (∃ B : FiniteQuadraticModule.{0}, Nontrivial B ∧ B.IsNondegenerate ∧
      (B.weilS * B.weilT) ^ 3 = B.chargeConj) := by
  refine ⟨⟨zmodStandard 2 even_two, inferInstance, isNondegenerate_zmodStandard 2 even_two,
    weilS_mul_weilT_pow_three_ne_chargeConj_zmodStandard_two⟩, ?_⟩
  let A₀ := zmodStandard 2 even_two
  have hA₀ : A₀.IsNondegenerate := isNondegenerate_zmodStandard 2 even_two
  have hB : (A₀.prod A₀.neg).IsNondegenerate :=
    (A₀.isNondegenerate_prod A₀.neg).mpr ⟨hA₀, A₀.isNondegenerate_neg.mpr hA₀⟩
  refine ⟨A₀.prod A₀.neg, inferInstance, hB, hB.weilS_mul_weilT_pow_three_eq_chargeConj_iff.mpr ?_⟩
  rw [gaussSign_prod hA₀ (A₀.isNondegenerate_neg.mpr hA₀), A₀.gaussSign_neg, add_neg_cancel]

/-! ## Equivariance under the orthogonal group `O(A)` -/

section OrthogonalEquivariance
variable (A : FiniteQuadraticModule)

/-- The action of `O(A)` on `A` preserves the polar bilinear pairing. -/
@[simp] theorem pairing_smul (g : orthogonalGroup A) (x y : A) :
    A.toFiniteBilinearModule.pairing (g • x) (g • y) =
      A.toFiniteBilinearModule.pairing x y := by
  rw [← A.polar_eq_pairing, ← A.polar_eq_pairing]
  exact TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup g.property x y

/-- The permutation action of `O(A)` commutes with charge conjugation `chargeConj`. -/
theorem orthogonalAction_comp_chargeConj (g : orthogonalGroup A) :
    A.orthogonalAction g ∘ₗ A.chargeConj = A.chargeConj ∘ₗ A.orthogonalAction g :=
  LinearMap.ext fun f ↦ funext fun x ↦ by simp [smul_neg]

/-- The permutation action of `O(A)` commutes with the quadratic phase operator `weilT`. -/
theorem orthogonalAction_comp_weilT (g : orthogonalGroup A) :
    A.orthogonalAction g ∘ₗ A.weilT = A.weilT ∘ₗ A.orthogonalAction g :=
  LinearMap.ext fun f ↦ funext fun x ↦ by simp [quadratic_smul]

/-- The permutation action of `O(A)` commutes with `weilFourier`. -/
theorem orthogonalAction_comp_weilFourier (g : orthogonalGroup A) :
    A.orthogonalAction g ∘ₗ A.weilFourier = A.weilFourier ∘ₗ A.orthogonalAction g := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  cases nonempty_fintype A
  simp only [LinearMap.comp_apply, orthogonalAction_apply, weilFourier_apply_eq_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun y ↦ ?_
  simp only [MulAction.toPerm_apply, inv_smul_smul]
  rw [← A.pairing_smul g (g⁻¹ • x) y, smul_inv_smul]

/-- The permutation action of `O(A)` commutes with the normalized Weil Fourier operator `weilS`. -/
theorem orthogonalAction_comp_weilS (g : orthogonalGroup A) :
    A.orthogonalAction g ∘ₗ A.weilS = A.weilS ∘ₗ A.orthogonalAction g := by
  rw [weilS_def, LinearMap.comp_smul, LinearMap.smul_comp, orthogonalAction_comp_weilFourier]
end OrthogonalEquivariance

/-! ## Isotropic subquotient intertwining -/

section IsotropicIntertwining
variable (A : FiniteQuadraticModule)

private lemma finsum_eq_finsum_orthogonalComplement (H : AddSubgroup A) (Φ : A → ℂ)
    (hΦ : ∀ x : A, x ∉ A.toFiniteBilinearModule.orthogonalComplement H → Φ x = 0) :
    (∑ᶠ x : A, Φ x) = ∑ᶠ x : A.toFiniteBilinearModule.orthogonalComplement H, Φ x := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype (A.toFiniteBilinearModule.orthogonalComplement H)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hsub := Finset.sum_subtype
    (F := inferInstanceAs (Fintype (A.toFiniteBilinearModule.orthogonalComplement H)))
    (p := fun x : A ↦ x ∈ A.toFiniteBilinearModule.orthogonalComplement H)
    (Finset.univ.filter fun x : A ↦ x ∈ A.toFiniteBilinearModule.orthogonalComplement H)
    (by simp) Φ
  rw [← hsub, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> [rfl; exact hΦ x hx]

variable {H : AddSubgroup A}

private lemma finsum_orthogonalComplement_eq (hH : A.IsIsotropic H)
    (Ψ : A → ℂ) (φ : A.orthogonalQuotient H hH → ℂ)
    (hφ : ∀ x : A.toFiniteBilinearModule.orthogonalComplement H,
      φ (A.orthogonalQuotientMk H hH x) = ∑ᶠ h : H, Ψ ((x : A) + h)) :
    (∑ᶠ x : A.toFiniteBilinearModule.orthogonalComplement H, Ψ x) =
      ∑ᶠ q : A.orthogonalQuotient H hH, φ q := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype H
  cases nonempty_fintype (A.toFiniteBilinearModule.orthogonalComplement H)
  cases nonempty_fintype (A.orthogonalQuotient H hH)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_fiberwise (A.orthogonalQuotientMk H hH) (fun x ↦ Ψ x)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨x₀, rfl⟩ := A.orthogonalQuotientMk_surjective H hH q
  rw [hφ x₀, finsum_eq_sum_of_fintype,
    (A.orthogonalQuotientMk H hH).sum_fiber_eq_sum_ker_add_left rfl (fun x ↦ Ψ x)]
  have hle := hH.le_orthogonalComplement
  let e : (A.orthogonalQuotientMk H hH).ker ≃ H :=
    { toFun := fun t ↦ ⟨(t.val : A), (A.orthogonalQuotientMk_eq_zero_iff H hH t.val).mp t.property⟩
      invFun := fun h ↦ ⟨⟨h.val, hle h.property⟩,
        (A.orthogonalQuotientMk_eq_zero_iff H hH ⟨h.val, hle h.property⟩).mpr h.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma orthogonalQuotientMk_add_mem (hH : A.IsIsotropic H)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) (h : H) :
    A.orthogonalQuotientMk H hH
        ⟨(x : A) + h, (A.toFiniteBilinearModule.orthogonalComplement H).add_mem x.property
          (hH.le_orthogonalComplement h.property)⟩ =
      A.orthogonalQuotientMk H hH x := by
  rw [A.orthogonalQuotientMk_eq_iff H hH]; simpa only [add_sub_cancel_left] using h.property

/-- **Hermitian adjointness of `isotropicInd` and `isotropicRes`**: without any nondegeneracy
assumption on `A`, `⟨Ind_H^A φ, f⟩_A = ⟨φ, Res_H^A f⟩_{H⊥ / H}`. -/
theorem weilInner_isotropicInd (hH : A.IsIsotropic H)
    (φ : A.orthogonalQuotient H hH → ℂ) (f : A → ℂ) :
    A.weilInner (A.isotropicInd hH φ) f =
      (A.orthogonalQuotient H hH).weilInner φ (A.isotropicRes hH f) := by
  rw [weilInner_def, weilInner_def,
    A.finsum_eq_finsum_orthogonalComplement H
      (fun x ↦ starRingEnd ℂ (A.isotropicInd hH φ x) * f x)
      (fun x hx ↦ by rw [A.isotropicInd_apply_of_notMem hH φ hx, map_zero, zero_mul])]
  refine A.finsum_orthogonalComplement_eq hH
    (fun z ↦ starRingEnd ℂ (A.isotropicInd hH φ z) * f z)
    (fun q ↦ starRingEnd ℂ (φ q) * A.isotropicRes hH f q) fun x ↦ ?_
  cases nonempty_fintype H
  rw [A.isotropicRes_orthogonalQuotientMk_eq_sum hH f x, Finset.mul_sum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hmem := (A.toFiniteBilinearModule.orthogonalComplement H).add_mem x.property
    (hH.le_orthogonalComplement h.property)
  rw [A.isotropicInd_apply_of_mem hH φ hmem, A.orthogonalQuotientMk_add_mem hH x h]

/-- Composing `isotropicRes` with `isotropicInd` scales the identity on `H⊥ / H → ℂ` by `|H|`. -/
@[simp] theorem isotropicRes_comp_isotropicInd (hH : A.IsIsotropic H) :
    A.isotropicRes hH ∘ₗ A.isotropicInd hH = (Nat.card H : ℂ) • LinearMap.id := by
  refine LinearMap.ext fun φ ↦ funext fun q ↦ ?_
  cases nonempty_fintype H
  induction q using orthogonalQuotient_induction_on with
  | mk x =>
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul, isotropicRes_orthogonalQuotientMk_eq_sum]
    have hconst (h : H) :
        A.isotropicInd hH φ ((x : A) + h) = φ (A.orthogonalQuotientMk H hH x) := by
      have hmem := (A.toFiniteBilinearModule.orthogonalComplement H).add_mem x.property
        (hH.le_orthogonalComplement h.property)
      rw [A.isotropicInd_apply_of_mem hH φ hmem, A.orthogonalQuotientMk_add_mem hH x h]
    simp [hconst, Nat.card_eq_fintype_card]

/-- Isotropic induction `isotropicInd` is injective for every quadratic-isotropic subgroup `H`. -/
theorem isotropicInd_injective (hH : A.IsIsotropic H) : Function.Injective (A.isotropicInd hH) := by
  have hcard : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  intro φ ψ h
  have hres := congrArg (A.isotropicRes hH) h
  have h1 := DFunLike.congr_fun (A.isotropicRes_comp_isotropicInd hH) φ
  have h2 := DFunLike.congr_fun (A.isotropicRes_comp_isotropicInd hH) ψ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 h2
  rw [h1, h2] at hres
  exact funext fun q ↦ mul_left_cancel₀ hcard (congrFun hres q)

/-- Isotropic coset averaging `isotropicRes` is surjective for every quadratic-isotropic `H`. -/
theorem isotropicRes_surjective (hH : A.IsIsotropic H) :
    Function.Surjective (A.isotropicRes hH) := by
  have hcard : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  intro φ
  refine ⟨(Nat.card H : ℂ)⁻¹ • A.isotropicInd hH φ, ?_⟩
  have hcomp := DFunLike.congr_fun (A.isotropicRes_comp_isotropicInd hH) φ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
  rw [map_smul, hcomp, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- `isotropicInd` intertwines charge conjugation unconditionally. -/
theorem chargeConj_comp_isotropicInd (hH : A.IsIsotropic H) : A.chargeConj ∘ₗ A.isotropicInd hH =
      A.isotropicInd hH ∘ₗ (A.orthogonalQuotient H hH).chargeConj :=
  LinearMap.ext fun φ ↦ funext fun x ↦ by
    simp only [LinearMap.comp_apply, chargeConj_apply]
    by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
    · rw [A.isotropicInd_apply_of_mem hH φ (neg_mem hx), A.isotropicInd_apply_of_mem hH _ hx,
        chargeConj_apply]
      exact congrArg φ (map_neg (A.orthogonalQuotientMk H hH) ⟨x, hx⟩)
    · have hnx : -x ∉ A.toFiniteBilinearModule.orthogonalComplement H :=
        fun h ↦ hx (neg_neg x ▸ neg_mem h)
      rw [A.isotropicInd_apply_of_notMem hH φ hnx, A.isotropicInd_apply_of_notMem hH _ hx]

/-- `isotropicRes` intertwines charge conjugation unconditionally. -/
theorem isotropicRes_comp_chargeConj (hH : A.IsIsotropic H) : A.isotropicRes hH ∘ₗ A.chargeConj =
      (A.orthogonalQuotient H hH).chargeConj ∘ₗ A.isotropicRes hH := by
  refine LinearMap.ext fun f ↦ funext fun q ↦ ?_
  cases nonempty_fintype H
  induction q using orthogonalQuotient_induction_on with
  | mk x =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, chargeConj_apply,
      ← map_neg (A.orthogonalQuotientMk H hH) x,
      A.isotropicRes_orthogonalQuotientMk_eq_sum hH, A.isotropicRes_orthogonalQuotientMk_eq_sum hH]
    refine Fintype.sum_equiv (Equiv.neg H) _ _ fun h ↦ ?_
    simp only [chargeConj_apply, Equiv.neg_apply, AddSubgroup.coe_neg]
    exact congrArg f (by abel)

/-- `isotropicInd` intertwines the quadratic phase operator `weilT` unconditionally. -/
theorem weilT_comp_isotropicInd (hH : A.IsIsotropic H) :
    A.weilT ∘ₗ A.isotropicInd hH = A.isotropicInd hH ∘ₗ (A.orthogonalQuotient H hH).weilT :=
  LinearMap.ext fun φ ↦ funext fun x ↦ by
    simp only [LinearMap.comp_apply, weilT_apply]
    by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
    · rw [A.isotropicInd_apply_of_mem hH φ hx, A.isotropicInd_apply_of_mem hH _ hx, weilT_apply,
        A.orthogonalQuotient_quadratic_mk H hH ⟨x, hx⟩]
    · rw [A.isotropicInd_apply_of_notMem hH φ hx, A.isotropicInd_apply_of_notMem hH _ hx, mul_zero]

/-- `isotropicRes` intertwines the quadratic phase operator `weilT` unconditionally. -/
theorem isotropicRes_comp_weilT (hH : A.IsIsotropic H) :
    A.isotropicRes hH ∘ₗ A.weilT = (A.orthogonalQuotient H hH).weilT ∘ₗ A.isotropicRes hH := by
  refine LinearMap.ext fun f ↦ funext fun q ↦ ?_
  cases nonempty_fintype H
  induction q using orthogonalQuotient_induction_on with
  | mk x =>
    simp only [LinearMap.comp_apply, weilT_apply, isotropicRes_orthogonalQuotientMk_eq_sum,
      A.orthogonalQuotient_quadratic_mk H hH x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hq : A.quadratic ((x : A) + h) = A.quadratic x := by
      rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
        (A.isIsotropic_def.mp hH) h h.property,
        (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H x).mp x.property h h.property,
        add_zero, add_zero]
    rw [hq]

/-- `isotropicInd` intertwines the unnormalized Fourier operator up to the subgroup order `|H|`:
`𝓕_A ∘ Ind_H^A = |H| • (Ind_H^A ∘ 𝓕_{H⊥ / H})`. -/
theorem weilFourier_comp_isotropicInd (hH : A.IsIsotropic H) : A.weilFourier ∘ₗ A.isotropicInd hH =
      (Nat.card H : ℂ) • (A.isotropicInd hH ∘ₗ (A.orthogonalQuotient H hH).weilFourier) := by
  refine LinearMap.ext fun φ ↦ funext fun x ↦ ?_
  classical
  cases nonempty_fintype H
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    weilFourier_apply]
  rw [A.finsum_eq_finsum_orthogonalComplement H
    (fun y ↦ expCircle (-A.toFiniteBilinearModule.pairing x y) * A.isotropicInd hH φ y)
    (fun y hy ↦ by rw [A.isotropicInd_apply_of_notMem hH φ hy, mul_zero])]
  by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
  · rw [A.isotropicInd_apply_of_mem hH _ hx, weilFourier_apply,
      A.finsum_orthogonalComplement_eq hH
        (fun y ↦ expCircle (-A.toFiniteBilinearModule.pairing x y) * A.isotropicInd hH φ y)
        (fun q ↦ (Nat.card H : ℂ) *
          (expCircle (-(A.orthogonalQuotient H hH).toFiniteBilinearModule.pairing
            (A.orthogonalQuotientMk H hH ⟨x, hx⟩) q) * φ q))]
    · cases nonempty_fintype (A.orthogonalQuotient H hH)
      simp [finsum_eq_sum_of_fintype, Finset.mul_sum]
    · intro y
      rw [finsum_eq_sum_of_fintype, A.orthogonalQuotient_pairing_mk H hH ⟨x, hx⟩ y]
      have hterm (h : H) :
          expCircle (-A.toFiniteBilinearModule.pairing x ((y : A) + h)) *
              A.isotropicInd hH φ ((y : A) + h) =
            expCircle (-A.toFiniteBilinearModule.pairing x y) *
              φ (A.orthogonalQuotientMk H hH y) := by
        have hmem := (A.toFiniteBilinearModule.orthogonalComplement H).add_mem y.property
          (hH.le_orthogonalComplement h.property)
        rw [A.isotropicInd_apply_of_mem hH φ hmem, A.orthogonalQuotientMk_add_mem hH y h,
          FiniteBilinearModule.pairing_add_right,
          (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H x).mp hx h h.property, add_zero]
      simp_rw [hterm]
      simp [Nat.card_eq_fintype_card]
  · rw [A.isotropicInd_apply_of_notMem hH _ hx, mul_zero,
      A.finsum_orthogonalComplement_eq hH
        (fun y ↦ expCircle (-A.toFiniteBilinearModule.pairing x y) * A.isotropicInd hH φ y)
        (fun _ ↦ 0)]
    · simp
    · intro y
      rw [finsum_eq_sum_of_fintype]
      have hsum_zero : ∑ h : H, expCircle (A.toFiniteBilinearModule.pairing (-x) h) = 0 := by
        have hchar :=
          CharacterModule.sum_expCircle (A.toFiniteBilinearModule.pairingRestrict H (-x))
        simp only [FiniteBilinearModule.pairingRestrict_apply] at hchar
        have hne : A.toFiniteBilinearModule.pairingRestrict H (-x) ≠ 0 := by
          rw [ne_eq, ← AddMonoidHom.mem_ker, FiniteBilinearModule.pairingRestrict_ker]
          exact fun hnx ↦ hx (neg_neg x ▸ neg_mem hnx)
        rw [hchar, ite_eq_right_iff]
        exact fun h0 ↦ absurd h0 hne
      have hfactor (h : H) :
          expCircle (-A.toFiniteBilinearModule.pairing x ((y : A) + h)) *
              A.isotropicInd hH φ ((y : A) + h) =
            (expCircle (-A.toFiniteBilinearModule.pairing x y) *
              φ (A.orthogonalQuotientMk H hH y)) *
              expCircle (A.toFiniteBilinearModule.pairing (-x) h) := by
        have hmem := (A.toFiniteBilinearModule.orthogonalComplement H).add_mem y.property
          (hH.le_orthogonalComplement h.property)
        rw [A.isotropicInd_apply_of_mem hH φ hmem, A.orthogonalQuotientMk_add_mem hH y h,
          FiniteBilinearModule.pairing_add_right, FiniteBilinearModule.pairing_neg_left, neg_add,
          AddChar.map_add_eq_mul]
        ring
      simp_rw [hfactor, ← Finset.mul_sum, hsum_zero, mul_zero]

/-- `isotropicRes` intertwines the unnormalized Fourier operator up to the subgroup order `|H|`:
`Res_H^A ∘ 𝓕_A = |H| • (𝓕_{H⊥ / H} ∘ Res_H^A)`. -/
theorem isotropicRes_comp_weilFourier (hH : A.IsIsotropic H) : A.isotropicRes hH ∘ₗ A.weilFourier =
      (Nat.card H : ℂ) • ((A.orthogonalQuotient H hH).weilFourier ∘ₗ A.isotropicRes hH) := by
  let Q := A.orthogonalQuotient H hH
  refine LinearMap.ext fun f ↦ eq_of_forall_weilInner_left_eq fun φ ↦ ?_
  calc Q.weilInner φ ((A.isotropicRes hH ∘ₗ A.weilFourier) f)
      = A.weilInner (A.isotropicInd hH φ) (A.weilFourier f) :=
        (A.weilInner_isotropicInd hH φ (A.weilFourier f)).symm
    _ = A.weilInner (A.weilFourier (A.chargeConj (A.isotropicInd hH φ))) f :=
        A.weilInner_weilFourier_right _ f
    _ = A.weilInner ((A.weilFourier ∘ₗ A.isotropicInd hH) (Q.chargeConj φ)) f := by
        have hc := DFunLike.congr_fun (A.chargeConj_comp_isotropicInd hH) φ
        simp only [LinearMap.comp_apply] at hc ⊢; rw [hc]
    _ = A.weilInner ((Nat.card H : ℂ) • A.isotropicInd hH (Q.weilFourier (Q.chargeConj φ))) f := by
        rw [A.weilFourier_comp_isotropicInd hH]; rfl
    _ = (Nat.card H : ℂ) * Q.weilInner (Q.weilFourier (Q.chargeConj φ)) (A.isotropicRes hH f) := by
        rw [weilInner_smul_left, conj_natCast, A.weilInner_isotropicInd hH]
    _ = (Nat.card H : ℂ) * Q.weilInner φ (Q.weilFourier (A.isotropicRes hH f)) := by
        rw [← Q.weilInner_weilFourier_right φ (A.isotropicRes hH f)]
    _ = Q.weilInner φ (((Nat.card H : ℂ) • (Q.weilFourier ∘ₗ A.isotropicRes hH)) f) := by
        rw [LinearMap.smul_apply, LinearMap.comp_apply, weilInner_smul_right]
end IsotropicIntertwining

section IsotropicIntertwiningNondegenerate
variable {A : FiniteQuadraticModule} {H : AddSubgroup A}

private lemma inv_sqrt_natCard_mul_card_eq (hA : A.IsNondegenerate) (hH : A.IsIsotropic H) :
    (√(Nat.card A) : ℂ)⁻¹ * (Nat.card H : ℂ) =
      (√(Nat.card (A.orthogonalQuotient H hH)) : ℂ)⁻¹ := by
  have hc := hA.card_orthogonalQuotient_mul_card_sq hH
  have hs : (√(Nat.card A) : ℂ) =
      (Nat.card H : ℂ) * (√(Nat.card (A.orthogonalQuotient H hH)) : ℂ) := by
    rw [← hc, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _), ofReal_mul]
    push_cast; ring
  have hneA := A.sqrt_natCard_ne_zero
  have hneQ := (A.orthogonalQuotient H hH).sqrt_natCard_ne_zero
  have hneH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hs]; field_simp

/-- **Exact `weilS` intertwining for `isotropicInd`** on a nondegenerate module:
`S_A ∘ Ind_H^A = Ind_H^A ∘ S_{H⊥ / H}`. -/
theorem IsNondegenerate.weilS_comp_isotropicInd (hA : A.IsNondegenerate) (hH : A.IsIsotropic H) :
    A.weilS ∘ₗ A.isotropicInd hH =
      A.isotropicInd hH ∘ₗ (A.orthogonalQuotient H hH).weilS := by
  rw [weilS_def, weilS_def, LinearMap.smul_comp, A.weilFourier_comp_isotropicInd hH, smul_smul,
    inv_sqrt_natCard_mul_card_eq hA hH, LinearMap.comp_smul]

/-- **Exact `weilS` intertwining for `isotropicRes`** on a nondegenerate module:
`Res_H^A ∘ S_A = S_{H⊥ / H} ∘ Res_H^A`. -/
theorem IsNondegenerate.isotropicRes_comp_weilS (hA : A.IsNondegenerate) (hH : A.IsIsotropic H) :
    A.isotropicRes hH ∘ₗ A.weilS =
      (A.orthogonalQuotient H hH).weilS ∘ₗ A.isotropicRes hH := by
  rw [weilS_def, weilS_def, LinearMap.comp_smul, A.isotropicRes_comp_weilFourier hH, smul_smul,
    inv_sqrt_natCard_mul_card_eq hA hH, LinearMap.smul_comp]
end IsotropicIntertwiningNondegenerate
end TauCeti.FiniteQuadraticModule
