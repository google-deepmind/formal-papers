module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Multicomplex Algebras: Recursive Construction, Principal Units, and Standard Basis

This module defines the `n`-th multicomplex algebra `Multicomplex R n` over an arbitrary
commutative ring `R` via iterated `QuadraticAlgebra _ (-1) 0` extensions, establishes its recursive
projection/embedding API, constructs the principal and composite imaginary units and standard
`2 ^ n`-element `R`-basis, and develops the specialization `R = ℝ` with its `ℂ`-algebra structure.

## Main declarations

- `Multicomplex`: recursive multicomplex algebra over a commutative ring `R`, with `CommRing`,
  `Algebra R`, `Module R`, `Nontrivial`, and `CharZero` instances.
- `Multicomplex.equivZero`, `Multicomplex.equivSucc`, `Multicomplex.reSucc`,
  `Multicomplex.imSucc`, `Multicomplex.mkSucc`, `Multicomplex.stepHom`,
  `Multicomplex.omegaSucc`: base and step decompositions and projections.
- `Multicomplex.embed`: canonical `R`-algebra embeddings `Multicomplex R m →ₐ[R] Multicomplex R n`
  for `m ≤ n`.
- `Multicomplex.unit`, `Multicomplex.prodUnit`: principal imaginary units `i_k` and composite
  units indexed by `Finset (Fin n)`.
- `Multicomplex.standardBasis`, `Multicomplex.instModuleFree`, `Multicomplex.instModuleFinite`,
  `Multicomplex.finrank_eq_two_pow`: standard `2 ^ n`-element basis of `Multicomplex R n` over `R`.
- `Multicomplex.equivComplex`, `Multicomplex.complexToMulticomplex`,
  `Multicomplex.instAlgebraComplex`, `Multicomplex.instIsScalarTowerRealComplex`,
  `Multicomplex.stepComplexHom`: real-to-complex specialization and `ℂ`-algebra structure.

## References

* Derek Courchesne, Sébastien Tremblay, *Multicomplex Ideals, Modules and Hilbert Spaces*,
  arXiv:2405.04683 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Multicomplex

/-- Recursive step bundle packaging the `n`-th multicomplex carrier, its `CommRing` structure,
and its `R`-algebra structure. -/
@[expose]
def step (R : Type u) [CommRing R] : ℕ → Σ (A : Type u), Σ (_ : CommRing A), Algebra R A
  | 0 => ⟨R, inferInstance, inferInstance⟩
  | n + 1 =>
    let prev := step R n
    let _ := prev.2.1
    let _ := prev.2.2
    ⟨QuadraticAlgebra prev.1 (-1) 0, inferInstance, inferInstance⟩

end Multicomplex

/-- The `n`-th multicomplex algebra over a commutative ring `R`, constructed recursively by
iterating `QuadraticAlgebra _ (-1) 0`. -/
@[expose]
def Multicomplex (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  (Multicomplex.step R n).1

namespace Multicomplex

section InstancesAndEquivs

variable (R : Type u) [CommRing R]

/-- Componentwise recursive scalar action on `Multicomplex R n`, aligning `zsmul` with the
algebra scalar action so `AddCommGroup.toIntModule` and `instModule ℤ n` agree definitionally. -/
@[expose]
def smulStep {S : Type*} {R : Type u} [CommRing R] [SMul S R] :
    (n : ℕ) → S → Multicomplex R n → Multicomplex R n
  | 0, s, x => @SMul.smul S R _ s x
  | n + 1, s, x =>
    let _ := (Multicomplex.step R n).2.1
    let x' : QuadraticAlgebra (Multicomplex.step R n).1 (-1) 0 := x
    QuadraticAlgebra.mk (smulStep n s x'.re) (smulStep n s x'.im)

private theorem smulStep_zsmul {R : Type u} [CommRing R] (n : ℕ) (k : ℤ)
    (x : Multicomplex R n) :
    smulStep n k x = (Multicomplex.step R n).2.1.zsmul k x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let _ : CommRing (Multicomplex R n) := (Multicomplex.step R n).2.1
    let x' : QuadraticAlgebra (Multicomplex R n) (-1) 0 := x
    change QuadraticAlgebra.mk (smulStep n k x'.re) (smulStep n k x'.im) = k • x'
    rw [ih x'.re, ih x'.im]
    change QuadraticAlgebra.mk (k • x'.re) (k • x'.im) = k • x'
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
      ← QuadraticAlgebra.mk_eta x', QuadraticAlgebra.zsmul_val]

private theorem smulStep_alg {R : Type u} [CommRing R] (n : ℕ) (r : R)
    (x : Multicomplex R n) :
    smulStep n r x = (Multicomplex.step R n).2.2.smul r x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let _ : CommRing (Multicomplex R n) := (Multicomplex.step R n).2.1
    let _ : Algebra R (Multicomplex R n) := (Multicomplex.step R n).2.2
    let x' : QuadraticAlgebra (Multicomplex R n) (-1) 0 := x
    change QuadraticAlgebra.mk (smulStep n r x'.re) (smulStep n r x'.im) = r • x'
    exact congrArg₂ QuadraticAlgebra.mk (ih x'.re) (ih x'.im)

/-- Commutative ring structure on `Multicomplex R n`. -/
instance instCommRing (n : ℕ) : CommRing (Multicomplex R n) :=
  let cr : CommRing (Multicomplex R n) := (Multicomplex.step R n).2.1
  { cr with
    zsmul := smulStep n
    zsmul_zero' := fun x ↦ by
      change smulStep n (0 : ℤ) x = @Zero.zero _ cr.toZero
      rw [smulStep_zsmul]
      exact cr.zsmul_zero' x
    zsmul_succ' := fun k x ↦ by
      change smulStep n (Int.ofNat k.succ) x =
        @HAdd.hAdd _ _ _ (@instHAdd _ cr.toAdd) (smulStep n (Int.ofNat k) x) x
      rw [smulStep_zsmul, smulStep_zsmul]
      exact cr.zsmul_succ' k x
    zsmul_neg' := fun k x ↦ by
      change smulStep n (Int.negSucc k) x = @Neg.neg _ cr.toNeg (smulStep n (Int.ofNat k.succ) x)
      rw [smulStep_zsmul, smulStep_zsmul]
      exact cr.zsmul_neg' k x }

/-- Canonical `R`-algebra structure on `Multicomplex R n`. -/
instance instAlgebra (n : ℕ) : Algebra R (Multicomplex R n) :=
  let alg : Algebra R (Multicomplex R n) := (Multicomplex.step R n).2.2
  { alg with
    smul := smulStep n
    smul_def' := fun r x ↦ by
      change smulStep n r x = alg.algebraMap r * x
      rw [smulStep_alg]
      exact alg.smul_def' r x }

/-- Canonical `R`-module structure on `Multicomplex R n`, compatible with `instAlgebra`. -/
instance instModule (n : ℕ) : Module R (Multicomplex R n) :=
  (instAlgebra R n).toModule

/-- Canonical `R`-algebra equivalence identifying `Multicomplex R 0` with `R`. -/
@[expose]
def equivZero : Multicomplex R 0 ≃ₐ[R] R :=
  AlgEquiv.refl

/-- Canonical `R`-algebra equivalence identifying `Multicomplex R (n + 1)` with
`QuadraticAlgebra (Multicomplex R n) (-1) 0`. -/
@[expose]
def equivSucc (n : ℕ) :
    Multicomplex R (n + 1) ≃ₐ[R] QuadraticAlgebra (Multicomplex R n) (-1) 0 :=
  AlgEquiv.refl

/-- Canonical `R`-algebra inclusion `Multicomplex R n →ₐ[R] Multicomplex R (n + 1)`. -/
def stepHom (n : ℕ) : Multicomplex R n →ₐ[R] Multicomplex R (n + 1) where
  toFun η := (equivSucc R n).symm ⟨η, 0⟩
  map_one' := by
    apply (equivSucc R n).injective
    ext <;> simp
  map_mul' η₁ η₂ := by
    apply (equivSucc R n).injective
    ext <;> simp
  map_zero' := by
    apply (equivSucc R n).injective
    ext <;> simp
  map_add' η₁ η₂ := by
    apply (equivSucc R n).injective
    ext <;> simp
  commutes' r := by
    apply (equivSucc R n).injective
    ext
    · rw [AlgEquiv.commutes]
      rfl
    · rw [AlgEquiv.commutes]
      rfl

/-- The newly adjoined imaginary unit `ω_{n+1}` in `Multicomplex R (n + 1)`. -/
def omegaSucc (n : ℕ) : Multicomplex R (n + 1) :=
  (equivSucc R n).symm QuadraticAlgebra.omega

end InstancesAndEquivs

section Basic

variable {R : Type u} [CommRing R]

/-- `Multicomplex R n` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] (n : ℕ) : Nontrivial (Multicomplex R n) := by
  induction n with
  | zero => exact (equivZero R).symm.injective.nontrivial
  | succ n ih => exact (equivSucc R n).symm.injective.nontrivial

/-- `Multicomplex R n` has characteristic zero whenever `R` has characteristic zero. -/
instance instCharZero [CharZero R] (n : ℕ) : CharZero (Multicomplex R n) := by
  induction n with
  | zero =>
    change CharZero R
    infer_instance
  | succ n ih =>
    change CharZero (QuadraticAlgebra (Multicomplex R n) (-1) 0)
    infer_instance

/-- Forward evaluation of `equivZero R` on scalar elements `algebraMap R (Multicomplex R 0) r`. -/
theorem equivZero_apply (r : R) : equivZero R (algebraMap R (Multicomplex R 0) r) = r := by
  rfl

/-- Inverse evaluation of `equivZero R`. -/
@[simp]
theorem equivZero_symm_apply (r : R) :
    (equivZero R).symm r = algebraMap R (Multicomplex R 0) r := by
  rfl

/-- Applying `algebraMap R (Multicomplex R 0)` to `equivZero R x` recovers `x`. -/
@[simp]
theorem algebraMap_equivZero (x : Multicomplex R 0) :
    algebraMap R (Multicomplex R 0) (equivZero R x) = x := by
  rfl

/-- `R`-linear real-part projection from `Multicomplex R (n + 1)` to `Multicomplex R n`. -/
@[expose]
def reSucc {n : ℕ} : Multicomplex R (n + 1) →ₗ[R] Multicomplex R n where
  toFun x := (equivSucc R n x).re
  map_add' x y := by simp
  map_smul' r x := by simp

/-- `R`-linear imaginary-part projection from `Multicomplex R (n + 1)` to `Multicomplex R n`. -/
@[expose]
def imSucc {n : ℕ} : Multicomplex R (n + 1) →ₗ[R] Multicomplex R n where
  toFun x := (equivSucc R n x).im
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Constructor forming `η₁ + ω_{n+1} * η₂` in `Multicomplex R (n + 1)` from two elements
`η₁ η₂ : Multicomplex R n`. -/
@[expose]
def mkSucc {n : ℕ} (η₁ η₂ : Multicomplex R n) : Multicomplex R (n + 1) :=
  (equivSucc R n).symm ⟨η₁, η₂⟩

/-- Definition of `reSucc` via `equivSucc`. -/
theorem reSucc_def {n : ℕ} (x : Multicomplex R (n + 1)) :
    x.reSucc = (equivSucc R n x).re := by
  rfl

/-- Definition of `imSucc` via `equivSucc`. -/
theorem imSucc_def {n : ℕ} (x : Multicomplex R (n + 1)) :
    x.imSucc = (equivSucc R n x).im := by
  rfl

/-- Definition of `mkSucc` via `equivSucc`. -/
theorem mkSucc_def {n : ℕ} (η₁ η₂ : Multicomplex R n) :
    mkSucc η₁ η₂ = (equivSucc R n).symm ⟨η₁, η₂⟩ := by
  rfl

/-- Real coordinate of `equivSucc R n x`. -/
@[simp]
theorem equivSucc_re {n : ℕ} (x : Multicomplex R (n + 1)) :
    (equivSucc R n x).re = x.reSucc := by
  rfl

/-- Imaginary coordinate of `equivSucc R n x`. -/
@[simp]
theorem equivSucc_im {n : ℕ} (x : Multicomplex R (n + 1)) :
    (equivSucc R n x).im = x.imSucc := by
  rfl

/-- Action of `equivSucc R n` on `mkSucc η₁ η₂`. -/
@[simp]
theorem equivSucc_mkSucc {n : ℕ} (η₁ η₂ : Multicomplex R n) :
    equivSucc R n (mkSucc η₁ η₂) = ⟨η₁, η₂⟩ :=
  (equivSucc R n).apply_symm_apply ⟨η₁, η₂⟩

/-- Action of `(equivSucc R n).symm` on `⟨η₁, η₂⟩`. -/
@[simp]
theorem equivSucc_symm_mk {n : ℕ} (η₁ η₂ : Multicomplex R n) :
    (equivSucc R n).symm ⟨η₁, η₂⟩ = mkSucc η₁ η₂ := by
  rfl

/-- Extensionality at step `n + 1` in terms of `reSucc` and `imSucc`. -/
@[ext]
theorem succ_ext {n : ℕ} {x y : Multicomplex R (n + 1)}
    (hre : x.reSucc = y.reSucc) (him : x.imSucc = y.imSucc) : x = y :=
  (equivSucc R n).injective <| QuadraticAlgebra.ext hre him

/-- First projection of `mkSucc`. -/
@[simp]
theorem reSucc_mkSucc {n : ℕ} (η₁ η₂ : Multicomplex R n) :
    (mkSucc η₁ η₂).reSucc = η₁ := by
  rw [reSucc_def, equivSucc_mkSucc]

/-- Second projection of `mkSucc`. -/
@[simp]
theorem imSucc_mkSucc {n : ℕ} (η₁ η₂ : Multicomplex R n) :
    (mkSucc η₁ η₂).imSucc = η₂ := by
  rw [imSucc_def, equivSucc_mkSucc]

/-- Reconstruction of an element of `Multicomplex R (n + 1)` from `reSucc` and `imSucc`. -/
@[simp]
theorem mkSucc_reSucc_imSucc {n : ℕ} (x : Multicomplex R (n + 1)) :
    mkSucc x.reSucc x.imSucc = x := by
  ext <;> simp

/-- Real part of `0`. -/
theorem reSucc_zero {n : ℕ} : (0 : Multicomplex R (n + 1)).reSucc = 0 :=
  map_zero reSucc

/-- Imaginary part of `0`. -/
theorem imSucc_zero {n : ℕ} : (0 : Multicomplex R (n + 1)).imSucc = 0 :=
  map_zero imSucc

/-- Real part of `1`. -/
@[simp]
theorem reSucc_one {n : ℕ} : (1 : Multicomplex R (n + 1)).reSucc = 1 := by
  rw [reSucc_def, map_one]
  rfl

/-- Imaginary part of `1`. -/
@[simp]
theorem imSucc_one {n : ℕ} : (1 : Multicomplex R (n + 1)).imSucc = 0 := by
  rw [imSucc_def, map_one]
  rfl

/-- Real part of a sum. -/
theorem reSucc_add {n : ℕ} (x y : Multicomplex R (n + 1)) :
    (x + y).reSucc = x.reSucc + y.reSucc :=
  map_add reSucc x y

/-- Imaginary part of a sum. -/
theorem imSucc_add {n : ℕ} (x y : Multicomplex R (n + 1)) :
    (x + y).imSucc = x.imSucc + y.imSucc :=
  map_add imSucc x y

/-- Real part of a negation. -/
theorem reSucc_neg {n : ℕ} (x : Multicomplex R (n + 1)) : (-x).reSucc = -x.reSucc :=
  map_neg reSucc x

/-- Imaginary part of a negation. -/
theorem imSucc_neg {n : ℕ} (x : Multicomplex R (n + 1)) : (-x).imSucc = -x.imSucc :=
  map_neg imSucc x

/-- Real part of a difference. -/
theorem reSucc_sub {n : ℕ} (x y : Multicomplex R (n + 1)) :
    (x - y).reSucc = x.reSucc - y.reSucc :=
  map_sub reSucc x y

/-- Imaginary part of a difference. -/
theorem imSucc_sub {n : ℕ} (x y : Multicomplex R (n + 1)) :
    (x - y).imSucc = x.imSucc - y.imSucc :=
  map_sub imSucc x y

/-- Real part of scalar multiplication by `r : R`. -/
theorem reSucc_smul {n : ℕ} (r : R) (x : Multicomplex R (n + 1)) :
    (r • x).reSucc = r • x.reSucc :=
  map_smul reSucc r x

/-- Imaginary part of scalar multiplication by `r : R`. -/
theorem imSucc_smul {n : ℕ} (r : R) (x : Multicomplex R (n + 1)) :
    (r • x).imSucc = r • x.imSucc :=
  map_smul imSucc r x

/-- Real part of a product in `Multicomplex R (n + 1)`. -/
@[simp]
theorem reSucc_mul {n : ℕ} (x y : Multicomplex R (n + 1)) :
    (x * y).reSucc = x.reSucc * y.reSucc - x.imSucc * y.imSucc := by
  rw [reSucc_def, map_mul, QuadraticAlgebra.re_mul]
  simp only [equivSucc_re, equivSucc_im, neg_mul, one_mul, ← sub_eq_add_neg]

/-- Imaginary part of a product in `Multicomplex R (n + 1)`. -/
@[simp]
theorem imSucc_mul {n : ℕ} (x y : Multicomplex R (n + 1)) :
    (x * y).imSucc = x.reSucc * y.imSucc + x.imSucc * y.reSucc := by
  rw [imSucc_def, map_mul, QuadraticAlgebra.im_mul]
  simp only [equivSucc_re, equivSucc_im, zero_mul, add_zero]

/-- Real part of `algebraMap R (Multicomplex R (n + 1)) r`. -/
@[simp]
theorem reSucc_algebraMap {n : ℕ} (r : R) :
    (algebraMap R (Multicomplex R (n + 1)) r).reSucc = algebraMap R (Multicomplex R n) r := by
  rw [reSucc_def, AlgEquiv.commutes]
  rfl

/-- Imaginary part of `algebraMap R (Multicomplex R (n + 1)) r`. -/
@[simp]
theorem imSucc_algebraMap {n : ℕ} (r : R) :
    (algebraMap R (Multicomplex R (n + 1)) r).imSucc = 0 := by
  rw [imSucc_def, AlgEquiv.commutes]
  rfl

/-- Explicit formula for `stepHom R n η`. -/
theorem stepHom_apply {n : ℕ} (η : Multicomplex R n) : stepHom R n η = mkSucc η 0 := by
  rfl

/-- Real part of `stepHom R n η`. -/
@[simp]
theorem reSucc_stepHom {n : ℕ} (η : Multicomplex R n) : (stepHom R n η).reSucc = η := by
  rw [stepHom_apply, reSucc_mkSucc]

/-- Imaginary part of `stepHom R n η`. -/
@[simp]
theorem imSucc_stepHom {n : ℕ} (η : Multicomplex R n) : (stepHom R n η).imSucc = 0 := by
  rw [stepHom_apply, imSucc_mkSucc]

end Basic

section StepHomInj

variable (R : Type u) [CommRing R]

/-- The step inclusion `stepHom R n` is injective. -/
theorem stepHom_injective (n : ℕ) :
    Function.Injective (stepHom R n) := by
  intro η₁ η₂ h
  simpa using congrArg reSucc h

end StepHomInj

section Basic

variable {R : Type u} [CommRing R]

/-- Definition of `omegaSucc R n` via `mkSucc`. -/
theorem omegaSucc_def (n : ℕ) : omegaSucc R n = mkSucc 0 1 := by
  rfl

/-- Real part of `omegaSucc R n`. -/
@[simp]
theorem reSucc_omegaSucc (n : ℕ) : (omegaSucc R n).reSucc = 0 := by
  rw [omegaSucc_def, reSucc_mkSucc]

/-- Imaginary part of `omegaSucc R n`. -/
@[simp]
theorem imSucc_omegaSucc (n : ℕ) : (omegaSucc R n).imSucc = 1 := by
  rw [omegaSucc_def, imSucc_mkSucc]

/-- Image of `omegaSucc R n` under `equivSucc R n`. -/
@[simp]
theorem equivSucc_omegaSucc (n : ℕ) :
    equivSucc R n (omegaSucc R n) = QuadraticAlgebra.omega :=
  (equivSucc R n).apply_symm_apply QuadraticAlgebra.omega

/-- Image of `QuadraticAlgebra.omega` under `(equivSucc R n).symm`. -/
@[simp]
theorem equivSucc_symm_omega (n : ℕ) :
    (equivSucc R n).symm QuadraticAlgebra.omega = omegaSucc R n := by
  rfl

/-- Self-multiplication of `omegaSucc R n`. -/
@[simp]
theorem omegaSucc_mul_omegaSucc (n : ℕ) : omegaSucc R n * omegaSucc R n = -1 := by
  ext <;> simp

/-- Square of `omegaSucc R n`. -/
@[simp]
theorem omegaSucc_sq (n : ℕ) : omegaSucc R n ^ 2 = -1 := by
  rw [sq, omegaSucc_mul_omegaSucc]

/-- Decomposition of `mkSucc η₁ η₂` as `stepHom R n η₁ + omegaSucc R n * stepHom R n η₂`. -/
theorem mkSucc_eq_add {n : ℕ} (η₁ η₂ : Multicomplex R n) :
    mkSucc η₁ η₂ = stepHom R n η₁ + omegaSucc R n * stepHom R n η₂ := by
  ext <;> simp

/-- Canonical `R`-algebra embedding `Multicomplex R m →ₐ[R] Multicomplex R n` for `m ≤ n`. -/
def embed {m n : ℕ} (h : m ≤ n) : Multicomplex R m →ₐ[R] Multicomplex R n :=
  if hmn : m = n then
    hmn ▸ AlgHom.id R (Multicomplex R m)
  else
    match n with
    | 0 => False.elim (Nat.not_lt_zero m (lt_of_le_of_ne h hmn))
    | k + 1 => (stepHom R k).comp (embed (Nat.le_of_lt_succ (lt_of_le_of_ne h hmn)))

/-- Embedding from `m` to `m` is the identity `R`-algebra homomorphism. -/
@[simp]
theorem embed_refl {m : ℕ} (h : m ≤ m) :
    embed (R := R) h = AlgHom.id R (Multicomplex R m) := by
  rw [embed, dite_eq_left rfl]

/-- Step factorization of `embed` for `m ≤ n`. -/
theorem embed_le_succ {m n : ℕ} (h : m ≤ n) :
    embed (R := R) (Nat.le_succ_of_le h) = (stepHom R n).comp (embed h) := by
  rw [embed, dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le h))]

/-- `stepHom R n` coincides with `embed (Nat.le_succ n)`. -/
theorem stepHom_eq_embed (n : ℕ) :
    stepHom R n = embed (R := R) (Nat.le_succ n) := by
  rw [embed_le_succ (le_refl n), embed_refl, AlgHom.comp_id]

/-- Transitivity of multicomplex embeddings. -/
theorem embed_trans {m n p : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ p) :
    (embed (R := R) h₂).comp (embed h₁) = embed (h₁.trans h₂) := by
  induction p with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h₂
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₁
    simp
  | succ k ih =>
    by_cases hnp : n = k + 1
    · subst hnp
      rw [embed_refl, AlgHom.id_comp]
    · have hnk : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hnp)
      rw [embed_le_succ hnk, AlgHom.comp_assoc, ih hnk, ← embed_le_succ (h₁.trans hnk)]

/-- The embedding `embed h` is injective for every `m ≤ n`. -/
theorem embed_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (embed (R := R) h) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    rw [embed_refl]
    exact Function.injective_id
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      rw [embed_refl]
      exact Function.injective_id
    · have hle : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h hmk)
      rw [embed_le_succ hle]
      exact (stepHom_injective R k).comp (ih hle)

/-- Evaluation of `embed` on `Multicomplex R 0`. -/
@[simp]
theorem embed_zero_apply {n : ℕ} (h : 0 ≤ n) (x : Multicomplex R 0) :
    embed h x = algebraMap R (Multicomplex R n) (equivZero R x) := by
  conv_lhs => rw [← algebraMap_equivZero x]
  exact (embed h).commutes (equivZero R x)

/-- Composition of `embed` with `stepHom R m`. -/
theorem embed_stepHom {m n : ℕ} (h : m + 1 ≤ n) :
    (embed (R := R) h).comp (stepHom R m) = embed (Nat.le_of_succ_le h) := by
  rw [stepHom_eq_embed, embed_trans]

end Basic

section UnitsAndBasisDefs

variable (R : Type u) [CommRing R]

/-- The `k`-th principal imaginary unit `i_{k+1}` in `Multicomplex R n`. -/
def unit : (n : ℕ) → Fin n → Multicomplex R n
  | 0, k => Fin.elim0 k
  | n + 1, k => Fin.lastCases (omegaSucc R n) (fun j ↦ stepHom R n (unit n j)) k

/-- Composite imaginary unit `i_s := ∏ k ∈ s, unit R n k` associated with `s : Finset (Fin n)`. -/
def prodUnit (n : ℕ) (s : Finset (Fin n)) : Multicomplex R n :=
  ∏ k ∈ s, unit R n k

/-- `R`-linear equivalence identifying `Multicomplex R (n + 1)` with
`Multicomplex R n × Multicomplex R n`. -/
@[expose]
def linearEquivProdSucc (n : ℕ) :
    Multicomplex R (n + 1) ≃ₗ[R] Multicomplex R n × Multicomplex R n where
  toFun x := (x.reSucc, x.imSucc)
  invFun p := mkSucc p.1 p.2
  left_inv x := mkSucc_reSucc_imSucc x
  right_inv p := Prod.ext (reSucc_mkSucc p.1 p.2) (imSucc_mkSucc p.1 p.2)
  map_add' x y := Prod.ext (reSucc_add x y) (imSucc_add x y)
  map_smul' r x := Prod.ext (reSucc_smul r x) (imSucc_smul r x)

end UnitsAndBasisDefs

/-- Splitting equivalence `Finset (Fin (n + 1)) ≃ Finset (Fin n) ⊕ Finset (Fin n)` according to
membership of `Fin.last n`. -/
@[expose]
def finsetSuccEquiv (n : ℕ) :
    Finset (Fin (n + 1)) ≃ Finset (Fin n) ⊕ Finset (Fin n) where
  toFun t :=
    let s := Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ t
    if Fin.last n ∈ t then Sum.inr s else Sum.inl s
  invFun
    | Sum.inl s => s.map Fin.castSuccEmb
    | Sum.inr s => insert (Fin.last n) (s.map Fin.castSuccEmb)
  left_inv t := by
    dsimp only
    split_ifs with hlast
    · ext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [hlast]
      · simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
    · ext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [hlast, Fin.castSucc_ne_last]
      · simp [Fin.castSucc_inj]
  right_inv x := by
    cases x with
    | inl s =>
      dsimp only
      have hnot : Fin.last n ∉ s.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
        intro j _ hj
        exact Fin.castSucc_ne_last j hj
      rw [ite_eq_right hnot]
      congr 1
      ext j
      simp [Fin.castSucc_inj]
    | inr s =>
      dsimp only
      rw [ite_eq_left (Finset.mem_insert_self _ _)]
      congr 1
      ext j
      simp [Fin.castSucc_ne_last, Fin.castSucc_inj]

/-- Standard `R`-module basis of `Multicomplex R n` consisting of the composite imaginary units
`prodUnit R n s` indexed by `s : Finset (Fin n)`. -/
noncomputable def standardBasis (R : Type u) [CommRing R] :
    (n : ℕ) → Module.Basis (Finset (Fin n)) R (Multicomplex R n)
  | 0 => (Module.Basis.singleton (Finset (Fin 0)) R).map (equivZero R).symm.toLinearEquiv
  | n + 1 =>
    ((standardBasis R n).prod (standardBasis R n)).map (linearEquivProdSucc R n).symm |>.reindex
      (finsetSuccEquiv n).symm

section UnitsAndBasis

variable {R : Type u} [CommRing R]

/-- Principal units at indices `< n` embed from `Multicomplex R n` via `stepHom`. -/
@[simp]
theorem unit_castSucc (n : ℕ) (k : Fin n) :
    unit R (n + 1) k.castSucc = stepHom R n (unit R n k) :=
  Fin.lastCases_castSucc k

/-- The top principal unit in `Multicomplex R (n + 1)` is `omegaSucc R n`. -/
@[simp]
theorem unit_last (n : ℕ) :
    unit R (n + 1) (Fin.last n) = omegaSucc R n :=
  Fin.lastCases_last

/-- Every principal unit squares to `-1`. -/
@[simp]
theorem unit_sq (n : ℕ) (k : Fin n) : unit R n k ^ 2 = -1 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp
    · simp [← map_pow, ih j]

/-- Self-multiplication of a principal unit equals `-1`. -/
@[simp]
theorem unit_mul_unit (n : ℕ) (k : Fin n) : unit R n k * unit R n k = -1 := by
  rw [← sq, unit_sq]

/-- Principal units commute with one another. -/
theorem unit_comm (n : ℕ) (j k : Fin n) : unit R n j * unit R n k = unit R n k * unit R n j :=
  mul_comm _ _

/-- Every principal unit is a unit in `Multicomplex R n`. -/
theorem isUnit_unit (n : ℕ) (k : Fin n) : IsUnit (unit R n k) :=
  ⟨⟨unit R n k, -unit R n k, by simp, by simp⟩, rfl⟩

/-- Embeddings transport principal units according to `Fin.castLE`. -/
@[simp]
theorem embed_unit {m n : ℕ} (h : m ≤ n) (k : Fin m) :
    embed h (unit R m k) = unit R n (Fin.castLE h k) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    exact Fin.elim0 k
  | succ p ih =>
    by_cases hmp : m = p + 1
    · subst hmp
      simp
    · have hle : m ≤ p := Nat.le_of_lt_succ (lt_of_le_of_ne h hmp)
      rw [embed_le_succ hle, AlgHom.comp_apply, ih hle]
      change stepHom R p (unit R p (Fin.castLE hle k)) = unit R (p + 1) (Fin.castLE hle k).castSucc
      rw [unit_castSucc]

/-- Explicit product definition of `prodUnit`. -/
theorem prodUnit_def (n : ℕ) (s : Finset (Fin n)) :
    prodUnit R n s = ∏ k ∈ s, unit R n k := by
  rfl

/-- The empty composite unit is `1`. -/
@[simp]
theorem prodUnit_empty (n : ℕ) : prodUnit R n ∅ = 1 :=
  Finset.prod_empty

/-- The singleton composite unit `{k}` equals the principal unit `unit R n k`. -/
@[simp]
theorem prodUnit_singleton (n : ℕ) (k : Fin n) : prodUnit R n {k} = unit R n k :=
  Finset.prod_singleton _ _

/-- Lifting a subset along `Fin.castSuccEmb` corresponds to applying `stepHom R n` to `prodUnit`. -/
theorem prodUnit_castSucc (n : ℕ) (s : Finset (Fin n)) :
    prodUnit R (n + 1) (s.map Fin.castSuccEmb) = stepHom R n (prodUnit R n s) := by
  simp [prodUnit_def, Finset.prod_map, map_prod]

/-- Inserting `Fin.last n` multiplies the lifted composite unit by `omegaSucc R n`. -/
theorem prodUnit_insert_last (n : ℕ) (s : Finset (Fin n)) :
    prodUnit R (n + 1) (insert (Fin.last n) (s.map Fin.castSuccEmb)) =
      omegaSucc R n * stepHom R n (prodUnit R n s) := by
  have hnot : Fin.last n ∉ s.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
    intro j _ hjk
    exact Fin.castSucc_ne_last j hjk
  rw [prodUnit_def, Finset.prod_insert hnot, unit_last, ← prodUnit_def, prodUnit_castSucc]

/-- The square of `prodUnit R n s` is `(-1) ^ s.card`. -/
theorem prodUnit_sq (n : ℕ) (s : Finset (Fin n)) :
    prodUnit R n s ^ 2 = (-1 : Multicomplex R n) ^ s.card := by
  rw [prodUnit_def, ← Finset.prod_pow]
  simp

/-- The `s`-th element of `standardBasis R n` is the composite unit `prodUnit R n s`. -/
@[simp]
theorem standardBasis_apply (n : ℕ) (s : Finset (Fin n)) :
    standardBasis R n s = prodUnit R n s := by
  induction n with
  | zero =>
    obtain rfl : s = ∅ := Subsingleton.elim s ∅
    simp [standardBasis]
  | succ n ih =>
    rw [standardBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
    simp only [Module.Basis.map_apply, Module.Basis.prod_apply]
    dsimp only [finsetSuccEquiv, Equiv.coe_fn_mk]
    split_ifs with hlast
    · simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, ih]
      change mkSucc 0 (prodUnit R n (Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ s)) =
        prodUnit R (n + 1) s
      rw [mkSucc_eq_add, map_zero, zero_add, ← prodUnit_insert_last]
      congr 1
      ext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [hlast]
      · simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
    · simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, ih]
      change mkSucc (prodUnit R n (Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ s)) 0 =
        prodUnit R (n + 1) s
      rw [mkSucc_eq_add, map_zero, mul_zero, add_zero, ← prodUnit_castSucc]
      congr 1
      ext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [hlast, Fin.castSucc_ne_last]
      · simp [Fin.castSucc_inj]

/-- `Multicomplex R n` is a free `R`-module. -/
instance instModuleFree (n : ℕ) : Module.Free R (Multicomplex R n) :=
  Module.Free.of_basis (standardBasis R n)

/-- `Multicomplex R n` is a finitely generated `R`-module. -/
instance instModuleFinite (n : ℕ) : Module.Finite R (Multicomplex R n) :=
  Module.Finite.of_basis (standardBasis R n)

/-- Over any ring satisfying `StrongRankCondition R`, the `R`-rank of `Multicomplex R n` is
`2 ^ n`. -/
theorem finrank_eq_two_pow [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (Multicomplex R n) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (standardBasis R n), Fintype.card_finset, Fintype.card_fin]

/-- Composite units are pairwise distinct whenever `R` is nontrivial. -/
theorem prodUnit_injective [Nontrivial R] (n : ℕ) :
    Function.Injective (prodUnit R n) := by
  intro s t h
  rw [← standardBasis_apply, ← standardBasis_apply] at h
  exact (standardBasis R n).injective h

/-- Principal units are pairwise distinct whenever `R` is nontrivial. -/
theorem unit_injective [Nontrivial R] (n : ℕ) :
    Function.Injective (unit R n) := by
  intro j k h
  have h' : prodUnit R n {j} = prodUnit R n {k} := by
    simpa using h
  exact Finset.singleton_injective (prodUnit_injective n h')

end UnitsAndBasis

section RealComplex

/-- Canonical `ℝ`-algebra isomorphism `Multicomplex ℝ 1 ≃ₐ[ℝ] ℂ`, sending `unit ℝ 1 0` to
`Complex.I` and `mkSucc a b` to `⟨equivZero ℝ a, equivZero ℝ b⟩`. -/
noncomputable def equivComplex : Multicomplex ℝ 1 ≃ₐ[ℝ] ℂ where
  toFun z := ⟨equivZero ℝ z.reSucc, equivZero ℝ z.imSucc⟩
  invFun c := mkSucc ((equivZero ℝ).symm c.re) ((equivZero ℝ).symm c.im)
  left_inv z := by
    simp
  right_inv c := by
    refine Complex.ext ?_ ?_ <;> simp
  map_mul' z w := by
    refine Complex.ext ?_ ?_ <;> simp [sub_eq_add_neg]
  map_add' z w := by
    refine Complex.ext ?_ ?_ <;> simp [reSucc_add, imSucc_add]
  map_smul' r z := by
    refine Complex.ext ?_ ?_ <;> simp

/-- Real part of `equivComplex z`. -/
@[simp]
theorem equivComplex_apply_re (z : Multicomplex ℝ 1) :
    (equivComplex z).re = equivZero ℝ z.reSucc := by
  rfl

/-- Imaginary part of `equivComplex z`. -/
@[simp]
theorem equivComplex_apply_im (z : Multicomplex ℝ 1) :
    (equivComplex z).im = equivZero ℝ z.imSucc := by
  rfl

/-- Real coordinate of `equivComplex.symm c`. -/
@[simp]
theorem equivComplex_symm_reSucc (c : ℂ) :
    (equivComplex.symm c).reSucc = algebraMap ℝ (Multicomplex ℝ 0) c.re := by
  change (mkSucc ((equivZero ℝ).symm c.re) ((equivZero ℝ).symm c.im)).reSucc = _
  simp

/-- Imaginary coordinate of `equivComplex.symm c`. -/
@[simp]
theorem equivComplex_symm_imSucc (c : ℂ) :
    (equivComplex.symm c).imSucc = algebraMap ℝ (Multicomplex ℝ 0) c.im := by
  change (mkSucc ((equivZero ℝ).symm c.re) ((equivZero ℝ).symm c.im)).imSucc = _
  simp

/-- `equivComplex` sends the principal unit `unit ℝ 1 0` to `Complex.I`. -/
@[simp]
theorem equivComplex_unit : equivComplex (unit ℝ 1 0) = Complex.I := by
  change equivComplex (unit ℝ 1 (Fin.last 0)) = Complex.I
  rw [unit_last]
  refine Complex.ext ?_ ?_ <;> simp

/-- `equivComplex` sends `omegaSucc ℝ 0` to `Complex.I`. -/
@[simp]
theorem equivComplex_omegaSucc : equivComplex (omegaSucc ℝ 0) = Complex.I := by
  refine Complex.ext ?_ ?_ <;> simp

/-- `equivComplex.symm` sends `Complex.I` to `unit ℝ 1 0`. -/
@[simp]
theorem equivComplex_symm_I : equivComplex.symm Complex.I = unit ℝ 1 0 := by
  apply equivComplex.injective
  simp

/-- `equivComplex` sends `mkSucc x y` to `⟨equivZero ℝ x, equivZero ℝ y⟩`. -/
@[simp]
theorem equivComplex_mkSucc (x y : Multicomplex ℝ 0) :
    equivComplex (mkSucc x y) = ⟨equivZero ℝ x, equivZero ℝ y⟩ := by
  refine Complex.ext ?_ ?_ <;> simp

/-- Canonical `ℝ`-algebra embedding `ℂ →ₐ[ℝ] Multicomplex ℝ (n + 1)` identifying `ℂ` with the
first complex factor generated by `unit ℝ (n + 1) 0`. -/
noncomputable def complexToMulticomplex (n : ℕ) : ℂ →ₐ[ℝ] Multicomplex ℝ (n + 1) :=
  (embed (Nat.succ_le_succ (Nat.zero_le n))).comp equivComplex.symm.toAlgHom

/-- `complexToMulticomplex n` sends `Complex.I` to `unit ℝ (n + 1) 0`. -/
@[simp]
theorem complexToMulticomplex_I (n : ℕ) :
    complexToMulticomplex n Complex.I = unit ℝ (n + 1) 0 := by
  simp [complexToMulticomplex]

/-- `complexToMulticomplex n` is injective for every `n`. -/
theorem complexToMulticomplex_injective (n : ℕ) :
    Function.Injective (complexToMulticomplex n) :=
  (embed_injective _).comp equivComplex.symm.injective

/-- Step compatibility of `complexToMulticomplex`. -/
theorem complexToMulticomplex_succ (n : ℕ) :
    complexToMulticomplex (n + 1) = (stepHom ℝ (n + 1)).comp (complexToMulticomplex n) := by
  dsimp [complexToMulticomplex]
  rw [← AlgHom.comp_assoc, ← embed_le_succ]

/-- Explicit real/imaginary decomposition of `complexToMulticomplex n z`. -/
theorem complexToMulticomplex_re_add_im (n : ℕ) (z : ℂ) :
    complexToMulticomplex n z =
      algebraMap ℝ (Multicomplex ℝ (n + 1)) z.re + z.im • unit ℝ (n + 1) 0 := by
  conv_lhs => rw [← Complex.re_add_im z]
  simp only [map_add, map_mul, AlgHom.map_coe_real_complex, complexToMulticomplex_I]
  rw [Algebra.smul_def]

/-- Canonical `ℂ`-algebra structure on `Multicomplex ℝ (n + 1)` via `complexToMulticomplex n`. -/
noncomputable instance instAlgebraComplex (n : ℕ) : Algebra ℂ (Multicomplex ℝ (n + 1)) :=
  RingHom.toAlgebra (complexToMulticomplex n).toRingHom

/-- Compatibility of the `ℝ`- and `ℂ`-scalar actions on `Multicomplex ℝ (n + 1)`. -/
instance instIsScalarTowerRealComplex (n : ℕ) :
    IsScalarTower ℝ ℂ (Multicomplex ℝ (n + 1)) where
  smul_assoc r z x := by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    change complexToMulticomplex n (r • z) * x =
      algebraMap ℝ (Multicomplex ℝ (n + 1)) r * (complexToMulticomplex n z * x)
    rw [map_smul, Algebra.smul_def, mul_assoc]

/-- Scalar multiplication by `(r : ℂ)` on `Multicomplex ℝ (n + 1)` agrees with scalar
multiplication by `r : ℝ`. -/
@[simp 1100, norm_cast]
theorem coe_smul {n : ℕ} (r : ℝ) (x : Multicomplex ℝ (n + 1)) :
    (r : ℂ) • x = r • x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  change complexToMulticomplex n (algebraMap ℝ ℂ r) * x = _
  rw [(complexToMulticomplex n).commutes]

/-- Canonical `ℂ`-algebra step inclusion `Multicomplex ℝ (n + 1) →ₐ[ℂ] Multicomplex ℝ (n + 2)`. -/
noncomputable def stepComplexHom (n : ℕ) :
    Multicomplex ℝ (n + 1) →ₐ[ℂ] Multicomplex ℝ (n + 2) where
  __ := (stepHom ℝ (n + 1)).toRingHom
  commutes' z := by
    change stepHom ℝ (n + 1) (complexToMulticomplex n z) = complexToMulticomplex (n + 1) z
    rw [complexToMulticomplex_succ, AlgHom.comp_apply]

/-- Evaluation of `stepComplexHom n`. -/
@[simp]
theorem stepComplexHom_apply (n : ℕ) (x : Multicomplex ℝ (n + 1)) :
    stepComplexHom n x = stepHom ℝ (n + 1) x := by
  rfl

/-- `stepComplexHom n` is injective. -/
theorem stepComplexHom_injective (n : ℕ) :
    Function.Injective (stepComplexHom n) :=
  stepHom_injective ℝ (n + 1)

/-- Concrete non-degenerate witness in the real bicomplex algebra `Multicomplex ℝ 2`:
`ℝ`-dimension `4`, `(i_0 i_1)^2 = 1`, `i_0 ≠ i_1`, and scalar-tower consistency with `ℂ`. -/
private theorem bicomplex_real_witness :
    Module.finrank ℝ (Multicomplex ℝ 2) = 4 ∧
      (unit ℝ 2 0 * unit ℝ 2 1) ^ 2 = 1 ∧
      unit ℝ 2 0 ≠ unit ℝ 2 1 ∧
      (∀ (r : ℝ) (z : ℂ) (x : Multicomplex ℝ 2), (r • z) • x = r • (z • x)) ∧
      (∀ (r : ℝ) (x : Multicomplex ℝ 2), (r : ℂ) • x = r • x) ∧
      Complex.I • (1 : Multicomplex ℝ 2) = unit ℝ 2 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using finrank_eq_two_pow (R := ℝ) 2
  · have hmul : unit ℝ 2 0 * unit ℝ 2 1 = prodUnit ℝ 2 {0, 1} := by
      rw [prodUnit_def, Finset.prod_pair (by decide)]
    rw [hmul, prodUnit_sq]
    norm_num
  · exact (unit_injective (R := ℝ) 2).ne (by decide)
  · intro r z x
    exact smul_assoc r z x
  · intro r x
    simp
  · change complexToMulticomplex 1 Complex.I * 1 = unit ℝ 2 0
    simp

/-- Concrete non-degenerate witness in the integral bicomplex ring `Multicomplex ℤ 2`:
`ℤ`-rank `4`, `(i_0 i_1)^2 = 1`, `i_0 ≠ i_1`, and nontrivial zero-divisor relation
`(1 + i_0 i_1)(1 - i_0 i_1) = 0`. -/
private theorem bicomplex_int_witness :
    Module.finrank ℤ (Multicomplex ℤ 2) = 4 ∧
      (unit ℤ 2 0 * unit ℤ 2 1) ^ 2 = 1 ∧
      unit ℤ 2 0 ≠ unit ℤ 2 1 ∧
      (1 + unit ℤ 2 0 * unit ℤ 2 1) * (1 - unit ℤ 2 0 * unit ℤ 2 1) = 0 ∧
      1 + unit ℤ 2 0 * unit ℤ 2 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using finrank_eq_two_pow (R := ℤ) 2
  · have hmul : unit ℤ 2 0 * unit ℤ 2 1 = prodUnit ℤ 2 {0, 1} := by
      rw [prodUnit_def, Finset.prod_pair (by decide)]
    rw [hmul, prodUnit_sq]
    norm_num
  · exact (unit_injective (R := ℤ) 2).ne (by decide)
  · have hsq : (unit ℤ 2 0 * unit ℤ 2 1) ^ 2 = 1 := by
      have hmul : unit ℤ 2 0 * unit ℤ 2 1 = prodUnit ℤ 2 {0, 1} := by
        rw [prodUnit_def, Finset.prod_pair (by decide)]
      rw [hmul, prodUnit_sq]
      norm_num
    calc
      (1 + unit ℤ 2 0 * unit ℤ 2 1) * (1 - unit ℤ 2 0 * unit ℤ 2 1)
          = 1 - (unit ℤ 2 0 * unit ℤ 2 1) ^ 2 := by ring
      _ = 0 := by rw [hsq, sub_self]
  · intro h
    have h1 : prodUnit ℤ 2 {0, 1} = unit ℤ 2 0 * unit ℤ 2 1 := by
      rw [prodUnit_def, Finset.prod_pair (by decide)]
    have hrep := congrArg ((standardBasis ℤ 2).repr) h
    simp only [map_add, map_zero, ← h1, ← standardBasis_apply, Module.Basis.repr_self] at hrep
    have h0 := congrArg (fun f ↦ f (∅ : Finset (Fin 2))) hrep
    have hone : (1 : Multicomplex ℤ 2) = standardBasis ℤ 2 ∅ := by simp
    rw [hone, Module.Basis.repr_self] at h0
    simp at h0

end RealComplex

end Multicomplex
