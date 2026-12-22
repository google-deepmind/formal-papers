module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# Hochschild Cochain Complex and Cup Product

This file defines the Hochschild cochains `RingTheory.HochschildCochain R Λ n` of an associative
`R`-algebra `Λ` with coefficients in itself, the cup product making the direct sum
`RingTheory.HochschildComplex R Λ := ⨁ n, RingTheory.HochschildCochain R Λ n` an externally and
internally `ℤ`-graded `R`-algebra (`RingTheory.hochschildGrading R Λ`).

## Sign convention

In order to avoid any sign in the graded Leibniz rule
`d (x * y) = d x * y + (-1) ^ |x| • (x * d y)`, the cup product of an `m`-cochain `f` and an
`n`-cochain `g` carries the Koszul sign `(-1) ^ (m * n)`:

`(f ⌣ g)(a₀, …, a_{m+n-1}) = (-1) ^ (m * n) • f(a₀, …, a_{m-1}) * g(aₘ, …, a_{m+n-1})`.

## Main definitions

* `RingTheory.HochschildCochain`: `n`-cochains of an algebra `Λ` over `R` with coefficients in `Λ`.
* `RingTheory.HochschildCochain.piTensorEquiv`: identification of `n`-cochains with linear maps
  out of `PiTensorProduct R (fun _ : Fin n ↦ Λ)`.
* `RingTheory.HochschildCochain.one`, `RingTheory.HochschildCochain.cupProduct`,
  `RingTheory.HochschildCochain.cupProductHom`: unit and associative cup product on cochains,
  inducing `DirectSum.GRing` and `DirectSum.GAlgebra`.
* `RingTheory.HochschildComplex`: the Hochschild cochain complex `⨁ n, HochschildCochain R Λ n`.
* `RingTheory.hochschildGrading`: the internal `ℤ`-grading of `HochschildComplex R Λ`.

## References

* Kai Wang, Guodong Zhou, *A Symmetric Counterexample to the Snashall--Solberg Conjecture*,
  arXiv:2608.17706 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace RingTheory

open DirectSum

section Cochain

/-- A Hochschild `n`-cochain of an `R`-algebra `Λ` with coefficients in `Λ`, represented as an
`R`-multilinear map `Λⁿ → Λ`. -/
@[ext]
structure HochschildCochain (R Λ : Type*) [CommSemiring R] [Semiring Λ] [Algebra R Λ]
    (n : ℕ) where
  /-- The underlying `R`-multilinear map on `n`-tuples of `Λ`. -/
  toMultilinearMap : (Fin n → Λ) →ₘₗ[R] Λ

namespace HochschildCochain

section Semiring

variable {R Λ : Type*} [CommSemiring R] [Semiring Λ] [Algebra R Λ] {n : ℕ}

/-- `toMultilinearMap` is injective. -/
theorem toMultilinearMap_injective :
    Function.Injective (toMultilinearMap (R := R) (Λ := Λ) (n := n)) :=
  fun f g h ↦ by cases f; cases g; congr 1

/-- `HochschildCochain R Λ n` coerces to a function `(Fin n → Λ) → Λ`. -/
instance : FunLike (HochschildCochain R Λ n) (Fin n → Λ) Λ where
  coe f := f.toMultilinearMap
  coe_injective _ _ h := toMultilinearMap_injective (MultilinearMap.coe_injective h)

/-- Two cochains are equal when they agree on all tuples. -/
@[ext]
theorem ext_apply {f g : HochschildCochain R Λ n} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Zero `n`-cochain. -/
instance : Zero (HochschildCochain R Λ n) := ⟨⟨0⟩⟩

/-- Pointwise addition of `n`-cochains. -/
instance : Add (HochschildCochain R Λ n) := ⟨fun f g ↦ ⟨f.toMultilinearMap + g.toMultilinearMap⟩⟩

/-- Default inhabitant of `HochschildCochain R Λ n` is `0`. -/
instance : Inhabited (HochschildCochain R Λ n) := ⟨0⟩

/-- Pointwise scalar action on `n`-cochains. -/
instance {S : Type*} [DistribSMul S Λ] [SMulCommClass R S Λ] :
    SMul S (HochschildCochain R Λ n) := ⟨fun c f ↦ ⟨c • f.toMultilinearMap⟩⟩

/-- Additive commutative monoid structure on `HochschildCochain R Λ n`. -/
instance : AddCommMonoid (HochschildCochain R Λ n) :=
  toMultilinearMap_injective.addCommMonoid toMultilinearMap rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `HochschildCochain R Λ n`. -/
instance : Module R (HochschildCochain R Λ n) :=
  toMultilinearMap_injective.module R
    { toFun := toMultilinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

@[simp] theorem coe_mk (f : (Fin n → Λ) →ₘₗ[R] Λ) :
    ⇑(mk f : HochschildCochain R Λ n) = f := (rfl)

@[simp] theorem toMultilinearMap_mk (f : (Fin n → Λ) →ₘₗ[R] Λ) :
    (mk f : HochschildCochain R Λ n).toMultilinearMap = f := (rfl)

@[simp] theorem coe_toMultilinearMap (f : HochschildCochain R Λ n) :
    ⇑f.toMultilinearMap = f := (rfl)

@[simp] theorem zero_apply (a : Fin n → Λ) : (0 : HochschildCochain R Λ n) a = 0 := (rfl)

@[simp] theorem add_apply (f g : HochschildCochain R Λ n) (a : Fin n → Λ) :
    (f + g) a = f a + g a := (rfl)

@[simp] theorem smul_apply (c : R) (f : HochschildCochain R Λ n) (a : Fin n → Λ) :
    (c • f) a = c • f a := (rfl)

/-- Construct a `HochschildCochain` from a `MultilinearMap`. -/
def ofMultilinearMap (f : (Fin n → Λ) →ₘₗ[R] Λ) : HochschildCochain R Λ n := ⟨f⟩

@[simp] theorem ofMultilinearMap_apply (f : (Fin n → Λ) →ₘₗ[R] Λ)
    (a : Fin n → Λ) : ofMultilinearMap f a = f a := (rfl)

@[simp] theorem toMultilinearMap_ofMultilinearMap (f : (Fin n → Λ) →ₘₗ[R] Λ) :
    (ofMultilinearMap f).toMultilinearMap = f := (rfl)

@[simp] theorem ofMultilinearMap_toMultilinearMap (f : HochschildCochain R Λ n) :
    ofMultilinearMap f.toMultilinearMap = f := (rfl)

/-- The unit `0`-cochain sending the empty tuple to `1 : Λ`. -/
@[expose] def one : HochschildCochain R Λ 0 :=
  ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) _ 1⟩

@[simp] theorem one_apply (a : Fin 0 → Λ) : (one : HochschildCochain R Λ 0) a = 1 := (rfl)

end Semiring

section Equivs

variable (R Λ : Type*) [CommSemiring R] [Semiring Λ] [Algebra R Λ]

/-- Bundled `R`-linear equivalence between `HochschildCochain R Λ n` and multilinear maps. -/
def linearEquivMultilinear (n : ℕ) :
    HochschildCochain R Λ n ≃ₗ[R] ((Fin n → Λ) →ₘₗ[R] Λ) where
  toFun := toMultilinearMap
  invFun := ofMultilinearMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquivMultilinear_apply {n : ℕ} (f : HochschildCochain R Λ n) :
    linearEquivMultilinear R Λ n f = f.toMultilinearMap := (rfl)

@[simp] theorem linearEquivMultilinear_symm_apply {n : ℕ}
    (f : (Fin n → Λ) →ₘₗ[R] Λ) :
    (linearEquivMultilinear R Λ n).symm f = ofMultilinearMap f := (rfl)

/-- Identification of `HochschildCochain R Λ n` with linear maps out of the tensor power
`⨂[R] i : Fin n, Λ`, constructed via `PiTensorProduct.lift` / `PiTensorProduct.lift.symm`. -/
def piTensorEquiv (n : ℕ) :
    HochschildCochain R Λ n ≃ₗ[R] (PiTensorProduct R (fun _ : Fin n ↦ Λ) →ₗ[R] Λ) :=
  (linearEquivMultilinear R Λ n).trans PiTensorProduct.lift

@[simp] theorem piTensorEquiv_apply_tprod {n : ℕ} (f : HochschildCochain R Λ n)
    (a : Fin n → Λ) : piTensorEquiv R Λ n f (PiTensorProduct.tprod R a) = f a :=
  PiTensorProduct.lift.tprod a

@[simp] theorem piTensorEquiv_symm_apply {n : ℕ}
    (φ : PiTensorProduct R (fun _ : Fin n ↦ Λ) →ₗ[R] Λ) (a : Fin n → Λ) :
    (piTensorEquiv R Λ n).symm φ a = φ (PiTensorProduct.tprod R a) := (rfl)

/-- Degree-zero cochains are canonically identified with elements of `Λ`. -/
@[expose] def constOfIsEmpty : Λ ≃ₗ[R] HochschildCochain R Λ 0 :=
  (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R) (fun _ : Fin 0 ↦ Λ) Λ).trans
    (linearEquivMultilinear R Λ 0).symm

@[simp] theorem constOfIsEmpty_apply (x : Λ) (a : Fin 0 → Λ) : constOfIsEmpty R Λ x a = x := (rfl)

@[simp] theorem constOfIsEmpty_symm_apply (f : HochschildCochain R Λ 0) :
    (constOfIsEmpty R Λ).symm f = f 0 := (rfl)

/-- `HochschildCochain.one` equals `constOfIsEmpty R Λ 1`. -/
theorem one_def : (one : HochschildCochain R Λ 0) = constOfIsEmpty R Λ 1 := (rfl)

/-- Degree-one cochains are canonically identified with `R`-linear endomorphisms of `Λ`. -/
def ofSubsingleton : (Λ →ₗ[R] Λ) ≃ₗ[R] HochschildCochain R Λ 1 :=
  (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) Λ Λ (0 : Fin 1)).trans
    (linearEquivMultilinear R Λ 1).symm

@[simp] theorem ofSubsingleton_apply (φ : Λ →ₗ[R] Λ) (a : Fin 1 → Λ) :
    ofSubsingleton R Λ φ a = φ (a 0) := (rfl)

@[simp] theorem ofSubsingleton_symm_apply (f : HochschildCochain R Λ 1) (x : Λ) :
    (ofSubsingleton R Λ).symm f x = f (fun _ ↦ x) := (rfl)

end Equivs

section Ring

variable {R Λ : Type*} [CommSemiring R] [Ring Λ] [Algebra R Λ] {n : ℕ}

/-- Pointwise negation of `n`-cochains. -/
instance : Neg (HochschildCochain R Λ n) := ⟨fun f ↦ ⟨-f.toMultilinearMap⟩⟩

/-- Pointwise subtraction of `n`-cochains. -/
instance : Sub (HochschildCochain R Λ n) := ⟨fun f g ↦ ⟨f.toMultilinearMap - g.toMultilinearMap⟩⟩

/-- Additive commutative group structure on `HochschildCochain R Λ n`. -/
instance : AddCommGroup (HochschildCochain R Λ n) :=
  { toMultilinearMap_injective.addCommGroup toMultilinearMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    toAddCommMonoid := inferInstance }

@[simp] theorem neg_apply (f : HochschildCochain R Λ n) (a : Fin n → Λ) : (-f) a = -f a := (rfl)

@[simp] theorem sub_apply (f g : HochschildCochain R Λ n) (a : Fin n → Λ) :
    (f - g) a = f a - g a := (rfl)

@[simp] theorem zsmul_apply (k : ℤ) (f : HochschildCochain R Λ n) (a : Fin n → Λ) :
    (k • f) a = k • f a := (rfl)

end Ring

end HochschildCochain

end Cochain

section CupProduct

namespace HochschildCochain

section UpdateHelpers

variable {Λ : Type*}

private theorem comp_castAdd_update_castAdd {m n : ℕ} (a : Fin (m + n) → Λ) (j : Fin m)
    (x : Λ) : Function.update a (Fin.castAdd n j) x ∘ Fin.castAdd n =
      Function.update (a ∘ Fin.castAdd n) j x := by funext k; by_cases h : k = j <;> simp [h]

private theorem comp_natAdd_update_castAdd {m n : ℕ} (a : Fin (m + n) → Λ) (j : Fin m) (x : Λ) :
    Function.update a (Fin.castAdd n j) x ∘ Fin.natAdd m = a ∘ Fin.natAdd m := by
  funext k; rw [Function.comp_apply, Function.update_of_ne]; · rfl
  · simp [Fin.ext_iff]; omega

private theorem comp_castAdd_update_natAdd {m n : ℕ} (a : Fin (m + n) → Λ) (j : Fin n) (x : Λ) :
    Function.update a (Fin.natAdd m j) x ∘ Fin.castAdd n = a ∘ Fin.castAdd n := by
  funext k; rw [Function.comp_apply, Function.update_of_ne]; · rfl
  · simp [Fin.ext_iff]; omega

private theorem comp_natAdd_update_natAdd {m n : ℕ} (a : Fin (m + n) → Λ) (j : Fin n) (x : Λ) :
    Function.update a (Fin.natAdd m j) x ∘ Fin.natAdd m =
      Function.update (a ∘ Fin.natAdd m) j x := by funext k; by_cases h : k = j <;> simp [h]

end UpdateHelpers

variable {R Λ : Type*} [CommSemiring R] [Ring Λ] [Algebra R Λ]

private def cupProductRaw {m n : ℕ} (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) : (Fin (m + n) → Λ) →ₘₗ[R] Λ :=
  MultilinearMap.mk' (fun a ↦ f (a ∘ Fin.castAdd n) * g (a ∘ Fin.natAdd m))
    (fun a i x y ↦ by
      cases i using Fin.addCases with
      | left j =>
        simp only [comp_castAdd_update_castAdd, comp_natAdd_update_castAdd,
          MultilinearMap.map_update_add, ← coe_toMultilinearMap, add_mul]
      | right j =>
        simp only [comp_castAdd_update_natAdd, comp_natAdd_update_natAdd,
          MultilinearMap.map_update_add, ← coe_toMultilinearMap, mul_add])
    (fun a i c x ↦ by
      cases i using Fin.addCases with
      | left j =>
        simp only [comp_castAdd_update_castAdd, comp_natAdd_update_castAdd,
          MultilinearMap.map_update_smul, ← coe_toMultilinearMap, smul_mul_assoc]
      | right j =>
        simp only [comp_castAdd_update_natAdd, comp_natAdd_update_natAdd,
          MultilinearMap.map_update_smul, ← coe_toMultilinearMap, mul_smul_comm])

/-- The signed cup product of an `m`-cochain `f` and an `n`-cochain `g`:
`(f ⌣ g)(a₀, …, a_{m+n-1}) = (-1) ^ (m * n) • f(a₀, …, a_{m-1}) * g(aₘ, …, a_{m+n-1})`. -/
def cupProduct {m n : ℕ} (f : HochschildCochain R Λ m) (g : HochschildCochain R Λ n) :
    HochschildCochain R Λ (m + n) :=
  ⟨((-1 : ℤ) ^ (m * n)) • cupProductRaw f g⟩

@[simp] theorem cupProduct_apply {m n : ℕ} (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) (a : Fin (m + n) → Λ) :
    f.cupProduct g a =
      (-1 : ℤ) ^ (m * n) • (f (a ∘ Fin.castAdd n) * g (a ∘ Fin.natAdd m)) := (rfl)

@[simp] theorem zero_cupProduct {m n : ℕ} (g : HochschildCochain R Λ n) :
    (0 : HochschildCochain R Λ m).cupProduct g = 0 := by ext a; simp

@[simp] theorem cupProduct_zero {m n : ℕ} (f : HochschildCochain R Λ m) :
    f.cupProduct (0 : HochschildCochain R Λ n) = 0 := by ext a; simp

/-- The cup product is left-additive. -/
theorem add_cupProduct {m n : ℕ} (f₁ f₂ : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) :
    (f₁ + f₂).cupProduct g = f₁.cupProduct g + f₂.cupProduct g := by ext a; simp [add_mul, smul_add]

/-- The cup product is right-additive. -/
theorem cupProduct_add {m n : ℕ} (f : HochschildCochain R Λ m)
    (g₁ g₂ : HochschildCochain R Λ n) :
    f.cupProduct (g₁ + g₂) = f.cupProduct g₁ + f.cupProduct g₂ := by ext a; simp [mul_add, smul_add]

/-- The cup product is left `R`-homogeneous. -/
theorem smul_cupProduct {m n : ℕ} (c : R) (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) : (c • f).cupProduct g = c • f.cupProduct g := by
  ext a; simp [smul_comm]

/-- The cup product is right `R`-homogeneous. -/
theorem cupProduct_smul {m n : ℕ} (c : R) (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) : f.cupProduct (c • g) = c • f.cupProduct g := by
  ext a; simp [smul_comm]

/-- The cup product is left `ℤ`-homogeneous. -/
theorem zsmul_cupProduct {m n : ℕ} (k : ℤ) (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) : (k • f).cupProduct g = k • f.cupProduct g := by
  ext a; simp only [cupProduct_apply, zsmul_apply, smul_mul_assoc]
  exact smul_comm ((-1 : ℤ) ^ (m * n)) k _

/-- The cup product is right `ℤ`-homogeneous. -/
theorem cupProduct_zsmul {m n : ℕ} (k : ℤ) (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) : f.cupProduct (k • g) = k • f.cupProduct g := by
  ext a; simp only [cupProduct_apply, zsmul_apply, mul_smul_comm]
  exact smul_comm ((-1 : ℤ) ^ (m * n)) k _

/-- The cup product as a bilinear `R`-linear map. -/
def cupProductHom {m n : ℕ} :
    HochschildCochain R Λ m →ₗ[R] HochschildCochain R Λ n →ₗ[R]
      HochschildCochain R Λ (m + n) where
  toFun f :=
    { toFun := f.cupProduct
      map_add' := cupProduct_add f
      map_smul' := fun c g ↦ cupProduct_smul c f g }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ add_cupProduct f₁ f₂ g
  map_smul' c f := LinearMap.ext fun g ↦ smul_cupProduct c f g

@[simp] theorem cupProductHom_apply {m n : ℕ} (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) : cupProductHom f g = f.cupProduct g := (rfl)

/-- Graded multiplicative unit on `HochschildCochain R Λ`. -/
instance : GradedMonoid.GOne (HochschildCochain R Λ) := ⟨one⟩

/-- Graded cup-product multiplication on `HochschildCochain R Λ`. -/
instance : GradedMonoid.GMul (HochschildCochain R Λ) := ⟨fun f g ↦ f.cupProduct g⟩

private theorem gradedMonoid_sigma_ext {m n : ℕ} (h : m = n)
    {x : HochschildCochain R Λ m} {y : HochschildCochain R Λ n}
    (hxy : ∀ a : Fin n → Λ, x (a ∘ Fin.cast h) = y a) :
    GradedMonoid.mk m x = GradedMonoid.mk n y := by
  subst h; congr 1; exact ext_apply hxy

private theorem gradedMonoid_one_mul (x : GradedMonoid (HochschildCochain R Λ)) :
    1 * x = x := by
  rcases x with ⟨n, f⟩
  refine gradedMonoid_sigma_ext (Nat.zero_add n) fun a ↦ ?_
  change (one.cupProduct f) _ = f a
  simp only [cupProduct_apply, zero_mul, pow_zero, one_smul, one_apply, one_mul]
  exact congrArg f (funext fun i ↦ congrArg a (Fin.ext (by simp)))

private theorem gradedMonoid_mul_one (x : GradedMonoid (HochschildCochain R Λ)) :
    x * 1 = x := by
  rcases x with ⟨n, f⟩
  refine gradedMonoid_sigma_ext (Nat.add_zero n) fun a ↦ ?_
  change (f.cupProduct one) _ = f a
  simp only [cupProduct_apply, mul_zero, pow_zero, one_smul, one_apply, mul_one]
  exact congrArg f (funext fun i ↦ congrArg a (Fin.ext (by simp)))

private theorem gradedMonoid_mul_assoc (x y z : GradedMonoid (HochschildCochain R Λ)) :
    x * y * z = x * (y * z) := by
  rcases x with ⟨m, f⟩; rcases y with ⟨n, g⟩; rcases z with ⟨p, h⟩
  refine gradedMonoid_sigma_ext (Nat.add_assoc m n p) fun a ↦ ?_
  change ((f.cupProduct g).cupProduct h) _ = (f.cupProduct (g.cupProduct h)) a
  simp only [cupProduct_apply, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, mul_assoc]
  have hf : f (((a ∘ Fin.cast (Nat.add_assoc m n p)) ∘ Fin.castAdd p) ∘ Fin.castAdd n) =
      f (a ∘ Fin.castAdd (n + p)) := congrArg f (funext fun _ ↦ rfl)
  have hg : g (((a ∘ Fin.cast (Nat.add_assoc m n p)) ∘ Fin.castAdd p) ∘ Fin.natAdd m) =
      g ((a ∘ Fin.natAdd m) ∘ Fin.castAdd p) := congrArg g (funext fun _ ↦ rfl)
  have hh : h ((a ∘ Fin.cast (Nat.add_assoc m n p)) ∘ Fin.natAdd (m + n)) =
      h ((a ∘ Fin.natAdd m) ∘ Fin.natAdd n) :=
    congrArg h (funext fun i ↦ congrArg a (Fin.ext (by simp [Nat.add_assoc])))
  rw [hf, hg, hh]; congr 2; ring

private theorem gradedMonoid_map_mul (r s : R) :
    GradedMonoid.mk 0 (constOfIsEmpty R Λ (algebraMap R Λ (r * s))) =
      GradedMonoid.mk (0 + 0)
        ((constOfIsEmpty R Λ (algebraMap R Λ r)).cupProduct
          (constOfIsEmpty R Λ (algebraMap R Λ s))) :=
  gradedMonoid_sigma_ext rfl fun a ↦ by
    change constOfIsEmpty R Λ (algebraMap R Λ (r * s)) _ =
      ((constOfIsEmpty R Λ (algebraMap R Λ r)).cupProduct
        (constOfIsEmpty R Λ (algebraMap R Λ s))) a
    rw [cupProduct_apply]
    simp

private theorem gradedMonoid_commutes (r : R) (x : GradedMonoid (HochschildCochain R Λ)) :
    GradedMonoid.mk 0 (constOfIsEmpty R Λ (algebraMap R Λ r)) * x =
      x * GradedMonoid.mk 0 (constOfIsEmpty R Λ (algebraMap R Λ r)) := by
  rcases x with ⟨n, f⟩
  refine gradedMonoid_sigma_ext ((Nat.zero_add n).trans (Nat.add_zero n).symm) fun a ↦ ?_
  change ((constOfIsEmpty R Λ (algebraMap R Λ r)).cupProduct f) _ =
    (f.cupProduct (constOfIsEmpty R Λ (algebraMap R Λ r))) a
  simp only [cupProduct_apply, zero_mul, mul_zero, pow_zero, one_smul, constOfIsEmpty_apply,
    Algebra.commutes]
  congr 1; exact congrArg f (funext fun i ↦ congrArg a (Fin.ext (by simp)))

private theorem gradedMonoid_smul_def (r : R) (x : GradedMonoid (HochschildCochain R Λ)) :
    r • x = GradedMonoid.mk 0 (constOfIsEmpty R Λ (algebraMap R Λ r)) * x := by
  rcases x with ⟨n, f⟩
  refine gradedMonoid_sigma_ext (Nat.zero_add n).symm fun a ↦ ?_
  change (r • f) _ = ((constOfIsEmpty R Λ (algebraMap R Λ r)).cupProduct f) a
  simp only [smul_apply, cupProduct_apply, zero_mul, pow_zero, one_smul, constOfIsEmpty_apply]
  rw [Algebra.smul_def]
  congr 1; exact congrArg f (funext fun i ↦ congrArg a (Fin.ext (by simp)))

/-- Graded ring structure on `HochschildCochain R Λ` under the cup product. -/
instance instDirectSumGRing : DirectSum.GRing (HochschildCochain R Λ) where
  mul_zero := cupProduct_zero
  zero_mul := zero_cupProduct
  mul_add := cupProduct_add
  add_mul := add_cupProduct
  one_mul x := by exact gradedMonoid_one_mul x
  mul_one x := by exact gradedMonoid_mul_one x
  mul_assoc x y z := by exact gradedMonoid_mul_assoc x y z
  natCast k := constOfIsEmpty R Λ (k : Λ)
  natCast_zero := by simp
  natCast_succ k := by
    change constOfIsEmpty R Λ ((k + 1 : ℕ) : Λ) = constOfIsEmpty R Λ (k : Λ) + one
    simp [one_def]
  intCast k := constOfIsEmpty R Λ (k : Λ)
  intCast_ofNat k := by simp
  intCast_negSucc_ofNat k := by simp

/-- Graded `R`-algebra structure on `HochschildCochain R Λ`. -/
instance instDirectSumGAlgebra : DirectSum.GAlgebra R (HochschildCochain R Λ) where
  toFun := (constOfIsEmpty R Λ).toAddMonoidHom.comp (algebraMap R Λ).toAddMonoidHom
  map_one := by change constOfIsEmpty R Λ (algebraMap R Λ 1) = one; rw [map_one, one_def]
  map_mul r s := by exact gradedMonoid_map_mul r s
  commutes r x := by exact gradedMonoid_commutes r x
  smul_def r x := by exact gradedMonoid_smul_def r x

end HochschildCochain

end CupProduct

section Complex

variable (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ]

/-- The **Hochschild cochain complex** of an `R`-algebra `Λ`, realized as the direct sum
`⨁ n : ℕ, HochschildCochain R Λ n` with multiplication given by the signed cup product. -/
@[expose]
def HochschildComplex : Type _ :=
  DirectSum ℕ (HochschildCochain R Λ)

namespace HochschildComplex

/-- Default inhabitant of `HochschildComplex R Λ` is `0`. -/
instance : Inhabited (HochschildComplex R Λ) :=
  inferInstanceAs (Inhabited (DirectSum ℕ (HochschildCochain R Λ)))

/-- Ring structure on `HochschildComplex R Λ` induced by the cup product. -/
noncomputable instance : Ring (HochschildComplex R Λ) :=
  inferInstanceAs (Ring (DirectSum ℕ (HochschildCochain R Λ)))

/-- `R`-algebra structure on `HochschildComplex R Λ`. -/
noncomputable instance : Algebra R (HochschildComplex R Λ) :=
  inferInstanceAs (Algebra R (DirectSum ℕ (HochschildCochain R Λ)))

/-- Canonical `R`-linear inclusion of degree-`n` cochains into `HochschildComplex R Λ`. -/
def of (n : ℕ) : HochschildCochain R Λ n →ₗ[R] HochschildComplex R Λ :=
  DirectSum.lof R ℕ (HochschildCochain R Λ) n

/-- Degree-`n` component projection on `HochschildComplex R Λ`. -/
def coeff (n : ℕ) : HochschildComplex R Λ →ₗ[R] HochschildCochain R Λ n :=
  DFinsupp.lapply n

/-- Definitional unfolding of `HochschildComplex.of`. -/
theorem of_def (n : ℕ) :
    of R Λ n = DirectSum.lof R ℕ (HochschildCochain R Λ) n := by rfl

variable {R Λ}

@[simp] theorem coeff_of_self (n : ℕ) (f : HochschildCochain R Λ n) :
    coeff R Λ n (of R Λ n f) = f := DFinsupp.single_eq_same

/-- Evaluating the `n`-th component of a homogeneous element of degree `m ≠ n` gives zero. -/
theorem coeff_of_ne {m n : ℕ} (h : m ≠ n) (f : HochschildCochain R Λ m) :
    coeff R Λ n (of R Λ m f) = 0 := DFinsupp.single_eq_of_ne h.symm

/-- Componentwise formula for `coeff R Λ n (of R Λ m f)`. -/
theorem coeff_of (m n : ℕ) (f : HochschildCochain R Λ m) :
    coeff R Λ n (of R Λ m f) = if h : m = n then h ▸ f else 0 := by
  by_cases h : m = n
  · subst h; simp
  · simp [h, coeff_of_ne h]

@[ext] theorem ext {x y : HochschildComplex R Λ}
    (h : ∀ n, coeff R Λ n x = coeff R Λ n y) : x = y := DFinsupp.ext h

/-- The degree-`n` inclusion `HochschildComplex.of R Λ n` is injective. -/
theorem of_injective (n : ℕ) : Function.Injective (of R Λ n) := DFinsupp.single_injective

@[simp] theorem of_zero_one : of R Λ 0 HochschildCochain.one = 1 := by
  change DirectSum.lof R ℕ (HochschildCochain R Λ) 0 HochschildCochain.one = 1
  rw [DirectSum.lof_eq_of]
  exact (DirectSum.one_def (HochschildCochain R Λ)).symm

@[simp] theorem of_mul_of {m n : ℕ} (f : HochschildCochain R Λ m) (g : HochschildCochain R Λ n) :
    of R Λ m f * of R Λ n g = of R Λ (m + n) (f.cupProduct g) := by
  change DirectSum.lof R ℕ (HochschildCochain R Λ) m f *
      DirectSum.lof R ℕ (HochschildCochain R Λ) n g =
    DirectSum.lof R ℕ (HochschildCochain R Λ) (m + n) (f.cupProduct g)
  simp only [DirectSum.lof_eq_of]
  exact DirectSum.of_mul_of f g

/-- The `R`-algebra structure map lands in degree zero via `constOfIsEmpty`. -/
theorem algebraMap_apply (r : R) :
    algebraMap R (HochschildComplex R Λ) r =
      of R Λ 0 (HochschildCochain.constOfIsEmpty R Λ (algebraMap R Λ r)) := by
  change algebraMap R (DirectSum ℕ (HochschildCochain R Λ)) r =
    DirectSum.lof R ℕ (HochschildCochain R Λ) 0 _
  rw [DirectSum.lof_eq_of]
  exact DirectSum.algebraMap_apply R (HochschildCochain R Λ) r

/-- Induction principle on `HochschildComplex R Λ` by degree-homogeneous generators. -/
@[elab_as_elim]
protected theorem induction_on {motive : HochschildComplex R Λ → Prop}
    (x : HochschildComplex R Λ) (zero : motive 0)
    (of : ∀ (n : ℕ) (f : HochschildCochain R Λ n), motive (of R Λ n f))
    (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x :=
  DirectSum.induction_on x zero of add

/-- Two `R`-linear maps out of `HochschildComplex R Λ` agree if they agree on all degrees. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {φ ψ : HochschildComplex R Λ →ₗ[R] M}
    (h : ∀ n, φ.comp (of R Λ n) = ψ.comp (of R Λ n)) : φ = ψ :=
  DirectSum.linearMap_ext R h

private theorem of_eq_of_eq_comp_cast {m k : ℕ} (h : m = k)
    (x : HochschildCochain R Λ m) (y : HochschildCochain R Λ k)
    (hxy : ∀ a : Fin k → Λ, x (a ∘ Fin.cast h) = y a) :
    of R Λ m x = of R Λ k y := by
  subst h; congr 1; exact HochschildCochain.ext_apply hxy

end HochschildComplex

/-- The internal `ℤ`-grading on `HochschildComplex R Λ`, concentrated in non-negative degrees. -/
noncomputable def hochschildGrading : ℤ → Submodule R (HochschildComplex R Λ)
  | Int.ofNat n => LinearMap.range (HochschildComplex.of R Λ n)
  | Int.negSucc _ => ⊥

variable {R Λ}

/-- In non-negative degree `n`, `hochschildGrading` is the range of `HochschildComplex.of R Λ n`. -/
theorem hochschildGrading_ofNat (n : ℕ) :
    hochschildGrading R Λ (n : ℤ) = LinearMap.range (HochschildComplex.of R Λ n) := (rfl)

@[simp] theorem hochschildGrading_negSucc (k : ℕ) :
    hochschildGrading R Λ (Int.negSucc k) = ⊥ := (rfl)

@[simp] theorem mem_hochschildGrading_ofNat (n : ℕ) {x : HochschildComplex R Λ} :
    x ∈ hochschildGrading R Λ (n : ℤ) ↔
      ∃ f : HochschildCochain R Λ n, HochschildComplex.of R Λ n f = x := Iff.rfl

/-- Every degree-`n` homogeneous generator lies in `hochschildGrading R Λ n`. -/
theorem of_mem_hochschildGrading (n : ℕ) (f : HochschildCochain R Λ n) :
    HochschildComplex.of R Λ n f ∈ hochschildGrading R Λ (n : ℤ) := ⟨f, rfl⟩

variable (R Λ)

/-- The grading `hochschildGrading R Λ` makes `HochschildComplex R Λ` a graded monoid. -/
instance instGradedMonoidHochschildGrading :
    SetLike.GradedMonoid (hochschildGrading R Λ) where
  one_mem := ⟨HochschildCochain.one, HochschildComplex.of_zero_one⟩
  mul_mem := by
    intro p q x y hx hy
    cases p with
    | ofNat m =>
      cases q with
      | ofNat n =>
        obtain ⟨f, rfl⟩ := (mem_hochschildGrading_ofNat m).mp hx
        obtain ⟨g, rfl⟩ := (mem_hochschildGrading_ofNat n).mp hy
        rw [HochschildComplex.of_mul_of]
        exact of_mem_hochschildGrading (m + n) (f.cupProduct g)
      | negSucc _ => rw [hochschildGrading_negSucc, Submodule.mem_bot] at hy; simp [hy]
    | negSucc _ => rw [hochschildGrading_negSucc, Submodule.mem_bot] at hx; simp [hx]

/-- The `ℤ`-graded pieces of `HochschildComplex R Λ` form an internal direct sum. -/
theorem isInternal_hochschildGrading : DirectSum.IsInternal (hochschildGrading R Λ) := by
  have hfamily :
      (fun j : ℤ ↦ ⨆ i : ℕ, ⨆ _ : Int.ofNat i = j,
        DirectSum.summand R (HochschildCochain R Λ) i) =
      hochschildGrading R Λ := by
    funext j
    cases j with
    | ofNat n =>
      have hsub : (⨆ i : ℕ, ⨆ _ : Int.ofNat i = Int.ofNat n,
          DirectSum.summand R (HochschildCochain R Λ) i) =
          DirectSum.summand R (HochschildCochain R Λ) n :=
        le_antisymm (iSup₂_le fun _ hi ↦ (Int.ofNat.inj hi) ▸ le_rfl)
          (le_iSup_of_le n (le_iSup_of_le rfl le_rfl))
      rw [hsub, DirectSum.summand_def]; rfl
    | negSucc k =>
      simp only [hochschildGrading_negSucc]
      exact iSup_eq_bot.mpr fun i ↦ iSup_eq_bot.mpr fun hi ↦ by cases hi
  rw [← hfamily]
  exact (DirectSum.isInternal_summand (R := R) (M := HochschildCochain R Λ)).iSup_fiber Int.ofNat

/-- `HochschildComplex R Λ` is an internally `ℤ`-graded `R`-algebra under `hochschildGrading`. -/
noncomputable instance instGradedAlgebraHochschildGrading :
    GradedAlgebra (hochschildGrading R Λ) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_hochschildGrading R Λ)

end Complex

end RingTheory
