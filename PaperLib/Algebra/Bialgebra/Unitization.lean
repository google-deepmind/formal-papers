module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

import Mathlib.RingTheory.Artinian.Ring

/-!
# Coalgebra Unitization, Product-Counit Bialgebras, and Band Monoid Bialgebras

This module constructs three canonical families of bialgebras whose identity linear map is
convolution-idempotent (`id * id = id` in `WithConv`) and therefore admits neither a left nor a
right convolution inverse whenever the underlying data are nontrivial:

1. **Coalgebra unitization (`Coalgebra.Unitization`)**: adjoining a group-like algebra identity
   `(1, 0)` to `C` on `R ⊕ C` with `(r, c) * (s, d) = (r * s, (r + ε(c)) • d + s • c)`.
2. **Product-counit bialgebra (`Bialgebra.ProdCounit`)**: equipping `A × R` with `ε(a, r) = r` and
   `Δ(a, r) = (1, 1) ⊗ₜ (a, 0) + (a, r) ⊗ₜ (0, 1)`, yielding left Artinian non-Hopf bialgebras
   whenever `R` and `A` are left Artinian rings.
3. **Band monoid bialgebras**: `MonoidAlgebra R M` for any idempotent monoid (`∀ m : M, m * m = m`),
   together with `MonoidAlgebra R (ZMod 2) ≃ₐ[R] R × R` for multiplicative `(ZMod 2, *)`.

## Main declarations

- `IsIdempotentElem.eq_one_of_left_inv`, `IsIdempotentElem.eq_one_of_right_inv`: in any monoid, an
  idempotent element admitting a left or right inverse equals `1`.
- `Coalgebra.Unitization`, `Coalgebra.Unitization.equivProd`,
  `Coalgebra.Unitization.toProdLinearEquiv`, `Coalgebra.Unitization.instBialgebra`,
  `Coalgebra.Unitization.inrCoalgHom`, `Coalgebra.Unitization.convMul_id_self`,
  `Coalgebra.Unitization.not_exists_left_conv_inv_id`,
  `Coalgebra.Unitization.not_exists_right_conv_inv_id`,
  `Coalgebra.Unitization.not_exists_left_conv_inv_id_of_nontrivial`,
  `Coalgebra.Unitization.not_exists_right_conv_inv_id_of_nontrivial`: Radford's coalgebra
  unitization bialgebra and non-existence of one-sided convolution inverses of `LinearMap.id`.
- `Bialgebra.ProdCounit`, `Bialgebra.ProdCounit.toProdAlgEquiv`,
  `Bialgebra.ProdCounit.instBialgebra`, `Bialgebra.ProdCounit.isGroupLikeElem_zero_one`,
  `Bialgebra.ProdCounit.convMul_id_self`, `Bialgebra.ProdCounit.not_exists_left_conv_inv_id`,
  `Bialgebra.ProdCounit.not_exists_right_conv_inv_id`,
  `Bialgebra.ProdCounit.instIsArtinianRing`: dual product-counit bialgebra on `A × R` and transfer
  of left Artinianity.
- `MonoidAlgebra.convMul_id_self_of_mul_self`,
  `MonoidAlgebra.not_exists_left_conv_inv_id_of_mul_self`,
  `MonoidAlgebra.not_exists_right_conv_inv_id_of_mul_self`,
  `MonoidAlgebra.zmod2AlgEquivProd`, `MonoidAlgebra.not_exists_left_conv_inv_id_zmod2`,
  `MonoidAlgebra.not_exists_right_conv_inv_id_zmod2`: band monoid bialgebras and the `ZMod 2`
  witness.
-/

public section

/-! ### Idempotent one-sided inverse obstruction in monoids -/

section ConvolutionIdempotentObstruction

universe u

/-- In any monoid `M`, if an idempotent element `e` (`e * e = e`) admits a left inverse `g * e = 1`,
then `e = 1`. -/
theorem IsIdempotentElem.eq_one_of_left_inv {M : Type u} [Monoid M]
    {e g : M} (he : IsIdempotentElem e) (hleft : g * e = 1) : e = 1 :=
  calc e = 1 * e := (one_mul e).symm
    _ = (g * e) * e := by rw [hleft]
    _ = g * (e * e) := mul_assoc g e e
    _ = g * e := by rw [he.eq]
    _ = 1 := hleft

/-- In any monoid `M`, if an idempotent element `e` (`e * e = e`) admits a right inverse
`e * g = 1`, then `e = 1`. -/
theorem IsIdempotentElem.eq_one_of_right_inv {M : Type u} [Monoid M]
    {e g : M} (he : IsIdempotentElem e) (hright : e * g = 1) : e = 1 :=
  calc e = e * 1 := (mul_one e).symm
    _ = e * (e * g) := by rw [hright]
    _ = (e * e) * g := (mul_assoc e e g).symm
    _ = e * g := by rw [he.eq]
    _ = 1 := hright

end ConvolutionIdempotentObstruction

/-! ### Radford's coalgebra unitization bialgebra -/

section Unitization

open WithConv
open scoped TensorProduct

universe u v

/-- Radford's coalgebra unitization carrier `R ⊕ C`, adjoining a group-like algebra identity to an
arbitrary `R`-coalgebra `C`.

This is intentionally a distinct carrier from Mathlib's `_root_.Unitization R A`: Mathlib's
`_root_.Unitization` equips `R × A` with a global `Semiring` instance for `[NonUnitalSemiring A]`
(the Dorroh multiplication `(r, a) * (s, b) = (r * s, r • b + s • a + a * b)`), which would
conflict with Radford's counit-twisted multiplication
`(r, c) * (s, d) = (r * s, (r + ε(c)) • d + s • c)` whenever `C` is itself a bialgebra or ring. -/
@[ext]
structure Coalgebra.Unitization (R : Type u) (C : Type v) where
  /-- Scalar component in `R`. -/
  fst : R
  /-- Coalgebra component in `C`. -/
  snd : C

namespace Coalgebra.Unitization

/-- Canonical equivalence between the carrier `Coalgebra.Unitization R C` and `R × C`. -/
def equivProd (R : Type u) (C : Type v) : Unitization R C ≃ R × C where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Coalgebra.Unitization.equivProd` at `x`. -/
@[simp, grind =]
theorem equivProd_apply {R : Type u} {C : Type v} (x : Unitization R C) :
    equivProd R C x = (x.fst, x.snd) := (rfl)

/-- Evaluation of `(Coalgebra.Unitization.equivProd R C).symm` at `p : R × C`. -/
@[simp, grind =]
theorem equivProd_symm_apply {R : Type u} {C : Type v} (p : R × C) :
    (equivProd R C).symm p = ⟨p.1, p.2⟩ := (rfl)

section AddCommMonoid

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C]

/-- Componentwise zero `(0, 0)` on `Coalgebra.Unitization R C`. -/
instance instZero : Zero (Unitization R C) := ⟨⟨0, 0⟩⟩

/-- Componentwise addition on `Coalgebra.Unitization R C`. -/
instance instAdd : Add (Unitization R C) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Componentwise `ℕ`-scalar multiplication on `Coalgebra.Unitization R C`. -/
instance instSMulNat : SMul ℕ (Unitization R C) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

/-- Adjoined multiplicative identity `(1, 0)` on `Coalgebra.Unitization R C`. -/
instance instOne : One (Unitization R C) := ⟨⟨1, 0⟩⟩

/-- First coordinate of `0 : Unitization R C` is `0`. -/
@[simp] lemma fst_zero : (0 : Unitization R C).fst = 0 := (rfl)

/-- Second coordinate of `0 : Unitization R C` is `0`. -/
@[simp] lemma snd_zero : (0 : Unitization R C).snd = 0 := (rfl)

/-- First coordinate of `x + y` in `Unitization R C` is `x.fst + y.fst`. -/
@[simp] lemma fst_add (x y : Unitization R C) : (x + y).fst = x.fst + y.fst := (rfl)

/-- Second coordinate of `x + y` in `Unitization R C` is `x.snd + y.snd`. -/
@[simp] lemma snd_add (x y : Unitization R C) : (x + y).snd = x.snd + y.snd := (rfl)

/-- First coordinate of `n • x` in `Unitization R C` for `n : ℕ` is `n • x.fst`. -/
@[simp] lemma fst_nsmul (n : ℕ) (x : Unitization R C) : (n • x).fst = n • x.fst := (rfl)

/-- Second coordinate of `n • x` in `Unitization R C` for `n : ℕ` is `n • x.snd`. -/
@[simp] lemma snd_nsmul (n : ℕ) (x : Unitization R C) : (n • x).snd = n • x.snd := (rfl)

/-- Pairing `(0, 0)` constructs `0 : Unitization R C`. -/
@[simp] lemma mk_zero_zero : (⟨0, 0⟩ : Unitization R C) = 0 := (rfl)

/-- First coordinate of `1 : Unitization R C` is `1`. -/
@[simp] lemma fst_one : (1 : Unitization R C).fst = 1 := (rfl)

/-- Second coordinate of `1 : Unitization R C` is `0`. -/
@[simp] lemma snd_one : (1 : Unitization R C).snd = 0 := (rfl)

/-- Pairing `(1, 0)` constructs `1 : Unitization R C`. -/
@[simp] lemma mk_one_zero : (⟨1, 0⟩ : Unitization R C) = 1 := (rfl)

/-- Componentwise `AddCommMonoid` structure on `Coalgebra.Unitization R C`. -/
instance instAddCommMonoid : AddCommMonoid (Unitization R C) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [add_nsmul, add_mul]
  add_comm a b := by ext <;> simp [add_comm]

end AddCommMonoid

section CommSemiring

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C]

/-- Componentwise `R`-scalar multiplication on `Coalgebra.Unitization R C`. -/
instance instSMul : SMul R (Unitization R C) := ⟨fun r x ↦ ⟨r * x.fst, r • x.snd⟩⟩

/-- First coordinate of `r • x` in `Unitization R C` is `r * x.fst`. -/
@[simp] lemma fst_smul (r : R) (x : Unitization R C) : (r • x).fst = r * x.fst := (rfl)

/-- Second coordinate of `r • x` in `Unitization R C` is `r • x.snd`. -/
@[simp] lemma snd_smul (r : R) (x : Unitization R C) : (r • x).snd = r • x.snd := (rfl)

/-- Componentwise `Module R` structure on `Coalgebra.Unitization R C`. -/
instance instModule : Module R (Unitization R C) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_assoc, mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [mul_add, smul_add]
  add_smul r s x := by ext <;> simp [add_mul, add_smul]
  zero_smul x := by ext <;> simp

/-- Canonical `R`-linear equivalence `Coalgebra.Unitization R C ≃ₗ[R] R × C`. -/
def toProdLinearEquiv : Unitization R C ≃ₗ[R] R × C where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `Coalgebra.Unitization.toProdLinearEquiv` at `x`. -/
@[simp, grind =]
theorem toProdLinearEquiv_apply (x : Unitization R C) :
    toProdLinearEquiv x = (x.fst, x.snd) := (rfl)

/-- Evaluation of `Coalgebra.Unitization.toProdLinearEquiv.symm` at `p : R × C`. -/
@[simp, grind =]
theorem toProdLinearEquiv_symm_apply (p : R × C) :
    toProdLinearEquiv.symm p = ⟨p.1, p.2⟩ := (rfl)

/-- Second-coordinate `R`-linear inclusion `c ↦ (0, c)` into `Coalgebra.Unitization R C`. -/
def inr : C →ₗ[R] Unitization R C :=
  ⟨⟨fun c ↦ ⟨0, c⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

private def fstLM : Unitization R C →ₗ[R] R := ⟨⟨fun x ↦ x.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def sndLM : Unitization R C →ₗ[R] C := ⟨⟨fun x ↦ x.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Evaluating `inr c` returns `⟨0, c⟩` in `Unitization R C`. -/
@[simp, grind =] lemma inr_apply (c : C) : (inr c : Unitization R C) = ⟨0, c⟩ := (rfl)

private lemma eq_inl_add_inr (x : Unitization R C) :
    x = x.fst • (1 : Unitization R C) + inr x.snd := by ext <;> simp

variable [Coalgebra R C]

/-- Radford's unitization multiplication `(r, c) * (s, d) = (r * s, (r + ε(c)) • d + s • c)` on
`Coalgebra.Unitization R C`. -/
instance instMul : Mul (Unitization R C) where
  mul x y := ⟨x.fst * y.fst, (x.fst + Coalgebra.counit (R := R) x.snd) • y.snd + y.fst • x.snd⟩

/-- First coordinate of `x * y` in `Unitization R C` is `x.fst * y.fst`. -/
@[simp] lemma fst_mul (x y : Unitization R C) : (x * y).fst = x.fst * y.fst := (rfl)

/-- Second coordinate of `x * y` in `Unitization R C` is
`(x.fst + Coalgebra.counit (R := R) x.snd) • y.snd + y.fst • x.snd`. -/
@[simp] lemma snd_mul (x y : Unitization R C) :
    (x * y).snd = (x.fst + Coalgebra.counit (R := R) x.snd) • y.snd + y.fst • x.snd := (rfl)

/-- Associative unital `Semiring` structure on `Coalgebra.Unitization R C`. -/
instance instSemiring : Semiring (Unitization R C) where
  left_distrib a b c := by
    ext
    · exact mul_add a.fst b.fst c.fst
    · simp only [snd_mul, fst_add, snd_add, smul_add, add_smul]; abel
  right_distrib a b c := by
    ext
    · exact add_mul a.fst b.fst c.fst
    · simp only [snd_mul, fst_add, snd_add, map_add, smul_add, add_smul]; abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by
    ext
    · exact mul_assoc a.fst b.fst c.fst
    · calc ((a * b) * c).snd
          = (a.fst * b.fst) • c.snd + (a.fst * Coalgebra.counit b.snd) • c.snd +
              (Coalgebra.counit a.snd * Coalgebra.counit b.snd) • c.snd +
              (b.fst * Coalgebra.counit a.snd) • c.snd +
              (c.fst * a.fst) • b.snd + (c.fst * Coalgebra.counit a.snd) • b.snd +
              (c.fst * b.fst) • a.snd := by
            simp only [snd_mul, fst_mul, map_add, LinearMap.map_smul, smul_eq_mul,
              smul_add, add_smul, ← mul_smul]; abel
        _ = (a.fst * b.fst) • c.snd + (Coalgebra.counit a.snd * b.fst) • c.snd +
              (a.fst * Coalgebra.counit b.snd) • c.snd +
              (Coalgebra.counit a.snd * Coalgebra.counit b.snd) • c.snd +
              (a.fst * c.fst) • b.snd + (Coalgebra.counit a.snd * c.fst) • b.snd +
              (b.fst * c.fst) • a.snd := by
            rw [mul_comm b.fst (Coalgebra.counit a.snd), mul_comm c.fst a.fst,
              mul_comm c.fst (Coalgebra.counit a.snd), mul_comm c.fst b.fst]; abel
        _ = (a * (b * c)).snd := by
            simp only [snd_mul, fst_mul, smul_add, add_smul, add_mul, ← mul_smul]; abel
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

/-- Canonical `Algebra R` structure on `Coalgebra.Unitization R C` via `r ↦ (r, 0)`. -/
instance instAlgebra : Algebra R (Unitization R C) where
  algebraMap := { toFun := fun r ↦ ⟨r, 0⟩, map_one' := rfl, map_mul' := fun _ _ ↦ by ext <;> simp,
                  map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' r x := by
    ext
    · exact mul_comm r x.fst
    · simp [add_comm]
  smul_def' r x := by ext <;> simp

/-- Evaluating `algebraMap R (Unitization R C) r` returns `⟨r, 0⟩`. -/
@[simp] lemma algebraMap_apply (r : R) : algebraMap R (Unitization R C) r = ⟨r, 0⟩ := (rfl)

private def counitAlgHom' : Unitization R C →ₐ[R] R where
  toFun x := x.fst + Coalgebra.counit (R := R) x.snd
  map_one' := by simp
  map_mul' x y := by simp only [fst_mul, snd_mul, map_add, LinearMap.map_smul, smul_eq_mul]; ring
  map_zero' := by simp
  map_add' x y := by simp only [fst_add, snd_add, map_add]; abel
  commutes' r := by simp

private def comulLM : Unitization R C →ₗ[R] Unitization R C ⊗[R] Unitization R C :=
  ((_root_.TensorProduct.mk R (Unitization R C) (Unitization R C) 1) ∘ₗ
      ⟨⟨fun r ↦ ⟨r, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩ ∘ₗ fstLM) +
    (_root_.TensorProduct.map (inr (R := R) (C := C)) inr ∘ₗ Coalgebra.comul ∘ₗ sndLM)

private lemma comulLM_one :
    comulLM (1 : Unitization R C) = (1 : Unitization R C) ⊗ₜ[R] (1 : Unitization R C) := by
  simp [comulLM, fstLM, sndLM]

private lemma comulLM_inr (c : C) :
    comulLM (inr (R := R) c) =
      _root_.TensorProduct.map (inr (R := R) (C := C)) inr (Coalgebra.comul c) := by
  simp [comulLM, fstLM, sndLM]

/-- Direct-sum `Coalgebra R` structure on `Coalgebra.Unitization R C`. -/
instance instCoalgebra : Coalgebra R (Unitization R C) where
  comul :=
    ((_root_.TensorProduct.mk R (Unitization R C) (Unitization R C) 1) ∘ₗ
      ⟨⟨fun r ↦ ⟨r, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩ ∘ₗ
      ⟨⟨fun x ↦ x.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩) +
    (_root_.TensorProduct.map (inr (R := R) (C := C)) inr ∘ₗ Coalgebra.comul ∘ₗ
      ⟨⟨fun x ↦ x.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
  counit :=
    { toFun := fun x ↦ x.fst + Coalgebra.counit (R := R) x.snd
      map_add' := fun x y ↦ by simp only [fst_add, snd_add, map_add]; abel
      map_smul' := fun r x ↦ by
        simp only [fst_smul, snd_smul, LinearMap.map_smul, smul_eq_mul, RingHom.id_apply, mul_add] }
  coassoc := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply]
    change (_root_.TensorProduct.assoc R _ _ _) (comulLM.rTensor _ (comulLM x)) =
      comulLM.lTensor _ (comulLM x)
    conv_lhs => rw [eq_inl_add_inr x]
    conv_rhs => rw [eq_inl_add_inr x]
    simp only [map_add, map_smul]; congr 1
    · congr 1; rw [comulLM_one]; simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, comulLM_one]
    · let inr' := inr (R := R) (C := C)
      have h1 : comulLM.rTensor (Unitization R C) (comulLM (inr' x.snd)) =
          _root_.TensorProduct.map (_root_.TensorProduct.map inr' inr') inr'
            ((Coalgebra.comul (R := R) (A := C)).rTensor C (Coalgebra.comul x.snd)) := by
        rw [comulLM_inr]
        have hcomp : comulLM.rTensor (Unitization R C) ∘ₗ _root_.TensorProduct.map inr' inr' =
            _root_.TensorProduct.map (_root_.TensorProduct.map inr' inr') inr' ∘ₗ
              (Coalgebra.comul (R := R) (A := C)).rTensor C :=
          _root_.TensorProduct.ext' fun a b ↦ by
            simp only [inr', LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
              LinearMap.rTensor_tmul, comulLM_inr]
        exact LinearMap.congr_fun hcomp (Coalgebra.comul x.snd)
      have h2 : comulLM.lTensor (Unitization R C) (comulLM (inr' x.snd)) =
          _root_.TensorProduct.map inr' (_root_.TensorProduct.map inr' inr')
            ((Coalgebra.comul (R := R) (A := C)).lTensor C (Coalgebra.comul x.snd)) := by
        rw [comulLM_inr]
        have hcomp : comulLM.lTensor (Unitization R C) ∘ₗ _root_.TensorProduct.map inr' inr' =
            _root_.TensorProduct.map inr' (_root_.TensorProduct.map inr' inr') ∘ₗ
              (Coalgebra.comul (R := R) (A := C)).lTensor C :=
          _root_.TensorProduct.ext' fun a b ↦ by
            simp only [inr', LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
              LinearMap.lTensor_tmul, comulLM_inr]
        exact LinearMap.congr_fun hcomp (Coalgebra.comul x.snd)
      have hassoc : (_root_.TensorProduct.assoc R (Unitization R C) (Unitization R C)
            (Unitization R C)).toLinearMap ∘ₗ
          _root_.TensorProduct.map (_root_.TensorProduct.map inr inr) inr =
          _root_.TensorProduct.map inr (_root_.TensorProduct.map inr inr) ∘ₗ
            (_root_.TensorProduct.assoc R C C C).toLinearMap := by ext u v w; rfl
      change (_root_.TensorProduct.assoc R _ _ _).toLinearMap
          (comulLM.rTensor _ (comulLM (inr x.snd))) = comulLM.lTensor _ (comulLM (inr x.snd))
      rw [h1, h2, ← LinearMap.comp_apply, hassoc, LinearMap.comp_apply]
      exact congrArg (_root_.TensorProduct.map inr (_root_.TensorProduct.map inr inr))
        (Coalgebra.coassoc_apply x.snd)
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun x ↦ ?_
    change counitAlgHom'.toLinearMap.rTensor _ (comulLM x) =
      (_root_.TensorProduct.mk R R (Unitization R C) 1) x
    conv_lhs => rw [eq_inl_add_inr x]
    conv_rhs => rw [eq_inl_add_inr x]
    simp only [map_add, map_smul]; congr 1
    · congr 1; rw [comulLM_one]; simp [counitAlgHom']
    · rw [comulLM_inr]
      let inr' := inr (R := R) (C := C)
      have hcomp : counitAlgHom'.toLinearMap.rTensor (Unitization R C) ∘ₗ
          _root_.TensorProduct.map inr' inr' =
          inr'.lTensor R ∘ₗ (Coalgebra.counit (R := R) (A := C)).rTensor C :=
        _root_.TensorProduct.ext' fun a b ↦ by simp [inr', counitAlgHom']
      exact (LinearMap.congr_fun hcomp (Coalgebra.comul x.snd)).trans
        (by rw [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]; rfl)
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun x ↦ ?_
    change counitAlgHom'.toLinearMap.lTensor _ (comulLM x) =
      ((_root_.TensorProduct.mk R (Unitization R C) R).flip 1) x
    conv_lhs => rw [eq_inl_add_inr x]
    conv_rhs => rw [eq_inl_add_inr x]
    simp only [map_add, map_smul]; congr 1
    · congr 1; rw [comulLM_one]; simp [counitAlgHom']
    · rw [comulLM_inr]
      let inr' := inr (R := R) (C := C)
      have hcomp : counitAlgHom'.toLinearMap.lTensor (Unitization R C) ∘ₗ
          _root_.TensorProduct.map inr' inr' =
          inr'.rTensor R ∘ₗ (Coalgebra.counit (R := R) (A := C)).lTensor C :=
        _root_.TensorProduct.ext' fun a b ↦ by simp [inr', counitAlgHom']
      exact (LinearMap.congr_fun hcomp (Coalgebra.comul x.snd)).trans
        (by rw [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]; rfl)

private lemma inr_mul_inr (c d : C) :
    (inr (R := R) c) * (inr d) = Coalgebra.counit (R := R) c • inr d := by ext <;> simp

private lemma comul_eq_comulLM : Coalgebra.comul (R := R) (A := Unitization R C) = comulLM := by
  ext x; rfl

private lemma counit_eq_counitAlgHom :
    Coalgebra.counit (R := R) (A := Unitization R C) = counitAlgHom'.toLinearMap := by ext x; rfl

/-- Evaluation of `Coalgebra.counit` on `Coalgebra.Unitization R C`:
`ε(x) = x.fst + ε_C(x.snd)`. -/
@[simp, grind =]
theorem counit_apply (x : Unitization R C) :
    Coalgebra.counit (R := R) x = x.fst + Coalgebra.counit (R := R) x.snd := (rfl)

/-- Evaluation of `Coalgebra.comul` on `Coalgebra.Unitization R C`:
`Δ(x) = x.fst • (1 ⊗ₜ 1) + (inr ⊗ inr)(Δ_C(x.snd))`. -/
@[simp, grind =]
theorem comul_apply (x : Unitization R C) :
    Coalgebra.comul (R := R) x =
      x.fst • ((1 : Unitization R C) ⊗ₜ[R] (1 : Unitization R C)) +
        _root_.TensorProduct.map (inr (R := R) (C := C)) inr (Coalgebra.comul x.snd) := by
  rw [comul_eq_comulLM]
  have hinl : (⟨x.fst, 0⟩ : Unitization R C) = x.fst • (1 : Unitization R C) := by ext <;> simp
  simp [comulLM, fstLM, sndLM, hinl]

private lemma map_inr_mul_map_inr (c d : C) :
    (_root_.TensorProduct.map (inr (R := R) (C := C)) inr (Coalgebra.comul c)) *
      (_root_.TensorProduct.map (inr (R := R) (C := C)) inr (Coalgebra.comul d)) =
      Coalgebra.counit (R := R) c •
        _root_.TensorProduct.map (inr (R := R) (C := C)) inr (Coalgebra.comul d) := by
  let zc : C ⊗[R] C := Coalgebra.comul (R := R) c
  let zd : C ⊗[R] C := Coalgebra.comul (R := R) d
  have hcounit : Coalgebra.counit (R := R) c =
      _root_.TensorProduct.lid R R
        (_root_.TensorProduct.map (Coalgebra.counit (R := R) (A := C))
          (Coalgebra.counit (R := R) (A := C)) zc) := by
    have h1 : (_root_.TensorProduct.rid R C)
        ((Coalgebra.counit (R := R) (A := C)).lTensor C zc) = c := by
      change (_root_.TensorProduct.rid R C) ((Coalgebra.counit (R := R)).lTensor C
        (Coalgebra.comul c)) = c
      rw [Coalgebra.lTensor_counit_comul]; simp
    have h := congrArg (Coalgebra.counit (R := R) (A := C)) h1.symm
    have hl : Coalgebra.counit (R := R) (A := C) ((_root_.TensorProduct.rid R C)
        ((Coalgebra.counit (R := R) (A := C)).lTensor C zc)) =
        _root_.TensorProduct.lid R R
          (_root_.TensorProduct.map (Coalgebra.counit (R := R) (A := C))
            (Coalgebra.counit (R := R) (A := C)) zc) :=
      _root_.TensorProduct.inductionOn (motive := fun w ↦
        Coalgebra.counit (R := R) (A := C) ((_root_.TensorProduct.rid R C)
          ((Coalgebra.counit (R := R) (A := C)).lTensor C w)) =
          _root_.TensorProduct.lid R R
            (_root_.TensorProduct.map (Coalgebra.counit (R := R) (A := C))
              (Coalgebra.counit (R := R) (A := C)) w)) zc
        (fun a b ↦ by simp [mul_comm])
        (fun _ _ ih₁ ih₂ ↦ by simp [map_add, ih₁, ih₂])
    exact h.trans hl
  rw [hcounit]
  let cc := _root_.TensorProduct.map
    (Coalgebra.counit (R := R) (A := C)) (Coalgebra.counit (R := R) (A := C))
  change (_root_.TensorProduct.map inr inr zc) * (_root_.TensorProduct.map inr inr zd) =
    (_root_.TensorProduct.lid R R (cc zc)) • _root_.TensorProduct.map inr inr zd
  refine _root_.TensorProduct.inductionOn (motive := fun w₁ ↦
    (_root_.TensorProduct.map inr inr w₁) * (_root_.TensorProduct.map inr inr zd) =
      (_root_.TensorProduct.lid R R (cc w₁)) • _root_.TensorProduct.map inr inr zd) zc
    (fun c₁ c₂ ↦ _root_.TensorProduct.inductionOn (motive := fun w₂ ↦
      (inr c₁ ⊗ₜ[R] inr c₂) * (_root_.TensorProduct.map inr inr w₂) =
        (Coalgebra.counit (R := R) c₁ * Coalgebra.counit (R := R) c₂) •
          _root_.TensorProduct.map inr inr w₂) zd
      (fun d₁ d₂ ↦ by
        change (inr c₁ ⊗ₜ[R] inr c₂) * (inr d₁ ⊗ₜ[R] inr d₂) =
          (Coalgebra.counit c₁ * Coalgebra.counit c₂) • (inr d₁ ⊗ₜ[R] inr d₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul, inr_mul_inr, inr_mul_inr,
          _root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul', smul_smul, mul_comm])
      (fun u v ih₁ ih₂ ↦ by
        rw [map_add, mul_add, ih₁, ih₂, ← smul_add (Coalgebra.counit c₁ * Coalgebra.counit c₂)]))
    (fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, map_add, add_mul, add_smul, ih₁, ih₂])

/-- `Bialgebra R (Unitization R C)` structure extending the coalgebra structure of `C`. -/
instance instBialgebra : Bialgebra R (Unitization R C) :=
  Bialgebra.mk' R (Unitization R C)
    (by rw [counit_eq_counitAlgHom]; exact map_one counitAlgHom')
    (fun {a b} ↦ by rw [counit_eq_counitAlgHom]; exact map_mul counitAlgHom' a b)
    (by rw [comul_eq_comulLM]; exact comulLM_one)
    (fun {a b} ↦ by
      rw [comul_eq_comulLM]
      have ha := eq_inl_add_inr a; have hb := eq_inl_add_inr b
      have hmul_ab : a * b =
          (a.fst * b.fst) • (1 : Unitization R C) +
            ((a.fst + Coalgebra.counit a.snd) • inr b.snd + b.fst • inr a.snd) := by ext <;> simp
      rw [hmul_ab, map_add, map_add, map_smul, map_smul, map_smul]
      conv_rhs => rw [ha, hb]
      simp only [map_add, map_smul, comulLM_one, comulLM_inr, add_mul, mul_add,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      have hone : ((1 : Unitization R C) ⊗ₜ[R] (1 : Unitization R C)) = 1 := rfl
      rw [hone, one_mul, one_mul, mul_one, map_inr_mul_map_inr, add_smul, smul_add,
        smul_smul, mul_comm b.fst a.fst]; abel)

/-- Canonical coalgebra inclusion `C →ₗc[R] Unitization R C` sending `c ↦ (0, c)`. -/
def inrCoalgHom : C →ₗc[R] Unitization R C where
  toLinearMap := inr
  counit_comp := by ext c; rw [LinearMap.comp_apply, counit_eq_counitAlgHom]; simp [counitAlgHom']
  map_comp_comul := by
    ext c; rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_eq_comulLM, comulLM_inr]

/-- Definitional underlying linear map of `Coalgebra.Unitization.inrCoalgHom`. -/
theorem inrCoalgHom_def : (inrCoalgHom (R := R) (C := C)).toLinearMap = inr := (rfl)

/-- Evaluation of `Coalgebra.Unitization.inrCoalgHom` on `c : C` returns `inr c`. -/
@[simp, grind =]
theorem inrCoalgHom_apply (c : C) : inrCoalgHom (R := R) c = inr c := (rfl)

/-- The canonical coalgebra inclusion `inrCoalgHom : C →ₗc[R] Unitization R C` is injective. -/
theorem inrCoalgHom_injective : Function.Injective (inrCoalgHom (R := R) (C := C)) :=
  fun _ _ h ↦ congrArg snd h

/-- In the coalgebra unitization `Unitization R C`, the identity linear map is
convolution-idempotent: `toConv LinearMap.id * toConv LinearMap.id = toConv LinearMap.id`. -/
theorem convMul_id_self :
    (toConv (LinearMap.id : Unitization R C →ₗ[R] Unitization R C)) *
      toConv LinearMap.id = toConv LinearMap.id := by
  apply WithConv.ext; refine LinearMap.ext fun x ↦ ?_
  rw [eq_inl_add_inr x, map_add, map_smul]; congr 1
  · congr 1; rw [LinearMap.convMul_apply, comul_eq_comulLM, comulLM_one]
    exact one_mul (1 : Unitization R C)
  · rw [LinearMap.convMul_apply, comul_eq_comulLM, comulLM_inr]
    change LinearMap.mul' R (Unitization R C)
      (_root_.TensorProduct.map LinearMap.id LinearMap.id
        (_root_.TensorProduct.map inr inr (Coalgebra.comul x.snd))) = inr x.snd
    rw [_root_.TensorProduct.map_id, LinearMap.id_apply]
    have hcomp : LinearMap.mul' R (Unitization R C) ∘ₗ _root_.TensorProduct.map inr inr =
        inr ∘ₗ (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := C)).rTensor C :=
      _root_.TensorProduct.ext' fun a b ↦ by
        simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
          LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul,
            map_smul,
          inr_mul_inr]
    exact (LinearMap.congr_fun hcomp (Coalgebra.comul x.snd)).trans
      (by rw [LinearMap.comp_apply, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]; simp)

/-- Whenever `C` contains a nonzero element, the identity map of `Unitization R C` admits no left
convolution inverse. -/
theorem not_exists_left_conv_inv_id (hc : ∃ c : C, c ≠ 0) :
    ¬ ∃ g : Unitization R C →ₗ[R] Unitization R C, toConv g * toConv LinearMap.id = 1 := by
  rintro ⟨g, hg⟩; obtain ⟨c, hc0⟩ := hc
  have hid := IsIdempotentElem.eq_one_of_left_inv
    (e := toConv (LinearMap.id : Unitization R C →ₗ[R] Unitization R C)) convMul_id_self hg
  have hval := congrArg snd (LinearMap.congr_fun (congrArg ofConv hid) (inr c))
  change c = ((algebraMap R (Unitization R C)) (Coalgebra.counit (inr c))).snd at hval
  rw [algebraMap_apply] at hval; exact hc0 hval

/-- Whenever `C` contains a nonzero element, the identity map of `Unitization R C` admits no right
convolution inverse. -/
theorem not_exists_right_conv_inv_id (hc : ∃ c : C, c ≠ 0) :
    ¬ ∃ g : Unitization R C →ₗ[R] Unitization R C, toConv LinearMap.id * toConv g = 1 := by
  rintro ⟨g, hg⟩; obtain ⟨c, hc0⟩ := hc
  have hid := IsIdempotentElem.eq_one_of_right_inv
    (e := toConv (LinearMap.id : Unitization R C →ₗ[R] Unitization R C)) convMul_id_self hg
  have hval := congrArg snd (LinearMap.congr_fun (congrArg ofConv hid) (inr c))
  change c = ((algebraMap R (Unitization R C)) (Coalgebra.counit (inr c))).snd at hval
  rw [algebraMap_apply] at hval; exact hc0 hval

/-- Whenever `C` is nontrivial, the identity map of `Unitization R C` admits no left convolution
inverse. -/
theorem not_exists_left_conv_inv_id_of_nontrivial [Nontrivial C] :
    ¬ ∃ g : Unitization R C →ₗ[R] Unitization R C, toConv g * toConv LinearMap.id = 1 :=
  not_exists_left_conv_inv_id (exists_ne 0)

/-- Whenever `C` is nontrivial, the identity map of `Unitization R C` admits no right convolution
inverse. -/
theorem not_exists_right_conv_inv_id_of_nontrivial [Nontrivial C] :
    ¬ ∃ g : Unitization R C →ₗ[R] Unitization R C, toConv LinearMap.id * toConv g = 1 :=
  not_exists_right_conv_inv_id (exists_ne 0)

end CommSemiring

section CommRing

variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C]

/-- Componentwise negation on `Coalgebra.Unitization R C`. -/
instance instNeg : Neg (Unitization R C) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Componentwise subtraction on `Coalgebra.Unitization R C`. -/
instance instSub : Sub (Unitization R C) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Componentwise `ℤ`-scalar multiplication on `Coalgebra.Unitization R C`. -/
instance instSMulInt : SMul ℤ (Unitization R C) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

/-- First component of `-x` in `Coalgebra.Unitization R C` is `-x.fst`. -/
@[simp] lemma fst_neg (x : Unitization R C) : (-x).fst = -x.fst := (rfl)

/-- Second component of `-x` in `Coalgebra.Unitization R C` is `-x.snd`. -/
@[simp] lemma snd_neg (x : Unitization R C) : (-x).snd = -x.snd := (rfl)

/-- First component of `x - y` in `Coalgebra.Unitization R C` is `x.fst - y.fst`. -/
@[simp] lemma fst_sub (x y : Unitization R C) : (x - y).fst = x.fst - y.fst := (rfl)

/-- Second component of `x - y` in `Coalgebra.Unitization R C` is `x.snd - y.snd`. -/
@[simp] lemma snd_sub (x y : Unitization R C) : (x - y).snd = x.snd - y.snd := (rfl)

/-- First component of `n • x` (`n : ℤ`) in `Coalgebra.Unitization R C` is `n • x.fst`. -/
@[simp] lemma fst_zsmul (n : ℤ) (x : Unitization R C) : (n • x).fst = n • x.fst := (rfl)

/-- Second component of `n • x` (`n : ℤ`) in `Coalgebra.Unitization R C` is `n • x.snd`. -/
@[simp] lemma snd_zsmul (n : ℤ) (x : Unitization R C) : (n • x).snd = n • x.snd := (rfl)

/-- Componentwise `AddCommGroup` structure on `Coalgebra.Unitization R C`. -/
instance instAddCommGroup : AddCommGroup (Unitization R C) where
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp [add_smul]
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> simp

/-- `Ring` structure on `Coalgebra.Unitization R C` over a commutative ring `R` and additive
group coalgebra `C`. -/
instance instRing [Module R C] [Coalgebra R C] : Ring (Unitization R C) :=
  { Unitization.instSemiring, Unitization.instAddCommGroup with }

end CommRing

end Coalgebra.Unitization

end Unitization

/-! ### Dual product-counit bialgebras -/

section ProdCounit

open WithConv
open scoped TensorProduct

universe u v

/-- Product-counit bialgebra carrier `A × R`, equipping the product algebra of an `R`-algebra `A`
and `R` with counit `ε(a, r) = r` and coproduct `Δ(a, r) = (1, 1) ⊗ₜ (a, 0) + (a, r) ⊗ₜ (0, 1)`. -/
@[ext]
structure Bialgebra.ProdCounit (R : Type u) (A : Type v) where
  /-- Algebra component in `A`. -/
  fst : A
  /-- Scalar component in `R`. -/
  snd : R

namespace Bialgebra.ProdCounit

section Semiring

variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A]

/-- Componentwise zero `(0, 0)` on `Bialgebra.ProdCounit R A`. -/
instance instZero : Zero (ProdCounit R A) := ⟨⟨0, 0⟩⟩

/-- Componentwise multiplicative identity `(1, 1)` on `Bialgebra.ProdCounit R A`. -/
instance instOne : One (ProdCounit R A) := ⟨⟨1, 1⟩⟩

/-- Componentwise addition on `Bialgebra.ProdCounit R A`. -/
instance instAdd : Add (ProdCounit R A) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Componentwise multiplication on `Bialgebra.ProdCounit R A`. -/
instance instMul : Mul (ProdCounit R A) := ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd * y.snd⟩⟩

/-- Componentwise `ℕ`-scalar multiplication on `Bialgebra.ProdCounit R A`. -/
instance instSMulNat : SMul ℕ (ProdCounit R A) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

/-- First component of `0 : ProdCounit R A` is `0`. -/
@[simp] lemma fst_zero : (0 : ProdCounit R A).fst = 0 := (rfl)

/-- Second component of `0 : ProdCounit R A` is `0`. -/
@[simp] lemma snd_zero : (0 : ProdCounit R A).snd = 0 := (rfl)

/-- First component of `1 : ProdCounit R A` is `1`. -/
@[simp] lemma fst_one : (1 : ProdCounit R A).fst = 1 := (rfl)

/-- Second component of `1 : ProdCounit R A` is `1`. -/
@[simp] lemma snd_one : (1 : ProdCounit R A).snd = 1 := (rfl)

/-- First component of `x + y` in `Bialgebra.ProdCounit R A` is `x.fst + y.fst`. -/
@[simp] lemma fst_add (x y : ProdCounit R A) : (x + y).fst = x.fst + y.fst := (rfl)

/-- Second component of `x + y` in `Bialgebra.ProdCounit R A` is `x.snd + y.snd`. -/
@[simp] lemma snd_add (x y : ProdCounit R A) : (x + y).snd = x.snd + y.snd := (rfl)

/-- First component of `x * y` in `Bialgebra.ProdCounit R A` is `x.fst * y.fst`. -/
@[simp] lemma fst_mul (x y : ProdCounit R A) : (x * y).fst = x.fst * y.fst := (rfl)

/-- Second component of `x * y` in `Bialgebra.ProdCounit R A` is `x.snd * y.snd`. -/
@[simp] lemma snd_mul (x y : ProdCounit R A) : (x * y).snd = x.snd * y.snd := (rfl)

/-- `⟨0, 0⟩` equals `0` in `Bialgebra.ProdCounit R A`. -/
@[simp] lemma mk_zero_zero : (⟨0, 0⟩ : ProdCounit R A) = 0 := (rfl)

/-- `⟨1, 1⟩` equals `1` in `Bialgebra.ProdCounit R A`. -/
@[simp] lemma mk_one_one : (⟨1, 1⟩ : ProdCounit R A) = 1 := (rfl)

/-- Product `Semiring` structure on `Bialgebra.ProdCounit R A`. -/
instance instSemiring : Semiring (ProdCounit R A) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ n
  add_comm a b := by ext <;> exact add_comm _ _
  left_distrib a b c := by ext <;> exact mul_add _ _ _
  right_distrib a b c := by ext <;> exact add_mul _ _ _
  zero_mul a := by ext <;> exact zero_mul _
  mul_zero a := by ext <;> exact mul_zero _
  mul_assoc a b c := by ext <;> exact mul_assoc _ _ _
  one_mul a := by ext <;> exact one_mul _
  mul_one a := by ext <;> exact mul_one _

variable [Algebra R A]

/-- Componentwise `R`-scalar multiplication on `Bialgebra.ProdCounit R A`. -/
instance instSMul : SMul R (ProdCounit R A) := ⟨fun r x ↦ ⟨r • x.fst, r * x.snd⟩⟩

/-- First component of `r • x` in `Bialgebra.ProdCounit R A` is `r • x.fst`. -/
@[simp] lemma fst_smul (r : R) (x : ProdCounit R A) : (r • x).fst = r • x.fst := (rfl)

/-- Second component of `r • x` in `Bialgebra.ProdCounit R A` is `r * x.snd`. -/
@[simp] lemma snd_smul (r : R) (x : ProdCounit R A) : (r • x).snd = r * x.snd := (rfl)

/-- Product `Algebra R` structure on `Bialgebra.ProdCounit R A`. -/
instance instAlgebra : Algebra R (ProdCounit R A) where
  algebraMap := { toFun := fun r ↦ ⟨algebraMap R A r, r⟩, map_one' := by ext <;> simp,
                  map_mul' := fun _ _ ↦ by ext <;> simp, map_zero' := by ext <;> simp,
                  map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' r x := by
    ext
    · exact Algebra.commutes r x.fst
    · exact mul_comm r x.snd
  smul_def' r x := by
    ext
    · exact Algebra.smul_def r x.fst
    · rfl

/-- Evaluation of `algebraMap R (ProdCounit R A) r` is `⟨algebraMap R A r, r⟩`. -/
@[simp]
lemma algebraMap_apply (r : R) : algebraMap R (ProdCounit R A) r = ⟨algebraMap R A r, r⟩ := (rfl)

/-- Canonical `R`-algebra equivalence `ProdCounit R A ≃ₐ[R] A × R`. -/
def toProdAlgEquiv : ProdCounit R A ≃ₐ[R] A × R where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation of `Bialgebra.ProdCounit.toProdAlgEquiv` at `x`. -/
@[simp, grind =]
theorem toProdAlgEquiv_apply (x : ProdCounit R A) : toProdAlgEquiv x = (x.fst, x.snd) := (rfl)

/-- Evaluation of `Bialgebra.ProdCounit.toProdAlgEquiv.symm` at `p : A × R`. -/
@[simp, grind =]
theorem toProdAlgEquiv_symm_apply (p : A × R) : toProdAlgEquiv.symm p = ⟨p.1, p.2⟩ := (rfl)

private def fstLM : ProdCounit R A →ₗ[R] A := ⟨⟨fun x ↦ x.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def counitAlgHom' : ProdCounit R A →ₐ[R] R where
  toFun x := x.snd; map_one' := rfl; map_mul' _ _ := rfl
  map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

private def comulLM : ProdCounit R A →ₗ[R] ProdCounit R A ⊗[R] ProdCounit R A :=
  ((_root_.TensorProduct.mk R (ProdCounit R A) (ProdCounit R A) 1) ∘ₗ
      ⟨⟨fun a ↦ ⟨a, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩ ∘ₗ fstLM) +
    ((_root_.TensorProduct.mk R (ProdCounit R A) (ProdCounit R A)).flip (⟨0, 1⟩ : ProdCounit R A))

private lemma comulLM_apply (x : ProdCounit R A) :
    comulLM x = (1 : ProdCounit R A) ⊗ₜ[R] ⟨x.fst, 0⟩ + x ⊗ₜ[R] ⟨0, 1⟩ := rfl

private lemma comulLM_zero_one :
    comulLM (⟨0, 1⟩ : ProdCounit R A) =
      (⟨0, 1⟩ : ProdCounit R A) ⊗ₜ[R] (⟨0, 1⟩ : ProdCounit R A) := by simp [comulLM_apply]

/-- `Coalgebra R` structure on `Bialgebra.ProdCounit R A` with `ε(a, r) = r` and
`Δ(a, r) = (1, 1) ⊗ₜ (a, 0) + (a, r) ⊗ₜ (0, 1)`. -/
instance instCoalgebra : Coalgebra R (ProdCounit R A) where
  comul :=
    ((_root_.TensorProduct.mk R (ProdCounit R A) (ProdCounit R A) 1) ∘ₗ
      ⟨⟨fun a ↦ ⟨a, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩ ∘ₗ
      ⟨⟨fun x ↦ x.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩) +
    ((_root_.TensorProduct.mk R (ProdCounit R A) (ProdCounit R A)).flip (⟨0, 1⟩ : ProdCounit R A))
  counit := ⟨⟨fun x ↦ x.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  coassoc := by
    refine LinearMap.ext fun x ↦ ?_
    let u : ProdCounit R A := 1; let e : ProdCounit R A := ⟨0, 1⟩
    let a0 : ProdCounit R A := ⟨x.fst, 0⟩
    have hlhs : (_root_.TensorProduct.assoc R (ProdCounit R A) (ProdCounit R A)
          (ProdCounit R A)) (comulLM.rTensor (ProdCounit R A) (comulLM x)) =
        u ⊗ₜ[R] (u ⊗ₜ[R] a0) + u ⊗ₜ[R] (a0 ⊗ₜ[R] e) + x ⊗ₜ[R] (e ⊗ₜ[R] e) := by
      change (_root_.TensorProduct.assoc R _ _ _) (comulLM.rTensor _ (u ⊗ₜ[R] a0 + x ⊗ₜ[R] e)) = _
      rw [map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add]
      have hcu : comulLM u = u ⊗ₜ[R] ⟨1, 0⟩ + u ⊗ₜ[R] e := rfl
      have h1 : (⟨1, 0⟩ : ProdCounit R A) + e = u := by ext <;> simp [e, u]
      have hcu' : comulLM u = u ⊗ₜ[R] u := by rw [hcu, ← _root_.TensorProduct.tmul_add, h1]
      have hcx : comulLM x = u ⊗ₜ[R] a0 + x ⊗ₜ[R] e := rfl
      rw [hcu', hcx, _root_.TensorProduct.add_tmul, map_add]; rfl
    have hrhs : comulLM.lTensor (ProdCounit R A) (comulLM x) =
        u ⊗ₜ[R] (u ⊗ₜ[R] a0) + u ⊗ₜ[R] (a0 ⊗ₜ[R] e) + x ⊗ₜ[R] (e ⊗ₜ[R] e) := by
      change comulLM.lTensor _ (u ⊗ₜ[R] a0 + x ⊗ₜ[R] e) = _
      rw [map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      have hca0 : comulLM a0 = u ⊗ₜ[R] a0 + a0 ⊗ₜ[R] e := rfl
      rw [hca0, comulLM_zero_one, _root_.TensorProduct.tmul_add, add_assoc]
    exact hlhs.trans hrhs.symm
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun x ↦ ?_
    change counitAlgHom'.toLinearMap.rTensor (ProdCounit R A)
      ((1 : ProdCounit R A) ⊗ₜ[R] ⟨x.fst, 0⟩ + x ⊗ₜ[R] ⟨0, 1⟩) = (1 : R) ⊗ₜ[R] x
    rw [map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    have hc1 : counitAlgHom'.toLinearMap (1 : ProdCounit R A) = 1 := rfl
    have hcx : counitAlgHom'.toLinearMap x = x.snd := rfl
    have hsmul : x.snd ⊗ₜ[R] (⟨0, 1⟩ : ProdCounit R A) =
        (1 : R) ⊗ₜ[R] (x.snd • (⟨0, 1⟩ : ProdCounit R A)) := by
      rw [_root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc1, hcx, hsmul, ← _root_.TensorProduct.tmul_add]; congr 1; ext <;> simp
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun x ↦ ?_
    change counitAlgHom'.toLinearMap.lTensor (ProdCounit R A)
      ((1 : ProdCounit R A) ⊗ₜ[R] ⟨x.fst, 0⟩ + x ⊗ₜ[R] ⟨0, 1⟩) = x ⊗ₜ[R] (1 : R)
    rw [map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    have hc0 : counitAlgHom'.toLinearMap (⟨x.fst, 0⟩ : ProdCounit R A) = 0 := rfl
    have hc1 : counitAlgHom'.toLinearMap (⟨0, 1⟩ : ProdCounit R A) = 1 := rfl
    rw [hc0, hc1, _root_.TensorProduct.tmul_zero, zero_add]

/-- Evaluation of `Coalgebra.comul` on `Bialgebra.ProdCounit R A`. -/
@[simp, grind =]
theorem comul_apply (x : ProdCounit R A) :
    Coalgebra.comul (R := R) x = (1 : ProdCounit R A) ⊗ₜ[R] ⟨x.fst, 0⟩ + x ⊗ₜ[R] ⟨0, 1⟩ := (rfl)

/-- Evaluation of `Coalgebra.counit` on `Bialgebra.ProdCounit R A`. -/
@[simp, grind =]
theorem counit_apply (x : ProdCounit R A) : Coalgebra.counit (R := R) x = x.snd := (rfl)

/-- `Bialgebra R (ProdCounit R A)` structure on the product algebra `A × R`. -/
instance instBialgebra : Bialgebra R (ProdCounit R A) :=
  Bialgebra.mk' R (ProdCounit R A) rfl (fun {a b} ↦ rfl)
    (by
      change (1 : ProdCounit R A) ⊗ₜ[R] ⟨1, 0⟩ + (1 : ProdCounit R A) ⊗ₜ[R] ⟨0, 1⟩ =
        (1 : ProdCounit R A) ⊗ₜ[R] (1 : ProdCounit R A)
      have h1 : (⟨1, 0⟩ : ProdCounit R A) + ⟨0, 1⟩ = 1 := by ext <;> simp
      rw [← _root_.TensorProduct.tmul_add, h1])
    (fun {x y} ↦ by
      change (1 : ProdCounit R A) ⊗ₜ[R] (⟨x.fst * y.fst, 0⟩ : ProdCounit R A) +
          (x * y) ⊗ₜ[R] (⟨0, 1⟩ : ProdCounit R A) =
        ((1 : ProdCounit R A) ⊗ₜ[R] (⟨x.fst, 0⟩ : ProdCounit R A) +
            x ⊗ₜ[R] (⟨0, 1⟩ : ProdCounit R A)) *
          ((1 : ProdCounit R A) ⊗ₜ[R] (⟨y.fst, 0⟩ : ProdCounit R A) +
            y ⊗ₜ[R] (⟨0, 1⟩ : ProdCounit R A))
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      have hkill1 : (⟨x.fst, 0⟩ : ProdCounit R A) * ⟨0, 1⟩ = 0 := by ext <;> simp
      have hkill2 : (⟨0, 1⟩ : ProdCounit R A) * ⟨y.fst, 0⟩ = 0 := by ext <;> simp
      have hidem : (⟨0, 1⟩ : ProdCounit R A) * ⟨0, 1⟩ = ⟨0, 1⟩ := by ext <;> simp
      have hmul_inl : (⟨x.fst, 0⟩ : ProdCounit R A) * ⟨y.fst, 0⟩ = ⟨x.fst * y.fst, 0⟩ := by
        ext <;> simp
      rw [hmul_inl, hkill1, hkill2, hidem, _root_.TensorProduct.tmul_zero,
        _root_.TensorProduct.tmul_zero, add_zero, zero_add])

/-- The idempotent `(0, 1) : ProdCounit R A` is a group-like element of `ProdCounit R A`. -/
theorem isGroupLikeElem_zero_one : IsGroupLikeElem R (⟨0, 1⟩ : ProdCounit R A) where
  counit_eq_one := rfl
  comul_eq_tmul_self := by simp

/-- In `ProdCounit R A`, the identity linear map is convolution-idempotent:
`toConv LinearMap.id * toConv LinearMap.id = toConv LinearMap.id`. -/
theorem convMul_id_self :
    (toConv (LinearMap.id : ProdCounit R A →ₗ[R] ProdCounit R A)) *
      toConv LinearMap.id = toConv LinearMap.id := by
  apply WithConv.ext; refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.convMul_apply, comul_apply, map_add, _root_.TensorProduct.map_tmul,
    _root_.TensorProduct.map_tmul, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply]
  ext <;> simp

/-- Whenever `A` is nontrivial, the identity map of `ProdCounit R A` admits no left convolution
inverse. -/
theorem not_exists_left_conv_inv_id [Nontrivial A] :
    ¬ ∃ g : ProdCounit R A →ₗ[R] ProdCounit R A, toConv g * toConv LinearMap.id = 1 := by
  rintro ⟨g, hg⟩
  have hid := IsIdempotentElem.eq_one_of_left_inv (e := toConv LinearMap.id) convMul_id_self hg
  have hval := congrArg fst
    (LinearMap.congr_fun (congrArg ofConv hid) (⟨0, 1⟩ : ProdCounit R A))
  simp [LinearMap.convOne_apply] at hval

/-- Whenever `A` is nontrivial, the identity map of `ProdCounit R A` admits no right convolution
inverse. -/
theorem not_exists_right_conv_inv_id [Nontrivial A] :
    ¬ ∃ g : ProdCounit R A →ₗ[R] ProdCounit R A, toConv LinearMap.id * toConv g = 1 := by
  rintro ⟨g, hg⟩
  have hid := IsIdempotentElem.eq_one_of_right_inv (e := toConv LinearMap.id) convMul_id_self hg
  have hval := congrArg fst
    (LinearMap.congr_fun (congrArg ofConv hid) (⟨0, 1⟩ : ProdCounit R A))
  simp [LinearMap.convOne_apply] at hval

/-- Whenever `R` and `A` are left Artinian semirings, `ProdCounit R A` is a left Artinian ring. -/
instance instIsArtinianRing [IsArtinianRing R] [IsArtinianRing A] :
    IsArtinianRing (ProdCounit R A) :=
  RingEquiv.isArtinianRing toProdAlgEquiv.symm.toRingEquiv

end Semiring

section CommRing

variable {R : Type u} [CommRing R] {A : Type v} [Ring A]

/-- Componentwise negation on `Bialgebra.ProdCounit R A`. -/
instance instNeg : Neg (ProdCounit R A) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Componentwise subtraction on `Bialgebra.ProdCounit R A`. -/
instance instSub : Sub (ProdCounit R A) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Componentwise `ℤ`-scalar multiplication on `Bialgebra.ProdCounit R A`. -/
instance instSMulInt : SMul ℤ (ProdCounit R A) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

/-- First component of `-x` in `Bialgebra.ProdCounit R A` is `-x.fst`. -/
@[simp] lemma fst_neg (x : ProdCounit R A) : (-x).fst = -x.fst := (rfl)

/-- Second component of `-x` in `Bialgebra.ProdCounit R A` is `-x.snd`. -/
@[simp] lemma snd_neg (x : ProdCounit R A) : (-x).snd = -x.snd := (rfl)

/-- First component of `x - y` in `Bialgebra.ProdCounit R A` is `x.fst - y.fst`. -/
@[simp] lemma fst_sub (x y : ProdCounit R A) : (x - y).fst = x.fst - y.fst := (rfl)

/-- Second component of `x - y` in `Bialgebra.ProdCounit R A` is `x.snd - y.snd`. -/
@[simp] lemma snd_sub (x y : ProdCounit R A) : (x - y).snd = x.snd - y.snd := (rfl)

/-- Componentwise `AddCommGroup` structure on `Bialgebra.ProdCounit R A`. -/
instance instAddCommGroup : AddCommGroup (ProdCounit R A) where
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> simp

/-- Product `Ring` structure on `Bialgebra.ProdCounit R A` over a commutative ring `R` and ring
`A`. -/
instance instRing : Ring (ProdCounit R A) :=
  { ProdCounit.instSemiring, ProdCounit.instAddCommGroup with }

end CommRing

end Bialgebra.ProdCounit

end ProdCounit

/-! ### Band monoid bialgebras and the two-element band witness -/

section BandMonoidBialgebra

open WithConv

universe u v

/-- For any band (`∀ m : M, m * m = m`), the identity linear map of `MonoidAlgebra R M` is
convolution-idempotent: `toConv LinearMap.id * toConv LinearMap.id = toConv LinearMap.id`. -/
theorem MonoidAlgebra.convMul_id_self_of_mul_self {R : Type u} [CommSemiring R]
    {M : Type v} [Monoid M] (hband : ∀ m : M, m * m = m) :
    (toConv (LinearMap.id : MonoidAlgebra R M →ₗ[R] MonoidAlgebra R M)) *
      toConv LinearMap.id = toConv LinearMap.id := by
  apply WithConv.ext; refine MonoidAlgebra.lhom_ext' fun m ↦ LinearMap.ext fun r ↦ ?_
  change (toConv (LinearMap.id : MonoidAlgebra R M →ₗ[R] MonoidAlgebra R M) *
    toConv LinearMap.id).ofConv (MonoidAlgebra.single m r) = MonoidAlgebra.single m r
  simp [LinearMap.convMul_apply, MonoidAlgebra.comul_single, hband m]

/-- For any nontrivial commutative semiring `R` and nontrivial band `M`, the identity linear map of
`MonoidAlgebra R M` admits no left convolution inverse. -/
theorem MonoidAlgebra.not_exists_left_conv_inv_id_of_mul_self {R : Type u}
    [CommSemiring R] [Nontrivial R] {M : Type v} [Monoid M] [Nontrivial M]
    (hband : ∀ m : M, m * m = m) :
    ¬ ∃ g : MonoidAlgebra R M →ₗ[R] MonoidAlgebra R M, toConv g * toConv LinearMap.id = 1 := by
  rintro ⟨g, hg⟩; obtain ⟨m, hm1⟩ := exists_ne (1 : M)
  have hid := IsIdempotentElem.eq_one_of_left_inv
    (e := toConv (LinearMap.id : MonoidAlgebra R M →ₗ[R] MonoidAlgebra R M))
    (MonoidAlgebra.convMul_id_self_of_mul_self hband) hg
  have hval := congrArg (fun p ↦ p.coeff m)
    (LinearMap.congr_fun (congrArg ofConv hid) (MonoidAlgebra.single m (1 : R)))
  simp [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, hm1] at hval

/-- For any nontrivial commutative semiring `R` and nontrivial band `M`, the identity linear map of
`MonoidAlgebra R M` admits no right convolution inverse. -/
theorem MonoidAlgebra.not_exists_right_conv_inv_id_of_mul_self {R : Type u}
    [CommSemiring R] [Nontrivial R] {M : Type v} [Monoid M] [Nontrivial M]
    (hband : ∀ m : M, m * m = m) :
    ¬ ∃ g : MonoidAlgebra R M →ₗ[R] MonoidAlgebra R M, toConv LinearMap.id * toConv g = 1 := by
  rintro ⟨g, hg⟩; obtain ⟨m, hm1⟩ := exists_ne (1 : M)
  have hid := IsIdempotentElem.eq_one_of_right_inv
    (e := toConv (LinearMap.id : MonoidAlgebra R M →ₗ[R] MonoidAlgebra R M))
    (MonoidAlgebra.convMul_id_self_of_mul_self hband) hg
  have hval := congrArg (fun p ↦ p.coeff m)
    (LinearMap.congr_fun (congrArg ofConv hid) (MonoidAlgebra.single m (1 : R)))
  simp [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, hm1] at hval

private lemma zmod2_decomp {R : Type u} [CommRing R] (p : MonoidAlgebra R (ZMod 2)) :
    p = MonoidAlgebra.single 0 (p.coeff 0) + MonoidAlgebra.single 1 (p.coeff 1) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  ext x; rcases hcases x with rfl | rfl <;> simp [h01, h01.symm]

/-- Explicit `R`-algebra equivalence `MonoidAlgebra R (ZMod 2) ≃ₐ[R] R × R` sending
`p ↦ (p.coeff 0 + p.coeff 1, p.coeff 1)` with inverse
`(a, b) ↦ single 0 (a - b) + single 1 b`, realizing the multiplicative two-element band algebra
over any commutative ring `R` as the product algebra `R × R`. -/
noncomputable def MonoidAlgebra.zmod2AlgEquivProd (R : Type u) [CommRing R] :
    MonoidAlgebra R (ZMod 2) ≃ₐ[R] R × R :=
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  AlgEquiv.ofAlgHom
    { toFun := fun p ↦ (p.coeff 0 + p.coeff 1, p.coeff 1)
      map_one' := by ext <;> simp [MonoidAlgebra.one_def, h01]
      map_mul' := fun p q ↦ by
        conv_lhs => rw [zmod2_decomp p, zmod2_decomp q]
        simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, zero_mul, mul_zero, one_mul,
          MonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_apply, h01, h01.symm, ↓reduceIte, Prod.mk_mul_mk]
        ext <;> ring
      map_zero' := by simp
      map_add' := fun p q ↦ by ext <;> simp; ring
      commutes' := fun r ↦ by
        ext <;> simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, h01] }
    { toFun := fun x ↦ MonoidAlgebra.single 0 (x.1 - x.2) + MonoidAlgebra.single 1 x.2
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add,
          MonoidAlgebra.single_mul_single, zero_mul, mul_zero, one_mul]
        ext k; rcases hcases k with rfl | rfl
        · simp [h01]; ring
        · simp [h01.symm]
      map_zero' := by simp
      map_add' := fun x y ↦ by
        ext k; rcases hcases k with rfl | rfl
        · simp [h01]; ring
        · simp [h01.symm]
      commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def] }
    (AlgHom.ext fun x ↦ by ext <;> simp [h01, h01.symm])
    (AlgHom.ext fun p ↦ by
      change MonoidAlgebra.single 0 (p.coeff 0 + p.coeff 1 - p.coeff 1) +
        MonoidAlgebra.single 1 (p.coeff 1) = p
      rw [add_sub_cancel_right]; exact (zmod2_decomp p).symm)

/-- Evaluation of `MonoidAlgebra.zmod2AlgEquivProd` at `p`. -/
@[simp, grind =]
theorem MonoidAlgebra.zmod2AlgEquivProd_apply (R : Type u) [CommRing R]
    (p : MonoidAlgebra R (ZMod 2)) :
    MonoidAlgebra.zmod2AlgEquivProd R p = (p.coeff 0 + p.coeff 1, p.coeff 1) := (rfl)

/-- Evaluation of `(MonoidAlgebra.zmod2AlgEquivProd R).symm` at `x : R × R`. -/
@[simp, grind =]
theorem MonoidAlgebra.zmod2AlgEquivProd_symm_apply (R : Type u) [CommRing R] (x : R × R) :
    (MonoidAlgebra.zmod2AlgEquivProd R).symm x =
      MonoidAlgebra.single 0 (x.1 - x.2) + MonoidAlgebra.single 1 x.2 := (rfl)

/-- Non-Hopf witness: the two-dimensional commutative, cocommutative, semisimple monoid bialgebra
`MonoidAlgebra ℚ (ZMod 2)` admits no left convolution inverse of `LinearMap.id`. -/
theorem MonoidAlgebra.not_exists_left_conv_inv_id_zmod2 :
    ¬ ∃ g : MonoidAlgebra ℚ (ZMod 2) →ₗ[ℚ] MonoidAlgebra ℚ (ZMod 2),
      toConv g * toConv LinearMap.id = 1 := by
  have : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  have hband : ∀ m : ZMod 2, m * m = m := by decide
  exact MonoidAlgebra.not_exists_left_conv_inv_id_of_mul_self hband

/-- Non-Hopf witness: the two-dimensional commutative, cocommutative, semisimple monoid bialgebra
`MonoidAlgebra ℚ (ZMod 2)` admits no right convolution inverse of `LinearMap.id`. -/
theorem MonoidAlgebra.not_exists_right_conv_inv_id_zmod2 :
    ¬ ∃ g : MonoidAlgebra ℚ (ZMod 2) →ₗ[ℚ] MonoidAlgebra ℚ (ZMod 2),
      toConv LinearMap.id * toConv g = 1 := by
  have : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  have hband : ∀ m : ZMod 2, m * m = m := by decide
  exact MonoidAlgebra.not_exists_right_conv_inv_id_of_mul_self hband

end BandMonoidBialgebra
