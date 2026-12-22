/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.QuadraticForm.DividedSquare
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Whitehead–Simson–Tyc Characterization, Exact Sequence, and Free Splitting of Divided Squares

This module extends `PaperLib.LinearAlgebra.QuadraticForm.DividedSquare` with the
Whitehead–Simson–Tyc presentation of quadratic maps, scalar restriction of degree-`2` divided
powers, the characteristic-free right exact sequence
`Γ^2_R(M) → M ⊗[R] M → ⋀[R]^2 M → 0`, its splitting for free modules, and non-vacuity and
sharpness witnesses over `ℤ` and `ZMod 2`. All definitions and results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `QuadraticMap.diagTensorSquare`: the canonical diagonal quadratic map `x ↦ x ⊗ₜ[R] x` into
  `M ⊗[R] M`.
* `QuadraticMap.ofSimsonTyc`: constructor for `R`-quadratic maps from the three
  Whitehead–Simson–Tyc identities.
* `DividedPowerAlgebra.restrictHomogeneousTwo`: canonical scalar-restriction linear map
  `Γ^2_R(M) →ₗ[R] Γ^2_S(M)` along a commutative `R`-algebra `S` acting compatibly on `M`.
* `DividedPowerAlgebra.toTensorSquare`: universal linear lift `Γ^2_R(M) →ₗ[R] (M ⊗[R] M)` of
  `QuadraticMap.diagTensorSquare`.
* `DividedPowerAlgebra.tensorSquareToExteriorPower`: canonical quotient map
  `(M ⊗[R] M) →ₗ[R] ⋀[R]^2 M` sending `x ⊗ₜ[R] y ↦ x ∧ y`.
* `DividedPowerAlgebra.restrictTensorSquare`: canonical `R`-linear scalar-restriction map
  `(M ⊗[R] M) →ₗ[R] (M ⊗[S] M)`.
* `DividedPowerAlgebra.toTensorSquareRetract`,
  `DividedPowerAlgebra.tensorSquareEquivProdOfFree`: ordered-basis retraction and splitting
  `(M ⊗[R] M) ≃ₗ[R] (⋀[R]^2 M) × Γ^2_R(M)` when `[Module.Free R M]`.
* `DividedPowerAlgebra.homogeneousSubmoduleTwoIntZModTwoEquiv`,
  `DividedPowerAlgebra.homogeneousSubmoduleTwoZModTwoEquiv`: explicit computations
  `Γ^2_ℤ(ZMod 2) ≃ₗ[ℤ] ZMod 4` and `Γ^2_{ZMod 2}(ZMod 2) ≃ₗ[ZMod 2] ZMod 2`.

## Main results

* `QuadraticMap.simsonTyc_add`, `QuadraticMap.simsonTyc_smul_add`, `QuadraticMap.ext_on_span`:
  Whitehead–Simson–Tyc addition and scalar-addition identities and span extensionality.
* `DividedPowerAlgebra.restrictHomogeneousTwo_surjective`: surjectivity of scalar restriction
  when `algebraMap R S` is surjective.
* `DividedPowerAlgebra.tensorSquareToExteriorPower_surjective`,
  `DividedPowerAlgebra.range_toTensorSquare_eq_ker_tensorSquareToExteriorPower`,
  `DividedPowerAlgebra.exact_toTensorSquare_tensorSquareToExteriorPower`: exactness of
  `Γ^2_R(M) → M ⊗[R] M → ⋀[R]^2 M → 0` over any commutative ring `R` and `R`-module `M`,
  together with naturality and compatibility with scalar restriction.
* `DividedPowerAlgebra.toTensorSquareRetract_comp_toTensorSquare`,
  `DividedPowerAlgebra.exists_retract_toTensorSquare_of_free`,
  `DividedPowerAlgebra.toTensorSquare_injective_of_free`: split injectivity of
  `toTensorSquare R M` when `M` is a free `R`-module.
* `DividedPowerAlgebra.not_injective_toTensorSquare_int_zmod_two`,
  `DividedPowerAlgebra.not_injective_restrictHomogeneousTwo_int_zmod_two`,
  `DividedPowerAlgebra.surjective_restrictHomogeneousTwo_int_zmod_two`: torsion sharpness
  witnesses showing non-injectivity of `toTensorSquare ℤ (ZMod 2)` and
  `restrictHomogeneousTwo ℤ (ZMod 2) (ZMod 2)`.

## References

* J. H. C. Whitehead, *A Certain Exact Sequence*, Ann. of Math. (2) **52** (1950), 51–110,
  `doi:10.2307/1969511`.
* D. Simson and A. Tyc, *Connected sequences of stable derived functors and their applications*,
  Dissertationes Math. **111** (1974), 1–71.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Grad. Texts in
  Math. **150**, Springer, New York, 1995, `doi:10.1007/978-1-4612-5350-1`.
* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer, Berlin, 1998, `ISBN 3540642439`.
* Emzar Khmaladze, Manuel Ladra, *$q$-crossed modules and $q$-capability of Lie algebras*,
  arXiv:2306.01380 (2023) (source licensed under CC BY 4.0).

## Tags

divided power algebra, quadratic map, exterior power, Whitehead-Simson-Tyc, exact sequence,
free splitting
-/

public section

noncomputable section

open scoped TensorProduct
open TensorProduct

namespace QuadraticMap

section SimsonTycSemiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The Whitehead–Simson–Tyc three-term addition identity for any quadratic map over a
commutative semiring: `Q(a + b + c) + Q a + Q b + Q c = Q(a + b) + Q(a + c) + Q(b + c)`. -/
theorem simsonTyc_add (Q : QuadraticMap R M N) (a b c : M) :
    Q (a + b + c) + Q a + Q b + Q c = Q (a + b) + Q (a + c) + Q (b + c) := by
  have h := Q.map_add_add_add_map a b c
  rw [add_comm c a] at h
  exact (by ac_rfl : Q (a + b + c) + Q a + Q b + Q c =
    Q (a + b + c) + (Q a + Q b + Q c)).trans (h.trans (by ac_rfl))

/-- The Whitehead–Simson–Tyc scalar-addition identity for any quadratic map over a commutative
semiring: `Q(r • a + b) + r • Q a + r • Q b = r • Q(a + b) + Q(r • a) + Q b`. -/
theorem simsonTyc_smul_add (Q : QuadraticMap R M N) (r : R) (a b : M) :
    Q (r • a + b) + r • Q a + r • Q b = r • Q (a + b) + Q (r • a) + Q b := by
  obtain ⟨B, hB⟩ := Q.exists_companion
  simp only [hB, LinearMap.map_smul₂, smul_add]
  ac_rfl

variable (R M) in
/-- The diagonal quadratic map `M → M ⊗[R] M` sending `x` to `x ⊗ₜ[R] x`. -/
def diagTensorSquare : QuadraticMap R M (M ⊗[R] M) where
  toFun x := x ⊗ₜ[R] x
  toFun_smul a x := by simp [TensorProduct.smul_tmul', smul_smul]
  exists_companion' :=
    ⟨TensorProduct.mk R M M + (TensorProduct.mk R M M).flip, fun x y ↦ by
      simp only [add_tmul, tmul_add, LinearMap.add_apply, TensorProduct.mk_apply,
        LinearMap.flip_apply]
      abel⟩

/-- Evaluating `diagTensorSquare R M` on `x` yields `x ⊗ₜ[R] x`. -/
@[simp, grind =] theorem diagTensorSquare_apply (x : M) :
    diagTensorSquare R M x = x ⊗ₜ[R] x := (rfl)

end SimsonTycSemiring

section SimsonTycRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Construct an `R`-quadratic map from any map `q : M → N` satisfying the three
Whitehead–Simson–Tyc identities. -/
def ofSimsonTyc (q : M → N)
    (hq_smul : ∀ (r : R) (a : M), q (r • a) = (r * r) • q a)
    (hq_add : ∀ a b c : M,
      q (a + b + c) + q a + q b + q c = q (a + b) + q (a + c) + q (b + c))
    (hq_smul_add : ∀ (r : R) (a b : M),
      q (r • a + b) + r • q a + r • q b = r • q (a + b) + q (r • a) + q b) :
    QuadraticMap R M N :=
  ofPolar q hq_smul
    (fun a b c ↦ polar_add_left_iff.mpr <| by
      have h := hq_add a b c
      rw [add_comm c a]
      exact (by ac_rfl : q (a + b + c) + (q a + q b + q c) =
        q (a + b + c) + q a + q b + q c).trans (h.trans (by ac_rfl)))
    (fun r a b ↦ by
      simp only [polar, smul_sub, sub_sub, sub_eq_sub_iff_add_eq_add]
      simpa only [add_assoc, smul_add] using hq_smul_add r a b)

/-- Evaluating `ofSimsonTyc q hq_smul hq_add hq_smul_add` on `x` yields `q x`. -/
@[simp, grind =] theorem ofSimsonTyc_apply (q : M → N)
    (hq_smul : ∀ (r : R) (a : M), q (r • a) = (r * r) • q a)
    (hq_add : ∀ a b c : M,
      q (a + b + c) + q a + q b + q c = q (a + b) + q (a + c) + q (b + c))
    (hq_smul_add : ∀ (r : R) (a b : M),
      q (r • a + b) + r • q a + r • q b = r • q (a + b) + q (r • a) + q b)
    (x : M) :
    ofSimsonTyc q hq_smul hq_add hq_smul_add x = q x := (rfl)

/-- Polarization of `ofSimsonTyc q ...` equals `polar q`. -/
@[simp, grind =] theorem polar_ofSimsonTyc (q : M → N)
    (hq_smul : ∀ (r : R) (a : M), q (r • a) = (r * r) • q a)
    (hq_add : ∀ a b c : M,
      q (a + b + c) + q a + q b + q c = q (a + b) + q (a + c) + q (b + c))
    (hq_smul_add : ∀ (r : R) (a b : M),
      q (r • a + b) + r • q a + r • q b = r • q (a + b) + q (r • a) + q b)
    (x y : M) :
    polar (ofSimsonTyc q hq_smul hq_add hq_smul_add) x y = polar q x y := (rfl)

/-- Two quadratic maps with equal polar bilinear forms that agree on a spanning set `s` are
equal. -/
theorem ext_on_span {Q₁ Q₂ : QuadraticMap R M N} (s : Set M) (hs : Submodule.span R s = ⊤)
    (hpol : polarBilin Q₁ = polarBilin Q₂) (hval : ∀ x ∈ s, Q₁ x = Q₂ x) : Q₁ = Q₂ := by
  ext x
  have hx : x ∈ Submodule.span R s := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact hval y hy
  | zero => simp
  | add u v _ _ hu hv =>
      have hp : polar Q₁ u v = polar Q₂ u v := DFunLike.congr_fun (DFunLike.congr_fun hpol u) v
      rw [QuadraticMap.map_add Q₁, QuadraticMap.map_add Q₂, hu, hv, hp]
  | smul r u _ hu => rw [Q₁.map_smul, Q₂.map_smul, hu]

/-- Over a commutative ring, the polar form of `diagTensorSquare R M` on `(x, y)` is
`x ⊗ₜ[R] y + y ⊗ₜ[R] x`. -/
@[simp, grind =] theorem polar_diagTensorSquare (x y : M) :
    polar (diagTensorSquare R M) x y = x ⊗ₜ[R] y + y ⊗ₜ[R] x := by
  simp only [polar, diagTensorSquare_apply, add_tmul, tmul_add]
  abel

end SimsonTycRing

end QuadraticMap

namespace DividedPowerAlgebra

section ScalarRestriction

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

variable (R S M) in
/-- Scalar restriction on degree-`2` divided powers along an `R`-algebra `S` acting compatibly
on `M`: `Γ^2_R(M) →ₗ[R] Γ^2_S(M)` sending `dp R 2 m ↦ dp S 2 m`. -/
def restrictHomogeneousTwo :
    homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R]
      homogeneousSubmodule (R := S) (M := M) 2 where
  toFun z :=
    ⟨map S (LinearMap.id : M →ₗ[R] M) z.val,
      map_mem_homogeneousSubmodule (LinearMap.id : M →ₗ[R] M) z.property⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' r x := Subtype.ext <| by
    change map S (LinearMap.id : M →ₗ[R] M) (r • x.val) =
      r • (map S (LinearMap.id : M →ₗ[R] M) x.val)
    rw [map_smul]

/-- Coercing `restrictHomogeneousTwo R S M z` to `DividedPowerAlgebra S M` yields
`DividedPowerAlgebra.map S LinearMap.id z`. -/
theorem coe_restrictHomogeneousTwo_apply (z : homogeneousSubmodule (R := R) (M := M) 2) :
    (restrictHomogeneousTwo R S M z : DividedPowerAlgebra S M) =
      map S (LinearMap.id : M →ₗ[R] M) z := (rfl)

/-- Evaluating `restrictHomogeneousTwo R S M` on `⟨dp R 2 m, _⟩` yields `⟨dp S 2 m, _⟩`. -/
@[simp, grind =] theorem restrictHomogeneousTwo_dp (m : M) :
    restrictHomogeneousTwo R S M ⟨dp R 2 m, dp_mem_homogeneousSubmodule 2 m⟩ =
      ⟨dp S 2 m, dp_mem_homogeneousSubmodule 2 m⟩ := by
  ext; simp [coe_restrictHomogeneousTwo_apply]

/-- Evaluating `restrictHomogeneousTwo R S M` on `universalDividedSquare R M m` yields
`universalDividedSquare S M m`. -/
@[grind =] theorem restrictHomogeneousTwo_universalDividedSquare (m : M) :
    restrictHomogeneousTwo R S M (QuadraticMap.universalDividedSquare R M m) =
      QuadraticMap.universalDividedSquare S M m := by
  rw [QuadraticMap.universalDividedSquare_apply, QuadraticMap.universalDividedSquare_apply,
    restrictHomogeneousTwo_dp]

/-- Evaluating `restrictHomogeneousTwo R S M` on `⟨dp R 1 x * dp R 1 y, _⟩` yields
`⟨dp S 1 x * dp S 1 y, _⟩`. -/
@[simp, grind =] theorem restrictHomogeneousTwo_dp_one_mul_dp_one (x y : M) :
    restrictHomogeneousTwo R S M
        ⟨dp R 1 x * dp R 1 y, dp_one_mul_dp_one_mem_homogeneousSubmodule x y⟩ =
      ⟨dp S 1 x * dp S 1 y, dp_one_mul_dp_one_mem_homogeneousSubmodule x y⟩ := by
  ext; simp [coe_restrictHomogeneousTwo_apply]

/-- Evaluating `restrictHomogeneousTwo R S M` on `dividedSquareCrossBilin R M x y` yields
`dividedSquareCrossBilin S M x y`. -/
@[grind =] theorem restrictHomogeneousTwo_dividedSquareCrossBilin (x y : M) :
    restrictHomogeneousTwo R S M (dividedSquareCrossBilin R M x y) =
      dividedSquareCrossBilin S M x y := by
  rw [dividedSquareCrossBilin_apply, dividedSquareCrossBilin_apply,
    restrictHomogeneousTwo_dp_one_mul_dp_one]

/-- Scalar restriction along `id : R →+* R` is the identity on `Γ^2_R(M)`. -/
@[simp] theorem restrictHomogeneousTwo_self :
    restrictHomogeneousTwo R R M = LinearMap.id := by
  ext x
  simp [coe_restrictHomogeneousTwo_apply, map_id]

private theorem map_id_prod_dp (l : List (ℕ × M)) :
    map S (LinearMap.id : M →ₗ[R] M) (l.map fun nm ↦ dp R nm.1 nm.2).prod =
      (l.map fun nm ↦ dp S nm.1 nm.2).prod := by
  induction l with
  | nil => simp
  | cons nm l ih => simp [ih]

/-- When `algebraMap R S` is surjective, `restrictHomogeneousTwo R S M` is surjective. -/
theorem restrictHomogeneousTwo_surjective (hRS : Function.Surjective (algebraMap R S)) :
    Function.Surjective (restrictHomogeneousTwo R S M) := by
  rintro ⟨y, hy⟩
  induction hy using homogeneousSubmodule_induction with
  | prod_dp l hl =>
      refine ⟨⟨(l.map fun nm ↦ dp R nm.1 nm.2).prod,
        hl ▸ prod_dp_mem_homogeneousSubmodule l⟩, Subtype.ext ?_⟩
      rw [coe_restrictHomogeneousTwo_apply]
      exact map_id_prod_dp l
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ hx hy =>
      obtain ⟨x₁, hx₁⟩ := hx
      obtain ⟨x₂, hx₂⟩ := hy
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]; rfl⟩
  | smul s y' hy' hx =>
      obtain ⟨x, hx⟩ := hx
      obtain ⟨r, rfl⟩ := hRS s
      refine ⟨r • x, Subtype.ext ?_⟩
      change (restrictHomogeneousTwo R S M (r • x) : DividedPowerAlgebra S M) =
        algebraMap R S r • y'
      rw [map_smul, hx, Submodule.coe_smul_of_tower, algebraMap_smul]

end ScalarRestriction

section ExactSequence

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

variable (R M) in
/-- The canonical `R`-linear map `Γ^2_R(M) →ₗ[R] (M ⊗[R] M)` induced by the universal property
of `Γ^2_R(M)` from the diagonal quadratic map `x ↦ x ⊗ₜ[R] x`. -/
def toTensorSquare :
    homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] (M ⊗[R] M) :=
  (QuadraticMap.diagTensorSquare R M).liftDividedSquare

/-- Definitional formula for `DividedPowerAlgebra.toTensorSquare`. -/
theorem toTensorSquare_def :
    toTensorSquare R M = (QuadraticMap.diagTensorSquare R M).liftDividedSquare := (rfl)

/-- Evaluating `toTensorSquare R M` on `⟨dp R 2 x, _⟩` yields `x ⊗ₜ[R] x`. -/
@[simp, grind =] theorem toTensorSquare_dp (x : M) :
    toTensorSquare R M ⟨dp R 2 x, dp_mem_homogeneousSubmodule 2 x⟩ = x ⊗ₜ[R] x := by
  rw [toTensorSquare_def, QuadraticMap.liftDividedSquare_dp, QuadraticMap.diagTensorSquare_apply]

/-- Evaluating `toTensorSquare R M` on `universalDividedSquare R M x` yields `x ⊗ₜ[R] x`. -/
@[grind =] theorem toTensorSquare_universalDividedSquare (x : M) :
    toTensorSquare R M (QuadraticMap.universalDividedSquare R M x) = x ⊗ₜ[R] x := by
  rw [QuadraticMap.universalDividedSquare_apply, toTensorSquare_dp]

/-- Evaluating `toTensorSquare R M` on `⟨dp R 1 x * dp R 1 y, _⟩` yields
`x ⊗ₜ[R] y + y ⊗ₜ[R] x`. -/
@[simp, grind =] theorem toTensorSquare_dp_one_mul_dp_one (x y : M) :
    toTensorSquare R M ⟨dp R 1 x * dp R 1 y, dp_one_mul_dp_one_mem_homogeneousSubmodule x y⟩ =
      x ⊗ₜ[R] y + y ⊗ₜ[R] x := by
  rw [toTensorSquare_def, QuadraticMap.liftDividedSquare_dp_one_mul_dp_one,
    QuadraticMap.polar_diagTensorSquare]

/-- Evaluating `toTensorSquare R M` on `dividedSquareCrossBilin R M x y` yields
`x ⊗ₜ[R] y + y ⊗ₜ[R] x`. -/
@[grind =] theorem toTensorSquare_dividedSquareCrossBilin (x y : M) :
    toTensorSquare R M (dividedSquareCrossBilin R M x y) = x ⊗ₜ[R] y + y ⊗ₜ[R] x := by
  rw [dividedSquareCrossBilin_apply, toTensorSquare_dp_one_mul_dp_one]

/-- Naturality of `toTensorSquare` with respect to an `R`-linear map `f : M →ₗ[R] N`. -/
theorem toTensorSquare_comp_mapHomogeneousSubmodule (f : M →ₗ[R] N) :
    toTensorSquare R N ∘ₗ mapHomogeneousSubmodule f 2 =
      TensorProduct.map f f ∘ₗ toTensorSquare R M :=
  homogeneousSubmodule_two_ext fun x ↦ by simp

/-- Applied naturality of `toTensorSquare` under `mapHomogeneousSubmodule`. -/
@[simp, grind =] theorem toTensorSquare_mapHomogeneousSubmodule (f : M →ₗ[R] N)
    (z : homogeneousSubmodule (R := R) (M := M) 2) :
    toTensorSquare R N (mapHomogeneousSubmodule f 2 z) =
      TensorProduct.map f f (toTensorSquare R M z) :=
  DFunLike.congr_fun (toTensorSquare_comp_mapHomogeneousSubmodule f) z

private theorem update_pair_zero {M : Type*} (x y z : M) :
    Function.update ![x, y] 0 z = ![z, y] := by
  ext i; fin_cases i <;> rfl

private theorem update_pair_one {M : Type*} (x y z : M) :
    Function.update ![x, y] 1 z = ![x, z] := by
  ext i; fin_cases i <;> rfl

variable (R M) in
/-- The canonical surjective `R`-linear map `(M ⊗[R] M) →ₗ[R] ⋀[R]^2 M` sending
`x ⊗ₜ[R] y ↦ x ∧ y`. -/
def tensorSquareToExteriorPower : (M ⊗[R] M) →ₗ[R] ⋀[R]^2 M :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun x y ↦ exteriorPower.ιMulti R 2 ![x, y])
    (fun x₁ x₂ y ↦ by
      rw [← update_pair_zero x₁ y (x₁ + x₂), AlternatingMap.map_update_add,
        update_pair_zero, update_pair_zero])
    (fun r x y ↦ by
      rw [← update_pair_zero x y (r • x), AlternatingMap.map_update_smul, update_pair_zero])
    (fun x y₁ y₂ ↦ by
      rw [← update_pair_one x y₁ (y₁ + y₂), AlternatingMap.map_update_add,
        update_pair_one, update_pair_one])
    (fun r x y ↦ by
      rw [← update_pair_one x y (r • y), AlternatingMap.map_update_smul, update_pair_one])

/-- Evaluating `tensorSquareToExteriorPower R M` on `x ⊗ₜ[R] y` yields
`exteriorPower.ιMulti R 2 ![x, y]`. -/
@[simp, grind =] theorem tensorSquareToExteriorPower_tmul (x y : M) :
    tensorSquareToExteriorPower R M (x ⊗ₜ[R] y) = exteriorPower.ιMulti R 2 ![x, y] := by
  simp [tensorSquareToExteriorPower]

/-- On diagonal tensors `x ⊗ₜ[R] x`, `tensorSquareToExteriorPower R M` vanishes. -/
@[grind =] theorem tensorSquareToExteriorPower_diag (x : M) :
    tensorSquareToExteriorPower R M (x ⊗ₜ[R] x) = 0 := by
  rw [tensorSquareToExteriorPower_tmul]
  exact (exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

/-- Naturality of `tensorSquareToExteriorPower` under an `R`-linear map `f : M →ₗ[R] N`. -/
theorem tensorSquareToExteriorPower_comp_map (f : M →ₗ[R] N) :
    tensorSquareToExteriorPower R N ∘ₗ TensorProduct.map f f =
      exteriorPower.map 2 f ∘ₗ tensorSquareToExteriorPower R M := by
  refine TensorProduct.ext' fun x y ↦ ?_
  have hf : f ∘ ![x, y] = ![f x, f y] := by ext i; fin_cases i <;> rfl
  simp [exteriorPower.map_apply_ιMulti, hf]

/-- `tensorSquareToExteriorPower R M : (M ⊗[R] M) →ₗ[R] ⋀[R]^2 M` is surjective. -/
theorem tensorSquareToExteriorPower_surjective :
    Function.Surjective (tensorSquareToExteriorPower R M) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span R 2 M, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  refine ⟨v 0 ⊗ₜ[R] v 1, ?_⟩
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simp [hv]

/-- The composition `tensorSquareToExteriorPower R M ∘ toTensorSquare R M` vanishes. -/
@[simp, grind =] theorem tensorSquareToExteriorPower_comp_toTensorSquare :
    (tensorSquareToExteriorPower R M).comp (toTensorSquare R M) = 0 :=
  homogeneousSubmodule_two_ext fun x ↦ by
    rw [LinearMap.comp_apply, QuadraticMap.universalDividedSquare_apply, toTensorSquare_dp,
      tensorSquareToExteriorPower_diag, LinearMap.zero_apply]

/-- Evaluating `tensorSquareToExteriorPower R M` on `toTensorSquare R M z` gives `0`. -/
@[simp, grind =] theorem tensorSquareToExteriorPower_toTensorSquare
    (z : homogeneousSubmodule (R := R) (M := M) 2) :
    tensorSquareToExteriorPower R M (toTensorSquare R M z) = 0 :=
  DFunLike.congr_fun tensorSquareToExteriorPower_comp_toTensorSquare z

/-- Exactness of `Γ^2_R(M) → M ⊗[R] M → ⋀[R]^2 M`:
`LinearMap.range (toTensorSquare R M) = LinearMap.ker (tensorSquareToExteriorPower R M)`. -/
theorem range_toTensorSquare_eq_ker_tensorSquareToExteriorPower :
    LinearMap.range (toTensorSquare R M) = LinearMap.ker (tensorSquareToExteriorPower R M) := by
  refine le_antisymm ?_ ?_
  · -- Step 1: `im(toTensorSquare) ⊆ ker(tensorSquareToExteriorPower)`.
    rintro _ ⟨z, rfl⟩
    exact tensorSquareToExteriorPower_toTensorSquare z
  · -- Step 2: `ker(tensorSquareToExteriorPower) ⊆ im(toTensorSquare)` via `⋀[R]^2 M`.
    set K := LinearMap.range (toTensorSquare R M)
    let altMap : M [⋀^Fin 2]→ₗ[R] ((M ⊗[R] M) ⧸ K) :=
      { toFun := fun v ↦ K.mkQ (v 0 ⊗ₜ[R] v 1)
        map_update_add' := fun v i x y ↦ by fin_cases i <;> simp [add_tmul, tmul_add]
        map_update_smul' := fun v i r x ↦ by
          fin_cases i <;> simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
        map_eq_zero_of_eq' := fun v i j hij hne ↦ by
          have hv : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
          change K.mkQ (v 0 ⊗ₜ[R] v 1) = 0
          rw [hv, ← toTensorSquare_dp (R := R) (v 1)]
          exact (Submodule.Quotient.mk_eq_zero K).mpr (LinearMap.mem_range_self _ _) }
    let g : ⋀[R]^2 M →ₗ[R] ((M ⊗[R] M) ⧸ K) := exteriorPower.alternatingMapLinearEquiv altMap
    have hg : g.comp (tensorSquareToExteriorPower R M) = K.mkQ := TensorProduct.ext' fun x y ↦ by
      simp [g, altMap]
    intro z hz
    have hπ : K.mkQ z = 0 := by
      rw [← hg, LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero]
    exact (Submodule.Quotient.mk_eq_zero K).mp hπ

/-- `toTensorSquare R M` and `tensorSquareToExteriorPower R M` form an exact sequence at
`M ⊗[R] M`. -/
theorem exact_toTensorSquare_tensorSquareToExteriorPower :
    Function.Exact (toTensorSquare R M) (tensorSquareToExteriorPower R M) :=
  LinearMap.exact_iff.mpr range_toTensorSquare_eq_ker_tensorSquareToExteriorPower.symm

end ExactSequence

section RestrictCompat

variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Canonical `R`-linear map `(M ⊗[R] M) →ₗ[R] (M ⊗[S] M)` induced by the bilinear universal
property `x ⊗ₜ[R] y ↦ x ⊗ₜ[S] y`. -/
def restrictTensorSquare : (M ⊗[R] M) →ₗ[R] (M ⊗[S] M) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y : M ↦ x ⊗ₜ[S] y)
    (fun x₁ x₂ y ↦ add_tmul x₁ x₂ y)
    (fun r x y ↦ (TensorProduct.smul_tmul' r x y).symm)
    (fun x y₁ y₂ ↦ tmul_add x y₁ y₂)
    (fun r x y ↦ by
      rw [← algebraMap_smul S r y, TensorProduct.tmul_smul, algebraMap_smul])

/-- Evaluating `restrictTensorSquare R S M` on a pure tensor `x ⊗ₜ[R] y`. -/
@[simp, grind =] theorem restrictTensorSquare_tmul (x y : M) :
    restrictTensorSquare R S M (x ⊗ₜ[R] y) = x ⊗ₜ[S] y := by
  simp [restrictTensorSquare]

/-- Compatibility between `toTensorSquare` and `restrictHomogeneousTwo`. -/
@[simp, grind =] theorem toTensorSquare_restrictHomogeneousTwo
    (z : homogeneousSubmodule (R := R) (M := M) 2) :
    toTensorSquare S M (restrictHomogeneousTwo R S M z) =
      restrictTensorSquare R S M (toTensorSquare R M z) := by
  let f₁ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] (M ⊗[S] M) :=
    { toFun := fun w ↦ toTensorSquare S M (restrictHomogeneousTwo R S M w)
      map_add' := fun u v ↦ by simp
      map_smul' := fun r u ↦ by
        change toTensorSquare S M (restrictHomogeneousTwo R S M (r • u)) =
          r • toTensorSquare S M (restrictHomogeneousTwo R S M u)
        rw [map_smul, ← algebraMap_smul S r (restrictHomogeneousTwo R S M u), map_smul,
          algebraMap_smul] }
  let f₂ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] (M ⊗[S] M) :=
    (restrictTensorSquare R S M).comp (toTensorSquare R M)
  have h : f₁ = f₂ := homogeneousSubmodule_two_ext fun x ↦ by
    change toTensorSquare S M (restrictHomogeneousTwo R S M
        (QuadraticMap.universalDividedSquare R M x)) =
      restrictTensorSquare R S M (toTensorSquare R M
        (QuadraticMap.universalDividedSquare R M x))
    rw [restrictHomogeneousTwo_universalDividedSquare, toTensorSquare_universalDividedSquare,
      toTensorSquare_universalDividedSquare, restrictTensorSquare_tmul]
  exact DFunLike.congr_fun h z

end RestrictCompat

section FreeSplitting

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section BasisRetract

variable [LinearOrder ι] (b : Module.Basis ι R M)

/-- Given an ordered `R`-basis `b : Module.Basis ι R M`, the retraction
`(M ⊗[R] M) →ₗ[R] Γ^2_R(M)` sending `b i ⊗ₜ b i ↦ dp 2 (b i)`,
`b i ⊗ₜ b j ↦ dp 1 (b i) * dp 1 (b j)` for `i < j`, and `0` for `j < i`. -/
def toTensorSquareRetract :
    (M ⊗[R] M) →ₗ[R] homogeneousSubmodule (R := R) (M := M) 2 :=
  (b.tensorProduct b).constr R fun ij ↦
    if ij.1 = ij.2 then
      ⟨dp R 2 (b ij.1), dp_mem_homogeneousSubmodule 2 (b ij.1)⟩
    else if ij.1 < ij.2 then
      dividedSquareCrossBilin R M (b ij.1) (b ij.2)
    else 0

/-- On diagonal basis tensors `b i ⊗ₜ[R] b i`, `toTensorSquareRetract b` returns
`⟨dp R 2 (b i), _⟩`. -/
@[simp, grind =] theorem toTensorSquareRetract_tmul_diag (i : ι) :
    toTensorSquareRetract b (b i ⊗ₜ[R] b i) =
      ⟨dp R 2 (b i), dp_mem_homogeneousSubmodule 2 (b i)⟩ := by
  rw [toTensorSquareRetract, ← Module.Basis.tensorProduct_apply b b i i,
    Module.Basis.constr_basis]
  simp

/-- On basis tensors `b i ⊗ₜ[R] b j` with `i < j`, `toTensorSquareRetract b` returns
`⟨dp R 1 (b i) * dp R 1 (b j), _⟩`. -/
theorem toTensorSquareRetract_tmul_of_lt {i j : ι} (hij : i < j) :
    toTensorSquareRetract b (b i ⊗ₜ[R] b j) =
      ⟨dp R 1 (b i) * dp R 1 (b j), dp_one_mul_dp_one_mem_homogeneousSubmodule (b i) (b j)⟩ := by
  rw [toTensorSquareRetract, ← Module.Basis.tensorProduct_apply b b i j,
    Module.Basis.constr_basis]
  simp [hij.ne, hij]

/-- On basis tensors `b i ⊗ₜ[R] b j` with `j < i`, `toTensorSquareRetract b` returns `0`. -/
theorem toTensorSquareRetract_tmul_of_gt {i j : ι} (hij : j < i) :
    toTensorSquareRetract b (b i ⊗ₜ[R] b j) = 0 := by
  rw [toTensorSquareRetract, ← Module.Basis.tensorProduct_apply b b i j,
    Module.Basis.constr_basis]
  simp [hij.ne', hij.asymm]

/-- `toTensorSquareRetract b` is a left inverse (retraction) to `toTensorSquare R M`. -/
theorem toTensorSquareRetract_comp_toTensorSquare :
    (toTensorSquareRetract b).comp (toTensorSquare R M) = LinearMap.id := by
  -- Step 1: Compare the quadratic maps `(toTensorSquareRetract b) ∘ diagTensorSquare` and
  -- `universalDividedSquare` via polar forms on basis pairs `(b i, b j)` and values on `b i`.
  have hq :
      (toTensorSquareRetract b).compQuadraticMap (QuadraticMap.diagTensorSquare R M) =
        QuadraticMap.universalDividedSquare R M := by
    refine QuadraticMap.ext_on_span (N := homogeneousSubmodule (R := R) (M := M) 2)
      (Set.range b) b.span_eq ?_ ?_
    · refine b.ext fun i ↦ b.ext fun j ↦ ?_
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar_universalDividedSquare]
      change QuadraticMap.polar
          (toTensorSquareRetract b ∘ QuadraticMap.diagTensorSquare R M) (b i) (b j) =
        dividedSquareCrossBilin R M (b i) (b j)
      rw [QuadraticMap.polar_comp, QuadraticMap.polar_diagTensorSquare, LinearMap.map_add]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [toTensorSquareRetract_tmul_of_lt b hij, toTensorSquareRetract_tmul_of_gt b hij,
          add_zero]
        exact (dividedSquareCrossBilin_apply (b i) (b j)).symm
      · rw [toTensorSquareRetract_tmul_diag b i, ← two_nsmul, dividedSquareCrossBilin_self]
      · rw [toTensorSquareRetract_tmul_of_gt b hji, toTensorSquareRetract_tmul_of_lt b hji,
          zero_add, dividedSquareCrossBilin_comm]
        exact (dividedSquareCrossBilin_apply (b j) (b i)).symm
    · rintro _ ⟨i, rfl⟩
      simp [toTensorSquareRetract_tmul_diag]
  -- Step 2: Conclude by spanning extensionality on `Γ^2_R(M)`.
  refine homogeneousSubmodule_two_ext (N := homogeneousSubmodule (R := R) (M := M) 2) fun x ↦ ?_
  have hx := QuadraticMap.congr_fun hq x
  simpa [LinearMap.compQuadraticMap_apply, toTensorSquare_universalDividedSquare] using hx

/-- Evaluating `toTensorSquareRetract b` on `toTensorSquare R M z` recovers `z`. -/
@[simp, grind =] theorem toTensorSquareRetract_toTensorSquare
    (z : homogeneousSubmodule (R := R) (M := M) 2) :
    toTensorSquareRetract b (toTensorSquare R M z) = z :=
  DFunLike.congr_fun (toTensorSquareRetract_comp_toTensorSquare b) z

end BasisRetract

section Free

variable [Module.Free R M]

/-- When `M` is a free `R`-module, `toTensorSquare R M` admits an `R`-linear retraction. -/
theorem exists_retract_toTensorSquare_of_free :
    ∃ r : (M ⊗[R] M) →ₗ[R] homogeneousSubmodule (R := R) (M := M) 2,
      r.comp (toTensorSquare R M) = LinearMap.id := by
  classical
  have ⟨I, b⟩ := Module.Free.exists_basis R M
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  exact ⟨toTensorSquareRetract b, toTensorSquareRetract_comp_toTensorSquare b⟩

/-- When `M` is a free `R`-module, `toTensorSquare R M : Γ^2_R(M) →ₗ[R] (M ⊗[R] M)` is
injective. -/
theorem toTensorSquare_injective_of_free :
    Function.Injective (toTensorSquare R M) := by
  obtain ⟨r, hr⟩ := exists_retract_toTensorSquare_of_free (R := R) (M := M)
  exact Function.LeftInverse.injective (fun z ↦ DFunLike.congr_fun hr z)

private noncomputable def freeRetract :
    (M ⊗[R] M) →ₗ[R] homogeneousSubmodule (R := R) (M := M) 2 :=
  (exists_retract_toTensorSquare_of_free (R := R) (M := M)).choose

private theorem freeRetract_comp :
    (freeRetract (R := R) (M := M)).comp (toTensorSquare R M) = LinearMap.id :=
  (exists_retract_toTensorSquare_of_free (R := R) (M := M)).choose_spec

variable (R M) in
/-- **Free splitting of the tensor square**: when `M` is a free `R`-module, the short exact
sequence `0 → Γ^2_R(M) → M ⊗[R] M → ⋀[R]^2 M → 0` splits, yielding an `R`-linear isomorphism
`(M ⊗[R] M) ≃ₗ[R] (⋀[R]^2 M) × Γ^2_R(M)`. -/
def tensorSquareEquivProdOfFree :
    (M ⊗[R] M) ≃ₗ[R] (⋀[R]^2 M) × homogeneousSubmodule (R := R) (M := M) 2 :=
  LinearEquiv.ofBijective
    ((tensorSquareToExteriorPower R M).prod (freeRetract (R := R) (M := M)))
    ⟨fun z₁ z₂ h ↦ by
      -- Step 1: Injectivity via exactness (`ker π = im Φ`) and retraction `freeRetract ∘ Φ = id`.
      rw [← sub_eq_zero]
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change tensorSquareToExteriorPower R M z₁ = tensorSquareToExteriorPower R M z₂ at h1
      change freeRetract z₁ = freeRetract z₂ at h2
      have hker : z₁ - z₂ ∈ LinearMap.ker (tensorSquareToExteriorPower R M) := by
        rw [LinearMap.mem_ker, map_sub, h1, sub_self]
      rw [← range_toTensorSquare_eq_ker_tensorSquareToExteriorPower] at hker
      obtain ⟨w, hw⟩ := hker
      have hw0 : w = 0 := by
        have hcomp := DFunLike.congr_fun (freeRetract_comp (R := R) (M := M)) w
        rw [LinearMap.comp_apply, hw, LinearMap.id_apply, map_sub, h2, sub_self] at hcomp
        exact hcomp.symm
      rw [← hw, hw0, map_zero],
    fun ⟨α, w⟩ ↦ by
      -- Step 2: Surjectivity by lifting `α` along `π` and correcting the `Γ^2` fiber via `Φ`.
      obtain ⟨z₀, hz₀⟩ := tensorSquareToExteriorPower_surjective (R := R) (M := M) α
      refine ⟨z₀ + toTensorSquare R M (w - freeRetract (R := R) (M := M) z₀), ?_⟩
      have hcomp : ∀ u, freeRetract (R := R) (M := M) (toTensorSquare R M u) = u :=
        fun u ↦ DFunLike.congr_fun (freeRetract_comp (R := R) (M := M)) u
      apply Prod.ext
      · simp [hz₀]
      · change freeRetract (R := R) (M := M)
            (z₀ + toTensorSquare R M (w - freeRetract (R := R) (M := M) z₀)) = w
        rw [map_add, hcomp]
        abel⟩

/-- The first component of `tensorSquareEquivProdOfFree R M z` is
`tensorSquareToExteriorPower R M z`. -/
@[simp, grind =] theorem fst_tensorSquareEquivProdOfFree (z : M ⊗[R] M) :
    (tensorSquareEquivProdOfFree R M z).1 = tensorSquareToExteriorPower R M z := (rfl)

/-- Applying `tensorSquareEquivProdOfFree R M` to `toTensorSquare R M w` yields `(0, w)`. -/
@[simp, grind =] theorem tensorSquareEquivProdOfFree_toTensorSquare
    (w : homogeneousSubmodule (R := R) (M := M) 2) :
    tensorSquareEquivProdOfFree R M (toTensorSquare R M w) = (0, w) := by
  apply Prod.ext
  · simp
  · exact DFunLike.congr_fun (freeRetract_comp (R := R) (M := M)) w

/-- The inverse of `tensorSquareEquivProdOfFree R M` sends `(0, w)` to `toTensorSquare R M w`. -/
@[simp, grind =] theorem tensorSquareEquivProdOfFree_symm_zero_prod
    (w : homogeneousSubmodule (R := R) (M := M) 2) :
    (tensorSquareEquivProdOfFree R M).symm (0, w) = toTensorSquare R M w := by
  apply (tensorSquareEquivProdOfFree R M).injective
  simp

/-- Projecting `(tensorSquareEquivProdOfFree R M).symm (α, w)` to `⋀[R]^2 M` recovers `α`. -/
@[simp, grind =] theorem tensorSquareToExteriorPower_tensorSquareEquivProdOfFree_symm
    (α : ⋀[R]^2 M) (w : homogeneousSubmodule (R := R) (M := M) 2) :
    tensorSquareToExteriorPower R M ((tensorSquareEquivProdOfFree R M).symm (α, w)) = α := by
  rw [← fst_tensorSquareEquivProdOfFree]
  simp

end Free

end FreeSplitting

section ZModTwoWitnesses

private theorem zmodTwo_val_smul_one_eq_sq (n : ℤ) :
    (((n • (1 : ZMod 2)).val : ℕ) : ZMod 4) = (n * n) • (1 : ZMod 4) := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h0 : (2 * k) • (1 : ZMod 2) = 0 := by
      rw [mul_comm 2 k, mul_smul, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, smul_zero]
    have h4 : (2 * k * (2 * k)) • (1 : ZMod 4) = 0 := by
      rw [show 2 * k * (2 * k) = (k * k) * 4 by ring, mul_smul,
        show (4 : ℤ) • (1 : ZMod 4) = 0 by decide, smul_zero]
    rw [h0, h4]
    decide
  · have h1 : (2 * k + 1) • (1 : ZMod 2) = 1 := by
      rw [add_smul, one_smul, mul_comm 2 k, mul_smul,
        show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, smul_zero, zero_add]
    have h4 : ((2 * k + 1) * (2 * k + 1)) • (1 : ZMod 4) = 1 := by
      rw [show (2 * k + 1) * (2 * k + 1) = (k * k + k) * 4 + 1 by ring, add_smul, mul_smul,
        show (4 : ℤ) • (1 : ZMod 4) = 0 by decide, smul_zero, zero_add, one_smul]
    rw [h1, h4]
    decide

private def zmodTwoToZModFourQuad : QuadraticMap ℤ (ZMod 2) (ZMod 4) :=
  let q : ZMod 2 → ZMod 4 := fun x ↦ (x.val : ZMod 4)
  let B : LinearMap.BilinMap ℤ (ZMod 2) (ZMod 4) :=
    (AddMonoidHom.mk' (fun x : ZMod 2 ↦
      (AddMonoidHom.mk' (fun y : ZMod 2 ↦ if x = 1 ∧ y = 1 then (2 : ZMod 4) else 0)
        (by revert x; decide)).toIntLinearMap)
      (by
        intro a b
        ext y
        fin_cases a <;> fin_cases b <;> fin_cases y <;> decide)).toIntLinearMap
  { toFun := q
    toFun_smul := fun n x ↦ by
      rcases eq_or_ne x 0 with rfl | hx
      · simp [q]
      · obtain rfl : x = 1 := by revert x hx; decide
        exact zmodTwo_val_smul_one_eq_sq n
    exists_companion' := ⟨B, fun x y ↦ by fin_cases x <;> fin_cases y <;> decide⟩ }

private theorem zmodTwoToZModFourQuad_apply (x : ZMod 2) :
    zmodTwoToZModFourQuad x = (x.val : ZMod 4) := rfl

private theorem four_nsmul_dp_two_zmod_two :
    (4 : ℕ) • (⟨dp ℤ 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩ :
      homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2) = 0 := by
  have hzero : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  have hdp := dp_two_smul (R := ℤ) (2 : ℤ) (1 : ZMod 2)
  rw [hzero, dp_two_zero] at hdp
  apply Subtype.ext
  change (4 : ℕ) • dp ℤ 2 (1 : ZMod 2) = 0
  rw [← Nat.cast_smul_eq_nsmul ℤ 4]
  simpa using hdp.symm

/-- Explicit `ℤ`-linear isomorphism `Γ^2_ℤ(ZMod 2) ≃ₗ[ℤ] ZMod 4` sending
`dp ℤ 2 (1 : ZMod 2)` to `1`. -/
def homogeneousSubmoduleTwoIntZModTwoEquiv :
    homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2 ≃ₗ[ℤ] ZMod 4 :=
  let w1 : homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2 :=
    ⟨dp ℤ 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩
  let gAdd : ZMod 4 →+ homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2 :=
    ZMod.lift 4
      ⟨AddMonoidHom.mk' (fun n : ℤ ↦ n • w1) (fun a b ↦ add_smul a b w1), by
        change ((4 : ℕ) : ℤ) • w1 = 0
        rw [Nat.cast_smul_eq_nsmul]
        exact four_nsmul_dp_two_zmod_two⟩
  let gLin : ZMod 4 →ₗ[ℤ] homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2 :=
    { toFun := gAdd
      map_add' := gAdd.map_add
      map_smul' := fun n k ↦ by
        obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
        change gAdd (n • (m : ZMod 4)) = n • gAdd (m : ZMod 4)
        rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.lift_coe, ZMod.lift_coe]
        exact mul_smul n m w1 }
  { toLinearMap := zmodTwoToZModFourQuad.liftDividedSquare
    invFun := gLin
    left_inv := fun z ↦ by
      have hid : gLin.comp zmodTwoToZModFourQuad.liftDividedSquare =
          LinearMap.id (R := ℤ) (M := homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2) := by
        refine homogeneousSubmodule_two_ext
          (N := homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2) fun x ↦ ?_
        rcases eq_or_ne x 0 with rfl | hx
        · have h0 : QuadraticMap.universalDividedSquare ℤ (ZMod 2) 0 = 0 :=
            QuadraticMap.map_zero _
          change gAdd (zmodTwoToZModFourQuad.liftDividedSquare
              (QuadraticMap.universalDividedSquare ℤ (ZMod 2) 0)) =
            QuadraticMap.universalDividedSquare ℤ (ZMod 2) 0
          rw [h0, map_zero, map_zero]
        · obtain rfl : x = 1 := by revert x hx; decide
          change gAdd (zmodTwoToZModFourQuad.liftDividedSquare
              (QuadraticMap.universalDividedSquare ℤ (ZMod 2) 1)) =
            QuadraticMap.universalDividedSquare ℤ (ZMod 2) 1
          rw [QuadraticMap.universalDividedSquare_apply, QuadraticMap.liftDividedSquare_dp,
            zmodTwoToZModFourQuad_apply, show ((1 : ZMod 2).val : ZMod 4) = ((1 : ℤ) : ZMod 4)
              by decide, ZMod.lift_coe]
          simp [w1]
      exact DFunLike.congr_fun hid z
    right_inv := fun k ↦ by
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective k
      change zmodTwoToZModFourQuad.liftDividedSquare (gAdd (n : ZMod 4)) = (n : ZMod 4)
      rw [ZMod.lift_coe]
      change zmodTwoToZModFourQuad.liftDividedSquare (n • w1) = (n : ZMod 4)
      rw [map_smul, QuadraticMap.liftDividedSquare_dp, zmodTwoToZModFourQuad_apply,
        show ((1 : ZMod 2).val : ZMod 4) = 1 by decide, zsmul_one] }

/-- `homogeneousSubmoduleTwoIntZModTwoEquiv` sends `⟨dp ℤ 2 1, _⟩` to `1`. -/
@[simp, grind =] theorem homogeneousSubmoduleTwoIntZModTwoEquiv_dp_one :
    homogeneousSubmoduleTwoIntZModTwoEquiv
        ⟨dp ℤ 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩ = 1 := by
  change zmodTwoToZModFourQuad.liftDividedSquare
    ⟨dp ℤ 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩ = 1
  rw [QuadraticMap.liftDividedSquare_dp, zmodTwoToZModFourQuad_apply]
  decide

/-- `homogeneousSubmoduleTwoIntZModTwoEquiv.symm` sends `1` to `⟨dp ℤ 2 1, _⟩`. -/
@[simp, grind =] theorem homogeneousSubmoduleTwoIntZModTwoEquiv_symm_one :
    homogeneousSubmoduleTwoIntZModTwoEquiv.symm 1 =
      ⟨dp ℤ 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩ :=
  homogeneousSubmoduleTwoIntZModTwoEquiv.symm_apply_eq.mpr
    homogeneousSubmoduleTwoIntZModTwoEquiv_dp_one.symm

/-- Sharpness witness: `toTensorSquare ℤ (ZMod 2)` fails to be injective on the torsion module
`ZMod 2`, sending the nonzero element `2 • ⟨dp ℤ 2 1, _⟩` to `0`. -/
theorem not_injective_toTensorSquare_int_zmod_two :
    ¬ Function.Injective (toTensorSquare ℤ (ZMod 2)) := by
  intro hinj
  let w : homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2 :=
    (2 : ℤ) • ⟨dp ℤ 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩
  have hw0 : toTensorSquare ℤ (ZMod 2) w = toTensorSquare ℤ (ZMod 2) 0 := by
    rw [map_zero, map_smul, toTensorSquare_dp, TensorProduct.smul_tmul',
      show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, zero_tmul]
  have hwz := hinj hw0
  have heq := congrArg homogeneousSubmoduleTwoIntZModTwoEquiv hwz
  simp only [w, map_smul, homogeneousSubmoduleTwoIntZModTwoEquiv_dp_one, map_zero] at heq
  exact (by decide : (2 : ℤ) • (1 : ZMod 4) ≠ 0) heq

private def zmodTwoToZModTwoQuad : QuadraticMap (ZMod 2) (ZMod 2) (ZMod 2) where
  toFun x := x * x
  toFun_smul a x := by ring
  exists_companion' :=
    ⟨0, fun x y ↦ by fin_cases x <;> fin_cases y <;> decide⟩

private theorem zmodTwoToZModTwoQuad_apply (x : ZMod 2) :
    zmodTwoToZModTwoQuad x = x * x := rfl

/-- Explicit `ZMod 2`-linear isomorphism `Γ^2_{ZMod 2}(ZMod 2) ≃ₗ[ZMod 2] ZMod 2` sending
`dp (ZMod 2) 2 (1 : ZMod 2)` to `1`. -/
def homogeneousSubmoduleTwoZModTwoEquiv :
    homogeneousSubmodule (R := ZMod 2) (M := ZMod 2) 2 ≃ₗ[ZMod 2] ZMod 2 where
  toLinearMap := zmodTwoToZModTwoQuad.liftDividedSquare
  invFun c := c • ⟨dp (ZMod 2) 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩
  left_inv z := by
    have hid :
        (LinearMap.toSpanSingleton (ZMod 2) (homogeneousSubmodule (R := ZMod 2) (M := ZMod 2) 2)
            ⟨dp (ZMod 2) 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩).comp
          zmodTwoToZModTwoQuad.liftDividedSquare =
            LinearMap.id (R := ZMod 2)
              (M := homogeneousSubmodule (R := ZMod 2) (M := ZMod 2) 2) := by
      refine homogeneousSubmodule_two_ext
        (N := homogeneousSubmodule (R := ZMod 2) (M := ZMod 2) 2) fun x ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx
      · have h0 : QuadraticMap.universalDividedSquare (ZMod 2) (ZMod 2) 0 = 0 :=
          QuadraticMap.map_zero _
        change zmodTwoToZModTwoQuad.liftDividedSquare
            (QuadraticMap.universalDividedSquare (ZMod 2) (ZMod 2) 0) •
            ⟨dp (ZMod 2) 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩ =
          QuadraticMap.universalDividedSquare (ZMod 2) (ZMod 2) 0
        rw [h0, map_zero, zero_smul]
      · obtain rfl : x = 1 := by revert x hx; decide
        change zmodTwoToZModTwoQuad.liftDividedSquare
            (QuadraticMap.universalDividedSquare (ZMod 2) (ZMod 2) 1) •
            ⟨dp (ZMod 2) 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩ =
          QuadraticMap.universalDividedSquare (ZMod 2) (ZMod 2) 1
        rw [QuadraticMap.universalDividedSquare_apply, QuadraticMap.liftDividedSquare_dp,
          zmodTwoToZModTwoQuad_apply, one_mul, one_smul]
    exact DFunLike.congr_fun hid z
  right_inv c := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · obtain rfl : c = 1 := by revert c hc; decide
      change zmodTwoToZModTwoQuad.liftDividedSquare
          ((1 : ZMod 2) • ⟨dp (ZMod 2) 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩) = 1
      rw [one_smul, QuadraticMap.liftDividedSquare_dp, zmodTwoToZModTwoQuad_apply, one_mul]

/-- `homogeneousSubmoduleTwoZModTwoEquiv` sends `⟨dp (ZMod 2) 2 1, _⟩` to `1`. -/
@[simp, grind =] theorem homogeneousSubmoduleTwoZModTwoEquiv_dp_one :
    homogeneousSubmoduleTwoZModTwoEquiv
        ⟨dp (ZMod 2) 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩ = 1 := by
  change zmodTwoToZModTwoQuad.liftDividedSquare ⟨dp (ZMod 2) 2 (1 : ZMod 2), _⟩ = 1
  rw [QuadraticMap.liftDividedSquare_dp, zmodTwoToZModTwoQuad_apply, one_mul]

/-- `homogeneousSubmoduleTwoZModTwoEquiv.symm` sends `1` to `⟨dp (ZMod 2) 2 1, _⟩`. -/
@[simp, grind =] theorem homogeneousSubmoduleTwoZModTwoEquiv_symm_one :
    homogeneousSubmoduleTwoZModTwoEquiv.symm 1 =
      ⟨dp (ZMod 2) 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩ :=
  homogeneousSubmoduleTwoZModTwoEquiv.symm_apply_eq.mpr
    homogeneousSubmoduleTwoZModTwoEquiv_dp_one.symm

/-- Sharpness witness: scalar restriction
`restrictHomogeneousTwo ℤ (ZMod 2) (ZMod 2) : Γ^2_ℤ(ZMod 2) →ₗ[ℤ] Γ^2_{ZMod 2}(ZMod 2)` is not
injective, mapping the nonzero element `2 • ⟨dp ℤ 2 1, _⟩` to `0`. -/
theorem not_injective_restrictHomogeneousTwo_int_zmod_two :
    ¬ Function.Injective (restrictHomogeneousTwo ℤ (ZMod 2) (ZMod 2)) := by
  intro hinj
  let w : homogeneousSubmodule (R := ℤ) (M := ZMod 2) 2 :=
    (2 : ℤ) • ⟨dp ℤ 2 (1 : ZMod 2), dp_mem_homogeneousSubmodule 2 1⟩
  have hw0 :
      restrictHomogeneousTwo ℤ (ZMod 2) (ZMod 2) w =
        restrictHomogeneousTwo ℤ (ZMod 2) (ZMod 2) 0 := by
    rw [map_zero, map_smul, restrictHomogeneousTwo_dp,
      ← algebraMap_smul (ZMod 2) (2 : ℤ),
      show algebraMap ℤ (ZMod 2) 2 = 0 by decide, zero_smul]
  have hwz := hinj hw0
  have heq := congrArg homogeneousSubmoduleTwoIntZModTwoEquiv hwz
  simp only [w, map_smul, homogeneousSubmoduleTwoIntZModTwoEquiv_dp_one, map_zero] at heq
  exact (by decide : (2 : ℤ) • (1 : ZMod 4) ≠ 0) heq

/-- Joint non-vacuity witness: `restrictHomogeneousTwo ℤ (ZMod 2) (ZMod 2)` is surjective (since
`algebraMap ℤ (ZMod 2)` is surjective) even though it is not injective. -/
theorem surjective_restrictHomogeneousTwo_int_zmod_two :
    Function.Surjective (restrictHomogeneousTwo ℤ (ZMod 2) (ZMod 2)) :=
  restrictHomogeneousTwo_surjective (ZMod.ringHom_surjective (algebraMap ℤ (ZMod 2)))

end ZModTwoWitnesses

end DividedPowerAlgebra
