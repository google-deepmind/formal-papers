module

public import PaperLib.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.Blowup.Product

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Divisibility

/-!
# Algebra of Blowup Centers: Cartier Products, Veronese Powers, and Iterated Blowups

Because the universal property of blowing up (`AlgebraicGeometry.IsBlowupAlong`) tests whether
inverse image ideal sheaves become effective Cartier divisors, algebraic identities among
quasi-coherent blowup centers follow systematically from multiplicative cancellation and factor
invertibility for effective Cartier ideal sheaves (provided upstream by
`TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic` and
`TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier`). Every theorem in this module holds over
completely arbitrary schemes with zero Noetherian, reducedness, or finite-type hypotheses on the
ambient scheme or the center ideal sheaves:

1. **Unconditional factor invertibility extensions**: `Fintype`-indexed and `List`-product
   specializations of factor invertibility, plus dot-notation `IsEffectiveCartier.of_pow`.
2. **Veronese power invariance and effective-Cartier twists** (Stacks Project Tags `0809` and
   `080B`): for `d ≠ 0`, `IsBlowupAlong (I ^ d) π ↔ IsBlowupAlong I π`, inducing a canonical
   `X`-isomorphism `(I ^ d).blowup ≅ I.blowup` compatible with universal lifts; moreover, any
   effective Cartier ideal sheaf `D` on `X` pulls back to an effective Cartier ideal sheaf along any
   blowup `π : B ⟶ X` of any center `I`, so blowing up `D * I` or `I * D` is canonically equivalent
   to blowing up `I`.
3. **Iterated total-transform blowups and product centers** (Stacks Project Tags `080A` and
   `080C`): if `π₁ : B₁ ⟶ X` is a blowup along `I` and `π₂ : B₂ ⟶ B₁` is a blowup along the total
   transform `J.comap π₁`, then `π₂ ≫ π₁ : B₂ ⟶ X` is a blowup of `X` along `I * J`, yielding
   canonical comparison `(J.comap I.blowupToBase).blowup ≅ (I * J).blowup` (compatible with both
   `(I * J).blowupToBase` and `I.blowupMulFst J`) and symmetry
   `(J.comap I.blowupToBase).blowup ≅ (I.comap J.blowupToBase).blowup` over `X`.
4. **Power-zero boundary sharpness and arithmetic center-algebra witnesses**: on `Spec (.of ℤ)`,
   the exponent guard `d ≠ 0` is sharp at `I = ⊥` (`(⊥ ^ 0).blowup ≅ Spec (.of ℤ)` is nonempty
   while `⊥.blowup` is empty), and the nontrivial proper principal centers `(2)`, `(3)`,
   `(4) = (2)^2 < (2)`, and `(6) = (2) * (3)` yield integral, nontrivial blowups canonically
   `X`-isomorphic to `Spec (.of ℤ)`.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_fintype_prod_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_list_prod_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.of_pow`: `Fintype`, `List`, and
  dot-notation power specializations of factor invertibility for effective Cartier ideal sheaves.
* `AlgebraicGeometry.isBlowupAlong_pow_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.blowupPowIso`: Veronese power invariance of blowup
  centers and the canonical `X`-isomorphism `(I ^ d).blowup ≅ I.blowup` for `d ≠ 0`.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.comap_of_isBlowupAlong`,
  `AlgebraicGeometry.isBlowupAlong_mul_left_iff_of_isEffectiveCartier`,
  `AlgebraicGeometry.isBlowupAlong_mul_right_iff_of_isEffectiveCartier`,
  `AlgebraicGeometry.Scheme.IdealSheafData.blowupMulLeftIsoOfIsEffectiveCartier`,
  `AlgebraicGeometry.Scheme.IdealSheafData.blowupMulRightIsoOfIsEffectiveCartier`: pullback of
  effective Cartier divisors along arbitrary blowups and effective-Cartier twist invariance.
* `AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_comap_mul_iff`,
  `AlgebraicGeometry.IsBlowupAlong.comp_totalTransform`,
  `AlgebraicGeometry.Scheme.IdealSheafData.iteratedBlowupIsoMul`,
  `AlgebraicGeometry.Scheme.IdealSheafData.iteratedBlowupSymmIso`: product pullback criterion,
  iterated total-transform composition, and canonical product and symmetry isomorphisms.
* `AlgebraicGeometry.isEmpty_iso_blowup_bot_pow_zero_specInt`,
  `AlgebraicGeometry.specIntSpanThreeIdeal`, `AlgebraicGeometry.specIntSpanFourIdeal`,
  `AlgebraicGeometry.specIntSpanSixIdeal`: `d = 0` boundary sharpness and nontrivial arithmetic
  power and product witnesses on `Spec (.of ℤ)`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-! ### 1. Factor invertibility extensions for products and powers of effective Cartier sheaves -/

namespace Scheme.IdealSheafData

section FactorInvertibility

variable {X : Scheme.{u}}

/-- Fintype-indexed specialization of `TauCeti.isEffectiveCartier_prod_iff`. -/
theorem isEffectiveCartier_fintype_prod_iff {ι : Type*} [Fintype ι] (f : ι → X.IdealSheafData) :
    (∏ i, f i).IsEffectiveCartier ↔ ∀ i, (f i).IsEffectiveCartier := by
  simp

/-- List-product specialization of factor invertibility for effective Cartier ideal sheaves. -/
@[simp, grind =]
theorem isEffectiveCartier_list_prod_iff (L : List X.IdealSheafData) :
    L.prod.IsEffectiveCartier ↔ ∀ I ∈ L, I.IsEffectiveCartier := by
  induction L with
  | nil => simp
  | cons I L ih =>
    rw [List.prod_cons, TauCeti.isEffectiveCartier_mul_iff, ih, List.forall_mem_cons]

/-- If a positive power `I ^ d` (`d ≠ 0`) defines an effective Cartier divisor on `X`, then `I`
itself defines an effective Cartier divisor on `X`. -/
theorem IsEffectiveCartier.of_pow {I : X.IdealSheafData} {d : ℕ} (hd : d ≠ 0)
    (h : (I ^ d).IsEffectiveCartier) : I.IsEffectiveCartier :=
  (TauCeti.isEffectiveCartier_pow_iff hd).mp h

end FactorInvertibility

end Scheme.IdealSheafData

/-! ### 2. Veronese power invariance and effective-Cartier twists of blowup centers -/

section VeronesePower

variable {X B T : Scheme.{u}}

/-- Along any morphism `f : T ⟶ X` and for any `d ≠ 0`, `(I ^ d).comap f` is effective Cartier on
`T` if and only if `I.comap f` is effective Cartier on `T`. -/
theorem Scheme.IdealSheafData.isEffectiveCartier_comap_pow_iff (I : X.IdealSheafData) {d : ℕ}
    (hd : d ≠ 0) (f : T ⟶ X) :
    ((I ^ d).comap f).IsEffectiveCartier ↔ (I.comap f).IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.comap_pow, TauCeti.isEffectiveCartier_pow_iff hd]

/-- **Veronese power invariance of blowup centers (Stacks Project Tag `0809`)**: for any scheme `X`,
any quasi-coherent ideal sheaf `I : X.IdealSheafData`, and any `d ≠ 0`, `π : B ⟶ X` satisfies
`IsBlowupAlong (I ^ d) π` if and only if it satisfies `IsBlowupAlong I π`. -/
theorem isBlowupAlong_pow_iff (I : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0) (π : B ⟶ X) :
    IsBlowupAlong (I ^ d) π ↔ IsBlowupAlong I π := by
  rw [isBlowupAlong_iff, isBlowupAlong_iff]
  exact and_congr (I.isEffectiveCartier_comap_pow_iff hd π)
    (forall_congr' fun T ↦ forall_congr' fun f ↦ imp_congr_left
      (I.isEffectiveCartier_comap_pow_iff hd f))

namespace Scheme.IdealSheafData

/-- Canonical `X`-isomorphism `(I ^ d).blowup ≅ I.blowup` for `d ≠ 0` (Stacks Project Tag `0809`).
-/
noncomputable def blowupPowIso (I : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0) :
    (I ^ d).blowup ≅ I.blowup where
  hom := I.blowupLift (I ^ d).blowupToBase
    ((I.isEffectiveCartier_comap_pow_iff hd _).mp (I ^ d).isEffectiveCartier_comap_blowupToBase)
  inv := (I ^ d).blowupLift I.blowupToBase
    ((I.isEffectiveCartier_comap_pow_iff hd _).mpr I.isEffectiveCartier_comap_blowupToBase)
  hom_inv_id := (I ^ d).blowup_hom_ext (by simp) (by
    rw [Category.assoc, blowupLift_blowupToBase, blowupLift_blowupToBase]
    exact (I ^ d).isEffectiveCartier_comap_blowupToBase)
  inv_hom_id := I.blowup_hom_ext (by simp) (by
    rw [Category.assoc, blowupLift_blowupToBase, blowupLift_blowupToBase]
    exact I.isEffectiveCartier_comap_blowupToBase)

/-- Definitional expansion of the forward morphism `(I.blowupPowIso hd).hom`. -/
theorem blowupPowIso_hom_def (I : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0) :
    (I.blowupPowIso hd).hom = I.blowupLift (I ^ d).blowupToBase
      ((I.isEffectiveCartier_comap_pow_iff hd _).mp
        (I ^ d).isEffectiveCartier_comap_blowupToBase) :=
  rfl

/-- Definitional expansion of the inverse morphism `(I.blowupPowIso hd).inv`. -/
theorem blowupPowIso_inv_def (I : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0) :
    (I.blowupPowIso hd).inv = (I ^ d).blowupLift I.blowupToBase
      ((I.isEffectiveCartier_comap_pow_iff hd _).mpr I.isEffectiveCartier_comap_blowupToBase) :=
  rfl

/-- `(I.blowupPowIso hd).hom` commutes with projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem blowupPowIso_hom_blowupToBase (I : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0) :
    (I.blowupPowIso hd).hom ≫ I.blowupToBase = (I ^ d).blowupToBase :=
  I.blowupLift_blowupToBase _ _

/-- `(I.blowupPowIso hd).inv` commutes with projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem blowupPowIso_inv_blowupToBase (I : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0) :
    (I.blowupPowIso hd).inv ≫ (I ^ d).blowupToBase = I.blowupToBase :=
  (I ^ d).blowupLift_blowupToBase _ _

/-- Compatibility of `blowupPowIso.hom` with universal lifts into `(I ^ d).blowup` and
`I.blowup`. -/
@[reassoc (attr := simp), grind =]
theorem blowupLift_blowupPowIso_hom (I : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0) (f : T ⟶ X)
    (hf : ((I ^ d).comap f).IsEffectiveCartier) :
    (I ^ d).blowupLift f hf ≫ (I.blowupPowIso hd).hom =
      I.blowupLift f ((I.isEffectiveCartier_comap_pow_iff hd f).mp hf) :=
  I.eq_blowupLift _ (by simp)

/-- Compatibility of `blowupPowIso.inv` with universal lifts into `I.blowup` and
`(I ^ d).blowup`. -/
@[reassoc (attr := simp), grind =]
theorem blowupLift_blowupPowIso_inv (I : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0) (f : T ⟶ X)
    (hf : (I.comap f).IsEffectiveCartier) :
    I.blowupLift f hf ≫ (I.blowupPowIso hd).inv =
      (I ^ d).blowupLift f ((I.isEffectiveCartier_comap_pow_iff hd f).mpr hf) :=
  (I ^ d).eq_blowupLift _ (by simp)

/-- Uniqueness of the Veronese comparison morphism over `X`. -/
theorem eq_blowupPowIso_hom (I : X.IdealSheafData) {d : ℕ} (hd : d ≠ 0)
    {e : (I ^ d).blowup ⟶ I.blowup} (he : e ≫ I.blowupToBase = (I ^ d).blowupToBase) :
    e = (I.blowupPowIso hd).hom :=
  I.eq_blowupLift _ he

end Scheme.IdealSheafData

end VeronesePower

section CartierTwist

namespace Scheme.IdealSheafData

variable {X B : Scheme.{u}}

/-- If `D : X.IdealSheafData` defines an effective Cartier divisor on `X` and `π : B ⟶ X` is a
blowup along any quasi-coherent ideal sheaf `I`, then `D.comap π` defines an effective Cartier
divisor on `B`. -/
theorem IsEffectiveCartier.comap_of_isBlowupAlong {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π] :
    (D.comap π).IsEffectiveCartier := by
  rw [← IsBlowupAlong.isoBlowup_hom_blowupToBase I π, comap_comp]
  exact (hD.comap_blowupToBase I).comap (IsBlowupAlong.isoBlowup I π).hom

end Scheme.IdealSheafData

section TwistEquivalence

variable {X B : Scheme.{u}}

/-- Twisting a blowup center on the left by an effective Cartier divisor preserves `IsBlowupAlong`.
-/
theorem IsBlowupAlong.mul_left_of_isEffectiveCartier {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π] :
    IsBlowupAlong (D * I) π where
  isEffectiveCartier_comap := by
    rw [Scheme.IdealSheafData.comap_mul, TauCeti.isEffectiveCartier_mul_iff]
    exact ⟨hD.comap_of_isBlowupAlong I π, IsBlowupAlong.isEffectiveCartier_comap (I := I) (π := π)⟩
  existsUnique_lift _ f hf := by
    rw [Scheme.IdealSheafData.comap_mul, TauCeti.isEffectiveCartier_mul_iff] at hf
    exact IsBlowupAlong.existsUnique_lift (I := I) (π := π) f hf.2

/-- **Left effective-Cartier twist invariance of blowups (Stacks Project Tag `080B`)**: when `D`
defines an effective Cartier divisor on `X`, `IsBlowupAlong (D * I) π ↔ IsBlowupAlong I π`. -/
theorem isBlowupAlong_mul_left_iff_of_isEffectiveCartier {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) (π : B ⟶ X) :
    IsBlowupAlong (D * I) π ↔ IsBlowupAlong I π := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsBlowupAlong.mul_left_of_isEffectiveCartier hD I π⟩
  have : IsBlowupAlong (D * I) I.blowupToBase :=
    IsBlowupAlong.mul_left_of_isEffectiveCartier hD I I.blowupToBase
  exact IsBlowupAlong.of_iso_source I
    (IsBlowupAlong.isoOfIsBlowupAlong (D * I) π I.blowupToBase)
    (IsBlowupAlong.isoOfIsBlowupAlong_hom_comp (D * I) π I.blowupToBase)

/-- **Right effective-Cartier twist invariance of blowups (Stacks Project Tag `080B`)**: when `D`
defines an effective Cartier divisor on `X`, `IsBlowupAlong (I * D) π ↔ IsBlowupAlong I π`. -/
theorem isBlowupAlong_mul_right_iff_of_isEffectiveCartier {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) (π : B ⟶ X) :
    IsBlowupAlong (I * D) π ↔ IsBlowupAlong I π := by
  rw [mul_comm I D]
  exact isBlowupAlong_mul_left_iff_of_isEffectiveCartier hD I π

/-- Twisting a blowup center on the right by an effective Cartier divisor preserves
`IsBlowupAlong`. -/
theorem IsBlowupAlong.mul_right_of_isEffectiveCartier {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π] :
    IsBlowupAlong (I * D) π :=
  (isBlowupAlong_mul_right_iff_of_isEffectiveCartier hD I π).mpr ‹_›

namespace Scheme.IdealSheafData

/-- When `D` defines an effective Cartier divisor on `X`, `D.blowupMulSnd I` is an isomorphism. -/
theorem IsEffectiveCartier.isIso_blowupMulSnd {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    (I : X.IdealSheafData) : IsIso (D.blowupMulSnd I) := by
  have : IsBlowupAlong I (D * I).blowupToBase :=
    (isBlowupAlong_mul_left_iff_of_isEffectiveCartier hD I (D * I).blowupToBase).mp inferInstance
  exact IsBlowupAlong.isIso_of_comp_eq I (D.blowupMulSnd_blowupToBase I)

/-- When `D` defines an effective Cartier divisor on `X`, `I.blowupMulFst D` is an isomorphism. -/
theorem IsEffectiveCartier.isIso_blowupMulFst {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    (I : X.IdealSheafData) : IsIso (I.blowupMulFst D) := by
  have : IsBlowupAlong I (I * D).blowupToBase :=
    (isBlowupAlong_mul_right_iff_of_isEffectiveCartier hD I (I * D).blowupToBase).mp inferInstance
  exact IsBlowupAlong.isIso_of_comp_eq I (I.blowupMulFst_blowupToBase D)

/-- Canonical `X`-isomorphism `(D * I).blowup ≅ I.blowup` when `D` defines an effective Cartier
divisor on `X`, with forward morphism `D.blowupMulSnd I`. -/
noncomputable def blowupMulLeftIsoOfIsEffectiveCartier {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) : (D * I).blowup ≅ I.blowup where
  hom := D.blowupMulSnd I
  inv := (D * I).blowupLift I.blowupToBase (by
    rw [comap_mul, TauCeti.isEffectiveCartier_mul_iff]
    exact ⟨hD.comap_blowupToBase I, I.isEffectiveCartier_comap_blowupToBase⟩)
  hom_inv_id := (D * I).blowup_hom_ext (by simp) (by
    rw [Category.assoc, blowupLift_blowupToBase, blowupMulSnd_blowupToBase]
    exact (D * I).isEffectiveCartier_comap_blowupToBase)
  inv_hom_id := I.blowup_hom_ext (by simp) (by
    rw [Category.assoc, blowupMulSnd_blowupToBase, blowupLift_blowupToBase]
    exact I.isEffectiveCartier_comap_blowupToBase)

/-- Definitional expansion of the forward morphism of `blowupMulLeftIsoOfIsEffectiveCartier`. -/
theorem blowupMulLeftIsoOfIsEffectiveCartier_hom_def {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) :
    (blowupMulLeftIsoOfIsEffectiveCartier hD I).hom = D.blowupMulSnd I :=
  rfl

/-- Definitional expansion of the inverse morphism of `blowupMulLeftIsoOfIsEffectiveCartier`. -/
theorem blowupMulLeftIsoOfIsEffectiveCartier_inv_def {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) :
    (blowupMulLeftIsoOfIsEffectiveCartier hD I).inv = (D * I).blowupLift I.blowupToBase (by
      rw [comap_mul, TauCeti.isEffectiveCartier_mul_iff]
      exact ⟨hD.comap_blowupToBase I, I.isEffectiveCartier_comap_blowupToBase⟩) :=
  rfl

/-- The forward morphism of `blowupMulLeftIsoOfIsEffectiveCartier` commutes with projections to
`X`. -/
@[reassoc (attr := simp), grind =]
theorem blowupMulLeftIsoOfIsEffectiveCartier_hom_blowupToBase {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) :
    (blowupMulLeftIsoOfIsEffectiveCartier hD I).hom ≫ I.blowupToBase = (D * I).blowupToBase :=
  D.blowupMulSnd_blowupToBase I

/-- The inverse morphism of `blowupMulLeftIsoOfIsEffectiveCartier` commutes with projections to
`X`. -/
@[reassoc (attr := simp), grind =]
theorem blowupMulLeftIsoOfIsEffectiveCartier_inv_blowupToBase {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) :
    (blowupMulLeftIsoOfIsEffectiveCartier hD I).inv ≫ (D * I).blowupToBase = I.blowupToBase :=
  (D * I).blowupLift_blowupToBase _ _

/-- Canonical `X`-isomorphism `(I * D).blowup ≅ I.blowup` when `D` defines an effective Cartier
divisor on `X`, with forward morphism `I.blowupMulFst D`. -/
noncomputable def blowupMulRightIsoOfIsEffectiveCartier {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) : (I * D).blowup ≅ I.blowup where
  hom := I.blowupMulFst D
  inv := (I * D).blowupLift I.blowupToBase (by
    rw [comap_mul, TauCeti.isEffectiveCartier_mul_iff]
    exact ⟨I.isEffectiveCartier_comap_blowupToBase, hD.comap_blowupToBase I⟩)
  hom_inv_id := (I * D).blowup_hom_ext (by simp) (by
    rw [Category.assoc, blowupLift_blowupToBase, blowupMulFst_blowupToBase]
    exact (I * D).isEffectiveCartier_comap_blowupToBase)
  inv_hom_id := I.blowup_hom_ext (by simp) (by
    rw [Category.assoc, blowupMulFst_blowupToBase, blowupLift_blowupToBase]
    exact I.isEffectiveCartier_comap_blowupToBase)

/-- Definitional expansion of the forward morphism of `blowupMulRightIsoOfIsEffectiveCartier`. -/
theorem blowupMulRightIsoOfIsEffectiveCartier_hom_def {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) :
    (blowupMulRightIsoOfIsEffectiveCartier hD I).hom = I.blowupMulFst D :=
  rfl

/-- Definitional expansion of the inverse morphism of `blowupMulRightIsoOfIsEffectiveCartier`. -/
theorem blowupMulRightIsoOfIsEffectiveCartier_inv_def {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) :
    (blowupMulRightIsoOfIsEffectiveCartier hD I).inv = (I * D).blowupLift I.blowupToBase (by
      rw [comap_mul, TauCeti.isEffectiveCartier_mul_iff]
      exact ⟨I.isEffectiveCartier_comap_blowupToBase, hD.comap_blowupToBase I⟩) :=
  rfl

/-- The forward morphism of `blowupMulRightIsoOfIsEffectiveCartier` commutes with projections to
`X`. -/
@[reassoc (attr := simp), grind =]
theorem blowupMulRightIsoOfIsEffectiveCartier_hom_blowupToBase {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) :
    (blowupMulRightIsoOfIsEffectiveCartier hD I).hom ≫ I.blowupToBase = (I * D).blowupToBase :=
  I.blowupMulFst_blowupToBase D

/-- The inverse morphism of `blowupMulRightIsoOfIsEffectiveCartier` commutes with projections to
`X`. -/
@[reassoc (attr := simp), grind =]
theorem blowupMulRightIsoOfIsEffectiveCartier_inv_blowupToBase {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (I : X.IdealSheafData) :
    (blowupMulRightIsoOfIsEffectiveCartier hD I).inv ≫ (I * D).blowupToBase = I.blowupToBase :=
  (I * D).blowupLift_blowupToBase _ _

end Scheme.IdealSheafData

end TwistEquivalence

end CartierTwist

/-! ### 3. Iterated total-transform blowups and product centers -/

section IteratedProduct

variable {X B B₁ B₂ T : Scheme.{u}}

/-- **Product pullback criterion**: along any morphism `f : T ⟶ X`, `(I * J).comap f` defines an
effective Cartier divisor on `T` if and only if both `I.comap f` and `J.comap f` define effective
Cartier divisors on `T`. -/
@[grind =]
theorem Scheme.IdealSheafData.isEffectiveCartier_comap_mul_iff (I J : X.IdealSheafData)
    (f : T ⟶ X) :
    ((I * J).comap f).IsEffectiveCartier ↔
      (I.comap f).IsEffectiveCartier ∧ (J.comap f).IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.comap_mul, TauCeti.isEffectiveCartier_mul_iff]

/-- Universal factorization into a product-center blowup from effective Cartier pullbacks of both
factors. -/
theorem IsBlowupAlong.existsUnique_lift_of_mul (I J : X.IdealSheafData) (π : B ⟶ X)
    [IsBlowupAlong (I * J) π] (f : T ⟶ X) (hI : (I.comap f).IsEffectiveCartier)
    (hJ : (J.comap f).IsEffectiveCartier) :
    ∃! g : T ⟶ B, g ≫ π = f :=
  IsBlowupAlong.existsUnique_lift (I := I * J) (π := π) f
    ((I.isEffectiveCartier_comap_mul_iff J f).mpr ⟨hI, hJ⟩)

/-- **Iterated total-transform blowups (Stacks Project Tags `080A` and `080C`)**: if `π₁ : B₁ ⟶ X`
is a blowup of `X` along `I` and `π₂ : B₂ ⟶ B₁` is a blowup of `B₁` along the total transform
`J.comap π₁`, then `π₂ ≫ π₁ : B₂ ⟶ X` is a blowup of `X` along `I * J`. -/
theorem IsBlowupAlong.comp_totalTransform {I : X.IdealSheafData} (J : X.IdealSheafData)
    (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ B₁) [IsBlowupAlong I π₁] [IsBlowupAlong (J.comap π₁) π₂] :
    IsBlowupAlong (I * J) (π₂ ≫ π₁) where
  isEffectiveCartier_comap := by
    rw [Scheme.IdealSheafData.isEffectiveCartier_comap_mul_iff,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact ⟨(IsBlowupAlong.isEffectiveCartier_comap (I := I) (π := π₁)).comap_of_isBlowupAlong
        (J.comap π₁) π₂,
      IsBlowupAlong.isEffectiveCartier_comap (I := J.comap π₁) (π := π₂)⟩
  existsUnique_lift T f hf := by
    obtain ⟨hfI, hfJ⟩ := (I.isEffectiveCartier_comap_mul_iff J f).mp hf
    let f₁ : T ⟶ B₁ := IsBlowupAlong.lift I π₁ f hfI
    have hf₁ : f₁ ≫ π₁ = f := IsBlowupAlong.lift_comp I π₁ f hfI
    have hf₁J : ((J.comap π₁).comap f₁).IsEffectiveCartier := by
      rwa [← Scheme.IdealSheafData.comap_comp, hf₁]
    refine ⟨IsBlowupAlong.lift (J.comap π₁) π₂ f₁ hf₁J, ?_, fun h hh ↦ ?_⟩
    · dsimp only
      rw [← Category.assoc, IsBlowupAlong.lift_comp, hf₁]
    · exact IsBlowupAlong.eq_lift (I := J.comap π₁) (π := π₂) hf₁J
        (IsBlowupAlong.eq_lift (I := I) (π := π₁) hfI (by rwa [Category.assoc]))

namespace Scheme.IdealSheafData

/-- `(J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase` is canonically a blowup of `X` along
`I * J`. -/
instance instIsBlowupAlongIteratedBlowupToBase (I J : X.IdealSheafData) :
    IsBlowupAlong (I * J) ((J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase) :=
  IsBlowupAlong.comp_totalTransform J I.blowupToBase (J.comap I.blowupToBase).blowupToBase

/-- Canonical isomorphism `(J.comap I.blowupToBase).blowup ≅ (I * J).blowup` commuting over both
`I.blowup` and `X`. -/
noncomputable def iteratedBlowupIsoMul (I J : X.IdealSheafData) :
    (J.comap I.blowupToBase).blowup ≅ (I * J).blowup :=
  IsBlowupAlong.isoBlowup (I * J) ((J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase)

/-- Definitional expansion of `iteratedBlowupIsoMul`. -/
theorem iteratedBlowupIsoMul_def (I J : X.IdealSheafData) :
    I.iteratedBlowupIsoMul J =
      IsBlowupAlong.isoBlowup (I * J) ((J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase) :=
  rfl

/-- `iteratedBlowupIsoMul.hom` commutes with projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem iteratedBlowupIsoMul_hom_blowupToBase (I J : X.IdealSheafData) :
    (I.iteratedBlowupIsoMul J).hom ≫ (I * J).blowupToBase =
      (J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase :=
  IsBlowupAlong.isoBlowup_hom_blowupToBase (I * J) _

/-- `iteratedBlowupIsoMul.hom` commutes with projections to `I.blowup` via `I.blowupMulFst J`. -/
@[reassoc (attr := simp), grind =]
theorem iteratedBlowupIsoMul_hom_blowupMulFst (I J : X.IdealSheafData) :
    (I.iteratedBlowupIsoMul J).hom ≫ I.blowupMulFst J = (J.comap I.blowupToBase).blowupToBase := by
  refine I.blowup_hom_ext ?_ ?_
  · rw [Category.assoc, blowupMulFst_blowupToBase, iteratedBlowupIsoMul_hom_blowupToBase]
  · rw [Category.assoc, blowupMulFst_blowupToBase, iteratedBlowupIsoMul_hom_blowupToBase,
      comap_comp]
    exact I.isEffectiveCartier_comap_blowupToBase.comap_blowupToBase _

/-- `iteratedBlowupIsoMul.inv` identifies `(J.comap I.blowupToBase).blowupToBase` with
`I.blowupMulFst J`. -/
@[reassoc (attr := simp), grind =]
theorem iteratedBlowupIsoMul_inv_blowupToBase (I J : X.IdealSheafData) :
    (I.iteratedBlowupIsoMul J).inv ≫ (J.comap I.blowupToBase).blowupToBase =
      I.blowupMulFst J :=
  (Iso.inv_comp_eq _).mpr (I.iteratedBlowupIsoMul_hom_blowupMulFst J).symm

/-- Canonical commutativity `X`-isomorphism `(I * J).blowup ≅ (J * I).blowup`. -/
noncomputable def blowupMulCommIso (I J : X.IdealSheafData) :
    (I * J).blowup ≅ (J * I).blowup :=
  have : IsBlowupAlong (I * J) (J * I).blowupToBase := IsBlowupAlong.of_eq (mul_comm J I) rfl
  IsBlowupAlong.isoOfIsBlowupAlong (I * J) (I * J).blowupToBase (J * I).blowupToBase

/-- Definitional expansion of `blowupMulCommIso`. -/
theorem blowupMulCommIso_def (I J : X.IdealSheafData) :
    I.blowupMulCommIso J =
      @IsBlowupAlong.isoOfIsBlowupAlong _ _ _ (I * J) (I * J).blowupToBase (J * I).blowupToBase
        inferInstance (IsBlowupAlong.of_eq (mul_comm J I) rfl) :=
  rfl

/-- `(I.blowupMulCommIso J).hom` commutes with projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem blowupMulCommIso_hom_blowupToBase (I J : X.IdealSheafData) :
    (I.blowupMulCommIso J).hom ≫ (J * I).blowupToBase = (I * J).blowupToBase := by
  have : IsBlowupAlong (I * J) (J * I).blowupToBase := IsBlowupAlong.of_eq (mul_comm J I) rfl
  exact IsBlowupAlong.isoOfIsBlowupAlong_hom_comp (I * J) (I * J).blowupToBase (J * I).blowupToBase

/-- `(I.blowupMulCommIso J).inv` commutes with projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem blowupMulCommIso_inv_blowupToBase (I J : X.IdealSheafData) :
    (I.blowupMulCommIso J).inv ≫ (I * J).blowupToBase = (J * I).blowupToBase := by
  have : IsBlowupAlong (I * J) (J * I).blowupToBase := IsBlowupAlong.of_eq (mul_comm J I) rfl
  exact IsBlowupAlong.isoOfIsBlowupAlong_inv_comp (I * J) (I * J).blowupToBase (J * I).blowupToBase

/-- **Symmetry `X`-isomorphism of iterated total-transform blowups**: blowing up `I` and then the
total transform of `J` is canonically `X`-isomorphic to blowing up `J` and then the total transform
of `I`. -/
noncomputable def iteratedBlowupSymmIso (I J : X.IdealSheafData) :
    (J.comap I.blowupToBase).blowup ≅ (I.comap J.blowupToBase).blowup :=
  have : IsBlowupAlong (I * J) ((I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase) :=
    IsBlowupAlong.of_eq (mul_comm J I) rfl
  IsBlowupAlong.isoOfIsBlowupAlong (I * J)
    ((J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase)
    ((I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase)

/-- Definitional expansion of `iteratedBlowupSymmIso`. -/
theorem iteratedBlowupSymmIso_def (I J : X.IdealSheafData) :
    I.iteratedBlowupSymmIso J =
      @IsBlowupAlong.isoOfIsBlowupAlong _ _ _ (I * J)
        ((J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase)
        ((I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase)
        inferInstance (IsBlowupAlong.of_eq (mul_comm J I) rfl) :=
  rfl

/-- `iteratedBlowupSymmIso.hom` commutes with the composite blowup projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem iteratedBlowupSymmIso_hom_comp_blowupToBase (I J : X.IdealSheafData) :
    (I.iteratedBlowupSymmIso J).hom ≫ (I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase =
      (J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase := by
  have : IsBlowupAlong (I * J) ((I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase) :=
    IsBlowupAlong.of_eq (mul_comm J I) rfl
  exact IsBlowupAlong.isoOfIsBlowupAlong_hom_comp (I * J)
    ((J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase)
    ((I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase)

/-- `iteratedBlowupSymmIso.inv` commutes with the composite blowup projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem iteratedBlowupSymmIso_inv_comp_blowupToBase (I J : X.IdealSheafData) :
    (I.iteratedBlowupSymmIso J).inv ≫ (J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase =
      (I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase := by
  have : IsBlowupAlong (I * J) ((I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase) :=
    IsBlowupAlong.of_eq (mul_comm J I) rfl
  exact IsBlowupAlong.isoOfIsBlowupAlong_inv_comp (I * J)
    ((J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase)
    ((I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase)

/-- Reversing `I.iteratedBlowupSymmIso J` yields `J.iteratedBlowupSymmIso I`. -/
@[simp, grind =]
theorem iteratedBlowupSymmIso_symm (I J : X.IdealSheafData) :
    (I.iteratedBlowupSymmIso J).symm = J.iteratedBlowupSymmIso I := by
  have : IsBlowupAlong (J * I) ((J.comap I.blowupToBase).blowupToBase ≫ I.blowupToBase) :=
    IsBlowupAlong.of_eq (mul_comm I J) rfl
  ext1
  exact IsBlowupAlong.eq_isoOfIsBlowupAlong_hom (J * I)
    (I.iteratedBlowupSymmIso_inv_comp_blowupToBase J)

/-- `iteratedBlowupSymmIso` factors through `(I * J).blowup` and `(J * I).blowup`. -/
theorem iteratedBlowupIsoMul_trans_symm (I J : X.IdealSheafData) :
    I.iteratedBlowupIsoMul J ≪≫ I.blowupMulCommIso J ≪≫ (J.iteratedBlowupIsoMul I).symm =
      I.iteratedBlowupSymmIso J := by
  have : IsBlowupAlong (I * J) ((I.comap J.blowupToBase).blowupToBase ≫ J.blowupToBase) :=
    IsBlowupAlong.of_eq (mul_comm J I) rfl
  ext1
  exact IsBlowupAlong.eq_isoOfIsBlowupAlong_hom (I * J) (by simp)

end Scheme.IdealSheafData

end IteratedProduct

/-! ### 4. Power-zero boundary sharpness and arithmetic center-algebra witnesses on `Spec ℤ` -/

section ArithmeticWitnesses

/-- On `Spec (.of ℤ)`, `⊥ ^ 0 = ⊤` has `𝟙 (Spec (.of ℤ))` as a blowup, contrasting with
`¬ IsBlowupAlong ⊥ (𝟙 (Spec (.of ℤ)))`. -/
theorem isBlowupAlong_bot_pow_zero_id_specInt :
    IsBlowupAlong ((⊥ : (Spec (.of ℤ)).IdealSheafData) ^ 0) (𝟙 (Spec (.of ℤ))) := by
  rw [pow_zero, Scheme.IdealSheafData.one_eq_top]
  infer_instance

/-- On `Spec (.of ℤ)`, the blowup projection along `⊥ ^ 0 = ⊤` is an isomorphism. -/
theorem isIso_blowupToBase_bot_pow_zero_specInt :
    IsIso (((⊥ : (Spec (.of ℤ)).IdealSheafData) ^ 0).blowupToBase) := by
  rw [Scheme.IdealSheafData.isIso_blowupToBase_iff, pow_zero, Scheme.IdealSheafData.one_eq_top]
  exact Scheme.IdealSheafData.isEffectiveCartier_top _

/-- Canonical `X`-isomorphism `((⊥ : (Spec (.of ℤ)).IdealSheafData) ^ 0).blowup ≅ Spec (.of ℤ)`. -/
noncomputable def blowupBotPowZeroIsoSpecInt :
    ((⊥ : (Spec (.of ℤ)).IdealSheafData) ^ 0).blowup ≅ Spec (.of ℤ) :=
  have := isIso_blowupToBase_bot_pow_zero_specInt
  asIso (((⊥ : (Spec (.of ℤ)).IdealSheafData) ^ 0).blowupToBase)

/-- The forward morphism of `blowupBotPowZeroIsoSpecInt` is the canonical blowup projection. -/
@[simp, grind =]
theorem blowupBotPowZeroIsoSpecInt_hom :
    blowupBotPowZeroIsoSpecInt.hom = ((⊥ : (Spec (.of ℤ)).IdealSheafData) ^ 0).blowupToBase :=
  rfl

/-- Composing `blowupBotPowZeroIsoSpecInt.inv` with the blowup projection yields
`𝟙 (Spec (.of ℤ))`. -/
@[reassoc (attr := simp), grind =]
theorem blowupBotPowZeroIsoSpecInt_inv_blowupToBase :
    blowupBotPowZeroIsoSpecInt.inv ≫ ((⊥ : (Spec (.of ℤ)).IdealSheafData) ^ 0).blowupToBase =
      𝟙 (Spec (.of ℤ)) :=
  blowupBotPowZeroIsoSpecInt.inv_hom_id

/-- The blowup of `Spec (.of ℤ)` along `⊥ ^ 0` is nonempty. -/
theorem nonempty_blowup_bot_pow_zero_specInt :
    Nonempty (((⊥ : (Spec (.of ℤ)).IdealSheafData) ^ 0).blowup) :=
  ⟨blowupBotPowZeroIsoSpecInt.inv ⟨⊥, Ideal.isPrime_bot⟩⟩

/-- The blowup of `Spec (.of ℤ)` along `⊥` is not nonempty. -/
theorem not_nonempty_blowup_bot_specInt :
    ¬ Nonempty ((⊥ : (Spec (.of ℤ)).IdealSheafData).blowup) :=
  not_nonempty_iff.mpr isEmpty_blowup_bot_specInt

/-- **Sharpness of `d ≠ 0` in Veronese blowup invariance**: on `Spec (.of ℤ)`, `(⊥ ^ 0).blowup` and
`⊥.blowup` admit no scheme isomorphism. -/
theorem isEmpty_iso_blowup_bot_pow_zero_specInt :
    IsEmpty ((((⊥ : (Spec (.of ℤ)).IdealSheafData) ^ 0).blowup) ≅
      (⊥ : (Spec (.of ℤ)).IdealSheafData).blowup) :=
  ⟨fun e ↦
    let ⟨x⟩ := nonempty_blowup_bot_pow_zero_specInt
    isEmpty_blowup_bot_specInt.false (e.hom x)⟩

private lemma ofIdealTop_span_int_le_iff (m n : ℤ) :
    Scheme.IdealSheafData.ofIdealTop ((Ideal.span {m}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) ≤
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span {n}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) ↔
      n ∣ m := by
  rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, map_le_map_iff, Ideal.map_le_iff_le_comap,
    Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℤ)).inv),
    Ideal.span_singleton_le_span_singleton]

private lemma ofIdealTop_span_int_ne_top {n : ℤ} (hn : ¬ (n ∣ 1)) :
    Scheme.IdealSheafData.ofIdealTop ((Ideal.span {n}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) ≠
      ⊤ := fun h ↦ by
  have hle : (⊤ : (Spec (.of ℤ)).IdealSheafData) ≤
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span {n}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) :=
    h.symm.le
  have htop : (⊤ : (Spec (.of ℤ)).IdealSheafData) =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {(1 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) := by
    rw [Ideal.span_singleton_one, Ideal.map_top, ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      map_top]
  rw [htop, ofIdealTop_span_int_le_iff] at hle
  exact hn hle

private lemma isEffectiveCartier_ofIdealTop_span_int {n : ℤ} (hn : n ≠ 0) :
    (Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span {n}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).IsEffectiveCartier := by
  rw [Ideal.map_span, Set.image_singleton]
  have h := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop (𝟙 (Spec (.of ℤ)))
    (Scheme.isSMulRegular_ΓSpecIso_inv (mul_right_injective₀ hn))
  rwa [Scheme.Hom.id_appTop] at h

private lemma isIntegral_blowup_of_isEffectiveCartier_specInt
    {I : (Spec (.of ℤ)).IdealSheafData} (hI : I.IsEffectiveCartier) : IsIntegral I.blowup :=
  I.isIntegral_blowup fun hbot ↦
    Scheme.IdealSheafData.not_isEffectiveCartier_bot_specInt (hbot ▸ hI)

private lemma nontrivial_blowup_of_isEffectiveCartier_specInt
    {I : (Spec (.of ℤ)).IdealSheafData} (hI : I.IsEffectiveCartier) : Nontrivial I.blowup := by
  have : IsIso I.blowupToBase := I.isIso_blowupToBase_iff.mpr hI
  let e : Spec (.of ℤ) ≅ I.blowup := (asIso I.blowupToBase).symm
  obtain ⟨y₁, y₂, hy⟩ := nontrivial_blowup_specIntSpanTwoIdeal
  refine ⟨e.hom (specIntSpanTwoIdeal.blowupToBase y₁),
    e.hom (specIntSpanTwoIdeal.blowupToBase y₂), fun h ↦ hy ?_⟩
  have : IsIso specIntSpanTwoIdeal.blowupToBase := isIso_blowupToBase_specIntSpanTwoIdeal
  have h1 : (e.hom ≫ e.inv) (specIntSpanTwoIdeal.blowupToBase y₁) =
      specIntSpanTwoIdeal.blowupToBase y₁ := by rw [e.hom_inv_id]; rfl
  have h2 : (e.hom ≫ e.inv) (specIntSpanTwoIdeal.blowupToBase y₂) =
      specIntSpanTwoIdeal.blowupToBase y₂ := by rw [e.hom_inv_id]; rfl
  exact (ConcreteCategory.bijective_of_isIso
    (Scheme.forgetToTop.map specIntSpanTwoIdeal.blowupToBase)).1
    (h1.symm.trans ((congrArg e.inv h).trans h2))

/-- The principal quasi-coherent ideal sheaf on `Spec (.of ℤ)` generated by `(3 : ℤ)`. -/
noncomputable def specIntSpanThreeIdeal : (Spec (.of ℤ)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((Ideal.span {(3 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)

/-- Definitional expansion of `specIntSpanThreeIdeal`. -/
theorem specIntSpanThreeIdeal_def :
    specIntSpanThreeIdeal =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {(3 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) :=
  rfl

/-- The principal quasi-coherent ideal sheaf on `Spec (.of ℤ)` generated by `(4 : ℤ)`. -/
noncomputable def specIntSpanFourIdeal : (Spec (.of ℤ)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((Ideal.span {(4 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)

/-- Definitional expansion of `specIntSpanFourIdeal`. -/
theorem specIntSpanFourIdeal_def :
    specIntSpanFourIdeal =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {(4 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) :=
  rfl

/-- The principal quasi-coherent ideal sheaf on `Spec (.of ℤ)` generated by `(6 : ℤ)`. -/
noncomputable def specIntSpanSixIdeal : (Spec (.of ℤ)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((Ideal.span {(6 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)

/-- Definitional expansion of `specIntSpanSixIdeal`. -/
theorem specIntSpanSixIdeal_def :
    specIntSpanSixIdeal =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {(6 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) :=
  rfl

/-- The principal ideal sheaf `(2)` on `Spec (.of ℤ)` is proper (`≠ ⊤`). -/
theorem specIntSpanTwoIdeal_ne_top : specIntSpanTwoIdeal ≠ ⊤ :=
  specIntSpanTwoIdeal_def ▸ ofIdealTop_span_int_ne_top (by decide)

/-- The principal ideal sheaf `(3)` on `Spec (.of ℤ)` is proper (`≠ ⊤`). -/
theorem specIntSpanThreeIdeal_ne_top : specIntSpanThreeIdeal ≠ ⊤ :=
  specIntSpanThreeIdeal_def ▸ ofIdealTop_span_int_ne_top (by decide)

/-- The principal ideal sheaves `(2)` and `(3)` on `Spec (.of ℤ)` are distinct. -/
theorem specIntSpanTwoIdeal_ne_specIntSpanThreeIdeal :
    specIntSpanTwoIdeal ≠ specIntSpanThreeIdeal := fun h ↦ by
  have hle : specIntSpanTwoIdeal ≤ specIntSpanThreeIdeal := h.le
  rw [specIntSpanTwoIdeal_def, specIntSpanThreeIdeal_def, ofIdealTop_span_int_le_iff] at hle
  exact (by decide : ¬ ((3 : ℤ) ∣ 2)) hle

/-- On `Spec (.of ℤ)`, the square `(2) ^ 2` equals `(4)`. -/
theorem specIntSpanTwoIdeal_sq : specIntSpanTwoIdeal ^ 2 = specIntSpanFourIdeal := by
  rw [specIntSpanTwoIdeal_def, specIntSpanFourIdeal_def, ← Scheme.IdealSheafData.ofIdealTop_pow,
    ← Ideal.map_pow, Ideal.span_singleton_pow]
  norm_num

/-- On `Spec (.of ℤ)`, `(4) = (2) ^ 2` is strictly contained in `(2)`. -/
theorem specIntSpanFourIdeal_lt_specIntSpanTwoIdeal :
    specIntSpanFourIdeal < specIntSpanTwoIdeal := by
  rw [specIntSpanFourIdeal_def, specIntSpanTwoIdeal_def]
  exact lt_of_le_of_ne ((ofIdealTop_span_int_le_iff 4 2).mpr (by decide)) fun h ↦
    (by decide : ¬ ((4 : ℤ) ∣ 2)) ((ofIdealTop_span_int_le_iff 2 4).mp h.symm.le)

/-- On `Spec (.of ℤ)`, the product `(2) * (3)` equals `(6)`. -/
theorem specIntSpanTwoIdeal_mul_specIntSpanThreeIdeal :
    specIntSpanTwoIdeal * specIntSpanThreeIdeal = specIntSpanSixIdeal := by
  rw [specIntSpanTwoIdeal_def, specIntSpanThreeIdeal_def, specIntSpanSixIdeal_def,
    ← Scheme.IdealSheafData.ofIdealTop_mul, ← Ideal.map_mul,
    Ideal.span_singleton_mul_span_singleton]
  norm_num

/-- On `Spec (.of ℤ)`, `(3)` defines an effective Cartier divisor. -/
theorem isEffectiveCartier_specIntSpanThreeIdeal : specIntSpanThreeIdeal.IsEffectiveCartier :=
  specIntSpanThreeIdeal_def ▸ isEffectiveCartier_ofIdealTop_span_int (by decide)

/-- On `Spec (.of ℤ)`, `(4)` defines an effective Cartier divisor. -/
theorem isEffectiveCartier_specIntSpanFourIdeal : specIntSpanFourIdeal.IsEffectiveCartier := by
  rw [← specIntSpanTwoIdeal_sq]
  exact (TauCeti.isEffectiveCartier_pow_iff (by decide)).mpr
    isEffectiveCartier_specIntSpanTwoIdeal

/-- On `Spec (.of ℤ)`, `(6)` defines an effective Cartier divisor. -/
theorem isEffectiveCartier_specIntSpanSixIdeal : specIntSpanSixIdeal.IsEffectiveCartier := by
  rw [← specIntSpanTwoIdeal_mul_specIntSpanThreeIdeal, TauCeti.isEffectiveCartier_mul_iff]
  exact ⟨isEffectiveCartier_specIntSpanTwoIdeal, isEffectiveCartier_specIntSpanThreeIdeal⟩

/-- The blowup of `Spec (.of ℤ)` along `(3)` is an integral scheme. -/
theorem isIntegral_blowup_specIntSpanThreeIdeal : IsIntegral specIntSpanThreeIdeal.blowup :=
  isIntegral_blowup_of_isEffectiveCartier_specInt isEffectiveCartier_specIntSpanThreeIdeal

/-- The blowup of `Spec (.of ℤ)` along `(3)` is nontrivial. -/
theorem nontrivial_blowup_specIntSpanThreeIdeal : Nontrivial specIntSpanThreeIdeal.blowup :=
  nontrivial_blowup_of_isEffectiveCartier_specInt isEffectiveCartier_specIntSpanThreeIdeal

/-- The blowup of `Spec (.of ℤ)` along `(4)` is an integral scheme. -/
theorem isIntegral_blowup_specIntSpanFourIdeal : IsIntegral specIntSpanFourIdeal.blowup :=
  isIntegral_blowup_of_isEffectiveCartier_specInt isEffectiveCartier_specIntSpanFourIdeal

/-- The blowup of `Spec (.of ℤ)` along `(4)` is nontrivial. -/
theorem nontrivial_blowup_specIntSpanFourIdeal : Nontrivial specIntSpanFourIdeal.blowup :=
  nontrivial_blowup_of_isEffectiveCartier_specInt isEffectiveCartier_specIntSpanFourIdeal

/-- The blowup of `Spec (.of ℤ)` along `(4)` is nonempty. -/
theorem nonempty_blowup_specIntSpanFourIdeal : Nonempty specIntSpanFourIdeal.blowup :=
  have := nontrivial_blowup_specIntSpanFourIdeal; inferInstance

/-- The blowup of `Spec (.of ℤ)` along `(6)` is an integral scheme. -/
theorem isIntegral_blowup_specIntSpanSixIdeal : IsIntegral specIntSpanSixIdeal.blowup :=
  isIntegral_blowup_of_isEffectiveCartier_specInt isEffectiveCartier_specIntSpanSixIdeal

/-- The blowup of `Spec (.of ℤ)` along `(6)` is nontrivial. -/
theorem nontrivial_blowup_specIntSpanSixIdeal : Nontrivial specIntSpanSixIdeal.blowup :=
  nontrivial_blowup_of_isEffectiveCartier_specInt isEffectiveCartier_specIntSpanSixIdeal

/-- The blowup of `Spec (.of ℤ)` along `(6)` is nonempty. -/
theorem nonempty_blowup_specIntSpanSixIdeal : Nonempty specIntSpanSixIdeal.blowup :=
  have := nontrivial_blowup_specIntSpanSixIdeal; inferInstance

/-- Canonical `X`-isomorphism `specIntSpanTwoIdeal.blowup ≅ Spec (.of ℤ)`. -/
noncomputable def blowupSpecIntSpanTwoIso : specIntSpanTwoIdeal.blowup ≅ Spec (.of ℤ) :=
  @asIso _ _ _ _ specIntSpanTwoIdeal.blowupToBase isIso_blowupToBase_specIntSpanTwoIdeal

/-- The forward morphism of `blowupSpecIntSpanTwoIso` is `specIntSpanTwoIdeal.blowupToBase`. -/
@[simp, grind =]
theorem blowupSpecIntSpanTwoIso_hom :
    blowupSpecIntSpanTwoIso.hom = specIntSpanTwoIdeal.blowupToBase := rfl

/-- Canonical `X`-isomorphism `specIntSpanThreeIdeal.blowup ≅ Spec (.of ℤ)`. -/
noncomputable def blowupSpecIntSpanThreeIso : specIntSpanThreeIdeal.blowup ≅ Spec (.of ℤ) :=
  @asIso _ _ _ _ specIntSpanThreeIdeal.blowupToBase
    (specIntSpanThreeIdeal.isIso_blowupToBase_iff.mpr isEffectiveCartier_specIntSpanThreeIdeal)

/-- The forward morphism of `blowupSpecIntSpanThreeIso` is
`specIntSpanThreeIdeal.blowupToBase`. -/
@[simp, grind =]
theorem blowupSpecIntSpanThreeIso_hom :
    blowupSpecIntSpanThreeIso.hom = specIntSpanThreeIdeal.blowupToBase := rfl

/-- Canonical `X`-isomorphism `specIntSpanFourIdeal.blowup ≅ Spec (.of ℤ)`. -/
noncomputable def blowupSpecIntSpanFourIso : specIntSpanFourIdeal.blowup ≅ Spec (.of ℤ) :=
  @asIso _ _ _ _ specIntSpanFourIdeal.blowupToBase
    (specIntSpanFourIdeal.isIso_blowupToBase_iff.mpr isEffectiveCartier_specIntSpanFourIdeal)

/-- The forward morphism of `blowupSpecIntSpanFourIso` is
`specIntSpanFourIdeal.blowupToBase`. -/
@[simp, grind =]
theorem blowupSpecIntSpanFourIso_hom :
    blowupSpecIntSpanFourIso.hom = specIntSpanFourIdeal.blowupToBase := rfl

/-- Canonical `X`-isomorphism `specIntSpanSixIdeal.blowup ≅ Spec (.of ℤ)`. -/
noncomputable def blowupSpecIntSpanSixIso : specIntSpanSixIdeal.blowup ≅ Spec (.of ℤ) :=
  @asIso _ _ _ _ specIntSpanSixIdeal.blowupToBase
    (specIntSpanSixIdeal.isIso_blowupToBase_iff.mpr isEffectiveCartier_specIntSpanSixIdeal)

/-- The forward morphism of `blowupSpecIntSpanSixIso` is `specIntSpanSixIdeal.blowupToBase`. -/
@[simp, grind =]
theorem blowupSpecIntSpanSixIso_hom :
    blowupSpecIntSpanSixIso.hom = specIntSpanSixIdeal.blowupToBase := rfl

end ArithmeticWitnesses

end AlgebraicGeometry
