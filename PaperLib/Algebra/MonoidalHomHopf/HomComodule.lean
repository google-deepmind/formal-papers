module

public import PaperLib.Algebra.MonoidalHomHopf.Hopf

/-!
# Monoidal Hom-Comodules, Hom-Comodule Algebras, and Coinvariants

Theory of left and right Hom-comodules over a monoidal Hom-coalgebra, Hom-colinear maps,
quotient Hom-comodules, left and right Hom-comodule algebras over a monoidal Hom-bialgebra, and
their Hom-submodules of coinvariants over a commutative ring `R`, following Caenepeel–Goyvaerts
("Monoidal Hom-Hopf algebras", 2011):

1. **Left and right Hom-comodules (`HomLeftComodule`, `HomRightComodule`)**: Hom-modules `(M, α)`
   equipped with Hom-linear coactions `coactLeft : M →ₗ[R] C ⊗[R] M` (resp.
   `coactRight : M →ₗ[R] M ⊗[R] C`) satisfying shifted Hom-coassociativity and shifted
   Hom-counitality, together with their categorical forms formulated via `MonoidalHom.assoc`,
   `HomModule.lid`, and `HomModule.rid`.
2. **Hom-colinear maps, self-comodules, and quotient Hom-comodules (`IsHomLeftColinear`,
   `IsHomRightColinear`, `IsHomLeftSubcomodule`, `IsHomRightSubcomodule`)**: morphisms of
   Hom-comodules, regular self-comodule structures on `C`, kernel-form Hom-subcomodules valid
   without flatness assumptions on `C`, and induced quotient Hom-comodules `M ⧸ p`.
3. **Hom-comodule algebras and coinvariants (`LeftHomComoduleAlgebra`, `RightHomComoduleAlgebra`,
   `leftCoinvariants`, `rightCoinvariants`)**: monoid objects in the categories of left and right
   `H`-Hom-comodules over a monoidal Hom-bialgebra `H`, the Hom-submodules of coinvariants
   `{m : M | coactLeft m = one ⊗ₜ twistInv m}` and `{m : M | coactRight m = twistInv m ⊗ₜ one}`,
   their multiplicative closure on Hom-comodule algebras, and identification of the coinvariants
   of `H` itself with `R · one`.

## Main declarations

- `MonoidalHom.HomLeftComodule`, `MonoidalHom.coactLeft`, `MonoidalHom.isHomMap_coactLeft`,
  `MonoidalHom.hom_coassoc_left_assoc`, `MonoidalHom.lid_counit_coactLeft`.
- `MonoidalHom.HomRightComodule`, `MonoidalHom.coactRight`, `MonoidalHom.isHomMap_coactRight`,
  `MonoidalHom.hom_coassoc_right_assoc`, `MonoidalHom.rid_coactRight_counit`.
- `MonoidalHom.IsHomLeftColinear`, `MonoidalHom.IsHomRightColinear`,
  `MonoidalHom.instHomLeftComoduleSelf`, `MonoidalHom.instHomRightComoduleSelf`,
  `MonoidalHom.IsHomLeftSubcomodule`, `MonoidalHom.IsHomRightSubcomodule`,
  `MonoidalHom.instHomLeftComoduleQuotient`, `MonoidalHom.instHomRightComoduleQuotient`.
- `MonoidalHom.LeftHomComoduleAlgebra`, `MonoidalHom.RightHomComoduleAlgebra`,
  `MonoidalHom.instLeftHomComoduleAlgebraSelf`, `MonoidalHom.instRightHomComoduleAlgebraSelf`.
- `MonoidalHom.leftCoinvariants`, `MonoidalHom.rightCoinvariants`,
  `MonoidalHom.instIsHomSubmoduleLeftCoinvariants`,
  `MonoidalHom.instIsHomSubmoduleRightCoinvariants`,
  `MonoidalHom.one_mem_leftCoinvariants`, `MonoidalHom.hmul_mem_leftCoinvariants`,
  `MonoidalHom.one_mem_rightCoinvariants`, `MonoidalHom.hmul_mem_rightCoinvariants`,
  `MonoidalHom.leftCoinvariants_self_eq_span_one`,
  `MonoidalHom.rightCoinvariants_self_eq_span_one`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Left Hom-comodules -/

/-- A left Hom-comodule over a monoidal Hom-coalgebra `(C, γ)` is a Hom-module `(M, α)` equipped
with a Hom-linear left coaction `coactLeft : M →ₗ[R] C ⊗[R] M` satisfying shifted left
Hom-coassociativity and shifted left Hom-counitality. -/
class HomLeftComodule (R C M : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [MonoidalHomCoalgebra R C] [AddCommGroup M] [Module R M] extends HomModule R M where
  /-- The left Hom-coaction `M →ₗ[R] C ⊗[R] M`. -/
  coactLeft : M →ₗ[R] C ⊗[R] M
  /-- Compatibility of `coactLeft` with `twist`. -/
  coactLeft_twist :
    coactLeft.comp (HomModule.twist (R := R) (M := M)).toLinearMap =
      (TensorProduct.map (HomModule.twist (R := R) (M := C)).toLinearMap
        (HomModule.twist (R := R) (M := M)).toLinearMap).comp coactLeft
  /-- Shifted left Hom-coassociativity:
  `(twistInv ⊗ coactLeft) ∘ coactLeft = assoc ∘ (comul ⊗ twistInv) ∘ coactLeft`. -/
  hom_coassoc_left :
    (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap coactLeft).comp coactLeft =
      (TensorProduct.assoc R C C M).toLinearMap.comp
        ((TensorProduct.map (comul (R := R) (C := C))
          (twistInv (R := R) (M := M)).toLinearMap).comp coactLeft)
  /-- Shifted left Hom-counitality: `(counit ⊗ id) ∘ coactLeft = twistInv`. -/
  counit_coactLeft :
    (TensorProduct.lid R M).toLinearMap.comp
        ((TensorProduct.map (counit (R := R) (C := C))
          (LinearMap.id (R := R) (M := M))).comp coactLeft) =
      (twistInv (R := R) (M := M)).toLinearMap

export HomLeftComodule (coactLeft)

section HomLeftComoduleBasic

variable {R C M : Type*} [CommRing R] [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
  [AddCommGroup M] [Module R M] [HomLeftComodule R C M]

/-- The left Hom-coaction `coactLeft` is a Hom-linear map. -/
theorem isHomMap_coactLeft : IsHomMap (coactLeft (R := R) (C := C) (M := M)) :=
  HomLeftComodule.coactLeft_twist

/-- `coactLeft` commutes with `twistInv`. -/
theorem coactLeft_twistInv :
    (coactLeft (R := R) (C := C) (M := M)).comp (twistInv (R := R) (M := M)).toLinearMap =
      (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap
        (twistInv (R := R) (M := M)).toLinearMap).comp
        (coactLeft (R := R) (C := C) (M := M)) :=
  isHomMap_twistInv isHomMap_coactLeft

/-- Applying `coactLeft` commutes with `twist`. -/
@[simp]
theorem coactLeft_twist_apply (m : M) :
    coactLeft (R := R) (C := C) (twist (R := R) m) =
      twist (R := R) (coactLeft (R := R) (C := C) m) :=
  (isHomMap_coactLeft (R := R) (C := C) (M := M)).map_twist m

/-- Applying `coactLeft` commutes with `twistInv`. -/
@[simp]
theorem coactLeft_twistInv_apply (m : M) :
    coactLeft (R := R) (C := C) (twistInv (R := R) m) =
      twistInv (R := R) (coactLeft (R := R) (C := C) m) :=
  (isHomMap_coactLeft (R := R) (C := C) (M := M)).map_twistInv m

/-- Elementwise shifted left Hom-coassociativity. -/
theorem hom_coassoc_left_apply (m : M) :
    (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap
        (coactLeft (R := R) (C := C)))
      (coactLeft (R := R) (C := C) m) =
      (TensorProduct.assoc R C C M).toLinearMap
        ((TensorProduct.map (comul (R := R) (C := C))
            (twistInv (R := R) (M := M)).toLinearMap)
          (coactLeft (R := R) (C := C) m)) :=
  DFunLike.congr_fun (HomLeftComodule.hom_coassoc_left (R := R) (C := C) (M := M)) m

/-- Categorical left Hom-coassociativity using the monoidal associator `MonoidalHom.assoc`:
`(id ⊗ coactLeft) ∘ coactLeft = MonoidalHom.assoc ∘ (comul ⊗ id) ∘ coactLeft`. -/
theorem hom_coassoc_left_assoc :
    (TensorProduct.map (LinearMap.id (R := R) (M := C))
        (coactLeft (R := R) (C := C) (M := M))).comp
      (coactLeft (R := R) (C := C) (M := M)) =
      (MonoidalHom.assoc R C C M).toLinearMap.comp
        ((TensorProduct.map (comul (R := R) (C := C))
            (LinearMap.id (R := R) (M := M))).comp
          (coactLeft (R := R) (C := C) (M := M))) := by
  let T : C ⊗[R] (C ⊗[R] M) →ₗ[R] C ⊗[R] (C ⊗[R] M) :=
    TensorProduct.map (twist (R := R) (M := C)).toLinearMap
      (LinearMap.id (R := R) (M := C ⊗[R] M))
  have hL : T.comp (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap
      (coactLeft (R := R) (C := C) (M := M))) =
      TensorProduct.map (LinearMap.id (R := R) (M := C))
        (coactLeft (R := R) (C := C) (M := M)) := by
    rw [← TensorProduct.map_comp, twist_comp_twistInv, LinearMap.id_comp]
  have hR : T.comp ((TensorProduct.assoc R C C M).toLinearMap.comp
      (TensorProduct.map (comul (R := R) (C := C))
        (twistInv (R := R) (M := M)).toLinearMap)) =
      (MonoidalHom.assoc R C C M).toLinearMap.comp
        (TensorProduct.map (comul (R := R) (C := C)) (LinearMap.id (R := R) (M := M))) := by
    apply TensorProduct.ext'
    intro c m
    simp only [T, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    generalize comul (R := R) (C := C) c = cc
    induction cc using TensorProduct.inductionOn with
    | tmul c₁ c₂ => rfl
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢
      rw [hx, hy]
  calc
    (TensorProduct.map (LinearMap.id (R := R) (M := C))
        (coactLeft (R := R) (C := C) (M := M))).comp
        (coactLeft (R := R) (C := C) (M := M))
      = (T.comp (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap
          (coactLeft (R := R) (C := C) (M := M)))).comp
          (coactLeft (R := R) (C := C) (M := M)) := by rw [hL]
    _ = T.comp ((TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap
          (coactLeft (R := R) (C := C) (M := M))).comp
          (coactLeft (R := R) (C := C) (M := M))) := LinearMap.comp_assoc _ _ _
    _ = T.comp ((TensorProduct.assoc R C C M).toLinearMap.comp
          ((TensorProduct.map (comul (R := R) (C := C))
              (twistInv (R := R) (M := M)).toLinearMap).comp
            (coactLeft (R := R) (C := C) (M := M)))) := by
        rw [HomLeftComodule.hom_coassoc_left]
    _ = (T.comp ((TensorProduct.assoc R C C M).toLinearMap.comp
          (TensorProduct.map (comul (R := R) (C := C))
            (twistInv (R := R) (M := M)).toLinearMap))).comp
          (coactLeft (R := R) (C := C) (M := M)) := by
        simp only [LinearMap.comp_assoc]
    _ = (MonoidalHom.assoc R C C M).toLinearMap.comp
          ((TensorProduct.map (comul (R := R) (C := C))
              (LinearMap.id (R := R) (M := M))).comp
            (coactLeft (R := R) (C := C) (M := M))) := by
        rw [hR, LinearMap.comp_assoc]

/-- Elementwise shifted left Hom-counitality. -/
theorem counit_coactLeft_apply (m : M) :
    (TensorProduct.lid R M)
        ((TensorProduct.map (counit (R := R) (C := C)) (LinearMap.id (R := R) (M := M)))
          (coactLeft (R := R) (C := C) m)) =
      twistInv (R := R) m :=
  DFunLike.congr_fun (HomLeftComodule.counit_coactLeft (R := R) (C := C) (M := M)) m

/-- Categorical left Hom-counitality using the monoidal left unitor `HomModule.lid`:
`HomModule.lid ∘ (counit ⊗ id) ∘ coactLeft = id`. -/
theorem lid_counit_coactLeft :
    (HomModule.lid R M).toLinearMap.comp
        ((TensorProduct.map (counit (R := R) (C := C))
          (LinearMap.id (R := R) (M := M))).comp
          (coactLeft (R := R) (C := C) (M := M))) =
      LinearMap.id := by
  have hlid : (HomModule.lid R M).toLinearMap =
      (twist (R := R) (M := M)).toLinearMap.comp (TensorProduct.lid R M).toLinearMap := by
    apply TensorProduct.ext'
    intro r y
    simp
  rw [hlid, LinearMap.comp_assoc, HomLeftComodule.counit_coactLeft, twist_comp_twistInv]

end HomLeftComoduleBasic

/-! ### 2. Right Hom-comodules -/

/-- A right Hom-comodule over a monoidal Hom-coalgebra `(C, γ)` is a Hom-module `(M, α)` equipped
with a Hom-linear right coaction `coactRight : M →ₗ[R] M ⊗[R] C` satisfying shifted right
Hom-coassociativity and shifted right Hom-counitality. -/
class HomRightComodule (R C M : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [MonoidalHomCoalgebra R C] [AddCommGroup M] [Module R M] extends HomModule R M where
  /-- The right Hom-coaction `M →ₗ[R] M ⊗[R] C`. -/
  coactRight : M →ₗ[R] M ⊗[R] C
  /-- Compatibility of `coactRight` with `twist`. -/
  coactRight_twist :
    coactRight.comp (HomModule.twist (R := R) (M := M)).toLinearMap =
      (TensorProduct.map (HomModule.twist (R := R) (M := M)).toLinearMap
        (HomModule.twist (R := R) (M := C)).toLinearMap).comp coactRight
  /-- Shifted right Hom-coassociativity:
  `assoc ∘ (coactRight ⊗ twistInv) ∘ coactRight = (twistInv ⊗ comul) ∘ coactRight`. -/
  hom_coassoc_right :
    (TensorProduct.assoc R M C C).toLinearMap.comp
        ((TensorProduct.map coactRight
          (twistInv (R := R) (M := C)).toLinearMap).comp coactRight) =
      (TensorProduct.map (twistInv (R := R) (M := M)).toLinearMap
        (comul (R := R) (C := C))).comp coactRight
  /-- Shifted right Hom-counitality: `(id ⊗ counit) ∘ coactRight = twistInv`. -/
  counit_coactRight :
    (TensorProduct.rid R M).toLinearMap.comp
        ((TensorProduct.map (LinearMap.id (R := R) (M := M))
          (counit (R := R) (C := C))).comp coactRight) =
      (twistInv (R := R) (M := M)).toLinearMap

export HomRightComodule (coactRight)

section HomRightComoduleBasic

variable {R C M : Type*} [CommRing R] [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
  [AddCommGroup M] [Module R M] [HomRightComodule R C M]

/-- The right Hom-coaction `coactRight` is a Hom-linear map. -/
theorem isHomMap_coactRight : IsHomMap (coactRight (R := R) (C := C) (M := M)) :=
  HomRightComodule.coactRight_twist

/-- `coactRight` commutes with `twistInv`. -/
theorem coactRight_twistInv :
    (coactRight (R := R) (C := C) (M := M)).comp (twistInv (R := R) (M := M)).toLinearMap =
      (TensorProduct.map (twistInv (R := R) (M := M)).toLinearMap
        (twistInv (R := R) (M := C)).toLinearMap).comp
        (coactRight (R := R) (C := C) (M := M)) :=
  isHomMap_twistInv isHomMap_coactRight

/-- Applying `coactRight` commutes with `twist`. -/
@[simp]
theorem coactRight_twist_apply (m : M) :
    coactRight (R := R) (C := C) (twist (R := R) m) =
      twist (R := R) (coactRight (R := R) (C := C) m) :=
  (isHomMap_coactRight (R := R) (C := C) (M := M)).map_twist m

/-- Applying `coactRight` commutes with `twistInv`. -/
@[simp]
theorem coactRight_twistInv_apply (m : M) :
    coactRight (R := R) (C := C) (twistInv (R := R) m) =
      twistInv (R := R) (coactRight (R := R) (C := C) m) :=
  (isHomMap_coactRight (R := R) (C := C) (M := M)).map_twistInv m

/-- Elementwise shifted right Hom-coassociativity. -/
theorem hom_coassoc_right_apply (m : M) :
    (TensorProduct.assoc R M C C).toLinearMap
        ((TensorProduct.map (coactRight (R := R) (C := C))
            (twistInv (R := R) (M := C)).toLinearMap)
          (coactRight (R := R) (C := C) m)) =
      (TensorProduct.map (twistInv (R := R) (M := M)).toLinearMap
          (comul (R := R) (C := C)))
        (coactRight (R := R) (C := C) m) :=
  DFunLike.congr_fun (HomRightComodule.hom_coassoc_right (R := R) (C := C) (M := M)) m

/-- Categorical right Hom-coassociativity using the monoidal associator `MonoidalHom.assoc`:
`(id ⊗ comul) ∘ coactRight = MonoidalHom.assoc ∘ (coactRight ⊗ id) ∘ coactRight`. -/
theorem hom_coassoc_right_assoc :
    (TensorProduct.map (LinearMap.id (R := R) (M := M))
        (comul (R := R) (C := C))).comp
      (coactRight (R := R) (C := C) (M := M)) =
      (MonoidalHom.assoc R M C C).toLinearMap.comp
        ((TensorProduct.map (coactRight (R := R) (C := C) (M := M))
            (LinearMap.id (R := R) (M := C))).comp
          (coactRight (R := R) (C := C) (M := M))) := by
  let T : M ⊗[R] (C ⊗[R] C) →ₗ[R] M ⊗[R] (C ⊗[R] C) :=
    TensorProduct.map (twist (R := R) (M := M)).toLinearMap
      (LinearMap.id (R := R) (M := C ⊗[R] C))
  have hL : T.comp (TensorProduct.map (twistInv (R := R) (M := M)).toLinearMap
      (comul (R := R) (C := C))) =
      TensorProduct.map (LinearMap.id (R := R) (M := M)) (comul (R := R) (C := C)) := by
    rw [← TensorProduct.map_comp, twist_comp_twistInv, LinearMap.id_comp]
  have hR : T.comp ((TensorProduct.assoc R M C C).toLinearMap.comp
      (TensorProduct.map (coactRight (R := R) (C := C) (M := M))
        (twistInv (R := R) (M := C)).toLinearMap)) =
      (MonoidalHom.assoc R M C C).toLinearMap.comp
        (TensorProduct.map (coactRight (R := R) (C := C) (M := M))
          (LinearMap.id (R := R) (M := C))) := by
    apply TensorProduct.ext'
    intro m c
    simp only [T, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    generalize coactRight (R := R) (C := C) m = mc
    induction mc using TensorProduct.inductionOn with
    | tmul m₀ c₀ => rfl
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢
      rw [hx, hy]
  calc
    (TensorProduct.map (LinearMap.id (R := R) (M := M))
        (comul (R := R) (C := C))).comp
        (coactRight (R := R) (C := C) (M := M))
      = (T.comp (TensorProduct.map (twistInv (R := R) (M := M)).toLinearMap
          (comul (R := R) (C := C)))).comp
          (coactRight (R := R) (C := C) (M := M)) := by rw [hL]
    _ = T.comp ((TensorProduct.map (twistInv (R := R) (M := M)).toLinearMap
          (comul (R := R) (C := C))).comp
          (coactRight (R := R) (C := C) (M := M))) := LinearMap.comp_assoc _ _ _
    _ = T.comp ((TensorProduct.assoc R M C C).toLinearMap.comp
          ((TensorProduct.map (coactRight (R := R) (C := C) (M := M))
              (twistInv (R := R) (M := C)).toLinearMap).comp
            (coactRight (R := R) (C := C) (M := M)))) := by
        rw [HomRightComodule.hom_coassoc_right]
    _ = (T.comp ((TensorProduct.assoc R M C C).toLinearMap.comp
          (TensorProduct.map (coactRight (R := R) (C := C) (M := M))
            (twistInv (R := R) (M := C)).toLinearMap))).comp
          (coactRight (R := R) (C := C) (M := M)) := by
        simp only [LinearMap.comp_assoc]
    _ = (MonoidalHom.assoc R M C C).toLinearMap.comp
          ((TensorProduct.map (coactRight (R := R) (C := C) (M := M))
              (LinearMap.id (R := R) (M := C))).comp
            (coactRight (R := R) (C := C) (M := M))) := by
        rw [hR, LinearMap.comp_assoc]

/-- Elementwise shifted right Hom-counitality. -/
theorem counit_coactRight_apply (m : M) :
    (TensorProduct.rid R M)
        ((TensorProduct.map (LinearMap.id (R := R) (M := M)) (counit (R := R) (C := C)))
          (coactRight (R := R) (C := C) m)) =
      twistInv (R := R) m :=
  DFunLike.congr_fun (HomRightComodule.counit_coactRight (R := R) (C := C) (M := M)) m

/-- Categorical right Hom-counitality using the monoidal right unitor `HomModule.rid`:
`HomModule.rid ∘ (id ⊗ counit) ∘ coactRight = id`. -/
theorem rid_coactRight_counit :
    (HomModule.rid R M).toLinearMap.comp
        ((TensorProduct.map (LinearMap.id (R := R) (M := M))
          (counit (R := R) (C := C))).comp
          (coactRight (R := R) (C := C) (M := M))) =
      LinearMap.id := by
  have hrid : (HomModule.rid R M).toLinearMap =
      (twist (R := R) (M := M)).toLinearMap.comp (TensorProduct.rid R M).toLinearMap := by
    apply TensorProduct.ext'
    intro y r
    simp
  rw [hrid, LinearMap.comp_assoc, HomRightComodule.counit_coactRight, twist_comp_twistInv]

end HomRightComoduleBasic

/-! ### 3. Hom-colinear maps, self-comodules, and quotient Hom-comodules -/

/-- An `R`-linear map `f : M →ₗ[R] N` between left Hom-comodules over `C` is left Hom-colinear if
it is Hom-linear (`IsHomMap f`) and intertwines `coactLeft`:
`coactLeft ∘ f = (id ⊗ f) ∘ coactLeft`. -/
def IsHomLeftColinear (R C : Type*) {M N : Type*} [CommRing R]
    [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
    [AddCommGroup M] [Module R M] [HomLeftComodule R C M]
    [AddCommGroup N] [Module R N] [HomLeftComodule R C N]
    (f : M →ₗ[R] N) : Prop :=
  IsHomMap f ∧
    (coactLeft (R := R) (C := C) (M := N)).comp f =
      (TensorProduct.map (LinearMap.id (R := R) (M := C)) f).comp
        (coactLeft (R := R) (C := C) (M := M))

/-- An `R`-linear map `f : M →ₗ[R] N` between right Hom-comodules over `C` is right Hom-colinear
if it is Hom-linear (`IsHomMap f`) and intertwines `coactRight`:
`coactRight ∘ f = (f ⊗ id) ∘ coactRight`. -/
def IsHomRightColinear (R C : Type*) {M N : Type*} [CommRing R]
    [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
    [AddCommGroup M] [Module R M] [HomRightComodule R C M]
    [AddCommGroup N] [Module R N] [HomRightComodule R C N]
    (f : M →ₗ[R] N) : Prop :=
  IsHomMap f ∧
    (coactRight (R := R) (C := C) (M := N)).comp f =
      (TensorProduct.map f (LinearMap.id (R := R) (M := C))).comp
        (coactRight (R := R) (C := C) (M := M))

section ColinearBasic

variable {R C M N P : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]

section Left

variable [AddCommGroup M] [Module R M] [HomLeftComodule R C M]
  [AddCommGroup N] [Module R N] [HomLeftComodule R C N]
  [AddCommGroup P] [Module R P] [HomLeftComodule R C P]

/-- Definitional unfolding of `IsHomLeftColinear`. -/
theorem isHomLeftColinear_def (f : M →ₗ[R] N) :
    IsHomLeftColinear R C f =
      (IsHomMap f ∧
        (coactLeft (R := R) (C := C) (M := N)).comp f =
          (TensorProduct.map (LinearMap.id (R := R) (M := C)) f).comp
            (coactLeft (R := R) (C := C) (M := M))) := by
  rfl

/-- Characterization of left Hom-colinear maps. -/
@[simp, grind =]
theorem isHomLeftColinear_iff (f : M →ₗ[R] N) :
    IsHomLeftColinear R C f ↔
      IsHomMap f ∧
        (coactLeft (R := R) (C := C) (M := N)).comp f =
          (TensorProduct.map (LinearMap.id (R := R) (M := C)) f).comp
            (coactLeft (R := R) (C := C) (M := M)) := by
  rfl

/-- A left Hom-colinear map is Hom-linear. -/
theorem IsHomLeftColinear.isHomMap {f : M →ₗ[R] N} (hf : IsHomLeftColinear R C f) :
    IsHomMap f :=
  hf.1

/-- Linear-map intertwining identity for a left Hom-colinear map. -/
theorem IsHomLeftColinear.coactLeft_comp {f : M →ₗ[R] N} (hf : IsHomLeftColinear R C f) :
    (coactLeft (R := R) (C := C) (M := N)).comp f =
      (TensorProduct.map (LinearMap.id (R := R) (M := C)) f).comp
        (coactLeft (R := R) (C := C) (M := M)) :=
  hf.2

/-- Elementwise intertwining identity for a left Hom-colinear map. -/
theorem IsHomLeftColinear.map_coactLeft {f : M →ₗ[R] N} (hf : IsHomLeftColinear R C f) (m : M) :
    coactLeft (R := R) (C := C) (f m) =
      TensorProduct.map (LinearMap.id (R := R) (M := C)) f (coactLeft (R := R) (C := C) m) :=
  DFunLike.congr_fun hf.2 m

/-- The identity linear map on a left Hom-comodule is left Hom-colinear. -/
theorem isHomLeftColinear_id : IsHomLeftColinear R C (LinearMap.id : M →ₗ[R] M) :=
  ⟨isHomMap_id, by simp⟩

/-- Composition of left Hom-colinear maps is left Hom-colinear. -/
theorem IsHomLeftColinear.comp {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : IsHomLeftColinear R C g) (hf : IsHomLeftColinear R C f) :
    IsHomLeftColinear R C (g.comp f) := by
  refine ⟨hg.isHomMap.comp hf.isHomMap, ?_⟩
  rw [← LinearMap.comp_assoc, hg.coactLeft_comp, LinearMap.comp_assoc, hf.coactLeft_comp,
    ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

end Left

section Right

variable [AddCommGroup M] [Module R M] [HomRightComodule R C M]
  [AddCommGroup N] [Module R N] [HomRightComodule R C N]
  [AddCommGroup P] [Module R P] [HomRightComodule R C P]

/-- Definitional unfolding of `IsHomRightColinear`. -/
theorem isHomRightColinear_def (f : M →ₗ[R] N) :
    IsHomRightColinear R C f =
      (IsHomMap f ∧
        (coactRight (R := R) (C := C) (M := N)).comp f =
          (TensorProduct.map f (LinearMap.id (R := R) (M := C))).comp
            (coactRight (R := R) (C := C) (M := M))) := by
  rfl

/-- Characterization of right Hom-colinear maps. -/
@[simp, grind =]
theorem isHomRightColinear_iff (f : M →ₗ[R] N) :
    IsHomRightColinear R C f ↔
      IsHomMap f ∧
        (coactRight (R := R) (C := C) (M := N)).comp f =
          (TensorProduct.map f (LinearMap.id (R := R) (M := C))).comp
            (coactRight (R := R) (C := C) (M := M)) := by
  rfl

/-- A right Hom-colinear map is Hom-linear. -/
theorem IsHomRightColinear.isHomMap {f : M →ₗ[R] N} (hf : IsHomRightColinear R C f) :
    IsHomMap f :=
  hf.1

/-- Linear-map intertwining identity for a right Hom-colinear map. -/
theorem IsHomRightColinear.coactRight_comp {f : M →ₗ[R] N} (hf : IsHomRightColinear R C f) :
    (coactRight (R := R) (C := C) (M := N)).comp f =
      (TensorProduct.map f (LinearMap.id (R := R) (M := C))).comp
        (coactRight (R := R) (C := C) (M := M)) :=
  hf.2

/-- Elementwise intertwining identity for a right Hom-colinear map. -/
theorem IsHomRightColinear.map_coactRight {f : M →ₗ[R] N} (hf : IsHomRightColinear R C f)
    (m : M) :
    coactRight (R := R) (C := C) (f m) =
      TensorProduct.map f (LinearMap.id (R := R) (M := C)) (coactRight (R := R) (C := C) m) :=
  DFunLike.congr_fun hf.2 m

/-- The identity linear map on a right Hom-comodule is right Hom-colinear. -/
theorem isHomRightColinear_id : IsHomRightColinear R C (LinearMap.id : M →ₗ[R] M) :=
  ⟨isHomMap_id, by simp⟩

/-- Composition of right Hom-colinear maps is right Hom-colinear. -/
theorem IsHomRightColinear.comp {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : IsHomRightColinear R C g) (hf : IsHomRightColinear R C f) :
    IsHomRightColinear R C (g.comp f) := by
  refine ⟨hg.isHomMap.comp hf.isHomMap, ?_⟩
  rw [← LinearMap.comp_assoc, hg.coactRight_comp, LinearMap.comp_assoc, hf.coactRight_comp,
    ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

end Right

end ColinearBasic

section SelfComodule

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]

/-- Any monoidal Hom-coalgebra `C` is a left Hom-comodule over itself via `coactLeft = comul`. -/
instance instHomLeftComoduleSelf : HomLeftComodule R C C where
  coactLeft := comul (R := R) (C := C)
  coactLeft_twist := MonoidalHomCoalgebra.comul_twist (R := R) (C := C)
  hom_coassoc_left := MonoidalHomCoalgebra.hom_coassoc (R := R) (C := C)
  counit_coactLeft := MonoidalHomCoalgebra.counit_comul_left (R := R) (C := C)

@[simp]
theorem coactLeft_self :
    coactLeft (R := R) (C := C) (M := C) = comul (R := R) (C := C) := by
  rfl

/-- Any monoidal Hom-coalgebra `C` is a right Hom-comodule over itself via `coactRight = comul`. -/
instance instHomRightComoduleSelf : HomRightComodule R C C where
  coactRight := comul (R := R) (C := C)
  coactRight_twist := MonoidalHomCoalgebra.comul_twist (R := R) (C := C)
  hom_coassoc_right := (MonoidalHomCoalgebra.hom_coassoc (R := R) (C := C)).symm
  counit_coactRight := MonoidalHomCoalgebra.counit_comul_right (R := R) (C := C)

@[simp]
theorem coactRight_self :
    coactRight (R := R) (C := C) (M := C) = comul (R := R) (C := C) := by
  rfl

end SelfComodule

/-- A Hom-submodule `p` of a left Hom-comodule `M` over `C` is a left Hom-subcomodule (in the
kernel sense needed to form `M ⧸ p` without flatness hypotheses on `C`) if
`(id_C ⊗ p.mkQ) (coactLeft x) = 0` for all `x ∈ p`. -/
class IsHomLeftSubcomodule (R C : Type*) {M : Type*} [CommRing R]
    [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
    [AddCommGroup M] [Module R M] [HomLeftComodule R C M]
    (p : Submodule R M) : Prop extends IsHomSubmodule R p where
  /-- Vanishing of `(id_C ⊗ p.mkQ) ∘ coactLeft` on `p`. -/
  coactLeft_mkQ' : ∀ ⦃x : M⦄, x ∈ p →
    (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ)
      (coactLeft (R := R) (C := C) x) = 0

/-- A Hom-submodule `p` of a right Hom-comodule `M` over `C` is a right Hom-subcomodule (in the
kernel sense needed to form `M ⧸ p` without flatness hypotheses on `C`) if
`(p.mkQ ⊗ id_C) (coactRight x) = 0` for all `x ∈ p`. -/
class IsHomRightSubcomodule (R C : Type*) {M : Type*} [CommRing R]
    [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
    [AddCommGroup M] [Module R M] [HomRightComodule R C M]
    (p : Submodule R M) : Prop extends IsHomSubmodule R p where
  /-- Vanishing of `(p.mkQ ⊗ id_C) ∘ coactRight` on `p`. -/
  coactRight_mkQ' : ∀ ⦃x : M⦄, x ∈ p →
    (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C)))
      (coactRight (R := R) (C := C) x) = 0

section QuotientLeftComodule

variable {R C M : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
  [AddCommGroup M] [Module R M] [HomLeftComodule R C M]

/-- Characterization of `IsHomLeftSubcomodule`. -/
theorem isHomLeftSubcomodule_iff (p : Submodule R M) :
    IsHomLeftSubcomodule R C p ↔
      IsHomSubmodule R p ∧
        ∀ x ∈ p, (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ)
          (coactLeft (R := R) (C := C) x) = 0 :=
  ⟨fun h ↦ ⟨h.toIsHomSubmodule, fun _ hx ↦ h.coactLeft_mkQ' hx⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsHomSubmodule := h₁, coactLeft_mkQ' := fun _ hx ↦ h₂ _ hx }⟩

/-- Elements of a left Hom-subcomodule `p` are killed by `(id_C ⊗ p.mkQ) ∘ coactLeft`. -/
theorem coactLeft_mkQ {p : Submodule R M} [hp : IsHomLeftSubcomodule R C p] {x : M} (hx : x ∈ p) :
    (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ)
      (coactLeft (R := R) (C := C) x) = 0 :=
  hp.coactLeft_mkQ' hx

/-- Any Hom-submodule `p` whose elements coact into the image of `C ⊗[R] p → C ⊗[R] M` is a left
Hom-subcomodule. -/
theorem isHomLeftSubcomodule_of_coactLeft_mem_range (p : Submodule R M) [IsHomSubmodule R p]
    (h : ∀ x ∈ p, coactLeft (R := R) (C := C) x ∈
      LinearMap.range (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.subtype)) :
    IsHomLeftSubcomodule R C p where
  coactLeft_mkQ' x hx := by
    rcases h x hx with ⟨z, hz⟩
    have hcomp : p.mkQ.comp p.subtype = 0 := by ext y; simp
    have hzero : TensorProduct.map (LinearMap.id (R := R) (M := C)) (0 : p →ₗ[R] M ⧸ p) = 0 := by
      apply TensorProduct.ext'
      intro c y
      simp
    rw [← hz, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, hcomp, hzero,
      LinearMap.zero_apply]

/-- The zero submodule `⊥` of a left Hom-comodule is a left Hom-subcomodule. -/
instance instIsHomLeftSubcomoduleBot : IsHomLeftSubcomodule R C (⊥ : Submodule R M) where
  coactLeft_mkQ' x hx := by
    rw [(Submodule.mem_bot R).mp hx, map_zero, map_zero]

/-- The full submodule `⊤` of a left Hom-comodule is a left Hom-subcomodule. -/
instance instIsHomLeftSubcomoduleTop : IsHomLeftSubcomodule R C (⊤ : Submodule R M) where
  coactLeft_mkQ' x _ := by
    have hzero : TensorProduct.map (LinearMap.id (R := R) (M := C))
        (⊤ : Submodule R M).mkQ = 0 := by
      apply TensorProduct.ext'
      intro c m
      have hm0 : (⊤ : Submodule R M).mkQ m = 0 :=
        (Submodule.Quotient.mk_eq_zero ⊤).mpr Submodule.mem_top
      simp [hm0]
    rw [hzero, LinearMap.zero_apply]

end QuotientLeftComodule

/-- Induced left Hom-comodule structure on the quotient `M ⧸ p` by a left Hom-subcomodule `p`. -/
instance instHomLeftComoduleQuotient {R C M : Type*} [CommRing R]
    {_ : AddCommGroup C} {_ : Module R C} {_ : MonoidalHomCoalgebra R C}
    [AddCommGroup M] [Module R M] [HomLeftComodule R C M]
    (p : Submodule R M) [IsHomLeftSubcomodule R C p] :
    HomLeftComodule R C (M ⧸ p) where
  coactLeft := p.liftQ
    ((TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ).comp
      (coactLeft (R := R) (C := C) (M := M)))
    fun _ hx ↦ LinearMap.mem_ker.mpr (coactLeft_mkQ hx)
  coactLeft_twist := by
    ext m
    have hm := DFunLike.congr_fun (HomLeftComodule.coactLeft_twist (R := R) (C := C) (M := M)) m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply,
      twist_quotient_mk, Submodule.liftQ_apply] at hm ⊢
    have hmap :
        (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ).comp
          (TensorProduct.map (twist (R := R) (M := C)).toLinearMap
            (twist (R := R) (M := M)).toLinearMap) =
        (TensorProduct.map (twist (R := R) (M := C)).toLinearMap
          (twist (R := R) (M := M ⧸ p)).toLinearMap).comp
          (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
        LinearMap.comp_id, isHomMap_mkQ p]
    rw [hm]
    exact DFunLike.congr_fun hmap (coactLeft (R := R) (C := C) m)
  hom_coassoc_left := by
    let φ : M →ₗ[R] C ⊗[R] (M ⧸ p) :=
      (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ).comp
        (coactLeft (R := R) (C := C) (M := M))
    let ρQ : (M ⧸ p) →ₗ[R] C ⊗[R] (M ⧸ p) :=
      p.liftQ φ fun _ hx ↦ LinearMap.mem_ker.mpr (coactLeft_mkQ hx)
    ext m
    change (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap ρQ)
        (φ m) =
      (TensorProduct.assoc R C C (M ⧸ p)).toLinearMap
        ((TensorProduct.map (comul (R := R) (C := C))
          (twistInv (R := R) (M := M ⧸ p)).toLinearMap) (φ m))
    have hm := hom_coassoc_left_apply (R := R) (C := C) m
    have hL_map :
        (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap ρQ).comp
          (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ) =
        (TensorProduct.map (LinearMap.id (R := R) (M := C))
          (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ)).comp
          (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap
            (coactLeft (R := R) (C := C) (M := M))) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id,
        LinearMap.id_comp]
      rfl
    have h_assoc_nat :
        (TensorProduct.map (LinearMap.id (R := R) (M := C))
          (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ)).comp
          (TensorProduct.assoc R C C M).toLinearMap =
        (TensorProduct.assoc R C C (M ⧸ p)).toLinearMap.comp
          (TensorProduct.map (LinearMap.id (R := R) (M := C ⊗[R] C)) p.mkQ) := by
      apply TensorProduct.ext_threefold
      intro c₁ c₂ y
      rfl
    have hR_map :
        (TensorProduct.map (LinearMap.id (R := R) (M := C ⊗[R] C)) p.mkQ).comp
          (TensorProduct.map (comul (R := R) (C := C))
            (twistInv (R := R) (M := M)).toLinearMap) =
        (TensorProduct.map (comul (R := R) (C := C))
          (twistInv (R := R) (M := M ⧸ p)).toLinearMap).comp
          (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
        LinearMap.comp_id, isHomMap_twistInv (isHomMap_mkQ p)]
    have hL := DFunLike.congr_fun hL_map (coactLeft (R := R) (C := C) m)
    have hR1 := DFunLike.congr_fun h_assoc_nat
      ((TensorProduct.map (comul (R := R) (C := C))
        (twistInv (R := R) (M := M)).toLinearMap) (coactLeft (R := R) (C := C) m))
    have hR2 := congrArg (TensorProduct.assoc R C C (M ⧸ p)).toLinearMap
      (DFunLike.congr_fun hR_map (coactLeft (R := R) (C := C) m))
    simp only [φ, LinearMap.comp_apply] at hL hR1 hR2 ⊢
    rw [hL, hm, hR1, hR2]
  counit_coactLeft := by
    ext m
    have hm := counit_coactLeft_apply (R := R) (C := C) m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply,
      Submodule.liftQ_apply, twistInv_quotient_mk]
    have h_lid_nat :
        (TensorProduct.lid R (M ⧸ p)).toLinearMap.comp
          ((TensorProduct.map (counit (R := R) (C := C))
            (LinearMap.id (R := R) (M := M ⧸ p))).comp
            (TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ)) =
        p.mkQ.comp ((TensorProduct.lid R M).toLinearMap.comp
          (TensorProduct.map (counit (R := R) (C := C))
            (LinearMap.id (R := R) (M := M)))) := by
      apply TensorProduct.ext'
      intro c y
      simp
    have h_step := DFunLike.congr_fun h_lid_nat (coactLeft (R := R) (C := C) m)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h_step
    rw [h_step, hm, Submodule.mkQ_apply]

section QuotientLeftComoduleLemmas

variable {R C M : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
  [AddCommGroup M] [Module R M] [HomLeftComodule R C M]

@[simp]
theorem coactLeft_mk (p : Submodule R M) [IsHomLeftSubcomodule R C p] (m : M) :
    coactLeft (R := R) (C := C) (Submodule.Quotient.mk (p := p) m) =
      TensorProduct.map (LinearMap.id (R := R) (M := C)) p.mkQ
        (coactLeft (R := R) (C := C) m) := by
  rfl

/-- The quotient projection `p.mkQ : M →ₗ[R] M ⧸ p` is left Hom-colinear. -/
theorem isHomLeftColinear_mkQ (p : Submodule R M) [IsHomLeftSubcomodule R C p] :
    IsHomLeftColinear R C p.mkQ :=
  ⟨isHomMap_mkQ p, by ext m; rfl⟩

end QuotientLeftComoduleLemmas

section QuotientRightComodule

variable {R C M : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
  [AddCommGroup M] [Module R M] [HomRightComodule R C M]

/-- Characterization of `IsHomRightSubcomodule`. -/
theorem isHomRightSubcomodule_iff (p : Submodule R M) :
    IsHomRightSubcomodule R C p ↔
      IsHomSubmodule R p ∧
        ∀ x ∈ p, (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C)))
          (coactRight (R := R) (C := C) x) = 0 :=
  ⟨fun h ↦ ⟨h.toIsHomSubmodule, fun _ hx ↦ h.coactRight_mkQ' hx⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsHomSubmodule := h₁, coactRight_mkQ' := fun _ hx ↦ h₂ _ hx }⟩

/-- Elements of a right Hom-subcomodule `p` are killed by `(p.mkQ ⊗ id_C) ∘ coactRight`. -/
theorem coactRight_mkQ {p : Submodule R M} [hp : IsHomRightSubcomodule R C p] {x : M}
    (hx : x ∈ p) :
    (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C)))
      (coactRight (R := R) (C := C) x) = 0 :=
  hp.coactRight_mkQ' hx

/-- Any Hom-submodule `p` whose elements coact into the image of `p ⊗[R] C → M ⊗[R] C` is a right
Hom-subcomodule. -/
theorem isHomRightSubcomodule_of_coactRight_mem_range (p : Submodule R M) [IsHomSubmodule R p]
    (h : ∀ x ∈ p, coactRight (R := R) (C := C) x ∈
      LinearMap.range (TensorProduct.map p.subtype (LinearMap.id (R := R) (M := C)))) :
    IsHomRightSubcomodule R C p where
  coactRight_mkQ' x hx := by
    rcases h x hx with ⟨z, hz⟩
    have hcomp : p.mkQ.comp p.subtype = 0 := by ext y; simp
    have hzero : TensorProduct.map (0 : p →ₗ[R] M ⧸ p) (LinearMap.id (R := R) (M := C)) = 0 := by
      apply TensorProduct.ext'
      intro y c
      simp
    rw [← hz, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp, LinearMap.id_comp, hzero,
      LinearMap.zero_apply]

/-- The zero submodule `⊥` of a right Hom-comodule is a right Hom-subcomodule. -/
instance instIsHomRightSubcomoduleBot : IsHomRightSubcomodule R C (⊥ : Submodule R M) where
  coactRight_mkQ' x hx := by
    rw [(Submodule.mem_bot R).mp hx, map_zero, map_zero]

/-- The full submodule `⊤` of a right Hom-comodule is a right Hom-subcomodule. -/
instance instIsHomRightSubcomoduleTop : IsHomRightSubcomodule R C (⊤ : Submodule R M) where
  coactRight_mkQ' x _ := by
    have hzero : TensorProduct.map (⊤ : Submodule R M).mkQ
        (LinearMap.id (R := R) (M := C)) = 0 := by
      apply TensorProduct.ext'
      intro m c
      have hm0 : (⊤ : Submodule R M).mkQ m = 0 :=
        (Submodule.Quotient.mk_eq_zero ⊤).mpr Submodule.mem_top
      simp [hm0]
    rw [hzero, LinearMap.zero_apply]

end QuotientRightComodule

/-- Induced right Hom-comodule structure on the quotient `M ⧸ p` by a right Hom-subcomodule `p`. -/
instance instHomRightComoduleQuotient {R C M : Type*} [CommRing R]
    {_ : AddCommGroup C} {_ : Module R C} {_ : MonoidalHomCoalgebra R C}
    [AddCommGroup M] [Module R M] [HomRightComodule R C M]
    (p : Submodule R M) [IsHomRightSubcomodule R C p] :
    HomRightComodule R C (M ⧸ p) where
  coactRight := p.liftQ
    ((TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C))).comp
      (coactRight (R := R) (C := C) (M := M)))
    fun _ hx ↦ LinearMap.mem_ker.mpr (coactRight_mkQ hx)
  coactRight_twist := by
    ext m
    have hm := DFunLike.congr_fun (HomRightComodule.coactRight_twist (R := R) (C := C) (M := M)) m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply,
      twist_quotient_mk, Submodule.liftQ_apply] at hm ⊢
    have hmap :
        (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C))).comp
          (TensorProduct.map (twist (R := R) (M := M)).toLinearMap
            (twist (R := R) (M := C)).toLinearMap) =
        (TensorProduct.map (twist (R := R) (M := M ⧸ p)).toLinearMap
          (twist (R := R) (M := C)).toLinearMap).comp
          (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C))) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
        LinearMap.comp_id, isHomMap_mkQ p]
    rw [hm]
    exact DFunLike.congr_fun hmap (coactRight (R := R) (C := C) m)
  hom_coassoc_right := by
    let φ : M →ₗ[R] (M ⧸ p) ⊗[R] C :=
      (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C))).comp
        (coactRight (R := R) (C := C) (M := M))
    let ρQ : (M ⧸ p) →ₗ[R] (M ⧸ p) ⊗[R] C :=
      p.liftQ φ fun _ hx ↦ LinearMap.mem_ker.mpr (coactRight_mkQ hx)
    ext m
    change (TensorProduct.assoc R (M ⧸ p) C C).toLinearMap
        ((TensorProduct.map ρQ (twistInv (R := R) (M := C)).toLinearMap) (φ m)) =
      (TensorProduct.map (twistInv (R := R) (M := M ⧸ p)).toLinearMap
        (comul (R := R) (C := C))) (φ m)
    have hm := hom_coassoc_right_apply (R := R) (C := C) m
    have h_assoc_nat :
        (TensorProduct.assoc R (M ⧸ p) C C).toLinearMap.comp
          (TensorProduct.map (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C)))
            (LinearMap.id (R := R) (M := C))) =
        (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C ⊗[R] C))).comp
          (TensorProduct.assoc R M C C).toLinearMap := by
      apply TensorProduct.ext_threefold
      intro y c₁ c₂
      rfl
    have hL_map :
        (TensorProduct.map ρQ (twistInv (R := R) (M := C)).toLinearMap).comp
          (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C))) =
        (TensorProduct.map (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C)))
          (LinearMap.id (R := R) (M := C))).comp
          (TensorProduct.map (coactRight (R := R) (C := C) (M := M))
            (twistInv (R := R) (M := C)).toLinearMap) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id,
        LinearMap.id_comp]
      rfl
    have hR_map :
        (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C ⊗[R] C))).comp
          (TensorProduct.map (twistInv (R := R) (M := M)).toLinearMap
            (comul (R := R) (C := C))) =
        (TensorProduct.map (twistInv (R := R) (M := M ⧸ p)).toLinearMap
          (comul (R := R) (C := C))).comp
          (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C))) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
        LinearMap.comp_id, isHomMap_twistInv (isHomMap_mkQ p)]
    have hL1 := congrArg (TensorProduct.assoc R (M ⧸ p) C C).toLinearMap
      (DFunLike.congr_fun hL_map (coactRight (R := R) (C := C) m))
    have hL2 := DFunLike.congr_fun h_assoc_nat
      ((TensorProduct.map (coactRight (R := R) (C := C))
        (twistInv (R := R) (M := C)).toLinearMap) (coactRight (R := R) (C := C) m))
    have hR := DFunLike.congr_fun hR_map (coactRight (R := R) (C := C) m)
    simp only [φ, LinearMap.comp_apply] at hL1 hL2 hR ⊢
    rw [hL1, hL2, hm, hR]
  counit_coactRight := by
    ext m
    have hm := counit_coactRight_apply (R := R) (C := C) m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply,
      Submodule.liftQ_apply, twistInv_quotient_mk]
    have h_rid_nat :
        (TensorProduct.rid R (M ⧸ p)).toLinearMap.comp
          ((TensorProduct.map (LinearMap.id (R := R) (M := M ⧸ p))
            (counit (R := R) (C := C))).comp
            (TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C)))) =
        p.mkQ.comp ((TensorProduct.rid R M).toLinearMap.comp
          (TensorProduct.map (LinearMap.id (R := R) (M := M))
            (counit (R := R) (C := C)))) := by
      apply TensorProduct.ext'
      intro y c
      simp
    have h_step := DFunLike.congr_fun h_rid_nat (coactRight (R := R) (C := C) m)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h_step
    rw [h_step, hm, Submodule.mkQ_apply]

section QuotientRightComoduleLemmas

variable {R C M : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
  [AddCommGroup M] [Module R M] [HomRightComodule R C M]

@[simp]
theorem coactRight_mk (p : Submodule R M) [IsHomRightSubcomodule R C p] (m : M) :
    coactRight (R := R) (C := C) (Submodule.Quotient.mk (p := p) m) =
      TensorProduct.map p.mkQ (LinearMap.id (R := R) (M := C))
        (coactRight (R := R) (C := C) m) := by
  rfl

/-- The quotient projection `p.mkQ : M →ₗ[R] M ⧸ p` is right Hom-colinear. -/
theorem isHomRightColinear_mkQ (p : Submodule R M) [IsHomRightSubcomodule R C p] :
    IsHomRightColinear R C p.mkQ :=
  ⟨isHomMap_mkQ p, by ext m; rfl⟩

end QuotientRightComoduleLemmas

/-! ### 4. Hom-comodule algebras -/

/-- A left Hom-comodule algebra over a monoidal Hom-bialgebra `H` is a monoidal Hom-algebra `A`
equipped with a left `H`-Hom-comodule structure sharing the same `HomModule` twist such that
`coactLeft : A →ₗ[R] H ⊗[R] A` preserves `hmul` and `one`. -/
class LeftHomComoduleAlgebra (R H A : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
    [AddCommGroup A] [Module R A]
    extends MonoidalHomAlgebra R A where
  /-- The left Hom-coaction `A →ₗ[R] H ⊗[R] A`. -/
  coactLeft : A →ₗ[R] H ⊗[R] A
  /-- Compatibility of `coactLeft` with `twist`. -/
  coactLeft_twist :
    coactLeft.comp (HomModule.twist (R := R) (M := A)).toLinearMap =
      (TensorProduct.map (HomModule.twist (R := R) (M := H)).toLinearMap
        (HomModule.twist (R := R) (M := A)).toLinearMap).comp coactLeft
  /-- Shifted left Hom-coassociativity. -/
  hom_coassoc_left :
    (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap coactLeft).comp coactLeft =
      (TensorProduct.assoc R H H A).toLinearMap.comp
        ((TensorProduct.map (comul (R := R) (C := H))
          (twistInv (R := R) (M := A)).toLinearMap).comp coactLeft)
  /-- Shifted left Hom-counitality. -/
  counit_coactLeft :
    (TensorProduct.lid R A).toLinearMap.comp
        ((TensorProduct.map (counit (R := R) (C := H))
          (LinearMap.id (R := R) (M := A))).comp coactLeft) =
      (twistInv (R := R) (M := A)).toLinearMap
  /-- `coactLeft` preserves Hom-multiplication into `H ⊗[R] A`. -/
  coactLeft_hmul : ∀ a b : A,
    coactLeft (hmul R a b) = hmul R (coactLeft a) (coactLeft b)
  /-- `coactLeft` preserves the Hom-unit. -/
  coactLeft_one :
    coactLeft (MonoidalHomAlgebra.one (R := R)) =
      MonoidalHomAlgebra.one (R := R) (A := H) ⊗ₜ[R] MonoidalHomAlgebra.one (R := R)

/-- Underlying left `H`-Hom-comodule of a `LeftHomComoduleAlgebra`. -/
instance instHomLeftComoduleOfAlgebra {R H A : Type*} {_ : CommRing R}
    {_ : AddCommGroup H} {_ : Module R H} {_ : MonoidalHomBialgebra R H}
    {_ : AddCommGroup A} {_ : Module R A} [h : LeftHomComoduleAlgebra R H A] :
    HomLeftComodule R H A where
  toHomModule := h.toHomModule
  coactLeft := h.coactLeft
  coactLeft_twist := h.coactLeft_twist
  hom_coassoc_left := h.hom_coassoc_left
  counit_coactLeft := h.counit_coactLeft

/-- A right Hom-comodule algebra over a monoidal Hom-bialgebra `H` is a monoidal Hom-algebra `A`
equipped with a right `H`-Hom-comodule structure sharing the same `HomModule` twist such that
`coactRight : A →ₗ[R] A ⊗[R] H` preserves `hmul` and `one`. -/
class RightHomComoduleAlgebra (R H A : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
    [AddCommGroup A] [Module R A]
    extends MonoidalHomAlgebra R A where
  /-- The right Hom-coaction `A →ₗ[R] A ⊗[R] H`. -/
  coactRight : A →ₗ[R] A ⊗[R] H
  /-- Compatibility of `coactRight` with `twist`. -/
  coactRight_twist :
    coactRight.comp (HomModule.twist (R := R) (M := A)).toLinearMap =
      (TensorProduct.map (HomModule.twist (R := R) (M := A)).toLinearMap
        (HomModule.twist (R := R) (M := H)).toLinearMap).comp coactRight
  /-- Shifted right Hom-coassociativity. -/
  hom_coassoc_right :
    (TensorProduct.assoc R A H H).toLinearMap.comp
        ((TensorProduct.map coactRight
          (twistInv (R := R) (M := H)).toLinearMap).comp coactRight) =
      (TensorProduct.map (twistInv (R := R) (M := A)).toLinearMap
        (comul (R := R) (C := H))).comp coactRight
  /-- Shifted right Hom-counitality. -/
  counit_coactRight :
    (TensorProduct.rid R A).toLinearMap.comp
        ((TensorProduct.map (LinearMap.id (R := R) (M := A))
          (counit (R := R) (C := H))).comp coactRight) =
      (twistInv (R := R) (M := A)).toLinearMap
  /-- `coactRight` preserves Hom-multiplication into `A ⊗[R] H`. -/
  coactRight_hmul : ∀ a b : A,
    coactRight (hmul R a b) = hmul R (coactRight a) (coactRight b)
  /-- `coactRight` preserves the Hom-unit. -/
  coactRight_one :
    coactRight (MonoidalHomAlgebra.one (R := R)) =
      MonoidalHomAlgebra.one (R := R) ⊗ₜ[R] MonoidalHomAlgebra.one (R := R) (A := H)

/-- Underlying right `H`-Hom-comodule of a `RightHomComoduleAlgebra`. -/
instance instHomRightComoduleOfAlgebra {R H A : Type*} {_ : CommRing R}
    {_ : AddCommGroup H} {_ : Module R H} {_ : MonoidalHomBialgebra R H}
    {_ : AddCommGroup A} {_ : Module R A} [h : RightHomComoduleAlgebra R H A] :
    HomRightComodule R H A where
  toHomModule := h.toHomModule
  coactRight := h.coactRight
  coactRight_twist := h.coactRight_twist
  hom_coassoc_right := h.hom_coassoc_right
  counit_coactRight := h.counit_coactRight

section HomComoduleAlgebraBasic

variable {R H A : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup A] [Module R A]

section Left

variable [LeftHomComoduleAlgebra R H A]

@[simp]
theorem coactLeft_hmul (a b : A) :
    coactLeft (R := R) (C := H) (hmul R a b) =
      hmul R (coactLeft (R := R) (C := H) a) (coactLeft (R := R) (C := H) b) :=
  LeftHomComoduleAlgebra.coactLeft_hmul a b

@[simp]
theorem coactLeft_one :
    coactLeft (R := R) (C := H) (one (R := R) (A := A)) =
      one (R := R) (A := H) ⊗ₜ[R] one (R := R) (A := A) :=
  LeftHomComoduleAlgebra.coactLeft_one

end Left

section Right

variable [RightHomComoduleAlgebra R H A]

@[simp]
theorem coactRight_hmul (a b : A) :
    coactRight (R := R) (C := H) (hmul R a b) =
      hmul R (coactRight (R := R) (C := H) a) (coactRight (R := R) (C := H) b) :=
  RightHomComoduleAlgebra.coactRight_hmul a b

@[simp]
theorem coactRight_one :
    coactRight (R := R) (C := H) (one (R := R) (A := A)) =
      one (R := R) (A := A) ⊗ₜ[R] one (R := R) (A := H) :=
  RightHomComoduleAlgebra.coactRight_one

end Right

/-- Any monoidal Hom-bialgebra `H` is a left Hom-comodule algebra over itself via `comul`. -/
instance instLeftHomComoduleAlgebraSelf : LeftHomComoduleAlgebra R H H where
  coactLeft := comul (R := R) (C := H)
  coactLeft_twist := MonoidalHomCoalgebra.comul_twist (R := R) (C := H)
  hom_coassoc_left := MonoidalHomCoalgebra.hom_coassoc (R := R) (C := H)
  counit_coactLeft := MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)
  coactLeft_hmul := comul_hmul
  coactLeft_one := comul_one_apply

/-- Any monoidal Hom-bialgebra `H` is a right Hom-comodule algebra over itself via `comul`. -/
instance instRightHomComoduleAlgebraSelf : RightHomComoduleAlgebra R H H where
  coactRight := comul (R := R) (C := H)
  coactRight_twist := MonoidalHomCoalgebra.comul_twist (R := R) (C := H)
  hom_coassoc_right := (MonoidalHomCoalgebra.hom_coassoc (R := R) (C := H)).symm
  counit_coactRight := MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)
  coactRight_hmul := comul_hmul
  coactRight_one := comul_one_apply

end HomComoduleAlgebraBasic

/-! ### 5. Left and right coinvariants -/

/-- The submodule of left coinvariants `M^{co H} = {m : M | coactLeft m = one ⊗ₜ twistInv m}` of a
left `H`-Hom-comodule `M` over a monoidal Hom-bialgebra `H`. -/
def leftCoinvariants (R H M : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
    [AddCommGroup M] [Module R M] [HomLeftComodule R H M] : Submodule R M where
  carrier := {m : M | coactLeft (R := R) (C := H) m =
    one (R := R) (A := H) ⊗ₜ[R] twistInv (R := R) m}
  add_mem' {a b} ha hb := by
    change coactLeft (R := R) (C := H) (a + b) = _
    rw [map_add, ha, hb, map_add, TensorProduct.tmul_add]
  zero_mem' := by
    change coactLeft (R := R) (C := H) 0 = _
    simp
  smul_mem' r {a} ha := by
    change coactLeft (R := R) (C := H) (r • a) = _
    rw [map_smul, ha, map_smul, TensorProduct.tmul_smul]

/-- The submodule of right coinvariants `M^{co H} = {m : M | coactRight m = twistInv m ⊗ₜ one}` of
a right `H`-Hom-comodule `M` over a monoidal Hom-bialgebra `H`. -/
def rightCoinvariants (R H M : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
    [AddCommGroup M] [Module R M] [HomRightComodule R H M] : Submodule R M where
  carrier := {m : M | coactRight (R := R) (C := H) m =
    twistInv (R := R) m ⊗ₜ[R] one (R := R) (A := H)}
  add_mem' {a b} ha hb := by
    change coactRight (R := R) (C := H) (a + b) = _
    rw [map_add, ha, hb, map_add, TensorProduct.add_tmul]
  zero_mem' := by
    change coactRight (R := R) (C := H) 0 = _
    simp
  smul_mem' r {a} ha := by
    change coactRight (R := R) (C := H) (r • a) = _
    rw [map_smul, ha, map_smul, TensorProduct.smul_tmul']

section CoinvariantsBasic

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]

section LeftComodule

variable {M : Type*} [AddCommGroup M] [Module R M] [HomLeftComodule R H M]

/-- Definitional carrier of `leftCoinvariants`. -/
theorem leftCoinvariants_def :
    (leftCoinvariants R H M : Set M) =
      {m : M | coactLeft (R := R) (C := H) m =
        one (R := R) (A := H) ⊗ₜ[R] twistInv (R := R) m} := by
  rfl

@[simp]
theorem mem_leftCoinvariants (m : M) :
    m ∈ leftCoinvariants R H M ↔
      coactLeft (R := R) (C := H) m = one (R := R) (A := H) ⊗ₜ[R] twistInv (R := R) m := by
  rfl

/-- The submodule `leftCoinvariants R H M` is invariant under `twist` and `twistInv`. -/
instance instIsHomSubmoduleLeftCoinvariants : IsHomSubmodule R (leftCoinvariants R H M) where
  twist_mem' m hm := by
    rw [mem_leftCoinvariants] at hm ⊢
    rw [coactLeft_twist_apply, hm, twist_tmul, twist_one, twist_twistInv, twistInv_twist]
  twistInv_mem' m hm := by
    rw [mem_leftCoinvariants] at hm ⊢
    rw [coactLeft_twistInv_apply, hm, twistInv_tmul, twistInv_one]

end LeftComodule

section LeftComoduleAlgebra

variable {A : Type*} [AddCommGroup A] [Module R A] [LeftHomComoduleAlgebra R H A]

/-- The Hom-unit `one` of a left `H`-Hom-comodule algebra `A` is left coinvariant. -/
theorem one_mem_leftCoinvariants :
    one (R := R) (A := A) ∈ leftCoinvariants R H A := by
  rw [mem_leftCoinvariants, coactLeft_one, twistInv_one]

/-- Left coinvariants of a left `H`-Hom-comodule algebra `A` are closed under `hmul`. -/
theorem hmul_mem_leftCoinvariants {a b : A}
    (ha : a ∈ leftCoinvariants R H A) (hb : b ∈ leftCoinvariants R H A) :
    hmul R a b ∈ leftCoinvariants R H A := by
  rw [mem_leftCoinvariants] at ha hb ⊢
  rw [coactLeft_hmul, ha, hb, hmul_tmul, one_hmul, twist_one, hmul_twistInv]

end LeftComoduleAlgebra

section RightComodule

variable {M : Type*} [AddCommGroup M] [Module R M] [HomRightComodule R H M]

/-- Definitional carrier of `rightCoinvariants`. -/
theorem rightCoinvariants_def :
    (rightCoinvariants R H M : Set M) =
      {m : M | coactRight (R := R) (C := H) m =
        twistInv (R := R) m ⊗ₜ[R] one (R := R) (A := H)} := by
  rfl

@[simp]
theorem mem_rightCoinvariants (m : M) :
    m ∈ rightCoinvariants R H M ↔
      coactRight (R := R) (C := H) m = twistInv (R := R) m ⊗ₜ[R] one (R := R) (A := H) := by
  rfl

/-- The submodule `rightCoinvariants R H M` is invariant under `twist` and `twistInv`. -/
instance instIsHomSubmoduleRightCoinvariants : IsHomSubmodule R (rightCoinvariants R H M) where
  twist_mem' m hm := by
    rw [mem_rightCoinvariants] at hm ⊢
    rw [coactRight_twist_apply, hm, twist_tmul, twist_one, twist_twistInv, twistInv_twist]
  twistInv_mem' m hm := by
    rw [mem_rightCoinvariants] at hm ⊢
    rw [coactRight_twistInv_apply, hm, twistInv_tmul, twistInv_one]

end RightComodule

section RightComoduleAlgebra

variable {A : Type*} [AddCommGroup A] [Module R A] [RightHomComoduleAlgebra R H A]

/-- The Hom-unit `one` of a right `H`-Hom-comodule algebra `A` is right coinvariant. -/
theorem one_mem_rightCoinvariants :
    one (R := R) (A := A) ∈ rightCoinvariants R H A := by
  rw [mem_rightCoinvariants, coactRight_one, twistInv_one]

/-- Right coinvariants of a right `H`-Hom-comodule algebra `A` are closed under `hmul`. -/
theorem hmul_mem_rightCoinvariants {a b : A}
    (ha : a ∈ rightCoinvariants R H A) (hb : b ∈ rightCoinvariants R H A) :
    hmul R a b ∈ rightCoinvariants R H A := by
  rw [mem_rightCoinvariants] at ha hb ⊢
  rw [coactRight_hmul, ha, hb, hmul_tmul, one_hmul, twist_one, hmul_twistInv]

end RightComoduleAlgebra

/-- An element `h` of a monoidal Hom-bialgebra `H` is left coinvariant over itself if and only if
`h = counit h • one`. -/
theorem mem_leftCoinvariants_self_iff (h : H) :
    h ∈ leftCoinvariants R H H ↔ h = counit (R := R) h • one (R := R) (A := H) := by
  rw [mem_leftCoinvariants, coactLeft_self]
  constructor
  · intro hh
    have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hr
    rw [hh] at hr
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
      counit_twistInv_apply] at hr
    apply (twistInv (R := R) (M := H)).injective
    rw [← hr, map_smul, twistInv_one]
  · intro hh
    rw [hh, map_smul, comul_one_apply, map_smul, twistInv_one, TensorProduct.tmul_smul]

/-- The left coinvariants of a monoidal Hom-bialgebra `H` over itself equal `R · one`. -/
theorem leftCoinvariants_self_eq_span_one :
    leftCoinvariants R H H = Submodule.span R {one (R := R) (A := H)} := by
  ext h
  rw [mem_leftCoinvariants_self_iff, Submodule.mem_span_singleton]
  refine ⟨fun hh ↦ ⟨counit (R := R) h, hh.symm⟩, ?_⟩
  rintro ⟨r, rfl⟩
  rw [map_smul, counit_one_apply, smul_eq_mul, mul_one]

/-- An element `h` of a monoidal Hom-bialgebra `H` is right coinvariant over itself if and only if
`h = counit h • one`. -/
theorem mem_rightCoinvariants_self_iff (h : H) :
    h ∈ rightCoinvariants R H H ↔ h = counit (R := R) h • one (R := R) (A := H) := by
  rw [mem_rightCoinvariants, coactRight_self]
  constructor
  · intro hh
    have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hl
    rw [hh] at hl
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
      counit_twistInv_apply] at hl
    apply (twistInv (R := R) (M := H)).injective
    rw [← hl, map_smul, twistInv_one]
  · intro hh
    rw [hh, map_smul, comul_one_apply, map_smul, twistInv_one, TensorProduct.smul_tmul']

/-- The right coinvariants of a monoidal Hom-bialgebra `H` over itself equal `R · one`. -/
theorem rightCoinvariants_self_eq_span_one :
    rightCoinvariants R H H = Submodule.span R {one (R := R) (A := H)} := by
  ext h
  rw [mem_rightCoinvariants_self_iff, Submodule.mem_span_singleton]
  refine ⟨fun hh ↦ ⟨counit (R := R) h, hh.symm⟩, ?_⟩
  rintro ⟨r, rfl⟩
  rw [map_smul, counit_one_apply, smul_eq_mul, mul_one]

end CoinvariantsBasic

end MonoidalHom
