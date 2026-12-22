module

public import PaperLib.Algebra.Coalgebra.Basic
public import Mathlib.Algebra.DualNumber
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Basic
public import TauCeti.LinearAlgebra.TensorCoalgebra.Primitives
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Data.Sym.Basic

/-!
# Functorial Tensor-Coalgebra Maps, Primitives, Group-Like Rigidity, and Subcoalgebras

This module develops functoriality, `(1, 1)`-skew-primitive and group-like classifications, and
bounded-length and cocommutative symmetric tensor subcoalgebras for `TauCeti.ReducedTensorWords`
and `TauCeti.TensorWords`.

## Main declarations

- `TauCeti.TensorWords.instCoaugmented`, `TauCeti.TensorWords.mapCoalgHom`,
  `TauCeti.ReducedTensorWords.mapEquiv`, `TauCeti.TensorWords.mapCoalgEquiv`,
  `TauCeti.TensorWords.ofLetter`, `TauCeti.TensorWords.letter`,
  `TauCeti.TensorWords.skewPrimitive_one_eq_range_ofLetter`, `TauCeti.TensorWords.primitiveEquiv`.
- `TensorPower.projective`, `TauCeti.TensorWords.isGroupLikeElem_iff_eq_one`,
  `TauCeti.TensorWords.dualNumberEpsGroupLikeWitness`.
- `TauCeti.TensorWords.filtration`, `TauCeti.TensorWords.filtrationSubcoalgebra`,
  `TauCeti.TensorWords.symmetricSubmodule`,
  `TauCeti.TensorWords.comm_comul_of_mem_symmetricSubmodule`,
  `TauCeti.TensorWords.symmetricSubcoalgebra`, `TauCeti.TensorWords.nonSymmetricFinTwoWitness`.

## References

* Felix Lotter, Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals*,
  arXiv:2412.11283 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum TensorProduct

/-! ### 1. Functorial coalgebra maps, equivalences, and skew-primitive classification -/

namespace TauCeti

namespace ReducedTensorWords

section MapEquiv

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Any `R`-linear equivalence `e : M ≃ₗ[R] N` induces a letterwise `R`-linear equivalence
`ReducedTensorWords.mapEquiv e : ReducedTensorWords R M ≃ₗ[R] ReducedTensorWords R N`. -/
noncomputable def mapEquiv (e : M ≃ₗ[R] N) :
    ReducedTensorWords R M ≃ₗ[R] ReducedTensorWords R N :=
  LinearEquiv.ofLinearMap (ReducedTensorWords.map (R := R) e.toLinearMap)
    (ReducedTensorWords.map (R := R) e.symm.toLinearMap)
    (LinearMap.ext (map_map_symm R e)) (LinearMap.ext (map_symm_map R e))

/-- The underlying linear map of `ReducedTensorWords.mapEquiv e` is
`ReducedTensorWords.map e.toLinearMap`. -/
theorem mapEquiv_def (e : M ≃ₗ[R] N) :
    (mapEquiv e).toLinearMap = ReducedTensorWords.map (R := R) e.toLinearMap := (rfl)

/-- Pointwise evaluation of `ReducedTensorWords.mapEquiv e` coincides with
`ReducedTensorWords.map e.toLinearMap`. -/
@[simp, grind =] theorem mapEquiv_apply (e : M ≃ₗ[R] N) (w : ReducedTensorWords R M) :
    mapEquiv e w = ReducedTensorWords.map (R := R) e.toLinearMap w := (rfl)

/-- Inverse evaluation of `ReducedTensorWords.mapEquiv e` coincides with
`ReducedTensorWords.map e.symm.toLinearMap`. -/
@[grind =] theorem mapEquiv_symm_apply (e : M ≃ₗ[R] N) (w : ReducedTensorWords R N) :
    (mapEquiv e).symm w = ReducedTensorWords.map (R := R) e.symm.toLinearMap w := (rfl)

/-- The inverse of `ReducedTensorWords.mapEquiv e` equals `ReducedTensorWords.mapEquiv e.symm`. -/
@[simp] theorem mapEquiv_symm (e : M ≃ₗ[R] N) : (mapEquiv e).symm = mapEquiv e.symm :=
  LinearEquiv.ext fun _ ↦ rfl

/-- `ReducedTensorWords.mapEquiv` sends the identity linear equivalence to the identity. -/
@[simp] theorem mapEquiv_refl :
    mapEquiv (LinearEquiv.refl R M) = LinearEquiv.refl R (ReducedTensorWords R M) :=
  LinearEquiv.ext fun w ↦ by simp [mapEquiv_apply]

/-- `ReducedTensorWords.mapEquiv` preserves composition of linear equivalences. -/
@[simp] theorem mapEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  LinearEquiv.ext fun w ↦ by
    simp only [mapEquiv_apply, LinearEquiv.trans_apply]
    change ReducedTensorWords.map (R := R) (e₂.toLinearMap ∘ₗ e₁.toLinearMap) w = _
    rw [map_comp, LinearMap.comp_apply]

/-- `ReducedTensorWords.mapEquiv e` commutes with reduced deconcatenation. -/
theorem deconcatenation_comp_mapEquiv (e : M ≃ₗ[R] N) :
    deconcatenation R N ∘ₗ (mapEquiv e).toLinearMap =
      TensorProduct.map (mapEquiv e).toLinearMap (mapEquiv e).toLinearMap ∘ₗ
        deconcatenation R M :=
  deconcatenation_natural R e.toLinearMap

/-- Pointwise commutation of `ReducedTensorWords.mapEquiv e` with reduced deconcatenation. -/
theorem deconcatenation_mapEquiv (e : M ≃ₗ[R] N) (w : ReducedTensorWords R M) :
    deconcatenation R N (mapEquiv e w) =
      TensorProduct.map (mapEquiv e).toLinearMap (mapEquiv e).toLinearMap
        (deconcatenation R M w) :=
  LinearMap.congr_fun (deconcatenation_comp_mapEquiv e) w

end MapEquiv

end ReducedTensorWords

namespace TensorWords

section FunctorialityAndLetters

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

variable (R M) in
/-- Canonical `Coalgebra.Coaugmented` instance on `TensorWords R M` via `coaugmentation R M`. -/
noncomputable instance instCoaugmented : Coalgebra.Coaugmented R (TensorWords R M) where
  coaug := coaugmentation R M

variable (R M) in
/-- The `Coalgebra.Coaugmented.coaug` morphism on `TensorWords R M` is `coaugmentation R M`. -/
@[simp] theorem coaug_eq_coaugmentation :
    Coalgebra.Coaugmented.coaug (R := R) (C := TensorWords R M) = coaugmentation R M := (rfl)

variable (R M) in
/-- The coaugmentation unit of `TensorWords R M` is the empty word `1`. -/
@[simp] theorem coaugUnit_eq_one :
    Coalgebra.coaugUnit R (TensorWords R M) = (1 : TensorWords R M) := by
  rw [Coalgebra.coaugUnit_def, coaug_eq_coaugmentation, coaugmentation_apply, _root_.map_one]

/-- Functorial `R`-coalgebra homomorphism `TensorWords.mapCoalgHom f` applying `f : M →ₗ[R] N`
letterwise to every tensor word. -/
noncomputable def mapCoalgHom (f : M →ₗ[R] N) : TensorWords R M →ₗc[R] TensorWords R N where
  toLinearMap := map f
  counit_comp := counit_comp_map f
  map_comp_comul := (deconcatenation_natural f).symm

/-- The underlying linear map of `TensorWords.mapCoalgHom f` is `TensorWords.map f`. -/
theorem mapCoalgHom_def (f : M →ₗ[R] N) :
    (mapCoalgHom f : TensorWords R M →ₗ[R] TensorWords R N) = map f := (rfl)

/-- Pointwise evaluation of `TensorWords.mapCoalgHom f` coincides with `TensorWords.map f`. -/
@[simp, grind =] theorem mapCoalgHom_apply (f : M →ₗ[R] N) (w : TensorWords R M) :
    mapCoalgHom f w = map f w := (rfl)

/-- Functoriality of `TensorWords.mapCoalgHom` on the identity map. -/
@[simp] theorem mapCoalgHom_id :
    mapCoalgHom (LinearMap.id : M →ₗ[R] M) = CoalgHom.id R (TensorWords R M) :=
  CoalgHom.linearMapOfClass_injective map_id

/-- Functoriality of `TensorWords.mapCoalgHom` under composition of linear maps. -/
@[simp] theorem mapCoalgHom_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    mapCoalgHom (g ∘ₗ f) = (mapCoalgHom g).comp (mapCoalgHom f) :=
  CoalgHom.linearMapOfClass_injective (map_comp g f)

/-- `TensorWords.mapCoalgHom f` intertwines the canonical coaugmentations of `TensorWords R M`
and `TensorWords R N`. -/
@[simp] theorem mapCoalgHom_comp_coaugmentation (f : M →ₗ[R] N) :
    (mapCoalgHom f).comp (coaugmentation R M) = coaugmentation R N :=
  CoalgHom.ext_of_ring (by simp [_root_.map_one])

/-- Letterwise `R`-coalgebra equivalence `TensorWords R M ≃ₗc[R] TensorWords R N` induced by
`e : M ≃ₗ[R] N`. -/
noncomputable def mapCoalgEquiv (e : M ≃ₗ[R] N) : TensorWords R M ≃ₗc[R] TensorWords R N :=
  CoalgEquiv.ofCoalgHom (mapCoalgHom e.toLinearMap) (mapCoalgHom e.symm.toLinearMap)
    (by rw [← mapCoalgHom_comp, LinearEquiv.comp_symm, mapCoalgHom_id])
    (by rw [← mapCoalgHom_comp, LinearEquiv.symm_comp, mapCoalgHom_id])

/-- The underlying coalgebra homomorphism of `mapCoalgEquiv e` is `mapCoalgHom e.toLinearMap`. -/
theorem mapCoalgEquiv_def (e : M ≃ₗ[R] N) :
    (mapCoalgEquiv e).toCoalgHom = mapCoalgHom e.toLinearMap := (rfl)

/-- Pointwise evaluation of `mapCoalgEquiv e` coincides with `TensorWords.map e.toLinearMap`. -/
@[simp, grind =] theorem mapCoalgEquiv_apply (e : M ≃ₗ[R] N) (w : TensorWords R M) :
    mapCoalgEquiv e w = map e.toLinearMap w := (rfl)

/-- Inverse evaluation of `mapCoalgEquiv e` coincides with `TensorWords.map e.symm.toLinearMap`.
-/
@[grind =] theorem mapCoalgEquiv_symm_apply (e : M ≃ₗ[R] N) (w : TensorWords R N) :
    (mapCoalgEquiv e).symm w = map e.symm.toLinearMap w := (rfl)

/-- The inverse of `mapCoalgEquiv e` equals `mapCoalgEquiv e.symm`. -/
@[simp] theorem mapCoalgEquiv_symm (e : M ≃ₗ[R] N) :
    (mapCoalgEquiv e).symm = mapCoalgEquiv e.symm := CoalgEquiv.ext fun _ ↦ rfl

/-- `mapCoalgEquiv` sends the identity linear equivalence to `CoalgEquiv.refl`. -/
@[simp] theorem mapCoalgEquiv_refl :
    mapCoalgEquiv (LinearEquiv.refl R M) = CoalgEquiv.refl R (TensorWords R M) :=
  CoalgEquiv.ext fun w ↦ by simp [mapCoalgEquiv_apply]

/-- `mapCoalgEquiv` preserves composition of linear equivalences. -/
@[simp] theorem mapCoalgEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    mapCoalgEquiv (e₁.trans e₂) = (mapCoalgEquiv e₁).trans (mapCoalgEquiv e₂) :=
  CoalgEquiv.ext fun w ↦ by
    simp only [mapCoalgEquiv_apply, CoalgEquiv.trans_apply]
    change map (e₂.toLinearMap ∘ₗ e₁.toLinearMap) w = _
    rw [map_comp, LinearMap.comp_apply]

variable (R M) in
/-- Coaugmented single-letter inclusion `ofLetter R M : M →ₗ[R] TensorWords R M`. -/
noncomputable def ofLetter : M →ₗ[R] TensorWords R M :=
  reducedInclusion R M ∘ₗ ReducedTensorWords.ofLetter R M

variable (R M) in
/-- Definitional unfolding of `TauCeti.TensorWords.ofLetter`. -/
theorem ofLetter_def : ofLetter R M = reducedInclusion R M ∘ₗ ReducedTensorWords.ofLetter R M :=
  (rfl)

/-- Embedding `ReducedTensorWords.ofLetter R M m` via `reducedInclusion R M` equals
`ofLetter R M m`. -/
@[simp, grind =] theorem ofLetter_apply_eq_reducedInclusion (m : M) :
    reducedInclusion R M (ReducedTensorWords.ofLetter R M m) = ofLetter R M m := (rfl)

/-- `ofLetter R M m` embeds `m` into the length-`1` summand via `(oneEquiv R M).symm`. -/
theorem ofLetter_eq_of_one (m : M) :
    ofLetter R M m = of R M 1 ((TauCeti.TensorPower.oneEquiv R M).symm m) := by
  rw [ofLetter_def, LinearMap.comp_apply, ReducedTensorWords.ofLetter_eq_of_tprod,
    reducedInclusion_of, TauCeti.TensorPower.oneEquiv_symm_apply]; rfl

/-- `ofLetter R M m` equals the single-letter pure tensor word `of R M 1 (tprod R fun _ ↦ m)`. -/
theorem ofLetter_eq_of_tprod (m : M) :
    ofLetter R M m = of R M 1 (PiTensorProduct.tprod R fun _ : Fin 1 ↦ m) := by
  rw [ofLetter_eq_of_one, TauCeti.TensorPower.oneEquiv_symm_apply]

/-- `reducedProjection R M` sends `ofLetter R M m` to `ReducedTensorWords.ofLetter R M m`. -/
@[simp] theorem reducedProjection_ofLetter (m : M) :
    reducedProjection R M (ofLetter R M m) = ReducedTensorWords.ofLetter R M m := by
  rw [ofLetter_def, LinearMap.comp_apply, reducedProjection_reducedInclusion]

variable (R M) in
/-- Coaugmented single-letter projection `letter R M : TensorWords R M →ₗ[R] M`. -/
noncomputable def letter : TensorWords R M →ₗ[R] M :=
  ReducedTensorWords.letter R M ∘ₗ reducedProjection R M

variable (R M) in
/-- Definitional unfolding of `TauCeti.TensorWords.letter`. -/
theorem letter_def : letter R M = ReducedTensorWords.letter R M ∘ₗ reducedProjection R M := (rfl)

/-- `letter R M w` extracts the length-`1` component via `TauCeti.TensorPower.oneEquiv`. -/
theorem letter_apply (w : TensorWords R M) :
    letter R M w = TauCeti.TensorPower.oneEquiv R M (component R M 1 w) := by
  rw [letter_def, LinearMap.comp_apply, ReducedTensorWords.letter_apply,
    component_reducedProjection R M 1 w]; rfl

/-- `letter R M` is a left inverse to `ofLetter R M`. -/
@[simp, grind =] theorem letter_comp_ofLetter : letter R M ∘ₗ ofLetter R M = LinearMap.id := by
  ext m
  rw [LinearMap.comp_apply, LinearMap.id_apply, letter_def, LinearMap.comp_apply,
    reducedProjection_ofLetter, ReducedTensorWords.letter_ofLetter]

/-- `letter R M` retracts `ofLetter R M` on every element `m : M`. -/
@[simp, grind =] theorem letter_ofLetter (m : M) : letter R M (ofLetter R M m) = m :=
  LinearMap.congr_fun letter_comp_ofLetter m

/-- `letter R M` annihilates the empty word `1 : TensorWords R M`. -/
@[simp] theorem letter_one : letter R M (1 : TensorWords R M) = 0 := by
  rw [letter_def, LinearMap.comp_apply, reducedProjection_one, map_zero]

/-- `letter R M` restricted along `reducedInclusion R M` agrees with
`ReducedTensorWords.letter R M`. -/
@[simp] theorem letter_reducedInclusion (w : ReducedTensorWords R M) :
    letter R M (reducedInclusion R M w) = ReducedTensorWords.letter R M w := by
  rw [letter_def, LinearMap.comp_apply, reducedProjection_reducedInclusion]

/-- Naturality of `ofLetter` under `TensorWords.map f`. -/
@[simp] theorem map_ofLetter (f : M →ₗ[R] N) (m : M) :
    map f (ofLetter R M m) = ofLetter R N (f m) := by
  rw [ofLetter_def, ofLetter_def, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (map f), map_comp_reducedInclusion, LinearMap.comp_apply,
    ReducedTensorWords.map_ofLetter]

/-- Naturality of `letter` under `TensorWords.map f`. -/
@[simp] theorem letter_comp_map (f : M →ₗ[R] N) :
    letter R N ∘ₗ map f = f ∘ₗ letter R M := by
  refine linearMap_ext R M fun n x ↦ ?_
  simp only [LinearMap.comp_apply, map_of_tprod, letter_apply]
  by_cases hn : n = 1
  · subst hn; simp
  · rw [component_of_of_ne R N hn, component_of_of_ne R M hn, map_zero, map_zero, map_zero]

/-- Evaluating `TensorWords.counit R M` on `ofLetter R M m` yields `0`. -/
@[simp, grind =] theorem counit_ofLetter (m : M) :
    counit R M (ofLetter R M m) = 0 := by
  rw [ofLetter_def, LinearMap.comp_apply, counit_reducedInclusion]

/-- Evaluating `Coalgebra.counit` on `ofLetter R M m` gives `0`. -/
@[grind =] theorem coalgebraCounit_ofLetter (m : M) :
    Coalgebra.counit (R := R) (ofLetter R M m) = 0 := by
  rw [counit_eq_counit, counit_ofLetter]

/-- Evaluating `deconcatenation R M` on `ofLetter R M m` yields
`1 ⊗ₜ ofLetter R M m + ofLetter R M m ⊗ₜ 1`. -/
@[simp, grind =] theorem deconcatenation_ofLetter (m : M) :
    deconcatenation R M (ofLetter R M m) =
      (1 : TensorWords R M) ⊗ₜ[R] ofLetter R M m +
        ofLetter R M m ⊗ₜ[R] (1 : TensorWords R M) := by
  rw [ofLetter_eq_of_one, deconcatenation_of_length_one]

/-- Evaluating `Coalgebra.comul` on `ofLetter R M m` yields `1 ⊗ₜ ofLetter m + ofLetter m ⊗ₜ 1`. -/
@[grind =] theorem comul_ofLetter (m : M) :
    Coalgebra.comul (R := R) (ofLetter R M m) =
      (1 : TensorWords R M) ⊗ₜ[R] ofLetter R M m +
        ofLetter R M m ⊗ₜ[R] (1 : TensorWords R M) :=
  deconcatenation_ofLetter m

/-- Every single-letter word `ofLetter R M m` is `(1, 1)`-skew-primitive in `TensorWords R M`. -/
theorem isPrimitiveElem_ofLetter (m : M) :
    Coalgebra.IsSkewPrimitiveElem R (1 : TensorWords R M) 1 (ofLetter R M m) :=
  ⟨coalgebraCounit_ofLetter m, comul_ofLetter m⟩

/-- The linear range of `ofLetter R M` coincides with the length-`1` summand `range (of R M 1)`. -/
theorem range_ofLetter_eq_range_of_one :
    LinearMap.range (ofLetter R M) = LinearMap.range (of R M 1) := by
  ext x; simp only [LinearMap.mem_range]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨(TauCeti.TensorPower.oneEquiv R M).symm m, by rwa [← ofLetter_eq_of_one]⟩,
    fun ⟨z, hz⟩ ↦ ⟨TauCeti.TensorPower.oneEquiv R M z,
      by rwa [ofLetter_eq_of_one, LinearEquiv.symm_apply_apply]⟩⟩

end FunctorialityAndLetters

section PrimitivesOverRing

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- On `reducedInclusion R M w`, `Coalgebra.reducedComul` agrees with reduced deconcatenation. -/
theorem reducedComul_reducedInclusion (w : ReducedTensorWords R M) :
    Coalgebra.reducedComul R (TensorWords R M) (reducedInclusion R M w) =
      TensorProduct.map (reducedInclusion R M) (reducedInclusion R M)
        (ReducedTensorWords.deconcatenation R M w) := by
  rw [Coalgebra.reducedComul_apply, coaugUnit_eq_one, comul_eq_deconcatenation,
    deconcatenation_comp_reducedInclusion_apply]; abel

/-- Over any commutative ring `R`, `x : TensorWords R M` is `(1, 1)`-skew-primitive iff
`x ∈ LinearMap.range (ofLetter R M)`. -/
theorem isSkewPrimitiveElem_one_iff {x : TensorWords R M} :
    Coalgebra.IsSkewPrimitiveElem R (1 : TensorWords R M) 1 x ↔
      x ∈ LinearMap.range (ofLetter R M) := by
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ isPrimitiveElem_ofLetter m⟩
  have hx' : Coalgebra.IsSkewPrimitiveElem R (Coalgebra.coaugUnit R (TensorWords R M))
      (Coalgebra.coaugUnit R (TensorWords R M)) x := by rwa [coaugUnit_eq_one]
  obtain ⟨hker, hred⟩ := (Coalgebra.isSkewPrimitiveElem_coaugUnit_iff R (TensorWords R M)).mp hx'
  obtain ⟨w, rfl⟩ := (ker_counit R M).le hker
  rw [reducedComul_reducedInclusion] at hred
  have hproj := congrArg (TensorProduct.map (reducedProjection R M) (reducedProjection R M)) hred
  rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
    reducedProjection_comp_reducedInclusion, TensorProduct.map_id, LinearMap.id_apply,
    map_zero] at hproj
  obtain ⟨m, rfl⟩ := (ReducedTensorWords.deconcatenation_eq_zero_iff R M).mp hproj
  exact ⟨m, rfl⟩

/-- Over any commutative ring `R`, `Coalgebra.skewPrimitive R (1 : TensorWords R M) 1` equals
`LinearMap.range (ofLetter R M)`. -/
theorem skewPrimitive_one_eq_range_ofLetter :
    Coalgebra.skewPrimitive R (1 : TensorWords R M) 1 = LinearMap.range (ofLetter R M) := by
  ext x; rw [Coalgebra.mem_skewPrimitive, isSkewPrimitiveElem_one_iff]

/-- Over any commutative ring `R`, `ofLetter R M` restricts to an `R`-linear equivalence
`M ≃ₗ[R] Coalgebra.skewPrimitive R (1 : TensorWords R M) 1` with inverse `letter R M`. -/
noncomputable def primitiveEquiv :
    M ≃ₗ[R] Coalgebra.skewPrimitive R (1 : TensorWords R M) 1 where
  toFun m := ⟨ofLetter R M m, Coalgebra.mem_skewPrimitive.mpr (isPrimitiveElem_ofLetter m)⟩
  map_add' x y := Subtype.ext (map_add (ofLetter R M) x y)
  map_smul' r x := Subtype.ext (map_smul (ofLetter R M) r x)
  invFun x := letter R M x.val
  left_inv m := letter_ofLetter m
  right_inv x := by
    obtain ⟨m, hm⟩ :=
        (isSkewPrimitiveElem_one_iff R M).mp (Coalgebra.mem_skewPrimitive.mp x.property)
    apply Subtype.ext
    change ofLetter R M (letter R M x.val) = x.val
    rw [← hm, letter_ofLetter]

/-- Definitional forward action of `primitiveEquiv R M` on `m : M`. -/
theorem primitiveEquiv_def (m : M) :
    primitiveEquiv R M m =
      ⟨ofLetter R M m, Coalgebra.mem_skewPrimitive.mpr (isPrimitiveElem_ofLetter m)⟩ := (rfl)

/-- Coercing `primitiveEquiv R M m` back to `TensorWords R M` yields `ofLetter R M m`. -/
@[simp, grind =] theorem coe_primitiveEquiv_apply (m : M) :
    (primitiveEquiv R M m : TensorWords R M) = ofLetter R M m := (rfl)

/-- Inverse evaluation of `primitiveEquiv R M` extracts the single-letter projection
`letter R M x.1`. -/
@[simp, grind =] theorem primitiveEquiv_symm_apply
    (x : Coalgebra.skewPrimitive R (1 : TensorWords R M) 1) :
    (primitiveEquiv R M).symm x = letter R M x.val := (rfl)

end PrimitivesOverRing

end TensorWords

end TauCeti

/-! ### 2. Group-like rigidity over reduced semirings and nilpotent counterexample -/

namespace TensorPower

/-- For any projective `R`-module `M` over a commutative semiring `R`, every tensor power
`TensorPower R n M` is projective over `R`. -/
instance projective {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module.Projective R M] (n : ℕ) : Module.Projective R (TensorPower R n M) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  have hfree : Module.Projective R (TensorPower R n (M →₀ R)) :=
    Module.Projective.of_basis (Basis.piTensorProduct fun _ : Fin n ↦ Finsupp.basisSingleOne)
  refine Module.Projective.of_split (PiTensorProduct.map fun _ : Fin n ↦ s)
    (PiTensorProduct.map fun _ : Fin n ↦ Finsupp.linearCombination R id) ?_
  rw [← PiTensorProduct.map_comp]; simp only [hs, PiTensorProduct.map_id]

end TensorPower

namespace TauCeti.TensorWords

section GroupLikeRigidity

/-- Over a reduced commutative semiring `R`, if `M` is projective over `R`, then
`x : TensorWords R M` is group-like if and only if `x = 1`. -/
theorem isGroupLikeElem_iff_eq_one {R M : Type*} [CommSemiring R] [IsReduced R]
    [AddCommMonoid M] [Module R M] [Module.Projective R M] {x : TensorWords R M} :
    IsGroupLikeElem R x ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ isGroupLikeElem_one R M⟩
  classical
  have h0 : component R M 0 x = component R M 0 1 :=
    (TensorPower.algebraMap₀ (R := R) (M := M)).symm.injective <| by
      rw [← counit_apply, ← counit_apply, ← counit_eq_counit]
      exact hx.counit_eq_one.trans (counit_one R M).symm
  let S := x.support.filter (0 < ·)
  by_cases hS : S.Nonempty
  · let N := S.max' hS
    have hNmem : N ∈ S := Finset.max'_mem S hS
    have hNpos : 0 < N := (Finset.mem_filter.mp hNmem).2
    have hxN : component R M N x ≠ 0 := by
      rw [component_apply]; exact (DFinsupp.mem_support_toFun x N).mp (Finset.mem_filter.mp hNmem).1
    have h2N : component R M (N + N) x = 0 := by
      rw [component_apply]; by_contra hne
      have hle := Finset.le_max' S (N + N)
        (Finset.mem_filter.mpr ⟨(DFinsupp.mem_support_toFun x (N + N)).mpr hne, by omega⟩)
      omega
    have hcomul : component R M N x ⊗ₜ[R] component R M N x = 0 := by
      have h1 := LinearMap.congr_fun (map_component_comp_deconcatenation R M N N) x
      simpa only [LinearMap.comp_apply, ← comul_eq_deconcatenation, hx.comul_eq_tmul_self,
        TensorProduct.map_tmul, h2N, map_zero] using h1
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero R hxN
    let B : (TensorPower R N M ⊗[R] TensorPower R N M) →ₗ[R] R :=
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map φ φ
    have hsq : φ (component R M N x) ^ 2 = 0 := by
      have hb : B (component R M N x ⊗ₜ[R] component R M N x) = 0 := by rw [hcomul, map_zero]
      simpa [B, pow_two] using hb
    exact False.elim (hφ (IsNilpotent.eq_zero ⟨2, hsq⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine DirectSum.ext_component R fun k ↦ ?_
    rw [← DirectSum.apply_eq_component R x k, ← DirectSum.apply_eq_component R 1 k,
      ← component_apply, ← component_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h0
    · rw [one_eq_of_zero, component_of_of_ne R M hk.ne, component_apply]
      by_contra hne
      have hmem : k ∈ S := Finset.mem_filter.mpr ⟨(DFinsupp.mem_support_toFun x k).mpr hne, hk⟩
      rw [hS] at hmem; exact Finset.notMem_empty k hmem

/-- Nontrivial group-like element `1 + ofLetter (DualNumber ℤ) (DualNumber ℤ) DualNumber.eps` over
`ℤ[ε]/(ε²)`. -/
noncomputable def dualNumberEpsGroupLikeWitness : TensorWords (DualNumber ℤ) (DualNumber ℤ) :=
  1 + ofLetter (DualNumber ℤ) (DualNumber ℤ) DualNumber.eps

/-- Definitional expansion of `dualNumberEpsGroupLikeWitness`. -/
theorem dualNumberEpsGroupLikeWitness_def :
    dualNumberEpsGroupLikeWitness =
      1 + ofLetter (DualNumber ℤ) (DualNumber ℤ) DualNumber.eps := (rfl)

/-- Over `DualNumber ℤ`, `1 + ofLetter (DualNumber ℤ) (DualNumber ℤ) DualNumber.eps` is group-like.
-/
theorem isGroupLikeElem_dualNumberEpsGroupLikeWitness :
    IsGroupLikeElem (DualNumber ℤ) dualNumberEpsGroupLikeWitness := by
  let R := DualNumber ℤ
  let z := ofLetter R R DualNumber.eps
  have hzz : z ⊗ₜ[R] z = (0 : TensorWords R R ⊗[R] TensorWords R R) := by
    have hz_smul : z = (DualNumber.eps : R) • ofLetter R R (1 : R) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hz_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul,
      DualNumber.eps_mul_eps, zero_smul, TensorProduct.zero_tmul]
  refine ⟨?_, ?_⟩
  · change Coalgebra.counit (R := R) (1 + z) = 1
    rw [map_add, counit_eq_counit, counit_one, counit_ofLetter, add_zero]
  · change Coalgebra.comul (R := R) (1 + z) = (1 + z) ⊗ₜ[R] (1 + z)
    rw [map_add, comul_eq_deconcatenation, deconcatenation_one, ← comul_eq_deconcatenation,
      comul_ofLetter, TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.add_tmul,
      hzz, add_zero]; abel

/-- Over `DualNumber ℤ`, `1 + ofLetter (DualNumber ℤ) (DualNumber ℤ) DualNumber.eps ≠ 1`. -/
theorem dualNumberEpsGroupLikeWitness_ne_one : dualNumberEpsGroupLikeWitness ≠ 1 := by
  intro h
  have hl := congrArg (letter (DualNumber ℤ) (DualNumber ℤ)) h
  rw [dualNumberEpsGroupLikeWitness_def, map_add, letter_one, zero_add, letter_ofLetter] at hl
  have hsnd := congrArg TrivSqZeroExt.snd hl
  simp at hsnd

end GroupLikeRigidity

/-! ### 3. Coaugmented length filtration and cocommutative symmetric tensor subcoalgebra -/

section FiltrationAndSymmetric

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The `n`-th coaugmented length filtration submodule `⨆ k ≤ n, LinearMap.range (of R M k)`. -/
noncomputable def filtration (n : ℕ) : Submodule R (TensorWords R M) :=
  ⨆ (k : ℕ) (_ : k ≤ n), LinearMap.range (of R M k)

/-- Definitional formula for `filtration R M n` as a bounded supremum of homogeneous summands. -/
theorem filtration_def (n : ℕ) :
    filtration R M n = ⨆ (k : ℕ) (_ : k ≤ n), LinearMap.range (of R M k) := (rfl)

/-- Every homogeneous tensor word of length `k ≤ n` belongs to `filtration R M n`. -/
theorem of_mem_filtration {k n : ℕ} (hk : k ≤ n) (z : TensorPower R k M) :
    of R M k z ∈ filtration R M n :=
  Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk ⟨z, rfl⟩)

/-- `filtration R M n ≤ p` iff `p` contains `LinearMap.range (of R M k)` for all `k ≤ n`. -/
theorem filtration_le_iff {n : ℕ} {p : Submodule R (TensorWords R M)} :
    filtration R M n ≤ p ↔ ∀ k ≤ n, LinearMap.range (of R M k) ≤ p := by
  rw [filtration_def, iSup₂_le_iff]

/-- The coaugmented length filtration is monotone in `n`. -/
theorem filtration_mono : Monotone (filtration R M) :=
  fun _ _ hmn ↦ biSup_mono fun _ hk ↦ hk.trans hmn

/-- The `0`-th length filtration step `filtration R M 0` equals `R ∙ 1`. -/
@[simp] theorem filtration_zero : filtration R M 0 = R ∙ (1 : TensorWords R M) := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr <| by
    rw [one_eq_of_zero]; exact of_mem_filtration R M le_rfl _)
  rw [filtration_le_iff]
  rintro k hk _ ⟨z, rfl⟩
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  exact Submodule.mem_span_singleton.mpr ⟨(TensorPower.algebraMap₀ (R := R) (M := M)).symm z, by
    rw [← Algebra.algebraMap_eq_smul_one, algebraMap_apply, LinearEquiv.apply_symm_apply]⟩

/-- `x ∈ filtration R M n` iff all components of length `k > n` vanish. -/
@[simp, grind =] theorem mem_filtration_iff {n : ℕ} {x : TensorWords R M} :
    x ∈ filtration R M n ↔ ∀ k : ℕ, n < k → component R M k x = 0 := by
  classical
  refine ⟨fun hx k hk ↦ ?_, fun hx ↦ ?_⟩
  · have hle : filtration R M n ≤ LinearMap.ker (component R M k) := by
      rw [filtration_le_iff]; rintro m hm _ ⟨z, rfl⟩; exact component_of_of_ne R M (by omega) z
    exact hle hx
  · have hsum : ∑ k ∈ x.support, of R M k (x k) = x := by
      simpa only [of_def, DirectSum.lof_eq_of] using DirectSum.sum_support_of x
    rw [← hsum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : k ≤ n
    · exact of_mem_filtration R M hk _
    · rw [← component_apply, hx k (by omega), map_zero]; exact Submodule.zero_mem _

/-- The coaugmented length filtration is exhaustive: `⨆ n, filtration R M n = ⊤`. -/
theorem iSup_filtration_eq_top : ⨆ n : ℕ, filtration R M n = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← iSup_range_of]
  refine iSup_le fun k ↦ le_iSup_of_le k ?_
  rintro _ ⟨z, rfl⟩; exact of_mem_filtration R M le_rfl z

/-- Every tensor word `x : TensorWords R M` lies in `filtration R M n` for some `n : ℕ`. -/
theorem exists_mem_filtration (x : TensorWords R M) : ∃ n : ℕ, x ∈ filtration R M n := by
  have hx : x ∈ ⨆ n : ℕ, filtration R M n := by rw [iSup_filtration_eq_top]; trivial
  exact (Submodule.mem_iSup_of_directed _ (filtration_mono R M).directed_le).mp hx

private lemma deconcatenationComponent_eq_sum (n : ℕ) (z : TensorPower R n M) :
    deconcatenationComponent R M n z =
      ∑ i : Fin (n + 1),
        TensorProduct.map (of R M i.val) (of R M (n - i.val))
          (TensorPower.splitAt R M n i.val (by have := i.isLt; omega) z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, deconcatenationComponent_tprod, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul, TensorPower.splitAt_tprod, TensorProduct.map_tmul]
  | add u v hu hv =>
    rw [map_add, hu, hv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, map_add]

/-- Comultiplication maps `filtration R M n` into `filtration R M n ⊗[R] filtration R M n`. -/
theorem comul_mem_range_filtration {n : ℕ} {x : TensorWords R M} (hx : x ∈ filtration R M n) :
    Coalgebra.comul (R := R) x ∈
      LinearMap.range
        (TensorProduct.map (filtration R M n).subtype (filtration R M n).subtype) := by
  have hle : filtration R M n ≤ Submodule.comap (Coalgebra.comul (R := R) (A := TensorWords R M))
      (LinearMap.range (TensorProduct.map
        (filtration R M n).subtype (filtration R M n).subtype)) := by
    rw [filtration_le_iff]; rintro k hk _ ⟨z, rfl⟩
    rw [Submodule.mem_comap, comul_eq_deconcatenation, deconcatenation_of,
      deconcatenationComponent_eq_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let g₁ := (of R M i.val).codRestrict (filtration R M n)
      (of_mem_filtration R M (by have := i.isLt; omega))
    let g₂ := (of R M (k - i.val)).codRestrict (filtration R M n) (of_mem_filtration R M (by omega))
    exact ⟨TensorProduct.map g₁ g₂
      (TensorPower.splitAt R M k i.val (by have := i.isLt; omega) z),
      by rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]; rfl⟩
  exact hle hx

/-- The `n`-th coaugmented length filtration step bundled as an `R`-subcoalgebra. -/
noncomputable def filtrationSubcoalgebra (n : ℕ) : TauCeti.Subcoalgebra R (TensorWords R M) :=
  TauCeti.Subcoalgebra.ofSubmodule (filtration R M n) fun _ hx ↦ comul_mem_range_filtration R M hx

/-- The underlying `R`-submodule of `filtrationSubcoalgebra R M n` is `filtration R M n`. -/
theorem filtrationSubcoalgebra_def (n : ℕ) :
    (filtrationSubcoalgebra R M n).toSubmodule = filtration R M n := (rfl)

/-- Membership in `filtrationSubcoalgebra R M n` coincides with membership in `filtration R M n`.
-/
@[simp, grind =] theorem mem_filtrationSubcoalgebra_iff {n : ℕ} {x : TensorWords R M} :
    x ∈ filtrationSubcoalgebra R M n ↔ x ∈ filtration R M n := Iff.rfl

/-- Graded submodule `symmetricSubmodule R M` of `TensorWords R M` whose length-`n` component is
permutation-invariant for every `n : ℕ`. -/
noncomputable def symmetricSubmodule : Submodule R (TensorWords R M) :=
  ⨅ n : ℕ, (TensorPower.symmetricTensors R M n).comap (component R M n)

/-- Definitional formula for `symmetricSubmodule R M` as an intersection over all lengths. -/
theorem symmetricSubmodule_def :
    symmetricSubmodule R M =
      ⨅ n : ℕ, (TensorPower.symmetricTensors R M n).comap (component R M n) := (rfl)

/-- A tensor word belongs to `symmetricSubmodule R M` iff every homogeneous component
`component R M n x` belongs to `TensorPower.symmetricTensors R M n`. -/
@[simp, grind =] theorem mem_symmetricSubmodule_iff {x : TensorWords R M} :
    x ∈ symmetricSubmodule R M ↔
      ∀ n : ℕ, component R M n x ∈ TensorPower.symmetricTensors R M n := by
  simp [symmetricSubmodule_def]

/-- A homogeneous tensor word `of R M n t` belongs to `symmetricSubmodule R M` iff
`t ∈ symmetricTensors R M n`. -/
@[grind =] theorem of_mem_symmetricSubmodule_iff {n : ℕ} {t : TensorPower R n M} :
    of R M n t ∈ symmetricSubmodule R M ↔ t ∈ TensorPower.symmetricTensors R M n := by
  rw [mem_symmetricSubmodule_iff]
  refine ⟨fun h ↦ by simpa using h n, fun ht k ↦ ?_⟩
  by_cases hnk : n = k
  · subst hnk; simpa using ht
  · rw [component_of_of_ne R M hnk]; exact Submodule.zero_mem _

/-- The empty word `1` belongs to `symmetricSubmodule R M`. -/
theorem one_mem_symmetricSubmodule : (1 : TensorWords R M) ∈ symmetricSubmodule R M := by
  rw [one_eq_of_zero, of_mem_symmetricSubmodule_iff]
  exact TensorPower.mem_symmetricTensors.mpr fun σ ↦ by
    rw [PiTensorProduct.reindex_tprod]
    exact congrArg (PiTensorProduct.tprod R) (funext fun i ↦ i.elim0)

/-- The scalar line `R ∙ 1` is contained in `symmetricSubmodule R M`. -/
theorem span_one_le_symmetricSubmodule :
    (R ∙ (1 : TensorWords R M)) ≤ symmetricSubmodule R M :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (one_mem_symmetricSubmodule R M)

/-- Every constant pure tensor word `of R M n (tprod R fun _ ↦ m)` belongs to
`symmetricSubmodule R M`. -/
theorem of_tprod_const_mem_symmetricSubmodule (n : ℕ) (m : M) :
    of R M n (PiTensorProduct.tprod R fun _ : Fin n ↦ m) ∈ symmetricSubmodule R M :=
  (of_mem_symmetricSubmodule_iff R M).mpr (TensorPower.tprod_const_mem_symmetricTensors m)

/-- Every single-letter word `ofLetter R M m` belongs to `symmetricSubmodule R M`. -/
theorem ofLetter_mem_symmetricSubmodule (m : M) : ofLetter R M m ∈ symmetricSubmodule R M := by
  rw [ofLetter_eq_of_tprod]; exact of_tprod_const_mem_symmetricSubmodule R M 1 m

/-- The single-letter summand `LinearMap.range (ofLetter R M)` lies in `symmetricSubmodule R M`. -/
theorem range_ofLetter_le_symmetricSubmodule :
    LinearMap.range (ofLetter R M) ≤ symmetricSubmodule R M := by
  rintro _ ⟨m, rfl⟩; exact ofLetter_mem_symmetricSubmodule R M m

end FiltrationAndSymmetric

section SymmetricCocomm

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private def blockSwapPerm {n : ℕ} (k : ℕ) (hk : k ≤ n) : Equiv.Perm (Fin n) where
  toFun i := if h : i.val < n - k then ⟨k + i.val, by omega⟩ else ⟨i.val - (n - k), by omega⟩
  invFun j := if h : j.val < k then ⟨n - k + j.val, by omega⟩ else ⟨j.val - k, by omega⟩
  left_inv i := by
    apply Fin.ext; by_cases h : i.val < n - k
    · simp only [dite_eq_left h]; rw [dite_eq_right (by omega)]; dsimp only; omega
    · simp only [dite_eq_right h]; rw [dite_eq_left (by omega)]; dsimp only; omega
  right_inv j := by
    apply Fin.ext; by_cases h : j.val < k
    · simp only [dite_eq_left h]; rw [dite_eq_right (by omega)]; dsimp only; omega
    · simp only [dite_eq_right h]; rw [dite_eq_left (by omega)]; dsimp only; omega

private lemma of_cast_eq (k l : ℕ) (h : k = l) (z : TensorPower R k M) :
    of R M l (TensorPower.cast R M h z) = of R M k z := by
  subst h; rw [TensorPower.cast_refl, LinearEquiv.refl_apply]

private lemma comm_map_splitAt_reindex_blockSwapPerm {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (t : TensorPower R n M) :
    TensorProduct.comm R (TensorWords R M) (TensorWords R M)
        (TensorProduct.map (of R M k) (of R M (n - k))
          (TensorPower.splitAt R M n k hk
            (PiTensorProduct.reindex R (fun _ ↦ M) (blockSwapPerm k hk) t))) =
      TensorProduct.map (of R M (n - k)) (of R M (n - (n - k)))
        (TensorPower.splitAt R M n (n - k) (Nat.sub_le n k) t) := by
  suffices h :
      (TensorProduct.comm R (TensorWords R M) (TensorWords R M)).toLinearMap ∘ₗ
        TensorProduct.map (of R M k) (of R M (n - k)) ∘ₗ
          TensorPower.splitAt R M n k hk ∘ₗ
            (PiTensorProduct.reindex R (fun _ ↦ M) (blockSwapPerm k hk)).toLinearMap =
      TensorProduct.map (of R M (n - k)) (of R M (n - (n - k))) ∘ₗ
        TensorPower.splitAt R M n (n - k) (Nat.sub_le n k) from LinearMap.congr_fun h t
  apply PiTensorProduct.ext; ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.reindex_tprod, TensorPower.splitAt_tprod, TensorProduct.map_tmul,
    TensorProduct.comm_tmul]
  congr 1
  · refine of_tprod_congr R M fun j ↦ congrArg v (Fin.ext ?_)
    have hval : (blockSwapPerm k hk).symm ⟨k + j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
      change (if h : k + j.val < k then _ else _) = _
      rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
    exact congrArg Fin.val hval
  · have hlen : k = n - (n - k) := by omega
    rw [← of_cast_eq k (n - (n - k)) hlen, TensorPower.cast_tprod]
    refine of_tprod_congr R M fun j ↦ congrArg v (Fin.ext ?_)
    have hj : (Fin.castLE hk (Fin.cast hlen.symm j)).val < k := (Fin.cast hlen.symm j).isLt
    have hval : (blockSwapPerm k hk).symm (Fin.castLE hk (Fin.cast hlen.symm j)) =
        ⟨n - k + j.val, by omega⟩ := by
      change (if h : (Fin.castLE hk (Fin.cast hlen.symm j)).val < k then _ else _) = _
      rw [dite_eq_left hj]; exact Fin.ext (by simp)
    exact congrArg Fin.val hval

/-- Universal cocommutativity on homogeneous symmetric tensors over any commutative semiring `R`. -/
theorem comm_comul_of_mem_symmetricTensors {n : ℕ} {t : TensorPower R n M}
    (ht : t ∈ TensorPower.symmetricTensors R M n) :
    TensorProduct.comm R (TensorWords R M) (TensorWords R M)
        (Coalgebra.comul (R := R) (of R M n t)) =
      Coalgebra.comul (R := R) (of R M n t) := by
  rw [comul_eq_deconcatenation, deconcatenation_of, deconcatenationComponent_eq_sum R M, map_sum]
  refine Finset.sum_bij (fun i _ ↦ (⟨n - i.val, by omega⟩ : Fin (n + 1)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ _ i₂ _ h; have h' := congrArg Fin.val h
    exact Fin.ext (by have := i₁.isLt; have := i₂.isLt; dsimp at h'; omega)
  · intro j _
    exact ⟨⟨n - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by have := j.isLt; dsimp; omega)⟩
  · intro i _; dsimp only; have hi : i.val ≤ n := by omega
    conv_lhs => rw [← (TensorPower.mem_symmetricTensors.mp ht) (blockSwapPerm i.val hi)]
    exact comm_map_splitAt_reindex_blockSwapPerm i.val hi t

/-- Universal cocommutativity on `symmetricSubmodule R M` over any commutative semiring `R`. -/
theorem comm_comul_of_mem_symmetricSubmodule {x : TensorWords R M}
    (hx : x ∈ symmetricSubmodule R M) :
    TensorProduct.comm R (TensorWords R M) (TensorWords R M) (Coalgebra.comul (R := R) x) =
      Coalgebra.comul (R := R) x := by
  classical
  have hsum : ∑ n ∈ x.support, of R M n (component R M n x) = x := by
    simpa only [of_def, DirectSum.lof_eq_of, component_apply] using DirectSum.sum_support_of x
  rw [← hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦
    comm_comul_of_mem_symmetricTensors ((mem_symmetricSubmodule_iff R M).mp hx n)

private noncomputable def orbitTensor {κ : Type*} [DecidableEq κ] (b : Module.Basis κ R M) {d : ℕ}
    (S : Finset κ) (s : Sym κ d) : TensorPower R d M :=
  ∑ u ∈ Fintype.piFinset (fun _ : Fin d ↦ S) with Sym.ofFn u = s,
    Basis.piTensorProduct (fun _ : Fin d ↦ b) u

private lemma orbitTensor_repr_apply {κ : Type*} [DecidableEq κ] (b : Module.Basis κ R M) {d : ℕ}
    (S : Finset κ) (s : Sym κ d) (w : Fin d → κ) :
    (Basis.piTensorProduct fun _ : Fin d ↦ b).repr (orbitTensor b S s) w =
      if (∀ i, w i ∈ S) ∧ Sym.ofFn w = s then 1 else 0 := by
  simp only [orbitTensor, map_sum, sum_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_filter, Fintype.mem_piFinset]

private lemma orbitTensor_mem_symmetricTensors {κ : Type*} [DecidableEq κ] (b : Module.Basis κ R M)
    {d : ℕ} (S : Finset κ) (s : Sym κ d) :
    orbitTensor b S s ∈ TensorPower.symmetricTensors R M d := by
  rw [TensorPower.mem_symmetricTensors_iff_repr b]; intro σ w
  have hmem : (∀ i, (w ∘ σ) i ∈ S) ↔ ∀ i, w i ∈ S :=
    ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  simp only [orbitTensor_repr_apply, hmem, Sym.ofFn_comp_perm]

private lemma mulEquiv_symm_mem_range_symmetricTensors {κ : Type*} (b : Module.Basis κ R M)
    (p q : ℕ) {t : TensorPower R (p + q) M}
    (ht : t ∈ TensorPower.symmetricTensors R M (p + q)) :
    (TensorPower.mulEquiv (R := R) (M := M) (n := p) (m := q)).symm t ∈
      LinearMap.range (TensorProduct.map
        (TensorPower.symmetricTensors R M p).subtype
        (TensorPower.symmetricTensors R M q).subtype) := by
  classical
  let bn := Basis.piTensorProduct fun _ : Fin (p + q) ↦ b
  let S : Finset κ := (bn.repr t).support.biUnion fun w ↦ Finset.univ.image w
  let Ip : Finset (Sym κ p) := (Fintype.piFinset fun _ : Fin p ↦ S).image Sym.ofFn
  let Iq : Finset (Sym κ q) := (Fintype.piFinset fun _ : Fin q ↦ S).image Sym.ofFn
  let coeff : Sym κ (p + q) → R := fun s ↦ bn.repr t (Function.surjInv Sym.ofFn_surjective s)
  have hcoeff (w : Fin (p + q) → κ) : bn.repr t w = coeff (Sym.ofFn w) := by
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp
      (Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn w)).symm
    exact ((TensorPower.mem_symmetricTensors_iff_repr b).mp ht σ _).symm.trans (by rw [hσ])
  let cand : TensorPower R p M ⊗[R] TensorPower R q M :=
    ∑ sp ∈ Ip, ∑ sq ∈ Iq, coeff (sp.append sq) • (orbitTensor b S sp ⊗ₜ[R] orbitTensor b S sq)
  refine ⟨∑ sp ∈ Ip, ∑ sq ∈ Iq, coeff (sp.append sq) •
    (⟨orbitTensor b S sp, orbitTensor_mem_symmetricTensors b S sp⟩ ⊗ₜ[R]
      ⟨orbitTensor b S sq, orbitTensor_mem_symmetricTensors b S sq⟩), ?_⟩
  have hmap_cand : TensorProduct.map (TensorPower.symmetricTensors R M p).subtype
      (TensorPower.symmetricTensors R M q).subtype
      (∑ sp ∈ Ip, ∑ sq ∈ Iq, coeff (sp.append sq) •
        (⟨orbitTensor b S sp, orbitTensor_mem_symmetricTensors b S sp⟩ ⊗ₜ[R]
          ⟨orbitTensor b S sq, orbitTensor_mem_symmetricTensors b S sq⟩)) = cand := by
    rw [map_sum]; refine Finset.sum_congr rfl fun sp _ ↦ ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun sq _ ↦ by simp
  rw [hmap_cand]
  apply TensorPower.mulEquiv.injective; rw [LinearEquiv.apply_symm_apply]
  apply bn.repr.injective; ext w
  let u : Fin p → κ := fun i ↦ w (Fin.castAdd q i)
  let v : Fin q → κ := fun j ↦ w (Fin.natAdd p j)
  have hw_eq : Fin.append u v = w := Fin.append_castAdd_natAdd (f := w)
  have hmul_basis (u' : Fin p → κ) (v' : Fin q → κ) :
      bn.repr (TensorPower.mulEquiv
        (Basis.piTensorProduct (fun _ ↦ b) u' ⊗ₜ[R] Basis.piTensorProduct (fun _ ↦ b) v')) w =
      if u' = u ∧ v' = v then 1 else 0 := by
    have hm : TensorPower.mulEquiv
        (Basis.piTensorProduct (fun _ : Fin p ↦ b) u' ⊗ₜ[R]
          Basis.piTensorProduct (fun _ : Fin q ↦ b) v') = bn (Fin.append u' v') := by
      simp only [bn, Basis.piTensorProduct_apply, ← TensorPower.gMul_def,
        TensorPower.tprod_mul_tprod]
      congr 1; funext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
    have happ_eq : (Fin.append u' v' = w) ↔ (u' = u ∧ v' = v) := by
      rw [← hw_eq]
      exact ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congrFun h (Fin.castAdd q i),
          funext fun j ↦ by simpa using congrFun h (Fin.natAdd p j)⟩,
        fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩
    rw [hm, Module.Basis.repr_self, Finsupp.single_apply, if_congr (eq_comm.trans happ_eq) rfl rfl]
  have hmul_orb (sp : Sym κ p) (sq : Sym κ q) :
      bn.repr (TensorPower.mulEquiv (orbitTensor b S sp ⊗ₜ[R] orbitTensor b S sq)) w =
        (if (∀ i, u i ∈ S) ∧ Sym.ofFn u = sp then 1 else 0) *
          (if (∀ j, v j ∈ S) ∧ Sym.ofFn v = sq then 1 else 0) := by
    simp only [orbitTensor, TensorProduct.sum_tmul, map_sum, sum_apply]
    have hinner (u' : Fin p → κ) :
        bn.repr (TensorPower.mulEquiv
          (Basis.piTensorProduct (fun _ ↦ b) u' ⊗ₜ[R]
            ∑ v' ∈ Fintype.piFinset (fun _ : Fin q ↦ S) with Sym.ofFn v' = sq,
              Basis.piTensorProduct (fun _ ↦ b) v')) w =
        (if u' = u then 1 else 0) * (if (∀ j, v j ∈ S) ∧ Sym.ofFn v = sq then 1 else 0) := by
      simp only [TensorProduct.tmul_sum, map_sum, sum_apply, hmul_basis]
      by_cases hu' : u' = u
      · subst hu'; simp only [true_and, ite_true, one_mul, Finset.sum_ite_eq',
          Finset.mem_filter, Fintype.mem_piFinset]
      · simp [hu']
    simp only [hinner, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_filter,
      Fintype.mem_piFinset]
  simp only [cand, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    hmul_orb]
  by_cases huvS : (∀ i, u i ∈ S) ∧ (∀ j, v j ∈ S)
  · rw [Finset.sum_eq_single (Sym.ofFn u)]
    · rw [Finset.sum_eq_single (Sym.ofFn v)]
      · rw [ite_eq_left ⟨huvS.1, rfl⟩, ite_eq_left ⟨huvS.2, rfl⟩, mul_one, mul_one,
          hcoeff w, ← hw_eq, Sym.ofFn_fin_append]
      · intro sq _ hsq; simp [hsq.symm]
      · intro h; exact absurd (Finset.mem_image.mpr ⟨v, Fintype.mem_piFinset.mpr huvS.2, rfl⟩) h
    · intro sp _ hsp; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hsp.symm]
    · intro h; exact absurd (Finset.mem_image.mpr ⟨u, Fintype.mem_piFinset.mpr huvS.1, rfl⟩) h
  · have hzero : bn.repr t w = 0 := by
      by_contra hne
      have hwS (idx : Fin (p + q)) : w idx ∈ S :=
        Finset.mem_biUnion.mpr ⟨w, Finsupp.mem_support_iff.mpr hne,
          Finset.mem_image_of_mem w (Finset.mem_univ idx)⟩
      exact huvS ⟨fun i ↦ hwS (Fin.castAdd q i), fun j ↦ hwS (Fin.natAdd p j)⟩
    rw [hzero]
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    rcases not_and_or.mp huvS with hu | hv
    · simp [hu]
    · simp [hv]

private lemma cast_mem_symmetricTensors {m n : ℕ} (h : m = n) {t : TensorPower R m M}
    (ht : t ∈ TensorPower.symmetricTensors R M m) :
    TensorPower.cast R M h t ∈ TensorPower.symmetricTensors R M n := by
  subst h; simpa using ht

end SymmetricCocomm

section SymmetricSubcoalgebraAndWitness

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- When `M` is free over `R`, comultiplication maps `symmetricSubmodule R M` into
`symmetricSubmodule R M ⊗[R] symmetricSubmodule R M`. -/
theorem comul_mem_range_symmetricSubmodule [Module.Free R M] {x : TensorWords R M}
    (hx : x ∈ symmetricSubmodule R M) :
    Coalgebra.comul (R := R) x ∈
      LinearMap.range (TensorProduct.map
        (symmetricSubmodule R M).subtype (symmetricSubmodule R M).subtype) := by
  classical
  let b := Module.Free.chooseBasis R M
  have hsum : ∑ n ∈ x.support, of R M n (component R M n x) = x := by
    simpa only [of_def, DirectSum.lof_eq_of, component_apply] using DirectSum.sum_support_of x
  rw [← hsum, map_sum]; refine Submodule.sum_mem _ fun n _ ↦ ?_
  rw [comul_eq_deconcatenation, deconcatenation_of, deconcatenationComponent_eq_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hi : i.val ≤ n := by have := i.isLt; omega
  have hsplit_eq : TensorPower.splitAt R M n i.val hi (component R M n x) =
      (TensorPower.mulEquiv (R := R) (M := M) (n := i.val) (m := n - i.val)).symm
        (TensorPower.cast R M (Nat.add_sub_of_le hi).symm (component R M n x)) :=
    TensorPower.mulEquiv.injective
      (by rw [TensorPower.mulEquiv_splitAt, LinearEquiv.apply_symm_apply])
  obtain ⟨z, hz⟩ := mulEquiv_symm_mem_range_symmetricTensors b i.val (n - i.val)
    (cast_mem_symmetricTensors (Nat.add_sub_of_le hi).symm
      ((mem_symmetricSubmodule_iff R M).mp hx n))
  let g₁ := (of R M i.val ∘ₗ (TensorPower.symmetricTensors R M i.val).subtype).codRestrict
    (symmetricSubmodule R M) fun u ↦ (of_mem_symmetricSubmodule_iff R M).mpr u.property
  let g₂ := (of R M (n - i.val) ∘ₗ (TensorPower.symmetricTensors R M (n -
      i.val)).subtype).codRestrict
    (symmetricSubmodule R M) fun v ↦ (of_mem_symmetricSubmodule_iff R M).mpr v.property
  have hg₁ : (symmetricSubmodule R M).subtype ∘ₗ g₁ =
      of R M i.val ∘ₗ (TensorPower.symmetricTensors R M i.val).subtype := rfl
  have hg₂ : (symmetricSubmodule R M).subtype ∘ₗ g₂ =
      of R M (n - i.val) ∘ₗ (TensorPower.symmetricTensors R M (n - i.val)).subtype := rfl
  exact ⟨TensorProduct.map g₁ g₂ z, by
    rw [hsplit_eq, ← hz, ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
      hg₁, hg₂, TensorProduct.map_comp, LinearMap.comp_apply]⟩

/-- When `M` is free over `R`, `symmetricSubmodule R M` bundled as a subcoalgebra of
`TensorWords R M`. -/
noncomputable def symmetricSubcoalgebra [Module.Free R M] :
    TauCeti.Subcoalgebra R (TensorWords R M) :=
  TauCeti.Subcoalgebra.ofSubmodule (symmetricSubmodule R M) fun _ hx ↦
    comul_mem_range_symmetricSubmodule R M hx

/-- The underlying `R`-submodule of `symmetricSubcoalgebra R M` is `symmetricSubmodule R M`. -/
theorem symmetricSubcoalgebra_def [Module.Free R M] :
    (symmetricSubcoalgebra R M).toSubmodule = symmetricSubmodule R M := (rfl)

/-- Membership in `symmetricSubcoalgebra R M` coincides with membership in
`symmetricSubmodule R M`. -/
@[simp, grind =] theorem mem_symmetricSubcoalgebra_iff [Module.Free R M] {x : TensorWords R M} :
    x ∈ symmetricSubcoalgebra R M ↔ x ∈ symmetricSubmodule R M := Iff.rfl

/-- Rank-two non-symmetric tensor word `in₂(e₀ ⊗ e₁)` in `TensorWords ℤ (Fin 2 → ℤ)`. -/
noncomputable def nonSymmetricFinTwoWitness : TensorWords ℤ (Fin 2 → ℤ) :=
  of ℤ (Fin 2 → ℤ) 2 (PiTensorProduct.tprod ℤ ![Pi.single 0 1, Pi.single 1 1])

/-- Definitional expansion of `nonSymmetricFinTwoWitness`. -/
theorem nonSymmetricFinTwoWitness_def :
    nonSymmetricFinTwoWitness =
      of ℤ (Fin 2 → ℤ) 2 (PiTensorProduct.tprod ℤ ![Pi.single 0 1, Pi.single 1 1]) := (rfl)

/-- On `M = Fin 2 → ℤ`, `in₂(e₀ ⊗ e₁)` satisfies `(comm ℤ _ _) (comul w) ≠ comul w`. -/
theorem comm_comul_nonSymmetricFinTwoWitness_ne :
    TensorProduct.comm ℤ (TensorWords ℤ (Fin 2 → ℤ)) (TensorWords ℤ (Fin 2 → ℤ))
        (Coalgebra.comul (R := ℤ) nonSymmetricFinTwoWitness) ≠
      Coalgebra.comul (R := ℤ) nonSymmetricFinTwoWitness := by
  intro h
  let p₀ := LinearMap.proj (0 : Fin 2) ∘ₗ letter ℤ (Fin 2 → ℤ)
  let p₁ := LinearMap.proj (1 : Fin 2) ∘ₗ letter ℤ (Fin 2 → ℤ)
  let B : (TensorWords ℤ (Fin 2 → ℤ) ⊗[ℤ] TensorWords ℤ (Fin 2 → ℤ)) →ₗ[ℤ] ℤ :=
    (TensorProduct.lid ℤ ℤ).toLinearMap ∘ₗ TensorProduct.map p₀ p₁
  have hB_tmul (u v : TensorWords ℤ (Fin 2 → ℤ)) : B (u ⊗ₜ[ℤ] v) = p₀ u * p₁ v := by
    change TensorProduct.lid ℤ ℤ (TensorProduct.map p₀ p₁ (u ⊗ₜ[ℤ] v)) = p₀ u * p₁ v
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul]
  have hp₀_z (z : TensorPower ℤ 0 (Fin 2 → ℤ)) : p₀ (of ℤ (Fin 2 → ℤ) 0 z) = 0 := by
    simp [p₀, letter_apply, component_of_of_ne ℤ (Fin 2 → ℤ) (by decide : 0 ≠ 1)]
  have hp₁_z (z : TensorPower ℤ 0 (Fin 2 → ℤ)) : p₁ (of ℤ (Fin 2 → ℤ) 0 z) = 0 := by
    simp [p₁, letter_apply, component_of_of_ne ℤ (Fin 2 → ℤ) (by decide : 0 ≠ 1)]
  have hp₀_1 (f : Fin 1 → (Fin 2 → ℤ)) :
      p₀ (of ℤ (Fin 2 → ℤ) 1 (PiTensorProduct.tprod ℤ f)) = f 0 0 := by simp [p₀, letter_apply]
  have hp₁_1 (f : Fin 1 → (Fin 2 → ℤ)) :
      p₁ (of ℤ (Fin 2 → ℤ) 1 (PiTensorProduct.tprod ℤ f)) = f 0 1 := by simp [p₁, letter_apply]
  have hRHS : B (Coalgebra.comul (R := ℤ) nonSymmetricFinTwoWitness) = 1 := by
    rw [nonSymmetricFinTwoWitness_def, comul_eq_deconcatenation, deconcatenation_of,
      deconcatenationComponent_tprod, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.reduceSub, map_add,
      hB_tmul, hp₀_z, hp₁_z, zero_mul, mul_zero, zero_add, add_zero, hp₀_1, hp₁_1]
    decide
  have hLHS : B (TensorProduct.comm ℤ _ _
      (Coalgebra.comul (R := ℤ) nonSymmetricFinTwoWitness)) = 0 := by
    rw [nonSymmetricFinTwoWitness_def, comul_eq_deconcatenation, deconcatenation_of,
      deconcatenationComponent_tprod, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.reduceSub, map_add,
      TensorProduct.comm_tmul, hB_tmul, hp₀_z, hp₁_z, zero_mul, mul_zero, zero_add, add_zero,
      hp₀_1, hp₁_1]
    decide
  exact zero_ne_one (hLHS ▸ hRHS ▸ congrArg B h)

/-- On `M = Fin 2 → ℤ`, `in₂(e₀ ⊗ e₁) ∉ symmetricSubmodule ℤ (Fin 2 → ℤ)`. -/
theorem nonSymmetricFinTwoWitness_notMem_symmetricSubmodule :
    nonSymmetricFinTwoWitness ∉ symmetricSubmodule ℤ (Fin 2 → ℤ) :=
  fun hmem ↦ comm_comul_nonSymmetricFinTwoWitness_ne (comm_comul_of_mem_symmetricSubmodule hmem)

end SymmetricSubcoalgebraAndWitness

end TauCeti.TensorWords

end
