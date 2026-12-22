module

public import PaperLib.Algebra.Coalgebra.Coradical
public import PaperLib.Algebra.Coalgebra.MatrixDividedPower
public import PaperLib.Algebra.Coalgebra.PointedPrimitive
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike

import Mathlib.Algebra.Group.Pi.Units
import TauCeti.Algebra.Coalgebra.Comodule.Inverse
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Takeuchi's Lemma, Right-Coideal Character Extension, and Pointed Coalgebras

This module develops Takeuchi's convolution-invertibility criterion (Takeuchi 1971, Lemma 14),
the classification of right-colinear endomorphisms of the regular right comodule `(C, Δ)`,
the coradical extension theorem for right coideals, and pointed coalgebras on `Coalgebra.coradical`:

1. **Takeuchi's convolution-invertibility criterion**:
   - `Coalgebra.isUnit_convDual_iff_isUnit_dualRestrict_coradical`: a functional `f : C*` on a
     `K`-coalgebra `C` is convolution-invertible iff its restriction to `coradical K C` is
     convolution-invertible.
   - `Coalgebra.isUnit_convDual_iff_forall_simpleSubcoalgebra`: equivalently, its restriction to
     every simple subcoalgebra `S : SimpleSubcoalgebra K C` is convolution-invertible.
2. **Right-colinear endomorphisms of `(C, Δ)`**:
   - `Coalgebra.rightComodEndOfDual_counit_comp` and `Coalgebra.dualEquivRightComodEnd`: every
     right `C`-comodule endomorphism `U : TauCeti.Comodule.Hom R C C C` has the unique form
     `rightComodEndOfDual (WithConv.toConv (Coalgebra.counit ∘ₗ U.toLinearMap))`.
   - `Coalgebra.bijective_rightComodEndOfDual_iff_isUnit` and
     `Coalgebra.bijective_rightComodEnd_iff_isUnit_counit_comp`: a right-colinear endomorphism is
     bijective iff its associated functional is convolution-invertible.
3. **Right coideals, coradical intersection, simple-subcoalgebra extension, and main TFAE**:
   - `Coalgebra.inf_coradical_ne_bot_of_isRightCoideal_ne_bot`: every nonzero right coideal meets
     `coradical K C` nontrivially.
   - `Coalgebra.isRightCoideal_inf_coradical_eq_iSup`: `B ⊓ Corad(C) = ⨆ S, B ⊓ S`.
   - `Coalgebra.rightCoidealCoact` and `Coalgebra.rightCoidealEval`: the induced right coaction
     and evaluation map `j_t : B →ₗ[K] C` for a right coideal `B` and `t : B →ₗ[K] K`, with
     `counit_rightCoidealEval`, `rightComodEndOfDual_eq_rightCoidealEval_of_extends`,
     `isRightCoideal_ker_rightCoidealEval`, and `rightCoidealEval_mem_subcoalgebra`.
   - `Coalgebra.rightCoidealEval_injective_tfae`: four-way `List.TFAE` equivalence between
     injectivity of `rightCoidealEval hB t`, injectivity on `B ⊓ Corad(C)`, extension of `t` to a
     convolution-invertible functional `f : C*`, and extension of `rightCoidealEval hB t` to a
     bijective right-colinear endomorphism of `C`.
4. **Pointed coalgebras (`Coalgebra.IsPointed`)**:
   - `Coalgebra.IsPointed`: every simple subcoalgebra has `K`-dimension `1`, with `isPointed_def`,
     `isPointed_iff`, `coradical_eq_groupLikeSetSpan_of_isPointed`, and
     `rightCoidealEval_injective_iff_of_isPointed`.
   - Non-vacuity and separating witnesses on `Fin 2 →₀ ℚ`, `TrigCoalgebra ℝ`, and
     `PointedPrimitive ℚ (Fin 1)`.

## Main declarations

- `Coalgebra.isUnit_convDual_iff_isUnit_dualRestrict_coradical`,
  `Coalgebra.isUnit_convDual_iff_forall_simpleSubcoalgebra`.
- `Coalgebra.rightComodEndOfDual_counit_comp`, `Coalgebra.dualEquivRightComodEnd`,
  `Coalgebra.bijective_rightComodEndOfDual_iff_isUnit`,
  `Coalgebra.bijective_rightComodEnd_iff_isUnit_counit_comp`.
- `Coalgebra.inf_coradical_ne_bot_of_isRightCoideal_ne_bot`,
  `Coalgebra.isRightCoideal_inf_coradical_eq_iSup`, `Coalgebra.rightCoidealCoact`,
  `Coalgebra.rightCoidealEval`, `Coalgebra.rightCoidealEval_injective_tfae`.
- `Coalgebra.IsPointed`, `Coalgebra.isPointed_def`, `Coalgebra.isPointed_iff`,
  `Coalgebra.coradical_eq_groupLikeSetSpan_of_isPointed`,
  `Coalgebra.rightCoidealEval_injective_iff_of_isPointed`.
- Witnesses: `Coalgebra.isPointed_finsupp_fin_two_rat`,
  `Coalgebra.not_isPointed_trigCoalgebra_real`,
  `Coalgebra.isUnit_convDual_pointedPrimitive_fin_one_rat_iff`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v

/-! ### 1. Takeuchi's convolution-invertibility criterion -/

section TakeuchiLemma

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- **Takeuchi's Lemma 14**: a linear functional `f` on a `K`-coalgebra `C` is
convolution-invertible iff its restriction to `coradical K C` is convolution-invertible. -/
theorem isUnit_convDual_iff_isUnit_dualRestrict_coradical (f : TauCeti.ConvolutionDual K C) :
    IsUnit f ↔ IsUnit ((coradical K C).dualRestrictAlgHom f) := by
  let q := (coradical K C).quotientConvAnnihilatorAlgEquiv.toRingEquiv
  let eJ := (Ideal.quotientEquivAlgOfEq K
    (jacobson_convDual_eq_convAnnihilator_coradical K C)).toRingEquiv
  have hcomp : (coradical K C).dualRestrictAlgHom f =
      q (eJ (Ideal.Quotient.mk (Ring.jacobson (TauCeti.ConvolutionDual K C)) f)) := by
    apply WithConv.ext; apply LinearMap.ext; intro d
    simp only [q, eJ, AlgEquiv.coe_toRingEquiv, Ideal.quotientEquivAlgOfEq_mk,
      TauCeti.Subcoalgebra.quotientConvAnnihilatorAlgEquiv_mk,
      TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
  rw [hcomp, isUnit_map_iff q, isUnit_map_iff eJ]
  exact ⟨fun hu ↦ hu.map (Ideal.Quotient.mk (Ring.jacobson (TauCeti.ConvolutionDual K C))),
    fun hu ↦ IsLocalHom.map_nonunit f hu⟩

/-- A linear functional `f` on a `K`-coalgebra `C` is convolution-invertible if and only if its
restriction to every simple subcoalgebra `S` of `C` is convolution-invertible. -/
theorem isUnit_convDual_iff_forall_simpleSubcoalgebra (f : TauCeti.ConvolutionDual K C) :
    IsUnit f ↔ ∀ S : SimpleSubcoalgebra K C, IsUnit (S.val.dualRestrictAlgHom f) := by
  rw [isUnit_convDual_iff_isUnit_dualRestrict_coradical,
    ← isUnit_map_iff (coradicalDualAlgEquivPi K C).toRingEquiv, Pi.isUnit_iff]
  refine forall_congr' fun S ↦ ?_
  have heq : coradicalDualAlgEquivPi K C ((coradical K C).dualRestrictAlgHom f) S =
      S.val.dualRestrictAlgHom f := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    rw [coradicalDualAlgEquivPi_apply, TauCeti.Subcoalgebra.dualRestrictAlgHom_apply,
      SimpleSubcoalgebra.coe_toCoradicalCoalgHom_apply,
      TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
  rw [AlgEquiv.coe_toRingEquiv, heq]

end TakeuchiLemma

/-! ### 2. Right-colinear endomorphisms of `(C, Δ)` -/

section RightComodEnd

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Every right `C`-comodule endomorphism `U` of `(C, Δ)` is uniquely reconstructed from `ε ∘ U`
via `rightComodEndOfDual`. -/
theorem rightComodEndOfDual_counit_comp (U : TauCeti.Comodule.Hom R C C C) :
    rightComodEndOfDual
      (WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap)) = U := by
  ext c
  rw [rightComodEndOfDual_apply, WithConv.ofConv_toConv]
  have hnat : (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap).rTensor C
        (Coalgebra.comul c) =
      (Coalgebra.counit (R := R) (A := C)).rTensor C
        (_root_.TensorProduct.map U.toLinearMap LinearMap.id (Coalgebra.comul c)) := by
    rw [LinearMap.rTensor_def, LinearMap.rTensor_def, _root_.TensorProduct.map_map,
      LinearMap.id_comp]
  rw [hnat, ← TauCeti.Comodule.instSelf_coact, U.map_coact_apply, TauCeti.Comodule.instSelf_coact,
    Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul]

variable (R C) in
/-- Canonical anti-multiplicative bijection `C* ≃ TauCeti.Comodule.Hom R C C C` sending `f` to
`rightComodEndOfDual f` with inverse `U ↦ ε ∘ U`. -/
noncomputable def dualEquivRightComodEnd :
    TauCeti.ConvolutionDual R C ≃ TauCeti.Comodule.Hom R C C C where
  toFun := rightComodEndOfDual
  invFun U := WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap)
  left_inv f := WithConv.ext <| LinearMap.ext fun c ↦ counit_rightComodEndOfDual f c
  right_inv := rightComodEndOfDual_counit_comp

@[simp, grind =] theorem dualEquivRightComodEnd_apply (f : TauCeti.ConvolutionDual R C) :
    dualEquivRightComodEnd R C f = rightComodEndOfDual f := (rfl)

@[simp, grind =] theorem dualEquivRightComodEnd_symm_apply (U : TauCeti.Comodule.Hom R C C C) :
    (dualEquivRightComodEnd R C).symm U =
      WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap) := (rfl)

/-- A convolution endomorphism `rightComodEndOfDual f` is bijective if and only if `f` is a unit
in `TauCeti.ConvolutionDual R C`. -/
theorem bijective_rightComodEndOfDual_iff_isUnit (f : TauCeti.ConvolutionDual R C) :
    Function.Bijective (rightComodEndOfDual f) ↔ IsUnit f := by
  constructor
  · intro hbij
    let V := TauCeti.Comodule.Hom.inverse (rightComodEndOfDual f) hbij
    let g := (dualEquivRightComodEnd R C).symm V
    have hV : rightComodEndOfDual g = V := (dualEquivRightComodEnd R C).apply_symm_apply V
    have hfg : f * g = 1 := (dualEquivRightComodEnd R C).injective <| by
      rw [dualEquivRightComodEnd_apply, dualEquivRightComodEnd_apply, rightComodEndOfDual_mul,
        hV, rightComodEndOfDual_one]
      ext c
      exact TauCeti.Comodule.Hom.inverse_apply_apply (rightComodEndOfDual f) hbij c
    have hgf : g * f = 1 := (dualEquivRightComodEnd R C).injective <| by
      rw [dualEquivRightComodEnd_apply, dualEquivRightComodEnd_apply, rightComodEndOfDual_mul,
        hV, rightComodEndOfDual_one]
      ext c
      exact TauCeti.Comodule.Hom.apply_inverse_apply (rightComodEndOfDual f) hbij c
    exact ⟨⟨f, g, hfg, hgf⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    refine Function.bijective_iff_has_inverse.mpr
      ⟨rightComodEndOfDual u.inv, fun c ↦ ?_, fun c ↦ ?_⟩
    · have h := DFunLike.congr_fun (rightComodEndOfDual_mul u.val u.inv) c
      rw [u.val_inv, rightComodEndOfDual_one, TauCeti.Comodule.Hom.id_apply,
        TauCeti.Comodule.Hom.comp_apply] at h
      exact h.symm
    · have h := DFunLike.congr_fun (rightComodEndOfDual_mul u.inv u.val) c
      rw [u.inv_val, rightComodEndOfDual_one, TauCeti.Comodule.Hom.id_apply,
        TauCeti.Comodule.Hom.comp_apply] at h
      exact h.symm

/-- A right-colinear endomorphism `U` of `(C, Δ)` is bijective if and only if `ε ∘ U` is a unit
in `TauCeti.ConvolutionDual R C`. -/
theorem bijective_rightComodEnd_iff_isUnit_counit_comp (U : TauCeti.Comodule.Hom R C C C) :
    Function.Bijective U ↔
      IsUnit (WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap)) := by
  rw [← bijective_rightComodEndOfDual_iff_isUnit, rightComodEndOfDual_counit_comp]

end RightComodEnd

/-! ### 3. Right coideals, coradical intersection, and right-coideal character extension -/

section RightCoidealCoradical

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- For a right coideal `B` and `f : C*`, `leftComodEndOfDual f` maps `B` into `B`. -/
theorem leftComodEndOfDual_mem_of_isRightCoideal {B : Submodule K C}
    (hB : IsRightCoideal K B) (f : TauCeti.ConvolutionDual K C) {b : C} (hb : b ∈ B) :
    leftComodEndOfDual f b ∈ B := by
  obtain ⟨t, ht⟩ := (isRightCoideal_def K B).mp hB hb
  rw [leftComodEndOfDual_apply, ← ht]
  clear ht
  induction t using _root_.TensorProduct.inductionOn with
  | tmul x y =>
    simpa [LinearMap.rTensor_tmul, LinearMap.tensorComponent_tmul] using
      B.smul_mem (f.ofConv y) x.property
  | add _ _ h₁ h₂ => simpa only [map_add] using B.add_mem h₁ h₂

/-- `leftComodEndOfDual f` vanishes on a subcoalgebra `D` whenever `f` vanishes on `D`. -/
private lemma leftComodEndOfDual_eq_zero_of_vanish_subcoalgebra (f : TauCeti.ConvolutionDual K C)
    (D : TauCeti.Subcoalgebra K C) (hvan : ∀ y ∈ D, f.ofConv y = 0) {x : C} (hx : x ∈ D) :
    leftComodEndOfDual f x = 0 := by
  obtain ⟨t, ht⟩ := D.comul_mem hx
  rw [leftComodEndOfDual_apply, ← ht]
  clear ht
  induction t using _root_.TensorProduct.inductionOn with
  | tmul a b => simp [LinearMap.tensorComponent_tmul, hvan b.val b.property]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]

/-- `leftComodEndOfDual f` acts as the identity on a subcoalgebra `D` whenever `f` agrees with
the counit on `D`. -/
private lemma leftComodEndOfDual_eq_self_of_eq_counit_subcoalgebra (f : TauCeti.ConvolutionDual K C)
    (D : TauCeti.Subcoalgebra K C)
    (heq : ∀ y ∈ D, f.ofConv y = Coalgebra.counit (R := K) y) {x : C} (hx : x ∈ D) :
    leftComodEndOfDual f x = x := by
  obtain ⟨t, ht⟩ := D.comul_mem hx
  have hcomp : f.ofConv ∘ₗ D.carrier.subtype =
      Coalgebra.counit (R := K) (A := C) ∘ₗ D.carrier.subtype :=
    LinearMap.ext fun y ↦ heq y.val y.property
  rw [leftComodEndOfDual_apply, ← ht, LinearMap.tensorComponent_map, hcomp,
    ← LinearMap.tensorComponent_map, ht, LinearMap.tensorComponent_def, LinearMap.comp_apply,
    Coalgebra.lTensor_counit_comul, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.rid_tmul,
    one_smul]

/-- Every nonzero right coideal `B` of a `K`-coalgebra `C` intersects `coradical K C` nontrivially.
-/
theorem inf_coradical_ne_bot_of_isRightCoideal_ne_bot {B : Submodule K C}
    (hB : IsRightCoideal K B) (hBne : B ≠ ⊥) :
    B ⊓ (coradical K C).toSubmodule ≠ ⊥ := by
  intro hbot
  obtain ⟨x, hxB, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBne
  obtain ⟨D, hDfin, hxD⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) x
  have _ : FiniteDimensional K D :=
    Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv D)
  have _ : IsArtinianRing (TauCeti.ConvolutionDual K D) := IsArtinianRing.of_finite K _
  let B' : Submodule K D :=
    (B ⊓ D.toSubmodule).comap (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
  have hB'ne : B' ≠ ⊥ := fun h ↦ hx0 <| by
    have hmem : (⟨x, hxD⟩ : D) ∈ B' := by
      change PaperLib.Subcoalgebra.subtypeCoalgHom D ⟨x, hxD⟩ ∈ B ⊓ D.toSubmodule
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
      exact ⟨hxB, hxD⟩
    rw [h, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hB'right : IsRightCoideal K B' := by
    rw [isRightCoideal_iff_forall_mul_mem_convAnnihilator]
    intro a ha g
    obtain ⟨a', rfl⟩ := D.dualRestrictAlgHom_surjective a
    obtain ⟨g', rfl⟩ := D.dualRestrictAlgHom_surjective g
    rw [← map_mul, mem_convAnnihilator]
    rw [mem_convAnnihilator] at ha
    intro d hd
    have hBD : IsRightCoideal K (B ⊓ D.toSubmodule) :=
      isRightCoideal_inf hB (isRightCoideal_of_subcoalgebra K D)
    have ha' : a' ∈ convAnnihilator (R := K) ((B ⊓ D.toSubmodule : Submodule K C) : Set C) := by
      rw [mem_convAnnihilator]
      intro y hy
      have hy' : (⟨y, hy.2⟩ : D) ∈ B' := by
        change PaperLib.Subcoalgebra.subtypeCoalgHom D ⟨y, hy.2⟩ ∈ B ⊓ D.toSubmodule
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]; exact hy
      simpa [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply] using ha ⟨y, hy.2⟩ hy'
    have hmul := (isRightCoideal_iff_forall_mul_mem_convAnnihilator _).mp hBD a' ha' g'
    have hdBD : (d : C) ∈ B ⊓ D.toSubmodule := by
      simpa [B', PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using hd
    rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
    exact mem_convAnnihilator.mp hmul d.val hdBD
  have hB'inf : B' ⊓ (coradical K D).toSubmodule = ⊥ := by
    refine eq_bot_iff.mpr fun d ⟨hdB', hdCor⟩ ↦ (Submodule.mem_bot K).mpr <| Subtype.ext ?_
    have hdB : (d : C) ∈ B := by
      have : PaperLib.Subcoalgebra.subtypeCoalgHom D d ∈ B ⊓ D.toSubmodule := hdB'
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at this
      exact this.1
    have hdCorC : (d : C) ∈ (coradical K C).toSubmodule := by
      have hmap : (d : C) ∈ (coradical K D).map (PaperLib.Subcoalgebra.subtypeCoalgHom D) := by
        simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using
          TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom D) hdCor
      rw [coradical_inf_eq] at hmap
      exact hmap.2
    have hmem : (d : C) ∈ B ⊓ (coradical K C).toSubmodule := ⟨hdB, hdCorC⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  have hsup : convAnnihilator (R := K) (B' : Set D) ⊔
      (Ring.jacobson (TauCeti.ConvolutionDual K D)).restrictScalars K = ⊤ := by
    have htop : convCoannihilator ((convAnnihilator (R := K) (B' : Set D) ⊔
        (Ring.jacobson (TauCeti.ConvolutionDual K D)).restrictScalars K :
          Submodule K (TauCeti.ConvolutionDual K D)) :
          Set (TauCeti.ConvolutionDual K D)) = ⊥ := by
      refine eq_bot_iff.mpr fun d hd ↦ ?_
      have hd1 : d ∈ B' := by
        rw [← convCoannihilator_convAnnihilator_eq B']
        exact mem_convCoannihilator.mpr fun f hf ↦
          mem_convCoannihilator.mp hd f (Submodule.mem_sup_left hf)
      have hd2 : d ∈ (coradical K D).toSubmodule := by
        rw [← convCoannihilator_jacobson_convDual]
        exact mem_convCoannihilator.mpr fun f hf ↦
          mem_convCoannihilator.mp hd f (Submodule.mem_sup_right hf)
      exact hB'inf ▸ (⟨hd1, hd2⟩ : d ∈ B' ⊓ (coradical K D).toSubmodule)
    have hEq := convAnnihilator_convCoannihilator_eq_of_finiteDimensional
      (convAnnihilator (R := K) (B' : Set D) ⊔
        (Ring.jacobson (TauCeti.ConvolutionDual K D)).restrictScalars K)
    rw [htop] at hEq
    rw [← hEq]
    ext f; simp
  have h1 : (1 : TauCeti.ConvolutionDual K D) ∈
      convAnnihilator (R := K) (B' : Set D) ⊔
        (Ring.jacobson (TauCeti.ConvolutionDual K D)).restrictScalars K :=
    hsup ▸ Submodule.mem_top
  obtain ⟨a, ha, j, hj, haj⟩ := Submodule.mem_sup.mp h1
  have ha_eq : a = 1 + (-j) := by rw [← haj]; abel
  have hu : IsUnit a := by
    rw [ha_eq]
    simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (neg_mem hj)) 1
  have h1mem : (1 : TauCeti.ConvolutionDual K D) ∈ convAnnihilator (R := K) (B' : Set D) := by
    have hmul := (isRightCoideal_iff_forall_mul_mem_convAnnihilator B').mp hB'right a ha
      (↑hu.unit⁻¹ : TauCeti.ConvolutionDual K D)
    simpa [IsUnit.unit_spec] using hmul
  have h1top : convAnnihilator (R := K) (B' : Set D) = ⊤ :=
    eq_top_iff.mpr fun g _ ↦ by
      simpa using (isRightCoideal_iff_forall_mul_mem_convAnnihilator B').mp hB'right 1 h1mem g
  apply hB'ne
  rw [← convCoannihilator_convAnnihilator_eq B', h1top]
  have hset : ((⊤ : Submodule K (TauCeti.ConvolutionDual K D)) :
      Set (TauCeti.ConvolutionDual K D)) = Set.univ := rfl
  rw [hset, convCoannihilator_univ]

/-- For every right coideal `B` of a `K`-coalgebra `C`, `B ⊓ Corad(C)` decomposes as the supremum
of the intersections `B ⊓ S` over all simple subcoalgebras `S` of `C`. -/
theorem isRightCoideal_inf_coradical_eq_iSup {B : Submodule K C} (hB : IsRightCoideal K B) :
    B ⊓ (coradical K C).toSubmodule = ⨆ S : SimpleSubcoalgebra K C, B ⊓ S.val.toSubmodule := by
  classical
  refine le_antisymm ?_ (iSup_le fun S ↦ inf_le_inf_left B S.le_coradical)
  intro x ⟨hxB, hxCor⟩
  have hxCor' : x ∈ ⨆ S : SimpleSubcoalgebra K C, S.val := by
    rwa [← coradical_eq_iSup_simpleSubcoalgebra]
  rw [TauCeti.Subcoalgebra.mem_iSup] at hxCor'
  obtain ⟨f, hfS, hfsum⟩ := hxCor'
  rw [← hfsum, Finsupp.sum]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  obtain ⟨e, he⟩ := exists_convDual_restrict_ite K C (· = S)
  have hact : ∀ T : SimpleSubcoalgebra K C, ∀ y ∈ T.val,
      leftComodEndOfDual e y = if T = S then y else 0 := fun T y hy ↦ by
    by_cases hTS : T = S
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hTS)]
      exact leftComodEndOfDual_eq_self_of_eq_counit_subcoalgebra e T.val
        (fun z hz ↦ by simpa [hTS] using he T ⟨z, hz⟩) hy
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hTS)]
      exact leftComodEndOfDual_eq_zero_of_vanish_subcoalgebra e T.val
        (fun z hz ↦ by simpa [hTS] using he T ⟨z, hz⟩) hy
  have hfS_mem_B : f S ∈ B := by
    have hx' : leftComodEndOfDual e x ∈ B := leftComodEndOfDual_mem_of_isRightCoideal hB e hxB
    rw [← hfsum, Finsupp.sum, map_sum] at hx'
    have hsum : ∑ T ∈ f.support, leftComodEndOfDual e (f T) = f S := by
      rw [Finset.sum_eq_single S]
      · simpa using hact S (f S) (hfS S)
      · intro T _ hTS; simpa [hTS] using hact T (f T) (hfS T)
      · intro hnot; exact absurd hS hnot
    rwa [hsum] at hx'
  exact Submodule.mem_iSup_of_mem S ⟨hfS_mem_B, hfS S⟩

/-- The induced right-comodule coaction `B →ₗ[K] B ⊗[K] C` of a right coideal `B`. -/
noncomputable def rightCoidealCoact {B : Submodule K C} (hB : IsRightCoideal K B) :
    B →ₗ[K] B ⊗[K] C :=
  LinearMap.codRestrictOfInjective ((Coalgebra.comul (R := K) (A := C)).comp B.subtype)
    (B.subtype.rTensor C)
    (Module.Flat.rTensor_preserves_injective_linearMap B.subtype Subtype.val_injective)
    (fun b ↦ (isRightCoideal_def K B).mp hB b.property)

@[simp, grind =] theorem subtype_rTensor_rightCoidealCoact {B : Submodule K C}
    (hB : IsRightCoideal K B) (b : B) :
    B.subtype.rTensor C (rightCoidealCoact hB b) = Coalgebra.comul (R := K) (b : C) :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ b

/-- The character-evaluation map `j_t : B →ₗ[K] C` (`b ↦ ∑ t(b₁) b₂`) attached to a
right coideal `B` of a `K`-coalgebra `C` and a linear functional `t : B →ₗ[K] K`. -/
noncomputable def rightCoidealEval {B : Submodule K C} (hB : IsRightCoideal K B)
    (t : B →ₗ[K] K) : B →ₗ[K] C :=
  (_root_.TensorProduct.lid K C).toLinearMap ∘ₗ t.rTensor C ∘ₗ rightCoidealCoact hB

/-- Definitional formula for `Coalgebra.rightCoidealEval`. -/
theorem rightCoidealEval_def {B : Submodule K C} (hB : IsRightCoideal K B) (t : B →ₗ[K] K) :
    rightCoidealEval hB t =
      (_root_.TensorProduct.lid K C).toLinearMap ∘ₗ t.rTensor C ∘ₗ rightCoidealCoact hB :=
  (rfl)

/-- If a linear functional `f : C →ₗ[K] K` extends `t : B →ₗ[K] K`, then
`rightComodEndOfDual` agrees with `rightCoidealEval hB t` on `B`. -/
theorem rightComodEndOfDual_eq_rightCoidealEval_of_extends {B : Submodule K C}
    (hB : IsRightCoideal K B) (t : B →ₗ[K] K) (f : TauCeti.ConvolutionDual K C)
    (hf : ∀ b : B, f.ofConv b.val = t b) (b : B) :
    rightComodEndOfDual f b.val = rightCoidealEval hB t b := by
  have hcomp : f.ofConv ∘ₗ B.subtype = t := LinearMap.ext hf
  rw [rightComodEndOfDual_apply, rightCoidealEval_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ← subtype_rTensor_rightCoidealCoact hB b, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, hcomp]

/-- Applying the counit to `rightCoidealEval hB t b` recovers `t b`. -/
@[simp, grind =] theorem counit_rightCoidealEval {B : Submodule K C} (hB : IsRightCoideal K B)
    (t : B →ₗ[K] K) (b : B) :
    Coalgebra.counit (R := K) (rightCoidealEval hB t b) = t b := by
  obtain ⟨f, hf⟩ := Subspace.dualRestrict_surjective (W := B) t
  rw [← rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t (WithConv.toConv f)
    (fun x ↦ LinearMap.congr_fun hf x) b, counit_rightComodEndOfDual, WithConv.ofConv_toConv]
  exact LinearMap.congr_fun hf b

/-- `rightCoidealEval hB t` is right-colinear: `Δ (j_t b) = (j_t ⊗ id_C)(ρ_B b)`. -/
theorem comul_rightCoidealEval {B : Submodule K C} (hB : IsRightCoideal K B) (t : B →ₗ[K] K)
    (b : B) :
    Coalgebra.comul (R := K) (rightCoidealEval hB t b) =
      (rightCoidealEval hB t).rTensor C (rightCoidealCoact hB b) := by
  obtain ⟨f, hf⟩ := Subspace.dualRestrict_surjective (W := B) t
  have hfeq : ∀ x : B, (WithConv.toConv f).ofConv x.val = t x := fun x ↦ LinearMap.congr_fun hf x
  have hcomp : (rightComodEndOfDual (WithConv.toConv f)).toLinearMap ∘ₗ B.subtype =
      rightCoidealEval hB t :=
    LinearMap.ext fun x ↦ rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t _ hfeq x
  rw [← rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t _ hfeq b]
  have hco : _root_.TensorProduct.map (rightComodEndOfDual (WithConv.toConv f)).toLinearMap
        LinearMap.id (Coalgebra.comul (R := K) b.val) =
      Coalgebra.comul (R := K) (rightComodEndOfDual (WithConv.toConv f) b.val) :=
    (rightComodEndOfDual (WithConv.toConv f)).map_coact_apply b.val
  rw [← hco, ← subtype_rTensor_rightCoidealCoact hB b, ← LinearMap.rTensor_def,
    ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp]

/-- `rightCoidealEval hB t` preserves every subcoalgebra `D` of `C`. -/
theorem rightCoidealEval_mem_subcoalgebra {B : Submodule K C} (hB : IsRightCoideal K B)
    (t : B →ₗ[K] K) (D : TauCeti.Subcoalgebra K C) {b : B} (hb : (b : C) ∈ D) :
    rightCoidealEval hB t b ∈ D := by
  obtain ⟨f, hf⟩ := Subspace.dualRestrict_surjective (W := B) t
  rw [← rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t (WithConv.toConv f)
    (fun x ↦ LinearMap.congr_fun hf x) b]
  obtain ⟨z, hz⟩ := D.comul_mem hb
  rw [rightComodEndOfDual_apply, ← hz]
  clear hz
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a c =>
      simpa [_root_.TensorProduct.map_tmul] using SMulMemClass.smul_mem (f a.val) c.property
  | add _ _ h₁ h₂ => simpa only [map_add] using add_mem h₁ h₂

/-- `rightCoidealEval hB t` intertwines the left `C*`-action via `leftComodEndOfDual`. -/
theorem rightCoidealEval_leftComodEndOfDual {B : Submodule K C} (hB : IsRightCoideal K B)
    (t : B →ₗ[K] K) (g : TauCeti.ConvolutionDual K C) (b : B) :
    rightCoidealEval hB t ⟨leftComodEndOfDual g b.val,
      leftComodEndOfDual_mem_of_isRightCoideal hB g b.property⟩ =
      leftComodEndOfDual g (rightCoidealEval hB t b) := by
  obtain ⟨f, hf⟩ := Subspace.dualRestrict_surjective (W := B) t
  have hfeq : ∀ x : B, (WithConv.toConv f).ofConv x.val = t x := fun x ↦ LinearMap.congr_fun hf x
  rw [← rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t (WithConv.toConv f) hfeq,
    ← rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t (WithConv.toConv f) hfeq]
  have hact : ∀ c : C, leftComodEndOfDual g c =
      TauCeti.Comodule.convolutionAction (R := K) (C := C) (M := C) g c := fun c ↦
    LinearMap.congr_fun (leftComodEndOfDual_def g) c
  change rightComodEndOfDual (WithConv.toConv f) (leftComodEndOfDual g b.val) =
    leftComodEndOfDual g (rightComodEndOfDual (WithConv.toConv f) b.val)
  rw [hact b.val, hact]
  exact TauCeti.Comodule.Hom.map_convolutionAction (rightComodEndOfDual (WithConv.toConv f)) g b.val

/-- On a group-like element `g ∈ B`, `rightCoidealEval hB t` acts by scalar multiplication by
`t g`. -/
@[simp, grind =] theorem rightCoidealEval_groupLike {B : Submodule K C} (hB : IsRightCoideal K B)
    (t : B →ₗ[K] K) (g : GroupLike K C) (hg : (g : C) ∈ B) :
    rightCoidealEval hB t ⟨g, hg⟩ = t ⟨g, hg⟩ • (g : C) := by
  obtain ⟨f, hf⟩ := Subspace.dualRestrict_surjective (W := B) t
  rw [← rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t (WithConv.toConv f)
    (fun x ↦ LinearMap.congr_fun hf x) ⟨g, hg⟩, rightComodEndOfDual_apply,
    g.isGroupLikeElem_val.comul_eq_tmul_self, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul,
    WithConv.ofConv_toConv]
  exact congrArg (· • (g : C)) (LinearMap.congr_fun hf ⟨g, hg⟩)

/-- The kernel of `rightCoidealEval hB t`, viewed as a subspace of `C`, is a right coideal of `C`.
-/
theorem isRightCoideal_ker_rightCoidealEval {B : Submodule K C} (hB : IsRightCoideal K B)
    (t : B →ₗ[K] K) :
    IsRightCoideal K ((LinearMap.ker (rightCoidealEval hB t)).map B.subtype) := by
  obtain ⟨f, hf⟩ := Subspace.dualRestrict_surjective (W := B) t
  have hfeq : ∀ x : B, (WithConv.toConv f).ofConv x.val = t x := fun x ↦ LinearMap.congr_fun hf x
  have hker_eq : (LinearMap.ker (rightCoidealEval hB t)).map B.subtype =
      B ⊓ LinearMap.ker (rightComodEndOfDual (WithConv.toConv f)).toLinearMap := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply, Submodule.mem_inf,
      TauCeti.Comodule.Hom.coe_toLinearMap]
    constructor
    · rintro ⟨b, hb0, rfl⟩
      exact ⟨b.property,
        (rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t _ hfeq b).trans hb0⟩
    · rintro ⟨hxB, hx0⟩
      refine ⟨⟨x, hxB⟩, ?_, rfl⟩
      rw [← rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t _ hfeq ⟨x, hxB⟩]
      exact hx0
  rw [hker_eq]
  refine isRightCoideal_inf hB ?_
  rw [← convCoannihilator_rightPrincipal_eq_ker (WithConv.toConv f)]
  exact isRightCoideal_convCoannihilator_of_rightMul _ (fun _ ⟨a, ha⟩ g ↦
    ⟨a * g, by rw [ha, mul_assoc]⟩)

/-- Left `S*`-module structure on a simple subcoalgebra `S` via `convolutionAction`. -/
@[instance_reducible]
private noncomputable def simpleSubcoalgebraConvModule (S : SimpleSubcoalgebra K C) :
    Module (TauCeti.ConvolutionDual K S.val) S.val :=
  Module.compHom S.val
    (TauCeti.Comodule.convolutionAction (R := K) (C := S.val) (M := S.val)).toRingHom

/-- The `K`-module and `S*`-module structures on a simple subcoalgebra `S` form a scalar tower. -/
private lemma simpleSubcoalgebraConvModule_isScalarTower (S : SimpleSubcoalgebra K C) :
    let _ := simpleSubcoalgebraConvModule S
    IsScalarTower K (TauCeti.ConvolutionDual K S.val) S.val := by
  let _ := simpleSubcoalgebraConvModule S
  refine IsScalarTower.of_algebraMap_smul fun r x ↦ ?_
  change TauCeti.Comodule.convolutionAction (R := K) (C := S.val) (M := S.val)
    (algebraMap K (TauCeti.ConvolutionDual K S.val) r) x = r • x
  rw [(TauCeti.Comodule.convolutionAction (R := K) (C := S.val) (M := S.val)).commutes r]
  rfl

/-- An `S*`-linear endomorphism of `S.val` is a right `S.val`-comodule endomorphism of
`(S.val, Δ)`. -/
private lemma rightComodEnd_of_convDualLinearMap (S : SimpleSubcoalgebra K C)
    (T : @LinearMap (TauCeti.ConvolutionDual K S.val) (TauCeti.ConvolutionDual K S.val) _ _
      (RingHom.id _) S.val S.val _ _ (simpleSubcoalgebraConvModule S)
      (simpleSubcoalgebraConvModule S)) :
    ∃ U : TauCeti.Comodule.Hom K S.val S.val S.val, ∀ x : S.val, U x = T x := by
  let _ := simpleSubcoalgebraConvModule S
  have _ : IsScalarTower K (TauCeti.ConvolutionDual K S.val) S.val :=
    simpleSubcoalgebraConvModule_isScalarTower S
  let T_K : S.val →ₗ[K] S.val := T.restrictScalars K
  refine ⟨{ toLinearMap := T_K, map_coact := ?_ }, fun _ ↦ rfl⟩
  ext x
  simp only [LinearMap.comp_apply, TauCeti.Comodule.instSelf_coact]
  apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  have h1 : LinearMap.tensorComponent φ
      (_root_.TensorProduct.map T_K LinearMap.id (Coalgebra.comul x)) =
      T_K (LinearMap.tensorComponent φ (Coalgebra.comul x)) := by
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
  rw [h1]
  have hact : ∀ y : S.val, LinearMap.tensorComponent φ (Coalgebra.comul y) =
      (WithConv.toConv φ : TauCeti.ConvolutionDual K S.val) • y := fun y ↦ by
    change LinearMap.tensorComponent φ (Coalgebra.comul y) =
      TauCeti.Comodule.convolutionAction (R := K) (C := S.val) (M := S.val) (WithConv.toConv φ) y
    rw [TauCeti.Comodule.convolutionAction_apply, TauCeti.Comodule.instSelf_coact,
      WithConv.ofConv_toConv]
  change T (LinearMap.tensorComponent φ (Coalgebra.comul x)) =
    LinearMap.tensorComponent φ (Coalgebra.comul (T x))
  rw [hact x, hact (T x)]
  exact T.map_smul (WithConv.toConv φ) x

/-- Compatibility of `leftComodEndOfDual` on `C` and on a subcoalgebra `D` under dual restriction.
-/
private lemma subtype_leftComodEndOfDual_dualRestrict (D : TauCeti.Subcoalgebra K C)
    (f : TauCeti.ConvolutionDual K C) (x : D) :
    (TauCeti.Comodule.convolutionAction (R := K) (C := D) (M := D)
      (D.dualRestrictAlgHom f) x : C) = leftComodEndOfDual f x.val := by
  rw [TauCeti.Comodule.convolutionAction_apply, leftComodEndOfDual_apply,
    TauCeti.Comodule.instSelf_coact]
  have hco := CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom D) x
  rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hco
  rw [← hco, LinearMap.tensorComponent_map]
  have hcomp : f.ofConv ∘ₗ (PaperLib.Subcoalgebra.subtypeCoalgHom D : D →ₗ[K] C) =
      (D.dualRestrictAlgHom f).ofConv :=
    LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, CoalgHom.coe_linearMapOfClass,
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply, TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
  rw [hcomp]
  exact (PaperLib.Subcoalgebra.subtypeCoalgHom_apply D _).symm

/-- Extension of an injective right-coideal character-evaluation map on `B ⊓ S` to a
convolution-invertible functional on a simple subcoalgebra `S`. -/
private lemma exists_isUnit_convDual_simpleSubcoalgebra_of_injective {B : Submodule K C}
    (hB : IsRightCoideal K B) (t : B →ₗ[K] K) (S : SimpleSubcoalgebra K C)
    (hinj : ∀ x : B, (x : C) ∈ S.val → rightCoidealEval hB t x = 0 → x = 0) :
    ∃ fS : TauCeti.ConvolutionDual K S.val, IsUnit fS ∧
      ∀ b : B, (hb : (b : C) ∈ S.val) → fS.ofConv ⟨b.val, hb⟩ = t b := by
  let _ := simpleSubcoalgebraConvModule S
  have _ : IsScalarTower K (TauCeti.ConvolutionDual K S.val) S.val :=
    simpleSubcoalgebraConvModule_isScalarTower S
  have _ : IsSemisimpleModule (TauCeti.ConvolutionDual K S.val) S.val :=
    IsSemisimpleRing.isSemisimpleModule
  let M : Submodule (TauCeti.ConvolutionDual K S.val) S.val :=
    { carrier := {x : S.val | (x : C) ∈ B}
      add_mem' := fun hx hy ↦ B.add_mem hx hy
      zero_mem' := B.zero_mem
      smul_mem' := fun g x hx ↦ by
        obtain ⟨g', rfl⟩ := S.val.dualRestrictAlgHom_surjective g
        change (TauCeti.Comodule.convolutionAction (R := K) (C := S.val) (M := S.val)
          (S.val.dualRestrictAlgHom g') x : C) ∈ B
        rw [subtype_leftComodEndOfDual_dualRestrict]
        exact leftComodEndOfDual_mem_of_isRightCoideal hB g' hx }
  let toB : M → B := fun x ↦ ⟨x.val.val, x.property⟩
  have htoB_add : ∀ x y : M, toB (x + y) = toB x + toB y := fun x y ↦ Subtype.ext rfl
  let jS : M →ₗ[TauCeti.ConvolutionDual K S.val] S.val :=
    { toFun := fun x ↦ ⟨rightCoidealEval hB t (toB x),
        rightCoidealEval_mem_subcoalgebra hB t S.val x.val.property⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change rightCoidealEval hB t (toB (x + y)) =
          rightCoidealEval hB t (toB x) + rightCoidealEval hB t (toB y)
        rw [htoB_add x y, map_add]
      map_smul' := fun g x ↦ by
        obtain ⟨g', rfl⟩ := S.val.dualRestrictAlgHom_surjective g
        apply Subtype.ext
        have h1 : ((S.val.dualRestrictAlgHom g' • x).val : C) = leftComodEndOfDual g' x.val.val :=
          subtype_leftComodEndOfDual_dualRestrict S.val g' x.val
        let y : S.val := ⟨rightCoidealEval hB t (toB x),
          rightCoidealEval_mem_subcoalgebra hB t S.val x.val.property⟩
        have h2 : ((S.val.dualRestrictAlgHom g' • y : S.val) : C) =
            leftComodEndOfDual g' (rightCoidealEval hB t (toB x)) :=
          subtype_leftComodEndOfDual_dualRestrict S.val g' y
        change rightCoidealEval hB t (toB (S.val.dualRestrictAlgHom g' • x)) =
          ((S.val.dualRestrictAlgHom g' • y : S.val) : C)
        rw [h2, ← rightCoidealEval_leftComodEndOfDual hB t g' (toB x)]
        exact congrArg (rightCoidealEval hB t) (Subtype.ext h1) }
  have hjS_inj : Function.Injective jS := fun x y hxy ↦ by
    have hsub : rightCoidealEval hB t (toB x - toB y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hmem : ((toB x - toB y : B) : C) ∈ S.val :=
      S.val.toSubmodule.sub_mem x.val.property y.val.property
    have h0 := hinj _ hmem hsub
    exact Subtype.ext (Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h0)))
  let N : Submodule (TauCeti.ConvolutionDual K S.val) S.val := LinearMap.range jS
  let eMN : M ≃ₗ[TauCeti.ConvolutionDual K S.val] N := LinearEquiv.ofInjective jS hjS_inj
  obtain ⟨P, hMP⟩ := exists_isCompl M
  obtain ⟨Q, hNQ⟩ := exists_isCompl N
  have _ : FiniteDimensional K M :=
    Submodule.finiteDimensional_of_le (le_top : M.restrictScalars K ≤ ⊤)
  have _ : FiniteDimensional K N :=
    Submodule.finiteDimensional_of_le (le_top : N.restrictScalars K ≤ ⊤)
  have _ : FiniteDimensional K P :=
    Submodule.finiteDimensional_of_le (le_top : P.restrictScalars K ≤ ⊤)
  have _ : FiniteDimensional K Q :=
    Submodule.finiteDimensional_of_le (le_top : Q.restrictScalars K ≤ ⊤)
  have hfinPQ : Module.finrank K P = Module.finrank K Q := by
    have hM := ((M.prodEquivOfIsCompl P hMP).restrictScalars K).finrank_eq
    have hN := ((N.prodEquivOfIsCompl Q hNQ).restrictScalars K).finrank_eq
    rw [Module.finrank_prod] at hM hN
    have hMN : Module.finrank K M = Module.finrank K N := (eMN.restrictScalars K).finrank_eq
    omega
  obtain ⟨ePQ⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq
    (R := TauCeti.ConvolutionDual K S.val) K hfinPQ
  let eS : S.val ≃ₗ[TauCeti.ConvolutionDual K S.val] S.val :=
    (M.prodEquivOfIsCompl P hMP).symm.trans
      ((LinearEquiv.prodCongr eMN ePQ).trans (N.prodEquivOfIsCompl Q hNQ))
  obtain ⟨U, hU⟩ := rightComodEnd_of_convDualLinearMap S eS.toLinearMap
  have hU_bij : Function.Bijective U := by
    have hfun : (U : S.val → S.val) = eS := funext hU
    rw [hfun]
    exact eS.bijective
  let fS : TauCeti.ConvolutionDual K S.val :=
    WithConv.toConv (Coalgebra.counit (R := K) (A := S.val) ∘ₗ U.toLinearMap)
  refine ⟨fS, (bijective_rightComodEnd_iff_isUnit_counit_comp U).mp hU_bij, fun b hb ↦ ?_⟩
  change Coalgebra.counit (R := K) (U ⟨b.val, hb⟩) = t b
  rw [hU]
  have heS_apply : eS.toLinearMap ⟨b.val, hb⟩ = jS ⟨⟨b.val, hb⟩, b.property⟩ := by
    change (N.prodEquivOfIsCompl Q hNQ)
      ((LinearEquiv.prodCongr eMN ePQ) ((M.prodEquivOfIsCompl P hMP).symm ⟨b.val, hb⟩)) = _
    have hsymm : (M.prodEquivOfIsCompl P hMP).symm ⟨b.val, hb⟩ = (⟨⟨b.val, hb⟩, b.property⟩, 0) :=
      M.prodEquivOfIsCompl_symm_apply_left P hMP ⟨⟨b.val, hb⟩, b.property⟩
    rw [hsymm]
    simp only [LinearEquiv.prodCongr_apply, map_zero]
    rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]
    exact LinearEquiv.ofInjective_apply (f := jS) (h := hjS_inj) ⟨⟨b.val, hb⟩, b.property⟩
  rw [heS_apply]
  have hcounit : Coalgebra.counit (R := K) (jS ⟨⟨b.val, hb⟩, b.property⟩) =
      Coalgebra.counit (R := K)
        (PaperLib.Subcoalgebra.subtypeCoalgHom S.val (jS ⟨⟨b.val, hb⟩, b.property⟩)) :=
    (CoalgHomClass.counit_comp_apply (PaperLib.Subcoalgebra.subtypeCoalgHom S.val) _).symm
  rw [hcounit, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
  exact counit_rightCoidealEval hB t b

/-- **Right-coideal character-injectivity theorem**: for any right coideal `B` of a `K`-coalgebra
`C` and linear functional `t : B →ₗ[K] K`, the following four conditions are equivalent:
1. `rightCoidealEval hB t` is injective;
2. `rightCoidealEval hB t` is injective on `B ⊓ Corad(C)`;
3. `t` extends to a convolution-invertible functional `f : C*`;
4. `rightCoidealEval hB t` extends to a bijective right-colinear endomorphism of `(C, Δ)`. -/
theorem rightCoidealEval_injective_tfae {B : Submodule K C} (hB : IsRightCoideal K B)
    (t : B →ₗ[K] K) :
    List.TFAE
      [ Function.Injective (rightCoidealEval hB t),
        ∀ b : B, (b : C) ∈ (coradical K C).toSubmodule →
          rightCoidealEval hB t b = 0 → b = 0,
        ∃ f : TauCeti.ConvolutionDual K C, IsUnit f ∧ ∀ b : B, f.ofConv b.val = t b,
        ∃ U : TauCeti.Comodule.Hom K C C C,
          Function.Bijective U ∧ ∀ b : B, U b.val = rightCoidealEval hB t b ] := by
  tfae_have 1 → 2 := fun hinj b _ hb0 ↦ hinj (hb0.trans (map_zero (rightCoidealEval hB t)).symm)
  tfae_have 2 → 3 := fun hinj_cor ↦ by
    have hS : ∀ S : SimpleSubcoalgebra K C,
        ∃ fS : TauCeti.ConvolutionDual K S.val, IsUnit fS ∧
          ∀ b : B, (hb : (b : C) ∈ S.val) → fS.ofConv ⟨b.val, hb⟩ = t b := fun S ↦
      exists_isUnit_convDual_simpleSubcoalgebra_of_injective hB t S
        (fun b hbS hb0 ↦ hinj_cor b (S.le_coradical hbS) hb0)
    choose fS hfS_unit hfS_eq using hS
    let f₀ : TauCeti.ConvolutionDual K (coradical K C) := (coradicalDualAlgEquivPi K C).symm fS
    have hf₀_unit : IsUnit f₀ :=
      (isUnit_map_iff (coradicalDualAlgEquivPi K C).symm.toRingEquiv fS).mpr
        (Pi.isUnit_iff.mpr hfS_unit)
    have hf₀_eq : ∀ b : B, (hb : (b : C) ∈ coradical K C) →
        f₀.ofConv ⟨b.val, hb⟩ = t b := by
      intro b hb
      have hb_inf : b.val ∈ B ⊓ (coradical K C).toSubmodule := ⟨b.property, hb⟩
      rw [isRightCoideal_inf_coradical_eq_iSup hB, Submodule.mem_iSup_iff_exists_finsupp] at hb_inf
      obtain ⟨c, hc_mem, hc_sum⟩ := hb_inf
      have hbc : (⟨b.val, hb⟩ : coradical K C) =
          ∑ S ∈ c.support, S.toCoradicalCoalgHom ⟨c S, (hc_mem S).2⟩ := by
        apply Subtype.ext
        rw [← hc_sum, Finsupp.sum]
        have hcoe : (∑ S ∈ c.support, S.toCoradicalCoalgHom ⟨c S, (hc_mem S).2⟩ :
            coradical K C).val =
            ∑ S ∈ c.support, (S.toCoradicalCoalgHom ⟨c S, (hc_mem S).2⟩ : C) := by
          simpa only [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using
            map_sum (PaperLib.Subcoalgebra.subtypeCoalgHom (coradical K C))
              (fun S ↦ S.toCoradicalCoalgHom ⟨c S, (hc_mem S).2⟩) c.support
        rw [hcoe]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        exact (S.coe_toCoradicalCoalgHom_apply ⟨c S, (hc_mem S).2⟩).symm
      have hbb : b = ∑ S ∈ c.support, (⟨c S, (hc_mem S).1⟩ : B) := by
        apply Subtype.ext
        rw [← hc_sum, Finsupp.sum]
        simpa only [Submodule.subtype_apply] using
          (map_sum B.subtype (fun S ↦ (⟨c S, (hc_mem S).1⟩ : B)) c.support).symm
      rw [hbc, hbb, map_sum, map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← coradicalDualAlgEquivPi_apply K C f₀ S ⟨c S, (hc_mem S).2⟩,
        AlgEquiv.apply_symm_apply]
      exact hfS_eq S ⟨c S, (hc_mem S).1⟩ (hc_mem S).2
    let W : Submodule K C := B ⊔ (coradical K C).toSubmodule
    let g_sum : (B × (coradical K C).toSubmodule) →ₗ[K] W :=
      (Submodule.inclusion (le_sup_left : B ≤ W)).coprod
        (Submodule.inclusion (le_sup_right : (coradical K C).toSubmodule ≤ W))
    have hg_surj : Function.Surjective g_sum := fun w ↦ by
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp w.property
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext hxy⟩
    let φ_prod : (B × (coradical K C).toSubmodule) →ₗ[K] K :=
      t.coprod
        (f₀.ofConv ∘ₗ (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (coradical K C)).toLinearMap)
    have hker : LinearMap.ker g_sum ≤ LinearMap.ker φ_prod := by
      rintro ⟨b, c⟩ hbc
      rw [LinearMap.mem_ker] at hbc ⊢
      have hsum0 : (b : C) + (c : C) = 0 := congrArg Subtype.val hbc
      have hce : (c : C) = -(b : C) := eq_neg_of_add_eq_zero_right hsum0
      have hbCor : (b : C) ∈ coradical K C := by
        have hcneg : -(c : C) ∈ coradical K C := neg_mem c.property
        rwa [hce, neg_neg] at hcneg
      have hc_eq :
          PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (coradical K C) c = -⟨b.val, hbCor⟩ :=
        Subtype.ext <|
          (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv_def (coradical K C) c).trans hce
      simp only [φ_prod, LinearMap.coprod_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        hc_eq, map_neg, hf₀_eq b hbCor, add_neg_cancel]
    let φ_W : W →ₗ[K] K :=
      (LinearMap.ker g_sum).liftQ φ_prod hker ∘ₗ
        (g_sum.quotKerEquivOfSurjective hg_surj).symm.toLinearMap
    have hφ_W_apply : ∀ (b : B) (c : (coradical K C).toSubmodule),
        φ_W (g_sum (b, c)) = φ_prod (b, c) := fun b c ↦ by
      simp only [φ_W, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hq : (g_sum.quotKerEquivOfSurjective hg_surj).symm (g_sum (b, c)) =
          Submodule.Quotient.mk (b, c) :=
        (g_sum.quotKerEquivOfSurjective hg_surj).injective
          (by rw [LinearEquiv.apply_symm_apply]; rfl)
      rw [hq, Submodule.liftQ_apply]
    obtain ⟨f_lin, hf_lin⟩ := Subspace.dualRestrict_surjective (W := W) φ_W
    let f : TauCeti.ConvolutionDual K C := WithConv.toConv f_lin
    have hf_B : ∀ b : B, f.ofConv b.val = t b := fun b ↦ by
      have h1 := LinearMap.congr_fun hf_lin (g_sum (b, 0))
      rw [Submodule.dualRestrict_apply, hφ_W_apply] at h1
      simpa [f, g_sum, φ_prod] using h1
    have hf_Cor : (coradical K C).dualRestrictAlgHom f = f₀ := by
      apply WithConv.ext; apply LinearMap.ext; intro c
      rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
      let c' : (coradical K C).toSubmodule := ⟨c.val, c.property⟩
      have h1 := LinearMap.congr_fun hf_lin (g_sum (0, c'))
      rw [Submodule.dualRestrict_apply, hφ_W_apply] at h1
      have hc' : PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (coradical K C) c' = c :=
        Subtype.ext (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv_def (coradical K C) c')
      simpa [f, g_sum, φ_prod, c', hc'] using h1
    refine ⟨f, ?_, hf_B⟩
    rw [isUnit_convDual_iff_isUnit_dualRestrict_coradical, hf_Cor]
    exact hf₀_unit
  tfae_have 3 → 4 := fun ⟨f, hf_unit, hf_ext⟩ ↦
    ⟨rightComodEndOfDual f, (bijective_rightComodEndOfDual_iff_isUnit f).mpr hf_unit,
      fun b ↦ rightComodEndOfDual_eq_rightCoidealEval_of_extends hB t f hf_ext b⟩
  tfae_have 4 → 1 := fun ⟨U, hU_bij, hU_ext⟩ b₁ b₂ h ↦ by
    apply Subtype.ext
    apply hU_bij.1
    rw [hU_ext b₁, hU_ext b₂, h]
  tfae_have 2 → 1 := fun hinj_cor ↦ by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    let K_sub : Submodule K C := (LinearMap.ker (rightCoidealEval hB t)).map B.subtype
    have hK_ne : K_sub ≠ ⊥ := fun hbot ↦ hne <| eq_bot_iff.mpr fun b hb ↦ by
      have hmem : (b : C) ∈ K_sub := ⟨b, hb, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Submodule.mem_bot K).mpr (Subtype.ext hmem)
    have hinf := inf_coradical_ne_bot_of_isRightCoideal_ne_bot
      (isRightCoideal_ker_rightCoidealEval hB t) hK_ne
    obtain ⟨x, ⟨⟨b, hb0, rfl⟩, hxCor⟩, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot hinf
    exact hx0 (congrArg Subtype.val (hinj_cor b hxCor (LinearMap.mem_ker.mp hb0)))
  tfae_finish

end RightCoidealCoradical

/-! ### 4. Pointed coalgebras -/

section Pointed

variable (K : Type u) (C : Type v) [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- A `K`-coalgebra `C` is **pointed** if every simple subcoalgebra of `C` is `1`-dimensional over
`K`. -/
def IsPointed : Prop :=
  ∀ S : SimpleSubcoalgebra K C, Module.finrank K S.val = 1

/-- Definitional unfolding of `Coalgebra.IsPointed`. -/
theorem isPointed_def :
    IsPointed K C ↔ ∀ S : SimpleSubcoalgebra K C, Module.finrank K S.val = 1 :=
  Iff.rfl

/-- Characterization of `Coalgebra.IsPointed` in terms of `toSubmodule`. -/
@[simp, grind =] theorem isPointed_iff :
    IsPointed K C ↔ ∀ S : SimpleSubcoalgebra K C, Module.finrank K S.val.toSubmodule = 1 :=
  forall_congr' fun S ↦ by rw [(PaperLib.Subcoalgebra.toSubmoduleLinearEquiv S.val).finrank_eq]

variable {K C}

/-- Every `1`-dimensional subcoalgebra over a field `K` is spanned by a unique group-like element.
-/
private lemma exists_groupLike_eq_span_of_finrank_eq_one (D : TauCeti.Subcoalgebra K C)
    (h1 : Module.finrank K D = 1) :
    ∃ g : GroupLike K C, D = TauCeti.Subcoalgebra.groupLikeSpan g := by
  have h1' : Module.finrank K D.toSubmodule = 1 := by
    rwa [(PaperLib.Subcoalgebra.toSubmoduleLinearEquiv D).finrank_eq]
  have hne : D.toSubmodule ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at h1'; exact zero_ne_one h1'
  obtain ⟨v, hvD, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let bD : Module.Basis Unit K D.toSubmodule :=
    FiniteDimensional.basisSingleton Unit h1' ⟨v, hvD⟩ fun h ↦ hv0 (congrArg Subtype.val h)
  obtain ⟨t, ht⟩ := D.comul_mem hvD
  change _root_.TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype t =
    Coalgebra.comul (R := K) v at ht
  let bD2 := bD.tensorProduct bD
  let c : K := bD2.repr t ((), ())
  have ht_eq : t = c • (bD () ⊗ₜ[K] bD ()) :=
    bD2.repr.injective (by ext ⟨u₁, u₂⟩; simp [c, bD2])
  have hcomul_v : Coalgebra.comul (R := K) v = c • (v ⊗ₜ[K] v) := by
    rw [← ht, ht_eq, map_smul, _root_.TensorProduct.map_tmul]
    have hbD : D.toSubmodule.subtype (bD ()) = v := by
      rw [FiniteDimensional.basisSingleton_apply]; rfl
    rw [hbD]
  have hcounit_v : v = (c * Coalgebra.counit (R := K) v) • v := by
    have hl := congrArg (_root_.TensorProduct.lid K C) (Coalgebra.rTensor_counit_comul (R := K) v)
    rw [hcomul_v] at hl
    simpa [mul_smul] using hl.symm
  have hce : c * Coalgebra.counit (R := K) v = 1 := by
    have h0 : (1 - c * Coalgebra.counit (R := K) v) • v = 0 := by
      rw [sub_smul, one_smul, ← hcounit_v, sub_self]
    rcases smul_eq_zero.mp h0 with hsub | rfl
    · exact (sub_eq_zero.mp hsub).symm
    · exact absurd rfl hv0
  have hc0 : c ≠ 0 := fun hc ↦ by simp [hc] at hce
  let g : GroupLike K C :=
    ⟨c • v, ⟨by simp [map_smul, smul_eq_mul, hce], by
      simp [hcomul_v, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul,
        smul_smul]⟩⟩
  refine ⟨g, ?_⟩
  ext x
  rw [TauCeti.Subcoalgebra.mem_groupLikeSpan]
  constructor
  · intro hxD
    have hx_span : (⟨x, hxD⟩ : D.toSubmodule) ∈
        Submodule.span K ({bD ()} : Set D.toSubmodule) := by
      rw [show ({bD ()} : Set D.toSubmodule) = Set.range bD by
        ext u; simp only [Set.mem_singleton_iff, Set.mem_range]
        exact ⟨fun h ↦ ⟨(), h.symm⟩, fun ⟨⟨⟩, h⟩ ↦ h.symm⟩]
      rw [bD.span_eq]; trivial
    rw [Submodule.mem_span_singleton] at hx_span
    obtain ⟨r, hr⟩ := hx_span
    have hxv : r • v = x := by
      have := congrArg Subtype.val hr
      simpa [bD] using this
    refine ⟨r * c⁻¹, ?_⟩
    change (r * c⁻¹) • (c • v) = x
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one, hxv]
  · rintro ⟨r, rfl⟩
    exact SMulMemClass.smul_mem r (SMulMemClass.smul_mem c hvD)

/-- For every group-like element `g : GroupLike K C`, `groupLikeSpan g` is a simple subcoalgebra
of `C`. -/
private lemma isAtom_groupLikeSpan (g : GroupLike K C) :
    IsAtom (TauCeti.Subcoalgebra.groupLikeSpan g) := by
  refine ⟨fun hbot ↦ g.isGroupLikeElem_val.ne_zero ?_, fun D hD ↦ ?_⟩
  · have hmem : (g : C) ∈ (⊥ : TauCeti.Subcoalgebra K C) :=
      hbot ▸ TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan g
    exact TauCeti.Subcoalgebra.mem_bot.mp hmem
  · ext x
    rw [TauCeti.Subcoalgebra.mem_bot]
    refine ⟨fun hxD ↦ ?_, fun hx0 ↦ hx0 ▸ zero_mem D⟩
    by_contra hx0
    obtain ⟨r, rfl⟩ := TauCeti.Subcoalgebra.mem_groupLikeSpan.mp (hD.le hxD)
    have hr0 : r ≠ 0 := fun hr ↦ hx0 (by simp [hr])
    have hgD : (g : C) ∈ D := by
      simpa [smul_smul, inv_mul_cancel₀ hr0] using SMulMemClass.smul_mem r⁻¹ hxD
    exact hD.ne (le_antisymm hD.le (TauCeti.Subcoalgebra.groupLikeSpan_le.mpr hgD))

/-- For every `K`-coalgebra `C`, `groupLikeSetSpan Set.univ ≤ coradical K C`. -/
theorem groupLikeSetSpan_univ_le_coradical :
    TauCeti.Subcoalgebra.groupLikeSetSpan (Set.univ : Set (GroupLike K C)) ≤ coradical K C :=
  TauCeti.Subcoalgebra.groupLikeSetSpan_le.mpr fun g _ ↦
    (SimpleSubcoalgebra.le_coradical ⟨TauCeti.Subcoalgebra.groupLikeSpan g,
      isAtom_groupLikeSpan g⟩) (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan g)

/-- For a pointed `K`-coalgebra `C`, the coradical equals the subcoalgebra spanned by all
group-like elements. -/
theorem coradical_eq_groupLikeSetSpan_of_isPointed (hpt : IsPointed K C) :
    coradical K C = TauCeti.Subcoalgebra.groupLikeSetSpan (Set.univ : Set (GroupLike K C)) := by
  refine le_antisymm ?_ groupLikeSetSpan_univ_le_coradical
  rw [coradical_eq_iSup_simpleSubcoalgebra]
  refine iSup_le fun S ↦ ?_
  obtain ⟨g, hg⟩ := exists_groupLike_eq_span_of_finrank_eq_one S.val (hpt S)
  rw [hg]
  exact TauCeti.Subcoalgebra.groupLikeSpan_le.mpr
    (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan trivial)

/-- For a pointed `K`-coalgebra `C`, `rightCoidealEval hB t` is injective if and only if `t` does
not vanish on any group-like element in `B`. -/
theorem rightCoidealEval_injective_iff_of_isPointed (hpt : IsPointed K C)
    {B : Submodule K C} (hB : IsRightCoideal K B) (t : B →ₗ[K] K) :
    Function.Injective (rightCoidealEval hB t) ↔
      ∀ g : GroupLike K C, (hg : (g : C) ∈ B) → t ⟨g, hg⟩ ≠ 0 := by
  have htfae : Function.Injective (rightCoidealEval hB t) ↔
      ∀ b : B, (b : C) ∈ (coradical K C).toSubmodule →
        rightCoidealEval hB t b = 0 → b = 0 :=
    (rightCoidealEval_injective_tfae hB t).out 1 2
  rw [htfae]
  constructor
  · intro hinj g hg htg
    have hgCor : (g : C) ∈ (coradical K C).toSubmodule :=
      groupLikeSetSpan_univ_le_coradical
        (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan trivial)
    have h0 : rightCoidealEval hB t ⟨g, hg⟩ = 0 := by
      rw [rightCoidealEval_groupLike, htg, zero_smul]
    exact g.isGroupLikeElem_val.ne_zero (congrArg Subtype.val (hinj ⟨g, hg⟩ hgCor h0))
  · intro hne b hbCor hb0
    have hb_inf : b.val ∈ B ⊓ (coradical K C).toSubmodule := ⟨b.property, hbCor⟩
    rw [isRightCoideal_inf_coradical_eq_iSup hB, Submodule.mem_iSup_iff_exists_finsupp] at hb_inf
    obtain ⟨c, hc_mem, hc_sum⟩ := hb_inf
    have hbb : b = ∑ S ∈ c.support, (⟨c S, (hc_mem S).1⟩ : B) := by
      apply Subtype.ext
      rw [← hc_sum, Finsupp.sum]
      simpa only [Submodule.subtype_apply] using
        (map_sum B.subtype (fun S ↦ (⟨c S, (hc_mem S).1⟩ : B)) c.support).symm
    have hjb : ∑ S ∈ c.support, rightCoidealEval hB t ⟨c S, (hc_mem S).1⟩ = 0 := by
      rw [← map_sum, ← hbb, hb0]
    have hS0 : ∀ S ∈ c.support, rightCoidealEval hB t ⟨c S, (hc_mem S).1⟩ = 0 := by
      classical
      let z : DirectSum (SimpleSubcoalgebra K C) (fun S ↦ S.val.toSubmodule) :=
        ∑ S ∈ c.support, DirectSum.lof K (SimpleSubcoalgebra K C)
          (fun T : SimpleSubcoalgebra K C ↦ T.val.toSubmodule) S
          ⟨rightCoidealEval hB t ⟨c S, (hc_mem S).1⟩,
            rightCoidealEval_mem_subcoalgebra hB t S.val (hc_mem S).2⟩
      have hz :
          DirectSum.coeLinearMap (fun T : SimpleSubcoalgebra K C ↦ T.val.toSubmodule) z = 0 := by
        simp only [z, map_sum, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
        exact hjb
      have hz0 : z = 0 :=
        (iSupIndep_simpleSubcoalgebra (K := K) (C := C)).dfinsupp_lsum_injective
          (hz.trans (map_zero _).symm)
      intro S hS
      have hcomp :=
        congrArg (fun w : DirectSum (SimpleSubcoalgebra K C) (fun T ↦ T.val.toSubmodule) ↦
          (DirectSum.component K (SimpleSubcoalgebra K C)
            (fun T : SimpleSubcoalgebra K C ↦ T.val.toSubmodule) S w).val) hz0
      have heval :
          (DirectSum.component K (SimpleSubcoalgebra K C)
            (fun T : SimpleSubcoalgebra K C ↦ T.val.toSubmodule) S z).val =
            rightCoidealEval hB t ⟨c S, (hc_mem S).1⟩ := by
        have hsum :
            DirectSum.component K (SimpleSubcoalgebra K C)
              (fun T : SimpleSubcoalgebra K C ↦ T.val.toSubmodule) S z =
            ∑ T ∈ c.support,
              DirectSum.component K (SimpleSubcoalgebra K C)
                (fun U : SimpleSubcoalgebra K C ↦ U.val.toSubmodule) S
                (DirectSum.lof K (SimpleSubcoalgebra K C)
                  (fun U : SimpleSubcoalgebra K C ↦ U.val.toSubmodule) T
                  ⟨rightCoidealEval hB t ⟨c T, (hc_mem T).1⟩,
                    rightCoidealEval_mem_subcoalgebra hB t T.val (hc_mem T).2⟩) :=
          map_sum _ _ _
        rw [hsum, Finset.sum_eq_single S]
        · rw [DirectSum.component.lof_self]
        · intro T _ hTS
          rw [DirectSum.component.of, dite_eq_right_iff.mpr (fun h ↦ absurd h hTS)]
        · intro hnot; exact absurd hS hnot
      rw [← heval, hcomp, map_zero, Submodule.coe_zero]
    have hc0 : ∀ S ∈ c.support, c S = 0 := fun S hS ↦ by
      obtain ⟨g, hg⟩ := exists_groupLike_eq_span_of_finrank_eq_one S.val (hpt S)
      have hcS_mem : c S ∈ TauCeti.Subcoalgebra.groupLikeSpan g := hg ▸ (hc_mem S).2
      obtain ⟨r, hr⟩ := TauCeti.Subcoalgebra.mem_groupLikeSpan.mp hcS_mem
      by_cases hr0 : r = 0
      · rw [← hr, hr0, zero_smul]
      · have hgB : (g : C) ∈ B := by
          have : r • (g : C) ∈ B := hr.symm ▸ (hc_mem S).1
          simpa [smul_smul, inv_mul_cancel₀ hr0] using B.smul_mem r⁻¹ this
        have hsub : (⟨c S, (hc_mem S).1⟩ : B) = r • (⟨g, hgB⟩ : B) := Subtype.ext hr.symm
        have h0 := hS0 S hS
        rw [hsub, map_smul, rightCoidealEval_groupLike, smul_smul, smul_eq_zero] at h0
        rcases h0 with hrt | hg0
        · rcases mul_eq_zero.mp hrt with hr0' | ht0
          · exact absurd hr0' hr0
          · exact absurd ht0 (hne g hgB)
        · exact absurd hg0 g.isGroupLikeElem_val.ne_zero
    apply Subtype.ext
    rw [← hc_sum, Finsupp.sum]
    exact Finset.sum_eq_zero hc0

end Pointed

/-! ### 5. Non-vacuity and separating witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `Fin 2 →₀ ℚ` is a pointed coalgebra over `ℚ`. -/
theorem isPointed_finsupp_fin_two_rat : IsPointed ℚ (Fin 2 →₀ ℚ) := by
  intro S
  have hne : S.val.toSubmodule ≠ ⊥ := fun hbot ↦ S.property.1 <| by
    ext x; rw [← TauCeti.Subcoalgebra.mem_toSubmodule, hbot, Submodule.mem_bot,
      TauCeti.Subcoalgebra.mem_bot]
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ i : Fin 2, x i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx0 (Finsupp.ext hall)
  obtain ⟨i, hxi⟩ := hex
  let g : GroupLike ℚ (Fin 2 →₀ ℚ) :=
    ⟨Finsupp.single i (1 : ℚ),
      ⟨by simp [Finsupp.counit_single], by simp [Finsupp.comul_single]⟩⟩
  have hgS : (g : Fin 2 →₀ ℚ) ∈ S.val := by
    let ev : (Fin 2 →₀ ℚ) →ₗ[ℚ] ℚ := FunLike.evalLinearMap ℚ (Fin 2 →₀ ℚ) i
    have hact : rightComodEndOfDual (WithConv.toConv ev) x = x i • (g : Fin 2 →₀ ℚ) := by
      rw [rightComodEndOfDual_apply, WithConv.ofConv_toConv]
      have hxdecomp : x = x 0 • Finsupp.single (0 : Fin 2) (1 : ℚ) +
          x 1 • Finsupp.single (1 : Fin 2) (1 : ℚ) := by
        ext j; fin_cases j <;> simp
      conv_lhs => rw [hxdecomp]
      fin_cases i <;> simp [ev, g, Finsupp.comul_single]
    have hmem : rightComodEndOfDual (WithConv.toConv ev) x ∈ S.val := by
      obtain ⟨t, ht⟩ := S.val.comul_mem hxS
      rw [rightComodEndOfDual_apply, ← ht]; clear ht
      induction t using _root_.TensorProduct.inductionOn with
      | tmul a b => simpa [_root_.TensorProduct.map_tmul] using
          SMulMemClass.smul_mem (ev a.val) b.property
      | add _ _ h₁ h₂ => simpa only [map_add] using add_mem h₁ h₂
    rw [hact] at hmem
    simpa [smul_smul, inv_mul_cancel₀ hxi] using SMulMemClass.smul_mem (x i)⁻¹ hmem
  have hle : TauCeti.Subcoalgebra.groupLikeSpan g ≤ S.val :=
    TauCeti.Subcoalgebra.groupLikeSpan_le.mpr hgS
  have heq : TauCeti.Subcoalgebra.groupLikeSpan g = S.val :=
    (S.property.le_iff_eq (isAtom_groupLikeSpan g).1).mp hle
  rw [← heq, ← (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv
        (TauCeti.Subcoalgebra.groupLikeSpan g)).finrank_eq,
    TauCeti.Subcoalgebra.groupLikeSpan_toSubmodule]
  exact finrank_span_singleton g.isGroupLikeElem_val.ne_zero

/-- Negative `[Nontrivial]` witness: `TrigCoalgebra ℝ` is not pointed, since `⊤` is its unique
simple subcoalgebra and has dimension `2`. -/
theorem not_isPointed_trigCoalgebra_real : ¬ IsPointed ℝ (TrigCoalgebra ℝ) := by
  intro hpt
  have hatom : IsAtom (⊤ : TauCeti.Subcoalgebra ℝ (TrigCoalgebra ℝ)) := by
    refine ⟨fun hbot ↦ ?_, fun D hD ↦ ?_⟩
    · have h0 : TrigCoalgebra.cosGen ℝ = 0 :=
        TauCeti.Subcoalgebra.mem_bot.mp (hbot ▸ TauCeti.Subcoalgebra.mem_top _)
      have h1 : (TrigCoalgebra.cosGen ℝ).cosCoeff = (0 : TrigCoalgebra ℝ).cosCoeff :=
        congrArg TrigCoalgebra.cosCoeff h0
      rw [TrigCoalgebra.cosGen_cosCoeff, TrigCoalgebra.zero_cosCoeff] at h1
      exact one_ne_zero h1
    · exact (TrigCoalgebra.eq_bot_or_eq_top_subcoalgebra_trigCoalgebra_real D).resolve_right hD.ne
  have h1 : Module.finrank ℝ (⊤ : TauCeti.Subcoalgebra ℝ (TrigCoalgebra ℝ)) = 1 :=
    hpt ⟨⊤, hatom⟩
  rw [← (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv
        (⊤ : TauCeti.Subcoalgebra ℝ (TrigCoalgebra ℝ))).finrank_eq,
    TauCeti.Subcoalgebra.top_toSubmodule, finrank_top,
    TrigCoalgebra.finrank_trigCoalgebra ℝ] at h1
  norm_num at h1

/-- Concrete `[Nontrivial]` witness for Takeuchi's Lemma 14 on `PointedPrimitive ℚ (Fin 1)`: a
functional `f` is convolution-invertible if and only if `f(g) ≠ 0`. -/
theorem isUnit_convDual_pointedPrimitive_fin_one_rat_iff
    (f : TauCeti.ConvolutionDual ℚ (PointedPrimitive ℚ (Fin 1))) :
    IsUnit f ↔ f.ofConv (PointedPrimitive.g ℚ (Fin 1)) ≠ 0 := by
  rw [isUnit_convDual_iff_forall_simpleSubcoalgebra]
  let S₀ : SimpleSubcoalgebra ℚ (PointedPrimitive ℚ (Fin 1)) :=
    ⟨PointedPrimitive.subcoalgebraG ℚ (Fin 1),
      PointedPrimitive.isAtom_subcoalgebraG ℚ (Fin 1)⟩
  let g₀ : S₀.val := ⟨PointedPrimitive.g ℚ (Fin 1), PointedPrimitive.g_mem_subcoalgebraG⟩
  have hg₀_val : (g₀ : PointedPrimitive ℚ (Fin 1)) = PointedPrimitive.g ℚ (Fin 1) := rfl
  have hcomul : Coalgebra.comul (R := ℚ) g₀ = g₀ ⊗ₜ[ℚ] g₀ := by
    apply _root_.TensorProduct.map_injective_of_flat_flat
      (PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val).toLinearMap
      (PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val).toLinearMap
      (PaperLib.Subcoalgebra.subtypeCoalgHom_injective S₀.val)
      (PaperLib.Subcoalgebra.subtypeCoalgHom_injective S₀.val)
    have hmap :
        _root_.TensorProduct.map (PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val).toLinearMap
          (PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val).toLinearMap (Coalgebra.comul (R := ℚ) g₀) =
        Coalgebra.comul (R := ℚ) (PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val g₀) :=
      CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val) g₀
    rw [hmap, _root_.TensorProduct.map_tmul]
    change Coalgebra.comul (R := ℚ) (PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val g₀) =
      PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val g₀ ⊗ₜ[ℚ]
        PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val g₀
    rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
    exact (PointedPrimitive.isGroupLikeElem_g (R := ℚ) (I := Fin 1)).comul_eq_tmul_self
  have hcounit : Coalgebra.counit (R := ℚ) g₀ = 1 := by
    have h := CoalgHomClass.counit_comp_apply (PaperLib.Subcoalgebra.subtypeCoalgHom S₀.val) g₀
    rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at h
    exact h.symm.trans (PointedPrimitive.isGroupLikeElem_g (R := ℚ) (I := Fin 1)).counit_eq_one
  have hmul : ∀ a b : TauCeti.ConvolutionDual ℚ S₀.val,
      (a * b).ofConv g₀ = a.ofConv g₀ * b.ofConv g₀ := fun a b ↦ by
    rw [LinearMap.convMul_apply, hcomul, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
  constructor
  · intro h hall
    obtain ⟨u, hu⟩ := h S₀
    have hprod := DFunLike.congr_fun (congrArg WithConv.ofConv u.val_inv) g₀
    rw [hmul, hu, TauCeti.Subcoalgebra.dualRestrictAlgHom_apply, hg₀_val, hall, zero_mul,
      LinearMap.ofConv_one_eq_counit, hcounit] at hprod
    exact zero_ne_one hprod
  · intro hne S
    have hSeq : S = S₀ := Subtype.ext (PointedPrimitive.eq_subcoalgebraG_of_isAtom S.property)
    subst hSeq
    let invLin : Module.Dual ℚ S₀.val :=
      (f.ofConv (PointedPrimitive.g ℚ (Fin 1)))⁻¹ • Coalgebra.counit (R := ℚ) (A := S₀.val)
    have hExt : ∀ a b : TauCeti.ConvolutionDual ℚ S₀.val,
        a.ofConv g₀ = b.ofConv g₀ → a = b := by
      intro a b hval
      apply WithConv.ext; apply LinearMap.ext; intro x
      obtain ⟨r, hr⟩ := PointedPrimitive.mem_subcoalgebraG.mp x.property
      have hx : x = r • g₀ := Subtype.ext hr.symm
      rw [hx, map_smul, map_smul, hval]
    refine ⟨⟨S₀.val.dualRestrictAlgHom f, WithConv.toConv invLin,
      hExt _ _ ?_, hExt _ _ ?_⟩, rfl⟩
    · rw [hmul, TauCeti.Subcoalgebra.dualRestrictAlgHom_apply, WithConv.ofConv_toConv,
        LinearMap.ofConv_one_eq_counit, hg₀_val]
      simp [invLin, hcounit, mul_inv_cancel₀ hne]
    · rw [hmul, TauCeti.Subcoalgebra.dualRestrictAlgHom_apply, WithConv.ofConv_toConv,
        LinearMap.ofConv_one_eq_counit, hg₀_val]
      simp [invLin, hcounit, inv_mul_cancel₀ hne]

end Witnesses

end Coalgebra
