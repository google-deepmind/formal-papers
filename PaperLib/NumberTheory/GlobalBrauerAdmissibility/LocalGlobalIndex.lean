module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.IndexPeriod
public import TauCeti.NumberTheory.ClassFieldTheory.Global.InvariantSum
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Local and Global Period--Index Equality and Albert--Brauer--Hasse--Noether Theory

Bridges central-simple-algebra Brauer groups with local and global class field theory over
nonarchimedean local fields, archimedean completions, and number fields, proving the
Albert--Brauer--Hasse--Noether classification, local--global splitting, and local and global
period--index equality.

## Main declarations

* `TauCeti.ClassFieldTheory.invMap_brBaseChange`,
  `TauCeti.ClassFieldTheory.infiniteInvMap_brBaseChange`: Hasse invariant scaling under base change.
* `TauCeti.BrauerGroup.localInv`, `TauCeti.BrauerGroup.archimedeanInv`,
  `TauCeti.BrauerGroup.finiteInvAt`, `TauCeti.BrauerGroup.infiniteInvAt`: CSA Hasse invariants.
* `TauCeti.BrauerGroup.index_eq_orderOf_of_isNonarchimedeanLocalField`,
  `TauCeti.BrauerGroup.baseChange_eq_one_iff_index_dvd_finrank`,
  `TauCeti.Algebra.nonempty_algHom_of_finrank_eq_deg_of_isNonarchimedeanLocalField`,
  `TauCeti.BrauerGroup.natCard_index_eq_totient`: local period--index theory and `φ(n)` count.
* `TauCeti.BrauerGroup.eq_iff_forall_finiteInvAt_and_infiniteInvAt`,
  `TauCeti.BrauerGroup.exists_brauerGroup_of_sum_eq_zero`,
  `TauCeti.BrauerGroup.baseChange_eq_one_iff_forall_places`: ABHN and local--global splitting.
* `TauCeti.BrauerGroup.exists_finiteExtension_finrank_eq_orderOf_and_baseChange_eq_one`,
  `TauCeti.BrauerGroup.index_eq_orderOf_of_numberField`,
  `TauCeti.BrauerGroup.exists_brauerGroup_two_places`,
  `TauCeti.BrauerGroup.exists_index_eq_of_numberField`: global period--index equality and witnesses.
-/

public section

namespace TauCeti
/-! ### Cohomological local and archimedean Hasse invariant base-change scaling -/

namespace ClassFieldTheory
section NonarchimedeanBaseChange
open _root_.IntermediateField _root_.ValuativeRel

/-- **Local Hasse invariant scaling**: `brBaseChange K L` multiplies `invMap` by `[L : K]`. -/
theorem invMap_brBaseChange (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] (x : Br K) :
    invMap L (brBaseChange K L x) = Module.finrank K L • invMap K x := by
  obtain ⟨f, y, rfl⟩ := (mem_unramifiedBr_iff K).1 (unramifiedBr_eq_top K ▸ AddSubgroup.mem_top x)
  let U := unramifiedExtension K (SeparableClosure K) f
  let V := unramifiedExtension L (SeparableClosure L) f
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  have hτ (e : U) : τ (e : SeparableClosure K) ∈ V :=
    unramifiedExtension_le_restrictScalars_unramifiedExtension (K := K) L f
      (map_unramifiedExtension_le f τ ((_root_.IntermediateField.mem_map _).2 ⟨e, e.property, rfl⟩))
  let ι : U →ₐ[K] V := (τ.comp U.val).codRestrict (V.restrictScalars K).toSubalgebra hτ
  let _ : Algebra U V := ι.toAlgebra; let _ : Module U V := Algebra.toModule
  let _ : SMul U V := Algebra.toSMul
  have _ : IsScalarTower K U V := .of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  let _ := algebraicExtensionValuativeRel K U; let _ := algebraicExtensionNormedFieldTopology K U
  have _ := finiteExtension_isNonarchimedeanLocalField K U
  have _ := algebraicExtension_valuativeExtension K U
  let _ := algebraicExtensionValuativeRel L V; let _ := algebraicExtensionNormedFieldTopology L V
  have _ := finiteExtension_isNonarchimedeanLocalField L V
  have _ := algebraicExtension_valuativeExtension L V
  have _ : IsUnramified K U := isUnramified_unramifiedExtension
  have _ : IsUnramified L V := isUnramified_unramifiedExtension
  have _ : ValuativeExtension K V := _root_.ValuativeExtension.trans K L V
  have _ : ValuativeExtension U V := ι.valuativeExtension
  rw [brBaseChange_relBrInfl K L U V U.val V.val y, invMap_relBrInfl, invMap_relBrInfl,
    unramifiedInv_map_baseChange]
end NonarchimedeanBaseChange

section ArchimedeanBaseChange
open _root_.NumberField _root_.NumberField.InfinitePlace
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- **Archimedean Hasse invariant scaling**: for `w ∣ v`, `brBaseChange` scales `infiniteInvMap` by
`[L_w : K_v]`. -/
theorem infiniteInvMap_brBaseChange {K L : Type} [Field K] [Field L] [Algebra K L]
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] (y : Br v.Completion) :
    infiniteInvMap w (brBaseChange v.Completion w.Completion y) =
      Module.finrank v.Completion w.Completion • infiniteInvMap v y := by
  classical
  rcases v.isReal_or_isComplex with hv | hv
  · rcases w.isReal_or_isComplex with hw | hw
    · have hfin : Module.finrank v.Completion w.Completion = 1 := by
        have hm := InfinitePlace.mult_mul_finrank v w
        rwa [hv.mult_eq_one, hw.mult_eq_one, one_mul] at hm
      let e : v.Completion ≃+* w.Completion :=
        RingEquiv.ofBijective _ (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfin)
      let _ : Algebra w.Completion v.Completion := e.symm.toRingHom.toAlgebra
      let _ : Module w.Completion v.Completion := Algebra.toModule
      let _ : SMul w.Completion v.Completion := Algebra.toSMul
      have _ : IsScalarTower v.Completion w.Completion v.Completion :=
        .of_algebraMap_eq fun x ↦ (e.symm_apply_apply x).symm
      have hinj : Function.Injective (brBaseChange v.Completion w.Completion) :=
        Function.LeftInverse.injective fun z ↦
          (brBaseChange_brBaseChange v.Completion w.Completion v.Completion z).trans
            (brBaseChange_self v.Completion z)
      rw [hfin, one_nsmul, infiniteInvMap_apply_eq_ite, infiniteInvMap_apply_eq_ite,
        map_eq_zero_iff _ hinj]
    · have hfin : Module.finrank v.Completion w.Completion = 2 := by
        have hm := InfinitePlace.mult_mul_finrank v w
        rwa [hv.mult_eq_one, hw.mult_eq_two, one_mul] at hm
      have h2 : 2 • infiniteInvMap v y = 0 := by
        rw [← AddSubgroup.torsionBy.nsmul_iff]
        have hmem : infiniteInvMap v y ∈ Set.range (infiniteInvMap v) := ⟨y, rfl⟩
        rwa [range_infiniteInvMap_of_isReal v hv] at hmem
      rw [infiniteInvMap_eq_zero_of_isComplex w hw, hfin, h2]
  · rw [brCompletion_eq_zero_of_isComplex v hv y, map_zero, map_zero, map_zero, smul_zero]
end ArchimedeanBaseChange
end ClassFieldTheory

/-! ### Normalized CSA-Brauer Hasse invariants and local period--index theory -/

namespace BrauerGroup
section LocalPeriodIndex
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The **normalized local Hasse invariant** `Additive (BrauerGroup K) ≃+ ℚ/ℤ` of `K`. -/
noncomputable def localInv : Additive (BrauerGroup K) ≃+ AddCircle (1 : ℚ) :=
  (ClassFieldTheory.brauerGroupEquivBr K).trans (ClassFieldTheory.invMap K)

/-- Definitional characterization of `localInv K` via `brauerGroupEquivBr` and `invMap`. -/
theorem localInv_def : localInv K =
    (ClassFieldTheory.brauerGroupEquivBr K).trans (ClassFieldTheory.invMap K) := (rfl)

/-- Evaluation of `localInv K` on an additive Brauer class `x`. -/
@[simp, grind =] theorem localInv_apply (x : Additive (BrauerGroup K)) :
    localInv K x = ClassFieldTheory.invMap K (ClassFieldTheory.brauerGroupEquivBr K x) := (rfl)

/-- Evaluation of `(localInv K).symm` on an element `r : AddCircle (1 : ℚ)`. -/
@[simp] theorem localInv_symm_apply (r : AddCircle (1 : ℚ)) :
    (localInv K).symm r =
      (ClassFieldTheory.brauerGroupEquivBr K).symm ((ClassFieldTheory.invMap K).symm r) := (rfl)

/-- **Local Hasse invariant scaling**: base change along `L/K` scales `localInv` by `[L : K]`. -/
theorem localInv_baseChange (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] (x : BrauerGroup K) :
    localInv L (Additive.ofMul (baseChange K L x)) =
      Module.finrank K L • localInv K (Additive.ofMul x) := by
  rw [localInv_apply, localInv_apply, ClassFieldTheory.brauerGroupEquivBr_baseChange,
    ClassFieldTheory.invMap_brBaseChange]

/-- Over a nonarchimedean local field, `orderOf x = addOrderOf (localInv K (Additive.ofMul x))`. -/
theorem orderOf_eq_addOrderOf_localInv (x : BrauerGroup K) :
    _root_.orderOf x = addOrderOf (localInv K (Additive.ofMul x)) :=
  ((AddEquiv.addOrderOf_eq (localInv K) _).trans (addOrderOf_ofMul_eq_orderOf x)).symm

end LocalPeriodIndex

/-- **Local period--index equality**: over a nonarchimedean local field, `index x = orderOf x`. -/
theorem index_eq_orderOf_of_isNonarchimedeanLocalField (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : BrauerGroup K) :
    PaperLib.BrauerGroup.index x = _root_.orderOf x := by
  refine Nat.dvd_antisymm ?_ (orderOf_dvd_index x)
  let E := unramifiedExtension K (SeparableClosure K) (_root_.orderOf x)
  let _ := algebraicExtensionValuativeRel K E; let _ := algebraicExtensionNormedFieldTopology K E
  have _ := finiteExtension_isNonarchimedeanLocalField K E
  have _ := algebraicExtension_valuativeExtension K E
  have hfin : Module.finrank K E = _root_.orderOf x :=
    finrank_unramifiedExtension (orderOf_pos x).ne'
  have hsplit : baseChange K E x = 1 := Additive.ofMul.injective <| (localInv E).injective <| by
    rw [ofMul_one, map_zero, localInv_baseChange K E x, hfin, ← map_nsmul, ← ofMul_pow,
      pow_orderOf_eq_one, ofMul_one, map_zero]
  exact hfin ▸ PaperLib.BrauerGroup.index_dvd_finrank_of_baseChange_eq_one hsplit

section LocalPeriodIndex
open PaperLib.BrauerGroup (index index_ne_zero)
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Over a nonarchimedean local field, `index x = addOrderOf (localInv K (Additive.ofMul x))`. -/
theorem index_eq_addOrderOf_localInv (x : BrauerGroup K) :
    index x = addOrderOf (localInv K (Additive.ofMul x)) :=
  (index_eq_orderOf_of_isNonarchimedeanLocalField K x).trans (orderOf_eq_addOrderOf_localInv K x)

/-- **Local splitting criterion**: `L/K` splits `x : BrauerGroup K` iff `index x ∣ [L : K]`. -/
theorem baseChange_eq_one_iff_index_dvd_finrank (L : Type) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (x : BrauerGroup K) : baseChange K L x = 1 ↔ index x ∣ Module.finrank K L := by
  rw [← ofMul_eq_zero, ← AddEquiv.map_eq_zero_iff (localInv L), localInv_baseChange K L x,
    ← addOrderOf_dvd_iff_nsmul_eq_zero, ← index_eq_addOrderOf_localInv K x]

/-- Over a nonarchimedean local field `K`, every positive integer `n` occurs as `index x`. -/
theorem exists_index_eq_of_isNonarchimedeanLocalField {n : ℕ} (hn : 0 < n) :
    ∃ x : BrauerGroup.{0, 0} K, index x = n :=
  ⟨((localInv K).symm ((1 / n : ℚ) : AddCircle (1 : ℚ))).toMul, by
    rw [index_eq_addOrderOf_localInv, ofMul_toMul, AddEquiv.apply_symm_apply]
    exact AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) hn⟩

/-- **Enumeration by Schur index**: `Nat.card {x // index x = n} = Nat.totient n`. -/
theorem natCard_index_eq_totient (n : ℕ) :
    Nat.card {x : BrauerGroup.{0, 0} K // index x = n} = Nat.totient n := by
  have _ : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
  let e : {x : BrauerGroup.{0, 0} K // index x = n} ≃
      {z : AddCircle (1 : ℚ) // addOrderOf z = n} :=
    (Additive.ofMul.trans (localInv K).toEquiv).subtypeEquiv fun x ↦ by
      rw [Equiv.trans_apply, index_eq_addOrderOf_localInv]; rfl
  rw [Nat.card_congr e, AddCircle.card_addOrderOf_eq_totient]

/-- Over a nonarchimedean local field `K`, `{x : BrauerGroup K // index x = n}` is finite. -/
theorem finite_subtype_index_eq (n : ℕ) : Finite {x : BrauerGroup.{0, 0} K // index x = n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have _ : IsEmpty {x : BrauerGroup.{0, 0} K // index x = 0} :=
      ⟨fun x ↦ index_ne_zero x.val x.property⟩
    infer_instance
  · exact Nat.finite_of_card_ne_zero
      (by rw [natCard_index_eq_totient]; exact (Nat.totient_pos.mpr hn).ne')
end LocalPeriodIndex

section ArchimedeanAndGlobalDefs
open IsDedekindDomain _root_.NumberField _root_.NumberField.InfinitePlace
open PaperLib.BrauerGroup
  (index index_one index_eq_one_iff index_pos index_dvd_finrank_of_baseChange_eq_one)
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- The **normalized archimedean Hasse invariant** `Additive (BrauerGroup w.Completion) →+ ℚ/ℤ`. -/
noncomputable def archimedeanInv {K : Type} [Field K] (w : InfinitePlace K) :
    Additive (BrauerGroup w.Completion) →+ AddCircle (1 : ℚ) :=
  (ClassFieldTheory.infiniteInvMap w).comp
    (ClassFieldTheory.brauerGroupEquivBr w.Completion).toAddMonoidHom

/-- Definitional characterization of `archimedeanInv w` via `infiniteInvMap`. -/
theorem archimedeanInv_def {K : Type} [Field K] (w : InfinitePlace K) :
    archimedeanInv w = (ClassFieldTheory.infiniteInvMap w).comp
      (ClassFieldTheory.brauerGroupEquivBr w.Completion).toAddMonoidHom := (rfl)

/-- Evaluation of `archimedeanInv w` on an additive Brauer class over `w.Completion`. -/
@[simp, grind =] theorem archimedeanInv_apply {K : Type} [Field K] (w : InfinitePlace K)
    (y : Additive (BrauerGroup w.Completion)) : archimedeanInv w y =
      ClassFieldTheory.infiniteInvMap w (ClassFieldTheory.brauerGroupEquivBr w.Completion y) :=
  (rfl)

/-- `archimedeanInv w` is injective at every infinite place `w`. -/
theorem archimedeanInv_injective {K : Type} [Field K] (w : InfinitePlace K) :
    Function.Injective (archimedeanInv w) :=
  (ClassFieldTheory.infiniteInvMap_injective w).comp
    (ClassFieldTheory.brauerGroupEquivBr w.Completion).injective

/-- `archimedeanInv w y` vanishes if and only if `y = 0`. -/
theorem archimedeanInv_eq_zero_iff {K : Type} [Field K] (w : InfinitePlace K)
    (y : Additive (BrauerGroup w.Completion)) : archimedeanInv w y = 0 ↔ y = 0 :=
  map_eq_zero_iff _ (archimedeanInv_injective w)

/-- Explicit value of `archimedeanInv w`: `0` on `0` and `1/2` on any nonzero class. -/
theorem archimedeanInv_apply_eq_ite {K : Type} [Field K] (w : InfinitePlace K)
    [DecidableEq (Additive (BrauerGroup w.Completion))] (y : Additive (BrauerGroup w.Completion)) :
    archimedeanInv w y = if y = 0 then 0 else ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  rw [archimedeanInv_apply, ClassFieldTheory.infiniteInvMap_apply_eq_ite, AddEquiv.map_eq_zero_iff]
  congr

/-- At a real place `w`, the range of `archimedeanInv w` is the `2`-torsion `(1/2)ℤ/ℤ` of `ℚ/ℤ`. -/
theorem range_archimedeanInv_of_isReal {K : Type} [Field K] (w : InfinitePlace K) (hw : w.IsReal) :
    Set.range (archimedeanInv w) =
      (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ) : Set (AddCircle (1 : ℚ))) := by
  rw [archimedeanInv_def, AddMonoidHom.coe_comp, Set.range_comp, AddEquiv.coe_toAddMonoidHom,
    (ClassFieldTheory.brauerGroupEquivBr w.Completion).surjective.range_eq, Set.image_univ,
    ClassFieldTheory.range_infiniteInvMap_of_isReal w hw]

/-- At a complex place `w`, `archimedeanInv w` vanishes identically. -/
theorem archimedeanInv_eq_zero_of_isComplex {K : Type} [Field K] (w : InfinitePlace K)
    (hw : w.IsComplex) (y : Additive (BrauerGroup w.Completion)) : archimedeanInv w y = 0 :=
  ClassFieldTheory.infiniteInvMap_eq_zero_of_isComplex w hw _

/-- **Archimedean Hasse invariant scaling**: for `w ∣ v`, scalar extension scales `archimedeanInv`
by `[L_w : K_v]`. -/
theorem archimedeanInv_baseChange {K L : Type} [Field K] [Field L] [Algebra K L]
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] (y : BrauerGroup v.Completion) :
    archimedeanInv w (Additive.ofMul (baseChange v.Completion w.Completion y)) =
      Module.finrank v.Completion w.Completion • archimedeanInv v (Additive.ofMul y) := by
  rw [archimedeanInv_apply, archimedeanInv_apply, ClassFieldTheory.brauerGroupEquivBr_baseChange,
    ClassFieldTheory.infiniteInvMap_brBaseChange]

/-- At an infinite place `w`, `orderOf y = addOrderOf (archimedeanInv w (Additive.ofMul y))`. -/
theorem orderOf_eq_addOrderOf_archimedeanInv {K : Type} [Field K] (w : InfinitePlace K)
    (y : BrauerGroup w.Completion) :
    _root_.orderOf y = addOrderOf (archimedeanInv w (Additive.ofMul y)) := by
  rw [addOrderOf_injective (archimedeanInv w) (archimedeanInv_injective w),
    addOrderOf_ofMul_eq_orderOf]

/-- **Archimedean period--index equality**: over `w.Completion`, `index y = orderOf y`. -/
theorem index_eq_orderOf_of_infinitePlace {K : Type} [Field K] (w : InfinitePlace K)
    (y : BrauerGroup w.Completion) : index y = _root_.orderOf y := by
  rcases w.isReal_or_isComplex with hw | hw
  · let e : w.Completion ≃+* ℝ := Completion.ringEquivRealOfIsReal hw
    let _ : Algebra w.Completion ℝ := e.toRingHom.toAlgebra
    let _ : Module w.Completion ℝ := Algebra.toModule; let _ : SMul w.Completion ℝ := Algebra.toSMul
    let _ : Algebra w.Completion ℂ := ((algebraMap ℝ ℂ).comp e.toRingHom).toAlgebra
    let _ : Module w.Completion ℂ := Algebra.toModule; let _ : SMul w.Completion ℂ := Algebra.toSMul
    have _ : IsScalarTower w.Completion ℝ ℂ := .of_algebraMap_eq fun _ ↦ rfl
    have hfinR : Module.finrank w.Completion ℝ = 1 :=
      _root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr e.bijective
    have _ : FiniteDimensional w.Completion ℝ := Module.finite_of_finrank_pos (hfinR ▸ Nat.one_pos)
    have _ : FiniteDimensional w.Completion ℂ := Module.Finite.trans ℝ ℂ
    have hfinC : Module.finrank w.Completion ℂ = 2 := by
      rw [← Module.finrank_mul_finrank w.Completion ℝ ℂ, hfinR, one_mul,
        Complex.finrank_real_complex]
    have hsplitC : baseChange w.Completion ℂ y = 1 :=
      Additive.ofMul.injective <| (ClassFieldTheory.brauerGroupEquivBr ℂ).injective <|
        Subsingleton.elim _ _
    have hdvd2 : index y ∣ 2 := hfinC ▸ index_dvd_finrank_of_baseChange_eq_one hsplitC
    by_cases hy : y = 1
    · rw [hy, index_one, orderOf_one]
    · have hidx2 : index y = 2 := by
        have := Nat.le_of_dvd two_pos hdvd2; have := index_pos y
        have := mt index_eq_one_iff.mp hy; omega
      have := Nat.le_of_dvd two_pos (hidx2 ▸ orderOf_dvd_index y)
      have := orderOf_pos y; have := mt orderOf_eq_one_iff.mp hy; omega
  · have hy : y = 1 := Additive.ofMul.injective <|
      (ClassFieldTheory.brauerGroupEquivBr w.Completion).injective <|
        (ClassFieldTheory.brCompletion_eq_zero_of_isComplex w hw _).trans
          (by rw [ofMul_one, map_zero])
    rw [hy, index_one, orderOf_one]

/-- Over `w.Completion`, `index y = addOrderOf (archimedeanInv w (Additive.ofMul y))`. -/
theorem index_eq_addOrderOf_archimedeanInv {K : Type} [Field K] (w : InfinitePlace K)
    (y : BrauerGroup w.Completion) : index y = addOrderOf (archimedeanInv w (Additive.ofMul y)) :=
  (index_eq_orderOf_of_infinitePlace w y).trans (orderOf_eq_addOrderOf_archimedeanInv w y)

/-- Over any archimedean completion, every Brauer class has Schur index `1` or `2`. -/
theorem index_eq_one_or_two_of_infinitePlace {K : Type} [Field K] (w : InfinitePlace K)
    (y : BrauerGroup.{0, 0} w.Completion) : index y = 1 ∨ index y = 2 := by
  classical
  rw [index_eq_addOrderOf_archimedeanInv, archimedeanInv_apply_eq_ite]
  split_ifs
  · exact Or.inl addOrderOf_zero
  · exact Or.inr
      (by simpa using AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) (n := 2) two_pos)

/-- The **normalized local Hasse invariant at a finite place** `v` of `K` on `BrauerGroup K`. -/
noncomputable def finiteInvAt (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Additive (BrauerGroup K) →+ AddCircle (1 : ℚ) :=
  (ClassFieldTheory.finiteInvAt K v).comp (ClassFieldTheory.brauerGroupEquivBr K).toAddMonoidHom

/-- Definitional characterization of `finiteInvAt K v` via `ClassFieldTheory.finiteInvAt`. -/
theorem finiteInvAt_def (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    finiteInvAt K v = (ClassFieldTheory.finiteInvAt K v).comp
      (ClassFieldTheory.brauerGroupEquivBr K).toAddMonoidHom := (rfl)

/-- Evaluation of `finiteInvAt K v` on an additive global Brauer class. -/
@[simp, grind =] theorem finiteInvAt_apply (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : Additive (BrauerGroup K)) : finiteInvAt K v x =
      ClassFieldTheory.finiteInvAt K v (ClassFieldTheory.brauerGroupEquivBr K x) := (rfl)

/-- Bridge identity: `finiteInvAt K v` equals `localInv (v.adicCompletion K)` after `baseChange`. -/
theorem finiteInvAt_ofMul_eq_localInv_baseChange (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : BrauerGroup K) :
    finiteInvAt K v (Additive.ofMul x) =
      localInv (v.adicCompletion K) (Additive.ofMul (baseChange K (v.adicCompletion K) x)) := by
  rw [finiteInvAt_apply, ClassFieldTheory.finiteInvAt_apply, localInv_apply,
    ClassFieldTheory.brauerGroupEquivBr_baseChange]

/-- `finiteInvAt K v` vanishes on `x` iff `x` splits over `v.adicCompletion K`. -/
theorem finiteInvAt_ofMul_eq_zero_iff (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : BrauerGroup K) :
    finiteInvAt K v (Additive.ofMul x) = 0 ↔ baseChange K (v.adicCompletion K) x = 1 := by
  rw [finiteInvAt_ofMul_eq_localInv_baseChange, AddEquiv.map_eq_zero_iff, ofMul_eq_zero]

/-- The **normalized local Hasse invariant at an infinite place** `w` of `K` on `BrauerGroup K`. -/
noncomputable def infiniteInvAt (K : Type) [Field K] (w : InfinitePlace K) :
    Additive (BrauerGroup K) →+ AddCircle (1 : ℚ) :=
  (ClassFieldTheory.infiniteInvAt K w).comp (ClassFieldTheory.brauerGroupEquivBr K).toAddMonoidHom

/-- Definitional characterization of `infiniteInvAt K w` via `ClassFieldTheory.infiniteInvAt`. -/
theorem infiniteInvAt_def (K : Type) [Field K] (w : InfinitePlace K) :
    infiniteInvAt K w = (ClassFieldTheory.infiniteInvAt K w).comp
      (ClassFieldTheory.brauerGroupEquivBr K).toAddMonoidHom := (rfl)

/-- Evaluation of `infiniteInvAt K w` on an additive Brauer class. -/
@[simp, grind =] theorem infiniteInvAt_apply (K : Type) [Field K] (w : InfinitePlace K)
    (x : Additive (BrauerGroup K)) : infiniteInvAt K w x =
      ClassFieldTheory.infiniteInvAt K w (ClassFieldTheory.brauerGroupEquivBr K x) := (rfl)

/-- Bridge identity: `infiniteInvAt K w` equals `archimedeanInv w` after `baseChange`. -/
theorem infiniteInvAt_ofMul_eq_archimedeanInv_baseChange (K : Type) [Field K]
    (w : InfinitePlace K) (x : BrauerGroup K) :
    infiniteInvAt K w (Additive.ofMul x) =
      archimedeanInv w (Additive.ofMul (baseChange K w.Completion x)) := by
  rw [infiniteInvAt_apply, ClassFieldTheory.infiniteInvAt_apply, archimedeanInv_apply,
    ClassFieldTheory.brauerGroupEquivBr_baseChange]

/-- `infiniteInvAt K w` vanishes on `x` iff `x` splits over `w.Completion`. -/
theorem infiniteInvAt_ofMul_eq_zero_iff (K : Type) [Field K] (w : InfinitePlace K)
    (x : BrauerGroup K) :
    infiniteInvAt K w (Additive.ofMul x) = 0 ↔ baseChange K w.Completion x = 1 := by
  rw [infiniteInvAt_ofMul_eq_archimedeanInv_baseChange, archimedeanInv_eq_zero_iff, ofMul_eq_zero]

/-- At any complex archimedean place `w`, `infiniteInvAt K w` vanishes identically. -/
theorem infiniteInvAt_eq_zero_of_isComplex (K : Type) [Field K] (w : InfinitePlace K)
    (hw : w.IsComplex) (x : Additive (BrauerGroup K)) : infiniteInvAt K w x = 0 :=
  ClassFieldTheory.infiniteInvAt_eq_zero_of_isComplex K w hw _

/-- At every archimedean place `w`, `infiniteInvAt K w x` lies in the `2`-torsion of `ℚ/ℤ`. -/
theorem infiniteInvAt_mem_torsionBy_two (K : Type) [Field K] (w : InfinitePlace K)
    (x : Additive (BrauerGroup K)) :
    infiniteInvAt K w x ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ) :=
  ClassFieldTheory.infiniteInvAt_mem_torsionBy_two K w _
end ArchimedeanAndGlobalDefs

/-! ### Albert--Brauer--Hasse--Noether classification and global period--index equality -/

section GlobalTheory
open IsDedekindDomain _root_.NumberField _root_.NumberField.InfinitePlace Polynomial
open _root_.ValuativeRel _root_.IsLocalRing
open PaperLib.BrauerGroup
  (index index_one index_eq_one_iff index_dvd_finrank_of_baseChange_eq_one)
open scoped AdicCompletionExtension WithZero _root_.IntermediateField
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable (K : Type) [Field K]

private theorem baseChange_infiniteCompletion_tower (L : Type) [Field L] [Algebra K L]
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] (x : BrauerGroup K) :
    baseChange L w.Completion (baseChange K L x) =
      baseChange v.Completion w.Completion (baseChange K v.Completion x) := by
  rw [← MonoidHom.comp_apply, baseChange_comp K L w.Completion, ← MonoidHom.comp_apply,
    baseChange_comp K v.Completion w.Completion]

variable [NumberField K]

/-- **Finiteness of ramification support**: `finiteInvAt K v x = 0` for almost all `v`. -/
theorem hasFiniteSupport_finiteInvAt (x : Additive (BrauerGroup K)) :
    (fun v : HeightOneSpectrum (𝓞 K) ↦ finiteInvAt K v x).HasFiniteSupport :=
  ClassFieldTheory.hasFiniteSupport_finiteInvAt K (ClassFieldTheory.brauerGroupEquivBr K x)

/-- **ABHN Hasse principle**: `x = 1` iff `x` splits over all finite and infinite completions. -/
theorem eq_one_iff_forall_baseChange_eq_one (x : BrauerGroup K) :
    x = 1 ↔ (∀ v : HeightOneSpectrum (𝓞 K), baseChange K (v.adicCompletion K) x = 1) ∧
      ∀ w : InfinitePlace K, baseChange K w.Completion x = 1 := by
  refine ⟨fun hx ↦ by subst hx; exact ⟨fun _ ↦ map_one _, fun _ ↦ map_one _⟩, fun ⟨hfin, hinf⟩ ↦ ?_⟩
  refine Additive.ofMul.injective <| (ClassFieldTheory.brauerGroupEquivBr K).injective <|
    ClassFieldTheory.brLocalization_injective K ?_
  rw [ofMul_one, map_zero, map_zero]
  refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
  · rw [ClassFieldTheory.brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply,
      ← ClassFieldTheory.brauerGroupEquivBr_baseChange, hfin v, ofMul_one, map_zero]
  · rw [ClassFieldTheory.brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply,
      ← ClassFieldTheory.brauerGroupEquivBr_baseChange, hinf w, ofMul_one, map_zero]

/-- `x : BrauerGroup K` is trivial iff `finiteInvAt` and `infiniteInvAt` vanish everywhere. -/
theorem eq_one_iff_forall_finiteInvAt_and_infiniteInvAt (x : BrauerGroup K) :
    x = 1 ↔ (∀ v, finiteInvAt K v (Additive.ofMul x) = 0) ∧
      ∀ w, infiniteInvAt K w (Additive.ofMul x) = 0 := by
  simp_rw [finiteInvAt_ofMul_eq_zero_iff, infiniteInvAt_ofMul_eq_zero_iff]
  exact eq_one_iff_forall_baseChange_eq_one K x

/-- **Injectivity of global invariants**: `x = y` iff local invariants agree at all places. -/
theorem eq_iff_forall_finiteInvAt_and_infiniteInvAt (x y : BrauerGroup K) :
    x = y ↔ (∀ v, finiteInvAt K v (Additive.ofMul x) = finiteInvAt K v (Additive.ofMul y)) ∧
      ∀ w, infiniteInvAt K w (Additive.ofMul x) = infiniteInvAt K w (Additive.ofMul y) := by
  rw [← div_eq_one, eq_one_iff_forall_finiteInvAt_and_infiniteInvAt]
  simp only [ofMul_div, map_sub, sub_eq_zero]

/-- **Global Brauer reciprocity**: for `S` containing the support of `x`, `∑ inv_v = 0` in `ℚ/ℤ`. -/
theorem sum_finiteInvAt_add_sum_infiniteInvAt_eq_zero (x : BrauerGroup K)
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ClassFieldTheory.brauerSupport K
      (ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul x)) ⊆ S) :
    ∑ v ∈ S, finiteInvAt K v (Additive.ofMul x) +
      ∑ w : InfinitePlace K, infiniteInvAt K w (Additive.ofMul x) = 0 := by
  simp only [finiteInvAt_apply, infiniteInvAt_apply]
  rw [← ClassFieldTheory.sumLocalInv_brLocalization K _ hS]
  exact ClassFieldTheory.sumLocalInv_brLocalization_eq_zero K _

/-- **Exactness of the global Brauer sequence**: every admissible local invariant family `(f, g)`
with total sum `0` in `ℚ/ℤ` is realized by a global Brauer class `x : BrauerGroup K`. -/
theorem exists_brauerGroup_of_sum_eq_zero (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : HeightOneSpectrum (𝓞 K) → AddCircle (1 : ℚ)) (hS : ∀ v ∉ S, f v = 0)
    (g : InfinitePlace K → AddCircle (1 : ℚ))
    (hgr : ∀ w : InfinitePlace K, w.IsReal → g w ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2)
    (hgc : ∀ w : InfinitePlace K, w.IsComplex → g w = 0)
    (hsum : ∑ v ∈ S, f v + ∑ w : InfinitePlace K, g w = 0) :
    ∃ x : BrauerGroup K, (∀ v, finiteInvAt K v (Additive.ofMul x) = f v) ∧
      ∀ w, infiniteInvAt K w (Additive.ofMul x) = g w := by
  obtain ⟨y, hyf, hyg⟩ := ClassFieldTheory.exists_br_of_sum_eq_zero K S f hS g hgr hgc hsum
  refine ⟨((ClassFieldTheory.brauerGroupEquivBr K).symm y).toMul, fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [finiteInvAt_apply, ofMul_toMul, AddEquiv.apply_symm_apply, hyf]
  · rw [infiniteInvAt_apply, ofMul_toMul, AddEquiv.apply_symm_apply, hyg]

/-- **ABHN CSA classification**: `A, B : CSA.{0, 0} K` are Brauer equivalent iff their local Hasse
invariants agree at all finite and infinite places of `K`. -/
theorem isBrauerEquivalent_iff_forall_finiteInvAt_and_infiniteInvAt (A B : CSA.{0, 0} K) :
    IsBrauerEquivalent A B ↔
      (∀ v, finiteInvAt K v (Additive.ofMul (mk A)) = finiteInvAt K v (Additive.ofMul (mk B))) ∧
      ∀ w, infiniteInvAt K w (Additive.ofMul (mk A)) = infiniteInvAt K w (Additive.ofMul (mk B)) :=
  mk_eq_mk_iff.symm.trans (eq_iff_forall_finiteInvAt_and_infiniteInvAt K (mk A) (mk B))

/-- **ABHN central division algebra classification**: `D₁` and `D₂` are `K`-isomorphic iff their
Brauer classes have equal local Hasse invariants everywhere. -/
theorem nonempty_algEquiv_iff_forall_finiteInvAt_and_infiniteInvAt (D₁ D₂ : Type)
    [DivisionRing D₁] [Algebra K D₁] [Algebra.IsCentral K D₁] [FiniteDimensional K D₁]
    [DivisionRing D₂] [Algebra K D₂] [Algebra.IsCentral K D₂] [FiniteDimensional K D₂] :
    Nonempty (D₁ ≃ₐ[K] D₂) ↔
      (∀ v, finiteInvAt K v (Additive.ofMul (mk (CSA.of K D₁))) =
          finiteInvAt K v (Additive.ofMul (mk (CSA.of K D₂)))) ∧
      ∀ w, infiniteInvAt K w (Additive.ofMul (mk (CSA.of K D₁))) =
          infiniteInvAt K w (Additive.ofMul (mk (CSA.of K D₂))) :=
  isBrauerEquivalent_iff_nonempty_algEquiv.symm.trans
    (isBrauerEquivalent_iff_forall_finiteInvAt_and_infiniteInvAt K (CSA.of K D₁) (CSA.of K D₂))

/-- **ABHN CSA splitting**: `A : CSA.{0, 0} K` splits over `K` iff it splits at every place. -/
theorem isSplittingField_self_iff_forall_places (A : CSA.{0, 0} K) :
    Algebra.IsSplittingField K A K ↔
      (∀ v : HeightOneSpectrum (𝓞 K), baseChange K (v.adicCompletion K) (mk A) = 1) ∧
      ∀ w : InfinitePlace K, baseChange K w.Completion (mk A) = 1 := by
  have hmk : mk A = mk (CSA.of K A) := rfl
  rw [← mk_eq_one_iff_isSplittingField K A, ← hmk]
  exact eq_one_iff_forall_baseChange_eq_one K (mk A)

/-- **ABHN matrix criterion**: `A ≃ₐ[K] M_{deg K A}(K)` iff `A` splits at all places of `K`. -/
theorem nonempty_algEquiv_matrix_deg_iff_forall_places (A : CSA.{0, 0} K) :
    Nonempty (A ≃ₐ[K] Matrix (Fin (Algebra.deg K A)) (Fin (Algebra.deg K A)) K) ↔
      (∀ v : HeightOneSpectrum (𝓞 K), baseChange K (v.adicCompletion K) (mk A) = 1) ∧
      ∀ w : InfinitePlace K, baseChange K w.Completion (mk A) = 1 := by
  rw [← isSplittingField_self_iff_forall_places K A, Algebra.isSplittingField_self_iff]
  refine ⟨fun ⟨e⟩ ↦ ⟨Algebra.deg K A, ⟨e⟩⟩, fun ⟨n, ⟨e⟩⟩ ↦ ?_⟩
  have hsq : Algebra.deg K A ^ 2 = n ^ 2 := by
    rw [Algebra.deg_sq K A, e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, sq]
  obtain rfl : Algebra.deg K A = n := Nat.pow_left_injective two_ne_zero hsq
  exact ⟨e⟩

private theorem baseChange_adicCompletion_tower (L : Type) [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (x : BrauerGroup K) :
    baseChange L (w.adicCompletion L) (baseChange K L x) =
      baseChange (v.adicCompletion K) (w.adicCompletion L)
        (baseChange K (v.adicCompletion K) x) := by
  rw [← MonoidHom.comp_apply, baseChange_comp K L (w.adicCompletion L), ← MonoidHom.comp_apply,
    baseChange_comp K (v.adicCompletion K) (w.adicCompletion L)]

/-- **Local--global splitting criterion** (divisibility form): `L/K` splits `x : BrauerGroup K` iff
`index (x_{K_v}) ∣ [L_w : K_v]` at every finite place `w ∣ v` and every infinite place `w ∣ v`. -/
theorem baseChange_eq_one_iff_forall_index_dvd_finrank (L : Type) [Field L] [NumberField L]
    [Algebra K L] (x : BrauerGroup K) :
    baseChange K L x = 1 ↔
      (∀ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
        [w.asIdeal.LiesOver v.asIdeal], index (baseChange K (v.adicCompletion K) x) ∣
          Module.finrank (v.adicCompletion K) (w.adicCompletion L)) ∧
      ∀ (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v],
        index (baseChange K v.Completion x) ∣ Module.finrank v.Completion w.Completion := by
  rw [eq_one_iff_forall_baseChange_eq_one L (baseChange K L x)]
  refine ⟨fun ⟨hfin, hinf⟩ ↦ ⟨fun v w _ ↦ ?_, fun v w _ ↦ ?_⟩,
    fun ⟨hfin, hinf⟩ ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩⟩
  · rw [← baseChange_eq_one_iff_index_dvd_finrank (v.adicCompletion K) (w.adicCompletion L),
      ← baseChange_adicCompletion_tower K L v w x]
    exact hfin w
  · exact index_dvd_finrank_of_baseChange_eq_one
      ((baseChange_infiniteCompletion_tower K L v w x).symm.trans (hinf w))
  · let v := w.under (𝓞 K)
    rw [baseChange_adicCompletion_tower K L v w x,
      baseChange_eq_one_iff_index_dvd_finrank (v.adicCompletion K) (w.adicCompletion L)]
    exact hfin v w
  · let v := w.comap (algebraMap K L)
    rw [baseChange_infiniteCompletion_tower K L v w x, ← ofMul_eq_zero,
      ← archimedeanInv_eq_zero_iff w, archimedeanInv_baseChange v w,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, ← index_eq_addOrderOf_archimedeanInv v]
    exact hinf v w

/-- **Local--global splitting criterion** (real-ramification form): `L/K` splits `x : BrauerGroup K`
iff `index (x_{K_v}) ∣ [L_w : K_v]` at all finite `w ∣ v` and every infinite `w ∣ v` above a real
place `v` with `infiniteInvAt K v x ≠ 0` is complex. -/
theorem baseChange_eq_one_iff_forall_places (L : Type) [Field L] [NumberField L] [Algebra K L]
    (x : BrauerGroup K) :
    baseChange K L x = 1 ↔
      (∀ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
        [w.asIdeal.LiesOver v.asIdeal], index (baseChange K (v.adicCompletion K) x) ∣
          Module.finrank (v.adicCompletion K) (w.adicCompletion L)) ∧
      ∀ (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v],
        v.IsReal → infiniteInvAt K v (Additive.ofMul x) ≠ 0 → w.IsComplex := by
  rw [baseChange_eq_one_iff_forall_index_dvd_finrank K L x]
  refine and_congr_right' ⟨fun h v w _ hv hram ↦ ?_, fun h v w _ ↦ ?_⟩
  · rcases w.isReal_or_isComplex with hw | hw
    · exfalso
      have hfin1 : Module.finrank v.Completion w.Completion = 1 := by
        have hm := InfinitePlace.mult_mul_finrank v w
        rwa [hv.mult_eq_one, hw.mult_eq_one, one_mul] at hm
      have hdvd1 := h v w
      rw [hfin1, Nat.dvd_one, index_eq_one_iff, ← infiniteInvAt_ofMul_eq_zero_iff] at hdvd1
      exact hram hdvd1
    · exact hw
  · rcases v.isReal_or_isComplex with hv | hv
    · by_cases hram : infiniteInvAt K v (Additive.ofMul x) = 0
      · rw [(infiniteInvAt_ofMul_eq_zero_iff K v x).mp hram, index_one]; exact one_dvd _
      · have hw : w.IsComplex := h v w hv hram
        have hfin2 : Module.finrank v.Completion w.Completion = 2 := by
          have hm := InfinitePlace.mult_mul_finrank v w
          rwa [hv.mult_eq_one, hw.mult_eq_two, one_mul] at hm
        rw [hfin2]
        rcases index_eq_one_or_two_of_infinitePlace v (baseChange K v.Completion x) with h1 | h2
        · rw [h1]; exact one_dvd 2
        · rw [h2]
    · have h0 := infiniteInvAt_eq_zero_of_isComplex K v hv (Additive.ofMul x)
      rw [(infiniteInvAt_ofMul_eq_zero_iff K v x).mp h0, index_one]; exact one_dvd _

/-- **Global exponent divisibility**: for every `x : BrauerGroup K` and `m : ℕ` (including `m = 0`),
`x ^ m = 1` iff every finite and infinite local Schur index of `x` divides `m`. -/
theorem pow_eq_one_iff_forall_index_baseChange_dvd (x : BrauerGroup K) (m : ℕ) :
    x ^ m = 1 ↔
      (∀ v : HeightOneSpectrum (𝓞 K), index (baseChange K (v.adicCompletion K) x) ∣ m) ∧
      ∀ w : InfinitePlace K, index (baseChange K w.Completion x) ∣ m := by
  rw [eq_one_iff_forall_baseChange_eq_one K (x ^ m)]
  refine and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun w ↦ ?_)
  · rw [map_pow, index_eq_orderOf_of_isNonarchimedeanLocalField, orderOf_dvd_iff_pow_eq_one]
  · rw [map_pow, index_eq_orderOf_of_infinitePlace, orderOf_dvd_iff_pow_eq_one]

/-- **Global period LCM formula**: for `S` containing the support of `x`, `orderOf x` equals the
LCM of all local Schur indices over `S` and `InfinitePlace K`. -/
theorem orderOf_eq_lcm_local_index (x : BrauerGroup K) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ClassFieldTheory.brauerSupport K
      (ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul x)) ⊆ S) :
    _root_.orderOf x =
      Nat.lcm (S.lcm fun v ↦ index (baseChange K (v.adicCompletion K) x))
        ((Finset.univ : Finset (InfinitePlace K)).lcm fun w ↦
          index (baseChange K w.Completion x)) := by
  set L := Nat.lcm (S.lcm fun v ↦ index (baseChange K (v.adicCompletion K) x))
    ((Finset.univ : Finset (InfinitePlace K)).lcm fun w ↦ index (baseChange K w.Completion x))
  have h_iff (m : ℕ) : _root_.orderOf x ∣ m ↔ L ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_eq_one_iff_forall_index_baseChange_dvd, Nat.lcm_dvd_iff,
      Finset.lcm_dvd_iff, Finset.lcm_dvd_iff]
    refine and_congr ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩ ⟨fun h w _ ↦ h w, fun h w ↦ h w (by simp)⟩
    by_cases hv : v ∈ S
    · exact h v hv
    · have hv0 : finiteInvAt K v (Additive.ofMul x) = 0 :=
        ClassFieldTheory.finiteInvAt_eq_zero_of_notMem_brauerSupport K fun hm ↦ hv (hS hm)
      rw [(finiteInvAt_ofMul_eq_zero_iff K v x).mp hv0, index_one]; exact one_dvd m
  exact Nat.dvd_antisymm ((h_iff L).mpr dvd_rfl) ((h_iff (_root_.orderOf x)).mp dvd_rfl)

private theorem irreducible_X_pow_add_C_adicCompletion (v : HeightOneSpectrum (𝓞 K))
    {a : K} (ha : v.valuation K a = WithZero.exp (-1)) {m : ℕ} (hm : 0 < m) :
    Irreducible (X ^ m + C (algebraMap K (v.adicCompletion K) a)) := by
  let F := v.adicCompletion K
  have hval : Valued.v (algebraMap K F a) = WithZero.exp (-1) := by
    change Valued.v ((a : K) : v.adicCompletion K) = WithZero.exp (-1)
    rwa [v.valuedAdicCompletion_eq_valuation']
  have hint : algebraMap K F a ∈ 𝒪[F] := by
    rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
      HeightOneSpectrum.mem_adicCompletionIntegers, hval, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by norm_num)
  let a₀ : 𝒪[F] := ⟨algebraMap K F a, hint⟩
  have ha1 : -a₀ ∈ 𝓂[F] := by
    rw [neg_mem_iff, ← pow_one 𝓂[F], v.mem_maximalIdeal_integer_pow_iff]
    change Valued.v (algebraMap K F a) ≤ WithZero.exp (-(1 : ℤ)); rw [hval]
  have ha2 : -a₀ ∉ 𝓂[F] ^ 2 := by
    rw [Ideal.neg_mem_iff, v.mem_maximalIdeal_integer_pow_iff]
    change ¬ Valued.v (algebraMap K F a) ≤ WithZero.exp (-(2 : ℤ))
    rw [hval, WithZero.exp_le_exp]; norm_num
  have hmo : (X ^ m - C (-a₀)).Monic := monic_X_pow_sub_C (-a₀) hm.ne'
  have hirr_F : Irreducible ((X ^ m - C (-a₀)).map (algebraMap 𝒪[F] F)) :=
    (hmo.irreducible_iff_irreducible_map_fraction_map (K := F)).mp <|
      (isEisensteinAt_X_pow_sub_C ha1 ha2 hm).irreducible inferInstance hmo.isPrimitive
        (by rw [natDegree_X_pow_sub_C]; exact hm)
  have ha₀ : algebraMap 𝒪[F] F a₀ = algebraMap K F a := rfl
  have hmap : (X ^ m - C (-a₀)).map (algebraMap 𝒪[F] F) = X ^ m + C (algebraMap K F a) := by
    simp [sub_neg_eq_add, ha₀]
  rwa [hmap] at hirr_F

/-- **Artin--Whaples radical splitting field**: for `x : BrauerGroup K` with `m = orderOf x`, there
exists `a : Kˣ` with `X ^ m + C (a : K)` irreducible over `K` such that `AdjoinRoot (X ^ m + C a)`
has degree `m` over `K` and splits `x` (bypassing Grunwald--Wang). -/
theorem exists_radical_splittingField_finrank_eq_orderOf (x : BrauerGroup K) :
    ∃ (a : Kˣ) (hf : Irreducible (X ^ _root_.orderOf x + C (a : K) : K[X])),
      let _ : Fact (Irreducible (X ^ _root_.orderOf x + C (a : K) : K[X])) := ⟨hf⟩
      Module.finrank K (AdjoinRoot (X ^ _root_.orderOf x + C (a : K) : K[X])) = _root_.orderOf x ∧
        baseChange K (AdjoinRoot (X ^ _root_.orderOf x + C (a : K) : K[X])) x = 1 := by
  classical
  set m := _root_.orderOf x; have hm_pos : 0 < m := orderOf_pos x
  let S_fin := ClassFieldTheory.brauerSupport K
    (ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul x))
  let v₀ : HeightOneSpectrum (𝓞 K) := Classical.arbitrary _
  let T_fin : Finset (HeightOneSpectrum (𝓞 K)) := insert v₀ S_fin
  obtain ⟨a, ha_val, ha_sign⟩ := GlobalNumberFields.exists_fieldUnit_valuation_eq_and_signHom_eq
    T_fin (fun _ ↦ -1) (fun _ ↦ 1)
  let f : K[X] := X ^ m + C (a : K)
  have hf_monic : f.Monic := monic_X_pow_add_C (a : K) hm_pos.ne'
  have hf_irr_local (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ T_fin) :
      Irreducible (f.map (algebraMap K (v.adicCompletion K))) := by
    have hmap : f.map (algebraMap K (v.adicCompletion K)) =
        X ^ m + C (algebraMap K (v.adicCompletion K) (a : K)) := by simp [f]
    exact hmap ▸ irreducible_X_pow_add_C_adicCompletion K v (ha_val v hv) hm_pos
  have hf_irr : Irreducible f :=
    Polynomial.Monic.irreducible_of_irreducible_map
      (algebraMap K (v₀.adicCompletion K)) f hf_monic
      (hf_irr_local v₀ (Finset.mem_insert_self v₀ S_fin))
  refine ⟨a, hf_irr, ?_⟩
  let _ : Fact (Irreducible f) := ⟨hf_irr⟩; let L := AdjoinRoot f
  have hfinL : Module.finrank K L = m := by
    rw [(AdjoinRoot.powerBasis hf_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_X_pow_add_C]
  have _ : FiniteDimensional K L := (AdjoinRoot.powerBasis hf_irr.ne_zero).finite
  have _ : NumberField L := NumberField.of_module_finite K L
  refine ⟨hfinL, (baseChange_eq_one_iff_forall_places K L x).mpr ?_⟩
  have hrootL : (AdjoinRoot.root f) ^ m + algebraMap K L (a : K) = 0 := by
    simpa [L, f, ← AdjoinRoot.algebraMap_eq] using AdjoinRoot.eval₂_root f
  obtain ⟨hlocal_fin, hlocal_inf⟩ :=
    (pow_eq_one_iff_forall_index_baseChange_dvd K x m).mp (pow_orderOf_eq_one x)
  refine ⟨fun v u _ ↦ ?_, fun w u _ hw hram ↦ ?_⟩
  · by_cases hv : v ∈ S_fin
    · let F := v.adicCompletion K; let E := u.adicCompletion L
      let β : E := algebraMap L E (AdjoinRoot.root f)
      have haeval : aeval β (f.map (algebraMap K F)) = 0 := by
        have hcomm : algebraMap F E (algebraMap K F (a : K)) =
            algebraMap L E (algebraMap K L (a : K)) := by
          rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom]
          exact (v.completionAlgHom u).commutes (a : K)
        have hmapF : f.map (algebraMap K F) = X ^ m + C (algebraMap K F (a : K)) := by simp [f]
        rw [hmapF, map_add, map_pow, aeval_X, aeval_C, hcomm, ← map_pow, ← map_add, hrootL,
          map_zero]
      have hmin : minpoly F β = f.map (algebraMap K F) :=
        (minpoly.eq_of_irreducible_of_monic
          (hf_irr_local v (Finset.mem_insert_of_mem hv)) haeval (hf_monic.map _)).symm
      have hdegβ : Module.finrank F F⟮β⟯ = m := by
        rw [_root_.IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hmin,
          hf_monic.natDegree_map, natDegree_X_pow_add_C]
      exact (hlocal_fin v).trans
        ⟨Module.finrank F⟮β⟯ E, by rw [← hdegβ, Module.finrank_mul_finrank F F⟮β⟯ E]⟩
    · have hv0 : finiteInvAt K v (Additive.ofMul x) = 0 :=
        ClassFieldTheory.finiteInvAt_eq_zero_of_notMem_brauerSupport K hv
      rw [(finiteInvAt_ofMul_eq_zero_iff K v x).mp hv0, index_one]; exact one_dvd _
  · rcases u.isReal_or_isComplex with hu | hu
    · exfalso
      have hidx2 : index (baseChange K w.Completion x) = 2 := by
        rcases index_eq_one_or_two_of_infinitePlace w (baseChange K w.Completion x) with h1 | h2
        · exact absurd ((infiniteInvAt_ofMul_eq_zero_iff K w x).mpr (index_eq_one_iff.mp h1)) hram
        · exact h2
      have heven : Even m := even_iff_two_dvd.mpr (hidx2 ▸ hlocal_inf w)
      have ha_pos : 0 < embedding_of_isReal hw (a : K) :=
        (GlobalNumberFields.signHom_apply_eq_one_iff a ⟨w, hw⟩).mp (by rw [ha_sign])
      have hcomap : u.comap (algebraMap K L) = w := InfinitePlace.LiesOver.comap_eq u w
      have hemb_eq : embedding_of_isReal hu (algebraMap K L (a : K)) =
          embedding_of_isReal hw (a : K) := by
        subst hcomap; rw [InfinitePlace.embedding_of_isReal_comap, RingHom.comp_apply]
      have hreal_eq : (embedding_of_isReal hu (AdjoinRoot.root f)) ^ m +
          embedding_of_isReal hw (a : K) = 0 := by
        rw [← hemb_eq, ← map_pow, ← map_add, hrootL, map_zero]
      have hnonneg : 0 ≤ (embedding_of_isReal hu (AdjoinRoot.root f)) ^ m := heven.pow_nonneg _
      linarith
    · exact hu

/-- **Global splitting field of degree `orderOf x`**: every `x : BrauerGroup K` is split by a
number-field extension `L/K` of degree `orderOf x`. -/
theorem exists_finiteExtension_finrank_eq_orderOf_and_baseChange_eq_one (x : BrauerGroup K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      Module.finrank K L = _root_.orderOf x ∧ baseChange K L x = 1 := by
  obtain ⟨a, hf, hdeg, hsplit⟩ := exists_radical_splittingField_finrank_eq_orderOf K x
  let _ : Fact (Irreducible (X ^ _root_.orderOf x + C (a : K) : K[X])) := ⟨hf⟩
  let L := AdjoinRoot (X ^ _root_.orderOf x + C (a : K) : K[X])
  have _ : FiniteDimensional K L := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have _ : NumberField L := NumberField.of_module_finite K L
  exact ⟨L, inferInstance, inferInstance, inferInstance, hdeg, hsplit⟩

end GlobalTheory

/-- **Global period--index equality**: over every number field `K`, `index x = orderOf x`. -/
theorem index_eq_orderOf_of_numberField (K : Type) [Field K] [NumberField K] (x : BrauerGroup K) :
    PaperLib.BrauerGroup.index x = _root_.orderOf x := by
  obtain ⟨L, hLf, hLnf, hLa, hdeg, hsplit⟩ :=
    exists_finiteExtension_finrank_eq_orderOf_and_baseChange_eq_one K x
  let _ := hLf; let _ := hLnf; let _ := hLa
  have _ : FiniteDimensional K L := Module.finite_of_finrank_pos (hdeg ▸ orderOf_pos x)
  exact Nat.dvd_antisymm
    (hdeg ▸ PaperLib.BrauerGroup.index_dvd_finrank_of_baseChange_eq_one hsplit)
    (orderOf_dvd_index x)

section GlobalTheory
open IsDedekindDomain _root_.NumberField _root_.NumberField.InfinitePlace
open PaperLib.BrauerGroup (index index_one)
variable (K : Type) [Field K] [NumberField K]

/-- **Global Schur index LCM formula**: `index x` equals the LCM of all local Schur indices. -/
theorem index_eq_lcm_local_index (x : BrauerGroup K) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ClassFieldTheory.brauerSupport K
      (ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul x)) ⊆ S) :
    index x =
      Nat.lcm (S.lcm fun v ↦ index (baseChange K (v.adicCompletion K) x))
        ((Finset.univ : Finset (InfinitePlace K)).lcm fun w ↦
          index (baseChange K w.Completion x)) :=
  (index_eq_orderOf_of_numberField K x).trans (orderOf_eq_lcm_local_index K x hS)

/-- **Two-place global Brauer class**: for any two distinct finite places `v₁ ≠ v₂` of a
number field `K` and any `r : AddCircle (1 : ℚ)`, there exists `x : BrauerGroup K` with
`index x = addOrderOf r`, `orderOf x = addOrderOf r`, local Hasse invariants `r` at `v₁` and
`-r` at `v₂`, and `0` at all other finite and archimedean places. -/
theorem exists_brauerGroup_two_places (v₁ v₂ : HeightOneSpectrum (𝓞 K)) (hne : v₁ ≠ v₂)
    (r : AddCircle (1 : ℚ)) :
    ∃ x : BrauerGroup K,
      index x = addOrderOf r ∧ _root_.orderOf x = addOrderOf r ∧
      finiteInvAt K v₁ (Additive.ofMul x) = r ∧
      finiteInvAt K v₂ (Additive.ofMul x) = -r ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ≠ v₁ → v ≠ v₂ →
        finiteInvAt K v (Additive.ofMul x) = 0) ∧
      ∀ w : InfinitePlace K, infiniteInvAt K w (Additive.ofMul x) = 0 := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → AddCircle (1 : ℚ) :=
    fun v ↦ if v = v₁ then r else if v = v₂ then -r else 0
  have hS : ∀ v ∉ ({v₁, v₂} : Finset (HeightOneSpectrum (𝓞 K))), f v = 0 := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv; simp [f, hv.1, hv.2]
  have hsum : ∑ v ∈ ({v₁, v₂} : Finset (HeightOneSpectrum (𝓞 K))), f v +
      ∑ _ : InfinitePlace K, (0 : AddCircle (1 : ℚ)) = 0 := by
    rw [Finset.sum_pair hne, Finset.sum_const_zero, add_zero]; simp [f, Ne.symm hne]
  obtain ⟨x, hxf, hxg⟩ := exists_brauerGroup_of_sum_eq_zero K {v₁, v₂} f hS (fun _ ↦ 0)
    (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) hsum
  have hord : _root_.orderOf x = addOrderOf r := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [orderOf_dvd_iff_pow_eq_one, pow_eq_one_iff_forall_index_baseChange_dvd]
      refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
      · rw [index_eq_addOrderOf_localInv, ← finiteInvAt_ofMul_eq_localInv_baseChange, hxf v,
          addOrderOf_dvd_iff_nsmul_eq_zero]
        dsimp only [f]; split_ifs
        · exact addOrderOf_nsmul_eq_zero r
        · rw [smul_neg, addOrderOf_nsmul_eq_zero r, neg_zero]
        · exact smul_zero (addOrderOf r)
      · rw [(infiniteInvAt_ofMul_eq_zero_iff K w x).mp (hxg w), index_one]; exact one_dvd _
    · have hv1 : index (baseChange K (v₁.adicCompletion K) x) = addOrderOf r := by
        rw [index_eq_addOrderOf_localInv, ← finiteInvAt_ofMul_eq_localInv_baseChange, hxf v₁]
        simp [f]
      exact hv1 ▸ ((pow_eq_one_iff_forall_index_baseChange_dvd K x (_root_.orderOf x)).mp
        (pow_orderOf_eq_one x)).1 v₁
  refine ⟨x, (index_eq_orderOf_of_numberField K x).trans hord, hord, ?_, ?_, ?_, hxg⟩
  · rw [hxf v₁]; simp [f]
  · rw [hxf v₂]; simp [f, Ne.symm hne]
  · intro v hv1 hv2; rw [hxf v]; simp [f, hv1, hv2]

/-- **Global realization of every positive Schur index and period** over a number field `K`. -/
theorem exists_index_eq_of_numberField {n : ℕ} (hn : 0 < n) :
    ∃ x : BrauerGroup K, index x = n ∧ _root_.orderOf x = n := by
  let _ : Infinite (HeightOneSpectrum ℤ) :=
    Infinite.of_surjective Rat.HeightOneSpectrum.primesEquiv
      Rat.HeightOneSpectrum.primesEquiv.surjective
  let _ : Infinite (HeightOneSpectrum (𝓞 K)) :=
    Infinite.of_surjective (HeightOneSpectrum.under ℤ)
      (HeightOneSpectrum.under_surjective ℤ (𝓞 K))
  obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne (HeightOneSpectrum (𝓞 K))
  have hr_ord : addOrderOf ((1 / n : ℚ) : AddCircle (1 : ℚ)) = n :=
    AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) hn
  obtain ⟨x, hx_idx, hx_ord, -⟩ :=
    exists_brauerGroup_two_places K v₁ v₂ hne ((1 / n : ℚ) : AddCircle (1 : ℚ))
  exact ⟨x, hx_idx.trans hr_ord, hx_ord.trans hr_ord⟩
end GlobalTheory

/-- Active nontrivial witness: a Brauer class over `ℚ` with Schur index `2` and period `2`. -/
theorem exists_index_eq_two_rat :
    ∃ x : BrauerGroup ℚ, PaperLib.BrauerGroup.index x = 2 ∧ _root_.orderOf x = 2 :=
  exists_index_eq_of_numberField ℚ two_pos

/-- Active baseline witness: the identity Brauer class over `ℚ` has Schur index `1`. -/
theorem index_one_rat : PaperLib.BrauerGroup.index (1 : BrauerGroup ℚ) = 1 :=
  PaperLib.BrauerGroup.index_one
end BrauerGroup

/-! ### Local and global central division algebra embedding and realization -/

namespace Algebra
section LocalDivisionAlgebras
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Local CSA splitting criterion**: `L/K` splits `A` iff `index K A ∣ [L : K]`. -/
theorem isSplittingField_iff_index_dvd_finrank_of_isNonarchimedeanLocalField
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [_root_.Algebra K L] [ValuativeExtension K L] (A : Type) [Ring A] [_root_.Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    IsSplittingField K A L ↔ index K A ∣ Module.finrank K L := by
  rw [← BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField, MonoidHom.mem_ker,
    BrauerGroup.baseChange_eq_one_iff_index_dvd_finrank, PaperLib.BrauerGroup.index_mk]

/-- Over a local field `K`, any `L/K` with `[L : K] = deg K D` splits a central division `D`. -/
theorem isSplittingField_of_finrank_eq_deg_of_isNonarchimedeanLocalField
    {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [_root_.Algebra K L] [ValuativeExtension K L] {D : Type} [DivisionRing D] [_root_.Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (hdeg : Module.finrank K L = deg K D) :
    IsSplittingField K D L := by
  rw [isSplittingField_iff_index_dvd_finrank_of_isNonarchimedeanLocalField K L D,
    index_eq_deg_of_divisionRing, hdeg]

/-- **Local maximal-subfield embedding**: every `L/K` of degree `deg K D` embeds into `D`. -/
theorem nonempty_algHom_of_finrank_eq_deg_of_isNonarchimedeanLocalField
    {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [_root_.Algebra K L] [ValuativeExtension K L] {D : Type} [DivisionRing D] [_root_.Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (hdeg : Module.finrank K L = deg K D) :
    Nonempty (L →ₐ[K] D) :=
  ⟨((PaperLib.Algebra.exists_algHom_and_finrank_eq_deg_iff K L D).mpr
    ⟨hdeg, isSplittingField_of_finrank_eq_deg_of_isNonarchimedeanLocalField K hdeg⟩).choose⟩

/-- Over a local field `K`, every `n > 0` occurs as `deg K D` for a central division `K`-algebra. -/
theorem exists_centralDivisionRing_deg_eq_of_isNonarchimedeanLocalField {n : ℕ} (hn : 0 < n) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : _root_.Algebra K D) (_ : Algebra.IsCentral K D)
      (_ : FiniteDimensional K D), deg K D = n := by
  obtain ⟨x, hx⟩ := BrauerGroup.exists_index_eq_of_isNonarchimedeanLocalField K hn
  obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, hDx⟩ :=
    BrauerGroup.exists_eq_mk_centralDivisionRing K x
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance,
    (PaperLib.BrauerGroup.index_eq_deg_of_mk_eq_mk_divisionRing hDx).symm.trans hx⟩
end LocalDivisionAlgebras

section RadicalMaximalSubfield
open Polynomial

/-- **Radical maximal subfield over a number field**: every central division `K`-algebra `D` of
degree `m = deg K D` over `K` admits an irreducible `X ^ m + C (a : K)` whose root field embeds
over `K` into `D` as a maximal subfield. -/
theorem exists_radical_maximalSubfield_of_numberField (K : Type) [Field K] [NumberField K]
    (D : Type) [DivisionRing D] [_root_.Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] :
    ∃ (a : Kˣ) (hf : Irreducible (X ^ deg K D + C (a : K) : K[X])),
      let _ : Fact (Irreducible (X ^ deg K D + C (a : K) : K[X])) := ⟨hf⟩
      Nonempty (AdjoinRoot (X ^ deg K D + C (a : K) : K[X]) →ₐ[K] D) := by
  have hm : deg K D = _root_.orderOf (BrauerGroup.mk (CSA.of K D)) := by
    rw [← BrauerGroup.index_eq_orderOf_of_numberField K, PaperLib.BrauerGroup.index_mk,
      index_eq_deg_of_divisionRing]
  rw [hm]
  obtain ⟨a, hf, hdeg, hsplit⟩ :=
    BrauerGroup.exists_radical_splittingField_finrank_eq_orderOf K (BrauerGroup.mk (CSA.of K D))
  refine ⟨a, hf, ?_⟩
  let _ : Fact
      (Irreducible (X ^ _root_.orderOf (BrauerGroup.mk (CSA.of K D)) + C (a : K) : K[X])) := ⟨hf⟩
  let L := AdjoinRoot (X ^ _root_.orderOf (BrauerGroup.mk (CSA.of K D)) + C (a : K) : K[X])
  have hsplitD : IsSplittingField K D L :=
    (BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField K L).mp (MonoidHom.mem_ker.mpr hsplit)
  exact ⟨((PaperLib.Algebra.exists_algHom_and_finrank_eq_deg_iff K L D).mpr
    ⟨hdeg.trans hm.symm, hsplitD⟩).choose⟩
end RadicalMaximalSubfield
end Algebra

end TauCeti
