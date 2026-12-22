/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.GarciaStichtenothTower
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.PowerBasis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm

/-!
# Descent of the Second Garcia–Stichtenoth Tower

For a field extension `K / k`, we construct the descended tower `D_n = k(x_0, ..., x_n)` as a
diamond-free `structure` subtype of `fullField K r n`, prove `fullField K r n = D_n · K`,
establish step degrees `[D_{n+1} : D_n] = r`, minimal polynomials, the function-field structure
of `D_n / k`, the descended infinite place `P_∞`, and trace descent on Riemann–Roch spaces
`L(μ P_∞)`.

All results are proved under standard Lean axioms.

## Main declarations

* `descendedSubfield`, `DescendedField`, `dgen`, `descendedFieldAlgebra`: diamond-free descended
  tower fields `D_n = k(x_0, ..., x_n)`, generators, and tower inclusions.
* `constantCompositum_descendedField_eq_top`, `descendedFieldSelfEquivFullField`,
  `descendedFieldZeroEquivRatFunc`, `minpoly_dgen_succ`, `descendedField_succ_finrank`,
  `descendedField_finrank_over_base`, `descendedField_isFunctionField`: compositum, step degrees,
  minimal polynomials, and function-field structure.
* `descendedInftyPlace`, `degree_descendedInftyPlace`, `conorm_ofPoint_descendedInftyPlace`,
  `trace_mem_riemannRochSpace_descended`, `exists_trace_eq_of_mem_riemannRochSpace_descended`:
  descended infinite place `P_∞` and trace descent on Riemann–Roch spaces.
-/

public section

open Polynomial
open scoped IntermediateField

namespace FunctionField.GarciaStichtenoth

universe u v w

section DescendedTower

/-- The subfield `k(x_0, ..., x_n)` of `fullField K r n`. -/
noncomputable def descendedSubfield (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) : Subfield (fullField K r n) :=
  Subfield.closure
    (Set.range (fun c : k ↦ algebraMap K (fullField K r n) (algebraMap k K c)) ∪
      Set.range (gen K r n))

/-- Definitional formula for `descendedSubfield`. -/
theorem descendedSubfield_def (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) :
    descendedSubfield k K r n = Subfield.closure
      (Set.range (fun c : k ↦ algebraMap K (fullField K r n) (algebraMap k K c)) ∪
        Set.range (gen K r n)) := by rw [descendedSubfield]

/-- Base constants from `k` lie in `descendedSubfield k K r n`. -/
theorem algebraMap_base_mem_descendedSubfield (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] (r n : ℕ) (c : k) :
    algebraMap K (fullField K r n) (algebraMap k K c) ∈ descendedSubfield k K r n :=
  descendedSubfield_def k K r n ▸ Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

/-- Each canonical generator `gen K r n j` lies in `descendedSubfield k K r n`. -/
theorem gen_mem_descendedSubfield (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) (j : Fin (n + 1)) : gen K r n j ∈ descendedSubfield k K r n :=
  descendedSubfield_def k K r n ▸ Subfield.subset_closure (Or.inr ⟨j, rfl⟩)

/-- The `n`-th level `D_n = k(x_0, ..., x_n)` of the descended Garcia–Stichtenoth tower,
packaged as a structure to prevent subtype/subfield typeclass diamonds. -/
@[ext]
structure DescendedField (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) : Type v where
  /-- Underlying element in `fullField K r n`. -/
  val : fullField K r n
  /-- Proof of membership in `descendedSubfield k K r n`. -/
  mem : val ∈ descendedSubfield k K r n

/-- Injectivity of `DescendedField.val`. -/
theorem val_injective {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K] {r n : ℕ} :
    Function.Injective (DescendedField.val : DescendedField k K r n → fullField K r n) :=
  fun _ _ h ↦ DescendedField.ext h

/-- Field instance on `DescendedField k K r n` inherited via `DescendedField.val`. -/
noncomputable instance instFieldDescendedField (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] (r n : ℕ) : Field (DescendedField k K r n) :=
  let S := descendedSubfield k K r n; let D := DescendedField k K r n
  let _ : Zero D := ⟨⟨0, S.zero_mem⟩⟩; let _ : One D := ⟨⟨1, S.one_mem⟩⟩
  let _ : Add D := ⟨fun x y ↦ ⟨_, S.add_mem x.mem y.mem⟩⟩
  let _ : Mul D := ⟨fun x y ↦ ⟨_, S.mul_mem x.mem y.mem⟩⟩
  let _ : Neg D := ⟨fun x ↦ ⟨_, S.neg_mem x.mem⟩⟩; let _ : Inv D := ⟨fun x ↦ ⟨_, S.inv_mem x.mem⟩⟩
  let _ : Sub D := ⟨fun x y ↦ ⟨_, S.sub_mem x.mem y.mem⟩⟩
  let _ : Div D := ⟨fun x y ↦ ⟨_, S.div_mem x.mem y.mem⟩⟩
  let _ : Pow D ℕ := ⟨fun x m ↦ ⟨_, S.pow_mem x.mem m⟩⟩
  let _ : Pow D ℤ := ⟨fun x m ↦ ⟨_, S.zpow_mem x.mem m⟩⟩
  let _ : NatCast D := ⟨fun m ↦ ⟨_, natCast_mem S m⟩⟩
  let _ : IntCast D := ⟨fun m ↦ ⟨_, intCast_mem S m⟩⟩
  let _ : NNRatCast D := ⟨fun q ↦ ⟨_, SubfieldClass.nnratCast_mem S q⟩⟩
  let _ : RatCast D := ⟨fun q ↦ ⟨_, SubfieldClass.ratCast_mem S q⟩⟩
  let _ : SMul ℕ D := ⟨fun m x ↦ ⟨_, nsmul_mem x.mem m⟩⟩
  let _ : SMul ℤ D := ⟨fun m x ↦ ⟨_, zsmul_mem x.mem m⟩⟩
  let _ : SMul ℚ≥0 D := ⟨fun q x ↦ ⟨_, SubfieldClass.nnqsmul_mem S q x.mem⟩⟩
  let _ : SMul ℚ D := ⟨fun q x ↦ ⟨_, SubfieldClass.qsmul_mem S q x.mem⟩⟩
  val_injective.field DescendedField.val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

section ValSimp
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K] {r n : ℕ}
@[simp] theorem val_zero : (0 : DescendedField k K r n).val = 0 := rfl

@[simp] theorem val_one : (1 : DescendedField k K r n).val = 1 := rfl

@[simp] theorem val_add (x y : DescendedField k K r n) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_mul (x y : DescendedField k K r n) : (x * y).val = x.val * y.val := rfl

@[simp] theorem val_neg (x : DescendedField k K r n) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : DescendedField k K r n) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_inv (x : DescendedField k K r n) : x⁻¹.val = x.val⁻¹ := rfl

@[simp] theorem val_div (x y : DescendedField k K r n) : (x / y).val = x.val / y.val := rfl

@[simp] theorem val_pow (x : DescendedField k K r n) (m : ℕ) : (x ^ m).val = x.val ^ m := rfl

@[simp] theorem val_natCast (m : ℕ) : ((m : DescendedField k K r n)).val = m := rfl

@[simp] theorem val_intCast (m : ℤ) : ((m : DescendedField k K r n)).val = m := rfl
end ValSimp

/-- Canonical `k`-algebra structure on `DescendedField k K r n`. -/
noncomputable instance instAlgebraBaseDescendedField (k : Type u) (K : Type v) [Field k]
    [Field K] [Algebra k K] (r n : ℕ) : Algebra k (DescendedField k K r n) :=
  RingHom.toAlgebra
    { toFun := fun c ↦ ⟨algebraMap K (fullField K r n) (algebraMap k K c),
        algebraMap_base_mem_descendedSubfield k K r n c⟩
      map_one' := DescendedField.ext (by simp), map_zero' := DescendedField.ext (by simp)
      map_mul' := fun _ _ ↦ DescendedField.ext (by simp)
      map_add' := fun _ _ ↦ DescendedField.ext (by simp) }

@[simp] theorem val_algebraMap_base (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) (c : k) :
    (algebraMap k (DescendedField k K r n) c).val =
      algebraMap K (fullField K r n) (algebraMap k K c) := rfl

/-- Canonical `DescendedField k K r n`-algebra structure on `fullField K r n`. -/
noncomputable instance instAlgebraDescendedFieldFull (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] (r n : ℕ) : Algebra (DescendedField k K r n) (fullField K r n) :=
  RingHom.toAlgebra
    { toFun := DescendedField.val, map_one' := val_one, map_mul' := val_mul,
      map_zero' := val_zero, map_add' := val_add }

@[simp] theorem algebraMap_descendedField_fullField (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] (r n : ℕ) (x : DescendedField k K r n) :
    algebraMap (DescendedField k K r n) (fullField K r n) x = x.val := rfl

/-- Non-global `k`-algebra structure on `fullField K r n`, avoiding diamonds when `k = K`. -/
@[instance_reducible]
noncomputable def fullFieldBaseAlgebra (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) : Algebra k (fullField K r n) :=
  ((algebraMap K (fullField K r n)).comp (algebraMap k K)).toAlgebra

/-- Definitional formula for `fullFieldBaseAlgebra`. -/
theorem fullFieldBaseAlgebra_def (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) : fullFieldBaseAlgebra k K r n =
      ((algebraMap K (fullField K r n)).comp (algebraMap k K)).toAlgebra := by
  rw [fullFieldBaseAlgebra]

/-- Scalar tower `k → K → fullField K r n` under `fullFieldBaseAlgebra`. -/
theorem fullFieldBase_isScalarTower (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) :
    let _ := fullFieldBaseAlgebra k K r n; IsScalarTower k K (fullField K r n) :=
  let _ := fullFieldBaseAlgebra k K r n; .of_algebraMap_eq fun _ ↦ rfl

/-- Scalar tower `k → DescendedField k K r n → fullField K r n` under
`fullFieldBaseAlgebra`. -/
theorem descendedField_isScalarTower_fullField (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] (r n : ℕ) :
    let _ := fullFieldBaseAlgebra k K r n
    IsScalarTower k (DescendedField k K r n) (fullField K r n) :=
  let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  .of_algebraMap_eq fun c ↦ (IsScalarTower.algebraMap_apply k K (fullField K r n) c).symm

/-- Monotonicity of `descendedSubfield` along `fullFieldAlgebra` for `m ≤ n`. -/
theorem descendedSubfield_mono (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    let _ := fullFieldAlgebra (K := K) (r := r) hmn
    (descendedSubfield k K r m).map (algebraMap (fullField K r m) (fullField K r n)) ≤
      descendedSubfield k K r n := by
  dsimp only; let _ := fullFieldAlgebra (K := K) (r := r) hmn
  have _ := fullField_isScalarTower (K := K) (r := r) hmn
  rw [Subfield.map_le_iff_le_comap, descendedSubfield_def, Subfield.closure_le]
  rintro x (⟨c, rfl⟩ | ⟨j, rfl⟩) <;> simp only [SetLike.mem_coe, Subfield.mem_comap]
  · rw [← IsScalarTower.algebraMap_apply K (fullField K r m) (fullField K r n)]
    exact algebraMap_base_mem_descendedSubfield k K r n c
  · rw [gen_castSucc K hmn j]; exact gen_mem_descendedSubfield k K r n _

/-- Canonical `k`-algebra structure between levels `m ≤ n` of the descended tower. -/
@[instance_reducible]
noncomputable def descendedFieldAlgebra {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] {r m n : ℕ} (hmn : m ≤ n) :
    Algebra (DescendedField k K r m) (DescendedField k K r n) :=
  let _ := fullFieldAlgebra (K := K) (r := r) hmn
  RingHom.toAlgebra
    { toFun := fun x ↦ ⟨_, descendedSubfield_mono k K r hmn ⟨x.val, x.mem, rfl⟩⟩
      map_one' := DescendedField.ext (by simp), map_zero' := DescendedField.ext (by simp)
      map_mul' := fun _ _ ↦ DescendedField.ext (by simp)
      map_add' := fun _ _ ↦ DescendedField.ext (by simp) }

@[simp] theorem val_algebraMap_descendedField {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] {r m n : ℕ} (hmn : m ≤ n) (x : DescendedField k K r m) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
    let _ := fullFieldAlgebra (K := K) (r := r) hmn
    (algebraMap (DescendedField k K r m) (DescendedField k K r n) x).val =
      algebraMap (fullField K r m) (fullField K r n) x.val := by dsimp only; rfl

/-- Scalar tower `k → DescendedField k K r m → DescendedField k K r n` for `m ≤ n`. -/
theorem descendedField_isScalarTower_base {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] {r m n : ℕ} (hmn : m ≤ n) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
    IsScalarTower k (DescendedField k K r m) (DescendedField k K r n) := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
  let _ := fullFieldAlgebra (K := K) (r := r) hmn
  have _ := fullField_isScalarTower (K := K) (r := r) hmn
  refine .of_algebraMap_eq fun c ↦ DescendedField.ext ?_
  rw [val_algebraMap_descendedField hmn, val_algebraMap_base, val_algebraMap_base,
    IsScalarTower.algebraMap_apply K (fullField K r m) (fullField K r n)]

/-- Scalar tower `D_l → D_m → D_n` for `l ≤ m ≤ n`. -/
theorem descendedField_isScalarTower {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] {r l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hlm
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (le_trans hlm hmn)
    IsScalarTower (DescendedField k K r l) (DescendedField k K r m)
      (DescendedField k K r n) := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hlm
  let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
  let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (le_trans hlm hmn)
  let _ := fullFieldAlgebra (K := K) (r := r) hlm; let _ := fullFieldAlgebra (K := K) (r := r) hmn
  let _ := fullFieldAlgebra (K := K) (r := r) (le_trans hlm hmn)
  have _ := fullField_isScalarTower_ambient (K := K) (r := r) hlm
  have _ := fullField_isScalarTower_ambient (K := K) (r := r) hmn
  have _ := fullField_isScalarTower_ambient (K := K) (r := r) (le_trans hlm hmn)
  refine .of_algebraMap_eq fun x ↦ DescendedField.ext (Subtype.ext ?_)
  simp only [val_algebraMap_descendedField]
  change algebraMap (fullField K r n) (Ambient K) _ = algebraMap (fullField K r n) (Ambient K) _
  rw [← IsScalarTower.algebraMap_apply (fullField K r l) (fullField K r n) (Ambient K),
    ← IsScalarTower.algebraMap_apply (fullField K r m) (fullField K r n) (Ambient K),
    ← IsScalarTower.algebraMap_apply (fullField K r l) (fullField K r m) (Ambient K)]

/-- Scalar tower `D_m → D_n → fullField K r n` for `m ≤ n` when `D_m` acts on `fullField K r n`
through `D_n`. -/
theorem descendedField_isScalarTower_full {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] {r m n : ℕ} (hmn : m ≤ n) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
    let _ : Algebra (DescendedField k K r m) (fullField K r n) :=
      ((algebraMap (DescendedField k K r n) (fullField K r n)).comp
        (algebraMap (DescendedField k K r m) (DescendedField k K r n))).toAlgebra
    IsScalarTower (DescendedField k K r m) (DescendedField k K r n) (fullField K r n) :=
  let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
  let _ : Algebra (DescendedField k K r m) (fullField K r n) :=
    ((algebraMap (DescendedField k K r n) (fullField K r n)).comp
      (algebraMap (DescendedField k K r m) (DescendedField k K r n))).toAlgebra
  .of_algebraMap_eq fun _ ↦ rfl

/-- The `j`-th canonical generator `x_j` viewed as an element of `DescendedField k K r n`. -/
noncomputable def dgen (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) (j : Fin (n + 1)) : DescendedField k K r n :=
  ⟨gen K r n j, gen_mem_descendedSubfield k K r n j⟩

/-- Definitional formula for `dgen`. -/
theorem dgen_def (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) (j : Fin (n + 1)) :
    dgen k K r n j = ⟨gen K r n j, gen_mem_descendedSubfield k K r n j⟩ := by rw [dgen]

@[simp] theorem val_dgen (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) (j : Fin (n + 1)) : (dgen k K r n j).val = gen K r n j := by rw [dgen]

@[simp] theorem dgen_castSucc (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    {r m n : ℕ} (hmn : m ≤ n) (j : Fin (m + 1)) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
    algebraMap (DescendedField k K r m) (DescendedField k K r n) (dgen k K r m j) =
      dgen k K r n (Fin.castLE (Nat.succ_le_succ hmn) j) := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
  let _ := fullFieldAlgebra (K := K) (r := r) hmn
  exact DescendedField.ext (by simp [val_algebraMap_descendedField hmn, gen_castSucc K hmn j])

/-- Tower recursion relation satisfied by `dgen` inside `DescendedField k K r (n + 1)`. -/
theorem dgen_succ_eq (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
    dgen k K r (n + 1) (Fin.last (n + 1)) ^ r + dgen k K r (n + 1) (Fin.last (n + 1)) =
      algebraMap (DescendedField k K r n) (DescendedField k K r (n + 1))
        (dgen k K r n (Fin.last n) ^ r / (dgen k K r n (Fin.last n) ^ (r - 1) + 1)) := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  exact DescendedField.ext (by simp [gen_succ_eq K hr n])

/-- `DescendedField k K r (n + 1)` is generated over `DescendedField k K r n` by
`dgen k K r (n + 1) (Fin.last (n + 1))`. -/
theorem adjoin_dgen_eq_top (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r n : ℕ) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
    (DescendedField k K r n)⟮dgen k K r (n + 1) (Fin.last (n + 1))⟯ = ⊤ := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
  have _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.le_succ n)
  let E := (DescendedField k K r n)⟮dgen k K r (n + 1) (Fin.last (n + 1))⟯
  refine eq_top_iff.mpr fun z _ ↦ let ⟨w, hw, hwz⟩ := ((descendedSubfield_def k K r (n + 1) ▸
    Subfield.closure_le.mpr (by
      rintro x (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · refine ⟨algebraMap k (DescendedField k K r (n + 1)) c, ?_, rfl⟩
        rw [IsScalarTower.algebraMap_apply k (DescendedField k K r n)]; exact E.algebraMap_mem _
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | hlast
        · exact ⟨algebraMap _ _ (dgen k K r n ⟨j.val, hlt⟩), E.algebraMap_mem _,
            by simp [dgen_castSucc]⟩
        · exact ⟨_, IntermediateField.mem_adjoin_simple_self _ _,
            by simp [(Fin.ext hlast : j = Fin.last (n + 1))]⟩) :
    descendedSubfield k K r (n + 1) ≤ E.toSubfield.map
      (algebraMap (DescendedField k K r (n + 1)) (fullField K r (n + 1)))) z.mem)
    (DescendedField.ext hwz : w = z) ▸ hw
end DescendedTower

section DescendedTowerProps

private theorem mem_of_fullField_le_map {K : Type v} [Field K] {r n : ℕ}
    (S : IntermediateField K (fullField K r n)) (x : fullField K r n)
    (hgen : ∀ j : Fin (n + 1), gen K r n j ∈ S) : x ∈ S :=
  let ⟨w, hw, hwx⟩ := ((by
    nth_rw 1 [fullField_def]; rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, hi, rfl⟩
    exact ⟨gen K r n ⟨i, Nat.lt_succ_of_le (Set.mem_Iic.mp hi)⟩,
      (IntermediateField.mem_restrictScalars K).mpr (hgen _), coe_gen K r n _⟩ :
    fullField K r n ≤ (S.restrictScalars K).map (fullField K r n).val) x.property)
  (Subtype.ext hwx : w = x) ▸ hw

/-- `fullField K r n` is the constant-field extension `DescendedField k K r n · K`. -/
theorem constantCompositum_descendedField_eq_top (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] (r n : ℕ) :
    TauCeti.constantCompositum (DescendedField k K r n) K (fullField K r n) = ⊤ :=
  (TauCeti.constantCompositum_eq_top_iff_adjoin_range_eq_top _ _ _).mpr (eq_top_iff.mpr fun x _ ↦
    mem_of_fullField_le_map _ x fun j ↦ IntermediateField.subset_adjoin K _ ⟨dgen k K r n j, rfl⟩)

/-- When `k = K`, the descended tower agrees with the full tower via a `K`-algebra
equivalence. -/
noncomputable def descendedFieldSelfEquivFullField (K : Type u) [Field K] (r n : ℕ) :
    DescendedField K K r n ≃ₐ[K] fullField K r n where
  toFun := DescendedField.val
  invFun x := ⟨x, mem_of_fullField_le_map ((descendedSubfield K K r n).toIntermediateField fun c ↦
    by simpa [Algebra.algebraMap_self] using algebraMap_base_mem_descendedSubfield K K r n c)
    x (gen_mem_descendedSubfield K K r n)⟩
  left_inv _ := DescendedField.ext rfl; right_inv _ := rfl; map_mul' := val_mul
  map_add' := val_add
  map_smul' c x := by
    rw [Algebra.smul_def, Algebra.smul_def, val_mul, val_algebraMap_base, Algebra.algebraMap_self]
    rfl

@[simp] theorem descendedFieldSelfEquivFullField_apply (K : Type u) [Field K] (r n : ℕ)
    (x : DescendedField K K r n) : descendedFieldSelfEquivFullField K r n x = x.val := by
  rw [descendedFieldSelfEquivFullField]; rfl

@[simp] theorem val_descendedFieldSelfEquivFullField_symm (K : Type u) [Field K] (r n : ℕ)
    (y : fullField K r n) : ((descendedFieldSelfEquivFullField K r n).symm y).val = y := by
  rw [descendedFieldSelfEquivFullField]; rfl

theorem descendedFieldSelfEquivFullField_dgen (K : Type u) [Field K] (r n : ℕ)
    (j : Fin (n + 1)) :
    descendedFieldSelfEquivFullField K r n (dgen K K r n j) = gen K r n j := by
  rw [descendedFieldSelfEquivFullField_apply, val_dgen]

/-- The initial generator `dgen k K r 0 0` is transcendental over `k`. -/
theorem dgen_zero_transcendental (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r : ℕ) : Transcendental k (dgen k K r 0 0) := by
  intro ⟨p, hp0, hproot⟩; let _ := fullFieldBaseAlgebra k K r 0
  have _ := descendedField_isScalarTower_fullField k K r 0
  have _ := fullFieldBase_isScalarTower k K r 0
  refine hp0 (Polynomial.map_injective _ (algebraMap k K).injective (by_contra fun hne ↦
    RatFunc.transcendental_X ⟨p.map (algebraMap k K), by simpa using hne, by
      rw [← fullFieldZeroEquivRatFunc_gen K r, aeval_algEquiv, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, aeval_map_algebraMap, ← val_dgen k K r 0 0,
        ← algebraMap_descendedField_fullField,
        ← IsScalarTower.toAlgHom_apply k (DescendedField k K r 0) (fullField K r 0),
        aeval_algHom_apply, hproot, map_zero, map_zero]⟩))

private theorem adjoin_dgen_zero_eq_top (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] (r : ℕ) : k⟮dgen k K r 0 0⟯ = ⊤ := eq_top_iff.mpr fun z _ ↦
  let ⟨w, hw, hwz⟩ := ((Subfield.closure_le.mpr (by
    rintro x (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨algebraMap k _ c, IntermediateField.algebraMap_mem _ c, rfl⟩
    · exact ⟨dgen k K r 0 0, IntermediateField.mem_adjoin_simple_self k _,
        by simp [Fin.eq_zero j]⟩) :
    descendedSubfield k K r 0 ≤ (k⟮dgen k K r 0 0⟯).toSubfield.map
      (algebraMap (DescendedField k K r 0) (fullField K r 0)))
    (descendedSubfield_def k K r 0 ▸ z.mem))
  (DescendedField.ext hwz : w = z) ▸ hw

/-- At level `0`, `DescendedField k K r 0 = k(x_0)` is `k`-isomorphic to `RatFunc k`. -/
noncomputable def descendedFieldZeroEquivRatFunc (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] (r : ℕ) : DescendedField k K r 0 ≃ₐ[k] RatFunc k :=
  IntermediateField.topEquiv.symm.trans
    ((IntermediateField.equivOfEq (adjoin_dgen_zero_eq_top k K r)).symm.trans
      (RatFunc.algEquivOfTranscendental (dgen k K r 0 0) (dgen_zero_transcendental k K r)).symm)

@[simp] theorem descendedFieldZeroEquivRatFunc_gen (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] (r : ℕ) :
    descendedFieldZeroEquivRatFunc k K r (dgen k K r 0 0) = RatFunc.X := by
  rw [descendedFieldZeroEquivRatFunc, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  exact RatFunc.algEquivOfTranscendental_symm_gen _ _

@[simp] theorem descendedFieldZeroEquivRatFunc_symm_X (k : Type u) (K : Type v) [Field k]
    [Field K] [Algebra k K] (r : ℕ) :
    (descendedFieldZeroEquivRatFunc k K r).symm RatFunc.X = dgen k K r 0 0 := by
  rw [← descendedFieldZeroEquivRatFunc_gen k K r, AlgEquiv.symm_apply_apply]

private theorem natCast_eq_zero_base_of_card_eq_sq {k : Type u} {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) : (r : k) = 0 :=
  (algebraMap k K).injective (by simp [natCast_eq_zero_of_card_eq_sq hr])

private theorem monic_X_pow_add_X_sub_C {F : Type*} [Field F] {r : ℕ} (hr : 2 ≤ r) (u : F) :
    (X ^ r + X - C u : F[X]).Monic ∧ (X ^ r + X - C u : F[X]).natDegree = r := by
  have h1 : (X - C u : F[X]).degree < (X ^ r : F[X]).degree := by
    rw [degree_X_pow]; exact ((degree_sub_le _ _).trans
      (max_le degree_X_le (degree_C_le.trans (by simp)))).trans_lt (mod_cast (by omega : 1 < r))
  rw [(by ring : (X ^ r + X - C u : F[X]) = X ^ r + (X - C u))]
  exact ⟨(monic_X_pow r).add_of_left h1, by simp [natDegree_add_eq_left_of_degree_lt h1]⟩

private theorem separable_X_pow_add_X_sub_C {F : Type*} [Field F] {r : ℕ}
    (hr : (r : F) = 0) (u : F) : (X ^ r + X - C u : F[X]).Separable := by
  rw [Polynomial.Separable, derivative_sub, derivative_add, derivative_X_pow, derivative_X,
    derivative_C, hr]; simp [isCoprime_one_right]

private theorem isUnit_of_isUnit_map {A B : Type*} [Field A] [Field B] (f : A →+* B)
    {p q b : A[X]} (hp : p.Monic) (hq : p = q * b) (hu : IsUnit (q.map f)) : IsUnit q := by
  have hq0 : q ≠ 0 := fun h0 ↦ hp.ne_zero (by simp [hq, h0])
  have hdeg : q.natDegree = 0 := by
    simpa [natDegree_map_eq_of_injective f.injective] using natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg]; exact isUnit_C.mpr (Ne.isUnit fun hc ↦
    hq0 (by rw [eq_C_of_natDegree_eq_zero hdeg, hc, map_zero]))

private theorem irreducible_of_monic_of_irreducible_map {A B : Type*} [Field A] [Field B]
    (f : A →+* B) {p : A[X]} (hp : p.Monic) (hmap : Irreducible (p.map f)) : Irreducible p :=
  ⟨fun hu ↦ hmap.not_isUnit (hu.map (mapRingHom f)), fun a b hab ↦
    (hmap.isUnit_or_isUnit (by rw [hab, Polynomial.map_mul])).elim
      (fun ha ↦ Or.inl (isUnit_of_isUnit_map f hp hab ha))
      (fun hb ↦ Or.inr (isUnit_of_isUnit_map f hp (hab.trans (mul_comm a b)) hb))⟩

/-- The minimal polynomial of `x_{n+1}` over `D_n` is
`X ^ r + X - C (x_n ^ r / (x_n ^ (r - 1) + 1))`. -/
theorem minpoly_dgen_succ (k : Type u) {K : Type v} [Field k] [Field K] [Fintype K] [Algebra k K]
    {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
    minpoly (DescendedField k K r n) (dgen k K r (n + 1) (Fin.last (n + 1))) =
      X ^ r + X - C (dgen k K r n (Fin.last n) ^ r /
        (dgen k K r n (Fin.last n) ^ (r - 1) + 1)) := by
  dsimp only; have hr2 := two_le_of_card_eq_sq hr; have := fullField_finiteDimensional_succ K hr n
  let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  set P : (DescendedField k K r n)[X] := X ^ r + X - C _
  have hPmon := (monic_X_pow_add_X_sub_C hr2 (dgen k K r n (Fin.last n) ^ r /
    (dgen k K r n (Fin.last n) ^ (r - 1) + 1))).1
  have hPmap : P.map (algebraMap (DescendedField k K r n) (fullField K r n)) =
      minpoly (fullField K r n) (gen K r (n + 1) (Fin.last (n + 1))) := by
    rw [minpoly_gen_succ K hr n]; simp [P]
  exact (minpoly.eq_of_irreducible_of_monic (irreducible_of_monic_of_irreducible_map _ hPmon
    (hPmap ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral _)))
    (by simp [dgen_succ_eq k K hr2 n]) hPmon).symm

/-- Each step in the descended Garcia–Stichtenoth tower has degree `[D_{n+1} : D_n] = r`. -/
theorem descendedField_succ_finrank (k : Type u) {K : Type v} [Field k] [Field K] [Fintype K]
    [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
    Module.finrank (DescendedField k K r n) (DescendedField k K r (n + 1)) = r := by
  dsimp only; have hr2 := two_le_of_card_eq_sq hr
  let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
  set u := dgen k K r n (Fin.last n) ^ r / (dgen k K r n (Fin.last n) ^ (r - 1) + 1)
  rw [← IntermediateField.finrank_top', ← adjoin_dgen_eq_top k K r n,
    IntermediateField.adjoin.finrank ⟨X ^ r + X - C u, (monic_X_pow_add_X_sub_C hr2 u).1, by
      rw [← aeval_def, aeval_sub, aeval_add, aeval_X_pow, aeval_X, aeval_C,
        dgen_succ_eq k K hr2 n, sub_self]⟩, minpoly_dgen_succ k hr n]
  exact (monic_X_pow_add_X_sub_C hr2 u).2

/-- Each step `D_{n+1} / D_n` is finite-dimensional. -/
theorem descendedField_finiteDimensional_succ (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
    FiniteDimensional (DescendedField k K r n) (DescendedField k K r (n + 1)) := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
  exact Module.finite_of_finrank_pos
    (by rw [descendedField_succ_finrank k hr n]; have := two_le_of_card_eq_sq hr; omega)

/-- Each step `D_{n+1} / D_n` is separable. -/
theorem descendedField_isSeparable_succ (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
    Algebra.IsSeparable (DescendedField k K r n) (DescendedField k K r (n + 1)) := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
  have _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.le_succ n)
  have hrD : (r : DescendedField k K r n) = 0 := by
    rw [← map_natCast (algebraMap k (DescendedField k K r n)),
      natCast_eq_zero_base_of_card_eq_sq hr, map_zero]
  have h := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).mpr
    (by rw [IsSeparable, minpoly_dgen_succ k hr n]; exact separable_X_pow_add_X_sub_C hrD _ :
      IsSeparable (DescendedField k K r n) (dgen k K r (n + 1) (Fin.last (n + 1))))
  rw [adjoin_dgen_eq_top k K r n] at h
  exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv

private theorem algebraMap_descendedField_self {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] {r m : ℕ} (x : DescendedField k K r m) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (le_refl m)
    algebraMap (DescendedField k K r m) (DescendedField k K r m) x = x := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (le_refl m)
  let _ := fullFieldAlgebra (K := K) (r := r) (le_refl m)
  have _ := fullField_isScalarTower_ambient (K := K) (r := r) (le_refl m)
  refine DescendedField.ext (Subtype.ext ?_); rw [val_algebraMap_descendedField]
  exact (IsScalarTower.algebraMap_apply (fullField K r m) (fullField K r m)
    (Ambient K) x.val).symm

/-- Every extension `D_n / D_m` (`m ≤ n`) in the descended tower is finite-dimensional. -/
theorem descendedField_finiteDimensional_mono (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) {m n : ℕ} (hmn : m ≤ n) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
    FiniteDimensional (DescendedField k K r m) (DescendedField k K r n) := by
  induction hmn with
  | refl =>
    dsimp only; let alg := descendedFieldAlgebra (k := k) (K := K) (r := r) (le_refl m)
    exact @Module.Finite.of_surjective _ _ _ _ Semiring.toModule _ _ _ _
      (@Algebra.toModule _ _ _ _ alg) _ (Module.Finite.self _)
      (@Algebra.linearMap _ _ _ _ alg) fun x ↦ ⟨x, algebraMap_descendedField_self x⟩
  | @step l hl ih =>
    dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hl
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ l)
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ_of_le hl)
    have := descendedField_finiteDimensional_succ k hr l
    have := descendedField_isScalarTower (k := k) (K := K) (r := r) hl (Nat.le_succ l)
    exact Module.Finite.trans (DescendedField k K r l) (DescendedField k K r (l + 1))

/-- Every extension `D_n / D_m` (`m ≤ n`) in the descended tower is integral. -/
theorem descendedField_isIntegral_mono (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) {m n : ℕ} (hmn : m ≤ n) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
    Algebra.IsIntegral (DescendedField k K r m) (DescendedField k K r n) := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
  have := descendedField_finiteDimensional_mono k hr hmn; infer_instance

/-- The degree of `D_n` over `D_0 = k(x_0)` is `[D_n : D_0] = r ^ n`. -/
theorem descendedField_finrank_over_base (k : Type u) {K : Type v} [Field k] [Field K] [Fintype K]
    [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) :
    ∀ n : ℕ,
      let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le n)
      Module.finrank (DescendedField k K r 0) (DescendedField k K r n) = r ^ n
  | 0 => by
    dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le 0)
    rw [pow_zero]; refine (@finrank_eq_one_iff_of_ne_zero' (DescendedField k K r 0)
      (DescendedField k K r 0) _ _ Algebra.toModule (1 : DescendedField k K r 0)
      one_ne_zero).mpr fun w ↦ ⟨w, ?_⟩
    change algebraMap (DescendedField k K r 0) _ w * 1 = w
    rw [algebraMap_descendedField_self w, mul_one]
  | n + 1 => by
    dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le n)
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le (n + 1))
    have := descendedField_isScalarTower (k := k) (K := K) (r := r) (Nat.zero_le n) (Nat.le_succ n)
    have := descendedField_finiteDimensional_mono k hr (Nat.zero_le n)
    have := descendedField_finiteDimensional_succ k hr n
    rw [← Module.finrank_mul_finrank (DescendedField k K r 0) (DescendedField k K r n)
      (DescendedField k K r (n + 1)), descendedField_finrank_over_base k hr n,
      descendedField_succ_finrank k hr n, pow_succ]

/-- Every level `DescendedField k K r n` is a function field over `k`. -/
theorem descendedField_isFunctionField (k : Type u) {K : Type v} [Field k] [Field K] [Fintype K]
    [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    TauCeti.IsFunctionField k (DescendedField k K r n) := by
  have h0 : TauCeti.IsFunctionField k (DescendedField k K r 0) :=
    let e := descendedFieldZeroEquivRatFunc k K r
    let _ : Algebra (DescendedField k K r 0) (RatFunc k) := e.toRingHom.toAlgebra
    have _ : IsScalarTower k (DescendedField k K r 0) (RatFunc k) :=
      .of_algebraMap_eq fun c ↦ (e.commutes c).symm
    have _ : Algebra.IsAlgebraic (DescendedField k K r 0) (RatFunc k) := ⟨fun y ↦
      ⟨X - C (e.symm y), X_sub_C_ne_zero _, by simp [RingHom.algebraMap_toAlgebra]⟩⟩
    (TauCeti.IsFunctionField.ratFunc k).of_isAlgebraic_top
  let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le n)
  have _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.zero_le n)
  have := descendedField_finiteDimensional_mono k hr (Nat.zero_le n); exact h0.finite_extension

/-- `fullField K r n` is finite-dimensional over `DescendedField k K r n`. -/
theorem fullField_finiteDimensional_over_descendedField (k : Type u) {K : Type v} [Field k]
    [Field K] [Finite K] [Algebra k K] (r n : ℕ) :
    FiniteDimensional (DescendedField k K r n) (fullField K r n) := by
  let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  have _ := descendedField_isScalarTower_fullField k K r n
  let _ : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have _ : FiniteDimensional k K := Module.Finite.of_finite (R := k) (M := K)
  exact TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := k)
    (constantCompositum_descendedField_eq_top k K r n)

/-- `fullField K r n` is integral over `DescendedField k K r n`. -/
theorem fullField_isIntegral_over_descendedField (k : Type u) {K : Type v} [Field k] [Field K]
    [Finite K] [Algebra k K] (r n : ℕ) :
    Algebra.IsIntegral (DescendedField k K r n) (fullField K r n) := by
  have := fullField_finiteDimensional_over_descendedField (K := K) k r n; infer_instance

end DescendedTowerProps

section DescendedInftyAndTrace

open TauCeti (Place Divisor)
open TauCeti.AlgebraicGeometry (WeilDivisor)

/-- The descended infinite place `P_∞` of `DescendedField k K r n` obtained by restricting
`fullFieldInftyPlace K hr n`. -/
noncomputable def descendedInftyPlace (k : Type u) {K : Type v} [Field k] [Field K] [Fintype K]
    [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    TauCeti.Place k (DescendedField k K r n) :=
  let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  let _ := fullField_isIntegral_over_descendedField (K := K) k r n
  have _ := descendedField_isScalarTower_fullField k K r n
  (fullFieldInftyPlace K hr n).restrict k (DescendedField k K r n)

/-- Definitional formula for `descendedInftyPlace`. -/
theorem descendedInftyPlace_def (k : Type u) {K : Type v} [Field k] [Field K] [Fintype K]
    [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := fullFieldBaseAlgebra k K r n
    let _ := fullField_isIntegral_over_descendedField (K := K) k r n
    have _ := fullFieldBase_isScalarTower k K r n
    have _ := descendedField_isScalarTower_fullField k K r n
    descendedInftyPlace k hr n =
      (fullFieldInftyPlace K hr n).restrict k (DescendedField k K r n) := by
  dsimp only; rw [descendedInftyPlace]

/-- `fullFieldInftyPlace K hr n` is unramified over `DescendedField k K r n`. -/
theorem ramificationIdx_fullFieldInftyPlace_over_descended (k : Type u) {K : Type v} [Field k]
    [Field K] [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    TauCeti.Place.ramificationIdx (DescendedField k K r n) (fullFieldInftyPlace K hr n) = 1 := by
  let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  let _ := fullField_finiteDimensional_over_descendedField (K := K) k r n
  have _ := descendedField_isScalarTower_fullField k K r n
  have hmul := Place.ord_algebraMap_restrict k (DescendedField k K r n)
    (fullFieldInftyPlace K hr n) (dgen k K r n (Fin.last n))
  rw [algebraMap_descendedField_fullField, val_dgen, ord_fullFieldInftyPlace_gen_last] at hmul
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
    ⟨-((fullFieldInftyPlace K hr n).restrict k _).ord (dgen k K r n (Fin.last n)),
      by rw [mul_neg, ← hmul]; norm_num⟩)

/-- At `descendedInftyPlace k hr n`, the `j`-th generator `dgen k K r n j` has order
`-(r ^ (n - j))`. -/
theorem ord_descendedInftyPlace_dgen (k : Type u) {K : Type v} [Field k] [Field K] [Fintype K]
    [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) {n : ℕ} (j : Fin (n + 1)) :
    (descendedInftyPlace k hr n).ord (dgen k K r n j) = -(r ^ (n - j.val) : ℤ) := by
  let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  let _ := fullField_finiteDimensional_over_descendedField (K := K) k r n
  have _ := descendedField_isScalarTower_fullField k K r n
  have hmul := Place.ord_algebraMap_restrict k (DescendedField k K r n)
    (fullFieldInftyPlace K hr n) (dgen k K r n j)
  rw [algebraMap_descendedField_fullField, val_dgen, ord_fullFieldInftyPlace_gen K hr j,
    ramificationIdx_fullFieldInftyPlace_over_descended k hr n,
    ← descendedInftyPlace_def k hr n] at hmul; simpa using hmul.symm

/-- The top generator `x_n` has a simple pole at `descendedInftyPlace k hr n`. -/
theorem ord_descendedInftyPlace_dgen_last (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    (descendedInftyPlace k hr n).ord (dgen k K r n (Fin.last n)) = -1 := by
  simpa [Nat.sub_self] using ord_descendedInftyPlace_dgen k hr (Fin.last n)

/-- The initial generator `x_0` has order `-(r ^ n)` at `descendedInftyPlace k hr n`. -/
theorem ord_descendedInftyPlace_dgen_zero (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    (descendedInftyPlace k hr n).ord (dgen k K r n 0) = -(r ^ n : ℤ) := by
  simpa using ord_descendedInftyPlace_dgen k hr (0 : Fin (n + 1))

private theorem algebraMap_dgen_zero (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (r : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
    algebraMap (DescendedField k K r m) (DescendedField k K r n) (dgen k K r m 0) =
      dgen k K r n 0 := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
  rw [dgen_castSucc]; rfl

private theorem ord_descendedInftyPlace_dgen_zero_neg (k : Type u) {K : Type v} [Field k]
    [Field K] [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    (descendedInftyPlace k hr n).ord (dgen k K r n 0) < 0 := by
  have := two_le_of_card_eq_sq hr; rw [ord_descendedInftyPlace_dgen_zero k hr n]
  exact neg_lt_zero.mpr (mod_cast pow_pos (by omega : 0 < r) n)

private theorem ord_lt_zero_of_ord_algebraMap_lt_zero {k F F' : Type*} [Field k] [Field F]
    [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
    [Algebra.IsIntegral F F'] (P' : Place k F') {x : F}
    (hx : P'.ord (algebraMap F F' x) < 0) : (P'.restrict k F).ord x < 0 := by
  have := Place.ord_algebraMap_restrict k F P' x
  have hram : (0 : ℤ) < Place.ramificationIdx F P' := mod_cast Place.ramificationIdx_pos _ P'
  by_contra! hle; have := mul_nonneg hram.le hle; omega

private theorem restrict_zero_eq_map_symm_infty_of_ord_neg (k : Type u) {K : Type v} [Field k]
    [Field K] [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ)
    (Q : Place k (DescendedField k K r n)) (hQ : Q.ord (dgen k K r n 0) < 0) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le n)
    let _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.zero_le n)
    let _ := descendedField_isIntegral_mono k hr (Nat.zero_le n)
    Q.restrict k (DescendedField k K r 0) =
      (Place.infty k).map (descendedFieldZeroEquivRatFunc k K r).symm := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le n)
  have _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.zero_le n)
  have _ := descendedField_isIntegral_mono k hr (Nat.zero_le n)
  set Q₀ := Q.restrict k (DescendedField k K r 0); set e := descendedFieldZeroEquivRatFunc k K r
  have hQ₀ : Q₀.ord (dgen k K r 0 0) < 0 := ord_lt_zero_of_ord_algebraMap_lt_zero Q
    (by rw [algebraMap_dgen_zero k K r (Nat.zero_le n)]; exact hQ)
  have hQmap : Q₀.map e = Place.infty k := Place.one_lt_valuation_X_iff_eq_infty.mp (by
    rw [← descendedFieldZeroEquivRatFunc_gen k K r, Place.valuation_map_apply,
      Place.valuation_eq_exp_neg_ord _ fun h0 ↦ by simp [h0, Place.ord_zero] at hQ₀]
    exact WithZero.one_lt_exp_iff.mpr (by omega))
  rw [← Place.map_map_symm (e := e.symm) Q₀, AlgEquiv.symm_symm, hQmap]

private theorem ramificationIdx_descendedInftyPlace_over_base (k : Type u) {K : Type v} [Field k]
    [Field K] [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le n)
    let _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.zero_le n)
    let _ := descendedField_isIntegral_mono k hr (Nat.zero_le n)
    Place.ramificationIdx (DescendedField k K r 0) (descendedInftyPlace k hr n) = r ^ n := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le n)
  have _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.zero_le n)
  have _ := descendedField_isIntegral_mono k hr (Nat.zero_le n)
  have hmul := Place.ord_algebraMap_restrict k (DescendedField k K r 0)
    (descendedInftyPlace k hr n) (dgen k K r 0 0)
  rw [algebraMap_dgen_zero k K r (Nat.zero_le n), ord_descendedInftyPlace_dgen_zero k hr n,
    restrict_zero_eq_map_symm_infty_of_ord_neg k hr n _ (ord_descendedInftyPlace_dgen_zero_neg
      k hr n), Place.ord_map, AlgEquiv.symm_symm, descendedFieldZeroEquivRatFunc_gen,
    Place.ord_infty, RatFunc.intDegree_X] at hmul; zify; linarith

/-- `descendedInftyPlace k hr n` is a rational place of degree `1`. -/
theorem degree_descendedInftyPlace (k : Type u) {K : Type v} [Field k] [Field K] [Fintype K]
    [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    (descendedInftyPlace k hr n).degree = 1 := by
  let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le n)
  have _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.zero_le n)
  have _ := descendedField_finiteDimensional_mono k hr (Nat.zero_le n)
  set P := descendedInftyPlace k hr n
  have hineq := Place.ramificationIdx_mul_relativeDegree_le_finrank k (DescendedField k K r 0) P
  rw [ramificationIdx_descendedInftyPlace_over_base k hr n,
    descendedField_finrank_over_base k hr n] at hineq
  have : 0 < r ^ n := pow_pos (by have := two_le_of_card_eq_sq hr; omega) n
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (DescendedField k K r 0) P,
    le_antisymm (by nlinarith) (Place.one_le_relativeDegree k (DescendedField k K r 0) P),
    mul_one, restrict_zero_eq_map_symm_infty_of_ord_neg k hr n P
      (ord_descendedInftyPlace_dgen_zero_neg k hr n), Place.degree_map, Place.degree_infty]

/-- `k` is algebraically closed in every level `DescendedField k K r n`. -/
theorem descendedField_isIntegrallyClosedIn (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    IsIntegrallyClosedIn k (DescendedField k K r n) :=
  Place.isIntegrallyClosedIn_of_degree_eq_one (descendedInftyPlace k hr n)
    (degree_descendedInftyPlace k hr n)

/-- A place of `DescendedField k K r n` equals `descendedInftyPlace k hr n` iff `x_0` has a
pole there. -/
theorem eq_descendedInftyPlace_iff_ord_dgen_zero_neg (k : Type u) {K : Type v} [Field k]
    [Field K] [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ)
    (Q : TauCeti.Place k (DescendedField k K r n)) :
    Q = descendedInftyPlace k hr n ↔ Q.ord (dgen k K r n 0) < 0 := by
  classical
  have hP0 := ord_descendedInftyPlace_dgen_zero_neg k hr n; refine ⟨fun h ↦ h ▸ hP0, fun hQ ↦ ?_⟩
  let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.zero_le n)
  have _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.zero_le n)
  have _ := descendedField_finiteDimensional_mono k hr (Nat.zero_le n); by_contra hne
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (DescendedField k K r 0)
    ((Place.infty k).map (descendedFieldZeroEquivRatFunc k K r).symm)
    {descendedInftyPlace k hr n, Q} fun R hR ↦ (Finset.mem_insert.mp hR).elim
      (fun h ↦ h ▸ restrict_zero_eq_map_symm_infty_of_ord_neg k hr n _ hP0) fun h ↦
        (Finset.mem_singleton.mp h) ▸ restrict_zero_eq_map_symm_infty_of_ord_neg k hr n _ hQ
  rw [Finset.sum_pair (Ne.symm hne), ramificationIdx_descendedInftyPlace_over_base k hr n,
    descendedField_finrank_over_base k hr n] at hsum
  have := Nat.le_mul_of_pos_right (r ^ n) (Place.one_le_relativeDegree k (DescendedField k K r 0)
    (descendedInftyPlace k hr n))
  have := Nat.mul_pos (Place.ramificationIdx_pos (DescendedField k K r 0) Q)
    (Place.one_le_relativeDegree k (DescendedField k K r 0) Q); omega

/-- `descendedInftyPlace k hr n` restricts to `descendedInftyPlace k hr m` for `m ≤ n`. -/
theorem restrict_descendedInftyPlace (k : Type u) {K : Type v} [Field k] [Field K] [Fintype K]
    [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) {m n : ℕ} (hmn : m ≤ n) :
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
    let _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) hmn
    let _ := descendedField_isIntegral_mono k hr hmn
    (descendedInftyPlace k hr n).restrict k (DescendedField k K r m) =
      descendedInftyPlace k hr m := by
  dsimp only; let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) hmn
  have _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) hmn
  have _ := descendedField_isIntegral_mono k hr hmn
  rw [eq_descendedInftyPlace_iff_ord_dgen_zero_neg k hr m]
  exact ord_lt_zero_of_ord_algebraMap_lt_zero (descendedInftyPlace k hr n)
    (by rw [algebraMap_dgen_zero k K r hmn]; exact ord_descendedInftyPlace_dgen_zero_neg k hr n)

/-- A place of `fullField K r n` restricts to `descendedInftyPlace k hr n` iff it equals
`fullFieldInftyPlace K hr n`. -/
theorem restrict_eq_descendedInftyPlace_iff (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ)
    (P' : TauCeti.Place K (fullField K r n)) :
    let _ := fullFieldBaseAlgebra k K r n
    let _ := fullField_isIntegral_over_descendedField (K := K) k r n
    have _ := fullFieldBase_isScalarTower k K r n
    have _ := descendedField_isScalarTower_fullField k K r n
    P'.restrict k (DescendedField k K r n) = descendedInftyPlace k hr n ↔
      P' = fullFieldInftyPlace K hr n := by
  dsimp only; let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  let _ := fullField_finiteDimensional_over_descendedField (K := K) k r n
  have _ := descendedField_isScalarTower_fullField k K r n
  refine ⟨fun hres ↦ (eq_fullFieldInftyPlace_iff_ord_gen_zero_neg K hr n P').mpr ?_,
    fun h ↦ h ▸ (descendedInftyPlace_def k hr n).symm⟩
  have hmul := Place.ord_algebraMap_restrict k (DescendedField k K r n) P' (dgen k K r n 0)
  rw [algebraMap_descendedField_fullField, val_dgen, hres,
    ord_descendedInftyPlace_dgen_zero k hr n] at hmul
  exact hmul ▸ mul_neg_of_pos_of_neg (mod_cast Place.ramificationIdx_pos _ P')
    (neg_lt_zero.mpr (mod_cast pow_pos (by have := two_le_of_card_eq_sq hr; omega) n))

/-- The conorm of the descended infinite place `descendedInftyPlace k hr n` is
`fullFieldInftyPlace K hr n`. -/
theorem conorm_ofPoint_descendedInftyPlace (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    let _ := fullFieldBaseAlgebra k K r n
    let _ := fullField_finiteDimensional_over_descendedField (K := K) k r n
    let _ := fullField_isIntegral_over_descendedField (K := K) k r n
    have _ := fullFieldBase_isScalarTower k K r n
    have _ := descendedField_isScalarTower_fullField k K r n
    TauCeti.Divisor.conorm K (fullField K r n)
        (WeilDivisor.ofPoint (descendedInftyPlace k hr n)) =
      WeilDivisor.ofPoint (fullFieldInftyPlace K hr n) := by
  dsimp only; let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  let _ := fullField_finiteDimensional_over_descendedField (K := K) k r n
  have _ := descendedField_isScalarTower_fullField k K r n
  refine WeilDivisor.ext fun P' ↦ ?_; rw [Divisor.coeff_conorm]
  by_cases hP' : P' = fullFieldInftyPlace K hr n
  · subst hP'; simp [ramificationIdx_fullFieldInftyPlace_over_descended k hr n,
      ← descendedInftyPlace_def k hr n]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hP', WeilDivisor.coeff_ofPoint_of_ne
      fun h ↦ hP' ((restrict_eq_descendedInftyPlace_iff k hr n P').mp h), mul_zero]

private theorem isSeparable_base_extension {k : Type u} {K : Type v} [Field k] [Field K]
    [Finite K] [Algebra k K] : Algebra.IsSeparable k K :=
  let _ : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have _ : FiniteDimensional k K := Module.Finite.of_finite (R := k) (M := K); inferInstance

/-- The Riemann–Roch space `L(μ P'_∞)` in `fullField K r n` is the `K`-span of
`L(μ P_∞)` in `DescendedField k K r n`. -/
theorem riemannRochSpace_conorm_descendedInftyPlace (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) (μ : ℤ) :
    TauCeti.riemannRochSpace (μ • WeilDivisor.ofPoint (fullFieldInftyPlace K hr n)) =
      Submodule.span K (algebraMap (DescendedField k K r n) (fullField K r n) ''
        TauCeti.riemannRochSpace (μ • WeilDivisor.ofPoint (descendedInftyPlace k hr n))) := by
  let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  let _ := fullField_finiteDimensional_over_descendedField (K := K) k r n
  have _ := descendedField_isScalarTower_fullField k K r n
  have _ : Algebra.IsSeparable k K := isSeparable_base_extension
  rw [← conorm_ofPoint_descendedInftyPlace k hr n, ← map_zsmul]
  exact TauCeti.riemannRochSpace_conorm_eq_span (descendedField_isIntegrallyClosedIn k hr n)
    (constantCompositum_descendedField_eq_top k K r n) (descendedField_isFunctionField k hr n) _

/-- Dimension equality `ℓ(μ P'_∞) = ℓ(μ P_∞)` between the full and descended infinite
places. -/
theorem dim_riemannRochSpace_descendedInftyPlace_eq (k : Type u) {K : Type v} [Field k]
    [Field K] [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ)
    (μ : ℤ) :
    TauCeti.Divisor.dim (μ • WeilDivisor.ofPoint (fullFieldInftyPlace K hr n)) =
      TauCeti.Divisor.dim (μ • WeilDivisor.ofPoint (descendedInftyPlace k hr n)) := by
  let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  let _ := fullField_finiteDimensional_over_descendedField (K := K) k r n
  have _ := descendedField_isScalarTower_fullField k K r n
  have _ : Algebra.IsSeparable k K := isSeparable_base_extension
  rw [← conorm_ofPoint_descendedInftyPlace k hr n, ← map_zsmul]
  exact Divisor.dim_conorm (descendedField_isIntegrallyClosedIn k hr n)
    (constantCompositum_descendedField_eq_top k K r n) (descendedField_isFunctionField k hr n) _

/-- **Appendix A trace descent (inclusion)**: the field trace `Tr_{F_n / D_n}` maps
`L(μ P'_∞)` into `L(μ P_∞)`. -/
theorem trace_mem_riemannRochSpace_descended (k : Type u) {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) (μ : ℤ)
    {g : fullField K r n}
    (hg : g ∈ TauCeti.riemannRochSpace (μ • WeilDivisor.ofPoint (fullFieldInftyPlace K hr n))) :
    Algebra.trace (DescendedField k K r n) (fullField K r n) g ∈
      TauCeti.riemannRochSpace (μ • WeilDivisor.ofPoint (descendedInftyPlace k hr n)) := by
  classical
  let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  let _ := fullField_finiteDimensional_over_descendedField (K := K) k r n
  have _ := descendedField_isScalarTower_fullField k K r n
  have _ : Algebra.IsSeparable k K := isSeparable_base_extension
  set D := μ • WeilDivisor.ofPoint (descendedInftyPlace k hr n)
  let b := Module.Basis.ofVectorSpace k (TauCeti.riemannRochSpace D)
  set B := TauCeti.riemannRochSpaceConormBasis (descendedField_isIntegrallyClosedIn k hr n)
    (constantCompositum_descendedField_eq_top k K r n) (descendedField_isFunctionField k hr n) D b
  have hgcon : g ∈ TauCeti.riemannRochSpace (Divisor.conorm K (fullField K r n) D) := by
    rwa [map_zsmul, conorm_ofPoint_descendedInftyPlace k hr n]
  rw [(by simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, B,
      SetLike.val_smul, TauCeti.riemannRochSpaceConormBasis_apply, Algebra.smul_def,
      mul_comm (algebraMap K _ _)] using
      (congrArg Subtype.val (B.linearCombination_repr ⟨g, hgcon⟩)).symm : g = ∑ i ∈
      (B.repr ⟨g, hgcon⟩).support, (b i : DescendedField k K r n) •
        algebraMap K (fullField K r n) (B.repr ⟨g, hgcon⟩ i)), map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul, TauCeti.trace_algebraMap_of_constantCompositum_eq_top
    (descendedField_isIntegrallyClosedIn k hr n)
    (constantCompositum_descendedField_eq_top k K r n), smul_eq_mul, mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (b i).property

/-- **Appendix A trace descent (surjectivity)**: every element `f ∈ L(μ P_∞)` is the field
trace `Tr_{F_n / D_n}(g)` of some `g ∈ L(μ P'_∞)`. -/
theorem exists_trace_eq_of_mem_riemannRochSpace_descended (k : Type u) {K : Type v} [Field k]
    [Field K] [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) (n : ℕ) (μ : ℤ)
    {f : DescendedField k K r n}
    (hf : f ∈ TauCeti.riemannRochSpace (μ • WeilDivisor.ofPoint (descendedInftyPlace k hr n))) :
    ∃ g ∈ TauCeti.riemannRochSpace (μ • WeilDivisor.ofPoint (fullFieldInftyPlace K hr n)),
      Algebra.trace (DescendedField k K r n) (fullField K r n) g = f := by
  let _ := fullFieldBaseAlgebra k K r n; have _ := fullFieldBase_isScalarTower k K r n
  let _ := fullField_finiteDimensional_over_descendedField (K := K) k r n
  have _ := descendedField_isScalarTower_fullField k K r n
  let _ : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have _ : FiniteDimensional k K := Module.Finite.of_finite (R := k) (M := K)
  have _ : Algebra.IsSeparable k K := isSeparable_base_extension
  obtain ⟨c, hc⟩ := Algebra.trace_surjective k K 1
  refine ⟨c • algebraMap (DescendedField k K r n) (fullField K r n) f, ?_, ?_⟩
  · rw [riemannRochSpace_conorm_descendedInftyPlace k hr n μ]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨f, hf, rfl⟩)
  · rw [Algebra.smul_def, mul_comm, ← Algebra.smul_def, map_smul,
      TauCeti.trace_algebraMap_of_constantCompositum_eq_top
        (descendedField_isIntegrallyClosedIn k hr n)
        (constantCompositum_descendedField_eq_top k K r n), hc, map_one, smul_eq_mul, mul_one]

end DescendedInftyAndTrace


end FunctionField.GarciaStichtenoth
