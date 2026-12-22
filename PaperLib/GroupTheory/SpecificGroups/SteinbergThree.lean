module

public import PaperLib.Algebra.KTheory.SteinbergGroup.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

import Mathlib.Algebra.Field.ZMod

/-!
# The Unstable Integral Steinberg Group `St_3(ℤ)`, Heisenberg Subgroups, and Modular Reduction

This module equips `PaperLib.Algebra.KTheory.UnstableSteinbergGroup 3 ℤ` (`St_3(ℤ)`) with the
canonical surjection
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3 : St_3(ℤ) →* Matrix.SpecialLinearGroup (Fin
3) ℤ` sending
each elementary generator `x_{i, j}(a)` to `Matrix.SpecialLinearGroup.transvection hij a`.

For every pair of distinct indices `i ≠ k` in `Fin 3`, letting `j = thirdIdx hik` be the unique
remaining index, we construct the six injective Heisenberg embeddings
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom hik : TauCeti.HeisenbergGroup ℤ →*
St_3(ℤ)` and their
matrix counterparts `Matrix.SpecialLinearGroup.heisenbergHomSL3 hik`, identifying the upper and
lower unitriangular subgroups `upperUnitriangularSL3` and `lowerUnitriangularSL3` of `SL(3, ℤ)`
with the Heisenberg subgroups attached to `(0, 2)` and `(2, 0)`.

Finally, we define the elementary one-parameter subgroups
`Matrix.SpecialLinearGroup.elementarySubgroup n p ≤ SL(n, ℤ)`, show that every elementary subgroup
of `SL(3, ℤ)` lies in `upperUnitriangularSL3` or `lowerUnitriangularSL3`, and prove that reduction
modulo `m > 0`, `SL(n, ℤ) →* SL(n, ZMod m)`, is surjective by establishing transvection generation
of `SL(n, ZMod m)` via local-ring Gaussian elimination over prime powers and the Chinese Remainder
Theorem.

## Main declarations

- `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3`,
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3_gen`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3_surjective`: canonical surjection `St_3(ℤ)
  →* SL(3, ℤ)`.
- `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx`,
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom_injective`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergSubgroup`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3_comp_heisenbergHom`:
  the six Heisenberg subgroups of `St_3(ℤ)`.
- `Matrix.SpecialLinearGroup.heisenbergHomSL3`,
  `Matrix.SpecialLinearGroup.heisenbergHomSL3_injective`,
  `Matrix.SpecialLinearGroup.heisenbergSubgroupSL3`,
  `Matrix.SpecialLinearGroup.upperUnitriangularSL3`,
  `Matrix.SpecialLinearGroup.lowerUnitriangularSL3`,
  `Matrix.SpecialLinearGroup.upperUnitriangularSL3_eq_heisenbergSubgroupSL3`,
  `Matrix.SpecialLinearGroup.lowerUnitriangularSL3_eq_heisenbergSubgroupSL3`:
  Heisenberg and unitriangular subgroups of `SL(3, ℤ)`.
- `Matrix.SpecialLinearGroup.elementarySubgroup`,
  `Matrix.SpecialLinearGroup.elementarySubgroup_fin_three_le_UT_or_LT`,
  `Matrix.SpecialLinearGroup.map_intCast_zmod_surjective_of_pos`:
  elementary subgroups of `SL(n, ℤ)` and surjectivity of reduction modulo `m > 0`.
- `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.nontrivial_unstableSteinbergGroup_three_int`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.not_commute_gen_zero_one_one_two`,
  `Matrix.SpecialLinearGroup.upperUnitriangularSL3_ne_lowerUnitriangularSL3`:
  nontriviality, non-commutativity, and distinctness witnesses.

## References

* Izhar Oppenheim, *Banach property (T) for $\rm SL_n (\mathbb{Z})$ and its applications*,
  arXiv:2207.04407 (2022) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Algebra.KTheory
open scoped commutatorElement

namespace PaperLib.Algebra.KTheory.UnstableSteinbergGroup

private lemma toSL3_add {i j : Fin 3} (hij : i ≠ j) (r s : ℤ) :
    Matrix.SpecialLinearGroup.transvection hij r *
      Matrix.SpecialLinearGroup.transvection hij s =
      Matrix.SpecialLinearGroup.transvection hij (r + s) :=
  (Matrix.SpecialLinearGroup.transvection_add hij r s).symm

private lemma toSL3_comm {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hil : i ≠ l) (r s : ℤ) :
    Commute (Matrix.SpecialLinearGroup.transvection hij r)
      (Matrix.SpecialLinearGroup.transvection hkl s) :=
  Matrix.SpecialLinearGroup.commute_transvection hij hkl hjk hil.symm r s

private lemma toSL3_chevalley {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (r s : ℤ) :
    ⁅Matrix.SpecialLinearGroup.transvection hij r,
      Matrix.SpecialLinearGroup.transvection hjk s⁆ =
      Matrix.SpecialLinearGroup.transvection hik (r * s) :=
  Matrix.SpecialLinearGroup.commutatorElement_transvection hij hjk hik r s

/-- Canonical homomorphism `St_3(ℤ) →* SL(3, ℤ)` sending each Steinberg generator `gen hij a`
to `Matrix.SpecialLinearGroup.transvection hij a`. -/
def toSL3 : UnstableSteinbergGroup 3 ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  IndexedSteinbergGroup.lift (fun {_ _} hij a ↦ Matrix.SpecialLinearGroup.transvection hij a)
    toSL3_add toSL3_comm toSL3_chevalley

@[simp]
theorem toSL3_gen {i j : Fin 3} (hij : i ≠ j) (a : ℤ) :
    toSL3 (IndexedSteinbergGroup.gen hij a) = Matrix.SpecialLinearGroup.transvection hij a :=
  IndexedSteinbergGroup.lift_gen hij a

/-- The canonical homomorphism `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3 : St_3(ℤ) →*
SL(3, ℤ)` is
surjective. -/
theorem toSL3_surjective : Function.Surjective toSL3 := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top (ι := Fin 3),
    Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  refine ⟨IndexedSteinbergGroup.gen t.hij t.c, ?_⟩
  rw [toSL3_gen]
  exact (Matrix.TransvectionStruct.toSpecialLinearGroup_mk t.hij t.c).symm

/-! ### The six Heisenberg subgroups of `St_3(ℤ)` -/

/-- Given distinct indices `i ≠ k` in `Fin 3`, the unique third index `j : Fin 3` distinct from
both `i` and `k`. -/
def thirdIdx {i k : Fin 3} (hik : i ≠ k) : Fin 3 :=
  match i, k, hik with
  | 0, 1, _ => 2
  | 0, 2, _ => 1
  | 1, 0, _ => 2
  | 1, 2, _ => 0
  | 2, 0, _ => 1
  | 2, 1, _ => 0
  | 0, 0, h => absurd rfl h
  | 1, 1, h => absurd rfl h
  | 2, 2, h => absurd rfl h

/-- `thirdIdx hik` is distinct from the first index `i`. -/
theorem thirdIdx_ne_left {i k : Fin 3} (hik : i ≠ k) : thirdIdx hik ≠ i := by
  fin_cases i <;> fin_cases k
  all_goals first | exact absurd rfl hik | simp [thirdIdx]

/-- `thirdIdx hik` is distinct from the second index `k`. -/
theorem thirdIdx_ne_right {i k : Fin 3} (hik : i ≠ k) : thirdIdx hik ≠ k := by
  fin_cases i <;> fin_cases k
  all_goals first | exact absurd rfl hik | simp [thirdIdx]

/-- Uniqueness of `thirdIdx hik`: any `j : Fin 3` distinct from `i` and `k` equals
`thirdIdx hik`. -/
theorem eq_thirdIdx_of_ne {i j k : Fin 3} (hik : i ≠ k) (hji : j ≠ i) (hjk : j ≠ k) :
    j = thirdIdx hik := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first | exact absurd rfl hik | exact absurd rfl hji | exact absurd rfl hjk | rfl

@[simp]
theorem thirdIdx_zero_two (h : (0 : Fin 3) ≠ 2) : thirdIdx h = 1 := by
  rfl

@[simp]
theorem thirdIdx_two_zero (h : (2 : Fin 3) ≠ 0) : thirdIdx h = 1 := by
  rfl

/-- For distinct indices `i ≠ k` in `Fin 3` with third index `j = thirdIdx hik`, the canonical
homomorphism `TauCeti.HeisenbergGroup ℤ →* UnstableSteinbergGroup 3 ℤ` sending `(x, y, z)` to
`gen j k _ y * gen i j _ x * gen i k hik z`. -/
def heisenbergHom {i k : Fin 3} (hik : i ≠ k) :
    TauCeti.HeisenbergGroup ℤ →* UnstableSteinbergGroup 3 ℤ where
  toFun a :=
    IndexedSteinbergGroup.gen (thirdIdx_ne_right hik) a.y *
      IndexedSteinbergGroup.gen (thirdIdx_ne_left hik).symm a.x *
      IndexedSteinbergGroup.gen hik a.z
  map_one' := by simp
  map_mul' a b := by
    set j := thirdIdx hik
    have hij : i ≠ j := (thirdIdx_ne_left hik).symm
    have hjk : j ≠ k := thirdIdx_ne_right hik
    let X : ℤ → UnstableSteinbergGroup 3 ℤ := IndexedSteinbergGroup.gen hij
    let Y : ℤ → UnstableSteinbergGroup 3 ℤ := IndexedSteinbergGroup.gen hjk
    let Z : ℤ → UnstableSteinbergGroup 3 ℤ := IndexedSteinbergGroup.gen hik
    have hxz : ∀ u v : ℤ, Commute (X u) (Z v) :=
      IndexedSteinbergGroup.commute_gen hij hik hij.symm hik
    have hyz : ∀ u v : ℤ, Commute (Y u) (Z v) :=
      IndexedSteinbergGroup.commute_gen hjk hik hik.symm hjk
    have hxy : X a.x * Y b.y = Y b.y * X a.x * Z (a.x * b.y) := by
      have hc : ⁅X a.x, Y b.y⁆ = Z (a.x * b.y) :=
        IndexedSteinbergGroup.commutatorElement_gen hij hjk hik a.x b.y
      rw [commutatorElement_def] at hc
      calc X a.x * Y b.y
          = (X a.x * Y b.y * (X a.x)⁻¹ * (Y b.y)⁻¹) * Y b.y * X a.x := by group
        _ = Z (a.x * b.y) * Y b.y * X a.x := by rw [hc]
        _ = Y b.y * Z (a.x * b.y) * X a.x := by rw [(hyz b.y (a.x * b.y)).eq]
        _ = Y b.y * X a.x * Z (a.x * b.y) := by
            rw [mul_assoc, (hxz a.x (a.x * b.y)).eq.symm, ← mul_assoc]
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z]
    change Y (a.y + b.y) * X (a.x + b.x) * Z (a.z + b.z + a.x * b.y) =
      Y a.y * X a.x * Z a.z * (Y b.y * X b.x * Z b.z)
    symm
    calc Y a.y * X a.x * Z a.z * (Y b.y * X b.x * Z b.z)
        = Y a.y * X a.x * (Z a.z * Y b.y) * X b.x * Z b.z := by group
      _ = Y a.y * (X a.x * Y b.y) * (Z a.z * X b.x) * Z b.z := by rw [← (hyz b.y a.z).eq]; group
      _ = Y a.y * (Y b.y * X a.x * Z (a.x * b.y)) * (X b.x * Z a.z) * Z b.z := by
          rw [hxy, (hxz b.x a.z).eq]
      _ = Y a.y * Y b.y * X a.x * (Z (a.x * b.y) * X b.x) * (Z a.z * Z b.z) := by group
      _ = (Y a.y * Y b.y) * (X a.x * X b.x) * (Z (a.x * b.y) * (Z a.z * Z b.z)) := by
          rw [← (hxz b.x (a.x * b.y)).eq]; group
      _ = Y (a.y + b.y) * X (a.x + b.x) * Z (a.z + b.z + a.x * b.y) := by
          simp only [X, Y, Z, IndexedSteinbergGroup.gen_mul_gen]; rw [add_comm (a.x * b.y)]

@[simp]
theorem heisenbergHom_apply {i k : Fin 3} (hik : i ≠ k) (a : TauCeti.HeisenbergGroup ℤ) :
    heisenbergHom hik a =
      IndexedSteinbergGroup.gen (thirdIdx_ne_right hik) a.y *
        IndexedSteinbergGroup.gen (thirdIdx_ne_left hik).symm a.x *
        IndexedSteinbergGroup.gen hik a.z := by
  rfl

/-- The Heisenberg subgroup `H̃_{i, k} ≤ UnstableSteinbergGroup 3 ℤ` attached to distinct indices
`i ≠ k`. -/
def heisenbergSubgroup {i k : Fin 3} (hik : i ≠ k) : Subgroup (UnstableSteinbergGroup 3 ℤ) :=
  (heisenbergHom hik).range

/-- Unfolding identity for `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergSubgroup`. -/
theorem heisenbergSubgroup_def {i k : Fin 3} (hik : i ≠ k) :
    heisenbergSubgroup hik = (heisenbergHom hik).range := by
  rfl

@[simp]
theorem mem_heisenbergSubgroup_iff {i k : Fin 3} (hik : i ≠ k)
    {g : UnstableSteinbergGroup 3 ℤ} :
    g ∈ heisenbergSubgroup hik ↔ ∃ a : TauCeti.HeisenbergGroup ℤ, heisenbergHom hik a = g :=
  Iff.rfl

/-- The generator `gen hij a` (`j = thirdIdx hik`) lies in `heisenbergSubgroup hik`. -/
theorem gen_left_mem_heisenbergSubgroup {i k : Fin 3} (hik : i ≠ k) (a : ℤ) :
    IndexedSteinbergGroup.gen (thirdIdx_ne_left hik).symm a ∈ heisenbergSubgroup hik :=
  ⟨⟨a, 0, 0⟩, by simp⟩

/-- The generator `gen hjk b` (`j = thirdIdx hik`) lies in `heisenbergSubgroup hik`. -/
theorem gen_right_mem_heisenbergSubgroup {i k : Fin 3} (hik : i ≠ k) (b : ℤ) :
    IndexedSteinbergGroup.gen (thirdIdx_ne_right hik) b ∈ heisenbergSubgroup hik :=
  ⟨⟨0, b, 0⟩, by simp⟩

/-- The central generator `gen hik c` lies in `heisenbergSubgroup hik`. -/
theorem gen_center_mem_heisenbergSubgroup {i k : Fin 3} (hik : i ≠ k) (c : ℤ) :
    IndexedSteinbergGroup.gen hik c ∈ heisenbergSubgroup hik :=
  ⟨⟨0, 0, c⟩, by simp⟩

end PaperLib.Algebra.KTheory.UnstableSteinbergGroup

namespace Matrix.SpecialLinearGroup

/-! ### Heisenberg and unitriangular subgroups of `SL(3, ℤ)` -/

/-- The canonical Heisenberg embedding `TauCeti.HeisenbergGroup ℤ →* SL(3, ℤ)` attached to
distinct indices `i ≠ k : Fin 3`, defined as
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3.comp
(PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom hik)`. -/
def heisenbergHomSL3 {i k : Fin 3} (hik : i ≠ k) :
    TauCeti.HeisenbergGroup ℤ →* SpecialLinearGroup (Fin 3) ℤ :=
  PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3.comp
    (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom hik)

/-- Unfolding identity for `Matrix.SpecialLinearGroup.heisenbergHomSL3`. -/
theorem heisenbergHomSL3_def {i k : Fin 3} (hik : i ≠ k) :
    heisenbergHomSL3 hik =
      PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3.comp
        (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom hik) := by
  rfl

/-- Composition identity `toSL3.comp (heisenbergHom hik) = heisenbergHomSL3 hik`. -/
theorem _root_.UnstableSteinbergGroup.toSL3_comp_heisenbergHom {i k : Fin 3}
    (hik : i ≠ k) :
    PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3.comp
        (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom hik) =
      heisenbergHomSL3 hik := by
  rfl

@[simp]
theorem heisenbergHomSL3_apply {i k : Fin 3} (hik : i ≠ k) (a : TauCeti.HeisenbergGroup ℤ) :
    heisenbergHomSL3 hik a =
      transvection (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx_ne_right hik) a.y *
        transvection (UnstableSteinbergGroup.thirdIdx_ne_left hik).symm a.x *
        transvection hik a.z := by
  simp [heisenbergHomSL3_def]

/-- Explicit matrix formula for `heisenbergHomSL3 hik a`:
`1 + a.x • E_{i, j} + a.y • E_{j, k} + a.z • E_{i, k}` where
`j = PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx hik`. -/
theorem coe_heisenbergHomSL3 {i k : Fin 3} (hik : i ≠ k) (a : TauCeti.HeisenbergGroup ℤ) :
    (heisenbergHomSL3 hik a : Matrix (Fin 3) (Fin 3) ℤ) =
      1 + Matrix.single i (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx hik) a.x +
        Matrix.single (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx hik) k a.y +
        Matrix.single i k a.z := by
  have hji : PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx hik ≠ i :=
    PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx_ne_left hik
  have hki : k ≠ i := hik.symm
  simp only [heisenbergHomSL3_apply, coe_mul, transvection_coe, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hki,
    Matrix.single_mul_single_of_ne _ _ _ _ hji, Matrix.zero_mul]
  abel

/-- Every Heisenberg embedding `heisenbergHomSL3 hik : TauCeti.HeisenbergGroup ℤ →* SL(3, ℤ)`
is injective. -/
theorem heisenbergHomSL3_injective {i k : Fin 3} (hik : i ≠ k) :
    Function.Injective (heisenbergHomSL3 hik) := by
  intro a b hab
  have hmat : (heisenbergHomSL3 hik a : Matrix (Fin 3) (Fin 3) ℤ) =
      (heisenbergHomSL3 hik b : Matrix (Fin 3) (Fin 3) ℤ) := congrArg Subtype.val hab
  rw [coe_heisenbergHomSL3, coe_heisenbergHomSL3] at hmat
  set j := PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx hik
  have hij : i ≠ j := (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx_ne_left hik).symm
  have hjk : j ≠ k := PaperLib.Algebra.KTheory.UnstableSteinbergGroup.thirdIdx_ne_right hik
  have hx := congrFun (congrFun hmat i) j
  have hy := congrFun (congrFun hmat j) k
  have hz := congrFun (congrFun hmat i) k
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, hij, hij.symm, hjk, hjk.symm,
    hik, and_self, and_false, false_and, ↓reduceIte, zero_add, add_zero] at hx hy hz
  exact TauCeti.HeisenbergGroup.ext hx hy hz

/-- The Heisenberg subgroup `H_{i, k} ≤ SL(3, ℤ)` attached to distinct indices `i ≠ k : Fin 3`. -/
def heisenbergSubgroupSL3 {i k : Fin 3} (hik : i ≠ k) :
    Subgroup (SpecialLinearGroup (Fin 3) ℤ) :=
  (heisenbergHomSL3 hik).range

/-- Unfolding identity for `Matrix.SpecialLinearGroup.heisenbergSubgroupSL3`. -/
theorem heisenbergSubgroupSL3_def {i k : Fin 3} (hik : i ≠ k) :
    heisenbergSubgroupSL3 hik = (heisenbergHomSL3 hik).range := by
  rfl

@[simp]
theorem mem_heisenbergSubgroupSL3_iff {i k : Fin 3} (hik : i ≠ k)
    {g : SpecialLinearGroup (Fin 3) ℤ} :
    g ∈ heisenbergSubgroupSL3 hik ↔ ∃ a : TauCeti.HeisenbergGroup ℤ, heisenbergHomSL3 hik a = g :=
  Iff.rfl

/-- The image of `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergSubgroup hik` under
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3` is `heisenbergSubgroupSL3 hik`. -/
theorem map_toSL3_heisenbergSubgroup {i k : Fin 3} (hik : i ≠ k) :
    (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergSubgroup hik).map
        PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3 =
      heisenbergSubgroupSL3 hik := by
  rw [UnstableSteinbergGroup.heisenbergSubgroup_def, heisenbergSubgroupSL3_def,
    heisenbergHomSL3_def, MonoidHom.range_comp]

/-- Every Heisenberg embedding `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom hik`
into `St_3(ℤ)`
is injective. -/
theorem _root_.PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom_injective {i k : Fin 3}
    (hik : i ≠ k) :
    Function.Injective (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.heisenbergHom hik) :=
  Function.Injective.of_comp (f := PaperLib.Algebra.KTheory.UnstableSteinbergGroup.toSL3)
    (heisenbergHomSL3_injective hik)

private lemma eq_heisenbergHomSL3_zero_two {g : SpecialLinearGroup (Fin 3) ℤ}
    (hbelow : ∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℤ) i j = 0)
    (hdiag : ∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℤ) i i = 1) :
    g = heisenbergHomSL3 (by decide : (0 : Fin 3) ≠ 2) ⟨g 0 1, g 1 2, g 0 2⟩ := by
  ext i j
  rw [coe_heisenbergHomSL3]
  fin_cases i <;> fin_cases j <;>
    simp [hdiag, hbelow 1 0 (by decide), hbelow 2 0 (by decide), hbelow 2 1 (by decide)]

private lemma eq_heisenbergHomSL3_two_zero {g : SpecialLinearGroup (Fin 3) ℤ}
    (habove : ∀ i j : Fin 3, i < j → (g : Matrix (Fin 3) (Fin 3) ℤ) i j = 0)
    (hdiag : ∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℤ) i i = 1) :
    g = heisenbergHomSL3 (by decide : (2 : Fin 3) ≠ 0) ⟨g 2 1, g 1 0, g 2 0⟩ := by
  ext i j
  rw [coe_heisenbergHomSL3]
  fin_cases i <;> fin_cases j <;>
    simp [hdiag, habove 0 1 (by decide), habove 0 2 (by decide), habove 1 2 (by decide)]

private lemma heisenbergHomSL3_zero_two_mem_upper (a : TauCeti.HeisenbergGroup ℤ) :
    (∀ i j : Fin 3, j < i →
        (heisenbergHomSL3 (by decide : (0 : Fin 3) ≠ 2) a : Matrix (Fin 3) (Fin 3) ℤ) i j = 0) ∧
      (∀ i : Fin 3,
        (heisenbergHomSL3 (by decide : (0 : Fin 3) ≠ 2) a : Matrix (Fin 3) (Fin 3) ℤ) i i = 1) := by
  rw [coe_heisenbergHomSL3]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hji ⊢
  · fin_cases i <;> simp

private lemma heisenbergHomSL3_two_zero_mem_lower (a : TauCeti.HeisenbergGroup ℤ) :
    (∀ i j : Fin 3, i < j →
        (heisenbergHomSL3 (by decide : (2 : Fin 3) ≠ 0) a : Matrix (Fin 3) (Fin 3) ℤ) i j = 0) ∧
      (∀ i : Fin 3,
        (heisenbergHomSL3 (by decide : (2 : Fin 3) ≠ 0) a : Matrix (Fin 3) (Fin 3) ℤ) i i = 1) := by
  rw [coe_heisenbergHomSL3]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · fin_cases i <;> simp

/-- The upper unitriangular subgroup of `SL(3, ℤ)`: matrices with `1` on the diagonal and `0`
strictly below the diagonal. -/
def upperUnitriangularSL3 : Subgroup (SpecialLinearGroup (Fin 3) ℤ) where
  carrier := {g : SpecialLinearGroup (Fin 3) ℤ |
    (∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℤ) i j = 0) ∧
    (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℤ) i i = 1)}
  one_mem' := ⟨fun _ _ h ↦ by simp [h.ne'], fun _ ↦ by simp⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    rw [eq_heisenbergHomSL3_zero_two hg₁.1 hg₁.2, eq_heisenbergHomSL3_zero_two hg₂.1 hg₂.2,
      ← map_mul]
    exact heisenbergHomSL3_zero_two_mem_upper _
  inv_mem' {g} hg := by
    rw [eq_heisenbergHomSL3_zero_two hg.1 hg.2, ← map_inv]
    exact heisenbergHomSL3_zero_two_mem_upper _

/-- Unfolding identity for the carrier of `Matrix.SpecialLinearGroup.upperUnitriangularSL3`. -/
theorem upperUnitriangularSL3_def :
    (upperUnitriangularSL3 : Set (SpecialLinearGroup (Fin 3) ℤ)) =
      {g : SpecialLinearGroup (Fin 3) ℤ |
        (∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℤ) i j = 0) ∧
        (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℤ) i i = 1)} := by
  rfl

@[simp]
theorem mem_upperUnitriangularSL3_iff {g : SpecialLinearGroup (Fin 3) ℤ} :
    g ∈ upperUnitriangularSL3 ↔
      (∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℤ) i j = 0) ∧
      (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℤ) i i = 1) :=
  Iff.rfl

/-- The lower unitriangular subgroup of `SL(3, ℤ)`: matrices with `1` on the diagonal and `0`
strictly above the diagonal. -/
def lowerUnitriangularSL3 : Subgroup (SpecialLinearGroup (Fin 3) ℤ) where
  carrier := {g : SpecialLinearGroup (Fin 3) ℤ |
    (∀ i j : Fin 3, i < j → (g : Matrix (Fin 3) (Fin 3) ℤ) i j = 0) ∧
    (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℤ) i i = 1)}
  one_mem' := ⟨fun _ _ h ↦ by simp [h.ne], fun _ ↦ by simp⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    rw [eq_heisenbergHomSL3_two_zero hg₁.1 hg₁.2, eq_heisenbergHomSL3_two_zero hg₂.1 hg₂.2,
      ← map_mul]
    exact heisenbergHomSL3_two_zero_mem_lower _
  inv_mem' {g} hg := by
    rw [eq_heisenbergHomSL3_two_zero hg.1 hg.2, ← map_inv]
    exact heisenbergHomSL3_two_zero_mem_lower _

/-- Unfolding identity for the carrier of `Matrix.SpecialLinearGroup.lowerUnitriangularSL3`. -/
theorem lowerUnitriangularSL3_def :
    (lowerUnitriangularSL3 : Set (SpecialLinearGroup (Fin 3) ℤ)) =
      {g : SpecialLinearGroup (Fin 3) ℤ |
        (∀ i j : Fin 3, i < j → (g : Matrix (Fin 3) (Fin 3) ℤ) i j = 0) ∧
        (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℤ) i i = 1)} := by
  rfl

@[simp]
theorem mem_lowerUnitriangularSL3_iff {g : SpecialLinearGroup (Fin 3) ℤ} :
    g ∈ lowerUnitriangularSL3 ↔
      (∀ i j : Fin 3, i < j → (g : Matrix (Fin 3) (Fin 3) ℤ) i j = 0) ∧
      (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℤ) i i = 1) :=
  Iff.rfl

/-- The upper unitriangular subgroup of `SL(3, ℤ)` coincides with the Heisenberg subgroup
`heisenbergSubgroupSL3 (0 ≠ 2)`. -/
theorem upperUnitriangularSL3_eq_heisenbergSubgroupSL3 :
    upperUnitriangularSL3 = heisenbergSubgroupSL3 (by decide : (0 : Fin 3) ≠ 2) := by
  ext g
  simp only [mem_upperUnitriangularSL3_iff, mem_heisenbergSubgroupSL3_iff]
  refine ⟨fun ⟨hbelow, hdiag⟩ ↦ ⟨⟨g 0 1, g 1 2, g 0 2⟩,
    (eq_heisenbergHomSL3_zero_two hbelow hdiag).symm⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact heisenbergHomSL3_zero_two_mem_upper a

/-- The lower unitriangular subgroup of `SL(3, ℤ)` coincides with the Heisenberg subgroup
`heisenbergSubgroupSL3 (2 ≠ 0)`. -/
theorem lowerUnitriangularSL3_eq_heisenbergSubgroupSL3 :
    lowerUnitriangularSL3 = heisenbergSubgroupSL3 (by decide : (2 : Fin 3) ≠ 0) := by
  ext g
  simp only [mem_lowerUnitriangularSL3_iff, mem_heisenbergSubgroupSL3_iff]
  refine ⟨fun ⟨habove, hdiag⟩ ↦ ⟨⟨g 2 1, g 1 0, g 2 0⟩,
    (eq_heisenbergHomSL3_two_zero habove hdiag).symm⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact heisenbergHomSL3_two_zero_mem_lower a

/-! ### Elementary subgroups of `SL(n, ℤ)` and surjectivity of reduction modulo `m` -/

/-- The elementary one-parameter subgroup of `SL(n, ℤ)` attached to an off-diagonal position
`p = ((i, j), hij)`. -/
def elementarySubgroup (n : ℕ) (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    Subgroup (SpecialLinearGroup (Fin n) ℤ) :=
  (transvectionHom p.property).range

/-- Unfolding identity for `Matrix.SpecialLinearGroup.elementarySubgroup`. -/
theorem elementarySubgroup_def (n : ℕ) (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    elementarySubgroup n p = (transvectionHom p.property).range := by
  rfl

@[simp]
theorem mem_elementarySubgroup_iff {n : ℕ} {p : {p : Fin n × Fin n // p.1 ≠ p.2}}
    {g : SpecialLinearGroup (Fin n) ℤ} :
    g ∈ elementarySubgroup n p ↔ ∃ a : ℤ, transvection p.property a = g := by
  simp only [elementarySubgroup_def, MonoidHom.mem_range, transvectionHom_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩,
    fun ⟨a, ha⟩ ↦ ⟨Multiplicative.ofAdd a, ha⟩⟩

/-- Every elementary one-parameter subgroup of `SL(3, ℤ)` is contained in either
`upperUnitriangularSL3` or `lowerUnitriangularSL3`. -/
theorem elementarySubgroup_fin_three_le_UT_or_LT (p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) :
    elementarySubgroup 3 p ≤ upperUnitriangularSL3 ∨
      elementarySubgroup 3 p ≤ lowerUnitriangularSL3 := by
  rcases lt_or_gt_of_ne p.property with hlt | hgt
  · left
    intro g hg
    obtain ⟨a, rfl⟩ := mem_elementarySubgroup_iff.mp hg
    rw [mem_upperUnitriangularSL3_iff]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · have hne : ¬ (p.val.1 = i ∧ p.val.2 = j) := by rintro ⟨rfl, rfl⟩; exact hlt.asymm hji
      simp [transvection_coe, hji.ne', hne]
    · have hne : ¬ (p.val.1 = i ∧ p.val.2 = i) := by rintro ⟨rfl, h⟩; exact p.property h.symm
      simp [transvection_coe, hne]
  · right
    intro g hg
    obtain ⟨a, rfl⟩ := mem_elementarySubgroup_iff.mp hg
    rw [mem_lowerUnitriangularSL3_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hne : ¬ (p.val.1 = i ∧ p.val.2 = j) := by rintro ⟨rfl, rfl⟩; exact hgt.asymm hij
      simp [transvection_coe, hij.ne, hne]
    · have hne : ¬ (p.val.1 = i ∧ p.val.2 = i) := by rintro ⟨rfl, h⟩; exact p.property h.symm
      simp [transvection_coe, hne]

private def transvectionClosure (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (SpecialLinearGroup (Fin n) R) :=
  Subgroup.closure
    (Set.range (Matrix.TransvectionStruct.toSpecialLinearGroup :
      Matrix.TransvectionStruct (Fin n) R → SpecialLinearGroup (Fin n) R))

private lemma transvection_mem_transvectionClosure {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin n} (hij : i ≠ j) (c : R) :
    transvection hij c ∈ transvectionClosure n R := by
  rw [← Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
  exact Subgroup.subset_closure ⟨⟨i, j, hij, c⟩, rfl⟩

private lemma diag2nUnit_mem_transvectionClosure {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin n} (hij : i ≠ j) (u : Rˣ) :
    diag2nUnit hij u ∈ transvectionClosure n R := by
  rw [diag2nUnit_decompose]
  refine (transvectionClosure n R).mul_mem
    ((transvectionClosure n R).mul_mem
      ((transvectionClosure n R).mul_mem
        ((transvectionClosure n R).mul_mem
          ((transvectionClosure n R).mul_mem ?_ ?_) ?_) ?_) ?_) ?_
  all_goals exact transvection_mem_transvectionClosure _ _

private lemma transvection_mul_apply_entry {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin n} (hij : i ≠ j) (c : R) (B : SpecialLinearGroup (Fin n) R) (a b : Fin n) :
    (transvection hij c * B : SpecialLinearGroup (Fin n) R) a b =
      if a = i then B i b + c * B j b else B a b := by
  have hval : ((transvection hij c * B : SpecialLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) =
      Matrix.transvection i j c * (B : Matrix (Fin n) (Fin n) R) := rfl
  change ((transvection hij c * B : SpecialLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R) a b = _
  rw [hval]
  split_ifs with ha
  · subst ha; rw [Matrix.transvection_mul_apply_same]
  · rw [Matrix.transvection_mul_apply_of_ne (ha := ha)]

private lemma mul_transvection_apply_entry {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin n} (hij : i ≠ j) (c : R) (B : SpecialLinearGroup (Fin n) R) (a b : Fin n) :
    (B * transvection hij c : SpecialLinearGroup (Fin n) R) a b =
      if b = j then B a j + c * B a i else B a b := by
  have hval : ((B * transvection hij c : SpecialLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) =
      (B : Matrix (Fin n) (Fin n) R) * Matrix.transvection i j c := rfl
  change ((B * transvection hij c : SpecialLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R) a b = _
  rw [hval]
  split_ifs with hb
  · subst hb; rw [Matrix.mul_transvection_apply_same]
  · rw [Matrix.mul_transvection_apply_of_ne (hb := hb)]

private def blockEmbedMat {m : ℕ} {R : Type*} [CommRing R] (C : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun a b ↦
    Fin.cases (Fin.cases (1 : R) (fun _ ↦ 0) b)
      (fun i ↦ Fin.cases (0 : R) (fun j ↦ C i j) b) a

private def blockEmbed {m : ℕ} {R : Type*} [CommRing R] :
    SpecialLinearGroup (Fin m) R →* SpecialLinearGroup (Fin (m + 1)) R where
  toFun C :=
    ⟨blockEmbedMat C.val, by
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
      · have hsub : (blockEmbedMat C.val).submatrix Fin.succ (Fin.succAbove 0) = C.val := by
          ext i j; simp [blockEmbedMat, Fin.succAbove_zero]
        rw [hsub, C.property]; simp [blockEmbedMat]
      · intro j _ hj; obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj; simp [blockEmbedMat]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
  map_one' := by
    ext a b
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
      simp [blockEmbedMat, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  map_mul' C₁ C₂ := by
    apply Subtype.ext; ext a b
    change blockEmbedMat (C₁.val * C₂.val) a b = (blockEmbedMat C₁.val * blockEmbedMat C₂.val) a b
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
      simp [blockEmbedMat, Matrix.mul_apply]

private lemma blockEmbed_apply {m : ℕ} {R : Type*} [CommRing R]
    (C : SpecialLinearGroup (Fin m) R) (a b : Fin (m + 1)) :
    blockEmbed C a b = Fin.cases (Fin.cases (1 : R) (fun _ ↦ 0) b)
      (fun i ↦ Fin.cases (0 : R) (fun j ↦ C i j) b) a :=
  rfl

private lemma blockEmbed_mem_transvectionClosure {m : ℕ} {R : Type*} [CommRing R]
    {C : SpecialLinearGroup (Fin m) R} (hC : C ∈ transvectionClosure m R) :
    blockEmbed C ∈ transvectionClosure (m + 1) R := by
  have hle : transvectionClosure m R ≤ (transvectionClosure (m + 1) R).comap blockEmbed := by
    rw [transvectionClosure, Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    change blockEmbed t.toSpecialLinearGroup ∈ transvectionClosure (m + 1) R
    rw [Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
    have heq : blockEmbed (transvection t.hij t.c) =
        transvection ((Fin.succ_injective m).ne t.hij) t.c := by
      ext a b
      rw [blockEmbed_apply]
      refine Fin.cases ?_ (fun i' ↦ ?_) a <;> refine Fin.cases ?_ (fun j' ↦ ?_) b <;>
        simp [transvection_coe, Matrix.one_apply, Matrix.single_apply, Fin.succ_inj,
          Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    rw [heq]
    exact transvection_mem_transvectionClosure _ _
  exact hle hC

private lemma clear_col0_local {m : ℕ} {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (u : Rˣ) (B : SpecialLinearGroup (Fin (m + 1)) R)
    (hB : map φ B = 1) (h00 : B 0 0 = u) :
    ∀ k ≤ m, ∃ L ∈ transvectionClosure (m + 1) R,
      map φ L = 1 ∧ (L * B) 0 0 = u ∧ ∀ i : Fin m, i.val < k → (L * B) i.succ 0 = 0
  | 0, _ => ⟨1, (transvectionClosure (m + 1) R).one_mem, map_one _, by simpa using h00,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
      obtain ⟨L, hL_mem, hL_map, hL00, hLcol⟩ :=
        clear_col0_local φ u B hB h00 k (Nat.le_of_succ_le hk)
      let i₀ : Fin m := ⟨k, hk⟩
      let c : R := -((L * B) i₀.succ 0 * ((u⁻¹ : Rˣ) : R))
      let T : SpecialLinearGroup (Fin (m + 1)) R := transvection (Fin.succ_ne_zero i₀) c
      have hLB_map : map φ (L * B) = 1 := by simp [hL_map, hB]
      have hT_map : map φ T = 1 := by
        have hi0 : φ ((L * B) i₀.succ 0) = 0 := by
          have h := congrFun (congrFun (congrArg Subtype.val hLB_map) i₀.succ) 0
          simp only [map_apply_coe, Matrix.map_apply, coe_one,
            Matrix.one_apply, Fin.succ_ne_zero, ↓reduceIte] at h
          exact h
        have hc0 : φ c = 0 := by
          rw [show c = -((L * B) i₀.succ 0 * ((u⁻¹ : Rˣ) : R)) from rfl,
            map_neg, map_mul, hi0, zero_mul, neg_zero]
        rw [show T = transvection (Fin.succ_ne_zero i₀) c from rfl, map_transvection, hc0,
          transvection_coeff_zero]
      refine ⟨T * L, (transvectionClosure (m + 1) R).mul_mem
        (transvection_mem_transvectionClosure _ _) hL_mem, by simp [hT_map, hL_map], ?_, ?_⟩
      · rw [mul_assoc, transvection_mul_apply_entry]
        simp [(Fin.succ_ne_zero i₀).symm, hL00]
      · intro i hi
        rw [mul_assoc, transvection_mul_apply_entry]
        by_cases heq : i.succ = i₀.succ
        · simp [heq, hL00, c, mul_assoc]
        · simp only [heq, ↓reduceIte]
          have hne : i.val ≠ k := fun h ↦ heq (congrArg Fin.succ (Fin.ext h))
          exact hLcol i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne)

private lemma clear_row0_local {m : ℕ} {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (u : Rˣ) (B : SpecialLinearGroup (Fin (m + 1)) R)
    (hB : map φ B = 1) (h00 : B 0 0 = u) (hcol : ∀ i : Fin m, B i.succ 0 = 0) :
    ∀ k ≤ m, ∃ Rprod ∈ transvectionClosure (m + 1) R,
      map φ Rprod = 1 ∧ (B * Rprod) 0 0 = u ∧
      (∀ i : Fin m, (B * Rprod) i.succ 0 = 0) ∧
      (∀ j : Fin m, j.val < k → (B * Rprod) 0 j.succ = 0)
  | 0, _ => ⟨1, (transvectionClosure (m + 1) R).one_mem, map_one _, by simpa using h00,
      fun i ↦ by simpa using hcol i, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
      obtain ⟨Rprod, hR_mem, hR_map, hR00, hRcol, hRrow⟩ :=
        clear_row0_local φ u B hB h00 hcol k (Nat.le_of_succ_le hk)
      let j₀ : Fin m := ⟨k, hk⟩
      let c : R := -(((u⁻¹ : Rˣ) : R) * (B * Rprod) 0 j₀.succ)
      let T : SpecialLinearGroup (Fin (m + 1)) R := transvection (Fin.succ_ne_zero j₀).symm c
      have hBR_map : map φ (B * Rprod) = 1 := by simp [hR_map, hB]
      have hT_map : map φ T = 1 := by
        have h0j : φ ((B * Rprod) 0 j₀.succ) = 0 := by
          have h := congrFun (congrFun (congrArg Subtype.val hBR_map) 0) j₀.succ
          simp only [map_apply_coe, Matrix.map_apply, coe_one,
            Matrix.one_apply, (Fin.succ_ne_zero j₀).symm, ↓reduceIte] at h
          exact h
        have hc0 : φ c = 0 := by
          rw [show c = -(((u⁻¹ : Rˣ) : R) * (B * Rprod) 0 j₀.succ) from rfl,
            map_neg, map_mul, h0j, mul_zero, neg_zero]
        rw [show T = transvection (Fin.succ_ne_zero j₀).symm c from rfl, map_transvection, hc0,
          transvection_coeff_zero]
      refine ⟨Rprod * T, (transvectionClosure (m + 1) R).mul_mem hR_mem
        (transvection_mem_transvectionClosure _ _), by simp [hR_map, hT_map], ?_, ?_, ?_⟩
      · rw [← mul_assoc, mul_transvection_apply_entry]
        simp [(Fin.succ_ne_zero j₀).symm, hR00]
      · intro i
        rw [← mul_assoc, mul_transvection_apply_entry]
        simp [(Fin.succ_ne_zero j₀).symm, hRcol i]
      · intro j hj
        rw [← mul_assoc, mul_transvection_apply_entry]
        by_cases heq : j.succ = j₀.succ
        · simp only [heq, ↓reduceIte, hR00, c]
          calc (B * Rprod) 0 j₀.succ + -(((u⁻¹ : Rˣ) : R) * (B * Rprod) 0 j₀.succ) * (u : R)
              = (B * Rprod) 0 j₀.succ +
                  -((B * Rprod) 0 j₀.succ * (((u⁻¹ : Rˣ) : R) * (u : R))) := by ring
            _ = 0 := by rw [Units.inv_mul, mul_one, add_neg_cancel]
        · simp only [heq, ↓reduceIte]
          have hne : j.val ≠ k := fun h ↦ heq (congrArg Fin.succ (Fin.ext h))
          exact hRrow j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne)

private lemma mem_transvectionClosure_of_map_eq_one {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) [IsLocalHom φ] :
    ∀ (n : ℕ) (B : SpecialLinearGroup (Fin n) R),
      map φ B = 1 → B ∈ transvectionClosure n R
  | 0, B, _ => by
      have h1 : B = 1 := Subsingleton.elim B 1
      rw [h1]; exact (transvectionClosure 0 R).one_mem
  | m + 1, B, hB => by
      have h00_map : φ (B 0 0) = 1 := by
        have h := congrFun (congrFun (congrArg Subtype.val hB) 0) 0
        simpa [map_apply_coe, Matrix.map_apply] using h
      obtain ⟨u, hu⟩ := (isUnit_map_iff φ (B 0 0)).mp (h00_map ▸ isUnit_one)
      have hu_map : φ (u : R) = 1 := hu.symm ▸ h00_map
      have huinv_map : φ ((u⁻¹ : Rˣ) : R) = 1 := by
        have h := congrArg φ u.inv_mul
        rw [map_mul, map_one, hu_map, mul_one] at h
        exact h
      obtain ⟨L, hL_mem, hL_map, hL00, hLcol⟩ := clear_col0_local φ u B hB hu.symm m le_rfl
      obtain ⟨Rprod, hR_mem, hR_map, hR00, hRcol, hRrow⟩ :=
        clear_row0_local φ u (L * B) (by simp [hL_map, hB]) hL00 (fun i ↦ hLcol i i.isLt) m le_rfl
      set B₂ := L * B * Rprod
      have hB₂_map : map φ B₂ = 1 := by simp [B₂, hL_map, hB, hR_map]
      cases m with
      | zero =>
          have hB₂_one : B₂ = 1 := by
            ext a b
            rw [Fin.eq_zero a, Fin.eq_zero b]
            simpa [Matrix.det_unique] using B₂.property
          have hB_eq : B = L⁻¹ * B₂ * Rprod⁻¹ := by simp [B₂, mul_assoc]
          rw [hB_eq, hB₂_one, mul_one]
          exact (transvectionClosure 1 R).mul_mem
            ((transvectionClosure 1 R).inv_mem hL_mem)
            ((transvectionClosure 1 R).inv_mem hR_mem)
      | succ m' =>
          have h01 : (0 : Fin (m' + 2)) ≠ 1 := Fin.zero_ne_one
          let D : SpecialLinearGroup (Fin (m' + 2)) R := diag2nUnit h01 u⁻¹
          have hD_mem : D ∈ transvectionClosure (m' + 2) R :=
            diag2nUnit_mem_transvectionClosure h01 u⁻¹
          have hD_map : map φ D = 1 := by
            rw [show D = diag2nUnit h01 u⁻¹ from rfl, map_diag2nUnit]
            have hu1 : Units.map (φ : R →* K) u⁻¹ = 1 := Units.ext huinv_map
            rw [hu1, diag2nUnit_one]
          set B₃ := D * B₂
          have hB₃_map : map φ B₃ = 1 := by simp [B₃, hD_map, hB₂_map]
          have hB₃_00 : B₃ 0 0 = 1 := by
            change ((D : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R) *
              (B₂ : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R)) 0 0 = 1
            simp [D, Matrix.diagonal_mul, hR00]
          have hB₃_0j : ∀ j : Fin (m' + 1), B₃ 0 j.succ = 0 := fun j ↦ by
            change ((D : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R) *
              (B₂ : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R)) 0 j.succ = 0
            simp [D, Matrix.diagonal_mul, hRrow j j.isLt]
          have hB₃_i0 : ∀ i : Fin (m' + 1), B₃ i.succ 0 = 0 := fun i ↦ by
            change ((D : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R) *
              (B₂ : Matrix (Fin (m' + 2)) (Fin (m' + 2)) R)) i.succ 0 = 0
            simp [D, Matrix.diagonal_mul, hRcol i]
          have hC_det : (Matrix.of fun i j : Fin (m' + 1) ↦ B₃ i.succ j.succ).det = 1 := by
            change (B₃.val.submatrix Fin.succ Fin.succ).det = 1
            have hdet := B₃.property
            rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m' + 2))] at hdet
            · simpa [Fin.succAbove_zero, hB₃_00] using hdet
            · intro j _ hj; obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj; simp [hB₃_0j j']
            · intro h; exact absurd (Finset.mem_univ _) h
          let C : SpecialLinearGroup (Fin (m' + 1)) R :=
            ⟨Matrix.of fun i j ↦ B₃ i.succ j.succ, hC_det⟩
          have hC_map : map φ C = 1 := by
            ext i j
            have h := congrFun (congrFun (congrArg Subtype.val hB₃_map) i.succ) j.succ
            change φ (B₃ i.succ j.succ) = (1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K) i j
            simpa [map_apply_coe, Matrix.map_apply,
              Matrix.one_apply, Fin.succ_inj] using h
          have hB₃_eq : B₃ = blockEmbed C := by
            ext a b
            rw [blockEmbed_apply]
            refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
            · exact hB₃_00
            · exact hB₃_0j j
            · exact hB₃_i0 i
            · rfl
          have hB₃_mem : B₃ ∈ transvectionClosure (m' + 2) R :=
            hB₃_eq ▸ blockEmbed_mem_transvectionClosure
              (mem_transvectionClosure_of_map_eq_one φ (m' + 1) C hC_map)
          have hB_eq : B = L⁻¹ * (D⁻¹ * B₃) * Rprod⁻¹ := by simp [B₃, B₂, mul_assoc]
          rw [hB_eq]
          exact (transvectionClosure (m' + 2) R).mul_mem
            ((transvectionClosure (m' + 2) R).mul_mem
              ((transvectionClosure (m' + 2) R).inv_mem hL_mem)
              ((transvectionClosure (m' + 2) R).mul_mem
                ((transvectionClosure (m' + 2) R).inv_mem hD_mem) hB₃_mem))
            ((transvectionClosure (m' + 2) R).inv_mem hR_mem)

private lemma transvectionClosure_eq_top_of_localHom {n : ℕ} {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) [IsLocalHom φ] (hφ : Function.Surjective φ) :
    transvectionClosure n R = ⊤ := by
  have hmap_top : (transvectionClosure n R).map (map φ) = ⊤ := by
    rw [eq_top_iff, ← closure_range_toSpecialLinearGroup_eq_top_of_field (ι := Fin n) (K := K),
      Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := hφ t.c
    refine ⟨transvection t.hij c, transvection_mem_transvectionClosure t.hij c, ?_⟩
    rw [map_transvection, hc, Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
  rw [eq_top_iff]
  intro A _
  have hA : map φ A ∈ (transvectionClosure n R).map (map φ) := by rw [hmap_top]; trivial
  obtain ⟨E, hE, hEA⟩ := hA
  have hB_mem : E⁻¹ * A ∈ transvectionClosure n R :=
    mem_transvectionClosure_of_map_eq_one φ n (E⁻¹ * A) (by simp [hEA])
  have hEq : A = E * (E⁻¹ * A) := by group
  rw [hEq]
  exact (transvectionClosure n R).mul_mem hE hB_mem

private lemma transvectionClosure_eq_top_of_ringEquiv {n : ℕ} {R S : Type*} [CommRing R]
    [CommRing S] (e : R ≃+* S) (hS : transvectionClosure n S = ⊤) :
    transvectionClosure n R = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hle : transvectionClosure n S ≤ (transvectionClosure n R).comap (map e.symm.toRingHom) := by
    rw [transvectionClosure, Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    change map e.symm.toRingHom t.toSpecialLinearGroup ∈ transvectionClosure n R
    rw [Matrix.TransvectionStruct.toSpecialLinearGroup_mk, map_transvection]
    exact transvection_mem_transvectionClosure t.hij (e.symm t.c)
  have hmem : map e.symm.toRingHom (map e.toRingHom A) ∈ transvectionClosure n R :=
    hle (hS.symm ▸ Subgroup.mem_top _)
  have hid : map e.symm.toRingHom (map e.toRingHom A) = A := by
    ext i j
    simp [map_apply_coe, Matrix.map_apply]
  exact hid ▸ hmem

private lemma exists_lift_fst_prod {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (hR : transvectionClosure n R = ⊤) (A : SpecialLinearGroup (Fin n) R) :
    ∃ Y ∈ transvectionClosure n (R × S),
      map (RingHom.fst R S) Y = A ∧ map (RingHom.snd R S) Y = 1 := by
  let K : Subgroup (SpecialLinearGroup (Fin n) R) :=
    { carrier := {X | ∃ Y ∈ transvectionClosure n (R × S),
        map (RingHom.fst R S) Y = X ∧ map (RingHom.snd R S) Y = 1}
      one_mem' := ⟨1, (transvectionClosure n (R × S)).one_mem, map_one _, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨Y₁, hY₁, h₁, h₁'⟩ ⟨Y₂, hY₂, h₂, h₂'⟩
        exact ⟨Y₁ * Y₂, (transvectionClosure n (R × S)).mul_mem hY₁ hY₂,
          by simp [h₁, h₂], by simp [h₁', h₂']⟩
      inv_mem' := by
        rintro _ ⟨Y, hY, h₁, h₂⟩
        exact ⟨Y⁻¹, (transvectionClosure n (R × S)).inv_mem hY, by simp [h₁], by simp [h₂]⟩ }
  have hK : K = ⊤ := by
    rw [eq_top_iff, ← hR, transvectionClosure, Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    refine ⟨transvection t.hij (t.c, (0 : S)),
      transvection_mem_transvectionClosure t.hij (t.c, 0), ?_, ?_⟩
    · rw [map_transvection]
      exact (Matrix.TransvectionStruct.toSpecialLinearGroup_mk t.hij t.c).symm
    · simp
  exact (SetLike.ext_iff.mp hK A).mpr (Subgroup.mem_top A)

private lemma transvectionClosure_eq_top_prod {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (hR : transvectionClosure n R = ⊤) (hS : transvectionClosure n S = ⊤) :
    transvectionClosure n (R × S) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  obtain ⟨Y₁, hY₁, hY₁_fst, hY₁_snd⟩ :=
    exists_lift_fst_prod (S := S) hR (map (RingHom.fst R S) M)
  obtain ⟨Z₂, hZ₂, hZ₂_fst, hZ₂_snd⟩ :=
    exists_lift_fst_prod (S := R) hS (map (RingHom.snd R S) M)
  let swap : S × R ≃+* R × S := RingEquiv.prodComm
  let Y₂ := map swap.toRingHom Z₂
  have hY₂ : Y₂ ∈ transvectionClosure n (R × S) := by
    have hle : transvectionClosure n (S × R) ≤
        (transvectionClosure n (R × S)).comap (map swap.toRingHom) := by
      rw [transvectionClosure, Subgroup.closure_le]
      rintro _ ⟨t, rfl⟩
      change map swap.toRingHom t.toSpecialLinearGroup ∈ transvectionClosure n (R × S)
      rw [Matrix.TransvectionStruct.toSpecialLinearGroup_mk, map_transvection]
      exact transvection_mem_transvectionClosure t.hij (swap t.c)
    exact hle hZ₂
  have hY₂_fst : map (RingHom.fst R S) Y₂ = 1 := by
    have hcomp : map (RingHom.fst R S) Y₂ = map (RingHom.snd S R) Z₂ := by
      ext i j; simp [Y₂, swap, map_apply_coe, Matrix.map_apply]
    rw [hcomp, hZ₂_snd]
  have hY₂_snd : map (RingHom.snd R S) Y₂ = map (RingHom.snd R S) M := by
    have hcomp : map (RingHom.snd R S) Y₂ = map (RingHom.fst S R) Z₂ := by
      ext i j; simp [Y₂, swap, map_apply_coe, Matrix.map_apply]
    rw [hcomp, hZ₂_fst]
  have hEq : M = Y₁ * Y₂ := by
    apply Subtype.ext; ext i j
    · have h := congrFun (congrFun (congrArg Subtype.val
          (show map (RingHom.fst R S) M = map (RingHom.fst R S) (Y₁ * Y₂) by
            simp [hY₁_fst, hY₂_fst])) i) j
      simp only [map_apply_coe, Matrix.map_apply,
        RingHom.coe_fst] at h
      exact h
    · have h := congrFun (congrFun (congrArg Subtype.val
          (show map (RingHom.snd R S) M = map (RingHom.snd R S) (Y₁ * Y₂) by
            simp [hY₁_snd, hY₂_snd])) i) j
      simp only [map_apply_coe, Matrix.map_apply,
        RingHom.coe_snd] at h
      exact h
  rw [hEq]
  exact (transvectionClosure n (R × S)).mul_mem hY₁ hY₂

private lemma transvectionClosure_eq_top_zmod_prime_pow (n p d : ℕ) (hp : p.Prime) (hd : 0 < d) :
    transvectionClosure n (ZMod (p ^ d)) = ⊤ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ : ZMod (p ^ d) →+* ZMod p := ZMod.castHom (dvd_pow_self p hd.ne') (ZMod p)
  have hloc : IsLocalHom φ := ⟨fun x hx ↦ by
    have hval : φ x = (x.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact map_natCast φ x.val
    have hne : (x.val : ZMod p) ≠ 0 := by rw [← hval]; exact hx.ne_zero
    have hndvd : ¬ p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).not.mp hne
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).mpr hndvd⟩
  have hsurj : Function.Surjective φ := fun y ↦
    ⟨(y.val : ZMod (p ^ d)), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  exact transvectionClosure_eq_top_of_localHom φ hsurj

private lemma transvectionClosure_eq_top_zmod (n m : ℕ) (hm : 0 < m) :
    transvectionClosure n (ZMod m) = ⊤ := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      by_cases hm1 : m = 1
      · subst hm1
        rw [eq_top_iff]
        intro A _
        have hA : A = 1 := by ext i j; exact Subsingleton.elim _ _
        rw [hA]; exact (transvectionClosure n (ZMod 1)).one_mem
      · let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpm : p ∣ m := Nat.minFac_dvd m
        let d := m.factorization p
        have hd : 0 < d :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp, hpm⟩))
        let a := p ^ d
        let b := m / a
        have hab : a * b = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
        have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm.ne').pow_left d
        have ha_gt : 1 < a := one_lt_pow₀ hp.one_lt hd.ne'
        have hb_pos : 0 < b := by
          rcases Nat.eq_zero_or_pos b with hb0 | hbpos
          · rw [hb0, mul_zero] at hab; exact absurd hab.symm hm.ne'
          · exact hbpos
        by_cases hb1 : b = 1
        · have hma : m = p ^ d := by rw [← hab, hb1, mul_one]
          rw [hma]; exact transvectionClosure_eq_top_zmod_prime_pow n p d hp hd
        · have hblt : b < m := by
            have : b < a * b := lt_mul_of_one_lt_left hb_pos ha_gt
            rwa [hab] at this
          have ha_top := transvectionClosure_eq_top_zmod_prime_pow n p d hp hd
          have hb_top := ih b hblt hb_pos
          rw [← hab]
          exact transvectionClosure_eq_top_of_ringEquiv (ZMod.chineseRemainder hcop)
            (transvectionClosure_eq_top_prod ha_top hb_top)

/-- **Surjectivity of reduction modulo `m`**: for every `n : ℕ` and positive modulus `m > 0`,
reduction modulo `m` induces a surjective group homomorphism
`SL(n, ℤ) →* SL(n, ZMod m)`. -/
theorem map_intCast_zmod_surjective_of_pos (n m : ℕ) (hm : 0 < m) :
    Function.Surjective
      (map (Int.castRingHom (ZMod m)) :
        SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) (ZMod m)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← transvectionClosure_eq_top_zmod n m hm,
    transvectionClosure, Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective t.c
  refine ⟨transvection t.hij k, ?_⟩
  rw [map_transvection, Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
  simpa using congrArg (transvection t.hij) hk

/-! ### Non-degeneracy witnesses -/

/-- Witness that `transvection (0 ≠ 1) 1` lies in `upperUnitriangularSL3`. -/
theorem transvection_zero_one_mem_upperUnitriangularSL3 :
    transvection (by decide : (0 : Fin 3) ≠ 1) (1 : ℤ) ∈ upperUnitriangularSL3 := by
  rw [mem_upperUnitriangularSL3_iff]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [transvection_coe] at hji ⊢
  · fin_cases i <;> simp [transvection_coe]

/-- Witness that `transvection (0 ≠ 1) 1` does not lie in `lowerUnitriangularSL3`. -/
theorem transvection_zero_one_not_mem_lowerUnitriangularSL3 :
    transvection (by decide : (0 : Fin 3) ≠ 1) (1 : ℤ) ∉ lowerUnitriangularSL3 := by
  intro hmem
  have h01 := (mem_lowerUnitriangularSL3_iff.mp hmem).1 0 1 (by decide)
  simp at h01

/-- Witness that `transvection (1 ≠ 0) 1` lies in `lowerUnitriangularSL3`. -/
theorem transvection_one_zero_mem_lowerUnitriangularSL3 :
    transvection (by decide : (1 : Fin 3) ≠ 0) (1 : ℤ) ∈ lowerUnitriangularSL3 := by
  rw [mem_lowerUnitriangularSL3_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [transvection_coe] at hij ⊢
  · fin_cases i <;> simp [transvection_coe]

/-- Witness that `transvection (1 ≠ 0) 1` does not lie in `upperUnitriangularSL3`. -/
theorem transvection_one_zero_not_mem_upperUnitriangularSL3 :
    transvection (by decide : (1 : Fin 3) ≠ 0) (1 : ℤ) ∉ upperUnitriangularSL3 := by
  intro hmem
  have h10 := (mem_upperUnitriangularSL3_iff.mp hmem).1 1 0 (by decide)
  simp at h10

/-- The upper and lower unitriangular subgroups of `SL(3, ℤ)` are distinct. -/
theorem upperUnitriangularSL3_ne_lowerUnitriangularSL3 :
    upperUnitriangularSL3 ≠ lowerUnitriangularSL3 := fun h ↦
  transvection_zero_one_not_mem_lowerUnitriangularSL3
    (h ▸ transvection_zero_one_mem_upperUnitriangularSL3)

end Matrix.SpecialLinearGroup

namespace PaperLib.Algebra.KTheory.UnstableSteinbergGroup

/-- `UnstableSteinbergGroup 3 ℤ` is nontrivial: `gen (0 ≠ 1) 1 ≠ 1`. -/
theorem nontrivial_unstableSteinbergGroup_three_int :
    Nontrivial (UnstableSteinbergGroup 3 ℤ) := by
  refine ⟨⟨IndexedSteinbergGroup.gen (by decide : (0 : Fin 3) ≠ 1) 1, 1, fun h ↦ ?_⟩⟩
  have hSL : toSL3 (IndexedSteinbergGroup.gen (by decide : (0 : Fin 3) ≠ 1) 1) = toSL3 1 :=
    congrArg toSL3 h
  rw [toSL3_gen, map_one] at hSL
  have h01 := congrFun (congrFun (congrArg Subtype.val hSL) 0) 1
  simp at h01

/-- `Nontrivial` typeclass instance for `UnstableSteinbergGroup 3 ℤ`. -/
instance instNontrivialThreeInt : Nontrivial (UnstableSteinbergGroup 3 ℤ) :=
  nontrivial_unstableSteinbergGroup_three_int

/-- `UnstableSteinbergGroup 3 ℤ` is non-abelian: `gen (0 ≠ 1) 1` and `gen (1 ≠ 2) 1` do not
commute. -/
theorem not_commute_gen_zero_one_one_two :
    ¬ Commute (IndexedSteinbergGroup.gen (by decide : (0 : Fin 3) ≠ 1) (1 : ℤ))
      (IndexedSteinbergGroup.gen (by decide : (1 : Fin 3) ≠ 2) (1 : ℤ)) := by
  intro hcomm
  have h1 : ⁅IndexedSteinbergGroup.gen (by decide : (0 : Fin 3) ≠ 1) (1 : ℤ),
      IndexedSteinbergGroup.gen (by decide : (1 : Fin 3) ≠ 2) (1 : ℤ)⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr hcomm
  rw [IndexedSteinbergGroup.commutatorElement_gen (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2), one_mul] at h1
  have hSL : toSL3 (IndexedSteinbergGroup.gen (by decide : (0 : Fin 3) ≠ 2) (1 : ℤ)) = toSL3 1 :=
    congrArg toSL3 h1
  rw [toSL3_gen, map_one] at hSL
  have h02 := congrFun (congrFun (congrArg Subtype.val hSL) 0) 2
  simp at h02

/-- Non-commutativity witness for `UnstableSteinbergGroup 3 ℤ`. -/
theorem exists_mul_ne_mul_comm :
    ∃ a b : UnstableSteinbergGroup 3 ℤ, a * b ≠ b * a :=
  ⟨IndexedSteinbergGroup.gen (by decide : (0 : Fin 3) ≠ 1) 1,
    IndexedSteinbergGroup.gen (by decide : (1 : Fin 3) ≠ 2) 1,
    not_commute_gen_zero_one_one_two⟩

end PaperLib.Algebra.KTheory.UnstableSteinbergGroup
