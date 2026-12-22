module

public import PaperLib.LinearAlgebra.NearVectorSpace.ScalarGroup
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Dickson Coupling Near-Fields

Construction of Dickson left near-fields by twisting multiplication on a division ring via a
Dickson coupling, the subgroup-parity construction of Dickson couplings, characterization of
their distributive locus, and the classical proper finite Dickson near-field of order `9`:

1. **Dickson couplings (`DicksonCoupling`)**: maps `φ : D → D ≃+* D` on a division ring `D`
   satisfying `φ 0 = RingEquiv.refl D` and the cocycle law `φ (x * φ x y) z = φ x (φ y z)` for
   `x ≠ 0`, `y ≠ 0` (which forces `φ 1 = RingEquiv.refl D`).
2. **Subgroup-parity couplings (`DicksonCoupling.ofSubgroup`)**: given an involutive ring
   automorphism `ψ : D ≃+* D` and a subgroup `H ≤ Dˣ` preserved by `ψ` such that any product of
   two elements outside `H` lies in `H`, the parity map sending `0` and elements of `H` to
   `RingEquiv.refl D` and elements outside `H` to `ψ` forms a `DicksonCoupling`.
3. **Dickson near-fields (`DicksonNearField`)**: the carrier wrapper `DicksonNearField φ` equipped
   with addition from `D`, twisted multiplication `a * b = ⟨a.val * φ a.val b.val⟩`, and
   twisted inversion `a⁻¹ = ⟨(φ a.val).symm a.val⁻¹⟩`, forming a `LeftNearField` whenever
   `DicksonCoupling φ` holds, together with a characterization of its distributive elements.
4. **Order-9 witness (`DicksonNearField.F9NearField`)**: over
   `F9 := QuadraticAlgebra (ZMod 3) (-1) 0` with conjugation `ψ(z) = z ^ 3` and the index-`2`
   subgroup of squares `H ≤ F9ˣ`, the resulting Dickson near-field of cardinality `9` is a genuine
   left near-field that fails right distributivity and whose distributive locus equals the prime
   subfield `ZMod 3`.

All results are proved under standard Lean axioms.

## Main declarations

- `DicksonCoupling`, `DicksonCoupling.map_zero_apply`, `DicksonCoupling.map_one`,
  `DicksonCoupling.map_one_apply`
- `DicksonCoupling.couplingOfSubgroup`, `DicksonCoupling.couplingOfSubgroup_zero`,
  `DicksonCoupling.couplingOfSubgroup_of_mem`, `DicksonCoupling.couplingOfSubgroup_of_notMem`,
  `DicksonCoupling.couplingOfSubgroup_unit_of_mem`,
  `DicksonCoupling.couplingOfSubgroup_unit_of_notMem`, `DicksonCoupling.ofSubgroup`
- `DicksonNearField`, `DicksonNearField.ext`, `DicksonNearField.equiv`,
  `DicksonNearField.addEquiv`, `DicksonNearField.map_inv_val`,
  `DicksonNearField.instLeftNearField`
- `DicksonNearField.isDistributiveElem_of_forall_apply`,
  `DicksonNearField.apply_eq_of_isDistributiveElem`,
  `DicksonNearField.apply_eq_of_exists_add_refl`,
  `DicksonNearField.isDistributiveElem_couplingOfSubgroup_iff`
- `DicksonNearField.F9`, `DicksonNearField.f9Squares`, `DicksonNearField.f9Coupling`,
  `DicksonNearField.F9NearField`, `DicksonNearField.f9NearFieldLeftNearField`,
  `DicksonNearField.f9NearField_card`, `DicksonNearField.f9NearField_not_right_distrib`,
  `DicksonNearField.f9NearField_isDistributiveElem_iff`

## References

* Leandro Boonzaaier, Sophie Marques, Daniella Moore, *Distributive decomposition of near-vector
  spaces*, arXiv:2407.17134 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Dickson couplings and the subgroup-parity construction -/

/-- A Dickson coupling on a division ring `D` is a map `φ : D → D ≃+* D` sending `0` to
`RingEquiv.refl D` and satisfying the multiplicative cocycle condition
`φ (x * φ x y) z = φ x (φ y z)` for all nonzero `x, y : D` and all `z : D`. -/
class DicksonCoupling {D : Type*} [DivisionRing D] (φ : D → D ≃+* D) : Prop where
  /-- Conventional totalization at zero: `φ 0` is the identity automorphism. -/
  map_zero : φ 0 = RingEquiv.refl D
  /-- The Dickson coupling cocycle identity on nonzero scalars. -/
  coupling : ∀ ⦃x y : D⦄, x ≠ 0 → y ≠ 0 → ∀ z : D, φ (x * φ x y) z = φ x (φ y z)

namespace DicksonCoupling

section CouplingAPI

variable {D : Type*} [DivisionRing D] (φ : D → D ≃+* D) [DicksonCoupling φ]

/-- Under a Dickson coupling `φ`, `φ 0` acts as the identity on every element of `D`. -/
@[simp]
theorem map_zero_apply (z : D) : φ 0 z = z := by
  rw [DicksonCoupling.map_zero (φ := φ), RingEquiv.refl_apply]

/-- Under any Dickson coupling `φ`, the multiplicative identity `1` maps to `RingEquiv.refl D`. -/
theorem map_one : φ 1 = RingEquiv.refl D := by
  ext z
  have hc := DicksonCoupling.coupling (φ := φ) one_ne_zero one_ne_zero z
  rw [_root_.map_one (φ 1), mul_one] at hc
  exact ((φ 1).injective hc).symm

/-- Under a Dickson coupling `φ`, `φ 1` acts as the identity on every element of `D`. -/
@[simp]
theorem map_one_apply (z : D) : φ 1 z = z := by
  rw [DicksonCoupling.map_one (φ := φ), RingEquiv.refl_apply]

end CouplingAPI

section SubgroupParity

variable {D : Type*} [DivisionRing D]

/-- The subgroup-parity coupling map `D → D ≃+* D` associated with a ring automorphism
`ψ : D ≃+* D` and a subgroup `H ≤ Dˣ`: elements of `H` (and `0`) map to `RingEquiv.refl D`,
while nonzero elements outside `H` map to `ψ`. -/
noncomputable def couplingOfSubgroup (ψ : D ≃+* D) (H : Subgroup Dˣ) (x : D) : D ≃+* D := by
  classical
  exact if hx : x = 0 then RingEquiv.refl D
    else if Units.mk0 x hx ∈ H then RingEquiv.refl D else ψ

/-- The subgroup-parity coupling sends `0` to `RingEquiv.refl D`. -/
@[simp]
theorem couplingOfSubgroup_zero (ψ : D ≃+* D) (H : Subgroup Dˣ) :
    couplingOfSubgroup ψ H 0 = RingEquiv.refl D := by
  classical
  change (if hx : (0 : D) = 0 then RingEquiv.refl D
    else if Units.mk0 0 hx ∈ H then RingEquiv.refl D else ψ) = _
  simp

/-- A nonzero scalar whose unit lies in `H` maps under `couplingOfSubgroup ψ H` to
`RingEquiv.refl D`. -/
theorem couplingOfSubgroup_of_mem {ψ : D ≃+* D} {H : Subgroup Dˣ} {x : D}
    (hx : x ≠ 0) (hxH : Units.mk0 x hx ∈ H) :
    couplingOfSubgroup ψ H x = RingEquiv.refl D := by
  classical
  change (if h : x = 0 then RingEquiv.refl D
    else if Units.mk0 x h ∈ H then RingEquiv.refl D else ψ) = _
  simp [hx, hxH]

/-- A nonzero scalar whose unit lies outside `H` maps under `couplingOfSubgroup ψ H` to `ψ`. -/
theorem couplingOfSubgroup_of_notMem {ψ : D ≃+* D} {H : Subgroup Dˣ} {x : D}
    (hx : x ≠ 0) (hxH : Units.mk0 x hx ∉ H) :
    couplingOfSubgroup ψ H x = ψ := by
  classical
  change (if h : x = 0 then RingEquiv.refl D
    else if Units.mk0 x h ∈ H then RingEquiv.refl D else ψ) = _
  simp [hx, hxH]

/-- A unit `u ∈ H` maps under `couplingOfSubgroup ψ H` to `RingEquiv.refl D`. -/
theorem couplingOfSubgroup_unit_of_mem {ψ : D ≃+* D} {H : Subgroup Dˣ} {u : Dˣ}
    (hu : u ∈ H) : couplingOfSubgroup ψ H (u : D) = RingEquiv.refl D :=
  couplingOfSubgroup_of_mem u.ne_zero (by simpa using hu)

/-- A unit `u ∉ H` maps under `couplingOfSubgroup ψ H` to `ψ`. -/
theorem couplingOfSubgroup_unit_of_notMem {ψ : D ≃+* D} {H : Subgroup Dˣ} {u : Dˣ}
    (hu : u ∉ H) : couplingOfSubgroup ψ H (u : D) = ψ :=
  couplingOfSubgroup_of_notMem u.ne_zero (by simpa using hu)

/-- Constructor for `DicksonCoupling` from an involutive ring automorphism `ψ` and a
`ψ`-invariant subgroup `H ≤ Dˣ` in which the product of any two non-members lies in `H`. -/
theorem ofSubgroup (ψ : D ≃+* D) (hψ : ∀ x : D, ψ (ψ x) = x) (H : Subgroup Dˣ)
    (hH_index : ∀ ⦃u v : Dˣ⦄, u ∉ H → v ∉ H → u * v ∈ H)
    (hH_pres : ∀ u : Dˣ, Units.map ψ.toMonoidHom u ∈ H ↔ u ∈ H) :
    DicksonCoupling (couplingOfSubgroup ψ H) where
  map_zero := couplingOfSubgroup_zero ψ H
  coupling x y hx hy z := by
    let ux : Dˣ := Units.mk0 x hx
    let uy : Dˣ := Units.mk0 y hy
    by_cases hux : ux ∈ H <;> by_cases huy : uy ∈ H
    · have hφx : couplingOfSubgroup ψ H x = RingEquiv.refl D :=
        couplingOfSubgroup_of_mem hx hux
      have hφy : couplingOfSubgroup ψ H y = RingEquiv.refl D :=
        couplingOfSubgroup_of_mem hy huy
      have hxy : x * couplingOfSubgroup ψ H x y ≠ 0 := by
        rw [hφx, RingEquiv.refl_apply]
        exact mul_ne_zero hx hy
      have huxy : Units.mk0 (x * couplingOfSubgroup ψ H x y) hxy ∈ H := by
        have hmem : ux * uy ∈ H := H.mul_mem hux huy
        convert hmem using 1
        ext
        simp [hφx, ux, uy]
      rw [couplingOfSubgroup_of_mem hxy huxy, hφx, hφy]
      simp
    · have hφx : couplingOfSubgroup ψ H x = RingEquiv.refl D :=
        couplingOfSubgroup_of_mem hx hux
      have hφy : couplingOfSubgroup ψ H y = ψ :=
        couplingOfSubgroup_of_notMem hy huy
      have hxy : x * couplingOfSubgroup ψ H x y ≠ 0 := by
        rw [hφx, RingEquiv.refl_apply]
        exact mul_ne_zero hx hy
      have huxy : Units.mk0 (x * couplingOfSubgroup ψ H x y) hxy ∉ H := by
        have heq : Units.mk0 (x * couplingOfSubgroup ψ H x y) hxy = ux * uy := by
          ext
          simp [hφx, ux, uy]
        rw [heq, H.mul_mem_cancel_left hux]
        exact huy
      rw [couplingOfSubgroup_of_notMem hxy huxy, hφx, hφy]
      rfl
    · have hφx : couplingOfSubgroup ψ H x = ψ :=
        couplingOfSubgroup_of_notMem hx hux
      have hφy : couplingOfSubgroup ψ H y = RingEquiv.refl D :=
        couplingOfSubgroup_of_mem hy huy
      have hψy : ψ y ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr hy
      have hxy : x * couplingOfSubgroup ψ H x y ≠ 0 := by
        rw [hφx]
        exact mul_ne_zero hx hψy
      have hψuy : Units.map ψ.toMonoidHom uy ∈ H := (hH_pres uy).mpr huy
      have huxy : Units.mk0 (x * couplingOfSubgroup ψ H x y) hxy ∉ H := by
        have heq : Units.mk0 (x * couplingOfSubgroup ψ H x y) hxy =
            ux * Units.map ψ.toMonoidHom uy := by
          ext
          simp [hφx, ux, uy]
        rw [heq, H.mul_mem_cancel_right hψuy]
        exact hux
      rw [couplingOfSubgroup_of_notMem hxy huxy, hφx, hφy]
      rfl
    · have hφx : couplingOfSubgroup ψ H x = ψ :=
        couplingOfSubgroup_of_notMem hx hux
      have hφy : couplingOfSubgroup ψ H y = ψ :=
        couplingOfSubgroup_of_notMem hy huy
      have hψy : ψ y ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr hy
      have hxy : x * couplingOfSubgroup ψ H x y ≠ 0 := by
        rw [hφx]
        exact mul_ne_zero hx hψy
      have hψuy : Units.map ψ.toMonoidHom uy ∉ H := by
        rw [hH_pres]
        exact huy
      have huxy : Units.mk0 (x * couplingOfSubgroup ψ H x y) hxy ∈ H := by
        have heq : Units.mk0 (x * couplingOfSubgroup ψ H x y) hxy =
            ux * Units.map ψ.toMonoidHom uy := by
          ext
          simp [hφx, ux, uy]
        rw [heq]
        exact hH_index hux hψuy
      rw [couplingOfSubgroup_of_mem hxy huxy, hφx, hφy, RingEquiv.refl_apply]
      exact (hψ z).symm

end SubgroupParity

end DicksonCoupling

/-! ### 2. Dickson near-fields and their left near-field structure -/

/-- The carrier type of the Dickson near-field associated with `φ : D → D ≃+* D`,
with addition inherited from `D` and twisted multiplication `a * b = ⟨a.val * φ a.val b.val⟩`. -/
structure DicksonNearField {D : Type*} [Mul D] [Add D] (φ : D → D ≃+* D) where
  /-- The underlying scalar element in `D`. -/
  val : D

namespace DicksonNearField

/-- Two elements of `DicksonNearField φ` are equal when their underlying scalars agree. -/
@[ext]
theorem ext {D : Type*} [Mul D] [Add D] {φ : D → D ≃+* D} {a b : DicksonNearField φ}
    (h : a.val = b.val) : a = b := by
  cases a
  cases b
  congr

/-- Canonical bijection between `DicksonNearField φ` and its underlying carrier `D`. -/
def equiv {D : Type*} [Mul D] [Add D] (φ : D → D ≃+* D) : DicksonNearField φ ≃ D where
  toFun a := a.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply {D : Type*} [Mul D] [Add D] (φ : D → D ≃+* D) (a : DicksonNearField φ) :
    equiv φ a = a.val := by
  rfl

@[simp, grind =]
theorem equiv_symm_apply {D : Type*} [Mul D] [Add D] (φ : D → D ≃+* D) (x : D) :
    (equiv φ).symm x = ⟨x⟩ := by
  rfl

section Operations

variable {D : Type*} [DivisionRing D] {φ : D → D ≃+* D}

/-- Additive identity on `DicksonNearField φ`. -/
instance instZero : Zero (DicksonNearField φ) :=
  ⟨⟨0⟩⟩

/-- Multiplicative identity on `DicksonNearField φ`. -/
instance instOne : One (DicksonNearField φ) :=
  ⟨⟨1⟩⟩

/-- Addition on `DicksonNearField φ` inherited from `D`. -/
instance instAdd : Add (DicksonNearField φ) :=
  ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

/-- Additive negation on `DicksonNearField φ` inherited from `D`. -/
instance instNeg : Neg (DicksonNearField φ) :=
  ⟨fun a ↦ ⟨-a.val⟩⟩

/-- Subtraction on `DicksonNearField φ` inherited from `D`. -/
instance instSub : Sub (DicksonNearField φ) :=
  ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

/-- Natural-number scalar multiplication on `DicksonNearField φ` inherited from `D`. -/
instance instSMulNat : SMul ℕ (DicksonNearField φ) :=
  ⟨fun n a ↦ ⟨n • a.val⟩⟩

/-- Integer scalar multiplication on `DicksonNearField φ` inherited from `D`. -/
instance instSMulInt : SMul ℤ (DicksonNearField φ) :=
  ⟨fun k a ↦ ⟨k • a.val⟩⟩

/-- Twisted multiplication `a * b := ⟨a.val * φ a.val b.val⟩` on `DicksonNearField φ`. -/
instance instMul : Mul (DicksonNearField φ) :=
  ⟨fun a b ↦ ⟨a.val * φ a.val b.val⟩⟩

/-- Twisted multiplicative inverse `a⁻¹ := ⟨(φ a.val).symm a.val⁻¹⟩` on `DicksonNearField φ`. -/
instance instInv : Inv (DicksonNearField φ) :=
  ⟨fun a ↦ ⟨(φ a.val).symm a.val⁻¹⟩⟩

/-- Twisted division `a / b := a * b⁻¹` on `DicksonNearField φ`. -/
instance instDiv : Div (DicksonNearField φ) :=
  ⟨fun a b ↦ a * b⁻¹⟩

/-- Additive commutative group structure on `DicksonNearField φ` inherited from `D`. -/
instance instAddCommGroup : AddCommGroup (DicksonNearField φ) where
  add := (· + ·)
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero := 0
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := ext (zero_nsmul a.val)
  nsmul_succ n a := ext (succ_nsmul a.val n)
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  zsmul := (· • ·)
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)

/-- Every `DicksonNearField φ` over a division ring `D` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial (DicksonNearField φ) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := D) (congrArg DicksonNearField.val h)⟩⟩

@[simp, grind =]
theorem zero_val : (0 : DicksonNearField φ).val = 0 :=
  rfl

@[simp, grind =]
theorem one_val : (1 : DicksonNearField φ).val = 1 :=
  rfl

@[simp, grind =]
theorem add_val (a b : DicksonNearField φ) : (a + b).val = a.val + b.val :=
  rfl

@[simp, grind =]
theorem neg_val (a : DicksonNearField φ) : (-a).val = -a.val :=
  rfl

@[simp, grind =]
theorem sub_val (a b : DicksonNearField φ) : (a - b).val = a.val - b.val :=
  rfl

@[simp, grind =]
theorem nsmul_val (n : ℕ) (a : DicksonNearField φ) : (n • a).val = n • a.val :=
  rfl

@[simp, grind =]
theorem zsmul_val (k : ℤ) (a : DicksonNearField φ) : (k • a).val = k • a.val :=
  rfl

@[simp, grind =]
theorem mul_val (a b : DicksonNearField φ) : (a * b).val = a.val * φ a.val b.val :=
  rfl

@[simp, grind =]
theorem inv_val (a : DicksonNearField φ) : a⁻¹.val = (φ a.val).symm a.val⁻¹ :=
  rfl

@[simp, grind =]
theorem div_val (a b : DicksonNearField φ) :
    (a / b).val = a.val * φ a.val ((φ b.val).symm b.val⁻¹) :=
  rfl

/-- Canonical additive isomorphism between `DicksonNearField φ` and `D`. -/
def addEquiv (φ : D → D ≃+* D) : DicksonNearField φ ≃+ D where
  toEquiv := equiv φ
  map_add' _ _ := rfl

@[simp, grind =]
theorem addEquiv_apply (a : DicksonNearField φ) : addEquiv φ a = a.val := by
  rfl

@[simp, grind =]
theorem addEquiv_symm_apply (x : D) : (addEquiv φ).symm x = ⟨x⟩ := by
  rfl

theorem eq_zero_iff_val {a : DicksonNearField φ} : a = 0 ↔ a.val = 0 :=
  ⟨fun h ↦ by simp [h], fun h ↦ ext (by simpa using h)⟩

theorem ne_zero_iff_val {a : DicksonNearField φ} : a ≠ 0 ↔ a.val ≠ 0 :=
  eq_zero_iff_val.not

end Operations

section LeftNearFieldSection

variable {D : Type*} [DivisionRing D] {φ : D → D ≃+* D}

/-- For a Dickson coupling `φ` and any `x ≠ 0`, `φ` sends `(φ x).symm x⁻¹` (the underlying scalar
of `⟨x⟩⁻¹`) to `(φ x).symm`. -/
theorem map_inv_val (φ : D → D ≃+* D) [DicksonCoupling φ] (x : D) (hx : x ≠ 0) :
    φ ((φ x).symm x⁻¹) = (φ x).symm := by
  have hy : (φ x).symm x⁻¹ ≠ 0 :=
    (map_ne_zero_iff (φ x).symm (φ x).symm.injective).mpr (inv_ne_zero hx)
  ext z
  have hc := DicksonCoupling.coupling (φ := φ) hx hy z
  rw [RingEquiv.apply_symm_apply, mul_inv_cancel₀ hx, DicksonCoupling.map_one_apply] at hc
  exact ((φ x).symm_apply_eq.mpr hc).symm

/-- Every Dickson coupling `φ : D → D ≃+* D` induces a `LeftNearField` structure on
`DicksonNearField φ`. -/
instance instLeftNearField (φ : D → D ≃+* D) [DicksonCoupling φ] :
    LeftNearField (DicksonNearField φ) where
  toAddCommGroup := instAddCommGroup
  mul := (· * ·)
  mul_assoc a b c := by
    ext
    simp only [mul_val]
    by_cases ha : a.val = 0
    · simp [ha]
    · by_cases hb : b.val = 0
      · simp [hb]
      · rw [map_mul, mul_assoc, DicksonCoupling.coupling ha hb c.val]
  one := 1
  one_mul a := by ext; simp
  mul_one a := by ext; simp
  zero_mul a := by ext; simp
  mul_zero a := by ext; simp
  exists_pair_ne := instNontrivial.exists_pair_ne
  inv := (·⁻¹)
  div := (· / ·)
  div_eq_mul_inv _ _ := rfl
  inv_zero := by ext; simp
  mul_inv_cancel a ha := by
    ext
    have ha' : a.val ≠ 0 := ne_zero_iff_val.mp ha
    simp [ha']
  left_distrib a b c := by
    ext
    simp [map_add, _root_.left_distrib]

/-! ### 3. Distributive locus of a Dickson near-field -/

/-- Any scalar `γ : D` fixed by every automorphism `φ x` yields a distributive element `⟨γ⟩` of
`DicksonNearField φ`. -/
theorem isDistributiveElem_of_forall_apply {γ : D} (hγ : ∀ x : D, φ x γ = γ) :
    LeftNearField.IsDistributiveElem (DicksonNearField φ) ⟨γ⟩ := by
  intro a b
  ext
  simp [mul_val, add_val, hγ, _root_.add_mul]

/-- If `⟨γ⟩` is distributive in `DicksonNearField φ` and `x, y : D` satisfy `y ≠ 0`,
`φ x = RingEquiv.refl D`, and `φ (x + y) = RingEquiv.refl D`, then `φ y γ = γ`. -/
theorem apply_eq_of_isDistributiveElem {γ x y : D}
    (hγ : LeftNearField.IsDistributiveElem (DicksonNearField φ) ⟨γ⟩)
    (hy : y ≠ 0) (hx : φ x = RingEquiv.refl D) (hxy : φ (x + y) = RingEquiv.refl D) :
    φ y γ = γ := by
  have hd := congrArg DicksonNearField.val (hγ ⟨x⟩ ⟨y⟩)
  simp only [add_val, mul_val, hxy, hx, RingEquiv.refl_apply, _root_.add_mul] at hd
  exact (mul_left_cancel₀ hy (add_left_cancel hd)).symm

/-- Existential witness formulation of `apply_eq_of_isDistributiveElem`. -/
theorem apply_eq_of_exists_add_refl {γ y : D}
    (hγ : LeftNearField.IsDistributiveElem (DicksonNearField φ) ⟨γ⟩)
    (hy : y ≠ 0)
    (hex : ∃ x : D, x ≠ 0 ∧ x + y ≠ 0 ∧
      φ x = RingEquiv.refl D ∧ φ (x + y) = RingEquiv.refl D) :
    φ y γ = γ := by
  rcases hex with ⟨x, _, _, hx, hxy⟩
  exact apply_eq_of_isDistributiveElem hγ hy hx hxy

/-- For a subgroup-parity coupling `couplingOfSubgroup ψ H` admitting elements `x ∈ H`, `y ∉ H`
with `x + y ∈ H`, an element `⟨γ⟩` is distributive in the resulting Dickson near-field if and
only if `ψ γ = γ`. -/
theorem isDistributiveElem_couplingOfSubgroup_iff {ψ : D ≃+* D} {H : Subgroup Dˣ}
    (h_wit : ∃ x y : D, ∃ (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0),
      Units.mk0 x hx ∈ H ∧ Units.mk0 y hy ∉ H ∧ Units.mk0 (x + y) hxy ∈ H)
    {γ : D} :
    LeftNearField.IsDistributiveElem
      (DicksonNearField (DicksonCoupling.couplingOfSubgroup ψ H)) ⟨γ⟩ ↔ ψ γ = γ := by
  constructor
  · intro hγ
    rcases h_wit with ⟨x, y, hx, hy, hxy, hxH, hyH, hxyH⟩
    have hφx := DicksonCoupling.couplingOfSubgroup_of_mem (ψ := ψ) hx hxH
    have hφxy := DicksonCoupling.couplingOfSubgroup_of_mem (ψ := ψ) hxy hxyH
    have hφy := DicksonCoupling.couplingOfSubgroup_of_notMem (ψ := ψ) hy hyH
    have hres := apply_eq_of_isDistributiveElem hγ hy hφx hφxy
    rwa [hφy] at hres
  · intro hψγ
    refine isDistributiveElem_of_forall_apply fun z ↦ ?_
    by_cases hz : z = 0
    · simp [hz]
    · by_cases hzH : Units.mk0 z hz ∈ H
      · rw [DicksonCoupling.couplingOfSubgroup_of_mem hz hzH, RingEquiv.refl_apply]
      · rw [DicksonCoupling.couplingOfSubgroup_of_notMem hz hzH, hψγ]

end LeftNearFieldSection

/-! ### 4. The proper finite Dickson near-field of order 9 -/

section OrderNineWitness

/-- The finite field of `9` elements realized as `QuadraticAlgebra (ZMod 3) (-1) 0`. -/
abbrev F9 : Type := QuadraticAlgebra (ZMod 3) (-1) 0

/-- `-1` is not a square in `ZMod 3`. -/
theorem not_isSquare_neg_one_zmod3 : ¬ IsSquare (-1 : ZMod 3) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

/-- Scoped `Fact (¬ IsSquare (-1 : ZMod 3))` enabling `Field F9`. -/
scoped instance instNotIsSquareNegOneZMod3 : Fact (¬ IsSquare (-1 : ZMod 3)) :=
  ⟨not_isSquare_neg_one_zmod3⟩

/-- The subgroup of squares in `F9ˣ`. -/
def f9Squares : Subgroup F9ˣ :=
  (powMonoidHom 2 : F9ˣ →* F9ˣ).range

/-- Membership in `f9Squares` means being a square in `F9ˣ`. -/
theorem mem_f9Squares_iff (u : F9ˣ) : u ∈ f9Squares ↔ ∃ v : F9ˣ, v ^ 2 = u := by
  rw [f9Squares, MonoidHom.mem_range]
  simp [powMonoidHom]

/-- On `F9`, `QuadraticAlgebra` star conjugation equals the Frobenius automorphism `z ↦ z ^ 3`. -/
theorem f9_star_eq_cube (z : F9) : star z = z ^ 3 := by
  rcases z with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;>
    exact QuadraticAlgebra.ext (by decide) (by decide)

private theorem zmod3_sq_eq_one_of_ne_zero {r : ZMod 3} (hr : r ≠ 0) : r ^ 2 = 1 := by
  fin_cases r
  · exact absurd rfl hr
  · decide
  · decide

private theorem zmod3_eq_one_or_neg_one_of_ne_zero {r : ZMod 3} (hr : r ≠ 0) :
    r = 1 ∨ r = -1 := by
  fin_cases r
  · exact absurd rfl hr
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem f9_exists_sq_of_norm_eq_one {z : F9} (hz : QuadraticAlgebra.norm z = 1) :
    ∃ w : F9, w ^ 2 = z := by
  rw [QuadraticAlgebra.norm_def] at hz
  rcases z with ⟨x, y⟩
  dsimp only at hz
  fin_cases x <;> fin_cases y
  · exfalso; revert hz; decide
  · refine ⟨⟨1, -1⟩, QuadraticAlgebra.ext (by decide) (by decide)⟩
  · refine ⟨⟨1, 1⟩, QuadraticAlgebra.ext (by decide) (by decide)⟩
  · refine ⟨⟨1, 0⟩, QuadraticAlgebra.ext (by decide) (by decide)⟩
  · exfalso; revert hz; decide
  · exfalso; revert hz; decide
  · refine ⟨QuadraticAlgebra.omega, QuadraticAlgebra.ext (by decide) (by decide)⟩
  · exfalso; revert hz; decide
  · exfalso; revert hz; decide

/-- A unit `u : F9ˣ` is a square in `F9ˣ` if and only if its quadratic norm equals `1 : ZMod 3`. -/
theorem mem_f9Squares_iff_norm_eq_one (u : F9ˣ) :
    u ∈ f9Squares ↔ QuadraticAlgebra.norm (u : F9) = 1 := by
  rw [mem_f9Squares_iff]
  constructor
  · rintro ⟨v, rfl⟩
    have hvn : QuadraticAlgebra.norm (v : F9) ≠ 0 := by
      have hv0 : (v : F9) ≠ 0 := v.ne_zero
      intro h0
      exact hv0 (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h0)
    simpa [map_pow] using zmod3_sq_eq_one_of_ne_zero hvn
  · intro hnorm
    rcases f9_exists_sq_of_norm_eq_one hnorm with ⟨w, hw⟩
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hw
      exact u.ne_zero hw.symm
    refine ⟨Units.mk0 w hw0, ?_⟩
    exact Units.ext hw

private theorem f9Squares_not_mem_mul_not_mem ⦃u v : F9ˣ⦄
    (hu : u ∉ f9Squares) (hv : v ∉ f9Squares) : u * v ∈ f9Squares := by
  rw [mem_f9Squares_iff_norm_eq_one] at hu hv ⊢
  have hun : QuadraticAlgebra.norm (u : F9) ≠ 0 := fun h0 ↦
    u.ne_zero (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h0)
  have hvn : QuadraticAlgebra.norm (v : F9) ≠ 0 := fun h0 ↦
    v.ne_zero (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h0)
  have hu' : QuadraticAlgebra.norm (u : F9) = -1 :=
    (zmod3_eq_one_or_neg_one_of_ne_zero hun).resolve_left hu
  have hv' : QuadraticAlgebra.norm (v : F9) = -1 :=
    (zmod3_eq_one_or_neg_one_of_ne_zero hvn).resolve_left hv
  simp [map_mul, hu', hv']

/-- The subgroup of squares `f9Squares ≤ F9ˣ` has index `2`. -/
theorem f9Squares_index_eq_two : f9Squares.index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and']
  have ha0 : (⟨1, 1⟩ : F9) ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.re h
    revert this
    decide
  refine ⟨Units.mk0 ⟨1, 1⟩ ha0, ?_, fun b ↦ ?_⟩
  · rw [mem_f9Squares_iff_norm_eq_one]
    simp [QuadraticAlgebra.norm_def]
  · by_cases hb : b ∈ f9Squares
    · exact Or.inr hb
    · refine Or.inl (f9Squares_not_mem_mul_not_mem ?_ hb)
      rw [mem_f9Squares_iff_norm_eq_one]
      simp [QuadraticAlgebra.norm_def]

/-- The Dickson coupling on `F9` defined by Frobenius conjugation `z ↦ z ^ 3` and the index-`2`
subgroup of squares `f9Squares`. -/
noncomputable def f9Coupling : F9 → F9 ≃+* F9 :=
  DicksonCoupling.couplingOfSubgroup QuadraticAlgebra.starAlgEquiv.toRingEquiv f9Squares

/-- `f9Coupling` is a valid Dickson coupling on `F9`. -/
theorem dicksonCoupling_f9Coupling : DicksonCoupling f9Coupling := by
  change DicksonCoupling
    (DicksonCoupling.couplingOfSubgroup QuadraticAlgebra.starAlgEquiv.toRingEquiv f9Squares)
  refine DicksonCoupling.ofSubgroup QuadraticAlgebra.starAlgEquiv.toRingEquiv
    (fun z ↦ by simp) f9Squares f9Squares_not_mem_mul_not_mem fun u ↦ ?_
  rw [mem_f9Squares_iff_norm_eq_one, mem_f9Squares_iff_norm_eq_one]
  simp

/-- Scoped `DicksonCoupling` instance for `f9Coupling`. -/
scoped instance instDicksonCouplingF9 : DicksonCoupling f9Coupling :=
  dicksonCoupling_f9Coupling

/-- The proper finite Dickson near-field of order `9`. -/
abbrev F9NearField : Type := DicksonNearField f9Coupling

/-- `F9NearField` is a `LeftNearField`. -/
@[instance_reducible]
noncomputable def f9NearFieldLeftNearField : LeftNearField F9NearField :=
  instLeftNearField f9Coupling

/-- `F9NearField` has cardinality `9`. -/
theorem f9NearField_card : Nat.card F9NearField = 9 := by
  have e : F9NearField ≃ ZMod 3 × ZMod 3 :=
    (equiv f9Coupling).trans (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0)
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

private theorem f9_omega_mem_f9Squares :
    (QuadraticAlgebra.omega : F9) ≠ 0 ∧
      Units.mk0 (QuadraticAlgebra.omega : F9)
        (fun h ↦ by have := congrArg QuadraticAlgebra.im h; revert this; decide) ∈ f9Squares := by
  have hω : (QuadraticAlgebra.omega : F9) ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.im h
    revert this
    decide
  refine ⟨hω, ?_⟩
  rw [mem_f9Squares_iff_norm_eq_one]
  simp [QuadraticAlgebra.norm_def, QuadraticAlgebra.omega]

private theorem f9_neg_one_add_omega_notMem_f9Squares :
    ((-1 + QuadraticAlgebra.omega : F9)) ≠ 0 ∧
      Units.mk0 ((-1 + QuadraticAlgebra.omega : F9))
        (fun h ↦ by have := congrArg QuadraticAlgebra.im h; revert this; decide) ∉ f9Squares := by
  have hy : (-1 + QuadraticAlgebra.omega : F9) ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.im h
    revert this
    decide
  refine ⟨hy, ?_⟩
  rw [mem_f9Squares_iff_norm_eq_one, QuadraticAlgebra.norm_def]
  intro hnorm
  revert hnorm
  decide

/-- `F9NearField` fails right distributivity and is therefore not a division ring. -/
theorem f9NearField_not_right_distrib :
    ¬ ∀ a b c : F9NearField, (a + b) * c = a * c + b * c := by
  intro h
  have h1 := h ⟨1⟩ ⟨-1 + QuadraticAlgebra.omega⟩ ⟨QuadraticAlgebra.omega⟩
  have hv := congrArg DicksonNearField.val h1
  have hadd_eq : (1 + (-1 + QuadraticAlgebra.omega) : F9) = QuadraticAlgebra.omega := by
    ext <;> simp
  have hω := f9_omega_mem_f9Squares
  have hy := f9_neg_one_add_omega_notMem_f9Squares
  have hφ1 : f9Coupling 1 = RingEquiv.refl F9 :=
    DicksonCoupling.map_one f9Coupling
  have hφω : f9Coupling QuadraticAlgebra.omega = RingEquiv.refl F9 :=
    DicksonCoupling.couplingOfSubgroup_of_mem hω.1 hω.2
  have hφy : f9Coupling (-1 + QuadraticAlgebra.omega) =
      QuadraticAlgebra.starAlgEquiv.toRingEquiv :=
    DicksonCoupling.couplingOfSubgroup_of_notMem hy.1 hy.2
  simp only [add_val, mul_val, hadd_eq, hφω, hφ1, hφy, RingEquiv.refl_apply] at hv
  have hstar_ω : (QuadraticAlgebra.starAlgEquiv.toRingEquiv : F9 ≃+* F9)
      QuadraticAlgebra.omega = star (QuadraticAlgebra.omega : F9) := rfl
  rw [hstar_ω] at hv
  have him := congrArg QuadraticAlgebra.im hv
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_star,
    QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one, QuadraticAlgebra.re_add, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg] at him
  revert him
  decide

/-- An element of `F9NearField` is distributive if and only if it lies in the prime subfield
`ZMod 3` embedded via `algebraMap (ZMod 3) F9`. -/
theorem f9NearField_isDistributiveElem_iff (c : F9NearField) :
    LeftNearField.IsDistributiveElem F9NearField c ↔
      ∃ r : ZMod 3, c = ⟨algebraMap (ZMod 3) F9 r⟩ := by
  rcases c with ⟨γ⟩
  have hω := f9_omega_mem_f9Squares
  have hy := f9_neg_one_add_omega_notMem_f9Squares
  have h1 : (1 : F9) ≠ 0 := one_ne_zero
  have h1_mem : Units.mk0 (1 : F9) h1 ∈ f9Squares := by
    simp
  have hsum : (1 + (-1 + QuadraticAlgebra.omega) : F9) = QuadraticAlgebra.omega := by
    ext <;> simp
  have hsum_mem : Units.mk0 (1 + (-1 + QuadraticAlgebra.omega) : F9)
      (by rw [hsum]; exact hω.1) ∈ f9Squares := by
    have hu_eq : Units.mk0 (1 + (-1 + QuadraticAlgebra.omega) : F9)
        (by rw [hsum]; exact hω.1) = Units.mk0 QuadraticAlgebra.omega hω.1 :=
      Units.ext hsum
    exact hu_eq ▸ hω.2
  have hwit : ∃ x y : F9, ∃ (hx : x ≠ 0) (hy' : y ≠ 0) (hxy : x + y ≠ 0),
      Units.mk0 x hx ∈ f9Squares ∧ Units.mk0 y hy' ∉ f9Squares ∧
      Units.mk0 (x + y) hxy ∈ f9Squares :=
    ⟨1, -1 + QuadraticAlgebra.omega, h1, hy.1, by rw [hsum]; exact hω.1, h1_mem, hy.2, hsum_mem⟩
  change LeftNearField.IsDistributiveElem
    (DicksonNearField (DicksonCoupling.couplingOfSubgroup
      QuadraticAlgebra.starAlgEquiv.toRingEquiv f9Squares)) ⟨γ⟩ ↔ _
  rw [isDistributiveElem_couplingOfSubgroup_iff hwit]
  change star γ = γ ↔ _
  constructor
  · intro hstar
    have him : -γ.im = γ.im := by
      simpa [QuadraticAlgebra.im_star] using congrArg QuadraticAlgebra.im hstar
    have him0 : γ.im = 0 := by
      have h2 : (2 : ZMod 3) * γ.im = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr him.symm
      exact (mul_eq_zero.mp h2).resolve_left (by decide)
    refine ⟨γ.re, ext ?_⟩
    ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap, him0]
  · rintro ⟨r, hr⟩
    have hγ : γ = algebraMap (ZMod 3) F9 r :=
      congrArg DicksonNearField.val hr
    rw [hγ]
    ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap]

end OrderNineWitness

end DicksonNearField
