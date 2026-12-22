module

public import PaperLib.RingTheory.Jacobson.DeltaRadical.Defs

import TauCeti.RingTheory.Jacobson.Basic

/-!
# General Noncommutative Dorroh Extensions, Quasi-Regularity, and $\Delta$-Radicals

For an associative unital ring `R` and a non-unital associative ring `V` equipped with a compatible
`(R, R)`-bimodule structure (`PaperLib.Ring.IsDorrohBimodule R V`), the *Dorroh extension*
`PaperLib.Ring.DorrohExtension R V` ($D(R, V) = R \oplus V$) equips `R × V` with componentwise
addition, identity `(1, 0)`, and multiplication
`(r, v) * (s, w) = (r * s, r • w + MulOpposite.op s • v + v * w)`.
Unlike Mathlib's `Unitization R A`, `PaperLib.Ring.DorrohExtension R V` forms an associative unital
ring over an arbitrary noncommutative ring `R` and compatible `(R, R)`-bimodule non-unital ring `V`.

This module establishes:
1. **Dorroh bimodules (`PaperLib.Ring.IsDorrohBimodule`) and canonical instances**: associativity
   laws for `(R, R)`-bimodule non-unital rings, instances for central non-unital algebras and
   two-sided ideals `PaperLib.Ideal.asNonUnitalSubring I` over arbitrary rings, and right
   quasi-regularity when `I ≤ Ring.jacobson R`.
2. **Ring structure and canonical homomorphisms (`PaperLib.Ring.DorrohExtension`)**: `Semiring`,
   `Ring`, `CommSemiring`, and `CommRing` instances, canonical homomorphisms `inlRingHom`,
   `fstRingHom`, and `inrNonUnitalRingHom`, splitting `fstRingHom.comp inlRingHom = RingHom.id R`,
   and kernel isomorphisms `kerFstNonUnitalRingEquiv` and `quotientKerFstRingEquiv`.
3. **Quasi-regularity, units, $\Delta$-radical, and Jacobson radical**: unconditional forward
   projections along `fst`, automatic unique two-sided quasi-inverses under right quasi-regularity,
   and exact characterizations `IsUnit x ↔ IsUnit x.fst` (`unitsEquivProd`),
   `x ∈ PaperLib.Ring.deltaRadical (PaperLib.Ring.DorrohExtension R V) ↔`
   `x.fst ∈ PaperLib.Ring.deltaRadical R`, and
   `x ∈ Ring.jacobson (PaperLib.Ring.DorrohExtension R V) ↔ x.fst ∈ Ring.jacobson R`.
4. **Descent and ascent of clean and quasipolar classes**: unconditional descent of
   `PaperLib.Ring.IsDeltaQuasipolarRing`, `PaperLib.Ring.IsJQuasipolarRing`, and
   `PaperLib.Ring.IsStronglyDeltaCleanRing` to `R`, and ascent under right quasi-regularity and
   idempotent centralization.
5. **Concrete local and polynomial Dorroh extensions**: $D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)})$
   (`PaperLib.Ring.DorrohExtension IntAtTwo TwoIntAtTwo`) and the evaluation extension
   $D(\mathbb{Z}_{(2)}[X], 2\mathbb{Z}_{(2)})$ separating `PaperLib.Ring.deltaRadical` from
   `Ring.jacobson`.

## Main declarations

* `PaperLib.Ring.IsDorrohBimodule`, `PaperLib.Ring.isDorrohBimodule_iff`,
  `PaperLib.Ring.instIsDorrohBimoduleOfIsCentralScalar`,
  `PaperLib.Ring.existsUnique_quasiInverse_of_right_quasiregular`,
  `PaperLib.Ring.isQuasiregular_of_right_quasiregular`.
* `PaperLib.Ideal.instModuleToNonUnitalSubring`, `PaperLib.Ideal.instModuleOpToNonUnitalSubring`,
  `PaperLib.Ideal.instSMulCommClassToNonUnitalSubring`,
  `PaperLib.Ideal.instIsDorrohBimoduleToNonUnitalSubring`,
  `PaperLib.Ideal.exists_right_quasiInverse_asNonUnitalSubring`.
* `PaperLib.Ring.DorrohExtension`, `PaperLib.Ring.DorrohExtension.equiv`,
  `PaperLib.Ring.DorrohExtension.addEquiv`, `PaperLib.Ring.DorrohExtension.inl`,
  `PaperLib.Ring.DorrohExtension.inr`, `PaperLib.Ring.DorrohExtension.instSemiring`,
  `PaperLib.Ring.DorrohExtension.instRing`, `PaperLib.Ring.DorrohExtension.inlRingHom`,
  `PaperLib.Ring.DorrohExtension.fstRingHom`, `PaperLib.Ring.DorrohExtension.inrNonUnitalRingHom`,
  `PaperLib.Ring.DorrohExtension.kerFstNonUnitalRingEquiv`,
  `PaperLib.Ring.DorrohExtension.quotientKerFstRingEquiv`.
* `PaperLib.Ring.DorrohExtension.isUnit_fst_of_isUnit`, `PaperLib.Ring.DorrohExtension.isUnit_inl`,
  `PaperLib.Ring.DorrohExtension.fst_mem_deltaRadical_of_mem_deltaRadical`,
  `PaperLib.Ring.DorrohExtension.fst_mem_jacobson_of_mem_jacobson`,
  `PaperLib.Ring.DorrohExtension.existsUnique_mk_one_inv`,
  `PaperLib.Ring.DorrohExtension.isUnit_mk_one`,
  `PaperLib.Ring.DorrohExtension.isUnit_iff_isUnit_fst`,
  `PaperLib.Ring.DorrohExtension.unitsEquivProd`,
  `PaperLib.Ring.DorrohExtension.mem_deltaRadical_iff`,
  `PaperLib.Ring.DorrohExtension.mem_jacobson_iff`,
  `PaperLib.Ring.DorrohExtension.equiv_image_deltaRadical`,
  `PaperLib.Ring.DorrohExtension.equiv_image_jacobson`.
* `PaperLib.Ring.DorrohExtension.isDeltaQuasipolarRing_of_dorrohExtension`,
  `PaperLib.Ring.DorrohExtension.isJQuasipolarRing_of_dorrohExtension`,
  `PaperLib.Ring.DorrohExtension.isStronglyDeltaCleanRing_of_dorrohExtension`,
  `PaperLib.Ring.DorrohExtension.isDeltaQuasipolarRing_of_base`,
  `PaperLib.Ring.DorrohExtension.isJQuasipolarRing_of_base`,
  `PaperLib.Ring.DorrohExtension.isStronglyDeltaCleanRing_of_base`,
  `PaperLib.Ring.DorrohExtension.isDeltaQuasipolarRing_iff`,
  `PaperLib.Ring.DorrohExtension.isJQuasipolarRing_iff`,
  `PaperLib.Ring.DorrohExtension.isStronglyDeltaCleanRing_iff`.
* `PaperLib.Ring.DorrohExtension.IntAtTwo`, `PaperLib.Ring.DorrohExtension.TwoIntAtTwo`,
  `PaperLib.Ring.DorrohExtension.maximalIdeal_intAtTwo_eq_span_two`,
  `PaperLib.Ring.DorrohExtension.exists_right_quasiInverse_twoIntAtTwo`,
  `PaperLib.Ring.DorrohExtension.isUnit_intAtTwo_iff`,
  `PaperLib.Ring.DorrohExtension.mem_deltaRadical_intAtTwo_iff`,
  `PaperLib.Ring.DorrohExtension.mem_jacobson_intAtTwo_iff`,
  `PaperLib.Ring.DorrohExtension.deltaRadical_intAtTwo_eq_jacobson`,
  `PaperLib.Ring.DorrohExtension.isJQuasipolarRing_intAtTwo`,
  `PaperLib.Ring.DorrohExtension.isDeltaQuasipolarRing_intAtTwo`,
  `PaperLib.Ring.DorrohExtension.isJQuasipolarRing_dorroh_intAtTwo`,
  `PaperLib.Ring.DorrohExtension.isDeltaQuasipolarRing_dorroh_intAtTwo`,
  `PaperLib.Ring.DorrohExtension.isStronglyDeltaCleanRing_dorroh_intAtTwo`,
  `PaperLib.Ring.DorrohExtension.deltaRadical_poly_intAtTwo_ne_jacobson`.

## References

* Tugce Pekacar Calci, Serhat Emirhan Soycan, *Rings with $Δ$-quasipolarity Property*,
  arXiv:2509.13885 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Dorroh bimodules, two-sided ideal instances, and right quasi-regularity -/

namespace Ring

section DorrohBimodule

/-- Compatibility mixin making a non-unital `(R, R)`-bimodule semiring `V` into a *Dorroh
bimodule* over `R`: scalar actions associate with multiplication in `V` via
`(r • v) * w = r • (v * w)`, `(MulOpposite.op r • v) * w = v * (r • w)`, and
`MulOpposite.op r • (v * w) = v * (MulOpposite.op r • w)`. -/
class IsDorrohBimodule (R V : Type*) [Semiring R] [NonUnitalSemiring V]
    [Module R V] [Module Rᵐᵒᵖ V] : Prop where
  /-- Left scalar multiplication associates with multiplication in `V`:
  `(r • v) * w = r • (v * w)`. -/
  smul_mul_assoc : ∀ (r : R) (v w : V), (r • v) * w = r • (v * w)
  /-- Middle scalar compatibility `(MulOpposite.op r • v) * w = v * (r • w)`. -/
  op_smul_mul_eq_mul_smul : ∀ (r : R) (v w : V), (MulOpposite.op r • v) * w = v * (r • w)
  /-- Right scalar multiplication associates with multiplication in `V`:
  `MulOpposite.op r • (v * w) = v * (MulOpposite.op r • w)`. -/
  op_smul_mul : ∀ (r : R) (v w : V), MulOpposite.op r • (v * w) = v * (MulOpposite.op r • w)

/-- Unfolding characterization of `Ring.IsDorrohBimodule`. -/
@[grind =]
theorem isDorrohBimodule_iff {R V : Type*} [Semiring R] [NonUnitalSemiring V]
    [Module R V] [Module Rᵐᵒᵖ V] :
    IsDorrohBimodule R V ↔
      (∀ (r : R) (v w : V), (r • v) * w = r • (v * w)) ∧
        (∀ (r : R) (v w : V), (MulOpposite.op r • v) * w = v * (r • w)) ∧
        (∀ (r : R) (v w : V), MulOpposite.op r • (v * w) = v * (MulOpposite.op r • w)) :=
  ⟨fun h ↦ ⟨h.smul_mul_assoc, h.op_smul_mul_eq_mul_smul, h.op_smul_mul⟩, fun h ↦ ⟨h.1, h.2.1,
      h.2.2⟩⟩

/-- Every non-unital algebra over a semiring `R` with symmetric scalar action
(`[IsCentralScalar R V] [IsScalarTower R V V] [SMulCommClass R V V]`) satisfies
`Ring.IsDorrohBimodule R V`. -/
instance instIsDorrohBimoduleOfIsCentralScalar {R V : Type*} [Semiring R]
    [NonUnitalSemiring V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
    [IsScalarTower R V V] [SMulCommClass R V V] : IsDorrohBimodule R V where
  smul_mul_assoc r v w := _root_.smul_mul_assoc r v w
  op_smul_mul_eq_mul_smul r v w := by rw [op_smul_eq_smul, _root_.smul_mul_assoc, mul_smul_comm]
  op_smul_mul r v w := by rw [op_smul_eq_smul, op_smul_eq_smul, mul_smul_comm]

end DorrohBimodule

section RightQuasiregular

variable {V : Type*} [NonUnitalSemiring V]

/-- If every element of a non-unital semiring `V` admits a right quasi-inverse
(`∀ v : V, ∃ w : V, v + w + v * w = 0`), then every `v : V` admits a unique two-sided quasi-inverse
`w : V` satisfying `v + w + v * w = 0` and `w + v + w * v = 0`. -/
theorem existsUnique_quasiInverse_of_right_quasiregular
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) (v : V) :
    ∃! w : V, v + w + v * w = 0 ∧ w + v + w * v = 0 := by
  obtain ⟨w, hvw⟩ := hqr v
  obtain ⟨z, hwz⟩ := hqr w
  have hv_mul : PreQuasiregular.equiv v * PreQuasiregular.equiv w = 1 :=
    PreQuasiregular.equiv.symm.injective (by simpa [add_comm w v] using hvw)
  have hw_mul : PreQuasiregular.equiv w * PreQuasiregular.equiv z = 1 :=
    PreQuasiregular.equiv.symm.injective (by simpa [add_comm z w] using hwz)
  have hvz : v = z := PreQuasiregular.equiv.injective <| by
    rw [← mul_one (PreQuasiregular.equiv v), ← hw_mul, ← mul_assoc, hv_mul, one_mul]
  have hwv : w + v + w * v = 0 := hvz ▸ hwz
  refine ⟨w, ⟨hvw, hwv⟩, fun w' ⟨hvw', _⟩ ↦ ?_⟩
  have hv_mul' : PreQuasiregular.equiv v * PreQuasiregular.equiv w' = 1 :=
    PreQuasiregular.equiv.symm.injective (by simpa [add_comm w' v] using hvw')
  have hwv_mul : PreQuasiregular.equiv w * PreQuasiregular.equiv v = 1 :=
    PreQuasiregular.equiv.symm.injective (by simpa [add_comm v w] using hwv)
  exact PreQuasiregular.equiv.injective <| by
    rw [← one_mul (PreQuasiregular.equiv w'), ← hwv_mul, mul_assoc, hv_mul', mul_one]

/-- Every element of a right quasi-regular non-unital semiring `V` satisfies `IsQuasiregular`. -/
theorem isQuasiregular_of_right_quasiregular
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) (v : V) : IsQuasiregular v := by
  obtain ⟨w, ⟨hvw, hwv⟩, _⟩ := existsUnique_quasiInverse_of_right_quasiregular hqr v
  exact isQuasiregular_iff.mpr ⟨w, add_comm v w ▸ hvw, add_comm w v ▸ hwv⟩

end RightQuasiregular

end Ring

namespace Ideal

section ToNonUnitalSubringBimodule

variable {R : Type*} [Ring R]

/-- Left `R`-module structure on `asNonUnitalSubring I` for any left ideal `I : Ideal R`, given by
left ring multiplication `r • x = ⟨r • x.1, ...⟩`. -/
instance (priority := 90) instModuleToNonUnitalSubring (I : Ideal R) :
    Module R (asNonUnitalSubring I) where
  smul r x := ⟨r • (x : R),
    mem_asNonUnitalSubring.mpr (I.smul_mem r (mem_asNonUnitalSubring.mp x.property))⟩
  one_smul x := Subtype.ext (one_smul R (x : R))
  mul_smul r s x := Subtype.ext (mul_smul r s (x : R))
  smul_zero r := Subtype.ext (smul_zero r)
  smul_add r x y := Subtype.ext (smul_add r (x : R) (y : R))
  add_smul r s x := Subtype.ext (add_smul r s (x : R))
  zero_smul x := Subtype.ext (zero_smul R (x : R))

@[simp, grind =]
theorem coe_smul_asNonUnitalSubring (I : Ideal R) (r : R) (x : asNonUnitalSubring I) :
    ((r • x : asNonUnitalSubring I) : R) = r * x := rfl

/-- Right `R`-module (`Module Rᵐᵒᵖ`) structure on `asNonUnitalSubring I` for a two-sided ideal
`I : Ideal R`, given by right ring multiplication `MulOpposite.op r • x = ⟨x.1 * r, ...⟩`. -/
instance instModuleOpToNonUnitalSubring (I : Ideal R) [I.IsTwoSided] :
    Module Rᵐᵒᵖ (asNonUnitalSubring I) where
  smul r x := ⟨(x : R) * r.unop,
    mem_asNonUnitalSubring.mpr (I.mul_mem_right r.unop (mem_asNonUnitalSubring.mp x.property))⟩
  one_smul x := Subtype.ext (mul_one (x : R))
  mul_smul r s x := Subtype.ext (mul_assoc (x : R) s.unop r.unop).symm
  smul_zero r := Subtype.ext (zero_mul r.unop)
  smul_add r x y := Subtype.ext (add_mul (x : R) (y : R) r.unop)
  add_smul r s x := Subtype.ext (mul_add (x : R) r.unop s.unop)
  zero_smul x := Subtype.ext (mul_zero (x : R))

@[simp, grind =]
theorem coe_op_smul_asNonUnitalSubring (I : Ideal R) [I.IsTwoSided] (r : R)
    (x : asNonUnitalSubring I) :
    ((MulOpposite.op r • x : asNonUnitalSubring I) : R) = (x : R) * r := rfl

/-- Left and right `R`-actions on `asNonUnitalSubring I` commute for any two-sided ideal `I`. -/
instance instSMulCommClassToNonUnitalSubring (I : Ideal R) [I.IsTwoSided] :
    SMulCommClass R Rᵐᵒᵖ (asNonUnitalSubring I) where
  smul_comm r s x := Subtype.ext (mul_assoc r (x : R) s.unop).symm

/-- Every two-sided ideal `I : Ideal R`, viewed as `asNonUnitalSubring I`, is a Dorroh
`(R, R)`-bimodule (`PaperLib.Ring.IsDorrohBimodule R (asNonUnitalSubring I)`). -/
instance instIsDorrohBimoduleToNonUnitalSubring (I : Ideal R) [I.IsTwoSided] :
    Ring.IsDorrohBimodule R (asNonUnitalSubring I) where
  smul_mul_assoc r v w := Subtype.ext (mul_assoc r (v : R) (w : R))
  op_smul_mul_eq_mul_smul r v w := Subtype.ext (mul_assoc (v : R) r (w : R))
  op_smul_mul r v w := Subtype.ext (mul_assoc (v : R) (w : R) r)

/-- Every element of `asNonUnitalSubring I` for a two-sided ideal `I ≤ Ring.jacobson R` admits a
right quasi-inverse in `asNonUnitalSubring I`. -/
theorem exists_right_quasiInverse_asNonUnitalSubring {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (v : asNonUnitalSubring I) :
    ∃ w : asNonUnitalSubring I, v + w + v * w = 0 := by
  have hv_mem : (v : R) ∈ I := mem_asNonUnitalSubring.mp v.property
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp (hI hv_mem) 1
  have hu' : 1 + (v : R) = u := by simpa only [mul_one] using hu.symm
  let w₀ : R := -(v : R) * ↑u⁻¹
  refine ⟨⟨w₀, mem_asNonUnitalSubring.mpr (I.mul_mem_right _ (I.neg_mem hv_mem))⟩, Subtype.ext ?_⟩
  have h1w : 1 + w₀ = ↑u⁻¹ := by
    have hmul : (1 + (v : R)) * (↑u⁻¹ : R) = 1 := hu' ▸ u.mul_inv
    calc 1 + (-(v : R) * ↑u⁻¹)
      _ = (1 + (v : R)) * (↑u⁻¹ : R) - (v : R) * ↑u⁻¹ := by rw [hmul, sub_eq_add_neg, neg_mul]
      _ = ↑u⁻¹ := by rw [add_mul, one_mul, add_sub_cancel_right]
  have hprod : (1 + (v : R)) * (1 + w₀) = 1 := by rw [hu', h1w, u.mul_inv]
  have hexp : (v : R) + w₀ + (v : R) * w₀ = (1 + (v : R)) * (1 + w₀) - 1 := by noncomm_ring
  change (v : R) + w₀ + (v : R) * w₀ = 0
  rw [hexp, hprod, sub_self]

end ToNonUnitalSubringBimodule

section CommToNonUnitalSubring

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, the left and right `R`-actions on `asNonUnitalSubring I` agree. -/
instance instIsCentralScalarToNonUnitalSubring (I : Ideal R) :
    IsCentralScalar R (asNonUnitalSubring I) where
  op_smul_eq_smul r x := Subtype.ext (mul_comm (x : R) r)

end CommToNonUnitalSubring

end Ideal

/-! ### 2. The Dorroh extension carrier, ring structure, and canonical maps -/

namespace Ring

/-- The *Dorroh extension* $D(R, V) = R \oplus V$ of a base ring `R` by a non-unital
`(R, R)`-bimodule ring `V`, equipped with componentwise addition, multiplicative identity `(1, 0)`,
and multiplication `(r, v) * (s, w) = (r * s, r • w + MulOpposite.op s • v + v * w)`. -/
@[ext]
structure DorrohExtension (R V : Type*) where
  /-- The base-ring component in `R`. -/
  fst : R
  /-- The augmentation component in `V`. -/
  snd : V

namespace DorrohExtension

section Basic

variable {R V : Type*}

/-- Canonical bijection between `DorrohExtension R V` and the Cartesian product `R × V`. -/
@[expose] def equiv (R V : Type*) : DorrohExtension R V ≃ R × V where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `DorrohExtension.equiv`. -/
theorem equiv_def (R V : Type*) :
    equiv R V = ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : DorrohExtension R V) : equiv R V x = (x.fst, x.snd) := rfl

@[simp, grind =] theorem equiv_symm_apply (p : R × V) : (equiv R V).symm p = ⟨p.1, p.2⟩ := rfl

/-- Canonical inclusion `r ↦ ⟨r, 0⟩` of `R` into `DorrohExtension R V`. -/
@[expose] def inl [Zero V] (r : R) : DorrohExtension R V := ⟨r, 0⟩

/-- Definitional unfolding of `DorrohExtension.inl`. -/
theorem inl_def [Zero V] (r : R) : (inl r : DorrohExtension R V) = ⟨r, 0⟩ := rfl

/-- Canonical inclusion `v ↦ ⟨0, v⟩` of `V` into `DorrohExtension R V`. -/
@[expose] def inr [Zero R] (v : V) : DorrohExtension R V := ⟨0, v⟩

/-- Definitional unfolding of `DorrohExtension.inr`. -/
theorem inr_def [Zero R] (v : V) : (inr v : DorrohExtension R V) = ⟨0, v⟩ := rfl

@[simp, grind =] theorem fst_inl [Zero V] (r : R) : (inl r : DorrohExtension R V).fst = r := rfl

@[simp, grind =] theorem snd_inl [Zero V] (r : R) : (inl r : DorrohExtension R V).snd = 0 := rfl

@[simp, grind =] theorem fst_inr [Zero R] (v : V) : (inr v : DorrohExtension R V).fst = 0 := rfl

@[simp, grind =] theorem snd_inr [Zero R] (v : V) : (inr v : DorrohExtension R V).snd = v := rfl

/-- `DorrohExtension.inl` is injective. -/
theorem inl_injective [Zero V] : Function.Injective (inl : R → DorrohExtension R V) :=
  fun _ _ h ↦ congrArg fst h

@[simp] theorem inl_inj [Zero V] {r s : R} : (inl r : DorrohExtension R V) = inl s ↔ r = s :=
  inl_injective.eq_iff

/-- `DorrohExtension.inr` is injective. -/
theorem inr_injective [Zero R] : Function.Injective (inr : V → DorrohExtension R V) :=
  fun _ _ h ↦ congrArg snd h

@[simp] theorem inr_inj [Zero R] {v w : V} : (inr v : DorrohExtension R V) = inr w ↔ v = w :=
  inr_injective.eq_iff

/-- `DorrohExtension R V` is inhabited when `R` and `V` are inhabited. -/
instance instInhabited [Inhabited R] [Inhabited V] : Inhabited (DorrohExtension R V) :=
  ⟨⟨default, default⟩⟩

/-- `DorrohExtension R V` is nontrivial when `R` is nontrivial and `V` is nonempty. -/
instance instNontrivialLeft [Nontrivial R] [Nonempty V] : Nontrivial (DorrohExtension R V) :=
  (equiv R V).nontrivial

/-- `DorrohExtension R V` is nontrivial when `R` is nonempty and `V` is nontrivial. -/
instance instNontrivialRight [Nonempty R] [Nontrivial V] : Nontrivial (DorrohExtension R V) :=
  (equiv R V).nontrivial

end Basic

section Additive

variable {R V : Type*}

/-- Componentwise zero `(0, 0)` on `DorrohExtension R V`. -/
instance instZero [Zero R] [Zero V] : Zero (DorrohExtension R V) := ⟨⟨0, 0⟩⟩

/-- Componentwise addition on `DorrohExtension R V`. -/
instance instAdd [Add R] [Add V] : Add (DorrohExtension R V) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Componentwise negation on `DorrohExtension R V`. -/
instance instNeg [Neg R] [Neg V] : Neg (DorrohExtension R V) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Componentwise subtraction on `DorrohExtension R V`. -/
instance instSub [Sub R] [Sub V] : Sub (DorrohExtension R V) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp, grind =] theorem fst_zero [Zero R] [Zero V] : (0 : DorrohExtension R V).fst = 0 := rfl

@[simp, grind =] theorem snd_zero [Zero R] [Zero V] : (0 : DorrohExtension R V).snd = 0 := rfl

@[simp, grind =]
theorem fst_add [Add R] [Add V] (x y : DorrohExtension R V) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =]
theorem snd_add [Add R] [Add V] (x y : DorrohExtension R V) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =]
theorem fst_neg [Neg R] [Neg V] (x : DorrohExtension R V) : (-x).fst = -x.fst := rfl

@[simp, grind =]
theorem snd_neg [Neg R] [Neg V] (x : DorrohExtension R V) : (-x).snd = -x.snd := rfl

@[simp, grind =]
theorem fst_sub [Sub R] [Sub V] (x y : DorrohExtension R V) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =]
theorem snd_sub [Sub R] [Sub V] (x y : DorrohExtension R V) : (x - y).snd = x.snd - y.snd := rfl

/-- Componentwise `AddCommMonoid` structure on `DorrohExtension R V`. -/
instance instAddCommMonoid [AddCommMonoid R] [AddCommMonoid V] :
    AddCommMonoid (DorrohExtension R V) where
  add_assoc x y z := DorrohExtension.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := DorrohExtension.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := DorrohExtension.ext (add_zero x.fst) (add_zero x.snd)
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  nsmul_zero x := DorrohExtension.ext (zero_smul ℕ x.fst) (zero_smul ℕ x.snd)
  nsmul_succ n x := DorrohExtension.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  add_comm x y := DorrohExtension.ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)

/-- Componentwise `AddCommGroup` structure on `DorrohExtension R V`. -/
instance instAddCommGroup [AddCommGroup R] [AddCommGroup V] :
    AddCommGroup (DorrohExtension R V) where
  __ := instAddCommMonoid
  sub_eq_add_neg x y :=
    DorrohExtension.ext (sub_eq_add_neg x.fst y.fst) (sub_eq_add_neg x.snd y.snd)
  zsmul z x := ⟨z • x.fst, z • x.snd⟩
  zsmul_zero' x := DorrohExtension.ext (zero_smul ℤ x.fst) (zero_smul ℤ x.snd)
  zsmul_succ' n x :=
    DorrohExtension.ext (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x :=
    DorrohExtension.ext (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  neg_add_cancel x := DorrohExtension.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)

/-- Additive equivalence between `DorrohExtension R V` and `R × V`. -/
@[expose] def addEquiv (R V : Type*) [Add R] [Add V] : DorrohExtension R V ≃+ R × V where
  toEquiv := equiv R V
  map_add' _ _ := rfl

/-- Definitional unfolding of `DorrohExtension.addEquiv`. -/
theorem addEquiv_def (R V : Type*) [Add R] [Add V] : (addEquiv R V).toEquiv = equiv R V := rfl

@[simp, grind =] theorem addEquiv_apply [Add R] [Add V] (x : DorrohExtension R V) :
    addEquiv R V x = (x.fst, x.snd) := rfl

@[simp, grind =] theorem addEquiv_symm_apply [Add R] [Add V] (p : R × V) :
    (addEquiv R V).symm p = ⟨p.1, p.2⟩ := rfl

@[simp] theorem inl_zero [Zero R] [Zero V] : (inl 0 : DorrohExtension R V) = 0 := rfl

@[simp] theorem inl_add [Add R] [AddZeroClass V] (r s : R) :
    (inl (r + s) : DorrohExtension R V) = inl r + inl s :=
  DorrohExtension.ext rfl (add_zero 0).symm

@[simp] theorem inl_neg [Neg R] [NegZeroClass V] (r : R) :
    (inl (-r) : DorrohExtension R V) = -inl r := DorrohExtension.ext rfl neg_zero.symm

@[simp] theorem inl_sub [Sub R] [SubNegZeroMonoid V] (r s : R) :
    (inl (r - s) : DorrohExtension R V) = inl r - inl s := DorrohExtension.ext rfl (sub_zero 0).symm

@[simp] theorem inr_zero [Zero R] [Zero V] : (inr 0 : DorrohExtension R V) = 0 := rfl

@[simp] theorem inr_add [AddZeroClass R] [Add V] (v w : V) :
    (inr (v + w) : DorrohExtension R V) = inr v + inr w :=
  DorrohExtension.ext (add_zero 0).symm rfl

@[simp] theorem inr_neg [NegZeroClass R] [Neg V] (v : V) :
    (inr (-v) : DorrohExtension R V) = -inr v := DorrohExtension.ext neg_zero.symm rfl

@[simp] theorem inr_sub [SubNegZeroMonoid R] [Sub V] (v w : V) :
    (inr (v - w) : DorrohExtension R V) = inr v - inr w := DorrohExtension.ext (sub_zero 0).symm rfl

/-- Every element `x : DorrohExtension R V` decomposes additively as `inl x.fst + inr x.snd`. -/
theorem inl_fst_add_inr_snd [AddZeroClass R] [AddZeroClass V] (x : DorrohExtension R V) :
    inl x.fst + inr x.snd = x :=
  DorrohExtension.ext (add_zero x.fst) (zero_add x.snd)

end Additive

section Multiplicative

variable {R V : Type*}

/-- Multiplicative identity `(1, 0)` on `DorrohExtension R V`. -/
instance instOne [One R] [Zero V] : One (DorrohExtension R V) := ⟨⟨1, 0⟩⟩

/-- Dorroh multiplication
`(x.fst * y.fst, x.fst • y.snd + MulOpposite.op y.fst • x.snd + x.snd * y.snd)` on
`DorrohExtension R V`. -/
instance instMul [Mul R] [Add V] [Mul V] [SMul R V] [SMul Rᵐᵒᵖ V] : Mul (DorrohExtension R V) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst • y.snd + MulOpposite.op y.fst • x.snd + x.snd * y.snd⟩⟩

@[simp, grind =] theorem fst_one [One R] [Zero V] : (1 : DorrohExtension R V).fst = 1 := rfl

@[simp, grind =] theorem snd_one [One R] [Zero V] : (1 : DorrohExtension R V).snd = 0 := rfl

@[simp] theorem inl_one [One R] [Zero V] : (inl 1 : DorrohExtension R V) = 1 := rfl

@[simp, grind =]
theorem fst_mul [Mul R] [Add V] [Mul V] [SMul R V] [SMul Rᵐᵒᵖ V] (x y : DorrohExtension R V) :
    (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =]
theorem snd_mul [Mul R] [Add V] [Mul V] [SMul R V] [SMul Rᵐᵒᵖ V] (x y : DorrohExtension R V) :
    (x * y).snd = x.fst • y.snd + MulOpposite.op y.fst • x.snd + x.snd * y.snd := rfl

@[simp]
theorem inl_mul_inl [Semiring R] [NonUnitalNonAssocSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    (r s : R) : (inl r : DorrohExtension R V) * inl s = inl (r * s) :=
  DorrohExtension.ext rfl (by simp)

theorem inl_mul [Semiring R] [NonUnitalNonAssocSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    (r s : R) : (inl (r * s) : DorrohExtension R V) = inl r * inl s := (inl_mul_inl r s).symm

@[simp]
theorem inr_mul_inr [Semiring R] [NonUnitalNonAssocSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    (v w : V) : (inr v : DorrohExtension R V) * inr w = inr (v * w) :=
  DorrohExtension.ext (mul_zero 0) (by simp)

theorem inr_mul [Semiring R] [NonUnitalNonAssocSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    (v w : V) : (inr (v * w) : DorrohExtension R V) = inr v * inr w := (inr_mul_inr v w).symm

@[simp]
theorem inl_mul_inr [Semiring R] [NonUnitalNonAssocSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    (r : R) (v : V) : (inl r : DorrohExtension R V) * inr v = inr (r • v) :=
  DorrohExtension.ext (mul_zero r) (by simp)

@[simp]
theorem inr_mul_inl [Semiring R] [NonUnitalNonAssocSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    (v : V) (r : R) : (inr v : DorrohExtension R V) * inl r = inr (MulOpposite.op r • v) :=
  DorrohExtension.ext (zero_mul r) (by simp)

/-- In `DorrohExtension R V`, `(⟨1, v⟩ : DorrohExtension R V) * ⟨1, w⟩ = 1` holds if and only if
`v + w + v * w = 0` in `V`. -/
@[simp]
theorem mk_one_mul_mk_one_eq_one_iff [Semiring R] [NonUnitalSemiring V] [Module R V]
    [Module Rᵐᵒᵖ V] {v w : V} :
    (⟨1, v⟩ : DorrohExtension R V) * ⟨1, w⟩ = 1 ↔ v + w + v * w = 0 := by
  rw [DorrohExtension.ext_iff]
  simp [add_comm w v]

/-- When `V` is right quasi-regular, every `v : V` admits a unique `w : V` such that `⟨1, w⟩` is a
two-sided multiplicative inverse of `⟨1, v⟩` in `DorrohExtension R V`. -/
theorem existsUnique_mk_one_inv [Semiring R] [NonUnitalSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) (v : V) :
    ∃! w : V,
      (⟨1, v⟩ : DorrohExtension R V) * ⟨1, w⟩ = 1 ∧
        (⟨1, w⟩ : DorrohExtension R V) * ⟨1, v⟩ = 1 := by
  simp_rw [mk_one_mul_mk_one_eq_one_iff]
  exact Ring.existsUnique_quasiInverse_of_right_quasiregular hqr v

/-- Associative unital `Semiring` structure on `DorrohExtension R V` for a Dorroh
`(R, R)`-bimodule `V`. -/
instance instSemiring [Semiring R] [NonUnitalSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V] :
    Semiring (DorrohExtension R V) where
  __ := instAddCommMonoid
  natCast n := inl n
  natCast_zero := DorrohExtension.ext Nat.cast_zero rfl
  natCast_succ n := DorrohExtension.ext (Nat.cast_succ n) (add_zero 0).symm
  one_mul x := DorrohExtension.ext (one_mul x.fst) (by simp)
  mul_one x := DorrohExtension.ext (mul_one x.fst) (by simp)
  zero_mul x := DorrohExtension.ext (zero_mul x.fst) (by simp)
  mul_zero x := DorrohExtension.ext (mul_zero x.fst) (by simp)
  left_distrib x y z := DorrohExtension.ext (mul_add x.fst y.fst z.fst) <| by
    simp only [snd_mul, fst_add, snd_add, smul_add, MulOpposite.op_add, add_smul, mul_add]; abel
  right_distrib x y z := DorrohExtension.ext (add_mul x.fst y.fst z.fst) <| by
    simp only [snd_mul, fst_add, snd_add, add_smul, smul_add, add_mul]; abel
  mul_assoc x y z := DorrohExtension.ext (mul_assoc x.fst y.fst z.fst) <| by
    simp only [snd_mul, fst_mul, smul_add, add_mul, mul_add, mul_smul, MulOpposite.op_mul,
      smul_comm x.fst (MulOpposite.op z.fst) y.snd, Ring.IsDorrohBimodule.smul_mul_assoc,
      Ring.IsDorrohBimodule.op_smul_mul_eq_mul_smul, Ring.IsDorrohBimodule.op_smul_mul, mul_assoc]
    abel

/-- Associative unital `Ring` structure on `DorrohExtension R V` for a Dorroh `(R, R)`-bimodule
non-unital ring `V`. -/
instance instRing [Ring R] [NonUnitalRing V] [Module R V] [Module Rᵐᵒᵖ V]
    [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V] :
    Ring (DorrohExtension R V) where
  __ := instSemiring
  __ := instAddCommGroup
  intCast z := inl z
  intCast_ofNat n := DorrohExtension.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := DorrohExtension.ext (Int.cast_negSucc n) neg_zero.symm

/-- `CommSemiring` structure on `DorrohExtension R V` when `R` and `V` are commutative and the
bimodule action is central. -/
instance instCommSemiring [CommSemiring R] [NonUnitalCommSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    [IsCentralScalar R V] [Ring.IsDorrohBimodule R V] :
    CommSemiring (DorrohExtension R V) where
  __ := instSemiring
  mul_comm x y := DorrohExtension.ext (mul_comm x.fst y.fst) <| by
    simp only [snd_mul, op_smul_eq_smul, mul_comm x.snd y.snd]; abel

/-- `CommRing` structure on `DorrohExtension R V` when `R` and `V` are commutative and the
bimodule action is central. -/
instance instCommRing [CommRing R] [NonUnitalCommRing V] [Module R V] [Module Rᵐᵒᵖ V]
    [IsCentralScalar R V] [Ring.IsDorrohBimodule R V] :
    CommRing (DorrohExtension R V) where
  __ := instRing
  __ := instCommSemiring

@[simp] theorem fst_natCast [Semiring R] [NonUnitalSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V] (n : ℕ) :
    (n : DorrohExtension R V).fst = n := rfl

@[simp] theorem snd_natCast [Semiring R] [NonUnitalSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V] (n : ℕ) :
    (n : DorrohExtension R V).snd = 0 := rfl

@[simp] theorem inl_natCast [Semiring R] [NonUnitalSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
    [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V] (n : ℕ) :
    (inl n : DorrohExtension R V) = n := rfl

@[simp] theorem fst_intCast [Ring R] [NonUnitalRing V] [Module R V] [Module Rᵐᵒᵖ V]
    [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V] (z : ℤ) :
    (z : DorrohExtension R V).fst = z := rfl

@[simp] theorem snd_intCast [Ring R] [NonUnitalRing V] [Module R V] [Module Rᵐᵒᵖ V]
    [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V] (z : ℤ) :
    (z : DorrohExtension R V).snd = 0 := rfl

@[simp] theorem inl_intCast [Ring R] [NonUnitalRing V] [Module R V] [Module Rᵐᵒᵖ V]
    [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V] (z : ℤ) :
    (inl z : DorrohExtension R V) = z := rfl

end Multiplicative

section CanonicalHoms

section Semiring

variable {R V : Type*} [Semiring R] [NonUnitalSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
  [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V]

variable (R V) in
/-- Canonical unital ring inclusion `ι : R →+* DorrohExtension R V`, `r ↦ ⟨r, 0⟩`. -/
@[expose] def inlRingHom : R →+* DorrohExtension R V where
  toFun := inl
  map_one' := inl_one
  map_mul' := inl_mul
  map_zero' := inl_zero
  map_add' := inl_add

variable (R V) in
/-- Definitional unfolding of `DorrohExtension.inlRingHom`. -/
theorem inlRingHom_def : (inlRingHom R V : R → DorrohExtension R V) = inl := rfl

@[simp, grind =] theorem inlRingHom_apply (r : R) : inlRingHom R V r = inl r := rfl

variable (R V) in
/-- `DorrohExtension.inlRingHom R V` is injective. -/
theorem inlRingHom_injective : Function.Injective (inlRingHom R V) := inl_injective

variable (R V) in
/-- Canonical unital ring projection `π : DorrohExtension R V →+* R`, `⟨r, v⟩ ↦ r`. -/
@[expose] def fstRingHom : DorrohExtension R V →+* R where
  toFun := fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add

variable (R V) in
/-- Definitional unfolding of `DorrohExtension.fstRingHom`. -/
theorem fstRingHom_def : (fstRingHom R V : DorrohExtension R V → R) = fst := rfl

@[simp, grind =] theorem fstRingHom_apply (x : DorrohExtension R V) : fstRingHom R V x = x.fst :=
  rfl

variable (R V) in
/-- `DorrohExtension.fstRingHom R V` is surjective. -/
theorem fstRingHom_surjective : Function.Surjective (fstRingHom R V) := fun r ↦ ⟨inl r, rfl⟩

variable (R V) in
/-- The projection `fstRingHom R V` splits `inlRingHom R V`: `π ∘ ι = id_R`. -/
@[simp]
theorem fstRingHom_comp_inlRingHom : (fstRingHom R V).comp (inlRingHom R V) = RingHom.id R := by
  ext r; rfl

variable (R V) in
/-- Canonical non-unital ring inclusion `V →ₙ+* DorrohExtension R V`, `v ↦ ⟨0, v⟩`. -/
@[expose] def inrNonUnitalRingHom : V →ₙ+* DorrohExtension R V where
  toFun := inr
  map_mul' := inr_mul
  map_zero' := inr_zero
  map_add' := inr_add

variable (R V) in
/-- Definitional unfolding of `DorrohExtension.inrNonUnitalRingHom`. -/
theorem inrNonUnitalRingHom_def : (inrNonUnitalRingHom R V : V → DorrohExtension R V) = inr := rfl

@[simp, grind =] theorem inrNonUnitalRingHom_apply (v : V) : inrNonUnitalRingHom R V v = inr v :=
  rfl

variable (R V) in
/-- `DorrohExtension.inrNonUnitalRingHom R V` is injective. -/
theorem inrNonUnitalRingHom_injective : Function.Injective (inrNonUnitalRingHom R V) :=
  inr_injective

@[simp] theorem fst_pow (x : DorrohExtension R V) (n : ℕ) : (x ^ n).fst = x.fst ^ n :=
  map_pow (fstRingHom R V) x n

@[simp] theorem inl_pow (r : R) (n : ℕ) : (inl r : DorrohExtension R V) ^ n = inl (r ^ n) :=
  (map_pow (inlRingHom R V) r n).symm

end Semiring

section Ring

variable {R V : Type*} [Ring R] [NonUnitalRing V] [Module R V] [Module Rᵐᵒᵖ V]
  [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V]

/-- An element `x : DorrohExtension R V` belongs to `RingHom.ker (fstRingHom R V)` if and only if
`x.fst = 0`. -/
@[grind =]
theorem mem_ker_fstRingHom {x : DorrohExtension R V} :
    x ∈ RingHom.ker (fstRingHom R V) ↔ x.fst = 0 := RingHom.mem_ker

/-- `RingHom.ker (fstRingHom R V)` consists precisely of the image `{0} × V` of `inr`. -/
theorem mem_ker_fstRingHom_iff_exists_inr {x : DorrohExtension R V} :
    x ∈ RingHom.ker (fstRingHom R V) ↔ ∃ v : V, inr v = x :=
  ⟨fun hx ↦ ⟨x.snd, DorrohExtension.ext (mem_ker_fstRingHom.mp hx).symm rfl⟩,
   fun ⟨_, hv⟩ ↦ hv ▸ mem_ker_fstRingHom.mpr rfl⟩

variable (R V) in
/-- Canonical non-unital ring isomorphism between the augmentation kernel
`Ideal.asNonUnitalSubring (RingHom.ker (fstRingHom R V))` and `V`. -/
@[expose] def kerFstNonUnitalRingEquiv :
    Ideal.asNonUnitalSubring (RingHom.ker (fstRingHom R V)) ≃+* V where
  toFun x := x.val.snd
  invFun v := ⟨inr v, Ideal.mem_asNonUnitalSubring.mpr (mem_ker_fstRingHom.mpr rfl)⟩
  left_inv x := Subtype.ext <|
    DorrohExtension.ext (mem_ker_fstRingHom.mp
        (Ideal.mem_asNonUnitalSubring.mp x.property)).symm rfl
  right_inv _ := rfl
  map_mul' x y := by
    have hx0 : x.val.fst = 0 := mem_ker_fstRingHom.mp (Ideal.mem_asNonUnitalSubring.mp x.property)
    have hy0 : y.val.fst = 0 := mem_ker_fstRingHom.mp (Ideal.mem_asNonUnitalSubring.mp y.property)
    change (x.val * y.val).snd = x.val.snd * y.val.snd
    simp [hx0, hy0]
  map_add' _ _ := rfl

variable (R V) in
/-- Definitional unfolding of the forward map of `DorrohExtension.kerFstNonUnitalRingEquiv`. -/
theorem kerFstNonUnitalRingEquiv_def :
    (kerFstNonUnitalRingEquiv R V :
        Ideal.asNonUnitalSubring (RingHom.ker (fstRingHom R V)) → V) =
      fun x ↦ x.val.snd := rfl

@[simp, grind =]
theorem kerFstNonUnitalRingEquiv_apply
    (x : Ideal.asNonUnitalSubring (RingHom.ker (fstRingHom R V))) :
    kerFstNonUnitalRingEquiv R V x = x.val.snd := rfl

@[simp, grind =]
theorem coe_kerFstNonUnitalRingEquiv_symm_apply (v : V) :
    ((kerFstNonUnitalRingEquiv R V).symm v : DorrohExtension R V) = inr v := rfl

variable (R V) in
/-- Canonical ring isomorphism `(DorrohExtension R V ⧸ RingHom.ker (fstRingHom R V)) ≃+* R` induced
by `fstRingHom R V`. -/
@[expose] noncomputable def quotientKerFstRingEquiv :
    (DorrohExtension R V ⧸ RingHom.ker (fstRingHom R V)) ≃+* R :=
  RingHom.quotientKerEquivOfSurjective (fstRingHom_surjective R V)

@[simp]
theorem quotientKerFstRingEquiv_mk (x : DorrohExtension R V) :
    quotientKerFstRingEquiv R V (Ideal.Quotient.mk _ x) = x.fst := rfl

end Ring

end CanonicalHoms

/-! ### 3. Quasi-regularity, unit group, $\Delta$-radical, and Jacobson radical -/

section UnitsAndRadicals

section SemiringUnits

variable {R V : Type*} [Semiring R] [NonUnitalSemiring V] [Module R V] [Module Rᵐᵒᵖ V]
  [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V]

/-- If `x : DorrohExtension R V` is a unit, then its base coordinate `x.fst` is a unit in `R`. -/
theorem isUnit_fst_of_isUnit {x : DorrohExtension R V} (hx : IsUnit x) : IsUnit x.fst :=
  hx.map (fstRingHom R V)

/-- `inl r : DorrohExtension R V` is a unit if and only if `r` is a unit in `R`. -/
@[simp, grind =]
theorem isUnit_inl {r : R} : IsUnit (inl r : DorrohExtension R V) ↔ IsUnit r :=
  ⟨isUnit_fst_of_isUnit, fun hr ↦ hr.map (inlRingHom R V)⟩

/-- `⟨1, v⟩ : DorrohExtension R V` is a unit if and only if `v : V` is two-sided quasi-regular
(`IsQuasiregular v`). -/
theorem isUnit_mk_one_iff {v : V} :
    IsUnit (⟨1, v⟩ : DorrohExtension R V) ↔ IsQuasiregular v := by
  rw [isQuasiregular_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨w, hvw, hwv⟩ ↦ ?_⟩
  · have hfst1 : (↑u⁻¹ : DorrohExtension R V).fst = 1 := by
      have h1 := congrArg fst u.mul_inv
      rw [fst_mul, hu, one_mul, fst_one] at h1
      exact h1
    have hinv_eq : (↑u⁻¹ : DorrohExtension R V) = ⟨1, (↑u⁻¹ : DorrohExtension R V).snd⟩ :=
      DorrohExtension.ext hfst1 rfl
    refine ⟨(↑u⁻¹ : DorrohExtension R V).snd, ?_, ?_⟩
    · have hm := u.mul_inv
      rw [hu, hinv_eq, mk_one_mul_mk_one_eq_one_iff] at hm
      rwa [add_comm v] at hm
    · have hm := u.inv_mul
      rw [hu, hinv_eq, mk_one_mul_mk_one_eq_one_iff] at hm
      rwa [add_comm _ v] at hm
  · exact ⟨⟨⟨1, v⟩, ⟨1, w⟩, mk_one_mul_mk_one_eq_one_iff.mpr (add_comm w v ▸ hvw),
      mk_one_mul_mk_one_eq_one_iff.mpr (add_comm v w ▸ hwv)⟩, rfl⟩

/-- When `V` is right quasi-regular, `⟨1, v⟩` is a unit in `DorrohExtension R V` for every
`v : V`. -/
theorem isUnit_mk_one (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) (v : V) :
    IsUnit (⟨1, v⟩ : DorrohExtension R V) :=
  isUnit_mk_one_iff.mpr (Ring.isQuasiregular_of_right_quasiregular hqr v)

/-- **Unit group of a right quasi-regular Dorroh extension**: when `V` is right quasi-regular, an
element `x : DorrohExtension R V` is a unit if and only if `x.fst` is a unit in `R`. -/
theorem isUnit_iff_isUnit_fst (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0)
    {x : DorrohExtension R V} : IsUnit x ↔ IsUnit x.fst := by
  refine ⟨isUnit_fst_of_isUnit, fun ⟨u, hu⟩ ↦ ?_⟩
  have hprod : (inl (u : R) : DorrohExtension R V) * ⟨1, (↑u⁻¹ : R) • x.snd⟩ = x := by
    ext
    · simp [hu]
    · simp [← mul_smul, u.mul_inv]
  exact hprod ▸ (isUnit_inl.mpr u.isUnit).mul (isUnit_mk_one hqr _)

/-- Explicit decomposition `(DorrohExtension R V)ˣ ≃ Rˣ × V` of the unit group of a right
quasi-regular Dorroh extension as $U(R) \times V$. -/
@[expose] noncomputable def unitsEquivProd (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    (DorrohExtension R V)ˣ ≃ Rˣ × V where
  toFun u := (Units.map (fstRingHom R V).toMonoidHom u, u.val.snd)
  invFun p := ((isUnit_iff_isUnit_fst hqr (x := (⟨(p.1 : R), p.2⟩ : DorrohExtension R V))).mpr
    p.1.isUnit).unit
  left_inv u := Units.ext <| (IsUnit.unit_spec _).trans (DorrohExtension.ext rfl rfl)
  right_inv p := by
    have hspec : (((isUnit_iff_isUnit_fst hqr
        (x := (⟨(p.1 : R), p.2⟩ : DorrohExtension R V))).mpr p.1.isUnit).unit :
          DorrohExtension R V) = ⟨(p.1 : R), p.2⟩ := IsUnit.unit_spec _
    exact Prod.ext (Units.ext (congrArg fst hspec)) (congrArg snd hspec)

@[simp]
theorem unitsEquivProd_apply (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0)
    (u : (DorrohExtension R V)ˣ) :
    unitsEquivProd hqr u = (Units.map (fstRingHom R V).toMonoidHom u, u.val.snd) := rfl

@[simp]
theorem val_unitsEquivProd_symm_apply (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) (p : Rˣ × V) :
    ((unitsEquivProd hqr).symm p : DorrohExtension R V) = ⟨(p.1 : R), p.2⟩ :=
  IsUnit.unit_spec _

end SemiringUnits

section RingRadicals

variable {R V : Type*} [Ring R] [NonUnitalRing V] [Module R V] [Module Rᵐᵒᵖ V]
  [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V]

/-- Unconditional projection of `Ring.deltaRadical`: if
`x ∈ Ring.deltaRadical (DorrohExtension R V)`, then `x.fst ∈ Ring.deltaRadical R`. -/
theorem fst_mem_deltaRadical_of_mem_deltaRadical {x : DorrohExtension R V}
    (hx : x ∈ Ring.deltaRadical (DorrohExtension R V)) : x.fst ∈ Ring.deltaRadical R := by
  refine Ring.mem_deltaRadical_iff.mpr fun u hu ↦ ?_
  have hsum : IsUnit (x + inl u) := Ring.mem_deltaRadical_iff.mp hx (inl u) (isUnit_inl.mpr hu)
  simpa only [fst_add, fst_inl] using isUnit_fst_of_isUnit hsum

/-- Unconditional projection of `Ring.jacobson`: if `x ∈ Ring.jacobson (DorrohExtension R V)`, then
`x.fst ∈ Ring.jacobson R`. -/
theorem fst_mem_jacobson_of_mem_jacobson {x : DorrohExtension R V}
    (hx : x ∈ Ring.jacobson (DorrohExtension R V)) : x.fst ∈ Ring.jacobson R := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun s ↦ ?_
  have h1 : IsUnit (1 + x * inl s) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hx (inl s)
  simpa only [fst_add, fst_one, fst_mul, fst_inl] using isUnit_fst_of_isUnit h1

/-- **$\Delta$-radical of a right quasi-regular Dorroh extension**:
`x ∈ Ring.deltaRadical (DorrohExtension R V)` holds if and only if `x.fst ∈ Ring.deltaRadical R`. -/
theorem mem_deltaRadical_iff (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0)
    {x : DorrohExtension R V} :
    x ∈ Ring.deltaRadical (DorrohExtension R V) ↔ x.fst ∈ Ring.deltaRadical R := by
  refine ⟨fst_mem_deltaRadical_of_mem_deltaRadical, fun hx ↦ ?_⟩
  refine Ring.mem_deltaRadical_iff.mpr fun u hu ↦ ?_
  rw [isUnit_iff_isUnit_fst hqr, fst_add]
  exact Ring.mem_deltaRadical_iff.mp hx u.fst (isUnit_fst_of_isUnit hu)

/-- When `V` is right quasi-regular, every `inr v` (`v : V`) belongs to
`Ring.deltaRadical (DorrohExtension R V)`. -/
theorem inr_mem_deltaRadical (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) (v : V) :
    (inr v : DorrohExtension R V) ∈ Ring.deltaRadical (DorrohExtension R V) :=
  (mem_deltaRadical_iff hqr).mpr (Ring.deltaRadical R).zero_mem

/-- When `V` is right quasi-regular, `Ring.deltaRadical (DorrohExtension R V)` is the preimage of
`Ring.deltaRadical R` under `fstRingHom R V`. -/
theorem deltaRadical_eq_comap_fstRingHom (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    Ring.deltaRadical (DorrohExtension R V) =
      (Ring.deltaRadical R).comap (fstRingHom R V : DorrohExtension R V →ₙ+* R) := by
  ext x; exact mem_deltaRadical_iff hqr

/-- Product description $\Delta(D(R, V)) = \Delta(R) \times V$ under `DorrohExtension.equiv`. -/
theorem equiv_image_deltaRadical (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    equiv R V '' (Ring.deltaRadical (DorrohExtension R V) : Set (DorrohExtension R V)) =
      (Ring.deltaRadical R : Set R) ×ˢ Set.univ := by
  ext ⟨r, v⟩
  simp only [Set.mem_image, SetLike.mem_coe, mem_deltaRadical_iff hqr, equiv_apply, Prod.mk.injEq,
    Set.mem_prod, Set.mem_univ, and_true]
  exact ⟨fun ⟨x, hx, hrx, _⟩ ↦ hrx ▸ hx, fun hr ↦ ⟨⟨r, v⟩, hr, rfl, rfl⟩⟩

/-- **Jacobson radical of a right quasi-regular Dorroh extension**:
`x ∈ Ring.jacobson (DorrohExtension R V)` holds if and only if `x.fst ∈ Ring.jacobson R`. -/
theorem mem_jacobson_iff (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0)
    {x : DorrohExtension R V} :
    x ∈ Ring.jacobson (DorrohExtension R V) ↔ x.fst ∈ Ring.jacobson R := by
  refine ⟨fst_mem_jacobson_of_mem_jacobson, fun hx ↦ ?_⟩
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun y ↦ ?_
  rw [isUnit_iff_isUnit_fst hqr, fst_add, fst_one, fst_mul]
  exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hx y.fst

/-- When `V` is right quasi-regular, every `inr v` (`v : V`) belongs to
`Ring.jacobson (DorrohExtension R V)`. -/
theorem inr_mem_jacobson (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) (v : V) :
    (inr v : DorrohExtension R V) ∈ Ring.jacobson (DorrohExtension R V) :=
  (mem_jacobson_iff hqr).mpr (Ring.jacobson R).zero_mem

/-- When `V` is right quasi-regular, `Ring.jacobson (DorrohExtension R V)` is the preimage of
`Ring.jacobson R` under `fstRingHom R V`. -/
theorem jacobson_eq_comap_fstRingHom (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    Ring.jacobson (DorrohExtension R V) = (Ring.jacobson R).comap (fstRingHom R V) := by
  ext x; exact mem_jacobson_iff hqr

/-- Product description $J(D(R, V)) = J(R) \times V$ under `DorrohExtension.equiv`. -/
theorem equiv_image_jacobson (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    equiv R V '' (Ring.jacobson (DorrohExtension R V) : Set (DorrohExtension R V)) =
      (Ring.jacobson R : Set R) ×ˢ Set.univ := by
  ext ⟨r, v⟩
  simp only [Set.mem_image, SetLike.mem_coe, mem_jacobson_iff hqr, equiv_apply, Prod.mk.injEq,
    Set.mem_prod, Set.mem_univ, and_true]
  exact ⟨fun ⟨x, hx, hrx, _⟩ ↦ hrx ▸ hx, fun hr ↦ ⟨⟨r, v⟩, hr, rfl, rfl⟩⟩

end RingRadicals

end UnitsAndRadicals

/-! ### 4. Descent and ascent of clean and quasipolar structure -/

section CommuteInl

variable {R V : Type*} [Semiring R] [NonUnitalNonAssocSemiring V] [Module R V] [Module Rᵐᵒᵖ V]

/-- Whenever `e : R` centralizes `V` (`∀ v : V, e • v = MulOpposite.op e • v`), `inl e` commutes
with `y : DorrohExtension R V` if and only if `e` commutes with `y.fst`. -/
theorem commute_inl_iff_of_smul_eq {e : R} (he : ∀ v : V, e • v = MulOpposite.op e • v)
    {y : DorrohExtension R V} :
    Commute (inl e : DorrohExtension R V) y ↔ Commute e y.fst := by
  simp only [commute_iff_eq, DorrohExtension.ext_iff, fst_mul, snd_mul, fst_inl, snd_inl,
    add_zero, zero_mul, smul_zero, zero_add, mul_zero, he y.snd, and_true]

end CommuteInl

section CleanAndQuasipolar

variable {R V : Type*} [Ring R] [NonUnitalRing V] [Module R V] [Module Rᵐᵒᵖ V]
  [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V]

/-- If `P ∈ Ring.doubleCommutant (inl r : DorrohExtension R V)`, then
`P.fst ∈ Ring.doubleCommutant r`. -/
theorem fst_mem_doubleCommutant_of_inl {r : R} {P : DorrohExtension R V}
    (hP : P ∈ Ring.doubleCommutant (inl r : DorrohExtension R V)) :
    P.fst ∈ Ring.doubleCommutant r := by
  refine Ring.mem_doubleCommutant_iff.mpr fun x hx ↦ ?_
  have hx_inl : (inl x : DorrohExtension R V) ∈ Ring.commutant (inl r : DorrohExtension R V) := by
    rw [Ring.mem_commutant_iff, inl_mul_inl, inl_mul_inl, Ring.mem_commutant_iff.mp hx]
  simpa only [fst_mul, fst_inl] using
    congrArg fst (Ring.mem_doubleCommutant_iff.mp hP (inl x) hx_inl)

/-- If `p ∈ Ring.doubleCommutant x.fst` centralizes `V` (`∀ v : V, p • v = MulOpposite.op p • v`),
then `inl p ∈ Ring.doubleCommutant x`. -/
theorem inl_mem_doubleCommutant {x : DorrohExtension R V} {p : R}
    (hp : p ∈ Ring.doubleCommutant x.fst) (hp_smul : ∀ v : V, p • v = MulOpposite.op p • v) :
    (inl p : DorrohExtension R V) ∈ Ring.doubleCommutant x := by
  refine Ring.mem_doubleCommutant_iff.mpr fun y hy ↦ ?_
  have hy_fst : y.fst ∈ Ring.commutant x.fst :=
    Ring.mem_commutant_iff.mpr
      (by simpa only [fst_mul] using congrArg fst (Ring.mem_commutant_iff.mp hy))
  have hcomm_fst : Commute p y.fst := (Ring.mem_doubleCommutant_iff.mp hp y.fst hy_fst).symm
  exact ((commute_inl_iff_of_smul_eq hp_smul).mpr hcomm_fst).symm.eq

variable (R V) in
/-- **Unconditional $\Delta$-quasipolar descent**: if `DorrohExtension R V` is $\Delta$-quasipolar,
then `R` is $\Delta$-quasipolar. -/
theorem isDeltaQuasipolarRing_of_dorrohExtension
    [Ring.IsDeltaQuasipolarRing (DorrohExtension R V)] : Ring.IsDeltaQuasipolarRing R := by
  refine ⟨fun r ↦ ?_⟩
  obtain ⟨P, hP_idem, hP_dc, hP_rad⟩ :=
    Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem (inl r : DorrohExtension R V)
  refine ⟨P.fst, hP_idem.map (fstRingHom R V), fst_mem_doubleCommutant_of_inl hP_dc, ?_⟩
  simpa only [fst_add, fst_inl] using fst_mem_deltaRadical_of_mem_deltaRadical hP_rad

variable (R V) in
/-- **Unconditional $J$-quasipolar descent**: if `DorrohExtension R V` is $J$-quasipolar, then `R`
is $J$-quasipolar. -/
theorem isJQuasipolarRing_of_dorrohExtension
    [Ring.IsJQuasipolarRing (DorrohExtension R V)] : Ring.IsJQuasipolarRing R := by
  refine ⟨fun r ↦ ?_⟩
  obtain ⟨P, hP_idem, hP_dc, hP_rad⟩ :=
    Ring.IsJQuasipolarRing.isJQuasipolarElem (inl r : DorrohExtension R V)
  refine ⟨P.fst, hP_idem.map (fstRingHom R V), fst_mem_doubleCommutant_of_inl hP_dc, ?_⟩
  simpa only [fst_add, fst_inl] using fst_mem_jacobson_of_mem_jacobson hP_rad

variable (R V) in
/-- **Unconditional strongly $\Delta$-clean descent**: if `DorrohExtension R V` is strongly
$\Delta$-clean, then `R` is strongly $\Delta$-clean. -/
theorem isStronglyDeltaCleanRing_of_dorrohExtension
    [Ring.IsStronglyDeltaCleanRing (DorrohExtension R V)] : Ring.IsStronglyDeltaCleanRing R := by
  refine ⟨fun r ↦ ?_⟩
  obtain ⟨E, D, hE, hD, hED, hr⟩ :=
    Ring.IsStronglyDeltaCleanRing.isStronglyDeltaCleanElem (inl r : DorrohExtension R V)
  refine ⟨E.fst, D.fst, hE.map (fstRingHom R V), fst_mem_deltaRadical_of_mem_deltaRadical hD,
    hED.map (fstRingHom R V), ?_⟩
  simpa only [fst_inl, fst_add] using congrArg fst hr

/-- **$\Delta$-quasipolar ascent**: if `R` is $\Delta$-quasipolar, idempotents of `R` centralize
`V`, and `V` is right quasi-regular, then `DorrohExtension R V` is $\Delta$-quasipolar. -/
theorem isDeltaQuasipolarRing_of_base [Ring.IsDeltaQuasipolarRing R]
    (hidem : ∀ e : R, IsIdempotentElem e → ∀ v : V, e • v = MulOpposite.op e • v)
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    Ring.IsDeltaQuasipolarRing (DorrohExtension R V) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨p, hp_idem, hp_dc, hp_rad⟩ := Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem x.fst
  refine ⟨inl p, hp_idem.map (inlRingHom R V),
    inl_mem_doubleCommutant hp_dc (hidem p hp_idem), ?_⟩
  rwa [mem_deltaRadical_iff hqr, fst_add, fst_inl]

/-- **$J$-quasipolar ascent**: if `R` is $J$-quasipolar, idempotents of `R` centralize `V`, and `V`
is right quasi-regular, then `DorrohExtension R V` is $J$-quasipolar. -/
theorem isJQuasipolarRing_of_base [Ring.IsJQuasipolarRing R]
    (hidem : ∀ e : R, IsIdempotentElem e → ∀ v : V, e • v = MulOpposite.op e • v)
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    Ring.IsJQuasipolarRing (DorrohExtension R V) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨p, hp_idem, hp_dc, hp_rad⟩ := Ring.IsJQuasipolarRing.isJQuasipolarElem x.fst
  refine ⟨inl p, hp_idem.map (inlRingHom R V),
    inl_mem_doubleCommutant hp_dc (hidem p hp_idem), ?_⟩
  rwa [mem_jacobson_iff hqr, fst_add, fst_inl]

/-- **Strongly $\Delta$-clean ascent**: if `R` is strongly $\Delta$-clean, idempotents of `R`
centralize `V`, and `V` is right quasi-regular, then `DorrohExtension R V` is strongly
$\Delta$-clean. -/
theorem isStronglyDeltaCleanRing_of_base [Ring.IsStronglyDeltaCleanRing R]
    (hidem : ∀ e : R, IsIdempotentElem e → ∀ v : V, e • v = MulOpposite.op e • v)
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    Ring.IsStronglyDeltaCleanRing (DorrohExtension R V) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨e, d, he, hd, hed, hx⟩ := Ring.IsStronglyDeltaCleanRing.isStronglyDeltaCleanElem x.fst
  refine ⟨inl e, ⟨d, x.snd⟩, he.map (inlRingHom R V), (mem_deltaRadical_iff hqr).mpr hd,
    (commute_inl_iff_of_smul_eq (hidem e he)).mpr hed, ?_⟩
  ext
  · exact hx
  · simp

/-- When `V` centralizes idempotents of `R` and is right quasi-regular, `DorrohExtension R V` is
$\Delta$-quasipolar if and only if `R` is $\Delta$-quasipolar. -/
theorem isDeltaQuasipolarRing_iff
    (hidem : ∀ e : R, IsIdempotentElem e → ∀ v : V, e • v = MulOpposite.op e • v)
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    Ring.IsDeltaQuasipolarRing (DorrohExtension R V) ↔ Ring.IsDeltaQuasipolarRing R :=
  ⟨fun _ ↦ isDeltaQuasipolarRing_of_dorrohExtension R V,
   fun _ ↦ isDeltaQuasipolarRing_of_base hidem hqr⟩

/-- When `V` centralizes idempotents of `R` and is right quasi-regular, `DorrohExtension R V` is
$J$-quasipolar if and only if `R` is $J$-quasipolar. -/
theorem isJQuasipolarRing_iff
    (hidem : ∀ e : R, IsIdempotentElem e → ∀ v : V, e • v = MulOpposite.op e • v)
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    Ring.IsJQuasipolarRing (DorrohExtension R V) ↔ Ring.IsJQuasipolarRing R :=
  ⟨fun _ ↦ isJQuasipolarRing_of_dorrohExtension R V,
   fun _ ↦ isJQuasipolarRing_of_base hidem hqr⟩

/-- When `V` centralizes idempotents of `R` and is right quasi-regular, `DorrohExtension R V` is
strongly $\Delta$-clean if and only if `R` is strongly $\Delta$-clean. -/
theorem isStronglyDeltaCleanRing_iff
    (hidem : ∀ e : R, IsIdempotentElem e → ∀ v : V, e • v = MulOpposite.op e • v)
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    Ring.IsStronglyDeltaCleanRing (DorrohExtension R V) ↔ Ring.IsStronglyDeltaCleanRing R :=
  ⟨fun _ ↦ isStronglyDeltaCleanRing_of_dorrohExtension R V,
   fun _ ↦ isStronglyDeltaCleanRing_of_base hidem hqr⟩

end CleanAndQuasipolar

/-! ### 5. Concrete local and polynomial Dorroh extensions over $\mathbb{Z}_{(2)}$ -/

section IntAtTwoInstantiation

local instance instIsPrimeSpanTwoIntDorroh : (Ideal.span {(2 : ℤ)}).IsPrime := by
  refine (Ideal.span_singleton_prime (by decide)).mpr
    ⟨by decide, fun ⟨u, hu⟩ ↦ ?_, fun a b ⟨_, hk⟩ ↦ ?_⟩
  · have h1 : (2 : ℤ) * ↑u⁻¹ = 1 := hu ▸ u.mul_inv
    omega
  · by_cases ha : (2 : ℤ) ∣ a
    · exact Or.inl ha
    · right
      by_contra hb
      have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hmul : (a * b) % 2 = 1 := by rw [Int.mul_emod, ha1, hb1]; decide
      omega

/-- The localization $\mathbb{Z}_{(2)}$ of `ℤ` at the prime ideal `(2)`. -/
abbrev IntAtTwo : Type := Localization.AtPrime (Ideal.span {(2 : ℤ)})

/-- The unique maximal ideal $2\mathbb{Z}_{(2)}$ of $\mathbb{Z}_{(2)}$, viewed as a non-unital
subring. -/
abbrev TwoIntAtTwo : Type := Ideal.asNonUnitalSubring (IsLocalRing.maximalIdeal IntAtTwo)

/-- The unique maximal ideal of $\mathbb{Z}_{(2)}$ is generated by `2`:
`IsLocalRing.maximalIdeal IntAtTwo = Ideal.span {(2 : IntAtTwo)}`. -/
theorem maximalIdeal_intAtTwo_eq_span_two :
    IsLocalRing.maximalIdeal IntAtTwo = Ideal.span {(2 : IntAtTwo)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton, map_ofNat]

/-- `(2 : IntAtTwo)` belongs to the maximal ideal of `IntAtTwo`. -/
theorem two_mem_maximalIdeal_intAtTwo : (2 : IntAtTwo) ∈ IsLocalRing.maximalIdeal IntAtTwo := by
  rw [maximalIdeal_intAtTwo_eq_span_two]; exact Ideal.mem_span_singleton_self (2 : IntAtTwo)

/-- `(2 : IntAtTwo)` is nonzero in `IntAtTwo`. -/
theorem two_ne_zero_intAtTwo : (2 : IntAtTwo) ≠ 0 := by
  have hinj : Function.Injective (algebraMap ℤ IntAtTwo) :=
    IsLocalization.injective IntAtTwo (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  intro h
  exact absurd (hinj (by simpa using h : algebraMap ℤ IntAtTwo 2 = algebraMap ℤ IntAtTwo 0))
    (by decide)

/-- The non-unital subring $V_2 = 2\mathbb{Z}_{(2)}$ (`TwoIntAtTwo`) is nontrivial, witnessed by
`⟨2, ...⟩ ≠ 0`. -/
instance instNontrivialTwoIntAtTwo : Nontrivial TwoIntAtTwo :=
  ⟨⟨⟨2, Ideal.mem_asNonUnitalSubring.mpr two_mem_maximalIdeal_intAtTwo⟩, 0,
    fun h ↦ two_ne_zero_intAtTwo (congrArg Subtype.val h)⟩⟩

/-- In `IntAtTwo`, `Ring.jacobson IntAtTwo` equals `IsLocalRing.maximalIdeal IntAtTwo`. -/
theorem jacobson_intAtTwo_eq_maximalIdeal :
    Ring.jacobson IntAtTwo = IsLocalRing.maximalIdeal IntAtTwo := by
  rw [← Ideal.jacobson_bot]; exact IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top

/-- In `IntAtTwo`, `Ring.deltaRadical IntAtTwo` coincides with `TwoIntAtTwo`. -/
theorem deltaRadical_intAtTwo_eq_twoIntAtTwo :
    Ring.deltaRadical IntAtTwo = Ideal.asNonUnitalSubring (IsLocalRing.maximalIdeal IntAtTwo) := by
  rw [Ring.deltaRadical_eq_jacobson_of_isLocalRing, jacobson_intAtTwo_eq_maximalIdeal]

/-- Every element of `TwoIntAtTwo` ($2\mathbb{Z}_{(2)}$) admits a right quasi-inverse in
`TwoIntAtTwo`. -/
theorem exists_right_quasiInverse_twoIntAtTwo (v : TwoIntAtTwo) :
    ∃ w : TwoIntAtTwo, v + w + v * w = 0 :=
  Ideal.exists_right_quasiInverse_asNonUnitalSubring jacobson_intAtTwo_eq_maximalIdeal.symm.le v

/-- Every idempotent of `IntAtTwo` centralizes `TwoIntAtTwo`. -/
theorem idempotent_smul_eq_op_smul_twoIntAtTwo (e : IntAtTwo) (_ : IsIdempotentElem e)
    (v : TwoIntAtTwo) : e • v = MulOpposite.op e • v :=
  (op_smul_eq_smul e v).symm

/-- Unit characterization in $D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)})$: `x` is a unit if and only if
`x.fst ∉ Ideal.span {(2 : IntAtTwo)}`. -/
theorem isUnit_intAtTwo_iff {x : DorrohExtension IntAtTwo TwoIntAtTwo} :
    IsUnit x ↔ x.fst ∉ Ideal.span {(2 : IntAtTwo)} := by
  rw [isUnit_iff_isUnit_fst exists_right_quasiInverse_twoIntAtTwo,
    ← maximalIdeal_intAtTwo_eq_span_two, IsLocalRing.notMem_maximalIdeal]

/-- Concrete unit witness `(3, -2)` in $D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)})$. -/
theorem isUnit_three_neg_two_intAtTwo :
    IsUnit (⟨3, ⟨-2, Ideal.mem_asNonUnitalSubring.mpr
      ((IsLocalRing.maximalIdeal IntAtTwo).neg_mem two_mem_maximalIdeal_intAtTwo)⟩⟩ :
        DorrohExtension IntAtTwo TwoIntAtTwo) := by
  rw [isUnit_intAtTwo_iff, ← maximalIdeal_intAtTwo_eq_span_two]
  change (3 : IntAtTwo) ∉ IsLocalRing.maximalIdeal IntAtTwo
  rw [← map_ofNat (algebraMap ℤ IntAtTwo) 3,
    IsLocalization.AtPrime.to_map_mem_maximal_iff IntAtTwo (Ideal.span {(2 : ℤ)}) 3,
    Ideal.mem_span_singleton]
  decide

/-- Membership in $\Delta(D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)}))$ is equivalent to
`x.fst ∈ Ideal.span {(2 : IntAtTwo)}`. -/
theorem mem_deltaRadical_intAtTwo_iff {x : DorrohExtension IntAtTwo TwoIntAtTwo} :
    x ∈ Ring.deltaRadical (DorrohExtension IntAtTwo TwoIntAtTwo) ↔
      x.fst ∈ Ideal.span {(2 : IntAtTwo)} := by
  rw [mem_deltaRadical_iff exists_right_quasiInverse_twoIntAtTwo,
    deltaRadical_intAtTwo_eq_twoIntAtTwo, Ideal.mem_asNonUnitalSubring,
    maximalIdeal_intAtTwo_eq_span_two]

/-- Membership in $J(D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)}))$ is equivalent to
`x.fst ∈ Ideal.span {(2 : IntAtTwo)}`. -/
theorem mem_jacobson_intAtTwo_iff {x : DorrohExtension IntAtTwo TwoIntAtTwo} :
    x ∈ Ring.jacobson (DorrohExtension IntAtTwo TwoIntAtTwo) ↔
      x.fst ∈ Ideal.span {(2 : IntAtTwo)} := by
  rw [mem_jacobson_iff exists_right_quasiInverse_twoIntAtTwo,
    jacobson_intAtTwo_eq_maximalIdeal, maximalIdeal_intAtTwo_eq_span_two]

/-- Over $\mathbb{Z}_{(2)}$, the $\Delta$-radical and Jacobson radical of
$D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)})$ coincide and both equal
$2\mathbb{Z}_{(2)} \times 2\mathbb{Z}_{(2)}$. -/
theorem deltaRadical_intAtTwo_eq_jacobson :
    Ring.deltaRadical (DorrohExtension IntAtTwo TwoIntAtTwo) =
      Ideal.asNonUnitalSubring (Ring.jacobson (DorrohExtension IntAtTwo TwoIntAtTwo)) := by
  ext x
  rw [mem_deltaRadical_intAtTwo_iff, Ideal.mem_asNonUnitalSubring, mem_jacobson_intAtTwo_iff]

private lemma mem_or_add_one_mem_jacobson_intAtTwo (x : IntAtTwo) :
    x ∈ Ring.jacobson IntAtTwo ∨ x + 1 ∈ Ring.jacobson IntAtTwo := by
  rw [jacobson_intAtTwo_eq_maximalIdeal]
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Ideal.span {(2 : ℤ)}).primeCompl x
  by_cases ha : (2 : ℤ) ∣ a
  · exact Or.inl ((IsLocalization.AtPrime.mk'_mem_maximal_iff IntAtTwo
      (Ideal.span {(2 : ℤ)}) a s).mpr (Ideal.mem_span_singleton.mpr ha))
  · right
    have hs : ¬ (2 : ℤ) ∣ (s : ℤ) := fun hd ↦ s.property (Ideal.mem_span_singleton.mpr hd)
    have has : (2 : ℤ) ∣ a + (s : ℤ) := by omega
    obtain ⟨u, hu⟩ := IsLocalization.map_units IntAtTwo s
    have hprod : (IsLocalization.mk' IntAtTwo a s + 1) * (u : IntAtTwo) =
        algebraMap ℤ IntAtTwo (a + (s : ℤ)) := by
      rw [hu, add_mul, one_mul, IsLocalization.mk'_spec, ← map_add]
    have hmap_mem : algebraMap ℤ IntAtTwo (a + (s : ℤ)) ∈ IsLocalRing.maximalIdeal IntAtTwo :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff IntAtTwo (Ideal.span {(2 : ℤ)}) _).mpr
        (Ideal.mem_span_singleton.mpr has)
    have hinv := (IsLocalRing.maximalIdeal IntAtTwo).mul_mem_right (↑u⁻¹ : IntAtTwo)
      (hprod ▸ hmap_mem)
    simpa only [mul_assoc, u.mul_inv, mul_one] using hinv

/-- The localization $\mathbb{Z}_{(2)}$ (`IntAtTwo`) is a $J$-quasipolar ring. -/
instance isJQuasipolarRing_intAtTwo : Ring.IsJQuasipolarRing IntAtTwo where
  isJQuasipolarElem x := by
    rcases mem_or_add_one_mem_jacobson_intAtTwo x with hx | hx1
    · exact ⟨0, IsIdempotentElem.zero, (Ring.doubleCommutant x).zero_mem, by simpa using hx⟩
    · exact ⟨1, IsIdempotentElem.one, (Ring.doubleCommutant x).one_mem, hx1⟩

/-- The localization $\mathbb{Z}_{(2)}$ (`IntAtTwo`) is a $\Delta$-quasipolar ring. -/
instance isDeltaQuasipolarRing_intAtTwo : Ring.IsDeltaQuasipolarRing IntAtTwo where
  isDeltaQuasipolarElem x := by
    obtain ⟨p, hp, hp_dc, hxp⟩ := Ring.IsJQuasipolarRing.isJQuasipolarElem x
    exact ⟨p, hp, hp_dc, Ring.mem_deltaRadical_of_mem_jacobson hxp⟩

/-- The localization $\mathbb{Z}_{(2)}$ (`IntAtTwo`) is a strongly $\Delta$-clean ring. -/
instance isStronglyDeltaCleanRing_intAtTwo : Ring.IsStronglyDeltaCleanRing IntAtTwo where
  isStronglyDeltaCleanElem x := by
    rcases mem_or_add_one_mem_jacobson_intAtTwo (-x) with hnx | hnx1
    · refine ⟨0, x, IsIdempotentElem.zero, ?_, Commute.zero_left x, (zero_add x).symm⟩
      have hx : x ∈ Ring.jacobson IntAtTwo := by simpa using (Ring.jacobson IntAtTwo).neg_mem hnx
      exact Ring.mem_deltaRadical_of_mem_jacobson hx
    · refine ⟨1, x - 1, IsIdempotentElem.one, ?_, Commute.one_left (x - 1), by abel⟩
      have hx1 : x - 1 ∈ Ring.jacobson IntAtTwo := by
        have heq : -(-x + 1) = x - 1 := by abel
        exact heq ▸ (Ring.jacobson IntAtTwo).neg_mem hnx1
      exact Ring.mem_deltaRadical_of_mem_jacobson hx1

/-- The concrete Dorroh extension $D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)})$ is $J$-quasipolar. -/
instance isJQuasipolarRing_dorroh_intAtTwo :
    Ring.IsJQuasipolarRing (DorrohExtension IntAtTwo TwoIntAtTwo) :=
  isJQuasipolarRing_of_base idempotent_smul_eq_op_smul_twoIntAtTwo
    exists_right_quasiInverse_twoIntAtTwo

/-- The concrete Dorroh extension $D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)})$ is
$\Delta$-quasipolar. -/
instance isDeltaQuasipolarRing_dorroh_intAtTwo :
    Ring.IsDeltaQuasipolarRing (DorrohExtension IntAtTwo TwoIntAtTwo) :=
  isDeltaQuasipolarRing_of_base idempotent_smul_eq_op_smul_twoIntAtTwo
    exists_right_quasiInverse_twoIntAtTwo

/-- The concrete Dorroh extension $D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)})$ is strongly
$\Delta$-clean. -/
instance isStronglyDeltaCleanRing_dorroh_intAtTwo :
    Ring.IsStronglyDeltaCleanRing (DorrohExtension IntAtTwo TwoIntAtTwo) :=
  isStronglyDeltaCleanRing_of_base idempotent_smul_eq_op_smul_twoIntAtTwo
    exists_right_quasiInverse_twoIntAtTwo

/-! #### Separating polynomial evaluation extension $D(\mathbb{Z}_{(2)}[X], 2\mathbb{Z}_{(2)})$ -/

/-- Left `Polynomial IntAtTwo`-module structure on `TwoIntAtTwo` via evaluation at `0`:
`f • v := (f.eval 0) • v`. -/
instance instModulePolyTwoIntAtTwo : Module (Polynomial IntAtTwo) TwoIntAtTwo where
  smul f v := f.eval 0 • v
  one_smul v := by
    change (1 : Polynomial IntAtTwo).eval 0 • v = v; rw [Polynomial.eval_one, one_smul]
  mul_smul f g v := by
    change (f * g).eval 0 • v = f.eval 0 • (g.eval 0 • v); rw [Polynomial.eval_mul, mul_smul]
  smul_zero f := smul_zero (f.eval 0)
  smul_add f v w := smul_add (f.eval 0) v w
  add_smul f g v := by
    change (f + g).eval 0 • v = f.eval 0 • v + g.eval 0 • v; rw [Polynomial.eval_add, add_smul]
  zero_smul v := by
    change (0 : Polynomial IntAtTwo).eval 0 • v = 0; rw [Polynomial.eval_zero, zero_smul]

/-- Right `Polynomial IntAtTwo`-module structure on `TwoIntAtTwo` via evaluation at `0`:
`MulOpposite.op f • v := MulOpposite.op (f.eval 0) • v`. -/
instance instModuleOpPolyTwoIntAtTwo : Module (Polynomial IntAtTwo)ᵐᵒᵖ TwoIntAtTwo where
  smul f v := MulOpposite.op (f.unop.eval 0) • v
  one_smul v := by
    change MulOpposite.op ((1 : Polynomial IntAtTwo).eval 0) • v = v
    rw [Polynomial.eval_one, MulOpposite.op_one, one_smul]
  mul_smul f g v := by
    change MulOpposite.op ((g.unop * f.unop).eval 0) • v =
      MulOpposite.op (f.unop.eval 0) • (MulOpposite.op (g.unop.eval 0) • v)
    rw [Polynomial.eval_mul, MulOpposite.op_mul, mul_smul]
  smul_zero f := smul_zero (MulOpposite.op (f.unop.eval 0))
  smul_add f v w := smul_add (MulOpposite.op (f.unop.eval 0)) v w
  add_smul f g v := by
    change MulOpposite.op ((f.unop + g.unop).eval 0) • v =
      MulOpposite.op (f.unop.eval 0) • v + MulOpposite.op (g.unop.eval 0) • v
    rw [Polynomial.eval_add, MulOpposite.op_add, add_smul]
  zero_smul v := by
    change MulOpposite.op ((0 : Polynomial IntAtTwo).eval 0) • v = 0
    rw [Polynomial.eval_zero, MulOpposite.op_zero, zero_smul]

@[simp] theorem poly_smul_twoIntAtTwo (f : Polynomial IntAtTwo) (v : TwoIntAtTwo) :
    f • v = f.eval 0 • v := rfl

@[simp] theorem op_poly_smul_twoIntAtTwo (f : Polynomial IntAtTwo) (v : TwoIntAtTwo) :
    MulOpposite.op f • v = MulOpposite.op (f.eval 0) • v := rfl

/-- Symmetric scalar action of `Polynomial IntAtTwo` on `TwoIntAtTwo` via evaluation at `0`. -/
instance instIsCentralScalarPolyTwoIntAtTwo :
    IsCentralScalar (Polynomial IntAtTwo) TwoIntAtTwo where
  op_smul_eq_smul f v := op_smul_eq_smul (f.eval 0) v

/-- `TwoIntAtTwo` is a Dorroh bimodule over `Polynomial IntAtTwo` via evaluation at `0`. -/
instance instIsDorrohBimodulePolyTwoIntAtTwo :
    Ring.IsDorrohBimodule (Polynomial IntAtTwo) TwoIntAtTwo where
  smul_mul_assoc f v w := Ring.IsDorrohBimodule.smul_mul_assoc (f.eval 0) v w
  op_smul_mul_eq_mul_smul f v w := Ring.IsDorrohBimodule.op_smul_mul_eq_mul_smul (f.eval 0) v w
  op_smul_mul f v w := Ring.IsDorrohBimodule.op_smul_mul (f.eval 0) v w

private lemma mem_deltaRadical_poly_intAtTwo {f : Polynomial IntAtTwo} :
    f ∈ Ring.deltaRadical (Polynomial IntAtTwo) ↔
      ∃ r ∈ Ideal.span {(2 : IntAtTwo)}, Polynomial.C r = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨r, hr, hrf⟩ ↦ ?_⟩
  · have hf1 : IsUnit (f + 1) := Ring.mem_deltaRadical_iff.mp hf 1 isUnit_one
    obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp hf1
    refine ⟨u - 1, ?_, ?_⟩
    · rw [← maximalIdeal_intAtTwo_eq_span_two, ← Ideal.mem_asNonUnitalSubring,
        ← deltaRadical_intAtTwo_eq_twoIntAtTwo, Ring.mem_deltaRadical_iff]
      intro v hv
      have hsum : IsUnit (f + Polynomial.C v) :=
        Ring.mem_deltaRadical_iff.mp hf _ (Polynomial.isUnit_C.mpr hv)
      have heq : Polynomial.C (u - 1 + v) = f + Polynomial.C v := by
        rw [map_add, map_sub, map_one, hu, add_sub_cancel_right]
      exact Polynomial.isUnit_C.mp (heq ▸ hsum)
    · rw [map_sub, map_one, hu, add_sub_cancel_right]
  · subst hrf
    rw [← maximalIdeal_intAtTwo_eq_span_two, ← Ideal.mem_asNonUnitalSubring,
      ← deltaRadical_intAtTwo_eq_twoIntAtTwo] at hr
    refine Ring.mem_deltaRadical_iff.mpr fun g hg ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.mp hg
    rw [← map_add]
    exact Polynomial.isUnit_C.mpr (Ring.mem_deltaRadical_iff.mp hr u hu)

private lemma mem_jacobson_poly_intAtTwo {f : Polynomial IntAtTwo} :
    f ∈ Ring.jacobson (Polynomial IntAtTwo) ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ (Ring.jacobson _).zero_mem⟩
  have hunit : IsUnit (1 + f * Polynomial.X) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hf Polynomial.X
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hunit
  ext n
  have hc := congrArg (fun p : Polynomial IntAtTwo ↦ p.coeff (n + 1)) hr.symm
  simpa [Polynomial.coeff_one, Polynomial.coeff_C] using hc

/-- In the evaluation Dorroh extension $D(\mathbb{Z}_{(2)}[X], 2\mathbb{Z}_{(2)})$,
`x ∈ Ring.deltaRadical` holds iff `x.fst` is a constant polynomial `C r` with
`r ∈ Ideal.span {(2 : IntAtTwo)}`. -/
theorem mem_deltaRadical_poly_intAtTwo_iff
    {x : DorrohExtension (Polynomial IntAtTwo) TwoIntAtTwo} :
    x ∈ Ring.deltaRadical (DorrohExtension (Polynomial IntAtTwo) TwoIntAtTwo) ↔
      ∃ r ∈ Ideal.span {(2 : IntAtTwo)}, Polynomial.C r = x.fst :=
  (mem_deltaRadical_iff exists_right_quasiInverse_twoIntAtTwo).trans mem_deltaRadical_poly_intAtTwo

/-- In the evaluation Dorroh extension $D(\mathbb{Z}_{(2)}[X], 2\mathbb{Z}_{(2)})$,
`x ∈ Ring.jacobson` holds iff `x.fst = 0`. -/
theorem mem_jacobson_poly_intAtTwo_iff
    {x : DorrohExtension (Polynomial IntAtTwo) TwoIntAtTwo} :
    x ∈ Ring.jacobson (DorrohExtension (Polynomial IntAtTwo) TwoIntAtTwo) ↔ x.fst = 0 :=
  (mem_jacobson_iff exists_right_quasiInverse_twoIntAtTwo).trans mem_jacobson_poly_intAtTwo

/-- In $D(\mathbb{Z}_{(2)}[X], 2\mathbb{Z}_{(2)})$, `Ring.deltaRadical` strictly contains
`Ring.jacobson`, witnessed by `inl 2 ∈ Ring.deltaRadical \ Ring.jacobson`. -/
theorem deltaRadical_poly_intAtTwo_ne_jacobson :
    Ring.deltaRadical (DorrohExtension (Polynomial IntAtTwo) TwoIntAtTwo) ≠
      Ideal.asNonUnitalSubring
        (Ring.jacobson (DorrohExtension (Polynomial IntAtTwo) TwoIntAtTwo)) := by
  intro h
  have h2_mem : (inl 2 : DorrohExtension (Polynomial IntAtTwo) TwoIntAtTwo) ∈
      Ring.deltaRadical (DorrohExtension (Polynomial IntAtTwo) TwoIntAtTwo) := by
    rw [mem_deltaRadical_poly_intAtTwo_iff]
    exact ⟨2, Ideal.mem_span_singleton_self 2, map_ofNat Polynomial.C 2⟩
  rw [h, Ideal.mem_asNonUnitalSubring, mem_jacobson_poly_intAtTwo_iff, fst_inl] at h2_mem
  have h20 : (2 : IntAtTwo) = 0 := by
    simpa using congrArg (fun p : Polynomial IntAtTwo ↦ p.coeff 0) h2_mem
  exact two_ne_zero_intAtTwo h20

end IntAtTwoInstantiation

end DorrohExtension

end Ring

end PaperLib
