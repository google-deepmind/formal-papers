/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.BurnsideMass
public import PaperLib.NumberTheory.ClassFieldHecke.HurwitzIdentity
public import PaperLib.NumberTheory.ClassFieldHecke.SupersingularMass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Subring
public import TauCeti.NumberTheory.NumberField.Global.Orders.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
public import TauCeti.NumberTheory.NumberField.Global.Orders.Picard
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Separable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.QuadraticOrder.Embedding
import TauCeti.NumberTheory.QuadraticOrder.NormOne
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Endomorphism orders of elliptic curves with non-scalar Frobenius

Let `W` be an elliptic curve over a finite field `F` with `q` elements whose Frobenius
endomorphism `π = π_q` does not lie in `ℤ` — which holds for every ordinary curve and for
every curve over a field of non-square cardinality (including odd-degree supersingular curves).
Because `π` is central in `End_F(W)`, the endomorphism ring `End_F(W)` is commutative, finite over
`ℤ` of rank `2`, and identifies with an order `O` in the imaginary quadratic number field
`K = ℚ(π)`.

We attach to `(W, hπ)` its endomorphism order `order hπ`, positive discriminant `endDiscr W hπ`,
automorphism count `|Aut_F(W)| = |Oˣ|`, Picard group size `#Pic(O) = #(primitiveReducedForms D)`,
isogeny transfer isomorphism `isogenyAlgEquiv φ`, invariance on `BurnsideMass.IsoClass`, and the
characterization of full `n`-torsion `E(F)[n] ≃+ (ZMod n)²` via `(π - 1)/n ∈ End_F(W)`.
-/

public section

noncomputable section

open Finset TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open TauCeti.BurnsideMass TauCeti.GlobalNumberFields
open scoped WeierstrassCurve nonZeroDivisors NumberField

namespace TauCeti.EndomorphismOrder

/-! ### Section 1: Unified rank-2 commutative endomorphism ring -/

section RankTwo

variable {F : Type*} [Field F] [Finite F] {W : WeierstrassCurve F} [W.IsElliptic]

/-- On an ordinary curve (`p ∤ a_q`), the Frobenius endomorphism is not an integer. -/
public theorem frobenius_notMem_intCast_of_not_dvd_trace {p : ℕ} (hp : p.Prime) [CharP F p]
    (ht : ¬ (p : ℤ) ∣ W.frobeniusTrace) :
    Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) := fun h ↦ by
  have : ExpChar F p := ExpChar.prime hp
  exact ht <| (WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p W).mp
    (WeierstrassCurve.isSupersingular_of_ofIsogeny_frobeniusIsogeny_mem_range_intCast p W h)

/-- Over a field of non-square cardinality, the Frobenius endomorphism is not an integer. -/
public theorem frobenius_notMem_intCast_of_not_isSquare (hq : ¬ IsSquare (Nat.card F)) :
    Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) :=
  ofIsogeny_frobeniusIsogeny_notMem_range_intCast_of_not_isSquare W.toAffine hq

/-- Whenever `π ∉ ℤ`, a fixed nonzero integer multiplies every `F`-endomorphism into `ℤ[π]`.
Unlike the ordinary-only version, this uses only centrality of `π` (`Hom.frobenius_comp`), so it
also applies to supersingular curves over fields of non-square cardinality. -/
public theorem exists_zsmul_mem_adjoin_frobenius
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ f : Hom W.toAffine W.toAffine,
      N • f ∈ Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)} := by
  set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
  set a := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) π 1
  set v : Hom W.toAffine W.toAffine := 2 • π - a • 1 with hv_def
  have hv : v.dual = -v := Hom.dual_two_nsmul_sub_polar_smul_one π
  have hv₀ : v ≠ 0 := by
    intro h
    have hli := (linearIndependent_one_ofIsogeny_frobeniusIsogeny_iff W.toAffine).2 hπ
    have := LinearIndependent.pair_iff.1 hli (-a) 2 (by
      rw [← h, hv_def, two_zsmul, two_nsmul, neg_smul]; abel)
    omega
  refine ⟨4 * v.degree,
    mul_ne_zero four_ne_zero (Nat.cast_ne_zero.2 ((v.degree_eq_zero_iff).not.2 hv₀)),
    fun f ↦ ?_⟩
  set t := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1
  set u : Hom W.toAffine W.toAffine := 2 • f - t • 1 with hu_def
  have hu : u.dual = -u := Hom.dual_two_nsmul_sub_polar_smul_one f
  have huv : u * v = v * u := by
    have hπu : π * u = u * π := by
      rw [Hom.mul_def, Hom.mul_def]; exact Hom.frobenius_comp u
    rw [hv_def, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← hπu, sub_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul]
  have h2 := Hom.mul_self_eq_neg_degree_of_dual_eq_neg (x := u + v)
    (by rw [Hom.dual_add, hu, hv, neg_add])
  rw [add_mul, mul_add, mul_add, ← huv, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hu,
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv] at h2
  set e : ℤ := u.degree + v.degree - (u + v).degree
  have he : 2 • (u * v) = e • 1 := by
    rw [two_nsmul, sub_smul, add_smul]
    linear_combination (norm := abel_nf) h2
  have key : (2 * (v.degree : ℤ)) • u = -(e • v) := by
    have h3 := congrArg (· * v) he
    simp only [smul_mul_assoc, mul_assoc, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv, mul_neg,
      mul_smul_comm, mul_one, one_mul] at h3
    rw [← h3, smul_neg, neg_neg, mul_smul, two_zsmul, two_nsmul]
  have hf : (4 * (v.degree : ℤ)) • f = (2 * v.degree * t) • 1 - e • v := by
    rw [sub_eq_add_neg, ← key, hu_def]
    module
  rw [hf]
  have hπm : π ∈ Algebra.adjoin ℤ {π} := Algebra.subset_adjoin rfl
  exact sub_mem (zsmul_mem (one_mem _) _) (zsmul_mem (sub_mem (nsmul_mem hπm 2)
    (zsmul_mem (one_mem _) _)) _)

/-- Whenever `π ∉ ℤ`, the `F`-endomorphism ring `Hom W W` is commutative. -/
public theorem mul_comm_of_frobenius_notMem_intCast
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (f g : Hom W.toAffine W.toAffine) : f * g = g * f := by
  obtain ⟨N, hN, hmem⟩ := exists_zsmul_mem_adjoin_frobenius hπ
  have hf := hmem f
  have hg := hmem g
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny,
    Submodule.mem_span_pair] at hf hg
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨c, d, hcd⟩ := hg
  have hcomm : (N • f) * (N • g) = (N • g) * (N • f) := by
    rw [← hab, ← hcd]
    set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
    have hmul : ∀ x y z w : ℤ,
        (x • (1 : Hom W.toAffine W.toAffine) + y • π) * (z • 1 + w • π) =
          (x * z) • 1 + (x * w + y * z) • π + (y * w) • (π * π) := fun x y z w ↦ by
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, add_smul]
      abel
    rw [hmul a b c d, hmul c d a b, mul_comm a c, mul_comm b d, mul_comm a d, mul_comm b c,
      add_comm (d * a)]
  refine smul_right_injective (Hom W.toAffine W.toAffine) (mul_ne_zero hN hN) ?_
  calc (N * N) • (f * g) = (N • f) * (N • g) := by rw [smul_mul_smul_comm]
    _ = (N • g) * (N • f) := hcomm
    _ = (N * N) • (g * f) := by rw [smul_mul_smul_comm]

private theorem exists_injective_linearMap_toSubmodule_adjoin
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    ∃ g : Hom W.toAffine W.toAffine →ₗ[ℤ]
      Subalgebra.toSubmodule (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)}),
      Function.Injective g := by
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_frobenius hπ
  exact ⟨(N • LinearMap.id).codRestrict _ h, fun f f' hff' ↦
    smul_right_injective _ hN (congrArg Subtype.val hff')⟩

/-- Whenever `π ∉ ℤ`, `Hom W W` is a finitely generated `ℤ`-module. -/
public theorem module_finite_hom_of_frobenius_notMem_intCast
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    Module.Finite ℤ (Hom W.toAffine W.toAffine) := by
  obtain ⟨g, hg⟩ := exists_injective_linearMap_toSubmodule_adjoin hπ
  have : Module.Finite ℤ (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)})) := by
    rw [toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny]
    exact Module.Finite.span_of_finite ℤ (Set.toFinite _)
  exact Module.Finite.of_injective g hg

/-- Whenever `π ∉ ℤ`, `Hom W W` has `ℤ`-rank `2`. -/
public theorem finrank_hom_of_frobenius_notMem_intCast
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    Module.finrank ℤ (Hom W.toAffine W.toAffine) = 2 := by
  have := module_finite_hom_of_frobenius_notMem_intCast hπ
  have h2 := (finrank_adjoin_ofIsogeny_frobeniusIsogeny_eq_two_iff W.toAffine).2 hπ
  rw [← Subalgebra.finrank_toSubmodule] at h2
  obtain ⟨g, hg⟩ := exists_injective_linearMap_toSubmodule_adjoin hπ
  exact le_antisymm (h2 ▸ LinearMap.finrank_le_finrank_of_injective hg)
    (h2 ▸ Submodule.finrank_le _)

end RankTwo

/-! ### Section 2: `QuadraticEnd`, `FractionField`, `order`, and `endDiscr` -/

/-- Type synonym giving `Hom W W` its `CommRing` instance whenever `π ∉ ℤ`. -/
public def QuadraticEnd {F : Type*} [Field F] [Finite F] {W : WeierstrassCurve F} [W.IsElliptic]
    (_hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) : Type _ :=
  Hom W.toAffine W.toAffine

namespace QuadraticEnd

variable {F : Type*} [Field F] [Finite F] {W : WeierstrassCurve F} [W.IsElliptic]
  (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
    Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))

public instance : CommRing (QuadraticEnd hπ) where
  toRing := inferInstanceAs (Ring (Hom W.toAffine W.toAffine))
  mul_comm := by
    dsimp only [QuadraticEnd]
    exact mul_comm_of_frobenius_notMem_intCast hπ

public instance : IsDomain (QuadraticEnd hπ) :=
  inferInstanceAs (IsDomain (Hom W.toAffine W.toAffine))

public instance : CharZero (QuadraticEnd hπ) :=
  inferInstanceAs (CharZero (Hom W.toAffine W.toAffine))

/-- Identification of `QuadraticEnd hπ` with `Hom W.toAffine W.toAffine`. -/
public def ringEquiv : QuadraticEnd hπ ≃+* Hom W.toAffine W.toAffine := RingEquiv.refl _

public instance : Module.Finite ℤ (QuadraticEnd hπ) := by
  have := module_finite_hom_of_frobenius_notMem_intCast hπ
  exact Module.Finite.equiv (ringEquiv hπ).symm.toAddEquiv.toIntLinearEquiv

@[simp]
public theorem finrank_eq_two : Module.finrank ℤ (QuadraticEnd hπ) = 2 :=
  ((ringEquiv hπ).toAddEquiv.toIntLinearEquiv.finrank_eq).trans
    (finrank_hom_of_frobenius_notMem_intCast hπ)

/-- Fraction field `ℚ(π)` of `QuadraticEnd hπ`. -/
public def FractionField : Type _ := FractionRing (QuadraticEnd hπ)

public instance : Field (FractionField hπ) :=
  inferInstanceAs (Field (FractionRing (QuadraticEnd hπ)))

public instance : CharZero (FractionField hπ) :=
  inferInstanceAs (CharZero (FractionRing (QuadraticEnd hπ)))

public instance : Algebra (QuadraticEnd hπ) (FractionField hπ) :=
  inferInstanceAs (Algebra (QuadraticEnd hπ) (FractionRing (QuadraticEnd hπ)))

public instance : IsFractionRing (QuadraticEnd hπ) (FractionField hπ) :=
  inferInstanceAs (IsFractionRing (QuadraticEnd hπ) (FractionRing (QuadraticEnd hπ)))

@[simp]
public theorem finrank_fractionField_eq_two : Module.finrank ℚ (FractionField hπ) = 2 := by
  rw [IsFractionRing.finrank_eq ℤ ℚ (QuadraticEnd hπ) (FractionField hπ), finrank_eq_two]

public instance : NumberField (FractionField hπ) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    Module.finite_of_finrank_pos (by rw [finrank_fractionField_eq_two]; norm_num)

public instance : Algebra.IsQuadraticExtension ℚ (FractionField hπ) :=
  ⟨finrank_fractionField_eq_two hπ⟩

/-- Full `F`-endomorphism order inside `FractionField hπ`. -/
public def order : NumberFieldOrder (FractionField hπ) :=
  NumberFieldOrder.ofIsFractionRing (QuadraticEnd hπ) (FractionField hπ)

public theorem mem_order {x : FractionField hπ} :
    x ∈ (order hπ).toSubalgebra ↔ ∃ f : QuadraticEnd hπ, algebraMap _ _ f = x :=
  NumberFieldOrder.mem_ofIsFractionRing _ _

/-- Ring isomorphism between `QuadraticEnd hπ` and `(order hπ).toSubalgebra`. -/
public def orderEquiv : QuadraticEnd hπ ≃+* (order hπ).toSubalgebra :=
  NumberFieldOrder.ofIsFractionRingEquiv _ _

@[simp]
public theorem coe_orderEquiv (f : QuadraticEnd hπ) :
    (orderEquiv hπ f : FractionField hπ) = algebraMap (QuadraticEnd hπ) (FractionField hπ) f :=
  NumberFieldOrder.coe_ofIsFractionRingEquiv _ _ f

/-- Canonical ring embedding `Hom W W →+* FractionField hπ`. -/
public def toFractionField : Hom W.toAffine W.toAffine →+* FractionField hπ :=
  (algebraMap (QuadraticEnd hπ) (FractionField hπ)).comp (ringEquiv hπ).symm.toRingHom

public theorem toFractionField_injective : Function.Injective (toFractionField hπ) :=
  (IsFractionRing.injective (QuadraticEnd hπ) (FractionField hπ)).comp
    (ringEquiv hπ).symm.injective

public theorem mem_order_iff_exists_hom {x : FractionField hπ} :
    x ∈ (order hπ).toSubalgebra ↔
      ∃ f : Hom W.toAffine W.toAffine, toFractionField hπ f = x := by
  rw [mem_order]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨ringEquiv hπ f, by simpa [toFractionField] using hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨(ringEquiv hπ).symm f, hf⟩⟩

@[simp]
public theorem toFractionField_mem_order (f : Hom W.toAffine W.toAffine) :
    toFractionField hπ f ∈ (order hπ).toSubalgebra :=
  (mem_order_iff_exists_hom hπ).mpr ⟨f, rfl⟩

/-- Frobenius `π` inside `FractionField hπ`. -/
public def frobenius : FractionField hπ :=
  toFractionField hπ (Hom.ofIsogeny (frobeniusIsogeny W.toAffine))

public theorem frobenius_def :
    frobenius hπ = toFractionField hπ (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) := by rfl

@[simp]
public theorem frobenius_mem_order : frobenius hπ ∈ (order hπ).toSubalgebra :=
  toFractionField_mem_order hπ _

private theorem algebraMap_mem_adjoin_frobenius (f : QuadraticEnd hπ) :
    algebraMap (QuadraticEnd hπ) (FractionField hπ) f ∈
      IntermediateField.adjoin ℚ {frobenius hπ} := by
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_frobenius hπ
  have hf := h (ringEquiv hπ f)
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny,
    Submodule.mem_span_pair] at hf
  obtain ⟨a, b, hab⟩ := hf
  have key := congrArg (toFractionField hπ) hab
  simp only [map_add, map_zsmul, map_one, ← frobenius_def] at key
  have htf : toFractionField hπ (ringEquiv hπ f) =
      algebraMap (QuadraticEnd hπ) (FractionField hπ) f := by
    change algebraMap (QuadraticEnd hπ) (FractionField hπ)
      ((ringEquiv hπ).symm (ringEquiv hπ f)) = _
    rw [RingEquiv.symm_apply_apply]
  have key' : (N : FractionField hπ) * algebraMap (QuadraticEnd hπ) (FractionField hπ) f =
      a + b * frobenius hπ := by
    rw [htf] at key
    simpa only [zsmul_eq_mul, mul_one] using key.symm
  let L := IntermediateField.adjoin ℚ {frobenius hπ}
  have hπm : frobenius hπ ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hN' : (N : FractionField hπ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have hf' : algebraMap (QuadraticEnd hπ) (FractionField hπ) f =
      ((N : FractionField hπ)⁻¹) * (a + b * frobenius hπ) := by
    rw [← key', inv_mul_cancel_left₀ hN']
  rw [hf']
  exact L.mul_mem (L.inv_mem (L.intCast_mem N))
    (L.add_mem (L.intCast_mem a) (L.mul_mem (L.intCast_mem b) hπm))

@[simp]
public theorem adjoin_frobenius_eq_top :
    IntermediateField.adjoin ℚ {frobenius hπ} = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (QuadraticEnd hπ) x
  exact (IntermediateField.adjoin ℚ {frobenius hπ}).div_mem
    (algebraMap_mem_adjoin_frobenius hπ a) (algebraMap_mem_adjoin_frobenius hπ b)

@[simp]
public theorem natDegree_minpoly_frobenius : (minpoly ℚ (frobenius hπ)).natDegree = 2 := by
  have h := IntermediateField.adjoin.finrank
    (Algebra.IsIntegral.isIntegral (R := ℚ) (frobenius hπ))
  rw [adjoin_frobenius_eq_top, IntermediateField.finrank_top', finrank_fractionField_eq_two] at h
  exact h.symm

/-- Characteristic equation `π² - a_q π + q = 0` in `FractionField hπ`. -/
public theorem frobenius_sq_sub_trace_mul_add_card :
    frobenius hπ ^ 2 - W.frobeniusTrace * frobenius hπ + Nat.card F = 0 := by
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
  rw [← Hom.mul_def, ← Hom.one_def] at h
  have key := congrArg (toFractionField hπ) h
  simp only [map_mul, map_sub, map_zsmul, map_nsmul, map_one, ← frobenius_def] at key
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, ← pow_two] at key
  linear_combination key

include hπ in
/-- Strict Hasse inequality `a_q² < 4 q` whenever `π ∉ ℤ`. -/
public theorem frobeniusTrace_sq_lt_four_mul_card :
    W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := by
  have hle := W.frobeniusTrace_sq_le_four_mul_card
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsq : (2 * frobenius hπ - W.frobeniusTrace) ^ 2 = 0 := by
    have hq := frobenius_sq_sub_trace_mul_add_card hπ
    have heq' :
        (W.frobeniusTrace : FractionField hπ) ^ 2 = 4 * (Nat.card F : FractionField hπ) := by
      exact_mod_cast heq
    linear_combination 4 * hq + heq'
  have h0 : 2 * frobenius hπ - W.frobeniusTrace = 0 := sq_eq_zero_iff.mp hsq
  have hrat : frobenius hπ =
      algebraMap ℚ (FractionField hπ) ((W.frobeniusTrace : ℚ) / 2) := by
    have : (2 : FractionField hπ) ≠ 0 := by norm_num
    rw [map_div₀, map_intCast, map_ofNat]
    exact eq_div_of_mul_eq this (by linear_combination h0)
  have hdeg := natDegree_minpoly_frobenius hπ
  rw [hrat, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at hdeg
  omega

public instance : NumberField.IsTotallyComplex (FractionField hπ) where
  isComplex v := by
    apply NumberField.InfinitePlace.not_isReal_iff_isComplex.mp
    intro hv
    let φ := NumberField.InfinitePlace.embedding_of_isReal hv
    have hφ := congrArg φ (frobenius_sq_sub_trace_mul_add_card hπ)
    simp only [map_add, map_sub, map_pow, map_mul, map_intCast, map_natCast, map_zero] at hφ
    have hH : (W.frobeniusTrace : ℝ) ^ 2 < 4 * (Nat.card F : ℝ) := by
      exact_mod_cast frobeniusTrace_sq_lt_four_mul_card hπ
    nlinarith [sq_nonneg (2 * φ (frobenius hπ) - (W.frobeniusTrace : ℝ))]

/-- Every endomorphism `f` has degree equal to its field norm in `FractionField hπ`. -/
public theorem norm_toFractionField (f : Hom W.toAffine W.toAffine) :
    Algebra.norm ℚ (toFractionField hπ f) = (f.degree : ℚ) := by
  by_cases hrat : toFractionField hπ f ∈ Set.range (algebraMap ℚ (FractionField hπ))
  · obtain ⟨q, hq⟩ := hrat
    have hint : IsIntegral ℤ (algebraMap ℚ (FractionField hπ) q) := by
      rw [hq]
      exact (order hπ).le_ringOfIntegers (toFractionField_mem_order hπ f)
    have hintQ : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp hint
    obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
    have hqm :
        algebraMap ℚ (FractionField hπ) (algebraMap ℤ ℚ m) = (m : FractionField hπ) := by
      rw [← IsScalarTower.algebraMap_apply ℤ ℚ (FractionField hπ), eq_intCast]
    have hf : f = m • 1 := toFractionField_injective hπ <| by
      rw [← hq, hqm, map_zsmul, map_one, zsmul_eq_mul, mul_one]
    rw [← hq, Algebra.norm_algebraMap, finrank_fractionField_eq_two, hf,
      Hom.one_def, Hom.degree_zsmul, Hom.degree_id, mul_one, Nat.cast_pow, Nat.cast_natAbs,
      eq_intCast, ← Int.cast_pow, ← sq_abs, Int.cast_pow]
  · have hquad := congrArg (toFractionField hπ) (Hom.mul_self_eq_polar_smul_sub_degree f)
    simp only [map_mul, map_sub, map_zsmul, map_one] at hquad
    simp only [zsmul_eq_mul, mul_one, ← pow_two, Int.cast_natCast] at hquad
    set t := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1
    have hpoly : toFractionField hπ f ^ 2 + algebraMap ℚ (FractionField hπ) (-t : ℚ) *
        toFractionField hπ f + algebraMap ℚ (FractionField hπ) (f.degree : ℚ) = 0 := by
      simp only [map_neg, map_intCast, map_natCast]
      linear_combination hquad
    exact Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero hrat hpoly

/-- Every endomorphism `f` has trace equal to its field trace in `FractionField hπ`. -/
public theorem trace_toFractionField (f : Hom W.toAffine W.toAffine) :
    Algebra.trace ℚ (FractionField hπ) (toFractionField hπ f) =
      ((QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦
        (h.degree : ℤ)) f 1 : ℤ) : ℚ) := by
  by_cases hrat : toFractionField hπ f ∈ Set.range (algebraMap ℚ (FractionField hπ))
  · obtain ⟨q, hq⟩ := hrat
    have hint : IsIntegral ℤ (algebraMap ℚ (FractionField hπ) q) := by
      rw [hq]
      exact (order hπ).le_ringOfIntegers (toFractionField_mem_order hπ f)
    have hintQ : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp hint
    obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
    have hqm :
        algebraMap ℚ (FractionField hπ) (algebraMap ℤ ℚ m) = (m : FractionField hπ) := by
      rw [← IsScalarTower.algebraMap_apply ℤ ℚ (FractionField hπ), eq_intCast]
    have hf : f = m • 1 := toFractionField_injective hπ <| by
      rw [← hq, hqm, map_zsmul, map_one, zsmul_eq_mul, mul_one]
    have hpol : QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1 =
        2 * m := by
      rw [hf, QuadraticMap.polar, Hom.one_def]
      have hadd : m • Hom.id W.toAffine + Hom.id W.toAffine = (m + 1) • Hom.id W.toAffine := by
        rw [add_smul, one_zsmul]
      rw [hadd]
      simp only [Hom.degree_zsmul, Hom.degree_id, mul_one, Nat.cast_pow, Int.natAbs_sq]
      ring
    rw [← hq, Algebra.trace_algebraMap, finrank_fractionField_eq_two, hpol, eq_intCast]
    push_cast; ring
  · have hquad := congrArg (toFractionField hπ) (Hom.mul_self_eq_polar_smul_sub_degree f)
    simp only [map_mul, map_sub, map_zsmul, map_one] at hquad
    simp only [zsmul_eq_mul, mul_one, ← pow_two, Int.cast_natCast] at hquad
    set t := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1
    have hpoly : toFractionField hπ f ^ 2 + algebraMap ℚ (FractionField hπ) (-t : ℚ) *
        toFractionField hπ f + algebraMap ℚ (FractionField hπ) (f.degree : ℚ) = 0 := by
      simp only [map_neg, map_intCast, map_natCast]
      linear_combination hquad
    simpa [t] using Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hrat hpoly

/-- Positive discriminant `-disc(End_F(W))` of the quadratic endomorphism order. -/
public def endDiscr (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) : ℕ :=
  (-(order hπ).discr).toNat

/-- Helper: in a quadratic field, `O₁ ≤ O₂` iff `O₂.index ∣ O₁.index`. -/
private theorem order_le_iff_index_dvd {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (O₁ O₂ : NumberFieldOrder K) :
    O₁.toSubalgebra ≤ O₂.toSubalgebra ↔ O₂.index ∣ O₁.index := by
  constructor
  · exact NumberFieldOrder.index_dvd_index_of_le
  · rintro ⟨d, hd⟩
    intro x hx
    rw [NumberFieldOrder.eq_intAddMulOrder_index hK O₁] at hx
    rw [NumberFieldOrder.eq_intAddMulOrder_index hK O₂]
    let xO : 𝓞 K := ⟨x, (intAddMulOrder K O₁.index).le_ringOfIntegers hx⟩
    have hx' : xO ∈ (intAddMulOrder K O₁.index).toRingOfIntegers :=
      (NumberFieldOrder.mem_toRingOfIntegers _).mpr hx
    obtain ⟨a, y, hy⟩ := NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder.mp hx'
    have hy' : xO ∈ (intAddMulOrder K O₂.index).toRingOfIntegers := by
      rw [NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder]
      refine ⟨a, (d : 𝓞 K) * y, ?_⟩
      simpa [hd, Nat.cast_mul, mul_assoc] using hy
    exact (NumberFieldOrder.mem_toRingOfIntegers _).mp hy'

/-- Helper: given `α ∈ K` satisfying `α² - b α + c = 0` with `b² < 4 c`, `ℤ[α]` equals
`numberFieldOrderOfSqrt (b² - 4 c)` for `δ = 2 α - b`. -/
private theorem adjoin_eq_numberFieldOrderOfSqrt {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {α : K} {b c : ℤ} (hα : α ^ 2 - b * α + c = 0)
    (hdisc : b ^ 2 < 4 * c) :
    let D : ℤ := b ^ 2 - 4 * c
    have hD : D % 4 = 0 ∨ D % 4 = 1 := by
      have := Int.sq_emod_four b
      omega
    have hnsq : Fact (¬ IsSquare D) :=
      ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
    have hδ : (2 * α - b) ^ 2 = (D : K) := by
      dsimp only [D]; push_cast; linear_combination 4 * hα
    Algebra.adjoin ℤ {α} =
      (QuadraticOrder.numberFieldOrderOfSqrt D hD (2 * α - b) hδ hK).toSubalgebra := by
  intro D hD hnsq hδ
  rw [QuadraticOrder.numberFieldOrderOfSqrt_toSubalgebra_eq_adjoin]
  -- `(D + (2 α - b)) / 2 = α + ((b² - b)/2 - 2 c)` with `(b² - b)/2 - 2 c ∈ ℤ`
  have heven : 2 ∣ b ^ 2 - b := by
    have : b ^ 2 - b = b * (b - 1) := by ring
    rw [this]
    rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  obtain ⟨k, hk⟩ := heven
  have hgen : ((D : K) + (2 * α - b)) / 2 = α + ((k - 2 * c : ℤ) : K) := by
    have hkK : (b : K) ^ 2 - b = 2 * (k : K) := by exact_mod_cast hk
    dsimp only [D]; push_cast
    linear_combination (1 / 2 : K) * hkK
  rw [hgen]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rw [Set.singleton_subset_iff]
    have hmem :
        α + ((k - 2 * c : ℤ) : K) ∈ Algebra.adjoin ℤ {α + ((k - 2 * c : ℤ) : K)} :=
      Algebra.subset_adjoin rfl
    have hsub := sub_mem hmem (Subalgebra.intCast_mem _ (k - 2 * c : ℤ))
    simpa [add_sub_cancel_right] using hsub
  · rw [Set.singleton_subset_iff]
    exact add_mem (Algebra.subset_adjoin rfl) (Subalgebra.intCast_mem _ _)

/-- The discriminant of `order hπ` is strictly negative. -/
public theorem discr_order_neg : (order hπ).discr < 0 := by
  have hdisc := frobeniusTrace_sq_lt_four_mul_card hπ
  set b : ℤ := W.frobeniusTrace
  set c : ℤ := (Nat.card F : ℤ)
  have hα : frobenius hπ ^ 2 - b * frobenius hπ + c = 0 :=
    frobenius_sq_sub_trace_mul_add_card hπ
  set D : ℤ := b ^ 2 - 4 * c
  have hD : D % 4 = 0 ∨ D % 4 = 1 := by
    have h1 := Int.sq_emod_four b
    have h2 := Int.emod_two_eq_zero_or_one b
    omega
  have hnsq : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  have hδ : (2 * frobenius hπ - b) ^ 2 = (D : FractionField hπ) := by
    dsimp only [D]; push_cast; linear_combination 4 * hα
  let Oπ := QuadraticOrder.numberFieldOrderOfSqrt D hD (2 * frobenius hπ - b) hδ
    (finrank_fractionField_eq_two hπ)
  have hOπ_le : Oπ.toSubalgebra ≤ (order hπ).toSubalgebra := by
    rw [← adjoin_eq_numberFieldOrderOfSqrt (finrank_fractionField_eq_two hπ) hα hdisc]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (frobenius_mem_order hπ))
  have hdvd : (order hπ).index ∣ Oπ.index := NumberFieldOrder.index_dvd_index_of_le hOπ_le
  have hdiscrOπ : Oπ.discr = D := QuadraticOrder.numberFieldOrderOfSqrt_discr _ _ _ _ _
  have hKneg : NumberField.discr (FractionField hπ) < 0 := by
    have h := Oπ.discr_eq_index_sq_mul
    rw [hdiscrOπ] at h
    have hDneg : D < 0 := by omega
    nlinarith [sq_nonneg (Oπ.index : ℤ)]
  rw [(order hπ).discr_eq_index_sq_mul]
  have hpos : (0 : ℤ) < ((order hπ).index : ℤ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (order hπ).index_ne_zero)) 2
  nlinarith

public theorem neg_endDiscr_eq_discr : -(endDiscr W hπ : ℤ) = (order hπ).discr := by
  unfold endDiscr
  have h := discr_order_neg hπ
  omega

public theorem endDiscr_pos : 0 < endDiscr W hπ := by
  have h := neg_endDiscr_eq_discr hπ
  have hneg := discr_order_neg hπ
  omega

public theorem endDiscr_mod_four : endDiscr W hπ % 4 = 0 ∨ endDiscr W hπ % 4 = 3 := by
  have h := neg_endDiscr_eq_discr hπ
  have hmod : (order hπ).discr % 4 = 0 ∨ (order hπ).discr % 4 = 1 := by
    rw [(order hπ).discr_eq_index_sq_mul, Int.mul_emod]
    have hsq := Int.sq_emod_four ((order hπ).index : ℤ)
    have h2 := Int.emod_two_eq_zero_or_one ((order hπ).index : ℤ)
    rcases TauCeti.NumberField.discr_emod_four_eq_zero_or_one (FractionField hπ) with h1 | h1
    · rw [h1, mul_zero]; left; rfl
    · rw [h1, mul_one]
      rcases h2 with h2 | h2
      · rw [hsq, h2]; left; rfl
      · rw [hsq, h2]; right; rfl
  omega

/-- **General order-membership criterion**: an element `α ∈ FractionField hπ` satisfying
`α² - b α + c = 0` with `b² < 4 c` belongs to `order hπ` iff `endDiscr W hπ` divides
`4 c - b²` with a positive square quotient. -/
public theorem mem_order_iff_exists_sq_mul_endDiscr {α : FractionField hπ} {b c : ℤ}
    (hα : α ^ 2 - b * α + c = 0) (hdisc : b ^ 2 < 4 * c) :
    α ∈ (order hπ).toSubalgebra ↔
      ∃ d : ℕ, 0 < d ∧ d ^ 2 * endDiscr W hπ = (4 * c - b ^ 2).toNat := by
  set D : ℤ := b ^ 2 - 4 * c
  have hD : D % 4 = 0 ∨ D % 4 = 1 := by
    have h1 := Int.sq_emod_four b
    have h2 := Int.emod_two_eq_zero_or_one b
    omega
  have hnsq : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  have hδ : (2 * α - b) ^ 2 = (D : FractionField hπ) := by
    dsimp only [D]; push_cast; linear_combination 4 * hα
  let Oα := QuadraticOrder.numberFieldOrderOfSqrt D hD (2 * α - b) hδ
    (finrank_fractionField_eq_two hπ)
  have hsub :
      α ∈ (order hπ).toSubalgebra ↔ Oα.toSubalgebra ≤ (order hπ).toSubalgebra := by
    rw [← adjoin_eq_numberFieldOrderOfSqrt (finrank_fractionField_eq_two hπ) hα hdisc]
    exact ⟨fun h ↦ Algebra.adjoin_le (Set.singleton_subset_iff.mpr h),
      fun h ↦ h (Algebra.subset_adjoin rfl)⟩
  rw [hsub, order_le_iff_index_dvd (finrank_fractionField_eq_two hπ)]
  have hdiscrOα : Oα.discr = D := QuadraticOrder.numberFieldOrderOfSqrt_discr _ _ _ _ _
  have hOα_eq : (Oα.index : ℤ) ^ 2 * NumberField.discr (FractionField hπ) = D := by
    rw [← hdiscrOα, Oα.discr_eq_index_sq_mul]
  have hO_eq : ((order hπ).index : ℤ) ^ 2 * NumberField.discr (FractionField hπ) =
      -(endDiscr W hπ : ℤ) := by
    rw [neg_endDiscr_eq_discr, (order hπ).discr_eq_index_sq_mul]
  have hDKne : NumberField.discr (FractionField hπ) ≠ 0 :=
    NumberField.discr_ne_zero (FractionField hπ)
  constructor
  · rintro ⟨d, hd⟩
    have hd0 : 0 < d := by
      by_contra h0
      have hd' : d = 0 := by omega
      rw [hd', mul_zero] at hd
      exact Oα.index_ne_zero hd
    refine ⟨d, hd0, ?_⟩
    have hZ : ((d ^ 2 * endDiscr W hπ : ℕ) : ℤ) = 4 * c - b ^ 2 := by
      push_cast
      have h1 : (d : ℤ) ^ 2 * (-(endDiscr W hπ : ℤ)) = D := by
        rw [← hO_eq, ← mul_assoc, ← mul_pow, mul_comm (d : ℤ),
          show ((order hπ).index : ℤ) * d = (Oα.index : ℤ) from by exact_mod_cast hd.symm,
          hOα_eq]
      dsimp only [D] at h1
      linarith
    omega
  · rintro ⟨d, hd0, hd⟩
    have hZ : (d : ℤ) ^ 2 * (-(endDiscr W hπ : ℤ)) = D := by
      have : ((d ^ 2 * endDiscr W hπ : ℕ) : ℤ) = 4 * c - b ^ 2 := by omega
      dsimp only [D]; push_cast at this; linarith
    have hsq : ((order hπ).index * d) ^ 2 = Oα.index ^ 2 := by
      have hZ' : (((order hπ).index * d : ℕ) : ℤ) ^ 2 * NumberField.discr (FractionField hπ) =
          (Oα.index : ℤ) ^ 2 * NumberField.discr (FractionField hπ) := by
        rw [hOα_eq, ← hZ, ← hO_eq]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ hDKne hZ'
    exact ⟨d, (Nat.pow_left_injective two_ne_zero hsq).symm⟩

/-- Any non-scalar endomorphism `f` satisfying `f² - b f + c = 0` gives
`d² * endDiscr = 4c - b²`. -/
public theorem exists_sq_mul_endDiscr_eq_of_endomorphism {f : Hom W.toAffine W.toAffine} {b c : ℤ}
    (hf : f * f - b • f + c • 1 = 0) (hdisc : b ^ 2 < 4 * c) :
    ∃ d : ℕ, 0 < d ∧ d ^ 2 * endDiscr W hπ = (4 * c - b ^ 2).toNat := by
  have hα : toFractionField hπ f ^ 2 - b * toFractionField hπ f + c = 0 := by
    have h := congrArg (toFractionField hπ) hf
    simp only [map_add, map_sub, map_mul, map_zsmul, map_one, map_zero] at h
    simp only [zsmul_eq_mul, mul_one, ← pow_two] at h
    exact h
  exact (mem_order_iff_exists_sq_mul_endDiscr hπ hα hdisc).mp (toFractionField_mem_order hπ f)

/-- `endDiscr W hπ` divides `4 q - a_q²` with a positive square quotient. -/
public theorem exists_sq_mul_endDiscr_eq_four_card_sub_sq :
    ∃ d : ℕ, 0 < d ∧
      d ^ 2 * endDiscr W hπ = (4 * (Nat.card F : ℤ) - W.frobeniusTrace ^ 2).toNat :=
  (mem_order_iff_exists_sq_mul_endDiscr hπ (frobenius_sq_sub_trace_mul_add_card hπ)
    (frobeniusTrace_sq_lt_four_mul_card hπ)).mp (frobenius_mem_order hπ)

/-- For an odd-degree supersingular curve over a field of characteristic `p ≥ 5`, `endDiscr W hπ`
divides `4 p` with a positive square quotient (so `endDiscr ∈ {p, 4 p}`). -/
public theorem exists_sq_mul_endDiscr_eq_four_prime_of_isSupersingular_odd {p r : ℕ}
    (hp : p.Prime) [CharP F p] (hp5 : 5 ≤ p) (hr : Odd r) (hq : Nat.card F = p ^ r)
    (hss : W.IsSupersingular p) :
    ∃ d : ℕ, 0 < d ∧ d ^ 2 * endDiscr W hπ = 4 * p := by
  obtain ⟨k, rfl⟩ := hr
  have : ExpChar F p := ExpChar.prime hp
  obtain ⟨φ, hφ, -⟩ :=
    SupersingularMass.exists_endomorphism_sq_eq_neg_prime_of_isSupersingular_odd hp hp5 hq W hss
  have hf : φ * φ - (0 : ℤ) • φ + (p : ℤ) • 1 = 0 := by
    rw [zero_smul, sub_zero, hφ, neg_smul, neg_add_cancel]
  have hdisc : (0 : ℤ) ^ 2 < 4 * (p : ℤ) := by
    have := hp.pos; omega
  have hres := exists_sq_mul_endDiscr_eq_of_endomorphism hπ hf hdisc
  have h4p : (4 * (p : ℤ) - (0 : ℤ) ^ 2).toNat = 4 * p := by omega
  rwa [h4p] at hres

/-! ### Section 3: Automorphism count and Picard group size -/

/-- `|Aut_F(W)| = |Oˣ|` for the endomorphism order `O = order hπ`. -/
public theorem autCard_eq_card_units :
    Nat.card W.autGroup = Nat.card (order hπ).toSubalgebraˣ := by
  let e1 : W.toAffine.autGroup ≃* (Hom W.toAffine W.toAffine)ˣ :=
    Hom.autGroupEquivUnits W.toAffine
  let e2 : (Hom W.toAffine W.toAffine)ˣ ≃* (QuadraticEnd hπ)ˣ :=
    Units.mapEquiv (ringEquiv hπ).symm.toMulEquiv
  let e3 : (QuadraticEnd hπ)ˣ ≃* (order hπ).toSubalgebraˣ :=
    Units.mapEquiv (orderEquiv hπ).toMulEquiv
  exact Nat.card_congr ((e1.trans e2).trans e3).toEquiv

/-- An order of negative discriminant `-n` in a quadratic number field has `6` units if `n = 3`,
`4` if `n = 4`, and `2` otherwise. -/
public theorem card_units_order_eq :
    Nat.card (order hπ).toSubalgebraˣ =
      if endDiscr W hπ = 3 then 6 else if endDiscr W hπ = 4 then 4 else 2 := by
  set n := endDiscr W hπ
  have hn0 : n ≠ 0 := (endDiscr_pos hπ).ne'
  have : NeZero n := ⟨hn0⟩
  have : NeZero (order hπ).index := ⟨(order hπ).index_ne_zero⟩
  have hmod := endDiscr_mod_four hπ
  have hn4 : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1 := by omega
  have hnsq : Fact (¬ IsSquare (-n : ℤ)) :=
    ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r, endDiscr_pos hπ]⟩
  obtain ⟨δ, hδ⟩ := NumberField.QuadraticField.exists_sq_eq_discr (FractionField hπ)
  have hfδ :
      (((order hπ).index : FractionField hπ) * δ) ^ 2 = ((-n : ℤ) : FractionField hπ) := by
    rw [mul_pow, hδ]
    have h := (order hπ).discr_eq_index_sq_mul
    rw [← neg_endDiscr_eq_discr hπ] at h
    exact_mod_cast h.symm
  have hOeq : QuadraticOrder.numberFieldOrderOfSqrt (-n : ℤ) hn4
      (((order hπ).index : FractionField hπ) * δ) hfδ (finrank_fractionField_eq_two hπ) =
      order hπ := by
    rw [QuadraticOrder.numberFieldOrderOfSqrt_eq_intAddMulOrder (finrank_fractionField_eq_two hπ)
      (f := (order hπ).index) hn4
      ((neg_endDiscr_eq_discr hπ).trans (order hπ).discr_eq_index_sq_mul) _ hfδ,
      ← NumberFieldOrder.eq_intAddMulOrder_index (finrank_fractionField_eq_two hπ) (order hπ)]
  let e1 := QuadraticOrder.equivNumberFieldOrderOfSqrt (-n : ℤ) hn4 _ hfδ
    (finrank_fractionField_eq_two hπ)
  let e2 := Subalgebra.equivOfEq _ _ (congrArg NumberFieldOrder.toSubalgebra hOeq)
  have hcard : Nat.card (order hπ).toSubalgebraˣ =
      Nat.card (QuadraticOrder.toSubalgebra (-n : ℤ) hn4)ˣ :=
    (Nat.card_congr (Units.mapEquiv (e1.trans e2).toRingEquiv.toMulEquiv).toEquiv).symm
  rw [hcard, QuadraticOrder.card_units_of_neg (-n : ℤ) hn4 (by omega)]
  have h3 : (-n : ℤ) = -3 ↔ n = 3 := by omega
  have h4 : (-n : ℤ) = -4 ↔ n = 4 := by omega
  simp only [h3, h4]

/-- `|Aut_F(W)|` depends only on `endDiscr W hπ`. -/
public theorem autCard_eq_of_endDiscr :
    Nat.card W.autGroup =
      if endDiscr W hπ = 3 then 6 else if endDiscr W hπ = 4 then 4 else 2 :=
  (autCard_eq_card_units hπ).trans (card_units_order_eq hπ)

/-- `#Pic(End_F(W)) = #(primitiveReducedForms (endDiscr W hπ))`. -/
public theorem card_pic_order_eq :
    Nat.card (Pic (order hπ)) = #(TauCeti.primitiveReducedForms (endDiscr W hπ)) := by
  have hO := NumberFieldOrder.eq_intAddMulOrder_index (finrank_fractionField_eq_two hπ) (order hπ)
  have hdiscr : ((order hπ).index : ℤ) ^ 2 * NumberField.discr (FractionField hπ) =
      -(endDiscr W hπ : ℤ) := by
    rw [← (order hπ).discr_eq_index_sq_mul, neg_endDiscr_eq_discr]
  rw [hO]
  exact BinaryQuadraticForm.card_pic_intAddMulOrder_eq_card_primitiveReducedForms
    (finrank_fractionField_eq_two hπ) hdiscr

/-- `2 * #Pic(End_F(W)) / |Aut_F(W)| = primHurwitz (endDiscr W hπ)`. -/
public theorem two_mul_card_pic_div_autCard_eq_primHurwitz :
    2 * (Nat.card (Pic (order hπ)) : ℚ) / (Nat.card W.autGroup : ℚ) =
      primHurwitz (endDiscr W hπ) := by
  rw [primHurwitz_eq_two_mul_div, card_pic_order_eq hπ, autCard_eq_of_endDiscr hπ]
  simp only [Nat.cast_ite, Nat.cast_ofNat]

end QuadraticEnd

/-! ### Section 4: Isogeny transfer and invariance on `IsoClass` -/

section IsogenyTransfer

variable {F : Type*} [Field F] [Finite F]
  {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- An `F`-isogeny transfers non-scalarity of Frobenius between curves. -/
public theorem frobenius_notMem_intCast_of_isogeny (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine)) :
    Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine) := by
  rintro ⟨m, hm⟩
  apply hπ₁
  refine ⟨m, ?_⟩
  have h1 : (Hom.ofIsogeny φ).comp (m • Hom.id W₁.toAffine) =
      (Hom.ofIsogeny φ).comp (Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine)) := by
    calc (Hom.ofIsogeny φ).comp (m • Hom.id W₁.toAffine)
        = (m • Hom.id W₂.toAffine).comp (Hom.ofIsogeny φ) := by
          rw [Hom.comp_zsmul, Hom.comp_id, Hom.zsmul_comp, Hom.id_comp]
      _ = (Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine)).comp (Hom.ofIsogeny φ) := by
          rw [← Hom.one_def, zsmul_one, hm]
      _ = (Hom.ofIsogeny φ).comp (Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine)) :=
          Hom.frobenius_comp (Hom.ofIsogeny φ)
  have h2 : m • Hom.id W₁.toAffine = Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) := by
    have hsub : (Hom.ofIsogeny φ).comp
        (m • Hom.id W₁.toAffine - Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine)) = 0 := by
      rw [Hom.comp_sub, h1, sub_self]
    exact sub_eq_zero.mp ((Hom.comp_eq_zero_iff.mp hsub).resolve_left (Hom.ofIsogeny_ne_zero φ))
  simpa [Hom.one_def, zsmul_one] using h2

private def isogenyToFractionField (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine)) :
    QuadraticEnd hπ₁ →+* QuadraticEnd.FractionField hπ₂ where
  toFun f := ((φ.degree : QuadraticEnd.FractionField hπ₂))⁻¹ *
    QuadraticEnd.toFractionField hπ₂
      ((Hom.ofIsogeny φ).comp
        ((QuadraticEnd.ringEquiv hπ₁ f).comp (Hom.ofIsogeny φ).dual))
  map_one' := by
    have hd : (φ.degree : QuadraticEnd.FractionField hπ₂) ≠ 0 :=
      Nat.cast_ne_zero.mpr φ.degree_ne_zero
    rw [map_one, Hom.one_def, Hom.id_comp, Hom.comp_dual_self, Hom.degree_ofIsogeny,
      ← Hom.one_def, map_nsmul, map_one, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hd]
  map_mul' f g := by
    have hd : (φ.degree : QuadraticEnd.FractionField hπ₂) ≠ 0 :=
      Nat.cast_ne_zero.mpr φ.degree_ne_zero
    set f' := QuadraticEnd.ringEquiv hπ₁ f
    set g' := QuadraticEnd.ringEquiv hπ₁ g
    have hcomp : φ.degree • ((Hom.ofIsogeny φ).comp ((f' * g').comp (Hom.ofIsogeny φ).dual)) =
        ((Hom.ofIsogeny φ).comp (f'.comp (Hom.ofIsogeny φ).dual)) *
          ((Hom.ofIsogeny φ).comp (g'.comp (Hom.ofIsogeny φ).dual)) := by
      have hmid : (Hom.ofIsogeny φ).dual.comp (Hom.ofIsogeny φ) =
          φ.degree • Hom.id W₁.toAffine := by
        rw [Hom.dual_comp_self, Hom.degree_ofIsogeny]
      calc φ.degree • ((Hom.ofIsogeny φ).comp ((f' * g').comp (Hom.ofIsogeny φ).dual))
          = (Hom.ofIsogeny φ).comp
              ((f'.comp (φ.degree • Hom.id W₁.toAffine)).comp
                (g'.comp (Hom.ofIsogeny φ).dual)) :=
            by simp only [Hom.mul_def, Hom.comp_nsmul, Hom.nsmul_comp, Hom.comp_id, Hom.comp_assoc]
        _ = (Hom.ofIsogeny φ).comp
              ((f'.comp ((Hom.ofIsogeny φ).dual.comp (Hom.ofIsogeny φ))).comp
                (g'.comp (Hom.ofIsogeny φ).dual)) := by rw [hmid]
        _ = ((Hom.ofIsogeny φ).comp (f'.comp (Hom.ofIsogeny φ).dual)) *
              ((Hom.ofIsogeny φ).comp (g'.comp (Hom.ofIsogeny φ).dual)) := by
            simp only [Hom.mul_def, Hom.comp_assoc]
    have hmap := congrArg (QuadraticEnd.toFractionField hπ₂) hcomp
    simp only [map_nsmul, map_mul] at hmap
    simp only [nsmul_eq_mul] at hmap
    change ((φ.degree : QuadraticEnd.FractionField hπ₂))⁻¹ *
        QuadraticEnd.toFractionField hπ₂
          ((Hom.ofIsogeny φ).comp ((f' * g').comp (Hom.ofIsogeny φ).dual)) = _
    have : ((φ.degree : QuadraticEnd.FractionField hπ₂))⁻¹ *
        ((φ.degree : QuadraticEnd.FractionField hπ₂)⁻¹ *
          ((φ.degree : QuadraticEnd.FractionField hπ₂) *
            QuadraticEnd.toFractionField hπ₂
              ((Hom.ofIsogeny φ).comp ((f' * g').comp (Hom.ofIsogeny φ).dual)))) =
        ((φ.degree : QuadraticEnd.FractionField hπ₂))⁻¹ *
          QuadraticEnd.toFractionField hπ₂
            ((Hom.ofIsogeny φ).comp ((f' * g').comp (Hom.ofIsogeny φ).dual)) := by
      rw [inv_mul_cancel_left₀ hd]
    rw [← this, hmap]
    ring
  map_zero' := by simp
  map_add' f g := by
    simp only [map_add, Hom.add_comp, Hom.comp_add, map_add, mul_add]

private theorem isogenyToFractionField_injective (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine)) :
    Function.Injective (isogenyToFractionField φ hπ₁ hπ₂) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hd : (φ.degree : QuadraticEnd.FractionField hπ₂) ≠ 0 :=
    Nat.cast_ne_zero.mpr φ.degree_ne_zero
  simp only [isogenyToFractionField, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    mul_eq_zero, inv_eq_zero, hd, false_or] at hf
  have h0 : (Hom.ofIsogeny φ).comp
      ((QuadraticEnd.ringEquiv hπ₁ f).comp (Hom.ofIsogeny φ).dual) = 0 :=
    QuadraticEnd.toFractionField_injective hπ₂ (by simpa using hf)
  have hdual_ne : (Hom.ofIsogeny φ).dual ≠ 0 := fun h ↦ by
    have := Hom.dual_comp_self (Hom.ofIsogeny φ)
    rw [h, Hom.zero_comp, Hom.degree_ofIsogeny] at this
    have hne : φ.degree • Hom.id W₁.toAffine ≠ 0 := by
      rw [← natCast_zsmul]
      intro hz
      exact φ.degree_ne_zero (Int.ofNat_eq_zero.mp
        (Hom.zsmul_id_injective (W₁ := W₁.toAffine) (by dsimp only; rw [hz, zero_smul])))
    exact hne this.symm
  have h1 : (QuadraticEnd.ringEquiv hπ₁ f).comp (Hom.ofIsogeny φ).dual = 0 :=
    (Hom.comp_eq_zero_iff.mp h0).resolve_left (Hom.ofIsogeny_ne_zero φ)
  have h2 : QuadraticEnd.ringEquiv hπ₁ f = 0 :=
    (Hom.comp_eq_zero_iff.mp h1).resolve_right hdual_ne
  exact (QuadraticEnd.ringEquiv hπ₁).injective (by simpa using h2)

private def isogenyAlgHom (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine)) :
    QuadraticEnd.FractionField hπ₁ →ₐ[ℚ] QuadraticEnd.FractionField hπ₂ :=
  { IsLocalization.lift (M := (QuadraticEnd hπ₁)⁰) (S := QuadraticEnd.FractionField hπ₁)
      (g := isogenyToFractionField φ hπ₁ hπ₂) fun y ↦
        isUnit_iff_ne_zero.mpr (fun hy ↦
          nonZeroDivisors.ne_zero y.property (isogenyToFractionField_injective φ hπ₁ hπ₂
            (by simpa using hy))) with
    commutes' := fun r ↦ by simp }

private theorem isogenyAlgHom_bijective (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine)) :
    Function.Bijective (isogenyAlgHom φ hπ₁ hπ₂) :=
  ⟨(isogenyAlgHom φ hπ₁ hπ₂).injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (isogenyAlgHom φ hπ₁ hπ₂).toLinearMap)
      (by rw [QuadraticEnd.finrank_fractionField_eq_two,
        QuadraticEnd.finrank_fractionField_eq_two])).mp
      (isogenyAlgHom φ hπ₁ hπ₂).injective⟩

/-- **Isogeny transfer isomorphism** `ℚ(π₁) ≃ₐ[ℚ] ℚ(π₂)` induced by
conjugation along `φ`. -/
public def isogenyAlgEquiv (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine)) :
    QuadraticEnd.FractionField hπ₁ ≃ₐ[ℚ] QuadraticEnd.FractionField hπ₂ :=
  AlgEquiv.ofBijective (isogenyAlgHom φ hπ₁ hπ₂) (isogenyAlgHom_bijective φ hπ₁ hπ₂)

/-- Action of `isogenyAlgEquiv φ` on `toFractionField hπ₁ f`. -/
public theorem isogenyAlgEquiv_toFractionField (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine))
    (f : Hom W₁.toAffine W₁.toAffine) :
    isogenyAlgEquiv φ hπ₁ hπ₂ (QuadraticEnd.toFractionField hπ₁ f) =
      ((φ.degree : QuadraticEnd.FractionField hπ₂))⁻¹ *
        QuadraticEnd.toFractionField hπ₂
          ((Hom.ofIsogeny φ).comp (f.comp (Hom.ofIsogeny φ).dual)) := by
  change isogenyAlgHom φ hπ₁ hπ₂ (QuadraticEnd.toFractionField hπ₁ f) = _
  change IsLocalization.lift _ (algebraMap (QuadraticEnd hπ₁) (QuadraticEnd.FractionField hπ₁)
    ((QuadraticEnd.ringEquiv hπ₁).symm f)) = _
  rw [IsLocalization.lift_eq]
  simp [isogenyToFractionField]

/-- `isogenyAlgEquiv φ` maps Frobenius to Frobenius. -/
public theorem isogenyAlgEquiv_frobenius (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine)) :
    isogenyAlgEquiv φ hπ₁ hπ₂ (QuadraticEnd.frobenius hπ₁) =
      QuadraticEnd.frobenius hπ₂ := by
  rw [QuadraticEnd.frobenius_def, isogenyAlgEquiv_toFractionField]
  have hcomm : (Hom.ofIsogeny φ).comp
      ((Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine)).comp (Hom.ofIsogeny φ).dual) =
      φ.degree • Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) := by
    rw [← Hom.comp_assoc, ← Hom.frobenius_comp, Hom.comp_assoc, Hom.comp_dual_self,
      Hom.degree_ofIsogeny, Hom.comp_nsmul, Hom.comp_id]
  rw [hcomm, map_nsmul, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr φ.degree_ne_zero)]
  rfl

/-- Conjugation criterion: `φ ∘ f = g ∘ φ` iff `isogenyAlgEquiv φ (f) = g`. -/
public theorem comp_eq_iff_isogenyAlgEquiv (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine))
    (f : Hom W₁.toAffine W₁.toAffine) (g : Hom W₂.toAffine W₂.toAffine) :
    (Hom.ofIsogeny φ).comp f = g.comp (Hom.ofIsogeny φ) ↔
      isogenyAlgEquiv φ hπ₁ hπ₂ (QuadraticEnd.toFractionField hπ₁ f) =
        QuadraticEnd.toFractionField hπ₂ g := by
  have hd : (φ.degree : QuadraticEnd.FractionField hπ₂) ≠ 0 :=
    Nat.cast_ne_zero.mpr φ.degree_ne_zero
  rw [isogenyAlgEquiv_toFractionField]
  constructor
  · intro h
    have h' : (Hom.ofIsogeny φ).comp (f.comp (Hom.ofIsogeny φ).dual) = φ.degree • g := by
      rw [← Hom.comp_assoc, h, Hom.comp_assoc, Hom.comp_dual_self, Hom.degree_ofIsogeny,
        Hom.comp_nsmul, Hom.comp_id]
    rw [h', map_nsmul, nsmul_eq_mul, inv_mul_cancel_left₀ hd]
  · intro h
    have hmul : QuadraticEnd.toFractionField hπ₂
        ((Hom.ofIsogeny φ).comp (f.comp (Hom.ofIsogeny φ).dual)) =
        QuadraticEnd.toFractionField hπ₂
          (g.comp ((Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual)) := by
      rw [Hom.comp_dual_self, Hom.degree_ofIsogeny, Hom.comp_nsmul, Hom.comp_id, map_nsmul,
        nsmul_eq_mul, ← h, mul_inv_cancel_left₀ hd]
    have hhom := QuadraticEnd.toFractionField_injective hπ₂ hmul
    rw [← Hom.comp_assoc, ← Hom.comp_assoc] at hhom
    have hdual_ne : (Hom.ofIsogeny φ).dual ≠ 0 := fun hz ↦ by
      have := Hom.dual_comp_self (Hom.ofIsogeny φ)
      rw [hz, Hom.zero_comp, Hom.degree_ofIsogeny] at this
      exact φ.degree_ne_zero (Int.ofNat_eq_zero.mp (Hom.zsmul_id_injective (W₁ := W₁.toAffine)
        (by simpa [natCast_zsmul] using this.symm)))
    have hsub : ((Hom.ofIsogeny φ).comp f - g.comp (Hom.ofIsogeny φ)).comp
        (Hom.ofIsogeny φ).dual = 0 := by
      rw [Hom.sub_comp, hhom, sub_self]
    exact sub_eq_zero.mp ((Hom.comp_eq_zero_iff.mp hsub).resolve_right hdual_ne)

/-- `deg φ · Φ(O₁) ⊆ O₂` under `Φ = isogenyAlgEquiv φ`. -/
public theorem degree_mul_isogenyAlgEquiv_mem_order (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine))
    {x : QuadraticEnd.FractionField hπ₁} (hx : x ∈ (QuadraticEnd.order hπ₁).toSubalgebra) :
    (φ.degree : QuadraticEnd.FractionField hπ₂) * isogenyAlgEquiv φ hπ₁ hπ₂ x ∈
      (QuadraticEnd.order hπ₂).toSubalgebra := by
  obtain ⟨f, rfl⟩ := (QuadraticEnd.mem_order_iff_exists_hom hπ₁).mp hx
  rw [isogenyAlgEquiv_toFractionField,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr φ.degree_ne_zero)]
  exact QuadraticEnd.toFractionField_mem_order hπ₂ _

/-- `deg φ · Φ⁻¹(O₂) ⊆ O₁` under `Φ = isogenyAlgEquiv φ`. -/
public theorem degree_mul_isogenyAlgEquiv_symm_mem_order (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine))
    {y : QuadraticEnd.FractionField hπ₂} (hy : y ∈ (QuadraticEnd.order hπ₂).toSubalgebra) :
    (φ.degree : QuadraticEnd.FractionField hπ₁) * (isogenyAlgEquiv φ hπ₁ hπ₂).symm y ∈
      (QuadraticEnd.order hπ₁).toSubalgebra := by
  obtain ⟨g, rfl⟩ := (QuadraticEnd.mem_order_iff_exists_hom hπ₂).mp hy
  have hsymm : (isogenyAlgEquiv φ hπ₁ hπ₂).symm (QuadraticEnd.toFractionField hπ₂ g) =
      ((φ.degree : QuadraticEnd.FractionField hπ₁))⁻¹ *
        QuadraticEnd.toFractionField hπ₁
          ((Hom.ofIsogeny φ).dual.comp (g.comp (Hom.ofIsogeny φ))) := by
    apply (isogenyAlgEquiv φ hπ₁ hπ₂).injective
    rw [AlgEquiv.apply_symm_apply, map_mul, map_inv₀, map_natCast,
      isogenyAlgEquiv_toFractionField]
    have hcomp : (Hom.ofIsogeny φ).comp
        (((Hom.ofIsogeny φ).dual.comp (g.comp (Hom.ofIsogeny φ))).comp (Hom.ofIsogeny φ).dual) =
        (φ.degree * φ.degree) • g := by
      have h1 :
          (Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual = φ.degree • Hom.id W₂.toAffine := by
        rw [Hom.comp_dual_self, Hom.degree_ofIsogeny]
      calc (Hom.ofIsogeny φ).comp
            (((Hom.ofIsogeny φ).dual.comp (g.comp (Hom.ofIsogeny φ))).comp
              (Hom.ofIsogeny φ).dual)
          = ((Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual).comp
              (g.comp ((Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual)) := by
            simp only [Hom.comp_assoc]
        _ = (φ.degree • Hom.id W₂.toAffine).comp
              (g.comp (φ.degree • Hom.id W₂.toAffine)) := by
            rw [h1]
        _ = (φ.degree * φ.degree) • g := by
            rw [Hom.nsmul_comp, Hom.comp_nsmul, Hom.comp_nsmul, Hom.id_comp, Hom.comp_id, mul_smul]
    rw [hcomp, map_nsmul, nsmul_eq_mul, Nat.cast_mul]
    have hd : (φ.degree : QuadraticEnd.FractionField hπ₂) ≠ 0 :=
      Nat.cast_ne_zero.mpr φ.degree_ne_zero
    field_simp
  rw [hsymm, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr φ.degree_ne_zero)]
  exact QuadraticEnd.toFractionField_mem_order hπ₁ _

private theorem numberFieldOrder_discr_eq_of_algEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (O₁ : NumberFieldOrder K₁) (O₂ : NumberFieldOrder K₂)
    (Φ : K₁ ≃ₐ[ℚ] K₂) (h1 : ∀ x ∈ O₁.toSubalgebra, Φ x ∈ O₂.toSubalgebra)
    (h2 : ∀ y ∈ O₂.toSubalgebra, Φ.symm y ∈ O₁.toSubalgebra) : O₁.discr = O₂.discr := by
  let e : O₁.toSubalgebra ≃ₐ[ℤ] O₂.toSubalgebra :=
    AlgEquiv.ofLinearEquiv
      { toFun := fun x ↦ ⟨Φ x, h1 x x.property⟩
        invFun := fun y ↦ ⟨Φ.symm y, h2 y y.property⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add Φ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_zsmul Φ _ _)
        left_inv := fun _ ↦ Subtype.ext (Φ.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (Φ.apply_symm_apply _) }
      (fun _ _ ↦ Subtype.ext (map_mul Φ _ _))
  let b := Module.Free.chooseBasis ℤ O₁.toSubalgebra
  rw [← O₁.discr_eq_discr b, ← O₂.discr_eq_discr (b.map e.toLinearEquiv)]
  simpa only [Module.Basis.coe_map, AlgEquiv.coe_toLinearEquiv] using
    Algebra.discr_eq_discr_of_algEquiv b e

/-- A degree-1 isogeny (in particular a variable change) preserves `endDiscr`. -/
public theorem endDiscr_eq_of_isogeny_degree_one (φ : Isogeny W₁.toAffine W₂.toAffine)
    (hdeg : φ.degree = 1)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine)) :
    QuadraticEnd.endDiscr W₁ hπ₁ = QuadraticEnd.endDiscr W₂ hπ₂ := by
  have hdiscr := numberFieldOrder_discr_eq_of_algEquiv (QuadraticEnd.order hπ₁)
    (QuadraticEnd.order hπ₂) (isogenyAlgEquiv φ hπ₁ hπ₂)
    (fun x hx ↦ by simpa [hdeg] using degree_mul_isogenyAlgEquiv_mem_order φ hπ₁ hπ₂ hx)
    (fun y hy ↦ by simpa [hdeg] using degree_mul_isogenyAlgEquiv_symm_mem_order φ hπ₁ hπ₂ hy)
  unfold QuadraticEnd.endDiscr
  rw [hdiscr]

end IsogenyTransfer

/-- Endomorphism discriminant of an `F`-isomorphism class (returns `0` if `π ∈ ℤ`). -/
public def isoClassEndDiscr {F : Type*} [Field F] [Finite F] : IsoClass F → ℕ := by
  classical
  refine Quotient.lift (s := isoSetoid F)
    (fun E : EllipticCurveF F ↦
      let _ := E.property
      if hπ : Hom.ofIsogeny (frobeniusIsogeny E.val.toAffine) ∉
          Set.range (Int.cast : ℤ → Hom E.val.toAffine E.val.toAffine) then
        QuadraticEnd.endDiscr E.val hπ
      else 0) ?_
  intro E₁ E₂ ⟨C, hC⟩
  let _ := E₁.property; let _ := E₂.property
  have hC' : C • E₁.val.toAffine = E₂.val.toAffine := by rw [← hC]
  have hCinv : C⁻¹ • E₂.val.toAffine = E₁.val.toAffine := by rw [← hC', inv_smul_smul]
  let φ := variableChangeIsogeny C hC'
  have hφ_deg : φ.degree = 1 := degree_variableChangeIsogeny C hC'
  let ψ := variableChangeIsogeny C⁻¹ hCinv
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact ((frobenius_notMem_intCast_of_isogeny ψ h2) h1).elim
  · exact ((frobenius_notMem_intCast_of_isogeny φ h1) h2).elim
  · exact endDiscr_eq_of_isogeny_degree_one φ hφ_deg h1 h2

@[simp] public theorem isoClassEndDiscr_mk {F : Type*} [Field F] [Finite F] (E : EllipticCurveF F)
    (hπ : let _ := E.property; Hom.ofIsogeny (frobeniusIsogeny E.val.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom E.val.toAffine E.val.toAffine)) :
    isoClassEndDiscr (Quotient.mk (isoSetoid F) E) =
      let _ := E.property; QuadraticEnd.endDiscr E.val hπ := by
  classical
  dsimp only [isoClassEndDiscr]; rw [Quotient.lift_mk]; let _ := E.property; simp [hπ]

public theorem isoClassEndDiscr_mk_of_mem {F : Type*} [Field F] [Finite F] (E : EllipticCurveF F)
    (hπ : let _ := E.property; Hom.ofIsogeny (frobeniusIsogeny E.val.toAffine) ∈
      Set.range (Int.cast : ℤ → Hom E.val.toAffine E.val.toAffine)) :
    isoClassEndDiscr (Quotient.mk (isoSetoid F) E) = 0 := by
  classical
  dsimp only [isoClassEndDiscr]; rw [Quotient.lift_mk]; let _ := E.property; simp [hπ]

/-! ### Section 5: Full `n`-torsion criterion -/

section TorsionCriterion

variable {F : Type*} [Field F] [Finite F]

/-- Over an algebraic closure `Kbar` of a finite field `F` with `q` elements, an element `x`
satisfies `x ^ q = x` iff it lies in the image of `F`. -/
private theorem eq_pow_card_iff_mem_range_algebraMap (Kbar : Type*) [Field Kbar] [Algebra F Kbar]
    (x : Kbar) : x ^ Nat.card F = x ↔ x ∈ Set.range (algebraMap F Kbar) := by
  classical
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro hx
    let Q : Polynomial Kbar := Polynomial.X ^ Fintype.card F - Polynomial.X
    have hQne : Q ≠ 0 := by
      intro h0
      have h1 := congrArg (fun P : Polynomial Kbar ↦ P.coeff 1) h0
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
        Polynomial.coeff_zero] at h1
      have hne1 : (1 : ℕ) ≠ Fintype.card F := (Fintype.one_lt_card (α := F)).ne
      simp [hne1] at h1
    have hQdeg : Q.natDegree ≤ Fintype.card F := by
      dsimp only [Q]
      have h1le : 1 ≤ Fintype.card F := (Fintype.one_lt_card (α := F)).le
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le _) (by simpa using h1le))
    let imgF : Finset Kbar := Finset.univ.image (algebraMap F Kbar)
    have himg_card : imgF.card = Fintype.card F :=
      (Finset.card_image_of_injective _ (algebraMap F Kbar).injective).trans Finset.card_univ
    have himg_sub : imgF ⊆ Q.roots.toFinset := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨a, -, rfl⟩ := hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
        FiniteField.pow_card, sub_self]
    have hroots_le : Q.roots.toFinset.card ≤ Fintype.card F :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQdeg)
    have hroots_eq : imgF = Q.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card]; exact hroots_le)
    have hx_mem : x ∈ imgF := by
      rw [hroots_eq, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      simp [Q, hx]
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hx_mem
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

/-- Over a finite field `F` and `n ≥ 1` invertible in `F`, an elliptic curve `W / F` has full
rational `n`-torsion `W(F)[n] ≃+ (ZMod n)²` iff `n` divides `1 - π` in `End_F(W)`. -/
public theorem hasFullNTorsion_iff_exists_nsmul_eq_one_sub_frobenius
    (W : WeierstrassCurve F) [W.IsElliptic] [DecidableEq F]
    {n : ℕ} (hn : (n : F) ≠ 0) :
    Nonempty (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) ≃+ (ZMod n × ZMod n)) ↔
      ∃ f : Hom W.toAffine W.toAffine,
        n • f = 1 - Hom.ofIsogeny (frobeniusIsogeny W.toAffine) := by
  classical
  let _ := Fintype.ofFinite F
  have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
  have : NeZero n := ⟨hn0⟩
  have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn0
  let Kbar := AlgebraicClosure F
  have hnK : (n : Kbar) ≠ 0 := fun h ↦ hn ((algebraMap F Kbar).injective (by simpa using h))
  have hWK : (W⁄Kbar).IsElliptic := inferInstanceAs (W.map (algebraMap F Kbar)).IsElliptic
  -- Embedding of rational `n`-torsion into geometric `n`-torsion.
  let embMap : W.toAffine.Point →+ (W⁄Kbar).toAffine.Point :=
    (Affine.Point.map (W' := W.toAffine) (Algebra.ofId F Kbar)).comp
      (Affine.Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom
  have hembMap_inj : Function.Injective embMap :=
    (Affine.Point.map_injective (W' := W.toAffine) (Algebra.ofId F Kbar)).comp
      (Affine.Point.equivBaseChangeSelf W.toAffine).injective
  let emb : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) →+
      AddSubgroup.torsionBy (W⁄Kbar).toAffine.Point (n : ℤ) :=
    { toFun := fun P ↦ ⟨embMap P.val, by
        change (n : ℤ) • embMap P.val = 0
        have hP : (n : ℤ) • P.val = 0 := P.property
        rw [← map_zsmul, hP, map_zero]⟩
      map_zero' := Subtype.ext (map_zero embMap)
      map_add' := fun P Q ↦ Subtype.ext (map_add embMap P.val Q.val) }
  have hemb_inj : Function.Injective emb := fun P Q h ↦
    Subtype.ext (hembMap_inj (congrArg Subtype.val h))
  -- Geometric `n`-torsion is `(ZMod n)²` of cardinality `n²`.
  obtain ⟨eKbar⟩ := (W⁄Kbar).torsion_addEquiv_prod n hnK
  have hcardKbar :
      Nat.card (AddSubgroup.torsionBy (W⁄Kbar).toAffine.Point (n : ℤ)) = n ^ 2 := by
    rw [Nat.card_congr eKbar.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
  have hfinKbar : Finite (AddSubgroup.torsionBy (W⁄Kbar).toAffine.Point (n : ℤ)) :=
    Finite.of_equiv _ eKbar.symm.toEquiv
  -- Step 1: Full rational `n`-torsion iff `emb` is surjective iff every `P ∈ W(Kbar)[n]` is fixed
  -- by `q`-power Frobenius.
  have hstep1 :
      Nonempty (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) ≃+ (ZMod n × ZMod n)) ↔
        ∀ P : (W⁄Kbar).toAffine.Point, (n : ℤ) • P = 0 →
          (Hom.ofIsogeny (baseChangeFrobenius Kbar W.toAffine)).pointMap P = P := by
    constructor
    · rintro ⟨eF⟩ P hPn
      have hcardF : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) = n ^ 2 := by
        rw [Nat.card_congr eF.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
      have hfinF : Finite (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) :=
        Finite.of_equiv _ eF.symm.toEquiv
      let _ := Fintype.ofFinite (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ))
      let _ := Fintype.ofFinite (AddSubgroup.torsionBy (W⁄Kbar).toAffine.Point (n : ℤ))
      have hbij : Function.Bijective emb :=
        (Fintype.bijective_iff_injective_and_card emb).mpr
          ⟨hemb_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact
            hcardF.trans hcardKbar.symm⟩
      obtain ⟨Q, hQ⟩ := hbij.2 ⟨P, hPn⟩
      have hPeq : P = embMap Q.val := (congrArg Subtype.val hQ).symm
      rw [Hom.pointMap_ofIsogeny_baseChangeFrobenius, hPeq]
      cases hQ1 : Q.val with
      | zero => simp [embMap]
      | some x y h =>
        simp only [embMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          Affine.Point.equivBaseChangeSelf_some, Affine.Point.map_some, Algebra.ofId_apply,
          FiniteField.frobeniusAlgHom_apply, ← map_pow, FiniteField.pow_card]
    · intro hfix
      have hsurj : Function.Surjective emb := by
        rintro ⟨P, hPn⟩
        have hPn' : (n : ℤ) • P = 0 := hPn
        have hPfix := hfix P hPn'
        rw [Hom.pointMap_ofIsogeny_baseChangeFrobenius] at hPfix
        cases P with
        | zero => exact ⟨0, Subtype.ext (map_zero embMap)⟩
        | some x y hns =>
          simp only [Affine.Point.map_some, FiniteField.frobeniusAlgHom_apply,
            Affine.Point.some.injEq] at hPfix
          obtain ⟨x0, hx0⟩ := (eq_pow_card_iff_mem_range_algebraMap Kbar x).mp
            (by rw [Nat.card_eq_fintype_card (α := F)]; exact hPfix.1)
          obtain ⟨y0, hy0⟩ := (eq_pow_card_iff_mem_range_algebraMap Kbar y).mp
            (by rw [Nat.card_eq_fintype_card (α := F)]; exact hPfix.2)
          have hns' : (W.toAffine.map (algebraMap F Kbar)).Nonsingular x y := hns
          have hns0 : W.toAffine.Nonsingular x0 y0 := by
            rw [← W.toAffine.map_nonsingular (algebraMap F Kbar).injective x0 y0]
            simpa [hx0, hy0] using hns'
          let Q : W.toAffine.Point := .some x0 y0 hns0
          have hQmap : embMap Q = .some x y hns := by
            simp only [embMap, Q, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
              Affine.Point.equivBaseChangeSelf_some, Affine.Point.map_some, Algebra.ofId_apply,
              Affine.Point.some.injEq]
            exact ⟨hx0, hy0⟩
          have hQn : (n : ℤ) • Q = 0 := hembMap_inj <| by
            rw [map_zsmul, map_zero, hQmap]
            exact hPn'
          exact ⟨⟨Q, hQn⟩, Subtype.ext hQmap⟩
      exact ⟨(AddEquiv.ofBijective emb ⟨hemb_inj, hsurj⟩).trans eKbar⟩
  -- Step 2: Connect point-fixing on `W(Kbar)[n]` to kernel inclusion for `oneSubFrobeniusIsogeny`.
  rw [hstep1]
  have hmap_sub : ∀ a b : Hom W.toAffine W.toAffine,
      (a - b).map (algebraMap F Kbar) =
        a.map (algebraMap F Kbar) - b.map (algebraMap F Kbar) := fun a b ↦ by
    simp only [← Hom.mapAddHom_apply]
    exact map_sub (Hom.mapAddHom (algebraMap F Kbar)) a b
  have hmap_nsmul : ∀ (k : ℕ) (a : Hom W.toAffine W.toAffine),
      (k • a).map (algebraMap F Kbar) = k • a.map (algebraMap F Kbar) := fun k a ↦ by
    simp only [← Hom.mapAddHom_apply]
    exact map_nsmul (Hom.mapAddHom (algebraMap F Kbar)) k a
  have hmap_zsmul : ∀ (k : ℤ) (a : Hom W.toAffine W.toAffine),
      (k • a).map (algebraMap F Kbar) = k • a.map (algebraMap F Kbar) := fun k a ↦ by
    simp only [← Hom.mapAddHom_apply]
    exact map_zsmul (Hom.mapAddHom (algebraMap F Kbar)) k a
  let φ1 : Isogeny (W⁄Kbar).toAffine (W⁄Kbar).toAffine :=
    (oneSubFrobeniusIsogeny W.toAffine).map (algebraMap F Kbar)
  have : Algebra.IsSeparable (oneSubFrobeniusIsogeny W.toAffine).fieldPullback.fieldRange
      W.toAffine.FunctionField := isSeparable_oneSubFrobeniusIsogeny W.toAffine
  have : Algebra.IsSeparable φ1.fieldPullback.fieldRange (W⁄Kbar).toAffine.FunctionField :=
    isSeparable_map (oneSubFrobeniusIsogeny W.toAffine) (algebraMap F Kbar)
  let φn : Isogeny (W⁄Kbar).toAffine (W⁄Kbar).toAffine :=
    mulByIntIsogenyOfNeZero (W⁄Kbar).toAffine hnZ
  have hφn_hom : Hom.ofIsogeny φn = (n : ℤ) • Hom.id (W⁄Kbar).toAffine :=
    ofIsogeny_mulByIntIsogeny (W⁄Kbar).toAffine _
  have hφn_eq : φn = (mulByIntIsogenyOfNeZero W.toAffine hnZ).map (algebraMap F Kbar) := by
    apply Hom.ofIsogeny_injective
    have h1 : Hom.ofIsogeny ((mulByIntIsogenyOfNeZero W.toAffine hnZ).map (algebraMap F Kbar)) =
        (n : ℤ) • Hom.id (W.toAffine.map (algebraMap F Kbar)) := by
      rw [← Hom.ofIsogeny_map, ofIsogeny_mulByIntIsogeny, hmap_zsmul, Hom.id_map]
    exact hφn_hom.trans h1.symm
  have hφ1_hom : Hom.ofIsogeny φ1 =
      1 - Hom.ofIsogeny (baseChangeFrobenius Kbar W.toAffine) := by
    have h1 : Hom.ofIsogeny ((oneSubFrobeniusIsogeny W.toAffine).map (algebraMap F Kbar)) =
        Hom.id (W.toAffine.map (algebraMap F Kbar)) -
          Hom.ofIsogeny ((frobeniusIsogeny W.toAffine).map (algebraMap F Kbar)) := by
      rw [← Hom.ofIsogeny_map, ofIsogeny_oneSubFrobeniusIsogeny, hmap_sub, Hom.one_def,
        Hom.id_map, Hom.ofIsogeny_map]
    exact h1.trans (by rw [Hom.one_def, baseChangeFrobenius_def]; rfl)
  have hφn_card : Nat.card φn.ker = φn.degree := by
    have hdeg : φn.degree = n ^ 2 := by
      simp only [φn, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast]
    have hker_eq : Nat.card φn.ker =
        Nat.card (AddSubgroup.torsionBy (W⁄Kbar).toAffine.Point (n : ℤ)) := by
      let eqv : φn.ker ≃ AddSubgroup.torsionBy (W⁄Kbar).toAffine.Point (n : ℤ) :=
        { toFun := fun P ↦ ⟨(Affine.Point.equivBaseChangeSelf (W⁄Kbar).toAffine).symm P.val, by
            change (n : ℤ) • (Affine.Point.equivBaseChangeSelf (W⁄Kbar).toAffine).symm P.val = 0
            apply (Affine.Point.equivBaseChangeSelf (W⁄Kbar).toAffine).injective
            rw [map_zsmul, map_zero, AddEquiv.apply_symm_apply]
            exact (mem_ker_mulByIntIsogenyOfNeZero_iff _ hnZ).mp P.property⟩
          invFun := fun P ↦ ⟨Affine.Point.equivBaseChangeSelf (W⁄Kbar).toAffine P.val, by
            rw [mem_ker_mulByIntIsogenyOfNeZero_iff, ← map_zsmul]
            have hP : (n : ℤ) • P.val = 0 := P.property
            rw [hP, map_zero]⟩
          left_inv := fun P ↦ Subtype.ext (AddEquiv.apply_symm_apply _ P.val)
          right_inv := fun P ↦ Subtype.ext (AddEquiv.symm_apply_apply _ P.val) }
      exact Nat.card_congr eqv
    rw [hker_eq, hcardKbar, hdeg]
  have hker_iff :
      (∀ P : (W⁄Kbar).toAffine.Point, (n : ℤ) • P = 0 →
          (Hom.ofIsogeny (baseChangeFrobenius Kbar W.toAffine)).pointMap P = P) ↔
        φn.ker ≤ φ1.ker := by
    constructor
    · intro hfix P hP
      have hPn : (n : ℤ) • P = 0 := (mem_ker_mulByIntIsogenyOfNeZero_iff _ hnZ).mp hP
      let P₀ := (Affine.Point.equivBaseChangeSelf (W⁄Kbar).toAffine).symm P
      have hP0n : (n : ℤ) • P₀ = 0 := by
        apply (Affine.Point.equivBaseChangeSelf (W⁄Kbar).toAffine).injective
        rw [map_zsmul, map_zero, AddEquiv.apply_symm_apply]
        exact hPn
      have hPeq : P = Affine.Point.equivBaseChangeSelf (W⁄Kbar).toAffine P₀ :=
        (AddEquiv.apply_symm_apply _ P).symm
      rw [hPeq, Isogeny.mem_ker_iff_toPointHom_eq_zero,
        ← Hom.pointMap_ofIsogeny_eq_toPointHom, hφ1_hom, Hom.sub_pointMap,
        Hom.one_def, Hom.id_pointMap, hfix P₀ hP0n, sub_self]
    · intro hle P hPn
      have hPmem : Affine.Point.equivBaseChangeSelf (W⁄Kbar).toAffine P ∈ φn.ker := by
        rw [mem_ker_mulByIntIsogenyOfNeZero_iff, ← map_zsmul, hPn, map_zero]
      have hP1 := hle hPmem
      rw [Isogeny.mem_ker_iff_toPointHom_eq_zero,
        ← Hom.pointMap_ofIsogeny_eq_toPointHom, hφ1_hom, Hom.sub_pointMap,
        Hom.one_def, Hom.id_pointMap, sub_eq_zero] at hP1
      exact hP1.symm
  rw [hker_iff, ← Isogeny.existsUnique_comp_eq_iff_ker_le hφn_card φ1]
  -- Step 3: Factorisation over `Kbar` descends uniquely to `F` by Galois descent.
  constructor
  · rintro ⟨χ, hχ, -⟩
    have hfixed : ∀ σ : Kbar ≃ₐ[F] Kbar, χ.galoisConj W W σ = χ := fun σ ↦ by
      apply Isogeny.comp_right_injective φn
      have h1 : (χ.comp φn).galoisConj W W σ = χ.comp φn := by
        rw [hχ]
        exact Isogeny.galoisConj_map_algebraMap W W (oneSubFrobeniusIsogeny W.toAffine) σ
      have h2 : φn.galoisConj W W σ = φn := by
        rw [hφn_eq]
        exact Isogeny.galoisConj_map_algebraMap W W (mulByIntIsogenyOfNeZero W.toAffine hnZ) σ
      rw [Isogeny.galoisConj_comp, h2] at h1
      exact h1
    obtain ⟨ψ, hψ, -⟩ := (Isogeny.existsUnique_map_eq_iff_galoisFixed W W χ).mpr hfixed
    refine ⟨Hom.ofIsogeny ψ, ?_⟩
    apply Hom.map_injective (algebraMap F Kbar)
    have hL : (n • Hom.ofIsogeny ψ).map (algebraMap F Kbar) = Hom.ofIsogeny (χ.comp φn) := by
      have hcomp : n • Hom.ofIsogeny χ = Hom.ofIsogeny (χ.comp φn) := by
        rw [← Hom.ofIsogeny_comp_ofIsogeny, hφn_hom, Hom.comp_zsmul, Hom.comp_id, natCast_zsmul]
      rw [hmap_nsmul, Hom.ofIsogeny_map]
      exact (congrArg (fun ξ ↦ n • Hom.ofIsogeny ξ) hψ).trans hcomp
    have hR : (1 - Hom.ofIsogeny (frobeniusIsogeny W.toAffine)).map (algebraMap F Kbar) =
        Hom.ofIsogeny φ1 := by
      rw [← ofIsogeny_oneSubFrobeniusIsogeny, Hom.ofIsogeny_map]; rfl
    exact hL.trans ((congrArg Hom.ofIsogeny hχ).trans hR.symm)
  · rintro ⟨f, hf⟩
    have hf0 : f ≠ 0 := fun hz ↦ by
      rw [hz, smul_zero] at hf
      have h1 : Hom.ofIsogeny (oneSubFrobeniusIsogeny W.toAffine) = 0 := by
        rw [ofIsogeny_oneSubFrobeniusIsogeny]; exact hf.symm
      exact Hom.ofIsogeny_ne_zero _ h1
    obtain ⟨ψ, rfl⟩ := f.eq_zero_or_exists_ofIsogeny.resolve_left hf0
    let ψK : Isogeny (W⁄Kbar).toAffine (W⁄Kbar).toAffine := ψ.map (algebraMap F Kbar)
    have hψK_comp : ψK.comp φn = φ1 := by
      apply Hom.ofIsogeny_injective
      have h1 : Hom.ofIsogeny (ψK.comp φn) = n • Hom.ofIsogeny ψK := by
        rw [← Hom.ofIsogeny_comp_ofIsogeny, hφn_hom, Hom.comp_zsmul, Hom.comp_id, natCast_zsmul]
      have h2 : n • Hom.ofIsogeny ψK = (n • Hom.ofIsogeny ψ).map (algebraMap F Kbar) := by
        rw [hmap_nsmul, Hom.ofIsogeny_map]; rfl
      have h3 : (n • Hom.ofIsogeny ψ).map (algebraMap F Kbar) = Hom.ofIsogeny φ1 := by
        rw [hf, ← ofIsogeny_oneSubFrobeniusIsogeny, Hom.ofIsogeny_map]; rfl
      exact h1.trans (h2.trans h3)
    refine ⟨ψK, hψK_comp, fun χ' hχ' ↦ ?_⟩
    apply Isogeny.comp_right_injective φn
    exact hχ'.trans hψK_comp.symm

/-- **Full `n`-torsion via endomorphism discriminant**: for an ordinary curve `W / F` with
`1 ≤ n`, `n ∣ q - 1`, `n² ∣ t - (q + 1)`, full rational `n`-torsion holds iff
`endDiscr W hπ` divides `(4 q - t²) / n²` with a positive square quotient. -/
public theorem hasFullNTorsion_iff_exists_sq_mul_endDiscr
    (W : WeierstrassCurve F) [W.IsElliptic] [DecidableEq F]
    {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} (hn1 : 1 ≤ n)
    (hord : ¬ (p : ℤ) ∣ W.frobeniusTrace)
    (hnq : (n : ℤ) ∣ (Nat.card F : ℤ) - 1)
    (hnt : (n : ℤ) ^ 2 ∣ W.frobeniusTrace - ((Nat.card F : ℤ) + 1)) :
    let hπ := frobenius_notMem_intCast_of_not_dvd_trace (W := W) hp hord
    Nonempty (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) ≃+ (ZMod n × ZMod n)) ↔
      ∃ d : ℕ, 0 < d ∧
        d ^ 2 * QuadraticEnd.endDiscr W hπ =
          ((4 * (Nat.card F : ℤ) - W.frobeniusTrace ^ 2) / (n : ℤ) ^ 2).toNat := by
  intro hπ
  have hpq : (p : ℤ) ∣ (Nat.card F : ℤ) := by
    let _ := Fintype.ofFinite F
    obtain ⟨r, -, hr⟩ := FiniteField.card F p
    rw [Nat.card_eq_fintype_card, hr, Nat.cast_pow]
    exact dvd_pow_self _ r.ne_zero
  have hnF : (n : F) ≠ 0 := by
    intro h0
    have hpn : p ∣ n := (CharP.cast_eq_zero_iff F p n).mp h0
    have hpnZ : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
    have h1 : (p : ℤ) ∣ 1 := by
      have := hpnZ.trans hnq
      have hsub := dvd_sub hpq this
      simpa using hsub
    have := Int.le_of_dvd one_pos h1
    have := hp.two_le
    omega
  rw [hasFullNTorsion_iff_exists_nsmul_eq_one_sub_frobenius W hnF]
  -- Convert `∃ f, n • f = 1 - π` into `(1 - π) / n ∈ order hπ`.
  set α : QuadraticEnd.FractionField hπ :=
    (1 - QuadraticEnd.frobenius hπ) / (n : QuadraticEnd.FractionField hπ)
  have hnK : (n : QuadraticEnd.FractionField hπ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem_iff :
      (∃ f : Hom W.toAffine W.toAffine,
          n • f = 1 - Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) ↔
        α ∈ (QuadraticEnd.order hπ).toSubalgebra := by
    rw [QuadraticEnd.mem_order_iff_exists_hom]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      have h := congrArg (QuadraticEnd.toFractionField hπ) hf
      simp only [map_nsmul, map_sub, map_one, ← QuadraticEnd.frobenius_def] at h
      simp only [nsmul_eq_mul] at h
      exact eq_div_of_mul_eq hnK (by rw [mul_comm]; exact h)
    · rintro ⟨f, hf⟩
      refine ⟨f, QuadraticEnd.toFractionField_injective hπ ?_⟩
      simp only [map_nsmul, map_sub, map_one, ← QuadraticEnd.frobenius_def]
      simp only [nsmul_eq_mul]
      rw [hf, mul_div_cancel₀ _ hnK]
  rw [hmem_iff]
  -- `α = (1 - π) / n` satisfies `α² - b α + c = 0` with `b = (2 - t) / n`,
  -- `c = (q + 1 - t) / n²`.
  obtain ⟨k, hk⟩ := hnt
  obtain ⟨m, hm⟩ := hnq
  have hb_eq : 2 - W.frobeniusTrace = (n : ℤ) * (-m - n * k) := by
    have : W.frobeniusTrace = (Nat.card F : ℤ) + 1 + (n : ℤ) ^ 2 * k := by linarith
    have : (Nat.card F : ℤ) = 1 + (n : ℤ) * m := by linarith
    linarith
  have hc_eq : (Nat.card F : ℤ) + 1 - W.frobeniusTrace = (n : ℤ) ^ 2 * (-k) := by linarith
  set b : ℤ := -m - n * k
  set c : ℤ := -k
  have hα_eq : α ^ 2 - b * α + c = 0 := by
    have hπeq := QuadraticEnd.frobenius_sq_sub_trace_mul_add_card hπ
    have hbK : (2 : QuadraticEnd.FractionField hπ) - W.frobeniusTrace =
        (n : QuadraticEnd.FractionField hπ) * b := by exact_mod_cast hb_eq
    have hcK : (Nat.card F : QuadraticEnd.FractionField hπ) + 1 - W.frobeniusTrace =
        (n : QuadraticEnd.FractionField hπ) ^ 2 * c := by exact_mod_cast hc_eq
    dsimp only [α]
    field_simp
    linear_combination hπeq + (1 - QuadraticEnd.frobenius hπ) * hbK - hcK
  have hdisc_eq :
      (n : ℤ) ^ 2 * (4 * c - b ^ 2) = 4 * (Nat.card F : ℤ) - W.frobeniusTrace ^ 2 := by
    have h1 : (n : ℤ) * b = 2 - W.frobeniusTrace := hb_eq.symm
    have h2 : (n : ℤ) ^ 2 * c = (Nat.card F : ℤ) + 1 - W.frobeniusTrace := hc_eq.symm
    linear_combination 4 * h2 - (n * b + 2 - W.frobeniusTrace) * h1
  have hlt := QuadraticEnd.frobeniusTrace_sq_lt_four_mul_card hπ
  have hdisc : b ^ 2 < 4 * c := by
    have hn2 : (0 : ℤ) < (n : ℤ) ^ 2 := pow_pos (by omega) 2
    nlinarith
  have hdiv : (4 * (Nat.card F : ℤ) - W.frobeniusTrace ^ 2) / (n : ℤ) ^ 2 = 4 * c - b ^ 2 := by
    rw [← hdisc_eq, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by omega))]
  rw [hdiv]
  exact QuadraticEnd.mem_order_iff_exists_sq_mul_endDiscr hπ hα_eq hdisc

end TorsionCriterion

end TauCeti.EndomorphismOrder
