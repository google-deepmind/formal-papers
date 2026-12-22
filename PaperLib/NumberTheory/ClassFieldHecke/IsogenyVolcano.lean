/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.IdealAction
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Iteration
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor

/-!
# Isogeny volcano descending step

This module proves that nonemptiness of `curveFiber F t D` descends along prime `ℓ`-isogenies
(`ℓ ≠ char F`) whenever `ℓ² D ∣ 4 q - t²`, and inductively to `c² D` for any `c ≥ 1` coprime
to `char F` with `c² D ∣ 4 q - t²`.
-/

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny TauCeti.BurnsideMass TauCeti.EndomorphismOrder
open TauCeti.IdealQuotient TauCeti.IdealAction TauCeti.GlobalNumberFields NumberField
open scoped WeierstrassCurve NumberField Finset nonZeroDivisors

namespace TauCeti.IsogenyVolcano

/-! ### Section 4: Volcano descending step (`D ↦ ℓ² D`) -/

section VolcanoDescent

variable {F : Type*} [Field F] [Finite F]

/-- Over an algebraic closure of a finite field `F`, any `σ ∈ Gal(Kbar/F)` agrees with a power
of the `q`-power Frobenius on any given point `P ∈ W(Kbar)`. -/
private theorem exists_pointGaloisAction_eq_frobenius_pow
    [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (P : (W⁄(AlgebraicClosure F)).toAffine.Point) :
    ∃ k : ℕ, Multiplicative.toAdd (W.pointGaloisAction σ) P =
      ((Hom.ofIsogeny (baseChangeFrobenius (AlgebraicClosure F) W.toAffine)) ^ k).pointMap P := by
  classical
  let _ := Fintype.ofFinite F
  let Kbar := AlgebraicClosure F
  cases P with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, ← Affine.Point.zero_def, map_zero, Hom.one_def, Hom.id_pointMap]
  | some x y hns =>
    let M : IntermediateField F Kbar := IntermediateField.adjoin F ({x, y} : Set Kbar)
    have hfinM : FiniteDimensional F M := IntermediateField.finiteDimensional_adjoin fun z _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
    obtain ⟨α, hα⟩ := Field.exists_primitive_element F M
    have hmin : minpoly F (σ α.val) = minpoly F α.val := minpoly.algEquiv_eq σ α.val
    obtain ⟨k, hk⟩ := (TauCeti.FiniteField.mem_orbit_iff_exists_pow_card_pow (F := F)).mp
      ((TauCeti.FiniteField.mem_orbit_iff_minpoly_eq (F := F)).mpr hmin)
    let f₁ : M →ₐ[F] Kbar := σ.toAlgHom.comp M.val
    let f₂ : M →ₐ[F] Kbar := ((_root_.FiniteField.frobeniusAlgHom F Kbar) ^ k).comp M.val
    have hagree : f₁ α = f₂ α := by
      dsimp only [f₁, f₂, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val]
      rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
      exact hk.symm
    have hfeq : f₁ = f₂ := by
      ext z
      have hmem : z ∈ (IntermediateField.adjoin F ({α} : Set M)).toSubalgebra := by
        rw [hα]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α)] at hmem
      have hle : Algebra.adjoin F ({α} : Set M) ≤ AlgHom.equalizer f₁ f₂ :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr hagree)
      exact hle hmem
    have hxM : x ∈ M := IntermediateField.subset_adjoin F _ (Set.mem_insert x {y})
    have hyM : y ∈ M := IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem x rfl)
    have hσx : σ x = ((_root_.FiniteField.frobeniusAlgHom F Kbar) ^ k) x :=
      AlgHom.congr_fun hfeq ⟨x, hxM⟩
    have hσy : σ y = ((_root_.FiniteField.frobeniusAlgHom F Kbar) ^ k) y :=
      AlgHom.congr_fun hfeq ⟨y, hyM⟩
    refine ⟨k, ?_⟩
    rw [Hom.pow_ofIsogeny_baseChangeFrobenius_pointMap, WeierstrassCurve.pointGaloisAction_apply,
      Affine.Point.map_some, Affine.Point.map_some]
    congr 1

/-- In a 2-dimensional vector space `ZMod ℓ × ZMod ℓ` (`ℓ` prime), an additive endomorphism that
maps every vector to a scalar multiple of itself is a global scalar multiple of the identity. -/
private theorem exists_scalar_of_forall_mem_zmod_smul {ℓ : ℕ} [Fact ℓ.Prime]
    (T : (ZMod ℓ × ZMod ℓ) →+ (ZMod ℓ × ZMod ℓ))
    (hT : ∀ v, ∃ c : ZMod ℓ, T v = c • v) :
    ∃ c : ZMod ℓ, ∀ v, T v = c • v := by
  obtain ⟨c₁, hc₁⟩ := hT (1, 0)
  obtain ⟨c₂, hc₂⟩ := hT (0, 1)
  obtain ⟨c₃, hc₃⟩ := hT (1, 1)
  have hsum : T (1, 1) = (c₁, c₂) := by
    have h11 : ((1 : ZMod ℓ), (1 : ZMod ℓ)) = (1, 0) + (0, 1) := by ext <;> simp
    rw [h11, map_add, hc₁, hc₂]
    ext <;> simp
  have hc13 : c₁ = c₃ := by
    have := congrArg Prod.fst (hsum.symm.trans hc₃); simpa using this
  have hc23 : c₂ = c₃ := by
    have := congrArg Prod.snd (hsum.symm.trans hc₃); simpa using this
  refine ⟨c₃, fun ⟨a, b⟩ ↦ ?_⟩
  have hlin : ∀ (s : ZMod ℓ) (v : ZMod ℓ × ZMod ℓ), T (s • v) = s • T v := fun s v ↦ by
    have hs : s = (s.val : ZMod ℓ) := (ZMod.natCast_zmod_val s).symm
    rw [hs, Nat.cast_smul_eq_nsmul (ZMod ℓ), map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod ℓ)]
  have hv : (a, b) = a • ((1 : ZMod ℓ), (0 : ZMod ℓ)) + b • ((0 : ZMod ℓ), (1 : ZMod ℓ)) := by
    ext <;> simp
  rw [hv, map_add, hlin, hlin, hc₁, hc₂, hc13, hc23]
  ext <;> simp [mul_comm]

/-- Step 1 of volcano descent: if `ℓ² D ∣ 4 q - t²` where `D = endDiscr W hπ`, then the Frobenius
endomorphism splits as `π = a • 1 + ℓ • g` in `End_F(W)`. -/
private theorem exists_frobenius_eq_int_add_prime_smul
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ((ℓ : ℤ) ^ 2 * (QuadraticEnd.endDiscr W hπ : ℤ)) ∣
      (4 * (Nat.card F : ℤ) - W.frobeniusTrace ^ 2)) :
    ∃ (a : ℤ) (g : Hom W.toAffine W.toAffine),
      Hom.ofIsogeny (frobeniusIsogeny W.toAffine) = a • Hom.id W.toAffine + ℓ • g := by
  let t := W.frobeniusTrace
  let D := QuadraticEnd.endDiscr W hπ
  have hD : 0 < D := QuadraticEnd.endDiscr_pos hπ
  let O := QuadraticEnd.order hπ
  have hK2 : Module.finrank ℚ (QuadraticEnd.FractionField hπ) = 2 :=
    QuadraticEnd.finrank_fractionField_eq_two hπ
  have : NeZero O.index := ⟨O.index_ne_zero⟩
  let K := QuadraticEnd.FractionField hπ
  let f := O.index
  have hf0 : f ≠ 0 := O.index_ne_zero
  obtain ⟨d, hdpos, hd_eq⟩ := QuadraticEnd.exists_sq_mul_endDiscr_eq_four_card_sub_sq hπ
  have hlt : t ^ 2 < 4 * (Nat.card F : ℤ) := QuadraticEnd.frobeniusTrace_sq_lt_four_mul_card hπ
  have hℓ_dvd_d : ℓ ∣ d := by
    obtain ⟨k, hk⟩ := hdvd
    have hℓD_pos : (0 : ℤ) < (ℓ : ℤ) ^ 2 * (D : ℤ) :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hℓ.pos) 2) (Nat.cast_pos.mpr hD)
    have hk_pos : 0 < k := by nlinarith
    have hnat : d ^ 2 * D = ℓ ^ 2 * D * k.toNat := by
      have : ((d ^ 2 * D : ℕ) : ℤ) = ((ℓ ^ 2 * D * k.toNat : ℕ) : ℤ) := by
        rw [hd_eq, Int.toNat_of_nonneg (by linarith), hk]
        push_cast; rw [Int.toNat_of_nonneg hk_pos.le]
      exact_mod_cast this
    have hsq_dvd : ℓ ^ 2 ∣ d ^ 2 := ⟨k.toNat, by
      have := Nat.eq_of_mul_eq_mul_right hD (by linarith : d ^ 2 * D = ℓ ^ 2 * k.toNat * D)
      exact this⟩
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hsq_dvd
  obtain ⟨d', hd'⟩ := hℓ_dvd_d
  have hdiscr_π : (t ^ 2 - 4 * (Nat.card F : ℤ)) % 4 = 0 ∨
      (t ^ 2 - 4 * (Nat.card F : ℤ)) % 4 = 1 := by
    have := Int.sq_emod_four t; omega
  have hnsq_π : Fact (¬ IsSquare (t ^ 2 - 4 * (Nat.card F : ℤ))) :=
    ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  have hδπ : (2 * QuadraticEnd.frobenius hπ - (t : K)) ^ 2 =
      ((t ^ 2 - 4 * (Nat.card F : ℤ) : ℤ) : K) := by
    have h := QuadraticEnd.frobenius_sq_sub_trace_mul_add_card hπ
    push_cast; linear_combination 4 * h
  let Oπ := QuadraticOrder.numberFieldOrderOfSqrt (t ^ 2 - 4 * (Nat.card F : ℤ)) hdiscr_π
    (2 * QuadraticEnd.frobenius hπ - (t : K)) hδπ hK2
  have hdiscr_eq : Oπ.discr = ((d * f : ℕ) : ℤ) ^ 2 * NumberField.discr K := by
    rw [QuadraticOrder.numberFieldOrderOfSqrt_discr]
    have hOdiscr : O.discr = (f : ℤ) ^ 2 * NumberField.discr K := O.discr_eq_index_sq_mul
    have hD_neg : -(D : ℤ) = O.discr := QuadraticEnd.neg_endDiscr_eq_discr hπ
    have h4q : (4 * (Nat.card F : ℤ) - t ^ 2) = (d : ℤ) ^ 2 * (D : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) hd_eq
      rw [Int.toNat_of_nonneg (by linarith)] at this
      push_cast at this; exact this.symm
    push_cast; rw [mul_pow, mul_assoc, ← hOdiscr, ← hD_neg]
    linear_combination -h4q
  have hdf0 : d * f ≠ 0 := mul_ne_zero hdpos.ne' hf0
  have : NeZero (d * f) := ⟨hdf0⟩
  have hOπ_eq : Oπ = intAddMulOrder K (d * f) :=
    (NumberFieldOrder.eq_intAddMulOrder_iff_discr_eq hK2).mpr hdiscr_eq
  have hπ_in_Oπ : QuadraticEnd.frobenius hπ ∈ Oπ.toSubalgebra := by
    have hgen : (((t ^ 2 - 4 * (Nat.card F : ℤ) : ℤ) : K) +
        (2 * QuadraticEnd.frobenius hπ - (t : K))) / 2 ∈ Oπ.toSubalgebra := by
      rw [QuadraticOrder.numberFieldOrderOfSqrt_toSubalgebra_eq_adjoin]
      exact Algebra.subset_adjoin (Set.mem_singleton _)
    have heven : 2 ∣ t ^ 2 - t := by
      rcases Int.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 * k - 1), by rw [hk]; ring⟩
      · exact ⟨(2 * k + 1) * k, by rw [hk]; ring⟩
    obtain ⟨k, hk⟩ := heven
    have hkK : (t : K) ^ 2 - (t : K) = 2 * (k : K) := by exact_mod_cast hk
    have hshift : (((t ^ 2 - 4 * (Nat.card F : ℤ) : ℤ) : K) +
        (2 * QuadraticEnd.frobenius hπ - (t : K))) / 2 =
        QuadraticEnd.frobenius hπ + ((k - 2 * (Nat.card F : ℤ) : ℤ) : K) := by
      push_cast; linear_combination (1 / 2 : K) * hkK
    rw [hshift] at hgen
    have hsub := sub_mem hgen
      (Subalgebra.intCast_mem Oπ.toSubalgebra (k - 2 * (Nat.card F : ℤ)))
    rwa [add_sub_cancel_right] at hsub
  let πO : 𝓞 K := ⟨QuadraticEnd.frobenius hπ, Oπ.le_ringOfIntegers hπ_in_Oπ⟩
  have hπO_mem : πO ∈ (intAddMulOrder K (d * f)).toRingOfIntegers := by
    rw [← hOπ_eq]; exact (NumberFieldOrder.mem_toRingOfIntegers _).mpr hπ_in_Oπ
  obtain ⟨a, y, hy⟩ := NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder.mp hπO_mem
  let gO : 𝓞 K := ((d' * f : ℕ) : 𝓞 K) * y
  have hgO_mem : gO ∈ O.toRingOfIntegers := by
    rw [NumberFieldOrder.eq_intAddMulOrder_index hK2 O,
      NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder]
    refine ⟨0, (d' : 𝓞 K) * y, ?_⟩
    dsimp [gO]; push_cast; ring
  refine ⟨a, homOfOrderElem hπ gO hgO_mem, QuadraticEnd.toFractionField_injective hπ ?_⟩
  rw [← QuadraticEnd.frobenius_def, map_add, map_zsmul, map_nsmul, ← Hom.one_def, map_one,
    zsmul_eq_mul, mul_one, nsmul_eq_mul, toFractionField_homOfOrderElem]
  have h := congrArg (algebraMap (𝓞 K) K) hy
  simp only [map_add, map_mul, map_intCast, map_natCast, Nat.cast_mul] at h
  have hg : algebraMap (𝓞 K) K gO = (d' : K) * (f : K) * algebraMap (𝓞 K) K y := by
    change algebraMap (𝓞 K) K (((d' * f : ℕ) : 𝓞 K) * y) = _
    simp only [map_mul, map_natCast, Nat.cast_mul]
  change algebraMap (𝓞 K) K πO = (a : K) + (ℓ : K) * algebraMap (𝓞 K) K gO
  rw [h, hd', hg]
  push_cast; ring

/-- Step 2 of volcano descent: for a prime `ℓ ≠ char F`, there is an order generator `ω` of
`O = End_F(W)` (realized by `fω ∈ End_F(W)`) and a nonzero `ℓ`-torsion point `P₀ ∈ W(Kbar)[ℓ]`
that is not an eigenvector of `fω`. -/
private theorem exists_non_eigen_torsion_point
    [hdec : DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓF : (ℓ : F) ≠ 0) :
    ∃ (ω : QuadraticEnd.FractionField hπ) (fω : Hom W.toAffine W.toAffine)
      (P₀ : AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (ℓ : ℤ)),
      (QuadraticEnd.order hπ).toSubalgebra = Algebra.adjoin ℤ {ω} ∧
      ω ∈ (QuadraticEnd.order hπ).toSubalgebra ∧
      QuadraticEnd.toFractionField hπ fω = ω ∧
      P₀.val ≠ 0 ∧
      ∀ m : ℤ, (fω.map (algebraMap F (AlgebraicClosure F))).pointMap P₀.val ≠ m • P₀.val := by
  obtain rfl : hdec = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓZ : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hℓ.ne_zero
  let Kbar := AlgebraicClosure F
  have hℓK : (ℓ : Kbar) ≠ 0 :=
    fun h ↦ hℓF ((algebraMap F Kbar).injective (by simpa using h))
  let D := QuadraticEnd.endDiscr W hπ
  have hD : 0 < D := QuadraticEnd.endDiscr_pos hπ
  let K := QuadraticEnd.FractionField hπ
  let O := QuadraticEnd.order hπ
  let f := O.index
  have hK2 : Module.finrank ℚ K = 2 := QuadraticEnd.finrank_fractionField_eq_two hπ
  have hf0 : f ≠ 0 := O.index_ne_zero
  have : NeZero f := ⟨hf0⟩
  have hDmod := QuadraticEnd.endDiscr_mod_four hπ
  have hD4 : (-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1 := by omega
  have hnsqD : Fact (¬ IsSquare (-D : ℤ)) :=
    ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK2⟩
  obtain ⟨δ, hδ⟩ := NumberField.QuadraticField.exists_sq_eq_discr K
  have hfδ : ((f : K) * δ) ^ 2 = ((-D : ℤ) : K) := by
    rw [mul_pow, hδ]
    have h := O.discr_eq_index_sq_mul
    have hneg : -(D : ℤ) = O.discr := QuadraticEnd.neg_endDiscr_eq_discr hπ
    rw [← hneg] at h
    exact_mod_cast h.symm
  have hOeq : QuadraticOrder.numberFieldOrderOfSqrt (-D : ℤ) hD4 ((f : K) * δ) hfδ hK2 = O := by
    rw [QuadraticOrder.numberFieldOrderOfSqrt_eq_intAddMulOrder hK2 (f := f) hD4
      ((QuadraticEnd.neg_endDiscr_eq_discr hπ).trans O.discr_eq_index_sq_mul) _ hfδ,
      ← NumberFieldOrder.eq_intAddMulOrder_index hK2 O]
  let ω : K := (((-D : ℤ) : K) + (f : K) * δ) / 2
  have hO_adjoin : O.toSubalgebra = Algebra.adjoin ℤ {ω} := by
    rw [← hOeq, QuadraticOrder.numberFieldOrderOfSqrt_toSubalgebra_eq_adjoin]
  have hω_mem : ω ∈ O.toSubalgebra := by
    rw [hO_adjoin]; exact Algebra.subset_adjoin (Set.mem_singleton _)
  obtain ⟨fω, hfω⟩ := (QuadraticEnd.mem_order_iff_exists_hom hπ).mp hω_mem
  let fωK : Hom (W⁄Kbar).toAffine (W⁄Kbar).toAffine := fω.map (algebraMap F Kbar)
  have hnot_scalar : ¬ ∃ s : ℤ, ∀ P : (W⁄Kbar).toAffine.Point,
      (ℓ : ℤ) • P = 0 → fωK.pointMap P = s • P := by
    rintro ⟨s, hs⟩
    let φℓ := mulByIntIsogenyOfNeZero W.toAffine hℓZ
    have hφℓ_sep : Algebra.IsSeparable φℓ.fieldPullback.fieldRange W.toAffine.FunctionField :=
      (isSeparable_mulByIntIsogeny_iff W.toAffine _).mpr (by simpa using hℓF)
    let _ := hφℓ_sep
    have hdiv : ∃ h : Hom W.toAffine W.toAffine, fω - s • Hom.id W.toAffine = ℓ • h := by
      by_cases hz : fω - s • Hom.id W.toAffine = 0
      · exact ⟨0, by rw [hz, smul_zero]⟩
      · obtain ⟨ψ, hψ⟩ :=
          (fω - s • Hom.id W.toAffine).eq_zero_or_exists_ofIsogeny.resolve_left hz
        let ψK : Isogeny (W⁄Kbar).toAffine (W⁄Kbar).toAffine := ψ.map (algebraMap F Kbar)
        let φℓK : Isogeny (W⁄Kbar).toAffine (W⁄Kbar).toAffine := φℓ.map (algebraMap F Kbar)
        have hφℓK : φℓK = mulByIntIsogenyOfNeZero (W⁄Kbar).toAffine hℓZ := by
          apply Hom.ofIsogeny_injective
          have h1 : Hom.ofIsogeny (φℓ.map (algebraMap F Kbar)) =
              (Hom.ofIsogeny φℓ).map (algebraMap F Kbar) := (Hom.ofIsogeny_map _ _).symm
          have hφ : Hom.ofIsogeny φℓ = (ℓ : ℤ) • Hom.id W.toAffine :=
            ofIsogeny_mulByIntIsogeny W.toAffine _
          have h2 : (Hom.ofIsogeny φℓ).map (algebraMap F Kbar) =
              (ℓ : ℤ) • Hom.id (W.toAffine.map (algebraMap F Kbar)) := by
            rw [hφ]
            simpa only [Hom.mapAddHom_apply, Hom.id_map] using
              map_zsmul (Hom.mapAddHom (W₁ := W.toAffine) (W₂ := W.toAffine) (algebraMap F Kbar))
                (ℓ : ℤ) (Hom.id W.toAffine)
          have h3 : Hom.ofIsogeny (mulByIntIsogenyOfNeZero (W⁄Kbar).toAffine hℓZ) =
              (ℓ : ℤ) • Hom.id (W⁄Kbar).toAffine :=
            ofIsogeny_mulByIntIsogeny (W⁄Kbar).toAffine _
          exact (h1.trans h2).trans h3.symm
        have hψK_hom : Hom.ofIsogeny ψK = fωK - s • Hom.id (W⁄Kbar).toAffine := by
          have h1 : Hom.ofIsogeny (ψ.map (algebraMap F Kbar)) =
              (Hom.ofIsogeny ψ).map (algebraMap F Kbar) := (Hom.ofIsogeny_map _ _).symm
          have h2 : (fω - s • Hom.id W.toAffine).map (algebraMap F Kbar) =
              fω.map (algebraMap F Kbar) - s • Hom.id (W.toAffine.map (algebraMap F Kbar)) := by
            simpa only [Hom.mapAddHom_apply, Hom.id_map, map_zsmul] using
              map_sub (Hom.mapAddHom (W₁ := W.toAffine) (W₂ := W.toAffine) (algebraMap F Kbar))
                fω (s • Hom.id W.toAffine)
          exact h1.trans ((congrArg (·.map (algebraMap F Kbar)) hψ.symm).trans h2)
        obtain ⟨r, χK, hχK_sep, hχK_eq⟩ :=
          Isogeny.exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq (ringExpChar Kbar) ψK
        let _ := hχK_sep
        let Fr := Isogeny.iterateRelativeFrobeniusIsogeny (ringExpChar Kbar) (W⁄Kbar).toAffine r
        let Wfr := (W⁄Kbar).toAffine.map (iterateFrobenius Kbar (ringExpChar Kbar) r)
        let φℓfr := mulByIntIsogenyOfNeZero Wfr hℓZ
        have hφℓfr_sep : Algebra.IsSeparable φℓfr.fieldPullback.fieldRange Wfr.FunctionField :=
          (isSeparable_mulByIntIsogeny_iff Wfr _).mpr (by simpa using hℓK)
        let _ := hφℓfr_sep
        have hle_fr : φℓfr.ker ≤ χK.ker := by
          intro Q hQ
          rw [mem_ker_mulByIntIsogenyOfNeZero_iff] at hQ
          let P' := (Affine.Point.equivBaseChangeSelf Wfr).symm Q
          have hP'ℓ : (ℓ : ℤ) • P' = 0 := by
            apply (Affine.Point.equivBaseChangeSelf Wfr).injective
            rw [map_zsmul, map_zero, AddEquiv.apply_symm_apply]; exact hQ
          let frobR := iterateFrobenius Kbar (ringExpChar Kbar) r
          have hfrob_surj : Function.Surjective frobR := by
            rw [coe_iterateFrobenius]
            exact (surjective_frobenius Kbar _).iterate r
          obtain ⟨P, hP⟩ := Affine.Point.mapAlong_surjective frobR frobR.injective hfrob_surj P'
          have hFrP : (Hom.ofIsogeny Fr).pointMap P = P' := by
            rw [Isogeny.pointMap_iterateRelativeFrobeniusIsogeny]; exact hP
          have hPℓ : (ℓ : ℤ) • P = 0 := by
            apply Affine.Point.mapAlong_injective frobR frobR.injective
            rw [Affine.Point.mapAlong_zero, ← Isogeny.pointMap_iterateRelativeFrobeniusIsogeny,
              Hom.pointMap_zsmul, hFrP, hP'ℓ]
          have hkill : (Hom.ofIsogeny ψK).pointMap P = 0 := by
            rw [hψK_hom, Hom.sub_pointMap, Hom.zsmul_pointMap, Hom.id_pointMap,
              hs P hPℓ, sub_self]
          have hχP' : (Hom.ofIsogeny χK).pointMap P' = 0 := by
            rw [← hFrP, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, hχK_eq, hkill]
          have hQ_eq : Q = Affine.Point.equivBaseChangeSelf Wfr P' :=
            (AddEquiv.apply_symm_apply _ Q).symm
          rw [hQ_eq, Isogeny.mem_ker_iff_toPointHom_eq_zero,
            ← Hom.pointMap_ofIsogeny_eq_toPointHom]
          exact hχP'
        have hcard_fr : Nat.card φℓfr.ker = φℓfr.degree := Isogeny.card_ker_eq_degree φℓfr
        obtain ⟨ξK, hξK, -⟩ := (Isogeny.existsUnique_comp_eq_iff_ker_le hcard_fr χK).mpr hle_fr
        let ηK : Isogeny (W⁄Kbar).toAffine (W⁄Kbar).toAffine := ξK.comp Fr
        have hηK_eq : ηK.comp φℓK = ψK := by
          apply Hom.ofIsogeny_injective
          calc Hom.ofIsogeny (ηK.comp φℓK)
              = (Hom.ofIsogeny ξK).comp ((Hom.ofIsogeny Fr).comp (Hom.ofIsogeny φℓK)) := by
                change Hom.ofIsogeny ((ξK.comp Fr).comp φℓK) = _
                rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_assoc]
            _ = (Hom.ofIsogeny ξK).comp ((Hom.ofIsogeny Fr).comp
                  ((ℓ : ℤ) • Hom.id (W⁄Kbar).toAffine)) := by
                rw [hφℓK]; dsimp only [mulByIntIsogenyOfNeZero]; rw [ofIsogeny_mulByIntIsogeny]
            _ = (Hom.ofIsogeny ξK).comp (((ℓ : ℤ) • Hom.id Wfr).comp (Hom.ofIsogeny Fr)) := by
                rw [Hom.comp_zsmul, Hom.comp_id, Hom.zsmul_comp, Hom.id_comp]
            _ = (Hom.ofIsogeny (ξK.comp φℓfr)).comp (Hom.ofIsogeny Fr) := by
                rw [← Hom.ofIsogeny_comp_ofIsogeny]
                dsimp only [φℓfr, mulByIntIsogenyOfNeZero]
                rw [ofIsogeny_mulByIntIsogeny, Hom.comp_assoc]
            _ = Hom.ofIsogeny ψK := by
                rw [hξK, Hom.ofIsogeny_comp_ofIsogeny, hχK_eq]
        have : IsGalois F Kbar := {}
        have hfix : ∀ σ : Kbar ≃ₐ[F] Kbar, ηK.galoisConj W W σ = ηK := fun σ ↦ by
          apply Isogeny.comp_right_injective φℓK
          have h1 : (ηK.comp φℓK).galoisConj W W σ = ηK.comp φℓK := by
            rw [hηK_eq]; exact Isogeny.galoisConj_map_algebraMap W W ψ σ
          rw [Isogeny.galoisConj_comp, Isogeny.galoisConj_map_algebraMap W W φℓ σ] at h1
          exact h1
        obtain ⟨η, hη, -⟩ := (Isogeny.existsUnique_map_eq_iff_galoisFixed W W ηK).mpr hfix
        have hη_comp : η.comp φℓ = ψ := by
          apply Hom.ofIsogeny_injective
          apply Hom.map_injective (algebraMap F Kbar)
          dsimp only
          rw [Hom.ofIsogeny_map, Hom.ofIsogeny_map, Isogeny.comp_map]
          exact congrArg Hom.ofIsogeny ((congrArg (·.comp φℓK) hη).trans hηK_eq)
        refine ⟨Hom.ofIsogeny η, ?_⟩
        rw [hψ, ← hη_comp, ← Hom.ofIsogeny_comp_ofIsogeny]
        dsimp only [φℓ, mulByIntIsogenyOfNeZero]
        rw [ofIsogeny_mulByIntIsogeny, Hom.comp_zsmul, Hom.comp_id, natCast_zsmul]
    obtain ⟨h, hh⟩ := hdiv
    let u := QuadraticEnd.toFractionField hπ h
    have hu_mem : u ∈ O.toSubalgebra := QuadraticEnd.toFractionField_mem_order hπ h
    have hω_eq : ω = (s : K) + (ℓ : K) * u := by
      have h1 := congrArg (QuadraticEnd.toFractionField hπ) hh
      rw [map_sub, map_zsmul, map_nsmul, ← Hom.one_def, map_one, zsmul_eq_mul, mul_one,
        nsmul_eq_mul, hfω] at h1
      linear_combination h1
    have hℓf0 : ℓ * f ≠ 0 := mul_ne_zero hℓ.ne_zero hf0
    have : NeZero (ℓ * f) := ⟨hℓf0⟩
    have hω_in_ℓf : ω ∈ (intAddMulOrder K (ℓ * f)).toSubalgebra := by
      let uO : 𝓞 K := ⟨u, O.le_ringOfIntegers hu_mem⟩
      have huO_mem : uO ∈ (intAddMulOrder K f).toRingOfIntegers := by
        rw [← NumberFieldOrder.eq_intAddMulOrder_index hK2 O]
        exact (NumberFieldOrder.mem_toRingOfIntegers _).mpr hu_mem
      obtain ⟨au, yu, hyu⟩ := NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder.mp huO_mem
      let ωO : 𝓞 K := ⟨ω, O.le_ringOfIntegers hω_mem⟩
      have hωO_mem : ωO ∈ (intAddMulOrder K (ℓ * f)).toRingOfIntegers := by
        rw [NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder]
        refine ⟨s + ℓ * au, yu, ?_⟩
        apply IsFractionRing.injective (𝓞 K) K
        have hyuK : algebraMap (𝓞 K) K uO = (au : K) + (f : K) * algebraMap (𝓞 K) K yu := by
          have h := congrArg (algebraMap (𝓞 K) K) hyu
          simpa only [map_add, map_mul, map_intCast, map_natCast] using h
        simp only [map_add, map_mul, map_intCast, map_natCast, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, Nat.cast_mul]
        change ω = _
        rw [hω_eq, show u = algebraMap (𝓞 K) K uO from rfl, hyuK]
        ring
      exact (NumberFieldOrder.mem_toRingOfIntegers _).mp hωO_mem
    have hO_le : O.toSubalgebra ≤ (intAddMulOrder K (ℓ * f)).toSubalgebra := by
      rw [hO_adjoin]; exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hω_in_ℓf)
    have hdvd_idx := NumberFieldOrder.index_dvd_index_of_le hO_le
    rw [NumberFieldOrder.index_intAddMulOrder, hK2, pow_one] at hdvd_idx
    have hℓ1 : ℓ ∣ 1 := by
      obtain ⟨k, hk⟩ := hdvd_idx
      have h1 : 1 = ℓ * k := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hf0) (by linarith)
      exact ⟨k, h1⟩
    exact hℓ.not_dvd_one hℓ1
  obtain ⟨eℓ⟩ := (W⁄Kbar).torsion_addEquiv_prod ℓ hℓK
  let Ttor : AddSubgroup.torsionBy (W⁄Kbar).toAffine.Point (ℓ : ℤ) →+
      AddSubgroup.torsionBy (W⁄Kbar).toAffine.Point (ℓ : ℤ) :=
    { toFun := fun P ↦ ⟨fωK.pointMap P.val, by
        change (ℓ : ℤ) • fωK.pointMap P.val = 0
        have hP : (ℓ : ℤ) • P.val = 0 := P.property
        rw [← Hom.pointMap_zsmul, hP, Hom.pointMap_zero]⟩
      map_zero' := Subtype.ext (Hom.pointMap_zero _)
      map_add' := fun P Q ↦ Subtype.ext (Hom.pointMap_add _ P.val Q.val) }
  let T : (ZMod ℓ × ZMod ℓ) →+ (ZMod ℓ × ZMod ℓ) :=
    (eℓ.toAddMonoidHom.comp Ttor).comp eℓ.symm.toAddMonoidHom
  have hnot_eig : ¬ ∀ v, ∃ c : ZMod ℓ, T v = c • v := by
    intro hall
    obtain ⟨c, hc⟩ := exists_scalar_of_forall_mem_zmod_smul T hall
    apply hnot_scalar
    refine ⟨(c.val : ℤ), fun P hP ↦ ?_⟩
    have hTP := hc (eℓ ⟨P, hP⟩)
    have h1 : eℓ (Ttor ⟨P, hP⟩) = c • eℓ ⟨P, hP⟩ := by
      simpa [T, AddEquiv.symm_apply_apply] using hTP
    have h2 : Ttor ⟨P, hP⟩ = c.val • ⟨P, hP⟩ := by
      apply eℓ.injective
      rw [h1, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_zmod_val]
    have h3 : fωK.pointMap P = c.val • P := congrArg Subtype.val h2
    exact h3.trans (natCast_zsmul P c.val).symm
  push Not at hnot_eig
  obtain ⟨v, hv⟩ := hnot_eig
  let P₀ : AddSubgroup.torsionBy (W⁄Kbar).toAffine.Point (ℓ : ℤ) := eℓ.symm v
  have hP₀_ne : P₀.val ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by
      have : P₀ = 0 := Subtype.ext h0
      rw [← eℓ.apply_symm_apply v]; change eℓ P₀ = 0; rw [this, map_zero]
    exact hv 0 (by rw [hv0, map_zero, smul_zero])
  have hP₀_not_smul : ∀ m : ℤ, fωK.pointMap P₀.val ≠ m • P₀.val := by
    intro m hm
    apply hv (m : ZMod ℓ)
    have h1 : Ttor P₀ = m • P₀ := Subtype.ext hm
    have h2 : eℓ (Ttor P₀) = (m : ZMod ℓ) • eℓ P₀ := by
      rw [h1, map_zsmul, Int.cast_smul_eq_zsmul]
    simpa [T, P₀, AddEquiv.apply_symm_apply] using h2
  exact ⟨ω, fω, P₀, hO_adjoin, hω_mem, hfω, hP₀_ne, hP₀_not_smul⟩

/-- Step 3 of volcano descent: if `ψ : W → W'` is a separable `ℓ`-isogeny whose geometric kernel
is `ℤ • P₀` where `P₀` is not an eigenvector of the order generator `fω`, then
`endDiscr W' hπ' = ℓ² * endDiscr W hπ`. -/
private theorem endDiscr_velu_eq_sq_mul
    [DecidableEq (AlgebraicClosure F)]
    {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ω : QuadraticEnd.FractionField hπ} {fω : Hom W.toAffine W.toAffine}
    {P₀ : AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (ℓ : ℤ)}
    (hω_mem : ω ∈ (QuadraticEnd.order hπ).toSubalgebra)
    (hfω : QuadraticEnd.toFractionField hπ fω = ω)
    (hP₀_not_smul : ∀ m : ℤ,
      (fω.map (algebraMap F (AlgebraicClosure F))).pointMap P₀.val ≠ m • P₀.val)
    (ψ : Isogeny W.toAffine W'.toAffine)
    (hdegℓ : ψ.degree = ℓ)
    (hψ_sep : Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField)
    (hψ_ker : (ψ.map (algebraMap F (AlgebraicClosure F))).ker =
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf _ P₀.val)) :
    QuadraticEnd.endDiscr W' (frobenius_notMem_intCast_of_isogeny ψ hπ) =
      ℓ ^ 2 * QuadraticEnd.endDiscr W hπ := by
  let _ := hψ_sep
  let Kbar := AlgebraicClosure F
  let Q₀ : ((W⁄Kbar)⁄Kbar).toAffine.Point := Affine.Point.equivBaseChangeSelf _ P₀.val
  let Φ : AddSubgroup ((W⁄Kbar)⁄Kbar).toAffine.Point := AddSubgroup.zmultiples Q₀
  let hπ' := frobenius_notMem_intCast_of_isogeny ψ hπ
  let K := QuadraticEnd.FractionField hπ
  let K' := QuadraticEnd.FractionField hπ'
  let O := QuadraticEnd.order hπ
  let O' := QuadraticEnd.order hπ'
  let f := O.index
  let f' := O'.index
  have hf0 : f ≠ 0 := O.index_ne_zero
  have hf'0 : f' ≠ 0 := O'.index_ne_zero
  have : NeZero f := ⟨hf0⟩
  have : NeZero f' := ⟨hf'0⟩
  have hK2 : Module.finrank ℚ K = 2 := QuadraticEnd.finrank_fractionField_eq_two hπ
  have hK'2 : Module.finrank ℚ K' = 2 := QuadraticEnd.finrank_fractionField_eq_two hπ'
  let Ψ := isogenyAlgEquiv ψ hπ hπ'
  have hℓf0 : ℓ * f ≠ 0 := mul_ne_zero hℓ.ne_zero hf0
  have : NeZero (ℓ * f) := ⟨hℓf0⟩
  let O₁ : NumberFieldOrder K' := intAddMulOrder K' (ℓ * f)
  have hO₁_le_O' : O₁.toSubalgebra ≤ O'.toSubalgebra := by
    intro y hy
    let yO : 𝓞 K' := ⟨y, O₁.le_ringOfIntegers hy⟩
    have hyO_mem : yO ∈ (intAddMulOrder K' (ℓ * f)).toRingOfIntegers :=
      (NumberFieldOrder.mem_toRingOfIntegers _).mpr hy
    obtain ⟨a, z, hz⟩ := NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder.mp hyO_mem
    let eR := ringOfIntegersEquiv Ψ
    let xO : 𝓞 K := (f : 𝓞 K) * eR.symm z
    have hx_mem : (xO : K) ∈ O.toSubalgebra := by
      rw [NumberFieldOrder.eq_intAddMulOrder_index hK2 O]
      apply (NumberFieldOrder.mem_toRingOfIntegers (O := intAddMulOrder K f) (x := xO)).mp
      rw [NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder]
      exact ⟨0, eR.symm z, by dsimp [xO]; simp⟩
    have hmul := degree_mul_isogenyAlgEquiv_mem_order ψ hπ hπ' hx_mem
    rw [hdegℓ] at hmul
    have hy_eq : y = (a : K') + (ℓ : K') * Ψ (xO : K) := by
      have h0 := congrArg (algebraMap (𝓞 K') K') hz
      simp only [map_add, map_mul, map_intCast, map_natCast, Nat.cast_mul] at h0
      have hxO_val : algebraMap (𝓞 K) K xO = (f : K) * algebraMap (𝓞 K) K (eR.symm z) := by
        change algebraMap (𝓞 K) K ((f : 𝓞 K) * eR.symm z) = _
        simp only [map_mul, map_natCast]
      have hsymm : Ψ (algebraMap (𝓞 K) K (eR.symm z)) = algebraMap (𝓞 K') K' z :=
        Ψ.apply_symm_apply z.val
      change algebraMap (𝓞 K') K' yO = (a : K') + (ℓ : K') * Ψ (algebraMap (𝓞 K) K xO)
      rw [h0, hxO_val, map_mul, map_natCast, hsymm]; ring
    rw [hy_eq]
    exact add_mem (Subalgebra.intCast_mem _ a) hmul
  have hf'_dvd : f' ∣ ℓ * f := by
    have h := NumberFieldOrder.index_dvd_index_of_le hO₁_le_O'
    change f' ∣ (intAddMulOrder K' (ℓ * f)).index at h
    rwa [NumberFieldOrder.index_intAddMulOrder, hK'2, pow_one] at h
  have hℓf'0 : ℓ * f' ≠ 0 := mul_ne_zero hℓ.ne_zero hf'0
  have : NeZero (ℓ * f') := ⟨hℓf'0⟩
  let O₂ : NumberFieldOrder K := intAddMulOrder K (ℓ * f')
  have hO₂_le_O : O₂.toSubalgebra ≤ O.toSubalgebra := by
    intro x hx
    let xO : 𝓞 K := ⟨x, O₂.le_ringOfIntegers hx⟩
    have hxO_mem : xO ∈ (intAddMulOrder K (ℓ * f')).toRingOfIntegers :=
      (NumberFieldOrder.mem_toRingOfIntegers _).mpr hx
    obtain ⟨a, z, hz⟩ := NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder.mp hxO_mem
    let eR := ringOfIntegersEquiv Ψ
    let yO : 𝓞 K' := (f' : 𝓞 K') * eR z
    have hy_mem : (yO : K') ∈ O'.toSubalgebra := by
      rw [NumberFieldOrder.eq_intAddMulOrder_index hK'2 O']
      apply (NumberFieldOrder.mem_toRingOfIntegers (O := intAddMulOrder K' f') (x := yO)).mp
      rw [NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder]
      exact ⟨0, eR z, by dsimp [yO]; simp⟩
    have hmul := degree_mul_isogenyAlgEquiv_symm_mem_order ψ hπ hπ' hy_mem
    rw [hdegℓ] at hmul
    have hx_eq : x = (a : K) + (ℓ : K) * Ψ.symm (yO : K') := by
      have h0 := congrArg (algebraMap (𝓞 K) K) hz
      simp only [map_add, map_mul, map_intCast, map_natCast, Nat.cast_mul] at h0
      have hyO_val : algebraMap (𝓞 K') K' yO = (f' : K') * algebraMap (𝓞 K') K' (eR z) := by
        change algebraMap (𝓞 K') K' ((f' : 𝓞 K') * eR z) = _
        simp only [map_mul, map_natCast]
      have hfwd : Ψ.symm (algebraMap (𝓞 K') K' (eR z)) = algebraMap (𝓞 K) K z :=
        Ψ.symm_apply_apply z.val
      change algebraMap (𝓞 K) K xO = (a : K) + (ℓ : K) * Ψ.symm (algebraMap (𝓞 K') K' yO)
      rw [h0, hyO_val, map_mul, map_natCast, hfwd]; ring
    rw [hx_eq]
    exact add_mem (Subalgebra.intCast_mem _ a) hmul
  have hf_dvd : f ∣ ℓ * f' := by
    have h := NumberFieldOrder.index_dvd_index_of_le hO₂_le_O
    change f ∣ (intAddMulOrder K (ℓ * f')).index at h
    rwa [NumberFieldOrder.index_intAddMulOrder, hK2, pow_one] at h
  have hΨω_notMem : Ψ ω ∉ O'.toSubalgebra := by
    intro hmem
    obtain ⟨g, hg⟩ := (QuadraticEnd.mem_order_iff_exists_hom hπ').mp hmem
    have hcomm : (Hom.ofIsogeny ψ).comp fω = g.comp (Hom.ofIsogeny ψ) :=
      (comp_eq_iff_isogenyAlgEquiv ψ hπ hπ' fω g).mpr (by rw [hfω, hg])
    let ψK' : Isogeny (W⁄Kbar).toAffine (W'⁄Kbar).toAffine := ψ.map (algebraMap F Kbar)
    let fωK : Hom (W⁄Kbar).toAffine (W⁄Kbar).toAffine := fω.map (algebraMap F Kbar)
    let gK' : Hom (W'⁄Kbar).toAffine (W'⁄Kbar).toAffine := g.map (algebraMap F Kbar)
    have hcommK : (Hom.ofIsogeny ψK').comp fωK = gK'.comp (Hom.ofIsogeny ψK') := by
      have h := congrArg (fun ξ : Hom W.toAffine W'.toAffine ↦ ξ.map (algebraMap F Kbar)) hcomm
      rw [Hom.comp_map, Hom.comp_map, Hom.ofIsogeny_map] at h
      exact h
    have hpt := congrArg
      (fun ξ : Hom (W⁄Kbar).toAffine (W'⁄Kbar).toAffine ↦ ξ.pointMap P₀.val) hcommK
    rw [Hom.comp_pointMap, Hom.comp_pointMap] at hpt
    have : Algebra.IsSeparable ψK'.fieldPullback.fieldRange (W⁄Kbar).toAffine.FunctionField :=
      Isogeny.isSeparable_map ψ (algebraMap F Kbar)
    have hψK'_ker : ψK'.ker = Φ := hψ_ker
    have hψP0 : (Hom.ofIsogeny ψK').pointMap P₀.val = 0 := by
      rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero,
        hψK'_ker]
      exact AddSubgroup.mem_zmultiples Q₀
    rw [hψP0, Hom.pointMap_zero] at hpt
    have hker_mem : Affine.Point.equivBaseChangeSelf _ (fωK.pointMap P₀.val) ∈ Φ := by
      rw [← hψK'_ker]
      rw [Isogeny.mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom]
      exact hpt
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hker_mem
    have heq : fωK.pointMap P₀.val = m • P₀.val :=
      (Affine.Point.equivBaseChangeSelf _).injective (by rw [map_zsmul]; exact hm.symm)
    exact hP₀_not_smul m heq
  have hnot_dvd : ¬ f' ∣ f := by
    intro ⟨k, hk⟩
    apply hΨω_notMem
    let ωO : 𝓞 K := ⟨ω, O.le_ringOfIntegers hω_mem⟩
    have hωO : ωO ∈ (intAddMulOrder K f).toRingOfIntegers := by
      rw [← NumberFieldOrder.eq_intAddMulOrder_index hK2 O]
      exact (NumberFieldOrder.mem_toRingOfIntegers _).mpr hω_mem
    obtain ⟨a, y, hy⟩ := NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder.mp hωO
    let eR := ringOfIntegersEquiv Ψ
    have hΨωO : eR ωO ∈ (intAddMulOrder K' f').toRingOfIntegers := by
      rw [NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder]
      refine ⟨a, (k : 𝓞 K') * eR y, ?_⟩
      apply IsFractionRing.injective (𝓞 K') K'
      have h0 := congrArg (algebraMap (𝓞 K) K) hy
      simp only [map_add, map_mul, map_intCast, map_natCast] at h0
      have hΨ := congrArg Ψ h0
      simp only [map_add, map_intCast, map_mul, map_natCast] at hΨ
      simp only [map_add, map_mul, map_intCast, map_natCast]
      change Ψ (algebraMap (𝓞 K) K ωO) =
        (a : K') + (f' : K') * ((k : K') * Ψ (algebraMap (𝓞 K) K y))
      rw [hΨ, hk, Nat.cast_mul]; ring
    rw [NumberFieldOrder.eq_intAddMulOrder_index hK'2 O']
    exact (NumberFieldOrder.mem_toRingOfIntegers _).mp hΨωO
  have hf'_eq : f' = ℓ * f := by
    obtain ⟨m, hm⟩ := hf'_dvd
    obtain ⟨n, hn⟩ := hf_dvd
    have hmn : m * n = ℓ ^ 2 := by
      have h1 : ℓ ^ 2 * (f * f') = (m * n) * (f * f') := by
        calc ℓ ^ 2 * (f * f') = (ℓ * f) * (ℓ * f') := by ring
          _ = (f' * m) * (f * n) := by rw [hm, hn]
          _ = (m * n) * (f * f') := by ring
      exact (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pos_of_ne_zero hf0)
        (Nat.pos_of_ne_zero hf'0)) h1).symm
    have hm_dvd : m ∣ ℓ ^ 2 := ⟨n, hmn.symm⟩
    rcases (Nat.dvd_prime_pow hℓ).mp hm_dvd with ⟨i, hi, rfl⟩
    have hi_le : i ≤ 2 := hi
    interval_cases i
    · simpa using hm.symm
    · exfalso; apply hnot_dvd
      have : f = f' := Nat.eq_of_mul_eq_mul_left hℓ.pos (by linarith)
      exact ⟨1, by linarith⟩
    · exfalso; apply hnot_dvd
      have : f = f' * ℓ := Nat.eq_of_mul_eq_mul_left hℓ.pos (by linarith)
      exact ⟨ℓ, this⟩
  have hdiscrK : NumberField.discr K = NumberField.discr K' :=
    NumberField.discr_eq_discr_of_algEquiv K Ψ
  have h1 : -(QuadraticEnd.endDiscr W' hπ' : ℤ) = O'.discr :=
    QuadraticEnd.neg_endDiscr_eq_discr hπ'
  have h2 : -(QuadraticEnd.endDiscr W hπ : ℤ) = O.discr :=
    QuadraticEnd.neg_endDiscr_eq_discr hπ
  have h3 : O'.discr = (ℓ : ℤ) ^ 2 * O.discr := by
    rw [O'.discr_eq_index_sq_mul, O.discr_eq_index_sq_mul, ← hdiscrK]
    change (f' : ℤ) ^ 2 * NumberField.discr K =
      (ℓ : ℤ) ^ 2 * ((f : ℤ) ^ 2 * NumberField.discr K)
    rw [hf'_eq]; push_cast; ring
  have h4 : (QuadraticEnd.endDiscr W' hπ' : ℤ) =
      ((ℓ ^ 2 * QuadraticEnd.endDiscr W hπ : ℕ) : ℤ) := by
    push_cast; nlinarith
  exact_mod_cast h4

/-- **Volcano descending step (prime `ℓ ≠ p`)**: if `curveFiber F t D` is nonempty and
`ℓ² D ∣ 4 q - t²`, then `curveFiber F t (ℓ² D)` is nonempty. -/
public theorem nonempty_curveFiber_mul_sq_of_nonempty {p : ℕ} (hp : p.Prime) [CharP F p]
    {t : ℤ} {D ℓ : ℕ} (hD : 0 < D) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdvd : ((ℓ : ℤ) ^ 2 * (D : ℤ)) ∣ (4 * (Nat.card F : ℤ) - t ^ 2))
    (hne : (curveFiber F t D).Nonempty) :
    (curveFiber F t (ℓ ^ 2 * D)).Nonempty := by
  classical
  have hℓF : (ℓ : F) ≠ 0 := by
    intro h0
    have hpℓ : p ∣ ℓ := (CharP.cast_eq_zero_iff F p ℓ).mp h0
    exact hℓp ((hℓ.eq_one_or_self_of_dvd p hpℓ).resolve_left hp.ne_one).symm
  obtain ⟨c, hc⟩ := hne
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let W := E.val
  let _ := E.property
  have htr : W.frobeniusTrace = t := by simpa [IsoClass.frobeniusTrace_mk] using hc.1
  have hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) := by
    intro h
    have h0 : isoClassEndDiscr (Quotient.mk (isoSetoid F) E) = 0 :=
      isoClassEndDiscr_mk_of_mem E h
    have := hc.2
    omega
  have hD_eq : QuadraticEnd.endDiscr W hπ = D := by
    have := hc.2; rwa [isoClassEndDiscr_mk E hπ] at this
  have hπ_decomp := exists_frobenius_eq_int_add_prime_smul W hπ hℓ (by rwa [htr, hD_eq])
  let Kbar := AlgebraicClosure F
  have hgal_tor : ∀ (σ : Kbar ≃ₐ[F] Kbar) (P : (W⁄Kbar).toAffine.Point),
      (ℓ : ℤ) • P = 0 →
      ∃ m : ℤ, Multiplicative.toAdd (W.pointGaloisAction σ) P = m • P := by
    obtain ⟨a, g, hg⟩ := hπ_decomp
    have hfrob_act : ∀ P : (W⁄Kbar).toAffine.Point, (ℓ : ℤ) • P = 0 →
        (Hom.ofIsogeny (baseChangeFrobenius Kbar W.toAffine)).pointMap P = a • P := by
      intro P hP
      let gK : Hom (W⁄Kbar).toAffine (W⁄Kbar).toAffine := g.map (algebraMap F Kbar)
      have hmap_eq : Hom.ofIsogeny (baseChangeFrobenius Kbar W.toAffine) =
          a • Hom.id (W⁄Kbar).toAffine + ℓ • gK := by
        have h1 := congrArg
          (Hom.mapAddHom (W₁ := W.toAffine) (W₂ := W.toAffine) (algebraMap F Kbar)) hg
        simp only [map_add, map_zsmul, map_nsmul, Hom.mapAddHom_apply, Hom.id_map,
          Hom.ofIsogeny_map] at h1
        rw [baseChangeFrobenius_def]
        exact h1
      rw [hmap_eq, Hom.add_pointMap, Hom.zsmul_pointMap, Hom.id_pointMap, Hom.nsmul_pointMap,
        ← Hom.pointMap_nsmul, ← natCast_zsmul, hP, Hom.pointMap_zero, add_zero]
    have hfrob_pow : ∀ (k : ℕ) (P : (W⁄Kbar).toAffine.Point), (ℓ : ℤ) • P = 0 →
        ((Hom.ofIsogeny (baseChangeFrobenius Kbar W.toAffine)) ^ k).pointMap P = (a ^ k) • P := by
      intro k
      induction k with
      | zero => intro P _; rw [pow_zero, pow_zero, one_zsmul, Hom.one_def, Hom.id_pointMap]
      | succ k ih =>
        intro P hP
        rw [pow_succ', Hom.mul_def, Hom.comp_pointMap, ih P hP, Hom.pointMap_zsmul,
          hfrob_act P hP, smul_smul, pow_succ', mul_comm]
    intro σ P hP
    obtain ⟨k, hk⟩ := exists_pointGaloisAction_eq_frobenius_pow W σ P
    exact ⟨a ^ k, hk.trans (hfrob_pow k P hP)⟩
  obtain ⟨ω, fω, P₀, -, hω_mem, hfω, hP₀_ne, hP₀_not_smul⟩ :=
    exists_non_eigen_torsion_point W hπ hℓ hℓF
  let Q₀ : ((W⁄Kbar)⁄Kbar).toAffine.Point := Affine.Point.equivBaseChangeSelf _ P₀.val
  let Φ : AddSubgroup ((W⁄Kbar)⁄Kbar).toAffine.Point := AddSubgroup.zmultiples Q₀
  have hQ₀_ord : addOrderOf Q₀ = ℓ := by
    have hℓQ : ℓ • Q₀ = 0 := by
      rw [← natCast_zsmul, ← map_zsmul]
      have hP : (ℓ : ℤ) • P₀.val = 0 := P₀.property
      rw [hP, map_zero]
    have hdvd_ord : addOrderOf Q₀ ∣ ℓ := addOrderOf_dvd_of_nsmul_eq_zero hℓQ
    have hne1 : addOrderOf Q₀ ≠ 1 := by
      intro h1
      have hQ0 : Q₀ = 0 := by
        have h := addOrderOf_nsmul_eq_zero (x := Q₀)
        rwa [h1, one_nsmul] at h
      exact hP₀_ne ((Affine.Point.equivBaseChangeSelf _).injective (by simpa [Q₀] using hQ0))
    exact (hℓ.eq_one_or_self_of_dvd _ hdvd_ord).resolve_left hne1
  have hΦ_card : Nat.card Φ = ℓ := by rw [Nat.card_zmultiples, hQ₀_ord]
  have hΦ_fin : Finite Φ := Nat.finite_of_card_ne_zero (hΦ_card ▸ hℓ.ne_zero)
  have hΦ_gal : ∀ (σ : Kbar ≃ₐ[F] Kbar) (P : (W⁄Kbar).toAffine.Point),
      Affine.Point.equivBaseChangeSelf _ P ∈ Φ →
      Affine.Point.equivBaseChangeSelf _ (Multiplicative.toAdd (W.pointGaloisAction σ) P) ∈ Φ := by
    intro σ P hP
    obtain ⟨r, hr⟩ := AddSubgroup.mem_zmultiples_iff.mp hP
    have hP_eq : P = r • P₀.val := (Affine.Point.equivBaseChangeSelf _).injective (by
      rw [map_zsmul]; exact hr.symm)
    have hPℓ : (ℓ : ℤ) • P = 0 := by
      rw [hP_eq, smul_comm]; have hP0 : (ℓ : ℤ) • P₀.val = 0 := P₀.property; rw [hP0, smul_zero]
    obtain ⟨m, hm⟩ := hgal_tor σ P hPℓ
    rw [hm, map_zsmul]
    exact AddSubgroup.zsmul_mem Φ hP m
  obtain ⟨W', hW', ψ, hψ_deg, hψ_sep, hψ_ker⟩ := exists_veluDescent W Φ hΦ_gal
  let _ := hW'
  have hdiscr_W' := endDiscr_velu_eq_sq_mul hπ hℓ hω_mem hfω hP₀_not_smul ψ
    (hψ_deg.trans hΦ_card) hψ_sep hψ_ker
  refine ⟨Quotient.mk (isoSetoid F) ⟨W', hW'⟩, ?_, ?_⟩
  · rw [IsoClass.frobeniusTrace_mk]; exact ψ.frobeniusTrace_eq.symm.trans htr
  · rw [isoClassEndDiscr_mk _ (frobenius_notMem_intCast_of_isogeny ψ hπ), hdiscr_W', hD_eq]

/-- **Inductive volcano descent**: for any `c ≥ 1` coprime to `p` with `c² D ∣ 4 q - t²`,
nonemptiness of `curveFiber F t D` descends to `curveFiber F t (c² D)`. -/
public theorem nonempty_curveFiber_mul_sq_nat_of_nonempty {p : ℕ} (hp : p.Prime) [CharP F p]
    {t : ℤ} {D : ℕ} (hD : 0 < D) :
    ∀ {c : ℕ}, 0 < c → Nat.Coprime c p →
      ((c : ℤ) ^ 2 * (D : ℤ)) ∣ (4 * (Nat.card F : ℤ) - t ^ 2) →
      (curveFiber F t D).Nonempty →
      (curveFiber F t (c ^ 2 * D)).Nonempty := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc hcop hdvd hne
    by_cases hc1 : c = 1
    · simpa [hc1] using hne
    · obtain ⟨ℓ, hℓ, hℓc⟩ := Nat.exists_prime_and_dvd hc1
      obtain ⟨c', rfl⟩ := hℓc
      have hc'_pos : 0 < c' := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hc
      have hc'_lt : c' < ℓ * c' := lt_mul_of_one_lt_left hc'_pos hℓ.one_lt
      have hℓp : ℓ ≠ p := fun h ↦
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (h ▸ dvd_mul_right ℓ c') (dvd_refl p))
      have hc'_cop : Nat.Coprime c' p := (Nat.coprime_mul_iff_left.mp hcop).2
      have hdvd' : ((c' : ℤ) ^ 2 * (D : ℤ)) ∣ (4 * (Nat.card F : ℤ) - t ^ 2) :=
        dvd_trans ⟨(ℓ : ℤ) ^ 2, by push_cast; ring⟩ hdvd
      have hne' := ih c' hc'_lt hc'_pos hc'_cop hdvd' hne
      have hD' : 0 < c' ^ 2 * D := Nat.mul_pos (pow_pos hc'_pos 2) hD
      have hdvd_step : ((ℓ : ℤ) ^ 2 * ((c' ^ 2 * D : ℕ) : ℤ)) ∣
          (4 * (Nat.card F : ℤ) - t ^ 2) := by
        simpa [Nat.cast_mul, mul_pow, mul_assoc] using hdvd
      have hres := nonempty_curveFiber_mul_sq_of_nonempty hp hD' hℓ hℓp hdvd_step hne'
      simpa [mul_pow, mul_assoc] using hres

end VolcanoDescent

end TauCeti.IsogenyVolcano
