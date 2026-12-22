/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Complex analytic endomorphisms of elliptic curves

This module constructs complex elliptic curves with multiplication by an imaginary quadratic
integer (via Vélu's isogeny and Weierstrass `℘`-functions) and lifts any algebraic endomorphism
of a complex elliptic curve `E_L` to linear multiplication `z ↦ λ z` on `ℂ`.
-/

noncomputable section

open Complex Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny UpperHalfPlane
open scoped UpperHalfPlane ModularForm Finset PeriodPair

namespace TauCeti.ComplexTorus

/-! ### Section 1: Analytic CM curve and Vélu realization -/

/-- Every complex elliptic curve `E_L` has infinitely many points. -/
private lemma infinite_periodPair_point (L : PeriodPair) :
    Infinite L.weierstrassCurve.toAffine.Point := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ L.weierstrassPoint (((1 / (n + 2 : ℚ) : ℚ) : ℂ) * L.ω₁)) ?_
  intro m n h
  dsimp only at h
  set q : ℚ := 1 / (m + 2 : ℚ) - 1 / (n + 2 : ℚ)
  have hsub : ((q : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂) ∈ L.lattice := by
    rw [← L.weierstrassPoint_eq_zero_iff]
    have : ((q : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂) =
        (((1 / (m + 2 : ℚ) : ℚ) : ℂ) * L.ω₁) +
          -(((1 / (n + 2 : ℚ) : ℚ) : ℂ) * L.ω₁) := by
      simp only [q]; push_cast; ring
    rw [this, L.weierstrassPoint_add, L.weierstrassPoint_neg, h, add_neg_cancel]
  have hmem := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := q) (β := 0)).mp hsub
  have hden : q.den = 1 := hmem.1
  have hq_int : (q.num : ℚ) = q := by
    rw [← Rat.num_div_den q, hden]; simp
  have hlt1 : |q| < 1 := by
    have hm : (0 : ℚ) < 1 / (m + 2 : ℚ) := by positivity
    have hn : (0 : ℚ) < 1 / (n + 2 : ℚ) := by positivity
    have hm1 : 1 / (m + 2 : ℚ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℚ) m])
    have hn1 : 1 / (n + 2 : ℚ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℚ) n])
    rw [abs_lt]; constructor <;> dsimp only [q] <;> linarith
  have hk0 : q.num = 0 := by
    rw [← hq_int, ← Int.cast_abs] at hlt1
    have hlt2 : |q.num| < 1 := by exact_mod_cast hlt1
    have hlt3 := abs_lt.mp hlt2
    omega
  have hq0 : q = 0 := by rw [← hq_int, hk0, Int.cast_zero]
  have heq : (1 : ℚ) / (m + 2 : ℚ) = 1 / (n + 2 : ℚ) := sub_eq_zero.mp hq0
  have hmn : (m : ℚ) + 2 = (n : ℚ) + 2 := by
    have hm0 : ((m : ℚ) + 2) ≠ 0 := by positivity
    have hn0 : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp [hm0, hn0] at heq
    linarith
  exact_mod_cast (by linarith : (m : ℚ) = (n : ℚ))

/-- Helper: valuation of a finite sum is `< 1` if every summand has valuation `< 1`. -/
private lemma valuation_sum_lt_one {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact v.map_add_lt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For a scaling change of variables `C = ⟨u, 0, 0, 0⟩` with `C • W₁ = W₂`, the point map
of `variableChangeIsogeny C h` sends `(a, b)` to `(u⁻² a, u⁻³ b)`. -/
private lemma pointMap_variableChangeIsogeny_scale {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (u : Fˣ) (h : (⟨u, 0, 0, 0⟩ : VariableChange F) • W₁ = W₂)
    {a b : F} (hab : W₁.toAffine.Nonsingular a b)
    (hab' : W₂.toAffine.Nonsingular ((u : F)⁻¹ ^ 2 * a) ((u : F)⁻¹ ^ 3 * b)) :
    (Hom.ofIsogeny (variableChangeIsogeny (W₁ := W₁.toAffine) (W₂ := W₂.toAffine)
      ⟨u, 0, 0, 0⟩ h)).pointMap (.some a b hab) =
      .some ((u : F)⁻¹ ^ 2 * a) ((u : F)⁻¹ ^ 3 * b) hab' := by
  subst h
  let C : VariableChange F := ⟨u, 0, 0, 0⟩
  let φ := variableChangeIsogeny (W₁ := W₁.toAffine) (W₂ := (C • W₁).toAffine) C rfl
  rw [Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny, variableChangeIsogeny_pullback,
    tautologicalPoint_variableChangePullback, genericPoint_eq_some,
    pointEquivVariableChange_symm_some, Point.equivBaseChangeSelf_some,
    some_sub_baseChange_mem_polePoints_iff]
  have hinv : (C.baseChange W₁.toAffine.FunctionField)⁻¹ =
      C⁻¹.baseChange W₁.toAffine.FunctionField :=
    (map_inv (VariableChange.mapHom (algebraMap F W₁.toAffine.FunctionField)) C).symm
  rw [hinv]
  simp only [C, VariableChange.inv_def, VariableChange.baseChange, VariableChange.map_u,
    VariableChange.map_r, VariableChange.map_s, VariableChange.map_t, Units.coe_map,
    MonoidHom.coe_ofClass, Units.val_inv_eq_inv_val, map_zero, zero_mul, mul_zero, sub_zero,
    add_zero, neg_zero]
  have hplace : (W₁.toAffine.pointEquivDegreeOnePlace (.some a b hab)).val =
      Place.ofPrime F W₁.toAffine.FunctionField (CoordinateRing.pointPlace hab.1) :=
    coe_pointEquivDegreeOnePlace_some W₁.toAffine hab
  rw [hplace]
  set w := Place.ofPrime F W₁.toAffine.FunctionField (CoordinateRing.pointPlace hab.1)
  have hx : w.valuation (genericX W₁.toAffine - algebraMap F W₁.toAffine.FunctionField a) < 1 :=
    valuation_pointPlace_genericX_sub_lt_one W₁.toAffine hab.1
  have hy : w.valuation (genericY W₁.toAffine - algebraMap F W₁.toAffine.FunctionField b) < 1 :=
    valuation_pointPlace_genericY_sub_lt_one W₁.toAffine hab.1
  constructor
  · have heq : algebraMap F W₁.toAffine.FunctionField (u : F)⁻¹ ^ 2 * genericX W₁.toAffine -
        algebraMap F W₁.toAffine.FunctionField ((u : F)⁻¹ ^ 2 * a) =
        algebraMap F W₁.toAffine.FunctionField ((u : F)⁻¹ ^ 2) *
          (genericX W₁.toAffine - algebraMap F W₁.toAffine.FunctionField a) := by
      rw [map_mul, map_pow]; ring
    rw [heq, map_mul]
    calc w.valuation (algebraMap F W₁.toAffine.FunctionField ((u : F)⁻¹ ^ 2)) *
          w.valuation (genericX W₁.toAffine - algebraMap F W₁.toAffine.FunctionField a)
        ≤ 1 * w.valuation (genericX W₁.toAffine - algebraMap F W₁.toAffine.FunctionField a) :=
          mul_le_mul_of_nonneg_right (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
            zero_le
      _ < 1 := by simpa using hx
  · have heq : algebraMap F W₁.toAffine.FunctionField (u : F)⁻¹ ^ 3 * genericY W₁.toAffine -
        algebraMap F W₁.toAffine.FunctionField ((u : F)⁻¹ ^ 3 * b) =
        algebraMap F W₁.toAffine.FunctionField ((u : F)⁻¹ ^ 3) *
          (genericY W₁.toAffine - algebraMap F W₁.toAffine.FunctionField b) := by
      rw [map_mul, map_pow]; ring
    rw [heq, map_mul]
    calc w.valuation (algebraMap F W₁.toAffine.FunctionField ((u : F)⁻¹ ^ 3)) *
          w.valuation (genericY W₁.toAffine - algebraMap F W₁.toAffine.FunctionField b)
        ≤ 1 * w.valuation (genericY W₁.toAffine - algebraMap F W₁.toAffine.FunctionField b) :=
          mul_le_mul_of_nonneg_right (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
            zero_le
      _ < 1 := by simpa using hy

/-- For `b, c ∈ ℤ` with `b² - 4 c < 0`, construct a complex elliptic curve `E_τ` and an
algebraic endomorphism `φ` acting as `P(z) ↦ P(τ z)`, hence solving `φ² - b φ + c = 0`. -/
public theorem exists_complex_cm_curve {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) :
    ∃ (W : WeierstrassCurve ℂ) (_ : W.IsElliptic)
      (φ : Hom W.toAffine W.toAffine),
      φ ^ 2 - b • φ + c • (1 : Hom W.toAffine W.toAffine) = 0 := by
  classical
  set D : ℕ := (4 * c - b ^ 2).toNat
  have hD_int : (D : ℤ) = 4 * c - b ^ 2 := Int.toNat_of_nonneg (by linarith)
  have hD_pos : 0 < D := by omega
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  set cN : ℕ := c.toNat
  have hcN_int : (cN : ℤ) = c := Int.toNat_of_nonneg hc_pos.le
  have hcN_pos : 0 < cN := by omega
  have hsqrt_pos : (0 : ℝ) < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD_pos)
  let τ : ℍ := ⟨((b : ℂ) + (Real.sqrt D : ℂ) * Complex.I) / 2, by
    simp only [div_ofNat_im, add_im, intCast_im, mul_im, ofReal_re, Complex.I_im, mul_one,
      ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
    linarith⟩
  have hτ_eq : (τ : ℂ) ^ 2 - (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 := by
    have hD_real : ((Real.sqrt D : ℂ)) ^ 2 = (D : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg D)
    have hD_c : (D : ℂ) = 4 * (c : ℂ) - (b : ℂ) ^ 2 := by exact_mod_cast hD_int
    change (((b : ℂ) + (Real.sqrt D : ℂ) * Complex.I) / 2) ^ 2 -
      (b : ℂ) * (((b : ℂ) + (Real.sqrt D : ℂ) * Complex.I) / 2) + (c : ℂ) = 0
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((Real.sqrt D : ℂ) ^ 2 * hI - hD_real - hD_c) / 4
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  let uτ : ℂˣ := Units.mk0 (τ : ℂ) hτ_ne
  let L : PeriodPair := τ.periodPair
  let L' : PeriodPair := uτ⁻¹ • L
  have hL_im : 0 < (τ : ℂ).im := τ.im_pos
  have hmem_L' : ∀ z : ℂ, z ∈ L'.lattice ↔ (τ : ℂ) * z ∈ L.lattice := fun z ↦ by
    have h1 := PeriodPair.mul_mem_lattice_smul_iff (L := L) (c := uτ⁻¹) (x := (τ : ℂ) * z)
    simpa [L', uτ, inv_mul_cancel_left₀ hτ_ne] using h1
  have hL_le_L' : L.lattice ≤ L'.lattice := by
    intro z hz
    rw [hmem_L']
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    have h1 : (τ : ℂ) * (m * L.ω₁ + n * L.ω₂) =
        ((m * b + n : ℤ) : ℂ) * (τ : ℂ) + ((-m * c : ℤ) : ℂ) := by
      simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      push_cast
      linear_combination (m : ℂ) * hτ_eq
    rw [h1]
    exact UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ (m * b + n) (-m * c)
  have hc_inv_mem : (cN : ℂ) * (τ : ℂ)⁻¹ ∈ L.lattice := by
    have h1 : (cN : ℂ) * (τ : ℂ)⁻¹ = (-1 : ℤ) * (τ : ℂ) + (b : ℤ) := by
      have hcC : (cN : ℂ) = (c : ℂ) := by exact_mod_cast hcN_int
      rw [hcC, mul_inv_eq_iff_eq_mul₀ hτ_ne]
      push_cast; linear_combination hτ_eq
    rw [h1]
    exact UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ (-1) b
  have hk_inv_mem_L' : ∀ k : ℤ, (k : ℂ) * (τ : ℂ)⁻¹ ∈ L'.lattice := fun k ↦ by
    rw [hmem_L', mul_left_comm, mul_inv_cancel₀ hτ_ne, mul_one]
    simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ 0 k
  have hk_mem_L_iff :
      ∀ k : ℤ, (k : ℂ) * (τ : ℂ)⁻¹ ∈ L.lattice ↔ (c : ℤ) ∣ k := by
    intro k
    constructor
    · intro hk
      obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hk
      have hmul : (k : ℂ) = ((m * b + n : ℤ) : ℂ) * (τ : ℂ) + ((-m * c : ℤ) : ℂ) := by
        have h2 := congrArg ((τ : ℂ) * ·) hmn
        simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
          mul_left_comm _ (k : ℂ), mul_inv_cancel₀ hτ_ne] at h2
        push_cast
        linear_combination -h2 + (m : ℂ) * hτ_eq
      have him := congrArg Complex.im hmul
      simp only [intCast_im, add_im, mul_im, intCast_re, zero_mul, add_zero] at him
      have hmbn : (m * b + n : ℤ) = 0 := by
        have h0 : ((m * b + n : ℤ) : ℝ) = 0 := (mul_eq_zero.mp him.symm).resolve_right hL_im.ne'
        exact_mod_cast h0
      have hre := congrArg Complex.re hmul
      simp only [hmbn, Int.cast_zero, zero_mul, zero_add, intCast_re] at hre
      have hk_eq : k = -m * c := by exact_mod_cast hre
      exact ⟨-m, by linarith⟩
    · rintro ⟨q, rfl⟩
      have h1 : ((c * q : ℤ) : ℂ) * (τ : ℂ)⁻¹ = q • ((cN : ℂ) * (τ : ℂ)⁻¹) := by
        have hcC : (cN : ℂ) = (c : ℂ) := by exact_mod_cast hcN_int
        rw [zsmul_eq_mul, hcC]; push_cast; ring
      rw [h1]
      exact Submodule.smul_mem L.lattice q hc_inv_mem
  have hcoset : ∀ z ∈ L'.lattice,
      ∃ k ∈ Finset.range cN, z - (k : ℂ) * (τ : ℂ)⁻¹ ∈ L.lattice := by
    intro z hz
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp ((hmem_L' z).mp hz)
    set r : ℕ := (n % c).toNat
    have hr_nonneg : 0 ≤ n % c := Int.emod_nonneg n hc_pos.ne'
    have hr_int : (r : ℤ) = n % c := Int.toNat_of_nonneg hr_nonneg
    have hr_lt : r < cN := by
      have hlt : n % c < c := Int.emod_lt_of_pos n hc_pos
      omega
    refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    have hz_eq : z = (m : ℂ) + (n : ℂ) * (τ : ℂ)⁻¹ := by
      simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂,
        mul_one] at hmn
      have h1 : (τ : ℂ) * z = (τ : ℂ) * ((m : ℂ) + (n : ℂ) * (τ : ℂ)⁻¹) := by
        rw [mul_add, mul_left_comm, mul_inv_cancel₀ hτ_ne, mul_one,
          mul_comm (τ : ℂ) (m : ℂ)]
        exact hmn.symm
      exact mul_left_cancel₀ hτ_ne h1
    have hdiff : z - (r : ℂ) * (τ : ℂ)⁻¹ =
        (m : ℂ) + ((n - r : ℤ) : ℂ) * (τ : ℂ)⁻¹ := by
      rw [hz_eq]; push_cast; ring
    rw [hdiff]
    refine add_mem
      (by simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ 0 m)
      ((hk_mem_L_iff (n - r)).mpr ?_)
    rw [hr_int]
    exact ⟨n / c, by linarith [Int.emod_add_mul_ediv n c]⟩
  -- Build the finite subgroup `Φ ≤ (E_L⁄ℂ).Point` corresponding to `L' / L`.
  let E_L : WeierstrassCurve.Affine ℂ := L.weierstrassCurve.toAffine
  let equivE := Affine.Point.equivBaseChangeSelf E_L
  let Φ : AddSubgroup (E_L⁄ℂ).toAffine.Point :=
    (L'.lattice.toAddSubgroup.map L.weierstrassPointHom).map equivE.toAddMonoidHom
  let fΦ : Fin cN → Φ := fun k ↦
    ⟨equivE (L.weierstrassPoint ((k.val : ℂ) * (τ : ℂ)⁻¹)),
      ⟨L.weierstrassPoint ((k.val : ℂ) * (τ : ℂ)⁻¹),
        ⟨(k.val : ℂ) * (τ : ℂ)⁻¹, by simpa using hk_inv_mem_L' k.val,
          L.weierstrassPointHom_apply _⟩, rfl⟩⟩
  have hfΦ_bij : Function.Bijective fΦ := by
    constructor
    · intro k₁ k₂ h
      have h1 : L.weierstrassPoint ((k₁.val : ℂ) * (τ : ℂ)⁻¹) =
          L.weierstrassPoint ((k₂.val : ℂ) * (τ : ℂ)⁻¹) :=
        equivE.injective (congrArg Subtype.val h)
      have hsub :
          (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℂ) * (τ : ℂ)⁻¹ ∈ L.lattice := by
        rw [← L.weierstrassPoint_eq_zero_iff]
        have : (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℂ) * (τ : ℂ)⁻¹ =
            (k₁.val : ℂ) * (τ : ℂ)⁻¹ + -((k₂.val : ℂ) * (τ : ℂ)⁻¹) := by
          push_cast; ring
        rw [this, L.weierstrassPoint_add, L.weierstrassPoint_neg, h1, add_neg_cancel]
      have hdvd : c ∣ ((k₁.val : ℤ) - (k₂.val : ℤ)) := (hk_mem_L_iff _).mp hsub
      have hlt₁ : (k₁.val : ℤ) < c := by omega
      have hlt₂ : (k₂.val : ℤ) < c := by omega
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by nlinarith
      subst hq0
      exact Fin.ext (by omega)
    · rintro ⟨Q, ⟨P, ⟨z, hz, rfl⟩, rfl⟩⟩
      obtain ⟨k, hk, hzk⟩ := hcoset z hz
      refine ⟨⟨k, Finset.mem_range.mp hk⟩, Subtype.ext (congrArg equivE ?_)⟩
      have hz_eq : z = (k : ℂ) * (τ : ℂ)⁻¹ +
          (⟨z - (k : ℂ) * (τ : ℂ)⁻¹, hzk⟩ : L.lattice) := by
        simp
      conv_rhs => rw [hz_eq]
      rw [L.weierstrassPointHom_apply]
      exact (L.weierstrassPoint_add_coe _ _).symm
  have hΦ_fin : Finite Φ := Finite.of_surjective fΦ hfΦ_bij.2
  let _ := hΦ_fin
  let _ : Fintype Φ := Fintype.ofFinite Φ
  -- Liouville identity for `℘[L']` in terms of translates of `℘[L]` over `Fin cN`.
  let G : ℂ → ℂ := fun z ↦
    ℘[L'] z - ∑ k : Fin cN,
      if k.val = 0 then ℘[L] z
      else ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) - ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)
  have hk_not_mem : ∀ k : Fin cN, k.val ≠ 0 → (k.val : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := by
    intro k hk hmem
    have hdvd : c ∣ (k.val : ℤ) := by simpa using (hk_mem_L_iff (k.val : ℤ)).mp hmem
    obtain ⟨q, hq⟩ := hdvd
    have hlt : (k.val : ℤ) < c := by omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  have hG_per : ∀ w ∈ L'.lattice, Function.Periodic G w := by
    intro w hw z
    have hL'_eq : ℘[L'] (z + w) = ℘[L'] z := L'.weierstrassP_add_coe z ⟨w, hw⟩
    obtain ⟨kw, hkw_mem, hkw_sub⟩ := hcoset w hw
    let σ : Fin cN ≃ Fin cN :=
      { toFun := fun k ↦ ⟨(k.val + kw) % cN, Nat.mod_lt _ hcN_pos⟩
        invFun := fun k ↦ ⟨(k.val + (cN - kw)) % cN, Nat.mod_lt _ hcN_pos⟩
        left_inv := fun k ↦ by
          ext; dsimp
          have hkw_lt : kw < cN := Finset.mem_range.mp hkw_mem
          have h1 : (k.val + kw) % cN + (cN - kw) ≡ k.val + cN [MOD cN] := by
            have := Nat.ModEq.add_right (cN - kw) (Nat.mod_modEq (k.val + kw) cN)
            simpa [Nat.add_assoc, Nat.add_sub_of_le hkw_lt.le] using this
          rw [Nat.ModEq] at h1
          simpa [Nat.mod_eq_of_lt k.isLt] using h1
        right_inv := fun k ↦ by
          ext; dsimp
          have hkw_lt : kw < cN := Finset.mem_range.mp hkw_mem
          have h1 : (k.val + (cN - kw)) % cN + kw ≡ k.val + cN [MOD cN] := by
            have := Nat.ModEq.add_right kw (Nat.mod_modEq (k.val + (cN - kw)) cN)
            simpa [Nat.add_assoc, Nat.sub_add_cancel hkw_lt.le] using this
          rw [Nat.ModEq] at h1
          simpa [Nat.mod_eq_of_lt k.isLt] using h1 }
    have hshift : ∀ k : Fin cN,
        ℘[L] (z + w + (k.val : ℂ) * (τ : ℂ)⁻¹) =
          ℘[L] (z + ((σ k).val : ℂ) * (τ : ℂ)⁻¹) := by
      intro k
      have hmod : (c : ℤ) ∣ (((k.val : ℤ) + (kw : ℤ)) - ((σ k).val : ℤ)) := by
        have hdiv : (cN : ℤ) * ((k.val + kw) / cN : ℕ) + ((k.val + kw) % cN : ℕ) =
            (k.val : ℤ) + (kw : ℤ) := by
          exact_mod_cast Nat.div_add_mod (k.val + kw) cN
        refine ⟨((k.val + kw) / cN : ℕ), ?_⟩
        change (k.val : ℤ) + (kw : ℤ) - ((k.val + kw) % cN : ℕ) = c * ((k.val + kw) / cN : ℕ)
        rw [← hcN_int]; linarith
      have hdiff_L : (w - (kw : ℂ) * (τ : ℂ)⁻¹) +
          ((((k.val : ℤ) + (kw : ℤ)) - ((σ k).val : ℤ) : ℤ) : ℂ) * (τ : ℂ)⁻¹ ∈
            L.lattice :=
        add_mem hkw_sub ((hk_mem_L_iff _).mpr hmod)
      have heq : z + w + (k.val : ℂ) * (τ : ℂ)⁻¹ =
          (z + ((σ k).val : ℂ) * (τ : ℂ)⁻¹) +
            ((⟨_, hdiff_L⟩ : L.lattice) : ℂ) := by
        push_cast; ring
      rw [heq, L.weierstrassP_add_coe]
    have hsum_eq :
        (∑ k : Fin cN, if k.val = 0 then ℘[L] (z + w)
          else ℘[L] (z + w + (k.val : ℂ) * (τ : ℂ)⁻¹) -
            ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) =
        (∑ k : Fin cN, if k.val = 0 then ℘[L] z
          else ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) -
            ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) := by
      have hsplit : ∀ u : ℂ,
          (∑ k : Fin cN, if k.val = 0 then ℘[L] u
            else ℘[L] (u + (k.val : ℂ) * (τ : ℂ)⁻¹) -
              ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) =
          (∑ k : Fin cN, ℘[L] (u + (k.val : ℂ) * (τ : ℂ)⁻¹)) -
          (∑ k : Fin cN,
            if k.val = 0 then (0 : ℂ) else ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) := by
        intro u
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk0 <;> simp [hk0]
      rw [hsplit (z + w), hsplit z]
      congr 1
      calc ∑ k : Fin cN, ℘[L] (z + w + (k.val : ℂ) * (τ : ℂ)⁻¹)
          = ∑ k : Fin cN, ℘[L] (z + ((σ k).val : ℂ) * (τ : ℂ)⁻¹) :=
            Finset.sum_congr rfl fun k _ ↦ hshift k
        _ = ∑ k : Fin cN, ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) :=
            Equiv.sum_comp σ fun k ↦ ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹)
    simp only [G, hL'_eq, hsum_eq]
  have hG_off : ∀ z ∉ L'.lattice, DifferentiableAt ℂ G z := by
    intro z hz
    have h1 : DifferentiableAt ℂ ℘[L'] z :=
      (L'.analyticOnNhd_weierstrassP z hz).differentiableAt
    have h2 : DifferentiableAt ℂ (fun u ↦ ∑ k : Fin cN,
        if k.val = 0 then ℘[L] u
        else ℘[L] (u + (k.val : ℂ) * (τ : ℂ)⁻¹) -
          ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) z := by
      refine DifferentiableAt.fun_sum fun k _ ↦ ?_
      split_ifs with hk0
      · exact (L.analyticOnNhd_weierstrassP z (fun h ↦ hz (hL_le_L' h))).differentiableAt
      · have hnotL : z + (k.val : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦ by
          have : z = (z + (k.val : ℂ) * (τ : ℂ)⁻¹) - (k.val : ℂ) * (τ : ℂ)⁻¹ := by ring
          exact hz (this ▸ sub_mem (hL_le_L' h) (hk_inv_mem_L' k.val))
        exact ((L.analyticOnNhd_weierstrassP _ hnotL).differentiableAt.comp z
          (differentiableAt_id.add (differentiableAt_const _))).sub (differentiableAt_const _)
    exact h1.sub h2
  have hG_zero_val : G 0 = 0 := by
    simp [G, PeriodPair.weierstrassP_zero]
  have hG_at_zero : DifferentiableAt ℂ G 0 := by
    let H : ℂ → ℂ := fun z ↦
      (L'.weierstrassPExcept 0 z - L.weierstrassPExcept 0 z) - ∑ k : Fin cN,
        if k.val = 0 then (0 : ℂ)
        else ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) - ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)
    have hH_diff : DifferentiableAt ℂ H 0 := by
      have h1 : DifferentiableAt ℂ
          (fun z ↦ L'.weierstrassPExcept 0 z - L.weierstrassPExcept 0 z) 0 :=
        (L'.analyticAt_weierstrassPExcept 0).differentiableAt.sub
          (L.analyticAt_weierstrassPExcept 0).differentiableAt
      have h2 : DifferentiableAt ℂ (fun z ↦ ∑ k : Fin cN,
          if k.val = 0 then (0 : ℂ)
          else ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) -
            ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) 0 := by
        refine DifferentiableAt.fun_sum fun k _ ↦ ?_
        split_ifs with hk0
        · exact differentiableAt_const _
        · have hnot : (0 : ℂ) + (k.val : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := by
            simpa using hk_not_mem k hk0
          exact ((L.analyticOnNhd_weierstrassP _ hnot).differentiableAt.comp
            0 (differentiableAt_id.add (differentiableAt_const _))).sub
            (differentiableAt_const _)
      exact h1.sub h2
    refine hH_diff.congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with z _
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [H, hG_zero_val]
    · have h0L' : L'.weierstrassPExcept 0 z = ℘[L'] z - 1 / z ^ 2 := by
        have hd := L'.weierstrassPExcept_def ⟨0, zero_mem _⟩ z
        simp only [sq, mul_zero, div_zero, sub_zero, zero_sub] at hd
        linear_combination hd
      have h0L : L.weierstrassPExcept 0 z = ℘[L] z - 1 / z ^ 2 := by
        have hd := L.weierstrassPExcept_def ⟨0, zero_mem _⟩ z
        simp only [sq, mul_zero, div_zero, sub_zero, zero_sub] at hd
        linear_combination hd
      have hsum_diff :
          (∑ k : Fin cN, if k.val = 0 then ℘[L] z
            else ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) -
              ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) -
          (∑ k : Fin cN, if k.val = 0 then (0 : ℂ)
            else ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) -
              ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) =
          ℘[L] z := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ k : Fin cN,
            (if k.val = 0 then ℘[L] z
              else ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) -
                ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) -
            (if k.val = 0 then (0 : ℂ)
              else ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) -
                ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹)) =
            if k = ⟨0, hcN_pos⟩ then ℘[L] z else 0 := by
          intro k
          by_cases hk0 : k.val = 0
          · have : k = ⟨0, hcN_pos⟩ := Fin.ext hk0
            simp [this]
          · have : k ≠ ⟨0, hcN_pos⟩ := fun h ↦ hk0 (congrArg Fin.val h)
            simp [hk0, this]
        simp [hterm]
      simp only [G, H, h0L', h0L]
      linear_combination -hsum_diff
  have hG_diff : Differentiable ℂ G := L'.differentiable_of_periodic hG_per hG_at_zero hG_off
  have hG_eq_zero : ∀ z : ℂ, G z = 0 := fun z ↦ by
    have hconst := Differentiable.apply_eq_apply_of_bounded hG_diff
      (IsZLattice.isCompact_range_of_periodic L'.lattice G hG_diff.continuous
        (fun u w hw ↦ hG_per w hw u)).isBounded z 0
    rwa [hG_zero_val] at hconst
  -- Evaluate `℘[L']` and `℘'[L'] / 2` as sums over `Φ`.
  have hx_sum : ∀ z ∉ L'.lattice,
      ℘[L'] z = ∑ Q : Φ,
        (Point.xCoord (equivE (L.weierstrassPoint z) + Q.val) - Point.xCoord Q.val) := by
    intro z hz
    have hGz := sub_eq_zero.mp (hG_eq_zero z)
    rw [hGz, ← hfΦ_bij.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hz_notL : z ∉ L.lattice := fun h ↦ hz (hL_le_L' h)
    have hzk_notL : z + (k.val : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦
      hz (by simpa using sub_mem (hL_le_L' h) (hk_inv_mem_L' k.val))
    have hadd : equivE (L.weierstrassPoint z) + (fΦ k).val =
        equivE (L.weierstrassPoint (z + (k.val : ℂ) * (τ : ℂ)⁻¹)) := by
      simp only [fΦ, ← map_add, ← L.weierstrassPoint_add]
    have hx_add : Point.xCoord (equivE (L.weierstrassPoint z) + (fΦ k).val) =
        ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) := by
      rw [hadd, L.weierstrassPoint_of_notMem hzk_notL, Point.equivBaseChangeSelf_some,
        Point.xCoord_some]
    split_ifs with hk0
    · have hk_eq : (k.val : ℂ) * (τ : ℂ)⁻¹ = 0 := by simp [hk0]
      have hQ0 : (fΦ k).val = 0 := by simp [fΦ, hk_eq, L.weierstrassPoint_zero]
      rw [hx_add, hQ0, hk_eq, add_zero, Point.xCoord_zero, sub_zero]
    · rw [hx_add]
      have hxQ : Point.xCoord (fΦ k).val = ℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹) := by
        change Point.xCoord (equivE (L.weierstrassPoint ((k.val : ℂ) * (τ : ℂ)⁻¹))) = _
        rw [L.weierstrassPoint_of_notMem (hk_not_mem k hk0), Point.equivBaseChangeSelf_some,
          Point.xCoord_some]
      rw [hxQ]
  have hy_sum_const : (∑ Q : Φ, Point.yCoord Q.val) = 0 := by
    have hneg : ∀ Q : Φ, Point.yCoord (-Q.val) = -Point.yCoord Q.val := fun Q ↦ by
      rcases Q.val with _ | ⟨x, y, hxy⟩
      · change Point.yCoord (-(0 : (E_L⁄ℂ).toAffine.Point)) = -Point.yCoord (0 : _)
        simp
      · simp [Point.neg_some, WeierstrassCurve.Affine.negY, E_L]
    have h1 : (∑ Q : Φ, Point.yCoord Q.val) = -(∑ Q : Φ, Point.yCoord Q.val) := by
      calc ∑ Q : Φ, Point.yCoord Q.val
          = ∑ Q : Φ, Point.yCoord (-Q).val :=
            (Fintype.sum_equiv (Equiv.neg Φ) _ _ fun _ ↦ rfl).symm
        _ = ∑ Q : Φ, -Point.yCoord Q.val := Finset.sum_congr rfl fun Q _ ↦ hneg Q
        _ = -(∑ Q : Φ, Point.yCoord Q.val) :=
            Finset.sum_neg_distrib (s := Finset.univ) (f := fun Q : Φ ↦ Point.yCoord Q.val)
    linear_combination h1 / 2
  have hy_sum : ∀ z ∉ L'.lattice,
      ℘'[L'] z / 2 = ∑ Q : Φ,
        (Point.yCoord (equivE (L.weierstrassPoint z) + Q.val) - Point.yCoord Q.val) := by
    intro z hz
    have hderiv_G : HasDerivAt G
        (℘'[L'] z - ∑ k : Fin cN,
          if k.val = 0 then ℘'[L] z else ℘'[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹)) z := by
      refine (L'.hasDerivAt_weierstrassP hz).sub ?_
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      split_ifs with hk0
      · exact L.hasDerivAt_weierstrassP (fun h ↦ hz (hL_le_L' h))
      · have hnotL : z + (k.val : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦
          hz (by simpa using sub_mem (hL_le_L' h) (hk_inv_mem_L' k.val))
        simpa using ((L.hasDerivAt_weierstrassP hnotL).comp z
          ((hasDerivAt_id z).add_const ((k.val : ℂ) * (τ : ℂ)⁻¹))).sub_const
          (℘[L] ((k.val : ℂ) * (τ : ℂ)⁻¹))
    have hderiv_zero : HasDerivAt G 0 z := by
      simpa [show G = fun _ ↦ (0 : ℂ) from funext hG_eq_zero] using hasDerivAt_const z (0 : ℂ)
    have hEq := sub_eq_zero.mp (hderiv_G.unique hderiv_zero)
    rw [Finset.sum_sub_distrib, hy_sum_const, sub_zero, ← hfΦ_bij.sum_comp, hEq, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk_notL : z + (k.val : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦
      hz (by simpa using sub_mem (hL_le_L' h) (hk_inv_mem_L' k.val))
    have hadd : equivE (L.weierstrassPoint z) + (fΦ k).val =
        equivE (L.weierstrassPoint (z + (k.val : ℂ) * (τ : ℂ)⁻¹)) := by
      simp only [fΦ, ← map_add, ← L.weierstrassPoint_add]
    rw [hadd, L.weierstrassPoint_of_notMem hzk_notL, Point.equivBaseChangeSelf_some,
      Point.yCoord_some]
    split_ifs with hk0
    · simp [hk0]
    · rfl
  -- Show `veluX` and `veluY` reduce at `L.weierstrassPoint z` to `℘[L'] z`, `℘'[L'] z / 2`.
  have hval_velu : ∀ z ∉ L'.lattice,
      let w := (E_L.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val
      w.valuation (veluX E_L Φ - algebraMap ℂ E_L.FunctionField (℘[L'] z)) < 1 ∧
      w.valuation (veluY E_L Φ - algebraMap ℂ E_L.FunctionField (℘'[L'] z / 2)) < 1 := by
    intro z hz w
    have htrans_lt : ∀ Q : Φ,
        w.valuation (translation E_L Q.val (genericX E_L) -
          algebraMap ℂ E_L.FunctionField
            (Point.xCoord (equivE (L.weierstrassPoint z) + Q.val))) < 1 ∧
        w.valuation (translation E_L Q.val (genericY E_L) -
          algebraMap ℂ E_L.FunctionField
            (Point.yCoord (equivE (L.weierstrassPoint z) + Q.val))) < 1 := by
      intro Q
      obtain ⟨k, hk⟩ := hfΦ_bij.2 Q
      let R : E_L.Point := L.weierstrassPoint ((k.val : ℂ) * (τ : ℂ)⁻¹)
      have hQR : Q.val = equivE R := by rw [← hk]
      have hzk_notL : z + (k.val : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦
        hz (by simpa using sub_mem (hL_le_L' h) (hk_inv_mem_L' k.val))
      have hPR : L.weierstrassPoint z + R =
          .some (℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹))
            (℘'[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) / 2)
            (L.nonsingular_weierstrassP hzk_notL) := by
        rw [← L.weierstrassPoint_add, L.weierstrassPoint_of_notMem hzk_notL]
      have hplace : (translation E_L Q.val)⁻¹ • w =
          (E_L.pointEquivDegreeOnePlace (L.weierstrassPoint z + R)).val := by
        rw [hQR, ← translation_neg, ← map_neg, translation_smul_pointEquivDegreeOnePlace,
          sub_neg_eq_add]
      have hxC : Point.xCoord (equivE (L.weierstrassPoint z) + Q.val) =
          ℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) := by
        rw [hQR, ← map_add, hPR, Point.equivBaseChangeSelf_some, Point.xCoord_some]
      have hyC : Point.yCoord (equivE (L.weierstrassPoint z) + Q.val) =
          ℘'[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) / 2 := by
        rw [hQR, ← map_add, hPR, Point.equivBaseChangeSelf_some, Point.yCoord_some]
      have hval_rew : ∀ f : E_L.FunctionField,
          w.valuation (translation E_L Q.val f) =
            ((translation E_L Q.val)⁻¹ • w).valuation f := fun f ↦ by
        rw [Place.valuation_smul]; rfl
      have hmap_sub_x : translation E_L Q.val (genericX E_L) -
          algebraMap ℂ E_L.FunctionField (℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹)) =
          translation E_L Q.val (genericX E_L -
            algebraMap ℂ E_L.FunctionField (℘[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹))) := by
        rw [map_sub, AlgEquiv.commutes]
      have hmap_sub_y : translation E_L Q.val (genericY E_L) -
          algebraMap ℂ E_L.FunctionField (℘'[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) / 2) =
          translation E_L Q.val (genericY E_L -
            algebraMap ℂ E_L.FunctionField
              (℘'[L] (z + (k.val : ℂ) * (τ : ℂ)⁻¹) / 2)) := by
        rw [map_sub, AlgEquiv.commutes]
      rw [hxC, hyC, hmap_sub_x, hmap_sub_y, hval_rew, hval_rew, hplace, hPR,
        coe_pointEquivDegreeOnePlace_some]
      exact ⟨valuation_pointPlace_genericX_sub_lt_one E_L (L.equation_weierstrassP hzk_notL),
        valuation_pointPlace_genericY_sub_lt_one E_L (L.equation_weierstrassP hzk_notL)⟩
    constructor
    · rw [hx_sum z hz, veluX_def, Finset.sum_sub_distrib,
        (algebraMap ℂ E_L.FunctionField).map_sub, sub_sub_sub_cancel_right,
        map_sum, ← Finset.sum_sub_distrib]
      exact valuation_sum_lt_one w.valuation Finset.univ _ fun Q _ ↦ (htrans_lt Q).1
    · rw [hy_sum z hz, veluY_def, Finset.sum_sub_distrib,
        (algebraMap ℂ E_L.FunctionField).map_sub, sub_sub_sub_cancel_right,
        map_sum, ← Finset.sum_sub_distrib]
      exact valuation_sum_lt_one w.valuation Finset.univ _ fun Q _ ↦ (htrans_lt Q).2
  -- Deduce `veluCurve E_L Φ = L'.weierstrassCurve` by plugging in all `z ∉ L'.lattice`.
  let V : WeierstrassCurve ℂ := veluCurve E_L Φ
  have hV_eq_pt : ∀ z ∉ L'.lattice, V.toAffine.Equation (℘[L'] z) (℘'[L'] z / 2) := by
    intro z hz
    let w := (E_L.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val
    have hw_deg : w.degree = 1 := (E_L.pointEquivDegreeOnePlace (L.weierstrassPoint z)).property
    have hXY_ns :
        (V.baseChange E_L.FunctionField).toAffine.Nonsingular (veluX E_L Φ) (veluY E_L Φ) :=
      (equation_iff_nonsingular).mp (equation_veluX_veluY E_L Φ)
    have hred := reductionOfDegreeEqOne_some V.toAffine hw_deg hXY_ns (hval_velu z hz).1
      (hval_velu z hz).2
    have hns : ((V.toAffine)⁄ℂ).toAffine.Nonsingular (℘[L'] z) (℘'[L'] z / 2) := by
      have := hred
      rcases h :
          reductionOfDegreeEqOne V.toAffine hw_deg (.some (veluX E_L Φ) (veluY E_L Φ) hXY_ns)
        with _ | ⟨a, b, hab⟩
      · rw [h] at this; exact absurd this (Point.some_ne_zero _).symm
      · rw [h] at this
        obtain ⟨rfl, rfl⟩ := Point.some.inj this.symm
        exact hab
    exact ((V.toAffine.map_nonsingular (algebraMap ℂ ℂ).injective _ _).mp hns).1
  have hV_eq_L' : V = L'.weierstrassCurve := by
    have hdiff_eq : ∀ z ∉ L'.lattice,
        (V.a₁ * ℘[L'] z + V.a₃) * (℘'[L'] z / 2) =
          V.a₂ * (℘[L'] z) ^ 2 + (V.a₄ - L'.weierstrassCurve.a₄) * ℘[L'] z +
            (V.a₆ - L'.weierstrassCurve.a₆) := by
      intro z hz
      have h1 := (Affine.equation_iff ..).mp (hV_eq_pt z hz)
      have h2 := (Affine.equation_iff ..).mp (L'.equation_weierstrassP hz)
      simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
        PeriodPair.weierstrassCurve_a₃] at h2
      linear_combination h1 - h2
    have hquad : ∀ x : ℂ,
        V.a₂ * x ^ 2 + (V.a₄ - L'.weierstrassCurve.a₄) * x +
          (V.a₆ - L'.weierstrassCurve.a₆) = 0 := by
      intro x
      obtain ⟨z, hz, rfl⟩ := L'.exists_weierstrassP_eq x
      have hpos := hdiff_eq z hz
      have hneg := hdiff_eq (-z) (fun h ↦ hz (by simpa using neg_mem h))
      rw [L'.weierstrassP_neg, L'.derivWeierstrassP_neg] at hneg
      linear_combination -(hpos + hneg) / 2
    have ha₆ : V.a₆ = L'.weierstrassCurve.a₆ := by
      have := hquad 0; linear_combination this
    have ha₂ : V.a₂ = 0 := by
      have h1 := hquad 1; have h2 := hquad (-1); linear_combination (h1 + h2) / 2 - ha₆
    have ha₄ : V.a₄ = L'.weierstrassCurve.a₄ := by
      have h1 := hquad 1; have h2 := hquad (-1); linear_combination (h1 - h2) / 2
    have hlin : ∀ x : ℂ,
        x ^ 3 + L'.weierstrassCurve.a₄ * x + L'.weierstrassCurve.a₆ ≠ 0 →
        V.a₁ * x + V.a₃ = 0 := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := L'.exists_weierstrassP_eq x
      have h1 := hdiff_eq z hz
      rw [ha₂, ha₄, ha₆] at h1
      have hy0 : ℘'[L'] z / 2 ≠ 0 := by
        intro h0
        have heq := (Affine.equation_iff ..).mp (L'.equation_weierstrassP hz)
        simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
          PeriodPair.weierstrassCurve_a₃] at heq
        apply hx
        linear_combination -heq + (℘'[L'] z / 2) * h0
      exact (mul_eq_zero.mp (by linear_combination h1)).resolve_right hy0
    -- A cubic has at most 3 roots, so `V.a₁ * x + V.a₃ = 0` holds at two distinct points.
    let cub : ℂ[X] := X ^ 3 + C L'.weierstrassCurve.a₄ * X + C L'.weierstrassCurve.a₆
    have hcub_ne : cub ≠ 0 := by
      intro h0
      have := congrArg (fun p : ℂ[X] ↦ p.coeff 3) h0
      simp [cub] at this
    have hinf : ({x : ℂ | cub.eval x ≠ 0}).Infinite :=
      (Set.infinite_univ.sdiff (Polynomial.finite_setOfPred_isRoot hcub_ne)).mono fun x hx ↦
        (Set.mem_sdiff x).mp hx |>.2
    obtain ⟨x₁, hx₁⟩ := hinf.nonempty
    obtain ⟨x₂, hx₂, hne⟩ := (hinf.sdiff (Set.finite_singleton x₁)).nonempty
    have hlin₁ := hlin x₁ (by simpa [cub] using hx₁)
    have hlin₂ := hlin x₂ (by simpa [cub] using hx₂)
    have ha₁ : V.a₁ = 0 := by
      have : V.a₁ * (x₁ - x₂) = 0 := by linear_combination hlin₁ - hlin₂
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hne))
    have ha₃ : V.a₃ = 0 := by linear_combination hlin₁ - x₁ * ha₁
    exact WeierstrassCurve.ext (by simp [ha₁]) (by simp [ha₂]) (by simp [ha₃]) ha₄ ha₆
  -- Compose `veluIsogeny E_L Φ : E_L → V` with scaling `⟨uτ, 0, 0, 0⟩ : V → E_L`.
  have hC : (⟨uτ, 0, 0, 0⟩ : VariableChange ℂ) • V = L.weierstrassCurve := by
    rw [hV_eq_L', PeriodPair.weierstrassCurve_smul (L := L) (c := uτ⁻¹), ← mul_smul]
    have h1 : (⟨uτ, 0, 0, 0⟩ * ⟨uτ⁻¹, 0, 0, 0⟩ : VariableChange ℂ) = 1 := by
      apply VariableChange.ext
      · exact mul_inv_cancel uτ
      · simp [VariableChange.mul_def, VariableChange.one_def]
      · simp [VariableChange.mul_def, VariableChange.one_def]
      · simp [VariableChange.mul_def, VariableChange.one_def]
    rw [h1, one_smul]
  let ψ_velu : Isogeny E_L V.toAffine := veluIsogeny E_L Φ
  let ψ_scale : Isogeny V.toAffine E_L := variableChangeIsogeny ⟨uτ, 0, 0, 0⟩ hC
  let φ : Hom E_L E_L := Hom.ofIsogeny (ψ_scale.comp ψ_velu)
  have hφ_pt : ∀ z : ℂ,
      φ.pointMap (L.weierstrassPoint z) = L.weierstrassPoint ((τ : ℂ) * z) := by
    intro z
    by_cases hz : z ∈ L'.lattice
    · have hτz : (τ : ℂ) * z ∈ L.lattice := (hmem_L' z).mp hz
      rw [L.weierstrassPoint_of_mem hτz]
      have hker : (Hom.ofIsogeny ψ_velu).pointMap (L.weierstrassPoint z) = 0 := by
        rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero,
          ker_veluIsogeny]
        exact ⟨L.weierstrassPoint z, ⟨z, hz, L.weierstrassPointHom_apply z⟩, rfl⟩
      dsimp only [φ]
      rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hker, Hom.pointMap_zero]
    · have hz_notL : z ∉ L.lattice := fun h ↦ hz (hL_le_L' h)
      have hτz_notL : (τ : ℂ) * z ∉ L.lattice := fun h ↦ hz ((hmem_L' z).mpr h)
      have hnsV : V.toAffine.Nonsingular (℘[L'] z) (℘'[L'] z / 2) := by
        rw [hV_eq_L']; exact L'.nonsingular_weierstrassP hz
      have hvelu_pt : (Hom.ofIsogeny ψ_velu).pointMap (L.weierstrassPoint z) =
          .some (℘[L'] z) (℘'[L'] z / 2) hnsV := by
        rw [Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny]
        have htaut : ψ_velu.pullback.tautologicalPoint =
            .some (veluX E_L Φ) (veluY E_L Φ)
              ((equation_iff_nonsingular).mp (equation_veluX_veluY E_L Φ)) := by
          rw [Isogeny.tautologicalPoint_eq_map_genericPoint, genericPoint_eq_some,
            Point.map_some]
          simp only [ψ_velu, V, fieldPullback_veluIsogeny_genericX,
            fieldPullback_veluIsogeny_genericY]
        rw [htaut, Point.equivBaseChangeSelf_some, some_sub_baseChange_mem_polePoints_iff]
        exact hval_velu z hz
      have hx_scale : (uτ : ℂ)⁻¹ ^ 2 * ℘[L'] z = ℘[L] ((τ : ℂ) * z) := by
        have h1 := PeriodPair.weierstrassP_smul (L := L) (c := uτ⁻¹) ((τ : ℂ) * z)
        have h2 : (uτ⁻¹ : ℂˣ) * ((τ : ℂ) * z) = z := by
          simp [uτ, inv_mul_cancel_left₀ hτ_ne]
        rw [h2] at h1
        change (uτ : ℂ)⁻¹ ^ 2 * ℘[uτ⁻¹ • L] z = ℘[L] ((τ : ℂ) * z)
        rw [h1]; simp only [Units.val_inv_eq_inv_val]; field_simp [uτ.ne_zero]
      have hy_scale : (uτ : ℂ)⁻¹ ^ 3 * (℘'[L'] z / 2) = ℘'[L] ((τ : ℂ) * z) / 2 := by
        have h1 := PeriodPair.derivWeierstrassP_smul (L := L) (c := uτ⁻¹) ((τ : ℂ) * z)
        have h2 : (uτ⁻¹ : ℂˣ) * ((τ : ℂ) * z) = z := by
          simp [uτ, inv_mul_cancel_left₀ hτ_ne]
        rw [h2] at h1
        change (uτ : ℂ)⁻¹ ^ 3 * (℘'[uτ⁻¹ • L] z / 2) = ℘'[L] ((τ : ℂ) * z) / 2
        rw [h1]; simp only [Units.val_inv_eq_inv_val]; field_simp [uτ.ne_zero]
      dsimp only [φ]
      rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hvelu_pt,
        L.weierstrassPoint_of_notMem hτz_notL]
      have hnsL : E_L.Nonsingular ((uτ : ℂ)⁻¹ ^ 2 * ℘[L'] z)
          ((uτ : ℂ)⁻¹ ^ 3 * (℘'[L'] z / 2)) := by
        rw [hx_scale, hy_scale]; exact L.nonsingular_weierstrassP hτz_notL
      rw [pointMap_variableChangeIsogeny_scale uτ hC hnsV hnsL]
      simp only [hx_scale, hy_scale]
  refine ⟨L.weierstrassCurve, inferInstance, φ, ?_⟩
  let _ : Infinite E_L.Point := infinite_periodPair_point L
  apply Hom.ext_pointMap
  intro P
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  rw [Hom.add_pointMap, Hom.sub_pointMap, Hom.pow_pointMap, Hom.zsmul_pointMap, Hom.zsmul_pointMap,
    Hom.one_def, Hom.id_pointMap, Hom.zero_pointMap]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hφ_pt]
  rw [← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply,
    ← L.weierstrassPointHom_apply, ← map_zsmul, ← map_zsmul, ← map_sub, ← map_add,
    L.weierstrassPointHom_apply]
  have hzero : (τ : ℂ) * ((τ : ℂ) * z) - b • ((τ : ℂ) * z) + c • z = 0 := by
    rw [zsmul_eq_mul, zsmul_eq_mul]; linear_combination z * hτ_eq
  rw [hzero, L.weierstrassPoint_zero]

/-! ### Section 2: Lifting complex endomorphisms to multiplication on `ℂ` -/

/-- For any lattice `L`, `‖℘[L] u‖ → ∞` as `u → 0` (`u ≠ 0`). -/
private lemma tendsto_norm_weierstrassP_atTop (L : PeriodPair) :
    Tendsto (fun u : ℂ ↦ ‖℘[L] u‖) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun u : ℂ ↦ ‖(1 : ℂ) / u ^ 2‖) (𝓝[≠] 0) atTop := by
    have hsq : Tendsto (fun u : ℂ ↦ ‖u‖ ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_norm.tendsto (0 : ℂ)).pow 2).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact pow_pos (norm_pos_iff.mpr hu) 2
    exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero hsq).congr fun u ↦ by
      simp [norm_pow, one_div]
  have h2 : Tendsto (fun u : ℂ ↦ ‖L.weierstrassPExcept 0 u‖) (𝓝[≠] 0) (𝓝 0) := by
    have hc := (L.analyticAt_weierstrassPExcept 0).continuousAt.norm
    simpa [PeriodPair.weierstrassPExcept_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [h1.eventually (Filter.eventually_ge_atTop (B + 1)),
    h2.eventually (Metric.ball_mem_nhds 0 one_pos), self_mem_nhdsWithin] with u hu1 hu2 hu0
  have heq : ℘[L] u = 1 / u ^ 2 + L.weierstrassPExcept 0 u := by
    have hdef := L.weierstrassPExcept_def ⟨0, zero_mem _⟩ u
    simp only [sq, mul_zero, div_zero, sub_zero, zero_sub] at hdef
    linear_combination -hdef
  have hbd : ‖L.weierstrassPExcept 0 u‖ < 1 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hu2
  have htri := norm_sub_norm_le (1 / u ^ 2) (-L.weierstrassPExcept 0 u)
  rw [sub_neg_eq_add, norm_neg, ← heq] at htri
  linarith

private lemma tendsto_norm_eval_div_pow (P : ℂ[X]) :
    Tendsto (fun x : ℂ ↦ ‖P.eval x‖ / ‖x‖ ^ P.natDegree) (comap norm atTop)
      (𝓝 ‖P.leadingCoeff‖) := by
  have heq : ∀ᶠ x : ℂ in comap norm atTop,
      ‖P.eval x‖ / ‖x‖ ^ P.natDegree = ‖P.eval x / x ^ P.natDegree‖ := by
    filter_upwards [Filter.preimage_mem_comap (Filter.Ioi_mem_atTop (0 : ℝ))] with x _
    rw [norm_div, norm_pow]
  refine Filter.Tendsto.congr' (by filter_upwards [heq] with x hx using hx.symm) ?_
  have hsum : Tendsto (fun x : ℂ ↦ P.eval x / x ^ P.natDegree) (comap norm atTop)
      (𝓝 P.leadingCoeff) := by
    have hexp : ∀ᶠ x : ℂ in comap norm atTop,
        P.eval x / x ^ P.natDegree = P.leadingCoeff +
          ∑ i ∈ Finset.range P.natDegree, P.coeff i * (x⁻¹) ^ (P.natDegree - i) := by
      filter_upwards [Filter.preimage_mem_comap (Filter.Ioi_mem_atTop (0 : ℝ))] with x hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp hx
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, add_div,
        Polynomial.leadingCoeff, mul_div_cancel_right₀ _ (pow_ne_zero _ hx0), Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ P.natDegree := (Finset.mem_range.mp hi).le
      have hpow : x ^ i / x ^ P.natDegree = (x⁻¹) ^ (P.natDegree - i) := by
        rw [inv_pow, div_eq_iff (pow_ne_zero _ hx0), inv_mul_eq_div,
          eq_div_iff (pow_ne_zero _ hx0), ← pow_add, Nat.add_sub_of_le hle]
      rw [mul_div_assoc, hpow]
    refine Filter.Tendsto.congr' (by filter_upwards [hexp] with x hx using hx.symm) ?_
    have hinv : Tendsto (fun x : ℂ ↦ x⁻¹) (comap norm atTop) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h : Tendsto (fun x : ℂ ↦ ‖x‖⁻¹) (comap norm atTop) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_comap
      simpa [norm_inv] using h
    have hterms : ∀ s : Finset ℕ, (∀ i ∈ s, i < P.natDegree) →
        Tendsto (fun x : ℂ ↦ ∑ i ∈ s, P.coeff i * (x⁻¹) ^ (P.natDegree - i))
          (comap norm atTop) (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        have hlt : a < P.natDegree := hs a (Finset.mem_insert_self a s)
        have ha_t : Tendsto (fun x : ℂ ↦ P.coeff a * (x⁻¹) ^ (P.natDegree - a))
            (comap norm atTop) (𝓝 0) := by
          have h1 : Tendsto (fun x : ℂ ↦ (x⁻¹) ^ (P.natDegree - a))
              (comap norm atTop) (𝓝 0) := by
            simpa [zero_pow (Nat.sub_pos_of_lt hlt).ne'] using hinv.pow (P.natDegree - a)
          simpa using (tendsto_const_nhds (x := P.coeff a)).mul h1
        have hs_t := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        simpa [Finset.sum_insert ha] using ha_t.add hs_t
    simpa using tendsto_const_nhds.add (hterms (Finset.range P.natDegree) fun _ hi ↦
      Finset.mem_range.mp hi)
  exact hsum.norm

private lemma analyticAt_eval (P : ℂ[X]) (x : ℂ) : AnalyticAt ℂ (fun z ↦ P.eval z) x := by
  have heq : (fun z ↦ P.eval z) =
      fun z ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i := by
    ext z; exact Polynomial.eval_eq_sum_range (p := P) z
  rw [heq]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.pow i)

/-- For polynomials `P, Q ∈ ℂ[X]` with `natDegree Q < natDegree P` and `Q ≠ 0`,
`‖P.eval x / Q.eval x‖ → ∞` as `‖x‖ → ∞`. -/
private lemma tendsto_norm_eval_div_atTop {P Q : ℂ[X]} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree < P.natDegree) :
    Tendsto (fun x : ℂ ↦ ‖P.eval x / Q.eval x‖) (comap norm atTop) atTop := by
  have hP : P ≠ 0 := by intro h; simp [h] at hdeg
  have h1 := tendsto_norm_eval_div_pow P
  have h2 := tendsto_norm_eval_div_pow Q
  have hratio : Tendsto (fun x : ℂ ↦ (‖P.eval x‖ / ‖x‖ ^ P.natDegree) /
      (‖Q.eval x‖ / ‖x‖ ^ Q.natDegree)) (comap norm atTop)
      (𝓝 (‖P.leadingCoeff‖ / ‖Q.leadingCoeff‖)) :=
    h1.div h2 (norm_ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ))
  have hpos : 0 < ‖P.leadingCoeff‖ / ‖Q.leadingCoeff‖ :=
    div_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP))
      (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ))
  have hpow :
      Tendsto (fun x : ℂ ↦ ‖x‖ ^ (P.natDegree - Q.natDegree)) (comap norm atTop) atTop :=
    (tendsto_pow_atTop (Nat.sub_pos_of_lt hdeg).ne').comp tendsto_comap
  have hprod := Filter.Tendsto.pos_mul_atTop hpos hratio hpow
  refine hprod.congr' ?_
  filter_upwards [Filter.preimage_mem_comap (Filter.Ioi_mem_atTop (0 : ℝ))] with x hx
  rw [norm_div]
  have hx0 : ‖x‖ ≠ 0 := hx.ne'
  have hsub :
      ‖x‖ ^ P.natDegree = ‖x‖ ^ Q.natDegree * ‖x‖ ^ (P.natDegree - Q.natDegree) := by
    rw [← pow_add, Nat.add_sub_of_le hdeg.le]
  rw [hsub]
  field_simp [pow_ne_zero _ hx0]

/-- Every algebraic endomorphism of the complex elliptic curve `E_L` lifts to multiplication by a
complex scalar `λ : ℂ` on `ℂ`. -/
public theorem exists_mul_weierstrassPoint_eq (L : PeriodPair)
    (φ : Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine) :
    ∃ l : ℂ, ∀ z : ℂ, φ.pointMap (L.weierstrassPoint z) = L.weierstrassPoint (l * z) := by
  classical
  by_cases hφ0 : φ = 0
  · exact ⟨0, fun z ↦ by simp [hφ0, L.weierstrassPoint_zero]⟩
  obtain ⟨ψ, rfl⟩ := (φ.eq_zero_or_exists_ofIsogeny).resolve_left hφ0
  let E_L := L.weierstrassCurve.toAffine
  -- Pick `z₀` such that neither `P(z₀)` nor `φ(P(z₀))` is 2-torsion.
  have h2ne : (2 : ℤ) • Hom.id E_L ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : Hom E_L E_L ↦ f.pointMap (L.weierstrassPoint (L.ω₁ / 3))) h0
    rw [Hom.zsmul_pointMap, Hom.id_pointMap, Hom.zero_pointMap,
      ← L.weierstrassPointHom_apply, ← map_zsmul, L.weierstrassPointHom_apply,
      L.weierstrassPoint_eq_zero_iff] at h1
    have h23 : ((2 / 3 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert h1 using 1; rw [zsmul_eq_mul]; push_cast; ring
    have hmem := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 2 / 3) (β := 0)).mp h23
    norm_num at hmem
  have h2φ : (2 : ℤ) • Hom.ofIsogeny ψ ≠ 0 := by
    intro h0
    have hmul : ((2 : ℤ) • Hom.id E_L) * Hom.ofIsogeny ψ = 0 := by
      rw [Hom.mul_def, Hom.zsmul_comp, Hom.id_comp]; exact h0
    exact (mul_eq_zero.mp hmul).elim h2ne hφ0
  have hfin1 : {P : E_L.Point | ((2 : ℤ) • Hom.id E_L).pointMap P = 0}.Finite :=
    Hom.finite_setOf_pointMap_eq h2ne 0
  have hfin2 : {P : E_L.Point | ((2 : ℤ) • Hom.ofIsogeny ψ).pointMap P = 0}.Finite :=
    Hom.finite_setOf_pointMap_eq h2φ 0
  have hinfE : (Set.univ : Set E_L.Point).Infinite :=
    Set.infinite_univ_iff.mpr (infinite_periodPair_point L)
  obtain ⟨P₀, hP₀⟩ := (hinfE.sdiff (hfin1.union hfin2)).nonempty
  obtain ⟨z₀, hz₀_eq⟩ := L.weierstrassPoint_surjective P₀
  obtain ⟨w₀, hw₀_eq⟩ := L.weierstrassPoint_surjective ((Hom.ofIsogeny ψ).pointMap P₀)
  have h2P₀ : (2 : ℤ) • P₀ ≠ 0 := fun h ↦
    hP₀.2 (Or.inl (by rw [Set.mem_ofPred_eq, Hom.zsmul_pointMap, Hom.id_pointMap]; exact h))
  have h2Q₀ : (2 : ℤ) • (Hom.ofIsogeny ψ).pointMap P₀ ≠ 0 := fun h ↦
    hP₀.2 (Or.inr (by rw [Set.mem_ofPred_eq, Hom.zsmul_pointMap]; exact h))
  have hz₀_notL : z₀ ∉ L.lattice := fun h ↦
    h2P₀ (by rw [← hz₀_eq, L.weierstrassPoint_of_mem h, smul_zero])
  have hw₀_notL : w₀ ∉ L.lattice := fun h ↦
    h2Q₀ (by rw [← hw₀_eq, L.weierstrassPoint_of_mem h, smul_zero])
  have h2w₀_notL : 2 * w₀ ∉ L.lattice := by
    intro h
    apply h2Q₀
    rw [← hw₀_eq, ← L.weierstrassPointHom_apply, ← map_zsmul, L.weierstrassPointHom_apply,
      L.weierstrassPoint_eq_zero_iff]
    simpa [zsmul_eq_mul] using h
  have hderiv_w₀ : deriv ℘[L] w₀ ≠ 0 := by
    rw [(L.hasDerivAt_weierstrassP hw₀_notL).deriv]
    intro h0
    apply h2Q₀
    have hneg : -L.weierstrassPoint w₀ = L.weierstrassPoint w₀ := by
      rw [L.weierstrassPoint_of_notMem hw₀_notL, Point.neg_some]
      simp [WeierstrassCurve.Affine.negY, h0]
    rw [← hw₀_eq, two_zsmul]
    calc L.weierstrassPoint w₀ + L.weierstrassPoint w₀
        = L.weierstrassPoint w₀ + (-L.weierstrassPoint w₀) := by rw [hneg]
      _ = 0 := add_neg_cancel _
  -- Build a local analytic lift `h` near `z₀` via `xRatFunc` and the local inverse of `℘[L]`.
  let r := ψ.xRatFunc
  have hQ0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hQ_z₀ : r.denom.eval (℘[L] z₀) ≠ 0 := by
    intro h0
    have := (pointMap_ofIsogeny_some_eq_zero_iff (φ := ψ)
      (L.nonsingular_weierstrassP hz₀_notL)).mpr h0
    rw [← L.weierstrassPoint_of_notMem hz₀_notL, hz₀_eq] at this
    exact h2Q₀ (by rw [this, smul_zero])
  have hx_eq_w₀ : r.num.eval (℘[L] z₀) / r.denom.eval (℘[L] z₀) = ℘[L] w₀ := by
    have h1 := xCoord_pointMap_ofIsogeny_some (φ := ψ)
      (L.nonsingular_weierstrassP hz₀_notL) hQ_z₀
    rw [← L.weierstrassPoint_of_notMem hz₀_notL, hz₀_eq, ← hw₀_eq,
      L.weierstrassPoint_of_notMem hw₀_notL, Point.xCoord_some] at h1
    exact h1.symm
  have h℘_an : AnalyticAt ℂ ℘[L] w₀ := L.analyticOnNhd_weierstrassP w₀ hw₀_notL
  let g : ℂ → ℂ :=
    h℘_an.hasStrictDerivAt.localInverse ℘[L] (deriv ℘[L] w₀) w₀ hderiv_w₀
  have hg_an : AnalyticAt ℂ g (℘[L] w₀) := h℘_an.analyticAt_localInverse hderiv_w₀
  have hg_w₀ : g (℘[L] w₀) = w₀ := HasStrictFDerivAt.localInverse_apply_image ..
  have hg_right : ∀ᶠ y in 𝓝 (℘[L] w₀), ℘[L] (g y) = y :=
    HasStrictDerivAt.eventually_right_inverse ..
  let ratFun : ℂ → ℂ := fun z ↦ r.num.eval (℘[L] z) / r.denom.eval (℘[L] z)
  have hrat_an : AnalyticAt ℂ ratFun z₀ := by
    have h℘z : AnalyticAt ℂ ℘[L] z₀ := L.analyticOnNhd_weierstrassP z₀ hz₀_notL
    have hnum : AnalyticAt ℂ (fun z ↦ r.num.eval (℘[L] z)) z₀ :=
      (analyticAt_eval r.num (℘[L] z₀)).comp h℘z
    have hden : AnalyticAt ℂ (fun z ↦ r.denom.eval (℘[L] z)) z₀ :=
      (analyticAt_eval r.denom (℘[L] z₀)).comp h℘z
    exact hnum.div hden hQ_z₀
  let h : ℂ → ℂ := fun z ↦ g (ratFun z)
  let t : ℂ → ℂ := fun u ↦ h (z₀ + u) - w₀
  have hadd_an : AnalyticAt ℂ (fun u : ℂ ↦ z₀ + u) 0 :=
    (analyticAt_const (v := z₀)).add analyticAt_id
  have hadd_cont : ContinuousAt (fun u : ℂ ↦ z₀ + u) 0 := hadd_an.continuousAt
  have ht_an : AnalyticAt ℂ t 0 := by
    have hh : AnalyticAt ℂ h z₀ := by
      have : AnalyticAt ℂ g (ratFun z₀) := by
        rwa [show ratFun z₀ = ℘[L] w₀ from hx_eq_w₀]
      exact this.comp hrat_an
    have hh0 : AnalyticAt ℂ h (z₀ + (0 : ℂ)) := by rwa [add_zero]
    exact (hh0.comp hadd_an).sub analyticAt_const
  have ht_zero : t 0 = 0 := by simp [t, h, ratFun, hx_eq_w₀, hg_w₀]
  -- Show that for small `u`, `φ(P(z₀ + u)) = P(h(z₀ + u))` (the `+` sign, not `-`).
  have hrat_atTop : Tendsto (fun u : ℂ ↦ ‖ratFun u‖) (𝓝[≠] 0) atTop :=
    (tendsto_norm_eval_div_atTop hQ0 (natDegree_denom_lt_natDegree_num_xRatFunc ψ)).comp
      (tendsto_comap_iff.mpr (tendsto_norm_weierstrassP_atTop L))
  have hsub_c : ContinuousAt (fun u : ℂ ↦ -2 * w₀ - t u) 0 :=
    (continuousAt_const (y := -2 * w₀)).sub ht_an.continuousAt
  have hneg2w_notL : -2 * w₀ - t 0 ∉ L.lattice := by
    have h0 : -2 * w₀ - t 0 = -(2 * w₀) := by rw [ht_zero]; ring
    rw [h0]; exact fun hm ↦ h2w₀_notL (by simpa using neg_mem hm)
  have hneg2w_cont : ContinuousAt (fun u : ℂ ↦ ‖℘[L] (-2 * w₀ - t u)‖) 0 :=
    (ContinuousAt.comp (g := ℘[L]) (f := fun u : ℂ ↦ -2 * w₀ - t u)
      (L.analyticOnNhd_weierstrassP _ hneg2w_notL).continuousAt hsub_c).norm
  have hev_sign : ∀ᶠ u in 𝓝 (0 : ℂ),
      (Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint u) = L.weierstrassPoint (t u) := by
    have hev1 : ∀ᶠ u in 𝓝 (0 : ℂ), z₀ + u ∉ L.lattice :=
      hadd_cont.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hz₀_notL))
    have hev2 : ∀ᶠ u in 𝓝 (0 : ℂ), r.denom.eval (℘[L] (z₀ + u)) ≠ 0 := by
      have hc0 : ContinuousAt (fun z : ℂ ↦ r.denom.eval (℘[L] z)) (z₀ + (0 : ℂ)) := by
        rw [add_zero]
        exact r.denom.continuous.continuousAt.comp
          (L.analyticOnNhd_weierstrassP z₀ hz₀_notL).continuousAt
      have hc : ContinuousAt (fun u : ℂ ↦ r.denom.eval (℘[L] (z₀ + u))) 0 :=
        hc0.comp hadd_cont
      exact hc.eventually_ne (by simpa using hQ_z₀)
    have hev3 : ∀ᶠ u in 𝓝 (0 : ℂ), ℘[L] (h (z₀ + u)) = ratFun (z₀ + u) := by
      have hc0 : ContinuousAt ratFun (z₀ + (0 : ℂ)) := by
        rw [add_zero]; exact hrat_an.continuousAt
      have hc : ContinuousAt (fun u : ℂ ↦ ratFun (z₀ + u)) 0 := hc0.comp hadd_cont
      exact hc.tendsto.eventually (by simpa [ratFun, hx_eq_w₀] using hg_right)
    have hev4 : ∀ᶠ u in 𝓝 (0 : ℂ), h (z₀ + u) ∉ L.lattice := by
      have htw_c : ContinuousAt (fun u : ℂ ↦ t u + w₀) 0 :=
        ht_an.continuousAt.add (continuousAt_const (y := w₀))
      have hmem : t 0 + w₀ ∉ L.lattice := by simpa [ht_zero] using hw₀_notL
      exact (htw_c.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hmem)).mono
        fun u hu ↦ by simpa [t] using hu
    have hev5 : ∀ᶠ u in 𝓝 (0 : ℂ), -2 * w₀ - t u ∉ L.lattice :=
      hsub_c.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hneg2w_notL)
    have hev6 :
        ∀ᶠ u in 𝓝 (0 : ℂ), ‖℘[L] (-2 * w₀ - t u)‖ < ‖℘[L] (-2 * w₀)‖ + 1 :=
      hneg2w_cont.eventually (Iio_mem_nhds (by simp [ht_zero]))
    have hev7 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ‖℘[L] (-2 * w₀)‖ + 1 < ‖ratFun u‖ :=
      hrat_atTop.eventually (Filter.eventually_gt_atTop _)
    have hev8 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ L.lattice := L.eventually_notMem_lattice 0
    have hev9 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), r.denom.eval (℘[L] u) ≠ 0 := by
      have hroots : ({x : ℂ | r.denom.IsRoot x}).Finite :=
        Polynomial.finite_setOfPred_isRoot hQ0
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x : ℂ, r.denom.eval x = 0 → ‖x‖ ≤ M := by
        obtain ⟨s, hs⟩ := hroots.exists_finset_coe
        refine ⟨∑ x ∈ s, ‖x‖, fun x hx ↦ ?_⟩
        have hxs : x ∈ s := by rw [← Finset.mem_coe, hs]; exact hx
        exact Finset.single_le_sum (fun y _ ↦ norm_nonneg y) hxs
      filter_upwards [(tendsto_norm_weierstrassP_atTop L).eventually
        (Filter.eventually_gt_atTop M)] with u hu h0
      exact (hM _ h0).not_gt hu
    have hev_punct : ∀ᶠ u in 𝓝[≠] (0 : ℂ),
        (Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint u) = L.weierstrassPoint (t u) := by
      filter_upwards [nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2, nhdsWithin_le_nhds hev3,
        nhdsWithin_le_nhds hev4, nhdsWithin_le_nhds hev5, nhdsWithin_le_nhds hev6,
        hev7, hev8, hev9] with u h1 h2 h3 h4 h5 h6 h7 h8 h9
      have hx_eq : Point.xCoord ((Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint (z₀ + u))) =
          Point.xCoord (L.weierstrassPoint (h (z₀ + u))) := by
        rw [L.weierstrassPoint_of_notMem h1,
          xCoord_pointMap_ofIsogeny_some (L.nonsingular_weierstrassP h1) h2,
          L.weierstrassPoint_of_notMem h4, Point.xCoord_some]
        exact h3.symm
      have hne1 : (Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint (z₀ + u)) ≠ 0 := by
        rw [L.weierstrassPoint_of_notMem h1]
        exact (pointMap_ofIsogeny_some_eq_zero_iff (L.nonsingular_weierstrassP h1)).not.mpr h2
      have hne2 : L.weierstrassPoint (h (z₀ + u)) ≠ 0 :=
        L.weierstrassPoint_eq_zero_iff.not.mpr h4
      rcases (Point.xCoord_eq_xCoord_iff hne1 hne2).mp hx_eq with hpos | hneg
      · have hdiff : (Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint u) =
            (Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint (z₀ + u)) -
              (Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint z₀) := by
          rw [L.weierstrassPoint_add, Hom.pointMap_add, add_sub_cancel_left]
        rw [hdiff, hpos, hz₀_eq, ← hw₀_eq, sub_eq_add_neg, ← L.weierstrassPoint_neg,
          ← L.weierstrassPoint_add]
        congr 1
      · exfalso
        have hdiff : (Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint u) =
            L.weierstrassPoint (-2 * w₀ - t u) := by
          rw [show u = (z₀ + u) + (-z₀) by ring, L.weierstrassPoint_add, L.weierstrassPoint_neg,
            Hom.pointMap_add, Hom.pointMap_neg, hneg, hz₀_eq, ← hw₀_eq,
            ← L.weierstrassPoint_neg, ← L.weierstrassPoint_neg, ← L.weierstrassPoint_add]
          congr 1; simp [t]; ring
        have hxu :
            Point.xCoord ((Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint u)) = ratFun u := by
          rw [L.weierstrassPoint_of_notMem h8,
            xCoord_pointMap_ofIsogeny_some (L.nonsingular_weierstrassP h8) h9]
        rw [hdiff, L.weierstrassPoint_of_notMem h5, Point.xCoord_some] at hxu
        rw [hxu] at h6
        linarith
    rw [eventually_nhdsWithin_iff] at hev_punct
    filter_upwards [hev_punct] with u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [ht_zero, L.weierstrassPoint_zero]
    · exact hu hu0
  -- On a small ball around `0`, `t` is additive and analytic, hence `t(u) = l * u`.
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_sign
  have h0_iso : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ L.lattice → w = 0 := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with w hw hmem
    by_contra hne
    exact hw ⟨hmem, hne⟩
  obtain ⟨ε, hε_pos, hε_lat⟩ := Metric.eventually_nhds_iff.mp h0_iso
  have ht_cont : ContinuousAt t 0 := ht_an.continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp ht_cont (ε / 3) (by positivity)
  obtain ⟨r₂, hr₂_pos, hr₂_diff⟩ :=
    Metric.eventually_nhds_iff.mp ht_an.eventually_analyticAt
  set ρ : ℝ := min (δ / 2) (min (r₁ / 2) r₂)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) hr₂_pos)
  have ht_add : ∀ u v : ℂ, ‖u‖ < ρ → ‖v‖ < ρ → t (u + v) = t u + t v := by
    intro u v hu hv
    have huδ : dist u 0 < δ := by
      rw [dist_zero_right]; linarith [min_le_left (δ / 2) (min (r₁ / 2) r₂)]
    have hvδ : dist v 0 < δ := by
      rw [dist_zero_right]; linarith [min_le_left (δ / 2) (min (r₁ / 2) r₂)]
    have huvδ : dist (u + v) 0 < δ := by
      rw [dist_zero_right]
      calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
        _ < ρ + ρ := add_lt_add hu hv
        _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = δ := by ring
    have hlat : t (u + v) - t u - t v ∈ L.lattice := by
      rw [← L.weierstrassPoint_eq_zero_iff]
      have h1 : t (u + v) - t u - t v = t (u + v) + (-(t u) + -(t v)) := by ring
      rw [h1, L.weierstrassPoint_add, L.weierstrassPoint_add, L.weierstrassPoint_neg,
        L.weierstrassPoint_neg, ← hδ_ball huvδ, ← hδ_ball huδ, ← hδ_ball hvδ,
        L.weierstrassPoint_add, Hom.pointMap_add]
      abel
    have hnorm : dist (t (u + v) - t u - t v) 0 < ε := by
      rw [dist_zero_right]
      have h1 : ‖t u‖ < ε / 3 := by
        simpa [dist_zero_right, ht_zero] using hr₁ (by
          rw [dist_zero_right]
          exact hu.trans_le ((min_le_right _ _).trans (min_le_left _ _)) |>.trans (by linarith))
      have h2 : ‖t v‖ < ε / 3 := by
        simpa [dist_zero_right, ht_zero] using hr₁ (by
          rw [dist_zero_right]
          exact hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)) |>.trans (by linarith))
      have h3 : ‖t (u + v)‖ < ε / 3 := by
        simpa [dist_zero_right, ht_zero] using hr₁ (by
          rw [dist_zero_right]
          calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
            _ < ρ + ρ := add_lt_add hu hv
            _ ≤ r₁ / 2 + r₁ / 2 := add_le_add ((min_le_right _ _).trans (min_le_left _ _))
                ((min_le_right _ _).trans (min_le_left _ _))
            _ = r₁ := by ring)
      calc ‖t (u + v) - t u - t v‖
          ≤ ‖t (u + v) - t u‖ + ‖t v‖ := norm_sub_le _ _
        _ ≤ ‖t (u + v)‖ + ‖t u‖ + ‖t v‖ := by linarith [norm_sub_le (t (u + v)) (t u)]
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    exact sub_eq_zero.mp (by rw [← sub_sub]; exact hε_lat hnorm hlat)
  let l : ℂ := deriv t 0
  have ht_lin : ∀ u ∈ Metric.ball (0 : ℂ) ρ, t u = l * u := by
    have hdiff_on :
        DifferentiableOn ℂ (fun u ↦ t u - l * u) (Metric.ball 0 ρ) := fun u hu ↦ by
      have hu2 : dist u 0 < r₂ := by
        rw [Metric.mem_ball] at hu
        exact hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact ((hr₂_diff hu2).differentiableAt.sub
        (differentiableAt_id.const_mul l)).differentiableWithinAt
    have hderiv_zero : ∀ u ∈ Metric.ball (0 : ℂ) ρ, deriv (fun v ↦ t v - l * v) u = 0 := by
      intro u hu
      have hu_norm : ‖u‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have heq_t : t =ᶠ[𝓝 u] fun v ↦ t u + t (v - u) := by
        filter_upwards [Metric.ball_mem_nhds u hρ_pos] with v hv
        have hvu : ‖v - u‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hv
        have := ht_add u (v - u) hu_norm hvu
        simpa [add_sub_cancel] using this
      have hd_t : HasDerivAt t l u := by
        have h0 : HasDerivAt (fun v ↦ t u + t (v - u)) l u := by
          have hsub : HasDerivAt (fun v : ℂ ↦ v - u) 1 u := (hasDerivAt_id u).sub_const u
          have ht0 : HasDerivAt t l ((fun v : ℂ ↦ v - u) u) := by
            simpa only [sub_self] using ht_an.differentiableAt.hasDerivAt
          have hcomp : HasDerivAt (fun v : ℂ ↦ t (v - u)) (l * 1) u :=
            HasDerivAt.comp (h₂ := t) (h := fun v : ℂ ↦ v - u) u ht0 hsub
          simpa [mul_one] using hcomp.const_add (t u)
        exact h0.congr_of_eventuallyEq heq_t
      have hd_sub : HasDerivAt (fun v ↦ t v - l * v) 0 u := by
        have hlin : HasDerivAt (fun v : ℂ ↦ l * v) l u := by
          simpa [mul_one] using (hasDerivAt_id u).const_mul l
        simpa [sub_self] using hd_t.fun_sub hlin
      exact hd_sub.deriv
    intro u hu
    have hconst := (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 ρ).isPreconnected
      hdiff_on hderiv_zero) hu (Metric.mem_ball_self hρ_pos)
    simp only [ht_zero, mul_zero, sub_zero] at hconst
    exact sub_eq_zero.mp hconst
  refine ⟨l, fun z ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ / ρ)
  have hN_pos : 0 < N + 1 := Nat.succ_pos N
  have hu_norm : ‖z / ((N + 1 : ℕ) : ℂ)‖ < ρ := by
    rw [norm_div, Complex.norm_natCast]
    have hpos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hpos]
    have h1 : ‖z‖ / ρ < (N + 1 : ℕ) := by push_cast; linarith
    have := (div_lt_iff₀ hρ_pos).mp h1
    linarith
  have hu_ball : z / ((N + 1 : ℕ) : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    simpa [Metric.mem_ball, dist_zero_right] using hu_norm
  have hu_δ : dist (z / ((N + 1 : ℕ) : ℂ)) 0 < δ := by
    rw [dist_zero_right]
    linarith [min_le_left (δ / 2) (min (r₁ / 2) r₂)]
  have h1 := hδ_ball hu_δ
  rw [ht_lin _ hu_ball] at h1
  have hz_eq : z = ((N + 1 : ℕ) : ℂ) * (z / ((N + 1 : ℕ) : ℂ)) := by
    have : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    field_simp
  calc (Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint z)
      = (Hom.ofIsogeny ψ).pointMap
          ((N + 1) • L.weierstrassPoint (z / ((N + 1 : ℕ) : ℂ))) := by
        congr 1
        rw [← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply, ← map_nsmul,
          nsmul_eq_mul, ← hz_eq]
    _ = (N + 1) • (Hom.ofIsogeny ψ).pointMap (L.weierstrassPoint (z / ((N + 1 : ℕ) : ℂ))) :=
        Hom.pointMap_nsmul _ _ _
    _ = (N + 1) • L.weierstrassPoint (l * (z / ((N + 1 : ℕ) : ℂ))) := by rw [h1]
    _ = L.weierstrassPoint (l * z) := by
        rw [← L.weierstrassPointHom_apply, ← map_nsmul, L.weierstrassPointHom_apply,
          nsmul_eq_mul]
        congr 1; rw [mul_left_comm, ← hz_eq]

end TauCeti.ComplexTorus

end
