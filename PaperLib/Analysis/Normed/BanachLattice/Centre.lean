module

public import PaperLib.Algebra.VectorLattice.KreinKakutani
public import PaperLib.Algebra.VectorLattice.Subspace
public import PaperLib.Analysis.Normed.BanachLattice.Complex
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# The Centre of a Complex Banach Lattice

This module develops the theory of the centre $\mathcal{Z}(E)$ of a complex Banach lattice `E`,
defined as the complex subalgebra of bounded `ℂ`-linear operators `T : E →L[ℂ] E` dominated in
modulus by a scalar multiple of the modulus map: $|Tz| \le \lambda |z|$ for all $z \in E$.

1. **Definition and algebraic structure**: `ComplexBanachLattice.IsCentralOperator`,
   `ComplexBanachLattice.Centre` as a `Subalgebra ℂ (E →L[ℂ] E)`, and the real/imaginary operator
   decomposition `ComplexBanachLattice.realPartOp`, `ComplexBanachLattice.imagPartOp` on
   `RealPart E`.
2. **Commutativity, sharp norm bound, completeness, and $C^*$ power norm law**: via the
   Krein–Kakutani spectral representation on principal order ideals of `RealPart E`, we prove
   commutativity (`ComplexBanachLattice.Centre.instNormedCommRing`), the sharp modulus bound
   `modulus (T z) ≤ ‖T‖ • modulus z` (`ComplexBanachLattice.modulus_apply_le_opNorm_smul`),
   norm-closedness (`ComplexBanachLattice.isClosed_centre`) and completeness
   (`ComplexBanachLattice.Centre.instCompleteSpace`), and the power norm identity
   `‖T ^ n‖ = ‖T‖ ^ n` (`ComplexBanachLattice.norm_pow_centre`).
3. **Exponential scaling and inverse-closedness**: `ComplexBanachLattice.exp_mem_centre`,
   `ComplexBanachLattice.Centre.exp_coe`, the exponential scaling law
   `‖exp (t • T)‖ = ‖exp (t₀ • T)‖ ^ (t / t₀)` (`ComplexBanachLattice.norm_exp_smul_eq_rpow`),
   and inverse-closedness (`ComplexBanachLattice.inv_mem_centre_of_isUnit`,
   `ComplexBanachLattice.isUnit_coe_centre_iff`, `ComplexBanachLattice.spectrum_coe_centre`).

## Main declarations

- `ComplexBanachLattice.IsCentralOperator`, `ComplexBanachLattice.Centre`,
  `ComplexBanachLattice.mem_centre_iff`, `ComplexBanachLattice.realPartOp`,
  `ComplexBanachLattice.imagPartOp`
- `ComplexBanachLattice.Centre.instNormedCommRing`,
  `ComplexBanachLattice.modulus_apply_le_opNorm_smul`,
  `ComplexBanachLattice.isCentralOperator_iff_opNorm_bound`,
  `ComplexBanachLattice.opNorm_eq_sInf_centralBound`,
  `ComplexBanachLattice.isClosed_centre`, `ComplexBanachLattice.Centre.instCompleteSpace`,
  `ComplexBanachLattice.norm_pow_centre`
- `ComplexBanachLattice.exp_mem_centre`, `ComplexBanachLattice.Centre.exp_coe`,
  `ComplexBanachLattice.norm_exp_smul_eq_rpow`,
  `ComplexBanachLattice.norm_exp_smul_le_max_one_rpow`,
  `ComplexBanachLattice.inv_mem_centre_of_isUnit`,
  `ComplexBanachLattice.isUnit_coe_centre_iff`,
  `ComplexBanachLattice.spectrum_coe_centre`

## References

* Tobi David Olabiyi, *Multiplication Operator Semigroups on Banach lattice valued continuous
  function spaces*, arXiv:2510.03607 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ComplexOrder

universe u

namespace ComplexBanachLattice

/-! ### Central Operators and the Complex Centre Subalgebra -/

section Definition

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- A bounded `ℂ`-linear operator `T : E →L[ℂ] E` is central if its lattice modulus action is
dominated pointwise by a nonnegative scalar multiple of the modulus map. -/
@[expose]
def IsCentralOperator (T : E →L[ℂ] E) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ z : E, modulus (T z) ≤ c • modulus z

lemma isCentralOperator_def (T : E →L[ℂ] E) :
    IsCentralOperator T ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ z : E, modulus (T z) ≤ c • modulus z :=
  Iff.rfl

/-- Centrality is equivalently witnessed by a strictly positive dominating scalar `c > 0`. -/
theorem isCentralOperator_iff_exists_pos {T : E →L[ℂ] E} :
    IsCentralOperator T ↔ ∃ c : ℝ, 0 < c ∧ ∀ z : E, modulus (T z) ≤ c • modulus z := by
  refine ⟨fun ⟨c, hc, hle⟩ ↦ ⟨max c 1, lt_of_lt_of_le zero_lt_one (le_max_right c 1), fun z ↦
    (hle z).trans (smul_le_smul_of_nonneg_right (le_max_left c 1) (modulus_nonneg z))⟩,
    fun ⟨c, hc, hle⟩ ↦ ⟨c, hc.le, hle⟩⟩

/-- The zero operator is central. -/
theorem isCentralOperator_zero : IsCentralOperator (0 : E →L[ℂ] E) :=
  ⟨0, le_rfl, fun z ↦ by simp⟩

/-- The identity operator is central. -/
theorem isCentralOperator_one : IsCentralOperator (1 : E →L[ℂ] E) :=
  ⟨1, zero_le_one, fun z ↦ by simp⟩

/-- Scalar multiples of central operators are central. -/
theorem isCentralOperator_smul (a : ℂ) {T : E →L[ℂ] E} (hT : IsCentralOperator T) :
    IsCentralOperator (a • T) := by
  obtain ⟨c, hc, hle⟩ := hT
  refine ⟨‖a‖ * c, mul_nonneg (norm_nonneg a) hc, fun z ↦ ?_⟩
  calc modulus ((a • T) z) = modulus (a • T z) := rfl
    _ = ‖a‖ • modulus (T z) := modulus_smul a (T z)
    _ ≤ ‖a‖ • (c • modulus z) := smul_le_smul_of_nonneg_left (hle z) (norm_nonneg a)
    _ = (‖a‖ * c) • modulus z := by rw [smul_smul]

/-- Complex scalar multiples of the identity operator are central. -/
theorem isCentralOperator_algebraMap (a : ℂ) :
    IsCentralOperator (algebraMap ℂ (E →L[ℂ] E) a) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using isCentralOperator_smul a isCentralOperator_one

/-- Sums of central operators are central. -/
theorem isCentralOperator_add {S T : E →L[ℂ] E}
    (hS : IsCentralOperator S) (hT : IsCentralOperator T) :
    IsCentralOperator (S + T) := by
  obtain ⟨c₁, hc₁, hS⟩ := hS
  obtain ⟨c₂, hc₂, hT⟩ := hT
  refine ⟨c₁ + c₂, add_nonneg hc₁ hc₂, fun z ↦ ?_⟩
  calc modulus ((S + T) z) = modulus (S z + T z) := rfl
    _ ≤ modulus (S z) + modulus (T z) := modulus_add_le (S z) (T z)
    _ ≤ c₁ • modulus z + c₂ • modulus z := add_le_add (hS z) (hT z)
    _ = (c₁ + c₂) • modulus z := by rw [add_smul]

/-- Negations of central operators are central. -/
theorem isCentralOperator_neg {T : E →L[ℂ] E} (hT : IsCentralOperator T) :
    IsCentralOperator (-T) := by
  obtain ⟨c, hc, hle⟩ := hT
  exact ⟨c, hc, fun z ↦ by simpa only [neg_apply, modulus_neg] using hle z⟩

/-- Differences of central operators are central. -/
theorem isCentralOperator_sub {S T : E →L[ℂ] E}
    (hS : IsCentralOperator S) (hT : IsCentralOperator T) :
    IsCentralOperator (S - T) := by
  simpa only [sub_eq_add_neg] using isCentralOperator_add hS (isCentralOperator_neg hT)

/-- Compositions (products) of central operators are central. -/
theorem isCentralOperator_comp {S T : E →L[ℂ] E}
    (hS : IsCentralOperator S) (hT : IsCentralOperator T) :
    IsCentralOperator (S * T) := by
  obtain ⟨c₁, hc₁, hS⟩ := hS
  obtain ⟨c₂, hc₂, hT⟩ := hT
  refine ⟨c₁ * c₂, mul_nonneg hc₁ hc₂, fun z ↦ ?_⟩
  calc modulus ((S * T) z) = modulus (S (T z)) := rfl
    _ ≤ c₁ • modulus (T z) := hS (T z)
    _ ≤ c₁ • (c₂ • modulus z) := smul_le_smul_of_nonneg_left (hT z) hc₁
    _ = (c₁ * c₂) • modulus z := by rw [smul_smul]

end Definition

/-- The **centre** $\mathcal{Z}(E)$ of a complex Banach lattice `E`, bundled as a unital complex
subalgebra of `E →L[ℂ] E`. -/
@[expose]
def Centre (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E] :
    Subalgebra ℂ (E →L[ℂ] E) where
  carrier := {T : E →L[ℂ] E | IsCentralOperator T}
  mul_mem' hS hT := isCentralOperator_comp hS hT
  one_mem' := isCentralOperator_one
  add_mem' hS hT := isCentralOperator_add hS hT
  zero_mem' := isCentralOperator_zero
  algebraMap_mem' := isCentralOperator_algebraMap

section CentreSection

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Membership characterization for `ComplexBanachLattice.Centre E`. -/
@[simp, grind =]
theorem mem_centre_iff {T : E →L[ℂ] E} : T ∈ Centre E ↔ IsCentralOperator T :=
  Iff.rfl

namespace Centre

/-- Two elements of `Centre E` are equal iff they agree on every vector in `E`. -/
@[ext]
theorem ext {S T : Centre E} (h : ∀ z : E, (S : E →L[ℂ] E) z = (T : E →L[ℂ] E) z) : S = T :=
  Subtype.ext (ContinuousLinearMap.ext h)

@[simp, grind =]
theorem coe_zero : ((0 : Centre E) : E →L[ℂ] E) = 0 := rfl

@[simp, grind =]
theorem coe_one : ((1 : Centre E) : E →L[ℂ] E) = 1 := rfl

@[simp, grind =]
theorem coe_add (S T : Centre E) : ((S + T : Centre E) : E →L[ℂ] E) = S + T := rfl

@[simp, grind =]
theorem coe_neg (T : Centre E) : ((-T : Centre E) : E →L[ℂ] E) = -T := rfl

@[simp, grind =]
theorem coe_sub (S T : Centre E) : ((S - T : Centre E) : E →L[ℂ] E) = S - T := rfl

@[simp, grind =]
theorem coe_mul (S T : Centre E) : ((S * T : Centre E) : E →L[ℂ] E) = (S : E →L[ℂ] E) * T := rfl

@[simp, grind =]
theorem coe_smul (c : ℂ) (T : Centre E) :
    ((c • T : Centre E) : E →L[ℂ] E) = c • (T : E →L[ℂ] E) := rfl

@[simp, grind =]
theorem coe_pow (T : Centre E) (n : ℕ) :
    ((T ^ n : Centre E) : E →L[ℂ] E) = (T : E →L[ℂ] E) ^ n := rfl

@[simp, grind =]
theorem coe_algebraMap (c : ℂ) :
    ((algebraMap ℂ (Centre E) c : Centre E) : E →L[ℂ] E) = algebraMap ℂ (E →L[ℂ] E) c := rfl

/-- The norm on `Centre E` coincides with the operator norm in `E →L[ℂ] E`. -/
theorem norm_def (T : Centre E) : ‖T‖ = ‖(T : E →L[ℂ] E)‖ := rfl

end Centre

/-! ### Real and Imaginary Operator Splitting -/

/-- The real-part operator $T_{\mathrm{Re}}(x) := \mathrm{Re}(T \iota(x))$ on `RealPart E`
induced by a bounded `ℂ`-linear operator `T : E →L[ℂ] E`. -/
@[expose]
noncomputable def realPartOp (T : E →L[ℂ] E) : RealPart E →L[ℝ] RealPart E :=
  re.comp ((T.restrictScalars ℝ).comp ofReal.toContinuousLinearMap)

/-- The imaginary-part operator $T_{\mathrm{Im}}(x) := \mathrm{Im}(T \iota(x))$ on `RealPart E`
induced by a bounded `ℂ`-linear operator `T : E →L[ℂ] E`. -/
@[expose]
noncomputable def imagPartOp (T : E →L[ℂ] E) : RealPart E →L[ℝ] RealPart E :=
  (imCLM E).comp ((T.restrictScalars ℝ).comp ofReal.toContinuousLinearMap)

@[simp, grind =]
theorem realPartOp_apply (T : E →L[ℂ] E) (x : RealPart E) :
    realPartOp T x = re (T (ofReal x)) := rfl

@[simp, grind =]
theorem imagPartOp_apply (T : E →L[ℂ] E) (x : RealPart E) :
    imagPartOp T x = im (T (ofReal x)) := rfl

/-- Real-part splitting of `T z` in terms of `realPartOp T` and `imagPartOp T`. -/
theorem re_apply_centre (T : E →L[ℂ] E) (z : E) :
    re (T z) = realPartOp T (re z) - imagPartOp T (im z) := by
  conv_lhs => rw [← ofReal_re_add_I_smul_im z]
  rw [map_add, map_smul, map_add, re_I_smul, sub_eq_add_neg]
  rfl

/-- Imaginary-part splitting of `T z` in terms of `realPartOp T` and `imagPartOp T`. -/
theorem im_apply_centre (T : E →L[ℂ] E) (z : E) :
    im (T z) = imagPartOp T (re z) + realPartOp T (im z) := by
  conv_lhs => rw [← ofReal_re_add_I_smul_im z]
  rw [map_add, map_smul, im_add, im_I_smul]
  rfl

theorem realPartOp_comp (S T : E →L[ℂ] E) (x : RealPart E) :
    realPartOp (S * T) x = realPartOp S (realPartOp T x) - imagPartOp S (imagPartOp T x) := by
  change re (S (T (ofReal x))) = _
  exact re_apply_centre S (T (ofReal x))

theorem imagPartOp_comp (S T : E →L[ℂ] E) (x : RealPart E) :
    imagPartOp (S * T) x = imagPartOp S (realPartOp T x) + realPartOp S (imagPartOp T x) := by
  change im (S (T (ofReal x))) = _
  exact im_apply_centre S (T (ofReal x))

end CentreSection

/-! ### Real-Central Ideal Representation and Spectral Calculus -/

section KreinKakutaniBridge

private def IsRealCentral {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [Lattice R]
    (A : R →L[ℝ] R) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x : R, |A x| ≤ c • |x|

private lemma isRealCentral_realPartOp {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] {T : E →L[ℂ] E} (hT : IsCentralOperator T) :
    IsRealCentral (realPartOp T) := by
  obtain ⟨c, hc, hle⟩ := hT
  refine ⟨c, hc, fun x ↦ ?_⟩
  calc |realPartOp T x| = |re (T (ofReal x))| := rfl
    _ ≤ modulus (T (ofReal x)) := abs_re_le_modulus _
    _ ≤ c • modulus (ofReal x : E) := hle (ofReal x)
    _ = c • |x| := by rw [modulus_ofReal]

private lemma isRealCentral_imagPartOp {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] {T : E →L[ℂ] E} (hT : IsCentralOperator T) :
    IsRealCentral (imagPartOp T) := by
  obtain ⟨c, hc, hle⟩ := hT
  refine ⟨c, hc, fun x ↦ ?_⟩
  calc |imagPartOp T x| = |im (T (ofReal x))| := rfl
    _ ≤ modulus (T (ofReal x)) := abs_im_le_modulus _
    _ ≤ c • modulus (ofReal x : E) := hle (ofReal x)
    _ = c • |x| := by rw [modulus_ofReal]

private lemma isRealCentral_mem_principalOrderIdeal {R : Type*} [NormedAddCommGroup R]
    [NormedSpace ℝ R] [Lattice R] [IsOrderedAddMonoid R] [PosSMulMono ℝ R]
    {A : R →L[ℝ] R} (hA : IsRealCentral A) {u x : R} (hu : 0 ≤ u)
    (hx : x ∈ VectorLattice.principalOrderIdeal u) :
    A x ∈ VectorLattice.principalOrderIdeal u := by
  obtain ⟨c, hc, hAc⟩ := hA
  obtain ⟨r, hr, hxr⟩ := (VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu).mp hx
  rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu]
  refine ⟨c * r, mul_nonneg hc hr, (hAc x).trans ?_⟩
  rw [mul_smul]
  exact smul_le_smul_of_nonneg_left hxr hc

private lemma orderUnitSpectrum_apply_isRealCentral {R : Type*} [NormedAddCommGroup R]
    [NormedSpace ℝ R] [Lattice R] [IsOrderedAddMonoid R] [PosSMulMono ℝ R]
    {A : R →L[ℝ] R} (hA : IsRealCentral A) {u : R} (hu0 : 0 ≤ u)
    (hu : Order.IsStrongOrderUnit (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ :
      VectorLattice.principalOrderIdeal u))
    (φ : VectorLattice.OrderUnitSpectrum hu) (x : VectorLattice.principalOrderIdeal u) :
    φ ⟨A x, isRealCentral_mem_principalOrderIdeal hA hu0 x.property⟩ =
      φ ⟨A u, isRealCentral_mem_principalOrderIdeal hA hu0
        (VectorLattice.mem_principalOrderIdeal_self u)⟩ * φ x := by
  have ⟨c, _, hAc⟩ := hA
  let uI : VectorLattice.principalOrderIdeal u := ⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩
  let y : VectorLattice.principalOrderIdeal u := x - φ x • uI
  have hφy : φ y = 0 := by
    dsimp [y]
    rw [φ.map_sub, φ.map_smul, φ.map_unit, mul_one, sub_self]
  have hAy_mem : A y ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal hA hu0 y.property
  let Ay : VectorLattice.principalOrderIdeal u := ⟨A y, hAy_mem⟩
  have hle : |Ay| ≤ c • |y| := by
    rw [← Subtype.coe_le_coe]
    simpa [Ay, VectorLattice.RieszSubspace.coe_abs, VectorLattice.RieszSubspace.coe_smul] using
      hAc (y : R)
  have hφ_abs : |φ Ay| ≤ 0 := by
    calc |φ Ay| = φ |Ay| := (φ.map_abs Ay).symm
      _ ≤ φ (c • |y|) := φ.monotone hle
      _ = c * φ |y| := φ.map_smul c |y|
      _ = c * |φ y| := by rw [φ.map_abs y]
      _ = 0 := by rw [hφy, abs_zero, mul_zero]
  have hφAy0 : φ Ay = 0 := abs_eq_zero.mp (le_antisymm hφ_abs (abs_nonneg _))
  have hAy_eq : Ay = ⟨A x, isRealCentral_mem_principalOrderIdeal hA hu0 x.property⟩ -
      φ x • ⟨A u, isRealCentral_mem_principalOrderIdeal hA hu0
        (VectorLattice.mem_principalOrderIdeal_self u)⟩ := by
    ext
    simp [Ay, y, uI]
  rw [hAy_eq, φ.map_sub, φ.map_smul, sub_eq_zero] at hφAy0
  linarith

private lemma isRealCentral_comm {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [Lattice R] [IsOrderedAddMonoid R] [PosSMulMono ℝ R] [HasSolidNorm R]
    {A B : R →L[ℝ] R} (hA : IsRealCentral A) (hB : IsRealCentral B) :
    A.comp B = B.comp A := by
  let : PaperLib.IsLocallySolid R := PaperLib.IsLocallySolid.of_hasSolidNorm R
  let : IsArchimedeanLatticeGroup R := PaperLib.IsLocallySolid.isArchimedeanLatticeGroup
  ext x
  let u : R := |x|
  have hu0 : 0 ≤ u := abs_nonneg x
  have hu : Order.IsStrongOrderUnit
      (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ : VectorLattice.principalOrderIdeal u) :=
    VectorLattice.isStrongOrderUnit_principalOrderIdeal hu0
  have hx : x ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨1, zero_le_one, by rw [one_smul]⟩
  have hBx : B x ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal hB hu0 hx
  have hAx : A x ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal hA hu0 hx
  have hABx : A (B x) ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal hA hu0 hBx
  have hBAx : B (A x) ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal hB hu0 hAx
  have heq : (⟨A (B x), hABx⟩ : VectorLattice.principalOrderIdeal u) = ⟨B (A x), hBAx⟩ := by
    apply VectorLattice.kreinKakutaniMap_injective hu
    ext φ
    simp only [VectorLattice.kreinKakutaniMap_apply]
    rw [orderUnitSpectrum_apply_isRealCentral hA hu0 hu φ ⟨B x, hBx⟩,
      orderUnitSpectrum_apply_isRealCentral hB hu0 hu φ ⟨x, hx⟩,
      orderUnitSpectrum_apply_isRealCentral hB hu0 hu φ ⟨A x, hAx⟩,
      orderUnitSpectrum_apply_isRealCentral hA hu0 hu φ ⟨x, hx⟩]
    ring
  exact congrArg Subtype.val heq

private lemma rieszHom_map_posPart {E F : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [Module ℝ F] (φ : PaperLib.RieszHom ℝ E F) (x : E) :
    φ (x⁺) = (φ x)⁺ := by
  change φ (x ⊔ 0) = φ x ⊔ 0
  exact (φ.map_sup' x 0).trans (congrArg (φ x ⊔ ·) (map_zero φ))

private noncomputable def spectralVal {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] (T : E →L[ℂ] E) (hT : IsCentralOperator T)
    {u : RealPart E} (hu0 : 0 ≤ u)
    (hu : Order.IsStrongOrderUnit (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ :
      VectorLattice.principalOrderIdeal u))
    (φ : VectorLattice.OrderUnitSpectrum hu) : ℂ :=
  (φ ⟨realPartOp T u, isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hT) hu0
      (VectorLattice.mem_principalOrderIdeal_self u)⟩ : ℂ) +
    (φ ⟨imagPartOp T u, isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hT) hu0
      (VectorLattice.mem_principalOrderIdeal_self u)⟩ : ℂ) * Complex.I

private lemma spectralVal_mul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] {S T : E →L[ℂ] E} (hS : IsCentralOperator S)
    (hT : IsCentralOperator T) {u : RealPart E} (hu0 : 0 ≤ u)
    (hu : Order.IsStrongOrderUnit (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ :
      VectorLattice.principalOrderIdeal u))
    (φ : VectorLattice.OrderUnitSpectrum hu) :
    spectralVal (S * T) (isCentralOperator_comp hS hT) hu0 hu φ =
      spectralVal S hS hu0 hu φ * spectralVal T hT hu0 hu φ := by
  have hReT : realPartOp T u ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hT) hu0
      (VectorLattice.mem_principalOrderIdeal_self u)
  have hImT : imagPartOp T u ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hT) hu0
      (VectorLattice.mem_principalOrderIdeal_self u)
  have hReST : realPartOp (S * T) u ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp (isCentralOperator_comp hS hT))
      hu0 (VectorLattice.mem_principalOrderIdeal_self u)
  have hImST : imagPartOp (S * T) u ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp (isCentralOperator_comp hS hT))
      hu0 (VectorLattice.mem_principalOrderIdeal_self u)
  have hRe_eq : φ ⟨realPartOp (S * T) u, hReST⟩ =
      φ ⟨realPartOp S u, isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hS) hu0
          (VectorLattice.mem_principalOrderIdeal_self u)⟩ * φ ⟨realPartOp T u, hReT⟩ -
        φ ⟨imagPartOp S u, isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hS) hu0
          (VectorLattice.mem_principalOrderIdeal_self u)⟩ * φ ⟨imagPartOp T u, hImT⟩ := by
    have hsplit : (⟨realPartOp (S * T) u, hReST⟩ : VectorLattice.principalOrderIdeal u) =
        ⟨realPartOp S (realPartOp T u),
          isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hS) hu0 hReT⟩ -
        ⟨imagPartOp S (imagPartOp T u),
          isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hS) hu0 hImT⟩ := by
      ext; exact realPartOp_comp S T u
    rw [hsplit, φ.map_sub,
      orderUnitSpectrum_apply_isRealCentral (isRealCentral_realPartOp hS) hu0 hu φ ⟨_, hReT⟩,
      orderUnitSpectrum_apply_isRealCentral (isRealCentral_imagPartOp hS) hu0 hu φ ⟨_, hImT⟩]
  have hIm_eq : φ ⟨imagPartOp (S * T) u, hImST⟩ =
      φ ⟨imagPartOp S u, isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hS) hu0
          (VectorLattice.mem_principalOrderIdeal_self u)⟩ * φ ⟨realPartOp T u, hReT⟩ +
        φ ⟨realPartOp S u, isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hS) hu0
          (VectorLattice.mem_principalOrderIdeal_self u)⟩ * φ ⟨imagPartOp T u, hImT⟩ := by
    have hsplit : (⟨imagPartOp (S * T) u, hImST⟩ : VectorLattice.principalOrderIdeal u) =
        ⟨imagPartOp S (realPartOp T u),
          isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hS) hu0 hReT⟩ +
        ⟨realPartOp S (imagPartOp T u),
          isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hS) hu0 hImT⟩ := by
      ext; exact imagPartOp_comp S T u
    rw [hsplit, φ.map_add,
      orderUnitSpectrum_apply_isRealCentral (isRealCentral_imagPartOp hS) hu0 hu φ ⟨_, hReT⟩,
      orderUnitSpectrum_apply_isRealCentral (isRealCentral_realPartOp hS) hu0 hu φ ⟨_, hImT⟩]
  apply Complex.ext
  · simp only [spectralVal, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [hRe_eq]
    ring
  · simp only [spectralVal, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [hIm_eq]
    ring

private lemma spectralVal_pow_succ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] {T : E →L[ℂ] E} (hT : IsCentralOperator T)
    {u : RealPart E} (hu0 : 0 ≤ u)
    (hu : Order.IsStrongOrderUnit (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ :
      VectorLattice.principalOrderIdeal u))
    (φ : VectorLattice.OrderUnitSpectrum hu) :
    ∀ (m : ℕ) (hTm : IsCentralOperator (T ^ (m + 1))),
      spectralVal (T ^ (m + 1)) hTm hu0 hu φ = (spectralVal T hT hu0 hu φ) ^ (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro hT1
    simp only [zero_add, pow_one, spectralVal]
  | succ k ih =>
    intro hTk1
    have hTk : IsCentralOperator (T ^ (k + 1)) :=
      (ComplexBanachLattice.Centre E).pow_mem hT (k + 1)
    have hmul : T ^ (k + 1 + 1) = T ^ (k + 1) * T := pow_succ T (k + 1)
    have hspec : spectralVal (T ^ (k + 1 + 1)) hTk1 hu0 hu φ =
        spectralVal (T ^ (k + 1) * T) (isCentralOperator_comp hTk hT) hu0 hu φ := by
      simp only [spectralVal, hmul]
    rw [hspec, spectralVal_mul hTk hT hu0 hu φ, ih hTk]
    ring

private lemma spectralVal_pow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] {T : E →L[ℂ] E} (hT : IsCentralOperator T)
    (n : ℕ) (hn : 0 < n) {u : RealPart E} (hu0 : 0 ≤ u)
    (hu : Order.IsStrongOrderUnit (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ :
      VectorLattice.principalOrderIdeal u))
    (φ : VectorLattice.OrderUnitSpectrum hu)
    (hTn : IsCentralOperator (T ^ n)) :
    spectralVal (T ^ n) hTn hu0 hu φ = (spectralVal T hT hu0 hu φ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact spectralVal_pow_succ hT hu0 hu φ m hTn

private lemma exists_localized_pos_of_orderUnitSpectrum {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ComplexBanachLattice E] {T : E →L[ℂ] E} (hT : IsCentralOperator T)
    {u : RealPart E} (hu0 : 0 ≤ u)
    (hu : Order.IsStrongOrderUnit (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ :
      VectorLattice.principalOrderIdeal u))
    (φ : VectorLattice.OrderUnitSpectrum hu) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : RealPart E, 0 ≤ v ∧ v ≠ 0 ∧
      ‖T (ofReal v) - spectralVal T hT hu0 hu φ • (ofReal v : E)‖ ≤ 2 * ε * ‖v‖ := by
  let : PaperLib.IsLocallySolid (RealPart E) := isLocallySolid_realPart E
  let : IsArchimedeanLatticeGroup (RealPart E) := isArchimedeanLatticeGroup_realPart E
  have hRe := isRealCentral_realPartOp hT
  have hIm := isRealCentral_imagPartOp hT
  let uI : VectorLattice.principalOrderIdeal u := ⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩
  let Au : VectorLattice.principalOrderIdeal u :=
    ⟨realPartOp T u, isRealCentral_mem_principalOrderIdeal hRe hu0
      (VectorLattice.mem_principalOrderIdeal_self u)⟩
  let Bu : VectorLattice.principalOrderIdeal u :=
    ⟨imagPartOp T u, isRealCentral_mem_principalOrderIdeal hIm hu0
      (VectorLattice.mem_principalOrderIdeal_self u)⟩
  let a : ℝ := φ Au
  let b : ℝ := φ Bu
  let U : Set (VectorLattice.OrderUnitSpectrum hu) :=
    {ψ | |ψ Au - a| < ε ∧ |ψ Bu - b| < ε}
  have hU_open : IsOpen U :=
    (isOpen_lt ((VectorLattice.OrderUnitSpectrum.continuous_eval Au).sub continuous_const).abs
      continuous_const).inter
      (isOpen_lt ((VectorLattice.OrderUnitSpectrum.continuous_eval Bu).sub continuous_const).abs
        continuous_const)
  have hφU : φ ∈ U := ⟨by simp [a, hε], by simp [b, hε]⟩
  obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl
    (isClosed_singleton (x := φ)) (Set.disjoint_singleton_right.mpr (not_notMem.mpr hφU))
  have hg_mem : g ∈ closure (Set.range (VectorLattice.kreinKakutaniMap hu)) :=
    (VectorLattice.denseRange_kreinKakutaniMap hu).closure_range ▸ Set.mem_univ g
  obtain ⟨_, ⟨v₀, rfl⟩, hv₀⟩ := Metric.mem_closure_iff.mp hg_mem (1 / 4 : ℝ) (by norm_num)
  let vI : VectorLattice.principalOrderIdeal u := (v₀ - (1 / 4 : ℝ) • uI)⁺
  have hv₀_pt : ∀ ψ : VectorLattice.OrderUnitSpectrum hu, |ψ v₀ - g ψ| < 1 / 4 := fun ψ ↦ by
    have hnorm : ‖g - VectorLattice.kreinKakutaniMap hu v₀‖ < 1 / 4 := by
      simpa [dist_eq_norm] using hv₀
    have hpt := ((g - VectorLattice.kreinKakutaniMap hu v₀).norm_coe_le_norm ψ).trans_lt hnorm
    simpa [Real.norm_eq_abs, abs_sub_comm] using hpt
  have hvI_eval : ∀ ψ : VectorLattice.OrderUnitSpectrum hu,
      ψ vI = max (ψ v₀ - 1 / 4) 0 := fun ψ ↦ by
    rw [← ψ.coe_toRieszHom, rieszHom_map_posPart, ψ.coe_toRieszHom, ψ.map_sub, ψ.map_smul,
      ψ.map_unit, mul_one]
    rfl
  have hvI_nonneg : 0 ≤ vI := posPart_nonneg _
  have hvI_φ : (1 / 2 : ℝ) < φ vI := by
    have h1 : |φ v₀ - 1| < 1 / 4 := by
      simpa [hg1 (Set.mem_singleton φ)] using hv₀_pt φ
    have h2 : 3 / 4 < φ v₀ := by linarith [(abs_lt.mp h1).1]
    rw [hvI_eval φ]
    exact lt_max_of_lt_left (by linarith)
  have hvI_ne : vI ≠ 0 := fun h ↦ by
    have h0 : φ vI = 0 := by rw [h, φ.map_zero]
    linarith
  have hvI_out : ∀ ψ, ψ ∉ U → ψ vI = 0 := fun ψ hψ ↦ by
    have h1 : |ψ v₀| < 1 / 4 := by
      simpa [hg0 hψ] using hv₀_pt ψ
    rw [hvI_eval ψ]
    exact max_eq_right (by linarith [(abs_lt.mp h1).2])
  have hv_pos_bound : ∀ (A : RealPart E →L[ℝ] RealPart E) (hA : IsRealCentral A)
      (hAu_mem : A u ∈ VectorLattice.principalOrderIdeal u)
      (hAv_mem : A (vI : RealPart E) ∈ VectorLattice.principalOrderIdeal u)
      (α : ℝ) (hα : ∀ ψ ∈ U, |ψ ⟨A u, hAu_mem⟩ - α| < ε),
      ‖A (vI : RealPart E) - α • (vI : RealPart E)‖ ≤ ε * ‖(vI : RealPart E)‖ := by
    intro A hA hAu_mem hAv_mem α hα
    let diffI : VectorLattice.principalOrderIdeal u := ⟨A (vI : RealPart E), hAv_mem⟩ - α • vI
    have hI : |diffI| ≤ ε • vI := by
      rw [← VectorLattice.kreinKakutaniMap_le_iff hu, ContinuousMap.le_def]
      intro ψ
      simp only [VectorLattice.kreinKakutaniMap_apply, ψ.map_abs, ψ.map_smul]
      have hdiff_ψ : ψ diffI = (ψ ⟨A u, hAu_mem⟩ - α) * ψ vI := by
        simp only [diffI, ψ.map_sub, ψ.map_smul]
        rw [orderUnitSpectrum_apply_isRealCentral hA hu0 hu ψ vI]
        ring
      have hψv_nonneg : 0 ≤ ψ vI := by
        simpa [ψ.map_zero] using ψ.monotone hvI_nonneg
      rw [hdiff_ψ, abs_mul, abs_of_nonneg hψv_nonneg]
      by_cases hψU : ψ ∈ U
      · exact mul_le_mul_of_nonneg_right (hα ψ hψU).le hψv_nonneg
      · simp [hvI_out ψ hψU]
    have hE_abs : |A (vI : RealPart E) - α • (vI : RealPart E)| ≤ ε • (vI : RealPart E) :=
      Subtype.coe_le_coe.mpr hI
    have hnorm := norm_le_norm_of_nonneg_of_le (abs_nonneg _) hE_abs
    rw [norm_abs_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at hnorm
    exact hnorm
  have hRe_mem : realPartOp T (vI : RealPart E) ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal hRe hu0 vI.property
  have hIm_mem : imagPartOp T (vI : RealPart E) ∈ VectorLattice.principalOrderIdeal u :=
    isRealCentral_mem_principalOrderIdeal hIm hu0 vI.property
  have hRe_bound := hv_pos_bound (realPartOp T) hRe Au.property hRe_mem a (fun ψ hψ ↦ hψ.1)
  have hIm_bound := hv_pos_bound (imagPartOp T) hIm Bu.property hIm_mem b (fun ψ hψ ↦ hψ.2)
  refine ⟨(vI : RealPart E), Subtype.coe_le_coe.mpr hvI_nonneg,
    fun h ↦ hvI_ne (Subtype.ext h), ?_⟩
  have hdecomp : T (ofReal (vI : RealPart E)) - spectralVal T hT hu0 hu φ •
      (ofReal (vI : RealPart E) : E) =
      ofReal (realPartOp T (vI : RealPart E) - a • (vI : RealPart E)) +
      Complex.I • ofReal (imagPartOp T (vI : RealPart E) - b • (vI : RealPart E)) := by
    have hTsplit : T (ofReal (vI : RealPart E)) =
        ofReal (realPartOp T (vI : RealPart E)) +
          Complex.I • ofReal (imagPartOp T (vI : RealPart E)) := by
      simp [realPartOp_apply, imagPartOp_apply]
    have hsmul_split : spectralVal T hT hu0 hu φ • (ofReal (vI : RealPart E) : E) =
        ofReal (a • (vI : RealPart E)) + Complex.I • ofReal (b • (vI : RealPart E)) := by
      simp only [spectralVal, a, b, Au, Bu, add_smul]
      rw [Complex.coe_smul, mul_smul, Complex.coe_smul, map_smul, map_smul, smul_comm]
    rw [hTsplit, hsmul_split, map_sub, map_sub, smul_sub]
    abel
  rw [hdecomp]
  calc ‖(ofReal (realPartOp T (vI : RealPart E) - a • (vI : RealPart E)) : E) +
        Complex.I • ofReal (imagPartOp T (vI : RealPart E) - b • (vI : RealPart E))‖
      ≤ ‖(ofReal (realPartOp T (vI : RealPart E) - a • (vI : RealPart E)) : E)‖ +
          ‖Complex.I • (ofReal (imagPartOp T (vI : RealPart E) - b • (vI : RealPart E)) : E)‖ :=
        norm_add_le _ _
    _ = ‖realPartOp T (vI : RealPart E) - a • (vI : RealPart E)‖ +
          ‖imagPartOp T (vI : RealPart E) - b • (vI : RealPart E)‖ := by
        rw [ofReal.norm_map, norm_smul, Complex.norm_I, one_mul, ofReal.norm_map]
    _ ≤ ε * ‖(vI : RealPart E)‖ + ε * ‖(vI : RealPart E)‖ := add_le_add hRe_bound hIm_bound
    _ = 2 * ε * ‖(vI : RealPart E)‖ := by ring

private lemma norm_spectralVal_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] {T : E →L[ℂ] E} (hT : IsCentralOperator T)
    {u : RealPart E} (hu0 : 0 ≤ u)
    (hu : Order.IsStrongOrderUnit (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ :
      VectorLattice.principalOrderIdeal u))
    (φ : VectorLattice.OrderUnitSpectrum hu) :
    ‖spectralVal T hT hu0 hu φ‖ ≤ ‖T‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, _, hv0, hbound⟩ := exists_localized_pos_of_orderUnitSpectrum hT hu0 hu φ (half_pos hε)
  have hvnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h1 : ‖spectralVal T hT hu0 hu φ‖ * ‖v‖ ≤ (‖T‖ + ε) * ‖v‖ := by
    calc ‖spectralVal T hT hu0 hu φ‖ * ‖v‖
        = ‖spectralVal T hT hu0 hu φ • (ofReal v : E)‖ := by
            rw [norm_smul, ofReal.norm_map]
      _ ≤ ‖T (ofReal v)‖ + ‖T (ofReal v) - spectralVal T hT hu0 hu φ • (ofReal v : E)‖ := by
            have := norm_sub_le (T (ofReal v))
              (T (ofReal v) - spectralVal T hT hu0 hu φ • (ofReal v : E))
            simpa only [sub_sub_cancel] using this
      _ ≤ ‖T‖ * ‖(ofReal v : E)‖ + 2 * (ε / 2) * ‖v‖ :=
            add_le_add (T.le_opNorm _) hbound
      _ = (‖T‖ + ε) * ‖v‖ := by rw [ofReal.norm_map]; ring
  exact le_of_mul_le_mul_right h1 hvnorm_pos

private lemma one_le_norm_mul_spectralVal {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] {T S : E →L[ℂ] E} (hT : IsCentralOperator T)
    (hST : S.comp T = ContinuousLinearMap.id ℂ E) {u : RealPart E} (hu0 : 0 ≤ u)
    (hu : Order.IsStrongOrderUnit (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ :
      VectorLattice.principalOrderIdeal u))
    (φ : VectorLattice.OrderUnitSpectrum hu) :
    1 ≤ ‖S‖ * ‖spectralVal T hT hu0 hu φ‖ := by
  have hsub : ∀ ε > 0, 1 ≤ ‖S‖ * (‖spectralVal T hT hu0 hu φ‖ + ε) := fun ε hε ↦ by
    obtain ⟨v, _, hv0, hbound⟩ :=
      exists_localized_pos_of_orderUnitSpectrum hT hu0 hu φ (half_pos hε)
    have hvnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hTv : ‖T (ofReal v)‖ ≤ (‖spectralVal T hT hu0 hu φ‖ + ε) * ‖v‖ := by
      calc ‖T (ofReal v)‖
          ≤ ‖spectralVal T hT hu0 hu φ • (ofReal v : E)‖ +
              ‖T (ofReal v) - spectralVal T hT hu0 hu φ • (ofReal v : E)‖ := by
            have := norm_add_le (spectralVal T hT hu0 hu φ • (ofReal v : E))
              (T (ofReal v) - spectralVal T hT hu0 hu φ • (ofReal v : E))
            simpa only [add_sub_cancel] using this
        _ ≤ ‖spectralVal T hT hu0 hu φ‖ * ‖v‖ + 2 * (ε / 2) * ‖v‖ :=
            add_le_add (by rw [norm_smul, ofReal.norm_map]) hbound
        _ = (‖spectralVal T hT hu0 hu φ‖ + ε) * ‖v‖ := by ring
    have hv_le : ‖v‖ ≤ ‖S‖ * (‖spectralVal T hT hu0 hu φ‖ + ε) * ‖v‖ := by
      calc ‖v‖ = ‖(ofReal v : E)‖ := (ofReal.norm_map v).symm
        _ = ‖S (T (ofReal v))‖ := by
            have hcomp := DFunLike.congr_fun hST (ofReal v)
            simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
              congrArg norm hcomp.symm
        _ ≤ ‖S‖ * ‖T (ofReal v)‖ := S.le_opNorm _
        _ ≤ ‖S‖ * ((‖spectralVal T hT hu0 hu φ‖ + ε) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hTv (norm_nonneg S)
        _ = ‖S‖ * (‖spectralVal T hT hu0 hu φ‖ + ε) * ‖v‖ := by ring
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hv_le) hvnorm_pos
  by_contra! hlt
  rcases eq_or_ne ‖S‖ 0 with hS0 | hSne
  · have h1 := hsub 1 zero_lt_one
    rw [hS0, zero_mul] at h1
    linarith
  · have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hSne)
    have hε : 0 < (1 - ‖S‖ * ‖spectralVal T hT hu0 hu φ‖) / (2 * ‖S‖) :=
      div_pos (sub_pos.mpr hlt) (by positivity)
    have hbad := hsub _ hε
    have heq : ‖S‖ * (‖spectralVal T hT hu0 hu φ‖ +
        (1 - ‖S‖ * ‖spectralVal T hT hu0 hu φ‖) / (2 * ‖S‖)) =
        (1 + ‖S‖ * ‖spectralVal T hT hu0 hu φ‖) / 2 := by
      field_simp [hSne]
      ring
    rw [heq] at hbad
    linarith

private lemma cos_mul_re_add_sin_mul_im_le_norm (θ : ℝ) (w : ℂ) :
    Real.cos θ * w.re + Real.sin θ * w.im ≤ ‖w‖ := by
  let uθ : ℂ := ⟨Real.cos θ, -Real.sin θ⟩
  have huθ : ‖uθ‖ = 1 := by
    have hsq : ‖uθ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [uθ, ← sq, Real.cos_sq_add_sin_sq]
    have h0 : 0 ≤ ‖uθ‖ := norm_nonneg uθ
    nlinarith
  calc Real.cos θ * w.re + Real.sin θ * w.im = (uθ * w).re := by simp [uθ, Complex.mul_re]
    _ ≤ ‖uθ * w‖ := Complex.re_le_norm _
    _ = ‖uθ‖ * ‖w‖ := norm_mul uθ w
    _ = ‖w‖ := by rw [huθ, one_mul]

private lemma norm_pair_re_im_le_modulus {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] (z : E) {u : RealPart E} (_hu0 : 0 ≤ u)
    (hu : Order.IsStrongOrderUnit (⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ :
      VectorLattice.principalOrderIdeal u))
    (φ : VectorLattice.OrderUnitSpectrum hu)
    (hre : re z ∈ VectorLattice.principalOrderIdeal u)
    (him : im z ∈ VectorLattice.principalOrderIdeal u)
    (hmod : modulus z ∈ VectorLattice.principalOrderIdeal u) :
    ‖(φ ⟨re z, hre⟩ : ℂ) + (φ ⟨im z, him⟩ : ℂ) * Complex.I‖ ≤ φ ⟨modulus z, hmod⟩ := by
  let ζ : ℂ := (φ ⟨re z, hre⟩ : ℂ) + (φ ⟨im z, him⟩ : ℂ) * Complex.I
  have hζ_re : ζ.re = φ ⟨re z, hre⟩ := by simp [ζ]
  have hζ_im : ζ.im = φ ⟨im z, him⟩ := by simp [ζ]
  have hcos : ζ.re = ‖ζ‖ * Real.cos ζ.arg := (Complex.norm_mul_cos_arg ζ).symm
  have hsin : ζ.im = ‖ζ‖ * Real.sin ζ.arg := (Complex.norm_mul_sin_arg ζ).symm
  have hnorm_eq : ‖ζ‖ = Real.cos ζ.arg * φ ⟨re z, hre⟩ + Real.sin ζ.arg * φ ⟨im z, him⟩ := by
    rw [← hζ_re, ← hζ_im, hcos, hsin]
    have h1 := Real.cos_sq_add_sin_sq ζ.arg
    calc ‖ζ‖ = ‖ζ‖ * (Real.cos ζ.arg ^ 2 + Real.sin ζ.arg ^ 2) := by rw [h1, mul_one]
      _ = Real.cos ζ.arg * (‖ζ‖ * Real.cos ζ.arg) +
            Real.sin ζ.arg * (‖ζ‖ * Real.sin ζ.arg) := by ring
  rw [hnorm_eq]
  have hle : Real.cos ζ.arg • (⟨re z, hre⟩ : VectorLattice.principalOrderIdeal u) +
      Real.sin ζ.arg • (⟨im z, him⟩ : VectorLattice.principalOrderIdeal u) ≤
      ⟨modulus z, hmod⟩ := by
    exact Subtype.coe_le_coe.mpr (cos_smul_re_add_sin_smul_im_le_modulus z ζ.arg)
  have hmon := φ.monotone hle
  simpa only [φ.map_add, φ.map_smul, smul_eq_mul] using hmon

private lemma modulus_apply_le_of_spectralVal_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ComplexBanachLattice E] {T : E →L[ℂ] E} (hT : IsCentralOperator T)
    (z : E) {r : ℝ} (hr : 0 ≤ r)
    (hspec : ∀ (φ : VectorLattice.OrderUnitSpectrum
        (VectorLattice.isStrongOrderUnit_principalOrderIdeal (modulus_nonneg z))),
      ‖spectralVal T hT (modulus_nonneg z)
        (VectorLattice.isStrongOrderUnit_principalOrderIdeal (modulus_nonneg z)) φ‖ ≤ r) :
    modulus (T z) ≤ r • modulus z := by
  let : PaperLib.IsLocallySolid (RealPart E) := isLocallySolid_realPart E
  let : IsArchimedeanLatticeGroup (RealPart E) := isArchimedeanLatticeGroup_realPart E
  let u : RealPart E := modulus z
  have hu0 : 0 ≤ u := modulus_nonneg z
  have hu := VectorLattice.isStrongOrderUnit_principalOrderIdeal hu0
  have hre : re z ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨1, zero_le_one, by simpa using abs_re_le_modulus z⟩
  have him : im z ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨1, zero_le_one, by simpa using abs_im_le_modulus z⟩
  have ⟨c, hc, hTc⟩ := hT
  have hreT : re (T z) ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨c, hc, (abs_re_le_modulus (T z)).trans (hTc z)⟩
  have himT : im (T z) ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨c, hc, (abs_im_le_modulus (T z)).trans (hTc z)⟩
  refine modulus_le_iff.mpr fun θ ↦ ?_
  have hI : Real.cos θ • (⟨re (T z), hreT⟩ : VectorLattice.principalOrderIdeal u) +
      Real.sin θ • (⟨im (T z), himT⟩ : VectorLattice.principalOrderIdeal u) ≤
      r • ⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ := by
    rw [← VectorLattice.kreinKakutaniMap_le_iff hu, ContinuousMap.le_def]
    intro φ
    simp only [VectorLattice.kreinKakutaniMap_apply, φ.map_add, φ.map_smul, φ.map_unit, mul_one]
    let lam := spectralVal T hT hu0 hu φ
    let ζ : ℂ := (φ ⟨re z, hre⟩ : ℂ) + (φ ⟨im z, him⟩ : ℂ) * Complex.I
    have hRe_split : φ ⟨re (T z), hreT⟩ = (lam * ζ).re := by
      have h1 : (⟨re (T z), hreT⟩ : VectorLattice.principalOrderIdeal u) =
          ⟨realPartOp T (re z),
            isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hT) hu0 hre⟩ -
          ⟨imagPartOp T (im z),
            isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hT) hu0 him⟩ := by
        ext; exact re_apply_centre T z
      rw [h1, φ.map_sub,
        orderUnitSpectrum_apply_isRealCentral (isRealCentral_realPartOp hT) hu0 hu φ ⟨_, hre⟩,
        orderUnitSpectrum_apply_isRealCentral (isRealCentral_imagPartOp hT) hu0 hu φ ⟨_, him⟩]
      simp [lam, ζ, spectralVal, Complex.mul_re]
    have hIm_split : φ ⟨im (T z), himT⟩ = (lam * ζ).im := by
      have h1 : (⟨im (T z), himT⟩ : VectorLattice.principalOrderIdeal u) =
          ⟨imagPartOp T (re z),
            isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hT) hu0 hre⟩ +
          ⟨realPartOp T (im z),
            isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hT) hu0 him⟩ := by
        ext; exact im_apply_centre T z
      rw [h1, φ.map_add,
        orderUnitSpectrum_apply_isRealCentral (isRealCentral_imagPartOp hT) hu0 hu φ ⟨_, hre⟩,
        orderUnitSpectrum_apply_isRealCentral (isRealCentral_realPartOp hT) hu0 hu φ ⟨_, him⟩]
      simp [lam, ζ, spectralVal, Complex.mul_im]
      ring
    have hζ_norm : ‖ζ‖ ≤ 1 := by
      have h1 := norm_pair_re_im_le_modulus z hu0 hu φ hre him
        (VectorLattice.mem_principalOrderIdeal_self u)
      change ‖ζ‖ ≤ φ ⟨u, VectorLattice.mem_principalOrderIdeal_self u⟩ at h1
      rwa [φ.map_unit] at h1
    rw [hRe_split, hIm_split]
    calc Real.cos θ * (lam * ζ).re + Real.sin θ * (lam * ζ).im
        ≤ ‖lam * ζ‖ := cos_mul_re_add_sin_mul_im_le_norm θ (lam * ζ)
      _ = ‖lam‖ * ‖ζ‖ := norm_mul lam ζ
      _ ≤ r * 1 := mul_le_mul (hspec φ) hζ_norm (norm_nonneg ζ) hr
      _ = r := mul_one r
  exact Subtype.coe_le_coe.mpr hI

end KreinKakutaniBridge

/-! ### Commutativity, Sharp Bound, Completeness, and Power Norm Law -/

section CentreProperties

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Multiplication in the centre `Centre E` is commutative. -/
theorem Centre.mul_comm (S T : Centre E) : S * T = T * S := by
  let : PaperLib.IsLocallySolid (RealPart E) := isLocallySolid_realPart E
  ext z
  have hS := S.property
  have hT := T.property
  have hRe_S := isRealCentral_realPartOp hS
  have hIm_S := isRealCentral_imagPartOp hS
  have hRe_T := isRealCentral_realPartOp hT
  have hIm_T := isRealCentral_imagPartOp hT
  have hcRR := isRealCentral_comm hRe_S hRe_T
  have hcRI := isRealCentral_comm hRe_S hIm_T
  have hcIR := isRealCentral_comm hIm_S hRe_T
  have hcII := isRealCentral_comm hIm_S hIm_T
  have hre : re (((S * T : Centre E) : E →L[ℂ] E) z) =
      re (((T * S : Centre E) : E →L[ℂ] E) z) := by
    rw [Centre.coe_mul, Centre.coe_mul, re_apply_centre, re_apply_centre]
    have h1 : ∀ x, realPartOp ((S : E →L[ℂ] E) * (T : E →L[ℂ] E)) x =
        realPartOp ((T : E →L[ℂ] E) * (S : E →L[ℂ] E)) x := fun x ↦ by
      have hRR := DFunLike.congr_fun hcRR x
      have hII := DFunLike.congr_fun hcII x
      simp only [ContinuousLinearMap.comp_apply] at hRR hII
      rw [realPartOp_comp, realPartOp_comp, hRR, hII]
    have h2 : ∀ x, imagPartOp ((S : E →L[ℂ] E) * (T : E →L[ℂ] E)) x =
        imagPartOp ((T : E →L[ℂ] E) * (S : E →L[ℂ] E)) x := fun x ↦ by
      have hRI := DFunLike.congr_fun hcRI x
      have hIR := DFunLike.congr_fun hcIR x
      simp only [ContinuousLinearMap.comp_apply] at hRI hIR
      rw [imagPartOp_comp, imagPartOp_comp, hRI, hIR]
      abel
    rw [h1 (re z), h2 (im z)]
  have him : im (((S * T : Centre E) : E →L[ℂ] E) z) =
      im (((T * S : Centre E) : E →L[ℂ] E) z) := by
    rw [Centre.coe_mul, Centre.coe_mul, im_apply_centre, im_apply_centre]
    have h1 : ∀ x, realPartOp ((S : E →L[ℂ] E) * (T : E →L[ℂ] E)) x =
        realPartOp ((T : E →L[ℂ] E) * (S : E →L[ℂ] E)) x := fun x ↦ by
      have hRR := DFunLike.congr_fun hcRR x
      have hII := DFunLike.congr_fun hcII x
      simp only [ContinuousLinearMap.comp_apply] at hRR hII
      rw [realPartOp_comp, realPartOp_comp, hRR, hII]
    have h2 : ∀ x, imagPartOp ((S : E →L[ℂ] E) * (T : E →L[ℂ] E)) x =
        imagPartOp ((T : E →L[ℂ] E) * (S : E →L[ℂ] E)) x := fun x ↦ by
      have hRI := DFunLike.congr_fun hcRI x
      have hIR := DFunLike.congr_fun hcIR x
      simp only [ContinuousLinearMap.comp_apply] at hRI hIR
      rw [imagPartOp_comp, imagPartOp_comp, hRI, hIR]
      abel
    rw [h2 (re z), h1 (im z)]
  exact re_eq_and_im_eq_iff.mpr ⟨hre, him⟩

/-- The centre `Centre E` is a commutative normed ring under the operator norm. -/
noncomputable instance Centre.instNormedCommRing : NormedCommRing (Centre E) :=
  ⟨Centre.mul_comm⟩

/-- **Sharp modulus bound for central operators**: every `T ∈ Centre E` satisfies
`modulus (T z) ≤ ‖T‖ • modulus z` for all `z : E`. -/
theorem modulus_apply_le_opNorm_smul (T : Centre E) (z : E) :
    modulus ((T : E →L[ℂ] E) z) ≤ ‖(T : E →L[ℂ] E)‖ • modulus z :=
  modulus_apply_le_of_spectralVal_le T.property z (norm_nonneg _)
    fun φ ↦ norm_spectralVal_le T.property (modulus_nonneg z) _ φ

/-- A bounded `ℂ`-linear operator is central if and only if `modulus (T z) ≤ ‖T‖ • modulus z`
for all `z : E`. -/
theorem isCentralOperator_iff_opNorm_bound (T : E →L[ℂ] E) :
    IsCentralOperator T ↔ ∀ z : E, modulus (T z) ≤ ‖T‖ • modulus z :=
  ⟨fun hT z ↦ modulus_apply_le_opNorm_smul ⟨T, hT⟩ z,
   fun h ↦ ⟨‖T‖, norm_nonneg T, h⟩⟩

/-- **Operator-norm characterization on the centre**:
`‖T‖ = sInf {c : ℝ | 0 ≤ c ∧ ∀ z : E, modulus (T z) ≤ c • modulus z}`. -/
theorem opNorm_eq_sInf_centralBound (T : Centre E) :
    ‖(T : E →L[ℂ] E)‖ =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ z : E, modulus ((T : E →L[ℂ] E) z) ≤ c • modulus z} := by
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ z : E, modulus ((T : E →L[ℂ] E) z) ≤ c • modulus z}
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖(T : E →L[ℂ] E)‖, norm_nonneg _, modulus_apply_le_opNorm_smul T⟩ ?_
    rintro c ⟨hc, hle⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun z ↦ ?_
    calc ‖(T : E →L[ℂ] E) z‖ = ‖modulus ((T : E →L[ℂ] E) z)‖ := (norm_modulus _).symm
      _ ≤ ‖c • modulus z‖ := norm_le_norm_of_nonneg_of_le (modulus_nonneg _) (hle z)
      _ = c * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, norm_modulus]
  · exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨norm_nonneg _, modulus_apply_le_opNorm_smul T⟩

/-- The centre `Centre E` is norm-closed in `E →L[ℂ] E`. -/
theorem isClosed_centre : IsClosed (Centre E : Set (E →L[ℂ] E)) := by
  let : OrderClosedTopology (RealPart E) := orderClosedTopology_realPart E
  rw [← isSeqClosed_iff_isClosed]
  intro u T hu hT
  change Tendsto u atTop (𝓝 T) at hT
  rw [SetLike.mem_coe, mem_centre_iff, isCentralOperator_iff_opNorm_bound]
  intro z
  have heval : Continuous fun A : E →L[ℂ] E ↦ A z :=
    continuous_id.clm_apply continuous_const
  have hlim_lhs : Tendsto (fun n ↦ modulus (u n z)) atTop (𝓝 (modulus (T z))) :=
    (continuous_modulus.tendsto _).comp ((heval.tendsto T).comp hT)
  have hlim_rhs : Tendsto (fun n ↦ ‖u n‖ • modulus z) atTop (𝓝 (‖T‖ • modulus z)) :=
    (hT.norm).smul_const (modulus z)
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
  exact modulus_apply_le_opNorm_smul ⟨u n, hu n⟩ z

/-- The centre `Centre E` is norm-complete. -/
noncomputable instance Centre.instCompleteSpace : CompleteSpace (Centre E) :=
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  isClosed_centre.completeSpace_coe

/-- **$C^*$ power norm identity on the centre**: `‖T ^ n‖ = ‖T‖ ^ n` for all `T ∈ Centre E` and
all `n ≥ 1`. -/
theorem norm_pow_centre (T : Centre E) {n : ℕ} (hn : 0 < n) :
    ‖((T ^ n : Centre E) : E →L[ℂ] E)‖ = ‖(T : E →L[ℂ] E)‖ ^ n := by
  refine le_antisymm ?_ ?_
  · rw [Centre.coe_pow]
    exact norm_pow_le' (T : E →L[ℂ] E) hn
  · let r : ℝ := ‖((T ^ n : Centre E) : E →L[ℂ] E)‖ ^ (n : ℝ)⁻¹
    have hr0 : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
    have hTn : IsCentralOperator ((T : E →L[ℂ] E) ^ n) := (T ^ n).property
    have hmod : ∀ z : E, modulus ((T : E →L[ℂ] E) z) ≤ r • modulus z := fun z ↦ by
      refine modulus_apply_le_of_spectralVal_le T.property z hr0 fun φ ↦ ?_
      have hpow : ‖spectralVal (T : E →L[ℂ] E) T.property (modulus_nonneg z) _ φ‖ ^ n ≤
          ‖((T ^ n : Centre E) : E →L[ℂ] E)‖ := by
        rw [← norm_pow, ← spectralVal_pow T.property n hn (modulus_nonneg z) _ φ hTn]
        have hle := norm_spectralVal_le hTn (modulus_nonneg z) _ φ
        simpa only [Centre.coe_pow] using hle
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc ‖spectralVal (T : E →L[ℂ] E) T.property (modulus_nonneg z) _ φ‖
          = (‖spectralVal (T : E →L[ℂ] E) T.property (modulus_nonneg z) _ φ‖ ^ n) ^
              (n : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hn_pos.ne',
              Real.rpow_one]
        _ ≤ r := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) n) hpow (inv_nonneg.mpr hn_pos.le)
    have hTle : ‖(T : E →L[ℂ] E)‖ ≤ r := ContinuousLinearMap.opNorm_le_bound _ hr0 fun z ↦ by
      calc ‖(T : E →L[ℂ] E) z‖ = ‖modulus ((T : E →L[ℂ] E) z)‖ := (norm_modulus _).symm
        _ ≤ ‖r • modulus z‖ := norm_le_norm_of_nonneg_of_le (modulus_nonneg _) (hmod z)
        _ = r * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, norm_modulus]
    have hpow_le : ‖(T : E →L[ℂ] E)‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hTle n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hr_pow : r ^ n = ‖((T ^ n : Centre E) : E →L[ℂ] E)‖ := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one]
    exact hpow_le.trans_eq hr_pow

end CentreProperties

/-! ### Exponentials, Power Scaling, and Inverse-Closedness -/

section ExponentialAndInverse

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- If `T ∈ Centre E`, then `NormedSpace.exp T ∈ Centre E`. -/
theorem exp_mem_centre {T : E →L[ℂ] E} (hT : T ∈ Centre E) :
    NormedSpace.exp T ∈ Centre E := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  let +nondep : NormedAlgebra ℚ (Centre E) := NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hmap := NormedSpace.map_exp (Centre E).val continuous_subtypeVal (⟨T, hT⟩ : Centre E)
  change ((NormedSpace.exp (⟨T, hT⟩ : Centre E) : Centre E) : E →L[ℂ] E) = NormedSpace.exp T at hmap
  rw [← hmap]
  exact (NormedSpace.exp (⟨T, hT⟩ : Centre E)).property

/-- Coercion from `Centre E` to `E →L[ℂ] E` commutes with `NormedSpace.exp`. -/
theorem Centre.exp_coe (T : Centre E) :
    ((NormedSpace.exp T : Centre E) : E →L[ℂ] E) = NormedSpace.exp (T : E →L[ℂ] E) := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  let +nondep : NormedAlgebra ℚ (Centre E) := NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (Centre E).val continuous_subtypeVal T

private lemma norm_exp_smul_rat_eq_rpow (T : Centre E) {t₀ : ℝ} (_ht₀ : 0 < t₀)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ‖NormedSpace.exp ((((k : ℝ) / (m : ℝ)) * t₀) • (T : E →L[ℂ] E))‖ =
      ‖NormedSpace.exp (t₀ • (T : E →L[ℂ] E))‖ ^ ((k : ℝ) / (m : ℝ)) := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  let +nondep : NormedAlgebra ℚ (Centre E) := NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  let S : Centre E := NormedSpace.exp ((t₀ / (m : ℝ)) • T)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_eq : m • ((t₀ / (m : ℝ)) • T) = t₀ • T := by
    rw [← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, mul_div_cancel₀ _ hm0]
  have hk_eq : k • ((t₀ / (m : ℝ)) • T) = (((k : ℝ) / (m : ℝ)) * t₀) • T := by
    rw [← Nat.cast_smul_eq_nsmul ℝ k, smul_smul]
    congr 1
    ring
  have hSm : ‖(S : E →L[ℂ] E)‖ ^ m = ‖NormedSpace.exp (t₀ • (T : E →L[ℂ] E))‖ := by
    rw [← norm_pow_centre S hm]
    have hSpow : S ^ m = NormedSpace.exp (t₀ • T) := by
      dsimp [S]
      rw [← NormedSpace.exp_nsmul m, hm_eq]
    rw [hSpow, Centre.exp_coe]
    rfl
  have hSk : ‖(S : E →L[ℂ] E)‖ ^ k =
      ‖NormedSpace.exp ((((k : ℝ) / (m : ℝ)) * t₀) • (T : E →L[ℂ] E))‖ := by
    rw [← norm_pow_centre S hk]
    have hSpow : S ^ k = NormedSpace.exp ((((k : ℝ) / (m : ℝ)) * t₀) • T) := by
      dsimp [S]
      rw [← NormedSpace.exp_nsmul k, hk_eq]
    rw [hSpow, Centre.exp_coe]
    rfl
  rw [← hSm, ← hSk, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hm0]

/-- **Exponential scaling law on nontrivial complex Banach lattices**: for every `T ∈ Centre E`,
`t₀ > 0`, and `t ≥ 0`, `‖exp (t • T)‖ = ‖exp (t₀ • T)‖ ^ (t / t₀)`. -/
theorem norm_exp_smul_eq_rpow [Nontrivial E] (T : Centre E) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • (T : E →L[ℂ] E))‖ =
      ‖NormedSpace.exp (t₀ • (T : E →L[ℂ] E))‖ ^ (t / t₀) := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [zero_div, Real.rpow_zero]
  · let M := ‖NormedSpace.exp (t₀ • (T : E →L[ℂ] E))‖
    have hM_ne : M ≠ 0 := norm_ne_zero_iff.mpr (NormedSpace.isUnit_exp _).ne_zero
    let q : ℕ → ℝ := fun n ↦ ((Nat.floor (t * (n + 1 : ℕ) / t₀) + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hq_lim : Tendsto q atTop (𝓝 (t / t₀)) := by
      have hlo : ∀ n : ℕ, t / t₀ ≤ q n := fun n ↦ by
        have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [le_div_iff₀ hn1]
        have hfl := Nat.lt_floor_add_one (t * (n + 1 : ℕ) / t₀)
        have hfl' : t * (n + 1 : ℕ) / t₀ ≤ (Nat.floor (t * (n + 1 : ℕ) / t₀) + 1 : ℕ) := by
          exact_mod_cast hfl.le
        calc t / t₀ * (n + 1 : ℕ) = t * (n + 1 : ℕ) / t₀ := by ring
          _ ≤ _ := hfl'
      have hhi : ∀ n : ℕ, q n ≤ t / t₀ + 2 / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
        have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hfl : (Nat.floor (t * (n + 1 : ℕ) / t₀) : ℝ) ≤ t * (n + 1 : ℕ) / t₀ :=
          Nat.floor_le (by positivity)
        have hfl' : ((Nat.floor (t * (n + 1 : ℕ) / t₀) + 1 : ℕ) : ℝ) ≤
            t * (n + 1 : ℕ) / t₀ + 2 := by
          push_cast at hfl ⊢
          linarith
        calc q n = ((Nat.floor (t * (n + 1 : ℕ) / t₀) + 1 : ℕ) : ℝ) / (n + 1 : ℕ) := rfl
          _ ≤ (t * (n + 1 : ℕ) / t₀ + 2) / (n + 1 : ℕ) :=
              div_le_div_of_nonneg_right hfl' hn1.le
          _ = t / t₀ + 2 / (n + 1 : ℕ) := by
              field_simp [hn1.ne']
      have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hupper : Tendsto (fun n : ℕ ↦ t / t₀ + 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (t / t₀)) := by
        simpa only [add_zero] using tendsto_const_nhds.add hdiv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlo hhi
    have hqt_lim : Tendsto (fun n ↦ q n * t₀) atTop (𝓝 t) := by
      simpa only [div_mul_cancel₀ _ ht₀.ne'] using hq_lim.mul_const t₀
    have hlhs : Tendsto (fun n ↦ ‖NormedSpace.exp ((q n * t₀) • (T : E →L[ℂ] E))‖) atTop
        (𝓝 ‖NormedSpace.exp (t • (T : E →L[ℂ] E))‖) :=
      ((NormedSpace.exp_continuous.tendsto _).comp (hqt_lim.smul_const (T : E →L[ℂ] E))).norm
    have hrhs : Tendsto (fun n ↦ M ^ (q n)) atTop (𝓝 (M ^ (t / t₀))) :=
      (Real.continuousAt_const_rpow hM_ne).tendsto.comp hq_lim
    have heq : ∀ n : ℕ, ‖NormedSpace.exp ((q n * t₀) • (T : E →L[ℂ] E))‖ = M ^ (q n) := fun n ↦
      norm_exp_smul_rat_eq_rpow T ht₀ (Nat.succ_pos _) (Nat.succ_pos n)
    exact tendsto_nhds_unique (hlhs.congr heq) hrhs

/-- Unconditional upper bound on `‖exp (t • T)‖` in terms of a bound at `t₀ > 0`. -/
theorem norm_exp_smul_le_max_one_rpow (T : Centre E) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t)
    {M : ℝ} (hM : ‖NormedSpace.exp (t₀ • (T : E →L[ℂ] E))‖ ≤ M) :
    ‖NormedSpace.exp (t • (T : E →L[ℂ] E))‖ ≤ (max 1 M) ^ (t / t₀) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hzero : NormedSpace.exp (t • (T : E →L[ℂ] E)) = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 M)) _
  · rw [norm_exp_smul_eq_rpow T ht₀ ht]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM.trans (le_max_right 1 M)) (div_nonneg ht ht₀.le)

/-- **Inverse-closedness of the centre**: if `T ∈ Centre E` is invertible in `E →L[ℂ] E` with
two-sided bounded inverse `S : E →L[ℂ] E`, then `S ∈ Centre E`. -/
theorem inv_mem_centre_of_isUnit {T : E →L[ℂ] E} (hT : T ∈ Centre E) {S : E →L[ℂ] E}
    (hTS : T.comp S = ContinuousLinearMap.id ℂ E)
    (hST : S.comp T = ContinuousLinearMap.id ℂ E) :
    S ∈ Centre E := by
  let : PaperLib.IsLocallySolid (RealPart E) := isLocallySolid_realPart E
  let : IsArchimedeanLatticeGroup (RealPart E) := isArchimedeanLatticeGroup_realPart E
  rw [mem_centre_iff, isCentralOperator_iff_opNorm_bound]
  intro z
  let u : RealPart E := modulus z + modulus (S z)
  have hu0 : 0 ≤ u := add_nonneg (modulus_nonneg z) (modulus_nonneg (S z))
  have hu := VectorLattice.isStrongOrderUnit_principalOrderIdeal hu0
  have hmodz_le : modulus z ≤ u := le_add_of_nonneg_right (modulus_nonneg (S z))
  have hmodSz_le : modulus (S z) ≤ u := le_add_of_nonneg_left (modulus_nonneg z)
  have hmodz : modulus z ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨1, zero_le_one,
      by simpa only [one_smul, abs_of_nonneg (modulus_nonneg z)] using hmodz_le⟩
  have hre : re z ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨1, zero_le_one, by simpa only [one_smul] using (abs_re_le_modulus z).trans hmodz_le⟩
  have him : im z ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨1, zero_le_one, by simpa only [one_smul] using (abs_im_le_modulus z).trans hmodz_le⟩
  have hreS : re (S z) ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨1, zero_le_one, by simpa only [one_smul] using (abs_re_le_modulus (S z)).trans hmodSz_le⟩
  have himS : im (S z) ∈ VectorLattice.principalOrderIdeal u := by
    rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu0]
    exact ⟨1, zero_le_one, by simpa only [one_smul] using (abs_im_le_modulus (S z)).trans hmodSz_le⟩
  refine modulus_le_iff.mpr fun θ ↦ ?_
  have hI : Real.cos θ • (⟨re (S z), hreS⟩ : VectorLattice.principalOrderIdeal u) +
      Real.sin θ • (⟨im (S z), himS⟩ : VectorLattice.principalOrderIdeal u) ≤
      ‖S‖ • ⟨modulus z, hmodz⟩ := by
    rw [← VectorLattice.kreinKakutaniMap_le_iff hu, ContinuousMap.le_def]
    intro φ
    simp only [VectorLattice.kreinKakutaniMap_apply, φ.map_add, φ.map_smul]
    let lam := spectralVal T hT hu0 hu φ
    let η : ℂ := (φ ⟨re (S z), hreS⟩ : ℂ) + (φ ⟨im (S z), himS⟩ : ℂ) * Complex.I
    let ζ : ℂ := (φ ⟨re z, hre⟩ : ℂ) + (φ ⟨im z, him⟩ : ℂ) * Complex.I
    have hTSz : T (S z) = z := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun hTS z
    have hmul_eq : lam * η = ζ := by
      have hre_T : realPartOp T (re (S z)) ∈ VectorLattice.principalOrderIdeal u :=
        isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hT) hu0 hreS
      have him_T : imagPartOp T (im (S z)) ∈ VectorLattice.principalOrderIdeal u :=
        isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hT) hu0 himS
      have hre_I : imagPartOp T (re (S z)) ∈ VectorLattice.principalOrderIdeal u :=
        isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hT) hu0 hreS
      have him_R : realPartOp T (im (S z)) ∈ VectorLattice.principalOrderIdeal u :=
        isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hT) hu0 himS
      have hRe_split : (⟨re z, hre⟩ : VectorLattice.principalOrderIdeal u) =
          ⟨realPartOp T (re (S z)), hre_T⟩ - ⟨imagPartOp T (im (S z)), him_T⟩ := by
        ext; exact (congrArg re hTSz).symm.trans (re_apply_centre T (S z))
      have hIm_split : (⟨im z, him⟩ : VectorLattice.principalOrderIdeal u) =
          ⟨imagPartOp T (re (S z)), hre_I⟩ + ⟨realPartOp T (im (S z)), him_R⟩ := by
        ext; exact (congrArg im hTSz).symm.trans (im_apply_centre T (S z))
      have hφRe : φ ⟨re z, hre⟩ =
          φ ⟨realPartOp T u, isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hT)
            hu0 (VectorLattice.mem_principalOrderIdeal_self u)⟩ * φ ⟨re (S z), hreS⟩ -
          φ ⟨imagPartOp T u, isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hT)
            hu0 (VectorLattice.mem_principalOrderIdeal_self u)⟩ * φ ⟨im (S z), himS⟩ := by
        rw [hRe_split, φ.map_sub,
          orderUnitSpectrum_apply_isRealCentral (isRealCentral_realPartOp hT) hu0 hu φ ⟨_, hreS⟩,
          orderUnitSpectrum_apply_isRealCentral (isRealCentral_imagPartOp hT) hu0 hu φ ⟨_, himS⟩]
      have hφIm : φ ⟨im z, him⟩ =
          φ ⟨imagPartOp T u, isRealCentral_mem_principalOrderIdeal (isRealCentral_imagPartOp hT)
            hu0 (VectorLattice.mem_principalOrderIdeal_self u)⟩ * φ ⟨re (S z), hreS⟩ +
          φ ⟨realPartOp T u, isRealCentral_mem_principalOrderIdeal (isRealCentral_realPartOp hT)
            hu0 (VectorLattice.mem_principalOrderIdeal_self u)⟩ * φ ⟨im (S z), himS⟩ := by
        rw [hIm_split, φ.map_add,
          orderUnitSpectrum_apply_isRealCentral (isRealCentral_imagPartOp hT) hu0 hu φ ⟨_, hreS⟩,
          orderUnitSpectrum_apply_isRealCentral (isRealCentral_realPartOp hT) hu0 hu φ ⟨_, himS⟩]
      apply Complex.ext
      · simp [lam, η, ζ, spectralVal, Complex.mul_re, hφRe]
      · simp [lam, η, ζ, spectralVal, Complex.mul_im, hφIm]
        ring
    have hlow : 1 ≤ ‖S‖ * ‖lam‖ := one_le_norm_mul_spectralVal hT hST hu0 hu φ
    have hζ_norm : ‖ζ‖ ≤ φ ⟨modulus z, hmodz⟩ :=
      norm_pair_re_im_le_modulus z hu0 hu φ hre him hmodz
    have hη_le : ‖η‖ ≤ ‖S‖ * φ ⟨modulus z, hmodz⟩ := by
      calc ‖η‖ ≤ (‖S‖ * ‖lam‖) * ‖η‖ := le_mul_of_one_le_left (norm_nonneg η) hlow
        _ = ‖S‖ * ‖lam * η‖ := by rw [norm_mul, mul_assoc]
        _ = ‖S‖ * ‖ζ‖ := by rw [hmul_eq]
        _ ≤ ‖S‖ * φ ⟨modulus z, hmodz⟩ := mul_le_mul_of_nonneg_left hζ_norm (norm_nonneg S)
    have hcos : Real.cos θ * φ ⟨re (S z), hreS⟩ + Real.sin θ * φ ⟨im (S z), himS⟩ ≤ ‖η‖ := by
      simpa [η] using cos_mul_re_add_sin_mul_im_le_norm θ η
    exact hcos.trans hη_le
  exact Subtype.coe_le_coe.mpr hI

/-- Invertibility in `Centre E` is equivalent to invertibility in `E →L[ℂ] E`. -/
theorem isUnit_coe_centre_iff {T : Centre E} :
    IsUnit (T : E →L[ℂ] E) ↔ IsUnit T := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h.map (Centre E).val⟩
  let uinv : E →L[ℂ] E := (u⁻¹ : (E →L[ℂ] E)ˣ)
  have hTS : (T : E →L[ℂ] E).comp uinv = ContinuousLinearMap.id ℂ E := by
    rw [← ContinuousLinearMap.mul_def, ← hu]; exact Units.mul_inv u
  have hST : uinv.comp (T : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E := by
    rw [← ContinuousLinearMap.mul_def, ← hu]; exact Units.inv_mul u
  have hinv_mem : uinv ∈ Centre E :=
    inv_mem_centre_of_isUnit T.property hTS hST
  let S : Centre E := ⟨uinv, hinv_mem⟩
  exact ⟨⟨T, S, Centre.ext fun z ↦ by simpa [S] using DFunLike.congr_fun hTS z,
    Centre.ext fun z ↦ by simpa [S] using DFunLike.congr_fun hST z⟩, rfl⟩

/-- Because `Centre E` is an inverse-closed subalgebra of `E →L[ℂ] E`, the spectrum of `T` in
`E →L[ℂ] E` coincides with its spectrum in `Centre E`. -/
theorem spectrum_coe_centre (T : Centre E) :
    spectrum ℂ (T : E →L[ℂ] E) = spectrum ℂ T := by
  ext μ
  simp only [spectrum.mem_iff, not_iff_not]
  have halg : algebraMap ℂ (E →L[ℂ] E) μ - (T : E →L[ℂ] E) =
      ((algebraMap ℂ (Centre E) μ - T : Centre E) : E →L[ℂ] E) := rfl
  rw [halg, isUnit_coe_centre_iff]

end ExponentialAndInverse

end ComplexBanachLattice
