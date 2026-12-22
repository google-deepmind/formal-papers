module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.LocalField.Units.Decomposition

import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.AdicComplete
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.ValuationRing.Criterion
import TauCeti.RingTheory.Valuation.ValuationRing.Free
import TauCeti.RingTheory.Valuation.ValuationRing.Localization
import TauCeti.RingTheory.Valuation.ValuationRing.NoetherianQuotient
import TauCeti.RingTheory.Valuation.ValuationRing.Overring
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Local Field Haar Measure, Additive Conductors, and Tate Euler Factors

Self-contained local harmonic analysis foundations directly on `Mathlib` and `TauCeti` for
arbitrary non-archimedean local fields $F$: valuation balls and spheres, normalized additive Haar
measure `localFieldAddHaar`, smooth unitary additive characters and conductors `addCharCond`,
multiplicative character conductors `charConductor`, Frobenius eigenvalues `frobEigenval`, and
local Tate Euler factors `tateEulerFactor`. Built directly on `Mathlib` and `TauCeti` so the
`LapidRallisDoublingGamma` module pack remains independently buildable without relying on
upstream `PaperLib.NumberTheory.LocalField.TateIntegral` (which currently fails to compile
against the pinned `TauCeti` API). All results are proved strictly under standard Lean axioms.

## Main declarations

* `UnitaryDoubling.valBall`, `UnitaryDoubling.valSphere`, `UnitaryDoubling.localFieldAddHaar`,
  `UnitaryDoubling.localFieldAddHaar_valBall`, `UnitaryDoubling.localFieldAddHaar_valSphere`.
* `UnitaryDoubling.scaleAddChar`, `UnitaryDoubling.IsSmoothAddChar`,
  `UnitaryDoubling.addCharCond`, `UnitaryDoubling.addCharCond_scaleAddChar`,
  `UnitaryDoubling.addCharCond_inv`.
* `UnitaryDoubling.IsUnramifiedChar`, `UnitaryDoubling.frobEigenval`,
  `UnitaryDoubling.charConductor`, `UnitaryDoubling.tateEulerFactor`,
  `UnitaryDoubling.tateEulerFactor_ne_zero_of_re_pos`, `UnitaryDoubling.tateEulerFactor_conj`.

## References

* Patrick Erik Bradley, Ángel Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic
  analytic manifold*, arXiv:2511.20631 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace UnitaryDoubling

open TauCeti
open scoped MeasureTheory NNReal ENNReal ValuativeRel Pointwise Topology

/-! ### 1. Valuation Balls, Spheres, and Normalized Additive Haar Measure -/

section ValuationBallsAndHaar
universe u

/-- Valuation ball $\mathfrak{p}_F^n = \{x \in F \mid x = 0 \lor v_F(x) \ge n\}$. -/
def valBall (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℤ) : Set F :=
  {x : F | x = 0 ∨ WithZero.exp n ≤ normalizedValuationWithZero F x}

/-- Valuation sphere $\{x \in F \mid v_F(x) = n\} = \mathfrak{p}_F^n \setminus
\mathfrak{p}_F^{n+1}$. -/
def valSphere (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℤ) : Set F :=
  {x : F | normalizedValuationWithZero F x = WithZero.exp n}

private lemma isCompact_integer (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : IsCompact (𝒪[F] : Set F) := by
  rw [show (𝒪[F] : Set F) = Set.range ((↑) : 𝒪[F] → F) by ext x; simp]
  exact isCompact_range continuous_subtypeVal

private noncomputable def integerPositiveCompacts (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    TopologicalSpace.PositiveCompacts F where
  carrier := (𝒪[F] : Set F)
  isCompact' := isCompact_integer F
  interior_nonempty' := by
    rw [(Valuation.isOpen_integer (R := F)).interior_eq]; exact ⟨0, (𝒪[F]).zero_mem⟩

/-- The normalized additive Haar measure on $F$ satisfying $\mu_F(\mathcal{O}_F) = 1$. -/
noncomputable def localFieldAddHaar (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] :
    MeasureTheory.Measure F :=
  MeasureTheory.Measure.addHaarMeasure (integerPositiveCompacts F)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem one_lt_residueCard_real : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by
  have h1 : 1 < Nat.card 𝓀[F] := Finite.one_lt_card; exact_mod_cast h1

@[simp, grind =] theorem mem_valBall_iff {n : ℤ} {x : F} :
    x ∈ valBall F n ↔ x = 0 ∨ WithZero.exp n ≤ normalizedValuationWithZero F x := by rfl

@[simp, grind =] theorem mem_valSphere_iff {n : ℤ} {x : F} :
    x ∈ valSphere F n ↔ normalizedValuationWithZero F x = WithZero.exp n := by rfl

theorem zero_mem_valBall (n : ℤ) : (0 : F) ∈ valBall F n := Or.inl rfl

theorem zero_notMem_valSphere (n : ℤ) : (0 : F) ∉ valSphere F n := by
  simp only [mem_valSphere_iff, map_zero]; exact WithZero.exp_ne_zero.symm

theorem mem_valBall_iff_le_toAdd {n : ℤ} {x : F} (hx : x ≠ 0) :
    x ∈ valBall F n ↔ n ≤ (normalizedValuation F (Units.mk0 x hx)).toAdd := by
  simp only [mem_valBall_iff, hx, false_or]
  have h1 : normalizedValuationWithZero F x =
      (normalizedValuation F (Units.mk0 x hx) : WithZero (Multiplicative ℤ)) := by
    simpa using normalizedValuationWithZero_coe (Units.mk0 x hx)
  rw [h1]; exact WithZero.coe_le_coe

theorem mem_valSphere_iff_toAdd_eq {n : ℤ} {x : F} (hx : x ≠ 0) :
    x ∈ valSphere F n ↔ (normalizedValuation F (Units.mk0 x hx)).toAdd = n := by
  simp only [mem_valSphere_iff]
  have h1 : normalizedValuationWithZero F x =
      (normalizedValuation F (Units.mk0 x hx) : WithZero (Multiplicative ℤ)) := by
    simpa using normalizedValuationWithZero_coe (Units.mk0 x hx)
  rw [h1]
  change (WithZero.coe (normalizedValuation F (Units.mk0 x hx)) : WithZero (Multiplicative ℤ)) =
      WithZero.coe (Multiplicative.ofAdd n) ↔ _
  rw [WithZero.coe_inj]
  exact ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ Multiplicative.toAdd.injective h⟩

@[simp] theorem valBall_zero : valBall F 0 = (𝒪[F] : Set F) := by
  ext x; by_cases hx : x = 0
  · subst hx; simp [(𝒪[F]).zero_mem]
  · rw [mem_valBall_iff_le_toAdd hx]
    simpa using (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx)).symm

theorem valBall_subset_of_le {m n : ℤ} (hmn : m ≤ n) : valBall F n ⊆ valBall F m := by
  rintro x (rfl | hle)
  · exact Or.inl rfl
  · exact Or.inr (le_trans (WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr hmn)) hle)

theorem valSphere_eq_sdiff (n : ℤ) : valSphere F n = valBall F n \ valBall F (n + 1) := by
  ext x; by_cases hx : x = 0
  · subst hx
    simp only [zero_notMem_valSphere, Set.mem_sdiff, zero_mem_valBall, not_true_eq_false, and_false]
  · rw [Set.mem_sdiff, mem_valSphere_iff_toAdd_eq hx, mem_valBall_iff_le_toAdd hx,
      mem_valBall_iff_le_toAdd hx]; omega

theorem mem_valSphere_iff_normalizedAbsoluteValue_eq {n : ℤ} {x : F} :
    x ∈ valSphere F n ↔ normalizedAbsoluteValue F x = (Nat.card 𝓀[F] : ℚ≥0) ^ (-n) := by
  by_cases hx : x = 0
  · subst hx; simp only [zero_notMem_valSphere, map_zero, false_iff]
    exact (zpow_ne_zero (-n) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).symm
  · rw [mem_valSphere_iff_toAdd_eq hx, normalizedAbsoluteValue_apply_ne_zero x hx]
    have hq_gt : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
      have h1 : 1 < Nat.card 𝓀[F] := Finite.one_lt_card; exact_mod_cast h1
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      have := StrictMono.injective (zpow_right_strictMono₀ hq_gt) h; omega⟩

theorem valBall_eq_smul_integer {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) (n : ℤ) :
    valBall F n = ((ϖ : F) ^ n) • (𝒪[F] : Set F) := by
  have hϖ_val := (isUniformizer_def (K := F) ϖ).mp hϖ
  ext x; by_cases hx : x = 0
  · subst hx; exact ⟨fun _ ↦ ⟨0, (𝒪[F]).zero_mem, mul_zero _⟩, fun _ ↦ zero_mem_valBall n⟩
  · rw [mem_valBall_iff_le_toAdd hx]; constructor
    · intro hle; set y : F := ((ϖ : F) ^ n)⁻¹ * x
      have hy_ne : y ≠ 0 := mul_ne_zero (inv_ne_zero (zpow_ne_zero n ϖ.ne_zero)) hx
      have hy_unit : Units.mk0 y hy_ne = ϖ ^ (-n) * Units.mk0 x hx := by ext; simp [y, zpow_neg]
      have hy_mem : y ∈ (𝒪[F] : Set F) := by
        have hval : (normalizedValuation F (Units.mk0 y hy_ne)).toAdd =
            -n + (normalizedValuation F (Units.mk0 x hx)).toAdd := by
          rw [hy_unit, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ_val (-n),
            toAdd_mul, toAdd_ofAdd]
        simpa using (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 y hy_ne)).mpr
          (by omega)
      exact ⟨y, hy_mem, by simp [y, mul_inv_cancel_left₀ (zpow_ne_zero n ϖ.ne_zero)]⟩
    · rintro ⟨y, hy_mem, hxy⟩; simp only [smul_eq_mul] at hxy; subst hxy
      have hy_ne : y ≠ 0 := right_ne_zero_of_mul hx
      have hnn : 0 ≤ (normalizedValuation F (Units.mk0 y hy_ne)).toAdd := by
        simpa using (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 y hy_ne)).mp hy_mem
      have hprod : Units.mk0 ((ϖ : F) ^ n * y) hx = ϖ ^ n * Units.mk0 y hy_ne := by ext; simp
      rw [hprod, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ_val n, toAdd_mul, toAdd_ofAdd]
      omega

theorem isOpen_valBall (n : ℤ) : IsOpen (valBall F n) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := F); rw [valBall_eq_smul_integer hϖ n]
  exact isOpenMap_smul₀ (zpow_ne_zero n ϖ.ne_zero) _ Valuation.isOpen_integer

theorem isCompact_valBall (n : ℤ) : IsCompact (valBall F n) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := F); rw [valBall_eq_smul_integer hϖ n]
  exact (isCompact_integer F).smul _

theorem add_mem_valBall {n : ℤ} {x y : F} (hx : x ∈ valBall F n) (hy : y ∈ valBall F n) :
    x + y ∈ valBall F n := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := F); rw [valBall_eq_smul_integer hϖ n] at hx hy ⊢
  rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
  exact ⟨a + b, (𝒪[F]).add_mem ha hb, by simp [smul_eq_mul, mul_add]⟩

theorem neg_mem_valBall {n : ℤ} {x : F} (hx : x ∈ valBall F n) : -x ∈ valBall F n := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := F); rw [valBall_eq_smul_integer hϖ n] at hx ⊢
  rcases hx with ⟨a, ha, rfl⟩; exact ⟨-a, (𝒪[F]).neg_mem ha, by simp [smul_eq_mul]⟩

theorem sub_mem_valBall {n : ℤ} {x y : F} (hx : x ∈ valBall F n) (hy : y ∈ valBall F n) :
    x - y ∈ valBall F n := by rw [sub_eq_add_neg]; exact add_mem_valBall hx (neg_mem_valBall hy)

theorem mul_mem_valBall {m n : ℤ} {x y : F} (hx : x ∈ valBall F m) (hy : y ∈ valBall F n) :
    x * y ∈ valBall F (m + n) := by
  by_cases hxy : x * y = 0
  · rw [hxy]; exact zero_mem_valBall _
  · have hx0 := left_ne_zero_of_mul hxy; have hy0 := right_ne_zero_of_mul hxy
    rw [mem_valBall_iff_le_toAdd hx0] at hx; rw [mem_valBall_iff_le_toAdd hy0] at hy
    rw [mem_valBall_iff_le_toAdd hxy]
    have hprod : Units.mk0 (x * y) hxy = Units.mk0 x hx0 * Units.mk0 y hy0 := by ext; rfl
    rw [hprod, map_mul, toAdd_mul]; omega

theorem valBall_natCast_eq_image_maximalIdeal_pow (n : ℕ) :
    valBall F (n : ℤ) = ((↑) : 𝒪[F] → F) '' ((𝓂[F] ^ n : Ideal 𝒪[F]) : Set 𝒪[F]) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := F)
  obtain ⟨π, hπ_irr, hπ_eq⟩ := (isUniformizer_iff_exists_irreducible (K := F) ϖ).mp hϖ
  rw [valBall_eq_smul_integer hϖ (n : ℤ), zpow_natCast, ← hπ_eq,
    Irreducible.image_maximalIdeal_pow_eq_smul hπ_irr n]

instance instIsAddHaarMeasureLocalFieldAddHaar [MeasurableSpace F] [BorelSpace F] :
    (localFieldAddHaar F).IsAddHaarMeasure :=
  MeasureTheory.Measure.isAddHaarMeasure_addHaarMeasure (integerPositiveCompacts F)

@[simp] theorem localFieldAddHaar_integer [MeasurableSpace F] [BorelSpace F] :
    localFieldAddHaar F (𝒪[F] : Set F) = 1 := MeasureTheory.Measure.addHaarMeasure_self

private lemma distribHaarChar_uniformizer [MeasurableSpace F] [BorelSpace F]
    {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    MeasureTheory.distribHaarChar F ϖ = (Nat.card 𝓀[F] : ℝ≥0)⁻¹ := by
  set μ := localFieldAddHaar F; have h1 : μ (𝒪[F] : Set F) = 1 := localFieldAddHaar_integer
  have h_meas : MeasurableSet ((ϖ : F) • (𝒪[F] : Set F)) := by
    rw [← zpow_one (ϖ : F), ← valBall_eq_smul_integer hϖ 1]; exact (isOpen_valBall 1).measurableSet
  obtain ⟨π, hπ_irr, hπ_eq⟩ := (isUniformizer_iff_exists_irreducible (K := F) ϖ).mp hϖ
  have h_ideal : ((↑) : 𝒪[F] → F) '' ((𝓂[F] : Ideal 𝒪[F]) : Set 𝒪[F]) =
      (ϖ : F) • (𝒪[F] : Set F) := by
    simpa [pow_one, hπ_eq] using Irreducible.image_maximalIdeal_pow_eq_smul hπ_irr 1
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  let rep : 𝓀[F] → 𝒪[F] := fun r ↦ Classical.choose (Ideal.Quotient.mk_surjective r)
  have hrep : ∀ r : 𝓀[F], Ideal.Quotient.mk 𝓂[F] (rep r) = r :=
    fun r ↦ Classical.choose_spec (Ideal.Quotient.mk_surjective r)
  let coset : 𝓀[F] → Set F := fun r ↦ ((rep r : 𝒪[F]) : F) +ᵥ ((ϖ : F) • (𝒪[F] : Set F))
  have h_union : (𝒪[F] : Set F) = ⋃ r : 𝓀[F], coset r := by
    ext x; constructor
    · intro hx; set r := Ideal.Quotient.mk 𝓂[F] ⟨x, hx⟩
      refine Set.mem_iUnion.mpr ⟨r, ((⟨x, hx⟩ - rep r : 𝒪[F]) : F), ?_, by simp [vadd_eq_add]⟩
      rw [← h_ideal]; exact ⟨⟨x, hx⟩ - rep r, Ideal.Quotient.eq.mp (hrep r).symm, rfl⟩
    · intro hx; rcases Set.mem_iUnion.mp hx with ⟨r, y, hy, rfl⟩
      rw [← h_ideal] at hy; rcases hy with ⟨z, _, rfl⟩; exact (𝒪[F]).add_mem
          (rep r).property z.property
  have h_disj : Pairwise (Function.onFun Disjoint coset) := by
    intro r₁ r₂ hne; rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩; rw [← h_ideal] at hy₁ hy₂
    rcases hy₁ with ⟨z₁, hz₁, rfl⟩; rcases hy₂ with ⟨z₂, hz₂, rfl⟩
    have hq := congrArg (Ideal.Quotient.mk 𝓂[F])
      (Subtype.ext (by simpa [vadd_eq_add] using hxy.symm) : rep r₁ + z₁ = rep r₂ + z₂)
    rw [map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz₁,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz₂, add_zero, add_zero, hrep, hrep] at hq
    exact hne hq
  have h_sum : μ (𝒪[F] : Set F) = ∑ r : 𝓀[F], μ (coset r) := by
    rw [h_union, MeasureTheory.measure_iUnion h_disj fun r ↦ h_meas.const_vadd _, tsum_fintype]
  have h_each : ∀ r : 𝓀[F], μ (coset r) = μ ((ϖ : F) • (𝒪[F] : Set F)) := fun r ↦ by
    have hpre : coset r = (fun y : F ↦ -((rep r : 𝒪[F]) : F) + y) ⁻¹'
        ((ϖ : F) • (𝒪[F] : Set F)) := by
      ext y; simp only [coset, Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_preimage, vadd_eq_add]
    rw [hpre]; exact MeasureTheory.measure_preimage_add μ _ _
  simp only [h_each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_sum
  rw [← Nat.card_eq_fintype_card, h1] at h_sum
  have hq_ne0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hμϖ : μ ((ϖ : F) • (𝒪[F] : Set F)) = (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹ := by
    have hmul := congrArg ((Nat.card 𝓀[F] : ℝ≥0∞)⁻¹ * ·) h_sum.symm
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hq_ne0 (ENNReal.natCast_ne_top _),
      one_mul, mul_one] at hmul
  exact MeasureTheory.distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) (g := ϖ)
    (s := (𝒪[F] : Set F)) (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact ENNReal.one_ne_top)
    (r := (Nat.card 𝓀[F] : ℝ≥0)⁻¹) (by
      rw [h1, mul_one, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
        ENNReal.coe_natCast]; exact hμϖ)

/-- Haar measure of any valuation ball: $\mu_F(\mathfrak{p}_F^n) = q_F^{-n}$. -/
theorem localFieldAddHaar_valBall [MeasurableSpace F] [BorelSpace F] (n : ℤ) :
    localFieldAddHaar F (valBall F n) = (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-n) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := F)
  have hsmul : valBall F n = (ϖ ^ n : Fˣ) • (𝒪[F] : Set F) := by
    rw [valBall_eq_smul_integer hϖ n]
    ext x; simp [Set.mem_smul_set, Units.smul_def, Units.val_zpow_eq_zpow_val]
  rw [hsmul, ← MeasureTheory.distribHaarChar_mul (μ := localFieldAddHaar F) (ϖ ^ n) (𝒪[F] : Set F),
    localFieldAddHaar_integer, mul_one, map_zpow, distribHaarChar_uniformizer hϖ,
    inv_zpow', zpow_neg, ← zpow_neg,
    ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast]

/-- Haar measure of any valuation sphere: $\mu_F(\{v_F(x)=n\}) = (1 - q_F^{-1}) q_F^{-n}$. -/
theorem localFieldAddHaar_valSphere [MeasurableSpace F] [BorelSpace F] (n : ℤ) :
    localFieldAddHaar F (valSphere F n) =
      (1 - (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹) * (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-n) := by
  have hq_ne0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq_top : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [valSphere_eq_sdiff, MeasureTheory.measure_sdiff (valBall_subset_of_le (by omega))
    (isOpen_valBall (n + 1)).nullMeasurableSet
    (by rw [localFieldAddHaar_valBall]; exact ENNReal.zpow_ne_top hq_ne0 hq_top (-(n + 1))),
    localFieldAddHaar_valBall, localFieldAddHaar_valBall,
    show (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-(n + 1)) =
      (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹ * (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-n) by
        rw [show -(n + 1) = (-1 : ℤ) + (-n) by ring, ENNReal.zpow_add hq_ne0 hq_top, zpow_neg_one],
    ENNReal.sub_mul (fun _ _ ↦ ENNReal.zpow_ne_top hq_ne0 hq_top (-n)), one_mul]
end ValuationBallsAndHaar

/-! ### 2. Smooth Unitary Additive Characters and Conductor -/

section SmoothAddChar
universe u

/-- The scaled additive character $\psi_a(x) = \psi(ax)$. -/
def scaleAddChar {F : Type u} [Field F] (a : F) (ψ : AddChar F ℂ) : AddChar F ℂ where
  toFun x := ψ (a * x)
  map_zero_eq_one' := by simp [ψ.map_zero_eq_one]
  map_add_eq_mul' x y := by rw [mul_add, ψ.map_add_eq_mul]

@[simp, grind =] theorem scaleAddChar_apply {F : Type u} [Field F] (a : F) (ψ : AddChar F ℂ)
    (x : F) : scaleAddChar a ψ x = ψ (a * x) := by rfl

@[simp] theorem scaleAddChar_one {F : Type u} [Field F] (ψ : AddChar F ℂ) :
    scaleAddChar (1 : F) ψ = ψ := by ext x; simp

theorem scaleAddChar_mul {F : Type u} [Field F] (a b : F) (ψ : AddChar F ℂ) :
    scaleAddChar a (scaleAddChar b ψ) = scaleAddChar (b * a) ψ := by ext x; simp [mul_assoc]

@[simp] theorem scaleAddChar_neg_one_eq_inv {F : Type u} [Field F] (ψ : AddChar F ℂ) :
    scaleAddChar (-1 : F) ψ = ψ⁻¹ := by
  ext x; simp only [scaleAddChar_apply, neg_one_mul, AddChar.inv_apply, ψ.map_neg_eq_inv]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma exists_pow_norm_sub_one_ge_one {z : ℂ} (hz1 : ‖z‖ = 1) (hne : z ≠ 1) :
    ∃ m : ℕ, 1 ≤ ‖z ^ m - 1‖ := by
  by_contra h; push Not at h
  have hstep : ∀ w : ℂ, ‖w‖ = 1 → ‖w - 1‖ < 1 → (3 / 2 : ℝ) * ‖w - 1‖ ≤ ‖w ^ 2 - 1‖ := by
    intro w hw1 hwlt
    have hpar : ‖w + 1‖ ^ 2 + ‖w - 1‖ ^ 2 = 4 := by
      have h3 : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw1, one_pow]
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero] at h3 ⊢; nlinarith
    have hplus : (3 / 2 : ℝ) ≤ ‖w + 1‖ := by nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
    rw [show w ^ 2 - 1 = (w + 1) * (w - 1) by ring, norm_mul]; nlinarith [norm_nonneg (w - 1)]
  have hpow : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ (2 ^ k) - 1‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hstep (z ^ (2 ^ k)) (by rw [norm_pow, hz1, one_pow]) (h (2 ^ k))
      rw [← pow_mul, ← pow_succ] at hs; rw [pow_succ']; nlinarith
  have hz_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖z - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  linarith [hpow k, h (2 ^ k), (div_lt_iff₀ hz_pos).mp hk]

/-- A nontrivial continuous unitary additive character $\psi : F \to \mathbb{C}^\times$. -/
@[expose] def IsSmoothAddChar (ψ : AddChar F ℂ) : Prop :=
  Continuous ψ ∧ (∀ x : F, ‖ψ x‖ = 1) ∧ ∃ x : F, ψ x ≠ 1

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- Unfolding lemma for `IsSmoothAddChar`. -/
theorem isSmoothAddChar_iff {ψ : AddChar F ℂ} :
    IsSmoothAddChar ψ ↔ Continuous ψ ∧ (∀ x : F, ‖ψ x‖ = 1) ∧ ∃ x : F, ψ x ≠ 1 := Iff.rfl

/-- Every smooth unitary additive character has an exact conductor $c \in \mathbb{Z}$. -/
theorem IsSmoothAddChar.exists_cond {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ) :
    ∃ c : ℤ, (∀ x ∈ valBall F c, ψ x = 1) ∧ ∃ x₀ ∈ valBall F (c - 1), ψ x₀ ≠ 1 := by
  rcases hψ with ⟨hcont, hnorm, x₁, hx₁⟩
  have hnhds : ψ ⁻¹' Metric.ball (1 : ℂ) 1 ∈ 𝓝 (0 : F) :=
    hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp [ψ.map_zero_eq_one]))
  obtain ⟨k, -, hk⟩ := TauCeti.hasBasis_nhds_zero_maximalIdeal_pow (K := F).mem_iff.mp hnhds
  rw [← valBall_natCast_eq_image_maximalIdeal_pow] at hk
  have htriv_k : ∀ x ∈ valBall F (k : ℤ), ψ x = 1 := fun x hx ↦ by
    have hmx : ∀ m : ℕ, m • x ∈ valBall F (k : ℤ) := fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [succ_nsmul]; exact add_mem_valBall ih hx
    by_contra hne; obtain ⟨m, hm⟩ := exists_pow_norm_sub_one_ge_one (hnorm x) hne
    have hlt : ‖ψ (m • x) - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hk (hmx m)
    rw [AddChar.map_nsmul_eq_pow] at hlt; linarith
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₁ (by rw [h0, ψ.map_zero_eq_one])
  set m₀ : ℤ := (normalizedValuation F (Units.mk0 x₁ hx₁_ne)).toAdd
  have hx₁_mem : x₁ ∈ valBall F m₀ := (mem_valBall_iff_le_toAdd hx₁_ne).mpr le_rfl
  have hm₀_lt : m₀ < (k : ℤ) := by
    by_contra hge; push Not at hge; exact hx₁ (htriv_k x₁ (valBall_subset_of_le hge hx₁_mem))
  have hex : ∃ d : ℕ, ∀ x ∈ valBall F (m₀ + (d : ℤ)), ψ x = 1 :=
    ⟨((k : ℤ) - m₀).toNat, by rwa [show m₀ + (((k : ℤ) - m₀).toNat : ℤ) = (k : ℤ) by omega]⟩
  classical
  set d := Nat.find hex
  have hd_spec : ∀ x ∈ valBall F (m₀ + (d : ℤ)), ψ x = 1 := Nat.find_spec hex
  have hd_pos : 0 < d := by
    by_contra hd0; have hd_eq : d = 0 := by omega
    rw [hd_eq, Nat.cast_zero, add_zero] at hd_spec; exact hx₁ (hd_spec x₁ hx₁_mem)
  have hd_min : ¬ ∀ x ∈ valBall F (m₀ + ((d - 1 : ℕ) : ℤ)), ψ x = 1 := Nat.find_min hex (by omega)
  push Not at hd_min; rcases hd_min with ⟨x₀, hx₀_mem, hx₀_ne⟩
  exact ⟨m₀ + (d : ℤ), hd_spec, x₀,
    by rwa [show m₀ + (d : ℤ) - 1 = m₀ + ((d - 1 : ℕ) : ℤ) by omega], hx₀_ne⟩

/-- The conductor $c(\psi) \in \mathbb{Z}$ of a smooth additive character $\psi$. -/
noncomputable def addCharCond (ψ : AddChar F ℂ) : ℤ := by
  classical exact if h : IsSmoothAddChar ψ then Classical.choose h.exists_cond else 0

theorem addCharCond_spec {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ) :
    (∀ x ∈ valBall F (addCharCond ψ), ψ x = 1) ∧
      ∃ x₀ ∈ valBall F (addCharCond ψ - 1), ψ x₀ ≠ 1 := by
  classical simp only [addCharCond, dite_eq_left hψ]; exact Classical.choose_spec hψ.exists_cond

theorem addCharCond_eq_of_spec {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ) {c : ℤ}
    (htriv : ∀ x ∈ valBall F c, ψ x = 1) (hnontriv : ∃ x₀ ∈ valBall F (c - 1), ψ x₀ ≠ 1) :
    addCharCond ψ = c := by
  obtain ⟨h1, x₁, hx₁_mem, hx₁_ne⟩ := addCharCond_spec hψ
  rcases hnontriv with ⟨x₀, hx₀_mem, hx₀_ne⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hx₀_ne (h1 x₀ (valBall_subset_of_le (by omega) hx₀_mem))
  · exact hx₁_ne (htriv x₁ (valBall_subset_of_le (by omega) hx₁_mem))

theorem isSmoothAddChar_scaleAddChar {a : F} (ha : a ≠ 0) {ψ : AddChar F ℂ}
    (hψ : IsSmoothAddChar ψ) : IsSmoothAddChar (scaleAddChar a ψ) := by
  rcases hψ with ⟨hcont, hnorm, x, hx⟩
  exact ⟨hcont.comp (continuous_const_mul a), fun y ↦ hnorm (a * y), a⁻¹ * x,
    by simpa [mul_inv_cancel_left₀ ha] using hx⟩

theorem isSmoothAddChar_inv {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ) : IsSmoothAddChar ψ⁻¹ := by
  rw [← scaleAddChar_neg_one_eq_inv]
  exact isSmoothAddChar_scaleAddChar (neg_ne_zero.mpr one_ne_zero) hψ

/-- Conductor scaling law: $c(\psi_a) = c(\psi) - v_F(a)$ for every $a \in F^\times$. -/
theorem addCharCond_scaleAddChar (a : Fˣ) {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ) :
    addCharCond (scaleAddChar (a : F) ψ) = addCharCond ψ - (normalizedValuation F a).toAdd := by
  obtain ⟨htriv, x₀, hx₀_mem, hx₀_ne⟩ := addCharCond_spec hψ
  refine addCharCond_eq_of_spec (isSmoothAddChar_scaleAddChar a.ne_zero hψ) (fun x hx ↦ ?_) ?_
  · have ha_mem : (a : F) ∈ valBall F (normalizedValuation F a).toAdd :=
      (mem_valBall_iff_le_toAdd a.ne_zero).mpr (by simp)
    exact htriv _ (by simpa [add_sub_cancel] using mul_mem_valBall ha_mem hx)
  · refine ⟨(a : F)⁻¹ * x₀, ?_, by simpa [mul_inv_cancel_left₀ a.ne_zero] using hx₀_ne⟩
    have hainv : (a : F)⁻¹ ∈ valBall F (-(normalizedValuation F a).toAdd) := by
      rw [mem_valBall_iff_le_toAdd (inv_ne_zero a.ne_zero)]
      have hunit : Units.mk0 (a : F)⁻¹ (inv_ne_zero a.ne_zero) = a⁻¹ := by ext; simp
      rw [hunit, map_inv, toAdd_inv]
    have h := mul_mem_valBall hainv hx₀_mem
    rwa [show -(normalizedValuation F a).toAdd + (addCharCond ψ - 1) =
        addCharCond ψ - (normalizedValuation F a).toAdd - 1 by ring] at h

@[simp] theorem addCharCond_inv {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ) :
    addCharCond ψ⁻¹ = addCharCond ψ := by
  rw [← scaleAddChar_neg_one_eq_inv]
  have hv : (normalizedValuation F (-1 : Fˣ)).toAdd = 0 := by
    rw [normalizedValuation_neg, map_one, toAdd_one]
  simpa [hv] using addCharCond_scaleAddChar (-1 : Fˣ) hψ

theorem mem_valBall_addCharCond_of_forall_integer {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {a : F} (h : ∀ x ∈ (𝒪[F] : Set F), ψ (a * x) = 1) : a ∈ valBall F (addCharCond ψ) := by
  by_cases ha : a = 0
  · subst ha; exact zero_mem_valBall _
  · rw [mem_valBall_iff_le_toAdd ha]; by_contra hlt; push Not at hlt
    obtain ⟨_, x₀, hx₀_mem, hx₀_ne⟩ := addCharCond_spec hψ
    have hainv : a⁻¹ ∈ valBall F (-(normalizedValuation F (Units.mk0 a ha)).toAdd) := by
      rw [mem_valBall_iff_le_toAdd (inv_ne_zero ha)]
      have hunit : Units.mk0 a⁻¹ (inv_ne_zero ha) = (Units.mk0 a ha)⁻¹ := by ext; simp
      rw [hunit, map_inv, toAdd_inv]
    have hdiv : a⁻¹ * x₀ ∈ (𝒪[F] : Set F) := by
      rw [← valBall_zero]; exact valBall_subset_of_le (by omega) (mul_mem_valBall hainv hx₀_mem)
    exact hx₀_ne (by simpa [mul_inv_cancel_left₀ ha] using h (a⁻¹ * x₀) hdiv)
end SmoothAddChar

/-! ### 3. Multiplicative Characters, Conductor, and Local Tate Euler Factor -/

section MultiplicativeCharAndEuler
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma norm_one_conj_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : starRingEnd ℂ z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow]; simp)

private lemma circle_coe_ne_zero (z : Circle) : (z : ℂ) ≠ 0 := fun h0 ↦ by
  have := Circle.norm_coe z; rw [h0, norm_zero] at this; norm_num at this

/-- A character $\chi \in \widehat{F^\times}$ is unramified if it is trivial on $U_F^{(0)}$. -/
def IsUnramifiedChar (χ : PontryaginDual Fˣ) : Prop := ∀ u ∈ unitFiltration F 0, χ u = 1

@[simp, grind =] theorem isUnramifiedChar_iff {χ : PontryaginDual Fˣ} :
    IsUnramifiedChar χ ↔ ∀ u ∈ unitFiltration F 0, χ u = 1 := by rfl

theorem isUnramifiedChar_one : IsUnramifiedChar (1 : PontryaginDual Fˣ) := fun _ _ ↦ rfl

theorem isUnramifiedChar_inv_iff {χ : PontryaginDual Fˣ} :
    IsUnramifiedChar χ⁻¹ ↔ IsUnramifiedChar χ := by
  simp only [isUnramifiedChar_iff]
  exact ⟨fun h u hu ↦ inv_eq_one.mp (h u hu), fun h u hu ↦ by
    change (χ u)⁻¹ = 1; rw [h u hu, inv_one]⟩

theorem isUnramifiedChar_mul {χ₁ χ₂ : PontryaginDual Fˣ}
    (h₁ : IsUnramifiedChar χ₁) (h₂ : IsUnramifiedChar χ₂) : IsUnramifiedChar (χ₁ * χ₂) :=
  fun u hu ↦ by change χ₁ u * χ₂ u = 1; rw [h₁ u hu, h₂ u hu, mul_one]

theorem isUnramifiedChar_pow {χ : PontryaginDual Fˣ} (hχ : IsUnramifiedChar χ) (n : ℕ) :
    IsUnramifiedChar (χ ^ n) := by
  induction n with
  | zero => exact isUnramifiedChar_one
  | succ k ih => rw [pow_succ]; exact isUnramifiedChar_mul ih hχ

theorem IsUnramifiedChar.apply_neg_one {χ : PontryaginDual Fˣ} (hχ : IsUnramifiedChar χ) :
    χ (-1) = 1 := hχ (-1) (by rw [mem_unitFiltration_zero]; simp)

/-- The Frobenius eigenvalue $\chi(\varpi_F) \in \mathbb{C}$ evaluated at a fixed uniformizer. -/
noncomputable def frobEigenval (χ : PontryaginDual Fˣ) : ℂ :=
  (χ (Classical.choose (exists_isUniformizer (K := F))) : ℂ)

@[simp] theorem norm_frobEigenval (χ : PontryaginDual Fˣ) : ‖frobEigenval χ‖ = 1 :=
  Circle.norm_coe _

theorem frobEigenval_ne_zero (χ : PontryaginDual Fˣ) : frobEigenval χ ≠ 0 := circle_coe_ne_zero _

@[simp] theorem frobEigenval_one : frobEigenval (1 : PontryaginDual Fˣ) = 1 := by rfl

@[simp] theorem frobEigenval_inv (χ : PontryaginDual Fˣ) :
    frobEigenval χ⁻¹ = (frobEigenval χ)⁻¹ := by
  unfold frobEigenval
  change (((χ (Classical.choose (exists_isUniformizer (K := F))))⁻¹ : Circle) : ℂ) = _
  rw [Circle.coe_inv_eq_conj]; exact norm_one_conj_eq_inv (Circle.norm_coe _)

@[simp] theorem frobEigenval_mul (χ₁ χ₂ : PontryaginDual Fˣ) :
    frobEigenval (χ₁ * χ₂) = frobEigenval χ₁ * frobEigenval χ₂ := by rfl

theorem frobEigenval_eq_apply_uniformizer {χ : PontryaginDual Fˣ} (hχ : IsUnramifiedChar χ)
    {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) : frobEigenval χ = (χ ϖ : ℂ) := by
  set ϖ₀ := Classical.choose (exists_isUniformizer (K := F))
  have h1 : χ (ϖ₀ * ϖ⁻¹) = 1 := hχ _ (mul_inv_mem_unitFiltration_zero
    ((isUniformizer_def (K := F) ϖ₀).mp (Classical.choose_spec (exists_isUniformizer (K := F))))
    ((isUniformizer_def (K := F) ϖ).mp hϖ))
  rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact congrArg (fun z : Circle ↦ (z : ℂ)) h1

theorem apply_eq_frobEigenval_zpow {χ : PontryaginDual Fˣ} (hχ : IsUnramifiedChar χ) (x : Fˣ) :
    (χ x : ℂ) = frobEigenval χ ^ (normalizedValuation F x).toAdd := by
  set ϖ₀ := Classical.choose (exists_isUniformizer (K := F))
  have hϖ₀ := (isUniformizer_def (K := F) ϖ₀).mp
    (Classical.choose_spec (exists_isUniformizer (K := F)))
  have h1 : χ (x * ϖ₀ ^ (-(normalizedValuation F x).toAdd)) = 1 :=
    hχ _ (mul_zpow_neg_mem_unitFiltration_zero hϖ₀ x)
  rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at h1
  unfold frobEigenval; rw [h1]; exact Circle.coe_zpow (χ ϖ₀) (normalizedValuation F x).toAdd

theorem exists_unitFiltration_le_ker (χ : PontryaginDual Fˣ) :
    ∃ n : ℕ, ∀ u ∈ unitFiltration F n, χ u = 1 := by
  have hcont : Continuous (fun u : Fˣ ↦ (χ u : ℂ)) := continuous_subtypeVal.comp χ.continuous
  have hnhds : (fun u : Fˣ ↦ (χ u : ℂ)) ⁻¹' Metric.ball (1 : ℂ) 1 ∈ 𝓝 (1 : Fˣ) :=
    hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp))
  obtain ⟨n, -, hn⟩ := TauCeti.hasBasis_nhds_one_unitFiltration (K := F).mem_iff.mp hnhds
  refine ⟨n, fun u hu ↦ ?_⟩; by_contra hne
  obtain ⟨m, hm⟩ := exists_pow_norm_sub_one_ge_one (Circle.norm_coe (χ u))
    (fun hc ↦ hne (Subtype.ext hc))
  have hlt : ‖(χ (u ^ m) : ℂ) - 1‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hn ((unitFiltration F n).pow_mem hu m)
  rw [map_pow, Circle.coe_pow] at hlt; linarith

/-- The conductor exponent $f(\chi) \in \mathbb{N}$ of $\chi \in \widehat{F^\times}$. -/
noncomputable def charConductor (χ : PontryaginDual Fˣ) : ℕ := by
  classical exact Nat.find (exists_unitFiltration_le_ker χ)

theorem charConductor_spec (χ : PontryaginDual Fˣ) :
    ∀ u ∈ unitFiltration F (charConductor χ), χ u = 1 := by
  classical exact Nat.find_spec (exists_unitFiltration_le_ker χ)

theorem charConductor_eq_zero_iff (χ : PontryaginDual Fˣ) :
    charConductor χ = 0 ↔ IsUnramifiedChar χ := by
  classical exact ⟨fun h u hu ↦ charConductor_spec χ u (h ▸ hu),
    fun h ↦ Nat.eq_zero_of_le_zero (Nat.find_min' (exists_unitFiltration_le_ker χ) h)⟩

theorem exists_unitFiltration_pred_ne_one {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ) :
    ∃ u ∈ unitFiltration F (charConductor χ - 1), χ u ≠ 1 := by
  classical
  unfold charConductor at hf ⊢
  have hmin : ¬ ∀ u ∈ unitFiltration F (Nat.find (exists_unitFiltration_le_ker χ) - 1), χ u = 1 :=
    Nat.find_min (exists_unitFiltration_le_ker χ) (by omega)
  push Not at hmin; exact hmin

theorem charConductor_eq_of_spec {χ : PontryaginDual Fˣ} {n : ℕ}
    (htriv : ∀ u ∈ unitFiltration F n, χ u = 1)
    (hmin : 1 ≤ n → ∃ u ∈ unitFiltration F (n - 1), χ u ≠ 1) : charConductor χ = n := by
  classical
  have hle : charConductor χ ≤ n := Nat.find_min' (exists_unitFiltration_le_ker χ) htriv
  by_contra hne; obtain ⟨u, hu_mem, hu_ne⟩ := hmin (by omega)
  exact hu_ne (charConductor_spec χ u (unitFiltration_antitone (by omega) hu_mem))

@[simp] theorem charConductor_inv (χ : PontryaginDual Fˣ) :
    charConductor χ⁻¹ = charConductor χ := by
  refine charConductor_eq_of_spec (fun u hu ↦ ?_) (fun hf ↦ ?_)
  · change (χ u)⁻¹ = 1; rw [charConductor_spec χ u hu, inv_one]
  · obtain ⟨u, hu_mem, hu_ne⟩ := exists_unitFiltration_pred_ne_one hf
    exact ⟨u, hu_mem, fun h ↦ hu_ne (inv_eq_one.mp h)⟩

/-- Local Tate Euler factor $L_F(s, \chi) = (1 - \chi(\varpi_F) q_F^{-s})^{-1}$ for unramified
$\chi$, and $1$ for ramified $\chi$. -/
noncomputable def tateEulerFactor (χ : PontryaginDual Fˣ) (s : ℂ) : ℂ := by
  classical
  exact if IsUnramifiedChar χ then (1 - frobEigenval χ * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ else 1

theorem tateEulerFactor_of_isUnramified {χ : PontryaginDual Fˣ} (hχ : IsUnramifiedChar χ)
    (s : ℂ) : tateEulerFactor χ s = (1 - frobEigenval χ * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  classical unfold tateEulerFactor; split_ifs; rfl

theorem tateEulerFactor_of_not_isUnramified {χ : PontryaginDual Fˣ} (hχ : ¬IsUnramifiedChar χ)
    (s : ℂ) : tateEulerFactor χ s = 1 := by
  classical unfold tateEulerFactor; split_ifs; rfl

theorem tateEulerFactor_ne_zero_of_re_pos (χ : PontryaginDual Fˣ) {s : ℂ} (hs : 0 < s.re) :
    tateEulerFactor χ s ≠ 0 := by
  by_cases hχ : IsUnramifiedChar χ
  · rw [tateEulerFactor_of_isUnramified hχ]; refine inv_ne_zero fun h0 ↦ ?_
    have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h0).symm
    rw [norm_mul, norm_frobEigenval, one_mul, norm_one,
      Complex.norm_natCast_cpow_of_pos Nat.card_pos] at hnorm
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard_real (F := F))
      (show (-s).re < 0 by rw [Complex.neg_re]; linarith)]
  · rw [tateEulerFactor_of_not_isUnramified hχ]; exact one_ne_zero

theorem tateEulerFactor_conj (χ : PontryaginDual Fˣ) (s : ℂ) :
    starRingEnd ℂ (tateEulerFactor χ s) = tateEulerFactor χ⁻¹ (starRingEnd ℂ s) := by
  by_cases hχ : IsUnramifiedChar χ
  · rw [tateEulerFactor_of_isUnramified hχ,
      tateEulerFactor_of_isUnramified (isUnramifiedChar_inv_iff.mpr hχ),
      map_inv₀, map_sub, map_one, map_mul]
    congr 3
    · rw [frobEigenval_inv]; exact norm_one_conj_eq_inv (norm_frobEigenval χ)
    · have hq : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      rw [← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
        ← Complex.exp_conj, map_mul, map_neg, ← Complex.ofReal_log hq.le, Complex.conj_ofReal]
  · rw [tateEulerFactor_of_not_isUnramified hχ,
      tateEulerFactor_of_not_isUnramified (fun h ↦ hχ (isUnramifiedChar_inv_iff.mp h)), map_one]

theorem tateEulerFactor_padic_one (p : ℕ) [Fact p.Prime] (s : ℂ) :
    tateEulerFactor (1 : PontryaginDual ℚ_[p]ˣ) s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [tateEulerFactor_of_isUnramified isUnramifiedChar_one, frobEigenval_one, one_mul,
    Padic.natCard_residueField]
end MultiplicativeCharAndEuler

end UnitaryDoubling
