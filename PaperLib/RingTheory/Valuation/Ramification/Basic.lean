module

public import PaperLib.RingTheory.Valuation.FundamentalInequality
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Valuation Extensions, Ramification Index, Residue Degree, and the Fundamental Inequality

This module develops the value-group embedding, ramification index, residue-field homomorphism,
inertia degree, and the fundamental inequality `e(L / K) * f(L / K) ≤ [L : K]` for arbitrary
compatible extensions `hAB : B.comap (algebraMap K L) = A` of valuation subrings across field
extensions `L / K` (no discrete-valuation, rank-one, separability, or Henselian restriction):

1. **Value-group unit embedding**: `ValuationSubring.mapValueGroupUnits` (strictly monotone,
   injective, functorial in scalar towers `K → L → M`).
2. **Ramification index**: `ValuationSubring.extRamificationIndex` (subgroup index of the range)
   with identity law, surjectivity criteria, tower multiplicativity, `AlgEquiv` invariance, and
   bridge `extRamificationIndex_eq_ramificationIndex` to `FundamentalInequality.ramificationIndex`.
3. **Residue-field map and inertia degree**: `ValuationSubring.residueFieldMap` via
   `IsLocalRing.ResidueField.map` + `ValuationSubring.isLocalHom_restrict`, equivalences across
   equal / `RingEquiv`-related / `AlgEquiv`-related valuation subrings, and
   `ValuationSubring.inertiaDegree` with identity law, surjectivity criterion, tower
   multiplicativity, `AlgEquiv` invariance, and bridge `inertiaDegree_eq_residueDegree`.
4. **Fundamental inequality**: ultrametric coset-residue linear independence
   (`linearIndependent_mul_of_quotient_of_residue`), delegated to
   `PaperLib.RingTheory.Valuation.FundamentalInequality`, finiteness of the value-group quotient
   and residue extension, positivity of `e` and `f`, and `e * f ≤ [L : K]`.
5. **Concrete nontrivial witnesses**: quadratic extensions of `ℚ` with nontrivial `p`-adic
   valuations realizing `(e = 1, f = 2)` (`3`-adic on `ℚ(i)`) and `(e = 2, f = 1)` (`2`-adic on
   `ℚ(√2)`).

## Main declarations

* `ValuationSubring.comap_algebraMap_self`, `ValuationSubring.valuation_algebraMap_le_iff`,
  `ValuationSubring.valuation_algebraMap_lt_iff`, `ValuationSubring.valuation_algebraMap_eq_iff`,
  `ValuationSubring.mapValueGroupUnits`, `ValuationSubring.mapValueGroupUnits_def`,
  `ValuationSubring.coe_mapValueGroupUnits_mk0`, `ValuationSubring.mapValueGroupUnits_mk0`,
  `ValuationSubring.mapValueGroupUnits_le_iff`, `ValuationSubring.mapValueGroupUnits_lt_iff`,
  `ValuationSubring.mapValueGroupUnits_strictMono`, `ValuationSubring.mapValueGroupUnits_injective`,
  `ValuationSubring.mapValueGroupUnits_self`, `ValuationSubring.mapValueGroupUnits_comp`.
* `ValuationSubring.extRamificationIndex`, `ValuationSubring.extRamificationIndex_def`,
  `ValuationSubring.extRamificationIndex_eq_ramificationIndex`,
  `ValuationSubring.extRamificationIndex_self`,
  `ValuationSubring.extRamificationIndex_eq_one_iff_surjective`,
  `ValuationSubring.extRamificationIndex_eq_one_iff_forall_exists_valuation_eq`,
  `ValuationSubring.extRamificationIndex_tower`,
  `ValuationSubring.extRamificationIndex_eq_of_algEquiv`.
* `ValuationSubring.restrictAlgebraMap`, `ValuationSubring.residueFieldMap`,
  `ValuationSubring.residueFieldMap_def`, `ValuationSubring.residueFieldMap_residue`,
  `ValuationSubring.residueFieldMap_self`, `ValuationSubring.residueFieldMap_comp`,
  `ValuationSubring.residueFieldEquivOfEq`, `ValuationSubring.residueFieldEquivOfRingEquiv`,
  `ValuationSubring.residueFieldEquivOfAlgEquiv`, `ValuationSubring.inertiaDegree`,
  `ValuationSubring.inertiaDegree_def`, `ValuationSubring.inertiaDegree_eq_residueDegree`,
  `ValuationSubring.inertiaDegree_self`,
  `ValuationSubring.inertiaDegree_eq_one_iff_surjective`, `ValuationSubring.inertiaDegree_tower`,
  `ValuationSubring.inertiaDegree_eq_of_algEquiv`.
* `ValuationSubring.valuation_sum_eq_algebraMap_of_residue_linearIndependent`,
  `ValuationSubring.linearIndependent_mul_of_quotient_of_residue`,
  `ValuationSubring.finite_valueGroup_quotient`,
  `ValuationSubring.finiteDimensional_residueField_of_comap_eq`,
  `ValuationSubring.extRamificationIndex_pos`, `ValuationSubring.inertiaDegree_pos`,
  `ValuationSubring.extRamificationIndex_le_finrank`, `ValuationSubring.inertiaDegree_le_finrank`,
  `ValuationSubring.extRamificationIndex_mul_inertiaDegree_le_finrank`,
  `ValuationSubring.intermediateField_eq_top_of_finrank_eq`.
* `ValuationSubring.exists_unramified_quadratic_witness`,
  `ValuationSubring.exists_totally_ramified_quadratic_witness`.
-/

@[expose] public section

open IsLocalRing Polynomial WithZero
open scoped IntermediateField

namespace ValuationSubring

/-! ### 1. Value-Group Unit Embedding Along Compatible Valuation Extensions -/

section ValueGroupUnits

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}

/-- Pullback of a valuation subring along `algebraMap K K = RingHom.id K` is itself. -/
theorem comap_algebraMap_self (A : ValuationSubring K) :
    A.comap (algebraMap K K) = A := by
  ext; simp

/-- Compatibility of canonical valuations with `algebraMap K L` when `B.comap (algebraMap K L) = A`:
`B.valuation (algebraMap K L x) ≤ B.valuation (algebraMap K L y) ↔
A.valuation x ≤ A.valuation y`. -/
theorem valuation_algebraMap_le_iff (hAB : B.comap (algebraMap K L) = A) {x y : K} :
    B.valuation (algebraMap K L x) ≤ B.valuation (algebraMap K L y) ↔
      A.valuation x ≤ A.valuation y := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, nonpos_iff_eq_zero, map_eq_zero]
  · have hyL : algebraMap K L y ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hy
    rw [← div_le_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr hyL)),
      ← div_le_one₀ (pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr hy)),
      ← map_div₀, ← map_div₀ (A.valuation), ← map_div₀ (algebraMap K L),
      B.valuation_le_one_iff, A.valuation_le_one_iff, ← hAB, mem_comap]

/-- Strict inequality compatibility of canonical valuations along `algebraMap K L`. -/
theorem valuation_algebraMap_lt_iff (hAB : B.comap (algebraMap K L) = A) {x y : K} :
    B.valuation (algebraMap K L x) < B.valuation (algebraMap K L y) ↔
      A.valuation x < A.valuation y := by
  simpa only [not_le] using (valuation_algebraMap_le_iff hAB (x := y) (y := x)).not

/-- Equality compatibility of canonical valuations along `algebraMap K L`. -/
theorem valuation_algebraMap_eq_iff (hAB : B.comap (algebraMap K L) = A) {x y : K} :
    B.valuation (algebraMap K L x) = B.valuation (algebraMap K L y) ↔
      A.valuation x = A.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_algebraMap_le_iff hAB,
    valuation_algebraMap_le_iff hAB]

/-- Every element of `(A.ValueGroup)ˣ` is the canonical valuation of a unit of `K`. -/
theorem exists_units_valuation_eq (A : ValuationSubring K) (γ : (A.ValueGroup)ˣ) :
    ∃ u : Kˣ, Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr u.ne_zero) = γ := by
  obtain ⟨x, hx⟩ := A.valuation_surjective (γ : A.ValueGroup)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact γ.ne_zero (by simpa using hx.symm)
  exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩

/-- Canonical group homomorphism `(A.ValueGroup)ˣ →* (B.ValueGroup)ˣ` induced by a compatible
valuation extension `hAB : B.comap (algebraMap K L) = A`, sending the value of `x ∈ Kˣ` to the
value of `algebraMap K L x ∈ Lˣ`. -/
noncomputable def mapValueGroupUnits (hAB : B.comap (algebraMap K L) = A) :
    (A.ValueGroup)ˣ →* (B.ValueGroup)ˣ where
  toFun γ :=
    let u := (exists_units_valuation_eq A γ).choose
    Units.mk0 (B.valuation (algebraMap K L u))
      (B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr u.ne_zero))
  map_one' := by
    let u := (exists_units_valuation_eq A 1).choose
    have hu : A.valuation u = 1 := by
      have h := congrArg Units.val (exists_units_valuation_eq A 1).choose_spec
      simpa using h
    ext
    change B.valuation (algebraMap K L u) = 1
    rw [← B.valuation.map_one, ← (algebraMap K L).map_one, valuation_algebraMap_eq_iff hAB,
      map_one]
    exact hu
  map_mul' γ₁ γ₂ := by
    let u₁ := (exists_units_valuation_eq A γ₁).choose
    let u₂ := (exists_units_valuation_eq A γ₂).choose
    let u₁₂ := (exists_units_valuation_eq A (γ₁ * γ₂)).choose
    have hu₁₂ : A.valuation u₁₂ = A.valuation (u₁ * u₂) := by
      have h1 := congrArg Units.val (exists_units_valuation_eq A γ₁).choose_spec
      have h2 := congrArg Units.val (exists_units_valuation_eq A γ₂).choose_spec
      have h12 := congrArg Units.val (exists_units_valuation_eq A (γ₁ * γ₂)).choose_spec
      rw [Units.val_mul, ← h1, ← h2] at h12
      simpa [map_mul] using h12
    ext
    change B.valuation (algebraMap K L u₁₂) =
      B.valuation (algebraMap K L u₁) * B.valuation (algebraMap K L u₂)
    rw [← map_mul, ← map_mul, valuation_algebraMap_eq_iff hAB]
    exact hu₁₂

/-- Defining formula for `ValuationSubring.mapValueGroupUnits` on a unit `γ : (A.ValueGroup)ˣ`. -/
theorem mapValueGroupUnits_def (hAB : B.comap (algebraMap K L) = A) (γ : (A.ValueGroup)ˣ) :
    mapValueGroupUnits hAB γ =
      Units.mk0 (B.valuation (algebraMap K L (exists_units_valuation_eq A γ).choose))
        (B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr
          (exists_units_valuation_eq A γ).choose.ne_zero)) := rfl

/-- Evaluation of `mapValueGroupUnits hAB` on `Units.mk0 (A.valuation x) hx` as an element of
`B.ValueGroup`. -/
@[grind =]
theorem coe_mapValueGroupUnits_mk0 (hAB : B.comap (algebraMap K L) = A) {x : K}
    (hx : A.valuation x ≠ 0) :
    ((mapValueGroupUnits hAB (Units.mk0 (A.valuation x) hx) : (B.ValueGroup)ˣ) : B.ValueGroup) =
      B.valuation (algebraMap K L x) := by
  let γ : (A.ValueGroup)ˣ := Units.mk0 (A.valuation x) hx
  change B.valuation (algebraMap K L (exists_units_valuation_eq A γ).choose) =
    B.valuation (algebraMap K L x)
  rw [valuation_algebraMap_eq_iff hAB]
  have h := congrArg Units.val (exists_units_valuation_eq A γ).choose_spec
  simpa [γ] using h

/-- Unit-level evaluation of `mapValueGroupUnits hAB` on `Units.mk0 (A.valuation x) hx`. -/
@[simp]
theorem mapValueGroupUnits_mk0 (hAB : B.comap (algebraMap K L) = A) {x : K}
    (hx : A.valuation x ≠ 0) :
    mapValueGroupUnits hAB (Units.mk0 (A.valuation x) hx) =
      Units.mk0 (B.valuation (algebraMap K L x))
        (B.valuation.ne_zero_iff.mpr
          ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (A.valuation.ne_zero_iff.mp hx))) :=
  Units.ext (coe_mapValueGroupUnits_mk0 hAB hx)

/-- Order-embedding property of `mapValueGroupUnits hAB`:
`mapValueGroupUnits hAB γ₁ ≤ mapValueGroupUnits hAB γ₂ ↔ γ₁ ≤ γ₂`. -/
@[simp, grind =]
theorem mapValueGroupUnits_le_iff (hAB : B.comap (algebraMap K L) = A)
    {γ₁ γ₂ : (A.ValueGroup)ˣ} :
    mapValueGroupUnits hAB γ₁ ≤ mapValueGroupUnits hAB γ₂ ↔ γ₁ ≤ γ₂ := by
  obtain ⟨u₁, rfl⟩ := exists_units_valuation_eq A γ₁
  obtain ⟨u₂, rfl⟩ := exists_units_valuation_eq A γ₂
  rw [← Units.val_le_val, ← Units.val_le_val, coe_mapValueGroupUnits_mk0,
    coe_mapValueGroupUnits_mk0, Units.val_mk0, Units.val_mk0, valuation_algebraMap_le_iff hAB]

/-- Strict-order preservation equivalence for `mapValueGroupUnits hAB`. -/
@[simp, grind =]
theorem mapValueGroupUnits_lt_iff (hAB : B.comap (algebraMap K L) = A)
    {γ₁ γ₂ : (A.ValueGroup)ˣ} :
    mapValueGroupUnits hAB γ₁ < mapValueGroupUnits hAB γ₂ ↔ γ₁ < γ₂ := by
  simpa only [not_le] using (mapValueGroupUnits_le_iff hAB (γ₁ := γ₂) (γ₂ := γ₁)).not

/-- `mapValueGroupUnits hAB` is strictly monotone. -/
theorem mapValueGroupUnits_strictMono (hAB : B.comap (algebraMap K L) = A) :
    StrictMono (mapValueGroupUnits hAB) :=
  fun _ _ h ↦ (mapValueGroupUnits_lt_iff hAB).mpr h

/-- `mapValueGroupUnits hAB` is monotone. -/
theorem mapValueGroupUnits_monotone (hAB : B.comap (algebraMap K L) = A) :
    Monotone (mapValueGroupUnits hAB) :=
  (mapValueGroupUnits_strictMono hAB).monotone

/-- `mapValueGroupUnits hAB` is injective. -/
theorem mapValueGroupUnits_injective (hAB : B.comap (algebraMap K L) = A) :
    Function.Injective (mapValueGroupUnits hAB) :=
  (mapValueGroupUnits_strictMono hAB).injective

/-- Uniqueness of `mapValueGroupUnits hAB`: any group homomorphism `(A.ValueGroup)ˣ →*
(B.ValueGroup)ˣ` mapping `A.valuation x` to `B.valuation (algebraMap K L x)` equals
`mapValueGroupUnits hAB`. -/
theorem eq_mapValueGroupUnits_of_forall_mk0 (hAB : B.comap (algebraMap K L) = A)
    {f : (A.ValueGroup)ˣ →* (B.ValueGroup)ˣ}
    (hf : ∀ (x : K) (hx : A.valuation x ≠ 0),
      ((f (Units.mk0 (A.valuation x) hx) : (B.ValueGroup)ˣ) : B.ValueGroup) =
        B.valuation (algebraMap K L x)) :
    f = mapValueGroupUnits hAB := by
  ext γ
  obtain ⟨u, rfl⟩ := exists_units_valuation_eq A γ
  rw [hf, coe_mapValueGroupUnits_mk0]

/-- Identity law for `mapValueGroupUnits` on `K → K`. -/
@[simp]
theorem mapValueGroupUnits_self (A : ValuationSubring K)
    (hAA : A.comap (algebraMap K K) = A := comap_algebraMap_self A) :
    mapValueGroupUnits hAA = MonoidHom.id (A.ValueGroup)ˣ := by
  symm
  refine eq_mapValueGroupUnits_of_forall_mk0 hAA fun x hx ↦ ?_
  simp

/-- Composition law for `mapValueGroupUnits` across a scalar tower `K → L → M`. -/
theorem mapValueGroupUnits_comp [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A) :
    (mapValueGroupUnits hBC).comp (mapValueGroupUnits hAB) = mapValueGroupUnits hAC := by
  refine eq_mapValueGroupUnits_of_forall_mk0 hAC fun x hx ↦ ?_
  rw [MonoidHom.comp_apply, mapValueGroupUnits_mk0, coe_mapValueGroupUnits_mk0,
    ← IsScalarTower.algebraMap_apply K L M x]

/-- Pointwise composition law for `mapValueGroupUnits` across a scalar tower `K → L → M`. -/
@[simp]
theorem mapValueGroupUnits_apply_mapValueGroupUnits [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A)
    (γ : (A.ValueGroup)ˣ) :
    mapValueGroupUnits hBC (mapValueGroupUnits hAB γ) = mapValueGroupUnits hAC γ :=
  DFunLike.congr_fun (mapValueGroupUnits_comp hAB hBC hAC) γ

/-- An element `δ : (B.ValueGroup)ˣ` belongs to `(mapValueGroupUnits hAB).range` if and only if its
underlying value in `B.ValueGroup` is `B.valuation (algebraMap K L x)` for some nonzero `x : K`. -/
theorem mem_range_mapValueGroupUnits_iff (hAB : B.comap (algebraMap K L) = A)
    {δ : (B.ValueGroup)ˣ} :
    δ ∈ (mapValueGroupUnits hAB).range ↔
      ∃ x : K, x ≠ 0 ∧ B.valuation (algebraMap K L x) = (δ : B.ValueGroup) := by
  constructor
  · rintro ⟨γ, rfl⟩
    obtain ⟨u, rfl⟩ := exists_units_valuation_eq A γ
    exact ⟨u, u.ne_zero, (coe_mapValueGroupUnits_mk0 hAB _).symm⟩
  · rintro ⟨x, hx0, hx⟩
    exact ⟨Units.mk0 (A.valuation x) (A.valuation.ne_zero_iff.mpr hx0),
      Units.ext ((coe_mapValueGroupUnits_mk0 hAB _).trans hx)⟩

end ValueGroupUnits

/-! ### 2. Ramification Index and Tower Multiplicativity -/

section RamificationIndex

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}

/-- The *ramification index* `e(B / A)` of a compatible extension of valuation subrings
`hAB : B.comap (algebraMap K L) = A`, defined as the subgroup index of
`(mapValueGroupUnits hAB).range` inside `(B.ValueGroup)ˣ`. -/
noncomputable def extRamificationIndex (hAB : B.comap (algebraMap K L) = A) : ℕ :=
  (mapValueGroupUnits hAB).range.index

/-- Defining formula for `ValuationSubring.extRamificationIndex`. -/
theorem extRamificationIndex_def (hAB : B.comap (algebraMap K L) = A) :
    extRamificationIndex hAB = (mapValueGroupUnits hAB).range.index := rfl

/-- The ramification index of the identity extension `A / A` is `1`. -/
@[simp]
theorem extRamificationIndex_self (A : ValuationSubring K)
    (hAA : A.comap (algebraMap K K) = A := comap_algebraMap_self A) :
    extRamificationIndex hAA = 1 := by
  rw [extRamificationIndex_def, mapValueGroupUnits_self]
  simp [Subgroup.index_eq_one, Subgroup.eq_top_iff']

/-- `extRamificationIndex hAB = 1` if and only if `mapValueGroupUnits hAB` is surjective. -/
theorem extRamificationIndex_eq_one_iff_surjective (hAB : B.comap (algebraMap K L) = A) :
    extRamificationIndex hAB = 1 ↔ Function.Surjective (mapValueGroupUnits hAB) := by
  rw [extRamificationIndex_def, Subgroup.index_eq_one, MonoidHom.range_eq_top]

/-- `extRamificationIndex hAB = 1` if and only if every `y : L` has the same `B`-valuation as
`algebraMap K L x` for some `x : K`. -/
theorem extRamificationIndex_eq_one_iff_forall_exists_valuation_eq
    (hAB : B.comap (algebraMap K L) = A) :
    extRamificationIndex hAB = 1 ↔
      ∀ y : L, ∃ x : K, B.valuation (algebraMap K L x) = B.valuation y := by
  rw [extRamificationIndex_eq_one_iff_surjective]
  constructor
  · intro hsurj y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    · obtain ⟨γ, hγ⟩ := hsurj (Units.mk0 (B.valuation y) (B.valuation.ne_zero_iff.mpr hy))
      obtain ⟨u, rfl⟩ := exists_units_valuation_eq A γ
      refine ⟨u, ?_⟩
      have hval := congrArg Units.val hγ
      rwa [coe_mapValueGroupUnits_mk0, Units.val_mk0] at hval
  · intro hall δ
    obtain ⟨v, hv⟩ := exists_units_valuation_eq B δ
    obtain ⟨x, hx⟩ := hall v
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp only [map_zero] at hx
      exact v.ne_zero (B.valuation.zero_iff.mp hx.symm)
    refine ⟨Units.mk0 (A.valuation x) (A.valuation.ne_zero_iff.mpr hx0), Units.ext ?_⟩
    rw [coe_mapValueGroupUnits_mk0, hx, ← hv, Units.val_mk0]

/-- **Multiplicativity of the ramification index in a field tower `K → L → M`.** For valuation
subrings `A, B, C` of `K, L, M` with compatible contractions, `e(C / A) = e(B / A) * e(C / B)`. -/
theorem extRamificationIndex_tower [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A) :
    extRamificationIndex hAC = extRamificationIndex hAB * extRamificationIndex hBC := by
  rw [extRamificationIndex_def, extRamificationIndex_def, extRamificationIndex_def,
    ← mapValueGroupUnits_comp hAB hBC hAC, MonoidHom.range_comp]
  exact Subgroup.index_map_of_injective (mapValueGroupUnits hAB).range
    (mapValueGroupUnits_injective hBC)

/-- Invariance of `extRamificationIndex` along a `K`-algebra equivalence `σ : L ≃ₐ[K] M` carrying
`B` to `C` (`C.comap σ.toRingHom = B`). -/
theorem extRamificationIndex_eq_of_algEquiv [Algebra K M] {C : ValuationSubring M}
    (hAB : B.comap (algebraMap K L) = A) (hAC : C.comap (algebraMap K M) = A)
    (σ : L ≃ₐ[K] M) (hBC : C.comap σ.toRingHom = B) :
    extRamificationIndex hAB = extRamificationIndex hAC := by
  let _ : Algebra L M := σ.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  have hBC' : C.comap (algebraMap L M) = B := hBC
  have he1 : extRamificationIndex hBC' = 1 := by
    rw [extRamificationIndex_eq_one_iff_forall_exists_valuation_eq]
    intro y
    exact ⟨σ.symm y, congrArg C.valuation (σ.apply_symm_apply y)⟩
  rw [extRamificationIndex_tower hAB hBC' hAC, he1, mul_one]

end RamificationIndex

/-! ### 3. Residue-Field Homomorphism and Inertia Degree -/

section ResidueFieldAndInertiaDegree

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}

/-- The local ring homomorphism `A →+* B` obtained by restricting `algebraMap K L` along
`hAB : B.comap (algebraMap K L) = A`. -/
def restrictAlgebraMap (hAB : B.comap (algebraMap K L) = A) : A →+* B :=
  (algebraMap K L).restrict A B fun _ hx ↦ mem_comap.mp (hAB ▸ hx)

/-- Underlying field-element evaluation of `restrictAlgebraMap hAB`. -/
@[simp, grind =]
theorem coe_restrictAlgebraMap (hAB : B.comap (algebraMap K L) = A) (x : A) :
    (restrictAlgebraMap hAB x : L) = algebraMap K L (x : K) := rfl

/-- `restrictAlgebraMap hAB` is a local ring homomorphism. -/
instance isLocalHom_restrictAlgebraMap (hAB : B.comap (algebraMap K L) = A) :
    IsLocalHom (restrictAlgebraMap hAB) :=
  B.isLocalHom_restrict (algebraMap K L) hAB.symm

/-- Identity law for `restrictAlgebraMap` on `K → K`. -/
@[simp]
theorem restrictAlgebraMap_self (A : ValuationSubring K)
    (hAA : A.comap (algebraMap K K) = A := comap_algebraMap_self A) :
    restrictAlgebraMap hAA = RingHom.id A := by
  ext x; rfl

/-- Composition law for `restrictAlgebraMap` in a scalar tower `K → L → M`. -/
theorem restrictAlgebraMap_comp [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A) :
    (restrictAlgebraMap hBC).comp (restrictAlgebraMap hAB) = restrictAlgebraMap hAC := by
  ext x
  exact (IsScalarTower.algebraMap_apply K L M (x : K)).symm

/-- Canonical ring homomorphism `IsLocalRing.ResidueField A →+* IsLocalRing.ResidueField B` induced
by `hAB : B.comap (algebraMap K L) = A`. -/
noncomputable def residueFieldMap (hAB : B.comap (algebraMap K L) = A) :
    ResidueField A →+* ResidueField B :=
  ResidueField.map (restrictAlgebraMap hAB)

/-- Defining formula for `ValuationSubring.residueFieldMap`. -/
theorem residueFieldMap_def (hAB : B.comap (algebraMap K L) = A) :
    residueFieldMap hAB = ResidueField.map (restrictAlgebraMap hAB) := rfl

/-- Evaluation of `residueFieldMap hAB` on `IsLocalRing.residue A x`. -/
@[simp, grind =]
theorem residueFieldMap_residue (hAB : B.comap (algebraMap K L) = A) (x : A) :
    residueFieldMap hAB (residue A x) = residue B (restrictAlgebraMap hAB x) :=
  ResidueField.map_residue (restrictAlgebraMap hAB) x

/-- Identity law for `residueFieldMap` on `K → K`. -/
@[simp]
theorem residueFieldMap_self (A : ValuationSubring K)
    (hAA : A.comap (algebraMap K K) = A := comap_algebraMap_self A) :
    residueFieldMap hAA = RingHom.id (ResidueField A) := by
  ext r
  obtain ⟨x, rfl⟩ := residue_surjective r
  rw [residueFieldMap_residue, restrictAlgebraMap_self, RingHom.id_apply, RingHom.id_apply]

/-- Composition law for `residueFieldMap` in a scalar tower `K → L → M`. -/
theorem residueFieldMap_comp [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A) :
    (residueFieldMap hBC).comp (residueFieldMap hAB) = residueFieldMap hAC := by
  ext r
  obtain ⟨x, rfl⟩ := residue_surjective r
  rw [RingHom.comp_apply, residueFieldMap_residue, residueFieldMap_residue,
    residueFieldMap_residue]
  congr 1
  exact DFunLike.congr_fun (restrictAlgebraMap_comp hAB hBC hAC) x

/-- Pointwise composition law for `residueFieldMap` in a scalar tower `K → L → M`. -/
@[simp]
theorem residueFieldMap_apply_residueFieldMap [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A)
    (r : ResidueField A) :
    residueFieldMap hBC (residueFieldMap hAB r) = residueFieldMap hAC r :=
  DFunLike.congr_fun (residueFieldMap_comp hAB hBC hAC) r

/-- Canonical ring isomorphism between residue fields of equal valuation subrings `B₁ = B₂`. -/
noncomputable def residueFieldEquivOfEq {B₁ B₂ : ValuationSubring L} (h : B₁ = B₂) :
    ResidueField B₁ ≃+* ResidueField B₂ :=
  ResidueField.mapEquiv (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring h))

/-- Evaluation of `residueFieldEquivOfEq` on `IsLocalRing.residue B₁ x`. -/
@[simp]
theorem residueFieldEquivOfEq_residue {B₁ B₂ : ValuationSubring L} (h : B₁ = B₂) (x : B₁) :
    residueFieldEquivOfEq h (residue B₁ x) = residue B₂ ⟨(x : L), h ▸ x.property⟩ := rfl

/-- Canonical ring isomorphism `ResidueField B ≃+* ResidueField C` induced by a field equivalence
`σ : L ≃+* M` with `C.comap σ.toRingHom = B`. -/
noncomputable def residueFieldEquivOfRingEquiv {C : ValuationSubring M} (σ : L ≃+* M)
    (hBC : C.comap σ.toRingHom = B) :
    ResidueField B ≃+* ResidueField C :=
  ResidueField.mapEquiv
    { toFun := fun x ↦ ⟨σ x.val, (mem_comap (A := C) (f :=
        σ.toRingHom)).mp (by rw [hBC]; exact x.property)⟩
      invFun := fun y ↦ ⟨σ.symm y.val, by
        rw [← hBC, mem_comap]
        change σ (σ.symm y.val) ∈ C
        rw [σ.apply_symm_apply]
        exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add σ x.val y.val) }

/-- Evaluation of `residueFieldEquivOfRingEquiv` on `IsLocalRing.residue B x`. -/
@[simp]
theorem residueFieldEquivOfRingEquiv_residue {C : ValuationSubring M} (σ : L ≃+* M)
    (hBC : C.comap σ.toRingHom = B) (x : B) :
    residueFieldEquivOfRingEquiv σ hBC (residue B x) =
      residue C ⟨σ x.val, (mem_comap (A := C) (f :=
          σ.toRingHom)).mp (by rw [hBC]; exact x.property)⟩ := rfl

/-- Canonical `ResidueField A`-algebra equivalence between `ResidueField B` and `ResidueField C`
induced by `σ : L ≃ₐ[K] M` with `C.comap σ.toRingHom = B`. -/
noncomputable def residueFieldEquivOfAlgEquiv [Algebra K M] {C : ValuationSubring M}
    (hAB : B.comap (algebraMap K L) = A) (hAC : C.comap (algebraMap K M) = A)
    (σ : L ≃ₐ[K] M) (hBC : C.comap σ.toRingHom = B) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    let _ : Algebra (ResidueField A) (ResidueField C) := (residueFieldMap hAC).toAlgebra
    ResidueField B ≃ₐ[ResidueField A] ResidueField C := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField C) := (residueFieldMap hAC).toAlgebra
  refine AlgEquiv.ofCommutes (e := residueFieldEquivOfRingEquiv σ.toRingEquiv hBC) fun r ↦ ?_
  obtain ⟨a, rfl⟩ := residue_surjective r
  change residueFieldEquivOfRingEquiv σ.toRingEquiv hBC (residueFieldMap hAB (residue A a)) =
    residueFieldMap hAC (residue A a)
  rw [residueFieldMap_residue, residueFieldMap_residue, residueFieldEquivOfRingEquiv_residue]
  congr 1
  ext
  exact σ.commutes (a : K)

/-- The *inertia degree* (or *residue degree*) `f(B / A)` of a compatible extension of valuation
subrings `hAB : B.comap (algebraMap K L) = A`, defined as the vector-space dimension
`Module.finrank (ResidueField A) (ResidueField B)` with respect to `(residueFieldMap hAB).toAlgebra`
(equal to `0` if the residue extension is infinite-dimensional). -/
noncomputable def inertiaDegree (hAB : B.comap (algebraMap K L) = A) : ℕ :=
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  Module.finrank (ResidueField A) (ResidueField B)

/-- Defining formula for `ValuationSubring.inertiaDegree`. -/
theorem inertiaDegree_def (hAB : B.comap (algebraMap K L) = A) :
    inertiaDegree hAB =
      (let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
       Module.finrank (ResidueField A) (ResidueField B)) := rfl

/-- The inertia degree of the identity extension `A / A` is `1`. -/
@[simp]
theorem inertiaDegree_self (A : ValuationSubring K)
    (hAA : A.comap (algebraMap K K) = A := comap_algebraMap_self A) :
    inertiaDegree hAA = 1 := by
  rw [inertiaDegree_def]
  have halg : (residueFieldMap hAA).toAlgebra = Algebra.id (ResidueField A) := by
    rw [residueFieldMap_self]; rfl
  rw [halg]
  exact Module.finrank_self (ResidueField A)

/-- `inertiaDegree hAB = 1` if and only if `residueFieldMap hAB` is surjective. -/
theorem inertiaDegree_eq_one_iff_surjective (hAB : B.comap (algebraMap K L) = A) :
    inertiaDegree hAB = 1 ↔ Function.Surjective (residueFieldMap hAB) := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  rw [inertiaDegree_def]
  change Module.finrank (ResidueField A) (ResidueField B) = 1 ↔
    Function.Surjective (algebraMap (ResidueField A) (ResidueField B))
  constructor
  · intro h1
    have hfin : Module.Finite (ResidueField A) (ResidueField B) :=
      Module.finite_of_finrank_eq_succ h1
    have hrange : LinearMap.range (Algebra.linearMap (ResidueField A) (ResidueField B)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj (RingHom.injective _)).trans
          ((Module.finrank_self (ResidueField A)).trans h1.symm))
    exact LinearMap.range_eq_top.mp hrange
  · intro htop
    have hbij : Function.Bijective (Algebra.linearMap (ResidueField A) (ResidueField B)) :=
      ⟨RingHom.injective _, htop⟩
    exact (LinearEquiv.ofBijective _ hbij).finrank_eq.symm.trans
      (Module.finrank_self (ResidueField A))

/-- **Multiplicativity of the inertia degree in a field tower `K → L → M`.** For valuation subrings
`A, B, C` of `K, L, M` with compatible contractions, `f(C / A) = f(B / A) * f(C / B)`. -/
theorem inertiaDegree_tower [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A) :
    inertiaDegree hAC = inertiaDegree hAB * inertiaDegree hBC := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra (ResidueField B) (ResidueField C) := (residueFieldMap hBC).toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField C) := (residueFieldMap hAC).toAlgebra
  have : IsScalarTower (ResidueField A) (ResidueField B) (ResidueField C) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (residueFieldMap_apply_residueFieldMap hAB hBC hAC r).symm
  exact (Module.finrank_mul_finrank (ResidueField A) (ResidueField B) (ResidueField C)).symm

/-- Invariance of `inertiaDegree` along a `K`-algebra equivalence `σ : L ≃ₐ[K] M` carrying `B` to
`C` (`C.comap σ.toRingHom = B`). -/
theorem inertiaDegree_eq_of_algEquiv [Algebra K M] {C : ValuationSubring M}
    (hAB : B.comap (algebraMap K L) = A) (hAC : C.comap (algebraMap K M) = A)
    (σ : L ≃ₐ[K] M) (hBC : C.comap σ.toRingHom = B) :
    inertiaDegree hAB = inertiaDegree hAC := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField C) := (residueFieldMap hAC).toAlgebra
  exact (residueFieldEquivOfAlgEquiv hAB hAC σ hBC).toLinearEquiv.finrank_eq

end ResidueFieldAndInertiaDegree

/-! ### 4. Linear Independence of Coset-Residue Products and the Fundamental Inequality -/

section FundamentalInequality

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}

/-- Any `B`-combination of elements of `B` with `ResidueField A`-linearly independent residues and
coefficients in `A` not all in `maximalIdeal A` has `B`-valuation `1`. -/
private theorem valuation_sum_eq_one_of_residue_linearIndependent
    (hAB : B.comap (algebraMap K L) = A) {η : Type*} {y : η → B}
    (hy : let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
          LinearIndependent (ResidueField A) (fun j ↦ residue B (y j)))
    {s : Finset η} {c : η → K} (hc_mem : ∀ j ∈ s, c j ∈ A)
    (hc_unit : ∃ j₀ ∈ s, ∃ hj₀ : c j₀ ∈ A, IsUnit (⟨c j₀, hj₀⟩ : A)) :
    B.valuation (∑ j ∈ s, c j • (y j : L)) = 1 := by
  classical
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let a : η → A := fun j ↦ if hj : j ∈ s then ⟨c j, hc_mem j hj⟩ else 0
  let z : B := ∑ j ∈ s, restrictAlgebraMap hAB (a j) * y j
  have hz_coe : (z : L) = ∑ j ∈ s, c j • (y j : L) := by
    change (B.subtype (∑ j ∈ s, restrictAlgebraMap hAB (a j) * y j) : L) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    change ((restrictAlgebraMap hAB (a j) : B) : L) * (y j : L) = c j • (y j : L)
    rw [coe_restrictAlgebraMap, Algebra.smul_def]
    simp [a, hj]
  rw [← hz_coe, ← B.valuation_eq_one_iff z, ← residue_ne_zero_iff_isUnit]
  have hres : residue B z = ∑ j ∈ s, residue A (a j) • residue B (y j) := by
    simp only [z, map_sum, map_mul, ← residueFieldMap_residue]
    rfl
  rw [hres]
  intro hsum0
  have hall0 := linearIndependent_iff'.mp hy s (fun j ↦ residue A (a j)) hsum0
  obtain ⟨j₀, hj₀s, hj₀A, hj₀u⟩ := hc_unit
  have ha0 : residue A (a j₀) = 0 := hall0 j₀ hj₀s
  have ha_eq : a j₀ = ⟨c j₀, hj₀A⟩ := by simp [a, hj₀s]
  rw [ha_eq] at ha0
  exact (residue_ne_zero_iff_isUnit _).mpr hj₀u ha0

/-- Nonzero `K`-linear combinations of elements `y_j ∈ B` whose residues in `ResidueField B` are
`ResidueField A`-linearly independent have `B`-valuation lying in `(mapValueGroupUnits hAB).range`
and achieve the maximum valuation among the summands `c_j • y_j`. -/
theorem valuation_sum_eq_algebraMap_of_residue_linearIndependent
    (hAB : B.comap (algebraMap K L) = A) {η : Type*} {y : η → B}
    (hy : let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
          LinearIndependent (ResidueField A) (fun j ↦ residue B (y j)))
    {s : Finset η} {c : η → K} (hc : ∃ j ∈ s, c j ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (∀ j ∈ s, c j / c k ∈ A) ∧
      B.valuation (∑ j ∈ s, c j • (y j : L)) = B.valuation (algebraMap K L (c k)) := by
  obtain ⟨k, hks, hck, hdiv⟩ := A.exists_ne_zero_and_div_mem hc
  have hunit : IsUnit (⟨c k / c k, hdiv k hks⟩ : A) := by
    have h1 : (⟨c k / c k, hdiv k hks⟩ : A) = 1 := Subtype.ext (div_self hck)
    rw [h1]; exact isUnit_one
  have hv_norm : B.valuation (∑ j ∈ s, (c j / c k) • (y j : L)) = 1 :=
    valuation_sum_eq_one_of_residue_linearIndependent hAB hy hdiv ⟨k, hks, hdiv k hks, hunit⟩
  have hsum_eq : ∑ j ∈ s, c j • (y j : L) =
      algebraMap K L (c k) * ∑ j ∈ s, (c j / c k) • (y j : L) := by
    rw [← Algebra.smul_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hck]
  exact ⟨k, hks, hck, hdiv, by rw [hsum_eq, map_mul, hv_norm, mul_one]⟩

private theorem range_mapValueGroupUnits_eq_valueGroupSubgroup
    (hAB : B.comap (algebraMap K L) = A) :
    (mapValueGroupUnits hAB).range = B.valueGroupSubgroup K := by
  ext δ; rw [mem_range_mapValueGroupUnits_iff hAB, mem_valueGroupSubgroup_iff]

/-- Bridge between `ValuationSubring.extRamificationIndex` and
`ValuationSubring.ramificationIndex`. -/
theorem extRamificationIndex_eq_ramificationIndex [A.valuation.HasExtension B.valuation]
    (hAB : B.comap (algebraMap K L) = A) :
    extRamificationIndex hAB = A.ramificationIndex B := by
  rw [extRamificationIndex_def, range_mapValueGroupUnits_eq_valueGroupSubgroup hAB,
    ramificationIndex_eq_ramificationIndexOver, ramificationIndexOver_def]

private theorem algebra_residueFieldMap_eq [A.valuation.HasExtension B.valuation]
    (hAB : B.comap (algebraMap K L) = A) :
    (residueFieldMap hAB).toAlgebra = (inferInstance : Algebra (ResidueField A) (ResidueField B)) :=
  Algebra.algebra_ext _ _ fun r ↦ by
    obtain ⟨a, rfl⟩ := residue_surjective r
    change residueFieldMap hAB (residue A a) =
      algebraMap (ResidueField A) (ResidueField B) (residue A a)
    rw [residueFieldMap_residue, ResidueField.algebraMap_residue]; rfl

private theorem module_residueFieldMap_eq [A.valuation.HasExtension B.valuation]
    (hAB : B.comap (algebraMap K L) = A) :
    (residueFieldMap hAB).toAlgebra.toModule =
      (inferInstance : Module (ResidueField A) (ResidueField B)) := by
  ext r x
  exact congrArg (fun inst : Algebra (ResidueField A) (ResidueField B) ↦
    @SMul.smul _ _ inst.toSMul r x) (algebra_residueFieldMap_eq hAB)

/-- Bridge between `ValuationSubring.inertiaDegree` and `ValuationSubring.residueDegree`. -/
theorem inertiaDegree_eq_residueDegree [A.valuation.HasExtension B.valuation]
    (hAB : B.comap (algebraMap K L) = A) :
    inertiaDegree hAB = A.residueDegree B := by
  rw [inertiaDegree_def, residueDegree_def]
  exact congrArg (fun m : Module (ResidueField A) (ResidueField B) ↦
    @Module.finrank (ResidueField A) (ResidueField B) _ _ m) (module_residueFieldMap_eq hAB)

/-- **Ultrametric coset-residue linear independence.** Let `x : ι → L` be nonzero elements whose
valuations lie in pairwise distinct cosets of `(B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hAB).range`,
and let `y : η → B` be elements whose residues in `ResidueField B` are linearly independent over
`ResidueField A`. Then `(i, j) ↦ x i * y j` is `K`-linearly independent in `L`. -/
theorem linearIndependent_mul_of_quotient_of_residue (hAB : B.comap (algebraMap K L) = A)
    {ι η : Type*} {x : ι → L} (hx0 : ∀ i, x i ≠ 0)
    (hx_inj : Function.Injective fun i ↦
      QuotientGroup.mk (s := (mapValueGroupUnits hAB).range)
        (Units.mk0 (B.valuation (x i)) (B.valuation.ne_zero_iff.mpr (hx0 i))))
    {y : η → B}
    (hy : let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
          LinearIndependent (ResidueField A) (fun j ↦ residue B (y j))) :
    LinearIndependent K (fun p : ι × η ↦ x p.1 * (y p.2 : L)) := by
  have : A.valuation.HasExtension B.valuation :=
    (A.hasExtension_valuation_iff B).mpr ((mem_extensions_iff).mpr hAB)
  have hy' : LinearIndependent (ResidueField A) (fun j ↦ residue B (y j)) :=
    (congrArg (fun m : Module (ResidueField A) (ResidueField B) ↦
      @LinearIndependent η (ResidueField A) (ResidueField B) (fun j ↦ residue B (y j)) _ _ m)
      (module_residueFieldMap_eq hAB)).mp hy
  have hli := linearIndependent_mul_of_residue_and_coset (A := A) (B := B) hy' hx0
    fun i₁ i₂ hne hq ↦ hne (hx_inj (by rwa [range_mapValueGroupUnits_eq_valueGroupSubgroup hAB]))
  have hcomp := hli.comp (Equiv.prodComm ι η) (Equiv.prodComm ι η).injective
  convert hcomp using 1; ext ⟨i, j⟩; exact mul_comm (x i) (y j : L)

/-- When `L / K` is finite-dimensional and `B.comap (algebraMap K L) = A`, the quotient group
`(B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hAB).range` is finite. -/
theorem finite_valueGroup_quotient [FiniteDimensional K L]
    (hAB : B.comap (algebraMap K L) = A) :
    Finite ((B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hAB).range) := by
  rw [range_mapValueGroupUnits_eq_valueGroupSubgroup hAB]
  have := B.finiteIndex_valueGroupSubgroup (K := K)
  exact Subgroup.finite_quotient_of_finiteIndex

/-- When `L / K` is finite-dimensional and `B.comap (algebraMap K L) = A`, the residue extension
`ResidueField B / ResidueField A` is finite-dimensional. -/
theorem finiteDimensional_residueField_of_comap_eq [FiniteDimensional K L]
    (hAB : B.comap (algebraMap K L) = A) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    FiniteDimensional (ResidueField A) (ResidueField B) := by
  have : A.valuation.HasExtension B.valuation :=
    (A.hasExtension_valuation_iff B).mpr ((mem_extensions_iff).mpr hAB)
  change @Module.Finite (ResidueField A) (ResidueField B) _ _
    (residueFieldMap hAB).toAlgebra.toModule
  rw [module_residueFieldMap_eq hAB]
  exact finiteDimensional_residueField A B

/-- **Fundamental inequality (`e * f ≤ [L : K]`) for valuation extensions.** For any finite field
extension `L / K` and compatible valuation subrings `hAB : B.comap (algebraMap K L) = A`,
`extRamificationIndex hAB * inertiaDegree hAB ≤ Module.finrank K L`. -/
theorem extRamificationIndex_mul_inertiaDegree_le_finrank [FiniteDimensional K L]
    (hAB : B.comap (algebraMap K L) = A) :
    extRamificationIndex hAB * inertiaDegree hAB ≤ Module.finrank K L := by
  have : A.valuation.HasExtension B.valuation :=
    (A.hasExtension_valuation_iff B).mpr ((mem_extensions_iff).mpr hAB)
  rw [extRamificationIndex_eq_ramificationIndex hAB, inertiaDegree_eq_residueDegree hAB]
  exact ramificationIndex_mul_residueDegree_le_finrank A B

/-- Positivity of `extRamificationIndex hAB` when `L / K` is finite-dimensional. -/
theorem extRamificationIndex_pos [FiniteDimensional K L] (hAB : B.comap (algebraMap K L) = A) :
    0 < extRamificationIndex hAB := by
  have : Finite ((B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hAB).range) :=
    finite_valueGroup_quotient hAB
  exact Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)

/-- Positivity of `inertiaDegree hAB` when `L / K` is finite-dimensional. -/
theorem inertiaDegree_pos [FiniteDimensional K L] (hAB : B.comap (algebraMap K L) = A) :
    0 < inertiaDegree hAB := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  have : FiniteDimensional (ResidueField A) (ResidueField B) :=
    finiteDimensional_residueField_of_comap_eq hAB
  exact Module.finrank_pos

/-- Upper bound `extRamificationIndex hAB ≤ Module.finrank K L` for finite extensions. -/
theorem extRamificationIndex_le_finrank [FiniteDimensional K L]
    (hAB : B.comap (algebraMap K L) = A) :
    extRamificationIndex hAB ≤ Module.finrank K L :=
  (Nat.le_mul_of_pos_right _ (inertiaDegree_pos hAB)).trans
    (extRamificationIndex_mul_inertiaDegree_le_finrank hAB)

/-- Upper bound `inertiaDegree hAB ≤ Module.finrank K L` for finite extensions. -/
theorem inertiaDegree_le_finrank [FiniteDimensional K L] (hAB : B.comap (algebraMap K L) = A) :
    inertiaDegree hAB ≤ Module.finrank K L :=
  (Nat.le_mul_of_pos_left _ (extRamificationIndex_pos hAB)).trans
    (extRamificationIndex_mul_inertiaDegree_le_finrank hAB)

/-- An intermediate field of a finite field extension `L / K` whose `K`-dimension equals `[L : K]`
is equal to `⊤`. -/
theorem intermediateField_eq_top_of_finrank_eq [FiniteDimensional K L]
    {E : IntermediateField K L} (h : Module.finrank K E = Module.finrank K L) : E = ⊤ := by
  have htop : E.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq h
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ show x ∈ E.toSubmodule from htop.symm ▸ trivial⟩

end FundamentalInequality

/-! ### 5. Concrete Nontrivial Ramification and Inertia Witnesses -/

section Witnesses

private theorem irreducible_X_sq_add_one_rat : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun q hq ↦ ?_
  rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hq
  nlinarith [sq_nonneg q]

private theorem irreducible_X_sq_sub_two_rat : Irreducible (X ^ 2 - C 2 : ℚ[X]) := by
  have hdeg : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun q hq ↦ ?_
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
  have hnum : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    calc (q.num : ℚ) ^ 2 = (q * q.den) ^ 2 := by rw [Rat.mul_den_eq_num]
      _ = q ^ 2 * q.den ^ 2 := by ring
      _ = 2 * q.den ^ 2 := by rw [hq]
  have h2_prime : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  obtain ⟨k, hk⟩ := h2_prime.dvd_of_dvd_pow ⟨(q.den : ℤ) ^ 2, hnum⟩
  have hden_eq : (q.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    have : (2 * k) ^ 2 = 2 * (q.den : ℤ) ^ 2 := hk ▸ hnum
    linarith
  obtain ⟨m, hm⟩ := h2_prime.dvd_of_dvd_pow ⟨k ^ 2, hden_eq⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
    (Int.natCast_dvd.mp ⟨k, hk⟩) (Int.natCast_dvd_natCast.mp ⟨m, hm⟩) q.reduced

/-- **Nontrivial unramified inertia witness (`e = 1, f = 2`).** In the quadratic extension
`L = ℚ(i)` over `ℚ`, extending the `3`-adic valuation subring `A := ℤ_{(3)}` of `ℚ` to a
valuation subring `B` of `L` yields `extRamificationIndex hAB = 1` and `inertiaDegree hAB = 2`
(since `-1` is not a square in `ResidueField A ≅ 𝔽₃`). -/
theorem exists_unramified_quadratic_witness :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (A : ValuationSubring ℚ) (B : ValuationSubring L)
      (hAB : B.comap (algebraMap ℚ L) = A),
      Module.finrank ℚ L = 2 ∧ extRamificationIndex hAB = 1 ∧ inertiaDegree hAB = 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hirr : Irreducible (X ^ 2 + 1 : ℚ[X]) := irreducible_X_sq_add_one_rat
  let _ : Fact (Irreducible (X ^ 2 + 1 : ℚ[X])) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ 2 + 1 : ℚ[X])
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  let hpb := AdjoinRoot.powerBasis hirr.ne_zero
  have hfin : FiniteDimensional ℚ L := hpb.finite
  have hrank : Module.finrank ℚ L = 2 := by
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  let A : ValuationSubring ℚ := (Rat.padicValuation 3).valuationSubring
  obtain ⟨B, hAB⟩ := A.exists_comap_eq (algebraMap ℚ L)
  let α : L := AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])
  have hα_sq : α ^ 2 = -1 := by
    have hroot := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℚ[X])
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at hroot
    exact eq_neg_of_add_eq_zero_left hroot
  have hα_mem : α ∈ B := by
    rw [← B.valuation_le_one_iff]
    by_contra hgt
    push Not at hgt
    have h1 : (1 : B.ValueGroup) < B.valuation (α ^ 2) := by
      rw [map_pow]
      exact one_lt_pow₀ hgt (by decide : 2 ≠ 0)
    rw [hα_sq, Valuation.map_neg, map_one] at h1
    exact lt_irrefl _ h1
  have hnot_surj : ¬ Function.Surjective (residueFieldMap hAB) := by
    intro hsurj
    obtain ⟨r, hr⟩ := hsurj (residue B ⟨α, hα_mem⟩)
    obtain ⟨a, rfl⟩ := residue_surjective r
    rw [residueFieldMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at hr
    have hprod_mem : restrictAlgebraMap hAB (a ^ 2 + 1) ∈ maximalIdeal B := by
      have hfac : restrictAlgebraMap hAB (a ^ 2 + 1) =
          (restrictAlgebraMap hAB a - ⟨α, hα_mem⟩) * (restrictAlgebraMap hAB a + ⟨α, hα_mem⟩) := by
        ext
        push_cast [coe_restrictAlgebraMap]
        linear_combination hα_sq
      rw [hfac]
      exact (maximalIdeal B).mul_mem_right _ hr
    have hv_lt : A.valuation ((a : ℚ) ^ 2 + 1) < 1 := by
      have hB_lt : B.valuation (algebraMap ℚ L ((a : ℚ) ^ 2 + 1)) < 1 := by
        simpa [mem_maximalIdeal, _root_.mem_nonunits_iff] using
          (B.valuation_lt_one_iff (restrictAlgebraMap hAB (a ^ 2 + 1))).mp hprod_mem
      rw [← B.valuation.map_one, ← (algebraMap ℚ L).map_one,
        valuation_algebraMap_lt_iff hAB, map_one] at hB_lt
      exact hB_lt
    have hpad : Rat.padicValuation 3 ((a : ℚ) ^ 2 + 1) < 1 := by
      have hle := (Valuation.isEquiv_valuation_valuationSubring (Rat.padicValuation 3) 1
        ((a : ℚ) ^ 2 + 1)).not
      simpa only [not_le, map_one] using hle.mpr (not_le.mpr hv_lt)
    have h3_ndvd_den : ¬ (3 ∣ (a : ℚ).den) :=
      Rat.padicValuation_le_one_iff.mp a.property
    have h3_ndvd_top : ¬ ((3 : ℤ) ∣ (a : ℚ).num ^ 2 + ((a : ℚ).den : ℤ) ^ 2) := by
      intro hdvd
      have hd : ((a : ℚ).den : ℤ) % 3 ≠ 0 := fun h0 ↦
        h3_ndvd_den (Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h0))
      have hmod : ((a : ℚ).num ^ 2 + ((a : ℚ).den : ℤ) ^ 2) % 3 = 0 :=
        Int.emod_eq_zero_of_dvd hdvd
      have hsq : ∀ n : ℤ, (n ^ 2) % 3 = 0 ∨ (n ^ 2) % 3 = 1 := fun n ↦ by
        have h := Int.emod_nonneg n (by decide : (3 : ℤ) ≠ 0)
        have h' := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 3)
        have hsq_eq : (n ^ 2) % 3 = ((n % 3) ^ 2) % 3 := by
          rw [sq, sq, Int.mul_emod]
        rw [hsq_eq]
        interval_cases (n % 3) <;> decide
      have hd_sq : (((a : ℚ).den : ℤ) ^ 2) % 3 = 1 := by
        have h := Int.emod_nonneg ((a : ℚ).den : ℤ) (by decide : (3 : ℤ) ≠ 0)
        have h' := Int.emod_lt_of_pos ((a : ℚ).den : ℤ) (by decide : (0 : ℤ) < 3)
        have hsq_eq : (((a : ℚ).den : ℤ) ^ 2) % 3 = ((((a : ℚ).den : ℤ) % 3) ^ 2) % 3 := by
          rw [sq, sq, Int.mul_emod]
        rw [hsq_eq]
        interval_cases (((a : ℚ).den : ℤ) % 3) <;> first | contradiction | decide
      rcases hsq (a : ℚ).num with h0 | h1 <;> omega
    have htop_eq : (a : ℚ) ^ 2 + 1 =
        (((a : ℚ).num ^ 2 + ((a : ℚ).den : ℤ) ^ 2 : ℤ) : ℚ) / (((a : ℚ).den : ℚ) ^ 2) := by
      have hden_ne : ((a : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a : ℚ).den_nz
      conv_lhs => rw [← Rat.num_div_den (a : ℚ)]
      push_cast
      field_simp [hden_ne]
    rw [htop_eq, map_div₀, map_pow, Rat.padicValuation_cast, Rat.padicValuation_natCast,
      Int.padicValuation_eq_one_iff.mpr h3_ndvd_top,
      Int.padicValuation_eq_one_iff.mpr (by exact_mod_cast h3_ndvd_den), one_pow, div_one] at hpad
    exact lt_irrefl _ hpad
  have hf_gt : 1 < inertiaDegree hAB := by
    rw [Nat.one_lt_iff_ne_zero_and_ne_one]
    exact ⟨(inertiaDegree_pos hAB).ne',
      fun h1 ↦ hnot_surj ((inertiaDegree_eq_one_iff_surjective hAB).mp h1)⟩
  have hineq := extRamificationIndex_mul_inertiaDegree_le_finrank hAB
  have he_pos : 0 < extRamificationIndex hAB := extRamificationIndex_pos hAB
  rw [hrank] at hineq
  have he : extRamificationIndex hAB = 1 := by nlinarith
  have hf : inertiaDegree hAB = 2 := by nlinarith
  exact ⟨L, inferInstance, inferInstance, hfin, A, B, hAB, hrank, he, hf⟩

/-- **Nontrivial totally ramified witness (`e = 2, f = 1`).** In the quadratic extension
`L = ℚ(√2)` over `ℚ`, extending the `2`-adic valuation subring `A := ℤ_{(2)}` of `ℚ` to a
valuation subring `B` of `L` yields `extRamificationIndex hAB = 2` and `inertiaDegree hAB = 1`. -/
theorem exists_totally_ramified_quadratic_witness :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (A : ValuationSubring ℚ) (B : ValuationSubring L)
      (hAB : B.comap (algebraMap ℚ L) = A),
      Module.finrank ℚ L = 2 ∧ extRamificationIndex hAB = 2 ∧ inertiaDegree hAB = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hirr : Irreducible (X ^ 2 - C 2 : ℚ[X]) := irreducible_X_sq_sub_two_rat
  let _ : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ 2 - C 2 : ℚ[X])
  have hdeg : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  let hpb := AdjoinRoot.powerBasis hirr.ne_zero
  have hfin : FiniteDimensional ℚ L := hpb.finite
  have hrank : Module.finrank ℚ L = 2 := by
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  let A : ValuationSubring ℚ := (Rat.padicValuation 2).valuationSubring
  obtain ⟨B, hAB⟩ := A.exists_comap_eq (algebraMap ℚ L)
  let π : L := AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X])
  have hπ_sq : π ^ 2 = algebraMap ℚ L 2 := by
    have hroot := AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X])
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hroot
    exact hroot
  have hπ_ne : π ≠ 0 := by
    intro h0
    have : (algebraMap ℚ L 2 : L) = 0 := by rw [← hπ_sq, h0]; simp
    exact (by norm_num : (2 : ℚ) ≠ 0) ((map_eq_zero_iff _ (algebraMap ℚ L).injective).mp this)
  let δ : (B.ValueGroup)ˣ :=
    Units.mk0 (B.valuation π) (B.valuation.ne_zero_iff.mpr hπ_ne)
  have hδ_not_mem : δ ∉ (mapValueGroupUnits hAB).range := by
    rw [mem_range_mapValueGroupUnits_iff hAB]
    rintro ⟨q, hq0, hq⟩
    have hq_sq : B.valuation (algebraMap ℚ L (q ^ 2)) = B.valuation (algebraMap ℚ L 2) := by
      rw [map_pow, map_pow, hq]
      change ((δ ^ 2 : (B.ValueGroup)ˣ) : B.ValueGroup) = _
      rw [Units.val_pow_eq_pow_val]
      simp [δ, ← map_pow, hπ_sq]
    rw [valuation_algebraMap_eq_iff hAB] at hq_sq
    have hv_eq : Rat.padicValuation 2 (q ^ 2) = Rat.padicValuation 2 2 :=
      ((Valuation.isEquiv_valuation_valuationSubring (Rat.padicValuation 2)).eq_iff).mpr hq_sq
    have hv2 : Rat.padicValuation 2 (2 : ℚ) = exp (-1 : ℤ) := by
      simpa using Rat.padicValuation_self 2
    rw [map_pow, hv2] at hv_eq
    induction hq2 : Rat.padicValuation 2 q using WithZero.recZeroCoe with
    | zero => exact hq0 ((Rat.padicValuation 2).zero_iff.mp hq2)
    | coe a =>
      rw [hq2] at hv_eq
      change exp (2 * Multiplicative.toAdd a) = exp (-1 : ℤ) at hv_eq
      have hlin := exp_injective hv_eq
      omega
  have he_gt : 1 < extRamificationIndex hAB := by
    rw [extRamificationIndex_def, Nat.one_lt_iff_ne_zero_and_ne_one]
    refine ⟨?_, ?_⟩
    · have : Finite ((B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hAB).range) :=
        finite_valueGroup_quotient hAB
      exact Subgroup.index_ne_zero_of_finite
    · rw [ne_eq, Subgroup.index_eq_one, Subgroup.eq_top_iff']
      push Not
      exact ⟨δ, hδ_not_mem⟩
  have hineq := extRamificationIndex_mul_inertiaDegree_le_finrank hAB
  have hf_pos : 0 < inertiaDegree hAB := inertiaDegree_pos hAB
  rw [hrank] at hineq
  have he : extRamificationIndex hAB = 2 := by nlinarith
  have hf : inertiaDegree hAB = 1 := by nlinarith
  exact ⟨L, inferInstance, inferInstance, hfin, A, B, hAB, hrank, he, hf⟩

end Witnesses

end ValuationSubring
