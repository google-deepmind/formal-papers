module

public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.Ramification.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import TauCeti.RingTheory.Valuation.Ramification.Group

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.Integral

/-!
# Henselian Ramification Filtration and Galois Ostrowski Lemma

Ramification filtration (`inertiaGroup`, `ramificationGroup`, `inertiaField`, `ramificationField`),
residue-field Galois surjectivity, Kummer value-group pairing, and the finite Galois case of
Ostrowski's lemma (`[L : K] = p ^ k * e(B / A) * f(B / A)` with `p = ringExpChar (ResidueField A)`)
for finite extensions of Henselian valued fields of arbitrary rank.

## Main declarations

* `ValuationSubring.comap_algEquiv_eq_self`, `ValuationSubring.algEquiv_mem_iff`,
  `ValuationSubring.valuation_algEquiv`, `ValuationSubring.comap_intermediateField`.
* `ValuationSubring.inertiaGroup_def`,
  `ValuationSubring.mem_inertiaGroup_iff_of_henselian`,
  `ValuationSubring.mem_inertiaGroup_iff_valuation_lt_one`, `ValuationSubring.ramificationGroup`,
  `ValuationSubring.ramificationGroup_def`, `ValuationSubring.mem_ramificationGroup_iff`,
  `ValuationSubring.mem_ramificationGroup_iff_valuation_sub_lt`,
  `ValuationSubring.mem_ramificationGroup_iff_of_henselian`,
  `ValuationSubring.ramificationGroup_le_inertiaGroup`, `ValuationSubring.inertiaGroup_normal`,
  `ValuationSubring.ramificationGroup_normal`.
* `ValuationSubring.inertiaField`, `ValuationSubring.inertiaField_def`,
  `ValuationSubring.ramificationField`, `ValuationSubring.ramificationField_def`,
  `ValuationSubring.inertiaField_le_ramificationField`,
  `ValuationSubring.comap_ramificationField_eq_inertiaField`,
  `ValuationSubring.isGalois_inertiaField`, `ValuationSubring.isGalois_ramificationField`.
* `ValuationSubring.residueAutHom`, `ValuationSubring.residueAutHom_residue`,
  `ValuationSubring.ker_residueAutHom`, `ValuationSubring.normal_residueField`,
  `ValuationSubring.residueAutHom_surjective`,
  `ValuationSubring.isPurelyInseparable_residueField_over_inertiaField`,
  `ValuationSubring.inertiaField_inertiaDegree_eq_finrank`,
  `ValuationSubring.inertiaField_extRamificationIndex_eq_one`,
  `ValuationSubring.inertiaField_residueField_isSeparable`.
* `ValuationSubring.ramificationPairing`, `ValuationSubring.ramificationPairing_apply_mk`,
  `ValuationSubring.ker_ramificationPairing`, `ValuationSubring.isPGroup_ramificationGroup`,
  `ValuationSubring.exists_card_ramificationGroup_eq_pow_ringExpChar`,
  `ValuationSubring.exists_finrank_over_ramificationField_eq_pow_ringExpChar`,
  `ValuationSubring.exists_extRamificationIndex_over_ramificationField_eq_pow_ringExpChar`,
  `ValuationSubring.ramificationField_extRamificationIndex_eq_finrank`,
  `ValuationSubring.ramificationField_inertiaDegree_eq_one`,
  `ValuationSubring.coprime_ringExpChar_extRamificationIndex_ramificationField`,
  `ValuationSubring.ostrowski_lemma_galois`.
-/

@[expose] public section

open IsLocalRing Polynomial WithZero
open scoped IntermediateField

namespace ValuationSubring

/-! ### 1. Henselian Automorphism Invariance, Inertia Group, and Ramification Group -/

section ExplicitBase

variable {L : Type*} [Field L]

/-- Defining formula for `ValuationSubring.inertiaGroup` on `L ≃ₐ[K] L`. -/
theorem inertiaGroup_def (B : ValuationSubring L) (K : Type*) [Field K] [Algebra K L] :
    B.inertiaGroup (L ≃ₐ[K] L) =
      (B.inertiaSubgroup K).map (B.decompositionSubgroup K).subtype := by
  ext σ
  rw [mem_inertiaGroup_iff, isFrob_iff, mem_decompositionGroup_iff_forall,
    mem_map_inertiaSubgroup_iff, mem_decompositionSubgroup_iff]
  simp [AlgEquiv.smul_def]

/-- The *ramification subgroup* (wild inertia subgroup) of `B` over `K` inside `L ≃ₐ[K] L`. -/
def ramificationGroup (B : ValuationSubring L) (K : Type*) [Field K] [Algebra K L] :
    Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | (∀ x : L, σ x ∈ B ↔ x ∈ B) ∧ ∀ x : L, x ≠ 0 → σ x / x - 1 ∈ B.nonunits}
  one_mem' := ⟨fun _ ↦ Iff.rfl, fun x hx ↦ by simp [div_self hx, B.nonunits.zero_mem]⟩
  mul_mem' {σ τ} hσ hτ := ⟨fun x ↦ (hσ.1 (τ x)).trans (hτ.1 x), fun x hx ↦ by
    have hτx : τ x ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hx
    have h2 := hτ.2 x hx
    have hτx_mem : τ x / x ∈ B := by
      rw [show τ x / x = (τ x / x - 1) + 1 by ring]
      exact B.add_mem _ _ (B.nonunits_subset h2) B.one_mem
    rw [show (σ * τ) x / x - 1 = (σ (τ x) / τ x - 1) * (τ x / x) + (τ x / x - 1) by
      change σ (τ x) / x - 1 = _; field_simp [hx, hτx]; ring]
    refine B.nonunits.add_mem ?_ h2; rw [B.mem_nonunits_iff, map_mul]
    exact mul_lt_one_of_lt_of_le (B.mem_nonunits_iff.mp (hσ.2 (τ x) hτx))
      ((B.valuation_le_one_iff _).mpr hτx_mem)⟩
  inv_mem' {σ} hσ := ⟨fun x ↦ by simpa [AlgEquiv.apply_symm_apply] using (hσ.1 (σ⁻¹ x)).symm,
    fun x hx ↦ by
      have hinv : σ⁻¹ x ≠ 0 := (map_ne_zero_iff σ⁻¹ σ⁻¹.injective).mpr hx
      have h1' : x / σ⁻¹ x - 1 ∈ B.nonunits := by simpa using hσ.2 (σ⁻¹ x) hinv
      have hv_unit : B.valuation (x / σ⁻¹ x) = 1 := by
        rw [show x / σ⁻¹ x = 1 + (x / σ⁻¹ x - 1) by ring]
        exact (B.valuation.map_add_eq_of_lt_left (by
          rw [map_one]; exact B.mem_nonunits_iff.mp h1')).trans (map_one _)
      have hv_inv : B.valuation (σ⁻¹ x / x) = 1 := by rw [← inv_div, map_inv₀, hv_unit, inv_one]
      rw [show σ⁻¹ x / x - 1 = -((x / σ⁻¹ x - 1) * (σ⁻¹ x / x)) by field_simp [hx, hinv]; ring]
      refine B.nonunits.neg_mem ?_
      rw [B.mem_nonunits_iff, map_mul, hv_inv, mul_one]; exact B.mem_nonunits_iff.mp h1'⟩

/-- Defining carrier membership for `ValuationSubring.ramificationGroup`. -/
theorem ramificationGroup_def (B : ValuationSubring L) (K : Type*) [Field K] [Algebra K L]
    (σ : L ≃ₐ[K] L) : σ ∈ ramificationGroup B K ↔
      (∀ x : L, σ x ∈ B ↔ x ∈ B) ∧ ∀ x : L, x ≠ 0 → σ x / x - 1 ∈ B.nonunits := Iff.rfl

/-- The ramification subgroup is contained in the inertia subgroup: `G^r ≤ G^i`. -/
theorem ramificationGroup_le_inertiaGroup (B : ValuationSubring L) (K : Type*) [Field K]
    [Algebra K L] : ramificationGroup B K ≤ B.inertiaGroup (L ≃ₐ[K] L) := by
  intro σ hσ
  rw [ramificationGroup_def] at hσ
  rw [inertiaGroup_def, Subgroup.mem_map]
  refine ⟨⟨σ, (mem_decompositionSubgroup_iff B σ).mpr hσ.1⟩,
    (mem_inertiaSubgroup_iff_sub_mem_maximalIdeal B _).mpr fun x ↦ ?_, rfl⟩
  refine coe_mem_nonunits_iff.mp ?_
  by_cases hx0 : (x : L) = 0
  · simp [hx0]
  · rw [B.mem_nonunits_iff]
    have hlt : B.valuation (σ x - x) < B.valuation x := by
      have hdiv := B.mem_nonunits_iff.mp (hσ.2 x hx0)
      rwa [show σ x / x - 1 = (σ x - x) / x by field_simp [hx0], map_div₀,
        div_lt_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr hx0))] at hdiv
    exact hlt.trans_le ((B.valuation_le_one_iff x).mpr x.property)

/-- The *inertia field* `K^i` of `B` over `K`, fixed field of `B.inertiaGroup (L ≃ₐ[K] L)`. -/
noncomputable def inertiaField (B : ValuationSubring L) (K : Type*) [Field K] [Algebra K L] :
    IntermediateField K L := IntermediateField.fixedField (B.inertiaGroup (L ≃ₐ[K] L))

/-- Defining formula for `ValuationSubring.inertiaField`. -/
theorem inertiaField_def (B : ValuationSubring L) (K : Type*) [Field K] [Algebra K L] :
    inertiaField B K = IntermediateField.fixedField (B.inertiaGroup (L ≃ₐ[K] L)) := rfl

/-- The *ramification field* `K^r` of `B` over `K`, fixed field of `ramificationGroup B K`. -/
noncomputable def ramificationField (B : ValuationSubring L) (K : Type*) [Field K] [Algebra K L] :
    IntermediateField K L := IntermediateField.fixedField (ramificationGroup B K)

/-- Defining formula for `ValuationSubring.ramificationField`. -/
theorem ramificationField_def (B : ValuationSubring L) (K : Type*) [Field K] [Algebra K L] :
    ramificationField B K = IntermediateField.fixedField (ramificationGroup B K) := rfl

/-- The inertia field is contained in the ramification field: `K^i ≤ K^r`. -/
theorem inertiaField_le_ramificationField (B : ValuationSubring L) (K : Type*) [Field K]
    [Algebra K L] : inertiaField B K ≤ ramificationField B K :=
  IntermediateField.fixedField_le (ramificationGroup_le_inertiaGroup B K)

/-- Contraction compatibility along `inertiaField B K ≤ ramificationField B K`. -/
theorem comap_ramificationField_eq_inertiaField (B : ValuationSubring L) (K : Type*) [Field K]
    [Algebra K L] :
    let Ki := inertiaField B K; let Kr := ramificationField B K
    let _ : Algebra Ki Kr :=
      (IntermediateField.inclusion (inertiaField_le_ramificationField B K)).toAlgebra
    (B.comap (algebraMap Kr L)).comap (algebraMap Ki Kr) = B.comap (algebraMap Ki L) := by
  ext x; rfl

end ExplicitBase

section Subgroups

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Over Henselian `A` and algebraic `L / K`, every `σ : L ≃ₐ[K] L` preserves `B`. -/
theorem comap_algEquiv_eq_self [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A)
    (σ : L ≃ₐ[K] L) : B.comap σ.toRingHom = B :=
  eq_of_comap_eq A
    (by ext x; change σ (algebraMap K L x) ∈ B ↔ x ∈ A; rw [σ.commutes, ← hAB]; rfl) hAB

/-- Over Henselian `A` and algebraic `L / K`, `σ x ∈ B ↔ x ∈ B` for `σ : L ≃ₐ[K] L`. -/
theorem algEquiv_mem_iff [Algebra.IsAlgebraic K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) (σ : L ≃ₐ[K] L) {x : L} :
    σ x ∈ B ↔ x ∈ B := by
  have h := congrArg (fun S : ValuationSubring L ↦ x ∈ S) (comap_algEquiv_eq_self hAB σ)
  simpa [mem_comap] using h

/-- Over Henselian `A` and algebraic `L / K`, every `σ : L ≃ₐ[K] L` preserves `B.valuation`. -/
theorem valuation_algEquiv [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A)
    (σ : L ≃ₐ[K] L) (x : L) : B.valuation (σ x) = B.valuation x := by
  have hmono : ∀ (τ : L ≃ₐ[K] L) {y z : L},
      B.valuation y ≤ B.valuation z → B.valuation (τ y) ≤ B.valuation (τ z) := by
    intro τ y z hyz
    by_cases hz : z = 0
    · subst hz; have hy0 : y = 0 :=
        B.valuation.zero_iff.mp (nonpos_iff_eq_zero.mp (by simpa using hyz))
      subst hy0; simp
    · have hτz : τ z ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hz
      have hτdiv : τ (y / z) ∈ B :=
        (algEquiv_mem_iff hAB τ).mpr ((B.valuation_le_one_iff (y / z)).mp (by
          rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr hz))]
          exact hyz))
      rwa [map_div₀ τ, ← B.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr hτz))] at hτdiv
  have hle : ∀ (τ : L ≃ₐ[K] L) (y : L),
      B.valuation (τ y) ≤ B.valuation y → B.valuation (τ y) = B.valuation y := fun τ y hτy ↦ by
    have hanti : Antitone (fun k : ℕ ↦ B.valuation ((τ ^ k) y)) :=
      antitone_nat_of_succ_le fun k ↦ by
        induction k with
        | zero => simpa using hτy
        | succ k ih => simpa [pow_succ', AlgEquiv.mul_apply] using hmono τ ih
    have : Finite ((minpoly K y).rootSet L) :=
      (Polynomial.rootSet_finite (minpoly K y) L).to_subtype
    obtain ⟨i, j, hij, heq'⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦
      (⟨(τ ^ k) y, by rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)),
        ← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, minpoly.aeval, map_zero]⟩ :
        (minpoly K y).rootSet L)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq'.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hfix : (τ ^ (j - i)) y = y := (τ ^ i).injective (by
      change ((τ ^ i) * (τ ^ (j - i))) y = (τ ^ i) y
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]; exact (congrArg Subtype.val heq').symm)
    exact le_antisymm hτy (by calc B.valuation y = B.valuation ((τ ^ (j - i)) y) := by rw [hfix]
      _ ≤ B.valuation ((τ ^ 1) y) := hanti (Nat.sub_pos_of_lt hlt)
      _ = B.valuation (τ y) := by simp)
  rcases le_total (B.valuation (σ x)) (B.valuation x) with h1 | h2
  · exact hle σ x h1
  · simpa using (hle σ⁻¹ (σ x) (by simpa using h2)).symm

/-- Over Henselian `A`,
`σ ∈ B.inertiaGroup (L ≃ₐ[K] L) ↔ ∀ x ∈ B, σ x - x ∈ B.nonunits`. -/
theorem mem_inertiaGroup_iff_of_henselian [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A)
    {σ : L ≃ₐ[K] L} :
    σ ∈ B.inertiaGroup (L ≃ₐ[K] L) ↔ ∀ x ∈ B, σ x - x ∈ B.nonunits := by
  rw [mem_inertiaGroup_iff, isFrob_iff, mem_decompositionGroup_iff_forall]
  simpa [AlgEquiv.smul_def] using and_iff_right fun _ ↦ algEquiv_mem_iff hAB σ

/-- Over Henselian `A`,
`σ ∈ B.inertiaGroup (L ≃ₐ[K] L) ↔ ∀ x ∈ B, B.valuation (σ x - x) < 1`. -/
theorem mem_inertiaGroup_iff_valuation_lt_one [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A)
    {σ : L ≃ₐ[K] L} :
    σ ∈ B.inertiaGroup (L ≃ₐ[K] L) ↔ ∀ x ∈ B, B.valuation (σ x - x) < 1 := by
  rw [mem_inertiaGroup_iff_of_henselian hAB]; simp only [mem_nonunits_iff]

/-- Elementwise characterization of `ramificationGroup B K`. -/
theorem mem_ramificationGroup_iff {B : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ ramificationGroup B K ↔
      (∀ x : L, σ x ∈ B ↔ x ∈ B) ∧ ∀ x : L, x ≠ 0 → σ x / x - 1 ∈ B.nonunits := Iff.rfl

/-- Valuation characterization of `ramificationGroup B K`. -/
theorem mem_ramificationGroup_iff_valuation_sub_lt {B : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ ramificationGroup B K ↔
      (∀ x : L, σ x ∈ B ↔ x ∈ B) ∧ ∀ x : L, x ≠ 0 → B.valuation (σ x - x) < B.valuation x := by
  rw [mem_ramificationGroup_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  rw [B.mem_nonunits_iff, show σ x / x - 1 = (σ x - x) / x by field_simp [hx], map_div₀,
    div_lt_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr hx))]

/-- Over Henselian `A`,
`σ ∈ ramificationGroup B K ↔ ∀ x ≠ 0, B.valuation (σ x - x) < B.valuation x`. -/
theorem mem_ramificationGroup_iff_of_henselian [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A)
    {σ : L ≃ₐ[K] L} :
    σ ∈ ramificationGroup B K ↔ ∀ x : L, x ≠ 0 → B.valuation (σ x - x) < B.valuation x := by
  rw [mem_ramificationGroup_iff_valuation_sub_lt]
  exact and_iff_right fun _ ↦ algEquiv_mem_iff hAB σ

/-- Over Henselian `A` and algebraic `L / K`, `B.inertiaGroup (L ≃ₐ[K] L)` is normal in
`L ≃ₐ[K] L`. -/
theorem inertiaGroup_normal [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    (B.inertiaGroup (L ≃ₐ[K] L)).Normal := ⟨fun σ hσ τ ↦ by
  rw [mem_inertiaGroup_iff_valuation_lt_one hAB] at hσ ⊢; intro x hx
  rw [show (τ * σ * τ⁻¹) x - x = τ (σ (τ⁻¹ x) - τ⁻¹ x) by simp [AlgEquiv.mul_apply],
    valuation_algEquiv hAB]
  exact hσ (τ⁻¹ x) ((algEquiv_mem_iff hAB τ⁻¹).mpr hx)⟩

/-- Over Henselian `A` and algebraic `L / K`, `ramificationGroup B K` is normal in `L ≃ₐ[K] L`. -/
theorem ramificationGroup_normal [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    (ramificationGroup B K).Normal := ⟨fun σ hσ τ ↦ by
  rw [mem_ramificationGroup_iff_of_henselian hAB] at hσ ⊢; intro x hx
  rw [show (τ * σ * τ⁻¹) x - x = τ (σ (τ⁻¹ x) - τ⁻¹ x) by simp [AlgEquiv.mul_apply],
    valuation_algEquiv hAB, ← valuation_algEquiv hAB τ⁻¹ x]
  exact hσ (τ⁻¹ x) ((map_ne_zero_iff τ⁻¹ τ⁻¹.injective).mpr hx)⟩

/-- Over Henselian `A` and Galois `L / K`, `inertiaField B K` is Galois over `K`. -/
theorem isGalois_inertiaField [IsGalois K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    IsGalois K (inertiaField B K) :=
  have := inertiaGroup_normal hAB
  IsGalois.of_fixedField_normal_subgroup (B.inertiaGroup (L ≃ₐ[K] L))

/-- Over Henselian `A` and Galois `L / K`, `ramificationField B K` is Galois over `K`. -/
theorem isGalois_ramificationField [IsGalois K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    IsGalois K (ramificationField B K) :=
  have := ramificationGroup_normal hAB
  IsGalois.of_fixedField_normal_subgroup (ramificationGroup B K)

end Subgroups

/-! ### 2. Residue-Field Automorphism Action and the Inertia Field -/

section ResidueAction

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Contraction compatibility for any intermediate field `E : IntermediateField K L`. -/
theorem comap_intermediateField {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) (E : IntermediateField K L) :
    (B.comap (algebraMap E L)).comap (algebraMap K E) = A := by
  ext x; simp only [mem_comap, ← IsScalarTower.algebraMap_apply K E L, ← mem_comap (A := B), hAB]

/-- Over Henselian `A` and algebraic `L / K`, the canonical homomorphism
`(L ≃ₐ[K] L) →* (ResidueField B ≃ₐ[ResidueField A] ResidueField B)`. -/
noncomputable def residueAutHom [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    (L ≃ₐ[K] L) →* (ResidueField B ≃ₐ[ResidueField A] ResidueField B) := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  exact
    { toFun := fun σ ↦ residueFieldEquivOfAlgEquiv hAB hAB σ (comap_algEquiv_eq_self hAB σ)
      map_one' := by
        ext r; obtain ⟨x, rfl⟩ := residue_surjective r
        exact residueFieldEquivOfRingEquiv_residue (1 : L ≃ₐ[K] L).toRingEquiv
          (comap_algEquiv_eq_self hAB 1) x
      map_mul' := fun σ τ ↦ by
        ext r; obtain ⟨x, rfl⟩ := residue_surjective r
        change residueFieldEquivOfRingEquiv (σ * τ).toRingEquiv (comap_algEquiv_eq_self hAB (σ * τ))
            (residue B x) =
          residueFieldEquivOfRingEquiv σ.toRingEquiv (comap_algEquiv_eq_self hAB σ)
            (residueFieldEquivOfRingEquiv τ.toRingEquiv (comap_algEquiv_eq_self hAB τ)
              (residue B x))
        simp_rw [residueFieldEquivOfRingEquiv_residue]; rfl }

/-- Evaluation of `residueAutHom hAB σ` on `IsLocalRing.residue B x`. -/
@[simp]
theorem residueAutHom_residue [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A)
    (σ : L ≃ₐ[K] L) (x : B) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    residueAutHom hAB σ (residue B x) =
      residue B ⟨σ x.val, (algEquiv_mem_iff hAB σ).mpr x.property⟩ := rfl

/-- The kernel of `residueAutHom hAB` is `B.inertiaGroup (L ≃ₐ[K] L)`. -/
theorem ker_residueAutHom [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    (residueAutHom hAB).ker = B.inertiaGroup (L ≃ₐ[K] L) := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  ext σ; rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertiaGroup_iff_of_henselian hAB]
  constructor
  · intro h x hx
    have hres := h (residue B ⟨x, hx⟩); rw [residueAutHom_residue] at hres
    change residue B ⟨σ x, _⟩ = residue B ⟨x, hx⟩ at hres
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at hres; exact coe_mem_nonunits_iff.mpr hres
  · intro h r; obtain ⟨x, rfl⟩ := residue_surjective r; rw [residueAutHom_residue]
    change residue B ⟨σ x.val, _⟩ = residue B x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact coe_mem_nonunits_iff.mp
        (h x.val x.property)

private theorem exists_residue_minpoly_split_galois [IsGalois K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) (y : B) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    ∃ pA : A[X], pA.Monic ∧ (pA.map (residue A)).map (residueFieldMap hAB) ≠ 0 ∧
      aeval (residue B y) (pA.map (residue A)) = 0 ∧
      ((pA.map (residue A)).map (residueFieldMap hAB)).Splits ∧
      ∀ β : ResidueField B, aeval β (pA.map (residue A)) = 0 →
        ∃ σ : L ≃ₐ[K] L, β = residue B ⟨σ y.val, (algEquiv_mem_iff hAB σ).mpr y.property⟩ := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  have hy_int : IsIntegral A y.val := by
    rw [← mem_algebraicExtension_iff A, ← (eq_algebraicExtension_iff A).mpr hAB]; exact y.property
  let pA : A[X] := minpoly A y.val; have hpA_mon : pA.Monic := minpoly.monic hy_int
  have : IsIntegrallyClosed A := by
    change IsIntegrallyClosed A.toSubring; rw [← A.integer_valuation]; infer_instance
  have hpK_eq := minpoly.isIntegrallyClosed_eq_field_fractions' K hy_int
  have hsplitL : ((minpoly K y.val).map (algebraMap K L)).Splits := IsGalois.splits (F := K) y.val
  have hmonL : ((minpoly K y.val).map (algebraMap K L)).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral y.val)).map _
  have hroots_eval : ∀ z ∈ ((minpoly K y.val).map (algebraMap K L)).roots,
      aeval z (minpoly K y.val) = 0 := fun z hz ↦ by
    rwa [mem_roots hmonL.ne_zero, IsRoot.def, ← eval₂_eq_eval_map] at hz
  have hroots_mem : ∀ z ∈ ((minpoly K y.val).map (algebraMap K L)).roots, z ∈ B := fun z hz ↦ by
    rw [(eq_algebraicExtension_iff A).mpr hAB, mem_algebraicExtension_iff A]
    refine ⟨pA, hpA_mon, ?_⟩; change eval₂ (algebraMap A L) z pA = 0
    rw [show (algebraMap A L : A →+* L) = (algebraMap K L).comp (algebraMap A K) from rfl,
      ← eval₂_map, ← hpK_eq]; exact hroots_eval z hz
  let pB : B[X] := pA.map (restrictAlgebraMap hAB)
  have hpB_map : pB.map B.subtype = (minpoly K y.val).map (algebraMap K L) := by
    simp only [pB, hpK_eq, Polynomial.map_map]; congr 1
  let msB : Multiset B :=
    ((minpoly K y.val).map (algebraMap K L)).roots.attach.map fun z ↦
        (⟨z.val, hroots_mem z.val z.property⟩ : B)
  have hpB_eq : pB = (msB.map fun r : B ↦ X - C r).prod := by
    apply Polynomial.map_injective B.subtype B.subtype_injective
    rw [hpB_map, Polynomial.map_multiset_prod, Multiset.map_map,
      hsplitL.eq_prod_roots_of_monic hmonL]
    congr 1; simp only [msB, Multiset.map_map, Function.comp_def, Polynomial.map_sub, map_X, map_C]
    conv_lhs => rw [← Multiset.attach_map_val ((minpoly K y.val).map (algebraMap K L)).roots]
    rw [Multiset.map_map]; rfl
  have hmap_comm : (pA.map (residue A)).map (residueFieldMap hAB) = pB.map (residue B) := by
    simp only [pB, Polynomial.map_map]; congr 1
  have hred_eq : (pA.map (residue A)).map (residueFieldMap hAB) =
      (msB.map fun r : B ↦ X - C (residue B r)).prod := by
    rw [hmap_comm, hpB_eq, Polynomial.map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)
  refine ⟨pA, hpA_mon, ((hpA_mon.map (residue A)).map (residueFieldMap hAB)).ne_zero, ?_, ?_, ?_⟩
  · rw [aeval_def, eval₂_eq_eval_map]
    change ((pA.map (residue A)).map (residueFieldMap hAB)).eval (residue B y) = 0
    have hyB : pB.eval y = 0 := B.subtype_injective (by
      rw [map_zero, ← eval_map_apply, hpB_map, ← eval₂_eq_eval_map, ← aeval_def]
      exact minpoly.aeval K y.val)
    rw [hmap_comm, eval_map_apply, hyB, map_zero]
  · rw [hred_eq]; exact Splits.multisetProd fun q hq ↦ by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hq; exact Splits.X_sub_C _
  · intro β hβ; rw [aeval_def, eval₂_eq_eval_map] at hβ
    change ((pA.map (residue A)).map (residueFieldMap hAB)).eval β = 0 at hβ
    rw [hred_eq, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hβ
    obtain ⟨q, hq, hq0⟩ := hβ; obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic y.val)
      (hroots_eval z.val z.property)
    exact ⟨σ, (sub_eq_zero.mp (by simpa using hq0)).trans
      (congrArg (residue B) (Subtype.ext hσ.symm))⟩

/-- For finite Galois `L / K` over Henselian `A`, `ResidueField B / ResidueField A` is normal. -/
theorem normal_residueField [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    Normal (ResidueField A) (ResidueField B) := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  have := finiteDimensional_residueField_of_comap_eq hAB
  refine ⟨fun α ↦ ?_⟩; obtain ⟨y, rfl⟩ := residue_surjective α
  obtain ⟨pA, -, hp_ne, hp_root, hp_split, -⟩ := exists_residue_minpoly_split_galois hAB y
  exact hp_split.of_dvd hp_ne (Polynomial.map_dvd _ (minpoly.dvd (ResidueField A) _ hp_root))

/-- **Surjectivity of `residueAutHom`** over Henselian `A` and finite Galois `L / K`. -/
theorem residueAutHom_surjective [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    Function.Surjective (residueAutHom hAB) := by
  intro _ τ
  have := finiteDimensional_residueField_of_comap_eq hAB; have := normal_residueField hAB
  let S := separableClosure (ResidueField A) (ResidueField B)
  have : FiniteDimensional (ResidueField A) S :=
    FiniteDimensional.of_injective S.val.toLinearMap S.val.injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ResidueField A) S
  obtain ⟨y, hy⟩ := residue_surjective (α : ResidueField B)
  obtain ⟨pA, -, -, hp_root, -, hconj⟩ := exists_residue_minpoly_split_galois hAB y
  obtain ⟨σ, hσ⟩ := hconj (τ (residue B y)) (by
    rw [← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, hp_root, map_zero])
  refine ⟨σ, ?_⟩
  have hagree_S : ∀ s : S, residueAutHom hAB σ (s : ResidueField B) = τ (s : ResidueField B) := by
    let φ₁ : S →ₐ[ResidueField A] ResidueField B := (residueAutHom hAB σ).toAlgHom.comp S.val
    let φ₂ : S →ₐ[ResidueField A] ResidueField B := τ.toAlgHom.comp S.val
    have hφ : φ₁ = φ₂ := by
      have hle : Algebra.adjoin (ResidueField A) {α} ≤ AlgHom.equalizer φ₁ φ₂ := by
        rw [Algebra.adjoin_le_iff]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
        change residueAutHom hAB σ (α : ResidueField B) = τ (α : ResidueField B)
        rw [← hy, residueAutHom_residue, hσ]
      have htop : Algebra.adjoin (ResidueField A) {α} = ⊤ := by
        simpa [hα] using (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (F := ResidueField A) (Algebra.IsAlgebraic.isAlgebraic α)).symm
      ext s; exact (htop ▸ hle) (Algebra.mem_top : s ∈ (⊤ : Subalgebra (ResidueField A) S))
    exact fun s ↦ DFunLike.congr_fun hφ s
  have hring : (residueAutHom hAB σ).toRingHom = τ.toRingHom :=
    IsPurelyInseparable.injective_comp_algebraMap S (ResidueField B) (L := ResidueField B)
      (RingHom.ext hagree_S)
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun hring x

private theorem finrank_inertiaField_eq_finrank_separableClosure
    [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    Module.finrank K (inertiaField B K) =
      Module.finrank (ResidueField A) (separableClosure (ResidueField A) (ResidueField B)) := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  have := finiteDimensional_residueField_of_comap_eq hAB; have := normal_residueField hAB
  have := inertiaGroup_normal hAB; have := isGalois_inertiaField hAB
  let S := separableClosure (ResidueField A) (ResidueField B)
  have : FiniteDimensional (ResidueField A) S :=
    FiniteDimensional.of_injective S.val.toLinearMap S.val.injective
  have : IsGalois (ResidueField A) S := inferInstance
  let e₁ : (L ≃ₐ[K] L) ⧸ B.inertiaGroup (L ≃ₐ[K] L) ≃*
      (ResidueField B ≃ₐ[ResidueField A] ResidueField B) :=
    (QuotientGroup.quotientMulEquivOfEq (ker_residueAutHom hAB).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (residueAutHom hAB)
        (residueAutHom_surjective hAB))
  have hres_bij : Function.Bijective
      (AlgEquiv.restrictNormalHom (F := ResidueField A) (K₁ := ResidueField B) S) := by
    refine ⟨(injective_iff_map_eq_one _).mpr fun τ hτ ↦ ?_, AlgEquiv.restrictNormalHom_surjective _⟩
    have hagree : ∀ s : S, τ (s : ResidueField B) = (s : ResidueField B) := fun s ↦ by
      simpa [show τ.restrictNormal S = AlgEquiv.restrictNormalHom S τ from rfl, hτ] using
        (AlgEquiv.restrictNormal_commutes τ S s).symm
    have hring : τ.toRingHom =
        (1 : ResidueField B ≃ₐ[ResidueField A] ResidueField B).toRingHom :=
      IsPurelyInseparable.injective_comp_algebraMap S (ResidueField B) (L := ResidueField B)
        (RingHom.ext hagree)
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun hring x
  let e₂ : (ResidueField B ≃ₐ[ResidueField A] ResidueField B) ≃* (S ≃ₐ[ResidueField A] S) :=
    MulEquiv.ofBijective _ hres_bij
  calc Module.finrank K (inertiaField B K)
      = Nat.card (inertiaField B K ≃ₐ[K] inertiaField B K) :=
        (IsGalois.card_aut_eq_finrank K (inertiaField B K)).symm
    _ = Nat.card ((L ≃ₐ[K] L) ⧸ B.inertiaGroup (L ≃ₐ[K] L)) :=
        Nat.card_congr
          (IsGalois.normalAutEquivQuotient (B.inertiaGroup (L ≃ₐ[K] L))).symm.toEquiv
    _ = Nat.card (ResidueField B ≃ₐ[ResidueField A] ResidueField B) := Nat.card_congr e₁.toEquiv
    _ = Nat.card (S ≃ₐ[ResidueField A] S) := Nat.card_congr e₂.toEquiv
    _ = Module.finrank (ResidueField A) S := IsGalois.card_aut_eq_finrank (ResidueField A) S

/-- Over Henselian `A` and finite Galois `L / K`, `ResidueField B` is purely inseparable over
`ResidueField (B.comap (algebraMap (inertiaField B K) L))`. -/
theorem isPurelyInseparable_residueField_over_inertiaField
    [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    let BI : ValuationSubring (inertiaField B K) := B.comap (algebraMap (inertiaField B K) L)
    let _ : Algebra (ResidueField BI) (ResidueField B) :=
      (residueFieldMap (B := B) (A := BI) rfl).toAlgebra
    IsPurelyInseparable (ResidueField BI) (ResidueField B) := by
  classical
  let BI : ValuationSubring (inertiaField B K) := B.comap (algebraMap (inertiaField B K) L)
  have hBI : B.comap (algebraMap (inertiaField B K) L) = BI := rfl
  let _ : Algebra (ResidueField BI) (ResidueField B) := (residueFieldMap hBI).toAlgebra
  have := henselianLocalRing_of_comap_eq A (comap_intermediateField hAB (inertiaField B K))
  have := IsGalois.tower_top_of_isGalois K (inertiaField B K) L
  have := finiteDimensional_residueField_of_comap_eq hBI
  rw [isPurelyInseparable_iff]; intro α; refine ⟨Algebra.IsIntegral.isIntegral α, fun hsep ↦ ?_⟩
  obtain ⟨y, rfl⟩ := residue_surjective α
  obtain ⟨pI, -, hpI_ne, hpI_root, hpI_split, hpI_conj⟩ := exists_residue_minpoly_split_galois hBI y
  have hall_eq : ∀ β : ResidueField B, aeval β (pI.map (residue BI)) = 0 → β = residue B y := by
    intro β hβ; obtain ⟨σ, rfl⟩ := hpI_conj β hβ; let σK : L ≃ₐ[K] L := σ.restrictScalars K
    have hσK_mem : σK ∈ B.inertiaGroup (L ≃ₐ[K] L) := by
      rw [← IntermediateField.fixingSubgroup_fixedField (B.inertiaGroup (L ≃ₐ[K] L)),
        ← inertiaField_def]
      exact (IntermediateField.mem_fixingSubgroup_iff _ σK).mpr fun z hz ↦ σ.commutes ⟨z, hz⟩
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    have hker : residueAutHom hAB σK = 1 := by
      rw [← MonoidHom.mem_ker, ker_residueAutHom hAB]; exact hσK_mem
    have hres := AlgEquiv.congr_fun hker (residue B y)
    rw [residueAutHom_residue, AlgEquiv.one_apply] at hres; exact hres
  let m := minpoly (ResidueField BI) (residue B y)
  have hm_mon : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hm_dvd : m ∣ pI.map (residue BI) := minpoly.dvd _ _ hpI_root
  have hm_split := hpI_split.of_dvd hpI_ne (Polynomial.map_dvd (residueFieldMap hBI) hm_dvd)
  have hm_deg1 : m.natDegree ≤ 1 := by
    rw [← hm_mon.natDegree_map (residueFieldMap hBI), ← splits_iff_card_roots.mp hm_split,
      ← Multiset.toFinset_card_of_nodup (nodup_roots (Polynomial.Separable.map hsep))]
    refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_
    rw [Multiset.mem_toFinset, mem_roots (hm_mon.map _).ne_zero, IsRoot.def] at hb₁ hb₂
    obtain ⟨q, hq⟩ := hm_dvd
    have hev : ∀ b, (m.map (residueFieldMap hBI)).eval b = 0 →
        aeval b (pI.map (residue BI)) = 0 := fun b hb ↦ by
      rw [hq, aeval_def, eval₂_eq_eval_map]
      change ((m * q).map (residueFieldMap hBI)).eval b = 0
      rw [Polynomial.map_mul, eval_mul, hb, zero_mul]
    exact (hall_eq b₁ (hev b₁ hb₁)).trans (hall_eq b₂ (hev b₂ hb₂)).symm
  have hm_eq1 := le_antisymm hm_deg1 (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _))
  have hm_lin : m = X + C (m.coeff 0) := by
    simpa [← hm_eq1, hm_mon.coeff_natDegree] using eq_X_add_C_of_natDegree_le_one hm_eq1.le
  have hroot_m := minpoly.aeval (ResidueField BI) (residue B y)
  rw [show minpoly (ResidueField BI) (residue B y) = m from rfl, hm_lin, map_add, aeval_X, aeval_C,
    add_eq_zero_iff_eq_neg, ← map_neg] at hroot_m
  exact ⟨-m.coeff 0, hroot_m.symm⟩

private theorem separableClosure_le_range_inertiaField [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    let BI := B.comap (algebraMap (inertiaField B K) L)
    let hBI : B.comap (algebraMap (inertiaField B K) L) = BI := rfl
    let hABI : BI.comap (algebraMap K (inertiaField B K)) = A := comap_intermediateField hAB _
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    let _ : Algebra (ResidueField A) (ResidueField BI) := (residueFieldMap hABI).toAlgebra
    let φ : ResidueField BI →ₐ[ResidueField A] ResidueField B :=
      { residueFieldMap hBI with commutes' := residueFieldMap_apply_residueFieldMap hABI hBI hAB }
    separableClosure (ResidueField A) (ResidueField B) ≤ φ.fieldRange := by
  intro BI hBI hABI _ _ φ
  let _ : Algebra (ResidueField BI) (ResidueField B) := (residueFieldMap hBI).toAlgebra
  have := finiteDimensional_residueField_of_comap_eq hAB
  have hpure := isPurelyInseparable_residueField_over_inertiaField hAB
  have : IsPurelyInseparable φ.fieldRange (ResidueField B) := by
    have : ExpChar φ.fieldRange (ringExpChar (ResidueField BI)) :=
      expChar_of_injective_ringHom (AlgEquiv.ofInjectiveField φ).injective _
    rw [isPurelyInseparable_iff_pow_mem _ (ringExpChar (ResidueField BI))] at hpure ⊢
    intro x; obtain ⟨n, r, hr⟩ := hpure x; exact ⟨n, ⟨φ r, r, rfl⟩, hr⟩
  exact separableClosure_le (F := ResidueField A) (E := ResidueField B) φ.fieldRange

/-- Over Henselian `A` and finite Galois `L / K`, `f(K^i / K) = [K^i : K]`. -/
theorem inertiaField_inertiaDegree_eq_finrank [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    inertiaDegree (comap_intermediateField hAB (inertiaField B K)) =
      Module.finrank K (inertiaField B K) := by
  let BI := B.comap (algebraMap (inertiaField B K) L)
  have hBI : B.comap (algebraMap (inertiaField B K) L) = BI := rfl
  have hABI : BI.comap (algebraMap K (inertiaField B K)) = A := comap_intermediateField hAB _
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField BI) := (residueFieldMap hABI).toAlgebra
  have := finiteDimensional_residueField_of_comap_eq hAB
  have := finiteDimensional_residueField_of_comap_eq hABI
  let φ : ResidueField BI →ₐ[ResidueField A] ResidueField B :=
    { residueFieldMap hBI with commutes' := residueFieldMap_apply_residueFieldMap hABI hBI hAB }
  have hle_fin :
      Module.finrank (ResidueField A) (separableClosure (ResidueField A) (ResidueField B)) ≤
        inertiaDegree hABI := by
    rw [inertiaDegree_def]
    calc Module.finrank (ResidueField A) (separableClosure (ResidueField A) (ResidueField B))
        ≤ Module.finrank (ResidueField A) φ.fieldRange :=
          Submodule.finrank_mono (show (separableClosure (ResidueField A)
            (ResidueField B)).toSubmodule ≤ φ.fieldRange.toSubmodule from
              separableClosure_le_range_inertiaField hAB)
      _ = Module.finrank (ResidueField A) (ResidueField BI) :=
          (AlgEquiv.ofInjectiveField φ).symm.toLinearEquiv.finrank_eq
  exact le_antisymm (inertiaDegree_le_finrank hABI)
    (finrank_inertiaField_eq_finrank_separableClosure hAB ▸ hle_fin)

/-- Over Henselian `A` and finite Galois `L / K`, `K^i` is unramified over `K`:
`e(K^i / K) = 1`. -/
theorem inertiaField_extRamificationIndex_eq_one [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    extRamificationIndex (comap_intermediateField hAB (inertiaField B K)) = 1 := by
  have hABI := comap_intermediateField hAB (inertiaField B K)
  have hineq := extRamificationIndex_mul_inertiaDegree_le_finrank hABI
  rw [inertiaField_inertiaDegree_eq_finrank hAB] at hineq
  have he_pos := extRamificationIndex_pos hABI
  have hdeg_pos : 0 < Module.finrank K (inertiaField B K) := Module.finrank_pos
  exact le_antisymm (by nlinarith) he_pos

/-- Over Henselian `A` and finite Galois `L / K`, `ResidueField (B ∩ K^i)` is separable over
`ResidueField A`. -/
theorem inertiaField_residueField_isSeparable [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    let hABI := comap_intermediateField hAB (inertiaField B K)
    let _ : Algebra (ResidueField A)
      (ResidueField (B.comap (algebraMap (inertiaField B K) L))) := (residueFieldMap hABI).toAlgebra
    Algebra.IsSeparable (ResidueField A)
      (ResidueField (B.comap (algebraMap (inertiaField B K) L))) := by
  intro hABI _
  let BI := B.comap (algebraMap (inertiaField B K) L)
  have hBI : B.comap (algebraMap (inertiaField B K) L) = BI := rfl
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  have := finiteDimensional_residueField_of_comap_eq hAB
  let φ : ResidueField BI →ₐ[ResidueField A] ResidueField B :=
    { residueFieldMap hBI with commutes' := residueFieldMap_apply_residueFieldMap hABI hBI hAB }
  have hdim_eq :
      Module.finrank (ResidueField A) (separableClosure (ResidueField A) (ResidueField B)) =
        Module.finrank (ResidueField A) φ.fieldRange := by
    rw [← finrank_inertiaField_eq_finrank_separableClosure hAB,
      ← inertiaField_inertiaDegree_eq_finrank hAB, inertiaDegree_def]
    exact (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finrank_eq
  have hS_eq : separableClosure (ResidueField A) (ResidueField B) = φ.fieldRange := by
    have hsub : (separableClosure (ResidueField A) (ResidueField B)).toSubmodule =
        φ.fieldRange.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq (separableClosure_le_range_inertiaField hAB) hdim_eq
    ext x; exact SetLike.ext_iff.mp hsub x
  exact Algebra.IsSeparable.of_algHom (ResidueField A) _
    ((AlgEquiv.ofInjectiveField φ).trans (IntermediateField.equivOfEq hS_eq.symm)).toAlgHom

end ResidueAction

/-! ### 3. Kummer Value-Group Pairing and Ramification Group Structure -/

section RamificationGroupAndPairing

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Dichotomy of `ringExpChar F`: either `1` with `CharZero F`, or prime `p` with `CharP F p`. -/
theorem ringExpChar_cases (F : Type*) [Field F] :
    (ringExpChar F = 1 ∧ CharZero F) ∨ (Nat.Prime (ringExpChar F) ∧ CharP F (ringExpChar F)) := by
  obtain ⟨q, hq⟩ := ExpChar.exists F; have hqr := ringExpChar.eq F q
  rcases hq with _ | hprime
  · exact Or.inl ⟨hqr, inferInstance⟩
  · exact Or.inr ⟨hqr ▸ hprime, hqr ▸ inferInstance⟩

/-- Compatible valuation extensions preserve the exponential characteristic of residue fields. -/
theorem ringExpChar_residueField_eq {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    ringExpChar (ResidueField B) = ringExpChar (ResidueField A) := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  have := expChar_of_injective_algebraMap (RingHom.injective (residueFieldMap hAB))
    (ringExpChar (ResidueField A))
  exact ringExpChar.eq (ResidueField B) (ringExpChar (ResidueField A))

private theorem card_monoidHom_units_dvd_and_coprime {G : Type*} {F : Type*} [CommGroup G]
    [Finite G] [Field F] :
    Nat.card (G →* Fˣ) ∣ Nat.card G ∧ Nat.Coprime (ringExpChar F) (Nat.card (G →* Fˣ)) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hne : ∀ i, NeZero (n i) := fun i ↦ NeZero.of_gt (hn i)
  let e0 : (G →* Fˣ) ≃* (((i : ι) → Multiplicative (ZMod (n i))) →* Fˣ) :=
    { toFun := fun f ↦ f.comp e.symm.toMonoidHom
      invFun := fun g ↦ g.comp e.toMonoidHom
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp
      map_mul' := fun f₁ f₂ ↦ by ext x; rfl }
  let e1 : (G →* Fˣ) ≃* ((i : ι) → (Multiplicative (ZMod (n i)) →* Fˣ)) :=
    e0.trans (Pi.monoidHomMulEquiv _ Fˣ)
  have hcyc : ∀ i, Nat.card (Multiplicative (ZMod (n i)) →* Fˣ) ∣ n i := fun i ↦ by
    obtain ⟨ec⟩ := IsCyclic.monoidHom_mulEquiv_rootsOfUnity (Multiplicative (ZMod (n i))) Fˣ
    have hcard_i : Nat.card (Multiplicative (ZMod (n i))) = n i := by
      simp [Nat.card_eq_fintype_card, ZMod.card]
    rw [Nat.card_congr (ec.trans (rootsOfUnityUnitsMulEquiv F _)).toEquiv, hcard_i]
    obtain ⟨g, hg⟩ := (rootsOfUnity.isCyclic F (n i)).exists_generator
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
    exact orderOf_dvd_of_pow_eq_one (Subtype.ext ((mem_rootsOfUnity (n i) g.val).mp g.property))
  have hdvd : Nat.card (G →* Fˣ) ∣ Nat.card G := by
    rw [Nat.card_congr e1.toEquiv, Nat.card_congr e.toEquiv, Nat.card_pi, Nat.card_pi]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ by
      simpa [Nat.card_eq_fintype_card, ZMod.card] using hcyc i
  have : Finite (G →* Fˣ) := Nat.finite_of_card_ne_zero fun h0 ↦
    (Nat.card_pos (α := G)).ne' (zero_dvd_iff.mp (h0 ▸ hdvd))
  refine ⟨hdvd, ?_⟩
  rcases ringExpChar_cases F with ⟨h1p, _⟩ | ⟨hp, _⟩
  · rw [h1p]; exact Nat.coprime_one_left _
  · rw [hp.coprime_iff_not_dvd]; intro hd; have : Fact (Nat.Prime (ringExpChar F)) := ⟨hp⟩
    obtain ⟨f, hf⟩ := exists_prime_orderOf_dvd_card' (G := G →* Fˣ) (ringExpChar F) hd
    have hf1 : f = 1 := by
      ext g; exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
        have hfg : ((f g : Fˣ) : F) ^ ringExpChar F = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, ← hf, pow_orderOf_eq_one]; rfl
        rw [sub_pow_char, MonoidHom.one_apply, Units.val_one, one_pow, hfg, sub_self]))
    rw [hf1, orderOf_one] at hf; exact hp.ne_one hf.symm

private theorem residue_ratio_eq_of_valuation_eq [Algebra.IsAlgebraic K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) (σ : B.inertiaGroup (L ≃ₐ[K] L)) {x y : L}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : B.valuation x = B.valuation y)
    (hx_mem : σ.val x / x ∈ B := (B.valuation_le_one_iff _).mp (by
      rw [map_div₀, valuation_algEquiv hAB σ.val x, div_self (B.valuation.ne_zero_iff.mpr hx)]))
    (hy_mem : σ.val y / y ∈ B := (B.valuation_le_one_iff _).mp (by
      rw [map_div₀, valuation_algEquiv hAB σ.val y, div_self (B.valuation.ne_zero_iff.mpr hy)])) :
    residue B ⟨σ.val x / x, hx_mem⟩ = residue B ⟨σ.val y / y, hy_mem⟩ := by
  have hu_val : B.valuation (x / y) = 1 := by rw [map_div₀, hxy, div_self (by simp [hy])]
  have hu_mem : x / y ∈ B := (B.valuation_le_one_iff _).mp hu_val.le
  have hres_u : residue B ⟨σ.val (x / y), (algEquiv_mem_iff hAB σ.val).mpr hu_mem⟩ =
      residue B ⟨x / y, hu_mem⟩ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact coe_mem_nonunits_iff.mp ((mem_inertiaGroup_iff_of_henselian hAB).mp σ.property
        (x / y) hu_mem)
  apply mul_right_cancel₀
    ((residue_ne_zero_iff_isUnit _).mpr ((B.valuation_eq_one_iff ⟨x / y, hu_mem⟩).mpr hu_val))
  have hmul : (⟨σ.val x / x, hx_mem⟩ : B) * ⟨x / y, hu_mem⟩ =
      ⟨σ.val y / y, hy_mem⟩ * ⟨σ.val (x / y), (algEquiv_mem_iff hAB σ.val).mpr hu_mem⟩ := by
    ext; simp only [MulMemClass.coe_mul, map_div₀]
    field_simp [hx, hy, (map_ne_zero_iff σ.val σ.val.injective).mpr hy]
  rw [← map_mul, hmul, map_mul, hres_u]

/-- **Kummer / value-group pairing** `G^i →* (Γ_L / Γ_K →* κ_Lˣ)` over Henselian `A`. -/
noncomputable def ramificationPairing [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    B.inertiaGroup (L ≃ₐ[K] L) →*
      (((B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hAB).range) →* (ResidueField B)ˣ) where
  toFun σ := QuotientGroup.lift (mapValueGroupUnits hAB).range
    ({ toFun := fun δ ↦
        let u := (exists_units_valuation_eq B δ).choose
        let hv : B.valuation (σ.val u / u) = 1 := by
          rw [map_div₀, valuation_algEquiv hAB σ.val u, div_self (by simp [u.ne_zero])]
        let hmem : σ.val u / u ∈ B := (B.valuation_le_one_iff _).mp hv.le
        Units.mk0 (residue B ⟨σ.val u / u, hmem⟩) ((residue_ne_zero_iff_isUnit _).mpr
          ((B.valuation_eq_one_iff ⟨σ.val u / u, hmem⟩).mpr hv))
       map_one' := by
        let u := (exists_units_valuation_eq B 1).choose
        have hu : B.valuation u = 1 := by
          simpa using congrArg Units.val (exists_units_valuation_eq B 1).choose_spec
        apply Units.ext; change residue B ⟨σ.val u / u, _⟩ = 1
        rw [residue_ratio_eq_of_valuation_eq hAB σ u.ne_zero one_ne_zero
          (hu.trans (map_one _).symm)]
        have h1 : (⟨σ.val 1 / 1, (B.valuation_le_one_iff _).mp (by simp)⟩ : B) = 1 := by ext; simp
        rw [h1, map_one]
       map_mul' := fun δ₁ δ₂ ↦ by
        let u₁ := (exists_units_valuation_eq B δ₁).choose
        let u₂ := (exists_units_valuation_eq B δ₂).choose
        let u₁₂ := (exists_units_valuation_eq B (δ₁ * δ₂)).choose
        have hval : B.valuation u₁₂ = B.valuation (u₁ * u₂ : L) := by
          have h12 := congrArg Units.val (exists_units_valuation_eq B (δ₁ * δ₂)).choose_spec
          rw [Units.val_mul, ← congrArg Units.val (exists_units_valuation_eq B δ₁).choose_spec,
            ← congrArg Units.val (exists_units_valuation_eq B δ₂).choose_spec] at h12
          simpa [map_mul] using h12
        apply Units.ext
        change residue B ⟨σ.val u₁₂ / u₁₂, _⟩ =
          residue B ⟨σ.val u₁ / u₁, _⟩ * residue B ⟨σ.val u₂ / u₂, _⟩
        rw [residue_ratio_eq_of_valuation_eq hAB σ u₁₂.ne_zero (mul_ne_zero u₁.ne_zero u₂.ne_zero)
          hval, ← map_mul]
        congr 1; ext; simp only [MulMemClass.coe_mul, map_mul]; ring } :
      (B.ValueGroup)ˣ →* (ResidueField B)ˣ)
    (fun δ hδ ↦ by
      rw [MonoidHom.mem_ker]; obtain ⟨x, hx0, hx⟩ := (mem_range_mapValueGroupUnits_iff hAB).mp hδ
      have hxL : algebraMap K L x ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hx0
      let u := (exists_units_valuation_eq B δ).choose
      apply Units.ext; change residue B ⟨σ.val u / u, _⟩ = 1
      rw [residue_ratio_eq_of_valuation_eq hAB σ u.ne_zero hxL
        ((congrArg Units.val (exists_units_valuation_eq B δ).choose_spec).trans hx.symm)]
      have h1 : (⟨σ.val (algebraMap K L x) / algebraMap K L x, (B.valuation_le_one_iff _).mp (by
          rw [σ.val.commutes, div_self hxL, map_one])⟩ : B) = 1 := by
        ext; simp [σ.val.commutes, div_self hxL]
      rw [h1, map_one])
  map_one' := MonoidHom.ext fun q ↦ by
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q; rw [QuotientGroup.lift_mk]
    let u := (exists_units_valuation_eq B δ).choose
    apply Units.ext; change residue B ⟨(1 : L ≃ₐ[K] L) u / u, _⟩ = 1
    have h1 : (⟨(1 : L ≃ₐ[K] L) u / u, (B.valuation_le_one_iff _).mp (by simp)⟩ : B) = 1 := by
      ext; simp
    rw [h1, map_one]
  map_mul' σ τ := MonoidHom.ext fun q ↦ by
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [QuotientGroup.lift_mk, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.mul_apply]
    let u := (exists_units_valuation_eq B δ).choose
    have hτu : τ.val u ≠ 0 := (map_ne_zero_iff τ.val τ.val.injective).mpr u.ne_zero
    apply Units.ext; change residue B ⟨(σ * τ).val u / u, _⟩ =
      residue B ⟨σ.val u / u, _⟩ * residue B ⟨τ.val u / u, _⟩
    rw [← residue_ratio_eq_of_valuation_eq hAB σ hτu u.ne_zero (valuation_algEquiv hAB τ.val u),
      ← map_mul]
    congr 1; ext; change σ.val (τ.val u) / u = σ.val (τ.val u) / τ.val u * (τ.val u / u)
    field_simp [u.ne_zero, hτu]

/-- Evaluation of `ramificationPairing hAB σ` on the coset of `B.valuation x` for `x ≠ 0`. -/
theorem ramificationPairing_apply_mk [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A)
    (σ : B.inertiaGroup (L ≃ₐ[K] L)) {x : L} (hx : x ≠ 0) :
    ((ramificationPairing hAB σ (QuotientGroup.mk (s := (mapValueGroupUnits hAB).range)
      (Units.mk0 (B.valuation x) (B.valuation.ne_zero_iff.mpr hx))) : (ResidueField B)ˣ) :
      ResidueField B) =
      residue B ⟨σ.val x / x, (B.valuation_le_one_iff _).mp (by
        rw [map_div₀, valuation_algEquiv hAB σ.val x, div_self (by simp [hx])])⟩ :=
  let δ := Units.mk0 (B.valuation x) (B.valuation.ne_zero_iff.mpr hx)
  residue_ratio_eq_of_valuation_eq hAB σ (exists_units_valuation_eq B δ).choose.ne_zero hx
    (congrArg Units.val (exists_units_valuation_eq B δ).choose_spec)

/-- The kernel of `ramificationPairing hAB` corresponds to `ramificationGroup B K`. -/
theorem ker_ramificationPairing [Algebra.IsAlgebraic K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    (ramificationPairing hAB).ker =
      (ramificationGroup B K).subgroupOf (B.inertiaGroup (L ≃ₐ[K] L)) := by
  ext σ; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_ramificationGroup_iff,
    and_iff_right fun _ ↦ algEquiv_mem_iff hAB σ.val]
  constructor
  · intro hker x hx
    have hq := congrArg (fun f ↦ ((f (QuotientGroup.mk (s := (mapValueGroupUnits hAB).range)
      (Units.mk0 (B.valuation x) (B.valuation.ne_zero_iff.mpr hx))) : (ResidueField B)ˣ) :
      ResidueField B)) hker
    rw [ramificationPairing_apply_mk hAB σ hx] at hq
    change residue B ⟨σ.val x / x, _⟩ = residue B 1 at hq
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at hq; exact coe_mem_nonunits_iff.mpr hq
  · intro hram; refine MonoidHom.ext fun q ↦ ?_
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, rfl⟩ := exists_units_valuation_eq B δ
    apply Units.ext; rw [ramificationPairing_apply_mk hAB σ u.ne_zero]
    change residue B ⟨σ.val u / u, _⟩ = residue B 1
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact coe_mem_nonunits_iff.mp (hram u u.ne_zero)

/-- **The ramification group is a `p`-group** (`p = ringExpChar (ResidueField A)`). -/
theorem isPGroup_ramificationGroup [FiniteDimensional K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    IsPGroup (ringExpChar (ResidueField A)) (ramificationGroup B K) := by
  classical
  set p := ringExpChar (ResidueField A)
  have hno_coprime : ∀ σ : ramificationGroup B K, σ ≠ 1 → ¬ Nat.Coprime p (orderOf σ) := by
    intro σ hσ hcop; set m := orderOf σ
    have hm_gt : 1 < m := lt_of_le_of_ne (orderOf_pos σ)
      (Ne.symm (fun h1 ↦ hσ (orderOf_eq_one_iff.mp h1)))
    let H : Subgroup (L ≃ₐ[K] L) := Subgroup.zpowers σ.val
    let E : IntermediateField K L := IntermediateField.fixedField H
    have hH_card : Nat.card H = m := by rw [Nat.card_zpowers, Subgroup.orderOf_coe]
    have hfin_EL : Module.finrank E L = m := by
      rw [IntermediateField.finrank_fixedField_eq_card, hH_card]
    have hcard_aut_eq : Nat.card (L ≃ₐ[E] L) = Module.finrank E L := by
      rw [hfin_EL, ← hH_card]
      exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).symm.toEquiv
    have : IsGalois E L := IsGalois.of_card_aut_eq_finrank (F := E) (E := L) hcard_aut_eq
    have hnot_inj : ¬ Function.Injective (Algebra.trace E L) := fun hinj ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [hfin_EL, Module.finrank_self] at hle; omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj; obtain ⟨y, hy_tr, hy0⟩ := hnot_inj
    have hneg_eq : -((m : L) * y) = ∑ τ : L ≃ₐ[E] L, (τ y - y) := by
      have hsum0 : ∑ τ : L ≃ₐ[E] L, τ y = 0 := by rw [← trace_eq_sum_automorphisms, hy_tr, map_zero]
      have hcard_aut : Fintype.card (L ≃ₐ[E] L) = m := by
        rw [← Nat.card_eq_fintype_card, hcard_aut_eq, hfin_EL]
      rw [Finset.sum_sub_distrib, hsum0, zero_sub, Finset.sum_const, Finset.card_univ, hcard_aut,
        nsmul_eq_mul]
    have hlt : B.valuation (-((m : L) * y)) < B.valuation y := by
      rw [hneg_eq]; refine B.valuation.map_sum_lt (B.valuation.ne_zero_iff.mpr hy0) fun τ _ ↦ ?_
      have hτ_mem : τ.restrictScalars K ∈ ramificationGroup B K := by
        have hfix : τ.restrictScalars K ∈ E.fixingSubgroup :=
          (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun z hz ↦ τ.commutes ⟨z, hz⟩
        rw [IntermediateField.fixingSubgroup_fixedField] at hfix
        exact Subgroup.zpowers_le.mpr σ.property hfix
      exact ((mem_ramificationGroup_iff_of_henselian hAB).mp hτ_mem) y hy0
    have hm_val : B.valuation (m : L) = 1 := by
      have hm_res : (m : ResidueField A) ≠ 0 := by
        rcases ringExpChar_cases (ResidueField A) with ⟨_, _⟩ | ⟨hp, _⟩
        · exact Nat.cast_ne_zero.mpr (by omega)
        · exact fun h0 ↦ hp.not_dvd_one
            (hcop ▸ Nat.dvd_gcd dvd_rfl ((CharP.cast_eq_zero_iff _ p m).mp h0))
      have hm_A : A.valuation (m : K) = 1 := by
        simpa [map_natCast] using (A.valuation_eq_one_iff (m : A)).mp
          ((residue_ne_zero_iff_isUnit (m : A)).mp (by simpa [map_natCast] using hm_res))
      rw [← B.valuation.map_one, ← (algebraMap K L).map_one,
        show (m : L) = algebraMap K L (m : K) by simp, valuation_algebraMap_eq_iff hAB, map_one]
      exact hm_A
    rw [Valuation.map_neg, map_mul, hm_val, one_mul] at hlt; exact lt_irrefl _ hlt
  rcases ringExpChar_cases (ResidueField A) with ⟨h1, _⟩ | ⟨hp, _⟩
  · change IsPGroup p (ramificationGroup B K)
    rw [show p = 1 from h1, isPGroup_one_iff_subsingleton]
    refine ⟨fun σ τ ↦ ?_⟩; by_contra hne
    exact hno_coprime (σ * τ⁻¹) (fun h ↦ hne (mul_inv_eq_one.mp h)) (by
      show Nat.Coprime p _; rw [show p = 1 from h1]; exact Nat.coprime_one_left _)
  · rw [isPGroup_iff_primeFactors_card_subset hp.ne_zero]; intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr; have : Fact r.Prime := ⟨hrp⟩
    obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := ramificationGroup B K) r
      (Nat.dvd_of_mem_primeFactors hr)
    have hrp_eq : r = p := by
      by_contra hne
      exact hno_coprime σ (fun h1 ↦ hrp.ne_one (by rw [← hσ, h1, orderOf_one])) (by
        rw [hσ]; exact (hp.coprime_iff_not_dvd).mpr fun hd ↦
          hne ((hrp.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one).symm)
    rw [hrp_eq, hp.primeFactors]; exact Finset.mem_singleton_self p

/-- The cardinality of `ramificationGroup B K` is a power of `ringExpChar (ResidueField A)`. -/
theorem exists_card_ramificationGroup_eq_pow_ringExpChar [FiniteDimensional K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    ∃ k : ℕ, Nat.card (ramificationGroup B K) = (ringExpChar (ResidueField A)) ^ k := by
  have hpg := isPGroup_ramificationGroup hAB
  rcases ringExpChar_cases (ResidueField A) with ⟨h1, _⟩ | ⟨hp, _⟩
  · rw [h1] at hpg ⊢; have := isPGroup_one_iff_subsingleton.mp hpg
    exact ⟨0, by rw [Nat.card_unique, pow_zero]⟩
  · have : Fact (ringExpChar (ResidueField A)).Prime := ⟨hp⟩; exact IsPGroup.iff_card.mp hpg

/-- Over Henselian `A` and finite Galois `L / K`, `[L : K^r]` is a power of
`ringExpChar (ResidueField A)`. -/
theorem exists_finrank_over_ramificationField_eq_pow_ringExpChar [FiniteDimensional K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    ∃ k : ℕ, Module.finrank (ramificationField B K) L = (ringExpChar (ResidueField A)) ^ k := by
  rw [ramificationField_def, IntermediateField.finrank_fixedField_eq_card]
  exact exists_card_ramificationGroup_eq_pow_ringExpChar hAB

/-- Over Henselian `A` and finite Galois `L / K`, `e(L / K^r)` is a power of
`ringExpChar (ResidueField A)`. -/
theorem exists_extRamificationIndex_over_ramificationField_eq_pow_ringExpChar
    [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    ∃ k : ℕ, extRamificationIndex (B := B) (A := B.comap (algebraMap (ramificationField B K) L))
      (K := ramificationField B K) (L := L) rfl = (ringExpChar (ResidueField A)) ^ k := by
  classical
  let Kr := ramificationField B K; let BR := B.comap (algebraMap Kr L)
  have hBR : B.comap (algebraMap Kr L) = BR := rfl
  have := henselianLocalRing_of_comap_eq A (comap_intermediateField hAB Kr)
  have := IsGalois.tower_top_of_isGalois K Kr L
  obtain ⟨k₀, hk₀⟩ := exists_finrank_over_ramificationField_eq_pow_ringExpChar hAB
  set p := ringExpChar (ResidueField A)
  have hdvd : ∀ q : (B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hBR).range, q ^ (p ^ k₀) = 1 := fun q ↦ by
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, rfl⟩ := exists_units_valuation_eq B δ
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_range_mapValueGroupUnits_iff hBR]
    refine ⟨Algebra.norm Kr (u : L), fun h0 ↦ u.ne_zero (Algebra.norm_eq_zero_iff.mp h0), ?_⟩
    change B.valuation (algebraMap Kr L (Algebra.norm Kr (u : L))) = B.valuation (u : L) ^ (p ^ k₀)
    rw [Algebra.norm_eq_prod_automorphisms, map_prod,
      Finset.prod_congr rfl fun σ _ ↦ valuation_algEquiv hBR σ (u : L), Finset.prod_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hk₀]
  have hpg : IsPGroup p ((B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hBR).range) :=
    isPGroup_iff_pow_pow_eq_one.mpr fun q ↦ ⟨k₀, hdvd q⟩
  have := finite_valueGroup_quotient hBR; rw [extRamificationIndex_def, Subgroup.index_eq_card]
  rcases ringExpChar_cases (ResidueField A) with ⟨h1, _⟩ | ⟨hp, _⟩
  · have hpg1 : IsPGroup 1 ((B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hBR).range) := by
      rwa [show p = 1 from h1] at hpg
    have := isPGroup_one_iff_subsingleton.mp hpg1
    exact ⟨0, by rw [Nat.card_unique, pow_zero]⟩
  · have : Fact p.Prime := ⟨hp⟩; exact IsPGroup.iff_card.mp hpg

private theorem finrank_ramificationField_over_inertiaField_dvd_and_coprime
    [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    let _ : Algebra (inertiaField B K) (ramificationField B K) :=
      (IntermediateField.inclusion (inertiaField_le_ramificationField B K)).toAlgebra
    Module.finrank (inertiaField B K) (ramificationField B K) ∣ extRamificationIndex hAB ∧
      Nat.Coprime (ringExpChar (ResidueField A))
        (Module.finrank (inertiaField B K) (ramificationField B K)) := by
  let Ki := inertiaField B K; let Kr := ramificationField B K
  let _ : Algebra Ki Kr :=
    (IntermediateField.inclusion (inertiaField_le_ramificationField B K)).toAlgebra
  have _ : IsScalarTower K Ki Kr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Ki Kr L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let G_Ki := B.inertiaGroup (L ≃ₐ[K] L)
  let H_Kr : Subgroup G_Ki := (ramificationGroup B K).subgroupOf G_Ki
  have : H_Kr.Normal := by
    rw [show H_Kr = (ramificationPairing hAB).ker from (ker_ramificationPairing hAB).symm]
    exact (ramificationPairing hAB).normal_ker
  have hfin_KiKr : Module.finrank Ki Kr = Nat.card (G_Ki ⧸ H_Kr) := by
    have hcard_mul : Nat.card G_Ki = Nat.card H_Kr * Nat.card (G_Ki ⧸ H_Kr) := by
      rw [← Subgroup.index_eq_card, mul_comm, Subgroup.index_mul_card]
    have hcard_Gi : Nat.card G_Ki = Module.finrank Ki L := by
      rw [← IntermediateField.finrank_fixedField_eq_card]; rfl
    have hcard_HKr : Nat.card H_Kr = Module.finrank Kr L := by
      have hcard_Kr : Module.finrank Kr L = Nat.card (ramificationGroup B K) :=
        IntermediateField.finrank_fixedField_eq_card (ramificationGroup B K)
      rw [hcard_Kr]; exact Nat.card_congr ⟨fun x ↦ ⟨x.val.val, x.property⟩,
        fun y ↦ ⟨⟨y.val, ramificationGroup_le_inertiaGroup B K y.property⟩, y.property⟩, fun _ ↦
            rfl, fun _ ↦ rfl⟩
    have := Module.finrank_mul_finrank Ki Kr L
    have : 0 < Module.finrank Kr L := Module.finrank_pos; nlinarith
  let ePair : (G_Ki ⧸ H_Kr) ≃* (ramificationPairing hAB).range :=
    (QuotientGroup.quotientMulEquivOfEq (ker_ramificationPairing hAB).symm).trans
      (QuotientGroup.quotientKerEquivRange (ramificationPairing hAB))
  have := finite_valueGroup_quotient hAB
  have hdvd_hom : Nat.card (G_Ki ⧸ H_Kr) ∣
      Nat.card (((B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hAB).range) →* (ResidueField B)ˣ) := by
    rw [Nat.card_congr ePair.toEquiv]
    exact Subgroup.card_subgroup_dvd_card (ramificationPairing hAB).range
  obtain ⟨hdvd_e, hcop_res⟩ := card_monoidHom_units_dvd_and_coprime
    (G := (B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hAB).range) (F := ResidueField B)
  rw [← Subgroup.index_eq_card, ← extRamificationIndex_def hAB] at hdvd_e
  change Module.finrank Ki Kr ∣ extRamificationIndex hAB ∧
    Nat.Coprime (ringExpChar (ResidueField A)) (Module.finrank Ki Kr)
  rw [hfin_KiKr, ← ringExpChar_residueField_eq hAB]
  exact ⟨hdvd_hom.trans hdvd_e, hcop_res.coprime_dvd_right hdvd_hom⟩

/-- Over Henselian `A` and finite Galois `L / K`, `e(K^r / K^i) = [K^r : K^i]`. -/
theorem ramificationField_extRamificationIndex_eq_finrank [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    let Ki := inertiaField B K; let Kr := ramificationField B K
    let _ : Algebra Ki Kr :=
      (IntermediateField.inclusion (inertiaField_le_ramificationField B K)).toAlgebra
    extRamificationIndex (comap_ramificationField_eq_inertiaField B K) = Module.finrank Ki Kr := by
  intro Ki Kr _
  let BI := B.comap (algebraMap Ki L); let BR := B.comap (algebraMap Kr L)
  have hABi : BI.comap (algebraMap K Ki) = A := comap_intermediateField hAB Ki
  have hABr : BR.comap (algebraMap K Kr) = A := comap_intermediateField hAB Kr
  have hKrKi : BR.comap (algebraMap Ki Kr) = BI := comap_ramificationField_eq_inertiaField B K
  have _ : IsScalarTower K Ki Kr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Ki Kr L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨k, hk⟩ := exists_extRamificationIndex_over_ramificationField_eq_pow_ringExpChar hAB
  obtain ⟨hdvd_e, hcop_p⟩ := finrank_ramificationField_over_inertiaField_dvd_and_coprime hAB
  rw [extRamificationIndex_tower hABr rfl hAB, extRamificationIndex_tower hABi hKrKi hABr,
    inertiaField_extRamificationIndex_eq_one hAB, one_mul, hk] at hdvd_e
  have : FiniteDimensional Ki Kr := FiniteDimensional.left Ki Kr L
  exact le_antisymm (extRamificationIndex_le_finrank hKrKi)
    (Nat.le_of_dvd (extRamificationIndex_pos hKrKi)
      ((hcop_p.symm.pow_right k).dvd_of_dvd_mul_right hdvd_e))

/-- Over Henselian `A` and finite Galois `L / K`, `f(K^r / K^i) = 1`. -/
theorem ramificationField_inertiaDegree_eq_one [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    let Ki := inertiaField B K; let Kr := ramificationField B K
    let _ : Algebra Ki Kr :=
      (IntermediateField.inclusion (inertiaField_le_ramificationField B K)).toAlgebra
    inertiaDegree (comap_ramificationField_eq_inertiaField B K) = 1 := by
  intro Ki Kr _
  have hKrKi := comap_ramificationField_eq_inertiaField B K
  have _ : IsScalarTower Ki Kr L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional Ki Kr := FiniteDimensional.left Ki Kr L
  have hineq := extRamificationIndex_mul_inertiaDegree_le_finrank hKrKi
  rw [ramificationField_extRamificationIndex_eq_finrank hAB] at hineq
  have := inertiaDegree_pos hKrKi; have : 0 < Module.finrank Ki Kr := Module.finrank_pos
  exact le_antisymm (by nlinarith) ‹_›

/-- Over Henselian `A` and finite Galois `L / K`, `e(K^r / K^i)` is coprime to
`ringExpChar (ResidueField A)`. -/
theorem coprime_ringExpChar_extRamificationIndex_ramificationField [FiniteDimensional K L]
    [IsGalois K L] {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    let Ki := inertiaField B K; let Kr := ramificationField B K
    let _ : Algebra Ki Kr :=
      (IntermediateField.inclusion (inertiaField_le_ramificationField B K)).toAlgebra
    Nat.Coprime (ringExpChar (ResidueField A))
      (extRamificationIndex (comap_ramificationField_eq_inertiaField B K)) := by
  intro Ki Kr _; rw [ramificationField_extRamificationIndex_eq_finrank hAB]
  exact (finrank_ramificationField_over_inertiaField_dvd_and_coprime hAB).2

/-- **Ostrowski's lemma (finite Galois case).** -/
theorem ostrowski_lemma_galois [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    ∃ k : ℕ, Module.finrank K L =
      (ringExpChar (ResidueField A)) ^ k * extRamificationIndex hAB * inertiaDegree hAB := by
  set p := ringExpChar (ResidueField A)
  let Ki := inertiaField B K; let Kr := ramificationField B K
  let BI := B.comap (algebraMap Ki L); let BR := B.comap (algebraMap Kr L)
  have hBI : B.comap (algebraMap Ki L) = BI := rfl
  have hBR : B.comap (algebraMap Kr L) = BR := rfl
  have hABi : BI.comap (algebraMap K Ki) = A := comap_intermediateField hAB Ki
  have hABr : BR.comap (algebraMap K Kr) = A := comap_intermediateField hAB Kr
  let _ : Algebra Ki Kr :=
    (IntermediateField.inclusion (inertiaField_le_ramificationField B K)).toAlgebra
  have _ : IsScalarTower K Ki Kr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Ki Kr L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hKrKi : BR.comap (algebraMap Ki Kr) = BI := comap_ramificationField_eq_inertiaField B K
  let _ : Algebra (ResidueField BI) (ResidueField BR) := (residueFieldMap hKrKi).toAlgebra
  let _ : Algebra (ResidueField BR) (ResidueField B) := (residueFieldMap hBR).toAlgebra
  let _ : Algebra (ResidueField BI) (ResidueField B) := (residueFieldMap hBI).toAlgebra
  have := isPurelyInseparable_residueField_over_inertiaField hAB
  have _ : IsScalarTower (ResidueField BI) (ResidueField BR) (ResidueField B) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (residueFieldMap_apply_residueFieldMap hKrKi hBR hBI r).symm
  have := IsPurelyInseparable.tower_top (ResidueField BI) (ResidueField BR) (ResidueField B)
  have := finiteDimensional_residueField_of_comap_eq hBR
  obtain ⟨k_f, hkf⟩ : ∃ k_f, inertiaDegree hBR = p ^ k_f := by
    have h := IsPurelyInseparable.finrank_eq_pow (ResidueField BR) (ResidueField B)
      (ringExpChar (ResidueField BR))
    rwa [← inertiaDegree_def hBR, ringExpChar_residueField_eq hABr] at h
  obtain ⟨k_e, hke⟩ := exists_extRamificationIndex_over_ramificationField_eq_pow_ringExpChar hAB
  obtain ⟨k_deg, hkdeg⟩ := exists_finrank_over_ramificationField_eq_pow_ringExpChar hAB
  have hineq := extRamificationIndex_mul_inertiaDegree_le_finrank hBR
  rw [hke, hkf, hkdeg, ← pow_add] at hineq
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p ^ k_deg = p ^ k * (p ^ k_e * p ^ k_f) := by
    rw [← pow_add]
    rcases ringExpChar_cases (ResidueField A) with ⟨h1, _⟩ | ⟨hp, _⟩
    · exact ⟨0, by simp [show p = 1 from h1]⟩
    · have hle : k_e + k_f ≤ k_deg := (Nat.pow_le_pow_iff_right hp.one_lt).mp hineq
      exact ⟨k_deg - (k_e + k_f), by rw [← pow_add, Nat.sub_add_cancel hle]⟩
  have he_full : extRamificationIndex hAB = extRamificationIndex hKrKi * p ^ k_e := by
    rw [extRamificationIndex_tower hABr hBR hAB, extRamificationIndex_tower hABi hKrKi hABr,
      inertiaField_extRamificationIndex_eq_one hAB, one_mul, hke]
  have hf_full : inertiaDegree hAB = inertiaDegree hABi * p ^ k_f := by
    rw [inertiaDegree_tower hABr hBR hAB, inertiaDegree_tower hABi hKrKi hABr,
      ramificationField_inertiaDegree_eq_one hAB, mul_one, hkf]
  refine ⟨k, ?_⟩
  rw [← Module.finrank_mul_finrank K Kr L, ← Module.finrank_mul_finrank K Ki Kr,
    ← inertiaField_inertiaDegree_eq_finrank hAB,
    ← ramificationField_extRamificationIndex_eq_finrank hAB, hkdeg, hk, he_full, hf_full]; ring

end RamificationGroupAndPairing

end ValuationSubring
