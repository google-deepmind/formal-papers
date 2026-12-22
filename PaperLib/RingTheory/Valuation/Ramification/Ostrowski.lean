module

public import PaperLib.RingTheory.Valuation.GaloisDefect
public import PaperLib.RingTheory.Valuation.Ramification.Filtration
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Separable

import PaperLib.RingTheory.Henselization.Valuation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.LaurentSeries.LocalField

/-!
# Ostrowski's Lemma and Henselian Defect Theory

Ostrowski's lemma (`[L : K] = p ^ k * e(B / A) * f(B / A)` with `p = ringExpChar (ResidueField A)`)
for arbitrary finite extensions (separable, purely inseparable, and general) with unique valuation
prolongation (`ValuationSubring.ostrowski_lemma_of_unique_extension`) and over Henselian valued
fields (`ValuationSubring.ostrowski_lemma`), the Henselian defect
`ValuationSubring.henselianDefect`, its tower multiplicativity, and concrete nontrivial witnesses
over Laurent series fields in residue characteristics `0` and `3`.

## Main declarations

* `ValuationSubring.ostrowski_lemma_of_isSeparable`,
  `ValuationSubring.ostrowski_lemma_of_isPurelyInseparable`,
  `ValuationSubring.ostrowski_lemma`,
  `ValuationSubring.ostrowski_lemma_of_unique_extension`,
  `ValuationSubring.finrank_eq_extRamificationIndex_mul_inertiaDegree_of_charZero`,
  `ValuationSubring.extRamificationIndex_mul_inertiaDegree_dvd_finrank`.
* `ValuationSubring.henselianDefect`, `ValuationSubring.henselianDefect_def`,
  `ValuationSubring.henselianDefect_eq_uniqueExtensionDefect`,
  `ValuationSubring.finrank_eq_henselianDefect_mul`,
  `ValuationSubring.exists_henselianDefect_eq_pow_ringExpChar`,
  `ValuationSubring.henselianDefect_pos`, `ValuationSubring.henselianDefect_eq_one_of_charZero`,
  `ValuationSubring.henselianDefect_tower`.
* `ValuationSubring.exists_henselian_charZero_ostrowski_witness`,
  `ValuationSubring.exists_henselian_charPos_ostrowski_witness`.
-/

@[expose] public section

open IsLocalRing Polynomial WithZero
open scoped IntermediateField LaurentSeries PowerSeries

namespace ValuationSubring

/-! ### 1. Ostrowski's Lemma and Henselian Defect for Arbitrary Finite Extensions -/

section OstrowskiLemma

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem pow_dvd_pow_cancel {p a b m n : ℕ} (hp_pos : 0 < p) (hm_pos : 0 < m)
    (h1 : p ^ b * n = p ^ a * m) (hle : m ≤ n) : ∃ k : ℕ, n = p ^ k * m := by
  by_cases hp1 : p = 1
  · subst hp1; simp only [one_pow, one_mul] at h1; exact ⟨0, by rw [pow_zero, one_mul, h1]⟩
  · have hpow_le : p ^ b ≤ p ^ a := by
      by_contra hlt; push Not at hlt
      have : p ^ a * m < p ^ b * n := Nat.mul_lt_mul_of_lt_of_le' hlt hle hm_pos; omega
    have hba := (Nat.pow_le_pow_iff_right (lt_of_le_of_ne hp_pos (Ne.symm hp1))).mp hpow_le
    refine ⟨a - b, Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos b) ?_⟩
    rw [h1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hba]

/-- **Ostrowski's lemma (separable case)**: `[L : K] = p ^ k * e(B / A) * f(B / A)`. -/
theorem ostrowski_lemma_of_isSeparable [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    ∃ k : ℕ, Module.finrank K L =
      (ringExpChar (ResidueField A)) ^ k * extRamificationIndex hAB * inertiaDegree hAB := by
  set M := AlgebraicClosure L; let N := IntermediateField.normalClosure K L M
  have := IsGalois.normalClosure_of_isSeparable K L M
  have := IsGalois.tower_top_of_isGalois K L N
  have := FiniteDimensional.right K L N; have := henselianLocalRing_of_comap_eq A hAB
  let C : ValuationSubring N := B.algebraicExtension N
  have hBC : C.comap (algebraMap L N) = B := comap_algebraicExtension B
  have hAC : C.comap (algebraMap K N) = A := by
    ext x; rw [mem_comap, IsScalarTower.algebraMap_apply K L N, ← mem_comap (A := C), hBC,
      ← mem_comap, hAB]
  obtain ⟨a, ha⟩ := ostrowski_lemma_galois hAC; obtain ⟨b, hb⟩ := ostrowski_lemma_galois hBC
  rw [ringExpChar_residueField_eq hAB] at hb; set p := ringExpChar (ResidueField A)
  have hmul_eq := Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (extRamificationIndex_pos hBC) (inertiaDegree_pos hBC)) (by
      calc (p ^ b * Module.finrank K L) * (extRamificationIndex hBC * inertiaDegree hBC)
          = (p ^ b * extRamificationIndex hBC * inertiaDegree hBC) * Module.finrank K L := by ring
        _ = Module.finrank K N := by rw [← hb, mul_comm, Module.finrank_mul_finrank K L N]
        _ = p ^ a * (extRamificationIndex hAB * extRamificationIndex hBC) *
              (inertiaDegree hAB * inertiaDegree hBC) := by
            rw [ha, extRamificationIndex_tower hAB hBC hAC, inertiaDegree_tower hAB hBC hAC]
        _ = (p ^ a * (extRamificationIndex hAB * inertiaDegree hAB)) *
              (extRamificationIndex hBC * inertiaDegree hBC) := by ring)
  obtain ⟨k, hk⟩ := pow_dvd_pow_cancel (expChar_pos (ResidueField A) p)
    (Nat.mul_pos (extRamificationIndex_pos hAB) (inertiaDegree_pos hAB)) hmul_eq
    (extRamificationIndex_mul_inertiaDegree_le_finrank hAB)
  exact ⟨k, by rw [hk, mul_assoc]⟩

/-- **Ostrowski's lemma (purely inseparable case)**: `[L : K] = p ^ k * e(B / A) * f(B / A)`. -/
theorem ostrowski_lemma_of_isPurelyInseparable [FiniteDimensional K L] [IsPurelyInseparable K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    ∃ k : ℕ, Module.finrank K L =
      (ringExpChar (ResidueField A)) ^ k * extRamificationIndex hAB * inertiaDegree hAB := by
  set p := ringExpChar (ResidueField A); set q := ringExpChar K
  obtain ⟨k_deg, hkdeg⟩ := IsPurelyInseparable.finrank_eq_pow K L q
  rcases ringExpChar_cases K with ⟨hq1, _⟩ | ⟨hq_prime, hcharK⟩
  · have hq_eq1 : q = 1 := hq1; rw [hq_eq1, one_pow] at hkdeg
    have he1 := le_antisymm (hkdeg ▸ extRamificationIndex_le_finrank hAB)
      (extRamificationIndex_pos hAB)
    have hf1 := le_antisymm (hkdeg ▸ inertiaDegree_le_finrank hAB) (inertiaDegree_pos hAB)
    exact ⟨0, by rw [pow_zero, one_mul, he1, hf1, mul_one, hkdeg]⟩
  · have hq_prime' : q.Prime := hq_prime
    have hq0 : (q : ResidueField A) = 0 := by
      have hqA : (q : A) = 0 := Subtype.ext (by simp)
      rw [← map_natCast (residue A), hqA, map_zero]
    have hchar_res : CharP (ResidueField A) q :=
      (CharP.charP_iff_prime_eq_zero hq_prime').mpr (by simpa using hq0)
    have : ExpChar (ResidueField A) q := ExpChar.prime hq_prime'
    have hp_eq_q : p = q := ringExpChar.eq (ResidueField A) q
    rw [← hp_eq_q] at hkdeg hq_prime' hchar_res
    have : ExpChar (ResidueField A) p := ExpChar.prime hq_prime'
    have he_pow : ∃ k_e : ℕ, extRamificationIndex hAB = p ^ k_e := by
      obtain ⟨n, hn⟩ :=
        (IsPurelyInseparable.hasExponent_of_finiteDimensional (K := K) (L := L)).has_exponent
      have hdvd : ∀ x : (B.ValueGroup)ˣ ⧸ (mapValueGroupUnits hAB).range,
          x ^ (p ^ n) = 1 := fun x ↦ by
        obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨u, rfl⟩ := exists_units_valuation_eq B δ
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_range_mapValueGroupUnits_iff hAB]
        obtain ⟨y, hy⟩ := hn (u : L)
        refine ⟨y, fun h0 ↦ pow_ne_zero (q ^ n) u.ne_zero (by
          rw [h0, map_zero] at hy; exact hy.symm), ?_⟩
        change B.valuation (algebraMap K L y) = B.valuation (u : L) ^ (p ^ n)
        rw [hy, hp_eq_q, map_pow]
      have := finite_valueGroup_quotient hAB; have : Fact p.Prime := ⟨hq_prime'⟩
      rw [extRamificationIndex_def, Subgroup.index_eq_card]
      exact IsPGroup.iff_card.mp (isPGroup_iff_pow_pow_eq_one.mpr fun x ↦ ⟨n, hdvd x⟩)
    have hf_pow : ∃ k_f : ℕ, inertiaDegree hAB = p ^ k_f := by
      let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
      have : IsPurelyInseparable (ResidueField A) (ResidueField B) := by
        rw [isPurelyInseparable_iff_pow_mem _ p]; intro r; obtain ⟨y, rfl⟩ := residue_surjective r
        obtain ⟨m, z, hz⟩ := IsPurelyInseparable.pow_mem K q y.val; rw [← hp_eq_q] at hz
        have hzA : z ∈ A := by rw [← hAB, mem_comap, hz]; exact B.pow_mem y.property _
        refine ⟨m, residue A ⟨z, hzA⟩, ?_⟩
        change residueFieldMap hAB (residue A ⟨z, hzA⟩) = (residue B y) ^ (p ^ m)
        rw [residueFieldMap_residue, ← map_pow]; congr 1; ext; exact hz
      have := finiteDimensional_residueField_of_comap_eq hAB
      rw [inertiaDegree_def]
      exact IsPurelyInseparable.finrank_eq_pow (ResidueField A) (ResidueField B) p
    obtain ⟨k_e, hke⟩ := he_pow; obtain ⟨k_f, hkf⟩ := hf_pow
    have hineq := extRamificationIndex_mul_inertiaDegree_le_finrank hAB
    rw [hke, hkf, hkdeg, ← pow_add] at hineq
    have hle := (Nat.pow_le_pow_iff_right hq_prime'.one_lt).mp hineq
    exact ⟨k_deg - (k_e + k_f), by
      rw [hke, hkf, hkdeg, mul_assoc (p ^ _), ← pow_add, ← pow_add, Nat.sub_add_cancel hle]⟩

/-- **Ostrowski's lemma.** For any finite extension `L / K` and compatible `B` extending Henselian
`A`, `[L : K] = (ringExpChar (ResidueField A)) ^ k * e(B / A) * f(B / A)` for some `k : ℕ`. -/
theorem ostrowski_lemma [FiniteDimensional K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    ∃ k : ℕ, Module.finrank K L =
      (ringExpChar (ResidueField A)) ^ k * extRamificationIndex hAB * inertiaDegree hAB := by
  let S := separableClosure K L; let BS : ValuationSubring S := B.comap (algebraMap S L)
  have hBS : B.comap (algebraMap S L) = BS := rfl
  have hABS : BS.comap (algebraMap K S) = A := comap_intermediateField hAB S
  have := henselianLocalRing_of_comap_eq A hABS
  obtain ⟨k₁, hk₁⟩ := ostrowski_lemma_of_isSeparable hABS
  obtain ⟨k₂, hk₂⟩ := ostrowski_lemma_of_isPurelyInseparable hBS
  rw [ringExpChar_residueField_eq hABS] at hk₂; refine ⟨k₁ + k₂, ?_⟩
  rw [← Module.finrank_mul_finrank K S L, hk₁, hk₂, extRamificationIndex_tower hABS hBS hAB,
    inertiaDegree_tower hABS hBS hAB, pow_add]; ring

private theorem finiteDimensional_sup_right {Ω : Type*} [Field Ω] [Algebra K Ω]
    (E F : IntermediateField K Ω) [FiniteDimensional K E] :
    let _ : Algebra F (E ⊔ F : IntermediateField K Ω) :=
      (IntermediateField.inclusion le_sup_right).toAlgebra
    FiniteDimensional F (E ⊔ F : IntermediateField K Ω) := by
  let M : IntermediateField K Ω := E ⊔ F
  have hEM : E ≤ M := le_sup_left
  have hFM : F ≤ M := le_sup_right
  let _ : Algebra F M := (IntermediateField.inclusion hFM).toAlgebra
  have _ : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let φK : TensorProduct K F E →ₐ[K] M :=
    Algebra.TensorProduct.lift (IntermediateField.inclusion hFM)
      (IntermediateField.inclusion hEM) (fun _ _ ↦ Commute.all _ _)
  let φ : TensorProduct K F E →ₐ[F] M :=
    { toRingHom := φK.toRingHom
      commutes' := fun y ↦ by
        change φK (TensorProduct.tmul K y 1) = algebraMap F M y
        dsimp [φK]; rw [map_one, mul_one]; rfl }
  have hsurj : Function.Surjective φ := by
    have htop : φ.range = ⊤ := by
      refine le_antisymm _root_.le_top fun x _ ↦ ?_
      have hS_inv : ∀ y ∈ φ.range, y⁻¹ ∈ φ.range := fun y hy ↦ by
        have hfin_rng : FiniteDimensional F φ.range :=
          LinearMap.finiteDimensional_range φ.toLinearMap
        by_cases hy0 : y = 0
        · rw [hy0, inv_zero]; exact φ.range.zero_mem
        · have hbij : Function.Bijective (LinearMap.mulLeft F (⟨y, hy⟩ : φ.range)) :=
            ⟨fun a b hab ↦ Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val hab)),
             LinearMap.injective_iff_surjective.mp
               (fun a b hab ↦ Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val hab)))⟩
          obtain ⟨z, hz⟩ := hbij.2 1
          have hz_eq : (z : M) = y⁻¹ := mul_left_cancel₀ hy0 (by
            rw [mul_inv_cancel₀ hy0]; exact congrArg Subtype.val hz)
          exact hz_eq ▸ z.property
      let R : IntermediateField K Ω :=
        IntermediateField.map M.val ((φ.range.toIntermediateField hS_inv).restrictScalars K)
      have hle : M ≤ R := sup_le
        (fun y hy ↦ ⟨⟨y, hEM hy⟩, ⟨TensorProduct.tmul K 1 ⟨y, hy⟩, by
          change φK (TensorProduct.tmul K 1 ⟨y, hy⟩) = ⟨y, hEM hy⟩
          dsimp [φK]; rw [map_one, one_mul]; rfl⟩, rfl⟩)
        (fun y hy ↦ ⟨⟨y, hFM hy⟩, ⟨TensorProduct.tmul K ⟨y, hy⟩ 1, by
          change φK (TensorProduct.tmul K ⟨y, hy⟩ 1) = ⟨y, hFM hy⟩
          dsimp [φK]; rw [map_one, mul_one]; rfl⟩, rfl⟩)
      obtain ⟨z, hz, hz_eq⟩ := hle x.property
      exact (Subtype.ext hz_eq : z = x) ▸ hz
    intro x
    have hx : x ∈ φ.range := by rw [htop]; trivial
    exact hx
  exact Module.Finite.of_surjective φ.toLinearMap hsurj

private theorem card_algHom_separableClosure {E : Type*} [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosed Ω] :
    Nat.card (E →ₐ[K] Ω) = Module.finrank K E :=
  AlgHom.natCard_of_splits K E Ω fun x ↦
    IsSepClosed.splits_codomain (minpoly K x) (Algebra.IsSeparable.isSeparable K x)

private theorem exists_normal_equiv_extending_algHom {Ω : Type*} [Field Ω] [Algebra K Ω]
    {L' : IntermediateField K Ω} (N : IntermediateField K Ω) [Normal K N]
    (ψ : L' →ₐ[K] Ω) (hL'_N : L' ≤ N) (hψ_N : ψ.fieldRange ≤ N) :
    ∃ σ₁ : N ≃ₐ[K] N, ∀ y : L', (σ₁ ⟨y.val, hL'_N y.property⟩ : Ω) = ψ y := by
  let ψN : L' →ₐ[K] N := ψ.codRestrict N.toSubalgebra fun y ↦ hψ_N ⟨y, rfl⟩
  let L'inN : IntermediateField K N := IntermediateField.map (IntermediateField.inclusion hL'_N) ⊤
  let eL' : L' ≃ₐ[K] L'inN :=
    (IntermediateField.topEquiv (F := K) (E := L')).symm.trans
      (IntermediateField.equivMap ⊤ (IntermediateField.inclusion hL'_N))
  let ψL' : L'inN →ₐ[K] N := ψN.comp eL'.symm.toAlgHom
  let σ₁ : N ≃ₐ[K] N := AlgEquiv.ofBijective
    (ψL'.liftNormal N) (AlgHom.normal_bijective K N N _)
  refine ⟨σ₁, fun y ↦ ?_⟩
  have hy_mem : (⟨y.val, hL'_N y.property⟩ : N) ∈ L'inN := ⟨⟨y.val, y.property⟩, trivial, rfl⟩
  have hc : σ₁ ⟨y.val, hL'_N y.property⟩ = ψL' ⟨⟨y.val, hL'_N y.property⟩, hy_mem⟩ :=
    ψL'.liftNormal_commutes N ⟨⟨y.val, hL'_N y.property⟩, hy_mem⟩
  have he : eL'.symm ⟨⟨y.val, hL'_N y.property⟩, hy_mem⟩ = y := by
    apply eL'.injective; rw [AlgEquiv.apply_symm_apply]; rfl
  have hc' : (σ₁ ⟨y.val, hL'_N y.property⟩ : Ω) = (ψL' ⟨⟨y.val, hL'_N y.property⟩, hy_mem⟩ : Ω) :=
    congrArg Subtype.val hc
  rw [hc']; change (ψN (eL'.symm ⟨⟨y.val, hL'_N y.property⟩, hy_mem⟩) : Ω) = ψ y
  rw [he]; rfl

private theorem unique_ext_lift_hom_to_sup
    {A : ValuationSubring K} {Bsep : ValuationSubring (SeparableClosure K)}
    (hBsep_comap : Bsep.comap (algebraMap K (SeparableClosure K)) = A)
    (L' : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L']
    (huniqL' : ∀ B' : ValuationSubring L', B'.comap (algebraMap K L') = A →
      B' = Bsep.comap L'.val.toRingHom)
    (ψ : L' →ₐ[K] SeparableClosure K) :
    ∃ τ : SeparableClosure K ≃ₐ[K] SeparableClosure K,
      τ ∈ Bsep.decompositionSubgroup K ∧ ∀ y : L', τ y.val = ψ y := by
  let S0 : IntermediateField K (SeparableClosure K) := L' ⊔ ψ.fieldRange
  have : FiniteDimensional K ψ.fieldRange :=
    (AlgEquiv.ofInjectiveField ψ).toLinearEquiv.finiteDimensional
  have : FiniteDimensional K S0 := IntermediateField.finiteDimensional_sup L' ψ.fieldRange
  let E0 : IntermediateField K (SeparableClosure K) :=
    IntermediateField.normalClosure K S0 (SeparableClosure K)
  let N : FiniteGaloisIntermediateField K (SeparableClosure K) :=
    { toIntermediateField := E0
      finiteDimensional := normalClosure.is_finiteDimensional K S0 (SeparableClosure K)
      isGalois := IsGalois.normalClosure K S0 (SeparableClosure K) }
  have hS0_N : S0 ≤ N.toIntermediateField := IntermediateField.le_normalClosure S0
  have hL'_N : L' ≤ N.toIntermediateField := (le_sup_left : L' ≤ S0).trans hS0_N
  have hψ_N : ψ.fieldRange ≤ N.toIntermediateField :=
    (le_sup_right : ψ.fieldRange ≤ S0).trans hS0_N
  obtain ⟨σ₁, hσ₁_apply⟩ := exists_normal_equiv_extending_algHom N.toIntermediateField ψ hL'_N hψ_N
  let BN : ValuationSubring N := Bsep.comap N.toIntermediateField.val.toRingHom
  let B₁ : ValuationSubring N := BN.comap σ₁.toRingHom
  have hB₁_eq : B₁.comap (IntermediateField.inclusion hL'_N).toRingHom =
      Bsep.comap L'.val.toRingHom :=
    huniqL' _ (by
      ext x; change (σ₁ (algebraMap K N x) : SeparableClosure K) ∈ Bsep ↔ x ∈ A
      rw [σ₁.commutes]; change algebraMap K (SeparableClosure K) x ∈ Bsep ↔ x ∈ A
      rw [← mem_comap, hBsep_comap])
  let _ : Algebra L' N := (IntermediateField.inclusion hL'_N).toAlgebra
  have _ : IsScalarTower K L' N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional L' N := FiniteDimensional.right K L' N
  have : Normal L' N := Normal.tower_top_of_normal K L' N
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_comap_eq (K := L') (L := N) (B₁ := BN) (B₂ := B₁) (by
    change BN.comap (IntermediateField.inclusion hL'_N).toRingHom =
      B₁.comap (IntermediateField.inclusion hL'_N).toRingHom
    rw [hB₁_eq]; ext y; rfl)
  let σ₀ : N ≃ₐ[K] N := σ₁ * (ρ.restrictScalars K)
  have hσ₀_D : σ₀ ∈ BN.decompositionSubgroup K := by
    rw [mem_decompositionSubgroup_iff]; intro z
    change (σ₁ (ρ z) : SeparableClosure K) ∈ Bsep ↔ (z : SeparableClosure K) ∈ Bsep
    exact SetLike.ext_iff.mp hρ z
  obtain ⟨τ, hτD, hτN⟩ := exists_lift_decompositionSubgroup_of_finiteGalois Bsep N hσ₀_D
  refine ⟨τ, hτD, fun y ↦ ?_⟩
  have hyN : y.val ∈ N.toIntermediateField := hL'_N y.property
  have hτy : τ y.val = (σ₀ ⟨y.val, hyN⟩ : SeparableClosure K) := by
    rw [← hτN, AlgEquiv.restrictNormalHom_apply]
  have hρy : ρ ⟨y.val, hyN⟩ = ⟨y.val, hyN⟩ := ρ.commutes y
  rw [hτy]
  change (σ₁ (ρ ⟨y.val, hyN⟩) : SeparableClosure K) = ψ y
  rw [hρy, hσ₁_apply y]

private theorem unique_ext_finrank_henselization_sup
    {A : ValuationSubring K} {Bsep : ValuationSubring (SeparableClosure K)}
    (hBsep_comap : Bsep.comap (algebraMap K (SeparableClosure K)) = A)
    (Kh : IntermediateField K (SeparableClosure K))
    (hKh_eq : Kh = IntermediateField.fixedField (Bsep.decompositionSubgroup K))
    (L' : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L']
    (huniqL' : ∀ B' : ValuationSubring L', B'.comap (algebraMap K L') = A →
      B' = Bsep.comap L'.val.toRingHom) :
    let M : IntermediateField K (SeparableClosure K) := L' ⊔ Kh
    let _ : Algebra Kh M := (IntermediateField.inclusion le_sup_right).toAlgebra
    Module.finrank Kh M = Module.finrank K L' := by
  intro M _
  have hL'M : L' ≤ M := le_sup_left
  have hKhM : Kh ≤ M := le_sup_right
  have _ : IsScalarTower K Kh M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Kh M (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional Kh M := finiteDimensional_sup_right L' Kh
  have hcard_L' : Nat.card (L' →ₐ[K] SeparableClosure K) = Module.finrank K L' := by
    have : Algebra.IsSeparable K L' :=
      Algebra.isSeparable_tower_bot_of_isSeparable K L' (SeparableClosure K)
    exact card_algHom_separableClosure
  have hcard_M : Nat.card (M →ₐ[Kh] SeparableClosure K) = Module.finrank Kh M := by
    have : Algebra.IsSeparable Kh (SeparableClosure K) :=
      Algebra.isSeparable_tower_top_of_isSeparable K Kh (SeparableClosure K)
    have : Algebra.IsSeparable Kh M :=
      Algebra.isSeparable_tower_bot_of_isSeparable Kh M (SeparableClosure K)
    exact card_algHom_separableClosure
  rw [← hcard_M, ← hcard_L']
  let res : (M →ₐ[Kh] SeparableClosure K) → (L' →ₐ[K] SeparableClosure K) :=
    fun φ ↦ (φ.restrictScalars K).comp (IntermediateField.inclusion hL'M)
  have hres_inj : Function.Injective res := fun φ₁ φ₂ h ↦ by
    apply AlgHom.ext; intro x
    let eqF := (AlgHom.equalizer (φ₁.restrictScalars K) (φ₂.restrictScalars K)).toIntermediateField
      (fun y hy ↦ by
        change φ₁ y⁻¹ = φ₂ y⁻¹; rw [map_inv₀, map_inv₀]
        exact congrArg (·⁻¹) hy)
    have hsub : M ≤ IntermediateField.map M.val eqF := by
      refine sup_le ?_ ?_
      · intro y hy
        exact ⟨⟨y, hL'M hy⟩, AlgHom.congr_fun h ⟨y, hy⟩, rfl⟩
      · intro y hy
        refine ⟨⟨y, hKhM hy⟩, ?_, rfl⟩
        change φ₁ (algebraMap Kh M ⟨y, hy⟩) = φ₂ (algebraMap Kh M ⟨y, hy⟩)
        rw [φ₁.commutes, φ₂.commutes]
    obtain ⟨z, hz, hz_eq⟩ := hsub x.property
    exact (Subtype.ext hz_eq : z = x) ▸ hz
  have hres_surj : Function.Surjective res := fun ψ ↦ by
    obtain ⟨τ, hτD, hτL'⟩ :=
      unique_ext_lift_hom_to_sup hBsep_comap L' huniqL' ψ
    have hτ_Kh : ∀ y : Kh, τ y.val = y.val := fun y ↦
      (IntermediateField.mem_fixedField_iff _ _).mp (hKh_eq ▸ y.property) τ hτD
    let φ : M →ₐ[Kh] SeparableClosure K :=
      { toRingHom := τ.toRingHom.comp M.val.toRingHom
        commutes' := fun y ↦ hτ_Kh y }
    exact ⟨φ, AlgHom.ext fun y ↦ hτL' y⟩
  exact Nat.card_congr (Equiv.ofBijective res ⟨hres_inj, hres_surj⟩)

private theorem exists_galois_fixedField_decompositionSubgroup_mem
    {Bsep : ValuationSubring (SeparableClosure K)}
    (Kh : IntermediateField K (SeparableClosure K))
    (hKh_eq : Kh = IntermediateField.fixedField (Bsep.decompositionSubgroup K))
    (L' : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L']
    {x : SeparableClosure K} (hx : x ∈ (L' ⊔ Kh : IntermediateField K (SeparableClosure K))) :
    ∃ (N : IntermediateField L' (SeparableClosure K))
      (_ : FiniteDimensional L' N) (_ : IsGalois L' N) (hxN : x ∈ N),
      (⟨x, hxN⟩ : N) ∈ IntermediateField.fixedField
        ((Bsep.comap N.val.toRingHom).decompositionSubgroup L') := by
  let M : IntermediateField K (SeparableClosure K) := L' ⊔ Kh
  let Sx : IntermediateField K (SeparableClosure K) := L' ⊔ K⟮x⟯
  have : FiniteDimensional K K⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  have : FiniteDimensional K Sx := IntermediateField.finiteDimensional_sup L' _
  let E0 : IntermediateField K (SeparableClosure K) :=
    IntermediateField.normalClosure K Sx (SeparableClosure K)
  have hfinE0 : FiniteDimensional K E0 := normalClosure.is_finiteDimensional K Sx _
  have hgalE0 : IsGalois K E0 := IsGalois.normalClosure K Sx _
  have hL'_E0 : L' ≤ E0 :=
    (le_sup_left : L' ≤ Sx).trans (IntermediateField.le_normalClosure Sx)
  have hxE0 : x ∈ E0 :=
    ((le_sup_right : K⟮x⟯ ≤ Sx).trans
      (IntermediateField.le_normalClosure Sx)) (IntermediateField.mem_adjoin_simple_self K _)
  let NF : FiniteGaloisIntermediateField K (SeparableClosure K) :=
    { toIntermediateField := E0, finiteDimensional := hfinE0, isGalois := hgalE0 }
  let N : IntermediateField L' (SeparableClosure K) :=
    { E0.toSubfield with algebraMap_mem' := fun y ↦ hL'_E0 y.property }
  let _ : Algebra L' E0 := (IntermediateField.inclusion hL'_E0).toAlgebra
  have _ : IsScalarTower K L' E0 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional L' E0 := FiniteDimensional.right K L' E0
  have : IsGalois L' E0 := IsGalois.tower_top_of_isGalois K L' E0
  let eNE : E0 ≃ₐ[L'] N :=
    { toFun := fun z ↦ ⟨z.val, z.property⟩, invFun := fun z ↦ ⟨z.val, z.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfinN : FiniteDimensional L' N := eNE.toLinearEquiv.finiteDimensional
  have hgalN : IsGalois L' N := IsGalois.of_algEquiv eNE
  refine ⟨N, hfinN, hgalN, hxE0,
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_⟩
  let σK : NF ≃ₐ[K] NF :=
    { toFun := fun z ↦ ⟨(σ ⟨z.val, z.property⟩).val, (σ ⟨z.val, z.property⟩).property⟩
      invFun := fun z ↦ ⟨(σ.symm ⟨z.val, z.property⟩).val, (σ.symm ⟨z.val, z.property⟩).property⟩
      left_inv := fun z ↦ Subtype.ext <| congrArg Subtype.val
          (σ.symm_apply_apply ⟨z.val, z.property⟩)
      right_inv := fun z ↦ Subtype.ext <| congrArg Subtype.val
          (σ.apply_symm_apply ⟨z.val, z.property⟩)
      map_mul' := fun a b ↦
        Subtype.ext <| congrArg Subtype.val (map_mul σ ⟨a.val, a.property⟩ ⟨b.val, b.property⟩)
      map_add' := fun a b ↦
        Subtype.ext <| congrArg Subtype.val (map_add σ ⟨a.val, a.property⟩ ⟨b.val, b.property⟩)
      map_smul' := fun c a ↦ Subtype.ext <| by
        change (σ ⟨(c • a).val, _⟩).val = c • (σ ⟨a.val, a.property⟩).val
        have h : (⟨(c • a).val, (c • a).property⟩ : N) =
            (algebraMap K L' c) • ⟨a.val, a.property⟩ := Subtype.ext (by
          change c • a.val = (algebraMap K L' c) • a.val
          rw [IsScalarTower.algebraMap_smul])
        rw [h, map_smul σ]
        change (algebraMap K L' c) • (σ ⟨a.val, a.property⟩).val = c • (σ ⟨a.val, a.property⟩).val
        rw [IsScalarTower.algebraMap_smul] }
  have hσK_D : σK ∈
      (Bsep.comap NF.toIntermediateField.val.toRingHom).decompositionSubgroup K := by
    rw [mem_decompositionSubgroup_iff]; intro z
    exact (mem_decompositionSubgroup_iff _ _).mp hσ ⟨z.val, z.property⟩
  obtain ⟨τ, hτD, hτNF⟩ := exists_lift_decompositionSubgroup_of_finiteGalois Bsep NF hσK_D
  have hτ_eq_σ : ∀ z : N, τ z.val = (σ z).val := fun z ↦ by
    have h := congrArg Subtype.val (AlgEquiv.congr_fun hτNF ⟨z.val, z.property⟩)
    exact (AlgEquiv.restrictNormalHom_apply NF.toIntermediateField τ ⟨z.val,
        z.property⟩).symm.trans h
  have hτ_M : ∀ y ∈ M, τ y = y := by
    let eqF := (AlgHom.equalizer τ.toAlgHom
      (AlgHom.id K (SeparableClosure K))).toIntermediateField
      (fun y hy ↦ by change τ y⁻¹ = y⁻¹; rw [map_inv₀]; exact congrArg (·⁻¹) hy)
    have hsub : M ≤ eqF := by
      refine sup_le ?_ ?_
      · intro y hy
        change τ y = y
        rw [hτ_eq_σ ⟨y, hL'_E0 hy⟩]
        exact congrArg Subtype.val (σ.commutes ⟨y, hy⟩)
      · intro y hy
        exact (IntermediateField.mem_fixedField_iff _ _).mp (hKh_eq ▸ hy) τ hτD
    exact fun y hy ↦ hsub hy
  exact Subtype.ext ((hτ_eq_σ ⟨x, hxE0⟩).symm.trans (hτ_M x hx))

private theorem valuation_comap_le_iff {F Ω : Type*} [Field F] [Field Ω]
    (BΩ : ValuationSubring Ω) (f : F →+* Ω) {y z : F} :
    (BΩ.comap f).valuation y ≤ (BΩ.comap f).valuation z ↔
      BΩ.valuation (f y) ≤ BΩ.valuation (f z) := by
  by_cases hz : z = 0
  · subst hz
    rw [map_zero, map_zero, map_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero, Valuation.zero_iff,
      Valuation.zero_iff, map_eq_zero]
  have hv1 := pos_iff_ne_zero.mpr ((BΩ.comap f).valuation.ne_zero_iff.mpr hz)
  have hv2 := pos_iff_ne_zero.mpr (BΩ.valuation.ne_zero_iff.mpr ((map_ne_zero f).mpr hz))
  rw [← div_le_one₀ hv1, ← div_le_one₀ hv2, ← map_div₀, ← map_div₀,
    valuation_le_one_iff, valuation_le_one_iff, mem_comap, map_div₀]

private theorem valuation_comap_lt_one_iff {F Ω : Type*} [Field F] [Field Ω]
    (BΩ : ValuationSubring Ω) (f : F →+* Ω) {y : F} :
    (BΩ.comap f).valuation y < 1 ↔ BΩ.valuation (f y) < 1 := by
  rw [← not_le, ← not_le]
  have h1 : (1 : (BΩ.comap f).ValueGroup) = (BΩ.comap f).valuation 1 := (map_one _).symm
  have h2 : (1 : BΩ.ValueGroup) = BΩ.valuation (f 1) := by rw [map_one, map_one]
  rw [h1, h2, valuation_comap_le_iff]

private theorem unique_ext_henselization_sup_immediate
    {Bsep : ValuationSubring (SeparableClosure K)}
    (Kh : IntermediateField K (SeparableClosure K))
    (hKh_eq : Kh = IntermediateField.fixedField (Bsep.decompositionSubgroup K))
    (L' : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L'] :
    let M : IntermediateField K (SeparableClosure K) := L' ⊔ Kh
    let _ : Algebra L' M := (IntermediateField.inclusion le_sup_left).toAlgebra
    let BL' : ValuationSubring L' := Bsep.comap L'.val.toRingHom
    let BM : ValuationSubring M := Bsep.comap M.val.toRingHom
    let hBL'BM : BM.comap (algebraMap L' M) = BL' := by ext x; rfl
    extRamificationIndex hBL'BM = 1 ∧ inertiaDegree hBL'BM = 1 := by
  intro M _ BL' BM hBL'BM
  refine ⟨?_, ?_⟩
  · refine (extRamificationIndex_eq_one_iff_forall_exists_valuation_eq hBL'BM).mpr fun x ↦ ?_
    obtain ⟨N, _, _, hxN, hx_fix⟩ :=
      exists_galois_fixedField_decompositionSubgroup_mem Kh hKh_eq L' x.property
    let BN : ValuationSubring N := Bsep.comap N.val.toRingHom
    have hBN : BN.comap (algebraMap L' N) = BL' := by ext y; rfl
    obtain ⟨a, ha⟩ := exists_valuation_eq_of_mem_fixedField_decompositionSubgroup BL' BN hBN
      ⟨⟨x.val, hxN⟩, hx_fix⟩
    refine ⟨a, ?_⟩
    rw [le_antisymm_iff, valuation_comap_le_iff Bsep M.val.toRingHom,
      valuation_comap_le_iff Bsep M.val.toRingHom]
    change Bsep.valuation (N.val.toRingHom (algebraMap L' N a)) ≤
        Bsep.valuation (N.val.toRingHom ⟨x.val, hxN⟩) ∧
      Bsep.valuation (N.val.toRingHom ⟨x.val, hxN⟩) ≤
        Bsep.valuation (N.val.toRingHom (algebraMap L' N a))
    rw [← valuation_comap_le_iff Bsep N.val.toRingHom,
      ← valuation_comap_le_iff Bsep N.val.toRingHom, ← le_antisymm_iff]
    exact ha
  · refine (inertiaDegree_eq_one_iff_surjective hBL'BM).mpr fun r ↦ ?_
    obtain ⟨⟨x, hxBM⟩, rfl⟩ := residue_surjective r
    by_cases hx_max : (⟨x, hxBM⟩ : BM) ∈ maximalIdeal BM
    · exact ⟨0, by rw [map_zero, (residue_eq_zero_iff _).mpr hx_max]⟩
    obtain ⟨N, _, _, hxN, hx_fix⟩ :=
      exists_galois_fixedField_decompositionSubgroup_mem Kh hKh_eq L' x.property
    let BN : ValuationSubring N := Bsep.comap N.val.toRingHom
    have hBN : BN.comap (algebraMap L' N) = BL' := by ext y; rfl
    have hxBN_val : BN.valuation ⟨x.val, hxN⟩ = 1 :=
      le_antisymm ((BN.valuation_le_one_iff _).mpr hxBM) (not_lt.mp fun hlt ↦ hx_max <|
        coe_mem_nonunits_iff.mp <| (BM.mem_nonunits_iff).mpr <|
          (valuation_comap_lt_one_iff Bsep M.val.toRingHom).mpr <|
            (valuation_comap_lt_one_iff Bsep N.val.toRingHom).mp hlt)
    obtain ⟨a, ha_lt⟩ := exists_valuation_sub_lt_one_of_mem_fixedField_decompositionSubgroup
      BL' BN hBN (xKd := ⟨⟨x.val, hxN⟩, hx_fix⟩) hxBN_val
    have ha_BN : algebraMap L' N a ∈ BN := by
      rw [show algebraMap L' N a = (algebraMap L' N a - ⟨x.val, hxN⟩) + ⟨x.val, hxN⟩ by ring]
      exact BN.add_mem _ _ (BN.nonunits_subset ((BN.mem_nonunits_iff).mpr ha_lt)) hxBM
    refine ⟨residue BL' ⟨a, hBN ▸ ha_BN⟩, ?_⟩
    rw [residueFieldMap_residue, ← sub_eq_zero, ← RingHom.map_sub, residue_eq_zero_iff,
      ← coe_mem_nonunits_iff]
    change (algebraMap L' M a - x : M) ∈ BM.nonunits
    rw [BM.mem_nonunits_iff, valuation_comap_lt_one_iff Bsep M.val.toRingHom]
    have h1 : M.val.toRingHom (algebraMap L' M a - x) =
        N.val.toRingHom (algebraMap L' N a - ⟨x.val, hxN⟩) := by
      rw [map_sub, map_sub]; rfl
    rw [h1]
    exact (valuation_comap_lt_one_iff Bsep N.val.toRingHom).mp ha_lt

private theorem ostrowski_lemma_of_unique_extension_isSeparable [FiniteDimensional K L]
    [Algebra.IsSeparable K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A)
    (huniq : ∀ B' : ValuationSubring L, B'.comap (algebraMap K L) = A → B' = B) :
    ∃ k : ℕ, Module.finrank K L =
      (ringExpChar (ResidueField A)) ^ k * extRamificationIndex hAB * inertiaDegree hAB := by
  let Kh := A.henselizationField
  let Ah := A.henselizationSubring
  obtain ⟨Bsep, hBsep_comap, hKh_eq, hAh_eq⟩ := A.exists_sepClosure_henselization_spec
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let L' : IntermediateField K (SeparableClosure K) := ι.fieldRange
  let eL : L ≃ₐ[K] L' := ι.equivFieldRange
  let BL' : ValuationSubring L' := Bsep.comap L'.val.toRingHom
  have hBL'_comap : BL'.comap (algebraMap K L') = A := by
    ext x; change algebraMap K (SeparableClosure K) x ∈ Bsep ↔ x ∈ A
    rw [← mem_comap, hBsep_comap]
  have hB_eq : BL'.comap eL.toRingHom = B :=
    huniq (BL'.comap eL.toRingHom) (by
      ext x; rw [mem_comap, mem_comap]
      change (eL (algebraMap K L x) : L') ∈ BL' ↔ x ∈ A
      rw [eL.commutes]; exact SetLike.ext_iff.mp hBL'_comap x)
  have huniqL' : ∀ B' : ValuationSubring L', B'.comap (algebraMap K L') = A → B' = BL' := by
    intro B' hB'
    have h1 : (B'.comap eL.toRingHom).comap (algebraMap K L) = A := by
      ext x; rw [mem_comap, mem_comap]
      change (eL (algebraMap K L x) : L') ∈ B' ↔ x ∈ A
      rw [eL.commutes]; exact SetLike.ext_iff.mp hB' x
    have heq := (huniq _ h1).trans hB_eq.symm
    ext y; obtain ⟨x, rfl⟩ := eL.surjective y
    exact SetLike.ext_iff.mp heq x
  let M : IntermediateField K (SeparableClosure K) := L' ⊔ Kh
  let _ : Algebra Kh M := (IntermediateField.inclusion le_sup_right).toAlgebra
  let _ : Algebra L' M := (IntermediateField.inclusion le_sup_left).toAlgebra
  have _ : IsScalarTower K Kh M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K L' M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional K L' := eL.toLinearEquiv.finiteDimensional
  have _ : FiniteDimensional Kh M := finiteDimensional_sup_right L' Kh
  let BM : ValuationSubring M := Bsep.comap M.val.toRingHom
  have hAhBM : BM.comap (algebraMap Kh M) = Ah := by
    change BM.comap (algebraMap Kh M) = A.henselizationSubring
    rw [hAh_eq]; ext x; rfl
  have hBL'BM : BM.comap (algebraMap L' M) = BL' := by ext x; rfl
  have hAKh : Ah.comap (algebraMap K Kh) = A := A.comap_henselizationSubring
  have hAM : BM.comap (algebraMap K M) = A := by
    ext x; change algebraMap K (SeparableClosure K) x ∈ Bsep ↔ x ∈ A
    rw [← mem_comap, hBsep_comap]
  have hdeg_eq : Module.finrank Kh M = Module.finrank K L' :=
    unique_ext_finrank_henselization_sup hBsep_comap Kh hKh_eq L' huniqL'
  have he_Kh : extRamificationIndex hAKh = 1 :=
    (extRamificationIndex_eq_one_iff_forall_exists_valuation_eq hAKh).mpr fun x ↦
      A.exists_valuation_algebraMap_eq_henselizationSubring x
  have hf_Kh : inertiaDegree hAKh = 1 := by
    let _ : Algebra (ResidueField A) (ResidueField Ah) := (residueFieldMap hAKh).toAlgebra
    exact (LinearEquiv.ofBijective (Algebra.linearMap (ResidueField A) (ResidueField Ah))
      A.residueField_henselizationSubring_bijective).finrank_eq.symm.trans (Module.finrank_self _)
  obtain ⟨he_ML', hf_ML'⟩ := unique_ext_henselization_sup_immediate Kh hKh_eq L'
  have he_eq : extRamificationIndex hAhBM = extRamificationIndex hBL'_comap := by
    have h1 := extRamificationIndex_tower hAKh hAhBM hAM
    have h2 := extRamificationIndex_tower hBL'_comap hBL'BM hAM
    rw [he_Kh, one_mul] at h1; rw [he_ML', mul_one] at h2; exact h1.symm.trans h2
  have hf_eq : inertiaDegree hAhBM = inertiaDegree hBL'_comap := by
    have h1 := inertiaDegree_tower hAKh hAhBM hAM
    have h2 := inertiaDegree_tower hBL'_comap hBL'BM hAM
    rw [hf_Kh, one_mul] at h1; rw [hf_ML', mul_one] at h2; exact h1.symm.trans h2
  have hres_char : ringExpChar (ResidueField Ah) = ringExpChar (ResidueField A) :=
    ringExpChar_residueField_eq hAKh
  obtain ⟨k, hk⟩ := ostrowski_lemma hAhBM
  rw [hres_char, he_eq, hf_eq, hdeg_eq] at hk
  refine ⟨k, ?_⟩
  rw [eL.toLinearEquiv.finrank_eq, hk,
    extRamificationIndex_eq_of_algEquiv hAB hBL'_comap eL hB_eq,
    inertiaDegree_eq_of_algEquiv hAB hBL'_comap eL hB_eq]

/-- **Ostrowski's lemma (unique-extension form, without Henselian assumption).** For any finite
extension `L / K` and `B : ValuationSubring L` which is the unique valuation subring of `L`
contracting to `A`, `[L : K] = (ringExpChar (ResidueField A)) ^ k * e(B / A) * f(B / A)` for some
`k : ℕ`. -/
theorem ostrowski_lemma_of_unique_extension [FiniteDimensional K L] {A : ValuationSubring K}
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A)
    (huniq : ∀ B' : ValuationSubring L, B'.comap (algebraMap K L) = A → B' = B) :
    ∃ k : ℕ, Module.finrank K L =
      (ringExpChar (ResidueField A)) ^ k * extRamificationIndex hAB * inertiaDegree hAB := by
  let S := separableClosure K L; let BS : ValuationSubring S := B.comap (algebraMap S L)
  have hBS : B.comap (algebraMap S L) = BS := rfl
  have hABS : BS.comap (algebraMap K S) = A := comap_intermediateField hAB S
  have huniqS : ∀ B' : ValuationSubring S, B'.comap (algebraMap K S) = A → B' = BS := by
    intro B' hB'
    obtain ⟨C, hC⟩ := B'.exists_comap_eq (algebraMap S L)
    have hCA : C.comap (algebraMap K L) = A := by
      ext x; rw [mem_comap, IsScalarTower.algebraMap_apply K S L, ← mem_comap (A := C), hC,
        ← mem_comap, hB']
    rw [huniq C hCA] at hC; exact hC.symm
  obtain ⟨k₁, hk₁⟩ := ostrowski_lemma_of_unique_extension_isSeparable hABS huniqS
  obtain ⟨k₂, hk₂⟩ := ostrowski_lemma_of_isPurelyInseparable hBS
  rw [ringExpChar_residueField_eq hABS] at hk₂; refine ⟨k₁ + k₂, ?_⟩
  rw [← Module.finrank_mul_finrank K S L, hk₁, hk₂, extRamificationIndex_tower hABS hBS hAB,
    inertiaDegree_tower hABS hBS hAB, pow_add]; ring

/-- In residue characteristic `0`, every finite extension over Henselian `A` is defectless. -/
theorem finrank_eq_extRamificationIndex_mul_inertiaDegree_of_charZero [FiniteDimensional K L]
    {A : ValuationSubring K} [HenselianLocalRing A] [CharZero (ResidueField A)]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    Module.finrank K L = extRamificationIndex hAB * inertiaDegree hAB := by
  obtain ⟨k, hk⟩ := ostrowski_lemma hAB; simpa [ringExpChar.eq_one] using hk

/-- For any finite extension `L / K` over Henselian `A`, `e(B / A) * f(B / A)` divides `[L : K]`. -/
theorem extRamificationIndex_mul_inertiaDegree_dvd_finrank [FiniteDimensional K L]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    extRamificationIndex hAB * inertiaDegree hAB ∣ Module.finrank K L := by
  obtain ⟨k, hk⟩ := ostrowski_lemma hAB
  exact ⟨(ringExpChar (ResidueField A)) ^ k, by rw [hk, mul_assoc, mul_comm]⟩

/-- The *Henselian defect* `d(B / A) = [L : K] / (e(B / A) * f(B / A))`. -/
noncomputable def henselianDefect {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) : ℕ :=
  Module.finrank K L / (extRamificationIndex hAB * inertiaDegree hAB)

/-- Defining formula for `ValuationSubring.henselianDefect`. -/
theorem henselianDefect_def {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) :
    henselianDefect hAB = Module.finrank K L / (extRamificationIndex hAB * inertiaDegree hAB) := rfl

/-- Bridge between `ValuationSubring.henselianDefect` and
`ValuationSubring.uniqueExtensionDefect`. -/
theorem henselianDefect_eq_uniqueExtensionDefect {A : ValuationSubring K} {B : ValuationSubring L}
    [A.valuation.HasExtension B.valuation] (hAB : B.comap (algebraMap K L) = A) :
    henselianDefect hAB = A.uniqueExtensionDefect B := by
  rw [henselianDefect_def, uniqueExtensionDefect_def,
    extRamificationIndex_eq_ramificationIndex hAB, inertiaDegree_eq_residueDegree hAB]

/-- Fundamental Ostrowski identity `[L : K] = henselianDefect hAB * e(B / A) * f(B / A)`. -/
theorem finrank_eq_henselianDefect_mul [FiniteDimensional K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    Module.finrank K L = henselianDefect hAB * extRamificationIndex hAB * inertiaDegree hAB := by
  rw [henselianDefect_def, mul_assoc,
    Nat.div_mul_cancel (extRamificationIndex_mul_inertiaDegree_dvd_finrank hAB)]

/-- Over Henselian `A`, `henselianDefect hAB` is a power of `ringExpChar (ResidueField A)`. -/
theorem exists_henselianDefect_eq_pow_ringExpChar [FiniteDimensional K L] {A : ValuationSubring K}
    [HenselianLocalRing A] {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    ∃ k : ℕ, henselianDefect hAB = (ringExpChar (ResidueField A)) ^ k := by
  obtain ⟨k, hk⟩ := ostrowski_lemma hAB; refine ⟨k, ?_⟩
  rw [henselianDefect_def, hk, mul_assoc,
    Nat.mul_div_cancel _ (Nat.mul_pos (extRamificationIndex_pos hAB) (inertiaDegree_pos hAB))]

/-- Over Henselian `A`, `0 < henselianDefect hAB`. -/
theorem henselianDefect_pos [FiniteDimensional K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) : 0 < henselianDefect hAB := by
  obtain ⟨k, hk⟩ := exists_henselianDefect_eq_pow_ringExpChar hAB
  exact hk ▸ pow_pos (expChar_pos (ResidueField A) _) k

/-- In residue characteristic `0`, `henselianDefect hAB = 1`. -/
@[simp]
theorem henselianDefect_eq_one_of_charZero [FiniteDimensional K L] {A : ValuationSubring K}
    [HenselianLocalRing A] [CharZero (ResidueField A)] {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) : henselianDefect hAB = 1 := by
  obtain ⟨k, hk⟩ := exists_henselianDefect_eq_pow_ringExpChar hAB
  simpa [ringExpChar.eq_one] using hk

/-- **Multiplicativity of the Henselian defect in a Henselian tower `K → L → M`.** -/
theorem henselianDefect_tower {M : Type*} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [FiniteDimensional K L] [FiniteDimensional L M]
    {A : ValuationSubring K} [HenselianLocalRing A] {B : ValuationSubring L}
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A) :
    henselianDefect hAC = henselianDefect hAB * henselianDefect hBC := by
  have := FiniteDimensional.trans K L M; have := henselianLocalRing_of_comap_eq A hAB
  have h1 := finrank_eq_henselianDefect_mul hAC
  rw [← Module.finrank_mul_finrank K L M, finrank_eq_henselianDefect_mul hAB,
    finrank_eq_henselianDefect_mul hBC, extRamificationIndex_tower hAB hBC hAC,
    inertiaDegree_tower hAB hBC hAC] at h1
  have hpos := Nat.mul_pos
    (Nat.mul_pos (extRamificationIndex_pos hAB) (extRamificationIndex_pos hBC))
    (Nat.mul_pos (inertiaDegree_pos hAB) (inertiaDegree_pos hBC))
  exact Nat.eq_of_mul_eq_mul_right hpos (by
    calc henselianDefect hAC * (extRamificationIndex hAB * extRamificationIndex hBC *
          (inertiaDegree hAB * inertiaDegree hBC))
        = henselianDefect hAC * (extRamificationIndex hAB * extRamificationIndex hBC) *
          (inertiaDegree hAB * inertiaDegree hBC) := by ring
      _ = henselianDefect hAB * extRamificationIndex hAB * inertiaDegree hAB *
          (henselianDefect hBC * extRamificationIndex hBC * inertiaDegree hBC) := h1.symm
      _ = (henselianDefect hAB * henselianDefect hBC) *
          (extRamificationIndex hAB * extRamificationIndex hBC *
          (inertiaDegree hAB * inertiaDegree hBC)) := by ring)

end OstrowskiLemma

/-! ### 2. Concrete Nontrivial Henselian Ostrowski Witnesses -/

section Witnesses

private noncomputable def laurentResidueEquiv (F : Type*) [Field F] :
    ResidueField (Valued.v (R := F⸨X⸩)).valuationSubring ≃+* F :=
  (ResidueField.mapEquiv (RingEquiv.subringCongr (by
    ext x; rw [mem_toSubring, Valuation.mem_valuationSubring_iff, ← Valuation.mem_integer_iff,
      ← TauCeti.Huber.LaurentSeries.powerSeries_as_subring_eq_integer]))).trans
    (TauCeti.LaurentSeries.residueFieldEquiv F)

private theorem laurentResidueEquiv_residue (F : Type*) [Field F]
    (a : (Valued.v (R := F⸨X⸩)).valuationSubring) :
    laurentResidueEquiv F (residue _ a) = (a : F⸨X⸩).coeff 0 := by
  rw [laurentResidueEquiv, RingEquiv.trans_apply, ResidueField.mapEquiv_apply,
    ResidueField.map_residue, TauCeti.LaurentSeries.residueFieldEquiv_residue]; rfl

private theorem ringChar_laurentResidue (F : Type*) [Field F] :
    ringChar (ResidueField (Valued.v (R := F⸨X⸩)).valuationSubring) = ringChar F :=
  have := charP_of_injective_ringHom (f := (laurentResidueEquiv F).symm.toRingHom)
    (laurentResidueEquiv F).symm.injective (ringChar F)
  ringChar.eq _ _

private theorem valuation_sq_ne_exp_neg_one {F : Type*} [Field F] (q : F⸨X⸩) :
    (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰) (q ^ 2) ≠ exp (-1 : ℤ) := by
  intro hord; rw [map_pow] at hord
  induction hq0 : (Valued.v : Valuation F⸨X⸩ ℤᵐ⁰) q using WithZero.recZeroCoe with
  | zero => rw [hq0, zero_pow (by decide : 2 ≠ 0)] at hord; exact WithZero.exp_ne_zero hord.symm
  | coe a =>
    rw [hq0] at hord
    change exp (2 * Multiplicative.toAdd a) = exp (-1 : ℤ) at hord
    have := exp_injective hord; omega

private theorem irreducible_X_sq_sub_T {F : Type*} [Field F] :
    Irreducible (X ^ 2 - C (HahnSeries.single 1 (1 : F)) : (F⸨X⸩)[X]) := by
  set T : F⸨X⸩ := HahnSeries.single 1 1
  have hdeg : (X ^ 2 - C T : (F⸨X⸩)[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (p := (X ^ 2 - C T : (F⸨X⸩)[X]))
    (by rw [hdeg]; decide) fun q hq ↦ ?_
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
  exact valuation_sq_ne_exp_neg_one q (by rw [hq]; simp [T, LaurentSeries.valuation_single_zpow])

private theorem zmod3_sq_ne_neg_one (c : ZMod 3) : c ^ 2 ≠ -1 := by
  fin_cases c <;> decide

private theorem irreducible_X_sq_add_one_zmod3_laurent :
    Irreducible (X ^ 2 + 1 : ((ZMod 3)⸨X⸩)[X]) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdeg : (X ^ 2 + 1 : ((ZMod 3)⸨X⸩)[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (p := (X ^ 2 + 1 : ((ZMod 3)⸨X⸩)[X]))
    (by rw [hdeg]; decide) fun q hq ↦ ?_
  rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one, add_eq_zero_iff_eq_neg] at hq
  have hord0 : (Valued.v : Valuation (ZMod 3)⸨X⸩ ℤᵐ⁰) q ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hsq := one_lt_pow₀ hgt (by decide : 2 ≠ 0)
    rw [← map_pow, hq, Valuation.map_neg, map_one] at hsq; exact lt_irrefl _ hsq
  obtain ⟨F, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe (ZMod 3) q).mp hord0
  have hsqF : F ^ 2 = -1 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
    rw [map_pow, map_neg, map_one]; exact hq)
  have hc := congrArg PowerSeries.constantCoeff hsqF; rw [map_pow, map_neg, map_one] at hc
  exact zmod3_sq_ne_neg_one (PowerSeries.constantCoeff F) hc

/-- **Nontrivial Henselian char-0 Ostrowski witness (`e = 2, f = 1, defect = 1`).** -/
theorem exists_henselian_charZero_ostrowski_witness :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (A : ValuationSubring K) (_ : HenselianLocalRing A) (B : ValuationSubring L)
      (hAB : B.comap (algebraMap K L) = A),
      ringExpChar (ResidueField A) = 1 ∧ Module.finrank K L = 2 ∧
        extRamificationIndex hAB = 2 ∧ inertiaDegree hAB = 1 ∧ henselianDefect hAB = 1 := by
  let K := ℚ⸨X⸩; let A : ValuationSubring K := (Valued.v (R := K)).valuationSubring
  let T : K := HahnSeries.single 1 1
  have hirr : Irreducible (X ^ 2 - C T : K[X]) := irreducible_X_sq_sub_T
  let _ : Fact (Irreducible (X ^ 2 - C T : K[X])) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ 2 - C T : K[X])
  have hdeg : (X ^ 2 - C T : K[X]).natDegree = 2 := by compute_degree!
  let hpb := AdjoinRoot.powerBasis hirr.ne_zero; have hfin : FiniteDimensional K L := hpb.finite
  have hrank : Module.finrank K L = 2 := by rw [hpb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  let B : ValuationSubring L := A.algebraicExtension L
  have hAB : B.comap (algebraMap K L) = A := comap_algebraicExtension A
  have hres_cz : CharZero (ResidueField A) := by
    have hrc : ringChar (ResidueField A) = 0 := by simpa [A, K] using ringChar_laurentResidue ℚ
    have : CharP (ResidueField A) 0 := hrc ▸ ringChar.charP (ResidueField A)
    exact CharP.charP_to_charZero _
  let π : L := AdjoinRoot.root (X ^ 2 - C T : K[X])
  have hπ_sq : π ^ 2 = algebraMap K L T := by
    have hroot := AdjoinRoot.eval₂_root (X ^ 2 - C T : K[X])
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hroot; exact hroot
  have hπ_ne : π ≠ 0 := fun h0 ↦ one_ne_zero (HahnSeries.single_eq_zero_iff.mp
    ((map_eq_zero_iff _ (algebraMap K L).injective).mp (by rw [← hπ_sq, h0, zero_pow (by decide)])))
  let δ : (B.ValueGroup)ˣ := Units.mk0 (B.valuation π) (B.valuation.ne_zero_iff.mpr hπ_ne)
  have hδ_not_mem : δ ∉ (mapValueGroupUnits hAB).range := by
    rw [mem_range_mapValueGroupUnits_iff hAB]; rintro ⟨q, _, hq⟩
    have hq_sq : B.valuation (algebraMap K L (q ^ 2)) = B.valuation (algebraMap K L T) := by
      rw [map_pow, map_pow, hq]; change ((δ ^ 2 : (B.ValueGroup)ˣ) : B.ValueGroup) = _
      rw [Units.val_pow_eq_pow_val]; simp [δ, ← map_pow, hπ_sq]
    rw [valuation_algebraMap_eq_iff hAB] at hq_sq
    have hv_eq := ((Valuation.isEquiv_valuation_valuationSubring
      (Valued.v : Valuation K ℤᵐ⁰)).eq_iff).mpr hq_sq
    have hvT : (Valued.v : Valuation ℚ⸨X⸩ ℤᵐ⁰) T = exp (-1 : ℤ) := by
      simp [T, LaurentSeries.valuation_single_zpow]
    exact valuation_sq_ne_exp_neg_one q (hv_eq.trans hvT)
  have he_gt : 1 < extRamificationIndex hAB := by
    have := finite_valueGroup_quotient hAB
    rw [extRamificationIndex_def, Nat.one_lt_iff_ne_zero_and_ne_one]
    refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
    rw [ne_eq, Subgroup.index_eq_one, Subgroup.eq_top_iff']; push Not; exact ⟨δ, hδ_not_mem⟩
  have hineq := extRamificationIndex_mul_inertiaDegree_le_finrank hAB
  have hf_pos := inertiaDegree_pos hAB; rw [hrank] at hineq
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, hfin, A, inferInstance, B, hAB,
    ringExpChar.eq_one _, hrank, by nlinarith, by nlinarith, henselianDefect_eq_one_of_charZero hAB⟩

/-- **Nontrivial Henselian char-3 Ostrowski witness (`p = 3, e = 1, f = 2, defect = 1`).** -/
theorem exists_henselian_charPos_ostrowski_witness :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (A : ValuationSubring K) (_ : HenselianLocalRing A) (B : ValuationSubring L)
      (hAB : B.comap (algebraMap K L) = A),
      ringExpChar (ResidueField A) = 3 ∧ Module.finrank K L = 2 ∧
        extRamificationIndex hAB = 1 ∧ inertiaDegree hAB = 2 ∧ henselianDefect hAB = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A : ValuationSubring (ZMod 3)⸨X⸩ := (Valued.v (R := (ZMod 3)⸨X⸩)).valuationSubring
  have hirr : Irreducible (X ^ 2 + 1 : ((ZMod 3)⸨X⸩)[X]) := irreducible_X_sq_add_one_zmod3_laurent
  let _ : Fact (Irreducible (X ^ 2 + 1 : ((ZMod 3)⸨X⸩)[X])) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ 2 + 1 : ((ZMod 3)⸨X⸩)[X])
  have hdeg : (X ^ 2 + 1 : ((ZMod 3)⸨X⸩)[X]).natDegree = 2 := by compute_degree!
  let hpb := AdjoinRoot.powerBasis hirr.ne_zero
  have hfin : FiniteDimensional (ZMod 3)⸨X⸩ L := hpb.finite
  have hrank : Module.finrank (ZMod 3)⸨X⸩ L = 2 := by
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  let B : ValuationSubring L := A.algebraicExtension L
  have hAB : B.comap (algebraMap (ZMod 3)⸨X⸩ L) = A := comap_algebraicExtension A
  have hexp3 : ringExpChar (ResidueField A) = 3 := by
    have : CharP (ResidueField A) 3 :=
      charP_of_injective_ringHom (f := (laurentResidueEquiv (ZMod 3)).symm.toRingHom)
        (laurentResidueEquiv (ZMod 3)).symm.injective 3
    have : ExpChar (ResidueField A) 3 := ExpChar.prime Nat.prime_three
    exact ringExpChar.eq (ResidueField A) 3
  let α : L := AdjoinRoot.root (X ^ 2 + 1 : ((ZMod 3)⸨X⸩)[X])
  have hα_sq : α ^ 2 = -1 := by
    have hroot := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ((ZMod 3)⸨X⸩)[X])
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at hroot
    exact eq_neg_of_add_eq_zero_left hroot
  have hα_mem : α ∈ B := by
    rw [← B.valuation_le_one_iff]; by_contra hgt; push Not at hgt
    have h1 := one_lt_pow₀ hgt (by decide : 2 ≠ 0)
    rw [← map_pow, hα_sq, Valuation.map_neg, map_one] at h1; exact lt_irrefl _ h1
  have hnot_surj : ¬ Function.Surjective (residueFieldMap hAB) := fun hsurj ↦ by
    obtain ⟨r, hr⟩ := hsurj (residue B ⟨α, hα_mem⟩); obtain ⟨a, rfl⟩ := residue_surjective r
    rw [residueFieldMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at hr
    have hprod_mem : restrictAlgebraMap hAB (a ^ 2 + 1) ∈ maximalIdeal B := by
      have hfac : restrictAlgebraMap hAB (a ^ 2 + 1) =
          (restrictAlgebraMap hAB a - ⟨α, hα_mem⟩) * (restrictAlgebraMap hAB a + ⟨α, hα_mem⟩) := by
        ext; push_cast [coe_restrictAlgebraMap]; linear_combination hα_sq
      rw [hfac]; exact (maximalIdeal B).mul_mem_right _ hr
    have h0 : residue A (a ^ 2 + 1) = 0 := by
      rw [residue_eq_zero_iff, ← coe_mem_nonunits_iff, A.mem_nonunits_iff]
      have hB_lt : B.valuation (algebraMap (ZMod 3)⸨X⸩ L ((a : (ZMod 3)⸨X⸩) ^ 2 + 1)) < 1 := by
        simpa [mem_maximalIdeal, _root_.mem_nonunits_iff] using
          (B.valuation_lt_one_iff (restrictAlgebraMap hAB (a ^ 2 + 1))).mp hprod_mem
      rw [← B.valuation.map_one, ← (algebraMap (ZMod 3)⸨X⸩ L).map_one,
        valuation_algebraMap_lt_iff hAB, map_one] at hB_lt
      exact hB_lt
    rw [map_add, map_pow, map_one, add_eq_zero_iff_eq_neg] at h0
    have hval_res : (laurentResidueEquiv (ZMod 3) (residue A a)) ^ 2 = -1 := by
      rw [← map_pow, h0, map_neg, map_one]
    rw [laurentResidueEquiv_residue (ZMod 3) a] at hval_res
    exact zmod3_sq_ne_neg_one ((a : (ZMod 3)⸨X⸩).coeff 0) hval_res
  have hf_gt : 1 < inertiaDegree hAB := by
    rw [Nat.one_lt_iff_ne_zero_and_ne_one]
    exact ⟨(inertiaDegree_pos hAB).ne',
      fun h1 ↦ hnot_surj ((inertiaDegree_eq_one_iff_surjective hAB).mp h1)⟩
  have hineq := extRamificationIndex_mul_inertiaDegree_le_finrank hAB
  have he_pos := extRamificationIndex_pos hAB; rw [hrank] at hineq
  have he : extRamificationIndex hAB = 1 := by nlinarith
  have hf : inertiaDegree hAB = 2 := by nlinarith
  exact ⟨(ZMod 3)⸨X⸩, L, inferInstance, inferInstance, inferInstance, hfin, A, inferInstance, B,
    hAB, hexp3, hrank, he, hf, by rw [henselianDefect_def, hrank, he, hf]⟩

end Witnesses

end ValuationSubring
