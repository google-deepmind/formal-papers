module

public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import PaperLib.NumberTheory.TwoPowerCyclotomic.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Unramified.Locus
public import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient

import PaperLib.FieldTheory.Galois.Compositum
import PaperLib.NumberTheory.Iwasawa.RankStabilization
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.Data.ZMod.Pow
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Rational Cyclotomic $\mathbb{Z}_2$-Layers, Composita, and Two-Tower Stabilization

This module develops three reusable components connecting two-power cyclotomic fields,
$\mathbb{Z}_p$-extensions, and Fukuda-style class group 2-rank stabilization:

1. **Layers of the rational cyclotomic $\mathbb{Z}_2$-extension**: proves that under any
   $\mathbb{Q}$-embedding `ι : CyclotomicField (2 ^ (m + 2)) ℚ →ₐ[ℚ] AlgebraicClosure ℚ`, the
   maximal real subfield `realCyclotomicFieldTwoPow (m + 2)` maps onto the `m`-th layer
   `zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m`, identifies layer `1` with $\mathbb{Q}(\sqrt{2})$,
   and deduces disjointness from `ratCyclotomicZpExtension 2` whenever a finite extension contains
   no square root of `2`.
2. **Compositum with a $\mathbb{Z}_p$-extension (universe-polymorphic)**: for a Galois ambient
   extension `Ω / k`, a finite intermediate field `k₀`, and a $\mathbb{Z}_p$-extension `K / k`,
   proves that `k₀ ⊔ K / k₀` is again a $\mathbb{Z}_p$-extension and identifies its `r`-th finite
   layer with `k₀ ⊔ K_{m₀ + r}` where `k₀ ⊓ K = K_{m₀}`.
3. **Ramification and 2-rank stabilization along cyclotomic $\mathbb{Z}_2$-towers**: for any
   number field `k₀ ≤ AlgebraicClosure ℚ` containing a primitive 4th root of unity, missing
   $\sqrt{2}$, and having ramification index at most `2` above `2`, proves unramifiedness away from
   `2`, total ramification index `2 ^ r` above `2`, and class group 2-rank stabilization along the
   cyclotomic $\mathbb{Z}_2$-tower over `k₀`.

## Main declarations

* `Iwasawa.realCyclotomicFieldTwoPow_map_eq_zpLayer`,
  `Iwasawa.nonempty_realCyclotomicFieldTwoPow_algEquiv_zpLayer`: identification of the `m`-th
  layer of `ratCyclotomicZpExtension 2` with `realCyclotomicFieldTwoPow (m + 2)`.
* `Iwasawa.zpLayer_one_ratCyclotomic_eq_adjoin_sqrt_two`,
  `Iwasawa.disjoint_ratCyclotomicZpExtension_of_no_sqrt_two`: layer-1 characterization and
  disjointness criterion.
* `Iwasawa.isZpExtension_extendScalars_sup_left`, `Iwasawa.isZpExtension_sup_left`,
  `Iwasawa.zpLayer_extendScalars_sup_left_eq`,
  `Iwasawa.zpLayer_extendScalars_sup_left_eq_of_disjoint`: $\mathbb{Z}_p$-extension permanence and
  layer identification under compositum with a finite extension.
* `Iwasawa.isUnramifiedAt_zpLayer_cyclotomicTwoTower_of_not_two`,
  `Iwasawa.adjoin_zeta_map_eq_zpLayer_cyclotomicTwoTower`,
  `Iwasawa.nonempty_adjoin_zeta_algEquiv_zpLayer_cyclotomicTwoTower`,
  `Iwasawa.ramificationIdx_zpLayer_cyclotomicTwoTower`,
  `Iwasawa.twoRank_classGroup_zpLayer_eq_of_cyclotomicTwoTower`: ramification analysis and 2-rank
  stabilization along cyclotomic $\mathbb{Z}_2$-towers.

## References

* Mohamed Mahmoud Chems-Eddin, *The rank of the 2-class group of some fields with large degree*,
  arXiv:2001.00865 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.TwoPowerCyclotomic TauCeti
open scoped IntermediateField NumberField Topology

namespace Iwasawa

/-! ### 1. Layers of the rational cyclotomic $\mathbb{Z}_2$-extension -/

section RatCyclotomicLayers

private theorem localCyclotomicCharacter_eq_one_or_neg_one_of_ratChar_eq_one
    {σ : Gal(AlgebraicClosure ℚ/ℚ)} (hσ : ratCyclotomicZpChar 2 σ = 1) :
    localCyclotomicCharacter 2 ℚ σ = 1 ∨ localCyclotomicCharacter 2 ℚ σ = -1 := by
  let u : ℤ_[2]ˣ := localCyclotomicCharacter 2 ℚ σ
  let δ : (ZMod (2 ^ padicUnitsDepth 2))ˣ := (padicIntUnitsEquivZModUnitsProd 2 u).1
  have hu2 : (padicIntUnitsEquivZModUnitsProd 2 u).2 = 1 :=
    (ratCyclotomicZpChar_apply 2 σ).symm.trans hσ
  have hprod : padicIntUnitsEquivZModUnitsProd 2 u =
      padicIntUnitsEquivZModUnitsProd 2 (padicUnitsSection 2 δ) := by
    rw [padicIntUnitsEquivZModUnitsProd_padicUnitsSection]
    exact Prod.ext rfl hu2
  have hu_sec : u = padicUnitsSection 2 δ := (padicIntUnitsEquivZModUnitsProd 2).injective hprod
  have hsq : u ^ 2 = 1 := by
    have ht := padicUnitsSection_pow_totient (p := 2) δ
    have htot : (2 ^ padicUnitsDepth 2).totient = 2 := by rw [padicUnitsDepth_two]; decide
    rw [← hu_sec, htot] at ht
    exact ht
  have hring : ((u : ℤ_[2]) - 1) * ((u : ℤ_[2]) + 1) = 0 := by
    have hval : (u : ℤ_[2]) ^ 2 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg (Units.val : ℤ_[2]ˣ → ℤ_[2]) hsq
    linear_combination hval
  rcases mul_eq_zero.mp hring with h1 | h2
  · left; exact Units.ext (sub_eq_zero.mp h1)
  · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2)

private theorem algHom_twoPowCyclotomic_apply_eq_of_ratChar_eq_one (n : ℕ) (hn : 2 ≤ n)
    (ι : CyclotomicField (2 ^ n) ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
    {σ : Gal(AlgebraicClosure ℚ/ℚ)} (hσ : ratCyclotomicZpChar 2 σ = 1)
    (x : CyclotomicField (2 ^ n) ℚ) :
    σ (ι x) = ι x ∨ σ (ι x) = ι (twoPowComplexConj n x) := by
  have ht_pow : (ι (twoPowZeta n)) ^ (2 ^ n) = 1 := by
    rw [← map_pow, twoPowZeta_pow_two_pow, map_one]
  have hspec := cyclotomicCharacter.spec 2 σ.toRingEquiv (ι (twoPowZeta n)) ht_pow
  rw [← localCyclotomicCharacter_apply (p := 2) (K := ℚ) σ] at hspec
  have h_ext : ∀ (g : CyclotomicField (2 ^ n) ℚ →ₐ[ℚ] AlgebraicClosure ℚ),
      ((σ.toAlgHom).comp ι) (twoPowZeta n) = g (twoPowZeta n) →
      (σ.toAlgHom).comp ι = g := fun g hg ↦ by
    rw [← AlgHom.equalizer_eq_top, ← top_le_iff,
      ← IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := 2 ^ n)
        (A := ℚ) (B := CyclotomicField (2 ^ n) ℚ) (twoPowZeta_spec n)]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hg)
  have h1lt : 1 < 2 ^ n := one_lt_pow₀ (by decide) (by omega)
  have _ : Fact (1 < 2 ^ n) := ⟨h1lt⟩
  rcases localCyclotomicCharacter_eq_one_or_neg_one_of_ratChar_eq_one hσ with h1 | hm1
  · left
    have hz : ((σ.toAlgHom).comp ι) (twoPowZeta n) = ι (twoPowZeta n) := by
      change σ.toRingEquiv (ι (twoPowZeta n)) = ι (twoPowZeta n)
      rw [hspec, h1, Units.val_one, map_one, ZMod.val_one, pow_one]
    exact AlgHom.congr_fun (h_ext ι hz) x
  · right
    have hz : ((σ.toAlgHom).comp ι) (twoPowZeta n) =
        (ι.comp (twoPowComplexConj n).toAlgHom) (twoPowZeta n) := by
      change σ.toRingEquiv (ι (twoPowZeta n)) = ι (twoPowComplexConj n (twoPowZeta n))
      rw [hspec, hm1, Units.val_neg, Units.val_one, map_neg, map_one,
        TauCeti.pow_val_neg ht_pow 1, TauCeti.pow_val_one ht_pow, ← map_inv₀,
        twoPowComplexConj_zeta]
    exact AlgHom.congr_fun (h_ext (ι.comp (twoPowComplexConj n).toAlgHom) hz) x

/-- Under any $\mathbb{Q}$-embedding $\iota : \mathbb{Q}(\zeta_{2^{m+2}}) \hookrightarrow
\overline{\mathbb{Q}}$, the maximal real subfield $K_{m+2}^+$ maps onto the $m$-th layer of the
rational cyclotomic $\mathbb{Z}_2$-extension. -/
theorem realCyclotomicFieldTwoPow_map_eq_zpLayer (m : ℕ)
    (ι : CyclotomicField (2 ^ (m + 2)) ℚ →ₐ[ℚ] AlgebraicClosure ℚ) :
    (realCyclotomicFieldTwoPow (m + 2)).map ι =
      (zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m).map (ratCyclotomicZpExtension 2).val := by
  let K := ratCyclotomicZpExtension 2
  have hle_K : (realCyclotomicFieldTwoPow (m + 2)).map ι ≤ K := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ratCyclotomicZpExtension_iff]
    intro σ hσ
    rcases algHom_twoPowCyclotomic_apply_eq_of_ratChar_eq_one (m + 2) (by omega) ι hσ y with
      h | h
    · exact h
    · rw [(mem_realCyclotomicFieldTwoPow_iff (m + 2) y).mp hy] at h
      exact h
  let j : realCyclotomicFieldTwoPow (m + 2) →ₐ[ℚ] K :=
    (ι.comp (realCyclotomicFieldTwoPow (m + 2)).val).codRestrict K.toSubalgebra fun x ↦
      hle_K ⟨x.val, x.property, rfl⟩
  let E : IntermediateField ℚ K := j.fieldRange
  have _ : FiniteDimensional ℚ E := Module.Finite.equiv j.equivFieldRange.toLinearEquiv
  have hE_ne_top : E ≠ ⊤ := (finiteDimensional_iff_ne_top 2 ℚ K E).mp inferInstance
  rcases eq_top_or_existsUnique_eq_zpLayer 2 ℚ K E with htop | ⟨r, hr, _⟩
  · exact absurd htop hE_ne_top
  · have hdeg : (2 ^ m : ℕ) = 2 ^ r := by
      calc 2 ^ m = Module.finrank ℚ (realCyclotomicFieldTwoPow (m + 2)) := by
            rw [finrank_realCyclotomicFieldTwoPow (m + 2) (by omega)]; simp
        _ = Module.finrank ℚ E := j.equivFieldRange.toLinearEquiv.finrank_eq
        _ = Module.finrank ℚ (zpLayer 2 ℚ K r) := by rw [hr]
        _ = 2 ^ r := finrank_zpLayer 2 ℚ K r
    obtain rfl : m = r := Nat.pow_right_injective (by decide : 1 < 2) hdeg
    rw [← hr]
    ext z
    simp only [IntermediateField.mem_map, E, j, AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨ι x, hle_K ⟨x, hx, rfl⟩⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨⟨x, hx⟩, hwx⟩, rfl⟩
      exact ⟨x, hx, congrArg Subtype.val hwx⟩

/-- For every `m : ℕ`, `realCyclotomicFieldTwoPow (m + 2)` is $\mathbb{Q}$-isomorphic to
`zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m`. -/
theorem nonempty_realCyclotomicFieldTwoPow_algEquiv_zpLayer (m : ℕ) :
    Nonempty (realCyclotomicFieldTwoPow (m + 2) ≃ₐ[ℚ]
      zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m) := by
  let ι : CyclotomicField (2 ^ (m + 2)) ℚ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have hmap := realCyclotomicFieldTwoPow_map_eq_zpLayer m ι
  let j0 : realCyclotomicFieldTwoPow (m + 2) →ₐ[ℚ] AlgebraicClosure ℚ :=
    ι.comp (realCyclotomicFieldTwoPow (m + 2)).val
  have hj0_range : j0.fieldRange = (realCyclotomicFieldTwoPow (m + 2)).map ι := by
    ext z; simp [j0]
  let j1 : realCyclotomicFieldTwoPow (m + 2) ≃ₐ[ℚ]
      ↥((realCyclotomicFieldTwoPow (m + 2)).map ι) :=
    j0.equivFieldRange.trans (IntermediateField.equivOfEq hj0_range)
  let j2 : ↥((realCyclotomicFieldTwoPow (m + 2)).map ι) ≃ₐ[ℚ]
      ↥((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m).map (ratCyclotomicZpExtension 2).val) :=
    IntermediateField.equivOfEq hmap
  let f : zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m →ₐ[ℚ] AlgebraicClosure ℚ :=
    (ratCyclotomicZpExtension 2).val.comp (zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m).val
  have hf_range : f.fieldRange =
      (zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m).map (ratCyclotomicZpExtension 2).val := by
    ext z; simp [f]
  let j3 : zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m ≃ₐ[ℚ]
      ↥((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) m).map (ratCyclotomicZpExtension 2).val) :=
    f.equivFieldRange.trans (IntermediateField.equivOfEq hf_range)
  exact ⟨j1.trans (j2.trans j3.symm)⟩

/-- Layer `1` of `ratCyclotomicZpExtension 2` equals $\mathbb{Q}(\sqrt{2})$ inside
`AlgebraicClosure ℚ`. -/
theorem zpLayer_one_ratCyclotomic_eq_adjoin_sqrt_two :
    ∃ s : AlgebraicClosure ℚ, s ^ 2 = 2 ∧
      (zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map
        (ratCyclotomicZpExtension 2).val = ℚ⟮s⟯ := by
  let ι : CyclotomicField (2 ^ 3) ℚ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  obtain ⟨x, hx_eq, _⟩ := exists_realCyclotomicFieldTwoPow_three_eq_sqrt_two
  let s : AlgebraicClosure ℚ := ι (x : CyclotomicField (2 ^ 3) ℚ)
  have hx_sq : (x : CyclotomicField (2 ^ 3) ℚ) ^ 2 = 2 := by
    have hq := (twoPowZeta_pow_half 3 (by decide) : twoPowZeta 3 ^ (2 ^ (3 - 1)) = -1)
    have hz_ne : twoPowZeta 3 ≠ 0 := twoPowZeta_ne_zero 3
    have h4 : twoPowZeta 3 ^ 2 + (twoPowZeta 3)⁻¹ ^ 2 = 0 := by
      have h1 : (twoPowZeta 3 ^ 2) ^ 2 = -1 := by simpa [← pow_mul] using hq
      have h2 : twoPowZeta 3 ^ 2 * (twoPowZeta 3)⁻¹ ^ 2 = 1 := by field_simp [hz_ne]
      have h3 : (twoPowZeta 3 ^ 2 + (twoPowZeta 3)⁻¹ ^ 2) * (twoPowZeta 3 ^ 2) = 0 := by
        calc (twoPowZeta 3 ^ 2 + (twoPowZeta 3)⁻¹ ^ 2) * (twoPowZeta 3 ^ 2)
            = (twoPowZeta 3 ^ 2) ^ 2 + twoPowZeta 3 ^ 2 * (twoPowZeta 3)⁻¹ ^ 2 := by ring
          _ = -1 + 1 := by rw [h1, h2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 hz_ne)
    rw [hx_eq, add_sq, mul_assoc, mul_inv_cancel₀ hz_ne, mul_one]
    linear_combination h4
  have hs_sq : s ^ 2 = 2 := by
    change (ι (x : CyclotomicField (2 ^ 3) ℚ)) ^ 2 = 2
    rw [← map_pow, hx_sq, map_ofNat]
  have hs_mem : s ∈ (zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map
      (ratCyclotomicZpExtension 2).val := by
    rw [← realCyclotomicFieldTwoPow_map_eq_zpLayer 1 ι]
    exact ⟨x.val, x.property, rfl⟩
  have hle : ℚ⟮s⟯ ≤ (zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map
      (ratCyclotomicZpExtension 2).val := IntermediateField.adjoin_simple_le_iff.mpr hs_mem
  have hs_not_rat : s ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    rintro ⟨q, hq⟩
    change algebraMap ℚ (AlgebraicClosure ℚ) q = s at hq
    have hq2 : q ^ 2 = 2 := by
      apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      rw [map_pow, hq, hs_sq, map_ofNat]
    have hval1 : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by decide : 1 < 2)
    have hpad : padicValRat 2 (q ^ 2) = 2 * padicValRat 2 q := padicValRat.pow q
    rw [hq2, hval1] at hpad
    omega
  have hne_bot : (ℚ⟮s⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) ≠ ⊥ := fun h ↦
    hs_not_rat (h ▸ IntermediateField.mem_adjoin_simple_self ℚ s)
  have _ : FiniteDimensional ℚ ((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map
      (ratCyclotomicZpExtension 2).val) := by
    rw [← realCyclotomicFieldTwoPow_map_eq_zpLayer 1 ι]
    let e := (ι.comp (realCyclotomicFieldTwoPow 3).val).equivFieldRange
    have hr : (ι.comp (realCyclotomicFieldTwoPow 3).val).fieldRange =
        (realCyclotomicFieldTwoPow 3).map ι := by ext z; simp
    exact Module.Finite.equiv (e.trans (IntermediateField.equivOfEq hr)).toLinearEquiv
  have hfin_top : Module.finrank ℚ ((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map
      (ratCyclotomicZpExtension 2).val) = 2 := by
    rw [← realCyclotomicFieldTwoPow_map_eq_zpLayer 1 ι]
    have e := (ι.comp (realCyclotomicFieldTwoPow 3).val).equivFieldRange
    have hr : (ι.comp (realCyclotomicFieldTwoPow 3).val).fieldRange =
        (realCyclotomicFieldTwoPow 3).map ι := by ext z; simp
    rw [← hr, ← e.toLinearEquiv.finrank_eq, finrank_realCyclotomicFieldTwoPow 3 (by decide)]
    norm_num
  have hgt1 : 1 < Module.finrank ℚ (ℚ⟮s⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    by_contra hle1
    have hpos : 0 < Module.finrank ℚ (ℚ⟮s⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
      Module.finrank_pos
    exact hne_bot (IntermediateField.finrank_eq_one_iff.mp (by omega))
  let _ : Algebra ↥(ℚ⟮s⟯) ↥((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map
      (ratCyclotomicZpExtension 2).val) := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower ℚ ↥(ℚ⟮s⟯) ↥((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map
      (ratCyclotomicZpExtension 2).val) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional ℚ (ℚ⟮s⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    Module.Finite.left ℚ (ℚ⟮s⟯ : IntermediateField ℚ (AlgebraicClosure ℚ))
      ↥((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map (ratCyclotomicZpExtension 2).val)
  have _ : FiniteDimensional ↥(ℚ⟮s⟯) ↥((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map
      (ratCyclotomicZpExtension 2).val) := Module.Finite.of_restrictScalars_finite ℚ _ _
  have _ : Module.Free ↥(ℚ⟮s⟯) ↥((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map
      (ratCyclotomicZpExtension 2).val) := Module.Free.of_divisionRing _ _
  have hmul := Module.finrank_mul_finrank ℚ (ℚ⟮s⟯ : IntermediateField ℚ (AlgebraicClosure ℚ))
    ↥((zpLayer 2 ℚ (ratCyclotomicZpExtension 2) 1).map (ratCyclotomicZpExtension 2).val)
  rw [hfin_top] at hmul
  have hdvd : Module.finrank ℚ (ℚ⟮s⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) ∣ 2 :=
    ⟨_, hmul.symm⟩
  have hfin_s : Module.finrank ℚ (ℚ⟮s⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) = 2 := by
    have := Nat.le_of_dvd (by decide) hdvd; omega
  exact ⟨s, hs_sq, (IntermediateField.eq_of_le_of_finrank_eq hle
    (hfin_s.trans hfin_top.symm)).symm⟩

/-- A finite intermediate field `k₀` of `AlgebraicClosure ℚ` containing no element of square `2`
is linearly disjoint from `ratCyclotomicZpExtension 2` (`k₀ ⊓ ratCyclotomicZpExtension 2 = ⊥`). -/
theorem disjoint_ratCyclotomicZpExtension_of_no_sqrt_two
    (k₀ : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ k₀]
    (hno : ∀ s : k₀, (s : AlgebraicClosure ℚ) ^ 2 ≠ 2) :
    k₀ ⊓ ratCyclotomicZpExtension 2 = ⊥ := by
  let K := ratCyclotomicZpExtension 2
  let E : IntermediateField ℚ K := (k₀ ⊓ K).comap K.val
  have hE_map : E.map K.val = k₀ ⊓ K := by
    ext x
    simp only [IntermediateField.mem_map, IntermediateField.coe_val, IntermediateField.mem_inf, E]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨hy.1, hy.2⟩, fun ⟨hk, hK⟩ ↦ ⟨⟨x, hK⟩, ⟨hk, hK⟩, rfl⟩⟩
  let e_E : E ≃ₐ[ℚ] ↥(E.map K.val) := (K.val.comp E.val).equivFieldRange.trans
    (IntermediateField.equivOfEq (by ext x; simp))
  have _ : FiniteDimensional ℚ (E.map K.val) := by
    rw [hE_map]; exact Module.Finite.left ℚ (k₀ ⊓ K : IntermediateField ℚ _) k₀
  have _ : FiniteDimensional ℚ E := Module.Finite.equiv e_E.symm.toLinearEquiv
  have hE_ne_top : E ≠ ⊤ := (finiteDimensional_iff_ne_top 2 ℚ K E).mp inferInstance
  rcases eq_top_or_existsUnique_eq_zpLayer 2 ℚ K E with htop | ⟨m₀, hm₀, _⟩
  · exact absurd htop hE_ne_top
  · rcases Nat.eq_zero_or_pos m₀ with rfl | hm₀_pos
    · rw [zpLayer_zero] at hm₀
      rw [← hE_map, hm₀, IntermediateField.map_bot]
    · obtain ⟨s, hs_sq, hs_eq⟩ := zpLayer_one_ratCyclotomic_eq_adjoin_sqrt_two
      have h1_le : (zpLayer 2 ℚ K 1).map K.val ≤ E.map K.val := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x, ?_, rfl⟩
        rw [hm₀]
        exact (zpLayer_le_zpLayer_iff 2 ℚ K).mpr hm₀_pos hx
      have hs_mem : s ∈ k₀ ⊓ K := by
        rw [← hE_map]
        apply h1_le
        rw [hs_eq]
        exact IntermediateField.mem_adjoin_simple_self ℚ s
      exact absurd hs_sq (hno ⟨s, hs_mem.1⟩)

end RatCyclotomicLayers

/-! ### 2. Compositum of a finite extension and a $\mathbb{Z}_p$-extension -/

section CompositumZpExtension

private def galRestrictInfCompositumHom {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (k₀ K : IntermediateField k Ω) [Normal k K] :
    Gal(↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K)))/k₀) →* Gal(↥K/k) :=
  let L₀ := IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))
  let K_L₀ : IntermediateField k L₀ := K.comap (L₀.val.restrictScalars k)
  let eK : K_L₀ ≃ₐ[k] K :=
    { toFun := fun y ↦ ⟨y.val.val, y.property⟩
      invFun := fun y ↦ ⟨⟨y.val, (le_sup_right : K ≤ k₀ ⊔ K) y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : Normal k K_L₀ := Normal.of_algEquiv eK.symm
  let resScal : Gal(L₀/k₀) →* Gal(L₀/k) :=
    { toFun := AlgEquiv.restrictScalars k
      map_one' := by ext _; rfl
      map_mul' := fun _ _ ↦ by ext _; rfl }
  (eK.autCongr.toMonoidHom).comp ((AlgEquiv.restrictNormalHom K_L₀).comp resScal)

private lemma galRestrictInfCompositumHom_apply {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (k₀ K : IntermediateField k Ω) [Normal k K]
    (σ : Gal(↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K)))/k₀)) (x : K) :
    ((galRestrictInfCompositumHom k₀ K σ x : K) : Ω) =
      (σ ⟨x.val, (le_sup_right : K ≤ k₀ ⊔ K) x.property⟩ : Ω) := by
  let L₀ := IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))
  let K_L₀ : IntermediateField k L₀ := K.comap (L₀.val.restrictScalars k)
  let eK : K_L₀ ≃ₐ[k] K :=
    { toFun := fun y ↦ ⟨y.val.val, y.property⟩
      invFun := fun y ↦ ⟨⟨y.val, (le_sup_right : K ≤ k₀ ⊔ K) y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ : Normal k K_L₀ := Normal.of_algEquiv eK.symm
  have h1 := AlgEquiv.restrictNormal_commutes (σ.restrictScalars k) K_L₀ (eK.symm x)
  exact congrArg Subtype.val h1

private def fixedSubfieldOfL₀ {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (k₀ K : IntermediateField k Ω)
    (σ : Gal(↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K)))/k₀)) :
    IntermediateField k Ω :=
  let L₀ := IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))
  { carrier := { z : Ω | ∃ hz : z ∈ L₀, (σ ⟨z, hz⟩ : Ω) = z }
    mul_mem' := by
      rintro a b ⟨ha, hsa⟩ ⟨hb, hsb⟩
      refine ⟨L₀.mul_mem ha hb, ?_⟩
      change ((σ (⟨a, ha⟩ * ⟨b, hb⟩) : L₀) : Ω) = a * b
      rw [map_mul, L₀.coe_mul, hsa, hsb]
    add_mem' := by
      rintro a b ⟨ha, hsa⟩ ⟨hb, hsb⟩
      refine ⟨L₀.add_mem ha hb, ?_⟩
      change ((σ (⟨a, ha⟩ + ⟨b, hb⟩) : L₀) : Ω) = a + b
      rw [map_add, L₀.coe_add, hsa, hsb]
    zero_mem' := ⟨L₀.zero_mem, by change ((σ 0 : L₀) : Ω) = 0; simp⟩
    inv_mem' := by
      rintro a ⟨ha, hsa⟩
      refine ⟨L₀.inv_mem ha, ?_⟩
      change ((σ ⟨a, ha⟩⁻¹ : L₀) : Ω) = a⁻¹
      rw [map_inv₀, L₀.coe_inv, hsa]
    algebraMap_mem' := fun r ↦ by
      refine ⟨L₀.algebraMap_mem ⟨algebraMap k Ω r, k₀.algebraMap_mem r⟩, ?_⟩
      exact congrArg Subtype.val (σ.commutes ⟨algebraMap k Ω r, k₀.algebraMap_mem r⟩) }

private lemma le_fixedSubfieldOfL₀_left {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (k₀ K : IntermediateField k Ω)
    (σ : Gal(↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K)))/k₀)) :
    k₀ ≤ fixedSubfieldOfL₀ k₀ K σ := fun x hx ↦
  ⟨(le_sup_left : k₀ ≤ k₀ ⊔ K) hx,
    congrArg Subtype.val (σ.commutes ⟨x, hx⟩)⟩

private lemma galRestrictInfCompositumHom_injective {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] (k₀ K : IntermediateField k Ω) [Normal k K] :
    Function.Injective (galRestrictInfCompositumHom k₀ K) := by
  refine (injective_iff_map_eq_one (galRestrictInfCompositumHom k₀ K)).mpr fun σ hσ ↦ ?_
  have hsup_le : k₀ ⊔ K ≤ fixedSubfieldOfL₀ k₀ K σ := by
    refine sup_le (le_fixedSubfieldOfL₀_left k₀ K σ) fun x hx ↦
      ⟨(le_sup_right : K ≤ k₀ ⊔ K) hx, ?_⟩
    rw [← galRestrictInfCompositumHom_apply k₀ K σ ⟨x, hx⟩, hσ, AlgEquiv.one_apply]
  ext ⟨z, hz⟩
  exact (hsup_le hz).2

private lemma galRestrictInfCompositumHom_continuous {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] (k₀ K : IntermediateField k Ω) [Normal k K] :
    Continuous (galRestrictInfCompositumHom k₀ K) := by
  let L₀ := IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨E, hE_fin, hE_sub⟩ := hN
  let E_Ω : IntermediateField k Ω := E.map K.val
  have hfin_EΩ : FiniteDimensional k E_Ω := by
    have e := (K.val.comp E.val).equivFieldRange
    have hr : (K.val.comp E.val).fieldRange = E_Ω := by ext x; simp [E_Ω]
    rw [← hr]
    exact Module.Finite.equiv e.toLinearEquiv
  have _ : FiniteDimensional k₀
      ↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := E_Ω))) :=
    IntermediateField.finiteDimensional_extendScalars_sup_left k₀ E_Ω
  let E_L₀ : IntermediateField k₀ L₀ :=
    (IntermediateField.extendScalars (le_sup_left (a := k₀) (b := E_Ω))).comap L₀.val
  have _ : FiniteDimensional k₀ E_L₀ := by
    have hle_L₀ : E_Ω ≤ k₀ ⊔ K :=
      le_trans (by rintro _ ⟨x, _, rfl⟩; exact x.property) le_sup_right
    have hsup_le : k₀ ⊔ E_Ω ≤ k₀ ⊔ K := sup_le le_sup_left hle_L₀
    let e_E : E_L₀ ≃ₐ[k₀]
        ↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := E_Ω))) :=
      { toFun := fun y ↦ ⟨y.val.val, y.property⟩
        invFun := fun y ↦ ⟨⟨y.val, hsup_le y.property⟩, y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv e_E.symm.toLinearEquiv
  refine mem_nhds_iff.mpr ⟨E_L₀.fixingSubgroup, fun σ hσ ↦ hE_sub ?_,
    IntermediateField.fixingSubgroup_isOpen E_L₀, E_L₀.fixingSubgroup.one_mem⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro y hy
  apply Subtype.ext
  have hy_E : (⟨y.val, (le_sup_right : K ≤ k₀ ⊔ K) y.property⟩ : L₀) ∈ E_L₀ := by
    change (y.val : Ω) ∈ (k₀ ⊔ E_Ω : IntermediateField k Ω)
    exact (le_sup_right : E_Ω ≤ k₀ ⊔ E_Ω) ⟨y, hy, rfl⟩
  rw [galRestrictInfCompositumHom_apply]
  exact congrArg Subtype.val (hσ ⟨y.val, (le_sup_right : K ≤ k₀ ⊔ K) y.property⟩ hy_E)

private lemma galRestrictInfCompositumHom_range {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] [IsGalois k Ω] (k₀ K : IntermediateField k Ω) [Normal k K] :
    (galRestrictInfCompositumHom k₀ K).range =
      k₀.fixingSubgroup.map (AlgEquiv.restrictNormalHom K) := by
  let L₀ := IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))
  have _ : Normal k₀ L₀ := IntermediateField.normal_extendScalars_sup_left k₀ K
  have _ : IsGalois k₀ Ω := IsGalois.tower_top_of_isGalois k k₀ Ω
  ext ρ
  rw [MonoidHom.mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
    refine ⟨τ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff k₀ _).mpr fun x hx ↦ ?_,
      ?_⟩
    · exact τ.commutes ⟨x, hx⟩
    · ext x
      have hL := AlgEquiv.restrictNormal_commutes (τ.restrictScalars k) K x
      have hR := AlgEquiv.restrictNormal_commutes τ L₀
        (⟨x.val, (le_sup_right : K ≤ k₀ ⊔ K) x.property⟩ : L₀)
      rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal (K := k) (L := K)] at hL
      rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal (K := k₀) (L := L₀)] at hR
      change ((AlgEquiv.restrictNormalHom K (τ.restrictScalars k) x : K) : Ω) =
        ((galRestrictInfCompositumHom k₀ K σ x : K) : Ω)
      rw [galRestrictInfCompositumHom_apply, ← hτ]
      exact hL.trans hR.symm
  · rintro ⟨τ, hτ, rfl⟩
    let τ₀ : Gal(Ω/k₀) := AlgEquiv.ofCommutes τ.toRingEquiv fun x ↦
      (IntermediateField.mem_fixingSubgroup_iff k₀ τ).mp hτ x.val x.property
    refine ⟨AlgEquiv.restrictNormalHom L₀ τ₀, ?_⟩
    ext x
    have hL := AlgEquiv.restrictNormal_commutes τ₀ L₀
      (⟨x.val, (le_sup_right : K ≤ k₀ ⊔ K) x.property⟩ : L₀)
    have hR := AlgEquiv.restrictNormal_commutes τ K x
    rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal (K := k₀) (L := L₀)] at hL
    rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal (K := k) (L := K)] at hR
    change ((galRestrictInfCompositumHom k₀ K (AlgEquiv.restrictNormalHom L₀ τ₀) x : K) : Ω) =
      ((AlgEquiv.restrictNormalHom K τ x : K) : Ω)
    rw [galRestrictInfCompositumHom_apply]
    exact hL.trans hR.symm

private noncomputable def padicIntLevelEquiv (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    Multiplicative ℤ_[p] ≃ₜ* (padicIntLevel p m).toSubgroup :=
  let mulP : Multiplicative ℤ_[p] →* (padicIntLevel p m).toSubgroup :=
    { toFun := fun z ↦ ⟨Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * z.toAdd),
        (mem_padicIntLevel_iff p m).mpr ⟨z.toAdd, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by
        change Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * (a.toAdd + b.toAdd)) =
          Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * a.toAdd) *
            Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * b.toAdd)
        rw [← ofAdd_add, mul_add]) }
  have hcont : Continuous mulP := Continuous.subtype_mk
    (continuous_ofAdd.comp
      ((continuous_const.mul continuous_id).comp continuous_toAdd)) _
  have hbij : Function.Bijective mulP := by
    have hp0 : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    refine ⟨fun a b h ↦ Multiplicative.toAdd.injective (mul_left_cancel₀ hp0 ?_),
        fun ⟨x, hx⟩ ↦ ?_⟩
    · exact congrArg (fun u : (padicIntLevel p m).toSubgroup ↦ (u.val : Multiplicative ℤ_[p]).toAdd)
        h
    · obtain ⟨y, hy⟩ := (mem_padicIntLevel_iff p m).mp hx
      refine ⟨Multiplicative.ofAdd y, Subtype.ext (Multiplicative.toAdd.injective ?_)⟩
      change (p : ℤ_[p]) ^ m * y = x.toAdd
      exact hy.symm
  let eqv := MulEquiv.ofBijective mulP hbij
  { __ := eqv
    __ := Continuous.homeoOfEquivCompactToT2 (f := eqv.toEquiv) hcont }

private theorem compositum_galois_equiv_exists {p : ℕ} [hp : Fact p.Prime] {k Ω : Type*}
    [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (k₀ K : IntermediateField k Ω) [FiniteDimensional k k₀] [IsZpExtension p k K] :
    ∃ m₀ : ℕ, k₀ ⊓ K = (zpLayer p k K m₀).map K.val ∧
      ∃ (Φ : Gal(↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K)))/k₀) ≃ₜ*
          Multiplicative ℤ_[p])
        (κ : Gal(↥K/k) ≃ₜ* Multiplicative ℤ_[p]),
        ∀ σ, (p : ℤ_[p]) ^ m₀ * (Φ σ).toAdd =
          (κ (galRestrictInfCompositumHom k₀ K σ)).toAdd := by
  let L₀ := IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))
  have _ : IsGalois k₀ L₀ := IntermediateField.isGalois_extendScalars_sup_left k₀ K
  let res := galRestrictInfCompositumHom k₀ K
  have hres_inj := galRestrictInfCompositumHom_injective k₀ K
  have hres_cont := galRestrictInfCompositumHom_continuous k₀ K
  have _ : Algebra.IsIntegral k K := Algebra.IsAlgebraic.isIntegral
  have _ : T2Space Gal(↥K/k) := krullTopology_t2
  have _ : CompactSpace Gal(L₀/k₀) := inferInstance
  have hclosed_range : IsClosed (res.range : Set Gal(↥K/k)) :=
    (isCompact_range hres_cont).isClosed
  let κ : Gal(↥K/k) ≃ₜ* Multiplicative ℤ_[p] :=
    (IsZpExtension.nonempty_galoisEquiv (p := p) (K := k) (L := K)).some
  let H : ClosedSubgroup (Multiplicative ℤ_[p]) :=
    ⟨res.range.map κ.toMulEquiv.toMonoidHom, by
      change IsClosed (κ.toHomeomorph '' (res.range : Set Gal(↥K/k)))
      exact κ.toHomeomorph.isClosed_image.mpr hclosed_range⟩
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    have hrange_bot : res.range = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro y hy
      have hyH : κ y ∈ H := ⟨y, hy, rfl⟩
      rw [hbot, ClosedSubgroup.mem_bot] at hyH
      exact κ.injective (hyH.trans (map_one κ).symm)
    have hsub : Subsingleton Gal(L₀/k₀) := ⟨fun a b ↦ hres_inj <| by
      have ha : res a ∈ res.range := ⟨a, rfl⟩
      have hb : res b ∈ res.range := ⟨b, rfl⟩
      rw [hrange_bot, Subgroup.mem_bot] at ha hb
      exact ha.trans hb.symm⟩
    have hbot_L₀ : (⊥ : IntermediateField k₀ L₀) = ⊤ := by
      have hfix : (⊤ : Subgroup Gal(L₀/k₀)) = ⊥ := by ext x; simp [Subsingleton.elim x 1]
      calc (⊥ : IntermediateField k₀ L₀)
          = IntermediateField.fixedField (⊤ : Subgroup Gal(L₀/k₀)) := by
              rw [← IntermediateField.fixingSubgroup_bot]
              exact (InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField k₀ L₀)).symm
        _ = IntermediateField.fixedField (⊥ : Subgroup Gal(L₀/k₀)) := by rw [hfix]
        _ = (⊤ : IntermediateField k₀ L₀) := by
              rw [← IntermediateField.fixingSubgroup_top]
              exact InfiniteGalois.fixedField_fixingSubgroup (⊤ : IntermediateField k₀ L₀)
    have hK_le : K ≤ k₀ := fun x hx ↦ by
      have hmem : (⟨x, (le_sup_right : K ≤ k₀ ⊔ K) hx⟩ : L₀) ∈
          (⊥ : IntermediateField k₀ L₀) := by
        rw [hbot_L₀]; trivial
      obtain ⟨y, hy⟩ := hmem
      have hval : (y : Ω) = x := congrArg Subtype.val hy
      exact hval ▸ y.property
    have _ : FiniteDimensional k K := Module.Finite.of_injective
      (IntermediateField.inclusion hK_le).toLinearMap (RingHom.injective _)
    exact not_finiteDimensional_of_isZpExtension p k K inferInstance
  rcases closedSubgroup_padicInt_eq_bot_or_existsUnique p H with hbot | ⟨m₀, hm₀, _⟩
  · exact absurd hbot hH_ne_bot
  · have hrange_eq : res.range = (zpGaloisLevel p k K m₀).toSubgroup := by
      ext σ
      change σ ∈ res.range ↔ σ ∈ zpGaloisLevel p k K m₀
      rw [mem_zpGaloisLevel_iff_of_equiv p k K κ, ← mem_padicIntClosedLevel_iff,
        ← hm₀]
      exact ⟨fun h ↦ ⟨σ, h, rfl⟩, fun ⟨τ, hτ, hτσ⟩ ↦ κ.injective hτσ ▸ hτ⟩
    have hinf_eq : k₀ ⊓ K = (zpLayer p k K m₀).map K.val := by
      have hres_inf := InfiniteGalois.restrict_fixedField k₀.fixingSubgroup K
      rw [InfiniteGalois.fixedField_fixingSubgroup k₀, ← galRestrictInfCompositumHom_range k₀ K,
        hrange_eq, ← zpLayer_def p k K m₀] at hres_inf
      exact hres_inf.trans (by
        ext z
        simp only [IntermediateField.mem_map, IntermediateField.coe_val]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩)
    let e_range : Gal(L₀/k₀) ≃ₜ* res.range :=
      let mulEq : Gal(L₀/k₀) ≃* res.range :=
        MulEquiv.ofBijective (res.codRestrict res.range fun σ ↦ ⟨σ, rfl⟩)
          ⟨fun _ _ h ↦ hres_inj (congrArg Subtype.val h), fun ⟨_, σ, rfl⟩ ↦ ⟨σ, rfl⟩⟩
      let _ : CompactSpace Gal(L₀/k₀) := inferInstance
      { __ := mulEq
        __ := Continuous.homeoOfEquivCompactToT2 (f := mulEq.toEquiv)
          (Continuous.subtype_mk hres_cont _) }
    let e_lvl : res.range ≃ₜ* (padicIntLevel p m₀).toSubgroup :=
      let mulEq : res.range ≃* (padicIntLevel p m₀).toSubgroup :=
        { toFun := fun σ ↦ ⟨κ σ.val, by
            rw [← padicIntClosedLevel_toSubgroup p m₀, ← hm₀]
            exact ⟨σ.val, σ.property, rfl⟩⟩
          invFun := fun z ↦ ⟨κ.symm z.val, by
            have hmem : κ.symm z.val ∈ zpGaloisLevel p k K m₀ := by
              rw [mem_zpGaloisLevel_iff_of_equiv p k K κ, κ.apply_symm_apply]
              exact (mem_padicIntLevel_iff p m₀).mp z.property
            exact hrange_eq.symm ▸ hmem⟩
          left_inv := fun _ ↦ Subtype.ext (κ.symm_apply_apply _)
          right_inv := fun _ ↦ Subtype.ext (κ.apply_symm_apply _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul κ _ _) }
      let _ : CompactSpace res.range := isCompact_iff_compactSpace.mp (isCompact_range hres_cont)
      { __ := mulEq
        __ := Continuous.homeoOfEquivCompactToT2 (f := mulEq.toEquiv)
          (Continuous.subtype_mk (κ.continuous.comp continuous_subtypeVal) fun x ↦ by
            rw [← padicIntClosedLevel_toSubgroup p m₀, ← hm₀]
            exact ⟨x.val, x.property, rfl⟩) }
    let Φ : Gal(L₀/k₀) ≃ₜ* Multiplicative ℤ_[p] :=
      e_range.trans (e_lvl.trans (padicIntLevelEquiv p m₀).symm)
    refine ⟨m₀, hinf_eq, Φ, κ, fun σ ↦ ?_⟩
    have h1 : padicIntLevelEquiv p m₀ (Φ σ) = e_lvl (e_range σ) := by
      simp [Φ]
    exact congrArg (fun u : (padicIntLevel p m₀).toSubgroup ↦
      (u.val : Multiplicative ℤ_[p]).toAdd) h1

/-- The compositum `(k₀ ⊔ K) / k₀` of a finite extension `k₀ / k` and a $\mathbb{Z}_p$-extension
`K / k` inside a Galois extension `Ω / k` is a $\mathbb{Z}_p$-extension. -/
theorem isZpExtension_extendScalars_sup_left {p : ℕ} [Fact p.Prime] {k Ω : Type*}
    [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (k₀ K : IntermediateField k Ω) [FiniteDimensional k k₀] [IsZpExtension p k K] :
    IsZpExtension p k₀ ↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))) :=
  { toIsGalois := IntermediateField.isGalois_extendScalars_sup_left k₀ K
    nonempty_galoisEquiv := by
      obtain ⟨_, _, Φ, _⟩ := compositum_galois_equiv_exists (p := p) k₀ K
      exact ⟨Φ⟩ }

/-- The compositum `k₀ ⊔ K` viewed as an algebra over `k₀` via `IntermediateField.inclusion` is a
$\mathbb{Z}_p$-extension of `k₀`. -/
theorem isZpExtension_sup_left {p : ℕ} [Fact p.Prime] {k Ω : Type*}
    [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (k₀ K : IntermediateField k Ω) [FiniteDimensional k k₀] [IsZpExtension p k K] :
    let _ : Algebra k₀ ↥(k₀ ⊔ K) := (IntermediateField.inclusion le_sup_left).toAlgebra
    IsZpExtension p k₀ ↥(k₀ ⊔ K) := by
  let _ : Algebra k₀ ↥(k₀ ⊔ K) := (IntermediateField.inclusion le_sup_left).toAlgebra
  have _ : IsZpExtension p k₀
      ↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))) :=
    isZpExtension_extendScalars_sup_left k₀ K
  let e : ↥(IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))) ≃ₐ[k₀] ↥(k₀ ⊔ K) :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact IsZpExtension.of_algEquiv e

/-- Identification of the `r`-th layer of the compositum $\mathbb{Z}_p$-extension `(k₀ ⊔ K) / k₀`:
if `k₀ ⊓ K` is the `m₀`-th layer of `K / k`, then the `r`-th layer of `(k₀ ⊔ K) / k₀` equals
`k₀ ⊔ K_{m₀ + r}` inside `Ω`. -/
theorem zpLayer_extendScalars_sup_left_eq {p : ℕ} [Fact p.Prime] {k Ω : Type*}
    [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (k₀ K : IntermediateField k Ω) [FiniteDimensional k k₀] [IsZpExtension p k K]
    {m₀ : ℕ} (hm₀ : k₀ ⊓ K = (zpLayer p k K m₀).map K.val) (r : ℕ) :
    let L₀ := IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))
    have _ : IsZpExtension p k₀ L₀ := isZpExtension_extendScalars_sup_left k₀ K
    ((zpLayer p k₀ L₀ r).map L₀.val).restrictScalars k =
      k₀ ⊔ (zpLayer p k K (m₀ + r)).map K.val := by
  intro L₀ hzp
  obtain ⟨m₁, hm₁, Φ, κ, hΦ_apply⟩ := compositum_galois_equiv_exists (p := p) k₀ K
  have hdeg : p ^ m₀ = p ^ m₁ := by
    have e₀ := (K.val.comp (zpLayer p k K m₀).val).equivFieldRange
    have r₀ : (K.val.comp (zpLayer p k K m₀).val).fieldRange =
        (zpLayer p k K m₀).map K.val := by ext z; simp
    have e₁ := (K.val.comp (zpLayer p k K m₁).val).equivFieldRange
    have r₁ : (K.val.comp (zpLayer p k K m₁).val).fieldRange =
        (zpLayer p k K m₁).map K.val := by ext z; simp
    rw [← finrank_zpLayer p k K m₀,
      (e₀.trans (IntermediateField.equivOfEq r₀)).toLinearEquiv.finrank_eq,
      ← finrank_zpLayer p k K m₁,
      (e₁.trans (IntermediateField.equivOfEq r₁)).toLinearEquiv.finrank_eq,
      ← hm₀, ← hm₁]
  obtain rfl : m₀ = m₁ :=
    Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt hdeg
  let Er : IntermediateField k₀ L₀ :=
    (IntermediateField.extendScalars
      (le_sup_left (a := k₀) (b := (zpLayer p k K (m₀ + r)).map K.val))).comap L₀.val
  let res := galRestrictInfCompositumHom k₀ K
  have hfix_layer : (zpLayer p k₀ L₀ r).fixingSubgroup = Er.fixingSubgroup := by
    ext σ
    rw [fixingSubgroup_zpLayer]
    change σ ∈ zpGaloisLevel p k₀ L₀ r ↔ σ ∈ Er.fixingSubgroup
    rw [mem_zpGaloisLevel_iff_of_equiv p k₀ L₀ Φ, IntermediateField.mem_fixingSubgroup_iff]
    have hp0 : (p : ℤ_[p]) ^ m₀ ≠ 0 :=
      pow_ne_zero m₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hdiv : (p : ℤ_[p]) ^ r ∣ (Φ σ).toAdd ↔
        (p : ℤ_[p]) ^ (m₀ + r) ∣ (κ (res σ)).toAdd := by
      rw [← hΦ_apply σ, pow_add]
      constructor
      · rintro ⟨c, hc⟩; exact ⟨c, by rw [hc]; ring⟩
      · rintro ⟨c, hc⟩
        refine ⟨c, mul_left_cancel₀ hp0 ?_⟩
        linear_combination hc
    have hlayer_mem : (p : ℤ_[p]) ^ (m₀ + r) ∣ (κ (res σ)).toAdd ↔
        res σ ∈ zpGaloisLevel p k K (m₀ + r) := by
      rw [← mem_zpGaloisLevel_iff_of_equiv p k K κ]
    rw [hdiv, hlayer_mem]
    change res σ ∈ (zpGaloisLevel p k K (m₀ + r)).toSubgroup ↔ ∀ x ∈ Er, σ x = x
    rw [← fixingSubgroup_zpLayer p k K (m₀ + r), IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      have hF : k₀ ⊔ (zpLayer p k K (m₀ + r)).map K.val ≤ fixedSubfieldOfL₀ k₀ K σ := by
        refine sup_le (le_fixedSubfieldOfL₀_left k₀ K σ) ?_
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨(le_sup_right : K ≤ k₀ ⊔ K) w.property, ?_⟩
        change (σ ⟨w.val, (le_sup_right : K ≤ k₀ ⊔ K) w.property⟩ : Ω) = (w : Ω)
        rw [← galRestrictInfCompositumHom_apply k₀ K σ w]
        exact congrArg (fun g : K ↦ (g : Ω)) (h w hw)
      exact Subtype.ext (hF hy).2
    · intro h y hy
      apply Subtype.ext
      rw [galRestrictInfCompositumHom_apply]
      have hy_Er : (⟨y.val, (le_sup_right : K ≤ k₀ ⊔ K) y.property⟩ : L₀) ∈ Er := by
        change (y.val : Ω) ∈ (k₀ ⊔ (zpLayer p k K (m₀ + r)).map K.val : IntermediateField k Ω)
        exact (le_sup_right :
          (zpLayer p k K (m₀ + r)).map K.val ≤ k₀ ⊔ (zpLayer p k K (m₀ + r)).map K.val)
          ⟨y, hy, rfl⟩
      exact congrArg Subtype.val (h ⟨y.val, (le_sup_right : K ≤ k₀ ⊔ K) y.property⟩ hy_Er)
  have hlayer_eq : zpLayer p k₀ L₀ r = Er := by
    have hff := congrArg IntermediateField.fixedField hfix_layer
    rwa [InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup] at hff
  ext z
  simp only [IntermediateField.mem_restrictScalars, IntermediateField.mem_map,
    IntermediateField.coe_val]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hlayer_eq] at hw
    exact hw
  · intro hz
    have hle_K : (zpLayer p k K (m₀ + r)).map K.val ≤ K := by rintro _ ⟨w, _, rfl⟩; exact w.property
    have hz_L₀ : z ∈ L₀ :=
      (sup_le le_sup_left (hle_K.trans le_sup_right) :
        k₀ ⊔ (zpLayer p k K (m₀ + r)).map K.val ≤ k₀ ⊔ K) hz
    refine ⟨⟨z, hz_L₀⟩, ?_, rfl⟩
    rw [hlayer_eq]
    exact hz

/-- When `k₀ ⊓ K = ⊥`, the `r`-th layer of `(k₀ ⊔ K) / k₀` is `k₀ ⊔ K_r`. -/
theorem zpLayer_extendScalars_sup_left_eq_of_disjoint {p : ℕ} [Fact p.Prime] {k Ω : Type*}
    [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (k₀ K : IntermediateField k Ω) [FiniteDimensional k k₀] [IsZpExtension p k K]
    (hdisj : k₀ ⊓ K = ⊥) (r : ℕ) :
    let L₀ := IntermediateField.extendScalars (le_sup_left (a := k₀) (b := K))
    have _ : IsZpExtension p k₀ L₀ := isZpExtension_extendScalars_sup_left k₀ K
    ((zpLayer p k₀ L₀ r).map L₀.val).restrictScalars k =
      k₀ ⊔ (zpLayer p k K r).map K.val := by
  have hm₀ : k₀ ⊓ K = (zpLayer p k K 0).map K.val := by
    rw [zpLayer_zero, IntermediateField.map_bot, hdisj]
  simpa using zpLayer_extendScalars_sup_left_eq k₀ K hm₀ r

end CompositumZpExtension

/-! ### 3. Ramification and 2-rank stabilization along cyclotomic $\mathbb{Z}_2$-towers -/

section CyclotomicTwoTower

private theorem isUnramifiedAt_of_algHom_tower {k₀ E S : Type*} [Field k₀] [Field E] [Field S]
    [NumberField k₀] [NumberField E] [NumberField S] [Algebra k₀ E] [Algebra k₀ S]
    [IsGalois k₀ E] [IsGalois k₀ S] (fES : E →ₐ[k₀] S) (v : HeightOneSpectrum (𝓞 k₀))
    (Q : Ideal (𝓞 E)) [hQ : Q.IsPrime] [Q.LiesOver v.asIdeal]
    (hunr : ∀ (P : Ideal (𝓞 S)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 k₀) P) :
    Algebra.IsUnramifiedAt (𝓞 k₀) Q := by
  let _ : Algebra E S := fES.toRingHom.toAlgebra
  have _ : IsScalarTower k₀ E S := IsScalarTower.of_algebraMap_eq fun c ↦ (fES.commutes c).symm
  have _ : Q.IsMaximal :=
    HeightOneSpectrum.isMaximal ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  obtain ⟨P_S, hP_S_prime, hP_S_over⟩ := (inferInstance : Nonempty (Q.primesOver (𝓞 S)))
  have _ : P_S.LiesOver v.asIdeal := Ideal.LiesOver.trans P_S Q v.asIdeal
  have hunr_S : Algebra.IsUnramifiedAt (𝓞 k₀) P_S := hunr P_S
  have _ : P_S.IsMaximal :=
    HeightOneSpectrum.isMaximal ⟨P_S, hP_S_prime,
      Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P_S⟩
  have hin_S : P_S.inertia Gal(S/k₀) = ⊥ :=
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(S/k₀)) P_S).mp hunr_S
  have hram_S : P_S.ramificationIdx (𝓞 k₀) = 1 := by
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 k₀) Gal(S/k₀) P_S, hin_S, Subgroup.card_bot]
  have htower := Ideal.ramificationIdx_tower (R := 𝓞 k₀) (S := 𝓞 E) (T := 𝓞 S) Q P_S
  rw [hram_S] at htower
  have hram_Q : Q.ramificationIdx (𝓞 k₀) = 1 := (mul_eq_one.mp htower.symm).1
  have hin_Q : Q.inertia Gal(E/k₀) = ⊥ :=
    Subgroup.card_eq_one.mp
      ((Ideal.card_inertia_eq_ramificationIdx (𝓞 k₀) Gal(E/k₀) Q).trans hram_Q)
  exact (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(E/k₀)) Q).mpr hin_Q

private theorem ramificationIdx_dvd_rat_of_algHom {C E : Type*} [Field C] [Field E]
    [NumberField C] [NumberField E] (jE : C →ₐ[ℚ] E)
    (Q : Ideal (𝓞 E)) [hQ : Q.IsPrime] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    (_hC : ∀ (P : Ideal (𝓞 C)) [P.IsPrime] [P.LiesOver (Ideal.span {(2 : ℤ)})],
      ∃ d : ℕ, P.ramificationIdx ℤ = d ∧ 0 < d) :
    ∃ (P : Ideal (𝓞 C)) (_ : P.IsPrime) (_ : P.LiesOver (Ideal.span {(2 : ℤ)})),
      P.ramificationIdx ℤ ∣ Q.ramificationIdx ℤ := by
  let _ : Algebra C E := jE.toRingHom.toAlgebra
  have _ : IsScalarTower ℤ (𝓞 C) (𝓞 E) := IsScalarTower.of_algebraMap_eq fun z ↦ by
    simp only [eq_intCast, map_intCast]
  have _ : Algebra.IsIntegral ℤ (𝓞 C) := inferInstance
  let P : Ideal (𝓞 C) := Q.under (𝓞 C)
  have _ : P.IsPrime := hQ.comap _
  have _ : Q.LiesOver P := ⟨rfl⟩
  have hQ2 : Ideal.span {(2 : ℤ)} = Q.under ℤ := Ideal.LiesOver.over
  have _ : P.LiesOver (Ideal.span {(2 : ℤ)}) := ⟨hQ2.trans (by
    rw [Ideal.under_def, Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq])⟩
  have htower := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 C) (T := 𝓞 E) P Q
  exact ⟨P, inferInstance, inferInstance, htower ▸ dvd_mul_right _ _⟩

/-- Every prime of `k₀` not lying over `2` is unramified at every layer of the cyclotomic
$\mathbb{Z}_2$-tower `k₀ ⊔ ratCyclotomicZpExtension 2`. -/
theorem isUnramifiedAt_zpLayer_cyclotomicTwoTower_of_not_two
    (k₀ : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k₀]
    (r : ℕ) (v : HeightOneSpectrum (𝓞 k₀))
    (hv2 : ¬ v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})) :
    let L₀ := IntermediateField.extendScalars
      (le_sup_left (a := k₀) (b := ratCyclotomicZpExtension 2))
    have _ : IsZpExtension 2 k₀ L₀ :=
      isZpExtension_extendScalars_sup_left k₀ (ratCyclotomicZpExtension 2)
    ∀ (Q : Ideal (𝓞 (zpLayer 2 k₀ L₀ r))) [Q.IsPrime],
      Q.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 k₀) Q := by
  intro L₀ hzp Q hQ hQv
  let E := zpLayer 2 k₀ L₀ r
  have _ : FiniteDimensional k₀ E := finiteDimensional_zpLayer 2 k₀ L₀ r
  have _ : FiniteDimensional ℚ k₀ := inferInstance
  have _ : FiniteDimensional ℚ E := Module.Finite.trans k₀ E
  have _ : NumberField E := ⟨⟩
  have _ : IsGalois k₀ E := isGalois_zpLayer 2 k₀ L₀ r
  obtain ⟨m₀, hm₀, Φ, κ, hΦ_apply⟩ := compositum_galois_equiv_exists (p := 2) k₀
    (ratCyclotomicZpExtension 2)
  have hlayer := zpLayer_extendScalars_sup_left_eq k₀ (ratCyclotomicZpExtension 2) hm₀ r
  let n := m₀ + r + 2
  let ι : CyclotomicField (2 ^ n) ℚ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let ζ := ι (twoPowZeta n)
  have hζ_prim : IsPrimitiveRoot ζ (2 ^ n) :=
    (twoPowZeta_spec n).map_of_injective ι.injective
  let S : IntermediateField k₀ (AlgebraicClosure ℚ) := k₀⟮ζ⟯
  have _ : Algebra.IsIntegral k₀ (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isIntegral
  have _ : FiniteDimensional k₀ S :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have _ : FiniteDimensional ℚ S := Module.Finite.trans k₀ S
  have _ : NumberField S := ⟨⟩
  have _ : IsCyclotomicExtension {2 ^ n} k₀ S :=
    hζ_prim.intermediateField_adjoin_isCyclotomicExtension k₀
  have _ : IsGalois k₀ S := IsCyclotomicExtension.isGalois {2 ^ n} k₀ S
  have hι_range_le : ι.fieldRange ≤ S.restrictScalars ℚ := by
    rintro y ⟨x, rfl⟩
    have hx_top : x ∈ (⊤ : Subalgebra ℚ (CyclotomicField (2 ^ n) ℚ)) := trivial
    rw [← IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := 2 ^ n)
      (A := ℚ) (B := CyclotomicField (2 ^ n) ℚ) (twoPowZeta_spec n)] at hx_top
    change ι x ∈ S
    have hmem : ∀ z ∈ Algebra.adjoin ℚ ({twoPowZeta n} : Set (CyclotomicField (2 ^ n) ℚ)),
        ι z ∈ S := fun z hz ↦ by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact IntermediateField.subset_adjoin _ _ rfl
      · intro q; rw [AlgHom.commutes]; exact S.algebraMap_mem (algebraMap ℚ k₀ q)
      · intro a b _ _ ha hb; rw [map_add]; exact S.add_mem ha hb
      · intro a b _ _ ha hb; rw [map_mul]; exact S.mul_mem ha hb
    exact hmem x hx_top
  have hE_le_S : E.map L₀.val ≤ S := by
    intro z hz
    have hz' : z ∈ ((E.map L₀.val).restrictScalars ℚ) := hz
    rw [hlayer, ← realCyclotomicFieldTwoPow_map_eq_zpLayer (m₀ + r) ι] at hz'
    have hle_S : k₀ ⊔ (realCyclotomicFieldTwoPow n).map ι ≤ S.restrictScalars ℚ := by
      refine sup_le (fun w hw ↦ S.algebraMap_mem ⟨w, hw⟩) ?_
      rintro _ ⟨w, _, rfl⟩
      exact hι_range_le ⟨w, rfl⟩
    exact hle_S hz'
  let fES : E →ₐ[k₀] S :=
    { toFun := fun x ↦ ⟨x.val.val, hE_le_S ⟨x, x.property, rfl⟩⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  have h2n_not : ((2 ^ n : ℕ) : 𝓞 k₀) ∉ v.asIdeal := by
    intro hmem
    have hmem_Z : ((2 ^ n : ℕ) : ℤ) ∈ v.asIdeal.under ℤ := by
      simpa [Ideal.mem_comap] using hmem
    let p := rationalPrimeBelow v
    have hp : p.Prime := prime_rationalPrimeBelow v
    have hv_eq : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := under_eq_span_rationalPrimeBelow v
    rw [hv_eq, Ideal.mem_span_singleton] at hmem_Z
    have hdvd : p ∣ 2 ^ n := Int.natCast_dvd_natCast.mp hmem_Z
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
    exact hv2 ⟨(hv_eq.trans (by simp [hp2])).symm⟩
  exact isUnramifiedAt_of_algHom_tower fES v Q fun P _ _ ↦
    IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem S (2 ^ n) h2n_not P

/-- If `k₀` contains a square root of `-1` and no element of square `2`, then for any
$\mathbb{Q}$-embedding `ι : CyclotomicField (2 ^ (r + 2)) ℚ →ₐ[ℚ] AlgebraicClosure ℚ`, the
`r`-th layer of `k₀ ⊔ ratCyclotomicZpExtension 2` maps onto `k₀⟮ι (twoPowZeta (r + 2))⟯`. -/
theorem adjoin_zeta_map_eq_zpLayer_cyclotomicTwoTower
    (k₀ : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ k₀]
    (hi : ∃ i₀ : k₀, (i₀ : AlgebraicClosure ℚ) ^ 2 = -1)
    (hno : ∀ s : k₀, (s : AlgebraicClosure ℚ) ^ 2 ≠ 2)
    (r : ℕ) (ι : CyclotomicField (2 ^ (r + 2)) ℚ →ₐ[ℚ] AlgebraicClosure ℚ) :
    let L₀ := IntermediateField.extendScalars
      (le_sup_left (a := k₀) (b := ratCyclotomicZpExtension 2))
    have _ : IsZpExtension 2 k₀ L₀ :=
      isZpExtension_extendScalars_sup_left k₀ (ratCyclotomicZpExtension 2)
    (zpLayer 2 k₀ L₀ r).map L₀.val = k₀⟮ι (twoPowZeta (r + 2))⟯ := by
  intro L₀ hzp
  have hdisj : k₀ ⊓ ratCyclotomicZpExtension 2 = ⊥ :=
    disjoint_ratCyclotomicZpExtension_of_no_sqrt_two k₀ hno
  have hlayer := zpLayer_extendScalars_sup_left_eq_of_disjoint (p := 2) k₀
    (ratCyclotomicZpExtension 2) hdisj r
  rw [← realCyclotomicFieldTwoPow_map_eq_zpLayer r ι] at hlayer
  apply IntermediateField.restrictScalars_injective ℚ
  rw [hlayer]
  let n := r + 2
  let ζ := twoPowZeta n
  let z : CyclotomicField (2 ^ n) ℚ := ζ ^ (2 ^ r)
  have hz_sq : z ^ 2 = -1 := by
    have hq : ζ ^ (2 ^ (n - 1)) = -1 := twoPowZeta_pow_half n (by omega)
    simpa [z, ← pow_mul, show 2 ^ r * 2 = 2 ^ (n - 1) by simp [n, pow_succ]] using hq
  have hz_conj : twoPowComplexConj n z = -z := by
    change twoPowComplexConj n (ζ ^ (2 ^ r)) = -(ζ ^ (2 ^ r))
    rw [map_pow, twoPowComplexConj_zeta]
    have hmul : z * z = -1 := by simpa [sq] using hz_sq
    calc (twoPowZeta n)⁻¹ ^ (2 ^ r) = (twoPowZeta n ^ (2 ^ r))⁻¹ := inv_pow (twoPowZeta n) (2 ^ r)
      _ = z⁻¹ := rfl
      _ = -z := inv_eq_of_mul_eq_one_right (by rw [mul_neg, hmul, neg_neg])
  have hz_ne0 : z ≠ 0 := fun h ↦ by norm_num [h] at hz_sq
  have hiz_mem : ι z ∈ k₀ := by
    obtain ⟨i₀, hi₀⟩ := hi
    have hsq : (ι z) ^ 2 = (i₀ : AlgebraicClosure ℚ) ^ 2 := by
      rw [← map_pow, hz_sq, hi₀]; simp
    rcases mul_eq_zero.mp (by linear_combination hsq : (ι z - i₀) * (ι z + i₀) = 0) with h | h
    · rw [sub_eq_zero.mp h]; exact i₀.property
    · rw [eq_neg_of_add_eq_zero_left h]; exact k₀.neg_mem i₀.property
  refine le_antisymm ?_ ?_
  · refine sup_le (fun w hw ↦ (k₀⟮ι ζ⟯).algebraMap_mem ⟨w, hw⟩) ?_
    rintro _ ⟨w, _, rfl⟩
    have hw_top : w ∈ (⊤ : Subalgebra ℚ (CyclotomicField (2 ^ n) ℚ)) := trivial
    rw [← IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := 2 ^ n)
      (A := ℚ) (B := CyclotomicField (2 ^ n) ℚ) (twoPowZeta_spec n)] at hw_top
    change ι w ∈ k₀⟮ι ζ⟯
    have hmem : ∀ u ∈ Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField (2 ^ n) ℚ)),
        ι u ∈ (k₀⟮ι ζ⟯ : IntermediateField k₀ (AlgebraicClosure ℚ)) := fun u hu ↦ by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
      · intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact IntermediateField.subset_adjoin _ _ rfl
      · intro q; rw [AlgHom.commutes]; exact (k₀⟮ι ζ⟯).algebraMap_mem (algebraMap ℚ k₀ q)
      · intro a b _ _ ha hb; rw [map_add]; exact (k₀⟮ι ζ⟯).add_mem ha hb
      · intro a b _ _ ha hb; rw [map_mul]; exact (k₀⟮ι ζ⟯).mul_mem ha hb
    exact hmem w hw_top
  · change (k₀⟮ι ζ⟯).restrictScalars ℚ ≤ k₀ ⊔ (realCyclotomicFieldTwoPow n).map ι
    intro y hy
    have hy' : y ∈ k₀⟮ι ζ⟯ := hy
    have hιζ : ι ζ ∈ (k₀ ⊔ (realCyclotomicFieldTwoPow n).map ι :
        IntermediateField ℚ (AlgebraicClosure ℚ)) := by
      let a : CyclotomicField (2 ^ n) ℚ := (ζ + twoPowComplexConj n ζ) / 2
      let b : CyclotomicField (2 ^ n) ℚ := (ζ - twoPowComplexConj n ζ) / (2 * z)
      have ha_real : a ∈ realCyclotomicFieldTwoPow n := by
        rw [mem_realCyclotomicFieldTwoPow_iff]
        have hsq_conj : twoPowComplexConj n (twoPowComplexConj n ζ) = ζ := by
          rw [← AlgEquiv.mul_apply, twoPowComplexConj_sq, AlgEquiv.one_apply]
        simp only [a, map_div₀, map_add, map_ofNat, hsq_conj, add_comm]
      have hb_real : b ∈ realCyclotomicFieldTwoPow n := by
        rw [mem_realCyclotomicFieldTwoPow_iff]
        have hsq_conj : twoPowComplexConj n (twoPowComplexConj n ζ) = ζ := by
          rw [← AlgEquiv.mul_apply, twoPowComplexConj_sq, AlgEquiv.one_apply]
        simp only [b, map_div₀, map_sub, map_mul, map_ofNat, hsq_conj, hz_conj]
        field_simp [hz_ne0]; ring
      have hdecomp : ζ = a + b * z := by
        simp only [a, b]
        field_simp [hz_ne0]; ring
      have h1 : ι a ∈ k₀ ⊔ (realCyclotomicFieldTwoPow n).map ι :=
        (le_sup_right : (realCyclotomicFieldTwoPow n).map ι ≤ _) ⟨a, ha_real, rfl⟩
      have h2 : ι b ∈ k₀ ⊔ (realCyclotomicFieldTwoPow n).map ι :=
        (le_sup_right : (realCyclotomicFieldTwoPow n).map ι ≤ _) ⟨b, hb_real, rfl⟩
      have h3 : ι z ∈ k₀ ⊔ (realCyclotomicFieldTwoPow n).map ι :=
        (le_sup_left : k₀ ≤ _) hiz_mem
      rw [hdecomp, map_add, map_mul]
      exact (k₀ ⊔ (realCyclotomicFieldTwoPow n).map ι).add_mem h1
        ((k₀ ⊔ (realCyclotomicFieldTwoPow n).map ι).mul_mem h2 h3)
    let M : IntermediateField k₀ (AlgebraicClosure ℚ) :=
      IntermediateField.extendScalars (le_sup_left (a := k₀)
        (b := (realCyclotomicFieldTwoPow n).map ι))
    change y ∈ M
    change ι ζ ∈ M at hιζ
    exact IntermediateField.adjoin_simple_le_iff.mpr hιζ hy'

/-- Under the hypotheses of `adjoin_zeta_map_eq_zpLayer_cyclotomicTwoTower`,
`k₀⟮ι (twoPowZeta (r + 2))⟯ ≃ₐ[k₀] zpLayer 2 k₀ L₀ r`. -/
theorem nonempty_adjoin_zeta_algEquiv_zpLayer_cyclotomicTwoTower
    (k₀ : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ k₀]
    (hi : ∃ i₀ : k₀, (i₀ : AlgebraicClosure ℚ) ^ 2 = -1)
    (hno : ∀ s : k₀, (s : AlgebraicClosure ℚ) ^ 2 ≠ 2)
    (r : ℕ) (ι : CyclotomicField (2 ^ (r + 2)) ℚ →ₐ[ℚ] AlgebraicClosure ℚ) :
    let L₀ := IntermediateField.extendScalars
      (le_sup_left (a := k₀) (b := ratCyclotomicZpExtension 2))
    have _ : IsZpExtension 2 k₀ L₀ :=
      isZpExtension_extendScalars_sup_left k₀ (ratCyclotomicZpExtension 2)
    Nonempty (↥(k₀⟮ι (twoPowZeta (r + 2))⟯) ≃ₐ[k₀] zpLayer 2 k₀ L₀ r) := by
  intro L₀ hzp
  have hmap := adjoin_zeta_map_eq_zpLayer_cyclotomicTwoTower k₀ hi hno r ι
  let e1 : ↥(k₀⟮ι (twoPowZeta (r + 2))⟯) ≃ₐ[k₀] ↥((zpLayer 2 k₀ L₀ r).map L₀.val) :=
    IntermediateField.equivOfEq hmap.symm
  let f : zpLayer 2 k₀ L₀ r →ₐ[k₀] AlgebraicClosure ℚ :=
    L₀.val.comp (zpLayer 2 k₀ L₀ r).val
  have hf_range : f.fieldRange = (zpLayer 2 k₀ L₀ r).map L₀.val := by ext z; simp [f]
  let e2 : zpLayer 2 k₀ L₀ r ≃ₐ[k₀] ↥((zpLayer 2 k₀ L₀ r).map L₀.val) :=
    f.equivFieldRange.trans (IntermediateField.equivOfEq hf_range)
  exact ⟨e1.trans e2.symm⟩

/-- If `k₀` contains a square root of `-1`, no element of square `2`, and every prime of `𝓞 k₀`
above `2` has ramification index at most `2` over `ℤ`, then every prime of `𝓞 k₀` above `2`
is totally ramified of index `2 ^ r` in the `r`-th layer of `k₀ ⊔ ratCyclotomicZpExtension 2`. -/
theorem ramificationIdx_zpLayer_cyclotomicTwoTower
    (k₀ : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k₀]
    (hi : ∃ i₀ : k₀, (i₀ : AlgebraicClosure ℚ) ^ 2 = -1)
    (hno : ∀ s : k₀, (s : AlgebraicClosure ℚ) ^ 2 ≠ 2)
    (hram2 : ∀ v : HeightOneSpectrum (𝓞 k₀),
      v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) → v.asIdeal.ramificationIdx ℤ ≤ 2)
    (r : ℕ) (v : HeightOneSpectrum (𝓞 k₀)) (hv : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})) :
    let L₀ := IntermediateField.extendScalars
      (le_sup_left (a := k₀) (b := ratCyclotomicZpExtension 2))
    have _ : IsZpExtension 2 k₀ L₀ :=
      isZpExtension_extendScalars_sup_left k₀ (ratCyclotomicZpExtension 2)
    ∀ (Q : Ideal (𝓞 (zpLayer 2 k₀ L₀ r))),
      Q.IsPrime → Q.LiesOver v.asIdeal → Q.ramificationIdx (𝓞 k₀) = 2 ^ r := by
  intro L₀ hzp Q hQ hQv
  let E := zpLayer 2 k₀ L₀ r
  have _ : FiniteDimensional k₀ E := finiteDimensional_zpLayer 2 k₀ L₀ r
  have _ : FiniteDimensional ℚ k₀ := inferInstance
  have _ : FiniteDimensional ℚ E := Module.Finite.trans k₀ E
  have _ : NumberField E := ⟨⟩
  let ι : CyclotomicField (2 ^ (r + 2)) ℚ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  obtain ⟨e⟩ := nonempty_adjoin_zeta_algEquiv_zpLayer_cyclotomicTwoTower k₀ hi hno r ι
  let S : IntermediateField k₀ (AlgebraicClosure ℚ) := k₀⟮ι (twoPowZeta (r + 2))⟯
  let j_cyc : CyclotomicField (2 ^ (r + 2)) ℚ →ₐ[ℚ] S :=
    { toFun := fun x ↦ ⟨ι x, by
        have hx_top : x ∈ (⊤ : Subalgebra ℚ (CyclotomicField (2 ^ (r + 2)) ℚ)) := trivial
        rw [← IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := 2 ^ (r + 2))
          (A := ℚ) (B := CyclotomicField (2 ^ (r + 2)) ℚ) (twoPowZeta_spec (r + 2))] at hx_top
        change ι x ∈ S
        have hmem : ∀ u ∈ Algebra.adjoin ℚ ({twoPowZeta (r + 2)} :
            Set (CyclotomicField (2 ^ (r + 2)) ℚ)), ι u ∈ S := fun u hu ↦ by
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
          · intro y hy
            rw [Set.mem_singleton_iff.mp hy]
            exact IntermediateField.subset_adjoin _ _ rfl
          · intro q; rw [AlgHom.commutes]; exact S.algebraMap_mem (algebraMap ℚ k₀ q)
          · intro a b _ _ ha hb; rw [map_add]; exact S.add_mem ha hb
          · intro a b _ _ ha hb; rw [map_mul]; exact S.mul_mem ha hb
        exact hmem x hx_top⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι a b)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b ↦ Subtype.ext (map_add ι a b)
      commutes' := fun q ↦ Subtype.ext (ι.commutes q) }
  let jE : CyclotomicField (2 ^ (r + 2)) ℚ →ₐ[ℚ] E := (e.restrictScalars ℚ).toAlgHom.comp j_cyc
  have _ : Q.LiesOver (Ideal.span {(2 : ℤ)}) :=
    Ideal.LiesOver.trans Q v.asIdeal (Ideal.span {(2 : ℤ)})
  obtain ⟨P_cyc, hP_cyc_prime, hP_cyc_over, hP_cyc_dvd⟩ :=
    ramificationIdx_dvd_rat_of_algHom jE Q fun P _ _ ↦ ⟨P.ramificationIdx ℤ, rfl,
      Ideal.ramificationIdx_pos (R := ℤ) (q := P)⟩
  have _ : IsCyclotomicExtension {2 ^ ((r + 1) + 1)} ℚ (CyclotomicField (2 ^ (r + 2)) ℚ) := by
    simpa [Nat.add_assoc] using (inferInstance : IsCyclotomicExtension {2 ^ (r + 2)} ℚ
      (CyclotomicField (2 ^ (r + 2)) ℚ))
  have hP_cyc_ram : P_cyc.ramificationIdx ℤ = 2 ^ (r + 1) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow 2 (r + 1)
      (CyclotomicField (2 ^ (r + 2)) ℚ) P_cyc]
    norm_num
  have _ : Algebra.IsIntegral ℤ (𝓞 k₀) := inferInstance
  have _ : Algebra.IsIntegral (𝓞 k₀) (𝓞 E) :=
    ⟨fun x ↦ (RingOfIntegers.isIntegral x).tower_top⟩
  have htower_k0 := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 k₀) (T := 𝓞 E) v.asIdeal Q
  have hdvd : 2 ^ (r + 1) ∣ v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 k₀) := by
    rw [← htower_k0, ← hP_cyc_ram]
    exact hP_cyc_dvd
  have hv_le : v.asIdeal.ramificationIdx ℤ ≤ 2 := hram2 v hv
  have hQ_le : Q.ramificationIdx (𝓞 k₀) ≤ 2 ^ r := by
    simpa [finrank_zpLayer] using Ideal.ramificationIdx_le_finrank_of_numberField (K := k₀) Q
  have hv_pos : 0 < v.asIdeal.ramificationIdx ℤ :=
    Ideal.ramificationIdx_pos (R := ℤ) (q := v.asIdeal)
  have hQ_pos : 0 < Q.ramificationIdx (𝓞 k₀) :=
    Ideal.ramificationIdx_pos (R := 𝓞 k₀) (q := Q)
  have hprod_pos : 0 < v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 k₀) :=
    mul_pos hv_pos hQ_pos
  have hle_top : 2 ^ (r + 1) ≤ v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 k₀) :=
    Nat.le_of_dvd hprod_pos hdvd
  have hprod_le : v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 k₀) ≤ 2 ^ (r + 1) := by
    calc v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 k₀)
        ≤ 2 * 2 ^ r := Nat.mul_le_mul hv_le hQ_le
      _ = 2 ^ (r + 1) := by rw [pow_succ', mul_comm]
  have hprod_eq : v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 k₀) = 2 * 2 ^ r := by
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ', mul_comm]
    exact (le_antisymm hprod_le hle_top).trans hpow
  by_contra hne
  have hQ_lt : Q.ramificationIdx (𝓞 k₀) < 2 ^ r := lt_of_le_of_ne hQ_le hne
  have hmul_lt : v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 k₀) < 2 * 2 ^ r := by
    calc v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 k₀)
        ≤ 2 * Q.ramificationIdx (𝓞 k₀) := Nat.mul_le_mul_right _ hv_le
      _ < 2 * 2 ^ r := Nat.mul_lt_mul_of_pos_left hQ_lt (by decide)
  omega

private theorem ramificationIdx_eq_of_finrank_one_tower {k₀ E₀ Eₘ : Type*}
    [Field k₀] [Field E₀] [Field Eₘ] [NumberField E₀]
    [Algebra k₀ E₀] [Algebra k₀ Eₘ] [Algebra E₀ Eₘ] [IsScalarTower k₀ E₀ Eₘ]
    (hfin : Module.finrank k₀ E₀ = 1) (Q : Ideal (𝓞 Eₘ)) [hQ : Q.IsPrime] :
    Q.ramificationIdx (𝓞 E₀) = Q.ramificationIdx (𝓞 k₀) := by
  let q₀ : Ideal (𝓞 E₀) := Q.under (𝓞 E₀)
  have _ : q₀.IsPrime := hQ.comap _
  have _ : Q.LiesOver q₀ := ⟨rfl⟩
  have htower := Ideal.ramificationIdx_tower (R := 𝓞 k₀) (S := 𝓞 E₀) (T := 𝓞 Eₘ) q₀ Q
  have hq0_le : q₀.ramificationIdx (𝓞 k₀) ≤ 1 :=
    hfin ▸ Ideal.ramificationIdx_le_finrank_of_numberField (K := k₀) q₀
  have hq0_pos : 0 < q₀.ramificationIdx (𝓞 k₀) := Ideal.ramificationIdx_pos (R := 𝓞 k₀) (q := q₀)
  have hq0_eq : q₀.ramificationIdx (𝓞 k₀) = 1 := by omega
  rw [hq0_eq, one_mul] at htower
  exact htower.symm

private theorem ramificationIdx_zpLayer_zero_eq {k₀ L₀ : Type*} [Field k₀] [Field L₀]
    [NumberField k₀] [Algebra k₀ L₀] [IsZpExtension 2 k₀ L₀] (m : ℕ) (hm : 0 ≤ m)
    (Q : Ideal (𝓞 (zpLayer 2 k₀ L₀ m))) [hQ : Q.IsPrime] :
    let _ : Algebra (zpLayer 2 k₀ L₀ 0) (zpLayer 2 k₀ L₀ m) :=
      (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff 2 k₀ L₀).mpr hm)).toAlgebra
    Q.ramificationIdx (𝓞 (zpLayer 2 k₀ L₀ 0)) = Q.ramificationIdx (𝓞 k₀) := by
  intro _
  let E₀ := zpLayer 2 k₀ L₀ 0
  let Eₘ := zpLayer 2 k₀ L₀ m
  have _ : FiniteDimensional k₀ E₀ := finiteDimensional_zpLayer 2 k₀ L₀ 0
  have _ : FiniteDimensional k₀ Eₘ := finiteDimensional_zpLayer 2 k₀ L₀ m
  have _ : FiniteDimensional ℚ k₀ := inferInstance
  have _ : FiniteDimensional ℚ E₀ := Module.Finite.trans k₀ E₀
  have _ : FiniteDimensional ℚ Eₘ := Module.Finite.trans k₀ Eₘ
  have _ : NumberField E₀ := ⟨⟩
  have _ : NumberField Eₘ := ⟨⟩
  have _ : IsScalarTower k₀ E₀ Eₘ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ramificationIdx_eq_of_finrank_one_tower (k₀ := k₀) (E₀ := E₀) (Eₘ := Eₘ)
    (by simp [E₀, finrank_zpLayer]) Q

/-- **Cyclotomic $\mathbb{Z}_2$-tower 2-rank stabilization**: under the hypotheses of
`ramificationIdx_zpLayer_cyclotomicTwoTower`, if
$\mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_n})) = \mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_{n+1}}))$
along `L₀ = k₀ ⊔ ratCyclotomicZpExtension 2`, then
$\mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_m})) = \mathrm{rk}_2(\mathrm{Cl}(\mathcal{O}_{K_n}))$
for all $m \ge n$. -/
theorem twoRank_classGroup_zpLayer_eq_of_cyclotomicTwoTower
    (k₀ : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k₀]
    (hi : ∃ i₀ : k₀, (i₀ : AlgebraicClosure ℚ) ^ 2 = -1)
    (hno : ∀ s : k₀, (s : AlgebraicClosure ℚ) ^ 2 ≠ 2)
    (hram2 : ∀ v : HeightOneSpectrum (𝓞 k₀),
      v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) → v.asIdeal.ramificationIdx ℤ ≤ 2)
    {n : ℕ} :
    let L₀ := IntermediateField.extendScalars
      (le_sup_left (a := k₀) (b := ratCyclotomicZpExtension 2))
    have _ : IsZpExtension 2 k₀ L₀ :=
      isZpExtension_extendScalars_sup_left k₀ (ratCyclotomicZpExtension 2)
    ClassGroup.twoRank (𝓞 (zpLayer 2 k₀ L₀ n)) =
      ClassGroup.twoRank (𝓞 (zpLayer 2 k₀ L₀ (n + 1))) →
    ∀ {m : ℕ}, n ≤ m →
      ClassGroup.twoRank (𝓞 (zpLayer 2 k₀ L₀ m)) = ClassGroup.twoRank (𝓞 (zpLayer 2 k₀ L₀ n)) := by
  intro L₀ hzp heq m hnm
  refine twoRank_classGroup_zpLayer_eq_of_le (k := k₀) (K := L₀) 0 ?_ (Nat.zero_le n) heq hnm
  intro v ⟨r, P, hP, hPv, hP_not_unr⟩ m' hm' algE0Em Q hQ hQv
  have hv2 : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by
    by_contra hnot2
    have _ : P.IsPrime := hP
    exact hP_not_unr (isUnramifiedAt_zpLayer_cyclotomicTwoTower_of_not_two k₀ r v hnot2 P hPv)
  have _ : Q.IsPrime := hQ
  have hQ_k0 : Q.ramificationIdx (𝓞 k₀) = 2 ^ m' :=
    ramificationIdx_zpLayer_cyclotomicTwoTower k₀ hi hno hram2 m' v hv2 Q hQ hQv
  simpa [Nat.sub_zero] using (ramificationIdx_zpLayer_zero_eq m' hm' Q).trans hQ_k0

end CyclotomicTwoTower

end Iwasawa

end
