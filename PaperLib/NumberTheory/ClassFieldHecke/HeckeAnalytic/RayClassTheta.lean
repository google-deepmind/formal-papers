/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RootNumber

import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction

/-!
# Character-Weighted Ideal Theta Series and Hecke Poisson Transformation

This module defines the parity-weighted character theta series `rayClassIdealTheta χ 𝔞 y`
attached to a primitive ray class character `χ : PrimitiveRayClassCharacter K` and a prime-to
integral ideal `𝔞`, and establishes:
* finite coset decomposition into `shiftedLatticeTheta`,
* absolute summability and separation of the constant term `rayClassIdealThetaConst χ`,
* continuity on the positive orthant, unit-scaling invariance, and complex conjugation,
* uniform stretched-exponential decay on bounded subsets of `normOneSurface K`,
* Hecke's Poisson transformation law `rayClassIdealTheta_inv`.

## Main definitions

* `TauCeti.LFunctions.rayClassIdealTheta`: parity-weighted character theta series on `𝔞`.
* `TauCeti.LFunctions.rayClassIdealThetaConst`: constant (`a = 0`) term of `rayClassIdealTheta`.
* `TauCeti.LFunctions.rayClassScaleConst`: radial scaling constant `4^{r₂} / (|d_K| N(𝔣) N(𝔞)²)`.
* `TauCeti.LFunctions.dualPlaceMultiplier`: dual archimedean multiplier `w ↦ (mult w * w(z₀))²`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped BigOperators ComplexConjugate Pointwise Real Topology nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

@[instance_reducible]
private def quotFintype (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) : Fintype (𝓞 K ⧸ 𝔣) :=
  let _ : Finite (𝓞 K ⧸ 𝔣) := Ring.HasFiniteQuotients.finiteQuotient h𝔣
  Fintype.ofFinite (𝓞 K ⧸ 𝔣)

/-- The parity-weighted character theta series attached to a primitive ray class character `χ` and
a prime-to integral ideal `𝔞`:
`Θ_χ(𝔞, y) = (∏_{w ∈ 𝔪_∞} √y_w) * ∑'_{a ∈ 𝔞} χ_f(a mod 𝔣) * archGaussianOdd 𝔪_∞ y (σ(a))`. -/
def rayClassIdealTheta (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) (y : realSpace K) : ℂ :=
  (realParityWeight χ.conductor.infinitePart y : ℂ) *
    ∑' a : (𝔞 : Ideal (𝓞 K)),
      finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart (a : 𝓞 K)) *
        archGaussianOdd χ.conductor.infinitePart y
          (mixedEmbedding K (algebraMap (𝓞 K) K (a : 𝓞 K)))

theorem rayClassIdealTheta_def (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) (y : realSpace K) :
    rayClassIdealTheta χ 𝔞 y =
      (realParityWeight χ.conductor.infinitePart y : ℂ) *
        ∑' a : (𝔞 : Ideal (𝓞 K)),
          finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart (a : 𝓞 K)) *
            archGaussianOdd χ.conductor.infinitePart y
              (mixedEmbedding K (algebraMap (𝓞 K) K (a : 𝓞 K))) := by
  rfl

/-- Constant (`a = 0`) term of `rayClassIdealTheta χ 𝔞`: `1` iff `χ.conductor = Modulus.one K`,
and `0` otherwise. -/
def rayClassIdealThetaConst (χ : PrimitiveRayClassCharacter K) : ℂ :=
  if χ.conductor.infinitePart = ∅ ∧ χ.conductor.finitePart = ⊤ then 1 else 0

theorem rayClassIdealThetaConst_def (χ : PrimitiveRayClassCharacter K) :
    rayClassIdealThetaConst χ =
      if χ.conductor.infinitePart = ∅ ∧ χ.conductor.finitePart = ⊤ then 1 else 0 := by
  rfl

@[simp]
theorem rayClassIdealThetaConst_one :
    rayClassIdealThetaConst (1 : PrimitiveRayClassCharacter K) = 1 := by
  simp [rayClassIdealThetaConst]

@[simp]
theorem rayClassIdealThetaConst_inv (χ : PrimitiveRayClassCharacter K) :
    rayClassIdealThetaConst χ⁻¹ = rayClassIdealThetaConst χ := by
  simp [rayClassIdealThetaConst]

/-- Radial scaling constant `c_𝔞 = 4^{r₂} / (|d_K| N(𝔣) N(𝔞)²) = N(𝔣) / covol(σ(𝔞𝔣))²`. -/
def rayClassScaleConst (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) : ℝ :=
  (4 : ℝ) ^ nrComplexPlaces K /
    ((NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart *
      (Ideal.absNorm (𝔞 : Ideal (𝓞 K))) ^ 2)

theorem rayClassScaleConst_def (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) :
    rayClassScaleConst χ 𝔞 =
      (4 : ℝ) ^ nrComplexPlaces K /
        ((NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart *
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K))) ^ 2) := by
  rfl

@[simp]
theorem rayClassScaleConst_inv (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) :
    rayClassScaleConst χ⁻¹ 𝔞 = rayClassScaleConst χ 𝔞 := by
  rfl

theorem rayClassScaleConst_pos (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) : 0 < rayClassScaleConst χ 𝔞 := by
  have hd : 0 < (NumberField.discr K).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hf : 0 < Ideal.absNorm χ.conductor.finitePart :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr χ.conductor.finitePart_ne_bot)
  have ha : 0 < Ideal.absNorm (𝔞 : Ideal (𝓞 K)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)).1)
  rw [rayClassScaleConst_def]; positivity

/-- Dual archimedean multiplier `w ↦ (mult w * w(z₀))²` attached to `z₀ ∈ Kˣ`. -/
def dualPlaceMultiplier (z₀ : Kˣ) : realSpace K :=
  fun w ↦ ((mult w : ℝ) * w (z₀ : K)) ^ 2

omit [NumberField K] in
@[simp]
theorem dualPlaceMultiplier_apply (z₀ : Kˣ) (w : InfinitePlace K) :
    dualPlaceMultiplier z₀ w = ((mult w : ℝ) * w (z₀ : K)) ^ 2 := by
  rfl

omit [NumberField K] in
theorem dualPlaceMultiplier_pos (z₀ : Kˣ) (w : InfinitePlace K) : 0 < dualPlaceMultiplier z₀ w := by
  have hm : (0 : ℝ) < mult w := Nat.cast_pos.mpr (by rw [mult]; split_ifs <;> norm_num)
  have hw : 0 < w (z₀ : K) :=
    lt_of_le_of_ne (apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr z₀.ne_zero))
  exact sq_pos_of_pos (mul_pos hm hw)

private def idealProductUnit (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.mk0 K ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞⟩

private theorem mem_idealLattice_mk0_iff {𝔞 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) (v : mixedSpace K) :
    v ∈ idealLattice K (idealProductUnit 𝔞 h𝔞) ↔
      ∃ a : 𝔞, mixedEmbedding K (algebraMap (𝓞 K) K (a : 𝓞 K)) = v := by
  rw [mem_idealLattice]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, idealProductUnit, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
      at hx
    obtain ⟨a, ha, rfl⟩ := hx; exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    refine ⟨algebraMap (𝓞 K) K a, ?_, rfl⟩
    rw [SetLike.mem_coe, idealProductUnit, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
    exact ⟨a, ha, rfl⟩

private def idealCosetEquiv {𝔞 𝔣 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥)
    (hcop : 𝔞 ⊔ 𝔣 = ⊤) {α : 𝓞 K} (hα_mem : α ∈ 𝔞) (hα_sub : α - 1 ∈ 𝔣) :
    (𝓞 K ⧸ 𝔣) × idealLattice K (idealProductUnit (𝔞 * 𝔣) (mul_ne_zero h𝔞 h𝔣)) ≃ 𝔞 := by
  have hmul_inf : 𝔞 * 𝔣 = 𝔞 ⊓ 𝔣 :=
    Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)
  have hmem_lat : ∀ v : idealLattice K (idealProductUnit (𝔞 * 𝔣) (mul_ne_zero h𝔞 h𝔣)),
      ∃ a : 𝔞 * 𝔣, mixedEmbedding K (algebraMap (𝓞 K) K (a : 𝓞 K)) = v.val :=
    fun v ↦ (mem_idealLattice_mk0_iff (mul_ne_zero h𝔞 h𝔣) v.val).mp v.property
  let latPre (v : idealLattice K (idealProductUnit (𝔞 * 𝔣) (mul_ne_zero h𝔞 h𝔣))) : 𝔞 * 𝔣 :=
    (hmem_lat v).choose
  have hlatPre (v) : mixedEmbedding K (algebraMap (𝓞 K) K (latPre v : 𝓞 K)) = v.val :=
    (hmem_lat v).choose_spec
  have hα_mk : Ideal.Quotient.mk 𝔣 α = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔣), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hα_sub
  refine Equiv.ofBijective
    (fun p ↦ ⟨α * p.1.out + (latPre p.2 : 𝓞 K),
      𝔞.add_mem (𝔞.mul_mem_right _ hα_mem) (Ideal.mul_le_left (latPre p.2).property)⟩) ⟨?_, ?_⟩
  · rintro ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ heq
    have hval : α * q₁.out + (latPre v₁ : 𝓞 K) = α * q₂.out + (latPre v₂ : 𝓞 K) :=
      congrArg Subtype.val heq
    have hq : q₁ = q₂ := by
      have hmk := congrArg (Ideal.Quotient.mk 𝔣) hval
      have hv₁ : Ideal.Quotient.mk 𝔣 (latPre v₁ : 𝓞 K) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right (latPre v₁).property)
      have hv₂ : Ideal.Quotient.mk 𝔣 (latPre v₂ : 𝓞 K) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right (latPre v₂).property)
      simp only [map_add, map_mul, hα_mk, one_mul, hv₁, hv₂, add_zero] at hmk
      simpa only [Ideal.Quotient.mk_out] using hmk
    subst hq
    have hv_eq : (latPre v₁ : 𝓞 K) = (latPre v₂ : 𝓞 K) := add_left_cancel hval
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [← hlatPre v₁, ← hlatPre v₂, hv_eq]
  · intro a
    let q : 𝓞 K ⧸ 𝔣 := Ideal.Quotient.mk 𝔣 (a : 𝓞 K)
    have hdiff_a : (a : 𝓞 K) - α * q.out ∈ 𝔞 := 𝔞.sub_mem a.property (𝔞.mul_mem_right _ hα_mem)
    have hdiff_f : (a : 𝓞 K) - α * q.out ∈ 𝔣 := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [map_sub, map_mul, hα_mk, one_mul, Ideal.Quotient.mk_out]; exact sub_self _
    have hdiff_af : (a : 𝓞 K) - α * q.out ∈ 𝔞 * 𝔣 := hmul_inf ▸ ⟨hdiff_a, hdiff_f⟩
    let v : idealLattice K (idealProductUnit (𝔞 * 𝔣) (mul_ne_zero h𝔞 h𝔣)) :=
      ⟨mixedEmbedding K (algebraMap (𝓞 K) K ((a : 𝓞 K) - α * q.out)),
        (mem_idealLattice_mk0_iff (mul_ne_zero h𝔞 h𝔣) _).mpr ⟨⟨_, hdiff_af⟩, rfl⟩⟩
    refine ⟨(q, v), Subtype.ext ?_⟩
    have hpre : (latPre v : 𝓞 K) = (a : 𝓞 K) - α * q.out :=
      IsFractionRing.injective (𝓞 K) K (mixedEmbedding_injective K (hlatPre v))
    change α * q.out + (latPre v : 𝓞 K) = (a : 𝓞 K)
    rw [hpre, add_sub_cancel]

private theorem rayClassIdealTheta_eq_sum_shifted (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) {α : 𝓞 K} (hα_mem : α ∈ (𝔞 : Ideal (𝓞 K)))
    (hα_sub : α - 1 ∈ χ.conductor.finitePart) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    let h𝔞f := mul_ne_zero (Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)).1 χ.conductor.finitePart_ne_bot
    let _ : Fintype (𝓞 K ⧸ χ.conductor.finitePart) :=
      quotFintype χ.conductor.finitePart χ.conductor.finitePart_ne_bot
    rayClassIdealTheta χ 𝔞 y =
      ∑ q : 𝓞 K ⧸ χ.conductor.finitePart,
        finiteMulChar χ.character q *
          ((realParityWeight χ.conductor.infinitePart y : ℂ) *
            shiftedLatticeTheta χ.conductor.infinitePart
              (idealLattice K (idealProductUnit ((𝔞 : Ideal (𝓞 K)) * χ.conductor.finitePart) h𝔞f))
              (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 y) := by
  intro h𝔞f _
  let 𝔪 := χ.conductor; let 𝔣 := 𝔪.finitePart; let S := 𝔪.infinitePart
  have h𝔞_cop := Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)
  let L := idealLattice K (idealProductUnit ((𝔞 : Ideal (𝓞 K)) * 𝔣) h𝔞f)
  let e := idealCosetEquiv h𝔞_cop.1 𝔪.finitePart_ne_bot h𝔞_cop.2 hα_mem hα_sub
  have hα_mk : Ideal.Quotient.mk 𝔣 α = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔣), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hα_sub
  have he_mk (q : 𝓞 K ⧸ 𝔣) (v : L) : Ideal.Quotient.mk 𝔣 (e (q, v) : 𝓞 K) = q := by
    have hval : (e (q, v) : 𝓞 K) = α * q.out +
        ((mem_idealLattice_mk0_iff h𝔞f v.val).mp v.property).choose.val := rfl
    rw [hval, map_add, map_mul, hα_mk, one_mul, Ideal.Quotient.mk_out,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right
        ((mem_idealLattice_mk0_iff h𝔞f v.val).mp v.property).choose.property), add_zero]
  have he_emb (q : 𝓞 K ⧸ 𝔣) (v : L) :
      mixedEmbedding K (algebraMap (𝓞 K) K (e (q, v) : 𝓞 K)) =
        v.val + mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)) := by
    have hval : (e (q, v) : 𝓞 K) = α * q.out +
        ((mem_idealLattice_mk0_iff h𝔞f v.val).mp v.property).choose.val := rfl
    rw [hval, map_add, map_add,
        ((mem_idealLattice_mk0_iff h𝔞f v.val).mp v.property).choose_spec, add_comm]
  have hs_v (q : 𝓞 K ⧸ 𝔣) :
      Summable (fun v : L ↦ finiteMulChar χ.character q *
        archGaussianOdd S y (v.val + mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)))) := by
    refine ((summable_shiftedLatticeTheta S L
      (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 y hy).mul_left
      (finiteMulChar χ.character q)).congr fun v ↦ ?_
    simp [← mixedInnerBilin_apply]
  have hs_prod :
      Summable fun p : (𝓞 K ⧸ 𝔣) × L ↦ finiteMulChar χ.character p.1 *
        archGaussianOdd S y (p.2.val + mixedEmbedding K (algebraMap (𝓞 K) K (α * p.1.out))) := by
    refine Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun q ↦ (hs_v q).norm, Summable.of_finite⟩)
  rw [rayClassIdealTheta, ← e.tsum_eq]
  have htsum_eq :
      (∑' p : (𝓞 K ⧸ 𝔣) × L,
        finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (e p : 𝓞 K)) *
          archGaussianOdd S y (mixedEmbedding K (algebraMap (𝓞 K) K (e p : 𝓞 K)))) =
      ∑ q : 𝓞 K ⧸ 𝔣, finiteMulChar χ.character q *
        shiftedLatticeTheta S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 y := by
    have hcongr : (fun p : (𝓞 K ⧸ 𝔣) × L ↦
        finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (e p : 𝓞 K)) *
          archGaussianOdd S y (mixedEmbedding K (algebraMap (𝓞 K) K (e p : 𝓞 K)))) =
        fun p ↦ finiteMulChar χ.character p.1 *
          archGaussianOdd S y (p.2.val + mixedEmbedding K (algebraMap (𝓞 K) K (α * p.1.out))) :=
      funext fun ⟨q, v⟩ ↦ by rw [he_mk, he_emb]
    rw [hcongr, hs_prod.tsum_prod' hs_v, tsum_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only
    rw [tsum_mul_left, shiftedLatticeTheta_def]
    congr 1; refine tsum_congr fun v ↦ by simp [← mixedInnerBilin_apply]
  rw [htsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

private theorem rayClassIdealThetaConst_eq_sum (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) {α : 𝓞 K} (hα_mem : α ∈ (𝔞 : Ideal (𝓞 K)))
    (hα_sub : α - 1 ∈ χ.conductor.finitePart) :
    let h𝔞f := mul_ne_zero (Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)).1 χ.conductor.finitePart_ne_bot
    let _ : Fintype (𝓞 K ⧸ χ.conductor.finitePart) :=
      quotFintype χ.conductor.finitePart χ.conductor.finitePart_ne_bot
    rayClassIdealThetaConst χ =
      ∑ q : 𝓞 K ⧸ χ.conductor.finitePart,
        finiteMulChar χ.character q *
          shiftedLatticeThetaConst χ.conductor.infinitePart
            (idealLattice K (idealProductUnit ((𝔞 : Ideal (𝓞 K)) * χ.conductor.finitePart) h𝔞f))
            (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 := by
  intro h𝔞f _
  let 𝔪 := χ.conductor; let 𝔣 := 𝔪.finitePart; let S := 𝔪.infinitePart
  have h𝔞_cop := Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)
  have hmul_inf : (𝔞 : Ideal (𝓞 K)) * 𝔣 = (𝔞 : Ideal (𝓞 K)) ⊓ 𝔣 :=
    Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr h𝔞_cop.2)
  have hα_mk : Ideal.Quotient.mk 𝔣 α = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔣), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hα_sub
  let L := idealLattice K (idealProductUnit ((𝔞 : Ideal (𝓞 K)) * 𝔣) h𝔞f)
  have hmem_iff (q : 𝓞 K ⧸ 𝔣) :
      mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)) ∈ L ↔ q = 0 := by
    rw [mem_idealLattice_mk0_iff h𝔞f]
    constructor
    · rintro ⟨⟨a, ha⟩, heq⟩
      have h1 : a = α * q.out := IsFractionRing.injective (𝓞 K) K (mixedEmbedding_injective K heq)
      have hmemf : α * q.out ∈ 𝔣 := h1 ▸ Ideal.mul_le_right ha
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmemf
      rwa [map_mul, hα_mk, one_mul, Ideal.Quotient.mk_out] at h0
    · rintro rfl
      have h0f : Quotient.out (0 : 𝓞 K ⧸ 𝔣) ∈ 𝔣 :=
        Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.Quotient.mk_out (0 : 𝓞 K ⧸ 𝔣))
      have hmem : α * Quotient.out (0 : 𝓞 K ⧸ 𝔣) ∈ (𝔞 : Ideal (𝓞 K)) * 𝔣 :=
        hmul_inf ▸ ⟨(𝔞 : Ideal (𝓞 K)).mul_mem_right _ hα_mem, 𝔣.mul_mem_left _ h0f⟩
      exact ⟨⟨_, hmem⟩, rfl⟩
  rw [Finset.sum_eq_single (0 : 𝓞 K ⧸ 𝔣)]
  · by_cases hS : S = ∅
    · have hS' : χ.conductor.infinitePart = ∅ := hS
      have hmem0 : mixedEmbedding K (algebraMap (𝓞 K) K (α * Quotient.out (0 : 𝓞 K ⧸ 𝔣))) ∈ L :=
        (hmem_iff 0).mpr rfl
      have hconst0 : shiftedLatticeThetaConst χ.conductor.infinitePart L
          (mixedEmbedding K (algebraMap (𝓞 K) K (α * Quotient.out (0 : 𝓞 K ⧸ 𝔣)))) 0 = 1 := by
        rw [hS', shiftedLatticeThetaConst_empty_of_mem L hmem0 0]
        simp [← mixedInnerBilin_apply]
      rw [hconst0, mul_one, rayClassIdealThetaConst]
      by_cases htop : 𝔣 = ⊤
      · have htop' : χ.conductor.finitePart = ⊤ := htop
        have hsub : Subsingleton (𝓞 K ⧸ 𝔣) := by rw [htop]; infer_instance
        have h01 : (0 : 𝓞 K ⧸ 𝔣) = 1 := Subsingleton.elim _ _
        simp [hS', htop', h01]
      · have hnu : ¬ IsUnit (0 : 𝓞 K ⧸ 𝔣) := by
          rintro ⟨u, hu⟩
          have h10 : (1 : 𝓞 K ⧸ 𝔣) = 0 := by
            calc (1 : 𝓞 K ⧸ 𝔣) = (u : 𝓞 K ⧸ 𝔣) * ((u⁻¹ : (𝓞 K ⧸ 𝔣)ˣ) : 𝓞 K ⧸ 𝔣) :=
                  (Units.mul_inv u).symm
              _ = 0 := by rw [hu, zero_mul]
          exact htop (Ideal.eq_top_of_isUnit_mem 𝔣 (Ideal.Quotient.eq_zero_iff_mem.mp
            (by rw [map_one, h10])) isUnit_one)
        have hne : ¬ (χ.conductor.infinitePart = ∅ ∧ χ.conductor.finitePart = ⊤) :=
          fun h ↦ htop h.2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), MulChar.map_nonunit _ hnu]
    · have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
      have hne' : ¬ (χ.conductor.infinitePart = ∅ ∧ χ.conductor.finitePart = ⊤) :=
        fun h ↦ hS h.1
      rw [shiftedLatticeThetaConst_of_nonempty hne, mul_zero, rayClassIdealThetaConst,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne')]
  · intro q _ hq
    rw [shiftedLatticeThetaConst_of_not_mem _ L (fun h ↦ hq ((hmem_iff q).mp h)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Absolute summability of the terms defining `rayClassIdealTheta χ 𝔞 y` for positive `y`. -/
theorem summable_norm_rayClassIdealTheta_term (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    Summable fun a : (𝔞 : Ideal (𝓞 K)) ↦
      ‖finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart (a : 𝓞 K)) *
        archGaussianOdd χ.conductor.infinitePart y
          (mixedEmbedding K (algebraMap (𝓞 K) K (a : 𝓞 K)))‖ := by
  have h𝔞_ne : (𝔞 : Ideal (𝓞 K)) ≠ ⊥ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)).1
  let L := idealLattice K (idealProductUnit (𝔞 : Ideal (𝓞 K)) h𝔞_ne)
  let e : (𝔞 : Ideal (𝓞 K)) ≃ L :=
    Equiv.ofBijective (fun a ↦ ⟨mixedEmbedding K (algebraMap (𝓞 K) K (a : 𝓞 K)),
        (mem_idealLattice_mk0_iff h𝔞_ne _).mpr ⟨a, rfl⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext (IsFractionRing.injective (𝓞 K) K
          (mixedEmbedding_injective K (congrArg Subtype.val h))),
       fun v ↦ by obtain ⟨a, ha⟩ := (mem_idealLattice_mk0_iff h𝔞_ne v.val).mp v.property
                  exact ⟨a, Subtype.ext ha⟩⟩
  have hsumL : Summable fun v : L ↦ ‖archGaussianOdd χ.conductor.infinitePart y v.val‖ := by
    simpa only [add_zero] using summable_norm_archGaussianOdd χ.conductor.infinitePart L 0 y hy
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) (e.summable_iff.mpr hsumL)
  rw [norm_mul]
  have hchi : ‖finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart (a : 𝓞 K))‖ ≤
      1 := by
    by_cases hu : IsUnit (Ideal.Quotient.mk χ.conductor.finitePart (a : 𝓞 K))
    · rw [← hu.unit_spec, finiteMulChar_coe_unit, finiteUnitChar_apply, norm_rayClassChar_val]
    · rw [MulChar.map_nonunit _ hu, norm_zero]; exact zero_le_one
  calc _ ≤ 1 * ‖archGaussianOdd χ.conductor.infinitePart y
        (mixedEmbedding K (algebraMap (𝓞 K) K (a : 𝓞 K)))‖ :=
        mul_le_mul_of_nonneg_right hchi (norm_nonneg _)
    _ = _ := one_mul _

/-- Subtracting the constant term isolates the sum over nonzero elements of `𝔞`. -/
theorem rayClassIdealTheta_sub_const_eq_tsum_ne_zero (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    rayClassIdealTheta χ 𝔞 y - rayClassIdealThetaConst χ =
      (realParityWeight χ.conductor.infinitePart y : ℂ) *
        ∑' a : {a : (𝔞 : Ideal (𝓞 K)) // (a : 𝓞 K) ≠ 0},
          finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart (a.val : 𝓞 K)) *
            archGaussianOdd χ.conductor.infinitePart y
              (mixedEmbedding K (algebraMap (𝓞 K) K (a.val : 𝓞 K))) := by
  let S := χ.conductor.infinitePart; let 𝔣 := χ.conductor.finitePart
  let f : ↥(𝔞 : Ideal (𝓞 K)) → ℂ := fun a ↦
    finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (a : 𝓞 K)) *
      archGaussianOdd S y (mixedEmbedding K (algebraMap (𝓞 K) K (a : 𝓞 K)))
  have hf : Summable f := (summable_norm_rayClassIdealTheta_term χ 𝔞 hy).of_norm
  have hsplit : ∑' a : (𝔞 : Ideal (𝓞 K)), f a =
      f 0 + ∑' a : {a : (𝔞 : Ideal (𝓞 K)) // (a : 𝓞 K) ≠ 0}, f a.val := by
    have h1 := hf.tsum_eq_add_tsum_ite (0 : (𝔞 : Ideal (𝓞 K)))
    rw [h1]; congr 1; symm
    change ∑' a : ({a : (𝔞 : Ideal (𝓞 K)) | (a : 𝓞 K) ≠ 0} : Set _), f a.val = _
    rw [tsum_subtype]
    refine tsum_congr fun a ↦ ?_
    have hiff : a = (0 : (𝔞 : Ideal (𝓞 K))) ↔ (a : 𝓞 K) = 0 := Subtype.ext_iff
    by_cases ha : (a : 𝓞 K) = 0
    · simp [Set.indicator, hiff.mpr ha]
    · simp [Set.indicator, mt hiff.mp ha]
  have hf0 : (realParityWeight S y : ℂ) * f 0 = rayClassIdealThetaConst χ := by
    simp only [f, ZeroMemClass.coe_zero, map_zero, rayClassIdealThetaConst]
    by_cases hS : S = ∅
    · have hS' : χ.conductor.infinitePart = ∅ := hS
      rw [hS, realParityWeight_def, Finset.prod_empty, ofReal_one, one_mul, archGaussianOdd_apply,
        realParityPoly_def, Finset.prod_empty, one_mul, archGaussian_zero, mul_one]
      by_cases htop : 𝔣 = ⊤
      · have htop' : χ.conductor.finitePart = ⊤ := htop
        have hsub : Subsingleton (𝓞 K ⧸ 𝔣) := by rw [htop]; infer_instance
        have h01 : (0 : 𝓞 K ⧸ 𝔣) = 1 := Subsingleton.elim _ _
        simp [hS', htop', h01]
      · have hnu : ¬ IsUnit (0 : 𝓞 K ⧸ 𝔣) := by
          rintro ⟨u, hu⟩
          have h10 : (1 : 𝓞 K ⧸ 𝔣) = 0 := by
            calc (1 : 𝓞 K ⧸ 𝔣) = (u : 𝓞 K ⧸ 𝔣) * ((u⁻¹ : (𝓞 K ⧸ 𝔣)ˣ) : 𝓞 K ⧸ 𝔣) :=
                  (Units.mul_inv u).symm
              _ = 0 := by rw [hu, zero_mul]
          exact htop (Ideal.eq_top_of_isUnit_mem 𝔣 (Ideal.Quotient.eq_zero_iff_mem.mp
            (by rw [map_one, h10])) isUnit_one)
        have hne : ¬ (χ.conductor.infinitePart = ∅ ∧ χ.conductor.finitePart = ⊤) :=
          fun h ↦ htop h.2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), MulChar.map_nonunit _ hnu]
    · obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.mp hS
      have hpoly0 : realParityPoly S (0 : mixedSpace K) = 0 := by
        rw [realParityPoly_def]; exact Finset.prod_eq_zero hw (by simp)
      have hne : ¬ (χ.conductor.infinitePart = ∅ ∧ χ.conductor.finitePart = ⊤) :=
        fun h ↦ hS h.1
      rw [archGaussianOdd_apply, hpoly0, zero_mul, mul_zero, mul_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  rw [rayClassIdealTheta, hsplit, mul_add, hf0, add_sub_cancel_left]

/-- Continuity of `rayClassIdealTheta χ 𝔞` on the positive orthant. -/
theorem continuousAt_rayClassIdealTheta (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    ContinuousAt (rayClassIdealTheta χ 𝔞) y := by
  have h𝔞_cop := Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)
  obtain ⟨α, _, hα_mem, hα_sub⟩ := exists_ne_zero_mem_and_sub_one_mem h𝔞_cop.1 h𝔞_cop.2
  let _ : Fintype (𝓞 K ⧸ χ.conductor.finitePart) :=
    quotFintype χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  have hev : rayClassIdealTheta χ 𝔞 =ᶠ[𝓝 y] fun z ↦
      ∑ q : 𝓞 K ⧸ χ.conductor.finitePart,
        finiteMulChar χ.character q *
          ((realParityWeight χ.conductor.infinitePart z : ℂ) *
            shiftedLatticeTheta χ.conductor.infinitePart
              (idealLattice K (idealProductUnit ((𝔞 : Ideal (𝓞 K)) * χ.conductor.finitePart)
                (mul_ne_zero h𝔞_cop.1 χ.conductor.finitePart_ne_bot)))
              (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 z) := by
    have hopen : IsOpen {z : realSpace K | ∀ w, 0 < z w} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun w ↦ isOpen_lt continuous_const (continuous_apply w)
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact rayClassIdealTheta_eq_sum_shifted χ 𝔞 hα_mem hα_sub hz
  refine ContinuousAt.congr ?_ hev.symm
  have hsum : ∀ s : Finset (𝓞 K ⧸ χ.conductor.finitePart),
      ContinuousAt (fun z ↦ ∑ q ∈ s, finiteMulChar χ.character q *
        ((realParityWeight χ.conductor.infinitePart z : ℂ) *
          shiftedLatticeTheta χ.conductor.infinitePart
            (idealLattice K (idealProductUnit ((𝔞 : Ideal (𝓞 K)) * χ.conductor.finitePart)
              (mul_ne_zero h𝔞_cop.1 χ.conductor.finitePart_ne_bot)))
            (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 z)) y := by
    intro s
    refine Finset.induction_on s continuousAt_const fun q s hq ih ↦ ?_
    have hq_cont : ContinuousAt (fun z ↦ finiteMulChar χ.character q *
        ((realParityWeight χ.conductor.infinitePart z : ℂ) *
          shiftedLatticeTheta χ.conductor.infinitePart
            (idealLattice K (idealProductUnit ((𝔞 : Ideal (𝓞 K)) * χ.conductor.finitePart)
              (mul_ne_zero h𝔞_cop.1 χ.conductor.finitePart_ne_bot)))
            (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 z)) y :=
      continuousAt_const.mul (continuousAt_realParityWeight_mul_shiftedLatticeTheta _ _ _ _ hy)
    exact (hq_cont.add ih).congr (Eventually.of_forall fun z ↦ by
      dsimp only [Pi.add_apply]; rw [Finset.sum_insert hq])
  exact hsum Finset.univ

private theorem realParityWeight_unitScale_mul_archGaussianOdd
    (S : Finset {w : InfinitePlace K // w.IsReal}) (u : (𝓞 K)ˣ) (x : mixedSpace K)
    (y : realSpace K) :
    (realParityWeight S (unitScale u y) : ℂ) * archGaussianOdd S (unitScale u y) x =
      realSignProd S (algebraMap (𝓞 K) K (u : 𝓞 K)) *
        ((realParityWeight S y : ℂ) * archGaussianOdd S y (u • x)) := by
  have huK : algebraMap (𝓞 K) K (u : 𝓞 K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr u.ne_zero
  have hu_ne : (∏ w ∈ S, (embedding_of_isReal w.property (algebraMap (𝓞 K) K (u : 𝓞 K)) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ ofReal_ne_zero.mpr
      ((map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr huK)
  have hsign : (∏ w ∈ S, (w.val (algebraMap (𝓞 K) K (u : 𝓞 K)) : ℂ)) *
      (∏ w ∈ S, (embedding_of_isReal w.property (algebraMap (𝓞 K) K (u : 𝓞 K)) : ℂ))⁻¹ =
        realSignProd S (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
    rw [realSignProd_def, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hr : embedding_of_isReal w.property (algebraMap (𝓞 K) K (u : 𝓞 K)) ≠ 0 :=
      (map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr huK
    rw [← norm_embedding_of_isReal w.property, Real.norm_eq_abs, ← ofReal_inv, ← ofReal_mul]
    congr 1
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; field_simp
    · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; field_simp
  have hgauss : archGaussianOdd S (unitScale u y) x =
      (∏ w ∈ S, (embedding_of_isReal w.property (algebraMap (𝓞 K) K (u : 𝓞 K)) : ℂ))⁻¹ *
        archGaussianOdd S y (u • x) := by
    rw [archGaussianOdd_unit_smul, inv_mul_cancel_left₀ hu_ne]
  rw [realParityWeight_unitScale, ofReal_mul, ofReal_prod, hgauss]
  linear_combination (realParityWeight S y : ℂ) * archGaussianOdd S y (u • x) * hsign

private theorem finiteMulChar_unit_mul_realSignProd (χ : PrimitiveRayClassCharacter K)
    (u : (𝓞 K)ˣ) :
    finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart (u : 𝓞 K)) *
      realSignProd χ.conductor.infinitePart (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1 := by
  let 𝔪 := χ.conductor; let 𝔣 := 𝔪.finitePart
  have hunit := finiteUnitChar_mul_infiniteSignChar_unit χ.character u
  have hres : (residueHom 𝔪 (unitsToPrimeToSubgroup 𝔪 u) : 𝓞 K ⧸ 𝔣) =
      Ideal.Quotient.mk 𝔣 (u : 𝓞 K) := by
    rw [coe_residueHom, residue_eq (a := (u : 𝓞 K)) (b := 1) _ (by simp) (by simp)]
  have hcast : (finiteUnitChar χ.character (residueHom 𝔪 (unitsToPrimeToSubgroup 𝔪 u)) : ℂ) *
      (infiniteSignChar χ.character
        (modulusSignHom 𝔪 (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) : ℂ) = 1 := by
    rw [← Units.val_mul, hunit, Units.val_one]
  rw [← finiteMulChar_coe_unit, hres, infiniteSignChar_modulusSignHom_eq_realSignProd] at hcast
  exact hcast

/-- Termwise unit-scaling equivariance of the parity-weighted character Gaussian. -/
theorem rayClassIdealTheta_term_unitScale (χ : PrimitiveRayClassCharacter K) (u : (𝓞 K)ˣ)
    (a : 𝓞 K) (y : realSpace K) :
    (realParityWeight χ.conductor.infinitePart (unitScale u y) : ℂ) *
        (finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart a) *
          archGaussianOdd χ.conductor.infinitePart (unitScale u y)
            (mixedEmbedding K (algebraMap (𝓞 K) K a))) =
      (realParityWeight χ.conductor.infinitePart y : ℂ) *
        (finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart ((u : 𝓞 K) * a)) *
          archGaussianOdd χ.conductor.infinitePart y
            (mixedEmbedding K (algebraMap (𝓞 K) K ((u : 𝓞 K) * a)))) := by
  let S := χ.conductor.infinitePart; let 𝔣 := χ.conductor.finitePart
  have hu_fin := finiteMulChar_unit_mul_realSignProd χ u
  have huK : algebraMap (𝓞 K) K (u : 𝓞 K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr u.ne_zero
  have he_emb : mixedEmbedding K (algebraMap (𝓞 K) K ((u : 𝓞 K) * a)) =
      u • mixedEmbedding K (algebraMap (𝓞 K) K a) := by
    rw [map_mul, map_mul, mixedEmbedding.unitSMul_smul]
  have h2 : finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 ((u : 𝓞 K) * a)) =
      finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (u : 𝓞 K)) *
        finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 a) := by rw [map_mul, map_mul]
  have h1 := realParityWeight_unitScale_mul_archGaussianOdd S u
    (mixedEmbedding K (algebraMap (𝓞 K) K a)) y
  have hsq := realSignProd_sq S huK
  rw [he_emb, h2]
  calc (realParityWeight S (unitScale u y) : ℂ) *
        (finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 a) *
          archGaussianOdd S (unitScale u y) (mixedEmbedding K (algebraMap (𝓞 K) K a)))
      = finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 a) *
          ((realParityWeight S (unitScale u y) : ℂ) *
            archGaussianOdd S (unitScale u y) (mixedEmbedding K (algebraMap (𝓞 K) K a))) := by ring
    _ = finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 a) *
          realSignProd S (algebraMap (𝓞 K) K (u : 𝓞 K)) *
          ((realParityWeight S y : ℂ) *
            archGaussianOdd S y (u • mixedEmbedding K (algebraMap (𝓞 K) K a))) := by rw [h1]; ring
    _ = (realSignProd S (algebraMap (𝓞 K) K (u : 𝓞 K)) *
          realSignProd S (algebraMap (𝓞 K) K (u : 𝓞 K))) *
          finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (u : 𝓞 K)) *
          finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 a) *
          ((realParityWeight S y : ℂ) *
            archGaussianOdd S y (u • mixedEmbedding K (algebraMap (𝓞 K) K a))) := by
          linear_combination -finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 a) *
            realSignProd S (algebraMap (𝓞 K) K (u : 𝓞 K)) *
            ((realParityWeight S y : ℂ) *
              archGaussianOdd S y (u • mixedEmbedding K (algebraMap (𝓞 K) K a))) * hu_fin
    _ = _ := by rw [hsq]; ring

/-- Global unit-scaling invariance of `rayClassIdealTheta χ 𝔞`. -/
@[simp]
theorem rayClassIdealTheta_unitScale (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) (u : (𝓞 K)ˣ) (y : realSpace K) :
    rayClassIdealTheta χ 𝔞 (unitScale u y) = rayClassIdealTheta χ 𝔞 y := by
  let e : (𝔞 : Ideal (𝓞 K)) ≃ (𝔞 : Ideal (𝓞 K)) :=
    { toFun a := ⟨(u : 𝓞 K) * a.val, (𝔞 : Ideal (𝓞 K)).mul_mem_left _ a.property⟩
      invFun a := ⟨((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * a.val, (𝔞 : Ideal (𝓞 K)).mul_mem_left _ a.property⟩
      left_inv a := Subtype.ext (by simp [← mul_assoc])
      right_inv a := Subtype.ext (by simp [← mul_assoc]) }
  rw [rayClassIdealTheta, rayClassIdealTheta, ← tsum_mul_left, ← tsum_mul_left]
  conv_rhs => rw [← e.tsum_eq]
  exact tsum_congr fun a ↦ rayClassIdealTheta_term_unitScale χ u a.val y

/-- Complex conjugation sends `rayClassIdealTheta χ 𝔞 y` to `rayClassIdealTheta χ⁻¹ 𝔞 y`. -/
@[simp]
theorem conj_rayClassIdealTheta (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) (y : realSpace K) :
    starRingEnd ℂ (rayClassIdealTheta χ 𝔞 y) = rayClassIdealTheta χ⁻¹ 𝔞 y := by
  have hreal_odd (x : mixedSpace K) :
      starRingEnd ℂ (archGaussianOdd χ.conductor.infinitePart y x) =
        archGaussianOdd χ.conductor.infinitePart y x := by
    rw [archGaussianOdd_apply, realParityPoly_def, archGaussian_apply, map_mul, map_prod]
    simp only [Complex.conj_ofReal]
  rw [rayClassIdealTheta, rayClassIdealTheta, map_mul, Complex.conj_ofReal, Complex.conj_tsum]
  congr 1; refine tsum_congr fun a ↦ ?_
  rw [map_mul, conj_finiteMulChar, hreal_odd]; rfl

private theorem rpow_mul_exp_neg_le {α β c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 1 ≤ u →
      u ^ β * Real.exp (-c * u ^ α) ≤ M * Real.exp (-(c / 2) * u ^ α) := by
  let k : ℕ := ⌈β / α⌉₊
  have hk : β ≤ k * α := by
    calc β = (β / α) * α := (div_mul_cancel₀ β hα.ne').symm
      _ ≤ (k : ℝ) * α := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hα.le
  refine ⟨(Nat.factorial k : ℝ) / (c / 2) ^ k, by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have h1 : u ^ β ≤ (u ^ α) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hu hk
  have h2 : ((c / 2) * u ^ α) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((c / 2) * u ^ α) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have h3 : (u ^ α) ^ k ≤ (Nat.factorial k : ℝ) / (c / 2) ^ k * Real.exp ((c / 2) * u ^ α) := by
    rw [mul_pow] at h2
    have hc2 : 0 < (c / 2) ^ k := pow_pos (half_pos hc) k
    have hf : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_iff₀ hf] at h2; rw [div_mul_eq_mul_div, le_div_iff₀ hc2]; linarith
  calc u ^ β * Real.exp (-c * u ^ α)
      ≤ ((Nat.factorial k : ℝ) / (c / 2) ^ k * Real.exp ((c / 2) * u ^ α)) *
          Real.exp (-c * u ^ α) :=
        mul_le_mul_of_nonneg_right (h1.trans h3) (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ) / (c / 2) ^ k * Real.exp (-(c / 2) * u ^ α) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Uniform stretched-exponential decay of `rayClassIdealTheta χ 𝔞 (surfaceScale x u)` minus its
constant term on any bounded subset `D ⊆ normOneSurface K`. -/
theorem exists_norm_rayClassIdealTheta_surfaceScale_sub_le
    (χ : PrimitiveRayClassCharacter K) (𝔞 : integralIdealsPrimeTo χ.conductor)
    {D : Set (realSpace K)} (hD_bdd : Bornology.IsBounded D) (hD_sub : D ⊆ normOneSurface K)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ c > 0, ∃ C ≥ 0, ∀ x ∈ D, ∀ u : ℝ, s₀ ≤ u →
      ‖rayClassIdealTheta χ 𝔞 (surfaceScale x u) - rayClassIdealThetaConst χ‖ ≤
        C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  let 𝔪 := χ.conductor; let 𝔣 := 𝔪.finitePart; let S := 𝔪.infinitePart
  have h𝔞_cop := Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)
  obtain ⟨α, _, hα_mem, hα_sub⟩ := exists_ne_zero_mem_and_sub_one_mem h𝔞_cop.1 h𝔞_cop.2
  have h𝔞f := mul_ne_zero h𝔞_cop.1 𝔪.finitePart_ne_bot
  let L := idealLattice K (idealProductUnit ((𝔞 : Ideal (𝓞 K)) * 𝔣) h𝔞f)
  let _ : Fintype (𝓞 K ⧸ 𝔣) := quotFintype 𝔣 𝔪.finitePart_ne_bot
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall 0
  have hR_bound : ∀ x ∈ D, |realParityWeight S x| ≤ (Real.sqrt (max R 0)) ^ S.card := by
    intro x hx
    rw [realParityWeight_def, abs_of_nonneg (Finset.prod_nonneg fun w _ ↦ Real.sqrt_nonneg _),
      ← Finset.prod_const]
    gcongr with w _
    exact ((le_abs_self (x w.val)).trans (norm_le_pi_norm x w.val)).trans
      ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
  have hq_decay : ∀ q : 𝓞 K ⧸ 𝔣, ∃ c > 0, ∃ C ≥ 0, ∀ u : ℝ, s₀ ≤ u → ∀ x ∈ D,
      ‖shiftedLatticeTheta S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0
        (surfaceScale x u) -
        shiftedLatticeThetaConst S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0‖ ≤
      C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := fun q ↦
    exists_norm_shiftedLatticeTheta_surfaceScale_sub_le S L _ 0 hD_bdd hD_sub hs₀
  choose cq hcq Cq hCq hbd_q using hq_decay
  have hne_q : (Finset.univ : Finset (𝓞 K ⧸ 𝔣)).Nonempty := ⟨0, Finset.mem_univ _⟩
  let c₀ : ℝ := Finset.univ.inf' hne_q cq
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff hne_q).mpr fun q _ ↦ hcq q
  have hc₀_le (q : 𝓞 K ⧸ 𝔣) : c₀ ≤ cq q := Finset.inf'_le cq (Finset.mem_univ q)
  have hn_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hscale_rpow : ∃ M ≥ 0, ∀ u : ℝ, s₀ ≤ u →
      u ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) *
        Real.exp (-c₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤
      M * Real.exp (-(c₀ / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
    obtain ⟨M₀, hM₀, hM₀_le⟩ :=
      rpow_mul_exp_neg_le (β := (S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ)))
        (inv_pos.mpr hn_pos) (mul_pos hc₀_pos (Real.rpow_pos_of_pos hs₀ _))
    refine ⟨M₀ * s₀ ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))), by positivity, fun u hu ↦ ?_⟩
    have hv_spec := hM₀_le (u / s₀) ((one_le_div hs₀).mpr hu)
    have hsplit : (u / s₀) ^ (Module.finrank ℚ K : ℝ)⁻¹ * s₀ ^ (Module.finrank ℚ K : ℝ)⁻¹ =
        u ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
      rw [← Real.mul_rpow (div_nonneg (hs₀.le.trans hu) hs₀.le) hs₀.le, div_mul_cancel₀ _ hs₀.ne']
    have hsplit_β : (u / s₀) ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) *
        s₀ ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) =
        u ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) := by
      rw [← Real.mul_rpow (div_nonneg (hs₀.le.trans hu) hs₀.le) hs₀.le, div_mul_cancel₀ _ hs₀.ne']
    have he1 : -(c₀ * s₀ ^ (Module.finrank ℚ K : ℝ)⁻¹) * (u / s₀) ^ (Module.finrank ℚ K : ℝ)⁻¹ =
        -c₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹ := by rw [← hsplit]; ring
    have he2 : -(c₀ * s₀ ^ (Module.finrank ℚ K : ℝ)⁻¹ / 2) * (u / s₀) ^ (Module.finrank ℚ K : ℝ)⁻¹ =
        -(c₀ / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹ := by rw [← hsplit]; ring
    rw [he1, he2] at hv_spec
    have hmul := mul_le_mul_of_nonneg_right hv_spec
      (Real.rpow_nonneg hs₀.le ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))))
    linarith [show (u / s₀) ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) *
        Real.exp (-c₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) *
        s₀ ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) =
        u ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) *
        Real.exp (-c₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) by rw [← hsplit_β]; ring,
      show M₀ * Real.exp (-(c₀ / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) *
        s₀ ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) =
        M₀ * s₀ ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) *
        Real.exp (-(c₀ / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) by ring]
  obtain ⟨M, hM_nonneg, hM_le⟩ := hscale_rpow
  let B := (Real.sqrt (max R 0)) ^ S.card
  refine ⟨c₀ / 2, half_pos hc₀_pos, B * M * ∑ q : 𝓞 K ⧸ 𝔣, Cq q,
    mul_nonneg (mul_nonneg (by positivity) hM_nonneg) (Finset.sum_nonneg fun q _ ↦ hCq q),
    fun x hx u hu ↦ ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hs₀ hu
  have hy_pos : ∀ w, 0 < surfaceScale x u w :=
    surfaceScale_pos (mem_normOneSurface.mp (hD_sub hx)).1 hu_pos
  have hwt_const (q : 𝓞 K ⧸ 𝔣) :
      (realParityWeight S (surfaceScale x u) : ℂ) *
        shiftedLatticeThetaConst S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 =
      shiftedLatticeThetaConst S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 := by
    by_cases hS : S = ∅
    · simp [hS, realParityWeight_def]
    · rw [shiftedLatticeThetaConst_of_nonempty (Finset.ne_empty_iff_nonempty.mp hS), mul_zero]
  rw [rayClassIdealTheta_eq_sum_shifted χ 𝔞 hα_mem hα_sub hy_pos,
    rayClassIdealThetaConst_eq_sum χ 𝔞 hα_mem hα_sub, ← Finset.sum_sub_distrib]
  have hwt_scale : ‖(realParityWeight S (surfaceScale x u) : ℂ)‖ ≤
      B * u ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) := by
    rw [Complex.norm_real, Real.norm_eq_abs, realParityWeight_def]
    have hprod : ∏ w ∈ S, Real.sqrt (surfaceScale x u w.val) =
        realParityWeight S x * u ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) := by
      have h1 : ∀ w : {w : InfinitePlace K // w.IsReal},
          Real.sqrt (surfaceScale x u w.val) =
            Real.sqrt (x w.val) * u ^ (1 / (2 * (Module.finrank ℚ K : ℝ))) := fun w ↦ by
        rw [surfaceScale_apply, Real.sqrt_mul ((mem_normOneSurface.mp (hD_sub hx)).1 w.val).le,
          Real.sqrt_eq_rpow (u ^ _), ← Real.rpow_mul hu_pos.le]; congr 2; ring
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, ← Real.rpow_natCast,
        ← Real.rpow_mul hu_pos.le, realParityWeight_def]; congr 2; ring
    rw [hprod, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    exact mul_le_mul_of_nonneg_right (hR_bound x hx) (Real.rpow_nonneg hu_pos.le _)
  have hnorm_chi (q : 𝓞 K ⧸ 𝔣) : ‖finiteMulChar χ.character q‖ ≤ 1 := by
    by_cases hqu : IsUnit q
    · rw [← hqu.unit_spec, finiteMulChar_coe_unit, finiteUnitChar_apply, norm_rayClassChar_val]
    · rw [MulChar.map_nonunit _ hqu, norm_zero]; exact zero_le_one
  calc ‖∑ q : 𝓞 K ⧸ 𝔣,
        (finiteMulChar χ.character q * ((realParityWeight S (surfaceScale x u) : ℂ) *
          shiftedLatticeTheta S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0
            (surfaceScale x u)) -
         finiteMulChar χ.character q *
          shiftedLatticeThetaConst S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0)‖
      ≤ ∑ q : 𝓞 K ⧸ 𝔣, ‖finiteMulChar χ.character q *
          ((realParityWeight S (surfaceScale x u) : ℂ) *
            (shiftedLatticeTheta S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0
              (surfaceScale x u) -
             shiftedLatticeThetaConst S L
              (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [mul_sub, hwt_const q, mul_sub]
    _ ≤ ∑ q : 𝓞 K ⧸ 𝔣, B * u ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) *
          (Cq q * Real.exp (-c₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [norm_mul, norm_mul]
        have hexp_le : Real.exp (-cq q * u ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤
            Real.exp (-c₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) :=
          Real.exp_le_exp.mpr (by
            have h0 := Real.rpow_nonneg hu_pos.le (Module.finrank ℚ K : ℝ)⁻¹
            nlinarith [hc₀_le q])
        have hq1 := (hbd_q q u hu x hx).trans (mul_le_mul_of_nonneg_left hexp_le (hCq q))
        have h12 := mul_le_mul hwt_scale hq1 (norm_nonneg _) (by positivity)
        calc ‖finiteMulChar χ.character q‖ * (‖(realParityWeight S (surfaceScale x u) : ℂ)‖ * _)
            ≤ 1 * _ := mul_le_mul_of_nonneg_right (hnorm_chi q) (by positivity)
          _ = _ := one_mul _
          _ ≤ _ := h12
    _ = B * (∑ q : 𝓞 K ⧸ 𝔣, Cq q) * (u ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) *
          Real.exp (-c₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ by ring
    _ ≤ B * (∑ q : 𝓞 K ⧸ 𝔣, Cq q) * (M * Real.exp (-(c₀ / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left (hM_le u hu)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ ↦ hCq q))
    _ = _ := by ring

private theorem rayClassScaleConst_eq_absNorm_div_covolume_sq (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) :
    let h𝔞f := mul_ne_zero (Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)).1 χ.conductor.finitePart_ne_bot
    rayClassScaleConst χ 𝔞 = (Ideal.absNorm χ.conductor.finitePart : ℝ) /
      ZLattice.covolume (idealLattice K
        (idealProductUnit ((𝔞 : Ideal (𝓞 K)) * χ.conductor.finitePart) h𝔞f)) ^ 2 := by
  intro h𝔞f
  rw [covolume_idealLattice, idealProductUnit, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm, map_mul, Nat.cast_mul, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast]
  have hd_pos : (0 : ℝ) < (NumberField.discr K).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hf_ne : (Ideal.absNorm χ.conductor.finitePart : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr χ.conductor.finitePart_ne_bot)
  have ha_ne : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)).1)
  have hsqrt : Real.sqrt |(NumberField.discr K : ℝ)| ^ 2 = ((NumberField.discr K).natAbs : ℝ) := by
    rw [Real.sq_sqrt (abs_nonneg _), ← Int.cast_abs, ← Int.cast_natCast, Int.abs_eq_natAbs]
  have hpow : ((2 : ℝ)⁻¹ ^ nrComplexPlaces K) ^ 2 = ((4 : ℝ) ^ nrComplexPlaces K)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, inv_pow]
  rw [mul_pow, mul_pow, mul_pow, hsqrt, hpow, rayClassScaleConst_def]
  field_simp

theorem archNorm_dualPlaceMultiplier (z₀ : Kˣ) :
    archNorm (dualPlaceMultiplier z₀) =
      (16 : ℝ) ^ nrComplexPlaces K * |(Algebra.norm ℚ (z₀ : K) : ℝ)| ^ 2 := by
  rw [archNorm_apply]
  have hsplit : ∀ w : InfinitePlace K,
      (dualPlaceMultiplier z₀ w) ^ mult w =
        ((mult w : ℝ) ^ (2 * mult w)) * (w (z₀ : K) ^ mult w) ^ 2 := fun w ↦ by
    rw [dualPlaceMultiplier_apply, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (mult w),
      pow_mul, pow_mul]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, InfinitePlace.prod_eq_abs_norm, Rat.cast_abs]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : InfinitePlace K ↦ w.IsReal)]
  have hreal : ∏ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ w.IsReal),
      (mult w : ℝ) ^ (2 * mult w) = 1 :=
    Finset.prod_eq_one fun w hw ↦ by simp [mult, (Finset.mem_filter.mp hw).2]
  have hcplx : ∏ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ w.IsReal),
      (mult w : ℝ) ^ (2 * mult w) = (16 : ℝ) ^ nrComplexPlaces K := by
    have hterm : ∀ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ w.IsReal),
        (mult w : ℝ) ^ (2 * mult w) = 16 := fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [mult, hw, ↓reduceIte]; norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    congr 1
    rw [nrComplexPlaces, Fintype.card_subtype]
    refine Finset.card_bij (fun w _ ↦ w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun w hw ↦ ⟨w, ?_, rfl⟩)
    · simpa [not_isReal_iff_isComplex] using hw
    · simpa [not_isReal_iff_isComplex] using hw
  rw [hreal, hcplx, one_mul]

/-- **Hecke Poisson transformation law for character-weighted ideal theta series**:
for prime-to ideals `𝔞, 𝔞'` and `z₀ ∈ Kˣ` with `(z₀) * 𝔞 * 𝔞' * 𝔣 * 𝔇 = 1`,
`χ(𝔞)⁻¹ Θ_χ(𝔞, surfaceScale x (c_𝔞 u⁻¹)) = √u * W(χ) * χ⁻¹(𝔞')⁻¹ * Θ_{χ⁻¹}(𝔞', ...)`. -/
theorem rayClassIdealTheta_inv (χ : PrimitiveRayClassCharacter K)
    (𝔞 𝔞' : integralIdealsPrimeTo χ.conductor) (z₀ : Kˣ)
    (hz₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
        ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 1)
    {x : realSpace K} (hx : x ∈ normOneSurface K) {u : ℝ} (hu : 0 < u) :
    ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
        rayClassIdealTheta χ 𝔞 (surfaceScale x (rayClassScaleConst χ 𝔞 * u⁻¹)) =
      (Real.sqrt u : ℂ) * rayClassRootNumber χ * ((χ⁻¹.character.onIdeals 𝔞' : ℂˣ) : ℂ)⁻¹ *
        rayClassIdealTheta χ⁻¹ 𝔞'
          (surfaceScale (surfacePart (dualPlaceMultiplier z₀) * x⁻¹)
            (rayClassScaleConst χ⁻¹ 𝔞' * u)) := by
  let 𝔪 := χ.conductor; let 𝔣 := 𝔪.finitePart; let S := 𝔪.infinitePart
  have h𝔞_cop := Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)
  have h𝔞'_cop :=
      Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞'.property)
  obtain ⟨α, hα_ne, hα_mem, hα_sub⟩ := exists_ne_zero_mem_and_sub_one_mem h𝔞_cop.1 h𝔞_cop.2
  have h𝔞f := mul_ne_zero h𝔞_cop.1 𝔪.finitePart_ne_bot
  let I_𝔞f := idealProductUnit ((𝔞 : Ideal (𝓞 K)) * 𝔣) h𝔞f
  let L := idealLattice K I_𝔞f
  let y := surfaceScale x (rayClassScaleConst χ 𝔞 * u⁻¹)
  have hc_pos : 0 < rayClassScaleConst χ 𝔞 := rayClassScaleConst_pos χ 𝔞
  have hy_pos : ∀ w, 0 < y w :=
    surfaceScale_pos (mem_normOneSurface.mp hx).1 (mul_pos hc_pos (inv_pos.mpr hu))
  have hy_norm : archNorm y = rayClassScaleConst χ 𝔞 * u⁻¹ := by
    dsimp only [y]
    rw [archNorm_surfaceScale x (mul_pos hc_pos (inv_pos.mpr hu)).le,
      (mem_normOneSurface.mp hx).2, one_mul]
  let _ : Fintype (𝓞 K ⧸ 𝔣) := quotFintype 𝔣 𝔪.finitePart_ne_bot
  let J_dual : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
      ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
      (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr z₀.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞'_cop.1))
  have hJ_dual : (J_dual : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I_𝔞f : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ]
    have hI_ne : (I_𝔞f : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := I_𝔞f.ne_zero
    have hD_ne : (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
    refine mul_right_cancel₀ hI_ne (mul_right_cancel₀ hD_ne ?_)
    have hD_inv : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K),
        mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]
    have hI_val : (I_𝔞f : FractionalIdeal (𝓞 K)⁰ K) =
        ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := by
      dsimp only [I_𝔞f, idealProductUnit]
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_mul]
    calc (J_dual : FractionalIdeal (𝓞 K)⁰ K) * (I_𝔞f : FractionalIdeal (𝓞 K)⁰ K) *
            (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)
        = FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
            ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
            ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
            (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
            (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by
          simp only [J_dual, Units.val_mk0, hI_val]; ring
      _ = 1 := hz₀
      _ = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) *
            (I_𝔞f : FractionalIdeal (𝓞 K)⁰ K)⁻¹) *
            (I_𝔞f : FractionalIdeal (𝓞 K)⁰ K) *
            (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by
          calc (1 : FractionalIdeal (𝓞 K)⁰ K)
              = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) *
                  (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)) *
                  ((I_𝔞f : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * (I_𝔞f : FractionalIdeal (𝓞 K)⁰ K)) := by
                rw [hD_inv, inv_mul_cancel₀ hI_ne, mul_one]
            _ = _ := by ring
  have hmem_Jdual (b : (𝔞' : Ideal (𝓞 K))) :
      algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K) ∈ (J_dual : FractionalIdeal (𝓞 K)⁰ K) := by
    change _ ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
      ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
    rw [mul_comm (algebraMap (𝓞 K) K (b : 𝓞 K))]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      ((FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨b.val, b.property, rfl⟩)
  have hmem_dual (b : (𝔞' : Ideal (𝓞 K))) :
      traceToEuclidean K (mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K))) ∈
        mixedDual K L := by
    rw [mixedDual_idealLattice hJ_dual, Submodule.mem_map]
    refine ⟨mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)), ?_, rfl⟩
    rw [mem_idealLattice]; exact ⟨_, hmem_Jdual b, rfl⟩
  let eDual : (𝔞' : Ideal (𝓞 K)) ≃ mixedDual K L :=
    Equiv.ofBijective
      (fun b ↦ ⟨traceToEuclidean K (mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K))),
        hmem_dual b⟩)
      ⟨fun b₁ b₂ heq ↦ Subtype.ext <| by
        have h1 := (traceToEuclidean K).injective (congrArg Subtype.val heq)
        exact IsFractionRing.injective (𝓞 K) K (mul_right_cancel₀ z₀.ne_zero
          (mixedEmbedding_injective K h1)),
      fun ⟨ξv, hξ⟩ ↦ by
        rw [mixedDual_idealLattice hJ_dual, Submodule.mem_map] at hξ
        obtain ⟨v, hv, hv_eq⟩ := hξ; rw [mem_idealLattice] at hv; obtain ⟨x₀, hx₀, rfl⟩ := hv
        have hx₀' : x₀ * (z₀ : K)⁻¹ ∈ ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
          have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀ ≤
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
                ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
            FractionalIdeal.spanSingleton_le_iff_mem.mpr hx₀
          rw [← FractionalIdeal.spanSingleton_le_iff_mem, map_mul (FractionalIdeal.spanSingleton _)]
          have hinv : FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K)⁻¹ = 1 := by
            rw [← map_mul (FractionalIdeal.spanSingleton _), mul_inv_cancel₀ z₀.ne_zero, map_one]
          calc _ ≤ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
                  ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) *
                  FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K)⁻¹ := mul_le_mul_left hle _
            _ = (FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
                  FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K)⁻¹) *
                  ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by ring
            _ = _ := by rw [hinv, one_mul]
        obtain ⟨b, hb, hbx⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hx₀'
        refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
        change traceToEuclidean K (mixedEmbedding K (algebraMap (𝓞 K) K b * (z₀ : K))) = ξv
        rw [hbx, inv_mul_cancel_right₀ z₀.ne_zero]; exact hv_eq⟩
  have hparam : dualPlaceMultiplier z₀ * y⁻¹ =
      surfaceScale (surfacePart (dualPlaceMultiplier z₀) * x⁻¹)
        (rayClassScaleConst χ⁻¹ 𝔞' * u) := by
    have hnorm_z₀ : |(Algebra.norm ℚ (z₀ : K) : ℝ)| =
        ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) * Ideal.absNorm (𝔞' : Ideal (𝓞 K)) *
          Ideal.absNorm 𝔣 * (NumberField.discr K).natAbs)⁻¹ := by
      have h1 := congrArg (fun I : FractionalIdeal (𝓞 K)⁰ K ↦ (FractionalIdeal.absNorm I : ℝ)) hz₀
      simp only [map_mul, FractionalIdeal.absNorm_one, FractionalIdeal.coeIdeal_absNorm,
        NumberField.absNorm_differentIdeal K (𝓞 K), Rat.cast_mul, Rat.cast_one,
        Rat.cast_natCast] at h1
      have hsp : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K)) : ℝ) =
          |(Algebra.norm ℚ (z₀ : K) : ℝ)| := by
        rw [FractionalIdeal.absNorm_span_singleton]; simp [Rat.cast_abs]
      rw [hsp] at h1; exact eq_inv_of_mul_eq_one_left (by linear_combination h1)
    have hnorm_prod : archNorm (dualPlaceMultiplier z₀) * (rayClassScaleConst χ 𝔞)⁻¹ =
        rayClassScaleConst χ⁻¹ 𝔞' := by
      rw [archNorm_dualPlaceMultiplier, hnorm_z₀, rayClassScaleConst_def, rayClassScaleConst_def]
      have h16 : (16 : ℝ) ^ nrComplexPlaces K = (4 : ℝ) ^ nrComplexPlaces K *
          (4 : ℝ) ^ nrComplexPlaces K := by rw [← mul_pow]; norm_num
      have hd_ne : ((NumberField.discr K).natAbs : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
      have hf_ne : (Ideal.absNorm 𝔣 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr 𝔪.finitePart_ne_bot)
      have ha_ne : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞_cop.1)
      have ha'_ne : (Ideal.absNorm (𝔞' : Ideal (𝓞 K)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞'_cop.1)
      change (16 : ℝ) ^ nrComplexPlaces K *
          (((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) * Ideal.absNorm (𝔞' : Ideal (𝓞 K)) *
            Ideal.absNorm 𝔣 * (NumberField.discr K).natAbs)⁻¹) ^ 2 *
          ((4 : ℝ) ^ nrComplexPlaces K /
            ((NumberField.discr K).natAbs * Ideal.absNorm 𝔣 *
              (Ideal.absNorm (𝔞 : Ideal (𝓞 K))) ^ 2))⁻¹ =
        (4 : ℝ) ^ nrComplexPlaces K /
          ((NumberField.discr K).natAbs * Ideal.absNorm 𝔣 *
            (Ideal.absNorm (𝔞' : Ideal (𝓞 K))) ^ 2)
      rw [h16]; field_simp
    have hdm_eq := surfaceScale_surfacePart (dualPlaceMultiplier_pos z₀)
    have hy_inv : y⁻¹ = surfaceScale x⁻¹ ((rayClassScaleConst χ 𝔞)⁻¹ * u) := by
      ext w
      simp only [y, Pi.inv_apply, surfaceScale_apply, mul_inv]
      rw [← Real.inv_rpow (mul_nonneg hc_pos.le (inv_nonneg.mpr hu.le)), mul_inv, inv_inv]
    conv_lhs => rw [← hdm_eq, hy_inv]
    ext w; simp only [Pi.mul_apply, surfaceScale_apply]
    rw [← hnorm_prod, mul_assoc (archNorm (dualPlaceMultiplier z₀)),
      Real.mul_rpow (archNorm_pos (dualPlaceMultiplier_pos z₀)).le
        (mul_nonneg (inv_nonneg.mpr hc_pos.le) hu.le)]; ring
  have hgauss_dual (b : (𝔞' : Ideal (𝓞 K))) :
      (realParityWeight S y⁻¹ : ℂ) * archGaussianOdd S y⁻¹ (eDual b : mixedSpace K) =
        realSignProd S (z₀ : K) *
          ((realParityWeight S (dualPlaceMultiplier z₀ * y⁻¹) : ℂ) *
            archGaussianOdd S (dualPlaceMultiplier z₀ * y⁻¹)
              (mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K)))) := by
    have hpoly : realParityPoly S (eDual b : mixedSpace K) =
        (∏ w ∈ S, (embedding_of_isReal w.property (z₀ : K) : ℂ)) *
          realParityPoly S (mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K))) := by
      change realParityPoly S (traceToEuclidean K
        (mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)))) = _
      rw [realParityPoly_traceToEuclidean, map_mul, mul_comm, realParityPoly_mul]
      congr 1; rw [realParityPoly_def]
      exact Finset.prod_congr rfl fun w _ ↦ rfl
    have hwt : realParityWeight S (dualPlaceMultiplier z₀ * y⁻¹) =
        (∏ w ∈ S, w.val (z₀ : K)) * realParityWeight S y⁻¹ := by
      rw [realParityWeight_def, realParityWeight_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Pi.mul_apply, Real.sqrt_mul (dualPlaceMultiplier_pos z₀ w.val).le,
        dualPlaceMultiplier_apply, mult, ite_eq_left_iff.mpr (fun h ↦ absurd w.property h),
        Nat.cast_one, one_mul, Real.sqrt_sq (apply_nonneg w.val _)]
    have harch : archGaussian y⁻¹ (eDual b : mixedSpace K) =
        archGaussian (dualPlaceMultiplier z₀ * y⁻¹)
          (mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K))) := by
      rw [archGaussian_apply, archGaussian_apply]; congr 3
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hnm (z : K) : normAtPlace w (mixedEmbedding K z) = w z := by
        by_cases hw : w.IsReal
        · rw [normAtPlace_apply_of_isReal hw]; exact norm_embedding_of_isReal hw z
        · rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp hw)]
          exact InfinitePlace.norm_embedding_eq w z
      change y⁻¹ w * normAtPlace w (traceToEuclidean K
          (mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)))) ^ 2 = _
      rw [normAtPlace_traceToEuclidean, hnm, hnm, map_mul w, Pi.mul_apply,
        dualPlaceMultiplier_apply]; ring
    have hsign_z₀ : (∏ w ∈ S, (embedding_of_isReal w.property (z₀ : K) : ℂ)) =
        realSignProd S (z₀ : K) * (∏ w ∈ S, (w.val (z₀ : K) : ℂ)) := by
      rw [realSignProd_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [← norm_embedding_of_isReal w.property, Real.norm_eq_abs, ← ofReal_mul]; congr 1
      have hr : embedding_of_isReal w.property (z₀ : K) ≠ 0 :=
        (map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr z₀.ne_zero
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
    rw [archGaussianOdd_apply, archGaussianOdd_apply, hpoly, harch, hwt, ofReal_mul, ofReal_prod,
      hsign_z₀]; ring
  have hcovol_factor :
      (ZLattice.covolume L : ℂ)⁻¹ * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) =
        (Real.sqrt u : ℂ) / (Real.sqrt (Ideal.absNorm 𝔣 : ℝ) : ℂ) := by
    have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L _
    have hf_pos : (0 : ℝ) < Ideal.absNorm 𝔣 :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔪.finitePart_ne_bot))
    have hy_val : archNorm y = (Ideal.absNorm 𝔣 : ℝ) / ZLattice.covolume L ^ 2 * u⁻¹ := by
      rw [hy_norm]; exact congrArg (· * u⁻¹) (rayClassScaleConst_eq_absNorm_div_covolume_sq χ 𝔞)
    have hpos : 0 < archNorm y := hy_norm ▸ mul_pos hc_pos (inv_pos.mpr hu)
    have hrpow : (archNorm y) ^ (-(1 / 2 : ℝ)) =
        ZLattice.covolume L * Real.sqrt u / Real.sqrt (Ideal.absNorm 𝔣 : ℝ) := by
      rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, hy_val,
        Real.sqrt_mul (div_nonneg hf_pos.le (sq_nonneg _)),
        Real.sqrt_div hf_pos.le, Real.sqrt_sq hcov_pos.le, Real.sqrt_inv]
      field_simp
    have hcp : (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) = ((archNorm y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hpos.le]; congr 1; push_cast; rfl
    rw [hcp, hrpow]; push_cast; field_simp [hcov_pos.ne']
  rw [rayClassIdealTheta_eq_sum_shifted χ 𝔞 hα_mem hα_sub hy_pos]
  have hpoiss :
      ∑ q : 𝓞 K ⧸ 𝔣, finiteMulChar χ.character q *
        ((realParityWeight S y : ℂ) *
          shiftedLatticeTheta S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 y) =
      ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ S.card *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
        ∑' b : (𝔞' : Ideal (𝓞 K)),
          (∑ q : 𝓞 K ⧸ 𝔣, finiteMulChar χ.character q *
            Complex.exp (2 * Real.pi * Complex.I *
              (mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)))
                (eDual b : mixedSpace K) : ℂ))) *
          ((realParityWeight S y⁻¹ : ℂ) * archGaussianOdd S y⁻¹ (eDual b : mixedSpace K)) := by
    have h1 : ∀ q : 𝓞 K ⧸ 𝔣,
        (realParityWeight S y : ℂ) *
          shiftedLatticeTheta S L (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 y =
        ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ S.card *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
          ∑' b : (𝔞' : Ideal (𝓞 K)),
            Complex.exp (2 * Real.pi * Complex.I *
              (mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)))
                (eDual b : mixedSpace K) : ℂ)) *
            ((realParityWeight S y⁻¹ : ℂ) * archGaussianOdd S y⁻¹ (eDual b : mixedSpace K)) := by
      intro q
      rw [realParityWeight_mul_shiftedLatticeTheta_inv S L _ 0 y hy_pos, neg_zero]
      have h0 : mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) 0 = 0 := by
        simp [← mixedInnerBilin_apply]
      rw [h0, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      congr 1
      rw [shiftedLatticeTheta_def, ← eDual.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun b ↦ ?_; rw [add_zero]; ring
    simp_rw [h1]
    have hpull :
        ∑ q : 𝓞 K ⧸ 𝔣, finiteMulChar χ.character q *
          (((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ S.card *
            (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
            ∑' b : (𝔞' : Ideal (𝓞 K)),
              Complex.exp (2 * Real.pi * Complex.I *
                (mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)))
                  (eDual b : mixedSpace K) : ℂ)) *
              ((realParityWeight S y⁻¹ : ℂ) * archGaussianOdd S y⁻¹ (eDual b : mixedSpace K))) =
        ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ S.card *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
          ∑ q : 𝓞 K ⧸ 𝔣, ∑' b : (𝔞' : Ideal (𝓞 K)),
            finiteMulChar χ.character q *
              Complex.exp (2 * Real.pi * Complex.I *
                (mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)))
                  (eDual b : mixedSpace K) : ℂ)) *
              ((realParityWeight S y⁻¹ : ℂ) * archGaussianOdd S y⁻¹ (eDual b : mixedSpace K)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← mul_assoc, mul_comm (finiteMulChar χ.character q), mul_assoc, ← tsum_mul_left]
      congr 1; refine tsum_congr fun b ↦ by ring
    rw [hpull]; congr 1
    have hsum_q (q : 𝓞 K ⧸ 𝔣) :
        Summable fun b : (𝔞' : Ideal (𝓞 K)) ↦
          finiteMulChar χ.character q *
            Complex.exp (2 * Real.pi * Complex.I *
              (mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)))
                (eDual b : mixedSpace K) : ℂ)) *
            ((realParityWeight S y⁻¹ : ℂ) * archGaussianOdd S y⁻¹ (eDual b : mixedSpace K)) := by
      have hs := (eDual.summable_iff).mpr
        (summable_shiftedLatticeTheta S (mixedDual K L) 0
          (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out))) y⁻¹
          (fun w ↦ inv_pos.mpr (hy_pos w)))
      refine (hs.mul_left (finiteMulChar χ.character q * (realParityWeight S y⁻¹ : ℂ))).congr
        fun b ↦ ?_
      simp only [Function.comp_apply, add_zero]; ring
    rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_q q)]
    refine tsum_congr fun b ↦ by rw [Finset.sum_mul]
  rw [hpoiss]
  have hinner_gs (b : (𝔞' : Ideal (𝓞 K))) :
      ∃ habz : algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)) ∈
          FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K),
        (∑ q : 𝓞 K ⧸ 𝔣, finiteMulChar χ.character q *
          Complex.exp (2 * Real.pi * Complex.I *
            (mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)))
              (eDual b : mixedSpace K) : ℂ))) =
        rayClassGaussSum χ (algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)))
          habz := by
    have habz : algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)) ∈
        FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := by
      have h1 := hmem_Jdual b
      have hI_val : (I_𝔞f : FractionalIdeal (𝓞 K)⁰ K) =
          ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := by
        dsimp only [I_𝔞f, idealProductUnit]
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_mul]
      rw [hJ_dual, FractionalIdeal.dual_eq_mul_inv ℤ ℚ, hI_val, mul_inv] at h1
      rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ]
      have hα_in : algebraMap (𝓞 K) K α ∈ ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
        (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨α, hα_mem, rfl⟩
      have hmul := FractionalIdeal.mul_mem_mul hα_in h1
      have h𝔞_ne : ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞_cop.1
      have heq_fi : ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          (FractionalIdeal.dual ℤ ℚ 1 *
            (((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
              (𝔣 : FractionalIdeal (𝓞 K)⁰ K)⁻¹)) =
          FractionalIdeal.dual ℤ ℚ 1 * (𝔣 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
        calc _ = (((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
              ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) *
              (FractionalIdeal.dual ℤ ℚ 1 * (𝔣 : FractionalIdeal (𝓞 K)⁰ K)⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ h𝔞_ne, one_mul]
      rwa [heq_fi] at hmul
    refine ⟨habz, ?_⟩
    rw [rayClassGaussSum_eq_gaussSum χ _ habz, gaussSum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    change Complex.exp (2 * Real.pi * Complex.I *
        (mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K (α * q.out)))
          (traceToEuclidean K (mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)))) :
          ℂ)) =
      traceAddChar 𝔣 (algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K))) habz q
    rw [mixedInner_mixedEmbedding_traceToEuclidean, map_mul (algebraMap (𝓞 K) K),
      show algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K q.out *
          (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)) =
        algebraMap (𝓞 K) K q.out *
          (algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K))) by ring]
    conv_rhs => rw [← Ideal.Quotient.mk_out q, traceAddChar_mk]
    simp only [Complex.ofReal_ratCast]
  rw [← mul_assoc, ← tsum_mul_left, rayClassIdealTheta, ← tsum_mul_left, ← tsum_mul_left,
    ← hparam]
  refine tsum_congr fun b ↦ ?_
  obtain ⟨habz, hgs_b⟩ := hinner_gs b
  rw [hgs_b, hgauss_dual b]
  have hid := dual_rayClassGaussSum_identity χ 𝔞 𝔞' z₀ hz₀ hα_ne hα_mem hα_sub b.property habz
  have hcov : ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
      ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ S.card * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
      rayClassGaussSum χ (algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K))) habz *
      realSignProd S (z₀ : K) =
      (Real.sqrt u : ℂ) * rayClassRootNumber χ * ((χ⁻¹.character.onIdeals 𝔞' : ℂˣ) : ℂ)⁻¹ *
        finiteMulChar χ⁻¹.character (Ideal.Quotient.mk 𝔣 (b : 𝓞 K)) := by
    have hrearr :
        ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
          ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ S.card *
            (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
          rayClassGaussSum χ (algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)))
            habz * realSignProd S (z₀ : K) =
        ((ZLattice.covolume L : ℂ)⁻¹ * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
          (((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ * (-Complex.I) ^ S.card *
            rayClassGaussSum χ (algebraMap (𝓞 K) K α * (algebraMap (𝓞 K) K (b : 𝓞 K) * (z₀ : K)))
              habz * realSignProd S (z₀ : K)) := by ring
    rw [hrearr, hcovol_factor]
    linear_combination (Real.sqrt u : ℂ) * hid
  linear_combination
    ((realParityWeight S (dualPlaceMultiplier z₀ * y⁻¹) : ℂ) *
      archGaussianOdd S (dualPlaceMultiplier z₀ * y⁻¹)
        (mixedEmbedding K (algebraMap (𝓞 K) K (b : 𝓞 K)))) *
    hcov

end TauCeti.LFunctions
