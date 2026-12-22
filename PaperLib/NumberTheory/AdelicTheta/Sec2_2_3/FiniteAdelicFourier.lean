/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Finite-Adelic Fractional Ideal Subgroups, Haar Measure, and Fourier Transform

This module develops the finite-adelic half of the global Schwartz–Bruhat space and Fourier
transform for a number field `K`:
* compact open fractional-ideal closures `finiteIdealHat K I ⊂ 𝔸ᶠ[K]` and strong approximation;
* coset-indicator decomposition of `TauCeti.localSchwartz 𝔸ᶠ[K]`;
* the canonical additive Haar measure `finiteAdelicHaar K` normalized by
  `μ_f(𝒪̂_K) = |d_K| ^ (-1/2)`, with exact measure of `Î` and finite-idele scaling law;
* the canonical locally constant unitary additive character `finiteAddChar K : AddChar 𝔸ᶠ[K] ℂ`
  trivial on `finiteIdealHat K (traceDualIdeal K 1)` and agreeing with `𝐞(Tr_{K/ℚ}(α))` on `K`;
* the finite-adelic Fourier transform `finiteAdelicFourier K` on `TauCeti.localSchwartz 𝔸ᶠ[K]`,
  with closed-form coset formula, idelic scaling law, and Fourier inversion.

## Main definitions

* `NumberField.AdelicTheta.finiteIdealHat`: the compact open closure `Î ⊂ 𝔸ᶠ[K]` of an invertible
  fractional ideal `I` of `K`.
* `NumberField.AdelicTheta.finiteAdelicHaar`: the canonical additive Haar measure `μ_f` on `𝔸ᶠ[K]`
  normalized by `μ_f(𝒪̂_K) = |d_K| ^ (-1/2)`.
* `NumberField.AdelicTheta.traceDualIdeal`: the trace dual `I^∨ = 𝔡⁻¹ I⁻¹` as an invertible
  fractional ideal.
* `NumberField.AdelicTheta.finiteAddChar`: the canonical locally constant unitary additive
  character `ψ_f : AddChar 𝔸ᶠ[K] ℂ`.
* `NumberField.AdelicTheta.finiteAdelicFourier`: the finite-adelic Fourier transform on
  `𝔸ᶠ[K] → ℂ`.

## Main results

* `NumberField.AdelicTheta.isOpen_finiteIdealHat`, `isCompact_finiteIdealHat`,
  `algebraMap_mem_finiteIdealHat_iff`, `exists_algebraMap_sub_mem_finiteIdealHat`.
* `NumberField.AdelicTheta.exists_coset_indicator_decomp_of_mem_localSchwartz`.
* `NumberField.AdelicTheta.finiteAdelicHaar_finiteIdealHat`,
  `integral_comp_mul_left_finiteAdelicHaar_eq_inv_norm`.
* `NumberField.AdelicTheta.finiteAdelicFourier_indicator_coset`,
  `finiteAdelicFourier_mem_localSchwartz`, `finiteAdelicFourier_dilate`,
  `finiteAdelicFourier_finiteAdelicFourier`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields Topology TopologicalSpace
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open scoped BigOperators ENNReal FourierTransform NNReal NumberField NumberField.AdeleRing
  Pointwise Real nonZeroDivisors

namespace NumberField.AdelicTheta

variable (K : Type*) [Field K] [NumberField K]

/-! ### Part 1: Compact open fractional-ideal closures in `𝔸ᶠ[K]` -/

/-- The compact open fractional-ideal subgroup `Î ⊂ 𝔸ᶠ[K]` attached to an invertible fractional
ideal `I` of `K`: the finite adeles `a` with `Valued.v (a v) ≤ exp (-count_v(I))` at every finite
place `v`. -/
def finiteIdealHat (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : AddSubgroup 𝔸ᶠ[K] where
  carrier := {a : 𝔸ᶠ[K] | ∀ v : HeightOneSpectrum (𝓞 K),
    Valued.v (a v) ≤ WithZero.exp (-FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K))}
  zero_mem' v := by simp
  add_mem' {a b} ha hb v := by
    rw [FiniteAdeleRing.add_apply]
    exact (Valuation.map_add _ _ _).trans (max_le (ha v) (hb v))
  neg_mem' {a} ha v := by
    change Valued.v (-(a v)) ≤ _
    rw [Valuation.map_neg]
    exact ha v

variable {K}

/-- Membership characterization for `finiteIdealHat`. -/
@[simp]
theorem mem_finiteIdealHat_iff {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {a : 𝔸ᶠ[K]} :
    a ∈ finiteIdealHat K I ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      Valued.v (a v) ≤ WithZero.exp (-FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)) :=
  Iff.rfl

/-- For the unit fractional ideal `1`, `finiteIdealHat K 1` is `integralAdeles (𝓞 K) K`. -/
@[simp]
theorem finiteIdealHat_one :
    (finiteIdealHat K 1 : Set 𝔸ᶠ[K]) = (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
  ext a
  simp only [SetLike.mem_coe, mem_finiteIdealHat_iff, mem_integralAdeles,
    mem_adicCompletionIntegers, Units.val_one, FractionalIdeal.count_one, neg_zero,
    WithZero.exp_zero]

/-- Monotonicity of `finiteIdealHat`: `J ≤ I` implies `Ĵ ⊆ Î`. -/
theorem finiteIdealHat_mono {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ I) :
    finiteIdealHat K J ≤ finiteIdealHat K I := by
  intro a ha v
  refine (ha v).trans (WithZero.exp_le_exp.mpr (neg_le_neg ?_))
  exact FractionalIdeal.count_mono K v J.ne_zero hJI

/-- Scaling `finiteIdealHat K I` by a finite idele `x` yields
`finiteIdealHat K (toFractionalIdeal x * I)`. -/
theorem mul_mem_finiteIdealHat_iff (x : 𝔸ᶠ[K]ˣ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : 𝔸ᶠ[K]) :
    (x : 𝔸ᶠ[K]) * a ∈ finiteIdealHat K (toFractionalIdeal x * I) ↔ a ∈ finiteIdealHat K I := by
  have hxval (v : HeightOneSpectrum (𝓞 K)) :
      Valued.v ((x : 𝔸ᶠ[K]) v) = WithZero.exp (-adicOrd x v) := by
    rw [adicOrd_def, neg_neg, WithZero.exp_log (valued_coe_units_apply_ne_zero x v)]
  simp only [mem_finiteIdealHat_iff, FiniteAdeleRing.mul_apply, map_mul, hxval,
    Units.val_mul, FractionalIdeal.count_mul K _ (toFractionalIdeal x).ne_zero I.ne_zero,
    count_coe_toFractionalIdeal, neg_add, WithZero.exp_add]
  refine forall_congr' fun v ↦ ?_
  have hpos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-adicOrd x v) :=
    WithZero.zero_lt_coe _
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact not_le_of_gt (mul_lt_mul_of_pos_left hlt hpos) h
  · intro h
    exact mul_le_mul' le_rfl h

/-- `finiteIdealHat K (toFractionalIdeal x)` is the image of `integralAdeles` under multiplication
by `x`. -/
theorem image_mul_integralAdeles_eq_finiteIdealHat (x : 𝔸ᶠ[K]ˣ) :
    ((x : 𝔸ᶠ[K]) * ·) '' (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) =
      (finiteIdealHat K (toFractionalIdeal x) : Set 𝔸ᶠ[K]) := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, ← mul_one (toFractionalIdeal x), mul_mem_finiteIdealHat_iff]
    simpa [← finiteIdealHat_one] using ha
  · intro hy
    refine ⟨((x⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * y, ?_, by simp [← mul_assoc]⟩
    have hy' : (x : 𝔸ᶠ[K]) * (((x⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * y) ∈
        finiteIdealHat K (toFractionalIdeal x * 1) := by
      simpa [← mul_assoc] using hy
    have hmem := (mul_mem_finiteIdealHat_iff x 1 _).mp hy'
    rwa [← SetLike.mem_coe, finiteIdealHat_one] at hmem

/-- Multiplication by a finite idele `x` maps `finiteIdealHat K I` onto
`finiteIdealHat K (toFractionalIdeal x * I)`. -/
theorem image_mul_finiteIdealHat (x : 𝔸ᶠ[K]ˣ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((x : 𝔸ᶠ[K]) * ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) =
      (finiteIdealHat K (toFractionalIdeal x * I) : Set 𝔸ᶠ[K]) := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mul_mem_finiteIdealHat_iff x I a).mpr ha
  · intro hy
    refine ⟨((x⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * y, ?_, by simp [← mul_assoc]⟩
    exact (mul_mem_finiteIdealHat_iff x I _).mp (by simpa [← mul_assoc] using hy)

/-- `finiteIdealHat K I` is open in `𝔸ᶠ[K]`. -/
theorem isOpen_finiteIdealHat (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsOpen (finiteIdealHat K I : Set 𝔸ᶠ[K]) := by
  obtain ⟨x, rfl⟩ := toFractionalIdeal_surjective (R := 𝓞 K) (K := K) I
  rw [← image_mul_integralAdeles_eq_finiteIdealHat x]
  exact (ContinuousAddEquiv.mulLeft x).toHomeomorph.isOpenMap _ (isOpen_integralAdeles (𝓞 K) K)

/-- `finiteIdealHat K I` is compact in `𝔸ᶠ[K]`. -/
theorem isCompact_finiteIdealHat (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsCompact (finiteIdealHat K I : Set 𝔸ᶠ[K]) := by
  obtain ⟨x, rfl⟩ := toFractionalIdeal_surjective (R := 𝓞 K) (K := K) I
  rw [← image_mul_integralAdeles_eq_finiteIdealHat x]
  exact (isCompact_integralAdeles (R := 𝓞 K) (K := K)).image (continuous_const.mul continuous_id)

/-- `finiteIdealHat K I` is closed in `𝔸ᶠ[K]`. -/
theorem isClosed_finiteIdealHat (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsClosed (finiteIdealHat K I : Set 𝔸ᶠ[K]) :=
  (isCompact_finiteIdealHat I).isClosed

/-- A global element `α : K` embeds into `finiteIdealHat K I` if and only if `α ∈ I`. -/
theorem algebraMap_mem_finiteIdealHat_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (α : K) :
    algebraMap K 𝔸ᶠ[K] α ∈ finiteIdealHat K I ↔ α ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  by_cases hα : α = 0
  · subst hα
    exact ⟨fun _ ↦ (I : FractionalIdeal (𝓞 K)⁰ K).zero_mem, fun _ ↦ by simp⟩
  have hmem_iff : α ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α ≤ I := by
    rw [FractionalIdeal.spanSingleton_le_iff_mem]
  have hcount_iff : FractionalIdeal.spanSingleton (𝓞 K)⁰ α ≤ I ↔
      ∀ v : HeightOneSpectrum (𝓞 K),
        FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) ≤
          FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ α) := by
    constructor
    · intro h v
      exact FractionalIdeal.count_mono K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hα) h
    · intro h
      let u := Units.mk0 α hα
      let sI : (FractionalIdeal (𝓞 K)⁰ K)ˣ := toPrincipalIdeal (𝓞 K) K u
      have hsI : (sI : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ α :=
        coe_toPrincipalIdeal u
      obtain ⟨y, hy⟩ := toFractionalIdeal_surjective (R := 𝓞 K) (K := K) (sI * I⁻¹)
      have hy_le : (toFractionalIdeal y : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
        rw [toFractionalIdeal_le_one_iff, mem_integralAdeles]
        intro v
        rw [← adicOrd_nonneg_iff, ← count_coe_toFractionalIdeal, hy, Units.val_mul,
          FractionalIdeal.count_mul K v sI.ne_zero I⁻¹.ne_zero, Units.val_inv_eq_inv_val,
          FractionalIdeal.count_inv, hsI]
        linarith [h v]
      rw [hy, Units.val_mul, Units.val_inv_eq_inv_val] at hy_le
      have hmul := mul_le_mul' hy_le (le_refl (I : FractionalIdeal (𝓞 K)⁰ K))
      rwa [mul_assoc, inv_mul_cancel₀ I.ne_zero, mul_one, one_mul, hsI] at hmul
  rw [hmem_iff, hcount_iff, mem_finiteIdealHat_iff]
  refine forall_congr' fun v ↦ ?_
  have hval : Valued.v ((algebraMap K 𝔸ᶠ[K] α) v) = v.valuation K α := by
    rw [FiniteAdeleRing.algebraMap_apply, valuedAdicCompletion_eq_valuation']
  have hval_ne : v.valuation K α ≠ 0 := by
    rwa [ne_eq, Valuation.zero_iff]
  have hcnt : FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ α) =
      -WithZero.log (v.valuation K α) := by
    have h := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K v (Units.mk0 α hα)
    rwa [coe_toPrincipalIdeal, Units.val_mk0] at h
  rw [hval, hcnt]
  conv_lhs => rw [← WithZero.exp_log hval_ne]
  rw [WithZero.exp_le_exp]
  omega

/-- Strong approximation for `finiteIdealHat K I`: every `a : 𝔸ᶠ[K]` differs from some
`algebraMap K 𝔸ᶠ[K] α` by an element of `finiteIdealHat K I`. -/
theorem exists_algebraMap_sub_mem_finiteIdealHat (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : 𝔸ᶠ[K]) :
    ∃ α : K, a - algebraMap K 𝔸ᶠ[K] α ∈ finiteIdealHat K I := by
  have hU : (fun x : 𝔸ᶠ[K] ↦ a - x) ⁻¹' (finiteIdealHat K I : Set 𝔸ᶠ[K]) ∈ 𝓝 a :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using (isOpen_finiteIdealHat I).mem_nhds (zero_mem _))
  obtain ⟨α, hα, -⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles a hU
  exact ⟨α, hα⟩

omit [NumberField K] in
/-- Helper: product of `≤ 1` invertible fractional ideals is `≤ 1`. -/
private lemma prod_units_le_one {ι : Type*} (s : Finset ι)
    (f : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hf : ∀ i ∈ s, (f i : FractionalIdeal (𝓞 K)⁰ K) ≤ 1) :
    ((∏ i ∈ s, f i : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Units.val_mul]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (mul_le_mul' ha hs).trans_eq (one_mul 1)

/-- Helper: valuation count of a finite product of prime powers. -/
private lemma count_prod_unitOfPrime_pow [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : HeightOneSpectrum (𝓞 K) → ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v
      ((∏ w ∈ S, (w.unitOfPrime K) ^ (n w) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) = if v ∈ S then (n v : ℤ) else 0 := by
  induction S using Finset.induction with
  | empty =>
    simp [FractionalIdeal.count_one]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Units.val_mul,
      FractionalIdeal.count_mul K v ((a.unitOfPrime K) ^ (n a)).ne_zero
        (∏ w ∈ s, (w.unitOfPrime K) ^ (n w)).ne_zero,
      ih, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow K v (n a) _,
      HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.count_coeIdeal K v a.ne_bot]
    by_cases hva : v = a
    · subst hva
      simp [has, Associates.count_self (Associates.irreducible_mk.mpr v.prime.irreducible)]
    · have hzero : (Associates.mk v.asIdeal).count (Associates.mk a.asIdeal).factors = 0 := by
        rw [Associates.count_eq_zero_of_ne (Associates.irreducible_mk.mpr v.prime.irreducible)
          (Associates.irreducible_mk.mpr a.prime.irreducible)]
        intro heq
        apply hva
        ext : 1
        have hassoc : Associated v.asIdeal a.asIdeal := Associates.mk_eq_mk_iff_associated.mp heq
        obtain ⟨u, hu⟩ := hassoc
        have hu1 : u = 1 := Subsingleton.elim u 1
        simpa [hu1] using hu
      simp [hva, hzero]

/-- Every neighborhood of `0` in `𝔸ᶠ[K]` contains `finiteIdealHat K I` for some nonzero integral
ideal `I` (equivalently, some `I ≤ 1`). -/
theorem exists_finiteIdealHat_subset_of_mem_nhds_zero {U : Set 𝔸ᶠ[K]} (hU : U ∈ 𝓝 (0 : 𝔸ᶠ[K])) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (I : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 ∧
      (finiteIdealHat K I : Set 𝔸ᶠ[K]) ⊆ U := by
  classical
  obtain ⟨S, n, hSn⟩ := exists_finset_forall_mem_of_mem_nhds_zero (R := 𝓞 K) (K := K) hU
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := ∏ v ∈ S, (v.unitOfPrime K) ^ (n v)
  have hI_le : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    refine prod_units_le_one S (fun v ↦ (v.unitOfPrime K) ^ (n v)) fun v _ ↦ ?_
    rw [Units.val_pow_eq_pow_val, HeightOneSpectrum.coe_unitOfPrime]
    exact pow_le_one FractionalIdeal.coeIdeal_le_one _
  refine ⟨I, hI_le, fun a ha ↦ ?_⟩
  have ha_int : a ∈ integralAdeles (𝓞 K) K := by
    rw [← SetLike.mem_coe, ← finiteIdealHat_one]
    exact finiteIdealHat_mono hI_le ha
  refine hSn a ha_int fun v hv ↦ ?_
  have h := ha v
  have hcnt : FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) = (n v : ℤ) := by
    rw [count_prod_unitOfPrime_pow S n v, ite_eq_left_iff.mpr fun h' ↦ (h' hv).elim]
  rwa [hcnt] at h

/-- The relative index of `finiteIdealHat K J` in `finiteIdealHat K I` (for `J ≤ I`) equals the
index of `J` in `I`, which is `FractionalIdeal.absNorm J / FractionalIdeal.absNorm I`. -/
theorem relIndex_finiteIdealHat {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ I) :
    ((finiteIdealHat K J).relIndex (finiteIdealHat K I) : ℚ) =
      FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) /
        FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [← relIndex_fractionalIdeal_eq_absNorm_div_absNorm hJI]
  congr 1
  let H₁ : AddSubgroup (I : Submodule (𝓞 K) K).toAddSubgroup :=
    (J : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (I : Submodule (𝓞 K) K).toAddSubgroup
  let H₂ : AddSubgroup (finiteIdealHat K I) :=
    (finiteIdealHat K J).addSubgroupOf (finiteIdealHat K I)
  let φ : (I : Submodule (𝓞 K) K).toAddSubgroup →+ finiteIdealHat K I :=
    { toFun := fun x ↦ ⟨algebraMap K 𝔸ᶠ[K] x.val,
        (algebraMap_mem_finiteIdealHat_iff I x.val).mpr x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }
  let ψ : (I : Submodule (𝓞 K) K).toAddSubgroup →+ (finiteIdealHat K I) ⧸ H₂ :=
    (QuotientAddGroup.mk' H₂).comp φ
  have hker : ψ.ker = H₁ := by
    ext x
    simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, H₁, H₂, AddSubgroup.mem_addSubgroupOf, φ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    exact algebraMap_mem_finiteIdealHat_iff J x.val
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨α, hα⟩ := exists_algebraMap_sub_mem_finiteIdealHat J a.val
    have hαI : α ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← algebraMap_mem_finiteIdealHat_iff I α]
      have hsub := sub_mem a.property (finiteIdealHat_mono hJI hα)
      simpa using hsub
    refine ⟨⟨α, hαI⟩, ?_⟩
    change QuotientAddGroup.mk (φ ⟨α, hαI⟩) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    change -(algebraMap K 𝔸ᶠ[K] α) + a.val ∈ finiteIdealHat K J
    simpa [sub_eq_add_neg, add_comm] using hα
  have heqv : ((I : Submodule (𝓞 K) K).toAddSubgroup ⧸ H₁) ≃+ ((finiteIdealHat K I) ⧸ H₂) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.index, AddSubgroup.index]
  exact Nat.card_congr heqv.toEquiv.symm

/-- Every element of `TauCeti.localSchwartz 𝔸ᶠ[K]` is a finite `ℂ`-linear combination of indicators
of cosets `algebraMap K 𝔸ᶠ[K] a + finiteIdealHat K I` with `a ∈ K` and `I` an invertible
fractional ideal. -/
theorem exists_coset_indicator_decomp_of_mem_localSchwartz {f : 𝔸ᶠ[K] → ℂ}
    (hf : f ∈ TauCeti.localSchwartz 𝔸ᶠ[K]) :
    ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : Finset K) (c : K → ℂ),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        Disjoint ((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]))
          ((algebraMap K 𝔸ᶠ[K] y + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]))) ∧
      ∀ a : 𝔸ᶠ[K], f a = ∑ x ∈ s,
        c x * (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ)) a) := by
  classical
  have hcomp : IsCompact (tsupport f) := hf.2
  have hloc : ∀ y : 𝔸ᶠ[K], ∃ Iy : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      (Iy : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 ∧
      ∀ u ∈ finiteIdealHat K Iy, f (y + u) = f y := by
    intro y
    have hopen : f ⁻¹' {f y} ∈ 𝓝 y :=
      (IsLocallyConstant.iff_isOpen_fiber_apply.mp hf.1 y).mem_nhds rfl
    have h0 : (y + ·) ⁻¹' (f ⁻¹' {f y}) ∈ 𝓝 (0 : 𝔸ᶠ[K]) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hopen)
    obtain ⟨Iy, hIy_le, hIy_sub⟩ := exists_finiteIdealHat_subset_of_mem_nhds_zero h0
    exact ⟨Iy, hIy_le, fun u hu ↦ hIy_sub hu⟩
  choose Iy hIy_le hIy_const using hloc
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun y : 𝔸ᶠ[K] ↦ (y + ·) '' (finiteIdealHat K (Iy y) : Set 𝔸ᶠ[K]))
    (fun y ↦ (Homeomorph.addLeft y).isOpenMap _ (isOpen_finiteIdealHat (Iy y)))
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, 0, zero_mem _, by simp⟩)
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := ∏ y ∈ t, Iy y
  have hI_le : ∀ y ∈ t, (I : FractionalIdeal (𝓞 K)⁰ K) ≤ Iy y := by
    intro y hy
    have hsplit : I = Iy y * ∏ z ∈ t.erase y, Iy z := (Finset.mul_prod_erase t Iy hy).symm
    rw [hsplit, Units.val_mul]
    have hprod_le : ((∏ z ∈ t.erase y, Iy z : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) ≤ 1 :=
      prod_units_le_one (t.erase y) Iy fun z _ ↦ hIy_le z
    exact mul_le_of_le_one_right' hprod_le
  have hf_const : ∀ a : 𝔸ᶠ[K], ∀ u ∈ finiteIdealHat K I, f (a + u) = f a := by
    intro a u hu
    by_cases ha : a ∈ tsupport f
    · obtain ⟨y, hyt, w, hw, rfl⟩ := Set.mem_iUnion₂.mp (ht ha)
      have h1 : f (y + w) = f y := hIy_const y w hw
      have h2 : f (y + (w + u)) = f y :=
        hIy_const y (w + u) (add_mem hw (finiteIdealHat_mono (hI_le y hyt) hu))
      rw [add_assoc, h2, h1]
    · by_cases hau : a + u ∈ tsupport f
      · obtain ⟨y, hyt, w, hw, heq⟩ := Set.mem_iUnion₂.mp (ht hau)
        dsimp only at heq
        have ha_eq : a = y + (w - u) := by
          rw [← add_sub_assoc, heq, add_sub_cancel_right]
        have h1 : f (y + w) = f y := hIy_const y w hw
        have h2 : f (y + (w - u)) = f y :=
          hIy_const y (w - u) (sub_mem hw (finiteIdealHat_mono (hI_le y hyt) hu))
        rw [← heq, ha_eq, h1, h2]
      · rw [image_eq_zero_of_notMem_tsupport ha, image_eq_zero_of_notMem_tsupport hau]
  obtain ⟨t', ht'⟩ := hcomp.elim_finite_subcover
    (fun a : 𝔸ᶠ[K] ↦ (a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]))
    (fun a ↦ (Homeomorph.addLeft a).isOpenMap _ (isOpen_finiteIdealHat I))
    (fun a _ ↦ Set.mem_iUnion.mpr ⟨a, 0, zero_mem _, by simp⟩)
  let Q := 𝔸ᶠ[K] ⧸ finiteIdealHat K I
  let qs : Finset Q := t'.image (QuotientAddGroup.mk : 𝔸ᶠ[K] → Q)
  have hrep : ∀ q : Q, ∃ x : K, (QuotientAddGroup.mk (algebraMap K 𝔸ᶠ[K] x) : Q) = q := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, hx⟩ := exists_algebraMap_sub_mem_finiteIdealHat I a
    refine ⟨x, ?_⟩
    rw [QuotientAddGroup.eq]
    simpa [sub_eq_add_neg, add_comm] using hx
  choose rep hrep_eq using hrep
  refine ⟨I, qs.image rep, fun x ↦ f (algebraMap K 𝔸ᶠ[K] x), ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Set.disjoint_left]
    rintro a ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hy
    have hq : q₁ = q₂ := by
      rw [← hrep_eq q₁, ← hrep_eq q₂, QuotientAddGroup.eq]
      have hdiff : -algebraMap K 𝔸ᶠ[K] (rep q₁) + algebraMap K 𝔸ᶠ[K] (rep q₂) = u - v := by
        have := congrArg (fun z ↦ -algebraMap K 𝔸ᶠ[K] (rep q₁) + z - v) heq
        simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using this
      rw [hdiff]
      exact sub_mem hu hv
    exact hxy (congrArg rep hq)
  · intro a
    by_cases hq : (QuotientAddGroup.mk a : Q) ∈ qs
    · set q₀ : Q := QuotientAddGroup.mk a
      have hx₀ : rep q₀ ∈ qs.image rep := Finset.mem_image_of_mem rep hq
      have hdiff : -algebraMap K 𝔸ᶠ[K] (rep q₀) + a ∈ finiteIdealHat K I := by
        rw [← QuotientAddGroup.eq, hrep_eq q₀]
      have ha_eq : algebraMap K 𝔸ᶠ[K] (rep q₀) + (-algebraMap K 𝔸ᶠ[K] (rep q₀) + a) = a := by
        abel
      have ha_mem : a ∈ (algebraMap K 𝔸ᶠ[K] (rep q₀) + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) :=
        ⟨-algebraMap K 𝔸ᶠ[K] (rep q₀) + a, hdiff, ha_eq⟩
      rw [Finset.sum_eq_single (rep q₀)]
      · rw [Set.indicator_of_mem ha_mem, mul_one, ← ha_eq, hf_const _ _ hdiff]
      · intro x hx hne
        have hnot : a ∉ (algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) := by
          rintro ⟨v, hv, heqv⟩
          obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hx
          have hqeq : q₁ = q₀ := by
            rw [← hrep_eq q₁, show q₀ = QuotientAddGroup.mk a from rfl, ← heqv, QuotientAddGroup.eq]
            simpa [add_comm, add_left_comm] using hv
          exact hne (congrArg rep hqeq)
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · intro habs; exact (habs hx₀).elim
    · have ha_not : a ∉ tsupport f := by
        intro ha
        obtain ⟨b, hbt', u, hu, rfl⟩ := Set.mem_iUnion₂.mp (ht' ha)
        apply hq
        refine Finset.mem_image.mpr ⟨b, hbt', ?_⟩
        rw [QuotientAddGroup.eq]
        simpa using hu
      rw [image_eq_zero_of_notMem_tsupport ha_not]
      symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hx
      have hnot : a ∉ (algebraMap K 𝔸ᶠ[K] (rep q₁) + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) := by
        rintro ⟨v, hv, rfl⟩
        apply hq
        have hqeq : (QuotientAddGroup.mk (algebraMap K 𝔸ᶠ[K] (rep q₁) + v) : Q) = q₁ := by
          conv_rhs => rw [← hrep_eq q₁]
          symm
          rw [QuotientAddGroup.eq]
          have hsub : -algebraMap K 𝔸ᶠ[K] (rep q₁) + (algebraMap K 𝔸ᶠ[K] (rep q₁) + v) = v := by
            abel
          rw [hsub]
          exact hv
        rwa [hqeq]
      rw [Set.indicator_of_notMem hnot, mul_zero]

/-! ### Part 2: Canonical self-dual additive Haar measure on `𝔸ᶠ[K]` -/

variable (K)

/-- `integralAdeles (𝓞 K) K` as a `PositiveCompacts` subset of `𝔸ᶠ[K]`. -/
def integralAdelesPositiveCompacts : PositiveCompacts 𝔸ᶠ[K] where
  carrier := (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])
  isCompact' := isCompact_integralAdeles
  interior_nonempty' := by
    rw [(isOpen_integralAdeles (𝓞 K) K).interior_eq]
    exact ⟨0, zero_mem _⟩

/-- The canonical additive Haar measure on `𝔸ᶠ[K]`, normalized so that
`μ_f(𝒪̂_K) = |d_K| ^ (-1/2)`. We equip `𝔸ᶠ[K]` with its Borel measurable space `borel 𝔸ᶠ[K]`. -/
def finiteAdelicHaar : @Measure 𝔸ᶠ[K] (borel 𝔸ᶠ[K]) :=
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  ENNReal.ofReal ((Real.sqrt ((discr K).natAbs : ℝ))⁻¹) •
    Measure.addHaarMeasure (integralAdelesPositiveCompacts K)

/-- `finiteAdelicHaar K` is an additive Haar measure on `(𝔸ᶠ[K], borel 𝔸ᶠ[K])`. -/
theorem isAddHaarMeasure_finiteAdelicHaar :
    let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
    @Measure.IsAddHaarMeasure 𝔸ᶠ[K] _ _ (borel 𝔸ᶠ[K]) (finiteAdelicHaar K) := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  have hpos : (0 : ℝ) < (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))))
  exact Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- `finiteAdelicHaar K` assigns measure `|d_K| ^ (-1/2)` to `integralAdeles (𝓞 K) K`. -/
@[simp]
theorem finiteAdelicHaar_integralAdeles :
    finiteAdelicHaar K (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) =
      ENNReal.ofReal ((Real.sqrt ((discr K).natAbs : ℝ))⁻¹) := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  change (ENNReal.ofReal ((Real.sqrt ((discr K).natAbs : ℝ))⁻¹) •
      Measure.addHaarMeasure (integralAdelesPositiveCompacts K))
    (integralAdelesPositiveCompacts K : Set 𝔸ᶠ[K]) = _
  rw [_root_.smul_apply, smul_eq_mul, Measure.addHaarMeasure_self, mul_one]

/-- The ratio of Haar measures of two open subgroups `J ≤ I` in `𝔸ᶠ[K]` is the index `[I : J]`. -/
private lemma addHaar_eq_relIndex_mul_of_le
    (I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (hJI : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ I) :
    finiteAdelicHaar K (finiteIdealHat K I : Set 𝔸ᶠ[K]) =
      ((finiteIdealHat K J).relIndex (finiteIdealHat K I) : ℝ≥0∞) *
        finiteAdelicHaar K (finiteIdealHat K J : Set 𝔸ᶠ[K]) := by
  classical
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  have _ : Measure.IsAddHaarMeasure (finiteAdelicHaar K) := isAddHaarMeasure_finiteAdelicHaar K
  let H : AddSubgroup (finiteIdealHat K I) :=
    (finiteIdealHat K J).addSubgroupOf (finiteIdealHat K I)
  have hne : Nat.card ((finiteIdealHat K I) ⧸ H) ≠ 0 := by
    have hidx : ((finiteIdealHat K J).relIndex (finiteIdealHat K I) : ℚ) =
        FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) /
          FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
      relIndex_finiteIdealHat hJI
    change (finiteIdealHat K J).relIndex (finiteIdealHat K I) ≠ 0
    intro h0
    rw [h0, Nat.cast_zero] at hidx
    have hJ0 : FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.absNorm_eq_zero_iff.not.mpr J.ne_zero
    have hI0 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero
    exact div_ne_zero hJ0 hI0 hidx.symm
  have _ : Finite ((finiteIdealHat K I) ⧸ H) := Nat.finite_of_card_ne_zero hne
  let _ : Fintype ((finiteIdealHat K I) ⧸ H) := Fintype.ofFinite _
  have hsurj : Function.Surjective (QuotientAddGroup.mk (s := H)) := QuotientAddGroup.mk_surjective
  choose rep hrep using hsurj
  let r : (finiteIdealHat K I) ⧸ H → 𝔸ᶠ[K] := fun q ↦ (rep q : 𝔸ᶠ[K])
  have hcover : (finiteIdealHat K I : Set 𝔸ᶠ[K]) =
      ⋃ q : (finiteIdealHat K I) ⧸ H, (r q + ·) '' (finiteIdealHat K J : Set 𝔸ᶠ[K]) := by
    ext a
    constructor
    · intro ha
      set q₀ : (finiteIdealHat K I) ⧸ H := QuotientAddGroup.mk ⟨a, ha⟩
      refine Set.mem_iUnion.mpr ⟨q₀, ?_⟩
      have hdiff : -rep q₀ + ⟨a, ha⟩ ∈ H := QuotientAddGroup.eq.mp (hrep q₀)
      refine ⟨-(r q₀) + a, hdiff, by abel_nf⟩
    · intro ha
      obtain ⟨q, u, hu, rfl⟩ := Set.mem_iUnion.mp ha
      exact add_mem (rep q).property (finiteIdealHat_mono hJI hu)
  have hdisj : Pairwise fun q₁ q₂ : (finiteIdealHat K I) ⧸ H ↦
      Disjoint ((r q₁ + ·) '' (finiteIdealHat K J : Set 𝔸ᶠ[K]))
        ((r q₂ + ·) '' (finiteIdealHat K J : Set 𝔸ᶠ[K])) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    rintro a ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    apply hne
    rw [← hrep q₁, ← hrep q₂, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    change -(r q₁) + r q₂ ∈ finiteIdealHat K J
    have hdiff : -(r q₁) + r q₂ = u - v := by
      have h1 : r q₂ + v = r q₁ + u := heq
      have h2 := congrArg (fun z ↦ -r q₁ + z - v) h1
      calc -r q₁ + r q₂ = -r q₁ + (r q₂ + v) - v := by abel
        _ = -r q₁ + (r q₁ + u) - v := h2
        _ = u - v := by abel
    rw [hdiff]
    exact sub_mem hu hv
  rw [hcover, measure_iUnion hdisj fun q ↦
    ((Homeomorph.addLeft (r q)).isOpenMap _ (isOpen_finiteIdealHat J)).measurableSet]
  have hterm (q : (finiteIdealHat K I) ⧸ H) :
      finiteAdelicHaar K ((r q + ·) '' (finiteIdealHat K J : Set 𝔸ᶠ[K])) =
        finiteAdelicHaar K (finiteIdealHat K J : Set 𝔸ᶠ[K]) := by
    have heq : (r q + ·) '' (finiteIdealHat K J : Set 𝔸ᶠ[K]) =
        ((-r q) + ·) ⁻¹' (finiteIdealHat K J : Set 𝔸ᶠ[K]) := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [add_comm, add_left_comm] using hu
      · intro hz
        exact ⟨-r q + z, hz, by abel_nf⟩
    rw [heq, MeasureTheory.measure_preimage_add]
  simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [AddSubgroup.relIndex, AddSubgroup.index, Nat.card_eq_fintype_card]

/-- Exact finite-adelic Haar measure of `finiteIdealHat K I`:
`μ_f(Î) = (absNorm I)⁻¹ * |d_K| ^ (-1/2)`. -/
theorem finiteAdelicHaar_finiteIdealHat (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    finiteAdelicHaar K (finiteIdealHat K I : Set 𝔸ᶠ[K]) =
      ENNReal.ofReal
        (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹) *
          (Real.sqrt ((discr K).natAbs : ℝ))⁻¹) := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  obtain ⟨d, a, hd0, ha⟩ :=
    FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 K)⁰ K)
  have hd_ne : algebraMap (𝓞 K) K d ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
  let dIdeal : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    toPrincipalIdeal (𝓞 K) K (Units.mk0 (algebraMap (𝓞 K) K d) hd_ne)
  have hdIdeal_coe : (dIdeal : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d) :=
    coe_toPrincipalIdeal _
  have hd_le_one : (dIdeal : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [hdIdeal_coe, FractionalIdeal.spanSingleton_le_iff_mem]
    exact ⟨d, trivial, rfl⟩
  have hdI_eq : ((dIdeal * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (a : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [Units.val_mul, hdIdeal_coe, ha, ← mul_assoc,
      ← map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰), mul_inv_cancel₀ hd_ne, map_one, one_mul]
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := dIdeal * I
  have hJI : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ I := by
    rw [Units.val_mul]
    exact mul_le_of_le_one_left' hd_le_one
  have hJ1 : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
    rw [Units.val_one, hdI_eq]
    exact FractionalIdeal.coeIdeal_le_one
  have hμI := addHaar_eq_relIndex_mul_of_le K I J hJI
  have hμ1 := addHaar_eq_relIndex_mul_of_le K 1 J hJ1
  rw [finiteIdealHat_one, finiteAdelicHaar_integralAdeles] at hμ1
  have hidxI : ((finiteIdealHat K J).relIndex (finiteIdealHat K I) : ℝ) =
      (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) /
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    exact_mod_cast relIndex_finiteIdealHat hJI
  have hidx1 : ((finiteIdealHat K J).relIndex (finiteIdealHat K 1) : ℝ) =
      (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    have h := relIndex_finiteIdealHat hJ1
    rw [Units.val_one, FractionalIdeal.absNorm_one, div_one] at h
    exact_mod_cast h
  have hJpos : (0 : ℝ) < FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) := by
    have hne : FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.absNorm_eq_zero_iff.not.mpr J.ne_zero
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg J.val) (Ne.symm hne)
  have hIpos : (0 : ℝ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
    have hne : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.val) (Ne.symm hne)
  have hidx1_eq : ((finiteIdealHat K J).relIndex (finiteIdealHat K 1) : ℝ≥0∞) =
      ENNReal.ofReal (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    rw [← hidx1, ENNReal.ofReal_natCast]
  have hidxI_eq : ((finiteIdealHat K J).relIndex (finiteIdealHat K I) : ℝ≥0∞) =
      ENNReal.ofReal ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) /
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) := by
    rw [← hidxI, ENNReal.ofReal_natCast]
  rw [hidx1_eq] at hμ1
  have hJmeas : finiteAdelicHaar K (finiteIdealHat K J : Set 𝔸ᶠ[K]) =
      ENNReal.ofReal (((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹) *
        (Real.sqrt ((discr K).natAbs : ℝ))⁻¹) := by
    have h1 := congrArg
      (ENNReal.ofReal ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹) * ·) hμ1
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hJpos.le), ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hJpos.le), inv_mul_cancel₀ hJpos.ne',
      ENNReal.ofReal_one, one_mul] at h1
    exact h1.symm
  rw [hμI, hidxI_eq, hJmeas, ← ENNReal.ofReal_mul (div_nonneg hJpos.le hIpos.le)]
  congr 1
  field_simp [hJpos.ne', hIpos.ne']

/-- The finite-adelic norm of a finite idele `x` equals
`(FractionalIdeal.absNorm (toFractionalIdeal x))⁻¹`. -/
theorem finprod_norm_eq_inv_absNorm_toFractionalIdeal (x : 𝔸ᶠ[K]ˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(x : 𝔸ᶠ[K]) v‖) =
      ((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) : ℝ))⁻¹ := by
  have hfactor (v : HeightOneSpectrum (𝓞 K)) :
      ‖(x : 𝔸ᶠ[K]) v‖ = (v.asIdeal.absNorm : ℝ) ^ (-adicOrd x v) := by
    rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v (coe_units_apply_ne_zero x v),
      adicOrd_def, neg_neg]
  have hnorm_absNorm :
      (FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), (v.asIdeal.absNorm : ℝ) ^ adicOrd x v := by
    let φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* ℝˣ :=
      { toFun := fun I ↦ Units.mk0 (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
          (by exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero)
        map_one' := by ext; simp
        map_mul' := fun I J ↦ by ext; simp }
    have hφ : (φ (toFractionalIdeal x) : ℝ) =
        ((Units.coeHom ℝ).comp φ)
          (∏ᶠ v : HeightOneSpectrum (𝓞 K), (v.unitOfPrime K) ^ adicOrd x v) := by
      rw [toFractionalIdeal_apply]
      rfl
    rw [MonoidHom.map_finprod ((Units.coeHom ℝ).comp φ)
      (hasFiniteMulSupport_unitOfPrime_zpow_adicOrd x)] at hφ
    simpa [φ, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
      FractionalIdeal.coeIdeal_absNorm] using hφ
  rw [finprod_congr hfactor, hnorm_absNorm, ← finprod_inv_distrib]
  refine finprod_congr fun v ↦ ?_
  rw [zpow_neg]

/-- Multiplication by a finite idele `x` scales `finiteAdelicHaar K` by
`FractionalIdeal.absNorm (toFractionalIdeal x)`. -/
theorem map_mul_left_finiteAdelicHaar (x : 𝔸ᶠ[K]ˣ) :
    let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
    Measure.map ((x : 𝔸ᶠ[K]) * ·) (finiteAdelicHaar K) =
      ENNReal.ofReal ((FractionalIdeal.absNorm
        (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) • finiteAdelicHaar K := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  have _ : Measure.IsAddHaarMeasure (finiteAdelicHaar K) := isAddHaarMeasure_finiteAdelicHaar K
  have hreg : Measure.Regular (finiteAdelicHaar K) :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  let e : 𝔸ᶠ[K] ≃ₜ 𝔸ᶠ[K] := (ContinuousAddEquiv.mulLeft x).toHomeomorph
  have he_coe : (e : 𝔸ᶠ[K] → 𝔸ᶠ[K]) = ((x : 𝔸ᶠ[K]) * ·) := rfl
  have hmap_add : Measure.IsAddLeftInvariant (Measure.map e (finiteAdelicHaar K)) := by
    refine ⟨fun a ↦ ?_⟩
    have hmeas1 : Measurable (fun y : 𝔸ᶠ[K] ↦ a + y) :=
      (continuous_const.add continuous_id).measurable
    have hmeas2 : Measurable (fun y : 𝔸ᶠ[K] ↦ ((x⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * a + y) :=
      (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hmeas1 e.continuous.measurable]
    have hcomp : (fun y : 𝔸ᶠ[K] ↦ a + y) ∘ e =
        e ∘ (fun y : 𝔸ᶠ[K] ↦ ((x⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * a + y) := by
      ext y; simp [he_coe, mul_add, ← mul_assoc]
    rw [hcomp, ← Measure.map_map e.continuous.measurable hmeas2,
      MeasureTheory.map_add_left_eq_self]
  have hmap_reg : Measure.Regular (Measure.map e (finiteAdelicHaar K)) :=
    Measure.Regular.map e
  have huniq := Measure.isAddLeftInvariant_eq_smul_of_regular
    (Measure.map e (finiteAdelicHaar K)) (finiteAdelicHaar K)
  set S : Set 𝔸ᶠ[K] := (finiteIdealHat K (toFractionalIdeal x) : Set 𝔸ᶠ[K])
  have hS_meas : MeasurableSet S := (isOpen_finiteIdealHat _).measurableSet
  have hpre : e ⁻¹' S = (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
    ext y
    change (x : 𝔸ᶠ[K]) * y ∈ finiteIdealHat K (toFractionalIdeal x) ↔ _
    rw [← mul_one (toFractionalIdeal x), mul_mem_finiteIdealHat_iff, ← SetLike.mem_coe,
      finiteIdealHat_one]
  have hlhs : Measure.map e (finiteAdelicHaar K) S =
      ENNReal.ofReal ((Real.sqrt ((discr K).natAbs : ℝ))⁻¹) := by
    rw [Measure.map_apply e.continuous.measurable hS_meas, hpre, finiteAdelicHaar_integralAdeles]
  have hS_val : finiteAdelicHaar K S =
      ENNReal.ofReal (((FractionalIdeal.absNorm
        (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹) *
          (Real.sqrt ((discr K).natAbs : ℝ))⁻¹) :=
    finiteAdelicHaar_finiteIdealHat K (toFractionalIdeal x)
  have hIpos : (0 : ℝ) <
      FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) := by
    have hne := FractionalIdeal.absNorm_eq_zero_iff.not.mpr (toFractionalIdeal x).ne_zero
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm hne)
  have hDpos : (0 : ℝ) < (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))))
  have hS_ne0 : finiteAdelicHaar K S ≠ 0 := by
    rw [hS_val]; exact (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hIpos) hDpos)).ne'
  have hS_neTop : finiteAdelicHaar K S ≠ ∞ := by
    rw [hS_val]; exact ENNReal.ofReal_ne_top
  have hscalar : (Measure.addHaarScalarFactor (Measure.map e (finiteAdelicHaar K))
      (finiteAdelicHaar K) : ℝ≥0∞) =
      ENNReal.ofReal
        (FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    have heval := congrArg (fun μ : Measure 𝔸ᶠ[K] ↦ μ S) huniq
    rw [hlhs, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul] at heval
    have hrhs : ENNReal.ofReal (FractionalIdeal.absNorm
        (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * finiteAdelicHaar K S =
        ENNReal.ofReal ((Real.sqrt ((discr K).natAbs : ℝ))⁻¹) := by
      rw [hS_val, ← ENNReal.ofReal_mul hIpos.le]
      congr 1; field_simp [hIpos.ne']
    exact (ENNReal.mul_left_inj hS_ne0 hS_neTop).mp (heval.symm.trans hrhs.symm)
  change Measure.map e (finiteAdelicHaar K) = _
  rw [huniq]
  ext s _
  simp only [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul, hscalar]

/-- Change-of-variables formula for multiplication by a finite idele `x` under
`finiteAdelicHaar K`. -/
theorem integral_comp_mul_left_finiteAdelicHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝔸ᶠ[K] → E) (x : 𝔸ᶠ[K]ˣ) :
    let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
    ∫ a, f ((x : 𝔸ᶠ[K]) * a) ∂(finiteAdelicHaar K) =
      ((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) •
        ∫ a, f a ∂(finiteAdelicHaar K) := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  let e : 𝔸ᶠ[K] ≃ₜ 𝔸ᶠ[K] := (ContinuousAddEquiv.mulLeft x).toHomeomorph
  have h := e.measurableEmbedding.integral_map (μ := finiteAdelicHaar K) f
  have hmap : Measure.map e (finiteAdelicHaar K) =
      ENNReal.ofReal ((FractionalIdeal.absNorm
        (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) • finiteAdelicHaar K :=
    map_mul_left_finiteAdelicHaar K x
  rw [hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (by exact_mod_cast FractionalIdeal.absNorm_nonneg _)] at h
  exact h.symm

/-- Change-of-variables formula for multiplication by a finite idele `x` expressed via the
finite-adelic norm: `∫ a, f (x * a) dμ_f = (∏ᶠ v, ‖x_v‖)⁻¹ • ∫ a, f a dμ_f`. -/
theorem integral_comp_mul_left_finiteAdelicHaar_eq_inv_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : 𝔸ᶠ[K] → E) (x : 𝔸ᶠ[K]ˣ) :
    let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
    ∫ a, f ((x : 𝔸ᶠ[K]) * a) ∂(finiteAdelicHaar K) =
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(x : 𝔸ᶠ[K]) v‖)⁻¹ •
        ∫ a, f a ∂(finiteAdelicHaar K) := by
  rw [integral_comp_mul_left_finiteAdelicHaar,
    finprod_norm_eq_inv_absNorm_toFractionalIdeal, inv_inv]

/-! ### Part 3: Standard global additive character and finite-adelic Fourier transform -/

/-- The trace dual `I^∨ = FractionalIdeal.dual ℤ ℚ I` of an invertible fractional ideal `I`,
as an invertible fractional ideal. -/
def traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.dualEquiv ℤ ℚ I

@[simp]
theorem coe_traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  FractionalIdeal.coe_dualEquiv ℤ ℚ I

/-- Biduality of `traceDualIdeal`: `(I^∨)^∨ = I`. -/
@[simp]
theorem traceDualIdeal_traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceDualIdeal K (traceDualIdeal K I) = I :=
  FractionalIdeal.dualEquiv_dualEquiv ℤ ℚ I

/-- For every `α ∈ FractionalIdeal.dual ℤ ℚ 1`, `Tr_{K/ℚ}(α) ∈ ℤ`, hence
`𝐞 (Tr_{K/ℚ}(α)) = 1`. -/
theorem fourierChar_trace_eq_one_of_mem_inverseDifferent {α : K}
    (hα : α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) :
    (𝐞 ((Algebra.trace ℚ K α : ℚ) : ℝ) : ℂ) = 1 := by
  obtain ⟨n, hn⟩ := FractionalIdeal.trace_mem_range_of_mem_dual_one hα
  have htr : ((Algebra.trace ℚ K α : ℚ) : ℝ) = (n : ℝ) := by
    have : Algebra.trace ℚ K α = (n : ℚ) := by simpa using hn.symm
    rw [this]; push_cast; rfl
  rw [htr, Real.fourierChar_apply]
  have : ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- Underlying function of `finiteAddChar K`. -/
private def finiteAddCharFun (a : 𝔸ᶠ[K]) : ℂ :=
  (𝐞 ((Algebra.trace ℚ K
    (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) a).choose : ℚ) : ℝ) : ℂ)

/-- The canonical locally constant unitary additive character `ψ_f : AddChar 𝔸ᶠ[K] ℂ`, defined by
choosing any `α ∈ K` with `a - algebraMap K 𝔸ᶠ[K] α ∈ finiteIdealHat K (traceDualIdeal K 1)` and
setting `ψ_f(a) = 𝐞(Tr_{K/ℚ}(α))`. -/
def finiteAddChar : AddChar 𝔸ᶠ[K] ℂ :=
  AddChar.mk (finiteAddCharFun K)
    (by
      dsimp only [finiteAddCharFun]
      have hα :=
        (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) (0 : 𝔸ᶠ[K])).choose_spec
      have hmem :
          (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) (0 : 𝔸ᶠ[K])).choose ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← Units.val_one, ← coe_traceDualIdeal, ← algebraMap_mem_finiteIdealHat_iff]
        simpa using neg_mem hα
      exact fourierChar_trace_eq_one_of_mem_inverseDifferent K hmem)
    (by
      intro a b
      dsimp only [finiteAddCharFun]
      set α := (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) a).choose
      set β := (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) b).choose
      set γ := (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) (a + b)).choose
      have hα : a - algebraMap K 𝔸ᶠ[K] α ∈ finiteIdealHat K (traceDualIdeal K 1) :=
        (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) a).choose_spec
      have hβ : b - algebraMap K 𝔸ᶠ[K] β ∈ finiteIdealHat K (traceDualIdeal K 1) :=
        (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) b).choose_spec
      have hγ : a + b - algebraMap K 𝔸ᶠ[K] γ ∈ finiteIdealHat K (traceDualIdeal K 1) :=
        (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) (a + b)).choose_spec
      have hdiff_hat : algebraMap K 𝔸ᶠ[K] (γ - (α + β)) ∈
          finiteIdealHat K (traceDualIdeal K 1) := by
        have h1 := sub_mem (add_mem hα hβ) hγ
        have h2 : (a - algebraMap K 𝔸ᶠ[K] α) + (b - algebraMap K 𝔸ᶠ[K] β) -
            (a + b - algebraMap K 𝔸ᶠ[K] γ) = algebraMap K 𝔸ᶠ[K] (γ - (α + β)) := by
          rw [map_sub, map_add]; abel
        rwa [h2] at h1
      have hdiff : γ - (α + β) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← Units.val_one, ← coe_traceDualIdeal]
        exact (algebraMap_mem_finiteIdealHat_iff (traceDualIdeal K 1) _).mp hdiff_hat
      have h1 := fourierChar_trace_eq_one_of_mem_inverseDifferent K hdiff
      have htr : ((Algebra.trace ℚ K γ : ℚ) : ℝ) =
          ((Algebra.trace ℚ K (γ - (α + β)) : ℚ) : ℝ) +
            (((Algebra.trace ℚ K α : ℚ) : ℝ) + ((Algebra.trace ℚ K β : ℚ) : ℝ)) := by
        rw [map_sub, map_add]; push_cast; ring
      rw [htr, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Circle.coe_mul, Circle.coe_mul,
        h1, one_mul])

private lemma finiteAddChar_apply_eq (a : 𝔸ᶠ[K]) :
    finiteAddChar K a = finiteAddCharFun K a := rfl

/-- On diagonal elements `algebraMap K 𝔸ᶠ[K] α`, `finiteAddChar K` equals `𝐞(Tr_{K/ℚ}(α))`. -/
@[simp]
theorem finiteAddChar_algebraMap (α : K) :
    finiteAddChar K (algebraMap K 𝔸ᶠ[K] α) = (𝐞 ((Algebra.trace ℚ K α : ℚ) : ℝ) : ℂ) := by
  rw [finiteAddChar_apply_eq]
  dsimp only [finiteAddCharFun]
  set β := (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1)
    (algebraMap K 𝔸ᶠ[K] α)).choose
  have hβ : algebraMap K 𝔸ᶠ[K] α - algebraMap K 𝔸ᶠ[K] β ∈
      finiteIdealHat K (traceDualIdeal K 1) :=
    (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1)
      (algebraMap K 𝔸ᶠ[K] α)).choose_spec
  have hdiff : β - α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← Units.val_one, ← coe_traceDualIdeal, ← algebraMap_mem_finiteIdealHat_iff, map_sub]
    simpa using neg_mem hβ
  have h1 := fourierChar_trace_eq_one_of_mem_inverseDifferent K hdiff
  have htr : ((Algebra.trace ℚ K β : ℚ) : ℝ) =
      ((Algebra.trace ℚ K (β - α) : ℚ) : ℝ) + ((Algebra.trace ℚ K α : ℚ) : ℝ) := by
    rw [map_sub]; push_cast; ring
  rw [htr, AddChar.map_add_eq_mul, Circle.coe_mul, h1, one_mul]

/-- `finiteAddChar K` is trivial on `finiteIdealHat K (traceDualIdeal K 1)`. -/
theorem finiteAddChar_eq_one_of_mem_inverseDifferent {a : 𝔸ᶠ[K]}
    (ha : a ∈ finiteIdealHat K (traceDualIdeal K 1)) :
    finiteAddChar K a = 1 := by
  rw [finiteAddChar_apply_eq]
  dsimp only [finiteAddCharFun]
  set β := (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) a).choose
  have hβ : a - algebraMap K 𝔸ᶠ[K] β ∈ finiteIdealHat K (traceDualIdeal K 1) :=
    (exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K 1) a).choose_spec
  have hmem : β ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← Units.val_one, ← coe_traceDualIdeal, ← algebraMap_mem_finiteIdealHat_iff]
    simpa using sub_mem ha hβ
  exact fourierChar_trace_eq_one_of_mem_inverseDifferent K hmem

/-- `finiteAddChar K` is unitary: `‖finiteAddChar K a‖ = 1` for all `a : 𝔸ᶠ[K]`. -/
@[simp]
theorem norm_finiteAddChar (a : 𝔸ᶠ[K]) : ‖finiteAddChar K a‖ = 1 := by
  rw [finiteAddChar_apply_eq]
  dsimp only [finiteAddCharFun]
  exact Circle.norm_coe _

/-- `finiteAddChar K` is locally constant (hence continuous). -/
theorem isLocallyConstant_finiteAddChar : IsLocallyConstant (finiteAddChar K) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have hnhds : (fun b : 𝔸ᶠ[K] ↦ b - a) ⁻¹'
      (finiteIdealHat K (traceDualIdeal K 1) : Set 𝔸ᶠ[K]) ∈ 𝓝 a :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using (isOpen_finiteIdealHat (traceDualIdeal K 1)).mem_nhds (zero_mem _))
  filter_upwards [hnhds] with b hb
  have heq : b = a + (b - a) := by abel
  rw [heq, AddChar.map_add_eq_mul, finiteAddChar_eq_one_of_mem_inverseDifferent K hb, mul_one]

/-- `finiteAddChar K` is continuous. -/
theorem continuous_finiteAddChar : Continuous (finiteAddChar K) :=
  (isLocallyConstant_finiteAddChar K).continuous

/-- Orthogonality of `finiteAddChar K` on `finiteIdealHat K I`: `y ↦ finiteAddChar K (x * y)` is
trivial on `finiteIdealHat K I` if and only if `y ∈ finiteIdealHat K (traceDualIdeal K I)`. -/
theorem forall_finiteAddChar_mul_eq_one_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : 𝔸ᶠ[K]) :
    (∀ x ∈ finiteIdealHat K I, finiteAddChar K (x * y) = 1) ↔
      y ∈ finiteIdealHat K (traceDualIdeal K I) := by
  constructor
  · intro h
    obtain ⟨β, hβ⟩ := exists_algebraMap_sub_mem_finiteIdealHat (traceDualIdeal K I) y
    suffices hβ_mem : β ∈ (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) by
      have hy_eq : y = algebraMap K 𝔸ᶠ[K] β + (y - algebraMap K 𝔸ᶠ[K] β) := by abel
      rw [hy_eq]
      exact add_mem ((algebraMap_mem_finiteIdealHat_iff _ _).mpr hβ_mem) hβ
    rw [coe_traceDualIdeal, FractionalIdeal.mem_dual I.ne_zero]
    intro a ha
    have ha_hat : algebraMap K 𝔸ᶠ[K] a ∈ finiteIdealHat K I :=
      (algebraMap_mem_finiteIdealHat_iff I a).mpr ha
    have hxy_one : finiteAddChar K (algebraMap K 𝔸ᶠ[K] a * y) = 1 := h _ ha_hat
    have hprod_inv : algebraMap K 𝔸ᶠ[K] a * (y - algebraMap K 𝔸ᶠ[K] β) ∈
        finiteIdealHat K (traceDualIdeal K 1) := by
      intro v
      rw [FiniteAdeleRing.mul_apply, map_mul]
      have h3 := mul_le_mul' (ha_hat v) (hβ v)
      rw [← WithZero.exp_add] at h3
      refine h3.trans_eq ?_
      congr 1
      rw [traceDualIdeal, FractionalIdeal.dualEquiv_eq_mul_inv, Units.val_mul,
        FractionalIdeal.count_mul K v (FractionalIdeal.dualEquiv ℤ ℚ 1).ne_zero I⁻¹.ne_zero,
        Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, traceDualIdeal]
      ring
    have hsplit : algebraMap K 𝔸ᶠ[K] a * y =
        algebraMap K 𝔸ᶠ[K] (a * β) + algebraMap K 𝔸ᶠ[K] a * (y - algebraMap K 𝔸ᶠ[K] β) := by
      rw [map_mul]; ring
    rw [hsplit, AddChar.map_add_eq_mul, finiteAddChar_algebraMap,
      finiteAddChar_eq_one_of_mem_inverseDifferent K hprod_inv, mul_one] at hxy_one
    rw [Real.fourierChar_apply, Complex.exp_eq_one_iff] at hxy_one
    obtain ⟨n, hn⟩ := hxy_one
    have hn_real : ((Algebra.trace ℚ K (a * β) : ℚ) : ℝ) = (n : ℝ) := by
      have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (((Algebra.trace ℚ K (a * β) : ℚ) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
          (n : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hn
      have h2 : (((Algebra.trace ℚ K (a * β) : ℚ) : ℝ) : ℂ) = (n : ℂ) :=
        mul_right_cancel₀ hpi h1
      exact_mod_cast h2
    refine ⟨n, ?_⟩
    rw [Algebra.traceForm_apply, mul_comm β a]
    exact_mod_cast hn_real.symm
  · intro hy x hx
    apply finiteAddChar_eq_one_of_mem_inverseDifferent K
    intro v
    rw [FiniteAdeleRing.mul_apply, map_mul]
    have h3 := mul_le_mul' (hx v) (hy v)
    rw [← WithZero.exp_add] at h3
    refine h3.trans_eq ?_
    congr 1
    rw [traceDualIdeal, FractionalIdeal.dualEquiv_eq_mul_inv, Units.val_mul,
      FractionalIdeal.count_mul K v (FractionalIdeal.dualEquiv ℤ ℚ 1).ne_zero I⁻¹.ne_zero,
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, traceDualIdeal]
    ring

/-- The finite-adelic Fourier transform on `𝔸ᶠ[K] → ℂ`:
`finiteAdelicFourier K f y = ∫ x, finiteAddChar K (x * y) * f x ∂(finiteAdelicHaar K)`. -/
def finiteAdelicFourier (f : 𝔸ᶠ[K] → ℂ) (y : 𝔸ᶠ[K]) : ℂ :=
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  ∫ x, finiteAddChar K (x * y) * f x ∂(finiteAdelicHaar K)

theorem finiteAdelicFourier_apply (f : 𝔸ᶠ[K] → ℂ) (y : 𝔸ᶠ[K]) :
    let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
    finiteAdelicFourier K f y = ∫ x, finiteAddChar K (x * y) * f x ∂(finiteAdelicHaar K) := by
  unfold finiteAdelicFourier
  rfl

/-- Closed-form finite-adelic Fourier transform of a coset indicator `1_{a + Î}`:
`𝓕_f(1_{a + Î})(y) = μ_f(Î) · ψ_f(a y) · 1_{Î^∨}(y)`. -/
theorem finiteAdelicFourier_indicator_coset (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a y : 𝔸ᶠ[K]) :
    finiteAdelicFourier K
        (((a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator (fun _ ↦ (1 : ℂ))) y =
      ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
        (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) * finiteAddChar K (a * y)) *
        (finiteIdealHat K (traceDualIdeal K I) : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ)) y := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  have _ : Measure.IsAddHaarMeasure (finiteAdelicHaar K) := isAddHaarMeasure_finiteAdelicHaar K
  rw [finiteAdelicFourier_apply]
  have hshift : ∫ x, finiteAddChar K (x * y) *
      (((a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator (fun _ ↦ (1 : ℂ)) x)
      ∂(finiteAdelicHaar K) =
      ∫ x, finiteAddChar K ((a + x) * y) *
        ((finiteIdealHat K I : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ)) x)
      ∂(finiteAdelicHaar K) := by
    rw [← MeasureTheory.integral_add_left_eq_self (μ := finiteAdelicHaar K) _ a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    congr 1
    by_cases hx : x ∈ (finiteIdealHat K I : Set 𝔸ᶠ[K])
    · have hax : a + x ∈ (a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) := ⟨x, hx, rfl⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hax]
    · have hnot : a + x ∉ (a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) := by
        rintro ⟨u, hu, heq⟩; exact hx (add_left_cancel heq ▸ hu)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot]
  rw [hshift]
  have hfactor : ∀ x, finiteAddChar K ((a + x) * y) *
      ((finiteIdealHat K I : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ)) x) =
      finiteAddChar K (a * y) *
        ((finiteIdealHat K I : Set 𝔸ᶠ[K]).indicator (fun x ↦ finiteAddChar K (x * y)) x) := by
    intro x
    by_cases hx : x ∈ (finiteIdealHat K I : Set 𝔸ᶠ[K])
    · simp [hx, add_mul, AddChar.map_add_eq_mul]
    · simp [hx]
  simp_rw [hfactor]
  rw [integral_const_mul, integral_indicator (isOpen_finiteIdealHat I).measurableSet]
  by_cases hy : y ∈ finiteIdealHat K (traceDualIdeal K I)
  · rw [Set.indicator_of_mem hy, mul_one]
    have hconst : Set.EqOn (fun x ↦ finiteAddChar K (x * y)) (fun _ ↦ (1 : ℂ))
        (finiteIdealHat K I : Set 𝔸ᶠ[K]) :=
      fun x hx ↦ (forall_finiteAddChar_mul_eq_one_iff K I y).mpr hy x hx
    rw [setIntegral_congr_fun (isOpen_finiteIdealHat I).measurableSet hconst,
      setIntegral_const, Complex.real_smul, mul_one, Measure.real_def,
      finiteAdelicHaar_finiteIdealHat K I, ENNReal.toReal_ofReal (by
        have hI : (0 : ℝ) ≤ FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
          exact_mod_cast FractionalIdeal.absNorm_nonneg I.val
        positivity)]
    ring
  · rw [Set.indicator_of_notMem hy, mul_zero]
    have hnotall : ¬ ∀ x ∈ finiteIdealHat K I, finiteAddChar K (x * y) = 1 :=
      mt (forall_finiteAddChar_mul_eq_one_iff K I y).mp hy
    push Not at hnotall
    obtain ⟨u, huI, hu_ne⟩ := hnotall
    have hint_eq : ∫ x in (finiteIdealHat K I : Set 𝔸ᶠ[K]), finiteAddChar K (x * y)
        ∂(finiteAdelicHaar K) =
        finiteAddChar K (u * y) *
          ∫ x in (finiteIdealHat K I : Set 𝔸ᶠ[K]), finiteAddChar K (x * y)
          ∂(finiteAdelicHaar K) := by
      rw [← integral_indicator (isOpen_finiteIdealHat I).measurableSet]
      conv_lhs =>
        rw [← MeasureTheory.integral_add_left_eq_self (μ := finiteAdelicHaar K) _ u]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hmem_iff : u + x ∈ (finiteIdealHat K I : Set 𝔸ᶠ[K]) ↔
          x ∈ (finiteIdealHat K I : Set 𝔸ᶠ[K]) :=
        ⟨fun h ↦ by simpa using sub_mem h huI, fun h ↦ add_mem huI h⟩
      by_cases hx : x ∈ (finiteIdealHat K I : Set 𝔸ᶠ[K])
      · rw [Set.indicator_of_mem (hmem_iff.mpr hx), Set.indicator_of_mem hx, add_mul,
          AddChar.map_add_eq_mul]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hx), Set.indicator_of_notMem hx, mul_zero]
    have hzero : ∫ x in (finiteIdealHat K I : Set 𝔸ᶠ[K]), finiteAddChar K (x * y)
        ∂(finiteAdelicHaar K) = 0 := by
      have h1 : (finiteAddChar K (u * y) - 1) *
          ∫ x in (finiteIdealHat K I : Set 𝔸ᶠ[K]), finiteAddChar K (x * y)
          ∂(finiteAdelicHaar K) = 0 := by
        rw [sub_mul, one_mul, ← hint_eq, sub_self]
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hu_ne)
    rw [hzero, mul_zero]

/-- `finiteAdelicFourier K` preserves `TauCeti.localSchwartz 𝔸ᶠ[K]`. -/
theorem finiteAdelicFourier_mem_localSchwartz {f : 𝔸ᶠ[K] → ℂ}
    (hf : f ∈ TauCeti.localSchwartz 𝔸ᶠ[K]) :
    finiteAdelicFourier K f ∈ TauCeti.localSchwartz 𝔸ᶠ[K] := by
  classical
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  have _ : Measure.IsAddHaarMeasure (finiteAdelicHaar K) := isAddHaarMeasure_finiteAdelicHaar K
  obtain ⟨I, s, c, _, hdecomp⟩ := exists_coset_indicator_decomp_of_mem_localSchwartz hf
  have hfn : finiteAdelicFourier K f =
      ∑ x ∈ s, c x • finiteAdelicFourier K
        (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) := by
    ext y
    rw [Finset.sum_apply, finiteAdelicFourier_apply]
    simp_rw [hdecomp, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, finiteAdelicFourier_apply]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by ring)
    · intro x _
      have hterm : (fun a : 𝔸ᶠ[K] ↦ finiteAddChar K (a * y) *
          (c x * (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ)) a))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] := by
        have hlc : IsLocallyConstant (fun a : 𝔸ᶠ[K] ↦ finiteAddChar K (a * y)) :=
          (isLocallyConstant_finiteAddChar K).comp_continuous (continuous_id.mul continuous_const)
        have hind : (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
          TauCeti.localSchwartz_indicator_isCompact_isOpen
            ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
            ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1
        refine ⟨hlc.mul ((IsLocallyConstant.const (c x)).mul hind.1), ?_⟩
        exact (hind.2.mul_left).mul_left
      exact TauCeti.localSchwartz_integrable (finiteAdelicHaar K) hterm
  rw [hfn]
  refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ (c x) ?_
  have hcoset : finiteAdelicFourier K
      (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) =
      fun y ↦ ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
        (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
          finiteAddChar K (algebraMap K 𝔸ᶠ[K] x * y)) *
        (finiteIdealHat K (traceDualIdeal K I) : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ)) y :=
    funext fun y ↦ finiteAdelicFourier_indicator_coset K I (algebraMap K 𝔸ᶠ[K] x) y
  rw [hcoset]
  have hlc : IsLocallyConstant (fun y : 𝔸ᶠ[K] ↦ finiteAddChar K (algebraMap K 𝔸ᶠ[K] x * y)) :=
    (isLocallyConstant_finiteAddChar K).comp_continuous (continuous_const.mul continuous_id)
  have hind : (finiteIdealHat K (traceDualIdeal K I) : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ)) ∈
      TauCeti.localSchwartz 𝔸ᶠ[K] :=
    TauCeti.localSchwartz_indicator_isCompact_isOpen
      (isCompact_finiteIdealHat _) (isOpen_finiteIdealHat _) 1
  exact ⟨((IsLocallyConstant.const _).mul hlc).mul hind.1, hind.2.mul_left⟩

/-- Linearity of `finiteAdelicFourier K` on `TauCeti.localSchwartz 𝔸ᶠ[K]`. -/
theorem finiteAdelicFourier_add {f g : 𝔸ᶠ[K] → ℂ} (hf : f ∈ TauCeti.localSchwartz 𝔸ᶠ[K])
    (hg : g ∈ TauCeti.localSchwartz 𝔸ᶠ[K]) (y : 𝔸ᶠ[K]) :
    finiteAdelicFourier K (f + g) y = finiteAdelicFourier K f y + finiteAdelicFourier K g y := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  have _ : Measure.IsAddHaarMeasure (finiteAdelicHaar K) := isAddHaarMeasure_finiteAdelicHaar K
  have hint : ∀ h ∈ TauCeti.localSchwartz 𝔸ᶠ[K],
      Integrable (fun x ↦ finiteAddChar K (x * y) * h x) (finiteAdelicHaar K) := fun h hh ↦
    TauCeti.localSchwartz_integrable (finiteAdelicHaar K)
      ⟨((isLocallyConstant_finiteAddChar K).comp_continuous
        (continuous_id.mul continuous_const)).mul hh.1, hh.2.mul_left⟩
  simp only [finiteAdelicFourier_apply, Pi.add_apply, mul_add]
  exact integral_add (hint f hf) (hint g hg)

/-- Scalar homogeneity of `finiteAdelicFourier K`. -/
theorem finiteAdelicFourier_smul (c : ℂ) (f : 𝔸ᶠ[K] → ℂ) (y : 𝔸ᶠ[K]) :
    finiteAdelicFourier K (c • f) y = c * finiteAdelicFourier K f y := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  simp only [finiteAdelicFourier_apply, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Multiplicative scaling law for `finiteAdelicFourier`: for a finite idele `g : 𝔸ᶠ[K]ˣ`,
`𝓕_f(f(g ·))(y) = (∏ᶠ v, ‖g_v‖)⁻¹ · (𝓕_f f)(g⁻¹ y)`. -/
theorem finiteAdelicFourier_dilate (f : 𝔸ᶠ[K] → ℂ) (g : 𝔸ᶠ[K]ˣ) (y : 𝔸ᶠ[K]) :
    finiteAdelicFourier K (fun x ↦ f ((g : 𝔸ᶠ[K]) * x)) y =
      (((∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(g : 𝔸ᶠ[K]) v‖)⁻¹ : ℝ) : ℂ) *
        finiteAdelicFourier K f (((g⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * y) := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  rw [finiteAdelicFourier_apply, finiteAdelicFourier_apply]
  have hrew : (fun x ↦ finiteAddChar K (x * y) * f ((g : 𝔸ᶠ[K]) * x)) =
      fun x ↦ (fun z ↦ finiteAddChar K (z * (((g⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * y)) * f z)
        ((g : 𝔸ᶠ[K]) * x) := by
    ext x
    congr 2
    calc x * y = ((g⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * (g : 𝔸ᶠ[K]) * x * y := by simp
      _ = (g : 𝔸ᶠ[K]) * x * (((g⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * y) := by ring
  rw [hrew, integral_comp_mul_left_finiteAdelicHaar_eq_inv_norm K
    (fun z ↦ finiteAddChar K (z * (((g⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * y)) * f z) g, Complex.real_smul]

/-- Value of `finiteAdelicFourier K f` at `0` is `∫ x, f x ∂(finiteAdelicHaar K)`. -/
@[simp]
theorem finiteAdelicFourier_zero (f : 𝔸ᶠ[K] → ℂ) :
    let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
    finiteAdelicFourier K f 0 = ∫ x, f x ∂(finiteAdelicHaar K) := by
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  simp [finiteAdelicFourier_apply]

/-- Finite-adelic Fourier inversion on `TauCeti.localSchwartz 𝔸ᶠ[K]`:
`𝓕_f(𝓕_f f)(x) = f(-x)`. -/
theorem finiteAdelicFourier_finiteAdelicFourier {f : 𝔸ᶠ[K] → ℂ}
    (hf : f ∈ TauCeti.localSchwartz 𝔸ᶠ[K]) (x : 𝔸ᶠ[K]) :
    finiteAdelicFourier K (finiteAdelicFourier K f) x = f (-x) := by
  classical
  let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
  have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
  have _ : Measure.IsAddHaarMeasure (finiteAdelicHaar K) := isAddHaarMeasure_finiteAdelicHaar K
  obtain ⟨I, s, c, _, hdecomp⟩ := exists_coset_indicator_decomp_of_mem_localSchwartz hf
  have hsingle : ∀ a : 𝔸ᶠ[K],
      finiteAdelicFourier K (finiteAdelicFourier K
        (((a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator (fun _ ↦ (1 : ℂ)))) x =
      ((a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator (fun _ ↦ (1 : ℂ)) (-x) := by
    intro a
    have h1 : finiteAdelicFourier K
        (((a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator (fun _ ↦ (1 : ℂ))) =
        fun y ↦ ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
          (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) * finiteAddChar K (a * y)) *
          (finiteIdealHat K (traceDualIdeal K I) : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ)) y :=
      funext fun y ↦ finiteAdelicFourier_indicator_coset K I a y
    rw [h1, finiteAdelicFourier_apply]
    have hrew : ∀ y, finiteAddChar K (y * x) *
        (((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
          (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) * finiteAddChar K (a * y)) *
          (finiteIdealHat K (traceDualIdeal K I) : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ)) y) =
        (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
          (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
          (finiteAddChar K (y * (x + a)) *
            ((0 + ·) '' (finiteIdealHat K (traceDualIdeal K I) : Set 𝔸ᶠ[K])).indicator
              (fun _ ↦ (1 : ℂ)) y) := by
      intro y
      have h0 : (0 + ·) '' (finiteIdealHat K (traceDualIdeal K I) : Set 𝔸ᶠ[K]) =
          (finiteIdealHat K (traceDualIdeal K I) : Set 𝔸ᶠ[K]) := by simp
      rw [h0, mul_add, AddChar.map_add_eq_mul, mul_comm y a]
      ring
    simp_rw [hrew]
    rw [integral_const_mul, ← finiteAdelicFourier_apply,
      finiteAdelicFourier_indicator_coset K (traceDualIdeal K I) 0 (x + a),
      zero_mul, AddChar.map_zero_eq_one, mul_one, traceDualIdeal_traceDualIdeal]
    have hnorm_dual :
        (FractionalIdeal.absNorm (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
          (((discr K).natAbs : ℝ)⁻¹) *
            (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ := by
      have hdiff : FractionalIdeal.absNorm
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) =
          ((discr K).natAbs : ℚ)⁻¹ := by
        have h1 : (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ :=
          coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (B := 𝓞 K) (L := K)
        have h2 : FractionalIdeal.absNorm (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
            (FractionalIdeal.absNorm
              (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)))⁻¹ := by
          rw [h1, map_inv₀]
        rw [FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal K] at h2
        rw [← inv_inv (FractionalIdeal.absNorm _), ← h2]
      rw [coe_traceDualIdeal,
        FractionalIdeal.dual_eq_mul_inv (A := ℤ) (K := ℚ) (I := (I : FractionalIdeal (𝓞 K)⁰ K)),
        map_mul, hdiff, map_inv₀]
      push_cast; rfl
    have hIpos : (0 : ℝ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
      have hne := FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.val) (Ne.symm hne)
    have hDpos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
    have hcoeff : (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
          (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
        (((FractionalIdeal.absNorm (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
          (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hnorm_dual]
      norm_cast
      have hsq : Real.sqrt ((discr K).natAbs : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) =
          ((discr K).natAbs : ℝ) := Real.mul_self_sqrt hDpos.le
      have hsqrt_ne : Real.sqrt ((discr K).natAbs : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
      field_simp [hIpos.ne', hDpos.ne', hsqrt_ne]
      linarith [hsq]
    rw [← mul_assoc, hcoeff, one_mul]
    have hmem_iff : x + a ∈ (finiteIdealHat K I : Set 𝔸ᶠ[K]) ↔
        -x ∈ (a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) := by
      constructor
      · intro h
        exact ⟨-(x + a), neg_mem h, by abel_nf⟩
      · rintro ⟨u, hu, heq⟩
        have hxau : x + a = -u := by
          have h1 : x + (a + u) = x + -x := congrArg (x + ·) heq
          rw [add_neg_cancel] at h1
          exact eq_neg_of_add_eq_zero_left (by rwa [add_assoc])
        rw [hxau]
        exact neg_mem hu
    by_cases hx : x + a ∈ (finiteIdealHat K I : Set 𝔸ᶠ[K])
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem_iff.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem_iff.mpr hx)]
  have hf_eq : f = ∑ a ∈ s, c a •
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) := by
    ext y; simp [hdecomp]
  have hF_sum : ∀ (t : Finset K) (g : K → (𝔸ᶠ[K] → ℂ)),
      (∀ a ∈ t, g a ∈ TauCeti.localSchwartz 𝔸ᶠ[K]) →
      finiteAdelicFourier K (∑ a ∈ t, g a) = ∑ a ∈ t, finiteAdelicFourier K (g a) := by
    intro t g hg
    induction t using Finset.induction with
    | empty =>
      ext y; simp [finiteAdelicFourier_apply]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      ext y
      rw [Pi.add_apply, finiteAdelicFourier_add K (hg a (Finset.mem_insert_self _ _))
        (Submodule.sum_mem _ fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
        ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]
  have hmem_ind : ∀ a ∈ s,
      c a • (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] := fun a _ ↦
    Submodule.smul_mem _ _ (TauCeti.localSchwartz_indicator_isCompact_isOpen
      ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
      ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1)
  rw [hf_eq, hF_sum s _ hmem_ind,
    hF_sum s _ (fun a ha ↦ finiteAdelicFourier_mem_localSchwartz K (hmem_ind a ha))]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : finiteAdelicFourier K (c a •
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ)))) =
      c a • finiteAdelicFourier K
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) :=
    funext fun y ↦ finiteAdelicFourier_smul K (c a) _ y
  rw [h1, finiteAdelicFourier_smul, hsingle (algebraMap K 𝔸ᶠ[K] a)]

end NumberField.AdelicTheta
