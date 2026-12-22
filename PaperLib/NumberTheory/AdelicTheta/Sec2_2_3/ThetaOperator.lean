/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.AdelicSchwartz
public import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One

import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Pi
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

/-!
# Global Adelic Theta Operator and the Adelic Riemann–Roch Theorem

This module constructs the global adelic theta operators on a number field `K`:
* the two-variable sum `adelicPsi K f g x = ∑' ξ : Kˣ, f (ξ * g + x)` for `g ∈ 𝕀_K`, `x ∈ 𝔸_K`;
* the global adelic `θ`-function `adelicTheta K f : C(C_K, ℂ)`, defined on the idele class group
  `C_K = IdeleClassGroup (𝓞 K) K` by `Φ_K(f)(g) = ∑' ξ : Kˣ, f (ξ * g')` for any lift `g' ∈ 𝕀_K`
  of `g`, together with the `ℂ`-linear operator
  `adelicThetaLinearMap K : adelicSchwartz K →ₗ[ℂ] C(C_K, ℂ)`;
* the full sum `adelicThetaFull K f : C(C_K, ℂ)` with `Θ_K(f)(g) = ∑' ξ : K, f (ξ * g')
  = f 0 + Φ_K(f)(g)`.

It then proves the global adelic Poisson summation formula
`∑' ξ : K, f (algebraMap K 𝔸[K] ξ) = ∑' η : K, adelicFourierFun K f (algebraMap K 𝔸[K] η)`
and derives Tate's **Adelic Riemann–Roch Theorem**:
```
Φ_K(f)(g) = |g|_K⁻¹ * Φ_K(𝓕 f)(g⁻¹) + |g|_K⁻¹ * (𝓕 f)(0) - f(0)
```
as continuous functions on `C_K`, with exact volume factor `1` from the self-dual Haar measure
normalization.

## Main definitions

* `NumberField.AdelicTheta.adelicPsi`: `Ψ_K(f)(g, x) = ∑' ξ : Kˣ, f (ξ * g + x)`.
* `NumberField.AdelicTheta.adelicThetaLift`: `g ↦ ∑' ξ : Kˣ, f (ξ * g)` on `𝕀_K`.
* `NumberField.AdelicTheta.adelicTheta`: the continuous function `Φ_K(f) ∈ C(C_K, ℂ)`.
* `NumberField.AdelicTheta.adelicThetaLinearMap`: the `ℂ`-linear map `Φ_K : 𝒮(𝔸_K) →ₗ[ℂ] C(C_K, ℂ)`.
* `NumberField.AdelicTheta.adelicThetaFull`: the continuous function `Θ_K(f) ∈ C(C_K, ℂ)`.

## Main results

* `NumberField.AdelicTheta.summable_norm_adelicSchwartz_mul_add`,
  `summable_adelicSchwartz_mul_add`: absolute summability over `K` and `Kˣ`.
* `NumberField.AdelicTheta.adelicThetaLift_mul_unitEmbedding`: `Kˣ`-invariance of `Ψ_K(f)(·, 0)`.
* `NumberField.AdelicTheta.continuous_adelicThetaLift`: continuity on `𝕀_K` and descent to
  `C(C_K, ℂ)`.
* `NumberField.AdelicTheta.adelicThetaFull_eq_add_adelicTheta`: `Θ_K(f)(g) = f 0 + Φ_K(f)(g)`.
* `NumberField.AdelicTheta.adelicPoissonSummation`:
  `∑' ξ : K, f (algebraMap K 𝔸[K] ξ) = ∑' η : K, adelicFourierFun K f (algebraMap K 𝔸[K] η)`.
* `NumberField.AdelicTheta.adelicRiemannRoch_full`:
  `Θ_K(f)(g) = |g|_K⁻¹ * Θ_K(𝓕 f)(g⁻¹)`.
* `NumberField.AdelicTheta.adelicRiemannRoch`:
  `Φ_K(f)(g) = |g|_K⁻¹ * Φ_K(𝓕 f)(g⁻¹) + |g|_K⁻¹ * (𝓕 f)(0) - f(0)`.
* `NumberField.AdelicTheta.adelicRiemannRoch_of_mem_adelicSchwartzZero`:
  for `f ∈ 𝒮₀(𝔸_K)`, `Φ_K(f)(g) = |g|_K⁻¹ * Φ_K(𝓕 f)(g⁻¹)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding Topology
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open scoped BigOperators ENNReal NNReal NumberField NumberField.AdeleRing Pointwise Real
  SchwartzMap nonZeroDivisors

namespace NumberField.AdelicTheta

attribute [local instance] Classical.propDecidable

variable (K : Type*) [Field K] [NumberField K]

/-! ### Part 1: Lattice bijection and absolute summability over `K` and `Kˣ` -/

/-- For an invertible fractional ideal `I`, the additive map `K → mixedSpace K` sends `I`
bijectively onto `mixedEmbedding.idealLattice K I`. -/
def idealEquivIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (I : FractionalIdeal (𝓞 K)⁰ K) ≃ idealLattice K I where
  toFun x := ⟨mixedEmbedding K x.val,
      (mixedEmbedding.mem_idealLattice K I).mpr ⟨x.val, x.property, rfl⟩⟩
  invFun y :=
    ⟨((mixedEmbedding.mem_idealLattice K I).mp y.property).choose,
      ((mixedEmbedding.mem_idealLattice K I).mp y.property).choose_spec.1⟩
  left_inv x := Subtype.ext <| mixedEmbedding_injective K
    ((mixedEmbedding.mem_idealLattice K I).mp
      ((mixedEmbedding.mem_idealLattice K I).mpr ⟨x.val, x.property, rfl⟩)).choose_spec.2
  right_inv y := Subtype.ext ((mixedEmbedding.mem_idealLattice K I).mp y.property).choose_spec.2

@[simp]
theorem coe_idealEquivIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (x : (I : FractionalIdeal (𝓞 K)⁰ K)) :
    ((idealEquivIdealLattice K I x : idealLattice K I) : mixedSpace K) =
      mixedEmbedding K x.val := by
  unfold idealEquivIdealLattice
  rfl

/-- On a pure tensor `f_∞ ⊗ 1_{a + Î}`, summing over `ξ ∈ K` reduces to summing `f_∞` over a
shifted ideal lattice `a + I` in `mixedSpace K`, hence is absolutely summable. -/
theorem summable_norm_pureTensor_indicator_coset (f_inf : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : K) :
    Summable fun ξ : K ↦ ‖adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] ξ)‖ := by
  let e : K ≃ K := Equiv.addLeft a
  rw [← e.summable_iff]
  have hterm : ∀ η : K,
      ‖adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (e η))‖ =
      if η ∈ (I : FractionalIdeal (𝓞 K)⁰ K) then
        ‖f_inf (mixedEmbedding K a + mixedEmbedding K η)‖
      else 0 := by
    intro η
    have heη : e η = a + η := rfl
    have h1 : InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K 𝔸[K] (a + η)).1 =
        mixedEmbedding K a + mixedEmbedding K η := by
      rw [AdeleRing.algebraMap_fst_def, map_add, map_add,
        ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K,
        ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K]
    have h2 : (algebraMap K 𝔸[K] (a + η)).2 = algebraMap K 𝔸ᶠ[K] a + algebraMap K 𝔸ᶠ[K] η := by
      rw [AdeleRing.algebraMap_snd_def, map_add]
    rw [heη, adelicPureTensor_apply, h1, h2]
    have hmem_iff : algebraMap K 𝔸ᶠ[K] a + algebraMap K 𝔸ᶠ[K] η ∈
        (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) ↔
        η ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← algebraMap_mem_finiteIdealHat_iff I η]
      constructor
      · rintro ⟨u, hu, heq⟩; rwa [← add_left_cancel heq]
      · intro h; exact ⟨algebraMap K 𝔸ᶠ[K] η, h, rfl⟩
    by_cases hη : η ∈ (I : FractionalIdeal (𝓞 K)⁰ K)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hη).elim,
        Set.indicator_of_mem (hmem_iff.mpr hη), mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hη h).elim,
        Set.indicator_of_notMem (mt hmem_iff.mp hη), mul_zero, norm_zero]
  simp_rw [Function.comp_def, hterm]
  have heq : (fun η : K ↦ if η ∈ (I : FractionalIdeal (𝓞 K)⁰ K) then
        ‖f_inf (mixedEmbedding K a + mixedEmbedding K η)‖ else 0) =
      (I : Set K).indicator (fun η ↦ ‖f_inf (mixedEmbedding K a + mixedEmbedding K η)‖) := by
    ext η; simp [Set.indicator]
  rw [heq, ← summable_subtype_iff_indicator (s := (I : Set K))]
  have hlat := ZLattice.summable_norm_poisson_left (idealLattice K I) f_inf (mixedEmbedding K a)
  exact (idealEquivIdealLattice K I).summable_iff.mpr hlat

/-- For every `f ∈ adelicSchwartz K`, the diagonal sum `ξ ↦ f (algebraMap K 𝔸[K] ξ)` is
absolutely summable over `K`. -/
theorem summable_norm_adelicSchwartz_diag {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K) :
    Summable fun ξ : K ↦ ‖f (algebraMap K 𝔸[K] ξ)‖ := by
  obtain ⟨n, fi, ff, hff, rfl⟩ := exists_finset_pureTensor_of_mem_adelicSchwartz K hf
  have hsum_i : ∀ i : Fin n, Summable fun ξ : K ↦
      ‖adelicPureTensor K (fi i) (ff i) (algebraMap K 𝔸[K] ξ)‖ := by
    intro i
    obtain ⟨I, s, c, _, hdecomp⟩ := exists_coset_indicator_decomp_of_mem_localSchwartz (hff i)
    have hbound : Summable fun ξ : K ↦ ∑ x ∈ s, ‖c x‖ *
        ‖adelicPureTensor K (fi i)
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] ξ)‖ :=
      summable_sum fun x _ ↦
        (summable_norm_pureTensor_indicator_coset K (fi i) I x).mul_left ‖c x‖
    refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ξ ↦ ?_
    simp only [adelicPureTensor_apply, hdecomp, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    have hmul : fi i (InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K 𝔸[K] ξ).1) *
        (c x * (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ)) (algebraMap K 𝔸[K] ξ).2)) =
        c x * (fi i (InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K 𝔸[K] ξ).1) *
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ)) (algebraMap K 𝔸[K] ξ).2)) := by ring
    rw [hmul, norm_mul]
  refine (summable_sum fun i (_ : i ∈ Finset.univ) ↦ hsum_i i).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun ξ ↦ ?_
  rw [Finset.sum_apply]
  exact norm_sum_le _ _

/-- For every `f ∈ adelicSchwartz K`, idele `g : IdeleGroup (𝓞 K) K`, and adele `x : 𝔸[K]`, the
family `ξ ↦ f (algebraMap K 𝔸[K] ξ * g + x)` is absolutely summable over `K`. -/
theorem summable_norm_adelicSchwartz_mul_add {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K)
    (g : IdeleGroup (𝓞 K) K) (x : 𝔸[K]) :
    Summable fun ξ : K ↦ ‖f (algebraMap K 𝔸[K] ξ * (g : 𝔸[K]) + x)‖ := by
  have hmem : (fun a : 𝔸[K] ↦ f ((g : 𝔸[K]) * a + x)) ∈ adelicSchwartz K := by
    have h1 := translate_mem_adelicSchwartz K hf x
    exact dilate_mem_adelicSchwartz K h1 g
  simpa [mul_comm] using summable_norm_adelicSchwartz_diag K hmem

/-- Summability of `ξ ↦ f (algebraMap K 𝔸[K] ξ * g + x)` over `K`. -/
theorem summable_adelicSchwartz_mul_add {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K)
    (g : IdeleGroup (𝓞 K) K) (x : 𝔸[K]) :
    Summable fun ξ : K ↦ f (algebraMap K 𝔸[K] ξ * (g : 𝔸[K]) + x) :=
  (summable_norm_adelicSchwartz_mul_add K hf g x).of_norm

/-- Absolute summability over `Kˣ`: `ξ : Kˣ ↦ ‖f (algebraMap K 𝔸[K] ξ * g + x)‖` is summable. -/
theorem summable_norm_adelicSchwartz_units_mul_add {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K)
    (g : IdeleGroup (𝓞 K) K) (x : 𝔸[K]) :
    Summable fun ξ : Kˣ ↦ ‖f (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]) + x)‖ :=
  (summable_norm_adelicSchwartz_mul_add K hf g x).comp_injective Units.val_injective

/-- Summability over `Kˣ`: `ξ : Kˣ ↦ f (algebraMap K 𝔸[K] ξ * g + x)` is summable. -/
theorem summable_adelicSchwartz_units_mul_add {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K)
    (g : IdeleGroup (𝓞 K) K) (x : 𝔸[K]) :
    Summable fun ξ : Kˣ ↦ f (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]) + x) :=
  (summable_norm_adelicSchwartz_units_mul_add K hf g x).of_norm

omit [NumberField K] in
/-- Splitting a sum over `K` into its `0` term plus the sum over `Kˣ`. -/
theorem tsum_field_eq_zero_add_tsum_units {E : Type*} [NormedAddCommGroup E]
    {φ : K → E} (hφ : Summable φ) :
    ∑' ξ : K, φ ξ = φ 0 + ∑' ξ : Kˣ, φ (ξ : K) := by
  have h1 := hφ.tsum_eq_add_tsum_ite 0
  rw [h1]
  congr 1
  have hsub : (∑' n : K, if n = 0 then 0 else φ n) = ∑' ξ : {x : K // x ≠ 0}, φ ξ.val := by
    rw [← tsum_subtype_eq_of_support_subset (s := {x : K | x ≠ 0})
      (f := fun x ↦ if x = 0 then 0 else φ x)]
    · refine tsum_congr fun x ↦ ?_
      exact ite_eq_right_iff.mpr fun h0 ↦ (x.property h0).elim
    · intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      intro h0
      exact hx (by simp [h0])
  rw [hsub]
  let eU : Kˣ ≃ {x : K // x ≠ 0} :=
    { toFun := fun u ↦ ⟨u.val, u.ne_zero⟩
      invFun := fun x ↦ Units.mk0 x.val x.property
      left_inv := fun u ↦ Units.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl }
  exact (eU.tsum_eq fun x ↦ φ x.val).symm

/-! ### Part 2: Continuity of `Ψ_K(f)(g, x)` and definition of `Φ_K : 𝒮(𝔸_K) → C(C_K, ℂ)` -/

/-- The two-variable adelic theta sum `Ψ_K(f)(g, x) = ∑' ξ : Kˣ, f (ξ * g + x)` for `g ∈ 𝕀_K`,
`x ∈ 𝔸_K`. -/
def adelicPsi (f : 𝔸[K] → ℂ) (g : IdeleGroup (𝓞 K) K) (x : 𝔸[K]) : ℂ :=
  ∑' ξ : Kˣ, f (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]) + x)

/-- Unlifted global adelic `θ`-function `g ↦ Ψ_K(f)(g, 0) = ∑' ξ : Kˣ, f (ξ * g)` on `𝕀_K`. -/
def adelicThetaLift (f : 𝔸[K] → ℂ) (g : IdeleGroup (𝓞 K) K) : ℂ :=
  adelicPsi K f g 0

theorem adelicThetaLift_eq_tsum (f : 𝔸[K] → ℂ) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaLift K f g = ∑' ξ : Kˣ, f (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])) := by
  simp [adelicThetaLift, adelicPsi]

/-- `Kˣ`-invariance of `adelicThetaLift K f`: multiplying `g ∈ 𝕀_K` by a principal idele leaves
`∑' ξ : Kˣ, f (ξ * g)` unchanged. -/
theorem adelicThetaLift_mul_unitEmbedding (f : 𝔸[K] → ℂ) (g : IdeleGroup (𝓞 K) K) (u : Kˣ) :
    adelicThetaLift K f (g * IdeleGroup.unitEmbedding (𝓞 K) K u) = adelicThetaLift K f g := by
  rw [adelicThetaLift_eq_tsum, adelicThetaLift_eq_tsum]
  let e : Kˣ ≃ Kˣ := Equiv.mulRight u⁻¹
  rw [← e.tsum_eq]
  refine tsum_congr fun ξ ↦ ?_
  have heξ : (e ξ : Kˣ) = ξ * u⁻¹ := rfl
  have hmul : algebraMap K 𝔸[K] ((e ξ : Kˣ) : K) * ((g * IdeleGroup.unitEmbedding (𝓞 K) K u :
      IdeleGroup (𝓞 K) K) : 𝔸[K]) =
      algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]) := by
    rw [heξ, Units.val_mul, Units.val_mul, IdeleGroup.val_unitEmbedding_apply, map_mul]
    have hinv : algebraMap K 𝔸[K] ((u⁻¹ : Kˣ) : K) * algebraMap K 𝔸[K] (u : K) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    calc algebraMap K 𝔸[K] (ξ : K) * algebraMap K 𝔸[K] ((u⁻¹ : Kˣ) : K) *
            ((g : 𝔸[K]) * algebraMap K 𝔸[K] (u : K))
        = algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]) *
            (algebraMap K 𝔸[K] ((u⁻¹ : Kˣ) : K) * algebraMap K 𝔸[K] (u : K)) := by ring
      _ = algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]) := by rw [hinv, mul_one]
  rw [hmul]

/-- Helper: local uniform summable majorant for `g ↦ ‖f_inf (g_∞ * σ(ξ)) * 1_{a + Î}(g_f * ξ)‖`
near any `g₀ ∈ 𝕀_K`. -/
private lemma continuousAt_tsum_pureTensor_indicator_coset (f_inf : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : K) (g₀ : IdeleGroup (𝓞 K) K) :
    ContinuousAt (fun g : IdeleGroup (𝓞 K) K ↦
      ∑' ξ : Kˣ, adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))) g₀ := by
  let e : IdeleGroup (𝓞 K) K → mixedSpace K :=
    fun g ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K (g : 𝔸[K]).1
  let e_inv : IdeleGroup (𝓞 K) K → mixedSpace K :=
    fun g ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K ((g⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).1
  have he_inv_cont : Continuous e_inv :=
    (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
      (continuous_fst.comp Units.continuous_coe_inv)
  let Wf : Set (IdeleGroup (𝓞 K) K) :=
    {g | (g₀⁻¹ * g : IdeleGroup (𝓞 K) K).val.2 ∈ integralAdeles (𝓞 K) K ∧
      ((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K).val.2 ∈ integralAdeles (𝓞 K) K}
  have hWf_open : IsOpen Wf := by
    have h1 : Continuous fun g : IdeleGroup (𝓞 K) K ↦ ((g₀⁻¹ * g : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 :=
      continuous_snd.comp (Units.continuous_val.comp (continuous_const.mul continuous_id))
    have h2 : Continuous fun g : IdeleGroup (𝓞 K) K ↦
        (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 :=
      continuous_snd.comp (Units.continuous_coe_inv.comp (continuous_const.mul continuous_id))
    exact ((isOpen_integralAdeles (𝓞 K) K).preimage h1).inter
      ((isOpen_integralAdeles (𝓞 K) K).preimage h2)
  have hg₀_Wf : g₀ ∈ Wf := by
    refine ⟨?_, ?_⟩ <;> simp [(integralAdeles (𝓞 K) K).one_mem]
  obtain ⟨J, hJ_sub⟩ : ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) ⊆
        (finiteIdealHat K J : Set 𝔸ᶠ[K]) := by
    by_cases ha0 : a = 0
    · refine ⟨I, ?_⟩
      rintro y ⟨u, hu, rfl⟩
      simpa [ha0] using hu
    · obtain ⟨d₁, a₁, hd₁, ha₁⟩ :=
        FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 K)⁰ K)
      obtain ⟨⟨d₂, hd₂⟩, ha₂⟩ :=
        IsLocalization.exist_integer_multiples_of_finset (𝓞 K)⁰ ({a} : Finset K)
      have hd₁_ne : algebraMap (𝓞 K) K d₁ ≠ 0 := by
        rwa [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
      have hd₂_ne : algebraMap (𝓞 K) K d₂ ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₂
      have hd_ne : (algebraMap (𝓞 K) K d₁ * algebraMap (𝓞 K) K d₂)⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero hd₁_ne hd₂_ne)
      let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
        toPrincipalIdeal (𝓞 K) K (Units.mk0 _ hd_ne)
      have hJ_coe : (J : FractionalIdeal (𝓞 K)⁰ K) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰
            (algebraMap (𝓞 K) K d₁ * algebraMap (𝓞 K) K d₂)⁻¹ :=
        coe_toPrincipalIdeal _
      have ha_mem : a ∈ (J : FractionalIdeal (𝓞 K)⁰ K) := by
        obtain ⟨b, hb⟩ := ha₂ a (Finset.mem_singleton_self a)
        rw [hJ_coe, FractionalIdeal.mem_spanSingleton]
        refine ⟨d₁ * b, ?_⟩
        rw [Algebra.smul_def, map_mul]
        have hb' : algebraMap (𝓞 K) K d₂ * a = algebraMap (𝓞 K) K b := by
          simpa [Algebra.smul_def] using hb.symm
        field_simp [hd₁_ne, hd₂_ne]
        exact hb'.symm
      have hI_le : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J := by
        rw [ha₁, hJ_coe, mul_inv,
          map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰)]
        have hd₂_le : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₂)⁻¹ := by
          rw [FractionalIdeal.one_le, FractionalIdeal.mem_spanSingleton]
          exact ⟨d₂, by rw [Algebra.smul_def, mul_inv_cancel₀ hd₂_ne]⟩
        calc FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₁)⁻¹ *
              (a₁ : FractionalIdeal (𝓞 K)⁰ K)
            ≤ FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₁)⁻¹ * 1 :=
              mul_le_mul' le_rfl FractionalIdeal.coeIdeal_le_one
          _ ≤ FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₁)⁻¹ *
                FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₂)⁻¹ :=
              mul_le_mul' le_rfl hd₂_le
      refine ⟨J, ?_⟩
      rintro y ⟨u, hu, rfl⟩
      exact add_mem ((algebraMap_mem_finiteIdealHat_iff J a).mpr ha_mem)
        (finiteIdealHat_mono hI_le hu)
  let L_ideal : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K g₀⁻¹) * J
  have hmem_L : ∀ g ∈ Wf, ∀ ξ : K,
      algebraMap K 𝔸ᶠ[K] ξ * (g : 𝔸[K]).2 ∈
        (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) →
      ξ ∈ (L_ideal : FractionalIdeal (𝓞 K)⁰ K) := by
    intro g hg ξ hξ
    have hξJ : algebraMap K 𝔸ᶠ[K] ξ * (g : 𝔸[K]).2 ∈ finiteIdealHat K J := hJ_sub hξ
    have hunit : (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 ∈ integralAdeles (𝓞 K) K := hg.2
    have hprod_eq : (g₀ : 𝔸[K]).2 * algebraMap K 𝔸ᶠ[K] ξ =
        (algebraMap K 𝔸ᶠ[K] ξ * (g : 𝔸[K]).2) *
          (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 := by
      have h2 : (g : 𝔸[K]).2 * (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 = (g₀ : 𝔸[K]).2 := by
        change ((g * (g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 = (g₀ : 𝔸[K]).2
        simp [mul_inv_rev]
      calc (g₀ : 𝔸[K]).2 * algebraMap K 𝔸ᶠ[K] ξ
          = algebraMap K 𝔸ᶠ[K] ξ * (g₀ : 𝔸[K]).2 := mul_comm _ _
        _ = algebraMap K 𝔸ᶠ[K] ξ *
              ((g : 𝔸[K]).2 * (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2) := by rw [h2]
        _ = _ := by ring
    have hg₀ξ : (g₀ : 𝔸[K]).2 * algebraMap K 𝔸ᶠ[K] ξ ∈ finiteIdealHat K J := by
      rw [hprod_eq, mem_finiteIdealHat_iff]
      intro v
      rw [FiniteAdeleRing.mul_apply, map_mul]
      have h1 := (mem_finiteIdealHat_iff.mp hξJ) v
      have h2 : Valued.v ((((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 v) ≤ 1 := by
        have hmem := mem_integralAdeles.mp hunit v
        rwa [mem_adicCompletionIntegers] at hmem
      exact (mul_le_mul' h1 h2).trans_eq (mul_one _)
    rw [← algebraMap_mem_finiteIdealHat_iff L_ideal ξ]
    have heq2 : algebraMap K 𝔸ᶠ[K] ξ =
        (IdeleGroup.toFiniteIdele (𝓞 K) K g₀⁻¹ : 𝔸ᶠ[K]) *
          ((g₀ : 𝔸[K]).2 * algebraMap K 𝔸ᶠ[K] ξ) := by
      have hinv : (IdeleGroup.toFiniteIdele (𝓞 K) K g₀⁻¹ : 𝔸ᶠ[K]) * (g₀ : 𝔸[K]).2 = 1 := by
        rw [IdeleGroup.coe_toFiniteIdele]
        change ((g₀⁻¹ * g₀ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 = 1
        simp
      rw [← mul_assoc, hinv, one_mul]
    rw [heq2]
    exact (mul_mem_finiteIdealHat_iff _ J _).mpr hg₀ξ
  set R : ℝ := ‖e_inv g₀‖ + 1
  let Winf : Set (IdeleGroup (𝓞 K) K) := {g | ‖e_inv g‖ < R}
  have hWinf_open : IsOpen Winf := isOpen_lt (continuous_norm.comp he_inv_cont) continuous_const
  have hg₀_Winf : g₀ ∈ Winf := by simp [Winf, R]
  set k : ℕ := finrank ℤ (idealLattice K L_ideal) + 1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : mixedSpace K, (1 + ‖y‖) ^ k * ‖f_inf y‖ ≤ C :=
    ⟨_, fun y ↦ by
      simpa using f_inf.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl y⟩
  have hC_nonneg : 0 ≤ C := by
    have := hC 0
    have h0 : 0 ≤ (1 + ‖(0 : mixedSpace K)‖) ^ k * ‖f_inf 0‖ := by positivity
    linarith
  have hlat_sum : Summable fun ℓ : idealLattice K L_ideal ↦ ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹ :=
    ZLattice.summable_one_add_norm_pow_inv (idealLattice K L_ideal) (r := k) (by omega)
  let bound : Kˣ → ℝ := fun ξ ↦
    if (ξ : K) ∈ (L_ideal : FractionalIdeal (𝓞 K)⁰ K) then
      C * max 1 R ^ k * ((1 + ‖mixedEmbedding K (ξ : K)‖) ^ k)⁻¹
    else 0
  have hbound_sum : Summable bound := by
    have hK : Summable fun ξ : K ↦
        (L_ideal : Set K).indicator
          (fun η ↦ C * max 1 R ^ k * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹) ξ := by
      rw [← summable_subtype_iff_indicator (s := (L_ideal : Set K))]
      have h1 : Summable fun ℓ : idealLattice K L_ideal ↦
          C * max 1 R ^ k * ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹ :=
        hlat_sum.mul_left _
      exact (idealEquivIdealLattice K L_ideal).summable_iff.mpr h1
    refine (hK.comp_injective Units.val_injective).congr fun ξ ↦ ?_
    by_cases hξ : (ξ : K) ∈ (L_ideal : FractionalIdeal (𝓞 K)⁰ K)
    · simp [bound, Set.indicator, hξ]
    · simp [bound, Set.indicator, hξ]
  have hcontOn : ContinuousOn (fun g : IdeleGroup (𝓞 K) K ↦
      ∑' ξ : Kˣ, adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))) (Wf ∩ Winf) := by
    refine continuousOn_tsum (fun ξ ↦ ?_) hbound_sum fun ξ g hg ↦ ?_
    · have hind_mem : (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
        TauCeti.localSchwartz_indicator_isCompact_isOpen
          ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
          ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) (1 : ℂ)
      have hcont_f : Continuous (adelicPureTensor K f_inf
          (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ)))) :=
        continuous_of_mem_adelicSchwartz K (adelicPureTensor_mem_adelicSchwartz K f_inf hind_mem)
      exact (hcont_f.comp (continuous_const.mul Units.continuous_val)).continuousOn
    · by_cases hfin : algebraMap K 𝔸ᶠ[K] (ξ : K) * (g : 𝔸[K]).2 ∈
          (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])
      · have hξL : (ξ : K) ∈ (L_ideal : FractionalIdeal (𝓞 K)⁰ K) := hmem_L g hg.1 ξ hfin
        have harg : InfiniteAdeleRing.ringEquiv_mixedSpace K
            (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])).1 =
            mixedEmbedding K (ξ : K) * e g := by
          rw [AdeleRing.fst_mul, map_mul, AdeleRing.algebraMap_fst_def,
            InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
        have hnorm_ge : ‖mixedEmbedding K (ξ : K)‖ ≤ R * ‖mixedEmbedding K (ξ : K) * e g‖ := by
          have hinv_mul : e g * e_inv g = 1 := by
            simp only [e, e_inv, ← map_mul]
            have h1 : (g : 𝔸[K]).1 * ((g⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).1 = 1 := by
              change ((g * g⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).1 = 1
              rw [mul_inv_cancel, Units.val_one]; rfl
            rw [h1, map_one]
          have hmul_id : mixedEmbedding K (ξ : K) = (mixedEmbedding K (ξ : K) * e g) * e_inv g := by
            rw [mul_assoc, hinv_mul, mul_one]
          have hsub : ‖(mixedEmbedding K (ξ : K) * e g) * e_inv g‖ ≤
              ‖mixedEmbedding K (ξ : K) * e g‖ * ‖e_inv g‖ := norm_mul_le _ _
          rw [← hmul_id] at hsub
          have hgR : ‖e_inv g‖ ≤ R := le_of_lt hg.2
          calc ‖mixedEmbedding K (ξ : K)‖
              ≤ ‖mixedEmbedding K (ξ : K) * e g‖ * ‖e_inv g‖ := hsub
            _ ≤ ‖mixedEmbedding K (ξ : K) * e g‖ * R :=
                mul_le_mul_of_nonneg_left hgR (norm_nonneg _)
            _ = R * ‖mixedEmbedding K (ξ : K) * e g‖ := mul_comm _ _
        have h1add : 1 + ‖mixedEmbedding K (ξ : K)‖ ≤
            max 1 R * (1 + ‖mixedEmbedding K (ξ : K) * e g‖) := by
          have h1le : 1 ≤ max 1 R := le_max_left 1 R
          have hRle : R ≤ max 1 R := le_max_right 1 R
          nlinarith [norm_nonneg (mixedEmbedding K (ξ : K) * e g)]
        have hval_eq : ‖adelicPureTensor K f_inf
            (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
              (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ =
            ‖f_inf (mixedEmbedding K (ξ : K) * e g)‖ := by
          have hsnd : (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])).2 =
              algebraMap K 𝔸ᶠ[K] (ξ : K) * (g : 𝔸[K]).2 := rfl
          rw [adelicPureTensor_apply, harg, hsnd, Set.indicator_of_mem hfin, mul_one]
        rw [hval_eq]
        simp only [bound, ite_eq_left_iff.mpr fun h ↦ (h hξL).elim]
        have hpos : 0 < (1 + ‖mixedEmbedding K (ξ : K)‖) ^ k := by positivity
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]
        calc ‖f_inf (mixedEmbedding K (ξ : K) * e g)‖ * (1 + ‖mixedEmbedding K (ξ : K)‖) ^ k
            ≤ ‖f_inf (mixedEmbedding K (ξ : K) * e g)‖ *
                (max 1 R ^ k * (1 + ‖mixedEmbedding K (ξ : K) * e g‖) ^ k) := by
              rw [← mul_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1add k)
                (norm_nonneg _)
          _ = max 1 R ^ k *
                ((1 + ‖mixedEmbedding K (ξ : K) * e g‖) ^ k *
                  ‖f_inf (mixedEmbedding K (ξ : K) * e g)‖) := by ring
          _ ≤ max 1 R ^ k * C :=
              mul_le_mul_of_nonneg_left (hC _) (by positivity)
          _ = C * max 1 R ^ k := mul_comm _ _
      · have hsnd : (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])).2 =
            algebraMap K 𝔸ᶠ[K] (ξ : K) * (g : 𝔸[K]).2 := rfl
        rw [adelicPureTensor_apply, hsnd, Set.indicator_of_notMem hfin, mul_zero, norm_zero]
        by_cases hξL : (ξ : K) ∈ (L_ideal : FractionalIdeal (𝓞 K)⁰ K)
        · simp only [bound, ite_eq_left_iff.mpr fun h ↦ (h hξL).elim]
          positivity
        · simp only [bound, ite_eq_right_iff.mpr fun h ↦ (hξL h).elim, le_refl]
  exact hcontOn.continuousAt ((hWf_open.inter hWinf_open).mem_nhds ⟨hg₀_Wf, hg₀_Winf⟩)

/-- For every `f ∈ adelicSchwartz K`, the unlifted theta function `adelicThetaLift K f : 𝕀_K → ℂ`
is continuous. -/
theorem continuous_adelicThetaLift {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K) :
    Continuous (adelicThetaLift K f) := by
  obtain ⟨n, fi, ff, hff, rfl⟩ := exists_finset_pureTensor_of_mem_adelicSchwartz K hf
  have hsplit : adelicThetaLift K (∑ i : Fin n, adelicPureTensor K (fi i) (ff i)) =
      fun g ↦ ∑ i : Fin n, adelicThetaLift K (adelicPureTensor K (fi i) (ff i)) g := by
    ext g
    rw [adelicThetaLift_eq_tsum]
    have hsum : ∀ i : Fin n, Summable fun ξ : Kˣ ↦
        adelicPureTensor K (fi i) (ff i) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])) := fun i ↦ by
      simpa using summable_adelicSchwartz_units_mul_add K
        (adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)) g 0
    simp_rw [Finset.sum_apply]
    rw [Summable.tsum_finsetSum fun i _ ↦ hsum i]
    refine Finset.sum_congr rfl fun i _ ↦ (adelicThetaLift_eq_tsum K _ g).symm
  rw [hsplit]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  obtain ⟨I, s, c, _, hdecomp⟩ := exists_coset_indicator_decomp_of_mem_localSchwartz (hff i)
  have hpure : adelicThetaLift K (adelicPureTensor K (fi i) (ff i)) =
      fun g : IdeleGroup (𝓞 K) K ↦ ∑ x ∈ s, c x * ∑' ξ : Kˣ,
        adelicPureTensor K (fi i)
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])) := by
    ext g
    rw [adelicThetaLift_eq_tsum]
    have hterm : ∀ ξ : Kˣ,
        adelicPureTensor K (fi i) (ff i) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])) =
        ∑ x ∈ s, c x * adelicPureTensor K (fi i)
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])) := by
      intro ξ
      simp only [adelicPureTensor_apply, hdecomp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hterm]
    have hsx : ∀ x ∈ s, Summable fun ξ : Kˣ ↦ c x * adelicPureTensor K (fi i)
        (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])) := fun x _ ↦ by
      have hind_mem : (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
        TauCeti.localSchwartz_indicator_isCompact_isOpen
          ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
          ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1
      have h1 := summable_adelicSchwartz_units_mul_add K
        (adelicPureTensor_mem_adelicSchwartz K (fi i) hind_mem) g 0
      simpa using h1.mul_left (c x)
    rw [Summable.tsum_finsetSum hsx]
    refine Finset.sum_congr rfl fun x _ ↦ tsum_mul_left
  rw [hpure]
  refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
  exact continuous_iff_continuousAt.mpr fun g₀ ↦
    continuousAt_tsum_pureTensor_indicator_coset K (fi i) I x g₀

/-- **Global adelic `θ`-function** `Φ_K(f) ∈ C(C_K, ℂ)` for `f ∈ adelicSchwartz K`, obtained by
descending `g' ↦ ∑' ξ : Kˣ, f (ξ * g')` along the quotient `𝕀_K → C_K = 𝕀_K / Kˣ`. -/
def adelicTheta (f : adelicSchwartz K) : C(IdeleClassGroup (𝓞 K) K, ℂ) where
  toFun := Quotient.lift (adelicThetaLift K f.val) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
      (QuotientGroup.leftRel_apply).mp hrel
    obtain ⟨u, hu⟩ := hmem
    have hg₂ : g₂ = g₁ * IdeleGroup.unitEmbedding (𝓞 K) K u := by
      rw [hu, mul_inv_cancel_left]
    rw [hg₂, adelicThetaLift_mul_unitEmbedding]
  continuous_toFun := by
    refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
    exact continuous_adelicThetaLift K f.property

/-- Evaluation of `adelicTheta K f` on the idele class of an idele `g : 𝕀_K`. -/
@[simp]
theorem adelicTheta_mk (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta K f (g : IdeleClassGroup (𝓞 K) K) =
      ∑' ξ : Kˣ, f.val (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])) := by
  change adelicThetaLift K f.val g = _
  exact adelicThetaLift_eq_tsum K f.val g

/-- Additivity of `adelicTheta K`. -/
theorem adelicTheta_add (f₁ f₂ : adelicSchwartz K) :
    adelicTheta K (f₁ + f₂) = adelicTheta K f₁ + adelicTheta K f₂ := by
  ext c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  simp only [adelicTheta_mk, _root_.add_apply, Submodule.coe_add, Pi.add_apply]
  have h1 := summable_adelicSchwartz_units_mul_add K f₁.property g 0
  have h2 := summable_adelicSchwartz_units_mul_add K f₂.property g 0
  simp only [add_zero] at h1 h2
  exact h1.tsum_add h2

/-- Scalar homogeneity of `adelicTheta K`. -/
theorem adelicTheta_smul (c : ℂ) (f : adelicSchwartz K) :
    adelicTheta K (c • f) = c • adelicTheta K f := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  simp only [adelicTheta_mk, _root_.smul_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  exact tsum_mul_left

/-- The `ℂ`-linear adelic `θ`-function operator `Φ_K : 𝒮(𝔸_K) →ₗ[ℂ] C(C_K, ℂ)`. -/
def adelicThetaLinearMap : adelicSchwartz K →ₗ[ℂ] C(IdeleClassGroup (𝓞 K) K, ℂ) where
  toFun := adelicTheta K
  map_add' := adelicTheta_add K
  map_smul' := adelicTheta_smul K

@[simp]
theorem adelicThetaLinearMap_apply (f : adelicSchwartz K) :
    adelicThetaLinearMap K f = adelicTheta K f := by
  unfold adelicThetaLinearMap
  rfl

/-- The full global adelic `Θ`-function `Θ_K(f)(g) = ∑' ξ : K, f (ξ * g') = f 0 + Φ_K(f)(g)`
as a continuous function on `C_K`. -/
def adelicThetaFull (f : adelicSchwartz K) : C(IdeleClassGroup (𝓞 K) K, ℂ) :=
  ContinuousMap.const _ (f.val 0) + adelicTheta K f

/-- `Θ_K(f)(g) = f 0 + Φ_K(f)(g)` on `C_K`. -/
theorem adelicThetaFull_eq_add_adelicTheta (f : adelicSchwartz K)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaFull K f c = f.val 0 + adelicTheta K f c := by
  unfold adelicThetaFull
  rfl

/-- Evaluation of `adelicThetaFull K f` on the idele class of an idele `g : 𝕀_K`:
`Θ_K(f)([g]) = ∑' ξ : K, f (ξ * g)`. -/
theorem adelicThetaFull_mk (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaFull K f (g : IdeleClassGroup (𝓞 K) K) =
      ∑' ξ : K, f.val (algebraMap K 𝔸[K] ξ * (g : 𝔸[K])) := by
  rw [adelicThetaFull_eq_add_adelicTheta, adelicTheta_mk]
  have hsum := summable_adelicSchwartz_mul_add K f.property g 0
  simp only [add_zero] at hsum
  have hsplit := tsum_field_eq_zero_add_tsum_units K hsum
  simpa using hsplit.symm

/-! ### Part 3: Global Adelic Poisson Summation and Adelic Riemann–Roch Theorem -/

/-- **Global Adelic Poisson Summation** on a pure tensor `f_∞ ⊗ 1_{a + Î}` (`a ∈ K`). -/
private lemma adelicPoissonSummation_pureTensor_indicator_coset
    (f_inf : 𝓢(mixedSpace K, ℂ)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : K) :
    ∑' ξ : K, adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] ξ) =
    ∑' η : K, adelicFourierFun K
      (adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ)))) (algebraMap K 𝔸[K] η) := by
  have hlhs : ∑' ξ : K, adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] ξ) =
      ∑' ℓ : idealLattice K I, f_inf (mixedEmbedding K a + (ℓ : mixedSpace K)) := by
    let e : K ≃ K := Equiv.addLeft a
    rw [← e.tsum_eq]
    have hterm : ∀ ζ : K,
        adelicPureTensor K f_inf
          (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (e ζ)) =
        (I : Set K).indicator (fun ζ ↦ f_inf (mixedEmbedding K a + mixedEmbedding K ζ)) ζ := by
      intro ζ
      have heζ : e ζ = a + ζ := rfl
      have h1 : InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K 𝔸[K] (a + ζ)).1 =
          mixedEmbedding K a + mixedEmbedding K ζ := by
        rw [AdeleRing.algebraMap_fst_def, map_add, map_add,
          ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K,
          ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K]
      have h2 : (algebraMap K 𝔸[K] (a + ζ)).2 = algebraMap K 𝔸ᶠ[K] a + algebraMap K 𝔸ᶠ[K] ζ := by
        rw [AdeleRing.algebraMap_snd_def, map_add]
      rw [heζ, adelicPureTensor_apply, h1, h2]
      have hmem_iff : algebraMap K 𝔸ᶠ[K] a + algebraMap K 𝔸ᶠ[K] ζ ∈
          (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) ↔
          ζ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← algebraMap_mem_finiteIdealHat_iff I ζ]
        constructor
        · rintro ⟨u, hu, heq⟩; rwa [← add_left_cancel heq]
        · intro h; exact ⟨algebraMap K 𝔸ᶠ[K] ζ, h, rfl⟩
      by_cases hζ : ζ ∈ (I : FractionalIdeal (𝓞 K)⁰ K)
      · rw [Set.indicator_of_mem (hmem_iff.mpr hζ), mul_one, Set.indicator_of_mem hζ]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hζ), mul_zero, Set.indicator_of_notMem hζ]
    simp_rw [hterm]
    rw [← tsum_subtype_eq_of_support_subset (s := (I : Set K))]
    · rw [← (idealEquivIdealLattice K I).tsum_eq]
      refine tsum_congr fun x ↦ ?_
      rw [Set.indicator_of_mem x.property, coe_idealEquivIdealLattice]
    · intro x hx
      by_contra hnot
      exact hx (Set.indicator_of_notMem hnot _)
  have hpois := tsum_eq_tsum_mixedDual_mixedFourier K (idealLattice K I) f_inf (mixedEmbedding K a)
  let J := traceDualIdeal K I
  have hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) := coe_traceDualIdeal K I
  have hinv_mem : ∀ m : mixedDual K (idealLattice K I),
      (traceToEuclidean K).symm (m : mixedSpace K) ∈ idealLattice K J := fun m ↦ by
    have := comap_mixedDual_idealLattice (K := K) hJ
    have hm' : (traceToEuclidean K).symm (m : mixedSpace K) ∈
        ZLattice.comap ℝ (mixedDual K (idealLattice K I)) (traceToEuclidean K).toLinearMap := by
      simp [ZLattice.mem_comap]
    rwa [this] at hm'
  let eDual : (J : FractionalIdeal (𝓞 K)⁰ K) ≃ mixedDual K (idealLattice K I) :=
    { toFun := fun η ↦ ⟨traceToEuclidean K (mixedEmbedding K η.val), by
        rw [mixedDual_idealLattice hJ]
        exact ⟨mixedEmbedding K η.val,
          (mixedEmbedding.mem_idealLattice K J).mpr ⟨η.val, η.property, rfl⟩, rfl⟩⟩
      invFun := fun m ↦ (idealEquivIdealLattice K J).symm ⟨_, hinv_mem m⟩
      left_inv := fun η ↦ by
        apply (idealEquivIdealLattice K J).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        simp [coe_idealEquivIdealLattice]
      right_inv := fun m ↦ by
        apply Subtype.ext
        change traceToEuclidean K (mixedEmbedding K _) = (m : mixedSpace K)
        have h1 : mixedEmbedding K ((idealEquivIdealLattice K J).symm
            ⟨(traceToEuclidean K).symm (m : mixedSpace K), hinv_mem m⟩).val =
            (traceToEuclidean K).symm (m : mixedSpace K) := by
          rw [← coe_idealEquivIdealLattice K J, Equiv.apply_symm_apply]
        rw [h1, ContinuousLinearEquiv.apply_symm_apply] }
  rw [hlhs, hpois, ← eDual.tsum_eq]
  have hcov : (ZLattice.covolume (idealLattice K I) : ℂ)⁻¹ =
      ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
        (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
        (((2 : ℝ) ^ nrComplexPlaces K : ℝ) : ℂ)) := by
    have h1 := NumberField.mixedEmbedding.covolume_idealLattice (K := K) I
    rw [h1, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hIpos : (0 : ℝ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
      have hne := FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.val) (Ne.symm hne)
    have hDpos : (0 : ℝ) < Real.sqrt ((discr K).natAbs : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K)))
    have hreal : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt ((discr K).natAbs : ℝ))⁻¹ =
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
          (Real.sqrt ((discr K).natAbs : ℝ))⁻¹) * (2 : ℝ) ^ nrComplexPlaces K := by
      rw [inv_pow]
      field_simp [hIpos.ne', hDpos.ne']
    exact_mod_cast hreal
  rw [hcov, ← tsum_mul_left]
  symm
  rw [adelicFourierFun_pureTensor]
  have hrhs_term : ∀ η : K,
      adelicPureTensor K (archTraceFourier K f_inf)
        (finiteAdelicFourier K
          (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ)))) (algebraMap K 𝔸[K] η) =
      (J : Set K).indicator (fun η ↦
        ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
          (Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
          (((2 : ℝ) ^ nrComplexPlaces K : ℝ) : ℂ)) *
        (mixedFourier K f_inf (traceToEuclidean K (mixedEmbedding K η)) *
          Complex.exp (2 * Real.pi * Complex.I *
            mixedInner K (mixedEmbedding K a) (traceToEuclidean K (mixedEmbedding K η))))) η := by
    intro η
    have h1 : InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K 𝔸[K] η).1 =
        mixedEmbedding K η := by
      rw [AdeleRing.algebraMap_fst_def, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    have h2 : (algebraMap K 𝔸[K] η).2 = algebraMap K 𝔸ᶠ[K] η := rfl
    rw [adelicPureTensor_apply, h1, h2,
      finiteAdelicFourier_indicator_coset K I (algebraMap K 𝔸ᶠ[K] a) (algebraMap K 𝔸ᶠ[K] η),
      archTraceFourier_apply, ← map_mul, finiteAddChar_algebraMap]
    have hmem_iff : algebraMap K 𝔸ᶠ[K] η ∈ finiteIdealHat K J ↔
        η ∈ (J : FractionalIdeal (𝓞 K)⁰ K) :=
      algebraMap_mem_finiteIdealHat_iff J η
    by_cases hη : η ∈ (J : FractionalIdeal (𝓞 K)⁰ K)
    · rw [Set.indicator_of_mem (hmem_iff.mpr hη), mul_one, Set.indicator_of_mem hη,
        mixedInner_mixedEmbedding_traceToEuclidean, Real.fourierChar_apply]
      have hexp : Complex.exp (((2 * Real.pi * ((Algebra.trace ℚ K (a * η) : ℚ) : ℝ) : ℝ) : ℂ) *
            Complex.I) =
          Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ K (a * η) : ℚ) : ℝ)) := by
        congr 1; push_cast; ring
      rw [hexp]
      ring
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hη), mul_zero, mul_zero,
        Set.indicator_of_notMem hη]
  simp_rw [hrhs_term]
  rw [← tsum_subtype_eq_of_support_subset (s := (J : Set K))]
  · refine tsum_congr fun η ↦ ?_
    rw [Set.indicator_of_mem η.property]
    rfl
  · intro x hx
    by_contra hnot
    exact hx (Set.indicator_of_notMem hnot _)

/-- Helper: `adelicFourierFun K` commutes with finite sums of elements of `adelicSchwartz K`. -/
private lemma adelicFourierFun_finsetSum {ι : Type*} (t : Finset ι) (u : ι → (𝔸[K] → ℂ))
    (hu : ∀ x ∈ t, u x ∈ adelicSchwartz K) :
    adelicFourierFun K (∑ x ∈ t, u x) = ∑ x ∈ t, adelicFourierFun K (u x) := by
  have hF0 : adelicFourierFun K 0 = 0 := by
    have h0 := adelicFourierFun_smul K 0 (0 : 𝔸[K] → ℂ)
    simpa using h0
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hF0
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      adelicFourierFun_add K (hu a (Finset.mem_insert_self _ _))
        (Submodule.sum_mem _ fun b hb ↦ hu b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hu b (Finset.mem_insert_of_mem hb)]

/-- **Global Adelic Poisson Summation Formula**:
for every `f ∈ adelicSchwartz K`,
`∑' ξ : K, f (algebraMap K 𝔸[K] ξ) = ∑' η : K, adelicFourierFun K f (algebraMap K 𝔸[K] η)`. -/
theorem adelicPoissonSummation {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K) :
    ∑' ξ : K, f (algebraMap K 𝔸[K] ξ) =
      ∑' η : K, adelicFourierFun K f (algebraMap K 𝔸[K] η) := by
  obtain ⟨n, fi, ff, hff, rfl⟩ := exists_finset_pureTensor_of_mem_adelicSchwartz K hf
  have hpure : ∀ (f_inf : 𝓢(mixedSpace K, ℂ)) (f_fin : 𝔸ᶠ[K] → ℂ),
      f_fin ∈ TauCeti.localSchwartz 𝔸ᶠ[K] →
      ∑' ξ : K, adelicPureTensor K f_inf f_fin (algebraMap K 𝔸[K] ξ) =
        ∑' η : K, adelicFourierFun K (adelicPureTensor K f_inf f_fin) (algebraMap K 𝔸[K] η) := by
    intro f_inf f_fin hf_fin
    obtain ⟨I, s, c, _, hdecomp⟩ := exists_coset_indicator_decomp_of_mem_localSchwartz hf_fin
    have hpt_eq : adelicPureTensor K f_inf f_fin =
        ∑ x ∈ s, c x • adelicPureTensor K f_inf
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) := by
      ext a
      simp only [adelicPureTensor_apply, hdecomp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hind_mem : ∀ x ∈ s,
        (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] := fun x _ ↦
      TauCeti.localSchwartz_indicator_isCompact_isOpen
        ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
        ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1
    have hmem_term : ∀ x ∈ s, c x • adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) ∈ adelicSchwartz K := fun x hx ↦
      Submodule.smul_mem _ _ (adelicPureTensor_mem_adelicSchwartz K f_inf (hind_mem x hx))
    have hFs := adelicFourierFun_finsetSum K s (fun x ↦ c x • adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ)))) hmem_term
    rw [hpt_eq]
    simp_rw [hFs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Summable.tsum_finsetSum (fun x hx ↦
          ((summable_norm_adelicSchwartz_diag K
            (adelicPureTensor_mem_adelicSchwartz K f_inf (hind_mem x hx))).of_norm).mul_left (c x)),
        Summable.tsum_finsetSum (fun x hx ↦
          (summable_norm_adelicSchwartz_diag K
            (adelicFourierFun_mem_adelicSchwartz K (hmem_term x hx))).of_norm)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [adelicFourierFun_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [tsum_mul_left, tsum_mul_left, adelicPoissonSummation_pureTensor_indicator_coset]
  have hFu := adelicFourierFun_finsetSum K Finset.univ
    (fun i : Fin n ↦ adelicPureTensor K (fi i) (ff i))
    fun i _ ↦ adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)
  simp_rw [hFu, Finset.sum_apply]
  rw [Summable.tsum_finsetSum (fun i _ ↦
        (summable_norm_adelicSchwartz_diag K
          (adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i))).of_norm),
      Summable.tsum_finsetSum (fun i _ ↦
        (summable_norm_adelicSchwartz_diag K
          (adelicFourierFun_mem_adelicSchwartz K
            (adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)))).of_norm)]
  exact Finset.sum_congr rfl fun i _ ↦ hpure (fi i) (ff i) (hff i)

/-- **Adelic Riemann–Roch Theorem (Full `Θ`-form)**:
for every `f ∈ adelicSchwartz K` and every idele class `c ∈ C_K`,
`Θ_K(f)(c) = |c|_K⁻¹ * Θ_K(𝓕 f)(c⁻¹)`. -/
theorem adelicRiemannRoch_full (f : adelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaFull K f c =
      (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicThetaFull K (adelicFourier K f) c⁻¹ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_inv, adelicThetaFull_mk, adelicThetaFull_mk, ideleClassNorm_mk]
  have hpois := adelicPoissonSummation K (dilate_mem_adelicSchwartz K f.property g)
  have hlhs : (∑' ξ : K, f.val (algebraMap K 𝔸[K] ξ * (g : 𝔸[K]))) =
      ∑' ξ : K, f.val ((g : 𝔸[K]) * algebraMap K 𝔸[K] ξ) :=
    tsum_congr fun ξ ↦ by rw [mul_comm]
  rw [hlhs, hpois]
  simp_rw [adelicFourierFun_dilate K f.property g, tsum_mul_left, coe_adelicFourier]
  congr 1
  refine tsum_congr fun η ↦ ?_
  rw [mul_comm]

/-- **Adelic Riemann–Roch Theorem (Tate's Theorem)**:
for every `f ∈ adelicSchwartz K` and every idele class `c ∈ C_K`,
`Φ_K(f)(c) = |c|_K⁻¹ * Φ_K(𝓕 f)(c⁻¹) + |c|_K⁻¹ * (𝓕 f)(0) - f(0)`. -/
theorem adelicRiemannRoch (f : adelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicTheta K f c =
      (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicTheta K (adelicFourier K f) c⁻¹ +
      (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * (adelicFourier K f).val 0 - f.val 0 := by
  have h := adelicRiemannRoch_full K f c
  rw [adelicThetaFull_eq_add_adelicTheta, adelicThetaFull_eq_add_adelicTheta] at h
  linear_combination h

/-- **Adelic Riemann–Roch on `𝒮₀(𝔸_K)`**:
when `f 0 = 0` and `(𝓕 f) 0 = 0`, the boundary terms vanish and
`Φ_K(f)(c) = |c|_K⁻¹ * Φ_K(𝓕 f)(c⁻¹)`. -/
theorem adelicRiemannRoch_of_mem_adelicSchwartzZero {f : adelicSchwartz K}
    (hf : f ∈ adelicSchwartzZero K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicTheta K f c =
      (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicTheta K (adelicFourier K f) c⁻¹ := by
  have hf' := (mem_adelicSchwartzZero_iff (K := K)).mp hf
  rw [adelicRiemannRoch, hf'.1, hf'.2, mul_zero, add_zero, sub_zero]

end NumberField.AdelicTheta
