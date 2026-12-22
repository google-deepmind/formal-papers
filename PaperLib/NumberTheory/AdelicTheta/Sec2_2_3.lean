/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.FiniteAdelicFourier
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.AdelicSchwartz
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.ThetaOperator
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.ThetaDecay
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.ThetaUniform

import TauCeti.NumberTheory.LFunctions.Theta.Inversion

/-!
# Section 2.2.3: The Global Adelic Theta-Function Operator `Φ_K : 𝒮(𝔸_K) → C(C_K)`

This umbrella module exports the complete Section 2.2.3 theory of the global adelic
`θ`-function operator `Φ_K : 𝒮(𝔸_K) →ₗ[ℂ] C(C_K, ℂ)` for an arbitrary number field `K`:

1. **Finite-adelic Haar measure, additive character, and Fourier transform**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.FiniteAdelicFourier`):
   * compact open ideal subgroups `finiteIdealHat K I`, coset decompositions of
     `TauCeti.localSchwartz 𝔸ᶠ[K]`, the self-dual finite-adelic Haar measure `finiteAdelicHaar K`
     normalized by `μ_f(𝒪̂_K) = |d_K|^{-1/2}`, the canonical additive character `finiteAddChar K`
     trivial on `K` and on the inverse different `𝔇_K⁻¹`, and the finite-adelic Fourier transform
     `finiteAdelicFourier K` with scaling and Fourier inversion.

2. **Global Schwartz–Bruhat space and global Fourier transform**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.AdelicSchwartz`):
   * the self-dual archimedean Haar measure `archSelfDualHaar K = 2^{r₂} · volume` giving
     `𝔸_K / K` exact product volume `1`
     (`archSelfDualHaar_fundamentalDomain_mul_finiteAdelicHaar_integralAdeles`),
   * the archimedean trace-Fourier transform `archTraceFourier K`,
   * the global Schwartz–Bruhat space `adelicSchwartz K`, its invariance under translation and
     idelic dilation, the global Fourier transform `adelicFourier K : 𝒮(𝔸_K) →ₗ[ℂ] 𝒮(𝔸_K)`, and
   * the doubly-vanishing subspace `adelicSchwartzZero K = {f ∈ 𝒮(𝔸_K) | f 0 = 0 ∧ (𝓕 f) 0 = 0}`.

3. **The `θ`-function operators `Φ_K` and `Θ_K`, Poisson summation, and Adelic Riemann–Roch**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.ThetaOperator`):
   * absolute summability over `K` and `Kˣ` (`summable_norm_adelicSchwartz_mul_add`,
     `summable_norm_adelicSchwartz_units_mul_add`),
   * the continuous `Kˣ`-invariant lift `adelicThetaLift K` and its descent to the global adelic
     `θ`-function operator `adelicTheta K : adelicSchwartz K → C(IdeleClassGroup (𝓞 K) K, ℂ)`
     (`adelicThetaLinearMap K`),
   * the full Jacobi-type adelic `Θ`-function `adelicThetaFull K`,
   * global adelic Poisson summation (`adelicPoissonSummation`), and
   * **Tate's Adelic Riemann–Roch Theorem** (`adelicRiemannRoch`, `adelicRiemannRoch_full`,
     `adelicRiemannRoch_of_mem_adelicSchwartzZero`):
     `Φ_K(f)(c) = |c|_K⁻¹ · Φ_K(𝓕 f)(c⁻¹) + |c|_K⁻¹ · (𝓕 f)(0) - f(0)`.

4. **Sharp rapid-decay estimates and continuity of the lattice `ℓ¹`-norm functional**
   (`PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.ThetaDecay`,
   `PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.ThetaUniform`):
   * large-norm rapid decay (`exists_bound_adelicTheta_rpow_of_one_le`):
     `‖Φ_K(f)(c)‖ ≤ C · |c|_K^{-N}` for `|c|_K ≥ 1`,
   * small-norm sharp asymptotic (`exists_bound_adelicTheta_sub_boundary_of_le_one`):
     `‖Φ_K(f)(c) - (|c|_K⁻¹ · (𝓕 f)(0) - f(0))‖ ≤ C · |c|_K^N` for `|c|_K ≤ 1`,
   * two-sided rapid decay on `𝒮₀(𝔸_K)`
     (`exists_bound_adelicTheta_two_sided_of_mem_adelicSchwartzZero`),
   * continuity of `f_∞ ↦ ∑' ℓ : I, ‖f_∞ (ℓ * g_∞)‖` on `𝓢(mixedSpace K, ℂ)`
     (`continuous_tsum_norm_idealLattice`), and
   * uniform large-norm, small-norm, and two-sided rapid decay on the convex circled (balanced)
     hull of any bounded tensor set `B_∞ ⊗ B_f`
     (`exists_uniform_bound_adelicTheta_largeNorm_convexBalancedHull`,
     `exists_uniform_bound_adelicTheta_sub_boundary_convexBalancedHull`,
     `exists_uniform_bound_adelicTheta_two_sided_convexBalancedHull`).

5. **Concrete non-vacuity on every number field (and `K = ℚ`)**:
   * `standardAdelicGaussianSchwartz`: the nonzero pure tensor
     `e^{-π ‖x‖²} ⊗ 1_{𝒪̂_K} ∈ adelicSchwartz K`,
   * `nonempty_nonzero_adelicSchwartzZero`: an explicit nonzero element of `adelicSchwartzZero K`
     constructed as a linear combination of three dilated Gaussians tensored with `1_{𝒪̂_K}`,
     confirming non-vacuity of `adelicRiemannRoch_of_mem_adelicSchwartzZero` and of two-sided
     rapid decay on `K = ℚ` (`nonempty_nonzero_adelicSchwartzZero_rat`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
  TauCeti.NumberField.mixedEmbedding Topology
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open scoped BigOperators ENNReal NNReal NumberField NumberField.AdeleRing Pointwise Real
  SchwartzMap nonZeroDivisors

namespace NumberField.AdelicTheta

attribute [local instance] Classical.propDecidable

variable (K : Type*) [Field K] [NumberField K]

/-- The standard adelic Gaussian pure tensor `e^{-π ‖x‖²} ⊗ 1_{𝒪̂_K} ∈ adelicSchwartz K`. -/
def standardAdelicGaussianSchwartz : adelicSchwartz K :=
  ⟨adelicPureTensor K (archGaussianSchwartz (K := K) 1 fun _ ↦ zero_lt_one)
    ((integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ))),
    adelicPureTensor_mem_adelicSchwartz K _
      (TauCeti.localSchwartz_indicator_isCompact_isOpen
        (by
          have h := isCompact_finiteIdealHat (K := K) 1
          rwa [finiteIdealHat_one] at h)
        (by
          have h := isOpen_finiteIdealHat (K := K) 1
          rwa [finiteIdealHat_one] at h) 1)⟩

/-- `standardAdelicGaussianSchwartz K` takes value `1` at `0 : 𝔸[K]`, hence is nonzero. -/
theorem standardAdelicGaussian_zero : (standardAdelicGaussianSchwartz K).val 0 = 1 := by
  change adelicPureTensor K (archGaussianSchwartz (K := K) 1 fun _ ↦ zero_lt_one)
    ((integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ))) 0 = 1
  rw [adelicPureTensor_apply]
  have hfst : (0 : 𝔸[K]).1 = 0 := rfl
  have hsnd : (0 : 𝔸[K]).2 = 0 := rfl
  rw [hfst, hsnd, map_zero, archGaussianSchwartz_apply, archGaussian_zero,
    Set.indicator_of_mem (integralAdeles (𝓞 K) K).zero_mem, mul_one]

/-- `standardAdelicGaussianSchwartz K` is nonzero in `adelicSchwartz K`. -/
theorem standardAdelicGaussian_ne_zero : standardAdelicGaussianSchwartz K ≠ 0 := by
  intro h0
  have h1 := standardAdelicGaussian_zero K
  have h2 : (standardAdelicGaussianSchwartz K).val 0 = 0 := by
    rw [h0]
    rfl
  exact one_ne_zero (h1.symm.trans h2)

/-- Helper: value of `archTraceFourier K (archGaussianSchwartz (fun _ ↦ t) ht)` at `0`. -/
private lemma archTraceFourier_archGaussianSchwartz_const_zero (t : ℝ) (ht : 0 < t) :
    archTraceFourier K (archGaussianSchwartz (K := K) (fun _ ↦ t) (fun _ ↦ ht)) 0 =
      (((2 : ℝ) ^ nrComplexPlaces K : ℝ) : ℂ) *
        (((Real.sqrt (t ^ Module.finrank ℚ K))⁻¹ : ℝ) : ℂ) := by
  rw [archTraceFourier_apply, map_zero]
  have hF : mixedFourier K (archGaussianSchwartz (K := K) (fun _ ↦ t) (fun _ ↦ ht)) 0 =
      mixedFourier K (archGaussian (K := K) (fun _ ↦ t)) 0 := by
    have hfun : (archGaussianSchwartz (K := K) (fun _ ↦ t) (fun _ ↦ ht) : mixedSpace K → ℂ) =
        archGaussian (K := K) (fun _ ↦ t) :=
      funext (archGaussianSchwartz_apply _ _)
    rw [hfun]
  rw [hF, mixedFourier_archGaussian (fun _ ↦ t) (fun _ ↦ ht) 0, archGaussian_zero, mul_one]
  congr 3
  rw [archNorm_apply, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

/-- **Non-vacuity of `adelicSchwartzZero K`** for every number field `K`:
there exists a nonzero `f ∈ adelicSchwartz K` belonging to `adelicSchwartzZero K`
(i.e. `f 0 = 0` and `(adelicFourier K f) 0 = 0`).
Constructed explicitly as a linear combination of three dilated archimedean Gaussians
(`t = 1, 2, 4`) tensored with `1_{𝒪̂_K}`. -/
theorem nonempty_nonzero_adelicSchwartzZero :
    ∃ f : adelicSchwartz K, f ≠ 0 ∧ f ∈ adelicSchwartzZero K := by
  let ind : 𝔸ᶠ[K] → ℂ := (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ))
  have hind : ind ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
    TauCeti.localSchwartz_indicator_isCompact_isOpen
      (by have h := isCompact_finiteIdealHat (K := K) 1; rwa [finiteIdealHat_one] at h)
      (by have h := isOpen_finiteIdealHat (K := K) 1; rwa [finiteIdealHat_one] at h) 1
  have hind_zero : ind 0 = 1 :=
    Set.indicator_of_mem (integralAdeles (𝓞 K) K).zero_mem _
  have hind_one : ind 1 = 1 :=
    Set.indicator_of_mem (integralAdeles (𝓞 K) K).one_mem _
  let g : (t : ℝ) → (0 < t) → adelicSchwartz K := fun t ht ↦
    ⟨adelicPureTensor K (archGaussianSchwartz (K := K) (fun _ ↦ t) (fun _ ↦ ht)) ind,
      adelicPureTensor_mem_adelicSchwartz K _ hind⟩
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos (R := ℚ) (M := K)
  set α : ℝ := Real.sqrt ((2 : ℝ) ^ d)
  have hα_gt1 : 1 < α := by
    have hpow : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) hd_pos.ne'
    have h1 : Real.sqrt 1 < Real.sqrt ((2 : ℝ) ^ d) := Real.sqrt_lt_sqrt zero_le_one hpow
    simpa [α] using h1
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  have hα_sq : Real.sqrt ((4 : ℝ) ^ d) = α ^ 2 := by
    have h4 : (4 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ 2 := by
      calc (4 : ℝ) ^ d = ((2 : ℝ) ^ 2) ^ d := by norm_num
        _ = (2 : ℝ) ^ (2 * d) := (pow_mul 2 2 d).symm
        _ = (2 : ℝ) ^ (d * 2) := by rw [mul_comm]
        _ = ((2 : ℝ) ^ d) ^ 2 := pow_mul 2 d 2
    rw [h4, Real.sqrt_sq (by positivity), sq, Real.mul_self_sqrt (by positivity)]
  let f : adelicSchwartz K :=
    g 1 zero_lt_one + ((-(α + 1) : ℝ) : ℂ) • g 2 (by norm_num) +
      ((α : ℝ) : ℂ) • g 4 (by norm_num)
  have hg_zero : ∀ (t : ℝ) (ht : 0 < t), (g t ht).val 0 = 1 := fun t ht ↦ by
    change adelicPureTensor K (archGaussianSchwartz (K := K) (fun _ ↦ t) (fun _ ↦ ht)) ind 0 = 1
    rw [adelicPureTensor_apply]
    have hfst : (0 : 𝔸[K]).1 = 0 := rfl
    have hsnd : (0 : 𝔸[K]).2 = 0 := rfl
    rw [hfst, hsnd, map_zero, archGaussianSchwartz_apply, archGaussian_zero, hind_zero, mul_one]
  have hf_zero : f.val 0 = 0 := by
    change (g 1 zero_lt_one).val 0 + ((-(α + 1) : ℝ) : ℂ) * (g 2 (by norm_num)).val 0 +
      ((α : ℝ) : ℂ) * (g 4 (by norm_num)).val 0 = 0
    rw [hg_zero, hg_zero, hg_zero]
    push_cast
    ring
  have hFg_zero : ∀ (t : ℝ) (ht : 0 < t),
      (adelicFourier K (g t ht)).val 0 =
        ((((2 : ℝ) ^ nrComplexPlaces K : ℝ) : ℂ) *
          (((Real.sqrt (t ^ d))⁻¹ : ℝ) : ℂ)) * finiteAdelicFourier K ind 0 := fun t ht ↦ by
    rw [coe_adelicFourier]
    change adelicFourierFun K
      (adelicPureTensor K (archGaussianSchwartz (K := K) (fun _ ↦ t) (fun _ ↦ ht)) ind) 0 = _
    rw [adelicFourierFun_pureTensor, adelicPureTensor_apply]
    have hfst : (0 : 𝔸[K]).1 = 0 := rfl
    have hsnd : (0 : 𝔸[K]).2 = 0 := rfl
    rw [hfst, hsnd, map_zero, archTraceFourier_archGaussianSchwartz_const_zero]
  have hFf_zero : (adelicFourier K f).val 0 = 0 := by
    have hlin : adelicFourier K f =
        adelicFourier K (g 1 zero_lt_one) +
          ((-(α + 1) : ℝ) : ℂ) • adelicFourier K (g 2 (by norm_num)) +
          ((α : ℝ) : ℂ) • adelicFourier K (g 4 (by norm_num)) := by
      simp only [f, map_add, map_smul]
    rw [hlin]
    change (adelicFourier K (g 1 zero_lt_one)).val 0 +
      ((-(α + 1) : ℝ) : ℂ) * (adelicFourier K (g 2 (by norm_num))).val 0 +
      ((α : ℝ) : ℂ) * (adelicFourier K (g 4 (by norm_num))).val 0 = 0
    rw [hFg_zero, hFg_zero, hFg_zero, one_pow, Real.sqrt_one, inv_one, hα_sq]
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    push_cast
    field_simp [hα_ne]
    ring
  have hf_ne : f ≠ 0 := by
    intro h0
    have hex_u : ∃ r : ℝ, 0 < r ∧ Real.exp (-Real.pi * (r ^ 2 * mixedInner K 1 1)) <
        (2 * (α + 1))⁻¹ := by
      have h11_pos : 0 < mixedInner K 1 1 := by
        rw [mixedInner_self_eq_sum]
        refine Finset.sum_pos (fun w _ ↦ ?_) Finset.univ_nonempty
        have hw1 : normAtPlace w (1 : mixedSpace K) = 1 := by
          simp [normAtPlace]
        rw [hw1]
        norm_num
      have hlim : Tendsto (fun r : ℝ ↦ Real.exp (-Real.pi * (r ^ 2 * mixedInner K 1 1)))
          atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have hmul1 : Tendsto (fun r : ℝ ↦ r ^ 2 * mixedInner K 1 1) atTop atTop :=
          Tendsto.atTop_mul_const h11_pos hsq
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) hmul1
      have hev := (hlim.eventually (gt_mem_nhds (inv_pos.mpr (by linarith : 0 < 2 * (α + 1)))))
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
      exact ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left 1 R), hR _ (le_max_right 1 R)⟩
    obtain ⟨r, hr_pos, hu_lt⟩ := hex_u
    set t_rad : ℝ≥0ˣ := Units.mk0 ⟨r ^ d, by positivity⟩ (by
      intro h
      have : r ^ d = 0 := congrArg NNReal.toReal h
      exact (pow_pos hr_pos d).ne' this)
    have hr_rad : InfiniteAdeleRing.ringEquiv_mixedSpace K ((radialIdele K t_rad : 𝔸[K]).1) =
        r • (1 : mixedSpace K) := by
      rw [ringEquiv_mixedSpace_radialIdele]
      congr 1
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      change (r ^ d) ^ ((d : ℝ)⁻¹) = r
      rw [← Real.rpow_natCast r d, ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hd_ne,
        Real.rpow_one]
    have ha_val : ∀ (t : ℝ) (ht : 0 < t),
        (g t ht).val (radialIdele K t_rad : 𝔸[K]) =
          Real.exp (-Real.pi * (t * (r ^ 2 * mixedInner K 1 1))) := fun t ht ↦ by
      change adelicPureTensor K (archGaussianSchwartz (K := K) (fun _ ↦ t) (fun _ ↦ ht)) ind
        (radialIdele K t_rad : 𝔸[K]) = _
      rw [adelicPureTensor_apply, hr_rad]
      have hsnd : ((radialIdele K t_rad : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 = 1 := by
        rw [← IdeleGroup.coe_toFiniteIdele, toFiniteIdele_radialIdele, Units.val_one]
      rw [hsnd, hind_one, mul_one, archGaussianSchwartz_apply, archGaussian_const,
        mixedGaussian_apply]
      congr 3
      have hbil : mixedInner K (r • (1 : mixedSpace K)) (r • (1 : mixedSpace K)) =
          r ^ 2 * mixedInner K 1 1 := by
        simp only [← mixedInnerBilin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hbil]
    have hf_rad : f.val (radialIdele K t_rad : 𝔸[K]) = 0 := by rw [h0]; rfl
    have hre_rad : Real.exp (-Real.pi * (1 * (r ^ 2 * mixedInner K 1 1))) -
        (α + 1) * Real.exp (-Real.pi * (2 * (r ^ 2 * mixedInner K 1 1))) +
        α * Real.exp (-Real.pi * (4 * (r ^ 2 * mixedInner K 1 1))) = 0 := by
      have hfeq : f.val (radialIdele K t_rad : 𝔸[K]) =
          (g 1 zero_lt_one).val (radialIdele K t_rad : 𝔸[K]) +
          ((-(α + 1) : ℝ) : ℂ) * (g 2 (by norm_num)).val (radialIdele K t_rad : 𝔸[K]) +
          ((α : ℝ) : ℂ) * (g 4 (by norm_num)).val (radialIdele K t_rad : 𝔸[K]) := rfl
      rw [hfeq, ha_val, ha_val, ha_val] at hf_rad
      have hre' := congrArg Complex.re hf_rad
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.zero_re] at hre'
      linarith
    set u : ℝ := Real.exp (-Real.pi * (r ^ 2 * mixedInner K 1 1))
    have hu_pos : 0 < u := Real.exp_pos _
    have hu2 : Real.exp (-Real.pi * (2 * (r ^ 2 * mixedInner K 1 1))) = u ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hu4 : Real.exp (-Real.pi * (4 * (r ^ 2 * mixedInner K 1 1))) = u ^ 4 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [one_mul, hu2, hu4] at hre_rad
    have h1_lt : (α + 1) * u < 1 / 2 := by
      have hmul := mul_lt_mul_of_pos_left hu_lt (by linarith : 0 < α + 1)
      have heq : (α + 1) * (2 * (α + 1))⁻¹ = 1 / 2 := by field_simp [(by linarith : α + 1 ≠ 0)]
      linarith
    have hpos_lhs : 0 < u - (α + 1) * u ^ 2 + α * u ^ 4 := by
      have h1 : 0 < u * (1 - (α + 1) * u) := mul_pos hu_pos (by linarith)
      have h2 : 0 ≤ α * u ^ 4 := by positivity
      linarith
    linarith
  exact ⟨f, hf_ne, (mem_adelicSchwartzZero_iff (K := K)).mpr ⟨hf_zero, hFf_zero⟩⟩

/-- Concrete non-vacuity check on `K = ℚ`: there exists a nonzero `f ∈ adelicSchwartzZero ℚ`
satisfying the homogeneous Adelic Riemann–Roch functional equation and two-sided rapid decay
over `C_ℚ`. -/
theorem nonempty_nonzero_adelicSchwartzZero_rat :
    ∃ f : adelicSchwartz ℚ, f ≠ 0 ∧ f ∈ adelicSchwartzZero ℚ ∧
      (∀ c : IdeleClassGroup (𝓞 ℚ) ℚ,
        adelicTheta ℚ f c =
          (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) *
            adelicTheta ℚ (adelicFourier ℚ f) c⁻¹) ∧
      (∀ N : ℕ, ∃ C ≥ 0, ∀ c : IdeleClassGroup (𝓞 ℚ) ℚ,
        ‖adelicTheta ℚ f c‖ ≤
          C * min (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)))
            (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ))) := by
  obtain ⟨f, hf_ne, hf0⟩ := nonempty_nonzero_adelicSchwartzZero ℚ
  exact ⟨f, hf_ne, hf0, fun c ↦ adelicRiemannRoch_of_mem_adelicSchwartzZero ℚ hf0 c,
    fun N ↦ exists_bound_adelicTheta_two_sided_of_mem_adelicSchwartzZero ℚ hf0 N⟩

end NumberField.AdelicTheta
