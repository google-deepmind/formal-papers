/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Pseudodifferential.KatoMajdaParaproduct
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution

/-!
# Uniform Mollified Kato–Ponce Commutator Estimate

This module proves the uniform-in-`ε` commutator estimate for the mollified Bessel potential
operator `P_{s, ε} = J_ε Λ^s` (`s > 1`, `ε ∈ [0, 1]`):

* `TauCeti.exists_norm_toLp_kmCommS_le`: on scalar Schwartz functions,
  `‖[J_ε Λ^s, f] g‖_{L²} ≤ C (‖∇ f‖_∞ ‖g‖_{H^{s-1}} + ‖g‖_∞ ‖f‖_{H^s})` uniformly for `ε ∈ [0, 1]`.
* `TauCeti.exists_norm_commutator_kmMollCLM_le`: density extension to `(u, v) ∈ H^s × H^s`
  for `dim E < 2 (s - 1)` and `ε ∈ [0, 1]`.
* `TauCeti.exists_norm_commutator_kmMollLiftCLM_le`: density extension to
  `(u, v) ∈ H^s × H^{s-1}` for `dim E < 2 (s - 1)` and `ε ∈ (0, 1]`, with constant independent
  of `ε`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Filter Topology BesselPotentialSpace
open PaperLib.Analysis.Pseudodifferential
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff LineDeriv RealInnerProductSpace

namespace TauCeti

section CommutatorSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Commutator `[J_ε Λ^s, f] g = J_ε Λ^s (f · g) - f · (J_ε Λ^s g)` on scalar Schwartz
functions. -/
def kmCommS (s ε : ℝ) (f g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  mollBessel (kmBump E) s ε (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) -
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f (mollBessel (kmBump E) s ε g)

/-- Definitional unfolding of `kmCommS`. -/
theorem kmCommS_def (s ε : ℝ) (f g : 𝓢(E, ℂ)) :
    kmCommS s ε f g =
      mollBessel (kmBump E) s ε (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) -
        SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f (mollBessel (kmBump E) s ε g) := by
  rfl

/-- Pointwise evaluation of `kmCommS`. -/
@[simp]
theorem kmCommS_apply (s ε : ℝ) (f g : 𝓢(E, ℂ)) (x : E) :
    kmCommS s ε f g x =
      mollBessel (kmBump E) s ε
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) x -
        f x * mollBessel (kmBump E) s ε g x := by
  simp [kmCommS_def, SchwartzMap.pairing_apply_apply]

/-- `lpBlock (kmBump E) j` commutes with `mollBessel (kmBump E) s ε`. -/
theorem kmLPBlock_kmMollBessel (j : ℕ) (s ε : ℝ) (g : 𝓢(E, ℂ)) :
    lpBlock (kmBump E) j (mollBessel (kmBump E) s ε g) =
      mollBessel (kmBump E) s ε (lpBlock (kmBump E) j g) := by
  apply (FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) _).symm.trans
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ))
    (mollBessel (kmBump E) s ε (lpBlock (kmBump E) j g))]
  congr 1; ext ξ
  rw [fourier_lpBlock_apply, fourier_mollBessel_apply, fourier_mollBessel_apply,
    fourier_lpBlock_apply]
  ring

/-- `lpLow (kmBump E) m` commutes with `mollBessel (kmBump E) s ε`. -/
theorem kmLPLow_kmMollBessel (m : ℕ) (s ε : ℝ) (g : 𝓢(E, ℂ)) :
    lpLow (kmBump E) m (mollBessel (kmBump E) s ε g) =
      mollBessel (kmBump E) s ε (lpLow (kmBump E) m g) := by
  rw [lpLow_apply, lpLow_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ kmLPBlock_kmMollBessel j s ε g

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pairing_mul_comm (f g : 𝓢(E, ℂ)) :
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g =
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) g f := by
  ext x; simp [mul_comm]

/-- Continuity of `BesselPotentialSpace.toLp` (it is an isometry). -/
private lemma continuous_besselToLp (s : ℝ) :
    Continuous (fun u : H^{s}(E, ℂ) ↦ u.toLp) :=
  (isometry_iff_dist_eq.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← BesselPotentialSpace.toLp_sub,
      BesselPotentialSpace.norm_toLp_eq]).continuous

private lemma toLp_zero_schwartz :
    (0 : 𝓢(E, ℂ)).toLp 2 (volume : Measure E) = 0 :=
  map_zero (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E))

private lemma toLp_add_schwartz (f g : 𝓢(E, ℂ)) :
    (f + g).toLp 2 (volume : Measure E) =
      f.toLp 2 (volume : Measure E) + g.toLp 2 (volume : Measure E) :=
  map_add (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) f g

private lemma toLp_sub_schwartz (f g : 𝓢(E, ℂ)) :
    (f - g).toLp 2 (volume : Measure E) =
      f.toLp 2 (volume : Measure E) - g.toLp 2 (volume : Measure E) :=
  map_sub (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) f g

/-- Dyadic `L²` bound for `mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g)`:
`‖P_{s, ε} (Δ_k g)‖_{L²}² ≤ C (2^k)^{2s} ‖Δ_k g‖_{L²}²` uniformly in `ε` and `k`. -/
private lemma exists_norm_toLp_kmMollBessel_kmLPBlock_sq_le (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (k : ℕ) (g : 𝓢(E, ℂ)),
      ‖(mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g)).toLp 2 (volume : Measure E)‖ ^ 2 ≤
        C * ((2 : ℝ) ^ k) ^ (2 * s) *
          ‖(lpBlock (kmBump E) k g).toLp 2 (volume : Measure E)‖ ^ 2 := by
  obtain ⟨c, hc0, hc⟩ :=
    (kmBump E).exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley s
  refine ⟨c ^ 2, sq_nonneg c, fun ε k g ↦ ?_⟩
  have h1 : ‖(mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g)).toLp 2
        (volume : Measure E)‖ ^ 2 ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (lpBlock (kmBump E) k g)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_toLp_mollBessel_le (kmBump E) s ε (lpBlock (kmBump E) k g)) 2
  refine h1.trans ?_
  rw [norm_toBesselPotentialSpaceCLM_sq, norm_toLp_schwartz_sq_eq_integral_fourier,
    ← integral_const_mul]
  have hint_lhs : Integrable (fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 (lpBlock (kmBump E) k g) : 𝓢(E, ℂ)) ξ‖ ^ 2) volume := by
    have hmem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s (lpBlock (kmBump E) k g) 2
      two_ne_zero
    refine (hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (.of_forall fun ξ ↦ ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, smul_eq_mul, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2))]
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
    ring_nf
  have hint_rhs : Integrable (fun ξ : E ↦
      (c ^ 2 * ((2 : ℝ) ^ k) ^ (2 * s)) *
        ‖(𝓕 (lpBlock (kmBump E) k g) : 𝓢(E, ℂ)) ξ‖ ^ 2) volume :=
    ((𝓕 (lpBlock (kmBump E) k g) : 𝓢(E, ℂ)).memLp 2 two_ne_zero volume).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top |>.congr (.of_forall fun ξ ↦ by simp) |>.const_mul _
  refine integral_mono hint_lhs hint_rhs fun ξ ↦ ?_
  change (1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 (lpBlock (kmBump E) k g) : 𝓢(E, ℂ)) ξ‖ ^ 2 ≤
    c ^ 2 * ((2 : ℝ) ^ k) ^ (2 * s) * ‖(𝓕 (lpBlock (kmBump E) k g) : 𝓢(E, ℂ)) ξ‖ ^ 2
  by_cases h0 : (𝓕 (lpBlock (kmBump E) k g) : 𝓢(E, ℂ)) ξ = 0
  · rw [h0]; simp
  · have hψ : (kmBump E).inhomogeneousLittlewoodPaley k ξ ≠ 0 := by
      rw [fourier_lpBlock_apply] at h0; intro hz; simp [hz] at h0
    have hsq := pow_le_pow_left₀ (by positivity) (hc k ξ (subset_tsupport _ hψ)) 2
    rw [mul_pow, ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ (s / 2)), ← Real.rpow_mul (by positivity),
      ← Real.rpow_two (((2 : ℝ) ^ k) ^ s), ← Real.rpow_mul (by positivity)] at hsq
    have he1 : s / 2 * 2 = s := by ring
    have he2 : s * 2 = 2 * s := by ring
    rw [he1, he2] at hsq
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Piece 1 (low-high commutator)**:
`‖P_{s, ε} (T^N_f g) - T^N_f (P_{s, ε} g)‖_{L²} ≤ C ‖∇ f‖_∞ ‖g‖_{H^{s-1}}` uniformly for
`ε ∈ [0, 1]` and `N : ℕ`. -/
private lemma exists_norm_toLp_comm_bonyPara_le (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (f g : 𝓢(E, ℂ)) {Mg : ℝ}, 0 ≤ Mg →
      (∀ x, ‖fderiv ℝ (f : E → ℂ) x‖ ≤ Mg) →
        ‖(mollBessel (kmBump E) s ε (bonyPara (kmBump E) 2 N f g) -
            bonyPara (kmBump E) 2 N f (mollBessel (kmBump E) s ε g)).toLp 2
            (volume : Measure E)‖ ≤
          C * Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ := by
  obtain ⟨C_g, hCg0, hCg⟩ := exists_norm_fderiv_lpLow_le (E := E) (kmBump E)
  obtain ⟨C_m, hCm0, hCm⟩ := exists_integral_norm_mul_norm_fourierInv_kmEnlargedMoll_le (E := E) s
  obtain ⟨C_s, hCs0, hCs⟩ := exists_sum_sq_lpBlock_le (E := E) (kmBump E) (s - 1)
  refine ⟨Real.sqrt (5 * C_s) * C_g * C_m, by positivity, fun ε hε N f g {Mg} hMg hf ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  let w (k : ℕ) : 𝓢(E, ℂ) :=
    mollBessel (kmBump E) s ε (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (lpLow (kmBump E) (k - 2) f) (lpBlock (kmBump E) k g)) -
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow (kmBump E) (k - 2) f)
        (mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g))
  have hdiff_eq :
      mollBessel (kmBump E) s ε (bonyPara (kmBump E) 2 N f g) -
          bonyPara (kmBump E) 2 N f (mollBessel (kmBump E) s ε g) =
        ∑ k ∈ Finset.Ico 3 N, w k := by
    rw [bonyPara_def, bonyPara_def, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, kmLPBlock_kmMollBessel]
  have hw_supp (k : ℕ) (hk : k ∈ Finset.Ico 3 N) :
      Function.support ⇑(𝓕 (w k) : 𝓢(E, ℂ)) ⊆
        {ξ | (2 : ℝ) ^ k * (1 / 4) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ k * 4} := by
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow_lo : (2 : ℝ) ^ k * (1 / 4) = (2 : ℝ) ^ (k - 1) * ((kmBump E).rIn / 2) := by
      rw [kmBump_rIn, ← pow_sub_one_mul (by omega : k ≠ 0) (2 : ℝ)]
      ring
    have hpow_hi : (2 : ℝ) ^ (k + 1) * (kmBump E).rOut = (2 : ℝ) ^ k * 4 := by
      rw [kmBump_rOut, pow_succ]; ring
    rw [hpow_lo, ← hpow_hi]
    intro ξ hξ
    dsimp only [w] at hξ
    rw [Function.mem_support, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_sub,
      sub_apply, SchwartzMap.fourierTransformCLM_apply,
      SchwartzMap.fourierTransformCLM_apply] at hξ
    have hsep : 2 * (kmBump E).rOut ≤ (2 : ℝ) ^ 2 * (kmBump E).rIn := by simp; norm_num
    by_cases h1 : (𝓕 (mollBessel (kmBump E) s ε
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow (kmBump E) (k - 2) f)
          (lpBlock (kmBump E) k g))) : 𝓢(E, ℂ)) ξ ≠ 0
    · rw [fourier_mollBessel_apply] at h1
      have hne : (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
          (lpLow (kmBump E) (k - 2) f) (lpBlock (kmBump E) k g)) : 𝓢(E, ℂ)) ξ ≠ 0 := by
        intro h0; rw [h0] at h1; simp at h1
      exact support_fourier_pairing_lpLow_lpBlock_subset (kmBump E) hsep hk3 f g hne
    · push Not at h1
      have h2 : (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
          (lpLow (kmBump E) (k - 2) f)
          (lpBlock (kmBump E) k (mollBessel (kmBump E) s ε g))) : 𝓢(E, ℂ)) ξ ≠ 0 := by
        rw [kmLPBlock_kmMollBessel]
        intro h0; exact hξ (by rw [h1, h0, sub_self])
      exact support_fourier_pairing_lpLow_lpBlock_subset (kmBump E) hsep hk3 f
        (mollBessel (kmBump E) s ε g) h2
  have hw_shell (k : ℕ) (hk : k ∈ Finset.Ico 3 N) :
      ‖(w k).toLp 2 (volume : Measure E)‖ ^ 2 ≤
        (C_g * Mg * C_m) ^ 2 * ((2 : ℝ) ^ k) ^ (2 * (s - 1)) *
          ‖(lpBlock (kmBump E) k g).toLp 2 (volume : Measure E)‖ ^ 2 := by
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    set Fk : 𝓢(E, ℂ) := lpLow (kmBump E) (k - 2) f
    set Gk : 𝓢(E, ℂ) := lpBlock (kmBump E) k g
    set σ : 𝓢(E, ℂ) := enlargedBesselSymbol (kmBump E) (kmBump E) 3 s ε k
    set K : 𝓢(E, ℂ) := 𝓕⁻ σ
    have hK_int : Integrable (fun z : E ↦ ‖z‖ * ‖K z‖) volume := by
      simpa [pow_one] using K.integrable_pow_mul volume 1
    have hK_bd : ∫ z : E, ‖z‖ * ‖K z‖ ≤ C_m * ((2 : ℝ) ^ k) ^ (s - 1) := by
      have hcoe : (σ : E → ℂ) = fun ξ : E ↦
          (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * kmEnlargedMoll ε k ξ : ℝ) : ℂ) :=
        funext fun ξ ↦ by simp [σ, kmEnlargedMoll_apply]
      simpa [K, SchwartzMap.fourierInv_coe, hcoe] using hCm ε hε k
    let φ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z‖ * ‖K z‖)
    let ψ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ‖Gk y‖
    have hpt (x : E) :
        ENNReal.ofReal ‖w k x‖ ≤ ENNReal.ofReal (C_g * Mg) * (φ ⋆ₗ[volume] ψ) x := by
      have hwx : w k x = ∫ y : E, K (x - y) * ((Fk y - Fk x) * Gk y) := by
        have hw1 : mollBessel (kmBump E) s ε
            (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) Fk Gk) x =
            ∫ y : E, K (x - y) * (Fk y * Gk y) := by
          rw [mollBessel_pairing_lpLow_eq_enlarged (kmBump E) (kmBump E) (d := 2) (L := 3)
              (by norm_num) (by norm_num) (by simp; norm_num) hk3 s ε f g,
            SchwartzMap.fourierMultiplierCLM_apply_eq_integral]
          refine integral_congr_ae (.of_forall fun y ↦ by
            simp only [K, σ, SchwartzMap.fourierInv_coe, SchwartzMap.pairing_apply_apply,
              ContinuousLinearMap.mul_apply']
            rfl)
        have hw2 : mollBessel (kmBump E) s ε Gk x = ∫ y : E, K (x - y) * Gk y := by
          rw [mollBessel_lpBlock_eq_enlarged (kmBump E) (kmBump E) (L := 3) (by norm_num)
              (by simp; norm_num) s ε k g,
            SchwartzMap.fourierMultiplierCLM_apply_eq_integral]
          refine integral_congr_ae (.of_forall fun y ↦ by simp [K, σ, Gk])
        have hint1 : Integrable (fun y : E ↦ K (x - y) * (Fk y * Gk y)) volume := by
          refine ((K.integrable.norm.comp_sub_left x).mul_const
            (SchwartzMap.seminorm ℝ 0 0
              (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) Fk Gk))).mono'
            (by fun_prop) (.of_forall fun y ↦ ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h := SchwartzMap.le_seminorm ℝ 0 0
            (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) Fk Gk) y
          simpa [SchwartzMap.pairing_apply_apply, norm_iteratedFDeriv_zero] using h
        have hint2 : Integrable (fun y : E ↦ Fk x * (K (x - y) * Gk y)) volume := by
          refine ((K.integrable.norm.comp_sub_left x).mul_const
            (‖Fk x‖ * SchwartzMap.seminorm ℝ 0 0 Gk)).mono'
            (by fun_prop) (.of_forall fun y ↦ ?_)
          rw [norm_mul, norm_mul]
          have hg := SchwartzMap.le_seminorm ℝ 0 0 Gk y
          simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at hg
          calc ‖Fk x‖ * (‖K (x - y)‖ * ‖Gk y‖)
              = ‖K (x - y)‖ * (‖Fk x‖ * ‖Gk y‖) := by ring
            _ ≤ ‖K (x - y)‖ * (‖Fk x‖ * SchwartzMap.seminorm ℝ 0 0 Gk) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hg (norm_nonneg _)) (norm_nonneg _)
        rw [show w k x = mollBessel (kmBump E) s ε
                (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) Fk Gk) x -
              Fk x * mollBessel (kmBump E) s ε Gk x by
              simp only [w, Fk, Gk, sub_apply, SchwartzMap.pairing_apply_apply,
                ContinuousLinearMap.mul_apply'],
          hw1, hw2, ← integral_const_mul, ← integral_sub hint1 hint2]
        refine integral_congr_ae (.of_forall fun y ↦ by ring)
      have hconv_int : Integrable (fun z : E ↦ (‖z‖ * ‖K z‖) * ‖Gk (-z + x)‖) volume := by
        refine (hK_int.mul_const (SchwartzMap.seminorm ℝ 0 0 Gk)).mono'
          (by fun_prop) (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hg := SchwartzMap.le_seminorm ℝ 0 0 Gk (-z + x)
        simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at hg
        exact mul_le_mul_of_nonneg_left hg (by positivity)
      have hconv_sub : Integrable (fun y : E ↦ (‖x - y‖ * ‖K (x - y)‖) * ‖Gk y‖) volume := by
        have h := hconv_int.comp_sub_left x
        refine h.congr (.of_forall fun y ↦ ?_)
        dsimp only [Function.comp_def]
        rw [show -(x - y) + x = y by abel]
      have hreal : ‖w k x‖ ≤ (C_g * Mg) * ∫ z : E, (‖z‖ * ‖K z‖) * ‖Gk (-z + x)‖ := by
        rw [hwx]
        calc ‖∫ y : E, K (x - y) * ((Fk y - Fk x) * Gk y)‖
            ≤ ∫ y : E, ‖K (x - y) * ((Fk y - Fk x) * Gk y)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ y : E, (C_g * Mg) * ((‖x - y‖ * ‖K (x - y)‖) * ‖Gk y‖) := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                (hconv_sub.const_mul (C_g * Mg)) (.of_forall fun y ↦ ?_)
              dsimp only
              have hmvt : ‖Fk y - Fk x‖ ≤ (C_g * Mg) * ‖x - y‖ := by
                rw [norm_sub_rev x y]
                exact Convex.norm_image_sub_le_of_norm_fderiv_le
                  (fun z _ ↦ Fk.differentiableAt) (fun z _ ↦ hCg (k - 2) f hMg hf z)
                  convex_univ trivial trivial
              rw [norm_mul, norm_mul]
              calc ‖K (x - y)‖ * (‖Fk y - Fk x‖ * ‖Gk y‖)
                  ≤ ‖K (x - y)‖ * (((C_g * Mg) * ‖x - y‖) * ‖Gk y‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)) (norm_nonneg _)
                _ = (C_g * Mg) * ((‖x - y‖ * ‖K (x - y)‖) * ‖Gk y‖) := by ring
          _ = (C_g * Mg) * ∫ y : E, (‖x - y‖ * ‖K (x - y)‖) * ‖Gk y‖ := integral_const_mul _ _
          _ = (C_g * Mg) * ∫ z : E, (‖z‖ * ‖K z‖) * ‖Gk (-z + x)‖ := by
              congr 1
              have hch := integral_sub_left_eq_self
                (fun z : E ↦ (‖z‖ * ‖K z‖) * ‖Gk (-z + x)‖) volume x
              rw [← hch]
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only
              rw [show -(x - y) + x = y by abel]
      have hconv_eq :
          ENNReal.ofReal (∫ z : E, (‖z‖ * ‖K z‖) * ‖Gk (-z + x)‖) = (φ ⋆ₗ[volume] ψ) x := by
        rw [ofReal_integral_eq_lintegral_ofReal hconv_int (.of_forall fun _ ↦ by positivity),
          lconvolution_def]
        refine lintegral_congr fun z ↦ ?_
        exact ENNReal.ofReal_mul (by positivity)
      calc ENNReal.ofReal ‖w k x‖
          ≤ ENNReal.ofReal ((C_g * Mg) * ∫ z : E, (‖z‖ * ‖K z‖) * ‖Gk (-z + x)‖) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (C_g * Mg) * (φ ⋆ₗ[volume] ψ) x := by
            rw [ENNReal.ofReal_mul (mul_nonneg hCg0 hMg), hconv_eq]
    have hlint :
        ∫⁻ x : E, ENNReal.ofReal (‖w k x‖ ^ 2) ∂volume ≤
          ENNReal.ofReal ((C_g * Mg * C_m) ^ 2 * ((2 : ℝ) ^ k) ^ (2 * (s - 1)) *
            ‖Gk.toLp 2 (volume : Measure E)‖ ^ 2) := by
      have hφ_meas : AEMeasurable φ volume :=
        (ENNReal.continuous_ofReal.comp (continuous_norm.mul K.continuous.norm)).aemeasurable
      have hψ_meas : AEMeasurable ψ volume :=
        (ENNReal.continuous_ofReal.comp Gk.continuous.norm).aemeasurable
      have hyoung := lintegral_lconvolution_sq_le (μ := (volume : Measure E)) hφ_meas hψ_meas
      have hφ_int : ∫⁻ z : E, φ z ∂volume ≤ ENNReal.ofReal (C_m * ((2 : ℝ) ^ k) ^ (s - 1)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hK_int (.of_forall fun _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal hK_bd
      have hψ_int : ∫⁻ y : E, ψ y ^ 2 ∂volume =
          ENNReal.ofReal (‖Gk.toLp 2 (volume : Measure E)‖ ^ 2) := by
        rw [norm_toLp_schwartz_sq_eq_integral]
        have hGk_sq : Integrable (fun y : E ↦ ‖Gk y‖ ^ 2) volume :=
          (Gk.memLp 2 two_ne_zero volume).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
            |>.congr (.of_forall fun y ↦ by simp)
        rw [ofReal_integral_eq_lintegral_ofReal hGk_sq (.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun y ↦ ?_
        simp only [ψ, sq, ENNReal.ofReal_mul (norm_nonneg _)]
      calc ∫⁻ x : E, ENNReal.ofReal (‖w k x‖ ^ 2) ∂volume
          = ∫⁻ x : E, (ENNReal.ofReal ‖w k x‖) ^ 2 ∂volume :=
            lintegral_congr fun x ↦ by simp only [sq, ENNReal.ofReal_mul (norm_nonneg _)]
        _ ≤ ∫⁻ x : E, (ENNReal.ofReal (C_g * Mg) * (φ ⋆ₗ[volume] ψ) x) ^ 2 ∂volume :=
            lintegral_mono fun x ↦ pow_le_pow_left (hpt x) 2
        _ = ENNReal.ofReal (C_g * Mg) ^ 2 * ∫⁻ x : E, (φ ⋆ₗ[volume] ψ) x ^ 2 ∂volume := by
            simp_rw [mul_pow]
            exact lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (C_g * Mg) ^ 2 *
              ((∫⁻ z : E, φ z ∂volume) ^ 2 * ∫⁻ y : E, ψ y ^ 2 ∂volume) :=
            mul_le_mul_of_nonneg_left hyoung zero_le
        _ ≤ ENNReal.ofReal (C_g * Mg) ^ 2 *
              (ENNReal.ofReal (C_m * ((2 : ℝ) ^ k) ^ (s - 1)) ^ 2 *
                ENNReal.ofReal (‖Gk.toLp 2 (volume : Measure E)‖ ^ 2)) := by
            rw [hψ_int]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_left hφ_int 2) zero_le) zero_le
        _ = ENNReal.ofReal ((C_g * Mg * C_m) ^ 2 * ((2 : ℝ) ^ k) ^ (2 * (s - 1)) *
              ‖Gk.toLp 2 (volume : Measure E)‖ ^ 2) := by
            rw [← ENNReal.ofReal_pow (mul_nonneg hCg0 hMg),
              ← ENNReal.ofReal_pow (by positivity : 0 ≤ C_m * ((2 : ℝ) ^ k) ^ (s - 1)),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [mul_pow]
            rw [← Real.rpow_two (((2 : ℝ) ^ k) ^ (s - 1)), ← Real.rpow_mul (by positivity)]
            have he : (s - 1) * 2 = 2 * (s - 1) := by ring
            rw [he]; ring
    have hw_sq : Integrable (fun x : E ↦ ‖w k x‖ ^ 2) volume :=
      ((w k).memLp 2 two_ne_zero volume).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
        |>.congr (.of_forall fun x ↦ by simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hw_sq (.of_forall fun _ ↦ sq_nonneg _),
      ← norm_toLp_schwartz_sq_eq_integral] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
  rw [hdiff_eq]
  have hsub : Finset.Ico 3 N ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hceil16 : Nat.ceil (4 / (1 / 4 : ℝ)) = 16 := by norm_num
  have hcard5 : ((Nat.clog 2 (Nat.ceil (4 / (1 / 4 : ℝ))) + 1 : ℕ) : ℝ) = 5 := by
    rw [hceil16]; norm_num [show Nat.clog 2 16 = 4 by decide]
  calc ‖(∑ k ∈ Finset.Ico 3 N, w k).toLp 2 (volume : Measure E)‖ ^ 2
      ≤ 5 * ∑ k ∈ Finset.Ico 3 N, ‖(w k).toLp 2 (volume : Measure E)‖ ^ 2 := by
        simpa only [hcard5] using norm_sum_toLp_sq_le_of_annular_support
          (by positivity : (0 : ℝ) < 1 / 4) 3 N w hw_supp
    _ ≤ 5 * ∑ k ∈ Finset.Ico 3 N, (C_g * Mg * C_m) ^ 2 *
          (((2 : ℝ) ^ k) ^ (2 * (s - 1)) * ‖(lpBlock (kmBump E) k g).toLp 2 volume‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k hk ↦ (hw_shell k hk).trans_eq (by ring)) (by positivity)
    _ = 5 * (C_g * Mg * C_m) ^ 2 * ∑ k ∈ Finset.Ico 3 N,
          ((2 : ℝ) ^ k) ^ (2 * (s - 1)) * ‖(lpBlock (kmBump E) k g).toLp 2 volume‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 5 * (C_g * Mg * C_m) ^ 2 * ∑ k ∈ Finset.range N,
          ((2 : ℝ) ^ k) ^ (2 * (s - 1)) * ‖(lpBlock (kmBump E) k g).toLp 2 volume‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ 5 * (C_g * Mg * C_m) ^ 2 *
          (C_s * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hCs N g) (by positivity)
    _ = (Real.sqrt (5 * C_s) * C_g * C_m * Mg *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 5 * C_s)]
        ring

/-- **Piece 3 (mollified low-high paraproduct)**:
`‖T^N_{P_{s, ε} g} f‖_{L²} ≤ C ‖g‖_∞ ‖f‖_{H^s}` for `s > 1`, `ε ∈ [0, 1]`. -/
private lemma exists_norm_toLp_bonyPara_moll_le {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (f g : 𝓢(E, ℂ)) {Mginf : ℝ},
      0 ≤ Mginf → (∀ x, ‖g x‖ ≤ Mginf) →
        ‖(bonyPara (kmBump E) 2 N (mollBessel (kmBump E) s ε g) f).toLp 2
            (volume : Measure E)‖ ≤
          C * Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ := by
  obtain ⟨C_mb, hCmb0, hCmb⟩ := exists_norm_mollBessel_lpBlock_le (E := E) s
  obtain ⟨C_s, hCs0, hCs⟩ := exists_sum_sq_lpBlock_le (E := E) (kmBump E) s
  set r : ℝ := (2 : ℝ) ^ s
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two (by linarith)
  set A : ℝ := C_mb / (r - 1)
  refine ⟨Real.sqrt (5 * C_s) * A, by positivity, fun ε hε N f g {Mginf} hMginf hg ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [bonyPara_def]
  have hlow (k : ℕ) (x : E) :
      ‖lpLow (kmBump E) (k - 2) (mollBessel (kmBump E) s ε g) x‖ ≤
        A * ((2 : ℝ) ^ k) ^ s * Mginf := by
    rw [lpLow_apply, sum_apply]
    have hsum : ∑ j ∈ Finset.range (k - 2), ((2 : ℝ) ^ j) ^ s ≤ ((2 : ℝ) ^ k) ^ s / (r - 1) := by
      have hpow (j : ℕ) : ((2 : ℝ) ^ j) ^ s = r ^ j := by
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two, mul_comm,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      simp_rw [hpow]
      rw [geom_sum_eq hr1.ne']
      have hle : r ^ (k - 2) ≤ r ^ k := pow_le_pow_right₀ hr1.le (Nat.sub_le k 2)
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc ‖∑ j ∈ Finset.range (k - 2), lpBlock (kmBump E) j (mollBessel (kmBump E) s ε g) x‖
        ≤ ∑ j ∈ Finset.range (k - 2),
            ‖lpBlock (kmBump E) j (mollBessel (kmBump E) s ε g) x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (k - 2), C_mb * ((2 : ℝ) ^ j) ^ s * Mginf :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [kmLPBlock_kmMollBessel]
            exact hCmb ε hε j g hMginf hg x
      _ = C_mb * (∑ j ∈ Finset.range (k - 2), ((2 : ℝ) ^ j) ^ s) * Mginf := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ C_mb * (((2 : ℝ) ^ k) ^ s / (r - 1)) * Mginf :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum hCmb0) hMginf
      _ = A * ((2 : ℝ) ^ k) ^ s * Mginf := by dsimp only [A]; ring
  have hterm (k : ℕ) :
      ‖(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
          (lpLow (kmBump E) (k - 2) (mollBessel (kmBump E) s ε g))
          (lpBlock (kmBump E) k f)).toLp 2 volume‖ ^ 2 ≤
        (A * Mginf) ^ 2 *
          (((2 : ℝ) ^ k) ^ (2 * s) * ‖(lpBlock (kmBump E) k f).toLp 2 volume‖ ^ 2) := by
    have h1 := norm_toLp_pairing_mul_le_left
      (lpLow (kmBump E) (k - 2) (mollBessel (kmBump E) s ε g)) (lpBlock (kmBump E) k f)
      (by positivity) (hlow k)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_two (((2 : ℝ) ^ k) ^ s),
      ← Real.rpow_mul (by positivity)] at h2
    have he : s * 2 = 2 * s := by ring
    rw [he] at h2
    linarith
  have hw_supp (k : ℕ) (hk : k ∈ Finset.Ico 3 N) :
      Function.support ⇑(𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
          (lpLow (kmBump E) (k - 2) (mollBessel (kmBump E) s ε g))
          (lpBlock (kmBump E) k f)) : 𝓢(E, ℂ)) ⊆
        {ξ | (2 : ℝ) ^ k * (1 / 4) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ k * 4} := by
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow_lo : (2 : ℝ) ^ k * (1 / 4) = (2 : ℝ) ^ (k - 1) * ((kmBump E).rIn / 2) := by
      rw [kmBump_rIn, ← pow_sub_one_mul (by omega : k ≠ 0) (2 : ℝ)]
      ring
    have hpow_hi : (2 : ℝ) ^ (k + 1) * (kmBump E).rOut = (2 : ℝ) ^ k * 4 := by
      rw [kmBump_rOut, pow_succ]; ring
    rw [hpow_lo, ← hpow_hi]
    exact support_fourier_pairing_lpLow_lpBlock_subset (kmBump E)
      (by simp; norm_num : 2 * (kmBump E).rOut ≤ (2 : ℝ) ^ 2 * (kmBump E).rIn) hk3 _ f
  have hsub : Finset.Ico 3 N ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hceil16 : Nat.ceil (4 / (1 / 4 : ℝ)) = 16 := by norm_num
  have hcard5 : ((Nat.clog 2 (Nat.ceil (4 / (1 / 4 : ℝ))) + 1 : ℕ) : ℝ) = 5 := by
    rw [hceil16]; norm_num [show Nat.clog 2 16 = 4 by decide]
  calc ‖(∑ k ∈ Finset.Ico 3 N, SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
          (lpLow (kmBump E) (k - 2) (mollBessel (kmBump E) s ε g))
          (lpBlock (kmBump E) k f)).toLp 2 volume‖ ^ 2
      ≤ 5 * ∑ k ∈ Finset.Ico 3 N,
          ‖(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (lpLow (kmBump E) (k - 2) (mollBessel (kmBump E) s ε g))
            (lpBlock (kmBump E) k f)).toLp 2 volume‖ ^ 2 := by
        simpa only [hcard5] using norm_sum_toLp_sq_le_of_annular_support
          (by positivity : (0 : ℝ) < 1 / 4) 3 N _ hw_supp
    _ ≤ 5 * ∑ k ∈ Finset.Ico 3 N, (A * Mginf) ^ 2 *
          (((2 : ℝ) ^ k) ^ (2 * s) * ‖(lpBlock (kmBump E) k f).toLp 2 volume‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by positivity)
    _ = 5 * (A * Mginf) ^ 2 * ∑ k ∈ Finset.Ico 3 N,
          ((2 : ℝ) ^ k) ^ (2 * s) * ‖(lpBlock (kmBump E) k f).toLp 2 volume‖ ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ 5 * (A * Mginf) ^ 2 * ∑ k ∈ Finset.range N,
          ((2 : ℝ) ^ k) ^ (2 * s) * ‖(lpBlock (kmBump E) k f).toLp 2 volume‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ 5 * (A * Mginf) ^ 2 * (C_s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hCs N f) (by positivity)
    _ = (Real.sqrt (5 * C_s) * A * Mginf *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 5 * C_s)]
        ring

/-- **Piece 5 (mollified high-high resonant remainder)**:
`‖R^N(f, P_{s, ε} g)‖_{L²} ≤ C (‖∇ f‖_∞ ‖g‖_{H^{s-1}} + ‖g‖_∞ ‖f‖_{H^s})` for `s > 1`,
`ε ∈ [0, 1]`. -/
private lemma exists_norm_toLp_bonyRem_moll_le {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (f g : 𝓢(E, ℂ)) {Mg Mginf : ℝ},
      0 ≤ Mg → 0 ≤ Mginf → (∀ x, ‖fderiv ℝ (f : E → ℂ) x‖ ≤ Mg) → (∀ x, ‖g x‖ ≤ Mginf) →
        ‖(bonyRem (kmBump E) 2 N f (mollBessel (kmBump E) s ε g)).toLp 2
            (volume : Measure E)‖ ≤
          C * (Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ +
            Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖) := by
  obtain ⟨C_mb, hCmb0, hCmb⟩ := exists_norm_mollBessel_lpBlock_le (E := E) s
  obtain ⟨C_rb, hCrb0, hCrb⟩ := exists_norm_lpBlock_le_of_fderiv (E := E) (kmBump E)
  obtain ⟨C_d, hCd0, hCd⟩ := exists_norm_toLp_kmMollBessel_kmLPBlock_sq_le (E := E) s
  obtain ⟨C_s, hCs0, hCs⟩ := exists_sum_sq_lpBlock_le (E := E) (kmBump E) s
  obtain ⟨C_s1, hCs10, hCs1⟩ := exists_sum_sq_lpBlock_le (E := E) (kmBump E) (s - 1)
  set K_dy : ℝ := (2 : ℝ) ^ (s - 1) / ((2 : ℝ) ^ (s - 1) - 1) + (2 : ℝ) ^ (s - 1)
  have hKdy0 : 0 ≤ K_dy := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (s - 1) := Real.one_lt_rpow one_lt_two (by linarith)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (s - 1) - 1 := by linarith
    positivity
  set C₀ : ℝ := 3 * C_mb * (4 : ℝ) ^ s * Real.sqrt C_s
  set C₁ : ℝ := Real.sqrt 2 * K_dy * C_rb * Real.sqrt (400 * C_d * C_s1)
  set C₂ : ℝ := Real.sqrt 2 * K_dy * (5 * C_mb * (4 : ℝ) ^ s) * Real.sqrt C_s
  refine ⟨C₀ + max C₁ C₂, by positivity, fun ε hε N f g {Mg Mginf} hMg hMginf hf hg ↦ ?_⟩
  cases N with
  | zero =>
    have hz : bonyRem (kmBump E) 2 0 f (mollBessel (kmBump E) s ε g) = 0 := by simp [bonyRem_def]
    rw [hz, toLp_zero_schwartz, norm_zero]
    positivity
  | succ n =>
    set N' : ℕ := n + 1
    let S (j : ℕ) : Finset ℕ := (Finset.range N').filter fun k ↦ j ≤ k + 2 ∧ k ≤ j + 2
    let r (j : ℕ) : 𝓢(E, ℂ) :=
      ∑ k ∈ S j, SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (lpBlock (kmBump E) j f) (lpBlock (kmBump E) k (mollBessel (kmBump E) s ε g))
    have hcard_S (j : ℕ) : (S j).card ≤ 5 := by
      have hsub : S j ⊆ Finset.Icc (j - 2) (j + 2) := fun k hk ↦ by
        have h := (Finset.mem_filter.mp hk).2; rw [Finset.mem_Icc]; omega
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    have hsplit :
        bonyRem (kmBump E) 2 N' f (mollBessel (kmBump E) s ε g) =
          r 0 + ∑ j ∈ Finset.Ico 1 N', r j := by
      rw [bonyRem_def]
      change ∑ j ∈ Finset.range N', r j = r 0 + ∑ j ∈ Finset.Ico 1 N', r j
      have hrange : Finset.range N' = insert 0 (Finset.Ico 1 N') := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
    have h0_bound : ‖(r 0).toLp 2 (volume : Measure E)‖ ≤
        C₀ * Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ := by
      have hcard0 : (S 0).card ≤ 3 := by
        have hsub : S 0 ⊆ Finset.range 3 := fun k hk ↦ by
          have h := (Finset.mem_filter.mp hk).2; rw [Finset.mem_range]; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hlin : (r 0).toLp 2 (volume : Measure E) =
          ∑ k ∈ S 0, (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (lpBlock (kmBump E) 0 f)
            (lpBlock (kmBump E) k (mollBessel (kmBump E) s ε g))).toLp 2 volume :=
        map_sum (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) _ _
      have hΔ0 : ‖(lpBlock (kmBump E) 0 f).toLp 2 (volume : Measure E)‖ ≤
          Real.sqrt C_s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have h1 := hCs 1 f
        simp only [Finset.sum_range_one, pow_zero, Real.one_rpow, one_mul] at h1
        rw [mul_pow, Real.sq_sqrt hCs0]
        exact h1
      rw [hlin]
      calc ‖∑ k ∈ S 0, (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
              (lpBlock (kmBump E) 0 f)
              (lpBlock (kmBump E) k (mollBessel (kmBump E) s ε g))).toLp 2 volume‖
          ≤ ∑ k ∈ S 0, ‖(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
              (lpBlock (kmBump E) 0 f)
              (lpBlock (kmBump E) k (mollBessel (kmBump E) s ε g))).toLp 2 volume‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ S 0, (C_mb * (4 : ℝ) ^ s * Mginf) *
              ‖(lpBlock (kmBump E) 0 f).toLp 2 volume‖ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [pairing_mul_comm]
            have hk2 : k ≤ 2 := (Finset.mem_filter.mp hk).2.2
            refine norm_toLp_pairing_mul_le_left _ _ (by positivity) fun x ↦ ?_
            rw [kmLPBlock_kmMollBessel]
            have hpow : ((2 : ℝ) ^ k) ^ s ≤ (4 : ℝ) ^ s := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
              exact (pow_le_pow_right₀ one_le_two hk2).trans_eq (by norm_num)
            exact (hCmb ε hε k g hMginf hg x).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCmb0) hMginf)
        _ = ((S 0).card : ℝ) * (C_mb * (4 : ℝ) ^ s * Mginf *
              ‖(lpBlock (kmBump E) 0 f).toLp 2 volume‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (C_mb * (4 : ℝ) ^ s * Mginf *
              (Real.sqrt C_s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖)) := by
            refine mul_le_mul (by exact_mod_cast hcard0)
              (mul_le_mul_of_nonneg_left hΔ0 (by positivity)) (by positivity) (by positivity)
        _ = C₀ * Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ := by dsimp only [C₀]; ring
    have hhi_bound : ‖(∑ j ∈ Finset.Ico 1 N', r j).toLp 2 (volume : Measure E)‖ ≤
        C₁ * (Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖) +
          C₂ * (Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖) := by
      let a (x : E) (j : ℕ) : ℝ := ‖lpBlock (kmBump E) j f x‖
      let b (x : E) (j : ℕ) : ℝ :=
        ∑ k ∈ S j, ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖
      set A₀ : ℝ := C_rb * Mg
      set B₀ : ℝ := 5 * C_mb * (4 : ℝ) ^ s * Mginf
      have hpt_sq (x : E) :
          ‖(∑ j ∈ Finset.Ico 1 N', r j) x‖ ^ 2 ≤
            2 * K_dy ^ 2 *
              (A₀ ^ 2 * (∑ j ∈ Finset.Ico 1 N', (((2 : ℝ) ^ j)⁻¹ * b x j) ^ 2) +
                B₀ ^ 2 * (∑ j ∈ Finset.Ico 1 N', (((2 : ℝ) ^ j) ^ s * a x j) ^ 2)) := by
        have htri : ‖(∑ j ∈ Finset.Ico 1 N', r j) x‖ ≤
            ∑ j ∈ Finset.Ico 1 N', a x j * b x j := by
          rw [sum_apply]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          dsimp only [r]
          rw [sum_apply]
          refine (norm_sum_le _ _).trans_eq ?_
          calc ∑ k ∈ S j, ‖SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
                  (lpBlock (kmBump E) j f)
                  (lpBlock (kmBump E) k (mollBessel (kmBump E) s ε g)) x‖
              = ∑ k ∈ S j, a x j * ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖ :=
                Finset.sum_congr rfl fun k _ ↦ by
                  simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
                    norm_mul, kmLPBlock_kmMollBessel]
                  rfl
            _ = a x j * b x j := (Finset.mul_sum _ _ _).symm
        have hdy := sum_mul_le_of_dyadic_bounds hs N' (by positivity : 0 ≤ A₀)
          (by positivity : 0 ≤ B₀) (a := a x) (b := b x)
          (fun _ _ ↦ norm_nonneg _)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (fun j hj ↦ by
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
            exact (hCrb hj1 f hMg hf x).trans_eq (by dsimp only [A₀]; ring))
          (fun j _ ↦ by
            calc b x j ≤ ∑ _k ∈ S j, C_mb * (4 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ s * Mginf := by
                  refine Finset.sum_le_sum fun k hk ↦ ?_
                  have hkj : k ≤ j + 2 := (Finset.mem_filter.mp hk).2.2
                  have hpow : ((2 : ℝ) ^ k) ^ s ≤ (4 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ s := by
                    calc ((2 : ℝ) ^ k) ^ s
                        ≤ ((2 : ℝ) ^ (j + 2)) ^ s :=
                          Real.rpow_le_rpow (by positivity)
                            (pow_le_pow_right₀ one_le_two hkj) (by linarith)
                      _ = (4 * (2 : ℝ) ^ j) ^ s := by congr 1; rw [pow_add]; norm_num; ring
                      _ = (4 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ s :=
                          Real.mul_rpow (by positivity) (by positivity)
                  calc ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖
                      ≤ C_mb * ((2 : ℝ) ^ k) ^ s * Mginf := hCmb ε hε k g hMginf hg x
                    _ ≤ C_mb * ((4 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ s) * Mginf :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hpow hCmb0) hMginf
                    _ = C_mb * (4 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ s * Mginf := by ring
              _ = ((S j).card : ℝ) * (C_mb * (4 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ s * Mginf) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 5 * (C_mb * (4 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ s * Mginf) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S j) (by positivity)
              _ = B₀ * ((2 : ℝ) ^ j) ^ s := by dsimp only [B₀]; ring)
        set Sa := Real.sqrt (∑ j ∈ Finset.Ico 1 N', (((2 : ℝ) ^ j) ^ s * a x j) ^ 2)
        set Sb := Real.sqrt (∑ j ∈ Finset.Ico 1 N', (((2 : ℝ) ^ j)⁻¹ * b x j) ^ 2)
        have hle := htri.trans hdy
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [mul_pow] at hsq
        have h2sq : (A₀ * Sb + B₀ * Sa) ^ 2 ≤ 2 * ((A₀ * Sb) ^ 2 + (B₀ * Sa) ^ 2) := by
          nlinarith [sq_nonneg (A₀ * Sb - B₀ * Sa)]
        have hSa2 : Sa ^ 2 = ∑ j ∈ Finset.Ico 1 N', (((2 : ℝ) ^ j) ^ s * a x j) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hSb2 : Sb ^ 2 = ∑ j ∈ Finset.Ico 1 N', (((2 : ℝ) ^ j)⁻¹ * b x j) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        calc ‖(∑ j ∈ Finset.Ico 1 N', r j) x‖ ^ 2
            ≤ K_dy ^ 2 * (A₀ * Sb + B₀ * Sa) ^ 2 := hsq
          _ ≤ K_dy ^ 2 * (2 * ((A₀ * Sb) ^ 2 + (B₀ * Sa) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2sq (sq_nonneg _)
          _ = 2 * K_dy ^ 2 * (A₀ ^ 2 * Sb ^ 2 + B₀ ^ 2 * Sa ^ 2) := by ring
          _ = 2 * K_dy ^ 2 *
                (A₀ ^ 2 * (∑ j ∈ Finset.Ico 1 N', (((2 : ℝ) ^ j)⁻¹ * b x j) ^ 2) +
                  B₀ ^ 2 * (∑ j ∈ Finset.Ico 1 N', (((2 : ℝ) ^ j) ^ s * a x j) ^ 2)) := by
              rw [hSa2, hSb2]
      have hint_a (j : ℕ) : Integrable (fun x : E ↦ (((2 : ℝ) ^ j) ^ s * a x j) ^ 2) volume := by
        have h : Integrable (fun x : E ↦ ‖lpBlock (kmBump E) j f x‖ ^ 2) volume :=
          ((lpBlock (kmBump E) j f).memLp 2 two_ne_zero volume).integrable_norm_rpow two_ne_zero
            ENNReal.ofNat_ne_top |>.congr (.of_forall fun x ↦ by simp)
        simpa [mul_pow, a] using h.const_mul ((((2 : ℝ) ^ j) ^ s) ^ 2)
      have hint_b_pt (j : ℕ) (x : E) :
          (((2 : ℝ) ^ j)⁻¹ * b x j) ^ 2 ≤
            5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
              ∑ k ∈ S j, ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖ ^ 2 := by
        rw [mul_pow]
        have hcs : b x j ^ 2 ≤
            ((S j).card : ℝ) *
              ∑ k ∈ S j, ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖ ^ 2 := by
          dsimp only [b]
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (S j) (fun _ ↦ (1 : ℝ))
            (fun k ↦ ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖)
        have hcard_r : ((S j).card : ℝ) ≤ 5 := by exact_mod_cast hcard_S j
        have h5 := hcs.trans (mul_le_mul_of_nonneg_right hcard_r
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        calc (((2 : ℝ) ^ j)⁻¹) ^ 2 * b x j ^ 2
            ≤ (((2 : ℝ) ^ j)⁻¹) ^ 2 *
                (5 * ∑ k ∈ S j, ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
          _ = 5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
                ∑ k ∈ S j, ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖ ^ 2 := by ring
      have hint_b_dom (j : ℕ) : Integrable (fun x : E ↦
          5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
            ∑ k ∈ S j, ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖ ^ 2) volume := by
        refine (integrable_finsetSum (S j) fun k _ ↦ ?_).const_mul _
        exact ((mollBessel (kmBump E) s ε
            (lpBlock (kmBump E) k g)).memLp 2 two_ne_zero volume).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top |>.congr (.of_forall fun x ↦ by simp)
      have hint_lhs : Integrable (fun x : E ↦ ‖(∑ j ∈ Finset.Ico 1 N', r j) x‖ ^ 2) volume :=
        ((∑ j ∈ Finset.Ico 1 N', r j).memLp 2 two_ne_zero volume).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top |>.congr (.of_forall fun x ↦ by simp)
      have hint_rhs : Integrable (fun x : E ↦ 2 * K_dy ^ 2 *
          (A₀ ^ 2 * (∑ j ∈ Finset.Ico 1 N',
              5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
                ∑ k ∈ S j, ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g) x‖ ^ 2) +
            B₀ ^ 2 * (∑ j ∈ Finset.Ico 1 N', (((2 : ℝ) ^ j) ^ s * a x j) ^ 2))) volume :=
        (((integrable_finsetSum _ fun j _ ↦ hint_b_dom j).const_mul _).add
          ((integrable_finsetSum _ fun j _ ↦ hint_a j).const_mul _)).const_mul _
      have hint_mono :
          ‖(∑ j ∈ Finset.Ico 1 N', r j).toLp 2 (volume : Measure E)‖ ^ 2 ≤
            2 * K_dy ^ 2 *
              (A₀ ^ 2 * (∑ j ∈ Finset.Ico 1 N', 5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
                  ∑ k ∈ S j,
                    ‖(mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g)).toLp 2 volume‖ ^ 2) +
                B₀ ^ 2 * (∑ j ∈ Finset.Ico 1 N', ((2 : ℝ) ^ j) ^ (2 * s) *
                  ‖(lpBlock (kmBump E) j f).toLp 2 volume‖ ^ 2)) := by
        rw [norm_toLp_schwartz_sq_eq_integral]
        have hstep := integral_mono hint_lhs hint_rhs fun x ↦ (hpt_sq x).trans (by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hint_b_pt j x) (sq_nonneg _))
        refine hstep.trans_eq ?_
        rw [integral_const_mul, integral_add
          ((integrable_finsetSum _ fun j _ ↦ hint_b_dom j).const_mul _)
          ((integrable_finsetSum _ fun j _ ↦ hint_a j).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun j _ ↦ hint_b_dom j,
          integral_finsetSum _ fun j _ ↦ hint_a j]
        congr 2
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
            ((mollBessel (kmBump E) s ε
                (lpBlock (kmBump E) k g)).memLp 2 two_ne_zero volume).integrable_norm_rpow
              two_ne_zero ENNReal.ofNat_ne_top |>.congr (.of_forall fun x ↦ by simp)]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ (norm_toLp_schwartz_sq_eq_integral _).symm
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [mul_pow, ← Real.rpow_two (((2 : ℝ) ^ j) ^ s),
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j),
            show s * 2 = 2 * s by ring]
          rw [integral_const_mul, ← norm_toLp_schwartz_sq_eq_integral]
      have hterm_b :
          ∑ j ∈ Finset.Ico 1 N', 5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
              ∑ k ∈ S j,
                ‖(mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g)).toLp 2 volume‖ ^ 2 ≤
            400 * C_d * C_s1 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ ^ 2 := by
        let c_k (k : ℕ) : ℝ :=
          ((2 : ℝ) ^ k) ^ (2 * (s - 1)) * ‖(lpBlock (kmBump E) k g).toLp 2 volume‖ ^ 2
        have hinner (j : ℕ) :
            5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
                ∑ k ∈ S j,
                  ‖(mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g)).toLp 2 volume‖ ^ 2 ≤
              80 * C_d * ∑ k ∈ S j, c_k k := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkj : k ≤ j + 2 := (Finset.mem_filter.mp hk).2.2
          have hinv : ((2 : ℝ) ^ j)⁻¹ ≤ 4 * ((2 : ℝ) ^ k)⁻¹ := by
            have hle : (2 : ℝ) ^ k ≤ 4 * (2 : ℝ) ^ j := by
              calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (j + 2) := pow_le_pow_right₀ one_le_two hkj
                _ = 4 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
            have h1 := mul_le_mul_of_nonneg_right hle
              (by positivity : 0 ≤ ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ k)⁻¹)
            have hL : (2 : ℝ) ^ k * (((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ k)⁻¹) = ((2 : ℝ) ^ j)⁻¹ := by
              field_simp
            have hR : 4 * (2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ k)⁻¹) =
                4 * ((2 : ℝ) ^ k)⁻¹ := by field_simp
            linarith
          have hinv2 : (((2 : ℝ) ^ j)⁻¹) ^ 2 * ((2 : ℝ) ^ k) ^ (2 * s) ≤
              16 * ((2 : ℝ) ^ k) ^ (2 * (s - 1)) := by
            have hsq := pow_le_pow_left₀ (by positivity) hinv 2
            have heq : (((2 : ℝ) ^ k)⁻¹) ^ 2 * ((2 : ℝ) ^ k) ^ (2 * s) =
                ((2 : ℝ) ^ k) ^ (2 * (s - 1)) := by
              rw [inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_neg (by positivity),
                ← Real.rpow_add (by positivity)]
              congr 1; ring
            calc (((2 : ℝ) ^ j)⁻¹) ^ 2 * ((2 : ℝ) ^ k) ^ (2 * s)
                ≤ (4 * ((2 : ℝ) ^ k)⁻¹) ^ 2 * ((2 : ℝ) ^ k) ^ (2 * s) :=
                  mul_le_mul_of_nonneg_right hsq (by positivity)
              _ = 16 * ((((2 : ℝ) ^ k)⁻¹) ^ 2 * ((2 : ℝ) ^ k) ^ (2 * s)) := by ring
              _ = 16 * ((2 : ℝ) ^ k) ^ (2 * (s - 1)) := by rw [heq]
          calc 5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
                  ‖(mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g)).toLp 2 volume‖ ^ 2
              ≤ 5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
                  (C_d * ((2 : ℝ) ^ k) ^ (2 * s) *
                    ‖(lpBlock (kmBump E) k g).toLp 2 volume‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hCd ε k g) (by positivity)
            _ = 5 * C_d * ((((2 : ℝ) ^ j)⁻¹) ^ 2 * ((2 : ℝ) ^ k) ^ (2 * s)) *
                  ‖(lpBlock (kmBump E) k g).toLp 2 volume‖ ^ 2 := by ring
            _ ≤ 5 * C_d * (16 * ((2 : ℝ) ^ k) ^ (2 * (s - 1))) *
                  ‖(lpBlock (kmBump E) k g).toLp 2 volume‖ ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv2 (by positivity)) (sq_nonneg _)
            _ = 80 * C_d * c_k k := by dsimp only [c_k]; ring
        have hsub1 : Finset.Ico 1 N' ⊆ Finset.range N' := fun j hj ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        have hdouble : ∑ j ∈ Finset.range N', ∑ k ∈ S j, c_k k ≤
            5 * ∑ k ∈ Finset.range N', c_k k := by
          have hcomm : ∑ j ∈ Finset.range N', ∑ k ∈ S j, c_k k =
              ∑ k ∈ Finset.range N', ((S k).card : ℝ) * c_k k := by
            simp_rw [S, Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hite : ∑ j ∈ Finset.range N', (if j ≤ k + 2 ∧ k ≤ j + 2 then c_k k else 0) =
                ∑ _j ∈ S k, c_k k := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ ↦ by
                by_cases h : j ≤ k + 2 ∧ k ≤ j + 2
                · simp [h]
                · have h' : ¬(k ≤ j + 2 ∧ j ≤ k + 2) := fun h1 ↦ h ⟨h1.2, h1.1⟩
                  simp [h, h']
            rw [hite, Finset.sum_const, nsmul_eq_mul]
          rw [hcomm, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S k) (by positivity)
        calc ∑ j ∈ Finset.Ico 1 N', 5 * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
                ∑ k ∈ S j,
                  ‖(mollBessel (kmBump E) s ε (lpBlock (kmBump E) k g)).toLp 2 volume‖ ^ 2
            ≤ ∑ j ∈ Finset.Ico 1 N', 80 * C_d * ∑ k ∈ S j, c_k k :=
              Finset.sum_le_sum fun j _ ↦ hinner j
          _ = 80 * C_d * ∑ j ∈ Finset.Ico 1 N', ∑ k ∈ S j, c_k k := (Finset.mul_sum _ _ _).symm
          _ ≤ 80 * C_d * ∑ j ∈ Finset.range N', ∑ k ∈ S j, c_k k :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ ≤ 80 * C_d * (5 * ∑ k ∈ Finset.range N', c_k k) :=
              mul_le_mul_of_nonneg_left hdouble (by positivity)
          _ ≤ 80 * C_d * (5 * (C_s1 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hCs1 N' g) (by positivity)) (by positivity)
          _ = 400 * C_d * C_s1 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ ^ 2 := by ring
      have hterm_a :
          ∑ j ∈ Finset.Ico 1 N',
              ((2 : ℝ) ^ j) ^ (2 * s) * ‖(lpBlock (kmBump E) j f).toLp 2 volume‖ ^ 2 ≤
            C_s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ ^ 2 := by
        have hsub1 : Finset.Ico 1 N' ⊆ Finset.range N' := fun j hj ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity).trans
          (hCs N' f)
      refine le_of_sq_le_sq ?_ (by positivity)
      set X : ℝ := C₁ * (Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖)
      set Y : ℝ := C₂ * (Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖)
      have hX2 : X ^ 2 = 2 * K_dy ^ 2 * (A₀ ^ 2 *
          (400 * C_d * C_s1 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ ^ 2)) := by
        dsimp only [X, C₁, A₀]
        simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (by positivity : 0 ≤ 400 * C_d * C_s1)]
        ring
      have hY2 : Y ^ 2 = 2 * K_dy ^ 2 * (B₀ ^ 2 *
          (C_s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ ^ 2)) := by
        dsimp only [Y, C₂, B₀]
        simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), Real.sq_sqrt hCs0]
        ring
      have hXY : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by
        have hX0 : 0 ≤ X := by positivity
        have hY0 : 0 ≤ Y := by positivity
        nlinarith
      calc ‖(∑ j ∈ Finset.Ico 1 N', r j).toLp 2 volume‖ ^ 2
          ≤ 2 * K_dy ^ 2 *
              (A₀ ^ 2 * (400 * C_d * C_s1 *
                  ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ ^ 2) +
                B₀ ^ 2 * (C_s * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ ^ 2)) :=
            hint_mono.trans (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hterm_b (sq_nonneg _))
                (mul_le_mul_of_nonneg_left hterm_a (sq_nonneg _))) (by positivity))
        _ = X ^ 2 + Y ^ 2 := by rw [hX2, hY2]; ring
        _ ≤ (X + Y) ^ 2 := hXY
    rw [hsplit, toLp_add_schwartz]
    have htri := (norm_add_le _ _).trans (add_le_add h0_bound hhi_bound)
    have hnn1 : 0 ≤ Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ := by positivity
    have hnn2 : 0 ≤ Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ := by positivity
    have hm1 : C₁ * (Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖) ≤
        max C₁ C₂ * (Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hnn1
    have hm2 : C₂ * (Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖) ≤
        max C₁ C₂ * (Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnn2
    have hm0 : 0 ≤ C₀ * (Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖) := by positivity
    linarith

/-- **Uniform Mollified Kato–Ponce Commutator Estimate on `𝓢(E, ℂ)`** (`s > 1`, `ε ∈ [0, 1]`):
`‖[J_ε Λ^s, f] g‖_{L²} ≤ C (‖∇ f‖_∞ ‖g‖_{H^{s-1}} + ‖g‖_∞ ‖f‖_{H^s})`. -/
theorem exists_norm_toLp_kmCommS_le {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (f g : 𝓢(E, ℂ)) {Mg Mginf : ℝ},
      0 ≤ Mg → 0 ≤ Mginf → (∀ x, ‖fderiv ℝ (f : E → ℂ) x‖ ≤ Mg) → (∀ x, ‖g x‖ ≤ Mginf) →
        ‖(kmCommS s ε f g).toLp 2 (volume : Measure E)‖ ≤
          C * (Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ +
            Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖) := by
  obtain ⟨C₁, hC10, hC1⟩ := exists_norm_toLp_comm_bonyPara_le (E := E) s
  obtain ⟨C₂, hC20, hC2⟩ := exists_norm_bonyPara_bessel_le (E := E) (kmBump E) (d := 2)
    (by simp; norm_num) s
  obtain ⟨C₃, hC30, hC3⟩ := exists_norm_toLp_bonyPara_moll_le (E := E) hs
  obtain ⟨C₄, hC40, hC4⟩ := exists_norm_bonyRem_bessel_le (E := E) (kmBump E) 2
    (by linarith : 0 < s)
  obtain ⟨C₅, hC50, hC5⟩ := exists_norm_toLp_bonyRem_moll_le (E := E) hs
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅, by positivity,
    fun ε hε f g {Mg Mginf} hMg hMginf hf hg ↦ ?_⟩
  have hlim1 : Tendsto (fun N ↦
      (mollBessel (kmBump E) s ε (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (lpLow (kmBump E) N f) (lpLow (kmBump E) N g))).toLp 2 (volume : Measure E))
      atTop (𝓝 ((mollBessel (kmBump E) s ε
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g)).toLp 2 (volume : Measure E))) := by
    simp_rw [toLp_mollBessel_eq_kmMollCLM]
    exact (((continuous_besselToLp s).comp (kmMollCLM s ε).continuous).tendsto _).comp
      (tendsto_toBessel_pairing_lpLow (kmBump E) s f g)
  have hlim2 : Tendsto (fun N ↦
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow (kmBump E) N f)
        (mollBessel (kmBump E) s ε (lpLow (kmBump E) N g))).toLp 2 (volume : Measure E))
      atTop (𝓝 ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f
        (mollBessel (kmBump E) s ε g)).toLp 2 (volume : Measure E))) := by
    have hrewrite (N : ℕ) :
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow (kmBump E) N f)
          (mollBessel (kmBump E) s ε (lpLow (kmBump E) N g))).toLp 2 (volume : Measure E) =
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2
            (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow (kmBump E) N f)
              (lpLow (kmBump E) N (mollBessel (kmBump E) s ε g)))).toLp := by
      rw [kmLPLow_kmMollBessel, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    have hrewrite0 :
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f
          (mollBessel (kmBump E) s ε g)).toLp 2 (volume : Measure E) =
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2
            (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f
              (mollBessel (kmBump E) s ε g))).toLp := by
      rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    simp_rw [hrewrite, hrewrite0]
    exact ((continuous_besselToLp 0).tendsto _).comp
      (tendsto_toBessel_pairing_lpLow (kmBump E) 0 f (mollBessel (kmBump E) s ε g))
  have hlim : Tendsto (fun N ↦
      ‖(kmCommS s ε (lpLow (kmBump E) N f) (lpLow (kmBump E) N g)).toLp 2 (volume : Measure E)‖)
      atTop (𝓝 ‖(kmCommS s ε f g).toLp 2 (volume : Measure E)‖) := by
    have hsub : Tendsto (fun N ↦
        (kmCommS s ε (lpLow (kmBump E) N f) (lpLow (kmBump E) N g)).toLp 2 (volume : Measure E))
        atTop (𝓝 ((kmCommS s ε f g).toLp 2 (volume : Measure E))) := by
      simpa only [kmCommS_def, toLp_sub_schwartz] using hlim1.sub hlim2
    exact hsub.norm
  refine le_of_tendsto hlim (.of_forall fun N ↦ ?_)
  have hdecomp : kmCommS s ε (lpLow (kmBump E) N f) (lpLow (kmBump E) N g) =
      (mollBessel (kmBump E) s ε (bonyPara (kmBump E) 2 N f g) -
        bonyPara (kmBump E) 2 N f (mollBessel (kmBump E) s ε g)) +
      mollBessel (kmBump E) s ε (bonyPara (kmBump E) 2 N g f) -
      bonyPara (kmBump E) 2 N (mollBessel (kmBump E) s ε g) f +
      mollBessel (kmBump E) s ε (bonyRem (kmBump E) 2 N f g) -
      bonyRem (kmBump E) 2 N f (mollBessel (kmBump E) s ε g) := by
    rw [kmCommS_def, ← kmLPLow_kmMollBessel, pairing_lpLow_eq_bony (kmBump E) 2,
      pairing_lpLow_eq_bony (kmBump E) 2, map_add, map_add]
    abel
  have hL : (kmCommS s ε (lpLow (kmBump E) N f) (lpLow (kmBump E) N g)).toLp 2
        (volume : Measure E) =
      (mollBessel (kmBump E) s ε (bonyPara (kmBump E) 2 N f g) -
        bonyPara (kmBump E) 2 N f (mollBessel (kmBump E) s ε g)).toLp 2 volume +
      (mollBessel (kmBump E) s ε (bonyPara (kmBump E) 2 N g f)).toLp 2 volume -
      (bonyPara (kmBump E) 2 N (mollBessel (kmBump E) s ε g) f).toLp 2 volume +
      (mollBessel (kmBump E) s ε (bonyRem (kmBump E) 2 N f g)).toLp 2 volume -
      (bonyRem (kmBump E) 2 N f (mollBessel (kmBump E) s ε g)).toLp 2 volume := by
    rw [hdecomp, toLp_sub_schwartz, toLp_add_schwartz, toLp_sub_schwartz, toLp_add_schwartz]
  have h1 := hC1 ε hε N f g hMg hf
  have h2 : ‖(mollBessel (kmBump E) s ε (bonyPara (kmBump E) 2 N g f)).toLp 2 volume‖ ≤
      C₂ * Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ :=
    (norm_toLp_mollBessel_le (kmBump E) s ε _).trans (hC2 N g f hMginf hg)
  have h3 := hC3 ε hε N f g hMginf hg
  have h4 : ‖(mollBessel (kmBump E) s ε (bonyRem (kmBump E) 2 N f g)).toLp 2 volume‖ ≤
      C₄ * Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ := by
    rw [bonyRem_comm]
    exact (norm_toLp_mollBessel_le (kmBump E) s ε _).trans (hC4 N g f hMginf hg)
  have h5 := hC5 ε hε N f g hMg hMginf hf hg
  have htri : ‖(kmCommS s ε (lpLow (kmBump E) N f) (lpLow (kmBump E) N g)).toLp 2
        (volume : Measure E)‖ ≤
      ‖(mollBessel (kmBump E) s ε (bonyPara (kmBump E) 2 N f g) -
          bonyPara (kmBump E) 2 N f (mollBessel (kmBump E) s ε g)).toLp 2 volume‖ +
      ‖(mollBessel (kmBump E) s ε (bonyPara (kmBump E) 2 N g f)).toLp 2 volume‖ +
      ‖(bonyPara (kmBump E) 2 N (mollBessel (kmBump E) s ε g) f).toLp 2 volume‖ +
      ‖(mollBessel (kmBump E) s ε (bonyRem (kmBump E) 2 N f g)).toLp 2 volume‖ +
      ‖(bonyRem (kmBump E) 2 N f (mollBessel (kmBump E) s ε g)).toLp 2 volume‖ := by
    rw [hL]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hnn1 : 0 ≤ Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ := by positivity
  have hnn2 : 0 ≤ Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ := by positivity
  have hpos1 : 0 ≤ C₁ * (Mginf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖) := by positivity
  have hpos2 : 0 ≤ (C₂ + C₃ + C₄) *
      (Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖) := by positivity
  linarith

end CommutatorSchwartz

section CommutatorBessel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On Schwartz functions, `c0MulLp (toZeroAtInftyCLM hs (toBessel s f))
(mollBessel (kmBump E) s ε g)` equals `(f · mollBessel (kmBump E) s ε g).toLp 2 volume`. -/
private lemma c0MulLp_toBessel_kmMollBessel_eq {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (ε : ℝ) (f g : 𝓢(E, ℂ)) :
    c0MulLp (toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 f))
        ((mollBessel (kmBump E) s ε g).toLp 2 (volume : Measure E)) =
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f
        (mollBessel (kmBump E) s ε g)).toLp 2 (volume : Measure E) := by
  apply Lp.ext
  filter_upwards [coeFn_c0MulLp
      (toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 f))
      ((mollBessel (kmBump E) s ε g).toLp 2 (volume : Measure E)),
    (mollBessel (kmBump E) s ε g).coeFn_toLp two_ne_zero volume,
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f
      (mollBessel (kmBump E) s ε g)).coeFn_toLp two_ne_zero volume] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, toZeroAtInftyCLM_toBesselPotentialSpaceCLM_apply hs f x,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']

/-- **Uniform Mollified Kato–Ponce Commutator Estimate on `H^s × H^s`** (`ε ∈ [0, 1]`,
`dim E < 2 (s - 1)`):
`‖(J_ε Λ^s (u · v)).toLp - u · (J_ε Λ^s v).toLp‖_{L²} ≤`
`C (‖∇ u‖_∞ ‖v‖_{H^{s-1}} + ‖v‖_∞ ‖u‖_{H^s})`. -/
theorem exists_norm_commutator_kmMollCLM_le {s : ℝ}
    (hs1 : Module.finrank ℝ E < 2 * (s - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (u v : H^{s}(E, ℂ)),
      ‖(kmMollCLM s ε (besselMul (by linarith : Module.finrank ℝ E < 2 * s) u v)).toLp -
          c0MulLp (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) u)
            (kmMollCLM s ε v).toLp‖ ≤
        C * (kmGradBound hs1 u * ‖inclusion (sub_le_self s zero_le_one) v‖ +
          ‖toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) v‖ * ‖u‖) := by
  have hs : Module.finrank ℝ E < 2 * s := by linarith
  have hs_gt1 : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨C, hC0, hC⟩ := exists_norm_toLp_kmCommS_le (E := E) hs_gt1
  refine ⟨C, hC0, fun ε hε u v ↦ ?_⟩
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) s
    ENNReal.ofNat_ne_top
  obtain ⟨un, hun_mem, hun_lim⟩ := mem_closure_iff_seq_limit.mp (hdense.closure_eq ▸ Set.mem_univ u)
  obtain ⟨vn, hvn_mem, hvn_lim⟩ := mem_closure_iff_seq_limit.mp (hdense.closure_eq ▸ Set.mem_univ v)
  choose fn hfn using hun_mem
  choose gn hgn using hvn_mem
  have hfn_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)) atTop (𝓝 u) :=
    by simpa only [hfn] using hun_lim
  have hgn_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (gn n)) atTop (𝓝 v) :=
    by simpa only [hgn] using hvn_lim
  have hT1 : Tendsto (fun n ↦
      (kmMollCLM s ε (besselMul hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n))
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 (gn n)))).toLp) atTop
      (𝓝 (kmMollCLM s ε (besselMul hs u v)).toLp) :=
    (((continuous_besselToLp s).comp (kmMollCLM s ε).continuous).tendsto _).comp
      ((((besselMul hs).continuous₂.tendsto _).comp (hfn_lim.prodMk_nhds hgn_lim)))
  have hT2 : Tendsto (fun n ↦
      c0MulLp (toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)))
        (kmMollCLM s ε (SchwartzMap.toBesselPotentialSpaceCLM s 2 (gn n))).toLp) atTop
      (𝓝 (c0MulLp (toZeroAtInftyCLM hs u) (kmMollCLM s ε v).toLp)) := by
    have h1 := ((toZeroAtInftyCLM hs).continuous.tendsto u).comp hfn_lim
    have h2 := (((continuous_besselToLp s).comp (kmMollCLM s ε).continuous).tendsto v).comp hgn_lim
    exact (c0MulLp.continuous₂.tendsto _).comp (h1.prodMk_nhds h2)
  have hlhs : Tendsto (fun n ↦
      ‖(kmMollCLM s ε (besselMul hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n))
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 (gn n)))).toLp -
        c0MulLp (toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)))
          (kmMollCLM s ε (SchwartzMap.toBesselPotentialSpaceCLM s 2 (gn n))).toLp‖) atTop
      (𝓝 ‖(kmMollCLM s ε (besselMul hs u v)).toLp -
        c0MulLp (toZeroAtInftyCLM hs u) (kmMollCLM s ε v).toLp‖) :=
    (hT1.sub hT2).norm
  have hrhs : Tendsto (fun n ↦
      C * (kmGradBound hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)) *
          ‖inclusion (sub_le_self s zero_le_one)
            (SchwartzMap.toBesselPotentialSpaceCLM s 2 (gn n))‖ +
        ‖toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 (gn n))‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)‖)) atTop
      (𝓝 (C * (kmGradBound hs1 u * ‖inclusion (sub_le_self s zero_le_one) v‖ +
        ‖toZeroAtInftyCLM hs v‖ * ‖u‖))) := by
    have hgu := ((continuous_kmGradBound hs1).tendsto u).comp hfn_lim
    have hinc := ((inclusion (sub_le_self s zero_le_one)).continuous.tendsto v).comp hgn_lim |>.norm
    have hgv := ((toZeroAtInftyCLM hs).continuous.tendsto v).comp hgn_lim |>.norm
    exact ((hgu.mul hinc).add (hgv.mul hfn_lim.norm)).const_mul C
  refine le_of_tendsto_of_tendsto hlhs hrhs (.of_forall fun n ↦ ?_)
  dsimp only
  rw [besselMul_toBesselPotentialSpaceCLM, ← toLp_mollBessel_eq_kmMollCLM,
    ← toLp_mollBessel_eq_kmMollCLM, c0MulLp_toBessel_kmMollBessel_eq hs ε (fn n) (gn n),
    ← toLp_sub_schwartz, ← kmCommS_def, inclusion_toBesselPotentialSpaceCLM]
  exact hC ε hε (fn n) (gn n) (kmGradBound_nonneg hs1 _) (norm_nonneg _)
    (norm_fderiv_schwartz_le_kmGradBound hs1 (fn n))
    (norm_schwartz_le_norm_toZeroAtInftyCLM hs (gn n))

/-- **Uniform Mollified Kato–Ponce Commutator Estimate on `H^s × H^{s-1}`** (`ε ∈ (0, 1]`,
`dim E < 2 (s - 1)`):
`‖(J_ε Λ^s (u · v)).toLp - u · (J_ε Λ^s v).toLp‖_{L²} ≤`
`C (‖∇ u‖_∞ ‖v‖_{H^{s-1}} + ‖v‖_∞ ‖u‖_{H^s})`, with `C` independent of `ε ∈ (0, 1]`. -/
theorem exists_norm_commutator_kmMollLiftCLM_le {s : ℝ}
    (hs1 : Module.finrank ℝ E < 2 * (s - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
      (u : H^{s}(E, ℂ)) (v : H^{s - 1}(E, ℂ)),
      ‖(kmMollLiftCLM s ε hε.1
            (besselMul hs1 (inclusion (sub_le_self s zero_le_one) u) v)).toLp -
          c0MulLp (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) u)
            (kmMollLiftCLM s ε hε.1 v).toLp‖ ≤
        C * (kmGradBound hs1 u * ‖v‖ + ‖toZeroAtInftyCLM hs1 v‖ * ‖u‖) := by
  have hs : Module.finrank ℝ E < 2 * s := by linarith
  have hs_gt1 : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨C, hC0, hC⟩ := exists_norm_toLp_kmCommS_le (E := E) hs_gt1
  refine ⟨C, hC0, fun ε hε u v ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_icc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2⟩
  have hdense_s := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) s
    ENNReal.ofNat_ne_top
  have hdense_s1 := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2)
    (s - 1) ENNReal.ofNat_ne_top
  obtain ⟨un, hun_mem, hun_lim⟩ :=
    mem_closure_iff_seq_limit.mp (hdense_s.closure_eq ▸ Set.mem_univ u)
  obtain ⟨vn, hvn_mem, hvn_lim⟩ :=
    mem_closure_iff_seq_limit.mp (hdense_s1.closure_eq ▸ Set.mem_univ v)
  choose fn hfn using hun_mem
  choose gn hgn using hvn_mem
  have hfn_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)) atTop (𝓝 u) :=
    by simpa only [hfn] using hun_lim
  have hgn_lim :
      Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (gn n)) atTop (𝓝 v) :=
    by simpa only [hgn] using hvn_lim
  have hfn_s1 : Tendsto (fun n ↦ inclusion (sub_le_self s zero_le_one)
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n))) atTop
      (𝓝 (inclusion (sub_le_self s zero_le_one) u)) :=
    ((inclusion (sub_le_self s zero_le_one)).continuous.tendsto u).comp hfn_lim
  have hT1 : Tendsto (fun n ↦
      (kmMollLiftCLM s ε hε_pos (besselMul hs1
        (inclusion (sub_le_self s zero_le_one)
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)))
        (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (gn n)))).toLp) atTop
      (𝓝 (kmMollLiftCLM s ε hε_pos
        (besselMul hs1 (inclusion (sub_le_self s zero_le_one) u) v)).toLp) :=
    (((continuous_besselToLp s).comp (kmMollLiftCLM s ε hε_pos).continuous).tendsto _).comp
      (((besselMul hs1).continuous₂.tendsto _).comp (hfn_s1.prodMk_nhds hgn_lim))
  have hT2 : Tendsto (fun n ↦
      c0MulLp (toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)))
        (kmMollLiftCLM s ε hε_pos
          (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (gn n))).toLp) atTop
      (𝓝 (c0MulLp (toZeroAtInftyCLM hs u) (kmMollLiftCLM s ε hε_pos v).toLp)) := by
    have h1 := ((toZeroAtInftyCLM hs).continuous.tendsto u).comp hfn_lim
    have h2 := (((continuous_besselToLp s).comp
      (kmMollLiftCLM s ε hε_pos).continuous).tendsto v).comp hgn_lim
    exact (c0MulLp.continuous₂.tendsto _).comp (h1.prodMk_nhds h2)
  have hlhs := (hT1.sub hT2).norm
  have hrhs : Tendsto (fun n ↦
      C * (kmGradBound hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (gn n)‖ +
        ‖toZeroAtInftyCLM hs1 (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (gn n))‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)‖)) atTop
      (𝓝 (C * (kmGradBound hs1 u * ‖v‖ + ‖toZeroAtInftyCLM hs1 v‖ * ‖u‖))) := by
    have hgu := ((continuous_kmGradBound hs1).tendsto u).comp hfn_lim
    have hgv := ((toZeroAtInftyCLM hs1).continuous.tendsto v).comp hgn_lim |>.norm
    exact ((hgu.mul hgn_lim.norm).add (hgv.mul hfn_lim.norm)).const_mul C
  refine le_of_tendsto_of_tendsto hlhs hrhs (.of_forall fun n ↦ ?_)
  dsimp only
  rw [inclusion_toBesselPotentialSpaceCLM, besselMul_toBesselPotentialSpaceCLM,
    ← toLp_mollBessel_eq_kmMollLiftCLM s ε hε_pos,
    ← toLp_mollBessel_eq_kmMollLiftCLM s ε hε_pos,
    c0MulLp_toBessel_kmMollBessel_eq hs ε (fn n) (gn n),
    ← toLp_sub_schwartz, ← kmCommS_def]
  exact hC ε hε_icc (fn n) (gn n) (kmGradBound_nonneg hs1 _) (norm_nonneg _)
    (norm_fderiv_schwartz_le_kmGradBound hs1 (fn n))
    (norm_schwartz_le_norm_toZeroAtInftyCLM hs1 (gn n))

end CommutatorBessel

end TauCeti
