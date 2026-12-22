/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CentralBisection
public import PaperLib.Analysis.OperatorAlgebraClassification.DixmierAverage

import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Center-Valued Normal Trace on Finite Tracial von Neumann Algebras

This module constructs the unique center-valued trace `centerTrace τ : M →ₚ[ℂ] M` on any concrete
von Neumann algebra `M` equipped with a faithful ultraweak-norm-limit tracial state `τ`.

## Main declarations

* `VonNeumannAlgebra.IsCentral`: centrality predicate `∀ a : M, z * a = a * z`.
* `VonNeumannAlgebra.centerTrace`: the center-valued trace `M →ₚ[ℂ] M`.
* `VonNeumannAlgebra.centerTrace_central`, `VonNeumannAlgebra.centerTrace_one`,
  `VonNeumannAlgebra.centerTrace_mul_comm`, `VonNeumannAlgebra.centerTrace_mul_left_of_isCentral`,
  `VonNeumannAlgebra.trace_mul_centerTrace`, `VonNeumannAlgebra.norm_centerTrace_le`,
  `VonNeumannAlgebra.murrayVonNeumannEquiv_of_centerTrace_eq`.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace VonNeumannAlgebra

section CenterTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Centrality predicate inside a concrete von Neumann algebra `M`. -/
def IsCentral {M : VonNeumannAlgebra H} (z : M) : Prop := ∀ a : M, z * a = a * z

lemma isCentral_zero (M : VonNeumannAlgebra H) : IsCentral (0 : M) := fun a ↦ by simp

lemma isCentral_one (M : VonNeumannAlgebra H) : IsCentral (1 : M) := fun a ↦ by simp

lemma isCentral_add {M : VonNeumannAlgebra H} {x y : M} (hx : IsCentral x) (hy : IsCentral y) :
    IsCentral (x + y) := fun a ↦ by rw [add_mul, mul_add, hx a, hy a]

lemma isCentral_sub {M : VonNeumannAlgebra H} {x y : M} (hx : IsCentral x) (hy : IsCentral y) :
    IsCentral (x - y) := fun a ↦ by rw [sub_mul, mul_sub, hx a, hy a]

lemma isCentral_neg {M : VonNeumannAlgebra H} {x : M} (hx : IsCentral x) :
    IsCentral (-x) := fun a ↦ by rw [neg_mul, mul_neg, hx a]

lemma isCentral_smul {M : VonNeumannAlgebra H} (c : ℂ) {x : M} (hx : IsCentral x) :
    IsCentral (c • x) := fun a ↦ by rw [smul_mul_assoc, mul_smul_comm, hx a]

lemma isCentral_mul {M : VonNeumannAlgebra H} {x y : M} (hx : IsCentral x) (hy : IsCentral y) :
    IsCentral (x * y) := fun a ↦ by rw [mul_assoc, hy a, ← mul_assoc, hx a, mul_assoc]

lemma isCentral_star {M : VonNeumannAlgebra H} {x : M} (hx : IsCentral x) :
    IsCentral (star x) := fun a ↦ by
  have h := congrArg star (hx (star a))
  rw [star_mul, star_mul, star_star] at h
  exact h.symm

lemma isCentral_finset_sum {M : VonNeumannAlgebra H} {ι : Type*} (s : Finset ι) (f : ι → M)
    (hf : ∀ i ∈ s, IsCentral (f i)) : IsCentral (∑ i ∈ s, f i) := fun a ↦ by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ hf i hi a

lemma isCentralStarProjection_iff {M : VonNeumannAlgebra H} {w : M} :
    StarProjection.IsCentralStarProjection w ↔ IsStarProjection w ∧ IsCentral w :=
  ⟨fun h ↦ ⟨h.isStarProjection, fun a ↦ (h.mul_comm a).symm⟩,
   fun ⟨hp, hc⟩ ↦ ⟨hp, fun a ↦ (hc a).symm⟩⟩

lemma isCentral_spectralProjLe {M : VonNeumannAlgebra H} {z : M} (hz : 0 ≤ z)
    (hzc : IsCentral z) (t : ℝ) : IsCentral (spectralProjLe z hz t) := fun a ↦
  (commute_spectralProjLe_of_commute hz (hzc a).symm t).symm.eq

lemma isCentralStarProjection_spectralProjLe {M : VonNeumannAlgebra H} {z : M} (hz : 0 ≤ z)
    (hzc : IsCentral z) (t : ℝ) :
    StarProjection.IsCentralStarProjection (spectralProjLe z hz t) :=
  isCentralStarProjection_iff.mpr ⟨isStarProjection_spectralProjLe z hz t,
    isCentral_spectralProjLe hz hzc t⟩

lemma isCentralStarProjection_spectralProjGt {M : VonNeumannAlgebra H} {z : M} (hz : 0 ≤ z)
    (hzc : IsCentral z) (t : ℝ) :
    StarProjection.IsCentralStarProjection (spectralProjGt z hz t) := by
  simpa [spectralProjGt_def] using
    isCentralStarProjection_one_sub' (isCentralStarProjection_spectralProjLe hz hzc t)

private lemma coe_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [Complex.le_def]; exact ⟨hr, rfl⟩

private lemma norm_le_of_nonneg_of_le_smul_one {M : VonNeumannAlgebra H} {x : M}
    {r : ℝ} (hr : 0 ≤ r) (hx0 : 0 ≤ x) (hx1 : x ≤ (r : ℂ) • (1 : M)) : ‖x‖ ≤ r :=
  norm_le_of_neg_smul_le_of_le_smul hx0.isSelfAdjoint hr
    ((neg_nonpos.mpr (smul_nonneg (coe_nonneg hr) zero_le_one)).trans hx0) hx1

private lemma nonneg_of_add_pos_smul_one_nonneg {M : VonNeumannAlgebra H} {x : M}
    (hx : ∀ δ : ℝ, 0 < δ → 0 ≤ x + (δ : ℂ) • (1 : M)) : 0 ≤ x := by
  rw [← Subtype.coe_le_coe]
  change (0 : H →L[ℂ] H) ≤ x.val
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hv1 := (ContinuousLinearMap.isPositive_iff_complex
    ((x + (1 : ℂ) • (1 : M) : M) : H →L[ℂ] H)).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr (hx 1 one_pos))) v
  have h1 : ⟪((x + (1 : ℂ) • (1 : M) : M) : H →L[ℂ] H) v, v⟫_ℂ =
      ⟪x.val v, v⟫_ℂ + ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪x.val v + (1 : ℂ) • v, v⟫_ℂ = _
    simp [one_smul, inner_self_eq_norm_sq_to_K]
  have him : (⟪x.val v, v⟫_ℂ).im = 0 := by
    have him1 : (⟪((x + (1 : ℂ) • (1 : M) : M) : H →L[ℂ] H) v, v⟫_ℂ).im = 0 := by
      rw [← hv1.1]; simp
    have h := congrArg Complex.im h1
    rw [him1, Complex.add_im, Complex.ofReal_im, add_zero] at h
    exact h.symm
  refine ⟨Complex.ext rfl (by simp [him]), le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (‖v‖ ^ 2 + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hvδ := (ContinuousLinearMap.isPositive_iff_complex
    ((x + (δ : ℂ) • (1 : M) : M) : H →L[ℂ] H)).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr (hx δ hδ))) v
  have hδ_eq : (⟪((x + (δ : ℂ) • (1 : M) : M) : H →L[ℂ] H) v, v⟫_ℂ).re =
      (⟪x.val v, v⟫_ℂ).re + δ * ‖v‖ ^ 2 := by
    change (⟪x.val v + (δ : ℂ) • v, v⟫_ℂ).re = _
    rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp [Complex.add_re, sq]
  have hle : 0 ≤ (⟪x.val v, v⟫_ℂ).re + δ * ‖v‖ ^ 2 := hδ_eq ▸ hvδ.2
  have hδ_le : δ * ‖v‖ ^ 2 ≤ ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hε]
  change 0 ≤ (⟪x.val v, v⟫_ℂ).re + ε
  linarith

/-- Positive linear-combination decomposition `x = (a₁ - a₂) + i (b₁ - b₂)` in `M`. -/
structure PosDecomp {M : VonNeumannAlgebra H} (x : M) where
  /-- Positive part of the real part of `x`. -/
  a₁ : M
  /-- Negative part of the real part of `x`. -/
  a₂ : M
  /-- Positive part of the imaginary part of `x`. -/
  b₁ : M
  /-- Negative part of the imaginary part of `x`. -/
  b₂ : M
  ha₁ : 0 ≤ a₁
  ha₂ : 0 ≤ a₂
  hb₁ : 0 ≤ b₁
  hb₂ : 0 ≤ b₂
  hx : x = (a₁ - a₂) + Complex.I • (b₁ - b₂)
  hnorm : ‖a₁‖ ≤ ‖x‖ ∧ ‖a₂‖ ≤ ‖x‖ ∧ ‖b₁‖ ≤ ‖x‖ ∧ ‖b₂‖ ≤ ‖x‖
  hcent : IsCentral x → IsCentral a₁ ∧ IsCentral a₂ ∧ IsCentral b₁ ∧ IsCentral b₂

lemma sa_posDecomp_step {M : VonNeumannAlgebra H} {y : M} (hy : IsSelfAdjoint y) :
    0 ≤ (1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) + y) ∧
    0 ≤ (1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) - y) ∧
    y = (1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) + y) -
      (1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) - y) ∧
    ‖(1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) + y)‖ ≤ ‖y‖ ∧
    ‖(1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) - y)‖ ≤ ‖y‖ ∧
    (IsCentral y →
      IsCentral ((1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) + y)) ∧
      IsCentral ((1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) - y))) := by
  let p₁ : M := (1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) + y)
  let p₂ : M := (1 / 2 : ℂ) • (((‖y‖ : ℝ) : ℂ) • (1 : M) - y)
  have hc12 : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact coe_nonneg (by positivity)
  have hp₁ : 0 ≤ p₁ := by
    have h := neg_norm_smul_one_le_of_isSelfAdjoint hy
    rw [neg_le_iff_add_nonneg, add_comm] at h
    exact smul_nonneg hc12 h
  have hp₂ : 0 ≤ p₂ := smul_nonneg hc12 (sub_nonneg.mpr (le_norm_smul_one_of_isSelfAdjoint hy))
  have hy_eq : y = p₁ - p₂ := by
    have hd (A : M) : (A + y) - (A - y) = (2 : ℂ) • y := by rw [two_smul]; abel
    dsimp [p₁, p₂]
    rw [← smul_sub, hd, smul_smul]
    norm_num
  have h1_le : ‖(1 : M)‖ ≤ 1 := by
    change ‖(1 : H →L[ℂ] H)‖ ≤ 1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have h1m : ‖y‖ * ‖(1 : M)‖ ≤ ‖y‖ := by
    simpa using mul_le_mul_of_nonneg_left h1_le (norm_nonneg y)
  have hn12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hn₁ : ‖p₁‖ ≤ ‖y‖ := by
    dsimp [p₁]; rw [norm_smul, hn12]
    have hsum := norm_add_le (((‖y‖ : ℝ) : ℂ) • (1 : M)) y
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hsum
    change 1 / 2 * ‖(((‖y‖ : ℝ) : ℂ) • (1 : M) + y)‖ ≤ ‖y‖
    linarith
  have hn₂ : ‖p₂‖ ≤ ‖y‖ := by
    dsimp [p₂]; rw [norm_smul, hn12]
    have hsum := norm_sub_le (((‖y‖ : ℝ) : ℂ) • (1 : M)) y
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hsum
    change 1 / 2 * ‖(((‖y‖ : ℝ) : ℂ) • (1 : M) - y)‖ ≤ ‖y‖
    linarith
  have hcent : IsCentral y → IsCentral p₁ ∧ IsCentral p₂ := fun hyc ↦
    ⟨isCentral_smul _ (isCentral_add (isCentral_smul _ (isCentral_one M)) hyc),
     isCentral_smul _ (isCentral_sub (isCentral_smul _ (isCentral_one M)) hyc)⟩
  exact ⟨hp₁, hp₂, hy_eq, hn₁, hn₂, hcent⟩

lemma posDecomp_re_sa {M : VonNeumannAlgebra H} (x : M) :
    IsSelfAdjoint ((1 / 2 : ℂ) • (x + star x)) := by
  change star _ = _
  rw [star_smul, star_add, star_star, add_comm]
  congr 1
  rw [Complex.star_def, map_div₀, map_one, map_ofNat]

lemma posDecomp_im_sa {M : VonNeumannAlgebra H} (x : M) :
    IsSelfAdjoint ((-(Complex.I / 2)) • (x - star x)) := by
  change star _ = _
  rw [star_smul, star_sub, star_star]
  have hc : star (-(Complex.I / 2)) = Complex.I / 2 := by
    rw [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]; ring
  rw [hc, ← neg_sub x (star x), smul_neg, ← neg_smul]

lemma posDecomp_re_add_I_mul_im {M : VonNeumannAlgebra H} (x : M) :
    x = (1 / 2 : ℂ) • (x + star x) + Complex.I • ((-(Complex.I / 2)) • (x - star x)) := by
  have hmul : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
    rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; ring
  rw [smul_add, smul_smul, hmul, smul_sub]
  calc x = (1 : ℂ) • x := (one_smul _ _).symm
    _ = ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • x := by norm_num
    _ = (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • star x +
          ((1 / 2 : ℂ) • x - (1 / 2 : ℂ) • star x) := by rw [add_smul]; abel

/-- Canonical Jordan-type positive decomposition of an element `x : M`. -/
noncomputable def mkPosDecomp {M : VonNeumannAlgebra H} (x : M) : PosDecomp x :=
  let x_re : M := (1 / 2 : ℂ) • (x + star x)
  let x_im : M := (-(Complex.I / 2)) • (x - star x)
  have hre_sa : IsSelfAdjoint x_re := posDecomp_re_sa x
  have him_sa : IsSelfAdjoint x_im := posDecomp_im_sa x
  have hre := sa_posDecomp_step hre_sa
  have him := sa_posDecomp_step him_sa
  have hx_re_im : x = x_re + Complex.I • x_im := posDecomp_re_add_I_mul_im x
  have hxre_norm : ‖x_re‖ ≤ ‖x‖ := by
    dsimp [x_re]; rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := norm_add_le x (star x)
    rw [norm_star] at h
    change 1 / 2 * ‖x + star x‖ ≤ ‖x‖
    linarith
  have hxim_norm : ‖x_im‖ ≤ ‖x‖ := by
    dsimp [x_im]
    rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have h := norm_sub_le x (star x)
    rw [norm_star] at h
    change 1 / 2 * ‖x - star x‖ ≤ ‖x‖
    linarith
  { a₁ := (1 / 2 : ℂ) • (((‖x_re‖ : ℝ) : ℂ) • (1 : M) + x_re)
    a₂ := (1 / 2 : ℂ) • (((‖x_re‖ : ℝ) : ℂ) • (1 : M) - x_re)
    b₁ := (1 / 2 : ℂ) • (((‖x_im‖ : ℝ) : ℂ) • (1 : M) + x_im)
    b₂ := (1 / 2 : ℂ) • (((‖x_im‖ : ℝ) : ℂ) • (1 : M) - x_im)
    ha₁ := hre.1
    ha₂ := hre.2.1
    hb₁ := him.1
    hb₂ := him.2.1
    hx := by rw [← hre.2.2.1, ← him.2.2.1]; exact hx_re_im
    hnorm := ⟨hre.2.2.2.1.trans hxre_norm, hre.2.2.2.2.1.trans hxre_norm,
              him.2.2.2.1.trans hxim_norm, him.2.2.2.2.1.trans hxim_norm⟩
    hcent := fun hxc ↦
      let hc_re := hre.2.2.2.2.2 (isCentral_smul _ (isCentral_add hxc (isCentral_star hxc)))
      let hc_im := him.2.2.2.2.2 (isCentral_smul _ (isCentral_sub hxc (isCentral_star hxc)))
      ⟨hc_re.1, hc_re.2, hc_im.1, hc_im.2⟩ }

private lemma positiveLinearMap_map_sa_im_zero {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    {a : M} (ha : IsSelfAdjoint a) : (τ a).im = 0 := by
  have h := sa_posDecomp_step ha
  let p₁ : M := (1 / 2 : ℂ) • (((‖a‖ : ℝ) : ℂ) • (1 : M) + a)
  let p₂ : M := (1 / 2 : ℂ) • (((‖a‖ : ℝ) : ℂ) • (1 : M) - a)
  have h1 : (τ p₁).im = 0 := (Complex.le_def.mp (τ.map_nonneg h.1)).2.symm
  have h2 : (τ p₂).im = 0 := (Complex.le_def.mp (τ.map_nonneg h.2.1)).2.symm
  rw [h.2.2.1, map_sub, Complex.sub_im, h1, h2, sub_zero]

private lemma positiveLinearMap_map_star {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (x : M) :
    τ (star x) = star (τ x) := by
  let x_re : M := (1 / 2 : ℂ) • (x + star x)
  let x_im : M := (-(Complex.I / 2)) • (x - star x)
  have hre_sa : IsSelfAdjoint x_re := posDecomp_re_sa x
  have him_sa : IsSelfAdjoint x_im := posDecomp_im_sa x
  have hx : x = x_re + Complex.I • x_im := posDecomp_re_add_I_mul_im x
  have hsx : star x = x_re - Complex.I • x_im := by
    calc star x = star (x_re + Complex.I • x_im) := congrArg star hx
      _ = star x_re + star (Complex.I • x_im) := star_add _ _
      _ = x_re - Complex.I • x_im := by
          rw [hre_sa.star_eq, star_smul, him_sa.star_eq, Complex.star_def, Complex.conj_I,
            neg_smul, sub_eq_add_neg]
  have hre0 : (τ x_re).im = 0 := positiveLinearMap_map_sa_im_zero τ hre_sa
  have him0 : (τ x_im).im = 0 := positiveLinearMap_map_sa_im_zero τ him_sa
  have hL : τ (star x) = τ x_re - Complex.I * τ x_im := by
    rw [hsx, map_sub, map_smul τ Complex.I x_im, smul_eq_mul]
  have hR : star (τ x) = star (τ x_re + Complex.I * τ x_im) := by
    rw [hx, map_add, map_smul τ Complex.I x_im, smul_eq_mul]
  rw [hL, hR]
  change τ x_re - Complex.I * τ x_im = starRingEnd ℂ (τ x_re + Complex.I * τ x_im)
  rw [map_add, map_mul, Complex.conj_I, Complex.conj_eq_iff_im.mpr hre0,
    Complex.conj_eq_iff_im.mpr him0]
  ring

private lemma sa_eq_zero_of_isCentral_of_trace_central_mul_eq_zero
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    {y : M} (hy_sa : IsSelfAdjoint y) (hy_cent : IsCentral y)
    (hy_tr : ∀ w : M, StarProjection.IsCentralStarProjection w → (τ (w * y)).re = 0) :
    y = 0 := by
  have hle0 : ∀ {z : M}, IsSelfAdjoint z → IsCentral z →
      (∀ w : M, StarProjection.IsCentralStarProjection w → (τ (w * z)).re = 0) →
      z ≤ 0 := fun {z} hz_sa hz_cent hz_tr ↦ by
    let a : M := ((‖z‖ : ℝ) : ℂ) • (1 : M) + z
    have ha : 0 ≤ a := by
      have h := neg_norm_smul_one_le_of_isSelfAdjoint hz_sa
      rw [neg_le_iff_add_nonneg, add_comm] at h
      exact h
    have ha_cent : IsCentral a :=
      isCentral_add (isCentral_smul _ (isCentral_one M)) hz_cent
    have hadd : ∀ δ : ℝ, 0 < δ → 0 ≤ (-z) + (δ : ℂ) • (1 : M) := fun δ hδ ↦ by
      let e : M := spectralProjGt a ha (‖z‖ + δ)
      have he_cent : StarProjection.IsCentralStarProjection e :=
        isCentralStarProjection_spectralProjGt ha ha_cent (‖z‖ + δ)
      have hlo := le_spectralProjGt_mul a ha (‖z‖ + δ)
      have he_ae : e * a * e = e * a := by
        rw [mul_assoc, ← (isCentralStarProjection_iff.mp he_cent).2 a, ← mul_assoc,
          he_cent.isStarProjection.isIdempotentElem.eq]
      rw [he_ae] at hlo
      have hτ_le : (‖z‖ + δ) * (τ e).re ≤ (τ (e * a)).re := by
        have h1 := (Complex.le_def.mp (OrderHomClass.mono τ hlo)).1
        rw [map_smul τ (((‖z‖ + δ : ℝ) : ℂ)) e, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
        exact h1
      have hτ_ea : (τ (e * a)).re = ‖z‖ * (τ e).re := by
        dsimp [a]
        rw [mul_add, map_add, mul_smul_comm, mul_one]
        change (τ (((‖z‖ : ℝ) : ℂ) • e) + τ (e * z)).re = ‖z‖ * (τ e).re
        rw [map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, hz_tr e he_cent,
          add_zero]
      rw [hτ_ea] at hτ_le
      have hτe_nn : 0 ≤ (τ e).re :=
        (positiveLinearMap_map_proj_nonneg_im_zero τ he_cent.isStarProjection).1
      have hτe_zero : (τ e).re = 0 := by nlinarith
      have hτe_im : (τ e).im = 0 :=
        (positiveLinearMap_map_proj_nonneg_im_zero τ he_cent.isStarProjection).2
      have he_zero : e = 0 := hfaith e (by
        rw [he_cent.isStarProjection.isSelfAdjoint.star_eq,
          he_cent.isStarProjection.isIdempotentElem.eq]
        exact Complex.ext hτe_zero hτe_im)
      have hle_proj : spectralProjLe a ha (‖z‖ + δ) = 1 := by
        have h := congrArg (fun x ↦ (1 : M) - x) he_zero
        simpa [e, spectralProjGt_def] using h
      have hup := spectralProjLe_mul_le a ha (‖z‖ + δ)
      rw [hle_proj, one_mul, mul_one] at hup
      have hdiff : ((‖z‖ + δ : ℝ) : ℂ) • (1 : M) - a = (-z) + (δ : ℂ) • (1 : M) := by
        dsimp [a]
        change (‖z‖ + δ) • (1 : M) - (‖z‖ • (1 : M) + z) = (-z) + δ • (1 : M)
        rw [add_smul]; abel
      rw [← hdiff]
      exact sub_nonneg.mpr hup
    exact sub_nonneg.mp (by simpa [sub_eq_add_neg, zero_add] using
      nonneg_of_add_pos_smul_one_nonneg hadd)
  have hy_le : y ≤ 0 := hle0 hy_sa hy_cent hy_tr
  have hny_le : -y ≤ 0 := hle0 hy_sa.neg (isCentral_neg hy_cent) fun w hw ↦ by
    rw [mul_neg, map_neg, Complex.neg_re, hy_tr w hw, neg_zero]
  exact le_antisymm hy_le (neg_nonpos.mp hny_le)

/-- Uniqueness of a central element determined by its central traces `τ (w * z)`. -/
theorem eq_zero_of_isCentral_of_trace_central_mul_eq_zero
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    {z : M} (hz_cent : IsCentral z)
    (hz_tr : ∀ w : M, StarProjection.IsCentralStarProjection w → τ (w * z) = 0) :
    z = 0 := by
  let z_re : M := (1 / 2 : ℂ) • (z + star z)
  let z_im : M := (-(Complex.I / 2)) • (z - star z)
  have hre_sa : IsSelfAdjoint z_re := posDecomp_re_sa z
  have him_sa : IsSelfAdjoint z_im := posDecomp_im_sa z
  have hre_cent : IsCentral z_re :=
    isCentral_smul _ (isCentral_add hz_cent (isCentral_star hz_cent))
  have him_cent : IsCentral z_im :=
    isCentral_smul _ (isCentral_sub hz_cent (isCentral_star hz_cent))
  have hw_star_z : ∀ w : M, StarProjection.IsCentralStarProjection w → τ (w * star z) = 0 :=
    fun w hw ↦ by
      have heq : w * star z = star (w * z) := by
        rw [star_mul, hw.isStarProjection.isSelfAdjoint.star_eq, (hw.mul_comm (star z)).symm]
      rw [heq, positiveLinearMap_map_star, hz_tr w hw, star_zero]
  have hz_re0 : z_re = 0 :=
    sa_eq_zero_of_isCentral_of_trace_central_mul_eq_zero hfaith hre_sa hre_cent fun w hw ↦ by
      dsimp [z_re]
      rw [mul_smul_comm, mul_add, map_smul τ (1 / 2 : ℂ) _, map_add, hz_tr w hw,
        hw_star_z w hw, add_zero, smul_zero, Complex.zero_re]
  have hz_im0 : z_im = 0 :=
    sa_eq_zero_of_isCentral_of_trace_central_mul_eq_zero hfaith him_sa him_cent fun w hw ↦ by
      dsimp [z_im]
      rw [mul_smul_comm, mul_sub, map_smul τ (-(Complex.I / 2)) _, map_sub, hz_tr w hw,
        hw_star_z w hw, sub_zero, smul_zero, Complex.zero_re]
  have hz_eq : z = z_re + Complex.I • z_im := posDecomp_re_add_I_mul_im z
  rw [hz_eq, hz_re0, hz_im0, smul_zero, add_zero]

private lemma central_proj_mul_nonneg_le {M : VonNeumannAlgebra H} {w x : M}
    (hw : StarProjection.IsCentralStarProjection w) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ w * x ∧ w * x ≤ w := by
  have hw_eq : w * x = star w * x * w := by
    rw [hw.isStarProjection.isSelfAdjoint.star_eq, mul_assoc, hw.mul_comm x, ← mul_assoc,
      hw.isStarProjection.isIdempotentElem.eq]
  have h1 : 0 ≤ w * x := hw_eq ▸ star_left_conjugate_nonneg hx0 w
  have h2 : w * x ≤ w := by
    calc w * x = star w * x * w := hw_eq
      _ ≤ star w * (1 : M) * w := star_left_conjugate_le_of_le hx1
      _ = w := by
          rw [mul_one, hw.isStarProjection.isSelfAdjoint.star_eq,
            hw.isStarProjection.isIdempotentElem.eq]
  exact ⟨h1, h2⟩

lemma exists_centerTraceUnit {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {x : M} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ z : M, IsCentral z ∧ 0 ≤ z ∧ z ≤ 1 ∧
      ∀ w : M, StarProjection.IsCentralStarProjection w → (τ (w * z)).re = (τ (w * x)).re := by
  have hr_bounds : ∀ (j : Fin 1) (w : M), StarProjection.IsCentralStarProjection w →
      0 ≤ (τ (w * ![x] j)).re ∧ (τ (w * ![x] j)).re ≤ (τ w).re := fun j w hw ↦ by
    fin_cases j
    obtain ⟨h1, h2⟩ := central_proj_mul_nonneg_le hw hx0 hx1
    exact ⟨(Complex.le_def.mp (τ.map_nonneg h1)).1, (Complex.le_def.mp (τ.monotone h2)).1⟩
  let step : ∀ n : ℕ, { z : M // IsCentral z ∧ 0 ≤ z ∧ z ≤ 1 ∧
      ∀ w : M, StarProjection.IsCentralStarProjection w →
        |(τ (w * z)).re - (τ (w * x)).re| ≤ 2 / ((n : ℝ) + 1) } := fun n ↦ by
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    let hex := exists_central_partition_osc_le hτ_tr hfaith hτ_ul ![x] hr_bounds hδ hδ
    let R := hex.choose
    let c := hex.choose_spec.choose
    let val := hex.choose_spec.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec.choose_spec
    have hc := hspec.1
    have horth := hspec.2.2.1
    have hval := hspec.2.2.2.1
    have hosc := hspec.2.2.2.2.1
    have hrem := hspec.2.2.2.2.2
    let z : M := ∑ i : Fin R, ((val i 0 : ℝ) : ℂ) • c i
    have hz_cent : IsCentral z := isCentral_finset_sum Finset.univ _ fun i _ ↦
      isCentral_smul _ (isCentralStarProjection_iff.mp (hc i)).2
    have hz0 : 0 ≤ z := Finset.sum_nonneg fun i _ ↦
      smul_nonneg (coe_nonneg (hval i 0).1)
        (isStarProjection_nonneg (hc i).isStarProjection)
    have hsum_proj : IsStarProjection (∑ i : Fin R, c i) :=
      isStarProjection_finset_sum Finset.univ c (fun i _ ↦ (hc i).isStarProjection)
        fun i _ j _ hij ↦ horth i j hij
    have hz1 : z ≤ 1 := by
      have h1 : z ≤ ∑ i : Fin R, c i := Finset.sum_le_sum fun i _ ↦ by
        simpa [one_smul] using smul_le_smul_of_nonneg (hval i 0).2
          (isStarProjection_nonneg (hc i).isStarProjection)
      exact h1.trans (isStarProjection_le_one hsum_proj)
    have hz_err : ∀ w : M, StarProjection.IsCentralStarProjection w →
        |(τ (w * z)).re - (τ (w * x)).re| ≤ 2 / ((n : ℝ) + 1) := fun w hw ↦ by
      let rem : M := 1 - ∑ i : Fin R, c i
      have hrem_cent : StarProjection.IsCentralStarProjection rem :=
        isCentralStarProjection_one_sub'
          (isCentralStarProjection_finset_sum' Finset.univ c (fun i _ ↦ hc i)
            fun i _ j _ hij ↦ horth i j hij)
      have hw_split : w = w * rem + ∑ i : Fin R, w * c i := by
        dsimp [rem]; rw [← Finset.mul_sum, mul_sub, mul_one, sub_add_cancel]
      have hwc_cent : ∀ i, StarProjection.IsCentralStarProjection (w * c i) := fun i ↦
        isCentralStarProjection_mul' hw (hc i)
      have hwc_le : ∀ i, StarProjection.ProjLe (w * c i) (c i) := fun i ↦ by
        rw [StarProjection.projLe_iff, mul_assoc, (hc i).isStarProjection.isIdempotentElem.eq]
      have hwc_z : ∀ i, (w * c i) * z = ((val i 0 : ℝ) : ℂ) • (w * c i) := fun i ↦ by
        dsimp [z]; rw [Finset.mul_sum]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [mul_smul_comm, mul_assoc, horth i j hji.symm, mul_zero, smul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        rw [mul_smul_comm, mul_assoc, (hc i).isStarProjection.isIdempotentElem.eq]
      have hrem_z : (w * rem) * z = 0 := by
        dsimp [z, rem]; rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [mul_smul_comm, mul_assoc]
        have hr_cj : rem * c j = 0 := by
          dsimp [rem]; rw [sub_mul, one_mul, Finset.sum_mul,
            Finset.sum_eq_single j (fun i _ hij ↦ horth i j hij)
              (fun h ↦ (h (Finset.mem_univ _)).elim),
            (hc j).isStarProjection.isIdempotentElem.eq, sub_self]
        rw [hr_cj, mul_zero, smul_zero]
      have hdiff : (τ (w * z)).re - (τ (w * x)).re =
          (∑ i : Fin R, ((τ ((w * c i) * z)).re - (τ ((w * c i) * x)).re)) +
            (-(τ ((w * rem) * x)).re) := by
        conv_lhs => rw [hw_split]
        simp only [add_mul, Finset.sum_mul, map_add, map_sum, Complex.add_re, Complex.re_sum,
          hrem_z, map_zero, Complex.zero_re, Finset.sum_sub_distrib]
        ring
      have hterm : ∀ i : Fin R, |(τ ((w * c i) * z)).re - (τ ((w * c i) * x)).re| ≤
          (1 / ((n : ℝ) + 1)) * (τ (w * c i)).re := fun i ↦ by
        rw [hwc_z i, map_smul τ ((val i 0 : ℝ) : ℂ) (w * c i), smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_sub_comm]
        exact hosc i 0 (w * c i) (hwc_cent i) (hwc_le i)
      have hwrem_cent : StarProjection.IsCentralStarProjection (w * rem) :=
        isCentralStarProjection_mul' hw hrem_cent
      have hrem_bnd : |-(τ ((w * rem) * x)).re| ≤ 1 / ((n : ℝ) + 1) := by
        rw [abs_neg]
        obtain ⟨h1, h2⟩ := central_proj_mul_nonneg_le hwrem_cent hx0 hx1
        have hre1 : 0 ≤ (τ ((w * rem) * x)).re := (Complex.le_def.mp (τ.map_nonneg h1)).1
        have hre2 : (τ ((w * rem) * x)).re ≤ (τ (w * rem)).re :=
          (Complex.le_def.mp (τ.monotone h2)).1
        have hre3 : (τ (w * rem)).re ≤ (τ rem).re := by
          have hle : StarProjection.ProjLe (w * rem) rem := by
            rw [StarProjection.projLe_iff, mul_assoc,
              hrem_cent.isStarProjection.isIdempotentElem.eq]
          exact positiveLinearMap_re_le_of_projLe τ hwrem_cent.isStarProjection
            hrem_cent.isStarProjection hle
        rw [abs_of_nonneg hre1]
        exact (hre2.trans hre3).trans hrem.le
      have hsum_tr : ∑ i : Fin R, (τ (w * c i)).re ≤ (τ w).re := by
        rw [← Complex.re_sum, ← map_sum, ← Finset.mul_sum]
        have hwsum : IsStarProjection (w * ∑ i : Fin R, c i) :=
          isStarProjection_mul_central' hw hsum_proj
        have hle : StarProjection.ProjLe (w * ∑ i : Fin R, c i) w := by
          rw [StarProjection.projLe_iff, mul_assoc, ← (isCentralStarProjection_iff.mp hw).2 _,
            ← mul_assoc, hw.isStarProjection.isIdempotentElem.eq]
        exact positiveLinearMap_re_le_of_projLe τ hwsum hw.isStarProjection hle
      have hτw_le : (τ w).re ≤ 1 := by
        calc (τ w).re ≤ (τ 1).re :=
              positiveLinearMap_re_le_of_projLe τ hw.isStarProjection (.one M)
                (StarProjection.projLe_one_right w)
          _ = 1 := by rw [hτ_tr.1, Complex.one_re]
      rw [hdiff]
      calc |(∑ i : Fin R, ((τ ((w * c i) * z)).re - (τ ((w * c i) * x)).re)) +
              (-(τ ((w * rem) * x)).re)|
          ≤ |∑ i : Fin R, ((τ ((w * c i) * z)).re - (τ ((w * c i) * x)).re)| +
              |-(τ ((w * rem) * x)).re| := abs_add_le _ _
        _ ≤ (∑ i : Fin R, |(τ ((w * c i) * z)).re - (τ ((w * c i) * x)).re|) +
              1 / ((n : ℝ) + 1) := add_le_add (Finset.abs_sum_le_sum_abs _ _) hrem_bnd
        _ ≤ (∑ i : Fin R, (1 / ((n : ℝ) + 1)) * (τ (w * c i)).re) + 1 / ((n : ℝ) + 1) :=
              add_le_add (Finset.sum_le_sum fun i _ ↦ hterm i) le_rfl
        _ = (1 / ((n : ℝ) + 1)) * (∑ i : Fin R, (τ (w * c i)).re) + 1 / ((n : ℝ) + 1) := by
              rw [Finset.mul_sum]
        _ ≤ (1 / ((n : ℝ) + 1)) * 1 + 1 / ((n : ℝ) + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (hsum_tr.trans hτw_le) hδ.le) le_rfl
        _ = 2 / ((n : ℝ) + 1) := by ring
    exact ⟨z, hz_cent, hz0, hz1, hz_err⟩
  let zseq : ℕ → M := fun n ↦ (step n).val
  have hzseq_norm : ∀ n, ‖zseq n‖ ≤ 1 := fun n ↦
    norm_le_of_neg_smul_le_of_le_smul (step n).property.2.1.isSelfAdjoint zero_le_one
      ((neg_nonpos.mpr (by simp)).trans (step n).property.2.1) (by simpa using
          (step n).property.2.2.1)
  let BallWOT : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)
  have hBall_cpt : IsCompact BallWOT := M.isCompact_image_ofCLM_inter_closedBall 0 1
  have hmem_ball : ∀ n, ContinuousLinearMapWOT.ofCLM (zseq n).val ∈ BallWOT := fun n ↦
    ⟨(zseq n).val,
      ⟨(zseq n).property, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hzseq_norm n⟩,
      rfl⟩
  have hle_princ : Filter.map (fun n ↦ ContinuousLinearMapWOT.ofCLM (zseq n).val) atTop ≤
      𝓟 BallWOT :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hmem_ball))
  obtain ⟨Z_wot, ⟨Z_op, ⟨hZ_mem, hZ_ball⟩, rfl⟩, hcl⟩ := hBall_cpt hle_princ
  let Z : M := ⟨Z_op, hZ_mem⟩
  have hZ_norm : ‖Z‖ ≤ 1 := by
    simpa [Z, Metric.mem_closedBall, dist_zero_right] using hZ_ball
  have hcl_eval : ∀ (T : (H →WOT[ℂ] H) → ℂ), Continuous T →
      ∀ f : ℂ → Prop, IsClosed {c | f c} →
          (∀ n, f (T (ContinuousLinearMapWOT.ofCLM (zseq n).val))) →
      f (T (ContinuousLinearMapWOT.ofCLM Z_op)) := by
    intro T hT f hf hfn
    by_contra hnot
    have hcl_T : ClusterPt (T (ContinuousLinearMapWOT.ofCLM Z_op))
        (Filter.map (fun n ↦ T (ContinuousLinearMapWOT.ofCLM (zseq n).val)) atTop) := by
      simpa only [Filter.map_map, Function.comp_def] using hcl.map hT.continuousAt tendsto_map
    have hfreq := mapClusterPt_iff_frequently.mp hcl_T _ (hf.isOpen_compl.mem_nhds hnot)
    obtain ⟨n, hn⟩ := hfreq.exists
    exact hn (hfn n)
  have hZ_cent : IsCentral Z := fun a ↦ by
    apply Subtype.ext; ext η; apply ext_inner_left ℂ; intro ξ
    let φ : (H →WOT[ℂ] H) → ℂ := fun T ↦
      ⟪ξ, ContinuousLinearMapWOT.toCLM T (a.val η)⟫_ℂ -
        ⟪(star a.val) ξ, ContinuousLinearMapWOT.toCLM T η⟫_ℂ
    have hφ_cont : Continuous φ :=
      (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (a.val η) ξ).sub
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_id η ((star a.val) ξ))
    have hφ_zero : ∀ n, φ (ContinuousLinearMapWOT.ofCLM (zseq n).val) = 0 := fun n ↦ by
      dsimp [φ]
      have h1 : ⟪(star a.val) ξ, (zseq n).val η⟫_ℂ = ⟪ξ, a.val ((zseq n).val η)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      have hc := congrArg (fun m : M ↦ m.val η) ((step n).property.1 a)
      change ((zseq n).val * a.val) η = (a.val * (zseq n).val) η at hc
      rw [mul_apply_eq_comp, mul_apply_eq_comp] at hc
      change ⟪ξ, (zseq n).val (a.val η)⟫_ℂ - ⟪(star a.val) ξ, (zseq n).val η⟫_ℂ = 0
      rw [h1, ← hc, sub_self]
    have hφ_Z : φ (ContinuousLinearMapWOT.ofCLM Z_op) = 0 :=
      hcl_eval φ hφ_cont (fun c ↦ c = 0) isClosed_singleton hφ_zero
    have hZ_eq := sub_eq_zero.mp hφ_Z
    dsimp [φ] at hZ_eq
    change ⟪ξ, (Z.val * a.val) η⟫_ℂ = ⟪ξ, (a.val * Z.val) η⟫_ℂ
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    have h1 : ⟪ξ, a.val (Z_op η)⟫_ℂ = ⟪(star a.val) ξ, Z_op η⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [h1]
    exact hZ_eq
  have hZ_sa : Z.val.IsSymmetric := fun u v ↦ by
    let φ : (H →WOT[ℂ] H) → ℂ := fun T ↦
      ⟪ContinuousLinearMapWOT.toCLM T u, v⟫_ℂ - ⟪u, ContinuousLinearMapWOT.toCLM T v⟫_ℂ
    have hφ_cont : Continuous φ :=
      (Complex.continuous_conj.comp
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_id u v)).congr
        (fun T ↦ by simp [inner_conj_symm]) |>.sub
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_id v u)
    have hsym := hcl_eval φ hφ_cont (fun c ↦ c = 0) isClosed_singleton fun n ↦ by
      have hsym_n := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (Subtype.coe_le_coe.mpr (step n).property.2.1).isSelfAdjoint
      exact sub_eq_zero.mpr (hsym_n u v)
    exact sub_eq_zero.mp hsym
  have hcl_nonneg : IsClosed {c : ℂ | 0 ≤ c} := by
    have heq : {c : ℂ | 0 ≤ c} = {c : ℂ | 0 ≤ c.re} ∩ {c : ℂ | c.im = 0} := by
      ext c; change 0 ≤ c ↔ 0 ≤ c.re ∧ c.im = 0
      rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨a, b.symm⟩, fun ⟨a, b⟩ ↦ ⟨a, b.symm⟩⟩
    rw [heq]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hZ0 : 0 ≤ Z := by
    rw [← Subtype.coe_le_coe]
    change (0 : H →L[ℂ] H) ≤ Z_op
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨hZ_sa, fun ξ ↦ ?_⟩
    change 0 ≤ ⟪Z_op ξ, ξ⟫_ℂ
    rw [show ⟪Z_op ξ, ξ⟫_ℂ = ⟪ξ, Z_op ξ⟫_ℂ from hZ_sa ξ ξ]
    let φ : (H →WOT[ℂ] H) → ℂ := fun T ↦ ⟪ξ, ContinuousLinearMapWOT.toCLM T ξ⟫_ℂ
    have hφ_cont : Continuous φ :=
      ContinuousLinearMapWOT.continuous_inner_apply continuous_id ξ ξ
    exact hcl_eval φ hφ_cont (fun c ↦ 0 ≤ c) hcl_nonneg fun n ↦
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (step n).property.2.1)).inner_nonneg_right ξ
  have hZ1 : Z ≤ 1 := by
    rw [← sub_nonneg, ← Subtype.coe_le_coe]
    change (0 : H →L[ℂ] H) ≤ 1 - Z_op
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    have h1Z_sa : ((1 : H →L[ℂ] H) - Z_op).IsSymmetric := by
      rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      exact IsSelfAdjoint.sub (by rw [IsSelfAdjoint, star_one])
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hZ_sa)
    refine ⟨h1Z_sa, fun ξ ↦ ?_⟩
    change 0 ≤ ⟪(1 - Z_op) ξ, ξ⟫_ℂ
    rw [show ⟪(1 - Z_op) ξ, ξ⟫_ℂ = ⟪ξ, (1 - Z_op) ξ⟫_ℂ from h1Z_sa ξ ξ]
    let φ : (H →WOT[ℂ] H) → ℂ := fun T ↦ ⟪ξ, ξ - ContinuousLinearMapWOT.toCLM T ξ⟫_ℂ
    have hφ_cont : Continuous φ := by
      have hsub : φ = fun T ↦ ⟪ξ, ξ⟫_ℂ - ⟪ξ, ContinuousLinearMapWOT.toCLM T ξ⟫_ℂ :=
        funext fun T ↦ inner_sub_right _ _ _
      rw [hsub]
      exact continuous_const.sub (ContinuousLinearMapWOT.continuous_inner_apply continuous_id ξ ξ)
    exact hcl_eval φ hφ_cont (fun c ↦ 0 ≤ c) hcl_nonneg fun n ↦
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr (step n).property.2.2.1))).inner_nonneg_right ξ
  refine ⟨Z, hZ_cent, hZ0, hZ1, fun w hw ↦ ?_⟩
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨m, η, ξ, happrox⟩ := hτ_ul (ε / 8) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 / ε)
  have hN₀_err : ∀ n, N₀ ≤ n → 2 / ((n : ℝ) + 1) < ε / 4 := fun n hn ↦ by
    have h1 : 8 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hn)
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 8 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  let ψ : (H →WOT[ℂ] H) → ℂ := fun T ↦
    ∑ i : Fin m, ⟪(star w.val) (η i), ContinuousLinearMapWOT.toCLM T (ξ i)⟫_ℂ
  have hψ_cont : Continuous ψ := by
    suffices ∀ s : Finset (Fin m), Continuous (fun T : H →WOT[ℂ] H ↦
        ∑ i ∈ s, ⟪(star w.val) (η i), ContinuousLinearMapWOT.toCLM T (ξ i)⟫_ℂ) from
      this Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert i s his hs =>
      simp only [Finset.sum_insert his]
      exact (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (ξ i)
        ((star w.val) (η i))).add hs
  have hcl_ψ : ClusterPt (ψ (ContinuousLinearMapWOT.ofCLM Z_op))
      (Filter.map (fun n ↦ ψ (ContinuousLinearMapWOT.ofCLM (zseq n).val)) atTop) := by
    simpa only [Filter.map_map, Function.comp_def] using hcl.map hψ_cont.continuousAt tendsto_map
  have hfreq := mapClusterPt_iff_frequently.mp hcl_ψ _ (Metric.ball_mem_nhds _ (by positivity :
    0 < ε / 4))
  obtain ⟨n, hn_ball, hn_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop N₀)).exists
  have hψ_diff : ‖ψ (ContinuousLinearMapWOT.ofCLM (zseq n).val) -
      ψ (ContinuousLinearMapWOT.ofCLM Z_op)‖ < ε / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hn_ball
  have hwnorm : ‖w‖ ≤ 1 := norm_isStarProjection_le_one hw.isStarProjection
  have hdiff_norm : ‖w * (zseq n - Z)‖ ≤ 2 := by
    calc ‖w * (zseq n - Z)‖ ≤ ‖w‖ * ‖zseq n - Z‖ := norm_mul_le _ _
      _ ≤ 1 * (‖zseq n‖ + ‖Z‖) := mul_le_mul hwnorm (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 + 1) := by gcongr; exact hzseq_norm n
      _ = 2 := by norm_num
  have hψ_eq : ∑ i : Fin m, ⟪η i, (w * (zseq n - Z)).val (ξ i)⟫_ℂ =
      ψ (ContinuousLinearMapWOT.ofCLM (zseq n).val) - ψ (ContinuousLinearMapWOT.ofCLM Z_op) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪η i, (w.val * ((zseq n).val - Z_op)) (ξ i)⟫_ℂ =
      ⟪(star w.val) (η i), (zseq n).val (ξ i)⟫_ℂ - ⟪(star w.val) (η i), Z_op (ξ i)⟫_ℂ
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, sub_apply, inner_sub_right]
  have hτ_diff : ‖τ (w * zseq n) - τ (w * Z)‖ < ε / 2 := by
    have h1 := happrox (w * (zseq n - Z))
    rw [hψ_eq] at h1
    have h2 : τ (w * zseq n) - τ (w * Z) = τ (w * (zseq n - Z)) := by
      rw [mul_sub, map_sub]
    rw [h2]
    calc ‖τ (w * (zseq n - Z))‖
        ≤ ‖τ (w * (zseq n - Z)) -
            (ψ (ContinuousLinearMapWOT.ofCLM (zseq n).val) -
              ψ (ContinuousLinearMapWOT.ofCLM Z_op))‖ +
            ‖ψ (ContinuousLinearMapWOT.ofCLM (zseq n).val) -
              ψ (ContinuousLinearMapWOT.ofCLM Z_op)‖ := by
          have htri := norm_add_le
            (τ (w * (zseq n - Z)) -
              (ψ (ContinuousLinearMapWOT.ofCLM (zseq n).val) -
                ψ (ContinuousLinearMapWOT.ofCLM Z_op)))
            (ψ (ContinuousLinearMapWOT.ofCLM (zseq n).val) -
              ψ (ContinuousLinearMapWOT.ofCLM Z_op))
          simpa using htri
      _ ≤ (ε / 8) * ‖w * (zseq n - Z)‖ +
            ‖ψ (ContinuousLinearMapWOT.ofCLM (zseq n).val) -
              ψ (ContinuousLinearMapWOT.ofCLM Z_op)‖ := add_le_add h1 le_rfl
      _ < (ε / 8) * 2 + ε / 4 := add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_left hdiff_norm (by positivity)) hψ_diff
      _ = ε / 2 := by ring
  rw [Real.dist_eq]
  have hlt : |(τ (w * Z)).re - (τ (w * x)).re| < ε := by
    calc |(τ (w * Z)).re - (τ (w * x)).re|
        ≤ |(τ (w * Z)).re - (τ (w * zseq n)).re| + |(τ (w * zseq n)).re - (τ (w * x)).re| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_sub_le (τ (w * Z)).re (τ (w * zseq n)).re
            (τ (w * x)).re
      _ < ε / 2 + ε / 4 := add_lt_add
            (by
              rw [abs_sub_comm, ← Complex.sub_re]
              exact (Complex.abs_re_le_norm _).trans_lt hτ_diff)
            ((step n).property.2.2.2 w hw |>.trans_lt (hN₀_err n hn_ge))
      _ ≤ ε := by linarith
  exact hlt.le

private lemma positiveLinearMap_map_central_proj_sa {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    {w x : M} (hw : StarProjection.IsCentralStarProjection w) (hx : IsSelfAdjoint x) :
    (τ (w * x)).im = 0 := by
  refine positiveLinearMap_map_sa_im_zero τ ?_
  change star (w * x) = w * x
  rw [star_mul, hx.star_eq, hw.isStarProjection.isSelfAdjoint.star_eq, (hw.mul_comm x).symm]

/-- Center-valued trace of a positive element `x ≥ 0` in `M`. -/
noncomputable def centerTracePos {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) (hx : 0 ≤ x) : M :=
  let c : ℝ := ‖x‖ + 1
  have hc : 0 < c := by positivity
  let y : M := ((c⁻¹ : ℝ) : ℂ) • x
  have hy0 : 0 ≤ y := smul_nonneg
    (by rw [Complex.le_def]; exact ⟨(inv_pos.mpr hc).le, rfl⟩) hx
  have hy1 : y ≤ 1 := by
    have h1 : y ≤ ((c⁻¹ : ℝ) : ℂ) • (((‖x‖ : ℝ) : ℂ) • (1 : M)) :=
      smul_le_smul_of_le (inv_pos.mpr hc).le (le_norm_smul_one_of_nonneg hx)
    have h2 : ((c⁻¹ : ℝ) : ℂ) • (((‖x‖ : ℝ) : ℂ) • (1 : M)) ≤ 1 := by
      rw [smul_smul]
      simpa [one_smul] using smul_le_smul_of_nonneg
        (show c⁻¹ * ‖x‖ ≤ 1 by rw [inv_mul_le_iff₀ hc]; linarith) zero_le_one
    exact h1.trans h2
  ((c : ℝ) : ℂ) • (exists_centerTraceUnit hτ_tr hfaith hτ_ul hy0 hy1).choose

private lemma centerTracePos_spec {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {x : M} (hx : 0 ≤ x) :
    IsCentral (centerTracePos hτ_tr hfaith hτ_ul x hx) ∧
    0 ≤ centerTracePos hτ_tr hfaith hτ_ul x hx ∧
    centerTracePos hτ_tr hfaith hτ_ul x hx ≤ ((‖x‖ + 1 : ℝ) : ℂ) • (1 : M) ∧
    ∀ w : M, StarProjection.IsCentralStarProjection w →
      τ (w * centerTracePos hτ_tr hfaith hτ_ul x hx) = τ (w * x) := by
  dsimp only [centerTracePos]
  set c : ℝ := ‖x‖ + 1
  have hc : 0 < c := by positivity
  set y : M := ((c⁻¹ : ℝ) : ℂ) • x
  have hy0 : 0 ≤ y := smul_nonneg
    (by rw [Complex.le_def]; exact ⟨(inv_pos.mpr hc).le, rfl⟩) hx
  have hy1 : y ≤ 1 := by
    have h1 : y ≤ ((c⁻¹ : ℝ) : ℂ) • (((‖x‖ : ℝ) : ℂ) • (1 : M)) :=
      smul_le_smul_of_le (inv_pos.mpr hc).le (le_norm_smul_one_of_nonneg hx)
    have h2 : ((c⁻¹ : ℝ) : ℂ) • (((‖x‖ : ℝ) : ℂ) • (1 : M)) ≤ 1 := by
      rw [smul_smul]
      simpa [one_smul] using smul_le_smul_of_nonneg
        (show c⁻¹ * ‖x‖ ≤ 1 by rw [inv_mul_le_iff₀ hc]; linarith) zero_le_one
    exact h1.trans h2
  have hsp := (exists_centerTraceUnit hτ_tr hfaith hτ_ul hy0 hy1).choose_spec
  set Z := (exists_centerTraceUnit hτ_tr hfaith hτ_ul hy0 hy1).choose
  refine ⟨isCentral_smul _ hsp.1, smul_nonneg (coe_nonneg hc.le) hsp.2.1,
    smul_le_smul_of_le hc.le hsp.2.2.1, fun w hw ↦ ?_⟩
  have hre : (τ (w * Z)).re = (τ (w * y)).re := hsp.2.2.2 w hw
  have himZ : (τ (w * Z)).im = 0 :=
    positiveLinearMap_map_central_proj_sa τ hw hsp.2.1.isSelfAdjoint
  have himy : (τ (w * y)).im = 0 :=
    positiveLinearMap_map_central_proj_sa τ hw hy0.isSelfAdjoint
  have hwy : τ (w * Z) = τ (w * y) := Complex.ext hre (himZ.trans himy.symm)
  have hcy : ((c : ℝ) : ℂ) • y = x := by
    dsimp [y]; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  calc τ (w * ((c : ℂ) • Z)) = (c : ℂ) * τ (w * Z) := by
        rw [mul_smul_comm, map_smul, smul_eq_mul]
    _ = (c : ℂ) * τ (w * y) := by rw [hwy]
    _ = τ (w * ((c : ℂ) • y)) := by
        rw [mul_smul_comm (c : ℂ) w y, map_smul, smul_eq_mul]
    _ = τ (w * x) := by rw [hcy]

/-- Underlying function of the center-valued trace on `M`. -/
noncomputable def centerTraceFun {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) : M :=
  let d := mkPosDecomp x
  (centerTracePos hτ_tr hfaith hτ_ul d.a₁ d.ha₁ -
      centerTracePos hτ_tr hfaith hτ_ul d.a₂ d.ha₂) +
    Complex.I •
      (centerTracePos hτ_tr hfaith hτ_ul d.b₁ d.hb₁ -
        centerTracePos hτ_tr hfaith hτ_ul d.b₂ d.hb₂)

private lemma centerTraceFun_spec {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) :
    IsCentral (centerTraceFun hτ_tr hfaith hτ_ul x) ∧
    ∀ w : M, StarProjection.IsCentralStarProjection w →
      τ (w * centerTraceFun hτ_tr hfaith hτ_ul x) = τ (w * x) := by
  dsimp only [centerTraceFun]
  set d := mkPosDecomp x
  have h1 := centerTracePos_spec hτ_tr hfaith hτ_ul d.ha₁
  have h2 := centerTracePos_spec hτ_tr hfaith hτ_ul d.ha₂
  have h3 := centerTracePos_spec hτ_tr hfaith hτ_ul d.hb₁
  have h4 := centerTracePos_spec hτ_tr hfaith hτ_ul d.hb₂
  refine ⟨isCentral_add (isCentral_sub h1.1 h2.1) (isCentral_smul _ (isCentral_sub h3.1 h4.1)),
    fun w hw ↦ ?_⟩
  rw [mul_add, map_add, mul_sub, map_sub, mul_smul_comm, map_smul, mul_sub, map_sub,
    h1.2.2.2 w hw, h2.2.2.2 w hw, h3.2.2.2 w hw, h4.2.2.2 w hw,
    ← map_sub, ← mul_sub, ← map_sub, ← mul_sub, ← map_smul, ← mul_smul_comm, ← map_add, ← mul_add,
    ← d.hx]

private lemma centerTraceFun_eq_of_isCentral {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {x z : M} (hz_cent : IsCentral z)
    (hz_tr : ∀ w : M, StarProjection.IsCentralStarProjection w → τ (w * z) = τ (w * x)) :
    z = centerTraceFun hτ_tr hfaith hτ_ul x := by
  have hsp := centerTraceFun_spec hτ_tr hfaith hτ_ul x
  refine sub_eq_zero.mp (eq_zero_of_isCentral_of_trace_central_mul_eq_zero hfaith
    (isCentral_sub hz_cent hsp.1) fun w hw ↦ ?_)
  rw [mul_sub, map_sub, hz_tr w hw, hsp.2 w hw, sub_self]

/-- The unique **center-valued normal trace** `centerTrace τ : M →ₚ[ℂ] M` associated with a
faithful ultraweak-norm-limit tracial state `τ`. -/
noncomputable def centerTrace {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ) :
    M →ₚ[ℂ] M :=
  PositiveLinearMap.mk₀
    { toFun := centerTraceFun hτ_tr hfaith hτ_ul
      map_add' := fun x y ↦ by
        have hx := centerTraceFun_spec hτ_tr hfaith hτ_ul x
        have hy := centerTraceFun_spec hτ_tr hfaith hτ_ul y
        exact (centerTraceFun_eq_of_isCentral hτ_tr hfaith hτ_ul (isCentral_add hx.1 hy.1)
          fun w hw ↦ by rw [mul_add, map_add, hx.2 w hw, hy.2 w hw, ← map_add, ← mul_add]).symm
      map_smul' := fun c x ↦ by
        have hx := centerTraceFun_spec hτ_tr hfaith hτ_ul x
        exact (centerTraceFun_eq_of_isCentral hτ_tr hfaith hτ_ul (isCentral_smul c hx.1)
          fun w hw ↦ by
            rw [mul_smul_comm, map_smul, hx.2 w hw, ← map_smul, ← mul_smul_comm]).symm }
    fun x hx ↦ by
      have hpos := centerTracePos_spec hτ_tr hfaith hτ_ul hx
      have heq := centerTraceFun_eq_of_isCentral hτ_tr hfaith hτ_ul hpos.1 hpos.2.2.2
      change 0 ≤ centerTraceFun hτ_tr hfaith hτ_ul x
      rw [← heq]
      exact hpos.2.1

theorem centerTrace_central {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) : IsCentral (centerTrace hτ_tr hfaith hτ_ul x) :=
  (centerTraceFun_spec hτ_tr hfaith hτ_ul x).1

theorem trace_central_proj_mul_centerTrace {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {w : M} (hw : StarProjection.IsCentralStarProjection w) (x : M) :
    τ (w * centerTrace hτ_tr hfaith hτ_ul x) = τ (w * x) :=
  (centerTraceFun_spec hτ_tr hfaith hτ_ul x).2 w hw

theorem centerTrace_eq_of_isCentral {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {x z : M} (hz_cent : IsCentral z)
    (hz_tr : ∀ w : M, StarProjection.IsCentralStarProjection w → τ (w * z) = τ (w * x)) :
    centerTrace hτ_tr hfaith hτ_ul x = z :=
  (centerTraceFun_eq_of_isCentral hτ_tr hfaith hτ_ul hz_cent hz_tr).symm

theorem centerTrace_self_of_isCentral {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {z : M} (hz : IsCentral z) :
    centerTrace hτ_tr hfaith hτ_ul z = z :=
  centerTrace_eq_of_isCentral hτ_tr hfaith hτ_ul hz fun _ _ ↦ rfl

@[simp] theorem centerTrace_one {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ) :
    centerTrace hτ_tr hfaith hτ_ul 1 = 1 :=
  centerTrace_self_of_isCentral hτ_tr hfaith hτ_ul (isCentral_one M)

@[simp] theorem trace_centerTrace {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) : τ (centerTrace hτ_tr hfaith hτ_ul x) = τ x := by
  have h := trace_central_proj_mul_centerTrace hτ_tr hfaith hτ_ul
    (isCentralStarProjection_iff.mpr ⟨.one M, isCentral_one M⟩) x
  simpa using h

theorem centerTrace_star {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) :
    centerTrace hτ_tr hfaith hτ_ul (star x) = star (centerTrace hτ_tr hfaith hτ_ul x) := by
  refine centerTrace_eq_of_isCentral hτ_tr hfaith hτ_ul
    (isCentral_star (centerTrace_central hτ_tr hfaith hτ_ul x)) fun w hw ↦ ?_
  have hw1 : w * star (centerTrace hτ_tr hfaith hτ_ul x) =
      star (w * centerTrace hτ_tr hfaith hτ_ul x) := by
    rw [star_mul, hw.isStarProjection.isSelfAdjoint.star_eq, (hw.mul_comm _).symm]
  have hw2 : w * star x = star (w * x) := by
    rw [star_mul, hw.isStarProjection.isSelfAdjoint.star_eq, (hw.mul_comm (star x)).symm]
  rw [hw1, hw2, positiveLinearMap_map_star, positiveLinearMap_map_star,
    trace_central_proj_mul_centerTrace hτ_tr hfaith hτ_ul hw x]

theorem centerTrace_mul_comm {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x y : M) :
    centerTrace hτ_tr hfaith hτ_ul (x * y) = centerTrace hτ_tr hfaith hτ_ul (y * x) := by
  refine centerTrace_eq_of_isCentral hτ_tr hfaith hτ_ul
    (centerTrace_central hτ_tr hfaith hτ_ul (y * x)) fun w hw ↦ ?_
  rw [trace_central_proj_mul_centerTrace hτ_tr hfaith hτ_ul hw (y * x),
    ← mul_assoc, hτ_tr.2 (w * y) x, ← mul_assoc, hw.mul_comm x, mul_assoc]

theorem centerTrace_mul_left_of_isCentralProj {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {u : M} (hu : StarProjection.IsCentralStarProjection u) (x : M) :
    centerTrace hτ_tr hfaith hτ_ul (u * x) = u * centerTrace hτ_tr hfaith hτ_ul x := by
  refine centerTrace_eq_of_isCentral hτ_tr hfaith hτ_ul
    (isCentral_mul (isCentralStarProjection_iff.mp hu).2
      (centerTrace_central hτ_tr hfaith hτ_ul x)) fun w hw ↦ ?_
  rw [← mul_assoc, trace_central_proj_mul_centerTrace hτ_tr hfaith hτ_ul
    (isCentralStarProjection_mul' hw hu) x, mul_assoc]

private lemma norm_centerTrace_le_eight_mul {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) : ‖centerTrace hτ_tr hfaith hτ_ul x‖ ≤ 8 * ‖x‖ := by
  have hnorm_pos : ∀ {y : M}, 0 ≤ y → ‖centerTrace hτ_tr hfaith hτ_ul y‖ ≤ 2 * ‖y‖ := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let E := centerTrace hτ_tr hfaith hτ_ul
      have hy_le : y ≤ ((‖y‖ : ℝ) : ℂ) • (1 : M) := le_norm_smul_one_of_nonneg hy
      have hE_le : E y ≤ ((‖y‖ : ℝ) : ℂ) • (1 : M) := by
        calc E y ≤ E (((‖y‖ : ℝ) : ℂ) • (1 : M)) := OrderHomClass.mono E hy_le
          _ = ((‖y‖ : ℝ) : ℂ) • (1 : M) := by rw [map_smul, centerTrace_one]
      have hnorm := norm_le_of_nonneg_of_le_smul_one hyn.le (map_nonneg E hy) hE_le
      exact hnorm.trans (by linarith)
  let d := mkPosDecomp x
  let E := centerTrace hτ_tr hfaith hτ_ul
  calc ‖E x‖ = ‖(E d.a₁ - E d.a₂) + Complex.I • (E d.b₁ - E d.b₂)‖ := by
        conv_lhs => rw [d.hx, map_add, map_sub, map_smul, map_sub]
    _ ≤ ‖E d.a₁ - E d.a₂‖ + ‖Complex.I • (E d.b₁ - E d.b₂)‖ := norm_add_le _ _
    _ ≤ (‖E d.a₁‖ + ‖E d.a₂‖) + (‖E d.b₁‖ + ‖E d.b₂‖) := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ (2 * ‖d.a₁‖ + 2 * ‖d.a₂‖) + (2 * ‖d.b₁‖ + 2 * ‖d.b₂‖) := by
        gcongr
        exacts [hnorm_pos d.ha₁, hnorm_pos d.ha₂, hnorm_pos d.hb₁, hnorm_pos d.hb₂]
    _ ≤ 8 * ‖x‖ := by
        have h := d.hnorm
        linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem centerTrace_mul_left_of_isCentral {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {z : M} (hz : IsCentral z) (x : M) :
    centerTrace hτ_tr hfaith hτ_ul (z * x) = z * centerTrace hτ_tr hfaith hτ_ul x := by
  let E := centerTrace hτ_tr hfaith hτ_ul
  have hE_rsmul : ∀ (r : ℝ) (y : M), E (r • y) = r • E y := fun r y ↦ by
    change E ((r : ℂ) • y) = (r : ℂ) • E y
    exact map_smul E (r : ℂ) y
  have hpos_unit : ∀ {a : M}, 0 ≤ a → IsCentral a → a ≤ 1 → E (a * x) = a * E x := by
    intro a ha ha_cent ha1
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (17 * (‖x‖ + 1) / ε)
    have hN_pos : 0 < N := by
      have : 0 < (N : ℝ) := lt_trans (by positivity) hN
      exact_mod_cast this
    have hN_err : (1 / (N : ℝ)) * (16 * ‖x‖) < ε := by
      have h1 : 17 * (‖x‖ + 1) / ε < (N : ℝ) := hN
      rw [div_lt_iff₀ hε] at h1
      rw [one_div, inv_mul_eq_div, div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      nlinarith [norm_nonneg x]
    let s : M := ((1 / N : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 N, spectralProjGt a ha ((k : ℝ) * 1 / N)
    obtain ⟨hlo, hhi⟩ := spectral_sandwich ha one_pos (by simpa using ha1) hN_pos
    have has_diff : 0 ≤ a - s ∧ a - s ≤ ((1 / N : ℝ) : ℂ) • (1 : M) := by
      constructor
      · exact sub_nonneg.mpr hlo
      · have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have h0_not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
        rw [hsplit, Finset.sum_insert h0_not, smul_add] at hhi
        have hp0 : (((1 / N : ℝ) : ℂ) • spectralProjGt a ha ((0 : ℕ) * 1 / N)) ≤
            ((1 / N : ℝ) : ℂ) • (1 : M) :=
          smul_le_smul_of_le (by positivity)
            (isStarProjection_le_one (isStarProjection_spectralProjGt _ _ _))
        exact sub_le_iff_le_add.mpr (hhi.trans (add_le_add_left hp0 s))
    have has_norm : ‖a - s‖ ≤ 1 / (N : ℝ) :=
      norm_le_of_nonneg_of_le_smul_one (by positivity) has_diff.1 has_diff.2
    have hs_eq : E (s * x) = s * E x := by
      dsimp [s]
      rw [smul_mul_assoc, hE_rsmul (1 / (N : ℝ)), Finset.sum_mul, map_sum,
        smul_mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact centerTrace_mul_left_of_isCentralProj hτ_tr hfaith hτ_ul
        (isCentralStarProjection_spectralProjGt ha ha_cent _) x
    rw [dist_eq_norm]
    have hsplit : E (a * x) - a * E x = E ((a - s) * x) - (a - s) * E x := by
      rw [sub_mul, sub_mul, map_sub, hs_eq]; abel
    rw [hsplit]
    calc ‖E ((a - s) * x) - (a - s) * E x‖
        ≤ ‖E ((a - s) * x)‖ + ‖(a - s) * E x‖ := norm_sub_le _ _
      _ ≤ 8 * ‖(a - s) * x‖ + ‖a - s‖ * ‖E x‖ :=
          add_le_add (norm_centerTrace_le_eight_mul hτ_tr hfaith hτ_ul _) (norm_mul_le _ _)
      _ ≤ 8 * (‖a - s‖ * ‖x‖) + ‖a - s‖ * (8 * ‖x‖) := by
          gcongr
          · exact norm_mul_le _ _
          · exact norm_centerTrace_le_eight_mul hτ_tr hfaith hτ_ul x
      _ = ‖a - s‖ * (16 * ‖x‖) := by ring
      _ ≤ (1 / (N : ℝ)) * (16 * ‖x‖) :=
          mul_le_mul_of_nonneg_right has_norm (by positivity)
      _ ≤ ε := hN_err.le
  have hpos : ∀ {a : M}, 0 ≤ a → IsCentral a → E (a * x) = a * E x := fun {a} ha ha_cent ↦ by
    let c : ℝ := ‖a‖ + 1
    have hc : 0 < c := by positivity
    let u : M := ((c⁻¹ : ℝ) : ℂ) • a
    have hu0 : 0 ≤ u := smul_nonneg (coe_nonneg (inv_pos.mpr hc).le) ha
    have hu_cent : IsCentral u := isCentral_smul _ ha_cent
    have hu1 : u ≤ 1 := by
      have h1 : u ≤ ((c⁻¹ : ℝ) : ℂ) • (((‖a‖ : ℝ) : ℂ) • (1 : M)) :=
        smul_le_smul_of_le (inv_pos.mpr hc).le (le_norm_smul_one_of_nonneg ha)
      have h2 : ((c⁻¹ : ℝ) : ℂ) • (((‖a‖ : ℝ) : ℂ) • (1 : M)) ≤ 1 := by
        rw [smul_smul]
        simpa [one_smul] using smul_le_smul_of_nonneg
          (show c⁻¹ * ‖a‖ ≤ 1 by rw [inv_mul_le_iff₀ hc]; linarith) zero_le_one
      exact h1.trans h2
    have hu_eq := hpos_unit hu0 hu_cent hu1
    have ha_eq : a = ((c : ℝ) : ℂ) • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    conv_lhs => rw [ha_eq]
    rw [smul_mul_assoc, map_smul, hu_eq, ← smul_mul_assoc, ← ha_eq]
  let d := mkPosDecomp z
  have hc := d.hcent hz
  conv_lhs => rw [d.hx, add_mul, sub_mul, smul_mul_assoc, sub_mul]
  rw [map_add, map_sub, map_smul, map_sub, hpos d.ha₁ hc.1, hpos d.ha₂ hc.2.1,
    hpos d.hb₁ hc.2.2.1, hpos d.hb₂ hc.2.2.2]
  conv_rhs => rw [d.hx, add_mul, sub_mul, smul_mul_assoc, sub_mul]

theorem centerTrace_mul_right_of_isCentral {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) {z : M} (hz : IsCentral z) :
    centerTrace hτ_tr hfaith hτ_ul (x * z) = centerTrace hτ_tr hfaith hτ_ul x * z := by
  rw [(hz x).symm, centerTrace_mul_left_of_isCentral hτ_tr hfaith hτ_ul hz x,
    (centerTrace_central hτ_tr hfaith hτ_ul x z)]

theorem trace_mul_centerTrace {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {z : M} (hz : IsCentral z) (x : M) :
    τ (z * centerTrace hτ_tr hfaith hτ_ul x) = τ (z * x) := by
  rw [← centerTrace_mul_left_of_isCentral hτ_tr hfaith hτ_ul hz x,
    trace_centerTrace hτ_tr hfaith hτ_ul]

theorem kadison_schwarz_centerTrace {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) :
    star (centerTrace hτ_tr hfaith hτ_ul x) * centerTrace hτ_tr hfaith hτ_ul x ≤
      centerTrace hτ_tr hfaith hτ_ul (star x * x) := by
  let E := centerTrace hτ_tr hfaith hτ_ul
  let c := E x
  have hc_cent : IsCentral c := centerTrace_central hτ_tr hfaith hτ_ul x
  have h0 : 0 ≤ E (star (x - c) * (x - c)) := map_nonneg E (star_mul_self_nonneg (x - c))
  have h1 : E (star (x - c) * (x - c)) =
      E (star x * x) - star c * c := by
    have hmul : star (x - c) * (x - c) =
        star x * x - star x * c - star c * x + star c * c := by
      rw [star_sub]; noncomm_ring
    have hcc : IsCentral (star c * c) := isCentral_mul (isCentral_star hc_cent) hc_cent
    rw [hmul, map_add, map_sub, map_sub,
      centerTrace_mul_right_of_isCentral hτ_tr hfaith hτ_ul (star x) hc_cent,
      centerTrace_mul_left_of_isCentral hτ_tr hfaith hτ_ul (isCentral_star hc_cent) x,
      centerTrace_self_of_isCentral hτ_tr hfaith hτ_ul hcc,
      centerTrace_star hτ_tr hfaith hτ_ul x]
    abel
  rw [h1] at h0
  exact sub_nonneg.mp h0

theorem norm_centerTrace_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (x : M) : ‖centerTrace hτ_tr hfaith hτ_ul x‖ ≤ ‖x‖ := by
  let E := centerTrace hτ_tr hfaith hτ_ul
  have hks := kadison_schwarz_centerTrace hτ_tr hfaith hτ_ul x
  have hstar_le : star x * x ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M) := by
    have h1 := le_norm_smul_one_of_nonneg (star_mul_self_nonneg x)
    rwa [CStarRing.norm_star_mul_self, ← sq] at h1
  have hE_le : star (E x) * E x ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M) := by
    calc star (E x) * E x ≤ E (star x * x) := hks
      _ ≤ E (((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M)) := OrderHomClass.mono E hstar_le
      _ = ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M) := by rw [map_smul, centerTrace_one]
  have hnorm_sq := norm_le_of_nonneg_of_le_smul_one (sq_nonneg ‖x‖)
    (star_mul_self_nonneg (E x)) hE_le
  rw [CStarRing.norm_star_mul_self, ← sq] at hnorm_sq
  nlinarith [norm_nonneg (E x), norm_nonneg x]

theorem centerTrace_proj_eq_zero_iff {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {p : M} (hp : IsStarProjection p) :
    centerTrace hτ_tr hfaith hτ_ul p = 0 ↔ p = 0 := by
  constructor
  · intro h0
    have hτ0 : τ (star p * p) = 0 := by
      rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq,
        ← trace_centerTrace hτ_tr hfaith hτ_ul p, h0, map_zero]
    exact hfaith p hτ0
  · intro h0; simp [h0]

theorem murrayVonNeumannSubequiv_of_centerTrace_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {z e f : M} (hz : StarProjection.IsCentralStarProjection z)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hle : centerTrace hτ_tr hfaith hτ_ul (z * e) ≤ centerTrace hτ_tr hfaith hτ_ul (z * f)) :
    StarProjection.MurrayVonNeumannSubequiv (z * e) (z * f) := by
  refine murrayVonNeumannSubequiv_of_central_trace_le hτ_tr hfaith hz he hf fun w hw hwz ↦ ?_
  have hwz_eq : w * z = w := hwz.mul_eq
  have hwe : w * e = w * (z * e) := by rw [← mul_assoc, hwz_eq]
  have hwf : w * f = w * (z * f) := by rw [← mul_assoc, hwz_eq]
  rw [hwe, hwf, ← trace_central_proj_mul_centerTrace hτ_tr hfaith hτ_ul hw (z * e),
    ← trace_central_proj_mul_centerTrace hτ_tr hfaith hτ_ul hw (z * f)]
  have hdiff_nn : 0 ≤ w * (centerTrace hτ_tr hfaith hτ_ul (z * f) -
      centerTrace hτ_tr hfaith hτ_ul (z * e)) := by
    have hconj : w * (centerTrace hτ_tr hfaith hτ_ul (z * f) -
        centerTrace hτ_tr hfaith hτ_ul (z * e)) =
        star w * (centerTrace hτ_tr hfaith hτ_ul (z * f) -
          centerTrace hτ_tr hfaith hτ_ul (z * e)) * w := by
      rw [hw.isStarProjection.isSelfAdjoint.star_eq, mul_assoc, hw.mul_comm _, ← mul_assoc,
        hw.isStarProjection.isIdempotentElem.eq]
    rw [hconj]
    exact star_left_conjugate_nonneg (sub_nonneg.mpr hle) w
  have hτ_diff := (Complex.le_def.mp (τ.map_nonneg hdiff_nn)).1
  rw [mul_sub, map_sub, Complex.sub_re, Complex.zero_re, sub_nonneg] at hτ_diff
  exact hτ_diff

theorem murrayVonNeumannEquiv_of_centerTrace_eq {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {z e f : M} (hz : StarProjection.IsCentralStarProjection z)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (heq : centerTrace hτ_tr hfaith hτ_ul (z * e) = centerTrace hτ_tr hfaith hτ_ul (z * f)) :
    StarProjection.MurrayVonNeumannEquiv (z * e) (z * f) := by
  refine murrayVonNeumannEquiv_of_central_trace_eq hτ_tr hfaith hz he hf fun w hw hwz ↦ ?_
  have hwz_eq : w * z = w := hwz.mul_eq
  have hwe : w * e = w * (z * e) := by rw [← mul_assoc, hwz_eq]
  have hwf : w * f = w * (z * f) := by rw [← mul_assoc, hwz_eq]
  rw [hwe, hwf, ← trace_central_proj_mul_centerTrace hτ_tr hfaith hτ_ul hw (z * e),
    ← trace_central_proj_mul_centerTrace hτ_tr hfaith hτ_ul hw (z * f), heq]

end CenterTrace

end VonNeumannAlgebra
