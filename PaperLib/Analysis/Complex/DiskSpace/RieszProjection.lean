/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Fourier.Hardy.Basic
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# M. Riesz Projection on $L^p(\mathbb{T}) \to H^p(\mathbb{D})$

Constructs the bounded complex-linear M. Riesz projection `Complex.DiskHardySpace.rieszProjLp`
on `Lp ℂ (ENNReal.ofReal p) unitCircleMeasure` and its holomorphic lift
`Complex.DiskHardySpace.rieszProj` into `DiskHardySpace p` for $1 < p < \infty$.

## Main declarations

- `Complex.DiskHardySpace.rieszProjConst`, `Complex.DiskHardySpace.one_le_rieszProjConst`,
  `Complex.DiskHardySpace.rieszProjConst_pos`: M. Riesz norm constant $c_p \ge 1$.
- `Complex.DiskHardySpace.rieszProjLp`, `Complex.DiskHardySpace.norm_rieszProjLp_le`,
  `Complex.DiskHardySpace.rieszProjLp_fourierLp`, `Complex.DiskHardySpace.fourierCoeff_rieszProjLp`,
  `Complex.DiskHardySpace.rieszProjLp_boundaryLp`: bounded M. Riesz projection on $L^p(\mathbb{T})$
  for $1 < p < \infty$.
- `Complex.DiskHardySpace.boundaryLp_monomial`, `Complex.DiskHardySpace.rieszProj`,
  `Complex.DiskHardySpace.boundaryLp_rieszProj`, `Complex.DiskHardySpace.norm_rieszProj_le`,
  `Complex.DiskHardySpace.rieszProj_boundaryLp`, `Complex.DiskHardySpace.rieszProj_fourierLp`,
  `Complex.DiskHardySpace.taylorCoeffCLM_rieszProj`: holomorphic M. Riesz projection onto
  `DiskHardySpace p`.

## References

* Javad Mashreghi, William Verreault, *Nonlinear expansions in reproducing kernel Hilbert
  spaces*, arXiv:2310.01269 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex.DiskHardySpace

/-! ### Section 1: $L^2$ Hardy Projection and $L^{2k}$ M. Riesz Estimate -/

section RieszL2k

local instance instDiskRieszZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev haarT : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle (T := 1)

private def hardyProj2 : Lp ℂ 2 haarT →L[ℂ] Lp ℂ 2 haarT :=
  TauCeti.hardySubmodule.subtypeL.comp TauCeti.hardySubmodule.orthogonalProjectionOnto

private lemma hardyProj2_apply (f : Lp ℂ 2 haarT) :
    hardyProj2 f = TauCeti.hardySubmodule.starProjection f := by
  rw [hardyProj2, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]

private lemma norm_hardyProj2_le : ‖hardyProj2‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, hardyProj2_apply]
  exact TauCeti.hardySubmodule.norm_starProjection_apply_le f

private lemma adjoint_hardyProj2 : ContinuousLinearMap.adjoint hardyProj2 = hardyProj2 := by
  rw [hardyProj2, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto,
    Submodule.adjoint_subtypeL]

private lemma fourierCoeff_hardyProj2 (f : Lp ℂ 2 haarT) (n : ℤ) :
    AddCircle.fourierCoeff (hardyProj2 f : AddCircle (1 : ℝ) → ℂ) n =
      if 0 ≤ n then AddCircle.fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n else 0 := by
  rw [hardyProj2_apply]
  exact TauCeti.fourierCoeff_hardySubmodule_starProjection f n

private lemma integral_fourier_ne_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ t : AddCircle (1 : ℝ), (AddCircle.fourier (T := 1) m t : ℂ) ∂haarT = 0 := by
  have hc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-m)
  rw [Pi.single_eq_of_ne (neg_ne_zero.mpr hm)] at hc
  simpa [AddCircle.fourierCoeff] using hc

private def posTrigSubmodule : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
  Submodule.span ℂ {AddCircle.fourier (T := 1) m | (m : ℤ) (_ : 0 < m)}

private lemma posTrigSubmodule_mul {g h : C(AddCircle (1 : ℝ), ℂ)}
    (hg : g ∈ posTrigSubmodule) (hh : h ∈ posTrigSubmodule) :
    g * h ∈ posTrigSubmodule := by
  induction hg using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    induction hh using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨n, hn, rfl⟩ := hy
      refine Submodule.subset_span ⟨m + n, add_pos hm hn, ?_⟩
      ext t; simp
    | zero => simp
    | add _ _ _ _ ha hb => simpa [mul_add] using Submodule.add_mem _ ha hb
    | smul c _ _ ha => simpa [mul_smul_comm] using Submodule.smul_mem _ c ha
  | zero => simp
  | add _ _ _ _ ha hb => simpa [add_mul] using Submodule.add_mem _ ha hb
  | smul c _ _ ha => simpa [smul_mul_assoc] using Submodule.smul_mem _ c ha

private lemma posTrigSubmodule_pow {g : C(AddCircle (1 : ℝ), ℂ)} (hg : g ∈ posTrigSubmodule)
    {n : ℕ} (hn : 1 ≤ n) : g ^ n ∈ posTrigSubmodule := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨k, rfl⟩
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [pow_succ]; exact posTrigSubmodule_mul (ih (by omega)) hg

private lemma integral_of_mem_posTrigSubmodule {g : C(AddCircle (1 : ℝ), ℂ)}
    (hg : g ∈ posTrigSubmodule) : ∫ t : AddCircle (1 : ℝ), g t ∂haarT = 0 := by
  induction hg using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact integral_fourier_ne_zero hm.ne'
  | zero => simp
  | add a b _ _ ha hb =>
    have ia : Integrable a haarT :=
      a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ib : Integrable b haarT :=
      b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa [_root_.add_apply] using (integral_add ia ib).trans (by rw [ha, hb, add_zero])
  | smul c a _ ha =>
    simpa [_root_.smul_apply, smul_eq_mul] using
      (integral_const_mul c (a : AddCircle (1 : ℝ) → ℂ)).trans (by rw [ha, mul_zero])

private lemma young_two_mul_le (k m : ℕ) (hk : 1 ≤ k) (hm : m < k) (hm0 : 0 < m)
    (S : ℝ) (hS : 1 ≤ S) (u v : ℝ) :
    u ^ (2 * (k - m)) * v ^ (2 * m) ≤
      (2 * S) ^ (m : ℝ) * u ^ (2 * k) + (2 * S)⁻¹ * v ^ (2 * k) := by
  have hS2 : (1 : ℝ) ≤ 2 * S := by linarith
  have h2S_pos : (0 : ℝ) < 2 * S := by linarith
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkm0 : ((k - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set w₁ : ℝ := ((k - m : ℕ) : ℝ) / k
  set w₂ : ℝ := (m : ℝ) / k
  have hw1 : 0 ≤ w₁ := by positivity
  have hw2 : 0 ≤ w₂ := by positivity
  have hw : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    rw [← add_div, Nat.cast_sub hm.le, sub_add_cancel, div_self hk0]
  set CA : ℝ := (2 * S) ^ ((m : ℝ) / ((k - m : ℕ) : ℝ))
  have hCA_pos : 0 < CA := Real.rpow_pos_of_pos h2S_pos _
  set A : ℝ := CA * |u| ^ (2 * k)
  set B : ℝ := (2 * S)⁻¹ * |v| ^ (2 * k)
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (mul_nonneg hCA_pos.le (pow_nonneg (abs_nonneg u) (2 * k)))
    (mul_nonneg (inv_nonneg.mpr h2S_pos.le) (pow_nonneg (abs_nonneg v) (2 * k))) hw
  have hAw1 : A ^ w₁ = (2 * S) ^ ((m : ℝ) / k) * |u| ^ (2 * (k - m)) := by
    dsimp [A, CA, w₁]
    rw [Real.mul_rpow hCA_pos.le (pow_nonneg (abs_nonneg u) (2 * k)), ← Real.rpow_mul h2S_pos.le,
      show ((m : ℝ) / ((k - m : ℕ) : ℝ)) * (((k - m : ℕ) : ℝ) / (k : ℝ)) = (m : ℝ) / k by
        field_simp [hkm0, hk0],
      ← Real.rpow_natCast |u| (2 * k), ← Real.rpow_mul (abs_nonneg u),
      ← Real.rpow_natCast |u| (2 * (k - m))]
    congr 2; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hk0]
  have hBw2 : B ^ w₂ = (2 * S) ^ (-(m : ℝ) / k) * |v| ^ (2 * m) := by
    dsimp [B, w₂]
    rw [Real.mul_rpow (inv_nonneg.mpr h2S_pos.le) (pow_nonneg (abs_nonneg v) (2 * k)),
      ← Real.rpow_neg_one (2 * S), ← Real.rpow_mul h2S_pos.le,
      show (-1 : ℝ) * ((m : ℝ) / k) = -(m : ℝ) / k by ring,
      ← Real.rpow_natCast |v| (2 * k), ← Real.rpow_mul (abs_nonneg v),
      ← Real.rpow_natCast |v| (2 * m)]
    congr 2; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hk0]
  have hprod : A ^ w₁ * B ^ w₂ = u ^ (2 * (k - m)) * v ^ (2 * m) := by
    rw [hAw1, hBw2]
    have hpow_u : |u| ^ (2 * (k - m)) = u ^ (2 * (k - m)) := by rw [pow_mul, pow_mul, sq_abs]
    have hpow_v : |v| ^ (2 * m) = v ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
    rw [hpow_u, hpow_v, mul_mul_mul_comm, ← Real.rpow_add h2S_pos,
      show (m : ℝ) / k + -(m : ℝ) / k = 0 by ring, Real.rpow_zero, one_mul]
  have hw1_le : w₁ ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le k m)) (Nat.cast_nonneg k)
  have hw2_le : w₂ ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hm.le) (Nat.cast_nonneg k)
  have hCA_le : CA ≤ (2 * S) ^ (m : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hS2 ?_
    exact div_le_self (Nat.cast_nonneg m) (by exact_mod_cast (by omega : 1 ≤ k - m))
  have hpow_uk : |u| ^ (2 * k) = u ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  have hpow_vk : |v| ^ (2 * k) = v ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  have h1 : w₁ * A ≤ (2 * S) ^ (m : ℝ) * u ^ (2 * k) := by
    dsimp [A]; rw [hpow_uk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hw1_le hCA_le hCA_pos.le zero_le_one).trans_eq (one_mul _))
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k)
  have h2 : w₂ * B ≤ (2 * S)⁻¹ * v ^ (2 * k) := by
    dsimp [B]; rw [hpow_vk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hw2_le (inv_nonneg.mpr h2S_pos.le)).trans_eq (one_mul _))
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg v) k)
  exact hprod.symm.trans_le (hgm.trans (add_le_add h1 h2))

private lemma re_pow_two_mul_expand (k : ℕ) (g : C(AddCircle (1 : ℝ), ℂ))
    (t : AddCircle (1 : ℝ)) :
    ((g ^ (2 * k)) t).re =
      (-1 : ℝ) ^ k * (g t).im ^ (2 * k) + ∑ m ∈ Finset.range k,
        (-1 : ℝ) ^ m * ((2 * k).choose (2 * m) : ℝ) *
          (g t).re ^ (2 * (k - m)) * (g t).im ^ (2 * m) := by
  set u : ℝ := (g t).re
  set v : ℝ := (g t).im
  have hexp : ((g ^ (2 * k)) t).re =
      ∑ j ∈ Finset.range (2 * k + 1),
        (((2 * k).choose j : ℝ) * u ^ (2 * k - j) * v ^ j) * (Complex.I ^ j).re := by
    have hgt : g t = (v : ℂ) * Complex.I + (u : ℂ) := by
      simp [u, v, add_comm, Complex.re_add_im]
    change ((g t) ^ (2 * k)).re = _
    rw [hgt, add_pow, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, show ((v : ℂ) ^ j * Complex.I ^ j * (u : ℂ) ^ (2 * k - j) *
        ((2 * k).choose j : ℂ)) =
        ((((2 * k).choose j : ℝ) * u ^ (2 * k - j) * v ^ j : ℝ) : ℂ) * Complex.I ^ j by
      push_cast; ring, Complex.re_ofReal_mul]
  rw [hexp]
  have hIodd : ∀ m : ℕ, (Complex.I ^ (2 * m + 1)).re = 0 := fun m ↦ by
    rw [pow_add, pow_mul, Complex.I_sq, pow_one, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have hIeven : ∀ m : ℕ, (Complex.I ^ (2 * m)).re = (-1 : ℝ) ^ m := fun m ↦ by
    rw [pow_mul, Complex.I_sq, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsplit : ∑ m ∈ Finset.range (k + 1),
        (((2 * k).choose (2 * m) : ℝ) * u ^ (2 * k - 2 * m) * v ^ (2 * m)) *
          (Complex.I ^ (2 * m)).re =
      ∑ j ∈ Finset.range (2 * k + 1),
        (((2 * k).choose j : ℝ) * u ^ (2 * k - j) * v ^ j) * (Complex.I ^ j).re := by
    rw [← Finset.sum_image
      (f := fun j ↦ (((2 * k).choose j : ℝ) * u ^ (2 * k - j) * v ^ j) * (Complex.I ^ j).re)
      (g := fun m ↦ 2 * m) (fun x₁ _ x₂ _ h ↦ by dsimp only at h; omega)]
    refine Finset.sum_subset (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨m, hm, hmeq⟩
      have hm' : m < k + 1 := Finset.mem_range.mp hm
      rw [← hmeq]
      exact Finset.mem_range.mpr (by omega)) ?_
    intro j hj hnot
    have hj_odd : j % 2 = 1 := by
      by_contra he
      exact hnot (Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hj; omega), by omega⟩)
    obtain ⟨m, rfl⟩ := Nat.odd_iff.mpr hj_odd
    rw [hIodd m, mul_zero]
  rw [← hsplit, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, one_mul, hIeven k, add_comm, mul_comm (v ^ (2 * k))]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < k := Finset.mem_range.mp hm
  rw [hIeven m, show 2 * k - 2 * m = 2 * (k - m) by omega]
  ring

private lemma real_im_pow_two_mul_le (k : ℕ) (hk : 1 ≤ k) {g : C(AddCircle (1 : ℝ), ℂ)}
    (hg : g ∈ posTrigSubmodule) :
    let u : AddCircle (1 : ℝ) → ℝ := fun t ↦ (g t).re
    let v : AddCircle (1 : ℝ) → ℝ := fun t ↦ (g t).im
    let S : ℝ := (∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ)) + 1
    let C : ℝ := 2 * ∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ) * (2 * S) ^ (m : ℝ)
    ∫ t, (v t) ^ (2 * k) ∂haarT ≤ C * ∫ t, (u t) ^ (2 * k) ∂haarT := by
  intro u v S C
  have hS_ge : 1 ≤ S := by
    dsimp [S]
    have hnn : (0 : ℝ) ≤ ∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ) :=
      Finset.sum_nonneg fun m _ ↦ Nat.cast_nonneg _
    linarith
  have hS_pos : 0 < S := by linarith
  have hcont_u : Continuous u := Complex.continuous_re.comp g.continuous
  have hcont_v : Continuous v := Complex.continuous_im.comp g.continuous
  have hint_v : Integrable (fun t ↦ (v t) ^ (2 * k)) haarT :=
    (hcont_v.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_u : Integrable (fun t ↦ (u t) ^ (2 * k)) haarT :=
    (hcont_u.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ m ∈ Finset.range k,
      Integrable (fun t ↦ (-1 : ℝ) ^ m * ((2 * k).choose (2 * m) : ℝ) *
        (u t) ^ (2 * (k - m)) * (v t) ^ (2 * m)) haarT := fun m _ ↦
    ((((hcont_u.pow _).const_mul _).mul (hcont_v.pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hint0 : ∫ t : AddCircle (1 : ℝ), ((g ^ (2 * k)) t).re ∂haarT = 0 := by
    have hint : Integrable (fun t : AddCircle (1 : ℝ) ↦ (g ^ (2 * k)) t) haarT :=
      (g ^ (2 * k)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show (fun t : AddCircle (1 : ℝ) ↦ ((g ^ (2 * k)) t).re) =
        fun t ↦ Complex.reCLM ((g ^ (2 * k)) t) from rfl,
      Complex.reCLM.integral_comp_comm hint,
      integral_of_mem_posTrigSubmodule (posTrigSubmodule_pow hg (by omega)), map_zero]
  have hsum_zero : (-1 : ℝ) ^ k * ∫ t, (v t) ^ (2 * k) ∂haarT +
      ∑ m ∈ Finset.range k, ∫ t, (-1 : ℝ) ^ m * ((2 * k).choose (2 * m) : ℝ) *
        (u t) ^ (2 * (k - m)) * (v t) ^ (2 * m) ∂haarT = 0 := by
    have hcongr : ∫ t, ((g ^ (2 * k)) t).re ∂haarT =
        ∫ t, ((-1 : ℝ) ^ k * (v t) ^ (2 * k) + ∑ m ∈ Finset.range k,
          (-1 : ℝ) ^ m * ((2 * k).choose (2 * m) : ℝ) * (u t) ^ (2 * (k - m)) *
            (v t) ^ (2 * m)) ∂haarT :=
      integral_congr_ae (Eventually.of_forall (re_pow_two_mul_expand k g))
    have hsplit_int : ∫ t, ((-1 : ℝ) ^ k * (v t) ^ (2 * k) + ∑ m ∈ Finset.range k,
        (-1 : ℝ) ^ m * ((2 * k).choose (2 * m) : ℝ) * (u t) ^ (2 * (k - m)) *
          (v t) ^ (2 * m)) ∂haarT =
        (-1 : ℝ) ^ k * ∫ t, (v t) ^ (2 * k) ∂haarT +
          ∑ m ∈ Finset.range k, ∫ t, (-1 : ℝ) ^ m * ((2 * k).choose (2 * m) : ℝ) *
            (u t) ^ (2 * (k - m)) * (v t) ^ (2 * m) ∂haarT := by
      have hi1 : Integrable (fun t ↦ (-1 : ℝ) ^ k * (v t) ^ (2 * k)) haarT := hint_v.const_mul _
      have hi2 : Integrable (fun t ↦ ∑ m ∈ Finset.range k, (-1 : ℝ) ^ m *
          ((2 * k).choose (2 * m) : ℝ) * (u t) ^ (2 * (k - m)) * (v t) ^ (2 * m)) haarT :=
        integrable_finsetSum _ hint_term
      rw [integral_add hi1 hi2, integral_const_mul, integral_finsetSum _ hint_term]
    linarith [hint0, hcongr, hsplit_int]
  have hv_le_sum : ∫ t, (v t) ^ (2 * k) ∂haarT ≤
      ∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ) *
        ∫ t, (u t) ^ (2 * (k - m)) * (v t) ^ (2 * m) ∂haarT := by
    have hneg_eq : ∫ t, (v t) ^ (2 * k) ∂haarT =
        -((-1 : ℝ) ^ k) * ∑ m ∈ Finset.range k, ∫ t, (-1 : ℝ) ^ m * ((2 * k).choose (2 * m) : ℝ) *
          (u t) ^ (2 * (k - m)) * (v t) ^ (2 * m) ∂haarT := by
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have h1 := eq_neg_of_add_eq_zero_left hsum_zero
      calc ∫ t, (v t) ^ (2 * k) ∂haarT
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ∫ t, (v t) ^ (2 * k) ∂haarT := by rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ∫ t, (v t) ^ (2 * k) ∂haarT) := mul_assoc _ _ _
        _ = _ := by rw [h1]; ring
    rw [hneg_eq]
    refine (Real.le_norm_self _).trans ?_
    rw [norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono ((hint_term m hm).norm)
      (((hcont_u.pow _).mul (hcont_v.pow _)).const_mul _ |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun t ↦ ?_)
    have hnn_u : 0 ≤ u t ^ (2 * (k - m)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hnn_v : 0 ≤ v t ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hnn_u, abs_of_nonneg hnn_v,
      mul_assoc]
  have hyoung : ∀ m ∈ Finset.range k, ∫ t, (u t) ^ (2 * (k - m)) * (v t) ^ (2 * m) ∂haarT ≤
      (2 * S) ^ (m : ℝ) * ∫ t, (u t) ^ (2 * k) ∂haarT +
        (2 * S)⁻¹ * ∫ t, (v t) ^ (2 * k) ∂haarT := fun m hm ↦ by
    have hm_lt : m < k := Finset.mem_range.mp hm
    have hint_m : Integrable (fun t ↦ (u t) ^ (2 * (k - m)) * (v t) ^ (2 * m)) haarT :=
      ((hcont_u.pow _).mul (hcont_v.pow _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun t ↦ (2 * S) ^ (m : ℝ) * (u t) ^ (2 * k) +
        (2 * S)⁻¹ * (v t) ^ (2 * k)) haarT :=
      (hint_u.const_mul _).add (hint_v.const_mul _)
    refine (integral_mono hint_m hint_rhs fun t ↦ ?_).trans_eq
      (by rw [integral_add (hint_u.const_mul _) (hint_v.const_mul _),
            integral_const_mul, integral_const_mul])
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.sub_zero, mul_zero, pow_zero, mul_one, CharP.cast_eq_zero, Real.rpow_zero,
        one_mul, le_add_iff_nonneg_right]
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
    · exact young_two_mul_le k m hk hm_lt (Nat.pos_of_ne_zero hm0) S hS_ge (u t) (v t)
  have hcomb : ∫ t, (v t) ^ (2 * k) ∂haarT ≤
      (∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ) * (2 * S) ^ (m : ℝ)) *
        ∫ t, (u t) ^ (2 * k) ∂haarT +
      ((∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ)) * (2 * S)⁻¹) *
        ∫ t, (v t) ^ (2 * k) ∂haarT := by
    refine (hv_le_sum.trans (Finset.sum_le_sum fun m hm ↦
      mul_le_mul_of_nonneg_left (hyoung m hm) (Nat.cast_nonneg _))).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  have hint_v_nn : 0 ≤ ∫ t, (v t) ^ (2 * k) ∂haarT :=
    integral_nonneg fun t ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hcoeff_lt : (∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ)) * (2 * S)⁻¹ ≤ 1 / 2 := by
    have hsum_le_S : ∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ) ≤ S := by
      dsimp [S]; linarith
    calc (∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ)) * (2 * S)⁻¹
        ≤ S * (2 * S)⁻¹ := mul_le_mul_of_nonneg_right hsum_le_S (by positivity)
      _ = 1 / 2 := by field_simp [hS_pos.ne']
  have hhalf : (1 / 2 : ℝ) * ∫ t, (v t) ^ (2 * k) ∂haarT ≤
      (∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ) * (2 * S) ^ (m : ℝ)) *
        ∫ t, (u t) ^ (2 * k) ∂haarT := by
    nlinarith [mul_le_mul_of_nonneg_right hcoeff_lt hint_v_nn]
  dsimp only [C]; linarith

private noncomputable def rieszConstRealPart (k : ℕ) : ℝ :=
  let S : ℝ := (∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ)) + 1
  2 * ∑ m ∈ Finset.range k, ((2 * k).choose (2 * m) : ℝ) * (2 * S) ^ (m : ℝ)

private lemma rieszConstRealPart_nonneg (k : ℕ) : 0 ≤ rieszConstRealPart k := by
  dsimp [rieszConstRealPart]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun m _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _))

private noncomputable def rieszProjConst2k (k : ℕ) : ℝ≥0 :=
  ⟨2 * (2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))), by
    have h1 := rieszConstRealPart_nonneg k; positivity⟩

private lemma two_le_rieszProjConst2k (k : ℕ) : (2 : ℝ) ≤ rieszProjConst2k k := by
  have h2 := Real.rpow_nonneg (rieszConstRealPart_nonneg k) (1 / (2 * (k : ℝ)))
  change (2 : ℝ) ≤ 2 * (2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ))))
  linarith

private lemma hardyProj2_fourierLp (m : ℤ) :
    hardyProj2 (AddCircle.fourierLp (T := 1) 2 m) = if 0 ≤ m then AddCircle.fourierLp (T :=
        1) 2 m else 0 := by
  apply (AddCircle.fourierBasis (T := 1)).repr.injective
  ext n
  rw [AddCircle.fourierBasis_repr, fourierCoeff_hardyProj2, TauCeti.fourierCoeff_fourierLp]
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, AddCircle.fourierBasis_repr,
      TauCeti.fourierCoeff_fourierLp]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, map_zero, FunLike.coe_zero, Pi.zero_apply]
    split_ifs <;> first | rfl | omega

private lemma norm_toLp_pow_two_mul (k : ℕ) (hk : 1 ≤ k) (h : C(AddCircle (1 : ℝ), ℂ))
    [Fact ((1 : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞))] :
    let q : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
    ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ h‖ ^ (2 * k) = ∫ t, ‖h t‖ ^ (2 * k) ∂haarT := by
  intro q
  have hq0 : q ≠ 0 := by dsimp [q]; exact_mod_cast (by omega : 2 * k ≠ 0)
  have hqtop : q ≠ ∞ := by dsimp [q]; exact ENNReal.natCast_ne_top _
  have hqreal : q.toReal = (2 * k : ℕ) := ENNReal.toReal_natCast _
  have hk_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hint : Integrable (fun t ↦ ‖h t‖ ^ (2 * k)) haarT :=
    (h.continuous.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_nn : 0 ≤ ∫ t, ‖h t‖ ^ (2 * k) ∂haarT :=
    integral_nonneg fun t ↦ pow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℂ) haarT h),
    eLpNorm_eq_eLpNorm' hq0 hqtop h.continuous.aestronglyMeasurable, eLpNorm', hqreal]
  have hlint : (∫⁻ t, ‖h t‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂haarT) =
      ENNReal.ofReal (∫ t, ‖h t‖ ^ (2 * k) ∂haarT) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun t ↦ ?_
    rw [← ofReal_norm, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _) (2 * k)]
  rw [hlint, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hint_nn, ← Real.rpow_natCast,
    ← Real.rpow_mul hint_nn, one_div_mul_cancel hk_pos.ne', Real.rpow_one]

private lemma norm_toLp_two_mul_le_of_le (k : ℕ) (hk : 1 ≤ k)
    (g h : C(AddCircle (1 : ℝ), ℂ)) (hle : ∀ t, ‖g t‖ ≤ ‖h t‖)
    [Fact ((1 : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞))] :
    let q : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
    ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ g‖ ≤
      ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ h‖ := by
  intro q
  have hpow : ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ g‖ ^ (2 * k) ≤
      ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ h‖ ^ (2 * k) := by
    rw [norm_toLp_pow_two_mul k hk g, norm_toLp_pow_two_mul k hk h]
    exact integral_mono
      ((g.continuous.norm.pow _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((h.continuous.norm.pow _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (hle t) _
  exact le_of_pow_le_pow_left₀ (by omega) (norm_nonneg _) hpow

private lemma trigPoly_real_pos_decomp (s : Finset ℤ) (c : ℤ → ℂ)
    (hf_real : ∀ θ, (∑ m ∈ s, c m • AddCircle.fourier (T := 1) m θ).im = 0) :
    let f : C(AddCircle (1 : ℝ), ℂ) := ∑ m ∈ s, c m • AddCircle.fourier (T := 1) m
    let f_pos : C(AddCircle (1 : ℝ), ℂ) :=
      ∑ m ∈ s.filter (0 ≤ ·), c m • AddCircle.fourier (T := 1) m
    ∃ (a0 : ℂ) (G : C(AddCircle (1 : ℝ), ℂ)),
      a0 = ∫ θ : AddCircle (1 : ℝ), f θ ∂haarT ∧
      G ∈ posTrigSubmodule ∧
      (∀ θ : AddCircle (1 : ℝ), ((G θ).re : ℂ) = f θ - a0) ∧
      f_pos = a0 • (1 : C(AddCircle (1 : ℝ), ℂ)) + (1 / 2 : ℂ) • G := by
  intro f f_pos
  let a : ℤ → ℂ := fun m ↦ AddCircle.fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) m
  have ha : ∀ m : ℤ, a m = if m ∈ s then c m else 0 := fun m ↦ by
    have hcoe : (f : AddCircle (1 : ℝ) → ℂ) =
        ∑ j ∈ s, c j • (AddCircle.fourier (T := 1) j : AddCircle (1 : ℝ) → ℂ) := by
      ext θ; simp [f]
    have hint : ∀ j ∈ s, Integrable
        (c j • (AddCircle.fourier (T := 1) j : AddCircle (1 : ℝ) → ℂ)) haarT := fun j _ ↦
      ((AddCircle.fourier (T := 1) j).continuous.const_smul (c j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp [a]
    rw [hcoe, AddCircle.fourierCoeff_sum s _ hint, Finset.sum_apply]
    simp [AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_fourier, Pi.single_apply]
  have ha_star : ∀ m : ℤ, star (a m) = a (-m) := fun m ↦ by
    dsimp [a]
    rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_conj]
    congr 1; funext θ
    have hfθ : star (f θ) = f θ := by
      have hre : (f θ).im = 0 := by simpa [f, FunLike.coe_sum] using hf_real θ
      exact Complex.conj_eq_iff_im.mpr hre
    rw [smul_eq_mul, smul_eq_mul, starRingEnd_apply, star_mul, hfθ,
      show star (AddCircle.fourier (T := 1) (-m) θ : ℂ) = AddCircle.fourier (T := 1) m θ by
        rw [← neg_neg m, AddCircle.fourier_neg, neg_neg, Complex.star_def, Complex.conj_conj],
      neg_neg, mul_comm]
  let N : ℕ := s.sup Int.natAbs
  have ha_mem_Icc : ∀ m ∈ s, m ∈ Finset.Icc (-(N : ℤ)) N := fun m hm ↦ by
    have hle : m.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hm
    rw [Finset.mem_Icc]; constructor <;> omega
  have hc_eq : ∀ m ∈ s, c m = a m := fun m hm ↦ by rw [ha m]; simp [hm]
  have hf_eq_Icc' : f = ∑ m ∈ Finset.Icc (-(N : ℤ)) N, a m • AddCircle.fourier (T := 1) m := by
    ext θ
    simp only [f, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [hc_eq m hm]]
    exact Finset.sum_subset ha_mem_Icc fun m _ hms ↦ by rw [ha m]; simp [hms]
  have hfpos_eq : f_pos = ∑ m ∈ Finset.Icc (0 : ℤ) N, a m • AddCircle.fourier (T := 1) m := by
    ext θ
    simp only [f_pos, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsub : s.filter (fun m : ℤ ↦ 0 ≤ m) ⊆ Finset.Icc (0 : ℤ) N := fun m hm ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hm).2,
        (Finset.mem_Icc.mp (ha_mem_Icc m (Finset.mem_filter.mp hm).1)).2⟩
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [hc_eq m (Finset.mem_filter.mp hm).1]]
    exact Finset.sum_subset hsub fun m hm hnot ↦ by
      have hm0 := (Finset.mem_Icc.mp hm).1
      have hms : m ∉ s := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hs, hm0⟩)
      rw [ha m]; simp [hms]
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ∑ m ∈ Finset.Icc (1 : ℤ) N, (2 * a m) • AddCircle.fourier (T := 1) m
  have hG_mem : G ∈ posTrigSubmodule :=
    Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨m, (Finset.mem_Icc.mp hm).1, rfl⟩)
  have hG_re : ∀ θ : AddCircle (1 : ℝ), ((G θ).re : ℂ) = f θ - a 0 := fun θ ↦ by
    have hconjG : star (G θ) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (-1), (2 * a m) * AddCircle.fourier (T := 1) m θ := by
      dsimp [G]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      refine Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun n hn ↦ ⟨-n, ?_, by ring⟩) (fun m _ ↦ ?_)
      · rw [Finset.mem_Icc] at hm ⊢; omega
      · rw [Finset.mem_Icc] at hn ⊢; omega
      · simp only [map_ofNat]
        change (2 : ℂ) * star (a m) * (starRingEnd ℂ) (AddCircle.fourier (T := 1) m θ) = _
        rw [ha_star m]; congr 1; exact (AddCircle.fourier_neg (T := 1) (n := m) (x := θ)).symm
    have hsplit_Icc : ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (2 * a m) * AddCircle.fourier (T := 1) m θ =
        ((∑ m ∈ Finset.Icc (-(N : ℤ)) (-1), (2 * a m) * AddCircle.fourier (T := 1) m θ) +
          (2 * a 0) * AddCircle.fourier (T := 1) 0 θ) +
          (∑ m ∈ Finset.Icc (1 : ℤ) N, (2 * a m) * AddCircle.fourier (T := 1) m θ) := by
      have hd1 : Disjoint (Finset.Icc (-(N : ℤ)) (-1)) {0} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
      have hd2 : Disjoint (Finset.Icc (-(N : ℤ)) (-1) ∪ {0}) (Finset.Icc (1 : ℤ) N) := by
        rw [Finset.disjoint_left]; intro x hx hy
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx hy; omega
      have hunion : Finset.Icc (-(N : ℤ)) N =
          (Finset.Icc (-(N : ℤ)) (-1) ∪ {0}) ∪ Finset.Icc (1 : ℤ) N := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hsum_eq : G θ + star (G θ) = 2 * f θ - 2 * a 0 := by
      rw [hconjG, add_comm (G θ)]
      have hG_eval : G θ = ∑ m ∈ Finset.Icc (1 : ℤ) N, (2 * a m) * AddCircle.fourier (T :=
          1) m θ := by
        dsimp [G]; simp [smul_eq_mul]
      have hf_eval : 2 * f θ =
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (2 * a m) * AddCircle.fourier (T := 1) m θ := by
        rw [hf_eq_Icc']
        simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [← hG_eval] at hsplit_Icc
      have h0_eval : (2 * a 0) * AddCircle.fourier (T := 1) 0 θ = 2 * a 0 := by simp
      rw [← hf_eval, h0_eval] at hsplit_Icc
      linear_combination -hsplit_Icc
    have hadd_conj : G θ + star (G θ) = (2 : ℂ) * ((G θ).re : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [hadd_conj] at hsum_eq
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hsum_eq)
  have hfpos_decomp : f_pos = a 0 • (1 : C(AddCircle (1 : ℝ), ℂ)) + (1 / 2 : ℂ) • G := by
    ext θ
    have hsplit0 : Finset.Icc (0 : ℤ) N = insert 0 (Finset.Icc (1 : ℤ) N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0not : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) N := by rw [Finset.mem_Icc]; omega
    rw [hfpos_eq]
    simp only [_root_.add_apply, _root_.smul_apply, one_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, hsplit0,
      Finset.sum_insert h0not, AddCircle.fourier_zero, mul_one,
      show G θ = ∑ m ∈ Finset.Icc (1 : ℤ) N, (2 * a m) * AddCircle.fourier (T := 1) m θ by
        dsimp [G]; simp [smul_eq_mul]]
    rw [Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
  refine ⟨a 0, G, ?_, hG_mem, hG_re, hfpos_decomp⟩
  dsimp [a]; simp [AddCircle.fourierCoeff]

private lemma norm_hardyProj2_trigPoly_real (k : ℕ) (hk : 1 ≤ k) (s : Finset ℤ)
    (c : ℤ → ℂ) (hf_real : ∀ θ, (∑ m ∈ s, c m • AddCircle.fourier (T := 1) m θ).im = 0)
    [Fact ((1 : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞))] :
    let q : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
    let f : C(AddCircle (1 : ℝ), ℂ) := ∑ m ∈ s, c m • AddCircle.fourier (T := 1) m
    let f_pos : C(AddCircle (1 : ℝ), ℂ) :=
      ∑ m ∈ s.filter (0 ≤ ·), c m • AddCircle.fourier (T := 1) m
    ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ f_pos‖ ≤
      (2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) *
        ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ f‖ := by
  intro q f f_pos
  obtain ⟨a0, G, ha0_int, hG_mem, hG_re, hfpos_decomp⟩ :=
    trigPoly_real_pos_decomp s c hf_real
  let ιq := ContinuousMap.toLp (E := ℂ) q haarT ℂ
  let Gre : C(AddCircle (1 : ℝ), ℂ) := ⟨fun θ ↦ ((G θ).re : ℂ),
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp G.continuous)⟩
  let Gim : C(AddCircle (1 : ℝ), ℂ) := ⟨fun θ ↦ ((G θ).im : ℂ),
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp G.continuous)⟩
  have hGre_eq : Gre = f - a0 • (1 : C(AddCircle (1 : ℝ), ℂ)) := by
    ext θ
    dsimp only [Gre]
    simp only [ContinuousMap.coe_mk, _root_.sub_apply, _root_.smul_apply,
      one_apply, smul_eq_mul, mul_one]
    exact hG_re θ
  have ha0_le : ‖a0‖ ≤ ‖ιq f‖ := by
    have h1le : (1 : ℝ≥0∞) ≤ q := Fact.out
    have hint1 : ‖a0‖ ≤ ∫ θ : AddCircle (1 : ℝ), ‖f θ‖ ∂haarT := by
      rw [ha0_int]; exact norm_integral_le_integral_norm _
    have hl1 : ∫ θ : AddCircle (1 : ℝ), ‖f θ‖ ∂haarT =
        ‖ContinuousMap.toLp (E := ℂ) 1 haarT ℂ f‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) haarT f),
        eLpNorm_one_eq_lintegral_eNorm f.continuous.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hl1_le : ‖ContinuousMap.toLp (E := ℂ) 1 haarT ℂ f‖ ≤ ‖ιq f‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp (ιq f)).eLpNorm_ne_top ?_
      rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) haarT f),
        eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℂ) haarT f)]
      have he := eLpNorm_le_eLpNorm_of_exponent_le (μ := haarT) h1le
        (f := (f : AddCircle (1 : ℝ) → ℂ))
      simpa [MeasureTheory.probReal_univ] using he
    exact hint1.trans (hl1.symm ▸ hl1_le)
  have h1norm : ‖ιq (1 : C(AddCircle (1 : ℝ), ℂ))‖ ≤ 1 := by
    have hpow : ‖ιq (1 : C(AddCircle (1 : ℝ), ℂ))‖ ^ (2 * k) ≤ 1 ^ (2 * k) := by
      rw [norm_toLp_pow_two_mul k hk]; simp [MeasureTheory.probReal_univ]
    exact le_of_pow_le_pow_left₀ (by omega) zero_le_one hpow
  have hGre_norm : ‖ιq Gre‖ ≤ 2 * ‖ιq f‖ := by
    rw [hGre_eq, map_sub, map_smul]
    calc ‖ιq f - a0 • ιq 1‖ ≤ ‖ιq f‖ + ‖a0 • ιq 1‖ := norm_sub_le _ _
      _ ≤ ‖ιq f‖ + ‖a0‖ * ‖ιq 1‖ := by rw [norm_smul]
      _ ≤ ‖ιq f‖ + ‖ιq f‖ * 1 := by gcongr
      _ = 2 * ‖ιq f‖ := by ring
  have hC_nn : 0 ≤ rieszConstRealPart k := rieszConstRealPart_nonneg k
  have hGim_norm : ‖ιq Gim‖ ≤ (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ))) * ‖ιq Gre‖ := by
    have hk2_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hreal_le : ∫ t, (G t).im ^ (2 * k) ∂haarT ≤
        rieszConstRealPart k * ∫ t, (G t).re ^ (2 * k) ∂haarT :=
      real_im_pow_two_mul_le k hk hG_mem
    have hpow_le : ‖ιq Gim‖ ^ (2 * k) ≤
        ((rieszConstRealPart k) ^ (1 / (2 * (k : ℝ))) * ‖ιq Gre‖) ^ (2 * k) := by
      rw [mul_pow, norm_toLp_pow_two_mul k hk Gim, norm_toLp_pow_two_mul k hk Gre]
      have hCpow : ((rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) ^ (2 * k) =
          rieszConstRealPart k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC_nn, Nat.cast_mul, Nat.cast_ofNat,
          one_div_mul_cancel hk2_pos.ne', Real.rpow_one]
      rw [hCpow]
      have him_eq : (∫ t, ‖Gim t‖ ^ (2 * k) ∂haarT) = ∫ t, (G t).im ^ (2 * k) ∂haarT := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        change ‖((G t).im : ℂ)‖ ^ (2 * k) = _
        rw [Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
      have hre_eq : (∫ t, ‖Gre t‖ ^ (2 * k) ∂haarT) = ∫ t, (G t).re ^ (2 * k) ∂haarT := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        change ‖((G t).re : ℂ)‖ ^ (2 * k) = _
        rw [Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
      rwa [him_eq, hre_eq]
    have hrhs_nn : 0 ≤ (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ))) * ‖ιq Gre‖ := by
      positivity
    exact le_of_pow_le_pow_left₀ (by omega) hrhs_nn hpow_le
  have hG_norm : ‖ιq G‖ ≤ (1 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * (2 * ‖ιq f‖) := by
    have hG_split : G = Gre + Complex.I • Gim := by
      ext t; change G t = ((G t).re : ℂ) + Complex.I * ((G t).im : ℂ)
      rw [mul_comm Complex.I]; exact (Complex.re_add_im (G t)).symm
    calc ‖ιq G‖ = ‖ιq Gre + Complex.I • ιq Gim‖ := by rw [hG_split, map_add, map_smul]
      _ ≤ ‖ιq Gre‖ + ‖Complex.I • ιq Gim‖ := norm_add_le _ _
      _ = ‖ιq Gre‖ + ‖ιq Gim‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ ‖ιq Gre‖ + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ))) * ‖ιq Gre‖ :=
          add_le_add le_rfl hGim_norm
      _ = (1 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * ‖ιq Gre‖ := by ring
      _ ≤ (1 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * (2 * ‖ιq f‖) :=
          mul_le_mul_of_nonneg_left hGre_norm (by positivity)
  calc ‖ιq f_pos‖ = ‖a0 • ιq 1 + (1 / 2 : ℂ) • ιq G‖ := by
        dsimp only [f_pos]; rw [hfpos_decomp, map_add, map_smul, map_smul]
    _ ≤ ‖a0 • ιq 1‖ + ‖(1 / 2 : ℂ) • ιq G‖ := norm_add_le _ _
    _ = ‖a0‖ * ‖ιq 1‖ + (1 / 2 : ℝ) * ‖ιq G‖ := by
        rw [norm_smul, norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    _ ≤ ‖ιq f‖ * 1 + (1 / 2 : ℝ) *
          ((1 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * (2 * ‖ιq f‖)) := by gcongr
    _ = (2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * ‖ιq f‖ := by ring

private lemma norm_hardyProj2_trigPoly (k : ℕ) (hk : 1 ≤ k) (s : Finset ℤ) (c : ℤ → ℂ)
    [Fact ((1 : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞))] :
    let q : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
    let f : C(AddCircle (1 : ℝ), ℂ) := ∑ m ∈ s, c m • AddCircle.fourier (T := 1) m
    let f_pos : C(AddCircle (1 : ℝ), ℂ) :=
      ∑ m ∈ s.filter (0 ≤ ·), c m • AddCircle.fourier (T := 1) m
    ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ f_pos‖ ≤
      (rieszProjConst2k k : ℝ) * ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ f‖ := by
  intro q f f_pos
  let t : Finset ℤ := s ∪ s.image (-·)
  let c' : ℤ → ℂ := fun m ↦ if m ∈ s then c m else 0
  let c_re : ℤ → ℂ := fun m ↦ (1 / 2 : ℂ) * (c' m + star (c' (-m)))
  let c_im : ℤ → ℂ := fun m ↦ -(Complex.I / 2) * (c' m - star (c' (-m)))
  let f_re : C(AddCircle (1 : ℝ), ℂ) := ∑ m ∈ t, c_re m • AddCircle.fourier (T := 1) m
  let f_im : C(AddCircle (1 : ℝ), ℂ) := ∑ m ∈ t, c_im m • AddCircle.fourier (T := 1) m
  let f_re_pos : C(AddCircle (1 : ℝ), ℂ) :=
    ∑ m ∈ t.filter (0 ≤ ·), c_re m • AddCircle.fourier (T := 1) m
  let f_im_pos : C(AddCircle (1 : ℝ), ℂ) :=
    ∑ m ∈ t.filter (0 ≤ ·), c_im m • AddCircle.fourier (T := 1) m
  have hc' : ∀ m ∈ s, c m = c' m := fun m hm ↦ by dsimp [c']; simp [hm]
  have ht_neg : ∀ m ∈ t, -m ∈ t := fun m hm ↦ by
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, h1, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨k, hk, hkm⟩
      rw [← hkm, neg_neg]; exact Finset.mem_union_left _ hk
  have ht_f : ∀ θ, f θ = ∑ m ∈ t, c' m * AddCircle.fourier (T := 1) m θ := fun θ ↦ by
    dsimp [f]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [hc' m hm]]
    exact Finset.sum_subset Finset.subset_union_left fun m _ hms ↦ by simp [c', hms]
  have hstar_f : ∀ θ, star (f θ) = ∑ m ∈ t, star (c' (-m)) * AddCircle.fourier (T := 1) m θ :=
      fun θ ↦ by
    rw [ht_f θ, star_sum]
    refine Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ ht_neg m hm) (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨-n, ht_neg n hn, neg_neg n⟩) fun m _ ↦ ?_
    rw [star_mul, neg_neg, show star (AddCircle.fourier (T :=
        1) m θ : ℂ) = AddCircle.fourier (T := 1) (-m) θ from
      (AddCircle.fourier_neg (T := 1) (n := m) (x := θ)).symm, mul_comm]
  have hfre_eval : ∀ θ, f_re θ = ((f θ).re : ℂ) := fun θ ↦ by
    dsimp [f_re, c_re]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    calc ∑ m ∈ t, (1 / 2 : ℂ) * (c' m + star (c' (-m))) * AddCircle.fourier (T := 1) m θ
        = (1 / 2 : ℂ) * ((∑ m ∈ t, c' m * AddCircle.fourier (T := 1) m θ) +
            ∑ m ∈ t, star (c' (-m)) * AddCircle.fourier (T := 1) m θ) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (1 / 2 : ℂ) * (f θ + star (f θ)) := by rw [← ht_f θ, ← hstar_f θ]
      _ = ((f θ).re : ℂ) := by apply Complex.ext <;> simp; ring
  have hfim_eval : ∀ θ, f_im θ = ((f θ).im : ℂ) := fun θ ↦ by
    dsimp [f_im, c_im]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    calc ∑ m ∈ t, -(Complex.I / 2) * (c' m - star (c' (-m))) * AddCircle.fourier (T := 1) m θ
        = -(Complex.I / 2) * ((∑ m ∈ t, c' m * AddCircle.fourier (T := 1) m θ) -
            ∑ m ∈ t, star (c' (-m)) * AddCircle.fourier (T := 1) m θ) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = -(Complex.I / 2) * (f θ - star (f θ)) := by rw [← ht_f θ, ← hstar_f θ]
      _ = ((f θ).im : ℂ) := by apply Complex.ext <;> simp; ring
  have hre_real : ∀ θ, (∑ m ∈ t, c_re m • AddCircle.fourier (T := 1) m θ).im = 0 := fun θ ↦ by
    have hev : (∑ m ∈ t, c_re m • AddCircle.fourier (T := 1) m θ) = f_re θ := by simp [f_re]
    rw [hev, hfre_eval θ, Complex.ofReal_im]
  have him_real : ∀ θ, (∑ m ∈ t, c_im m • AddCircle.fourier (T := 1) m θ).im = 0 := fun θ ↦ by
    have hev : (∑ m ∈ t, c_im m • AddCircle.fourier (T := 1) m θ) = f_im θ := by simp [f_im]
    rw [hev, hfim_eval θ, Complex.ofReal_im]
  have hfpos_eq : f_pos = f_re_pos + Complex.I • f_im_pos := by
    ext θ
    have hsplit_pos : f_pos θ =
        ∑ m ∈ t.filter (fun m : ℤ ↦ 0 ≤ m), c' m * AddCircle.fourier (T := 1) m θ := by
      dsimp [f_pos]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_congr rfl fun m hm ↦ by rw [hc' m (Finset.mem_filter.mp hm).1]]
      exact Finset.sum_subset
        (Finset.filter_subset_filter (fun m : ℤ ↦ 0 ≤ m) Finset.subset_union_left)
        fun m hm hnot ↦ by
          have hm0 := (Finset.mem_filter.mp hm).2
          have hms : m ∉ s := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hs, hm0⟩)
          simp [c', hms]
    rw [hsplit_pos]
    simp only [f_re_pos, f_im_pos, _root_.add_apply, _root_.smul_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, AddCircle.fourier_apply]
    have hcoeff : ∀ m : ℤ, (1 / 2 : ℂ) * (c' m + star (c' (-m))) +
        Complex.I * (-(Complex.I / 2) * (c' m - star (c' (-m)))) = c' m := fun m ↦ by
      linear_combination -(Complex.I_sq) * ((c' m - star (c' (-m))) / 2)
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc c' m * ((m • θ).toCircle : ℂ)
        = (c_re m + Complex.I * c_im m) * ((m • θ).toCircle : ℂ) := by
            dsimp only [c_re, c_im]; rw [hcoeff m]
      _ = _ := by ring
  let ιq := ContinuousMap.toLp (E := ℂ) q haarT ℂ
  have h1 := norm_hardyProj2_trigPoly_real k hk t c_re hre_real
  have h2 := norm_hardyProj2_trigPoly_real k hk t c_im him_real
  have hre_le : ‖ιq f_re‖ ≤ ‖ιq f‖ := norm_toLp_two_mul_le_of_le k hk f_re f fun θ ↦ by
    rw [hfre_eval θ, Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  have him_le : ‖ιq f_im‖ ≤ ‖ιq f‖ := norm_toLp_two_mul_le_of_le k hk f_im f fun θ ↦ by
    rw [hfim_eval θ, Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_im_le_norm _
  change ‖ιq f_pos‖ ≤ (rieszProjConst2k k : ℝ) * ‖ιq f‖
  calc ‖ιq f_pos‖ = ‖ιq f_re_pos + Complex.I • ιq f_im_pos‖ := by rw [hfpos_eq, map_add, map_smul]
    _ ≤ ‖ιq f_re_pos‖ + ‖Complex.I • ιq f_im_pos‖ := norm_add_le _ _
    _ = ‖ιq f_re_pos‖ + ‖ιq f_im_pos‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ (2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * ‖ιq f_re‖ +
          (2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * ‖ιq f_im‖ := add_le_add h1 h2
    _ ≤ (2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * ‖ιq f‖ +
          (2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * ‖ιq f‖ := by
        have hc_nn : 0 ≤ 2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ))) :=
          by linarith [Real.rpow_nonneg (rieszConstRealPart_nonneg k) (1 / (2 * (k : ℝ)))]
        exact add_le_add (mul_le_mul_of_nonneg_left hre_le hc_nn)
          (mul_le_mul_of_nonneg_left him_le hc_nn)
    _ = (rieszProjConst2k k : ℝ) * ‖ιq f‖ := by
        change _ = 2 * (2 + (rieszConstRealPart k) ^ (1 / (2 * (k : ℝ)))) * ‖ιq f‖; ring

private lemma tendsto_toLp_two_of_tendsto_toLp_q (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : (2 : ℝ≥0∞) ≤ q)
    (u : ℕ → C(AddCircle (1 : ℝ), ℂ)) (gq : Lp ℂ q haarT) (g2 : Lp ℂ 2 haarT)
    (htend : Tendsto (fun n ↦ ContinuousMap.toLp (E := ℂ) q haarT ℂ (u n)) atTop (𝓝 gq))
    (hae : (g2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarT] gq) :
    Tendsto (fun n ↦ ContinuousMap.toLp (E := ℂ) 2 haarT ℂ (u n)) atTop (𝓝 g2) := by
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hdiff2 : ((ContinuousMap.toLp (E := ℂ) 2 haarT ℂ (u n) - g2 : Lp ℂ 2 haarT) :
      AddCircle (1 : ℝ) → ℂ) =ᵐ[haarT]
      ((ContinuousMap.toLp (E := ℂ) q haarT ℂ (u n) - gq : Lp ℂ q haarT) :
        AddCircle (1 : ℝ) → ℂ) := by
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp (E := ℂ) 2 haarT ℂ (u n)) g2,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarT (u n), hae,
      Lp.coeFn_sub (ContinuousMap.toLp (E := ℂ) q haarT ℂ (u n)) gq,
      ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℂ) haarT (u n)] with θ h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, h5]
  have hmono : (eLpNorm ((ContinuousMap.toLp (E := ℂ) q haarT ℂ (u n) - gq : Lp ℂ q haarT) :
      AddCircle (1 : ℝ) → ℂ) 2 haarT).toReal ≤
      dist (ContinuousMap.toLp (E := ℂ) q haarT ℂ (u n)) gq := by
    rw [dist_eq_norm, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top ?_
    simpa [MeasureTheory.probReal_univ] using
      eLpNorm_le_eLpNorm_of_exponent_le (μ := haarT) hq
        (f := ((ContinuousMap.toLp (E := ℂ) q haarT ℂ (u n) - gq : Lp ℂ q haarT) :
          AddCircle (1 : ℝ) → ℂ))
  rw [eLpNorm_congr_ae hdiff2]
  exact hmono.trans_lt (hN n hn)

private lemma eLpNorm_hardyProj2_le_two_mul_k (k : ℕ) (hk : 1 ≤ k) (f : Lp ℂ 2 haarT)
    (hf : MemLp (f : AddCircle (1 : ℝ) → ℂ) ((2 * k : ℕ) : ℝ≥0∞) haarT) :
    eLpNorm (hardyProj2 f : AddCircle (1 : ℝ) → ℂ) ((2 * k : ℕ) : ℝ≥0∞) haarT ≤
      (rieszProjConst2k k : ℝ≥0∞) *
        eLpNorm (f : AddCircle (1 : ℝ) → ℂ) ((2 * k : ℕ) : ℝ≥0∞) haarT := by
  let q : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
  have : Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ 2 * k)⟩
  have h2q : (2 : ℝ≥0∞) ≤ q := by
    change ((2 : ℕ) : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞)
    exact_mod_cast (by omega : 2 ≤ 2 * k)
  have hqtop : q ≠ ∞ := ENNReal.natCast_ne_top _
  have hdense := AddCircle.span_fourierLp_closure_eq_top (T := 1) (p := q) hqtop
  let fq : Lp ℂ q haarT := hf.toLp f
  have hfq_mem : fq ∈ closure (Submodule.span ℂ (Set.range (AddCircle.fourierLp (T := 1) q)) :
      Set (Lp ℂ q haarT)) := by
    rw [← Submodule.topologicalClosure_coe, hdense]; trivial
  have hseq : ∀ n : ℕ, ∃ p ∈ Submodule.span ℂ (Set.range (AddCircle.fourierLp (T := 1) q)),
      dist p fq < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.mp hfq_mem (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨b, hb, dist_comm fq b ▸ hdb⟩
  choose p hp_mem hp_dist using hseq
  have hrep : ∀ n : ℕ, ∃ (s : Finset ℤ) (c : ℤ → ℂ),
      p n = ∑ m ∈ s, c m • AddCircle.fourierLp (T := 1) q m := fun n ↦ by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hp_mem n)
    exact ⟨c.support, c, hc.symm⟩
  choose s c hc_eq using hrep
  let gC : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun n ↦ ∑ m ∈ s n, c n m • AddCircle.fourier (T := 1) m
  let gPosC : ℕ → C(AddCircle (1 : ℝ), ℂ) :=
    fun n ↦ ∑ m ∈ (s n).filter (0 ≤ ·), c n m • AddCircle.fourier (T := 1) m
  have hp_eq : ∀ n : ℕ, p n = ContinuousMap.toLp (E := ℂ) q haarT ℂ (gC n) := fun n ↦ by
    rw [hc_eq n]; simp [gC, map_sum, map_smul]
  have hproj_eq : ∀ n : ℕ, hardyProj2 (ContinuousMap.toLp (E := ℂ) 2 haarT ℂ (gC n)) =
      ContinuousMap.toLp (E := ℂ) 2 haarT ℂ (gPosC n) := fun n ↦ by
    dsimp [gC, gPosC]
    simp only [map_sum, map_smul]
    change ∑ m ∈ s n, c n m • hardyProj2 (AddCircle.fourierLp (T := 1) 2 m) =
      ∑ m ∈ (s n).filter (0 ≤ ·), c n m • AddCircle.fourierLp (T := 1) 2 m
    simp_rw [hardyProj2_fourierLp, smul_ite, smul_zero, ← Finset.sum_filter]
  have hp_tend : Tendsto p atTop (𝓝 fq) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hp_dist n).trans (lt_of_le_of_lt ?_ hN)⟩
    gcongr
  have hp_cauchy : CauchySeq p := hp_tend.cauchySeq
  have hpos_bound : ∀ m n : ℕ,
      ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ (gPosC m) -
        ContinuousMap.toLp (E := ℂ) q haarT ℂ (gPosC n)‖ ≤
        (rieszProjConst2k k : ℝ) * ‖p m - p n‖ := fun m n ↦ by
    let u : Finset ℤ := s m ∪ s n
    let d : ℤ → ℂ := fun j ↦ (if j ∈ s m then c m j else 0) - (if j ∈ s n then c n j else 0)
    have hsub : ∀ (a b : Finset ℤ), a ⊆ b → ∀ f0 : ℤ → ℂ,
        ∑ j ∈ a, f0 j = ∑ j ∈ b, if j ∈ a then f0 j else 0 := fun a b hab f0 ↦ by
      rw [← Finset.sum_filter]; congr 1; ext j
      simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hab h, h⟩, fun h ↦ h.2⟩
    have hdiff_C : gC m - gC n = ∑ j ∈ u, d j • AddCircle.fourier (T := 1) j := by
      ext θ
      simp only [_root_.sub_apply, gC, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, d, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [hsub (s m) u Finset.subset_union_left]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      · rw [hsub (s n) u Finset.subset_union_right]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have hdiff_pos : gPosC m - gPosC n = ∑ j ∈ u.filter (0 ≤ ·), d j • AddCircle.fourier (T :=
        1) j := by
      ext θ
      simp only [_root_.sub_apply, gPosC, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, d, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [hsub ((s m).filter (fun j : ℤ ↦ 0 ≤ j)) (u.filter (fun j : ℤ ↦ 0 ≤ j))
          (Finset.filter_subset_filter (fun j : ℤ ↦ 0 ≤ j) Finset.subset_union_left)]
        refine Finset.sum_congr rfl fun j hj ↦ by
          have hj0 := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_filter, hj0, and_true]; split_ifs <;> simp
      · rw [hsub ((s n).filter (fun j : ℤ ↦ 0 ≤ j)) (u.filter (fun j : ℤ ↦ 0 ≤ j))
          (Finset.filter_subset_filter (fun j : ℤ ↦ 0 ≤ j) Finset.subset_union_right)]
        refine Finset.sum_congr rfl fun j hj ↦ by
          have hj0 := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_filter, hj0, and_true]; split_ifs <;> simp
    rw [hp_eq m, hp_eq n, ← map_sub, ← map_sub, hdiff_C, hdiff_pos]
    exact norm_hardyProj2_trigPoly k hk u d
  have hpos_cauchy : CauchySeq (fun n ↦ ContinuousMap.toLp (E := ℂ) q haarT ℂ (gPosC n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hCpos : (0 : ℝ) < rieszProjConst2k k := by linarith [two_le_rieszProjConst2k k]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hp_cauchy (ε / rieszProjConst2k k) (div_pos hε hCpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ (gPosC m) -
            ContinuousMap.toLp (E := ℂ) q haarT ℂ (gPosC n)‖
        ≤ (rieszProjConst2k k : ℝ) * ‖p m - p n‖ := hpos_bound m n
      _ < (rieszProjConst2k k : ℝ) * (ε / rieszProjConst2k k) := by
          gcongr; simpa [dist_eq_norm] using hN m hm n hn
      _ = ε := mul_div_cancel₀ _ hCpos.ne'
  obtain ⟨gq, hgq_tend⟩ := cauchySeq_tendsto_of_complete hpos_cauchy
  have hgq_norm : ‖gq‖ ≤ (rieszProjConst2k k : ℝ) * ‖fq‖ := by
    have hpt : ∀ n : ℕ,
        ‖ContinuousMap.toLp (E := ℂ) q haarT ℂ (gPosC n)‖ ≤
          (rieszProjConst2k k : ℝ) * ‖p n‖ := fun n ↦ by
      rw [hp_eq n]; exact norm_hardyProj2_trigPoly k hk (s n) (c n)
    exact le_of_tendsto_of_tendsto' hgq_tend.norm
      (tendsto_const_nhds.mul hp_tend.norm) hpt
  have hgq_mem2 : MemLp (gq : AddCircle (1 : ℝ) → ℂ) 2 haarT :=
    (Lp.memLp gq).mono_exponent h2q
  have hf_eq2 : Tendsto (fun n ↦ ContinuousMap.toLp (E := ℂ) 2 haarT ℂ (gC n)) atTop (𝓝 f) :=
    tendsto_toLp_two_of_tendsto_toLp_q q h2q gC fq f
      (hp_tend.congr fun n ↦ hp_eq n) hf.coeFn_toLp.symm
  have hproj_tend1 : Tendsto (fun n ↦ ContinuousMap.toLp (E := ℂ) 2 haarT ℂ (gPosC n)) atTop
      (𝓝 (hardyProj2 f)) := by
    simp_rw [← hproj_eq]
    exact (hardyProj2.continuous.tendsto f).comp hf_eq2
  have hproj_tend2 : Tendsto (fun n ↦ ContinuousMap.toLp (E := ℂ) 2 haarT ℂ (gPosC n)) atTop
      (𝓝 (hgq_mem2.toLp gq)) :=
    tendsto_toLp_two_of_tendsto_toLp_q q h2q gPosC gq (hgq_mem2.toLp gq) hgq_tend
      hgq_mem2.coeFn_toLp
  have heq_l2 : hardyProj2 f = hgq_mem2.toLp gq := tendsto_nhds_unique hproj_tend1 hproj_tend2
  have hae_gq : (hardyProj2 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarT] gq :=
    (Filter.EventuallyEq.of_eq
      (congrArg (fun x : Lp ℂ 2 haarT ↦ (x : AddCircle (1 : ℝ) → ℂ)) heq_l2)).trans
      hgq_mem2.coeFn_toLp
  rw [show ((2 * k : ℕ) : ℝ≥0∞) = q from rfl, eLpNorm_congr_ae hae_gq, ← Lp.eNorm_def]
  have hnorm_ofReal : ENNReal.ofReal ‖gq‖ ≤
      ENNReal.ofReal ((rieszProjConst2k k : ℝ) * ‖fq‖) :=
    ENNReal.ofReal_le_ofReal hgq_norm
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ofReal_norm, ofReal_norm,
    ENNReal.ofReal_coe_nnreal] at hnorm_ofReal
  have hfq_norm : ‖fq‖ₑ = eLpNorm (f : AddCircle (1 : ℝ) → ℂ) q haarT :=
    (Lp.eNorm_def fq).trans (eLpNorm_congr_ae hf.coeFn_toLp)
  exact hnorm_ofReal.trans_eq (by rw [hfq_norm])

end RieszL2k

/-! ### Section 2: Interpolation from $L^{2k}$ to $L^p$ ($1 < p < \infty$) -/

section RieszInterp

local instance instDiskRieszInterpZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The M. Riesz projection norm constant $c_p \ge 1$ on $L^p(\mathbb{T})$ for $1 < p < \infty$
(taking the junk value `0` when `p ≤ 1`). -/
noncomputable def rieszProjConst (p : ℝ) : ℝ≥0 :=
  if p ≤ 1 then 0
  else if p = 2 then 1
  else if p < 2 then rieszProjConst2k (Nat.floor ((p / (p - 1)) / 2) + 1)
  else rieszProjConst2k (Nat.floor (p / 2) + 1)

/-- Positivity bound `1 ≤ rieszProjConst p` for `1 < p`. -/
theorem one_le_rieszProjConst {p : ℝ} (hp : 1 < p) : (1 : ℝ) ≤ rieszProjConst p := by
  dsimp [rieszProjConst]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp)]
  split_ifs
  · exact le_rfl
  · exact one_le_two.trans (two_le_rieszProjConst2k _)
  · exact one_le_two.trans (two_le_rieszProjConst2k _)

/-- Strict positivity `0 < rieszProjConst p` for `1 < p`. -/
theorem rieszProjConst_pos {p : ℝ} (hp : 1 < p) : 0 < rieszProjConst p := by
  exact_mod_cast (zero_lt_one.trans_le (one_le_rieszProjConst hp))

private lemma simpleFunc_memLp_haar (s : SimpleFunc (AddCircle (1 : ℝ)) ℂ) (q : ℝ≥0∞) :
    MemLp (s : AddCircle (1 : ℝ) → ℂ) q haarT := by
  obtain ⟨C, hC⟩ := SimpleFunc.exists_forall_norm_le s
  exact MemLp.of_bound s.measurable.aestronglyMeasurable C (Eventually.of_forall hC)

private lemma eLpNorm_hardyProj2_le_of_two_lt {p : ℝ} (hp : 2 < p) (f : Lp ℂ 2 haarT) :
    eLpNorm (hardyProj2 f : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) haarT ≤
      (rieszProjConst p : ℝ≥0∞) *
        eLpNorm (f : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) haarT := by
  let k : ℕ := Nat.floor (p / 2) + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk2 : 2 ≤ k := Nat.succ_le_succ (Nat.floor_pos.mpr (by linarith))
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have h2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hpk : p < ((2 * k : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (p / 2)
    dsimp [k]; push_cast; linarith
  have hk_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith
  have hp_pos : 0 < p := by linarith
  have hconst_eq : rieszProjConst p = rieszProjConst2k k := by
    dsimp [rieszProjConst]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
      ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp.le)]
  rw [hconst_eq]
  let q₀ : ℝ≥0∞ := 2
  let q₁ : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0_pos : (0 : ℝ) < 1 / 2 - 1 / ((2 * k : ℕ) : ℝ) := by
    have h2k : (2 : ℝ) < ((2 * k : ℕ) : ℝ) := hp.trans hpk
    rw [sub_pos]; exact one_div_lt_one_div_of_lt zero_lt_two h2k
  let θ : ℝ := (1 / 2 - 1 / p) / (1 / 2 - 1 / ((2 * k : ℕ) : ℝ))
  have hθ_pos : 0 < θ :=
    div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hp)) hq0_pos
  have hθ_lt : θ < 1 := by
    dsimp [θ]; rw [div_lt_one hq0_pos]
    have hlt := one_div_lt_one_div_of_lt hp_pos hpk
    linarith
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ_pos, hθ_lt⟩
  have hinv_eq : (1 - θ) * (1 / 2 : ℝ) + θ * (1 / ((2 * k : ℕ) : ℝ)) = 1 / p := by
    dsimp [θ]
    have hden : (1 / 2 - 1 / ((2 * k : ℕ) : ℝ)) ≠ 0 := hq0_pos.ne'
    push_cast at hk_pos hden ⊢
    field_simp [hden, hk_pos.ne', hp_pos.ne', hk1]; ring
  have hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ := by
    dsimp [q, q₀, q₁]
    rw [← ENNReal.ofReal_inv_of_pos hp_pos,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
      show (((2 * k : ℕ) : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / ((2 * k : ℕ) : ℝ)) by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hk_pos, one_div],
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ_lt.le),
      ← ENNReal.ofReal_mul hθ_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ_lt.le) (by norm_num))
        (mul_nonneg hθ_pos.le (by positivity)),
      hinv_eq, one_div]
  let U : SimpleFunc (AddCircle (1 : ℝ)) ℂ →ₗ[ℂ] (AddCircle (1 : ℝ) →ₘ[haarT] ℂ) :=
    { toFun := fun s ↦ (hardyProj2 ((simpleFunc_memLp_haar s 2).toLp s) :
        AddCircle (1 : ℝ) →ₘ[haarT] ℂ)
      map_add' := fun s₁ s₂ ↦ by
        have hsum : (simpleFunc_memLp_haar (s₁ + s₂) 2).toLp (s₁ + s₂) =
            (simpleFunc_memLp_haar s₁ 2).toLp s₁ + (simpleFunc_memLp_haar s₂ 2).toLp s₂ := by
          rw [← MemLp.toLp_add]; exact Lp.ext (Eventually.of_forall fun _ ↦ rfl)
        rw [hsum, map_add]; rfl
      map_smul' := fun c s ↦ by
        have hsmul : (simpleFunc_memLp_haar (c • s) 2).toLp (c • s) =
            c • (simpleFunc_memLp_haar s 2).toLp s := by
          rw [← MemLp.toLp_const_smul]; exact Lp.ext (Eventually.of_forall fun _ ↦ rfl)
        rw [hsmul, map_smul]; rfl }
  have h0 : ∀ s : SimpleFunc (AddCircle (1 : ℝ)) ℂ,
      eLpNorm (U s) q₀ haarT ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm s q₀ haarT := fun s ↦ by
    have hle := ContinuousLinearMap.eLpNorm_apply_le_of_norm_le hardyProj2 (M := 1)
      norm_hardyProj2_le ((simpleFunc_memLp_haar s 2).toLp s)
    simpa [U, q₀, eLpNorm_congr_ae (simpleFunc_memLp_haar s 2).coeFn_toLp] using hle
  have h1 : ∀ s : SimpleFunc (AddCircle (1 : ℝ)) ℂ,
      eLpNorm (U s) q₁ haarT ≤ (rieszProjConst2k k : ℝ≥0∞) * eLpNorm s q₁ haarT := fun s ↦ by
    have hq1 := eLpNorm_hardyProj2_le_two_mul_k k hk
      ((simpleFunc_memLp_haar s 2).toLp s)
      ((simpleFunc_memLp_haar s q₁).ae_eq (simpleFunc_memLp_haar s 2).coeFn_toLp.symm)
    simpa [U, q₁, eLpNorm_congr_ae (simpleFunc_memLp_haar s 2).coeFn_toLp] using hq1
  have hM_le : ((1 : ℝ≥0) ^ (1 - θ) * (rieszProjConst2k k) ^ θ : ℝ≥0) ≤ rieszProjConst2k k := by
    rw [NNReal.one_rpow, one_mul]
    exact_mod_cast Real.rpow_le_self_of_one_le (one_le_two.trans (two_le_rieszProjConst2k k))
      hθ_lt.le
  have h1q1 : (1 : ℝ≥0∞) ≤ q₁ := by dsimp only [q₁]; exact_mod_cast (by omega : 1 ≤ 2 * k)
  have hsimple : ∀ (s : SimpleFunc (AddCircle (1 : ℝ)) ℂ)
      (hs : MemLp (s : AddCircle (1 : ℝ) → ℂ) 2 haarT),
      eLpNorm (hardyProj2 (hs.toLp s) : AddCircle (1 : ℝ) → ℂ) q haarT ≤
        (rieszProjConst2k k : ℝ≥0∞) * eLpNorm s q haarT := fun s _ ↦ by
    have hinterp := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U)
      (q₀ := q₀) (q₁ := q₁) (q := q) (by norm_num [q₀])
      h1q1 hθ hq_eq hq_eq ENNReal.ofReal_ne_top h0 h1 s
    exact hinterp.trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr hM_le) (by positivity))
  exact hardyProj2.continuous.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top hsimple f

private lemma eLpNorm_hardyProj2_le (p : ℝ) (hp : 1 < p) (f : Lp ℂ 2 haarT) :
    eLpNorm (hardyProj2 f : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) haarT ≤
      (rieszProjConst p : ℝ≥0∞) *
        eLpNorm (f : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) haarT := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · let q : ℝ := p / (p - 1)
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hq_gt : 2 < q := by dsimp [q]; rw [lt_div_iff₀ hp1]; linarith
    have hconst_eq : rieszProjConst p = rieszProjConst q := by
      dsimp [rieszProjConst]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp),
        ite_eq_right_iff.mpr fun h ↦ absurd h hp2.ne,
        ite_eq_left_iff.mpr fun h ↦ absurd hp2 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
        ite_eq_right_iff.mpr fun h ↦ absurd h hq_gt.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hq_gt.le)]
    have hconj_real : Real.HolderConjugate p q := by
      rw [Real.holderConjugate_iff]
      exact ⟨hp, by dsimp [q]; field_simp [hp1.ne']; ring⟩
    have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
      ENNReal.HolderConjugate.of_toReal (by
        simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using hconj_real)
    have hq_adj : ∀ g : Lp ℂ 2 haarT,
        eLpNorm (ContinuousLinearMap.adjoint hardyProj2 g : AddCircle (1 : ℝ) → ℂ)
          (ENNReal.ofReal q) haarT ≤
        (rieszProjConst p : ℝ≥0∞) *
          eLpNorm (g : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal q) haarT := fun g ↦ by
      rw [adjoint_hardyProj2, hconst_eq]
      exact eLpNorm_hardyProj2_le_of_two_lt hq_gt g
    exact ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le hardyProj2 hq_adj f
  · have hconst_eq : rieszProjConst 2 = 1 := by simp [rieszProjConst]
    rw [hconst_eq]
    simpa [ENNReal.ofReal_ofNat] using
      ContinuousLinearMap.eLpNorm_apply_le_of_norm_le hardyProj2 (M := 1) norm_hardyProj2_le f
  · exact eLpNorm_hardyProj2_le_of_two_lt hp2 f

private def rieszProjLpHaar (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    Lp ℂ (ENNReal.ofReal p) haarT →L[ℂ] Lp ℂ (ENNReal.ofReal p) haarT :=
  LinearMap.strongTypeExtension hardyProj2.toLinearMap (rieszProjConst p)
    fun f _ ↦ eLpNorm_hardyProj2_le p hp f

private lemma norm_rieszProjLpHaar_le (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    ‖rieszProjLpHaar p hp‖ ≤ rieszProjConst p :=
  LinearMap.norm_strongTypeExtension_le hardyProj2.toLinearMap (rieszProjConst p)
    fun f _ ↦ eLpNorm_hardyProj2_le p hp f

private lemma rieszProjLpHaar_fourierLp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (m : ℤ) :
    rieszProjLpHaar p hp (AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m) =
      if 0 ≤ m then AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m else 0 := by
  have hmem : MemLp (AddCircle.fourierLp (T :=
      1) 2 m : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) haarT :=
    (Lp.memLp (AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m)).ae_eq
      ((AddCircle.coeFn_fourierLp (T :=
          1) (ENNReal.ofReal p) m).trans (AddCircle.coeFn_fourierLp (T := 1) 2 m).symm)
  have hto : hmem.toLp (AddCircle.fourierLp (T := 1) 2 m) = AddCircle.fourierLp (T :=
      1) (ENNReal.ofReal p) m :=
    Lp.ext (hmem.coeFn_toLp.trans ((AddCircle.coeFn_fourierLp (T := 1) 2 m).trans
      (AddCircle.coeFn_fourierLp (T := 1) (ENNReal.ofReal p) m).symm))
  have hae := LinearMap.strongTypeExtension_apply_of_memLp
    hardyProj2.toLinearMap (rieszProjConst p)
    (fun g _ ↦ eLpNorm_hardyProj2_le p hp g) ENNReal.ofReal_ne_top
    (AddCircle.fourierLp (T := 1) 2 m) hmem
  rw [hto] at hae
  apply Lp.ext
  refine hae.trans ?_
  change (hardyProj2 (AddCircle.fourierLp (T := 1) 2 m) : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarT] _
  rw [hardyProj2_fourierLp m]
  split_ifs with hm
  · exact (AddCircle.coeFn_fourierLp (T := 1) 2 m).trans
      (AddCircle.coeFn_fourierLp (T := 1) (ENNReal.ofReal p) m).symm
  · rfl

/-- The bounded complex-linear M. Riesz projection $P_+ : L^p(\mathbb{T}) \to L^p(\mathbb{T})$
for $1 < p < \infty$, projecting onto nonnegative Fourier modes. -/
noncomputable def rieszProjLp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    Lp ℂ (ENNReal.ofReal p) unitCircleMeasure →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
  rieszProjLpHaar p hp

/-- Operator-norm bound `‖rieszProjLp p hp‖ ≤ rieszProjConst p` for `1 < p`. -/
theorem norm_rieszProjLp_le (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    ‖rieszProjLp p hp‖ ≤ rieszProjConst p :=
  norm_rieszProjLpHaar_le p hp

/-- Action of `rieszProjLp p hp` on the Fourier monomials
`fourierLp (T := 1) (ENNReal.ofReal p) m`. -/
@[simp]
theorem rieszProjLp_fourierLp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (m : ℤ) :
    rieszProjLp p hp (AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m) =
      if 0 ≤ m then AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m else 0 :=
  rieszProjLpHaar_fourierLp p hp m

/-- Fourier coefficients of `rieszProjLp p hp f`: `n`-th coefficient equals `fourierCoeff f n`
for `0 ≤ n` and `0` for `n < 0`. -/
@[simp]
theorem fourierCoeff_rieszProjLp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) (n : ℤ) :
    AddCircle.fourierCoeff (rieszProjLp p hp f : AddCircle (1 : ℝ) → ℂ) n =
      if 0 ≤ n then AddCircle.fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n else 0 := by
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  let coeffCLM : Lp ℂ (ENNReal.ofReal p) haarT →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ AddCircle.fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) n
        map_add' := fun g₁ g₂ ↦ by
          have hint1 : Integrable (fun θ ↦ (AddCircle.fourier (T := 1) (-n) θ : ℂ) * g₁ θ) haarT :=
            ((Lp.memLp g₁).integrable h1le).fourier_smul (-n)
          have hint2 : Integrable (fun θ ↦ (AddCircle.fourier (T := 1) (-n) θ : ℂ) * g₂ θ) haarT :=
            ((Lp.memLp g₂).integrable h1le).fourier_smul (-n)
          rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_add g₁ g₂),
            AddCircle.fourierCoeff, AddCircle.fourierCoeff, AddCircle.fourierCoeff]
          simpa [smul_eq_mul, mul_add] using integral_add hint1 hint2
        map_smul' := fun c g ↦ by
          rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_smul c g),
            AddCircle.fourierCoeff, AddCircle.fourierCoeff]
          simpa [smul_eq_mul, mul_left_comm] using
            integral_const_mul c (fun θ ↦ (AddCircle.fourier (T := 1) (-n) θ : ℂ) * g θ) }
      1 fun g ↦ by
        change ‖AddCircle.fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) n‖ ≤ 1 * ‖g‖
        rw [one_mul, AddCircle.fourierCoeff]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hnorm_eq : ∫ θ, ‖(AddCircle.fourier (T :=
            1) (-n) θ : ℂ) • g θ‖ ∂haarT = ∫ θ, ‖g θ‖ ∂haarT := by
          congr 1; funext θ
          rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
        rw [hnorm_eq]
        have hl1 : ∫ θ, ‖g θ‖ ∂haarT = (eLpNorm (g : AddCircle (1 : ℝ) → ℂ) 1 haarT).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
            ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp g).integrable h1le),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        rw [hl1]
        refine (ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top ?_).trans_eq (Lp.norm_def g).symm
        simpa [MeasureTheory.probReal_univ] using
          eLpNorm_le_eLpNorm_of_exponent_le (μ := haarT) h1le (f := (g : AddCircle (1 : ℝ) → ℂ))
  change AddCircle.fourierCoeff (rieszProjLpHaar p hp f : AddCircle (1 : ℝ) → ℂ) n =
    if 0 ≤ n then AddCircle.fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n else 0
  have hdense : Dense (Submodule.span ℂ (Set.range (AddCircle.fourierLp (T :=
      1) (ENNReal.ofReal p))) :
      Set (Lp ℂ (ENNReal.ofReal p) haarT)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
      AddCircle.span_fourierLp_closure_eq_top (T := 1) (p :=
          ENNReal.ofReal p) ENNReal.ofReal_ne_top]
    rfl
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have hL : coeffCLM.comp (rieszProjLpHaar p hp) = coeffCLM := by
      refine ContinuousLinearMap.ext fun g ↦ congrFun (Continuous.ext_on hdense
        (coeffCLM.comp (rieszProjLpHaar p hp)).continuous coeffCLM.continuous fun x hx ↦ ?_) g
      induction hx using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨m, rfl⟩ := hm
        change coeffCLM (rieszProjLpHaar p hp (AddCircle.fourierLp (T :=
            1) (ENNReal.ofReal p) m)) = _
        rw [rieszProjLpHaar_fourierLp p hp m]
        split_ifs with hm0
        · rfl
        · change coeffCLM (0 : Lp ℂ (ENNReal.ofReal p) haarT) =
            coeffCLM (AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m)
          rw [map_zero]
          change 0 = AddCircle.fourierCoeff
            (AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m : AddCircle (1 : ℝ) → ℂ) n
          rw [TauCeti.fourierCoeff_fourierLp, eq_comm, ite_eq_right_iff]
          intro h; omega
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb]
      | smul c a _ ha => simp only [map_smul, ha]
    exact DFunLike.congr_fun hL f
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hL : coeffCLM.comp (rieszProjLpHaar p hp) = 0 := by
      refine ContinuousLinearMap.ext fun g ↦ congrFun (Continuous.ext_on hdense
        (coeffCLM.comp (rieszProjLpHaar p hp)).continuous continuous_zero fun x hx ↦ ?_) g
      induction hx using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨m, rfl⟩ := hm
        change coeffCLM (rieszProjLpHaar p hp (AddCircle.fourierLp (T :=
            1) (ENNReal.ofReal p) m)) = 0
        rw [rieszProjLpHaar_fourierLp p hp m]
        split_ifs with hm0
        · change AddCircle.fourierCoeff
            (AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m : AddCircle (1 : ℝ) → ℂ) n = 0
          rw [TauCeti.fourierCoeff_fourierLp, ite_eq_right_iff]
          intro h; omega
        · simp
      | zero => simp
      | add a b _ _ ha hb =>
        change coeffCLM (rieszProjLpHaar p hp (a + b)) = 0
        rw [map_add, map_add]; exact (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
      | smul c a _ ha =>
        change coeffCLM (rieszProjLpHaar p hp (c • a)) = 0
        rw [map_smul, map_smul]; exact (congrArg (c • ·) ha).trans (smul_zero c)
    exact DFunLike.congr_fun hL f

end RieszInterp

/-! ### Section 3: Holomorphic Lift to `DiskHardySpace p` -/

section HolomorphicLift

local instance instDiskRieszLiftZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The boundary value `boundaryLp p (monomial p n)` is the Fourier mode
`fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ)`. -/
@[simp]
theorem boundaryLp_monomial (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    boundaryLp p (monomial p n) = AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ) := by
  let g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ)
  have hlim : Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        radialSliceLp p r hr.1 hr.2 (monomial p n) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 g) := by
    have hcongr : (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        radialSliceLp p r hr.1 hr.2 (monomial p n) else 0) =ᶠ[𝓝[<] (1 : ℝ)]
        fun r : ℝ ↦ (r : ℂ) ^ n • g := by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      rw [dite_eq_left hr]
      apply Lp.ext
      have h1 := radialSliceLp_ae_eq r hr.1 hr.2 (monomial p n)
      have h2 := Lp.coeFn_smul ((r : ℂ) ^ n) g
      have h3 : (g : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
          ⇑(AddCircle.fourier (T := 1) (n : ℤ)) :=
        AddCircle.coeFn_fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ)
      filter_upwards [h1, h2, h3] with θ hθ1 hθ2 hθ3
      rw [hθ1, monomial_apply_of_mem n (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_circleChar, mul_one]; exact hr.2),
        mul_pow, hθ2, Pi.smul_apply, hθ3, smul_eq_mul, circleChar_pow]
    refine (Tendsto.congr' hcongr.symm) ?_
    simpa using (((by fun_prop : Continuous fun r : ℝ ↦ (r : ℂ) ^ n).tendsto 1).mono_left
      nhdsWithin_le_nhds).smul_const g
  exact tendsto_nhds_unique (tendsto_radialSliceLp_boundaryLp p (monomial p n)) hlim

/-- `rieszProjLp p hp` acts as the identity on `Set.range (boundaryLp p)`. -/
theorem rieszProjLp_boundaryLp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (f : DiskHardySpace p) :
    rieszProjLp p hp (boundaryLp p f) = boundaryLp p f := by
  have hEq : Set.EqOn
      ((rieszProjLp p hp).comp (boundaryLp p).toContinuousLinearMap)
      (boundaryLp p).toContinuousLinearMap
      (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardySpace p)) := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨n, rfl⟩ := hm
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [boundaryLp_monomial, rieszProjLp_fourierLp, ite_eq_left_iff.mpr (by omega)]
    | zero => simp
    | add a b _ _ ha hb => simp_all [map_add]
    | smul c a _ ha => simp_all [map_smul]
  have hclm :
      (rieszProjLp p hp).comp (boundaryLp p).toContinuousLinearMap =
        (boundaryLp p).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ congrFun (Continuous.ext_on (dense_span_monomial p)
      ((rieszProjLp p hp).comp (boundaryLp p).toContinuousLinearMap).continuous
      (boundaryLp p).toContinuousLinearMap.continuous hEq) x
  exact DFunLike.congr_fun hclm f

private lemma rieszProjLp_mem_range_boundaryLp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    rieszProjLp p hp g ∈ Set.range (boundaryLp p) := by
  let S : Set (Lp ℂ (ENNReal.ofReal p) haarT) := Set.range (boundaryLp p)
  have hclosed : IsClosed S := (boundaryLp p).isometry.isClosedEmbedding.isClosed_range
  have hM_dense : Dense (Submodule.span ℂ (Set.range (AddCircle.fourierLp (T :=
      1) (ENNReal.ofReal p))) :
      Set (Lp ℂ (ENNReal.ofReal p) haarT)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
      AddCircle.span_fourierLp_closure_eq_top (T := 1) (p :=
          ENNReal.ofReal p) ENNReal.ofReal_ne_top]
    rfl
  let gH : Lp ℂ (ENNReal.ofReal p) haarT := g
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hM_dense gH)
  change rieszProjLpHaar p hp gH ∈ S
  have hmem_span : ∀ v ∈ Submodule.span ℂ (Set.range (AddCircle.fourierLp (T :=
      1) (ENNReal.ofReal p))),
      rieszProjLpHaar p hp v ∈ S := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨m, rfl⟩ := hx
      rw [rieszProjLpHaar_fourierLp p hp m]
      split_ifs with hm
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hm
        exact ⟨monomial p k, by rw [boundaryLp_monomial, ← hk]⟩
      · exact ⟨0, map_zero _⟩
    | zero => exact ⟨0, by rw [map_zero, map_zero]; rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨ua, hua⟩ := ha; obtain ⟨ub, hub⟩ := hb
      exact ⟨ua + ub, by rw [map_add, map_add, hua, hub]; rfl⟩
    | smul c a _ ha =>
      obtain ⟨ua, hua⟩ := ha
      exact ⟨c • ua, by rw [map_smul, map_smul, hua]; rfl⟩
  exact hclosed.mem_of_tendsto ((rieszProjLpHaar p hp).continuous.tendsto gH |>.comp hu_tend)
    (Eventually.of_forall fun n ↦ hmem_span (u n) (hu_mem n))

private def rieszProjLift (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) : DiskHardySpace p :=
  (rieszProjLp_mem_range_boundaryLp p hp g).choose

private lemma boundaryLp_rieszProjLift (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    boundaryLp p (rieszProjLift p hp g) = rieszProjLp p hp g :=
  (rieszProjLp_mem_range_boundaryLp p hp g).choose_spec

/-- The bounded complex-linear holomorphic M. Riesz projection
`L^p(𝕋) →L[ℂ] DiskHardySpace p` for `1 < p < ∞`, lifting `rieszProjLp p hp`
through `boundaryLp p`. -/
noncomputable def rieszProj (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    Lp ℂ (ENNReal.ofReal p) unitCircleMeasure →L[ℂ] DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := rieszProjLift p hp
      map_add' := fun g₁ g₂ ↦ (boundaryLp p).injective <| by
        rw [map_add, boundaryLp_rieszProjLift, boundaryLp_rieszProjLift, boundaryLp_rieszProjLift,
          map_add]
      map_smul' := fun c g ↦ (boundaryLp p).injective <| by
        rw [map_smul, boundaryLp_rieszProjLift, boundaryLp_rieszProjLift, RingHom.id_apply,
          map_smul] }
    (rieszProjConst p) fun g ↦ by
      change ‖rieszProjLift p hp g‖ ≤ (rieszProjConst p : ℝ) * ‖g‖
      rw [← (boundaryLp p).norm_map, boundaryLp_rieszProjLift]
      exact (ContinuousLinearMap.le_opNorm (rieszProjLp p hp) g).trans
        (mul_le_mul_of_nonneg_right (norm_rieszProjLp_le p hp) (norm_nonneg g))

/-- The boundary value of `rieszProj p hp g` equals `rieszProjLp p hp g`. -/
@[simp, grind =]
theorem boundaryLp_rieszProj (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    boundaryLp p (rieszProj p hp g) = rieszProjLp p hp g :=
  boundaryLp_rieszProjLift p hp g

/-- Operator-norm bound `‖rieszProj p hp‖ ≤ rieszProjConst p` for `1 < p`. -/
theorem norm_rieszProj_le (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    ‖rieszProj p hp‖ ≤ rieszProjConst p :=
  LinearMap.mkContinuous_norm_le _ (NNReal.coe_nonneg _) _

/-- `rieszProj p hp` is a left inverse to `boundaryLp p`: `P_+ (f^*) = f` in `DiskHardySpace p`. -/
@[simp, grind =]
theorem rieszProj_boundaryLp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (f : DiskHardySpace p) :
    rieszProj p hp (boundaryLp p f) = f :=
  (boundaryLp p).injective (by rw [boundaryLp_rieszProj, rieszProjLp_boundaryLp])

/-- Action of `rieszProj p hp` on the Fourier basis element `fourierLp`. -/
theorem rieszProj_fourierLp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (m : ℤ) :
    rieszProj p hp (AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m) =
      if 0 ≤ m then monomial p m.toNat else 0 := by
  apply (boundaryLp p).injective
  let g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) m
  change boundaryLp p (rieszProj p hp g) = _
  rw [boundaryLp_rieszProj]
  dsimp [g]
  rw [rieszProjLp_fourierLp]
  split_ifs with hm
  · rw [boundaryLp_monomial, Int.toNat_of_nonneg hm]
  · rw [map_zero]; rfl

/-- The `n`-th Taylor coefficient of `rieszProj p hp g` equals the `n`-th Fourier coefficient of
`g` for every `n : ℕ`. -/
@[simp]
theorem taylorCoeffCLM_rieszProj (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (n : ℕ) (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    taylorCoeffCLM p n (rieszProj p hp g) = AddCircle.fourierCoeff (g : AddCircle (1 : ℝ) →
        ℂ) (n : ℤ) := by
  rw [← fourierCoeff_boundaryLp_nat p n (rieszProj p hp g), boundaryLp_rieszProj,
    fourierCoeff_rieszProjLp]
  simp

end HolomorphicLift

end Complex.DiskHardySpace
