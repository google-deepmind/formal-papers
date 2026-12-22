/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing

import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import PaperLib.Analysis.SpecialFunctions.Sinc

/-!
# McMahon Asymptotics for Positive Bessel Zeros

Leading McMahon asymptotic expansion for the positive zeros `Real.besselJOrderZero ν m` (`j_{ν, m}`)
of `Real.besselJ ν`, together with exact spherical half-integer zero evaluations, Sturm comparison
unit-strip bounds, natural-order monotonicity and the global positive-zero minimum `j_{0, 1}`, and
the sharp `+π` phase shift at the critical order `ν = -1`:

1. **Leading McMahon approximation and half-integer exactness**: `Real.besselMcMahonApprox`,
   shift identities, and exact identifications `j_{1/2, m} = m * π = β_{1/2, m}` and
   `j_{-1/2, m} = (m - 1 / 2) * π = β_{-1/2, m}`.
2. **Sturm comparison strip bounds**: `m * π ≤ j_{ν, m}` for `1 / 2 ≤ ν`, and
   `j_{ν, 1} < π`, `j_{ν, m + 1} - j_{ν, m} < π`, `(m - 1) * π < j_{ν, m} < m * π` for
   `-1 / 2 < ν < 1 / 2`.
3. **McMahon `O(1 / m)` asymptotic, natural-order minimum, and `ν = -1` sharpness**:
   quantitative bound `|j_{ν, m} - β_{ν, m}| ≤ C / m` for all `ν > -1`, limits
   `j_{ν, m} - β_{ν, m} → 0`, `j_{ν, m} / (m * π) → 1`, and `j_{ν, m + 1} - j_{ν, m} → π`,
   strict monotonicity of `k ↦ j_{k, m}` (`m ≥ 1`) with global minimum `j_{0, 1} ≤ j_{k, m}`, and
   the sharp critical-order limit `j_{-1, m} - β_{-1, m} → π`.

## Main declarations

* `Real.besselMcMahonApprox`, `Real.besselMcMahonApprox_def`, `Real.besselMcMahonApprox_two_inv`,
  `Real.besselMcMahonApprox_one_half`, `Real.besselMcMahonApprox_neg_one_half`,
  `Real.besselMcMahonApprox_add_one`, `Real.besselMcMahonApprox_succ`,
  `Real.besselJOrderZero_one_half`, `Real.besselJOrderZero_one_half_eq_besselMcMahonApprox`,
  `Real.besselJOrderZero_neg_one_half`, `Real.besselJOrderZero_neg_one_half_eq_besselMcMahonApprox`.
* `Real.mul_pi_le_besselJOrderZero`, `Real.pi_le_besselJOrderZero_one`,
  `Real.besselJOrderZero_one_lt_pi`, `Real.besselJOrderZero_succ_sub_lt_pi`,
  `Real.sub_one_mul_pi_lt_besselJOrderZero`, `Real.besselJOrderZero_lt_mul_pi`.
* `Real.exists_abs_besselJOrderZero_sub_besselMcMahonApprox_le`,
  `Real.isBigO_besselJOrderZero_sub_besselMcMahonApprox`,
  `Real.tendsto_besselJOrderZero_sub_besselMcMahonApprox_atTop`,
  `Real.tendsto_besselJOrderZero_div_mul_pi_atTop`,
  `Real.tendsto_besselJOrderZero_succ_sub_atTop`,
  `Real.exists_abs_besselJNatZero_sub_besselMcMahonApprox_le`,
  `Real.tendsto_besselJNatZero_sub_besselMcMahonApprox_atTop`,
  `Real.tendsto_besselJNatZero_div_mul_pi_atTop`, `Real.strictMono_besselJNatZero_left`,
  `Real.besselJNatZero_zero_one_le`, `Real.besselJNatZero_zero_one_lt_iff`,
  `Real.tendsto_besselJOrderZero_neg_one_sub_besselMcMahonApprox_atTop`,
  `Real.not_tendsto_besselJOrderZero_neg_one_sub_besselMcMahonApprox_nhds_zero`.

## References

* S. V. Talalov, *On the group-theoretical approach to energy quantization of a perturbed vortex
  ring: spectrum calculating in the pipe-type domain*, arXiv:2403.06441 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology Real ContDiff

namespace Real

/-! ### Leading McMahon approximation and spherical half-integer zeros -/

/-- Leading McMahon phase approximation `β_{ν, m} = (m + ν / 2 - 1 / 4) * π` to `j_{ν, m}`. -/
def besselMcMahonApprox (ν : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + ν / 2 - 1 / 4) * π

/-- Unfolding formula for `Real.besselMcMahonApprox`. -/
lemma besselMcMahonApprox_def (ν : ℝ) (m : ℕ) :
    besselMcMahonApprox ν m = ((m : ℝ) + ν / 2 - 1 / 4) * π := rfl

/-- Exact evaluation at `ν = 2⁻¹`: `besselMcMahonApprox 2⁻¹ m = m * π`. -/
@[simp, grind =]
theorem besselMcMahonApprox_two_inv (m : ℕ) :
    besselMcMahonApprox (2⁻¹ : ℝ) m = (m : ℝ) * π := by
  rw [besselMcMahonApprox_def]; ring

/-- Exact evaluation at `ν = 1 / 2`: `besselMcMahonApprox (1 / 2) m = m * π`. -/
@[grind =]
theorem besselMcMahonApprox_one_half (m : ℕ) : besselMcMahonApprox (1 / 2) m = (m : ℝ) * π := by
  rw [one_div, besselMcMahonApprox_two_inv]

/-- Exact evaluation at `ν = -1 / 2`: `besselMcMahonApprox (-1 / 2) m = (m - 1 / 2) * π`. -/
@[simp, grind =]
theorem besselMcMahonApprox_neg_one_half (m : ℕ) :
    besselMcMahonApprox (-1 / 2) m = ((m : ℝ) - 1 / 2) * π := by
  rw [besselMcMahonApprox_def]; ring

/-- Order shift by `1`: `besselMcMahonApprox (ν + 1) m = besselMcMahonApprox ν m + π / 2`. -/
theorem besselMcMahonApprox_add_one (ν : ℝ) (m : ℕ) :
    besselMcMahonApprox (ν + 1) m = besselMcMahonApprox ν m + π / 2 := by
  rw [besselMcMahonApprox_def, besselMcMahonApprox_def]; ring

/-- Index shift by `1`: `besselMcMahonApprox ν (m + 1) = besselMcMahonApprox ν m + π`. -/
theorem besselMcMahonApprox_succ (ν : ℝ) (m : ℕ) :
    besselMcMahonApprox ν (m + 1) = besselMcMahonApprox ν m + π := by
  rw [besselMcMahonApprox_def, besselMcMahonApprox_def]; push_cast; ring

private lemma eq_besselJOrderZero_of_strictMono {ν : ℝ} (hν : -1 < ν) {s : ℕ → ℝ}
    (hs_mono : StrictMono s) (hs0 : s 0 = 0)
    (hs_exhaust : ∀ r > 0, besselJ ν r = 0 ↔ ∃ m ≥ 1, r = s m) :
    s = besselJOrderZero ν := by
  have hrange : ∀ (f : ℕ → ℝ), StrictMono f → f 0 = 0 →
      (∀ r > 0, besselJ ν r = 0 ↔ ∃ m ≥ 1, r = f m) →
      range f = insert 0 {r : ℝ | 0 < r ∧ besselJ ν r = 0} := fun f hf_mono hf0 hf_ex ↦ by
    ext r; simp only [mem_range, mem_insert_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (Nat.eq_zero_or_pos m).elim (fun h ↦ Or.inl (h ▸ hf0))
        fun h ↦ Or.inr ⟨hf0 ▸ hf_mono h, (hf_ex _ (hf0 ▸ hf_mono h)).mpr ⟨m, h, rfl⟩⟩,
      fun h ↦ h.elim (fun h ↦ ⟨0, hf0.trans h.symm⟩) fun ⟨hr, hfr⟩ ↦
        let ⟨m, _, hm⟩ := (hf_ex r hr).mp hfr; ⟨m, hm.symm⟩⟩
  exact (hs_mono.range_inj_of_wellFoundedLT (strictMono_besselJOrderZero hν)).mp <| by
    rw [hrange s hs_mono hs0 hs_exhaust,
      hrange (besselJOrderZero ν) (strictMono_besselJOrderZero hν) (besselJOrderZero_zero ν)
        fun _ hr ↦ besselJ_eq_zero_iff_exists_besselJOrderZero hν hr]

/-- Exact spherical zeros at order `1 / 2`: `j_{1/2, m} = m * π` for every `m : ℕ`. -/
theorem besselJOrderZero_one_half (m : ℕ) : besselJOrderZero (1 / 2) m = (m : ℝ) * π := by
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) * π
  have hs_mono : StrictMono s := fun _ _ hab ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) pi_pos
  have hs_ex : ∀ r > 0, besselJ (1 / 2) r = 0 ↔ ∃ k ≥ 1, r = s k := fun r hr ↦ by
    rw [besselJ_one_half hr, mul_eq_zero, or_iff_right (sqrt_pos.mpr (by positivity)).ne',
      sin_eq_zero_iff]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨(k : ℤ), by simp [s, hk]⟩⟩
    have hz_pos : (0 : ℤ) < z := Int.cast_pos.mp ((mul_pos_iff_of_pos_right pi_pos).mp (hz ▸ hr))
    refine ⟨z.toNat, by omega, ?_⟩
    dsimp only [s]
    rw [← hz, show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast Int.toNat_of_nonneg hz_pos.le]
  have heq := eq_besselJOrderZero_of_strictMono (by norm_num) hs_mono (by simp [s]) hs_ex
  exact (congrFun heq m).symm

/-- Exact agreement `j_{1/2, m} = besselMcMahonApprox (1 / 2) m` for `m ≥ 1`. -/
theorem besselJOrderZero_one_half_eq_besselMcMahonApprox {m : ℕ} (_hm : 1 ≤ m) :
    besselJOrderZero (1 / 2) m = besselMcMahonApprox (1 / 2) m := by
  rw [besselJOrderZero_one_half, besselMcMahonApprox_one_half]

/-- Exact spherical zeros at order `-1 / 2`: `j_{-1/2, m} = (m - 1 / 2) * π` for `m ≥ 1`. -/
theorem besselJOrderZero_neg_one_half {m : ℕ} (hm : 1 ≤ m) :
    besselJOrderZero (-1 / 2) m = ((m : ℝ) - 1 / 2) * π := by
  let s : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ((k : ℝ) - 1 / 2) * π
  have hs_mono : StrictMono s := fun a b hab ↦ by
    dsimp only [s]; split_ifs with ha hb hb
    · omega
    · have : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
      exact mul_pos (by linarith) pi_pos
    · omega
    · exact mul_lt_mul_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr hab]) pi_pos
  have hs_ex : ∀ r > 0, besselJ (-1 / 2) r = 0 ↔ ∃ k ≥ 1, r = s k := fun r hr ↦ by
    rw [besselJ_neg_one_half hr, mul_eq_zero, or_iff_right (sqrt_pos.mpr (by positivity)).ne',
      cos_eq_zero_iff]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨k, hk, h⟩ ↦ ?_⟩
    · have hz_nn : (0 : ℤ) ≤ z := by
        have hgt : (-1 : ℤ) < z :=
          Int.cast_lt (R := ℝ).mp (by push_cast; nlinarith [pi_pos, hz ▸ hr])
        omega
      refine ⟨z.toNat + 1, by omega, ?_⟩
      dsimp only [s]; rw [ite_eq_right (by omega), hz]
      have hzn : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_nn
      push_cast; rw [hzn]; ring
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      refine ⟨(j : ℤ), ?_⟩
      dsimp only [s] at h; rw [ite_eq_right (Nat.succ_ne_zero j)] at h; rw [h]; push_cast; ring
  have heq := congrFun (eq_besselJOrderZero_of_strictMono (by norm_num) hs_mono rfl hs_ex) m
  dsimp only [s] at heq; rw [ite_eq_right (by omega)] at heq; exact heq.symm

/-- Exact agreement `j_{-1/2, m} = besselMcMahonApprox (-1 / 2) m` for `m ≥ 1`. -/
theorem besselJOrderZero_neg_one_half_eq_besselMcMahonApprox {m : ℕ} (hm : 1 ≤ m) :
    besselJOrderZero (-1 / 2) m = besselMcMahonApprox (-1 / 2) m := by
  rw [besselJOrderZero_neg_one_half hm, besselMcMahonApprox_neg_one_half]

/-! ### Sturm comparison strip bounds -/

private def liouvilleU (ν r : ℝ) : ℝ := √r * besselJ ν r

private def sturmWronskian (ν a r : ℝ) : ℝ :=
  deriv (liouvilleU ν) r * sin (r - a) - liouvilleU ν r * cos (r - a)

private lemma contDiffOn_liouvilleU (ν : ℝ) : ContDiffOn ℝ ∞ (liouvilleU ν) (Ioi 0) :=
  (show ContDiffOn ℝ ∞ sqrt (Ioi 0) from fun _ (hr : 0 < _) ↦
    (contDiffAt_sqrt hr.ne').contDiffWithinAt).mul (contDiffOn_besselJ ν)

private lemma hasDerivAt_sturmWronskian (ν a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sturmWronskian ν a)
      ((4 * ν ^ 2 - 1) / (4 * r ^ 2) * liouvilleU ν r * sin (r - a)) r := by
  have hd1 : HasDerivAt (liouvilleU ν) (deriv (liouvilleU ν) r) r :=
    (((contDiffOn_liouvilleU ν).contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt
      (by simp)).hasDerivAt
  have hd2 : HasDerivAt (deriv (liouvilleU ν)) (iteratedDeriv 2 (liouvilleU ν) r) r := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((((contDiffOn_liouvilleU ν).deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt
      (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hode := sqrt_mul_besselJ_liouville_ode ν hr
  change iteratedDeriv 2 (liouvilleU ν) r +
    (1 - (4 * ν ^ 2 - 1) / (4 * r ^ 2)) * liouvilleU ν r = 0 at hode
  refine ((hd2.mul (by simpa using ((hasDerivAt_id' r).sub_const a).sin)).sub
    (hd1.mul (by simpa using ((hasDerivAt_id' r).sub_const a).cos))).congr_deriv ?_
  linear_combination sin (r - a) * hode

private lemma continuousOn_sturmWronskian (ν a : ℝ) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ContinuousOn (sturmWronskian ν a) s :=
  fun _ hr ↦ (hasDerivAt_sturmWronskian ν a (hs hr)).continuousAt.continuousWithinAt

private lemma deriv_liouvilleU (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (liouvilleU ν) r = 1 / (2 * √r) * besselJ ν r + √r * deriv (besselJ ν) r :=
  ((hasDerivAt_sqrt hr.ne').mul (hasDerivAt_besselJ ν hr).differentiableAt.hasDerivAt).deriv

private lemma tendsto_sturmWronskian_zero_nhdsGT_zero {ν : ℝ} (hν : -1 / 2 < ν) :
    Tendsto (sturmWronskian ν 0) (𝓝[>] 0) (𝓝 0) := by
  set Φ := besselJOrderReduced ν
  let g : ℝ → ℝ := fun y ↦ (2⁻¹ : ℝ) ^ ν * y ^ (ν + 1 / 2) * Φ (y ^ 2)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_besselJOrderReduced ν
  have heq_Ioi : EqOn (liouvilleU ν) g (Ioi 0) := fun r (hr : 0 < r) ↦ by
    dsimp only [liouvilleU, g, Φ]
    rw [besselJ_eq_rpow_mul_besselJOrderReduced, sqrt_eq_rpow, div_rpow hr.le zero_le_two,
      div_eq_mul_inv (r ^ ν) (2 ^ ν), ← inv_rpow zero_le_two]
    calc r ^ (1 / 2 : ℝ) * (r ^ ν * (2⁻¹ : ℝ) ^ ν * besselJOrderReduced ν (r ^ 2))
        = (2⁻¹ : ℝ) ^ ν * (r ^ ν * r ^ (1 / 2 : ℝ)) * besselJOrderReduced ν (r ^ 2) := by ring
      _ = (2⁻¹ : ℝ) ^ ν * r ^ (ν + 1 / 2) * besselJOrderReduced ν (r ^ 2) := by rw [← rpow_add hr]
  have hderiv_eq : ∀ {r : ℝ}, 0 < r → deriv (liouvilleU ν) r =
      (2⁻¹ : ℝ) ^ ν * ((ν + 1 / 2) * r ^ (ν - 1 / 2) * Φ (r ^ 2) +
        r ^ (ν + 1 / 2) * (2 * r * deriv Φ (r ^ 2))) := fun {r} hr ↦ by
    have hev : liouvilleU ν =ᶠ[𝓝 r] g :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hy ↦ heq_Ioi hy
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ (ν + 1 / 2)) ((ν + 1 / 2) * r ^ (ν + 1 / 2 - 1)) r :=
      hasDerivAt_rpow_const (Or.inl hr.ne')
    have hΦ : HasDerivAt (fun y : ℝ ↦ Φ (y ^ 2)) (deriv Φ (r ^ 2) * (2 * r)) r :=
      (hΦ_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt.comp r
        (by simpa using hasDerivAt_pow 2 r)
    exact hev.deriv_eq.trans ((((hp.const_mul ((2⁻¹ : ℝ) ^ ν)).mul hΦ).congr_deriv (by
      rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]; ring)).deriv)
  have hrpow : Tendsto (fun y : ℝ ↦ y ^ (ν + 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    convert (continuousAt_rpow_const (0 : ℝ) (ν + 1 / 2)
      (Or.inr (by linarith))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)) using 1
    rw [zero_rpow (by linarith)]
  have hΦ0 : Tendsto (fun y : ℝ ↦ Φ (y ^ 2)) (𝓝[>] 0) (𝓝 (Φ 0)) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero] using
      ((hΦ_cd.continuous.comp (continuous_pow 2)).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hdΦ0 : Tendsto (fun y : ℝ ↦ deriv Φ (y ^ 2)) (𝓝[>] 0) (𝓝 (deriv Φ 0)) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero] using
      (((hΦ_cd.continuous_deriv (by simp)).comp (continuous_pow 2)).continuousAt (x := 0)
        ).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hterm1 : Tendsto (fun y : ℝ ↦ y ^ (ν - 1 / 2) * sin y) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ y ^ (ν + 1 / 2)) ?_ hrpow
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hy (ν - 1 / 2))]
    calc y ^ (ν - 1 / 2) * |sin y|
        ≤ y ^ (ν - 1 / 2) * |y| := mul_le_mul_of_nonneg_left abs_sin_le_abs (rpow_nonneg hy.le _)
      _ = y ^ (ν - 1 / 2) * y ^ (1 : ℝ) := by rw [abs_of_pos hy, rpow_one]
      _ = y ^ (ν + 1 / 2) := by rw [← rpow_add hy]; congr 1; ring
  have hfull : Tendsto (fun y : ℝ ↦ (2⁻¹ : ℝ) ^ ν * ((ν + 1 / 2) * (y ^ (ν - 1 / 2) * sin y) *
      Φ (y ^ 2) + y ^ (ν + 1 / 2) * (2 * y * deriv Φ (y ^ 2)) * sin y) - g y * cos y)
      (𝓝[>] 0) (𝓝 0) := by
    have h2y : Tendsto (fun y : ℝ ↦ (2 : ℝ) * y) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have hsin : Tendsto sin (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_sin.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hcos : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
      simpa using (continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [g] using ((((hterm1.const_mul (ν + 1 / 2)).mul hΦ0).add
      ((hrpow.mul (h2y.mul hdΦ0)).mul hsin)).const_mul ((2⁻¹ : ℝ) ^ ν)).sub
      ((((hrpow.const_mul ((2⁻¹ : ℝ) ^ ν)).mul hΦ0).mul hcos))
  refine hfull.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [sturmWronskian, sub_zero, hderiv_eq hy, heq_Ioi hy]; ring

private lemma besselJ_pos_of_lt_besselJOrderZero_one {ν r : ℝ} (hν : -1 < ν)
    (hr0 : 0 < r) (hr1 : r < besselJOrderZero ν 1) : 0 < besselJ ν r := by
  rw [besselJ_eq_rpow_mul_besselJOrderReduced]
  refine mul_pos (rpow_pos_of_pos (half_pos hr0) ν) ?_
  by_contra! hle
  have h0 : 0 < besselJOrderReduced ν (0 ^ 2) := by
    rw [zero_pow two_ne_zero, besselJOrderReduced_zero]
    exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  have hcont : ContinuousOn (fun y : ℝ ↦ besselJOrderReduced ν (y ^ 2)) (Icc 0 r) :=
    ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hr0.le hcont ⟨hle, h0.le⟩
  dsimp only at hfc
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · exact h0.ne' hfc
  · have hzc : besselJ ν c = 0 := by rw [besselJ_eq_rpow_mul_besselJOrderReduced, hfc, mul_zero]
    have hle1 : besselJOrderZero ν 1 ≤ c := by
      rw [besselJOrderZero_succ, besselJOrderZero_zero]
      exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hzc⟩
    linarith [hc.2]

private lemma deriv_nonpos_of_eq_zero_of_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : DifferentiableAt ℝ f b) (hb : f b = 0) (hf : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    deriv f b ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1 ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field, hb, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hf x hx) (sub_nonpos.mpr hx.2.le)

/-- First-zero Sturm comparison lower bound: `π ≤ besselJOrderZero ν 1` for `1 / 2 ≤ ν`. -/
theorem pi_le_besselJOrderZero_one {ν : ℝ} (hν : 1 / 2 ≤ ν) : π ≤ besselJOrderZero ν 1 := by
  rcases hν.eq_or_lt with rfl | hν_lt
  · rw [besselJOrderZero_one_half 1]; simp
  have hν0 : -1 < ν := by linarith
  by_contra! hb_lt
  set b := besselJOrderZero ν 1
  have hb0 : 0 < b := besselJOrderZero_pos hν0 le_rfl
  have hmono : StrictMonoOn (sturmWronskian ν 0) (Ioc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 b)
      (continuousOn_sturmWronskian ν 0 fun _ hx ↦ hx.1) fun r hr ↦ ?_
    rw [interior_Ioc] at hr
    have hr0 : 0 < r := hr.1
    rw [(hasDerivAt_sturmWronskian ν 0 hr0).deriv]
    have hcoef : 0 < (4 * ν ^ 2 - 1) / (4 * r ^ 2) := div_pos (by nlinarith) (by positivity)
    have hu : 0 < liouvilleU ν r :=
      mul_pos (sqrt_pos.mpr hr0) (besselJ_pos_of_lt_besselJOrderZero_one hν0 hr0 hr.2)
    have hsin : 0 < sin (r - 0) := by simpa using sin_pos_of_pos_of_lt_pi hr0 (hr.2.trans hb_lt)
    exact mul_pos (mul_pos hcoef hu) hsin
  have hW_mid_nn : 0 ≤ sturmWronskian ν 0 (b / 2) := by
    refine le_of_tendsto_of_tendsto (tendsto_sturmWronskian_zero_nhdsGT_zero (ν := ν) (by linarith))
      tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hb0)] with r hr
    exact (hmono ⟨hr.1, hr.2.le.trans (half_le_self hb0.le)⟩ ⟨half_pos hb0, half_le_self hb0.le⟩
      hr.2).le
  have hWb_pos : 0 < sturmWronskian ν 0 b :=
    hW_mid_nn.trans_lt (hmono ⟨half_pos hb0, half_le_self hb0.le⟩ ⟨hb0, le_rfl⟩ (half_lt_self hb0))
  have hzb : besselJ ν b = 0 := besselJ_besselJOrderZero hν0 le_rfl
  have hdb : deriv (besselJ ν) b ≤ 0 := deriv_nonpos_of_eq_zero_of_nonneg hb0
    (hasDerivAt_besselJ ν hb0).differentiableAt hzb
    fun x hx ↦ (besselJ_pos_of_lt_besselJOrderZero_one hν0 hx.1 hx.2).le
  have hWb_le : sturmWronskian ν 0 b ≤ 0 := by
    simp only [sturmWronskian, sub_zero, deriv_liouvilleU ν hb0, liouvilleU, hzb, mul_zero,
      zero_add, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg b) hdb)
      (sin_pos_of_pos_of_lt_pi hb0 hb_lt).le
  linarith

/-- Lower bound `(m : ℝ) * π ≤ besselJOrderZero ν m` for all `1 / 2 ≤ ν` and `m : ℕ`. -/
theorem mul_pi_le_besselJOrderZero {ν : ℝ} (hν : 1 / 2 ≤ ν) (m : ℕ) :
    (m : ℝ) * π ≤ besselJOrderZero ν m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using pi_le_besselJOrderZero_one hν
    · have hgap := pi_le_besselJOrderZero_succ_sub hν hm
      push_cast; linarith

/-- First-zero upper bound `besselJOrderZero ν 1 < π` for `-1 / 2 < ν < 1 / 2`. -/
theorem besselJOrderZero_one_lt_pi {ν : ℝ} (h1 : -1 / 2 < ν) (h2 : ν < 1 / 2) :
    besselJOrderZero ν 1 < π := by
  have hν0 : -1 < ν := by linarith
  by_contra! hpi_le
  have hanti : StrictAntiOn (sturmWronskian ν 0) (Ioc 0 π) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 π)
      (continuousOn_sturmWronskian ν 0 fun _ hx ↦ hx.1) fun r hr ↦ ?_
    rw [interior_Ioc] at hr
    have hr0 : 0 < r := hr.1
    rw [(hasDerivAt_sturmWronskian ν 0 hr0).deriv]
    have hcoef : (4 * ν ^ 2 - 1) / (4 * r ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    have hu : 0 < liouvilleU ν r :=
      mul_pos (sqrt_pos.mpr hr0)
        (besselJ_pos_of_lt_besselJOrderZero_one hν0 hr0 (hr.2.trans_le hpi_le))
    have hsin : 0 < sin (r - 0) := by simpa using sin_pos_of_pos_of_lt_pi hr0 hr.2
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoef hu) hsin
  have hW_mid_le : sturmWronskian ν 0 (π / 2) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_sturmWronskian_zero_nhdsGT_zero h1) ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos pi_pos)] with r hr
    exact (hanti ⟨hr.1, hr.2.le.trans (half_le_self pi_pos.le)⟩
      ⟨half_pos pi_pos, half_le_self pi_pos.le⟩ hr.2).le
  have hWpi_neg : sturmWronskian ν 0 π < 0 :=
    (hanti ⟨half_pos pi_pos, half_le_self pi_pos.le⟩ ⟨pi_pos, le_rfl⟩
      (half_lt_self pi_pos)).trans_le hW_mid_le
  have hJpi_nn : 0 ≤ besselJ ν π := by
    rcases hpi_le.eq_or_lt with h | h
    · rw [h, besselJ_besselJOrderZero hν0 le_rfl]
    · exact (besselJ_pos_of_lt_besselJOrderZero_one hν0 pi_pos h).le
  have hWpi_nn : 0 ≤ sturmWronskian ν 0 π := by
    rw [sturmWronskian, sub_zero, sin_pi, cos_pi, mul_zero, zero_sub, mul_neg_one, neg_neg]
    exact mul_nonneg (sqrt_nonneg π) hJpi_nn
  linarith

/-- Consecutive-zero gap `< π` for `-1 / 2 < ν < 1 / 2` and `m ≥ 1`. -/
theorem besselJOrderZero_succ_sub_lt_pi {ν : ℝ} (h1 : -1 / 2 < ν) (h2 : ν < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) : besselJOrderZero ν (m + 1) - besselJOrderZero ν m < π := by
  have hν0 : -1 < ν := by linarith
  set a := besselJOrderZero ν m
  set b := besselJOrderZero ν (m + 1)
  have ha : 0 < a := besselJOrderZero_pos hν0 hm
  have hza : besselJ ν a = 0 := besselJ_besselJOrderZero hν0 hm
  have hzb : besselJ ν b = 0 := besselJ_besselJOrderZero hν0 (by omega)
  have hne : ∀ x ∈ Ioo a b, besselJ ν x ≠ 0 := fun x hx h0 ↦ by
    have hle : b ≤ x := by
      dsimp only [b]; rw [besselJOrderZero_succ]
      exact csInf_le ⟨a, fun _ hy ↦ hy.1.le⟩ ⟨hx.1, h0⟩
    linarith [hx.2]
  by_contra! hle
  have hab_pi : a + π ≤ b := by linarith
  let σ : ℝ := if 0 < besselJ ν ((a + b) / 2) then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have hmid_pos : 0 < σ * besselJ ν ((a + b) / 2) := by
    dsimp only [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) (hne _ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)]
  have hσ : ∀ x ∈ Ioo a b, 0 < σ * besselJ ν x := fun x hx ↦ by
    by_contra! hx_le
    have hcont : ContinuousOn (fun y ↦ σ * besselJ ν y) (Ioo a b) :=
      ((contDiffOn_besselJ ν).continuousOn.mono fun _ (hy : _ ∈ Ioo a b) ↦
        ha.trans hy.1).const_mul σ
    obtain ⟨c, hc, hc0⟩ := isPreconnected_Ioo.intermediate_value hx
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hcont ⟨hx_le, hmid_pos.le⟩
    exact hne c hc ((mul_eq_zero.mp hc0).resolve_left hσ_ne)
  have hanti : StrictAntiOn (fun y ↦ σ * sturmWronskian ν a y) (Icc a (a + π)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a (a + π))
      ((continuousOn_sturmWronskian ν a fun _ (hx : _ ∈ Icc a (a + π)) ↦
        ha.trans_le hx.1).const_mul σ) fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr0 : 0 < r := ha.trans hr.1
    rw [((hasDerivAt_sturmWronskian ν a hr0).const_mul σ).deriv]
    have hcoef : (4 * ν ^ 2 - 1) / (4 * r ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    have hJ : 0 < σ * besselJ ν r := hσ r ⟨hr.1, hr.2.trans_le hab_pi⟩
    have hsin : 0 < sin (r - a) := sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) (by linarith [hr.2])
    rw [show σ * ((4 * ν ^ 2 - 1) / (4 * r ^ 2) * liouvilleU ν r * sin (r - a)) =
        (4 * ν ^ 2 - 1) / (4 * r ^ 2) * (√r * (σ * besselJ ν r) * sin (r - a)) by
      dsimp only [liouvilleU]; ring]
    exact mul_neg_of_neg_of_pos hcoef (by positivity)
  have hlt := hanti (left_mem_Icc.mpr (by linarith [pi_pos]))
    (right_mem_Icc.mpr (by linarith [pi_pos])) (by linarith [pi_pos])
  have hWa : σ * sturmWronskian ν a a = 0 := by simp [sturmWronskian, liouvilleU, hza]
  have hJpi : 0 ≤ σ * besselJ ν (a + π) := hab_pi.eq_or_lt.elim
    (fun h ↦ by rw [h, hzb, mul_zero]) (fun h ↦ (hσ (a + π) ⟨by linarith [pi_pos], h⟩).le)
  have hWpi : 0 ≤ σ * sturmWronskian ν a (a + π) := by
    rw [sturmWronskian, add_sub_cancel_left, sin_pi, cos_pi, mul_zero, zero_sub, mul_neg_one,
      neg_neg, liouvilleU,
      show σ * (√(a + π) * besselJ ν (a + π)) = √(a + π) * (σ * besselJ ν (a + π)) by ring]
    exact mul_nonneg (sqrt_nonneg _) hJpi
  linarith

/-- Upper unit-strip bound `besselJOrderZero ν m < (m : ℝ) * π` for `-1 / 2 < ν < 1 / 2` and
`m ≥ 1`. -/
theorem besselJOrderZero_lt_mul_pi {ν : ℝ} (h1 : -1 / 2 < ν) (h2 : ν < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) : besselJOrderZero ν m < (m : ℝ) * π := by
  induction m, hm using Nat.le_induction with
  | base => simpa using besselJOrderZero_one_lt_pi h1 h2
  | succ k hk ih =>
    have hgap := besselJOrderZero_succ_sub_lt_pi h1 h2 hk
    push_cast; linarith

/-- Lower unit-strip bound `((m : ℝ) - 1) * π < besselJOrderZero ν m` for `-1 / 2 < ν < 1 / 2`
and `m ≥ 1`. -/
theorem sub_one_mul_pi_lt_besselJOrderZero {ν : ℝ} (h1 : -1 / 2 < ν) (_h2 : ν < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) : ((m : ℝ) - 1) * π < besselJOrderZero ν m := by
  have hν0 : -1 < ν := by linarith
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simpa using besselJOrderZero_pos hν0 le_rfl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - 1 ≠ 0)
    have hm_eq : m = k + 2 := by omega
    have hmul := mul_pi_le_besselJOrderZero (ν := ν + 1) (by linarith) (k + 1)
    have hint := (besselJOrderZero_lt_add_one_lt_succ hν0 (Nat.succ_pos k)).2
    have hlt := hmul.trans_lt hint
    rw [show (k + 1) + 1 = m by omega] at hlt
    rwa [show ((k + 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [hm_eq]; push_cast; ring] at hlt

/-! ### Quantitative `O(1 / m)` McMahon asymptotics and `ν = -1` sharpness -/

private lemma abs_cos_hankelPhase_eq_abs_sin_sub (ν : ℝ) (m : ℕ) (x : ℝ) :
    |cos (hankelPhase ν x)| = |sin (x - besselMcMahonApprox ν m)| := by
  have hph : hankelPhase ν x = (x - besselMcMahonApprox ν m - π / 2) + (m : ℝ) * π := by
    rw [hankelPhase_def, besselMcMahonApprox_def]; ring
  rw [hph, cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    cos_sub_pi_div_two]

private lemma exists_abs_le_mul_abs_sin {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < π) :
    ∃ K ≥ 0, ∀ θ : ℝ, |θ| ≤ π - δ → |θ| ≤ K * |sin θ| := by
  have hδ'0 : 0 < δ / 2 := half_pos hδ0
  have hδ'pi : δ / 2 ≤ π / 2 := by linarith
  have hs_pos : 0 < sinc (π - 2 * (δ / 2)) := sinc_pi_sub_two_mul_pos hδ'0 hδ'pi
  refine ⟨(sinc (π - 2 * (δ / 2)))⁻¹, inv_nonneg.mpr hs_pos.le, fun θ hθ ↦ ?_⟩
  rcases eq_or_ne θ 0 with rfl | hθ0
  · simp
  · have hle : sinc (π - 2 * (δ / 2)) ≤ sinc θ :=
      sinc_pi_sub_two_mul_le_sinc hδ'0.le hδ'pi (by linarith)
    have hdiv : sinc (π - 2 * (δ / 2)) ≤ |sin θ| / |θ| := by
      have hpos : 0 < sinc θ := hs_pos.trans_le hle
      rwa [← abs_of_pos hpos, sinc_of_ne_zero hθ0, abs_div] at hle
    have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ (abs_pos.mpr hθ0)).mp hdiv)
      (inv_nonneg.mpr hs_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul] at hmul

private lemma exists_abs_cos_hankelPhase_le_of_besselJ_le {ν : ℝ} (hν : -1 / 2 < ν)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K ≥ 0, ∀ x : ℝ, 1 ≤ x → |besselJ ν x| ≤ C₀ * x ^ (-(3 / 2 : ℝ)) →
      |cos (hankelPhase ν x)| ≤ K / x := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le hν 1
  refine ⟨√(π / 2) * (C₀ + C₁) + |hankelCoeff ν 1|, by positivity, fun x hx hJ ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hcos_le : |hankelCosApprox ν 1 x| ≤ (C₀ + C₁) * x ^ (-(3 / 2 : ℝ)) := by
    have h1 := hbd x hx
    rw [show -(2 * ((1 : ℕ) : ℝ) + 1 / 2) = -(5 / 2 : ℝ) by norm_num] at h1
    have hpow_le : x ^ (-(5 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) :=
      rpow_le_rpow_of_exponent_le hx (by norm_num)
    calc |hankelCosApprox ν 1 x|
        = |besselJ ν x - (besselJ ν x - hankelCosApprox ν 1 x)| := by ring_nf
      _ ≤ |besselJ ν x| + |besselJ ν x - hankelCosApprox ν 1 x| := abs_sub _ _
      _ ≤ C₀ * x ^ (-(3 / 2 : ℝ)) + C₁ * x ^ (-(5 / 2 : ℝ)) := add_le_add hJ h1
      _ ≤ (C₀ + C₁) * x ^ (-(3 / 2 : ℝ)) := by
          rw [add_mul]; gcongr
  have hscale : √(π * x / 2) * √(2 / (π * x)) = 1 := by
    rw [← sqrt_mul (by positivity),
      show π * x / 2 * (2 / (π * x)) = 1 by field_simp [pi_ne_zero, hx0.ne'], sqrt_one]
  have hdiff : |cos (hankelPhase ν x) - sin (hankelPhase ν x) * (hankelCoeff ν 1 * x⁻¹)| ≤
      √(π / 2) * (C₀ + C₁) / x := by
    have heq : cos (hankelPhase ν x) - sin (hankelPhase ν x) * (hankelCoeff ν 1 * x⁻¹) =
        √(π * x / 2) * hankelCosApprox ν 1 x := by
      simp only [hankelCosApprox_def, hankelEvenPoly_def, hankelOddPoly_def, Finset.range_one,
        Finset.sum_singleton, pow_zero, mul_zero, one_mul, mul_one, inv_one, pow_one,
        hankelCoeff_zero, zero_add]
      rw [← mul_assoc √(π * x / 2), hscale, one_mul]
    rw [heq, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    have hsqrt_x : √(π * x / 2) = √(π / 2) * x ^ (1 / 2 : ℝ) := by
      rw [show π * x / 2 = (π / 2) * x by ring, sqrt_mul (by positivity), sqrt_eq_rpow x]
    have hpow_comb : x ^ (1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) = x⁻¹ := by
      rw [← rpow_add hx0, show (1 / 2 : ℝ) + -(3 / 2) = -1 by ring, rpow_neg_one]
    calc √(π * x / 2) * |hankelCosApprox ν 1 x|
        ≤ √(π * x / 2) * ((C₀ + C₁) * x ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hcos_le (sqrt_nonneg _)
      _ = √(π / 2) * (C₀ + C₁) * (x ^ (1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ))) := by rw [hsqrt_x]; ring
      _ = √(π / 2) * (C₀ + C₁) / x := by rw [hpow_comb, ← div_eq_mul_inv]
  have hsin_le : |sin (hankelPhase ν x) * (hankelCoeff ν 1 * x⁻¹)| ≤ |hankelCoeff ν 1| / x := by
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos hx0, ← mul_assoc, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
      (inv_nonneg.mpr hx0.le)
  calc |cos (hankelPhase ν x)|
      = |(cos (hankelPhase ν x) - sin (hankelPhase ν x) * (hankelCoeff ν 1 * x⁻¹)) +
          sin (hankelPhase ν x) * (hankelCoeff ν 1 * x⁻¹)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ √(π / 2) * (C₀ + C₁) / x + |hankelCoeff ν 1| / x := add_le_add hdiff hsin_le
    _ = (√(π / 2) * (C₀ + C₁) + |hankelCoeff ν 1|) / x := by ring

private lemma exists_inv_nat_bound_of_ge {f : ℕ → ℝ} {N₀ : ℕ}
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ m : ℕ, N₀ ≤ m → |f m| ≤ C / (m : ℝ)) :
    ∃ C' ≥ 0, ∀ m : ℕ, 1 ≤ m → |f m| ≤ C' / (m : ℝ) := by
  refine ⟨C + ∑ k ∈ Finset.range N₀, (k : ℝ) * |f k|,
    add_nonneg hC (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)),
    fun m hm ↦ ?_⟩
  by_cases hmN : N₀ ≤ m
  · exact (hbd m hmN).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)))
      (Nat.cast_nonneg m))
  · push Not at hmN
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm]
    exact (Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) * |f k|)
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _))
      (Finset.mem_range.mpr hmN)).trans (le_add_of_nonneg_left hC)

private lemma tendsto_sub_mcmahon_of_bound {ν : ℝ}
    (h : ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m → |besselJOrderZero ν m - besselMcMahonApprox ν m| ≤ C / m) :
    Tendsto (fun m : ℕ ↦ besselJOrderZero ν m - besselMcMahonApprox ν m) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := h
  refine squeeze_zero_norm' (a := fun m : ℕ ↦ C / (m : ℝ)) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with m hm
  simpa [Real.norm_eq_abs] using hbd m hm

private lemma abs_err_le_div_nat {θ x c K₁ K₂ : ℝ} {m : ℕ} (hc : 0 < c) (hm : 1 ≤ m)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hsin : |θ| ≤ K₁ * |sin θ|) (hcos : |sin θ| ≤ K₂ / x)
    (hx : c * (m : ℝ) ≤ x) : |θ| ≤ K₁ * (K₂ / c) / (m : ℝ) :=
  calc |θ| ≤ K₁ * |sin θ| := hsin
    _ ≤ K₁ * (K₂ / (c * (m : ℝ))) := mul_le_mul_of_nonneg_left
        (hcos.trans (div_le_div_of_nonneg_left hK₂ (mul_pos hc (Nat.cast_pos.mpr hm)) hx)) hK₁
    _ = K₁ * (K₂ / c) / (m : ℝ) := by ring

private lemma mcmahon_bound_Ioo_neg_half_half {ν : ℝ} (h1 : -1 / 2 < ν) (h2 : ν < 1 / 2) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |besselJOrderZero ν m - besselMcMahonApprox ν m| ≤ C / (m : ℝ) := by
  have hν0 : -1 < ν := by linarith
  set δ : ℝ := (1 / 4 - ν / 2) * π
  obtain ⟨K₁, hK₁, hsin_le⟩ := exists_abs_le_mul_abs_sin (δ := δ)
    (by dsimp only [δ]; exact mul_pos (by linarith) pi_pos) (by dsimp only [δ]; nlinarith [pi_pos])
  obtain ⟨K₂, hK₂, hcos_le⟩ := exists_abs_cos_hankelPhase_le_of_besselJ_le h1 (C₀ := 0) le_rfl
  refine exists_inv_nat_bound_of_ge (N₀ := 2)
    (by positivity : 0 ≤ K₁ * (K₂ / (π / 2))) fun m hm ↦ ?_
  set θ := besselJOrderZero ν m - besselMcMahonApprox ν m
  have hlo := sub_one_mul_pi_lt_besselJOrderZero h1 h2 (by omega : 1 ≤ m)
  have hhi := besselJOrderZero_lt_mul_pi h1 h2 (by omega : 1 ≤ m)
  have hθ_abs : |θ| ≤ π - δ := by
    dsimp only [θ, δ]; rw [besselMcMahonApprox_def]
    exact abs_le.mpr ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hJ_ge_half : (m : ℝ) * (π / 2) ≤ besselJOrderZero ν m := by nlinarith [pi_pos]
  have hcos := hcos_le (besselJOrderZero ν m) (by nlinarith [two_le_pi]) (by
    rw [besselJ_besselJOrderZero hν0 (by omega), abs_zero, zero_mul])
  rw [abs_cos_hankelPhase_eq_abs_sin_sub ν m] at hcos
  exact abs_err_le_div_nat (half_pos pi_pos) (by omega) hK₁ hK₂ (hsin_le θ hθ_abs) hcos
    (by linarith)

private lemma mcmahon_bound_step {ν : ℝ} (hν : -1 / 2 ≤ ν)
    (hprev : ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |besselJOrderZero ν m - besselMcMahonApprox ν m| ≤ C / (m : ℝ)) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |besselJOrderZero (ν + 1) m - besselMcMahonApprox (ν + 1) m| ≤ C / (m : ℝ) := by
  have hν0 : -1 < ν := by linarith
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_sub_mcmahon_of_bound hprev))
    (π / 4) (by positivity)
  obtain ⟨K₁, hK₁, hsin_le⟩ := exists_abs_le_mul_abs_sin (δ := π / 4)
    (by positivity) (by linarith [pi_pos])
  obtain ⟨K₂, hK₂, hcos_le⟩ := exists_abs_cos_hankelPhase_le_of_besselJ_le (ν := ν + 1)
    (by linarith) (C₀ := 0) le_rfl
  refine exists_inv_nat_bound_of_ge (N₀ := max N₁ 1)
    (by positivity : 0 ≤ K₁ * (K₂ / π)) fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (le_max_right N₁ 1).trans hm
  have hint := besselJOrderZero_lt_add_one_lt_succ hν0 hm1
  have h1 : |besselJOrderZero ν m - besselMcMahonApprox ν m| < π / 4 := by
    simpa [Real.dist_eq] using hN₁ m ((le_max_left N₁ 1).trans hm)
  have h2 : |besselJOrderZero ν (m + 1) - besselMcMahonApprox ν (m + 1)| < π / 4 := by
    simpa [Real.dist_eq] using hN₁ (m + 1) (by have := (le_max_left N₁ 1).trans hm; omega)
  have hθ_abs : |besselJOrderZero (ν + 1) m - besselMcMahonApprox (ν + 1) m| ≤ π - π / 4 := by
    have hs1 := besselMcMahonApprox_add_one ν m
    have hs2 : besselMcMahonApprox (ν + 1) m = besselMcMahonApprox ν (m + 1) - π / 2 := by
      rw [besselMcMahonApprox_add_one, besselMcMahonApprox_succ]; ring
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp h1).1, hint.1],
      by linarith [(abs_lt.mp h2).2, hint.2]⟩
  have hJ_ge := mul_pi_le_besselJOrderZero (by linarith : 1 / 2 ≤ ν + 1) m
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hcos := hcos_le (besselJOrderZero (ν + 1) m) (by nlinarith [two_le_pi]) (by
    rw [besselJ_besselJOrderZero (by linarith) hm1, abs_zero, zero_mul])
  rw [abs_cos_hankelPhase_eq_abs_sin_sub (ν + 1) m] at hcos
  exact abs_err_le_div_nat pi_pos hm1 hK₁ hK₂ (hsin_le _ hθ_abs) hcos (by linarith)

private lemma mcmahon_bound_ge_neg_half {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |besselJOrderZero ν m - besselMcMahonApprox ν m| ≤ C / (m : ℝ) := by
  set n : ℕ := Nat.floor (ν + 1 / 2)
  set ν₀ : ℝ := ν - (n : ℝ)
  have hν₀_ge : -1 / 2 ≤ ν₀ := by have := Nat.floor_le (by linarith : 0 ≤ ν + 1 / 2); linarith
  have hν₀_lt : ν₀ < 1 / 2 := by have := Nat.lt_floor_add_one (ν + 1 / 2); linarith
  have hbase : ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |besselJOrderZero ν₀ m - besselMcMahonApprox ν₀ m| ≤ C / (m : ℝ) :=
    hν₀_ge.eq_or_lt.elim
      (fun h ↦ ⟨0, le_rfl, fun m hm ↦ by
        rw [← h, besselJOrderZero_neg_one_half_eq_besselMcMahonApprox hm]; simp⟩)
      fun h ↦ mcmahon_bound_Ioo_neg_half_half h hν₀_lt
  have hstep : ∀ k : ℕ, ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |besselJOrderZero (ν₀ + k) m - besselMcMahonApprox (ν₀ + k) m| ≤ C / (m : ℝ) := fun k ↦ by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
        mcmahon_bound_step (by linarith [k.cast_nonneg (α := ℝ)]) ih
  simpa [ν₀] using hstep n

private lemma mcmahon_bound_Ioo_neg_one_neg_half {μ : ℝ} (h1 : -1 < μ) (h2 : μ < -1 / 2) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |besselJOrderZero μ m - besselMcMahonApprox μ m| ≤ C / (m : ℝ) := by
  have htend := tendsto_sub_mcmahon_of_bound (mcmahon_bound_ge_neg_half (ν := μ + 1) (by linarith))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) (π / 4) (by positivity)
  obtain ⟨C_J, hCJ_nonneg, hJ_decay⟩ :=
    exists_abs_besselJ_le_rpow_neg_half_of_hankel (ν := μ + 1) (by linarith)
  obtain ⟨K₁, hK₁, hsin_le⟩ := exists_abs_le_mul_abs_sin (δ := π / 4)
    (by positivity) (by linarith [pi_pos])
  obtain ⟨K₂, hK₂, hcos_le⟩ := exists_abs_cos_hankelPhase_le_of_besselJ_le (ν := μ + 2)
    (by linarith) (C₀ := 2 * |μ + 1| * C_J) (by positivity)
  refine exists_inv_nat_bound_of_ge (N₀ := max (N₁ + 1) 4)
    (by positivity : 0 ≤ K₁ * (K₂ / (π / 2))) fun m hm ↦ ?_
  have hm4 : 4 ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m - 1 := by omega
  have hint_prev := (besselJOrderZero_lt_add_one_lt_succ h1 hm1).2
  rw [show m - 1 + 1 = m by omega] at hint_prev
  have hint_curr := (besselJOrderZero_lt_add_one_lt_succ h1 (by omega : 1 ≤ m)).1
  have hθ_abs : |besselJOrderZero μ m - besselMcMahonApprox μ m| ≤ π - π / 4 := by
    have hprev : |besselJOrderZero (μ + 1) (m - 1) - besselMcMahonApprox (μ + 1) (m - 1)| <
        π / 4 := by
      simpa [Real.dist_eq] using hN₁ (m - 1) (by have := (le_max_left (N₁ + 1) 4).trans hm; omega)
    have hcurr : |besselJOrderZero (μ + 1) m - besselMcMahonApprox (μ + 1) m| < π / 4 := by
      simpa [Real.dist_eq] using hN₁ m (by have := (le_max_left (N₁ + 1) 4).trans hm; omega)
    have hshift : besselMcMahonApprox (μ + 1) (m - 1) = besselMcMahonApprox μ m - π / 2 := by
      rw [besselMcMahonApprox_def, besselMcMahonApprox_def, Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast; ring
    rw [besselMcMahonApprox_add_one] at hcurr
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp hprev).1], by linarith [(abs_lt.mp hcurr).2]⟩
  have hm_ge4 : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hJ_ge_half : (m : ℝ) * (π / 2) ≤ besselJOrderZero μ m := by
    have hsub := sub_one_mul_pi_lt_besselJOrderZero (ν := μ + 1) (by linarith) (by linarith) hm1
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hsub
    calc (m : ℝ) * (π / 2) = ((m : ℝ) / 2) * π := by ring
      _ ≤ ((m : ℝ) - 1 - 1) * π := mul_le_mul_of_nonneg_right (by linarith) pi_pos.le
      _ ≤ besselJOrderZero μ m := hsub.le.trans hint_prev.le
  set x := besselJOrderZero μ m
  have hx1 : 1 ≤ x := by nlinarith [two_le_pi]
  have hx0 : 0 < x := by linarith
  have hJ_add2 : |besselJ (μ + 2) x| ≤ 2 * |μ + 1| * C_J * x ^ (-(3 / 2 : ℝ)) := by
    have hrec := two_mul_self_mul_besselJ (μ + 1) x
    rw [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring,
      besselJ_besselJOrderZero h1 (by omega), mul_zero, zero_add] at hrec
    rw [show besselJ (μ + 2) x = 2 * (μ + 1) * x⁻¹ * besselJ (μ + 1) x by
        field_simp [hx0.ne']; linarith,
      abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_inv, abs_of_pos hx0]
    calc 2 * |μ + 1| * x⁻¹ * |besselJ (μ + 1) x|
        ≤ 2 * |μ + 1| * x⁻¹ * (C_J * x ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hJ_decay x hx1) (by positivity)
      _ = 2 * |μ + 1| * C_J * (x ^ (-1 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by rw [rpow_neg_one]; ring
      _ = 2 * |μ + 1| * C_J * x ^ (-(3 / 2 : ℝ)) := by rw [← rpow_add hx0]; norm_num
  have hcos := hcos_le x hx1 hJ_add2
  rw [show |cos (hankelPhase (μ + 2) x)| = |cos (hankelPhase μ x)| by
      rw [show hankelPhase (μ + 2) x = hankelPhase μ x - π by
        rw [hankelPhase_def, hankelPhase_def]; ring, cos_sub_pi, abs_neg],
    abs_cos_hankelPhase_eq_abs_sin_sub μ m] at hcos
  exact abs_err_le_div_nat (half_pos pi_pos) (by omega) hK₁ hK₂ (hsin_le _ hθ_abs) hcos
    (by linarith)

/-- **Quantitative `O(1 / m)` McMahon asymptotic bound** for every real order `-1 < ν`:
there exists `C ≥ 0` such that `|j_{ν, m} - β_{ν, m}| ≤ C / m` for all `m ≥ 1`. -/
theorem exists_abs_besselJOrderZero_sub_besselMcMahonApprox_le {ν : ℝ} (hν : -1 < ν) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |besselJOrderZero ν m - besselMcMahonApprox ν m| ≤ C / (m : ℝ) := by
  by_cases h : -1 / 2 ≤ ν
  · exact mcmahon_bound_ge_neg_half h
  · push Not at h; exact mcmahon_bound_Ioo_neg_one_neg_half hν h

/-- Big-O McMahon error bound `j_{ν, m} - β_{ν, m} = O(1 / m)` as `m → ∞` for `-1 < ν`. -/
theorem isBigO_besselJOrderZero_sub_besselMcMahonApprox {ν : ℝ} (hν : -1 < ν) :
    (fun m : ℕ ↦ besselJOrderZero ν m - besselMcMahonApprox ν m) =O[atTop]
      (fun m : ℕ ↦ 1 / (m : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_besselJOrderZero_sub_besselMcMahonApprox_le hν
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  simpa [Real.norm_eq_abs, one_div, div_eq_mul_inv,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using hbd m hm

/-- Vanishing McMahon remainder `j_{ν, m} - β_{ν, m} → 0` as `m → ∞` for `-1 < ν`. -/
theorem tendsto_besselJOrderZero_sub_besselMcMahonApprox_atTop {ν : ℝ} (hν : -1 < ν) :
    Tendsto (fun m : ℕ ↦ besselJOrderZero ν m - besselMcMahonApprox ν m) atTop (𝓝 0) :=
  (isBigO_besselJOrderZero_sub_besselMcMahonApprox hν).trans_tendsto
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Leading ratio limit `j_{ν, m} / (m * π) → 1` as `m → ∞` for `-1 < ν`. -/
theorem tendsto_besselJOrderZero_div_mul_pi_atTop {ν : ℝ} (hν : -1 < ν) :
    Tendsto (fun m : ℕ ↦ besselJOrderZero ν m / ((m : ℝ) * π)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ (besselJOrderZero ν m - besselMcMahonApprox ν m) /
      ((m : ℝ) * π)) atTop (𝓝 0) := by
    simpa using (tendsto_besselJOrderZero_sub_besselMcMahonApprox_atTop hν).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  have hsum : Tendsto (fun m : ℕ ↦ (besselJOrderZero ν m - besselMcMahonApprox ν m) /
      ((m : ℝ) * π) + (1 + (ν / 2 - 1 / 4) / (m : ℝ))) atTop (𝓝 1) := by
    simpa using h1.add (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [besselMcMahonApprox_def]; field_simp [hm0, pi_ne_zero]; ring

/-- Asymptotic consecutive zero spacing `j_{ν, m + 1} - j_{ν, m} → π` as `m → ∞` for `-1 < ν`. -/
theorem tendsto_besselJOrderZero_succ_sub_atTop {ν : ℝ} (hν : -1 < ν) :
    Tendsto (fun m : ℕ ↦ besselJOrderZero ν (m + 1) - besselJOrderZero ν m) atTop (𝓝 π) := by
  have h := tendsto_besselJOrderZero_sub_besselMcMahonApprox_atTop hν
  refine (by simpa using ((h.comp (tendsto_add_atTop_nat 1)).sub h).add tendsto_const_nhds :
    Tendsto (fun m : ℕ ↦ (besselJOrderZero ν (m + 1) - besselMcMahonApprox ν (m + 1)) -
      (besselJOrderZero ν m - besselMcMahonApprox ν m) + π) atTop (𝓝 π)).congr fun m ↦ ?_
  rw [besselMcMahonApprox_succ]; ring

/-- Natural-order quantitative `O(1 / m)` McMahon bound for `Real.besselJNatZero k m`. -/
theorem exists_abs_besselJNatZero_sub_besselMcMahonApprox_le (k : ℕ) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |besselJNatZero k m - besselMcMahonApprox (k : ℝ) m| ≤ C / (m : ℝ) := by
  simpa using exists_abs_besselJOrderZero_sub_besselMcMahonApprox_le
    (by linarith [k.cast_nonneg (α := ℝ)] : -1 < (k : ℝ))

/-- Vanishing McMahon remainder `j_{k, m} - β_{k, m} → 0` as `m → ∞` for every `k : ℕ`. -/
theorem tendsto_besselJNatZero_sub_besselMcMahonApprox_atTop (k : ℕ) :
    Tendsto (fun m : ℕ ↦ besselJNatZero k m - besselMcMahonApprox (k : ℝ) m) atTop (𝓝 0) := by
  simpa using tendsto_besselJOrderZero_sub_besselMcMahonApprox_atTop
    (by linarith [k.cast_nonneg (α := ℝ)] : -1 < (k : ℝ))

/-- Leading ratio limit `j_{k, m} / (m * π) → 1` as `m → ∞` for every `k : ℕ`. -/
theorem tendsto_besselJNatZero_div_mul_pi_atTop (k : ℕ) :
    Tendsto (fun m : ℕ ↦ besselJNatZero k m / ((m : ℝ) * π)) atTop (𝓝 1) := by
  simpa using tendsto_besselJOrderZero_div_mul_pi_atTop
    (by linarith [k.cast_nonneg (α := ℝ)] : -1 < (k : ℝ))

/-- Strict monotonicity of `k ↦ besselJNatZero k m` in the order `k : ℕ` for every `m ≥ 1`. -/
theorem strictMono_besselJNatZero_left {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (fun k : ℕ ↦ besselJNatZero k m) :=
  strictMono_nat_of_lt_succ fun k ↦ (besselJNatZero_lt_succ_order_lt_succ k hm).1

/-- Global minimum of positive natural-order Bessel zeros: `j_{0, 1} ≤ j_{k, m}` for `m ≥ 1`. -/
theorem besselJNatZero_zero_one_le (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    besselJNatZero 0 1 ≤ besselJNatZero k m :=
  ((strictMono_besselJNatZero 0).monotone hm).trans
    ((strictMono_besselJNatZero_left hm).monotone (Nat.zero_le k))

/-- Strict global minimum characterization: `j_{0, 1} < j_{k, m} ↔ (k, m) ≠ (0, 1)` (`m ≥ 1`). -/
theorem besselJNatZero_zero_one_lt_iff (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    besselJNatZero 0 1 < besselJNatZero k m ↔ (k, m) ≠ (0, 1) := by
  refine ⟨fun hlt heq ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact hlt.false
  · by_cases hk : k = 0
    · subst hk
      exact strictMono_besselJNatZero 0 (lt_of_le_of_ne hm fun h ↦ hne (Prod.ext rfl h.symm))
    · exact lt_of_le_of_lt ((strictMono_besselJNatZero 0).monotone hm)
        (strictMono_besselJNatZero_left hm (Nat.pos_of_ne_zero hk))

/-- **Sharpness at the critical order `ν = -1`**: `j_{-1, m} - β_{-1, m} → π` as `m → ∞`. -/
theorem tendsto_besselJOrderZero_neg_one_sub_besselMcMahonApprox_atTop :
    Tendsto (fun m : ℕ ↦ besselJOrderZero (-1) m - besselMcMahonApprox (-1) m) atTop (𝓝 π) := by
  have h1 := (tendsto_besselJNatZero_sub_besselMcMahonApprox_atTop 1).add
    (tendsto_const_nhds (x := π))
  rw [zero_add] at h1
  refine h1.congr fun m ↦ ?_
  rw [besselJOrderZero_neg_one, besselMcMahonApprox_def, besselMcMahonApprox_def]; push_cast; ring

/-- Non-vanishing of the McMahon error at `ν = -1`: `j_{-1, m} - β_{-1, m}` does NOT tend to `0`. -/
theorem not_tendsto_besselJOrderZero_neg_one_sub_besselMcMahonApprox_nhds_zero :
    ¬ Tendsto (fun m : ℕ ↦ besselJOrderZero (-1) m - besselMcMahonApprox (-1) m) atTop (𝓝 0) :=
  fun h0 ↦ pi_ne_zero (tendsto_nhds_unique
    tendsto_besselJOrderZero_neg_one_sub_besselMcMahonApprox_atTop h0)

end Real

end
