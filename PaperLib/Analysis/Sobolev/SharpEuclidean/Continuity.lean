module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile

/-!
# Continuity and `p = 2` Evaluation of the Sharp Euclidean Sobolev Constant

This module establishes the continuity of the sharp Euclidean `W^{1,p}` Sobolev constant
`TauCeti.sharpSobolevConst N p` in `p ∈ (1, N)`, its right limit `S_{N,p}^{-p} → S_{N,2}^{-2}`
as `p → 2⁺`, and the explicit Gamma-function evaluation of `S_{N,2}^{-2}` for `N ≥ 3`.

## Main declarations

* `Sobolev.sharpSobolevConst_two_rpow_neg_two`: exact evaluation
  `S_{N,2}^{-2} = N (N - 2) π (Γ(N / 2) / Γ(N)) ^ (2 / N)` for `3 ≤ N`.
* `Sobolev.continuousOn_sharpSobolevConst`: continuity of `p ↦ S_{N,p}` on `(1, N)` for `2 ≤ N`.
* `Sobolev.tendsto_sharpSobolevConst_rpow_neg_nhdsGT_two`: right limit
  `S_{N,p}^{-p} → S_{N,2}^{-2}` as `p → 2⁺` for `3 ≤ N`.

## References

* Chao Ji, Kai Sheng, *Sharp Born--Infeld Sobolev inequality and extremal functions on the
  lattice graph $\mathbb Z^N$*, arXiv:2609.18142 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Sobolev

open TauCeti Topology
open scoped Nat

/-! ### 1. Exact evaluation at `p = 2` -/

/-- Exact Gamma-function evaluation of `sharpSobolevConst N 2 ^ (-2)` for `3 ≤ N`:
`S_{N,2}^{-2} = N (N - 2) π (Γ(N / 2) / Γ(N)) ^ (2 / N)`. -/
theorem sharpSobolevConst_two_rpow_neg_two {N : ℕ} (hN : 3 ≤ N) :
    sharpSobolevConst N 2 ^ (-2 : ℝ) =
      (N : ℝ) * ((N : ℝ) - 2) * Real.pi *
        (Real.Gamma ((N : ℝ) / 2) / Real.Gamma (N : ℝ)) ^ (2 / (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
    linarith
  have hN1 : 1 ≤ N := by omega
  have hΓhalf : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hΓN : 0 < Real.Gamma (N : ℝ) := Real.Gamma_pos_of_pos hN0
  have hS : roundSphereVolume (N - 1) =
      2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) := by
    rw [roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_sub hN1, Nat.cast_one,
      sub_add_cancel]
  have hB : ProbabilityTheory.beta ((N : ℝ) * ((2 : ℝ) - 1) / 2) ((N : ℝ) / 2) =
      Real.Gamma ((N : ℝ) / 2) ^ 2 / Real.Gamma (N : ℝ) := by
    rw [ProbabilityTheory.beta, show (N : ℝ) * ((2 : ℝ) - 1) / 2 = (N : ℝ) / 2 by ring,
      add_halves, sq]
  have hM : roundSphereVolume (N - 1) * (((2 : ℝ) - 1) / 2) *
      ProbabilityTheory.beta ((N : ℝ) * ((2 : ℝ) - 1) / 2) ((N : ℝ) / 2) =
      Real.pi ^ ((N : ℝ) / 2) * (Real.Gamma ((N : ℝ) / 2) / Real.Gamma (N : ℝ)) := by
    rw [hS, hB]
    norm_num
    field_simp
  rw [sharpSobolevConst_def, hM]
  set G : ℝ := Real.Gamma ((N : ℝ) / 2) / Real.Gamma (N : ℝ)
  have hG : 0 < G := div_pos hΓhalf hΓN
  have hfac1 : (((2 : ℝ) - 1) / ((N : ℝ) - 2)) ^ (-2 : ℝ) = ((N : ℝ) - 2) ^ 2 := by
    rw [show ((2 : ℝ) - 1) / ((N : ℝ) - 2) = ((N : ℝ) - 2)⁻¹ by ring,
      Real.inv_rpow hN2.le, Real.rpow_neg hN2.le, inv_inv,
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hfac2 : ((((N : ℝ) - 2) / ((N : ℝ) * ((2 : ℝ) - 1))) ^ (1 / (2 : ℝ))) ^ (-2 : ℝ) =
      (N : ℝ) / ((N : ℝ) - 2) := by
    rw [show ((N : ℝ) - 2) / ((N : ℝ) * ((2 : ℝ) - 1)) = ((N : ℝ) - 2) / (N : ℝ) by ring,
      ← Real.rpow_mul (by positivity), show (1 / (2 : ℝ)) * (-2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, inv_div]
  have hfac3 : ((Real.pi ^ ((N : ℝ) / 2) * G) ^ (-(1 / (N : ℝ)))) ^ (-2 : ℝ) =
      Real.pi * G ^ (2 / (N : ℝ)) := by
    rw [← Real.rpow_mul (by positivity),
      show -(1 / (N : ℝ)) * (-2 : ℝ) = 2 / (N : ℝ) by ring,
      Real.mul_rpow (by positivity) hG.le, ← Real.rpow_mul Real.pi_pos.le,
      show (N : ℝ) / 2 * (2 / (N : ℝ)) = 1 by field_simp, Real.rpow_one]
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hfac1, hfac2, hfac3]
  field_simp

/-! ### 2. Continuity on `(1, N)` and right limit at `p = 2` -/

/-- Continuity of `p ↦ sharpSobolevConst N p` on the open interval `(1, N)` for `2 ≤ N`. -/
theorem continuousOn_sharpSobolevConst {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun p : ℝ ↦ sharpSobolevConst N p) (Set.Ioo 1 (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let s : Set ℝ := Set.Ioo 1 (N : ℝ)
  have hbeta : ContinuousOn
      (fun p : ℝ ↦ ProbabilityTheory.beta ((N : ℝ) * (p - 1) / p) ((N : ℝ) / p)) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    let q : s → Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) := fun p ↦
      (⟨(N : ℝ) * (p.val - 1) / p.val,
        div_pos (mul_pos hNpos (sub_pos.mpr p.property.1)) (zero_lt_one.trans p.property.1)⟩,
       ⟨(N : ℝ) / p.val, div_pos hNpos (zero_lt_one.trans p.property.1)⟩)
    have hq1 : Continuous fun p : s ↦ (q p).1 := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_const.mul (continuous_subtypeVal.sub continuous_const)).div
        continuous_subtypeVal (fun p ↦ (zero_lt_one.trans p.property.1).ne')
    have hq2 : Continuous fun p : s ↦ (q p).2 := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.div continuous_subtypeVal
        (fun p ↦ (zero_lt_one.trans p.property.1).ne')
    have hq : Continuous q := hq1.prodMk hq2
    have hinv : Continuous fun p : s ↦ 1 / ProbabilityTheory.beta (q p).1 (q p).2 :=
      ProbabilityTheory.continuous_one_div_beta.comp hq
    have hinv_ne : ∀ p : s, 1 / ProbabilityTheory.beta (q p).1 (q p).2 ≠ 0 := fun p ↦
      one_div_ne_zero (ProbabilityTheory.beta_pos (q p).1.property (q p).2.property).ne'
    exact (hinv.inv₀ hinv_ne).congr fun p ↦ by simp [q]
  have h1 : ContinuousOn (fun p : ℝ ↦ (p - 1) / ((N : ℝ) - p)) s :=
    (continuousOn_id.sub continuousOn_const).div (continuousOn_const.sub continuousOn_id)
      fun p hp ↦ (sub_pos.mpr hp.2).ne'
  have h2base : ContinuousOn (fun p : ℝ ↦ ((N : ℝ) - p) / ((N : ℝ) * (p - 1))) s :=
    (continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      fun p hp ↦ (mul_pos hNpos (sub_pos.mpr hp.1)).ne'
  have h2exp : ContinuousOn (fun p : ℝ ↦ 1 / p) s :=
    continuousOn_const.div continuousOn_id fun p hp ↦ (zero_lt_one.trans hp.1).ne'
  have h2 : ContinuousOn (fun p : ℝ ↦ (((N : ℝ) - p) / ((N : ℝ) * (p - 1))) ^ (1 / p)) s :=
    h2base.rpow h2exp fun p hp ↦
      Or.inl (div_pos (sub_pos.mpr hp.2) (mul_pos hNpos (sub_pos.mpr hp.1))).ne'
  have h3mid : ContinuousOn (fun p : ℝ ↦ (p - 1) / p) s :=
    (continuousOn_id.sub continuousOn_const).div continuousOn_id
      fun p hp ↦ (zero_lt_one.trans hp.1).ne'
  have h3base : ContinuousOn (fun p : ℝ ↦
      roundSphereVolume (N - 1) * ((p - 1) / p) *
        ProbabilityTheory.beta ((N : ℝ) * (p - 1) / p) ((N : ℝ) / p)) s :=
    (continuousOn_const.mul h3mid).mul hbeta
  have h3 : ContinuousOn (fun p : ℝ ↦
      (roundSphereVolume (N - 1) * ((p - 1) / p) *
        ProbabilityTheory.beta ((N : ℝ) * (p - 1) / p) ((N : ℝ) / p)) ^ (-(1 / (N : ℝ)))) s :=
    h3base.rpow_const fun p hp ↦ Or.inl (by
      have hp0 : 0 < p := zero_lt_one.trans hp.1
      have hp1 : 0 < p - 1 := sub_pos.mpr hp.1
      have hs := roundSphereVolume_pos (N - 1)
      have hb := ProbabilityTheory.beta_pos (div_pos (mul_pos hNpos hp1) hp0)
        (div_pos hNpos hp0)
      positivity)
  rw [show (fun p : ℝ ↦ sharpSobolevConst N p) = _ from funext (sharpSobolevConst_def N)]
  exact (h1.mul h2).mul h3

/-- Right limit `sharpSobolevConst N p ^ (-p) → sharpSobolevConst N 2 ^ (-2)` as `p → 2⁺` for
`3 ≤ N`. -/
theorem tendsto_sharpSobolevConst_rpow_neg_nhdsGT_two {N : ℕ} (hN : 3 ≤ N) :
    Filter.Tendsto (fun p : ℝ ↦ sharpSobolevConst N p ^ (-p))
      (𝓝[>] 2) (𝓝 (sharpSobolevConst N 2 ^ (-2 : ℝ))) := by
  have h2mem : (2 : ℝ) ∈ Set.Ioo (1 : ℝ) (N : ℝ) :=
    ⟨by norm_num, by exact_mod_cast (by omega : 2 < N)⟩
  have hcont : ContinuousAt (fun p : ℝ ↦ sharpSobolevConst N p) 2 :=
    (continuousOn_sharpSobolevConst (by omega)).continuousAt (isOpen_Ioo.mem_nhds h2mem)
  have hpos : sharpSobolevConst N 2 ≠ 0 :=
    (sharpSobolevConst_pos (by norm_num) (by exact_mod_cast (by omega : 2 < N))).ne'
  exact ((hcont.rpow continuous_neg.continuousAt (Or.inl hpos)).tendsto).mono_left
    nhdsWithin_le_nhds

end Sobolev
