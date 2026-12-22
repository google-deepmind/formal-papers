/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.Dirichlet

/-!
# Uniform Dirichlet Phase Lower Bounds, Olver Comparison Zeros, and Zero Counting

This module deduces uniform non-asymptotic Dirichlet phase lower bounds, asymptotic sharpness,
Olver's phase-inversion comparison sequence `Real.olverDirichletZero`, and exact/upper zero-counting
estimates across all real orders `ν ≥ 0`:

1. **Uniform Dirichlet phase lower bound** (`Real.lt_realBesselPhase_besselJOrderZero`,
   `Real.lt_besselPhase_besselJNatZero`, `Real.lt_besselJOrderZero_zero`):
   for every real order `ν ≥ 0` and positive index `k ≥ 1`,
   `((k : ℝ) - 1 / 4) * π < Real.realBesselPhase ν (Real.besselJOrderZero ν k)`, specializing at
   `ν = 0` to Hethcote's lower bound `((k : ℝ) - 1 / 4) * π < j_{0, k}`.
2. **Asymptotic sharpness** (`Real.tendsto_realBesselPhase_besselJOrderZero_sub`):
   for every `ν ≥ 0`, `realBesselPhase ν (besselJOrderZero ν k) - ((k : ℝ) - 1 / 4) * π → 0`
   as `k → ∞`.
3. **Olver Dirichlet comparison sequence** (`Real.olverDirichletZero`):
   for `ν ≥ 0` and `k ≥ 1`, `Real.olverDirichletZero ν k` is the unique `x ≥ ν` solving
   `Real.realBesselPhase ν x = ((k : ℝ) - 1 / 4) * π` (`0` for `k = 0` or `ν < 0`), satisfying the
   strict lower comparison `olverDirichletZero ν k < besselJOrderZero ν k`, asymptotic convergence
   `besselJOrderZero ν k - olverDirichletZero ν k → 0`, and the exact counting identity
   `{k : ℕ | 1 ≤ k ∧ olverDirichletZero ν k ≤ x}.ncard = ⌊realBesselPhase ν x / π + 1 / 4⌋₊`.
4. **Uniform zero-counting upper bound** (`Real.ncard_besselJOrderZero_le_floor`) and
   **spherical `ν = 1 / 2` sharpness witnesses**
   (`Real.three_pi_div_four_lt_realBesselPhase_one_half_one`,
   `Real.not_exists_gt_neg_quarter_forall_le_realBesselPhase`).

## Main declarations

* `Real.lt_realBesselPhase_besselJOrderZero`, `Real.lt_besselPhase_besselJNatZero`,
  `Real.lt_besselJOrderZero_zero`, `Real.tendsto_realBesselPhase_besselJOrderZero_sub`.
* `Real.sInf_realBesselPhase_ge_spec`, `Real.olverDirichletZero`, `Real.olverDirichletZero_def`,
  `Real.olverDirichletZero_zero`, `Real.olverDirichletZero_of_lt_zero`,
  `Real.le_olverDirichletZero`, `Real.lt_olverDirichletZero`, `Real.olverDirichletZero_pos`,
  `Real.realBesselPhase_olverDirichletZero`, `Real.olverDirichletZero_eq_iff`,
  `Real.olverDirichletZero_zero_left`, `Real.strictMono_olverDirichletZero`,
  `Real.olverDirichletZero_lt_besselJOrderZero`,
  `Real.tendsto_besselJOrderZero_sub_olverDirichletZero`,
  `Real.ncard_olverDirichletZero_eq_floor`.
* `Real.ncard_besselJOrderZero_le_floor`,
  `Real.three_pi_div_four_lt_realBesselPhase_one_half_one`,
  `Real.not_exists_gt_neg_quarter_forall_le_realBesselPhase`.

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology Real

namespace Real

/-! ### Uniform Dirichlet phase lower bound and asymptotic sharpness -/

/-- **Uniform Liouville–Olver Prüfer phase lower bound for Bessel zeros**:
for every real order `ν ≥ 0` and positive index `k ≥ 1`,
`((k : ℝ) - 1 / 4) * π < Real.realBesselPhase ν (Real.besselJOrderZero ν k)`. -/
theorem lt_realBesselPhase_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) - 1 / 4) * π < realBesselPhase ν (besselJOrderZero ν k) := by
  set z_k := besselJOrderZero ν k
  have hz_k : ν < z_k := lt_besselJOrderZero hν hk
  have hmono := strictMonoOn_dirPruferTheta_sub_realBesselPhase hν
  have hle_lim : dirPruferTheta ν (z_k + 1) - realBesselPhase ν (z_k + 1) ≤ -3 * π / 4 :=
    ge_of_tendsto (tendsto_dirPruferTheta_sub_realBesselPhase hν) (by
      filter_upwards [eventually_ge_atTop (z_k + 1)] with z hz
      exact hmono.monotoneOn (hz_k.trans (by linarith)) (hz_k.trans (by linarith)) hz)
  have hlt : dirPruferTheta ν z_k - realBesselPhase ν z_k < -3 * π / 4 :=
    lt_of_lt_of_le (hmono hz_k (hz_k.trans (by linarith)) (by linarith)) hle_lim
  rw [dirPruferTheta_besselJOrderZero hν hk, Nat.cast_sub hk, Nat.cast_one] at hlt
  linarith

/-- Integer-order specialization of `Real.lt_realBesselPhase_besselJOrderZero`:
for every natural order `n : ℕ` and positive index `k ≥ 1`,
`((k : ℝ) - 1 / 4) * π < Real.besselPhase n (Real.besselJNatZero n k)`. -/
theorem lt_besselPhase_besselJNatZero (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) - 1 / 4) * π < besselPhase n (besselJNatZero n k) := by
  rw [besselPhase_eq_realBesselPhase, ← besselJOrderZero_natCast]
  exact lt_realBesselPhase_besselJOrderZero (Nat.cast_nonneg n) hk

/-- **Hethcote's order-`0` lower bound**: for every positive index `k ≥ 1`,
`((k : ℝ) - 1 / 4) * π < Real.besselJOrderZero 0 k`. -/
theorem lt_besselJOrderZero_zero {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) - 1 / 4) * π < besselJOrderZero 0 k := by
  have h := lt_realBesselPhase_besselJOrderZero le_rfl hk
  rwa [realBesselPhase_zero_left, max_eq_left
    (besselJOrderZero_pos (by norm_num) hk).le] at h

/-- **Asymptotic sharpness of the Dirichlet phase lower bound**: for every `ν ≥ 0`,
`(realBesselPhase ν (besselJOrderZero ν k) - (k - 1 / 4) * π) → 0` as `k → ∞`. -/
theorem tendsto_realBesselPhase_besselJOrderZero_sub {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun k : ℕ ↦ realBesselPhase ν (besselJOrderZero ν k) - ((k : ℝ) - 1 / 4) * π)
      atTop (𝓝 0) := by
  have hcomp : Tendsto (fun k : ℕ ↦ dirPruferTheta ν (besselJOrderZero ν k) -
      realBesselPhase ν (besselJOrderZero ν k)) atTop (𝓝 (-3 * π / 4)) :=
    ((tendsto_dirPruferTheta_sub_realBesselPhase hν).comp
      (tendsto_besselJOrderZero_atTop (by linarith))).congr fun _ ↦ rfl
  have hsub : Tendsto (fun k : ℕ ↦ -3 * π / 4 -
      (dirPruferTheta ν (besselJOrderZero ν k) -
        realBesselPhase ν (besselJOrderZero ν k))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -3 * π / 4)).sub hcomp
    rwa [sub_self] at h
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [dirPruferTheta_besselJOrderZero hν hk, Nat.cast_sub hk, Nat.cast_one]
  ring

/-! ### Phase inversion and Olver Dirichlet comparison zeros -/

/-- Exact inversion of `Real.realBesselPhase ν` on `[ν, ∞)`: for every `ν ≥ 0` and target phase
`y ≥ 0`, `x₀ := sInf {x : ℝ | ν ≤ x ∧ y ≤ realBesselPhase ν x}` is the unique point in `[ν, ∞)`
satisfying `realBesselPhase ν x₀ = y`. -/
theorem sInf_realBesselPhase_ge_spec {ν y : ℝ} (hν : 0 ≤ ν) (hy : 0 ≤ y) :
    ν ≤ sInf {x : ℝ | ν ≤ x ∧ y ≤ realBesselPhase ν x} ∧
      realBesselPhase ν (sInf {x : ℝ | ν ≤ x ∧ y ≤ realBesselPhase ν x}) = y := by
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp (tendsto_realBesselPhase_atTop hν)) y
  set X : ℝ := max ν M
  have hνX : ν ≤ X := le_max_left ν M
  have hyX : y ≤ realBesselPhase ν X := hM X (le_max_right ν M)
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hνX (continuous_realBesselPhase ν).continuousOn
    ⟨by rwa [realBesselPhase_self], hyX⟩
  let S : Set ℝ := {x : ℝ | ν ≤ x ∧ y ≤ realBesselPhase ν x}
  have hcS : c ∈ S := ⟨hc.1, hfc.ge⟩
  have hle : sInf S ≤ c := csInf_le ⟨ν, fun _ hx ↦ hx.1⟩ hcS
  have hge : c ≤ sInf S := le_csInf ⟨c, hcS⟩ fun x hx ↦
    ((strictMonoOn_realBesselPhase hν).le_iff_le hc.1 hx.1).mp (hfc.trans_le hx.2)
  have heq : sInf S = c := le_antisymm hle hge
  exact ⟨heq ▸ hc.1, heq.symm ▸ hfc⟩

/-- Olver's Dirichlet phase-comparison sequence: for `ν ≥ 0` and `k ≥ 1`,
`Real.olverDirichletZero ν k` is the unique `x ≥ ν` such that
`Real.realBesselPhase ν x = ((k : ℝ) - 1 / 4) * π` (`0` when `k = 0` or `ν < 0`). -/
def olverDirichletZero (ν : ℝ) (k : ℕ) : ℝ :=
  if 0 ≤ ν ∧ 1 ≤ k then sInf {x : ℝ | ν ≤ x ∧ ((k : ℝ) - 1 / 4) * π ≤ realBesselPhase ν x}
  else 0

/-- Unfolding formula for `Real.olverDirichletZero`. -/
lemma olverDirichletZero_def (ν : ℝ) (k : ℕ) :
    olverDirichletZero ν k =
      if 0 ≤ ν ∧ 1 ≤ k then sInf {x : ℝ | ν ≤ x ∧ ((k : ℝ) - 1 / 4) * π ≤ realBesselPhase ν x}
      else 0 := rfl

/-- Boundary value `Real.olverDirichletZero ν 0 = 0` at index `0`. -/
@[simp, grind =]
theorem olverDirichletZero_zero (ν : ℝ) : olverDirichletZero ν 0 = 0 := by
  simp [olverDirichletZero_def]

/-- Vanishing `Real.olverDirichletZero ν k = 0` for negative orders `ν < 0`. -/
@[simp, grind =]
theorem olverDirichletZero_of_lt_zero {ν : ℝ} (hν : ν < 0) (k : ℕ) :
    olverDirichletZero ν k = 0 := by
  rw [olverDirichletZero_def, ite_eq_right_iff]
  exact fun h ↦ absurd h.1 hν.not_ge

private lemma target_dirichlet_phase_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < ((k : ℝ) - 1 / 4) * π := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact mul_pos (by linarith) pi_pos

/-- Turning-point lower bound `ν ≤ Real.olverDirichletZero ν k` for `ν ≥ 0` and `k ≥ 1`. -/
theorem le_olverDirichletZero {ν : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) :
    ν ≤ olverDirichletZero ν k := by
  simp only [olverDirichletZero_def, hν, hk, and_self, ↓reduceIte]
  exact (sInf_realBesselPhase_ge_spec hν (target_dirichlet_phase_pos hk).le).1

/-- Exact phase evaluation
`Real.realBesselPhase ν (Real.olverDirichletZero ν k) = ((k : ℝ) - 1 / 4) * π`
for `ν ≥ 0` and `k ≥ 1`. -/
@[simp, grind =]
theorem realBesselPhase_olverDirichletZero {ν : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) :
    realBesselPhase ν (olverDirichletZero ν k) = ((k : ℝ) - 1 / 4) * π := by
  simp only [olverDirichletZero_def, hν, hk, and_self, ↓reduceIte]
  exact (sInf_realBesselPhase_ge_spec hν (target_dirichlet_phase_pos hk).le).2

/-- Strict turning-point lower bound `ν < Real.olverDirichletZero ν k` for `ν ≥ 0` and `k ≥ 1`. -/
theorem lt_olverDirichletZero {ν : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) :
    ν < olverDirichletZero ν k := by
  refine lt_of_le_of_ne (le_olverDirichletZero hν hk) fun heq ↦ ?_
  have hph := realBesselPhase_olverDirichletZero hν hk
  rw [← heq, realBesselPhase_self] at hph
  exact (target_dirichlet_phase_pos hk).ne hph

/-- Strict positivity `0 < Real.olverDirichletZero ν k` for `ν ≥ 0` and `k ≥ 1`. -/
theorem olverDirichletZero_pos {ν : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) :
    0 < olverDirichletZero ν k :=
  hν.trans_lt (lt_olverDirichletZero hν hk)

/-- Unique characterization of `Real.olverDirichletZero ν k` (`ν ≥ 0`, `k ≥ 1`) as the unique
`x ≥ ν` solving `Real.realBesselPhase ν x = ((k : ℝ) - 1 / 4) * π`. -/
theorem olverDirichletZero_eq_iff {ν : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) {x : ℝ} :
    olverDirichletZero ν k = x ↔ ν ≤ x ∧ realBesselPhase ν x = ((k : ℝ) - 1 / 4) * π := by
  refine ⟨fun h ↦ h ▸ ⟨le_olverDirichletZero hν hk, realBesselPhase_olverDirichletZero hν hk⟩,
    fun ⟨hx, hph⟩ ↦ (strictMonoOn_realBesselPhase hν).injOn (le_olverDirichletZero hν hk) hx ?_⟩
  rw [realBesselPhase_olverDirichletZero hν hk, hph]

/-- Closed form at order `0`: `Real.olverDirichletZero 0 k = ((k : ℝ) - 1 / 4) * π` for `k ≥ 1`. -/
@[simp, grind =]
theorem olverDirichletZero_zero_left {k : ℕ} (hk : 1 ≤ k) :
    olverDirichletZero 0 k = ((k : ℝ) - 1 / 4) * π := by
  rw [olverDirichletZero_eq_iff le_rfl hk]
  have hpos := (target_dirichlet_phase_pos hk).le
  exact ⟨hpos, realBesselPhase_zero_of_nonneg hpos⟩

/-- Strict monotonicity of `k ↦ Real.olverDirichletZero ν k` on `ℕ` for every `ν ≥ 0`. -/
theorem strictMono_olverDirichletZero {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMono (olverDirichletZero ν) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [olverDirichletZero_zero]
    exact olverDirichletZero_pos hν le_rfl
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hlt_ph : realBesselPhase ν (olverDirichletZero ν k) <
        realBesselPhase ν (olverDirichletZero ν (k + 1)) := by
      rw [realBesselPhase_olverDirichletZero hν hk1,
        realBesselPhase_olverDirichletZero hν (by omega)]
      push_cast; nlinarith [pi_pos]
    by_contra! hle
    exact hlt_ph.not_ge (monotone_realBesselPhase ν hle)

/-- **Uniform strict Olver comparison lower bound**: for every real order `ν ≥ 0` and `k ≥ 1`,
`Real.olverDirichletZero ν k < Real.besselJOrderZero ν k`. -/
theorem olverDirichletZero_lt_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) :
    olverDirichletZero ν k < besselJOrderZero ν k := by
  have hph : realBesselPhase ν (olverDirichletZero ν k) <
      realBesselPhase ν (besselJOrderZero ν k) := by
    rw [realBesselPhase_olverDirichletZero hν hk]
    exact lt_realBesselPhase_besselJOrderZero hν hk
  by_contra! hle
  exact hph.not_ge (monotone_realBesselPhase ν hle)

/-- Divergence `lim_{k → ∞} olverDirichletZero ν k = ∞` for every `ν ≥ 0`. -/
theorem tendsto_olverDirichletZero_atTop {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (olverDirichletZero ν) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  have hB : 0 ≤ max B ν := (le_max_right B ν).trans' hν
  set N := Nat.floor (realBesselPhase ν (max B ν) / π + 1 / 4) + 1
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk1 : 1 ≤ k := (Nat.succ_pos _).trans_le hk
  have hgt_ph : realBesselPhase ν (max B ν) < realBesselPhase ν (olverDirichletZero ν k) := by
    rw [realBesselPhase_olverDirichletZero hν hk1]
    have hlt_fl : realBesselPhase ν (max B ν) / π + 1 / 4 < (k : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hk)
    have hdiv : realBesselPhase ν (max B ν) / π < (k : ℝ) - 1 / 4 := by linarith
    exact (div_lt_iff₀ pi_pos).mp hdiv
  have hgt_x : max B ν < olverDirichletZero ν k := by
    by_contra! hle
    exact hgt_ph.not_ge (monotone_realBesselPhase ν hle)
  exact ((le_max_left B ν).trans_lt hgt_x).le

/-- Asymptotic convergence `besselJOrderZero ν k - olverDirichletZero ν k → 0` as `k → ∞`
for every real order `ν ≥ 0`. -/
theorem tendsto_besselJOrderZero_sub_olverDirichletZero {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun k : ℕ ↦ besselJOrderZero ν k - olverDirichletZero ν k) atTop (𝓝 0) := by
  have hph_diff := tendsto_realBesselPhase_besselJOrderZero_sub hν
  have hlin_z := (tendsto_realBesselPhase_sub_linear hν).comp
    (tendsto_besselJOrderZero_atTop (by linarith))
  have hlin_o := (tendsto_realBesselPhase_sub_linear hν).comp (tendsto_olverDirichletZero_atTop hν)
  have hcomb : Tendsto (fun k : ℕ ↦
      (realBesselPhase ν (besselJOrderZero ν k) - ((k : ℝ) - 1 / 4) * π) -
        (realBesselPhase ν (besselJOrderZero ν k) - (besselJOrderZero ν k - ν * π / 2)) +
        (realBesselPhase ν (olverDirichletZero ν k) - (olverDirichletZero ν k - ν * π / 2)))
      atTop (𝓝 0) := by
    simpa using (hph_diff.sub hlin_z).add hlin_o
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [realBesselPhase_olverDirichletZero hν hk]
  ring

/-- **Exact zero-counting identity for Olver Dirichlet comparison zeros**:
for every real order `ν ≥ 0` and radius `x`,
`{k : ℕ | 1 ≤ k ∧ olverDirichletZero ν k ≤ x}.ncard = ⌊realBesselPhase ν x / π + 1 / 4⌋₊`. -/
theorem ncard_olverDirichletZero_eq_floor {ν x : ℝ} (hν : 0 ≤ ν) :
    {k : ℕ | 1 ≤ k ∧ olverDirichletZero ν k ≤ x}.ncard =
      Nat.floor (realBesselPhase ν x / π + 1 / 4) := by
  set M := Nat.floor (realBesselPhase ν x / π + 1 / 4)
  have hset : {k : ℕ | 1 ≤ k ∧ olverDirichletZero ν k ≤ x} = ↑(Finset.Icc 1 M) := by
    ext k
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨fun ⟨hk1, hkx⟩ ↦ ⟨hk1, ?_⟩, fun ⟨hk1, hkM⟩ ↦ ⟨hk1, ?_⟩⟩
    · have hph_le : ((k : ℝ) - 1 / 4) * π ≤ realBesselPhase ν x := by
        rw [← realBesselPhase_olverDirichletZero hν hk1]
        exact monotone_realBesselPhase ν hkx
      exact Nat.le_floor (by linarith [(le_div_iff₀ pi_pos).mpr hph_le])
    · have hnn : 0 ≤ realBesselPhase ν x / π + 1 / 4 := by
        have h := realBesselPhase_nonneg ν x; positivity
      have hk_le : (k : ℝ) ≤ realBesselPhase ν x / π + 1 / 4 :=
        (Nat.le_floor_iff hnn).mp hkM
      have hph_le : realBesselPhase ν (olverDirichletZero ν k) ≤ realBesselPhase ν x := by
        rw [realBesselPhase_olverDirichletZero hν hk1]
        exact (le_div_iff₀ pi_pos).mp (by linarith)
      have hνx : ν ≤ x := by
        by_contra! hlt
        rw [realBesselPhase_of_le hlt.le, realBesselPhase_olverDirichletZero hν hk1] at hph_le
        exact (target_dirichlet_phase_pos hk1).not_ge hph_le
      exact ((strictMonoOn_realBesselPhase hν).le_iff_le (le_olverDirichletZero hν hk1) hνx).mp
        hph_le
  rw [hset, ncard_coe_finset, Nat.card_Icc]
  omega

/-! ### Uniform zero-counting bound and spherical witnesses -/

/-- **Uniform non-asymptotic Bessel zero-counting upper bound**:
for every real order `ν ≥ 0` and radius `x`, the number of positive zeros `j_{ν, k} ≤ x`
satisfies `{k | 1 ≤ k ∧ besselJOrderZero ν k ≤ x}.ncard ≤ ⌊realBesselPhase ν x / π + 1 / 4⌋₊`. -/
theorem ncard_besselJOrderZero_le_floor {ν x : ℝ} (hν : 0 ≤ ν) :
    {k : ℕ | 1 ≤ k ∧ besselJOrderZero ν k ≤ x}.ncard ≤
      Nat.floor (realBesselPhase ν x / π + 1 / 4) := by
  rw [← ncard_olverDirichletZero_eq_floor (x := x) hν]
  have hfin : {k : ℕ | 1 ≤ k ∧ olverDirichletZero ν k ≤ x}.Finite := by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_olverDirichletZero_atTop hν)) (x + 1)
    exact (Finset.finite_toSet (Finset.range N)).subset fun k hk ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (by
        by_contra! hge; linarith [hk.2, hN k hge]))
  exact ncard_le_ncard
    (fun k ⟨hk1, hkx⟩ ↦ ⟨hk1, (olverDirichletZero_lt_besselJOrderZero hν hk1).le.trans hkx⟩) hfin

/-- Concrete positive witness at spherical order `ν = 1 / 2`, `k = 1`:
`3 * π / 4 < Real.realBesselPhase (1 / 2) (Real.besselJOrderZero (1 / 2) 1)`. -/
theorem three_pi_div_four_lt_realBesselPhase_one_half_one :
    3 * π / 4 < realBesselPhase (1 / 2) (besselJOrderZero (1 / 2) 1) := by
  have h := lt_realBesselPhase_besselJOrderZero (ν := 1 / 2) (k := 1) (by norm_num) le_rfl
  linarith

/-- **Optimality of the `-1 / 4` phase constant** (negative witness): there does not exist any
constant `c > -1 / 4` such that
`((k : ℝ) + c) * π ≤ realBesselPhase (1 / 2) (besselJOrderZero (1 / 2) k)` holds for all `k ≥ 1`. -/
theorem not_exists_gt_neg_quarter_forall_le_realBesselPhase :
    ¬∃ c : ℝ, -1 / 4 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) + c) * π ≤ realBesselPhase (1 / 2) (besselJOrderZero (1 / 2) k) := by
  rintro ⟨c, hc, hbound⟩
  have hpos : 0 < (c + 1 / 4) * π := mul_pos (by linarith) pi_pos
  have hlim := tendsto_realBesselPhase_besselJOrderZero_sub (ν := 1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) ((c + 1 / 4) * π) hpos
  set k := max K 1
  have hk_dist := hK k (le_max_left K 1)
  rw [Real.dist_eq, sub_zero] at hk_dist
  linarith [(abs_lt.mp hk_dist).2, hbound k (le_max_right K 1)]

end Real

end
