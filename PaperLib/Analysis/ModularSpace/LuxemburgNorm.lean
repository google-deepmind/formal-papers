module

public import PaperLib.Analysis.ModularSpace.Basic
public import PaperLib.Analysis.ModularSpace.Instances

import Mathlib.Analysis.Convex.Continuous

/-!
# Luxemburg Norm and Homogeneous Luxemburg F-Gauges on Modular Vector Spaces

This module develops the Luxemburg gauge norm `FunctionModular.luxemburgNorm` and the
`k`-homogeneous Luxemburg `F`-gauge `FunctionModular.luxemburgFGauge` natively on extended-real
Nakano–Musielak function modulars `ρ : FunctionModular 𝕜 Y` over `RCLike` scalar fields `𝕜`.

For any `FunctionModular 𝕜 Y`, `ρ.luxemburgNorm` is nonnegative, vanishes at `0`, is finite on
`ρ.space`, commutes with `ρ.restrictSpace`, and is absolutely `1`-homogeneous over `𝕜`. When
`[ρ.IsConvex]`, `ρ.luxemburgNorm` satisfies strict unit-ball modular dominance, definiteness on
`ρ.space`, and the triangle inequality on `ρ.space` without assuming finite-valuedness or the
Fatou property. Under either `ρ.HasFatouProperty` or ray finiteness, unit-sphere attainment holds
and yields the closed threshold equivalence `ρ.luxemburgNorm u ≤ κ ↔ ρ (κ⁻¹ • u) ≤ 1`. For
`0 < k`, `ρ.luxemburgFGauge k u = (ρ.luxemburgNorm u) ^ k` is `k`-homogeneous and subadditive on
`ρ.space` for `0 < k ≤ 1`. Explicit evaluations on `normModular`, `powerNormModular`,
`expOrliczSeqModular`, and `nakanoVarSeqModular` and sharpness witnesses for `k ∉ (0, 1]`
complete the theory.

## Main declarations

* `FunctionModular.luxemburgNorm`, `FunctionModular.exists_pos_inv_smul_le_one`,
  `FunctionModular.luxemburgNorm_smul`, `FunctionModular.modular_le_luxemburgNorm_of_lt_one`,
  `FunctionModular.luxemburgNorm_eq_zero_iff`, `FunctionModular.luxemburgNorm_add_le`.
* `FunctionModular.HasFatouProperty.luxemburgNorm_le_iff`,
  `FunctionModular.continuous_smul_of_ne_top`, `FunctionModular.luxemburgNorm_le_iff_of_ne_top`.
* `FunctionModular.luxemburgFGauge`, `FunctionModular.luxemburgFGauge_eq_luxemburgNorm_rpow`,
  `FunctionModular.luxemburgFGauge_smul`, `FunctionModular.luxemburgFGauge_eq_zero_iff`,
  `FunctionModular.luxemburgFGauge_add_le`.
* `FunctionModular.luxemburgNorm_normModular`, `FunctionModular.luxemburgNorm_powerNormModular`,
  `FunctionModular.luxemburgNorm_expOrliczSeqModular_single`,
  `FunctionModular.luxemburgNorm_nakanoVarSeqModular_single`,
  `FunctionModular.luxemburgNorm_nakanoVarSeqModular_const_one`,
  `FunctionModular.not_subadditive_luxemburgFGauge_two`,
  `FunctionModular.luxemburgFGauge_normModular_zero_zero`,
  `FunctionModular.luxemburgFGauge_normModular_neg_one_one`.

## References

* Abderrahman Baza, Mohamed Rossafi, Arul Joseph Gnanaprakasam, *Stability of quadratic
  functional equation in modular spaces*, arXiv:2505.07822 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace FunctionModular

/-! ### Luxemburg Norm of a Function Modular -/

section LuxemburgNorm

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- The Luxemburg gauge norm `inf {r : ℝ | 0 < r ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1}`
attached to a function modular `ρ : FunctionModular 𝕜 Y`. -/
noncomputable def luxemburgNorm (ρ : FunctionModular 𝕜 Y) (u : Y) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1}

/-- Definitional unfolding of `FunctionModular.luxemburgNorm`. -/
theorem luxemburgNorm_def (ρ : FunctionModular 𝕜 Y) (u : Y) :
    ρ.luxemburgNorm u = sInf {r : ℝ | 0 < r ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1} := by
  rfl

/-- `ρ.luxemburgNorm u` is nonnegative for every `u : Y`. -/
theorem luxemburgNorm_nonneg (ρ : FunctionModular 𝕜 Y) (u : Y) : 0 ≤ ρ.luxemburgNorm u :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Any `r > 0` with `ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1` bounds `ρ.luxemburgNorm u` above. -/
theorem luxemburgNorm_le_of_le_one (ρ : FunctionModular 𝕜 Y) {u : Y} {r : ℝ} (hr : 0 < r)
    (h : ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1) : ρ.luxemburgNorm u ≤ r :=
  csInf_le ⟨0, fun _ h' ↦ h'.1.le⟩ ⟨hr, h⟩

/-- Every `u ∈ ρ.space` admits `r > 0` with `ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1`. -/
theorem exists_pos_inv_smul_le_one (ρ : FunctionModular 𝕜 Y) {u : Y} (hu : u ∈ ρ.space) :
    ∃ r : ℝ, 0 < r ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1 := by
  rcases Metric.mem_nhds_iff.1
      ((ENNReal.tendsto_nhds_zero.1 (ρ.mem_space_iff_real.1 hu)) 1 one_pos) with ⟨δ, hδ, hball⟩
  refine ⟨2 / δ, div_pos two_pos hδ, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, inv_div, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

/-- Strict threshold implication on `ρ.space`: `ρ.luxemburgNorm u < κ` implies
`ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1`. -/
theorem inv_smul_le_one_of_luxemburgNorm_lt (ρ : FunctionModular 𝕜 Y) {u : Y}
    (hu : u ∈ ρ.space) {κ : ℝ} (hlt : ρ.luxemburgNorm u < κ) :
    ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1 := by
  have hκ : 0 < κ := (ρ.luxemburgNorm_nonneg u).trans_lt hlt
  have hSne : {r : ℝ | 0 < r ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1}.Nonempty :=
    ρ.exists_pos_inv_smul_le_one hu
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hSne hlt
  exact (ρ.mono_smul (inv_nonneg.2 hκ.le) ((inv_le_inv₀ hκ hr.1).2 hrlt.le) u).trans hr.2

/-- The Luxemburg gauge of `0` vanishes for every function modular `ρ`. -/
@[simp, grind =]
theorem luxemburgNorm_zero (ρ : FunctionModular 𝕜 Y) : ρ.luxemburgNorm 0 = 0 :=
  le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]
      exact ρ.luxemburgNorm_le_of_le_one hε (by simp))
    (ρ.luxemburgNorm_nonneg 0)

private lemma inv_smul_smul_eq (ρ : FunctionModular 𝕜 Y) (c : 𝕜) {r : ℝ} (hr : 0 < r) (u : Y) :
    ρ ((RCLike.ofReal r⁻¹ : 𝕜) • (c • u)) = ρ ((RCLike.ofReal (r / ‖c‖)⁻¹ : 𝕜) • u) := by
  rw [smul_smul, ρ.map_smul_eq_ofReal_norm, norm_mul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.2 hr), inv_div, div_eq_inv_mul]

/-- Absolute `1`-homogeneity of `luxemburgNorm` for any function modular `ρ`:
`ρ.luxemburgNorm (c • u) = ‖c‖ * ρ.luxemburgNorm u`. -/
theorem luxemburgNorm_smul (ρ : FunctionModular 𝕜 Y) (c : 𝕜) (u : Y) :
    ρ.luxemburgNorm (c • u) = ‖c‖ * ρ.luxemburgNorm u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    set Su : Set ℝ := {r : ℝ | 0 < r ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1}
    set Scu : Set ℝ := {r : ℝ | 0 < r ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • (c • u)) ≤ 1}
    have hmul : ∀ s : ℝ, 0 < s →
        ρ ((RCLike.ofReal (‖c‖ * s)⁻¹ : 𝕜) • (c • u)) = ρ ((RCLike.ofReal s⁻¹ : 𝕜) • u) :=
      fun s hs ↦ by
        simpa [mul_div_cancel_left₀ s hcpos.ne'] using inv_smul_smul_eq ρ c (mul_pos hcpos hs) u
    by_cases hSne : Su.Nonempty
    · obtain ⟨s₀, hs₀, hmod₀⟩ := hSne
      have hScune : Scu.Nonempty := ⟨‖c‖ * s₀, mul_pos hcpos hs₀, (hmul s₀ hs₀).trans_le hmod₀⟩
      refine le_antisymm ?_ ?_
      · rw [luxemburgNorm_def, luxemburgNorm_def, ← div_le_iff₀' hcpos]
        refine le_csInf ⟨s₀, hs₀, hmod₀⟩ fun s hs ↦ (div_le_iff₀' hcpos).2 ?_
        exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨mul_pos hcpos hs.1, (hmul s hs.1).trans_le hs.2⟩
      · rw [luxemburgNorm_def, luxemburgNorm_def]
        refine le_csInf hScune fun r hr ↦ (le_div_iff₀' hcpos).1 ?_
        exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩
          ⟨div_pos hr.1 hcpos, (inv_smul_smul_eq ρ c hr.1 u).symm.trans_le hr.2⟩
    · have hScu_empty : Scu = ∅ := Set.eq_empty_iff_forall_notMem.2 fun r hr ↦
        hSne ⟨r / ‖c‖, div_pos hr.1 hcpos, (inv_smul_smul_eq ρ c hr.1 u).symm.trans_le hr.2⟩
      rw [Set.not_nonempty_iff_eq_empty] at hSne
      change sInf Scu = ‖c‖ * sInf Su
      rw [hSne, hScu_empty, Real.sInf_empty, mul_zero]

/-- Symmetry under negation: `ρ.luxemburgNorm (-u) = ρ.luxemburgNorm u`. -/
@[simp, grind =]
theorem luxemburgNorm_neg (ρ : FunctionModular 𝕜 Y) (u : Y) :
    ρ.luxemburgNorm (-u) = ρ.luxemburgNorm u := by
  rw [← neg_one_smul 𝕜 u, ρ.luxemburgNorm_smul, norm_neg, norm_one, one_mul]

/-- Restricting `ρ` to `ρ.space` preserves the Luxemburg gauge identically. -/
@[simp, grind =]
theorem luxemburgNorm_restrictSpace (ρ : FunctionModular 𝕜 Y) (u : ρ.space) :
    ρ.restrictSpace.luxemburgNorm u = ρ.luxemburgNorm u.val := by
  rfl

/-- Strict unit-ball modular dominance for any convex function modular `ρ`: if `u ∈ ρ.space`
and `ρ.luxemburgNorm u < 1`, then `ρ u ≤ ENNReal.ofReal (ρ.luxemburgNorm u)`. -/
theorem modular_le_luxemburgNorm_of_lt_one (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y}
    (hu : u ∈ ρ.space) (hlt : ρ.luxemburgNorm u < 1) :
    ρ u ≤ ENNReal.ofReal (ρ.luxemburgNorm u) := by
  set L : ℝ := ρ.luxemburgNorm u
  set δ : ℝ := (1 - L) / 2
  have hδ : 0 < δ := half_pos (sub_pos.2 hlt)
  let a : ℕ → ℝ := fun n ↦ L + δ * (1 / ((n : ℝ) + 1))
  have ha_lim : Filter.Tendsto (fun n ↦ ENNReal.ofReal (a n)) Filter.atTop
      (𝓝 (ENNReal.ofReal L)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ δ * (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := δ)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    exact (ENNReal.continuous_ofReal.tendsto L).comp
      (by simpa only [a, add_zero] using (tendsto_const_nhds (x := L)).add h0)
  refine ge_of_tendsto' ha_lim fun n ↦ ?_
  have hpos_div : 0 < δ * (1 / ((n : ℝ) + 1)) :=
    mul_pos hδ (one_div_pos.2 (Nat.cast_add_one_pos n))
  have hLn : L < a n := lt_add_of_pos_right L hpos_div
  have han1 : a n < 1 := by
    have hle : δ * (1 / ((n : ℝ) + 1)) ≤ δ * 1 :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le one_pos
        (by exact_mod_cast Nat.le_add_left 1 n) |>.trans_eq (div_one 1)) hδ.le
    dsimp only [a, δ] at hle ⊢; linarith
  have ha_pos : 0 < a n := (ρ.luxemburgNorm_nonneg u).trans_lt hLn
  have hu_eq : (RCLike.ofReal (a n) : 𝕜) • ((RCLike.ofReal (a n)⁻¹ : 𝕜) • u) = u := by
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ ha_pos.ne', map_one, one_smul]
  have hnorm : ‖(RCLike.ofReal (a n) : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, abs_of_pos ha_pos]; exact han1.le
  calc
    ρ u = ρ ((RCLike.ofReal (a n) : 𝕜) • ((RCLike.ofReal (a n)⁻¹ : 𝕜) • u)) :=
      congrArg ρ hu_eq.symm
    _ ≤ ENNReal.ofReal ‖(RCLike.ofReal (a n) : 𝕜)‖ * ρ ((RCLike.ofReal (a n)⁻¹ : 𝕜) • u) :=
      ρ.map_smul_le_of_norm_le_one hnorm _
    _ ≤ ENNReal.ofReal (a n) * 1 := by
      rw [RCLike.norm_ofReal, abs_of_pos ha_pos]
      exact mul_le_mul_right (ρ.inv_smul_le_one_of_luxemburgNorm_lt hu hLn) _
    _ = ENNReal.ofReal (a n) := mul_one _

/-- Definiteness of `luxemburgNorm` on `ρ.space` for any convex function modular `ρ`:
`ρ.luxemburgNorm u = 0 ↔ u = 0`. -/
theorem luxemburgNorm_eq_zero_iff (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y}
    (hu : u ∈ ρ.space) : ρ.luxemburgNorm u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact ρ.luxemburgNorm_zero⟩
  have hle := ρ.modular_le_luxemburgNorm_of_lt_one hu (h0 ▸ zero_lt_one)
  rwa [h0, ENNReal.ofReal_zero, nonpos_iff_eq_zero, ρ.map_eq_zero_iff] at hle

/-- Strict positivity of `luxemburgNorm` on `ρ.space` for any convex function modular `ρ`:
`0 < ρ.luxemburgNorm u ↔ u ≠ 0`. -/
theorem luxemburgNorm_pos_iff (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y}
    (hu : u ∈ ρ.space) : 0 < ρ.luxemburgNorm u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, ρ.luxemburgNorm_eq_zero_iff hu]
  exact and_iff_right (ρ.luxemburgNorm_nonneg u)

private lemma inv_add_smul_add_le_one (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u v : Y}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hu : ρ ((RCLike.ofReal r₁⁻¹ : 𝕜) • u) ≤ 1) (hv : ρ ((RCLike.ofReal r₂⁻¹ : 𝕜) • v) ≤ 1) :
    ρ ((RCLike.ofReal (r₁ + r₂)⁻¹ : 𝕜) • (u + v)) ≤ 1 := by
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have hα : 0 ≤ r₁ / (r₁ + r₂) := div_nonneg hr₁.le hsum.le
  have hβ : 0 ≤ r₂ / (r₁ + r₂) := div_nonneg hr₂.le hsum.le
  have hαβ : r₁ / (r₁ + r₂) + r₂ / (r₁ + r₂) = 1 := by rw [← add_div, div_self hsum.ne']
  have hdecomp : (RCLike.ofReal (r₁ + r₂)⁻¹ : 𝕜) • (u + v) =
      (RCLike.ofReal (r₁ / (r₁ + r₂)) : 𝕜) • ((RCLike.ofReal r₁⁻¹ : 𝕜) • u) +
        (RCLike.ofReal (r₂ / (r₁ + r₂)) : 𝕜) • ((RCLike.ofReal r₂⁻¹ : 𝕜) • v) := by
    rw [smul_add, smul_smul, smul_smul, ← map_mul, ← map_mul, div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ hr₁.ne', one_mul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hr₂.ne',
      one_mul]
  rw [hdecomp]
  calc
    ρ ((RCLike.ofReal (r₁ / (r₁ + r₂)) : 𝕜) • ((RCLike.ofReal r₁⁻¹ : 𝕜) • u) +
        (RCLike.ofReal (r₂ / (r₁ + r₂)) : 𝕜) • ((RCLike.ofReal r₂⁻¹ : 𝕜) • v)) ≤
        ENNReal.ofReal (r₁ / (r₁ + r₂)) * ρ ((RCLike.ofReal r₁⁻¹ : 𝕜) • u) +
          ENNReal.ofReal (r₂ / (r₁ + r₂)) * ρ ((RCLike.ofReal r₂⁻¹ : 𝕜) • v) :=
      ρ.map_smul_add_le_convex hα hβ hαβ _ _
    _ ≤ ENNReal.ofReal (r₁ / (r₁ + r₂)) * 1 + ENNReal.ofReal (r₂ / (r₁ + r₂)) * 1 :=
      add_le_add (mul_le_mul_right hu _) (mul_le_mul_right hv _)
    _ = 1 := by rw [mul_one, mul_one, ← ENNReal.ofReal_add hα hβ, hαβ, ENNReal.ofReal_one]

/-- Triangle inequality for `luxemburgNorm` on `ρ.space` for any convex function modular `ρ`:
`ρ.luxemburgNorm (u + v) ≤ ρ.luxemburgNorm u + ρ.luxemburgNorm v`. -/
theorem luxemburgNorm_add_le (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u v : Y}
    (hu : u ∈ ρ.space) (hv : v ∈ ρ.space) :
    ρ.luxemburgNorm (u + v) ≤ ρ.luxemburgNorm u + ρ.luxemburgNorm v := by
  have h1 : ∀ r₂ ∈ {r : ℝ | 0 < r ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • v) ≤ 1},
      ρ.luxemburgNorm (u + v) - r₂ ≤ ρ.luxemburgNorm u := fun r₂ hr₂ ↦
    le_csInf (ρ.exists_pos_inv_smul_le_one hu) fun r₁ hr₁ ↦ sub_le_iff_le_add.2 <|
      ρ.luxemburgNorm_le_of_le_one (add_pos hr₁.1 hr₂.1)
        (inv_add_smul_add_le_one ρ hr₁.1 hr₂.1 hr₁.2 hr₂.2)
  have h2 : ρ.luxemburgNorm (u + v) - ρ.luxemburgNorm u ≤ ρ.luxemburgNorm v :=
    le_csInf (ρ.exists_pos_inv_smul_le_one hv) fun r₂ hr₂ ↦ sub_le_comm.1 (h1 r₂ hr₂)
  linarith

/-- Difference triangle inequality for `luxemburgNorm` on `ρ.space` for any convex modular `ρ`. -/
theorem luxemburgNorm_sub_le (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u v : Y}
    (hu : u ∈ ρ.space) (hv : v ∈ ρ.space) :
    ρ.luxemburgNorm (u - v) ≤ ρ.luxemburgNorm u + ρ.luxemburgNorm v := by
  rw [sub_eq_add_neg, ← ρ.luxemburgNorm_neg v]
  exact ρ.luxemburgNorm_add_le hu (ρ.space.neg_mem hv)

/-! ### Closed Threshold Equivalence Under Fatou or Ray Finiteness -/

/-- Attainment of the unit-ball modular bound under `HasFatouProperty`: if `u ∈ ρ.space` and
`0 < ρ.luxemburgNorm u`, then `ρ ((RCLike.ofReal (ρ.luxemburgNorm u)⁻¹ : 𝕜) • u) ≤ 1`. -/
theorem HasFatouProperty.le_one_of_luxemburgNorm_pos {ρ : FunctionModular 𝕜 Y}
    (hF : ρ.HasFatouProperty) {u : Y} (hu : u ∈ ρ.space) (hpos : 0 < ρ.luxemburgNorm u) :
    ρ ((RCLike.ofReal (ρ.luxemburgNorm u)⁻¹ : 𝕜) • u) ≤ 1 := by
  set L : ℝ := ρ.luxemburgNorm u
  let a : ℕ → ℝ := fun n ↦ L + 1 / ((n : ℝ) + 1)
  have ha_lim : Filter.Tendsto (fun n : ℕ ↦ (a n)⁻¹ - L⁻¹) Filter.atTop (𝓝 0) := by
    have hL : Filter.Tendsto a Filter.atTop (𝓝 L) := by
      simpa only [a, add_zero] using
        (tendsto_const_nhds (x := L)).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_self] using (hL.inv₀ hpos.ne').sub_const L⁻¹
  have htend : ρ.Tendsto (fun n ↦ (RCLike.ofReal (a n)⁻¹ : 𝕜) • u) Filter.atTop
      ((RCLike.ofReal L⁻¹ : 𝕜) • u) :=
    ρ.tendsto_iff.2 (((ρ.mem_space_iff_real.1 hu).comp ha_lim).congr fun n ↦ by
      simp only [Function.comp_def, ← sub_smul, map_sub])
  exact hF.le_of_eventually_le (fun _ ↦ ρ.space.smul_mem _ hu) (ρ.space.smul_mem _ hu) htend
    (Filter.Eventually.of_forall fun n ↦ ρ.inv_smul_le_one_of_luxemburgNorm_lt hu
      (lt_add_of_pos_right L (one_div_pos.2 (Nat.cast_add_one_pos n))))

/-- Closed threshold equivalence for `luxemburgNorm` under `HasFatouProperty`: for `u ∈ ρ.space`
and `0 < κ`, `ρ.luxemburgNorm u ≤ κ ↔ ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1`. -/
theorem HasFatouProperty.luxemburgNorm_le_iff {ρ : FunctionModular 𝕜 Y}
    (hF : ρ.HasFatouProperty) {u : Y} (hu : u ∈ ρ.space) {κ : ℝ} (hκ : 0 < κ) :
    ρ.luxemburgNorm u ≤ κ ↔ ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1 :=
  ⟨fun hle ↦ (eq_or_lt_of_le hle).elim
      (fun h ↦ h ▸ hF.le_one_of_luxemburgNorm_pos hu (h.symm ▸ hκ))
      (ρ.inv_smul_le_one_of_luxemburgNorm_lt hu),
    ρ.luxemburgNorm_le_of_le_one hκ⟩

/-- Closed unit-ball modular dominance under `HasFatouProperty`: for a convex modular `ρ` and
`u ∈ ρ.space`, `ρ.luxemburgNorm u ≤ 1` implies `ρ u ≤ ENNReal.ofReal (ρ.luxemburgNorm u)`. -/
theorem HasFatouProperty.modular_le_luxemburgNorm {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex]
    (hF : ρ.HasFatouProperty) {u : Y} (hu : u ∈ ρ.space) (hle : ρ.luxemburgNorm u ≤ 1) :
    ρ u ≤ ENNReal.ofReal (ρ.luxemburgNorm u) :=
  (eq_or_lt_of_le hle).elim
    (fun h1 ↦ by
      simpa only [h1, ENNReal.ofReal_one, inv_one, map_one, one_smul] using
        hF.le_one_of_luxemburgNorm_pos hu (h1.symm ▸ one_pos))
    (ρ.modular_le_luxemburgNorm_of_lt_one hu)

private lemma convexOn_toReal_smul (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y}
    (hfin : ∀ t : ℝ, ρ ((RCLike.ofReal t : 𝕜) • u) ≠ ⊤) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (ρ ((RCLike.ofReal t : 𝕜) • u)).toReal) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hvec : (RCLike.ofReal (a * t₁ + b * t₂) : 𝕜) • u =
      (RCLike.ofReal a : 𝕜) • ((RCLike.ofReal t₁ : 𝕜) • u) +
        (RCLike.ofReal b : 𝕜) • ((RCLike.ofReal t₂ : 𝕜) • u) := by
    rw [RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_mul, add_smul, smul_smul, smul_smul]
  have hle := ρ.map_smul_add_le_convex ha hb hab
    ((RCLike.ofReal t₁ : 𝕜) • u) ((RCLike.ofReal t₂ : 𝕜) • u)
  have h₁ : ENNReal.ofReal a * ρ ((RCLike.ofReal t₁ : 𝕜) • u) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin t₁)
  have h₂ : ENNReal.ofReal b * ρ ((RCLike.ofReal t₂ : 𝕜) • u) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin t₂)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) (hvec ▸ hle)
  rwa [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at hreal

/-- Along any finite ray of a convex modular `ρ`, `t ↦ (ρ ((RCLike.ofReal t : 𝕜) • u)).toReal`
is continuous on `ℝ`. -/
theorem continuous_toReal_smul (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y}
    (hfin : ∀ t : ℝ, ρ ((RCLike.ofReal t : 𝕜) • u) ≠ ⊤) :
    Continuous (fun t : ℝ ↦ (ρ ((RCLike.ofReal t : 𝕜) • u)).toReal) :=
  continuousOn_univ.1 ((convexOn_toReal_smul ρ hfin).continuousOn isOpen_univ)

/-- Along any finite ray of a convex modular `ρ`, `t ↦ ρ ((RCLike.ofReal t : 𝕜) • u)` is
continuous from `ℝ` to `ℝ≥0∞`. -/
theorem continuous_smul_of_ne_top (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y}
    (hfin : ∀ t : ℝ, ρ ((RCLike.ofReal t : 𝕜) • u) ≠ ⊤) :
    Continuous (fun t : ℝ ↦ ρ ((RCLike.ofReal t : 𝕜) • u)) :=
  (ENNReal.continuous_ofReal.comp (ρ.continuous_toReal_smul hfin)).congr fun t ↦
    ENNReal.ofReal_toReal (hfin t)

/-- Attainment of the unit-ball modular bound along any finite ray of a convex modular `ρ`. -/
theorem le_one_of_luxemburgNorm_pos_of_ne_top (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y}
    (hfin : ∀ t : ℝ, ρ ((RCLike.ofReal t : 𝕜) • u) ≠ ⊤) (hpos : 0 < ρ.luxemburgNorm u) :
    ρ ((RCLike.ofReal (ρ.luxemburgNorm u)⁻¹ : 𝕜) • u) ≤ 1 := by
  have hu : u ∈ ρ.space := ρ.mem_space_of_ne_top (by simpa using hfin 1)
  set L : ℝ := ρ.luxemburgNorm u
  let a : ℕ → ℝ := fun n ↦ L + 1 / ((n : ℝ) + 1)
  have hL : Filter.Tendsto a Filter.atTop (𝓝 L) := by
    simpa only [a, add_zero] using
      (tendsto_const_nhds (x := L)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto (((ρ.continuous_smul_of_ne_top hfin).tendsto L⁻¹).comp (hL.inv₀ hpos.ne'))
    (Filter.Eventually.of_forall fun n ↦ ρ.inv_smul_le_one_of_luxemburgNorm_lt hu
      (lt_add_of_pos_right L (one_div_pos.2 (Nat.cast_add_one_pos n))))

/-- Closed threshold equivalence along any finite ray of a convex modular `ρ`: for `0 < κ`,
`ρ.luxemburgNorm u ≤ κ ↔ ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1`. -/
theorem luxemburgNorm_le_iff_of_ne_top (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y}
    (hfin : ∀ t : ℝ, ρ ((RCLike.ofReal t : 𝕜) • u) ≠ ⊤) {κ : ℝ} (hκ : 0 < κ) :
    ρ.luxemburgNorm u ≤ κ ↔ ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1 := by
  have hu : u ∈ ρ.space := ρ.mem_space_of_ne_top (by simpa using hfin 1)
  exact ⟨fun hle ↦ (eq_or_lt_of_le hle).elim
      (fun h ↦ h ▸ ρ.le_one_of_luxemburgNorm_pos_of_ne_top hfin (h.symm ▸ hκ))
      (ρ.inv_smul_le_one_of_luxemburgNorm_lt hu),
    ρ.luxemburgNorm_le_of_le_one hκ⟩

/-- Closed unit-ball modular dominance along any finite ray of a convex modular `ρ`:
`ρ.luxemburgNorm u ≤ 1 → ρ u ≤ ENNReal.ofReal (ρ.luxemburgNorm u)`. -/
theorem modular_le_luxemburgNorm_of_ne_top (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y}
    (hfin : ∀ t : ℝ, ρ ((RCLike.ofReal t : 𝕜) • u) ≠ ⊤) (hle : ρ.luxemburgNorm u ≤ 1) :
    ρ u ≤ ENNReal.ofReal (ρ.luxemburgNorm u) := by
  have hu : u ∈ ρ.space := ρ.mem_space_of_ne_top (by simpa using hfin 1)
  exact (eq_or_lt_of_le hle).elim
    (fun h1 ↦ by
      simpa only [h1, ENNReal.ofReal_one, inv_one, map_one, one_smul] using
        ρ.le_one_of_luxemburgNorm_pos_of_ne_top hfin (h1.symm ▸ one_pos))
    (ρ.modular_le_luxemburgNorm_of_lt_one hu)

end LuxemburgNorm

/-! ### The `k`-Homogeneous Luxemburg `F`-Gauge -/

section LuxemburgFGauge

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- The `k`-homogeneous Luxemburg `F`-gauge
`inf {s : ℝ | 0 < s ∧ ∃ r : ℝ, 0 < r ∧ s = r ^ k ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1}`
attached to `ρ : FunctionModular 𝕜 Y` and real exponent `k`. -/
noncomputable def luxemburgFGauge (ρ : FunctionModular 𝕜 Y) (k : ℝ) (u : Y) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ ∃ r : ℝ, 0 < r ∧ s = r ^ k ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1}

/-- Definitional unfolding of `FunctionModular.luxemburgFGauge`. -/
theorem luxemburgFGauge_def (ρ : FunctionModular 𝕜 Y) (k : ℝ) (u : Y) :
    ρ.luxemburgFGauge k u =
      sInf {s : ℝ | 0 < s ∧ ∃ r : ℝ, 0 < r ∧ s = r ^ k ∧
        ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1} := by
  rfl

/-- `ρ.luxemburgFGauge k u` is nonnegative for all `k : ℝ` and `u : Y`. -/
theorem luxemburgFGauge_nonneg (ρ : FunctionModular 𝕜 Y) (k : ℝ) (u : Y) :
    0 ≤ ρ.luxemburgFGauge k u :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- At `k = 1`, `luxemburgFGauge` coincides identically with `luxemburgNorm`. -/
@[simp, grind =]
theorem luxemburgFGauge_one (ρ : FunctionModular 𝕜 Y) (u : Y) :
    ρ.luxemburgFGauge 1 u = ρ.luxemburgNorm u := by
  rw [luxemburgFGauge_def, luxemburgNorm_def]
  congr 1; ext s
  exact ⟨fun ⟨_, r, hr, hs, hρ⟩ ↦ (Real.rpow_one r ▸ hs) ▸ ⟨hr, hρ⟩,
    fun ⟨hs, hρ⟩ ↦ ⟨hs, s, hs, (Real.rpow_one s).symm, hρ⟩⟩

/-- Restricting `ρ` to `ρ.space` preserves `luxemburgFGauge` identically. -/
@[simp, grind =]
theorem luxemburgFGauge_restrictSpace (ρ : FunctionModular 𝕜 Y) (k : ℝ) (u : ρ.space) :
    ρ.restrictSpace.luxemburgFGauge k u = ρ.luxemburgFGauge k u.val := by
  rfl

private lemma sInf_rpow_eq_rpow_sInf {S : Set ℝ} (hSne : S.Nonempty)
    (hS0 : ∀ x ∈ S, 0 ≤ x) {k : ℝ} (hk : 0 < k) :
    sInf ((fun x : ℝ ↦ x ^ k) '' S) = (sInf S) ^ k := by
  have himg_bdd : BddBelow ((fun x : ℝ ↦ x ^ k) '' S) :=
    ⟨0, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ Real.rpow_nonneg (hS0 x hx) k⟩
  have hS_nonneg : 0 ≤ sInf S := Real.sInf_nonneg hS0
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf (hSne.image _) fun _ ⟨x, hxS, hy⟩ ↦
      hy ▸ Real.rpow_le_rpow hS_nonneg (csInf_le ⟨0, hS0⟩ hxS) hk.le)
  set L : ℝ := sInf S
  have hLlt : L < (L ^ k + ε) ^ k⁻¹ := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hS_nonneg k)
      (lt_add_of_pos_right (L ^ k) hε) (inv_pos.2 hk)
    rwa [← Real.rpow_mul hS_nonneg, mul_inv_cancel₀ hk.ne', Real.rpow_one] at h1
  obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hSne hLlt
  have hxpow : x ^ k ≤ L ^ k + ε := by
    have hle := Real.rpow_le_rpow (hS0 x hxS) hxlt.le hk.le
    rwa [← Real.rpow_mul (by positivity : 0 ≤ L ^ k + ε), inv_mul_cancel₀ hk.ne',
      Real.rpow_one] at hle
  exact (csInf_le himg_bdd ⟨x, hxS, rfl⟩).trans hxpow

/-- Power representation of `luxemburgFGauge` for every `0 < k`:
`ρ.luxemburgFGauge k u = (ρ.luxemburgNorm u) ^ k`. -/
theorem luxemburgFGauge_eq_luxemburgNorm_rpow (ρ : FunctionModular 𝕜 Y) {k : ℝ} (hk : 0 < k)
    (u : Y) : ρ.luxemburgFGauge k u = (ρ.luxemburgNorm u) ^ k := by
  set S : Set ℝ := {r : ℝ | 0 < r ∧ ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1}
  have himg : {s : ℝ | 0 < s ∧ ∃ r : ℝ, 0 < r ∧ s = r ^ k ∧
      ρ ((RCLike.ofReal r⁻¹ : 𝕜) • u) ≤ 1} = (fun r : ℝ ↦ r ^ k) '' S := by
    ext s
    exact ⟨fun ⟨_, r, hr, hs, hmod⟩ ↦ ⟨r, ⟨hr, hmod⟩, hs.symm⟩,
      fun ⟨r, ⟨hr, hmod⟩, hs⟩ ↦ ⟨hs ▸ Real.rpow_pos_of_pos hr k, r, hr, hs.symm, hmod⟩⟩
  rw [luxemburgFGauge_def, himg, luxemburgNorm_def]
  change sInf ((fun r : ℝ ↦ r ^ k) '' S) = (sInf S) ^ k
  by_cases hSne : S.Nonempty
  · exact sInf_rpow_eq_rpow_sInf hSne (fun _ h ↦ h.1.le) hk
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    rw [hSne, Set.image_empty, Real.sInf_empty, Real.zero_rpow hk.ne']

/-- For `0 < k`, `ρ.luxemburgFGauge k 0 = 0`. -/
@[simp]
theorem luxemburgFGauge_zero (ρ : FunctionModular 𝕜 Y) {k : ℝ} (hk : 0 < k) :
    ρ.luxemburgFGauge k 0 = 0 := by
  rw [ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk 0, ρ.luxemburgNorm_zero, Real.zero_rpow hk.ne']

/-- Absolute `k`-homogeneity of `luxemburgFGauge` for `0 < k`:
`ρ.luxemburgFGauge k (c • u) = ‖c‖ ^ k * ρ.luxemburgFGauge k u`. -/
theorem luxemburgFGauge_smul (ρ : FunctionModular 𝕜 Y) {k : ℝ} (hk : 0 < k) (c : 𝕜) (u : Y) :
    ρ.luxemburgFGauge k (c • u) = ‖c‖ ^ k * ρ.luxemburgFGauge k u := by
  rw [ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk, ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk,
    ρ.luxemburgNorm_smul, Real.mul_rpow (norm_nonneg c) (ρ.luxemburgNorm_nonneg u)]

/-- Symmetry under negation of `luxemburgFGauge` for `0 < k`. -/
@[simp]
theorem luxemburgFGauge_neg (ρ : FunctionModular 𝕜 Y) {k : ℝ} (hk : 0 < k) (u : Y) :
    ρ.luxemburgFGauge k (-u) = ρ.luxemburgFGauge k u := by
  rw [← neg_one_smul 𝕜 u, ρ.luxemburgFGauge_smul hk, norm_neg, norm_one, Real.one_rpow, one_mul]

/-- Definiteness of `luxemburgFGauge` on `ρ.space` for a convex modular `ρ` and `0 < k`:
`ρ.luxemburgFGauge k u = 0 ↔ u = 0`. -/
theorem luxemburgFGauge_eq_zero_iff (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {k : ℝ} (hk : 0 < k)
    {u : Y} (hu : u ∈ ρ.space) : ρ.luxemburgFGauge k u = 0 ↔ u = 0 := by
  rw [ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk,
    Real.rpow_eq_zero (ρ.luxemburgNorm_nonneg u) hk.ne', ρ.luxemburgNorm_eq_zero_iff hu]

private lemma rpow_add_le_add_rpow {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk0 : 0 < k) (hk1 : k ≤ 1) : (a + b) ^ k ≤ a ^ k + b ^ k := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hk0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hk0.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a / (a + b) ≤ a ^ k / (a + b) ^ k := by
    rw [← Real.div_rpow ha_pos.le hab.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab)
      ((div_le_one hab).2 (by linarith)) hk1
  have hb_le : b / (a + b) ≤ b ^ k / (a + b) ^ k := by
    rw [← Real.div_rpow hb_pos.le hab.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab)
      ((div_le_one hab).2 (by linarith)) hk1
  have hsum : 1 ≤ (a ^ k + b ^ k) / (a + b) ^ k := by
    rw [← div_self hab.ne', add_div, add_div]; exact add_le_add ha_le hb_le
  exact (one_le_div (Real.rpow_pos_of_pos hab k)).1 hsum

/-- Subadditivity of `luxemburgFGauge` on `ρ.space` for a convex modular `ρ` and `0 < k ≤ 1`:
`ρ.luxemburgFGauge k (u + v) ≤ ρ.luxemburgFGauge k u + ρ.luxemburgFGauge k v`. -/
theorem luxemburgFGauge_add_le (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {k : ℝ}
    (hk0 : 0 < k) (hk1 : k ≤ 1) {u v : Y} (hu : u ∈ ρ.space) (hv : v ∈ ρ.space) :
    ρ.luxemburgFGauge k (u + v) ≤ ρ.luxemburgFGauge k u + ρ.luxemburgFGauge k v := by
  rw [ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk0, ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk0,
    ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk0]
  exact (Real.rpow_le_rpow (ρ.luxemburgNorm_nonneg _) (ρ.luxemburgNorm_add_le hu hv)
    hk0.le).trans (rpow_add_le_add_rpow (ρ.luxemburgNorm_nonneg u)
      (ρ.luxemburgNorm_nonneg v) hk0 hk1)

/-- Closed threshold equivalence for `luxemburgFGauge` under `HasFatouProperty`: for `0 < k`,
`u ∈ ρ.space`, and `0 < κ`,
`ρ.luxemburgFGauge k u ≤ κ ^ k ↔ ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1`. -/
theorem HasFatouProperty.luxemburgFGauge_le_rpow_iff {ρ : FunctionModular 𝕜 Y}
    (hF : ρ.HasFatouProperty) {k : ℝ} (hk : 0 < k) {u : Y} (hu : u ∈ ρ.space)
    {κ : ℝ} (hκ : 0 < κ) :
    ρ.luxemburgFGauge k u ≤ κ ^ k ↔ ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1 := by
  rw [ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk,
    Real.rpow_le_rpow_iff (ρ.luxemburgNorm_nonneg u) hκ.le hk, hF.luxemburgNorm_le_iff hu hκ]

/-- Closed threshold equivalence for `luxemburgFGauge` along any finite ray of a convex modular:
for `0 < k` and `0 < κ`, `ρ.luxemburgFGauge k u ≤ κ ^ k ↔ ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1`. -/
theorem luxemburgFGauge_le_rpow_iff_of_ne_top (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {k : ℝ}
    (hk : 0 < k) {u : Y} (hfin : ∀ t : ℝ, ρ ((RCLike.ofReal t : 𝕜) • u) ≠ ⊤)
    {κ : ℝ} (hκ : 0 < κ) :
    ρ.luxemburgFGauge k u ≤ κ ^ k ↔ ρ ((RCLike.ofReal κ⁻¹ : 𝕜) • u) ≤ 1 := by
  rw [ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk,
    Real.rpow_le_rpow_iff (ρ.luxemburgNorm_nonneg u) hκ.le hk,
    ρ.luxemburgNorm_le_iff_of_ne_top hfin hκ]

end LuxemburgFGauge

/-! ### Canonical Evaluations and Sharpness Witnesses -/

section EvaluationsAndSharpness

section NormedEvaluations

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On `powerNormModular p hp` (`1 ≤ p`), the Luxemburg norm recovers `‖u‖` despite `ρ_p` being
`p`-homogeneous rather than `1`-homogeneous. -/
@[simp, grind =]
theorem luxemburgNorm_powerNormModular {p : ℝ} (hp : 1 ≤ p) (u : E) :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).luxemburgNorm u = ‖u‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu
    refine le_antisymm ?_ ?_
    · refine (powerNormModular p hp).luxemburgNorm_le_of_le_one hpos ?_
      rw [powerNormModular_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos),
        inv_mul_cancel₀ hpos.ne', Real.one_rpow, ENNReal.ofReal_one]
    · refine le_csInf ((powerNormModular p hp).exists_pos_inv_smul_le_one (by simp)) fun r hr ↦ ?_
      have hpow : (r⁻¹ * ‖u‖) ^ p ≤ 1 ^ p := by
        have hmod := hr.2
        rw [powerNormModular_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr.1),
          ← ENNReal.ofReal_one] at hmod
        simpa only [Real.one_rpow] using (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hmod
      exact (inv_mul_le_one₀ hr.1).1 <|
        (Real.rpow_le_rpow_iff (mul_nonneg (inv_nonneg.2 hr.1.le) (norm_nonneg u))
          zero_le_one hp0).1 hpow

/-- On `normModular 𝕜 E`, the Luxemburg norm recovers the ambient norm `‖u‖`. -/
@[simp, grind =]
theorem luxemburgNorm_normModular (u : E) : (normModular 𝕜 E).luxemburgNorm u = ‖u‖ := by
  have heq : normModular 𝕜 E = powerNormModular (𝕜 := 𝕜) (E := E) 1 le_rfl :=
    DFunLike.ext _ _ fun v ↦ by simp
  rw [heq, luxemburgNorm_powerNormModular]

/-- On `normModular 𝕜 E` and for `0 < k`, `luxemburgFGauge k u = ‖u‖ ^ k`. -/
theorem luxemburgFGauge_normModular {k : ℝ} (hk : 0 < k) (u : E) :
    (normModular 𝕜 E).luxemburgFGauge k u = ‖u‖ ^ k := by
  rw [(normModular 𝕜 E).luxemburgFGauge_eq_luxemburgNorm_rpow hk, luxemburgNorm_normModular]

end NormedEvaluations

/-- On coordinate vectors `Pi.single n c`, the Luxemburg norm of `expOrliczSeqModular` equals
`|c| / Real.log 2`. -/
theorem luxemburgNorm_expOrliczSeqModular_single (n : ℕ) (c : ℝ) :
    expOrliczSeqModular.luxemburgNorm (Pi.single n c) = |c| / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsingle : ∀ r : ℝ,
      expOrliczSeqModular ((RCLike.ofReal r : ℝ) • Pi.single n c) =
        ENNReal.ofReal (Real.exp |r * c| - 1) := fun r ↦ by
    rw [expOrliczSeqModular_apply, tsum_eq_single n]
    · simp only [RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    · intro m hm
      simp only [RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hm, mul_zero, abs_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Pi.single_zero]
  · have hcpos : 0 < |c| := abs_pos.2 hc
    have hqpos : 0 < |c| / Real.log 2 := div_pos hcpos hlog2
    have hmem : Pi.single n c ∈ expOrliczSeqModular.space := by
      apply expOrliczSeqModular.mem_space_of_ne_top
      have h1 := hsingle 1
      simp only [map_one, one_smul] at h1
      rw [h1]; exact ENNReal.ofReal_ne_top
    refine le_antisymm ?_ ?_
    · refine expOrliczSeqModular.luxemburgNorm_le_of_le_one hqpos ?_
      rw [hsingle, abs_mul, abs_of_pos (inv_pos.2 hqpos), inv_div,
        div_mul_cancel₀ _ hcpos.ne', Real.exp_log two_pos]; norm_num
    · refine le_csInf (expOrliczSeqModular.exists_pos_inv_smul_le_one hmem) fun r hr ↦ ?_
      have hmod := hr.2
      rw [hsingle, abs_mul, abs_of_pos (inv_pos.2 hr.1), ← ENNReal.ofReal_one] at hmod
      have hexp : Real.exp (r⁻¹ * |c|) ≤ Real.exp (Real.log 2) := by
        rw [Real.exp_log two_pos]; linarith [(ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hmod]
      rw [div_le_iff₀ hlog2, mul_comm r (Real.log 2)]
      exact (div_le_iff₀ hr.1).1 ((inv_mul_eq_div r |c|).symm.trans_le (Real.exp_le_exp.1 hexp))

/-- On coordinate vectors `Pi.single n c`, the Luxemburg norm of `nakanoVarSeqModular` equals
`|c|`. -/
theorem luxemburgNorm_nakanoVarSeqModular_single (n : ℕ) (c : ℝ) :
    nakanoVarSeqModular.luxemburgNorm (Pi.single n c) = |c| := by
  have hsingle : ∀ r : ℝ,
      nakanoVarSeqModular ((RCLike.ofReal r : ℝ) • Pi.single n c) =
        ENNReal.ofReal (|r * c| ^ (n + 1)) := fun r ↦ by
    rw [nakanoVarSeqModular_apply, tsum_eq_single n]
    · simp only [RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    · intro m hm
      simp only [RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hm, mul_zero, abs_zero, zero_pow (Nat.succ_ne_zero m),
        ENNReal.ofReal_zero]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Pi.single_zero]
  · have hcpos : 0 < |c| := abs_pos.2 hc
    have hmem : Pi.single n c ∈ nakanoVarSeqModular.space := by
      apply nakanoVarSeqModular.mem_space_of_ne_top
      have h1 := hsingle 1
      simp only [map_one, one_smul] at h1
      rw [h1]; exact ENNReal.ofReal_ne_top
    refine le_antisymm ?_ ?_
    · refine nakanoVarSeqModular.luxemburgNorm_le_of_le_one hcpos ?_
      rw [hsingle, abs_mul, abs_of_pos (inv_pos.2 hcpos), inv_mul_cancel₀ hcpos.ne',
        one_pow, ENNReal.ofReal_one]
    · refine le_csInf (nakanoVarSeqModular.exists_pos_inv_smul_le_one hmem) fun r hr ↦ ?_
      have hmod := hr.2
      rw [hsingle, abs_mul, abs_of_pos (inv_pos.2 hr.1), ← ENNReal.ofReal_one] at hmod
      have hpow : (r⁻¹ * |c|) ^ (n + 1) ≤ 1 ^ (n + 1) := by
        simpa only [one_pow] using (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hmod
      refine (inv_mul_le_one₀ hr.1).1 (le_of_not_gt fun hgt ↦ ?_)
      exact not_lt_of_ge hpow (pow_lt_pow_left₀ hgt zero_le_one (Nat.succ_ne_zero n))

/-- On the constant-`1` sequence (which has `nakanoVarSeqModular (fun _ ↦ 1) = ⊤` yet lies in
`nakanoVarSeqModular.space`), the Luxemburg norm equals `2`. -/
theorem luxemburgNorm_nakanoVarSeqModular_const_one :
    nakanoVarSeqModular.luxemburgNorm (fun _ : ℕ ↦ (1 : ℝ)) = 2 := by
  have hval : ∀ r : ℝ, 0 < r →
      nakanoVarSeqModular ((RCLike.ofReal r⁻¹ : ℝ) • fun _ : ℕ ↦ (1 : ℝ)) =
        ENNReal.ofReal r⁻¹ * (1 - ENNReal.ofReal r⁻¹)⁻¹ := fun r hr ↦ by
    rw [show ((RCLike.ofReal r⁻¹ : ℝ) • fun _ : ℕ ↦ (1 : ℝ)) = fun _ : ℕ ↦ r⁻¹ by ext n; simp,
      nakanoVarSeqModular_apply]
    calc
      ∑' n : ℕ, ENNReal.ofReal (|r⁻¹| ^ (n + 1)) =
          ∑' n : ℕ, ENNReal.ofReal r⁻¹ * (ENNReal.ofReal r⁻¹) ^ n :=
        tsum_congr fun n ↦ by
          rw [abs_of_pos (inv_pos.2 hr), ENNReal.ofReal_pow (inv_nonneg.2 hr.le), pow_succ']
      _ = ENNReal.ofReal r⁻¹ * (1 - ENNReal.ofReal r⁻¹)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine le_antisymm ?_ ?_
  · refine nakanoVarSeqModular.luxemburgNorm_le_of_le_one two_pos ?_
    have h2ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 two_ne_zero
    rw [hval 2 two_pos, ENNReal.ofReal_inv_of_pos two_pos,
      show ENNReal.ofReal 2 = 2 by norm_num,
      ENNReal.sub_eq_of_eq_add h2ne ENNReal.inv_two_add_inv_two.symm,
      ENNReal.mul_inv_cancel (by simp) h2ne]
  · refine le_csInf
      (nakanoVarSeqModular.exists_pos_inv_smul_le_one const_one_mem_space_nakanoVarSeqModular)
      fun r hr ↦ le_of_not_gt fun hlt ↦ ?_
    have hmod := hr.2; rw [hval r hr.1] at hmod
    set x : ℝ≥0∞ := ENNReal.ofReal r⁻¹
    have hx0 : x ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hr.1)).ne'
    rcases le_or_gt 1 x with hx1 | hx1
    · rw [tsub_eq_zero_of_le hx1, ENNReal.inv_zero, ENNReal.mul_top hx0] at hmod
      exact ENNReal.one_ne_top (top_unique hmod)
    · have hsub0 : 1 - x ≠ 0 := (tsub_pos_of_lt hx1).ne'
      have hsub_top : 1 - x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      have hmul : x ≤ 1 - x := by
        have h1 := mul_le_mul_right hmod (1 - x)
        rwa [mul_left_comm, ENNReal.mul_inv_cancel hsub0 hsub_top, mul_one, mul_one] at h1
      have hle : x + x ≤ 1 := by
        simpa only [tsub_add_cancel_of_le hx1.le] using add_le_add_left hmul x
      rw [← ENNReal.ofReal_add (inv_nonneg.2 hr.1.le) (inv_nonneg.2 hr.1.le),
        ← two_mul, ← ENNReal.ofReal_one] at hle
      have hdiv : 2 / r ≤ 1 := by
        rw [div_eq_mul_inv]; exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hle
      linarith [(div_le_one hr.1).1 hdiv]

/-- Exponent sharpness at `k = 2 > 1`: `(normModular ℝ ℝ).luxemburgFGauge 2` violates the
triangle inequality at `u = 1`, `v = 1` (`4 > 2`). -/
theorem not_subadditive_luxemburgFGauge_two :
    ¬ ∀ u v : ℝ, (normModular ℝ ℝ).luxemburgFGauge 2 (u + v) ≤
        (normModular ℝ ℝ).luxemburgFGauge 2 u + (normModular ℝ ℝ).luxemburgFGauge 2 v := by
  intro hsub; have h1 := hsub 1 1
  rw [luxemburgFGauge_normModular two_pos, luxemburgFGauge_normModular two_pos] at h1
  norm_num at h1

/-- Exponent sharpness at `k = 0`: `(normModular ℝ ℝ).luxemburgFGauge 0 0 = 1 ≠ 0`. -/
theorem luxemburgFGauge_normModular_zero_zero :
    (normModular ℝ ℝ).luxemburgFGauge 0 (0 : ℝ) = 1 := by
  have hset : {s : ℝ | 0 < s ∧ ∃ r : ℝ, 0 < r ∧ s = r ^ (0 : ℝ) ∧
      normModular ℝ ℝ ((RCLike.ofReal r⁻¹ : ℝ) • (0 : ℝ)) ≤ 1} = {1} := by
    ext s
    simp only [smul_zero, map_zero, zero_le_one, and_true, Real.rpow_zero, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, hs⟩ ↦ hs, fun hs ↦ ⟨hs.symm ▸ one_pos, 1, one_pos, hs⟩⟩
  rw [luxemburgFGauge_def, hset, csInf_singleton]

/-- Exponent sharpness at `k = -1`: `(normModular ℝ ℝ).luxemburgFGauge (-1) 1 = 0`, failing
definiteness at `u = 1 ≠ 0`. -/
theorem luxemburgFGauge_normModular_neg_one_one :
    (normModular ℝ ℝ).luxemburgFGauge (-1) (1 : ℝ) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    ((normModular ℝ ℝ).luxemburgFGauge_nonneg (-1) 1)
  rw [zero_add, luxemburgFGauge_def]
  set r : ℝ := max 1 ε⁻¹
  have hr1 : 1 ≤ r := le_max_left 1 ε⁻¹
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hmem : r ^ (-1 : ℝ) ∈
      {s : ℝ | 0 < s ∧ ∃ r' : ℝ, 0 < r' ∧ s = r' ^ (-1 : ℝ) ∧
        normModular ℝ ℝ ((RCLike.ofReal r'⁻¹ : ℝ) • (1 : ℝ)) ≤ 1} :=
    ⟨Real.rpow_pos_of_pos hr_pos _, r, hr_pos, rfl, by
      rw [normModular_apply, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul, mul_one,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos), ENNReal.ofReal_le_one]
      exact inv_le_one_of_one_le₀ hr1⟩
  have hbdd : BddBelow
      {s : ℝ | 0 < s ∧ ∃ r' : ℝ, 0 < r' ∧ s = r' ^ (-1 : ℝ) ∧
        normModular ℝ ℝ ((RCLike.ofReal r'⁻¹ : ℝ) • (1 : ℝ)) ≤ 1} :=
    ⟨0, fun s hs ↦ hs.1.le⟩
  refine (csInf_le hbdd hmem).trans ?_
  rw [Real.rpow_neg_one]
  exact inv_le_of_inv_le₀ hε (le_max_right 1 ε⁻¹)

end EvaluationsAndSharpness

end FunctionModular
