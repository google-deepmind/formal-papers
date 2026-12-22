/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.Dual

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The Scale of `ℓ_p` Spaces, Interpolation, Radon–Riesz Convergence, and Hard Thresholding

This module develops the unified scale of vector-valued and scalar `ℓ_p` sequence spaces
(`0 ≤ p ≤ ∞`) over an arbitrary index type `ι`, connecting the sparsity (`p = 0`), quasi-Banach
(`0 < p < 1`), and Banach (`1 ≤ p ≤ ∞`) regimes on Mathlib's `lp E p` and `Memℓp` carriers and
`TauCeti`'s coordinate and isometric duality APIs.

## Main declarations

* **Inclusions and duality**: `lp.inclusion_single`, `lp.norm_inclusion_le`,
  `lp.denseRange_inclusion`, `lp.scaleInclusionCLM`, `lp.norm_scaleInclusionCLM_le_one`,
  `lp.norm_scaleInclusionCLM_eq_one`, `lp.denseRange_scaleInclusionCLM`,
  `lp.holderConjugate_antitone`, `lp.precomp_scaleInclusionCLM_dualEquiv`.
* **Power-sparsity gauge `ℛ_p`**: `lp.powerGauge`, `lp.powerGauge_eq_tsum`, `lp.hasSum_powerGauge`,
  `lp.powerGauge_add_le_of_le_one`, `lp.powerGauge_sub_le_of_le_one`, `lp.powerGauge_add_le`,
  `lp.powerGauge_sub_le`.
* **Zero-exponent limit and interpolation**: `lp.tendsto_norm_inclusion_rpow_nhdsGT_zero`,
  `lp.tendsto_powerGauge_inclusion_nhdsGT_zero`, `lp.norm_inclusion_rpow_le_interpolation`,
  `lp.norm_inclusion_ofReal_rpow_le_interpolation`, `lp.norm_inclusion_ofReal_le_interpolation`.
* **Fatou and Radon–Riesz**: `lp.memℓp_of_le_liminf_coord_norm`,
  `lp.powerGauge_le_liminf_of_le_liminf_coord_norm`, `lp.memℓp_of_tendsto_coord`,
  `lp.powerGauge_le_liminf_of_tendsto_coord`, `lp.memℓp_of_tendsto_coord_weak`,
  `lp.powerGauge_le_liminf_of_tendsto_coord_weak`,
  `lp.tendsto_norm_sub_of_tendsto_coord_of_tendsto_norm`,
  `lp.tendsto_of_tendsto_coord_of_tendsto_norm`.
* **Hard thresholding**: `SequenceSpace.hardThreshold`, `SequenceSpace.support_hardThreshold`,
  `lp.memℓp_zero_hardThreshold`, `lp.hardThresholdLp0`, `lp.hardThresholdLp`,
  `lp.norm_hardThresholdLp_sub_inclusion_rpow_le`,
  `lp.norm_hardThresholdLp_ofReal_sub_inclusion_rpow_le`, `lp.powerGauge_hardThresholdLp_le`,
  `lp.powerGauge_hardThresholdLp_ofReal_le`.

## References

* Robert Plato, Bernd Hofmann, *Sparse variational regularization with oversmoothing penalty
  term in the scale of sequence spaces **, arXiv:2510.16821 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace lp

/-! ### Section 1: Canonical `ℓ_p`-inclusions and dual transpose intertwining -/

section InclusionAddGroup
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

@[simp] theorem inclusion_single [DecidableEq ι] {p q : ℝ≥0∞} (hpq : p ≤ q) (i : ι) (x : E i) :
    inclusion hpq (lp.single p i x) = lp.single q i x := by ext j; rfl

/-- Monotonicity of `ℓ_p` norms along `lp.inclusion`: for `p ≠ 0` and `p ≤ q`,
`‖inclusion hpq u‖ ≤ ‖u‖`. -/
theorem norm_inclusion_le {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) (u : lp E p) :
    ‖inclusion hpq u‖ ≤ ‖u‖ := lp.norm_le_norm_of_exponent_le hp hpq fun _ ↦ le_rfl

/-- For `0 ≤ p ≤ q < ∞` with `1 ≤ q`, `lp.inclusion` has dense range in `lp E q`. -/
theorem denseRange_inclusion {p q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hpq : p ≤ q) :
    DenseRange (inclusion (E := E) hpq) := by
  classical
  refine fun v ↦ mem_closure_of_tendsto (lp.hasSum_single hq v) (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ i ∈ s, lp.single p i (v i), ?_⟩
  rw [← inclusionAddMonoidHom_apply, map_sum]
  simp only [inclusionAddMonoidHom_apply, inclusion_single]

end InclusionAddGroup

/-- The canonical continuous linear inclusion `ℓ_p(ι, E) →L[𝕜] ℓ_q(ι, E)` for `1 ≤ p ≤ q ≤ ∞`. -/
def scaleInclusionCLM (𝕜 : Type*) {ι : Type*} (E : ι → Type*) [NormedField 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) : lp E p →L[𝕜] lp E q :=
  (lp.inclusionLinearMap 𝕜 E hpq).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    exact lp.norm_le_norm_of_exponent_le (zero_lt_one.trans_le Fact.out).ne' hpq fun _ ↦ le_rfl

section InclusionCLM
variable {𝕜 ι : Type*} {E : ι → Type*} [NormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

@[simp, grind =] theorem scaleInclusionCLM_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (u : lp E p) : scaleInclusionCLM 𝕜 E hpq u = inclusion hpq u := (rfl)

theorem coe_scaleInclusionCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ⇑(scaleInclusionCLM 𝕜 E hpq) = inclusion hpq := (rfl)

/-- The continuous linear inclusion `lp.scaleInclusionCLM` is injective. -/
theorem scaleInclusionCLM_injective {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Function.Injective (scaleInclusionCLM 𝕜 E hpq) := inclusion_injective hpq

/-- The kernel of `lp.scaleInclusionCLM` is trivial. -/
theorem ker_scaleInclusionCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    (scaleInclusionCLM 𝕜 E hpq).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr (scaleInclusionCLM_injective hpq)

@[simp] theorem scaleInclusionCLM_refl {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : p ≤ p) :
    scaleInclusionCLM 𝕜 E h = ContinuousLinearMap.id 𝕜 (lp E p) := by ext u i; rfl

/-- Composition of canonical continuous linear `ℓ_p`-inclusions is the canonical inclusion. -/
theorem scaleInclusionCLM_comp {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hqr : q ≤ r) :
    (scaleInclusionCLM 𝕜 E hqr).comp (scaleInclusionCLM 𝕜 E hpq) =
      scaleInclusionCLM 𝕜 E (hpq.trans hqr) := by
  ext u i; rfl

/-- For `1 ≤ p ≤ q < ∞`, `lp.scaleInclusionCLM` has dense range in `lp E q`. -/
theorem denseRange_scaleInclusionCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (hpq : p ≤ q) : DenseRange (scaleInclusionCLM 𝕜 E hpq) :=
  coe_scaleInclusionCLM (𝕜 := 𝕜) (E := E) hpq ▸ denseRange_inclusion hq hpq

end InclusionCLM

section InclusionCLMNorm
variable {𝕜 ι : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- The operator norm of the canonical inclusion `lp E p →L[𝕜] lp E q` is at most `1`. -/
theorem norm_scaleInclusionCLM_le_one {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ‖scaleInclusionCLM 𝕜 E hpq‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- When at least one fiber `E i` is nontrivial, `lp.scaleInclusionCLM` has operator norm `1`. -/
theorem norm_scaleInclusionCLM_eq_one {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (hE : ∃ i, Nontrivial (E i)) : ‖scaleInclusionCLM 𝕜 E hpq‖ = 1 := by
  classical
  refine le_antisymm (norm_scaleInclusionCLM_le_one hpq) ?_
  obtain ⟨i, _⟩ := hE; obtain ⟨x, hx⟩ := exists_ne (0 : E i)
  have hle := (scaleInclusionCLM 𝕜 E hpq).le_opNorm (lp.single p i x)
  rw [scaleInclusionCLM_apply, inclusion_single, lp.norm_single (zero_lt_one.trans_le Fact.out),
    lp.norm_single (zero_lt_one.trans_le Fact.out)] at hle
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hx)).mp hle

end InclusionCLMNorm

section DualIntertwining

/-- Hölder conjugation reverses order on `ℝ≥0∞`: if `p'` is conjugate to `p`, `q'` is conjugate to
`q`, and `p ≤ q`, then `q' ≤ p'`. -/
theorem holderConjugate_antitone {p q p' q' : ℝ≥0∞} [p'.HolderConjugate p] [q'.HolderConjugate q]
    (hpq : p ≤ q) : q' ≤ p' := by
  rw [← ENNReal.inv_le_inv, ← ENNReal.HolderConjugate.one_sub_inv p p',
    ← ENNReal.HolderConjugate.one_sub_inv q q']
  exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr hpq) 1

/-- Under `lp.dualEquiv`, the Banach-space transpose (`ContinuousLinearMap.precomp`) of the
canonical inclusion `ℓ_p(ι, 𝕜) →L[𝕜] ℓ_q(ι, 𝕜)` (`1 ≤ p ≤ q < ∞`) is the dual canonical inclusion
`ℓ_{q'}(ι, 𝕜) →L[𝕜] ℓ_{p'}(ι, 𝕜)`. -/
theorem precomp_scaleInclusionCLM_dualEquiv {𝕜 ι : Type*} [RCLike 𝕜] {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p'.HolderConjugate p] [q'.HolderConjugate q]
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hpq : p ≤ q) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (w : lp (fun _ : ι ↦ 𝕜) q') :
    ContinuousLinearMap.precomp 𝕜 (lp.scaleInclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) hpq)
      (lp.dualEquiv 𝕜 ι q' q hq w) =
      lp.dualEquiv 𝕜 ι p' p hp
        (lp.scaleInclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (holderConjugate_antitone hpq) w) := by
  ext u
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    lp.dualEquiv_apply, scaleInclusionCLM_apply, inclusion_apply]

end DualIntertwining

/-! ### Section 2: Power-sparsity gauge `ℛ_p` -/

section PowerGauge
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- The power-sparsity gauge `ℛ_p(u)` on `lp E p`: equal to `‖u‖ ^ p.toReal` when `0 < p < ∞`
(`0 < p.toReal`) and `‖u‖` otherwise (in particular the support-cardinality gauge `‖u‖_0` at
`p = 0`). -/
def powerGauge {p : ℝ≥0∞} (u : lp E p) : ℝ := if 0 < p.toReal then ‖u‖ ^ p.toReal else ‖u‖

theorem powerGauge_def {p : ℝ≥0∞} (u : lp E p) :
    powerGauge u = if 0 < p.toReal then ‖u‖ ^ p.toReal else ‖u‖ := (rfl)

@[simp, grind =] theorem powerGauge_zero_exp (u : lp E 0) : powerGauge u = ‖u‖ := by
  simp [powerGauge]

/-- For `0 < p.toReal` (`0 < p < ∞`), `lp.powerGauge u = ‖u‖ ^ p.toReal`. -/
theorem powerGauge_of_pos {p : ℝ≥0∞} (hp : 0 < p.toReal) (u : lp E p) :
    powerGauge u = ‖u‖ ^ p.toReal := ite_eq_left hp

/-- For `p ≠ 0` and `p ≠ ∞`, `lp.powerGauge u = ‖u‖ ^ p.toReal`. -/
theorem powerGauge_of_ne_zero {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (u : lp E p) :
    powerGauge u = ‖u‖ ^ p.toReal := powerGauge_of_pos (ENNReal.toReal_pos hp₀ hp) u

/-- For `0 < p.toReal`, `lp.powerGauge u` is the series `∑' i, ‖u i‖ ^ p.toReal`. -/
theorem powerGauge_eq_tsum {p : ℝ≥0∞} (hp : 0 < p.toReal) (u : lp E p) :
    powerGauge u = ∑' i, ‖u i‖ ^ p.toReal := by
  rw [powerGauge_of_pos hp, lp.norm_rpow_eq_tsum hp]

/-- For `0 < p.toReal`, the coordinate powers `‖u i‖ ^ p.toReal` sum to `lp.powerGauge u`. -/
theorem hasSum_powerGauge {p : ℝ≥0∞} (hp : 0 < p.toReal) (u : lp E p) :
    HasSum (fun i ↦ ‖u i‖ ^ p.toReal) (powerGauge u) :=
  powerGauge_of_pos hp u ▸ lp.hasSum_norm hp u

@[simp, grind =] theorem powerGauge_zero {p : ℝ≥0∞} : powerGauge (0 : lp E p) = 0 := by
  by_cases hp : 0 < p.toReal
  · rw [powerGauge_of_pos hp, lp.norm_zero, Real.zero_rpow hp.ne']
  · rw [powerGauge, ite_eq_right hp, lp.norm_zero]

/-- The power-sparsity gauge is nonnegative. -/
theorem powerGauge_nonneg {p : ℝ≥0∞} (u : lp E p) : 0 ≤ powerGauge u := by
  by_cases hp : 0 < p.toReal
  · rw [powerGauge_of_pos hp]; exact Real.rpow_nonneg (lp.norm_nonneg' u) _
  · rw [powerGauge, ite_eq_right hp]; exact lp.norm_nonneg' u

@[simp, grind =] theorem powerGauge_eq_zero_iff {p : ℝ≥0∞} {u : lp E p} :
    powerGauge u = 0 ↔ u = 0 := by
  by_cases hp : 0 < p.toReal
  · rw [powerGauge_of_pos hp, Real.rpow_eq_zero_iff_of_nonneg (lp.norm_nonneg' u),
      lp.norm_eq_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp.ne'⟩⟩
  · rw [powerGauge, ite_eq_right hp, lp.norm_eq_zero_iff]

/-- The power-sparsity gauge is strictly positive if and only if the sequence is nonzero. -/
theorem powerGauge_pos_iff {p : ℝ≥0∞} {u : lp E p} : 0 < powerGauge u ↔ u ≠ 0 := by
  rw [(powerGauge_nonneg u).lt_iff_ne', Ne, powerGauge_eq_zero_iff]

@[simp, grind =] theorem powerGauge_neg {p : ℝ≥0∞} (u : lp E p) :
    powerGauge (-u) = powerGauge u := by simp only [powerGauge, lp.norm_neg]

private lemma rpow_add_le_two_rpow_mul_add {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  rcases le_total a b with hab | hba
  · exact (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hr).trans <|
      (Real.mul_rpow zero_le_two hb).trans_le <|
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha r)) (by positivity)
  · exact (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hr).trans <|
      (Real.mul_rpow zero_le_two ha).trans_le <|
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb r)) (by positivity)

/-- Subadditivity of `lp.powerGauge` in the `F`-norm and sparsity regime `0 ≤ p ≤ 1`. -/
theorem powerGauge_add_le_of_le_one {p : ℝ≥0∞} (hp : p ≤ 1) (u v : lp E p) :
    powerGauge (u + v) ≤ powerGauge u + powerGauge v := by
  rcases eq_or_ne p 0 with rfl | hp0
  · classical
    simp only [powerGauge_zero_exp, lp.norm_eq_card_dsupport]
    have hsub : (lp.memℓp (u + v)).finite_dsupport.toFinset ⊆
        (lp.memℓp u).finite_dsupport.toFinset ∪ (lp.memℓp v).finite_dsupport.toFinset := by
      intro i hi
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, FunLike.coe_add, Pi.add_apply,
        Finset.mem_union] at hi ⊢
      by_contra! h; exact hi (by simp [h.1, h.2])
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top ENNReal.one_ne_top hp)
    have hp1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
    refine hasSum_le (fun i ↦ ?_) (hasSum_powerGauge hp_pos (u + v))
      ((hasSum_powerGauge hp_pos u).add (hasSum_powerGauge hp_pos v))
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (u i) (v i)) hp_pos.le).trans ?_
    exact_mod_cast NNReal.rpow_add_le_add_rpow ‖u i‖₊ ‖v i‖₊ hp_pos.le hp1

/-- Subadditivity of `lp.powerGauge` for differences when `0 ≤ p ≤ 1`. -/
theorem powerGauge_sub_le_of_le_one {p : ℝ≥0∞} (hp : p ≤ 1) (u v : lp E p) :
    powerGauge (u - v) ≤ powerGauge u + powerGauge v := by
  simpa only [sub_eq_add_neg, powerGauge_neg] using powerGauge_add_le_of_le_one hp u (-v)

/-- Quasi-subadditivity of `lp.powerGauge` across `0 ≤ p ≤ ∞`:
`powerGauge (u + v) ≤ 2 ^ p.toReal * (powerGauge u + powerGauge v)`. -/
theorem powerGauge_add_le {p : ℝ≥0∞} (u v : lp E p) :
    powerGauge (u + v) ≤ (2 : ℝ) ^ p.toReal * (powerGauge u + powerGauge v) := by
  rcases p.trichotomy with rfl | rfl | hp
  · simpa using powerGauge_add_le_of_le_one (zero_le : (0 : ℝ≥0∞) ≤ 1) u v
  · have : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    simp only [powerGauge, ENNReal.toReal_top, lt_irrefl, ite_false, Real.rpow_zero, one_mul]
    exact norm_add_le u v
  · refine hasSum_le (fun i ↦ ?_) (hasSum_powerGauge hp (u + v))
      (((hasSum_powerGauge hp u).add (hasSum_powerGauge hp v)).mul_left ((2 : ℝ) ^ p.toReal))
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (u i) (v i)) hp.le).trans
      (rpow_add_le_two_rpow_mul_add (norm_nonneg _) (norm_nonneg _) hp.le)

/-- Quasi-triangle inequality for `lp.powerGauge` on differences across `0 ≤ p ≤ ∞`:
`powerGauge (u - v) ≤ 2 ^ p.toReal * (powerGauge u + powerGauge v)`. -/
theorem powerGauge_sub_le {p : ℝ≥0∞} (u v : lp E p) :
    powerGauge (u - v) ≤ (2 : ℝ) ^ p.toReal * (powerGauge u + powerGauge v) := by
  simpa only [sub_eq_add_neg, powerGauge_neg] using powerGauge_add_le u (-v)

end PowerGauge

/-! ### Section 3: Zero-exponent limit and sequence interpolation -/

section Interpolation
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Zero-exponent limit: for `u : lp E 0`, `lim_{p → 0⁺} ‖inclusion u‖_p ^ p = ‖u‖_0`. -/
theorem tendsto_norm_inclusion_rpow_nhdsGT_zero (u : lp E 0) :
    Tendsto (fun p : ℝ ↦ ‖lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal p) u‖ ^ p)
      (𝓝[>] 0) (𝓝 ‖u‖) := by
  let S : Finset ι := (lp.memℓp u).finite_dsupport.toFinset
  have hsum : Tendsto (fun p : ℝ ↦ ∑ i ∈ S, ‖u i‖ ^ p) (𝓝[>] 0) (𝓝 ‖u‖) := by
    rw [show ‖u‖ = ∑ _i ∈ S, (1 : ℝ) by simp [S, lp.norm_eq_card_dsupport]]
    refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_finsetSum S fun i hi ↦ ?_)
    have hui : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr ((Set.Finite.mem_toFinset _).mp hi)
    simpa only [Real.rpow_zero] using (Real.continuousAt_const_rpow (b := 0) hui).tendsto
  refine hsum.congr' (eventually_nhdsWithin_of_forall fun p (hp : 0 < p) ↦ ?_)
  dsimp only
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal]; exact hp
  have hnorm := lp.norm_rpow_eq_tsum hp_pos (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal p) u)
  rw [hp_toReal] at hnorm; rw [hnorm, tsum_eq_sum]
  · rfl
  · intro i hi
    have hui : (u : ∀ i, E i) i = 0 := by
      simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hi
    change ‖(u : ∀ i, E i) i‖ ^ p = 0
    rw [hui, _root_.norm_zero, Real.zero_rpow hp.ne']

/-- Zero-exponent continuity of `lp.powerGauge`: for `u : lp E 0`,
`lim_{p → 0⁺} powerGauge (inclusion u) = powerGauge u`. -/
theorem tendsto_powerGauge_inclusion_nhdsGT_zero (u : lp E 0) :
    Tendsto (fun p : ℝ ↦ lp.powerGauge (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal p) u))
      (𝓝[>] 0) (𝓝 (lp.powerGauge u)) := by
  rw [powerGauge_zero_exp]
  refine (tendsto_norm_inclusion_rpow_nhdsGT_zero u).congr'
    (eventually_nhdsWithin_of_forall fun p (hp : 0 < p) ↦ ?_)
  dsimp only
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [powerGauge_of_pos (by rw [hp_toReal]; exact hp), hp_toReal]

/-- **Sequence `ℓ_p` interpolation inequality** (including `p = 0`): for `0 ≤ p ≤ r < a < ∞` with
`r ≠ 0` and `θ = (a - r) / (a - p)`, every `u : lp E p` satisfies
`‖u‖_r ^ r ≤ (powerGauge u) ^ θ * ‖u‖_a ^ (a * (1 - θ))`. -/
theorem norm_inclusion_rpow_le_interpolation {p r a : ℝ≥0∞} (hpra : p ≤ r) (hra : r < a)
    (ha : a ≠ ∞) (hr0 : r ≠ 0) (u : lp E p) :
    let θ := (a.toReal - r.toReal) / (a.toReal - p.toReal)
    ‖lp.inclusion hpra u‖ ^ r.toReal ≤
      (lp.powerGauge u) ^ θ *
        ‖lp.inclusion (hpra.trans hra.le) u‖ ^ (a.toReal * (1 - θ)) := by
  intro θ
  have hr_top : r ≠ ∞ := ne_top_of_le_ne_top ha hra.le
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top hr_top hpra
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hra' : r.toReal < a.toReal := (ENNReal.toReal_lt_toReal hr_top ha).mpr hra
  have hpa' : p.toReal < a.toReal := (ENNReal.toReal_mono hr_top hpra).trans_lt hra'
  have ha_pos : 0 < a.toReal := hr_pos.trans hra'
  have hrpow_inv {x t : ℝ} (hx : 0 ≤ x) (ht : t ≠ 0) : (x ^ t) ^ (1 / t) = x := by
    rw [← Real.rpow_mul hx, mul_one_div_cancel ht, Real.rpow_one]
  rcases hpra.eq_or_lt with rfl | hpr
  · rw [show θ = 1 from div_self (sub_pos.mpr hpa').ne', sub_self, mul_zero, Real.rpow_zero,
      mul_one, Real.rpow_one, powerGauge_of_pos hr_pos, inclusion_self]
  · have hθ0 : 0 < θ := div_pos (sub_pos.mpr hra') (sub_pos.mpr hpa')
    have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hpa')).mpr
      (by linarith [(ENNReal.toReal_lt_toReal hp_top hr_top).mpr hpr])
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) :=
      Real.holderConjugate_one_div hθ0 h1θ (add_sub_cancel _ _)
    have hg_pow (i : ι) : ((‖u i‖ ^ a.toReal) ^ (1 - θ)) ^ (1 / (1 - θ)) = ‖u i‖ ^ a.toReal :=
      hrpow_inv (Real.rpow_nonneg (norm_nonneg (u i)) _) h1θ.ne'
    rcases eq_or_ne p 0 with rfl | hp0
    · have h1θ_eq : a.toReal * (1 - θ) = r.toReal := by
        dsimp [θ]; simp only [sub_zero]; field_simp [ha_pos.ne']; ring
      let S : Finset ι := (lp.memℓp u).finite_dsupport.toFinset
      have hcard : lp.powerGauge u = ∑ _i ∈ S, (1 : ℝ) := by simp [S, lp.norm_eq_card_dsupport]
      have hsum_eq : ‖lp.inclusion hpra u‖ ^ r.toReal =
          ∑ i ∈ S, 1 * (‖u i‖ ^ a.toReal) ^ (1 - θ) := by
        rw [lp.norm_rpow_eq_tsum hr_pos, tsum_eq_sum]
        · exact Finset.sum_congr rfl fun i _ ↦ by
            rw [one_mul, ← Real.rpow_mul (norm_nonneg _), h1θ_eq, inclusion_apply]
        · intro i hi
          have hui : (u : ∀ i, E i) i = 0 := by
            simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hi
          change ‖(u : ∀ i, E i) i‖ ^ r.toReal = 0
          rw [hui, _root_.norm_zero, Real.zero_rpow hr_pos.ne']
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg S hconj
        (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ (‖u i‖ ^ a.toReal) ^ (1 - θ))
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by positivity)
      simp only [one_div_one_div, Real.one_rpow] at hholder; simp_rw [hg_pow] at hholder
      rw [hsum_eq]; refine hholder.trans ?_
      rw [← hcard, Real.rpow_mul (lp.norm_nonneg' _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (lp.sum_rpow_le_norm_rpow ha_pos (lp.inclusion (hpra.trans hra.le) u) S) h1θ.le)
        (Real.rpow_nonneg (lp.powerGauge_nonneg u) _)
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hexp : p.toReal * θ + a.toReal * (1 - θ) = r.toReal := by
        dsimp [θ]; field_simp [(sub_pos.mpr hpa').ne']; ring
      have hf_pow (i : ι) : ((‖u i‖ ^ p.toReal) ^ θ) ^ (1 / θ) = ‖u i‖ ^ p.toReal :=
        hrpow_inv (Real.rpow_nonneg (norm_nonneg (u i)) _) hθ0.ne'
      rw [lp.norm_rpow_eq_tsum hr_pos]
      refine ((lp.memℓp (lp.inclusion hpra u)).summable hr_pos).tsum_le_of_sum_le fun s ↦ ?_
      have hterm (i : ι) : ‖(lp.inclusion hpra u) i‖ ^ r.toReal =
          (‖u i‖ ^ p.toReal) ^ θ * (‖u i‖ ^ a.toReal) ^ (1 - θ) := by
        rw [inclusion_apply, ← hexp, Real.rpow_add' (norm_nonneg _) (hexp.symm ▸ hr_pos.ne'),
          Real.rpow_mul (norm_nonneg _), Real.rpow_mul (norm_nonneg _)]
      simp_rw [hterm]
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg s hconj
        (f := fun i ↦ (‖u i‖ ^ p.toReal) ^ θ) (g := fun i ↦ (‖u i‖ ^ a.toReal) ^ (1 - θ))
        (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
      simp only [one_div_one_div] at hholder; simp_rw [hf_pow, hg_pow] at hholder
      refine hholder.trans ?_
      rw [powerGauge_of_pos hp_pos, Real.rpow_mul (lp.norm_nonneg' _)]
      exact mul_le_mul
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (lp.sum_rpow_le_norm_rpow hp_pos u s) hθ0.le)
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (lp.sum_rpow_le_norm_rpow ha_pos (lp.inclusion (hpra.trans hra.le) u) s) h1θ.le)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
        (Real.rpow_nonneg (Real.rpow_nonneg (lp.norm_nonneg' _) _) _)

/-- Real-exponent `r`-th power sequence interpolation inequality for `0 ≤ p ≤ r < a`, `0 < r`. -/
theorem norm_inclusion_ofReal_rpow_le_interpolation {p r a : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ r)
    (hr0 : 0 < r) (hra : r < a) (u : lp E (ENNReal.ofReal p)) :
    let θ := (a - r) / (a - p)
    ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u‖ ^ r ≤
      (lp.powerGauge u) ^ θ *
        ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra.le)) u‖ ^ (a * (1 - θ)) := by
  have ha0 : 0 < a := hr0.trans hra
  simpa only [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hr0.le,
    ENNReal.toReal_ofReal ha0.le] using norm_inclusion_rpow_le_interpolation
      (ENNReal.ofReal_le_ofReal hpr) ((ENNReal.ofReal_lt_ofReal_iff ha0).mpr hra)
      ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hr0).ne' u

/-- Real-exponent norm interpolation inequality for `0 ≤ p ≤ r < a` with `0 < r`. -/
theorem norm_inclusion_ofReal_le_interpolation {p r a : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ r)
    (hr0 : 0 < r) (hra : r < a) (u : lp E (ENNReal.ofReal p)) :
    let θ := (a - r) / (a - p)
    ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u‖ ≤
      (lp.powerGauge u) ^ (θ / r) *
        ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra.le)) u‖ ^ (a * (1 - θ) / r) := by
  intro θ
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' _) _)
    (norm_inclusion_ofReal_rpow_le_interpolation hp0 hpr hr0 hra u) (one_div_pos.mpr hr0).le
  rwa [← Real.rpow_mul (lp.norm_nonneg' _), mul_one_div_cancel hr0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (lp.powerGauge_nonneg u) _)
      (Real.rpow_nonneg (lp.norm_nonneg' _) _),
    ← Real.rpow_mul (lp.powerGauge_nonneg u), ← Real.rpow_mul (lp.norm_nonneg' _),
    mul_one_div, mul_one_div] at hpow

end Interpolation

/-! ### Section 4: Coordinatewise Fatou property and Radon–Riesz convergence -/

section FatouAndRadonRiesz
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

private lemma sum_rpow_le_liminf_powerGauge {p : ℝ≥0∞} {u_n : ℕ → lp E p} {u : ∀ i, E i}
    (hp : 0 < p.toReal) (hlim : ∀ i, ‖u i‖ ≤ Filter.liminf (fun n ↦ ‖u_n n i‖) atTop)
    {M : ℝ} (hM : ∀ n, lp.powerGauge (u_n n) ≤ M) (s : Finset ι) :
    ∑ i ∈ s, ‖u i‖ ^ p.toReal ≤ Filter.liminf (fun n ↦ lp.powerGauge (u_n n)) atTop := by
  classical
  let g : ℕ → ℝ := fun n ↦ lp.powerGauge (u_n n)
  have hbdd_above : BddAbove {c : ℝ | ∀ᶠ n in atTop, c ≤ g n} := ⟨M, fun c hc ↦
    let ⟨n, hn⟩ := (hc.and (Eventually.of_forall hM)).exists; hn.1.trans hn.2⟩
  have h0_le : 0 ≤ Filter.liminf g atTop :=
    le_csSup hbdd_above (Eventually.of_forall fun n ↦ lp.powerGauge_nonneg (u_n n))
  set S := ∑ i ∈ s, ‖u i‖ ^ p.toReal
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (u i)) p.toReal
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · exact hS0.symm ▸ h0_le
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    rcases le_or_gt c 0 with hc0 | hc_pos
    · exact hc0.trans h0_le
    · let s_pos := s.filter fun i ↦ 0 < ‖u i‖
      have hS_eq : S = ∑ i ∈ s_pos, ‖u i‖ ^ p.toReal := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : 0 < ‖u i‖
        · rw [ite_eq_left hi]
        · rw [ite_eq_right hi, le_antisymm (not_lt.mp hi) (norm_nonneg _), Real.zero_rpow hp.ne']
      let r : ℝ := (c / S) ^ (1 / p.toReal)
      have hdiv_pos : 0 < c / S := div_pos hc_pos hS_pos
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hdiv_pos _
      have hr_lt : r < 1 :=
        Real.rpow_lt_one hdiv_pos.le ((div_lt_one hS_pos).mpr hc) (one_div_pos.mpr hp)
      have hr_pow : r ^ p.toReal = c / S := by
        rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      have hev_coord : ∀ i ∈ s_pos, ∀ᶠ n in atTop, r * ‖u i‖ < ‖u_n n i‖ := fun i hi ↦
        eventually_lt_of_lt_liminf
          ((mul_lt_of_lt_one_left (Finset.mem_filter.mp hi).2 hr_lt).trans_le (hlim i))
          ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ norm_nonneg (u_n n i))⟩
      refine le_csSup hbdd_above (((Filter.eventually_all_finset s_pos).mpr hev_coord).mono
        fun n hn ↦ ?_)
      calc c = (c / S) * S := (div_mul_cancel₀ c hS_pos.ne').symm
        _ = r ^ p.toReal * ∑ i ∈ s_pos, ‖u i‖ ^ p.toReal := by rw [hr_pow, hS_eq]
        _ = ∑ i ∈ s_pos, (r * ‖u i‖) ^ p.toReal := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (Real.mul_rpow hr_pos.le (norm_nonneg _)).symm
        _ ≤ ∑ i ∈ s_pos, ‖u_n n i‖ ^ p.toReal :=
            Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (by positivity) (hn i hi).le hp.le
        _ ≤ ‖u_n n‖ ^ p.toReal := lp.sum_rpow_le_norm_rpow hp (u_n n) s_pos
        _ = g n := (powerGauge_of_pos hp (u_n n)).symm

/-- **Coordinatewise Fatou membership** on `ℓ_p` (`0 < p < ∞`): if `‖u i‖ ≤ liminf_n ‖u_n n i‖`
for every `i` and `powerGauge (u_n n)` is uniformly bounded above, then `Memℓp u p`. -/
theorem memℓp_of_le_liminf_coord_norm {p : ℝ≥0∞} {u_n : ℕ → lp E p} {u : ∀ i, E i}
    (hp : 0 < p.toReal) (hlim : ∀ i, ‖u i‖ ≤ Filter.liminf (fun n ↦ ‖u_n n i‖) atTop)
    (hbdd : ∃ M, ∀ n, lp.powerGauge (u_n n) ≤ M) : Memℓp u p := by
  obtain ⟨M, hM⟩ := hbdd
  have hlim_le : Filter.liminf (fun n ↦ lp.powerGauge (u_n n)) atTop ≤ M :=
    csSup_le ⟨0, Eventually.of_forall fun n ↦ lp.powerGauge_nonneg (u_n n)⟩ fun c hc ↦
      let ⟨n, hn⟩ := (hc.and (Eventually.of_forall hM)).exists; hn.1.trans hn.2
  exact memℓp_gen' fun s ↦ (sum_rpow_le_liminf_powerGauge hp hlim hM s).trans hlim_le

/-- **Coordinatewise Fatou inequality** on `ℓ_p` (`0 < p < ∞`): if `‖u i‖ ≤ liminf_n ‖u_n n i‖`
for every `i` and `powerGauge (u_n n)` is uniformly bounded above, then
`powerGauge u ≤ liminf_n powerGauge (u_n n)`. -/
theorem powerGauge_le_liminf_of_le_liminf_coord_norm {p : ℝ≥0∞} {u_n : ℕ → lp E p} {u : lp E p}
    (hp : 0 < p.toReal) (hlim : ∀ i, ‖u i‖ ≤ Filter.liminf (fun n ↦ ‖u_n n i‖) atTop)
    (hbdd : ∃ M, ∀ n, lp.powerGauge (u_n n) ≤ M) :
    lp.powerGauge u ≤ Filter.liminf (fun n ↦ lp.powerGauge (u_n n)) atTop := by
  obtain ⟨M, hM⟩ := hbdd; rw [powerGauge_eq_tsum hp]
  exact ((lp.memℓp u).summable hp).tsum_le_of_sum_le (sum_rpow_le_liminf_powerGauge hp hlim hM)

/-- Coordinatewise norm convergence of a gauge-bounded sequence in `lp E p` (`0 < p < ∞`) implies
`Memℓp u p`. -/
theorem memℓp_of_tendsto_coord {p : ℝ≥0∞} {u_n : ℕ → lp E p} {u : ∀ i, E i}
    (hp : 0 < p.toReal) (htend : ∀ i, Tendsto (fun n ↦ u_n n i) atTop (𝓝 (u i)))
    (hbdd : ∃ M, ∀ n, lp.powerGauge (u_n n) ≤ M) : Memℓp u p :=
  memℓp_of_le_liminf_coord_norm hp (fun i ↦ (htend i).norm.liminf_eq.ge) hbdd

/-- Coordinatewise norm convergence of a gauge-bounded sequence in `lp E p` (`0 < p < ∞`) yields
`powerGauge u ≤ liminf_n powerGauge (u_n n)`. -/
theorem powerGauge_le_liminf_of_tendsto_coord {p : ℝ≥0∞} {u_n : ℕ → lp E p} {u : lp E p}
    (hp : 0 < p.toReal) (htend : ∀ i, Tendsto (fun n ↦ u_n n i) atTop (𝓝 (u i)))
    (hbdd : ∃ M, ∀ n, lp.powerGauge (u_n n) ≤ M) :
    lp.powerGauge u ≤ Filter.liminf (fun n ↦ lp.powerGauge (u_n n)) atTop :=
  powerGauge_le_liminf_of_le_liminf_coord_norm hp (fun i ↦ (htend i).norm.liminf_eq.ge) hbdd

private lemma norm_le_liminf_of_tendsto_weak {𝕜 : Type*} [RCLike 𝕜] [∀ i, NormedSpace 𝕜 (E i)]
    {p : ℝ≥0∞} {u_n : ℕ → lp E p} {u : ∀ i, E i} (hp : 0 < p.toReal)
    (hweak : ∀ i, Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u_n n i))
      atTop (𝓝 (toWeakSpace 𝕜 (E i) (u i))))
    (hbdd : ∃ M, ∀ n, lp.powerGauge (u_n n) ≤ M) (i : ι) :
    ‖u i‖ ≤ Filter.liminf (fun n ↦ ‖u_n n i‖) atTop := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (lp.powerGauge_nonneg (u_n 0)).trans (hM 0)
  have hp0 : p ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' 𝕜 (u i)
  have hg_cont : Continuous (fun x : WeakSpace 𝕜 (E i) ↦ (topDualPairing 𝕜 (E i)).flip x g) :=
    LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing 𝕜 (E i)).flip) g
  have hg_tend : Tendsto (fun n ↦ ‖g (u_n n i)‖) atTop (𝓝 ‖u i‖) := by
    have h1 := (hg_cont.tendsto (toWeakSpace 𝕜 (E i) (u i))).comp (hweak i)
    have h2 : ‖g (u i)‖ = ‖u i‖ := by rw [hg_eq, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact h2 ▸ h1.norm
  rw [← hg_tend.liminf_eq]
  have hbdd_coord : BddAbove {c : ℝ | ∀ᶠ n in atTop, c ≤ ‖u_n n i‖} := by
    refine ⟨M ^ (1 / p.toReal), fun c hc ↦ ?_⟩
    obtain ⟨n, hn⟩ := hc.exists
    have hun : ‖u_n n‖ ≤ M ^ (1 / p.toReal) := by
      rw [← Real.rpow_le_rpow_iff (lp.norm_nonneg' (u_n n)) (by positivity) hp,
        ← Real.rpow_mul hM0, one_div_mul_cancel hp.ne', Real.rpow_one, ← powerGauge_of_pos hp]
      exact hM n
    exact hn.trans ((lp.norm_apply_le_norm hp0 (u_n n) i).trans hun)
  refine csSup_le_csSup hbdd_coord ⟨0, Eventually.of_forall fun n : ℕ ↦ norm_nonneg _⟩ fun c hc ↦ ?_
  exact hc.mono fun n hn ↦ hn.trans (by simpa only [one_mul] using g.le_of_opNorm_le hg_norm _)

/-- Coordinatewise weak convergence of a gauge-bounded sequence in `lp E p` (`0 < p < ∞`) over
`ℝ` or `ℂ` implies `Memℓp u p`. -/
theorem memℓp_of_tendsto_coord_weak {𝕜 : Type*} [RCLike 𝕜] [∀ i, NormedSpace 𝕜 (E i)]
    {p : ℝ≥0∞} {u_n : ℕ → lp E p} {u : ∀ i, E i} (hp : 0 < p.toReal)
    (hweak : ∀ i, Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u_n n i))
      atTop (𝓝 (toWeakSpace 𝕜 (E i) (u i))))
    (hbdd : ∃ M, ∀ n, lp.powerGauge (u_n n) ≤ M) : Memℓp u p :=
  memℓp_of_le_liminf_coord_norm hp (norm_le_liminf_of_tendsto_weak hp hweak hbdd) hbdd

/-- Coordinatewise weak convergence of a gauge-bounded sequence in `lp E p` (`0 < p < ∞`) over
`ℝ` or `ℂ` yields `powerGauge u ≤ liminf_n powerGauge (u_n n)`. -/
theorem powerGauge_le_liminf_of_tendsto_coord_weak {𝕜 : Type*} [RCLike 𝕜]
    [∀ i, NormedSpace 𝕜 (E i)] {p : ℝ≥0∞} {u_n : ℕ → lp E p} {u : lp E p} (hp : 0 < p.toReal)
    (hweak : ∀ i, Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u_n n i))
      atTop (𝓝 (toWeakSpace 𝕜 (E i) (u i))))
    (hbdd : ∃ M, ∀ n, lp.powerGauge (u_n n) ≤ M) :
    lp.powerGauge u ≤ Filter.liminf (fun n ↦ lp.powerGauge (u_n n)) atTop :=
  powerGauge_le_liminf_of_le_liminf_coord_norm hp
    (norm_le_liminf_of_tendsto_weak hp hweak hbdd) hbdd

/-- **Radon–Riesz property on `ℓ_p` (`0 < p < ∞`)**, covering the quasi-Banach (`0 < p < 1`),
`p = 1`, and reflexive (`1 < p < ∞`) regimes: coordinatewise convergence together with convergence
of `ℓ_p` norms implies `‖u_n - u‖_p → 0`. -/
theorem tendsto_norm_sub_of_tendsto_coord_of_tendsto_norm {α : Type*} {l : Filter α} {p : ℝ≥0∞}
    (hp : 0 < p.toReal) {u_n : α → lp E p} {u : lp E p}
    (hcoord : ∀ i, Tendsto (fun n ↦ u_n n i) l (𝓝 (u i)))
    (hnorm : Tendsto (fun n ↦ ‖u_n n‖) l (𝓝 ‖u‖)) :
    Tendsto (fun n ↦ ‖u_n n - u‖) l (𝓝 0) := by
  classical
  suffices hpow : Tendsto (fun n ↦ ‖u_n n - u‖ ^ p.toReal) l (𝓝 0) by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p.toReal)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / p.toReal) (Or.inr (one_div_pos.mpr hp).le)
    have h1 := hcont.tendsto.comp hpow
    rw [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hp).ne'] at h1
    exact h1.congr fun n ↦ by
      rw [← Real.rpow_mul (lp.norm_nonneg' _), mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [Metric.tendsto_nhds]; intro ε hε
  have h2pos : 0 < (2 : ℝ) ^ (p.toReal + 2) := by positivity
  have hu_sum := lp.hasSum_norm hp u; rw [HasSum, Metric.tendsto_nhds] at hu_sum
  obtain ⟨F, hF⟩ := (hu_sum _ (div_pos hε h2pos)).exists
  have htail_u : ‖u‖ ^ p.toReal - ∑ i ∈ F, ‖u i‖ ^ p.toReal < ε / (2 : ℝ) ^ (p.toReal + 2) := by
    rwa [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (lp.sum_rpow_le_norm_rpow hp u F))] at hF
  have hhead_sub : Tendsto (fun n ↦ ∑ i ∈ F, ‖u_n n i - u i‖ ^ p.toReal) l (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := F)]
    refine tendsto_finsetSum F fun i _ ↦ ?_
    simpa only [sub_self, _root_.norm_zero, Real.zero_rpow hp.ne'] using
      ((hcoord i).sub_const (u i)).norm.rpow_const (Or.inr hp.le)
  have htail_tend : Tendsto (fun n ↦ ‖u_n n‖ ^ p.toReal - ∑ i ∈ F, ‖u_n n i‖ ^ p.toReal) l
      (𝓝 (‖u‖ ^ p.toReal - ∑ i ∈ F, ‖u i‖ ^ p.toReal)) :=
    (hnorm.rpow_const (Or.inr hp.le)).sub <|
      tendsto_finsetSum F fun i _ ↦ (hcoord i).norm.rpow_const (Or.inr hp.le)
  refine (((tendsto_order.mp hhead_sub).2 (ε / 2) (half_pos hε)).and
    ((tendsto_order.mp htail_tend).2 _ htail_u)).mono fun n ⟨hn1, hn2⟩ ↦ ?_
  let Q : lp E p → lp E p := fun v ↦ v - ∑ i ∈ F, lp.single p i (v i)
  have hQ_sub : Q (u_n n - u) = Q (u_n n) - Q u := by
    ext j
    simp only [Q, FunLike.coe_sub, FunLike.coe_sum, lp.single_apply, Pi.sub_apply, Finset.sum_apply,
      Pi.single_sub]
    rw [Finset.sum_sub_distrib]; abel
  have hsplit : ‖u_n n - u‖ ^ p.toReal =
      (∑ i ∈ F, ‖u_n n i - u i‖ ^ p.toReal) + lp.powerGauge (Q (u_n n) - Q u) := by
    have hcompl := lp.norm_compl_sum_single hp (u_n n - u) F
    rw [← hQ_sub, powerGauge_of_pos hp]
    simp only [Q, FunLike.coe_sub, Pi.sub_apply] at hcompl ⊢; linarith
  have hQ_gauge (v : lp E p) : lp.powerGauge (Q v) = ‖v‖ ^ p.toReal - ∑ i ∈ F, ‖v i‖ ^ p.toReal :=
    (powerGauge_of_pos hp (Q v)).trans (lp.norm_compl_sum_single hp v F)
  have hpow_alg : (2 : ℝ) ^ p.toReal *
      (ε / (2 : ℝ) ^ (p.toReal + 2) + ε / (2 : ℝ) ^ (p.toReal + 2)) = ε / 2 := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_two]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two p.toReal).ne']; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (lp.norm_nonneg' _) _), hsplit]
  have hsub_le := powerGauge_sub_le (Q (u_n n)) (Q u)
  rw [hQ_gauge (u_n n), hQ_gauge u] at hsub_le
  have hmul : (2 : ℝ) ^ p.toReal *
      ((‖u_n n‖ ^ p.toReal - ∑ i ∈ F, ‖u_n n i‖ ^ p.toReal) +
        (‖u‖ ^ p.toReal - ∑ i ∈ F, ‖u i‖ ^ p.toReal)) <
      (2 : ℝ) ^ p.toReal * (ε / (2 : ℝ) ^ (p.toReal + 2) + ε / (2 : ℝ) ^ (p.toReal + 2)) :=
    mul_lt_mul_of_pos_left (add_lt_add hn2 htail_u) (by positivity)
  linarith

/-- **Radon–Riesz convergence in `lp E p`** (`1 ≤ p < ∞`): coordinatewise convergence together with
norm convergence implies norm-topology convergence `Tendsto u_n l (𝓝 u)`. -/
theorem tendsto_of_tendsto_coord_of_tendsto_norm {α : Type*} {l : Filter α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {u_n : α → lp E p} {u : lp E p}
    (hcoord : ∀ i, Tendsto (fun n ↦ u_n n i) l (𝓝 (u i)))
    (hnorm : Tendsto (fun n ↦ ‖u_n n‖) l (𝓝 ‖u‖)) : Tendsto u_n l (𝓝 u) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_norm_sub_of_tendsto_coord_of_tendsto_norm
      (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp) hcoord hnorm

end FatouAndRadonRiesz
end lp

/-! ### Section 5: Hard thresholding and Jackson/Bernstein inequalities -/

namespace SequenceSpace
section HardThreshold
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- The coordinatewise hard-thresholding operator `H_β` at threshold `β : ℝ`, retaining coordinates
with `β ≤ ‖u i‖` and zeroing coordinates with `‖u i‖ < β`. -/
def hardThreshold (β : ℝ) (u : ∀ i, E i) : ∀ i, E i := fun i ↦ if β ≤ ‖u i‖ then u i else 0

theorem hardThreshold_def (β : ℝ) (u : ∀ i, E i) :
    hardThreshold β u = fun i ↦ if β ≤ ‖u i‖ then u i else 0 := (rfl)

@[simp, grind =] theorem hardThreshold_apply (β : ℝ) (u : ∀ i, E i) (i : ι) :
    hardThreshold β u i = if β ≤ ‖u i‖ then u i else 0 := (rfl)

/-- Hard thresholding acts as the identity on coordinates with `β ≤ ‖u i‖`. -/
theorem hardThreshold_eq_self_of_le {β : ℝ} {u : ∀ i, E i} {i : ι} (h : β ≤ ‖u i‖) :
    hardThreshold β u i = u i := ite_eq_left h

/-- Hard thresholding zeroes coordinates with `‖u i‖ < β`. -/
theorem hardThreshold_eq_zero_of_lt {β : ℝ} {u : ∀ i, E i} {i : ι} (h : ‖u i‖ < β) :
    hardThreshold β u i = 0 := ite_eq_right (not_le.mpr h)

/-- For `0 < β`, the non-vanishing locus `{i | hardThreshold β u i ≠ 0}` is `{i | β ≤ ‖u i‖}`. -/
theorem support_hardThreshold {β : ℝ} (hβ : 0 < β) (u : ∀ i, E i) :
    {i | hardThreshold β u i ≠ 0} = {i | β ≤ ‖u i‖} := by
  ext i; simp only [hardThreshold_apply, Set.mem_ofPred_eq]
  by_cases h : β ≤ ‖u i‖
  · rw [ite_eq_left h]; exact ⟨fun _ ↦ h, fun _ ↦ norm_pos_iff.mp (hβ.trans_le h)⟩
  · rw [ite_eq_right h]; exact ⟨fun h0 ↦ (h0 rfl).elim, fun h' ↦ (h h').elim⟩

/-- Pointwise norm of a hard-thresholded sequence. -/
theorem norm_hardThreshold_apply (β : ℝ) (u : ∀ i, E i) (i : ι) :
    ‖hardThreshold β u i‖ = if β ≤ ‖u i‖ then ‖u i‖ else 0 := by
  by_cases h : β ≤ ‖u i‖
  · rw [hardThreshold_eq_self_of_le h, ite_eq_left h]
  · rw [hardThreshold_eq_zero_of_lt (not_le.mp h), norm_zero, ite_eq_right h]

/-- Pointwise norm of the residual `hardThreshold β u - u`. -/
theorem norm_hardThreshold_sub_apply (β : ℝ) (u : ∀ i, E i) (i : ι) :
    ‖hardThreshold β u i - u i‖ = if β ≤ ‖u i‖ then 0 else ‖u i‖ := by
  by_cases h : β ≤ ‖u i‖
  · rw [hardThreshold_eq_self_of_le h, sub_self, norm_zero, ite_eq_left h]
  · rw [hardThreshold_eq_zero_of_lt (not_le.mp h), zero_sub, norm_neg, ite_eq_right h]

end HardThreshold
end SequenceSpace

namespace lp
section HardThresholdLp
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- For `0 ≤ q < ∞` and `0 < β`, hard thresholding maps every `u : lp E q` into `lp E 0`. -/
theorem memℓp_zero_hardThreshold {q : ℝ≥0∞} (hq : q ≠ ∞) {β : ℝ} (hβ : 0 < β) (u : lp E q) :
    Memℓp (SequenceSpace.hardThreshold β u) 0 := by
  rw [memℓp_zero_iff, SequenceSpace.support_hardThreshold hβ]
  rcases eq_or_ne q 0 with rfl | hq0
  · exact (lp.memℓp u).finite_dsupport.subset fun i hi ↦ norm_pos_iff.mp (hβ.trans_le hi)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    have hfin : {i : ι | β ^ q.toReal ≤ ‖u i‖ ^ q.toReal}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using
        ((lp.memℓp u).summable hq_pos).tendsto_cofinite_zero.eventually_lt_const
          (Real.rpow_pos_of_pos hβ q.toReal)
    exact hfin.subset fun i hi ↦ Real.rpow_le_rpow hβ.le hi hq_pos.le

/-- Hard thresholding of `u : lp E q` (`q ≠ ∞`, `0 < β`) bundled in `lp E 0`. -/
def hardThresholdLp0 {q : ℝ≥0∞} (hq : q ≠ ∞) {β : ℝ} (hβ : 0 < β) (u : lp E q) : lp E 0 :=
  ⟨SequenceSpace.hardThreshold β u, memℓp_zero_hardThreshold hq hβ u⟩

theorem hardThresholdLp0_def {q : ℝ≥0∞} (hq : q ≠ ∞) {β : ℝ} (hβ : 0 < β) (u : lp E q) :
    hardThresholdLp0 hq hβ u =
      ⟨SequenceSpace.hardThreshold β u, memℓp_zero_hardThreshold hq hβ u⟩ := (rfl)

@[simp, grind =] theorem hardThresholdLp0_apply {q : ℝ≥0∞} (hq : q ≠ ∞) {β : ℝ} (hβ : 0 < β)
    (u : lp E q) (i : ι) : hardThresholdLp0 hq hβ u i = SequenceSpace.hardThreshold β u i := (rfl)

/-- Hard thresholding of `u : lp E q` (`q ≠ ∞`, `0 < β`) bundled in `lp E p` for `0 ≤ p ≤ ∞`. -/
def hardThresholdLp (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ ∞) {β : ℝ} (hβ : 0 < β)
    (u : lp E q) : lp E p := lp.inclusion zero_le (lp.hardThresholdLp0 hq hβ u)

theorem hardThresholdLp_def (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ ∞) {β : ℝ} (hβ : 0 < β)
    (u : lp E q) :
    hardThresholdLp p hq hβ u = lp.inclusion zero_le (lp.hardThresholdLp0 hq hβ u) := (rfl)

@[simp, grind =] theorem hardThresholdLp_apply (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ ∞) {β : ℝ}
    (hβ : 0 < β) (u : lp E q) (i : ι) :
    hardThresholdLp p hq hβ u i = SequenceSpace.hardThreshold β u i := (rfl)

/-- **Jackson inequality for hard thresholding**: for `0 ≤ q ≤ τ < ∞` with `τ ≠ 0` and `0 < β`,
`‖hardThresholdLp τ u - inclusion u‖_τ ^ τ ≤ powerGauge u * β ^ (τ - q)`. -/
theorem norm_hardThresholdLp_sub_inclusion_rpow_le {q τ : ℝ≥0∞} (hqτ : q ≤ τ) (hτ : τ ≠ ∞)
    (hτ0 : τ ≠ 0) {β : ℝ} (hβ : 0 < β) (u : lp E q) :
    ‖lp.hardThresholdLp τ (ne_top_of_le_ne_top hτ hqτ) hβ u - lp.inclusion hqτ u‖ ^ τ.toReal ≤
      lp.powerGauge u * β ^ (τ.toReal - q.toReal) := by
  have hq : q ≠ ∞ := ne_top_of_le_ne_top hτ hqτ
  have hτ_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτ
  have hqτ' : q.toReal ≤ τ.toReal := ENNReal.toReal_mono hτ hqτ
  let f : ∀ i, E i := u
  have hcoord (i : ι) : ‖(lp.hardThresholdLp τ hq hβ u - lp.inclusion hqτ u) i‖ =
      if β ≤ ‖f i‖ then 0 else ‖f i‖ := SequenceSpace.norm_hardThreshold_sub_apply β f i
  rw [lp.norm_rpow_eq_tsum hτ_pos]
  rcases eq_or_ne q 0 with rfl | hq0
  · let S : Finset ι := (lp.memℓp u).finite_dsupport.toFinset
    rw [ENNReal.toReal_zero, sub_zero, powerGauge_zero_exp, lp.norm_eq_card_dsupport,
      tsum_eq_sum (s := S)]
    · refine (Finset.sum_le_sum (g := fun _ ↦ β ^ τ.toReal) fun i _ ↦ ?_).trans_eq (by simp [S])
      rw [hcoord i]; split_ifs with hi
      · rw [Real.zero_rpow hτ_pos.ne']; positivity
      · exact Real.rpow_le_rpow (norm_nonneg _) (not_le.mp hi).le hτ_pos.le
    · intro i hi
      have hfi : f i = 0 := by
        simpa only [f, S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hi
      rw [hcoord i, hfi, _root_.norm_zero, ite_self, Real.zero_rpow hτ_pos.ne']
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    refine hasSum_le (fun i ↦ ?_)
      (((lp.memℓp (lp.hardThresholdLp τ hq hβ u - lp.inclusion hqτ u)).summable hτ_pos).hasSum)
      ((hasSum_powerGauge hq_pos u).mul_right (β ^ (τ.toReal - q.toReal)))
    rw [hcoord i]; split_ifs with hi
    · rw [Real.zero_rpow hτ_pos.ne']; positivity
    · rcases (norm_nonneg (f i)).eq_or_lt with hfi0 | hfi_pos
      · rw [← hfi0, Real.zero_rpow hτ_pos.ne']; positivity
      · rw [show ‖f i‖ ^ τ.toReal = ‖f i‖ ^ q.toReal * ‖f i‖ ^ (τ.toReal - q.toReal) by
          rw [← Real.rpow_add hfi_pos, add_sub_cancel]]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (not_le.mp hi).le (sub_nonneg.mpr hqτ'))
          (by positivity)

/-- Real-exponent Jackson inequality for hard thresholding (`0 ≤ q ≤ τ`, `0 < τ`, `0 < β`). -/
theorem norm_hardThresholdLp_ofReal_sub_inclusion_rpow_le {q τ : ℝ} (hq0 : 0 ≤ q) (hqτ : q ≤ τ)
    (hτ0 : 0 < τ) {β : ℝ} (hβ : 0 < β) (u : lp E (ENNReal.ofReal q)) :
    ‖lp.hardThresholdLp (ENNReal.ofReal τ) ENNReal.ofReal_ne_top hβ u -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqτ) u‖ ^ τ ≤
      lp.powerGauge u * β ^ (τ - q) := by
  simpa only [ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal hτ0.le] using
    norm_hardThresholdLp_sub_inclusion_rpow_le (ENNReal.ofReal_le_ofReal hqτ)
      ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hτ0).ne' hβ u

/-- **Bernstein inequality for hard thresholding**: for `0 ≤ p ≤ q < ∞` and `0 < β`,
`powerGauge (hardThresholdLp p u) ≤ powerGauge u * β ^ (p - q)`. -/
theorem powerGauge_hardThresholdLp_le {p q : ℝ≥0∞} (hpq : p ≤ q) (hq : q ≠ ∞) {β : ℝ}
    (hβ : 0 < β) (u : lp E q) :
    lp.powerGauge (lp.hardThresholdLp p hq hβ u) ≤
      lp.powerGauge u * β ^ (p.toReal - q.toReal) := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  let f : ∀ i, E i := u
  have hsupp := SequenceSpace.support_hardThreshold hβ f
  rcases eq_or_ne q 0 with rfl | hq0
  · obtain rfl : p = 0 := nonpos_iff_eq_zero.mp hpq
    simp only [ENNReal.toReal_zero, sub_self, Real.rpow_zero, mul_one, powerGauge_zero_exp,
      lp.norm_eq_card_dsupport]
    have hsub : (lp.memℓp (lp.hardThresholdLp 0 hq hβ u)).finite_dsupport.toFinset ⊆
        (lp.memℓp u).finite_dsupport.toFinset := fun i hi ↦ by
      simp only [Set.Finite.mem_toFinset] at hi ⊢
      exact norm_pos_iff.mp (hβ.trans_le (Set.ext_iff.mp hsupp i |>.mp hi))
    exact_mod_cast Finset.card_le_card hsub
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    rcases eq_or_ne p 0 with rfl | hp0
    · let Sβ : Finset ι := (lp.memℓp (lp.hardThresholdLp 0 hq hβ u)).finite_dsupport.toFinset
      rw [ENNReal.toReal_zero, zero_sub, powerGauge_zero_exp, lp.norm_eq_card_dsupport]
      have hsum_le : (Sβ.card : ℝ) * β ^ q.toReal ≤ lp.powerGauge u := by
        rw [powerGauge_of_pos hq_pos]
        refine (by simp : (Sβ.card : ℝ) * β ^ q.toReal = ∑ _i ∈ Sβ, β ^ q.toReal).trans_le ?_
        refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (lp.sum_rpow_le_norm_rpow hq_pos u Sβ)
        exact Real.rpow_le_rpow hβ.le
          (Set.ext_iff.mp hsupp i |>.mp ((Set.Finite.mem_toFinset _).mp hi)) hq_pos.le
      calc (Sβ.card : ℝ) = (Sβ.card : ℝ) * β ^ q.toReal * β ^ (-q.toReal) := by
            rw [mul_assoc, ← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ lp.powerGauge u * β ^ (-q.toReal) :=
            mul_le_mul_of_nonneg_right hsum_le (by positivity)
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
      have hpq' : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
      refine hasSum_le (fun i ↦ ?_)
        (hasSum_powerGauge hp_pos (lp.hardThresholdLp p hq hβ u))
        ((hasSum_powerGauge hq_pos u).mul_right (β ^ (p.toReal - q.toReal)))
      have hcoord : ‖(lp.hardThresholdLp p hq hβ u) i‖ = if β ≤ ‖f i‖ then ‖f i‖ else 0 :=
        SequenceSpace.norm_hardThreshold_apply β f i
      rw [hcoord]; split_ifs with hi
      · rw [show ‖f i‖ ^ p.toReal = ‖f i‖ ^ q.toReal * ‖f i‖ ^ (p.toReal - q.toReal) by
          rw [← Real.rpow_add (hβ.trans_le hi), add_sub_cancel]]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hβ hi (sub_nonpos.mpr hpq')) (by positivity)
      · rw [Real.zero_rpow hp_pos.ne']; positivity

/-- Real-exponent Bernstein inequality for hard thresholding (`0 ≤ p ≤ q`, `0 < β`). -/
theorem powerGauge_hardThresholdLp_ofReal_le {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) {β : ℝ}
    (hβ : 0 < β) (u : lp E (ENNReal.ofReal q)) :
    lp.powerGauge (lp.hardThresholdLp (ENNReal.ofReal p) ENNReal.ofReal_ne_top hβ u) ≤
      lp.powerGauge u * β ^ (p - q) := by
  simpa only [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (hp0.trans hpq)] using
    powerGauge_hardThresholdLp_le (ENNReal.ofReal_le_ofReal hpq) ENNReal.ofReal_ne_top hβ u

end HardThresholdLp
end lp
