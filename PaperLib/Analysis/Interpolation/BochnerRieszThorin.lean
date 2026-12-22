/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.WeightedBochnerLp
public import TauCeti.Analysis.Normed.Lp.Finsupp

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Riesz–Thorin Complex Interpolation for Bochner Sequence Spaces

Complex Riesz–Thorin interpolation for unweighted (`lp`) and weighted (`SequenceSpace.WeightedLp`)
Bochner sequence spaces over `ℂ` (Hytönen–van Neerven–Veraar–Weis, *Analysis in Banach Spaces
Vol. I*, Theorem 2.2.1), via Hadamard's three-lines theorem and Hahn–Banach vector duality.

## Main declarations

* `Interpolation.lpOfFinsuppLM`, `Interpolation.denseRange_lpOfFinsuppLM`,
  `Interpolation.weightedLpOfFinsupp`, `Interpolation.weightedLpOfFinsuppLM`,
  `Interpolation.denseRange_weightedLpOfFinsuppLM`:
  canonical linear embeddings of `ι →₀ B` into `lp` (over `Finsupp.toLp`) and
  `SequenceSpace.WeightedLp w B p`, dense for `1 ≤ p < ∞`.
* `Interpolation.memℓp_lp_rieszThorin_of_finsupp`,
  `Interpolation.norm_lp_rieszThorin_le_of_finsupp`, `Interpolation.lpInterpCLM`,
  `Interpolation.norm_lpInterpCLM_le`: unweighted `lp` Riesz–Thorin interpolation.
* `Interpolation.memℓp_weightedLp_rieszThorin_of_finsupp`,
  `Interpolation.norm_weightedLp_rieszThorin_le_of_finsupp`, `Interpolation.weightedLpInterpCLM`,
  `Interpolation.norm_weightedLpInterpCLM_le`, `Interpolation.weightedLpInterpCLM_hasSum_coord`,
  `Interpolation.memℓp_weightedLp_apply_of_tendsto`,
  `Interpolation.norm_weightedLp_apply_le_of_tendsto`: weighted `WeightedLp` interpolation.
* `Interpolation.weightedLpInterpOneTopCLM`,
  `Interpolation.norm_weightedLpInterpOneTopCLM_le_rpow`,
  `Interpolation.norm_weightedLpInterpOneTopCLM_le_max`: `(1, ∞)` endpoint interpolation.

## References

* Lukas Köhldorfer, Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*,
  arXiv:2407.16416 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Interpolation

/-! ### 1. Finitely Supported Embeddings into `lp` and `WeightedLp` -/

section FinsuppEmbed

variable {ι B : Type*} [NormedAddCommGroup B]

/-- Linear embedding of `ι →₀ B` into `lp (fun _ : ι ↦ B) p`. -/
def lpOfFinsuppLM (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 B] [IsBoundedSMul 𝕜 B] (p : ℝ≥0∞) :
    (ι →₀ B) →ₗ[𝕜] lp (fun _ : ι ↦ B) p where
  toFun := Finsupp.toLp p
  map_add' := map_add (Finsupp.toLp p)
  map_smul' := Finsupp.toLp_smul

/-- Definitional expansion of `lpOfFinsuppLM`. -/
theorem lpOfFinsuppLM_def (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 B] [IsBoundedSMul 𝕜 B]
    (p : ℝ≥0∞) :
    (lpOfFinsuppLM 𝕜 p : (ι →₀ B) →ₗ[𝕜] lp (fun _ : ι ↦ B) p) =
      { toFun := Finsupp.toLp p, map_add' := map_add (Finsupp.toLp p),
        map_smul' := Finsupp.toLp_smul } := by rw [lpOfFinsuppLM]

@[simp, grind =] theorem lpOfFinsuppLM_apply {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 B]
    [IsBoundedSMul 𝕜 B] (p : ℝ≥0∞) (f : ι →₀ B) :
    lpOfFinsuppLM 𝕜 p f = Finsupp.toLp p f := by rw [lpOfFinsuppLM]; rfl

/-- The image of `lpOfFinsuppLM 𝕜 p` is dense in `lp (fun _ : ι ↦ B) p` whenever `1 ≤ p < ∞`. -/
theorem denseRange_lpOfFinsuppLM (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (lpOfFinsuppLM 𝕜 p : (ι →₀ B) →ₗ[𝕜] lp (fun _ : ι ↦ B) p) := by
  classical
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single hp x) (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩
  rw [lpOfFinsuppLM_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finsupp.toLp_single i (x i)

/-- Embed a finitely supported sequence `f : ι →₀ B` into `SequenceSpace.WeightedLp p w hw B`. -/
def weightedLpOfFinsupp (p : ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (f : ι →₀ B) :
    SequenceSpace.WeightedLp p w hw B :=
  SequenceSpace.WeightedLp.ofMemℓp (⇑f) ((memℓp_zero (f.support.finite_toSet.subset fun i hi ↦ by
    simp only [ne_eq, Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0; exact hi (by simp [h0]))).of_exponent_ge zero_le)

/-- Definitional expansion of `weightedLpOfFinsupp`. -/
theorem weightedLpOfFinsupp_def (p : ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (f : ι →₀ B) :
    weightedLpOfFinsupp p w hw f = SequenceSpace.WeightedLp.ofMemℓp (⇑f)
      ((memℓp_zero (f.support.finite_toSet.subset fun i hi ↦ by
        simp only [ne_eq, Finset.mem_coe, Finsupp.mem_support_iff]
        intro h0; exact hi (by simp [h0]))).of_exponent_ge zero_le) := by rw [weightedLpOfFinsupp]

@[simp, grind =] theorem weightedLpOfFinsupp_apply (p : ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : ι →₀ B) (i : ι) :
    weightedLpOfFinsupp p w hw f i = f i := by
  rw [weightedLpOfFinsupp, SequenceSpace.WeightedLp.ofMemℓp_apply]

@[simp] theorem weightedLpOfFinsupp_zero (p : ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    weightedLpOfFinsupp p w hw (0 : ι →₀ B) = 0 :=
  SequenceSpace.WeightedLp.ext fun i ↦ by simp [weightedLpOfFinsupp_apply]

@[simp] theorem weightedLpOfFinsupp_add (p : ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (f g : ι →₀ B) :
    weightedLpOfFinsupp p w hw (f + g) =
      weightedLpOfFinsupp p w hw f + weightedLpOfFinsupp p w hw g :=
  SequenceSpace.WeightedLp.ext fun i ↦ by simp [weightedLpOfFinsupp_apply]

@[simp] theorem weightedLpOfFinsupp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 B]
    (p : ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (c : 𝕜) (f : ι →₀ B) :
    weightedLpOfFinsupp p w hw (c • f) = c • weightedLpOfFinsupp p w hw f :=
  SequenceSpace.WeightedLp.ext fun i ↦ by simp [weightedLpOfFinsupp_apply]

@[simp] theorem weightedLpOfFinsupp_single [DecidableEq ι] (p : ℝ≥0∞) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (i : ι) (b : B) :
    weightedLpOfFinsupp p w hw (Finsupp.single i b) = SequenceSpace.WeightedLp.single p i b := by
  ext j; by_cases h : j = i <;>
    simp [weightedLpOfFinsupp_apply, SequenceSpace.WeightedLp.single_apply, h]

/-- Linear embedding of `ι →₀ B` into `SequenceSpace.WeightedLp p w hw B`. -/
def weightedLpOfFinsuppLM (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B]
    (p : ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (ι →₀ B) →ₗ[𝕜] SequenceSpace.WeightedLp p w hw B where
  toFun := weightedLpOfFinsupp p w hw
  map_add' := weightedLpOfFinsupp_add p w hw
  map_smul' := weightedLpOfFinsupp_smul p w hw

/-- Definitional expansion of `weightedLpOfFinsuppLM`. -/
theorem weightedLpOfFinsuppLM_def (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B]
    (p : ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (weightedLpOfFinsuppLM 𝕜 p w hw : (ι →₀ B) →ₗ[𝕜] SequenceSpace.WeightedLp p w hw B) =
      { toFun := weightedLpOfFinsupp p w hw, map_add' := weightedLpOfFinsupp_add p w hw,
        map_smul' := weightedLpOfFinsupp_smul p w hw } := by rw [weightedLpOfFinsuppLM]

@[simp, grind =] theorem weightedLpOfFinsuppLM_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 B]
    (p : ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (f : ι →₀ B) :
    weightedLpOfFinsuppLM 𝕜 p w hw f = weightedLpOfFinsupp p w hw f := by
  rw [weightedLpOfFinsuppLM]; rfl

/-- The image of `weightedLpOfFinsuppLM 𝕜 p w hw` is dense in `SequenceSpace.WeightedLp p w hw B`
whenever `1 ≤ p < ∞`. -/
theorem denseRange_weightedLpOfFinsuppLM (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ι → ℝ} {hw : ∀ i, 0 < w i} (hp : p ≠ ∞) :
    DenseRange (weightedLpOfFinsuppLM 𝕜 p w hw :
      (ι →₀ B) →ₗ[𝕜] SequenceSpace.WeightedLp p w hw B) := by
  classical
  intro x
  refine mem_closure_of_tendsto (SequenceSpace.WeightedLp.hasSum_single hp x)
    (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩
  rw [weightedLpOfFinsuppLM_apply, ← weightedLpOfFinsuppLM_apply (𝕜 := 𝕜), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [weightedLpOfFinsuppLM_apply, weightedLpOfFinsupp_single]

end FinsuppEmbed

/-! ### 2. Core Unweighted `lp` Riesz–Thorin Interpolation -/

section CoreLp

private noncomputable def rtSlope (a₀ a₁ θ : ℝ) : ℝ :=
  (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

private noncomputable def rtExpo (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ :=
  1 + (z - θ) * (rtSlope a₀ a₁ θ : ℂ)

private theorem rtExpo_self (a₀ a₁ θ : ℝ) : rtExpo a₀ a₁ θ θ = 1 := by simp [rtExpo]

private theorem re_rtExpo (a₀ a₁ θ : ℝ) (z : ℂ) :
    (rtExpo a₀ a₁ θ z).re = 1 + (z.re - θ) * rtSlope a₀ a₁ θ := by simp [rtExpo]

private theorem abs_re_rtExpo_sub_one_le (a₀ a₁ θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    |(rtExpo a₀ a₁ θ z).re - 1| ≤ |rtSlope a₀ a₁ θ| := by
  rw [re_rtExpo, add_sub_cancel_left, abs_mul]
  have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
  simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (rtSlope a₀ a₁ θ))

private theorem re_rtExpo_mul {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    (rtExpo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rw [re_rtExpo, rtSlope]
  rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 :=
      ⟨by nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁],
       by nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]⟩
    simp
  · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]; ring

private noncomputable def rtVecPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : ℂ) (v : E) : E := by
  classical
  exact if v = 0 then 0 else Complex.exp ((w - 1) * (Real.log ‖v‖ : ℂ)) • v

private theorem rtVecPow_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E) :
    rtVecPow 1 v = v := by classical by_cases hv : v = 0 <;> simp [rtVecPow, hv]

private theorem rtVecPow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (w : ℂ) :
    rtVecPow w (0 : E) = 0 := by classical simp [rtVecPow]

private theorem norm_rtVecPow_eq_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : ℂ) {v : E} (hv : v ≠ 0) : ‖rtVecPow w v‖ = ‖v‖ ^ w.re := by
  classical
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [rtVecPow, ite_eq_right_iff.mpr fun h ↦ absurd h hv, norm_smul, Complex.norm_exp,
    show ((w - 1) * (Real.log ‖v‖ : ℂ)).re = Real.log ‖v‖ * (w.re - 1) by simp [mul_comm],
    ← Real.rpow_def_of_pos hpos, ← Real.rpow_add_one hpos.ne', sub_add_cancel]

private theorem norm_rtVecPow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : ℂ) (v : E) : ‖rtVecPow w v‖ ≤ ‖v‖ ^ w.re := by
  by_cases hv : v = 0
  · simp [hv, rtVecPow_zero, Real.rpow_nonneg]
  · exact (norm_rtVecPow_eq_of_ne_zero w hv).le

private noncomputable def rtScalarPow (w : ℂ) (r : ℝ) : ℂ :=
  if r ≤ 0 then 0 else Complex.exp ((w - 1) * (Real.log r : ℂ)) * (r : ℂ)

private theorem rtScalarPow_one_of_nonneg {r : ℝ} (hr : 0 ≤ r) : rtScalarPow 1 r = (r : ℂ) := by
  by_cases h0 : r ≤ 0 <;> [simp [rtScalarPow, le_antisymm h0 hr]; simp [rtScalarPow, h0]]

private theorem norm_rtScalarPow_eq_of_pos (w : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖rtScalarPow w r‖ = r ^ w.re := by
  rw [rtScalarPow, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hr), norm_mul,
    Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hr.le,
    show ((w - 1) * (Real.log r : ℂ)).re = Real.log r * (w.re - 1) by simp [mul_comm],
    ← Real.rpow_def_of_pos hr, ← Real.rpow_add_one hr.ne', sub_add_cancel]

private theorem finsupp_sum_single_apply {ι E : Type*} [AddCommMonoid E] [DecidableEq ι]
    (s : Finset ι) (c : ι → E) (k : ι) :
    (∑ j ∈ s, Finsupp.single j (c j)) k = if k ∈ s then c k else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finsupp.single_apply]
    by_cases hka : k = a
    · subst hka; simp [ha]
    · simp [hka]

private theorem norm_toLp_rtVecPow_le_one {ι B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {s₀ s₁ s rk : ℝ≥0∞} (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    {z : ℂ} (_hz : z.re ∈ Set.Icc (0 : ℝ) 1)
    (hrk : (rk⁻¹).toReal = (1 - z.re) * (s₀⁻¹).toReal + z.re * (s₁⁻¹).toReal)
    (hrk1 : 1 ≤ rk) (f : ι →₀ B) (hf : ‖Finsupp.toLp s f‖ ≤ 1) :
    let W := rtExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z
    ‖Finsupp.toLp rk (∑ i ∈ f.support, Finsupp.single i (rtVecPow W (f i)))‖ ≤ 1 := by
  classical
  have hs1 : 1 ≤ s := TauCeti.one_le_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hrk_pos : 0 < rk := zero_lt_one.trans_le hrk1
  let _ : Fact (1 ≤ s) := ⟨hs1⟩
  let _ : Fact (1 ≤ rk) := ⟨hrk1⟩
  let W := rtExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z
  let fz : ι →₀ B := ∑ i ∈ f.support, Finsupp.single i (rtVecPow W (f i))
  have hfz : ∀ i, fz i = rtVecPow W (f i) := fun i ↦ by
    rw [finsupp_sum_single_apply]
    split_ifs with hi <;> [rfl; rw [Finsupp.notMem_support_iff.1 hi, rtVecPow_zero]]
  have hinv := TauCeti.inv_eq_ofReal_of_inv_eq (zero_lt_one.trans_le hs₀).ne'
    (zero_lt_one.trans_le hs₁).ne' (Set.Ioo_subset_Icc_self hθ) hs
  have hnn : 0 ≤ (1 - θ) * (s₀⁻¹).toReal + θ * (s₁⁻¹).toReal :=
    add_nonneg (mul_nonneg (sub_pos.2 hθ.2).le ENNReal.toReal_nonneg)
      (mul_nonneg hθ.1.le ENNReal.toReal_nonneg)
  have hW_mul : W.re * (s⁻¹).toReal = (rk⁻¹).toReal := by
    rw [hinv, ENNReal.toReal_ofReal hnn]
    exact (re_rtExpo_mul ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ z).trans hrk.symm
  rcases eq_or_ne rk ∞ with rfl | hrk_top
  · refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
    rw [Finsupp.toLp_apply, hfz i]
    by_cases h0 : (s⁻¹).toReal = 0
    · have h0' : (1 - θ) * (s₀⁻¹).toReal + θ * (s₁⁻¹).toReal = 0 := by
        rwa [hinv, ENNReal.toReal_ofReal hnn] at h0
      have ha₀ : (s₀⁻¹).toReal = 0 := by
        nlinarith [sub_pos.2 hθ.2,
          mul_nonneg (sub_pos.2 hθ.2).le (ENNReal.toReal_nonneg (a := s₀⁻¹)),
          mul_nonneg hθ.1.le (ENNReal.toReal_nonneg (a := s₁⁻¹))]
      have ha₁ : (s₁⁻¹).toReal = 0 := by
        nlinarith [hθ.1,
          mul_nonneg (sub_pos.2 hθ.2).le (ENNReal.toReal_nonneg (a := s₀⁻¹)),
          mul_nonneg hθ.1.le (ENNReal.toReal_nonneg (a := s₁⁻¹))]
      have hs_top : s = ∞ := by rw [← ENNReal.inv_eq_zero, hinv, ENNReal.ofReal_eq_zero]; linarith
      subst hs_top
      rw [show rtVecPow W (f i) = rtVecPow 1 (f i) from
        congrArg (fun x ↦ rtVecPow x _) (by simp [W, rtExpo, rtSlope, ha₀, ha₁]), rtVecPow_one,
        ← Finsupp.toLp_apply ∞ f i]
      exact (lp.norm_apply_le_norm hs_pos.ne' (Finsupp.toLp ∞ f) i).trans hf
    · rw [ENNReal.inv_top, ENNReal.toReal_zero, mul_eq_zero] at hW_mul
      exact (norm_rtVecPow_le W (f i)).trans (by rw [hW_mul.resolve_right h0, Real.rpow_zero])
  · have hrk_toReal : 0 < rk.toReal := ENNReal.toReal_pos hrk_pos.ne' hrk_top
    have hs_inv_pos : 0 < (s⁻¹).toReal := by
      by_contra hle
      rw [le_antisymm (not_lt.1 hle) ENNReal.toReal_nonneg, mul_zero] at hW_mul
      linarith [ENNReal.toReal_inv rk ▸ inv_pos.2 hrk_toReal]
    have hs_top : s ≠ ∞ := by rintro rfl; simp at hs_inv_pos
    have hs_toReal : 0 < s.toReal := ENNReal.toReal_pos hs_pos.ne' hs_top
    have hW_eq : W.re = s.toReal / rk.toReal := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv] at hW_mul
      field_simp [hs_toReal.ne', hrk_toReal.ne'] at hW_mul ⊢; linarith
    refine lp.norm_le_of_forall_sum_le hrk_toReal zero_le_one fun t ↦ ?_
    rw [Real.one_rpow]
    calc ∑ i ∈ t, ‖Finsupp.toLp rk fz i‖ ^ rk.toReal
        = ∑ i ∈ t, ‖Finsupp.toLp s f i‖ ^ s.toReal := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finsupp.toLp_apply, Finsupp.toLp_apply, hfz i]
          by_cases hfi : f i = 0
          · simp [hfi, rtVecPow_zero, hrk_toReal.ne', hs_toReal.ne']
          · rw [norm_rtVecPow_eq_of_ne_zero W hfi, ← Real.rpow_mul (norm_nonneg _), hW_eq,
              div_mul_cancel₀ _ hrk_toReal.ne']
      _ ≤ ‖Finsupp.toLp s f‖ ^ s.toReal := lp.sum_rpow_le_norm_rpow hs_toReal (Finsupp.toLp s f) t
      _ ≤ 1 := (Real.rpow_le_rpow (lp.norm_nonneg' _) hf hs_toReal.le).trans_eq (Real.one_rpow _)

private theorem norm_rtScalarPow_sum_le_one {ι : Type*}
    {s₀ s₁ s rk : ℝ≥0∞} (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1)
    (hrk : (rk⁻¹).toReal = (1 - z.re) * (s₀⁻¹).toReal + z.re * (s₁⁻¹).toReal)
    (hrk1 : 1 ≤ rk) (g : ι →₀ ℝ) (hg_nonneg : ∀ j, 0 ≤ g j) (hg : ‖Finsupp.toLp s g‖ ≤ 1) :
    let W := rtExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z
    (rk = ∞ → ∀ j ∈ g.support, ‖rtScalarPow W (g j)‖ ≤ 1) ∧
    (rk ≠ ∞ → (∑ j ∈ g.support, ‖rtScalarPow W (g j)‖ ^ rk.toReal) ^ (1 / rk.toReal) ≤ 1) := by
  classical
  let _ : Fact (1 ≤ rk) := ⟨hrk1⟩
  have hrk_pos : 0 < rk := zero_lt_one.trans_le hrk1
  let W := rtExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z
  let gc : ι →₀ ℂ := Finsupp.onFinset g.support (fun j ↦ (g j : ℂ)) fun j hj ↦
    Finsupp.mem_support_iff.2 fun h0 ↦ hj (by simp [h0])
  have hgc_supp : gc.support = g.support := by ext j; simp [gc]
  have hgc_norm : ‖Finsupp.toLp s gc‖ ≤ 1 := by
    rwa [show ‖Finsupp.toLp s gc‖ = ‖Finsupp.toLp s g‖ by
      rw [← lp.norm_toNorm, ← lp.norm_toNorm (x := Finsupp.toLp s g)]
      exact congrArg norm (lp.ext <| funext fun j ↦ by simp [lp.toNorm, gc])]
  have hvec := norm_toLp_rtVecPow_le_one hs₀ hs₁ hθ hs hz hrk hrk1 gc hgc_norm
  let gz := Finsupp.toLp rk (∑ j ∈ gc.support, Finsupp.single j (rtVecPow W (gc j)))
  have hgz_eq : ∀ j ∈ g.support, ‖gz j‖ = ‖rtScalarPow W (g j)‖ := fun j hj ↦ by
    have hj_pos : 0 < g j := lt_of_le_of_ne (hg_nonneg j) (Ne.symm (Finsupp.mem_support_iff.1 hj))
    rw [Finsupp.toLp_apply, finsupp_sum_single_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (hgc_supp.symm ▸ hj) h),
      norm_rtVecPow_eq_of_ne_zero W (by simp [gc, hj_pos.ne']),
      norm_rtScalarPow_eq_of_pos W hj_pos]
    simp [gc, Real.norm_of_nonneg hj_pos.le]
  refine ⟨?_, fun hrk_top ↦ ?_⟩
  · rintro rfl j hj
    rw [← hgz_eq j hj]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero gz j).trans hvec
  · have hrk_toReal : 0 < rk.toReal := ENNReal.toReal_pos hrk_pos.ne' hrk_top
    have hsum : ∑ j ∈ g.support, ‖rtScalarPow W (g j)‖ ^ rk.toReal ≤ 1 :=
      calc ∑ j ∈ g.support, ‖rtScalarPow W (g j)‖ ^ rk.toReal
          = ∑ j ∈ g.support, ‖gz j‖ ^ rk.toReal :=
            Finset.sum_congr rfl fun j hj ↦ by rw [hgz_eq j hj]
        _ ≤ ‖gz‖ ^ rk.toReal := lp.sum_rpow_le_norm_rpow hrk_toReal gz g.support
        _ ≤ 1 := (Real.rpow_le_rpow (lp.norm_nonneg' _) hvec hrk_toReal.le).trans_eq
            (Real.one_rpow _)
    exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum
      (one_div_nonneg.2 hrk_toReal.le)

private theorem hadamard_finsupp_pairing_le {ι₁ ι₂ B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀_mem : ∀ f : ι₁ →₀ B₁, Memℓp (T f) q₀)
    (h₀ : ∀ f : ι₁ →₀ B₁, ‖(⟨T f, h₀_mem f⟩ : lp (fun _ : ι₂ ↦ B₂) q₀)‖ ≤ M₀ * ‖Finsupp.toLp p₀ f‖)
    (h₁_mem : ∀ f : ι₁ →₀ B₁, Memℓp (T f) q₁)
    (h₁ : ∀ f : ι₁ →₀ B₁, ‖(⟨T f, h₁_mem f⟩ : lp (fun _ : ι₂ ↦ B₂) q₁)‖ ≤ M₁ * ‖Finsupp.toLp p₁ f‖)
    (f : ι₁ →₀ B₁) (hf : ‖Finsupp.toLp p f‖ ≤ 1)
    (g : ι₂ →₀ ℝ) (hg_nonneg : ∀ j, 0 ≤ g j) (hg : ‖Finsupp.toLp q.conjExponent g‖ ≤ 1) :
    ∑ j ∈ g.support, g j * ‖T f j‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  classical
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq1 : 1 ≤ q := TauCeti.one_le_of_inv_eq hq₀ hq₁ hθ' hq
  let q₀' := q₀.conjExponent
  let q₁' := q₁.conjExponent
  let q' := q.conjExponent
  have hq₀c := ENNReal.HolderConjugate.conjExponent hq₀
  have hq₁c := ENNReal.HolderConjugate.conjExponent hq₁
  have hqc := ENNReal.HolderConjugate.conjExponent hq1
  have hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹ :=
    TauCeti.inv_conjExponent_eq_of_inv_eq hq₀ hq₁ hθ' hq
  let P := rtExpo (p₀⁻¹).toReal (p₁⁻¹).toReal θ
  let Q := rtExpo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ
  let ψ : ι₂ → StrongDual ℂ B₂ := fun j ↦ (exists_dual_vector'' ℂ (T f j)).choose
  have hψ_norm : ∀ j, ‖ψ j‖ ≤ 1 := fun j ↦ (exists_dual_vector'' ℂ (T f j)).choose_spec.1
  have hψ_apply : ∀ j, ψ j (T f j) = (‖T f j‖ : ℂ) :=
    fun j ↦ (exists_dual_vector'' ℂ (T f j)).choose_spec.2
  let fz : ℂ → (ι₁ →₀ B₁) := fun z ↦ ∑ i ∈ f.support, Finsupp.single i (rtVecPow (P z) (f i))
  let Φ : ℂ → ℂ := fun z ↦ ∑ j ∈ g.support, ∑ i ∈ f.support,
    Complex.exp ((P z - 1) * (Real.log ‖f i‖ : ℂ)) * rtScalarPow (Q z) (g j) *
      ψ j (T (Finsupp.single i (f i)) j)
  have hΦ_eq : ∀ z, Φ z = ∑ j ∈ g.support, rtScalarPow (Q z) (g j) * ψ j (T (fz z) j) := fun z ↦
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [fz, map_sum, Finset.sum_apply]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsing : Finsupp.single i (rtVecPow (P z) (f i)) =
          Complex.exp ((P z - 1) * (Real.log ‖f i‖ : ℂ)) • Finsupp.single i (f i) := by
        rw [rtVecPow, ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.mem_support_iff.1 hi),
          Finsupp.smul_single]
      rw [hsing, LinearMap.map_smul, Pi.smul_apply, ContinuousLinearMap.map_smul, smul_eq_mul]
      ring
  have hΦ_diff : Differentiable ℂ Φ :=
    Differentiable.fun_sum fun j hj ↦ Differentiable.fun_sum fun i _ ↦ by
      have hgj : 0 < g j := lt_of_le_of_ne (hg_nonneg j) (Ne.symm (Finsupp.mem_support_iff.1 hj))
      have hg_eq : (fun z ↦ Complex.exp ((P z - 1) * (Real.log ‖f i‖ : ℂ)) *
          rtScalarPow (Q z) (g j) * ψ j (T (Finsupp.single i (f i)) j)) = fun z ↦
          Complex.exp ((P z - 1) * (Real.log ‖f i‖ : ℂ)) *
            (Complex.exp ((Q z - 1) * (Real.log (g j) : ℂ)) * (g j : ℂ)) *
            ψ j (T (Finsupp.single i (f i)) j) := funext fun z ↦ by
        rw [rtScalarPow, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hgj)]
      rw [hg_eq]; simp only [P, Q, rtExpo]; fun_prop
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let sP := |rtSlope (p₀⁻¹).toReal (p₁⁻¹).toReal θ|
    let sQ := |rtSlope (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ|
    refine ⟨∑ j ∈ g.support, ∑ i ∈ f.support,
      Real.exp (sP * |Real.log ‖f i‖|) * (Real.exp (sQ * |Real.log (g j)|) * g j) *
        ‖ψ j (T (Finsupp.single i (f i)) j)‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
    have hgj : 0 < g j := lt_of_le_of_ne (hg_nonneg j) (Ne.symm (Finsupp.mem_support_iff.1 hj))
    rw [norm_mul, norm_mul, Complex.norm_exp, rtScalarPow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hgj)), norm_mul, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg hgj.le]
    gcongr
    · rw [show ((P z - 1) * (Real.log ‖f i‖ : ℂ)).re = ((P z).re - 1) * Real.log ‖f i‖ by simp]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (abs_re_rtExpo_sub_one_le _ _ θ hθ' hz') (abs_nonneg _)))
    · rw [show ((Q z - 1) * (Real.log (g j) : ℂ)).re = ((Q z).re - 1) * Real.log (g j) by simp]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (abs_re_rtExpo_sub_one_le _ _ θ hθ' hz') (abs_nonneg _)))
  have hline : ∀ {pk qk qk' : ℝ≥0∞} {Mk : ℝ} (hpk1 : 1 ≤ pk) (hqk1 : 1 ≤ qk)
      (hqkc : qk.HolderConjugate qk') (hMk : 0 ≤ Mk)
      (hk_mem : ∀ u : ι₁ →₀ B₁, Memℓp (T u) qk)
      (hk : ∀ u : ι₁ →₀ B₁,
        ‖(⟨T u, hk_mem u⟩ : lp (fun _ : ι₂ ↦ B₂) qk)‖ ≤ Mk * ‖Finsupp.toLp pk u‖)
      {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1)
      (hpk_eq : (pk⁻¹).toReal = (1 - z.re) * (p₀⁻¹).toReal + z.re * (p₁⁻¹).toReal)
      (hqk'_eq : (qk'⁻¹).toReal = (1 - z.re) * (q₀'⁻¹).toReal + z.re * (q₁'⁻¹).toReal),
      ‖Φ z‖ ≤ Mk := by
    intro pk qk qk' Mk hpk1 hqk1 hqkc hMk hk_mem hk z hz hpk_eq hqk'_eq
    let _ : Fact (1 ≤ pk) := ⟨hpk1⟩
    let _ : Fact (1 ≤ qk) := ⟨hqk1⟩
    have hf_bd := norm_toLp_rtVecPow_le_one hp₀ hp₁ hθ hp hz hpk_eq hpk1 f hf
    have hg_bd := norm_rtScalarPow_sum_le_one hq₀c.symm.one_le hq₁c.symm.one_le hθ hq' hz hqk'_eq
      hqkc.symm.one_le g hg_nonneg hg
    let T_val : lp (fun _ : ι₂ ↦ B₂) qk := ⟨T (fz z), hk_mem (fz z)⟩
    have hT_bd : ‖T_val‖ ≤ Mk :=
      (hk (fz z)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hf_bd hMk)
    rw [hΦ_eq z]
    calc ‖∑ j ∈ g.support, rtScalarPow (Q z) (g j) * ψ j (T (fz z) j)‖
        ≤ ∑ j ∈ g.support, ‖rtScalarPow (Q z) (g j) * ψ j (T (fz z) j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ g.support, ‖rtScalarPow (Q z) (g j)‖ * ‖T_val j‖ :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (((ψ j).le_opNorm _).trans
              (by simpa [T_val] using
                mul_le_mul_of_nonneg_right (hψ_norm j) (norm_nonneg (T (fz z) j))))
              (norm_nonneg _)
      _ ≤ Mk := by
          rcases eq_or_ne qk 1 with rfl | hqk_one
          · have hg1 := hg_bd.1
              (hqkc.conjExponent_eq.symm.trans ENNReal.HolderConjugate.one_top.conjExponent_eq)
            calc ∑ j ∈ g.support, ‖rtScalarPow (Q z) (g j)‖ * ‖T_val j‖
                ≤ ∑ j ∈ g.support, 1 * ‖T_val j‖ := Finset.sum_le_sum fun j hj ↦
                  mul_le_mul_of_nonneg_right (hg1 j hj) (norm_nonneg _)
              _ = ∑ j ∈ g.support, ‖T_val j‖ ^ (1 : ℝ≥0∞).toReal := by simp
              _ ≤ ‖T_val‖ ^ (1 : ℝ≥0∞).toReal :=
                  lp.sum_rpow_le_norm_rpow (p := 1) (by simp) T_val g.support
              _ ≤ Mk := by simpa using hT_bd
          · rcases eq_or_ne qk ∞ with rfl | hqk_top
            · have hqk'_one : qk' = 1 :=
                hqkc.conjExponent_eq.symm.trans ENNReal.HolderConjugate.top_one.conjExponent_eq
              have hg_one := hg_bd.2 (by rw [hqk'_one]; exact ENNReal.one_ne_top)
              rw [hqk'_one, ENNReal.toReal_one, div_one, Real.rpow_one] at hg_one
              calc ∑ j ∈ g.support, ‖rtScalarPow (Q z) (g j)‖ * ‖T_val j‖
                  ≤ (∑ j ∈ g.support, ‖rtScalarPow (Q z) (g j)‖) * Mk := by
                    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
                      mul_le_mul_of_nonneg_left
                        ((lp.norm_apply_le_norm ENNReal.top_ne_zero T_val j).trans hT_bd)
                        (norm_nonneg _)
                _ ≤ Mk := (mul_le_mul_of_nonneg_right
                    (by simpa only [Real.rpow_one] using hg_one) hMk).trans_eq (one_mul _)
            · have hqk'_top : qk' ≠ ∞ := fun htop ↦ hqk_one <| by
                have hconj := hqkc.symm.conjExponent_eq; rw [htop] at hconj
                exact hconj.symm.trans ENNReal.HolderConjugate.top_one.conjExponent_eq
              have hqk_pos : 0 < qk.toReal :=
                ENNReal.toReal_pos (zero_lt_one.trans_le hqk1).ne' hqk_top
              have hreal := (ENNReal.HolderConjugate.toReal_of_ne_top hqk_top hqk'_top).symm
              have hTv : (∑ j ∈ g.support, ‖T_val j‖ ^ qk.toReal) ^ (1 / qk.toReal) ≤ Mk := by
                have hp2 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  (lp.sum_rpow_le_norm_rpow hqk_pos T_val g.support) (one_div_nonneg.2 hqk_pos.le)
                rw [← Real.rpow_mul (lp.norm_nonneg' _), mul_one_div_cancel hqk_pos.ne',
                  Real.rpow_one] at hp2
                exact hp2.trans hT_bd
              exact (Real.inner_le_Lp_mul_Lq_of_nonneg g.support hreal
                (fun j _ ↦ norm_nonneg _) (fun j _ ↦ norm_nonneg _)).trans
                ((mul_le_mul (hg_bd.2 hqk'_top) hTv (by positivity) zero_le_one).trans_eq
                  (one_mul _))
  have hb₀ : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ M₀ := fun z (hz : z.re = 0) ↦
    hline hp₀ hq₀ hq₀c hM₀ h₀_mem h₀ (by simp [hz]) (by simp [hz]) (by simp [hz, q₀'])
  have hb₁ : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ M₁ := fun z (hz : z.re = 1) ↦
    hline hp₁ hq₁ hq₁c hM₁ h₁_mem h₁ (by simp [hz]) (by simp [hz]) (by simp [hz, q₁'])
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
    (z := (θ : ℂ)) (by simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ.1.le, hθ.2.le])
    hΦ_diff.diffContOnCl hΦ_bdd hb₀ hb₁
  have hfz_θ : fz θ = f := by
    have hP : P θ = 1 := rtExpo_self _ _ θ
    dsimp only [fz]; conv_rhs => rw [← Finsupp.sum_single f]
    rw [Finsupp.sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hP, rtVecPow_one]
  have hΦ_θ : Φ θ = ((∑ j ∈ g.support, g j * ‖T f j‖ : ℝ) : ℂ) := by
    have hQ : Q θ = 1 := rtExpo_self _ _ θ
    rw [hΦ_eq θ, hfz_θ, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hQ, rtScalarPow_one_of_nonneg (hg_nonneg j), hψ_apply j, Complex.ofReal_mul]
  rw [hΦ_θ, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hg_nonneg j) (norm_nonneg _))] at key
  simpa using key

private theorem exists_memℓp_norm_le_of_unit_finsupp {ι₁ ι₂ B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀_mem : ∀ f : ι₁ →₀ B₁, Memℓp (T f) q₀)
    (h₀ : ∀ f : ι₁ →₀ B₁, ‖(⟨T f, h₀_mem f⟩ : lp (fun _ : ι₂ ↦ B₂) q₀)‖ ≤ M₀ * ‖Finsupp.toLp p₀ f‖)
    (h₁_mem : ∀ f : ι₁ →₀ B₁, Memℓp (T f) q₁)
    (h₁ : ∀ f : ι₁ →₀ B₁, ‖(⟨T f, h₁_mem f⟩ : lp (fun _ : ι₂ ↦ B₂) q₁)‖ ≤ M₁ * ‖Finsupp.toLp p₁ f‖)
    (f : ι₁ →₀ B₁) (hf : ‖Finsupp.toLp p f‖ ≤ 1) :
    ∃ hqf : Memℓp (T f) q,
      ‖(⟨T f, hqf⟩ : lp (fun _ : ι₂ ↦ B₂) q)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  classical
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq1 : 1 ≤ q := TauCeti.one_le_of_inv_eq hq₀ hq₁ hθ' hq
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  let q' := q.conjExponent
  have hqc := ENNReal.HolderConjugate.conjExponent hq1
  let _ : Fact (1 ≤ q') := ⟨hqc.symm.one_le⟩
  let M : ℝ := M₀ ^ (1 - θ) * M₁ ^ θ
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _)
  have hpair := fun (g : ι₂ →₀ ℝ) (hgn : ∀ j, 0 ≤ g j) (hg1 : ‖Finsupp.toLp q' g‖ ≤ 1) ↦
    hadamard_finsupp_pairing_le T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ f hf
      g hgn hg1
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hq'_one : q' = 1 :=
      hqc.conjExponent_eq.symm.trans ENNReal.HolderConjugate.top_one.conjExponent_eq
    have hpt : ∀ j, ‖T f j‖ ≤ M := fun j ↦ by
      let g : ι₂ →₀ ℝ := Finsupp.single j 1
      have hgn : ∀ k, 0 ≤ g k := fun k ↦ by
        simp only [g, Finsupp.single_apply]; split_ifs <;> norm_num
      have hg1 : ‖Finsupp.toLp q' g‖ ≤ 1 := by
        rw [hq'_one, Finsupp.toLp_single, lp.norm_single (by simp)]; simp
      simpa [g] using hpair g hgn hg1
    exact ⟨memℓp_infty ⟨M, by rintro _ ⟨j, rfl⟩; exact hpt j⟩, lp.norm_le_of_forall_le hM_nn hpt⟩
  · rcases eq_or_ne q 1 with rfl | hq_one
    · have hq'_top : q' = ∞ :=
        hqc.conjExponent_eq.symm.trans ENNReal.HolderConjugate.one_top.conjExponent_eq
      have hsum_bd : ∀ s : Finset ι₂, ∑ j ∈ s, ‖T f j‖ ^ (1 : ℝ≥0∞).toReal ≤ M := fun s ↦ by
        let g : ι₂ →₀ ℝ := ∑ j ∈ s, Finsupp.single j 1
        have hg_val : ∀ k, g k = if k ∈ s then 1 else 0 :=
          fun k ↦ finsupp_sum_single_apply s (fun _ ↦ (1 : ℝ)) k
        have hgn : ∀ k, 0 ≤ g k := fun k ↦ by rw [hg_val k]; split_ifs <;> norm_num
        have hg1 : ‖Finsupp.toLp q' g‖ ≤ 1 := by
          rw [hq'_top]; refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
          rw [Finsupp.toLp_apply, hg_val k, Real.norm_eq_abs]; split_ifs <;> norm_num
        have heq : ∑ j ∈ s, ‖T f j‖ = ∑ j ∈ g.support, g j * ‖T f j‖ := by
          have h1 : ∑ j ∈ s, ‖T f j‖ = ∑ j ∈ s, g j * ‖T f j‖ :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [hg_val j, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), one_mul]
          rw [h1]; symm; refine Finset.sum_subset (fun j hj ↦ ?_) fun j _ hjs ↦ ?_
          · by_contra hjs; exact Finsupp.mem_support_iff.1 hj
              (by rw [hg_val j, ite_eq_right_iff.mpr (fun h ↦ absurd h hjs)])
          · simp [Finsupp.notMem_support_iff.1 hjs]
        simpa [heq] using hpair g hgn hg1
      exact ⟨memℓp_gen' hsum_bd,
        lp.norm_le_of_forall_sum_le (by simp) hM_nn fun s ↦ by simpa using hsum_bd s⟩
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
      have hq'_top : q' ≠ ∞ := fun htop ↦ hq_one <| by
        have hconj := hqc.symm.conjExponent_eq
        rw [show q.conjExponent = ∞ from htop] at hconj
        exact hconj.symm.trans ENNReal.HolderConjugate.top_one.conjExponent_eq
      have hreal : q.toReal.HolderConjugate q'.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hq_top hq'_top
      have hsum_bd : ∀ s : Finset ι₂, ∑ j ∈ s, ‖T f j‖ ^ q.toReal ≤ M ^ q.toReal := fun s ↦ by
        set S : ℝ := ∑ j ∈ s, ‖T f j‖ ^ q.toReal
        have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
        rcases hS_nn.eq_or_lt with hS0 | hS_pos
        · rw [← hS0]; exact Real.rpow_nonneg hM_nn _
        · set N : ℝ := S ^ (1 / q.toReal)
          have hN_pos : 0 < N := Real.rpow_pos_of_pos hS_pos _
          have hNq : N ^ q.toReal = S := by
            rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          let c : ι₂ → ℝ := fun j ↦ ‖T f j‖ ^ (q.toReal - 1) / N ^ (q.toReal - 1)
          let g : ι₂ →₀ ℝ := ∑ j ∈ s, Finsupp.single j (c j)
          have hg_val : ∀ k, g k = if k ∈ s then c k else 0 :=
            fun k ↦ finsupp_sum_single_apply s c k
          have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by positivity
          have hgn : ∀ k, 0 ≤ g k := fun k ↦ by
            rw [hg_val k]; split_ifs <;> [exact hc_nn k; exact le_rfl]
          have hq'_pos : 0 < q'.toReal := hreal.symm.pos
          have hg1 : ‖Finsupp.toLp q' g‖ ≤ 1 := by
            refine lp.norm_le_of_forall_sum_le hq'_pos zero_le_one fun t ↦ ?_
            rw [Real.one_rpow]
            calc ∑ j ∈ t, ‖Finsupp.toLp q' g j‖ ^ q'.toReal
                ≤ ∑ j ∈ t ∪ s, ‖Finsupp.toLp q' g j‖ ^ q'.toReal :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                    fun _ _ _ ↦ by positivity
              _ = ∑ j ∈ s, ‖c j‖ ^ q'.toReal := by
                  rw [← Finset.sum_subset Finset.subset_union_right fun j _ hjs ↦ by
                    rw [Finsupp.toLp_apply, hg_val j, ite_eq_right_iff.mpr fun h ↦ absurd h hjs,
                      norm_zero, Real.zero_rpow hq'_pos.ne']]
                  exact Finset.sum_congr rfl fun j hj ↦ by
                    rw [Finsupp.toLp_apply, hg_val j, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
              _ = ∑ j ∈ s, ‖T f j‖ ^ q.toReal / N ^ q.toReal := Finset.sum_congr rfl fun j _ ↦ by
                  rw [Real.norm_of_nonneg (hc_nn j),
                    Real.div_rpow (by positivity) (by positivity),
                    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hN_pos.le,
                    hreal.sub_one_mul_conj]
              _ = 1 := by rw [← Finset.sum_div, hNq, div_self hS_pos.ne']
          have hps := hpair g hgn hg1
          have hpair_eq : ∑ j ∈ g.support, g j * ‖T f j‖ = N := by
            have hsub : g.support ⊆ s := fun j hj ↦ by
              by_contra hjs; exact Finsupp.mem_support_iff.1 hj
                (by rw [hg_val j, ite_eq_right_iff.mpr fun h ↦ absurd h hjs])
            rw [Finset.sum_subset hsub fun j _ hjs ↦ by simp [Finsupp.notMem_support_iff.1 hjs],
              Finset.sum_congr rfl fun j hj ↦ by
                rw [hg_val j, ite_eq_left_iff.mpr fun h ↦ absurd hj h]]
            calc ∑ j ∈ s, c j * ‖T f j‖
                = (∑ j ∈ s, ‖T f j‖ ^ (q.toReal - 1) * ‖T f j‖) / N ^ (q.toReal - 1) := by
                  simp_rw [c, div_mul_eq_mul_div, ← Finset.sum_div]
              _ = S / N ^ (q.toReal - 1) := by
                  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
                  by_cases hfj : ‖T f j‖ = 0
                  · simp [hfj, hq_pos.ne']
                  · rw [← Real.rpow_add_one hfj, sub_add_cancel]
              _ = N := by rw [← hNq, ← Real.rpow_sub hN_pos, sub_sub_cancel, Real.rpow_one]
          rw [hpair_eq] at hps; exact hNq ▸ Real.rpow_le_rpow hN_pos.le hps hq_pos.le
      exact ⟨memℓp_gen' hsum_bd, lp.norm_le_of_forall_sum_le hq_pos hM_nn hsum_bd⟩

private theorem exists_memℓp_norm_le_of_finsupp {ι₁ ι₂ B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀_mem : ∀ f : ι₁ →₀ B₁, Memℓp (T f) q₀)
    (h₀ : ∀ f : ι₁ →₀ B₁, ‖(⟨T f, h₀_mem f⟩ : lp (fun _ : ι₂ ↦ B₂) q₀)‖ ≤ M₀ * ‖Finsupp.toLp p₀ f‖)
    (h₁_mem : ∀ f : ι₁ →₀ B₁, Memℓp (T f) q₁)
    (h₁ : ∀ f : ι₁ →₀ B₁, ‖(⟨T f, h₁_mem f⟩ : lp (fun _ : ι₂ ↦ B₂) q₁)‖ ≤ M₁ * ‖Finsupp.toLp p₁ f‖)
    (f : ι₁ →₀ B₁) :
    ∃ hqf : Memℓp (T f) q,
      ‖(⟨T f, hqf⟩ : lp (fun _ : ι₂ ↦ B₂) q)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖Finsupp.toLp p f‖ := by
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₀ hp₁ hθ hp
  have hq1 : 1 ≤ q := TauCeti.one_le_of_inv_eq hq₀ hq₁ hθ hq
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  rcases hθ.1.eq_or_lt with rfl | hθ0
  · obtain ⟨rfl, rfl⟩ : p = p₀ ∧ q = q₀ :=
      ⟨inv_inj.1 (by simpa using hp), inv_inj.1 (by simpa using hq)⟩
    exact ⟨h₀_mem f, by simpa [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] using h₀ f⟩
  rcases hθ.2.eq_or_lt with rfl | hθ1
  · obtain ⟨rfl, rfl⟩ : p = p₁ ∧ q = q₁ :=
      ⟨inv_inj.1 (by simpa using hp), inv_inj.1 (by simpa using hq)⟩
    exact ⟨h₁_mem f, by simpa [sub_self, Real.rpow_zero, Real.rpow_one, one_mul] using h₁ f⟩
  set a : ℝ := ‖Finsupp.toLp p f‖
  have ha_nn : 0 ≤ a := lp.norm_nonneg' _
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · have hf0_lp : Finsupp.toLp p f = 0 := lp.norm_eq_zero_iff.1 ha0.symm
    have hf0 : f = 0 := Finsupp.toLp_eq_zero.1 hf0_lp
    rw [hf0, map_zero]
    refine ⟨zero_mem_ℓp', ?_⟩
    have hzero : (⟨(0 : ι₂ → B₂), zero_mem_ℓp'⟩ : lp (fun _ : ι₂ ↦ B₂) q) = 0 := by ext; rfl
    rw [hzero, lp.norm_zero]; positivity
  · let f₀ : ι₁ →₀ B₁ := ((a⁻¹ : ℝ) : ℂ) • f
    have hf₀ : ‖Finsupp.toLp p f₀‖ ≤ 1 := by
      rw [Finsupp.toLp_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 ha_nn), inv_mul_cancel₀ ha_pos.ne']
    obtain ⟨hmem₀, hbd₀⟩ :=
      exists_memℓp_norm_le_of_unit_finsupp T hp₀ hp₁ hq₀ hq₁ ⟨hθ0, hθ1⟩ hp hq
        hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ f₀ hf₀
    have hf_eq : T f = (a : ℂ) • T f₀ := by
      rw [← map_smul, show (a : ℂ) • f₀ = f by
        dsimp only [f₀]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha_pos.ne',
          Complex.ofReal_one, one_smul]]
    let y₀ : lp (fun _ : ι₂ ↦ B₂) q := ⟨T f₀, hmem₀⟩
    have hmem : Memℓp (T f) q := hf_eq ▸ hmem₀.const_smul (a : ℂ)
    refine ⟨hmem, ?_⟩
    have hy : (⟨T f, hmem⟩ : lp (fun _ : ι₂ ↦ B₂) q) = (a : ℂ) • y₀ := by
      ext j; rw [FunLike.coe_smul]; change T f j = (a : ℂ) • y₀ j; rw [hf_eq]; rfl
    rw [hy, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha_nn]
    exact (mul_le_mul_of_nonneg_left hbd₀ ha_nn).trans_eq (mul_comm _ _)

section CoreLpPublic

variable {ι₁ ι₂ B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
  (T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
  (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
  {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
  {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
  (h₀_mem : ∀ f : ι₁ →₀ B₁, Memℓp (T f) q₀)
  (h₀ : ∀ f : ι₁ →₀ B₁, ‖(⟨T f, h₀_mem f⟩ : lp (fun _ : ι₂ ↦ B₂) q₀)‖ ≤ M₀ * ‖Finsupp.toLp p₀ f‖)
  (h₁_mem : ∀ f : ι₁ →₀ B₁, Memℓp (T f) q₁)
  (h₁ : ∀ f : ι₁ →₀ B₁, ‖(⟨T f, h₁_mem f⟩ : lp (fun _ : ι₂ ↦ B₂) q₁)‖ ≤ M₁ * ‖Finsupp.toLp p₁ f‖)

include hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ in
/-- **Unweighted `lp` Riesz–Thorin membership theorem on finitely supported sequences.** -/
theorem memℓp_lp_rieszThorin_of_finsupp (f : ι₁ →₀ B₁) : Memℓp (T f) q :=
  (exists_memℓp_norm_le_of_finsupp T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ f).1

include hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ in
/-- **Unweighted `lp` Riesz–Thorin norm inequality on finitely supported sequences.** -/
theorem norm_lp_rieszThorin_le_of_finsupp (f : ι₁ →₀ B₁) (hqf : Memℓp (T f) q) :
    ‖(⟨T f, hqf⟩ : lp (fun _ : ι₂ ↦ B₂) q)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖Finsupp.toLp p f‖ :=
  (exists_memℓp_norm_le_of_finsupp T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ f).2

variable [CompleteSpace B₂] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private noncomputable def lpInterpAuxLM : (ι₁ →₀ B₁) →ₗ[ℂ] lp (fun _ : ι₂ ↦ B₂) q where
  toFun f := ⟨T f,
    memℓp_lp_rieszThorin_of_finsupp T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ f⟩
  map_add' f g := lp.ext <| funext fun j ↦ by
    rw [FunLike.coe_add]; exact congrFun (map_add T f g) j
  map_smul' c f := lp.ext <| funext fun j ↦ by
    rw [FunLike.coe_smul, RingHom.id_apply]; exact congrFun (map_smul T c f) j

/-- Continuous `ℂ`-linear extension `lp _ p →L[ℂ] lp _ q` obtained by complex Riesz–Thorin
interpolation of `T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)` when `p ≠ ∞` and `B₂` is complete. -/
def lpInterpCLM : lp (fun _ : ι₁ ↦ B₁) p →L[ℂ] lp (fun _ : ι₂ ↦ B₂) q :=
  LinearMap.extendOfNorm
    (lpInterpAuxLM T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁)
    (lpOfFinsuppLM ℂ p)

@[simp, grind =]
theorem lpInterpCLM_ofFinsupp (hp_top : p ≠ ∞) (f : ι₁ →₀ B₁) (j : ι₂) :
    lpInterpCLM T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ (Finsupp.toLp p f) j =
      T f j := by
  rw [lpInterpCLM, ← lpOfFinsuppLM_apply (𝕜 := ℂ)]
  have hd := denseRange_lpOfFinsuppLM (ι := ι₁) (B := B₁) ℂ hp_top
  have hbd : ∃ C, ∀ g : ι₁ →₀ B₁,
      ‖lpInterpAuxLM T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ g‖ ≤
        C * ‖lpOfFinsuppLM ℂ p g‖ :=
    ⟨M₀ ^ (1 - θ) * M₁ ^ θ, fun g ↦ norm_lp_rieszThorin_le_of_finsupp T hp₀ hp₁ hq₀ hq₁
      hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ g _⟩
  exact congrFun (congrArg (fun y : lp (fun _ : ι₂ ↦ B₂) q ↦ (y : ι₂ → B₂))
    (LinearMap.extendOfNorm_eq hd hbd f)) j

@[simp]
theorem lpInterpCLM_single [DecidableEq ι₁] (hp_top : p ≠ ∞) (i : ι₁) (b : B₁) (j : ι₂) :
    lpInterpCLM T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ (lp.single p i b) j =
      T (Finsupp.single i b) j := by
  rw [← Finsupp.toLp_single, lpInterpCLM_ofFinsupp T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
    h₀_mem h₀ h₁_mem h₁ hp_top]

/-- Operator norm bound `‖lpInterpCLM T ...‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ` when `p ≠ ∞`. -/
theorem norm_lpInterpCLM_le (hp_top : p ≠ ∞) :
    ‖lpInterpCLM T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_lpOfFinsuppLM (ι := ι₁) (B := B₁) ℂ hp_top)
    (mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _)) fun g ↦
    norm_lp_rieszThorin_le_of_finsupp T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ g _

end CoreLpPublic

end CoreLp

/-! ### 3. Weighted Bochner Sequence Space Riesz–Thorin Interpolation -/

section WeightedLp

private noncomputable def scaleFinsuppLM {ι B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (c : ι → ℝ) : (ι →₀ B) →ₗ[ℂ] (ι →₀ B) where
  toFun f := Finsupp.onFinset f.support (fun i ↦ ((c i : ℝ) : ℂ) • f i) fun i hi ↦
    Finsupp.mem_support_iff.2 fun h0 ↦ hi (by simp [h0])
  map_add' f g := Finsupp.ext fun i ↦ by
    change ((c i : ℝ) : ℂ) • (f + g) i = ((c i : ℝ) : ℂ) • f i + ((c i : ℝ) : ℂ) • g i
    rw [add_apply, smul_add]
  map_smul' z f := Finsupp.ext fun i ↦ by
    change ((c i : ℝ) : ℂ) • (z • f) i = z • (((c i : ℝ) : ℂ) • f i)
    rw [smul_apply, smul_smul, mul_comm, ← smul_smul]

private theorem scaleFinsuppLM_apply {ι B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (c : ι → ℝ) (f : ι →₀ B) (i : ι) : scaleFinsuppLM c f i = ((c i : ℝ) : ℂ) • f i := rfl

private theorem scaleFinsuppLM_inv_self {ι B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (f : ι →₀ B) :
    scaleFinsuppLM (fun i ↦ (w i)⁻¹) (scaleFinsuppLM w f) = f :=
  Finsupp.ext fun i ↦ by
    rw [scaleFinsuppLM_apply, scaleFinsuppLM_apply, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (hw i).ne', Complex.ofReal_one, one_smul]

private theorem scaleFinsuppLM_self_inv {ι B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (f : ι →₀ B) :
    scaleFinsuppLM w (scaleFinsuppLM (fun i ↦ (w i)⁻¹) f) = f :=
  Finsupp.ext fun i ↦ by
    rw [scaleFinsuppLM_apply, scaleFinsuppLM_apply, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (hw i).ne', Complex.ofReal_one, one_smul]

private theorem norm_toLp_eq_weighted {ι B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (p : ℝ≥0∞) (f : ι →₀ B) :
    ‖Finsupp.toLp p (scaleFinsuppLM w f)‖ = ‖weightedLpOfFinsupp p w hw f‖ := by
  rw [← lp.norm_toNorm, ← SequenceSpace.WeightedLp.norm_toNormLp]
  congr 1; refine lp.ext <| funext fun i ↦ ?_
  dsimp [lp.toNorm]
  rw [SequenceSpace.WeightedLp.toNormLp_apply, Finsupp.toLp_apply, scaleFinsuppLM_apply,
    weightedLpOfFinsupp_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw i).le]

private noncomputable def weightedConjLM {ι₁ ι₂ B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) (T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)) :
    (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂) where
  toFun u j := ((w₂ j : ℝ) : ℂ) • T (scaleFinsuppLM (fun i ↦ (w₁ i)⁻¹) u) j
  map_add' u v := funext fun j ↦ by simp [map_add, Pi.add_apply, smul_add]
  map_smul' c u := funext fun j ↦ by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]; rw [smul_smul, mul_comm, ← smul_smul]

private theorem norm_weightedConjLM_apply {ι₁ ι₂ B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    (T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)) (u : ι₁ →₀ B₁) (j : ι₂) :
    ‖weightedConjLM w₁ w₂ T u j‖ = w₂ j * ‖T (scaleFinsuppLM (fun i ↦ (w₁ i)⁻¹) u) j‖ := by
  change ‖((w₂ j : ℝ) : ℂ) • T _ j‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw₂ j).le]

private theorem memℓp_weightedConjLM {ι₁ ι₂ B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    (T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)) {rk : ℝ≥0∞}
    (hk : ∀ v : ι₁ →₀ B₁, Memℓp (fun j ↦ w₂ j * ‖T v j‖) rk) (u : ι₁ →₀ B₁) :
    Memℓp (weightedConjLM w₁ w₂ T u) rk := by
  rw [← memℓp_norm_iff, show (fun j ↦ ‖weightedConjLM w₁ w₂ T u j‖) =
      fun j ↦ w₂ j * ‖T (scaleFinsuppLM (fun i ↦ (w₁ i)⁻¹) u) j‖ from
    funext (norm_weightedConjLM_apply hw₂ T u)]
  exact hk _

private theorem norm_weightedConjLM_le {ι₁ ι₂ B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j)
    (T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)) {pk qk : ℝ≥0∞} {Mk : ℝ}
    (hk_mem : ∀ v : ι₁ →₀ B₁, Memℓp (fun j ↦ w₂ j * ‖T v j‖) qk)
    (hk : ∀ v : ι₁ →₀ B₁,
      ‖SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) (T v) (hk_mem v)‖ ≤
        Mk * ‖weightedLpOfFinsupp pk w₁ hw₁ v‖)
    (u : ι₁ →₀ B₁) :
    ‖(⟨weightedConjLM w₁ w₂ T u, memℓp_weightedConjLM hw₂ T hk_mem u⟩ :
      lp (fun _ : ι₂ ↦ B₂) qk)‖ ≤ Mk * ‖Finsupp.toLp pk u‖ := by
  let v := scaleFinsuppLM (fun i ↦ (w₁ i)⁻¹) u
  have hlhs : ‖(⟨weightedConjLM w₁ w₂ T u, memℓp_weightedConjLM hw₂ T hk_mem u⟩ :
      lp (fun _ : ι₂ ↦ B₂) qk)‖ =
      ‖SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) (T v) (hk_mem v)‖ := by
    rw [← lp.norm_toNorm, ← SequenceSpace.WeightedLp.norm_toNormLp]
    congr 1; refine lp.ext <| funext fun j ↦ ?_
    dsimp [lp.toNorm]
    rw [SequenceSpace.WeightedLp.toNormLp_apply, SequenceSpace.WeightedLp.ofMemℓp_apply,
      norm_weightedConjLM_apply hw₂]
  have hrhs : ‖Finsupp.toLp pk u‖ = ‖weightedLpOfFinsupp pk w₁ hw₁ v‖ := by
    rw [← scaleFinsuppLM_self_inv hw₁ u, norm_toLp_eq_weighted hw₁]
  rw [hlhs, hrhs]; exact hk v

section WeightedLpPublic

variable {ι₁ ι₂ B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
  {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j)
  (T : (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂)) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
  (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
  {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
  {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
  (h₀_mem : ∀ u : ι₁ →₀ B₁, Memℓp (fun j ↦ w₂ j * ‖T u j‖) q₀)
  (h₀ : ∀ u : ι₁ →₀ B₁,
    ‖SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) (T u) (h₀_mem u)‖ ≤
      M₀ * ‖weightedLpOfFinsupp p₀ w₁ hw₁ u‖)
  (h₁_mem : ∀ u : ι₁ →₀ B₁, Memℓp (fun j ↦ w₂ j * ‖T u j‖) q₁)
  (h₁ : ∀ u : ι₁ →₀ B₁,
    ‖SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) (T u) (h₁_mem u)‖ ≤
      M₁ * ‖weightedLpOfFinsupp p₁ w₁ hw₁ u‖)

include hw₁ hw₂ hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ in
/-- **Weighted Bochner `ℓ^p_w` Riesz–Thorin membership on finitely supported sequences.** -/
theorem memℓp_weightedLp_rieszThorin_of_finsupp (f : ι₁ →₀ B₁) :
    Memℓp (fun j ↦ w₂ j * ‖T f j‖) q := by
  have hmemS := (memℓp_lp_rieszThorin_of_finsupp (weightedConjLM w₁ w₂ T) hp₀ hp₁ hq₀ hq₁ hθ hp hq
    hM₀ hM₁ (memℓp_weightedConjLM hw₂ T h₀_mem) (norm_weightedConjLM_le hw₁ hw₂ T h₀_mem h₀)
    (memℓp_weightedConjLM hw₂ T h₁_mem) (norm_weightedConjLM_le hw₁ hw₂ T h₁_mem h₁)
    (scaleFinsuppLM w₁ f)).norm
  rwa [show (fun j ↦ ‖weightedConjLM w₁ w₂ T (scaleFinsuppLM w₁ f) j‖) =
      fun j ↦ w₂ j * ‖T f j‖ from funext fun j ↦ by
    rw [norm_weightedConjLM_apply hw₂, scaleFinsuppLM_inv_self hw₁]] at hmemS

include hw₁ hw₂ hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ in
/-- **Weighted Bochner `ℓ^p_w` Riesz–Thorin norm inequality on finitely supported sequences.** -/
theorem norm_weightedLp_rieszThorin_le_of_finsupp (f : ι₁ →₀ B₁)
    (hqf : Memℓp (fun j ↦ w₂ j * ‖T f j‖) q) :
    ‖SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) (T f) hqf‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * ‖weightedLpOfFinsupp p w₁ hw₁ f‖ := by
  have hSf_mem : Memℓp (weightedConjLM w₁ w₂ T (scaleFinsuppLM w₁ f)) q := by
    rw [← memℓp_norm_iff, show (fun j ↦ ‖weightedConjLM w₁ w₂ T (scaleFinsuppLM w₁ f) j‖) =
        fun j ↦ w₂ j * ‖T f j‖ from funext fun j ↦ by
      rw [norm_weightedConjLM_apply hw₂, scaleFinsuppLM_inv_self hw₁]]
    exact hqf
  have hbd := norm_lp_rieszThorin_le_of_finsupp (weightedConjLM w₁ w₂ T) hp₀ hp₁ hq₀ hq₁ hθ hp hq
    hM₀ hM₁ (memℓp_weightedConjLM hw₂ T h₀_mem) (norm_weightedConjLM_le hw₁ hw₂ T h₀_mem h₀)
    (memℓp_weightedConjLM hw₂ T h₁_mem) (norm_weightedConjLM_le hw₁ hw₂ T h₁_mem h₁)
    (scaleFinsuppLM w₁ f) hSf_mem
  have hlhs : ‖(⟨weightedConjLM w₁ w₂ T (scaleFinsuppLM w₁ f), hSf_mem⟩ :
      lp (fun _ : ι₂ ↦ B₂) q)‖ =
      ‖SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) (T f) hqf‖ := by
    rw [← lp.norm_toNorm, ← SequenceSpace.WeightedLp.norm_toNormLp]
    congr 1; refine lp.ext <| funext fun j ↦ ?_
    dsimp [lp.toNorm]
    rw [SequenceSpace.WeightedLp.toNormLp_apply, SequenceSpace.WeightedLp.ofMemℓp_apply,
      norm_weightedConjLM_apply hw₂, scaleFinsuppLM_inv_self hw₁]
  rwa [hlhs, norm_toLp_eq_weighted hw₁] at hbd

section Complete

variable [CompleteSpace B₂] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private noncomputable def weightedLpInterpAuxLM :
    (ι₁ →₀ B₁) →ₗ[ℂ] SequenceSpace.WeightedLp q w₂ hw₂ B₂ where
  toFun f := SequenceSpace.WeightedLp.ofMemℓp (T f)
    (memℓp_weightedLp_rieszThorin_of_finsupp hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
      h₀_mem h₀ h₁_mem h₁ f)
  map_add' f g := SequenceSpace.WeightedLp.ext fun j ↦ by
    simp only [SequenceSpace.WeightedLp.add_apply, SequenceSpace.WeightedLp.ofMemℓp_apply]
    exact congrFun (map_add T f g) j
  map_smul' c f := SequenceSpace.WeightedLp.ext fun j ↦ by
    simp only [SequenceSpace.WeightedLp.smul_apply, RingHom.id_apply,
      SequenceSpace.WeightedLp.ofMemℓp_apply]
    exact congrFun (map_smul T c f) j

/-- Continuous `ℂ`-linear extension
`SequenceSpace.WeightedLp p w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp q w₂ hw₂ B₂` obtained by
complex Riesz–Thorin interpolation when `p ≠ ∞` and `B₂` is complete. -/
def weightedLpInterpCLM :
    SequenceSpace.WeightedLp p w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp q w₂ hw₂ B₂ :=
  LinearMap.extendOfNorm
    (weightedLpInterpAuxLM hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁)
    (weightedLpOfFinsuppLM ℂ p w₁ hw₁)

@[simp, grind =]
theorem weightedLpInterpCLM_ofFinsupp (hp_top : p ≠ ∞) (f : ι₁ →₀ B₁) (j : ι₂) :
    weightedLpInterpCLM hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁
      (weightedLpOfFinsupp p w₁ hw₁ f) j = T f j := by
  rw [weightedLpInterpCLM, ← weightedLpOfFinsuppLM_apply (𝕜 := ℂ)]
  have hd := denseRange_weightedLpOfFinsuppLM (B := B₁) (w := w₁) (hw := hw₁) ℂ hp_top
  have hbd : ∃ C, ∀ g : ι₁ →₀ B₁,
      ‖weightedLpInterpAuxLM hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
        h₀_mem h₀ h₁_mem h₁ g‖ ≤ C * ‖weightedLpOfFinsuppLM ℂ p w₁ hw₁ g‖ :=
    ⟨M₀ ^ (1 - θ) * M₁ ^ θ, fun g ↦ norm_weightedLp_rieszThorin_le_of_finsupp hw₁ hw₂ T hp₀ hp₁
      hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ g
      (memℓp_weightedLp_rieszThorin_of_finsupp hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
        h₀_mem h₀ h₁_mem h₁ g)⟩
  exact DFunLike.congr_fun (LinearMap.extendOfNorm_eq hd hbd f) j

@[simp]
theorem weightedLpInterpCLM_single [DecidableEq ι₁] (hp_top : p ≠ ∞) (i : ι₁) (b : B₁) (j : ι₂) :
    weightedLpInterpCLM hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁
      (SequenceSpace.WeightedLp.single p i b) j = T (Finsupp.single i b) j := by
  rw [← weightedLpOfFinsupp_single, weightedLpInterpCLM_ofFinsupp hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁
    hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ hp_top]

/-- Operator norm bound `‖weightedLpInterpCLM ...‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ` when `p ≠ ∞`. -/
theorem norm_weightedLpInterpCLM_le (hp_top : p ≠ ∞) :
    ‖weightedLpInterpCLM hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ :=
  LinearMap.opNorm_extendOfNorm_le
    (denseRange_weightedLpOfFinsuppLM (B := B₁) (w := w₁) (hw := hw₁) ℂ hp_top)
    (mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _)) fun g ↦
    norm_weightedLp_rieszThorin_le_of_finsupp hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
      h₀_mem h₀ h₁_mem h₁ g
      (memℓp_weightedLp_rieszThorin_of_finsupp hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
        h₀_mem h₀ h₁_mem h₁ g)

/-- Unconditional coordinate series representation for `weightedLpInterpCLM` when `p ≠ ∞`. -/
theorem weightedLpInterpCLM_hasSum_coord (hp_top : p ≠ ∞)
    (f : SequenceSpace.WeightedLp p w₁ hw₁ B₁) (j : ι₂) :
    HasSum (fun i ↦ T (Finsupp.single i (f i)) j)
      (weightedLpInterpCLM hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
        h₀_mem h₀ h₁_mem h₁ f j) := by
  classical
  let L := weightedLpInterpCLM hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁
  have hsum := (SequenceSpace.WeightedLp.hasSum_single hp_top f).map L L.continuous
  have heval : Continuous (fun y : SequenceSpace.WeightedLp q w₂ hw₂ B₂ ↦ y j) :=
    (continuous_apply j).comp SequenceSpace.WeightedLp.uniformContinuous_coe.continuous
  let evalAdd : SequenceSpace.WeightedLp q w₂ hw₂ B₂ →+ B₂ :=
    { toFun y := y j, map_zero' := rfl, map_add' _ _ := rfl }
  exact (hsum.map evalAdd heval).congr_fun fun i ↦
    (weightedLpInterpCLM_single hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
      h₀_mem h₀ h₁_mem h₁ hp_top i (f i) j).symm

end Complete

omit [NormedSpace ℂ B₁] in
private theorem norm_weightedLpOfFinsupp_trunc_le [Fact (1 ≤ p)]
    (f : SequenceSpace.WeightedLp p w₁ hw₁ B₁) (s : Finset ι₁) :
    ‖weightedLpOfFinsupp p w₁ hw₁ (∑ i ∈ s, Finsupp.single i (f i))‖ ≤ ‖f‖ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← SequenceSpace.WeightedLp.norm_toNormLp, ← SequenceSpace.WeightedLp.norm_toNormLp f]
  refine lp.norm_mono hp0 fun i ↦ ?_
  rw [SequenceSpace.WeightedLp.toNormLp_apply, SequenceSpace.WeightedLp.toNormLp_apply,
    weightedLpOfFinsupp_apply, finsupp_sum_single_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hw₁ i).le (norm_nonneg _)),
    abs_of_nonneg (mul_nonneg (hw₁ i).le (norm_nonneg _))]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, mul_zero]; exact mul_nonneg (hw₁ i).le (norm_nonneg _)

include hw₁ hw₂ hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ in
private theorem exists_memℓp_weightedLp_apply_le_of_tendsto [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : SequenceSpace.WeightedLp p w₁ hw₁ B₁) (g : ι₂ → B₂)
    (hlim : ∀ j, Tendsto (fun s : Finset ι₁ ↦ T (∑ i ∈ s, Finsupp.single i (f i)) j)
      atTop (𝓝 (g j))) :
    ∃ hg : Memℓp (fun j ↦ w₂ j * ‖g j‖) q,
      ‖SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) g hg‖ ≤
        M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  let trunc : Finset ι₁ → (ι₁ →₀ B₁) := fun s ↦ ∑ i ∈ s, Finsupp.single i (f i)
  let M : ℝ := M₀ ^ (1 - θ) * M₁ ^ θ
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _)
  let F : Finset ι₁ → lp (fun _ : ι₂ ↦ ℝ) q := fun s ↦
    SequenceSpace.WeightedLp.toNormLp (SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) (T (trunc s))
      (memℓp_weightedLp_rieszThorin_of_finsupp hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
        h₀_mem h₀ h₁_mem h₁ (trunc s)))
  have hF_bd : ∀ s : Finset ι₁, ‖F s‖ ≤ M * ‖f‖ := fun s ↦ by
    rw [SequenceSpace.WeightedLp.norm_toNormLp]
    exact (norm_weightedLp_rieszThorin_le_of_finsupp hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
      h₀_mem h₀ h₁_mem h₁ (trunc s) _).trans
      (mul_le_mul_of_nonneg_left (norm_weightedLpOfFinsupp_trunc_le hw₁ f s) hM_nn)
  have hF_bdd : Bornology.IsBounded (Set.range F) :=
    (Metric.isBounded_iff_subset_closedBall 0).2
      ⟨M * ‖f‖, by rintro _ ⟨s, rfl⟩; rw [mem_closedBall_zero_iff]; exact hF_bd s⟩
  have hF_tendsto' : Tendsto (id fun s : Finset ι₁ ↦ (F s : ι₂ → ℝ)) atTop
      (𝓝 (fun j ↦ w₂ j * ‖g j‖)) := by
    rw [tendsto_pi_nhds]; intro j
    simpa only [id_eq, F, SequenceSpace.WeightedLp.toNormLp_apply,
      SequenceSpace.WeightedLp.ofMemℓp_apply] using ((hlim j).norm).const_mul (w₂ j)
  have hg := lp.memℓp_of_tendsto hF_bdd hF_tendsto'
  refine ⟨hg, ?_⟩
  rw [← SequenceSpace.WeightedLp.norm_toNormLp]
  have hF_tendsto : Tendsto (id fun s : Finset ι₁ ↦ (F s : ι₂ → ℝ)) atTop
      (𝓝 (SequenceSpace.WeightedLp.toNormLp
        (SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) g hg) : ι₂ → ℝ)) := by
    convert hF_tendsto' using 2; ext j; exact SequenceSpace.WeightedLp.toNormLp_apply _ j
  exact lp.norm_le_of_tendsto (Eventually.of_forall hF_bd) hF_tendsto

include hw₁ hw₂ hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ in
/-- Direct endpoint-to-`q` membership for an operator whose finite-coordinate truncations converge
pointwise to `g` (no `[CompleteSpace B₂]` required). -/
theorem memℓp_weightedLp_apply_of_tendsto [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : SequenceSpace.WeightedLp p w₁ hw₁ B₁) (g : ι₂ → B₂)
    (hlim : ∀ j, Tendsto (fun s : Finset ι₁ ↦ T (∑ i ∈ s, Finsupp.single i (f i)) j)
      atTop (𝓝 (g j))) : Memℓp (fun j ↦ w₂ j * ‖g j‖) q :=
  (exists_memℓp_weightedLp_apply_le_of_tendsto hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
    h₀_mem h₀ h₁_mem h₁ f g hlim).1

include hw₁ hw₂ hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁ h₀_mem h₀ h₁_mem h₁ in
/-- Direct endpoint-to-`q` norm inequality for an operator whose finite-coordinate truncations
converge pointwise to `g` (no `[CompleteSpace B₂]` required). -/
theorem norm_weightedLp_apply_le_of_tendsto [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : SequenceSpace.WeightedLp p w₁ hw₁ B₁) (g : ι₂ → B₂)
    (hlim : ∀ j, Tendsto (fun s : Finset ι₁ ↦ T (∑ i ∈ s, Finsupp.single i (f i)) j)
      atTop (𝓝 (g j))) (hg : Memℓp (fun j ↦ w₂ j * ‖g j‖) q) :
    ‖SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) g hg‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ :=
  (exists_memℓp_weightedLp_apply_le_of_tendsto hw₁ hw₂ T hp₀ hp₁ hq₀ hq₁ hθ hp hq hM₀ hM₁
    h₀_mem h₀ h₁_mem h₁ f g hlim).2

end WeightedLpPublic

end WeightedLp

/-! ### 4. Endpoint `(1, ∞)` Interpolation for Compatible `WeightedLp` Operators -/

section OneTop

private theorem one_top_inv_interp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    1 - (p⁻¹).toReal ∈ Set.Icc (0 : ℝ) 1 ∧
      p⁻¹ = ENNReal.ofReal (1 - (1 - (p⁻¹).toReal)) * (1 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal (1 - (p⁻¹).toReal) * (∞ : ℝ≥0∞)⁻¹ := by
  have hle1 : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.2 (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have htoReal_le : (p⁻¹).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
  have hnn : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [sub_sub_cancel, inv_one, mul_one, ENNReal.inv_top, mul_zero, add_zero,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)]

variable {ι₁ ι₂ B₁ B₂ : Type*} [DecidableEq ι₁]
  [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
  {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} {hw₁ : ∀ i, 0 < w₁ i} {hw₂ : ∀ j, 0 < w₂ j}

private noncomputable def coordSingleLM
    (T₁ : SequenceSpace.WeightedLp 1 w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp 1 w₂ hw₂ B₂) :
    (ι₁ →₀ B₁) →ₗ[ℂ] (ι₂ → B₂) :=
  Finsupp.lsum ℂ fun i ↦
    { toFun b j := T₁ (SequenceSpace.WeightedLp.single 1 i b) j
      map_add' a b := funext fun j ↦ by
        rw [SequenceSpace.WeightedLp.single_add, map_add, SequenceSpace.WeightedLp.add_apply,
          Pi.add_apply]
      map_smul' c b := funext fun j ↦ by
        rw [SequenceSpace.WeightedLp.single_smul, map_smul, SequenceSpace.WeightedLp.smul_apply,
          Pi.smul_apply, RingHom.id_apply] }

private theorem coordSingleLM_eq_endpoint {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (T₁ : SequenceSpace.WeightedLp 1 w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp 1 w₂ hw₂ B₂)
    (Tr : SequenceSpace.WeightedLp r w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp r w₂ hw₂ B₂)
    (hagree : ∀ (i : ι₁) (b : B₁) (j : ι₂),
      T₁ (SequenceSpace.WeightedLp.single 1 i b) j =
        Tr (SequenceSpace.WeightedLp.single r i b) j)
    (u : ι₁ →₀ B₁) (j : ι₂) :
    coordSingleLM T₁ u j = Tr (weightedLpOfFinsupp r w₁ hw₁ u) j := by
  have hu : weightedLpOfFinsupp r w₁ hw₁ u =
      ∑ i ∈ u.support, SequenceSpace.WeightedLp.single r i (u i) := by
    rw [weightedLpOfFinsupp_def]
    exact SequenceSpace.WeightedLp.ofMemℓp_finsupp_sum_single u _
  rw [coordSingleLM, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_apply, hu, map_sum,
    SequenceSpace.WeightedLp.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hagree i (u i) j

private theorem memℓp_coordSingleLM_endpoint {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (T₁ : SequenceSpace.WeightedLp 1 w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp 1 w₂ hw₂ B₂)
    (Tr : SequenceSpace.WeightedLp r w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp r w₂ hw₂ B₂)
    (hagree : ∀ (i : ι₁) (b : B₁) (j : ι₂),
      T₁ (SequenceSpace.WeightedLp.single 1 i b) j =
        Tr (SequenceSpace.WeightedLp.single r i b) j)
    (u : ι₁ →₀ B₁) : Memℓp (fun j ↦ w₂ j * ‖coordSingleLM T₁ u j‖) r := by
  have hfun : (fun j ↦ w₂ j * ‖coordSingleLM T₁ u j‖) =
      fun j ↦ w₂ j * ‖Tr (weightedLpOfFinsupp r w₁ hw₁ u) j‖ := funext fun j ↦ by
    rw [coordSingleLM_eq_endpoint T₁ Tr hagree u j]
  rw [hfun]; exact (Tr (weightedLpOfFinsupp r w₁ hw₁ u)).memℓp_weighted

private theorem norm_coordSingleLM_endpoint_le {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (T₁ : SequenceSpace.WeightedLp 1 w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp 1 w₂ hw₂ B₂)
    (Tr : SequenceSpace.WeightedLp r w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp r w₂ hw₂ B₂)
    (hagree : ∀ (i : ι₁) (b : B₁) (j : ι₂),
      T₁ (SequenceSpace.WeightedLp.single 1 i b) j =
        Tr (SequenceSpace.WeightedLp.single r i b) j)
    (u : ι₁ →₀ B₁) :
    ‖SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) (coordSingleLM T₁ u)
      (memℓp_coordSingleLM_endpoint T₁ Tr hagree u)‖ ≤
      ‖Tr‖ * ‖weightedLpOfFinsupp r w₁ hw₁ u‖ := by
  rw [show SequenceSpace.WeightedLp.ofMemℓp (hw := hw₂) (coordSingleLM T₁ u)
      (memℓp_coordSingleLM_endpoint T₁ Tr hagree u) = Tr (weightedLpOfFinsupp r w₁ hw₁ u) from
    SequenceSpace.WeightedLp.ext fun j ↦ coordSingleLM_eq_endpoint T₁ Tr hagree u j]
  exact Tr.le_opNorm _

variable [CompleteSpace B₂]
  (T₁ : SequenceSpace.WeightedLp 1 w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp 1 w₂ hw₂ B₂)
  (Tinf : SequenceSpace.WeightedLp ∞ w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp ∞ w₂ hw₂ B₂)
  (hagree : ∀ (i : ι₁) (b : B₁) (j : ι₂),
    T₁ (SequenceSpace.WeightedLp.single 1 i b) j =
      Tinf (SequenceSpace.WeightedLp.single ∞ i b) j)

/-- **Bochner Riesz–Thorin `(1, ∞)` interpolation operator** (Hytönen–van Neerven–Veraar–Weis,
Theorem 2.2.1): given continuous `ℂ`-linear operators `T₁` on `WeightedLp 1` and `Tinf` on
`WeightedLp ∞` agreeing on `WeightedLp.single _ i b`, produces a continuous `ℂ`-linear operator
on `WeightedLp p` for every `1 ≤ p ≤ ∞`. -/
def weightedLpInterpOneTopCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SequenceSpace.WeightedLp p w₁ hw₁ B₁ →L[ℂ] SequenceSpace.WeightedLp p w₂ hw₂ B₂ :=
  if hp : p = ∞ then
    (SequenceSpace.WeightedLp.inclusionCLM ℂ hp.symm.le).comp
      (Tinf.comp (SequenceSpace.WeightedLp.inclusionCLM ℂ hp.le))
  else
    weightedLpInterpCLM hw₁ hw₂ (coordSingleLM T₁) le_rfl le_top le_rfl le_top
      (one_top_inv_interp (p := p)).1 (one_top_inv_interp (p := p)).2
      (one_top_inv_interp (p := p)).2 (norm_nonneg T₁) (norm_nonneg Tinf)
      (memℓp_coordSingleLM_endpoint T₁ T₁ fun _ _ _ ↦ rfl)
      (norm_coordSingleLM_endpoint_le T₁ T₁ fun _ _ _ ↦ rfl)
      (memℓp_coordSingleLM_endpoint T₁ Tinf hagree)
      (norm_coordSingleLM_endpoint_le T₁ Tinf hagree)

@[simp]
theorem weightedLpInterpOneTopCLM_top :
    weightedLpInterpOneTopCLM T₁ Tinf hagree ∞ = Tinf := by
  rw [weightedLpInterpOneTopCLM]; split_ifs with h
  · ext f j
    simp only [ContinuousLinearMap.comp_apply, SequenceSpace.WeightedLp.inclusionCLM_apply]
    exact DFunLike.congr_fun (congrArg Tinf (SequenceSpace.WeightedLp.ext fun k ↦
      SequenceSpace.WeightedLp.inclusionCLM_apply _ _ f k)) j
  · exact absurd rfl h

@[simp]
theorem weightedLpInterpOneTopCLM_single (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (i : ι₁) (b : B₁) (j : ι₂) :
    weightedLpInterpOneTopCLM T₁ Tinf hagree p (SequenceSpace.WeightedLp.single p i b) j =
      T₁ (SequenceSpace.WeightedLp.single 1 i b) j := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [weightedLpInterpOneTopCLM_top, hagree]
  · rw [weightedLpInterpOneTopCLM, dite_eq_right_iff.mpr fun h ↦ absurd h hp,
      weightedLpInterpCLM_single _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp]
    rw [coordSingleLM, Finsupp.lsum_apply, Finsupp.sum_single_index]
    · rfl
    · ext k; simp [SequenceSpace.WeightedLp.single_zero]

/-- Unconditional coordinate series formula for `weightedLpInterpOneTopCLM` when `p ≠ ∞`. -/
theorem weightedLpInterpOneTopCLM_hasSum_coord {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : SequenceSpace.WeightedLp p w₁ hw₁ B₁) (j : ι₂) :
    HasSum (fun i ↦ T₁ (SequenceSpace.WeightedLp.single 1 i (f i)) j)
      (weightedLpInterpOneTopCLM T₁ Tinf hagree p f j) := by
  let L := weightedLpInterpOneTopCLM T₁ Tinf hagree p
  let evalAdd : SequenceSpace.WeightedLp p w₂ hw₂ B₂ →+ B₂ :=
    { toFun y := y j, map_zero' := rfl, map_add' _ _ := rfl }
  have heval : Continuous (fun y : SequenceSpace.WeightedLp p w₂ hw₂ B₂ ↦ y j) :=
    (continuous_apply j).comp SequenceSpace.WeightedLp.uniformContinuous_coe.continuous
  exact (((SequenceSpace.WeightedLp.hasSum_single hp f).map L L.continuous).map evalAdd
    heval).congr_fun fun i ↦ (weightedLpInterpOneTopCLM_single T₁ Tinf hagree p i (f i) j).symm

@[simp]
theorem weightedLpInterpOneTopCLM_one :
    weightedLpInterpOneTopCLM T₁ Tinf hagree 1 = T₁ := by
  refine ContinuousLinearMap.ext fun f ↦ SequenceSpace.WeightedLp.ext fun j ↦ ?_
  let evalAdd : SequenceSpace.WeightedLp 1 w₂ hw₂ B₂ →+ B₂ :=
    { toFun y := y j, map_zero' := rfl, map_add' _ _ := rfl }
  exact (weightedLpInterpOneTopCLM_hasSum_coord T₁ Tinf hagree ENNReal.one_ne_top f j).unique
    (((SequenceSpace.WeightedLp.hasSum_single ENNReal.one_ne_top f).map T₁ T₁.continuous).map
      evalAdd
      ((continuous_apply j).comp SequenceSpace.WeightedLp.uniformContinuous_coe.continuous))

/-- Exact geometric-mean Riesz–Thorin bound for `weightedLpInterpOneTopCLM` when `1 ≤ p < ∞`:
`‖T_p‖ ≤ ‖T₁‖ ^ (1 / p.toReal) * ‖Tinf‖ ^ (1 - 1 / p.toReal)`. -/
theorem norm_weightedLpInterpOneTopCLM_le_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ‖weightedLpInterpOneTopCLM T₁ Tinf hagree p‖ ≤
      ‖T₁‖ ^ (1 / p.toReal) * ‖Tinf‖ ^ (1 - 1 / p.toReal) := by
  rw [weightedLpInterpOneTopCLM, dite_eq_right_iff.mpr fun h ↦ absurd h hp]
  exact (norm_weightedLpInterpCLM_le hw₁ hw₂ (coordSingleLM T₁) le_rfl le_top le_rfl le_top
    (one_top_inv_interp (p := p)).1 (one_top_inv_interp (p := p)).2
    (one_top_inv_interp (p := p)).2 (norm_nonneg T₁) (norm_nonneg Tinf)
    (memℓp_coordSingleLM_endpoint T₁ T₁ fun _ _ _ ↦ rfl)
    (norm_coordSingleLM_endpoint_le T₁ T₁ fun _ _ _ ↦ rfl)
    (memℓp_coordSingleLM_endpoint T₁ Tinf hagree)
    (norm_coordSingleLM_endpoint_le T₁ Tinf hagree) hp).trans_eq
    (by rw [sub_sub_cancel, ENNReal.toReal_inv, one_div])

/-- Uniform convexity bound `‖weightedLpInterpOneTopCLM T₁ Tinf hagree p‖ ≤ max ‖T₁‖ ‖Tinf‖`
valid for **all** `1 ≤ p ≤ ∞`. -/
theorem norm_weightedLpInterpOneTopCLM_le_max (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖weightedLpInterpOneTopCLM T₁ Tinf hagree p‖ ≤ max ‖T₁‖ ‖Tinf‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [weightedLpInterpOneTopCLM_top]; exact le_max_right _ _
  · refine (norm_weightedLpInterpOneTopCLM_le_rpow T₁ Tinf hagree hp).trans ?_
    set M := max ‖T₁‖ ‖Tinf‖
    have hM : 0 ≤ M := (norm_nonneg T₁).trans (le_max_left _ _)
    have hp_ge1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    have ht0 : 0 ≤ 1 / p.toReal := by positivity
    have ht1 : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.2 (div_le_one (by positivity) |>.2 hp_ge1)
    calc ‖T₁‖ ^ (1 / p.toReal) * ‖Tinf‖ ^ (1 - 1 / p.toReal)
        ≤ M ^ (1 / p.toReal) * M ^ (1 - 1 / p.toReal) :=
          mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) ht0)
            (Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) ht1)
            (by positivity) (by positivity)
      _ = M := by
          rcases hM.eq_or_lt with hM0 | hM_pos
          · rw [← hM0, Real.zero_rpow (div_pos zero_lt_one (by positivity)).ne', zero_mul]
          · rw [← Real.rpow_add hM_pos, add_sub_cancel, Real.rpow_one]

/-- Compatibility with `T₁` on `WeightedLp 1 w₁ hw₁ B₁`: for `1 ≤ p < ∞`,
`weightedLpInterpOneTopCLM` commutes with `WeightedLp.inclusionCLM` from `p = 1`. -/
theorem weightedLpInterpOneTopCLM_apply_of_mem_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : SequenceSpace.WeightedLp 1 w₁ hw₁ B₁) (j : ι₂) :
    weightedLpInterpOneTopCLM T₁ Tinf hagree p
      (SequenceSpace.WeightedLp.inclusionCLM ℂ (Fact.out : (1 : ℝ≥0∞) ≤ p) f) j = T₁ f j := by
  let fp := SequenceSpace.WeightedLp.inclusionCLM ℂ (Fact.out : (1 : ℝ≥0∞) ≤ p) f
  have h1 := weightedLpInterpOneTopCLM_hasSum_coord T₁ Tinf hagree hp fp j
  have h2 := weightedLpInterpOneTopCLM_hasSum_coord T₁ Tinf hagree ENNReal.one_ne_top f j
  rw [weightedLpInterpOneTopCLM_one] at h2
  have hcongr : (fun i ↦ T₁ (SequenceSpace.WeightedLp.single 1 i (fp i)) j) =
      fun i ↦ T₁ (SequenceSpace.WeightedLp.single 1 i (f i)) j := funext fun i ↦ by
    rw [show fp i = f i from SequenceSpace.WeightedLp.inclusionCLM_apply _ _ f i]
  exact (hcongr ▸ h1).unique h2

end OneTop

/-! ### 5. Non-Vacuity and Strict Sharpness Witnesses -/

section Witnesses

private noncomputable def broadcastFiniteCLM {ι : Type*} [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (i₀ : ι) (s : Finset ι) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SequenceSpace.WeightedLp p w hw ℂ →L[ℂ] SequenceSpace.WeightedLp p w hw ℂ :=
  ∑ k ∈ s, (SequenceSpace.WeightedLp.singleCLM (p := p) (w := w) (hw := hw) (X := ℂ) ℂ k).comp
    (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (((w k : ℝ) : ℂ)⁻¹)).comp
      (SequenceSpace.WeightedLp.evalCLM (p := p) (w := w) (hw := hw) ℂ i₀))

private theorem broadcastFiniteCLM_apply {ι : Type*} [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (i₀ : ι) (s : Finset ι) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : SequenceSpace.WeightedLp p w hw ℂ) (j : ι) :
    broadcastFiniteCLM hw i₀ s p f j = if j ∈ s then ((w j : ℝ) : ℂ)⁻¹ * f i₀ else 0 := by
  simp only [broadcastFiniteCLM, FunLike.coe_sum, Finset.sum_apply,
    SequenceSpace.WeightedLp.sum_apply, ContinuousLinearMap.comp_apply,
    SequenceSpace.WeightedLp.singleCLM_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    SequenceSpace.WeightedLp.evalCLM_apply, SequenceSpace.WeightedLp.single_apply,
    Pi.single_apply, Finset.sum_ite_eq]

private theorem norm_broadcastFiniteCLM_one {ι : Type*} [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (i₀ : ι) (hw0 : w i₀ = 1) (s : Finset ι) :
    ‖broadcastFiniteCLM hw i₀ s 1‖ = (s.card : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hf0 : ‖f i₀‖ ≤ ‖f‖ := by
      simpa [hw0] using SequenceSpace.WeightedLp.norm_mul_apply_le_norm one_ne_zero f i₀
    refine SequenceSpace.WeightedLp.norm_le_of_forall_sum_le (by simp) (by positivity) fun t ↦ ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    calc ∑ j ∈ t, w j * ‖broadcastFiniteCLM hw i₀ s 1 f j‖
        ≤ ∑ j ∈ t ∪ s, w j * ‖broadcastFiniteCLM hw i₀ s 1 f j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun j _ _ ↦ mul_nonneg (hw j).le (norm_nonneg _)
      _ = ∑ j ∈ s, w j * ‖broadcastFiniteCLM hw i₀ s 1 f j‖ :=
          (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
            rw [broadcastFiniteCLM_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj, norm_zero,
              mul_zero]).symm
      _ = (s.card : ℝ) * ‖f i₀‖ := by
          rw [Finset.sum_congr rfl fun j hj ↦ by
            rw [broadcastFiniteCLM_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h, norm_mul,
              norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw j).le, ← mul_assoc,
              mul_inv_cancel₀ (hw j).ne', one_mul], Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.card : ℝ) * ‖f‖ := by gcongr
  · let e0 : SequenceSpace.WeightedLp 1 w hw ℂ := SequenceSpace.WeightedLp.single 1 i₀ 1
    have he0 : ‖e0‖ = 1 := by
      rw [SequenceSpace.WeightedLp.norm_single zero_lt_one, hw0, norm_one, mul_one]
    have hsum := SequenceSpace.WeightedLp.sum_rpow_le_norm_rpow (p := 1) (by simp)
      (broadcastFiniteCLM hw i₀ s 1 e0) s
    simp only [ENNReal.toReal_one, Real.rpow_one] at hsum
    have heval : ∑ j ∈ s, w j * ‖broadcastFiniteCLM hw i₀ s 1 e0 j‖ = (s.card : ℝ) :=
      (Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl fun j hj ↦ by
        rw [broadcastFiniteCLM_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
        simp [e0, Real.norm_of_nonneg (hw j).le, mul_inv_cancel₀ (hw j).ne']).trans (by simp)
    have hle := (broadcastFiniteCLM hw i₀ s 1).le_opNorm e0
    rw [heval] at hsum; rw [he0, mul_one] at hle; exact hsum.trans hle

private theorem norm_broadcastFiniteCLM_top {ι : Type*} [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (i₀ : ι) (hw0 : w i₀ = 1) (s : Finset ι) (hs : s.Nonempty) :
    ‖broadcastFiniteCLM hw i₀ s ∞‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    have hf0 : ‖f i₀‖ ≤ ‖f‖ := by
      simpa [hw0] using SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f i₀
    refine SequenceSpace.WeightedLp.norm_le_of_forall_mul_le _ (norm_nonneg f) fun j ↦ ?_
    rw [broadcastFiniteCLM_apply]
    split_ifs with hj
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw j).le, ← mul_assoc,
        mul_inv_cancel₀ (hw j).ne', one_mul]; exact hf0
    · simp [norm_nonneg f]
  · obtain ⟨k₀, hk₀⟩ := hs
    let e0 : SequenceSpace.WeightedLp ∞ w hw ℂ := SequenceSpace.WeightedLp.single ∞ i₀ 1
    have he0 : ‖e0‖ = 1 := by
      rw [SequenceSpace.WeightedLp.norm_single ENNReal.zero_lt_top, hw0, norm_one, mul_one]
    have h0 := SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero
      (broadcastFiniteCLM hw i₀ s ∞ e0) k₀
    have hval : w k₀ * ‖broadcastFiniteCLM hw i₀ s ∞ e0 k₀‖ = 1 := by
      rw [broadcastFiniteCLM_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
      simp [e0, Real.norm_of_nonneg (hw k₀).le, mul_inv_cancel₀ (hw k₀).ne']
    have hle := (broadcastFiniteCLM hw i₀ s ∞).le_opNorm e0
    rw [hval] at h0; rw [he0, mul_one] at hle; exact h0.trans hle

private theorem witness_of_broadcastFiniteCLM {ι : Type*} [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (i₀ : ι) (hw0 : w i₀ = 1) (s : Finset ι) (hs : s.Nonempty) :
    ∃ (T₁ : SequenceSpace.WeightedLp 1 w hw ℂ →L[ℂ] SequenceSpace.WeightedLp 1 w hw ℂ)
      (Tinf : SequenceSpace.WeightedLp ∞ w hw ℂ →L[ℂ] SequenceSpace.WeightedLp ∞ w hw ℂ)
      (hagree : ∀ (i : ι) (b : ℂ) (j : ι),
        T₁ (SequenceSpace.WeightedLp.single 1 i b) j =
          Tinf (SequenceSpace.WeightedLp.single ∞ i b) j),
      ‖T₁‖ = (s.card : ℝ) ∧ ‖Tinf‖ = 1 ∧
        ‖weightedLpInterpOneTopCLM T₁ Tinf hagree 2‖ ≤ Real.sqrt (s.card : ℝ) := by
  let T₁ := broadcastFiniteCLM hw i₀ s 1
  let Tinf := broadcastFiniteCLM hw i₀ s ∞
  have hagree : ∀ (i : ι) (b : ℂ) (j : ι),
      T₁ (SequenceSpace.WeightedLp.single 1 i b) j =
        Tinf (SequenceSpace.WeightedLp.single ∞ i b) j := fun i b j ↦ by
    rw [broadcastFiniteCLM_apply, broadcastFiniteCLM_apply]; simp
  have hT₁ := norm_broadcastFiniteCLM_one hw i₀ hw0 s
  have hTinf := norm_broadcastFiniteCLM_top hw i₀ hw0 s hs
  refine ⟨T₁, Tinf, hagree, hT₁, hTinf, ?_⟩
  have hbd := norm_weightedLpInterpOneTopCLM_le_rpow T₁ Tinf hagree (p := 2) (by norm_num)
  rwa [hT₁, hTinf, ENNReal.toReal_ofNat, Real.one_rpow, mul_one, ← Real.sqrt_eq_rpow] at hbd

/-- **Infinite-dimensional polynomial-weight Riesz–Thorin witness** on
`WeightedLp p (fun n : ℕ ↦ 1 + (n : ℝ)) _ ℂ`: the rank-4 weighted broadcasting operator
`T f = ∑ k < 4, single p k ((1 + k)⁻¹ f 0)` satisfies `‖T₁‖ = 4`, `‖Tinf‖ = 1`, and its
Riesz–Thorin interpolant at `p = 2` satisfies `‖T₂‖ ≤ 2 < max ‖T₁‖ ‖Tinf‖ = 4`. -/
theorem polyWeightShiftWitness :
    ∃ (T₁ : SequenceSpace.WeightedLp 1 (fun n : ℕ ↦ 1 + (n : ℝ))
          (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ →L[ℂ]
          SequenceSpace.WeightedLp 1 (fun n : ℕ ↦ 1 + (n : ℝ))
            (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ)
      (Tinf : SequenceSpace.WeightedLp ∞ (fun n : ℕ ↦ 1 + (n : ℝ))
          (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ →L[ℂ]
          SequenceSpace.WeightedLp ∞ (fun n : ℕ ↦ 1 + (n : ℝ))
            (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) ℂ)
      (hagree : ∀ (i : ℕ) (b : ℂ) (j : ℕ),
        T₁ (SequenceSpace.WeightedLp.single 1 i b) j =
          Tinf (SequenceSpace.WeightedLp.single ∞ i b) j),
      ‖T₁‖ = 4 ∧ ‖Tinf‖ = 1 ∧
        ‖weightedLpInterpOneTopCLM T₁ Tinf hagree 2‖ ≤ 2 ∧
        ‖weightedLpInterpOneTopCLM T₁ Tinf hagree 2‖ < max ‖T₁‖ ‖Tinf‖ := by
  obtain ⟨T₁, Tinf, hagree, h1, hinf, h2⟩ :=
    witness_of_broadcastFiniteCLM (w := fun n : ℕ ↦ 1 + (n : ℝ))
      (fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one n.cast_nonneg) 0
      (by norm_num) (Finset.range 4) ⟨0, by simp⟩
  simp only [Finset.card_range, Nat.cast_ofNat] at h1 h2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
  exact ⟨T₁, Tinf, hagree, h1, hinf, h2, by rw [h1, hinf]; exact h2.trans_lt (by norm_num)⟩

/-- **`Fin 2` matrix witness** demonstrating strict logarithmic convexity `‖T₂‖ ≤ √2 < 2 = ‖T₁‖`
for the rank-one broadcasting operator `(f₀, f₁) ↦ (f₀, f₀)` on `WeightedLp p (fun _ ↦ 1) _ ℂ`. -/
theorem fin2WeightedMatrixWitness :
    ∃ (T₁ : SequenceSpace.WeightedLp 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ℂ →L[ℂ]
          SequenceSpace.WeightedLp 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ℂ)
      (Tinf : SequenceSpace.WeightedLp ∞ (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ℂ →L[ℂ]
          SequenceSpace.WeightedLp ∞ (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ℂ)
      (hagree : ∀ (i : Fin 2) (b : ℂ) (j : Fin 2),
        T₁ (SequenceSpace.WeightedLp.single 1 i b) j =
          Tinf (SequenceSpace.WeightedLp.single ∞ i b) j),
      ‖T₁‖ = 2 ∧ ‖Tinf‖ = 1 ∧
        ‖weightedLpInterpOneTopCLM T₁ Tinf hagree 2‖ ≤ Real.sqrt 2 ∧
        ‖weightedLpInterpOneTopCLM T₁ Tinf hagree 2‖ < max ‖T₁‖ ‖Tinf‖ := by
  obtain ⟨T₁, Tinf, hagree, h1, hinf, h2⟩ :=
    witness_of_broadcastFiniteCLM (w := fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0
      rfl Finset.univ ⟨0, Finset.mem_univ _⟩
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h1 h2
  refine ⟨T₁, Tinf, hagree, h1, hinf, h2, ?_⟩
  rw [h1, hinf]
  exact h2.trans_lt ((Real.sqrt_lt' (by norm_num)).2 (by norm_num) |>.trans_le (le_max_left 2 1))

end Witnesses

end Interpolation
