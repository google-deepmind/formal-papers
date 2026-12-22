module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
public import TauCeti.Probability.Process.Predictable.Basic

import PaperLib.Probability.StochasticCalculus.ItoFormula.Brownian
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.PrefixSum
import Mathlib.Analysis.BoundedVariation
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Pathwise Finite-Variation Riemann–Stieltjes Process Integration

This module develops pathwise finite-variation Riemann–Stieltjes process integration on `ℝ≥0`
and its filtration-measurability properties:

1. **Pathwise finite-variation Riemann–Stieltjes process integration
   (`ProbabilityTheory.stieltjesProcessIntegral`)**: integration `∫_{(0, t]} Y_s(ω) dA_s(ω)` against
   the finite-horizon Stieltjes vector measure `BoundedVariationOn.vectorMeasureIcc`, tagged
   Riemann–Stieltjes and `leftItoSum` convergence, bilinearity, constant-integrand evaluation,
   deterministic Föllmer–Stieltjes integration by parts, sample-path continuity, and evaluation
   for Lebesgue-density drifts (`TauCeti.nnvolume`).
2. **Filtration adaptation, predictability, and `[Nontrivial]` witnesses**: strong adaptation and
   strong predictability on raw filtrations without usual conditions, together with positive and
   negative witnesses on `[0, 1]` and nontrivial sample spaces.

## Main declarations

* `ProbabilityTheory.stieltjesProcessIntegral`, `ProbabilityTheory.stieltjesProcessIntegral_def`,
  `ProbabilityTheory.stieltjesProcessIntegral_of_not_boundedVariationOn`,
  `ProbabilityTheory.stieltjesProcessIntegral_congr_on_Icc`,
  `ProbabilityTheory.tendsto_sum_stieltjesProcessIntegral`,
  `ProbabilityTheory.tendsto_leftItoSum_stieltjesProcessIntegral`,
  `ProbabilityTheory.stieltjesProcessIntegral_const_left`,
  `ProbabilityTheory.stieltjesProcessIntegral_add_left`,
  `ProbabilityTheory.stieltjesProcessIntegral_sub_left`,
  `ProbabilityTheory.stieltjesProcessIntegral_add_right`,
  `ProbabilityTheory.stieltjesProcessIntegral_const_mul_right`,
  `ProbabilityTheory.stieltjesProcessIntegral_sub_right`,
  `ProbabilityTheory.tendsto_leftItoSum_of_boundedVariationOn_left`,
  `ProbabilityTheory.stieltjesProcessIntegral_add_stieltjesProcessIntegral`,
  `ProbabilityTheory.stieltjesProcessIntegral_self`,
  `ProbabilityTheory.continuous_stieltjesProcessIntegral`,
  `ProbabilityTheory.stieltjesProcessIntegral_eq_integral_mul`.
* `MeasureTheory.StronglyAdapted.stieltjesProcessIntegral`,
  `MeasureTheory.StronglyAdapted.isStronglyPredictable_stieltjesProcessIntegral`.
* `ProbabilityTheory.exists_nontrivial_stieltjesProcessIntegral_ne_zero`,
  `ProbabilityTheory.hasPathwiseQuadVarAlong_sq_const_zero_and_not_id`,
  `ProbabilityTheory.exists_continuousOn_hasPathwiseQuadVarAlong_not_boundedVariationOn`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set TauCeti
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### Pathwise finite-variation Riemann–Stieltjes process integration -/

section StieltjesProcessIntegral

private lemma boundedVariationOn_comp_toNNReal_iff {E : Type*} [PseudoEMetricSpace E]
    (f : ℝ≥0 → E) (a b : ℝ≥0) :
    BoundedVariationOn (fun r : ℝ ↦ f r.toNNReal) (Icc (a : ℝ) b) ↔
      BoundedVariationOn f (Icc a b) := by
  have himg : Real.toNNReal '' Icc (a : ℝ) b = Icc a b := by
    ext s; simp only [mem_image, Set.mem_Icc]
    exact ⟨by rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
              exact ⟨(Real.le_toNNReal_iff_coe_le (a.coe_nonneg.trans hr1)).mpr hr1,
                Real.toNNReal_le_iff_le_coe.mpr hr2⟩,
      fun ⟨hs1, hs2⟩ ↦ ⟨s, ⟨NNReal.coe_le_coe.mpr hs1, NNReal.coe_le_coe.mpr hs2⟩,
        Real.toNNReal_coe⟩⟩
  have hev := eVariationOn.comp_eq_of_monotoneOn f Real.toNNReal
    (t := Icc (a : ℝ) b) (fun _ _ _ _ hle ↦ Real.toNNReal_le_toNNReal hle)
  simp only [Function.comp_def, himg] at hev
  simp only [BoundedVariationOn, hev]

/-- Pathwise finite-variation Riemann–Stieltjes process integral `∫_{(0, t]} Y_s(ω) dA_s(ω)`
against the finite-horizon Stieltjes vector measure of `r ↦ A r.toNNReal ω` on `[0, t]`,
defaulting to `0` if `A · ω` does not have bounded variation on `Icc 0 t`. -/
def stieltjesProcessIntegral {Ω : Type*} (Y A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if hA : BoundedVariationOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (t : ℝ)) then
    ∫ᵛ r in Ioc 0 (t : ℝ), Y r.toNNReal ω
      ∂[ContinuousLinearMap.mul ℝ ℝ; hA.vectorMeasureIcc t.coe_nonneg] else 0

/-- Definitional formula for `stieltjesProcessIntegral Y A t ω`. -/
theorem stieltjesProcessIntegral_def {Ω : Type*} (Y A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stieltjesProcessIntegral Y A t ω = by
      classical
      exact if hA : BoundedVariationOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (t : ℝ)) then
        ∫ᵛ r in Ioc 0 (t : ℝ), Y r.toNNReal ω
          ∂[ContinuousLinearMap.mul ℝ ℝ; hA.vectorMeasureIcc t.coe_nonneg] else 0 := by rfl

/-- When `A · ω` does not have bounded variation on `Icc 0 t`, `stieltjesProcessIntegral Y A t ω`
evaluates to its totalized fallback `0`. -/
theorem stieltjesProcessIntegral_of_not_boundedVariationOn {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ)
    {A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hA : ¬ BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    stieltjesProcessIntegral Y A t ω = 0 := by
  have hAr : ¬ BoundedVariationOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (t : ℝ)) :=
    fun h ↦ hA ((boundedVariationOn_comp_toNNReal_iff (fun s ↦ A s ω) 0 t).mp h)
  rw [stieltjesProcessIntegral_def, dite_eq_right hAr]

/-- `stieltjesProcessIntegral Y A` vanishes identically at time `0`. -/
@[simp, grind =]
theorem stieltjesProcessIntegral_zero_time {Ω : Type*} (Y A : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    stieltjesProcessIntegral Y A 0 ω = 0 := by
  rw [stieltjesProcessIntegral_def]; split_ifs <;> simp

/-- `stieltjesProcessIntegral` vanishes when its integrand is identically `0`. -/
@[simp, grind =]
theorem stieltjesProcessIntegral_zero_left {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : stieltjesProcessIntegral (0 : ℝ≥0 → Ω → ℝ) A t ω = 0 := by
  rw [stieltjesProcessIntegral_def]; split_ifs <;> simp

/-- `stieltjesProcessIntegral` vanishes when its integrator is identically `0`. -/
@[simp, grind =]
theorem stieltjesProcessIntegral_zero_right {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : stieltjesProcessIntegral Y (0 : ℝ≥0 → Ω → ℝ) t ω = 0 := by
  have h0 : BoundedVariationOn (fun r : ℝ ↦ (0 : ℝ≥0 → Ω → ℝ) r.toNNReal ω) (Icc 0 (t : ℝ)) := by
    simp [BoundedVariationOn, eVariationOn]
  have hvm : h0.vectorMeasureIcc t.coe_nonneg = 0 := by
    symm; rw [h0.eq_vectorMeasureIcc_iff t.coe_nonneg (fun _ _ ↦ continuousWithinAt_const)]; simp
  rw [stieltjesProcessIntegral_def, dite_eq_left h0, hvm]; simp

/-- Congruence of `stieltjesProcessIntegral` under pathwise agreement on `Icc 0 t`. -/
theorem stieltjesProcessIntegral_congr_on_Icc {Ω : Type*} {Y₁ Y₂ A₁ A₂ : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hY : EqOn (fun s ↦ Y₁ s ω) (fun s ↦ Y₂ s ω) (Icc 0 t))
    (hA : EqOn (fun s ↦ A₁ s ω) (fun s ↦ A₂ s ω) (Icc 0 t)) :
    stieltjesProcessIntegral Y₁ A₁ t ω = stieltjesProcessIntegral Y₂ A₂ t ω := by
  have hAr : EqOn (fun r : ℝ ↦ A₁ r.toNNReal ω) (fun r : ℝ ↦ A₂ r.toNNReal ω) (Icc 0 (t : ℝ)) :=
    fun _ hr ↦ hA ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hYr : EqOn (fun r : ℝ ↦ Y₁ r.toNNReal ω) (fun r : ℝ ↦ Y₂ r.toNNReal ω) (Ioc 0 (t : ℝ)) :=
    fun _ hr ↦ hY ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  rw [stieltjesProcessIntegral_def, stieltjesProcessIntegral_def]
  by_cases h1 : BoundedVariationOn (fun r : ℝ ↦ A₁ r.toNNReal ω) (Icc 0 (t : ℝ))
  · have h2 := h1.congr hAr
    rw [dite_eq_left h1, dite_eq_left h2, h1.vectorMeasureIcc_congr h2 t.coe_nonneg hAr]
    exact VectorMeasure.setIntegral_congr_fun hYr
  · rw [dite_eq_right h1, dite_eq_right (fun h ↦ h1 (h.congr hAr.symm))]

/-- Tagged Riemann–Stieltjes sums of a continuous integrand `Y · ω` against a continuous
bounded-variation path `A · ω` on `[0, t]` converge to `stieltjesProcessIntegral Y A t ω`. -/
theorem tendsto_sum_stieltjesProcessIntegral {Ω ι : Type*} {Y A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t))
    {l : Filter ι} {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = 0) (hn : ∀ k, τ k (n k) = t)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      Y (ξ k i).toNNReal ω * (A (τ k (i + 1)).toNNReal ω - A (τ k i).toNNReal ω))
      l (𝓝 (stieltjesProcessIntegral Y A t ω)) := by
  have hAr_bv : BoundedVariationOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (t : ℝ)) :=
    (boundedVariationOn_comp_toNNReal_iff (fun s ↦ A s ω) 0 t).mpr hA_bv
  have hmaps : MapsTo Real.toNNReal (Icc 0 (t : ℝ)) (Icc 0 t) :=
    fun _ hr ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hYr : ContinuousOn (fun r : ℝ ↦ Y r.toNNReal ω) (Icc 0 (t : ℝ)) :=
    hY.comp continuous_real_toNNReal.continuousOn hmaps
  have hAr_cont : ContinuousOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (t : ℝ)) :=
    hA_cont.comp continuous_real_toNNReal.continuousOn hmaps
  rw [stieltjesProcessIntegral_def, dite_eq_left hAr_bv]
  refine (MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc
    (μ := hAr_bv.vectorMeasureIcc t.coe_nonneg) (B := ContinuousLinearMap.mul ℝ ℝ)
    hYr hτ h₀ hn hξ hmesh hδ).congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hcell (j : ℕ) (hj : j ≤ n k) : τ k j ∈ Icc 0 (t : ℝ) := by
    simpa only [h₀ k, hn k] using (hτ k).mapsTo_Icc ⟨Nat.zero_le j, hj⟩
  have hi' := Finset.mem_range.mp hi
  rw [hAr_bv.vectorMeasureIcc_Ioc t.coe_nonneg
    ((hAr_cont _ (hcell i hi'.le)).mono (Icc_subset_Icc_left (hcell i hi'.le).1))
    ((hAr_cont _ (hcell (i + 1) hi')).mono (Icc_subset_Icc_left (hcell (i + 1) hi').1))
    (hcell i hi'.le) (hcell (i + 1) hi') (hτ k (Nat.le_succ i)), ContinuousLinearMap.mul_apply']

/-- Left-endpoint Riemann–Itô sums `leftItoSum (Y · ω) (A · ω) (τ k)` of a continuous integrand
against a continuous bounded-variation integrator on `[0, t]` converge along `l` to
`stieltjesProcessIntegral Y A t ω`. -/
theorem tendsto_leftItoSum_stieltjesProcessIntegral {Ω κ : Type*} {Y A : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω}
    (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t))
    {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ≥0}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = 0)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = t)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), (τ k i.succ : ℝ) - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ leftItoSum (fun s : ℝ≥0 ↦ Y s ω) (fun s ↦ A s ω) (τ k))
      l (𝓝 (stieltjesProcessIntegral Y A t ω)) := by
  let u (k : κ) (m : ℕ) : ℝ := (τ k (Fin.ofNat (N k + 1) (min m (N k))) : ℝ)
  have hu_eq (k : κ) (j : Fin (N k + 1)) : u k j = (τ k j : ℝ) := by
    simp [u, min_eq_left (Nat.le_of_lt_succ j.isLt)]
  have hu_mono (k : κ) : Monotone (u k) := fun m₁ m₂ hm ↦
    NNReal.coe_le_coe.mpr (hτ_mono k (by
      simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (min_le_right _ _)),
        min_le_min_right (N k) hm]))
  have hlim := tendsto_sum_stieltjesProcessIntegral hY hA_cont hA_bv (n := N) (τ := u) (ξ := u)
    hu_mono (fun k ↦ by simpa [hτ_zero k] using hu_eq k 0)
    (fun k ↦ by simpa [hτ_last k] using hu_eq k (Fin.last (N k)))
    (fun k i _ ↦ ⟨le_rfl, hu_mono k (Nat.le_succ i)⟩)
    (fun k i hi ↦ by
      let idx : Fin (N k) := ⟨i, hi⟩
      rw [show u k (i + 1) = (τ k idx.succ : ℝ) from hu_eq k idx.succ,
        show u k i = (τ k idx.castSucc : ℝ) from hu_eq k idx.castSucc]
      exact hmesh k idx) hδ
  refine hlim.congr fun k ↦ ?_
  rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show u k (i + 1) = (τ k i.succ : ℝ) from hu_eq k i.succ,
    show u k i = (τ k i.castSucc : ℝ) from hu_eq k i.castSucc,
    Real.toNNReal_coe, Real.toNNReal_coe]

/-- Scaling the integrand of `stieltjesProcessIntegral` by a constant `c` scales the integral by
`c`. -/
@[simp]
theorem stieltjesProcessIntegral_const_mul_left {Ω : Type*} (c : ℝ) (Y A : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    stieltjesProcessIntegral (fun s ω' ↦ c * Y s ω') A t ω =
      c * stieltjesProcessIntegral Y A t ω := by
  rw [stieltjesProcessIntegral_def, stieltjesProcessIntegral_def]
  split_ifs with hA
  · exact MeasureTheory.VectorMeasure.integral_const_mul _ c _
  · exact (mul_zero c).symm

/-- Negating the integrand of `stieltjesProcessIntegral` negates the integral. -/
@[simp]
theorem stieltjesProcessIntegral_neg_left {Ω : Type*} (Y A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stieltjesProcessIntegral (-Y) A t ω = -stieltjesProcessIntegral Y A t ω := by
  have heq : (-Y) = fun s ω' ↦ (-1 : ℝ) * Y s ω' := by ext; simp
  rw [heq, stieltjesProcessIntegral_const_mul_left]; ring

private lemma tendsto_dyadic_stieltjesProcessIntegral {Ω : Type*} {Y A : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (2 ^ k),
      Y ((min i (2 ^ k) : ℕ) * (t : ℝ) / 2 ^ k).toNNReal ω *
        (A ((min (i + 1) (2 ^ k) : ℕ) * (t : ℝ) / 2 ^ k).toNNReal ω -
          A ((min i (2 ^ k) : ℕ) * (t : ℝ) / 2 ^ k).toNNReal ω))
      atTop (𝓝 (stieltjesProcessIntegral Y A t ω)) := by
  let τ (k i : ℕ) : ℝ := (min i (2 ^ k) : ℕ) * (t : ℝ) / (2 ^ k : ℝ)
  have hmono (k : ℕ) : Monotone (τ k) := fun _ _ hij ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min_right _ hij)) t.coe_nonneg)
    (by positivity)
  exact tendsto_sum_stieltjesProcessIntegral hY hA_cont hA_bv (n := (2 ^ ·)) (τ := τ) (ξ := τ)
    hmono (fun _ ↦ by simp [τ])
    (fun _ ↦ by dsimp [τ]; rw [min_self, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by positivity)])
    (fun k i _ ↦ ⟨le_rfl, hmono k (Nat.le_succ i)⟩) (δ := fun k ↦ (t : ℝ) * (1 / 2 : ℝ) ^ k)
    (fun k i hi ↦ by
      dsimp [τ]; rw [min_eq_left (Nat.succ_le_of_lt hi), min_eq_left hi.le]; push_cast
      rw [one_div_pow]; exact le_of_eq (by ring))
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (t : ℝ))

/-- Constant-integrand evaluation of `stieltjesProcessIntegral`: when `A · ω` is continuous and of
bounded variation on `Icc 0 t`, integrating the constant `c` gives `c * (A t ω - A 0 ω)`. -/
theorem stieltjesProcessIntegral_const_left {Ω : Type*} (c : ℝ) {A : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    stieltjesProcessIntegral (fun _ _ ↦ c) A t ω = c * (A t ω - A 0 ω) := by
  refine tendsto_nhds_unique
    (tendsto_dyadic_stieltjesProcessIntegral continuousOn_const hA_cont hA_bv)
    (tendsto_const_nhds.congr fun k ↦ ?_)
  rw [← Finset.mul_sum, Finset.sum_range_sub
    (fun i ↦ A ((min i (2 ^ k) : ℕ) * (t : ℝ) / 2 ^ k).toNNReal ω)]
  have hlast : ((min (2 ^ k) (2 ^ k) : ℕ) * (t : ℝ) / 2 ^ k).toNNReal = t := by
    rw [min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity),
      Real.toNNReal_coe]
  have hzero : ((min 0 (2 ^ k) : ℕ) * (t : ℝ) / 2 ^ k).toNNReal = 0 := by simp
  rw [hlast, hzero]

/-- Left additivity of `stieltjesProcessIntegral` for continuous integrands against a continuous
bounded-variation integrator on `[0, t]`. -/
theorem stieltjesProcessIntegral_add_left {Ω : Type*} {Y₁ Y₂ A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hY₁ : ContinuousOn (fun s ↦ Y₁ s ω) (Icc 0 t))
    (hY₂ : ContinuousOn (fun s ↦ Y₂ s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    stieltjesProcessIntegral (Y₁ + Y₂) A t ω =
      stieltjesProcessIntegral Y₁ A t ω + stieltjesProcessIntegral Y₂ A t ω :=
  tendsto_nhds_unique (tendsto_dyadic_stieltjesProcessIntegral (hY₁.add hY₂) hA_cont hA_bv)
    (((tendsto_dyadic_stieltjesProcessIntegral hY₁ hA_cont hA_bv).add
      (tendsto_dyadic_stieltjesProcessIntegral hY₂ hA_cont hA_bv)).congr fun _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul])

/-- Right additivity of `stieltjesProcessIntegral` in the integrator for continuous `Y, A₁, A₂` of
bounded variation on `[0, t]`. -/
theorem stieltjesProcessIntegral_add_right {Ω : Type*} {Y A₁ A₂ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 t))
    (hA₁_cont : ContinuousOn (fun s ↦ A₁ s ω) (Icc 0 t))
    (hA₁_bv : BoundedVariationOn (fun s ↦ A₁ s ω) (Icc 0 t))
    (hA₂_cont : ContinuousOn (fun s ↦ A₂ s ω) (Icc 0 t))
    (hA₂_bv : BoundedVariationOn (fun s ↦ A₂ s ω) (Icc 0 t)) :
    stieltjesProcessIntegral Y (A₁ + A₂) t ω =
      stieltjesProcessIntegral Y A₁ t ω + stieltjesProcessIntegral Y A₂ t ω :=
  tendsto_nhds_unique
    (tendsto_dyadic_stieltjesProcessIntegral hY (hA₁_cont.add hA₂_cont) (hA₁_bv.add hA₂_bv))
    (((tendsto_dyadic_stieltjesProcessIntegral hY hA₁_cont hA₁_bv).add
      (tendsto_dyadic_stieltjesProcessIntegral hY hA₂_cont hA₂_bv)).congr fun _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring)

/-- Right scalar homogeneity of `stieltjesProcessIntegral` in the integrator for continuous `Y, A`
with `A` of bounded variation on `[0, t]`. -/
theorem stieltjesProcessIntegral_const_mul_right {Ω : Type*} (c : ℝ) {Y A : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    stieltjesProcessIntegral Y (fun s ω' ↦ c * A s ω') t ω =
      c * stieltjesProcessIntegral Y A t ω :=
  tendsto_nhds_unique
    (tendsto_dyadic_stieltjesProcessIntegral (A := fun s ω' ↦ c * A s ω') hY
      (continuousOn_const.mul hA_cont)
      (((monotoneOn_const (c := c)).boundedVariationOn (C := |c|) fun _ _ ↦ le_rfl).fun_mul hA_bv))
    (((tendsto_dyadic_stieltjesProcessIntegral hY hA_cont hA_bv).const_mul c).congr fun _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Right negation linearity of `stieltjesProcessIntegral` in the integrator. -/
theorem stieltjesProcessIntegral_neg_right {Ω : Type*} {Y A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    stieltjesProcessIntegral Y (-A) t ω = -stieltjesProcessIntegral Y A t ω := by
  have heq : (-A) = fun s ω' ↦ (-1 : ℝ) * A s ω' := by ext; simp
  rw [heq, stieltjesProcessIntegral_const_mul_right (-1) hY hA_cont hA_bv]; ring

/-- Right subtraction linearity of `stieltjesProcessIntegral` in the integrator. -/
theorem stieltjesProcessIntegral_sub_right {Ω : Type*} {Y A₁ A₂ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 t))
    (hA₁_cont : ContinuousOn (fun s ↦ A₁ s ω) (Icc 0 t))
    (hA₁_bv : BoundedVariationOn (fun s ↦ A₁ s ω) (Icc 0 t))
    (hA₂_cont : ContinuousOn (fun s ↦ A₂ s ω) (Icc 0 t))
    (hA₂_bv : BoundedVariationOn (fun s ↦ A₂ s ω) (Icc 0 t)) :
    stieltjesProcessIntegral Y (A₁ - A₂) t ω =
      stieltjesProcessIntegral Y A₁ t ω - stieltjesProcessIntegral Y A₂ t ω := by
  have hneg_bv : BoundedVariationOn (fun s ↦ (-A₂) s ω) (Icc 0 t) := by
    rw [BoundedVariationOn, show (fun s ↦ (-A₂) s ω) = -(fun s ↦ A₂ s ω) from rfl, eVariationOn.neg]
    exact hA₂_bv
  rw [sub_eq_add_neg, stieltjesProcessIntegral_add_right hY hA₁_cont hA₁_bv hA₂_cont.neg hneg_bv,
    stieltjesProcessIntegral_neg_right hY hA₂_cont hA₂_bv, ← sub_eq_add_neg]

/-- Left subtraction linearity of `stieltjesProcessIntegral` in the integrand. -/
theorem stieltjesProcessIntegral_sub_left {Ω : Type*} {Y₁ Y₂ A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hY₁ : ContinuousOn (fun s ↦ Y₁ s ω) (Icc 0 t))
    (hY₂ : ContinuousOn (fun s ↦ Y₂ s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    stieltjesProcessIntegral (Y₁ - Y₂) A t ω =
      stieltjesProcessIntegral Y₁ A t ω - stieltjesProcessIntegral Y₂ A t ω := by
  rw [sub_eq_add_neg, stieltjesProcessIntegral_add_left hY₁ hY₂.neg hA_cont hA_bv,
    stieltjesProcessIntegral_neg_left, ← sub_eq_add_neg]

/-- **Deterministic Föllmer–Stieltjes integration by parts**: if `Y · ω` is continuous on
`Icc 0 t`, `A · ω` is continuous and of bounded variation on `Icc 0 t`, `τ` is a vanishing-mesh
monotone partition family of `[0, t]`, and `covariationSum (Y · ω) (Y · ω) (τ k)` is eventually
bounded along `l`, then `leftItoSum (A · ω) (Y · ω) (τ k)` converges along `l` to
`Y t ω * A t ω - Y 0 ω * A 0 ω - stieltjesProcessIntegral Y A t ω`. -/
theorem tendsto_leftItoSum_of_boundedVariationOn_left {Ω κ : Type*} {Y A : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω}
    (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t))
    {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ≥0}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = 0)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = t)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), (τ k i.succ : ℝ) - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hY_bdd : ∃ M : ℝ, ∀ᶠ k in l,
      covariationSum (fun s : ℝ≥0 ↦ Y s ω) (fun s ↦ Y s ω) (τ k) ≤ M) :
    Tendsto (fun k ↦ leftItoSum (fun s : ℝ≥0 ↦ A s ω) (fun s ↦ Y s ω) (τ k))
      l (𝓝 (Y t ω * A t ω - Y 0 ω * A 0 ω - stieltjesProcessIntegral Y A t ω)) := by
  let Yr (r : ℝ) : ℝ := Y r.toNNReal ω
  let Ar (r : ℝ) : ℝ := A r.toNNReal ω
  let τr (k : κ) (j : Fin (N k + 1)) : ℝ := (τ k j : ℝ)
  have hmaps : MapsTo Real.toNNReal (Icc 0 (t : ℝ)) (Icc 0 t) :=
    fun _ hr ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hAr_cont : ContinuousOn Ar (Icc 0 (t : ℝ)) :=
    hA_cont.comp continuous_real_toNNReal.continuousOn hmaps
  have hAr_bv : BoundedVariationOn Ar (Icc 0 (t : ℝ)) :=
    (boundedVariationOn_comp_toNNReal_iff (fun s ↦ A s ω) 0 t).mpr hA_bv
  have hYr_bdd : ∃ M : ℝ, ∀ᶠ k in l, covariationSum Yr Yr (τr k) ≤ M := by
    obtain ⟨M, hM⟩ := hY_bdd
    refine ⟨M, hM.mono fun k hk ↦ ?_⟩
    simpa only [covariationSum_def, Yr, τr, Real.toNNReal_coe] using hk
  have hsum := tendsto_leftItoSum_add_leftItoSum_of_boundedVariationOn_right hAr_cont hAr_bv
    (fun k _ _ hij ↦ NNReal.coe_le_coe.mpr (hτ_mono k hij))
    (fun k ↦ by simp [hτ_zero k])
    (fun k ↦ by simp [hτ_last k]) hmesh hδ hYr_bdd
  simp only [Yr, Ar, Real.toNNReal_coe, Real.toNNReal_zero] at hsum
  have hst := tendsto_leftItoSum_stieltjesProcessIntegral hY hA_cont hA_bv
    hτ_mono hτ_zero hτ_last hmesh hδ
  refine (hsum.sub hst).congr fun k ↦ ?_
  have hl1 : leftItoSum Yr Ar (τr k) = leftItoSum (fun s : ℝ≥0 ↦ Y s ω) (fun s ↦ A s ω) (τ k) := by
    simp only [leftItoSum_def, Yr, Ar, τr, Real.toNNReal_coe]
  have hl2 : leftItoSum Ar Yr (τr k) = leftItoSum (fun s : ℝ≥0 ↦ A s ω) (fun s ↦ Y s ω) (τ k) := by
    simp only [leftItoSum_def, Yr, Ar, τr, Real.toNNReal_coe]
  linarith

/-- **Pathwise Stieltjes integration by parts**: for two continuous paths `A · ω` and `B · ω` of
bounded variation on `Icc 0 t`, `stieltjesProcessIntegral A B t ω +
stieltjesProcessIntegral B A t ω` equals `A t ω * B t ω - A 0 ω * B 0 ω`. -/
theorem stieltjesProcessIntegral_add_stieltjesProcessIntegral {Ω : Type*}
    {A B : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t))
    (hB_cont : ContinuousOn (fun s ↦ B s ω) (Icc 0 t))
    (hB_bv : BoundedVariationOn (fun s ↦ B s ω) (Icc 0 t)) :
    stieltjesProcessIntegral A B t ω + stieltjesProcessIntegral B A t ω =
      A t ω * B t ω - A 0 ω * B 0 ω := by
  let gNN (m : ℕ) (i : Fin (2 ^ m + 1)) : ℝ≥0 :=
    ⟨uniformGrid (t : ℝ) m i, by
      rw [uniformGrid_apply]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) t.coe_nonneg) (by positivity)⟩
  have hg_mono (m : ℕ) : Monotone (gNN m) := fun _ _ hij ↦ monotone_uniformGrid t.coe_nonneg m hij
  have hg_zero (m : ℕ) : gNN m 0 = 0 := NNReal.eq (uniformGrid_zero_index (t : ℝ) m)
  have hg_last (m : ℕ) : gNN m (Fin.last (2 ^ m)) = t := NNReal.eq (uniformGrid_last (t : ℝ) m)
  have hg_mesh (m : ℕ) (i : Fin (2 ^ m)) :
      (gNN m i.succ : ℝ) - gNN m i.castSucc ≤ (t : ℝ) * (1 / 2 : ℝ) ^ m := by
    change uniformGrid (t : ℝ) m i.succ - uniformGrid (t : ℝ) m i.castSucc ≤ _
    rw [uniformGrid_succ_sub_castSucc, one_div_pow]; exact le_of_eq (by ring)
  have hδ : Tendsto (fun m : ℕ ↦ (t : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (t : ℝ)
  have hBB_zero : Tendsto
      (fun m ↦ covariationSum (fun s : ℝ≥0 ↦ B s ω) (fun s ↦ B s ω) (gNN m)) atTop (𝓝 0) := by
    let Br (r : ℝ) : ℝ := B r.toNNReal ω
    have hBr_cont : ContinuousOn Br (Icc 0 (t : ℝ)) :=
      hB_cont.comp continuous_real_toNNReal.continuousOn
        fun _ hr ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
    have hBr_bv : BoundedVariationOn Br (Icc 0 (t : ℝ)) :=
      (boundedVariationOn_comp_toNNReal_iff (fun s ↦ B s ω) 0 t).mpr hB_bv
    refine (tendsto_covariationSum_self_of_boundedVariationOn hBr_cont hBr_bv
      (monotone_uniformGrid t.coe_nonneg) (uniformGrid_zero_index (t : ℝ))
      (uniformGrid_last (t : ℝ)) hg_mesh hδ).congr fun m ↦ ?_
    simp only [covariationSum_def, Br]
    refine sum_congr rfl fun i _ ↦ ?_
    have h1 : (uniformGrid (t : ℝ) m i.succ).toNNReal = gNN m i.succ :=
      @Real.toNNReal_coe (gNN m i.succ)
    have h2 : (uniformGrid (t : ℝ) m i.castSucc).toNNReal = gNN m i.castSucc :=
      @Real.toNNReal_coe (gNN m i.castSucc)
    rw [h1, h2]
  have hAB := tendsto_leftItoSum_stieltjesProcessIntegral hA_cont hB_cont hB_bv
    hg_mono hg_zero hg_last hg_mesh hδ
  have hAB_ibp := tendsto_leftItoSum_of_boundedVariationOn_left (Y := B) (A := A)
    hB_cont hA_cont hA_bv hg_mono hg_zero hg_last hg_mesh hδ
    ⟨1, (hBB_zero.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le⟩
  linarith [tendsto_nhds_unique hAB hAB_ibp]

/-- Self-integration of a continuous bounded-variation path `A · ω` on `Icc 0 t`:
`stieltjesProcessIntegral A A t ω = ((A t ω) ^ 2 - (A 0 ω) ^ 2) / 2`. -/
theorem stieltjesProcessIntegral_self {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    stieltjesProcessIntegral A A t ω = ((A t ω) ^ 2 - (A 0 ω) ^ 2) / 2 := by
  linarith [stieltjesProcessIntegral_add_stieltjesProcessIntegral hA_cont hA_bv hA_cont hA_bv,
    sq (A t ω), sq (A 0 ω)]

/-- Time continuity of `t ↦ stieltjesProcessIntegral Y A t ω` when `Y · ω` and `A · ω` are
continuous on `ℝ≥0` and `A · ω` has locally bounded variation on `univ`. -/
theorem continuous_stieltjesProcessIntegral {Ω : Type*} {Y A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hY : Continuous (fun s ↦ Y s ω)) (hA_cont : Continuous (fun s ↦ A s ω))
    (hA_bv : LocallyBoundedVariationOn (fun s ↦ A s ω) univ) :
    Continuous (fun t ↦ stieltjesProcessIntegral Y A t ω) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let T : ℝ≥0 := t₀ + 1
  have hnb : Icc 0 T ∈ 𝓝 t₀ :=
    Filter.mem_of_superset (Iio_mem_nhds (lt_add_one t₀)) fun s hs ↦ ⟨zero_le, hs.le⟩
  have hbv_T : BoundedVariationOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (T : ℝ)) :=
    (boundedVariationOn_comp_toNNReal_iff (fun s ↦ A s ω) 0 T).mpr
      (by simpa only [Set.univ_inter] using hA_bv 0 T (mem_univ _) (mem_univ _))
  have hAr_cont : Continuous (fun r : ℝ ↦ A r.toNNReal ω) := hA_cont.comp continuous_real_toNNReal
  let Ar_ext : ℝ → ℝ := Set.IccExtend T.coe_nonneg ((fun r : ℝ ↦ A r.toNNReal ω) ∘ Subtype.val)
  have hAr_ext_cont : Continuous Ar_ext :=
    hAr_cont.comp (continuous_subtypeVal.comp (continuous_projIcc (h := T.coe_nonneg)))
  have hAr_ext_bv : BoundedVariationOn Ar_ext univ :=
    (boundedVariationOn_IccExtend_iff T.coe_nonneg).mpr hbv_T
  have hint_T : hAr_ext_bv.vectorMeasure.IntegrableOn (fun r : ℝ ↦ Y r.toNNReal ω)
      (Ioc 0 (T : ℝ)) :=
    (VectorMeasure.integrable_indicator_iff measurableSet_Ioc).mp
      ((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
        (((hY.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc
          (μ := hAr_ext_bv.vectorMeasure.variation)).mono_set Ioc_subset_Icc_self))
  have hc_nn : ContinuousOn (fun s : ℝ≥0 ↦ ∫ᵛ r in Ioc 0 (s : ℝ), Y r.toNNReal ω
      ∂[ContinuousLinearMap.mul ℝ ℝ; hAr_ext_bv.vectorMeasure]) (Icc 0 T) :=
    (hAr_ext_bv.continuousOn_Icc_primitive_Ioc_vectorMeasure
      (fun _ _ ↦ hAr_ext_cont.continuousAt) hint_T (ContinuousLinearMap.mul ℝ ℝ)).comp
      NNReal.continuous_coe.continuousOn fun s hs ↦ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
  refine ((hc_nn t₀ ⟨zero_le, le_self_add⟩).continuousAt hnb).congr_of_eventuallyEq ?_
  filter_upwards [hnb] with s hs
  have hbv_s := hbv_T.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs.2))
  change stieltjesProcessIntegral Y A s ω = ∫ᵛ r in Ioc 0 (s : ℝ), Y r.toNNReal ω
    ∂[ContinuousLinearMap.mul ℝ ℝ; hAr_ext_bv.vectorMeasure]
  rw [stieltjesProcessIntegral_def, dite_eq_left hbv_s]
  refine congrArg (fun ν : VectorMeasure ℝ ℝ ↦ ∫ᵛ r, Y r.toNNReal ω
    ∂[ContinuousLinearMap.mul ℝ ℝ; ν]) ?_
  rw [hbv_s.vectorMeasureIcc_restrict s.coe_nonneg,
    ← hbv_T.vectorMeasureIcc_restrict_Ioc T.coe_nonneg (fun _ _ ↦ hAr_cont.continuousWithinAt)
      ⟨le_rfl, T.coe_nonneg⟩ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ s.coe_nonneg,
    hbv_T.vectorMeasureIcc_def T.coe_nonneg,
    VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hs.2))]

private lemma boundedVariationOn_integral_Ioc_nnvolume {g : ℝ≥0 → ℝ} (t : ℝ≥0)
    (hg : Integrable g nnvolume) :
    BoundedVariationOn (fun u : ℝ≥0 ↦ ∫ s in Ioc 0 u, g s ∂nnvolume) (Icc 0 t) := by
  have hmono_bv {f : ℝ≥0 → ℝ} (hf : Integrable f nnvolume) (hnn : ∀ s, 0 ≤ f s) :
      BoundedVariationOn (fun u : ℝ≥0 ↦ ∫ s in Ioc 0 u, f s ∂nnvolume) (Icc 0 t) := by
    have hm : MonotoneOn (fun u : ℝ≥0 ↦ ∫ s in Ioc 0 u, f s ∂nnvolume) (Icc 0 t) :=
      fun u₁ _ u₂ _ hu ↦ setIntegral_mono_set hf.integrableOn (.of_forall hnn)
        (Eventually.of_forall (Ioc_subset_Ioc_right hu))
    refine hm.boundedVariationOn (C := ∫ s in Ioc 0 t, f s ∂nnvolume) fun u hu ↦ ?_
    rw [abs_of_nonneg (integral_nonneg hnn)]
    exact hm hu ⟨zero_le, le_rfl⟩ hu.2
  have hg1 : Integrable (fun s ↦ ‖g s‖ + g s) nnvolume := hg.norm.add hg
  have hbv := (hmono_bv hg1 fun s ↦ by rw [Real.norm_eq_abs]; linarith [neg_abs_le (g s)]).sub
    (hmono_bv hg.norm fun s ↦ norm_nonneg (g s))
  refine hbv.congr fun u _ ↦ ?_
  dsimp only [Pi.sub_apply]
  rw [← integral_sub hg1.integrableOn hg.norm.integrableOn]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp

/-- **Evaluation of `stieltjesProcessIntegral` for Lebesgue-density drifts**: when `b · ω` is
integrable on `Ioc 0 t` with respect to `TauCeti.nnvolume` and
`A u ω = ∫ s in Ioc 0 u, b s ω ∂nnvolume` for all `u ∈ Icc 0 t`, the pathwise Stieltjes integral
`stieltjesProcessIntegral Y A t ω` equals `∫ s in Ioc 0 t, Y s ω * b s ω ∂nnvolume`. -/
theorem stieltjesProcessIntegral_eq_integral_mul {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ)
    {A b : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hb : IntegrableOn (fun s ↦ b s ω) (Ioc 0 t) nnvolume)
    (hA : ∀ u ∈ Icc 0 t, A u ω = ∫ s in Ioc 0 u, b s ω ∂nnvolume) :
    stieltjesProcessIntegral Y A t ω = ∫ s in Ioc 0 t, Y s ω * b s ω ∂nnvolume := by
  let g : ℝ≥0 → ℝ := (Ioc 0 t).indicator (b · ω)
  have hg : Integrable g nnvolume := (integrable_indicator_iff measurableSet_Ioc).mpr hb
  let A₀ : ℝ≥0 → Ω → ℝ := fun u ω' ↦ ∫ s in Ioc 0 u, (Ioc 0 t).indicator (b · ω') s ∂nnvolume
  have hA_eq : EqOn (fun s ↦ A s ω) (fun s ↦ A₀ s ω) (Icc 0 t) := fun u hu ↦
    (hA u hu).trans (setIntegral_congr_fun measurableSet_Ioc fun s (hs : s ∈ Ioc 0 u) ↦
      (indicator_of_mem (⟨hs.1, hs.2.trans hu.2⟩ : s ∈ Ioc 0 t) (fun x ↦ b x ω)).symm)
  rw [stieltjesProcessIntegral_congr_on_Icc (fun _ _ ↦ rfl) hA_eq]
  have hbv_r : BoundedVariationOn (fun r : ℝ ↦ A₀ r.toNNReal ω) (Icc 0 (t : ℝ)) :=
    (boundedVariationOn_comp_toNNReal_iff (fun u ↦ A₀ u ω) 0 t).mpr
      (boundedVariationOn_integral_Ioc_nnvolume t hg)
  have hA₀_cont : Continuous (fun r : ℝ ↦ A₀ r.toNNReal ω) :=
    (continuous_integral_Ioc_of_forall_integrable fun _ ↦ hg.integrableOn).comp
      continuous_real_toNNReal
  let g_real : ℝ → ℝ := (Ioc 0 (t : ℝ)).indicator (fun r ↦ b r.toNNReal ω)
  have hg_real : Integrable g_real volume := by
    rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      ← TauCeti.Probability.map_coe_timeMeasure t, TauCeti.Probability.timeMeasure_def,
      ← nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
    exact hb.integrable.congr (.of_forall fun s ↦ by simp)
  have hrest := restrict_withDensityᵥ_indicator measurableSet_Ioc hg_real
  have hvm_eq : volume.withDensityᵥ g_real = hbv_r.vectorMeasureIcc t.coe_nonneg := by
    rw [hbv_r.eq_vectorMeasureIcc_iff t.coe_nonneg (fun _ _ ↦ hA₀_cont.continuousWithinAt)]
    refine ⟨hrest, fun x hx ↦ ?_⟩
    rw [withDensityᵥ_apply hg_real measurableSet_Ioc,
      show A₀ (0 : ℝ).toNNReal ω = 0 by simp [A₀], sub_zero,
      show ∫ r in Ioc 0 x, g_real r ∂volume =
          ∫ r in Ioc (0 : ℝ) (x.toNNReal : ℝ), b r.toNNReal ω ∂volume by
        rw [Real.coe_toNNReal x hx.1]
        exact setIntegral_congr_fun measurableSet_Ioc fun r (hr : r ∈ Ioc 0 x) ↦
          indicator_of_mem (⟨hr.1, hr.2.trans hx.2⟩ : r ∈ Ioc 0 (t : ℝ)) _,
      ← TauCeti.Probability.map_coe_timeMeasure x.toNNReal, TauCeti.Probability.timeMeasure_def,
      ← nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
    simp only [Real.toNNReal_coe, A₀]
    exact setIntegral_congr_fun measurableSet_Ioc fun s (hs : s ∈ Ioc 0 x.toNNReal) ↦
      (indicator_of_mem (⟨hs.1, hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hx.2)⟩ : s ∈ Ioc 0 t)
        (fun y ↦ b y ω)).symm
  rw [stieltjesProcessIntegral_def, dite_eq_left hbv_r]
  change ∫ᵛ r, Y r.toNNReal ω ∂[ContinuousLinearMap.mul ℝ ℝ;
      (hbv_r.vectorMeasureIcc t.coe_nonneg).restrict (Ioc 0 (t : ℝ))] = _
  rw [← hvm_eq, hrest, VectorMeasure.integral_mul_withDensityᵥ hg_real,
    show (fun r : ℝ ↦ Y r.toNNReal ω * g_real r) =
      (Ioc 0 (t : ℝ)).indicator (fun r ↦ Y r.toNNReal ω * b r.toNNReal ω) by
      ext r; dsimp [g_real]; by_cases hr : r ∈ Ioc 0 (t : ℝ) <;> simp [hr],
    integral_indicator measurableSet_Ioc, ← TauCeti.Probability.map_coe_timeMeasure t,
    TauCeti.Probability.timeMeasure_def, ← nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

end StieltjesProcessIntegral

end ProbabilityTheory

/-! ### Filtration adaptation and predictability of pathwise Stieltjes process integrals -/

namespace MeasureTheory.StronglyAdapted

section FiltrationAdaptation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Y A : ℝ≥0 → Ω → ℝ}

/-- If `Y` and `A` are `ℱ`-strongly adapted real processes with continuous sample paths, then
`ProbabilityTheory.stieltjesProcessIntegral Y A` is `ℱ`-strongly adapted on the raw filtration `ℱ`
without right-continuity or null-completion hypotheses. -/
theorem stieltjesProcessIntegral (hY : StronglyAdapted ℱ Y) (hA : StronglyAdapted ℱ A)
    (hY_cont : ∀ ω, Continuous (fun s ↦ Y s ω)) (hA_cont : ∀ ω, Continuous (fun s ↦ A s ω)) :
    StronglyAdapted ℱ (ProbabilityTheory.stieltjesProcessIntegral Y A) := by
  intro t
  let E : Set Ω := {ω | BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)}
  have hm_var : Measurable[ℱ t] (fun ω ↦ eVariationOn (fun s ↦ A s ω) (Icc 0 t)) := by
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.eVariationOn_Icc
      (fun s hs ↦ ((hA s).mono (ℱ.mono hs.2)).measurable)
      (fun ω ↦ (hA_cont ω).continuousOn)
  have hE_meas : MeasurableSet[ℱ t] E := hm_var (measurableSet_singleton ⊤).compl
  let g (k i : ℕ) : ℝ≥0 := ((min i (2 ^ k) : ℕ) * (t : ℝ) / 2 ^ k).toNNReal
  have hg_le (k i : ℕ) : g k i ≤ t := by
    dsimp only [g]
    rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by positivity)]
    simpa only [mul_comm (t : ℝ)] using mul_le_mul_of_nonneg_right
      (by exact_mod_cast min_le_right i (2 ^ k) : ((min i (2 ^ k) : ℕ) : ℝ) ≤ 2 ^ k) t.coe_nonneg
  have hterm_sm (k i : ℕ) : StronglyMeasurable[ℱ t]
      (fun ω ↦ Y (g k i) ω * (A (g k (i + 1)) ω - A (g k i) ω)) :=
    ((hY (g k i)).mono (ℱ.mono (hg_le k i))).mul
      (((hA (g k (i + 1))).mono (ℱ.mono (hg_le k (i + 1)))).sub
        ((hA (g k i)).mono (ℱ.mono (hg_le k i))))
  have hsum_sm (k n : ℕ) : StronglyMeasurable[ℱ t]
      (fun ω ↦ ∑ i ∈ Finset.range n, Y (g k i) ω * (A (g k (i + 1)) ω - A (g k i) ω)) := by
    let : MeasurableSpace Ω := ℱ t
    exact Finset.stronglyMeasurable_fun_sum (Finset.range n) fun i _ ↦ hterm_sm k i
  let S (k : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range (2 ^ k),
    Y (g k i) ω * (A (g k (i + 1)) ω - A (g k i) ω)
  refine stronglyMeasurable_of_tendsto atTop
    (fun k ↦ (hsum_sm k (2 ^ k)).indicator hE_meas) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ E
  · simpa only [indicator_of_mem hω, S, g] using
      ProbabilityTheory.tendsto_dyadic_stieltjesProcessIntegral (hY_cont ω).continuousOn
        (hA_cont ω).continuousOn hω
  · simp only [indicator_of_notMem hω,
      ProbabilityTheory.stieltjesProcessIntegral_of_not_boundedVariationOn Y hω]
    exact tendsto_const_nhds

/-- If `Y` and `A` are `ℱ`-strongly adapted real processes with continuous sample paths and every
path of `A` has locally bounded variation on `univ`, then
`ProbabilityTheory.stieltjesProcessIntegral Y A` is strongly predictable on the raw filtration
`ℱ`. -/
theorem isStronglyPredictable_stieltjesProcessIntegral
    (hY : StronglyAdapted ℱ Y) (hA : StronglyAdapted ℱ A)
    (hY_cont : ∀ ω, Continuous (fun s ↦ Y s ω)) (hA_cont : ∀ ω, Continuous (fun s ↦ A s ω))
    (hA_bv : ∀ ω, LocallyBoundedVariationOn (fun s ↦ A s ω) univ) :
    IsStronglyPredictable ℱ (ProbabilityTheory.stieltjesProcessIntegral Y A) :=
  (hY.stieltjesProcessIntegral hA hY_cont hA_cont).isStronglyPredictable_of_continuous fun ω ↦
    ProbabilityTheory.continuous_stieltjesProcessIntegral (hY_cont ω) (hA_cont ω) (hA_bv ω)

end FiltrationAdaptation

end MeasureTheory.StronglyAdapted

/-! ### Domain-authentic nontriviality witnesses -/

namespace ProbabilityTheory

section Witnesses

/-- **Positive witness on a `[Nontrivial]` sample space**: there exist a nontrivial measurable
space `Ω`, a filtration `ℱ` on `Ω`, and non-constant continuous `ℱ`-strongly adapted processes
`Y, A : ℝ≥0 → Ω → ℝ` with locally bounded-variation paths `A · ω` such that
`stieltjesProcessIntegral Y A 1 ω ≠ 0` for every `ω : Ω`. -/
theorem exists_nontrivial_stieltjesProcessIntegral_ne_zero :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (Y A : ℝ≥0 → Ω → ℝ),
      StronglyAdapted ℱ Y ∧ StronglyAdapted ℱ A ∧
      (∀ ω, Continuous (fun s ↦ Y s ω)) ∧
      (∀ ω, Continuous (fun s ↦ A s ω)) ∧
      (∀ ω, LocallyBoundedVariationOn (fun s ↦ A s ω) univ) ∧
      (∀ ω, Y 0 ω ≠ Y 1 ω) ∧ (∀ ω, A 0 ω ≠ A 1 ω) ∧
      (∀ ω, stieltjesProcessIntegral Y A 1 ω ≠ 0) := by
  let Y : ℝ≥0 → ℝ → ℝ := fun s _ ↦ (s : ℝ)
  let A : ℝ≥0 → ℝ → ℝ := fun s ω ↦ (1 + ω ^ 2) * (s : ℝ)
  let mR : MeasurableSpace ℝ := inferInstance
  let ℱ : Filtration ℝ≥0 mR := ⟨fun _ ↦ mR, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hY_sa : StronglyAdapted ℱ Y := fun _ ↦ stronglyMeasurable_const
  have hA_sa : StronglyAdapted ℱ A := fun _ ↦
    ((continuous_const.add (continuous_pow 2)).mul continuous_const).stronglyMeasurable
  have hY_cont (ω : ℝ) : Continuous (fun s ↦ Y s ω) := NNReal.continuous_coe
  have hA_cont (ω : ℝ) : Continuous (fun s ↦ A s ω) :=
    continuous_const.mul NNReal.continuous_coe
  have hY_bv_Icc (a b : ℝ≥0) : BoundedVariationOn (fun s : ℝ≥0 ↦ (s : ℝ)) (Icc a b) := by
    have hm : MonotoneOn (fun s : ℝ≥0 ↦ (s : ℝ)) (Icc a b) :=
      fun _ _ _ _ hle ↦ NNReal.coe_le_coe.mpr hle
    exact hm.boundedVariationOn (C := (b : ℝ)) fun s hs ↦ by
      rw [abs_of_nonneg s.coe_nonneg]; exact NNReal.coe_le_coe.mpr hs.2
  have hA_bv (ω : ℝ) : LocallyBoundedVariationOn (fun s ↦ A s ω) univ := fun a b _ _ ↦ by
    rw [Set.univ_inter]
    exact ((monotoneOn_const (c := 1 + ω ^ 2)).boundedVariationOn (C := |1 + ω ^ 2|)
      fun _ _ ↦ le_rfl).fun_mul (hY_bv_Icc a b)
  refine ⟨ℝ, inferInstance, mR, ℱ, Y, A, hY_sa, hA_sa, hY_cont, hA_cont, hA_bv,
    fun _ ↦ by simp [Y], fun ω ↦ ?_, fun ω ↦ ?_⟩
  · simp only [A, NNReal.coe_zero, mul_zero, NNReal.coe_one, mul_one]
    linarith [sq_nonneg ω]
  · have heval : stieltjesProcessIntegral Y A 1 ω = (1 + ω ^ 2) / 2 := by
      have hcongr : stieltjesProcessIntegral Y A 1 ω =
          stieltjesProcessIntegral Y (fun s ω' ↦ (1 + ω ^ 2) * Y s ω') 1 ω :=
        stieltjesProcessIntegral_congr_on_Icc (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [hcongr, stieltjesProcessIntegral_const_mul_right (1 + ω ^ 2) (hY_cont ω).continuousOn
        (hY_cont ω).continuousOn (hY_bv_Icc 0 1),
        stieltjesProcessIntegral_self (hY_cont ω).continuousOn (hY_bv_Icc 0 1)]
      simp [Y, div_eq_mul_inv]
    rw [heval]
    positivity

/-- **Nonlinear bounded-variation positive and negative quadratic-variation witness**: the smooth
nonlinear trajectory `t ↦ t ^ 2` on `[0, 1]` has zero pathwise quadratic variation
`StieltjesFunction.const ℝ 0` along `uniformGrid 1` while NOT having linear clock
`StieltjesFunction.id`. -/
theorem hasPathwiseQuadVarAlong_sq_const_zero_and_not_id :
    HasPathwiseQuadVarAlong (fun t : ℝ ↦ t ^ 2) (StieltjesFunction.const ℝ 0) 0 1 atTop
      (uniformGrid 1) ∧
      ¬ HasPathwiseQuadVarAlong (fun t : ℝ ↦ t ^ 2) StieltjesFunction.id 0 1 atTop
        (uniformGrid 1) := by
  have hbv : BoundedVariationOn (fun t : ℝ ↦ t ^ 2) (Icc 0 1) := by
    have hm : MonotoneOn (fun t : ℝ ↦ t ^ 2) (Icc 0 1) :=
      fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx.1 hxy 2
    refine hm.boundedVariationOn (C := 1) fun x hx ↦ ?_
    rw [abs_of_nonneg (sq_nonneg x)]
    nlinarith [hx.1, hx.2]
  have hzero : HasPathwiseQuadVarAlong (fun t : ℝ ↦ t ^ 2) (StieltjesFunction.const ℝ 0) 0 1
      atTop (uniformGrid 1) :=
    hasPathwiseQuadVarAlong_const_zero_of_boundedVariationOn (continuous_pow 2).continuousOn hbv
      (monotone_uniformGrid zero_le_one) (uniformGrid_zero_index 1) (uniformGrid_last 1)
      (fun m i ↦ (uniformGrid_succ_sub_castSucc 1 m i).trans_le (one_div_pow (2 : ℝ) m).symm.le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  refine ⟨hzero, fun hid ↦ ?_⟩
  have h1 := hid.tendsto_covariationSum_self zero_le_one
  have h0 := hzero.tendsto_covariationSum_self zero_le_one
  simp only [StieltjesFunction.id_apply, id_eq, sub_zero, StieltjesFunction.const_apply,
    sub_self] at h1 h0
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- **Negative bounded-variation witness**: there exists a continuous trajectory `X : ℝ → ℝ` on
`[0, 1]` having unit pathwise quadratic variation `StieltjesFunction.id` along `uniformGrid 1`
which does NOT have bounded variation on `Icc 0 1`. -/
theorem exists_continuousOn_hasPathwiseQuadVarAlong_not_boundedVariationOn :
    ∃ X : ℝ → ℝ, ContinuousOn X (Icc 0 1) ∧
      HasPathwiseQuadVarAlong X StieltjesFunction.id 0 1 atTop (uniformGrid 1) ∧
      ¬ BoundedVariationOn X (Icc 0 1) := by
  obtain ⟨X, hX⟩ := exists_hasPathwiseQuadVarAlong_id_uniformGrid_one
  have hX_cont := (hasPathwiseQuadVarAlong_iff.mp hX).1
  refine ⟨X, hX_cont, hX, fun hbv ↦ ?_⟩
  have hzero := hasPathwiseQuadVarAlong_const_zero_of_boundedVariationOn hX_cont hbv
    (monotone_uniformGrid zero_le_one) (uniformGrid_zero_index 1) (uniformGrid_last 1)
    (fun m i ↦ (uniformGrid_succ_sub_castSucc 1 m i).trans_le (one_div_pow (2 : ℝ) m).symm.le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h1 := hX.tendsto_covariationSum_self zero_le_one
  have h0 := hzero.tendsto_covariationSum_self zero_le_one
  simp only [StieltjesFunction.id_apply, id_eq, sub_zero, StieltjesFunction.const_apply,
    sub_self] at h1 h0
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end Witnesses

end ProbabilityTheory

end
