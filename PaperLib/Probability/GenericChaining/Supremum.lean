/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Bases
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Talagrand's Generic Chaining Supremum Inequality

Proves Talagrand's generic chaining upper bound (Talagrand 2014, Theorem 2.2.18) for processes
with sub-Gaussian increment tails on an arbitrary set `T : Set X` and distance function
`d : X → X → ℝ`:

1. **Division-free sub-Gaussian increment tails (`HasSubgaussianTailOn`)**: avoids `0 / 0` when
   `d x y = 0`, forces `V x =ᵐ[μ] V y` when `d x y ≤ 0`, proves exact equivalence with the
   division forms, converts `α`-scaled tails, and bridges `HasSubgaussianMGF`, independent
   bounded centered sums, `TauCeti.Probability.rademacherMeasure`, and discrete cubes `ι → Bool`.
2. **Layer-cake tail integration**: turns sub-Gaussian tails above `u₀ > 0` into `lintegral`,
   `Integrable`, and Bochner `integral` bounds via `integral_exp_mul_Ioi`.
3. **Finite-set generic chaining**: uses nestedness of `IsAdmissiblePartitionSeq` (at most
   `2 ^ (2 ^ (h + 1))` increment pairs at scale `h`) and cell stabilization (zero `K`-dependence,
   no quasimetric axioms needed). Yields constant `6 * (1 + √(log (max pref 2)))` in general, and
   `6` (pairwise `12`) for `pref = 2`.
4. **Monotone exhaustion & separable sets**: lifts via `lintegral_iSup'` to countable exhaustions
   and separable subsets (`[TopologicalSpace.SeparableSpace T]`, automatic under
   `[SecondCountableTopology X]`) with a.e. continuous paths.
5. **Non-vacuity & non-tautology witnesses**: concrete positive and negative witnesses on
   `Fin 2 → Bool`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Sub-Gaussian Increment Tails and Bridges -/

section SubgaussianTail

variable {Ω X : Type*} [MeasurableSpace Ω]

/-- Division-free sub-Gaussian increment tail condition on `T : Set X` with prefactor `pref`:
`μ.real {ω | u * d x y < |V x ω - V y ω|} ≤ pref * exp (-u² / 2)` for all `x, y ∈ T` and
`u > 0`. When `d x y ≤ 0`, letting `u → ∞` forces `V x =ᵐ[μ] V y` automatically. -/
def HasSubgaussianTailOn (μ : Measure Ω) (V : X → Ω → ℝ) (T : Set X)
    (d : X → X → ℝ) (pref : ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ u : ℝ, 0 < u →
    μ.real {ω | u * d x y < |V x ω - V y ω|} ≤ pref * Real.exp (-u ^ 2 / 2)

/-- Definitional expansion of `HasSubgaussianTailOn`. -/
lemma hasSubgaussianTailOn_def (μ : Measure Ω) (V : X → Ω → ℝ) (T : Set X)
    (d : X → X → ℝ) (pref : ℝ) :
    HasSubgaussianTailOn μ V T d pref =
      (∀ x ∈ T, ∀ y ∈ T, ∀ u : ℝ, 0 < u →
        μ.real {ω | u * d x y < |V x ω - V y ω|} ≤ pref * Real.exp (-u ^ 2 / 2)) := rfl

/-- Equivalence characterization of `HasSubgaussianTailOn`. -/
@[grind =] theorem hasSubgaussianTailOn_iff {μ : Measure Ω} {V : X → Ω → ℝ} {T : Set X}
    {d : X → X → ℝ} {pref : ℝ} :
    HasSubgaussianTailOn μ V T d pref ↔
      ∀ x ∈ T, ∀ y ∈ T, ∀ u : ℝ, 0 < u →
        μ.real {ω | u * d x y < |V x ω - V y ω|} ≤ pref * Real.exp (-u ^ 2 / 2) := Iff.rfl

/-- `HasSubgaussianTailOn` holds vacuously on the empty set. -/
@[simp] theorem hasSubgaussianTailOn_empty (μ : Measure Ω) (V : X → Ω → ℝ)
    (d : X → X → ℝ) (pref : ℝ) : HasSubgaussianTailOn μ V ∅ d pref :=
  fun _ hx ↦ False.elim hx

variable {μ : Measure Ω} {V : X → Ω → ℝ} {S T : Set X}
variable {d d₁ d₂ : X → X → ℝ} {pref pref' : ℝ}

/-- Restriction of `HasSubgaussianTailOn` to a subset `S ⊆ T`. -/
theorem HasSubgaussianTailOn.mono_set (h : HasSubgaussianTailOn μ V T d pref) (hST : S ⊆ T) :
    HasSubgaussianTailOn μ V S d pref := fun x hx y hy u hu ↦ h x (hST hx) y (hST hy) u hu

/-- Monotonicity of `HasSubgaussianTailOn` when enlarging `d₁ ≤ d₂` on `T`. -/
theorem HasSubgaussianTailOn.mono_dist [IsFiniteMeasure μ]
    (h : HasSubgaussianTailOn μ V T d₁ pref)
    (hd : ∀ x ∈ T, ∀ y ∈ T, d₁ x y ≤ d₂ x y) :
    HasSubgaussianTailOn μ V T d₂ pref :=
  fun x hx y hy u hu ↦ (measureReal_mono fun _ hω ↦
    (mul_le_mul_of_nonneg_left (hd x hx y hy) hu.le).trans_lt hω).trans (h x hx y hy u hu)

/-- Monotonicity of `HasSubgaussianTailOn` in the prefactor `pref ≤ pref'`. -/
theorem HasSubgaussianTailOn.mono_pref (h : HasSubgaussianTailOn μ V T d pref)
    (hpref : pref ≤ pref') : HasSubgaussianTailOn μ V T d pref' :=
  fun x hx y hy u hu ↦ (h x hx y hy u hu).trans
    (mul_le_mul_of_nonneg_right hpref (Real.exp_nonneg _))

/-- On a finite measure space, `d x y ≤ 0` forces `V x =ᵐ[μ] V y`. -/
theorem HasSubgaussianTailOn.ae_eq_of_dist_le_zero [IsFiniteMeasure μ]
    (h : HasSubgaussianTailOn μ V T d pref) {x y : X} (hx : x ∈ T) (hy : y ∈ T)
    (hd : d x y ≤ 0) : V x =ᵐ[μ] V y := by
  have hle : ∀ u : ℝ, 0 < u →
      μ.real {ω | V x ω ≠ V y ω} ≤ pref * Real.exp (-u ^ 2 / 2) := fun u hu ↦
    (measureReal_mono fun ω hω ↦ (mul_nonpos_of_nonneg_of_nonpos hu.le hd).trans_lt
      (abs_pos.mpr (sub_ne_zero.mpr hω))).trans (h x hx y hy u hu)
  have harg : Tendsto (fun u : ℝ ↦ -u ^ 2 / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
      two_pos)).congr fun u ↦ by dsimp; ring
  have hzero : μ.real {ω | V x ω ≠ V y ω} = 0 := le_antisymm
    (ge_of_tendsto (by simpa using (Real.tendsto_exp_atBot.comp harg).const_mul pref)
      (eventually_atTop.mpr ⟨1, fun u hu ↦ hle u (by linarith)⟩)) measureReal_nonneg
  exact measure_mono_null (fun _ hω ↦ hω)
    (((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top _ _))

/-- Non-strict tail bound (`≤ |V x ω - V y ω|`) when `0 < d x y`, by taking a left limit. -/
theorem HasSubgaussianTailOn.measureReal_ge_le [IsFiniteMeasure μ]
    (h : HasSubgaussianTailOn μ V T d pref) {x y : X} (hx : x ∈ T) (hy : y ∈ T)
    (hd : 0 < d x y) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | u * d x y ≤ |V x ω - V y ω|} ≤ pref * Real.exp (-u ^ 2 / 2) := by
  have hcont : Continuous (fun v : ℝ ↦ pref * Real.exp (-v ^ 2 / 2)) := by fun_prop
  have htend : Tendsto (fun v : ℝ ↦ pref * Real.exp (-v ^ 2 / 2)) (𝓝[<] u)
      (𝓝 (pref * Real.exp (-u ^ 2 / 2))) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hu] with v hv
  exact (measureReal_mono fun _ hω ↦
    (mul_lt_mul_of_pos_right hv.2 hd).trans_le hω).trans (h x hx y hy v hv.1)

private lemma measureReal_lt_zero_of_ae_eq {x y : X} {u : ℝ} (hpref : 0 ≤ pref)
    (hd0 : d x y = 0) (hae : V x =ᵐ[μ] V y) :
    μ.real {ω | u * d x y < |V x ω - V y ω|} ≤ pref * Real.exp (-u ^ 2 / 2) := by
  have hset : {ω | u * d x y < |V x ω - V y ω|} = {ω | V x ω ≠ V y ω} := by
    ext ω; simp [hd0, abs_pos, sub_ne_zero]
  rw [hset, measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
  exact mul_nonneg hpref (Real.exp_nonneg _)

/-- Exact equivalence with the classical division-form non-strict sub-Gaussian tail bound. -/
theorem hasSubgaussianTailOn_iff_div [IsFiniteMeasure μ] (hpref : 0 ≤ pref)
    (hd : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d x y) :
    HasSubgaussianTailOn μ V T d pref ↔
      ∀ x ∈ T, ∀ y ∈ T, (d x y = 0 → V x =ᵐ[μ] V y) ∧
        (0 < d x y → ∀ t : ℝ, 0 < t →
          μ.real {ω | t ≤ |V x ω - V y ω|} ≤
            pref * Real.exp (-t ^ 2 / (2 * d x y ^ 2))) := by
  refine ⟨fun h x hx y hy ↦ ⟨fun hd0 ↦ h.ae_eq_of_dist_le_zero hx hy hd0.le,
    fun hdpos t ht ↦ ?_⟩, fun h x hx y hy u hu ↦ ?_⟩
  · have hge := h.measureReal_ge_le hx hy hdpos (div_pos ht hdpos)
    rw [div_mul_cancel₀ _ hdpos.ne'] at hge
    exact hge.trans_eq (congrArg (pref * Real.exp ·) (by field_simp [hdpos.ne']))
  · rcases eq_or_lt_of_le (hd x hx y hy) with hd0 | hdpos
    · exact measureReal_lt_zero_of_ae_eq hpref hd0.symm ((h x hx y hy).1 hd0.symm)
    · have hle := (h x hx y hy).2 hdpos (u * d x y) (mul_pos hu hdpos)
      have hsub : {ω | u * d x y < |V x ω - V y ω|} ⊆ {ω | u * d x y ≤ |V x ω - V y ω|} :=
        fun ω (hω : u * d x y < |V x ω - V y ω|) ↦ hω.le
      exact (measureReal_mono hsub).trans
        (hle.trans_eq (congrArg (pref * Real.exp ·) (by field_simp [hdpos.ne'])))

/-- Exact equivalence with the classical division-form strict sub-Gaussian tail bound. -/
theorem hasSubgaussianTailOn_iff_div_lt [IsFiniteMeasure μ] (hpref : 0 ≤ pref)
    (hd : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d x y) :
    HasSubgaussianTailOn μ V T d pref ↔
      ∀ x ∈ T, ∀ y ∈ T, (d x y = 0 → V x =ᵐ[μ] V y) ∧
        (0 < d x y → ∀ t : ℝ, 0 < t →
          μ.real {ω | t < |V x ω - V y ω|} ≤ pref * Real.exp (-t ^ 2 / (2 * d x y ^ 2))) := by
  refine ⟨fun h x hx y hy ↦ ⟨fun hd0 ↦ h.ae_eq_of_dist_le_zero hx hy hd0.le,
    fun hdpos t ht ↦ ?_⟩, fun h x hx y hy u hu ↦ ?_⟩
  · have hlt := h x hx y hy (t / d x y) (div_pos ht hdpos)
    rw [div_mul_cancel₀ _ hdpos.ne'] at hlt
    exact hlt.trans_eq (congrArg (pref * Real.exp ·) (by field_simp [hdpos.ne']))
  · rcases eq_or_lt_of_le (hd x hx y hy) with hd0 | hdpos
    · exact measureReal_lt_zero_of_ae_eq hpref hd0.symm ((h x hx y hy).1 hd0.symm)
    · exact ((h x hx y hy).2 hdpos (u * d x y) (mul_pos hu hdpos)).trans_eq
        (congrArg (pref * Real.exp ·) (by field_simp [hdpos.ne']))

/-- Conversion from an `α`-scaled tail `P(|V_x - V_y| > t) ≤ pref * exp (-α t² / d(x, y)²)`
to canonical `HasSubgaussianTailOn` by scaling `d` by `1 / √(2 α)`. -/
theorem hasSubgaussianTailOn_of_exp_neg_alpha_div [IsFiniteMeasure μ] {α : ℝ} (hα : 0 < α)
    (hpref : 0 ≤ pref) (hd : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d x y)
    (h : ∀ x ∈ T, ∀ y ∈ T, (d x y = 0 → V x =ᵐ[μ] V y) ∧
      (0 < d x y → ∀ t : ℝ, 0 < t →
        μ.real {ω | t < |V x ω - V y ω|} ≤ pref * Real.exp (-α * t ^ 2 / d x y ^ 2))) :
    HasSubgaussianTailOn μ V T (fun x y ↦ d x y / Real.sqrt (2 * α)) pref := by
  have hsr : 0 < Real.sqrt (2 * α) := Real.sqrt_pos.mpr (by positivity)
  rw [hasSubgaussianTailOn_iff_div_lt hpref fun x hx y hy ↦ div_nonneg (hd x hx y hy) hsr.le]
  intro x hx y hy
  refine ⟨fun h0 ↦ (h x hx y hy).1 ((div_eq_zero_iff.mp h0).resolve_right hsr.ne'),
    fun hdpos t ht ↦ ?_⟩
  have hd0 : 0 < d x y := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hdpos (div_nonpos_of_nonpos_of_nonneg hle hsr.le)
  exact ((h x hx y hy).2 hd0 t ht).trans_eq (congrArg (pref * Real.exp ·)
    (by rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hd0.ne', hα.ne']))

/-- Bridge from Mathlib's `HasSubgaussianMGF` with variance proxy `(d x y).toNNReal ^ 2`. -/
theorem hasSubgaussianTailOn_of_hasSubgaussianMGF [IsFiniteMeasure μ]
    (hd : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d x y) (hmgf : ∀ x ∈ T, ∀ y ∈ T,
      HasSubgaussianMGF (fun ω ↦ V x ω - V y ω) ((d x y).toNNReal ^ 2) μ) :
    HasSubgaussianTailOn μ V T d 2 := by
  rw [hasSubgaussianTailOn_iff_div (by norm_num) hd]
  intro x hx y hy; have hsub := hmgf x hx y hy
  refine ⟨fun hd0 ↦ ?_, fun hdpos t ht ↦ ?_⟩
  · have hzero : HasSubgaussianMGF (fun ω ↦ V x ω - V y ω) 0 μ := by simpa [hd0] using hsub
    filter_upwards [hzero.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
    exact sub_eq_zero.mp hω
  · have hcoe : (((d x y).toNNReal ^ 2 : ℝ≥0) : ℝ) = d x y ^ 2 := by
      simp [Real.coe_toNNReal _ hdpos.le]
    have h1 : μ.real {ω | t ≤ V x ω - V y ω} ≤ Real.exp (-t ^ 2 / (2 * d x y ^ 2)) := by
      simpa [hcoe] using hsub.measure_ge_le ht.le
    have h2 : μ.real {ω | t ≤ -(V x ω - V y ω)} ≤ Real.exp (-t ^ 2 / (2 * d x y ^ 2)) := by
      simpa [hcoe] using hsub.neg.measure_ge_le ht.le
    exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Bridge from independent centered random variables in `[-1, 1]`:
`V x ω = ∑ k, ε k ω * a k x` satisfies `HasSubgaussianTailOn` with Euclidean `ℓ²` metric
`d x y = √(∑ k, (a k x - a k y)²)` and prefactor `2`. -/
theorem hasSubgaussianTailOn_sum_of_iIndepFun_mem_Icc {ι : Type*} [Fintype ι]
    [IsProbabilityMeasure μ] {ε : ι → Ω → ℝ} (hindep : iIndepFun ε μ)
    (hmeas : ∀ k, AEMeasurable (ε k) μ)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, ε k ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ k, ∫ ω, ε k ω ∂μ = 0) (a : ι → X → ℝ) :
    HasSubgaussianTailOn μ (fun x ω ↦ ∑ k : ι, ε k ω * a k x) Set.univ
      (fun x y ↦ Real.sqrt (∑ k : ι, (a k x - a k y) ^ 2)) 2 := by
  refine hasSubgaussianTailOn_of_hasSubgaussianMGF (fun _ _ _ _ ↦ Real.sqrt_nonneg _) ?_
  intro x _ y _
  have hind : iIndepFun (fun k ω ↦ (a k x - a k y) * ε k ω) μ :=
    hindep.comp (fun k r ↦ (a k x - a k y) * r) fun _ ↦ measurable_const.mul measurable_id
  have hε : ∀ k : ι, HasSubgaussianMGF (ε k) 1 μ := fun k ↦ by
    convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas k) (hbdd k) (hmean k)
    ext; norm_num
  have hterm : ∀ k ∈ (Finset.univ : Finset ι),
      HasSubgaussianMGF (fun ω ↦ (a k x - a k y) * ε k ω)
        ((a k x - a k y) ^ 2).toNNReal μ := fun k _ ↦
    ⟨fun t ↦ by simpa [mul_assoc] using (hε k).integrable_exp_mul (t * (a k x - a k y)),
     fun t ↦ by
      have h2 := (hε k).mgf_le (t * (a k x - a k y))
      simp only [mgf, mul_assoc, NNReal.coe_one, one_mul] at h2
      simpa [mgf, Real.coe_toNNReal _ (sq_nonneg _), mul_pow, mul_comm (t ^ 2)] using h2⟩
  have hfun : (fun ω ↦ ∑ k : ι, ε k ω * a k x - ∑ k : ι, ε k ω * a k y) =
      fun ω ↦ ∑ k : ι, (a k x - a k y) * ε k ω := funext fun ω ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvar : (Real.sqrt (∑ k : ι, (a k x - a k y) ^ 2)).toNNReal ^ 2 =
      ∑ k : ι, ((a k x - a k y) ^ 2).toNNReal := by
    ext
    have hnn : 0 ≤ ∑ k : ι, (a k x - a k y) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hnn,
      Real.coe_toNNReal _ (sq_nonneg _)]
  rw [hfun, hvar]
  exact HasSubgaussianMGF.sum_of_iIndepFun hind hterm

/-- Bridge for the product `TauCeti.Probability.rademacherMeasure` space `ι → ℝ`. -/
theorem hasSubgaussianTailOn_pi_rademacherMeasure {ι : Type*} [Fintype ι] (a : ι → X → ℝ) :
    HasSubgaussianTailOn (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
      (fun x σ ↦ ∑ k : ι, σ k * a k x) Set.univ
      (fun x y ↦ Real.sqrt (∑ k : ι, (a k x - a k y) ^ 2)) 2 := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  have hmp : ∀ k : ι, MeasurePreserving (fun σ : ι → ℝ ↦ σ k) μ
      TauCeti.Probability.rademacherMeasure :=
    fun k ↦ measurePreserving_eval (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) k
  refine hasSubgaussianTailOn_sum_of_iIndepFun_mem_Icc (μ := μ)
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
    (fun k ↦ (measurable_pi_apply k).aemeasurable) (fun k ↦ ?_) (fun k ↦ ?_) a
  · exact (hmp k).quasiMeasurePreserving.ae (by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) Measure.map_id] with r hr
      rcases hr with rfl | rfl <;> norm_num)
  · have hm := integral_map (φ := fun σ : ι → ℝ ↦ σ k) (μ := μ)
      (measurable_pi_apply k).aemeasurable measurable_id.aestronglyMeasurable
    rw [(hmp k).map_eq] at hm
    exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure

private lemma isProbabilityMeasure_half_count_bool :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure Bool) :=
  ⟨by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma uniformBoolMeasure_eq_pi {ι : Type*} [Fintype ι] :
    ((2 ^ Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.count : Measure (ι → Bool)) =
      Measure.pi (fun _ : ι ↦ ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure Bool)) := by
  have := isProbabilityMeasure_half_count_bool
  symm; refine Measure.pi_eq fun s _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _)]
  have hcard : (Set.univ.pi s).ncard = ∏ i : ι, (s i).ncard := by
    classical
    simp only [Set.ncard_eq_toFinset_card']
    rw [show (Set.univ.pi s).toFinset = Fintype.piFinset (fun i ↦ (s i).toFinset) by ext f; simp,
      Fintype.card_piFinset]
  rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hcard, Nat.cast_prod]
  have hinv : ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card ι =
      (2 ^ Fintype.card ι : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_pow,
      ← ENNReal.coe_inv (by positivity : (2 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by positivity : (2 : ℝ≥0) ^ Fintype.card ι ≠ 0),
      ← ENNReal.coe_pow, inv_pow]
  rw [← hinv, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_apply_finite _ (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- Bridge for discrete uniform Rademacher signs `σ : ι → Bool` under normalized counting
measure `(2 ^ Fintype.card ι)⁻¹ • Measure.count`. -/
theorem hasSubgaussianTailOn_uniformBool_rademacher {ι : Type*} [Fintype ι]
    (a : ι → X → ℝ) :
    HasSubgaussianTailOn
      ((2 ^ Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.count : Measure (ι → Bool))
      (fun x σ ↦ ∑ k : ι, (if σ k then (1 : ℝ) else -1) * a k x) Set.univ
      (fun x y ↦ Real.sqrt (∑ k : ι, (a k x - a k y) ^ 2)) 2 := by
  let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure ν := isProbabilityMeasure_half_count_bool
  rw [uniformBoolMeasure_eq_pi]
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmp : ∀ k : ι, MeasurePreserving (fun σ : ι → Bool ↦ σ k)
      (Measure.pi fun _ : ι ↦ ν) ν :=
    fun k ↦ measurePreserving_eval (fun _ : ι ↦ ν) k
  refine hasSubgaussianTailOn_sum_of_iIndepFun_mem_Icc (μ := Measure.pi fun _ : ι ↦ ν)
    (iIndepFun_pi (X := fun _ ↦ sgn) fun _ ↦ (measurable_of_finite sgn).aemeasurable)
    (fun k ↦ (measurable_of_finite _).aemeasurable)
    (fun k ↦ ae_of_all _ fun σ ↦ by cases σ k <;> norm_num [sgn]) (fun k ↦ ?_) a
  have hm := integral_map (φ := fun σ : ι → Bool ↦ σ k) (μ := Measure.pi fun _ : ι ↦ ν)
    (measurable_pi_apply k).aemeasurable (measurable_of_finite sgn).aestronglyMeasurable
  rw [(hmp k).map_eq] at hm
  rw [← hm, integral_fintype Integrable.of_finite]
  simp [ν, sgn, Measure.real]

end SubgaussianTail

/-! ### 2. Layer-Cake Tail Integration -/

section TailIntegration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f : Ω → ℝ} {A c u₀ : ℝ}

/-- Elementary layer-cake upper bound converting a sub-Gaussian tail above `u₀ > 0` into a
`lintegral` upper bound. -/
theorem lintegral_le_of_subgaussian_tail (hf_nn : 0 ≤ᵐ[μ] f) (hf_meas : AEMeasurable f μ)
    (hA : 0 < A) (hc : 0 ≤ c) (hu₀ : 0 < u₀)
    (htail : ∀ u : ℝ, u₀ ≤ u →
      μ.real {ω | u * A < f ω} ≤ c * Real.exp (-u ^ 2 / 2)) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤
      ENNReal.ofReal (A * (u₀ + c * Real.exp (-u₀ ^ 2 / 2) / u₀)) := by
  rw [lintegral_eq_lintegral_meas_lt μ hf_nn hf_meas]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (u₀ * A) ∪ Ioi (u₀ * A) := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    refine ⟨fun ht ↦ if h : t ≤ u₀ * A then Or.inl ⟨ht, h⟩
      else Or.inr (lt_of_not_ge h), ?_⟩
    rintro (⟨ht, _⟩ | ht); · exact ht
    · exact lt_trans (mul_pos hu₀ hA) ht
  have hdisj : Disjoint (Ioc (0 : ℝ) (u₀ * A)) (Ioi (u₀ * A)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have h1 : ∫⁻ t in Ioc (0 : ℝ) (u₀ * A), μ {ω | t < f ω} ≤
      ENNReal.ofReal (u₀ * A) :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_eq
      (by rw [setLIntegral_one, Real.volume_Ioc, sub_zero])
  let g : ℝ → ℝ := fun t ↦ c * Real.exp (-u₀ ^ 2 / 2) *
    (Real.exp (u₀ ^ 2) * Real.exp (-(u₀ / A) * t))
  have hneg : -(u₀ / A) < 0 := neg_lt_zero.mpr (div_pos hu₀ hA)
  have htail_enn : ∀ t ∈ Ioi (u₀ * A), μ {ω | t < f ω} ≤ ENNReal.ofReal (g t) := by
    intro t ht; rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | t < f ω})]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1' := htail (t / A) ((le_div_iff₀ hA).mpr (le_of_lt ht))
    rw [div_mul_cancel₀ _ hA.ne'] at h1'
    have hlin : -(t / A) ^ 2 / 2 ≤ -u₀ ^ 2 / 2 + (u₀ ^ 2 + -(u₀ / A) * t) := by
      have : 0 ≤ (t / A - u₀) ^ 2 / 2 := by positivity
      have : -(u₀ / A) * t = -(u₀ * (t / A)) := by ring
      linarith
    rw [show g t = c * Real.exp (-u₀ ^ 2 / 2 + (u₀ ^ 2 + -(u₀ / A) * t)) by
      simp only [g, Real.exp_add]; ring]
    exact h1'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin) hc)
  have h2 : ∫⁻ t in Ioi (u₀ * A), μ {ω | t < f ω} ≤
      ENNReal.ofReal (A * (c * Real.exp (-u₀ ^ 2 / 2) / u₀)) := by
    have hg_int : IntegrableOn g (Ioi (u₀ * A)) :=
      ((integrableOn_exp_mul_Ioi hneg (u₀ * A)).const_mul _).const_mul _
    calc ∫⁻ t in Ioi (u₀ * A), μ {ω | t < f ω}
        ≤ ∫⁻ t in Ioi (u₀ * A), ENNReal.ofReal (g t) :=
          setLIntegral_mono' measurableSet_Ioi htail_enn
      _ = ENNReal.ofReal (∫ t in Ioi (u₀ * A), g t) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal (A * (c * Real.exp (-u₀ ^ 2 / 2) / u₀)) := by
          congr 1; simp only [g, integral_const_mul, integral_exp_mul_Ioi hneg (u₀ * A)]
          rw [show -(u₀ / A) * (u₀ * A) = -(u₀ ^ 2) by field_simp [hA.ne'], Real.exp_neg]
          field_simp [hA.ne', hu₀.ne', (Real.exp_pos (u₀ ^ 2)).ne']
  exact (add_le_add h1 h2).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)

/-- Integrability from a sub-Gaussian upper tail. -/
theorem integrable_of_subgaussian_tail (hf_nn : 0 ≤ᵐ[μ] f) (hf_meas : AEMeasurable f μ)
    (hA : 0 < A) (hc : 0 ≤ c) (hu₀ : 0 < u₀)
    (htail : ∀ u : ℝ, u₀ ≤ u →
      μ.real {ω | u * A < f ω} ≤ c * Real.exp (-u ^ 2 / 2)) : Integrable f μ :=
  ⟨hf_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal hf_nn]
    exact (lintegral_le_of_subgaussian_tail hf_nn hf_meas hA hc hu₀ htail).trans_lt
      ENNReal.ofReal_lt_top⟩

/-- Bochner expectation upper bound from a sub-Gaussian upper tail. -/
theorem integral_le_of_subgaussian_tail (hf_nn : 0 ≤ᵐ[μ] f) (hf_meas : AEMeasurable f μ)
    (hA : 0 < A) (hc : 0 ≤ c) (hu₀ : 0 < u₀)
    (htail : ∀ u : ℝ, u₀ ≤ u →
      μ.real {ω | u * A < f ω} ≤ c * Real.exp (-u ^ 2 / 2)) :
    ∫ ω, f ω ∂μ ≤ A * (u₀ + c * Real.exp (-u₀ ^ 2 / 2) / u₀) := by
  rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (lintegral_le_of_subgaussian_tail hf_nn hf_meas hA hc hu₀ htail)

end TailIntegration

/-! ### 3. Generic Chaining Supremum Bounds (Finite Index Sets) -/

section FiniteChaining

variable {Ω X : Type*} [MeasurableSpace Ω]

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

private lemma nat_add_one_le_two_pow (h : ℕ) : h + 1 ≤ 2 ^ h := by
  induction h with
  | zero => decide
  | succ h ih => have := @Nat.one_le_two_pow h; rw [pow_succ]; omega

private lemma sum_admissible_exp_le (H : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∑ h ∈ Finset.range H, ((admissibleCard (h + 1) : ℕ) : ℝ) *
        Real.exp (-(2 * u * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 / 2) ≤
      3 * Real.exp (-u ^ 2 / 2) := by
  have hexp_half : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
    have hinv := (inv_le_inv₀ (Real.exp_pos (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 3 / 2)).mpr
      (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
    rw [← Real.exp_neg] at hinv
    simpa [neg_div] using hinv.trans_eq (by norm_num : (3 / 2 : ℝ)⁻¹ = 2 / 3)
  have hterm : ∀ h : ℕ, ((admissibleCard (h + 1) : ℕ) : ℝ) *
        Real.exp (-(2 * u * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 / 2) ≤
      Real.exp (-u ^ 2 / 2) * (2 / 3 : ℝ) ^ h := fun h ↦ by
    have hpow2 : ((2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ h := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
        show (h : ℝ) / 2 * (2 : ℕ) = (h : ℝ) by norm_num, Real.rpow_natCast]
    have hcard : ((admissibleCard (h + 1) : ℕ) : ℝ) =
        Real.exp (2 * Real.log 2 * (2 : ℝ) ^ h) := by
      simp only [admissibleCard_succ, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (2 : ℝ) ^ (2 ^ (h + 1)) = Real.exp ((2 ^ (h + 1) : ℕ) * Real.log 2) by
        rw [exp_natCast_mul, Real.exp_log zero_lt_two]]
      congr 1; push_cast; rw [pow_succ]; ring
    rw [hcard, show -(2 * u * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 / 2 = -(2 * u ^ 2) * (2 : ℝ) ^ h by
      rw [mul_pow, hpow2]; ring, ← Real.exp_add]
    have hlog := log_two_lt_three_fourths; have hu2 : 1 ≤ u ^ 2 := by nlinarith
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ h := by positivity
    have h2h : (h + 1 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast nat_add_one_le_two_pow h
    calc Real.exp (2 * Real.log 2 * (2 : ℝ) ^ h + -(2 * u ^ 2) * (2 : ℝ) ^ h)
        ≤ Real.exp (-(1 / 2 * u ^ 2) * ((h : ℝ) + 1)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-u ^ 2 / 2) * (Real.exp (-u ^ 2 / 2)) ^ h := by
          rw [← exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-u ^ 2 / 2) * (2 / 3 : ℝ) ^ h := by
          gcongr; exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_half
  have hgeo : ∑ h ∈ Finset.range H, (2 / 3 : ℝ) ^ h ≤ 3 := by
    rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1),
      show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num]
    have : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ H := by positivity
    linarith
  exact ((Finset.sum_le_sum fun h _ ↦ hterm h).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hgeo (Real.exp_nonneg _)).trans_eq (mul_comm _ _))

private lemma exists_cellOf_stabilize {F : Finset X} {A : ℕ → Finset (Set X)}
    (hA : IsAdmissiblePartitionSeq (F : Set X) A) :
    ∃ H : ℕ, ∀ x ∈ F, ∀ h ≥ H, cellOf A h x = cellOf A H x := by
  classical
  let f : ℕ → ℕ := fun h ↦ ∑ x ∈ F, (F.filter fun y ↦ y ∈ cellOf A h x).card
  have hf_anti : Antitone f := antitone_nat_of_succ_le fun h ↦
    Finset.sum_le_sum fun x hx ↦ Finset.card_le_card fun y hy ↦ by
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hA.cellOf_succ_subset h (Finset.mem_coe.mpr hx) hy.2⟩
  obtain ⟨_, ⟨H, hH⟩, hmin⟩ := wellFounded_lt.has_min (Set.range f) ⟨f 0, 0, rfl⟩
  refine ⟨H, fun x hx h hh ↦ ?_⟩
  have heq_sum : f h = f H :=
    le_antisymm (hf_anti hh) (hH.symm ▸ le_of_not_gt (hmin (f h) ⟨h, rfl⟩))
  have hsub : ∀ z ∈ F, F.filter (fun y ↦ y ∈ cellOf A h z) ⊆
      F.filter (fun y ↦ y ∈ cellOf A H z) := fun z hz y hy ↦ by
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hA.cellOf_anti (Finset.mem_coe.mpr hz) hh hy.2⟩
  have hfeq : F.filter (fun y ↦ y ∈ cellOf A h x) =
      F.filter (fun y ↦ y ∈ cellOf A H x) := by
    refine Finset.eq_of_subset_of_card_le (hsub x hx) ?_
    by_contra hlt
    exact ne_of_lt (Finset.sum_lt_sum (fun z hz ↦ Finset.card_le_card (hsub z hz))
      ⟨x, hx, not_le.mp hlt⟩) heq_sum
  ext y
  have hyF : ∀ k, y ∈ cellOf A k x → y ∈ F := fun k hy ↦
    Finset.mem_coe.mp (hA.cellOf_subset k x hy)
  exact ⟨fun hy ↦ (Finset.mem_filter.mp (hfeq ▸ Finset.mem_filter.mpr ⟨hyF h hy, hy⟩)).2,
    fun hy ↦ (Finset.mem_filter.mp (hfeq.symm ▸ Finset.mem_filter.mpr ⟨hyF H hy, hy⟩)).2⟩

private lemma quasiEDiam_eq_zero_of_stabilize {d : X → X → ℝ} {A : ℕ → Finset (Set X)}
    {x : X} {H : ℕ} (hstab : ∀ h ≥ H, cellOf A h x = cellOf A H x)
    (hfin : ennrealCellCost d A x < ⊤) : quasiEDiam d (cellOf A H x) = 0 := by
  by_contra hne
  have hge : ∀ n : ℕ, (n : ℝ≥0∞) * quasiEDiam d (cellOf A H x) ≤
      ennrealCellCost d A x := fun n ↦ by
    refine le_trans ?_ (sum_le_tsum (Finset.Ico H (H + n)))
    calc (n : ℝ≥0∞) * quasiEDiam d (cellOf A H x)
        = ∑ _h ∈ Finset.Ico H (H + n), (1 : ℝ≥0∞) * quasiEDiam d (cellOf A H x) := by
          simp [Nat.card_Ico]
      _ ≤ ∑ h ∈ Finset.Ico H (H + n),
            ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h x) := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          rw [hstab h (Finset.mem_Ico.mp hh).1]; gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by positivity))
  by_cases hq : quasiEDiam d (cellOf A H x) = ⊤
  · exact hfin.ne (top_unique (by simpa [hq] using hge 1))
  · have hq_pos : 0 < (quasiEDiam d (cellOf A H x)).toReal := ENNReal.toReal_pos hne hq
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((ennrealCellCost d A x).toReal / (quasiEDiam d (cellOf A H x)).toReal)
    have hr := ENNReal.toReal_mono hfin.ne (hge n)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
    linarith [(div_lt_iff₀ hq_pos).mp hn]

private lemma dist_le_quasiDiam {d : X → X → ℝ} {C : Set X} {u v : X}
    (hu : u ∈ C) (hv : v ∈ C) (hfin : quasiEDiam d C ≠ ⊤) : d u v ≤ quasiDiam d C := by
  by_cases hnn : 0 ≤ d u v
  · rw [quasiDiam_def, ← ENNReal.toReal_ofReal hnn]
    exact ENNReal.toReal_mono hfin (ofReal_le_quasiEDiam hu hv)
  · exact (le_of_not_ge hnn).trans (quasiDiam_nonneg d C)

variable {μ : Measure Ω} {V : X → Ω → ℝ} {F : Finset X}
variable {x₀ : X} {d : X → X → ℝ} {pref : ℝ}

/-- **Talagrand generic chaining tail bound (finite index set).** For any admissible partition
sequence `A` of finite nonempty `F` with finite cost `S_enn < ⊤`, `x₀ ∈ F`, and `u ≥ 1`,
`μ.real {ω | 2 * u * S_enn.toReal < sup |V x ω - V x₀ ω|} ≤ 3 * pref * exp (-u² / 2)`. -/
theorem measureReal_sup'_abs_sub_gt_le_of_isAdmissiblePartitionSeq [IsProbabilityMeasure μ]
    (hF : F.Nonempty) (hx₀ : x₀ ∈ F) (hpref : 0 ≤ pref)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    {A : ℕ → Finset (Set X)} (hA : IsAdmissiblePartitionSeq (F : Set X) A)
    (hSfin : (⨆ x ∈ (F : Set X), ennrealCellCost d A x) < ⊤) {u : ℝ} (hu : 1 ≤ u) :
    μ.real {ω | 2 * u * (⨆ x ∈ (F : Set X), ennrealCellCost d A x).toReal <
        F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)} ≤ 3 * pref * Real.exp (-u ^ 2 / 2) := by
  classical
  set S_enn : ℝ≥0∞ := ⨆ x ∈ (F : Set X), ennrealCellCost d A x
  set S : ℝ := S_enn.toReal
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  obtain ⟨H, hstab⟩ := exists_cellOf_stabilize hA
  let rep : ℕ → Set X → X := fun h C ↦ match h with
    | 0 => x₀
    | _ + 1 => if hC : C.Nonempty then hC.some else x₀
  have hrep_mem : ∀ h (C : Set X), C.Nonempty → (h = 0 → C = (F : Set X)) →
      rep h C ∈ C := fun h C hC h0 ↦ by
    cases h with
    | zero => simpa [rep, h0 rfl] using hx₀
    | succ _ => simp only [rep, hC, ↓reduceDIte]; exact hC.some_mem
  let proj : ℕ → X → X := fun h x ↦ rep h (cellOf A h x)
  have hproj_mem : ∀ h, ∀ x ∈ F, proj h x ∈ cellOf A h x := fun h x hx ↦
    hrep_mem h (cellOf A h x) ⟨x, hA.mem_cellOf_self h (Finset.mem_coe.mpr hx)⟩
      (fun hh ↦ hh ▸ hA.cellOf_zero (Finset.mem_coe.mpr hx))
  have hproj_F : ∀ h, ∀ x ∈ F, proj h x ∈ (F : Set X) := fun h x hx ↦
    hA.cellOf_subset h x (hproj_mem h x hx)
  let N : Set Ω := ⋃ x ∈ F, {ω | V x ω ≠ V (proj H x) ω}
  have hN_zero : μ N = 0 := (measure_biUnion_null_iff F.countable_toSet).mpr fun x hx ↦ by
    have hq0 := quasiEDiam_eq_zero_of_stabilize (hstab x hx)
      ((le_iSup₂_of_le x (Finset.mem_coe.mpr hx) le_rfl).trans_lt hSfin)
    have hdle : d x (proj H x) ≤ 0 := by
      have hle := ofReal_le_quasiEDiam (d := d)
        (hA.mem_cellOf_self H (Finset.mem_coe.mpr hx)) (hproj_mem H x hx)
      rwa [hq0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact ae_iff.mp (htail.ae_eq_of_dist_le_zero (Finset.mem_coe.mpr hx) (hproj_F H x hx) hdle)
  let u_of : ℕ → ℝ := fun h ↦ 2 * u * (2 : ℝ) ^ ((h : ℝ) / 2)
  have hu_of_pos : ∀ h, 0 < u_of h := fun h ↦ by dsimp only [u_of]; positivity
  let badCell : ℕ → Set X → Set Ω := fun h D ↦ if hD : D.Nonempty then
    {ω | u_of h * d (rep (h + 1) D) (proj h (rep (h + 1) D)) <
      |V (rep (h + 1) D) ω - V (proj h (rep (h + 1) D)) ω|} else ∅
  have hcell_fin : ∀ h, ∀ x ∈ F, quasiEDiam d (cellOf A h x) ≠ ⊤ := fun h x hx htop ↦ by
    have ht : ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h x) < ⊤ :=
      (le_tsum (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
        quasiEDiam d (cellOf A k x)) h).trans_lt
        ((le_iSup₂_of_le x (Finset.mem_coe.mpr hx) le_rfl).trans_lt hSfin)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at ht
    exact lt_irrefl ⊤ ht
  have hsum_cost : ∀ x ∈ F,
      ∑ h ∈ Finset.range H, (2 : ℝ) ^ ((h : ℝ) / 2) * quasiDiam d (cellOf A h x) ≤ S := by
    intro x hx
    have hto := ENNReal.toReal_mono hSfin.ne
      ((sum_le_tsum (Finset.range H)).trans (le_iSup₂_of_le x (Finset.mem_coe.mpr hx) le_rfl))
    rw [ENNReal.toReal_sum fun h _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcell_fin h x hx)] at hto
    exact (Finset.sum_congr rfl fun h _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), quasiDiam_def]).le.trans hto
  have hsub_union : {ω | 2 * u * S < F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)} ⊆
      N ∪ ⋃ h ∈ Finset.range H, ⋃ D ∈ A (h + 1), badCell h D := by
    intro ω hω; by_cases hωN : ω ∈ N; · exact Or.inl hωN
    right; by_contra hgood
    refine not_lt_of_ge (Finset.sup'_le hF _ fun x hx ↦ ?_) (show 2 * u * S < _ from hω)
    have hx_eq : V x ω = V (proj H x) ω := by by_contra hne; exact hωN (mem_biUnion hx hne)
    have hstep : ∀ h ∈ Finset.range H, |V (proj (h + 1) x) ω - V (proj h x) ω| ≤
        2 * u * ((2 : ℝ) ^ ((h : ℝ) / 2) * quasiDiam d (cellOf A h x)) := fun h hh ↦ by
      let D : Set X := cellOf A (h + 1) x
      have hD_ne : D.Nonempty := ⟨x, hA.mem_cellOf_self (h + 1) (Finset.mem_coe.mpr hx)⟩
      have hrep_in_C : rep (h + 1) D ∈ cellOf A h x :=
        hA.cellOf_succ_subset h (Finset.mem_coe.mpr hx) (hproj_mem (h + 1) x hx)
      have hproj_eq : proj h (rep (h + 1) D) = proj h x := by
        simp only [proj, hA.cellOf_eq_of_mem (hA.cellOf_mem h (Finset.mem_coe.mpr hx)) hrep_in_C]
      have hnot : ω ∉ badCell h D := fun hm ↦
        hgood (mem_biUnion hh (mem_biUnion (hA.cellOf_mem (h + 1) (Finset.mem_coe.mpr hx)) hm))
      simp only [badCell, hD_ne, ↓reduceDIte, mem_ofPred_eq, not_lt, hproj_eq] at hnot
      exact hnot.trans ((mul_le_mul_of_nonneg_left
        (dist_le_quasiDiam hrep_in_C (hproj_mem h x hx) (hcell_fin h x hx))
        (hu_of_pos h).le).trans_eq (by dsimp only [u_of]; ring))
    calc |V x ω - V x₀ ω|
        = |∑ h ∈ Finset.range H, (V (proj (h + 1) x) ω - V (proj h x) ω)| := by
          rw [hx_eq, Finset.sum_range_sub (fun h ↦ V (proj h x) ω) H]
      _ ≤ ∑ h ∈ Finset.range H, |V (proj (h + 1) x) ω - V (proj h x) ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ 2 * u * ∑ h ∈ Finset.range H,
            (2 : ℝ) ^ ((h : ℝ) / 2) * quasiDiam d (cellOf A h x) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
      _ ≤ 2 * u * S := mul_le_mul_of_nonneg_left (hsum_cost x hx) (by positivity)
  have hbad_le : ∀ h, ∀ D ∈ A (h + 1),
      μ.real (badCell h D) ≤ pref * Real.exp (-(u_of h) ^ 2 / 2) := fun h D hD ↦ by
    dsimp only [badCell]; split_ifs with hDne
    · have hu_F := hA.subset_self (h + 1) D hD (hrep_mem (h + 1) D hDne (by simp))
      exact htail _ hu_F _ (hproj_F h (rep (h + 1) D) (Finset.mem_coe.mp hu_F))
        (u_of h) (hu_of_pos h)
    · rw [measureReal_empty]; exact mul_nonneg hpref (Real.exp_nonneg _)
  calc μ.real {ω | 2 * u * S < F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)}
      ≤ μ.real N + μ.real (⋃ h ∈ Finset.range H, ⋃ D ∈ A (h + 1), badCell h D) :=
        (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
    _ ≤ ∑ h ∈ Finset.range H, ∑ D ∈ A (h + 1), μ.real (badCell h D) := by
        rw [measureReal_def, hN_zero, ENNReal.toReal_zero, zero_add]
        exact (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
    _ ≤ pref * ∑ h ∈ Finset.range H,
          ((admissibleCard (h + 1) : ℕ) : ℝ) * Real.exp (-(u_of h) ^ 2 / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h _ ↦ ?_
        have hsum_D : ∑ D ∈ A (h + 1), μ.real (badCell h D) ≤
            ((A (h + 1)).card : ℝ) * (pref * Real.exp (-(u_of h) ^ 2 / 2)) :=
          (Finset.sum_le_sum fun D hD ↦ hbad_le h D hD).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
        exact hsum_D.trans ((mul_le_mul_of_nonneg_right
          (show ((A (h + 1)).card : ℝ) ≤ (admissibleCard (h + 1) : ℕ) by
            exact_mod_cast hA.card_le (h + 1))
          (mul_nonneg hpref (Real.exp_nonneg _))).trans_eq (by ring))
    _ ≤ pref * (3 * Real.exp (-u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (sum_admissible_exp_le H hu) hpref
    _ = 3 * pref * Real.exp (-u ^ 2 / 2) := by ring

private lemma aemeasurable_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfn : (fun ω ↦ (insert a t).sup' hs (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (t.sup' hne (fun i ↦ f i ω)) :=
        funext fun ω ↦ Finset.sup'_insert hne _
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a t)).sup
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aemeasurable_sup'_abs_sub (hF : F.Nonempty) (hx₀ : x₀ ∈ F)
    (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ) :
    AEMeasurable (fun ω ↦ F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)) μ :=
  aemeasurable_finset_sup' hF fun x hx ↦
    continuous_abs.measurable.comp_aemeasurable ((hmeas x hx).sub (hmeas x₀ hx₀))

private lemma const_bound_general (hpref : 0 ≤ pref) :
    let L := Real.log (max pref 2)
    let u₀ := Real.sqrt (2 * L + 2)
    1 ≤ u₀ ∧
      2 * (u₀ + 3 * pref * Real.exp (-u₀ ^ 2 / 2) / u₀) ≤ 6 * (1 + Real.sqrt L) := by
  intro L u₀
  have hmax : 2 ≤ max pref 2 := le_max_right _ _
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hu₀_sq : u₀ ^ 2 = 2 * L + 2 := Real.sq_sqrt (by positivity)
  have hu₀_ge : 1 ≤ u₀ :=
    (show (1 : ℝ) = Real.sqrt 1 by norm_num).trans_le (Real.sqrt_le_sqrt (by linarith))
  refine ⟨hu₀_ge, ?_⟩
  have hexp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have hinv := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [← Real.exp_neg, ← one_div] at hinv
  have hexp_u₀ : Real.exp (-u₀ ^ 2 / 2) = (max pref 2)⁻¹ * Real.exp (-1) := by
    rw [show -u₀ ^ 2 / 2 = -L + (-1 : ℝ) by rw [hu₀_sq]; ring, Real.exp_add, Real.exp_neg,
      Real.exp_log (by linarith : 0 < max pref 2)]
  have hratio : pref * (max pref 2)⁻¹ ≤ 1 :=
    (div_eq_mul_inv pref _).symm ▸
      (div_le_one (by linarith : 0 < max pref 2)).mpr (le_max_left _ _)
  have htail_term : 3 * pref * Real.exp (-u₀ ^ 2 / 2) / u₀ ≤ 3 / 2 := by
    refine (div_le_self (by positivity) hu₀_ge).trans ?_
    rw [hexp_u₀, show 3 * pref * ((max pref 2)⁻¹ * Real.exp (-1)) =
      3 * (pref * (max pref 2)⁻¹) * Real.exp (-1) by ring]
    have hnn : 0 ≤ pref * (max pref 2)⁻¹ := mul_nonneg hpref (inv_nonneg.mpr (by linarith))
    nlinarith [Real.exp_nonneg (-1 : ℝ)]
  have hu₀_le : u₀ ≤ (3 / 2 : ℝ) * (1 + Real.sqrt L) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (3 / 2) * (1 + Real.sqrt L))]
    exact Real.sqrt_le_sqrt (by have := Real.sq_sqrt hL; have := Real.sqrt_nonneg L; nlinarith)
  have := Real.sqrt_nonneg L; linarith

private lemma lintegral_sup'_abs_sub_le_const_mul_ennrealGamma2 [IsProbabilityMeasure μ]
    (hF : F.Nonempty) (hx₀ : x₀ ∈ F) {C u₀ : ℝ} (hpref : 0 ≤ pref) (hu₀ : 1 ≤ u₀)
    (hC : 0 < C) (hCu₀ : 2 * (u₀ + 3 * pref * Real.exp (-u₀ ^ 2 / 2) / u₀) ≤ C)
    (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref) :
    ∫⁻ ω, ENNReal.ofReal (F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)) ∂μ ≤
      ENNReal.ofReal C * ennrealGamma2 (F : Set X) d := by
  have hf_meas := aemeasurable_sup'_abs_sub hF hx₀ hmeas
  have hf_nn : 0 ≤ᵐ[μ] fun ω ↦ F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) :=
    ae_of_all _ fun ω ↦
      (abs_nonneg _).trans (Finset.le_sup' (fun x ↦ |V x ω - V x₀ ω|) hx₀)
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  rw [mul_comm (ENNReal.ofReal C),
    ← ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl ENNReal.ofReal_ne_top), ennrealGamma2_def]
  refine le_iInf fun A ↦ le_iInf fun hA ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm _ (ENNReal.ofReal C)]
  set S_enn : ℝ≥0∞ := ⨆ x ∈ (F : Set X), ennrealCellCost d A x
  by_cases htop : S_enn = ⊤
  · rw [htop, ENNReal.mul_top hC0]; exact le_top
  have hSfin : S_enn < ⊤ := lt_top_iff_ne_top.mpr htop
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ S_enn.toReal) with hS0 | hSpos
  · have hSenn0 : S_enn = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hS0.symm).resolve_right htop
    have hpair : ∀ x ∈ F, V x =ᵐ[μ] V x₀ := fun x hx ↦ by
      have hc0 : ennrealCellCost d A x = 0 := nonpos_iff_eq_zero.mp
        ((le_iSup₂_of_le x (Finset.mem_coe.mpr hx) le_rfl).trans_eq hSenn0)
      have hq0 : quasiEDiam d (F : Set X) = 0 := by
        have h0 := le_tsum (fun h : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) *
          quasiEDiam d (cellOf A h x)) 0
        rw [← ennrealCellCost_def, hc0, hA.cellOf_zero (Finset.mem_coe.mpr hx)] at h0
        simpa using h0
      have hdle : d x x₀ ≤ 0 := by
        have := ofReal_le_quasiEDiam (d := d) (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx₀)
        rwa [hq0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
      exact htail.ae_eq_of_dist_le_zero (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx₀) hdle
    have hzero_ae : ∀ᵐ ω ∂μ, F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) = 0 := by
      rw [Filter.Eventually, mem_ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_)
        ((measure_biUnion_null_iff F.countable_toSet).mpr fun x hx ↦ ae_iff.mp (hpair x hx))
      obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_sup' hF (fun x ↦ |V x ω - V x₀ ω|)
      exact mem_biUnion hx fun hEq ↦ hω (by simp [heq, hEq])
    have hl0 : ∫⁻ ω, ENNReal.ofReal
        (F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)) ∂μ = 0 := by
      have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal
          (F.sup' hF (fun x ↦ |V x ω - V x₀ ω|))) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable hf_meas
      rw [lintegral_eq_zero_iff' hm]
      filter_upwards [hzero_ae] with ω hω; simp [hω]
    simp [hl0]
  · have hbound := lintegral_le_of_subgaussian_tail hf_nn hf_meas (A := 2 * S_enn.toReal)
      (c := 3 * pref) (u₀ := u₀) (by positivity) (by positivity) (by linarith) fun u hu ↦ by
        have h := measureReal_sup'_abs_sub_gt_le_of_isAdmissiblePartitionSeq hF hx₀ hpref
          htail hA hSfin (hu₀.trans hu)
        simpa [S_enn, mul_assoc, mul_left_comm, mul_comm] using h
    refine hbound.trans ((ENNReal.ofReal_le_ofReal ?_).trans_eq
      (by rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal htop]))
    have := mul_le_mul_of_nonneg_right hCu₀ hSpos.le; linarith

/-- **Talagrand generic chaining `lintegral` bound (general prefactor `0 ≤ pref`).**
Holds without finiteness of `ennrealGamma2` or any quasimetric axioms on `d`. -/
theorem lintegral_sup'_abs_sub_le_ennrealGamma2 [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref) :
    ∫⁻ ω, ENNReal.ofReal (F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)) ∂μ ≤
      ENNReal.ofReal (6 * (1 + Real.sqrt (Real.log (max pref 2)))) *
        ennrealGamma2 (F : Set X) d :=
  let ⟨hu₀, hC⟩ := const_bound_general hpref
  lintegral_sup'_abs_sub_le_const_mul_ennrealGamma2 hF hx₀ hpref hu₀ (by positivity)
    hC hmeas htail

/-- **Talagrand generic chaining `lintegral` bound (`pref = 2`, constant `6`).** -/
theorem lintegral_sup'_abs_sub_le_six_mul_ennrealGamma2 [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d 2) :
    ∫⁻ ω, ENNReal.ofReal (F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)) ∂μ ≤
      ENNReal.ofReal 6 * ennrealGamma2 (F : Set X) d := by
  have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv := (inv_le_inv₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 4)).mpr
      (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith)
    rw [← Real.exp_neg] at hinv; norm_num at hinv; exact hinv
  exact lintegral_sup'_abs_sub_le_const_mul_ennrealGamma2 (u₀ := 2) hF hx₀ (by norm_num)
    (by norm_num) (by norm_num) (by rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num]; linarith)
    hmeas htail

/-- Integrability of `sup_{x ∈ F} |V x ω - V x₀ ω|` under `HasSubgaussianTailOn` and finite
`ennrealGamma2 (F : Set X) d`. -/
theorem integrable_sup'_abs_sub_of_hasSubgaussianTailOn [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    Integrable (fun ω ↦ F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)) μ :=
  ⟨(aemeasurable_sup'_abs_sub hF hx₀ hmeas).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦
      (abs_nonneg _).trans (Finset.le_sup' (fun x ↦ |V x ω - V x₀ ω|) hx₀))]
    exact (lintegral_sup'_abs_sub_le_ennrealGamma2 hF hx₀ hpref hmeas htail).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin))⟩

private lemma integral_sup'_abs_sub_le_of_lintegral (hF : F.Nonempty) (hx₀ : x₀ ∈ F) {C : ℝ}
    (hC : 0 ≤ C) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤)
    (hle : ∫⁻ ω, ENNReal.ofReal (F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)) ∂μ ≤
      ENNReal.ofReal C * ennrealGamma2 (F : Set X) d) :
    ∫ ω, F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) ∂μ ≤ C * gamma2 (F : Set X) d := by
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) :=
    ae_of_all _ fun ω ↦
      (abs_nonneg _).trans (Finset.le_sup' (fun x ↦ |V x ω - V x₀ ω|) hx₀)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (aemeasurable_sup'_abs_sub hF hx₀ hmeas).aestronglyMeasurable]
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← gamma2_def] at hto

/-- **Talagrand's generic chaining supremum theorem (general prefactor `0 ≤ pref`).** -/
theorem integral_sup'_abs_sub_le_gamma2 [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) ∂μ ≤
      6 * (1 + Real.sqrt (Real.log (max pref 2))) * gamma2 (F : Set X) d :=
  integral_sup'_abs_sub_le_of_lintegral hF hx₀ (by positivity) hmeas hfin
    (lintegral_sup'_abs_sub_le_ennrealGamma2 hF hx₀ hpref hmeas htail)

/-- **Talagrand's generic chaining supremum theorem (`pref = 2`, constant `6`).** -/
theorem integral_sup'_abs_sub_le_six_mul_gamma2 [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d 2)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) ∂μ ≤ 6 * gamma2 (F : Set X) d :=
  integral_sup'_abs_sub_le_of_lintegral hF hx₀ (by norm_num) hmeas hfin
    (lintegral_sup'_abs_sub_le_six_mul_ennrealGamma2 hF hx₀ hmeas htail)

/-- Pseudo-quasimetric specialization of `integral_sup'_abs_sub_le_six_mul_gamma2`. -/
theorem IsPseudoQuasiMetric.integral_sup'_abs_sub_le_six_mul_gamma2 [IsProbabilityMeasure μ]
    (hF : F.Nonempty) (hx₀ : x₀ ∈ F) {K : ℝ} (hd : IsPseudoQuasiMetric d K)
    (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d 2) :
    ∫ ω, F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) ∂μ ≤ 6 * gamma2 (F : Set X) d :=
  ProbabilityTheory.integral_sup'_abs_sub_le_six_mul_gamma2 hF hx₀ hmeas htail
    (hd.ennrealGamma2_lt_top_of_finite F.finite_toSet).ne

private lemma integrable_sup'_sub_of_hasSubgaussianTailOn [IsProbabilityMeasure μ]
    (hF : F.Nonempty) (hx₀ : x₀ ∈ F) (hpref : 0 ≤ pref)
    (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    Integrable (fun ω ↦ F.sup' hF (fun x ↦ V x ω - V x₀ ω)) μ := by
  have hm := aemeasurable_finset_sup' hF fun x hx ↦ (hmeas x hx).sub (hmeas x₀ hx₀)
  refine (integrable_sup'_abs_sub_of_hasSubgaussianTailOn hF hx₀ hpref hmeas htail hfin).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg
    ((sub_self (V x₀ ω)).symm.le.trans (Finset.le_sup' (fun x ↦ V x ω - V x₀ ω) hx₀))]
  exact Finset.sup'_le hF _ fun _ hx ↦
    (le_abs_self _).trans (Finset.le_sup' (fun x ↦ |V x ω - V x₀ ω|) hx)

private lemma integral_sup'_sub_le_abs_sub [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, F.sup' hF (fun x ↦ V x ω - V x₀ ω) ∂μ ≤
      ∫ ω, F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) ∂μ :=
  integral_mono (integrable_sup'_sub_of_hasSubgaussianTailOn hF hx₀ hpref hmeas htail hfin)
    (integrable_sup'_abs_sub_of_hasSubgaussianTailOn hF hx₀ hpref hmeas htail hfin) fun ω ↦
    Finset.sup'_le hF _ fun _ hx ↦
      (le_abs_self _).trans (Finset.le_sup' (fun x ↦ |V x ω - V x₀ ω|) hx)

/-- One-sided generic chaining supremum bound (`V x ω - V x₀ ω`, general `0 ≤ pref`). -/
theorem integral_sup'_sub_le_gamma2 [IsProbabilityMeasure μ] (hF : F.Nonempty) (hx₀ : x₀ ∈ F)
    (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, F.sup' hF (fun x ↦ V x ω - V x₀ ω) ∂μ ≤
      6 * (1 + Real.sqrt (Real.log (max pref 2))) * gamma2 (F : Set X) d :=
  (integral_sup'_sub_le_abs_sub hF hx₀ hpref hmeas htail hfin).trans
    (integral_sup'_abs_sub_le_gamma2 hF hx₀ hpref hmeas htail hfin)

/-- One-sided generic chaining supremum bound (`V x ω - V x₀ ω`, `pref = 2`, constant `6`). -/
theorem integral_sup'_sub_le_six_mul_gamma2 [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d 2)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, F.sup' hF (fun x ↦ V x ω - V x₀ ω) ∂μ ≤ 6 * gamma2 (F : Set X) d :=
  (integral_sup'_sub_le_abs_sub hF hx₀ (by norm_num) hmeas htail hfin).trans
    (integral_sup'_abs_sub_le_six_mul_gamma2 hF hx₀ hmeas htail hfin)

private lemma sup'_eq_sup'_sub_add (hF : F.Nonempty) (f : X → ℝ) (c : ℝ) :
    F.sup' hF f = F.sup' hF (fun x ↦ f x - c) + c :=
  le_antisymm
    (Finset.sup'_le hF _ fun _ hx ↦ by linarith [Finset.le_sup' (fun y ↦ f y - c) hx])
    (by
      have : F.sup' hF (fun x ↦ f x - c) ≤ F.sup' hF f - c :=
        Finset.sup'_le hF _ fun _ hx ↦ sub_le_sub_right (Finset.le_sup' f hx) c
      linarith)

private lemma integral_sup'_eq_sup'_sub_of_centered [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (hint₀ : Integrable (V x₀) μ) (hmean₀ : ∫ ω, V x₀ ω ∂μ = 0)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, F.sup' hF (fun x ↦ V x ω) ∂μ =
      ∫ ω, F.sup' hF (fun x ↦ V x ω - V x₀ ω) ∂μ := by
  rw [show (fun ω ↦ F.sup' hF (fun x ↦ V x ω)) =
      fun ω ↦ F.sup' hF (fun x ↦ V x ω - V x₀ ω) + V x₀ ω from
    funext fun ω ↦ sup'_eq_sup'_sub_add hF (fun x ↦ V x ω) (V x₀ ω),
    integral_add (integrable_sup'_sub_of_hasSubgaussianTailOn hF hx₀ hpref hmeas htail hfin)
      hint₀, hmean₀, add_zero]

/-- Centered generic chaining supremum bound (`∫ V x₀ = 0`, general prefactor `0 ≤ pref`). -/
theorem integral_sup'_le_gamma2_of_centered [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (hint₀ : Integrable (V x₀) μ) (hmean₀ : ∫ ω, V x₀ ω ∂μ = 0)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, F.sup' hF (fun x ↦ V x ω) ∂μ ≤
      6 * (1 + Real.sqrt (Real.log (max pref 2))) * gamma2 (F : Set X) d :=
  (integral_sup'_eq_sup'_sub_of_centered hF hx₀ hpref hmeas hint₀ hmean₀ htail hfin).le.trans
    (integral_sup'_sub_le_gamma2 hF hx₀ hpref hmeas htail hfin)

/-- Centered generic chaining supremum bound (`∫ V x₀ = 0`, `pref = 2`, constant `6`). -/
theorem integral_sup'_le_six_mul_gamma2_of_centered [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (hint₀ : Integrable (V x₀) μ) (hmean₀ : ∫ ω, V x₀ ω ∂μ = 0)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d 2)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, F.sup' hF (fun x ↦ V x ω) ∂μ ≤ 6 * gamma2 (F : Set X) d :=
  (integral_sup'_eq_sup'_sub_of_centered hF hx₀ (by norm_num) hmeas hint₀ hmean₀ htail
    hfin).le.trans (integral_sup'_sub_le_six_mul_gamma2 hF hx₀ hmeas htail hfin)

private lemma integral_sup'_abs_sub_pair_le_two_mul [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hx₀ : x₀ ∈ F) (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, (F ×ˢ F).sup' (hF.product hF) (fun p ↦ |V p.1 ω - V p.2 ω|) ∂μ ≤
      2 * ∫ ω, F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) ∂μ := by
  have hdom := integrable_sup'_abs_sub_of_hasSubgaussianTailOn hF hx₀ hpref hmeas htail hfin
  have hpt : ∀ ω, (F ×ˢ F).sup' (hF.product hF) (fun p ↦ |V p.1 ω - V p.2 ω|) ≤
      2 * F.sup' hF (fun x ↦ |V x ω - V x₀ ω|) := fun ω ↦
    Finset.sup'_le _ _ fun p hp ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have htri := abs_sub_le (V p.1 ω) (V x₀ ω) (V p.2 ω)
      rw [abs_sub_comm (V x₀ ω) (V p.2 ω)] at htri
      linarith [Finset.le_sup' (fun x ↦ |V x ω - V x₀ ω|) h1,
        Finset.le_sup' (fun x ↦ |V x ω - V x₀ ω|) h2]
  have hm := aemeasurable_finset_sup' (hF.product hF) fun p hp ↦
    let ⟨h1, h2⟩ := Finset.mem_product.mp hp
    continuous_abs.measurable.comp_aemeasurable ((hmeas p.1 h1).sub (hmeas p.2 h2))
  have hint : Integrable
      (fun ω ↦ (F ×ˢ F).sup' (hF.product hF) (fun p ↦ |V p.1 ω - V p.2 ω|)) μ :=
    (hdom.const_mul 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      have hx₀p : (x₀, x₀) ∈ F ×ˢ F := Finset.mem_product.mpr ⟨hx₀, hx₀⟩
      rw [Real.norm_of_nonneg ((abs_nonneg _).trans
        (Finset.le_sup' (f := fun p : X × X ↦ |V p.1 ω - V p.2 ω|) hx₀p))]
      exact hpt ω)
  exact (integral_mono hint (hdom.const_mul 2) hpt).trans_eq (integral_const_mul _ _)

/-- Pairwise oscillation bound (`sup_{x, y ∈ F} |V x ω - V y ω|`, general `0 ≤ pref`). -/
theorem integral_sup'_abs_sub_pair_le_gamma2 [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ)
    (htail : HasSubgaussianTailOn μ V (F : Set X) d pref)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, (F ×ˢ F).sup' (hF.product hF) (fun p ↦ |V p.1 ω - V p.2 ω|) ∂μ ≤
      12 * (1 + Real.sqrt (Real.log (max pref 2))) * gamma2 (F : Set X) d := by
  have ⟨x₀, hx₀⟩ := hF
  have := integral_sup'_abs_sub_pair_le_two_mul hF hx₀ hpref hmeas htail hfin
  have := integral_sup'_abs_sub_le_gamma2 hF hx₀ hpref hmeas htail hfin; linarith

/-- Pairwise oscillation bound (`sup_{x, y ∈ F} |V x ω - V y ω|`, `pref = 2`, constant `12`). -/
theorem integral_sup'_abs_sub_pair_le_twelve_mul_gamma2 [IsProbabilityMeasure μ] (hF : F.Nonempty)
    (hmeas : ∀ x ∈ F, AEMeasurable (V x) μ) (htail : HasSubgaussianTailOn μ V (F : Set X) d 2)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) :
    ∫ ω, (F ×ˢ F).sup' (hF.product hF) (fun p ↦ |V p.1 ω - V p.2 ω|) ∂μ ≤
      12 * gamma2 (F : Set X) d := by
  have ⟨x₀, hx₀⟩ := hF
  have := integral_sup'_abs_sub_pair_le_two_mul hF hx₀ (by norm_num) hmeas htail hfin
  have := integral_sup'_abs_sub_le_six_mul_gamma2 hF hx₀ hmeas htail hfin; linarith

end FiniteChaining

/-! ### 4. Monotone Exhaustion and Separable Index Sets -/

section SeparableChaining

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : X → Ω → ℝ}
variable {T : Set X} {x₀ : X} {d : X → X → ℝ} {pref C : ℝ}

/-- Monotone-convergence generic chaining bound for an increasing sequence `F : ℕ → Finset X`
inside `T` containing `x₀ ∈ F 0`. -/
theorem lintegral_iSup_abs_sub_le_ennrealGamma2
    (hC : ∀ (s : Finset X) (hs : s.Nonempty), x₀ ∈ s → (s : Set X) ⊆ T →
      ∫⁻ ω, ENNReal.ofReal (s.sup' hs (fun x ↦ |V x ω - V x₀ ω|)) ∂μ ≤
        ENNReal.ofReal C * ennrealGamma2 (s : Set X) d)
    {F : ℕ → Finset X} (hmono : Monotone F) (hx₀ : x₀ ∈ F 0)
    (hsub : ∀ n, (F n : Set X) ⊆ T) (hmeas : ∀ n, ∀ x ∈ F n, AEMeasurable (V x) μ) :
    ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal ((F n).sup' ⟨x₀, hmono (Nat.zero_le n) hx₀⟩
        (fun x ↦ |V x ω - V x₀ ω|))) ∂μ ≤ ENNReal.ofReal C * ennrealGamma2 T d := by
  have hm : ∀ n : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal ((F n).sup'
      ⟨x₀, hmono (Nat.zero_le n) hx₀⟩ (fun x ↦ |V x ω - V x₀ ω|))) μ := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_sup'_abs_sub
      ⟨x₀, hmono (Nat.zero_le n) hx₀⟩ (hmono (Nat.zero_le n) hx₀) (hmeas n))
  rw [lintegral_iSup' hm (ae_of_all _ fun ω _ _ hmn ↦ ENNReal.ofReal_le_ofReal
    (Finset.sup'_mono (fun _ ↦ |V _ ω - V x₀ ω|) (hmono hmn) _))]
  refine iSup_le fun n ↦ (hC (F n) ⟨x₀, hmono (Nat.zero_le n) hx₀⟩
    (hmono (Nat.zero_le n) hx₀) (hsub n)).trans ?_
  gcongr; exact ennrealGamma2_mono (hsub n) d

private lemma exists_dense_exhaustion [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace T] (hx₀ : x₀ ∈ T) :
    ∃ (D : Set X) (F : ℕ → Finset X), D ⊆ T ∧ x₀ ∈ D ∧
      Dense (Subtype.val ⁻¹' D : Set T) ∧ Monotone F ∧ x₀ ∈ F 0 ∧
      (∀ n, (F n : Set X) ⊆ D) ∧ (⋃ n : ℕ, (F n : Set X)) = D := by
  classical
  obtain ⟨D', hD'_cnt, hD'_dense⟩ := TopologicalSpace.exists_countable_dense T
  let D : Set X := insert x₀ (Subtype.val '' D')
  have hD_cnt : D.Countable := (hD'_cnt.image Subtype.val).insert x₀
  have hDT : D ⊆ T := Set.insert_subset hx₀ (by rintro _ ⟨y, _, rfl⟩; exact y.property)
  have hx₀D : x₀ ∈ D := Set.mem_insert _ _
  obtain ⟨g, hg⟩ := hD_cnt.exists_eq_range ⟨x₀, hx₀D⟩
  let F : ℕ → Finset X := fun n ↦ insert x₀ ((Finset.range n).image g)
  refine ⟨D, F, hDT, hx₀D, hD'_dense.mono fun y hy ↦ Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩,
    fun _ _ hmn ↦ Finset.insert_subset_insert _
      (Finset.image_subset_image (Finset.range_mono hmn)),
    Finset.mem_insert_self _ _, fun n x hx ↦ ?_, ?_⟩
  · simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with rfl | ⟨k, _, rfl⟩; · exact hx₀D
    · exact hg ▸ ⟨k, rfl⟩
  · ext x; simp only [mem_iUnion, Finset.mem_coe, F, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨_, rfl | ⟨k, _, rfl⟩⟩; · exact hx₀D
      · exact hg ▸ ⟨k, rfl⟩
    · rw [hg] at hx; obtain ⟨k, rfl⟩ := hx
      exact ⟨k + 1, Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩⟩

private lemma iSup_ofReal_eq_dense [TopologicalSpace X] {D : Set X} (hDT : D ⊆ T)
    (hdense : Dense (Subtype.val ⁻¹' D : Set T)) {g : X → ℝ} (hg : ContinuousOn g T) :
    (⨆ x ∈ T, ENNReal.ofReal (g x)) = ⨆ x ∈ D, ENNReal.ofReal (g x) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ le_iSup₂_of_le x (hDT hx) le_rfl)
  refine iSup₂_le fun x hx ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨⟨y, _⟩, hyU, hyD⟩ := hdense.inter_open_nonempty {y : T | g x - (ε : ℝ) < g y}
    (isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.mp hg))
    ⟨⟨x, hx⟩, by simpa using NNReal.coe_pos.mpr hε⟩
  have hle : g x ≤ g y + (ε : ℝ) := by have : g x - (ε : ℝ) < g y := hyU; linarith
  calc ENNReal.ofReal (g x)
      ≤ ENNReal.ofReal (g y + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hle
    _ ≤ ENNReal.ofReal (g y) + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
    _ ≤ (⨆ z ∈ D, ENNReal.ofReal (g z)) + ε := by
        rw [ENNReal.ofReal_coe_nnreal]; gcongr; exact le_iSup₂_of_le y hyD le_rfl

private lemma iSup_finset_ofReal_eq {D : Set X} {F : ℕ → Finset X} (hmono : Monotone F)
    (hx₀F : x₀ ∈ F 0) (hFsub : ∀ n, (F n : Set X) ⊆ D)
    (hFunion : (⋃ n, (F n : Set X)) = D) (g : X → ℝ) :
    (⨆ n : ℕ, ENNReal.ofReal ((F n).sup' ⟨x₀, hmono (Nat.zero_le n) hx₀F⟩ g)) =
      ⨆ x ∈ D, ENNReal.ofReal (g x) :=
  le_antisymm
    (iSup_le fun n ↦ by
      obtain ⟨x, hx, heq⟩ :=
        Finset.exists_mem_eq_sup' ⟨x₀, hmono (Nat.zero_le n) hx₀F⟩ g
      rw [heq]; exact le_iSup₂_of_le x (hFsub n hx) le_rfl)
    (iSup₂_le fun x hx ↦ by
      rw [← hFunion, mem_iUnion] at hx; obtain ⟨n, hxn⟩ := hx
      exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (Finset.le_sup' g hxn)))

private lemma sSup_eq_toReal_iSup (hx₀ : x₀ ∈ T) {g : X → ℝ} (hg₀ : 0 ≤ g x₀)
    (hfin : (⨆ x ∈ T, ENNReal.ofReal (g x)) < ⊤) :
    BddAbove (g '' T) ∧ sSup (g '' T) = (⨆ x ∈ T, ENNReal.ofReal (g x)).toReal := by
  set M := ⨆ x ∈ T, ENNReal.ofReal (g x)
  have hle : ∀ x ∈ T, g x ≤ M.toReal := fun x hx ↦ by
    by_cases hnn : 0 ≤ g x
    · rw [← ENNReal.toReal_ofReal hnn]
      exact ENNReal.toReal_mono hfin.ne (le_iSup₂_of_le x hx le_rfl)
    · exact (le_of_not_ge hnn).trans ENNReal.toReal_nonneg
  have hbdd : BddAbove (g '' T) := ⟨M.toReal, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
  refine ⟨hbdd, le_antisymm
    (csSup_le ⟨g x₀, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ hle x hx) ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (hg₀.trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩))
    (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨x, hx, rfl⟩))

private lemma lintegral_iSup_abs_sub_le_of_separable_aux [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace T] (hx₀ : x₀ ∈ T)
    (hC : ∀ (s : Finset X) (hs : s.Nonempty), x₀ ∈ s → (s : Set X) ⊆ T →
      ∫⁻ ω, ENNReal.ofReal (s.sup' hs (fun x ↦ |V x ω - V x₀ ω|)) ∂μ ≤
        ENNReal.ofReal C * ennrealGamma2 (s : Set X) d)
    (hmeas : ∀ x ∈ T, AEMeasurable (V x) μ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun x ↦ V x ω) T) :
    AEMeasurable (fun ω ↦ ⨆ x ∈ T, ENNReal.ofReal |V x ω - V x₀ ω|) μ ∧
      ∫⁻ ω, (⨆ x ∈ T, ENNReal.ofReal |V x ω - V x₀ ω|) ∂μ ≤
        ENNReal.ofReal C * ennrealGamma2 T d := by
  obtain ⟨D, F, hDT, _, hD_dense, hmono, hx₀F, hFsub, hFunion⟩ :=
    exists_dense_exhaustion (T := T) hx₀
  have hsup_eq : ∀ ω, (⨆ n : ℕ, ENNReal.ofReal ((F n).sup'
      ⟨x₀, hmono (Nat.zero_le n) hx₀F⟩ (fun x ↦ |V x ω - V x₀ ω|))) =
      ⨆ x ∈ D, ENNReal.ofReal |V x ω - V x₀ ω| := fun ω ↦
    iSup_finset_ofReal_eq hmono hx₀F hFsub hFunion (fun x ↦ |V x ω - V x₀ ω|)
  have hae_eq : (fun ω ↦ ⨆ x ∈ T, ENNReal.ofReal |V x ω - V x₀ ω|) =ᵐ[μ]
      fun ω ↦ ⨆ x ∈ D, ENNReal.ofReal |V x ω - V x₀ ω| := by
    filter_upwards [hcont] with ω hω
    exact iSup_ofReal_eq_dense hDT hD_dense ((hω.sub continuousOn_const).abs)
  have hm_seq : AEMeasurable (fun ω ↦ ⨆ x ∈ D, ENNReal.ofReal |V x ω - V x₀ ω|) μ := by
    simp_rw [← hsup_eq]
    exact AEMeasurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_sup'_abs_sub ⟨x₀, hmono (Nat.zero_le n) hx₀F⟩
        (hmono (Nat.zero_le n) hx₀F) fun x hx ↦ hmeas x (hDT (hFsub n hx)))
  refine ⟨hm_seq.congr hae_eq.symm, ?_⟩
  rw [lintegral_congr_ae hae_eq]; simp_rw [← hsup_eq]
  exact lintegral_iSup_abs_sub_le_ennrealGamma2 hC hmono hx₀F
    (fun n ↦ (hFsub n).trans hDT) (fun n x hx ↦ hmeas x (hDT (hFsub n hx)))

/-- **Separable `lintegral` generic chaining bound (general prefactor `0 ≤ pref`).** -/
theorem lintegral_iSup_abs_sub_le_ennrealGamma2_of_separable [TopologicalSpace X]
    [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace T] (hx₀ : x₀ ∈ T)
    (hpref : 0 ≤ pref) (hmeas : ∀ x ∈ T, AEMeasurable (V x) μ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun x ↦ V x ω) T)
    (htail : HasSubgaussianTailOn μ V T d pref) :
    ∫⁻ ω, (⨆ x ∈ T, ENNReal.ofReal |V x ω - V x₀ ω|) ∂μ ≤
      ENNReal.ofReal (6 * (1 + Real.sqrt (Real.log (max pref 2)))) * ennrealGamma2 T d :=
  (lintegral_iSup_abs_sub_le_of_separable_aux hx₀
    (fun _ hs hx₀s hsub ↦ lintegral_sup'_abs_sub_le_ennrealGamma2 hs hx₀s hpref
      (fun x hx ↦ hmeas x (hsub hx)) (htail.mono_set hsub))
    hmeas hcont).2

private lemma integral_sSup_abs_sub_le_const_of_separable [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace T] (hx₀ : x₀ ∈ T)
    (hCnn : 0 ≤ C)
    (hC : ∀ (s : Finset X) (hs : s.Nonempty), x₀ ∈ s → (s : Set X) ⊆ T →
      ∫⁻ ω, ENNReal.ofReal (s.sup' hs (fun x ↦ |V x ω - V x₀ ω|)) ∂μ ≤
        ENNReal.ofReal C * ennrealGamma2 (s : Set X) d)
    (hmeas : ∀ x ∈ T, AEMeasurable (V x) μ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun x ↦ V x ω) T)
    (hfin : ennrealGamma2 T d ≠ ⊤) :
    (∀ᵐ ω ∂μ, BddAbove ((fun x ↦ |V x ω - V x₀ ω|) '' T)) ∧
      Integrable (fun ω ↦ sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T)) μ ∧
      ∫ ω, sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T) ∂μ ≤ C * gamma2 T d := by
  obtain ⟨hm, hlint⟩ := lintegral_iSup_abs_sub_le_of_separable_aux hx₀ hC hmeas hcont
  have hlt_top : ∫⁻ ω, (⨆ x ∈ T, ENNReal.ofReal |V x ω - V x₀ ω|) ∂μ < ⊤ :=
    hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin))
  have hae_fin : ∀ᵐ ω ∂μ, (⨆ x ∈ T, ENNReal.ofReal |V x ω - V x₀ ω|) < ⊤ :=
    ae_lt_top' hm hlt_top.ne
  have hae_eq : (fun ω ↦ sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T)) =ᵐ[μ]
      fun ω ↦ (⨆ x ∈ T, ENNReal.ofReal |V x ω - V x₀ ω|).toReal := by
    filter_upwards [hae_fin] with ω hω using (sSup_eq_toReal_iSup hx₀ (abs_nonneg _) hω).2
  have hae_ofReal :
      (fun ω ↦ ENNReal.ofReal (sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T))) =ᵐ[μ]
        fun ω ↦ ⨆ x ∈ T, ENNReal.ofReal |V x ω - V x₀ ω| := by
    filter_upwards [hae_fin, hae_eq] with ω hω heq; rw [heq, ENNReal.ofReal_toReal hω.ne]
  have hf_meas : AEMeasurable (fun ω ↦ sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T)) μ :=
    hm.ennreal_toReal.congr hae_eq.symm
  have hf_nn : 0 ≤ᵐ[μ] fun ω ↦ sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T) := by
    filter_upwards [hae_eq] with ω heq; rw [heq]; exact ENNReal.toReal_nonneg
  have hbdd : ∀ᵐ ω ∂μ, BddAbove ((fun x ↦ |V x ω - V x₀ ω|) '' T) := by
    filter_upwards [hae_fin] with ω hω using (sSup_eq_toReal_iSup hx₀ (abs_nonneg _) hω).1
  refine ⟨hbdd, ⟨hf_meas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hf_nn, lintegral_congr_ae hae_ofReal]; exact hlt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable,
      lintegral_congr_ae hae_ofReal]
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hlint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCnn, ← gamma2_def] at hto

/-- **Separable generic chaining supremum theorem (general prefactor `0 ≤ pref`).** -/
theorem integral_sSup_abs_sub_le_gamma2_of_separable [TopologicalSpace X] [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace T] (hx₀ : x₀ ∈ T) (hpref : 0 ≤ pref)
    (hmeas : ∀ x ∈ T, AEMeasurable (V x) μ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun x ↦ V x ω) T)
    (htail : HasSubgaussianTailOn μ V T d pref) (hfin : ennrealGamma2 T d ≠ ⊤) :
    (∀ᵐ ω ∂μ, BddAbove ((fun x ↦ |V x ω - V x₀ ω|) '' T)) ∧
      Integrable (fun ω ↦ sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T)) μ ∧
      ∫ ω, sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T) ∂μ ≤
        6 * (1 + Real.sqrt (Real.log (max pref 2))) * gamma2 T d :=
  integral_sSup_abs_sub_le_const_of_separable hx₀ (by positivity)
    (fun _ hs hx₀s hsub ↦ lintegral_sup'_abs_sub_le_ennrealGamma2 hs hx₀s hpref
      (fun x hx ↦ hmeas x (hsub hx)) (htail.mono_set hsub))
    hmeas hcont hfin

/-- **Separable generic chaining supremum theorem (`pref = 2`, constant `6`).** -/
theorem integral_sSup_abs_sub_le_six_mul_gamma2_of_separable [TopologicalSpace X]
    [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace T] (hx₀ : x₀ ∈ T)
    (hmeas : ∀ x ∈ T, AEMeasurable (V x) μ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun x ↦ V x ω) T)
    (htail : HasSubgaussianTailOn μ V T d 2) (hfin : ennrealGamma2 T d ≠ ⊤) :
    (∀ᵐ ω ∂μ, BddAbove ((fun x ↦ |V x ω - V x₀ ω|) '' T)) ∧
      Integrable (fun ω ↦ sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T)) μ ∧
      ∫ ω, sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T) ∂μ ≤ 6 * gamma2 T d :=
  integral_sSup_abs_sub_le_const_of_separable hx₀ (by norm_num)
    (fun _ hs hx₀s hsub ↦ lintegral_sup'_abs_sub_le_six_mul_ennrealGamma2 hs hx₀s
      (fun x hx ↦ hmeas x (hsub hx)) (htail.mono_set hsub))
    hmeas hcont hfin

/-- **Centered separable generic chaining supremum theorem (`pref = 2`, `∫ V x₀ = 0`).** -/
theorem integral_sSup_le_six_mul_gamma2_of_separable_centered [TopologicalSpace X]
    [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace T] (hx₀ : x₀ ∈ T)
    (hmeas : ∀ x ∈ T, AEMeasurable (V x) μ) (hint₀ : Integrable (V x₀) μ)
    (hmean₀ : ∫ ω, V x₀ ω ∂μ = 0)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun x ↦ V x ω) T)
    (htail : HasSubgaussianTailOn μ V T d 2) (hfin : ennrealGamma2 T d ≠ ⊤) :
    (∀ᵐ ω ∂μ, BddAbove ((fun x ↦ V x ω) '' T)) ∧
      Integrable (fun ω ↦ sSup ((fun x ↦ V x ω) '' T)) μ ∧
      ∫ ω, sSup ((fun x ↦ V x ω) '' T) ∂μ ≤ 6 * gamma2 T d := by
  obtain ⟨hbdd_abs, hint_abs, hle_abs⟩ :=
    integral_sSup_abs_sub_le_six_mul_gamma2_of_separable hx₀ hmeas hcont htail hfin
  obtain ⟨D, F, hDT, _, hD_dense, hmono, hx₀F, hFsub, hFunion⟩ :=
    exists_dense_exhaustion (T := T) hx₀
  have hae_bdd_sub : ∀ᵐ ω ∂μ, BddAbove ((fun x ↦ V x ω - V x₀ ω) '' T) := by
    filter_upwards [hbdd_abs] with ω ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hM ⟨x, hx, rfl⟩)⟩
  have hae_bdd : ∀ᵐ ω ∂μ, BddAbove ((fun x ↦ V x ω) '' T) := by
    filter_upwards [hae_bdd_sub] with ω ⟨M, hM⟩
    exact ⟨M + V x₀ ω, by rintro _ ⟨x, hx, rfl⟩; linarith [hM ⟨x, hx, rfl⟩]⟩
  have hae_sub_eq : (fun ω ↦ sSup ((fun x ↦ V x ω - V x₀ ω) '' T)) =ᵐ[μ]
      fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal ((F n).sup'
        ⟨x₀, hmono (Nat.zero_le n) hx₀F⟩ (fun x ↦ V x ω - V x₀ ω))).toReal := by
    filter_upwards [hcont, hae_bdd_sub] with ω hω ⟨M, hM⟩
    have hfinω : (⨆ x ∈ T, ENNReal.ofReal (V x ω - V x₀ ω)) < ⊤ :=
      (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hM ⟨x, hx, rfl⟩)).trans_lt
        ENNReal.ofReal_lt_top
    rw [(sSup_eq_toReal_iSup hx₀ (by simp : 0 ≤ V x₀ ω - V x₀ ω) hfinω).2]
    congr 1
    exact (iSup_ofReal_eq_dense hDT hD_dense (g := fun x ↦ V x ω - V x₀ ω)
      (hω.sub continuousOn_const)).trans (iSup_finset_ofReal_eq hmono hx₀F hFsub hFunion _).symm
  have hmeas_seq : AEMeasurable (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal ((F n).sup'
      ⟨x₀, hmono (Nat.zero_le n) hx₀F⟩ (fun x ↦ V x ω - V x₀ ω))).toReal) μ :=
    (AEMeasurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_finset_sup' ⟨x₀, hmono (Nat.zero_le n) hx₀F⟩ fun x hx ↦
        (hmeas x (hDT (hFsub n hx))).sub (hmeas x₀ hx₀))).ennreal_toReal
  have hint_sub : Integrable (fun ω ↦ sSup ((fun x ↦ V x ω - V x₀ ω) '' T)) μ := by
    refine hint_abs.mono' (hmeas_seq.congr hae_sub_eq.symm).aestronglyMeasurable ?_
    filter_upwards [hae_bdd_sub, hbdd_abs] with ω hbs hba
    rw [Real.norm_of_nonneg (by simpa using le_csSup hbs ⟨x₀, hx₀, rfl⟩)]
    exact csSup_le ⟨0, x₀, hx₀, by simp⟩ fun _ ⟨x, hx, heq⟩ ↦
      heq ▸ (le_abs_self _).trans (le_csSup hba ⟨x, hx, rfl⟩)
  have hae_shift : (fun ω ↦ sSup ((fun x ↦ V x ω) '' T)) =ᵐ[μ]
      fun ω ↦ sSup ((fun x ↦ V x ω - V x₀ ω) '' T) + V x₀ ω := by
    filter_upwards [hae_bdd, hae_bdd_sub] with ω hb hbs
    refine le_antisymm
      (csSup_le ⟨V x₀ ω, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, heq⟩ ↦
        heq ▸ by linarith [le_csSup hbs ⟨x, hx, rfl⟩]) ?_
    have hle : sSup ((fun x ↦ V x ω - V x₀ ω) '' T) ≤
        sSup ((fun x ↦ V x ω) '' T) - V x₀ ω :=
      csSup_le ⟨0, x₀, hx₀, by simp⟩ fun _ ⟨x, hx, heq⟩ ↦
        heq ▸ sub_le_sub_right (le_csSup hb ⟨x, hx, rfl⟩) (V x₀ ω)
    linarith
  refine ⟨hae_bdd, (hint_sub.add hint₀).congr hae_shift.symm, ?_⟩
  calc ∫ ω, sSup ((fun x ↦ V x ω) '' T) ∂μ
      = ∫ ω, (sSup ((fun x ↦ V x ω - V x₀ ω) '' T) + V x₀ ω) ∂μ :=
        integral_congr_ae hae_shift
    _ = ∫ ω, sSup ((fun x ↦ V x ω - V x₀ ω) '' T) ∂μ := by
        rw [integral_add hint_sub hint₀, hmean₀, add_zero]
    _ ≤ ∫ ω, sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T) ∂μ :=
        integral_mono_ae hint_sub hint_abs (by
          filter_upwards [hbdd_abs] with ω hba
          exact csSup_le ⟨0, x₀, hx₀, by simp⟩ fun _ ⟨x, hx, heq⟩ ↦
            heq ▸ (le_abs_self _).trans (le_csSup hba ⟨x, hx, rfl⟩))
    _ ≤ 6 * gamma2 T d := hle_abs

/-- Direct corollary for any subset `T` of a second-countable topological space `X` (e.g.
`EuclideanSpace ℝ ι`): `SeparableSpace T` is inferred automatically. -/
theorem integral_sSup_abs_sub_le_six_mul_gamma2_of_secondCountable [TopologicalSpace X]
    [SecondCountableTopology X] [IsProbabilityMeasure μ] (hx₀ : x₀ ∈ T)
    (hmeas : ∀ x ∈ T, AEMeasurable (V x) μ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun x ↦ V x ω) T)
    (htail : HasSubgaussianTailOn μ V T d 2) (hfin : ennrealGamma2 T d ≠ ⊤) :
    (∀ᵐ ω ∂μ, BddAbove ((fun x ↦ |V x ω - V x₀ ω|) '' T)) ∧
      Integrable (fun ω ↦ sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T)) μ ∧
      ∫ ω, sSup ((fun x ↦ |V x ω - V x₀ ω|) '' T) ∂μ ≤ 6 * gamma2 T d :=
  integral_sSup_abs_sub_le_six_mul_gamma2_of_separable hx₀ hmeas hcont htail hfin

end SeparableChaining

/-! ### 5. Non-Vacuity Witness -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 2 → Bool` under uniform Rademacher measure:
`V 0 σ = 0`, `V 1 σ = sign (σ 0)` satisfies `HasSubgaussianTailOn` with `pref = 2` and metric
`d x y = if x = y then 0 else 1`, with `0 < gamma2 Set.univ d`, `∫ |V 1 - V 0| = 1`, and
`1 ≤ 6 * gamma2 Set.univ d`. -/
theorem exists_rademacher_fin_two_chaining_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (V : Fin 2 → (Fin 2 → Bool) → ℝ) (d : Fin 2 → Fin 2 → ℝ),
      HasSubgaussianTailOn μ V Set.univ d 2 ∧
      0 < gamma2 (Set.univ : Set (Fin 2)) d ∧
      0 < ∫ σ, (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
          (fun x ↦ |V x σ - V 0 σ|) ∂μ ∧
      ∫ σ, (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
          (fun x ↦ |V x σ - V 0 σ|) ∂μ ≤ 6 * gamma2 (Set.univ : Set (Fin 2)) d := by
  let μ : Measure (Fin 2 → Bool) :=
    (2 ^ Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ • Measure.count
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    convert ENNReal.inv_mul_cancel (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num) <;>
      norm_num⟩
  let a : Fin 2 → Fin 2 → ℝ := fun k x ↦ if k = 0 ∧ x = 1 then 1 else 0
  let V : Fin 2 → (Fin 2 → Bool) → ℝ := fun x σ ↦
    ∑ k : Fin 2, (if σ k then (1 : ℝ) else -1) * a k x
  let d : Fin 2 → Fin 2 → ℝ := fun x y ↦ Real.sqrt (∑ k : Fin 2, (a k x - a k y) ^ 2)
  have htail : HasSubgaussianTailOn μ V Set.univ d 2 :=
    hasSubgaussianTailOn_uniformBool_rademacher a
  have hd_eq : ∀ x y : Fin 2, d x y = if x = y then 0 else 1 := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> simp [d, a, Fin.sum_univ_two]
  have hd_pqm : IsPseudoQuasiMetric d 1 :=
    ⟨le_rfl, fun _ _ ↦ Real.sqrt_nonneg _, fun _ ↦ by simp [hd_eq],
      fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [hd_eq],
      fun x y z ↦ by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [hd_eq]⟩
  have hfin : ennrealGamma2 (Set.univ : Set (Fin 2)) d ≠ ⊤ :=
    (hd_pqm.ennrealGamma2_lt_top_of_finite Set.finite_univ).ne
  have hgam_pos : 0 < gamma2 (Set.univ : Set (Fin 2)) d := by
    have h1 : (1 : ℝ≥0∞) ≤ quasiEDiam d (Set.univ : Set (Fin 2)) := by
      simpa [hd_eq] using ofReal_le_quasiEDiam (d := d) (A := (Set.univ : Set (Fin 2)))
        (Set.mem_univ (0 : Fin 2)) (Set.mem_univ (1 : Fin 2))
    have h3 := ENNReal.toReal_mono hfin (h1.trans (quasiEDiam_le_ennrealGamma2 _ d))
    rw [ENNReal.toReal_one, ← gamma2_def] at h3; linarith
  have hsup_one : ∀ σ : Fin 2 → Bool,
      (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
        (fun x ↦ |V x σ - V 0 σ|) = 1 := fun σ ↦ by
    have hV0 : V 0 σ = 0 := by simp [V, a, Fin.sum_univ_two]
    have hV1 : |V 1 σ| = 1 := by simp only [V, a, Fin.sum_univ_two]; cases σ 0 <;> norm_num
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ by fin_cases x <;> simp [hV0, hV1]) ?_
    simp [hV0, hV1]
  have hint_one : ∫ σ, (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
      (fun x ↦ |V x σ - V 0 σ|) ∂μ = 1 := by simp [hsup_one, probReal_univ]
  have hchain := integral_sup'_abs_sub_le_six_mul_gamma2 (μ := μ)
    (F := (Finset.univ : Finset (Fin 2))) Finset.univ_nonempty (Finset.mem_univ (0 : Fin 2))
    (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (by simpa [Finset.coe_univ] using htail) (by simpa [Finset.coe_univ] using hfin)
  exact ⟨μ, hμ, V, d, htail, hgam_pos, by rw [hint_one]; norm_num,
    by simpa [Finset.coe_univ] using hchain⟩

/-- Negative non-tautology witness on `Fin 2 → Bool`: a nontrivial deterministic increment
(`V 0 = 0`, `V 1 = 1`) fails `HasSubgaussianTailOn` with respect to the zero distance `d = 0`
at `pref = 2` (at `u = 2`, `μ.real univ = 1 > 2 * exp (-2)`). -/
theorem not_hasSubgaussianTailOn_fin_two :
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (V : Fin 2 → (Fin 2 → Bool) → ℝ) (d : Fin 2 → Fin 2 → ℝ),
      ¬ HasSubgaussianTailOn μ V Set.univ d 2 := by
  let μ : Measure (Fin 2 → Bool) :=
    (2 ^ Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ • Measure.count
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    convert ENNReal.inv_mul_cancel (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num) <;>
      norm_num⟩
  let V : Fin 2 → (Fin 2 → Bool) → ℝ := fun x _ ↦ if x = 0 then 0 else 1
  refine ⟨μ, hμ, V, fun _ _ ↦ 0, fun h ↦ ?_⟩
  have h1 := h (1 : Fin 2) (Set.mem_univ _) (0 : Fin 2) (Set.mem_univ _) 2 (by norm_num)
  have hset : {ω : Fin 2 → Bool | (2 : ℝ) * 0 < |V 1 ω - V 0 ω|} = Set.univ := by
    ext ω; simp [V]
  rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one] at h1
  have hexp : Real.exp (-(2 : ℝ) ^ 2 / 2) < 1 / 2 := by
    rw [show -(2 : ℝ) ^ 2 / 2 = -(2 : ℝ) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  linarith

end Witnesses

end ProbabilityTheory
