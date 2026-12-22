module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second Mean Value Theorems for Interval Integrals (Bonnet and Du Bois–Reymond)

This module complements Mathlib's closed-interval nonnegative Bonnet theorems
(`exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn` and
`exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn`) with monotone/antitone weight
integrability, Du Bois–Reymond second mean value theorems on closed intervals `[a, b]` (scalar
and vector-valued, without sign assumptions), closed- and open-interval unimodal (two-half)
Bonnet theorems, strict open-interval Bonnet and Du Bois–Reymond theorems on `Set.Ioo a b`
(without any sign assumption on `g`), and non-vacuity / sharpness witnesses on `[0, 1]`.

## Main declarations

- `IntervalIntegrable.monotoneOn_smul`, `IntervalIntegrable.antitoneOn_smul`,
  `IntervalIntegrable.monotoneOn_mul`, `IntervalIntegrable.antitoneOn_mul`:
  interval integrability of products with monotone or antitone scalar weights.
- `intervalIntegral.exists_Icc_integral_mul_eq_of_monotoneOn`,
  `intervalIntegral.exists_Icc_integral_mul_eq_of_antitoneOn`:
  Du Bois–Reymond second mean value theorem on `[a, b]` without sign assumptions.
- `intervalIntegral.exists_Icc_norm_integral_smul_le_of_monotoneOn`,
  `intervalIntegral.exists_Icc_norm_integral_smul_le_of_antitoneOn`:
  vector-valued Du Bois–Reymond norm inequalities on `[a, b]`.
- `intervalIntegral.exists_Icc_integral_mul_eq_of_monotoneOn_antitoneOn`:
  closed-interval unimodal Bonnet theorem on `[a, c] ∪ [c, b]`.
- `intervalIntegral.exists_Ioo_integral_mul_eq_of_antitoneOn_nonneg`,
  `intervalIntegral.exists_Ioo_integral_mul_eq_of_monotoneOn_nonneg`:
  strict open-interval Bonnet second mean value theorem on `(a, b)`.
- `intervalIntegral.exists_Ioo_integral_mul_eq_of_monotoneOn`,
  `intervalIntegral.exists_Ioo_integral_mul_eq_of_antitoneOn`:
  strict open-interval Du Bois–Reymond second mean value theorem on `(a, b)`.
- `intervalIntegral.exists_Ioo_integral_mul_eq_of_monotoneOn_antitoneOn`:
  strict open-interval unimodal Bonnet theorem on `(a, c) × (c, b)`.
- `intervalIntegral.exists_Ioo_integral_mul_eq_witness_linear`,
  `intervalIntegral.not_exists_Ioo_integral_mul_eq_const_one`,
  `intervalIntegral.not_exists_Ioo_integral_mul_eq_of_discontinuous_left`,
  `intervalIntegral.not_exists_Ioo_integral_mul_eq_of_discontinuous_right`,
  `intervalIntegral.not_exists_Ioo_integral_mul_eq_of_neg_endpoint`:
  positive witness and hypothesis-sharpness counterexamples on `[0, 1]`.

## References

* Ismail Huseynov, Arzu Ahmadova, Agamirza E. Bashirov, *Partially Exact Controllability of
  Semilinear Heat Exchanger Systems*, arXiv:2601.09486 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval Topology

/-! ### Monotone and antitone scalar weights -/

namespace IntervalIntegrable

section MonotoneWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure ℝ} {f : ℝ → ℝ} {g : ℝ → E} {a b : ℝ}

/-- Scalar-multiplying an interval-integrable function `g` by a real-valued function `f` that is
monotone on `uIcc a b` yields an interval-integrable function on `a..b`. -/
theorem monotoneOn_smul (hg : IntervalIntegrable g μ a b) (hf : MonotoneOn f (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f x • g x) μ a b := by
  have hf_lp : MemLp f ⊤ (μ.restrict (uIoc a b)) :=
    (hf.memLp_top (isLeast_Icc min_le_max) (isGreatest_Icc min_le_max)
      measurableSet_uIcc).mono_measure (Measure.restrict_mono_set μ uIoc_subset_uIcc)
  exact intervalIntegrable_iff.2 (hg.def'.smul_of_top_right hf_lp)

/-- Scalar-multiplying an interval-integrable function `g` by a real-valued function `f` that is
antitone on `uIcc a b` yields an interval-integrable function on `a..b`. -/
theorem antitoneOn_smul (hg : IntervalIntegrable g μ a b) (hf : AntitoneOn f (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f x • g x) μ a b := by
  have hf_lp : MemLp f ⊤ (μ.restrict (uIoc a b)) :=
    (hf.memLp_top (isLeast_Icc min_le_max) (isGreatest_Icc min_le_max)
      measurableSet_uIcc).mono_measure (Measure.restrict_mono_set μ uIoc_subset_uIcc)
  exact intervalIntegrable_iff.2 (hg.def'.smul_of_top_right hf_lp)

/-- Multiplying a real-valued interval-integrable function `g` by a function `f` that is monotone
on `uIcc a b` yields an interval-integrable function on `a..b`. -/
theorem monotoneOn_mul {g : ℝ → ℝ} (hg : IntervalIntegrable g μ a b)
    (hf : MonotoneOn f (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f x * g x) μ a b :=
  hg.monotoneOn_smul hf

/-- Multiplying a real-valued interval-integrable function `g` by a function `f` that is antitone
on `uIcc a b` yields an interval-integrable function on `a..b`. -/
theorem antitoneOn_mul {g : ℝ → ℝ} (hg : IntervalIntegrable g μ a b)
    (hf : AntitoneOn f (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f x * g x) μ a b :=
  hg.antitoneOn_smul hf

end MonotoneWeight

end IntervalIntegrable

namespace intervalIntegral

/-! ### Closed-interval Du Bois–Reymond and unimodal Bonnet theorems -/

section DuBoisReymond

variable {a b c : ℝ} {f g : ℝ → ℝ}

/-- Helper converting a shifted Bonnet identity on `f - f a` into the two-term Du Bois–Reymond
identity for any `ξ ∈ Icc a b`. -/
private lemma integral_mul_eq_of_shifted_bonnet
    (hab : a ≤ b) (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b)
    (hg : IntervalIntegrable g volume a b) {ξ : ℝ} (hξ : ξ ∈ Icc a b)
    (hshift : ∫ x in a..b, (f x - f a) * g x = (f b - f a) * ∫ x in ξ..b, g x) :
    ∫ x in a..b, f x * g x = f a * (∫ x in a..ξ, g x) + f b * ∫ x in ξ..b, g x := by
  have hg_aξ : IntervalIntegrable g volume a ξ :=
    hg.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hab]))
  have hg_ξb : IntervalIntegrable g volume ξ b :=
    hg.mono_set (uIcc_subset_uIcc_right (by rwa [uIcc_of_le hab]))
  have hsub : ∫ x in a..b, (f x - f a) * g x =
      (∫ x in a..b, f x * g x) - f a * ∫ x in a..b, g x := by
    simp_rw [sub_mul]
    rw [integral_sub hfg (hg.const_mul (f a)), integral_const_mul]
  have hsplit : ∫ x in a..b, g x = (∫ x in a..ξ, g x) + ∫ x in ξ..b, g x :=
    (integral_add_adjacent_intervals hg_aξ hg_ξb).symm
  rw [hsub, hsplit, mul_add, sub_mul] at hshift
  linarith

/-- **Du Bois–Reymond second mean value theorem for interval integrals** with a monotone weight
(without sign hypotheses on `f` or `g`). -/
theorem exists_Icc_integral_mul_eq_of_monotoneOn
    (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Icc a b,
      ∫ x in a..b, f x * g x = f a * (∫ x in a..ξ, g x) + f b * ∫ x in ξ..b, g x := by
  have hf' : MonotoneOn (fun x ↦ f x - f a) (Icc a b) :=
    fun x hx y hy hxy ↦ sub_le_sub_right (hf hx hy hxy) (f a)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    hab (sub_self (f a)).ge hf' hg
  exact ⟨ξ, hξ, integral_mul_eq_of_shifted_bonnet hab
    (hg.monotoneOn_mul (by rwa [uIcc_of_le hab])) hg hξ hξ_eq⟩

/-- **Du Bois–Reymond second mean value theorem for interval integrals** with an antitone weight
(without sign hypotheses on `f` or `g`). -/
theorem exists_Icc_integral_mul_eq_of_antitoneOn
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Icc a b,
      ∫ x in a..b, f x * g x = f a * (∫ x in a..ξ, g x) + f b * ∫ x in ξ..b, g x := by
  have hf_neg : MonotoneOn (fun x ↦ -f x) (Icc a b) :=
    fun x hx y hy hxy ↦ neg_le_neg (hf hx hy hxy)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_Icc_integral_mul_eq_of_monotoneOn hab hf_neg hg
  refine ⟨ξ, hξ, ?_⟩
  have hlhs : ∫ x in a..b, -f x * g x = -∫ x in a..b, f x * g x := by
    simp_rw [neg_mul]
    exact integral_neg
  rw [hlhs, neg_mul, neg_mul] at hξ_eq
  linarith

section VectorDuBoisReymond

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E}

private theorem exists_Icc_norm_integral_smul_le_of_scalar
    (hab : a ≤ b)
    (hfg : IntervalIntegrable (fun x ↦ f x • v x) volume a b)
    (hv : IntervalIntegrable v volume a b)
    (hscalar : ∀ L : StrongDual ℝ E,
      ∃ ξ ∈ Icc a b,
        ∫ x in a..b, f x * L (v x) =
          f a * (∫ x in a..ξ, L (v x)) + f b * ∫ x in ξ..b, L (v x)) :
    ∃ ξ ∈ Icc a b,
      ‖∫ x in a..b, f x • v x‖ ≤ |f a| * ‖∫ x in a..ξ, v x‖ + |f b| * ‖∫ x in ξ..b, v x‖ := by
  by_cases hE : CompleteSpace E
  swap
  · exact ⟨a, ⟨le_rfl, hab⟩, by simp [intervalIntegral, integral_of_not_completeSpace hE]⟩
  obtain ⟨L, hL_norm, hLI⟩ := exists_dual_vector'' ℝ (∫ x in a..b, f x • v x)
  obtain ⟨ξ, hξ, hξ_eq⟩ := hscalar L
  refine ⟨ξ, hξ, ?_⟩
  have hv_aξ : IntervalIntegrable v volume a ξ :=
    hv.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hab]))
  have hv_ξb : IntervalIntegrable v volume ξ b :=
    hv.mono_set (uIcc_subset_uIcc_right (by rwa [uIcc_of_le hab]))
  have hbound : ∀ (c : ℝ) (w : E), c * L w ≤ |c| * ‖w‖ := fun c w ↦
    calc c * L w
        ≤ |c * L w| := le_abs_self _
      _ = |c| * |L w| := abs_mul _ _
      _ ≤ |c| * ‖w‖ := mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using L.le_of_opNorm_le hL_norm w) (abs_nonneg _)
  calc ‖∫ x in a..b, f x • v x‖
      = L (∫ x in a..b, f x • v x) := hLI.symm
    _ = ∫ x in a..b, f x * L (v x) := by
        rw [← L.intervalIntegral_comp_comm hfg]
        simp
    _ = f a * (∫ x in a..ξ, L (v x)) + f b * ∫ x in ξ..b, L (v x) := hξ_eq
    _ = f a * L (∫ x in a..ξ, v x) + f b * L (∫ x in ξ..b, v x) := by
        rw [← L.intervalIntegral_comp_comm hv_aξ, ← L.intervalIntegral_comp_comm hv_ξb]
    _ ≤ |f a| * ‖∫ x in a..ξ, v x‖ + |f b| * ‖∫ x in ξ..b, v x‖ :=
        add_le_add (hbound _ _) (hbound _ _)

/-- Vector-valued Du Bois–Reymond norm inequality for interval integrals with a monotone scalar
weight `f` (without sign assumptions on `f`). -/
theorem exists_Icc_norm_integral_smul_le_of_monotoneOn
    (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) (hv : IntervalIntegrable v volume a b) :
    ∃ ξ ∈ Icc a b,
      ‖∫ x in a..b, f x • v x‖ ≤ |f a| * ‖∫ x in a..ξ, v x‖ + |f b| * ‖∫ x in ξ..b, v x‖ :=
  exists_Icc_norm_integral_smul_le_of_scalar hab
    (hv.monotoneOn_smul (by rwa [uIcc_of_le hab])) hv
    (fun L ↦ exists_Icc_integral_mul_eq_of_monotoneOn hab hf
      (intervalIntegrable_iff.2 (L.integrable_comp hv.def')))

/-- Vector-valued Du Bois–Reymond norm inequality for interval integrals with an antitone scalar
weight `f` (without sign assumptions on `f`). -/
theorem exists_Icc_norm_integral_smul_le_of_antitoneOn
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) (hv : IntervalIntegrable v volume a b) :
    ∃ ξ ∈ Icc a b,
      ‖∫ x in a..b, f x • v x‖ ≤ |f a| * ‖∫ x in a..ξ, v x‖ + |f b| * ‖∫ x in ξ..b, v x‖ :=
  exists_Icc_norm_integral_smul_le_of_scalar hab
    (hv.antitoneOn_smul (by rwa [uIcc_of_le hab])) hv
    (fun L ↦ exists_Icc_integral_mul_eq_of_antitoneOn hab hf
      (intervalIntegrable_iff.2 (L.integrable_comp hv.def')))

end VectorDuBoisReymond

/-- Closed-interval unimodal (two-half) Bonnet second mean value theorem: if `a ≤ c ≤ b` and `f`
is nonnegative, monotone on `[a, c]`, and antitone on `[c, b]`, then for any interval-integrable
`g` on `[a, b]` there exist `ξ ∈ [a, c]` and `η ∈ [c, b]` such that
`∫ x in a..b, f x * g x = f c * ∫ x in ξ..η, g x`. -/
theorem exists_Icc_integral_mul_eq_of_monotoneOn_antitoneOn
    (hac : a ≤ c) (hcb : c ≤ b)
    (hf_mono : MonotoneOn f (Icc a c)) (hf_anti : AntitoneOn f (Icc c b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Icc a c, ∃ η ∈ Icc c b, ∫ x in a..b, f x * g x = f c * ∫ x in ξ..η, g x := by
  have hc_mem : c ∈ uIcc a b := by rw [uIcc_of_le (hac.trans hcb)]; exact ⟨hac, hcb⟩
  have hg_ac : IntervalIntegrable g volume a c := hg.mono_set (uIcc_subset_uIcc_left hc_mem)
  have hg_cb : IntervalIntegrable g volume c b := hg.mono_set (uIcc_subset_uIcc_right hc_mem)
  obtain ⟨ξ, hξ, hξ_eq⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hac hfa hf_mono hg_ac
  obtain ⟨η, hη, hη_eq⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hcb hfb hf_anti hg_cb
  refine ⟨ξ, hξ, η, hη, ?_⟩
  have hfg_ac := hg_ac.monotoneOn_mul (by rwa [uIcc_of_le hac])
  have hfg_cb := hg_cb.antitoneOn_mul (by rwa [uIcc_of_le hcb])
  have hg_ξc := hg_ac.mono_set (uIcc_subset_uIcc_right (by rwa [uIcc_of_le hac]))
  have hg_cη := hg_cb.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hcb]))
  rw [← integral_add_adjacent_intervals hfg_ac hfg_cb, hξ_eq, hη_eq, ← mul_add,
    integral_add_adjacent_intervals hg_ξc hg_cη]

end DuBoisReymond

/-! ### Strict open-interval Bonnet, Du Bois–Reymond, and unimodal theorems -/

section StrictOpen

variable {a b c : ℝ} {f g : ℝ → ℝ}

private lemma exists_Ioo_lt_of_continuousWithinAt_left
    (hab : a < b) {r : ℝ} (hr : r < f a) (hca : ContinuousWithinAt f (Icc a b) a) :
    ∃ δ ∈ Ioo a b, r < f δ := by
  have hmem : {x | r < f x} ∈ 𝓝[Ioo a b] a :=
    nhdsWithin_mono a Ioo_subset_Icc_self (hca.eventually (Ioi_mem_nhds hr))
  have hne : (𝓝[Ioo a b] a).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
    exact left_mem_Icc.mpr hab.le
  obtain ⟨δ, hδ_lt, hδ_Ioo⟩ := hne.nonempty_of_mem (Filter.inter_mem hmem self_mem_nhdsWithin)
  exact ⟨δ, hδ_Ioo, hδ_lt⟩

private lemma exists_Ioo_gt_of_continuousWithinAt_right
    (hab : a < b) {r : ℝ} (hr : f b < r) (hcb : ContinuousWithinAt f (Icc a b) b) :
    ∃ δ ∈ Ioo a b, f δ < r := by
  have hmem : {x | f x < r} ∈ 𝓝[Ioo a b] b :=
    nhdsWithin_mono b Ioo_subset_Icc_self (hcb.eventually (Iio_mem_nhds hr))
  have hne : (𝓝[Ioo a b] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
    exact right_mem_Icc.mpr hab.le
  obtain ⟨δ, hδ_lt, hδ_Ioo⟩ := hne.nonempty_of_mem (Filter.inter_mem hmem self_mem_nhdsWithin)
  exact ⟨δ, hδ_Ioo, hδ_lt⟩

private lemma exists_Ioo_eq_zero_of_integral_eq_zero
    {l u : ℝ} {h : ℝ → ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hh_int : IntervalIntegrable h volume 0 u)
    (hh_nonneg : ∀ r ∈ Icc 0 u, 0 ≤ h r)
    (hh_zero : ∫ r in (0 : ℝ)..u, h r = 0) :
    ∃ r ∈ Ioo l u, h r = 0 := by
  have hu : 0 ≤ u := (hl.trans_lt hlu).le
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 u)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hh_nonneg r (Ioc_subset_Icc_self hr)
  have hint_on : IntegrableOn h (Ioc 0 u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp hh_int
  have hae : h =ᵐ[volume.restrict (Ioc 0 u)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hint_on).1
      (by rwa [← intervalIntegral.integral_of_le hu])
  have hsub : Ioo l u ⊆ Ioc 0 u := fun r hr ↦ ⟨hl.trans_lt hr.1, hr.2.le⟩
  have hne_ae : (ae (volume.restrict (Ioo l u))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)).ne'
  obtain ⟨r, hr_zero, hr_mem⟩ :=
    ((ae_restrict_of_ae_restrict_of_subset hsub hae).and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨r, hr_mem, hr_zero⟩

/-- **Strict open-interval Bonnet second mean value theorem** with a nonnegative antitone weight:
if `a < b`, `f` is antitone on `[a, b]` with `0 ≤ f b < f a` and continuous within `[a, b]` at
both endpoints `a` and `b`, and `g` is interval-integrable on `[a, b]` (with no sign assumption on
`g`), then there exists `ξ ∈ Set.Ioo a b` such that
`∫ x in a..b, f x * g x = f a * ∫ x in a..ξ, g x`. -/
theorem exists_Ioo_integral_mul_eq_of_antitoneOn_nonneg
    (hab : a < b) (hf_anti : AntitoneOn f (Icc a b))
    (hfb : 0 ≤ f b) (hflt : f b < f a)
    (hca : ContinuousWithinAt f (Icc a b) a)
    (hcb : ContinuousWithinAt f (Icc a b) b)
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Ioo a b, ∫ x in a..b, f x * g x = f a * ∫ x in a..ξ, g x := by
  have hfa : 0 < f a := hfb.trans_lt hflt
  have hsub : Ι a b ⊆ Icc a b := uIcc_of_le hab.le ▸ uIoc_subset_uIcc
  have hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ f x := fun x hx ↦ hfb.trans (hf_anti.mapsTo_Icc hx).1
  let H : ℝ → ℝ := fun r ↦ ∫ x in a..b, ({x | r ≤ f x}.indicator g) x
  have hmeas : NullMeasurableSet {p : ℝ × ℝ | p.2 ≤ f p.1}
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc 0 (f a)))) :=
    nullMeasurableSet_le measurable_snd.aemeasurable
      (aemeasurable_restrict_of_antitoneOn measurableSet_uIoc (hf_anti.mono hsub)).comp_fst
  have : IsFiniteMeasure (volume.restrict (uIoc 0 (f a))) := Real.isFiniteMeasure_restrict_Ioc _ _
  have h_int : Integrable ({p : ℝ × ℝ | p.2 ≤ f p.1}.indicator fun p ↦ g p.1)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc 0 (f a)))) :=
    (hg.def'.comp_fst _).indicator₀ hmeas
  have hlayer : ∀ x ∈ Ι a b,
      f x * g x = ∫ r in (0 : ℝ)..f a, ({y | r ≤ f y}.indicator g) x := fun x hx ↦ by
    have hfx : f x ∈ Icc 0 (f a) := ⟨hf_nonneg x (hsub hx), (hf_anti.mapsTo_Icc (hsub hx)).2⟩
    simpa [Set.indicator_apply] using
      (intervalIntegral.integral_indicator (μ := volume) (f := fun _ ↦ g x) hfx).symm
  have hfub : ∫ x in a..b, f x * g x = ∫ r in (0 : ℝ)..f a, H r := by
    rw [intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_forall_mem measurableSet_uIoc hlayer)]
    refine intervalIntegral_intervalIntegral_swap ?_
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact h_int
  have hH_int : IntervalIntegrable H volume 0 (f a) := by
    rw [intervalIntegrable_iff, IntegrableOn]
    simp_rw [H, intervalIntegral_eq_integral_uIoc]
    exact (h_int.swap.integral_prod_left).const_mul _
  let G : ℝ → ℝ := fun x ↦ ∫ t in a..x, g t
  have hGcont : ContinuousOn G (Icc a b) :=
    uIcc_of_le hab.le ▸ continuousOn_primitive_interval' hg left_mem_uIcc
  obtain ⟨ξmin, hξmin, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hGcont
  obtain ⟨ξmax, hξmax, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hGcont
  let s : ℝ → ℝ := fun r ↦ sSup {x | x ∈ Icc a b ∧ r ≤ f x}
  have hs_props : ∀ r ∈ Icc 0 (f a), s r ∈ Icc a b ∧ H r = G (s r) := fun r hr ↦ by
    let S := {x | x ∈ Icc a b ∧ r ≤ f x}
    have hS : IsLUB S (s r) :=
      isLUB_csSup (s := S) ⟨a, ⟨⟨le_rfl, hab.le⟩, hr.2⟩⟩ ⟨b, fun _ h ↦ h.1.2⟩
    have hc : s r ∈ Icc a b := ⟨hS.1 ⟨⟨le_rfl, hab.le⟩, hr.2⟩, hS.2 fun _ h ↦ h.1.2⟩
    have hc_eq : ({x | r ≤ f x} : Set ℝ) =ᵐ[volume.restrict (Ι a b)] {x | x ≤ s r} := by
      filter_upwards [Measure.ae_ne _ _, ae_restrict_mem measurableSet_uIoc] with x hxne hxI
      have hxIcc := hsub hxI
      constructor <;> intro hx
      · exact hS.1 ⟨hxIcc, hx⟩
      · obtain ⟨y, hy, hxy⟩ := (lt_isLUB_iff hS).1 (lt_of_le_of_ne hx hxne)
        exact hy.2.trans (hf_anti hxIcc hy.1 hxy.le)
    exact ⟨hc, (intervalIntegral.integral_congr_ae_restrict <|
      indicator_ae_eq_of_ae_eq_set hc_eq).trans
      (intervalIntegral.integral_indicator hc)⟩
  have hs_Ioo : ∀ r ∈ Ioo (f b) (f a), s r ∈ Ioo a b := fun r hr ↦ by
    have hS : IsLUB {x | x ∈ Icc a b ∧ r ≤ f x} (s r) :=
      isLUB_csSup ⟨a, ⟨⟨le_rfl, hab.le⟩, hr.2.le⟩⟩ ⟨b, fun _ h ↦ h.1.2⟩
    obtain ⟨δ₁, hδ₁, hδ₁_gt⟩ := exists_Ioo_lt_of_continuousWithinAt_left hab hr.2 hca
    obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := exists_Ioo_gt_of_continuousWithinAt_right hab hr.1 hcb
    refine ⟨hδ₁.1.trans_le (hS.1 ⟨Ioo_subset_Icc_self hδ₁, hδ₁_gt.le⟩), ?_⟩
    exact (hS.2 fun x hx ↦ by
      by_contra hlt; push Not at hlt
      linarith [hx.2, hf_anti (Ioo_subset_Icc_self hδ₂) hx.1 hlt.le]).trans_lt hδ₂.2
  have hH_bounds : ∀ r ∈ Icc 0 (f a), G ξmin ≤ H r ∧ H r ≤ G ξmax := fun r hr ↦ by
    obtain ⟨hc, hHr⟩ := hs_props r hr; rw [hHr]; exact ⟨hmin hc, hmax hc⟩
  let y : ℝ := (∫ x in a..b, f x * g x) / f a
  have hy_eq : f a * y = ∫ x in a..b, f x * g x := mul_div_cancel₀ _ hfa.ne'
  have hy_low : G ξmin ≤ y := by
    rw [le_div_iff₀ hfa, hfub]
    simpa [mul_comm] using intervalIntegral.integral_mono_on hfa.le
      intervalIntegrable_const hH_int fun r hr ↦ (hH_bounds r hr).1
  have hy_high : y ≤ G ξmax := by
    rw [div_le_iff₀ hfa, hfub]
    simpa [mul_comm] using intervalIntegral.integral_mono_on hfa.le
      hH_int intervalIntegrable_const fun r hr ↦ (hH_bounds r hr).2
  rcases eq_or_lt_of_le hy_low with hmin_eq | hmin_lt
  · obtain ⟨r, hr_mem, hr_zero⟩ := exists_Ioo_eq_zero_of_integral_eq_zero hfb hflt
      (hH_int.sub intervalIntegrable_const) (fun r hr ↦ sub_nonneg.mpr (hH_bounds r hr).1)
      (by rw [intervalIntegral.integral_sub hH_int intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← hfub, ← hy_eq, ← hmin_eq]; ring)
    exact ⟨s r, hs_Ioo r hr_mem, by
      have hHr := (hs_props r ⟨hfb.trans hr_mem.1.le, hr_mem.2.le⟩).2
      dsimp only [G] at hHr hr_zero hmin_eq
      rw [← hy_eq, ← hmin_eq, ← sub_eq_zero.mp hr_zero, hHr]⟩
  · rcases eq_or_lt_of_le hy_high with hmax_eq | hmax_lt
    · obtain ⟨r, hr_mem, hr_zero⟩ := exists_Ioo_eq_zero_of_integral_eq_zero hfb hflt
        (intervalIntegrable_const.sub hH_int) (fun r hr ↦ sub_nonneg.mpr (hH_bounds r hr).2)
        (by rw [intervalIntegral.integral_sub intervalIntegrable_const hH_int,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← hfub, ← hy_eq, hmax_eq]; ring)
      exact ⟨s r, hs_Ioo r hr_mem, by
        have hHr := (hs_props r ⟨hfb.trans hr_mem.1.le, hr_mem.2.le⟩).2
        dsimp only [G] at hHr hr_zero hmax_eq
        rw [← hy_eq, hmax_eq, sub_eq_zero.mp hr_zero, hHr]⟩
    · rcases lt_trichotomy ξmin ξmax with hlt | heq | hgt
      · obtain ⟨ξ, hξ_Ioo, hGξ⟩ := intermediate_value_Ioo hlt.le
          (hGcont.mono (Icc_subset_Icc hξmin.1 hξmax.2)) ⟨hmin_lt, hmax_lt⟩
        exact ⟨ξ, ⟨hξmin.1.trans_lt hξ_Ioo.1, hξ_Ioo.2.trans_le hξmax.2⟩, by
          dsimp only [G] at hGξ; rw [hGξ, hy_eq]⟩
      · exact absurd (heq ▸ hmin_lt) (not_lt_of_gt hmax_lt)
      · obtain ⟨ξ, hξ_Ioo, hGξ⟩ := intermediate_value_Ioo' hgt.le
          (hGcont.mono (Icc_subset_Icc hξmax.1 hξmin.2)) ⟨hmin_lt, hmax_lt⟩
        exact ⟨ξ, ⟨hξmax.1.trans_lt hξ_Ioo.1, hξ_Ioo.2.trans_le hξmin.2⟩, by
          dsimp only [G] at hGξ; rw [hGξ, hy_eq]⟩

/-- **Strict open-interval Bonnet second mean value theorem** with a nonnegative monotone weight:
if `a < b`, `f` is monotone on `[a, b]` with `0 ≤ f a < f b` and continuous within `[a, b]` at
both endpoints `a` and `b`, and `g` is interval-integrable on `[a, b]` (with no sign assumption on
`g`), then there exists `ξ ∈ Set.Ioo a b` such that
`∫ x in a..b, f x * g x = f b * ∫ x in ξ..b, g x`. -/
theorem exists_Ioo_integral_mul_eq_of_monotoneOn_nonneg
    (hab : a < b) (hf_mono : MonotoneOn f (Icc a b))
    (hfa : 0 ≤ f a) (hflt : f a < f b)
    (hca : ContinuousWithinAt f (Icc a b) a)
    (hcb : ContinuousWithinAt f (Icc a b) b)
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Ioo a b, ∫ x in a..b, f x * g x = f b * ∫ x in ξ..b, g x := by
  have hmaps : MapsTo (fun x : ℝ ↦ -x) (Icc (-b) (-a)) (Icc a b) :=
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hf_anti : AntitoneOn (fun x ↦ f (-x)) (Icc (-b) (-a)) :=
    fun x hx y hy hxy ↦ hf_mono (hmaps hy) (hmaps hx) (neg_le_neg hxy)
  have hca' : ContinuousWithinAt (fun x ↦ f (-x)) (Icc (-b) (-a)) (-b) :=
    (by simpa only [neg_neg] using hcb : ContinuousWithinAt f (Icc a b) (- -b)).comp
      continuous_neg.continuousWithinAt hmaps
  have hcb' : ContinuousWithinAt (fun x ↦ f (-x)) (Icc (-b) (-a)) (-a) :=
    (by simpa only [neg_neg] using hca : ContinuousWithinAt f (Icc a b) (- -a)).comp
      continuous_neg.continuousWithinAt hmaps
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_Ioo_integral_mul_eq_of_antitoneOn_nonneg
    (f := fun x ↦ f (-x)) (g := fun x ↦ g (-x))
    (neg_lt_neg hab) hf_anti (by simpa) (by simpa) hca' hcb'
    ((IntervalIntegrable.iff_comp_neg).mp hg.symm)
  refine ⟨-ξ, ⟨by linarith [hξ_mem.2], by linarith [hξ_mem.1]⟩, ?_⟩
  simpa using (intervalIntegral.integral_comp_neg (fun x ↦ f (-x) * g (-x))).trans hξ

/-- **Strict open-interval Du Bois–Reymond second mean value theorem** with a monotone weight
(without sign assumptions on `f` or `g`). -/
theorem exists_Ioo_integral_mul_eq_of_monotoneOn
    (hab : a < b) (hf_mono : MonotoneOn f (Icc a b))
    (hflt : f a < f b)
    (hca : ContinuousWithinAt f (Icc a b) a)
    (hcb : ContinuousWithinAt f (Icc a b) b)
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Ioo a b,
      ∫ x in a..b, f x * g x = f a * (∫ x in a..ξ, g x) + f b * ∫ x in ξ..b, g x := by
  have hf' : MonotoneOn (fun x ↦ f x - f a) (Icc a b) :=
    fun x hx y hy hxy ↦ sub_le_sub_right (hf_mono hx hy hxy) (f a)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_Ioo_integral_mul_eq_of_monotoneOn_nonneg
    hab hf' (sub_self (f a)).ge (by linarith)
    (hca.sub continuousWithinAt_const) (hcb.sub continuousWithinAt_const) hg
  exact ⟨ξ, hξ, integral_mul_eq_of_shifted_bonnet hab.le
    (hg.monotoneOn_mul (by rwa [uIcc_of_le hab.le])) hg (Ioo_subset_Icc_self hξ) hξ_eq⟩

/-- **Strict open-interval Du Bois–Reymond second mean value theorem** with an antitone weight
(without sign assumptions on `f` or `g`). -/
theorem exists_Ioo_integral_mul_eq_of_antitoneOn
    (hab : a < b) (hf_anti : AntitoneOn f (Icc a b))
    (hflt : f b < f a)
    (hca : ContinuousWithinAt f (Icc a b) a)
    (hcb : ContinuousWithinAt f (Icc a b) b)
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Ioo a b,
      ∫ x in a..b, f x * g x = f a * (∫ x in a..ξ, g x) + f b * ∫ x in ξ..b, g x := by
  have hf_neg : MonotoneOn (fun x ↦ -f x) (Icc a b) :=
    fun x hx y hy hxy ↦ neg_le_neg (hf_anti hx hy hxy)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_Ioo_integral_mul_eq_of_monotoneOn
    hab hf_neg (neg_lt_neg hflt) hca.neg hcb.neg hg
  refine ⟨ξ, hξ, ?_⟩
  have hlhs : ∫ x in a..b, -f x * g x = -∫ x in a..b, f x * g x := by
    simp_rw [neg_mul]
    exact integral_neg
  rw [hlhs, neg_mul, neg_mul] at hξ_eq
  linarith

/-- **Strict open-interval unimodal (two-half) Bonnet second mean value theorem**: if `a < c < b`,
`f` is monotone on `[a, c]` with `0 ≤ f a < f c`, antitone on `[c, b]` with `0 ≤ f b < f c`, and
continuous within `[a, b]` at `a`, `c`, and `b`, then for any interval-integrable `g` on `[a, b]`
(with no sign assumption on `g`) there exist `ξ ∈ Set.Ioo a c` and `η ∈ Set.Ioo c b` such that
`∫ x in a..b, f x * g x = f c * ∫ x in ξ..η, g x`. -/
theorem exists_Ioo_integral_mul_eq_of_monotoneOn_antitoneOn
    (hac : a < c) (hcb : c < b)
    (hf_mono : MonotoneOn f (Icc a c)) (hf_anti : AntitoneOn f (Icc c b))
    (hfa : 0 ≤ f a) (hfac : f a < f c) (hfb : 0 ≤ f b) (hfbc : f b < f c)
    (hca : ContinuousWithinAt f (Icc a b) a)
    (hcc : ContinuousWithinAt f (Icc a b) c)
    (hcb_cont : ContinuousWithinAt f (Icc a b) b)
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Ioo a c, ∃ η ∈ Ioo c b, ∫ x in a..b, f x * g x = f c * ∫ x in ξ..η, g x := by
  have hc_mem : c ∈ uIcc a b := by rw [uIcc_of_le (hac.trans hcb).le]; exact ⟨hac.le, hcb.le⟩
  have hg_ac : IntervalIntegrable g volume a c := hg.mono_set (uIcc_subset_uIcc_left hc_mem)
  have hg_cb : IntervalIntegrable g volume c b := hg.mono_set (uIcc_subset_uIcc_right hc_mem)
  have hsub_ac : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb.le
  have hsub_cb : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_Ioo_integral_mul_eq_of_monotoneOn_nonneg
    hac hf_mono hfa hfac (hca.mono hsub_ac) (hcc.mono hsub_ac) hg_ac
  obtain ⟨η, hη, hη_eq⟩ := exists_Ioo_integral_mul_eq_of_antitoneOn_nonneg
    hcb hf_anti hfb hfbc (hcc.mono hsub_cb) (hcb_cont.mono hsub_cb) hg_cb
  refine ⟨ξ, hξ, η, hη, ?_⟩
  have hfg_ac := hg_ac.monotoneOn_mul (by rwa [uIcc_of_le hac.le])
  have hfg_cb := hg_cb.antitoneOn_mul (by rwa [uIcc_of_le hcb.le])
  have hg_ξc := hg_ac.mono_set
    (uIcc_subset_uIcc_right (by rw [uIcc_of_le hac.le]; exact Ioo_subset_Icc_self hξ))
  have hg_cη := hg_cb.mono_set
    (uIcc_subset_uIcc_left (by rw [uIcc_of_le hcb.le]; exact Ioo_subset_Icc_self hη))
  rw [← integral_add_adjacent_intervals hfg_ac hfg_cb, hξ_eq, hη_eq, ← mul_add,
    integral_add_adjacent_intervals hg_ξc hg_cη]

end StrictOpen

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness for the strict open-interval Bonnet theorem on `[0, 1]`: for
`f(x) = x` and `g(x) = 1`, the interior point `ξ = 1 / 2 ∈ (0, 1)` satisfies
`∫ x in 0..1, x * 1 = 1 * ∫ _ in (1/2)..1, 1`. -/
theorem exists_Ioo_integral_mul_eq_witness_linear :
    ∃ ξ ∈ Ioo (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..1, x * 1 = (1 : ℝ) * ∫ _ in ξ..1, (1 : ℝ) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp [integral_id]
  norm_num

/-- Sharpness counterexample (strict endpoint monotonicity `f a < f b` is essential): for the
constant weight `f(x) = 1` and `g(x) = 1` on `[0, 1]`, there is no `ξ ∈ (0, 1)` with
`∫ _ in 0..1, 1 * 1 = 1 * ∫ _ in ξ..1, 1`. -/
theorem not_exists_Ioo_integral_mul_eq_const_one :
    ¬ ∃ ξ ∈ Ioo (0 : ℝ) 1,
      ∫ _ in (0 : ℝ)..1, (1 : ℝ) * 1 = (1 : ℝ) * ∫ _ in ξ..1, (1 : ℝ) := by
  rintro ⟨ξ, hξ, heq⟩
  simp only [mul_one, integral_const, smul_eq_mul, one_mul, sub_zero] at heq
  linarith [hξ.1]

/-- Sharpness counterexample (continuity within `[a, b]` at `a` is essential): the monotone weight
`f(x) = if x = 0 then 0 else 1` on `[0, 1]` satisfies `0 ≤ f 0 < f 1` and is continuous within
`[0, 1]` at `1`, yet admits no `ξ ∈ (0, 1)` satisfying the strict open-interval Bonnet identity
against `g = 1`. -/
theorem not_exists_Ioo_integral_mul_eq_of_discontinuous_left :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
    MonotoneOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧ ContinuousWithinAt f (Icc 0 1) 1 ∧
      ¬ ∃ ξ ∈ Ioo (0 : ℝ) 1,
        ∫ x in (0 : ℝ)..1, f x * 1 = f 1 * ∫ _ in ξ..1, (1 : ℝ) := by
  intro f
  have hmono : MonotoneOn f (Icc 0 1) := fun x hx y _ hxy ↦ by
    dsimp only [f]; split_ifs <;> grind
  have hcont1 : ContinuousWithinAt f (Icc 0 1) 1 := by
    refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ (by simp [f])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with x hx
    simp [f, ne_of_gt hx]
  refine ⟨hmono, by simp [f], by simp [f], hcont1, ?_⟩
  rintro ⟨ξ, hξ, heq⟩
  have hint : ∫ x in (0 : ℝ)..1, f x * 1 = 1 := by
    have hcongr : ∀ x ∈ Ioc (0 : ℝ) 1, f x * 1 = 1 := fun x hx ↦ by simp [f, ne_of_gt hx.1]
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hcongr]
    simp
  rw [hint] at heq
  simp only [f, one_ne_zero, ↓reduceIte, one_mul, integral_const, smul_eq_mul, mul_one] at heq
  linarith [hξ.1]

/-- Sharpness counterexample (continuity within `[a, b]` at `b` is essential): the monotone weight
`f(x) = if x = 1 then 1 else 0` on `[0, 1]` satisfies `0 ≤ f 0 < f 1` and is continuous within
`[0, 1]` at `0`, yet admits no `ξ ∈ (0, 1)` satisfying the strict open-interval Bonnet identity
against `g = 1`. -/
theorem not_exists_Ioo_integral_mul_eq_of_discontinuous_right :
    let f : ℝ → ℝ := fun x ↦ if x = 1 then 1 else 0
    MonotoneOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧ ContinuousWithinAt f (Icc 0 1) 0 ∧
      ¬ ∃ ξ ∈ Ioo (0 : ℝ) 1,
        ∫ x in (0 : ℝ)..1, f x * 1 = f 1 * ∫ _ in ξ..1, (1 : ℝ) := by
  intro f
  have hmono : MonotoneOn f (Icc 0 1) := fun _ _ y hy hxy ↦ by
    dsimp only [f]; split_ifs <;> grind
  have hcont0 : ContinuousWithinAt f (Icc 0 1) 0 := by
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [f])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with x hx
    simp [f, ne_of_lt hx]
  refine ⟨hmono, by simp [f], by simp [f], hcont0, ?_⟩
  rintro ⟨ξ, hξ, heq⟩
  have hint : ∫ x in (0 : ℝ)..1, f x * 1 = 0 := by
    have hae : (fun x ↦ f x * 1) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
      filter_upwards [Measure.ae_ne _ (1 : ℝ)] with x hx
      simp [f, hx]
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_congr_ae hae]
    simp
  rw [hint] at heq
  simp only [f, ↓reduceIte, one_mul, integral_const, smul_eq_mul, mul_one] at heq
  linarith [hξ.2]

/-- Sharpness counterexample (nonnegativity `0 ≤ f a` is essential for the one-term Bonnet
identity): the continuous monotone weight `f(x) = 2 * x - 1` on `[0, 1]` satisfies `f 0 < f 1`,
yet admits no `ξ ∈ (0, 1)` with `∫ x in 0..1, f x * 1 = f 1 * ∫ _ in ξ..1, 1` (whereas the
two-term Du Bois–Reymond identity holds at `ξ = 1 / 2`). -/
theorem not_exists_Ioo_integral_mul_eq_of_neg_endpoint :
    let f : ℝ → ℝ := fun x ↦ 2 * x - 1
    MonotoneOn f (Icc 0 1) ∧ ContinuousOn f (Icc 0 1) ∧ f 0 < f 1 ∧
      ¬ ∃ ξ ∈ Ioo (0 : ℝ) 1,
        ∫ x in (0 : ℝ)..1, f x * 1 = f 1 * ∫ _ in ξ..1, (1 : ℝ) := by
  intro f
  refine ⟨fun _ _ _ _ hxy ↦ by dsimp only [f]; linarith,
    (continuous_const.mul continuous_id |>.sub continuous_const).continuousOn,
    by dsimp only [f]; norm_num, ?_⟩
  rintro ⟨ξ, hξ, heq⟩
  have hint : ∫ x in (0 : ℝ)..1, f x * 1 = 0 := by
    dsimp only [f]
    simp_rw [mul_one]
    rw [intervalIntegral.integral_sub (intervalIntegrable_id.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [hint] at heq
  simp only [f, integral_const, smul_eq_mul, mul_one] at heq
  linarith [hξ.2]

end Witnesses

end intervalIntegral
