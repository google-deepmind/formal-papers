module

public import PaperLib.Analysis.NormedSpace.ContractiveProjection
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.MeasureTheory.Function.Lp.Compatible
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Maximal-Support Elements, Restriction Operators, and Weighted Isometries on `Lᵖ`

This module develops four reusable tools for closed subspaces, contractive projections, and
measure-restriction or change-of-density decompositions on Lebesgue spaces `MeasureTheory.Lp`:

1. **Additivity of `‖·‖^p` for a.e.-disjoint `Lᵖ` elements**: for `0 < p < ∞` and `f, g : Lp E p μ`
   satisfying `(f : α → E) x = 0 ∨ (g : α → E) x = 0` `μ`-a.e.,
   `‖f + g‖ ^ p.toReal = ‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal`.
2. **Maximal-support element in a closed subspace of `Lp ℝ p μ`**: on a `σ`-finite measure space
   with `1 ≤ p < ∞`, every norm-closed real linear subspace `S` of `Lp ℝ p μ` admits an element
   `w ∈ S` and a measurable set `A = {x | (w : α → ℝ) x ≠ 0}` such that every `u ∈ S` vanishes
   `μ`-a.e. outside `A`.
3. **Annihilation of contractive projections on disjoint supports**: for `1 < p < ∞`, any
   contractive linear projection `P` on `Lp ℝ p μ` whose range vanishes `μ`-a.e. on `A` must send
   every `f` supported `μ`-a.e. in `A` to `0`.
4. **Restriction and zero-extension operators** `MeasureTheory.Lp.restrictCLM` and
   `MeasureTheory.Lp.extendZeroLI`, and **weighted change-of-density isometric equivalences**
   `MeasureTheory.Lp.withDensityMulLIE` between
   `Lp E p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal))` and `Lp E p μ`, together with a concrete
   nontriviality witness on `(Fin 2, Measure.count)`.

## Main declarations

* `MeasureTheory.Lp.norm_add_rpow_eq_add_of_ae_disjoint`: `p`-power norm additivity under
  `μ`-a.e. disjoint supports (`0 < p < ∞`).
* `MeasureTheory.Lp.exists_maximal_support_of_isClosed`: existence of a maximal-support function
  `w ∈ S` for any norm-closed subspace `S` of `Lp ℝ p μ` (`σ`-finite `μ`, `1 ≤ p < ∞`).
* `MeasureTheory.Lp.eq_zero_of_isContractiveProjection_disjoint_support`: vanishing of `P f`
  when `range P` and `f` have `μ`-a.e. disjoint supports (`1 < p < ∞`).
* `MeasureTheory.Lp.restrictCLM`, `MeasureTheory.Lp.coeFn_restrictCLM`,
  `MeasureTheory.Lp.norm_restrictCLM_le`, `MeasureTheory.Lp.extendZeroLI`,
  `MeasureTheory.Lp.coeFn_extendZeroLI`, `MeasureTheory.Lp.restrictCLM_extendZeroLI`,
  `MeasureTheory.Lp.extendZeroLI_restrictCLM_of_ae_zero`: restriction and isometric zero-extension
  between `Lp E p μ` and `Lp E p (μ.restrict s)`.
* `MeasureTheory.Lp.isFiniteMeasure_withDensity_enorm_rpow`, `MeasureTheory.Lp.withDensityMulLIE`,
  `MeasureTheory.Lp.coeFn_withDensityMulLIE`, `MeasureTheory.Lp.coeFn_withDensityMulLIE_symm`,
  `MeasureTheory.Lp.withDensityMulLIE_const_one`: weighted isometric equivalence for density
  `x ↦ ‖w x‖ₑ ^ p.toReal`.
* `MeasureTheory.Lp.exists_isClosed_maximal_support_count_fin_two`: concrete nontriviality and
  maximal-support witness on `Lp ℝ 2 (Measure.count : Measure (Fin 2))`.

## References

* Arian Bërdëllima, Gabriele Steidl, *On $α$-Firmly Nonexpansive Operators in $r$-Uniformly
  Convex Spaces*, arXiv:2104.05304 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Lp

/-! ### `p`-Power Additivity for A.E.-Disjoint Supports -/

section DisjointSupportNorm

/-- If `f, g : Lp E p μ` (`0 < p < ∞`) have `μ`-almost-everywhere disjoint supports, then
`‖f + g‖ ^ p.toReal = ‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal`. -/
theorem norm_add_rpow_eq_add_of_ae_disjoint {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {f g : Lp E p μ}
    (hdisj : ∀ᵐ x ∂μ, (f : α → E) x = 0 ∨ (g : α → E) x = 0) :
    ‖f + g‖ ^ p.toReal = ‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hf_int : Integrable (fun x ↦ ‖(f : α → E) x‖ ^ p.toReal) μ :=
    (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  have hg_int : Integrable (fun x ↦ ‖(g : α → E) x‖ ^ p.toReal) μ :=
    (Lp.memLp g).integrable_norm_rpow hp0 hp_top
  have hae : (fun x ↦ ‖((f + g : Lp E p μ) : α → E) x‖ ^ p.toReal) =ᵐ[μ]
      fun x ↦ ‖(f : α → E) x‖ ^ p.toReal + ‖(g : α → E) x‖ ^ p.toReal := by
    filter_upwards [Lp.coeFn_add f g, hdisj] with x hadd hfg
    rw [hadd, Pi.add_apply]
    rcases hfg with hfx | hgx
    · simp [hfx, Real.zero_rpow hp_pos.ne']
    · simp [hgx, Real.zero_rpow hp_pos.ne']
  rw [← integral_norm_rpow_eq_norm_rpow hp0 hp_top (f + g),
    ← integral_norm_rpow_eq_norm_rpow hp0 hp_top f,
    ← integral_norm_rpow_eq_norm_rpow hp0 hp_top g,
    integral_congr_ae hae, integral_add hf_int hg_int]

end DisjointSupportNorm

/-! ### Maximal-Support Elements in Closed Subspaces of `Lp ℝ p μ` -/

section MaximalSupport

private lemma exists_pos_lt_ae_ne_zero_union {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsFiniteMeasure μ₀] (hμ₀μ : μ₀ ≪ μ) {p : ℝ≥0∞}
    (u₁ u₂ : Lp ℝ p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (0 : ℝ) ε,
      μ₀ ({x | (u₁ : α → ℝ) x ≠ 0 ∨ (u₂ : α → ℝ) x ≠ 0} ∩
        {x | ((u₁ + t • u₂ : Lp ℝ p μ) : α → ℝ) x = 0}) = 0 := by
  have hu₁ : Measurable (u₁ : α → ℝ) := (Lp.stronglyMeasurable u₁).measurable
  have hu₂ : Measurable (u₂ : α → ℝ) := (Lp.stronglyMeasurable u₂).measurable
  let U : Set α := {x | (u₁ : α → ℝ) x ≠ 0 ∨ (u₂ : α → ℝ) x ≠ 0}
  let E : ℝ → Set α := fun t ↦ U ∩ {x | (u₁ : α → ℝ) x + t * (u₂ : α → ℝ) x = 0}
  have hE_meas : ∀ t, MeasurableSet (E t) := fun t ↦
    ((hu₁ (measurableSet_singleton 0).compl).union
      (hu₂ (measurableSet_singleton 0).compl)).inter
      ((hu₁.add (measurable_const.mul hu₂)) (measurableSet_singleton 0))
  have hE_disj : Pairwise fun t₁ t₂ ↦ Disjoint (E t₁) (E t₂) := by
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨hxU, hx₁⟩ ⟨-, hx₂⟩
    have hmul : (t₁ - t₂) * (u₂ : α → ℝ) x = 0 := by
      change (u₁ : α → ℝ) x + t₁ * (u₂ : α → ℝ) x = 0 at hx₁
      change (u₁ : α → ℝ) x + t₂ * (u₂ : α → ℝ) x = 0 at hx₂
      linarith
    have hu₂x : (u₂ : α → ℝ) x = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    have hu₁x : (u₁ : α → ℝ) x = 0 := by
      change (u₁ : α → ℝ) x + t₁ * (u₂ : α → ℝ) x = 0 at hx₁
      simpa [hu₂x] using hx₁
    rcases hxU with h1 | h2
    · exact h1 hu₁x
    · exact h2 hu₂x
  have hcnt : {t : ℝ | 0 < μ₀ (E t)}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion hE_meas hE_disj
  have hnot : ¬ Ioo (0 : ℝ) ε ⊆ {t : ℝ | 0 < μ₀ (E t)} := by
    intro hsub
    have hc : (Ioo (0 : ℝ) ε).Countable := hcnt.mono hsub
    simp only [Cardinal.Real.Ioo_countable_iff] at hc
    linarith
  rw [Set.not_subset] at hnot
  obtain ⟨t, ht_mem, ht_not⟩ := hnot
  have ht0 : μ₀ (E t) = 0 := le_antisymm (not_lt.mp ht_not) bot_le
  refine ⟨t, ht_mem, ?_⟩
  have hae : (fun x ↦ ((u₁ + t • u₂ : Lp ℝ p μ) : α → ℝ) x) =ᵐ[μ₀]
      fun x ↦ (u₁ : α → ℝ) x + t * (u₂ : α → ℝ) x := by
    filter_upwards [hμ₀μ (Lp.coeFn_add u₁ (t • u₂)), hμ₀μ (Lp.coeFn_smul t u₂)]
      with x hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hnull : μ₀ {x | ((u₁ + t • u₂ : Lp ℝ p μ) : α → ℝ) x ≠
      (u₁ : α → ℝ) x + t * (u₂ : α → ℝ) x} = 0 := ae_iff.mp hae
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null ht0 hnull)
  by_cases heq : ((u₁ + t • u₂ : Lp ℝ p μ) : α → ℝ) x =
      (u₁ : α → ℝ) x + t * (u₂ : α → ℝ) x
  · refine Or.inl ⟨hx.1, ?_⟩
    have hx2 : ((u₁ + t • u₂ : Lp ℝ p μ) : α → ℝ) x = 0 := hx.2
    rw [heq] at hx2
    exact hx2
  · exact Or.inr heq

private lemma exists_delta_small_measure {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsFiniteMeasure μ₀] {p : ℝ≥0∞} (s : Lp ℝ p μ) {d : ℝ} (hd : 0 < d)
    (n : ℕ) :
    ∃ d' : ℝ, 0 < d' ∧ d' ≤ d ∧
      μ₀.real {x | (s : α → ℝ) x ≠ 0 ∧ |(s : α → ℝ) x| < d'} ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hs_meas : Measurable (s : α → ℝ) := (Lp.stronglyMeasurable s).measurable
  let B : ℕ → Set α := fun m ↦ {x | (s : α → ℝ) x ≠ 0 ∧ |(s : α → ℝ) x| < d / (m + 1 : ℝ)}
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦
    (hs_meas (measurableSet_singleton 0).compl).inter
      ((continuous_abs.measurable.comp hs_meas) measurableSet_Iio)
  have hB_anti : Antitone B := fun m k hmk x hx ↦ ⟨hx.1, hx.2.trans_le (by gcongr)⟩
  have hB_inter : ⋂ m, B m = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    have hpos : 0 < |(s : α → ℝ) x| := abs_pos.mpr (hx 0).1
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hpos hd)
    have hlt : d / (m + 1 : ℝ) < |(s : α → ℝ) x| := by
      have hm' : 1 / (m + 1 : ℝ) * d < |(s : α → ℝ) x| := (lt_div_iff₀ hd).mp hm
      simpa [div_eq_mul_inv, mul_comm] using hm'
    exact absurd (hx m).2 (not_lt.mpr hlt.le)
  have htend : Tendsto (fun m ↦ μ₀ (B m)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ₀)
      (fun m ↦ (hB_meas m).nullMeasurableSet) hB_anti ⟨0, measure_ne_top μ₀ _⟩
    rwa [hB_inter, measure_empty] at h
  have htend_real : Tendsto (fun m ↦ μ₀.real (B m)) atTop (𝓝 0) := by
    change Tendsto (fun m ↦ (μ₀ (B m)).toReal) atTop (𝓝 0)
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨m, hm⟩ := (htend_real.eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1)))).exists
  refine ⟨d / (m + 1 : ℝ), by positivity, div_le_self hd.le (by linarith), hm⟩

private lemma exists_step_maximal_support {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsFiniteMeasure μ₀] (hμ₀_le : μ₀ ≤ μ) (hμ₀μ : μ₀ ≪ μ)
    {p : ℝ≥0∞} [hp₁ : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (S : Submodule ℝ (Lp ℝ p μ)) (mSup : ℝ)
    (hmSup : ∀ n : ℕ, ∃ u ∈ S, mSup - 1 / (n + 1 : ℝ) < μ₀.real {x | (u : α → ℝ) x ≠ 0})
    (n : ℕ) (s : Lp ℝ p μ) (hs : s ∈ S) {d : ℝ} (hd : 0 < d) :
    ∃ s' : Lp ℝ p μ, ∃ d' : ℝ, s' ∈ S ∧ 0 < d' ∧ d' ≤ d ∧
      μ₀.real {x | (s : α → ℝ) x ≠ 0 ∧ |(s : α → ℝ) x| < d'} ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      mSup - 1 / (n + 1 : ℝ) ≤ μ₀.real {x | (s' : α → ℝ) x ≠ 0} ∧
      ‖s' - s‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      μ₀.real {x | d' / 2 ^ (n + 2) ≤ |(s' : α → ℝ) x - (s : α → ℝ) x|} ≤
        (1 / 2 : ℝ) ^ (n + 2) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨d', hd'_pos, hd'_le, hd'_meas⟩ := exists_delta_small_measure (μ₀ := μ₀) s hd n
  obtain ⟨u, huS, hu_meas⟩ := hmSup n
  let η : ℝ := d' / 2 ^ (n + 2)
  have hη_pos : 0 < η := by positivity
  let ε : ℝ := min ((1 / 2 : ℝ) ^ (n + 1) / (‖u‖ + 1))
    ((η / (‖u‖ + 1)) * ((1 / 2 : ℝ) ^ (n + 2)) ^ (1 / p.toReal))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨t, ht_mem, ht_null⟩ := exists_pos_lt_ae_ne_zero_union hμ₀μ s u hε_pos
  have ht_pos : 0 < t := ht_mem.1
  let s' : Lp ℝ p μ := s + t • u
  have hs'S : s' ∈ S := S.add_mem hs (S.smul_mem t huS)
  have hnorm_le : ‖s' - s‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    have hsub : s' - s = t • u := by simp [s']
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖u‖ ≤ ε * (‖u‖ + 1) :=
          mul_le_mul ht_mem.2.le (le_add_of_nonneg_right zero_le_one) (norm_nonneg u) hε_pos.le
      _ ≤ ((1 / 2 : ℝ) ^ (n + 1) / (‖u‖ + 1)) * (‖u‖ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := div_mul_cancel₀ _ (by positivity)
  have hu_le_s' : μ₀.real {x | (u : α → ℝ) x ≠ 0} ≤ μ₀.real {x | (s' : α → ℝ) x ≠ 0} := by
    have hsub_null : μ₀ ({x | (u : α → ℝ) x ≠ 0} \ {x | (s' : α → ℝ) x ≠ 0}) = 0 := by
      refine measure_mono_null (fun x ⟨hxu, hns'⟩ ↦ ?_) ht_null
      exact ⟨Or.inr hxu, not_not.mp hns'⟩
    have hsplit : {x | (u : α → ℝ) x ≠ 0} ⊆
        {x | (s' : α → ℝ) x ≠ 0} ∪
          ({x | (u : α → ℝ) x ≠ 0} \ {x | (s' : α → ℝ) x ≠ 0}) := fun x hx ↦ by
      by_cases h : (s' : α → ℝ) x ≠ 0
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    have hle_enn : μ₀ {x | (u : α → ℝ) x ≠ 0} ≤ μ₀ {x | (s' : α → ℝ) x ≠ 0} :=
      (measure_mono hsplit).trans ((measure_union_le _ _).trans_eq (by rw [hsub_null, add_zero]))
    exact ENNReal.toReal_mono (measure_ne_top μ₀ _) hle_enn
  have hmarkov : μ₀.real {x | η ≤ |(s' : α → ℝ) x - (s : α → ℝ) x|} ≤ (1 / 2 : ℝ) ^ (n + 2) := by
    have hae_sub : ∀ᵐ x ∂μ₀, (s' : α → ℝ) x - (s : α → ℝ) x = t * (u : α → ℝ) x := by
      filter_upwards [hμ₀μ (Lp.coeFn_add s (t • u)), hμ₀μ (Lp.coeFn_smul t u)]
        with x hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    have hcongr : μ₀ {x | η ≤ |(s' : α → ℝ) x - (s : α → ℝ) x|} =
        μ₀ {x | η ≤ |t * (u : α → ℝ) x|} := by
      refine measure_congr ?_
      filter_upwards [hae_sub] with x hx
      simp only [hx]
    have hset_eq : {x | η ≤ |t * (u : α → ℝ) x|} =
        {x | ENNReal.ofReal (η / t) ≤ ‖(u : α → ℝ) x‖ₑ} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, abs_mul, abs_of_pos ht_pos,
        ← div_le_iff₀' ht_pos, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
    have hcheb : (ENNReal.ofReal (η / t)) ^ p.toReal *
        μ {x | ENNReal.ofReal (η / t) ≤ ‖(u : α → ℝ) x‖ₑ} ≤ ENNReal.ofReal ‖u‖ ^ p.toReal :=
      mul_meas_ge_le_pow_eNorm' u hp0 hp_top (ENNReal.ofReal (η / t))
    have hc_pos : 0 < ENNReal.ofReal (η / t) ^ p.toReal :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (div_pos hη_pos ht_pos)) ENNReal.ofReal_ne_top
    have hc_ne_top : ENNReal.ofReal (η / t) ^ p.toReal ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
    have hμ_le : μ {x | ENNReal.ofReal (η / t) ≤ ‖(u : α → ℝ) x‖ₑ} ≤
        ENNReal.ofReal ‖u‖ ^ p.toReal / ENNReal.ofReal (η / t) ^ p.toReal := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl hc_ne_top), mul_comm]
      exact hcheb
    have hμ₀_bound : μ₀ {x | η ≤ |(s' : α → ℝ) x - (s : α → ℝ) x|} ≤
        ENNReal.ofReal ‖u‖ ^ p.toReal / ENNReal.ofReal (η / t) ^ p.toReal := by
      rw [hcongr, hset_eq]
      exact (Measure.le_iff'.mp hμ₀_le _).trans hμ_le
    have hrhs_ne_top : ENNReal.ofReal ‖u‖ ^ p.toReal / ENNReal.ofReal (η / t) ^ p.toReal ≠ ∞ :=
      ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)
        hc_pos.ne'
    have hrhs_toReal :
        (ENNReal.ofReal ‖u‖ ^ p.toReal / ENNReal.ofReal (η / t) ^ p.toReal).toReal =
        (t * ‖u‖ / η) ^ p.toReal := by
      rw [ENNReal.toReal_div, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (norm_nonneg u),
        ENNReal.toReal_ofReal (div_pos hη_pos ht_pos).le,
        ← Real.div_rpow (norm_nonneg u) (div_pos hη_pos ht_pos).le]
      congr 1
      rw [div_div_eq_mul_div, mul_comm ‖u‖ t]
    have hcalc : (t * ‖u‖ / η) ^ p.toReal ≤ (1 / 2 : ℝ) ^ (n + 2) := by
      have hratio : t * ‖u‖ / η ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ (1 / p.toReal) := by
        calc t * ‖u‖ / η ≤ ε * (‖u‖ + 1) / η := by
              gcongr
              · exact ht_mem.2.le
              · exact le_add_of_nonneg_right zero_le_one
          _ ≤ ((η / (‖u‖ + 1)) * ((1 / 2 : ℝ) ^ (n + 2)) ^ (1 / p.toReal)) * (‖u‖ + 1) / η := by
              gcongr
              exact min_le_right _ _
          _ = ((1 / 2 : ℝ) ^ (n + 2)) ^ (1 / p.toReal) := by
              field_simp [hη_pos.ne', (by positivity : (0 : ℝ) < ‖u‖ + 1)]
      calc (t * ‖u‖ / η) ^ p.toReal
          ≤ (((1 / 2 : ℝ) ^ (n + 2)) ^ (1 / p.toReal)) ^ p.toReal :=
            Real.rpow_le_rpow (by positivity) hratio hp_pos.le
        _ = (1 / 2 : ℝ) ^ (n + 2) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    exact (ENNReal.toReal_mono hrhs_ne_top hμ₀_bound).trans (hrhs_toReal ▸ hcalc)
  exact ⟨s', d', hs'S, hd'_pos, hd'_le, hd'_meas, hu_meas.le.trans hu_le_s', hnorm_le, hmarkov⟩

private noncomputable def maximalSupportSeq {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsFiniteMeasure μ₀] (hμ₀_le : μ₀ ≤ μ) (hμ₀μ : μ₀ ≪ μ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (S : Submodule ℝ (Lp ℝ p μ)) (mSup : ℝ)
    (hmSup : ∀ n : ℕ, ∃ u ∈ S, mSup - 1 / (n + 1 : ℝ) < μ₀.real {x | (u : α → ℝ) x ≠ 0}) :
    ℕ → {q : Lp ℝ p μ × ℝ // q.1 ∈ S ∧ 0 < q.2} :=
  Nat.rec ⟨(0, 1), S.zero_mem, zero_lt_one⟩ fun n st ↦
    let hex := exists_step_maximal_support hμ₀_le hμ₀μ hp_top S mSup hmSup n
      st.val.1 st.property.1 st.property.2
    ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
      (Classical.choose_spec (Classical.choose_spec hex)).1,
      (Classical.choose_spec (Classical.choose_spec hex)).2.1⟩

private lemma maximalSupportSeq_succ_spec {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsFiniteMeasure μ₀] (hμ₀_le : μ₀ ≤ μ) (hμ₀μ : μ₀ ≪ μ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (S : Submodule ℝ (Lp ℝ p μ)) (mSup : ℝ)
    (hmSup : ∀ n : ℕ, ∃ u ∈ S, mSup - 1 / (n + 1 : ℝ) < μ₀.real {x | (u : α → ℝ) x ≠ 0})
    (n : ℕ) :
    let seq := maximalSupportSeq hμ₀_le hμ₀μ hp_top S mSup hmSup
    let s : ℕ → Lp ℝ p μ := fun k ↦ (seq k).val.1
    let d : ℕ → ℝ := fun k ↦ (seq k).val.2
    d (n + 1) ≤ d n ∧
      μ₀.real {x | (s n : α → ℝ) x ≠ 0 ∧ |(s n : α → ℝ) x| < d (n + 1)} ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      mSup - 1 / (n + 1 : ℝ) ≤ μ₀.real {x | (s (n + 1) : α → ℝ) x ≠ 0} ∧
      ‖s (n + 1) - s n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      μ₀.real {x | d (n + 1) / 2 ^ (n + 2) ≤ |(s (n + 1) : α → ℝ) x - (s n : α → ℝ) x|} ≤
        (1 / 2 : ℝ) ^ (n + 2) := by
  dsimp only [maximalSupportSeq]
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_step_maximal_support hμ₀_le hμ₀μ hp_top S mSup hmSup n
      (maximalSupportSeq hμ₀_le hμ₀μ hp_top S mSup hmSup n).val.1
      (maximalSupportSeq hμ₀_le hμ₀μ hp_top S mSup hmSup n).property.1
      (maximalSupportSeq hμ₀_le hμ₀μ hp_top S mSup hmSup n).property.2))).2.2

/-- **Maximal-support subspace element**: if `μ` is `σ`-finite, `1 ≤ p < ∞`, and `S` is a
norm-closed real linear subspace of `Lp ℝ p μ`, then there exist a measurable set `A` and an
element `w ∈ S` with `A = {x | (w : α → ℝ) x ≠ 0}` such that every `u ∈ S` vanishes `μ`-a.e.
outside `A`. -/
theorem exists_maximal_support_of_isClosed {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p : ℝ≥0∞} [hp₁ : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (S : Submodule ℝ (Lp ℝ p μ)) (hS : IsClosed (S : Set (Lp ℝ p μ))) :
    ∃ (A : Set α) (w : Lp ℝ p μ), MeasurableSet A ∧ w ∈ S ∧
      (∀ x, x ∈ A ↔ (w : α → ℝ) x ≠ 0) ∧
      ∀ u ∈ S, ∀ᵐ x ∂μ, x ∉ A → (u : α → ℝ) x = 0 := by
  obtain ⟨g, hg_meas, hg_pos, hg_mem⟩ :=
    exists_pos_memLp_of_sigmaFinite μ one_ne_zero ENNReal.one_ne_top
  let g₀ : α → ℝ := fun x ↦ min 1 (g x)
  have hg₀_meas : Measurable g₀ := measurable_const.min hg_meas
  have hg₀_pos : ∀ x, 0 < g₀ x := fun x ↦ lt_min zero_lt_one (hg_pos x)
  have hg₀_le_one : ∀ x, g₀ x ≤ 1 := fun x ↦ min_le_left 1 (g x)
  have hg₀_le_g : ∀ x, g₀ x ≤ g x := fun x ↦ min_le_right 1 (g x)
  have hlint_lt : ∫⁻ x, ENNReal.ofReal (g₀ x) ∂μ < ∞ := by
    have hle : ∫⁻ x, ENNReal.ofReal (g₀ x) ∂μ ≤ ∫⁻ x, ‖g x‖ₑ ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hg_pos x)]
      exact ENNReal.ofReal_le_ofReal (hg₀_le_g x)
    refine hle.trans_lt ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hg_meas.aestronglyMeasurable]
    exact hg_mem.eLpNorm_lt_top
  let μ₀ : Measure α := μ.withDensity (fun x ↦ ENNReal.ofReal (g₀ x))
  have hμ₀_fin : IsFiniteMeasure μ₀ := isFiniteMeasure_withDensity hlint_lt.ne
  have hμ₀_le : μ₀ ≤ μ :=
    (withDensity_mono (Eventually.of_forall fun x ↦
      ENNReal.ofReal_le_one.mpr (hg₀_le_one x))).trans_eq withDensity_one
  have hμ₀μ : μ₀ ≪ μ := withDensity_absolutelyContinuous μ _
  have hμμ₀ : μ ≪ μ₀ :=
    withDensity_absolutelyContinuous' hg₀_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hg₀_pos x)).ne')
  let mSup : ℝ := ⨆ u : S, μ₀.real {x | (u.val : α → ℝ) x ≠ 0}
  have hbdd : BddAbove (range fun u : S ↦ μ₀.real {x | (u.val : α → ℝ) x ≠ 0}) :=
    ⟨μ₀.real univ, by rintro _ ⟨u, rfl⟩; exact measureReal_mono (subset_univ _)⟩
  have hmSup_le : ∀ u ∈ S, μ₀.real {x | (u : α → ℝ) x ≠ 0} ≤ mSup := fun u hu ↦
    le_ciSup hbdd ⟨u, hu⟩
  have hmSup_approx :
      ∀ n : ℕ, ∃ u ∈ S, mSup - 1 / (n + 1 : ℝ) < μ₀.real {x | (u : α → ℝ) x ≠ 0} :=
    fun n ↦ by
      have hlt : mSup - 1 / (n + 1 : ℝ) < mSup := sub_lt_self mSup (by positivity)
      obtain ⟨⟨u, hu⟩, h⟩ := exists_lt_of_lt_ciSup hlt
      exact ⟨u, hu, h⟩
  let seq := maximalSupportSeq hμ₀_le hμ₀μ hp_top S mSup hmSup_approx
  let s : ℕ → Lp ℝ p μ := fun n ↦ (seq n).val.1
  let d : ℕ → ℝ := fun n ↦ (seq n).val.2
  have hs_mem : ∀ n, s n ∈ S := fun n ↦ (seq n).property.1
  have hd_pos : ∀ n, 0 < d n := fun n ↦ (seq n).property.2
  have hstep_spec : ∀ n, d (n + 1) ≤ d n ∧
      μ₀.real {x | (s n : α → ℝ) x ≠ 0 ∧ |(s n : α → ℝ) x| < d (n + 1)} ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      mSup - 1 / (n + 1 : ℝ) ≤ μ₀.real {x | (s (n + 1) : α → ℝ) x ≠ 0} ∧
      ‖s (n + 1) - s n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      μ₀.real {x | d (n + 1) / 2 ^ (n + 2) ≤ |(s (n + 1) : α → ℝ) x - (s n : α → ℝ) x|} ≤
        (1 / 2 : ℝ) ^ (n + 2) :=
    maximalSupportSeq_succ_spec hμ₀_le hμ₀μ hp_top S mSup hmSup_approx
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ (hstep_spec n).1
  have hcauchy : CauchySeq s := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) fun n ↦ ?_
    have hnorm := (hstep_spec n).2.2.2.1
    rw [dist_eq_norm, neg_add_eq_sub, ← pow_succ']
    exact hnorm
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hwS : w ∈ S := hS.mem_of_tendsto hw_lim (Eventually.of_forall hs_mem)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hw_lim).exists_seq_tendsto_ae
  have hφ_ae₀ : ∀ᵐ x ∂μ₀, Tendsto (fun i ↦ (s (φ i) : α → ℝ) x) atTop (𝓝 ((w : α → ℝ) x)) :=
    hμ₀μ hφ_ae
  have hstep_lower : ∀ k : ℕ, μ₀.real {x | (s k : α → ℝ) x ≠ 0} ≤
      μ₀.real {x | (w : α → ℝ) x ≠ 0} + (1 / 2 : ℝ) ^ k := by
    intro k
    let E₀ : Set α := {x | (s k : α → ℝ) x ≠ 0 ∧ |(s k : α → ℝ) x| < d (k + 1)}
    let Etail : ℕ → Set α := fun j ↦
      {x | d (k + 1) / 2 ^ (k + j + 2) ≤ |(s (k + j + 1) : α → ℝ) x - (s (k + j) : α → ℝ) x|}
    let Enull : Set α :=
      {x | ¬ Tendsto (fun i ↦ (s (φ i) : α → ℝ) x) atTop (𝓝 ((w : α → ℝ) x))}
    have hE₀_le : μ₀ E₀ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
      have hreal := (hstep_spec k).2.1
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ E₀)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hEtail_le : ∀ j, μ₀ (Etail j) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + j + 2)) := by
      intro j
      have hdj : d (k + j + 1) ≤ d (k + 1) := hd_anti (by omega)
      have hsub : Etail j ⊆ {x | d (k + j + 1) / 2 ^ (k + j + 2) ≤
          |(s (k + j + 1) : α → ℝ) x - (s (k + j) : α → ℝ) x|} := fun x hx ↦
        (div_le_div_of_nonneg_right hdj (by positivity)).trans hx
      have hreal := (ENNReal.toReal_mono (measure_ne_top μ₀ _) (measure_mono hsub)).trans
        (hstep_spec (k + j)).2.2.2.2
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ (Etail j))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hEnull_zero : μ₀ Enull = 0 := ae_iff.mp hφ_ae₀
    have hbad_sub : {x | (s k : α → ℝ) x ≠ 0} \ {x | (w : α → ℝ) x ≠ 0} ⊆
        E₀ ∪ (⋃ j, Etail j) ∪ Enull := by
      intro x ⟨hxk, hxw⟩
      by_contra hnot
      simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
      rcases hnot with ⟨⟨hn0, hntail⟩, hnnull⟩
      have hx_ge : d (k + 1) ≤ |(s k : α → ℝ) x| := by
        by_contra hlt
        exact hn0 ⟨hxk, not_le.mp hlt⟩
      have hpartial : ∀ r : ℕ, |(s (k + r) : α → ℝ) x - (s k : α → ℝ) x| ≤
          ∑ j ∈ Finset.range r, d (k + 1) / 2 ^ (k + j + 2) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
            have hstep_r : |(s (k + r + 1) : α → ℝ) x - (s (k + r) : α → ℝ) x| ≤
                d (k + 1) / 2 ^ (k + r + 2) := (not_le.mp (hntail r)).le
            have htri : |(s (k + (r + 1)) : α → ℝ) x - (s k : α → ℝ) x| ≤
                |(s (k + r) : α → ℝ) x - (s k : α → ℝ) x| +
                  |(s (k + r + 1) : α → ℝ) x - (s (k + r) : α → ℝ) x| := by
              calc |(s (k + (r + 1)) : α → ℝ) x - (s k : α → ℝ) x|
                  = |((s (k + r) : α → ℝ) x - (s k : α → ℝ) x) +
                      ((s (k + r + 1) : α → ℝ) x - (s (k + r) : α → ℝ) x)| := by ring_nf
                _ ≤ _ := abs_add_le _ _
            rw [Finset.sum_range_succ]
            exact htri.trans (add_le_add ih hstep_r)
      have hgeom : ∀ r : ℕ,
          ∑ j ∈ Finset.range r, d (k + 1) / 2 ^ (k + j + 2) ≤ d (k + 1) / 2 := by
        intro r
        have hsg : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) := by
          have : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) = fun j ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j :=
            funext fun j ↦ by ring
          rw [this]
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have htsum : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) = 1 := by
          have : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) = fun j ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j :=
            funext fun j ↦ by ring
          rw [this, tsum_mul_left, tsum_geometric_two]
          norm_num
        have hfin : ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 :=
          (hsg.sum_le_tsum (Finset.range r) fun _ _ ↦ by positivity).trans_eq htsum
        calc ∑ j ∈ Finset.range r, d (k + 1) / 2 ^ (k + j + 2)
            = (d (k + 1) / 2 ^ (k + 1)) * ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ (j + 1) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hexp : k + j + 2 = (k + 1) + (j + 1) := by ring
                rw [hexp, pow_add, one_div_pow]
                ring
          _ ≤ (d (k + 1) / 2 ^ (k + 1)) * 1 :=
              mul_le_mul_of_nonneg_left hfin
                (div_nonneg (hd_pos (k + 1)).le (by positivity))
          _ = d (k + 1) / 2 ^ (k + 1) := mul_one _
          _ ≤ d (k + 1) / 2 :=
              div_le_div_of_nonneg_left (hd_pos (k + 1)).le zero_lt_two
                (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero k))
      have hstep_sum : ∀ m ≥ k, |(s m : α → ℝ) x - (s k : α → ℝ) x| ≤ d (k + 1) / 2 := by
        intro m hm
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
        exact (hpartial r).trans (hgeom r)
      have hlim_sub : Tendsto (fun i ↦ |(s (φ i) : α → ℝ) x - (s k : α → ℝ) x|) atTop
          (𝓝 |(w : α → ℝ) x - (s k : α → ℝ) x|) :=
        ((not_not.mp hnnull).sub tendsto_const_nhds).abs
      have hw_diff : |(w : α → ℝ) x - (s k : α → ℝ) x| ≤ d (k + 1) / 2 := by
        refine le_of_tendsto hlim_sub ?_
        filter_upwards [eventually_ge_atTop k] with i hi
        exact hstep_sum (φ i) (hi.trans (hφ_mono.id_le i))
      have hw_zero : (w : α → ℝ) x = 0 := not_not.mp hxw
      rw [hw_zero, zero_sub, abs_neg] at hw_diff
      linarith [hd_pos (k + 1)]
    have hbad_meas : μ₀ ({x | (s k : α → ℝ) x ≠ 0} \ {x | (w : α → ℝ) x ≠ 0}) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      have htail_sum : ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + j + 2)) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
        have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (k + j + 2)) := by
          have : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (k + j + 2)) =
              fun j ↦ (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ j :=
            funext fun j ↦ by ring
          rw [this]
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
        have hval : ∑' j : ℕ, (1 / 2 : ℝ) ^ (k + j + 2) = (1 / 2 : ℝ) ^ (k + 1) := by
          have : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (k + j + 2)) =
              fun j ↦ (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ j :=
            funext fun j ↦ by ring
          rw [this, tsum_mul_left, tsum_geometric_two]
          ring
        rw [hval]
      calc μ₀ ({x | (s k : α → ℝ) x ≠ 0} \ {x | (w : α → ℝ) x ≠ 0})
          ≤ μ₀ (E₀ ∪ (⋃ j, Etail j) ∪ Enull) := measure_mono hbad_sub
        _ ≤ μ₀ (E₀ ∪ ⋃ j, Etail j) + μ₀ Enull := measure_union_le _ _
        _ ≤ (μ₀ E₀ + μ₀ (⋃ j, Etail j)) + 0 := by
            rw [hEnull_zero]
            gcongr
            exact measure_union_le _ _
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) + ∑' j, μ₀ (Etail j) := by
            rw [add_zero]
            exact add_le_add hE₀_le (measure_iUnion_le Etail)
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) +
              ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + j + 2)) := by
            gcongr with j
            exact hEtail_le j
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
            rw [htail_sum]
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
    have hbad_real : μ₀.real ({x | (s k : α → ℝ) x ≠ 0} \ {x | (w : α → ℝ) x ≠ 0}) ≤
        (1 / 2 : ℝ) ^ k := by
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_meas
      rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal
    have hsplit : {x | (s k : α → ℝ) x ≠ 0} ⊆ {x | (w : α → ℝ) x ≠ 0} ∪
        ({x | (s k : α → ℝ) x ≠ 0} \ {x | (w : α → ℝ) x ≠ 0}) := fun x hx ↦ by
      by_cases h : (w : α → ℝ) x ≠ 0
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    have hreal_union : μ₀.real {x | (s k : α → ℝ) x ≠ 0} ≤
        μ₀.real {x | (w : α → ℝ) x ≠ 0} +
          μ₀.real ({x | (s k : α → ℝ) x ≠ 0} \ {x | (w : α → ℝ) x ≠ 0}) := by
      calc μ₀.real {x | (s k : α → ℝ) x ≠ 0}
          ≤ μ₀.real ({x | (w : α → ℝ) x ≠ 0} ∪
              ({x | (s k : α → ℝ) x ≠ 0} \ {x | (w : α → ℝ) x ≠ 0})) := measureReal_mono hsplit
        _ ≤ _ := measureReal_union_le _ _
    linarith
  have hmSup_eq : μ₀.real {x | (w : α → ℝ) x ≠ 0} = mSup := by
    refine le_antisymm (hmSup_le w hwS) ?_
    have hle_n : ∀ n : ℕ, mSup ≤
        μ₀.real {x | (w : α → ℝ) x ≠ 0} + (1 / (n + 1 : ℝ) + (1 / 2 : ℝ) ^ (n + 1)) := by
      intro n
      linarith [(hstep_spec n).2.2.1, hstep_lower (n + 1)]
    have htend0 : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ) + (1 / 2 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp
          (tendsto_add_atTop_nat 1))
    have htend_rhs : Tendsto
        (fun n : ℕ ↦ μ₀.real {x | (w : α → ℝ) x ≠ 0} + (1 / (n + 1 : ℝ) + (1 / 2 : ℝ) ^ (n + 1)))
        atTop (𝓝 (μ₀.real {x | (w : α → ℝ) x ≠ 0})) := by
      simpa using tendsto_const_nhds.add htend0
    exact ge_of_tendsto htend_rhs (Eventually.of_forall hle_n)
  let A : Set α := {x | (w : α → ℝ) x ≠ 0}
  have hA_meas : MeasurableSet A :=
    (Lp.stronglyMeasurable w).measurable (measurableSet_singleton 0).compl
  refine ⟨A, w, hA_meas, hwS, fun _ ↦ Iff.rfl, fun u huS ↦ ?_⟩
  obtain ⟨t, _, ht_null⟩ := exists_pos_lt_ae_ne_zero_union hμ₀μ w u zero_lt_one
  let v : Lp ℝ p μ := w + t • u
  have hvS : v ∈ S := S.add_mem hwS (S.smul_mem t huS)
  have hA_sub_v : μ₀ (A \ {x | (v : α → ℝ) x ≠ 0}) = 0 := by
    refine measure_mono_null (fun x ⟨hxA, hnv⟩ ↦ ?_) ht_null
    exact ⟨Or.inl hxA, not_not.mp hnv⟩
  have hu_sub_v : μ₀ ({x | (u : α → ℝ) x ≠ 0} \ {x | (v : α → ℝ) x ≠ 0}) = 0 := by
    refine measure_mono_null (fun x ⟨hxu, hnv⟩ ↦ ?_) ht_null
    exact ⟨Or.inr hxu, not_not.mp hnv⟩
  have hv_meas : MeasurableSet {x | (v : α → ℝ) x ≠ 0} :=
    (Lp.stronglyMeasurable v).measurable (measurableSet_singleton 0).compl
  have hv_le_A : μ₀ ({x | (v : α → ℝ) x ≠ 0} \ A) = 0 := by
    have hsplit : {x | (v : α → ℝ) x ≠ 0} =
        ({x | (v : α → ℝ) x ≠ 0} ∩ A) ∪ ({x | (v : α → ℝ) x ≠ 0} \ A) := by
      ext x
      by_cases hx : x ∈ A <;> simp
    have hdisj : Disjoint ({x | (v : α → ℝ) x ≠ 0} ∩ A) ({x | (v : α → ℝ) x ≠ 0} \ A) :=
      Set.disjoint_left.mpr fun x ⟨_, hxA⟩ ⟨_, hnxA⟩ ↦ hnxA hxA
    have hadd : μ₀ {x | (v : α → ℝ) x ≠ 0} =
        μ₀ ({x | (v : α → ℝ) x ≠ 0} ∩ A) + μ₀ ({x | (v : α → ℝ) x ≠ 0} \ A) := by
      rw [← measure_union hdisj (hv_meas.diff hA_meas), ← hsplit]
    have hA_le_inter : μ₀ A ≤ μ₀ ({x | (v : α → ℝ) x ≠ 0} ∩ A) := by
      have hA_eq : A ⊆ ({x | (v : α → ℝ) x ≠ 0} ∩ A) ∪ (A \ {x | (v : α → ℝ) x ≠ 0}) :=
        fun x hx ↦ by
          by_cases hxv : (v : α → ℝ) x ≠ 0
          · exact Or.inl ⟨hxv, hx⟩
          · exact Or.inr ⟨hx, hxv⟩
      exact (measure_mono hA_eq).trans
        ((measure_union_le _ _).trans_eq (by rw [hA_sub_v, add_zero]))
    have hv_real_le : μ₀.real {x | (v : α → ℝ) x ≠ 0} ≤ μ₀.real A := by
      simpa [A, hmSup_eq] using hmSup_le v hvS
    have hv_le_enn : μ₀ {x | (v : α → ℝ) x ≠ 0} ≤ μ₀ A := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ _),
        ← ENNReal.ofReal_toReal (measure_ne_top μ₀ A)]
      exact ENNReal.ofReal_le_ofReal hv_real_le
    have hsum_le : μ₀ ({x | (v : α → ℝ) x ≠ 0} ∩ A) + μ₀ ({x | (v : α → ℝ) x ≠ 0} \ A) ≤
        μ₀ ({x | (v : α → ℝ) x ≠ 0} ∩ A) + 0 := by
      rw [← hadd, add_zero]
      exact hv_le_enn.trans hA_le_inter
    exact le_antisymm (ENNReal.le_of_add_le_add_left (measure_ne_top μ₀ _) hsum_le) bot_le
  have hu_diff_A_μ₀ : μ₀ ({x | (u : α → ℝ) x ≠ 0} \ A) = 0 := by
    have hsub : {x | (u : α → ℝ) x ≠ 0} \ A ⊆
        ({x | (u : α → ℝ) x ≠ 0} \ {x | (v : α → ℝ) x ≠ 0}) ∪ ({x | (v : α → ℝ) x ≠ 0} \ A) :=
      fun x ⟨hxu, hxA⟩ ↦ by
        by_cases hxv : (v : α → ℝ) x ≠ 0
        · exact Or.inr ⟨hxv, hxA⟩
        · exact Or.inl ⟨hxu, hxv⟩
    exact measure_mono_null hsub (measure_union_null hu_sub_v hv_le_A)
  have hu_diff_A_μ : μ ({x | (u : α → ℝ) x ≠ 0} \ A) = 0 := hμμ₀ hu_diff_A_μ₀
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hu_diff_A_μ
  simp only [mem_ofPred_eq, not_imp] at hx
  exact ⟨hx.2, hx.1⟩

end MaximalSupport

/-! ### Annihilation of Contractive Projections on Disjoint Supports -/

section ContractiveProjectionDisjoint

/-- If `1 < p < ∞` and `P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` is a contractive linear projection whose
range vanishes `μ`-a.e. on a set `A`, then `P f = 0` for every `f : Lp ℝ p μ` vanishing `μ`-a.e.
outside `A`. -/
theorem eq_zero_of_isContractiveProjection_disjoint_support {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hP : NormedSpace.IsContractiveProjection P)
    {A : Set α} (hA_range : ∀ u ∈ Set.range P, ∀ᵐ x ∂μ, x ∈ A → (u : α → ℝ) x = 0)
    {f : Lp ℝ p μ} (hf_supp : ∀ᵐ x ∂μ, x ∉ A → (f : α → ℝ) x = 0) :
    P f = 0 := by
  set u : Lp ℝ p μ := P f
  have hu_range : u ∈ Set.range P := ⟨f, rfl⟩
  have hu_ae_zero : ∀ᵐ x ∂μ, x ∈ A → (u : α → ℝ) x = 0 := hA_range u hu_range
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr_gt_one : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  have hr_pos : 0 < p.toReal := zero_lt_one.trans hr_gt_one
  have hbound : ∀ t : ℝ, 0 < t →
      p.toReal * t ^ (p.toReal - 1) * ‖u‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
    intro t ht
    have hdisj : ∀ᵐ x ∂μ, (f : α → ℝ) x = 0 ∨ ((t • u : Lp ℝ p μ) : α → ℝ) x = 0 := by
      filter_upwards [hu_ae_zero, hf_supp, Lp.coeFn_smul t u] with x hu hf0 hsmul
      by_cases hxA : x ∈ A
      · right; rw [hsmul, Pi.smul_apply, smul_eq_mul, hu hxA, mul_zero]
      · left; exact hf0 hxA
    have hPadd : P (f + t • u) = (1 + t) • u := by
      rw [map_add, map_smul, hP.apply_idem f, add_smul, one_smul]
    have hle : ‖(1 + t) • u‖ ≤ ‖f + t • u‖ := by
      simpa only [hPadd] using hP.norm_apply_le (f + t • u)
    have hrpow_le : ‖(1 + t) • u‖ ^ p.toReal ≤ ‖f + t • u‖ ^ p.toReal :=
      Real.rpow_le_rpow (norm_nonneg _) hle hr_pos.le
    rw [norm_add_rpow_eq_add_of_ae_disjoint hp0 hp_top hdisj,
      norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t),
      Real.norm_of_nonneg ht.le,
      Real.mul_rpow (by positivity) (norm_nonneg u),
      Real.mul_rpow ht.le (norm_nonneg u)] at hrpow_le
    have hmvt : ∃ c ∈ Ioo t (1 + t),
        p.toReal * c ^ (p.toReal - 1) = ((1 + t) ^ p.toReal - t ^ p.toReal) / ((1 + t) - t) := by
      refine exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p.toReal)
        (fun x ↦ p.toReal * x ^ (p.toReal - 1)) (by linarith : t < 1 + t) ?_ ?_
      · exact (Real.continuous_rpow_const hr_pos.le).continuousOn
      · intro x _
        exact Real.hasDerivAt_rpow_const (Or.inr hr_gt_one.le)
    obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
    have hc_simp : (1 + t) ^ p.toReal - t ^ p.toReal = p.toReal * c ^ (p.toReal - 1) := by
      have hsub1 : (1 + t) - t = 1 := by ring
      rw [hsub1, div_one] at hc_eq
      exact hc_eq.symm
    have hrpow_diff : p.toReal * t ^ (p.toReal - 1) ≤ (1 + t) ^ p.toReal - t ^ p.toReal := by
      rw [hc_simp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.le hc_mem.1.le (sub_pos.mpr hr_gt_one).le) hr_pos.le
    calc p.toReal * t ^ (p.toReal - 1) * ‖u‖ ^ p.toReal
        ≤ ((1 + t) ^ p.toReal - t ^ p.toReal) * ‖u‖ ^ p.toReal :=
          mul_le_mul_of_nonneg_right hrpow_diff (Real.rpow_nonneg (norm_nonneg u) _)
      _ = (1 + t) ^ p.toReal * ‖u‖ ^ p.toReal - t ^ p.toReal * ‖u‖ ^ p.toReal := by ring
      _ ≤ ‖f‖ ^ p.toReal := by linarith
  by_contra hu0
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hu_rpow_pos : 0 < ‖u‖ ^ p.toReal := Real.rpow_pos_of_pos hu_norm_pos _
  let M : ℝ := ‖f‖ ^ p.toReal / (p.toReal * ‖u‖ ^ p.toReal) + 1
  have hM_pos : 0 < M := by positivity
  let t : ℝ := M ^ (1 / (p.toReal - 1))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hM_pos _
  have ht_pow : t ^ (p.toReal - 1) = M := by
    dsimp [t]
    rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel (sub_ne_zero.mpr hr_gt_one.ne'),
      Real.rpow_one]
  have hcontra := hbound t ht_pos
  rw [ht_pow] at hcontra
  have hlt : ‖f‖ ^ p.toReal < p.toReal * M * ‖u‖ ^ p.toReal := by
    dsimp [M]
    calc ‖f‖ ^ p.toReal < ‖f‖ ^ p.toReal + p.toReal * ‖u‖ ^ p.toReal :=
          lt_add_of_pos_right _ (mul_pos hr_pos hu_rpow_pos)
      _ = p.toReal * (‖f‖ ^ p.toReal / (p.toReal * ‖u‖ ^ p.toReal) + 1) * ‖u‖ ^ p.toReal := by
          field_simp [hr_pos.ne', hu_rpow_pos.ne']
  linarith

end ContractiveProjectionDisjoint

/-! ### Restriction and Isometric Zero-Extension Operators -/

section RestrictExtend

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction continuous linear map `Lp E p μ →L[ℝ] Lp E p (μ.restrict s)`. -/
noncomputable def restrictCLM (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Set α) :
    Lp E p μ →L[ℝ] Lp E p (μ.restrict s) :=
  LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa only [one_smul] using Measure.restrict_le_self)

/-- Pointwise `μ.restrict s`-a.e. evaluation of `MeasureTheory.Lp.restrictCLM`. -/
@[simp]
theorem coeFn_restrictCLM (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Set α)
    (f : Lp E p μ) :
    (restrictCLM μ p s f : α → E) =ᵐ[μ.restrict s] (f : α → E) :=
  coeFn_LpToLpOfMeasureLeSMul _ _ f

/-- Operator-norm bound `‖restrictCLM μ p s‖ ≤ 1`. -/
theorem norm_restrictCLM_le (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Set α) :
    ‖(restrictCLM μ p s : Lp E p μ →L[ℝ] Lp E p (μ.restrict s))‖ ≤ 1 := by
  change ‖(LpToLpOfMeasureLeSMul (E := E) (p := p) ENNReal.one_ne_top
    (by simpa only [one_smul] using Measure.restrict_le_self (μ := μ) (s := s)) :
      Lp E p μ →L[ℝ] Lp E p (μ.restrict s))‖ ≤ 1
  simpa using norm_LpToLpOfMeasureLeSMul_le (E := E) (p := p) ENNReal.one_ne_top
    (by simpa only [one_smul] using Measure.restrict_le_self (μ := μ) (s := s))

/-- Isometric zero-extension linear isometry `Lp E p (μ.restrict s) →ₗᵢ[ℝ] Lp E p μ` given by
extension by `0` outside a measurable set `s`. -/
noncomputable def extendZeroLI (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] {s : Set α}
    (hs : MeasurableSet s) :
    Lp E p (μ.restrict s) →ₗᵢ[ℝ] Lp E p μ where
  toFun f := ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)).toLp
    (s.indicator (f : α → E))
  map_add' f g := by
    apply Lp.ext
    have hadd_ae : ∀ᵐ x ∂μ, x ∈ s → ((f + g : Lp E p (μ.restrict s)) : α → E) x =
        (f : α → E) x + (g : α → E) x :=
      (ae_restrict_iff' hs).mp (Lp.coeFn_add f g)
    filter_upwards
      [MemLp.coeFn_toLp
        ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp (f + g))),
      Lp.coeFn_add
        (((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)).toLp
          (s.indicator (f : α → E)))
        (((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp g)).toLp
          (s.indicator (g : α → E))),
      MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)),
      MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp g)),
      hadd_ae] with x hfg hadd hf hg hsum
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, hsum hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
  map_smul' c f := by
    apply Lp.ext
    have hsmul_ae : ∀ᵐ x ∂μ, x ∈ s → ((c • f : Lp E p (μ.restrict s)) : α → E) x =
        c • (f : α → E) x :=
      (ae_restrict_iff' hs).mp (Lp.coeFn_smul c f)
    filter_upwards
      [MemLp.coeFn_toLp
        ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp (c • f))),
      Lp.coeFn_smul c
        (((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)).toLp
          (s.indicator (f : α → E))),
      MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)),
      hsmul_ae] with x hcf hsmul hf hpt
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx, hpt hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  norm_map' f := by
    change ‖((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)).toLp
        (s.indicator (f : α → E))‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, Lp.norm_def]

/-- Pointwise `μ`-a.e. evaluation of `MeasureTheory.Lp.extendZeroLI`. -/
@[simp]
theorem coeFn_extendZeroLI (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] {s : Set α}
    (hs : MeasurableSet s) (f : Lp E p (μ.restrict s)) :
    (extendZeroLI μ p hs f : α → E) =ᵐ[μ] s.indicator (f : α → E) :=
  ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)).coeFn_toLp

/-- Restricting an extended element back to `s` recovers the original element of
`Lp E p (μ.restrict s)`. -/
@[simp]
theorem restrictCLM_extendZeroLI (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] {s : Set α}
    (hs : MeasurableSet s) (f : Lp E p (μ.restrict s)) :
    restrictCLM μ p s (extendZeroLI μ p hs f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_restrictCLM μ p s (extendZeroLI μ p hs f),
    ae_restrict_of_ae (coeFn_extendZeroLI μ p hs f), ae_restrict_mem hs]
    with x hres hext hxs
  rw [hres, hext, indicator_of_mem hxs]

/-- Zero-extending the restriction of `f : Lp E p μ` recovers `f` whenever `f` vanishes `μ`-a.e.
outside `s`. -/
theorem extendZeroLI_restrictCLM_of_ae_zero (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s : Set α} (hs : MeasurableSet s) {f : Lp E p μ}
    (hf : ∀ᵐ x ∂μ, x ∉ s → (f : α → E) x = 0) :
    extendZeroLI μ p hs (restrictCLM μ p s f) = f := by
  apply Lp.ext
  have hres_ae : ∀ᵐ x ∂μ, x ∈ s → (restrictCLM μ p s f : α → E) x = (f : α → E) x :=
    (ae_restrict_iff' hs).mp (coeFn_restrictCLM μ p s f)
  filter_upwards [coeFn_extendZeroLI μ p hs (restrictCLM μ p s f), hres_ae, hf]
    with x hext hres hzero
  rw [hext]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, hres hx]
  · rw [indicator_of_notMem hx, (hzero hx).symm]

end RestrictExtend

/-! ### Weighted Change-of-Density Isometric Equivalences -/

section WithDensityMul

/-- If `0 < p < ∞` and `w ∈ MemLp w p μ`, then the weighted measure
`μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)` is finite. -/
theorem isFiniteMeasure_withDensity_enorm_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {w : α → E} (hw : MemLp w p μ) :
    IsFiniteMeasure (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)) :=
  isFiniteMeasure_withDensity
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hw.eLpNorm_lt_top).ne

section Equivalence

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eLpNorm_smul_withDensity {μ : Measure α} {p : ℝ≥0∞} [hp₁ : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {w : α → ℝ} (hwm : Measurable w)
    (g : Lp E p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal))) :
    eLpNorm (fun x ↦ w x • (g : α → E) x) p μ =
      eLpNorm (g : α → E) p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hsm : AEStronglyMeasurable (fun x ↦ w x • (g : α → E) x) μ :=
    (hwm.stronglyMeasurable.smul (Lp.stronglyMeasurable g)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hsm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable g)]
  congr 1
  have hd_meas : Measurable (fun x ↦ ‖w x‖ₑ ^ p.toReal) := hwm.eNorm.pow_const p.toReal
  rw [lintegral_withDensity_eq_lintegral_mul₀' hd_meas.aemeasurable
    ((Lp.aestronglyMeasurable g).eNorm.pow_const p.toReal)]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]

private lemma memLp_smul_of_memLp_withDensity {μ : Measure α} {p : ℝ≥0∞} [hp₁ : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {w : α → ℝ} (hwm : Measurable w)
    (g : Lp E p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal))) :
    MemLp (fun x ↦ w x • (g : α → E) x) p μ :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp₁.out)).2
    ((eLpNorm_smul_withDensity hp_top hwm g).trans_lt (Lp.eLpNorm_lt_top g))

private lemma eLpNorm_inv_smul_withDensity {μ : Measure α} {p : ℝ≥0∞} [hp₁ : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {w : α → ℝ} (hwm : Measurable w) (hw_nz : ∀ᵐ x ∂μ, w x ≠ 0)
    (f : Lp E p μ) :
    eLpNorm (fun x ↦ (w x)⁻¹ • (f : α → E) x) p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)) =
      eLpNorm (f : α → E) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hsm : AEStronglyMeasurable (fun x ↦ (w x)⁻¹ • (f : α → E) x)
      (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)) :=
    (hwm.inv.stronglyMeasurable.smul (Lp.stronglyMeasurable f)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hsm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f)]
  congr 1
  have hd_meas : Measurable (fun x ↦ ‖w x‖ₑ ^ p.toReal) := hwm.eNorm.pow_const p.toReal
  rw [lintegral_withDensity_eq_lintegral_mul₀' hd_meas.aemeasurable (hsm.eNorm.pow_const p.toReal)]
  refine lintegral_congr_ae ?_
  filter_upwards [hw_nz] with x hx
  simp only [Pi.mul_apply, eNorm_smul, eNorm_inv hx,
    ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.inv_rpow]
  have hw_pos : ‖w x‖ₑ ^ p.toReal ≠ 0 :=
    (ENNReal.rpow_pos (eNorm_pos.mpr hx) eNorm_ne_top).ne'
  have hw_ne_top : ‖w x‖ₑ ^ p.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_ne_top
  rw [← mul_assoc, ENNReal.mul_inv_cancel hw_pos hw_ne_top, one_mul]

private lemma memLp_inv_smul_withDensity {μ : Measure α} {p : ℝ≥0∞} [hp₁ : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {w : α → ℝ} (hwm : Measurable w) (hw_nz : ∀ᵐ x ∂μ, w x ≠ 0)
    (f : Lp E p μ) :
    MemLp (fun x ↦ (w x)⁻¹ • (f : α → E) x) p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp₁.out)).2
    ((eLpNorm_inv_smul_withDensity hp_top hwm hw_nz f).trans_lt (Lp.eLpNorm_lt_top f))

private lemma ac_withDensity_enorm_rpow {μ : Measure α} {p : ℝ≥0∞}
    {w : α → ℝ} (hwm : Measurable w) (hw_nz : ∀ᵐ x ∂μ, w x ≠ 0) :
    μ ≪ μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal) := by
  have hd_meas : Measurable (fun x ↦ ‖w x‖ₑ ^ p.toReal) := hwm.eNorm.pow_const p.toReal
  have hd_nz : ∀ᵐ x ∂μ, ‖w x‖ₑ ^ p.toReal ≠ 0 := by
    filter_upwards [hw_nz] with x hx
    exact (ENNReal.rpow_pos (eNorm_pos.mpr hx) eNorm_ne_top).ne'
  exact withDensity_absolutelyContinuous' hd_meas.aemeasurable hd_nz

/-- **Weighted `Lᵖ` linear isometric equivalence**: for `1 ≤ p < ∞` and a measurable
`μ`-a.e. nonzero weight `w : α → ℝ`, multiplication by `w` defines a linear isometric equivalence
from `Lp E p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal))` onto `Lp E p μ`, with inverse
multiplying by `w⁻¹`. -/
noncomputable def withDensityMulLIE (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {w : α → ℝ} (hwm : Measurable w) (hw_nz : ∀ᵐ x ∂μ, w x ≠ 0) :
    Lp E p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)) ≃ₗᵢ[ℝ] Lp E p μ where
  toFun g := (memLp_smul_of_memLp_withDensity hp_top hwm g).toLp (fun x ↦ w x • (g : α → E) x)
  invFun f := (memLp_inv_smul_withDensity hp_top hwm hw_nz f).toLp
    (fun x ↦ (w x)⁻¹ • (f : α → E) x)
  left_inv g := by
    have hνμ : μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal) ≪ μ :=
      withDensity_absolutelyContinuous μ _
    apply Lp.ext
    filter_upwards [(memLp_inv_smul_withDensity hp_top hwm hw_nz
        ((memLp_smul_of_memLp_withDensity hp_top hwm g).toLp
          (fun x ↦ w x • (g : α → E) x))).coeFn_toLp,
      hνμ (memLp_smul_of_memLp_withDensity hp_top hwm g).coeFn_toLp, hνμ hw_nz]
      with x hinv hfwd hwx
    rw [hinv, hfwd, smul_smul, inv_mul_cancel₀ hwx, one_smul]
  right_inv f := by
    have hμν := ac_withDensity_enorm_rpow (p := p) hwm hw_nz
    apply Lp.ext
    filter_upwards [(memLp_smul_of_memLp_withDensity hp_top hwm
        ((memLp_inv_smul_withDensity hp_top hwm hw_nz f).toLp
          (fun x ↦ (w x)⁻¹ • (f : α → E) x))).coeFn_toLp,
      hμν (memLp_inv_smul_withDensity hp_top hwm hw_nz f).coeFn_toLp, hw_nz]
      with x hfwd hinv hwx
    rw [hfwd, hinv, smul_smul, mul_inv_cancel₀ hwx, one_smul]
  map_add' g₁ g₂ := by
    have hμν := ac_withDensity_enorm_rpow (p := p) hwm hw_nz
    apply Lp.ext
    filter_upwards [(memLp_smul_of_memLp_withDensity hp_top hwm (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add
        ((memLp_smul_of_memLp_withDensity hp_top hwm g₁).toLp (fun x ↦ w x • (g₁ : α → E) x))
        ((memLp_smul_of_memLp_withDensity hp_top hwm g₂).toLp (fun x ↦ w x • (g₂ : α → E) x)),
      (memLp_smul_of_memLp_withDensity hp_top hwm g₁).coeFn_toLp,
      (memLp_smul_of_memLp_withDensity hp_top hwm g₂).coeFn_toLp,
      hμν (Lp.coeFn_add g₁ g₂)] with x hsum hadd hg₁ hg₂ hgsum
    rw [hsum, hadd, Pi.add_apply, hg₁, hg₂, hgsum, Pi.add_apply, smul_add]
  map_smul' c g := by
    have hμν := ac_withDensity_enorm_rpow (p := p) hwm hw_nz
    apply Lp.ext
    filter_upwards [(memLp_smul_of_memLp_withDensity hp_top hwm (c • g)).coeFn_toLp,
      Lp.coeFn_smul c
        ((memLp_smul_of_memLp_withDensity hp_top hwm g).toLp (fun x ↦ w x • (g : α → E) x)),
      (memLp_smul_of_memLp_withDensity hp_top hwm g).coeFn_toLp,
      hμν (Lp.coeFn_smul c g)] with x hcg hsmul hg hcg_pt
    rw [hcg, RingHom.id_apply, hsmul, Pi.smul_apply, hg, hcg_pt, Pi.smul_apply, smul_comm]
  norm_map' g := by
    change ‖(memLp_smul_of_memLp_withDensity hp_top hwm g).toLp (fun x ↦ w x • (g : α → E) x)‖ =
      ‖g‖
    rw [Lp.norm_toLp, eLpNorm_smul_withDensity hp_top hwm g, Lp.norm_def]

/-- Pointwise `μ`-a.e. evaluation of `MeasureTheory.Lp.withDensityMulLIE`. -/
theorem coeFn_withDensityMulLIE (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {w : α → ℝ} (hwm : Measurable w) (hw_nz : ∀ᵐ x ∂μ, w x ≠ 0)
    (g : Lp E p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal))) :
    (withDensityMulLIE μ p hp_top hwm hw_nz g : α → E) =ᵐ[μ] fun x ↦ w x • (g : α → E) x :=
  (memLp_smul_of_memLp_withDensity hp_top hwm g).coeFn_toLp

/-- Pointwise `ν`-a.e. evaluation of `(MeasureTheory.Lp.withDensityMulLIE ...).symm`, where
`ν = μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)`. -/
theorem coeFn_withDensityMulLIE_symm (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {w : α → ℝ} (hwm : Measurable w) (hw_nz : ∀ᵐ x ∂μ, w x ≠ 0) (f : Lp E p μ) :
    ((withDensityMulLIE μ p hp_top hwm hw_nz).symm f : α → E) =ᵐ[
        μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)]
      fun x ↦ (w x)⁻¹ • (f : α → E) x :=
  (memLp_inv_smul_withDensity hp_top hwm hw_nz f).coeFn_toLp

end Equivalence

/-- On real `Lᵖ` spaces, `withDensityMulLIE` sends the constant function `1` in
`Lp ℝ p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal))` to `hw_mem.toLp w`. -/
theorem withDensityMulLIE_const_one {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {w : α → ℝ} (hwm : Measurable w)
    (hw_nz : ∀ᵐ x ∂μ, w x ≠ 0) (hw_mem : MemLp w p μ)
    [IsFiniteMeasure (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal))] :
    withDensityMulLIE μ p hp_top hwm hw_nz
        (Lp.const p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)) (1 : ℝ)) =
      hw_mem.toLp w := by
  have hμν := ac_withDensity_enorm_rpow (p := p) hwm hw_nz
  apply Lp.ext
  filter_upwards
    [coeFn_withDensityMulLIE μ p hp_top hwm hw_nz
      (Lp.const p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)) (1 : ℝ)),
    hμν (Lp.coeFn_const p (μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)) (1 : ℝ)),
    hw_mem.coeFn_toLp] with x hfwd hconst hw_toLp
  rw [hfwd, hconst, Function.const_apply, smul_eq_mul, mul_one, hw_toLp]

end WithDensityMul

/-! ### Concrete Non-Vacuity Witness on `(Fin 2, Measure.count)` -/

section Witness

/-- Concrete nontriviality and maximal-support witness: on `(Fin 2, Measure.count)` at exponent
`p = 2`, `Lp ℝ 2 Measure.count` is nontrivial and the closed subspace `Submodule.span ℝ {e₀}`
generated by `e₀ = 1_{{0}}` admits a nonzero maximal-support element `w` with support `{0}`
(missing `1 : Fin 2`). -/
theorem exists_isClosed_maximal_support_count_fin_two :
    Nontrivial (Lp ℝ 2 (Measure.count : Measure (Fin 2))) ∧
    ∃ (S : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2)))),
      IsClosed (S : Set (Lp ℝ 2 (Measure.count : Measure (Fin 2)))) ∧
      ∃ (A : Set (Fin 2)) (w : Lp ℝ 2 (Measure.count : Measure (Fin 2))),
        MeasurableSet A ∧ w ∈ S ∧ w ≠ 0 ∧ (∀ x, x ∈ A ↔ (w : Fin 2 → ℝ) x ≠ 0) ∧
        (1 : Fin 2) ∉ A ∧
        ∀ u ∈ S, ∀ᵐ x ∂(Measure.count : Measure (Fin 2)), x ∉ A → (u : Fin 2 → ℝ) x = 0 := by
  let μ : Measure (Fin 2) := Measure.count
  let e₀ : Lp ℝ 2 μ :=
    indicatorConstLp (2 : ℝ≥0∞) (measurableSet_singleton (0 : Fin 2)) (by simp [μ]) (1 : ℝ)
  have he₀_eq : ∀ x : Fin 2, (e₀ : Fin 2 → ℝ) x = Set.indicator {(0 : Fin 2)} (fun _ ↦ 1) x := by
    intro x
    by_contra hne
    have hnull : μ {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp indicatorConstLp_coeFn)
    simp [μ] at hnull
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hzero : ∀ x : Fin 2, (e₀ : Fin 2 → ℝ) x = 0 := by
      intro x
      by_contra hne
      have hnull : μ {x} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hne)
          (ae_iff.mp (h0 ▸ (Lp.coeFn_zero ℝ 2 μ)))
      simp [μ] at hnull
    have h1 := he₀_eq 0
    rw [hzero 0] at h1
    simp at h1
  refine ⟨⟨⟨e₀, 0, he₀_ne⟩⟩, Submodule.span ℝ {e₀}, Submodule.isClosed_of_finiteDimensional _, ?_⟩
  let S : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ {e₀}
  have hS : IsClosed (S : Set (Lp ℝ 2 μ)) := Submodule.isClosed_of_finiteDimensional S
  obtain ⟨A, w, hA_meas, hwS, hw_iff, hmax⟩ :=
    exists_maximal_support_of_isClosed (μ := μ) (p := 2) (by norm_num) S hS
  have he₀_mem : e₀ ∈ S := Submodule.subset_span (Set.mem_singleton e₀)
  have h0_mem : (0 : Fin 2) ∈ A := by
    by_contra hnot
    have hnull : μ {(0 : Fin 2)} = 0 := by
      refine measure_mono_null (Set.singleton_subset_iff.mpr ?_) (ae_iff.mp (hmax e₀ he₀_mem))
      simp [hnot, he₀_eq 0]
    simp [μ] at hnull
  have hw_ne : w ≠ 0 := by
    intro h0
    have hw0_zero : (w : Fin 2 → ℝ) 0 = 0 := by
      by_contra hne
      have hnull : μ {(0 : Fin 2)} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hne)
          (ae_iff.mp (h0 ▸ (Lp.coeFn_zero ℝ 2 μ)))
      simp [μ] at hnull
    exact ((hw_iff 0).mp h0_mem) hw0_zero
  have h1_notMem : (1 : Fin 2) ∉ A := by
    intro h1A
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwS
    have hw_ae : (w : Fin 2 → ℝ) =ᵐ[μ] fun x ↦ c * (e₀ : Fin 2 → ℝ) x := by
      filter_upwards [hc ▸ Lp.coeFn_smul c e₀] with x hx
      simpa [smul_eq_mul] using hx
    have hw1 : (w : Fin 2 → ℝ) 1 = c * (e₀ : Fin 2 → ℝ) 1 := by
      by_contra hne
      have hnull : μ {(1 : Fin 2)} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hw_ae)
      simp [μ] at hnull
    have he₀1 : (e₀ : Fin 2 → ℝ) 1 = 0 := by simpa using he₀_eq 1
    rw [he₀1, mul_zero] at hw1
    exact ((hw_iff 1).mp h1A) hw1
  exact ⟨A, w, hA_meas, hwS, hw_ne, hw_iff, h1_notMem, hmax⟩

end Witness

end MeasureTheory.Lp
