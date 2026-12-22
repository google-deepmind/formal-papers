module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Connected.Basic

import PaperLib.Analysis.Analytic.ZeroSet
import TauCeti.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.PathConnected

/-!
# Analytic--Logarithmic Independence, Punctured Domains, and Zero-Measure Pullbacks

This module establishes foundational analytic, topological, and measure-theoretic lemmas for
functions combining real-analytic radial powers with logarithmic terms:

1. **Analytic--logarithmic linear independence at $0^+$**:
   - `AnalyticAt.eventuallyEq_zero_of_sum_log_pow_eq_zero`: if $\sum_{j=0}^d P_j(h) (\log h)^j = 0$
     on $(0, \varepsilon)$ with each $P_j$ real-analytic at $0$, then every $P_j$ vanishes
     identically in a neighborhood of $0$.
   - `AnalyticAt.not_eventually_quadratic_log_abs`: non-cancellation of quadratic relations
     $W(h)^2 = C(h) W(h) + D(h)$ on right or left neighborhoods of $0$ for
     $W(h) = h^{2k}(A(h) \log |h| + B(h))$ with $A(0) \neq 0$.
2. **Punctured connected open domains and off-center radial analyticity**:
   - `isConnected_open_sdiff_finite`: removing a finite set $S$ from a connected open set $O$ in a
     finite-dimensional real normed space of dimension at least $2$ leaves $O \setminus S$
     connected.
   - `analyticOnNhd_norm_sq_sub`, `AnalyticOnNhd.comp_norm_sq_sub`,
     `analyticOnNhd_polyharmonicKernel_even`, `analyticOnNhd_tpsLaplacian`: off-center real
     analyticity of $x \mapsto \|x - y\|^2$, radial compositions $x \mapsto g(\|x - y\|^2)$, even
     polyharmonic spline kernels, and their radial Laplacians on $E \setminus \{y\}$.
3. **Zero-measure pullbacks and product-measure helpers**:
   - `AnalyticOnNhd.measure_setOf_eq_zero_sdiff_finite`: Haar-measure zero-set theorem on punctured
     connected open sets $O \setminus S$.
   - `AnalyticOnNhd.finite_preimage_of_deriv_ne_zero` and
     `AnalyticOnNhd.volume_Ioo_preimage_eq_zero_of_component_ne_zero`: finiteness of point
     preimages and zero Lebesgue measure of pullbacks along regular real-analytic curves.
   - `MeasureTheory.Measure.prod_null_of_ae_slice_null` and
     `MeasureTheory.Measure.absolutelyContinuous_pi_fin`: Fubini null-slice and finite product
     absolute-continuity helpers.

## Main declarations

* `AnalyticAt.eventuallyEq_zero_of_sum_log_pow_eq_zero`
* `AnalyticAt.not_eventually_quadratic_log_abs`
* `isConnected_open_sdiff_finite`
* `analyticOnNhd_norm_sq_sub`
* `AnalyticOnNhd.comp_norm_sq_sub`
* `analyticOnNhd_polyharmonicKernel_even`
* `analyticOnNhd_tpsLaplacian`
* `AnalyticOnNhd.measure_setOf_eq_zero_sdiff_finite`
* `AnalyticOnNhd.finite_preimage_of_deriv_ne_zero`
* `AnalyticOnNhd.volume_Ioo_preimage_eq_zero_of_component_ne_zero`
* `MeasureTheory.Measure.prod_null_of_ae_slice_null`
* `MeasureTheory.Measure.absolutelyContinuous_pi_fin`

## References

* Francesco Dell'Accio, Alvise Sommariva, Marco Vianello, *Unisolvence of random Kansa
  collocation by Thin-Plate Splines for the Poisson equation*, arXiv:2403.06646 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Analytic--Logarithmic Linear Independence at the Origin -/

private lemma tendsto_self_mul_log_pow_nhdsGT_zero (m : ℕ) :
    Tendsto (fun h : ℝ ↦ h * Real.log h ^ m) (𝓝[>] 0) (𝓝 0) := by
  have hlim :=
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero
      (m : ℝ) (by norm_num : (-1 : ℝ) < 0)).tendsto_div_nhds_zero
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : 0 < h := hh
  dsimp only [Function.comp_apply]
  rw [Real.rpow_natCast, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
    zpow_neg_one, div_inv_eq_mul, mul_comm, abs_mul, abs_of_pos hh0, abs_pow]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : Filter ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Analytic--logarithmic linear independence at $0^+$**: if $P_0, \dots, P_d : \mathbb{R} \to
\mathbb{R}$ are real-analytic in a neighborhood of $0$ and
$\sum_{j=0}^d P_j(h) (\log h)^j = 0$ on $(0, \varepsilon)$ for some $\varepsilon > 0$, then each
$P_j$ vanishes identically in a neighborhood of $0$. -/
theorem AnalyticAt.eventuallyEq_zero_of_sum_log_pow_eq_zero
    {d : ℕ} {P : ℕ → ℝ → ℝ} (hP : ∀ j ≤ d, AnalyticAt ℝ (P j) 0)
    {ε : ℝ} (hε : 0 < ε)
    (hsum : ∀ h ∈ Set.Ioo (0 : ℝ) ε,
      ∑ j ∈ Finset.range (d + 1), P j h * Real.log h ^ j = 0) :
    ∀ j ≤ d, P j =ᶠ[𝓝 0] 0 := by
  classical
  by_contra hnot
  push Not at hnot
  let J : Finset ℕ := (Finset.range (d + 1)).filter fun j ↦ ¬ (P j =ᶠ[𝓝 0] 0)
  have hJ : J.Nonempty := by
    obtain ⟨j₀, hj₀d, hj₀ne⟩ := hnot
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀d), hj₀ne⟩⟩
  have hfac : ∀ j ∈ J,
      ∃ (mj : ℕ) (gj : ℝ → ℝ), AnalyticAt ℝ gj 0 ∧ gj 0 ≠ 0 ∧
        ∀ᶠ h in 𝓝 0, P j h = h ^ mj * gj h := by
    intro j hj
    have hj_mem := Finset.mem_filter.mp hj
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
    simpa [smul_eq_mul] using
      (hP j hj_le).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hj_mem.2
  let ord : ℕ → ℕ := fun j ↦ if hj : j ∈ J then (hfac j hj).choose else 0
  let g : ℕ → ℝ → ℝ := fun j ↦ if hj : j ∈ J then (hfac j hj).choose_spec.choose else 0
  let m : ℕ := J.inf' hJ ord
  have hm_le : ∀ j ∈ J, m ≤ ord j := fun j hj ↦ Finset.inf'_le ord hj
  obtain ⟨j₁, hj₁J, hj₁m⟩ := Finset.exists_mem_eq_inf' hJ ord
  let gTilde : ℕ → ℝ → ℝ := fun j h ↦ if j ∈ J then h ^ (ord j - m) * g j h else 0
  have hgTilde_an : ∀ j ≤ d, AnalyticAt ℝ (gTilde j) 0 := by
    intro j _
    by_cases hj : j ∈ J
    · have hg_an : AnalyticAt ℝ (g j) 0 := by
        simpa [g, hj] using (hfac j hj).choose_spec.choose_spec.1
      have hmul : AnalyticAt ℝ (fun h ↦ h ^ (ord j - m) * g j h) 0 := by fun_prop
      simpa [gTilde, hj] using hmul
    · simpa [gTilde, hj] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0)
  have hP_eq : ∀ j ∈ Finset.range (d + 1), ∀ᶠ h in 𝓝 0, P j h = h ^ m * gTilde j h := by
    intro j hj_range
    by_cases hj : j ∈ J
    · have hspec := (hfac j hj).choose_spec.choose_spec.2.2
      filter_upwards [hspec] with h hh
      rw [hh]
      simp only [gTilde, hj, ↓reduceIte, ord, g, ↓reduceDIte]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by simpa [ord, hj] using hm_le j hj)]
    · have hp0 : P j =ᶠ[𝓝 0] 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨hj_range, hne⟩)
      filter_upwards [hp0] with h hh
      simp [gTilde, hj, hh]
  let S : Finset ℕ := (Finset.range (d + 1)).filter fun j ↦ gTilde j 0 ≠ 0
  have hS : S.Nonempty := by
    refine ⟨j₁, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj₁J).1, ?_⟩⟩
    have hg₁0 : g j₁ 0 ≠ 0 := by
      simpa [g, hj₁J] using (hfac j₁ hj₁J).choose_spec.choose_spec.2.1
    have hm_eq : m = ord j₁ := hj₁m
    simp only [gTilde, hj₁J, ↓reduceIte, ← hm_eq, Nat.sub_self, pow_zero, one_mul]
    exact hg₁0
  let k : ℕ := S.max' hS
  have hkS : k ∈ S := Finset.max'_mem S hS
  have hk_range : k ∈ Finset.range (d + 1) := (Finset.mem_filter.mp hkS).1
  have hk_ne : gTilde k 0 ≠ 0 := (Finset.mem_filter.mp hkS).2
  have hgt_zero : ∀ j ≤ d, k < j → gTilde j 0 = 0 := by
    intro j hj_le hkj
    by_contra hj_ne
    have hjS : j ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), hj_ne⟩
    exact Nat.not_lt_of_ge (Finset.le_max' S j hjS) hkj
  have hall_eq : ∀ᶠ h in 𝓝 0, ∀ j ∈ Finset.range (d + 1), P j h = h ^ m * gTilde j h :=
    (Finset.eventually_all (Finset.range (d + 1))).mpr hP_eq
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp hall_eq
  let δ : ℝ := min ε (min δ₀ (1 / 2))
  have hδ : 0 < δ := lt_min hε (lt_min hδ₀ (by norm_num))
  have hquot_zero : ∀ h ∈ Set.Ioo 0 δ,
      (∑ j ∈ Finset.range (d + 1), gTilde j h * (Real.log h ^ j / Real.log h ^ k)) = 0 := by
    intro h hh
    have hh_pos : 0 < h := hh.1
    have hh_lt_δ : h < δ := hh.2
    have hh_eps : h ∈ Set.Ioo 0 ε := ⟨hh_pos, lt_of_lt_of_le hh_lt_δ (min_le_left _ _)⟩
    have hh_ball : h ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact lt_of_lt_of_le hh_lt_δ (le_trans (min_le_right _ _) (min_le_left _ _))
    have hh_lt_one : h < 1 :=
      lt_of_lt_of_le hh_lt_δ
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by norm_num)))
    have hlog_ne : Real.log h ≠ 0 := (Real.log_neg hh_pos hh_lt_one).ne
    have hm_ne : h ^ m ≠ 0 := pow_ne_zero m hh_pos.ne'
    have hlogk_ne : Real.log h ^ k ≠ 0 := pow_ne_zero k hlog_ne
    have hsum_h := hsum h hh_eps
    have hterm : ∀ j ∈ Finset.range (d + 1),
        gTilde j h * (Real.log h ^ j / Real.log h ^ k) =
          (P j h * Real.log h ^ j) / (h ^ m * Real.log h ^ k) := by
      intro j hj
      rw [hball hh_ball j hj]
      field_simp [hm_ne, hlogk_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hsum_h, zero_div]
  have hterm_lim : ∀ j ∈ Finset.range (d + 1),
      Tendsto (fun h : ℝ ↦ gTilde j h * (Real.log h ^ j / Real.log h ^ k))
        (𝓝[>] 0) (𝓝 (if j = k then gTilde k 0 else 0)) := by
    intro j hj_range
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_range)
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · simp only [hjk.ne, ↓reduceIte]
      have hg_lim : Tendsto (gTilde j) (𝓝[>] 0) (𝓝 (gTilde j 0)) :=
        (hgTilde_an j hj_le).continuousAt.continuousWithinAt
      have hlog_inv : Tendsto (fun h : ℝ ↦ (Real.log h)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
      have hpow_lim : Tendsto (fun h : ℝ ↦ (Real.log h)⁻¹ ^ (k - j)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hjk)] using hlog_inv.pow (k - j)
      have hcongr : (fun h : ℝ ↦ gTilde j h * (Real.log h ^ j / Real.log h ^ k)) =ᶠ[𝓝[>] 0]
          fun h : ℝ ↦ gTilde j h * (Real.log h)⁻¹ ^ (k - j) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with h hh
        have hlog_ne : Real.log h ≠ 0 := (Real.log_neg hh.1 hh.2).ne
        congr 1
        have hk_eq : Real.log h ^ k = Real.log h ^ j * Real.log h ^ (k - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjk.le]
        rw [hk_eq, div_mul_eq_div_div, div_self (pow_ne_zero j hlog_ne), one_div, inv_pow]
      refine Tendsto.congr' hcongr.symm ?_
      simpa using hg_lim.mul hpow_lim
    · simp only [↓reduceIte]
      have hg_lim : Tendsto (gTilde k) (𝓝[>] 0) (𝓝 (gTilde k 0)) :=
        (hgTilde_an k hj_le).continuousAt.continuousWithinAt
      have hcongr : (fun h : ℝ ↦ gTilde k h * (Real.log h ^ k / Real.log h ^ k)) =ᶠ[𝓝[>] 0]
          gTilde k := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with h hh
        have hlog_ne : Real.log h ≠ 0 := (Real.log_neg hh.1 hh.2).ne
        rw [div_self (pow_ne_zero k hlog_ne), mul_one]
      exact hg_lim.congr' hcongr.symm
    · simp only [hkj.ne', ↓reduceIte]
      have hj0 : gTilde j 0 = 0 := hgt_zero j hj_le hkj
      have hdsl_an : AnalyticAt ℝ (dslope (gTilde j) 0) 0 := (hgTilde_an j hj_le).dslope 0
      have hdsl_lim : Tendsto (dslope (gTilde j) 0) (𝓝[>] 0) (𝓝 (dslope (gTilde j) 0 0)) :=
        hdsl_an.continuousAt.continuousWithinAt
      have hmul_lim : Tendsto (fun h : ℝ ↦ dslope (gTilde j) 0 h * (h * Real.log h ^ (j - k)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hdsl_lim.mul (tendsto_self_mul_log_pow_nhdsGT_zero (j - k))
      have hcongr : (fun h : ℝ ↦ gTilde j h * (Real.log h ^ j / Real.log h ^ k)) =ᶠ[𝓝[>] 0]
          fun h : ℝ ↦ dslope (gTilde j) 0 h * (h * Real.log h ^ (j - k)) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with h hh
        have hlog_ne : Real.log h ≠ 0 := (Real.log_neg hh.1 hh.2).ne
        have hj_eq : Real.log h ^ j = Real.log h ^ k * Real.log h ^ (j - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hkj.le]
        have hgt_eq : gTilde j h = h * dslope (gTilde j) 0 h := by
          simpa [hj0, smul_eq_mul] using (sub_smul_dslope (gTilde j) 0 h).symm
        rw [hj_eq, mul_div_cancel_left₀ _ (pow_ne_zero k hlog_ne), hgt_eq]
        ring
      exact hmul_lim.congr' hcongr.symm
  have hsum_lim : Tendsto
      (fun h : ℝ ↦ ∑ j ∈ Finset.range (d + 1),
        gTilde j h * (Real.log h ^ j / Real.log h ^ k))
      (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.range (d + 1), if j = k then gTilde k 0 else 0)) :=
    tendsto_finset_sum_nhds (Finset.range (d + 1)) hterm_lim
  rw [Finset.sum_ite_eq' (Finset.range (d + 1)) k (fun _ ↦ gTilde k 0),
    ite_eq_left_iff.mpr fun hnot ↦ (hnot hk_range).elim] at hsum_lim
  have hzero_lim : Tendsto
      (fun h : ℝ ↦ ∑ j ∈ Finset.range (d + 1),
        gTilde j h * (Real.log h ^ j / Real.log h ^ k))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (mem_of_superset (Ioo_mem_nhdsGT hδ) fun h hh ↦ (hquot_zero h hh).symm)
  exact hk_ne (tendsto_nhds_unique hsum_lim hzero_lim)

private lemma not_eventually_quadratic_log_pos
    {k : ℕ} {A B C D : ℝ → ℝ}
    (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0)
    (hC : AnalyticAt ℝ C 0) (hD : AnalyticAt ℝ D 0)
    (hA0 : A 0 ≠ 0) :
    ¬ ∃ ε > 0, ∀ h ∈ Set.Ioo (0 : ℝ) ε,
      (h ^ (2 * k) * (A h * Real.log |h| + B h)) ^ 2 =
        C h * (h ^ (2 * k) * (A h * Real.log |h| + B h)) + D h := by
  rintro ⟨ε, hε, hquad⟩
  let P : ℕ → ℝ → ℝ
    | 0 => fun h ↦ h ^ (4 * k) * B h ^ 2 - C h * (h ^ (2 * k) * B h) - D h
    | 1 => fun h ↦ 2 * h ^ (4 * k) * A h * B h - C h * (h ^ (2 * k) * A h)
    | 2 => fun h ↦ h ^ (4 * k) * A h ^ 2
    | _ + 3 => 0
  have hP : ∀ j ≤ 2, AnalyticAt ℝ (P j) 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact (((analyticAt_id.pow (4 * k)).mul (hB.pow 2)).sub
        (hC.mul ((analyticAt_id.pow (2 * k)).mul hB))).sub hD
    · exact (((analyticAt_const.mul (analyticAt_id.pow (4 * k))).mul hA).mul hB).sub
        (hC.mul ((analyticAt_id.pow (2 * k)).mul hA))
    · exact (analyticAt_id.pow (4 * k)).mul (hA.pow 2)
  have hsum : ∀ h ∈ Set.Ioo (0 : ℝ) ε,
      ∑ j ∈ Finset.range 3, P j h * Real.log h ^ j = 0 := by
    intro h hh
    have hq := hquad h hh
    rw [abs_of_pos hh.1] at hq
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, P]
    have hpow4 : h ^ (4 * k) = (h ^ (2 * k)) ^ 2 := by
      rw [← pow_mul, show 2 * k * 2 = 4 * k by ring]
    rw [hpow4]
    linear_combination hq
  have hP2 : P 2 =ᶠ[𝓝 0] 0 :=
    AnalyticAt.eventuallyEq_zero_of_sum_log_pow_eq_zero hP hε hsum 2 le_rfl
  have hA_ev : A =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [nhdsWithin_le_nhds hP2, self_mem_nhdsWithin] with h hh hpos
    have hpos' : 0 < h := hpos
    have hmul : h ^ (4 * k) * A h ^ 2 = 0 := hh
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hpos'.ne'))
  have hA_lim0 : Tendsto A (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr' hA_ev.symm
  exact hA0 (tendsto_nhds_unique hA.continuousAt.continuousWithinAt hA_lim0)

/-- **Quadratic logarithmic non-cancellation**: if $A, B, C, D : \mathbb{R} \to \mathbb{R}$ are
real-analytic at $0$ with $A(0) \neq 0$, then $W(h) = h^{2k}(A(h) \log |h| + B(h))$ cannot
satisfy $W(h)^2 = C(h) W(h) + D(h)$ identically on any right neighborhood $(0, \varepsilon)$ or
left neighborhood $(-\varepsilon, 0)$ of $0$. -/
theorem AnalyticAt.not_eventually_quadratic_log_abs
    {k : ℕ} {A B C D : ℝ → ℝ}
    (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0)
    (hC : AnalyticAt ℝ C 0) (hD : AnalyticAt ℝ D 0)
    (hA0 : A 0 ≠ 0) :
    let W : ℝ → ℝ := fun h ↦ h ^ (2 * k) * (A h * Real.log |h| + B h)
    ¬ (∃ ε > 0, ∀ h ∈ Set.Ioo (0 : ℝ) ε, W h ^ 2 = C h * W h + D h) ∧
    ¬ (∃ ε > 0, ∀ h ∈ Set.Ioo (-ε) 0, W h ^ 2 = C h * W h + D h) := by
  intro W
  refine ⟨not_eventually_quadratic_log_pos hA hB hC hD hA0, ?_⟩
  rintro ⟨ε, hε, hquad⟩
  have hneg : AnalyticAt ℝ (fun h : ℝ ↦ -h) 0 := analyticAt_id.neg
  have h0 : -(0 : ℝ) = 0 := neg_zero
  have hA' : AnalyticAt ℝ (fun h ↦ A (-h)) 0 := (h0 ▸ hA).comp hneg
  have hB' : AnalyticAt ℝ (fun h ↦ B (-h)) 0 := (h0 ▸ hB).comp hneg
  have hC' : AnalyticAt ℝ (fun h ↦ C (-h)) 0 := (h0 ▸ hC).comp hneg
  have hD' : AnalyticAt ℝ (fun h ↦ D (-h)) 0 := (h0 ▸ hD).comp hneg
  have hA0' : A (-(0 : ℝ)) ≠ 0 := by simpa only [neg_zero] using hA0
  refine not_eventually_quadratic_log_pos (k := k) hA' hB' hC' hD' hA0' ⟨ε, hε, fun h hh ↦ ?_⟩
  have hmem : -h ∈ Set.Ioo (-ε) 0 := ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hq := hquad (-h) hmem
  have hpow : (-h) ^ (2 * k) = h ^ (2 * k) := by rw [pow_mul, pow_mul, neg_sq]
  simpa only [W, hpow, abs_neg] using hq

/-! ### 2. Punctured Connected Open Domains and Off-Center Radial Analyticity -/

private lemma segment_avoid_point_subsingleton
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y v s : E} (hxy : y - x ≠ 0) (hv : v ∉ ℝ ∙ (y - x)) (hxs : x ≠ s) :
    {u : ℝ | s ∈ segment ℝ x ((1 / 2 : ℝ) • (x + y) + u • v)}.Subsingleton := by
  intro u₁ hu₁ u₂ hu₂
  change s ∈ segment ℝ x ((1 / 2 : ℝ) • (x + y) + u₁ • v) at hu₁
  change s ∈ segment ℝ x ((1 / 2 : ℝ) • (x + y) + u₂ • v) at hu₂
  rw [segment_eq_image] at hu₁ hu₂
  rcases hu₁ with ⟨t₁, _, ht₁_eq⟩
  rcases hu₂ with ⟨t₂, _, ht₂_eq⟩
  dsimp only at ht₁_eq ht₂_eq
  have hexp : ∀ t u : ℝ,
      (1 - t) • x + t • ((1 / 2 : ℝ) • (x + y) + u • v) =
        x + (t / 2) • (y - x) + (t * u) • v := fun t u ↦ by module
  rw [hexp] at ht₁_eq ht₂_eq
  have ht₁ : t₁ ≠ 0 := by
    rintro rfl
    simp only [zero_div, zero_smul, add_zero, zero_mul] at ht₁_eq
    exact hxs ht₁_eq
  have hcoeff_v : t₁ * u₁ - t₂ * u₂ = 0 := by
    by_contra hc
    have hmul : (t₁ * u₁ - t₂ * u₂) •
        (v - ((t₂ - t₁) / 2 / (t₁ * u₁ - t₂ * u₂)) • (y - x)) = 0 := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hc]
      have hdiff : (t₁ * u₁ - t₂ * u₂) • v - ((t₂ - t₁) / 2) • (y - x) =
          (x + (t₁ / 2) • (y - x) + (t₁ * u₁) • v) -
            (x + (t₂ / 2) • (y - x) + (t₂ * u₂) • v) := by module
      rw [hdiff, ht₁_eq, ht₂_eq, sub_self]
    have hv_eq : v = ((t₂ - t₁) / 2 / (t₁ * u₁ - t₂ * u₂)) • (y - x) :=
      sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hc)
    exact hv (hv_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have htu : t₁ * u₁ = t₂ * u₂ := sub_eq_zero.mp hcoeff_v
  have ht_eq : t₁ = t₂ := by
    have hsm : ((t₁ - t₂) / 2) • (y - x) = 0 := by
      have hdiff : ((t₁ - t₂) / 2) • (y - x) =
          (x + (t₁ / 2) • (y - x) + (t₁ * u₁) • v) -
            (x + (t₂ / 2) • (y - x) + (t₂ * u₂) • v) := by
        rw [htu]
        module
      rw [hdiff, ht₁_eq, ht₂_eq, sub_self]
    have hhalf : (t₁ - t₂) / 2 = 0 := (smul_eq_zero.mp hsm).resolve_right hxy
    linarith
  exact mul_left_cancel₀ ht₁ (htu.trans (ht_eq ▸ rfl))

private lemma joinedIn_ball_sdiff_finite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (x₀ : E) {r : ℝ} {S : Set E} (hS : S.Finite)
    {a b : E} (ha : a ∈ Metric.ball x₀ r \ S) (hb : b ∈ Metric.ball x₀ r \ S) :
    JoinedIn (Metric.ball x₀ r \ S) a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ha
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hfin_span : Module.finrank ℝ (ℝ ∙ (b - a)) ≤ 1 := (finrank_span_singleton hba).le
  have hv_ex : ∃ v : E, v ∉ ℝ ∙ (b - a) := by
    by_contra hall
    push Not at hall
    have htop : (ℝ ∙ (b - a)) = ⊤ := top_unique fun x _ ↦ hall x
    have h1 : Module.finrank ℝ (ℝ ∙ (b - a)) = Module.finrank ℝ E := by rw [htop, finrank_top]
    have hle : Module.finrank ℝ E ≤ 1 := h1 ▸ hfin_span
    omega
  obtain ⟨v, hv⟩ := hv_ex
  have hv' : v ∉ ℝ ∙ (a - b) := by
    intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨t, rfl⟩
    exact hv (Submodule.mem_span_singleton.mpr ⟨-t, by module⟩)
  let m : E := (1 / 2 : ℝ) • (a + b)
  let c : ℝ → E := fun u ↦ m + u • v
  have hm_ball : m ∈ Metric.ball x₀ r := by
    have hm_eq : m = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by module
    rw [hm_eq]
    exact (convex_ball x₀ r) ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num)
  have hc_cont : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have hc_nhds : {u : ℝ | c u ∈ Metric.ball x₀ r} ∈ 𝓝 (0 : ℝ) :=
    hc_cont.continuousAt.preimage_mem_nhds (by simpa [c] using Metric.isOpen_ball.mem_nhds hm_ball)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hc_nhds
  let bad : Set ℝ := ⋃ s ∈ S,
    {u : ℝ | s ∈ segment ℝ a (c u) ∨ s ∈ segment ℝ b (c u)}
  have hbad_fin : bad.Finite := by
    refine hS.biUnion fun s hs ↦ ?_
    have ha_ne : a ≠ s := fun h ↦ ha.2 (h ▸ hs)
    have hb_ne : b ≠ s := fun h ↦ hb.2 (h ▸ hs)
    have h1 : {u : ℝ | s ∈ segment ℝ a (c u)}.Finite :=
      (segment_avoid_point_subsingleton hba hv ha_ne).finite
    have h2 : {u : ℝ | s ∈ segment ℝ b (c u)}.Finite := by
      have h2' := (segment_avoid_point_subsingleton hab' hv' hb_ne).finite
      simpa only [c, m, add_comm a b] using h2'
    exact h1.union h2
  obtain ⟨u, hu_Ioo, hu_nbad⟩ := ((Set.Ioo_infinite (by linarith : -δ < δ)).sdiff hbad_fin).nonempty
  have hcu_ball : c u ∈ Metric.ball x₀ r := by
    refine hδ_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hu_Ioo
  have hseg1 : segment ℝ a (c u) ⊆ Metric.ball x₀ r \ S := by
    intro z hz
    refine ⟨(convex_ball x₀ r).segment_subset ha.1 hcu_ball hz, fun hzS ↦ ?_⟩
    exact hu_nbad (mem_biUnion hzS (Or.inl hz))
  have hseg2 : segment ℝ (c u) b ⊆ Metric.ball x₀ r \ S := by
    intro z hz
    refine ⟨(convex_ball x₀ r).segment_subset hcu_ball hb.1 hz, fun hzS ↦ ?_⟩
    rw [segment_symm] at hz
    exact hu_nbad (mem_biUnion hzS (Or.inr hz))
  have hj1 : JoinedIn (Metric.ball x₀ r \ S) a (c u) :=
    (convex_segment a (c u)).isPathConnected ⟨a, left_mem_segment _ _ _⟩ |>.joinedIn
      a (left_mem_segment _ _ _) (c u) (right_mem_segment _ _ _) |>.mono hseg1
  have hj2 : JoinedIn (Metric.ball x₀ r \ S) (c u) b :=
    (convex_segment (c u) b).isPathConnected ⟨c u, left_mem_segment _ _ _⟩ |>.joinedIn
      (c u) (left_mem_segment _ _ _) b (right_mem_segment _ _ _) |>.mono hseg2
  exact hj1.trans hj2

private lemma isPathConnected_ball_sdiff_finite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (x₀ : E) {r : ℝ} (hr : 0 < r) {S : Set E} (hS : S.Finite) :
    IsPathConnected (Metric.ball x₀ r \ S) := by
  have hnontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hdim)
  have hne : (Metric.ball x₀ r \ S).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let f : ℝ → E := fun t ↦ x₀ + t • w
    have hf_inj : InjOn f (Set.Ioo 0 (r / ‖w‖)) := fun t₁ _ t₂ _ ht ↦
      smul_left_injective ℝ hw (add_left_cancel ht)
    have hf_sub : f '' Set.Ioo 0 (r / ‖w‖) ⊆ Metric.ball x₀ r := by
      rintro _ ⟨t, ht, rfl⟩
      dsimp only [f]
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact (lt_div_iff₀ hw_pos).mp ht.2
    have hinf : (Metric.ball x₀ r).Infinite :=
      ((Set.Ioo_infinite (div_pos hr hw_pos)).image hf_inj).mono hf_sub
    exact (hinf.sdiff hS).nonempty
  obtain ⟨p₀, hp₀⟩ := hne
  exact ⟨p₀, hp₀, fun y hy ↦ joinedIn_ball_sdiff_finite hdim x₀ hS hp₀ hy⟩

private lemma isOpen_ball_sdiff_subset {E : Type*} [PseudoMetricSpace E]
    {O S u : Set E} :
    IsOpen {x ∈ O | ∃ r > 0, Metric.ball x r ⊆ O ∧ Metric.ball x r \ S ⊆ u} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨_, r, hr, hrO, hru⟩
  refine ⟨r, hr, fun y hy ↦ ⟨hrO hy, r - dist y x, sub_pos.mpr (Metric.mem_ball.mp hy), ?_, ?_⟩⟩
  · intro z hz
    refine hrO ?_
    rw [Metric.mem_ball] at hz ⊢
    linarith [dist_triangle z y x]
  · rintro z ⟨hz, hzS⟩
    refine hru ⟨?_, hzS⟩
    rw [Metric.mem_ball] at hz ⊢
    linarith [dist_triangle z y x]

/-- **Connectedness of punctured open domains**: if $E$ is a real normed space with
$\dim_{\mathbb{R}} E \ge 2$, $O \subseteq E$ is open and connected, and $S \subseteq E$ is finite,
then $O \setminus S$ is connected. -/
theorem isConnected_open_sdiff_finite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {O S : Set E} (hO_open : IsOpen O) (hO_conn : IsConnected O) (hS : S.Finite) :
    IsConnected (O \ S) := by
  have hne : (O \ S).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hO_conn.nonempty
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO_open x₀ hx₀
    obtain ⟨y, hy⟩ := (isPathConnected_ball_sdiff_finite hdim x₀ hr hS).nonempty
    exact ⟨y, hrO hy.1, hy.2⟩
  refine ⟨hne, isPreconnected_iff_subset_of_disjoint.mpr fun u v hu hv hcov hdisj ↦ ?_⟩
  let U' : Set E := {x ∈ O | ∃ r > 0, Metric.ball x r ⊆ O ∧ Metric.ball x r \ S ⊆ u}
  let V' : Set E := {x ∈ O | ∃ r > 0, Metric.ball x r ⊆ O ∧ Metric.ball x r \ S ⊆ v}
  have hO_cov : O ⊆ U' ∪ V' := by
    intro x hx
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO_open x hx
    have hB_pre : IsPreconnected (Metric.ball x r \ S) :=
      (isPathConnected_ball_sdiff_finite hdim x hr hS).isConnected.isPreconnected
    have hB_sub : Metric.ball x r \ S ⊆ O \ S := Set.sdiff_subset_sdiff_left hrO
    have hB_cov : Metric.ball x r \ S ⊆ u ∪ v := hB_sub.trans hcov
    have hB_disj : (Metric.ball x r \ S) ∩ (u ∩ v) = ∅ :=
      Set.eq_empty_of_subset_empty
        (hdisj ▸ Set.inter_subset_inter_left (u ∩ v) hB_sub)
    rcases isPreconnected_iff_subset_of_disjoint.mp hB_pre u v hu hv hB_cov hB_disj with
      hBu | hBv
    · exact Or.inl ⟨hx, r, hr, hrO, hBu⟩
    · exact Or.inr ⟨hx, r, hr, hrO, hBv⟩
  have hO_disj : O ∩ (U' ∩ V') = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨_, ⟨_, r₁, hr₁, hr₁O, hr₁u⟩, ⟨_, r₂, hr₂, _, hr₂v⟩⟩
    obtain ⟨y, hy⟩ := (isPathConnected_ball_sdiff_finite hdim x (lt_min hr₁ hr₂) hS).nonempty
    have hy1 : y ∈ Metric.ball x r₁ \ S :=
      ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
    have hy2 : y ∈ Metric.ball x r₂ \ S :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩
    have hy_in : y ∈ (O \ S) ∩ (u ∩ v) := ⟨⟨hr₁O hy1.1, hy.2⟩, hr₁u hy1, hr₂v hy2⟩
    rw [hdisj] at hy_in
    exact hy_in
  rcases isPreconnected_iff_subset_of_disjoint.mp hO_conn.isPreconnected U' V'
      isOpen_ball_sdiff_subset isOpen_ball_sdiff_subset hO_cov hO_disj with hOU | hOV
  · left
    rintro x ⟨hxO, hxS⟩
    obtain ⟨_, r, hr, _, hru⟩ := hOU hxO
    exact hru ⟨Metric.mem_ball_self hr, hxS⟩
  · right
    rintro x ⟨hxO, hxS⟩
    obtain ⟨_, r, hr, _, hrv⟩ := hOV hxO
    exact hrv ⟨Metric.mem_ball_self hr, hxS⟩

/-- Global real analyticity of the squared Euclidean distance $x \mapsto \|x - y\|^2$ on any real
inner product space. -/
theorem analyticOnNhd_norm_sq_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : E) :
    AnalyticOnNhd ℝ (fun x : E ↦ ‖x - y‖ ^ 2) Set.univ := by
  have hbil : AnalyticOnNhd ℝ (fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ) Set.univ :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticOnNhd_bilinear Set.univ
  have hsub : AnalyticOnNhd ℝ (fun x : E ↦ x - y) Set.univ :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have hpair : AnalyticOnNhd ℝ (fun x : E ↦ (x - y, x - y)) Set.univ :=
    hsub.prod hsub
  have hcomp : AnalyticOnNhd ℝ (fun x : E ↦ ⟪x - y, x - y⟫_ℝ) Set.univ :=
    hbil.comp hpair (mapsTo_univ _ _)
  simpa only [real_inner_self_eq_norm_sq] using hcomp

/-- Off-center real analyticity on $E \setminus \{y\}$ of radial compositions
$x \mapsto g(\|x - y\|^2)$ for any function $g : \mathbb{R} \to \mathbb{R}$ that is real-analytic
on $(0, \infty)$. -/
theorem AnalyticOnNhd.comp_norm_sq_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Set.Ioi 0)) (y : E) :
    AnalyticOnNhd ℝ (fun x : E ↦ g (‖x - y‖ ^ 2)) {x | x ≠ y} :=
  hg.comp ((analyticOnNhd_norm_sq_sub y).mono (subset_univ _)) fun _ hx ↦
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

/-- Off-center real analyticity of even-order polyharmonic spline kernels
$x \mapsto \Phi_{2\nu}(x, y)$ on $E \setminus \{y\}$ for $\nu \ge 1$. -/
theorem analyticOnNhd_polyharmonicKernel_even
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : ℕ} (hν : 1 ≤ ν) (y : E) :
    AnalyticOnNhd ℝ (fun x : E ↦ RadialBasis.polyharmonicKernel (2 * ν) x y) {x | x ≠ y} := by
  rcases Nat.exists_eq_add_of_le' hν with ⟨m, rfl⟩
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ (m + 1) * Real.log s
  have hg : AnalyticOnNhd ℝ g (Set.Ioi 0) :=
    (analyticOnNhd_const.mul (analyticOnNhd_id.pow (m + 1))).mul analyticOnNhd_log
  refine (hg.comp_norm_sq_sub y).congr isOpen_ne fun x hx ↦ ?_
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [RadialBasis.polyharmonicKernel_def,
    RadialBasis.polyharmonicProfile_of_even (even_two_mul (m + 1))]
  dsimp only [g]
  rw [mul_comm 2 (m + 1), pow_mul, sq, Real.log_mul hr.ne' hr.ne']
  ring

/-- Off-center real analyticity on $E \setminus \{y\}$ of the radial Laplacian
$x \mapsto 4\nu \|x - y\|^{2(\nu - 1)}(\nu \log \|x - y\| + 1)$ of the even polyharmonic kernel for
$\nu \ge 1$. -/
theorem analyticOnNhd_tpsLaplacian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : ℕ} (hν : 1 ≤ ν) (y : E) :
    AnalyticOnNhd ℝ
      (fun x : E ↦
        4 * (ν : ℝ) * ‖x - y‖ ^ (2 * (ν - 1)) * ((ν : ℝ) * Real.log ‖x - y‖ + 1))
      {x | x ≠ y} := by
  rcases Nat.exists_eq_add_of_le' hν with ⟨m, rfl⟩
  let g : ℝ → ℝ := fun s ↦ 4 * ((m + 1 : ℕ) : ℝ) * s ^ m *
    ((((m + 1 : ℕ) : ℝ) / 2) * Real.log s + 1)
  have hg : AnalyticOnNhd ℝ g (Set.Ioi 0) :=
    (analyticOnNhd_const.mul (analyticOnNhd_id.pow m)).mul
      ((analyticOnNhd_const.mul analyticOnNhd_log).add analyticOnNhd_const)
  refine (hg.comp_norm_sq_sub y).congr isOpen_ne fun x hx ↦ ?_
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  dsimp only [g]
  rw [Nat.add_sub_cancel, mul_comm 2 m, pow_mul, sq, Real.log_mul hr.ne' hr.ne']
  ring

/-! ### 3. Zero-Measure Pullbacks and Product-Measure Helpers -/

/-- **Haar-measure zero-set theorem on punctured connected open sets**: if $E$ is a
finite-dimensional real normed space with $\dim_{\mathbb{R}} E \ge 2$, $\mu$ is an additive Haar
measure on $E$, $O \subseteq E$ is open and connected, $S \subseteq E$ is finite, and
$F : E \to \mathbb{R}$ is real-analytic on $O \setminus S$ and not identically zero on
$O \setminus S$, then $\mu \{x \in O \mid F(x) = 0\} = 0$. -/
theorem AnalyticOnNhd.measure_setOf_eq_zero_sdiff_finite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {O S : Set E} (hO_open : IsOpen O) (hO_conn : IsConnected O) (hS : S.Finite)
    {F : E → ℝ} (hF : AnalyticOnNhd ℝ F (O \ S)) (hne : ∃ x ∈ O \ S, F x ≠ 0) :
    μ {x ∈ O | F x = 0} = 0 := by
  have hOS_conn : IsConnected (O \ S) :=
    isConnected_open_sdiff_finite hdim hO_open hO_conn hS
  have hOS_null : μ {x ∈ O \ S | F x = 0} = 0 :=
    hF.measure_setOf_eq_zero hOS_conn.isPreconnected hne
  have hnontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hdim)
  have hS_null : μ S = 0 := hS.countable.measure_zero μ
  have hsub : {x ∈ O | F x = 0} ⊆ {x ∈ O \ S | F x = 0} ∪ S := by
    rintro x ⟨hxO, hxF⟩
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · exact Or.inl ⟨⟨hxO, hxS⟩, hxF⟩
  exact measure_mono_null hsub (measure_union_null hOS_null hS_null)

/-- **Finiteness of point preimages along regular real-analytic curves**: if $\gamma : \mathbb{R}
\to E$ is real-analytic on $[a, b]$ with $a < b$ and $\gamma'(t) \neq 0$ for all $t \in [a, b]$,
then $\{t \in [a, b] \mid \gamma(t) = Q\}$ is finite for every $Q \in E$. -/
theorem AnalyticOnNhd.finite_preimage_of_deriv_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {γ : ℝ → E}
    (hγ : AnalyticOnNhd ℝ γ (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, deriv γ t ≠ 0) (Q : E) :
    {t ∈ Set.Icc a b | γ t = Q}.Finite := by
  have hg : AnalyticOnNhd ℝ (fun t ↦ γ t - Q) (Set.Icc a b) :=
    hγ.sub analyticOnNhd_const
  have hne : ∃ t₀ ∈ Set.Icc a b, γ t₀ - Q ≠ 0 := by
    by_contra hall
    push Not at hall
    let t₀ : ℝ := (a + b) / 2
    have ht₀_Ioo : t₀ ∈ Set.Ioo a b := by dsimp only [t₀]; constructor <;> linarith
    have hev : γ =ᶠ[𝓝 t₀] fun _ ↦ Q := by
      filter_upwards [Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2] with t ht
      exact sub_eq_zero.mp (hall t ht)
    have hderiv : deriv γ t₀ = 0 := by
      rw [hev.deriv_eq, deriv_const]
    exact hreg t₀ (Set.Ioo_subset_Icc_self ht₀_Ioo) hderiv
  obtain ⟨t₀, ht₀, hgt₀⟩ := hne
  have hfin : {t ∈ Set.Icc a b | γ t - Q = 0}.Finite :=
    hg.finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_Icc ht₀ hgt₀ isCompact_Icc Subset.rfl
  simpa only [sub_eq_zero] using hfin

/-- **Zero-measure pullback along regular real-analytic curves**: if $\gamma : \mathbb{R} \to E$
is real-analytic on $[a, b]$ ($a < b$) with $\gamma'(t) \neq 0$ on $[a, b]$, $T \subseteq E$ is
finite, $F : E \to \mathbb{R}$ is real-analytic on $E \setminus T$, and $F \circ \gamma$ does not
vanish identically on any connected component of $(a, b) \setminus \gamma^{-1}(T)$, then
$\{t \in (a, b) \mid F(\gamma(t)) = 0\}$ has Lebesgue measure zero. -/
theorem AnalyticOnNhd.volume_Ioo_preimage_eq_zero_of_component_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {γ : ℝ → E}
    (hγ : AnalyticOnNhd ℝ γ (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, deriv γ t ≠ 0)
    {T : Set E} (hT : T.Finite)
    {F : E → ℝ} (hF : AnalyticOnNhd ℝ F (Set.univ \ T))
    (hcomp : ∀ t₀ ∈ Set.Ioo a b \ {t ∈ Set.Ioo a b | γ t ∈ T},
      ∃ t₁ ∈ connectedComponentIn (Set.Ioo a b \ {t ∈ Set.Ioo a b | γ t ∈ T}) t₀,
        F (γ t₁) ≠ 0) :
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      {t ∈ Set.Ioo a b | F (γ t) = 0} = 0 := by
  let St : Set ℝ := {t ∈ Set.Ioo a b | γ t ∈ T}
  let W : Set ℝ := Set.Ioo a b \ St
  have hSt_sub : St ⊆ ⋃ Q ∈ T, {t ∈ Set.Icc a b | γ t = Q} := by
    rintro t ⟨ht_Ioo, htT⟩
    exact mem_biUnion htT ⟨Set.Ioo_subset_Icc_self ht_Ioo, rfl⟩
  have hSt_fin : St.Finite :=
    (hT.biUnion fun Q _ ↦ hγ.finite_preimage_of_deriv_ne_zero hab hreg Q).subset hSt_sub
  have hW_open : IsOpen W := isOpen_Ioo.sdiff hSt_fin.isClosed
  have hFg_an : AnalyticOnNhd ℝ (F ∘ γ) W := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht.1
    have hgt_T : γ t ∈ Set.univ \ T := ⟨trivial, fun hmem ↦ ht.2 ⟨ht.1, hmem⟩⟩
    exact (hF (γ t) hgt_T).comp (hγ t ht_Icc)
  let QInt : ℚ × ℚ → Set ℝ := fun pq ↦ Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ)
  let I := {pq : ℚ × ℚ // QInt pq ⊆ W ∧ ∃ s ∈ QInt pq, F (γ s) ≠ 0}
  have hW_zero_sub : {t ∈ W | F (γ t) = 0} ⊆ ⋃ pq : I, {s ∈ QInt pq.val | F (γ s) = 0} := by
    rintro t ⟨htW, hft⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open t htW
    obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn (sub_lt_self t hε)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    have hpq_sub : QInt (p, q) ⊆ W := by
      intro s hs
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hp_lo, hs.1], by linarith [hq_hi, hs.2]⟩
    have ht_pq : t ∈ QInt (p, q) := ⟨hp_hi, hq_lo⟩
    have hpq_comp : QInt (p, q) ⊆ connectedComponentIn W t :=
      isPreconnected_Ioo.subset_connectedComponentIn ht_pq hpq_sub
    obtain ⟨t₁, ht₁_comp, hft₁⟩ := hcomp t htW
    have hpq_ne : ∃ s ∈ QInt (p, q), F (γ s) ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hsub_z : QInt (p, q) ⊆ {s ∈ connectedComponentIn W t | (F ∘ γ) s = 0} :=
        fun s hs ↦ ⟨hpq_comp hs, hzero s hs⟩
      have hint := interior_maximal hsub_z isOpen_Ioo
      rw [(hFg_an.mono (connectedComponentIn_subset W t)).interior_setOf_eq_zero_eq_empty
        isPreconnected_connectedComponentIn ⟨t₁, ht₁_comp, hft₁⟩, subset_empty_iff] at hint
      exact Set.Nonempty.ne_empty ⟨t, ht_pq⟩ hint
    exact mem_iUnion.mpr ⟨⟨(p, q), hpq_sub, hpq_ne⟩, ht_pq, hft⟩
  have hW_ctbl : {t ∈ W | F (γ t) = 0}.Countable := by
    refine Set.Countable.mono hW_zero_sub (Set.countable_iUnion fun pq : I ↦ ?_)
    exact (hFg_an.mono pq.property.1).countable_setOf_eq_zero isPreconnected_Ioo pq.property.2
  have hsub_all : {t ∈ Set.Ioo a b | F (γ t) = 0} ⊆ St ∪ {t ∈ W | F (γ t) = 0} := by
    rintro t ⟨ht_Ioo, hft⟩
    by_cases ht_St : t ∈ St
    · exact Or.inl ht_St
    · exact Or.inr ⟨⟨ht_Ioo, ht_St⟩, hft⟩
  exact (hSt_fin.countable.union hW_ctbl |>.mono hsub_all).measure_zero volume

/-- Fubini null-slice criterion for product measures: if `E` is measurable and `μ`-almost every
vertical slice `{y | (x, y) ∈ E}` has `ν`-measure zero, then `(μ.prod ν) E = 0`. -/
theorem MeasureTheory.Measure.prod_null_of_ae_slice_null
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
    {E : Set (α × β)} (hE : MeasurableSet E)
    (hslice : ∀ᵐ x ∂μ, ν {y | (x, y) ∈ E} = 0) :
    (μ.prod ν) E = 0 :=
  MeasureTheory.Measure.measure_prod_null_of_ae_null hE hslice

/-- Finite product of absolutely continuous $\sigma$-finite measures over `Fin n` is
absolutely continuous. -/
theorem MeasureTheory.Measure.absolutelyContinuous_pi_fin
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    {μ ν : ∀ i, MeasureTheory.Measure (α i)}
    [∀ i, MeasureTheory.SigmaFinite (μ i)] [∀ i, MeasureTheory.SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) :
    MeasureTheory.Measure.pi μ ≪ MeasureTheory.Measure.pi ν := by
  induction n with
  | zero =>
    rw [MeasureTheory.Measure.pi_of_empty μ, MeasureTheory.Measure.pi_of_empty ν]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have hmpμ := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).map_eq
    have hmpν := (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).map_eq
    have htail :
        MeasureTheory.Measure.pi (fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) ≪
          MeasureTheory.Measure.pi (fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j)) :=
      ih (fun j ↦ h ((0 : Fin (n + 1)).succAbove j))
    have hprod :
        (μ 0).prod
            (MeasureTheory.Measure.pi fun j : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove j)) ≪
          (ν 0).prod
            (MeasureTheory.Measure.pi fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j)) :=
      (h 0).prod htail
    have hmap : (MeasureTheory.Measure.pi μ).map e ≪ (MeasureTheory.Measure.pi ν).map e := by
      dsimp only [e]
      rw [hmpμ, hmpν]
      exact hprod
    have hmap2 := hmap.map e.symm.measurable
    have hsymm_μ : ((MeasureTheory.Measure.pi μ).map e).map e.symm =
        MeasureTheory.Measure.pi μ := by
      rw [MeasureTheory.Measure.map_map e.symm.measurable e.measurable,
        MeasurableEquiv.symm_comp_self, MeasureTheory.Measure.map_id]
    have hsymm_ν : ((MeasureTheory.Measure.pi ν).map e).map e.symm =
        MeasureTheory.Measure.pi ν := by
      rw [MeasureTheory.Measure.map_map e.symm.measurable e.measurable,
        MeasurableEquiv.symm_comp_self, MeasureTheory.Measure.map_id]
    rwa [hsymm_μ, hsymm_ν] at hmap2

end
