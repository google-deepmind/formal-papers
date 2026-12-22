module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Smooth Strictly Plurisubharmonic Exhaustions and Convex Weight Ramps

Under standard Lean axioms, smooth exhaustion and weight-approximation primitives on pseudoconvex
open subsets
`D ⊆ EuclideanSpace ℂ (Fin n)` used in the proof of the Demailly–Hörmander weighted `L²`
`∂̄`-existence theorem:

* `Complex.tauRamp`: the smooth convex nondecreasing transition ramp
  `t ↦ ∫ s in (0 : ℝ)..t, expNegInvGlue (s - 1 / 4)`.
* `Complex.exists_smooth_convex_ramp_ge`: rapidly growing `C^∞` convex ramp vanishing on `(-∞, k₀]`
  whose value and first derivative dominate a prescribed sequence `M : ℕ → ℝ`.
* `Complex.exists_smooth_strictly_psh_exhaustion_of_isPseudoconvex`: Hörmander's smooth strictly
  plurisubharmonic exhaustion theorem (`ContDiffOn ℝ ∞ Ψ D`, `0 ≤ Ψ`,
  `‖v‖ ^ 2 ≤ (TauCeti.leviForm Ψ z v v).re`, and compact sublevel sets).
* `Complex.exists_smooth_weight_between`: smooth `C^∞` approximation `φ` on an open set `D`
  sandwiching a continuous weight `ρ ≤ φ ≤ ρ + Real.log 2`.
-/

@[expose] public section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution NNReal Topology

namespace Complex

/-! ### Smooth Convex Transition Ramp -/

section SmoothConvexRamp

/-- Smooth convex nondecreasing ramp vanishing on `(-∞, 1 / 4]` and strictly positive with strictly
positive first and second derivatives on `(1 / 4, ∞)`. -/
noncomputable def tauRamp (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, expNegInvGlue (s - 1 / 4)

/-- Derivative of `Complex.tauRamp`. -/
theorem hasDerivAt_tauRamp (t : ℝ) :
    HasDerivAt tauRamp (expNegInvGlue (t - 1 / 4)) t := by
  have hcont : Continuous (fun s : ℝ ↦ expNegInvGlue (s - 1 / 4)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_id.sub continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- `deriv Complex.tauRamp t = expNegInvGlue (t - 1 / 4)`. -/
theorem deriv_tauRamp (t : ℝ) : deriv tauRamp t = expNegInvGlue (t - 1 / 4) :=
  (hasDerivAt_tauRamp t).deriv

/-- `Complex.tauRamp` is `C^∞` on `ℝ`. -/
theorem contDiff_tauRamp : ContDiff ℝ ∞ tauRamp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_tauRamp t).differentiableAt, ?_⟩
  rw [show deriv tauRamp = fun t : ℝ ↦ expNegInvGlue (t - 1 / 4) from funext deriv_tauRamp]
  exact ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const))

/-- `Complex.tauRamp` vanishes on `(-∞, 1 / 4]`. -/
theorem tauRamp_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : tauRamp t = 0 := by
  unfold tauRamp
  have hzero : EqOn (fun s : ℝ ↦ expNegInvGlue (s - 1 / 4)) (fun _ ↦ (0 : ℝ)) (uIcc 0 t) := by
    intro s hs
    have hs_le : s ≤ max 0 t := (mem_uIcc.mp hs).elim (fun h ↦ h.2.trans (le_max_right _ _))
      (fun h ↦ h.2.trans (le_max_left _ _))
    exact expNegInvGlue.zero_of_nonpos
      (by linarith [max_le (by norm_num : (0 : ℝ) ≤ 1 / 4) ht])
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- `Complex.tauRamp` is monotone nondecreasing on `ℝ`. -/
theorem monotone_tauRamp : Monotone tauRamp :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_tauRamp t).differentiableAt)
    fun t ↦ by rw [deriv_tauRamp]; exact expNegInvGlue.nonneg _

/-- `Complex.tauRamp` is nonnegative everywhere. -/
theorem tauRamp_nonneg (t : ℝ) : 0 ≤ tauRamp t := by
  rcases le_or_gt t (1 / 4) with ht | ht
  · rw [tauRamp_eq_zero_of_le ht]
  · rw [← tauRamp_eq_zero_of_le (le_refl (1 / 4))]
    exact monotone_tauRamp ht.le

/-- `Complex.tauRamp` is strictly positive on `(1 / 4, ∞)`. -/
theorem tauRamp_pos_of_gt {t : ℝ} (ht : 1 / 4 < t) : 0 < tauRamp t := by
  have hcont : Continuous (fun s : ℝ ↦ expNegInvGlue (s - 1 / 4)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_id.sub continuous_const)
  have hsplit : tauRamp t = ∫ s in (1 / 4 : ℝ)..t, expNegInvGlue (s - 1 / 4) := by
    unfold tauRamp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 4)) (hcont.intervalIntegrable (1 / 4) t)]
    have h0 : ∫ s in (0 : ℝ)..(1 / 4 : ℝ), expNegInvGlue (s - 1 / 4) = 0 :=
      tauRamp_eq_zero_of_le le_rfl
    linarith
  rw [hsplit]
  exact intervalIntegral.integral_pos ht hcont.continuousOn
    (fun s _ ↦ expNegInvGlue.nonneg _)
    ⟨t, ⟨ht.le, le_rfl⟩, expNegInvGlue.pos_of_pos (sub_pos.mpr ht)⟩

/-- Nonnegativity of `deriv Complex.tauRamp`. -/
theorem deriv_tauRamp_nonneg (t : ℝ) : 0 ≤ deriv tauRamp t := by
  rw [deriv_tauRamp]; exact expNegInvGlue.nonneg _

/-- Nonnegativity of `iteratedDeriv 2 Complex.tauRamp`. -/
theorem iteratedDeriv_two_tauRamp_nonneg (t : ℝ) : 0 ≤ iteratedDeriv 2 tauRamp t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv tauRamp = fun s : ℝ ↦ expNegInvGlue (s - 1 / 4) from funext deriv_tauRamp]
  have hmono : Monotone (fun s : ℝ ↦ expNegInvGlue (s - 1 / 4)) :=
    fun a b hab ↦ expNegInvGlue.monotone (sub_le_sub_right hab _)
  exact hmono.deriv_nonneg

/-- Given any threshold `k₀ : ℝ` and growth sequence `M : ℕ → ℝ`, there exists a `C^∞` convex
nondecreasing function `χ : ℝ → ℝ` vanishing on `(-∞, k₀]` whose value and derivative both
dominate `M k` on `[k₀ + k + 1, ∞)` for every `k : ℕ`. -/
theorem exists_smooth_convex_ramp_ge (k₀ : ℝ) (M : ℕ → ℝ) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ t ≤ k₀, χ t = 0) ∧
      (∀ t, 0 ≤ χ t ∧ 0 ≤ deriv χ t ∧ 0 ≤ iteratedDeriv 2 χ t) ∧
      ∀ k : ℕ, ∀ t, k₀ + (k : ℝ) + 1 ≤ t → M k ≤ χ t ∧ M k ≤ deriv χ t := by
  set c : ℝ := min (tauRamp 1) (expNegInvGlue (3 / 4))
  have hc_pos : 0 < c :=
    lt_min (tauRamp_pos_of_gt (by norm_num)) (expNegInvGlue.pos_of_pos (by norm_num))
  let a : ℕ → ℝ := fun k ↦ max 0 (M k / c)
  have ha_nonneg (k : ℕ) : 0 ≤ a k := le_max_left _ _
  let term : ℕ → ℝ → ℝ := fun k t ↦ a k * tauRamp (t - (k₀ + k))
  let χ : ℝ → ℝ := fun t ↦ ∑' k : ℕ, term k t
  have hterm_zero {k : ℕ} {t : ℝ} (ht : t ≤ k₀ + k + 1 / 4) : term k t = 0 := by
    simp only [term, tauRamp_eq_zero_of_le (by linarith : t - (k₀ + k) ≤ 1 / 4), mul_zero]
  have hfin (N : ℕ) : ∀ t < k₀ + N + 1 / 4, ∀ k ∉ Finset.range N, term k t = 0 := by
    intro t ht k hk
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hk))
    exact hterm_zero (by linarith)
  have hχ_eq_sum (N : ℕ) {t : ℝ} (ht : t < k₀ + N + 1 / 4) :
      χ t = ∑ k ∈ Finset.range N, term k t :=
    tsum_eq_sum (hfin N t ht)
  have hχ_ev (t : ℝ) (M₀ : ℕ) :
      ∃ N : ℕ, M₀ ≤ N ∧ χ =ᶠ[𝓝 t] fun s ↦ ∑ k ∈ Finset.range N, term k s := by
    let N : ℕ := max M₀ (Nat.floor (max 0 (t - k₀)) + 1)
    refine ⟨N, le_max_left _ _, ?_⟩
    have htN : t < k₀ + (N : ℝ) + 1 / 4 := by
      have hlt : max 0 (t - k₀) < (Nat.floor (max 0 (t - k₀)) + 1 : ℝ) := Nat.lt_floor_add_one _
      have hmax : t - k₀ ≤ max 0 (t - k₀) := le_max_right _ _
      have hle : (Nat.floor (max 0 (t - k₀)) + 1 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_max_right M₀ _
      linarith
    filter_upwards [isOpen_Iio.mem_nhds htN] with s hs
    exact hχ_eq_sum N hs
  have hterm_cinf (k : ℕ) : ContDiff ℝ ∞ (term k) :=
    contDiff_const.mul (contDiff_tauRamp.comp (contDiff_id.sub contDiff_const))
  have hχ_cinf : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    obtain ⟨N, _, hN⟩ := hχ_ev t 0
    exact (ContDiff.sum fun k _ ↦ hterm_cinf k).contDiffAt.congr_of_eventuallyEq hN
  have hderiv_tauRamp_cinf : ContDiff ℝ ∞ (deriv tauRamp) := by
    rw [show deriv tauRamp = fun s : ℝ ↦ expNegInvGlue (s - 1 / 4) from funext deriv_tauRamp]
    exact (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
  have hderiv_term (k : ℕ) (t : ℝ) :
      deriv (term k) t = a k * deriv tauRamp (t - (k₀ + k)) := by
    have hd : HasDerivAt (term k) (a k * deriv tauRamp (t - (k₀ + k))) t := by
      simpa only [term, Function.comp_def, id_eq, deriv_tauRamp, mul_one] using
        ((hasDerivAt_tauRamp (t - (k₀ + k))).comp t
          ((hasDerivAt_id t).sub_const (k₀ + k))).const_mul (a k)
    exact hd.deriv
  have hd2_term (k : ℕ) (t : ℝ) :
      iteratedDeriv 2 (term k) t = a k * iteratedDeriv 2 tauRamp (t - (k₀ + k)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (term k) = fun s ↦ a k * deriv tauRamp (s - (k₀ + k)) from funext (hderiv_term k)]
    have hd1 : DifferentiableAt ℝ (deriv tauRamp) (t - (k₀ + k)) :=
      hderiv_tauRamp_cinf.differentiable (by simp) _
    have hcomp : HasDerivAt (fun s ↦ a k * deriv tauRamp (s - (k₀ + k)))
        (a k * (deriv (deriv tauRamp) (t - (k₀ + k)) * 1)) t := by
      simpa only [Function.comp_def, id_eq] using
        (hd1.hasDerivAt.comp t ((hasDerivAt_id t).sub_const (k₀ + k))).const_mul (a k)
    rw [hcomp.deriv, mul_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hsum_d1_eq (N : ℕ) (t : ℝ) (hN : χ =ᶠ[𝓝 t] fun s ↦ ∑ j ∈ Finset.range N, term j s) :
      deriv χ t = ∑ j ∈ Finset.range N, deriv (term j) t := by
    rw [hN.deriv_eq, deriv_fun_sum fun j _ ↦ (hterm_cinf j).differentiable (by simp) t]
  refine ⟨χ, hχ_cinf, fun t ht ↦ ?_, fun t ↦ ?_, fun k t ht ↦ ?_⟩
  · rw [hχ_eq_sum 0 (by push_cast; linarith), Finset.sum_range_zero]
  · obtain ⟨N, _, hN⟩ := hχ_ev t 0
    have hsum_val : χ t = ∑ j ∈ Finset.range N, term j t := hN.self_of_nhds
    have hsum_d1 := hsum_d1_eq N t hN
    have hsum_d2 : iteratedDeriv 2 χ t = ∑ j ∈ Finset.range N, iteratedDeriv 2 (term j) t := by
      rw [hN.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1_eq : deriv (fun s ↦ ∑ j ∈ Finset.range N, term j s) =
          fun s ↦ ∑ j ∈ Finset.range N, deriv (term j) s := funext fun s ↦
        deriv_fun_sum fun j _ ↦ (hterm_cinf j).differentiable (by simp) s
      rw [hd1_eq, deriv_fun_sum fun j _ ↦ by
        rw [show deriv (term j) = fun s ↦ a j * deriv tauRamp (s - (k₀ + j)) from
          funext (hderiv_term j)]
        exact (contDiff_const.mul
          (hderiv_tauRamp_cinf.comp (contDiff_id.sub contDiff_const))).differentiable (by simp) t]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum_val]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nonneg j) (tauRamp_nonneg _)
    · rw [hsum_d1]
      exact Finset.sum_nonneg fun j _ ↦ by
        rw [hderiv_term]; exact mul_nonneg (ha_nonneg j) (deriv_tauRamp_nonneg _)
    · rw [hsum_d2]
      exact Finset.sum_nonneg fun j _ ↦ by
        rw [hd2_term]; exact mul_nonneg (ha_nonneg j) (iteratedDeriv_two_tauRamp_nonneg _)
  · obtain ⟨N, hN_ge, hN⟩ := hχ_ev t (k + 1)
    have hk_mem : k ∈ Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN_ge)
    have h_akc : M k ≤ a k * c := by
      calc M k = (M k / c) * c := (div_mul_cancel₀ _ hc_pos.ne').symm
        _ ≤ a k * c := mul_le_mul_of_nonneg_right (le_max_right _ _) hc_pos.le
    refine ⟨?_, ?_⟩
    · rw [hN.self_of_nhds]
      have hterm_ge : M k ≤ term k t := by
        calc M k ≤ a k * c := h_akc
          _ ≤ a k * tauRamp 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (ha_nonneg k)
          _ ≤ a k * tauRamp (t - (k₀ + k)) :=
              mul_le_mul_of_nonneg_left (monotone_tauRamp (by linarith)) (ha_nonneg k)
      exact hterm_ge.trans (Finset.single_le_sum (f := fun j ↦ term j t)
        (fun j _ ↦ mul_nonneg (ha_nonneg j) (tauRamp_nonneg _)) hk_mem)
    · rw [hsum_d1_eq N t hN]
      have hterm_d_ge : M k ≤ deriv (term k) t := by
        rw [hderiv_term, deriv_tauRamp]
        calc M k ≤ a k * c := h_akc
          _ ≤ a k * expNegInvGlue (3 / 4) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (ha_nonneg k)
          _ ≤ a k * expNegInvGlue (t - (k₀ + k) - 1 / 4) :=
              mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith)) (ha_nonneg k)
      exact hterm_d_ge.trans (Finset.single_le_sum (f := fun j ↦ deriv (term j) t)
        (fun j _ ↦ by rw [hderiv_term]; exact mul_nonneg (ha_nonneg j) (deriv_tauRamp_nonneg _))
        hk_mem)

end SmoothConvexRamp

/-! ### Smooth Strictly Plurisubharmonic Exhaustion -/

section SmoothPshExhaustion

private lemma isPlurisubharmonicOn_max_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {D : Set V} {ψ : V → ℝ} (hψ_cont : ContinuousOn ψ D)
    (hψ_psh : IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) D) :
    IsPlurisubharmonicOn (fun z ↦ (max (ψ z) 0 : EReal)) D := by
  have hcont_max : ContinuousOn (fun z ↦ max (ψ z) 0) D := hψ_cont.sup continuousOn_const
  refine (isPlurisubharmonicOn_coe_iff hcont_max).2 fun z hz v hdisc ↦ ?_
  have hψ_circ : ψ z ≤ Real.circleAverage (fun ζ ↦ ψ (z + ζ • v)) 0 1 :=
    hψ_psh.le_circleAverage hψ_cont hz hdisc
  have hcont_g : Continuous fun θ : ℝ ↦ ψ (z + circleMap 0 1 θ • v) :=
    hψ_cont.comp_continuous (by fun_prop) fun θ ↦
      hdisc ⟨circleMap 0 1 θ, by simp [mem_closedBall], rfl⟩
  have hcont_m : Continuous fun θ : ℝ ↦ max (ψ (z + circleMap 0 1 θ • v)) 0 :=
    hcont_g.sup continuous_const
  have hle1 : Real.circleAverage (fun ζ ↦ ψ (z + ζ • v)) 0 1 ≤
      Real.circleAverage (fun ζ ↦ max (ψ (z + ζ • v)) 0) 0 1 := by
    simp only [Real.circleAverage_def, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hcont_g.intervalIntegrable _ _) (hcont_m.intervalIntegrable _ _) fun θ _ ↦ le_max_left _ _)
      (by positivity)
  have hle0 : 0 ≤ Real.circleAverage (fun ζ ↦ max (ψ (z + ζ • v)) 0) 0 1 := by
    simp only [Real.circleAverage_def, smul_eq_mul]
    refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ le_max_right _ _)
  exact max_le (hψ_circ.trans hle1) hle0

private lemma exists_pos_radius_closedBall_subset {E : Type*} [NormedAddCommGroup E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, closedBall z (2 * r) ⊆ U := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, by simp⟩
  · have hopen_r (z : E) : ∃ r > 0, z ∈ K → closedBall z (4 * r) ⊆ U := by
      by_cases hz : z ∈ K
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z (hKU hz)
        exact ⟨δ / 5, by linarith, fun _ ↦ (closedBall_subset_ball (by linarith)).trans hball⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hz⟩
    choose r hr_pos hr_sub using hopen_r
    obtain ⟨t', ht'⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.val (r z.val))
      (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr_pos z)⟩)
    rcases t'.eq_empty_or_nonempty with rfl | ht'ne
    · obtain ⟨z₀, hz₀⟩ := hKne; exfalso; simpa using ht' hz₀
    · let r₀ : ℝ := t'.inf' ht'ne fun c ↦ r c.val
      have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff ht'ne).2 fun c _ ↦ hr_pos c.val
      refine ⟨r₀, hr₀_pos, fun z hz w hw ↦ ?_⟩
      obtain ⟨c, hct', hzc⟩ := mem_iUnion₂.mp (ht' hz)
      have hr₀_le : r₀ ≤ r c.val := Finset.inf'_le (fun x : K ↦ r x.val) hct'
      have hwc : dist w c.val ≤ 4 * r c.val := by
        calc dist w c.val ≤ dist w z + dist z c.val := dist_triangle w z c.val
          _ ≤ 2 * r₀ + r c.val := add_le_add (mem_closedBall.mp hw) (mem_ball.mp hzc).le
          _ ≤ 4 * r c.val := by linarith
      exact hr_sub c.val c.property (mem_closedBall.mpr hwc)

private lemma exists_smooth_strictly_psh_approx_on_compact {n : ℕ}
    {D K L : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K)
    (hL : IsCompact L) (hLD : L ⊆ D) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ z ∈ K, closedBall z (2 * r₀) ⊆ L)
    {ψ₁ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ₁_cont : ContinuousOn ψ₁ D)
    (hψ₁_psh : IsPlurisubharmonicOn (fun z ↦ (ψ₁ z : EReal)) D) :
    ∃ g : EuclideanSpace ℂ (Fin n) → ℝ, ∃ ε : ℝ,
      0 < ε ∧ ContDiff ℝ ∞ g ∧
      (∀ z ∈ K, |g z - ψ₁ z| < 1 / 8) ∧
      ∀ z ∈ K, ∀ v : EuclideanSpace ℂ (Fin n),
        ε * ‖v‖ ^ 2 ≤ (TauCeti.leviForm g z v v).re := by
  have hunif : UniformContinuousOn ψ₁ L :=
    hL.uniformContinuousOn_of_continuous (hψ₁_cont.mono hLD)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (1 / 16) (by norm_num)
  let r : ℝ := min r₀ (δ / 2)
  have hr_pos : 0 < r := lt_min hr₀ (by linarith)
  let b : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) :=
    ⟨r / 2, r, by linarith, by linarith⟩
  let f : EuclideanSpace ℂ (Fin n) → ℝ := L.indicator ψ₁
  have hf_loc : LocallyIntegrable f volume := by
    have hint : Integrable f volume := by
      rw [integrable_indicator_iff hL.isClosed.measurableSet]
      exact (hψ₁_cont.mono hLD).integrableOn_compact hL
    exact hint.locallyIntegrable
  let h : EuclideanSpace ℂ (Fin n) → ℝ := b.normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hh_cinf : ContDiff ℝ ∞ h :=
    b.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (b.contDiff_normed (n := (⊤ : ℕ∞))) hf_loc
  let W : Set (EuclideanSpace ℂ (Fin n)) := ⋃ c ∈ K, ball c r
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hKW : K ⊆ W := fun z hz ↦ mem_biUnion hz (mem_ball_self hr_pos)
  have hW_ball : ∀ z ∈ W, closedBall z r ⊆ L := by
    intro z hz w hw
    obtain ⟨c, hcK, hzc⟩ := mem_iUnion₂.mp hz
    have hwc : dist w c ≤ 2 * r₀ := by
      calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
        _ ≤ r + r := add_le_add (mem_closedBall.mp hw) (mem_ball.mp hzc).le
        _ ≤ 2 * r₀ := by linarith [min_le_left r₀ (δ / 2)]
    exact hball c hcK (mem_closedBall.mpr hwc)
  have hh_eq_on_W (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ W) :
      h z = ∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
        b.normed volume y * ψ₁ (z - y) := by
    change ∫ y, b.normed volume y * f (z - y) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
      have hzy : z - y ∈ closedBall z r := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact mem_closedBall_zero_iff.mp hy
      simp only [f, indicator_of_mem (hW_ball z hz hzy)]
    · intro y hy
      have hnot : y ∉ Function.support (b.normed volume) := by
        rw [b.support_normed_eq]
        exact fun hmem ↦ hy (ball_subset_closedBall hmem)
      rw [Function.notMem_support.mp hnot, zero_mul]
  have hh_psh : IsPlurisubharmonicOn (fun z ↦ (h z : EReal)) W := by
    refine (isPlurisubharmonicOn_coe_iff hh_cinf.continuous.continuousOn).2 fun z hz v hdisc ↦ ?_
    have hF_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℂ (Fin n) ↦
        b.normed volume p.2 * ψ₁ (z + circleMap 0 1 p.1 • v - p.2))
        (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall 0 r) := by
      refine ((b.continuous_normed.comp continuous_snd).continuousOn).mul ?_
      refine hψ₁_cont.comp (by fun_prop) fun p hp ↦ ?_
      have hmemW : z + circleMap 0 1 p.1 • v ∈ W :=
        hdisc ⟨circleMap 0 1 p.1, by simp [mem_closedBall], rfl⟩
      have hsub : z + circleMap 0 1 p.1 • v - p.2 ∈ closedBall (z + circleMap 0 1 p.1 • v) r := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact mem_closedBall_zero_iff.mp hp.2
      exact hLD (hW_ball _ hmemW hsub)
    have hF_int : Integrable (fun p : ℝ × EuclideanSpace ℂ (Fin n) ↦
        b.normed volume p.2 * ψ₁ (z + circleMap 0 1 p.1 • v - p.2))
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (closedBall (0 : EuclideanSpace ℂ (Fin n)) r))) := by
      rw [Measure.prod_restrict]
      exact (hF_cont.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall 0 r))).mono_set
        (prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hswap : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
            b.normed volume y * ψ₁ (z + circleMap 0 1 θ • v - y) =
        ∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
          ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            b.normed volume y * ψ₁ (z + circleMap 0 1 θ • v - y) :=
      MeasureTheory.integral_integral_swap hF_int
    have hcirc_eq : Real.circleAverage (fun ζ ↦ h (z + ζ • v)) 0 1 =
        ∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
          b.normed volume y * Real.circleAverage (fun ζ ↦ ψ₁ ((z - y) + ζ • v)) 0 1 := by
      rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hcongr : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), h (z + circleMap 0 1 θ • v) =
          ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
              b.normed volume y * ψ₁ (z + circleMap 0 1 θ • v - y) :=
        setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦
          hh_eq_on_W _ (hdisc ⟨circleMap 0 1 θ, by simp [mem_closedBall], rfl⟩)
      rw [hcongr, hswap, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ ?_
      rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_const_mul]
      have harg : (fun θ : ℝ ↦ ψ₁ (z + circleMap 0 1 θ • v - y)) =
          fun θ : ℝ ↦ ψ₁ (z - y + circleMap 0 1 θ • v) := by
        ext θ; congr 1; abel
      rw [harg]; ring
    rw [hh_eq_on_W z hz, hcirc_eq]
    have hint_lhs : IntegrableOn (fun y ↦ b.normed volume y * ψ₁ (z - y))
        (closedBall (0 : EuclideanSpace ℂ (Fin n)) r) volume := by
      refine (b.continuous_normed.continuousOn.mul
        (hψ₁_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ ?_)
        ).integrableOn_compact (isCompact_closedBall 0 r)
      have hzy : z - y ∈ closedBall z r := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact mem_closedBall_zero_iff.mp hy
      exact hLD (hW_ball z hz hzy)
    have hint_rhs : IntegrableOn (fun y ↦ b.normed volume y *
        Real.circleAverage (fun ζ ↦ ψ₁ (z - y + ζ • v)) 0 1)
        (closedBall (0 : EuclideanSpace ℂ (Fin n)) r) volume := by
      have hswap_int := hF_int.swap.integral_prod_left
      refine (hswap_int.const_mul (2 * Real.pi)⁻¹).congr (.of_forall fun y ↦ ?_)
      simp only [Function.comp_apply, Prod.swap_prod_mk]
      rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_const_mul]
      have harg : (fun θ : ℝ ↦ ψ₁ (z + circleMap 0 1 θ • v - y)) =
          fun θ : ℝ ↦ ψ₁ (z - y + circleMap 0 1 θ • v) := by
        ext θ; congr 1; abel
      rw [harg]; ring
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_closedBall fun y hy ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed y)
    have hzy_W : z - y ∈ D := by
      have hzy : z - y ∈ closedBall z r := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact mem_closedBall_zero_iff.mp hy
      exact hLD (hW_ball z hz hzy)
    refine hψ₁_psh.le_circleAverage hψ₁_cont hzy_W ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    have hmemW : z + ζ • v ∈ W := hdisc ⟨ζ, hζ, rfl⟩
    have hsub : z - y + ζ • v ∈ closedBall (z + ζ • v) r := by
      rw [mem_closedBall, dist_eq_norm]
      have : z - y + ζ • v - (z + ζ • v) = -y := by abel
      rw [this, norm_neg]
      exact mem_closedBall_zero_iff.mp hy
    exact hLD (hW_ball _ hmemW hsub)
  have hh_levi (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ W) (v : EuclideanSpace ℂ (Fin n)) :
      0 ≤ (TauCeti.leviForm h z v v).re :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hW_open
      (hh_cinf.of_le (by simp)).contDiffOn).1 hh_psh z hz v
  have hh_close (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ K) : |h z - ψ₁ z| ≤ 1 / 16 := by
    have hzW : z ∈ W := hKW hz
    have h1 : ∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r, b.normed volume y = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact b.integral_normed
      · intro y hy
        have hnot : y ∉ Function.support (b.normed volume) := by
          rw [b.support_normed_eq]; exact fun hm ↦ hy (ball_subset_closedBall hm)
        exact Function.notMem_support.mp hnot
    have hsub : h z - ψ₁ z = ∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
        b.normed volume y * (ψ₁ (z - y) - ψ₁ z) := by
      rw [hh_eq_on_W z hzW]
      have hint1 : IntegrableOn (fun y ↦ b.normed volume y * ψ₁ (z - y))
          (closedBall (0 : EuclideanSpace ℂ (Fin n)) r) volume := by
        refine (b.continuous_normed.continuousOn.mul
          (hψ₁_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ ?_)
          ).integrableOn_compact (isCompact_closedBall 0 r)
        have hzy : z - y ∈ closedBall z r := by
          rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact mem_closedBall_zero_iff.mp hy
        exact hLD (hW_ball z hzW hzy)
      have hint2 : IntegrableOn (fun y ↦ b.normed volume y * ψ₁ z)
          (closedBall (0 : EuclideanSpace ℂ (Fin n)) r) volume :=
        (b.integrable_normed.integrableOn).mul_const (ψ₁ z)
      have hmul_sub : (fun y ↦ b.normed volume y * (ψ₁ (z - y) - ψ₁ z)) =
          fun y ↦ b.normed volume y * ψ₁ (z - y) - b.normed volume y * ψ₁ z := by
        ext y; ring
      rw [hmul_sub, integral_sub hint1 hint2, integral_mul_const, h1, one_mul]
    rw [hsub]
    calc |∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
            b.normed volume y * (ψ₁ (z - y) - ψ₁ z)|
        ≤ ∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
            |b.normed volume y * (ψ₁ (z - y) - ψ₁ z)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
            b.normed volume y * (1 / 16 : ℝ) := by
          refine setIntegral_mono_on ?_ ((b.integrable_normed.integrableOn).mul_const _)
            measurableSet_closedBall fun y hy ↦ ?_
          · have hint1 : IntegrableOn (fun y ↦ b.normed volume y * (ψ₁ (z - y) - ψ₁ z))
                (closedBall (0 : EuclideanSpace ℂ (Fin n)) r) volume := by
              refine (b.continuous_normed.continuousOn.mul
                ((hψ₁_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ by
                  have hzy : z - y ∈ closedBall z r := by
                    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
                    exact mem_closedBall_zero_iff.mp hy
                  exact hLD (hW_ball z hzW hzy)).sub continuousOn_const)
                ).integrableOn_compact (isCompact_closedBall 0 r)
            exact hint1.abs
          · rw [abs_mul, abs_of_nonneg (b.nonneg_normed y)]
            refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed y)
            have hzy_L : z - y ∈ L := by
              have hzy : z - y ∈ closedBall z r := by
                rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
                exact mem_closedBall_zero_iff.mp hy
              exact hW_ball z hzW hzy
            have hz_L : z ∈ L := hW_ball z hzW (mem_closedBall_self hr_pos.le)
            have hdist : dist (z - y) z < δ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
              linarith [min_le_right r₀ (δ / 2)]
            exact (Real.dist_eq (ψ₁ (z - y)) (ψ₁ z) ▸ hδ (z - y) hzy_L z hz_L hdist).le
      _ = 1 / 16 := by rw [integral_mul_const, h1, one_mul]
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.pow 2 : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2).continuousOn
  let ε : ℝ := (1 / 32 : ℝ) / (max R 0 + 1)
  have hε_pos : 0 < ε := by positivity
  let g : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ h z + ε * ‖z‖ ^ 2
  refine ⟨g, ε, hε_pos, hh_cinf.add (contDiff_const.mul (contDiff_norm_sq ℂ)), fun z hz ↦ ?_,
    fun z hz v ↦ ?_⟩
  · have hεz : ε * ‖z‖ ^ 2 < 1 / 16 := by
      have hzR : ‖z‖ ^ 2 ≤ max R 0 := by
        have h1 : ‖‖z‖ ^ 2‖ ≤ R := hR z hz
        rw [Real.norm_of_nonneg (sq_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      have hden : 0 < max R 0 + 1 := by positivity
      calc ε * ‖z‖ ^ 2 ≤ ε * max R 0 := mul_le_mul_of_nonneg_left hzR hε_pos.le
        _ < ε * (max R 0 + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε_pos
        _ = 1 / 32 := div_mul_cancel₀ _ hden.ne'
        _ < 1 / 16 := by norm_num
    have h1 := abs_le.mp (hh_close z hz)
    have hnn : 0 ≤ ε * ‖z‖ ^ 2 := by positivity
    rw [abs_lt]; constructor <;> dsimp only [g] <;> linarith
  · have hg_eq : g = h + (ε • fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) := by
      ext w; simp [g, smul_eq_mul]
    have hε_c2 : ContDiffAt ℝ 2 (ε • fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) z :=
      ((contDiff_norm_sq ℂ).const_smul ε).contDiffAt
    rw [hg_eq, TauCeti.leviForm_add (hh_cinf.of_le (by simp)).contDiffAt hε_c2,
      TauCeti.leviForm_smul, TauCeti.leviForm_norm_sq]
    have hvv : ((innerₛₗ ℂ v) v).re = ‖v‖ ^ 2 := by
      simp [innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K, sq]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, hvv]
    linarith [hh_levi z (hKW hz) v]

/-- **Hörmander's Smooth Strictly Plurisubharmonic Exhaustion Theorem**: every pseudoconvex open
subset `D ⊆ EuclideanSpace ℂ (Fin n)` admits a `C^∞` exhaustion `Ψ : EuclideanSpace ℂ (Fin n) → ℝ`
that is nonnegative on `D`, uniformly strictly plurisubharmonic with
`‖v‖ ^ 2 ≤ (TauCeti.leviForm Ψ z v v).re`, and has compact sublevel sets `{z ∈ D | Ψ z ≤ c}`. -/
theorem exists_smooth_strictly_psh_exhaustion_of_isPseudoconvex {n : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsPseudoconvex D) :
    ∃ Ψ : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ Ψ D ∧
      (∀ z ∈ D, 0 ≤ Ψ z) ∧
      (∀ z ∈ D, ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ ^ 2 ≤ (TauCeti.leviForm Ψ z v v).re) ∧
      ∀ c : ℝ, IsCompact {z ∈ D | Ψ z ≤ c} := by
  classical
  obtain ⟨hD_open, ψ, hψ_cont, hψ_psh, hψ_exh⟩ := hD
  let ψ₁ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ max (ψ z) 0
  have hψ₁_cont : ContinuousOn ψ₁ D := hψ_cont.sup continuousOn_const
  have hψ₁_psh : IsPlurisubharmonicOn (fun z ↦ (ψ₁ z : EReal)) D :=
    isPlurisubharmonicOn_max_zero hψ_cont hψ_psh
  have hψ₁_nonneg (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ ψ₁ z := le_max_right _ _
  have hψ₁_exh (c : ℝ) : IsCompact {z ∈ D | ψ₁ z ≤ c} := by
    by_cases hc : 0 ≤ c
    · have heq : {z ∈ D | ψ₁ z ≤ c} = {z ∈ D | ψ z ≤ c} := by
        ext z; simp [ψ₁, max_le_iff, hc]
      rw [heq]; exact hψ_exh c
    · have heq : {z ∈ D | ψ₁ z ≤ c} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro _; exact (lt_of_not_ge hc).trans_le (hψ₁_nonneg z)
      rw [heq]; exact isCompact_empty
  let K : ℕ → Set (EuclideanSpace ℂ (Fin n)) := fun k ↦ {z ∈ D | ψ₁ z ≤ (k : ℝ)}
  have hK_cpt (k : ℕ) : IsCompact (K k) := hψ₁_exh k
  have hK_sub (k : ℕ) : K k ⊆ D := fun _ hz ↦ hz.1
  have hK_mono {j k : ℕ} (hjk : j ≤ k) : K j ⊆ K k := fun _ hz ↦
    ⟨hz.1, hz.2.trans (Nat.cast_le.mpr hjk)⟩
  have hopen_lt (c : ℝ) : IsOpen {z ∈ D | ψ₁ z < c} :=
    hψ₁_cont.isOpen_inter_preimage hD_open isOpen_Iio
  have hstep_g (k : ℕ) : ∃ g : EuclideanSpace ℂ (Fin n) → ℝ, ∃ ε : ℝ,
      0 < ε ∧ ContDiff ℝ ∞ g ∧
      (∀ z ∈ K (k + 3), |g z - ψ₁ z| < 1 / 8) ∧
      ∀ z ∈ K (k + 3), ∀ v : EuclideanSpace ℂ (Fin n),
        ε * ‖v‖ ^ 2 ≤ (TauCeti.leviForm g z v v).re := by
    obtain ⟨r₀, hr₀, hball⟩ := exists_pos_radius_closedBall_subset (hK_cpt (k + 3))
      (hopen_lt ((k : ℝ) + 4))
      (fun z hz ↦ ⟨hz.1, by have := hz.2; push_cast at this; linarith⟩)
    exact exists_smooth_strictly_psh_approx_on_compact (hK_cpt (k + 3)) (hK_cpt (k + 4))
      (hK_sub (k + 4)) hr₀
      (fun z hz w hw ↦ ⟨(hball z hz hw).1, by push_cast; exact (hball z hz hw).2.le⟩)
      hψ₁_cont hψ₁_psh
  choose g ε hε_pos hg_cinf hg_close hg_levi using hstep_g
  have hstep_η (k : ℕ) : ∃ η : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiff ℝ ∞ η ∧ range η ⊆ Icc 0 1 ∧
      K (k + 2) ⊆ interior (η ⁻¹' {1}) ∧ HasCompactSupport η ∧
      tsupport η ⊆ {z ∈ D | ψ₁ z < (k : ℝ) + 5 / 2} :=
    (hK_cpt (k + 2)).exists_contDiff_cutoff (hopen_lt ((k : ℝ) + 5 / 2))
      (fun z hz ↦ ⟨hz.1, by have := hz.2; push_cast at this; linarith⟩)
  choose η hη_cinf hη_range hη_one hη_cpt hη_tsupp using hstep_η
  let φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k z ↦ η k z * tauRamp (g k z - (k : ℝ))
  have hφ_cinf (k : ℕ) : ContDiff ℝ ∞ (φ k) :=
    (hη_cinf k).mul (contDiff_tauRamp.comp ((hg_cinf k).sub contDiff_const))
  have hφ_nonneg (k : ℕ) (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ φ k z :=
    mul_nonneg (hη_range k (mem_range_self z)).1 (tauRamp_nonneg _)
  have hφ_zero_lt (k : ℕ) {z : EuclideanSpace ℂ (Fin n)} (hzD : z ∈ D)
      (hz : ψ₁ z < (k : ℝ) + 1 / 8) : φ k z = 0 := by
    have hzK : z ∈ K (k + 3) := ⟨hzD, by push_cast; linarith⟩
    have hcl := (abs_lt.mp (hg_close k z hzK)).2
    simp only [φ, tauRamp_eq_zero_of_le (by linarith : g k z - (k : ℝ) ≤ 1 / 4), mul_zero]
  have hφ_eq_near_K (k : ℕ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ K (k + 2)) :
      φ k =ᶠ[𝓝 z] fun w ↦ tauRamp (g k w - (k : ℝ)) := by
    filter_upwards [isOpen_interior.mem_nhds (hη_one k hz)] with w hw
    have hw1 : η k w = 1 := by simpa using interior_subset hw
    simp only [φ, hw1, one_mul]
  have hφ_levi_nonneg_on_K (k : ℕ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ K (k + 2))
      (v : EuclideanSpace ℂ (Fin n)) :
      deriv tauRamp (g k z - (k : ℝ)) * (ε k * ‖v‖ ^ 2) ≤ (TauCeti.leviForm (φ k) z v v).re := by
    have hcomp_eq : (fun w ↦ tauRamp (g k w - (k : ℝ))) = tauRamp ∘ fun w ↦ g k w - (k : ℝ) := rfl
    rw [TauCeti.leviForm_congr_of_eventuallyEq (hφ_eq_near_K k hz), hcomp_eq]
    have hsub_c2 : ContDiffAt ℝ 2 (fun w ↦ g k w - (k : ℝ)) z :=
      ((hg_cinf k).of_le (by simp)).contDiffAt.sub contDiffAt_const
    have h1 := TauCeti.le_re_leviForm_scalar_comp_apply_self
      ((contDiff_tauRamp.of_le (by simp)).contDiffAt) hsub_c2
      (iteratedDeriv_two_tauRamp_nonneg _) v
    have hsub_levi : TauCeti.leviForm (fun w ↦ g k w - (k : ℝ)) z = TauCeti.leviForm (g k) z := by
      have heq : (fun w ↦ g k w - (k : ℝ)) = g k + fun _ ↦ (-(k : ℝ)) := by
        ext w; simp [sub_eq_add_neg]
      rw [heq, TauCeti.leviForm_add ((hg_cinf k).of_le (by simp)).contDiffAt contDiffAt_const,
        TauCeti.leviForm_const, add_zero]
    rw [hsub_levi] at h1
    have h2 : deriv tauRamp (g k z - (k : ℝ)) * (ε k * ‖v‖ ^ 2) ≤
        deriv tauRamp (g k z - (k : ℝ)) * (TauCeti.leviForm (g k) z v v).re :=
      mul_le_mul_of_nonneg_left (hg_levi k z (hK_mono (by omega) hz) v) (deriv_tauRamp_nonneg _)
    exact h2.trans h1
  let a : ℕ → ℝ := fun _ ↦ tauRamp (7 / 8)
  have ha_pos (k : ℕ) : 0 < a k := tauRamp_pos_of_gt (by norm_num)
  let b : ℕ → ℝ := fun k ↦ expNegInvGlue (5 / 8) * ε k
  have hb_pos (k : ℕ) : 0 < b k :=
    mul_pos (expNegInvGlue.pos_of_pos (by norm_num)) (hε_pos k)
  have hφ_pos_on_B (k : ℕ) {z : EuclideanSpace ℂ (Fin n)} (hzD : z ∈ D)
      (hlo : (k : ℝ) + 1 ≤ ψ₁ z) (hhi : ψ₁ z ≤ (k : ℝ) + 2) :
      a k ≤ φ k z ∧
        ∀ v : EuclideanSpace ℂ (Fin n), b k * ‖v‖ ^ 2 ≤ (TauCeti.leviForm (φ k) z v v).re := by
    have hzK : z ∈ K (k + 2) := ⟨hzD, by push_cast; linarith⟩
    have hcl := (abs_lt.mp (hg_close k z (hK_mono (by omega) hzK))).1
    have hg_gt : (7 / 8 : ℝ) < g k z - (k : ℝ) := by linarith
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [(hφ_eq_near_K k hzK).self_of_nhds]
      exact monotone_tauRamp hg_gt.le
    · have hder : expNegInvGlue (5 / 8) ≤ deriv tauRamp (g k z - (k : ℝ)) := by
        rw [deriv_tauRamp]; exact expNegInvGlue.monotone (by linarith)
      have hεv_nn : 0 ≤ ε k * ‖v‖ ^ 2 := mul_nonneg (hε_pos k).le (sq_nonneg _)
      calc b k * ‖v‖ ^ 2 = expNegInvGlue (5 / 8) * (ε k * ‖v‖ ^ 2) := by dsimp [b]; ring
        _ ≤ deriv tauRamp (g k z - (k : ℝ)) * (ε k * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hder hεv_nn
        _ ≤ (TauCeti.leviForm (φ k) z v v).re := hφ_levi_nonneg_on_K k hzK v
  have hstep_M (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K (k + 3), ∀ v : EuclideanSpace ℂ (Fin n),
      -M * ‖v‖ ^ 2 ≤ (TauCeti.leviForm (φ k) z v v).re := by
    have hcont2 : Continuous (fun z ↦ fderiv ℝ (fderiv ℝ (φ k)) z) :=
      (((hφ_cinf k).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 1)
        (by norm_num)).continuous_fderiv one_ne_zero
    obtain ⟨B, hB⟩ := (hK_cpt (k + 3)).exists_bound_of_continuousOn hcont2.continuousOn
    refine ⟨max 0 (B / 2), le_max_left _ _, fun z hz v ↦ ?_⟩
    have habs := ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
      (fderiv ℝ (fderiv ℝ (φ k)) z) v
    have hneg : -(‖fderiv ℝ (fderiv ℝ (φ k)) z‖ * ‖v‖ ^ 2 / 2) ≤
        (TauCeti.leviForm (φ k) z v v).re := by
      rw [TauCeti.leviForm_def]; linarith [(abs_le.mp habs).1]
    have hBz : ‖fderiv ℝ (fderiv ℝ (φ k)) z‖ ≤ B := hB z hz
    have hM : B / 2 ≤ max 0 (B / 2) := le_max_right _ _
    nlinarith [sq_nonneg ‖v‖]
  choose M hM_nonneg hM_bound using hstep_M
  let C : ℕ → ℝ := Nat.rec 1 fun k Ck ↦
    max (Ck * M k / b (k + 1) + 1) (((k : ℝ) + 3) / a (k + 1) + 1)
  have hC_pos (k : ℕ) : 0 < C k := by
    induction k with
    | zero => exact zero_lt_one
    | succ k _ =>
      dsimp only [C]
      have hpos_r : (0 : ℝ) < ((k : ℝ) + 3) / a (k + 1) + 1 :=
        add_pos_of_nonneg_of_pos (div_nonneg (by positivity) (ha_pos (k + 1)).le) zero_lt_one
      exact hpos_r.trans_le (le_max_right _ _)
  let Ψ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ 2 + ∑' k : ℕ, C k * φ k z
  have hΨ_ev (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ D) (M₀ : ℕ) :
      ∃ N : ℕ, M₀ ≤ N ∧ Ψ =ᶠ[𝓝 z] fun w ↦ ‖w‖ ^ 2 + ∑ k ∈ Finset.range N, C k * φ k w := by
    let N : ℕ := max M₀ (Nat.floor (ψ₁ z) + 1)
    refine ⟨N, le_max_left _ _, ?_⟩
    have hz_lt : ψ₁ z < (N : ℝ) := by
      have h1 : ψ₁ z < (Nat.floor (ψ₁ z) + 1 : ℝ) := Nat.lt_floor_add_one _
      have h2 : (Nat.floor (ψ₁ z) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right M₀ _
      linarith
    filter_upwards [(hopen_lt (N : ℝ)).mem_nhds ⟨hz, hz_lt⟩] with w hw
    dsimp only [Ψ]; congr 1
    refine tsum_eq_sum fun k hk ↦ ?_
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hk))
    rw [hφ_zero_lt k hw.1 (by linarith [hw.2]), mul_zero]
  have hΨ_cinf : ContDiffOn ℝ ∞ Ψ D := by
    intro z hz
    obtain ⟨N, _, hN⟩ := hΨ_ev z hz 0
    have hsm : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦
        ‖w‖ ^ 2 + ∑ k ∈ Finset.range N, C k * φ k w) :=
      (contDiff_norm_sq ℂ).add (ContDiff.sum fun k _ ↦ contDiff_const.mul (hφ_cinf k))
    exact (hsm.contDiffAt.congr_of_eventuallyEq hN).contDiffWithinAt
  have hΨ_nonneg (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ D) : 0 ≤ Ψ z := by
    obtain ⟨N, _, hN⟩ := hΨ_ev z hz 0
    rw [hN.self_of_nhds]
    exact add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC_pos k).le (hφ_nonneg k z))
  have hlevi_fin (N : ℕ) (z v : EuclideanSpace ℂ (Fin n)) :
      (TauCeti.leviForm (fun w ↦ ‖w‖ ^ 2 + ∑ j ∈ Finset.range N, C j * φ j w) z v v).re =
        ‖v‖ ^ 2 + ∑ j ∈ Finset.range N, C j * (TauCeti.leviForm (φ j) z v v).re := by
    have hsplit : (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 + ∑ j ∈ Finset.range N, C j * φ j w) =
        (fun w ↦ ‖w‖ ^ 2) + ∑ j ∈ Finset.range N, (fun w ↦ C j • φ j w) := by
      ext w; simp [Finset.sum_apply, smul_eq_mul]
    rw [hsplit,
      TauCeti.leviForm_add (contDiff_norm_sq ℂ).contDiffAt
        (by
          have hsum_fn : (∑ j ∈ Finset.range N, (fun w ↦ C j • φ j w)) =
              fun w ↦ ∑ j ∈ Finset.range N, C j * φ j w := by
            ext w; simp [Finset.sum_apply, smul_eq_mul]
          rw [hsum_fn]
          exact (ContDiff.sum fun j _ ↦
            contDiff_const.mul ((hφ_cinf j).of_le (by simp))).contDiffAt),
      TauCeti.leviForm_norm_sq,
      TauCeti.leviForm_sum (Finset.range N) (f := fun j w ↦ C j • φ j w) fun j _ ↦
        ((hφ_cinf j).of_le (by simp)).const_smul (C j) |>.contDiffAt]
    have hvv : ((innerₛₗ ℂ v) v).re = ‖v‖ ^ 2 := by
      simp [innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K, sq]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, Complex.add_re, Complex.re_sum, hvv]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm : (fun w ↦ C j • φ j w) = C j • φ j := rfl
    rw [hsm, TauCeti.leviForm_smul]
    simp [LinearMap.smul_apply]
  have hΨ_levi (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ D) (v : EuclideanSpace ℂ (Fin n)) :
      ‖v‖ ^ 2 ≤ (TauCeti.leviForm Ψ z v v).re := by
    by_cases hlt2 : ψ₁ z < 2
    · obtain ⟨N, _, hN⟩ := hΨ_ev z hz 0
      rw [TauCeti.leviForm_congr_of_eventuallyEq hN, hlevi_fin]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, C j * (TauCeti.leviForm (φ j) z v v).re := by
        refine Finset.sum_nonneg fun j _ ↦ ?_
        have hzK : z ∈ K (j + 2) := ⟨hz, by push_cast; linarith⟩
        have hge := hφ_levi_nonneg_on_K j hzK v
        have h0 : 0 ≤ deriv tauRamp (g j z - (j : ℝ)) * (ε j * ‖v‖ ^ 2) :=
          mul_nonneg (deriv_tauRamp_nonneg _) (mul_nonneg (hε_pos j).le (sq_nonneg _))
        exact mul_nonneg (hC_pos j).le (h0.trans hge)
      linarith
    · push Not at hlt2
      let k : ℕ := Nat.floor (ψ₁ z) - 2
      have hk_fl : (2 : ℕ) ≤ Nat.floor (ψ₁ z) :=
        (Nat.le_floor_iff (hψ₁_nonneg z)).2 (by exact_mod_cast hlt2)
      have hk_lo : (k : ℝ) + 2 ≤ ψ₁ z := by
        have h1 : ((Nat.floor (ψ₁ z) : ℕ) : ℝ) ≤ ψ₁ z := Nat.floor_le (hψ₁_nonneg z)
        have h2 : ((k : ℕ) : ℝ) + 2 = (Nat.floor (ψ₁ z) : ℝ) := by
          dsimp [k]; exact_mod_cast Nat.sub_add_cancel hk_fl
        linarith
      have hk_hi : ψ₁ z < (k : ℝ) + 3 := by
        have h1 : ψ₁ z < (Nat.floor (ψ₁ z) : ℝ) + 1 := Nat.lt_floor_add_one (ψ₁ z)
        have h2 : ((k : ℕ) : ℝ) + 2 = (Nat.floor (ψ₁ z) : ℝ) := by
          dsimp [k]; exact_mod_cast Nat.sub_add_cancel hk_fl
        linarith
      obtain ⟨N, hN_ge, hN⟩ := hΨ_ev z hz (k + 2)
      rw [TauCeti.leviForm_congr_of_eventuallyEq hN, hlevi_fin]
      have h_other_nn (j : ℕ) (hj1 : j ≠ k) (hj2 : j ≠ k + 1) :
          0 ≤ C j * (TauCeti.leviForm (φ j) z v v).re := by
        by_cases hlt : j < k
        · have hdisj : z ∉ tsupport (η j) := by
            intro hm
            have hmem := hη_tsupp j hm
            have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            linarith [hmem.2]
          have hev0 : φ j =ᶠ[𝓝 z] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hdisj] with w hw
            simp [φ, hw]
          rw [TauCeti.leviForm_congr_of_eventuallyEq hev0]
          have h0 : TauCeti.leviForm (0 : EuclideanSpace ℂ (Fin n) → ℝ) z v v = 0 := by
            apply Complex.ext <;> simp [TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]
          rw [h0, Complex.zero_re, mul_zero]
        · have hge : k + 2 ≤ j := by omega
          have hzKj : z ∈ K (j + 2) := ⟨hz, by
            have : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hge
            push_cast; linarith⟩
          have hge_l := hφ_levi_nonneg_on_K j hzKj v
          have h0 : 0 ≤ deriv tauRamp (g j z - (j : ℝ)) * (ε j * ‖v‖ ^ 2) :=
            mul_nonneg (deriv_tauRamp_nonneg _) (mul_nonneg (hε_pos j).le (sq_nonneg _))
          exact mul_nonneg (hC_pos j).le (h0.trans hge_l)
      have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hk1_mem : k + 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hpair_le : C k * (TauCeti.leviForm (φ k) z v v).re +
          C (k + 1) * (TauCeti.leviForm (φ (k + 1)) z v v).re ≤
          ∑ j ∈ Finset.range N, C j * (TauCeti.leviForm (φ j) z v v).re := by
        have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range N := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
        calc C k * (TauCeti.leviForm (φ k) z v v).re +
              C (k + 1) * (TauCeti.leviForm (φ (k + 1)) z v v).re
            = ∑ j ∈ ({k, k + 1} : Finset ℕ), C j * (TauCeti.leviForm (φ j) z v v).re := by
              rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self k))]
          _ ≤ ∑ j ∈ Finset.range N, C j * (TauCeti.leviForm (φ j) z v v).re := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ hjnot ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
              exact h_other_nn j hjnot.1 hjnot.2
      have h_k_low : -(C k * M k) * ‖v‖ ^ 2 ≤ C k * (TauCeti.leviForm (φ k) z v v).re := by
        have hzK3 : z ∈ K (k + 3) := ⟨hz, by push_cast; linarith⟩
        have h1 := mul_le_mul_of_nonneg_left (hM_bound k z hzK3 v) (hC_pos k).le
        linarith
      have h_k1_low : C k * M k * ‖v‖ ^ 2 ≤
          C (k + 1) * (TauCeti.leviForm (φ (k + 1)) z v v).re := by
        have hB := (hφ_pos_on_B (k + 1) hz (by push_cast; linarith) (by push_cast; linarith)).2 v
        have hC_ge : C k * M k / b (k + 1) ≤ C (k + 1) := by
          have : C k * M k / b (k + 1) + 1 ≤ C (k + 1) := le_max_left _ _
          linarith
        have hCb : C k * M k ≤ C (k + 1) * b (k + 1) := by
          calc C k * M k = (C k * M k / b (k + 1)) * b (k + 1) :=
                (div_mul_cancel₀ _ (hb_pos (k + 1)).ne').symm
            _ ≤ C (k + 1) * b (k + 1) := mul_le_mul_of_nonneg_right hC_ge (hb_pos (k + 1)).le
        calc C k * M k * ‖v‖ ^ 2 ≤ C (k + 1) * b (k + 1) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hCb (sq_nonneg _)
          _ = C (k + 1) * (b (k + 1) * ‖v‖ ^ 2) := by ring
          _ ≤ C (k + 1) * (TauCeti.leviForm (φ (k + 1)) z v v).re :=
              mul_le_mul_of_nonneg_left hB (hC_pos (k + 1)).le
      linarith
  have hΨ_sublevel (c : ℝ) : IsCompact {z ∈ D | Ψ z ≤ c} := by
    have hψ₁_le (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ D) : ψ₁ z ≤ max 2 (Ψ z) := by
      by_cases hlt2 : ψ₁ z < 2
      · exact hlt2.le.trans (le_max_left _ _)
      · push Not at hlt2
        let k : ℕ := Nat.floor (ψ₁ z) - 2
        have hk_fl : (2 : ℕ) ≤ Nat.floor (ψ₁ z) :=
          (Nat.le_floor_iff (hψ₁_nonneg z)).2 (by exact_mod_cast hlt2)
        have hk_eq : ((k : ℕ) : ℝ) + 2 = (Nat.floor (ψ₁ z) : ℝ) := by
          dsimp [k]; exact_mod_cast Nat.sub_add_cancel hk_fl
        have hk_lo : (k : ℝ) + 2 ≤ ψ₁ z := by linarith [Nat.floor_le (hψ₁_nonneg z)]
        have hk_hi : ψ₁ z < (k : ℝ) + 3 := by linarith [Nat.lt_floor_add_one (ψ₁ z)]
        obtain ⟨N, hN_ge, hN⟩ := hΨ_ev z hz (k + 2)
        have hk1_mem : k + 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        have hφ_ge := (hφ_pos_on_B (k + 1) hz (by push_cast; linarith) (by push_cast; linarith)).1
        have hC_ge : ((k : ℝ) + 3) / a (k + 1) ≤ C (k + 1) := by
          have : ((k : ℝ) + 3) / a (k + 1) + 1 ≤ C (k + 1) := le_max_right _ _
          linarith
        have hterm_ge : (k : ℝ) + 3 ≤ C (k + 1) * φ (k + 1) z := by
          calc (k : ℝ) + 3 = (((k : ℝ) + 3) / a (k + 1)) * a (k + 1) :=
                (div_mul_cancel₀ _ (ha_pos (k + 1)).ne').symm
            _ ≤ C (k + 1) * a (k + 1) := mul_le_mul_of_nonneg_right hC_ge (ha_pos (k + 1)).le
            _ ≤ C (k + 1) * φ (k + 1) z := mul_le_mul_of_nonneg_left hφ_ge (hC_pos (k + 1)).le
        have hΨ_ge : (k : ℝ) + 3 ≤ Ψ z := by
          rw [hN.self_of_nhds]
          have hsum_ge : C (k + 1) * φ (k + 1) z ≤ ∑ j ∈ Finset.range N, C j * φ j z :=
            Finset.single_le_sum (fun j _ ↦ mul_nonneg (hC_pos j).le (hφ_nonneg j z)) hk1_mem
          linarith [sq_nonneg ‖z‖]
        exact (hk_hi.le.trans hΨ_ge).trans (le_max_right _ _)
    let L : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ D | ψ₁ z ≤ max 2 c}
    have hL_cpt : IsCompact L := hψ₁_exh (max 2 c)
    have hsub : {z ∈ D | Ψ z ≤ c} ⊆ L := fun z ⟨hzD, hzΨ⟩ ↦
      ⟨hzD, (hψ₁_le z hzD).trans (max_le_max_left 2 hzΨ)⟩
    have hclosed : IsClosed {z ∈ D | Ψ z ≤ c} := by
      have heq : {z ∈ D | Ψ z ≤ c} = L ∩ Ψ ⁻¹' Iic c := by
        ext z; exact ⟨fun h ↦ ⟨hsub h, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
      rw [heq]
      have hLD : L ⊆ D := fun _ hz ↦ hz.1
      exact (hΨ_cinf.continuousOn.mono hLD).preimage_isClosed_of_isClosed hL_cpt.isClosed
        isClosed_Iic
    exact hL_cpt.of_isClosed_subset hclosed hsub
  exact ⟨Ψ, hΨ_cinf, hΨ_nonneg, hΨ_levi, hΨ_sublevel⟩

end SmoothPshExhaustion

/-! ### Smooth Approximation of Continuous Weights -/

section SmoothWeightBetween

/-- Every continuous real-valued weight `ρ` on an open set `D ⊆ EuclideanSpace ℂ (Fin n)` admits a
`C^∞` weight `φ` on `D` satisfying `ρ z ≤ φ z ≤ ρ z + Real.log 2` for all `z ∈ D`. -/
theorem exists_smooth_weight_between {n : ℕ} {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ : ContinuousOn ρ D) :
    ∃ φ : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ φ D ∧ ∀ z ∈ D, ρ z ≤ φ z ∧ φ z ≤ ρ z + Real.log 2 := by
  classical
  obtain ⟨ζ, χ, hζ_sm, hζ_nn, _, hχ_sm, hχ_one, hloc⟩ := hD.exists_contDiff_decomposition_cutoff
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have happrox (j : ℕ) : ∃ g : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiff ℝ ∞ g ∧ ∀ z ∈ tsupport (ζ j), ρ z ≤ g z ∧ g z ≤ ρ z + Real.log 2 := by
    let f : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ if z ∈ D then χ j z * ρ z else 0
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ D
      · refine (((hχ_sm j).1.continuous.continuousAt.mul
          (hρ.continuousAt (hD.mem_nhds hz)))).congr ?_
        filter_upwards [hD.mem_nhds hz] with y hy
        simp [f, hy]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hnot : z ∉ tsupport (χ j) := fun hm ↦ hz ((hχ_sm j).2.2 hm)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
        have hy0 : χ j y = 0 := hy
        by_cases hyD : y ∈ D <;> simp [f, hyD, hy0]
    have hf_cpt : HasCompactSupport f :=
      (hχ_sm j).2.1.of_isClosed_subset (isClosed_tsupport f) <|
        closure_minimal (fun z hz ↦ by
          by_contra hnot
          have h0 : χ j z = 0 := image_eq_zero_of_notMem_tsupport hnot
          apply hz; by_cases hzD : z ∈ D <;> simp [f, hzD, h0]) (isClosed_tsupport (χ j))
    have htend := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) (g := f)
      (ρ := fun m ↦ ContDiffBump.shrinking (c := (0 : EuclideanSpace ℂ (Fin n))) zero_lt_one m)
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
      (hf_cpt.uniformContinuous_of_continuous hf_cont)
    rw [Metric.tendstoUniformly_iff] at htend
    obtain ⟨m, hm⟩ := (htend (Real.log 2 / 4) (by positivity)).exists
    let bm := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℂ (Fin n))) zero_lt_one m
    let g : EuclideanSpace ℂ (Fin n) → ℝ :=
      fun z ↦ (bm.normed volume ⋆[lsmul ℝ ℝ, volume] f) z + Real.log 2 / 2
    refine ⟨g, (bm.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (bm.contDiff_normed (n := (⊤ : ℕ∞))) hf_cont.locallyIntegrable).add contDiff_const,
      fun z hz ↦ ?_⟩
    have hzD : z ∈ D := (hζ_sm j).2.2 hz
    have hfz : f z = ρ z := by simp [f, hzD, hχ_one j hz]
    have hdist : dist (f z) ((bm.normed volume ⋆[lsmul ℝ ℝ, volume] f) z) < Real.log 2 / 4 := hm z
    rw [hfz, Real.dist_eq, abs_lt] at hdist
    dsimp only [g]; constructor <;> linarith
  choose g hg_cinf hg_sand using happrox
  let φ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ∑' j : ℕ, ζ j z * g j z
  have hζ_zero_of_χ_zero {j : ℕ} {y : EuclideanSpace ℂ (Fin n)} (hχ0 : χ j y = 0) : ζ j y = 0 := by
    by_contra hne
    have h1 := hχ_one j (subset_tsupport (ζ j) hne)
    change χ j y = 1 at h1
    linarith
  refine ⟨φ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hloc z hz
    refine (Finset.contDiffAt_tsum_of_eventually_eq_zero (Finset.range m)
      (fun j _ ↦ ((hζ_sm j).1.mul (hg_cinf j)).contDiffAt) ?_).contDiffWithinAt
    filter_upwards [hm] with y hy j hj
    have hmj : m ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    rw [hζ_zero_of_χ_zero (hy.1 j hmj), zero_mul]
  · obtain ⟨m, hm⟩ := hloc z hz
    have hzm := hm.self_of_nhds
    have hsum_eq : φ z = ∑ j ∈ Finset.range m, ζ j z * g j z :=
      tsum_eq_sum fun j hj ↦ by
        rw [hζ_zero_of_χ_zero (hzm.1 j (not_lt.mp (Finset.mem_range.not.mp hj))), zero_mul]
    have hsum_one : ∑ j ∈ Finset.range m, ζ j z = 1 := hzm.2 m le_rfl
    rw [hsum_eq]
    constructor
    · calc ρ z = (∑ j ∈ Finset.range m, ζ j z) * ρ z := by rw [hsum_one, one_mul]
        _ = ∑ j ∈ Finset.range m, ζ j z * ρ z := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ Finset.range m, ζ j z * g j z := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases h0 : ζ j z = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hg_sand j z (subset_tsupport (ζ j) h0)).1
                (hζ_nn j z)
    · calc ∑ j ∈ Finset.range m, ζ j z * g j z
          ≤ ∑ j ∈ Finset.range m, ζ j z * (ρ z + Real.log 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases h0 : ζ j z = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hg_sand j z (subset_tsupport (ζ j) h0)).2
                (hζ_nn j z)
        _ = (∑ j ∈ Finset.range m, ζ j z) * (ρ z + Real.log 2) := (Finset.sum_mul _ _ _).symm
        _ = ρ z + Real.log 2 := by rw [hsum_one, one_mul]

end SmoothWeightBetween

end Complex
