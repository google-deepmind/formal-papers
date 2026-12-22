module

public import PaperLib.Analysis.MetricGraph.SecularDeterminant
public import PaperLib.Analysis.MetricGraph.SecularPoisson
public import PaperLib.Analysis.MetricGraph.SecularStripBounds
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Schwartz Boundary Poisson Convergence of the Logarithmic Secular Function

Establishes the distributional boundary limit (`ε → 0⁺`) of
`(1 / π) * Re (G.logSecular (k + ε * I))` paired against any Schwartz test function
`ψ : 𝓢(ℝ, ℂ)` on a connected compact rayless metric multigraph `G : MetricGraph V BEdge Empty`:

- `MetricGraph.tendsto_integral_real_logSecular_poisson`: using the upper half-plane Poisson
  representation `MetricGraph.logSecular_re_eq_poissonSum`, uniform Schwartz Poisson-kernel bounds
  `O((1 + c ^ 2)⁻¹)`, Fubini termwise integration
  (`MeasureTheory.integral_tsum_of_summable_integral_norm`), and dominated convergence over the
  positive real zeros of `G.secularDet`, the regularized integral converges to the
  multiplicity-weighted spectral evaluation of `ψ`.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main declarations

- `MetricGraph.tendsto_integral_real_logSecular_poisson`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators SchwartzMap Topology

section SchwartzPoisson

variable {V BEdge : Type*}

private lemma integrable_inv_sub_sq_add_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun x : ℝ ↦ ((x - c) ^ 2 + a ^ 2)⁻¹) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have h1 : Integrable (fun y : ℝ ↦ (1 + (a⁻¹ * y) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha_ne)
  have h2 : Integrable (fun x : ℝ ↦ a⁻¹ ^ 2 * (1 + (a⁻¹ * (x - c)) ^ 2)⁻¹) :=
    (h1.const_mul (a⁻¹ ^ 2)).comp_sub_right c
  refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  field_simp; ring

private lemma integral_inv_sub_sq_add_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ x : ℝ, ((x - c) ^ 2 + a ^ 2)⁻¹ = Real.pi / a := by
  have ha_ne : a ≠ 0 := ha.ne'
  calc ∫ x : ℝ, ((x - c) ^ 2 + a ^ 2)⁻¹
      = ∫ x : ℝ, a⁻¹ ^ 2 * (1 + (a⁻¹ * (x - c)) ^ 2)⁻¹ := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        field_simp; ring
    _ = ∫ y : ℝ, a⁻¹ ^ 2 * (1 + (a⁻¹ * y) ^ 2)⁻¹ :=
        MeasureTheory.integral_sub_right_eq_self
          (fun y : ℝ ↦ a⁻¹ ^ 2 * (1 + (a⁻¹ * y) ^ 2)⁻¹) c
    _ = a⁻¹ ^ 2 * ∫ y : ℝ, (1 + (a⁻¹ * y) ^ 2)⁻¹ := MeasureTheory.integral_const_mul _ _
    _ = a⁻¹ ^ 2 * (|(a⁻¹)⁻¹| • ∫ u : ℝ, (1 + u ^ 2)⁻¹) := by
        rw [MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) a⁻¹]
    _ = Real.pi / a := by
        rw [integral_univ_inv_one_add_sq, inv_inv, abs_of_pos ha, smul_eq_mul]
        field_simp

private noncomputable def poissonKernel (ε u : ℝ) : ℝ :=
  (1 / Real.pi) * (ε / (u ^ 2 + ε ^ 2))

private lemma poissonKernel_nonneg {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    0 ≤ poissonKernel ε u := by
  dsimp [poissonKernel]
  positivity

private lemma poissonKernel_integral_eq_one {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∫ k : ℝ, poissonKernel ε (k - c) = 1 := by
  calc ∫ k : ℝ, poissonKernel ε (k - c)
      = ∫ k : ℝ, (1 / Real.pi * ε) * ((k - c) ^ 2 + ε ^ 2)⁻¹ := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
        simp only [poissonKernel, div_eq_mul_inv]
        ring
    _ = (1 / Real.pi * ε) * ∫ k : ℝ, ((k - c) ^ 2 + ε ^ 2)⁻¹ :=
        MeasureTheory.integral_const_mul _ _
    _ = (1 / Real.pi * ε) * (Real.pi / ε) := by rw [integral_inv_sub_sq_add_sq hε c]
    _ = 1 := by field_simp [Real.pi_ne_zero, hε.ne']

private lemma poissonKernel_integrable {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Integrable (fun k : ℝ ↦ poissonKernel ε (k - c)) := by
  have heq : (fun k : ℝ ↦ poissonKernel ε (k - c)) =
      fun k : ℝ ↦ (1 / Real.pi * ε) * ((k - c) ^ 2 + ε ^ 2)⁻¹ := by
    funext k
    simp only [poissonKernel, div_eq_mul_inv]
    ring
  rw [heq]
  exact (integrable_inv_sub_sq_add_sq hε c).const_mul _

private lemma schwartz_decay_inv_one_add_sq (ψ : 𝓢(ℝ, ℂ)) :
    ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ k : ℝ, ‖ψ k‖ ≤ Cψ * (1 + k ^ 2)⁻¹ := by
  let A₀ : ℝ := (SchwartzMap.seminorm ℝ 0 0) ψ
  let A₂ : ℝ := (SchwartzMap.seminorm ℝ 2 0) ψ
  have hA₀ : ∀ k : ℝ, ‖ψ k‖ ≤ A₀ := fun k ↦ SchwartzMap.norm_le_seminorm ℝ ψ k
  have hA₂ : ∀ k : ℝ, k ^ 2 * ‖ψ k‖ ≤ A₂ := fun k ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ 2 k
  refine ⟨max (A₀ + A₂) 0, le_max_right _ _, fun k ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 + k ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖ψ k‖ * (1 + k ^ 2) = ‖ψ k‖ + k ^ 2 * ‖ψ k‖ := by ring
    _ ≤ A₀ + A₂ := add_le_add (hA₀ k) (hA₂ k)
    _ ≤ max (A₀ + A₂) 0 := le_max_left _ _

private lemma poisson_schwartz_unif_bound (ψ : 𝓢(ℝ, ℂ)) :
    ∃ C_unif : ℝ, 0 ≤ C_unif ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ c : ℝ,
        ∫ k : ℝ, poissonKernel ε (k - c) * ‖ψ k‖ ≤ C_unif * (1 + c ^ 2)⁻¹ := by
  let A₀ : ℝ := (SchwartzMap.seminorm ℝ 0 0) ψ
  have hA₀ : ∀ k : ℝ, ‖ψ k‖ ≤ A₀ := fun k ↦ SchwartzMap.norm_le_seminorm ℝ ψ k
  have hA₀_nn : 0 ≤ A₀ := (norm_nonneg (ψ 0)).trans (hA₀ 0)
  obtain ⟨Cψ, hCψ_nn, hψ_dec⟩ := schwartz_decay_inv_one_add_sq ψ
  let Iψ : ℝ := ∫ k : ℝ, ‖ψ k‖
  have hIψ_nn : 0 ≤ Iψ := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  let C_unif : ℝ := 5 * A₀ + (5 / Real.pi) * Iψ + 4 * Cψ
  refine ⟨C_unif, by positivity, fun ε hε c ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le : ε ≤ 1 := hε.2
  have hK_cont : Continuous (fun k : ℝ ↦ poissonKernel ε (k - c)) := by
    dsimp [poissonKernel]
    refine continuous_const.mul (continuous_const.div ?_ fun k ↦ by positivity)
    fun_prop
  have hK_le : ∀ k : ℝ, ‖poissonKernel ε (k - c)‖ ≤ (Real.pi * ε)⁻¹ := fun k ↦ by
    rw [Real.norm_of_nonneg (poissonKernel_nonneg hε_pos.le _)]
    dsimp [poissonKernel]
    have hden : ε ^ 2 ≤ (k - c) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    calc (1 / Real.pi) * (ε / ((k - c) ^ 2 + ε ^ 2))
        ≤ (1 / Real.pi) * (ε / ε ^ 2) := by gcongr
      _ = (Real.pi * ε)⁻¹ := by field_simp [Real.pi_ne_zero, hε_pos.ne']
  have h_int_prod : Integrable (fun k : ℝ ↦ poissonKernel ε (k - c) * ‖ψ k‖) :=
    ψ.integrable.norm.bdd_mul hK_cont.aestronglyMeasurable (Filter.Eventually.of_forall hK_le)
  by_cases hc : |c| ≤ 2
  · have hc_sq : 1 + c ^ 2 ≤ 5 := by
      have : c ^ 2 ≤ 4 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg c]
      linarith
    have h_pt : ∀ k : ℝ, poissonKernel ε (k - c) * ‖ψ k‖ ≤ A₀ * poissonKernel ε (k - c) :=
      fun k ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hA₀ k) (poissonKernel_nonneg hε_pos.le _)
    have h_int_rhs : Integrable (fun k : ℝ ↦ A₀ * poissonKernel ε (k - c)) :=
      (poissonKernel_integrable hε_pos c).const_mul A₀
    calc ∫ k : ℝ, poissonKernel ε (k - c) * ‖ψ k‖
        ≤ ∫ k : ℝ, A₀ * poissonKernel ε (k - c) :=
          MeasureTheory.integral_mono h_int_prod h_int_rhs h_pt
      _ = A₀ * ∫ k : ℝ, poissonKernel ε (k - c) := MeasureTheory.integral_const_mul _ _
      _ = A₀ := by rw [poissonKernel_integral_eq_one hε_pos c, mul_one]
      _ ≤ (5 * A₀) * (1 + c ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ C_unif * (1 + c ^ 2)⁻¹ := by
          gcongr
          dsimp [C_unif]
          linarith [show (0 : ℝ) ≤ (5 / Real.pi) * Iψ + 4 * Cψ by positivity]
  · push Not at hc
    have hc_sq : 4 < c ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have h_pt : ∀ k : ℝ, poissonKernel ε (k - c) * ‖ψ k‖ ≤
        ((4 / Real.pi) / c ^ 2) * ‖ψ k‖ +
          (Cψ * (1 + c ^ 2 / 4)⁻¹) * poissonKernel ε (k - c) := by
      intro k
      by_cases hk : |c| / 2 ≤ |k - c|
      · have hkc_sq : c ^ 2 / 4 ≤ (k - c) ^ 2 := by
          have := sq_le_sq.mpr (show |(|c| / 2)| ≤ |k - c| by
            rwa [abs_of_nonneg (by positivity)])
          rw [div_pow, sq_abs] at this
          linarith
        have hK_bd : poissonKernel ε (k - c) ≤ (4 / Real.pi) / c ^ 2 := by
          dsimp [poissonKernel]
          calc (1 / Real.pi) * (ε / ((k - c) ^ 2 + ε ^ 2))
              ≤ (1 / Real.pi) * (1 / (c ^ 2 / 4)) := by
                gcongr
                linarith [sq_nonneg ε]
            _ = (4 / Real.pi) / c ^ 2 := by ring
        have h1 : poissonKernel ε (k - c) * ‖ψ k‖ ≤ ((4 / Real.pi) / c ^ 2) * ‖ψ k‖ :=
          mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)
        have h2 : 0 ≤ (Cψ * (1 + c ^ 2 / 4)⁻¹) * poissonKernel ε (k - c) := by
          have := poissonKernel_nonneg hε_pos.le (k - c)
          positivity
        linarith
      · push Not at hk
        have hk_abs : |c| / 2 ≤ |k| := by
          have htri : |c| ≤ |c - k| + |k| := by simpa using abs_sub_le c k 0
          rw [abs_sub_comm] at htri
          linarith
        have hk_sq : c ^ 2 / 4 ≤ k ^ 2 := by
          have := sq_le_sq.mpr (show |(|c| / 2)| ≤ |k| by
            rwa [abs_of_nonneg (by positivity)])
          rw [div_pow, sq_abs] at this
          linarith
        have hinv : (1 + k ^ 2)⁻¹ ≤ (1 + c ^ 2 / 4)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        have hψ_bd : ‖ψ k‖ ≤ Cψ * (1 + c ^ 2 / 4)⁻¹ :=
          (hψ_dec k).trans (mul_le_mul_of_nonneg_left hinv hCψ_nn)
        have h1 : poissonKernel ε (k - c) * ‖ψ k‖ ≤
            (Cψ * (1 + c ^ 2 / 4)⁻¹) * poissonKernel ε (k - c) := by
          rw [mul_comm (Cψ * (1 + c ^ 2 / 4)⁻¹)]
          exact mul_le_mul_of_nonneg_left hψ_bd (poissonKernel_nonneg hε_pos.le _)
        have h2 : 0 ≤ ((4 / Real.pi) / c ^ 2) * ‖ψ k‖ := by positivity
        linarith
    have h_int_1 : Integrable (fun k : ℝ ↦ ((4 / Real.pi) / c ^ 2) * ‖ψ k‖) :=
      ψ.integrable.norm.const_mul _
    have h_int_2 :
        Integrable (fun k : ℝ ↦ (Cψ * (1 + c ^ 2 / 4)⁻¹) * poissonKernel ε (k - c)) :=
      (poissonKernel_integrable hε_pos c).const_mul _
    have hc1 : (4 / Real.pi) / c ^ 2 ≤ (5 / Real.pi) * (1 + c ^ 2)⁻¹ := by
      have hdiv : 4 / c ^ 2 ≤ 5 * (1 + c ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc (4 / Real.pi) / c ^ 2 = (1 / Real.pi) * (4 / c ^ 2) := by ring
        _ ≤ (1 / Real.pi) * (5 * (1 + c ^ 2)⁻¹) := by gcongr
        _ = (5 / Real.pi) * (1 + c ^ 2)⁻¹ := by ring
    have hc2 : (1 + c ^ 2 / 4)⁻¹ ≤ 4 * (1 + c ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc ∫ k : ℝ, poissonKernel ε (k - c) * ‖ψ k‖
        ≤ ∫ k : ℝ, (((4 / Real.pi) / c ^ 2) * ‖ψ k‖ +
            (Cψ * (1 + c ^ 2 / 4)⁻¹) * poissonKernel ε (k - c)) :=
          MeasureTheory.integral_mono h_int_prod (h_int_1.add h_int_2) h_pt
      _ = ((4 / Real.pi) / c ^ 2) * Iψ + Cψ * (1 + c ^ 2 / 4)⁻¹ := by
          rw [MeasureTheory.integral_add h_int_1 h_int_2, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, poissonKernel_integral_eq_one hε_pos c, mul_one]
      _ ≤ (5 / Real.pi) * (1 + c ^ 2)⁻¹ * Iψ + Cψ * (4 * (1 + c ^ 2)⁻¹) := by gcongr
      _ = ((5 / Real.pi) * Iψ + 4 * Cψ) * (1 + c ^ 2)⁻¹ := by ring
      _ ≤ C_unif * (1 + c ^ 2)⁻¹ := by
          gcongr
          dsimp [C_unif]
          linarith

private lemma tendsto_poisson_integral_schwartz (ψ : 𝓢(ℝ, ℂ)) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ k : ℝ, (poissonKernel ε (k - c) : ℂ) * ψ k)
      (𝓝[>] 0) (𝓝 (ψ c)) := by
  have heq : ∀ ε : ℝ, 0 < ε →
      ∫ k : ℝ, (poissonKernel ε (k - c) : ℂ) * ψ k =
        ∫ u : ℝ, (((Real.pi * (1 + u ^ 2))⁻¹ : ℝ) : ℂ) * ψ (c + ε * u) := by
    intro ε hε
    have hshift : ∫ k : ℝ, (poissonKernel ε (k - c) : ℂ) * ψ k =
        ∫ y : ℝ, (poissonKernel ε y : ℂ) * ψ (y + c) := by
      simpa using MeasureTheory.integral_sub_right_eq_self
        (fun y : ℝ ↦ (poissonKernel ε y : ℂ) * ψ (y + c)) c
    have hscale : ∫ u : ℝ, (poissonKernel ε (ε * u) : ℂ) * ψ (ε * u + c) =
        |ε⁻¹| • ∫ y : ℝ, (poissonKernel ε y : ℂ) * ψ (y + c) :=
      MeasureTheory.Measure.integral_comp_mul_left
        (fun y : ℝ ↦ (poissonKernel ε y : ℂ) * ψ (y + c)) ε
    rw [hshift, ← show ε • |ε⁻¹| • ∫ y : ℝ, (poissonKernel ε y : ℂ) * ψ (y + c) =
        ∫ y : ℝ, (poissonKernel ε y : ℂ) * ψ (y + c) by
      rw [smul_smul, abs_of_pos (inv_pos.mpr hε), mul_inv_cancel₀ hε.ne', one_smul],
      ← hscale, ← MeasureTheory.integral_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Complex.real_smul, add_comm c (ε * u), ← mul_assoc]
    congr 1
    dsimp [poissonKernel]
    push_cast
    field_simp [hε.ne', Real.pi_ne_zero]
    ring
  have hev : (fun ε : ℝ ↦ ∫ k : ℝ, (poissonKernel ε (k - c) : ℂ) * ψ k) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ∫ u : ℝ, (((Real.pi * (1 + u ^ 2))⁻¹ : ℝ) : ℂ) * ψ (c + ε * u) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact heq ε hε
  refine Tendsto.congr' hev.symm ?_
  let A₀ : ℝ := (SchwartzMap.seminorm ℝ 0 0) ψ
  have hA₀ : ∀ x : ℝ, ‖ψ x‖ ≤ A₀ := fun x ↦ SchwartzMap.norm_le_seminorm ℝ ψ x
  let bound : ℝ → ℝ := fun u ↦ (Real.pi * (1 + u ^ 2))⁻¹ * A₀
  have hbound_int : Integrable bound := by
    have : bound = fun u ↦ (A₀ / Real.pi) * (1 + u ^ 2)⁻¹ := by
      funext u; simp only [bound]; field_simp [Real.pi_ne_zero]
    rw [this]
    exact integrable_inv_one_add_sq.const_mul _
  have h_lim_int : ∫ u : ℝ, (((Real.pi * (1 + u ^ 2))⁻¹ : ℝ) : ℂ) * ψ c = ψ c := by
    rw [MeasureTheory.integral_mul_const, integral_complex_ofReal]
    have hpi : ∫ u : ℝ, (Real.pi * (1 + u ^ 2))⁻¹ = 1 := by
      have : (fun u : ℝ ↦ (Real.pi * (1 + u ^ 2))⁻¹) =
          fun u : ℝ ↦ Real.pi⁻¹ * (1 + u ^ 2)⁻¹ := by
        funext u; rw [mul_inv]
      rw [this, MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq,
        inv_mul_cancel₀ Real.pi_ne_zero]
    rw [hpi, Complex.ofReal_one, one_mul]
  rw [← h_lim_int]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    refine (Continuous.mul ?_ (ψ.continuous.comp (continuous_const.add
      (continuous_const.mul continuous_id)))).aestronglyMeasurable
    exact Complex.continuous_ofReal.comp
      ((continuous_const.mul (by fun_prop)).inv₀ fun u ↦ (mul_pos Real.pi_pos (by positivity)).ne')
  · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun u ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hA₀ _) (by positivity)
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    have hcont : Continuous (fun ε : ℝ ↦
        (((Real.pi * (1 + u ^ 2))⁻¹ : ℝ) : ℂ) * ψ (c + ε * u)) :=
      continuous_const.mul (ψ.continuous.comp (continuous_const.add
        (continuous_id.mul continuous_const)))
    have h0 : (((Real.pi * (1 + u ^ 2))⁻¹ : ℝ) : ℂ) * ψ (c + 0 * u) =
        (((Real.pi * (1 + u ^ 2))⁻¹ : ℝ) : ℂ) * ψ c := by simp
    exact h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Schwartz boundary Poisson convergence**: as `ε → 0⁺`, integrating
`(1 / π) * Re (G.logSecular (k + ε * I))` against any Schwartz test function `ψ : 𝓢(ℝ, ℂ)`
converges to the multiplicity-weighted trace of `ψ` over all real zeros of `G.secularDet`. -/
theorem tendsto_integral_real_logSecular_poisson [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦
      ((1 / Real.pi : ℝ) : ℂ) *
        ∫ k : ℝ, ((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ) * ψ k)
      (𝓝[>] 0)
      (𝓝 ((analyticOrderNatAt G.secularDet 0 : ℂ) * ψ 0 +
        ∑' r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 },
          (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℂ) * (ψ r.val + ψ (-r.val)))) := by
  let _ : Countable { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } :=
    countable_secularDet_pos_zeros hG
  obtain ⟨C_unif, hC_unif_nn, hunif⟩ := poisson_schwartz_unif_bound ψ
  let m₀ : ℕ := analyticOrderNatAt G.secularDet 0
  let m : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } → ℕ :=
    fun r ↦ analyticOrderNatAt G.secularDet (r.val : ℂ)
  let T₀ : ℝ → ℂ := fun ε ↦ (m₀ : ℂ) * ∫ k : ℝ, (poissonKernel ε k : ℂ) * ψ k
  let Tr : ℝ → { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } → ℂ := fun ε r ↦
    (m r : ℂ) *
      ((∫ k : ℝ, (poissonKernel ε (k - r.val) : ℂ) * ψ k) +
        (∫ k : ℝ, (poissonKernel ε (k - (-r.val)) : ℂ) * ψ k))
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hev_eq : (fun ε : ℝ ↦ ((1 / Real.pi : ℝ) : ℂ) *
        ∫ k : ℝ, ((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ) * ψ k) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ T₀ ε + ∑' r, Tr ε r := by
    filter_upwards [hIoo_mem] with ε hε_mem
    have hε : 0 < ε := hε_mem.1
    let g₀ : ℝ → ℂ := fun k ↦ (m₀ : ℂ) * ((poissonKernel ε k : ℂ) * ψ k)
    let gr : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } → ℝ → ℂ := fun r k ↦
      (m r : ℂ) * (((poissonKernel ε (k - r.val) + poissonKernel ε (k + r.val) : ℝ) : ℂ) * ψ k)
    let all_k : ℝ → ℂ := fun k ↦
      ((1 / Real.pi : ℝ) : ℂ) * (((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ) * ψ k)
    have hall_eq : ∀ k : ℝ, all_k k = g₀ k + ∑' r, gr r k := by
      intro k
      have hre := logSecular_re_eq_poissonSum hG (k₀ := k) hε
      have hdom_k : Summable (fun r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } ↦
          (4 * (1 + k ^ 2 + ε ^ 2) / ε) * ((m r : ℝ) * (1 + r.val ^ 2)⁻¹)) :=
        (summable_analyticOrderNatAt_secularDet_inv_sq hG).mul_left _
      have hsum_real : Summable (fun r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } ↦
          (m r : ℝ) * (ε / ((k - r.val) ^ 2 + ε ^ 2) + ε / ((k + r.val) ^ 2 + ε ^ 2))) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) hdom_k
        have hbound (x : ℝ) : ε / ((x - r.val) ^ 2 + ε ^ 2) ≤
            (2 * (1 + x ^ 2 + ε ^ 2) / ε) * (1 + r.val ^ 2)⁻¹ := by
          have hr_ne : (1 + r.val ^ 2 : ℝ) ≠ 0 := by positivity
          calc ε / ((x - r.val) ^ 2 + ε ^ 2)
              ≤ (2 * (1 + x ^ 2 + ε ^ 2)) / (ε * (1 + r.val ^ 2)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [sq_nonneg (2 * x - r.val), sq_nonneg (x - r.val), sq_nonneg ε]
            _ = (2 * (1 + x ^ 2 + ε ^ 2) / ε) * (1 + r.val ^ 2)⁻¹ := by
                field_simp [hε.ne', hr_ne]
        have hb1 := hbound k
        have hb2 : ε / ((k + r.val) ^ 2 + ε ^ 2) ≤
            (2 * (1 + k ^ 2 + ε ^ 2) / ε) * (1 + r.val ^ 2)⁻¹ := by
          convert hbound (-k) using 2 <;> ring
        calc (m r : ℝ) * (ε / ((k - r.val) ^ 2 + ε ^ 2) + ε / ((k + r.val) ^ 2 + ε ^ 2))
            ≤ (m r : ℝ) * ((2 * (1 + k ^ 2 + ε ^ 2) / ε) * (1 + r.val ^ 2)⁻¹ +
                (2 * (1 + k ^ 2 + ε ^ 2) / ε) * (1 + r.val ^ 2)⁻¹) := by gcongr
          _ = (4 * (1 + k ^ 2 + ε ^ 2) / ε) * ((m r : ℝ) * (1 + r.val ^ 2)⁻¹) := by ring
      have hsum_c : Summable (fun r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } ↦
          (m r : ℂ) * (((ε / ((k - r.val) ^ 2 + ε ^ 2) +
            ε / ((k + r.val) ^ 2 + ε ^ 2) : ℝ) : ℂ))) := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul,
          Complex.ofReal_natCast] using Complex.ofRealCLM.summable hsum_real
      have h1 : ((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ) =
          (m₀ : ℂ) * ((ε / (k ^ 2 + ε ^ 2) : ℝ) : ℂ) +
            ∑' r, (m r : ℂ) * (((ε / ((k - r.val) ^ 2 + ε ^ 2) +
              ε / ((k + r.val) ^ 2 + ε ^ 2) : ℝ) : ℂ)) := by
        rw [hre]
        push_cast
        rfl
      dsimp [all_k, g₀, gr, poissonKernel]
      rw [h1, add_mul, mul_add, ← hsum_c.tsum_mul_right (ψ k),
        ← (hsum_c.mul_right (ψ k)).tsum_mul_left ((1 / Real.pi : ℝ) : ℂ)]
      congr 1
      · push_cast; ring
      · refine tsum_congr fun r ↦ ?_
        push_cast; ring
    obtain ⟨Cε, _, hCε⟩ := G.norm_logSecular_le_of_im_ge hG hε
    have hlog_cont : Continuous (fun k : ℝ ↦
        ((1 / Real.pi : ℝ) : ℂ) * ((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ)) := by
      refine continuous_const.mul (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp ?_))
      refine continuous_iff_continuousAt.mpr fun k ↦ ?_
      have hdet : G.secularDet ((k : ℂ) + (ε : ℂ) * Complex.I) ≠ 0 :=
        G.secularDet_ne_zero_of_im_pos hG (by simp [hε])
      have hpath : Continuous (fun x : ℝ ↦ (x : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
      exact (G.analyticAt_logSecular_of_secularDet_ne_zero hdet).continuousAt.comp
        (f := fun x : ℝ ↦ (x : ℂ) + (ε : ℂ) * Complex.I) hpath.continuousAt
    have hlog_bd : ∀ k : ℝ,
        ‖((1 / Real.pi : ℝ) : ℂ) *
            ((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ)‖ ≤
          (1 / Real.pi) * Cε := fun k ↦ by
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Complex.abs_re_le_norm _).trans (hCε _ (by simp))
    have hint_all : Integrable all_k := by
      have : all_k = fun k : ℝ ↦
          (((1 / Real.pi : ℝ) : ℂ) *
            ((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ)) * ψ k := by
        funext k; dsimp [all_k]; ring
      rw [this]
      exact ψ.integrable.bdd_mul hlog_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall hlog_bd)
    have hK_int_c :
        ∀ c : ℝ, Integrable (fun k : ℝ ↦ (poissonKernel ε (k - c) : ℂ) * ψ k) := by
      intro c
      have hKc : Continuous (fun k : ℝ ↦ (poissonKernel ε (k - c) : ℂ)) := by
        refine Complex.continuous_ofReal.comp ?_
        dsimp [poissonKernel]
        exact continuous_const.mul (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
      refine ψ.integrable.bdd_mul (c := (Real.pi * ε)⁻¹) hKc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun k ↦ ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hε.le _)]
      dsimp [poissonKernel]
      have hden : ε ^ 2 ≤ (k - c) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      calc (1 / Real.pi) * (ε / ((k - c) ^ 2 + ε ^ 2))
          ≤ (1 / Real.pi) * (ε / ε ^ 2) := by gcongr
        _ = (Real.pi * ε)⁻¹ := by field_simp [Real.pi_ne_zero, hε.ne']
    have hint_g₀ : Integrable g₀ := ((hK_int_c 0).congr (Filter.Eventually.of_forall fun k ↦ by
      simp)).const_mul _
    have hint_gr : ∀ r, Integrable (gr r) := by
      intro r
      have heq : gr r = fun k ↦ (m r : ℂ) *
          ((poissonKernel ε (k - r.val) : ℂ) * ψ k +
            (poissonKernel ε (k - (-r.val)) : ℂ) * ψ k) := by
        funext k
        dsimp [gr]
        simp only [sub_neg_eq_add]
        push_cast
        ring
      rw [heq]
      exact ((hK_int_c r.val).add (hK_int_c (-r.val))).const_mul _
    have hsum_norm : Summable (fun r ↦ ∫ k : ℝ, ‖gr r k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        (fun r ↦ ?_) ((summable_analyticOrderNatAt_secularDet_inv_sq hG).mul_left (2 * C_unif))
      have hle_k : ∀ k : ℝ, ‖gr r k‖ ≤ (m r : ℝ) * (poissonKernel ε (k - r.val) * ‖ψ k‖ +
          poissonKernel ε (k - (-r.val)) * ‖ψ k‖) := by
        intro k
        dsimp [gr]
        rw [norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (add_nonneg (poissonKernel_nonneg hε.le _) (poissonKernel_nonneg hε.le _))]
        simp only [sub_neg_eq_add]
        nlinarith [norm_nonneg (ψ k)]
      have hint1 : Integrable (fun k : ℝ ↦ poissonKernel ε (k - r.val) * ‖ψ k‖) :=
        (hK_int_c r.val).norm.congr (Filter.Eventually.of_forall fun k ↦ by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hε.le _)])
      have hint2 : Integrable (fun k : ℝ ↦ poissonKernel ε (k - (-r.val)) * ‖ψ k‖) :=
        (hK_int_c (-r.val)).norm.congr (Filter.Eventually.of_forall fun k ↦ by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hε.le _)])
      calc ∫ k : ℝ, ‖gr r k‖
          ≤ ∫ k : ℝ, (m r : ℝ) * (poissonKernel ε (k - r.val) * ‖ψ k‖ +
              poissonKernel ε (k - (-r.val)) * ‖ψ k‖) :=
            MeasureTheory.integral_mono (hint_gr r).norm ((hint1.add hint2).const_mul _) hle_k
        _ = (m r : ℝ) * ((∫ k : ℝ, poissonKernel ε (k - r.val) * ‖ψ k‖) +
              (∫ k : ℝ, poissonKernel ε (k - (-r.val)) * ‖ψ k‖)) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint1 hint2]
        _ ≤ (m r : ℝ) * (C_unif * (1 + r.val ^ 2)⁻¹ + C_unif * (1 + (-r.val) ^ 2)⁻¹) := by
            gcongr
            · exact hunif ε ⟨hε_mem.1, hε_mem.2.le⟩ r.val
            · exact hunif ε ⟨hε_mem.1, hε_mem.2.le⟩ (-r.val)
        _ = (2 * C_unif) * ((m r : ℝ) * (1 + r.val ^ 2)⁻¹) := by ring
    have hint_sum_gr : Integrable (fun k : ℝ ↦ ∑' r, gr r k) := by
      have heq : (fun k : ℝ ↦ ∑' r, gr r k) = fun k ↦ all_k k - g₀ k := by
        funext k
        rw [hall_eq k]
        ring
      rw [heq]
      exact hint_all.sub hint_g₀
    have hfubini := MeasureTheory.integral_tsum_of_summable_integral_norm hint_gr hsum_norm
    have hsplit_int : ∫ k : ℝ, all_k k = (∫ k : ℝ, g₀ k) + (∫ k : ℝ, ∑' r, gr r k) := by
      have heq : all_k = fun k ↦ g₀ k + ∑' r, gr r k := funext hall_eq
      rw [heq]
      exact MeasureTheory.integral_add hint_g₀ hint_sum_gr
    calc ((1 / Real.pi : ℝ) : ℂ) *
          ∫ k : ℝ, ((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ) * ψ k
        = ∫ k : ℝ, all_k k := by
          dsimp [all_k]
          rw [← MeasureTheory.integral_const_mul]
      _ = (∫ k : ℝ, g₀ k) + (∫ k : ℝ, ∑' r, gr r k) := hsplit_int
      _ = T₀ ε + ∑' r, ∫ k : ℝ, gr r k := by
          rw [← hfubini]
          congr 1
          dsimp [T₀, g₀]
          exact MeasureTheory.integral_const_mul _ _
      _ = T₀ ε + ∑' r, Tr ε r := by
          congr 1
          refine tsum_congr fun r ↦ ?_
          dsimp [Tr, gr]
          have heq : (fun k : ℝ ↦ (m r : ℂ) *
              (((poissonKernel ε (k - r.val) + poissonKernel ε (k + r.val) : ℝ) : ℂ) * ψ k)) =
              fun k : ℝ ↦ (m r : ℂ) * ((poissonKernel ε (k - r.val) : ℂ) * ψ k +
                (poissonKernel ε (k - (-r.val)) : ℂ) * ψ k) := by
            funext k
            simp only [sub_neg_eq_add]
            push_cast
            ring
          rw [heq, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_add (hK_int_c r.val) (hK_int_c (-r.val))]
  refine Tendsto.congr' hev_eq.symm ?_
  have ht0 : Tendsto T₀ (𝓝[>] 0) (𝓝 ((m₀ : ℂ) * ψ 0)) :=
    tendsto_const_nhds.mul (by simpa using tendsto_poisson_integral_schwartz ψ 0)
  have htr : Tendsto (fun ε : ℝ ↦ ∑' r, Tr ε r) (𝓝[>] 0)
      (𝓝 (∑' r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 },
        (m r : ℂ) * (ψ r.val + ψ (-r.val)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun r ↦ 2 * C_unif * (m r : ℝ) * (1 + r.val ^ 2)⁻¹) ?_ ?_ ?_
    · simpa only [mul_assoc] using
        (summable_analyticOrderNatAt_secularDet_inv_sq hG).mul_left (2 * C_unif)
    · intro r
      exact tendsto_const_nhds.mul
        ((tendsto_poisson_integral_schwartz ψ r.val).add
          (tendsto_poisson_integral_schwartz ψ (-r.val)))
    · filter_upwards [hIoo_mem] with ε hε r
      dsimp [Tr]
      rw [norm_mul, Complex.norm_natCast]
      have hle_int : ∀ c : ℝ, ‖∫ k : ℝ, (poissonKernel ε (k - c) : ℂ) * ψ k‖ ≤
          C_unif * (1 + c ^ 2)⁻¹ := fun c ↦ by
        calc ‖∫ k : ℝ, (poissonKernel ε (k - c) : ℂ) * ψ k‖
            ≤ ∫ k : ℝ, ‖(poissonKernel ε (k - c) : ℂ) * ψ k‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ = ∫ k : ℝ, poissonKernel ε (k - c) * ‖ψ k‖ := by
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hε.1.le _)]
          _ ≤ C_unif * (1 + c ^ 2)⁻¹ := hunif ε ⟨hε.1, hε.2.le⟩ c
      have h1 := hle_int r.val
      have h2 := hle_int (-r.val)
      calc (m r : ℝ) * ‖(∫ k : ℝ, (poissonKernel ε (k - r.val) : ℂ) * ψ k) +
              (∫ k : ℝ, (poissonKernel ε (k - (-r.val)) : ℂ) * ψ k)‖
          ≤ (m r : ℝ) * (‖∫ k : ℝ, (poissonKernel ε (k - r.val) : ℂ) * ψ k‖ +
              ‖∫ k : ℝ, (poissonKernel ε (k - (-r.val)) : ℂ) * ψ k‖) := by
            gcongr
            exact norm_add_le _ _
        _ ≤ (m r : ℝ) * (C_unif * (1 + r.val ^ 2)⁻¹ + C_unif * (1 + (-r.val) ^ 2)⁻¹) := by
            gcongr
        _ = 2 * C_unif * (m r : ℝ) * (1 + r.val ^ 2)⁻¹ := by ring
  exact ht0.add htr

end SchwartzPoisson

end MetricGraph
