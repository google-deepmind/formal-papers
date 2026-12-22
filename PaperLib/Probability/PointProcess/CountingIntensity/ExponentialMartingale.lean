module

public import TauCeti.Probability.Martingale.Local.Nonnegative

import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Martingale.Basic

/-!
# Doléans–Dade Exponential Supermartingales for Counting Processes

Constructs the counting Doléans–Dade exponential `Z_t = exp(-a N_t + (1 - e^{-a}) Λ_t)` for a
unit-jump counting process `N` with continuous nondecreasing compensator `Λ` on `ℝ≥0`, establishes
the true martingale property on uniformly bounded stages via dyadic partitions and dominated
convergence (requiring no Itô calculus), upgrades to a nonnegative local martingale and
supermartingale under localization via `TauCeti`'s nonnegative local-martingale theorem, and
derives conditional and event-integrated large-compensator / small-count exponential tail
inequalities together with `[Nontrivial]` exponential-jump positive and double-jump sharpness
witnesses.

## Main declarations

- `ProbabilityTheory.doleansCountingExp`
- `ProbabilityTheory.martingale_doleansCountingExp_of_bounded`
- `ProbabilityTheory.locally_martingale_doleansCountingExp`
- `ProbabilityTheory.supermartingale_doleansCountingExp`
- `ProbabilityTheory.rate_doleansCountingExp_ge_sq_div_two`
- `ProbabilityTheory.condExp_indicator_smallCount_largeCompensator_le`
- `ProbabilityTheory.measureReal_inter_smallCount_largeCompensator_le`
- `ProbabilityTheory.measureReal_inter_smallCount_largeCompensator_le_exp_neg_sq`
- `ProbabilityTheory.measureReal_smallCount_largeCompensator_le`
- `ProbabilityTheory.measureReal_smallCount_largeCompensator_le_exp_neg_sq`
- `ProbabilityTheory.exists_supermartingale_doleansCountingExp`
- `ProbabilityTheory.exists_not_supermartingale_doleansCountingExp_doubleJump`

## References

* Maciej Głuchowski, Georg Menz, *A sharp survival threshold for branching Brownian motion in a
  self-generated resource environment*, arXiv:2610.21476 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section DefinitionAndBasicAPI

variable {Ω : Type*}

/-- The counting Doléans–Dade exponential process
`Z_t(ω) = exp (-a * N t ω + (1 - exp (-a)) * Λ t ω)` on `ℝ≥0`. -/
def doleansCountingExp (a : ℝ) (N Λ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-a * N t ω + (1 - Real.exp (-a)) * Λ t ω)

/-- Defining equation for `doleansCountingExp` as a stochastic process. -/
theorem doleansCountingExp_def (a : ℝ) (N Λ : ℝ≥0 → Ω → ℝ) :
    doleansCountingExp a N Λ =
      fun t ω ↦ Real.exp (-a * N t ω + (1 - Real.exp (-a)) * Λ t ω) := rfl

/-- Pointwise evaluation of `doleansCountingExp`. -/
@[simp, grind =]
theorem doleansCountingExp_apply (a : ℝ) (N Λ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    doleansCountingExp a N Λ t ω =
      Real.exp (-a * N t ω + (1 - Real.exp (-a)) * Λ t ω) := rfl

/-- Strict positivity of `doleansCountingExp` at every `(t, ω)`. -/
theorem doleansCountingExp_pos (a : ℝ) (N Λ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < doleansCountingExp a N Λ t ω := Real.exp_pos _

/-- Nonnegativity of `doleansCountingExp` at every `(t, ω)`. -/
theorem doleansCountingExp_nonneg (a : ℝ) (N Λ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ doleansCountingExp a N Λ t ω := (doleansCountingExp_pos a N Λ t ω).le

/-- At `a = 0`, the counting Doléans–Dade exponential is identically `1`. -/
@[grind =]
theorem doleansCountingExp_zero_param (N Λ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    doleansCountingExp 0 N Λ t ω = 1 := by
  simp [doleansCountingExp_apply]

/-- Initial value `doleansCountingExp a N Λ 0 ω = 1` when `N 0 ω = 0` and `Λ 0 ω = 0`. -/
theorem doleansCountingExp_zero {a : ℝ} {N Λ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hN0 : N 0 ω = 0) (hΛ0 : Λ 0 ω = 0) :
    doleansCountingExp a N Λ 0 ω = 1 := by
  simp [doleansCountingExp_apply, hN0, hΛ0]

/-- Multiplicative increment factorization of `doleansCountingExp` between times `s` and `t`. -/
theorem doleansCountingExp_factor (a : ℝ) (N Λ : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    doleansCountingExp a N Λ t ω =
      doleansCountingExp a N Λ s ω *
        doleansCountingExp a (fun u ω' ↦ N u ω' - N s ω')
          (fun u ω' ↦ Λ u ω' - Λ s ω') t ω := by
  simp only [doleansCountingExp_apply, ← Real.exp_add]
  congr 1
  ring

/-- Stopping commutes with `doleansCountingExp`. -/
theorem stoppedProcess_doleansCountingExp (a : ℝ) (N Λ : ℝ≥0 → Ω → ℝ)
    (σ : Ω → WithTop ℝ≥0) :
    stoppedProcess (doleansCountingExp a N Λ) σ =
      doleansCountingExp a (stoppedProcess N σ) (stoppedProcess Λ σ) := by
  ext t ω
  simp only [stoppedProcess, doleansCountingExp_apply]

/-- Strong adaptedness of `doleansCountingExp` when `N` and `Λ` are strongly adapted. -/
theorem stronglyAdapted_doleansCountingExp {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (a : ℝ) {N Λ : ℝ≥0 → Ω → ℝ} (hN : StronglyAdapted ℱ N) (hΛ : StronglyAdapted ℱ Λ) :
    StronglyAdapted ℱ (doleansCountingExp a N Λ) := fun t ↦
  Real.continuous_exp.comp_stronglyMeasurable
    ((stronglyMeasurable_const.mul (hN t)).add (stronglyMeasurable_const.mul (hΛ t)))

end DefinitionAndBasicAPI

section BoundedMartingale

private def dyadicNN (s t : ℝ≥0) (m j : ℕ) : ℝ≥0 :=
  s + (j : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ m * (t - s)

private lemma dyadicNN_coe {s t : ℝ≥0} (hst : s ≤ t) (m j : ℕ) :
    (dyadicNN s t m j : ℝ) = (s : ℝ) + (j : ℝ) * (2 : ℝ)⁻¹ ^ m * ((t : ℝ) - (s : ℝ)) := by
  simp [dyadicNN, NNReal.coe_sub hst]

private lemma dyadicNN_zero (s t : ℝ≥0) (m : ℕ) : dyadicNN s t m 0 = s := by
  simp [dyadicNN]

private lemma dyadicNN_pow {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    dyadicNN s t m (2 ^ m) = t := by
  apply NNReal.eq
  rw [dyadicNN_coe hst, inv_pow, Nat.cast_pow, Nat.cast_ofNat,
    mul_inv_cancel₀ (pow_ne_zero m (two_ne_zero' ℝ)), one_mul, add_sub_cancel]

private lemma dyadicNN_mono (s t : ℝ≥0) (m j : ℕ) :
    dyadicNN s t m j ≤ dyadicNN s t m (j + 1) := by
  dsimp only [dyadicNN]
  have h1 : (j : ℝ≥0) ≤ ((j + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.le_succ j
  gcongr

private lemma dyadicNN_mem_Icc {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) {j : ℕ} (hj : j ≤ 2 ^ m) :
    dyadicNN s t m j ∈ Icc s t := by
  refine ⟨by dsimp only [dyadicNN]; exact le_self_add, ?_⟩
  rw [← NNReal.coe_le_coe, dyadicNN_coe hst]
  have hj_le : (j : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ 1 := by
    rw [inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), one_mul]
    exact_mod_cast hj
  have hup : (j : ℝ) * (2 : ℝ)⁻¹ ^ m * ((t : ℝ) - (s : ℝ)) ≤ (t : ℝ) - (s : ℝ) :=
    mul_le_of_le_one_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) hj_le
  linarith

private lemma dyadicNN_step_sub {s t : ℝ≥0} (hst : s ≤ t) (m j : ℕ) :
    dyadicNN s t m (j + 1) - dyadicNN s t m j = (2 : ℝ≥0)⁻¹ ^ m * (t - s) := by
  apply NNReal.eq
  rw [NNReal.coe_sub (dyadicNN_mono s t m j), dyadicNN_coe hst, dyadicNN_coe hst]
  push_cast
  rw [NNReal.coe_sub hst]
  ring

private lemma dyadicNN_sum_range_sub (g : ℝ≥0 → ℝ) {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    ∑ j ∈ Finset.range (2 ^ m), (g (dyadicNN s t m (j + 1)) - g (dyadicNN s t m j)) =
      g t - g s := by
  rw [Finset.sum_range_sub (fun j ↦ g (dyadicNN s t m j)), dyadicNN_zero, dyadicNN_pow hst]

private lemma doleans_step_taylor_bound {a c ΔN ΔΛ η : ℝ} (hc : c = 1 - Real.exp (-a))
    (hΔN01 : ΔN = 0 ∨ ΔN = 1) (hΔΛ_nn : 0 ≤ ΔΛ) (hΔΛ_le : ΔΛ ≤ η)
    (hη_small : |c| * η ≤ 1) :
    |Real.exp (-a * ΔN + c * ΔΛ) - 1 + c * (ΔN - ΔΛ)| ≤
      2 * |c| ^ 2 * η * (ΔN + ΔΛ) := by
  have hexpN : Real.exp (-a * ΔN) = 1 - c * ΔN := by
    rcases hΔN01 with rfl | rfl
    · simp
    · simp [hc]
  have hΔN_nn : 0 ≤ ΔN := by rcases hΔN01 with rfl | rfl <;> norm_num
  have hcΔΛ : |c * ΔΛ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hΔΛ_nn]
    exact (mul_le_mul_of_nonneg_left hΔΛ_le (abs_nonneg c)).trans hη_small
  have hb1 : |Real.exp (c * ΔΛ) - 1| ≤ 2 * |c| * η := by
    have h1 := Real.abs_exp_sub_one_le hcΔΛ
    rw [abs_mul, abs_of_nonneg hΔΛ_nn] at h1
    have h2 : 2 * (|c| * ΔΛ) ≤ 2 * |c| * η := by
      have := mul_le_mul_of_nonneg_left hΔΛ_le (mul_nonneg zero_le_two (abs_nonneg c))
      linarith
    exact h1.trans h2
  have hb2 : |Real.exp (c * ΔΛ) - 1 - c * ΔΛ| ≤ |c| ^ 2 * η * ΔΛ := by
    have h1 := Real.abs_exp_sub_one_sub_id_le hcΔΛ
    rw [mul_pow, ← sq_abs c] at h1
    have hsq : ΔΛ ^ 2 ≤ η * ΔΛ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hΔΛ_le hΔΛ_nn
    have h2 : |c| ^ 2 * ΔΛ ^ 2 ≤ |c| ^ 2 * (η * ΔΛ) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg |c|)
    exact h1.trans (h2.trans_eq (by ring))
  have halg : Real.exp (-a * ΔN + c * ΔΛ) - 1 + c * (ΔN - ΔΛ) =
      (-c * ΔN) * (Real.exp (c * ΔΛ) - 1) + (Real.exp (c * ΔΛ) - 1 - c * ΔΛ) := by
    rw [Real.exp_add, hexpN]
    ring
  rw [halg]
  have hterm1 : |(-c * ΔN) * (Real.exp (c * ΔΛ) - 1)| ≤ 2 * |c| ^ 2 * η * ΔN := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hΔN_nn]
    calc |c| * ΔN * |Real.exp (c * ΔΛ) - 1|
        ≤ |c| * ΔN * (2 * |c| * η) :=
          mul_le_mul_of_nonneg_left hb1 (mul_nonneg (abs_nonneg c) hΔN_nn)
      _ = 2 * |c| ^ 2 * η * ΔN := by ring
  have hη_nn : 0 ≤ η := hΔΛ_nn.trans hΔΛ_le
  have hterm2 : |Real.exp (c * ΔΛ) - 1 - c * ΔΛ| ≤ 2 * |c| ^ 2 * η * ΔΛ := by
    have hnonneg : 0 ≤ |c| ^ 2 * η * ΔΛ := by positivity
    linarith
  exact (abs_add_le _ _).trans (by linarith)

private lemma doleans_bounded_exp_le {a K x y : ℝ} (hx0 : 0 ≤ x) (hxK : x ≤ K)
    (hy0 : 0 ≤ y) (hyK : y ≤ K) :
    Real.exp (-a * x + (1 - Real.exp (-a)) * y) ≤
      Real.exp ((|a| + |1 - Real.exp (-a)|) * K) := by
  apply Real.exp_le_exp.mpr
  have h1 : -a * x ≤ |a| * K := by
    calc -a * x ≤ |(-a) * x| := le_abs_self _
      _ = |a| * x := by rw [abs_mul, abs_neg, abs_of_nonneg hx0]
      _ ≤ |a| * K := mul_le_mul_of_nonneg_left hxK (abs_nonneg a)
  have h2 : (1 - Real.exp (-a)) * y ≤ |1 - Real.exp (-a)| * K := by
    calc (1 - Real.exp (-a)) * y ≤ |(1 - Real.exp (-a)) * y| := le_abs_self _
      _ = |1 - Real.exp (-a)| * y := by rw [abs_mul, abs_of_nonneg hy0]
      _ ≤ |1 - Real.exp (-a)| * K := mul_le_mul_of_nonneg_left hyK (abs_nonneg _)
  linarith

private lemma doleans_pathwise_dyadic {a K : ℝ} {f g : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf_mono : Monotone f) (hf_nat : ∀ u, ∃ k : ℕ, f u = k)
    (hf_unit : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → v ≤ t → v - u ≤ δ → f v - f u ≤ 1)
    (hg_mono : Monotone g) (hg_cont : Continuous g)
    (hbd : ∀ u, 0 ≤ f u ∧ f u ≤ K ∧ 0 ≤ g u ∧ g u ≤ K) :
    let c := 1 - Real.exp (-a)
    let Z (u : ℝ≥0) := Real.exp (-a * f u + c * g u)
    let S (m : ℕ) := ∑ j ∈ Finset.range (2 ^ m),
      Z (dyadicNN s t m j) * (-c) *
        ((f (dyadicNN s t m (j + 1)) - g (dyadicNN s t m (j + 1))) -
          (f (dyadicNN s t m j) - g (dyadicNN s t m j)))
    (∀ m, |S m| ≤ Real.exp ((|a| + |c|) * K) * |c| * (2 * K)) ∧
      Tendsto S atTop (𝓝 (Z t - Z s)) := by
  intro c Z S
  let B : ℝ := Real.exp ((|a| + |c|) * K)
  have hB_pos : 0 < B := Real.exp_pos _
  have hK_nn : 0 ≤ K := (hbd 0).1.trans (hbd 0).2.1
  have hZ_le (u : ℝ≥0) : Z u ≤ B :=
    doleans_bounded_exp_le (hbd u).1 (hbd u).2.1 (hbd u).2.2.1 (hbd u).2.2.2
  have hZ_pos (u : ℝ≥0) : 0 < Z u := Real.exp_pos _
  have hsum_fg (m : ℕ) :
      ∑ j ∈ Finset.range (2 ^ m),
        ((f (dyadicNN s t m (j + 1)) - f (dyadicNN s t m j)) +
          (g (dyadicNN s t m (j + 1)) - g (dyadicNN s t m j))) =
        (f t - f s) + (g t - g s) := by
    rw [Finset.sum_add_distrib, dyadicNN_sum_range_sub f hst m, dyadicNN_sum_range_sub g hst m]
  have hfg_le : (f t - f s) + (g t - g s) ≤ 2 * K := by
    linarith [(hbd t).2.1, (hbd s).1, (hbd t).2.2.2, (hbd s).2.2.1]
  have hfg_nn : 0 ≤ (f t - f s) + (g t - g s) :=
    add_nonneg (sub_nonneg.mpr (hf_mono hst)) (sub_nonneg.mpr (hg_mono hst))
  constructor
  · intro m
    have hterm (j : ℕ) (_ : j ∈ Finset.range (2 ^ m)) :
        |Z (dyadicNN s t m j) * (-c) *
          ((f (dyadicNN s t m (j + 1)) - g (dyadicNN s t m (j + 1))) -
            (f (dyadicNN s t m j) - g (dyadicNN s t m j)))| ≤
          B * |c| * ((f (dyadicNN s t m (j + 1)) - f (dyadicNN s t m j)) +
            (g (dyadicNN s t m (j + 1)) - g (dyadicNN s t m j))) := by
      set u0 := dyadicNN s t m j
      set u1 := dyadicNN s t m (j + 1)
      have hle : u0 ≤ u1 := dyadicNN_mono s t m j
      have hdf_nn : 0 ≤ f u1 - f u0 := sub_nonneg.mpr (hf_mono hle)
      have hdg_nn : 0 ≤ g u1 - g u0 := sub_nonneg.mpr (hg_mono hle)
      have habs : |(f u1 - g u1) - (f u0 - g u0)| ≤ (f u1 - f u0) + (g u1 - g u0) := by
        rw [show (f u1 - g u1) - (f u0 - g u0) = (f u1 - f u0) - (g u1 - g u0) by ring]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hdf_nn, abs_of_nonneg hdg_nn])
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (hZ_pos u0)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hZ_le u0) (abs_nonneg c)) habs
        (abs_nonneg _) (mul_nonneg hB_pos.le (abs_nonneg c))
    calc |S m|
        ≤ ∑ j ∈ Finset.range (2 ^ m),
            |Z (dyadicNN s t m j) * (-c) *
              ((f (dyadicNN s t m (j + 1)) - g (dyadicNN s t m (j + 1))) -
                (f (dyadicNN s t m j) - g (dyadicNN s t m j)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (2 ^ m),
            B * |c| * ((f (dyadicNN s t m (j + 1)) - f (dyadicNN s t m j)) +
              (g (dyadicNN s t m (j + 1)) - g (dyadicNN s t m j))) := Finset.sum_le_sum hterm
      _ = B * |c| * ((f t - f s) + (g t - g s)) := by rw [← Finset.mul_sum, hsum_fg m]
      _ ≤ B * |c| * (2 * K) :=
            mul_le_mul_of_nonneg_left hfg_le (mul_nonneg hB_pos.le (abs_nonneg c))
  · obtain ⟨δf, hδf_pos, hδf⟩ := hf_unit
    have hcomp : IsCompact (Icc (s : ℝ) (t : ℝ)) := isCompact_Icc
    have hg_cont_real : ContinuousOn (fun x : ℝ ↦ g x.toNNReal) (Icc (s : ℝ) (t : ℝ)) :=
      (hg_cont.comp continuous_real_toNNReal).continuousOn
    have huc_g := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous hg_cont_real)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := 2 * B * |c| ^ 2 * (2 * K) + 1
    have hM_pos : 0 < M := by positivity
    let η : ℝ := min (1 / (|c| + 1)) (ε / M)
    have hη_pos : 0 < η := lt_min (div_pos one_pos (by positivity)) (div_pos hε hM_pos)
    have hη_small : |c| * η ≤ 1 := by
      have h1 : |c| * (1 / (|c| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity : (0 : ℝ) < |c| + 1)]
        linarith
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg c)).trans h1
    obtain ⟨δg, hδg_pos, hδg⟩ := huc_g η hη_pos
    have hstep_zero : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m * ((t : ℝ) - (s : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const ((t : ℝ) - (s : ℝ))
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hstep_zero)
      (min (δf : ℝ) δg) (lt_min (NNReal.coe_pos.mpr hδf_pos) hδg_pos)
    refine ⟨M0, fun m hm ↦ ?_⟩
    have hstep_lt : (2 : ℝ)⁻¹ ^ m * ((t : ℝ) - (s : ℝ)) < min (δf : ℝ) δg := by
      have h0 := hM0 m hm
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)))]
        at h0
    rw [Real.dist_eq, ← dyadicNN_sum_range_sub Z hst m, ← Finset.sum_sub_distrib]
    have hterm_err (j : ℕ) (hj : j ∈ Finset.range (2 ^ m)) :
        |Z (dyadicNN s t m j) * (-c) *
          ((f (dyadicNN s t m (j + 1)) - g (dyadicNN s t m (j + 1))) -
            (f (dyadicNN s t m j) - g (dyadicNN s t m j))) -
          (Z (dyadicNN s t m (j + 1)) - Z (dyadicNN s t m j))| ≤
          2 * B * |c| ^ 2 * η *
            ((f (dyadicNN s t m (j + 1)) - f (dyadicNN s t m j)) +
              (g (dyadicNN s t m (j + 1)) - g (dyadicNN s t m j))) := by
      set u0 := dyadicNN s t m j
      set u1 := dyadicNN s t m (j + 1)
      have hj1 : j + 1 ≤ 2 ^ m := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hu0_mem : u0 ∈ Icc s t := dyadicNN_mem_Icc hst m ((Nat.le_succ j).trans hj1)
      have hu1_mem : u1 ∈ Icc s t := dyadicNN_mem_Icc hst m hj1
      have hle : u0 ≤ u1 := dyadicNN_mono s t m j
      have hsub_le_δf : u1 - u0 ≤ δf := by
        rw [← NNReal.coe_le_coe, dyadicNN_step_sub hst m j]
        push_cast
        rw [NNReal.coe_sub hst]
        exact (hstep_lt.trans_le (min_le_left _ _)).le
      have hdf_le1 : f u1 - f u0 ≤ 1 := hδf u0 u1 hle hu1_mem.2 hsub_le_δf
      have hdf_01 : f u1 - f u0 = 0 ∨ f u1 - f u0 = 1 := by
        obtain ⟨k0, hk0⟩ := hf_nat u0
        obtain ⟨k1, hk1⟩ := hf_nat u1
        have hk_le : k0 ≤ k1 := by
          have : (k0 : ℝ) ≤ (k1 : ℝ) := hk0 ▸ hk1 ▸ hf_mono hle
          exact_mod_cast this
        have hk_diff : k1 - k0 ≤ 1 := by
          have : ((k1 - k0 : ℕ) : ℝ) ≤ (1 : ℕ) := by
            rw [Nat.cast_sub hk_le, Nat.cast_one, ← hk0, ← hk1]
            exact hdf_le1
          exact_mod_cast this
        rcases (by omega : k1 = k0 ∨ k1 = k0 + 1) with rfl | rfl
        · left; rw [hk0, hk1, sub_self]
        · right; rw [hk0, hk1]; push_cast; ring
      have hdg_nn : 0 ≤ g u1 - g u0 := sub_nonneg.mpr (hg_mono hle)
      have hdg_le : g u1 - g u0 ≤ η := by
        have hdist : dist (u1 : ℝ) (u0 : ℝ) < δg := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)),
            ← NNReal.coe_sub hle, dyadicNN_step_sub hst m j]
          push_cast
          rw [NNReal.coe_sub hst]
          exact hstep_lt.trans_le (min_le_right _ _)
        have hdg' := hδg (u1 : ℝ) ⟨NNReal.coe_le_coe.mpr hu1_mem.1, NNReal.coe_le_coe.mpr hu1_mem.2⟩
          (u0 : ℝ) ⟨NNReal.coe_le_coe.mpr hu0_mem.1, NNReal.coe_le_coe.mpr hu0_mem.2⟩ hdist
        simp only [Real.toNNReal_coe, Real.dist_eq, abs_of_nonneg hdg_nn] at hdg'
        exact hdg'.le
      have hZ_step : Z u1 = Z u0 * Real.exp (-a * (f u1 - f u0) + c * (g u1 - g u0)) := by
        simp only [Z, ← Real.exp_add]
        congr 1
        ring
      have halg : Z u0 * (-c) * ((f u1 - g u1) - (f u0 - g u0)) - (Z u1 - Z u0) =
          -(Z u0 * (Real.exp (-a * (f u1 - f u0) + c * (g u1 - g u0)) - 1 +
            c * ((f u1 - f u0) - (g u1 - g u0)))) := by
        rw [hZ_step]
        ring
      rw [halg, abs_neg, abs_mul, abs_of_pos (hZ_pos u0)]
      have hstep_bd := doleans_step_taylor_bound rfl hdf_01 hdg_nn hdg_le hη_small
      calc Z u0 * |Real.exp (-a * (f u1 - f u0) + c * (g u1 - g u0)) - 1 +
              c * ((f u1 - f u0) - (g u1 - g u0))|
          ≤ B * (2 * |c| ^ 2 * η * ((f u1 - f u0) + (g u1 - g u0))) :=
            mul_le_mul (hZ_le u0) hstep_bd (abs_nonneg _) hB_pos.le
        _ = 2 * B * |c| ^ 2 * η * ((f u1 - f u0) + (g u1 - g u0)) := by ring
    have hsum_le : |∑ j ∈ Finset.range (2 ^ m),
        (Z (dyadicNN s t m j) * (-c) *
          ((f (dyadicNN s t m (j + 1)) - g (dyadicNN s t m (j + 1))) -
            (f (dyadicNN s t m j) - g (dyadicNN s t m j))) -
          (Z (dyadicNN s t m (j + 1)) - Z (dyadicNN s t m j)))| ≤ (M - 1) * η := by
      calc |∑ j ∈ Finset.range (2 ^ m),
            (Z (dyadicNN s t m j) * (-c) *
              ((f (dyadicNN s t m (j + 1)) - g (dyadicNN s t m (j + 1))) -
                (f (dyadicNN s t m j) - g (dyadicNN s t m j))) -
              (Z (dyadicNN s t m (j + 1)) - Z (dyadicNN s t m j)))|
          ≤ ∑ j ∈ Finset.range (2 ^ m),
              |Z (dyadicNN s t m j) * (-c) *
                ((f (dyadicNN s t m (j + 1)) - g (dyadicNN s t m (j + 1))) -
                  (f (dyadicNN s t m j) - g (dyadicNN s t m j))) -
                (Z (dyadicNN s t m (j + 1)) - Z (dyadicNN s t m j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (2 ^ m),
              2 * B * |c| ^ 2 * η *
                ((f (dyadicNN s t m (j + 1)) - f (dyadicNN s t m j)) +
                  (g (dyadicNN s t m (j + 1)) - g (dyadicNN s t m j))) :=
            Finset.sum_le_sum hterm_err
        _ = 2 * B * |c| ^ 2 * η * ((f t - f s) + (g t - g s)) := by
            rw [← Finset.mul_sum, hsum_fg m]
        _ ≤ 2 * B * |c| ^ 2 * η * (2 * K) :=
            mul_le_mul_of_nonneg_left hfg_le (by positivity)
        _ = (M - 1) * η := by dsimp only [M]; ring
    exact hsum_le.trans_lt <|
      (mul_lt_mul_of_pos_right (by linarith) hη_pos).trans_le <|
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
          (mul_div_cancel₀ ε hM_pos.ne')

/-- Bounded-stage Doléans–Dade exponential martingale theorem for unit-jump counting processes:
if `N` has `P`-a.e. nondecreasing, `ℕ`-valued, locally unit-jump paths, `Λ` has `P`-a.e.
nondecreasing continuous paths, `N - Λ` is an `(ℱ, P)`-martingale, and `N, Λ` are uniformly
bounded in `[0, K]` `P`-a.e., then `doleansCountingExp a N Λ` is an `(ℱ, P)`-martingale for
every `a ∈ ℝ`. -/
theorem martingale_doleansCountingExp_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N Λ : ℝ≥0 → Ω → ℝ} (hN_adap : StronglyAdapted ℱ N) (hΛ_adap : StronglyAdapted ℱ Λ)
    (hN_path : ∀ᵐ ω ∂P, Monotone (N · ω) ∧ (∀ u, ∃ k : ℕ, N u ω = k) ∧
      (∀ T : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ u v : ℝ≥0, u ≤ v → v ≤ T → v - u ≤ δ → N v ω - N u ω ≤ 1))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ Continuous (Λ · ω))
    (hM_mart : Martingale (fun t ω ↦ N t ω - Λ t ω) ℱ P)
    (hbd : ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ u : ℝ≥0, 0 ≤ N u ω ∧ N u ω ≤ K ∧ 0 ≤ Λ u ω ∧ Λ u ω ≤ K)
    (a : ℝ) :
    Martingale (doleansCountingExp a N Λ) ℱ P := by
  obtain ⟨K, hK⟩ := hbd
  let c : ℝ := 1 - Real.exp (-a)
  let Z := doleansCountingExp a N Λ
  let B : ℝ := Real.exp ((|a| + |c|) * K)
  have hZ_adap : StronglyAdapted ℱ Z := stronglyAdapted_doleansCountingExp a hN_adap hΛ_adap
  have hZ_bd (u : ℝ≥0) : ∀ᵐ ω ∂P, ‖Z u ω‖ ≤ B := by
    filter_upwards [hK] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (doleansCountingExp_pos a N Λ u ω)]
    exact doleans_bounded_exp_le (hω u).1 (hω u).2.1 (hω u).2.2.1 (hω u).2.2.2
  have hZ_int (u : ℝ≥0) : Integrable (Z u) P :=
    (integrable_const B).mono' ((hZ_adap u).mono (ℱ.le u)).aestronglyMeasurable (hZ_bd u)
  rw [hZ_adap.martingale_iff_setIntegral_eq hZ_int]
  intro s t hst A hA
  let Mproc (u : ℝ≥0) (ω : Ω) : ℝ := N u ω - Λ u ω
  let S (m : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range (2 ^ m),
    Z (dyadicNN s t m j) ω * (-c) *
      (Mproc (dyadicNN s t m (j + 1)) ω - Mproc (dyadicNN s t m j) ω)
  have hterm_int (m j : ℕ) :
      Integrable (fun ω ↦ (A.indicator (fun ω' ↦ Z (dyadicNN s t m j) ω' * (-c)) ω) *
        (Mproc (dyadicNN s t m (j + 1)) ω - Mproc (dyadicNN s t m j) ω)) P := by
    let u0 := dyadicNN s t m j
    have hsm : StronglyMeasurable[mΩ] (A.indicator (fun ω' ↦ Z u0 ω' * (-c))) :=
      (((hZ_adap u0).mono (ℱ.le u0)).mul stronglyMeasurable_const).indicator (ℱ.le s A hA)
    have hbdd : ∀ᵐ ω ∂P, ‖A.indicator (fun ω' ↦ Z u0 ω' * (-c)) ω‖ ≤ B * |c| := by
      filter_upwards [hZ_bd u0] with ω hω
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_mul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hω (abs_nonneg c)
    exact ((hM_mart.integrable _).sub (hM_mart.integrable _)).bdd_mul hsm.aestronglyMeasurable hbdd
  have hS_int_zero (m : ℕ) : ∫ ω in A, S m ω ∂P = 0 := by
    rw [← integral_indicator (ℱ.le s A hA)]
    have hAS : A.indicator (S m) = fun ω ↦ ∑ j ∈ Finset.range (2 ^ m),
        (A.indicator (fun ω' ↦ Z (dyadicNN s t m j) ω' * (-c)) ω) *
          (Mproc (dyadicNN s t m (j + 1)) ω - Mproc (dyadicNN s t m j) ω) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [S, hω]
    rw [hAS, integral_finsetSum _ fun j _ ↦ hterm_int m j]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    let u0 := dyadicNN s t m j
    let u1 := dyadicNN s t m (j + 1)
    have hj0 : j ≤ 2 ^ m := (Nat.le_succ j).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have hsu0 : s ≤ u0 := (dyadicNN_mem_Icc hst m hj0).1
    have hW_sm : StronglyMeasurable[ℱ u0] (A.indicator (fun ω' ↦ Z u0 ω' * (-c))) :=
      ((hZ_adap u0).mul stronglyMeasurable_const).indicator (ℱ.mono hsu0 A hA)
    have hW_bd : ∀ᵐ ω ∂P, ‖A.indicator (fun ω' ↦ Z u0 ω' * (-c)) ω‖ ≤ B * |c| := by
      filter_upwards [hZ_bd u0] with ω hω
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_mul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hω (abs_nonneg c)
    have hD_int : Integrable (Mproc u1 - Mproc u0) P :=
      (hM_mart.integrable u1).sub (hM_mart.integrable u0)
    have hD_cond : P[Mproc u1 - Mproc u0 | ℱ u0] =ᵐ[P] 0 := by
      have hself := condExp_of_stronglyMeasurable (ℱ.le u0) (hM_mart.stronglyMeasurable u0)
        (hM_mart.integrable u0)
      filter_upwards [condExp_sub (hM_mart.integrable u1) (hM_mart.integrable u0) (ℱ u0),
        hM_mart.condExp_ae_eq (dyadicNN_mono s t m j)] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, hself, sub_self, Pi.zero_apply]
    have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le u0) hW_sm hD_int (B * |c|) hW_bd
    have hzero : P[fun ω ↦ A.indicator (fun ω' ↦ Z u0 ω' * (-c)) ω *
        (Mproc u1 ω - Mproc u0 ω) | ℱ u0] =ᵐ[P] 0 := by
      filter_upwards [hpull, hD_cond] with ω h1 h2
      change P[_ | ℱ u0] ω = 0
      rw [show (A.indicator (fun ω' ↦ Z u0 ω' * (-c)) * (Mproc u1 - Mproc u0)) =
        fun ω ↦ A.indicator (fun ω' ↦ Z u0 ω' * (-c)) ω * (Mproc u1 ω - Mproc u0 ω) from rfl] at h1
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    rw [← integral_condExp (ℱ.le u0), integral_congr_ae hzero, Pi.zero_def, integral_zero]
  have hS_meas (m : ℕ) : AEStronglyMeasurable (S m) (P.restrict A) := by
    have hsm : StronglyMeasurable[mΩ] (S m) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        (((hZ_adap _).mono (ℱ.le _)).mul stronglyMeasurable_const).mul
          (((hM_mart.stronglyMeasurable _).mono (ℱ.le _)).sub
            ((hM_mart.stronglyMeasurable _).mono (ℱ.le _)))
    exact hsm.aestronglyMeasurable
  have hpath : ∀ᵐ ω ∂(P.restrict A),
      (∀ m, ‖S m ω‖ ≤ B * |c| * (2 * K)) ∧ Tendsto (fun m ↦ S m ω) atTop (𝓝 (Z t ω - Z s ω)) := by
    filter_upwards [ae_restrict_of_ae hN_path, ae_restrict_of_ae hΛ_path, ae_restrict_of_ae hK]
      with ω ⟨hN_mono, hN_nat, hN_unit⟩ ⟨hΛ_mono, hΛ_cont⟩ hKω
    have hdy := doleans_pathwise_dyadic (a := a) hst hN_mono hN_nat (hN_unit t) hΛ_mono hΛ_cont hKω
    exact ⟨fun m ↦ by rw [Real.norm_eq_abs]; exact hdy.1 m, hdy.2⟩
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ B * |c| * (2 * K)) hS_meas
    (integrable_const _) (fun m ↦ hpath.mono fun _ hω ↦ hω.1 m)
    (hpath.mono fun _ hω ↦ hω.2)
  have hdiff_zero : ∫ ω in A, (Z t ω - Z s ω) ∂P = 0 :=
    tendsto_nhds_unique hlim (by simpa only [hS_int_zero] using tendsto_const_nhds)
  rw [integral_sub (hZ_int t).integrableOn (hZ_int s).integrableOn, sub_eq_zero] at hdiff_zero
  exact hdiff_zero.symm

end BoundedMartingale

section LocalizedSupermartingale

private lemma stoppedProcess_eq_of_eq_top {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) {σ : Ω → WithTop ℝ≥0}
    {ω : Ω} (hσ : σ ω = ⊤) (u : ℝ≥0) : stoppedProcess f σ u ω = f u ω :=
  stoppedProcess_eq_of_le (hσ ▸ le_top)

private lemma stoppedProcess_eq_of_eq_coe {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) {σ : Ω → WithTop ℝ≥0}
    {ω : Ω} {r : ℝ≥0} (hσ : σ ω = r) (u : ℝ≥0) : stoppedProcess f σ u ω = f (min u r) ω := by
  rcases le_total u r with hur | hru
  · rw [stoppedProcess_eq_of_le (by rw [hσ]; exact WithTop.coe_le_coe.mpr hur), min_eq_left hur]
  · rw [stoppedProcess_eq_of_ge (by rw [hσ]; exact WithTop.coe_le_coe.mpr hru), hσ,
      min_eq_right hru]
    rfl

private lemma monotone_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hf : Monotone (f · ω)) : Monotone (stoppedProcess f σ · ω) := by
  cases hσ : σ ω with
  | top =>
    intro u v huv
    dsimp only
    rw [stoppedProcess_eq_of_eq_top f hσ u, stoppedProcess_eq_of_eq_top f hσ v]
    exact hf huv
  | coe r =>
    intro u v huv
    dsimp only
    rw [stoppedProcess_eq_of_eq_coe f hσ u, stoppedProcess_eq_of_eq_coe f hσ v]
    exact hf (min_le_min_right r huv)

private lemma exists_nat_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0}
    {ω : Ω} (hf : ∀ u, ∃ k : ℕ, f u ω = k) (u : ℝ≥0) :
    ∃ k : ℕ, stoppedProcess f σ u ω = k :=
  hf _

private lemma unitJump_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hf_unit : ∀ T : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ u v : ℝ≥0, u ≤ v → v ≤ T → v - u ≤ δ → f v ω - f u ω ≤ 1)
    (T : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → v ≤ T → v - u ≤ δ →
      stoppedProcess f σ v ω - stoppedProcess f σ u ω ≤ 1 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hf_unit T
  refine ⟨δ, hδ_pos, fun u v huv hvT hvu ↦ ?_⟩
  cases hσ : σ ω with
  | top =>
    rw [stoppedProcess_eq_of_eq_top f hσ u, stoppedProcess_eq_of_eq_top f hσ v]
    exact hδ u v huv hvT hvu
  | coe r =>
    rw [stoppedProcess_eq_of_eq_coe f hσ u, stoppedProcess_eq_of_eq_coe f hσ v]
    have hsub_le : min v r - min u r ≤ v - u := by
      rcases le_total u r with hur | hru
      · rcases le_total v r with hvr | hrv
        · rw [min_eq_left hur, min_eq_left hvr]
        · rw [min_eq_left hur, min_eq_right hrv]
          exact tsub_le_tsub_right hrv u
      · rw [min_eq_right hru, min_eq_right (hru.trans huv), tsub_self]
        exact zero_le
    exact hδ (min u r) (min v r) (min_le_min_right r huv) ((min_le_left v r).trans hvT)
      (hsub_le.trans hvu)

private lemma continuous_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0}
    {ω : Ω} (hf : Continuous (f · ω)) : Continuous (stoppedProcess f σ · ω) := by
  cases hσ : σ ω with
  | top =>
    have hfun : (stoppedProcess f σ · ω) = (f · ω) := funext (stoppedProcess_eq_of_eq_top f hσ)
    rw [hfun]
    exact hf
  | coe r =>
    have hfun : (stoppedProcess f σ · ω) = fun u : ℝ≥0 ↦ f (min u r) ω :=
      funext (stoppedProcess_eq_of_eq_coe f hσ)
    rw [hfun]
    exact hf.comp (continuous_id.min continuous_const)

/-- Localized Doléans–Dade local martingale theorem: under a localizing sequence `σ` along which
the stopped processes `N^{σ_n}` and `Λ^{σ_n}` are strongly adapted, uniformly bounded in `[0, K_n]`,
and satisfy `Martingale (stoppedProcess (N - Λ) (σ n)) ℱ P`, the counting Doléans–Dade exponential
`doleansCountingExp a N Λ` is a local martingale in the sense of `ProbabilityTheory.Locally`. -/
theorem locally_martingale_doleansCountingExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N Λ : ℝ≥0 → Ω → ℝ}
    (hN_path : ∀ᵐ ω ∂P, Monotone (N · ω) ∧ (∀ u, ∃ k : ℕ, N u ω = k) ∧
      (∀ T : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ u v : ℝ≥0, u ≤ v → v ≤ T → v - u ≤ δ → N v ω - N u ω ≤ 1))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ Continuous (Λ · ω))
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence ℱ σ P)
    (hN_stop_adap : ∀ n, StronglyAdapted ℱ (stoppedProcess N (σ n)))
    (hΛ_stop_adap : ∀ n, StronglyAdapted ℱ (stoppedProcess Λ (σ n)))
    (hstop_bd : ∀ n, ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      0 ≤ stoppedProcess N (σ n) u ω ∧ stoppedProcess N (σ n) u ω ≤ K ∧
      0 ≤ stoppedProcess Λ (σ n) u ω ∧ stoppedProcess Λ (σ n) u ω ≤ K)
    (hstop_mart : ∀ n, Martingale (stoppedProcess (fun t ω ↦ N t ω - Λ t ω) (σ n)) ℱ P)
    (a : ℝ) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (doleansCountingExp a N Λ) P := by
  refine ⟨σ, hσ, fun n ↦ ?_⟩
  have hmart_n : Martingale (doleansCountingExp a (stoppedProcess N (σ n))
      (stoppedProcess Λ (σ n))) ℱ P := by
    refine martingale_doleansCountingExp_of_bounded (hN_stop_adap n) (hΛ_stop_adap n) ?_ ?_ ?_
      (hstop_bd n) a
    · filter_upwards [hN_path] with ω ⟨hmono, hnat, hunit⟩
      exact ⟨monotone_stoppedProcess hmono, exists_nat_stoppedProcess hnat,
        unitJump_stoppedProcess hunit⟩
    · filter_upwards [hΛ_path] with ω ⟨hmono, hcont⟩
      exact ⟨monotone_stoppedProcess hmono, continuous_stoppedProcess hcont⟩
    · convert hstop_mart n using 1
      ext t ω
      simp [stoppedProcess]
  rw [stoppedProcess_indicator_comm', stoppedProcess_doleansCountingExp]
  exact hmart_n.indicator fun t ↦
    ℱ.mono bot_le _ ((hσ.isStoppingTime n).measurableSet_gt ⊥)

/-- Unbounded Doléans–Dade exponential supermartingale theorem for counting processes:
under the localization hypotheses of `locally_martingale_doleansCountingExp`, together with strong
adaptedness of `N` and `Λ` and `P`-integrability of `doleansCountingExp a N Λ 0` (automatic when
`N 0 = 0` and `Λ 0 = 0`), `doleansCountingExp a N Λ` is an `(ℱ, P)`-supermartingale. -/
theorem supermartingale_doleansCountingExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N Λ : ℝ≥0 → Ω → ℝ} (hN_adap : StronglyAdapted ℱ N) (hΛ_adap : StronglyAdapted ℱ Λ)
    (hN_path : ∀ᵐ ω ∂P, Monotone (N · ω) ∧ (∀ u, ∃ k : ℕ, N u ω = k) ∧
      (∀ T : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ u v : ℝ≥0, u ≤ v → v ≤ T → v - u ≤ δ → N v ω - N u ω ≤ 1))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ Continuous (Λ · ω))
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence ℱ σ P)
    (hN_stop_adap : ∀ n, StronglyAdapted ℱ (stoppedProcess N (σ n)))
    (hΛ_stop_adap : ∀ n, StronglyAdapted ℱ (stoppedProcess Λ (σ n)))
    (hstop_bd : ∀ n, ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      0 ≤ stoppedProcess N (σ n) u ω ∧ stoppedProcess N (σ n) u ω ≤ K ∧
      0 ≤ stoppedProcess Λ (σ n) u ω ∧ stoppedProcess Λ (σ n) u ω ≤ K)
    (hstop_mart : ∀ n, Martingale (stoppedProcess (fun t ω ↦ N t ω - Λ t ω) (σ n)) ℱ P)
    (a : ℝ) (h0_int : Integrable (doleansCountingExp a N Λ 0) P) :
    Supermartingale (doleansCountingExp a N Λ) ℱ P :=
  (stronglyAdapted_doleansCountingExp a hN_adap hΛ_adap
    |>.supermartingale_of_locally_martingale_of_nonneg)
    (locally_martingale_doleansCountingExp hN_path hΛ_path hσ hN_stop_adap hΛ_stop_adap
      hstop_bd hstop_mart a)
    (ae_of_all P fun ω u ↦ doleansCountingExp_nonneg a N Λ u ω) h0_int

end LocalizedSupermartingale

section ExponentialTailInequalities

/-- Elementary optimal-tilt rate bound: for `ε ∈ (0, 1)` and `a = -Real.log (1 - ε)`,
`1 - Real.exp (-a) - a * (1 - ε) = ε + (1 - ε) * Real.log (1 - ε) ≥ ε ^ 2 / 2 > 0`. -/
theorem rate_doleansCountingExp_ge_sq_div_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let a := -Real.log (1 - ε)
    0 < a ∧
      1 - Real.exp (-a) - a * (1 - ε) = ε + (1 - ε) * Real.log (1 - ε) ∧
      ε ^ 2 / 2 ≤ 1 - Real.exp (-a) - a * (1 - ε) ∧
      0 < ε ^ 2 / 2 := by
  intro a
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg h1ε (by linarith))
  have heq : 1 - Real.exp (-a) - a * (1 - ε) = ε + (1 - ε) * Real.log (1 - ε) := by
    dsimp only [a]
    rw [neg_neg, Real.exp_log h1ε]
    ring
  have hineq : ε ^ 2 / 2 ≤ ε + (1 - ε) * Real.log (1 - ε) := by
    let φ : ℝ → ℝ := fun x ↦ x + (1 - x) * Real.log (1 - x) - x ^ 2 / 2
    have hderiv : ∀ x ∈ Icc (0 : ℝ) ε,
        HasDerivAt φ (-Real.log (1 - x) - x) x := by
      intro x hx
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
        (hasDerivAt_id x).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x :=
        hsub.log h1x.ne'
      have hprod : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
          ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x :=
        hsub.mul hlog
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        have h := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
        convert h using 1
        ring
      have hsum : HasDerivAt φ
          (1 + ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) - x) x :=
        ((hasDerivAt_id x).add hprod).sub hsq
      have hval : 1 + ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) - x =
          -Real.log (1 - x) - x := by
        field_simp [h1x.ne']
        ring
      exact hval ▸ hsum
    have hmono : MonotoneOn φ (Icc 0 ε) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) ?_ ?_ ?_
      · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hderiv x hx').deriv]
        have h1x : 0 < 1 - x := by linarith [hx'.2]
        have hlog_le : Real.log (1 - x) ≤ (1 - x) - 1 := Real.log_le_sub_one_of_pos h1x
        linarith
    have h0le : φ 0 ≤ φ ε := hmono ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩ hε0.le
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0] at h0le
    dsimp only [φ] at h0le
    linarith
  exact ⟨ha_pos, heq, heq.symm ▸ hineq, by positivity⟩

/-- Conditional large-compensator / small-count exponential tail bound: if
`doleansCountingExp a N Λ` is an `(ℱ, P)`-supermartingale for `a > 0`, then for `s ≤ t` and any
`v, ε ∈ ℝ`, the conditional probability given `ℱ s` of
`{N t - N s ≤ (1 - ε) * v ∧ v ≤ Λ t - Λ s}` is `P`-a.e. at most
`Real.exp (-(1 - Real.exp (-a) - a * (1 - ε)) * v)`. -/
theorem condExp_indicator_smallCount_largeCompensator_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N Λ : ℝ≥0 → Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hZ : Supermartingale (doleansCountingExp a N Λ) ℱ P)
    (hN_adap : StronglyAdapted ℱ N) (hΛ_adap : StronglyAdapted ℱ Λ)
    {s t : ℝ≥0} (hst : s ≤ t) (v ε : ℝ) :
    let E := {ω : Ω | N t ω - N s ω ≤ (1 - ε) * v ∧ v ≤ Λ t ω - Λ s ω}
    let γ := 1 - Real.exp (-a) - a * (1 - ε)
    P[E.indicator (1 : Ω → ℝ) | ℱ s] ≤ᵐ[P] fun _ ↦ Real.exp (-γ * v) := by
  intro E γ
  let Z := doleansCountingExp a N Λ
  have h1e : 0 ≤ 1 - Real.exp (-a) := by
    have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hE_meas : MeasurableSet[mΩ] E := by
    have hNt : Measurable[mΩ] (N t) := ((hN_adap t).mono (ℱ.le t)).measurable
    have hNs : Measurable[mΩ] (N s) := ((hN_adap s).mono (ℱ.le s)).measurable
    have hΛt : Measurable[mΩ] (Λ t) := ((hΛ_adap t).mono (ℱ.le t)).measurable
    have hΛs : Measurable[mΩ] (Λ s) := ((hΛ_adap s).mono (ℱ.le s)).measurable
    exact (measurableSet_le (hNt.sub hNs) measurable_const).inter
      (measurableSet_le measurable_const (hΛt.sub hΛs))
  have hpt : ∀ ω, Z s ω * Real.exp (γ * v) * E.indicator (1 : Ω → ℝ) ω ≤ Z t ω := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one, Z]
      rw [doleansCountingExp_factor a N Λ s t ω]
      apply mul_le_mul_of_nonneg_left _ (doleansCountingExp_nonneg a N Λ s ω)
      rw [doleansCountingExp_apply]
      apply Real.exp_le_exp.mpr
      have h1 : -a * ((1 - ε) * v) ≤ -a * (N t ω - N s ω) := by
        have := mul_le_mul_of_nonneg_left hω.1 ha.le
        linarith
      have h2 : (1 - Real.exp (-a)) * v ≤ (1 - Real.exp (-a)) * (Λ t ω - Λ s ω) :=
        mul_le_mul_of_nonneg_left hω.2 h1e
      have h3 : γ * v = -a * ((1 - ε) * v) + (1 - Real.exp (-a)) * v := by
        dsimp only [γ]; ring
      linarith
    · simp only [Set.indicator_of_notMem hω, mul_zero]
      exact doleansCountingExp_nonneg a N Λ t ω
  have hind_int : Integrable (E.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hmul_int :
      Integrable (fun ω ↦ (Z s ω * Real.exp (γ * v)) * E.indicator (1 : Ω → ℝ) ω) P := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ (Z s ω * Real.exp (γ * v)) * E.indicator (1 : Ω → ℝ) ω) P :=
      ((((hZ.stronglyAdapted s).mono (ℱ.le s)).mul stronglyMeasurable_const).mul
        (stronglyMeasurable_const.indicator hE_meas)).aestronglyMeasurable
    refine (hZ.integrable t).mono' hsm (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hpt ω
    · refine mul_nonneg (mul_nonneg (doleansCountingExp_nonneg a N Λ s ω) (Real.exp_nonneg _)) ?_
      by_cases hω : ω ∈ E <;> simp [hω]
  have hmono : P[fun ω ↦ (Z s ω * Real.exp (γ * v)) * E.indicator (1 : Ω → ℝ) ω | ℱ s] ≤ᵐ[P]
      P[Z t | ℱ s] :=
    condExp_mono hmul_int (hZ.integrable t) (ae_of_all P hpt)
  have hpull : P[fun ω ↦ (Z s ω * Real.exp (γ * v)) * E.indicator (1 : Ω → ℝ) ω | ℱ s] =ᵐ[P]
      (fun ω ↦ Z s ω * Real.exp (γ * v)) * P[E.indicator (1 : Ω → ℝ) | ℱ s] :=
    condExp_mul_of_stronglyMeasurable_left ((hZ.stronglyAdapted s).mul stronglyMeasurable_const)
      hmul_int hind_int
  filter_upwards [hpull, hmono, hZ.condExp_ae_le hst] with ω h1 h2 h3
  have hle : Z s ω * Real.exp (γ * v) * P[E.indicator (1 : Ω → ℝ) | ℱ s] ω ≤ Z s ω := by
    have h1' : P[fun ω ↦ (Z s ω * Real.exp (γ * v)) * E.indicator (1 : Ω → ℝ) ω | ℱ s] ω =
        Z s ω * Real.exp (γ * v) * P[E.indicator (1 : Ω → ℝ) | ℱ s] ω := h1
    linarith
  have hZs_pos : 0 < Z s ω := doleansCountingExp_pos a N Λ s ω
  have hprod_le : Real.exp (γ * v) * P[E.indicator (1 : Ω → ℝ) | ℱ s] ω ≤ 1 := by
    have : Z s ω * (Real.exp (γ * v) * P[E.indicator (1 : Ω → ℝ) | ℱ s] ω) ≤ Z s ω * 1 := by
      linarith
    exact le_of_mul_le_mul_left this hZs_pos
  have hexp_pos : 0 < Real.exp (-γ * v) := Real.exp_pos _
  have hmul_le := mul_le_mul_of_nonneg_left hprod_le hexp_pos.le
  rw [← mul_assoc, ← Real.exp_add, show -γ * v + γ * v = 0 by ring, Real.exp_zero,
    one_mul, mul_one] at hmul_le
  exact hmul_le

/-- Event-integrated large-compensator / small-count exponential tail bound for any `ℱ s`-measurable
event `G`: `P.real (G ∩ {N t - N s ≤ (1 - ε) * v ∧ v ≤ Λ t - Λ s}) ≤ P.real G * exp (-γ * v)`. -/
theorem measureReal_inter_smallCount_largeCompensator_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N Λ : ℝ≥0 → Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hZ : Supermartingale (doleansCountingExp a N Λ) ℱ P)
    (hN_adap : StronglyAdapted ℱ N) (hΛ_adap : StronglyAdapted ℱ Λ)
    {s t : ℝ≥0} (hst : s ≤ t) (v ε : ℝ)
    {G : Set Ω} (hG : MeasurableSet[ℱ s] G) :
    let E := {ω : Ω | N t ω - N s ω ≤ (1 - ε) * v ∧ v ≤ Λ t ω - Λ s ω}
    let γ := 1 - Real.exp (-a) - a * (1 - ε)
    P.real (G ∩ E) ≤ P.real G * Real.exp (-γ * v) := by
  intro E γ
  have hE_meas : MeasurableSet[mΩ] E := by
    have hNt : Measurable[mΩ] (N t) := ((hN_adap t).mono (ℱ.le t)).measurable
    have hNs : Measurable[mΩ] (N s) := ((hN_adap s).mono (ℱ.le s)).measurable
    have hΛt : Measurable[mΩ] (Λ t) := ((hΛ_adap t).mono (ℱ.le t)).measurable
    have hΛs : Measurable[mΩ] (Λ s) := ((hΛ_adap s).mono (ℱ.le s)).measurable
    exact (measurableSet_le (hNt.sub hNs) measurable_const).inter
      (measurableSet_le measurable_const (hΛt.sub hΛs))
  have hcond : P[E.indicator (1 : Ω → ℝ) | ℱ s] ≤ᵐ[P] fun _ ↦ Real.exp (-γ * v) :=
    condExp_indicator_smallCount_largeCompensator_le ha hZ hN_adap hΛ_adap hst v ε
  have hG_int_eq : ∫ ω in G, P[E.indicator (1 : Ω → ℝ) | ℱ s] ω ∂P =
      ∫ ω in G, E.indicator (1 : Ω → ℝ) ω ∂P :=
    setIntegral_condExp (ℱ.le s) ((integrable_const (1 : ℝ)).indicator hE_meas) hG
  have hlhs : ∫ ω in G, E.indicator (1 : Ω → ℝ) ω ∂P = P.real (G ∩ E) := by
    rw [setIntegral_indicator hE_meas]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  have hrhs : ∫ ω in G, Real.exp (-γ * v) ∂P = P.real G * Real.exp (-γ * v) := by
    rw [setIntegral_const, smul_eq_mul]
  rw [← hlhs, ← hG_int_eq, ← hrhs]
  exact setIntegral_mono_ae integrable_condExp.integrableOn
    (integrableOn_const (measure_ne_top P G)) hcond

/-- Optimal quadratic-rate event-integrated exponential tail bound at `a = -Real.log (1 - ε)`:
for `ε ∈ (0, 1)`, `v ≥ 0`, and `G ∈ ℱ s`,
`P.real (G ∩ {N t - N s ≤ (1 - ε) * v ∧ v ≤ Λ t - Λ s}) ≤ P.real G * exp (-(ε ^ 2 / 2) * v)`. -/
theorem measureReal_inter_smallCount_largeCompensator_le_exp_neg_sq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N Λ : ℝ≥0 → Ω → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hZ : Supermartingale (doleansCountingExp (-Real.log (1 - ε)) N Λ) ℱ P)
    (hN_adap : StronglyAdapted ℱ N) (hΛ_adap : StronglyAdapted ℱ Λ)
    {s t : ℝ≥0} (hst : s ≤ t) {v : ℝ} (hv : 0 ≤ v)
    {G : Set Ω} (hG : MeasurableSet[ℱ s] G) :
    P.real (G ∩ {ω : Ω | N t ω - N s ω ≤ (1 - ε) * v ∧ v ≤ Λ t ω - Λ s ω}) ≤
      P.real G * Real.exp (-(ε ^ 2 / 2) * v) := by
  obtain ⟨ha_pos, _, hrate, _⟩ := rate_doleansCountingExp_ge_sq_div_two hε0 hε1
  refine (measureReal_inter_smallCount_largeCompensator_le ha_pos hZ hN_adap hΛ_adap
    hst v ε hG).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg)
  nlinarith

/-- Unconditional (`s = 0`, `G = Set.univ`) large-compensator / small-count exponential tail bound
when `N 0 = 0` and `Λ 0 = 0`. -/
theorem measureReal_smallCount_largeCompensator_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N Λ : ℝ≥0 → Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hZ : Supermartingale (doleansCountingExp a N Λ) ℱ P)
    (hN_adap : StronglyAdapted ℱ N) (hΛ_adap : StronglyAdapted ℱ Λ)
    (hN0 : ∀ ω, N 0 ω = 0) (hΛ0 : ∀ ω, Λ 0 ω = 0)
    (t : ℝ≥0) (v ε : ℝ) :
    let γ := 1 - Real.exp (-a) - a * (1 - ε)
    P.real {ω : Ω | N t ω ≤ (1 - ε) * v ∧ v ≤ Λ t ω} ≤ Real.exp (-γ * v) := by
  have h := measureReal_inter_smallCount_largeCompensator_le ha hZ hN_adap hΛ_adap
    (zero_le (a := t)) v ε (@MeasurableSet.univ Ω (ℱ 0))
  simpa [hN0, hΛ0, probReal_univ] using h

/-- Unconditional (`s = 0`, `G = Set.univ`) optimal quadratic-rate exponential tail bound when
`N 0 = 0` and `Λ 0 = 0`. -/
theorem measureReal_smallCount_largeCompensator_le_exp_neg_sq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N Λ : ℝ≥0 → Ω → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hZ : Supermartingale (doleansCountingExp (-Real.log (1 - ε)) N Λ) ℱ P)
    (hN_adap : StronglyAdapted ℱ N) (hΛ_adap : StronglyAdapted ℱ Λ)
    (hN0 : ∀ ω, N 0 ω = 0) (hΛ0 : ∀ ω, Λ 0 ω = 0)
    (t : ℝ≥0) {v : ℝ} (hv : 0 ≤ v) :
    P.real {ω : Ω | N t ω ≤ (1 - ε) * v ∧ v ≤ Λ t ω} ≤ Real.exp (-(ε ^ 2 / 2) * v) := by
  have h := measureReal_inter_smallCount_largeCompensator_le_exp_neg_sq hε0 hε1 hZ hN_adap hΛ_adap
    (zero_le (a := t)) hv (@MeasurableSet.univ Ω (ℱ 0))
  simpa [hN0, hΛ0, probReal_univ] using h

end ExponentialTailInequalities

section Witnesses

private def singleJumpObs (t : ℝ≥0) (ω : ℝ) : ℝ :=
  if ω ≤ (t : ℝ) then ω else (t : ℝ) + 1

private lemma measurable_singleJumpObs (t : ℝ≥0) : Measurable (singleJumpObs t) :=
  measurable_id.ite measurableSet_Iic measurable_const

private def singleJumpFiltration : Filtration ℝ≥0 Real.measurableSpace where
  seq t := MeasurableSpace.comap (singleJumpObs t) Real.measurableSpace
  mono' s t hst := by
    change MeasurableSpace.comap (singleJumpObs s) Real.measurableSpace ≤
      MeasurableSpace.comap (singleJumpObs t) Real.measurableSpace
    have hcomp : singleJumpObs s = singleJumpObs s ∘ singleJumpObs t := by
      ext ω
      simp only [Function.comp_apply, singleJumpObs]
      have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
      by_cases ht : ω ≤ (t : ℝ)
      · simp [ht]
      · have hs : ¬ ω ≤ (s : ℝ) := fun h ↦ ht (h.trans hst')
        have hts : ¬ (t : ℝ) + 1 ≤ (s : ℝ) := by linarith
        simp [ht, hs, hts]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_singleJumpObs s).comap_le
  le' t := (measurable_singleJumpObs t).comap_le

private def singleJumpN (t : ℝ≥0) (ω : ℝ) : ℝ := if ω ≤ (t : ℝ) then 1 else 0

private def singleJumpΛ (t : ℝ≥0) (ω : ℝ) : ℝ := min (t : ℝ) (max ω 0)

private lemma stronglyAdapted_singleJumpN :
    StronglyAdapted singleJumpFiltration singleJumpN := by
  intro t
  have hcomp : singleJumpN t = (fun x : ℝ ↦ if x ≤ (t : ℝ) then (1 : ℝ) else 0) ∘
      singleJumpObs t := by
    ext ω
    simp only [singleJumpN, singleJumpObs, Function.comp_apply]
    by_cases h : ω ≤ (t : ℝ)
    · simp [h]
    · have hgt : ¬ (t : ℝ) + 1 ≤ (t : ℝ) := by linarith
      simp [h, hgt]
  rw [hcomp]
  exact ((measurable_const.ite measurableSet_Iic measurable_const).comp
    (comap_measurable (singleJumpObs t))).stronglyMeasurable

private lemma stronglyAdapted_singleJumpΛ :
    StronglyAdapted singleJumpFiltration singleJumpΛ := by
  intro t
  have hcomp : singleJumpΛ t = (fun x : ℝ ↦ min (t : ℝ) (max x 0)) ∘ singleJumpObs t := by
    ext ω
    simp only [singleJumpΛ, singleJumpObs, Function.comp_apply]
    by_cases h : ω ≤ (t : ℝ)
    · simp [h]
    · have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      have hω0 : 0 ≤ ω := ht0.trans (le_of_not_ge h)
      rw [ite_eq_right h, max_eq_left hω0, max_eq_left (by linarith : (0 : ℝ) ≤ (t : ℝ) + 1),
        min_eq_left (le_of_not_ge h), min_eq_left (by linarith : (t : ℝ) ≤ (t : ℝ) + 1)]
  rw [hcomp]
  exact (((measurable_const.min (measurable_id.max measurable_const)).comp
    (comap_measurable (singleJumpObs t)))).stronglyMeasurable

private lemma expMeasure_one_setIntegral_Ioc_sub {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω in Ioi (s : ℝ),
      ((singleJumpN t ω - singleJumpΛ t ω) - (singleJumpN s ω - singleJumpΛ s ω))
        ∂(expMeasure 1) = 0 := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hrew : ∀ ω ∈ Ioi (s : ℝ),
      (singleJumpN t ω - singleJumpΛ t ω) - (singleJumpN s ω - singleJumpΛ s ω) =
        (Ioc (s : ℝ) (t : ℝ)).indicator (fun x : ℝ ↦ 1 - (x - (s : ℝ))) ω +
          (Ioi (t : ℝ)).indicator (fun _ : ℝ ↦ -((t : ℝ) - (s : ℝ))) ω := by
    intro ω hω
    have hωs : (s : ℝ) < ω := hω
    have hω0 : 0 ≤ ω := hs0.trans hωs.le
    simp only [singleJumpN, singleJumpΛ, ite_eq_right (not_le.mpr hωs), max_eq_left hω0,
      min_eq_left hωs.le]
    by_cases hωt : ω ≤ (t : ℝ)
    · have hmem : ω ∈ Ioc (s : ℝ) (t : ℝ) := ⟨hωs, hωt⟩
      have hnot : ω ∉ Ioi (t : ℝ) := not_lt.mpr hωt
      simp only [ite_eq_left hωt, min_eq_right hωt, Set.indicator_of_mem hmem,
        Set.indicator_of_notMem hnot, add_zero]
      ring
    · have hgt : ω ∈ Ioi (t : ℝ) := lt_of_not_ge hωt
      have hnot : ω ∉ Ioc (s : ℝ) (t : ℝ) := fun h ↦ hωt h.2
      simp only [ite_eq_right hωt, min_eq_left (Set.mem_Ioi.mp hgt).le,
        Set.indicator_of_notMem hnot, Set.indicator_of_mem hgt, zero_add]
      ring
  have hstep1 : ∫ ω in Ioi (s : ℝ),
      ((singleJumpN t ω - singleJumpΛ t ω) - (singleJumpN s ω - singleJumpΛ s ω))
        ∂(expMeasure 1) =
      ∫ ω in Ioi (s : ℝ),
        ((Ioc (s : ℝ) (t : ℝ)).indicator (fun x : ℝ ↦ 1 - (x - (s : ℝ))) ω +
          (Ioi (t : ℝ)).indicator (fun _ : ℝ ↦ -((t : ℝ) - (s : ℝ))) ω) ∂(expMeasure 1) :=
    setIntegral_congr_fun measurableSet_Ioi hrew
  rw [hstep1]
  have h1_int : IntegrableOn
      ((Ioc (s : ℝ) (t : ℝ)).indicator (fun x : ℝ ↦ 1 - (x - (s : ℝ))))
      (Ioi (s : ℝ)) (expMeasure 1) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    refine Integrable.integrableOn ?_
    refine ((integrable_const (1 : ℝ)).sub
      ((TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr
        (ae_of_all _ fun x ↦ by simp) |>.sub (integrable_const (s : ℝ)))).indicator
      measurableSet_Ioc
  have h2_int : IntegrableOn
      ((Ioi (t : ℝ)).indicator (fun _ : ℝ ↦ -((t : ℝ) - (s : ℝ))))
      (Ioi (s : ℝ)) (expMeasure 1) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    exact (integrable_const _).indicator measurableSet_Ioi |>.integrableOn
  rw [integral_add h1_int h2_int,
    setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr Ioc_subset_Ioi_self,
    Set.inter_eq_right.mpr (Ioi_subset_Ioi hst')]
  have hterm2 : ∫ ω in Ioi (t : ℝ), -((t : ℝ) - (s : ℝ)) ∂(expMeasure 1) =
      -((t : ℝ) - (s : ℝ)) * Real.exp (-(t : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos (t : ℝ), ite_eq_left ht0, one_mul,
      mul_comm]
  have hterm1 : ∫ ω in Ioc (s : ℝ) (t : ℝ), (1 - (ω - (s : ℝ))) ∂(expMeasure 1) =
      ((t : ℝ) - (s : ℝ)) * Real.exp (-(t : ℝ)) := by
    rw [← integral_indicator measurableSet_Ioc,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
    have hsimp : ∫ x in Ioi (0 : ℝ),
        (1 * Real.exp (-(1 * x))) •
          (Ioc (s : ℝ) (t : ℝ)).indicator (fun ω : ℝ ↦ 1 - (ω - (s : ℝ))) x =
        ∫ x in Ioc (s : ℝ) (t : ℝ), Real.exp (-x) * (1 - (x - (s : ℝ))) := by
      have hpull_ind : ∀ x : ℝ, (1 * Real.exp (-(1 * x))) •
          (Ioc (s : ℝ) (t : ℝ)).indicator (fun ω : ℝ ↦ 1 - (ω - (s : ℝ))) x =
          (Ioc (s : ℝ) (t : ℝ)).indicator (fun ω : ℝ ↦ Real.exp (-ω) * (1 - (ω - (s : ℝ)))) x := by
        intro x
        by_cases hx : x ∈ Ioc (s : ℝ) (t : ℝ) <;> simp [hx, smul_eq_mul]
      simp_rw [hpull_ind]
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs0))]
    rw [hsimp, ← intervalIntegral.integral_of_le hst']
    let F : ℝ → ℝ := fun x ↦ (x - (s : ℝ)) * Real.exp (-x)
    have hF : ∀ x ∈ uIcc (s : ℝ) (t : ℝ),
        HasDerivAt F (Real.exp (-x) * (1 - (x - (s : ℝ)))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ y - (s : ℝ)) 1 x :=
        (hasDerivAt_id x).sub_const (s : ℝ)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      convert h1.mul h2 using 1
      ring
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-x) * (1 - (x - (s : ℝ))))
        (uIcc (s : ℝ) (t : ℝ)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hcont.intervalIntegrable)]
    simp [F]
  rw [hterm1, hterm2]
  ring

private lemma martingale_singleJump :
    Martingale (fun t ω ↦ singleJumpN t ω - singleJumpΛ t ω)
      singleJumpFiltration (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hadap : StronglyAdapted singleJumpFiltration
      (fun t ω ↦ singleJumpN t ω - singleJumpΛ t ω) :=
    stronglyAdapted_singleJumpN.sub stronglyAdapted_singleJumpΛ
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ singleJumpN t ω - singleJumpΛ t ω) (expMeasure 1) := by
    have hN_bd : ∀ ω, ‖singleJumpN t ω‖ ≤ 1 := by
      intro ω; simp only [singleJumpN]; split_ifs <;> norm_num
    have hΛ_bd : ∀ ω, ‖singleJumpΛ t ω‖ ≤ (t : ℝ) := by
      intro ω
      simp only [singleJumpΛ, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_min (NNReal.coe_nonneg t) (le_max_right ω 0))]
      exact min_le_left _ _
    have hN_int : Integrable (singleJumpN t) (expMeasure 1) :=
      (integrable_const (1 : ℝ)).mono'
        ((stronglyAdapted_singleJumpN t).mono (singleJumpFiltration.le t)).aestronglyMeasurable
        (ae_of_all _ hN_bd)
    have hΛ_int : Integrable (singleJumpΛ t) (expMeasure 1) :=
      (integrable_const (t : ℝ)).mono'
        ((stronglyAdapted_singleJumpΛ t).mono (singleJumpFiltration.le t)).aestronglyMeasurable
        (ae_of_all _ hΛ_bd)
    exact hN_int.sub hΛ_int
  rw [hadap.martingale_iff_setIntegral_eq hint]
  intro s t hst A hA
  rcases hA with ⟨B, hB, rfl⟩
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hdiff_zero_on_Iic : ∀ ω ∈ Iic (s : ℝ),
      (singleJumpN t ω - singleJumpΛ t ω) - (singleJumpN s ω - singleJumpΛ s ω) = 0 := by
    intro ω hω
    have hωs : ω ≤ (s : ℝ) := hω
    have hωt : ω ≤ (t : ℝ) := hωs.trans hst'
    simp only [singleJumpN, singleJumpΛ, ite_eq_left hωs, ite_eq_left hωt]
    have hm1 : min (s : ℝ) (max ω 0) = max ω 0 :=
      min_eq_right (max_le hωs (NNReal.coe_nonneg s))
    have hm2 : min (t : ℝ) (max ω 0) = max ω 0 :=
      min_eq_right (max_le hωt (NNReal.coe_nonneg t))
    rw [hm1, hm2]
    ring
  suffices h0 : ∫ ω in singleJumpObs s ⁻¹' B,
      ((singleJumpN t ω - singleJumpΛ t ω) - (singleJumpN s ω - singleJumpΛ s ω))
        ∂(expMeasure 1) = 0 by
    rw [integral_sub (hint t).integrableOn (hint s).integrableOn, sub_eq_zero] at h0
    exact h0.symm
  have hsplit : singleJumpObs s ⁻¹' B =
      (singleJumpObs s ⁻¹' B ∩ Iic (s : ℝ)) ∪ (singleJumpObs s ⁻¹' B ∩ Ioi (s : ℝ)) := by
    ext ω
    simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
    constructor
    · intro h; rcases le_or_gt ω (s : ℝ) with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (singleJumpObs s ⁻¹' B ∩ Iic (s : ℝ))
      (singleJumpObs s ⁻¹' B ∩ Ioi (s : ℝ)) :=
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2)
  have hm_pre : MeasurableSet (singleJumpObs s ⁻¹' B) := measurable_singleJumpObs s hB
  have hdiff_int : Integrable
      (fun ω ↦ (singleJumpN t ω - singleJumpΛ t ω) - (singleJumpN s ω - singleJumpΛ s ω))
      (expMeasure 1) := (hint t).sub (hint s)
  rw [hsplit, setIntegral_union hdisj (hm_pre.inter measurableSet_Ioi)
    hdiff_int.integrableOn hdiff_int.integrableOn]
  have hpart1 : ∫ ω in singleJumpObs s ⁻¹' B ∩ Iic (s : ℝ),
      ((singleJumpN t ω - singleJumpΛ t ω) - (singleJumpN s ω - singleJumpΛ s ω))
        ∂(expMeasure 1) = 0 := by
    rw [setIntegral_congr_fun (hm_pre.inter measurableSet_Iic)
      (fun ω hω ↦ hdiff_zero_on_Iic ω hω.2), integral_zero]
  rw [hpart1, zero_add]
  by_cases hmem : (s : ℝ) + 1 ∈ B
  · have heq : singleJumpObs s ⁻¹' B ∩ Ioi (s : ℝ) = Ioi (s : ℝ) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, and_iff_right_iff_imp]
      intro hω
      simp [singleJumpObs, not_le.mpr hω, hmem]
    rw [heq]
    exact expMeasure_one_setIntegral_Ioc_sub hst
  · have heq : singleJumpObs s ⁻¹' B ∩ Ioi (s : ℝ) = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
      intro hBω hω
      simp only [singleJumpObs, ite_eq_right (not_le.mpr hω)] at hBω
      exact hmem hBω
    rw [heq, setIntegral_empty]

/-- Positive `[Nontrivial]` witness on `(ℝ, expMeasure 1)`: for a single unit-rate exponential
jump `N t ω = 1_{ω ≤ t}` with continuous compensator `Λ t ω = min t (max ω 0)` on its natural
jump filtration, `N - Λ` is a martingale and `doleansCountingExp a N Λ` is a true martingale
(hence supermartingale) for every `a ∈ ℝ`, with nondegenerate count `¬ (N 1 =ᵐ[P] 0)`. -/
theorem exists_supermartingale_doleansCountingExp :
    ∃ (ℱ : Filtration ℝ≥0 Real.measurableSpace) (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (N Λ : ℝ≥0 → ℝ → ℝ),
      StronglyAdapted ℱ N ∧ StronglyAdapted ℱ Λ ∧
      Martingale (fun t ω ↦ N t ω - Λ t ω) ℱ P ∧
      ¬ (N 1 =ᵐ[P] 0) ∧
      ∀ a : ℝ, Supermartingale (doleansCountingExp a N Λ) ℱ P := by
  have hP : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨singleJumpFiltration, expMeasure 1, hP, singleJumpN, singleJumpΛ,
    stronglyAdapted_singleJumpN, stronglyAdapted_singleJumpΛ, martingale_singleJump, ?_, ?_⟩
  · intro h0
    have hmean : ∫ ω, singleJumpN 1 ω ∂(expMeasure 1) = 0 := by
      rw [integral_congr_ae h0, Pi.zero_def, integral_zero]
    have hpos : 0 < ∫ ω, singleJumpN 1 ω ∂(expMeasure 1) := by
      have hrew : singleJumpN 1 = (Iic (1 : ℝ)).indicator (1 : ℝ → ℝ) := by
        ext ω
        simp only [singleJumpN, NNReal.coe_one, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
        rfl
      rw [hrew, integral_indicator_one measurableSet_Iic, ← compl_Ioi,
        measureReal_compl measurableSet_Ioi, probReal_univ,
        TauCeti.Probability.measureReal_Ioi_expMeasure one_pos 1, ite_eq_left zero_le_one, one_mul]
      have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    linarith
  · intro a
    let σ : ℕ → ℝ → WithTop ℝ≥0 := fun n _ ↦ (n : ℝ≥0)
    have hσ : IsLocalizingSequence singleJumpFiltration σ (expMeasure 1) :=
      { isStoppingTime := fun n ↦ isStoppingTime_const singleJumpFiltration (n : ℝ≥0)
        tendsto_top := ae_of_all _ fun _ ↦
          (WithTop.tendsto_nhds_top_iff _).mpr fun b ↦
            eventually_atTop.mpr ⟨Nat.ceil (b : ℝ) + 1, fun n hn ↦ by
              exact WithTop.coe_lt_coe.mpr <| NNReal.coe_lt_coe.mp (show (b : ℝ) < (n : ℝ) by
                have h1 : (b : ℝ) ≤ Nat.ceil (b : ℝ) := Nat.le_ceil _
                have h2 : (Nat.ceil (b : ℝ) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith)⟩
        mono := ae_of_all _ fun _ i j hij ↦
          WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hij) }
    have hN_path : ∀ᵐ ω ∂(expMeasure 1), Monotone (singleJumpN · ω) ∧
        (∀ u, ∃ k : ℕ, singleJumpN u ω = k) ∧
        (∀ T : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧
          ∀ u v : ℝ≥0, u ≤ v → v ≤ T → v - u ≤ δ → singleJumpN v ω - singleJumpN u ω ≤ 1) := by
      refine ae_of_all _ fun ω ↦ ⟨?_, ?_, ?_⟩
      · intro u v huv
        simp only [singleJumpN]
        split_ifs with hu hv hv
        · exact le_rfl
        · exact absurd (hu.trans (NNReal.coe_le_coe.mpr huv)) hv
        · exact zero_le_one
        · exact le_rfl
      · intro u
        by_cases h : ω ≤ (u : ℝ)
        · exact ⟨1, by simp [singleJumpN, h]⟩
        · exact ⟨0, by simp [singleJumpN, h]⟩
      · intro _
        refine ⟨1, zero_lt_one, fun u v _ _ _ ↦ ?_⟩
        simp only [singleJumpN]
        split_ifs <;> norm_num
    have hΛ_path : ∀ᵐ ω ∂(expMeasure 1), Monotone (singleJumpΛ · ω) ∧
        Continuous (singleJumpΛ · ω) := by
      refine ae_of_all _ fun ω ↦ ⟨fun u v huv ↦ min_le_min_right _ (NNReal.coe_le_coe.mpr huv), ?_⟩
      exact NNReal.continuous_coe.min continuous_const
    have hstop_eq_const (f : ℝ≥0 → ℝ → ℝ) (n : ℕ) :
        stoppedProcess f (σ n) = fun t ω ↦ f (min t (n : ℝ≥0)) ω := by
      ext t ω
      exact stoppedProcess_eq_of_eq_coe f (r := (n : ℝ≥0)) rfl t
    have hN_stop_adap (n : ℕ) :
        StronglyAdapted singleJumpFiltration (stoppedProcess singleJumpN (σ n)) := by
      rw [hstop_eq_const]
      exact fun t ↦ (stronglyAdapted_singleJumpN (min t (n : ℝ≥0))).mono
        (singleJumpFiltration.mono (min_le_left t (n : ℝ≥0)))
    have hΛ_stop_adap (n : ℕ) :
        StronglyAdapted singleJumpFiltration (stoppedProcess singleJumpΛ (σ n)) := by
      rw [hstop_eq_const]
      exact fun t ↦ (stronglyAdapted_singleJumpΛ (min t (n : ℝ≥0))).mono
        (singleJumpFiltration.mono (min_le_left t (n : ℝ≥0)))
    have hstop_bd (n : ℕ) : ∃ K : ℝ, ∀ᵐ ω ∂(expMeasure 1), ∀ u : ℝ≥0,
        0 ≤ stoppedProcess singleJumpN (σ n) u ω ∧ stoppedProcess singleJumpN (σ n) u ω ≤ K ∧
        0 ≤ stoppedProcess singleJumpΛ (σ n) u ω ∧ stoppedProcess singleJumpΛ (σ n) u ω ≤ K := by
      refine ⟨(n : ℝ) + 1, ae_of_all _ fun ω u ↦ ?_⟩
      rw [hstop_eq_const, hstop_eq_const]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [singleJumpN]; split_ifs <;> norm_num
      · simp only [singleJumpN]; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) n]
      · exact le_min (NNReal.coe_nonneg _) (le_max_right _ _)
      · calc min ((min u (n : ℝ≥0) : ℝ≥0) : ℝ) (max ω 0)
            ≤ ((min u (n : ℝ≥0) : ℝ≥0) : ℝ) := min_le_left _ _
          _ ≤ (n : ℝ) := by exact_mod_cast min_le_right u (n : ℝ≥0)
          _ ≤ (n : ℝ) + 1 := by linarith
    have hstop_mart (n : ℕ) :
        Martingale (stoppedProcess (fun t ω ↦ singleJumpN t ω - singleJumpΛ t ω) (σ n))
          singleJumpFiltration (expMeasure 1) := by
      rw [hstop_eq_const]
      simpa only [min_comm] using martingale_singleJump.const_min (n : ℝ≥0)
    have h0_int : Integrable (doleansCountingExp a singleJumpN singleJumpΛ 0) (expMeasure 1) := by
      have h0_ae : doleansCountingExp a singleJumpN singleJumpΛ 0 =ᵐ[expMeasure 1] fun _ ↦ 1 := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with ω hω
        apply doleansCountingExp_zero
        · simp [singleJumpN, not_le.mpr hω]
        · simp [singleJumpΛ, hω.le]
      exact (integrable_const (1 : ℝ)).congr h0_ae.symm
    exact supermartingale_doleansCountingExp stronglyAdapted_singleJumpN stronglyAdapted_singleJumpΛ
      hN_path hΛ_path hσ hN_stop_adap hΛ_stop_adap hstop_bd hstop_mart a h0_int

/-- Negative `[Nontrivial]` sharpness witness for the unit-jump hypothesis: doubling the single
exponential jump (`N' = 2 * N`, `Λ' = 2 * Λ`) preserves adaptedness, continuous compensator,
and the martingale property of `N' - Λ'`, yet `doleansCountingExp a N' Λ'` is NOT a
supermartingale for any `a > 0` because a size-2 jump satisfies `e^{-2a} > 1 - 2(1 - e^{-a})`
with strictly increasing expectation. -/
theorem exists_not_supermartingale_doleansCountingExp_doubleJump :
    ∃ (ℱ : Filtration ℝ≥0 Real.measurableSpace) (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (N Λ : ℝ≥0 → ℝ → ℝ),
      StronglyAdapted ℱ N ∧ StronglyAdapted ℱ Λ ∧
      Martingale (fun t ω ↦ N t ω - Λ t ω) ℱ P ∧
      ∀ a : ℝ, 0 < a → ¬ Supermartingale (doleansCountingExp a N Λ) ℱ P := by
  have hP : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let N2 : ℝ≥0 → ℝ → ℝ := fun t ω ↦ 2 * singleJumpN t ω
  let Λ2 : ℝ≥0 → ℝ → ℝ := fun t ω ↦ 2 * singleJumpΛ t ω
  refine ⟨singleJumpFiltration, expMeasure 1, hP, N2, Λ2,
    fun t ↦ stronglyMeasurable_const.mul (stronglyAdapted_singleJumpN t),
    fun t ↦ stronglyMeasurable_const.mul (stronglyAdapted_singleJumpΛ t), ?_, ?_⟩
  · have hsmul : (fun t ω ↦ N2 t ω - Λ2 t ω) =
        (2 : ℝ) • (fun t ω ↦ singleJumpN t ω - singleJumpΛ t ω) := by
      ext t ω; simp [N2, Λ2, mul_sub]
    rw [hsmul]
    exact martingale_singleJump.smul 2
  · intro a ha hsup
    have hle : ∫ ω, doleansCountingExp a N2 Λ2 1 ω ∂(expMeasure 1) ≤
        ∫ ω, doleansCountingExp a N2 Λ2 0 ω ∂(expMeasure 1) := by
      have hset := hsup.setIntegral_le (zero_le (a := (1 : ℝ≥0)))
        (@MeasurableSet.univ ℝ (singleJumpFiltration 0))
      simpa [Measure.restrict_univ] using hset
    have hE0 : ∫ ω, doleansCountingExp a N2 Λ2 0 ω ∂(expMeasure 1) = 1 := by
      have h0_ae : doleansCountingExp a N2 Λ2 0 =ᵐ[expMeasure 1] fun _ ↦ 1 := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with ω hω
        apply doleansCountingExp_zero
        · simp [N2, singleJumpN, not_le.mpr hω]
        · simp [Λ2, singleJumpΛ, hω.le]
      rw [integral_congr_ae h0_ae, integral_const, probReal_univ, one_smul]
    let c : ℝ := 1 - Real.exp (-a)
    have hc_pos : 0 < c := by
      dsimp only [c]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)]
    have hE1 : ∫ ω, doleansCountingExp a N2 Λ2 1 ω ∂(expMeasure 1) =
        1 + c ^ 2 * ∫ x in (0 : ℝ)..1, Real.exp ((2 * c - 1) * x) := by
      rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
      have hsplit_set : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
        ext x
        simp only [mem_Ioi, mem_union, mem_Ioc]
        constructor
        · intro hx
          rcases le_or_gt x 1 with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · linarith
      have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
      have hInt_Ioi : IntegrableOn (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) •
          doleansCountingExp a N2 Λ2 1 x) (Ioi (0 : ℝ)) :=
        (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos _).mp
          (hsup.integrable 1)
      rw [hsplit_set, setIntegral_union hdisj measurableSet_Ioi
        (hInt_Ioi.mono_set Ioc_subset_Ioi_self)
        (hInt_Ioi.mono_set (Ioi_subset_Ioi zero_le_one))]
      have hpart1 : ∫ x in Ioc (0 : ℝ) 1,
          (1 * Real.exp (-(1 * x))) • doleansCountingExp a N2 Λ2 1 x =
          Real.exp (-2 * a) * ∫ x in (0 : ℝ)..1, Real.exp ((2 * c - 1) * x) := by
        rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
        rw [Set.uIoc_of_le zero_le_one] at hx
        have hN_val : singleJumpN 1 x = 1 := by simp [singleJumpN, hx.2]
        have hΛ_val : singleJumpΛ 1 x = x := by
          simp [singleJumpΛ, max_eq_left hx.1.le, min_eq_right hx.2]
        simp only [smul_eq_mul, one_mul, doleansCountingExp_apply, N2, Λ2, hN_val, hΛ_val,
          ← Real.exp_add]
        congr 1
        dsimp only [c]
        ring
      have hpart2 : ∫ x in Ioi (1 : ℝ),
          (1 * Real.exp (-(1 * x))) • doleansCountingExp a N2 Λ2 1 x =
          Real.exp (2 * c - 1) := by
        have hcongr : ∫ x in Ioi (1 : ℝ),
            (1 * Real.exp (-(1 * x))) • doleansCountingExp a N2 Λ2 1 x =
            ∫ x in Ioi (1 : ℝ), Real.exp (2 * c) * Real.exp (-x) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          have hx1 : 1 < x := Set.mem_Ioi.mp hx
          have hx0 : 0 ≤ x := by linarith
          have hN_val : singleJumpN 1 x = 0 := by simp [singleJumpN, not_le.mpr hx1]
          have hΛ_val : singleJumpΛ 1 x = 1 := by
            simp [singleJumpΛ, max_eq_left hx0, min_eq_left hx1.le]
          simp only [smul_eq_mul, one_mul, doleansCountingExp_apply, N2, Λ2, hN_val, hΛ_val,
            mul_zero, zero_add, mul_one]
          dsimp only [c]
          ring_nf
        rw [hcongr, integral_const_mul, integral_exp_neg_Ioi, ← Real.exp_add, sub_eq_add_neg]
      have hftc : Real.exp (2 * c - 1) - 1 =
          (2 * c - 1) * ∫ x in (0 : ℝ)..1, Real.exp ((2 * c - 1) * x) := by
        let G : ℝ → ℝ := fun x ↦ Real.exp ((2 * c - 1) * x)
        have hG : ∀ x ∈ uIcc (0 : ℝ) 1,
            HasDerivAt G ((2 * c - 1) * Real.exp ((2 * c - 1) * x)) x := by
          intro x _
          have h := ((hasDerivAt_id x).const_mul (2 * c - 1)).exp
          simpa [G, mul_comm] using h
        have hcont : ContinuousOn (fun x : ℝ ↦ (2 * c - 1) * Real.exp ((2 * c - 1) * x))
            (uIcc (0 : ℝ) 1) := by fun_prop
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hcont.intervalIntegrable
        rw [intervalIntegral.integral_const_mul] at hi
        have hG1 : G 1 = Real.exp (2 * c - 1) := by simp [G]
        have hG0 : G 0 = 1 := by simp [G]
        rw [hG1, hG0] at hi
        exact hi.symm
      rw [hpart1, hpart2]
      have hcoeff : Real.exp (-2 * a) + (2 * c - 1) = c ^ 2 := by
        dsimp only [c]
        have hsq : Real.exp (-2 * a) = Real.exp (-a) * Real.exp (-a) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsq]
        ring
      set I := ∫ x in (0 : ℝ)..1, Real.exp ((2 * c - 1) * x)
      calc Real.exp (-2 * a) * I + Real.exp (2 * c - 1)
          = Real.exp (-2 * a) * I + (1 + (2 * c - 1) * I) := by linarith
        _ = 1 + (Real.exp (-2 * a) + (2 * c - 1)) * I := by ring
        _ = 1 + c ^ 2 * I := by rw [hcoeff]
    have hint_pos : 0 < ∫ x in (0 : ℝ)..1, Real.exp ((2 * c - 1) * x) := by
      refine intervalIntegral.integral_pos zero_lt_one
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp ((2 * c - 1) * x)).continuousOn
        (fun x _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩
    have hgt : 1 < ∫ ω, doleansCountingExp a N2 Λ2 1 ω ∂(expMeasure 1) := by
      rw [hE1]
      linarith [mul_pos (sq_pos_of_pos hc_pos) hint_pos]
    linarith

end Witnesses

end ProbabilityTheory

