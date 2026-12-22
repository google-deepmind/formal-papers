module

public import PaperLib.Probability.GenericChaining.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Talagrand's Two-Distance Bernstein Generic Chaining Theorem

This module formalizes Talagrand's two-distance Bernstein generic chaining inequality for
stochastic processes satisfying mixed sub-Gaussian / sub-exponential increment bounds, together
with its integrability, expectation, and finite Gaussian process upper bound corollaries.

## Main declarations

- `ProbabilityTheory.HasBernsteinIncrements`, `ProbabilityTheory.hasBernsteinIncrements_def`,
  `ProbabilityTheory.HasBernsteinIncrements.ae_eq_of_dist_eq_zero`:
  two-distance mixed Bernstein increment condition and zero-distance a.e. equality.
- `ProbabilityTheory.hasBernsteinIncrements_of_min_tail`,
  `ProbabilityTheory.hasBernsteinIncrements_of_subGamma_tail`,
  `ProbabilityTheory.hasBernsteinIncrements_of_subGaussian_tail`,
  `ProbabilityTheory.hasBernsteinIncrements_of_hasSubgaussianMGF`:
  bridges from `min (u^2 / d₂^2) (u / d₁)` tails, sub-gamma tails, sub-Gaussian tails, and
  Mathlib's `HasSubgaussianMGF`.
- `ProbabilityTheory.bernstein_chaining_tail_lt`,
  `ProbabilityTheory.bernstein_chaining_tail_sq_lt`,
  `ProbabilityTheory.bernstein_chaining_tail_le`,
  `ProbabilityTheory.bernstein_chaining_tail_one_le_lt`,
  `ProbabilityTheory.bernstein_chaining_tail_one_le`:
  Talagrand's two-distance Bernstein chaining tail inequalities for finite index sets `T`.
- `ProbabilityTheory.bernstein_chaining_integrable_sup_abs_sub`,
  `ProbabilityTheory.bernstein_chaining_integrable_sup_abs_sub_base`,
  `ProbabilityTheory.bernstein_chaining_integral_sup_abs_sub_le`,
  `ProbabilityTheory.bernstein_chaining_integral_sup_abs_sub_base_le`:
  integrability and expectation upper bounds for `sup_{s, t ∈ T} |X s - X t|` and
  `sup_{t ∈ T} |X t - X t₀|` in terms of `γ_1(T, d₁) + γ_2(T, d₂)`.
- `ProbabilityTheory.gaussian_process_integrable_sup`,
  `ProbabilityTheory.gaussian_process_integral_sup_le`:
  finite Gaussian process upper bound `E[sup_{t ∈ T} ⟨g, t⟩] ≤ C · γ_2(T, ‖· - ·‖₂)`.
- `ProbabilityTheory.exists_hasBernsteinIncrements_two_point`,
  `ProbabilityTheory.exists_not_hasBernsteinIncrements_two_point`:
  nontrivial 2-point non-vacuity and non-tautology witnesses.
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section BernsteinIncrements

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- A real-valued stochastic process `(X t)_{t ∈ T}` has *two-distance Bernstein increments* with
respect to distances `d₁, d₂ : α → α → ℝ` under a measure `μ` if for all `s, t ∈ T`, `u > 0`, and
`r ≥ 0` with `r * d₁ s t ≤ u` and `r * d₂ s t ^ 2 ≤ u ^ 2`, the increment tail satisfies
`μ.real {ω | u ≤ |X s ω - X t ω|} ≤ 2 * Real.exp (-r)`. -/
def HasBernsteinIncrements (μ : Measure Ω) (T : Set α) (d₁ d₂ : α → α → ℝ)
    (X : α → Ω → ℝ) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, ∀ r ≥ 0,
    r * d₁ s t ≤ u → r * d₂ s t ^ 2 ≤ u ^ 2 →
      μ.real {ω | u ≤ |X s ω - X t ω|} ≤ 2 * Real.exp (-r)

theorem hasBernsteinIncrements_def {μ : Measure Ω} {T : Set α} {d₁ d₂ : α → α → ℝ}
    {X : α → Ω → ℝ} :
    HasBernsteinIncrements μ T d₁ d₂ X ↔
      ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, ∀ r ≥ 0,
        r * d₁ s t ≤ u → r * d₂ s t ^ 2 ≤ u ^ 2 →
          μ.real {ω | u ≤ |X s ω - X t ω|} ≤ 2 * Real.exp (-r) := by
  rfl

/-- If both distances vanish between `s, t ∈ T`, then a Bernstein-increment process satisfies
`X s =ᵐ[μ] X t` under any finite measure `μ`. -/
theorem HasBernsteinIncrements.ae_eq_of_dist_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Set α} {d₁ d₂ : α → α → ℝ} {X : α → Ω → ℝ}
    (hX : HasBernsteinIncrements μ T d₁ d₂ X) {s t : α} (hs : s ∈ T) (ht : t ∈ T)
    (h1 : d₁ s t = 0) (h2 : d₂ s t = 0) :
    X s =ᵐ[μ] X t := by
  have hzero : ∀ u > (0 : ℝ), μ {ω | u ≤ |X s ω - X t ω|} = 0 := by
    intro u hu
    have hreal : μ.real {ω | u ≤ |X s ω - X t ω|} = 0 := by
      apply le_antisymm _ measureReal_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let r : ℝ := max 0 (Real.log (2 / ε))
      have hr : 2 * Real.exp (-r) ≤ ε := by
        have hle : Real.log (2 / ε) ≤ r := le_max_right _ _
        have h1' : Real.exp (-r) ≤ Real.exp (-Real.log (2 / ε)) :=
          Real.exp_le_exp.mpr (neg_le_neg hle)
        have h2' : Real.exp (-Real.log (2 / ε)) = ε / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        linarith
      exact (hX s hs t ht u hu r (le_max_left _ _) (by simp [h1, hu.le])
        (by simp [h2, sq_nonneg u])).trans hr
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal
  have hsub : {ω | X s ω ≠ X t ω} ⊆ ⋃ n : ℕ, {ω | ((n + 1 : ℕ) : ℝ)⁻¹ ≤ |X s ω - X t ω|} := by
    intro ω hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hω))
    exact Set.mem_iUnion.mpr ⟨n, by simpa [one_div] using hn.le⟩
  exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null fun _ ↦ hzero _ (by positivity)))

/-- Bridge from the classical `min (u^2 / d₂^2) (u / d₁)` tail bound (with explicit guards when
either distance vanishes) to `HasBernsteinIncrements`. -/
theorem hasBernsteinIncrements_of_min_tail {μ : Measure Ω} {T : Set α} {d₁ d₂ : α → α → ℝ}
    {X : α → Ω → ℝ}
    (h1_nn : ∀ s ∈ T, ∀ t ∈ T, 0 ≤ d₁ s t) (h2_nn : ∀ s ∈ T, ∀ t ∈ T, 0 ≤ d₂ s t)
    (h00 : ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, d₁ s t = 0 → d₂ s t = 0 →
      μ.real {ω | u ≤ |X s ω - X t ω|} = 0)
    (h0p : ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, d₁ s t = 0 → 0 < d₂ s t →
      μ.real {ω | u ≤ |X s ω - X t ω|} ≤ 2 * Real.exp (-(u ^ 2 / d₂ s t ^ 2)))
    (hp0 : ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, 0 < d₁ s t → d₂ s t = 0 →
      μ.real {ω | u ≤ |X s ω - X t ω|} ≤ 2 * Real.exp (-(u / d₁ s t)))
    (hpp : ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, 0 < d₁ s t → 0 < d₂ s t →
      μ.real {ω | u ≤ |X s ω - X t ω|} ≤
        2 * Real.exp (-min (u ^ 2 / d₂ s t ^ 2) (u / d₁ s t))) :
    HasBernsteinIncrements μ T d₁ d₂ X := by
  intro s hs t ht u hu r _ hr1 hr2
  rcases eq_or_lt_of_le (h1_nn s hs t ht) with h1z | h1p
  · rcases eq_or_lt_of_le (h2_nn s hs t ht) with h2z | h2p
    · rw [h00 s hs t ht u hu h1z.symm h2z.symm]; positivity
    · refine (h0p s hs t ht u hu h1z.symm h2p).trans ?_
      gcongr; exact (le_div_iff₀ (sq_pos_of_pos h2p)).mpr hr2
  · rcases eq_or_lt_of_le (h2_nn s hs t ht) with h2z | h2p
    · refine (hp0 s hs t ht u hu h1p h2z.symm).trans ?_
      gcongr; exact (le_div_iff₀ h1p).mpr hr1
    · refine (hpp s hs t ht u hu h1p h2p).trans ?_
      gcongr
      exact le_min ((le_div_iff₀ (sq_pos_of_pos h2p)).mpr hr2) ((le_div_iff₀ h1p).mpr hr1)

/-- Bridge from a sub-gamma / Bernstein tail `2 * exp (-u^2 / (v(s, t) + c(s, t) * u))` to
`HasBernsteinIncrements` with `d₁ = 2 * c` and `d₂ = √(2 * v)`. -/
theorem hasBernsteinIncrements_of_subGamma_tail {μ : Measure Ω} {T : Set α} {v c : α → α → ℝ}
    {X : α → Ω → ℝ}
    (hv_nn : ∀ s ∈ T, ∀ t ∈ T, 0 ≤ v s t) (hc_nn : ∀ s ∈ T, ∀ t ∈ T, 0 ≤ c s t)
    (h00 : ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, v s t = 0 → c s t = 0 →
      μ.real {ω | u ≤ |X s ω - X t ω|} = 0)
    (hpos : ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, 0 < v s t + c s t * u →
      μ.real {ω | u ≤ |X s ω - X t ω|} ≤ 2 * Real.exp (-(u ^ 2 / (v s t + c s t * u)))) :
    HasBernsteinIncrements μ T (fun s t ↦ 2 * c s t) (fun s t ↦ Real.sqrt (2 * v s t)) X := by
  intro s hs t ht u hu r _ hr1 hr2
  have hv0 := hv_nn s hs t ht
  have hc0 := hc_nn s hs t ht
  by_cases hden : v s t + c s t * u = 0
  · rw [h00 s hs t ht u hu (by nlinarith) (by nlinarith)]; positivity
  · have hden_pos : 0 < v s t + c s t * u := lt_of_le_of_ne (by positivity) (Ne.symm hden)
    refine (hpos s hs t ht u hu hden_pos).trans ?_
    gcongr
    rw [Real.sq_sqrt (by positivity)] at hr2
    exact (le_div_iff₀ hden_pos).mpr (by nlinarith)

/-- Bridge from a purely sub-Gaussian tail bound to `HasBernsteinIncrements` with `d₁ = 0`. -/
theorem hasBernsteinIncrements_of_subGaussian_tail {μ : Measure Ω} {T : Set α} {d₂ : α → α → ℝ}
    {X : α → Ω → ℝ} (h2_nn : ∀ s ∈ T, ∀ t ∈ T, 0 ≤ d₂ s t)
    (h0 : ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, d₂ s t = 0 → μ.real {ω | u ≤ |X s ω - X t ω|} = 0)
    (hpos : ∀ s ∈ T, ∀ t ∈ T, ∀ u > 0, 0 < d₂ s t →
      μ.real {ω | u ≤ |X s ω - X t ω|} ≤ 2 * Real.exp (-(u ^ 2 / d₂ s t ^ 2))) :
    HasBernsteinIncrements μ T (fun _ _ ↦ 0) d₂ X :=
  hasBernsteinIncrements_of_min_tail (fun _ _ _ _ ↦ le_rfl) h2_nn
    (fun s hs t ht u hu _ h2 ↦ h0 s hs t ht u hu h2)
    (fun s hs t ht u hu _ h2 ↦ hpos s hs t ht u hu h2)
    (fun _ _ _ _ _ _ h1 _ ↦ absurd h1 (lt_irrefl 0))
    (fun _ _ _ _ _ _ h1 _ ↦ absurd h1 (lt_irrefl 0))

/-- Bridge from Mathlib's `HasSubgaussianMGF` on increments `X s - X t` with variance proxy
`d₂(s, t)^2 / 2` to `HasBernsteinIncrements` with `d₁ = 0`. -/
theorem hasBernsteinIncrements_of_hasSubgaussianMGF {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Set α} {d₂ : α → α → ℝ} {X : α → Ω → ℝ}
    (h2_nn : ∀ s ∈ T, ∀ t ∈ T, 0 ≤ d₂ s t)
    (hsg : ∀ s ∈ T, ∀ t ∈ T,
      HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) ⟨d₂ s t ^ 2 / 2, by positivity⟩ μ) :
    HasBernsteinIncrements μ T (fun _ _ ↦ 0) d₂ X := by
  refine hasBernsteinIncrements_of_subGaussian_tail h2_nn (fun s hs t ht u hu h2 ↦ ?_)
    (fun s hs t ht u hu h2 ↦ ?_)
  · have hst := hsg s hs t ht
    have hc : (⟨d₂ s t ^ 2 / 2, by positivity⟩ : ℝ≥0) = 0 := by ext; simp [h2]
    rw [hc] at hst
    have hae := hst.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hnull : μ {ω | u ≤ |X s ω - X t ω|} = 0 := by
      refine measure_mono_null (t := {ω | X s ω - X t ω ≠ 0}) (fun ω hω h0 ↦ ?_) (ae_iff.mp hae)
      have hω' : u ≤ |X s ω - X t ω| := hω
      rw [h0, abs_zero] at hω'; linarith
    simp [measureReal_def, hnull]
  · have hpos_tail := (hsg s hs t ht).measure_ge_le hu.le
    have hneg_tail := (hsg s hs t ht).neg.measure_ge_le hu.le
    have hsub : {ω | u ≤ |X s ω - X t ω|} ⊆
        {ω | u ≤ X s ω - X t ω} ∪ {ω | u ≤ (-fun ω' ↦ X s ω' - X t ω') ω} := by
      intro ω (hω : u ≤ |X s ω - X t ω|)
      rcases le_or_gt 0 (X s ω - X t ω) with h | h
      · exact Or.inl (by rwa [abs_of_nonneg h] at hω)
      · exact Or.inr (by simpa [abs_of_neg h] using hω)
    have hexp : -u ^ 2 / (2 * ((⟨d₂ s t ^ 2 / 2, by positivity⟩ : ℝ≥0) : ℝ)) =
        -(u ^ 2 / d₂ s t ^ 2) := by
      change -u ^ 2 / (2 * (d₂ s t ^ 2 / 2)) = -(u ^ 2 / d₂ s t ^ 2)
      field_simp [h2.ne']
    calc μ.real {ω | u ≤ |X s ω - X t ω|}
        ≤ μ.real {ω | u ≤ X s ω - X t ω} +
            μ.real {ω | u ≤ (-fun ω' ↦ X s ω' - X t ω') ω} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ Real.exp (-u ^ 2 / (2 * ((⟨d₂ s t ^ 2 / 2, by positivity⟩ : ℝ≥0) : ℝ))) +
            Real.exp (-u ^ 2 / (2 * ((⟨d₂ s t ^ 2 / 2, by positivity⟩ : ℝ≥0) : ℝ))) :=
          add_le_add hpos_tail hneg_tail
      _ = 2 * Real.exp (-(u ^ 2 / d₂ s t ^ 2)) := by rw [hexp, two_mul]

end BernsteinIncrements

section ChainingHelpers

private lemma measurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω]
    {T : Finset α} (hT : T.Nonempty) {f : α → Ω → ℝ}
    (hf : ∀ t ∈ T, Measurable (f t)) :
    Measurable (fun ω ↦ T.sup' hT (fun t ↦ f t ω)) := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have hfun : (fun ω ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has) (fun t ↦ f t ω)) =
        fun ω ↦ max (f a ω) (s.sup' hs (fun t ↦ f t ω)) := by
      ext ω; exact Finset.sup'_cons hs (fun t ↦ f t ω)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun t ht ↦ hf t (Finset.mem_cons_of_mem ht))

private lemma pseudometric_nonneg {α : Type*} {T : Set α} {d : α → α → ℝ}
    (hdiag : ∀ x ∈ T, d x x = 0) (hsymm : ∀ x ∈ T, ∀ y ∈ T, d x y = d y x)
    (htri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d x z ≤ d x y + d y z)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) : 0 ≤ d x y := by
  have h1 := htri x hx y hy x hx
  rw [hdiag x hx, hsymm y hy x hx] at h1
  linarith

private lemma four_mul_le_two_pow_add_two (n : ℕ) : 4 * (n + 1) ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ, mul_two]
    omega

private lemma chaining_union_bound_sum (N : ℕ) (u : ℝ) :
    ∑ n ∈ Finset.range N, (2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 2)) *
        Real.exp (-(u + (2 : ℝ) ^ (n + 2))) ≤ 2 * Real.exp (-u) := by
  have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hterm : ∀ n : ℕ,
      (2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 2)) * Real.exp (-(u + (2 : ℝ) ^ (n + 2))) ≤
        2 * Real.exp (-u) * (Real.exp (-1)) ^ (n + 1) := fun n ↦ by
    have hpow_exp : (2 : ℝ) ^ (2 ^ (n + 2)) = Real.exp ((2 ^ (n + 2) : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (n + 2))), Real.log_pow]
      push_cast; rfl
    have hexp_mul : (2 : ℝ) ^ (2 ^ (n + 2)) * Real.exp (-(u + (2 : ℝ) ^ (n + 2))) =
        Real.exp (-u) * Real.exp (-((1 - Real.log 2) * (2 : ℝ) ^ (n + 2))) := by
      rw [hpow_exp, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h4 : (4 * (n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      exact_mod_cast four_mul_le_two_pow_add_two n
    have hexp_le : Real.exp (-((1 - Real.log 2) * (2 : ℝ) ^ (n + 2))) ≤
        (Real.exp (-1)) ^ (n + 1) := by
      rw [← exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      nlinarith
    rw [mul_assoc, hexp_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hge0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  calc ∑ n ∈ Finset.range N, (2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 2)) *
          Real.exp (-(u + (2 : ℝ) ^ (n + 2)))
      ≤ ∑ n ∈ Finset.range N, 2 * Real.exp (-u) * (Real.exp (-1)) ^ (n + 1) :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = 2 * Real.exp (-u) * Real.exp (-1) * ∑ n ∈ Finset.range N, (Real.exp (-1)) ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ']; ring
    _ ≤ 2 * Real.exp (-u) * Real.exp (-1) * (1 - Real.exp (-1))⁻¹ := by
        gcongr
        exact ((summable_geometric_of_lt_one hge0 hlt1).sum_le_tsum (Finset.range N)
          fun _ _ ↦ pow_nonneg hge0 _).trans_eq (tsum_geometric_of_lt_one hge0 hlt1)
    _ ≤ 2 * Real.exp (-u) := by
        have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hfrac : Real.exp (-1) * (1 - Real.exp (-1))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by linarith), Real.exp_neg]
          have hle : (Real.exp 1)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he2.le
          linarith
        nlinarith [Real.exp_pos (-u)]

private lemma biInf_ofReal_eq_finset_inf' {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (f : α → ℝ) :
    (⨅ s ∈ S, ENNReal.ofReal (f s)) = ENNReal.ofReal (S.inf' hS f) := by
  apply le_antisymm
  · obtain ⟨s, hs, hsmin⟩ := S.exists_mem_eq_inf' hS f
    rw [hsmin]; exact iInf₂_le s hs
  · exact le_iInf₂ fun s hs ↦ ENNReal.ofReal_le_ofReal (Finset.inf'_le f hs)

private lemma partial_sum_le_of_ennreal_tsum_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {M : ℝ} (hM : 0 ≤ M) (hsum : ∑' n : ℕ, ENNReal.ofReal (a n) ≤ ENNReal.ofReal M)
    (N : ℕ) : ∑ n ∈ Finset.range N, a n ≤ M := by
  have h1 : ENNReal.ofReal (∑ n ∈ Finset.range N, a n) ≤ ENNReal.ofReal M := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ ha n]
    exact (sum_le_tsum (f := fun n ↦ ENNReal.ofReal (a n)) (Finset.range N)).trans hsum
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1

private lemma sqrt_add_four_mul_pow_le (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    Real.sqrt (u + (2 : ℝ) ^ (n + 2)) ≤ Real.sqrt u + 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  set w : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2)
  have hw_sq : w ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp [Real.rpow_natCast]
  have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num; ring
  have hsq : (Real.sqrt u + 2 * w) ^ 2 = u + 4 * w ^ 2 + 4 * Real.sqrt u * w := by
    rw [add_sq, Real.sq_sqrt hu]; ring
  rw [hsq, hw_sq, hpow]; linarith [show 0 ≤ 4 * Real.sqrt u * w by positivity]

private lemma weighted_telescoping_le (N : ℕ) {c θ c' : ℝ} {a : ℕ → ℝ}
    (hc : 0 ≤ c) (hθ : 1 ≤ θ) (hc' : 2 + 2 * θ ≤ c') (ha : ∀ k, 0 ≤ a k) :
    ∑ n ∈ Finset.range N, (c + (2 * θ) * θ ^ n) * (a (n + 1) + a n) ≤
      (c + 2 * θ) * a 0 + ∑ m ∈ Finset.range N, c' * (c + θ ^ (m + 1)) * a (m + 1) := by
  have hshift :
      (∑ n ∈ Finset.range N, (c + (2 * θ) * θ ^ n) * a n) ≤
        (c + 2 * θ) * a 0 + ∑ m ∈ Finset.range N, (c + (2 * θ) * θ ^ (m + 1)) * a (m + 1) := by
    have h0 : ∑ n ∈ Finset.range (N + 1), (c + (2 * θ) * θ ^ n) * a n =
        (c + 2 * θ) * a 0 + ∑ m ∈ Finset.range N, (c + (2 * θ) * θ ^ (m + 1)) * a (m + 1) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    rw [← h0, Finset.sum_range_succ]
    have hnn : 0 ≤ (c + (2 * θ) * θ ^ N) * a N :=
      mul_nonneg (add_nonneg hc (mul_nonneg (by linarith) (pow_nonneg (by linarith) N))) (ha N)
    linarith
  calc ∑ n ∈ Finset.range N, (c + (2 * θ) * θ ^ n) * (a (n + 1) + a n)
      = (∑ m ∈ Finset.range N, (c + (2 * θ) * θ ^ m) * a (m + 1)) +
          ∑ n ∈ Finset.range N, (c + (2 * θ) * θ ^ n) * a n := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ (∑ m ∈ Finset.range N, (c + (2 * θ) * θ ^ m) * a (m + 1)) +
          ((c + 2 * θ) * a 0 +
            ∑ m ∈ Finset.range N, (c + (2 * θ) * θ ^ (m + 1)) * a (m + 1)) := by gcongr
    _ = (c + 2 * θ) * a 0 + ∑ m ∈ Finset.range N,
          ((c + (2 * θ) * θ ^ m) + (c + (2 * θ) * θ ^ (m + 1))) * a (m + 1) := by
        rw [← add_assoc, add_comm (∑ m ∈ Finset.range N, _), add_assoc, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (c + 2 * θ) * a 0 + ∑ m ∈ Finset.range N, c' * (c + θ ^ (m + 1)) * a (m + 1) := by
        refine add_le_add le_rfl
          (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (ha (m + 1)))
        have hpow_pos : 0 < θ ^ m := pow_pos (by linarith) m
        have h1 : θ ^ m ≤ θ * θ ^ m := le_mul_of_one_le_left hpow_pos.le hθ
        rw [pow_succ']
        exact (by nlinarith : (c + (2 * θ) * θ ^ m) + (c + (2 * θ) * (θ * θ ^ m)) ≤
          (2 + 2 * θ) * (c + θ * θ ^ m)).trans (mul_le_mul_of_nonneg_right hc' (by nlinarith))

private noncomputable def chainingPsi {α : Type*} (u : ℝ) (d₁ d₂ : α → α → ℝ)
    (k : ℕ) (a b x : α) : ℝ :=
  6 * (u + (2 : ℝ) ^ (k + 1)) * d₁ x a + 6 * (Real.sqrt u + (Real.sqrt 2) ^ (k + 1)) * d₂ x b

private noncomputable def chainingThresh {α : Type*} (u : ℝ) (d₁ d₂ : α → α → ℝ)
    (n : ℕ) (x y : α) : ℝ :=
  (u + (2 : ℝ) ^ (n + 2)) * d₁ x y + Real.sqrt (u + (2 : ℝ) ^ (n + 2)) * d₂ x y

private lemma nearest_partial_sum_le {α : Type*} {T : Finset α} {d : α → α → ℝ}
    {S : ℕ → Finset α} (hS : IsAdmissibleSeq (T : Set α) S) {e M : ℝ} (hM : 0 ≤ M)
    {t : α} {p : ℕ → α} (hp_nn : ∀ m, 0 ≤ d t (p m))
    (hp_min : ∀ m, ∀ s ∈ S m, d t (p m) ≤ d t s)
    (hsum : ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / e)) *
        (⨅ s ∈ S n, ENNReal.ofReal (d t s)) ≤ ENNReal.ofReal M) (N : ℕ) :
    ∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / e) * d t (p m) ≤ M := by
  refine partial_sum_le_of_ennreal_tsum_le (fun m ↦ mul_nonneg (by positivity) (hp_nn m)) hM ?_ N
  refine (tsum_le_tsum fun m ↦ ?_).trans hsum
  rw [ENNReal.ofReal_mul (by positivity), biInf_ofReal_eq_finset_inf' (hS.nonempty m)]
  exact mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (Finset.le_inf' (hS.nonempty m) _ (hp_min m))) _

private lemma chaining_terminal_zero {α : Type*} {T : Finset α} {d₁ d₂ : α → α → ℝ}
    (hd₁_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₁ x y) (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₂ x y) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    {p q ch : ℕ → α → α} (hpT : ∀ k t, p k t ∈ T) (hqT : ∀ k t, q k t ∈ T)
    (hchT : ∀ k, ∀ t ∈ T, ch k t ∈ T) {M₁ M₂ u : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hu : 0 ≤ u)
    (hp_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * d₁ t (p m t) ≤ M₁)
    (hq_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t) ≤ M₂)
    (hch_min : ∀ m, ∀ t ∈ T,
      chainingPsi u d₁ d₂ m (p m t) (q m t) (ch (m + 1) t) ≤
        chainingPsi u d₁ d₂ m (p m t) (q m t) t) :
    ∃ N : ℕ, ∀ t ∈ T, d₁ t (ch N t) = 0 ∧ d₂ t (ch N t) = 0 := by
  classical
  let posDists : Finset ℝ :=
    ((T ×ˢ T).image (fun xy ↦ d₁ xy.1 xy.2) ∪ (T ×ˢ T).image (fun xy ↦ d₂ xy.1 xy.2)).filter
      (fun x ↦ 0 < x)
  let δ : ℝ := if hne : posDists.Nonempty then posDists.min' hne else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · exact (Finset.mem_filter.mp (Finset.min'_mem posDists hne)).2
    · norm_num
  have hgap : ∀ {v : ℝ}, 0 ≤ v → (0 < v → v ∈ posDists) → v < δ → v = 0 := by
    intro v hnn hmem hlt; by_contra hne0
    have hmem' := hmem (lt_of_le_of_ne hnn (Ne.symm hne0))
    have hmin : δ ≤ v := by
      simp only [δ, show posDists.Nonempty from ⟨v, hmem'⟩, ↓reduceDIte]
      exact Finset.min'_le _ _ hmem'
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M₁ + M₂) / δ + 1)
  refine ⟨2 * N₀ + 1, fun t ht ↦ ?_⟩
  set m : ℕ := 2 * N₀
  have hm_ge : (M₁ + M₂) / δ < (2 : ℝ) ^ ((m : ℝ) / 2) := by
    have h1 : (2 : ℝ) ^ ((m : ℝ) / 2) = (2 : ℝ) ^ N₀ := by
      rw [show ((m : ℝ) / 2) = (N₀ : ℝ) by dsimp only [m]; push_cast; ring, Real.rpow_natCast]
    have h2 : (N₀ : ℝ) < (2 : ℝ) ^ N₀ := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hm_ge1 : (M₁ + M₂) / δ < (2 : ℝ) ^ m := by
    refine hm_ge.trans_le ?_
    rw [← Real.rpow_natCast (2 : ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hp_lt : d₁ t (p m t) < δ := by
    have h1 : (2 : ℝ) ^ m * d₁ t (p m t) ≤ M₁ :=
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (by positivity) (hd₁_nn t ht _ (hpT k t)))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (hp_sum t ht (m + 1))
    have := (div_lt_iff₀ hδ_pos).mp hm_ge1
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
  have hq_lt : d₂ t (q m t) < δ := by
    have h1 : (2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t) ≤ M₂ :=
      (Finset.single_le_sum (f := fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * d₂ t (q k t))
        (fun k _ ↦ mul_nonneg (by positivity) (hd₂_nn t ht _ (hqT k t)))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (hq_sum t ht (m + 1))
    have := (div_lt_iff₀ hδ_pos).mp hm_ge
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((m : ℝ) / 2)]
  have hp0 : d₁ t (p m t) = 0 := hgap (hd₁_nn t ht _ (hpT m t))
    (fun hpos ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(t, p m t), Finset.mem_product.mpr ⟨ht, hpT m t⟩, rfl⟩), hpos⟩) hp_lt
  have hq0 : d₂ t (q m t) = 0 := hgap (hd₂_nn t ht _ (hqT m t))
    (fun hpos ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(t, q m t), Finset.mem_product.mpr ⟨ht, hqT m t⟩, rfl⟩), hpos⟩) hq_lt
  have hmin_psi : chainingPsi u d₁ d₂ m (p m t) (q m t) (ch (m + 1) t) ≤ 0 := by
    simpa [chainingPsi, hp0, hq0] using hch_min m t ht
  have hrep_T : ch (m + 1) t ∈ T := hchT (m + 1) t ht
  have hrep_d1_nn := hd₁_nn _ hrep_T _ (hpT m t)
  have hrep_d2_nn := hd₂_nn _ hrep_T _ (hqT m t)
  have hc1_pos : 0 < 6 * (u + (2 : ℝ) ^ (m + 1)) := by positivity
  have hc2_pos : 0 < 6 * (Real.sqrt u + (Real.sqrt 2) ^ (m + 1)) := by positivity
  have hrep_d1 : d₁ (ch (m + 1) t) (p m t) = 0 := by
    dsimp only [chainingPsi] at hmin_psi; nlinarith
  have hrep_d2 : d₂ (ch (m + 1) t) (q m t) = 0 := by
    dsimp only [chainingPsi] at hmin_psi; nlinarith
  refine ⟨le_antisymm ?_ (hd₁_nn t ht _ hrep_T), le_antisymm ?_ (hd₂_nn t ht _ hrep_T)⟩
  · calc d₁ t (ch (m + 1) t)
        ≤ d₁ t (p m t) + d₁ (p m t) (ch (m + 1) t) := hd₁_tri t ht _ (hpT m t) _ hrep_T
      _ = 0 := by rw [hd₁_symm _ (hpT m t) _ hrep_T, hp0, hrep_d1, add_zero]
  · calc d₂ t (ch (m + 1) t)
        ≤ d₂ t (q m t) + d₂ (q m t) (ch (m + 1) t) := hd₂_tri t ht _ (hqT m t) _ hrep_T
      _ = 0 := by rw [hd₂_symm _ (hqT m t) _ hrep_T, hq0, hrep_d2, add_zero]

private lemma chaining_pairs_card_le {α : Type*} [DecidableEq α] {T : Finset α}
    {S₁ S₂ : ℕ → Finset α} (hS₁ : ∀ m, (S₁ m).card ≤ 2 ^ (2 ^ m))
    (hS₂ : ∀ m, (S₂ m).card ≤ 2 ^ (2 ^ m)) {p q : ℕ → α → α} (ch : ℕ → α → α)
    (hp : ∀ k t, p k t ∈ S₁ k) (hq : ∀ k t, q k t ∈ S₂ k) {t₀ : α}
    (hch0 : ∀ t ∈ T, ch 0 t = t₀)
    (hch_rep : ∀ m, ∃ f : α × α → α, ∀ t ∈ T, ch (m + 1) t = f (p m t, q m t)) (n : ℕ) :
    (T.image (fun t ↦ (ch (n + 1) t, ch n t))).card ≤ 2 ^ (2 ^ (n + 2)) := by
  have himg_card : ∀ k : ℕ, (T.image (ch k)).card ≤ 2 ^ (2 ^ k) := fun k ↦ by
    cases k with
    | zero =>
      have hsub : T.image (ch 0) ⊆ {t₀} := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx; simp [hch0 t ht]
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ m =>
      obtain ⟨f, hf⟩ := hch_rep m
      have hsub : T.image (ch (m + 1)) ⊆ (S₁ m ×ˢ S₂ m).image f := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr
          ⟨(p m t, q m t), Finset.mem_product.mpr ⟨hp m t, hq m t⟩, (hf t ht).symm⟩
      calc (T.image (ch (m + 1))).card
          ≤ (S₁ m ×ˢ S₂ m).card := (Finset.card_le_card hsub).trans Finset.card_image_le
        _ = (S₁ m).card * (S₂ m).card := Finset.card_product _ _
        _ ≤ 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := Nat.mul_le_mul (hS₁ m) (hS₂ m)
        _ = 2 ^ (2 ^ (m + 1)) := by rw [← pow_add, ← two_mul, ← pow_succ']
  have hsub : T.image (fun t ↦ (ch (n + 1) t, ch n t)) ⊆
      T.image (ch (n + 1)) ×ˢ T.image (ch n) := by
    intro xy hxy; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxy
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ ht⟩
  calc (T.image (fun t ↦ (ch (n + 1) t, ch n t))).card
      ≤ (T.image (ch (n + 1)) ×ˢ T.image (ch n)).card := Finset.card_le_card hsub
    _ = (T.image (ch (n + 1))).card * (T.image (ch n)).card := Finset.card_product _ _
    _ ≤ 2 ^ (2 ^ (n + 1)) * 2 ^ (2 ^ n) := Nat.mul_le_mul (himg_card (n + 1)) (himg_card n)
    _ = 2 ^ (2 ^ (n + 1) + 2 ^ n) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 ^ (n + 2)) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        have hle2n : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, mul_two]; omega

private lemma chaining_thresh_sum_le {α : Type*} {T : Finset α} {d₁ d₂ : α → α → ℝ}
    (hd₁_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₁ x y) (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₂ x y) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    {p q ch : ℕ → α → α} (hpT : ∀ k t, p k t ∈ T) (hqT : ∀ k t, q k t ∈ T)
    (hchT : ∀ k, ∀ t ∈ T, ch k t ∈ T) {t₀ t₂ : α} (ht₀ : t₀ ∈ T) (ht₂ : t₂ ∈ T)
    (hch0 : ∀ t ∈ T, ch 0 t = t₀) (hp0 : ∀ x, p 0 x = t₀) (hq0 : ∀ x, q 0 x = t₂)
    {M₁ M₂ u : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hu : 0 ≤ u)
    (hp_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * d₁ t (p m t) ≤ M₁)
    (hq_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t) ≤ M₂)
    (hch_min : ∀ m, ∀ t ∈ T,
      chainingPsi u d₁ d₂ m (p m t) (q m t) (ch (m + 1) t) ≤
        chainingPsi u d₁ d₂ m (p m t) (q m t) t)
    (N : ℕ) {t : α} (ht : t ∈ T) :
    ∑ n ∈ Finset.range N, chainingThresh u d₁ d₂ n (ch (n + 1) t) (ch n t) ≤
      32 * (u + 1) * M₁ + 32 * (Real.sqrt u + 1) * M₂ := by
  have hsqrt2_pow : ∀ k : ℕ, (Real.sqrt 2) ^ k = (2 : ℝ) ^ ((k : ℝ) / 2) := fun k ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hsqrt2_bounds : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 :=
    ⟨by simp, by rw [Real.sqrt_le_left (by norm_num)]; norm_num⟩
  have hstep : ∀ n : ℕ, chainingThresh u d₁ d₂ n (ch (n + 1) t) (ch n t) ≤
      (u + (2 * 2) * (2 : ℝ) ^ n) * (d₁ t (ch (n + 1) t) + d₁ t (ch n t)) +
      (Real.sqrt u + (2 * Real.sqrt 2) * (Real.sqrt 2) ^ n) *
        (d₂ t (ch (n + 1) t) + d₂ t (ch n t)) := fun n ↦ by
    have hrate : u + (2 : ℝ) ^ (n + 2) = u + (2 * 2) * (2 : ℝ) ^ n := by
      rw [pow_add]; norm_num; ring
    have hsqrt : Real.sqrt (u + (2 : ℝ) ^ (n + 2)) ≤
        Real.sqrt u + (2 * Real.sqrt 2) * (Real.sqrt 2) ^ n := by
      refine (sqrt_add_four_mul_pow_le u hu n).trans ?_
      rw [← hsqrt2_pow n]; nlinarith [hsqrt2_bounds.1, pow_nonneg (Real.sqrt_nonneg 2) n]
    have hd1 : d₁ (ch (n + 1) t) (ch n t) ≤ d₁ t (ch (n + 1) t) + d₁ t (ch n t) := by
      simpa [hd₁_symm _ (hchT (n + 1) t ht) t ht] using
        hd₁_tri _ (hchT (n + 1) t ht) t ht _ (hchT n t ht)
    have hd2 : d₂ (ch (n + 1) t) (ch n t) ≤ d₂ t (ch (n + 1) t) + d₂ t (ch n t) := by
      simpa [hd₂_symm _ (hchT (n + 1) t ht) t ht] using
        hd₂_tri _ (hchT (n + 1) t ht) t ht _ (hchT n t ht)
    dsimp only [chainingThresh]
    refine add_le_add (by rw [hrate]; exact mul_le_mul_of_nonneg_left hd1 (by positivity))
      (mul_le_mul hsqrt hd2 (hd₂_nn _ (hchT (n + 1) t ht) _ (hchT n t ht)) (by positivity))
  have hsplit₁ := weighted_telescoping_le N (c := u) (θ := 2) (c' := 6)
    (a := fun k ↦ d₁ t (ch k t)) hu (by norm_num) (by norm_num)
    fun k ↦ hd₁_nn t ht _ (hchT k t ht)
  have hsplit₂ := weighted_telescoping_le N (c := Real.sqrt u) (θ := Real.sqrt 2) (c' := 6)
    (a := fun k ↦ d₂ t (ch k t)) (Real.sqrt_nonneg u) hsqrt2_bounds.1
    (by linarith [hsqrt2_bounds.2]) fun k ↦ hd₂_nn t ht _ (hchT k t ht)
  have hcell_bound : ∀ m : ℕ,
      6 * (u + (2 : ℝ) ^ (m + 1)) * d₁ t (ch (m + 1) t) +
      6 * (Real.sqrt u + (Real.sqrt 2) ^ (m + 1)) * d₂ t (ch (m + 1) t) ≤
        12 * (u + 2) * ((2 : ℝ) ^ m * d₁ t (p m t)) +
        12 * (Real.sqrt u + 2) * ((2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t)) := fun m ↦ by
    have hmin_psi := hch_min m t ht
    have htri1 : d₁ t (ch (m + 1) t) ≤ d₁ t (p m t) + d₁ (ch (m + 1) t) (p m t) := by
      simpa [hd₁_symm _ (hpT m t) _ (hchT (m + 1) t ht)] using
        hd₁_tri t ht _ (hpT m t) _ (hchT (m + 1) t ht)
    have htri2 : d₂ t (ch (m + 1) t) ≤ d₂ t (q m t) + d₂ (ch (m + 1) t) (q m t) := by
      simpa [hd₂_symm _ (hqT m t) _ (hchT (m + 1) t ht)] using
        hd₂_tri t ht _ (hqT m t) _ (hchT (m + 1) t ht)
    have h1 : 6 * (u + (2 : ℝ) ^ (m + 1)) * d₁ t (ch (m + 1) t) +
        6 * (Real.sqrt u + (Real.sqrt 2) ^ (m + 1)) * d₂ t (ch (m + 1) t) ≤
        2 * chainingPsi u d₁ d₂ m (p m t) (q m t) t := by
      dsimp only [chainingPsi] at hmin_psi ⊢
      have ha := mul_le_mul_of_nonneg_left htri1 (by positivity : 0 ≤ 6 * (u + (2 : ℝ) ^ (m + 1)))
      have hb := mul_le_mul_of_nonneg_left htri2
        (by positivity : 0 ≤ 6 * (Real.sqrt u + (Real.sqrt 2) ^ (m + 1)))
      linarith
    have hcoef1 : u + (2 : ℝ) ^ (m + 1) ≤ (u + 2) * (2 : ℝ) ^ m := by
      rw [pow_succ']; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
    have hcoef2 : Real.sqrt u + (Real.sqrt 2) ^ (m + 1) ≤
        (Real.sqrt u + 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [pow_succ', hsqrt2_pow m]
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith [Real.sqrt_nonneg u, hsqrt2_bounds.2,
        Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((m : ℝ) / 2)]
    have hd1p_nn := hd₁_nn t ht _ (hpT m t)
    have hd2q_nn := hd₂_nn t ht _ (hqT m t)
    calc _ ≤ 2 * chainingPsi u d₁ d₂ m (p m t) (q m t) t := h1
      _ = 12 * (u + (2 : ℝ) ^ (m + 1)) * d₁ t (p m t) +
          12 * (Real.sqrt u + (Real.sqrt 2) ^ (m + 1)) * d₂ t (q m t) := by
          dsimp only [chainingPsi]; ring
      _ ≤ 12 * ((u + 2) * (2 : ℝ) ^ m) * d₁ t (p m t) +
          12 * ((Real.sqrt u + 2) * (2 : ℝ) ^ ((m : ℝ) / 2)) * d₂ t (q m t) := by gcongr
      _ = 12 * (u + 2) * ((2 : ℝ) ^ m * d₁ t (p m t)) +
          12 * (Real.sqrt u + 2) * ((2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t)) := by ring
  have hd1_0 : d₁ t t₀ ≤ M₁ := by simpa [hp0 t] using hp_sum t ht 1
  have hd2_0 : d₂ t t₀ ≤ 2 * M₂ := by
    have h2t : d₂ t t₂ ≤ M₂ := by simpa [hq0 t] using hq_sum t ht 1
    have h2t0 : d₂ t₀ t₂ ≤ M₂ := by simpa [hq0 t₀] using hq_sum t₀ ht₀ 1
    calc d₂ t t₀ ≤ d₂ t t₂ + d₂ t₂ t₀ := hd₂_tri t ht t₂ ht₂ t₀ ht₀
      _ = d₂ t t₂ + d₂ t₀ t₂ := by rw [hd₂_symm t₂ ht₂ t₀ ht₀]
      _ ≤ 2 * M₂ := by linarith
  have hd2_0_term : (Real.sqrt u + 2 * Real.sqrt 2) * d₂ t (ch 0 t) ≤
      (Real.sqrt u + 4) * (2 * M₂) :=
    mul_le_mul (by linarith [hsqrt2_bounds.2]) (by simpa [hch0 t ht] using hd2_0)
      (hd₂_nn t ht _ (hchT 0 t ht)) (by positivity)
  calc ∑ n ∈ Finset.range N, chainingThresh u d₁ d₂ n (ch (n + 1) t) (ch n t)
      ≤ (∑ n ∈ Finset.range N,
          (u + (2 * 2) * (2 : ℝ) ^ n) * (d₁ t (ch (n + 1) t) + d₁ t (ch n t))) +
        (∑ n ∈ Finset.range N, (Real.sqrt u + (2 * Real.sqrt 2) * (Real.sqrt 2) ^ n) *
          (d₂ t (ch (n + 1) t) + d₂ t (ch n t))) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun n _ ↦ hstep n
    _ ≤ ((u + 2 * 2) * d₁ t (ch 0 t) +
          ∑ m ∈ Finset.range N, 6 * (u + (2 : ℝ) ^ (m + 1)) * d₁ t (ch (m + 1) t)) +
        ((Real.sqrt u + 2 * Real.sqrt 2) * d₂ t (ch 0 t) +
          ∑ m ∈ Finset.range N,
            6 * (Real.sqrt u + (Real.sqrt 2) ^ (m + 1)) * d₂ t (ch (m + 1) t)) :=
        add_le_add hsplit₁ hsplit₂
    _ = (u + 4) * d₁ t (ch 0 t) + (Real.sqrt u + 2 * Real.sqrt 2) * d₂ t (ch 0 t) +
        ∑ m ∈ Finset.range N,
          (6 * (u + (2 : ℝ) ^ (m + 1)) * d₁ t (ch (m + 1) t) +
            6 * (Real.sqrt u + (Real.sqrt 2) ^ (m + 1)) * d₂ t (ch (m + 1) t)) := by
        rw [Finset.sum_add_distrib]; ring
    _ ≤ (u + 4) * M₁ + (Real.sqrt u + 4) * (2 * M₂) +
        ∑ m ∈ Finset.range N,
          (12 * (u + 2) * ((2 : ℝ) ^ m * d₁ t (p m t)) +
            12 * (Real.sqrt u + 2) * ((2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t))) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (by simpa [hch0 t ht] using hd1_0) (by positivity)) hd2_0_term)
          (Finset.sum_le_sum fun m _ ↦ hcell_bound m)
    _ = (u + 4) * M₁ + 2 * (Real.sqrt u + 4) * M₂ +
        12 * (u + 2) * (∑ m ∈ Finset.range N, (2 : ℝ) ^ m * d₁ t (p m t)) +
        12 * (Real.sqrt u + 2) *
          (∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ (u + 4) * M₁ + 2 * (Real.sqrt u + 4) * M₂ +
        12 * (u + 2) * M₁ + 12 * (Real.sqrt u + 2) * M₂ := by
        gcongr; exacts [hp_sum t ht N, hq_sum t ht N]
    _ ≤ 32 * (u + 1) * M₁ + 32 * (Real.sqrt u + 1) * M₂ := by nlinarith [Real.sqrt_nonneg u]

private lemma bernstein_chaining_union_bound {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Finset α} (hT : T.Nonempty)
    {d₁ d₂ : α → α → ℝ} {X : α → Ω → ℝ}
    (hd₁_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₁ x y) (hd₂_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₂ x y)
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X) {t₀ : α} {ch : ℕ → α → α}
    (hchT : ∀ k, ∀ t ∈ T, ch k t ∈ T) (hch0 : ∀ t ∈ T, ch 0 t = t₀)
    {N : ℕ} (hchN_zero : ∀ t ∈ T, d₁ t (ch N t) = 0 ∧ d₂ t (ch N t) = 0)
    (hpairs_card : ∀ n, (T.image (fun t ↦ (ch (n + 1) t, ch n t))).card ≤ 2 ^ (2 ^ (n + 2)))
    {M₁ M₂ u : ℝ} (hu : 0 ≤ u)
    (hsum_thresh : ∀ t ∈ T,
      ∑ n ∈ Finset.range N, chainingThresh u d₁ d₂ n (ch (n + 1) t) (ch n t) ≤
        32 * (u + 1) * M₁ + 32 * (Real.sqrt u + 1) * M₂) :
    μ.real {ω | 64 * (u + 1) * M₁ + 64 * (Real.sqrt u + 1) * M₂ <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤
      2 * Real.exp (-u) := by
  let rate : ℕ → ℝ := fun n ↦ u + (2 : ℝ) ^ (n + 2)
  let pairs : ℕ → Finset (α × α) := fun n ↦ T.image (fun t ↦ (ch (n + 1) t, ch n t))
  let badPair : ℕ → α × α → Set Ω :=
    fun n xy ↦ {ω | chainingThresh u d₁ d₂ n xy.1 xy.2 < |X xy.1 ω - X xy.2 ω|}
  let badEnd : Set Ω := ⋃ t ∈ T, {ω | X t ω ≠ X (ch N t) ω}
  let badUnion : Set Ω := badEnd ∪ ⋃ n ∈ Finset.range N, ⋃ xy ∈ pairs n, badPair n xy
  have hbad_sub :
      {ω | 64 * (u + 1) * M₁ + 64 * (Real.sqrt u + 1) * M₂ <
          T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ⊆ badUnion := by
    intro ω hω; by_contra hnot
    have hnotEnd : ω ∉ badEnd := fun h ↦ hnot (Or.inl h)
    have hnotStep : ∀ n ∈ Finset.range N, ∀ xy ∈ pairs n, ω ∉ badPair n xy := fun n hn xy hxy h ↦
      hnot (Or.inr (Set.mem_biUnion hn (Set.mem_biUnion hxy h)))
    have hbase : ∀ t ∈ T, |X t ω - X t₀ ω| ≤ 32 * (u + 1) * M₁ + 32 * (Real.sqrt u + 1) * M₂ := by
      intro t ht
      have heqN : X t ω = X (ch N t) ω := by
        by_contra hne; exact hnotEnd (Set.mem_biUnion ht hne)
      have htel : X (ch N t) ω - X t₀ ω =
          ∑ n ∈ Finset.range N, (X (ch (n + 1) t) ω - X (ch n t) ω) := by
        simpa [hch0 t ht] using (Finset.sum_range_sub (fun k ↦ X (ch k t) ω) N).symm
      calc |X t ω - X t₀ ω|
          = |∑ n ∈ Finset.range N, (X (ch (n + 1) t) ω - X (ch n t) ω)| := by rw [heqN, htel]
        _ ≤ ∑ n ∈ Finset.range N, |X (ch (n + 1) t) ω - X (ch n t) ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range N, chainingThresh u d₁ d₂ n (ch (n + 1) t) (ch n t) :=
            Finset.sum_le_sum fun n hn ↦
              le_of_not_gt (hnotStep n hn _ (Finset.mem_image_of_mem _ ht))
        _ ≤ 32 * (u + 1) * M₁ + 32 * (Real.sqrt u + 1) * M₂ := hsum_thresh t ht
    have hsup_le : T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|)) ≤
        64 * (u + 1) * M₁ + 64 * (Real.sqrt u + 1) * M₂ := by
      refine Finset.sup'_le hT _ fun s hs ↦ Finset.sup'_le hT _ fun t ht ↦ ?_
      have htri : |X s ω - X t ω| ≤ |X s ω - X t₀ ω| + |X t ω - X t₀ ω| := by
        calc |X s ω - X t ω| = |(X s ω - X t₀ ω) - (X t ω - X t₀ ω)| := by ring_nf
          _ ≤ |X s ω - X t₀ ω| + |X t ω - X t₀ ω| := abs_sub _ _
      linarith [hbase s hs, hbase t ht]
    exact not_lt_of_ge hsup_le hω
  have hbadEnd_zero : μ.real badEnd = 0 := by
    have hnull : μ badEnd = 0 := (measure_biUnion_null_iff T.countable_toSet).mpr fun t ht ↦ by
      obtain ⟨h1, h2⟩ := hchN_zero t ht
      exact ae_iff.mp (hX.ae_eq_of_dist_eq_zero ht (hchT N t ht) h1 h2)
    simp [measureReal_def, hnull]
  have hbadPair_le : ∀ n, ∀ xy ∈ pairs n, μ.real (badPair n xy) ≤ 2 * Real.exp (-rate n) := by
    intro n xy hxy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxy
    have hxT : ch (n + 1) t ∈ T := hchT (n + 1) t ht
    have hyT : ch n t ∈ T := hchT n t ht
    have hr_pos : 0 < rate n := by dsimp only [rate]; positivity
    have hd1_nn' := hd₁_nn _ hxT _ hyT
    have hd2_nn' := hd₂_nn _ hxT _ hyT
    by_cases hτ0 : chainingThresh u d₁ d₂ n (ch (n + 1) t) (ch n t) = 0
    · have h1z : d₁ (ch (n + 1) t) (ch n t) = 0 := by
        dsimp only [chainingThresh] at hτ0
        nlinarith [mul_nonneg (Real.sqrt_nonneg (rate n)) hd2_nn']
      have h2z : d₂ (ch (n + 1) t) (ch n t) = 0 := by
        dsimp only [chainingThresh] at hτ0; nlinarith [Real.sqrt_pos.mpr hr_pos]
      have hnull : μ (badPair n (ch (n + 1) t, ch n t)) = 0 := by
        refine measure_mono_null (t := {ω | X (ch (n + 1) t) ω ≠ X (ch n t) ω}) ?_
          (ae_iff.mp (hX.ae_eq_of_dist_eq_zero hxT hyT h1z h2z))
        intro ω (hω : chainingThresh u d₁ d₂ n _ _ < |X _ ω - X _ ω|)
        rw [hτ0] at hω; exact sub_ne_zero.mp (abs_pos.mp hω)
      simp only [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
    · have hτ_pos : 0 < chainingThresh u d₁ d₂ n (ch (n + 1) t) (ch n t) :=
        lt_of_le_of_ne (by dsimp only [chainingThresh]; positivity) (Ne.symm hτ0)
      have hsub_ev : badPair n (ch (n + 1) t, ch n t) ⊆
          {ω | chainingThresh u d₁ d₂ n (ch (n + 1) t) (ch n t) ≤
            |X (ch (n + 1) t) ω - X (ch n t) ω|} := fun _ (hω : _ < _) ↦ hω.le
      refine (measureReal_mono hsub_ev).trans (hX _ hxT _ hyT _ hτ_pos (rate n) hr_pos.le ?_ ?_)
      · dsimp only [chainingThresh, rate]
        linarith [mul_nonneg (Real.sqrt_nonneg (u + (2 : ℝ) ^ (n + 2))) hd2_nn']
      · have hsq : rate n * d₂ (ch (n + 1) t) (ch n t) ^ 2 =
            (Real.sqrt (rate n) * d₂ (ch (n + 1) t) (ch n t)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr_pos.le]
        rw [hsq]
        exact pow_le_pow_left₀ (by positivity)
          (by dsimp only [chainingThresh, rate]; linarith [mul_nonneg hr_pos.le hd1_nn']) 2
  calc μ.real {ω | 64 * (u + 1) * M₁ + 64 * (Real.sqrt u + 1) * M₂ <
          T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))}
      ≤ μ.real badUnion := measureReal_mono hbad_sub
    _ ≤ μ.real badEnd + μ.real (⋃ n ∈ Finset.range N, ⋃ xy ∈ pairs n, badPair n xy) :=
        measureReal_union_le _ _
    _ = μ.real (⋃ n ∈ Finset.range N, ⋃ xy ∈ pairs n, badPair n xy) := by
        rw [hbadEnd_zero, zero_add]
    _ ≤ ∑ n ∈ Finset.range N, μ.real (⋃ xy ∈ pairs n, badPair n xy) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.range N, ∑ xy ∈ pairs n, μ.real (badPair n xy) :=
        Finset.sum_le_sum fun n _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.range N, ∑ _xy ∈ pairs n, (2 * Real.exp (-rate n)) :=
        Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun xy hxy ↦ hbadPair_le n xy hxy
    _ = ∑ n ∈ Finset.range N, ((pairs n).card : ℝ) * (2 * Real.exp (-rate n)) :=
        Finset.sum_congr rfl fun n _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range N, (2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 2)) *
          Real.exp (-(u + (2 : ℝ) ^ (n + 2))) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hc : ((pairs n).card : ℝ) ≤ (2 : ℝ) ^ (2 ^ (n + 2)) := by exact_mod_cast hpairs_card n
        dsimp only [rate]; nlinarith [Real.exp_pos (-(u + (2 : ℝ) ^ (n + 2)))]
    _ ≤ 2 * Real.exp (-u) := chaining_union_bound_sum N u

private lemma bernstein_chaining_core {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Finset α} (hT : T.Nonempty) {d₁ d₂ : α → α → ℝ} {X : α → Ω → ℝ}
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X)
    {S₁ S₂ : ℕ → Finset α}
    (hS₁ : IsAdmissibleSeq (T : Set α) S₁) (hS₂ : IsAdmissibleSeq (T : Set α) S₂)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hsum₁ : ∀ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 1)) *
        (⨅ s ∈ S₁ n, ENNReal.ofReal (d₁ t s)) ≤ ENNReal.ofReal M₁)
    (hsum₂ : ∀ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (⨅ s ∈ S₂ n, ENNReal.ofReal (d₂ t s)) ≤ ENNReal.ofReal M₂)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | 64 * (u + 1) * M₁ + 64 * (Real.sqrt u + 1) * M₂ <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤
      2 * Real.exp (-u) := by
  classical
  have hd₁_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₁ x y :=
    fun x hx y hy ↦ pseudometric_nonneg hd₁_diag hd₁_symm hd₁_tri hx hy
  have hd₂_nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d₂ x y :=
    fun x hx y hy ↦ pseudometric_nonneg hd₂_diag hd₂_symm hd₂_tri hx hy
  obtain ⟨t₀, ht₀_eq⟩ := Finset.card_eq_one.mp hS₁.card_zero
  have ht₀ : t₀ ∈ T := hS₁.subset 0 (by simp [ht₀_eq])
  obtain ⟨t₂, ht₂_eq⟩ := Finset.card_eq_one.mp hS₂.card_zero
  have ht₂ : t₂ ∈ T := hS₂.subset 0 (by simp [ht₂_eq])
  have hex_p : ∀ (k : ℕ) (t : α), ∃ a ∈ S₁ k, ∀ s ∈ S₁ k, d₁ t a ≤ d₁ t s :=
    fun k t ↦ (S₁ k).exists_min_image (fun s ↦ d₁ t s) (hS₁.nonempty k)
  have hex_q : ∀ (k : ℕ) (t : α), ∃ b ∈ S₂ k, ∀ s ∈ S₂ k, d₂ t b ≤ d₂ t s :=
    fun k t ↦ (S₂ k).exists_min_image (fun s ↦ d₂ t s) (hS₂.nonempty k)
  let p : ℕ → α → α := fun k t ↦ (hex_p k t).choose
  let q : ℕ → α → α := fun k t ↦ (hex_q k t).choose
  have hp_mem : ∀ k t, p k t ∈ S₁ k := fun k t ↦ (hex_p k t).choose_spec.1
  have hp_min : ∀ k t, ∀ s ∈ S₁ k, d₁ t (p k t) ≤ d₁ t s := fun k t ↦ (hex_p k t).choose_spec.2
  have hq_mem : ∀ k t, q k t ∈ S₂ k := fun k t ↦ (hex_q k t).choose_spec.1
  have hq_min : ∀ k t, ∀ s ∈ S₂ k, d₂ t (q k t) ≤ d₂ t s := fun k t ↦ (hex_q k t).choose_spec.2
  have hpT : ∀ k t, p k t ∈ T := fun k t ↦ hS₁.subset k (hp_mem k t)
  have hqT : ∀ k t, q k t ∈ T := fun k t ↦ hS₂.subset k (hq_mem k t)
  have hp_sum : ∀ t ∈ T, ∀ N, ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * d₁ t (p m t) ≤ M₁ :=
    fun t ht N ↦ by
      simpa only [div_one, Real.rpow_natCast] using nearest_partial_sum_le hS₁ hM₁
        (fun m ↦ hd₁_nn t ht _ (hpT m t)) (fun m ↦ hp_min m t) (hsum₁ t ht) N
  have hq_sum : ∀ t ∈ T, ∀ N,
      ∑ m ∈ Finset.range N, (2 : ℝ) ^ ((m : ℝ) / 2) * d₂ t (q m t) ≤ M₂ := fun t ht N ↦
    nearest_partial_sum_le hS₂ hM₂
      (fun m ↦ hd₂_nn t ht _ (hqT m t)) (fun m ↦ hq_min m t) (hsum₂ t ht) N
  let cell : ℕ → α → α → Finset α := fun k a b ↦ T.filter (fun x ↦ p k x = a ∧ q k x = b)
  let rep : ℕ → α → α → α := fun k a b ↦
    if hne : (cell k a b).Nonempty then
      ((cell k a b).exists_min_image (chainingPsi u d₁ d₂ k a b) hne).choose
    else t₀
  let ch : ℕ → α → α := fun k t ↦ match k with | 0 => t₀ | m + 1 => rep m (p m t) (q m t)
  have hchT : ∀ k, ∀ t ∈ T, ch k t ∈ T := fun k t ht ↦ by
    cases k with
    | zero => exact ht₀
    | succ m =>
      have htcell : t ∈ cell m (p m t) (q m t) := by simp [cell, ht]
      have hne : (cell m (p m t) (q m t)).Nonempty := ⟨t, htcell⟩
      simp only [ch, rep, hne, ↓reduceDIte]
      exact (Finset.mem_filter.mp
        (((cell m (p m t) (q m t)).exists_min_image _ hne).choose_spec.1)).1
  have hch_min : ∀ m, ∀ t ∈ T,
      chainingPsi u d₁ d₂ m (p m t) (q m t) (ch (m + 1) t) ≤
        chainingPsi u d₁ d₂ m (p m t) (q m t) t := fun m t ht ↦ by
    have htcell : t ∈ cell m (p m t) (q m t) := by simp [cell, ht]
    have hne : (cell m (p m t) (q m t)).Nonempty := ⟨t, htcell⟩
    simp only [ch, rep, hne, ↓reduceDIte]
    exact ((cell m (p m t) (q m t)).exists_min_image _ hne).choose_spec.2 t htcell
  obtain ⟨N, hchN_zero⟩ := chaining_terminal_zero hd₁_nn hd₁_symm hd₁_tri hd₂_nn hd₂_symm hd₂_tri
    hpT hqT hchT hM₁ hM₂ hu hp_sum hq_sum hch_min
  have hpairs_card := chaining_pairs_card_le (T := T) hS₁.card_le hS₂.card_le ch hp_mem hq_mem
    (fun _ _ ↦ rfl) (fun m ↦ ⟨fun ab ↦ rep m ab.1 ab.2, fun _ _ ↦ rfl⟩)
  have hsum_thresh : ∀ t ∈ T,
      ∑ n ∈ Finset.range N, chainingThresh u d₁ d₂ n (ch (n + 1) t) (ch n t) ≤
        32 * (u + 1) * M₁ + 32 * (Real.sqrt u + 1) * M₂ := fun t ht ↦
    chaining_thresh_sum_le hd₁_nn hd₁_symm hd₁_tri hd₂_nn hd₂_symm hd₂_tri hpT hqT hchT ht₀ ht₂
      (fun _ _ ↦ rfl) (fun x ↦ by simpa [ht₀_eq] using hp_mem 0 x)
      (fun x ↦ by simpa [ht₂_eq] using hq_mem 0 x) hM₁ hM₂ hu hp_sum hq_sum hch_min N ht
  exact bernstein_chaining_union_bound hT hd₁_nn hd₂_nn hX hchT (fun _ _ ↦ rfl)
    hchN_zero hpairs_card hu hsum_thresh

private lemma lintegral_ofReal_two_mul_exp_tail {L : ℝ} (hL : 0 < L) :
    ∫⁻ t in Set.Ioi (2 * L), ENNReal.ofReal (2 * Real.exp (-(t / L - 2))) =
      ENNReal.ofReal (2 * L) := by
  let g : ℝ → ℝ := fun t ↦ -2 * L * Real.exp (-(t / L - 2))
  let g' : ℝ → ℝ := fun t ↦ 2 * Real.exp (-(t / L - 2))
  have hderiv : ∀ t ∈ Set.Ici (2 * L), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x / L - 2) (1 / L) t :=
      ((hasDerivAt_id' t).div_const L).sub_const 2
    have h2 : HasDerivAt g (-2 * L * (Real.exp (-(t / L - 2)) * -(1 / L))) t :=
      (HasDerivAt.neg h1).exp.const_mul (-2 * L)
    refine h2.congr_deriv ?_
    dsimp only [g']
    field_simp [hL.ne']
  have hnonneg : ∀ t ∈ Set.Ioi (2 * L), 0 ≤ g' t := fun _ _ ↦ by dsimp only [g']; positivity
  have htend : Tendsto g atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -(t / L - 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_id.atTop_div_const hL).atTop_add tendsto_const_nhds)
    simpa [g] using (Real.tendsto_exp_atBot.comp harg).const_mul (-2 * L)
  have hint : IntegrableOn g' (Set.Ioi (2 * L)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have heval : ∫ t in Set.Ioi (2 * L), g' t = 2 * L := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    dsimp only [g]
    have : 2 * L / L - 2 = 0 := by field_simp [hL.ne']; ring
    rw [this, neg_zero, Real.exp_zero]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hnonneg t ht), heval]

private lemma integrable_and_integral_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω) {L : ℝ} (hL : 0 < L)
    (htail : ∀ v ≥ 0, μ.real {ω | L * (v + 2) < Z ω} ≤ 2 * Real.exp (-v)) :
    Integrable Z μ ∧ ∫ ω, Z ω ∂μ ≤ 4 * L := by
  have hlint : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ ≤ ENNReal.ofReal (4 * L) := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hZ_nn) hZ_meas.aemeasurable]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (2 * L) ∪ Set.Ioi (2 * L) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by positivity)).symm
    rw [hsplit, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have h1 : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * L), μ {ω | t < Z ω} ≤ ENNReal.ofReal (2 * L) := by
      calc ∫⁻ t in Set.Ioc (0 : ℝ) (2 * L), μ {ω | t < Z ω}
          ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) (2 * L), (1 : ℝ≥0∞) :=
            setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
        _ = ENNReal.ofReal (2 * L) := by simp [Real.volume_Ioc]
    have h2 : ∫⁻ t in Set.Ioi (2 * L), μ {ω | t < Z ω} ≤ ENNReal.ofReal (2 * L) := by
      calc ∫⁻ t in Set.Ioi (2 * L), μ {ω | t < Z ω}
          ≤ ∫⁻ t in Set.Ioi (2 * L), ENNReal.ofReal (2 * Real.exp (-(t / L - 2))) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
            have ht' : 2 * L < t := ht
            have hv0 : 0 ≤ t / L - 2 := by
              have : 2 ≤ t / L := (le_div_iff₀ hL).mpr (by linarith)
              linarith
            have heq : L * (t / L - 2 + 2) = t := by field_simp [hL.ne']; ring
            have hreal := htail (t / L - 2) hv0
            rw [heq] at hreal
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
            exact ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (2 * L) := lintegral_ofReal_two_mul_exp_tail hL
    calc _ ≤ ENNReal.ofReal (2 * L) + ENNReal.ofReal (2 * L) := add_le_add h1 h2
      _ = ENNReal.ofReal (4 * L) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hfin : HasFiniteIntegral Z μ := by
    rw [HasFiniteIntegral]
    have hEq : ∫⁻ ω, ‖Z ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ :=
      lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hZ_nn ω)
    rw [hEq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨⟨hZ_meas.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hZ_nn) hZ_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

end ChainingHelpers

section MainTheorems

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Finset α} {d₁ d₂ : α → α → ℝ} {X : α → Ω → ℝ}

/-- **Talagrand's two-distance Bernstein generic chaining tail inequality (strict, all `u > 0`)**:
for a finite nonempty index set `T` equipped with pseudometrics `d₁, d₂` on `T`, any process
with two-distance Bernstein increments satisfies, for every `u > 0`,
`μ.real {ω | 128 * (u * γ_1(T, d₁) + √u * γ_2(T, d₂)) < sup_{s, t ∈ T} |X s ω - X t ω|}
  ≤ 128 * exp (-u)`. -/
theorem bernstein_chaining_tail_lt (hT : T.Nonempty)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 128 * (u * gammaFunctional 1 (T : Set α) d₁ +
          Real.sqrt u * gammaFunctional 2 (T : Set α) d₂) <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤
      128 * Real.exp (-u) := by
  set γ₁ := gammaFunctional 1 (T : Set α) d₁
  set γ₂ := gammaFunctional 2 (T : Set α) d₂
  set B : ℝ := 128 * (u * γ₁ + Real.sqrt u * γ₂)
  set Z : Ω → ℝ := fun ω ↦ T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))
  by_cases hu1 : u < 1
  · have hprob : μ.real {ω | B < Z ω} ≤ 1 := measureReal_le_one
    have hexp : (1 : ℝ) ≤ 128 * Real.exp (-u) := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h1 : Real.exp (-1) < Real.exp (-u) := Real.exp_lt_exp.mpr (by linarith)
      have h2 : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he3
      linarith
    exact hprob.trans hexp
  · push Not at hu1
    have hfin₁ : ennrealGamma 1 (T : Set α) (fun x y ↦ ENNReal.ofReal (d₁ x y)) ≠ ⊤ :=
      ennrealGamma_finset_ne_top 1 T hd₁_diag
    have hfin₂ : ennrealGamma 2 (T : Set α) (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤ :=
      ennrealGamma_finset_ne_top 2 T hd₂_diag
    have hcov : {ω | B < Z ω} = ⋃ k : ℕ, {ω | B + ((k + 1 : ℕ) : ℝ)⁻¹ < Z ω} := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨k, ?_⟩
        have hk' : ((k + 1 : ℕ) : ℝ)⁻¹ < Z ω - B := by simpa [one_div, Nat.cast_add] using hk
        linarith
      · rintro ⟨k, hk⟩
        linarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ by positivity]
    have hstep : ∀ k : ℕ, μ.real {ω | B + ((k + 1 : ℕ) : ℝ)⁻¹ < Z ω} ≤ 2 * Real.exp (-u) := by
      intro k
      set δ : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
      have hδ_pos : 0 < δ := by positivity
      set ε : ℝ := δ / (128 * (u + Real.sqrt u))
      have hε_pos : 0 < ε := by positivity
      obtain ⟨S₁, hS₁, hsum₁⟩ :=
        exists_isAdmissibleSeq_tsum_le (Finset.coe_nonempty.mpr hT) hfin₁ hε_pos
      obtain ⟨S₂, hS₂, hsum₂⟩ :=
        exists_isAdmissibleSeq_tsum_le (Finset.coe_nonempty.mpr hT) hfin₂ hε_pos
      have hcore := bernstein_chaining_core hT hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri
        hX hS₁ hS₂ (add_nonneg (gammaFunctional_nonneg 1 _ _) hε_pos.le)
        (add_nonneg (gammaFunctional_nonneg 2 _ _) hε_pos.le) hsum₁ hsum₂ hu.le
      have hle_thresh :
          64 * (u + 1) * (γ₁ + ε) + 64 * (Real.sqrt u + 1) * (γ₂ + ε) ≤ B + δ := by
        have h2 : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu1
        have hγ₁ : 0 ≤ γ₁ + ε := add_nonneg (gammaFunctional_nonneg 1 _ _) hε_pos.le
        have hγ₂ : 0 ≤ γ₂ + ε := add_nonneg (gammaFunctional_nonneg 2 _ _) hε_pos.le
        have hε_eq : 128 * (u * ε + Real.sqrt u * ε) = δ := by
          dsimp only [ε]
          have hden : 128 * (u + Real.sqrt u) ≠ 0 := by positivity
          calc 128 * (u * (δ / (128 * (u + Real.sqrt u))) +
                Real.sqrt u * (δ / (128 * (u + Real.sqrt u))))
              = δ * (128 * (u + Real.sqrt u)) / (128 * (u + Real.sqrt u)) := by ring
            _ = δ := mul_div_cancel_right₀ δ hden
        have hp1 : 64 * (u + 1) * (γ₁ + ε) ≤ 128 * u * (γ₁ + ε) := by nlinarith
        have hp2 : 64 * (Real.sqrt u + 1) * (γ₂ + ε) ≤ 128 * Real.sqrt u * (γ₂ + ε) := by
          nlinarith
        dsimp only [B]; linarith
      have hsub_ev : {ω | B + δ < Z ω} ⊆
          {ω | 64 * (u + 1) * (γ₁ + ε) + 64 * (Real.sqrt u + 1) * (γ₂ + ε) < Z ω} :=
        fun _ hω ↦ lt_of_le_of_lt hle_thresh hω
      exact (measureReal_mono hsub_ev).trans hcore
    have hmono : Monotone (fun k : ℕ ↦ {ω | B + ((k + 1 : ℕ) : ℝ)⁻¹ < Z ω}) := by
      intro i j hij ω (hω : _ < _)
      change B + ((j + 1 : ℕ) : ℝ)⁻¹ < Z ω
      have hinv : ((j + 1 : ℕ) : ℝ)⁻¹ ≤ ((i + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      linarith
    have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
    have hle_enn : μ {ω | B < Z ω} ≤ ENNReal.ofReal (2 * Real.exp (-u)) := by
      rw [hcov]
      refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hstep k)
    have hle2 : μ.real {ω | B < Z ω} ≤ 2 * Real.exp (-u) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn
    linarith [Real.exp_pos (-u)]

/-- **Squared-parameter tail form** (matching `u^2 γ_1 + u γ_2` with `exp (-u^2)`):
for every `u > 0`,
`μ.real {ω | 128 * (u^2 * γ_1(T, d₁) + u * γ_2(T, d₂)) < sup_{s, t ∈ T} |X s ω - X t ω|}
  ≤ 128 * exp (-u^2)`. -/
theorem bernstein_chaining_tail_sq_lt (hT : T.Nonempty)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 128 * (u ^ 2 * gammaFunctional 1 (T : Set α) d₁ +
          u * gammaFunctional 2 (T : Set α) d₂) <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤
      128 * Real.exp (-(u ^ 2)) := by
  have h := bernstein_chaining_tail_lt hT hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri
    hX (sq_pos_of_pos hu)
  rwa [Real.sqrt_sq hu.le] at h

/-- **Non-strict tail inequality (all `u > 0`)**: whenever `0 < γ_1(T, d₁) + γ_2(T, d₂)`,
`μ.real {ω | 129 * (u * γ_1(T, d₁) + √u * γ_2(T, d₂)) ≤ sup_{s, t ∈ T} |X s ω - X t ω|}
  ≤ 129 * exp (-u)`. -/
theorem bernstein_chaining_tail_le (hT : T.Nonempty)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X)
    (hpos : 0 < gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 129 * (u * gammaFunctional 1 (T : Set α) d₁ +
          Real.sqrt u * gammaFunctional 2 (T : Set α) d₂) ≤
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤
      129 * Real.exp (-u) := by
  have hγ₁ := gammaFunctional_nonneg 1 (T : Set α) d₁
  have hγ₂ := gammaFunctional_nonneg 2 (T : Set α) d₂
  have hcomb : 0 < u * gammaFunctional 1 (T : Set α) d₁ +
      Real.sqrt u * gammaFunctional 2 (T : Set α) d₂ := by
    have hmin : 0 < min u (Real.sqrt u) := lt_min hu (Real.sqrt_pos.mpr hu)
    have h1 : min u (Real.sqrt u) * (gammaFunctional 1 (T : Set α) d₁ +
        gammaFunctional 2 (T : Set α) d₂) ≤
        u * gammaFunctional 1 (T : Set α) d₁ +
        Real.sqrt u * gammaFunctional 2 (T : Set α) d₂ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hγ₁)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hγ₂)
    exact lt_of_lt_of_le (mul_pos hmin hpos) h1
  have hsub : {ω | 129 * (u * gammaFunctional 1 (T : Set α) d₁ +
        Real.sqrt u * gammaFunctional 2 (T : Set α) d₂) ≤
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ⊆
      {ω | 128 * (u * gammaFunctional 1 (T : Set α) d₁ +
        Real.sqrt u * gammaFunctional 2 (T : Set α) d₂) <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} :=
    fun _ (hω : _ ≤ _) ↦ by change _ < _; linarith
  calc _ ≤ μ.real _ := measureReal_mono hsub
    _ ≤ 128 * Real.exp (-u) :=
        bernstein_chaining_tail_lt hT hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hX hu
    _ ≤ 129 * Real.exp (-u) := by linarith [Real.exp_pos (-u)]

/-- **Linear-in-`u` tail inequality (strict, `u ≥ 1`)**: for every `u ≥ 1`,
`μ.real {ω | 128 * u * (γ_1(T, d₁) + γ_2(T, d₂)) < sup_{s, t ∈ T} |X s ω - X t ω|}
  ≤ 128 * exp (-u)`. -/
theorem bernstein_chaining_tail_one_le_lt (hT : T.Nonempty)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X)
    {u : ℝ} (hu : 1 ≤ u) :
    μ.real {ω | 128 * u * (gammaFunctional 1 (T : Set α) d₁ +
          gammaFunctional 2 (T : Set α) d₂) <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤
      128 * Real.exp (-u) := by
  have hsqrt : Real.sqrt u ≤ u := by
    have : Real.sqrt u ^ 2 ≤ u ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg u]
  have hle : 128 * (u * gammaFunctional 1 (T : Set α) d₁ +
      Real.sqrt u * gammaFunctional 2 (T : Set α) d₂) ≤
      128 * u * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) := by
    nlinarith [gammaFunctional_nonneg 2 (T : Set α) d₂]
  have hsub : {ω | 128 * u * (gammaFunctional 1 (T : Set α) d₁ +
        gammaFunctional 2 (T : Set α) d₂) <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ⊆
      {ω | 128 * (u * gammaFunctional 1 (T : Set α) d₁ +
        Real.sqrt u * gammaFunctional 2 (T : Set α) d₂) <
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} :=
    fun _ (hω : _ < _) ↦ lt_of_le_of_lt hle hω
  exact (measureReal_mono hsub).trans
    (bernstein_chaining_tail_lt hT hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hX
      (by linarith))

/-- **Linear-in-`u` non-strict tail inequality (`u ≥ 1`, `0 < γ_1 + γ_2`)**:
for every `u ≥ 1` and `0 < γ_1(T, d₁) + γ_2(T, d₂)`,
`μ.real {ω | 129 * u * (γ_1(T, d₁) + γ_2(T, d₂)) ≤ sup_{s, t ∈ T} |X s ω - X t ω|}
  ≤ 129 * exp (-u)`. -/
theorem bernstein_chaining_tail_one_le (hT : T.Nonempty)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X)
    (hpos : 0 < gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂)
    {u : ℝ} (hu : 1 ≤ u) :
    μ.real {ω | 129 * u * (gammaFunctional 1 (T : Set α) d₁ +
          gammaFunctional 2 (T : Set α) d₂) ≤
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ≤
      129 * Real.exp (-u) := by
  have hsqrt : Real.sqrt u ≤ u := by
    have : Real.sqrt u ^ 2 ≤ u ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg u]
  have hle : 129 * (u * gammaFunctional 1 (T : Set α) d₁ +
      Real.sqrt u * gammaFunctional 2 (T : Set α) d₂) ≤
      129 * u * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) := by
    nlinarith [gammaFunctional_nonneg 2 (T : Set α) d₂]
  have hsub : {ω | 129 * u * (gammaFunctional 1 (T : Set α) d₁ +
        gammaFunctional 2 (T : Set α) d₂) ≤
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} ⊆
      {ω | 129 * (u * gammaFunctional 1 (T : Set α) d₁ +
        Real.sqrt u * gammaFunctional 2 (T : Set α) d₂) ≤
        T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))} :=
    fun _ (hω : _ ≤ _) ↦ le_trans hle hω
  exact (measureReal_mono hsub).trans
    (bernstein_chaining_tail_le hT hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hX
      hpos (by linarith))

/-- **Integrability and expectation bound for `sup_{s, t ∈ T} |X s - X t|`**. -/
theorem bernstein_chaining_integrable_and_integral_le (hT : T.Nonempty)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX_meas : ∀ t ∈ T, Measurable (X t))
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X) :
    Integrable (fun ω ↦ T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))) μ ∧
    ∫ ω, T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|)) ∂μ ≤
      256 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) := by
  set Z : Ω → ℝ := fun ω ↦ T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))
  have hZ_meas : Measurable Z :=
    measurable_finset_sup' hT fun s hs ↦
      measurable_finset_sup' hT fun t ht ↦ continuous_abs.measurable.comp
        ((hX_meas s hs).sub (hX_meas t ht))
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    obtain ⟨t₀, ht₀⟩ := hT
    calc (0 : ℝ) ≤ |X t₀ ω - X t₀ ω| := abs_nonneg _
      _ ≤ T.sup' ⟨t₀, ht₀⟩ (fun t ↦ |X t₀ ω - X t ω|) :=
          Finset.le_sup' (f := fun t ↦ |X t₀ ω - X t ω|) ht₀
      _ ≤ Z ω :=
          Finset.le_sup' (f := fun s ↦ T.sup' ⟨t₀, ht₀⟩ (fun t ↦ |X s ω - X t ω|)) ht₀
  have hfin₁ : ennrealGamma 1 (T : Set α) (fun x y ↦ ENNReal.ofReal (d₁ x y)) ≠ ⊤ :=
    ennrealGamma_finset_ne_top 1 T hd₁_diag
  have hfin₂ : ennrealGamma 2 (T : Set α) (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤ :=
    ennrealGamma_finset_ne_top 2 T hd₂_diag
  have hfor_eps : ∀ ε > (0 : ℝ),
      Integrable Z μ ∧
        ∫ ω, Z ω ∂μ ≤
          256 * (gammaFunctional 1 (T : Set α) d₁ + ε) +
          256 * (gammaFunctional 2 (T : Set α) d₂ + ε) := by
    intro ε hε
    obtain ⟨S₁, hS₁, hsum₁⟩ :=
      exists_isAdmissibleSeq_tsum_le (Finset.coe_nonempty.mpr hT) hfin₁ hε
    obtain ⟨S₂, hS₂, hsum₂⟩ :=
      exists_isAdmissibleSeq_tsum_le (Finset.coe_nonempty.mpr hT) hfin₂ hε
    set M₁ : ℝ := gammaFunctional 1 (T : Set α) d₁ + ε
    set M₂ : ℝ := gammaFunctional 2 (T : Set α) d₂ + ε
    have hM₁ : 0 < M₁ := add_pos_of_nonneg_of_pos (gammaFunctional_nonneg 1 _ _) hε
    have hM₂ : 0 < M₂ := add_pos_of_nonneg_of_pos (gammaFunctional_nonneg 2 _ _) hε
    set L : ℝ := 64 * M₁ + 64 * M₂
    have hL : 0 < L := by positivity
    have htail : ∀ v ≥ 0, μ.real {ω | L * (v + 2) < Z ω} ≤ 2 * Real.exp (-v) := by
      intro v hv
      have hcore := bernstein_chaining_core hT hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri
        hX hS₁ hS₂ hM₁.le hM₂.le hsum₁ hsum₂ hv
      have hsq : Real.sqrt v ≤ v + 1 := by
        rcases le_or_gt v 1 with h | h
        · have : Real.sqrt v ≤ 1 := by simpa using Real.sqrt_le_sqrt h
          linarith
        · have : Real.sqrt v ^ 2 ≤ v ^ 2 := by rw [Real.sq_sqrt hv]; nlinarith
          nlinarith [Real.sqrt_nonneg v]
      have hle : 64 * (v + 1) * M₁ + 64 * (Real.sqrt v + 1) * M₂ ≤ L * (v + 2) := by
        dsimp only [L]; nlinarith
      have hsub_ev : {ω | L * (v + 2) < Z ω} ⊆
          {ω | 64 * (v + 1) * M₁ + 64 * (Real.sqrt v + 1) * M₂ < Z ω} :=
        fun _ hω ↦ lt_of_le_of_lt hle hω
      exact (measureReal_mono hsub_ev).trans hcore
    obtain ⟨hint, hint_le⟩ := integrable_and_integral_le_of_exp_tail hZ_meas hZ_nn hL htail
    exact ⟨hint, by dsimp only [L] at hint_le; linarith⟩
  refine ⟨(hfor_eps 1 zero_lt_one).1, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  have h := (hfor_eps (δ / 512) (by positivity)).2
  linarith

/-- Integrability of `sup_{s, t ∈ T} |X s - X t|` under two-distance Bernstein increments. -/
theorem bernstein_chaining_integrable_sup_abs_sub (hT : T.Nonempty)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX_meas : ∀ t ∈ T, Measurable (X t))
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X) :
    Integrable (fun ω ↦ T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|))) μ :=
  (bernstein_chaining_integrable_and_integral_le hT hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hX_meas hX).1

/-- **Talagrand's two-distance Bernstein generic chaining expectation bound**:
`∫ ω, sup_{s, t ∈ T} |X s ω - X t ω| ∂μ ≤ 256 * (γ_1(T, d₁) + γ_2(T, d₂))`. -/
theorem bernstein_chaining_integral_sup_abs_sub_le (hT : T.Nonempty)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX_meas : ∀ t ∈ T, Measurable (X t))
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X) :
    ∫ ω, T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|)) ∂μ ≤
      256 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) :=
  (bernstein_chaining_integrable_and_integral_le hT hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hX_meas hX).2

/-- Integrability of `sup_{t ∈ T} |X t - X t₀|` for any base point `t₀ ∈ T`. -/
theorem bernstein_chaining_integrable_sup_abs_sub_base (hT : T.Nonempty) {t₀ : α} (ht₀ : t₀ ∈ T)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX_meas : ∀ t ∈ T, Measurable (X t))
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X) :
    Integrable (fun ω ↦ T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)) μ := by
  have hint := bernstein_chaining_integrable_sup_abs_sub hT hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hX_meas hX
  have hmeas : Measurable (fun ω ↦ T.sup' hT (fun t ↦ |X t ω - X t₀ ω|)) :=
    measurable_finset_sup' hT fun t ht ↦
      continuous_abs.measurable.comp ((hX_meas t ht).sub (hX_meas t₀ ht₀))
  refine hint.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hnn : 0 ≤ T.sup' hT (fun t ↦ |X t ω - X t₀ ω|) :=
    (abs_nonneg _).trans (Finset.le_sup' (f := fun t ↦ |X t ω - X t₀ ω|) ht₀)
  rw [Real.norm_of_nonneg hnn]
  refine Finset.sup'_le hT _ fun t ht ↦ ?_
  calc |X t ω - X t₀ ω|
      ≤ T.sup' hT (fun s ↦ |X t ω - X s ω|) := Finset.le_sup' (f := fun s ↦ |X t ω - X s ω|) ht₀
    _ ≤ T.sup' hT (fun s ↦ T.sup' hT (fun r ↦ |X s ω - X r ω|)) :=
        Finset.le_sup' (f := fun s ↦ T.sup' hT (fun r ↦ |X s ω - X r ω|)) ht

/-- Base-point expectation bound: for any `t₀ ∈ T`,
`∫ ω, sup_{t ∈ T} |X t ω - X t₀ ω| ∂μ ≤ 256 * (γ_1(T, d₁) + γ_2(T, d₂))`. -/
theorem bernstein_chaining_integral_sup_abs_sub_base_le (hT : T.Nonempty) {t₀ : α} (ht₀ : t₀ ∈ T)
    (hd₁_diag : ∀ x ∈ T, d₁ x x = 0)
    (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
    (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hX_meas : ∀ t ∈ T, Measurable (X t))
    (hX : HasBernsteinIncrements μ (T : Set α) d₁ d₂ X) :
    ∫ ω, T.sup' hT (fun t ↦ |X t ω - X t₀ ω|) ∂μ ≤
      256 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) := by
  have hint₁ := bernstein_chaining_integrable_sup_abs_sub_base hT ht₀ hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hX_meas hX
  have hint₂ := bernstein_chaining_integrable_sup_abs_sub hT hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hX_meas hX
  calc ∫ ω, T.sup' hT (fun t ↦ |X t ω - X t₀ ω|) ∂μ
      ≤ ∫ ω, T.sup' hT (fun s ↦ T.sup' hT (fun t ↦ |X s ω - X t ω|)) ∂μ := by
        refine integral_mono hint₁ hint₂ fun ω ↦ Finset.sup'_le hT _ fun t ht ↦ ?_
        exact (Finset.le_sup' (f := fun s ↦ |X t ω - X s ω|) ht₀).trans
          (Finset.le_sup' (f := fun s ↦ T.sup' hT (fun r ↦ |X s ω - X r ω|)) ht)
    _ ≤ 256 * (gammaFunctional 1 (T : Set α) d₁ + gammaFunctional 2 (T : Set α) d₂) :=
        bernstein_chaining_integral_sup_abs_sub_le hT hd₁_diag hd₁_symm hd₁_tri
          hd₂_diag hd₂_symm hd₂_tri hX_meas hX

end MainTheorems

section GaussianProcessCorollary

private lemma hasSubgaussianMGF_id_stdGaussian :
    HasSubgaussianMGF id 1 (gaussianReal 0 1) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by rw [mgf_id_gaussianReal]; simp

private lemma hasSubgaussianMGF_coord_pi {d : ℕ} (i : Fin d) :
    HasSubgaussianMGF (fun g : Fin d → ℝ ↦ g i) 1
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
  rw [← HasSubgaussianMGF.id_map_iff (measurable_pi_apply i).aemeasurable, hmp.map_eq]
  exact hasSubgaussianMGF_id_stdGaussian

private lemma hasSubgaussianMGF_linear_gaussian {d : ℕ} (v : Fin d → ℝ) :
    HasSubgaussianMGF (fun g : Fin d → ℝ ↦ ∑ i : Fin d, g i * v i)
      ⟨∑ i : Fin d, v i ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let c : Fin d → ℝ≥0 := fun i ↦ ⟨v i ^ 2, sq_nonneg _⟩
  have hind : iIndepFun (fun i (g : Fin d → ℝ) ↦ v i * g i)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
    iIndepFun_pi fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasSubgaussianMGF (fun g : Fin d → ℝ ↦ v i * g i) (c i)
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := fun i _ ↦ by
    convert (hasSubgaussianMGF_coord_pi i).const_mul (v i) using 2
    exact (mul_one _).symm
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind hterm
  have hcongr : (fun g : Fin d → ℝ ↦ ∑ i : Fin d, v i * g i) =
      (fun g : Fin d → ℝ ↦ ∑ i : Fin d, g i * v i) := by
    ext g; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc_eq : ∑ i : Fin d, c i =
      ⟨∑ i : Fin d, v i ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ := by
    apply NNReal.eq; rw [NNReal.coe_sum]; rfl
  rwa [hcongr, hc_eq] at hsum

private lemma l2_dist_tri {d : ℕ} (x y z : Fin d → ℝ) :
    Real.sqrt (∑ i : Fin d, (x i - z i) ^ 2) ≤
      Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2) +
      Real.sqrt (∑ i : Fin d, (y i - z i) ^ 2) := by
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (x - y)
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (y - z)
  have hnorm : ∀ w : Fin d → ℝ, ‖WithLp.toLp 2 w‖ = Real.sqrt (∑ i : Fin d, (w i) ^ 2) := by
    intro w; rw [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hab : a + b = WithLp.toLp 2 (x - z) := by ext i; simp [a, b]
  rw [hab, hnorm, hnorm, hnorm] at htri
  simpa [Pi.sub_apply] using htri

private lemma hasBernsteinIncrements_gaussian_linear {d : ℕ} (T : Set (Fin d → ℝ)) :
    HasBernsteinIncrements (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) T
      (fun _ _ ↦ 0)
      (fun x y ↦ Real.sqrt 2 * Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2))
      (fun t g ↦ ∑ i : Fin d, g i * t i) := by
  refine hasBernsteinIncrements_of_hasSubgaussianMGF (fun _ _ _ _ ↦ by positivity) fun s _ t _ ↦ ?_
  have hdiff : (fun g : Fin d → ℝ ↦ (∑ i, g i * s i) - (∑ i, g i * t i)) =
      fun g ↦ ∑ i : Fin d, g i * (s i - t i) := by
    ext g; simp only [← Finset.sum_sub_distrib, mul_sub]
  have hc : (⟨(Real.sqrt 2 * Real.sqrt (∑ i : Fin d, (s i - t i) ^ 2)) ^ 2 / 2, by positivity⟩ :
      ℝ≥0) = ⟨∑ i : Fin d, (s i - t i) ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ := by
    apply NNReal.eq
    change (Real.sqrt 2 * Real.sqrt (∑ i : Fin d, (s i - t i) ^ 2)) ^ 2 / 2 =
      ∑ i : Fin d, (s i - t i) ^ 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    ring
  rw [hdiff, hc]
  exact hasSubgaussianMGF_linear_gaussian (fun i ↦ s i - t i)

private lemma gaussian_process_integrable_sup_abs_sub_base {d : ℕ} {T : Finset (Fin d → ℝ)}
    (hT : T.Nonempty) {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ T) :
    Integrable
      (fun g : Fin d → ℝ ↦ T.sup' hT (fun t ↦ |(∑ i, g i * t i) - (∑ i, g i * t₀ i)|))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ∧
    ∫ g : Fin d → ℝ, T.sup' hT (fun t ↦ |(∑ i, g i * t i) - (∑ i, g i * t₀ i)|)
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ≤
      256 * (gammaFunctional 1 (T : Set (Fin d → ℝ)) (fun _ _ ↦ 0) +
        gammaFunctional 2 (T : Set (Fin d → ℝ))
          (fun x y ↦ Real.sqrt 2 * Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2))) := by
  set d₂ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun x y ↦ Real.sqrt 2 * Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)
  have hX_meas : ∀ t ∈ T, Measurable (fun g : Fin d → ℝ ↦ ∑ i, g i * t i) := fun _ _ ↦
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul measurable_const
  have hd₂_diag : ∀ x ∈ T, d₂ x x = 0 := fun x _ ↦ by simp [d₂]
  have hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x := fun x _ y _ ↦ by
    dsimp only [d₂]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z := fun x _ y _ z _ ↦ by
    dsimp only [d₂]; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (l2_dist_tri x y z) (Real.sqrt_nonneg 2)
  have hbern := hasBernsteinIncrements_gaussian_linear (T : Set (Fin d → ℝ))
  exact ⟨bernstein_chaining_integrable_sup_abs_sub_base hT ht₀
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num)
      hd₂_diag hd₂_symm hd₂_tri hX_meas hbern,
    bernstein_chaining_integral_sup_abs_sub_base_le hT ht₀
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num)
      hd₂_diag hd₂_symm hd₂_tri hX_meas hbern⟩

/-- Integrability of `sup_{t ∈ T} ∑ i, g i * t i` for a finite nonempty `T ⊆ ℝ^d` under the
standard Gaussian product measure. -/
theorem gaussian_process_integrable_sup {d : ℕ} {T : Finset (Fin d → ℝ)} (hT : T.Nonempty) :
    Integrable (fun g : Fin d → ℝ ↦ T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set X : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun t g ↦ ∑ i : Fin d, g i * t i
  have hX_meas : ∀ t ∈ T, Measurable (X t) := fun _ _ ↦
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul measurable_const
  set t₀ := hT.choose
  have ht₀ : t₀ ∈ T := hT.choose_spec
  have hint_sup := (gaussian_process_integrable_sup_abs_sub_base hT ht₀).1
  have hint_t0 : Integrable (fun g ↦ |X t₀ g|) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
    (hasSubgaussianMGF_linear_gaussian t₀).integrable.abs
  have hmeas : Measurable (fun g ↦ T.sup' hT (fun t ↦ X t g)) := measurable_finset_sup' hT hX_meas
  refine (hint_t0.add hint_sup).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
  have hup : T.sup' hT (fun t ↦ X t g) ≤ X t₀ g + T.sup' hT (fun t ↦ |X t g - X t₀ g|) := by
    refine Finset.sup'_le hT _ fun t ht ↦ ?_
    linarith [le_abs_self (X t g - X t₀ g),
      Finset.le_sup' (f := fun s ↦ |X s g - X t₀ g|) ht]
  have hlo : X t₀ g ≤ T.sup' hT (fun t ↦ X t g) := Finset.le_sup' (f := fun t ↦ X t g) ht₀
  exact ⟨by linarith [neg_abs_le (X t₀ g)], by linarith [le_abs_self (X t₀ g)]⟩

/-- **Gaussian process generic chaining upper bound**: for any finite nonempty `T ⊆ ℝ^d`,
`∫ g, sup_{t ∈ T} ∑ i, g i * t i ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
  ≤ 365 * γ_2(T, ‖· - ·‖₂)`. -/
theorem gaussian_process_integral_sup_le {d : ℕ} {T : Finset (Fin d → ℝ)} (hT : T.Nonempty) :
    ∫ g : Fin d → ℝ, T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ≤
      365 * gammaFunctional 2 (T : Set (Fin d → ℝ))
        (fun x y ↦ Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)) := by
  set μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  set X : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun t g ↦ ∑ i : Fin d, g i * t i
  set dE : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun x y ↦ Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)
  set t₀ := hT.choose
  have ht₀ : t₀ ∈ T := hT.choose_spec
  obtain ⟨hint_sup, hchain⟩ := gaussian_process_integrable_sup_abs_sub_base hT ht₀
  have hint_lhs : Integrable (fun g ↦ T.sup' hT (fun t ↦ X t g)) μ :=
    gaussian_process_integrable_sup hT
  have hint_t0 : Integrable (X t₀) μ := (hasSubgaussianMGF_linear_gaussian t₀).integrable
  have hmean_t0 : ∫ g, X t₀ g ∂μ = 0 := (hasSubgaussianMGF_linear_gaussian t₀).integral_eq_zero
  have hγ1_zero : gammaFunctional 1 (T : Set (Fin d → ℝ)) (fun _ _ ↦ 0) = 0 := by
    simpa using gammaFunctional_const_mul (p := 1) (T := (T : Set (Fin d → ℝ)))
      (d := fun _ _ ↦ (0 : ℝ)) (c := 0) le_rfl
  have hγ2_scale : gammaFunctional 2 (T : Set (Fin d → ℝ)) (fun x y ↦ Real.sqrt 2 * dE x y) =
      Real.sqrt 2 * gammaFunctional 2 (T : Set (Fin d → ℝ)) dE :=
    gammaFunctional_const_mul (Real.sqrt_nonneg 2)
  have hsqrt2 : Real.sqrt 2 ≤ 57 / 40 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc ∫ g, T.sup' hT (fun t ↦ X t g) ∂μ
      ≤ ∫ g, (X t₀ g + T.sup' hT (fun t ↦ |X t g - X t₀ g|)) ∂μ := by
        refine integral_mono hint_lhs (hint_t0.add hint_sup) fun g ↦
          Finset.sup'_le hT _ fun t ht ↦ ?_
        linarith [le_abs_self (X t g - X t₀ g),
          Finset.le_sup' (f := fun s ↦ |X s g - X t₀ g|) ht]
    _ = ∫ g, X t₀ g ∂μ + ∫ g, T.sup' hT (fun t ↦ |X t g - X t₀ g|) ∂μ :=
        integral_add hint_t0 hint_sup
    _ = ∫ g, T.sup' hT (fun t ↦ |X t g - X t₀ g|) ∂μ := by rw [hmean_t0, zero_add]
    _ ≤ 256 * (gammaFunctional 1 (T : Set (Fin d → ℝ)) (fun _ _ ↦ 0) +
          gammaFunctional 2 (T : Set (Fin d → ℝ)) (fun x y ↦ Real.sqrt 2 * dE x y)) := hchain
    _ = 256 * Real.sqrt 2 * gammaFunctional 2 (T : Set (Fin d → ℝ)) dE := by
        rw [hγ1_zero, zero_add, hγ2_scale]; ring
    _ ≤ 365 * gammaFunctional 2 (T : Set (Fin d → ℝ)) dE := by
        nlinarith [gammaFunctional_nonneg 2 (T : Set (Fin d → ℝ)) dE]

end GaussianProcessCorollary

section NonVacuity

/-- Non-vacuity witness on a nontrivial 2-point process over standard Gaussian space:
`X 0 ω = 0`, `X 1 ω = ω` under `gaussianReal 0 1` satisfies `HasBernsteinIncrements` with
`d₁ = 0` and `d₂ x y = √2 * dist x y`. -/
theorem exists_hasBernsteinIncrements_two_point :
    ∃ (X : ℝ → ℝ → ℝ),
      HasBernsteinIncrements (gaussianReal 0 1) ({(0 : ℝ), 1} : Set ℝ)
        (fun _ _ ↦ 0) (fun x y ↦ Real.sqrt 2 * dist x y) X := by
  refine ⟨fun t ω ↦ t * ω, ?_⟩
  refine hasBernsteinIncrements_of_hasSubgaussianMGF (fun _ _ _ _ ↦ by positivity) fun s _ t _ ↦ ?_
  have hdiff : (fun ω : ℝ ↦ s * ω - t * ω) = fun ω ↦ (s - t) * id ω := by
    ext ω; simp [sub_mul]
  have hc : (⟨(Real.sqrt 2 * dist s t) ^ 2 / 2, by positivity⟩ : ℝ≥0) =
      ⟨(s - t) ^ 2, sq_nonneg _⟩ * 1 := by
    ext
    simp [Real.dist_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hdiff, hc]
  exact hasSubgaussianMGF_id_stdGaussian.const_mul (s - t)

/-- Non-tautology witness on a nontrivial 2-point process: the deterministic non-constant process
`X t _ = t` on `{0, 1}` fails `HasBernsteinIncrements` when `d₁ = d₂ = 0`. -/
theorem exists_not_hasBernsteinIncrements_two_point :
    ∃ (X : ℝ → ℝ → ℝ),
      ¬ HasBernsteinIncrements (gaussianReal 0 1) ({(0 : ℝ), 1} : Set ℝ)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) X := by
  refine ⟨fun t _ ↦ t, fun h ↦ ?_⟩
  have hae := h.ae_eq_of_dist_eq_zero (s := (0 : ℝ)) (t := (1 : ℝ)) (by simp) (by simp) rfl rfl
  have hmeas : (gaussianReal 0 1) {ω : ℝ | (0 : ℝ) ≠ 1} = 0 := ae_iff.mp hae
  have huniv : {ω : ℝ | (0 : ℝ) ≠ 1} = Set.univ := by ext; simp
  rw [huniv, measure_univ] at hmeas
  exact one_ne_zero hmeas

end NonVacuity

end ProbabilityTheory
