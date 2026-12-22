module

public import PaperLib.Probability.Concentration.Serfling
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Probability.PopulationSampling.Finite

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Hilbert-Space Concentration for Sampling Without Replacement

Dimension-free exponential concentration inequalities (Schneider, 2016, Theorem 2) for sampling
without replacement from a finite population in any real inner product space `H`, sharpening
Hoeffding's replacement bound by Serfling's finite-population correction factor
`1 - (s - 1) / #A`.

Using the forward Serfling martingale `M_j(k) = (#A - j)⁻¹ • (∑ i < j, f (k i) - j • μ)` along
prefixes of injective `s`-tuples `injTuples A s` and Pinelis's pointwise hyperbolic cosine bound
(`Real.cosh`), the conditional inner-product residual vanishes identically at every step without
requiring completeness, separability, or measurability on `H`.

## Main declarations

* `ProbabilityTheory.powersetCard_hilbert_cosh_le`: hyperbolic cosine MGF bound on
  `uniformOn (A.powersetCard s : Set (Finset α))`.
* `ProbabilityTheory.powersetCard_hilbert_tail`,
  `ProbabilityTheory.powersetCard_hilbert_tail_lt`: two-sided deviation tail bounds
  `≤ 2 * exp (-r ^ 2 / (8 * γ ^ 2 * s * (1 - (s - 1) / #A)))` on `uniformOn (A.powersetCard s)`.
* `ProbabilityTheory.powersetCard_hilbert_mean_tail`: empirical-mean deviation bound and
  high-probability `1 - δ` confidence form.
* `ProbabilityTheory.sampleWithoutReplacement_hilbert_cosh_le`,
  `ProbabilityTheory.sampleWithoutReplacement_hilbert_tail`,
  `ProbabilityTheory.sampleWithoutReplacement_hilbert_tail_lt`: lifts to
  `TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac f)`.
* `ProbabilityTheory.exists_nontrivial_hilbertWithoutReplacement_witness`,
  `ProbabilityTheory.exists_full_sample_hilbertWithoutReplacement_witness`: nontrivial
  two-dimensional Euclidean witness and deterministic boundary witness at `s = #A`.

## References

* George Wynne, *Bayes Hilbert Spaces for Posterior Approximation*, arXiv:2304.09053 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped ENNReal Nat InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Pointwise Hilbert-space hyperbolic cosine inequality -/

section PointwiseCosh

private lemma even_pow_avg_eq_zero_or_pow_sq (z : ℝ) :
    ∀ k : ℕ, (z ^ k + (-z) ^ k) / 2 = if Even k then (z ^ 2) ^ (k / 2) else 0 := by
  intro k
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := even_two_mul m
    have hneg : (-z) ^ (2 * m) = z ^ (2 * m) := by rw [pow_mul, neg_sq, ← pow_mul]
    simp only [hev, ↓reduceIte, hneg, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    rw [← pow_mul]
    ring
  · have hodd : ¬ Even (2 * m + 1) := by simp
    have hneg : (-z) ^ (2 * m + 1) = -(z ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
    simp [hodd, hneg]

private lemma cosh_eq_tsum_even_pow_sq (z : ℝ) :
    Real.cosh z =
      ∑' k : ℕ, (if Even k then (z ^ 2) ^ (k / 2) else 0) / (k ! : ℝ) := by
  rw [Real.cosh_eq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
    ← (Real.summable_pow_div_factorial z).tsum_add
      (Real.summable_pow_div_factorial (-z)), ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [← add_div, div_div, mul_comm (k ! : ℝ) 2, ← div_div, even_pow_avg_eq_zero_or_pow_sq]

private lemma summable_even_pow_sq_div_factorial (z : ℝ) :
    Summable (fun k : ℕ ↦ (if Even k then (z ^ 2) ^ (k / 2) else 0) / (k ! : ℝ)) := by
  have h := ((Real.summable_pow_div_factorial z).add
    (Real.summable_pow_div_factorial (-z))).div_const 2
  refine h.congr fun k ↦ ?_
  rw [← add_div, div_div, mul_comm (k ! : ℝ) 2, ← div_div, even_pow_avg_eq_zero_or_pow_sq]

private lemma two_pow_mul_factorial_le_two_mul_factorial (m : ℕ) :
    2 ^ m * m ! ≤ (2 * m) ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (2 * (m + 1)) ! = (2 * m + 2) * ((2 * m + 1) * (2 * m) !) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : 2 ^ (m + 1) * (m + 1) ! = (2 * m + 2) * (2 ^ m * m !) := by
      rw [pow_succ, Nat.factorial_succ]
      ring
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ (le_mul_of_one_le_of_le (by omega) ih)

private lemma cosh_le_exp_sq_div_two (z : ℝ) : Real.cosh z ≤ Real.exp (z ^ 2 / 2) := by
  let f : ℕ → ℝ := fun k ↦ (z ^ k + (-z) ^ k) / 2 / (k ! : ℝ)
  have hf_has : HasSum f (Real.cosh z) := by
    have h1 : HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℝ)) (Real.exp z) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z
    have h2 : HasSum (fun k : ℕ ↦ (-z) ^ k / (k ! : ℝ)) (Real.exp (-z)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-z)
    have h3 := (h1.add h2).div_const 2
    rw [← Real.cosh_eq] at h3
    refine h3.congr_fun fun k ↦ ?_
    dsimp [f]
    ring
  have hf_even : ∀ m : ℕ, f (2 * m) = (z ^ 2) ^ m / ((2 * m) ! : ℝ) := by
    intro m
    dsimp [f]
    have hneg : (-z) ^ (2 * m) = z ^ (2 * m) := by rw [pow_mul, neg_sq, ← pow_mul]
    rw [hneg, pow_mul]
    ring
  have hf_odd : ∀ m : ℕ, f (2 * m + 1) = 0 := by
    intro m
    dsimp [f]
    have hneg : (-z) ^ (2 * m + 1) = -(z ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
    rw [hneg]
    ring
  have h_even_summ : Summable fun m : ℕ ↦ f (2 * m) := by
    have h1 : Summable fun m : ℕ ↦ z ^ (2 * m) / ((2 * m) ! : ℝ) :=
      (Real.summable_pow_div_factorial z).comp_injective (fun a b h ↦ by omega)
    refine h1.congr fun m ↦ ?_
    rw [hf_even, pow_mul]
  have h_cosh_eq : Real.cosh z = ∑' m : ℕ, f (2 * m) := by
    have h_odd_has : HasSum (fun m : ℕ ↦ f (2 * m + 1)) 0 := by simp [hf_odd]
    have h_all := h_even_summ.hasSum.even_add_odd h_odd_has
    rw [add_zero] at h_all
    exact hf_has.unique h_all
  have hexp_tsum : Real.exp (z ^ 2 / 2) = ∑' m : ℕ, (z ^ 2 / 2) ^ m / (m ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [h_cosh_eq, hexp_tsum]
  refine h_even_summ.tsum_le_tsum (fun m ↦ ?_) (Real.summable_pow_div_factorial (z ^ 2 / 2))
  rw [hf_even, div_pow, div_div]
  have h_nat : (2 : ℝ) ^ m * (m ! : ℝ) ≤ ((2 * m) ! : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_le_two_mul_factorial m
  have h_pos1 : (0 : ℝ) < ((2 * m) ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
  have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ m * (m ! : ℝ) :=
    mul_pos (pow_pos two_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  rw [div_le_div_iff₀ h_pos1 h_pos2]
  exact mul_le_mul_of_nonneg_left h_nat (pow_nonneg (sq_nonneg z) m)

private lemma cosh_le_convex_comb_of_sq_le {u a₁ a₂ θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1)
    (hsq : u ^ 2 ≤ θ₁ * a₁ ^ 2 + θ₂ * a₂ ^ 2) (lam : ℝ) :
    Real.cosh (lam * u) ≤ θ₁ * Real.cosh (lam * a₁) + θ₂ * Real.cosh (lam * a₂) := by
  rw [cosh_eq_tsum_even_pow_sq (lam * u), cosh_eq_tsum_even_pow_sq (lam * a₁),
    cosh_eq_tsum_even_pow_sq (lam * a₂), ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_even_pow_sq_div_factorial (lam * a₁)).mul_left θ₁).tsum_add
      ((summable_even_pow_sq_div_factorial (lam * a₂)).mul_left θ₂)]
  refine (summable_even_pow_sq_div_factorial (lam * u)).tsum_le_tsum (fun k ↦ ?_)
    (((summable_even_pow_sq_div_factorial (lam * a₁)).mul_left θ₁).add
      ((summable_even_pow_sq_div_factorial (lam * a₂)).mul_left θ₂))
  split_ifs with hk
  · set m := k / 2
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h_lam_sq : 0 ≤ lam ^ 2 := sq_nonneg lam
    have h_base : (lam * u) ^ 2 ≤ θ₁ * (lam * a₁) ^ 2 + θ₂ * (lam * a₂) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq h_lam_sq
      linarith [show (lam * u) ^ 2 = lam ^ 2 * u ^ 2 by ring,
        show θ₁ * (lam * a₁) ^ 2 + θ₂ * (lam * a₂) ^ 2 =
          lam ^ 2 * (θ₁ * a₁ ^ 2 + θ₂ * a₂ ^ 2) by ring]
    have h_pow_mono : ((lam * u) ^ 2) ^ m ≤ (θ₁ * (lam * a₁) ^ 2 + θ₂ * (lam * a₂) ^ 2) ^ m :=
      pow_le_pow_left₀ (sq_nonneg _) h_base m
    have h_pow_conv : (θ₁ * (lam * a₁) ^ 2 + θ₂ * (lam * a₂) ^ 2) ^ m ≤
        θ₁ * ((lam * a₁) ^ 2) ^ m + θ₂ * ((lam * a₂) ^ 2) ^ m :=
      (convexOn_pow m).2 (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (sq_nonneg _))
        hθ₁ hθ₂ hθ
    have h_num : ((lam * u) ^ 2) ^ m ≤
        θ₁ * ((lam * a₁) ^ 2) ^ m + θ₂ * ((lam * a₂) ^ 2) ^ m := h_pow_mono.trans h_pow_conv
    have h_div := div_le_div_of_nonneg_right h_num hfac_pos.le
    linarith [show (θ₁ * ((lam * a₁) ^ 2) ^ m + θ₂ * ((lam * a₂) ^ 2) ^ m) / (k ! : ℝ) =
      θ₁ * (((lam * a₁) ^ 2) ^ m / (k ! : ℝ)) +
        θ₂ * (((lam * a₂) ^ 2) ^ m / (k ! : ℝ)) by ring]
  · simp

private def coshLinearCoeff {H : Type*} [NormedAddCommGroup H] (lam d : ℝ) (x : H) : ℝ :=
  if ‖x‖ = 0 ∨ d = 0 then 0
  else (Real.sinh (lam * ‖x‖) / ‖x‖) * (Real.sinh (lam * d) / d)

private lemma cosh_mul_norm_add_le_cosh_mul_exp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H} {lam d : ℝ} (hy : ‖y‖ ≤ d) :
    Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * Real.exp (lam ^ 2 * d ^ 2 / 2) +
        coshLinearCoeff lam d x * ⟪x, y⟫_ℝ := by
  have hd_nonneg : 0 ≤ d := (norm_nonneg y).trans hy
  have h_cosh_le : Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * Real.cosh (lam * d) + coshLinearCoeff lam d x * ⟪x, y⟫_ℝ := by
    by_cases hx0 : ‖x‖ = 0
    · have hx_eq : x = 0 := norm_eq_zero.mp hx0
      simp only [coshLinearCoeff, true_or, ↓reduceIte, hx_eq, zero_add, norm_zero, mul_zero,
        Real.cosh_zero, one_mul, inner_zero_left, add_zero]
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg y),
        abs_of_nonneg hd_nonneg]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg lam)
    · by_cases hd0 : d = 0
      · have hy0 : y = 0 := norm_le_zero_iff.mp (hd0 ▸ hy)
        simp [coshLinearCoeff, hd0, hy0]
      · have hr_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
        have hrd_pos : 0 < ‖x‖ * d := mul_pos hr_pos hd_pos
        set r := ‖x‖
        set c := ‖y‖
        set b := ⟪x, y⟫_ℝ
        have hb_abs : |b| ≤ r * d :=
          (abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy hr_pos.le)
        have hb_lo : -(r * d) ≤ b := (abs_le.mp hb_abs).1
        have hb_hi : b ≤ r * d := (abs_le.mp hb_abs).2
        set θ₁ : ℝ := (1 + b / (r * d)) / 2
        set θ₂ : ℝ := (1 - b / (r * d)) / 2
        have hθ₁ : 0 ≤ θ₁ := by
          have : -1 ≤ b / (r * d) := by rw [le_div_iff₀ hrd_pos]; linarith
          dsimp [θ₁]; linarith
        have hθ₂ : 0 ≤ θ₂ := by
          have : b / (r * d) ≤ 1 := by rw [div_le_iff₀ hrd_pos]; linarith
          dsimp [θ₂]; linarith
        have hθ : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; ring
        have hsq : ‖x + y‖ ^ 2 ≤ θ₁ * (r + d) ^ 2 + θ₂ * (r - d) ^ 2 := by
          have h_exp : ‖x + y‖ ^ 2 = r ^ 2 + 2 * b + c ^ 2 := norm_add_sq_real x y
          have h_rhs : θ₁ * (r + d) ^ 2 + θ₂ * (r - d) ^ 2 = r ^ 2 + d ^ 2 + 2 * b := by
            dsimp [θ₁, θ₂]; field_simp; ring
          have hc_sq : c ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg y), abs_of_nonneg hd_nonneg]; exact hy)
          linarith
        have h_main := cosh_le_convex_comb_of_sq_le hθ₁ hθ₂ hθ hsq lam
        have h_trig : θ₁ * Real.cosh (lam * (r + d)) + θ₂ * Real.cosh (lam * (r - d)) =
            Real.cosh (lam * r) * Real.cosh (lam * d) +
              ((Real.sinh (lam * r) / r) * (Real.sinh (lam * d) / d)) * b := by
          have h_add : Real.cosh (lam * (r + d)) =
              Real.cosh (lam * r) * Real.cosh (lam * d) +
                Real.sinh (lam * r) * Real.sinh (lam * d) := by rw [mul_add, Real.cosh_add]
          have h_sub : Real.cosh (lam * (r - d)) =
              Real.cosh (lam * r) * Real.cosh (lam * d) -
                Real.sinh (lam * r) * Real.sinh (lam * d) := by rw [mul_sub, Real.cosh_sub]
          rw [h_add, h_sub]
          dsimp [θ₁, θ₂]
          field_simp [hr_pos.ne', hd_pos.ne']
          ring
        have h_coeff : coshLinearCoeff lam d x =
            (Real.sinh (lam * r) / r) * (Real.sinh (lam * d) / d) := by
          simp [coshLinearCoeff, hx0, hd0, r]
        rw [h_coeff]
        exact h_main.trans_eq h_trig
  refine h_cosh_le.trans ?_
  have h1 : Real.cosh (lam * d) ≤ Real.exp (lam ^ 2 * d ^ 2 / 2) := by
    refine (cosh_le_exp_sq_div_two (lam * d)).trans_eq ?_
    congr 1; ring
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.cosh_pos (lam * ‖x‖)).le
  linarith

end PointwiseCosh

/-! ### 2. Sequential Without-Replacement Hilbert Martingale on Injective Tuples -/

section InjTuplesMartingale

private noncomputable def injTuples {α : Type*} (A : Finset α) (s : ℕ) : Finset (Fin s → α) := by
  classical
  exact (Fintype.piFinset fun _ : Fin s ↦ A).filter Function.Injective

private lemma mem_injTuples {α : Type*} {A : Finset α} {s : ℕ} {k : Fin s → α} :
    k ∈ injTuples A s ↔ Function.Injective k ∧ ∀ i : Fin s, k i ∈ A := by
  classical
  simp [injTuples, Fintype.mem_piFinset, and_comm]

private noncomputable def remSet {α : Type*} (A : Finset α) {j : ℕ} (k : Fin j → α) :
    Finset α := by
  classical
  exact A \ Finset.univ.image k

private lemma card_remSet {α : Type*} {A : Finset α} {j : ℕ} {k : Fin j → α}
    (hk : k ∈ injTuples A j) : #(remSet A k) = #A - j := by
  classical
  obtain ⟨hk_inj, hk_mem⟩ := mem_injTuples.mp hk
  have himg_sub : Finset.univ.image k ⊆ A := fun u hu ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hk_mem i
  have himg_card : #(Finset.univ.image k) = j := by
    rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin]
  rw [remSet, Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, himg_card]

private lemma sum_injTuples_snoc {α : Type*} (A : Finset α) (j : ℕ)
    (g : (Fin (j + 1) → α) → ℝ) :
    ∑ k ∈ injTuples A (j + 1), g k =
      ∑ k' ∈ injTuples A j, ∑ u ∈ remSet A k', g (Fin.snoc k' u) := by
  classical
  have hsig : ∑ k' ∈ injTuples A j, ∑ u ∈ remSet A k', g (Fin.snoc k' u) =
      ∑ p ∈ (injTuples A j).sigma (fun k' ↦ remSet A k'), g (Fin.snoc p.1 p.2) :=
    Finset.sum_sigma' (injTuples A j) (fun k' ↦ remSet A k') (fun k' u ↦ g (Fin.snoc k' u))
  rw [hsig]
  refine Finset.sum_bij (fun k _ ↦ ⟨Fin.init k, k (Fin.last j)⟩)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun k _ ↦ ?_)
  · obtain ⟨hk_inj, hk_mem⟩ := mem_injTuples.mp hk
    refine Finset.mem_sigma.mpr ⟨mem_injTuples.mpr ⟨?_, fun i ↦ hk_mem i.castSucc⟩, ?_⟩
    · exact hk_inj.comp (Fin.castSucc_injective j)
    · rw [remSet, Finset.mem_sdiff]
      refine ⟨hk_mem (Fin.last j), fun himg ↦ ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
      have hne : i.castSucc ≠ Fin.last j := Fin.castSucc_ne_last i
      exact hne (hk_inj hi)
  · have hinit : Fin.init k₁ = Fin.init k₂ := congrArg Sigma.fst heq
    have hlast : k₁ (Fin.last j) = k₂ (Fin.last j) := by
      simpa using eq_of_heq (Sigma.ext_iff.mp heq).2
    ext i
    refine Fin.lastCases hlast (fun m ↦ congrFun hinit m) i
  · rcases Finset.mem_sigma.mp hp with ⟨hk', hu⟩
    obtain ⟨hk'_inj, hk'_mem⟩ := mem_injTuples.mp hk'
    rw [remSet, Finset.mem_sdiff] at hu
    refine ⟨Fin.snoc p.1 p.2, mem_injTuples.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i₁ i₂ hij
      revert hij
      refine Fin.lastCases ?_ (fun m₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun m₂ ↦ ?_) i₂
      · intro _; rfl
      · intro h
        rw [Fin.snoc_last, Fin.snoc_castSucc] at h
        exfalso
        exact hu.2 (Finset.mem_image.mpr ⟨m₂, Finset.mem_univ m₂, h.symm⟩)
      · intro h
        rw [Fin.snoc_castSucc, Fin.snoc_last] at h
        exfalso
        exact hu.2 (Finset.mem_image.mpr ⟨m₁, Finset.mem_univ m₁, h⟩)
      · intro h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
        exact congrArg Fin.castSucc (hk'_inj h)
    · intro i
      refine Fin.lastCases ?_ (fun m ↦ ?_) i
      · rw [Fin.snoc_last]; exact hu.1
      · rw [Fin.snoc_castSucc]; exact hk'_mem m
    · rcases p with ⟨k', u⟩
      refine Sigma.ext ?_ ?_
      · simp
      · simp
  · congr 1
    exact (Fin.snoc_init_self k).symm

private lemma card_injTuples {α : Type*} (A : Finset α) (s : ℕ) :
    #(injTuples A s) = (#A).descFactorial s := by
  classical
  induction s with
  | zero =>
    have h1 : injTuples A 0 = {Fin.elim0} := by
      ext k
      rw [Finset.mem_singleton, mem_injTuples]
      exact ⟨fun _ ↦ Subsingleton.elim k Fin.elim0,
        fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    simp [h1]
  | succ s ih =>
    have hsum : (#(injTuples A (s + 1)) : ℝ) =
        ∑ k' ∈ injTuples A s, (#(remSet A k') : ℝ) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        sum_injTuples_snoc A s (fun _ ↦ (1 : ℝ))
    have hnat : #(injTuples A (s + 1)) = ∑ k' ∈ injTuples A s, #(remSet A k') := by
      exact_mod_cast hsum
    rw [hnat]
    have hconst : ∀ k' ∈ injTuples A s, #(remSet A k') = #A - s :=
      fun k' hk' ↦ card_remSet hk'
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ih]
    rcases le_or_gt s #A with hsN | hsN
    · rw [Nat.descFactorial_succ, mul_comm]
    · have h0 : (#A).descFactorial s = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hsN
      have h1 : (#A).descFactorial (s + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, h1, zero_mul]

private noncomputable def resSum {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Finset α) (f : α → H) {j : ℕ} (k : Fin j → α) : H :=
  (∑ i : Fin j, f (k i)) - (j : ℝ) • ((#A : ℝ)⁻¹ • ∑ a ∈ A, f a)

private noncomputable def remAvg {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Finset α) (f : α → H) {j : ℕ} (k : Fin j → α) : H :=
  ((#A : ℝ) - (j : ℝ))⁻¹ • ∑ v ∈ remSet A k, f v

private noncomputable def martingaleVal {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Finset α) (f : α → H) {j : ℕ} (k : Fin j → α) : H :=
  ((#A : ℝ) - (j : ℝ))⁻¹ • resSum A f k

private lemma sum_remSet_sub_remAvg {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : Finset α} {f : α → H} {j : ℕ} {k : Fin j → α}
    (hk : k ∈ injTuples A j) (hj : j < #A) :
    ∑ u ∈ remSet A k, (f u - remAvg A f k) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_remSet hk]
  have hcast : ((#A - j : ℕ) : ℝ) = (#A : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub hj.le]
  have hne : (#A : ℝ) - (j : ℝ) ≠ 0 := by
    have : (j : ℝ) < (#A : ℝ) := by exact_mod_cast hj
    linarith
  rw [remAvg, ← Nat.cast_smul_eq_nsmul ℝ, hcast, smul_smul, mul_inv_cancel₀ hne, one_smul,
    sub_self]

private lemma norm_sub_remAvg_le {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : Finset α} {f : α → H} {γ : ℝ}
    (hf : ∀ u ∈ A, ‖f u‖ ≤ γ) {j : ℕ} {k : Fin j → α}
    (hk : k ∈ injTuples A j) (hj : j < #A) {u : α} (hu : u ∈ remSet A k) :
    ‖f u - remAvg A f k‖ ≤ 2 * γ := by
  classical
  have huA : u ∈ A := (Finset.mem_sdiff.mp (show u ∈ A \ Finset.univ.image k from hu)).1
  have hcard : #(remSet A k) = #A - j := card_remSet hk
  have hcast : ((#A - j : ℕ) : ℝ) = (#A : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub hj.le]
  have hpos : (0 : ℝ) < (#A : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (#A : ℝ) := by exact_mod_cast hj
    linarith
  have hsum_norm : ‖∑ v ∈ remSet A k, f v‖ ≤ ((#A : ℝ) - (j : ℝ)) * γ := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ v ∈ remSet A k, ‖f v‖ ≤ γ := fun v hv ↦
      hf v (Finset.mem_sdiff.mp (show v ∈ A \ Finset.univ.image k from hv)).1
    calc ∑ v ∈ remSet A k, ‖f v‖
        ≤ ∑ _v ∈ remSet A k, γ := Finset.sum_le_sum hterm
      _ = (#(remSet A k) : ℝ) * γ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((#A : ℝ) - (j : ℝ)) * γ := by rw [hcard, hcast]
  have hrem_norm : ‖remAvg A f k‖ ≤ γ := by
    rw [remAvg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc ((#A : ℝ) - (j : ℝ))⁻¹ * ‖∑ v ∈ remSet A k, f v‖
        ≤ ((#A : ℝ) - (j : ℝ))⁻¹ * (((#A : ℝ) - (j : ℝ)) * γ) :=
          mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hpos.le)
      _ = γ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  calc ‖f u - remAvg A f k‖
      ≤ ‖f u‖ + ‖remAvg A f k‖ := norm_sub_le _ _
    _ ≤ γ + γ := add_le_add (hf u huA) hrem_norm
    _ = 2 * γ := by ring

private lemma martingaleVal_snoc {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : Finset α} {f : α → H} {j : ℕ} {k : Fin j → α}
    (hk : k ∈ injTuples A j) (hj1 : j + 1 < #A) (u : α) :
    martingaleVal A f (Fin.snoc k u) =
      martingaleVal A f k +
        ((#A : ℝ) - ((j + 1 : ℕ) : ℝ))⁻¹ • (f u - remAvg A f k) := by
  classical
  obtain ⟨hk_inj, hk_mem⟩ := mem_injTuples.mp hk
  have hj : j < #A := by omega
  have ha_ne : (#A : ℝ) - (j : ℝ) ≠ 0 := by
    have : (j : ℝ) < (#A : ℝ) := by exact_mod_cast hj
    linarith
  have hb_ne : (#A : ℝ) - ((j + 1 : ℕ) : ℝ) ≠ 0 := by
    have : ((j + 1 : ℕ) : ℝ) < (#A : ℝ) := by exact_mod_cast hj1
    linarith
  have hN_ne : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set μ : H := (#A : ℝ)⁻¹ • ∑ a ∈ A, f a
  have himg_sub : Finset.univ.image k ⊆ A := fun v hv ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hk_mem i
  have hsum_split : ∑ v ∈ remSet A k, f v + ∑ i : Fin j, f (k i) = ∑ a ∈ A, f a := by
    have hdisj : Disjoint (remSet A k) (Finset.univ.image k) := by
      rw [remSet]
      exact disjoint_sdiff_self_left
    have hunion : remSet A k ∪ Finset.univ.image k = A := by
      rw [remSet]
      exact Finset.sdiff_union_of_subset himg_sub
    rw [← Finset.sum_image (f := f) (g := k) (fun i₁ _ i₂ _ h ↦ hk_inj h),
      ← Finset.sum_union hdisj, hunion]
  have hsum_rem : ∑ v ∈ remSet A k, f v = (∑ a ∈ A, f a) - ∑ i : Fin j, f (k i) :=
    eq_sub_of_add_eq hsum_split
  have hsum_A : ∑ a ∈ A, f a = (#A : ℝ) • μ := by
    dsimp [μ]
    rw [smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  have hrem_eq : ∑ v ∈ remSet A k, f v =
      ((#A : ℝ) - (j : ℝ)) • μ - resSum A f k := by
    rw [hsum_rem, hsum_A, resSum, sub_smul]
    abel
  have hremAvg_eq : remAvg A f k = μ - martingaleVal A f k := by
    rw [remAvg, hrem_eq, smul_sub, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, martingaleVal]
  have hres_snoc : resSum A f (Fin.snoc k u) = resSum A f k + (f u - μ) := by
    rw [resSum, resSum, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    push_cast
    rw [add_smul, one_smul]
    abel
  rw [martingaleVal, martingaleVal, hres_snoc, hremAvg_eq]
  have hcoeff : ((#A : ℝ) - (j : ℝ))⁻¹ +
      ((#A : ℝ) - ((j + 1 : ℕ) : ℝ))⁻¹ * ((#A : ℝ) - (j : ℝ))⁻¹ =
      ((#A : ℝ) - ((j + 1 : ℕ) : ℝ))⁻¹ := by
    have h1 : (#A : ℝ) - ((j + 1 : ℕ) : ℝ) = (#A : ℝ) - (j : ℝ) - 1 := by push_cast; ring
    have hb_ne' : (#A : ℝ) - (j : ℝ) - 1 ≠ 0 := fun h ↦ hb_ne (by rw [h1]; exact h)
    rw [h1]
    field_simp [ha_ne, hb_ne']
    ring
  calc ((#A : ℝ) - ((j + 1 : ℕ) : ℝ))⁻¹ • (resSum A f k + (f u - μ))
      = ((#A : ℝ) - ((j + 1 : ℕ) : ℝ))⁻¹ • resSum A f k +
          ((#A : ℝ) - ((j + 1 : ℕ) : ℝ))⁻¹ • (f u - μ) := smul_add _ _ _
    _ = (((#A : ℝ) - (j : ℝ))⁻¹ +
          ((#A : ℝ) - ((j + 1 : ℕ) : ℝ))⁻¹ * ((#A : ℝ) - (j : ℝ))⁻¹) • resSum A f k +
          ((#A : ℝ) - ((j + 1 : ℕ) : ℝ))⁻¹ • (f u - μ) := by rw [hcoeff]
    _ = ((#A : ℝ) - (j : ℝ))⁻¹ • resSum A f k +
          ((#A : ℝ) - ((j + 1 : ℕ) : ℝ))⁻¹ •
            (f u - (μ - ((#A : ℝ) - (j : ℝ))⁻¹ • resSum A f k)) := by
          simp only [add_smul, smul_sub, ← smul_smul]
          module

private lemma injTuples_hilbert_cosh_le_ico {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : Finset α} {s : ℕ} (hs : s < #A) {f : α → H} {γ : ℝ}
    (hf : ∀ u ∈ A, ‖f u‖ ≤ γ) (lam : ℝ) :
    (∑ k ∈ injTuples A s, Real.cosh (lam * ‖martingaleVal A f k‖)) /
        (#(injTuples A s) : ℝ) ≤
      Real.exp (2 * lam ^ 2 * γ ^ 2 *
        ∑ m ∈ Finset.Ico (#A - s) #A, (1 : ℝ) / (m : ℝ) ^ 2) := by
  induction s with
  | zero =>
    have h0 : injTuples A 0 = {Fin.elim0} := by
      ext k
      rw [Finset.mem_singleton, mem_injTuples]
      exact ⟨fun _ ↦ Subsingleton.elim k Fin.elim0,
        fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    rw [h0]
    simp [martingaleVal, resSum]
  | succ s ih =>
    have hs_lt : s < #A := by omega
    have hcard_pos : (0 : ℝ) < (#(injTuples A s) : ℝ) := by
      rw [card_injTuples]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs_lt.le)
    have hcard_succ_pos : (0 : ℝ) < (#(injTuples A (s + 1)) : ℝ) := by
      rw [card_injTuples]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs.le)
    have hcard_rel : (#(injTuples A (s + 1)) : ℝ) =
        ((#A : ℝ) - (s : ℝ)) * (#(injTuples A s) : ℝ) := by
      rw [card_injTuples, card_injTuples, Nat.descFactorial_succ, mul_comm, Nat.cast_mul,
        Nat.cast_sub hs_lt.le]
      ring
    set b : ℝ := (#A : ℝ) - ((s + 1 : ℕ) : ℝ)
    have hb_pos : 0 < b := by
      have : ((s + 1 : ℕ) : ℝ) < (#A : ℝ) := by exact_mod_cast hs
      dsimp [b]; linarith
    set d : ℝ := 2 * γ / b
    have hstep_sum :
        ∑ k ∈ injTuples A (s + 1), Real.cosh (lam * ‖martingaleVal A f k‖) ≤
          ((#A : ℝ) - (s : ℝ)) * Real.exp (lam ^ 2 * d ^ 2 / 2) *
            ∑ k' ∈ injTuples A s, Real.cosh (lam * ‖martingaleVal A f k'‖) := by
      rw [sum_injTuples_snoc]
      calc ∑ k' ∈ injTuples A s,
              ∑ u ∈ remSet A k', Real.cosh (lam * ‖martingaleVal A f (Fin.snoc k' u)‖)
        _ ≤ ∑ k' ∈ injTuples A s,
              ∑ u ∈ remSet A k',
                (Real.cosh (lam * ‖martingaleVal A f k'‖) * Real.exp (lam ^ 2 * d ^ 2 / 2) +
                  coshLinearCoeff lam d (martingaleVal A f k') *
                    ⟪martingaleVal A f k', b⁻¹ • (f u - remAvg A f k')⟫_ℝ) := by
            refine Finset.sum_le_sum fun k' hk' ↦ Finset.sum_le_sum fun u hu ↦ ?_
            rw [martingaleVal_snoc hk' hs u]
            refine cosh_mul_norm_add_le_cosh_mul_exp ?_
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
            calc b⁻¹ * ‖f u - remAvg A f k'‖
                ≤ b⁻¹ * (2 * γ) := mul_le_mul_of_nonneg_left
                    (norm_sub_remAvg_le hf hk' hs_lt hu) (inv_nonneg.mpr hb_pos.le)
              _ = d := by dsimp [d]; ring
        _ = ∑ k' ∈ injTuples A s,
              (((#A : ℝ) - (s : ℝ)) *
                Real.cosh (lam * ‖martingaleVal A f k'‖) * Real.exp (lam ^ 2 * d ^ 2 / 2)) := by
            refine Finset.sum_congr rfl fun k' hk' ↦ ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, card_remSet hk', nsmul_eq_mul,
              Nat.cast_sub hs_lt.le]
            have hlin : ∑ u ∈ remSet A k',
                coshLinearCoeff lam d (martingaleVal A f k') *
                  ⟪martingaleVal A f k', b⁻¹ • (f u - remAvg A f k')⟫_ℝ = 0 := by
              rw [← Finset.mul_sum, ← inner_sum, ← Finset.smul_sum,
                sum_remSet_sub_remAvg hk' hs_lt, smul_zero, inner_zero_right, mul_zero]
            rw [hlin, add_zero]
            ring
        _ = ((#A : ℝ) - (s : ℝ)) * Real.exp (lam ^ 2 * d ^ 2 / 2) *
              ∑ k' ∈ injTuples A s, Real.cosh (lam * ‖martingaleVal A f k'‖) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' _ ↦ by ring
    have ha_pos : (0 : ℝ) < (#A : ℝ) - (s : ℝ) := by
      have : (s : ℝ) < (#A : ℝ) := by exact_mod_cast hs_lt
      linarith
    have hdiv_le :
        (∑ k ∈ injTuples A (s + 1), Real.cosh (lam * ‖martingaleVal A f k‖)) /
            (#(injTuples A (s + 1)) : ℝ) ≤
          Real.exp (lam ^ 2 * d ^ 2 / 2) *
            ((∑ k' ∈ injTuples A s, Real.cosh (lam * ‖martingaleVal A f k'‖)) /
              (#(injTuples A s) : ℝ)) := by
      rw [div_le_iff₀ hcard_succ_pos]
      refine hstep_sum.trans_eq ?_
      rw [hcard_rel]
      field_simp [hcard_pos.ne']
    have hih := ih hs_lt
    refine hdiv_le.trans ?_
    refine (mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    have hIco_eq : Finset.Ico (#A - (s + 1)) #A =
        insert (#A - (s + 1)) (Finset.Ico (#A - s) #A) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hIco_sum : ∑ m ∈ Finset.Ico (#A - (s + 1)) #A, (1 : ℝ) / (m : ℝ) ^ 2 =
        (1 : ℝ) / ((#A - (s + 1) : ℕ) : ℝ) ^ 2 +
          ∑ m ∈ Finset.Ico (#A - s) #A, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [hIco_eq, Finset.sum_insert (by simp; omega)]
    have hb_eq : ((#A - (s + 1) : ℕ) : ℝ) = b := by
      rw [Nat.cast_sub hs.le]
    rw [hIco_sum, hb_eq]
    dsimp [d]
    rw [div_pow]
    ring

private lemma injTuples_hilbert_cosh_le {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : Finset α} {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ #A)
    {f : α → H} {γ : ℝ} (hf : ∀ u ∈ A, ‖f u‖ ≤ γ) (t : ℝ) :
    (∑ k ∈ injTuples A s, Real.cosh (t * ‖resSum A f k‖)) / (#(injTuples A s) : ℝ) ≤
      Real.exp (2 * t ^ 2 * γ ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ))) := by
  classical
  rcases eq_or_lt_of_le hsN with rfl | hslt
  · have hA_pos : 0 < #A := hs1
    have hA_ne : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
    have hzero : ∀ k ∈ injTuples A #A, resSum A f k = 0 := fun k hk ↦ by
      obtain ⟨hk_inj, hk_mem⟩ := mem_injTuples.mp hk
      have himg : Finset.univ.image k = A := by
        refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact hk_mem i
        · rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin]
      rw [resSum, ← Finset.sum_image (f := f) (g := k) (fun i₁ _ i₂ _ h ↦ hk_inj h), himg,
        smul_smul, mul_inv_cancel₀ hA_ne, one_smul, sub_self]
    have hcard_pos : (0 : ℝ) < (#(injTuples A #A) : ℝ) := by
      rw [card_injTuples]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le_rfl)
    have hconst : ∀ k ∈ injTuples A #A, Real.cosh (t * ‖resSum A f k‖) = 1 := fun k hk ↦ by
      simp [hzero k hk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self hcard_pos.ne']
    have hfac : 0 ≤ 1 - ((#A : ℝ) - 1) / (#A : ℝ) := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hA_pos)]
      linarith
    have hnn : 0 ≤ 2 * t ^ 2 * γ ^ 2 * (#A : ℝ) * (1 - ((#A : ℝ) - 1) / (#A : ℝ)) := by
      positivity
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp _ := Real.exp_le_exp.mpr hnn
  · have hdiff_pos : 0 < (#A : ℝ) - (s : ℝ) := by
      have : (s : ℝ) < (#A : ℝ) := by exact_mod_cast hslt
      linarith
    set lam : ℝ := ((#A : ℝ) - (s : ℝ)) * t
    have hmgf := injTuples_hilbert_cosh_le_ico hslt hf lam
    have harg : ∀ k : Fin s → α,
        t * ‖resSum A f k‖ = lam * ‖martingaleVal A f k‖ := fun k ↦ by
      rw [martingaleVal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdiff_pos.le)]
      dsimp [lam]
      field_simp [hdiff_pos.ne']
    have htele := serfling_sum_inv_sq_le hs1 hslt
    have hgamma_nn : 0 ≤ γ := by
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne
      exact (norm_nonneg (f u)).trans (hf u hu)
    have hlam_eq : 2 * lam ^ 2 * γ ^ 2 *
          ∑ m ∈ Finset.Ico (#A - s) #A, (1 : ℝ) / (m : ℝ) ^ 2 =
        2 * t ^ 2 * γ ^ 2 *
          (((#A : ℝ) - (s : ℝ)) ^ 2 *
            ∑ m ∈ Finset.Ico (#A - s) #A, (1 : ℝ) / (m : ℝ) ^ 2) := by
      dsimp [lam]; ring
    have hexp_le : 2 * lam ^ 2 * γ ^ 2 *
          ∑ m ∈ Finset.Ico (#A - s) #A, (1 : ℝ) / (m : ℝ) ^ 2 ≤
        2 * t ^ 2 * γ ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ)) := by
      rw [hlam_eq]
      have hnn : 0 ≤ 2 * t ^ 2 * γ ^ 2 := by positivity
      calc 2 * t ^ 2 * γ ^ 2 *
              (((#A : ℝ) - (s : ℝ)) ^ 2 *
                ∑ m ∈ Finset.Ico (#A - s) #A, (1 : ℝ) / (m : ℝ) ^ 2)
          ≤ 2 * t ^ 2 * γ ^ 2 * ((s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ))) :=
            mul_le_mul_of_nonneg_left htele hnn
        _ = 2 * t ^ 2 * γ ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ)) := by ring
    refine le_trans (le_of_eq ?_) (hmgf.trans (Real.exp_le_exp.mpr hexp_le))
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [harg k]

private lemma injTuples_card_fiber {α : Type*} [DecidableEq α] {A : Finset α} {s : ℕ}
    {Q : Finset α} (hQ : Q ∈ A.powersetCard s) :
    #((injTuples A s).filter (fun k ↦ Finset.univ.image k = Q)) = s.factorial := by
  rcases Finset.mem_powersetCard.mp hQ with ⟨hQA, hQc⟩
  let e : {k : Fin s → α // k ∈ (injTuples A s).filter (fun k ↦ Finset.univ.image k = Q)} ≃
      (Fin s ↪ Q) :=
    { toFun := fun ⟨k, hk⟩ ↦
        ⟨fun i ↦ ⟨k i, by
          have himg : Finset.univ.image k = Q := (Finset.mem_filter.mp hk).2
          rw [← himg]
          exact Finset.mem_image_of_mem k (Finset.mem_univ i)⟩,
        fun i j hij ↦ (mem_injTuples.mp (Finset.mem_filter.mp hk).1).1 (congrArg Subtype.val hij)⟩
      invFun := fun f ↦
        ⟨fun i ↦ (f i).val, Finset.mem_filter.mpr ⟨mem_injTuples.mpr
          ⟨fun i j hij ↦ f.injective (Subtype.ext hij), fun i ↦ hQA (f i).property⟩, by
          refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
            exact (f i).property
          · rw [Finset.card_image_of_injective _ (fun i j hij ↦ f.injective (Subtype.ext hij)),
              Finset.card_fin, hQc]⟩⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Function.Embedding.ext fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe, hQc,
    Fintype.card_fin, Nat.descFactorial_self]

private lemma map_image_uniformOn_injTuples {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (A : Finset α) (s : ℕ) (_hsN : s ≤ #A) :
    (uniformOn (injTuples A s : Set (Fin s → α))).map
        (fun k : Fin s → α ↦ by classical exact Finset.univ.image k) =
      uniformOn (A.powersetCard s : Set (Finset α)) := by
  classical
  let f : (Fin s → α) → Finset α := fun k ↦ Finset.univ.image k
  have hmaps : ∀ k ∈ injTuples A s, f k ∈ A.powersetCard s := fun k hk ↦ by
    obtain ⟨hk_inj, hk_mem⟩ := mem_injTuples.mp hk
    exact Finset.mem_powersetCard.mpr ⟨fun u hu ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact hk_mem i, by rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin]⟩
  have hcard_filter : ∀ (T : Finset (Finset α)), T ⊆ A.powersetCard s →
      #((injTuples A s).filter (fun k ↦ f k ∈ T)) = s.factorial * #T := fun T hTA ↦ by
    have hsum := Finset.sum_fiberwise_of_maps_to (s := (injTuples A s).filter (fun k ↦ f k ∈ T))
      (t := T) (g := f) (fun k hk ↦ (Finset.mem_filter.mp hk).2) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    rw [← hsum]
    have hfib : ∀ Q ∈ T,
        #(((injTuples A s).filter (fun k ↦ f k ∈ T)).filter (fun k ↦ f k = Q)) =
          s.factorial := fun Q hQ ↦ by
      have hflt : ((injTuples A s).filter (fun k ↦ f k ∈ T)).filter (fun k ↦ f k = Q) =
          (injTuples A s).filter (fun k ↦ f k = Q) := by
        ext k
        simp only [Finset.mem_filter, and_assoc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, h3 ▸ hQ, h3⟩⟩
      rw [hflt]
      exact injTuples_card_fiber (hTA hQ)
    calc ∑ Q ∈ T, #(((injTuples A s).filter (fun k ↦ f k ∈ T)).filter (fun k ↦ f k = Q))
        = ∑ _Q ∈ T, s.factorial := Finset.sum_congr rfl hfib
      _ = #T * s.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ = s.factorial * #T := mul_comm _ _
  have hcard_total : #(injTuples A s) = s.factorial * #(A.powersetCard s) := by
    have hflt : (injTuples A s).filter (fun k ↦ f k ∈ A.powersetCard s) = injTuples A s :=
      Finset.filter_true_of_mem hmaps
    rw [← hflt]
    exact hcard_filter (A.powersetCard s) Finset.Subset.rfl
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply_of_aemeasurable (Set.aemeasurable_uniformOn _ _) hT,
    ← uniformOn_inter_self (injTuples A s).finite_toSet,
    ← uniformOn_inter_self (A.powersetCard s).finite_toSet]
  let T' : Finset (Finset α) := (A.powersetCard s).filter fun Q ↦ Q ∈ T
  have h1 : (injTuples A s : Set (Fin s → α)) ∩ f ⁻¹' T =
      (((injTuples A s).filter fun k ↦ f k ∈ T' : Finset (Fin s → α)) : Set (Fin s → α)) := by
    ext k
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage, Finset.mem_filter, T']
    exact ⟨fun ⟨hk, hfk⟩ ↦ ⟨hk, hmaps k hk, hfk⟩, fun ⟨hk, _, hfk⟩ ↦ ⟨hk, hfk⟩⟩
  have h2 : (A.powersetCard s : Set (Finset α)) ∩ T = (T' : Set (Finset α)) := by
    ext Q; simp [T']
  rw [h1, h2, uniformOn_apply_finset, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    hcard_filter T' (Finset.filter_subset _ _), hcard_total, Nat.cast_mul, Nat.cast_mul]
  have hfac_ne : (s.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hfac_top : (s.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hfac_ne) (Or.inl hfac_top),
    mul_assoc (s.factorial : ℝ≥0∞)⁻¹ _ _,
    mul_left_comm (#(A.powersetCard s) : ℝ≥0∞)⁻¹ (s.factorial : ℝ≥0∞) _,
    ← mul_assoc (s.factorial : ℝ≥0∞)⁻¹ (s.factorial : ℝ≥0∞) _,
    ENNReal.inv_mul_cancel hfac_ne hfac_top, one_mul]

end InjTuplesMartingale

/-! ### 3. Hilbert-Space Without-Replacement Concentration on `powersetCard` -/

section UniformSubsetHilbert

variable {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

/-- **Hyperbolic cosine MGF bound for Hilbert-space sampling without replacement** on
`uniformOn (A.powersetCard s)`: for `1 ≤ s ≤ #A` and `‖f u‖ ≤ γ` on `A`,
`∫ Q, cosh (t * ‖∑ u ∈ Q, f u - s • μ‖) ≤ exp (2 * t^2 * γ^2 * s * (1 - (s - 1) / #A))`. -/
theorem powersetCard_hilbert_cosh_le {A : Finset α} {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ #A)
    {f : α → H} {γ : ℝ} (hf : ∀ u ∈ A, ‖f u‖ ≤ γ) (t : ℝ) :
    ∫ Q : Finset α,
        Real.cosh (t * ‖(∑ u ∈ Q, f u) - (s : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u)‖)
        ∂(uniformOn (A.powersetCard s : Set (Finset α))) ≤
      Real.exp (2 * t ^ 2 * γ ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ))) := by
  classical
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hmap := map_image_uniformOn_injTuples A s hsN
  let g : Finset α → ℝ := fun Q ↦
    Real.cosh (t * ‖(∑ u ∈ Q, f u) - (s : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u)‖)
  have hint_map : Integrable g ((uniformOn (injTuples A s : Set (Fin s → α))).map
      (fun k : Fin s → α ↦ Finset.univ.image k)) := by
    rw [hmap]
    exact Set.integrable_uniformOn _ _
  have h1 := integral_map (Set.aemeasurable_uniformOn (injTuples A s : Set (Fin s → α))
    (fun k : Fin s → α ↦ Finset.univ.image k)) hint_map.aestronglyMeasurable
  rw [hmap, Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset] at h1
  simp only [smul_eq_mul, inv_mul_eq_div] at h1
  change ∫ Q, g Q ∂(uniformOn (A.powersetCard s : Set (Finset α))) ≤ _
  rw [Finset.integral_uniformOn_finset]
  simp only [smul_eq_mul, inv_mul_eq_div]
  rw [h1]
  have hsum :
      ∑ k ∈ injTuples A s, g (Finset.univ.image k) =
        ∑ k ∈ injTuples A s, Real.cosh (t * ‖resSum A f k‖) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk_inj, _⟩ := mem_injTuples.mp hk
    dsimp [g, resSum]
    rw [Finset.sum_image (fun i _ j _ h ↦ hk_inj h)]
  rw [hsum]
  exact injTuples_hilbert_cosh_le hs1 hsN hf t

private lemma isProbabilityMeasure_uniformOn_powersetCard {A : Finset α} {s : ℕ}
    (hsN : s ≤ #A) :
    IsProbabilityMeasure (uniformOn (A.powersetCard s : Set (Finset α))) := by
  have hne : (A.powersetCard s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hsN
  exact isProbabilityMeasure_uniformOn (A.powersetCard s).finite_toSet hne

private lemma measureReal_norm_sub_ge_le_of_cosh_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {V r : ℝ}
    (hV : 0 < V) (hr : 0 ≤ r)
    (hZ_int : ∀ t : ℝ, Integrable (fun ω ↦ Real.cosh (t * Z ω)) P)
    (hZ_cosh : ∀ t : ℝ, ∫ ω, Real.cosh (t * Z ω) ∂P ≤ Real.exp (t ^ 2 * V / 2)) :
    P.real {ω | r ≤ Z ω} ≤ 2 * Real.exp (-r ^ 2 / (2 * V)) := by
  set t : ℝ := r / V
  have ht : 0 ≤ t := div_nonneg hr hV.le
  have h_sub : {ω | r ≤ Z ω} ⊆
      {ω | Real.exp (t * r) ≤ 2 * Real.cosh (t * Z ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : Real.exp (t * r) ≤ Real.exp (t * Z ω) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
    have h2 : Real.exp (t * Z ω) ≤ 2 * Real.cosh (t * Z ω) := by
      rw [Real.cosh_eq]
      linarith [(Real.exp_pos (-(t * Z ω))).le]
    exact h1.trans h2
  have h_markov :
      Real.exp (t * r) * P.real {ω | r ≤ Z ω} ≤ ∫ ω, 2 * Real.cosh (t * Z ω) ∂P := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono h_sub)
      (Real.exp_pos (t * r)).le).trans ?_
    exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      ((hZ_int t).const_mul 2) (Real.exp (t * r))
  have h_int_le : ∫ ω, 2 * Real.cosh (t * Z ω) ∂P ≤ 2 * Real.exp (t ^ 2 * V / 2) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hZ_cosh t) (by norm_num)
  have h_comb : P.real {ω | r ≤ Z ω} ≤ (2 * Real.exp (t ^ 2 * V / 2)) / Real.exp (t * r) :=
    (le_div_iff₀' (Real.exp_pos (t * r))).mpr (h_markov.trans h_int_le)
  refine h_comb.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  dsimp [t]
  field_simp [hV.ne']
  ring

/-- **Schneider's Hilbert-space without-replacement concentration inequality** on
`uniformOn (A.powersetCard s)` (weak `r ≤ ‖...‖` threshold): for `1 ≤ s ≤ #A`, `r ≥ 0`, and
`‖f u‖ ≤ γ` on `A`,
`(uniformOn (A.powersetCard s)).real {Q | r ≤ ‖∑ u ∈ Q, f u - s • μ‖} ≤`
`2 * exp (-r ^ 2 / (8 * γ ^ 2 * s * (1 - (s - 1) / #A)))`. -/
theorem powersetCard_hilbert_tail {A : Finset α} {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ #A)
    {f : α → H} {γ r : ℝ} (hf : ∀ u ∈ A, ‖f u‖ ≤ γ) (hr : 0 ≤ r) :
    (uniformOn (A.powersetCard s : Set (Finset α))).real
        {Q : Finset α | r ≤ ‖(∑ u ∈ Q, f u) - (s : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u)‖} ≤
      2 * Real.exp
        (-r ^ 2 / (8 * γ ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
  let _ := isProbabilityMeasure_uniformOn_powersetCard hsN
  have hfac_pos : 0 < 1 - ((s : ℝ) - 1) / (#A : ℝ) := by
    have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [sub_pos, div_lt_one hA_pos]
    have hsA : (s : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hsN
    linarith
  have hgamma_nn : 0 ≤ γ := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #A)
    exact (norm_nonneg (f u)).trans (hf u hu)
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hexp : 2 * Real.exp (-r ^ 2 / (8 * 0 ^ 2 * (s : ℝ) *
        (1 - ((s : ℝ) - 1) / (#A : ℝ)))) = 2 := by simp
    rw [hexp]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hgamma_nn (Ne.symm hγ0)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    set V : ℝ := 4 * γ ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ))
    have hV_pos : 0 < V := by positivity
    have htail := measureReal_norm_sub_ge_le_of_cosh_le
      (Z := fun Q : Finset α ↦ ‖(∑ u ∈ Q, f u) - (s : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u)‖)
      hV_pos hr (fun t ↦ Set.integrable_uniformOn _ _) (fun t ↦ by
        refine (powersetCard_hilbert_cosh_le hs1 hsN hf t).trans_eq ?_
        congr 1; dsimp [V]; ring)
    refine htail.trans_eq ?_
    congr 2; dsimp [V]; ring

/-- **Schneider's Hilbert-space without-replacement concentration inequality** on
`uniformOn (A.powersetCard s)` (strict `r < ‖...‖` threshold). -/
theorem powersetCard_hilbert_tail_lt {A : Finset α} {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ #A)
    {f : α → H} {γ r : ℝ} (hf : ∀ u ∈ A, ‖f u‖ ≤ γ) (hr : 0 ≤ r) :
    (uniformOn (A.powersetCard s : Set (Finset α))).real
        {Q : Finset α | r < ‖(∑ u ∈ Q, f u) - (s : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u)‖} ≤
      2 * Real.exp
        (-r ^ 2 / (8 * γ ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
  let _ := isProbabilityMeasure_uniformOn_powersetCard hsN
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr
    (le_of_lt (Set.mem_ofPred_eq.mp h))) (measure_ne_top _ _)).trans ?_
  exact powersetCard_hilbert_tail hs1 hsN hf hr

/-- **Empirical-mean Hilbert-space without-replacement concentration** on
`uniformOn (A.powersetCard s)`: for `1 ≤ s ≤ #A`, `r ≥ 0`, and `‖f u‖ ≤ γ` on `A`,
`P.real {Q | r ≤ ‖(s : ℝ)⁻¹ • ∑ u ∈ Q, f u - (#A : ℝ)⁻¹ • ∑ u ∈ A, f u‖} ≤`
`2 * exp (-s * r ^ 2 / (8 * γ ^ 2 * (1 - (s - 1) / #A)))`. -/
theorem powersetCard_hilbert_mean_tail {A : Finset α} {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ #A)
    {f : α → H} {γ r : ℝ} (hf : ∀ u ∈ A, ‖f u‖ ≤ γ) (hr : 0 ≤ r) :
    (uniformOn (A.powersetCard s : Set (Finset α))).real
        {Q : Finset α | r ≤ ‖(s : ℝ)⁻¹ • (∑ u ∈ Q, f u) - (#A : ℝ)⁻¹ • ∑ u ∈ A, f u‖} ≤
      2 * Real.exp
        (-(s : ℝ) * r ^ 2 / (8 * γ ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hset : {Q : Finset α | r ≤ ‖(s : ℝ)⁻¹ • (∑ u ∈ Q, f u) - (#A : ℝ)⁻¹ • ∑ u ∈ A, f u‖} =
      {Q : Finset α | (s : ℝ) * r ≤ ‖(∑ u ∈ Q, f u) - (s : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u)‖} := by
    ext Q
    simp only [Set.mem_ofPred_eq]
    have hnorm : ‖(∑ u ∈ Q, f u) - (s : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u)‖ =
        (s : ℝ) * ‖(s : ℝ)⁻¹ • (∑ u ∈ Q, f u) - (#A : ℝ)⁻¹ • ∑ u ∈ A, f u‖ := by
      have hid : (∑ u ∈ Q, f u) - (s : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u) =
          (s : ℝ) • ((s : ℝ)⁻¹ • (∑ u ∈ Q, f u) - (#A : ℝ)⁻¹ • ∑ u ∈ A, f u) := by
        rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      rw [hid, norm_smul, Real.norm_of_nonneg hs_pos.le]
    rw [hnorm]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hs_pos.le,
      fun h ↦ le_of_mul_le_mul_left h hs_pos⟩
  rw [hset]
  refine (powersetCard_hilbert_tail hs1 hsN hf (mul_nonneg hs_pos.le hr)).trans_eq ?_
  congr 2
  field_simp [hs_pos.ne']

end UniformSubsetHilbert

/-! ### 4. Bridge to `TauCeti.Probability.sampleWithoutReplacement` -/

section SampleWithoutReplacementHilbert

variable {κ H : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [MeasurableSpace κ] [MeasurableSingletonClass κ] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] in
private lemma injTuples_univ_coe {s : ℕ} :
    (injTuples (Finset.univ : Finset κ) s : Set (Fin s → κ)) =
      {k : Fin s → κ | Function.Injective k} := by
  ext k; simp [mem_injTuples]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [BorelSpace H] in
private lemma isProbabilityMeasure_sampleWithoutReplacement_fin {s : ℕ}
    (hsN : s ≤ Fintype.card κ) (f : κ → H) :
    IsProbabilityMeasure
      (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac f)) := by
  have hcard : Fintype.card (Fin s) ≤ Fintype.card κ := by simpa using hsN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact TauCeti.Probability.isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac f) e

omit [MeasurableSpace κ] [MeasurableSingletonClass κ] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] in
private lemma aestronglyMeasurable_map_fintype_real {ι β : Type*} [Finite ι]
    [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure ι} {read : ι → β} (hread : Measurable read) (g : β → ℝ) :
    AEStronglyMeasurable g (P.map read) := by
  classical
  let _ := Fintype.ofFinite ι
  let s0 : Finset β := Finset.univ.image read
  let g0 : β → ℝ := fun ω ↦ ∑ y ∈ s0, Set.indicator {y} (fun _ ↦ g y) ω
  have hg0 : StronglyMeasurable g0 :=
    Finset.stronglyMeasurable_fun_sum _ fun y _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton y)
  refine hg0.aestronglyMeasurable.congr ?_
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {ω | g0 ω ≠ g ω} ⊆ (s0 : Set β)ᶜ := by
    intro ω hω hmem
    apply hω
    have hmem' : ω ∈ s0 := Finset.mem_coe.mp hmem
    dsimp [g0]
    rw [Finset.sum_eq_single ω (fun y _ hne ↦ Set.indicator_of_notMem
      (fun hm ↦ hne (Set.mem_singleton_iff.mp hm).symm) _) (fun hnm ↦ absurd hmem' hnm)]
    simp
  have hzero : (P.map read) (s0 : Set β)ᶜ = 0 := by
    rw [Measure.map_apply hread s0.measurableSet.compl]
    have hempty : read ⁻¹' (s0 : Set β)ᶜ = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact Finset.mem_image_of_mem read (Finset.mem_univ k)
    rw [hempty, measure_empty]
  exact measure_mono_null hsub hzero

/-- **Hyperbolic cosine MGF bound for `TauCeti.Probability.sampleWithoutReplacement`**: for
`f : κ → H` with `‖f k‖ ≤ γ` and `1 ≤ s ≤ Fintype.card κ`, the centered sample sum under
`sampleWithoutReplacement (Measure.dirac f)` satisfies Schneider's `cosh` MGF bound. -/
theorem sampleWithoutReplacement_hilbert_cosh_le {s : ℕ} (hs1 : 1 ≤ s)
    (hsN : s ≤ Fintype.card κ) {f : κ → H} {γ : ℝ} (hf : ∀ k : κ, ‖f k‖ ≤ γ) (t : ℝ) :
    ∫ ω : Fin s → H, Real.cosh (t * ‖(∑ i : Fin s, ω i) -
          (s : ℝ) • ((Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, f k)‖)
        ∂(TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac f)) ≤
      Real.exp (2 * t ^ 2 * γ ^ 2 * (s : ℝ) *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ))) := by
  rw [TauCeti.Probability.sampleWithoutReplacement_dirac]
  let read : (Fin s → κ) → (Fin s → H) := fun k i ↦ f (k i)
  have hmeas_read : Measurable read := TauCeti.Probability.measurable_readPopulation f
  let g : (Fin s → H) → ℝ := fun ω ↦ Real.cosh (t * ‖(∑ i : Fin s, ω i) -
    (s : ℝ) • ((Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, f k)‖)
  have haes_g : AEStronglyMeasurable g
      ((uniformOn {k : Fin s → κ | Function.Injective k}).map read) :=
    aestronglyMeasurable_map_fintype_real hmeas_read g
  have h1 := integral_map hmeas_read.aemeasurable haes_g
  rw [h1, ← injTuples_univ_coe, Finset.integral_uniformOn_finset, smul_eq_mul, inv_mul_eq_div]
  have hmgf := injTuples_hilbert_cosh_le hs1 (by rw [Finset.card_univ]; exact hsN)
    (fun k _ ↦ hf k) t
  rw [Finset.card_univ] at hmgf
  exact hmgf

/-- **Schneider's Hilbert-space without-replacement concentration inequality for
`TauCeti.Probability.sampleWithoutReplacement`** (weak `r ≤ ‖...‖` threshold). -/
theorem sampleWithoutReplacement_hilbert_tail {s : ℕ} (hs1 : 1 ≤ s)
    (hsN : s ≤ Fintype.card κ) {f : κ → H} {γ r : ℝ} (hf : ∀ k : κ, ‖f k‖ ≤ γ)
    (hr : 0 ≤ r) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac f)).real
        {ω : Fin s → H | r ≤ ‖(∑ i : Fin s, ω i) -
          (s : ℝ) • ((Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, f k)‖} ≤
      2 * Real.exp (-r ^ 2 / (8 * γ ^ 2 * (s : ℝ) *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) := by
  let _ := isProbabilityMeasure_sampleWithoutReplacement_fin hsN f
  have hfac_pos : 0 < 1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ) := by
    have hN_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [sub_pos, div_lt_one hN_pos]
    have hsN' : (s : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hsN
    linarith
  have hgamma_nn : 0 ≤ γ := by
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    exact (norm_nonneg (f (Classical.arbitrary κ))).trans (hf _)
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hexp : 2 * Real.exp (-r ^ 2 / (8 * 0 ^ 2 * (s : ℝ) *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) = 2 := by simp
    rw [hexp]
    calc (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac f)).real
          {ω : Fin s → H | r ≤ ‖(∑ i : Fin s, ω i) -
            (s : ℝ) • ((Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, f k)‖}
        ≤ (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac f)).real
            Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ 2 := by norm_num
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hgamma_nn (Ne.symm hγ0)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    set V : ℝ := 4 * γ ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ))
    have hV_pos : 0 < V := by positivity
    have h_int : ∀ t : ℝ, Integrable (fun ω : Fin s → H ↦ Real.cosh (t * ‖(∑ i : Fin s, ω i) -
          (s : ℝ) • ((Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, f k)‖))
        (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac f)) := by
      intro t
      rw [TauCeti.Probability.sampleWithoutReplacement_dirac]
      have hmeas_read : Measurable (fun (k : Fin s → κ) (i : Fin s) ↦ f (k i)) :=
        TauCeti.Probability.measurable_readPopulation f
      let g : (Fin s → H) → ℝ := fun ω ↦ Real.cosh (t * ‖(∑ i : Fin s, ω i) -
        (s : ℝ) • ((Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, f k)‖)
      have haes_g : AEStronglyMeasurable g
          ((uniformOn {k : Fin s → κ | Function.Injective k}).map
            (fun (k : Fin s → κ) (i : Fin s) ↦ f (k i))) :=
        aestronglyMeasurable_map_fintype_real hmeas_read g
      rw [integrable_map_measure haes_g hmeas_read.aemeasurable, ← injTuples_univ_coe]
      exact Set.integrable_uniformOn _ _
    have htail := measureReal_norm_sub_ge_le_of_cosh_le
      (Z := fun ω : Fin s → H ↦ ‖(∑ i : Fin s, ω i) -
        (s : ℝ) • ((Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, f k)‖)
      hV_pos hr h_int (fun t ↦ by
        refine (sampleWithoutReplacement_hilbert_cosh_le hs1 hsN hf t).trans_eq ?_
        congr 1; dsimp [V]; ring)
    refine htail.trans_eq ?_
    congr 2; dsimp [V]; ring

/-- **Schneider's Hilbert-space without-replacement concentration inequality for
`TauCeti.Probability.sampleWithoutReplacement`** (strict `r < ‖...‖` threshold). -/
theorem sampleWithoutReplacement_hilbert_tail_lt {s : ℕ} (hs1 : 1 ≤ s)
    (hsN : s ≤ Fintype.card κ) {f : κ → H} {γ r : ℝ} (hf : ∀ k : κ, ‖f k‖ ≤ γ)
    (hr : 0 ≤ r) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac f)).real
        {ω : Fin s → H | r < ‖(∑ i : Fin s, ω i) -
          (s : ℝ) • ((Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, f k)‖} ≤
      2 * Real.exp (-r ^ 2 / (8 * γ ^ 2 * (s : ℝ) *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) := by
  let _ := isProbabilityMeasure_sampleWithoutReplacement_fin hsN f
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr
    (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans ?_
  exact sampleWithoutReplacement_hilbert_tail hs1 hsN hf hr

end SampleWithoutReplacementHilbert

/-! ### 5. Nontrivial Witnesses and Deterministic Full-Sample Boundary -/

section Witnesses

/-- **Nontrivial two-dimensional without-replacement concentration witness**: sampling `s = 2`
vectors from `N = 4` orthonormal/antipodal unit vectors in `EuclideanSpace ℝ (Fin 2)` satisfies
all hypotheses with `γ = 1`, `1 - (2 - 1)/4 = 3/4 < 1`, and tail bound `2 * exp (-1 / 3) < 2`. -/
theorem exists_nontrivial_hilbertWithoutReplacement_witness :
    ∃ (f : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 4, ‖f i‖ ≤ 1) ∧
      ((Finset.univ : Finset (Fin 4)).card = 4) ∧
      (1 - ((2 : ℝ) - 1) / (4 : ℝ) = 3 / 4) ∧
      (uniformOn ((Finset.univ : Finset (Fin 4)).powersetCard 2 :
          Set (Finset (Fin 4)))).real
        {Q : Finset (Fin 4) | 2 ≤ ‖(∑ u ∈ Q, f u) -
          (2 : ℝ) • ((4 : ℝ)⁻¹ • ∑ u : Fin 4, f u)‖} ≤
        2 * Real.exp (-(2 : ℝ) ^ 2 / (8 * 1 ^ 2 * 2 * (3 / 4))) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e0, -e0, e1, -e1]
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ‖f i‖ ≤ 1 := by
    intro i _
    fin_cases i <;> simp [f, e0, e1, PiLp.norm_single]
  refine ⟨f, fun i ↦ hf i (Finset.mem_univ i), by simp, by norm_num, ?_⟩
  have h := powersetCard_hilbert_tail (A := (Finset.univ : Finset (Fin 4))) (s := 2)
    (by decide) (by decide) hf (r := 2) (by norm_num)
  simpa [Finset.card_univ, show (1 - ((2 : ℝ) - 1) / (4 : ℝ)) = 3 / 4 by norm_num] using h

/-- **Deterministic full-sample boundary witness**: when `s = #A`, every subset `Q` of size `#A`
equals `A`, so the deviation vanishes identically and the tail probability for any `r > 0` is `0`,
strictly below the exponential bound `2 * exp (-(#A) * ...)`. -/
theorem exists_full_sample_hilbertWithoutReplacement_witness {α H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    {A : Finset α} (hA : A.Nonempty) (f : α → H) {r : ℝ} (hr : 0 < r) :
    (uniformOn (A.powersetCard #A : Set (Finset α))).real
        {Q : Finset α | r ≤ ‖(∑ u ∈ Q, f u) - (#A : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u)‖} = 0 := by
  have hne_ne0 : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hset_eq : A.powersetCard #A = {A} := Finset.powersetCard_self A
  rw [hset_eq, Finset.coe_singleton, Measure.real_def, uniformOn_singleton]
  have hnot : ¬ (r ≤ ‖(∑ u ∈ A, f u) - (#A : ℝ) • ((#A : ℝ)⁻¹ • ∑ u ∈ A, f u)‖) := by
    rw [smul_smul, mul_inv_cancel₀ hne_ne0, one_smul, sub_self, norm_zero]
    linarith
  simp [hnot]

end Witnesses

end ProbabilityTheory

end
