module

public import PaperLib.Probability.Moments.SubWeibullMomentsExt
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Sub-Weibull Weighted Sum Even Moments and Two-Regime Exponential Concentration

Universe-polymorphic probability foundations establishing the Kuchibhotla–Chakrabortty
symmetrized even-moment inequality and two-regime exponential tail concentration for weighted sums
and empirical averages of independent centered sub-Weibull random variables under standard Lean
axioms, together with non-vacuity and centering-sharpness witnesses.

## Main declarations

- `ProbabilityTheory.rpow_integral_abs_sum_mul_pow_two_mul_le`: Kuchibhotla–Chakrabortty $2m$-th
  moment inequality for weighted sums under polynomial moment growth.
- `ProbabilityTheory.rpow_integral_abs_sum_mul_pow_two_mul_le_of_memOrliczPsi`: specialization to
  $\psi_\alpha$-bounded independent centered summands ($0 < \alpha \le 1$).
- `ProbabilityTheory.subWeibullSumConst1`, `ProbabilityTheory.subWeibullSumConst2`: explicit
  Gaussian-regime and heavy-tail-regime constants ($0 < \alpha \le 1$).
- `ProbabilityTheory.measureReal_abs_sum_mul_subWeibull_gt_le`,
  `ProbabilityTheory.measureReal_abs_sum_mul_subWeibull_ge_le`: two-regime exponential tail
  concentration for weighted sums.
- `ProbabilityTheory.measureReal_abs_avg_subWeibull_gt_le`,
  `ProbabilityTheory.measureReal_abs_avg_subWeibull_ge_le`: uniform empirical-average concentration
  for $\psi_{1/d}$ random variables.
- `ProbabilityTheory.subWeibullSum_rademacher_fin_two_witness`,
  `ProbabilityTheory.not_subWeibull_avg_decay_without_zero_mean`: non-vacuity and
  centering-sharpness witnesses.

## References

* Hussam Al Daas, Grey Ballard, Laura Grigori, Mariana Martinez Aguilar, Arvind K. Saibaba, et
  al., *Adaptive Randomized Tensor Train Rounding Using Khatri–Rao Products*, arXiv:2511.03598
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma memLp_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (∑ i ∈ s, f i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma rpow_cancel_one_div_le {a b p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (h : a ^ (1 / p) ≤ b) : a ≤ b ^ p := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hp.le
  rwa [← Real.rpow_mul ha, one_div_mul_cancel hp.ne', Real.rpow_one] at h1

section SubWeibullWeightedSum

variable {Ω : Type*} [MeasurableSpace Ω]

private abbrev symmMom (μ : Measure Ω) (W : Ω → ℝ) (k : ℕ) : ℝ :=
  (∫ p : Ω × Ω, (W p.1 - W p.2) ^ (2 * k) ∂(μ.prod μ)) / ((2 * k).factorial : ℝ)

private abbrev swTerm (r : ℝ) (n s : ℕ) (S : ℝ) : ℝ :=
  ((n - 1).choose (s - 1) : ℝ) * ((2 * n : ℕ) : ℝ) ^ (2 * ((n - s : ℕ) : ℝ) * (r - 1)) *
    S ^ s / (s.factorial : ℝ)

private lemma abs_pow_mul_le_one_add_even {n i j : ℕ} (hij : i + j ≤ 2 * n) (u v : ℝ) :
    |u ^ i * v ^ j| ≤ 1 + u ^ (2 * n) + v ^ (2 * n) := by
  have h1 : ∀ a b : ℝ, |a| ≤ |b| → ∀ p q : ℕ, p + q ≤ 2 * n →
      |a| ^ p * |b| ^ q ≤ 1 + a ^ (2 * n) + b ^ (2 * n) := fun a b hab p q hpq ↦ by
    have hmul : |a| ^ p * |b| ^ q ≤ |b| ^ (p + q) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) hab p)
        (pow_nonneg (abs_nonneg b) q)
    by_cases hb : |b| ≤ 1
    · linarith [hmul.trans (pow_le_one₀ (abs_nonneg b) hb),
        (even_two_mul n).pow_nonneg a, (even_two_mul n).pow_nonneg b]
    · push Not at hb
      have h2 := pow_le_pow_right₀ hb.le hpq
      rw [(even_two_mul n).pow_abs] at h2
      linarith [(even_two_mul n).pow_nonneg a]
  rw [abs_mul, abs_pow, abs_pow]
  rcases le_total |u| |v| with huv | hvu
  · exact h1 u v huv i j hij
  · linarith [h1 v u hvu j i (by omega)]

private lemma even_pow_sub_half_le (k : ℕ) (u v : ℝ) :
    (u - v) ^ (2 * k) ≤ 2 ^ (2 * k - 1) * (u ^ (2 * k) + v ^ (2 * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmid := ((even_two_mul k).convexOn_pow (𝕜 := ℝ)).2 (mem_univ (2 * u))
      (mem_univ (-2 * v)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul, mul_pow, (even_two_mul k).neg_pow] at hmid
    rw [show (1 / 2 : ℝ) * (2 * u) + (1 / 2 : ℝ) * (-2 * v) = u - v by ring,
      show (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]] at hmid
    nlinarith

private lemma even_pow_add_le (n : ℕ) (u v : ℝ) :
    (u + v) ^ (2 * n) ≤ 2 ^ (2 * n) * (u ^ (2 * n) + v ^ (2 * n)) := by
  have h := even_pow_sub_half_le n u (-v)
  rw [sub_neg_eq_add, (even_two_mul n).neg_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega))
    (add_nonneg ((even_two_mul n).pow_nonneg u) ((even_two_mul n).pow_nonneg v)))

private lemma integrable_pow_of_even {n k : ℕ} (hk : k ≤ 2 * n) {U : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hUm : AEStronglyMeasurable U μ)
    (hU2n : Integrable (fun ω ↦ (U ω) ^ (2 * n)) μ) :
    Integrable (fun ω ↦ (U ω) ^ k) μ := by
  refine ((integrable_const (2 : ℝ)).add hU2n).mono' (hUm.pow k) (ae_of_all _ fun ω ↦ ?_)
  have h := abs_pow_mul_le_one_add_even (n := n) (i := k) (j := 0) (by omega) (U ω) 0
  have h0 : (0 : ℝ) ^ (2 * n) ≤ 1 := pow_le_one₀ le_rfl zero_le_one
  simp only [pow_zero, mul_one, Real.norm_eq_abs, Pi.add_apply] at h ⊢
  linarith

private lemma integrable_symm_mul {n k₁ k₂ : ℕ} (hk : k₁ + k₂ = 2 * n) {U V : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hUm : AEStronglyMeasurable U μ)
    (hVm : AEStronglyMeasurable V μ) (hU2n : Integrable (fun ω ↦ (U ω) ^ (2 * n)) μ)
    (hV2n : Integrable (fun ω ↦ (V ω) ^ (2 * n)) μ) :
    Integrable (fun p : Ω × Ω ↦ (U p.1 - U p.2) ^ k₁ * (V p.1 - V p.2) ^ k₂) (μ.prod μ) := by
  have hprod : ∀ W : Ω → ℝ, Integrable (fun ω ↦ (W ω) ^ (2 * n)) μ →
      Integrable (fun p : Ω × Ω ↦ (W p.1) ^ (2 * n) + (W p.2) ^ (2 * n)) (μ.prod μ) :=
    fun W hW ↦ ((hW.mul_prod (integrable_const 1)).congr (ae_of_all _ fun _ ↦ mul_one _)).add
      (((integrable_const 1).mul_prod hW).congr (ae_of_all _ fun _ ↦ one_mul _))
  refine ((((hprod U hU2n).const_mul ((2 : ℝ) ^ (2 * n))).add (integrable_const 1)).add
    ((hprod V hV2n).const_mul ((2 : ℝ) ^ (2 * n)))).mono'
    (((hUm.comp_fst.sub hUm.comp_snd).pow k₁).mul ((hVm.comp_fst.sub hVm.comp_snd).pow k₂))
    (ae_of_all _ fun p ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have h0 := abs_pow_mul_le_one_add_even (n := n) (i := k₁) (j := k₂) (by omega)
    (U p.1 - U p.2) (V p.1 - V p.2)
  have hU := even_pow_add_le n (U p.1) (-U p.2)
  have hV := even_pow_add_le n (V p.1) (-V p.2)
  rw [(even_two_mul n).neg_pow, ← sub_eq_add_neg] at hU hV
  linarith

private lemma integral_symm_mul_eq {n k₁ k₂ : ℕ} (hk : k₁ + k₂ = 2 * n) {U V : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hind : IndepFun U V μ)
    (hUm : AEStronglyMeasurable U μ) (hVm : AEStronglyMeasurable V μ)
    (hU2n : Integrable (fun ω ↦ (U ω) ^ (2 * n)) μ)
    (hV2n : Integrable (fun ω ↦ (V ω) ^ (2 * n)) μ) :
    ∫ p : Ω × Ω, (U p.1 - U p.2) ^ k₁ * (V p.1 - V p.2) ^ k₂ ∂(μ.prod μ) =
      (∫ p : Ω × Ω, (U p.1 - U p.2) ^ k₁ ∂(μ.prod μ)) *
        (∫ p : Ω × Ω, (V p.1 - V p.2) ^ k₂ ∂(μ.prod μ)) := by
  have hint_uv : ∀ i j : ℕ, i + j ≤ 2 * n →
      Integrable (fun ω ↦ (U ω) ^ i * (V ω) ^ j) μ ∧
      Integrable (fun ω ↦ (-U ω) ^ i * (-V ω) ^ j) μ := fun i j hij ↦
    ⟨(((integrable_const (1 : ℝ)).add hU2n).add hV2n).mono' ((hUm.pow i).mul (hVm.pow j))
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_pow_mul_le_one_add_even hij _ _),
     (((integrable_const (1 : ℝ)).add hU2n).add hV2n).mono'
       ((hUm.neg.pow i).mul (hVm.neg.pow j))
       (ae_of_all _ fun ω ↦ by
         rw [Real.norm_eq_abs]
         simpa [(even_two_mul n).neg_pow] using abs_pow_mul_le_one_add_even hij (-U ω) (-V ω))⟩
  have hexp : ∀ (W : Ω → ℝ) (k : ℕ) (p : Ω × Ω), (W p.1 - W p.2) ^ k =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((W p.1) ^ i * (-W p.2) ^ (k - i)) :=
    fun W k p ↦ by
      rw [sub_eq_add_neg, add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit1 : ∀ (W : Ω → ℝ) (k : ℕ), k ≤ 2 * n → AEStronglyMeasurable W μ →
      Integrable (fun ω ↦ (W ω) ^ (2 * n)) μ →
      ∫ p : Ω × Ω, (W p.1 - W p.2) ^ k ∂(μ.prod μ) = ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ((∫ x, (W x) ^ i ∂μ) * (∫ y, (-W y) ^ (k - i) ∂μ)) := by
    intro W k hkW hWm hW2n
    simp_rw [hexp W k]
    rw [integral_sum_finset (Finset.range (k + 1)) fun i hi ↦
      ((integrable_pow_of_even (n := n) (k := i)
        (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega) hWm hW2n).mul_prod
        (integrable_pow_of_even (U := fun ω ↦ -W ω) (n := n) (k := k - i) (by omega) hWm.neg
          (by simpa [(even_two_mul n).neg_pow] using hW2n))).const_mul (k.choose i : ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_prod_mul (fun x ↦ (W x) ^ i) (fun y ↦ (-W y) ^ (k - i))]
  rw [hsplit1 U k₁ (by omega) hUm hU2n, hsplit1 V k₂ (by omega) hVm hV2n, Finset.sum_mul_sum]
  simp_rw [hexp U k₁, hexp V k₂, Finset.sum_mul_sum]
  have hint_ij : ∀ i ∈ Finset.range (k₁ + 1), ∀ j ∈ Finset.range (k₂ + 1),
      Integrable (fun p : Ω × Ω ↦ (k₁.choose i : ℝ) * ((U p.1) ^ i * (-U p.2) ^ (k₁ - i)) *
        ((k₂.choose j : ℝ) * ((V p.1) ^ j * (-V p.2) ^ (k₂ - j)))) (μ.prod μ) :=
    fun i hi j hj ↦ by
      have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ((((hint_uv i j (by omega)).1.mul_prod
        (hint_uv (k₁ - i) (k₂ - j) (by omega)).2).const_mul
          ((k₁.choose i : ℝ) * (k₂.choose j : ℝ))).congr (ae_of_all _ fun _ ↦ by dsimp; ring))
  rw [integral_sum_finset _ fun i hi ↦ integrable_sum_finset _ fun j hj ↦ hint_ij i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_sum_finset _ fun j hj ↦ hint_ij i hi j hj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos := (hind.comp (measurable_id.pow_const i) (measurable_id.pow_const j)
    ).integral_mul_eq_mul_integral (hUm.pow i) (hVm.pow j)
  have hneg := (hind.comp (measurable_neg.pow_const (k₁ - i))
    (measurable_neg.pow_const (k₂ - j))).integral_mul_eq_mul_integral
      (hUm.neg.pow _) (hVm.neg.pow _)
  dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] at hpos hneg
  rw [show (fun p : Ω × Ω ↦ (k₁.choose i : ℝ) * ((U p.1) ^ i * (-U p.2) ^ (k₁ - i)) *
      ((k₂.choose j : ℝ) * ((V p.1) ^ j * (-V p.2) ^ (k₂ - j)))) = fun p ↦
        ((k₁.choose i : ℝ) * (k₂.choose j : ℝ)) *
          (((U p.1) ^ i * (V p.1) ^ j) * ((-U p.2) ^ (k₁ - i) * (-V p.2) ^ (k₂ - j))) from by
        ext p; ring,
    integral_const_mul, integral_prod_mul (fun x ↦ (U x) ^ i * (V x) ^ j)
      (fun y ↦ (-U y) ^ (k₁ - i) * (-V y) ^ (k₂ - j)), hpos, hneg]
  ring

private lemma integral_symm_odd_eq_zero {U : Ω → ℝ} {μ : Measure Ω} [SFinite μ] (q : ℕ) :
    ∫ p : Ω × Ω, (U p.1 - U p.2) ^ (2 * q + 1) ∂(μ.prod μ) = 0 := by
  have hswap := MeasureTheory.integral_prod_swap (μ := μ) (ν := μ)
    (fun p : Ω × Ω ↦ (U p.1 - U p.2) ^ (2 * q + 1))
  simp_rw [show ∀ p : Ω × Ω, (U p.swap.1 - U p.swap.2) ^ (2 * q + 1) =
    -((U p.1 - U p.2) ^ (2 * q + 1)) from fun p ↦ by
      dsimp [Prod.swap]
      rw [show U p.2 - U p.1 = -(U p.1 - U p.2) by ring, Odd.neg_pow ⟨q, rfl⟩],
    integral_neg] at hswap
  exact neg_eq_self.mp hswap

private lemma integral_even_pow_le_symm {m : ℕ} (hm : 1 ≤ m) {S : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hSm : AEStronglyMeasurable S μ)
    (hS2m : Integrable (fun ω ↦ (S ω) ^ (2 * m)) μ) (hmean : ∫ ω, S ω ∂μ = 0) :
    ∫ ω, (S ω) ^ (2 * m) ∂μ ≤ ∫ p : Ω × Ω, (S p.1 - S p.2) ^ (2 * m) ∂(μ.prod μ) := by
  have hS1 : Integrable S μ := by
    simpa using integrable_pow_of_even (n := m) (k := 1) (by omega) hSm hS2m
  have hprod : Integrable (fun p : Ω × Ω ↦ (S p.1 - S p.2) ^ (2 * m)) (μ.prod μ) := by
    simpa using integrable_symm_mul (n := m) (k₁ := 2 * m) (k₂ := 0) rfl hSm hSm hS2m hS2m
  rw [integral_prod _ hprod]
  refine integral_mono hS2m hprod.integral_prod_left fun ω₁ ↦ ?_
  have hg2m : Integrable ((fun x : ℝ ↦ x ^ (2 * m)) ∘ fun ω₂ ↦ S ω₁ - S ω₂) μ :=
    (((integrable_const ((S ω₁) ^ (2 * m))).add hS2m).const_mul ((2 : ℝ) ^ (2 * m))).mono'
      ((aestronglyMeasurable_const.sub hSm).pow (2 * m)) (ae_of_all _ fun ω₂ ↦ by
        have h := even_pow_add_le m (S ω₁) (-S ω₂)
        rw [(even_two_mul m).neg_pow, ← sub_eq_add_neg] at h
        simpa [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _)] using h)
  have hcvx := ConvexOn.map_integral_le ((even_two_mul m).convexOn_pow (𝕜 := ℝ))
    (continuous_pow (2 * m)).continuousOn isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _)
    ((integrable_const (S ω₁)).sub hS1) hg2m
  simp only [Pi.sub_apply] at hcvx
  rwa [integral_sub (integrable_const (S ω₁)) hS1, integral_const, probReal_univ, one_smul,
    hmean, sub_zero] at hcvx

private lemma sum_range_two_mul_add_one_of_odd_eq_zero {g : ℕ → ℝ}
    (hodd : ∀ q : ℕ, g (2 * q + 1) = 0) :
    ∀ n : ℕ, ∑ j ∈ Finset.range (2 * n + 1), g j = ∑ k ∈ Finset.range (n + 1), g (2 * k)
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_range_two_mul_add_one_of_odd_eq_zero hodd n, hodd n, add_zero,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
      Finset.sum_range_succ (fun k ↦ g (2 * k)) (n + 1)]

private lemma sum_Ico_sub_choose_eq (v : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Ico 1 n, ((n - 1 - k).choose v : ℝ) = ((n - 1).choose (v + 1) : ℝ)
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
    have hbij : ∑ k ∈ Finset.Ico 2 (n + 2), ((n + 2 - 1 - k).choose v : ℝ) =
        ∑ j ∈ Finset.Ico 1 (n + 1), ((n + 1 - 1 - j).choose v : ℝ) :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨j + 1, by simp only [Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
        (fun k hk ↦ by congr 2; simp only [Finset.mem_Ico] at hk; omega)
    rw [show Finset.Ico 1 (n + 2) = insert 1 (Finset.Ico 2 (n + 2)) from by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), hbij, sum_Ico_sub_choose_eq v (n + 1) (by omega)]
    simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, ← Nat.cast_add,
      Nat.choose_succ_succ']

private lemma pow_div_factorial_step (S T : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) (u : ℕ) :
    S ^ (u + 1) / ((u + 1).factorial : ℝ) + T * S ^ u / (u.factorial : ℝ) ≤
      (S + T) ^ (u + 1) / ((u + 1).factorial : ℝ) := by
  have hnum : ∀ m : ℕ, S ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * T * S ^ m ≤ (S + T) ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc S ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * T * S ^ (m + 1)
          = S * (S ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * T * S ^ m) + T * S ^ (m + 1) := by
            push_cast; ring
        _ ≤ S * (S + T) ^ (m + 1) + T * (S + T) ^ (m + 1) := add_le_add
            (mul_le_mul_of_nonneg_left ih hS)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS (by linarith) _) hT)
        _ = (S + T) ^ (m + 2) := by ring
  rw [show S ^ (u + 1) / ((u + 1).factorial : ℝ) + T * S ^ u / (u.factorial : ℝ) =
      (S ^ (u + 1) + ((u + 1 : ℕ) : ℝ) * T * S ^ u) / ((u + 1).factorial : ℝ) by
    rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [Nat.factorial_ne_zero u]]
  exact div_le_div_of_nonneg_right (hnum u) (by positivity)

private lemma two_mul_le_four_pow : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ 4 ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by omega
  | k + 2, _ => by
    have h1 := two_mul_le_four_pow (k + 1) (by omega)
    calc 2 * (k + 2) ≤ 4 * 4 ^ (k + 1) := by omega
      _ = 4 ^ (k + 2) := by ring

private lemma factorial_le_factorial_mul_pow :
    ∀ N a : ℕ, a ≤ N → (N.factorial : ℝ) ≤ (a.factorial : ℝ) * (N : ℝ) ^ (N - a)
  | 0, a, ha => by interval_cases a; simp
  | N + 1, a, ha => by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · simp
    · have ih := factorial_le_factorial_mul_pow N a (by omega)
      rw [Nat.factorial_succ, Nat.cast_mul, show N + 1 - a = (N - a) + 1 by omega]
      calc ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)
          ≤ ((N + 1 : ℕ) : ℝ) * ((a.factorial : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (N - a)) :=
            mul_le_mul_of_nonneg_left (ih.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by norm_cast; omega) _) (by positivity)))
              (by positivity)
        _ = (a.factorial : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (N - a + 1) := by rw [pow_succ']; ring

private lemma subWeibull_single_symm_bound {Z : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {bt r : ℝ} (hbt : |bt| ≤ 1) (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k)
    (hZm : AEStronglyMeasurable Z μ) (hZ2k : Integrable (fun ω ↦ (Z ω) ^ (2 * k)) μ)
    (hZ_mom : ∫ ω, (Z ω) ^ (2 * k) ∂μ ≤
      (bt / 2) ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (2 * (k : ℝ) * r)) :
    symmMom μ Z k ≤ bt ^ 2 * ((Real.exp 1 * (4 : ℝ) ^ (r - 1)) ^ 2) ^ k *
      ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1)) := by
  have hk_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  have hZ1 : Integrable (fun p : Ω × Ω ↦ (Z p.1) ^ (2 * k)) (μ.prod μ) :=
    (hZ2k.mul_prod (integrable_const 1)).congr (ae_of_all _ fun _ ↦ mul_one _)
  have hZ2 : Integrable (fun p : Ω × Ω ↦ (Z p.2) ^ (2 * k)) (μ.prod μ) :=
    ((integrable_const 1).mul_prod hZ2k).congr (ae_of_all _ fun _ ↦ one_mul _)
  have hdom : Integrable
      (fun p : Ω × Ω ↦ (2 : ℝ) ^ (2 * k - 1) * ((Z p.1) ^ (2 * k) + (Z p.2) ^ (2 * k)))
      (μ.prod μ) :=
    (hZ1.add hZ2).const_mul ((2 : ℝ) ^ (2 * k - 1))
  have hI1 := integral_mono (hdom.mono' ((hZm.comp_fst.sub hZm.comp_snd).pow _)
    (ae_of_all _ fun p ↦ by
      simpa [Real.norm_of_nonneg ((even_two_mul k).pow_nonneg _)] using
        even_pow_sub_half_le k (Z p.1) (Z p.2)))
    hdom (fun p ↦ even_pow_sub_half_le k (Z p.1) (Z p.2))
  rw [integral_const_mul, integral_add hZ1 hZ2,
    show ∫ p : Ω × Ω, (Z p.1) ^ (2 * k) ∂(μ.prod μ) = ∫ ω, (Z ω) ^ (2 * k) ∂μ by
      simpa [probReal_univ] using integral_prod_mul (μ := μ) (ν := μ)
        (fun ω ↦ (Z ω) ^ (2 * k)) (fun _ ↦ (1 : ℝ)),
    show ∫ p : Ω × Ω, (Z p.2) ^ (2 * k) ∂(μ.prod μ) = ∫ ω, (Z ω) ^ (2 * k) ∂μ by
      simpa [probReal_univ] using integral_prod_mul (μ := μ) (ν := μ)
        (fun _ ↦ (1 : ℝ)) (fun ω ↦ (Z ω) ^ (2 * k))] at hI1
  have hbt_pow : bt ^ (2 * k) ≤ bt ^ 2 := by
    rw [show 2 * k = 2 + 2 * (k - 1) by omega, pow_add, ← (even_two_mul (k - 1)).pow_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hbt)
  have hsymm_le : ∫ p : Ω × Ω, (Z p.1 - Z p.2) ^ (2 * k) ∂(μ.prod μ) ≤
      bt ^ 2 * ((2 * k : ℕ) : ℝ) ^ (2 * (k : ℝ) * r) := by
    have h2p : (2 : ℝ) ^ (2 * k - 1) * 2 = (2 : ℝ) ^ (2 * k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [← two_mul, ← mul_assoc, h2p] at hI1
    calc ∫ p : Ω × Ω, (Z p.1 - Z p.2) ^ (2 * k) ∂(μ.prod μ)
        ≤ (2 : ℝ) ^ (2 * k) *
            ((bt / 2) ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (2 * (k : ℝ) * r)) :=
          hI1.trans (mul_le_mul_of_nonneg_left hZ_mom (by positivity))
      _ = bt ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (2 * (k : ℝ) * r) := by rw [div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hbt_pow (by positivity)
  have hsplit_r : ((2 * k : ℕ) : ℝ) ^ (2 * (k : ℝ) * r) =
      ((2 * k : ℕ) : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (2 * (r - 1)) *
        ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1)) := by
    rw [← Real.rpow_natCast ((2 * k : ℕ) : ℝ) (2 * k), ← Real.rpow_add hk_pos,
      ← Real.rpow_add hk_pos]
    congr 1
    rw [Nat.cast_sub hk, Nat.cast_one]; push_cast; ring
  have hexp2k :
      ((2 * k : ℕ) : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ (Real.exp 1) ^ (2 * k) :=
    (Real.pow_div_factorial_le_exp _ hk_pos.le (2 * k)).trans_eq
      (by rw [← exp_natCast_mul, mul_one])
  have h4k : ((2 * k : ℕ) : ℝ) ^ (2 * (r - 1)) ≤ ((4 : ℝ) ^ (r - 1)) ^ (2 * k) :=
    (Real.rpow_le_rpow hk_pos.le
      (by exact_mod_cast two_mul_le_four_pow k hk : ((2 * k : ℕ) : ℝ) ≤ (4 : ℝ) ^ k)
      (by linarith)).trans_eq (by
        rw [← Real.rpow_natCast (4 : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((4 : ℝ) ^ (r - 1)) (2 * k), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring)
  calc symmMom μ Z k
      ≤ (bt ^ 2 * ((2 * k : ℕ) : ℝ) ^ (2 * (k : ℝ) * r)) / ((2 * k).factorial : ℝ) :=
        div_le_div_of_nonneg_right hsymm_le (by positivity)
    _ = bt ^ 2 * (((2 * k : ℕ) : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          ((2 * k : ℕ) : ℝ) ^ (2 * (r - 1)) *
          ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1)) := by
        rw [hsplit_r]; ring
    _ ≤ bt ^ 2 * (Real.exp 1) ^ (2 * k) * ((4 : ℝ) ^ (r - 1)) ^ (2 * k) *
          ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hexp2k (sq_nonneg bt)) h4k
            (by positivity) (by positivity))
          (by positivity)
    _ = bt ^ 2 * ((Real.exp 1 * (4 : ℝ) ^ (r - 1)) ^ 2) ^ k *
          ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1)) := by
        rw [mul_assoc (bt ^ 2), ← mul_pow, pow_mul]

private lemma subWeibull_inductive_step {U V : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hindUV : IndepFun U V μ) (hUm : AEStronglyMeasurable U μ)
    (hVm : AEStronglyMeasurable V μ) {n : ℕ} (hn : 1 ≤ n)
    (hU2n : Integrable (fun ω ↦ (U ω) ^ (2 * n)) μ)
    (hV2n : Integrable (fun ω ↦ (V ω) ^ (2 * n)) μ) {Br r Sj wj : ℝ} (hBr : 0 ≤ Br)
    (hr : 1 ≤ r) (hSj : 0 ≤ Sj) (hwj : 0 ≤ wj)
    (ihj : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      symmMom μ U m ≤ Br ^ m * ∑ s ∈ Finset.Icc 1 m, swTerm r m s Sj)
    (hV_bd : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      symmMom μ V k ≤ wj * Br ^ k * ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1))) :
    symmMom μ (fun ω ↦ U ω + V ω) n ≤
      Br ^ n * ∑ s ∈ Finset.Icc 1 n, swTerm r n s (Sj + wj) := by
  have hr0 : 0 ≤ r - 1 := sub_nonneg.mpr hr
  have hn2_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hsplit : symmMom μ (fun ω ↦ U ω + V ω) n =
      ∑ k ∈ Finset.range (n + 1), symmMom μ U (n - k) * symmMom μ V k := by
    dsimp only [symmMom]
    simp_rw [show ∀ p : Ω × Ω, ((U p.1 + V p.1) - (U p.2 + V p.2)) ^ (2 * n) =
      ∑ t ∈ Finset.range (2 * n + 1), ((2 * n).choose t : ℝ) *
        ((U p.1 - U p.2) ^ (2 * n - t) * (V p.1 - V p.2) ^ t) from fun p ↦ by
      rw [show (U p.1 + V p.1) - (U p.2 + V p.2) = (V p.1 - V p.2) + (U p.1 - U p.2) by ring,
        add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [integral_sum_finset _ fun t ht ↦ (integrable_symm_mul (n := n)
      (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht); omega)
        hUm hVm hU2n hV2n).const_mul _,
      Finset.sum_congr rfl fun t ht ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [integral_const_mul,
          integral_symm_mul_eq (n := n) (by omega) hindUV hUm hVm hU2n hV2n],
      sum_range_two_mul_add_one_of_odd_eq_zero
        (fun q ↦ by rw [integral_symm_odd_eq_zero, mul_zero, mul_zero]), Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : ((2 * n).choose (2 * k) : ℝ) * ((2 * k).factorial : ℝ) *
        ((2 * (n - k)).factorial : ℝ) = ((2 * n).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 2 * n)
      rw [show 2 * n - 2 * k = 2 * (n - k) by omega] at h
      exact mod_cast h
    rw [show 2 * n - 2 * k = 2 * (n - k) by omega]
    field_simp [Nat.factorial_ne_zero (2 * n), Nat.factorial_ne_zero (2 * k),
      Nat.factorial_ne_zero (2 * (n - k))]
    rw [← hch]; ring
  have hk0 : symmMom μ U (n - 0) * symmMom μ V 0 ≤
      Br ^ n * ∑ s ∈ Finset.Icc 1 n, swTerm r n s Sj := by
    simp only [symmMom, Nat.sub_zero, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      integral_const, probReal_univ, one_smul, div_one, mul_one]
    exact ihj n hn le_rfl
  let gTerm : ℕ → ℝ := fun s ↦ ((n - 1).choose (s - 1) : ℝ) *
    ((2 * n : ℕ) : ℝ) ^ (2 * ((n - s : ℕ) : ℝ) * (r - 1)) * (wj * Sj ^ (s - 1)) /
      ((s - 1).factorial : ℝ)
  have hk_pos : ∑ k ∈ Finset.range n, symmMom μ U (n - (k + 1)) * symmMom μ V (k + 1) ≤
      Br ^ n * ∑ s ∈ Finset.Icc 1 n, gTerm s := by
    have hlhs : ∑ k ∈ Finset.range n, symmMom μ U (n - (k + 1)) * symmMom μ V (k + 1) =
        symmMom μ U (n - n) * symmMom μ V n +
          ∑ k ∈ Finset.Ico 1 n, symmMom μ U (n - k) * symmMom μ V k := by
      rw [show ∑ k ∈ Finset.range n, symmMom μ U (n - (k + 1)) * symmMom μ V (k + 1) =
          ∑ k ∈ Finset.Icc 1 n, symmMom μ U (n - k) * symmMom μ V k from
        Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1,
            by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega,
            by have := (Finset.mem_Icc.mp hk).1; omega⟩)
          (fun _ _ ↦ rfl),
        show Finset.Icc 1 n = insert n (Finset.Ico 1 n) from by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp)]
    rw [hlhs]
    have hkn : symmMom μ U (n - n) * symmMom μ V n ≤ Br ^ n * gTerm 1 := by
      simp only [symmMom, gTerm, Nat.sub_self, mul_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, integral_const, probReal_univ, one_smul, div_one, one_mul,
        Nat.choose_zero_right, mul_one]
      exact (hV_bd n hn le_rfl).trans_eq (by ring)
    let f : ℕ → ℕ → ℝ := fun k u ↦ ((n - k - 1).choose (u - 1) : ℝ) *
      ((2 * n : ℕ) : ℝ) ^ (2 * ((n - (u + 1) : ℕ) : ℝ) * (r - 1)) * (wj * Sj ^ u) /
        (u.factorial : ℝ)
    have hIco : ∑ k ∈ Finset.Ico 1 n, symmMom μ U (n - k) * symmMom μ V k ≤
        Br ^ n * ∑ k ∈ Finset.Ico 1 n, ∑ u ∈ Finset.Icc 1 (n - k), f k u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hkn' := (Finset.mem_Ico.mp hk).2
      refine (mul_le_mul (ihj (n - k) (by omega) (by omega)) (hV_bd k hk1 hkn'.le)
        (div_nonneg (integral_nonneg fun _ ↦ (even_two_mul k).pow_nonneg _) (by positivity))
        (mul_nonneg (pow_nonneg hBr _) (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans ?_
      rw [mul_assoc (Br ^ (n - k)), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hu1 := (Finset.mem_Icc.mp hu).1
      have hunk := (Finset.mem_Icc.mp hu).2
      have hexp_pow : ((2 * (n - k) : ℕ) : ℝ) ^ (2 * ((n - k - u : ℕ) : ℝ) * (r - 1)) *
          ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1)) ≤
          ((2 * n : ℕ) : ℝ) ^ (2 * ((n - (u + 1) : ℕ) : ℝ) * (r - 1)) := by
        have hnk_le : ((2 * (n - k) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega)
        have hk_le : ((2 * k : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega)
        refine (mul_le_mul
          (Real.rpow_le_rpow (by positivity) hnk_le (by positivity))
          (Real.rpow_le_rpow (by positivity) hk_le (by positivity))
          (by positivity) (by positivity)).trans_eq ?_
        rw [← Real.rpow_add hn2_pos]
        congr 1
        have hc : ((n - k - u : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) = ((n - (u + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (n - k - u) + (k - 1) = n - (u + 1))
        rw [← hc]; ring
      calc Br ^ (n - k) * (swTerm r (n - k) u Sj * (wj * Br ^ k *
              ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1))))
          = (Br ^ (n - k) * Br ^ k) * (((n - k - 1).choose (u - 1) : ℝ) *
              (((2 * (n - k) : ℕ) : ℝ) ^ (2 * ((n - k - u : ℕ) : ℝ) * (r - 1)) *
              ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1))) *
              (wj * Sj ^ u) / (u.factorial : ℝ)) := by dsimp [swTerm]; ring
        _ ≤ Br ^ n * f k u := by
            rw [← pow_add, Nat.sub_add_cancel hkn'.le]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_pow (by positivity))
                (by positivity)) (by positivity)) (pow_nonneg hBr n)
    have hswap_eval : ∑ k ∈ Finset.Ico 1 n, ∑ u ∈ Finset.Icc 1 (n - k), f k u =
        ∑ s ∈ Finset.Icc 2 n, gTerm s := by
      have hcomm : ∑ k ∈ Finset.Ico 1 n, ∑ u ∈ Finset.Icc 1 (n - k), f k u =
          ∑ u ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico 1 (n - u + 1), f k u := by
        rw [Finset.sum_congr rfl fun k hk ↦ by
            rw [show Finset.Icc 1 (n - k) =
                (Finset.Ico 1 n).filter (fun u ↦ u ≤ n - k) from by
              ext u; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
              have := (Finset.mem_Ico.mp hk).1; omega, Finset.sum_filter],
          Finset.sum_comm]
        exact Finset.sum_congr rfl fun u hu ↦ by
          rw [show Finset.Ico 1 (n - u + 1) =
              (Finset.Ico 1 n).filter (fun k ↦ u ≤ n - k) from by
            ext k; simp only [Finset.mem_Ico, Finset.mem_filter]
            have := (Finset.mem_Ico.mp hu).1; omega, Finset.sum_filter]
      rw [hcomm, Finset.sum_congr rfl fun u hu ↦ by
        have hu1 := (Finset.mem_Ico.mp hu).1
        have hun := (Finset.mem_Ico.mp hu).2
        have hpad : ∑ k ∈ Finset.Ico 1 (n - u + 1), ((n - k - 1).choose (u - 1) : ℝ) =
            ∑ k ∈ Finset.Ico 1 n, ((n - 1 - k).choose (u - 1) : ℝ) := by
          rw [show Finset.Ico 1 (n - u + 1) =
              (Finset.Ico 1 n).filter (fun k ↦ k < n - u + 1) from by
                ext k; simp only [Finset.mem_Ico, Finset.mem_filter]; omega,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have := (Finset.mem_Ico.mp hk).2
          split_ifs with hlt
          · congr 2; omega
          · simp [Nat.choose_eq_zero_of_lt (by omega : n - 1 - k < u - 1)]
        calc ∑ k ∈ Finset.Ico 1 (n - u + 1), f k u
            = (∑ k ∈ Finset.Ico 1 (n - u + 1), ((n - k - 1).choose (u - 1) : ℝ)) *
                (((2 * n : ℕ) : ℝ) ^ (2 * ((n - (u + 1) : ℕ) : ℝ) * (r - 1)) *
                  (wj * Sj ^ u) / (u.factorial : ℝ)) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [f]; ring
          _ = gTerm (u + 1) := by
              rw [hpad, sum_Ico_sub_choose_eq (u - 1) n hn, Nat.sub_add_cancel hu1]
              dsimp [gTerm]; ring]
      exact Finset.sum_bij (fun u _ ↦ u + 1)
        (fun u hu ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hu ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun s hs ↦ ⟨s - 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; omega,
          by have := (Finset.mem_Icc.mp hs).2; omega⟩,
          by have := (Finset.mem_Icc.mp hs).1; omega⟩)
        (fun _ _ ↦ rfl)
    refine (add_le_add hkn (hIco.trans_eq (by rw [hswap_eval]))).trans_eq ?_
    rw [← mul_add, show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) from by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  rw [hsplit, Finset.sum_range_succ']
  refine (add_le_add hk_pos hk0).trans ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_) (pow_nonneg hBr n)
  have hs1 := (Finset.mem_Icc.mp hs).1
  have hstep := pow_div_factorial_step Sj wj hSj hwj (s - 1)
  rw [Nat.sub_add_cancel hs1] at hstep
  calc gTerm s + swTerm r n s Sj
      = (((n - 1).choose (s - 1) : ℝ) *
          ((2 * n : ℕ) : ℝ) ^ (2 * ((n - s : ℕ) : ℝ) * (r - 1))) *
        (Sj ^ s / (s.factorial : ℝ) + wj * Sj ^ (s - 1) / ((s - 1).factorial : ℝ)) := by
        dsimp [gTerm, swTerm]; ring
    _ ≤ _ :=
        (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by dsimp [swTerm]; ring)

private lemma subWeibull_binomial_collapse {m : ℕ} (hm : 1 ≤ m) {Br S r : ℝ} (hBr : 0 ≤ Br)
    (hS : 0 ≤ S) :
    ((2 * m).factorial : ℝ) * (Br ^ m * ∑ s ∈ Finset.Icc 1 m, swTerm r m s S) ≤
      Br ^ m * (((2 * m : ℕ) : ℝ) * S + ((2 * m : ℕ) : ℝ) ^ (2 * r)) ^ m := by
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  set U₀ : ℝ := ((2 * m : ℕ) : ℝ) * S
  set V₀ : ℝ := ((2 * m : ℕ) : ℝ) ^ (2 * r)
  have h1 : ((2 * m).factorial : ℝ) * ∑ s ∈ Finset.Icc 1 m, swTerm r m s S ≤
      ∑ s ∈ Finset.Icc 1 m, ((m - 1).choose (s - 1) : ℝ) * U₀ ^ s * V₀ ^ (m - s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    have hsm := (Finset.mem_Icc.mp hs).2
    have hfac : ((2 * m).factorial : ℝ) / (s.factorial : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (2 * m - s) :=
      (div_le_iff₀ (by positivity)).mpr
        ((factorial_le_factorial_mul_pow (2 * m) s (by omega)).trans_eq (mul_comm _ _))
    have hexp_eq : ((2 * m : ℕ) : ℝ) ^ (2 * m - s) *
        ((2 * m : ℕ) : ℝ) ^ (2 * ((m - s : ℕ) : ℝ) * (r - 1)) * S ^ s =
        U₀ ^ s * V₀ ^ (m - s) := by
      dsimp [U₀, V₀]
      rw [mul_pow, ← Real.rpow_natCast ((2 * m : ℕ) : ℝ) (2 * m - s),
        ← Real.rpow_natCast ((2 * m : ℕ) : ℝ) s,
        ← Real.rpow_natCast (((2 * m : ℕ) : ℝ) ^ (2 * r)) (m - s),
        ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos,
        show ((2 * m - s : ℕ) : ℝ) + 2 * ((m - s : ℕ) : ℝ) * (r - 1) =
          (s : ℝ) + 2 * r * ((m - s : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hsm]; push_cast; ring,
        Real.rpow_add hm_pos]
      ring
    calc ((2 * m).factorial : ℝ) * swTerm r m s S
        = ((m - 1).choose (s - 1) : ℝ) * ((((2 * m).factorial : ℝ) / (s.factorial : ℝ)) *
            ((2 * m : ℕ) : ℝ) ^ (2 * ((m - s : ℕ) : ℝ) * (r - 1)) * S ^ s) := by
          dsimp [swTerm]; ring
      _ ≤ _ := by
          rw [mul_assoc _ (U₀ ^ s), ← hexp_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)) (by positivity)
  have hbin : ∑ s ∈ Finset.Icc 1 m, ((m - 1).choose (s - 1) : ℝ) * U₀ ^ s * V₀ ^ (m - s) =
      U₀ * (U₀ + V₀) ^ (m - 1) := by
    rw [show ∑ s ∈ Finset.Icc 1 m, ((m - 1).choose (s - 1) : ℝ) * U₀ ^ s * V₀ ^ (m - s) =
        U₀ * ∑ u ∈ Finset.range m, ((m - 1).choose u : ℝ) * U₀ ^ u * V₀ ^ (m - 1 - u) from by
      rw [Finset.mul_sum]
      exact Finset.sum_bij (fun s _ ↦ s - 1)
        (fun s hs ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by simp only [Finset.mem_Icc] at hs₁ hs₂; omega)
        (fun u hu ↦
          ⟨u + 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hu ⊢; omega, by omega⟩)
        (fun s hs ↦ by
          have hs1 := (Finset.mem_Icc.mp hs).1
          rw [show m - 1 - (s - 1) = m - s by omega,
            show U₀ ^ s = U₀ * U₀ ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel hs1]]
          ring),
      add_pow]
    congr 1
    rw [show m - 1 + 1 = m by omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hUV : U₀ * (U₀ + V₀) ^ (m - 1) ≤ (U₀ + V₀) ^ m :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ V₀))
      (by positivity)).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hm])
  rw [← mul_assoc, mul_comm ((2 * m).factorial : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans (hbin ▸ hUV)) (pow_nonneg hBr m)

/-- **Kuchibhotla–Chakrabortty even-moment inequality for weighted sub-Weibull sums**: for
mutually independent centered $X_i$ ($i \in \mathrm{Fin}\,\ell$) on a probability space with even
moments $(\int |X_i|^{2k}\,d\mu)^{1/(2k)} \le M (2k)^r$ ($r \ge 1$, $M \ge 0$, $k \ge 1$) and
weights $|b_i| \le b_{\max}$ ($b_{\max} \ge 0$), every integer $m \ge 1$ satisfies
$(\int |\sum_i b_i X_i|^{2m}\,d\mu)^{1/(2m)} \le 2 e \cdot 4^{r-1} M (\sqrt{2m} \|b\|_2 +
b_{\max} (2m)^r)$. -/
theorem rpow_integral_abs_sum_mul_pow_two_mul_le {ℓ : ℕ} {X : Fin ℓ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {r M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (hint : ∀ i (k : ℕ), 1 ≤ k → Integrable (fun ω ↦ |X i ω| ^ (2 * k)) μ)
    (hmom : ∀ i (k : ℕ), 1 ≤ k →
      (∫ ω, |X i ω| ^ (2 * k) ∂μ) ^ (1 / ((2 * k : ℕ) : ℝ)) ≤ M * ((2 * k : ℕ) : ℝ) ^ r)
    (b : Fin ℓ → ℝ) {bMax : ℝ} (hbMax0 : 0 ≤ bMax) (hbMax : ∀ i, |b i| ≤ bMax)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, |∑ i : Fin ℓ, b i * X i ω| ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) ≤
      2 * Real.exp 1 * (4 : ℝ) ^ (r - 1) * M *
        (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt (∑ i : Fin ℓ, (b i) ^ 2) +
          bMax * ((2 * m : ℕ) : ℝ) ^ r) := by
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  rcases eq_or_lt_of_le hbMax0 with rfl | hbMax_pos
  · have hb0 : ∀ i, b i = 0 := fun i ↦ abs_eq_zero.mp (le_antisymm (hbMax i) (abs_nonneg _))
    simp only [hb0, zero_mul, Finset.sum_const_zero, abs_zero, zero_pow (by omega : 2 * m ≠ 0),
      integral_zero]
    rw [Real.zero_rpow (one_div_pos.mpr hm_pos).ne']
    positivity
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hae0 : ∀ i, X i =ᵐ[μ] 0 := fun i ↦ by
      have hsq : ∫ ω, (X i ω) ^ 2 ∂μ ≤ 0 := by
        have h0 := rpow_cancel_one_div_le (integral_nonneg fun _ ↦ sq_nonneg _) zero_lt_two
          (by simpa [sq_abs] using hmom i 1 le_rfl)
        simpa using h0
      exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (by simpa [sq_abs] using hint i 1 le_rfl)).mp
          (le_antisymm hsq (integral_nonneg fun _ ↦ sq_nonneg _))).mono
            fun _ h ↦ sq_eq_zero_iff.mp h
    have hsum0 : (fun ω ↦ |∑ i : Fin ℓ, b i * X i ω| ^ (2 * m)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_all_iff.mpr hae0] with ω hω
      simp [hω, zero_pow (by omega : 2 * m ≠ 0)]
    rw [integral_congr_ae hsum0, integral_zero, Real.zero_rpow (one_div_pos.mpr hm_pos).ne']
    positivity
  · set scale : ℝ := 2 * M * bMax
    have hscale : 0 < scale := by positivity
    let bt : Fin ℓ → ℝ := fun i ↦ b i / bMax
    let Z : Fin ℓ → Ω → ℝ := fun i ω ↦ (b i * X i ω) / scale
    have hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ := fun i ↦
      (((hXm i).const_mul (b i)).mul_const scale⁻¹).congr (ae_of_all _ fun _ ↦ by
        simp [Z, div_eq_mul_inv])
    have hZ_even_int : ∀ (s : Finset (Fin ℓ)) (n : ℕ), 1 ≤ n →
        Integrable (fun ω ↦ (∑ i ∈ s, Z i ω) ^ (2 * n)) μ := by
      intro s n hn
      induction s using Finset.induction_on with
      | empty => simp [zero_pow (by omega : 2 * n ≠ 0)]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hZa : Integrable (fun ω ↦ (Z a ω) ^ (2 * n)) μ := by
          dsimp [Z]; simp_rw [div_pow, mul_pow, ← (even_two_mul n).pow_abs (X a _)]
          exact ((hint a n hn).const_mul ((b a) ^ (2 * n))).div_const (scale ^ (2 * n))
        exact ((hZa.add ih).const_mul ((2 : ℝ) ^ (2 * n))).mono'
          (((hZ_meas a).add
            (Finset.aestronglyMeasurable_fun_sum s fun i _ ↦ hZ_meas i)).pow _)
          (ae_of_all _ fun ω ↦ by
            simpa [Real.norm_of_nonneg ((even_two_mul n).pow_nonneg _)] using
              even_pow_add_le n (Z a ω) (∑ i ∈ s, Z i ω))
    set Br : ℝ := (Real.exp 1 * (4 : ℝ) ^ (r - 1)) ^ 2
    have hZ_single : ∀ i (k : ℕ), 1 ≤ k → symmMom μ (Z i) k ≤
        (bt i) ^ 2 * Br ^ k * ((2 * k : ℕ) : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ) * (r - 1)) := by
      intro i k hk
      have hk_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
      have hX_mom : ∫ ω, |X i ω| ^ (2 * k) ∂μ ≤
          M ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (2 * (k : ℝ) * r) := by
        have h1 := rpow_cancel_one_div_le (integral_nonneg fun _ ↦ by positivity) hk_pos
          (hmom i k hk)
        rwa [Real.mul_rpow hM_pos.le (by positivity), Real.rpow_natCast M (2 * k),
          ← Real.rpow_mul hk_pos.le, show r * ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) * r by
            push_cast; ring] at h1
      have hZ_mom : ∫ ω, (Z i ω) ^ (2 * k) ∂μ ≤
          (bt i / 2) ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (2 * (k : ℝ) * r) := by
        rw [show (fun ω ↦ (Z i ω) ^ (2 * k)) =
            fun ω ↦ ((bt i / 2) ^ (2 * k) / M ^ (2 * k)) * |X i ω| ^ (2 * k) from by
          ext ω; dsimp [Z, bt, scale]
          rw [(even_two_mul k).pow_abs, div_pow, mul_pow, div_pow, div_pow, mul_pow, mul_pow]
          field_simp [hM_pos.ne', hbMax_pos.ne'], integral_const_mul]
        exact (mul_le_mul_of_nonneg_left hX_mom (div_nonneg ((even_two_mul k).pow_nonneg _)
          (pow_nonneg hM_pos.le _))).trans_eq (by field_simp [hM_pos.ne'])
      exact subWeibull_single_symm_bound (by
        dsimp [bt]; rw [abs_div, abs_of_pos hbMax_pos]; exact (div_le_one hbMax_pos).mpr (hbMax i))
        hr hk (hZ_meas i) (by simpa using hZ_even_int {i} k hk) hZ_mom
    let seg : ℕ → Finset (Fin ℓ) := fun j ↦ Finset.univ.filter (fun i : Fin ℓ ↦ (i : ℕ) < j)
    let pSum : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ seg j, Z i ω
    let pSq : ℕ → ℝ := fun j ↦ ∑ i ∈ seg j, (bt i) ^ 2
    have hseg_succ : ∀ {j : ℕ} (hj : j < ℓ), seg (j + 1) = insert ⟨j, hj⟩ (seg j) :=
      fun {j} hj ↦ by
        ext i
        simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
    have hseg_full : seg ℓ = Finset.univ := by ext i; simp [seg]
    have hindep_Z : iIndepFun Z μ := hindep.comp (fun i x ↦ (b i * x) / scale) fun _ ↦
      (measurable_const.mul measurable_id).div_const scale
    have hp_bound : ∀ j : ℕ, j ≤ ℓ → ∀ n : ℕ, 1 ≤ n →
        symmMom μ (pSum j) n ≤ Br ^ n * ∑ s ∈ Finset.Icc 1 n, swTerm r n s (pSq j) := by
      intro j
      induction j with
      | zero =>
        intro _ n hn
        have h0 : seg 0 = ∅ := by ext i; simp [seg]
        simp only [symmMom, swTerm, pSum, pSq, h0, Finset.sum_empty, sub_zero,
          zero_pow (by omega : 2 * n ≠ 0), integral_zero, zero_div]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs ↦ by
          have := (Finset.mem_Icc.mp hs).1
          rw [zero_pow (by omega : s ≠ 0), mul_zero, zero_div])
      | succ j ih =>
        intro hj n hn
        have hnot : (⟨j, hj⟩ : Fin ℓ) ∉ seg j := by simp [seg]
        have hstep : pSum (j + 1) = fun ω ↦ pSum j ω + Z ⟨j, hj⟩ ω := by
          ext ω; dsimp [pSum]; rw [hseg_succ hj, Finset.sum_insert hnot, add_comm]
        have hsq : pSq (j + 1) = pSq j + (bt ⟨j, hj⟩) ^ 2 := by
          dsimp [pSq]; rw [hseg_succ hj, Finset.sum_insert hnot, add_comm]
        have hp_ind : IndepFun (pSum j) (Z ⟨j, hj⟩) μ :=
          ((hindep_Z.congr fun i ↦ (hZ_meas i).ae_eq_mk).indepFun_finsetSum_of_notMem
            (fun i ↦ (hZ_meas i).measurable_mk) hnot).congr
            (by
              filter_upwards [ae_all_iff.mpr fun i : Fin ℓ ↦ (hZ_meas i).ae_eq_mk.symm] with ω hω
              simp only [Finset.sum_apply, pSum]
              exact Finset.sum_congr rfl fun i _ ↦ hω i)
            (hZ_meas ⟨j, hj⟩).ae_eq_mk.symm
        rw [hstep, hsq]
        exact subWeibull_inductive_step hp_ind
          (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hZ_meas i) (hZ_meas ⟨j, hj⟩) hn
          (hZ_even_int (seg j) n hn) (by simpa using hZ_even_int {⟨j, hj⟩} n hn) (by positivity)
          hr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
          (fun k hk1 _ ↦ ih (by omega) k hk1) (fun k hk1 _ ↦ hZ_single ⟨j, hj⟩ k hk1)
    have hmean_sum : ∫ ω, pSum ℓ ω ∂μ = 0 := by
      simp_rw [pSum, hseg_full]
      rw [integral_sum_finset _ fun i _ ↦ (integrable_pow_of_even (n := m) (k := 1) (by omega)
        (hZ_meas i) (by simpa using hZ_even_int {i} m hm)).congr (ae_of_all _ fun _ ↦ by simp)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        dsimp [Z]; rw [integral_div, integral_const_mul, hmean i, mul_zero, zero_div]
    set S : ℝ := pSq ℓ
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hZ_bound : ∫ ω, (pSum ℓ ω) ^ (2 * m) ∂μ ≤
        Br ^ m * (((2 * m : ℕ) : ℝ) * S + ((2 * m : ℕ) : ℝ) ^ (2 * r)) ^ m :=
      ((integral_even_pow_le_symm hm
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hZ_meas i)
        (hZ_even_int (seg ℓ) m hm) hmean_sum).trans
        ((div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ))).mp
          (hp_bound ℓ le_rfl m hm))).trans
        ((subWeibull_binomial_collapse hm (by positivity) hS0).trans_eq' (by ring))
    have hZ_lp : (∫ ω, (pSum ℓ ω) ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) ≤
        Real.exp 1 * (4 : ℝ) ^ (r - 1) *
          Real.sqrt (((2 * m : ℕ) : ℝ) * S + ((2 * m : ℕ) : ℝ) ^ (2 * r)) := by
      have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _)
        hZ_bound (one_div_pos.mpr hm_pos).le
      rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Br m,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (_ + _) m,
        ← Real.rpow_mul (by positivity), show (m : ℝ) * (1 / ((2 * m : ℕ) : ℝ)) = 1 / 2 by
          push_cast; field_simp [(by positivity : (m : ℝ) ≠ 0)],
        ← Real.sqrt_eq_rpow Br, ← Real.sqrt_eq_rpow _, Real.sqrt_sq (by positivity)] at h1
    have hsqrt_uv : Real.sqrt (((2 * m : ℕ) : ℝ) * S + ((2 * m : ℕ) : ℝ) ^ (2 * r)) ≤
        Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt S + ((2 * m : ℕ) : ℝ) ^ r :=
      (Real.sqrt_le_sqrt (by
        rw [add_sq, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hS0,
          ← Real.rpow_natCast (((2 * m : ℕ) : ℝ) ^ r) 2, ← Real.rpow_mul hm_pos.le,
          show r * (2 : ℕ) = 2 * r by push_cast; ring]
        nlinarith [mul_nonneg (Real.sqrt_nonneg ((2 * m : ℕ) : ℝ)) (Real.sqrt_nonneg S),
          Real.rpow_nonneg hm_pos.le r])).trans_eq (Real.sqrt_sq (by positivity))
    have hscale_pull :
        (∫ ω, |∑ i : Fin ℓ, b i * X i ω| ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) =
        scale * (∫ ω, (pSum ℓ ω) ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
      rw [show (fun ω ↦ |∑ i : Fin ℓ, b i * X i ω| ^ (2 * m)) =
          fun ω ↦ scale ^ (2 * m) * (pSum ℓ ω) ^ (2 * m) from by
        ext ω; dsimp [pSum, Z]
        rw [hseg_full, ← Finset.sum_div, div_pow, (even_two_mul m).pow_abs]
        field_simp [hscale.ne'], integral_const_mul,
        Real.mul_rpow (pow_nonneg hscale.le _)
          (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _),
        ← Real.rpow_natCast scale (2 * m), ← Real.rpow_mul hscale.le,
        mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    have hS_norm : bMax * Real.sqrt S = Real.sqrt (∑ i : Fin ℓ, (b i) ^ 2) := by
      rw [← Real.sqrt_sq hbMax0, ← Real.sqrt_mul (sq_nonneg bMax) S]; congr 1
      dsimp [S, pSq, bt]; rw [hseg_full, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [div_pow]; field_simp [hbMax_pos.ne']
    exact (hscale_pull ▸ mul_le_mul_of_nonneg_left (hZ_lp.trans
      (mul_le_mul_of_nonneg_left hsqrt_uv (by positivity))) hscale.le).trans_eq
      (by rw [← hS_norm]; dsimp [scale]; ring)

/-- Specialization of `rpow_integral_abs_sum_mul_pow_two_mul_le` to $\psi_\alpha$-bounded
random variables ($0 < \alpha \le 1$). -/
theorem rpow_integral_abs_sum_mul_pow_two_mul_le_of_memOrliczPsi {ℓ : ℕ}
    {X : Fin ℓ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 ≤ K)
    (hmem : ∀ i, MemOrliczPsi α (X i) μ) (hnorm : ∀ i, psiOrliczNorm α (X i) μ ≤ K)
    (b : Fin ℓ → ℝ) {bMax : ℝ} (hbMax0 : 0 ≤ bMax) (hbMax : ∀ i, |b i| ≤ bMax)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, |∑ i : Fin ℓ, b i * X i ω| ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) ≤
      4 * Real.exp 1 * (4 : ℝ) ^ (1 / α - 1) * α ^ (-1 / α) * K *
        (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt (∑ i : Fin ℓ, (b i) ^ 2) +
          bMax * ((2 * m : ℕ) : ℝ) ^ (1 / α)) := by
  set M : ℝ := 2 * α ^ (-1 / α) * K
  refine (rpow_integral_abs_sum_mul_pow_two_mul_le hindep hXm hmean (one_le_one_div hα0 hα1)
    (by positivity : 0 ≤ M)
    (fun i k hk ↦ (integrable_abs_rpow_of_memOrliczPsi (p := ((2 * k : ℕ) : ℝ)) hα0
      (by positivity) (hXm i) (hmem i)).congr (ae_of_all _ fun ω ↦ Real.rpow_natCast _ _))
    (fun i k hk ↦ by
      have h1 := rpow_integral_abs_rpow_le_of_memOrliczPsi (p := ((2 * k : ℕ) : ℝ)) hα0
        (by exact_mod_cast (by omega : 1 ≤ 2 * k)) (hXm i) (hmem i)
      simp_rw [Real.rpow_natCast] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnorm i) (by positivity)) (by positivity)))
    b hbMax0 hbMax hm).trans_eq (by dsimp [M]; ring)

/-- Explicit Gaussian-regime constant in the sub-Weibull weighted-sum tail inequality
($0 < \alpha \le 1$). -/
def subWeibullSumConst1 (α : ℝ) : ℝ :=
  8 * Real.exp 2 * (4 : ℝ) ^ (1 / α - 1) * α ^ (-1 / α)

/-- Definitional formula for `subWeibullSumConst1`. -/
theorem subWeibullSumConst1_def (α : ℝ) :
    subWeibullSumConst1 α = 8 * Real.exp 2 * (4 : ℝ) ^ (1 / α - 1) * α ^ (-1 / α) := by rfl

/-- Evaluation simp bridge for `subWeibullSumConst1`. -/
@[simp, grind =]
theorem subWeibullSumConst1_apply (α : ℝ) :
    subWeibullSumConst1 α = 8 * Real.exp 2 * (4 : ℝ) ^ (1 / α - 1) * α ^ (-1 / α) := by rfl

/-- Positivity of `subWeibullSumConst1 α` for $\alpha > 0$. -/
theorem subWeibullSumConst1_pos {α : ℝ} (hα : 0 < α) : 0 < subWeibullSumConst1 α := by
  rw [subWeibullSumConst1_def]; positivity

/-- Explicit heavy-tail-regime constant in the sub-Weibull weighted-sum tail inequality
($0 < \alpha \le 1$). -/
def subWeibullSumConst2 (α : ℝ) : ℝ :=
  4 * Real.exp 2 * (4 : ℝ) ^ (2 / α - 1) * α ^ (-1 / α)

/-- Definitional formula for `subWeibullSumConst2`. -/
theorem subWeibullSumConst2_def (α : ℝ) :
    subWeibullSumConst2 α = 4 * Real.exp 2 * (4 : ℝ) ^ (2 / α - 1) * α ^ (-1 / α) := by rfl

/-- Evaluation simp bridge for `subWeibullSumConst2`. -/
@[simp, grind =]
theorem subWeibullSumConst2_apply (α : ℝ) :
    subWeibullSumConst2 α = 4 * Real.exp 2 * (4 : ℝ) ^ (2 / α - 1) * α ^ (-1 / α) := by rfl

/-- Positivity of `subWeibullSumConst2 α` for $\alpha > 0$. -/
theorem subWeibullSumConst2_pos {α : ℝ} (hα : 0 < α) : 0 < subWeibullSumConst2 α := by
  rw [subWeibullSumConst2_def]; positivity

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]
  have h1 := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  linarith

private lemma measureReal_abs_sum_mul_markov_aux {ℓ : ℕ} {X : Fin ℓ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 ≤ K)
    (hmem : ∀ i, MemOrliczPsi α (X i) μ) (hnorm : ∀ i, psiOrliczNorm α (X i) μ ≤ K)
    (b : Fin ℓ → ℝ) {bMax : ℝ} (hbMax0 : 0 ≤ bMax) (hbMax : ∀ i, |b i| ≤ bMax)
    {t : ℝ} (ht_large : Real.log 2 < t) :
    let T := subWeibullSumConst1 α * K * Real.sqrt (∑ i : Fin ℓ, (b i) ^ 2) * Real.sqrt t +
      subWeibullSumConst2 α * K * bMax * t ^ (1 / α)
    (∃ m : ℕ, 1 ≤ m ∧ t ≤ ((2 * m : ℕ) : ℝ) ∧
      Integrable (fun ω ↦ |∑ i : Fin ℓ, b i * X i ω| ^ (2 * m)) μ ∧
      Real.exp 1 * (∫ ω, |∑ i : Fin ℓ, b i * X i ω| ^ (2 * m) ∂μ) ^
        (1 / ((2 * m : ℕ) : ℝ)) ≤ T) := by
  intro T
  have ht_pos : 0 < t := (Real.log_pos one_lt_two).trans ht_large
  set m : ℕ := Nat.ceil (t / 2)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have ht_le_2m : t ≤ ((2 * m : ℕ) : ℝ) := by have := Nat.le_ceil (t / 2); push_cast; linarith
  have h2m_le_4t : ((2 * m : ℕ) : ℝ) ≤ 4 * t := by
    by_cases ht2 : t ≤ 2
    · rw [show m = 1 from le_antisymm (Nat.ceil_le.mpr (by linarith)) hm]
      have := half_lt_log_two; push_cast; linarith
    · push Not at ht2
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t / 2)
      push_cast; linarith
  have hmom := rpow_integral_abs_sum_mul_pow_two_mul_le_of_memOrliczPsi hindep hXm hmean hα0 hα1
    hK hmem hnorm b hbMax0 hbMax hm
  have hS_int : Integrable (fun ω ↦ |∑ i : Fin ℓ, b i * X i ω| ^ (2 * m)) μ := by
    let qNN : ℝ≥0 := ⟨((2 * m : ℕ) : ℝ), by positivity⟩
    have hsum_mem : MemLp (fun ω ↦ ∑ i : Fin ℓ, b i * X i ω) (qNN : ℝ≥0∞) μ := by
      rw [show (fun ω ↦ ∑ i : Fin ℓ, b i * X i ω) =
          ∑ i : Fin ℓ, fun ω ↦ b i * X i ω by ext; simp]
      exact memLp_sum_finset Finset.univ fun i _ ↦
        ((hmem i).memLp hα0 (hXm i) qNN).const_mul (b i)
    exact (hsum_mem.integrable_norm_rpow (ENNReal.coe_ne_zero.mpr
      (NNReal.coe_ne_zero.mp (by positivity : ((2 * m : ℕ) : ℝ) ≠ 0))) ENNReal.coe_ne_top).congr
      (ae_of_all _ fun ω ↦ by
        change ‖∑ i, b i * X i ω‖ ^ (qNN : ℝ≥0∞).toReal = |∑ i, b i * X i ω| ^ (2 * m)
        rw [ENNReal.coe_toReal, Real.norm_eq_abs]
        exact Real.rpow_natCast _ _)
  have hsqrt_le : Real.sqrt ((2 * m : ℕ) : ℝ) ≤ 2 * Real.sqrt t :=
    (Real.sqrt_le_sqrt h2m_le_4t).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]])
  have hrpow_le : ((2 * m : ℕ) : ℝ) ^ (1 / α) ≤ (4 : ℝ) ^ (1 / α) * t ^ (1 / α) :=
    (Real.rpow_le_rpow (by positivity) h2m_le_4t (by positivity)).trans_eq
      (Real.mul_rpow (by norm_num) ht_pos.le)
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  refine ⟨m, hm, ht_le_2m, hS_int,
    ((mul_le_mul_of_nonneg_left hmom (Real.exp_pos 1).le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hrpow_le hbMax0)) (by positivity))
        (Real.exp_pos 1).le)).trans_eq ?_⟩
  dsimp [T]
  rw [subWeibullSumConst1_def, subWeibullSumConst2_def, hexp2,
    show (2 : ℝ) / α - 1 = (1 / α - 1) + 1 / α by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
  ring

private lemma measureReal_le_two_mul_exp_of_markov {S : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {t T : ℝ} (hT_pos : 0 < T)
    (ht_le_2m : t ≤ ((2 * m : ℕ) : ℝ)) (hS_int : Integrable (fun ω ↦ |S ω| ^ (2 * m)) μ)
    (hmom_le_T : Real.exp 1 * (∫ ω, |S ω| ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) ≤ T) :
    μ.real {ω | T ≤ |S ω|} ≤ 2 * Real.exp (-t) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have ht0 : t ≤ 0 := by simpa using ht_le_2m
    have hprob : μ.real {ω | T ≤ |S ω|} ≤ 1 := by
      simpa only [probReal_univ] using
        measureReal_mono (subset_univ _) (measure_ne_top μ Set.univ)
    linarith [Real.one_le_exp (neg_nonneg.mpr ht0)]
  · have hsub : {ω | T ≤ |S ω|} ⊆ {ω | T ^ (2 * m) ≤ |S ω| ^ (2 * m)} :=
      fun ω hω ↦ pow_le_pow_left₀ hT_pos.le hω (2 * m)
    have hmk := (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
      (pow_nonneg hT_pos.le (2 * m))).trans
      (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun _ ↦ by positivity) hS_int (T ^ (2 * m)))
    have hI_le : ∫ ω, |S ω| ^ (2 * m) ∂μ ≤ (T / Real.exp 1) ^ (2 * m) := by
      have hpow := rpow_cancel_one_div_le (integral_nonneg fun _ ↦ by positivity)
        (by exact_mod_cast (by omega : 0 < 2 * m) : (0 : ℝ) < ((2 * m : ℕ) : ℝ))
        ((le_div_iff₀' (Real.exp_pos 1)).mpr hmom_le_T)
      rwa [Real.rpow_natCast] at hpow
    have htail1 : μ.real {ω | T ≤ |S ω|} ≤ Real.exp (-((2 * m : ℕ) : ℝ)) :=
      le_of_mul_le_mul_left (hmk.trans (hI_le.trans_eq (by
        rw [div_pow, div_eq_mul_inv, ← exp_natCast_mul, mul_one, ← Real.exp_neg])))
        (pow_pos hT_pos (2 * m))
    exact (htail1.trans (Real.exp_le_exp.mpr (neg_le_neg ht_le_2m))).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right one_le_two (Real.exp_nonneg (-t))))

private lemma measureReal_le_two_mul_exp_of_le_log_two {s : Set Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {t : ℝ} (ht_small : t ≤ Real.log 2) :
    μ.real s ≤ 2 * Real.exp (-t) := by
  have hprob : μ.real s ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (subset_univ s) (measure_ne_top μ Set.univ)
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-t) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), Real.log_div one_ne_zero two_ne_zero,
      Real.log_one, zero_sub]
    exact Real.exp_le_exp.mpr (neg_le_neg ht_small)
  linarith

/-- **Weighted sum concentration for independent centered sub-Weibull random variables** (strict
threshold variant): for $0 < \alpha \le 1$, mutually independent centered
$X_i \in L^{\psi_\alpha}(\mu)$ with $\|X_i\|_{\psi_\alpha} \le K$ ($K \ge 0$), weights
$|b_i| \le b_{\max}$ ($b_{\max} \ge 0$), and every $t \ge 0$,
$\mu_{\mathbb{R}}\{|\sum_i b_i X_i| > C_1(\alpha) K \|b\|_2 \sqrt{t} + C_2(\alpha) K b_{\max}
t^{1/\alpha}\} \le 2 e^{-t}$. -/
theorem measureReal_abs_sum_mul_subWeibull_gt_le {ℓ : ℕ} {X : Fin ℓ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 ≤ K)
    (hmem : ∀ i, MemOrliczPsi α (X i) μ) (hnorm : ∀ i, psiOrliczNorm α (X i) μ ≤ K)
    (b : Fin ℓ → ℝ) {bMax : ℝ} (hbMax0 : 0 ≤ bMax) (hbMax : ∀ i, |b i| ≤ bMax)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | subWeibullSumConst1 α * K * Real.sqrt (∑ i : Fin ℓ, (b i) ^ 2) * Real.sqrt t +
        subWeibullSumConst2 α * K * bMax * t ^ (1 / α) < |∑ i : Fin ℓ, b i * X i ω|} ≤
      2 * Real.exp (-t) := by
  by_cases ht_small : t ≤ Real.log 2
  · exact measureReal_le_two_mul_exp_of_le_log_two ht_small
  · push Not at ht_small
    obtain ⟨m, _, ht_le_2m, hS_int, hmom_le_T⟩ := measureReal_abs_sum_mul_markov_aux
      hindep hXm hmean hα0 hα1 hK hmem hnorm b hbMax0 hbMax ht_small
    set T : ℝ := subWeibullSumConst1 α * K * Real.sqrt (∑ i : Fin ℓ, (b i) ^ 2) * Real.sqrt t +
      subWeibullSumConst2 α * K * bMax * t ^ (1 / α)
    have hT0 : 0 ≤ T := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (subWeibullSumConst1_pos hα0).le hK) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg t))
      (mul_nonneg (mul_nonneg (mul_nonneg (subWeibullSumConst2_pos hα0).le hK) hbMax0)
        (Real.rpow_nonneg ht _))
    rcases eq_or_lt_of_le hT0 with hT0_eq | hT_pos
    · have hmom0 : ∫ ω, |∑ i : Fin ℓ, b i * X i ω| ^ (2 * m) ∂μ = 0 := by
        have hle0 := rpow_cancel_one_div_le (integral_nonneg fun _ ↦ by positivity)
          (by positivity : (0 : ℝ) < ((2 * m : ℕ) : ℝ))
          (((le_div_iff₀' (Real.exp_pos 1)).mpr (hmom_le_T.trans_eq hT0_eq.symm)).trans_eq
            (zero_div _))
        rw [Real.zero_rpow (by positivity)] at hle0
        exact le_antisymm hle0 (integral_nonneg fun _ ↦ by positivity)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
        hS_int).mp hmom0
      have hnull : μ {ω | T < |∑ i : Fin ℓ, b i * X i ω|} = 0 :=
        measure_mono_null (fun ω (hω : T < |∑ i : Fin ℓ, b i * X i ω|) ↦ by
          dsimp; rw [← hT0_eq] at hω; exact pow_ne_zero (2 * m) (ne_of_gt hω)) (ae_iff.mp hae0)
      simp only [measureReal_def, hnull, ENNReal.toReal_zero]
      positivity
    · exact (measureReal_mono (fun _ hω ↦ Set.mem_ofPred_eq.mpr
        (le_of_lt (Set.mem_ofPred_eq.mp hω))) (measure_ne_top μ _)).trans
        (measureReal_le_two_mul_exp_of_markov hT_pos ht_le_2m hS_int hmom_le_T)

/-- **Weighted sum concentration for independent centered sub-Weibull random variables** (weak
`≤ |∑ b_i X_i|` variant for positive scale `0 < K`, `0 < bMax`, `0 ≤ t`). -/
theorem measureReal_abs_sum_mul_subWeibull_ge_le {ℓ : ℕ} {X : Fin ℓ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K)
    (hmem : ∀ i, MemOrliczPsi α (X i) μ) (hnorm : ∀ i, psiOrliczNorm α (X i) μ ≤ K)
    (b : Fin ℓ → ℝ) {bMax : ℝ} (hbMax0 : 0 < bMax) (hbMax : ∀ i, |b i| ≤ bMax)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | subWeibullSumConst1 α * K * Real.sqrt (∑ i : Fin ℓ, (b i) ^ 2) * Real.sqrt t +
        subWeibullSumConst2 α * K * bMax * t ^ (1 / α) ≤ |∑ i : Fin ℓ, b i * X i ω|} ≤
      2 * Real.exp (-t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact measureReal_le_two_mul_exp_of_le_log_two (Real.log_pos one_lt_two).le
  · by_cases ht_small : t ≤ Real.log 2
    · exact measureReal_le_two_mul_exp_of_le_log_two ht_small
    · push Not at ht_small
      obtain ⟨m, _, ht_le_2m, hS_int, hmom_le_T⟩ := measureReal_abs_sum_mul_markov_aux
        hindep hXm hmean hα0 hα1 hK.le hmem hnorm b hbMax0.le hbMax ht_small
      exact measureReal_le_two_mul_exp_of_markov (add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (mul_nonneg (subWeibullSumConst1_pos hα0).le hK.le)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg t))
        (mul_pos (mul_pos (mul_pos (subWeibullSumConst2_pos hα0) hK) hbMax0)
          (Real.rpow_pos_of_pos ht_pos _))) ht_le_2m hS_int hmom_le_T

private lemma avg_event_rewrite {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (K t : ℝ) :
    subWeibullSumConst1 (1 / (d : ℝ)) * K * Real.sqrt (∑ _ : Fin ℓ, ((ℓ : ℝ)⁻¹) ^ 2) *
        Real.sqrt t +
      subWeibullSumConst2 (1 / (d : ℝ)) * K * (ℓ : ℝ)⁻¹ * t ^ (1 / (1 / (d : ℝ))) =
      subWeibullSumConst1 (1 / (d : ℝ)) * K * Real.sqrt (t / (ℓ : ℝ)) +
        subWeibullSumConst2 (1 / (d : ℝ)) * K * t ^ d / (ℓ : ℝ) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := mod_cast hℓ
  have hsq : Real.sqrt (∑ _ : Fin ℓ, ((ℓ : ℝ)⁻¹) ^ 2) = Real.sqrt ((ℓ : ℝ)⁻¹) := by
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hℓ_pos.ne']
  rw [one_div_one_div, Real.rpow_natCast, hsq, mul_assoc (subWeibullSumConst1 _ * K),
    ← Real.sqrt_mul (inv_nonneg.mpr hℓ_pos.le), inv_mul_eq_div]
  ring

/-- **Uniform empirical-average concentration for $\psi_{1/d}$ random variables** (strict
threshold variant, $1 \le \ell$, $1 \le d$, $0 \le K$, $0 \le t$):
$\mu_{\mathbb{R}}\{|\frac{1}{\ell}\sum_i X_i| > C_1(1/d) K \sqrt{t/\ell} +
C_2(1/d) K t^d / \ell\} \le 2 e^{-t}$. -/
theorem measureReal_abs_avg_subWeibull_gt_le {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d)
    {X : Fin ℓ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {K : ℝ} (hK : 0 ≤ K) (hmem : ∀ i, MemOrliczPsi (1 / (d : ℝ)) (X i) μ)
    (hnorm : ∀ i, psiOrliczNorm (1 / (d : ℝ)) (X i) μ ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | subWeibullSumConst1 (1 / (d : ℝ)) * K * Real.sqrt (t / (ℓ : ℝ)) +
        subWeibullSumConst2 (1 / (d : ℝ)) * K * t ^ d / (ℓ : ℝ) <
        |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, X i ω|} ≤
      2 * Real.exp (-t) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := mod_cast hd
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := mod_cast hℓ
  refine (measureReal_abs_sum_mul_subWeibull_gt_le hindep hXm hmean (one_div_pos.mpr hd_pos)
    (div_le_one_of_le₀ (mod_cast hd) hd_pos.le) hK hmem hnorm (fun _ ↦ (ℓ : ℝ)⁻¹)
    (inv_nonneg.mpr hℓ_pos.le) (fun _ ↦ by rw [abs_of_nonneg (inv_nonneg.mpr hℓ_pos.le)]) ht
    ).trans_eq' ?_
  congr 2; ext ω
  rw [← Finset.mul_sum, avg_event_rewrite hℓ K t]

/-- **Uniform empirical-average concentration for $\psi_{1/d}$ random variables** (weak
`≤ |(1/ℓ) ∑ X_i|` variant for positive scale `0 < K`, `1 ≤ ℓ`, `1 ≤ d`, `0 ≤ t`). -/
theorem measureReal_abs_avg_subWeibull_ge_le {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d)
    {X : Fin ℓ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {K : ℝ} (hK : 0 < K) (hmem : ∀ i, MemOrliczPsi (1 / (d : ℝ)) (X i) μ)
    (hnorm : ∀ i, psiOrliczNorm (1 / (d : ℝ)) (X i) μ ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | subWeibullSumConst1 (1 / (d : ℝ)) * K * Real.sqrt (t / (ℓ : ℝ)) +
        subWeibullSumConst2 (1 / (d : ℝ)) * K * t ^ d / (ℓ : ℝ) ≤
        |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, X i ω|} ≤
      2 * Real.exp (-t) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := mod_cast hd
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := mod_cast hℓ
  refine (measureReal_abs_sum_mul_subWeibull_ge_le hindep hXm hmean (one_div_pos.mpr hd_pos)
    (div_le_one_of_le₀ (mod_cast hd) hd_pos.le) hK hmem hnorm (fun _ ↦ (ℓ : ℝ)⁻¹)
    (inv_pos.mpr hℓ_pos) (fun _ ↦ by rw [abs_of_nonneg (inv_nonneg.mpr hℓ_pos.le)]) ht
    ).trans_eq' ?_
  congr 2; ext ω
  rw [← Finset.mul_sum, avg_event_rewrite hℓ K t]

end SubWeibullWeightedSum

section Witnesses

/-- **Non-vacuity witness on `Fin 2` Rademacher product space**: two independent symmetric
Rademacher random variables satisfy `MemOrliczPsi (1 / 2)` with positive norm, zero mean,
and explicit empirical-average sub-Weibull tail decay at every level `t ≥ 0`. -/
theorem subWeibullSum_rademacher_fin_two_witness :
    let μ : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    let K : ℝ := 1 / (Real.log 2) ^ 2
    0 < K ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧ (∀ i, MemOrliczPsi (1 / 2) (X i) μ) ∧
      (∀ i, psiOrliczNorm (1 / 2) (X i) μ = K) ∧
      (∀ t : ℝ, 0 ≤ t →
        μ.real {ω | subWeibullSumConst1 (1 / 2) * K * Real.sqrt (t / 2) +
            subWeibullSumConst2 (1 / 2) * K * t ^ 2 / 2 ≤
            |(1 / 2 : ℝ) * ∑ i : Fin 2, X i ω|} ≤
          2 * Real.exp (-t)) := by
  dsimp only
  set μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  set K : ℝ := 1 / (Real.log 2) ^ 2
  have hK : 0 < K := by positivity [Real.log_pos one_lt_two]
  have hindep : iIndepFun X μ := iIndepFun_pi
    (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) fun _ ↦ aemeasurable_id
  have hmp : ∀ i : Fin 2, MeasurePreserving (X i) μ TauCeti.Probability.rademacherMeasure :=
    fun i ↦ MeasureTheory.measurePreserving_eval _ i
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
    rw [show (fun ω ↦ X i ω) = fun ω ↦ id (X i ω) from rfl,
      ← integral_map (hmp i).measurable.aemeasurable measurable_id.aestronglyMeasurable,
      (hmp i).map_eq]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hrad := memOrliczPsi_id_rademacherMeasure (α := (1 / 2 : ℝ)) (by norm_num)
  have heq_norm : ∀ i, eOrliczPsiNorm (1 / 2) (X i) μ =
      eOrliczPsiNorm (1 / 2) (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure := fun i ↦ by
    simp_rw [eOrliczPsiNorm_def]
    congr 1; ext c
    have hm : Measurable
        (fun y : ℝ ↦ ENNReal.ofReal (psiOrlicz (1 / 2) (|y| / (c : ℝ)))) := by
      simp_rw [psiOrlicz_def]
      exact (((continuous_abs.measurable.div_const _).pow_const _).exp.sub
        measurable_const).ennreal_ofReal
    simp only [id_eq, (hmp i).lintegral_comp hm]
  have hmem : ∀ i, MemOrliczPsi (1 / 2) (X i) μ := fun i ↦ by
    rw [memOrliczPsi_iff, heq_norm i]; exact memOrliczPsi_iff.mp hrad.1
  have hpsi : ∀ i, psiOrliczNorm (1 / 2) (X i) μ = K := fun i ↦ by
    rw [psiOrliczNorm_def, heq_norm i, ← psiOrliczNorm_def, hrad.2]
    dsimp [K]; rw [one_div_one_div, Real.rpow_two]
  refine ⟨hK, hmean, hmem, hpsi, fun t ht ↦ ?_⟩
  simpa only [Nat.cast_ofNat, one_div] using
    measureReal_abs_avg_subWeibull_ge_le (ℓ := 2) (d := 2)
      (by omega) (by omega) hindep (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
      hmean hK (by simpa [one_div] using hmem) (fun i ↦ by simpa [one_div] using (hpsi i).le) ht

/-- **Sharpness witness for the centering assumption**: uncentered constant variables $X_i \equiv 1$
on any probability space satisfy `MemOrliczPsi (1 / d)` with finite positive Orlicz norm, yet
their empirical average fails to decay to `0` at threshold `1 / 2` for every $\ell \ge 1$. -/
theorem not_subWeibull_avg_decay_without_zero_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) (hd : 1 ≤ d) :
    let X : ℕ → Ω → ℝ := fun _ _ ↦ 1
    (∀ i, MemOrliczPsi (1 / (d : ℝ)) (X i) μ) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ →
        μ.real {ω | (1 / 2 : ℝ) ≤ |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, X i ω|} = 1) := by
  dsimp only
  have hα : 0 < 1 / (d : ℝ) := one_div_pos.mpr (mod_cast hd)
  refine ⟨fun _ ↦ memOrliczPsi_iff.mpr
      (by rw [eOrliczPsiNorm_const hα]; exact ENNReal.ofReal_ne_top),
    fun ℓ hℓ ↦ ?_⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := mod_cast hℓ
  have hsum : (|((ℓ : ℝ)⁻¹) * ∑ _ : Fin ℓ, (1 : ℝ)|) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hℓ_pos.ne', abs_one]
  simp only [hsum]
  rw [show {ω : Ω | (1 / 2 : ℝ) ≤ (1 : ℝ)} = Set.univ by ext ω; norm_num]
  exact probReal_univ

end Witnesses

end ProbabilityTheory

end
