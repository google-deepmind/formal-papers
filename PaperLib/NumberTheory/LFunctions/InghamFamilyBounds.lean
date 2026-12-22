module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.LFunctions.DirichletMeanValue
import PaperLib.NumberTheory.LFunctions.InghamDichotomy
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Family Bounds for Ingham's Zero-Density Reduction

This module establishes the $1$-separated zero-family bounds needed in Ingham's zero-density
theorem for complex Dirichlet $L$-functions:

1. **Class I bound**: dyadic decomposition of the truncated Dirichlet polynomial combined with the
   discrete hybrid mean-value estimate
   (`DirichletCharacter.exists_sum_dirichletCharacter_discrete_hybrid_le`) and divisor-square
   bounds (`Nat.sum_Icc_card_divisors_pow_div_le`).
2. **Class II bound**: repeated Cauchy--Schwarz on Gaussian-weighted critical-line integrals,
   weighted AM--GM (`1/3`, `2/3`), shifted `1`-separated Gaussian sums, the critical-line
   fourth-moment hypothesis, and the mollifier mean-square bound
   (`DirichletCharacter.exists_sum_integral_norm_mollifier_sq_le`).
3. **Combined 1-separated bound**: assembling the two classes via
   `DirichletCharacter.ingham_zero_dichotomy`.

## Main declarations

- `DirichletCharacter.ingham_one_separated_family_bound`: uniform upper bound on
  `∑ χ, (R χ).card` for any `1`-separated family of critical-strip zeros satisfying the
  principal-character low-height exclusion.

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory intervalIntegral
open scoped Topology

namespace DirichletCharacter

/-! ### Section 1: Elementary growth, integral Cauchy–Schwarz, and 1-separated Gaussian sums -/

/-- Logarithmic absorption into arbitrarily small positive powers for `x ≥ 1`. -/
private lemma log_le_inv_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have h := Real.log_le_rpow_div (by linarith : 0 ≤ x) hε
  simpa only [div_eq_inv_mul] using h

/-- Lower bound `1 / 2 ≤ Real.log 2` via `Real.add_one_le_exp (-1 / 2)`. -/
private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg]
    calc (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

/-- Ingham exponent monotonicity for the Class I term:
`2 - 2 * σ ≤ (3 - 3 * σ) / (2 - σ)` on `[1 / 2, 1]`. -/
private lemma two_sub_two_mul_le_ingham_exp {σ : ℝ} (hlo : 1 / 2 ≤ σ) (hhi : σ ≤ 1) :
    2 - 2 * σ ≤ (3 - 3 * σ) / (2 - σ) := by
  have hden : 0 < 2 - σ := by linarith
  rw [le_div_iff₀ hden]
  nlinarith only [hlo, hhi]

/-- Ingham Class I exponent identity:
`(3 / (2 * (2 - σ))) * (2 - 2 * σ) = (3 - 3 * σ) / (2 - σ)` for `σ < 2`. -/
private lemma ingham_classI_exp_eq {σ : ℝ} (hσ : σ < 2) :
    3 / (2 * (2 - σ)) * (2 - 2 * σ) = (3 - 3 * σ) / (2 - σ) := by
  field_simp [show (2 - σ) ≠ 0 by linarith]

/-- Ingham Class II exponent identity:
`1 + (3 / (2 * (2 - σ))) * ((2 - 4 * σ) / 3) = (3 - 3 * σ) / (2 - σ)` for `σ < 2`. -/
private lemma ingham_classII_exp_eq {σ : ℝ} (hσ : σ < 2) :
    1 + 3 / (2 * (2 - σ)) * ((2 - 4 * σ) / 3) = (3 - 3 * σ) / (2 - σ) := by
  field_simp [show (2 - σ) ≠ 0 by linarith]; ring

/-- Elementary Cauchy–Schwarz inequality for continuous real-valued functions on `[a, b]`. -/
private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2 := by
  set A : ℝ := ∫ x in a..b, g x ^ 2
  set B : ℝ := ∫ x in a..b, f x * g x
  set C : ℝ := ∫ x in a..b, f x ^ 2
  have hint_f2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hint_g2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hint_fg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hquad : ∀ α β : ℝ,
      0 ≤ α ^ 2 * C - 2 * α * β * B + β ^ 2 * A := fun α β ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (α * f x - β * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hpow : (fun x ↦ (α * f x - β * g x) ^ 2) =
        fun x ↦ α ^ 2 * f x ^ 2 - 2 * α * β * (f x * g x) + β ^ 2 * g x ^ 2 := by
      ext x; ring
    rw [hpow, intervalIntegral.integral_add ((hint_f2.const_mul _).sub (hint_fg.const_mul _))
        (hint_g2.const_mul _),
      intervalIntegral.integral_sub (hint_f2.const_mul _) (hint_fg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hq := hquad (B / (C + 1)) 1
    rw [← hA0, mul_zero, add_zero, mul_one] at hq
    have hC1 : 0 < C + 1 := by linarith
    have hnum : (B / (C + 1)) ^ 2 * C - 2 * (B / (C + 1)) * B =
        -(B ^ 2 * (C + 2)) / (C + 1) ^ 2 := by
      field_simp [hC1.ne']; ring
    rw [hnum, div_nonneg_iff] at hq
    have hB0 : B ^ 2 ≤ 0 := by
      rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
      · nlinarith only [h1, hC_nn]
      · linarith [sq_pos_of_pos hC1]
    have hB_eq : B ^ 2 = 0 := le_antisymm hB0 (sq_nonneg B)
    rw [hB_eq, ← hA0, mul_zero]
  · have hq := hquad A B
    have hid : A ^ 2 * C - 2 * A * B * B + B ^ 2 * A = A * (A * C - B ^ 2) := by ring
    rw [hid] at hq
    have hsub : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right hq hA_pos
    linarith [mul_comm A C]

/-- Weighted Hölder / AM–GM inequality:
`∑ i ∈ s, a i ^ (1/3) * b i ^ (2/3) ≤ (∑ i ∈ s, a i) ^ (1/3) * (∑ i ∈ s, b i) ^ (2/3)`
for nonnegative functions `a, b`. -/
private lemma sum_rpow_one_third_mul_two_thirds_le {ι : Type*} (s : Finset ι)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i ^ (1 / 3 : ℝ) * b i ^ (2 / 3 : ℝ) ≤
      (∑ i ∈ s, a i) ^ (1 / 3 : ℝ) * (∑ i ∈ s, b i) ^ (2 / 3 : ℝ) := by
  set SA : ℝ := ∑ i ∈ s, a i
  set SB : ℝ := ∑ i ∈ s, b i
  have hSA_nn : 0 ≤ SA := Finset.sum_nonneg ha
  have hSB_nn : 0 ≤ SB := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hSA_nn with hSA0 | hSA_pos
  · have ha0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hSA0.symm
    have hlhs : ∑ i ∈ s, a i ^ (1 / 3 : ℝ) * b i ^ (2 / 3 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [ha0 i hi, Real.zero_rpow (by norm_num), zero_mul]
    rw [hlhs, ← hSA0, Real.zero_rpow (by norm_num), zero_mul]
  rcases eq_or_lt_of_le hSB_nn with hSB0 | hSB_pos
  · have hb0 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hSB0.symm
    have hlhs : ∑ i ∈ s, a i ^ (1 / 3 : ℝ) * b i ^ (2 / 3 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hb0 i hi, Real.zero_rpow (by norm_num), mul_zero]
    rw [hlhs, ← hSB0, Real.zero_rpow (by norm_num), mul_zero]
  have hterm : ∀ i ∈ s,
      (a i / SA) ^ (1 / 3 : ℝ) * (b i / SB) ^ (2 / 3 : ℝ) ≤
        (1 / 3 : ℝ) * (a i / SA) + (2 / 3 : ℝ) * (b i / SB) := fun i hi ↦
    Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
      (div_nonneg (ha i hi) hSA_nn) (div_nonneg (hb i hi) hSB_nn) (by norm_num)
  have hsum := Finset.sum_le_sum hterm
  have hrhs : ∑ i ∈ s, ((1 / 3 : ℝ) * (a i / SA) + (2 / 3 : ℝ) * (b i / SB)) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div, div_self hSA_pos.ne', div_self hSB_pos.ne']
    norm_num
  have hlhs : ∑ i ∈ s, (a i / SA) ^ (1 / 3 : ℝ) * (b i / SB) ^ (2 / 3 : ℝ) =
      (∑ i ∈ s, a i ^ (1 / 3 : ℝ) * b i ^ (2 / 3 : ℝ)) /
        (SA ^ (1 / 3 : ℝ) * SB ^ (2 / 3 : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.div_rpow (ha i hi) hSA_nn, Real.div_rpow (hb i hi) hSB_nn]
    ring
  rw [hlhs, hrhs, div_le_one (by positivity)] at hsum
  exact hsum

/-- Gaussian sum bound over any `1`-separated finite set of complex numbers:
`∑ z ∈ R, exp (-(u - z.im)^2) ≤ 4` uniformly for all `u : ℝ`. -/
private lemma sum_exp_neg_sq_le_four {R : Finset ℂ}
    (hsep : ∀ z₁ ∈ R, ∀ z₂ ∈ R, z₁ ≠ z₂ → 1 ≤ |z₁.im - z₂.im|) (u : ℝ) :
    ∑ z ∈ R, Real.exp (-(u - z.im) ^ 2) ≤ 4 := by
  classical
  have hhalf : ∀ (v₀ : ℝ) (S : Finset ℂ) (hs : ∀ z ∈ S, 0 ≤ z.im - v₀)
      (hS : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → 1 ≤ |z₁.im - z₂.im|),
      ∑ z ∈ S, Real.exp (-(v₀ - z.im) ^ 2) ≤ 2 := by
    intro v₀ S hs hS
    let kmap : ℂ → ℕ := fun z ↦ ⌊z.im - v₀⌋₊
    have hinj : Set.InjOn kmap (S : Set ℂ) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      by_contra hne
      have h1 := hs z₁ hz₁
      have h2 := hs z₂ hz₂
      have hlo1 : (kmap z₁ : ℝ) ≤ z₁.im - v₀ := Nat.floor_le h1
      have hhi1 : z₁.im - v₀ < (kmap z₁ : ℝ) + 1 := Nat.lt_floor_add_one (z₁.im - v₀)
      have hlo2 : (kmap z₂ : ℝ) ≤ z₂.im - v₀ := Nat.floor_le h2
      have hhi2 : z₂.im - v₀ < (kmap z₂ : ℝ) + 1 := Nat.lt_floor_add_one (z₂.im - v₀)
      have hkeq : (kmap z₁ : ℝ) = (kmap z₂ : ℝ) := by exact_mod_cast heq
      have hdiff : |z₁.im - z₂.im| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [hS z₁ hz₁ z₂ hz₂ hne]
    have hle_pow : ∀ z ∈ S, Real.exp (-(v₀ - z.im) ^ 2) ≤ Real.exp (-1) ^ kmap z := fun z hz ↦ by
      have hk_le : (kmap z : ℝ) ≤ z.im - v₀ := Nat.floor_le (hs z hz)
      have hk_nn : (0 : ℝ) ≤ (kmap z : ℝ) := Nat.cast_nonneg _
      have hsq1 : (kmap z : ℝ) ^ 2 ≤ (v₀ - z.im) ^ 2 := by
        nlinarith only [hk_le, hk_nn]
      have hk_sq : (kmap z : ℝ) ≤ (kmap z : ℝ) ^ 2 := by
        rcases eq_or_ne (kmap z) 0 with h0 | hne
        · simp [h0]
        · have hk1 : (1 : ℝ) ≤ (kmap z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          nlinarith only [hk1]
      calc Real.exp (-(v₀ - z.im) ^ 2)
          ≤ Real.exp (-(kmap z : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-1) ^ kmap z := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
    set N : ℕ := S.sup kmap + 1
    have hsub : S.image kmap ⊆ Finset.range N := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := kmap) hz))
    have hexp_le : Real.exp (-1) ≤ 1 / 2 := by
      have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp2
    have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hgeom : ∑ k ∈ Finset.range N, Real.exp (-1) ^ k ≤ 2 := by
      rw [geom_sum_eq hexp_lt1.ne]
      have h1 : 1 - Real.exp (-1) ^ N ≤ 1 := by linarith [pow_nonneg (Real.exp_pos (-1)).le N]
      have hden : 1 / 2 ≤ 1 - Real.exp (-1) := by linarith
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      calc (1 - Real.exp (-1) ^ N) / (1 - Real.exp (-1))
          ≤ 1 / (1 - Real.exp (-1)) := div_le_div_of_nonneg_right h1 (by linarith)
        _ ≤ 1 / (1 / 2) := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
        _ = 2 := by norm_num
    calc ∑ z ∈ S, Real.exp (-(v₀ - z.im) ^ 2)
        ≤ ∑ z ∈ S, Real.exp (-1) ^ kmap z := Finset.sum_le_sum hle_pow
      _ = ∑ k ∈ S.image kmap, Real.exp (-1) ^ k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Finset.range N, Real.exp (-1) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg (Real.exp_pos _).le _
      _ ≤ 2 := hgeom
  let Rpos := R.filter (fun z : ℂ ↦ u ≤ z.im)
  let Rneg := R.filter (fun z : ℂ ↦ z.im < u)
  have hpart : R = Rpos ∪ Rneg := by
    ext z; simp only [Rpos, Rneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hz ↦ by rcases le_or_gt u z.im with h | h <;> tauto,
      fun h ↦ by rcases h with h | h <;> exact h.1⟩
  have hdisj : Disjoint Rpos Rneg := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    have h1 := (Finset.mem_filter.mp hz1).2
    have h2 := (Finset.mem_filter.mp hz2).2
    linarith
  have h1 : ∑ z ∈ Rpos, Real.exp (-(u - z.im) ^ 2) ≤ 2 :=
    hhalf u Rpos (fun z hz ↦ by linarith [(Finset.mem_filter.mp hz).2])
      fun z₁ hz₁ z₂ hz₂ ↦ hsep z₁ (Finset.mem_filter.mp hz₁).1 z₂ (Finset.mem_filter.mp hz₂).1
  have h2_img : ∑ z ∈ Rneg, Real.exp (-(u - z.im) ^ 2) =
      ∑ z ∈ Rneg.image (- ·), Real.exp (-((-u) - z.im) ^ 2) := by
    rw [Finset.sum_image (fun z₁ _ z₂ _ h ↦ neg_injective h)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Complex.neg_im]
    ring_nf
  have h2 : ∑ z ∈ Rneg, Real.exp (-(u - z.im) ^ 2) ≤ 2 := by
    rw [h2_img]
    refine hhalf (-u) (Rneg.image (- ·)) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ hne ↦ ?_)
    · rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      simp only [Complex.neg_im]
      linarith [(Finset.mem_filter.mp hz).2]
    · rcases Finset.mem_image.mp hw₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨z₂, hz₂, rfl⟩
      have hne' : z₁ ≠ z₂ := fun h ↦ hne (congrArg Neg.neg h)
      simpa only [Complex.neg_im, neg_sub_neg, abs_sub_comm] using
        hsep z₁ (Finset.mem_filter.mp hz₁).1 z₂ (Finset.mem_filter.mp hz₂).1 hne'
  rw [hpart, Finset.sum_union hdisj]
  linarith

/-- Shifting and summing Gaussian-weighted critical-line integrals over a `1`-separated family
`R` in `[-T, T]` to a single integral over `[-(T + V₀), T + V₀]`. -/
private lemma sum_intervalIntegral_exp_neg_sq_shift_le {R : Finset ℂ} {F : ℝ → ℝ}
    {V₀ T : ℝ} (hV₀ : 0 ≤ V₀) (hT : 0 ≤ T) (hF_cont : Continuous F)
    (hF_nn : ∀ t : ℝ, 0 ≤ F t)
    (hR_im : ∀ ρ ∈ R, |ρ.im| ≤ T)
    (hsep : ∀ ρ₁ ∈ R, ∀ ρ₂ ∈ R, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    ∑ ρ ∈ R, ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v) ≤
      4 * ∫ u in (-(T + V₀))..(T + V₀), F u := by
  have hint_u : ∀ ρ ∈ R, IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2) * F u) volume (-(T + V₀)) (T + V₀) := fun ρ _ ↦
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2)).mul
      hF_cont).intervalIntegrable _ _
  have hle_each : ∀ ρ ∈ R,
      ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v) ≤
        ∫ u in (-(T + V₀))..(T + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u := by
    intro ρ hρ
    have hshift : ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v) =
        ∫ u in (ρ.im - V₀)..(ρ.im + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u := by
      have h1 : (fun v : ℝ ↦ Real.exp (-v ^ 2) * F (ρ.im + v)) =
          fun v : ℝ ↦ (fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2) * F u) (v + ρ.im) := by
        ext v; simp only [add_sub_cancel_right, add_comm ρ.im v]
      rw [h1]
      exact (intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2) * F u) ρ.im).trans
        (by rw [show -V₀ + ρ.im = ρ.im - V₀ by ring, add_comm V₀ ρ.im])
    rw [hshift]
    have him := abs_le.mp (hR_im ρ hρ)
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (hF_nn u))
      (hint_u ρ hρ)
  have hsum_int : ∑ ρ ∈ R, ∫ u in (-(T + V₀))..(T + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u =
      ∫ u in (-(T + V₀))..(T + V₀), (∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)) * F u := by
    rw [← intervalIntegral.integral_finsetSum fun ρ hρ ↦ hint_u ρ hρ]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Finset.sum_mul]
  calc ∑ ρ ∈ R, ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v)
      ≤ ∑ ρ ∈ R, ∫ u in (-(T + V₀))..(T + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u :=
        Finset.sum_le_sum hle_each
    _ = ∫ u in (-(T + V₀))..(T + V₀), (∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)) * F u := hsum_int
    _ ≤ ∫ u in (-(T + V₀))..(T + V₀), 4 * F u := by
        refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun u _ ↦
          mul_le_mul_of_nonneg_right (sum_exp_neg_sq_le_four hsep u) (hF_nn u)
        · exact ((by fun_prop : Continuous fun u : ℝ ↦
            ∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)).mul hF_cont).intervalIntegrable _ _
        · exact (hF_cont.const_mul 4).intervalIntegrable _ _
    _ = 4 * ∫ u in (-(T + V₀))..(T + V₀), F u := intervalIntegral.integral_const_mul 4 F

/-! ### Section 2: Class I dyadic decomposition and discrete hybrid mean-value bound -/

/-- Dyadic cover of `(X, Y₁]` and Cauchy–Schwarz over `K = ⌈log₂(Y₁ / X + 1)⌉` intervals. -/
private lemma ingham_classI_dyadic_cover {l : ℕ}
    (R₁ : DirichletCharacter ℂ l → Finset ℂ) {X Y₁ : ℕ} {Y : ℝ}
    (hX1 : 1 ≤ X) (hXY : X ≤ Y₁)
    (hR_low : ∀ χ, ∀ ρ ∈ R₁ χ,
      1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖) :
    let K : ℕ := Nat.clog 2 (Y₁ / X + 1)
    let b_trunc : ℕ → ℂ := fun n ↦ if n ≤ Y₁ then inghamCoeff X Y n else 0
    1 ≤ K ∧
      ∑ χ : DirichletCharacter ℂ l, ((R₁ χ).card : ℝ) ≤
        16 * (K : ℝ) * ∑ j ∈ Finset.range K,
          ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₁ χ,
            ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
              b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
  intro K b_trunc
  have hK1 : 1 ≤ K :=
    Nat.clog_pos one_lt_two (Nat.lt_add_of_pos_left (Nat.div_pos hXY hX1))
  let I_j : ℕ → Finset ℕ := fun j ↦ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X))
  have hpart : Finset.Ioc X Y₁ = (Finset.range K).biUnion fun j ↦ (I_j j).filter (· ≤ Y₁) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, I_j]
    constructor
    · rintro ⟨hn_lo, hn_hi⟩
      let j : ℕ := Nat.log 2 ((n - 1) / X)
      have hq1 : 1 ≤ (n - 1) / X := Nat.div_pos (by omega) hX1
      have hj_lo : 2 ^ j ≤ (n - 1) / X := Nat.pow_log_le_self 2 (by omega)
      have hj_hi : (n - 1) / X < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have hj_K : j < K := by
        rw [← Nat.pow_lt_pow_iff_right one_lt_two]
        have h1 : (n - 1) / X ≤ Y₁ / X := Nat.div_le_div_right (by omega)
        have h2 : Y₁ / X + 1 ≤ 2 ^ K := Nat.le_pow_clog one_lt_two _
        omega
      refine ⟨j, hj_K, ⟨?_, ?_⟩, hn_hi⟩
      · have := Nat.mul_le_mul_right X hj_lo
        have := Nat.div_mul_le_self (n - 1) X
        omega
      · rw [Nat.div_lt_iff_lt_mul hX1] at hj_hi
        have : 2 ^ (j + 1) * X = 2 * (2 ^ j * X) := by rw [pow_succ']; ring
        omega
    · rintro ⟨j, _, ⟨hn1, _⟩, hn2⟩
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
      have := Nat.mul_le_mul_right X h1
      omega
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint fun j ↦ (I_j j).filter (· ≤ Y₁) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₁).1 with ⟨h1l, h1r⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1 with ⟨h2l, h2r⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
      have : 2 * (2 ^ j₁ * X) = 2 ^ (j₁ + 1) * X := by rw [pow_succ']; ring
      have := Nat.mul_le_mul_right X hp
      omega
    · have hp : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hlt
      have : 2 * (2 ^ j₂ * X) = 2 ^ (j₂ + 1) * X := by rw [pow_succ']; ring
      have := Nat.mul_le_mul_right X hp
      omega
  have hsum_dyadic : ∀ (χ : DirichletCharacter ℂ l) (ρ : ℂ),
      (∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)) =
        ∑ j ∈ Finset.range K,
          ∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ) := fun χ ρ ↦ by
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [b_trunc]; split_ifs <;> simp
  have hpt : ∀ χ, ∀ ρ ∈ R₁ χ,
      (1 : ℝ) ≤ 16 * (K : ℝ) * ∑ j ∈ Finset.range K,
        ‖∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 := fun χ ρ hρ ↦ by
    have hlow : (1 / 16 : ℝ) ≤
        ‖∑ j ∈ Finset.range K, ∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
      rw [← hsum_dyadic χ ρ]
      have h := hR_low χ ρ hρ
      nlinarith only [h]
    have hcs :
        ‖∑ j ∈ Finset.range K, ∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
          (K : ℝ) * ∑ j ∈ Finset.range K,
            ‖∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K,
          ‖∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h1 : ‖∑ j ∈ Finset.range K, ∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
          (∑ j ∈ Finset.range K,
            ‖∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (∑ j ∈ Finset.range K,
          ∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ))]) (norm_sum_le _ _)
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range K)
        (f := fun j ↦ ‖∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖)
      rw [Finset.card_range] at h2
      exact h1.trans h2
    linarith only [hlow, hcs]
  refine ⟨hK1, ?_⟩
  calc ∑ χ : DirichletCharacter ℂ l, ((R₁ χ).card : ℝ)
      = ∑ χ : DirichletCharacter ℂ l, ∑ _ρ ∈ R₁ χ, (1 : ℝ) := by simp
    _ ≤ ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₁ χ,
          16 * (K : ℝ) * ∑ j ∈ Finset.range K,
            ‖∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 :=
        Finset.sum_le_sum fun χ _ ↦ Finset.sum_le_sum fun ρ hρ ↦ hpt χ ρ hρ
    _ = 16 * (K : ℝ) * ∑ j ∈ Finset.range K,
          ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₁ χ,
            ‖∑ n ∈ I_j j, b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_comm

/-- Single dyadic-block bound for Class I zeros via the discrete hybrid mean-value theorem and
divisor-square estimates. -/
private lemma ingham_classI_dyadic_block_le {C_H : ℝ}
    (hhyb : ∀ {q : ℕ} [NeZero q] {T σ : ℝ} {N : ℕ}
      (a : ℕ → ℂ) (R : DirichletCharacter ℂ q → Finset ℂ), 1 ≤ T → 1 ≤ N →
      (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re ≤ σ + 1 ∧ |ρ.im| ≤ T) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ,
        ‖∑ n ∈ Finset.Ioc N (2 * N), a n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
          C_H * (Real.log (2 * N) + 1) * (q * T + N) *
            ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 / (n : ℝ) ^ (2 * σ))
    {l : ℕ} [NeZero l] {σ T Q Y : ℝ} {X Y₁ N : ℕ}
    (R₁ : DirichletCharacter ℂ l → Finset ℂ) (b_trunc : ℕ → ℂ)
    (hb_def : ∀ n, b_trunc n = if n ≤ Y₁ then inghamCoeff X Y n else 0)
    (hC_H : 0 < C_H) (hT : 1 ≤ T) (hQ4 : 4 ≤ Q) (hQ_eq : Q = (l : ℝ) * T)
    (hσ_half : 1 / 2 ≤ σ) (hσ_lt : σ < 1)
    (hX1 : 1 ≤ X) (hXN : X ≤ N) (hNY1 : N ≤ Y₁)
    (hY1 : 1 ≤ Y) (hY1_2Q : (Y₁ : ℝ) ≤ (2 * Q) ^ (2 : ℕ))
    (hlogY_bd : Real.log (2 * Y) ≤ 3 * Real.log (2 * Q))
    (hR_box : ∀ χ, ∀ ρ ∈ R₁ χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hR_sep : ∀ χ, ∀ ρ₁ ∈ R₁ χ, ∀ ρ₂ ∈ R₁ χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₁ χ,
        ‖∑ n ∈ Finset.Ioc N (2 * N), b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
      C_H * (12 * Real.log (2 * Q)) * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 *
        (12 * Real.log (2 * Q)) ^ 4 * 2 *
        (Q * (X : ℝ) ^ (1 - 2 * σ) + (Y₁ : ℝ) ^ (2 - 2 * σ)) := by
  have hN1 : 1 ≤ N := hX1.trans hXN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hhyb_j := hhyb (q := l) (T := T) (σ := σ) (N := N) b_trunc R₁ hT hN1
    (fun χ ρ hρ ↦ ⟨(hR_box χ ρ hρ).1,
      (hR_box χ ρ hρ).2.1.le.trans (by linarith only [hσ_half]),
      (hR_box χ ρ hρ).2.2⟩) hR_sep
  have hlog2Q_ge1 : 1 ≤ 2 * Real.log (2 * Q) := by
    have hlog := Real.log_le_log (by norm_num) (by linarith only [hQ4] : (2 : ℝ) ≤ 2 * Q)
    linarith [one_half_le_log_two, hlog]
  have hlog_nn : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith only [hQ4])
  have hlogN : Real.log (2 * (N : ℝ)) + 1 ≤ 12 * Real.log (2 * Q) := by
    have h2N : 2 * (N : ℝ) ≤ (2 * Q) ^ (3 : ℕ) := by
      have hN_Y1 : (N : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast hNY1
      calc 2 * (N : ℝ) ≤ 2 * (2 * Q) ^ (2 : ℕ) := by linarith only [hN_Y1, hY1_2Q]
        _ ≤ (2 * Q) * (2 * Q) ^ (2 : ℕ) := by gcongr; linarith only [hQ4]
        _ = (2 * Q) ^ (3 : ℕ) := by ring
    have hlog1 : Real.log (2 * (N : ℝ)) ≤ 3 * Real.log (2 * Q) := by
      have h := Real.log_le_log (by positivity) h2N
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    linarith only [hlog1, hlog2Q_ge1]
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    linarith [Real.log_nonneg this]
  have hW_bd : ∀ n ∈ Finset.Ioc N (2 * N),
      ‖b_trunc n‖ ≤ (n.divisors.card : ℝ) * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) := by
    intro n hn
    have hn1 : 1 ≤ n := hN1.trans (Finset.mem_Ioc.mp hn).1.le
    rw [hb_def n]
    split_ifs
    · rw [inghamCoeff_def, norm_mul]
      calc ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ *
            ‖inghamSmoothingWeight ((n : ℝ) / Y)‖
          ≤ (n.divisors.card : ℝ) * (2 * Real.exp 2 * Real.log (2 * Y)) :=
            mul_le_mul (norm_inghamCoeff_divisor_part_le X n)
              (norm_inghamSmoothingWeight_div_le_log hY1 hn1) (norm_nonneg _)
              (Nat.cast_nonneg _)
        _ ≤ (n.divisors.card : ℝ) * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) := by gcongr
    · rw [norm_zero]; positivity
  have hterm_le : ∀ n ∈ Finset.Ioc N (2 * N),
      ‖b_trunc n‖ ^ 2 / (n : ℝ) ^ (2 * σ) ≤
        (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 * 2 * (N : ℝ) ^ (1 - 2 * σ) *
          ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) := by
    intro n hn
    have hn_lo : (N : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    have hn_hi : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hN_pos, hn_lo]
    have hb2 : ‖b_trunc n‖ ^ 2 ≤
        (n.divisors.card : ℝ) ^ 2 * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 := by
      have h1 := hW_bd n hn
      calc ‖b_trunc n‖ ^ 2 ≤
            ((n.divisors.card : ℝ) * (2 * Real.exp 2 * (3 * Real.log (2 * Q)))) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (b_trunc n)]) h1
        _ = (n.divisors.card : ℝ) ^ 2 * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 := by ring
    have hpow_n : (n : ℝ) ^ (-(2 * σ)) ≤ 2 * (N : ℝ) ^ (1 - 2 * σ) / (n : ℝ) := by
      have hNσ : (n : ℝ) ^ (-(2 * σ)) ≤ (N : ℝ) ^ (-(2 * σ)) :=
        Real.rpow_le_rpow_of_nonpos hN_pos hn_lo.le (by linarith only [hσ_half])
      have hdiv_2N : 1 ≤ 2 * (N : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr hn_hi
      calc (n : ℝ) ^ (-(2 * σ)) ≤ (N : ℝ) ^ (-(2 * σ)) := hNσ
        _ ≤ (N : ℝ) ^ (-(2 * σ)) * (2 * (N : ℝ) / (n : ℝ)) :=
            le_mul_of_one_le_right (Real.rpow_nonneg hN_pos.le _) hdiv_2N
        _ = 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 * σ))) / (n : ℝ) := by
            rw [Real.rpow_one]; ring
        _ = 2 * (N : ℝ) ^ (1 - 2 * σ) / (n : ℝ) := by
            rw [← Real.rpow_add hN_pos, ← sub_eq_add_neg]
    calc ‖b_trunc n‖ ^ 2 / (n : ℝ) ^ (2 * σ)
        = ‖b_trunc n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) := by
          rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      _ ≤ ((n.divisors.card : ℝ) ^ 2 * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2) *
            (2 * (N : ℝ) ^ (1 - 2 * σ) / (n : ℝ)) :=
          mul_le_mul hb2 hpow_n (Real.rpow_nonneg hn_pos.le _) (by positivity)
      _ = (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 * 2 * (N : ℝ) ^ (1 - 2 * σ) *
            ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) := by ring
  have hIsub : Finset.Ioc N (2 * N) ⊆ Finset.Icc 1 (2 * N) := fun n hn ↦ by
    rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hdiv_sum : ∑ n ∈ Finset.Ioc N (2 * N), (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ≤
      (12 * Real.log (2 * Q)) ^ 4 := by
    have hsub_le : ∑ n ∈ Finset.Ioc N (2 * N), (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ^ 2 / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hIsub fun _ _ _ ↦
        div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hdiv := Nat.sum_Icc_card_divisors_pow_div_le (M := 2 * N) (by omega) 2
    have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
    rw [hcast] at hdiv
    have hpow4 : (Real.log (2 * (N : ℝ)) + 1) ^ 4 ≤ (12 * Real.log (2 * Q)) ^ 4 :=
      pow_le_pow_left₀ hlog2N_nn hlogN 4
    simpa only [show 2 ^ 2 = 4 by norm_num] using hsub_le.trans (hdiv.trans hpow4)
  have hcoeff_sum :
      ∑ n ∈ Finset.Ioc N (2 * N), ‖b_trunc n‖ ^ 2 / (n : ℝ) ^ (2 * σ) ≤
        (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 * (12 * Real.log (2 * Q)) ^ 4 * 2 *
          (N : ℝ) ^ (1 - 2 * σ) := by
    calc ∑ n ∈ Finset.Ioc N (2 * N), ‖b_trunc n‖ ^ 2 / (n : ℝ) ^ (2 * σ)
        ≤ ∑ n ∈ Finset.Ioc N (2 * N), (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 * 2 *
            (N : ℝ) ^ (1 - 2 * σ) * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 * 2 * (N : ℝ) ^ (1 - 2 * σ) *
            ∑ n ∈ Finset.Ioc N (2 * N), (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 * 2 * (N : ℝ) ^ (1 - 2 * σ) *
            (12 * Real.log (2 * Q)) ^ 4 := by gcongr
      _ = _ := by ring
  have hN_pow : ((l : ℝ) * T + (N : ℝ)) * (N : ℝ) ^ (1 - 2 * σ) ≤
      Q * (X : ℝ) ^ (1 - 2 * σ) + (Y₁ : ℝ) ^ (2 - 2 * σ) := by
    have hN1_le : (N : ℝ) ^ (1 - 2 * σ) ≤ (X : ℝ) ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hX1) (by exact_mod_cast hXN)
        (by linarith only [hσ_half])
    have hN2_eq : (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) = (N : ℝ) ^ (2 - 2 * σ) := by
      calc (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - 2 * σ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) + (1 - 2 * σ)) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (2 - 2 * σ) := by congr 1; ring
    have hN2_le : (N : ℝ) ^ (2 - 2 * σ) ≤ (Y₁ : ℝ) ^ (2 - 2 * σ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hNY1)
        (by linarith only [hσ_lt])
    calc ((l : ℝ) * T + (N : ℝ)) * (N : ℝ) ^ (1 - 2 * σ)
        = Q * (N : ℝ) ^ (1 - 2 * σ) + (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) := by
          rw [hQ_eq]; ring
      _ ≤ Q * (X : ℝ) ^ (1 - 2 * σ) + (Y₁ : ℝ) ^ (2 - 2 * σ) := by
          rw [hN2_eq]; gcongr
  calc ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₁ χ,
        ‖∑ n ∈ Finset.Ioc N (2 * N), b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2
      ≤ C_H * (Real.log (2 * (N : ℝ)) + 1) * ((l : ℝ) * T + (N : ℝ)) *
          ∑ n ∈ Finset.Ioc N (2 * N), ‖b_trunc n‖ ^ 2 / (n : ℝ) ^ (2 * σ) := hhyb_j
    _ ≤ C_H * (12 * Real.log (2 * Q)) * ((l : ℝ) * T + (N : ℝ)) *
          ((2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 * (12 * Real.log (2 * Q)) ^ 4 * 2 *
            (N : ℝ) ^ (1 - 2 * σ)) := by gcongr
    _ = C_H * (12 * Real.log (2 * Q)) *
          (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 *
          (12 * Real.log (2 * Q)) ^ 4 * 2 *
          (((l : ℝ) * T + (N : ℝ)) * (N : ℝ) ^ (1 - 2 * σ)) := by ring
    _ ≤ _ := by gcongr

/-- Exponent combination for the Class I power terms `Q * X^{1 - 2σ} + Y₁^{2 - 2σ}`. -/
private lemma ingham_classI_power_combine {ε σ Q Y : ℝ} {X Y₁ : ℕ}
    (hε : 0 < ε) (hQ1 : 1 ≤ Q) (hσ_half : 1 / 2 ≤ σ) (hσ_lt : σ < 1)
    (hQX : Q ≤ (X : ℝ))
    (hY_eq : Y = Q ^ (3 / (2 * (2 - σ)))) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ Q ^ (3 / 2 : ℝ))
    (hY1_le : (Y₁ : ℝ) ≤ Y ^ (1 + min (1 / 8) (ε / 64))) :
    Q * (X : ℝ) ^ (1 - 2 * σ) + (Y₁ : ℝ) ^ (2 - 2 * σ) ≤
      2 * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4) := by
  let η : ℝ := min (1 / 8) (ε / 64)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith only [hε])
  have h1 : Q * (X : ℝ) ^ (1 - 2 * σ) ≤ Q ^ ((3 - 3 * σ) / (2 - σ)) := by
    have hX_pow : (X : ℝ) ^ (1 - 2 * σ) ≤ Q ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hQ1]) hQX (by linarith only [hσ_half])
    have hQ_eq : Q * Q ^ (1 - 2 * σ) = Q ^ (2 - 2 * σ) := by
      calc Q * Q ^ (1 - 2 * σ) = Q ^ (1 : ℝ) * Q ^ (1 - 2 * σ) := by rw [Real.rpow_one]
        _ = Q ^ ((1 : ℝ) + (1 - 2 * σ)) := (Real.rpow_add (by linarith only [hQ1]) _ _).symm
        _ = Q ^ (2 - 2 * σ) := by congr 1; ring
    have hexp : 2 - 2 * σ ≤ (3 - 3 * σ) / (2 - σ) :=
      two_sub_two_mul_le_ingham_exp hσ_half hσ_lt.le
    calc Q * (X : ℝ) ^ (1 - 2 * σ) ≤ Q * Q ^ (1 - 2 * σ) := by gcongr
      _ = Q ^ (2 - 2 * σ) := hQ_eq
      _ ≤ Q ^ ((3 - 3 * σ) / (2 - σ)) := Real.rpow_le_rpow_of_exponent_le hQ1 hexp
  have h2 : (Y₁ : ℝ) ^ (2 - 2 * σ) ≤ Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4) := by
    have hY1_pow : (Y₁ : ℝ) ^ (2 - 2 * σ) ≤ Y ^ ((1 + η) * (2 - 2 * σ)) := by
      calc (Y₁ : ℝ) ^ (2 - 2 * σ) ≤ (Y ^ (1 + η)) ^ (2 - 2 * σ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hY1_le (by linarith only [hσ_lt])
        _ = Y ^ ((1 + η) * (2 - 2 * σ)) := (Real.rpow_mul (by linarith only [hY1]) _ _).symm
    have hQ_pow : Y ^ ((1 + η) * (2 - 2 * σ)) ≤
        Q ^ (3 / (2 * (2 - σ)) * (2 - 2 * σ) + 3 * η) := by
      have hY_base : Y ^ ((1 + η) * (2 - 2 * σ)) =
          Y ^ (2 - 2 * σ) * Y ^ (η * (2 - 2 * σ)) := by
        rw [← Real.rpow_add (by linarith only [hY1])]; congr 1; ring
      have hleft : Y ^ (2 - 2 * σ) = Q ^ (3 / (2 * (2 - σ)) * (2 - 2 * σ)) := by
        rw [hY_eq, ← Real.rpow_mul (by linarith only [hQ1])]
      have hright : Y ^ (η * (2 - 2 * σ)) ≤ Q ^ (3 * η) := by
        have h1' : Y ^ (η * (2 - 2 * σ)) ≤ Y ^ (2 * η) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith only [hη_pos, hσ_half])
        have h2' : Y ^ (2 * η) ≤ (Q ^ (3 / 2 : ℝ)) ^ (2 * η) :=
          Real.rpow_le_rpow (by linarith only [hY1]) hY_hi (by positivity)
        have h3' : (Q ^ (3 / 2 : ℝ)) ^ (2 * η) = Q ^ (3 * η) := by
          rw [← Real.rpow_mul (by linarith only [hQ1])]; congr 1; ring
        exact h1'.trans (h2'.trans_eq h3')
      rw [hY_base, hleft, Real.rpow_add (by linarith only [hQ1])]
      exact mul_le_mul_of_nonneg_left hright (Real.rpow_nonneg (by linarith only [hQ1]) _)
    have hexp3η : 3 / (2 * (2 - σ)) * (2 - 2 * σ) + 3 * η ≤
        (3 - 3 * σ) / (2 - σ) + ε / 4 := by
      rw [ingham_classI_exp_eq (by linarith only [hσ_lt])]
      have hη_le : η ≤ ε / 64 := min_le_right _ _
      linarith only [hη_le, hε]
    exact hY1_pow.trans (hQ_pow.trans (Real.rpow_le_rpow_of_exponent_le hQ1 hexp3η))
  have h1' : Q ^ ((3 - 3 * σ) / (2 - σ)) ≤ Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith only [hε])
  linarith only [h1, h1', h2]

/-- Class I bound: dyadic decomposition of `(X, Y₁]` combined with the discrete hybrid mean-value
theorem and divisor-square sum estimate. -/
private lemma ingham_classI_family_bound {ε : ℝ} (hε : 0 < ε) :
    let δ₀ : ℝ := min (1 / 8) (ε / 8)
    let η : ℝ := min (1 / 8) (ε / 64)
    ∃ C_I : ℝ, 0 < C_I ∧
      ∀ {l : ℕ} [NeZero l] {σ T : ℝ} (R₁ : DirichletCharacter ℂ l → Finset ℂ),
        1 ≤ T → 4 ≤ (l : ℝ) * T → 1 / 2 + δ₀ ≤ σ → σ < 1 →
        let Q : ℝ := (l : ℝ) * T
        let X : ℕ := ⌈Q⌉₊
        let Y : ℝ := Q ^ (3 / (2 * (2 - σ)))
        let Y₁ : ℕ := ⌊Y ^ (1 + η)⌋₊
        X ≤ Y₁ →
        (∀ χ, ∀ ρ ∈ R₁ χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ χ, ∀ ρ₁ ∈ R₁ χ, ∀ ρ₂ ∈ R₁ χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
        (∀ χ, ∀ ρ ∈ R₁ χ,
          1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖) →
        ∑ χ : DirichletCharacter ℂ l, ((R₁ χ).card : ℝ) ≤
          C_I * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by
  intro δ₀ η
  obtain ⟨C_H, hC_H, hhyb⟩ := exists_sum_dirichletCharacter_discrete_hybrid_le
  let C_I : ℝ := 16 * 6 * 6 * C_H * 12 * (2 * Real.exp 2 * 3) ^ 2 * 12 ^ 4 * 2 * 2 *
    ((ε / 36 : ℝ)⁻¹) ^ 9 * (2 : ℝ) ^ (ε / 4)
  refine ⟨C_I, by positivity, ?_⟩
  intro l _ σ T R₁ hT hQ4 hσ_lo hσ_lt Q X Y Y₁ hXY hR_box hR_sep hR_low
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith only [hε])
  have hσ_half : 1 / 2 ≤ σ := by linarith only [hσ_lo, hδ₀_pos]
  have hQ1 : 1 ≤ Q := by linarith only [hQ4]
  have hX1 : 1 ≤ X := Nat.one_le_ceil_iff.mpr (by linarith only [hQ1])
  have hQX : Q ≤ (X : ℝ) := Nat.le_ceil Q
  have hden_pos : 0 < 2 * (2 - σ) := by linarith only [hσ_lt]
  have hY1 : 1 ≤ Y := Real.one_le_rpow hQ1 (by positivity)
  have hY_hi : Y ≤ Q ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith only [hσ_lt])
  have hY1_le : (Y₁ : ℝ) ≤ Y ^ (1 + η) := Nat.floor_le (Real.rpow_nonneg (by linarith only [hY1]) _)
  have hY1_ge1 : 1 ≤ Y₁ := hX1.trans hXY
  have hlog_nn : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith only [hQ4])
  obtain ⟨hK1, h16_sum⟩ := ingham_classI_dyadic_cover R₁ hX1 hXY hR_low
  set K : ℕ := Nat.clog 2 (Y₁ / X + 1)
  set b_trunc : ℕ → ℂ := fun n ↦ if n ≤ Y₁ then inghamCoeff X Y n else 0
  have hη_hi : η ≤ 1 / 8 := min_le_left _ _
  have hY1_2Q : (Y₁ : ℝ) ≤ (2 * Q) ^ (2 : ℕ) := by
    have hη_pos : 0 < η := lt_min (by norm_num) (by linarith only [hε])
    calc (Y₁ : ℝ) ≤ Y ^ (1 + η) := hY1_le
      _ ≤ (Q ^ (3 / 2 : ℝ)) ^ (1 + η) :=
          Real.rpow_le_rpow (by linarith only [hY1]) hY_hi (by linarith only [hη_pos])
      _ = Q ^ (3 / 2 * (1 + η)) := (Real.rpow_mul (by linarith only [hQ1]) _ _).symm
      _ ≤ Q ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by nlinarith only [hη_hi])
      _ = Q ^ (2 : ℕ) := Real.rpow_natCast Q 2
      _ ≤ (2 * Q) ^ (2 : ℕ) := by gcongr; linarith only [hQ1]
  have hK_bd : (K : ℝ) ≤ 6 * Real.log (2 * Q) := by
    have hpow : 2 ^ (K - 1) ≤ Y₁ / X := by
      have hgt1 : 1 < Y₁ / X + 1 := Nat.lt_add_of_pos_left (Nat.div_pos hXY hX1)
      have hlt := Nat.pow_pred_clog_lt_self 2 hgt1
      simpa only [Nat.pred_eq_sub_one, K] using Nat.lt_succ_iff.mp hlt
    have hpow_Y1 : (2 : ℝ) ^ (K - 1 : ℕ) ≤ (Y₁ : ℝ) := by
      exact_mod_cast hpow.trans (Nat.div_le_self Y₁ X)
    have hlogK : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Y₁ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow_Y1
      rwa [Real.log_pow] at h1
    have hlog_Y1 : Real.log (Y₁ : ℝ) ≤ 2 * Real.log (2 * Q) := by
      have h1 := Real.log_le_log (by exact_mod_cast hY1_ge1) hY1_2Q
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hK_sub1 : ((K - 1 : ℕ) : ℝ) ≤ 4 * Real.log (2 * Q) := by
      have h1 : ((K - 1 : ℕ) : ℝ) * (1 / 2) ≤ 2 * Real.log (2 * Q) := by
        nlinarith only [one_half_le_log_two, Nat.cast_nonneg (α := ℝ) (K - 1), hlogK, hlog_Y1]
      linarith only [h1]
    have h1_2log : 1 ≤ 2 * Real.log (2 * Q) := by
      have h1 := Real.log_le_log (by norm_num) (by linarith only [hQ4] : (2 : ℝ) ≤ 2 * Q)
      linarith only [one_half_le_log_two, h1]
    have hK_eq : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hK1).symm
    linarith only [hK_eq, hK_sub1, h1_2log]
  have hlogY_bd : Real.log (2 * Y) ≤ 3 * Real.log (2 * Q) := by
    have h2Y : 2 * Y ≤ (2 * Q) ^ (3 : ℕ) := by
      have hQ2 : Q ^ (3 / 2 : ℝ) ≤ Q ^ ((2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      rw [Real.rpow_natCast] at hQ2
      calc 2 * Y ≤ 2 * Q ^ 2 := by linarith only [hY_hi, hQ2]
        _ ≤ 8 * Q ^ 3 := by nlinarith only [hQ1]
        _ = (2 * Q) ^ (3 : ℕ) := by ring
    have h1 := Real.log_le_log (by positivity) h2Y
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hQY_pow : Q * (X : ℝ) ^ (1 - 2 * σ) + (Y₁ : ℝ) ^ (2 - 2 * σ) ≤
      2 * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4) :=
    ingham_classI_power_combine hε hQ1 hσ_half hσ_lt hQX rfl hY1 hY_hi hY1_le
  have hsum_j :
      ∑ j ∈ Finset.range K,
          ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₁ χ,
            ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
              b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
        (K : ℝ) * (C_H * (12 * Real.log (2 * Q)) * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 *
          (12 * Real.log (2 * Q)) ^ 4 * 2 * (2 * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4))) := by
    have h_each : ∀ j ∈ Finset.range K,
        ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₁ χ,
            ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
              b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
          C_H * (12 * Real.log (2 * Q)) * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 *
            (12 * Real.log (2 * Q)) ^ 4 * 2 * (2 * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4)) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      have hXN : X ≤ 2 ^ j * X := Nat.le_mul_of_pos_left X (pow_pos (by norm_num) j)
      have hNY1 : 2 ^ j * X ≤ Y₁ := by
        have hpow : 2 ^ j < Y₁ / X + 1 := Nat.pow_lt_of_lt_clog hjK
        exact (Nat.mul_le_mul_right X (Nat.lt_succ_iff.mp hpow)).trans (Nat.div_mul_le_self Y₁ X)
      have hblk := ingham_classI_dyadic_block_le hhyb R₁ b_trunc (fun _ ↦ rfl) hC_H hT hQ4 rfl
        hσ_half hσ_lt hX1 hXN hNY1 hY1 hY1_2Q hlogY_bd hR_box hR_sep
      exact hblk.trans (by gcongr)
    calc ∑ j ∈ Finset.range K,
            ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₁ χ,
              ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
                b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2
        ≤ ∑ _j ∈ Finset.range K,
            (C_H * (12 * Real.log (2 * Q)) * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 *
              (12 * Real.log (2 * Q)) ^ 4 * 2 * (2 * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4))) :=
          Finset.sum_le_sum h_each
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlog9 : (Real.log (2 * Q)) ^ 9 ≤
      ((ε / 36 : ℝ)⁻¹) ^ 9 * (2 : ℝ) ^ (ε / 4) * Q ^ (ε / 4) := by
    have h1 : Real.log (2 * Q) ≤ (ε / 36 : ℝ)⁻¹ * (2 * Q) ^ (ε / 36 : ℝ) :=
      log_le_inv_mul_rpow (by linarith only [hQ4]) (by linarith only [hε])
    have h2 : (Real.log (2 * Q)) ^ 9 ≤ ((ε / 36 : ℝ)⁻¹ * (2 * Q) ^ (ε / 36 : ℝ)) ^ 9 :=
      pow_le_pow_left₀ hlog_nn h1 9
    have hpow9 : ((2 * Q) ^ (ε / 36 : ℝ)) ^ 9 = (2 : ℝ) ^ (ε / 4) * Q ^ (ε / 4) := by
      rw [← Real.rpow_natCast ((2 * Q) ^ (ε / 36 : ℝ)) 9,
        ← Real.rpow_mul (by linarith only [hQ4]),
        show (ε / 36 : ℝ) * (9 : ℕ) = ε / 4 by push_cast; ring,
        Real.mul_rpow (by norm_num) (by linarith only [hQ4])]
    calc (Real.log (2 * Q)) ^ 9 ≤ ((ε / 36 : ℝ)⁻¹) ^ 9 * ((2 * Q) ^ (ε / 36 : ℝ)) ^ 9 := by
          rwa [mul_pow] at h2
      _ = ((ε / 36 : ℝ)⁻¹) ^ 9 * (2 : ℝ) ^ (ε / 4) * Q ^ (ε / 4) := by rw [hpow9]; ring
  have hpow_tot : Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4) * Q ^ (ε / 4) =
      Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by
    rw [← Real.rpow_add (by linarith only [hQ1])]; congr 1; ring
  calc ∑ χ : DirichletCharacter ℂ l, ((R₁ χ).card : ℝ)
      ≤ 16 * (K : ℝ) * ∑ j ∈ Finset.range K,
          ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₁ χ,
            ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
              b_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 := h16_sum
    _ ≤ 16 * (6 * Real.log (2 * Q)) * ((6 * Real.log (2 * Q)) *
          (C_H * (12 * Real.log (2 * Q)) * (2 * Real.exp 2 * (3 * Real.log (2 * Q))) ^ 2 *
            (12 * Real.log (2 * Q)) ^ 4 * 2 * (2 * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4)))) := by
        gcongr
        exact hsum_j.trans (mul_le_mul_of_nonneg_right hK_bd (by positivity))
    _ = (16 * 6 * 6 * C_H * 12 * (2 * Real.exp 2 * 3) ^ 2 * 12 ^ 4 * 2 * 2) *
          (Real.log (2 * Q)) ^ 9 * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4) := by ring
    _ ≤ (16 * 6 * 6 * C_H * 12 * (2 * Real.exp 2 * 3) ^ 2 * 12 ^ 4 * 2 * 2) *
          (((ε / 36 : ℝ)⁻¹) ^ 9 * (2 : ℝ) ^ (ε / 4) * Q ^ (ε / 4)) *
          Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4) := by gcongr
    _ = C_I * (Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 4) * Q ^ (ε / 4)) := by dsimp only [C_I]; ring
    _ = C_I * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by rw [hpow_tot]

/-! ### Section 3: Class II fourth-moment / mollifier bound and combined family bound -/

/-- Pointwise Class II reduction via two Cauchy–Schwarz steps on `[-V₀, V₀]`. -/
private lemma ingham_classII_pointwise {σ Y V₀ K_δ c₀ : ℝ}
    (hY_pos : 0 < Y) (hV₀_nn : 0 ≤ V₀) (hK_δ_pos : 0 < K_δ)
    (hc₀_eq : c₀ = 1 / (512 * K_δ ^ 4))
    {L_fn M_fn : ℝ → ℝ} (hL_cont : Continuous L_fn) (hM_cont : Continuous M_fn)
    {γ : ℝ}
    (hlow : 1 / 4 ≤ K_δ * Y ^ (1 / 2 - σ) *
      ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) * M_fn (γ + v)) :
    c₀ ^ (1 / 3 : ℝ) ≤
      Y ^ ((2 - 4 * σ) / 3) *
        (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) ^ 4) ^ (1 / 3 : ℝ) *
        (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * M_fn (γ + v) ^ 2) ^ (2 / 3 : ℝ) := by
  have hc₀_pos : 0 < c₀ := by rw [hc₀_eq]; positivity
  have hgauss_V₀ : ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) ≤ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith only [hV₀_nn])]
    have hset : ∫ v in Set.Ioc (-V₀) V₀, Real.exp (-v ^ 2) ≤ ∫ v : ℝ, Real.exp (-v ^ 2) :=
      MeasureTheory.setIntegral_le_integral (by
        simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq zero_lt_one)
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hval : ∫ v : ℝ, Real.exp (-v ^ 2) = Real.sqrt Real.pi := by
      simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
    have hsqrt_le : Real.sqrt Real.pi ≤ 2 := by
      calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_lt_four.le
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [hset, hval, hsqrt_le]
  let I_core : ℝ := ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) * M_fn (γ + v)
  let I_L2 : ℝ := ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) ^ 2
  let I_L4 : ℝ := ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L_fn (γ + v) ^ 4
  let I_M2 : ℝ := ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * M_fn (γ + v) ^ 2
  have hE_cont : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2 / 2) :=
    Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)
  have hLg_cont : Continuous fun v : ℝ ↦ L_fn (γ + v) :=
    hL_cont.comp (continuous_const.add continuous_id)
  have hMg_cont : Continuous fun v : ℝ ↦ M_fn (γ + v) :=
    hM_cont.comp (continuous_const.add continuous_id)
  have hEL_cont : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2 / 2) * L_fn (γ + v) :=
    hE_cont.mul hLg_cont
  have hEM_cont : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2 / 2) * M_fn (γ + v) :=
    hE_cont.mul hMg_cont
  have hEL2_cont : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2 / 2) * L_fn (γ + v) ^ 2 :=
    hE_cont.mul (hLg_cont.pow 2)
  have hE_sq : ∀ v : ℝ, Real.exp (-v ^ 2 / 2) ^ 2 = Real.exp (-v ^ 2) := fun v ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hCS1 : I_core ^ 2 ≤ I_L2 * I_M2 := by
    have h := intervalIntegral_mul_sq_le (a := -V₀) (b := V₀) (by linarith only [hV₀_nn])
      hEL_cont.continuousOn hEM_cont.continuousOn
    have h0 : (∫ x in (-V₀)..V₀,
        (Real.exp (-x ^ 2 / 2) * L_fn (γ + x)) *
          (Real.exp (-x ^ 2 / 2) * M_fn (γ + x))) = I_core :=
      intervalIntegral.integral_congr fun x _ ↦ by
        calc (Real.exp (-x ^ 2 / 2) * L_fn (γ + x)) *
              (Real.exp (-x ^ 2 / 2) * M_fn (γ + x))
            = Real.exp (-x ^ 2 / 2) ^ 2 * L_fn (γ + x) * M_fn (γ + x) := by ring
          _ = Real.exp (-x ^ 2) * L_fn (γ + x) * M_fn (γ + x) := by rw [hE_sq x]
    have h1 : (∫ x in (-V₀)..V₀, (Real.exp (-x ^ 2 / 2) * L_fn (γ + x)) ^ 2) = I_L2 :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [mul_pow, hE_sq x]
    have h2 : (∫ x in (-V₀)..V₀, (Real.exp (-x ^ 2 / 2) * M_fn (γ + x)) ^ 2) = I_M2 :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [mul_pow, hE_sq x]
    rwa [h0, h1, h2] at h
  have hIL4_nn : 0 ≤ I_L4 := intervalIntegral.integral_nonneg (by linarith only [hV₀_nn])
    fun _ _ ↦ by positivity
  have hIM2_nn : 0 ≤ I_M2 := intervalIntegral.integral_nonneg (by linarith only [hV₀_nn])
    fun _ _ ↦ by positivity
  have hCS2 : I_L2 ^ 2 ≤ 2 * I_L4 := by
    have h := intervalIntegral_mul_sq_le (a := -V₀) (b := V₀) (by linarith only [hV₀_nn])
      hE_cont.continuousOn hEL2_cont.continuousOn
    have h0 : (∫ x in (-V₀)..V₀,
        Real.exp (-x ^ 2 / 2) * (Real.exp (-x ^ 2 / 2) * L_fn (γ + x) ^ 2)) = I_L2 :=
      intervalIntegral.integral_congr fun x _ ↦ by
        calc Real.exp (-x ^ 2 / 2) * (Real.exp (-x ^ 2 / 2) * L_fn (γ + x) ^ 2)
            = Real.exp (-x ^ 2 / 2) ^ 2 * L_fn (γ + x) ^ 2 := by ring
          _ = Real.exp (-x ^ 2) * L_fn (γ + x) ^ 2 := by rw [hE_sq x]
    have h1 : (∫ x in (-V₀)..V₀, Real.exp (-x ^ 2 / 2) ^ 2) =
        ∫ x in (-V₀)..V₀, Real.exp (-x ^ 2) :=
      intervalIntegral.integral_congr fun x _ ↦ hE_sq x
    have h2 : (∫ x in (-V₀)..V₀, (Real.exp (-x ^ 2 / 2) * L_fn (γ + x) ^ 2) ^ 2) = I_L4 :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [mul_pow, hE_sq x]; ring_nf
    rw [h0, h1, h2] at h
    exact h.trans (mul_le_mul_of_nonneg_right hgauss_V₀ hIL4_nn)
  have hIC4 : I_core ^ 4 ≤ 2 * I_L4 * I_M2 ^ 2 := by
    have hsq : (I_core ^ 2) ^ 2 ≤ (I_L2 * I_M2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hCS1 2
    calc I_core ^ 4 = (I_core ^ 2) ^ 2 := by ring
      _ ≤ I_L2 ^ 2 * I_M2 ^ 2 := by rwa [mul_pow] at hsq
      _ ≤ (2 * I_L4) * I_M2 ^ 2 := mul_le_mul_of_nonneg_right hCS2 (sq_nonneg _)
      _ = 2 * I_L4 * I_M2 ^ 2 := by ring
  have hlow4 : (1 / 4 : ℝ) ^ 4 ≤ (K_δ * Y ^ (1 / 2 - σ) * I_core) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hlow 4
  have hYpow4 : (Y ^ (1 / 2 - σ)) ^ 4 = Y ^ (2 - 4 * σ) := by
    rw [← Real.rpow_natCast (Y ^ (1 / 2 - σ)) 4, ← Real.rpow_mul hY_pos.le]
    congr 1; push_cast; ring
  have hc0_le : c₀ ≤ Y ^ (2 - 4 * σ) * I_L4 * I_M2 ^ 2 := by
    have h1 : (1 / 4 : ℝ) ^ 4 ≤ K_δ ^ 4 * Y ^ (2 - 4 * σ) * (2 * I_L4 * I_M2 ^ 2) := by
      calc (1 / 4 : ℝ) ^ 4 ≤ K_δ ^ 4 * (Y ^ (1 / 2 - σ)) ^ 4 * I_core ^ 4 := by
            simpa only [mul_pow] using hlow4
        _ = K_δ ^ 4 * Y ^ (2 - 4 * σ) * I_core ^ 4 := by rw [hYpow4]
        _ ≤ K_δ ^ 4 * Y ^ (2 - 4 * σ) * (2 * I_L4 * I_M2 ^ 2) :=
            mul_le_mul_of_nonneg_left hIC4 (by positivity)
    have h2 : (1 / 4 : ℝ) ^ 4 = 2 * K_δ ^ 4 * c₀ := by
      rw [hc₀_eq]
      have hKne : K_δ ≠ 0 := hK_δ_pos.ne'
      field_simp [hKne]; norm_num
    rw [h2] at h1
    nlinarith only [h1, pow_pos hK_δ_pos 4]
  have hrpow := Real.rpow_le_rpow hc₀_pos.le hc0_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hY_3 : (Y ^ (2 - 4 * σ)) ^ (1 / 3 : ℝ) = Y ^ ((2 - 4 * σ) / 3) := by
    rw [← Real.rpow_mul hY_pos.le]; congr 1; ring
  have hM_23 : (I_M2 ^ 2) ^ (1 / 3 : ℝ) = I_M2 ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast I_M2 2, ← Real.rpow_mul hIM2_nn]
    congr 1; push_cast; ring
  calc c₀ ^ (1 / 3 : ℝ)
      ≤ (Y ^ (2 - 4 * σ) * I_L4 * I_M2 ^ 2) ^ (1 / 3 : ℝ) := hrpow
    _ = (Y ^ (2 - 4 * σ) * I_L4) ^ (1 / 3 : ℝ) * (I_M2 ^ 2) ^ (1 / 3 : ℝ) :=
        Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hY_pos.le _) hIL4_nn) (sq_nonneg _)
    _ = (Y ^ (2 - 4 * σ)) ^ (1 / 3 : ℝ) * I_L4 ^ (1 / 3 : ℝ) * (I_M2 ^ 2) ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hY_pos.le _) hIL4_nn]
    _ = Y ^ ((2 - 4 * σ) / 3) * I_L4 ^ (1 / 3 : ℝ) * I_M2 ^ (2 / 3 : ℝ) := by
        rw [hY_3, hM_23]

/-- Summed shifted Class II fourth-moment bound over `[-(T + V₀), T + V₀]`. -/
private lemma ingham_classII_sum_L_le {l : ℕ} [NeZero l] {C₄ ε₁ Q T V₀ : ℝ}
    (R₂ : DirichletCharacter ℂ l → Finset ℂ)
    (hC₄ : 0 < C₄) (hε₁ : 0 < ε₁) (hQ1 : 1 ≤ Q) (hT : 1 ≤ T) (hV₀ : 0 ≤ V₀)
    (hlT_ext : (l : ℝ) * (T + V₀) ≤ (2 * Q ^ (1 + ε₁) / 2 + 0) ∨ True)
    (h4_bd : ∀ (l' : ℕ) [NeZero l'] (T' : ℝ), 1 ≤ T' →
      ∑ χ : DirichletCharacter ℂ l',
        ∫ t in (-T')..T', ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 ≤
          C₄ * ((l' : ℝ) * T') ^ (1 + ε₁))
    {C_T : ℝ} (hC_T : 0 < C_T) (hlT_bd : (l : ℝ) * (T + V₀) ≤ C_T * Q ^ (1 + ε₁))
    (hR_im : ∀ χ, ∀ ρ ∈ R₂ χ, |ρ.im| ≤ T)
    (hR_sep : ∀ χ, ∀ ρ₁ ∈ R₂ χ, ∀ ρ₂ ∈ R₂ χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    ∑ p ∈ Finset.univ.sigma R₂,
        ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
          ‖p.1.LFunction ((1 / 2 : ℂ) + ((p.2.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 4 ≤
      4 * C₄ * C_T ^ (1 + ε₁) * Q ^ ((1 + ε₁) ^ 2) := by
  let _ := hlT_ext
  let T_ext : ℝ := T + V₀
  have hT_ext_ge1 : 1 ≤ T_ext := by dsimp only [T_ext]; linarith only [hT, hV₀]
  have hshift : ∀ χ : DirichletCharacter ℂ l,
      ∑ ρ ∈ R₂ χ, ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
          ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 4 ≤
        4 * ∫ u in (-T_ext)..T_ext,
          ‖χ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 4 := fun χ ↦
    sum_intervalIntegral_exp_neg_sq_shift_le hV₀ (by linarith only [hT])
      ((continuous_norm_LFunction_half χ).pow 4) (fun t ↦ pow_nonneg (norm_nonneg _) 4)
      (hR_im χ) (hR_sep χ)
  have h4_T := h4_bd l T_ext hT_ext_ge1
  have hQ_pow : ((l : ℝ) * T_ext) ^ (1 + ε₁) ≤ C_T ^ (1 + ε₁) * Q ^ ((1 + ε₁) ^ 2) := by
    calc ((l : ℝ) * T_ext) ^ (1 + ε₁) ≤ (C_T * Q ^ (1 + ε₁)) ^ (1 + ε₁) :=
          Real.rpow_le_rpow (by positivity) hlT_bd (by linarith only [hε₁])
      _ = C_T ^ (1 + ε₁) * (Q ^ (1 + ε₁)) ^ (1 + ε₁) :=
          Real.mul_rpow hC_T.le (Real.rpow_nonneg (by linarith only [hQ1]) _)
      _ = C_T ^ (1 + ε₁) * Q ^ ((1 + ε₁) ^ 2) := by
          rw [← Real.rpow_mul (by linarith only [hQ1]), sq]
  rw [(Finset.sum_sigma' Finset.univ R₂ (fun χ ρ ↦
    ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
      ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 4)).symm]
  calc ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₂ χ,
          ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
            ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 4
      ≤ ∑ χ : DirichletCharacter ℂ l, 4 * ∫ u in (-T_ext)..T_ext,
          ‖χ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 4 :=
        Finset.sum_le_sum fun χ _ ↦ hshift χ
    _ = 4 * ∑ χ : DirichletCharacter ℂ l, ∫ u in (-T_ext)..T_ext,
          ‖χ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 4 := by rw [← Finset.mul_sum]
    _ ≤ 4 * (C₄ * ((l : ℝ) * T_ext) ^ (1 + ε₁)) := by gcongr
    _ ≤ 4 * (C₄ * (C_T ^ (1 + ε₁) * Q ^ ((1 + ε₁) ^ 2))) := by gcongr
    _ = 4 * C₄ * C_T ^ (1 + ε₁) * Q ^ ((1 + ε₁) ^ 2) := by ring

/-- Summed shifted Class II mollifier mean-square bound over `[-(T + V₀), T + V₀]`. -/
private lemma ingham_classII_sum_M_le {l : ℕ} [NeZero l] {C_M ε₁ Q T V₀ C_T : ℝ} {X : ℕ}
    (R₂ : DirichletCharacter ℂ l → Finset ℂ)
    (hmoll_bd : ∀ {q : ℕ} [NeZero q] {T' : ℝ} {X' : ℕ}, 1 ≤ T' → 1 ≤ X' →
      ∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T')..T',
          ‖∑ m ∈ Finset.Icc 1 X',
            (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-((1 / 2 : ℂ) + t * I))‖ ^ 2 ≤
          C_M * (q * T' + X') * (Real.log (2 * X') + 1))
    (hC_M : 0 < C_M) (hε₁ : 0 < ε₁) (hQ4 : 4 ≤ Q) (hT : 1 ≤ T) (hV₀ : 0 ≤ V₀)
    (hX1 : 1 ≤ X) (hXQ : (X : ℝ) ≤ 2 * Q)
    (hC_T : 0 < C_T) (hlT_bd : (l : ℝ) * (T + V₀) ≤ C_T * Q ^ (1 + ε₁))
    (hR_im : ∀ χ, ∀ ρ ∈ R₂ χ, |ρ.im| ≤ T)
    (hR_sep : ∀ χ, ∀ ρ₁ ∈ R₂ χ, ∀ ρ₂ ∈ R₂ χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    ∑ p ∈ Finset.univ.sigma R₂,
        ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
          ‖truncatedMoebiusMollifier p.1 X
            ((1 / 2 : ℂ) + ((p.2.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      4 * C_M * (C_T + 2) * (3 * ε₁⁻¹ * (2 : ℝ) ^ ε₁) * Q ^ (1 + 2 * ε₁) := by
  let T_ext : ℝ := T + V₀
  have hQ1 : 1 ≤ Q := by linarith only [hQ4]
  have hT_ext_ge1 : 1 ≤ T_ext := by dsimp only [T_ext]; linarith only [hT, hV₀]
  have hshift : ∀ χ : DirichletCharacter ℂ l,
      ∑ ρ ∈ R₂ χ, ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
          ‖truncatedMoebiusMollifier χ X
            ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
        4 * ∫ u in (-T_ext)..T_ext,
          ‖truncatedMoebiusMollifier χ X
            ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := fun χ ↦
    sum_intervalIntegral_exp_neg_sq_shift_le hV₀ (by linarith only [hT])
      ((continuous_norm_truncatedMoebiusMollifier_half χ X).pow 2)
      (fun t ↦ pow_nonneg (norm_nonneg _) 2) (hR_im χ) (hR_sep χ)
  have hmoll_eq : ∑ χ : DirichletCharacter ℂ l,
        ∫ u in (-T_ext)..T_ext,
          ‖truncatedMoebiusMollifier χ X
            ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      C_M * ((l : ℝ) * T_ext + X) * (Real.log (2 * X) + 1) := by
    have hb := hmoll_bd (q := l) (T' := T_ext) (X' := X) hT_ext_ge1 hX1
    refine (Finset.sum_le_sum fun χ _ ↦
      le_of_eq (intervalIntegral.integral_congr fun u _ ↦ ?_)).trans hb
    rw [truncatedMoebiusMollifier_def]
  have hTX_bd : (l : ℝ) * T_ext + (X : ℝ) ≤ (C_T + 2) * Q ^ (1 + ε₁) := by
    have hQ_le : Q ≤ Q ^ (1 + ε₁) := by
      calc Q = Q ^ (1 : ℝ) := (Real.rpow_one Q).symm
        _ ≤ Q ^ (1 + ε₁) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith only [hε₁])
    linarith only [hlT_bd, hXQ, hQ_le]
  have hlogX_bd : Real.log (2 * (X : ℝ)) + 1 ≤ 3 * ε₁⁻¹ * (2 : ℝ) ^ ε₁ * Q ^ ε₁ := by
    have h2X : 2 * (X : ℝ) ≤ 4 * Q := by linarith only [hXQ]
    have h1 : Real.log (2 * (X : ℝ)) + 1 ≤ Real.log (4 * Q) + 1 :=
      add_le_add (Real.log_le_log (by positivity) h2X) le_rfl
    have h2 : Real.log (4 * Q) + 1 = Real.log 2 + Real.log (2 * Q) + 1 := by
      rw [show (4 * Q : ℝ) = 2 * (2 * Q) by ring,
        Real.log_mul (by norm_num) (by linarith only [hQ1])]
    have h3 : Real.log 2 ≤ Real.log (2 * Q) :=
      Real.log_le_log (by norm_num) (by linarith only [hQ1])
    have hlog2Q_ge1 : 1 ≤ Real.log (2 * Q) := by
      have h8 : (2 : ℝ) ^ (2 : ℕ) ≤ 2 * Q := by norm_num; linarith only [hQ4]
      have hlog := Real.log_le_log (by positivity) h8
      rw [Real.log_pow, Nat.cast_ofNat] at hlog
      linarith only [one_half_le_log_two, hlog]
    have h4 : Real.log (2 * Q) ≤ ε₁⁻¹ * (2 : ℝ) ^ ε₁ * Q ^ ε₁ := by
      calc Real.log (2 * Q) ≤ ε₁⁻¹ * (2 * Q) ^ ε₁ :=
            log_le_inv_mul_rpow (by linarith only [hQ4]) hε₁
        _ = ε₁⁻¹ * (2 : ℝ) ^ ε₁ * Q ^ ε₁ := by
            rw [Real.mul_rpow (by norm_num) (by linarith only [hQ1])]; ring
    linarith only [h1, h2, h3, hlog2Q_ge1, h4]
  have hlogX_nn : 0 ≤ Real.log (2 * (X : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
    linarith [Real.log_nonneg this]
  have hpow_add : Q ^ (1 + ε₁) * Q ^ ε₁ = Q ^ (1 + 2 * ε₁) := by
    rw [← Real.rpow_add (by linarith only [hQ1])]; congr 1; ring
  rw [(Finset.sum_sigma' Finset.univ R₂ (fun χ ρ ↦
    ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
      ‖truncatedMoebiusMollifier χ X
        ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 2)).symm]
  calc ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R₂ χ,
          ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
            ‖truncatedMoebiusMollifier χ X
              ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 2
      ≤ ∑ χ : DirichletCharacter ℂ l, 4 * ∫ u in (-T_ext)..T_ext,
          ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 :=
        Finset.sum_le_sum fun χ _ ↦ hshift χ
    _ = 4 * ∑ χ : DirichletCharacter ℂ l, ∫ u in (-T_ext)..T_ext,
          ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * (C_M * ((l : ℝ) * T_ext + X) * (Real.log (2 * X) + 1)) := by gcongr
    _ ≤ 4 * (C_M * ((C_T + 2) * Q ^ (1 + ε₁)) * (3 * ε₁⁻¹ * (2 : ℝ) ^ ε₁ * Q ^ ε₁)) := by
        gcongr
    _ = 4 * C_M * (C_T + 2) * (3 * ε₁⁻¹ * (2 : ℝ) ^ ε₁) * (Q ^ (1 + ε₁) * Q ^ ε₁) := by ring
    _ = 4 * C_M * (C_T + 2) * (3 * ε₁⁻¹ * (2 : ℝ) ^ ε₁) * Q ^ (1 + 2 * ε₁) := by rw [hpow_add]

/-- Class II bound: twice-applied Cauchy–Schwarz, weighted AM–GM, shifted `1`-separated
Gaussian sums, the fourth-moment hypothesis on `[-(T + V₀), T + V₀]`, and the critical-line
mollifier mean-square bound. -/
private lemma ingham_classII_family_bound {ε A₀ B₀ : ℝ} (hε : 0 < ε)
    (_hA₀ : 1 ≤ A₀) (_hB₀ : 1 ≤ B₀)
    (h4 : ∀ ε' : ℝ, 0 < ε' → ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (l : ℕ) [NeZero l] (T : ℝ), 1 ≤ T →
        ∑ χ : DirichletCharacter ℂ l,
          ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 ≤
            C₄ * ((l : ℝ) * T) ^ (1 + ε')) :
    let δ₀ : ℝ := min (1 / 8) (ε / 8)
    ∃ C_II : ℝ, 0 < C_II ∧
      ∀ {l : ℕ} [NeZero l] {σ T : ℝ} (R₂ : DirichletCharacter ℂ l → Finset ℂ),
        1 ≤ T → 4 ≤ (l : ℝ) * T → 1 / 2 + δ₀ ≤ σ → σ < 1 →
        let Q : ℝ := (l : ℝ) * T
        let X : ℕ := ⌈Q⌉₊
        let Y : ℝ := Q ^ (3 / (2 * (2 - σ)))
        let V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q)) + 2
        (∀ χ, ∀ ρ ∈ R₂ χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ χ, ∀ ρ₁ ∈ R₂ χ, ∀ ρ₂ ∈ R₂ χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
        (∀ χ, ∀ ρ ∈ R₂ χ,
          1 / 4 ≤ (Real.exp 1 / (2 * Real.pi * δ₀)) * Y ^ (1 / 2 - σ) *
            ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
              ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
              ‖truncatedMoebiusMollifier χ X
                ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖) →
        ∑ χ : DirichletCharacter ℂ l, ((R₂ χ).card : ℝ) ≤
          C_II * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by
  intro δ₀
  let ε₁ : ℝ := min 1 (ε / 16)
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (by linarith only [hε])
  have hε₁_le1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁_le : ε₁ ≤ ε / 16 := min_le_right _ _
  obtain ⟨C₄, hC₄, h4_bd⟩ := h4 ε₁ hε₁_pos
  obtain ⟨C_M, hC_M, hmoll_bd⟩ := exists_sum_integral_norm_mollifier_sq_le
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith only [hε])
  let K_δ : ℝ := Real.exp 1 / (2 * Real.pi * δ₀)
  have hK_δ_pos : 0 < K_δ := by positivity
  let c₀ : ℝ := 1 / (512 * K_δ ^ 4)
  have hc₀_pos : 0 < c₀ := by positivity
  let C_V : ℝ := 2 * (A₀ + B₀ + 3) + 4
  have hC_V_pos : 0 < C_V := by linarith only [_hA₀, _hB₀]
  let C_T : ℝ := C_V * ε₁⁻¹ * (2 : ℝ) ^ ε₁
  have hC_T_pos : 0 < C_T := by positivity
  let C_L_fac : ℝ := (4 * C₄ * C_T ^ (1 + ε₁)) ^ (1 / 3 : ℝ)
  let C_M_fac : ℝ := (4 * C_M * (C_T + 2) * (3 * ε₁⁻¹ * (2 : ℝ) ^ ε₁)) ^ (2 / 3 : ℝ)
  let C_II : ℝ := c₀ ^ (-(1 / 3 : ℝ)) * C_L_fac * C_M_fac
  refine ⟨C_II, by positivity, ?_⟩
  intro l _ σ T R₂ hT hQ4 hσ_lo hσ_lt Q X Y V₀ hR_box hR_sep hR_low
  have hQ1 : 1 ≤ Q := by linarith only [hQ4]
  have hX1 : 1 ≤ X := Nat.one_le_ceil_iff.mpr (by linarith only [hQ1])
  have hXQ : (X : ℝ) ≤ 2 * Q := by
    have : (X : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith only [hQ1])
    linarith only [this, hQ1]
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by linarith only [hQ1]) _
  have hV₀_nn : 0 ≤ V₀ := by positivity
  have hV₀_le : 1 + V₀ ≤ C_V * Real.log (2 * Q) := by
    have hlog2Q_ge1 : 1 ≤ Real.log (2 * Q) := by
      have h8 : (2 : ℝ) ^ (2 : ℕ) ≤ 2 * Q := by norm_num; linarith only [hQ4]
      have hlog := Real.log_le_log (by positivity) h8
      rw [Real.log_pow, Nat.cast_ofNat] at hlog
      linarith only [one_half_le_log_two, hlog]
    have harg_nn : 0 ≤ 2 * (A₀ + B₀ + 3) * Real.log (2 * Q) := by
      have : 0 ≤ Real.log (2 * Q) := by linarith only [hlog2Q_ge1]
      positivity
    have hsqrt : Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q)) ≤
        2 * (A₀ + B₀ + 3) * Real.log (2 * Q) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [harg_nn], by nlinarith only [harg_nn]⟩
    dsimp only [V₀, C_V]
    nlinarith only [hsqrt, hlog2Q_ge1, _hA₀, _hB₀]
  have hlT_bd : (l : ℝ) * (T + V₀) ≤ C_T * Q ^ (1 + ε₁) := by
    have hT_mul : T + V₀ ≤ T * (1 + V₀) := by nlinarith only [hT, hV₀_nn]
    have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have hlog_pow : Real.log (2 * Q) ≤ ε₁⁻¹ * (2 : ℝ) ^ ε₁ * Q ^ ε₁ := by
      calc Real.log (2 * Q) ≤ ε₁⁻¹ * (2 * Q) ^ ε₁ :=
            log_le_inv_mul_rpow (by linarith only [hQ4]) hε₁_pos
        _ = ε₁⁻¹ * ((2 : ℝ) ^ ε₁ * Q ^ ε₁) := by
            rw [Real.mul_rpow (by norm_num) (by linarith only [hQ1])]
        _ = ε₁⁻¹ * (2 : ℝ) ^ ε₁ * Q ^ ε₁ := by ring
    calc (l : ℝ) * (T + V₀) ≤ (l : ℝ) * (T * (1 + V₀)) := mul_le_mul_of_nonneg_left hT_mul hl_nn
      _ = Q * (1 + V₀) := by dsimp only [Q]; ring
      _ ≤ Q * (C_V * Real.log (2 * Q)) := by gcongr
      _ ≤ Q * (C_V * (ε₁⁻¹ * (2 : ℝ) ^ ε₁ * Q ^ ε₁)) := by gcongr
      _ = C_T * (Q ^ (1 : ℝ) * Q ^ ε₁) := by rw [Real.rpow_one]; dsimp only [C_T]; ring
      _ = C_T * Q ^ (1 + ε₁) := by rw [← Real.rpow_add (by linarith only [hQ1])]
  let I_L : DirichletCharacter ℂ l → ℂ → ℝ := fun χ ρ ↦
    ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
      ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 4
  let I_M : DirichletCharacter ℂ l → ℂ → ℝ := fun χ ρ ↦
    ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
      ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 2
  have hpt : ∀ χ : DirichletCharacter ℂ l, ∀ ρ ∈ R₂ χ,
      c₀ ^ (1 / 3 : ℝ) ≤ Y ^ ((2 - 4 * σ) / 3) * I_L χ ρ ^ (1 / 3 : ℝ) * I_M χ ρ ^ (2 / 3 : ℝ) :=
    fun χ ρ hρ ↦ ingham_classII_pointwise hY_pos hV₀_nn hK_δ_pos rfl
      (continuous_norm_LFunction_half χ) (continuous_norm_truncatedMoebiusMollifier_half χ X)
      (hR_low χ ρ hρ)
  let P : Finset (Σ _χ : DirichletCharacter ℂ l, ℂ) := Finset.univ.sigma R₂
  have hIL_nn : ∀ p ∈ P, 0 ≤ I_L p.1 p.2 := fun _ _ ↦
    intervalIntegral.integral_nonneg (by linarith only [hV₀_nn]) fun _ _ ↦ by positivity
  have hIM_nn : ∀ p ∈ P, 0 ≤ I_M p.1 p.2 := fun _ _ ↦
    intervalIntegral.integral_nonneg (by linarith only [hV₀_nn]) fun _ _ ↦ by positivity
  have hsum_P : (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ) ≤
      Y ^ ((2 - 4 * σ) / 3) *
        (∑ p ∈ P, I_L p.1 p.2) ^ (1 / 3 : ℝ) * (∑ p ∈ P, I_M p.1 p.2) ^ (2 / 3 : ℝ) := by
    have hsum1 : (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ) ≤
        Y ^ ((2 - 4 * σ) / 3) * ∑ p ∈ P, I_L p.1 p.2 ^ (1 / 3 : ℝ) * I_M p.1 p.2 ^ (2 / 3 : ℝ) := by
      calc (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ)
          = ∑ _p ∈ P, c₀ ^ (1 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P, Y ^ ((2 - 4 * σ) / 3) *
              (I_L p.1 p.2 ^ (1 / 3 : ℝ) * I_M p.1 p.2 ^ (2 / 3 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            exact (hpt p.1 p.2 (Finset.mem_sigma.mp hp).2).trans_eq (by ring)
        _ = Y ^ ((2 - 4 * σ) / 3) *
              ∑ p ∈ P, I_L p.1 p.2 ^ (1 / 3 : ℝ) * I_M p.1 p.2 ^ (2 / 3 : ℝ) := by
            rw [← Finset.mul_sum]
    have hholder := sum_rpow_one_third_mul_two_thirds_le P hIL_nn hIM_nn
    calc (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ)
        ≤ Y ^ ((2 - 4 * σ) / 3) *
            ∑ p ∈ P, I_L p.1 p.2 ^ (1 / 3 : ℝ) * I_M p.1 p.2 ^ (2 / 3 : ℝ) := hsum1
      _ ≤ Y ^ ((2 - 4 * σ) / 3) *
            ((∑ p ∈ P, I_L p.1 p.2) ^ (1 / 3 : ℝ) * (∑ p ∈ P, I_M p.1 p.2) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hY_pos.le _)
      _ = Y ^ ((2 - 4 * σ) / 3) *
            (∑ p ∈ P, I_L p.1 p.2) ^ (1 / 3 : ℝ) * (∑ p ∈ P, I_M p.1 p.2) ^ (2 / 3 : ℝ) := by
          ring
  have hsum_L : ∑ p ∈ P, I_L p.1 p.2 ≤ 4 * C₄ * C_T ^ (1 + ε₁) * Q ^ ((1 + ε₁) ^ 2) :=
    ingham_classII_sum_L_le R₂ hC₄ hε₁_pos hQ1 hT hV₀_nn (.inr trivial) h4_bd hC_T_pos hlT_bd
      (fun χ ρ hρ ↦ (hR_box χ ρ hρ).2.2) hR_sep
  have hsum_M : ∑ p ∈ P, I_M p.1 p.2 ≤
      4 * C_M * (C_T + 2) * (3 * ε₁⁻¹ * (2 : ℝ) ^ ε₁) * Q ^ (1 + 2 * ε₁) :=
    ingham_classII_sum_M_le R₂ hmoll_bd hC_M hε₁_pos hQ4 hT hV₀_nn hX1 hXQ hC_T_pos hlT_bd
      (fun χ ρ hρ ↦ (hR_box χ ρ hρ).2.2) hR_sep
  have hL_rpow : (∑ p ∈ P, I_L p.1 p.2) ^ (1 / 3 : ℝ) ≤ C_L_fac * Q ^ ((1 + ε₁) ^ 2 / 3) := by
    have h := Real.rpow_le_rpow (Finset.sum_nonneg hIL_nn) hsum_L (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hmul : (4 * C₄ * C_T ^ (1 + ε₁) * Q ^ ((1 + ε₁) ^ 2)) ^ (1 / 3 : ℝ) =
        C_L_fac * Q ^ ((1 + ε₁) ^ 2 / 3) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith only [hQ1]) _),
        ← Real.rpow_mul (by linarith only [hQ1])]
      congr 1; congr 1; ring
    exact h.trans_eq hmul
  have hM_rpow : (∑ p ∈ P, I_M p.1 p.2) ^ (2 / 3 : ℝ) ≤
      C_M_fac * Q ^ (2 * (1 + 2 * ε₁) / 3) := by
    have h := Real.rpow_le_rpow (Finset.sum_nonneg hIM_nn) hsum_M (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hmul : (4 * C_M * (C_T + 2) * (3 * ε₁⁻¹ * (2 : ℝ) ^ ε₁) * Q ^ (1 + 2 * ε₁)) ^
        (2 / 3 : ℝ) = C_M_fac * Q ^ (2 * (1 + 2 * ε₁) / 3) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith only [hQ1]) _),
        ← Real.rpow_mul (by linarith only [hQ1])]
      congr 1; congr 1; ring
    exact h.trans_eq hmul
  have hexp_sum : Y ^ ((2 - 4 * σ) / 3) * Q ^ ((1 + ε₁) ^ 2 / 3) *
      Q ^ (2 * (1 + 2 * ε₁) / 3) ≤ Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by
    have hQ_comb : Q ^ ((1 + ε₁) ^ 2 / 3) * Q ^ (2 * (1 + 2 * ε₁) / 3) ≤ Q ^ (1 + ε / 2) := by
      rw [← Real.rpow_add (by linarith only [hQ1])]
      refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
      have hsq : ε₁ ^ 2 ≤ ε₁ := by nlinarith only [hε₁_pos, hε₁_le1]
      linarith only [hsq, hε₁_le, hε]
    have hY_comb : Y ^ ((2 - 4 * σ) / 3) * Q ^ (1 + ε / 2) =
        Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by
      have hY_eq : Y ^ ((2 - 4 * σ) / 3) = Q ^ (3 / (2 * (2 - σ)) * ((2 - 4 * σ) / 3)) := by
        dsimp only [Y]; rw [← Real.rpow_mul (by linarith only [hQ1])]
      rw [hY_eq, ← Real.rpow_add (by linarith only [hQ1]),
        show 3 / (2 * (2 - σ)) * ((2 - 4 * σ) / 3) + (1 + ε / 2) =
          (1 + 3 / (2 * (2 - σ)) * ((2 - 4 * σ) / 3)) + ε / 2 by ring,
        ingham_classII_exp_eq (by linarith only [hσ_lt])]
    calc Y ^ ((2 - 4 * σ) / 3) * Q ^ ((1 + ε₁) ^ 2 / 3) * Q ^ (2 * (1 + 2 * ε₁) / 3)
        = Y ^ ((2 - 4 * σ) / 3) * (Q ^ ((1 + ε₁) ^ 2 / 3) * Q ^ (2 * (1 + 2 * ε₁) / 3)) := by
          ring
      _ ≤ Y ^ ((2 - 4 * σ) / 3) * Q ^ (1 + ε / 2) :=
          mul_le_mul_of_nonneg_left hQ_comb (Real.rpow_nonneg hY_pos.le _)
      _ = Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := hY_comb
  have hP_card : (P.card : ℝ) = ∑ χ : DirichletCharacter ℂ l, ((R₂ χ).card : ℝ) := by
    dsimp only [P]; rw [Finset.card_sigma, Nat.cast_sum]
  have hc_inv : c₀ ^ (1 / 3 : ℝ) * c₀ ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hc₀_pos, add_neg_cancel, Real.rpow_zero]
  have hIM_rpow_nn : 0 ≤ (∑ p ∈ P, I_M p.1 p.2) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (Finset.sum_nonneg hIM_nn) _
  have hfinal_mul : (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ) ≤
      c₀ ^ (1 / 3 : ℝ) * (C_II * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2)) := by
    calc (P.card : ℝ) * c₀ ^ (1 / 3 : ℝ)
        ≤ Y ^ ((2 - 4 * σ) / 3) *
            (∑ p ∈ P, I_L p.1 p.2) ^ (1 / 3 : ℝ) * (∑ p ∈ P, I_M p.1 p.2) ^ (2 / 3 : ℝ) := hsum_P
      _ ≤ Y ^ ((2 - 4 * σ) / 3) * (C_L_fac * Q ^ ((1 + ε₁) ^ 2 / 3)) *
            (C_M_fac * Q ^ (2 * (1 + 2 * ε₁) / 3)) := by gcongr
      _ = C_L_fac * C_M_fac *
            (Y ^ ((2 - 4 * σ) / 3) * Q ^ ((1 + ε₁) ^ 2 / 3) * Q ^ (2 * (1 + 2 * ε₁) / 3)) := by
          ring
      _ ≤ C_L_fac * C_M_fac * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by gcongr
      _ = c₀ ^ (1 / 3 : ℝ) * (C_II * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2)) := by
          dsimp only [C_II]
          calc C_L_fac * C_M_fac * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2)
              = (c₀ ^ (1 / 3 : ℝ) * c₀ ^ (-(1 / 3 : ℝ))) *
                  (C_L_fac * C_M_fac * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2)) := by
                rw [hc_inv, one_mul]
            _ = c₀ ^ (1 / 3 : ℝ) * (c₀ ^ (-(1 / 3 : ℝ)) * C_L_fac * C_M_fac *
                  Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2)) := by ring
  rw [← hP_card]
  exact le_of_mul_le_mul_right (hfinal_mul.trans_eq (mul_comm _ _))
    (Real.rpow_pos_of_pos hc₀_pos (1 / 3 : ℝ))

/-- Combined bound for any `1`-separated zero family `R` satisfying the dichotomy threshold. -/
theorem ingham_one_separated_family_bound {ε : ℝ} (hε : 0 < ε)
    (h4 : ∀ ε' : ℝ, 0 < ε' → ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (l : ℕ) [NeZero l] (T : ℝ), 1 ≤ T →
        ∑ χ : DirichletCharacter ℂ l,
          ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 ≤
            C₄ * ((l : ℝ) * T) ^ (1 + ε')) :
    let δ₀ : ℝ := min (1 / 8) (ε / 8)
    ∃ C_sep Q₁ : ℝ, 0 < C_sep ∧ 4 ≤ Q₁ ∧
      ∀ {l : ℕ} [NeZero l] {σ T : ℝ} (R : DirichletCharacter ℂ l → Finset ℂ),
        1 ≤ T → Q₁ ≤ (l : ℝ) * T → 1 / 2 + δ₀ ≤ σ → σ < 1 →
        (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧
          χ.LFunction ρ = 0 ∧ (χ ≠ 1 ∨ 2 * Real.log (2 * ((l : ℝ) * T)) + 4 ≤ |ρ.im|)) →
        (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
        ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤
          C_sep * ((l : ℝ) * T) ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by
  classical
  intro δ₀
  let η : ℝ := min (1 / 8) (ε / 64)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith only [hε])
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith only [hε])
  obtain ⟨_, A₀, B₀, Q₀, _, hA₀, hB₀, hQ₀4, hdich⟩ := ingham_zero_dichotomy hε
  obtain ⟨C_I, hC_I, hclassI⟩ := ingham_classI_family_bound hε
  obtain ⟨C_II, hC_II, hclassII⟩ := ingham_classII_family_bound hε hA₀ hB₀ h4
  refine ⟨C_I + C_II, max Q₀ (2 ^ η⁻¹), by positivity, le_trans hQ₀4 (le_max_left _ _), ?_⟩
  intro l _ σ T R hT hQQ₁ hσ_lo hσ_lt hR_cond hR_sep
  have hσ_half : 1 / 2 ≤ σ := by linarith only [hσ_lo, hδ₀_pos]
  set Q : ℝ := (l : ℝ) * T
  set X : ℕ := ⌈Q⌉₊
  set Y : ℝ := Q ^ (3 / (2 * (2 - σ)))
  set Y₁ : ℕ := ⌊Y ^ (1 + η)⌋₊
  have hQQ₀ : Q₀ ≤ Q := (le_max_left _ _).trans hQQ₁
  have hQ4 : 4 ≤ Q := hQ₀4.trans hQQ₀
  have hQ1 : 1 ≤ Q := by linarith only [hQ4]
  have hXY : X ≤ Y₁ := by
    have h2Q : 2 ^ η⁻¹ ≤ Q := (le_max_right _ _).trans hQQ₁
    have hQ_η : 2 ≤ Q ^ η := by
      have := Real.rpow_le_rpow (by positivity) h2Q hη_pos.le
      rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hη_pos.ne', Real.rpow_one] at this
    have hXQ : (X : ℝ) ≤ 2 * Q := by
      have : (X : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith only [hQ1])
      linarith only [this, hQ1]
    have hQY : Q ≤ Y := by
      have hexp_lo : 1 ≤ 3 / (2 * (2 - σ)) := by
        have hden : 0 < 2 * (2 - σ) := by linarith only [hσ_lt]
        rw [le_div_iff₀ hden]; linarith only [hσ_half]
      calc Q = Q ^ (1 : ℝ) := (Real.rpow_one Q).symm
        _ ≤ Q ^ (3 / (2 * (2 - σ))) := Real.rpow_le_rpow_of_exponent_le hQ1 hexp_lo
    have hXQ' : (X : ℝ) ≤ Y ^ (1 + η) := by
      have hQ_1η : 2 * Q ≤ Q ^ (1 + η) := by
        rw [Real.rpow_add (by linarith only [hQ1]), Real.rpow_one]
        nlinarith only [hQ1, hQ_η]
      exact hXQ.trans (hQ_1η.trans (Real.rpow_le_rpow (by linarith only [hQ1]) hQY (by positivity)))
    exact Nat.le_floor hXQ'
  let R₁ : DirichletCharacter ℂ l → Finset ℂ := fun χ ↦
    (R χ).filter (fun ρ ↦
      1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖)
  let R₂ : DirichletCharacter ℂ l → Finset ℂ := fun χ ↦
    (R χ).filter (fun ρ ↦
      ¬ 1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖)
  have hbdI : ∑ χ : DirichletCharacter ℂ l, ((R₁ χ).card : ℝ) ≤
      C_I * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) :=
    hclassI R₁ hT hQ4 hσ_lo hσ_lt hXY
      (fun χ ρ hρ ↦ by
        have h := hR_cond χ ρ (Finset.mem_filter.mp hρ).1
        exact ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun χ ρ₁ hρ₁ ρ₂ hρ₂ hne ↦
        hR_sep χ ρ₁ (Finset.mem_filter.mp hρ₁).1 ρ₂ (Finset.mem_filter.mp hρ₂).1 hne)
      (fun χ ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
  have hbdII : ∑ χ : DirichletCharacter ℂ l, ((R₂ χ).card : ℝ) ≤
      C_II * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) :=
    hclassII R₂ hT hQ4 hσ_lo hσ_lt
      (fun χ ρ hρ ↦ by
        have h := hR_cond χ ρ (Finset.mem_filter.mp hρ).1
        exact ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun χ ρ₁ hρ₁ ρ₂ hρ₂ hne ↦
        hR_sep χ ρ₁ (Finset.mem_filter.mp hρ₁).1 ρ₂ (Finset.mem_filter.mp hρ₂).1 hne)
      (fun χ ρ hρ ↦ by
        rcases Finset.mem_filter.mp hρ with ⟨hρR, hnot⟩
        have h := hR_cond χ ρ hρR
        rcases hdich χ hT hQQ₀ hσ_lo h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 with hI | hII
        · exact absurd hI hnot
        · exact hII)
  have hsplit : ∀ χ : DirichletCharacter ℂ l, (R χ).card ≤ (R₁ χ).card + (R₂ χ).card := by
    intro χ
    have hsub : R χ ⊆ R₁ χ ∪ R₂ χ := fun ρ hρ ↦ by
      by_cases h :
          1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)
      ≤ ∑ χ : DirichletCharacter ℂ l, (((R₁ χ).card : ℝ) + ((R₂ χ).card : ℝ)) :=
        Finset.sum_le_sum fun χ _ ↦ by exact_mod_cast hsplit χ
    _ = (∑ χ : DirichletCharacter ℂ l, ((R₁ χ).card : ℝ)) +
          ∑ χ : DirichletCharacter ℂ l, ((R₂ χ).card : ℝ) := Finset.sum_add_distrib
    _ ≤ C_I * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) +
          C_II * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := add_le_add hbdI hbdII
    _ = (C_I + C_II) * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by ring

end DirichletCharacter
