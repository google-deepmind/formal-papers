module

public import PaperLib.Probability.Concentration.PLogSobolev.BirthDeath

import PaperLib.Probability.Concentration.DiscreteHardy.Miclo

/-!
# Discrete Barthe–Roberto Reduction to Nondecreasing Functions

This module formalizes the discrete Barthe–Roberto reduction of birth–death `p`-log-Sobolev
inequalities on `ℕ` (`p ∈ (0, 2]`) to monotone nondecreasing positive finite-jump test functions:

1. **Nondecreasing majorant**: `PaperLib.ProbabilityTheory.nondecreasingMajorant` maps
   `f : ℕ → ℝ` to `g(n) = f(0) + ∑_{k < n} max (Df(k)) 0`, preserving positivity and
   `HasFiniteJumps`, dominating `f` pointwise, matching `f(0)`, satisfying
   `Dg(k) = max (Df(k)) 0`, and contracting `PaperLib.ProbabilityTheory.birthDeathPEnergy` for
   every `p ∈ (0, 2]`.
2. **Discrete Barthe–Roberto entropy decomposition**: for any fully supported probability measure
   `μ` on `ℕ` with finite discrete Muckenhoupt–Miclo constant `C_μ < ∞`, every positive
   finite-jump `f : ℕ → ℝ`, and every `ρ > 1`, `μ.entropy f` is bounded above by
   `16 C_μ (1 + √ρ)^2 ℰ(√f, √f)` plus the tail entropy sum of `g = nondecreasingMajorant f` over
   `{k : g(k) ≥ ρ ∫ g dμ}` (equivalently, the set integral over `{k : g(k) ≥ ρ ∫ g dμ}`).
3. **Sufficient criterion on nondecreasing functions**: if the tail entropy sum of every positive
   monotone finite-jump `g` is bounded by `C_ρ ℰ_p^{bd}(g)` for some `ρ > 1`, `p ∈ (0, 2]`, and
   `C_ρ > 0`, then `μ` satisfies `SatisfiesBirthDeathPLogSobolev μ p (64 C_μ (1 + √ρ)^2 + 4 C_ρ)`.

## Main declarations

* `PaperLib.ProbabilityTheory.nondecreasingMajorant`,
  `PaperLib.ProbabilityTheory.nondecreasingMajorant_def`,
  `PaperLib.ProbabilityTheory.nondecreasingMajorant_zero`,
  `PaperLib.ProbabilityTheory.nondecreasingMajorant_succ`,
  `PaperLib.ProbabilityTheory.birthDeathDiff_nondecreasingMajorant`,
  `PaperLib.ProbabilityTheory.monotone_nondecreasingMajorant`,
  `PaperLib.ProbabilityTheory.le_nondecreasingMajorant`,
  `PaperLib.ProbabilityTheory.nondecreasingMajorant_eq_self_of_monotone`,
  `PaperLib.ProbabilityTheory.pos_nondecreasingMajorant`,
  `PaperLib.ProbabilityTheory.HasFiniteJumps.nondecreasingMajorant`: the nondecreasing majorant
  and its order, difference, positivity, and finite-jump API.
* `PaperLib.ProbabilityTheory.birthDeathPEnergy_nondecreasingMajorant_le`: `p`-energy contraction
  `ℰ_p^{bd}(g) ≤ ℰ_p^{bd}(f)` for `p ∈ (0, 2]` and positive finite-jump `f`.
* `PaperLib.ProbabilityTheory.tsum_tailEntropy_eq_setIntegral`: identification of the tail entropy
  series with the Bochner set integral over `{k : ρ * ∫ n, g n ∂μ ≤ g k}`.
* `PaperLib.ProbabilityTheory.entropy_le_bartheRoberto`: discrete Barthe–Roberto entropy
  decomposition for positive finite-jump functions under `C_μ < ⊤`.
* `PaperLib.ProbabilityTheory.satisfiesBirthDeathPLogSobolev_of_bartheRoberto`: discrete
  Barthe–Roberto sufficient criterion for
  `PaperLib.ProbabilityTheory.SatisfiesBirthDeathPLogSobolev` via nondecreasing positive
  finite-jump test functions.

## References

* Bartłomiej Polaczyk, *$P$-log-Sobolev inequalities on $\mathbb{N}$*, arXiv:2309.01263 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Nondecreasing majorant and `p`-energy contraction -/

section NondecreasingMajorant

/-- The nondecreasing majorant `g(n) = f(0) + ∑_{k < n} max (Df(k)) 0` of a sequence
`f : ℕ → ℝ`. -/
def nondecreasingMajorant (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f 0 + ∑ k ∈ Finset.range n, max (birthDeathDiff f k) 0

/-- Explicit defining formula for `PaperLib.ProbabilityTheory.nondecreasingMajorant`. -/
theorem nondecreasingMajorant_def (f : ℕ → ℝ) (n : ℕ) :
    nondecreasingMajorant f n = f 0 + ∑ k ∈ Finset.range n, max (birthDeathDiff f k) 0 := by rfl

@[simp, grind =]
theorem nondecreasingMajorant_zero (f : ℕ → ℝ) :
    nondecreasingMajorant f 0 = f 0 := by
  simp [nondecreasingMajorant_def]

@[simp, grind =]
theorem nondecreasingMajorant_succ (f : ℕ → ℝ) (n : ℕ) :
    nondecreasingMajorant f (n + 1) =
      nondecreasingMajorant f n + max (birthDeathDiff f n) 0 := by
  simp only [nondecreasingMajorant_def, Finset.sum_range_succ, add_assoc]

/-- The forward difference of `nondecreasingMajorant f` equals `max (birthDeathDiff f k) 0`. -/
@[grind =]
theorem birthDeathDiff_nondecreasingMajorant (f : ℕ → ℝ) (k : ℕ) :
    birthDeathDiff (nondecreasingMajorant f) k = max (birthDeathDiff f k) 0 := by
  rw [birthDeathDiff_apply, nondecreasingMajorant_succ, add_sub_cancel_left]

/-- `PaperLib.ProbabilityTheory.nondecreasingMajorant f` is monotone nondecreasing on `ℕ`. -/
theorem monotone_nondecreasingMajorant (f : ℕ → ℝ) : Monotone (nondecreasingMajorant f) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [nondecreasingMajorant_succ]
    exact le_add_of_nonneg_right (le_max_right _ _)

/-- `PaperLib.ProbabilityTheory.nondecreasingMajorant f` dominates `f` pointwise on `ℕ`. -/
theorem le_nondecreasingMajorant (f : ℕ → ℝ) (n : ℕ) : f n ≤ nondecreasingMajorant f n := by
  rw [nondecreasingMajorant_def]
  have hle : ∑ k ∈ Finset.range n, birthDeathDiff f k ≤
      ∑ k ∈ Finset.range n, max (birthDeathDiff f k) 0 :=
    Finset.sum_le_sum fun k _ ↦ le_max_left _ _
  rw [sum_range_birthDeathDiff] at hle
  linarith

/-- If `f : ℕ → ℝ` is already monotone nondecreasing, then `nondecreasingMajorant f = f`. -/
theorem nondecreasingMajorant_eq_self_of_monotone {f : ℕ → ℝ} (hf : Monotone f) :
    nondecreasingMajorant f = f := by
  ext n
  rw [nondecreasingMajorant_def]
  have hsum : ∑ k ∈ Finset.range n, max (birthDeathDiff f k) 0 =
      ∑ k ∈ Finset.range n, birthDeathDiff f k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [birthDeathDiff_apply]
      exact max_eq_left (sub_nonneg.mpr (hf (Nat.le_succ k)))
  rw [hsum, sum_range_birthDeathDiff]
  ring

/-- Strict positivity of `f` is preserved by `PaperLib.ProbabilityTheory.nondecreasingMajorant`. -/
theorem pos_nondecreasingMajorant {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (n : ℕ) :
    0 < nondecreasingMajorant f n :=
  lt_of_lt_of_le (hf n) (le_nondecreasingMajorant f n)

/-- Taking `PaperLib.ProbabilityTheory.nondecreasingMajorant` preserves
`ProbabilityTheory.HasFiniteJumps`. -/
theorem HasFiniteJumps.nondecreasingMajorant {f : ℕ → ℝ} (hf : HasFiniteJumps f) :
    HasFiniteJumps (nondecreasingMajorant f) := by
  obtain ⟨N, hN⟩ := hasFiniteJumps_iff.mp hf
  refine hasFiniteJumps_iff.mpr ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← Nat.add_assoc, nondecreasingMajorant_succ,
        birthDeathDiff_eq_zero_of_eq_on_Ici hN (Nat.le_add_right N d), max_self, add_zero,
        ih (Nat.le_add_right N d)]

/-- **Pointwise `p`-energy contraction under the nondecreasing majorant**: for any measure `μ` on
`ℕ`, `p ∈ (0, 2]`, and positive finite-jump `f : ℕ → ℝ`, the nondecreasing majorant
`g = nondecreasingMajorant f` satisfies `ℰ_p^{bd}(g) ≤ ℰ_p^{bd}(f)`. -/
theorem birthDeathPEnergy_nondecreasingMajorant_le {μ : Measure ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioc 0 2) {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_jumps : HasFiniteJumps f) :
    birthDeathPEnergy μ p (nondecreasingMajorant f) ≤ birthDeathPEnergy μ p f := by
  let g := nondecreasingMajorant f
  have hg_pos (k : ℕ) : 0 < g k := pos_nondecreasingMajorant hf_pos k
  have hsum_f : Summable (fun k : ℕ ↦ pLogSobolevBivar p (f k) (f (k + 1)) * μ.real {k}) :=
    (summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hp hf_pos).mpr
      (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ p hf_jumps)
  have hsum_g : Summable (fun k : ℕ ↦ pLogSobolevBivar p (g k) (g (k + 1)) * μ.real {k}) :=
    (summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hp hg_pos).mpr
      (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ p
        (HasFiniteJumps.nondecreasingMajorant hf_jumps))
  rw [birthDeathPEnergy_def, birthDeathPEnergy_def]
  refine hsum_g.tsum_le_tsum (fun k ↦ ?_) hsum_f
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  by_cases hpos : 0 < birthDeathDiff f k
  · have hfg : f k ≤ g k := le_nondecreasingMajorant f k
    have hfk_ne : f k ≠ 0 := (hf_pos k).ne'
    have hgk_ne : g k ≠ 0 := (hg_pos k).ne'
    have hf_ratio : f (k + 1) / f k = 1 + birthDeathDiff f k / f k := by
      rw [birthDeathDiff_apply]; field_simp [hfk_ne]; ring
    have hg_ratio : g (k + 1) / g k = 1 + birthDeathDiff f k / g k := by
      have hdg : g (k + 1) - g k = birthDeathDiff f k := by
        rw [← birthDeathDiff_apply, birthDeathDiff_nondecreasingMajorant, max_eq_left hpos.le]
      field_simp [hgk_ne]; linarith
    rw [pLogSobolevBivar_def, pLogSobolevBivar_def, hf_ratio, hg_ratio]
    exact antitoneOn_mul_pLogSobolevKernel_one_add_div hp hpos (hf_pos k) (hg_pos k) hfg
  · have hle : birthDeathDiff f k ≤ 0 := not_lt.mp hpos
    have hgeq : nondecreasingMajorant f (k + 1) = nondecreasingMajorant f k := by
      rw [nondecreasingMajorant_succ, max_eq_right hle, add_zero]
    rw [hgeq, pLogSobolevBivar_self]
    exact pLogSobolevBivar_nonneg hp (hf_pos k) (hf_pos (k + 1))

end NondecreasingMajorant

/-! ### Discrete Barthe–Roberto entropy decomposition -/

section BartheRobertoDecomposition

private lemma integral_eq_tsum_measureReal {μ : Measure ℕ} [IsFiniteMeasure μ] (h : ℕ → ℝ) :
    ∫ k, h k ∂μ = ∑' k : ℕ, h k * μ.real {k} := by
  conv_lhs => rw [← Measure.sum_smul_dirac μ]
  rw [integral_sum_dirac fun k ↦ measure_ne_top μ {k}]
  congr 1 with k; rw [smul_eq_mul, mul_comm, measureReal_def]

private lemma integral_pos_of_pos {μ : Measure ℕ} [IsProbabilityMeasure μ] {h : ℕ → ℝ}
    (hh_pos : ∀ k, 0 < h k) (hh_int : Integrable h μ) : 0 < ∫ k, h k ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun k ↦ (hh_pos k).le) fun h0 ↦ ?_
  have hmem : ∀ᵐ _ ∂μ, False :=
    ((integral_eq_zero_iff_of_nonneg (fun k ↦ (hh_pos k).le) hh_int).mp h0.symm).mono
      fun k hk ↦ (hh_pos k).ne' hk
  rw [ae_iff] at hmem
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hmem
  exact one_ne_zero hmem

private lemma entropyDefect_le_sq_sqrt_sub {t x ρ : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hxt : x ≤ ρ * t) :
    entropyDefect t x ≤ (1 + Real.sqrt ρ) ^ 2 * (Real.sqrt x - Real.sqrt t) ^ 2 := by
  have hlog : Real.log (x / t) ≤ x / t - 1 := Real.log_le_sub_one_of_pos (div_pos hx ht)
  rw [Real.log_div hx.ne' ht.ne'] at hlog
  have hmul : x * (Real.log x - Real.log t) ≤ x * (x / t - 1) :=
    mul_le_mul_of_nonneg_left hlog hx.le
  have hquad : entropyDefect t x ≤ (x - t) ^ 2 / t := by
    rw [entropyDefect_apply]
    have halg : x * (x / t - 1) - x + t = (x - t) ^ 2 / t := by field_simp [ht.ne']; ring
    linarith
  have hsqrt_xt : Real.sqrt (x / t) ≤ Real.sqrt ρ := by
    refine Real.sqrt_le_sqrt ?_
    rwa [div_le_iff₀ ht]
  have hfac : (x - t) ^ 2 / t =
      (1 + Real.sqrt (x / t)) ^ 2 * (Real.sqrt x - Real.sqrt t) ^ 2 := by
    rw [Real.sqrt_div hx.le]
    have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hdiff : x - t = (Real.sqrt x + Real.sqrt t) * (Real.sqrt x - Real.sqrt t) := by
      nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt ht.le]
    have hsum : 1 + Real.sqrt x / Real.sqrt t = (Real.sqrt x + Real.sqrt t) / Real.sqrt t := by
      field_simp [hst_ne]; ring
    rw [hdiff, hsum, mul_pow, div_pow, Real.sq_sqrt ht.le]
    ring
  have hsq_le : (1 + Real.sqrt (x / t)) ^ 2 ≤ (1 + Real.sqrt ρ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add_right hsqrt_xt 1) 2
  have hfinal : (x - t) ^ 2 / t ≤
      (1 + Real.sqrt ρ) ^ 2 * (Real.sqrt x - Real.sqrt t) ^ 2 := by
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact hquad.trans hfinal

private lemma integral_sub_sqrt_sq_le_two_mul_variance {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {Y : ℕ → ℝ} (hY_nn : ∀ k, 0 ≤ Y k) (hY_lp : MemLp Y 2 μ) :
    ∫ k, (Y k - Real.sqrt (∫ n, Y n ^ 2 ∂μ)) ^ 2 ∂μ ≤ 2 * variance Y μ := by
  have hY_int : Integrable Y μ := hY_lp.integrable one_le_two
  have hY2_int : Integrable (fun k ↦ Y k ^ 2) μ := hY_lp.integrable_sq
  set m : ℝ := ∫ k, Y k ∂μ
  set s2 : ℝ := ∫ k, Y k ^ 2 ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg hY_nn
  have hs2_nn : 0 ≤ s2 := integral_nonneg fun k ↦ sq_nonneg (Y k)
  have hvar : variance Y μ = s2 - m ^ 2 := by
    rw [variance_eq_sub hY_lp]; rfl
  have hvar_nn : 0 ≤ s2 - m ^ 2 := by rw [← hvar]; exact variance_nonneg Y μ
  have hm_le_sqrt : m ≤ Real.sqrt s2 := by
    rw [← Real.sqrt_sq hm_nn]
    exact Real.sqrt_le_sqrt (by linarith)
  have hexpand : (fun k ↦ (Y k - Real.sqrt s2) ^ 2) =
      fun k ↦ (Y k ^ 2 - 2 * Real.sqrt s2 * Y k) + s2 := by
    ext k
    have hsq : Real.sqrt s2 ^ 2 = s2 := Real.sq_sqrt hs2_nn
    linarith [show (Y k - Real.sqrt s2) ^ 2 =
      Y k ^ 2 - 2 * Real.sqrt s2 * Y k + Real.sqrt s2 ^ 2 by ring]
  have hint_eq : ∫ k, (Y k - Real.sqrt s2) ^ 2 ∂μ = 2 * s2 - 2 * Real.sqrt s2 * m := by
    have hsub_int : Integrable (fun k ↦ Y k ^ 2 - 2 * Real.sqrt s2 * Y k) μ :=
      hY2_int.sub (hY_int.const_mul (2 * Real.sqrt s2))
    rw [hexpand, integral_add hsub_int (integrable_const s2),
      integral_sub hY2_int (hY_int.const_mul (2 * Real.sqrt s2)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp only [m, s2]
    ring
  rw [hint_eq, hvar]
  nlinarith [mul_nonneg hm_nn (sub_nonneg.mpr hm_le_sqrt)]

private lemma birthDeathDiff_sqrt_nondecreasingMajorant_le {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k)
    (k : ℕ) :
    0 ≤ birthDeathDiff (fun n ↦ Real.sqrt (nondecreasingMajorant f n)) k ∧
      birthDeathDiff (fun n ↦ Real.sqrt (nondecreasingMajorant f n)) k ≤
        max (birthDeathDiff (fun n ↦ Real.sqrt (f n)) k) 0 := by
  let g := nondecreasingMajorant f
  have hg_pos (n : ℕ) : 0 < g n := pos_nondecreasingMajorant hf_pos n
  have hg_mono : g k ≤ g (k + 1) := monotone_nondecreasingMajorant f (Nat.le_succ k)
  refine ⟨by rw [birthDeathDiff_apply]; exact sub_nonneg.mpr (Real.sqrt_le_sqrt hg_mono), ?_⟩
  by_cases hpos : 0 < birthDeathDiff f k
  · refine le_trans ?_ (le_max_left _ _)
    have hdg : g (k + 1) - g k = f (k + 1) - f k := by
      rw [← birthDeathDiff_apply, ← birthDeathDiff_apply, birthDeathDiff_nondecreasingMajorant,
        max_eq_left hpos.le]
    have hfg_k : f k ≤ g k := le_nondecreasingMajorant f k
    have hfg_k1 : f (k + 1) ≤ g (k + 1) := le_nondecreasingMajorant f (k + 1)
    have hsum_le : Real.sqrt (f (k + 1)) + Real.sqrt (f k) ≤
        Real.sqrt (g (k + 1)) + Real.sqrt (g k) :=
      add_le_add (Real.sqrt_le_sqrt hfg_k1) (Real.sqrt_le_sqrt hfg_k)
    have hsum_f_pos : 0 < Real.sqrt (f (k + 1)) + Real.sqrt (f k) :=
      add_pos (Real.sqrt_pos.mpr (hf_pos (k + 1))) (Real.sqrt_pos.mpr (hf_pos k))
    have hdiff_f : (Real.sqrt (f (k + 1)) - Real.sqrt (f k)) *
        (Real.sqrt (f (k + 1)) + Real.sqrt (f k)) = f (k + 1) - f k := by
      nlinarith [Real.sq_sqrt (hf_pos (k + 1)).le, Real.sq_sqrt (hf_pos k).le]
    have hdiff_g : (Real.sqrt (g (k + 1)) - Real.sqrt (g k)) *
        (Real.sqrt (g (k + 1)) + Real.sqrt (g k)) = g (k + 1) - g k := by
      nlinarith [Real.sq_sqrt (hg_pos (k + 1)).le, Real.sq_sqrt (hg_pos k).le]
    rw [birthDeathDiff_apply, birthDeathDiff_apply]
    have hnn_g : 0 ≤ Real.sqrt (g (k + 1)) - Real.sqrt (g k) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt hg_mono)
    nlinarith
  · have hle : birthDeathDiff f k ≤ 0 := not_lt.mp hpos
    have hgeq : nondecreasingMajorant f (k + 1) = nondecreasingMajorant f k := by
      rw [nondecreasingMajorant_succ, max_eq_right hle, add_zero]
    rw [birthDeathDiff_apply, hgeq, sub_self]
    exact le_max_right _ _

private lemma four_mul_sq_sub_add_eight_mul_sq_le {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ max y 0) :
    4 * (y - x) ^ 2 + 8 * x ^ 2 ≤ 8 * y ^ 2 := by
  rcases le_or_gt y 0 with hy | hy
  · rw [max_eq_right hy] at hxy
    have hx : x = 0 := le_antisymm hxy hx0
    subst hx
    nlinarith [sq_nonneg y]
  · rw [max_eq_left hy.le] at hxy
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxy), sq_nonneg y]

/-- Identification of the tail entropy series with the Bochner set integral over
`{k : ρ * ∫ n, g n ∂μ ≤ g k}` for any function `g : ℕ → ℝ` under a finite measure `μ`. -/
theorem tsum_tailEntropy_eq_setIntegral {μ : Measure ℕ} [IsFiniteMeasure μ]
    (g : ℕ → ℝ) (ρ : ℝ) :
    (∑' k : ℕ, if ρ * (∫ n, g n ∂μ) ≤ g k
        then g k * Real.log (g k / ∫ n, g n ∂μ) * μ.real {k} else 0) =
      ∫ k in {k : ℕ | ρ * (∫ n, g n ∂μ) ≤ g k}, g k * Real.log (g k / ∫ n, g n ∂μ) ∂μ := by
  set Eg : ℝ := ∫ n, g n ∂μ
  set S : Set ℕ := {k : ℕ | ρ * Eg ≤ g k}
  rw [← integral_indicator MeasurableSet.of_discrete, integral_eq_tsum_measureReal]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ∈ S
  · have hle : ρ * Eg ≤ g k := hk
    simp only [Set.indicator_of_mem hk, hle, ↓reduceIte]
  · have hnot : ¬ ρ * Eg ≤ g k := hk
    simp only [Set.indicator_of_notMem hk, hnot, ↓reduceIte, zero_mul]

/-- **Discrete Barthe–Roberto entropy decomposition**: for a fully supported probability measure
`μ` on `ℕ` with finite discrete Muckenhoupt–Miclo constant `C_μ < ⊤`, any positive finite-jump
function `f : ℕ → ℝ`, and any `ρ > 1`, letting `g = nondecreasingMajorant f`,
`μ.entropy f ≤ 16 C_μ (1 + √ρ)^2 ℰ(√f, √f) + ∑_{k : g(k) ≥ ρ ∫ g dμ} g(k) log(g(k)/∫ g dμ) μ_k`.
-/
theorem entropy_le_bartheRoberto {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_jumps : HasFiniteJumps f)
    {ρ : ℝ} (hρ : 1 < ρ) :
    let g := nondecreasingMajorant f
    μ.entropy f ≤
      16 * (muckenhouptMicloConst μ).toReal * (1 + Real.sqrt ρ) ^ 2 *
          birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k)) (fun k ↦ Real.sqrt (f k)) +
        ∑' k : ℕ, if ρ * (∫ n, g n ∂μ) ≤ g k
          then g k * Real.log (g k / ∫ n, g n ∂μ) * μ.real {k} else 0 := by
  intro g
  set C : ℝ := (muckenhouptMicloConst μ).toReal
  set Eg : ℝ := ∫ n, g n ∂μ
  have hg_pos (k : ℕ) : 0 < g k := pos_nondecreasingMajorant hf_pos k
  have hg_jumps : HasFiniteJumps g := HasFiniteJumps.nondecreasingMajorant hf_jumps
  have hf_int : Integrable f μ := hf_jumps.integrable
  have hflog_int : Integrable (fun k ↦ f k * Real.log (f k)) μ :=
    (hf_jumps.comp fun x ↦ x * Real.log x).integrable
  have hg_int : Integrable g μ := hg_jumps.integrable
  have hEg_pos : 0 < Eg := integral_pos_of_pos hg_pos hg_int
  have hdef_int : Integrable (fun k ↦ entropyDefect Eg (f k)) μ :=
    Measure.integrable_entropyDefect hf_int hflog_int Eg
  have hent_le : μ.entropy f ≤ ∫ k, entropyDefect Eg (f k) ∂μ :=
    Measure.entropy_le_integral_entropyDefect
      (Filter.Eventually.of_forall fun k ↦ (hf_pos k).le) hf_int hflog_int hEg_pos
  set Θ : Set ℕ := {k : ℕ | ρ * Eg ≤ f k}
  have hsplit : ∫ k, entropyDefect Eg (f k) ∂μ =
      (∫ k in Θᶜ, entropyDefect Eg (f k) ∂μ) + ∫ k in Θ, entropyDefect Eg (f k) ∂μ := by
    rw [add_comm, integral_add_compl MeasurableSet.of_discrete hdef_int]
  set U : ℝ := (1 + Real.sqrt ρ) ^ 2
  have hU_nn : 0 ≤ U := sq_nonneg _
  have hsf_jumps : HasFiniteJumps (fun k ↦ Real.sqrt (f k)) := hf_jumps.comp Real.sqrt
  have hsg_jumps : HasFiniteJumps (fun k ↦ Real.sqrt (g k)) := hg_jumps.comp Real.sqrt
  have hsf_dom : InBirthDeathDirichletDomain μ (fun k ↦ Real.sqrt (f k)) :=
    hsf_jumps.inBirthDeathDirichletDomain
  have hsg_dom : InBirthDeathDirichletDomain μ (fun k ↦ Real.sqrt (g k)) :=
    hsg_jumps.inBirthDeathDirichletDomain
  have hdiff_dom : InBirthDeathDirichletDomain μ
      (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k)) := hsf_dom.sub hsg_dom
  have hsmall : ∫ k in Θᶜ, entropyDefect Eg (f k) ∂μ ≤
      16 * C * U *
        birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k)) (fun k ↦ Real.sqrt (f k)) := by
    have hstep1 : ∫ k in Θᶜ, entropyDefect Eg (f k) ∂μ ≤
        U * ∫ k, (Real.sqrt (f k) - Real.sqrt Eg) ^ 2 ∂μ := by
      rw [← integral_indicator MeasurableSet.of_discrete, ← integral_const_mul]
      refine integral_mono (hdef_int.indicator MeasurableSet.of_discrete)
        (((hsf_jumps.sub_const (Real.sqrt Eg)).comp fun x ↦ x ^ 2).integrable.const_mul U)
        fun k ↦ ?_
      by_cases hk : k ∈ Θᶜ
      · rw [Set.indicator_of_mem hk]
        have hlt : f k < ρ * Eg := not_le.mp hk
        exact entropyDefect_le_sq_sqrt_sub hEg_pos (hf_pos k) hlt.le
      · rw [Set.indicator_of_notMem hk]
        exact mul_nonneg hU_nn (sq_nonneg _)
    have hstep2 : ∫ k, (Real.sqrt (f k) - Real.sqrt Eg) ^ 2 ∂μ ≤
        2 * (∫ k, (Real.sqrt (f k) - Real.sqrt (g k)) ^ 2 ∂μ) +
          2 * (∫ k, (Real.sqrt (g k) - Real.sqrt Eg) ^ 2 ∂μ) := by
      have hi1 : Integrable (fun k ↦ (Real.sqrt (f k) - Real.sqrt (g k)) ^ 2) μ :=
        ((hsf_jumps.sub hsg_jumps).comp fun x ↦ x ^ 2).integrable
      have hi2 : Integrable (fun k ↦ (Real.sqrt (g k) - Real.sqrt Eg) ^ 2) μ :=
        ((hsg_jumps.sub_const (Real.sqrt Eg)).comp fun x ↦ x ^ 2).integrable
      have hpw (k : ℕ) : (Real.sqrt (f k) - Real.sqrt Eg) ^ 2 ≤
          2 * (Real.sqrt (f k) - Real.sqrt (g k)) ^ 2 +
            2 * (Real.sqrt (g k) - Real.sqrt Eg) ^ 2 := by
        nlinarith [sq_nonneg ((Real.sqrt (f k) - Real.sqrt (g k)) -
          (Real.sqrt (g k) - Real.sqrt Eg))]
      calc ∫ k, (Real.sqrt (f k) - Real.sqrt Eg) ^ 2 ∂μ
          ≤ ∫ k, (2 * (Real.sqrt (f k) - Real.sqrt (g k)) ^ 2 +
              2 * (Real.sqrt (g k) - Real.sqrt Eg) ^ 2) ∂μ :=
            integral_mono (((hsf_jumps.sub_const (Real.sqrt Eg)).comp fun x ↦ x ^ 2).integrable)
              ((hi1.const_mul 2).add (hi2.const_mul 2)) hpw
        _ = 2 * (∫ k, (Real.sqrt (f k) - Real.sqrt (g k)) ^ 2 ∂μ) +
              2 * (∫ k, (Real.sqrt (g k) - Real.sqrt Eg) ^ 2 ∂μ) := by
            rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2),
              integral_const_mul, integral_const_mul]
    have hstep3 : ∫ k, (Real.sqrt (g k) - Real.sqrt Eg) ^ 2 ∂μ ≤
        2 * variance (fun k ↦ Real.sqrt (g k)) μ := by
      have hsq_g : (∫ n, Real.sqrt (g n) ^ 2 ∂μ) = Eg := by
        simp_rw [Real.sq_sqrt (hg_pos _).le]; rfl
      rw [← hsq_g]
      exact integral_sub_sqrt_sq_le_two_mul_variance (fun k ↦ Real.sqrt_nonneg _) hsg_dom.memLp
    have hHardy : ∫ k, (Real.sqrt (f k) - Real.sqrt (g k)) ^ 2 ∂μ ≤
        4 * C * birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k))
          (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k)) := by
      have hH := (satisfiesDiscreteHardy_iff.mp
        (satisfiesDiscreteHardy_four_mul_toReal_muckenhouptMicloConst hsupp hC)).2
        (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k)) hdiff_dom
      have h0 : Real.sqrt (f 0) - Real.sqrt (g 0) = 0 := by
        simp only [g, nondecreasingMajorant_zero, sub_self]
      simpa only [h0, sub_zero] using hH
    have hPoinc : variance (fun k ↦ Real.sqrt (g k)) μ ≤
        4 * C * birthDeathDirichletForm μ (fun k ↦ Real.sqrt (g k)) (fun k ↦ Real.sqrt (g k)) := by
      have hP := (satisfiesBirthDeathPoincare_iff.mp
        (satisfiesBirthDeathPoincare_eight_mul_toReal_muckenhouptMicloConst hsupp hC)).2
        (fun k ↦ Real.sqrt (g k)) hsg_dom
      linarith [show 8 * C / 2 = 4 * C by ring]
    have hcomb_E : 4 * birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k))
          (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k)) +
        8 * birthDeathDirichletForm μ (fun k ↦ Real.sqrt (g k)) (fun k ↦ Real.sqrt (g k)) ≤
        8 * birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k)) (fun k ↦ Real.sqrt (f k)) := by
      rw [birthDeathDirichletForm_self_eq_tsum_sq, birthDeathDirichletForm_self_eq_tsum_sq,
        birthDeathDirichletForm_self_eq_tsum_sq, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (hdiff_dom.summable.mul_left 4).tsum_add (hsg_dom.summable.mul_left 8)]
      refine ((hdiff_dom.summable.mul_left 4).add (hsg_dom.summable.mul_left 8)).tsum_le_tsum
        (fun k ↦ ?_) (hsf_dom.summable.mul_left 8)
      have hbd := birthDeathDiff_sqrt_nondecreasingMajorant_le hf_pos k
      have hquad := four_mul_sq_sub_add_eight_mul_sq_le hbd.1 hbd.2
      have hdiff_eq : birthDeathDiff (fun n ↦ Real.sqrt (f n) - Real.sqrt (g n)) k =
          birthDeathDiff (fun n ↦ Real.sqrt (f n)) k -
            birthDeathDiff (fun n ↦ Real.sqrt (g n)) k :=
        birthDeathDiff_sub (fun n ↦ Real.sqrt (f n)) (fun n ↦ Real.sqrt (g n)) k
      rw [hdiff_eq]
      have hmul := mul_le_mul_of_nonneg_right hquad (measureReal_nonneg (μ := μ) (s := {k}))
      linarith
    calc ∫ k in Θᶜ, entropyDefect Eg (f k) ∂μ
        ≤ U * ∫ k, (Real.sqrt (f k) - Real.sqrt Eg) ^ 2 ∂μ := hstep1
      _ ≤ U * (2 * (∫ k, (Real.sqrt (f k) - Real.sqrt (g k)) ^ 2 ∂μ) +
            2 * (2 * variance (fun k ↦ Real.sqrt (g k)) μ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hstep2, hstep3]) hU_nn
      _ ≤ U * (2 * (4 * C * birthDeathDirichletForm μ
              (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k))
              (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k))) +
            4 * (4 * C * birthDeathDirichletForm μ
              (fun k ↦ Real.sqrt (g k)) (fun k ↦ Real.sqrt (g k)))) :=
          mul_le_mul_of_nonneg_left (by linarith [hHardy, hPoinc]) hU_nn
      _ = 2 * C * U *
            (4 * birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k))
              (fun k ↦ Real.sqrt (f k) - Real.sqrt (g k)) +
            8 * birthDeathDirichletForm μ (fun k ↦ Real.sqrt (g k))
              (fun k ↦ Real.sqrt (g k))) := by ring
      _ ≤ 2 * C * U *
            (8 * birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k))
              (fun k ↦ Real.sqrt (f k))) :=
          mul_le_mul_of_nonneg_left hcomb_E (by positivity)
      _ = 16 * C * U *
            birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k)) (fun k ↦ Real.sqrt (f k)) := by
          ring
  have hlarge : ∫ k in Θ, entropyDefect Eg (f k) ∂μ ≤
      ∑' k : ℕ, if ρ * Eg ≤ g k then g k * Real.log (g k / Eg) * μ.real {k} else 0 := by
    rw [tsum_tailEntropy_eq_setIntegral g ρ, ← integral_indicator MeasurableSet.of_discrete,
      ← integral_indicator MeasurableSet.of_discrete]
    refine integral_mono (hdef_int.indicator MeasurableSet.of_discrete)
      (((hg_jumps.comp fun x ↦ x * Real.log (x / Eg)).integrable).indicator
        MeasurableSet.of_discrete) fun k ↦ ?_
    by_cases hk : k ∈ Θ
    · have hfk : ρ * Eg ≤ f k := hk
      have hfg : f k ≤ g k := le_nondecreasingMajorant f k
      have hgk : ρ * Eg ≤ g k := hfk.trans hfg
      have hk_g : k ∈ {n : ℕ | ρ * Eg ≤ g n} := hgk
      rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk_g, entropyDefect_apply]
      have hEg_lt_fk : Eg < f k := by nlinarith
      have hlog_eq : f k * Real.log (f k) - f k * Real.log Eg = f k * Real.log (f k / Eg) := by
        rw [Real.log_div (hf_pos k).ne' hEg_pos.ne']; ring
      have hlog_le : Real.log (f k / Eg) ≤ Real.log (g k / Eg) :=
        Real.log_le_log (div_pos (hf_pos k) hEg_pos) (div_le_div_of_nonneg_right hfg hEg_pos.le)
      have hlog_nn : 0 ≤ Real.log (g k / Eg) :=
        Real.log_nonneg ((one_le_div hEg_pos).mpr (hEg_lt_fk.le.trans hfg))
      have hmul_le : f k * Real.log (f k / Eg) ≤ g k * Real.log (g k / Eg) :=
        (mul_le_mul_of_nonneg_left hlog_le (hf_pos k).le).trans
          (mul_le_mul_of_nonneg_right hfg hlog_nn)
      linarith
    · rw [Set.indicator_of_notMem hk]
      by_cases hgk : k ∈ {n : ℕ | ρ * Eg ≤ g n}
      · rw [Set.indicator_of_mem hgk]
        have hEg_le_gk : Eg ≤ g k := by
          have : ρ * Eg ≤ g k := hgk
          nlinarith
        exact mul_nonneg (hg_pos k).le (Real.log_nonneg ((one_le_div hEg_pos).mpr hEg_le_gk))
      · rw [Set.indicator_of_notMem hgk]
  linarith

end BartheRobertoDecomposition

/-! ### Barthe–Roberto sufficient criterion for `p`-log-Sobolev inequalities -/

section BartheRobertoCriterion

/-- **Barthe–Roberto sufficient criterion for birth–death `p`-log-Sobolev inequalities**: if `μ`
is a fully supported probability measure on `ℕ` with `C_μ < ⊤`, and there exist `ρ > 1`,
`p ∈ (0, 2]`, and `C_ρ > 0` such that the tail entropy sum over `{k : g(k) ≥ ρ ∫ g dμ}` is
bounded by `C_ρ ℰ_p^{bd}(g)` for every positive monotone finite-jump function `g : ℕ → ℝ`, then
`μ` satisfies `SatisfiesBirthDeathPLogSobolev μ p (64 C_μ (1 + √ρ)^2 + 4 C_ρ)`. -/
theorem satisfiesBirthDeathPLogSobolev_of_bartheRoberto {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (hC : muckenhouptMicloConst μ < ⊤)
    {ρ p Cρ : ℝ} (hρ : 1 < ρ) (hp : p ∈ Set.Ioc 0 2) (hCρ : 0 < Cρ)
    (htail : ∀ g : ℕ → ℝ, (∀ k, 0 < g k) → Monotone g → HasFiniteJumps g →
      (∑' k : ℕ, if ρ * (∫ n, g n ∂μ) ≤ g k
        then g k * Real.log (g k / ∫ n, g n ∂μ) * μ.real {k} else 0) ≤
        Cρ * birthDeathPEnergy μ p g) :
    SatisfiesBirthDeathPLogSobolev μ p
      (64 * (muckenhouptMicloConst μ).toReal * (1 + Real.sqrt ρ) ^ 2 + 4 * Cρ) := by
  have hconst_pos : 0 < 64 * (muckenhouptMicloConst μ).toReal * (1 + Real.sqrt ρ) ^ 2 + 4 * Cρ := by
    positivity
  rw [satisfiesBirthDeathPLogSobolev_iff_forall_hasFiniteJumps hp]
  refine ⟨hconst_pos, fun f hf_pos hf_jumps ↦ ?_⟩
  let g := nondecreasingMajorant f
  have hdecomp := entropy_le_bartheRoberto hsupp hC hf_pos hf_jumps hρ
  dsimp only at hdecomp
  have htail_g := htail g (pos_nondecreasingMajorant hf_pos) (monotone_nondecreasingMajorant f)
    (HasFiniteJumps.nondecreasingMajorant hf_jumps)
  have hEg_le : birthDeathPEnergy μ p g ≤ birthDeathPEnergy μ p f :=
    birthDeathPEnergy_nondecreasingMajorant_le hp hf_pos hf_jumps
  have hE2_le : birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k)) (fun k ↦ Real.sqrt (f k)) ≤
      birthDeathPEnergy μ p f := by
    rw [birthDeathDirichletForm_sqrt_eq μ hf_pos]
    have h2_le_p : birthDeathPEnergy μ 2 f ≤ birthDeathPEnergy μ p f :=
      birthDeathPEnergy_le_of_le hp ⟨zero_lt_two, le_rfl⟩ hp.2 hf_pos
        (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ p hf_jumps)
    linarith [birthDeathPEnergy_nonneg (μ := μ) hp hf_pos]
  have hfac_nn : 0 ≤ 16 * (muckenhouptMicloConst μ).toReal * (1 + Real.sqrt ρ) ^ 2 := by
    positivity
  have hterm1 : 16 * (muckenhouptMicloConst μ).toReal * (1 + Real.sqrt ρ) ^ 2 *
        birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k)) (fun k ↦ Real.sqrt (f k)) ≤
      16 * (muckenhouptMicloConst μ).toReal * (1 + Real.sqrt ρ) ^ 2 *
        birthDeathPEnergy μ p f :=
    mul_le_mul_of_nonneg_left hE2_le hfac_nn
  have hterm2 : Cρ * birthDeathPEnergy μ p g ≤ Cρ * birthDeathPEnergy μ p f :=
    mul_le_mul_of_nonneg_left hEg_le hCρ.le
  linarith [show (64 * (muckenhouptMicloConst μ).toReal * (1 + Real.sqrt ρ) ^ 2 + 4 * Cρ) / 4 =
    16 * (muckenhouptMicloConst μ).toReal * (1 + Real.sqrt ρ) ^ 2 + Cρ by ring]

end BartheRobertoCriterion

end PaperLib.ProbabilityTheory
end
