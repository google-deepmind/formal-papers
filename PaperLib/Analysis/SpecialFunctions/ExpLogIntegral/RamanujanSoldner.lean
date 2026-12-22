module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# DeTemple Bounds for $\gamma$ and the Ramanujan–Soldner Constant

This module establishes quadratic-convergence midpoint bounds for the Euler–Mascheroni constant
$\gamma$, derives a six-decimal numerical enclosure for $\gamma$, proves partial-sum and geometric
tail bounds for `Real.expIntegralSeries`, constructs the Ramanujan–Soldner constant $\mu$ as the
unique zero of the Cauchy principal-value logarithmic integral `Real.pvLogIntegral` on
$(0, 1) \cup (1, \infty)$, and establishes four-decimal enclosures for $\mu$, $\mathrm{li}(e)$,
and $S(1) = \sum_{n=0}^\infty \frac{1}{(n + 1)(n + 1)!}$.

## Main declarations

- `Real.deTempleSeq`, `Real.tendsto_deTempleSeq`,
  `Real.one_div_24_mul_sq_succ_lt_deTempleSeq_sub_eulerMascheroniConstant`,
  `Real.deTempleSeq_sub_eulerMascheroniConstant_lt_one_div_24_mul_sq`: DeTemple's midpoint
  sequence $R_k = H_k - \log(k + \frac{1}{2})$ and sharp two-sided bounds
  $\frac{1}{24(k + 1)^2} < R_k - \gamma < \frac{1}{24 k^2}$.
- `Real.eulerMascheroniConstant_gt_d6`, `Real.eulerMascheroniConstant_lt_d6`: six-decimal
  enclosure $0.577215 < \gamma < 0.577216$.
- `Real.sum_le_expIntegralSeries`, `Real.expIntegralSeries_sub_sum_le`,
  `Real.monotoneOn_expIntegralSeries_Ici`: partial-sum lower bound, geometric tail upper bound,
  and monotonicity of `Real.expIntegralSeries` on $[0, \infty)$.
- `Real.ramanujanSoldnerConstant`, `Real.one_lt_ramanujanSoldnerConstant`,
  `Real.pvLogIntegral_ramanujanSoldnerConstant`,
  `Real.eq_ramanujanSoldnerConstant_of_pvLogIntegral_eq_zero`,
  `Real.pvLogIntegral_eq_integral_from_ramanujanSoldner`: existence, uniqueness, and anchored
  integral representation $\mathrm{li}(x) = \int_\mu^x \frac{du}{\log u}$ ($x > 1$).
- `Real.ramanujanSoldnerConstant_gt`, `Real.ramanujanSoldnerConstant_lt`,
  `Real.expIntegralSeries_one_gt`, `Real.expIntegralSeries_one_lt`,
  `Real.pvLogIntegral_exp_one_gt`, `Real.pvLogIntegral_exp_one_lt`: four-decimal enclosures
  $1.4513 < \mu < 1.4514$, $1.3179 < S(1) < 1.3180$, and $1.8951 < \mathrm{li}(e) < 1.8952$.

## References

* Xiaodong Cao, Hongmin Xu, Xu You, *Multiple-correction and Faster Approximation*,
  arXiv:1409.0968 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Real

section DeTempleBounds

open Filter Finset
open scoped Topology

/-- DeTemple's midpoint harmonic-logarithm sequence
$R_k = H_k - \log\left(k + \frac{1}{2}\right)$ converging quadratically to $\gamma$. -/
noncomputable def deTempleSeq (k : ℕ) : ℝ :=
  (harmonic k : ℝ) - log ((k : ℝ) + 1 / 2)

/-- Definitional unfolding lemma for `Real.deTempleSeq`. -/
lemma deTempleSeq_def :
    deTempleSeq = fun k : ℕ ↦ (harmonic k : ℝ) - log ((k : ℝ) + 1 / 2) := rfl

/-- Pointwise evaluation of `Real.deTempleSeq`. -/
@[simp, grind =]
lemma deTempleSeq_apply (k : ℕ) :
    deTempleSeq k = (harmonic k : ℝ) - log ((k : ℝ) + 1 / 2) := rfl

/-- DeTemple's midpoint sequence converges to the Euler–Mascheroni constant $\gamma$. -/
theorem tendsto_deTempleSeq :
    Tendsto deTempleSeq atTop (𝓝 eulerMascheroniConstant) := by
  have hlog : Tendsto (fun k : ℕ ↦ log ((k : ℝ) + 1 / 2) - log (k : ℝ)) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log (1 / 2 : ℝ)).comp tendsto_natCast_atTop_atTop
  have hsub := tendsto_harmonic_sub_log.sub hlog
  rw [sub_zero] at hsub
  refine hsub.congr fun k ↦ ?_
  rw [deTempleSeq_apply]; ring

private lemma log_one_add_div_one_sub_sub_two_mul_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 / 3 * u ^ 3 < log ((1 + u) / (1 - u)) - 2 * u ∧
      log ((1 + u) / (1 - u)) - 2 * u ≤ 2 / 3 * u ^ 3 / (1 - u ^ 2) := by
  have habs : |u| < 1 := by rw [abs_of_pos hu0]; exact hu1
  have hs := hasSum_log_sub_log_of_abs_lt_one habs
  have hshift := (hasSum_nat_add_iff' 1).mpr hs
  simp only [sum_range_one, Nat.cast_zero, mul_zero, zero_add, div_one, pow_one, mul_one] at hshift
  rw [← log_div (by linarith) (by linarith)] at hshift
  have htsum : log ((1 + u) / (1 - u)) - 2 * u =
      ∑' j : ℕ, 2 * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) * u ^ (2 * (j + 1) + 1) :=
    hshift.tsum_eq.symm
  rw [htsum]
  constructor
  · have hsplit := hshift.summable.sum_add_tsum_nat_add 2
    have hnn : 0 ≤ ∑' j : ℕ,
        2 * (1 / (2 * ((j + 2 + 1 : ℕ) : ℝ) + 1)) * u ^ (2 * (j + 2 + 1) + 1) :=
      tsum_nonneg fun j ↦ by positivity
    rw [← hsplit, sum_range_succ, sum_range_one]
    have hterm1 : 0 < 2 * (1 / (2 * ((1 + 1 : ℕ) : ℝ) + 1)) * u ^ (2 * (1 + 1) + 1) := by
      positivity
    have hterm0 : 2 * (1 / (2 * ((0 + 1 : ℕ) : ℝ) + 1)) * u ^ (2 * (0 + 1) + 1) =
        2 / 3 * u ^ 3 := by norm_num
    linarith
  · have hu2 : u ^ 2 < 1 := by nlinarith
    have hgeom : HasSum (fun j : ℕ ↦ (2 / 3 * u ^ 3) * (u ^ 2) ^ j)
        (2 / 3 * u ^ 3 / (1 - u ^ 2)) := by
      simpa [div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one (sq_nonneg u) hu2).mul_left (2 / 3 * u ^ 3)
    rw [← hgeom.tsum_eq]
    refine hshift.summable.tsum_le_tsum (fun j ↦ ?_) hgeom.summable
    have hpow : u ^ (2 * (j + 1) + 1) = u ^ 3 * (u ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hden : (3 : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) + 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hcoeff : 2 * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) ≤ 2 / 3 := by
      have := one_div_le_one_div_of_le (by norm_num) hden; linarith
    rw [hpow]
    calc 2 * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) * (u ^ 3 * (u ^ 2) ^ j)
      _ ≤ 2 / 3 * (u ^ 3 * (u ^ 2) ^ j) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 2 / 3 * u ^ 3 * (u ^ 2) ^ j := by ring

private lemma deTempleSeq_sub_succ (n : ℕ) :
    let u : ℝ := 1 / (2 * ((n : ℝ) + 1))
    deTempleSeq n - deTempleSeq (n + 1) = log ((1 + u) / (1 - u)) - 2 * u := by
  intro u
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hu1 : u < 1 := by
    dsimp [u]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1mu : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  have hratio : ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1 / 2) = (1 + u) / (1 - u) := by
    rw [div_eq_div_iff hden.ne' h1mu]
    dsimp [u]
    have h1 : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h1]
    ring
  rw [deTempleSeq_apply, deTempleSeq_apply, harmonic_succ, Rat.cast_add, Rat.cast_inv,
    Rat.cast_natCast, Nat.cast_succ]
  have hlog : log ((n : ℝ) + 1 + 1 / 2) - log ((n : ℝ) + 1 / 2) =
      log ((1 + u) / (1 - u)) := by
    rw [← log_div (by linarith) hden.ne', show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring,
      hratio]
  have h2u : 2 * u = ((n : ℝ) + 1)⁻¹ := by
    dsimp [u]; field_simp [hm.ne']
  linarith

private lemma deTempleSeq_sub_succ_gt (n : ℕ) :
    1 / (24 * ((n : ℝ) + 1) ^ 2) - 1 / (24 * ((n : ℝ) + 2) ^ 2) <
      deTempleSeq n - deTempleSeq (n + 1) := by
  set m : ℝ := (n : ℝ) + 1
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let u : ℝ := 1 / (2 * m)
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp [u]; rw [div_lt_one (by positivity)]; linarith
  have hlb := (log_one_add_div_one_sub_sub_two_mul_bounds hu0 hu1).1
  rw [← deTempleSeq_sub_succ n] at hlb
  have hstep : 1 / (24 * m ^ 2) - 1 / (24 * (m + 1) ^ 2) < 2 / 3 * u ^ 3 := by
    dsimp [u]
    have hsimp : 2 / 3 * (1 / (2 * m)) ^ 3 = 1 / (12 * m ^ 3) := by field_simp; ring
    rw [hsimp, div_sub_div _ _ (by positivity) (by positivity),
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hm1 : m + 1 = (n : ℝ) + 2 := by dsimp [m]; ring
  rw [hm1] at hstep
  exact hstep.trans hlb

private lemma deTempleSeq_sub_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    deTempleSeq n - deTempleSeq (n + 1) <
      1 / (24 * (n : ℝ) ^ 2) - 1 / (24 * ((n : ℝ) + 1) ^ 2) := by
  set m : ℝ := (n : ℝ) + 1
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hm2 : 2 ≤ m := by dsimp [m]; linarith
  let u : ℝ := 1 / (2 * m)
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp [u]; rw [div_lt_one (by positivity)]; linarith
  have hub := (log_one_add_div_one_sub_sub_two_mul_bounds hu0 hu1).2
  rw [← deTempleSeq_sub_succ n] at hub
  have h1mu : 0 < 1 - u ^ 2 := by nlinarith
  have hstep : 2 / 3 * u ^ 3 / (1 - u ^ 2) < 1 / (24 * (n : ℝ) ^ 2) - 1 / (24 * m ^ 2) := by
    have hsimp : 2 / 3 * u ^ 3 / (1 - u ^ 2) = 1 / (3 * m * (4 * m ^ 2 - 1)) := by
      dsimp [u]
      have h4m : 4 * m ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [h4m]; ring
    rw [hsimp, div_sub_div _ _ (by positivity) (by positivity),
      div_lt_div_iff₀ (by nlinarith) (by positivity)]
    have hnm : (n : ℝ) = m - 1 := by dsimp [m]; ring
    rw [hnm]
    nlinarith
  exact hub.trans_lt hstep

private lemma tendsto_one_div_24_mul_sq :
    Tendsto (fun N : ℕ ↦ 1 / (24 * ((N : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
  exact tendsto_const_nhds.div_atTop (hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 24))

/-- **DeTemple's sharp lower bound**: for every $k \in \mathbb{N}$,
$\frac{1}{24(k + 1)^2} < H_k - \log\left(k + \frac{1}{2}\right) - \gamma$. -/
theorem one_div_24_mul_sq_succ_lt_deTempleSeq_sub_eulerMascheroniConstant (k : ℕ) :
    1 / (24 * ((k : ℝ) + 1) ^ 2) < deTempleSeq k - eulerMascheroniConstant := by
  have htail : 1 / (24 * ((k : ℝ) + 2) ^ 2) ≤ deTempleSeq (k + 1) - eulerMascheroniConstant := by
    have hle : ∀ N : ℕ, 1 / (24 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) -
        1 / (24 * (((N + k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
        deTempleSeq (k + 1) - deTempleSeq (N + k + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hstep := (deTempleSeq_sub_succ_gt (N + k + 1)).le
        have heq1 : ((N + 1 + k + 1 : ℕ) : ℝ) + 1 = ((N + k + 1 : ℕ) : ℝ) + 2 := by
          push_cast; ring
        have heq2 : N + 1 + k + 1 = (N + k + 1) + 1 := by omega
        rw [heq1, heq2]; linarith
    have hlhs : Tendsto (fun N : ℕ ↦ 1 / (24 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) -
        1 / (24 * (((N + k + 1 : ℕ) : ℝ) + 1) ^ 2)) atTop
        (𝓝 (1 / (24 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_24_mul_sq.comp (tendsto_add_atTop_nat (k + 1)))
    have hrhs : Tendsto (fun N : ℕ ↦ deTempleSeq (k + 1) - deTempleSeq (N + k + 1)) atTop
        (𝓝 (deTempleSeq (k + 1) - eulerMascheroniConstant)) :=
      tendsto_const_nhds.sub (tendsto_deTempleSeq.comp (tendsto_add_atTop_nat (k + 1)))
    have hlim := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)
    rw [sub_zero] at hlim
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hlim
  linarith [deTempleSeq_sub_succ_gt k]

/-- **DeTemple's sharp upper bound**: for every $k \ge 1$,
$H_k - \log\left(k + \frac{1}{2}\right) - \gamma < \frac{1}{24 k^2}$. -/
theorem deTempleSeq_sub_eulerMascheroniConstant_lt_one_div_24_mul_sq {k : ℕ} (hk : 1 ≤ k) :
    deTempleSeq k - eulerMascheroniConstant < 1 / (24 * (k : ℝ) ^ 2) := by
  have htail : deTempleSeq (k + 1) - eulerMascheroniConstant ≤ 1 / (24 * ((k : ℝ) + 1) ^ 2) := by
    have hle : ∀ N : ℕ, deTempleSeq (k + 1) - deTempleSeq (N + k + 1) ≤
        1 / (24 * ((k + 1 : ℕ) : ℝ) ^ 2) - 1 / (24 * ((N + k + 1 : ℕ) : ℝ) ^ 2) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hstep := (deTempleSeq_sub_succ_lt (n := N + k + 1) (by omega)).le
        have heq1 : ((N + 1 + k + 1 : ℕ) : ℝ) = ((N + k + 1 : ℕ) : ℝ) + 1 := by
          push_cast; ring
        have heq2 : N + 1 + k + 1 = (N + k + 1) + 1 := by omega
        rw [heq1, heq2]; linarith
    have hlhs : Tendsto (fun N : ℕ ↦ deTempleSeq (k + 1) - deTempleSeq (N + k + 1)) atTop
        (𝓝 (deTempleSeq (k + 1) - eulerMascheroniConstant)) :=
      tendsto_const_nhds.sub (tendsto_deTempleSeq.comp (tendsto_add_atTop_nat (k + 1)))
    have hrhs : Tendsto (fun N : ℕ ↦ 1 / (24 * ((k + 1 : ℕ) : ℝ) ^ 2) -
        1 / (24 * ((N + k + 1 : ℕ) : ℝ) ^ 2)) atTop
        (𝓝 (1 / (24 * ((k + 1 : ℕ) : ℝ) ^ 2) - 0)) := by
      have h0 : Tendsto (fun N : ℕ ↦ 1 / (24 * ((N + k + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_24_mul_sq.comp (tendsto_add_atTop_nat k)).congr fun N ↦ ?_
        dsimp [Function.comp_def]
        push_cast; ring_nf
      exact tendsto_const_nhds.sub h0
    have hlim := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)
    rw [sub_zero] at hlim
    simpa [Nat.cast_add, Nat.cast_one] using hlim
  linarith [deTempleSeq_sub_succ_lt hk]

private lemma harmonic_62 :
    harmonic 62 = 928551009361054917576341971 / 197044480683803711251893600 := by
  norm_num [harmonic]

private lemma deTempleSeq_62 :
    deTempleSeq 62 = (928551009361054917576341971 / 197044480683803711251893600 : ℝ) -
      3 * log 5 + log 2 := by
  rw [deTempleSeq_apply, harmonic_62]
  have hval : ((62 : ℕ) : ℝ) + 1 / 2 = 5 ^ 3 / 2 := by norm_num
  rw [hval, log_div (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat]
  push_cast; ring

/-- Six-decimal lower bound on the Euler–Mascheroni constant: $0.577215 < \gamma$. -/
theorem eulerMascheroniConstant_gt_d6 :
    (577215 / 1000000 : ℝ) < eulerMascheroniConstant := by
  have h := deTempleSeq_sub_eulerMascheroniConstant_lt_one_div_24_mul_sq (k := 62) (by norm_num)
  rw [deTempleSeq_62] at h
  norm_num at h
  linarith [h, log_five_lt_d9, log_two_gt_d9]

/-- Six-decimal upper bound on the Euler–Mascheroni constant: $\gamma < 0.577216$. -/
theorem eulerMascheroniConstant_lt_d6 :
    eulerMascheroniConstant < (577216 / 1000000 : ℝ) := by
  have h := one_div_24_mul_sq_succ_lt_deTempleSeq_sub_eulerMascheroniConstant 62
  rw [deTempleSeq_62] at h
  norm_num at h
  linarith [h, log_five_gt_d9, log_two_lt_d9]

end DeTempleBounds

section SeriesBoundsAndEnclosures

open Finset Set

/-- Monotonicity of `Real.expIntegralSeries` on $[0, \infty)$. -/
theorem monotoneOn_expIntegralSeries_Ici : MonotoneOn expIntegralSeries (Ici 0) := by
  intro x hx y _ hxy
  rw [expIntegralSeries_apply, expIntegralSeries_apply]
  exact (summable_expIntegralSeries_term x).tsum_le_tsum
    (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy (n + 1)) (by positivity))
    (summable_expIntegralSeries_term y)

/-- Partial-sum lower bound for `Real.expIntegralSeries` at $x \ge 0$. -/
theorem sum_le_expIntegralSeries {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    (∑ n ∈ range N, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) ≤
      expIntegralSeries x := by
  rw [expIntegralSeries_apply]
  exact (summable_expIntegralSeries_term x).sum_le_tsum (range N) fun n _ ↦ by positivity

/-- Geometric tail upper bound for `Real.expIntegralSeries` when $0 \le x < N + 1$. -/
theorem expIntegralSeries_sub_sum_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hxN : x < (N : ℝ) + 1) :
    expIntegralSeries x -
        ∑ n ∈ range N, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) ≤
      x ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ)) *
        (1 - x / ((N : ℝ) + 1))⁻¹ := by
  have hs := summable_expIntegralSeries_term x
  have hsplit := hs.sum_add_tsum_nat_add N
  rw [expIntegralSeries_apply, ← hsplit, add_sub_cancel_left]
  set r : ℝ := x / ((N : ℝ) + 1)
  have hr0 : 0 ≤ r := div_nonneg hx (by positivity)
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr hxN
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
    (x ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ)))
  rw [← hgeom.tsum_eq]
  refine ((summable_nat_add_iff N).mpr hs).tsum_le_tsum (fun k ↦ ?_) hgeom.summable
  have hfac_ge : ((N + 1).factorial : ℝ) * ((N : ℝ) + 1) ^ k ≤ ((k + N + 1).factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, show k + 1 + N + 1 = (k + N + 1) + 1 by omega,
        Nat.factorial_succ (k + N + 1), Nat.cast_mul]
      have hle : (N : ℝ) + 1 ≤ ((k + N + 1 + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      calc ((N + 1).factorial : ℝ) * ((N : ℝ) + 1) ^ k * ((N : ℝ) + 1)
        _ ≤ ((k + N + 1).factorial : ℝ) * ((N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ ((k + N + 1).factorial : ℝ) * ((k + N + 1 + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ((k + N + 1 + 1 : ℕ) : ℝ) * ((k + N + 1).factorial : ℝ) := by ring
  have hden_ge : (((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ)) * ((N : ℝ) + 1) ^ k ≤
      ((k + N + 1 : ℕ) : ℝ) * ((k + N + 1).factorial : ℝ) := by
    have hkn : ((N + 1 : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + 1 ≤ k + N + 1)
    calc (((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ)) * ((N : ℝ) + 1) ^ k
      _ = ((N + 1 : ℕ) : ℝ) * (((N + 1).factorial : ℝ) * ((N : ℝ) + 1) ^ k) := by ring
      _ ≤ ((k + N + 1 : ℕ) : ℝ) * ((k + N + 1).factorial : ℝ) :=
        mul_le_mul hkn hfac_ge (by positivity) (by positivity)
  have hpow : x ^ (k + N + 1) = x ^ (N + 1) * x ^ k := by rw [← pow_add]; congr 1; omega
  have hrhs : x ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ)) * r ^ k =
      (x ^ (N + 1) * x ^ k) /
        ((((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ)) * ((N : ℝ) + 1) ^ k) := by
    dsimp [r]; rw [div_pow]; ring
  rw [hpow, hrhs]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge

private lemma expIntegralSeries_one_partial8 :
    (∑ n ∈ range 8, (1 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) =
      44635753 / 33868800 := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num [Nat.factorial]

/-- Four-decimal lower bound on $S(1) = \sum_{n=0}^\infty \frac{1}{(n + 1)(n + 1)!}$:
$1.3179 < S(1)$. -/
theorem expIntegralSeries_one_gt : (13179 / 10000 : ℝ) < expIntegralSeries 1 := by
  have hlb := sum_le_expIntegralSeries (x := 1) zero_le_one 8
  rw [expIntegralSeries_one_partial8] at hlb
  linarith

private lemma expIntegralSeries_one_lt_sharp : expIntegralSeries 1 < (131795 / 100000 : ℝ) := by
  have hub := expIntegralSeries_sub_sum_le (x := 1) zero_le_one 8 (by norm_num)
  rw [expIntegralSeries_one_partial8] at hub
  have htail : (1 : ℝ) ^ (8 + 1) / (((8 + 1 : ℕ) : ℝ) * ((8 + 1).factorial : ℝ)) *
      (1 - 1 / (((8 : ℕ) : ℝ) + 1))⁻¹ = 1 / 2903040 := by
    norm_num [Nat.factorial]
  rw [htail] at hub
  linarith

/-- Four-decimal upper bound on $S(1) = \sum_{n=0}^\infty \frac{1}{(n + 1)(n + 1)!}$:
$S(1) < 1.3180$. -/
theorem expIntegralSeries_one_lt : expIntegralSeries 1 < (13180 / 10000 : ℝ) := by
  linarith [expIntegralSeries_one_lt_sharp]

/-- Four-decimal lower bound on $\mathrm{li}(e)$: $1.8951 < \mathrm{li}(e)$. -/
theorem pvLogIntegral_exp_one_gt : (18951 / 10000 : ℝ) < pvLogIntegral (exp 1) := by
  rw [pvLogIntegral_eq_series (one_lt_exp_iff.mpr zero_lt_one), log_exp, log_one, add_zero]
  linarith [eulerMascheroniConstant_gt_d6, expIntegralSeries_one_gt]

/-- Four-decimal upper bound on $\mathrm{li}(e)$: $\mathrm{li}(e) < 1.8952$. -/
theorem pvLogIntegral_exp_one_lt : pvLogIntegral (exp 1) < (18952 / 10000 : ℝ) := by
  rw [pvLogIntegral_eq_series (one_lt_exp_iff.mpr zero_lt_one), log_exp, log_one, add_zero]
  linarith [eulerMascheroniConstant_lt_d6, expIntegralSeries_one_lt_sharp]

end SeriesBoundsAndEnclosures

section RamanujanSoldnerConstant

open Finset Set

private lemma log_one_add_div_one_sub_fifth_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 ≤ log ((1 + u) / (1 - u)) ∧
      log ((1 + u) / (1 - u)) ≤ 2 * u + 2 / 3 * u ^ 3 + 2 * u ^ 5 / (5 * (1 - u ^ 2)) := by
  have habs : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have hs := hasSum_log_sub_log_of_abs_lt_one habs
  have hsplit := hs.summable.sum_add_tsum_nat_add 3
  have hinit : (∑ k ∈ range 3, 2 * (1 / (2 * (k : ℝ) + 1)) * u ^ (2 * k + 1)) =
      2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 := by
    simp only [sum_range_succ, sum_range_zero]; norm_num
  have hlog_eq : log ((1 + u) / (1 - u)) = 2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 +
      ∑' k : ℕ, 2 * (1 / (2 * ((k + 3 : ℕ) : ℝ) + 1)) * u ^ (2 * (k + 3) + 1) := by
    rw [log_div (by linarith) (by linarith), ← hs.tsum_eq, ← hsplit, hinit]
  rw [hlog_eq]
  constructor
  · have hnn : 0 ≤ ∑' k : ℕ, 2 * (1 / (2 * ((k + 3 : ℕ) : ℝ) + 1)) * u ^ (2 * (k + 3) + 1) :=
      tsum_nonneg fun k ↦ by positivity
    linarith
  · have hu2 : u ^ 2 < 1 := by nlinarith
    have hgeom : HasSum (fun k : ℕ ↦ (2 / 5 * u ^ 7) * (u ^ 2) ^ k)
        (2 * u ^ 7 / (5 * (1 - u ^ 2))) := by
      have hg := (hasSum_geometric_of_lt_one (sq_nonneg u) hu2).mul_left (2 / 5 * u ^ 7)
      have heq : 2 / 5 * u ^ 7 * (1 - u ^ 2)⁻¹ = 2 * u ^ 7 / (5 * (1 - u ^ 2)) := by
        have hd : 1 - u ^ 2 ≠ 0 := by nlinarith
        field_simp [hd]
      rwa [heq] at hg
    have htail : (∑' k : ℕ, 2 * (1 / (2 * ((k + 3 : ℕ) : ℝ) + 1)) * u ^ (2 * (k + 3) + 1)) ≤
        2 * u ^ 7 / (5 * (1 - u ^ 2)) := by
      rw [← hgeom.tsum_eq]
      refine ((summable_nat_add_iff 3).mpr hs.summable).tsum_le_tsum (fun k ↦ ?_) hgeom.summable
      have hpow : u ^ (2 * (k + 3) + 1) = u ^ 7 * (u ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hden : (5 : ℝ) ≤ 2 * ((k + 3 : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hcoeff : 2 * (1 / (2 * ((k + 3 : ℕ) : ℝ) + 1)) ≤ 2 / 5 := by
        have := one_div_le_one_div_of_le (by norm_num) hden; linarith
      rw [hpow]
      calc 2 * (1 / (2 * ((k + 3 : ℕ) : ℝ) + 1)) * (u ^ 7 * (u ^ 2) ^ k)
        _ ≤ 2 / 5 * (u ^ 7 * (u ^ 2) ^ k) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = 2 / 5 * u ^ 7 * (u ^ 2) ^ k := by ring
    have halg : 2 / 5 * u ^ 5 + 2 * u ^ 7 / (5 * (1 - u ^ 2)) =
        2 * u ^ 5 / (5 * (1 - u ^ 2)) := by
      have hd : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [hd]; ring
    linarith

private lemma log_three_div_eight : log (3 / 8 : ℝ) = log 3 - 3 * log 2 := by
  rw [log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow,
    Nat.cast_ofNat]

private lemma pvLogIntegral_14513_lt_zero : pvLogIntegral (14513 / 10000) < 0 := by
  have hy_pos : 0 < log (14513 / 10000) := log_pos (by norm_num)
  let u : ℝ := 4513 / 24513
  have hub_x := (log_one_add_div_one_sub_fifth_bounds (u := u) (by dsimp [u]; norm_num)
    (by dsimp [u]; norm_num)).2
  rw [show (1 + u) / (1 - u) = (14513 / 10000 : ℝ) by dsimp [u]; norm_num] at hub_x
  let y₁ : ℝ := 37247 / 100000
  have hy_le : log (14513 / 10000) ≤ y₁ := by dsimp [u, y₁] at hub_x ⊢; linarith
  have hy₁_pos : 0 < y₁ := by dsimp [y₁]; norm_num
  let v : ℝ := (3 / 8 - y₁) / (3 / 8 + y₁)
  have hlb_v := (log_one_add_div_one_sub_fifth_bounds (u := v) (by dsimp [v, y₁]; norm_num)
    (by dsimp [v, y₁]; norm_num)).1
  rw [show (1 + v) / (1 - v) = (3 / 8 : ℝ) / y₁ by dsimp [v, y₁]; norm_num,
    log_div (by norm_num) hy₁_pos.ne'] at hlb_v
  have hlogy_le : log (log (14513 / 10000)) ≤ log y₁ := log_le_log hy_pos hy_le
  have hS_mono : expIntegralSeries (log (14513 / 10000)) ≤ expIntegralSeries y₁ :=
    monotoneOn_expIntegralSeries_Ici hy_pos.le hy₁_pos.le hy_le
  have hS_ub := expIntegralSeries_sub_sum_le hy₁_pos.le 4 (by dsimp [y₁]; norm_num)
  have hS_bound : (∑ n ∈ range 4, y₁ ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) +
      y₁ ^ (4 + 1) / (((4 + 1 : ℕ) : ℝ) * ((4 + 1).factorial : ℝ)) *
        (1 - y₁ / ((4 : ℝ) + 1))⁻¹ < 41024 / 100000 := by
    dsimp [y₁]; simp only [sum_range_succ, sum_range_zero]; norm_num [Nat.factorial]
  have hS_y1 : expIntegralSeries y₁ < 41024 / 100000 := by linarith
  have hv_num : (6769 / 1000000 : ℝ) < 2 * v + 2 / 3 * v ^ 3 + 2 / 5 * v ^ 5 := by
    dsimp [v, y₁]; norm_num
  rw [pvLogIntegral_eq_series (by norm_num)]
  linarith [eulerMascheroniConstant_lt_d6, log_three_div_eight, log_three_lt_d9, log_two_gt_d9]

private lemma pvLogIntegral_14514_pos : 0 < pvLogIntegral (14514 / 10000) := by
  have hy_pos : 0 < log (14514 / 10000) := log_pos (by norm_num)
  let u : ℝ := 4514 / 24514
  have hlb_x := (log_one_add_div_one_sub_fifth_bounds (u := u) (by dsimp [u]; norm_num)
    (by dsimp [u]; norm_num)).1
  rw [show (1 + u) / (1 - u) = (14514 / 10000 : ℝ) by dsimp [u]; norm_num] at hlb_x
  let y₂ : ℝ := 37252 / 100000
  have hy₂_pos : 0 < y₂ := by dsimp [y₂]; norm_num
  have hy_ge : y₂ ≤ log (14514 / 10000) := by dsimp [u, y₂] at hlb_x ⊢; linarith
  let v : ℝ := (3 / 8 - y₂) / (3 / 8 + y₂)
  have hub_v := (log_one_add_div_one_sub_fifth_bounds (u := v) (by dsimp [v, y₂]; norm_num)
    (by dsimp [v, y₂]; norm_num)).2
  rw [show (1 + v) / (1 - v) = (3 / 8 : ℝ) / y₂ by dsimp [v, y₂]; norm_num,
    log_div (by norm_num) hy₂_pos.ne'] at hub_v
  have hlogy_ge : log y₂ ≤ log (log (14514 / 10000)) := log_le_log hy₂_pos hy_ge
  have hS_mono : expIntegralSeries y₂ ≤ expIntegralSeries (log (14514 / 10000)) :=
    monotoneOn_expIntegralSeries_Ici hy₂_pos.le hy_pos.le hy_ge
  have hS_lb := sum_le_expIntegralSeries hy₂_pos.le 4
  have hS_bound : (41028 / 100000 : ℝ) <
      ∑ n ∈ range 4, y₂ ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
    dsimp [y₂]; simp only [sum_range_succ, sum_range_zero]; norm_num [Nat.factorial]
  have hS_y2 : (41028 / 100000 : ℝ) < expIntegralSeries y₂ := by linarith
  have hv_num : 2 * v + 2 / 3 * v ^ 3 + 2 * v ^ 5 / (5 * (1 - v ^ 2)) < (6636 / 1000000 : ℝ) := by
    dsimp [v, y₂]; norm_num
  rw [pvLogIntegral_eq_series (by norm_num)]
  linarith [eulerMascheroniConstant_gt_d6, log_three_div_eight, log_three_gt_d9, log_two_lt_d9]

/-- Existence of a zero of `Real.pvLogIntegral` inside $(1.4513, 1.4514)$. -/
theorem exists_pvLogIntegral_eq_zero :
    ∃ x ∈ Ioo (14513 / 10000 : ℝ) (14514 / 10000), pvLogIntegral x = 0 := by
  have hcont : ContinuousOn pvLogIntegral (Icc (14513 / 10000) (14514 / 10000)) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
    exact (hasDerivAt_pvLogIntegral (zero_lt_one.trans hx1) (ne_of_gt hx1)).continuousAt
      |>.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Icc (pvLogIntegral (14513 / 10000)) (pvLogIntegral (14514 / 10000)) :=
    ⟨pvLogIntegral_14513_lt_zero.le, pvLogIntegral_14514_pos.le⟩
  obtain ⟨x, hx_mem, hx_zero⟩ := intermediate_value_Icc (by norm_num) hcont h0
  refine ⟨x, ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ ?_, lt_of_le_of_ne hx_mem.2 fun h ↦ ?_⟩, hx_zero⟩
  · have hlt := pvLogIntegral_14513_lt_zero
    rw [h, hx_zero] at hlt
    exact lt_irrefl 0 hlt
  · have hgt := pvLogIntegral_14514_pos
    rw [← h, hx_zero] at hgt
    exact lt_irrefl 0 hgt

/-- The **Ramanujan–Soldner constant** $\mu \approx 1.451369\dots$, the unique zero of the
Cauchy principal-value logarithmic integral `Real.pvLogIntegral` on $(0, 1) \cup (1, \infty)$. -/
noncomputable def ramanujanSoldnerConstant : ℝ :=
  Classical.choose exists_pvLogIntegral_eq_zero

/-- Four-decimal lower bound on the Ramanujan–Soldner constant: $1.4513 < \mu$. -/
theorem ramanujanSoldnerConstant_gt : (14513 / 10000 : ℝ) < ramanujanSoldnerConstant :=
  (Classical.choose_spec exists_pvLogIntegral_eq_zero).1.1

/-- Four-decimal upper bound on the Ramanujan–Soldner constant: $\mu < 1.4514$. -/
theorem ramanujanSoldnerConstant_lt : ramanujanSoldnerConstant < (14514 / 10000 : ℝ) :=
  (Classical.choose_spec exists_pvLogIntegral_eq_zero).1.2

/-- The Ramanujan–Soldner constant satisfies $1 < \mu$. -/
theorem one_lt_ramanujanSoldnerConstant : 1 < ramanujanSoldnerConstant :=
  lt_trans (by norm_num) ramanujanSoldnerConstant_gt

/-- Defining zero identity $\mathrm{li}(\mu) = 0$ for the Ramanujan–Soldner constant. -/
theorem pvLogIntegral_ramanujanSoldnerConstant : pvLogIntegral ramanujanSoldnerConstant = 0 :=
  (Classical.choose_spec exists_pvLogIntegral_eq_zero).2

/-- Sign characterization on $(1, \infty)$: $\mathrm{li}(x) < 0 \iff x < \mu$. -/
theorem pvLogIntegral_lt_zero_iff_of_gt_one {x : ℝ} (hx : 1 < x) :
    pvLogIntegral x < 0 ↔ x < ramanujanSoldnerConstant := by
  rw [← pvLogIntegral_ramanujanSoldnerConstant]
  exact strictMonoOn_pvLogIntegral_Ioi_one.lt_iff_lt hx one_lt_ramanujanSoldnerConstant

/-- Sign characterization on $(1, \infty)$: $0 < \mathrm{li}(x) \iff \mu < x$. -/
theorem pvLogIntegral_pos_iff_of_gt_one {x : ℝ} (hx : 1 < x) :
    0 < pvLogIntegral x ↔ ramanujanSoldnerConstant < x := by
  rw [← pvLogIntegral_ramanujanSoldnerConstant]
  exact strictMonoOn_pvLogIntegral_Ioi_one.lt_iff_lt one_lt_ramanujanSoldnerConstant hx

/-- Global uniqueness of the Ramanujan–Soldner constant on $(0, 1) \cup (1, \infty)$: if $x > 0$,
$x \ne 1$, and $\mathrm{li}(x) = 0$, then $x = \mu$. -/
theorem eq_ramanujanSoldnerConstant_of_pvLogIntegral_eq_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1)
    (hzero : pvLogIntegral x = 0) : x = ramanujanSoldnerConstant := by
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · exfalso
    have hneg : pvLogIntegral x < 0 := by
      rw [pvLogIntegral_eq_neg_expIntegralE1 hx0 hlt]
      exact neg_lt_zero.mpr (expIntegralE1_pos (neg_pos.mpr (log_neg hx0 hlt)))
    linarith
  · exact strictMonoOn_pvLogIntegral_Ioi_one.injOn hgt one_lt_ramanujanSoldnerConstant
      (hzero.trans pvLogIntegral_ramanujanSoldnerConstant.symm)

/-- Integral representation of $\mathrm{li}(x)$ anchored at the Ramanujan–Soldner constant for
every $x > 1$: $\mathrm{li}(x) = \int_\mu^x \frac{du}{\log u}$. -/
theorem pvLogIntegral_eq_integral_from_ramanujanSoldner {x : ℝ} (hx : 1 < x) :
    pvLogIntegral x = ∫ u in ramanujanSoldnerConstant..x, (log u)⁻¹ := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ (log u)⁻¹) MeasureTheory.volume
      ramanujanSoldnerConstant x := by
    simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_ramanujanSoldnerConstant hx
  have hftc : ∫ u in ramanujanSoldnerConstant..x, (log u)⁻¹ =
      pvLogIntegral x - pvLogIntegral ramanujanSoldnerConstant := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) hint
    rw [Set.mem_uIcc] at hu
    have hu1 : 1 < u := by
      rcases hu with h | h
      · exact one_lt_ramanujanSoldnerConstant.trans_le h.1
      · exact hx.trans_le h.1
    exact hasDerivAt_pvLogIntegral (zero_lt_one.trans hu1) (ne_of_gt hu1)
  rw [pvLogIntegral_ramanujanSoldnerConstant, sub_zero] at hftc
  exact hftc.symm

end RamanujanSoldnerConstant

end Real
