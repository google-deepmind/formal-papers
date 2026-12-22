module

public import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.Basic

import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.OscillatoryIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Unsmoothed Hardy–Littlewood Approximate Functional Equation for `riemannZeta`

Formalizes the unsmoothed Hardy–Littlewood Approximate Functional Equation (Titchmarsh,
*The Theory of the Riemann Zeta-Function*, Theorem 4.13) on the critical strip:
$R_N(s) = \zeta(s) - \sum_{n=1}^{N} n^{-s} - \chi(s)\sum_{n=1}^{N} n^{-(1 - s)}$ is holomorphic
on $0 < \mathrm{Re}(s) < 1$ and satisfies $\|R_N(s)\| \le C\,(\mathrm{Im}\,s)^{-\mathrm{Re}(s)/2}$
uniformly for $\frac{1}{4} \le \mathrm{Re}(s) \le \frac{3}{4}$, $\mathrm{Im}(s) \ge T_0$, and
$|N - \sqrt{\mathrm{Im}(s)/(2\pi)}| \le 2$.

## Main definitions

* `PaperLib.RiemannSiegel.approxFuncEqRem`

## Main results

* `PaperLib.RiemannSiegel.approxFuncEqRem_def`,
  `PaperLib.RiemannSiegel.differentiableAt_approxFuncEqRem`,
  `PaperLib.RiemannSiegel.exists_norm_approxFuncEqRem_le`

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Oxford University Press, 1987.
* Harold M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974.
* G. H. Hardy & J. E. Littlewood, *Proc. LMS* s2-21 (1923), 39–74, doi:10.1112/plms/s2-21.1.39;
  *Acta Math.* 41 (1916), 119–196, doi:10.1007/bf02422942.
* S. W. Graham & G. Kolesnik, *Van der Corput's Method of Exponential Sums*,
  Cambridge University Press, 1991, doi:10.1017/cbo9780511661976.
* Jan Moser, *On statistical arc length of the Riemann $Z(t)$-curve*, arXiv:1506.02395 (2015)
  (source licensed under CC BY 3.0).
-/

public section

open Complex Filter MeasureTheory Real Set Topology

namespace PaperLib.RiemannSiegel

/-! ### 1. Definition and Holomorphy of the Approximate Functional Equation Remainder -/

/-- The unsmoothed symmetric Approximate Functional Equation remainder
$R_N(s) = \zeta(s) - \sum_{n=1}^{N} n^{-s} - \chi(s)\sum_{n=1}^{N} n^{-(1 - s)}$. -/
noncomputable def approxFuncEqRem (N : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) -
    zetaChi s * ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - s))

/-- Definitional expansion of `approxFuncEqRem`. -/
theorem approxFuncEqRem_def (N : ℕ) (s : ℂ) :
    approxFuncEqRem N s = riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) -
      zetaChi s * ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - s)) := by rfl

/-- `approxFuncEqRem N` is complex-differentiable on the open critical strip `0 < s.re < 1`. -/
theorem differentiableAt_approxFuncEqRem (N : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DifferentiableAt ℂ (approxFuncEqRem N) s := by
  have h1 := differentiableAt_riemannZeta (s := s) fun h ↦ by
    rw [h, Complex.one_re] at hs1; linarith
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) s :=
    DifferentiableAt.fun_sum fun n hn ↦ differentiableAt_id.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hn; omega)))
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - w))) s :=
    DifferentiableAt.fun_sum fun n hn ↦
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).neg.const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hn; omega)))
  rw [show approxFuncEqRem N = fun w : ℂ ↦ riemannZeta w - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) -
      zetaChi w * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - w))) from funext (approxFuncEqRem_def N)]
  exact (h1.sub h2).sub ((differentiableAt_zetaChi hs0 hs1).mul h3)

/-! ### 2. Elementary Series Bounds, Index Helpers, and Oscillatory Identities -/

private noncomputable abbrev oscPhase (t c u : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((c * u - t * Real.log u : ℝ) : ℂ))

private lemma rpow_one_sub {x σ : ℝ} (hx : 0 < x) : x ^ (1 - σ) = x * x ^ (-σ) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]

private lemma rpow_two_sub {x σ : ℝ} (hx : 0 < x) : x ^ (2 - σ) = x ^ 2 * x ^ (-σ) := by
  rw [show 2 - σ = 2 + -σ by ring, Real.rpow_add hx, Real.rpow_two]

private lemma rpow_neg_sub_one {x σ : ℝ} (hx : 0 < x) : x ^ (-σ) / x = x ^ (-σ - 1) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx, sub_eq_add_neg]

private lemma sum_range_shift_eq_Icc {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a : ℕ}
    (ha : 1 ≤ a) : ∀ n : ℕ, ∑ k ∈ Finset.range n, f (k + a) = ∑ m ∈ Finset.Icc a (a + n - 1), f m
  | 0 => by rw [Finset.sum_range_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | n + 1 => Finset.sum_nbij (fun k ↦ k + a)
      (fun _ hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun m hm ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m - a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
      (fun _ _ ↦ rfl)

private lemma sum_Icc_reflect {α : Type*} [AddCommMonoid α] (f : ℕ → α) {N a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) :
    ∑ m ∈ Finset.Icc a b, f (N - m) = ∑ j ∈ Finset.Icc (N - b) (N - a), f j :=
  Finset.sum_nbij (fun m ↦ N - m) (fun _ hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
    (fun _ h1 _ h2 h ↦ by simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2; dsimp at h; omega)
    (fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨N - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) :
    ∑ m ∈ Finset.Icc a c, f m = (∑ m ∈ Finset.Icc a b, f m) + ∑ m ∈ Finset.Icc (b + 1) c, f m := by
  rw [← show Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at *; omega)]

private lemma sum_range_inv_add_sq_le {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  refine (Finset.sum_le_sum fun k _ ↦ show (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2 ≤
      (1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + M : ℕ) : ℝ) by
    push_cast; rw [show (k : ℝ) + 1 + M = (k : ℝ) + M + 1 by ring,
      div_sub_div _ _ (by positivity) (by positivity),
      show (1 : ℝ) * ((k : ℝ) + M + 1) - ((k : ℝ) + M) * 1 = 1 by ring]; gcongr; nlinarith).trans ?_
  rw [Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ)) K, zero_add]
  linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((K + M : ℕ) : ℝ) by positivity]

private lemma summable_inv_add_sq (M : ℕ) (hM : 1 ≤ M) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_add_sq_le hM)

private lemma tsum_inv_add_sq_le_inv {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) :=
  (summable_inv_add_sq M hM).tsum_le_of_sum_range_le (sum_range_inv_add_sq_le hM)

private lemma sum_range_inv_add_one_sq_le_two :
    ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ']
    have h1 := sum_range_inv_add_sq_le (M := 1) le_rfl K
    simp only [Nat.cast_add, Nat.cast_one, div_one] at h1 ⊢; linarith

private lemma summable_inv_add_one_sq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) sum_range_inv_add_one_sq_le_two

private lemma tsum_inv_add_one_sq_le_two : ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 :=
  summable_inv_add_one_sq.tsum_le_of_sum_range_le sum_range_inv_add_one_sq_le_two

private lemma sum_Icc_inv_sq_le_two {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega : Finset.Icc a b ⊆ Finset.Icc 1 b)
    fun _ _ _ ↦ by positivity).trans ?_
  have h := (sum_range_shift_eq_Icc (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) le_rfl b).symm
  rw [show 1 + b - 1 = b by omega] at h
  rw [h]; simpa [Nat.cast_add, Nat.cast_one] using sum_range_inv_add_one_sq_le_two b

private lemma cpow_neg_eq_rpow_mul_exp {u : ℝ} (hu : 0 < u) (s : ℂ) :
    (u : ℂ) ^ (-s) = ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im 0 u := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le, Real.rpow_def_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; apply Complex.ext <;> simp; ring

private lemma exp_phase_mul_exp_I (t c u : ℝ) :
    oscPhase t 0 u * Complex.exp (((c * u : ℝ) : ℂ) * Complex.I) = oscPhase t c u := by
  dsimp [oscPhase]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma two_mul_cpow_neg_mul_cos {u : ℝ} (hu : 0 < u) (s : ℂ) (c : ℝ) :
    2 * ((u : ℂ) ^ (-s) * (Real.cos (c * u) : ℂ)) =
      ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u +
        ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im (-c) u := by
  rw [cpow_neg_eq_rpow_mul_exp hu s, Complex.ofReal_cos, Complex.cos,
    ← exp_phase_mul_exp_I s.im c u,
    ← show oscPhase s.im 0 u * Complex.exp (-(((c * u : ℝ) : ℂ)) * Complex.I) =
      oscPhase s.im (-c) u by simpa [neg_mul] using exp_phase_mul_exp_I s.im (-c) u]; ring

private lemma cpow_neg_sub_one_mul_sin {u : ℝ} (hu : 0 < u) (s : ℂ) (c : ℝ) :
    (u : ℂ) ^ (-s - 1) * (Real.sin (c * u) : ℂ) =
      (1 / (2 * Complex.I)) * (((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u -
        ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im (-c) u) := by
  have hpow : (u : ℂ) ^ (-s - 1) = ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im 0 u := by
    simpa [sub_eq_add_neg, add_comm, neg_add] using cpow_neg_eq_rpow_mul_exp hu (s + 1)
  have hsin : (Real.sin (c * u) : ℂ) = (1 / (2 * Complex.I)) *
      (Complex.exp (((c * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((c * u : ℝ) : ℂ)) * Complex.I)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [(by simp : (2 * Complex.I : ℂ) ≠ 0)]; ring_nf; simp [Complex.I_sq]
  rw [hpow, hsin, ← exp_phase_mul_exp_I s.im c u,
    ← show oscPhase s.im 0 u * Complex.exp (-(((c * u : ℝ) : ℂ)) * Complex.I) =
      oscPhase s.im (-c) u by simpa [neg_mul] using exp_phase_mul_exp_I s.im (-c) u]; ring

/-! ### 3. Exact Decomposition of `approxFuncEqRem` via Sine Integrals -/

private lemma zetaChi_mul_cpow_eq_mellin_sin {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (s / (Real.pi * (m : ℂ))) * ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ) =
      zetaChi s * (m : ℂ) ^ (-(1 - s)) := by
  have hmellin := integral_cpow_neg_sub_one_mul_sin_Ioi hs0 hs1
    (by positivity : 0 < 2 * Real.pi * m)
  rw [show 2 * s / ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = s / (Real.pi * (m : ℂ)) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]] at hmellin
  rw [hmellin, zetaChi_def]
  have hpow : (2 : ℂ) * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ^ (s - 1) =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * (m : ℂ) ^ (-(1 - s)) := by
    rw [show ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * ((m : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_mul_cpow (by positivity),
      show ((2 * Real.pi : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * (Real.pi : ℂ) by push_cast; rfl,
      Complex.ofReal_mul_cpow (by positivity),
      show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, Complex.ofReal_natCast,
      show (m : ℂ) ^ (s - 1) = (m : ℂ) ^ (-(1 - s)) by congr 1; ring]
    have h2 : (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s := by
      nth_rw 1 [← Complex.cpow_one (2 : ℂ)]
      rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
    linear_combination h2 * ((Real.pi : ℂ) ^ (s - 1) * (m : ℂ) ^ (-(1 - s)))
  linear_combination hpow * (Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s))

private lemma approxFuncEqRem_eq_decomp {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    let T : ℕ → ℂ := fun m ↦ (s / (Real.pi * (m : ℂ))) *
      ∫ u in Ioi (N : ℝ), (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)
    Summable (fun k : ℕ ↦ T (k + N + 1)) ∧
      approxFuncEqRem N s = (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) -
        (∑ m ∈ Finset.Icc 1 N, (s / (Real.pi * (m : ℂ))) * ∫ u in Ioc (0 : ℝ) N,
          (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)) +
        ∑' k : ℕ, T (k + N + 1) := by
  intro T
  obtain ⟨hsumm, htsum⟩ := riemannZeta_sub_sum_Icc_eq_tsum_sin_integral hs0 hs1 hN
  have hT_s : Summable (fun k : ℕ ↦ T (k + 1)) := hsumm.congr fun k ↦ by dsimp [T]; push_cast; rfl
  refine ⟨(summable_nat_add_iff N).mpr hT_s, ?_⟩
  have hfin_split : ∑ m ∈ Finset.Icc 1 N, T m =
      zetaChi s * (∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-(1 - s))) -
        ∑ m ∈ Finset.Icc 1 N, (s / (Real.pi * (m : ℂ))) * ∫ u in Ioc (0 : ℝ) N,
          (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hint := integrableOn_cpow_neg_sub_one_mul_sin_Ioi hs0 hs1
      (by positivity : 0 < 2 * Real.pi * (m : ℝ))
    have hu := Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ (N : ℝ))
    have hadd := setIntegral_union (s := Ioc (0 : ℝ) N) (t := Ioi (N : ℝ))
      (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2) measurableSet_Ioi
      (hint.mono_set (hu ▸ subset_union_left)) (hint.mono_set (hu ▸ subset_union_right))
    rw [hu] at hadd; dsimp only [T]
    rw [eq_sub_of_add_eq' hadd.symm, mul_sub, zetaChi_mul_cpow_eq_mellin_sin hs0 hs1 hm1]
  have htsum' : riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + ∑' k : ℕ, T (k + 1) := by
    rw [htsum]; congr 1; exact tsum_congr fun k ↦ by dsimp [T]; push_cast; rfl
  have hfin_Icc : ∑ k ∈ Finset.range N, T (k + 1) = ∑ m ∈ Finset.Icc 1 N, T m := by
    simpa [show 1 + N - 1 = N by omega] using sum_range_shift_eq_Icc T le_rfl N
  rw [approxFuncEqRem_def, htsum', ← hT_s.sum_add_tsum_nat_add N, hfin_Icc, hfin_split]; ring

private lemma sin_integral_Ioc_eq_two_cos_integral_Ioc {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (s / (Real.pi * (m : ℂ))) * ∫ u in Ioc (0 : ℝ) N,
        (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ) =
      2 * ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s) * (Real.cos (2 * Real.pi * (m : ℝ) * u) : ℂ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a : ℝ := 2 * Real.pi * m; have ha_pos : 0 < a := by dsimp [a]; positivity
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-s) * (Real.sin (a * u) : ℂ)
  let F' : ℝ → ℂ := fun u ↦ -s * ((u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ)) +
    (a : ℂ) * ((u : ℂ) ^ (-s) * (Real.cos (a * u) : ℂ))
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) N, HasDerivAt F (F' u) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1)) u := by
      simpa only [mul_one, id_eq] using
        ((hasDerivAt_id (u : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hu.1)).comp_ofReal
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.sin (a * x) : ℂ))
        ((a * Real.cos (a * u) : ℝ) : ℂ) u := ((Real.hasDerivAt_sin (a * u)).comp u
      (by simpa using (hasDerivAt_id u).const_mul a)).ofReal_comp.congr_deriv (by push_cast; ring)
    convert h1.mul h2 using 1; dsimp [F']; push_cast; ring
  have hint_sin : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ))
      (Ioc (0 : ℝ) N) :=
    (integrableOn_cpow_neg_sub_one_mul_sin_Ioi hs0 hs1 ha_pos).mono_set (fun _ hu ↦ hu.1)
  have hint_cos : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-s) * (Real.cos (a * u) : ℂ))
      (Ioc (0 : ℝ) N) := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (N : ℝ))
      (by linarith : -1 < -s.re)).1).mono'
      (((show ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s)) (Ioc (0 : ℝ) N) from fun u hu ↦
        (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.1.ne')).continuousWithinAt).mul
        (by fun_prop)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, Complex.norm_real, Real.norm_eq_abs,
      Complex.neg_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) (Real.abs_cos_le_one _)
  have ht0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc := ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - s.re)).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [Real.zero_rpow (by linarith : 1 - s.re ≠ 0)] at hc
    refine squeeze_zero' (g := fun u : ℝ ↦ a * u ^ (1 - s.re))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hc.const_mul a)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp [F]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real,
      Real.norm_eq_abs, Complex.neg_re, rpow_one_sub hu]
    nlinarith [Real.rpow_nonneg hu.le (-s.re),
      show |Real.sin (a * u)| ≤ a * u by
        simpa [abs_of_pos (mul_pos ha_pos hu)] using (Real.abs_sin_le_abs : |Real.sin (a * u)| ≤ _)]
  have htN : Tendsto F (𝓝[<] (N : ℝ)) (𝓝 0) :=
    (show F N = 0 by
      dsimp [F, a]
      rw [show 2 * Real.pi * m * N = ((2 * m * N : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]; simp) ▸
    ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hN_pos.ne')).mul
      (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hN_pos hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hN_pos.le).mpr
      ((hint_sin.const_mul (-s)).add (hint_cos.const_mul (a : ℂ)))) ht0 htN
  rw [intervalIntegral.integral_of_le hN_pos.le, sub_self] at hftc; dsimp only [F'] at hftc
  rw [integral_add (hint_sin.const_mul (-s)) (hint_cos.const_mul (a : ℂ)), integral_const_mul,
    integral_const_mul, show (a : ℂ) = 2 * Real.pi * (m : ℂ) by dsimp [a]; push_cast; ring] at hftc
  have hdiv := congrArg (fun z : ℂ ↦ z / (Real.pi * (m : ℂ))) hftc
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Nat.cast_ne_zero.mpr (by omega : m ≠ 0)] at hdiv ⊢; linear_combination -hdiv

/-! ### 4. Oscillatory Integral Curvature and Integration-by-Parts Engines -/

private lemma norm_integral_rpow_exp_Icc_le (a b α_pow t c m_curv : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α_pow) (ht : 0 < t) (hm : 0 < m_curv)
    (hcurv : m_curv ≤ t / b ^ 2) :
    ‖∫ u in a..b, ((u ^ (-α_pow) : ℝ) : ℂ) * oscPhase t c u‖ ≤
      24 * a ^ (-α_pow) / Real.sqrt m_curv := by
  let g : ℝ → ℂ := fun u ↦ ((u ^ (-α_pow) : ℝ) : ℂ); let φ : ℝ → ℝ := fun u ↦ c * u - t * Real.log u
  have hg_cd : ContDiffOn ℝ 1 g (Icc a b) := fun u hu ↦ (Complex.ofRealCLM.contDiff.contDiffAt.comp
    u (Real.contDiffAt_rpow_const_of_ne (ha.trans_le hu.1).ne')).contDiffWithinAt
  have hφ_cd : ContDiffOn ℝ 2 φ (Icc a b) := fun u hu ↦ ((contDiffAt_const.mul contDiffAt_id).sub
    (contDiffAt_const.mul (Real.contDiffAt_log.mpr (ha.trans_le hu.1).ne'))).contDiffWithinAt
  have hM : ∀ u ∈ Icc a b, ‖g u‖ ≤ a ^ (-α_pow) := fun u hu ↦ by
    dsimp [g]; rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (ha.trans_le hu.1).le _)]
    exact Real.rpow_le_rpow_of_nonpos ha hu.1 (by linarith)
  have hdg : ∀ u ∈ Icc a b, HasDerivAt g (((-α_pow * u ^ (-α_pow - 1) : ℝ) : ℂ)) u :=
    fun u hu ↦ ((Real.hasDerivAt_rpow_const (p := -α_pow)
      (Or.inl (ha.trans_le hu.1).ne')).ofReal_comp).congr_deriv (by push_cast; ring)
  have hV : (∫ u in a..b, ‖deriv g u‖) ≤ a ^ (-α_pow) := by
    rw [intervalIntegral.integral_congr fun u hu ↦ by
        have hc : u ∈ Icc a b := uIcc_of_le hab ▸ hu
        rw [(hdg u hc).deriv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos hα, abs_of_nonneg (Real.rpow_nonneg (ha.trans_le hc.1).le _)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -u ^ (-α_pow))
        (fun u hu ↦ ((Real.hasDerivAt_rpow_const (p := -α_pow)
          (Or.inl (ha.trans_le (uIcc_of_le hab ▸ hu).1).ne')).fun_neg).congr_deriv (by ring))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hab]; exact continuousOn_const.mul fun u hu ↦
            (Real.continuousAt_rpow_const u (-α_pow - 1)
              (Or.inl (ha.trans_le hu.1).ne')).continuousWithinAt))]
    linarith [Real.rpow_nonneg (ha.trans_le hab).le (-α_pow)]
  have hφ_lb : ∀ u ∈ Icc a b, m_curv ≤ |iteratedDeriv 2 φ u| := fun u hu ↦ by
    have hu_pos : 0 < u := ha.trans_le hu.1
    have hev : deriv φ =ᶠ[𝓝 u] fun x : ℝ ↦ c - t / x :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu_pos) fun x hx ↦
        (((by simpa using (hasDerivAt_id x).const_mul c : HasDerivAt (fun y : ℝ ↦ c * y) c x).sub
          ((Real.hasDerivAt_log hx.ne').const_mul t)).congr_deriv (by rw [div_eq_mul_inv])).deriv
    have hd2 : HasDerivAt (fun x : ℝ ↦ c - t / x) (t / u ^ 2) u := ((hasDerivAt_const u c).sub
      ((hasDerivAt_const u t).div (hasDerivAt_id u) hu_pos.ne')).congr_deriv (by simp; ring)
    rw [congrFun (iteratedDeriv_succ (n := 1)) u, iteratedDeriv_one, hev.deriv_eq, hd2.deriv,
      abs_of_pos (by positivity)]
    exact hcurv.trans (div_le_div_of_nonneg_left ht.le (by positivity)
      (pow_le_pow_left₀ hu_pos.le hu.2 2))
  have h := norm_integral_mul_exp_I_le_of_second_deriv hab hm hg_cd hM hV hφ_cd hφ_lb
  exact h.trans_eq (by ring)

private lemma hasDerivAt_rpow_div_linear_pow {u p a b : ℝ} (hu : 0 < u) (hd : a * u + b ≠ 0)
    (k : ℕ) :
    HasDerivAt (fun x : ℝ ↦ x ^ p / (a * x + b) ^ k)
      (p * u ^ (p - 1) / (a * u + b) ^ k - (k : ℝ) * a * u ^ p / (a * u + b) ^ (k + 1)) u := by
  refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).fun_div
    ((by simpa using ((hasDerivAt_id u).const_mul a).add_const b :
      HasDerivAt (fun x : ℝ ↦ a * x + b) a u).fun_pow k) (pow_ne_zero k hd)).congr_deriv ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp [pow_ne_zero (k + 1) hd, pow_ne_zero (k + 2) hd, hd]; ring

private lemma hasDerivAt_oscPhase {u t c : ℝ} (hu : 0 < u) :
    HasDerivAt (oscPhase t c) (Complex.I * ((c - t / u : ℝ) : ℂ) * oscPhase t c u) u := by
  have hφ : HasDerivAt (fun x : ℝ ↦ c * x - t * Real.log x) (c - t / u) u :=
    ((by simpa using (hasDerivAt_id u).const_mul c : HasDerivAt (fun x : ℝ ↦ c * x) c u).fun_sub
      ((Real.hasDerivAt_log hu.ne').const_mul t)).congr_deriv (by rw [div_eq_mul_inv])
  exact (hφ.ofReal_comp.const_mul Complex.I).cexp.congr_deriv (by ring)

private lemma norm_oscPhase (t c u : ℝ) : ‖oscPhase t c u‖ = 1 := by
  dsimp [oscPhase]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma integrableOn_ofReal_mul_oscPhase {s : Set ℝ} (hs : MeasurableSet s)
    (hs_pos : s ⊆ Ioi (0 : ℝ)) {f : ℝ → ℝ} (hf : IntegrableOn f s) (t c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (f u : ℂ) * oscPhase t c u) s := by
  have hexp : ContinuousOn (oscPhase t c) s := Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul fun u hu ↦
        (Real.continuousAt_log (hs_pos hu).ne').continuousWithinAt))))
  refine hf.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable
    hf.aestronglyMeasurable).mul (hexp.aestronglyMeasurable hs)) ?_
  filter_upwards with u; rw [norm_mul, Complex.norm_real, norm_oscPhase, mul_one]

private lemma norm_integral_ofReal_mul_oscPhase_le {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (t c : ℝ) : ‖∫ u in s, (f u : ℂ) * oscPhase t c u‖ ≤ ∫ u in s, |f u| :=
  (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun hs fun _ _ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_oscPhase, mul_one])

private lemma norm_I_mul_ofReal_mul_oscPhase (x t c u : ℝ) :
    ‖Complex.I * (x : ℂ) * oscPhase t c u‖ = |x| := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_oscPhase, mul_one]

private lemma ibp_oscPhase_Ioc {B : ℝ} (t c : ℝ) {f f' g : ℝ → ℝ} (hB : 0 < B)
    (hf : ∀ u ∈ Ioo (0 : ℝ) B, HasDerivAt f (f' u) u)
    (hg_eq : ∀ u ∈ Ioo (0 : ℝ) B, f u * (t / u - c) = g u)
    (hf' : IntegrableOn f' (Ioc (0 : ℝ) B)) (hg : IntegrableOn g (Ioc (0 : ℝ) B))
    (hf0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) (hfB : Tendsto f (𝓝[<] B) (𝓝 (f B))) :
    ∫ u in Ioc (0 : ℝ) B, (g u : ℂ) * oscPhase t c u =
      Complex.I * (f B : ℂ) * oscPhase t c B -
        Complex.I * ∫ u in Ioc (0 : ℝ) B, (f' u : ℂ) * oscPhase t c u := by
  let W : ℝ → ℂ := fun u ↦ Complex.I * (f u : ℂ) * oscPhase t c u
  let W' : ℝ → ℂ := fun u ↦ Complex.I * ((f' u : ℂ) * oscPhase t c u) + (g u : ℂ) * oscPhase t c u
  have h1 := integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ hu.1) hf' t c
  have h2 := integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ hu.1) hg t c
  have hW_deriv : ∀ u ∈ Ioo (0 : ℝ) B, HasDerivAt W (W' u) u := fun u hu ↦ by
    refine (((hf u hu).ofReal_comp.const_mul Complex.I).mul
      (hasDerivAt_oscPhase hu.1)).congr_deriv ?_
    have hcancel : (f u : ℂ) * (-(c - t / u : ℝ) : ℂ) = (g u : ℂ) := by
      exact_mod_cast (by rw [neg_sub]; exact hg_eq u hu : f u * -(c - t / u) = g u)
    dsimp [W']; rw [← hcancel]
    linear_combination Complex.I_sq * ((f u : ℂ) * ((c - t / u : ℝ) : ℂ) * oscPhase t c u)
  have ht0 : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (by simpa using hf0.abs : Tendsto (fun u : ℝ ↦ |f u|) (𝓝[>] (0 : ℝ)) (𝓝 0)).congr
      fun u ↦ (norm_I_mul_ofReal_mul_oscPhase (f u) t c u).symm
  have htB : Tendsto W (𝓝[<] B) (𝓝 (W B)) :=
    (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hfB)).mul
      ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.mul continuousAt_id).sub
          (continuousAt_const.mul (Real.continuousAt_log hB.ne')))))).tendsto.mono_left
        nhdsWithin_le_nhds)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hB hW_deriv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mpr ((h1.const_mul Complex.I).add h2))
    ht0 htB
  rw [intervalIntegral.integral_of_le hB.le, sub_zero] at hftc; dsimp only [W'] at hftc
  rw [integral_add (h1.const_mul Complex.I) h2, integral_const_mul] at hftc
  exact eq_sub_of_add_eq' hftc

private lemma ibp_oscPhase_Ioi {B : ℝ} (t c : ℝ) {f f' g : ℝ → ℝ} (hB : 0 < B)
    (hf : ∀ u ∈ Ici B, HasDerivAt f (f' u) u) (hg_eq : ∀ u ∈ Ici B, f u * (c - t / u) = g u)
    (hf' : IntegrableOn f' (Ioi B)) (hg : IntegrableOn g (Ioi B)) (hf_top : Tendsto f atTop (𝓝 0)) :
    ∫ u in Ioi B, (g u : ℂ) * oscPhase t c u =
      Complex.I * (f B : ℂ) * oscPhase t c B +
        Complex.I * ∫ u in Ioi B, (f' u : ℂ) * oscPhase t c u := by
  let W : ℝ → ℂ := fun u ↦ -Complex.I * (f u : ℂ) * oscPhase t c u
  let W' : ℝ → ℂ := fun u ↦ -Complex.I * ((f' u : ℂ) * oscPhase t c u) + (g u : ℂ) * oscPhase t c u
  have h1 := integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hB.trans hu) hf' t c
  have h2 := integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hB.trans hu) hg t c
  have hW_deriv : ∀ u ∈ Ici B, HasDerivAt W (W' u) u := fun u hu ↦ by
    refine (((hf u hu).ofReal_comp.const_mul (-Complex.I)).mul
      (hasDerivAt_oscPhase (hB.trans_le hu))).congr_deriv ?_
    have hcancel : (f u : ℂ) * ((c - t / u : ℝ) : ℂ) = (g u : ℂ) := by exact_mod_cast hg_eq u hu
    dsimp [W']; rw [← hcancel]
    linear_combination -Complex.I_sq * ((f u : ℂ) * ((c - t / u : ℝ) : ℂ) * oscPhase t c u)
  have hW_top : Tendsto W atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (by simpa using hf_top.abs : Tendsto (fun u : ℝ ↦ |f u|) atTop (𝓝 0)).congr fun u ↦ by
      dsimp [W]; rw [neg_mul, neg_mul, norm_neg, norm_I_mul_ofReal_mul_oscPhase]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hW_deriv ((h1.const_mul (-Complex.I)).add h2)
    hW_top
  dsimp only [W, W'] at hftc
  rw [integral_add (h1.const_mul (-Complex.I)) h2, integral_const_mul] at hftc
  linear_combination hftc

private lemma integral_Ioc_rpow_eq {B p : ℝ} (hB : 0 < B) (hp : -1 < p) :
    ∫ u in Ioc (0 : ℝ) B, u ^ p = B ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hB.le, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

private lemma abs_ibp_h'_le {σ t c d u : ℝ} (hσ1 : σ < 1) (hd : 0 < d) (hu : 0 ≤ u)
    (hdu : d ≤ t - c * u) :
    |(1 - σ) * u ^ (-σ) / (t - c * u) + c * u ^ (1 - σ) / (t - c * u) ^ 2| ≤
      ((1 - σ) / d) * u ^ (-σ) + (|c| / d ^ 2) * u ^ (1 - σ) := by
  have hdu_pos : 0 < t - c * u := hd.trans_le hdu
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - σ),
      abs_of_nonneg (Real.rpow_nonneg hu _), abs_of_pos hdu_pos]
    simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_left (by positivity) hd hdu
  · rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu _), abs_of_pos (pow_pos hdu_pos 2)]
    simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_left (by positivity)
      (pow_pos hd 2) (pow_le_pow_left₀ hd.le hdu 2)

private lemma ibp_rpow_exp_Ioc (B σ t c : ℝ) (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ht : 0 < t) (hden : ∀ u ∈ Icc (0 : ℝ) B, 0 < t - c * u) :
    let h : ℝ → ℝ := fun u ↦ u ^ (1 - σ) / (t - c * u)
    let h' : ℝ → ℝ := fun u ↦ (1 - σ) * u ^ (-σ) / (t - c * u) + c * u ^ (1 - σ) / (t - c * u) ^ 2
    IntegrableOn h' (Ioc (0 : ℝ) B) ∧
      ∫ u in Ioc (0 : ℝ) B, ((u ^ (-σ) : ℝ) : ℂ) * oscPhase t c u =
        Complex.I * (h B : ℂ) * oscPhase t c B -
          Complex.I * ∫ u in Ioc (0 : ℝ) B, (h' u : ℂ) * oscPhase t c u := by
  intro h h'
  let d : ℝ := min t (t - c * B); have hd_pos : 0 < d := lt_min ht (hden B ⟨hB.le, le_rfl⟩)
  have hden_ge : ∀ u ∈ Icc (0 : ℝ) B, d ≤ t - c * u := fun u hu ↦
    (le_or_gt c 0).elim (fun _ ↦ (min_le_left _ _).trans (by nlinarith [hu.1]))
      (fun _ ↦ (min_le_right _ _).trans (by nlinarith [hu.2]))
  have hint_h' : IntegrableOn h' (Ioc (0 : ℝ) B) := by
    have hden_c : ContinuousOn (fun u : ℝ ↦ t - c * u) (Ioc (0 : ℝ) B) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    have hh'_c : ContinuousOn h' (Ioc (0 : ℝ) B) :=
      ((continuousOn_const.mul (fun u (hu : u ∈ Ioc (0 : ℝ) B) ↦
        (Real.continuousAt_rpow_const u (-σ) (Or.inl hu.1.ne')).continuousWithinAt)).div hden_c
        fun u hu ↦ (hden u ⟨hu.1.le, hu.2⟩).ne').add
      ((continuousOn_const.mul (fun u (hu : u ∈ Ioc (0 : ℝ) B) ↦
        (Real.continuousAt_rpow_const u (1 - σ) (Or.inl hu.1.ne')).continuousWithinAt)).div
        (hden_c.pow 2) fun u hu ↦ pow_ne_zero 2 (hden u ⟨hu.1.le, hu.2⟩).ne')
    refine ((((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
      (by linarith : -1 < -σ)).1).const_mul ((1 - σ) / d)).add
      (((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
        (by linarith : -1 < 1 - σ)).1).const_mul (|c| / d ^ 2))).mono'
      (hh'_c.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]; exact abs_ibp_h'_le hσ1 hd_pos hu.1.le (hden_ge u ⟨hu.1.le, hu.2⟩)
  refine ⟨hint_h', ibp_oscPhase_Ioc t c hB ?_ ?_ hint_h'
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
      (by linarith : -1 < -σ)).1 ?_ ?_⟩
  · intro u hu
    have hd := hasDerivAt_rpow_div_linear_pow (p := 1 - σ) hu.1
      (by linarith [hden u ⟨hu.1.le, hu.2.le⟩] : (-c) * u + t ≠ 0) 1
    rw [show (fun x : ℝ ↦ x ^ (1 - σ) / ((-c) * x + t) ^ 1) = h by
      ext x; dsimp [h]; rw [pow_one]; ring_nf] at hd
    refine hd.congr_deriv ?_; dsimp [h']
    rw [show 1 - σ - 1 = -σ by ring, pow_one, show (-c) * u + t = t - c * u by ring]
    push_cast; ring
  · intro u hu
    have hdu := hden u ⟨hu.1.le, hu.2.le⟩; dsimp [h]
    rw [rpow_one_sub hu.1, show t / u - c = (t - c * u) / u by field_simp [hu.1.ne']]
    field_simp [hdu.ne', (by linarith : t - u * c ≠ 0), hu.1.ne']
  · have hr1 : Tendsto (fun u : ℝ ↦ u ^ (1 - σ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - σ)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.zero_rpow (by linarith : 1 - σ ≠ 0)] at hc
    have hden0 : Tendsto (fun u : ℝ ↦ t - c * u) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have hc : ContinuousAt (fun u : ℝ ↦ t - c * u) 0 :=
        continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hdiv := hr1.div hden0 ht.ne'; rwa [zero_div] at hdiv
  · exact ((Real.continuousAt_rpow_const B (1 - σ) (Or.inl hB.ne')).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (hden B ⟨hB.le, le_rfl⟩).ne').tendsto.mono_left nhdsWithin_le_nhds

private lemma norm_ibp_rem_Ioc_le {B σ t c d : ℝ} (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hd : 0 < d) (hden : ∀ u ∈ Icc (0 : ℝ) B, d ≤ t - c * u)
    (hint : IntegrableOn (fun u : ℝ ↦
      (1 - σ) * u ^ (-σ) / (t - c * u) + c * u ^ (1 - σ) / (t - c * u) ^ 2) (Ioc (0 : ℝ) B)) :
    ‖∫ u in Ioc (0 : ℝ) B, (((1 - σ) * u ^ (-σ) / (t - c * u) +
        c * u ^ (1 - σ) / (t - c * u) ^ 2 : ℝ) : ℂ) * oscPhase t c u‖ ≤
      B ^ (1 - σ) / d + |c| * B ^ (2 - σ) / ((2 - σ) * d ^ 2) := by
  refine (norm_integral_ofReal_mul_oscPhase_le measurableSet_Ioc t c).trans ?_
  have hd1 := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
    (by linarith : -1 < -σ)).1).const_mul ((1 - σ) / d)
  have hd2 := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B)
    (by linarith : -1 < 1 - σ)).1).const_mul (|c| / d ^ 2)
  refine (setIntegral_mono_on hint.abs (hd1.add hd2) measurableSet_Ioc fun u hu ↦
    abs_ibp_h'_le hσ1 hd hu.1.le (hden u ⟨hu.1.le, hu.2⟩)).trans_eq ?_
  dsimp only [Pi.add_apply]; rw [integral_add hd1 hd2, integral_const_mul, integral_const_mul,
    integral_Ioc_rpow_eq hB (by linarith : -1 < -σ),
    integral_Ioc_rpow_eq hB (by linarith : -1 < 1 - σ),
    show -σ + 1 = 1 - σ by ring, show 1 - σ + 1 = 2 - σ by ring]
  field_simp [(by linarith : (1 - σ : ℝ) ≠ 0), (by linarith : (2 - σ : ℝ) ≠ 0), hd.ne']

private lemma norm_ibp_second_Ioc_pos (B σ t c : ℝ) (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ht : 0 < t) (hc : 0 < c) (hdenB : 0 < t - c * B) :
    let h' : ℝ → ℝ := fun u ↦ (1 - σ) * u ^ (-σ) / (t - c * u) + c * u ^ (1 - σ) / (t - c * u) ^ 2
    ‖∫ u in Ioc (0 : ℝ) B, (h' u : ℂ) * oscPhase t c u‖ ≤
      2 * ((1 - σ) * B ^ (1 - σ) / (t - c * B) ^ 2 + c * B ^ (2 - σ) / (t - c * B) ^ 3) := by
  intro h'; have ⟨h1σ, h2σ⟩ : 0 < 1 - σ ∧ 0 < 2 - σ := ⟨by linarith, by linarith⟩
  have hden : ∀ u ∈ Icc (0 : ℝ) B, 0 < t - c * u := fun u hu ↦ by nlinarith [hu.2]
  let q : ℝ → ℝ := fun u ↦
    (1 - σ) * u ^ (1 - σ) / (t - c * u) ^ 2 + c * u ^ (2 - σ) / (t - c * u) ^ 3
  let q' : ℝ → ℝ := fun u ↦
    ((1 - σ) ^ 2 * u ^ (-σ) / (t - c * u) ^ 2 + 2 * c * (1 - σ) * u ^ (1 - σ) / (t - c * u) ^ 3) +
    (c * (2 - σ) * u ^ (1 - σ) / (t - c * u) ^ 3 + 3 * c ^ 2 * u ^ (2 - σ) / (t - c * u) ^ 4)
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) B) := by
    have hd : ContinuousOn (fun u : ℝ ↦ t - c * u) (Icc (0 : ℝ) B) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    exact ((continuousOn_const.mul (Real.continuous_rpow_const h1σ.le).continuousOn).div
      (hd.pow 2) fun u hu ↦ pow_ne_zero 2 (hden u hu).ne').add
      ((continuousOn_const.mul (Real.continuous_rpow_const h2σ.le).continuousOn).div
        (hd.pow 3) fun u hu ↦ pow_ne_zero 3 (hden u hu).ne')
  have hq_deriv : ∀ u ∈ Ioo (0 : ℝ) B, HasDerivAt q (q' u) u := fun u hu ↦ by
    have hdu : (-c) * u + t ≠ 0 := by linarith [hden u ⟨hu.1.le, hu.2.le⟩]
    rw [← show (fun x : ℝ ↦ (1 - σ) * (x ^ (1 - σ) / ((-c) * x + t) ^ 2) +
        c * (x ^ (2 - σ) / ((-c) * x + t) ^ 3)) = q by ext x; dsimp [q]; ring]
    refine (((hasDerivAt_rpow_div_linear_pow (p := 1 - σ) hu.1 hdu 2).const_mul (1 - σ)).add
      ((hasDerivAt_rpow_div_linear_pow (p := 2 - σ) hu.1 hdu 3).const_mul c)).congr_deriv ?_
    dsimp [q']; rw [show 1 - σ - 1 = -σ by ring, show 2 - σ - 1 = 1 - σ by ring,
      show (-c) * u + t = t - c * u by ring]; ring
  have hq'_nn : ∀ u ∈ Ioo (0 : ℝ) B, 0 ≤ q' u := fun u hu ↦ by
    have hdu := hden u ⟨hu.1.le, hu.2.le⟩; have := hu.1.le; dsimp [q']; positivity
  have hint_q' := intervalIntegral.integrableOn_deriv_of_nonneg hq_cont hq_deriv hq'_nn
  have hq_t0 : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hq0 : q 0 = 0 := by dsimp [q]; rw [Real.zero_rpow h1σ.ne', Real.zero_rpow h2σ.ne']; simp
    simpa [hq0] using (hq_cont 0 ⟨le_rfl, hB.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hB) Ioo_subset_Icc_self))
  have hq_tB : Tendsto q (𝓝[<] B) (𝓝 (q B)) := (hq_cont B ⟨hB.le, le_rfl⟩).mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hB) Ioo_subset_Icc_self))
  have hibp := ibp_oscPhase_Ioc t c hB hq_deriv (fun u hu ↦ by
    have hdu := hden u ⟨hu.1.le, hu.2.le⟩; dsimp [q, h']
    rw [rpow_two_sub hu.1, rpow_one_sub hu.1, show t / u - c = (t - c * u) / u by
      field_simp [hu.1.ne']]; field_simp [hdu.ne', hu.1.ne'])
    hint_q' (ibp_rpow_exp_Ioc B σ t c hB hσ0 hσ1 ht hden).1 hq_t0 hq_tB
  have hq'_int : ∫ u in Ioc (0 : ℝ) B, q' u = q B := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hB hq_deriv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mpr hint_q') hq_t0 hq_tB
    rwa [intervalIntegral.integral_of_le hB.le, sub_zero] at hftc
  have hint_norm : ‖∫ u in Ioc (0 : ℝ) B, (q' u : ℂ) * oscPhase t c u‖ ≤ q B := by
    refine (norm_integral_ofReal_mul_oscPhase_le measurableSet_Ioc t c).trans ?_
    rw [← hq'_int, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ abs_of_nonneg (hq'_nn u hu)).le
  rw [hibp]; refine (norm_sub_le _ _).trans ?_
  rw [norm_I_mul_ofReal_mul_oscPhase, abs_of_nonneg (by dsimp [q]; positivity),
    norm_mul, Complex.norm_I, one_mul]; dsimp only [q] at hint_norm ⊢; linarith

private lemma ibp_rpow_exp_Ioi (B σ t c : ℝ) (hB : 0 < B) (hσ0 : 0 < σ) (ht : 0 < t)
    (hc_case : (0 < c ∧ t < c * B) ∨ c < 0) :
    let p : ℝ → ℝ := fun u ↦ u ^ (-σ) / (c * u - t)
    let p' : ℝ → ℝ := fun u ↦ -σ * u ^ (-σ - 1) / (c * u - t) - c * u ^ (-σ) / (c * u - t) ^ 2
    IntegrableOn p' (Ioi B) ∧
      ∫ u in Ioi B, ((u ^ (-σ - 1) : ℝ) : ℂ) * oscPhase t c u =
        Complex.I * (p B : ℂ) * oscPhase t c B +
          Complex.I * ∫ u in Ioi B, (p' u : ℂ) * oscPhase t c u ∧
      ‖∫ u in Ioi B, (p' u : ℂ) * oscPhase t c u‖ ≤ |p B| := by
  intro p p'
  obtain ⟨κ, hκ_pos, hκ_lb⟩ : ∃ κ > 0, ∀ u ∈ Ici B, κ * u ≤ |c * u - t| := by
    rcases hc_case with ⟨hc, hcb⟩ | hc
    · exact ⟨(c * B - t) / B, by positivity, fun u (hu : B ≤ u) ↦ by
        rw [abs_of_pos (by nlinarith), div_mul_eq_mul_div, div_le_iff₀ hB]; nlinarith⟩
    · exact ⟨-c, by linarith, fun u (hu : B ≤ u) ↦ by
        rw [abs_of_neg (by nlinarith [hB.trans_le hu])]; linarith⟩
  have hden_ne : ∀ u ∈ Ici B, c * u - t ≠ 0 := fun u hu h0 ↦ by
    have h1 := hκ_lb u hu; rw [h0, abs_zero] at h1; linarith [mul_pos hκ_pos (hB.trans_le hu)]
  have hp_deriv : ∀ u ∈ Ici B, HasDerivAt p (p' u) u := fun u (hu : B ≤ u) ↦ by
    have h := hasDerivAt_rpow_div_linear_pow (p := -σ) (hB.trans_le hu)
      (by simpa [sub_eq_add_neg] using hden_ne u hu) 1
    rw [show (fun x : ℝ ↦ x ^ (-σ) / (c * x + (-t)) ^ 1) = p by
      ext x; dsimp [p]; rw [pow_one, ← sub_eq_add_neg]] at h
    refine h.congr_deriv ?_; dsimp [p']; rw [pow_one, ← sub_eq_add_neg]; push_cast; ring
  have hp_tend : Tendsto p atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun u : ℝ ↦ (1 / κ) / u) (Filter.Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (max B 1)] with u hu
    have hu1 : (1 : ℝ) ≤ u := (le_max_right _ _).trans hu; have hu_pos := zero_lt_one.trans_le hu1
    rw [Real.norm_eq_abs]; dsimp [p]; rw [abs_div, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    exact (div_le_div₀ zero_le_one
      ((Real.rpow_le_rpow_of_exponent_le hu1 (by linarith : -σ ≤ 0)).trans_eq (Real.rpow_zero u))
      (mul_pos hκ_pos hu_pos) (hκ_lb u ((le_max_left _ _).trans hu))).trans_eq (by ring)
  have hsign : IntegrableOn p' (Ioi B) ∧ ∫ u in Ioi B, |p' u| = |p B| := by
    rcases hc_case with ⟨hc, hcb⟩ | hc
    · have hnp : ∀ u ∈ Ioi B, p' u ≤ 0 := fun u (hu : B < u) ↦ by
        have hu_pos := hB.trans hu; have hdu : 0 < c * u - t := by nlinarith
        dsimp [p']; rw [neg_mul, neg_div]
        linarith [show 0 ≤ σ * u ^ (-σ - 1) / (c * u - t) by positivity,
          show 0 ≤ c * u ^ (-σ) / (c * u - t) ^ 2 by positivity]
      refine ⟨integrableOn_Ioi_deriv_of_nonpos' hp_deriv hnp hp_tend, ?_⟩
      have heq : ∫ u in Ioi B, |p' u| = -(∫ u in Ioi B, p' u) := by
        rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
          abs_of_nonpos (hnp u hu)
      have _hB_pos : 0 < c * B - t := by linarith
      rw [heq, integral_Ioi_of_hasDerivAt_of_nonpos' hp_deriv hnp hp_tend, zero_sub, neg_neg,
        abs_of_nonneg (by dsimp [p]; positivity)]
    · have hnn : ∀ u ∈ Ioi B, 0 ≤ p' u := fun u (hu : B < u) ↦ by
        have hu_pos := hB.trans hu; have hdu : c * u - t < 0 := by nlinarith
        dsimp [p']
        linarith [div_nonneg_of_nonpos (by linarith [show 0 ≤ σ * u ^ (-σ - 1) by positivity] :
            -σ * u ^ (-σ - 1) ≤ 0) hdu.le, div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hu_pos.le (-σ)))
          (sq_nonneg (c * u - t))]
      refine ⟨integrableOn_Ioi_deriv_of_nonneg' hp_deriv hnn hp_tend, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ abs_of_nonneg (hnn u hu),
        integral_Ioi_of_hasDerivAt_of_nonneg' hp_deriv hnn hp_tend, zero_sub, abs_of_nonpos]
      dsimp [p]; exact div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hB.le _) (by nlinarith)
  have hibp := ibp_oscPhase_Ioi t c hB hp_deriv (fun u (hu : B ≤ u) ↦ by
    have hu_pos := hB.trans_le hu; dsimp [p]
    rw [← rpow_neg_sub_one hu_pos, show c - t / u = (c * u - t) / u by field_simp [hu_pos.ne']]
    field_simp [hden_ne u hu, hu_pos.ne'])
    hsign.1 (integrableOn_Ioi_rpow_of_lt (by linarith : -σ - 1 < -1) hB) hp_tend
  exact ⟨hsign.1, hibp,
    (norm_integral_ofReal_mul_oscPhase_le measurableSet_Ioi t c).trans hsign.2.le⟩

private lemma norm_ibp_second_Ioi_pos (B σ t c : ℝ) (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ht : 0 < t) (hc : 0 < c) (hcb : t < c * B) :
    let p' : ℝ → ℝ := fun u ↦ -σ * u ^ (-σ - 1) / (c * u - t) - c * u ^ (-σ) / (c * u - t) ^ 2
    ‖∫ u in Ioi B, (p' u : ℂ) * oscPhase t c u‖ ≤
      2 * (σ * B ^ (-σ) / (c * B - t) ^ 2 + c * B ^ (1 - σ) / (c * B - t) ^ 3) := by
  intro p'; have _h1σ : 0 < 1 - σ := by linarith
  let κ : ℝ := (c * B - t) / B; have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hκ_lb : ∀ u ∈ Ici B, κ * u ≤ c * u - t := fun u (hu : B ≤ u) ↦ by
    dsimp [κ]; rw [div_mul_eq_mul_div, div_le_iff₀ hB]; nlinarith
  have hden_pos : ∀ u ∈ Ici B, 0 < c * u - t := fun u hu ↦
    (mul_pos hκ_pos (hB.trans_le hu)).trans_le (hκ_lb u hu)
  let q : ℝ → ℝ := fun u ↦ -(σ * u ^ (-σ) / (c * u - t) ^ 2 + c * u ^ (1 - σ) / (c * u - t) ^ 3)
  let q' : ℝ → ℝ := fun u ↦
    (σ ^ 2 * u ^ (-σ - 1) / (c * u - t) ^ 2 + 2 * c * σ * u ^ (-σ) / (c * u - t) ^ 3) +
      c * u ^ (-σ) * ((2 + σ) * c * u + (1 - σ) * t) / (c * u - t) ^ 4
  have hq_deriv : ∀ u ∈ Ici B, HasDerivAt q (q' u) u := fun u (hu : B ≤ u) ↦ by
    have hu_pos := hB.trans_le hu; have hdu := hden_pos u hu
    have hd : c * u + (-t) ≠ 0 := by linarith
    rw [← show (fun x : ℝ ↦ -(σ * (x ^ (-σ) / (c * x + (-t)) ^ 2) +
        c * (x ^ (1 - σ) / (c * x + (-t)) ^ 3))) = q by ext x; dsimp [q]; ring]
    refine (((hasDerivAt_rpow_div_linear_pow (p := -σ) hu_pos hd 2).const_mul σ).add
      ((hasDerivAt_rpow_div_linear_pow (p := 1 - σ) hu_pos hd 3).const_mul c)).neg.congr_deriv ?_
    dsimp [q']; rw [show 1 - σ - 1 = -σ by ring, ← sub_eq_add_neg, rpow_one_sub hu_pos]
    field_simp [hdu.ne']; ring
  have hq'_nn : ∀ u ∈ Ioi B, 0 ≤ q' u := fun u (hu : B < u) ↦ by
    have hu_pos := hB.trans hu; have hdu := hden_pos u hu.le; dsimp [q']; positivity
  have hq_tend : Tendsto q atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun u : ℝ ↦ (σ / κ ^ 2 + c / κ ^ 3) / u ^ 2)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    filter_upwards [eventually_ge_atTop (max B 1)] with u hu
    have huB : B ≤ u := (le_max_left _ _).trans hu
    have hu1 : (1 : ℝ) ≤ u := (le_max_right _ _).trans hu; have hu_pos := zero_lt_one.trans_le hu1
    have hku := hκ_lb u huB; have hku_pos := mul_pos hκ_pos hu_pos; have hdu := hden_pos u huB
    rw [Real.norm_eq_abs]; dsimp [q]; rw [abs_neg, abs_of_nonneg (by positivity), add_div]
    have h1 : σ * u ^ (-σ) / (c * u - t) ^ 2 ≤ (σ / κ ^ 2) / u ^ 2 :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((rpow_le_rpow_of_exponent_le hu1 (by linarith : -σ ≤ 0)).trans_eq (rpow_zero u)) hσ0.le)
        (pow_pos hku_pos 2) (pow_le_pow_left₀ hku_pos.le hku 2)).trans_eq
        (by field_simp [hκ_pos.ne', hu_pos.ne'])
    have h2 : c * u ^ (1 - σ) / (c * u - t) ^ 3 ≤ (c / κ ^ 3) / u ^ 2 :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((rpow_le_rpow_of_exponent_le hu1 (by linarith : 1 - σ ≤ 1)).trans_eq (rpow_one u)) hc.le)
        (pow_pos hku_pos 3) (pow_le_pow_left₀ hku_pos.le hku 3)).trans_eq
        (by field_simp [hκ_pos.ne', hu_pos.ne'])
    linarith
  have hibp := ibp_oscPhase_Ioi t c hB hq_deriv (fun u (hu : B ≤ u) ↦ by
    have hu_pos := hB.trans_le hu; have hdu := hden_pos u hu; dsimp [q, p']
    rw [rpow_one_sub hu_pos, ← rpow_neg_sub_one hu_pos,
      show c - t / u = (c * u - t) / u by field_simp [hu_pos.ne']]
    field_simp [hdu.ne', hu_pos.ne']; ring)
    (integrableOn_Ioi_deriv_of_nonneg' hq_deriv hq'_nn hq_tend)
    (ibp_rpow_exp_Ioi B σ t c hB hσ0 ht (Or.inl ⟨hc, hcb⟩)).1 hq_tend
  have hqB_np : q B ≤ 0 := by
    have _hB_pos : 0 < c * B - t := by linarith
    dsimp [q]; exact neg_nonpos.mpr (by positivity)
  have hint_norm : ‖∫ u in Ioi B, (q' u : ℂ) * oscPhase t c u‖ ≤ -q B :=
    (norm_integral_ofReal_mul_oscPhase_le measurableSet_Ioi t c).trans (by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ abs_of_nonneg (hq'_nn u hu),
        integral_Ioi_of_hasDerivAt_of_nonneg' hq_deriv hq'_nn hq_tend, zero_sub])
  rw [hibp]; refine (norm_add_le _ _).trans ?_
  rw [norm_I_mul_ofReal_mul_oscPhase, abs_of_nonpos hqB_np, norm_mul, Complex.norm_I, one_mul]
  dsimp only [q] at hint_norm ⊢; linarith

/-! ### 5. Strip Parameter Estimates, Near-Resonant, Non-Resonant, and Boundary-Sum Bounds -/

private lemma strip_param_bounds {s : ℂ} {N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ 3 / 4) (him : 5000 ≤ s.im)
    (hN : |(N : ℝ) - Real.sqrt (s.im / (2 * Real.pi))| ≤ 2) :
    23 ≤ N ∧ |(N : ℝ) - s.im / (2 * Real.pi * (N : ℝ))| ≤ 5 ∧
      (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im ∧ s.im ≤ (5 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ∧
      ‖s‖ ≤ 20 * (N : ℝ) ^ 2 ∧ (N : ℝ) ^ (-s.re) ≤ 10 * s.im ^ (-s.re / 2) := by
  let x : ℝ := Real.sqrt (s.im / (2 * Real.pi))
  have hx_sq : x ^ 2 = s.im / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hx_ge : 25 ≤ x := by
    rw [show (25 : ℝ) = Real.sqrt (25 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have hNx := abs_le.mp hN
  have ⟨hN_r, hN_pos⟩ : (23 : ℝ) ≤ N ∧ (0 : ℝ) < N := ⟨by linarith, by linarith⟩
  let α : ℝ := s.im / (2 * Real.pi * N)
  have hδ : |(N : ℝ) - α| ≤ 5 := by
    rw [show (N : ℝ) - α = ((N : ℝ) - x) * ((N : ℝ) + x) / N by
        dsimp [α]; rw [← div_div, ← hx_sq]; field_simp [hN_pos.ne']; ring,
      abs_div, abs_mul, abs_of_pos hN_pos, abs_of_pos (by linarith : 0 < (N : ℝ) + x),
      div_le_iff₀ hN_pos]
    exact (mul_le_mul hN (by linarith : (N : ℝ) + x ≤ (5 / 2 : ℝ) * N)
      (by linarith) (by norm_num)).trans_eq (by ring)
  have hδα := abs_le.mp hδ
  have him_eq : s.im = 2 * Real.pi * N * α := by dsimp [α]; field_simp [Real.pi_ne_zero, hN_pos.ne']
  have ⟨him_lo, him_hi⟩ : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im ∧
      s.im ≤ (5 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 :=
    ⟨by rw [him_eq]; nlinarith [Real.pi_pos], by rw [him_eq]; nlinarith [Real.pi_pos]⟩
  have hs_norm : ‖s‖ ≤ 20 * (N : ℝ) ^ 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h1; nlinarith [Real.pi_lt_four]
  have hrpow : (N : ℝ) ^ (-s.re) ≤ 10 * s.im ^ (-s.re / 2) := by
    rw [show (N : ℝ) ^ (-s.re) = ((N : ℝ) ^ 2) ^ (-s.re / 2) by
      rw [← Real.rpow_two, ← Real.rpow_mul hN_pos.le]; congr 1; ring]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by
        linarith [show s.im ≤ 10 * (N : ℝ) ^ 2 by nlinarith [Real.pi_lt_four]]) (by linarith) :
      ((N : ℝ) ^ 2) ^ (-s.re / 2) ≤ (s.im / 10) ^ (-s.re / 2)).trans ?_
    rw [Real.div_rpow (by linarith : 0 ≤ s.im) (by norm_num),
      show (10 : ℝ) ^ (-s.re / 2) = ((10 : ℝ) ^ (s.re / 2))⁻¹ by
        rw [show -s.re / 2 = -(s.re / 2) by ring, Real.rpow_neg (by norm_num)],
      div_inv_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
      (by linarith : s.re / 2 ≤ 1)).trans_eq (Real.rpow_one 10)) (Real.rpow_nonneg (by linarith) _)
  exact ⟨by exact_mod_cast hN_r, hδ, him_lo, him_hi, hs_norm, hrpow⟩

private lemma oscPhase_nat_mul_two_pi (m N : ℕ) (t : ℝ) :
    oscPhase t (2 * Real.pi * (m : ℝ)) N = oscPhase t 0 N ∧
      oscPhase t (-(2 * Real.pi * (m : ℝ))) N = oscPhase t 0 N := by
  have hint : ∀ k : ℤ,
      Complex.exp (Complex.I * (((k : ℝ) * (2 * Real.pi) - t * Real.log N : ℝ) : ℂ)) =
        oscPhase t 0 N := fun k ↦ by
    dsimp [oscPhase]
    rw [show Complex.I * (((k : ℝ) * (2 * Real.pi) - t * Real.log N : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) +
          Complex.I * ((0 * (N : ℝ) - t * Real.log N : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  exact ⟨by convert hint ((m * N : ℕ) : ℤ) using 3; push_cast; ring,
    by convert hint (-((m * N : ℕ) : ℤ)) using 3; push_cast; ring⟩

private lemma two_mul_integral_cos_eq_add {s : ℂ} (hs1 : s.re < 1) {a b : ℝ}
    (ha : 0 ≤ a) (c : ℝ) :
    2 * ∫ u in Ioc a b, (u : ℂ) ^ (-s) * (Real.cos (c * u) : ℂ) =
      (∫ u in Ioc a b, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u) +
        ∫ u in Ioc a b, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im (-c) u := by
  have hr : IntegrableOn (fun u : ℝ ↦ u ^ (-s.re)) (Ioc a b) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b)
      (by linarith : -1 < -s.re)).1).mono_set fun _ hu ↦ ⟨ha.trans_lt hu.1, hu.2⟩
  rw [← integral_const_mul, ← integral_add
    (integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ ha.trans_lt hu.1) hr s.im c)
    (integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ ha.trans_lt hu.1) hr s.im (-c))]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
    two_mul_cpow_neg_mul_cos (ha.trans_lt hu.1) s c

private lemma integral_sin_Ioi_eq_sub {s : ℂ} (hs0 : 0 < s.re) {B : ℝ} (hB : 0 < B) (c : ℝ) :
    ∫ u in Ioi B, (u : ℂ) ^ (-s - 1) * (Real.sin (c * u) : ℂ) =
      (1 / (2 * Complex.I)) *
        ((∫ u in Ioi B, ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u) -
          ∫ u in Ioi B, ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im (-c) u) := by
  have hr := integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hB
  rw [← integral_sub
    (integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hB.trans hu) hr s.im c)
    (integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hB.trans hu) hr s.im (-c)),
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
    cpow_neg_sub_one_mul_sin (hB.trans hu) s c

private lemma norm_near_lower_term_le {s : ℂ} {m N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ 3 / 4) (hN23 : 23 ≤ N)
    (him_lo : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im) (hm : m ≤ N) :
    ‖2 * ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s) * (Real.cos (2 * Real.pi * (m : ℝ) * u) : ℂ)‖ ≤
      102 * (N : ℝ) ^ (-s.re) := by
  have ⟨hN_r, hN_pos, hm_r, ht_pos⟩ :
      (23 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (m : ℝ) ≤ N ∧ 0 < s.im :=
    ⟨by exact_mod_cast hN23, Nat.cast_pos.mpr (by omega), Nat.cast_le.mpr hm,
      lt_of_lt_of_le (by positivity) him_lo⟩
  have hpiece : ∀ c : ℝ, |c| ≤ 2 * Real.pi * N →
      ‖∫ u in Ioc (0 : ℝ) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤
        51 * (N : ℝ) ^ (-s.re) := fun c hc ↦ by
    have hsplit : ∫ u in Ioc (0 : ℝ) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u =
        (∫ u in Ioc (0 : ℝ) ((N : ℝ) / 2), ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u) +
        ∫ u in Ioc ((N : ℝ) / 2) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u := by
      have hint := integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ hu.1)
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (N : ℝ))
          (by linarith : -1 < -s.re)).1 s.im c
      have hu := Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ (N : ℝ) / 2)
        (by linarith : (N : ℝ) / 2 ≤ N)
      rw [← setIntegral_union (s := Ioc (0 : ℝ) ((N : ℝ) / 2)) (t := Ioc ((N : ℝ) / 2) N)
        (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1)
        measurableSet_Ioc (hint.mono_set (hu ▸ subset_union_left))
        (hint.mono_set (hu ▸ subset_union_right)), hu]
    have hden_lb : ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) / 2), (N : ℝ) ^ 2 ≤ s.im - c * u := fun u hu ↦ by
      have hcu : c * u ≤ 2 * Real.pi * N * ((N : ℝ) / 2) := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg hu.1]; exact mul_le_mul hc hu.2 hu.1 (by positivity))
      nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos]
    have hlow : ‖∫ u in Ioc (0 : ℝ) ((N : ℝ) / 2),
          ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤ 3 * (N : ℝ) ^ (-s.re) := by
      obtain ⟨hint_h', hibp⟩ := ibp_rpow_exp_Ioc ((N : ℝ) / 2) s.re s.im c (by positivity)
        (by linarith) (by linarith) ht_pos fun u hu ↦
          (by positivity : (0 : ℝ) < (N : ℝ) ^ 2).trans_le (hden_lb u hu)
      rw [hibp]; refine (norm_sub_le _ _).trans ?_
      rw [norm_I_mul_ofReal_mul_oscPhase, norm_mul, Complex.norm_I, one_mul]
      have ht1 : ((N : ℝ) / 2) ^ (1 - s.re) / (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (-s.re) :=
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (by linarith : (N : ℝ) / 2 ≤ N) (by linarith)) (by positivity)).trans (by
            rw [rpow_one_sub hN_pos, show (N : ℝ) * (N : ℝ) ^ (-s.re) / (N : ℝ) ^ 2 =
              (1 / N) * (N : ℝ) ^ (-s.re) by field_simp [hN_pos.ne']]
            exact mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _)
              ((div_le_one hN_pos).mpr (by linarith)))
      have hbd1 : |((N : ℝ) / 2) ^ (1 - s.re) / (s.im - c * ((N : ℝ) / 2))| ≤
          (N : ℝ) ^ (-s.re) := by
        rw [abs_of_nonneg (div_nonneg (by positivity)
          (by linarith [hden_lb ((N : ℝ) / 2) ⟨by positivity, le_rfl⟩, sq_pos_of_pos hN_pos]))]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (hden_lb _ ⟨by positivity, le_rfl⟩)).trans ht1
      have hbd2 := norm_ibp_rem_Ioc_le (by positivity : (0 : ℝ) < (N : ℝ) / 2)
        (by linarith : 0 < s.re) (by linarith) (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)
        hden_lb hint_h'
      have ht2 : |c| * ((N : ℝ) / 2) ^ (2 - s.re) / ((2 - s.re) * ((N : ℝ) ^ 2) ^ 2) ≤
          (N : ℝ) ^ (-s.re) := by
        have h2pow := Real.rpow_le_rpow (by positivity) (by linarith : (N : ℝ) / 2 ≤ N)
          (by linarith : 0 ≤ 2 - s.re)
        have ⟨hc8, h2s⟩ : |c| ≤ 8 * N ∧ (1 : ℝ) ≤ 2 - s.re :=
          ⟨hc.trans (by nlinarith [Real.pi_lt_four]), by linarith⟩
        refine (by gcongr : _ ≤ (8 * N) * (N : ℝ) ^ (2 - s.re) / (1 * ((N : ℝ) ^ 2) ^ 2)).trans ?_
        rw [rpow_two_sub hN_pos, show 8 * N * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-s.re)) /
          (1 * ((N : ℝ) ^ 2) ^ 2) = (8 / N) * (N : ℝ) ^ (-s.re) by field_simp [hN_pos.ne']]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _)
          ((div_le_one hN_pos).mpr (by linarith))
      linarith
    have hhi : ‖∫ u in Ioc ((N : ℝ) / 2) N,
          ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤ 48 * (N : ℝ) ^ (-s.re) := by
      rw [← intervalIntegral.integral_of_le (by linarith : (N : ℝ) / 2 ≤ N)]
      have hbd := norm_integral_rpow_exp_Icc_le ((N : ℝ) / 2) N s.re s.im c 1 (by positivity)
        (by linarith) (by linarith) ht_pos zero_lt_one
        ((le_div_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos]))
      rw [Real.sqrt_one, div_one] at hbd
      have h2pow : ((N : ℝ) / 2) ^ (-s.re) ≤ 2 * (N : ℝ) ^ (-s.re) := by
        rw [Real.div_rpow hN_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith : s.re ≤ 1)).trans_eq (Real.rpow_one 2))
          (Real.rpow_nonneg hN_pos.le _)
      linarith
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
  rw [two_mul_integral_cos_eq_add (by linarith) le_rfl]
  exact (norm_add_le _ _).trans (by
    linarith [hpiece (2 * Real.pi * m)
        (by rw [abs_of_nonneg (by positivity)]; nlinarith [Real.pi_pos]),
      hpiece (-(2 * Real.pi * m))
        (by rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith [Real.pi_pos])])

private lemma norm_near_upper_term_le {s : ℂ} {m N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hN23 : 23 ≤ N)
    (him_lo : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im)
    (him_hi : s.im ≤ (5 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2)
    (hs_norm : ‖s‖ ≤ 20 * (N : ℝ) ^ 2) (hm : N + 1 ≤ m) :
    ‖(s / (Real.pi * (m : ℂ))) * ∫ u in Ioi (N : ℝ),
        (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)‖ ≤
      400 * (N : ℝ) ^ (-s.re) := by
  have ⟨hN_r, hN_pos, hm_ge, hm_pos, ht_pos⟩ :
      (23 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (N : ℝ) ≤ m ∧ (0 : ℝ) < m ∧ 0 < s.im :=
    ⟨by exact_mod_cast hN23, Nat.cast_pos.mpr (by omega), by exact_mod_cast (by omega : N ≤ m),
      Nat.cast_pos.mpr (by omega), lt_of_lt_of_le (by positivity) him_lo⟩
  have hpiece : ∀ c : ℝ, ((0 < c ∧ 2 * Real.pi * N ≤ c) ∨ c ≤ -(2 * Real.pi * N)) →
      ‖∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤
        50 * (N : ℝ) ^ (-s.re - 1) := fun c hc ↦ by
    have hsplit : ∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u =
        (∫ u in Ioc (N : ℝ) (2 * N), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u) +
        ∫ u in Ioi (2 * (N : ℝ)), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u := by
      have hint := integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hN_pos.trans hu)
        (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hN_pos) s.im c
      have hu := Ioc_union_Ioi_eq_Ioi (by linarith : (N : ℝ) ≤ 2 * N)
      rw [← setIntegral_union (s := Ioc (N : ℝ) (2 * N)) (t := Ioi (2 * (N : ℝ)))
        (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2) measurableSet_Ioi
        (hint.mono_set (hu ▸ subset_union_left)) (hint.mono_set (hu ▸ subset_union_right)), hu]
    have hfin : ‖∫ u in Ioc (N : ℝ) (2 * N),
          ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤ 48 * (N : ℝ) ^ (-s.re - 1) := by
      rw [← intervalIntegral.integral_of_le (by linarith : (N : ℝ) ≤ 2 * N)]
      have hbd := norm_integral_rpow_exp_Icc_le N (2 * N) (s.re + 1) s.im c (1 / 4) hN_pos
        (by linarith) (by linarith) ht_pos (by norm_num)
        ((le_div_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos]))
      rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        show -(s.re + 1) = -s.re - 1 by ring] at hbd; linarith
    have hinf : ‖∫ u in Ioi (2 * (N : ℝ)),
          ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤ 2 * (N : ℝ) ^ (-s.re - 1) := by
      obtain ⟨_, hibp, hrem⟩ := ibp_rpow_exp_Ioi (2 * N) s.re s.im c (by positivity)
        (by linarith) ht_pos (hc.elim
          (fun ⟨hc0, _⟩ ↦ Or.inl ⟨hc0, by nlinarith [Real.pi_pos, sq_pos_of_pos hN_pos]⟩)
          (fun _ ↦ Or.inr (by nlinarith [Real.pi_pos])))
      have hden : (N : ℝ) ^ 2 ≤ |c * (2 * N) - s.im| := hc.elim (fun ⟨_, _⟩ ↦ by
          rw [abs_of_pos (by nlinarith [Real.pi_pos, sq_pos_of_pos hN_pos])]
          nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos]) (fun _ ↦ by
          rw [abs_of_neg (by nlinarith [Real.pi_pos, sq_pos_of_pos hN_pos])]
          nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos])
      have hpB : |(2 * (N : ℝ)) ^ (-s.re) / (c * (2 * N) - s.im)| ≤ (N : ℝ) ^ (-s.re - 1) := by
        rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        refine (div_le_div₀ (by positivity)
          (Real.rpow_le_rpow_of_nonpos hN_pos (by linarith) (by linarith))
          (by positivity) hden).trans ?_
        rw [show (N : ℝ) ^ (-s.re) / (N : ℝ) ^ 2 = (1 / N) * (N : ℝ) ^ (-s.re - 1) by
          rw [← rpow_neg_sub_one hN_pos]; field_simp [hN_pos.ne']]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _)
          ((div_le_one hN_pos).mpr (by linarith))
      rw [hibp]; refine (norm_add_le _ _).trans ?_
      rw [norm_I_mul_ofReal_mul_oscPhase, norm_mul, Complex.norm_I, one_mul]; linarith
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
  rw [integral_sin_Ioi_eq_sub (by linarith) hN_pos, ← mul_assoc, norm_mul]
  have hpre : ‖(s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I))‖ ≤ 4 * N := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_natCast, norm_div, norm_one, norm_mul,
      Complex.norm_two, Complex.norm_I, mul_one, mul_one_div, div_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos, show (N : ℝ) ^ 2 ≤ N * m by nlinarith]
  have hdiff : ‖(∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) *
      oscPhase s.im (2 * Real.pi * m) u) - ∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) *
      oscPhase s.im (-(2 * Real.pi * m)) u‖ ≤ 100 * (N : ℝ) ^ (-s.re - 1) := (norm_sub_le _ _).trans
    (by linarith [hpiece (2 * Real.pi * m) (Or.inl ⟨by positivity, by nlinarith [Real.pi_pos]⟩),
      hpiece (-(2 * Real.pi * m)) (Or.inr (by nlinarith [Real.pi_pos]))])
  exact (mul_le_mul hpre hdiff (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← rpow_neg_sub_one hN_pos]; field_simp [hN_pos.ne']; ring)

private lemma norm_nonres_lower_sub_boundary_le {s : ℂ} {m N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ 3 / 4) (hN23 : 23 ≤ N)
    (hδ : |(N : ℝ) - s.im / (2 * Real.pi * (N : ℝ))| ≤ 5)
    (him_lo : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im)
    (hm1 : 1 ≤ m) (hmN : m ≤ N - 7) :
    let α : ℝ := s.im / (2 * Real.pi * (N : ℝ))
    ‖-(2 * ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s) * (Real.cos (2 * Real.pi * (m : ℝ) * u) : ℂ)) -
        Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ)‖ ≤
      (2 / (N : ℝ) + 18 / ((N - m : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
  intro α
  have ⟨hN_r, hN_pos, hm_pos, ht_pos⟩ : (23 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (0 : ℝ) < m ∧ 0 < s.im :=
    ⟨by exact_mod_cast hN23, Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr hm1,
      lt_of_lt_of_le (by positivity) him_lo⟩
  have ⟨hm_le, hNm_ge, hNm_eq⟩ :
      (m : ℝ) ≤ N ∧ (7 : ℝ) ≤ ((N - m : ℕ) : ℝ) ∧ ((N - m : ℕ) : ℝ) = (N : ℝ) - m :=
    ⟨by exact_mod_cast (by omega : m ≤ N), by exact_mod_cast (by omega : 7 ≤ N - m),
      Nat.cast_sub (by omega)⟩
  have hα_sub : (2 / 7 : ℝ) * ((N - m : ℕ) : ℝ) ≤ α - m := by linarith [(abs_le.mp hδ).2]
  have ht_eq : s.im = 2 * Real.pi * N * α := by dsimp [α]; field_simp [Real.pi_ne_zero, hN_pos.ne']
  let c : ℝ := 2 * Real.pi * m; have hc_pos : 0 < c := by dsimp [c]; positivity
  have hden_pos_N : (N : ℝ) * ((N - m : ℕ) : ℝ) ≤ s.im - c * N := by
    have h1 : (N : ℝ) * ((N - m : ℕ) : ℝ) ≤
        2 * Real.pi * N * ((2 / 7 : ℝ) * ((N - m : ℕ) : ℝ)) := by
      nlinarith [Real.pi_gt_three, mul_pos hN_pos (by linarith : 0 < ((N - m : ℕ) : ℝ))]
    exact h1.trans ((mul_le_mul_of_nonneg_left hα_sub (by positivity)).trans_eq
      (by dsimp [c]; rw [ht_eq]; ring))
  have hden_p : ∀ u ∈ Icc (0 : ℝ) N, 0 < s.im - c * u := fun u hu ↦ by
    linarith [mul_le_mul_of_nonneg_left hu.2 hc_pos.le,
      show (0 : ℝ) < N * ((N - m : ℕ) : ℝ) by positivity]
  have hden_m : ∀ u ∈ Icc (0 : ℝ) N, s.im ≤ s.im - (-c) * u := fun u hu ↦ by
    linarith [mul_nonneg hc_pos.le hu.1]
  obtain ⟨hint_m, hibp_m⟩ := ibp_rpow_exp_Ioc N s.re s.im (-c) hN_pos (by linarith) (by linarith)
    ht_pos fun u hu ↦ ht_pos.trans_le (hden_m u hu)
  obtain ⟨_, hibp_p⟩ := ibp_rpow_exp_Ioc N s.re s.im c hN_pos (by linarith) (by linarith)
    ht_pos hden_p
  set Bp : ℂ := Complex.I * (((N : ℝ) ^ (1 - s.re) / (s.im - c * N) : ℝ) : ℂ) * oscPhase s.im c N
  set Bm : ℂ := Complex.I * (((N : ℝ) ^ (1 - s.re) / (s.im - (-c) * N) : ℝ) : ℂ) *
    oscPhase s.im (-c) N
  set Rp : ℂ := ∫ u in Ioc (0 : ℝ) N, (((1 - s.re) * u ^ (-s.re) / (s.im - c * u) +
      c * u ^ (1 - s.re) / (s.im - c * u) ^ 2 : ℝ) : ℂ) * oscPhase s.im c u
  set Rm : ℂ := ∫ u in Ioc (0 : ℝ) N, (((1 - s.re) * u ^ (-s.re) / (s.im - (-c) * u) +
      (-c) * u ^ (1 - s.re) / (s.im - (-c) * u) ^ 2 : ℝ) : ℂ) * oscPhase s.im (-c) u
  have hbd_eq : -(Bp + Bm) =
      Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) := by
    obtain ⟨hep, hem⟩ := oscPhase_nat_mul_two_pi m N s.im
    dsimp only [Bp, Bm]
    rw [show oscPhase s.im c N = oscPhase s.im 0 N from hep,
      show oscPhase s.im (-c) N = oscPhase s.im 0 N from hem,
      ← Complex.ofReal_natCast N, cpow_neg_eq_rpow_mul_exp hN_pos s]
    have hreal : -((N : ℝ) ^ (1 - s.re) / (s.im - c * N) +
        (N : ℝ) ^ (1 - s.re) / (s.im - (-c) * N)) =
        (N : ℝ) ^ (-s.re) * (α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2))) := by
      have hd3 : (m : ℝ) ^ 2 - α ^ 2 ≠ 0 := by
        rw [sq_sub_sq]; exact mul_ne_zero (by linarith) (by linarith)
      dsimp only [c]; rw [ht_eq, rpow_one_sub hN_pos,
        show 2 * Real.pi * N * α - 2 * Real.pi * m * N = 2 * Real.pi * N * (α - m) by ring,
        show 2 * Real.pi * N * α - -(2 * Real.pi * m) * N = 2 * Real.pi * N * (α + m) by ring]
      field_simp [(by linarith : α - m ≠ 0), (by linarith : α + m ≠ 0),
        hd3, Real.pi_ne_zero, hN_pos.ne']; ring
    have hc_eq := congrArg Complex.ofReal hreal
    simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul] at hc_eq
    linear_combination hc_eq * (Complex.I * oscPhase s.im 0 N)
  rw [two_mul_integral_cos_eq_add (by linarith) le_rfl]
  change ‖-((∫ u in Ioc (0 : ℝ) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u) +
        ∫ u in Ioc (0 : ℝ) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im (-c) u) - _‖ ≤ _
  rw [hibp_p, hibp_m, show -((Bp - Complex.I * Rp) + (Bm - Complex.I * Rm)) -
      Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) =
      Complex.I * Rp + Complex.I * Rm by linear_combination hbd_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]
  have hrem_p : ‖Rp‖ ≤ (18 / ((N - m : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
    have h2 := norm_ibp_second_Ioc_pos N s.re s.im c hN_pos (by linarith) (by linarith) ht_pos
      hc_pos ((by positivity : 0 < N * ((N - m : ℕ) : ℝ)).trans_le hden_pos_N)
    dsimp only at h2; refine h2.trans ?_
    have hNm_ne : ((N - m : ℕ) : ℝ) ≠ 0 := by linarith
    let V : ℝ := (N : ℝ) ^ (-s.re) / ((N - m : ℕ) : ℝ) ^ 2
    have ht1 : (1 - s.re) * (N : ℝ) ^ (1 - s.re) / (s.im - c * N) ^ 2 ≤ V := by
      refine (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith : 1 - s.re ≤ 1) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_pos_N 2)).trans ?_
      rw [show 1 * (N : ℝ) ^ (1 - s.re) / ((N : ℝ) * ((N - m : ℕ) : ℝ)) ^ 2 = (1 / N) * V by
        dsimp [V]; rw [rpow_one_sub hN_pos]; field_simp [hN_pos.ne', hNm_ne]]
      exact mul_le_of_le_one_left (by dsimp [V]; positivity) ((div_le_one hN_pos).mpr (by linarith))
    have ht2 : c * (N : ℝ) ^ (2 - s.re) / (s.im - c * N) ^ 3 ≤ 8 * V := by
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (by dsimp [c]; nlinarith [Real.pi_lt_four] : c ≤ 8 * N) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_pos_N 3)).trans ?_
      rw [show 8 * N * (N : ℝ) ^ (2 - s.re) / ((N : ℝ) * ((N - m : ℕ) : ℝ)) ^ 3 =
          (1 / ((N - m : ℕ) : ℝ)) * (8 * V) by
        dsimp [V]; rw [rpow_two_sub hN_pos]; field_simp [hN_pos.ne', hNm_ne]]
      exact mul_le_of_le_one_left (by dsimp [V]; positivity)
        ((div_le_one (by linarith)).mpr (by linarith))
    rw [show 18 / ((N - m : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-s.re) = 18 * V by dsimp [V]; ring]; linarith
  have hrem_m : ‖Rm‖ ≤ (2 / (N : ℝ)) * (N : ℝ) ^ (-s.re) := by
    have h1 := norm_ibp_rem_Ioc_le hN_pos (by linarith : 0 < s.re) (by linarith) ht_pos hden_m
      hint_m
    have hi1 : (N : ℝ) ^ (1 - s.re) / s.im ≤ (N : ℝ) ^ (-s.re) / N :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [Real.pi_gt_three, sq_nonneg (N : ℝ)] : (N : ℝ) ^ 2 ≤ s.im)).trans_eq
        (by rw [rpow_one_sub hN_pos]; field_simp [hN_pos.ne'])
    have hi2 : |-c| * (N : ℝ) ^ (2 - s.re) / ((2 - s.re) * s.im ^ 2) ≤ (N : ℝ) ^ (-s.re) / N := by
      rw [abs_neg, abs_of_pos hc_pos]
      have hpi_t : Real.pi * (N : ℝ) ^ 2 ≤ s.im := by
        nlinarith [Real.pi_pos, sq_nonneg (N : ℝ)]
      have h2s : (1 : ℝ) ≤ 2 - s.re := by linarith
      have hc_le : c ≤ 2 * Real.pi * N := mul_le_mul_of_nonneg_left hm_le (by positivity)
      refine (by gcongr : _ ≤ (2 * Real.pi * N) * (N : ℝ) ^ (2 - s.re) /
        (1 * (Real.pi * (N : ℝ) ^ 2) ^ 2)).trans ?_
      rw [show 2 * Real.pi * N * (N : ℝ) ^ (2 - s.re) / (1 * (Real.pi * (N : ℝ) ^ 2) ^ 2) =
        (2 / Real.pi) * ((N : ℝ) ^ (-s.re) / N) by
          rw [rpow_two_sub hN_pos]; field_simp [Real.pi_ne_zero, hN_pos.ne']]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
    refine h1.trans ?_
    rw [show 2 / (N : ℝ) * (N : ℝ) ^ (-s.re) = 2 * ((N : ℝ) ^ (-s.re) / N) by ring]; linarith
  exact (add_le_add hrem_p hrem_m).trans_eq (by ring)

private lemma norm_nonres_upper_sub_boundary_le {s : ℂ} {m N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ 3 / 4) (hN23 : 23 ≤ N)
    (hδ : |(N : ℝ) - s.im / (2 * Real.pi * (N : ℝ))| ≤ 5)
    (him_lo : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im)
    (hs_norm : ‖s‖ ≤ 20 * (N : ℝ) ^ 2) (hmN : N + 7 ≤ m) :
    let α : ℝ := s.im / (2 * Real.pi * (N : ℝ))
    ‖(s / (Real.pi * (m : ℂ))) * (∫ u in Ioi (N : ℝ),
          (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)) -
        Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ)‖ ≤
      ((N : ℝ) / (m : ℝ) ^ 2 + 73 / ((m - N : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
  intro α
  have ⟨hN_r, hm_ge⟩ : (23 : ℝ) ≤ N ∧ (N : ℝ) + 7 ≤ m :=
    ⟨by exact_mod_cast hN23, by exact_mod_cast hmN⟩
  have ⟨hN_pos, hm_pos, ht_pos, hα_pos⟩ : (0 : ℝ) < N ∧ (0 : ℝ) < m ∧ 0 < s.im ∧ 0 < α :=
    ⟨by linarith, by linarith, lt_of_lt_of_le (by positivity) him_lo,
      by linarith [(abs_le.mp hδ).2]⟩
  have ⟨hmN_ge, hmN_eq⟩ : (7 : ℝ) ≤ ((m - N : ℕ) : ℝ) ∧ ((m - N : ℕ) : ℝ) = (m : ℝ) - N :=
    ⟨by exact_mod_cast (by omega : 7 ≤ m - N), Nat.cast_sub (by omega)⟩
  have hma_lb : (2 / 7 : ℝ) * ((m - N : ℕ) : ℝ) ≤ (m : ℝ) - α := by linarith [(abs_le.mp hδ).1]
  have ht_eq : s.im = 2 * Real.pi * N * α := by dsimp [α]; field_simp [Real.pi_ne_zero, hN_pos.ne']
  let c : ℝ := 2 * Real.pi * m; have hc_pos : 0 < c := by dsimp [c]; positivity
  have hden_pos_N : (N : ℝ) * ((m - N : ℕ) : ℝ) ≤ c * N - s.im := by
    have h1 : (N : ℝ) * ((m - N : ℕ) : ℝ) ≤
        2 * Real.pi * N * ((2 / 7 : ℝ) * ((m - N : ℕ) : ℝ)) := by
      nlinarith [Real.pi_gt_three, mul_pos hN_pos (by linarith : 0 < ((m - N : ℕ) : ℝ))]
    exact h1.trans ((mul_le_mul_of_nonneg_left hma_lb (by positivity)).trans_eq
      (by dsimp [c]; rw [ht_eq]; ring))
  obtain ⟨_, hibp_p, _⟩ := ibp_rpow_exp_Ioi N s.re s.im c hN_pos (by linarith) ht_pos
    (Or.inl ⟨hc_pos, by linarith [mul_pos hN_pos (by linarith : 0 < ((m - N : ℕ) : ℝ))]⟩)
  obtain ⟨_, hibp_m, hrem_m_bd⟩ := ibp_rpow_exp_Ioi N s.re s.im (-c) hN_pos (by linarith) ht_pos
    (Or.inr (by linarith))
  set Bp : ℂ := Complex.I * (((N : ℝ) ^ (-s.re) / (c * N - s.im) : ℝ) : ℂ) * oscPhase s.im c N
  set Bm : ℂ := Complex.I * (((N : ℝ) ^ (-s.re) / ((-c) * N - s.im) : ℝ) : ℂ) *
    oscPhase s.im (-c) N
  set Rp : ℂ := ∫ u in Ioi (N : ℝ), ((-s.re * u ^ (-s.re - 1) / (c * u - s.im) -
      c * u ^ (-s.re) / (c * u - s.im) ^ 2 : ℝ) : ℂ) * oscPhase s.im c u
  set Rm : ℂ := ∫ u in Ioi (N : ℝ), ((-s.re * u ^ (-s.re - 1) / ((-c) * u - s.im) -
      (-c) * u ^ (-s.re) / ((-c) * u - s.im) ^ 2 : ℝ) : ℂ) * oscPhase s.im (-c) u
  have hbd_eq : (s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I)) * (Bp - Bm) =
      (s.re : ℂ) * (N : ℂ) ^ (-s) *
          ((1 / (2 * Real.pi ^ 2 * (N : ℝ) * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) +
        Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) := by
    obtain ⟨hep, hem⟩ := oscPhase_nat_mul_two_pi m N s.im
    dsimp only [Bp, Bm]
    rw [show oscPhase s.im c N = oscPhase s.im 0 N from hep,
      show oscPhase s.im (-c) N = oscPhase s.im 0 N from hem,
      ← Complex.ofReal_natCast N, cpow_neg_eq_rpow_mul_exp hN_pos s]
    have hreal : (1 / c) * (1 / (c * N - s.im) - 1 / ((-c) * N - s.im)) =
        1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) := by
      have hm1 : (m : ℝ) - α ≠ 0 := by linarith
      have hd3 : (m : ℝ) ^ 2 - α ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero (by linarith) hm1
      dsimp only [c]; rw [ht_eq,
        show 2 * Real.pi * m * N - 2 * Real.pi * N * α = 2 * Real.pi * N * ((m : ℝ) - α) by ring,
        show -(2 * Real.pi * m) * N - 2 * Real.pi * N * α =
          2 * Real.pi * N * (-(m : ℝ) - α) by ring]
      field_simp [hm1, (by linarith : -(m : ℝ) - α ≠ 0), hd3, Real.pi_ne_zero, hN_pos.ne',
        hm_pos.ne']; ring
    have hs_split : s = (s.re : ℂ) + Complex.I * ((2 * Real.pi * N * α : ℝ) : ℂ) := by
      rw [← ht_eq]; apply Complex.ext <;> simp
    have h1 : (s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I)) *
        (Complex.I * (((N : ℝ) ^ (-s.re) / (c * N - s.im) : ℝ) : ℂ) * oscPhase s.im 0 N -
         Complex.I * (((N : ℝ) ^ (-s.re) / ((-c) * N - s.im) : ℝ) : ℂ) * oscPhase s.im 0 N) =
        s * (((N : ℝ) ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im 0 N *
          (((1 / c) * (1 / (c * N - s.im) - 1 / ((-c) * N - s.im)) : ℝ) : ℂ) := by
      dsimp only [c]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Nat.cast_ne_zero.mpr (by omega : m ≠ 0), Complex.I_ne_zero]
    have h2 : ((2 * Real.pi * N * α : ℝ) : ℂ) *
        ((1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) =
        ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) := by
      exact_mod_cast (by field_simp [Real.pi_ne_zero, hN_pos.ne'] :
        (2 * Real.pi * N * α) * (1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2))) =
          α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)))
    rw [h1, hreal]
    linear_combination hs_split * (((N : ℝ) ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im 0 N *
        ((1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) +
      Complex.I * (((N : ℝ) ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im 0 N * h2
  rw [integral_sin_Ioi_eq_sub (by linarith) hN_pos]
  change ‖(s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I) *
        ((∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u) -
          ∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im (-c) u)) - _‖ ≤ _
  have hpre_eq : (s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I)) * Complex.I =
      s / (2 * Real.pi * (m : ℂ)) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Nat.cast_ne_zero.mpr (by omega : m ≠ 0), Complex.I_ne_zero]
  rw [hibp_p, hibp_m, show (s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I) *
        ((Bp + Complex.I * Rp) - (Bm + Complex.I * Rm))) -
        Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) =
      (s.re : ℂ) * (N : ℂ) ^ (-s) *
          ((1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) +
        (s / (2 * Real.pi * (m : ℂ))) * Rp - (s / (2 * Real.pi * (m : ℂ))) * Rm by
    linear_combination hbd_eq + hpre_eq * Rp - hpre_eq * Rm]
  have hpre_norm : ‖s / (2 * Real.pi * (m : ℂ))‖ ≤ 4 * (N : ℝ) ^ 2 / m := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith [Real.pi_gt_three, mul_pos (sq_pos_of_pos hN_pos) hm_pos]
  have hσ_bd : ‖(s.re : ℂ) * (N : ℂ) ^ (-s) *
        ((1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ)‖ ≤
      (1 / ((m - N : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
    have hsq_lb : (2 / 7 : ℝ) * ((m - N : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 - α ^ 2 := by
      rw [show (m : ℝ) ^ 2 - α ^ 2 = ((m : ℝ) - α) * ((m : ℝ) + α) by ring]
      exact (mul_le_mul hma_lb (by linarith : ((m - N : ℕ) : ℝ) ≤ (m : ℝ) + α)
        (by positivity) (by linarith)).trans_eq' (by ring)
    have hma_pos : 0 < (m : ℝ) ^ 2 - α ^ 2 := lt_of_lt_of_le (by positivity) hsq_lb
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      ← Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hden_ge : ((m - N : ℕ) : ℝ) ^ 2 ≤ 2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2) := by
      have h2piN : (20 : ℝ) ≤ 2 * Real.pi ^ 2 * N :=
        (by norm_num : (20 : ℝ) ≤ 2 * 3 ^ 2 * 23).trans (by gcongr; exact Real.pi_gt_three.le)
      exact (by linarith [sq_nonneg ((m - N : ℕ) : ℝ)] :
        ((m - N : ℕ) : ℝ) ^ 2 ≤ 20 * ((2 / 7 : ℝ) * ((m - N : ℕ) : ℝ) ^ 2)).trans (by gcongr)
    exact (by gcongr; linarith : s.re * (N : ℝ) ^ (-s.re) *
      (1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2))) ≤
      1 * (N : ℝ) ^ (-s.re) * (1 / ((m - N : ℕ) : ℝ) ^ 2)).trans_eq (by ring)
  have hrm_bd : ‖(s / (2 * Real.pi * (m : ℂ))) * Rm‖ ≤ ((N : ℝ) / m ^ 2) * (N : ℝ) ^ (-s.re) := by
    rw [norm_mul]
    have hpN : |(N : ℝ) ^ (-s.re) / ((-c) * N - s.im)| ≤ (N : ℝ) ^ (-s.re) / (6 * m * N) := by
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _),
        abs_of_neg (by linarith [mul_pos hc_pos hN_pos])]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      dsimp only [c]; nlinarith [Real.pi_gt_three, mul_pos hm_pos hN_pos]
    refine (mul_le_mul hpre_norm (hrem_m_bd.trans hpN) (norm_nonneg _) (by positivity)).trans ?_
    rw [show 4 * (N : ℝ) ^ 2 / m * ((N : ℝ) ^ (-s.re) / (6 * m * N)) =
      (2 / 3 : ℝ) * (((N : ℝ) / m ^ 2) * (N : ℝ) ^ (-s.re)) by
        field_simp [hN_pos.ne', hm_pos.ne']; ring]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hrp_bd : ‖(s / (2 * Real.pi * (m : ℂ))) * Rp‖ ≤
      (72 / ((m - N : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
    rw [norm_mul]
    have h2 := norm_ibp_second_Ioi_pos N s.re s.im c hN_pos (by linarith) (by linarith) ht_pos
      hc_pos (by linarith [mul_pos hN_pos (by linarith : 0 < ((m - N : ℕ) : ℝ))])
    dsimp only at h2
    have hmN_ne : ((m - N : ℕ) : ℝ) ≠ 0 := by linarith
    let U : ℝ := (m : ℝ) / ((N : ℝ) ^ 2 * ((m - N : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re)
    have ht1 : s.re * (N : ℝ) ^ (-s.re) / (c * N - s.im) ^ 2 ≤ U :=
      (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith : s.re ≤ m) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_pos_N 2)).trans_eq
        (by dsimp [U]; field_simp [hN_pos.ne', hmN_ne])
    have ht2 : c * (N : ℝ) ^ (1 - s.re) / (c * N - s.im) ^ 3 ≤ 8 * U := by
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8) hm_pos.le :
          c ≤ 8 * m) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_pos_N 3)).trans ?_
      rw [show 8 * m * (N : ℝ) ^ (1 - s.re) / ((N : ℝ) * ((m - N : ℕ) : ℝ)) ^ 3 =
          (1 / ((m - N : ℕ) : ℝ)) * (8 * U) by
        dsimp [U]; rw [rpow_one_sub hN_pos]; field_simp [hN_pos.ne', hmN_ne]]
      exact mul_le_of_le_one_left (by dsimp [U]; positivity)
        ((div_le_one (by linarith)).mpr (by linarith))
    exact (mul_le_mul hpre_norm (h2.trans (by linarith : _ ≤ 18 * U)) (norm_nonneg _)
      (by positivity)).trans_eq
      (by dsimp [U]; field_simp [hN_pos.ne', hm_pos.ne', hmN_ne]; ring)
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hσ_bd hrp_bd) hrm_bd).trans_eq (by ring))

private lemma abs_combined_boundary_sum_le {N : ℕ} {α : ℝ} (hN23 : 23 ≤ N)
    (hδ : |(N : ℝ) - α| ≤ 5) :
    Summable (fun j : ℕ ↦ α / (((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2)) ∧
      |(∑ m ∈ Finset.Icc 1 (N - 7), α / ((m : ℝ) ^ 2 - α ^ 2)) +
          ∑' j : ℕ, α / (((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2)| ≤ 36 := by
  let δ : ℝ := (N : ℝ) - α; have hδα := abs_le.mp hδ
  have hN_r : (23 : ℝ) ≤ N := by exact_mod_cast hN23
  have ⟨hN_pos, hα_pos⟩ : (0 : ℝ) < N ∧ 0 < α := ⟨by linarith, by linarith⟩
  let f : ℕ → ℝ := fun m ↦ α / ((m : ℝ) ^ 2 - α ^ 2)
  have hf_summ : Summable (fun j : ℕ ↦ f (j + N + 7)) := by
    refine (summable_inv_add_one_sq.mul_left ((7 / 2 : ℝ) * α)).of_nonneg_of_le (fun j ↦ by
      dsimp [f]; have : 0 < ((j + N + 7 : ℕ) : ℝ) - α := by push_cast; linarith
      exact div_nonneg hα_pos.le (by nlinarith)) fun j ↦ by
      dsimp [f]
      have hma : (2 / 7 : ℝ) * ((j : ℝ) + 1) ≤ ((j + N + 7 : ℕ) : ℝ) - α := by push_cast; linarith
      have hsq : (2 / 7 : ℝ) * ((j : ℝ) + 1) ^ 2 ≤ ((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2 := by
        rw [show ((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2 =
          (((j + N + 7 : ℕ) : ℝ) - α) * (((j + N + 7 : ℕ) : ℝ) + α) by ring]
        nlinarith [show (j : ℝ) + 1 ≤ ((j + N + 7 : ℕ) : ℝ) + α by push_cast; linarith]
      exact (div_le_div_of_nonneg_left hα_pos.le (by positivity) hsq).trans_eq
        (by field_simp [(by positivity : ((j : ℝ) + 1) ≠ 0)])
  refine ⟨hf_summ, ?_⟩
  have hsplit := hf_summ.sum_add_tsum_nat_add (N - 7)
  have hlo : ∑ m ∈ Finset.Icc 1 (N - 7), f m = ∑ j ∈ Finset.Icc 7 (N - 1), f (N - j) := by
    simpa [show N - (N - 1) = 1 by omega] using
      (sum_Icc_reflect f (N := N) (a := 7) (b := N - 1) (by omega) (by omega)).symm
  have hhi : ∑ k ∈ Finset.range (N - 7), f (k + N + 7) = ∑ j ∈ Finset.Icc 7 (N - 1), f (N + j) := by
    have hs := sum_range_shift_eq_Icc (fun j ↦ f (N + j)) (by decide : 1 ≤ 7) (N - 7)
    rw [show 7 + (N - 7) - 1 = N - 1 by omega] at hs
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [show k + N + 7 = N + (k + 7) by omega], hs]
  have hpair : |∑ j ∈ Finset.Icc 7 (N - 1), (f (N - j) + f (N + j))| ≤ 32 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.Icc 7 (N - 1),
        |f (N - j) + f (N + j)| ≤ 15 * (1 / (j : ℝ) ^ 2) + 2 / N := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; have hj7 : (7 : ℝ) ≤ j := by exact_mod_cast hj.1
      have hpf : ∀ m : ℕ, (m : ℝ) ≠ α → 2 * f m = 1 / ((m : ℝ) - α) - 1 / ((m : ℝ) + α) :=
        fun m hm ↦ by
          dsimp [f]; have h1 : (m : ℝ) - α ≠ 0 := sub_ne_zero.mpr hm
          have h2 : (m : ℝ) + α ≠ 0 := by positivity
          have h3 : (m : ℝ) ^ 2 - α ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero h2 h1
          field_simp [h1, h2, h3]; ring
      have h2f : 2 * (f (N - j) + f (N + j)) = (1 / (δ - j) + 1 / (δ + j)) -
            (1 / (((N - j : ℕ) : ℝ) + α) + 1 / (((N + j : ℕ) : ℝ) + α)) := by
        rw [mul_add, hpf (N - j) (by rw [Nat.cast_sub (by omega)]; linarith),
          hpf (N + j) (by push_cast; linarith),
          show ((N - j : ℕ) : ℝ) - α = δ - j by rw [Nat.cast_sub (by omega)]; dsimp [δ]; ring,
          show ((N + j : ℕ) : ℝ) - α = δ + j by push_cast; dsimp [δ]; ring]; ring
      have hb_a : |1 / (δ - j) + 1 / (δ + j)| ≤ 30 * (1 / (j : ℝ) ^ 2) := by
        rw [div_add_div _ _ (by linarith) (by linarith),
          show 1 * (δ + j) + (δ - j) * 1 = 2 * δ by ring,
          show (δ - j) * (δ + j) = -((j : ℝ) ^ 2 - δ ^ 2) by ring, abs_div, abs_neg, abs_mul,
          abs_two, abs_of_pos (by nlinarith : 0 < (j : ℝ) ^ 2 - δ ^ 2)]
        exact (div_le_div₀ (by norm_num) (by linarith : 2 * |δ| ≤ 10)
          (by positivity) (by nlinarith : (1 / 3 : ℝ) * (j : ℝ) ^ 2 ≤ _)).trans_eq (by ring)
      have hb_b : |1 / (((N - j : ℕ) : ℝ) + α) + 1 / (((N + j : ℕ) : ℝ) + α)| ≤ 4 / N := by
        rw [abs_of_nonneg (by positivity)]
        exact (add_le_add
          (show 1 / (((N - j : ℕ) : ℝ) + α) ≤ 2 / N by
            rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith)
          (show 1 / (((N + j : ℕ) : ℝ) + α) ≤ 2 / N by
            rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith)).trans_eq (by ring)
      refine le_of_mul_le_mul_left ?_ zero_lt_two
      rw [← abs_of_pos (zero_lt_two (α := ℝ)), ← abs_mul, h2f]
      exact ((abs_sub _ _).trans (add_le_add hb_a hb_b)).trans_eq (by ring)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((N - 1 + 1 - 7 : ℕ) : ℝ) * (2 / N) ≤ 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N - 1 + 1 - 7 ≤ N) :
        ((N - 1 + 1 - 7 : ℕ) : ℝ) ≤ N) (by positivity)).trans_eq (by field_simp [hN_pos.ne'])
    linarith [sum_Icc_inv_sq_le_two (a := 7) (b := N - 1) (by decide)]
  have htail : |∑' r : ℕ, f (r + (N - 7) + N + 7)| ≤ 4 := by
    have h_nn : ∀ r : ℕ, 0 ≤ f (r + (N - 7) + N + 7) := fun r ↦ by
      dsimp [f]; rw [show r + (N - 7) + N + 7 = r + 2 * N by omega]
      exact div_nonneg hα_pos.le
        (by nlinarith [show 0 < ((r + 2 * N : ℕ) : ℝ) - α by push_cast; linarith])
    have h_le : ∀ r : ℕ, f (r + (N - 7) + N + 7) ≤
        ((10 / 3 : ℝ) * N) * (1 / ((r + (2 * N - 1) + 1 : ℕ) : ℝ) ^ 2) := fun r ↦ by
      dsimp [f]; rw [show r + (N - 7) + N + 7 = r + (2 * N - 1) + 1 by omega]
      let m : ℝ := ((r + (2 * N - 1) + 1 : ℕ) : ℝ)
      have hm2N : 2 * (N : ℝ) ≤ m := by
        dsimp [m]; exact_mod_cast (by omega : 2 * N ≤ r + (2 * N - 1) + 1)
      have hsq : (3 / 8 : ℝ) * m ^ 2 ≤ m ^ 2 - α ^ 2 := by
        rw [show m ^ 2 - α ^ 2 = (m - α) * (m + α) by ring]
        nlinarith [show α ≤ (5 / 8 : ℝ) * m by linarith]
      exact (div_le_div₀ (by positivity) (by linarith : α ≤ (5 / 4 : ℝ) * N)
        (by positivity) hsq).trans_eq (by field_simp [(by positivity : m ≠ 0)]; ring)
    have hdom := (summable_inv_add_sq (2 * N - 1) (by omega)).mul_left ((10 / 3 : ℝ) * N)
    rw [abs_of_nonneg (tsum_nonneg h_nn)]
    refine ((hdom.of_nonneg_of_le h_nn h_le).tsum_le_tsum h_le hdom).trans ?_
    rw [tsum_mul_left]
    have hinv : ∑' r : ℕ, (1 : ℝ) / ((r + (2 * N - 1) + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N :=
      (tsum_inv_add_sq_le_inv (by omega)).trans (one_div_le_one_div_of_le hN_pos
        (by exact_mod_cast (by omega : N ≤ 2 * N - 1)))
    linarith [(mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (10 / 3 : ℝ) * N)).trans_eq
      (by field_simp [hN_pos.ne'] : ((10 / 3 : ℝ) * N) * (1 / N) = 10 / 3)]
  rw [show (∑ m ∈ Finset.Icc 1 (N - 7), f m) + ∑' j : ℕ, f (j + N + 7) =
      (∑ j ∈ Finset.Icc 7 (N - 1), (f (N - j) + f (N + j))) +
        ∑' r : ℕ, f (r + (N - 7) + N + 7) by rw [← hsplit, hlo, hhi, Finset.sum_add_distrib]; ring]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### 6. Unsmoothed Hardy–Littlewood Approximate Functional Equation -/

/-- **Unsmoothed Hardy–Littlewood Approximate Functional Equation**: there exist absolute
constants `C > 0` and `T₀ ≥ 64` such that for every `s : ℂ` with `1 / 4 ≤ s.re ≤ 3 / 4`,
`T₀ ≤ s.im`, and every `N : ℕ` with `|(N : ℝ) - Real.sqrt (s.im / (2 * Real.pi))| ≤ 2`,
`‖approxFuncEqRem N s‖ ≤ C * s.im ^ (-s.re / 2)`. -/
theorem exists_norm_approxFuncEqRem_le :
    ∃ C > 0, ∃ T₀ ≥ (64 : ℝ), ∀ (s : ℂ) (N : ℕ),
      1 / 4 ≤ s.re → s.re ≤ 3 / 4 → T₀ ≤ s.im →
      |(N : ℝ) - Real.sqrt (s.im / (2 * Real.pi))| ≤ 2 →
      ‖approxFuncEqRem N s‖ ≤ C * s.im ^ (-s.re / 2) := by
  refine ⟨35000, by norm_num, 5000, by norm_num, fun s N hre_lo hre_hi him hN ↦ ?_⟩
  obtain ⟨hN23, hδ, him_lo, him_hi, hs_norm, hrpow⟩ := strip_param_bounds hre_lo hre_hi him hN
  have ⟨hN1, hN_r, hN_pos, hs0, hs1⟩ : 1 ≤ N ∧ (23 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ 0 < s.re ∧ s.re < 1 :=
    ⟨by omega, by exact_mod_cast hN23, Nat.cast_pos.mpr (by omega), by linarith, by linarith⟩
  let α : ℝ := s.im / (2 * Real.pi * N)
  let C_int : ℕ → ℂ := fun m ↦
    2 * ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s) * (Real.cos (2 * Real.pi * (m : ℝ) * u) : ℂ)
  let T : ℕ → ℂ := fun m ↦ (s / (Real.pi * (m : ℂ))) *
    ∫ u in Ioi (N : ℝ), (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)
  let B : ℕ → ℂ := fun m ↦
    Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ)
  obtain ⟨hT_summ, hdecomp⟩ := approxFuncEqRem_eq_decomp hs0 hs1 hN1
  have hT_split : ∑' k : ℕ, T (k + N + 1) =
      (∑ k ∈ Finset.range 6, T (k + N + 1)) + ∑' j : ℕ, T (j + N + 7) := by
    rw [← hT_summ.sum_add_tsum_nat_add 6]; congr 1; exact tsum_congr fun j ↦ by congr 1; omega
  have hlow_split :
      (∑ m ∈ Finset.Icc 1 N, (s / (Real.pi * (m : ℂ))) *
        ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)) =
      (∑ m ∈ Finset.Icc 1 (N - 7), C_int m) + ∑ m ∈ Finset.Icc (N - 6) N, C_int m := by
    rw [sum_Icc_split _ (b := N - 7) (by omega) (by omega), show N - 7 + 1 = N - 6 by omega]
    congr 1 <;> refine Finset.sum_congr rfl fun m hm ↦
      sin_integral_Ioc_eq_two_cos_integral_Ioc hs0 hs1 (by rw [Finset.mem_Icc] at hm; omega) hN1
  obtain ⟨hB_real_summ, hB_abs⟩ := abs_combined_boundary_sum_le hN23 hδ
  have hB_eq : ∀ m : ℕ, B m = Complex.I * (N : ℂ) ^ (-s) / (Real.pi : ℂ) *
      ((α / ((m : ℝ) ^ 2 - α ^ 2) : ℝ) : ℂ) := fun m ↦ by
    dsimp [B]; rw [div_mul_eq_div_div_swap, Complex.ofReal_div]; ring
  have hB_summ : Summable (fun j : ℕ ↦ B (j + N + 7)) :=
    ((Complex.summable_ofReal.mpr hB_real_summ).mul_left
      (Complex.I * (N : ℂ) ^ (-s) / (Real.pi : ℂ))).congr fun j ↦ (hB_eq (j + N + 7)).symm
  have hT_tail_summ : Summable (fun j : ℕ ↦ T (j + N + 7)) :=
    ((summable_nat_add_iff 6).mpr hT_summ).congr fun j ↦ by congr 1; omega
  let e1 : ℂ := (N : ℂ) ^ (1 - s) / (s - 1); let e2 : ℂ := (1 / 2 : ℂ) * (N : ℂ) ^ (-s)
  let e3 := ∑ m ∈ Finset.Icc (N - 6) N, C_int m; let e4 := ∑ k ∈ Finset.range 6, T (k + N + 1)
  let e5 : ℂ := ∑ m ∈ Finset.Icc 1 (N - 7), (-C_int m - B m)
  let e6 : ℂ := ∑' j : ℕ, (T (j + N + 7) - B (j + N + 7))
  let e7 : ℂ := (∑ m ∈ Finset.Icc 1 (N - 7), B m) + ∑' j : ℕ, B (j + N + 7)
  have he1 : ‖e1‖ ≤ (N : ℝ) ^ (-s.re) := by
    dsimp [e1]; rw [norm_div, ← Complex.ofReal_natCast N,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.sub_re, Complex.one_re]
    have h1 := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero, abs_of_pos (by linarith)] at h1
    exact (div_le_div_of_nonneg_left (by positivity) hN_pos
      (by nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos])).trans_eq
      (by rw [rpow_one_sub hN_pos]; field_simp [hN_pos.ne'])
  have he2 : ‖e2‖ ≤ (N : ℝ) ^ (-s.re) := by
    dsimp [e2]; rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← Complex.ofReal_natCast N,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re]
    linarith [Real.rpow_nonneg hN_pos.le (-s.re)]
  have he3 : ‖e3‖ ≤ 714 * (N : ℝ) ^ (-s.re) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ hm ↦
      norm_near_lower_term_le hre_lo hre_hi hN23 him_lo (Finset.mem_Icc.mp hm).2).trans_eq
      (by simp [show (Finset.Icc (N - 6) N).card = 7 by rw [Nat.card_Icc]; omega]; ring))
  have he4 : ‖e4‖ ≤ 2400 * (N : ℝ) ^ (-s.re) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦
      norm_near_upper_term_le hre_lo hN23 him_lo him_hi hs_norm (by omega)).trans_eq
      (by simp; ring))
  have he5 : ‖e5‖ ≤ 38 * (N : ℝ) ^ (-s.re) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ hm ↦
      norm_nonres_lower_sub_boundary_le hre_lo hre_hi hN23 hδ him_lo
        (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2).trans ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    have hs1' : ∑ _m ∈ Finset.Icc 1 (N - 7), (2 / (N : ℝ)) ≤ 2 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show N - 7 + 1 - 1 = N - 7 by omega]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N - 7 ≤ N) :
        ((N - 7 : ℕ) : ℝ) ≤ N) (by positivity)).trans_eq (by field_simp [hN_pos.ne'])
    have hs2' : ∑ m ∈ Finset.Icc 1 (N - 7), (18 / ((N - m : ℕ) : ℝ) ^ 2) ≤ 36 := by
      rw [sum_Icc_reflect (fun j : ℕ ↦ (18 : ℝ) / (j : ℝ) ^ 2) (by omega) (by omega),
        show N - (N - 7) = 7 by omega]
      simp_rw [← mul_one_div (18 : ℝ)]; rw [← Finset.mul_sum]
      linarith [sum_Icc_inv_sq_le_two (a := 7) (b := N - 1) (by decide)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN_pos.le _)
  have he6 : ‖e6‖ ≤ 147 * (N : ℝ) ^ (-s.re) := by
    let g : ℕ → ℝ := fun j ↦ ((N : ℝ) * ((1 : ℝ) / ((j + (N + 6) + 1 : ℕ) : ℝ) ^ 2) +
      73 * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2)) * (N : ℝ) ^ (-s.re)
    have hg_summ : Summable g :=
      (((summable_inv_add_sq (N + 6) (by omega)).mul_left (N : ℝ)).add
        (summable_inv_add_one_sq.mul_left 73)).mul_right ((N : ℝ) ^ (-s.re))
    have hbd_j : ∀ j : ℕ, ‖T (j + N + 7) - B (j + N + 7)‖ ≤ g j := fun j ↦ by
      refine (norm_nonres_upper_sub_boundary_le (m := j + N + 7) hre_lo hre_hi hN23 hδ him_lo
        hs_norm (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _))
      rw [show j + N + 7 = j + (N + 6) + 1 by omega, show j + (N + 6) + 1 - N = j + 7 by omega,
        mul_one_div, mul_one_div]; gcongr; push_cast; linarith
    have hnorm_summ := hg_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_j
    refine (norm_tsum_le_tsum_norm hnorm_summ).trans
      ((hnorm_summ.tsum_le_tsum hbd_j hg_summ).trans ?_)
    dsimp only [g]; rw [tsum_mul_right,
      ((summable_inv_add_sq (N + 6) (by omega)).mul_left (N : ℝ)).tsum_add
        (summable_inv_add_one_sq.mul_left 73), tsum_mul_left, tsum_mul_left]
    have ht1 : (N : ℝ) * ∑' j : ℕ, (1 : ℝ) / ((j + (N + 6) + 1 : ℕ) : ℝ) ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((tsum_inv_add_sq_le_inv (by omega)).trans
        (one_div_le_one_div_of_le hN_pos (by exact_mod_cast (by omega : N ≤ N + 6))))
        hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
    exact mul_le_mul_of_nonneg_right (by linarith [tsum_inv_add_one_sq_le_two])
      (Real.rpow_nonneg hN_pos.le _)
  have he7 : ‖e7‖ ≤ 36 * (N : ℝ) ^ (-s.re) := by
    have hfac : e7 = Complex.I * (N : ℂ) ^ (-s) / (Real.pi : ℂ) *
        (((∑ m ∈ Finset.Icc 1 (N - 7), α / ((m : ℝ) ^ 2 - α ^ 2)) +
          ∑' j : ℕ, α / (((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2) : ℝ) : ℂ) := by
      dsimp [e7]; rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_tsum, mul_add,
        Finset.mul_sum, ← tsum_mul_left]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ hB_eq m)
        (tsum_congr fun j ↦ hB_eq (j + N + 7))
    rw [hfac, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_natCast N,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) zero_lt_one
      (by linarith [Real.pi_gt_three])) hB_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show approxFuncEqRem N s = e1 - e2 - e3 + e4 + e5 + e6 + e7 by
    dsimp only [e1, e2, e3, e4, e5, e6, e7]
    rw [hdecomp, hlow_split, hT_split, hT_tail_summ.tsum_sub hB_summ,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring]
  have htri : ‖e1 - e2 - e3 + e4 + e5 + e6 + e7‖ ≤ 3337 * (N : ℝ) ^ (-s.re) := by
    linarith [norm_add_le (e1 - e2 - e3 + e4 + e5 + e6) e7,
      norm_add_le (e1 - e2 - e3 + e4 + e5) e6, norm_add_le (e1 - e2 - e3 + e4) e5,
      norm_add_le (e1 - e2 - e3) e4, norm_sub_le (e1 - e2) e3, norm_sub_le e1 e2]
  exact htri.trans ((mul_le_mul_of_nonneg_left hrpow (by norm_num)).trans
    (by nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ s.im) (-s.re / 2)]))

end PaperLib.RiemannSiegel
