module

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Analytic Continuation of the Hurwitz–Lerch Zeta Function via Abel Summation

This module constructs the entire analytic continuation `Complex.hurwitzLerchCont` of the
Hurwitz–Lerch zeta function $\Phi(z, s, a) = \sum_{n=0}^{\infty} z^n / (n + a)^s$ in the complex
exponent $s \in \mathbb{C}$ for $\|z\| < 1$ and on the punctured closed unit disk $\|z\| \le 1$,
$z \neq 1$ away from the poles $a \in \{0, -1, -2, \dots\}$, together with its root-of-unity
Hurwitz decomposition and the analytic continuation `Complex.polylogCont` of the complex
polylogarithm $\mathrm{Li}_s(z)$.

## Main declarations

- `Complex.hurwitzLerchAbel`, `Complex.hurwitzLerchAbel_def`, `Complex.hurwitzLerchAbel_zero`:
  the $m$-step Abel–Euler forward-difference transform of $\sum_{n=0}^{\infty} z^n (n + b)^{-s}$.
- `Complex.hurwitzLerchCont`, `Complex.hurwitzLerchCont_def`,
  `Complex.hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one`,
  `Complex.hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re`,
  `Complex.differentiable_hurwitzLerchCont`, `Complex.hurwitzLerchCont_add_one_right`,
  `Complex.hurwitzLerchCont_add_nat_right`, `Complex.hurwitzLerchCont_zero_weight`,
  `Complex.hurwitzLerchCont_neg_one_weight`: entire continuation in $s$, agreement with
  `hurwitzLerchZeta`, parameter-shift laws, and rational weight evaluations.
- `Complex.hurwitzLerchRoot`, `Complex.hurwitzLerchRoot_def`,
  `Complex.differentiable_hurwitzLerchRoot`, `Complex.hurwitzLerchRoot_eq_hurwitzLerchCont`:
  root-of-unity Hurwitz zeta linear combination and global equality with `hurwitzLerchCont`.
- `Complex.polylogCont`, `Complex.polylogCont_def`, `Complex.polylogCont_zero`,
  `Complex.differentiable_polylogCont`, `Complex.polylogCont_eq_polylog`,
  `Complex.polylogCont_eq_expZeta`, `Complex.polylogCont_zero_weight`,
  `Complex.polylogCont_neg_one`, `Complex.polylogCont_one`: analytic continuation of the
  polylogarithm to the punctured closed unit disk and bridge to `HurwitzZeta.expZeta`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Complex

section ForwardDiffBounds

private lemma forall_natCast_add_ne_zero_of_re_pos {b : ℂ} (hb : 0 < b.re) :
    ∀ n : ℕ, (n : ℂ) + b ≠ 0 := fun n h ↦ by
  have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre
  linarith [n.cast_nonneg (α := ℝ)]

private lemma natCast_add_mem_slitPlane_of_re_pos {x : ℝ} {b : ℂ} (hxb : 0 < x + b.re) :
    (x : ℂ) + b ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inl (by simpa using hxb))

private lemma fwdDiff_nat_eq_fwdDiff_real (f : ℝ → ℂ) (m n : ℕ) :
    ((fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ f k)) n = ((fwdDiff (1 : ℝ))^[m] f) (n : ℝ) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, Nat.cast_add, Nat.cast_one, ih]

private lemma hasDerivAt_fwdDiff_real_cpow (s b : ℂ) :
    ∀ (m : ℕ) (x : ℝ), 0 < x + b.re →
      HasDerivAt ((fwdDiff (1 : ℝ))^[m] (fun u : ℝ ↦ ((u : ℂ) + b) ^ (-s)))
        (-s * ((fwdDiff (1 : ℝ))^[m] (fun u : ℝ ↦ ((u : ℂ) + b) ^ (-(s + 1)))) x) x
  | 0, x, hxb => by
    have hmem : (x : ℂ) + b ∈ slitPlane := natCast_add_mem_slitPlane_of_re_pos hxb
    have hc : HasDerivAt (fun w : ℂ ↦ (w + b) ^ (-s))
        ((-s) * ((x : ℂ) + b) ^ (-s - 1) * 1) (x : ℂ) :=
      ((hasDerivAt_id (x : ℂ)).add_const b).cpow_const hmem
    refine hc.comp_ofReal.congr_deriv ?_
    simp only [Function.iterate_zero, id_eq, mul_one]
    rw [show -s - 1 = -(s + 1) by ring]
  | m + 1, x, hxb => by
    have ih1 := hasDerivAt_fwdDiff_real_cpow s b m (x + 1) (by linarith)
    have ih0 := hasDerivAt_fwdDiff_real_cpow s b m x hxb
    have hadd : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := by
      simpa using (hasDerivAt_id x).add_const 1
    have hshift := ih1.scomp x hadd
    have hsub := hshift.sub ih0
    have hrew1 : (((fwdDiff (1 : ℝ))^[m] (fun u : ℝ ↦ ((u : ℂ) + b) ^ (-s))) ∘
        (fun y : ℝ ↦ y + 1) -
        (fwdDiff (1 : ℝ))^[m] (fun u : ℝ ↦ ((u : ℂ) + b) ^ (-s))) =
        (fwdDiff (1 : ℝ))^[m + 1] (fun u : ℝ ↦ ((u : ℂ) + b) ^ (-s)) := by
      ext y; simp [Function.iterate_succ_apply', fwdDiff]
    rw [hrew1] at hsub
    refine hsub.congr_deriv ?_
    simp only [Function.iterate_succ_apply', fwdDiff, one_smul]
    ring

private lemma norm_cpow_neg_le_of_re_nonneg {s b : ℂ} (hs : 0 ≤ s.re) (hb : 0 < b.re)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖((x : ℂ) + b) ^ (-s)‖ ≤ Real.exp (π * |s.im|) * (x + b.re) ^ (-s.re) := by
  have hre : 0 < ((x : ℂ) + b).re := by simp; linarith
  have hw0 : (x : ℂ) + b ≠ 0 := fun h ↦ by simp [h] at hre
  rw [norm_cpow_of_ne_zero hw0 (-s), neg_re, neg_im, mul_neg, Real.exp_neg, div_inv_eq_mul,
    mul_comm]
  refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  · refine Real.exp_le_exp.mpr ?_
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)))
  · have hxb : 0 < x + b.re := by linarith
    have hnorm : x + b.re ≤ ‖(x : ℂ) + b‖ := by
      simpa using re_le_norm ((x : ℂ) + b)
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hxb.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hxb _) (Real.rpow_le_rpow hxb.le hnorm hs)

private lemma norm_fwdDiff_real_cpow_le (b : ℂ) (hb : 0 < b.re) :
    ∀ (m : ℕ) (s : ℂ), 0 ≤ s.re + (m : ℝ) → ∀ (x : ℝ), 0 ≤ x →
      ‖((fwdDiff (1 : ℝ))^[m] (fun u : ℝ ↦ ((u : ℂ) + b) ^ (-s))) x‖ ≤
        (∏ j ∈ Finset.range m, ‖s + j‖) * Real.exp (π * |(s + m).im|) *
          (x + b.re) ^ (-(s.re + m))
  | 0, s, hs, x, hx => by
    simpa using norm_cpow_neg_le_of_re_nonneg (by simpa using hs) hb hx
  | m + 1, s, hs, x, hx => by
    have hs1 : 0 ≤ (s + 1).re + (m : ℝ) := by
      push_cast at hs
      simp only [add_re, one_re]
      linarith
    let G : ℝ → ℂ := (fwdDiff (1 : ℝ))^[m] (fun u : ℝ ↦ ((u : ℂ) + b) ^ (-s))
    let C : ℝ := ‖s‖ * ((∏ j ∈ Finset.range m, ‖(s + 1) + j‖) *
      Real.exp (π * |((s + 1) + m).im|) * (x + b.re) ^ (-(s.re + ((m + 1 : ℕ) : ℝ))))
    have hdiff : ∀ t ∈ Icc x (x + 1), DifferentiableAt ℝ G t := fun t ht ↦
      (hasDerivAt_fwdDiff_real_cpow s b m t (by linarith [ht.1])).differentiableAt
    have hbound : ∀ t ∈ Icc x (x + 1), ‖deriv G t‖ ≤ C := fun t ht ↦ by
      have ht0 : 0 ≤ t := hx.trans ht.1
      have hd := (hasDerivAt_fwdDiff_real_cpow s b m t (by linarith)).deriv
      rw [hd, norm_mul, norm_neg]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
      have ih := norm_fwdDiff_real_cpow_le b hb m (s + 1) hs1 t ht0
      refine ih.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hxb : 0 < x + b.re := by linarith
      have htx : x + b.re ≤ t + b.re := by linarith [ht.1]
      have hexp : 0 ≤ s.re + ((m + 1 : ℕ) : ℝ) := hs
      rw [show -((s + 1).re + (m : ℝ)) = -(s.re + ((m + 1 : ℕ) : ℝ)) by simp; ring]
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hxb.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hxb _) (Real.rpow_le_rpow hxb.le htx hexp)
    have hmvt := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_deriv_le hdiff hbound
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    have hmvt' : ‖((fwdDiff (1 : ℝ))^[m + 1] (fun u : ℝ ↦ ((u : ℂ) + b) ^ (-s))) x‖ ≤ C := by
      simpa [G, Function.iterate_succ_apply', fwdDiff] using hmvt
    refine hmvt'.trans_eq ?_
    have hprod : ‖s‖ * ∏ j ∈ Finset.range m, ‖(s + 1) + j‖ =
        ∏ j ∈ Finset.range (m + 1), ‖s + j‖ := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring_nf
    dsimp [C]
    rw [← mul_assoc, ← mul_assoc, hprod]
    simp only [add_zero, Nat.cast_add, Nat.cast_one]

private lemma norm_fwdDiff_nat_cpow_le {b : ℂ} (hb : 0 < b.re) {m : ℕ} {s : ℂ}
    (hs : 0 ≤ s.re + (m : ℝ)) (n : ℕ) :
    ‖((fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n‖ ≤
      (∏ j ∈ Finset.range m, ‖s + j‖) * Real.exp (π * |(s + m).im|) *
        ((n : ℝ) + b.re) ^ (-(s.re + m)) := by
  have hbridge := fwdDiff_nat_eq_fwdDiff_real (fun u : ℝ ↦ ((u : ℂ) + b) ^ (-s)) m n
  simp only [ofReal_natCast] at hbridge
  rw [hbridge]
  exact norm_fwdDiff_real_cpow_le b hb m s hs (n : ℝ) n.cast_nonneg

end ForwardDiffBounds

section AbelTransform

/-- The $m$-step Abel–Euler forward-difference transform of
$\sum_{n=0}^{\infty} z^n (n + b)^{-s}$. -/
noncomputable def hurwitzLerchAbel (m : ℕ) (z s b : ℂ) : ℂ :=
  ∑ k ∈ Finset.range m,
    z ^ k / (1 - z) ^ (k + 1) *
      ((fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-s))) 0 +
  (z / (1 - z)) ^ m *
    ∑' n : ℕ, z ^ n * ((fwdDiff (1 : ℕ))^[m] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-s))) n

/-- Definitional unfolding of `Complex.hurwitzLerchAbel`. -/
theorem hurwitzLerchAbel_def (m : ℕ) (z s b : ℂ) :
    hurwitzLerchAbel m z s b =
      ∑ k ∈ Finset.range m,
        z ^ k / (1 - z) ^ (k + 1) *
          ((fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-s))) 0 +
      (z / (1 - z)) ^ m *
        ∑' n : ℕ, z ^ n * ((fwdDiff (1 : ℕ))^[m] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-s))) n := by
  rw [hurwitzLerchAbel]

/-- Zero-step evaluation of `Complex.hurwitzLerchAbel`. -/
@[simp, grind =]
theorem hurwitzLerchAbel_zero (z s b : ℂ) :
    hurwitzLerchAbel 0 z s b = ∑' n : ℕ, z ^ n * ((n : ℂ) + b) ^ (-s) := by
  simp [hurwitzLerchAbel_def]

private lemma summable_add_re_rpow {β : ℝ} (hβ : 0 < β) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + β) ^ (-σ) := by
  have hbase : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ σ :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.mpr hσ)
  refine (summable_nat_add_iff 1).1 (hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_)
  have hn_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + β := by linarith
  rw [Real.rpow_neg (by positivity), one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos σ)
    (Real.rpow_le_rpow hn_pos.le hn_le (zero_lt_one.trans hσ).le)

private lemma summable_hurwitzLerchAbel_term_of_norm_le_one {z s b : ℂ} (hz : ‖z‖ ≤ 1)
    (hb : 0 < b.re) {m : ℕ} (hs : 1 - (m : ℝ) < s.re) :
    Summable fun n : ℕ ↦
      z ^ n * ((fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n := by
  refine Summable.of_norm ?_
  have hbase := (summable_add_re_rpow hb (show 1 < s.re + (m : ℝ) by linarith)).mul_left
    ((∏ j ∈ Finset.range m, ‖s + j‖) * Real.exp (π * |(s + m).im|))
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖z‖ ^ n * ‖((fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n‖
      ≤ 1 * ‖((fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _)
    _ ≤ (∏ j ∈ Finset.range m, ‖s + j‖) * Real.exp (π * |(s + m).im|) *
          ((n : ℝ) + b.re) ^ (-(s.re + m)) := by
        rw [one_mul]
        exact norm_fwdDiff_nat_cpow_le hb (by linarith) n

private lemma summable_hurwitzLerchAbel_term_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ)
    {b : ℂ} (hb : 0 < b.re) :
    ∀ m : ℕ, Summable fun n : ℕ ↦
      z ^ n * ((fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n
  | 0 => by
    have h := summable_hurwitzLerchTerm_of_norm_lt_one hz s
      (forall_natCast_add_ne_zero_of_re_pos hb)
    refine h.congr fun n ↦ ?_
    simp [div_eq_mul_inv, ← cpow_neg]
  | m + 1 => by
    have ih := summable_hurwitzLerchAbel_term_of_norm_lt_one hz s hb m
    have hshift : Summable fun n : ℕ ↦
        z ^ n * ((fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) (n + 1) := by
      by_cases hz0 : z = 0
      · subst hz0
        refine summable_of_ne_finset_zero (s := Finset.range 1) fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by simp at hn; omega
        simp [zero_pow hn0]
      · have h1 := ((summable_nat_add_iff 1).2 ih).mul_left z⁻¹
        refine h1.congr fun n ↦ ?_
        rw [pow_succ', mul_assoc, inv_mul_cancel_left₀ hz0]
    refine (hshift.sub ih).congr fun n ↦ ?_
    simp only [Function.iterate_succ_apply', fwdDiff, mul_sub]

private lemma hurwitzLerchAbel_succ {z s b : ℂ} (hz1 : z ≠ 1) (m : ℕ)
    (hsum : Summable fun n : ℕ ↦
      z ^ n * ((fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n) :
    hurwitzLerchAbel (m + 1) z s b = hurwitzLerchAbel m z s b := by
  let g : ℕ → ℂ := (fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))
  have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hshift : Summable fun n : ℕ ↦ z ^ (n + 1) * g (n + 1) := (summable_nat_add_iff 1).2 hsum
  have hsplit : (∑' n : ℕ, z ^ n * g n) = g 0 + ∑' n : ℕ, z ^ (n + 1) * g (n + 1) := by
    simpa [g] using hsum.tsum_eq_zero_add
  have hdiff : z * (∑' n : ℕ, z ^ n * (g (n + 1) - g n)) =
      (1 - z) * (∑' n : ℕ, z ^ n * g n) - g 0 := by
    rw [← tsum_mul_left]
    have hcongr : (∑' n : ℕ, z * (z ^ n * (g (n + 1) - g n))) =
        ∑' n : ℕ, (z ^ (n + 1) * g (n + 1) - z * (z ^ n * g n)) :=
      tsum_congr fun n ↦ by rw [pow_succ']; ring
    rw [hcongr, hshift.tsum_sub (hsum.mul_left z), tsum_mul_left]
    linear_combination -hsplit
  have hstep : (∑' n : ℕ, z ^ n * g n) =
      1 / (1 - z) * g 0 + (z / (1 - z)) * (∑' n : ℕ, z ^ n * (g (n + 1) - g n)) := by
    apply eq_of_sub_eq_zero
    apply mul_left_cancel₀ hz1'
    rw [mul_zero]
    field_simp [hz1']
    linear_combination -hdiff
  rw [hurwitzLerchAbel_def, hurwitzLerchAbel_def, Finset.sum_range_succ, add_assoc]
  congr 1
  have hstep' : (∑' n : ℕ, z ^ n * g n) = 1 / (1 - z) * g 0 +
      (z / (1 - z)) * ∑' n : ℕ, z ^ n *
        ((fwdDiff (1 : ℕ))^[m + 1] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n := by
    simpa only [Function.iterate_succ_apply', fwdDiff] using hstep
  rw [hstep', mul_add, ← mul_assoc, ← mul_assoc, ← pow_succ]
  congr 1
  rw [div_pow, one_div]
  field_simp [hz1']
  ring

private lemma hurwitzLerchAbel_eq_of_le {z s b : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (hb : 0 < b.re)
    {m M : ℕ} (hm : 1 - (m : ℝ) < s.re) (hM : m ≤ M) :
    hurwitzLerchAbel M z s b = hurwitzLerchAbel m z s b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction d with
  | zero => simp
  | succ d ih =>
    have hm1 : 1 - ((m + d : ℕ) : ℝ) < s.re := by
      have : (m : ℝ) ≤ ((m + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m d
      linarith
    rw [← add_assoc,
      hurwitzLerchAbel_succ hz1 (m + d)
        (summable_hurwitzLerchAbel_term_of_norm_le_one hz hb hm1)]
    exact ih (Nat.le_add_right m d)

private lemma differentiable_fwdDiff_cpow {b : ℂ} (hb : 0 < b.re) (k n : ℕ) :
    Differentiable ℂ
      (fun s : ℂ ↦ ((fwdDiff (1 : ℕ))^[k] (fun j : ℕ ↦ ((j : ℂ) + b) ^ (-s))) n) := by
  induction k generalizing n with
  | zero =>
    simpa using (differentiable_id.neg.const_cpow
      (.inl (forall_natCast_add_ne_zero_of_re_pos hb n)))
  | succ k ih =>
    have hrew : (fun s : ℂ ↦ ((fwdDiff (1 : ℕ))^[k + 1] (fun j : ℕ ↦ ((j : ℂ) + b) ^ (-s))) n) =
        fun s : ℂ ↦ ((fwdDiff (1 : ℕ))^[k] (fun j : ℕ ↦ ((j : ℂ) + b) ^ (-s))) (n + 1) -
          ((fwdDiff (1 : ℕ))^[k] (fun j : ℕ ↦ ((j : ℂ) + b) ^ (-s))) n := by
      ext s; simp [Function.iterate_succ_apply', fwdDiff]
    rw [hrew]
    exact (ih (n + 1)).sub (ih n)

private lemma isOpen_rectSet (σ₀ σ₁ B : ℝ) :
    IsOpen {s : ℂ | σ₀ < s.re ∧ s.re < σ₁ ∧ |s.im| < B} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))

private lemma prod_range_norm_add_le (s : ℂ) {R : ℝ} (hR : ‖s‖ ≤ R) :
    ∀ M : ℕ, ∏ j ∈ Finset.range M, ‖s + j‖ ≤ (R + (M : ℝ)) ^ M
  | 0 => by simp
  | M + 1 => by
    have hR0 : 0 ≤ R + (M : ℝ) := add_nonneg ((norm_nonneg s).trans hR) M.cast_nonneg
    have hRM : R + (M : ℝ) ≤ R + ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have ih := (prod_range_norm_add_le s hR M).trans (pow_le_pow_left₀ hR0 hRM M)
    have hlast : ‖s + (M : ℂ)‖ ≤ R + ((M + 1 : ℕ) : ℝ) := by
      calc ‖s + (M : ℂ)‖ ≤ ‖s‖ + ‖(M : ℂ)‖ := norm_add_le _ _
        _ = ‖s‖ + (M : ℝ) := by rw [norm_natCast]
        _ ≤ R + ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih hlast (norm_nonneg _) (pow_nonneg (hR0.trans hRM) M)

private lemma differentiableOn_hurwitzLerchAbel {z b : ℂ} (hz : ‖z‖ ≤ 1)
    (hb : 0 < b.re) (M : ℕ) :
    DifferentiableOn ℂ (fun s ↦ hurwitzLerchAbel M z s b) {s : ℂ | 1 - (M : ℝ) < s.re} := by
  intro s₀ hs₀
  have hs₀' : 1 - (M : ℝ) < s₀.re := hs₀
  let σ₀ : ℝ := (1 - (M : ℝ) + s₀.re) / 2
  let σ₁ : ℝ := s₀.re + 1
  let B : ℝ := |s₀.im| + 1
  let V : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s.re < σ₁ ∧ |s.im| < B}
  have hV_open : IsOpen V := isOpen_rectSet σ₀ σ₁ B
  have hs₀V : s₀ ∈ V :=
    ⟨by dsimp [σ₀]; linarith, by dsimp [σ₁]; linarith, by dsimp [B]; linarith⟩
  have hσ₀ : 1 < σ₀ + (M : ℝ) := by dsimp [σ₀]; linarith
  have hσ₁ : 1 < σ₁ + (M : ℝ) := by dsimp [σ₁]; linarith
  let R : ℝ := max |σ₀| |σ₁| + B
  let C : ℝ := (R + (M : ℝ)) ^ M * Real.exp (π * B)
  let u : ℕ → ℝ := fun n ↦
    C * max (((n : ℝ) + b.re) ^ (-(σ₀ + M))) (((n : ℝ) + b.re) ^ (-(σ₁ + M)))
  have hu : Summable u :=
    (Summable.of_nonneg_of_le
      (fun n ↦ le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
      (fun n ↦ max_le_add_of_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _))
      ((summable_add_re_rpow hb hσ₀).add (summable_add_re_rpow hb hσ₁))).mul_left C
  let F : ℕ → ℂ → ℂ := fun n s ↦
    z ^ n * ((fwdDiff (1 : ℕ))^[M] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) V := fun n ↦
    ((differentiable_const _).mul (differentiable_fwdDiff_cpow hb M n)).differentiableOn
  have hbound : ∀ (n : ℕ) (s : ℂ), s ∈ V → ‖F n s‖ ≤ u n := fun n s hsV ↦ by
    have hsnorm : ‖s‖ ≤ R := by
      have hre : |s.re| ≤ max |σ₀| |σ₁| := by
        rcases le_or_gt 0 s.re with h0 | h0
        · rw [abs_of_nonneg h0]
          exact le_trans hsV.2.1.le ((le_abs_self _).trans (le_max_right _ _))
        · rw [abs_of_neg h0]
          exact le_trans (by linarith [hsV.1]) ((neg_le_abs _).trans (le_max_left _ _))
      exact (norm_le_abs_re_add_abs_im s).trans (add_le_add hre hsV.2.2.le)
    have hprod : ∏ j ∈ Finset.range M, ‖s + j‖ ≤ (R + (M : ℝ)) ^ M :=
      prod_range_norm_add_le s hsnorm M
    have hexp : Real.exp (π * |(s + M).im|) ≤ Real.exp (π * B) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      simpa using hsV.2.2.le
    have hrpow : ((n : ℝ) + b.re) ^ (-(s.re + M)) ≤
        max (((n : ℝ) + b.re) ^ (-(σ₀ + M))) (((n : ℝ) + b.re) ^ (-(σ₁ + M))) := by
      rcases le_or_gt 1 ((n : ℝ) + b.re) with hge1 | hlt1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hsV.1]))
          (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1.le
          (by linarith [hsV.2.1])) (le_max_right _ _)
    have hR0 : 0 ≤ R := add_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
      (by dsimp [B]; positivity)
    have hnormF := norm_fwdDiff_nat_cpow_le hb (s := s) (by linarith [hsV.1, hσ₀]) n
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ n * ‖((fwdDiff (1 : ℕ))^[M] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n‖
        ≤ 1 * ‖((fwdDiff (1 : ℕ))^[M] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _)
      _ ≤ (∏ j ∈ Finset.range M, ‖s + j‖) * Real.exp (π * |(s + M).im|) *
            ((n : ℝ) + b.re) ^ (-(s.re + M)) := by rw [one_mul]; exact hnormF
      _ ≤ C * max (((n : ℝ) + b.re) ^ (-(σ₀ + M))) (((n : ℝ) + b.re) ^ (-(σ₁ + M))) :=
          mul_le_mul (mul_le_mul hprod hexp (Real.exp_pos _).le (by positivity))
            hrpow (Real.rpow_nonneg (by positivity) _) (by positivity)
  have htsum_diff : DifferentiableOn ℂ
      (fun s ↦ ∑' n : ℕ, z ^ n *
        ((fwdDiff (1 : ℕ))^[M] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n)
      V := differentiableOn_tsum_of_summable_norm hu hF_diff hV_open hbound
  have hfin_diff : Differentiable ℂ (fun s : ℂ ↦ ∑ k ∈ Finset.range M,
      z ^ k / (1 - z) ^ (k + 1) *
        ((fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-s))) 0) :=
    Differentiable.fun_sum fun k _ ↦
      (differentiable_const _).mul (differentiable_fwdDiff_cpow hb k 0)
  have hfull : DifferentiableOn ℂ (fun s ↦ hurwitzLerchAbel M z s b) V := by
    have hfun : (fun s ↦ hurwitzLerchAbel M z s b) =
        fun s ↦ (∑ k ∈ Finset.range M, z ^ k / (1 - z) ^ (k + 1) *
          ((fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-s))) 0) +
          (z / (1 - z)) ^ M * ∑' n : ℕ, z ^ n *
            ((fwdDiff (1 : ℕ))^[M] (fun k : ℕ ↦ ((k : ℂ) + b) ^ (-s))) n := by
      ext s; exact hurwitzLerchAbel_def M z s b
    rw [hfun]
    exact hfin_diff.differentiableOn.add ((differentiableOn_const _).mul htsum_diff)
  exact (hfull.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

end AbelTransform

section HurwitzLerchCont

/-- Analytic continuation in $s \in \mathbb{C}$ of the Hurwitz–Lerch zeta function
$\Phi(z, s, a)$ to $\|z\| < 1$ and the punctured closed unit disk $\|z\| \le 1$, $z \neq 1$,
returning `0` at poles $a \in \{0, -1, -2, \dots\}$ or outside the domain. -/
noncomputable def hurwitzLerchCont (z s a : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if ‖z‖ < 1 then hurwitzLerchZeta z s a
  else if ‖z‖ = 1 ∧ z ≠ 1 ∧ ∀ n : ℕ, (n : ℂ) + a ≠ 0 then
    let K : ℕ := if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1
    let m : ℕ := Nat.floor (max 0 (2 - s.re)) + 1
    ∑ r ∈ Finset.range K, z ^ r / ((r : ℂ) + a) ^ s +
      z ^ K * hurwitzLerchAbel m z s (a + (K : ℂ))
  else 0

/-- Definitional unfolding of `Complex.hurwitzLerchCont`. -/
theorem hurwitzLerchCont_def (z s a : ℂ) :
    hurwitzLerchCont z s a =
      let _ := Classical.propDecidable
      if ‖z‖ < 1 then hurwitzLerchZeta z s a
      else if ‖z‖ = 1 ∧ z ≠ 1 ∧ ∀ n : ℕ, (n : ℂ) + a ≠ 0 then
        let K : ℕ := if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1
        let m : ℕ := Nat.floor (max 0 (2 - s.re)) + 1
        ∑ r ∈ Finset.range K, z ^ r / ((r : ℂ) + a) ^ s +
          z ^ K * hurwitzLerchAbel m z s (a + (K : ℂ))
      else 0 := by
  rw [hurwitzLerchCont]

private lemma hurwitzLerchCont_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (s : ℂ)
    {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    hurwitzLerchCont z s a =
      ∑ r ∈ Finset.range (if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1),
        z ^ r / ((r : ℂ) + a) ^ s +
      z ^ (if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1) *
        hurwitzLerchAbel (Nat.floor (max 0 (2 - s.re)) + 1) z s
          (a + ((if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1 : ℕ) : ℂ)) := by
  rw [hurwitzLerchCont_def]
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by linarith)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hz, hz1, ha⟩)]

/-- Pole guard: `hurwitzLerchCont z s a = 0` whenever $(n : \mathbb{C}) + a = 0$ for some $n$. -/
@[simp, grind =]
theorem hurwitzLerchCont_of_exists_add_eq_zero (z s : ℂ) {a : ℂ}
    (ha : ∃ n : ℕ, (n : ℂ) + a = 0) : hurwitzLerchCont z s a = 0 := by
  rw [hurwitzLerchCont_def]
  dsimp only
  by_cases hz : ‖z‖ < 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
    exact hurwitzLerchZeta_of_exists_add_eq_zero z s ha
  · have hcond : ¬ (‖z‖ = 1 ∧ z ≠ 1 ∧ ∀ n : ℕ, (n : ℂ) + a ≠ 0) := fun h ↦ by
      rcases ha with ⟨n, hn⟩
      exact h.2.2 n hn
    rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
      ite_eq_right_of_eq_false _ _ (eq_false hcond)]

/-- Pole guard at $a = 0$: `hurwitzLerchCont z s 0 = 0`. -/
@[grind =]
theorem hurwitzLerchCont_zero_right (z s : ℂ) : hurwitzLerchCont z s 0 = 0 :=
  hurwitzLerchCont_of_exists_add_eq_zero z s ⟨0, by simp⟩

/-- Pole guard at $a = -m$ ($m \in \mathbb{N}$): `hurwitzLerchCont z s (-m) = 0`. -/
@[simp, grind =]
theorem hurwitzLerchCont_neg_natCast_right (z s : ℂ) (m : ℕ) :
    hurwitzLerchCont z s (-(m : ℂ)) = 0 :=
  hurwitzLerchCont_of_exists_add_eq_zero z s ⟨m, add_neg_cancel (m : ℂ)⟩

/-- Boundary guard at $z = 1$: `hurwitzLerchCont 1 s a = 0`. -/
@[simp, grind =]
theorem hurwitzLerchCont_one_left (s a : ℂ) : hurwitzLerchCont 1 s a = 0 := by
  rw [hurwitzLerchCont_def]
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
    ite_eq_right_of_eq_false _ _ (eq_false (by simp))]

private lemma shift_re_pos (a : ℂ) :
    0 < (a + ((if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1 : ℕ) : ℂ)).re := by
  split_ifs with ha
  · simp [ha]
  · push Not at ha
    have hfl := Nat.lt_floor_add_one (1 - a.re)
    simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]
    linarith

private lemma m_spec (s : ℂ) :
    1 - ((Nat.floor (max 0 (2 - s.re)) + 1 : ℕ) : ℝ) < s.re := by
  have hfl := Nat.lt_floor_add_one (max 0 (2 - s.re))
  have hmax : 2 - s.re ≤ max 0 (2 - s.re) := le_max_right _ _
  push_cast
  linarith

/-- On the open unit disk $\|z\| < 1$, `Complex.hurwitzLerchCont` agrees with
`hurwitzLerchZeta`. -/
theorem hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s a : ℂ) :
    hurwitzLerchCont z s a = hurwitzLerchZeta z s a := by
  rw [hurwitzLerchCont_def]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]

private lemma hurwitzLerchZeta_add_nat_right {z s a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (hconv : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re)) :
    ∀ K : ℕ, hurwitzLerchZeta z s a =
      ∑ r ∈ Finset.range K, z ^ r / ((r : ℂ) + a) ^ s +
        z ^ K * hurwitzLerchZeta z s (a + (K : ℂ))
  | 0 => by simp
  | K + 1 => by
    rw [hurwitzLerchZeta_add_nat_right ha hconv K, Finset.sum_range_succ, add_assoc]
    congr 1
    have haK : ∀ n : ℕ, (n : ℂ) + (a + (K : ℂ)) ≠ 0 := fun n ↦ by
      simpa [Nat.cast_add, add_assoc, add_comm (K : ℂ) a] using ha (n + K)
    rw [hurwitzLerchZeta_add_one_right haK hconv, mul_add, pow_succ, mul_assoc]
    congr 1
    · rw [mul_one_div, add_comm (K : ℂ) a]
    · rw [Nat.cast_add, Nat.cast_one, add_assoc]

/-- On the punctured closed unit disk $\|z\| \le 1$, $z \neq 1$, in the half-plane
$\mathrm{Re}(s) > 1$ and away from $a \in \{0, -1, -2, \dots\}$, `Complex.hurwitzLerchCont`
agrees with `hurwitzLerchZeta`. -/
theorem hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re {z s a : ℂ} (hz : ‖z‖ ≤ 1)
    (hz1 : z ≠ 1) (hs : 1 < s.re) (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    hurwitzLerchCont z s a = hurwitzLerchZeta z s a := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one hlt s a
  · rw [hurwitzLerchCont_of_norm_eq_one heq hz1 s ha]
    set K : ℕ := if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1
    set m : ℕ := Nat.floor (max 0 (2 - s.re)) + 1
    have hb : 0 < (a + (K : ℂ)).re := shift_re_pos a
    have habel : hurwitzLerchAbel m z s (a + (K : ℂ)) = hurwitzLerchZeta z s (a + (K : ℂ)) := by
      rw [hurwitzLerchAbel_eq_of_le hz hz1 hb (by linarith : 1 - (0 : ℕ) < s.re) (Nat.zero_le m),
        hurwitzLerchAbel_zero,
        hurwitzLerchZeta_of_forall_add_ne_zero z s (forall_natCast_add_ne_zero_of_re_pos hb)]
      refine tsum_congr fun n ↦ ?_
      rw [cpow_neg, div_eq_mul_inv]
    rw [habel, ← hurwitzLerchZeta_add_nat_right ha (.inr ⟨hz, hs⟩) K]

private lemma differentiable_hurwitzLerchZeta_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) : Differentiable ℂ (fun s ↦ hurwitzLerchZeta z s a) := by
  intro s₀
  let R : ℝ := ‖s₀‖ + 1
  let U : Set ℂ := Metric.ball 0 R
  have hU : IsOpen U := Metric.isOpen_ball
  have hs₀U : s₀ ∈ U := by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (‖a‖ + 1))
  obtain ⟨k, hk⟩ := exists_nat_ge R
  have hu : Summable fun n : ℕ ↦ ‖z‖ ^ n * Real.exp (π * R) *
      max (‖(n : ℂ) + a‖ ^ (k : ℝ)) (‖(n : ℂ) + a‖ ^ (-(k : ℝ))) := by
    have hnz : ‖‖z‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg z)]
    have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ k * ‖z‖ ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one k hnz
    have hgeom := ((summable_nat_add_iff N₀).mpr hbase).mul_left
      (Real.exp (π * R) * (2 : ℝ) ^ k)
    refine (summable_nat_add_iff N₀).mp (hgeom.of_nonneg_of_le (fun _ ↦ ?_) fun m ↦ ?_)
    · exact mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z) _) (Real.exp_pos _).le)
        (le_trans (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _))
    · have hnN : (N₀ : ℝ) ≤ ((m + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ m
      have htri1 : ((m + N₀ : ℕ) : ℝ) ≤ ‖((m + N₀ : ℕ) : ℂ) + a‖ + ‖a‖ :=
        (by rw [add_neg_cancel_right, norm_natCast] :
          ((m + N₀ : ℕ) : ℝ) = ‖(((m + N₀ : ℕ) : ℂ) + a) + (-a)‖).trans_le
          ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
      have htri2 : ‖((m + N₀ : ℕ) : ℂ) + a‖ ≤ ((m + N₀ : ℕ) : ℝ) + ‖a‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_natCast])
      have h1 : 1 ≤ ‖((m + N₀ : ℕ) : ℂ) + a‖ := by linarith
      have htwo : ‖((m + N₀ : ℕ) : ℂ) + a‖ ≤ 2 * ((m + N₀ : ℕ) : ℝ) := by linarith
      have hmax : max (‖((m + N₀ : ℕ) : ℂ) + a‖ ^ (k : ℝ))
          (‖((m + N₀ : ℕ) : ℂ) + a‖ ^ (-(k : ℝ))) = ‖((m + N₀ : ℕ) : ℂ) + a‖ ^ (k : ℝ) :=
        max_eq_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [k.cast_nonneg (α := ℝ)]))
      rw [hmax, Real.rpow_natCast]
      have hpow : ‖((m + N₀ : ℕ) : ℂ) + a‖ ^ k ≤ (2 : ℝ) ^ k * ((m + N₀ : ℕ) : ℝ) ^ k :=
        (pow_le_pow_left₀ (norm_nonneg _) htwo k).trans_eq (mul_pow _ _ _)
      calc ‖z‖ ^ (m + N₀) * Real.exp (π * R) * ‖((m + N₀ : ℕ) : ℂ) + a‖ ^ k
          ≤ ‖z‖ ^ (m + N₀) * Real.exp (π * R) * ((2 : ℝ) ^ k * ((m + N₀ : ℕ) : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg (norm_nonneg z) _)
              (Real.exp_pos _).le)
        _ = Real.exp (π * R) * (2 : ℝ) ^ k * (((m + N₀ : ℕ) : ℝ) ^ k * ‖z‖ ^ (m + N₀)) := by ring
  let F : ℕ → ℂ → ℂ := fun n s ↦ z ^ n / ((n : ℂ) + a) ^ s
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n ↦ by
    have h1 : Differentiable ℂ fun s : ℂ ↦ z ^ n * ((n : ℂ) + a) ^ (-s) :=
      (differentiable_const _).mul (differentiable_id.neg.const_cpow (.inl (ha n)))
    refine h1.differentiableOn.congr fun s _ ↦ ?_
    simp [F, div_eq_mul_inv, cpow_neg]
  have hbound : ∀ (n : ℕ) (s : ℂ), s ∈ U →
      ‖F n s‖ ≤ ‖z‖ ^ n * Real.exp (π * R) *
        max (‖(n : ℂ) + a‖ ^ (k : ℝ)) (‖(n : ℂ) + a‖ ^ (-(k : ℝ))) := fun n s hsU ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hsU
    have hre : |s.re| ≤ (k : ℝ) := (abs_re_le_norm s).trans (hsU.le.trans hk)
    have him : |s.im| ≤ R := (abs_im_le_norm s).trans hsU.le
    have h0 : 0 < ‖(n : ℂ) + a‖ := norm_pos_iff.mpr (ha n)
    have hrpow : ‖(n : ℂ) + a‖ ^ (-s.re) ≤
        max (‖(n : ℂ) + a‖ ^ (k : ℝ)) (‖(n : ℂ) + a‖ ^ (-(k : ℝ))) := by
      rcases le_or_gt 1 ‖(n : ℂ) + a‖ with hge1 | hlt1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [(abs_le.mp hre).1]))
          (le_max_left _ _)
      · exact le_trans
          (Real.rpow_le_rpow_of_exponent_ge h0 hlt1.le (by linarith [(abs_le.mp hre).2]))
          (le_max_right _ _)
    have hexp : Real.exp (π * |s.im|) ≤ Real.exp (π * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him Real.pi_pos.le)
    have hterm : ‖1 / ((n : ℂ) + a) ^ s‖ ≤ Real.exp (π * |s.im|) * ‖(n : ℂ) + a‖ ^ (-s.re) := by
      rw [one_div, ← cpow_neg, norm_cpow_of_ne_zero (ha n) (-s), neg_re, neg_im, mul_neg,
        Real.exp_neg, div_inv_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (Real.rpow_nonneg (norm_nonneg _) _)
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)))
    dsimp [F]
    rw [div_eq_inv_mul, ← one_div, norm_mul, norm_pow]
    calc ‖1 / ((n : ℂ) + a) ^ s‖ * ‖z‖ ^ n
        ≤ (Real.exp (π * |s.im|) * ‖(n : ℂ) + a‖ ^ (-s.re)) * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right hterm (pow_nonneg (norm_nonneg z) _)
      _ ≤ (Real.exp (π * R) * max (‖(n : ℂ) + a‖ ^ (k : ℝ)) (‖(n : ℂ) + a‖ ^ (-(k : ℝ)))) *
            ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul hexp hrpow (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.exp_pos _).le) (pow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ n * Real.exp (π * R) *
            max (‖(n : ℂ) + a‖ ^ (k : ℝ)) (‖(n : ℂ) + a‖ ^ (-(k : ℝ))) := by ring
  have hdiffU : DifferentiableOn ℂ (fun s ↦ hurwitzLerchZeta z s a) U :=
    (differentiableOn_tsum_of_summable_norm hu hF_diff hU hbound).congr fun s _ ↦
      hurwitzLerchZeta_of_forall_add_ne_zero z s ha
  exact hdiffU.differentiableAt (hU.mem_nhds hs₀U)

/-- Entire holomorphy of $s \mapsto \Phi(z, s, a)$ (`Complex.hurwitzLerchCont`) for all
$\|z\| < 1$ or $\|z\| \le 1, z \neq 1$ away from the poles $a \in \{0, -1, -2, \dots\}$. -/
theorem differentiable_hurwitzLerchCont {z a : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ z ≠ 1))
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) : Differentiable ℂ (fun s ↦ hurwitzLerchCont z s a) := by
  by_cases hlt : ‖z‖ < 1
  · have hfun : (fun s ↦ hurwitzLerchCont z s a) = fun s ↦ hurwitzLerchZeta z s a :=
      funext fun s ↦ hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one hlt s a
    rw [hfun]
    exact differentiable_hurwitzLerchZeta_of_norm_lt_one hlt ha
  · have hz' : ‖z‖ = 1 ∧ z ≠ 1 := by
      rcases hz with h | ⟨hle, hne⟩
      · exact False.elim (hlt h)
      · exact ⟨le_antisymm hle (not_lt.mp hlt), hne⟩
    intro s₀
    let σ₀ : ℝ := s₀.re - 1
    let M : ℕ := Nat.floor (max 0 (2 - σ₀)) + 1
    let K : ℕ := if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1
    let V : Set ℂ := {s : ℂ | σ₀ < s.re}
    have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hs₀V : s₀ ∈ V := by dsimp [V, σ₀]; linarith
    have hM_σ₀ : 2 - σ₀ < (M : ℝ) := by
      have hfl := Nat.lt_floor_add_one (max 0 (2 - σ₀))
      have hmax : 2 - σ₀ ≤ max 0 (2 - σ₀) := le_max_right _ _
      dsimp [M]; push_cast; linarith
    have hcongr : EqOn (fun s ↦ hurwitzLerchCont z s a)
        (fun s ↦ ∑ r ∈ Finset.range K, z ^ r / ((r : ℂ) + a) ^ s +
          z ^ K * hurwitzLerchAbel M z s (a + (K : ℂ))) V := by
      intro s hs
      have hs_re : σ₀ < s.re := hs
      have hm_le : Nat.floor (max 0 (2 - s.re)) + 1 ≤ M :=
        Nat.add_le_add_right (Nat.floor_mono (max_le_max_left 0 (by linarith))) 1
      dsimp only
      rw [hurwitzLerchCont_of_norm_eq_one hz'.1 hz'.2 s ha]
      change ∑ r ∈ Finset.range K, z ^ r / ((r : ℂ) + a) ^ s +
          z ^ K * hurwitzLerchAbel (Nat.floor (max 0 (2 - s.re)) + 1) z s (a + (K : ℂ)) =
        ∑ r ∈ Finset.range K, z ^ r / ((r : ℂ) + a) ^ s +
          z ^ K * hurwitzLerchAbel M z s (a + (K : ℂ))
      rw [hurwitzLerchAbel_eq_of_le hz'.1.le hz'.2 (shift_re_pos a) (m_spec s) hm_le]
    have hfin : Differentiable ℂ (fun s : ℂ ↦ ∑ r ∈ Finset.range K, z ^ r / ((r : ℂ) + a) ^ s) :=
      Differentiable.fun_sum fun r _ ↦ by
        have h1 : Differentiable ℂ fun s : ℂ ↦ z ^ r * ((r : ℂ) + a) ^ (-s) :=
          (differentiable_const _).mul (differentiable_id.neg.const_cpow (.inl (ha r)))
        have hrew : (fun s : ℂ ↦ z ^ r / ((r : ℂ) + a) ^ s) =
            fun s : ℂ ↦ z ^ r * ((r : ℂ) + a) ^ (-s) := by
          ext s; simp [div_eq_mul_inv, cpow_neg]
        rw [hrew]
        exact h1
    have habel : DifferentiableOn ℂ (fun s ↦ hurwitzLerchAbel M z s (a + (K : ℂ))) V :=
      (differentiableOn_hurwitzLerchAbel hz'.1.le (shift_re_pos a) M).mono
        fun s hs ↦ by rw [Set.mem_ofPred_eq] at hs ⊢; linarith
    have hdiffV : DifferentiableOn ℂ (fun s ↦ hurwitzLerchCont z s a) V :=
      (hfin.differentiableOn.add ((differentiableOn_const _).mul habel)).congr hcongr
    exact hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)

private lemma eq_of_differentiable_of_one_lt_re {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfg : ∀ w : ℂ, 1 < w.re → f w = g w) (s : ℂ) : f s = g s := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hg_an : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : f =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hre : |w.re - 2| < 1 / 2 := by
      simpa using (abs_re_le_norm (w - 2)).trans_lt hw
    exact hfg w (by linarith [(abs_lt.mp hre).1])
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_univ
    (Set.mem_univ _) hfreq (Set.mem_univ s)

/-- Parameter shift identity: $\Phi(z, s, a) = 1 / a^s + z\,\Phi(z, s, a + 1)$ for all
$s \in \mathbb{C}$, $\|z\| < 1$ or $\|z\| \le 1, z \neq 1$, and $a \notin \{0, -1, -2, \dots\}$. -/
theorem hurwitzLerchCont_add_one_right {z s a : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ z ≠ 1))
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    hurwitzLerchCont z s a = 1 / a ^ s + z * hurwitzLerchCont z s (a + 1) := by
  have ha1 : ∀ n : ℕ, (n : ℂ) + (a + 1) ≠ 0 := fun n ↦ by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℂ) a] using ha (n + 1)
  have ha0 : a ≠ 0 := by simpa using ha 0
  have h1a : Differentiable ℂ fun w : ℂ ↦ 1 / a ^ w := by
    have hrew : (fun w : ℂ ↦ 1 / a ^ w) = fun w : ℂ ↦ a ^ (-w) := by
      ext w; simp [div_eq_mul_inv, cpow_neg]
    rw [hrew]
    exact differentiable_id.neg.const_cpow (.inl ha0)
  refine eq_of_differentiable_of_one_lt_re (differentiable_hurwitzLerchCont hz ha)
    (h1a.add ((differentiable_const _).mul (differentiable_hurwitzLerchCont hz ha1)))
    (fun w hwre ↦ ?_) s
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rcases hz with hlt | ⟨hle, hne⟩
  · rw [hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one hlt,
      hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one hlt,
      hurwitzLerchZeta_add_one_right ha (.inl hlt)]
  · rw [hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re hle hne hwre ha,
      hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re hle hne hwre ha1,
      hurwitzLerchZeta_add_one_right ha (.inr ⟨hle, hwre⟩)]

/-- Iterated $K$-step parameter shift identity for `Complex.hurwitzLerchCont`. -/
theorem hurwitzLerchCont_add_nat_right {z s a : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ z ≠ 1))
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    ∀ K : ℕ, hurwitzLerchCont z s a =
      ∑ r ∈ Finset.range K, z ^ r / ((r : ℂ) + a) ^ s +
        z ^ K * hurwitzLerchCont z s (a + (K : ℂ))
  | 0 => by simp
  | K + 1 => by
    rw [hurwitzLerchCont_add_nat_right hz ha K, Finset.sum_range_succ, add_assoc]
    congr 1
    have haK : ∀ n : ℕ, (n : ℂ) + (a + (K : ℂ)) ≠ 0 := fun n ↦ by
      simpa [Nat.cast_add, add_assoc, add_comm (K : ℂ) a] using ha (n + K)
    rw [hurwitzLerchCont_add_one_right hz haK, mul_add, pow_succ, mul_assoc]
    congr 1
    · rw [mul_one_div, add_comm (K : ℂ) a]
    · rw [Nat.cast_add, Nat.cast_one, add_assoc]

/-- Evaluation at weight $s = 0$: $\Phi(z, 0, a) = 1 / (1 - z)$. -/
theorem hurwitzLerchCont_zero_weight {z a : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ z ≠ 1))
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) : hurwitzLerchCont z 0 a = 1 / (1 - z) := by
  by_cases hlt : ‖z‖ < 1
  · rw [hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one hlt,
      hurwitzLerchZeta_of_forall_add_ne_zero z 0 ha]
    have hgeom := (hasSum_geometric_of_norm_lt_one hlt).tsum_eq
    simpa [cpow_zero, one_div] using hgeom
  · have hz' : ‖z‖ = 1 ∧ z ≠ 1 := by
      rcases hz with h | ⟨hle, hne⟩
      · exact False.elim (hlt h)
      · exact ⟨le_antisymm hle (not_lt.mp hlt), hne⟩
    rw [hurwitzLerchCont_of_norm_eq_one hz'.1 hz'.2 0 ha]
    set K : ℕ := if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1
    set m : ℕ := Nat.floor (max 0 (2 - (0 : ℂ).re)) + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    have hfwd : ∀ k : ℕ, 1 ≤ k →
        (fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + (a + (K : ℂ))) ^ (-(0 : ℂ))) =
          fun _ ↦ 0 := by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Function.iterate_add_apply, show (fwdDiff (1 : ℕ))^[1] (fun n : ℕ ↦
          ((n : ℂ) + (a + (K : ℂ))) ^ (-(0 : ℂ))) = fun _ ↦ 0 by
        ext n; simp [fwdDiff]]
      clear hk
      induction j with
      | zero => simp
      | succ j ihj => rw [Function.iterate_succ_apply', ihj]; ext n; simp [fwdDiff]
    have habel : hurwitzLerchAbel m z 0 (a + (K : ℂ)) = 1 / (1 - z) := by
      rw [hurwitzLerchAbel_def, hfwd m hm1]
      simp only [mul_zero, tsum_zero, add_zero]
      have hzero : ∑ k ∈ (Finset.range m).erase 0,
          z ^ k / (1 - z) ^ (k + 1) *
            ((fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + (a + (K : ℂ))) ^ (-(0 : ℂ)))) 0 =
          0 := Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hk)
        rw [hfwd k hk1]; simp
      have hsum_eq : ∑ k ∈ Finset.range m,
          z ^ k / (1 - z) ^ (k + 1) *
            ((fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + (a + (K : ℂ))) ^ (-(0 : ℂ)))) 0 =
          z ^ 0 / (1 - z) ^ (0 + 1) *
            ((fwdDiff (1 : ℕ))^[0] (fun n : ℕ ↦ ((n : ℂ) + (a + (K : ℂ))) ^ (-(0 : ℂ)))) 0 +
          ∑ k ∈ (Finset.range m).erase 0,
            z ^ k / (1 - z) ^ (k + 1) *
              ((fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + (a + (K : ℂ))) ^ (-(0 : ℂ)))) 0 :=
        (Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm1)).symm
      rw [hsum_eq, hzero, add_zero]
      simp
    rw [habel]
    simp only [cpow_zero, div_one]
    rw [geom_sum_eq hz'.2 K]
    have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr hz'.2.symm
    have hzm : z - 1 ≠ 0 := sub_ne_zero.mpr hz'.2
    field_simp [hz1', hzm]
    ring

private lemma neg_one_weight_shift (z a : ℂ) (hz1 : z ≠ 1) :
    ∀ K : ℕ, ∑ r ∈ Finset.range K, z ^ r * ((r : ℂ) + a) +
      z ^ K * ((a + (K : ℂ)) / (1 - z) + z / (1 - z) ^ 2) = a / (1 - z) + z / (1 - z) ^ 2
  | 0 => by simp
  | K + 1 => by
    have ih := neg_one_weight_shift z a hz1 K
    have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    rw [Finset.sum_range_succ, add_assoc]
    calc ∑ r ∈ Finset.range K, z ^ r * ((r : ℂ) + a) +
          (z ^ K * ((K : ℂ) + a) + z ^ (K + 1) * ((a + ((K + 1 : ℕ) : ℂ)) / (1 - z) +
            z / (1 - z) ^ 2))
        = ∑ r ∈ Finset.range K, z ^ r * ((r : ℂ) + a) +
            z ^ K * ((a + (K : ℂ)) / (1 - z) + z / (1 - z) ^ 2) := by
          congr 1
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          field_simp [hz1']
          ring
      _ = a / (1 - z) + z / (1 - z) ^ 2 := ih

/-- Evaluation at weight $s = -1$: $\Phi(z, -1, a) = a / (1 - z) + z / (1 - z)^2$. -/
theorem hurwitzLerchCont_neg_one_weight {z a : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ z ≠ 1))
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    hurwitzLerchCont z (-1) a = a / (1 - z) + z / (1 - z) ^ 2 := by
  by_cases hlt : ‖z‖ < 1
  · rw [hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one hlt,
      hurwitzLerchZeta_of_forall_add_ne_zero z (-1) ha]
    have hgeom : HasSum (fun n : ℕ ↦ z ^ n * a) (a / (1 - z)) := by
      simpa only [mul_comm a _, div_eq_mul_inv] using
        (hasSum_geometric_of_norm_lt_one hlt).mul_left a
    have hpoly : HasSum (fun n : ℕ ↦ (n : ℂ) * z ^ n) (z / (1 - z) ^ 2) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
      have h1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * z ^ (n + 1)) (z / (1 - z) ^ 2) := by
        rw [← polylog_neg_one_eq hlt]
        exact (hasSum_polylog (-1) hlt).congr_fun fun n ↦ by
          simp only [cpow_neg_one, div_inv_eq_mul, mul_comm (z ^ (n + 1))]
          push_cast
          rfl
      exact h1
    have hsum := hgeom.add hpoly
    rw [← hsum.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [cpow_neg_one, div_inv_eq_mul]
    ring
  · have hz' : ‖z‖ = 1 ∧ z ≠ 1 := by
      rcases hz with h | ⟨hle, hne⟩
      · exact False.elim (hlt h)
      · exact ⟨le_antisymm hle (not_lt.mp hlt), hne⟩
    rw [hurwitzLerchCont_of_norm_eq_one hz'.1 hz'.2 (-1) ha]
    set K : ℕ := if 0 < a.re then 0 else Nat.floor (1 - a.re) + 1
    set m : ℕ := Nat.floor (max 0 (2 - (-1 : ℂ).re)) + 1
    have hm2 : 2 ≤ m := by dsimp [m]; norm_num
    let b : ℂ := a + (K : ℂ)
    have h1 : (fwdDiff (1 : ℕ))^[1] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-(-1 : ℂ))) = fun _ ↦ 1 := by
      ext n
      simp only [Function.iterate_one, fwdDiff, neg_neg, cpow_one, Nat.cast_add, Nat.cast_one]
      ring
    have h2 : ∀ k : ℕ, 2 ≤ k →
        (fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-(-1 : ℂ))) = fun _ ↦ 0 := by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Function.iterate_add_apply, Function.iterate_succ_apply', h1]
      have hconst : fwdDiff (1 : ℕ) (fun _ : ℕ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
        ext n; simp [fwdDiff]
      rw [hconst]
      clear hk
      induction j with
      | zero => simp
      | succ j ihj => rw [Function.iterate_succ_apply', ihj]; ext n; simp [fwdDiff]
    have habel : hurwitzLerchAbel m z (-1) b = b / (1 - z) + z / (1 - z) ^ 2 := by
      rw [hurwitzLerchAbel_def, h2 m hm2]
      simp only [mul_zero, tsum_zero, add_zero]
      have h0m : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have h1m : 1 ∈ (Finset.range m).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hm2⟩
      rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h1m]
      have hrest : ∑ k ∈ ((Finset.range m).erase 0).erase 1,
          z ^ k / (1 - z) ^ (k + 1) *
            ((fwdDiff (1 : ℕ))^[k] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-(-1 : ℂ)))) 0 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk1 : k ≠ 1 := Finset.ne_of_mem_erase hk
          have hk0 : k ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          rw [h2 k (by omega)]; simp
      have h1_0 : ((fwdDiff (1 : ℕ))^[1] (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-(-1 : ℂ)))) 0 = 1 :=
        congrFun h1 0
      rw [hrest, add_zero, h1_0]
      simp only [pow_zero, zero_add, pow_one, Function.iterate_zero, id_eq, Nat.cast_zero,
        neg_neg, cpow_one, one_div]
      ring
    change ∑ r ∈ Finset.range K, z ^ r / ((r : ℂ) + a) ^ (-1 : ℂ) +
        z ^ K * hurwitzLerchAbel m z (-1) b = a / (1 - z) + z / (1 - z) ^ 2
    rw [habel]
    simpa only [cpow_neg_one, div_inv_eq_mul] using neg_one_weight_shift z a hz'.2 K

end HurwitzLerchCont

section HurwitzLerchRoot

/-- Root-of-unity Hurwitz decomposition of the Hurwitz–Lerch zeta function for $M \in \mathbb{N}$
and $a \in \mathbb{R}$. -/
noncomputable def hurwitzLerchRoot (M : ℕ) (z s : ℂ) (a : ℝ) : ℂ :=
  (M : ℂ) ^ (-s) * ∑ r ∈ Finset.range M,
    z ^ r * HurwitzZeta.hurwitzZeta ((((r : ℝ) + a) / (M : ℝ) : ℝ) : UnitAddCircle) s

/-- Definitional unfolding of `Complex.hurwitzLerchRoot`. -/
theorem hurwitzLerchRoot_def (M : ℕ) (z s : ℂ) (a : ℝ) :
    hurwitzLerchRoot M z s a =
      (M : ℂ) ^ (-s) * ∑ r ∈ Finset.range M,
        z ^ r * HurwitzZeta.hurwitzZeta ((((r : ℝ) + a) / (M : ℝ) : ℝ) : UnitAddCircle) s := by
  rw [hurwitzLerchRoot]

/-- Evaluation at $M = 0$: `hurwitzLerchRoot 0 z s a = 0`. -/
@[simp, grind =]
theorem hurwitzLerchRoot_zero_left (z s : ℂ) (a : ℝ) : hurwitzLerchRoot 0 z s a = 0 := by
  simp [hurwitzLerchRoot_def]

/-- Entire holomorphy of $s \mapsto \mathrm{hurwitzLerchRoot}\,M\,z\,s\,a$ when $M > 0$,
$z^M = 1$, and $z \neq 1$ (since the poles at $s = 1$ cancel). -/
theorem differentiable_hurwitzLerchRoot {M : ℕ} (hM : 0 < M) {z : ℂ} (hzM : z ^ M = 1)
    (hz1 : z ≠ 1) (a : ℝ) : Differentiable ℂ (fun s ↦ hurwitzLerchRoot M z s a) := by
  have hsum_z : ∑ r ∈ Finset.range M, z ^ r = 0 := by
    rw [geom_sum_eq hz1 M, hzM, sub_self, zero_div]
  have hrew : (fun s : ℂ ↦ hurwitzLerchRoot M z s a) = fun s : ℂ ↦
      (M : ℂ) ^ (-s) * ∑ r ∈ Finset.range M, z ^ r *
        (HurwitzZeta.hurwitzZeta ((((r : ℝ) + a) / (M : ℝ) : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta 0 s) := by
    ext s
    rw [hurwitzLerchRoot_def]
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_z, zero_mul, sub_zero]
  rw [hrew]
  refine (differentiable_id.neg.const_cpow (.inl (by exact_mod_cast hM.ne'))).mul ?_
  refine Differentiable.fun_sum fun r _ ↦ (differentiable_const _).mul ?_
  exact HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ 0

/-- Equality between `Complex.hurwitzLerchRoot` and `Complex.hurwitzLerchCont` for all
$s \in \mathbb{C}$, $M > 0$, $z^M = 1$, $z \neq 1$, and $a \in (0, 1]$. -/
theorem hurwitzLerchRoot_eq_hurwitzLerchCont {M : ℕ} (hM : 0 < M) {z : ℂ} (hzM : z ^ M = 1)
    (hz1 : z ≠ 1) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (s : ℂ) :
    hurwitzLerchRoot M z s a = hurwitzLerchCont z s (a : ℂ) := by
  have hnorm : ‖z‖ = 1 := by
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · have := pow_lt_one₀ (norm_nonneg z) hlt hM.ne'
      rw [← norm_pow, hzM, norm_one] at this
      exact absurd this (lt_irrefl 1)
    · exact heq
    · have := one_lt_pow₀ hgt hM.ne'
      rw [← norm_pow, hzM, norm_one] at this
      exact absurd this (lt_irrefl 1)
  have ha_ne : ∀ n : ℕ, (n : ℂ) + (a : ℂ) ≠ 0 :=
    forall_natCast_add_ne_zero_of_re_pos (by simpa using ha.1)
  refine eq_of_differentiable_of_one_lt_re
    (differentiable_hurwitzLerchRoot hM hzM hz1 a)
    (differentiable_hurwitzLerchCont (.inr ⟨hnorm.le, hz1⟩) ha_ne) (fun w hwre ↦ ?_) s
  rw [hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re hnorm.le hz1 hwre ha_ne]
  have hg := hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re hnorm.le hwre ha_ne
  let e : ℕ × Fin M ≃ ℕ :=
    { toFun := fun p ↦ p.1 * M + p.2.val
      invFun := fun n ↦ (n / M, ⟨n % M, Nat.mod_lt n hM⟩)
      left_inv := fun p ↦ by
        ext
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt p.2.isLt, zero_add]
        · dsimp only
          simp [Nat.mod_eq_of_lt p.2.isLt]
      right_inv := fun n ↦ Nat.div_add_mod' n M }
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hL : ∀ r : Fin M,
      HasSum (fun q : ℕ ↦ z ^ (q * M + r.val) / (((q * M + r.val : ℕ) : ℂ) + (a : ℂ)) ^ w)
        ((M : ℂ) ^ (-w) * (z ^ r.val *
          HurwitzZeta.hurwitzZeta ((((r.val : ℝ) + a) / (M : ℝ) : ℝ) : UnitAddCircle) w)) := by
    intro r
    have hrIcc : ((r.val : ℝ) + a) / (M : ℝ) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [r.val.cast_nonneg (α := ℝ), ha.1]) hM_pos.le,
        (div_le_one hM_pos).mpr ?_⟩
      have hrM : (r.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast r.isLt
      linarith [ha.2]
    have hhz := (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hrIcc hwre).mul_left
      ((M : ℂ) ^ (-w) * z ^ r.val)
    rw [mul_assoc] at hhz
    refine hhz.congr_fun fun q ↦ ?_
    have hmul : (M : ℂ) ^ (-w) * (((q : ℝ) + ((r.val : ℝ) + a) / (M : ℝ) : ℝ) : ℂ) ^ (-w) =
        ((((q * M + r.val : ℕ) : ℂ) + (a : ℂ)) ^ (-w)) := by
      have hreal : (M : ℝ) * ((q : ℝ) + ((r.val : ℝ) + a) / (M : ℝ)) =
          ((q * M + r.val : ℕ) : ℝ) + a := by
        rw [mul_add, mul_div_cancel₀ _ hM_pos.ne']
        push_cast
        ring
      rw [← ofReal_natCast M, ← ofReal_mul_cpow hM_pos.le, ← ofReal_mul, hreal,
        ofReal_add, ofReal_natCast]
    have hzpow : z ^ (q * M + r.val) = z ^ r.val := by
      rw [pow_add, mul_comm q M, pow_mul, hzM, one_pow, one_mul]
    rw [hzpow, div_eq_mul_inv, ← cpow_neg, ← hmul]
    push_cast
    rw [one_div, ← cpow_neg]
    ring
  have hsum_rows := hasSum_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin M))) ↦ hL r
  have hprod_sum : HasSum (fun p : ℕ × Fin M ↦
      z ^ (p.1 * M + p.2.val) / (((p.1 * M + p.2.val : ℕ) : ℂ) + (a : ℂ)) ^ w)
      (hurwitzLerchZeta z w (a : ℂ)) :=
    e.hasSum_iff.mpr hg
  have htsum_eq : hurwitzLerchZeta z w (a : ℂ) =
      ∑' q : ℕ, ∑ r : Fin M,
        z ^ (q * M + r.val) / (((q * M + r.val : ℕ) : ℂ) + (a : ℂ)) ^ w := by
    rw [← hprod_sum.tsum_eq,
      hprod_sum.summable.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
    exact tsum_congr fun q ↦ tsum_fintype _
  rw [htsum_eq, hsum_rows.tsum_eq, hurwitzLerchRoot_def, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]

end HurwitzLerchRoot

section PolylogCont

/-- Analytic continuation of the complex polylogarithm $\mathrm{Li}_s(z) = z\,\Phi(z, s, 1)$
in the weight $s \in \mathbb{C}$ for $\|z\| < 1$ and on the punctured closed unit disk
$\|z\| \le 1$, $z \neq 1$. -/
noncomputable def polylogCont (s z : ℂ) : ℂ := z * hurwitzLerchCont z s 1

/-- Definitional unfolding of `Complex.polylogCont`. -/
theorem polylogCont_def (s z : ℂ) : polylogCont s z = z * hurwitzLerchCont z s 1 := by
  rw [polylogCont]

/-- Evaluation at $z = 0$: `polylogCont s 0 = 0`. -/
@[simp, grind =]
theorem polylogCont_zero (s : ℂ) : polylogCont s 0 = 0 := by
  simp [polylogCont_def]

/-- Entire holomorphy of $s \mapsto \mathrm{polylogCont}\,s\,z$ for $\|z\| < 1$ or
$\|z\| \le 1, z \neq 1$. -/
theorem differentiable_polylogCont {z : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ z ≠ 1)) :
    Differentiable ℂ (fun s ↦ polylogCont s z) :=
  (differentiable_const z).mul
    (differentiable_hurwitzLerchCont hz (forall_natCast_add_ne_zero_of_re_pos zero_lt_one))

/-- On the open unit disk $\|z\| < 1$, `Complex.polylogCont` agrees with `Complex.polylog`. -/
theorem polylogCont_eq_polylog (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    polylogCont s z = polylog s z := by
  rw [polylogCont_def, hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one hz]
  exact (hasSum_polylog_hurwitzLerchZeta hz s).unique (hasSum_polylog s hz)

/-- On the unit circle at $z = e^{2\pi i \alpha}$ with $(\alpha : \mathrm{UnitAddCircle}) \neq 0$,
`Complex.polylogCont` equals `HurwitzZeta.expZeta`. -/
theorem polylogCont_eq_expZeta {α : ℝ} (hα : (α : UnitAddCircle) ≠ 0) (s : ℂ) :
    polylogCont s (exp (2 * π * I * α)) = HurwitzZeta.expZeta (α : UnitAddCircle) s := by
  let z : ℂ := exp (2 * π * I * α)
  have hnorm : ‖z‖ = 1 := by
    dsimp [z]
    rw [show (2 : ℂ) * π * I * α = ((2 * Real.pi * α : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hz1 : z ≠ 1 := by
    intro h
    rcases exp_eq_one_iff.mp h with ⟨k, hk⟩
    have h2pi : (2 : ℂ) * (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hαC : (α : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hk)
    have hαR : α = (k : ℤ) := by exact_mod_cast hαC
    exact hα (by rw [hαR]; simp)
  have ha_ne : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 :=
    forall_natCast_add_ne_zero_of_re_pos zero_lt_one
  refine eq_of_differentiable_of_one_lt_re
    (differentiable_polylogCont (.inr ⟨hnorm.le, hz1⟩))
    (HurwitzZeta.differentiable_expZeta_of_ne_zero hα) (fun w hwre ↦ ?_) s
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hwre; linarith
  rw [polylogCont_def, hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re hnorm.le hz1 hwre ha_ne]
  have hl := (hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re hnorm.le hwre ha_ne).mul_left z
  have hr := (hasSum_nat_add_iff' 1).mpr (HurwitzZeta.hasSum_expZeta_of_one_lt_re α hwre)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_cpow hw0, div_zero, sub_zero] at hr
  refine hl.unique (hr.congr_fun fun n ↦ ?_)
  dsimp [z]
  rw [mul_div_assoc', ← exp_natCast_mul, ← exp_add]
  congr 1
  · congr 1; push_cast; ring
  · push_cast; rfl

/-- Weight-zero evaluation: `polylogCont 0 z = z / (1 - z)` for $\|z\| < 1$ or
$\|z\| \le 1, z \neq 1$. -/
theorem polylogCont_zero_weight {z : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ z ≠ 1)) :
    polylogCont 0 z = z / (1 - z) := by
  rw [polylogCont_def,
    hurwitzLerchCont_zero_weight hz (forall_natCast_add_ne_zero_of_re_pos zero_lt_one),
    mul_one_div]

/-- Weight-minus-one evaluation: `polylogCont (-1) z = z / (1 - z) ^ 2` for $\|z\| < 1$ or
$\|z\| \le 1, z \neq 1$. -/
theorem polylogCont_neg_one {z : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ z ≠ 1)) :
    polylogCont (-1) z = z / (1 - z) ^ 2 := by
  have hz1 : 1 - z ≠ 0 := by
    rcases hz with hlt | ⟨_, hne⟩
    · exact sub_ne_zero.mpr fun h ↦ by subst h; simp at hlt
    · exact sub_ne_zero.mpr hne.symm
  rw [polylogCont_def,
    hurwitzLerchCont_neg_one_weight hz (forall_natCast_add_ne_zero_of_re_pos zero_lt_one)]
  field_simp [hz1]
  ring

/-- Weight-one evaluation: `polylogCont 1 z = -Complex.log (1 - z)` for $\|z\| < 1$ or
$\|z\| \le 1, z \neq 1$. -/
theorem polylogCont_one {z : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ z ≠ 1)) :
    polylogCont 1 z = -log (1 - z) := by
  by_cases hlt : ‖z‖ < 1
  · rw [polylogCont_eq_polylog 1 hlt, polylog_one_eq hlt]
  · have hz' : ‖z‖ = 1 ∧ z ≠ 1 := by
      rcases hz with h | ⟨hle, hne⟩
      · exact False.elim (hlt h)
      · exact ⟨le_antisymm hle (not_lt.mp hlt), hne⟩
    let F : ℕ → ℂ → ℂ := fun n w ↦
      w ^ n * ((fwdDiff (1 : ℕ))^[1] (fun k : ℕ ↦ ((k : ℂ) + 1) ^ (-(1 : ℂ)))) n
    let g : ℂ → ℂ := fun w ↦ w * hurwitzLerchAbel 1 w 1 1
    have hg_eq : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ 1 → polylogCont 1 w = g w := by
      intro w hw hw1
      rw [polylogCont_def]
      congr 1
      by_cases hwlt : ‖w‖ < 1
      · rw [hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one hwlt,
          hurwitzLerchZeta_of_forall_add_ne_zero w 1
            (forall_natCast_add_ne_zero_of_re_pos zero_lt_one)]
        have h0 := hurwitzLerchAbel_succ hw1 0
          (summable_hurwitzLerchAbel_term_of_norm_lt_one hwlt 1 (b := 1) (by simp) 0)
        rw [hurwitzLerchAbel_zero, zero_add] at h0
        rw [h0]
        refine tsum_congr fun n ↦ ?_
        simp [div_eq_mul_inv, cpow_neg_one]
      · have hw_eq : ‖w‖ = 1 := le_antisymm hw (not_lt.mp hwlt)
        rw [hurwitzLerchCont_of_norm_eq_one hw_eq hw1 1
          (forall_natCast_add_ne_zero_of_re_pos zero_lt_one)]
        have hK0 : (if 0 < (1 : ℂ).re then 0 else Nat.floor (1 - (1 : ℂ).re) + 1) = 0 := by
          simp
        rw [hK0]
        simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.cast_zero, add_zero, one_mul,
          zero_add]
        have hm1 : 1 ≤ Nat.floor (max 0 (2 - (1 : ℂ).re)) + 1 :=
          Nat.succ_le_succ (Nat.zero_le _)
        exact hurwitzLerchAbel_eq_of_le hw hw1 zero_lt_one
          (by norm_num : 1 - ((1 : ℕ) : ℝ) < (1 : ℂ).re) hm1
    have hcont_tsum : ContinuousOn (fun w : ℂ ↦ ∑' n : ℕ, F n w) (Metric.closedBall 0 1) := by
      let u : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2
      have hu : Summable u :=
        (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr one_lt_two)
      refine continuousOn_tsum (fun n ↦ ((continuous_pow n).mul continuous_const).continuousOn) hu
        fun n w hw ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hterm : fwdDiff (1 : ℕ) (fun k : ℕ ↦ ((k : ℂ) + 1) ^ (-(1 : ℂ))) n =
          -1 / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) := by
        simp only [fwdDiff, cpow_neg_one]
        have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
        rw [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl,
          show ((n + 2 : ℕ) : ℂ) = (n : ℂ) + 2 by push_cast; rfl,
          show (n + 1 : ℂ) + 1 = (n : ℂ) + 2 by ring]
        field_simp [hn1, hn2]
        ring
      dsimp [F, u]
      rw [norm_mul, norm_pow, hterm, norm_div, norm_neg, norm_one, norm_mul, norm_natCast,
        norm_natCast]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn12 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
      calc ‖w‖ ^ n * (1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)))
          ≤ 1 * (1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg w) hw) (by positivity)
        _ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
            rw [one_mul, sq]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_left hn12 hn1_pos.le)
    have hg_cont : ContinuousWithinAt g (Metric.closedBall 0 1) z := by
      have hrew : g = fun w ↦ w * (1 / (1 - w) + (w / (1 - w)) * ∑' n : ℕ, F n w) := by
        ext w; simp [g, hurwitzLerchAbel_def, F]
      rw [hrew]
      have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz'.2.symm
      have h1w : ContinuousWithinAt (fun w : ℂ ↦ 1 - w) (Metric.closedBall 0 1) z :=
        (continuous_const.sub continuous_id).continuousWithinAt
      exact continuousWithinAt_id.mul
        ((continuousWithinAt_const.div h1w hz1).add
          ((continuousWithinAt_id.div h1w hz1).mul
            (hcont_tsum.continuousWithinAt
              (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz'.1.le))))
    have hslit : 1 - z ∈ slitPlane := by
      refine mem_slitPlane_iff.mpr (.inl ?_)
      have hre_lt : z.re < 1 := by
        by_contra hge
        push Not at hge
        have hre_sq : (1 : ℝ) ≤ z.re ^ 2 := by nlinarith
        have hnorm_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have h1 : ‖z‖ ^ 2 = 1 := by rw [hz'.1, one_pow]
          rw [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq] at h1
          exact h1
        have him0 : z.im = 0 := by nlinarith
        have hre1 : z.re = 1 := by nlinarith
        exact hz'.2 (Complex.ext hre1 him0)
      simpa using sub_pos.mpr hre_lt
    have hlog_cont : ContinuousAt (fun w : ℂ ↦ -log (1 - w)) z :=
      ((continuousAt_clog hslit).comp (continuous_const.sub continuous_id).continuousAt).neg
    have htend1 : Tendsto (fun r : ℝ ↦ g ((r : ℂ) * z)) (𝓝[<] 1) (𝓝 (g z)) := by
      refine hg_cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hlim : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] 1) (𝓝 ((1 : ℂ) * z)) :=
          (continuous_ofReal.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using hlim
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le, hz'.1, mul_one]
        exact hr.2.le
    have htend2 : Tendsto (fun r : ℝ ↦ -log (1 - (r : ℂ) * z)) (𝓝[<] 1) (𝓝 (-log (1 - z))) := by
      have hlim : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] 1) (𝓝 ((1 : ℂ) * z)) :=
        (continuous_ofReal.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact hlog_cont.tendsto.comp (by simpa using hlim)
    have hev : (fun r : ℝ ↦ g ((r : ℂ) * z)) =ᶠ[𝓝[<] 1] fun r : ℝ ↦ -log (1 - (r : ℂ) * z) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hrz : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hz'.1, mul_one]
        exact hr.2
      have hrz1 : (r : ℂ) * z ≠ 1 := fun h ↦ by rw [h, norm_one] at hrz; exact lt_irrefl 1 hrz
      rw [← hg_eq hrz.le hrz1, polylogCont_eq_polylog 1 hrz, polylog_one_eq hrz]
    rw [hg_eq hz'.1.le hz'.2]
    exact tendsto_nhds_unique (htend1.congr' hev) htend2

end PolylogCont

end Complex
