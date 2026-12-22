module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.Analysis.SpecialFunctions.LogGammaFourier

import PaperLib.NumberTheory.LSeries.DirichletEta.SpecialValues

/-!
# The Lerch Transcendent

This module defines the three-parameter Lerch transcendent $\Phi(z, s, v)$ on $\mathbb{C}^3$,
convergent on $|z| < 1$ via $\Phi(z, s, v) = \sum_{n=0}^{\infty} (v + n)^{-s} z^n$
and extended analytically in $s \in \mathbb{C}$ at $z = \pm \mathrm{i}$ and $v = x \in (0, \infty)$
by decomposing $n = 4q + r$ ($r \in \{0, 1, 2, 3\}$) into Hurwitz zeta values.

## Main declarations

- `Complex.lerchPhi`, `Complex.lerchPhi_def`, `Complex.lerchPhi_eq_tsum_of_norm_lt_one`,
  `Complex.lerchPhi_of_one_lt_norm`, `Complex.lerchPhi_I_eq`, `Complex.lerchPhi_neg_I_eq`:
  definition and branch evaluations of $\Phi(z, s, v)$.
- `Complex.summable_norm_lerchPhi_term`, `Complex.summable_lerchPhi_term`,
  `Complex.hasSum_lerchPhi`, `Complex.lerchPhi_zero_first`, `Complex.lerchPhi_zero_second`,
  `Complex.lerchPhi_one_mul_eq_polylog`: convergence on $|z| < 1$ and specializations at
  $z = 0$, $s = 0$, and $v = 1$ (bridge to `Complex.polylog`).
- `Complex.lerchPhi_succ_third_of_norm_lt_one`, `Complex.lerchPhi_add_nat_third_of_norm_lt_one`,
  `Complex.lerchPhi_I_succ`, `Complex.lerchPhi_neg_I_succ`: shift recurrences in $v$.
- `Complex.differentiable_lerchPhi_I`, `Complex.differentiable_lerchPhi_neg_I`,
  `Complex.deriv_lerchPhi_I_zero_add_neg_I_zero`,
  `Complex.deriv_lerchPhi_I_zero_add_neg_I_zero_of_two_lt`,
  `Complex.deriv_lerchPhi_I_zero_sub_neg_I_zero`: entirety in $s$ and derivatives at $s = 0$.
- `Complex.lerchPhi_neg_I_one_sub_lerchPhi_I_one`,
  `Complex.deriv_lerchPhi_neg_I_neg_one_sub_I_neg_one`: Riemann-zeta identity at $v = 1$ and
  derivative at $s = -1$ via `Real.glaisherKinkelinConstant`.
-/

public section

open Complex Real Set Filter PaperLib.DirichletEta
open scoped Topology

namespace Complex

/-! ### 1. Definition and branch evaluations -/

/-- The three-parameter **Lerch transcendent** $\Phi(z, s, v)$, defined for $|z| < 1$ by the
power series $\sum_{n=0}^{\infty} (v + n)^{-s} z^n$, extended analytically in $s \in \mathbb{C}$
at $z = \pm \mathrm{i}$ and $v = x \in (0, \infty)$ via Hurwitz zeta functions, and totalized to
$0$ elsewhere. -/
@[expose] noncomputable def lerchPhi (z s v : ℂ) : ℂ :=
  if ‖z‖ < 1 then
    ∑' n : ℕ, (v + (n : ℂ)) ^ (-s) * z ^ n
  else if z = Complex.I ∧ 0 < v.re ∧ v.im = 0 then
    (4 : ℂ) ^ (-s) * ∑ r : Fin 4, Complex.I ^ r.val *
      (HurwitzZeta.hurwitzZeta
          (((v.re + (r.val : ℝ)) / 4 -
            (⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ) : ℝ) : UnitAddCircle) s -
        ∑ k ∈ Finset.range ⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊,
          ((((k : ℝ) + ((v.re + (r.val : ℝ)) / 4 -
            (⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ)) : ℝ) : ℂ)) ^ (-s))
  else if z = -Complex.I ∧ 0 < v.re ∧ v.im = 0 then
    (4 : ℂ) ^ (-s) * ∑ r : Fin 4, (-Complex.I) ^ r.val *
      (HurwitzZeta.hurwitzZeta
          (((v.re + (r.val : ℝ)) / 4 -
            (⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ) : ℝ) : UnitAddCircle) s -
        ∑ k ∈ Finset.range ⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊,
          ((((k : ℝ) + ((v.re + (r.val : ℝ)) / 4 -
            (⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ)) : ℝ) : ℂ)) ^ (-s))
  else
    0

/-- Definitional unfolding of `Complex.lerchPhi`. -/
theorem lerchPhi_def (z s v : ℂ) :
    lerchPhi z s v =
      if ‖z‖ < 1 then
        ∑' n : ℕ, (v + (n : ℂ)) ^ (-s) * z ^ n
      else if z = Complex.I ∧ 0 < v.re ∧ v.im = 0 then
        (4 : ℂ) ^ (-s) * ∑ r : Fin 4, Complex.I ^ r.val *
          (HurwitzZeta.hurwitzZeta
              (((v.re + (r.val : ℝ)) / 4 -
                (⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ) : ℝ) : UnitAddCircle) s -
            ∑ k ∈ Finset.range ⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊,
              ((((k : ℝ) + ((v.re + (r.val : ℝ)) / 4 -
                (⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ)) : ℝ) : ℂ)) ^ (-s))
      else if z = -Complex.I ∧ 0 < v.re ∧ v.im = 0 then
        (4 : ℂ) ^ (-s) * ∑ r : Fin 4, (-Complex.I) ^ r.val *
          (HurwitzZeta.hurwitzZeta
              (((v.re + (r.val : ℝ)) / 4 -
                (⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ) : ℝ) : UnitAddCircle) s -
            ∑ k ∈ Finset.range ⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊,
              ((((k : ℝ) + ((v.re + (r.val : ℝ)) / 4 -
                (⌈(v.re + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ)) : ℝ) : ℂ)) ^ (-s))
      else
        0 := rfl

private noncomputable def lerchQuarter (x : ℝ) (r : Fin 4) : ℝ :=
  (x + (r.val : ℝ)) / 4

private noncomputable def lerchTrunc (x : ℝ) (r : Fin 4) : ℕ :=
  ⌈lerchQuarter x r - 1⌉₊

private noncomputable def lerchFrac (x : ℝ) (r : Fin 4) : ℝ :=
  lerchQuarter x r - (lerchTrunc x r : ℝ)

private noncomputable def lerchPhiUnitTerm (x : ℝ) (s : ℂ) (r : Fin 4) : ℂ :=
  HurwitzZeta.hurwitzZeta (lerchFrac x r : UnitAddCircle) s -
    ∑ k ∈ Finset.range (lerchTrunc x r), (((k : ℝ) + lerchFrac x r : ℝ) : ℂ) ^ (-s)

private noncomputable def lerchPhiUnit (c s : ℂ) (x : ℝ) : ℂ :=
  (4 : ℂ) ^ (-s) * ∑ r : Fin 4, c ^ r.val * lerchPhiUnitTerm x s r

private lemma lerchQuarter_pos {x : ℝ} (hx : 0 < x) (r : Fin 4) : 0 < lerchQuarter x r := by
  dsimp [lerchQuarter]; positivity

private lemma lerchFrac_mem_Ioc {x : ℝ} (hx : 0 < x) (r : Fin 4) :
    lerchFrac x r ∈ Ioc (0 : ℝ) 1 := by
  have hy : 0 < lerchQuarter x r := lerchQuarter_pos hx r
  dsimp [lerchFrac, lerchTrunc]
  refine ⟨?_, ?_⟩
  · by_cases h1 : lerchQuarter x r - 1 ≤ 0
    · have hc : ⌈lerchQuarter x r - 1⌉₊ = 0 := Nat.ceil_eq_zero.mpr h1
      simp [hc, hy]
    · push Not at h1
      have hlt : (⌈lerchQuarter x r - 1⌉₊ : ℝ) < (lerchQuarter x r - 1) + 1 :=
        Nat.ceil_lt_add_one h1.le
      linarith
  · have hle : lerchQuarter x r - 1 ≤ (⌈lerchQuarter x r - 1⌉₊ : ℝ) := Nat.le_ceil _
    linarith

private lemma lerchPhiUnitTerm_eq_hurwitzZeta_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (s : ℂ) (r : Fin 4) :
    lerchPhiUnitTerm x s r = HurwitzZeta.hurwitzZeta (lerchQuarter x r : UnitAddCircle) s := by
  have hy1 : lerchQuarter x r ≤ 1 := by
    have hr : (r.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ r.isLt
    dsimp [lerchQuarter]; linarith [hx.2]
  have hceil : lerchTrunc x r = 0 := Nat.ceil_eq_zero.mpr (by linarith)
  simp [lerchPhiUnitTerm, lerchFrac, hceil]

private lemma lerchPhi_I_eq_lerchPhiUnit (s : ℂ) {x : ℝ} (hx : 0 < x) :
    lerchPhi Complex.I s (x : ℂ) = lerchPhiUnit Complex.I s x := by
  have hcond : Complex.I = Complex.I ∧ 0 < (x : ℂ).re ∧ (x : ℂ).im = 0 :=
    ⟨rfl, by simpa using hx, by simp⟩
  rw [lerchPhi_def]
  split_ifs with h1
  · simp at h1
  · rfl

private lemma lerchPhi_neg_I_eq_lerchPhiUnit (s : ℂ) {x : ℝ} (hx : 0 < x) :
    lerchPhi (-Complex.I) s (x : ℂ) = lerchPhiUnit (-Complex.I) s x := by
  have hne : (-Complex.I : ℂ) ≠ Complex.I := by
    intro h; have := congr_arg Complex.im h; simp at this; linarith
  have hcond : (-Complex.I : ℂ) = -Complex.I ∧ 0 < (x : ℂ).re ∧ (x : ℂ).im = 0 :=
    ⟨rfl, by simpa using hx, by simp⟩
  rw [lerchPhi_def]
  split_ifs with h1 h2
  · simp at h1
  · exact absurd h2.1 hne
  · rfl

/-- On the open unit disc `‖z‖ < 1`, `Complex.lerchPhi z s v` equals the defining series
$\sum_{n=0}^{\infty} (v + n)^{-s} z^n$. -/
theorem lerchPhi_eq_tsum_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s v : ℂ) :
    lerchPhi z s v = ∑' n : ℕ, (v + (n : ℂ)) ^ (-s) * z ^ n := by
  rw [lerchPhi_def]
  split_ifs
  rfl

/-- Outside the closed unit disc (`1 < ‖z‖`), `Complex.lerchPhi` vanishes by totalization. -/
theorem lerchPhi_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) (s v : ℂ) :
    lerchPhi z s v = 0 := by
  rw [lerchPhi_def]
  split_ifs with h1 h2 h3
  · linarith
  · rcases h2 with ⟨rfl, -⟩; simp at hz
  · rcases h3 with ⟨rfl, -⟩; simp at hz
  · rfl

/-- Explicit Hurwitz-zeta representation of `Complex.lerchPhi Complex.I s (x : ℂ)` for `0 < x`. -/
theorem lerchPhi_I_eq (s : ℂ) {x : ℝ} (hx : 0 < x) :
    lerchPhi Complex.I s (x : ℂ) =
      (4 : ℂ) ^ (-s) * ∑ r : Fin 4, Complex.I ^ r.val *
        (HurwitzZeta.hurwitzZeta
            (((x + (r.val : ℝ)) / 4 -
              (⌈(x + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ) : ℝ) : UnitAddCircle) s -
          ∑ k ∈ Finset.range ⌈(x + (r.val : ℝ)) / 4 - 1⌉₊,
            ((((k : ℝ) + ((x + (r.val : ℝ)) / 4 -
              (⌈(x + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ)) : ℝ) : ℂ)) ^ (-s)) := by
  rw [lerchPhi_I_eq_lerchPhiUnit s hx]; rfl

/-- Explicit Hurwitz-zeta representation of `Complex.lerchPhi (-Complex.I) s (x : ℂ)`
for `0 < x`. -/
theorem lerchPhi_neg_I_eq (s : ℂ) {x : ℝ} (hx : 0 < x) :
    lerchPhi (-Complex.I) s (x : ℂ) =
      (4 : ℂ) ^ (-s) * ∑ r : Fin 4, (-Complex.I) ^ r.val *
        (HurwitzZeta.hurwitzZeta
            (((x + (r.val : ℝ)) / 4 -
              (⌈(x + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ) : ℝ) : UnitAddCircle) s -
          ∑ k ∈ Finset.range ⌈(x + (r.val : ℝ)) / 4 - 1⌉₊,
            ((((k : ℝ) + ((x + (r.val : ℝ)) / 4 -
              (⌈(x + (r.val : ℝ)) / 4 - 1⌉₊ : ℝ)) : ℝ) : ℂ)) ^ (-s)) := by
  rw [lerchPhi_neg_I_eq_lerchPhiUnit s hx]; rfl

/-! ### 2. Series convergence and special values on the open unit disc -/

private lemma norm_cpow_neg_le_of_one_le {w : ℂ} (hw1 : 1 ≤ ‖w‖) (s : ℂ) {k : ℕ}
    (hk : |-s.re| ≤ (k : ℝ)) :
    ‖w ^ (-s)‖ ≤ Real.exp (|s.im| * Real.pi) * ‖w‖ ^ k := by
  have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw_pos
  have h1 : ‖w ^ (-s)‖ = ‖w‖ ^ (-s.re) * Real.exp (Complex.arg w * s.im) := by
    rw [Complex.cpow_def_of_ne_zero hw0, Complex.norm_exp, mul_re, neg_re, neg_im,
      Complex.log_re, Complex.log_im]
    have hre : Real.log ‖w‖ * -s.re - Complex.arg w * -s.im =
        Real.log ‖w‖ * (-s.re) + Complex.arg w * s.im := by ring
    rw [hre, Real.exp_add, ← Real.rpow_def_of_pos hw_pos]
  have h2 : ‖w‖ ^ (-s.re) ≤ ‖w‖ ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hw1 (le_trans (le_abs_self _) hk)
  have h3 : Real.exp (Complex.arg w * s.im) ≤ Real.exp (|s.im| * Real.pi) := by
    refine Real.exp_le_exp.mpr ?_
    calc Complex.arg w * s.im ≤ |Complex.arg w * s.im| := le_abs_self _
      _ = |Complex.arg w| * |s.im| := abs_mul _ _
      _ ≤ Real.pi * |s.im| :=
        mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi w) (abs_nonneg _)
      _ = |s.im| * Real.pi := mul_comm _ _
  calc ‖w ^ (-s)‖ = ‖w‖ ^ (-s.re) * Real.exp (Complex.arg w * s.im) := h1
    _ ≤ ‖w‖ ^ k * Real.exp (|s.im| * Real.pi) :=
      mul_le_mul h2 h3 (Real.exp_nonneg _) (by positivity)
    _ = Real.exp (|s.im| * Real.pi) * ‖w‖ ^ k := mul_comm _ _

private lemma norm_lerchPhi_term_le_of_ge (s v z : ℂ) {N k : ℕ} (hN : ‖v‖ + 1 ≤ (N : ℝ))
    (hk : |-s.re| ≤ (k : ℝ)) {n : ℕ} (hn : N ≤ n) :
    ‖(v + (n : ℂ)) ^ (-s) * z ^ n‖ ≤
      (Real.exp (|s.im| * Real.pi) * (2 : ℝ) ^ k) * (((n + 1 : ℕ) : ℝ) ^ k * ‖z‖ ^ n) := by
  have hN_le : ‖v‖ + 1 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hw_low : 1 ≤ ‖v + (n : ℂ)‖ := by
    have htri : (n : ℝ) - ‖v‖ ≤ ‖v + (n : ℂ)‖ := by
      have h1 := norm_sub_norm_le (n : ℂ) (-v)
      simpa [Complex.norm_natCast, sub_neg_eq_add, add_comm] using h1
    linarith
  have hw_high : ‖v + (n : ℂ)‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
    have h1 : ‖v + (n : ℂ)‖ ≤ ‖v‖ + (n : ℝ) := by
      simpa [Complex.norm_natCast] using norm_add_le v (n : ℂ)
    have hn1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
    linarith
  have hpow_le : ‖v + (n : ℂ)‖ ^ k ≤ (2 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) hw_high k).trans_eq (mul_pow _ _ k)
  rw [norm_mul, norm_pow]
  calc ‖(v + (n : ℂ)) ^ (-s)‖ * ‖z‖ ^ n
      ≤ (Real.exp (|s.im| * Real.pi) * ‖v + (n : ℂ)‖ ^ k) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (norm_cpow_neg_le_of_one_le hw_low s hk) (by positivity)
    _ ≤ (Real.exp (|s.im| * Real.pi) * ((2 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k)) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (Real.exp_nonneg _)) (by positivity)
    _ = (Real.exp (|s.im| * Real.pi) * (2 : ℝ) ^ k) * (((n + 1 : ℕ) : ℝ) ^ k * ‖z‖ ^ n) := by
        ring

/-- Absolute summability of the defining series of `Complex.lerchPhi` on `‖z‖ < 1`. -/
theorem summable_norm_lerchPhi_term (s v : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(v + (n : ℂ)) ^ (-s) * z ^ n‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp [Finset.mem_singleton.not.mp hn]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨N, hN⟩ := exists_nat_ge (‖v‖ + 1)
  obtain ⟨k, hk⟩ := exists_nat_ge |-s.re|
  have hnorm_lt : ‖‖z‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg z)]
  have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ k * ‖z‖ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k hnorm_lt
  have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * ‖z‖ ^ (n + 1) := by
    simpa [Nat.cast_add_one] using (summable_nat_add_iff 1).2 hbase
  have hgeom : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * ‖z‖ ^ n := by
    refine (hshift.mul_right ‖z‖⁻¹).congr fun n ↦ ?_
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hz_pos.ne', mul_one]
  let C : ℝ := Real.exp (|s.im| * Real.pi) * (2 : ℝ) ^ k
  let g : ℕ → ℝ := fun n ↦ C * (((n + 1 : ℕ) : ℝ) ^ k * ‖z‖ ^ n)
  let g' : ℕ → ℝ := fun n ↦ if n < N then ‖(v + (n : ℂ)) ^ (-s) * z ^ n‖ else g n
  have hg'_summable : Summable g' := by
    refine (hgeom.mul_left C).congr_cofinite ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨{n : ℕ | N ≤ n}, ?_, fun n hn ↦ ?_⟩
    · rw [Filter.mem_cofinite]
      exact (Set.finite_lt_nat N).subset fun n hn ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn; exact hn
    · dsimp [g', g]
      exact ((ite_eq_right_iff (p := n < N)).mpr fun hlt ↦
        absurd (hn : N ≤ n) (not_le.mpr hlt)).symm
  refine hg'_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  dsimp [g']
  split_ifs with hlt
  · exact le_rfl
  · exact norm_lerchPhi_term_le_of_ge s v z hN hk (not_lt.mp hlt)

/-- Summability of the defining series of `Complex.lerchPhi` on `‖z‖ < 1`. -/
theorem summable_lerchPhi_term (s v : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (v + (n : ℂ)) ^ (-s) * z ^ n :=
  (summable_norm_lerchPhi_term s v hz).of_norm

/-- The defining series of `Complex.lerchPhi` converges to `lerchPhi z s v` on `‖z‖ < 1`. -/
theorem hasSum_lerchPhi (s v : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (v + (n : ℂ)) ^ (-s) * z ^ n) (lerchPhi z s v) := by
  rw [lerchPhi_eq_tsum_of_norm_lt_one hz]
  exact (summable_lerchPhi_term s v hz).hasSum

/-- At `z = 0`, `Complex.lerchPhi 0 s v = v ^ (-s)`. -/
@[simp, grind =]
theorem lerchPhi_zero_first (s v : ℂ) : lerchPhi 0 s v = v ^ (-s) := by
  rw [lerchPhi_eq_tsum_of_norm_lt_one (by simp)]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- At `s = 0` on the open unit disc `‖z‖ < 1`, `Complex.lerchPhi z 0 v = (1 - z)⁻¹`. -/
theorem lerchPhi_zero_second {z : ℂ} (hz : ‖z‖ < 1) (v : ℂ) :
    lerchPhi z 0 v = (1 - z)⁻¹ := by
  rw [lerchPhi_eq_tsum_of_norm_lt_one hz]
  simp only [neg_zero, cpow_zero, one_mul]
  exact tsum_geometric_of_norm_lt_one hz

/-- Bridge to `Complex.polylog` on the open unit disc:
`z * lerchPhi z s 1 = Complex.polylog s z`. -/
theorem lerchPhi_one_mul_eq_polylog (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * lerchPhi z s 1 = Complex.polylog s z := by
  rw [lerchPhi_eq_tsum_of_norm_lt_one hz, ← (summable_lerchPhi_term s 1 hz).tsum_mul_left]
  refine HasSum.unique ?_ (hasSum_polylog s hz)
  have hsum : HasSum (fun n : ℕ ↦ z * ((1 + (n : ℂ)) ^ (-s) * z ^ n))
      (∑' n : ℕ, z * ((1 + (n : ℂ)) ^ (-s) * z ^ n)) :=
    ((summable_lerchPhi_term s 1 hz).mul_left z).hasSum
  refine hsum.congr_fun fun n ↦ ?_
  rw [cpow_neg, pow_succ', add_comm (1 : ℂ) (n : ℂ)]
  ring

/-! ### 3. Consecutive shift recurrences (DLMF 25.14.2) -/

/-- One-step shift recurrence in the third argument on `‖z‖ < 1` (DLMF 25.14.2):
$\Phi(z, s, v) = z\,\Phi(z, s, v + 1) + v^{-s}$. -/
theorem lerchPhi_succ_third_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s v : ℂ) :
    lerchPhi z s v = z * lerchPhi z s (v + 1) + v ^ (-s) := by
  have hsum := (hasSum_nat_add_iff' 1).mpr (hasSum_lerchPhi s v hz)
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, pow_zero, mul_one] at hsum
  have hshift : HasSum (fun n : ℕ ↦ (v + ((n + 1 : ℕ) : ℂ)) ^ (-s) * z ^ (n + 1))
      (z * lerchPhi z s (v + 1)) := by
    refine ((hasSum_lerchPhi s (v + 1) hz).mul_left z).congr_fun fun n ↦ ?_
    rw [pow_succ', Nat.cast_add_one, show v + ((n : ℂ) + 1) = v + 1 + (n : ℂ) by ring]
    ring
  have heq := hsum.unique hshift
  linear_combination heq

/-- Iterated $m$-step shift recurrence in the third argument on `‖z‖ < 1`:
$\Phi(z, s, v) = \sum_{k=0}^{m-1} z^k (v + k)^{-s} + z^m \Phi(z, s, v + m)$. -/
theorem lerchPhi_add_nat_third_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s v : ℂ) (m : ℕ) :
    lerchPhi z s v =
      (∑ k ∈ Finset.range m, z ^ k * (v + (k : ℂ)) ^ (-s)) +
        z ^ m * lerchPhi z s (v + (m : ℂ)) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [ih v, lerchPhi_succ_third_of_norm_lt_one hz s (v + (m : ℂ)), Finset.sum_range_succ,
      Nat.cast_add_one, show v + ((m : ℂ) + 1) = v + (m : ℂ) + 1 by ring]
    ring

private lemma lerchQuarter_succ_castSucc {x : ℝ} (r : Fin 3) :
    lerchQuarter (x + 1) r.castSucc = lerchQuarter x r.succ := by
  dsimp [lerchQuarter]; push_cast; ring

private lemma lerchPhiUnitTerm_succ_castSucc {x : ℝ} (s : ℂ) (r : Fin 3) :
    lerchPhiUnitTerm (x + 1) s r.castSucc = lerchPhiUnitTerm x s r.succ := by
  have hq : lerchQuarter (x + 1) r.castSucc = lerchQuarter x r.succ :=
    lerchQuarter_succ_castSucc r
  dsimp [lerchPhiUnitTerm, lerchFrac, lerchTrunc]
  rw [hq]

private lemma lerchQuarter_succ_three (x : ℝ) :
    lerchQuarter (x + 1) 3 = lerchQuarter x 0 + 1 := by
  dsimp [lerchQuarter]; norm_num; ring

private lemma lerchTrunc_succ_three {x : ℝ} (hx : 0 < x) :
    lerchTrunc (x + 1) 3 = lerchTrunc x 0 + 1 := by
  dsimp [lerchTrunc]
  rw [lerchQuarter_succ_three]
  set a : ℝ := lerchQuarter x 0 - 1
  have ha_gt : -1 < a := by
    have h0 : 0 < lerchQuarter x 0 := lerchQuarter_pos hx 0
    dsimp [a]; linarith
  have hadd : lerchQuarter x 0 + 1 - 1 = a + 1 := by dsimp [a]; ring
  rw [hadd]
  by_cases ha : a ≤ 0
  · have h1 : ⌈a⌉₊ = 0 := Nat.ceil_eq_zero.mpr ha
    have h2 : ⌈a + 1⌉₊ = 1 :=
      le_antisymm (Nat.ceil_le.mpr (by norm_num; linarith)) (Nat.ceil_pos.mpr (by linarith))
    omega
  · push Not at ha
    exact Nat.ceil_add_one ha.le

private lemma lerchFrac_succ_three {x : ℝ} (hx : 0 < x) :
    lerchFrac (x + 1) 3 = lerchFrac x 0 := by
  dsimp [lerchFrac]
  rw [lerchQuarter_succ_three, lerchTrunc_succ_three hx]
  push_cast
  ring

private lemma lerchPhiUnitTerm_succ_three {x : ℝ} (hx : 0 < x) (s : ℂ) :
    lerchPhiUnitTerm (x + 1) s 3 =
      lerchPhiUnitTerm x s 0 - ((x / 4 : ℝ) : ℂ) ^ (-s) := by
  dsimp [lerchPhiUnitTerm]
  rw [lerchFrac_succ_three hx, lerchTrunc_succ_three hx, Finset.sum_range_succ]
  have htop : ((lerchTrunc x 0 : ℝ) + lerchFrac x 0 : ℝ) = x / 4 := by
    dsimp [lerchFrac, lerchQuarter]; norm_num
  rw [htop]
  ring

private lemma lerchPhiUnit_succ {c : ℂ} (hc4 : c ^ 4 = 1) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    lerchPhiUnit c s x = c * lerchPhiUnit c s (x + 1) + (x : ℂ) ^ (-s) := by
  have hsum :
      c * ∑ r : Fin 4, c ^ r.val * lerchPhiUnitTerm (x + 1) s r =
        (∑ r : Fin 4, c ^ r.val * lerchPhiUnitTerm x s r) - ((x / 4 : ℝ) : ℂ) ^ (-s) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have ht0 : lerchPhiUnitTerm (x + 1) s 0 = lerchPhiUnitTerm x s 1 :=
      lerchPhiUnitTerm_succ_castSucc s 0
    have ht1 : lerchPhiUnitTerm (x + 1) s 1 = lerchPhiUnitTerm x s 2 :=
      lerchPhiUnitTerm_succ_castSucc s 1
    have ht2 : lerchPhiUnitTerm (x + 1) s 2 = lerchPhiUnitTerm x s 3 :=
      lerchPhiUnitTerm_succ_castSucc s 2
    have ht3 : lerchPhiUnitTerm (x + 1) s 3 =
        lerchPhiUnitTerm x s 0 - ((x / 4 : ℝ) : ℂ) ^ (-s) :=
      lerchPhiUnitTerm_succ_three hx s
    rw [ht0, ht1, ht2, ht3]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have hval3 : (3 : Fin 4).val = 3 := rfl
    rw [hval3]
    calc c * (c ^ 0 * lerchPhiUnitTerm x s 1 + c ^ 1 * lerchPhiUnitTerm x s 2 +
            c ^ 2 * lerchPhiUnitTerm x s 3 +
            c ^ 3 * (lerchPhiUnitTerm x s 0 - ((x / 4 : ℝ) : ℂ) ^ (-s)))
        = c ^ 1 * lerchPhiUnitTerm x s 1 + c ^ 2 * lerchPhiUnitTerm x s 2 +
            c ^ 3 * lerchPhiUnitTerm x s 3 +
            c ^ 4 * (lerchPhiUnitTerm x s 0 - ((x / 4 : ℝ) : ℂ) ^ (-s)) := by ring
      _ = (c ^ 0 * lerchPhiUnitTerm x s 0 + c ^ 1 * lerchPhiUnitTerm x s 1 +
            c ^ 2 * lerchPhiUnitTerm x s 2 + c ^ 3 * lerchPhiUnitTerm x s 3) -
            ((x / 4 : ℝ) : ℂ) ^ (-s) := by rw [hc4]; ring
  have hfour : (4 : ℂ) ^ (-s) * ((x / 4 : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (-s) := by
    have h := Complex.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 4) ((x / 4 : ℝ) : ℂ) (-s)
    have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    have hx4 : ((4 : ℝ) : ℂ) * ((x / 4 : ℝ) : ℂ) = (x : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      ring
    rw [h4, ← h, hx4]
  dsimp [lerchPhiUnit]
  calc (4 : ℂ) ^ (-s) * ∑ r : Fin 4, c ^ r.val * lerchPhiUnitTerm x s r
      = (4 : ℂ) ^ (-s) *
          (c * ∑ r : Fin 4, c ^ r.val * lerchPhiUnitTerm (x + 1) s r +
            ((x / 4 : ℝ) : ℂ) ^ (-s)) := by
        rw [hsum]; ring
    _ = c * ((4 : ℂ) ^ (-s) * ∑ r : Fin 4, c ^ r.val * lerchPhiUnitTerm (x + 1) s r) +
          (4 : ℂ) ^ (-s) * ((x / 4 : ℝ) : ℂ) ^ (-s) := by ring
    _ = c * ((4 : ℂ) ^ (-s) * ∑ r : Fin 4, c ^ r.val * lerchPhiUnitTerm (x + 1) s r) +
          (x : ℂ) ^ (-s) := by rw [hfour]

private lemma sum_I_pow_fin4 : ∑ r : Fin 4, Complex.I ^ r.val = 0 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have hval3 : (3 : Fin 4).val = 3 := rfl
  rw [hval3, pow_succ Complex.I 2, Complex.I_sq]
  ring

private lemma sum_neg_I_pow_fin4 : ∑ r : Fin 4, (-Complex.I) ^ r.val = 0 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have hval3 : (3 : Fin 4).val = 3 := rfl
  rw [hval3, neg_sq, pow_succ (-Complex.I) 2, neg_sq, Complex.I_sq]
  ring

private lemma neg_I_pow_four : (-Complex.I) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, neg_sq, Complex.I_sq]
  norm_num

/-- Consecutive shift recurrence at $z = \mathrm{i}$ for all $x > 0$ and all $s \in \mathbb{C}$:
$\Phi(\mathrm{i}, s, x) = \mathrm{i}\,\Phi(\mathrm{i}, s, x + 1) + x^{-s}$. -/
theorem lerchPhi_I_succ (s : ℂ) {x : ℝ} (hx : 0 < x) :
    lerchPhi Complex.I s (x : ℂ) =
      Complex.I * lerchPhi Complex.I s ((x + 1 : ℝ) : ℂ) + (x : ℂ) ^ (-s) := by
  rw [lerchPhi_I_eq_lerchPhiUnit s hx, lerchPhi_I_eq_lerchPhiUnit s (by linarith)]
  exact lerchPhiUnit_succ Complex.I_pow_four s hx

/-- Consecutive shift recurrence at $z = -\mathrm{i}$ for all $x > 0$ and all $s \in \mathbb{C}$:
$\Phi(-\mathrm{i}, s, x) = -\mathrm{i}\,\Phi(-\mathrm{i}, s, x + 1) + x^{-s}$. -/
theorem lerchPhi_neg_I_succ (s : ℂ) {x : ℝ} (hx : 0 < x) :
    lerchPhi (-Complex.I) s (x : ℂ) =
      (-Complex.I) * lerchPhi (-Complex.I) s ((x + 1 : ℝ) : ℂ) + (x : ℂ) ^ (-s) := by
  rw [lerchPhi_neg_I_eq_lerchPhiUnit s hx, lerchPhi_neg_I_eq_lerchPhiUnit s (by linarith)]
  exact lerchPhiUnit_succ neg_I_pow_four s hx

/-! ### 4. Analyticity and closed-form $s$-derivatives at $z = \pm \mathrm{i}$ -/

private lemma differentiable_lerchPhiUnit {c : ℂ} (hc0 : ∑ r : Fin 4, c ^ r.val = 0)
    {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s ↦ lerchPhiUnit c s x) := by
  intro s
  have h4 : DifferentiableAt ℂ (fun z : ℂ ↦ (4 : ℂ) ^ (-z)) s :=
    differentiable_id.neg.const_cpow (Or.inl (by norm_num)) s
  have hfin (r : Fin 4) (w : ℂ) :
      DifferentiableAt ℂ
        (fun z : ℂ ↦
          ∑ k ∈ Finset.range (lerchTrunc x r), (((k : ℝ) + lerchFrac x r : ℝ) : ℂ) ^ (-z)) w := by
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    have hpos : 0 < (k : ℝ) + lerchFrac x r := by
      have hf := (lerchFrac_mem_Ioc hx r).1
      positivity
    exact differentiable_id.neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')) w
  by_cases hs : s = 1
  · subst hs
    have heq : (fun z : ℂ ↦ lerchPhiUnit c z x) =
        fun z : ℂ ↦
          (4 : ℂ) ^ (-z) * ∑ r : Fin 4, c ^ r.val *
            ((HurwitzZeta.hurwitzZeta (lerchFrac x r : UnitAddCircle) z -
                1 / (z - 1) / Complex.Gammaℝ z) -
              ∑ k ∈ Finset.range (lerchTrunc x r),
                (((k : ℝ) + lerchFrac x r : ℝ) : ℂ) ^ (-z)) := by
      ext z
      dsimp [lerchPhiUnit, lerchPhiUnitTerm]
      congr 1
      have hsub :
          (∑ r : Fin 4, c ^ r.val *
              (HurwitzZeta.hurwitzZeta (lerchFrac x r : UnitAddCircle) z -
                ∑ k ∈ Finset.range (lerchTrunc x r),
                  (((k : ℝ) + lerchFrac x r : ℝ) : ℂ) ^ (-z))) -
            (∑ r : Fin 4, c ^ r.val *
              ((HurwitzZeta.hurwitzZeta (lerchFrac x r : UnitAddCircle) z -
                  1 / (z - 1) / Complex.Gammaℝ z) -
                ∑ k ∈ Finset.range (lerchTrunc x r),
                  (((k : ℝ) + lerchFrac x r : ℝ) : ℂ) ^ (-z))) =
            (∑ r : Fin 4, c ^ r.val) * (1 / (z - 1) / Complex.Gammaℝ z) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [hc0, zero_mul, sub_eq_zero] at hsub
      exact hsub
    rw [heq]
    refine h4.mul (DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_const _).mul ?_)
    exact (HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div (lerchFrac x r : UnitAddCircle)).sub
      (hfin r 1)
  · refine h4.mul (DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_const _).mul ?_)
    exact (HurwitzZeta.differentiableAt_hurwitzZeta (lerchFrac x r : UnitAddCircle) hs).sub
      (hfin r s)

/-- For every $x > 0$, $s \mapsto \Phi(\mathrm{i}, s, x)$ is an entire function on $\mathbb{C}$
(the simple poles of the Hurwitz zeta terms at $s = 1$ cancel). -/
theorem differentiable_lerchPhi_I {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s ↦ lerchPhi Complex.I s (x : ℂ)) := by
  have heq : (fun s ↦ lerchPhi Complex.I s (x : ℂ)) = fun s ↦ lerchPhiUnit Complex.I s x :=
    funext fun s ↦ lerchPhi_I_eq_lerchPhiUnit s hx
  rw [heq]
  exact differentiable_lerchPhiUnit sum_I_pow_fin4 hx

/-- For every $x > 0$, $s \mapsto \Phi(-\mathrm{i}, s, x)$ is an entire function on $\mathbb{C}$
(the simple poles of the Hurwitz zeta terms at $s = 1$ cancel). -/
theorem differentiable_lerchPhi_neg_I {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s ↦ lerchPhi (-Complex.I) s (x : ℂ)) := by
  have heq : (fun s ↦ lerchPhi (-Complex.I) s (x : ℂ)) =
      fun s ↦ lerchPhiUnit (-Complex.I) s x :=
    funext fun s ↦ lerchPhi_neg_I_eq_lerchPhiUnit s hx
  rw [heq]
  exact differentiable_lerchPhiUnit sum_neg_I_pow_fin4 hx

private lemma lerchQuarter_mem_Ioc_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (r : Fin 4) :
    lerchQuarter x r ∈ Ioc (0 : ℝ) 1 := by
  have hy1 : lerchQuarter x r ≤ 1 := by
    have hr' : (r.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ r.isLt
    dsimp [lerchQuarter]; linarith [hx.2]
  exact ⟨lerchQuarter_pos hx.1 r, hy1⟩

private lemma hasDerivAt_lerchPhiUnit_zero_of_mem_Ioc {c : ℂ} (hc0 : ∑ r : Fin 4, c ^ r.val = 0)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ lerchPhiUnit c s x)
      (Complex.log 4 * (∑ r : Fin 4, c ^ r.val * (lerchQuarter x r : ℂ)) +
        ∑ r : Fin 4, c ^ r.val * (Real.log (Real.Gamma (lerchQuarter x r)) : ℂ)) 0 := by
  have heq : (fun s ↦ lerchPhiUnit c s x) =
      fun s ↦ (4 : ℂ) ^ (-s) *
        ∑ r : Fin 4, c ^ r.val * HurwitzZeta.hurwitzZeta (lerchQuarter x r : UnitAddCircle) s := by
    ext s
    dsimp [lerchPhiUnit]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [lerchPhiUnitTerm_eq_hurwitzZeta_of_mem_Ioc hx s r]
  rw [heq]
  have hd4 : HasDerivAt (fun s : ℂ ↦ (4 : ℂ) ^ (-s)) (-Complex.log 4) 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).neg.const_cpow (c := (4 : ℂ)) (Or.inl (by norm_num))
    simpa using h
  have hdSum :
      HasDerivAt
        (fun s : ℂ ↦
          ∑ r : Fin 4, c ^ r.val * HurwitzZeta.hurwitzZeta (lerchQuarter x r : UnitAddCircle) s)
        (∑ r : Fin 4,
          c ^ r.val *
            (((Real.log (Real.Gamma (lerchQuarter x r)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)))
        0 :=
    HasDerivAt.fun_sum fun r _ ↦
      (HurwitzZeta.hasDerivAt_hurwitzZeta_zero_of_mem_Ioc
        (lerchQuarter_mem_Ioc_of_mem_Ioc hx r)).const_mul (c ^ r.val)
  have hvalSum :
      (∑ r : Fin 4, c ^ r.val * HurwitzZeta.hurwitzZeta (lerchQuarter x r : UnitAddCircle) 0) =
        -(∑ r : Fin 4, c ^ r.val * (lerchQuarter x r : ℂ)) := by
    have h0 :
        (∑ r : Fin 4, c ^ r.val * HurwitzZeta.hurwitzZeta (lerchQuarter x r : UnitAddCircle) 0) =
          ∑ r : Fin 4, c ^ r.val * (1 / 2 - (lerchQuarter x r : ℂ)) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioc (lerchQuarter_mem_Ioc_of_mem_Ioc hx r)]
    rw [h0]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc0, zero_mul, zero_sub]
  have hdSum_simpl :
      (∑ r : Fin 4,
          c ^ r.val *
            (((Real.log (Real.Gamma (lerchQuarter x r)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))) =
        ∑ r : Fin 4, c ^ r.val * (Real.log (Real.Gamma (lerchQuarter x r)) : ℂ) := by
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc0, zero_mul, sub_zero]
  refine (hd4.mul hdSum).congr_deriv ?_
  simp only [neg_zero, cpow_zero, one_mul, hvalSum, hdSum_simpl]
  ring

private lemma deriv_lerchPhiUnit_zero_Ioc_pair {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (deriv (fun s ↦ lerchPhiUnit (-Complex.I) s x) 0 +
        deriv (fun s ↦ lerchPhiUnit Complex.I s x) 0 =
      2 * Complex.log ((Real.Gamma (x / 4) / (2 * Real.Gamma ((x + 2) / 4)) : ℝ) : ℂ)) ∧
    (deriv (fun s ↦ lerchPhiUnit (-Complex.I) s x) 0 -
        deriv (fun s ↦ lerchPhiUnit Complex.I s x) 0 =
      Complex.I * Complex.log
        ((4 * Real.Gamma ((x + 3) / 4) ^ 2 / Real.Gamma ((x + 1) / 4) ^ 2 : ℝ) : ℂ)) := by
  rw [(hasDerivAt_lerchPhiUnit_zero_of_mem_Ioc sum_neg_I_pow_fin4 hx).deriv,
    (hasDerivAt_lerchPhiUnit_zero_of_mem_Ioc sum_I_pow_fin4 hx).deriv]
  have hlog4_real : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4 : Complex.log (4 : ℂ) = 2 * ((Real.log 2 : ℝ) : ℂ) := by
    have h : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [h, ← Complex.ofReal_log (by norm_num), hlog4_real]; push_cast; ring
  have hg0 : 0 < Real.Gamma (x / 4) := Real.Gamma_pos_of_pos (by linarith [hx.1])
  have hg1 : 0 < Real.Gamma ((x + 1) / 4) := Real.Gamma_pos_of_pos (by linarith [hx.1])
  have hg2 : 0 < Real.Gamma ((x + 2) / 4) := Real.Gamma_pos_of_pos (by linarith [hx.1])
  have hg3 : 0 < Real.Gamma ((x + 3) / 4) := Real.Gamma_pos_of_pos (by linarith [hx.1])
  have hval3 : (3 : Fin 4).val = 3 := rfl
  refine ⟨?_, ?_⟩
  · have hpos : 0 < Real.Gamma (x / 4) / (2 * Real.Gamma ((x + 2) / 4)) := by positivity
    rw [← Complex.ofReal_log hpos.le, Real.log_div hg0.ne' (by positivity),
      Real.log_mul two_ne_zero hg2.ne', hlog4,
      Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [lerchQuarter, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hval3,
      neg_sq, pow_succ (-Complex.I) 2, pow_succ Complex.I 2, Complex.I_sq, Nat.cast_zero, add_zero]
    push_cast; ring
  · have hpos : 0 < 4 * Real.Gamma ((x + 3) / 4) ^ 2 / Real.Gamma ((x + 1) / 4) ^ 2 := by
      positivity
    rw [← Complex.ofReal_log hpos.le, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
      hlog4_real, hlog4,
      Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [lerchQuarter, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hval3,
      neg_sq, pow_succ (-Complex.I) 2, pow_succ Complex.I 2, Complex.I_sq]
    push_cast; ring

private lemma deriv_lerchPhiUnit_zero_succ {c : ℂ} (hc0 : ∑ r : Fin 4, c ^ r.val = 0)
    (hc2 : c ^ 2 = -1) {x : ℝ} (hx : 0 < x) :
    deriv (fun s ↦ lerchPhiUnit c s (x + 1)) 0 =
      (-c) * deriv (fun s ↦ lerchPhiUnit c s x) 0 + (-c) * Complex.log (x : ℂ) := by
  have hc4 : c ^ 4 = 1 := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hc2]
      _ = 1 := by norm_num
  have hrel : (fun s ↦ lerchPhiUnit c s x) =
      fun s ↦ c * lerchPhiUnit c s (x + 1) + (x : ℂ) ^ (-s) :=
    funext fun s ↦ lerchPhiUnit_succ hc4 s hx
  have hd1 : HasDerivAt (fun s ↦ c * lerchPhiUnit c s (x + 1))
      (c * deriv (fun s ↦ lerchPhiUnit c s (x + 1)) 0) 0 :=
    (differentiable_lerchPhiUnit hc0 (by linarith) 0).hasDerivAt.const_mul c
  have hd2 : HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ (-s)) (-Complex.log (x : ℂ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).neg.const_cpow (c := (x : ℂ))
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hd_sum := hd1.fun_add hd2
  rw [← hrel] at hd_sum
  have heq := hd_sum.deriv
  calc deriv (fun s ↦ lerchPhiUnit c s (x + 1)) 0
      = (-c) * (c * deriv (fun s ↦ lerchPhiUnit c s (x + 1)) 0) := by
        rw [← mul_assoc, neg_mul, ← sq, hc2]; ring
    _ = (-c) * (deriv (fun s ↦ lerchPhiUnit c s x) 0 + Complex.log (x : ℂ)) := by
        congr 1; linear_combination -heq
    _ = (-c) * deriv (fun s ↦ lerchPhiUnit c s x) 0 + (-c) * Complex.log (x : ℂ) := by ring

private lemma deriv_lerchPhiUnit_zero_pair {x : ℝ} (hx : 0 < x) :
    (deriv (fun s ↦ lerchPhiUnit (-Complex.I) s x) 0 +
        deriv (fun s ↦ lerchPhiUnit Complex.I s x) 0 =
      2 * Complex.log ((Real.Gamma (x / 4) / (2 * Real.Gamma ((x + 2) / 4)) : ℝ) : ℂ)) ∧
    (deriv (fun s ↦ lerchPhiUnit (-Complex.I) s x) 0 -
        deriv (fun s ↦ lerchPhiUnit Complex.I s x) 0 =
      Complex.I * Complex.log
        ((4 * Real.Gamma ((x + 3) / 4) ^ 2 / Real.Gamma ((x + 1) / 4) ^ 2 : ℝ) : ℂ)) := by
  suffices h : ∀ (n : ℕ) {y : ℝ}, 0 < y → ⌈y⌉₊ - 1 = n →
      (deriv (fun s ↦ lerchPhiUnit (-Complex.I) s y) 0 +
          deriv (fun s ↦ lerchPhiUnit Complex.I s y) 0 =
        2 * Complex.log ((Real.Gamma (y / 4) / (2 * Real.Gamma ((y + 2) / 4)) : ℝ) : ℂ)) ∧
      (deriv (fun s ↦ lerchPhiUnit (-Complex.I) s y) 0 -
          deriv (fun s ↦ lerchPhiUnit Complex.I s y) 0 =
        Complex.I * Complex.log
          ((4 * Real.Gamma ((y + 3) / 4) ^ 2 / Real.Gamma ((y + 1) / 4) ^ 2 : ℝ) : ℂ)) from
    h (⌈x⌉₊ - 1) hx rfl
  intro n
  induction n with
  | zero =>
    intro y hy hceil
    have hle1 : ⌈y⌉₊ ≤ 1 := by omega
    exact deriv_lerchPhiUnit_zero_Ioc_pair ⟨hy, by simpa using Nat.ceil_le.mp hle1⟩
  | succ n ih =>
    intro y hy hceil
    have hgt1 : 1 < ⌈y⌉₊ := by omega
    have hy_gt1 : 1 < y := by simpa using Nat.lt_ceil.mp hgt1
    set z : ℝ := y - 1
    have hz_pos : 0 < z := by dsimp [z]; linarith
    have hz1 : z + 1 = y := by dsimp [z]; ring
    have hceil_z : ⌈z⌉₊ - 1 = n := by
      have hcz : ⌈z + 1⌉₊ = ⌈z⌉₊ + 1 := Nat.ceil_add_one hz_pos.le
      rw [hz1] at hcz; omega
    obtain ⟨ih_add, ih_sub⟩ := ih hz_pos hceil_z
    have hstepI := deriv_lerchPhiUnit_zero_succ sum_I_pow_fin4 Complex.I_sq hz_pos
    have hstepNegI :=
      deriv_lerchPhiUnit_zero_succ sum_neg_I_pow_fin4 (by rw [neg_sq, Complex.I_sq]) hz_pos
    rw [hz1] at hstepI hstepNegI
    have hgz0 : 0 < Real.Gamma (z / 4) := Real.Gamma_pos_of_pos (by linarith)
    have hgy0 : 0 < Real.Gamma (y / 4) := Real.Gamma_pos_of_pos (by linarith)
    have hgy1 : 0 < Real.Gamma ((y + 1) / 4) := Real.Gamma_pos_of_pos (by linarith)
    have hgy2 : 0 < Real.Gamma ((y + 2) / 4) := Real.Gamma_pos_of_pos (by linarith)
    have hgamma_shift : Real.Gamma ((y + 3) / 4) = (z / 4) * Real.Gamma (z / 4) := by
      rw [show (y + 3) / 4 = z / 4 + 1 by dsimp [z]; ring, Real.Gamma_add_one (by linarith)]
    refine ⟨?_, ?_⟩
    · have hcomb :
          deriv (fun s ↦ lerchPhiUnit (-Complex.I) s y) 0 +
              deriv (fun s ↦ lerchPhiUnit Complex.I s y) 0 =
            Complex.I *
              (deriv (fun s ↦ lerchPhiUnit (-Complex.I) s z) 0 -
                deriv (fun s ↦ lerchPhiUnit Complex.I s z) 0) := by
        rw [hstepNegI, hstepI]; ring
      rw [hcomb, ih_sub, ← mul_assoc, Complex.I_mul_I]
      have hpos_z : 0 < 4 * Real.Gamma ((z + 3) / 4) ^ 2 / Real.Gamma ((z + 1) / 4) ^ 2 := by
        positivity
      have hpos_y : 0 < Real.Gamma (y / 4) / (2 * Real.Gamma ((y + 2) / 4)) := by
        positivity
      have hratio :
          4 * Real.Gamma ((z + 3) / 4) ^ 2 / Real.Gamma ((z + 1) / 4) ^ 2 =
            (Real.Gamma (y / 4) / (2 * Real.Gamma ((y + 2) / 4)))⁻¹ ^ 2 := by
        rw [show (z + 1) / 4 = y / 4 by dsimp [z]; ring,
          show (z + 3) / 4 = (y + 2) / 4 by dsimp [z]; ring]
        field_simp [hgy0.ne', hgy2.ne']; ring
      rw [← Complex.ofReal_log hpos_z.le, ← Complex.ofReal_log hpos_y.le,
        hratio, Real.log_pow, Real.log_inv]
      push_cast; ring
    · have hcomb :
          deriv (fun s ↦ lerchPhiUnit (-Complex.I) s y) 0 -
              deriv (fun s ↦ lerchPhiUnit Complex.I s y) 0 =
            Complex.I *
              (deriv (fun s ↦ lerchPhiUnit (-Complex.I) s z) 0 +
                deriv (fun s ↦ lerchPhiUnit Complex.I s z) 0) +
              2 * Complex.I * Complex.log (z : ℂ) := by
        rw [hstepNegI, hstepI]; ring
      rw [hcomb, ih_add]
      have hpos_z : 0 < Real.Gamma (z / 4) / (2 * Real.Gamma ((z + 2) / 4)) := by positivity
      have hpos_y : 0 < 4 * Real.Gamma ((y + 3) / 4) ^ 2 / Real.Gamma ((y + 1) / 4) ^ 2 := by
        positivity
      have hratio :
          4 * Real.Gamma ((y + 3) / 4) ^ 2 / Real.Gamma ((y + 1) / 4) ^ 2 =
            (Real.Gamma (z / 4) / (2 * Real.Gamma ((z + 2) / 4)) * z) ^ 2 := by
        rw [hgamma_shift, show (z + 2) / 4 = (y + 1) / 4 by dsimp [z]; ring]
        field_simp [hgy1.ne']; ring
      rw [← Complex.ofReal_log hpos_z.le, ← Complex.ofReal_log hpos_y.le,
        ← Complex.ofReal_log hz_pos.le, hratio, Real.log_pow,
        Real.log_mul hpos_z.ne' hz_pos.ne']
      push_cast; ring

/-- Closed-form sum of $s$-derivatives at $s = 0$ for $x > 0$:
$$\partial_s \Phi(-\mathrm{i}, 0, x) + \partial_s \Phi(\mathrm{i}, 0, x)
  = 2\log\frac{\Gamma(x/4)}{2\,\Gamma((x + 2)/4)}.$$ -/
theorem deriv_lerchPhi_I_zero_add_neg_I_zero {x : ℝ} (hx : 0 < x) :
    deriv (fun s ↦ lerchPhi (-Complex.I) s (x : ℂ)) 0 +
        deriv (fun s ↦ lerchPhi Complex.I s (x : ℂ)) 0 =
      2 * Complex.log ((Real.Gamma (x / 4) / (2 * Real.Gamma ((x + 2) / 4)) : ℝ) : ℂ) := by
  simp_rw [lerchPhi_I_eq_lerchPhiUnit _ hx, lerchPhi_neg_I_eq_lerchPhiUnit _ hx]
  exact (deriv_lerchPhiUnit_zero_pair hx).1

/-- Gamma-shift reformulation of `Complex.deriv_lerchPhi_I_zero_add_neg_I_zero` for $x > 2$:
$$\partial_s \Phi(-\mathrm{i}, 0, x) + \partial_s \Phi(\mathrm{i}, 0, x)
  = 2\log\frac{2\,\Gamma(x/4)}{(x - 2)\,\Gamma((x - 2)/4)}.$$ -/
theorem deriv_lerchPhi_I_zero_add_neg_I_zero_of_two_lt {x : ℝ} (hx : 2 < x) :
    deriv (fun s ↦ lerchPhi (-Complex.I) s (x : ℂ)) 0 +
        deriv (fun s ↦ lerchPhi Complex.I s (x : ℂ)) 0 =
      2 * Complex.log
        (((2 * Real.Gamma (x / 4)) / ((x - 2) * Real.Gamma ((x - 2) / 4)) : ℝ) : ℂ) := by
  rw [deriv_lerchPhi_I_zero_add_neg_I_zero (by linarith)]
  congr 3
  have hgamma : Real.Gamma ((x + 2) / 4) = ((x - 2) / 4) * Real.Gamma ((x - 2) / 4) := by
    rw [show (x + 2) / 4 = (x - 2) / 4 + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [hgamma]
  have hx2 : x - 2 ≠ 0 := by linarith
  have hg : Real.Gamma ((x - 2) / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hx2, hg]; ring

/-- Closed-form difference of $s$-derivatives at $s = 0$ for $x > 0$:
$$\partial_s \Phi(-\mathrm{i}, 0, x) - \partial_s \Phi(\mathrm{i}, 0, x)
  = \mathrm{i}\log\frac{4\,\Gamma((x + 3)/4)^2}{\Gamma((x + 1)/4)^2}.$$ -/
theorem deriv_lerchPhi_I_zero_sub_neg_I_zero {x : ℝ} (hx : 0 < x) :
    deriv (fun s ↦ lerchPhi (-Complex.I) s (x : ℂ)) 0 -
        deriv (fun s ↦ lerchPhi Complex.I s (x : ℂ)) 0 =
      Complex.I * Complex.log
        ((4 * Real.Gamma ((x + 3) / 4) ^ 2 / Real.Gamma ((x + 1) / 4) ^ 2 : ℝ) : ℂ) := by
  simp_rw [lerchPhi_I_eq_lerchPhiUnit _ hx, lerchPhi_neg_I_eq_lerchPhiUnit _ hx]
  exact (deriv_lerchPhiUnit_zero_pair hx).2

/-- Closed-form Riemann-zeta identity for $\Phi(-\mathrm{i}, s, 1) - \Phi(\mathrm{i}, s, 1)$
away from $s = 1$:
$$\Phi(-\mathrm{i}, s, 1) - \Phi(\mathrm{i}, s, 1)
  = \mathrm{i}\,4^{-s}(4 - 2\cdot 2^s)\,\zeta(s).$$ -/
theorem lerchPhi_neg_I_one_sub_lerchPhi_I_one {s : ℂ} (hs : s ≠ 1) :
    lerchPhi (-Complex.I) s 1 - lerchPhi Complex.I s 1 =
      Complex.I * ((4 : ℂ) ^ (-s) * (4 - 2 * (2 : ℂ) ^ s) * riemannZeta s) := by
  have h1 : (1 : ℂ) = ((1 : ℝ) : ℂ) := by norm_num
  rw [h1, lerchPhi_neg_I_eq_lerchPhiUnit s zero_lt_one, lerchPhi_I_eq_lerchPhiUnit s zero_lt_one]
  dsimp [lerchPhiUnit]
  have hx : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  simp_rw [lerchPhiUnitTerm_eq_hurwitzZeta_of_mem_Ioc hx s]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have hq1 : (lerchQuarter 1 1 : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    congr 1; dsimp [lerchQuarter]; norm_num
  have hq3 : (lerchQuarter 1 3 : UnitAddCircle) = 0 := by
    have hq : lerchQuarter 1 3 = (1 : ℝ) := by dsimp [lerchQuarter]; norm_num
    rw [hq]; simp
  rw [hq1, hq3, HurwitzZeta.hurwitzZeta_zero]
  have hdist := HurwitzZeta.sum_hurwitzZeta_nat_div_eq (m := 2) (by norm_num) hs
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hdist
  have h22 : (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : UnitAddCircle) = 0 := by
    push_cast; rw [div_self two_ne_zero]; simp
  have h12 : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : UnitAddCircle) =
      ((1 / 2 : ℝ) : UnitAddCircle) := by
    congr 1; norm_num
  rw [h22, h12, HurwitzZeta.hurwitzZeta_zero] at hdist
  have hzeta_half :
      HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s =
        ((2 : ℂ) ^ s - 1) * riemannZeta s := by
    linear_combination hdist
  rw [hzeta_half]
  have hval3 : (3 : Fin 4).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hval3,
    neg_sq, pow_succ (-Complex.I) 2, pow_succ Complex.I 2, Complex.I_sq]
  ring

/-- Evaluation of the $s$-derivative difference at $s = -1$ and $v = 1$ in terms of the
Glaisher--Kinkelin constant $A$:
$$\mathrm{i}\bigl(\partial_s\Phi(-\mathrm{i}, -1, 1) - \partial_s\Phi(\mathrm{i}, -1, 1)\bigr)
  = 12\log A - \frac{7}{3}\log 2 - 1.$$ -/
theorem deriv_lerchPhi_neg_I_neg_one_sub_I_neg_one :
    Complex.I *
        (deriv (fun s ↦ lerchPhi (-Complex.I) s 1) (-1) -
          deriv (fun s ↦ lerchPhi Complex.I s 1) (-1)) =
      ((12 * Real.log Real.glaisherKinkelinConstant - (7 / 3 : ℝ) * Real.log 2 - 1 : ℝ) : ℂ) := by
  have h1 : (1 : ℂ) = ((1 : ℝ) : ℂ) := by norm_num
  have hd_sub :
      deriv (fun s ↦ lerchPhi (-Complex.I) s 1 - lerchPhi Complex.I s 1) (-1) =
        deriv (fun s ↦ lerchPhi (-Complex.I) s 1) (-1) -
          deriv (fun s ↦ lerchPhi Complex.I s 1) (-1) := by
    rw [h1]
    exact deriv_sub (differentiable_lerchPhi_neg_I zero_lt_one (-1))
      (differentiable_lerchPhi_I zero_lt_one (-1))
  have hev :
      (fun s ↦ lerchPhi (-Complex.I) s 1 - lerchPhi Complex.I s 1) =ᶠ[𝓝 (-1 : ℂ)]
        fun s ↦ Complex.I * ((4 : ℂ) ^ (-s) * (4 - 2 * (2 : ℂ) ^ s) * riemannZeta s) := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 1)] with s hs
    exact lerchPhi_neg_I_one_sub_lerchPhi_I_one hs
  have hd4 : HasDerivAt (fun s : ℂ ↦ (4 : ℂ) ^ (-s)) (-Complex.log 4 * 4) (-1) := by
    have h := (hasDerivAt_id (-1 : ℂ)).neg.const_cpow (c := (4 : ℂ)) (Or.inl (by norm_num))
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, neg_neg, cpow_one]
    ring
  have hd2 : HasDerivAt (fun s : ℂ ↦ 4 - 2 * (2 : ℂ) ^ s) (-Complex.log 2) (-1) := by
    have h := (hasDerivAt_id (-1 : ℂ)).const_cpow (c := (2 : ℂ)) (Or.inl (by norm_num))
    have hd_mul := h.const_mul (2 : ℂ)
    have hd_sub' := hd_mul.const_sub (4 : ℂ)
    refine hd_sub'.congr_deriv ?_
    simp only [id_eq, cpow_neg, cpow_one]
    ring
  have hd_pref :
      HasDerivAt (fun s : ℂ ↦ (4 : ℂ) ^ (-s) * (4 - 2 * (2 : ℂ) ^ s))
        (-Complex.log 4 * 12 - 4 * Complex.log 2) (-1) := by
    refine (hd4.mul hd2).congr_deriv ?_
    simp only [neg_neg, cpow_one, cpow_neg]
    ring
  have hd_rhs :
      HasDerivAt (fun s ↦ Complex.I * ((4 : ℂ) ^ (-s) * (4 - 2 * (2 : ℂ) ^ s) * riemannZeta s))
        (Complex.I *
          ((-Complex.log 4 * 12 - 4 * Complex.log 2) * riemannZeta (-1) +
            12 * deriv riemannZeta (-1))) (-1) := by
    have hz := (differentiableAt_riemannZeta (by norm_num : (-1 : ℂ) ≠ 1)).hasDerivAt
    refine ((hd_pref.mul hz).const_mul Complex.I).congr_deriv ?_
    simp only [neg_neg, cpow_one, cpow_neg]
    ring
  rw [← hd_sub, hev.deriv_eq, hd_rhs.deriv, ← mul_assoc, Complex.I_mul_I]
  have hlog4 : Complex.log (4 : ℂ) = 2 * ((Real.log 2 : ℝ) : ℂ) := by
    have h : (4 : ℂ) = (((2 : ℝ) ^ 2 : ℝ) : ℂ) := by norm_num
    rw [h, ← Complex.ofReal_log (by norm_num), Real.log_pow]
    push_cast
    ring
  have hlog2 : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    have h : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h, ← Complex.ofReal_log (by norm_num)]
  have hdzeta :
      deriv riemannZeta (-1 : ℂ) = ((1 / 12 - Real.log Real.glaisherKinkelinConstant : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [ofReal_re, Real.log_glaisherKinkelinConstant]
      ring
    · rw [ofReal_im]
      have him := deriv_riemannZeta_ofReal_im (-1)
      push_cast at him
      exact him
  rw [hlog4, hlog2, riemannZeta_neg_one, hdzeta]
  push_cast
  ring

end Complex
