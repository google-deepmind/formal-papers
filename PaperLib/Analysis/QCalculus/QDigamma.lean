/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QCalculus.QGamma
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jackson's Complex $q$-Digamma Function and Regularity Domain

This module extends `QCalculus.qGamma` (`PaperLib.Analysis.QCalculus.QGamma`) to the maximal
regularity domain in $\mathbb{C}$ avoiding the pole lattice and develops Jackson's complex
$q$-digamma function $\psi_q(z) = \Gamma_q'(z) / \Gamma_q(z)$ for $0 < q < 1$:
\[
  \Gamma_q(z) = (1 - q)^{1 - z} \prod_{n=0}^{\infty} \frac{1 - q^{n + 1}}{1 - q^{n + z}},
  \qquad
  \psi_q(z) = -\log(1 - q) + (\log q) \sum_{n=0}^{\infty} \frac{q^{n + z}}{1 - q^{n + z}}.
\]

## Main declarations

* `QCalculus.IsQGammaRegular`, `QCalculus.isQGammaRegular_def`,
  `QCalculus.isQGammaRegular_iff_ne_lattice`, `QCalculus.isQGammaRegular_of_re_pos`,
  `QCalculus.isQGammaRegular_one`, `QCalculus.isQGammaRegular_add_one`: regularity domain avoiding
  the pole lattice $z = -n + 2\pi i k / \log q$.
* `QCalculus.multipliable_qGammaFactor`, `QCalculus.qGamma_eq_mul_tprod`,
  `QCalculus.qGamma_ne_zero_of_isQGammaRegular`, `QCalculus.qGamma_add_one_of_isQGammaRegular`:
  infinite-product bridge connecting `QCalculus.qGamma` (defined via `TauCeti.qPochhammerInf`) to
  Jackson's product on the full regularity domain, nonvanishing, and the shift recurrence.
* `QCalculus.qDigamma`, `QCalculus.qDigamma_def`, `QCalculus.summable_qDigammaTerm`,
  `QCalculus.logDeriv_qGamma`, `QCalculus.hasDerivAt_qGamma`, `QCalculus.qDigamma_add_one_sub`,
  `QCalculus.analyticAt_qDigamma`, `QCalculus.im_qDigamma_ofReal`,
  `QCalculus.im_deriv_qDigamma_one`, `QCalculus.isBigO_qDigamma_one_sub_sub_add`: Jackson's
  complex $q$-digamma function, logarithmic derivative identity
  $\Gamma_q'(z) / \Gamma_q(z) = \psi_q(z)$, difference equation, analyticity, real-axis reality,
  and third-order odd Taylor remainder around $z = 1$.

## References

* Aswathy KR, Rickmoy Samanta, *Collective Dynamics of Vortex Clusters in Compact Fluid Domains:
  From Pair Interactions to a Quadrupole Description*, arXiv:2604.07373 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology Asymptotics
open scoped Real

namespace QCalculus

/-! ### Regularity domain -/

/-- Regularity predicate for Jackson's $q$-gamma and $q$-digamma functions: none of the shifted
powers $q^{n + z}$ ($n \in \mathbb{N}$) equals $1$. -/
@[expose] def IsQGammaRegular (q : ℝ) (z : ℂ) : Prop :=
  ∀ n : ℕ, 1 - (q : ℂ) ^ ((n : ℂ) + z) ≠ 0

/-- Definitional characterization of `QCalculus.IsQGammaRegular`. -/
theorem isQGammaRegular_def (q : ℝ) (z : ℂ) :
    IsQGammaRegular q z ↔ ∀ n : ℕ, 1 - (q : ℂ) ^ ((n : ℂ) + z) ≠ 0 :=
  Iff.rfl

/-- Characterization of `QCalculus.IsQGammaRegular` as avoidance of the pole lattice
$\{-n + 2\pi i k / \log q : n \in \mathbb{N},\, k \in \mathbb{Z}\}$. -/
theorem isQGammaRegular_iff_ne_lattice {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    IsQGammaRegular q z ↔
      ∀ (n : ℕ) (k : ℤ),
        z ≠ -(n : ℂ) + (2 * Real.pi * Complex.I * k) / (Real.log q : ℂ) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hlog_ne : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
  rw [isQGammaRegular_def]
  refine forall_congr' fun n ↦ ?_
  rw [ne_eq, sub_eq_zero, eq_comm (a := (1 : ℂ)), Complex.cpow_def_of_ne_zero hqC,
    ← Complex.ofReal_log hq0.le, Complex.exp_eq_one_iff, not_exists]
  refine forall_congr' fun k ↦ not_iff_not.mpr ?_
  constructor
  · intro hk
    have hdiv : ((n : ℂ) + z) = (2 * Real.pi * Complex.I * k) / (Real.log q : ℂ) := by
      rw [eq_div_iff hlog_ne, mul_comm]
      exact hk.trans (by ring)
    linear_combination hdiv
  · intro hzk
    rw [hzk]
    field_simp [hlog_ne]
    ring

/-- Every point in the open right half-plane $\mathrm{Re}(z) > 0$ is $q$-gamma regular when
$0 < q < 1$. -/
theorem isQGammaRegular_of_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    IsQGammaRegular q z := by
  intro n h0
  have hqpow : (q : ℂ) ^ ((n : ℂ) + z) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖(q : ℂ) ^ ((n : ℂ) + z)‖ = 1 := by rw [hqpow, norm_one]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0] at hnorm
  have hre : 0 < ((n : ℂ) + z).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (Real.rpow_lt_one hq0.le hq1 hre).ne hnorm

/-- The point $z = 1$ is $q$-gamma regular for $0 < q < 1$. -/
@[simp]
theorem isQGammaRegular_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : IsQGammaRegular q 1 :=
  isQGammaRegular_of_re_pos hq0 hq1 (by simp)

/-- Forward shift invariance of $q$-gamma regularity: if $z$ is regular and $1 - q^z \neq 0$, then
$z + 1$ is regular. -/
theorem isQGammaRegular_add_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) (hz0 : 1 - (q : ℂ) ^ z ≠ 0) : IsQGammaRegular q (z + 1) := by
  have _ := hq0; have _ := hq1; have _ := hz0
  intro n
  have heq : (n : ℂ) + (z + 1) = ((n + 1 : ℕ) : ℂ) + z := by push_cast; ring
  rw [heq]
  exact hz (n + 1)

/-! ### Local geometric bounds and openness of the regularity locus -/

private lemma exists_nat_rpow_lt_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → q ^ ((n : ℝ) + c) < 1 / 2 := by
  have hlim : Tendsto (fun n : ℕ ↦ q ^ c * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (q ^ c)
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.rpow_add hq0, Real.rpow_natCast, mul_comm]
  exact hN n hn

private lemma exists_open_nhds_geometric {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z₀ : ℂ}
    (hz₀ : IsQGammaRegular q z₀) :
    ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧
      (∀ w ∈ U, IsQGammaRegular q w) ∧
      (∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ), N ≤ n → ∀ w ∈ U,
        ‖(q : ℂ) ^ ((n : ℂ) + w)‖ ≤ C * q ^ n ∧
          1 / 2 ≤ ‖1 - (q : ℂ) ^ ((n : ℂ) + w)‖) := by
  obtain ⟨N, hN⟩ := exists_nat_rpow_lt_half hq0 hq1 (z₀.re - 1)
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  let P : ℕ → Set ℂ := fun n ↦ {w : ℂ | 1 - (q : ℂ) ^ ((n : ℂ) + w) ≠ 0}
  have hP_open (n : ℕ) : IsOpen (P n) := by
    refine isOpen_ne.preimage ?_
    exact continuous_const.sub ((continuous_const.add continuous_id).const_cpow (Or.inl hqC))
  let U : Set ℂ := Metric.ball z₀ 1 ∩ ⋂ n ∈ Finset.range N, P n
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun n _ ↦ hP_open n)
  have hz₀U : z₀ ∈ U := by
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    simp only [Set.mem_iInter, P, Set.mem_ofPred_eq]
    exact fun n _ ↦ hz₀ n
  have hbound : ∀ (n : ℕ), N ≤ n → ∀ w ∈ U,
      ‖(q : ℂ) ^ ((n : ℂ) + w)‖ ≤ q ^ (z₀.re - 1) * q ^ n ∧
        1 / 2 ≤ ‖1 - (q : ℂ) ^ ((n : ℂ) + w)‖ := by
    intro n hn w hw
    have hw_ball : dist w z₀ < 1 := hw.1
    have hre_ge : z₀.re - 1 ≤ w.re := by
      have habs : |w.re - z₀.re| ≤ dist w z₀ := by
        simpa [Complex.dist_eq, Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
      linarith [(abs_le.mp (habs.trans hw_ball.le)).1]
    have hnorm_eq : ‖(q : ℂ) ^ ((n : ℂ) + w)‖ = q ^ ((n : ℝ) + w.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      simp
    have hle1 : q ^ ((n : ℝ) + w.re) ≤ q ^ ((n : ℝ) + (z₀.re - 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
    have hrew : q ^ ((n : ℝ) + (z₀.re - 1)) = q ^ (z₀.re - 1) * q ^ n := by
      rw [Real.rpow_add hq0, Real.rpow_natCast, mul_comm]
    have hlt_half : ‖(q : ℂ) ^ ((n : ℂ) + w)‖ < 1 / 2 := by
      rw [hnorm_eq]
      exact hle1.trans_lt (hN n hn)
    have hsub_ge : 1 / 2 ≤ ‖1 - (q : ℂ) ^ ((n : ℂ) + w)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((q : ℂ) ^ ((n : ℂ) + w))
      rw [norm_one] at htri
      linarith
    exact ⟨by rw [hnorm_eq]; exact hle1.trans_eq hrew, hsub_ge⟩
  refine ⟨U, hU_open, hz₀U, fun w hw n ↦ ?_, N, q ^ (z₀.re - 1), Real.rpow_nonneg hq0.le _, hbound⟩
  by_cases hn : N ≤ n
  · intro h0
    have hge := (hbound n hn w hw).2
    rw [h0, norm_zero] at hge
    linarith
  · push Not at hn
    have hmem := hw.2
    simp only [Set.mem_iInter, Finset.mem_range, P, Set.mem_ofPred_eq] at hmem
    exact hmem n hn

private lemma isOpen_isQGammaRegular {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsOpen {z : ℂ | IsQGammaRegular q z} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  obtain ⟨U, hU_open, hz₀U, hU_reg, _⟩ := exists_open_nhds_geometric hq0 hq1 hz₀
  exact Filter.mem_of_superset (hU_open.mem_nhds hz₀U) hU_reg

private lemma differentiableOn_finset_prod (s : Finset ℕ) {U : Set ℂ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun w ↦ ∏ i ∈ s, f i w) U := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun w ↦ ∏ i ∈ insert a s, f i w) = fun w ↦ f a w * ∏ i ∈ s, f i w :=
      funext fun w ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Infinite-product bridge and extensions of `QCalculus.qGamma` -/

private noncomputable def qGammaFactor (q : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (1 - (q : ℂ) ^ ((n : ℂ) + 1)) / (1 - (q : ℂ) ^ ((n : ℂ) + z))

private lemma qGammaFactor_sub_one {q : ℝ} {z : ℂ} (hz : IsQGammaRegular q z) (n : ℕ) :
    qGammaFactor q n z - 1 =
      ((q : ℂ) ^ ((n : ℂ) + z) - (q : ℂ) ^ ((n : ℂ) + 1)) / (1 - (q : ℂ) ^ ((n : ℂ) + z)) := by
  have hden : 1 - (q : ℂ) ^ ((n : ℂ) + z) ≠ 0 := hz n
  dsimp only [qGammaFactor]
  rw [div_sub_one hden]
  ring

private lemma norm_qGammaFactor_sub_one_le {q C : ℝ} (hq0 : 0 < q) {w : ℂ}
    (hw : IsQGammaRegular q w) {n : ℕ}
    (hnum_z : ‖(q : ℂ) ^ ((n : ℂ) + w)‖ ≤ C * q ^ n)
    (hden : 1 / 2 ≤ ‖1 - (q : ℂ) ^ ((n : ℂ) + w)‖) :
    ‖qGammaFactor q n w - 1‖ ≤ 2 * (C + q) * q ^ n := by
  have hnum_1 : ‖(q : ℂ) ^ ((n : ℂ) + 1)‖ = q * q ^ n := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    rw [Real.rpow_add hq0, Real.rpow_natCast, Real.rpow_one, mul_comm]
  rw [qGammaFactor_sub_one hw n, norm_div]
  calc ‖(q : ℂ) ^ ((n : ℂ) + w) - (q : ℂ) ^ ((n : ℂ) + 1)‖ / ‖1 - (q : ℂ) ^ ((n : ℂ) + w)‖
      ≤ (‖(q : ℂ) ^ ((n : ℂ) + w)‖ + ‖(q : ℂ) ^ ((n : ℂ) + 1)‖) / (1 / 2) := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ (C * q ^ n + q * q ^ n) / (1 / 2) := by
        have hnum_1_le := hnum_1.le
        gcongr
    _ = 2 * (C + q) * q ^ n := by ring

private lemma summable_norm_qGammaFactor_sub_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) : Summable (fun n : ℕ ↦ ‖qGammaFactor q n z - 1‖) := by
  obtain ⟨U, _, hzU, _, N, C, _, hbound⟩ := exists_open_nhds_geometric hq0 hq1 hz
  have hgeom : Summable (fun n : ℕ ↦ 2 * (C + q) * q ^ n) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  refine hgeom.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨hnum_z, hden⟩ := hbound n hn z hzU
  simpa only [Real.norm_eq_abs, abs_norm] using
    norm_qGammaFactor_sub_one_le hq0 hz hnum_z hden

/-- Convergence (multipliability) of Jackson's infinite product factors at every regular point
$z$. -/
theorem multipliable_qGammaFactor {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) :
    Multipliable (fun n : ℕ ↦ (1 - (q : ℂ) ^ ((n : ℂ) + 1)) / (1 - (q : ℂ) ^ ((n : ℂ) + z))) := by
  have hm := multipliable_one_add_of_summable (summable_norm_qGammaFactor_sub_one hq0 hq1 hz)
  simpa only [qGammaFactor, add_sub_cancel] using hm

private lemma tprod_eq_zero_mul_complex {f : ℕ → ℂ} (hf0 : Multipliable f)
    (hf1 : Multipliable (fun n : ℕ ↦ f (n + 1))) :
    (∏' n : ℕ, f n) = f 0 * ∏' n : ℕ, f (n + 1) := by
  have h0 : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range (N + 1), f n) atTop (𝓝 (∏' n : ℕ, f n)) :=
    hf0.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have h1 :
      Tendsto (fun N : ℕ ↦ (∏ n ∈ Finset.range N, f (n + 1)) * f 0) atTop
        (𝓝 ((∏' n : ℕ, f (n + 1)) * f 0)) :=
    hf1.hasProd.tendsto_prod_nat.mul_const (f 0)
  have heq : (∏' n : ℕ, f n) = (∏' n : ℕ, f (n + 1)) * f 0 :=
    tendsto_nhds_unique h0 (h1.congr fun N ↦ (Finset.prod_range_succ' f N).symm)
  exact heq.trans (mul_comm _ _)

/-- Infinite-product representation of `QCalculus.qGamma` on the full regularity domain:
$\Gamma_q(z) = (1 - q)^{1 - z} \prod_{n=0}^{\infty} \frac{1 - q^{n + 1}}{1 - q^{n + z}}$. -/
theorem qGamma_eq_mul_tprod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) :
    qGamma q z =
      ((1 - (q : ℂ)) ^ ((1 : ℂ) - z)) *
        ∏' n : ℕ, (1 - (q : ℂ) ^ ((n : ℂ) + 1)) / (1 - (q : ℂ) ^ ((n : ℂ) + z)) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg hq0.le]
    exact hq1
  let g₁ : ℕ → ℂ := fun n ↦ 1 - (q : ℂ) ^ (n + 1) * (q : ℂ)
  let g₂ : ℕ → ℂ := fun n ↦ 1 - (q : ℂ) ^ (n + 1) * (q : ℂ) ^ z
  have hg₁_mult : Multipliable g₁ := by
    have hsum : Summable (fun n : ℕ ↦ ‖g₁ n - 1‖) := by
      have hgeom : Summable (fun n : ℕ ↦ (q ^ 2) * q ^ n) :=
        (summable_geometric_of_lt_one hq0.le hq1).mul_left (q ^ 2)
      refine hgeom.congr fun n ↦ ?_
      have hsub : g₁ n - 1 = -((q : ℂ) ^ (n + 1) * (q : ℂ)) := by
        dsimp only [g₁]
        ring
      rw [hsub, norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le]
      ring
    simpa only [g₁, add_sub_cancel] using multipliable_one_add_of_summable hsum
  have hg₂_mult : Multipliable g₂ := by
    have hsum : Summable (fun n : ℕ ↦ ‖g₂ n - 1‖) := by
      have hgeom : Summable (fun n : ℕ ↦ (q * q ^ z.re) * q ^ n) :=
        (summable_geometric_of_lt_one hq0.le hq1).mul_left (q * q ^ z.re)
      refine hgeom.congr fun n ↦ ?_
      have hsub : g₂ n - 1 = -((q : ℂ) ^ (n + 1) * (q : ℂ) ^ z) := by
        dsimp only [g₂]
        ring
      rw [hsub, norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le,
        Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      ring
    simpa only [g₂, add_sub_cancel] using multipliable_one_add_of_summable hsum
  have hg₂_succ_mult : Multipliable (fun n : ℕ ↦ g₂ (n + 1)) := by
    have hsum : Summable (fun n : ℕ ↦ ‖g₂ (n + 1) - 1‖) := by
      have hgeom : Summable (fun n : ℕ ↦ (q ^ 2 * q ^ z.re) * q ^ n) :=
        (summable_geometric_of_lt_one hq0.le hq1).mul_left (q ^ 2 * q ^ z.re)
      refine hgeom.congr fun n ↦ ?_
      have hsub : g₂ (n + 1) - 1 = -((q : ℂ) ^ (n + 2) * (q : ℂ) ^ z) := by
        dsimp only [g₂]
        ring
      rw [hsub, norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le,
        Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      ring
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum
  have hg₂_ne : (∏' n : ℕ, g₂ n) ≠ 0 := by
    have ha : ∀ k : ℕ, ((q : ℂ) ^ z * (q : ℂ)) * (q : ℂ) ^ k ≠ 1 := by
      intro k heq
      have hpow : ((q : ℂ) ^ z * (q : ℂ)) * (q : ℂ) ^ k = (q : ℂ) ^ (((k + 1 : ℕ) : ℂ) + z) := by
        rw [Complex.cpow_add _ _ hqC, Complex.cpow_natCast, pow_succ']
        ring
      rw [hpow] at heq
      exact hz (k + 1) (sub_eq_zero.mpr heq.symm)
    have hpoch_ne : TauCeti.qPochhammerInf ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq_norm ha
    rw [TauCeti.qPochhammerInf_def] at hpoch_ne
    have h0 : 1 - (q : ℂ) ^ z * (q : ℂ) = g₂ 0 := by
      dsimp only [g₂]
      rw [zero_add, pow_one, mul_comm]
    have htail (n : ℕ) : 1 - (q : ℂ) ^ (n + 1) * ((q : ℂ) ^ z * (q : ℂ)) = g₂ (n + 1) := by
      dsimp only [g₂]
      rw [pow_succ']
      ring
    rw [h0] at hpoch_ne
    simp_rw [htail] at hpoch_ne
    have hshift₂ : (∏' n : ℕ, g₂ n) = g₂ 0 * ∏' n : ℕ, g₂ (n + 1) :=
      tprod_eq_zero_mul_complex hg₂_mult hg₂_succ_mult
    rwa [← hshift₂] at hpoch_ne
  have hdiv_eq (n : ℕ) : g₁ n / g₂ n = qGammaFactor q (n + 1) z := by
    dsimp only [g₁, g₂, qGammaFactor]
    have hp1 : (q : ℂ) ^ (((n + 1 : ℕ) : ℂ) + 1) = (q : ℂ) ^ (n + 1) * (q : ℂ) := by
      rw [Complex.cpow_add _ _ hqC, Complex.cpow_natCast, Complex.cpow_one]
    have hpz : (q : ℂ) ^ (((n + 1 : ℕ) : ℂ) + z) = (q : ℂ) ^ (n + 1) * (q : ℂ) ^ z := by
      rw [Complex.cpow_add _ _ hqC, Complex.cpow_natCast]
    rw [hp1, hpz]
  have hfac0 : (1 - (q : ℂ)) / (1 - (q : ℂ) ^ z) = qGammaFactor q 0 z := by
    simp [qGammaFactor]
  have hm := multipliable_qGammaFactor hq0 hq1 hz
  have hm_succ : Multipliable (fun n : ℕ ↦ qGammaFactor q (n + 1) z) := by
    have hdiv_mult : Multipliable (fun n : ℕ ↦ g₁ n / g₂ n) := hg₁_mult.div₀ hg₂_mult hg₂_ne
    simpa only [hdiv_eq] using hdiv_mult
  have hshift_f :
      (∏' n : ℕ, qGammaFactor q n z) = qGammaFactor q 0 z * ∏' n : ℕ, qGammaFactor q (n + 1) z :=
    tprod_eq_zero_mul_complex hm hm_succ
  have hprod₁ : (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * (q : ℂ))) = ∏' n : ℕ, g₁ n := rfl
  have hprod₂ : (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * (q : ℂ) ^ z)) = ∏' n : ℕ, g₂ n := rfl
  have hprod_f :
      (∏' n : ℕ, ((1 - (q : ℂ) ^ ((n : ℂ) + 1)) / (1 - (q : ℂ) ^ ((n : ℂ) + z)))) =
        ∏' n : ℕ, qGammaFactor q n z := rfl
  rw [qGamma_def, TauCeti.qPochhammerInf_def (q : ℂ) (q : ℂ),
    TauCeti.qPochhammerInf_def ((q : ℂ) ^ z) (q : ℂ), hprod₁, hprod₂, hprod_f]
  have h1q_cast : ((1 - q : ℝ) : ℂ) = 1 - (q : ℂ) := by push_cast; rfl
  rw [h1q_cast]
  have halg (A B C D E : ℂ) : A * (B * C) / (D * E) = A * ((B / D) * (C / E)) := by ring
  rw [halg, hfac0, ← hg₁_mult.tprod_div₀ hg₂_mult hg₂_ne]
  simp_rw [hdiv_eq]
  rw [← hshift_f]

/-- Nonvanishing of `QCalculus.qGamma` at every regular point $z$ for $0 < q < 1$. -/
theorem qGamma_ne_zero_of_isQGammaRegular {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) : qGamma q z ≠ 0 := by
  rw [qGamma_eq_mul_tprod hq0 hq1 hz]
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := by
    rw [sub_ne_zero, ← Complex.ofReal_one, ne_eq, Complex.ofReal_inj]
    exact hq1.ne'
  have hpre : ((1 - (q : ℂ)) ^ ((1 : ℂ) - z)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1q)
  have hfac_ne (n : ℕ) : 1 + (qGammaFactor q n z - 1) ≠ 0 := by
    rw [add_sub_cancel]
    exact div_ne_zero (isQGammaRegular_one hq0 hq1 n) (hz n)
  have hprod : (∏' n : ℕ, qGammaFactor q n z) ≠ 0 := by
    simpa only [add_sub_cancel] using
      tprod_one_add_ne_zero_of_summable hfac_ne (summable_norm_qGammaFactor_sub_one hq0 hq1 hz)
  exact mul_ne_zero hpre hprod

/-- Functional shift equation for `QCalculus.qGamma` at every regular point $z$:
$\Gamma_q(z + 1) = \frac{1 - q^z}{1 - q} \Gamma_q(z)$. -/
theorem qGamma_add_one_of_isQGammaRegular {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) (hz0 : 1 - (q : ℂ) ^ z ≠ 0) :
    qGamma q (z + 1) = ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ))) * qGamma q z := by
  have hz1 : IsQGammaRegular q (z + 1) := isQGammaRegular_add_one hq0 hq1 hz hz0
  have hm1 := (multipliable_qGammaFactor hq0 hq1 hz1).hasProd.tendsto_prod_nat
  have hm0 := (multipliable_qGammaFactor hq0 hq1 hz).hasProd.tendsto_prod_nat
  let a : ℕ → ℂ := fun n ↦ 1 - (q : ℂ) ^ ((n : ℂ) + z)
  have ha_ne (n : ℕ) : a n ≠ 0 := hz n
  have hpart (N : ℕ) :
      (∏ n ∈ Finset.range N, qGammaFactor q n (z + 1)) =
        (∏ n ∈ Finset.range N, qGammaFactor q n z) * (a 0 / a N) := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_mul]
      exact (div_self (ha_ne 0)).symm
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]
      have hN := ha_ne N
      have hN1 := ha_ne (N + 1)
      have hfac : qGammaFactor q N (z + 1) = qGammaFactor q N z * (a N / a (N + 1)) := by
        dsimp only [qGammaFactor, a] at hN ⊢
        have heq : (N : ℂ) + (z + 1) = ((N + 1 : ℕ) : ℂ) + z := by push_cast; ring
        rw [heq, div_mul_div_cancel₀ hN]
      rw [hfac]
      field_simp [hN, hN1]
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    have hnorm_lim : Tendsto (fun N : ℕ ↦ ‖(q : ℂ) ^ ((N : ℂ) + z)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ q ^ z.re * q ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (q ^ z.re)
      refine h1.congr fun N ↦ ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      simp only [Complex.add_re, Complex.natCast_re]
      rw [Real.rpow_add hq0, Real.rpow_natCast, mul_comm]
    have hpow_lim : Tendsto (fun N : ℕ ↦ (q : ℂ) ^ ((N : ℂ) + z)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
    simpa only [a, sub_zero] using tendsto_const_nhds.sub hpow_lim
  have hquot_lim : Tendsto (fun N : ℕ ↦ a 0 / a N) atTop (𝓝 (a 0)) := by
    have h0 := (tendsto_const_nhds (x := a 0)).div ha_lim one_ne_zero
    rwa [div_one] at h0
  have hprod_lim :
      Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, qGammaFactor q n (z + 1)) atTop
        (𝓝 ((∏' n : ℕ, qGammaFactor q n z) * a 0)) :=
    (hm0.mul hquot_lim).congr fun N ↦ (hpart N).symm
  have hprod_eq : (∏' n : ℕ, qGammaFactor q n (z + 1)) = (∏' n : ℕ, qGammaFactor q n z) * a 0 :=
    tendsto_nhds_unique hm1 hprod_lim
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := by
    rw [sub_ne_zero, ← Complex.ofReal_one, ne_eq, Complex.ofReal_inj]
    exact hq1.ne'
  rw [qGamma_eq_mul_tprod hq0 hq1 hz1, qGamma_eq_mul_tprod hq0 hq1 hz]
  change ((1 - (q : ℂ)) ^ ((1 : ℂ) - (z + 1))) * (∏' n : ℕ, qGammaFactor q n (z + 1)) =
    ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ))) *
      (((1 - (q : ℂ)) ^ ((1 : ℂ) - z)) * (∏' n : ℕ, qGammaFactor q n z))
  rw [hprod_eq, show (1 : ℂ) - (z + 1) = ((1 : ℂ) - z) - 1 by ring,
    Complex.cpow_sub _ _ h1q, Complex.cpow_one]
  have ha0 : a 0 = 1 - (q : ℂ) ^ z := by simp [a]
  rw [ha0]
  ring

/-! ### Jackson's complex $q$-digamma function -/

/-- Jackson's complex $q$-digamma function $\psi_q(z) = \Gamma_q'(z) / \Gamma_q(z)$ for
$0 < q < 1$:
$\psi_q(z) = -\log(1 - q) + (\log q) \sum_{n=0}^{\infty} \frac{q^{n + z}}{1 - q^{n + z}}$. -/
@[expose] noncomputable def qDigamma (q : ℝ) (z : ℂ) : ℂ :=
  -((Real.log (1 - q) : ℝ) : ℂ) +
    (Real.log q : ℂ) * ∑' n : ℕ, (q : ℂ) ^ ((n : ℂ) + z) / (1 - (q : ℂ) ^ ((n : ℂ) + z))

/-- Definitional formula for `QCalculus.qDigamma`. -/
theorem qDigamma_def (q : ℝ) (z : ℂ) :
    qDigamma q z =
      -((Real.log (1 - q) : ℝ) : ℂ) +
        (Real.log q : ℂ) * ∑' n : ℕ, (q : ℂ) ^ ((n : ℂ) + z) / (1 - (q : ℂ) ^ ((n : ℂ) + z)) :=
  rfl

private noncomputable def qDigammaTerm (q : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (q : ℂ) ^ ((n : ℂ) + z) / (1 - (q : ℂ) ^ ((n : ℂ) + z))

/-- Summability of the series defining `QCalculus.qDigamma` at every regular point $z$. -/
theorem summable_qDigammaTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) :
    Summable (fun n : ℕ ↦ (q : ℂ) ^ ((n : ℂ) + z) / (1 - (q : ℂ) ^ ((n : ℂ) + z))) := by
  obtain ⟨U, _, hzU, _, N, C, _, hbound⟩ := exists_open_nhds_geometric hq0 hq1 hz
  have hgeom : Summable (fun n : ℕ ↦ 2 * C * q ^ n) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  refine hgeom.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨hnum, hden⟩ := hbound n hn z hzU
  rw [norm_div]
  calc ‖(q : ℂ) ^ ((n : ℂ) + z)‖ / ‖1 - (q : ℂ) ^ ((n : ℂ) + z)‖
      ≤ (C * q ^ n) / (1 / 2) := by gcongr
    _ = 2 * C * q ^ n := by ring

private lemma differentiableOn_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (qGamma q) {z : ℂ | IsQGammaRegular q z} := by
  intro z₀ hz₀
  obtain ⟨U, hU_open, hz₀U, hU_reg, N, C, _, hbound⟩ := exists_open_nhds_geometric hq0 hq1 hz₀
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := by
    rw [sub_ne_zero, ← Complex.ofReal_one, ne_eq, Complex.ofReal_inj]
    exact hq1.ne'
  have hpre : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - (q : ℂ)) ^ ((1 : ℂ) - w)) z₀ :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl h1q)
  have hfac_diff (n : ℕ) : DifferentiableOn ℂ (qGammaFactor q n) U := by
    intro w hw
    have hd_den : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - (q : ℂ) ^ ((n : ℂ) + u)) w :=
      (differentiableAt_const (1 : ℂ)).sub
        (((differentiableAt_const (n : ℂ)).add differentiableAt_id).const_cpow (Or.inl hqC))
    exact ((differentiableAt_const _).div hd_den (hU_reg w hw n)).differentiableWithinAt
  have hlu :
      HasProdLocallyUniformlyOn (qGammaFactor q) (fun w ↦ ∏' n : ℕ, qGammaFactor q n w) U := by
    have hgeom : Summable (fun n : ℕ ↦ 2 * (C + q) * q ^ n) :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left _
    have hhp := Summable.hasProdLocallyUniformlyOn_nat_one_add
      (f := fun n w ↦ qGammaFactor q n w - 1) hU_open hgeom
      (by
        filter_upwards [eventually_ge_atTop N] with n hn w hw
        obtain ⟨hnum_z, hden⟩ := hbound n hn w hw
        exact norm_qGammaFactor_sub_one_le hq0 (hU_reg w hw) hnum_z hden)
      (fun n ↦ (hfac_diff n).continuousOn.sub continuousOn_const)
    simpa only [add_sub_cancel] using hhp
  have hprod_diffOn : DifferentiableOn ℂ (fun w ↦ ∏' n : ℕ, qGammaFactor q n w) U := by
    rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hlu
    refine hlu.differentiableOn (Eventually.of_forall fun s ↦ ?_) hU_open
    exact differentiableOn_finset_prod s fun n _ ↦ hfac_diff n
  have hprod_diff : DifferentiableAt ℂ (fun w ↦ ∏' n : ℕ, qGammaFactor q n w) z₀ :=
    hprod_diffOn.differentiableAt (hU_open.mem_nhds hz₀U)
  have hev :
      qGamma q =ᶠ[𝓝 z₀]
        fun w : ℂ ↦ ((1 - (q : ℂ)) ^ ((1 : ℂ) - w)) * ∏' n : ℕ, qGammaFactor q n w := by
    filter_upwards [hU_open.mem_nhds hz₀U] with w hw
    exact qGamma_eq_mul_tprod hq0 hq1 (hU_reg w hw)
  exact ((hpre.mul hprod_diff).congr_of_eventuallyEq hev).differentiableWithinAt

/-- Logarithmic derivative identity for Jackson's $q$-gamma function:
$\frac{\Gamma_q'(z)}{\Gamma_q(z)} = \psi_q(z)$. -/
theorem logDeriv_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) : logDeriv (qGamma q) z = qDigamma q z := by
  obtain ⟨U, hU_open, hzU, hU_reg, N, C, _, hbound⟩ := exists_open_nhds_geometric hq0 hq1 hz
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := by
    rw [sub_ne_zero, ← Complex.ofReal_one, ne_eq, Complex.ofReal_inj]
    exact hq1.ne'
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  let pre : ℂ → ℂ := fun w ↦ (1 - (q : ℂ)) ^ ((1 : ℂ) - w)
  let prod : ℂ → ℂ := fun w ↦ ∏' n : ℕ, qGammaFactor q n w
  have hpre_deriv :
      HasDerivAt pre (pre z * (-((Real.log (1 - q) : ℝ) : ℂ))) z := by
    have hd1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
    have hd2 := hd1.const_cpow (Or.inl h1q)
    have hlog1q : Complex.log (1 - (q : ℂ)) = ((Real.log (1 - q) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log h1q_pos.le]
    rw [hlog1q] at hd2
    exact hd2.congr_deriv (by ring)
  have hpre_ne : pre z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h1q)
  have hpre_ld : logDeriv pre z = -((Real.log (1 - q) : ℝ) : ℂ) := by
    rw [logDeriv_apply, hpre_deriv.deriv, mul_div_cancel_left₀ _ hpre_ne]
  have hfac_deriv (n : ℕ) (w : ℂ) (hw : w ∈ U) :
      HasDerivAt (qGammaFactor q n)
        (qGammaFactor q n w * ((Real.log q : ℂ) * qDigammaTerm q n w)) w := by
    have hd_exp : HasDerivAt (fun u : ℂ ↦ (n : ℂ) + u) 1 w :=
      (hasDerivAt_id w).const_add (n : ℂ)
    have hd_cpow :
        HasDerivAt (fun u : ℂ ↦ (q : ℂ) ^ ((n : ℂ) + u))
          ((q : ℂ) ^ ((n : ℂ) + w) * Complex.log (q : ℂ)) w := by
      simpa using hd_exp.const_cpow (Or.inl hqC)
    have hd_den :
        HasDerivAt (fun u : ℂ ↦ 1 - (q : ℂ) ^ ((n : ℂ) + u))
          (-((q : ℂ) ^ ((n : ℂ) + w) * (Real.log q : ℂ))) w := by
      rw [← Complex.ofReal_log hq0.le] at hd_cpow
      exact hd_cpow.const_sub (1 : ℂ)
    have hden_ne : 1 - (q : ℂ) ^ ((n : ℂ) + w) ≠ 0 := hU_reg w hw n
    have hd_q := (hasDerivAt_const w (1 - (q : ℂ) ^ ((n : ℂ) + 1))).div hd_den hden_ne
    refine hd_q.congr_deriv ?_
    dsimp only [qGammaFactor, qDigammaTerm]
    field_simp [hden_ne]
    ring
  have hfac_diff (n : ℕ) : DifferentiableOn ℂ (qGammaFactor q n) U :=
    fun w hw ↦ (hfac_deriv n w hw).differentiableAt.differentiableWithinAt
  have hfac_ne (n : ℕ) : qGammaFactor q n z ≠ 0 := by
    dsimp only [qGammaFactor]
    exact div_ne_zero (isQGammaRegular_one hq0 hq1 n) (hz n)
  have hfac_ld (n : ℕ) : logDeriv (qGammaFactor q n) z = (Real.log q : ℂ) * qDigammaTerm q n z := by
    rw [logDeriv_apply, (hfac_deriv n z hzU).deriv, mul_div_cancel_left₀ _ (hfac_ne n)]
  have hmlu : MultipliableLocallyUniformlyOn (qGammaFactor q) U := by
    have hgeom : Summable (fun n : ℕ ↦ 2 * (C + q) * q ^ n) :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left _
    have hm := Summable.multipliableLocallyUniformlyOn_nat_one_add
      (f := fun n w ↦ qGammaFactor q n w - 1) hU_open hgeom
      (by
        filter_upwards [eventually_ge_atTop N] with n hn w hw
        obtain ⟨hnum_z, hden⟩ := hbound n hn w hw
        exact norm_qGammaFactor_sub_one_le hq0 (hU_reg w hw) hnum_z hden)
      (fun n ↦ (hfac_diff n).continuousOn.sub continuousOn_const)
    simpa only [add_sub_cancel] using hm
  have hprod_ne : prod z ≠ 0 := by
    have hq_ne := qGamma_ne_zero_of_isQGammaRegular hq0 hq1 hz
    rw [qGamma_eq_mul_tprod hq0 hq1 hz] at hq_ne
    exact right_ne_zero_of_mul hq_ne
  have hsum_ld : Summable (fun n : ℕ ↦ logDeriv (qGammaFactor q n) z) := by
    simp_rw [hfac_ld]
    exact (summable_qDigammaTerm hq0 hq1 hz).mul_left (Real.log q : ℂ)
  have hprod_ld : logDeriv prod z = (Real.log q : ℂ) * ∑' n : ℕ, qDigammaTerm q n z := by
    rw [logDeriv_tprod_eq_tsum hU_open hzU hfac_ne hfac_diff hsum_ld hmlu hprod_ne]
    simp_rw [hfac_ld]
    exact tsum_mul_left
  have hprod_diff : DifferentiableAt ℂ prod z := by
    have hlu := hmlu.hasProdLocallyUniformlyOn
    rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hlu
    exact (hlu.differentiableOn (Eventually.of_forall fun s ↦
      differentiableOn_finset_prod s fun n _ ↦ hfac_diff n) hU_open).differentiableAt
      (hU_open.mem_nhds hzU)
  have hev : qGamma q =ᶠ[𝓝 z] fun w ↦ pre w * prod w := by
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    exact qGamma_eq_mul_tprod hq0 hq1 (hU_reg w hw)
  have hld_eq : logDeriv (qGamma q) z = logDeriv (fun w ↦ pre w * prod w) z := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld_eq, logDeriv_fun_mul z hpre_ne hprod_ne hpre_deriv.differentiableAt hprod_diff,
    hpre_ld, hprod_ld, qDigamma_def]
  rfl

/-- Complex derivative of Jackson's $q$-gamma function at every regular point $z$:
$\Gamma_q'(z) = \Gamma_q(z)\,\psi_q(z)$. -/
theorem hasDerivAt_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) : HasDerivAt (qGamma q) (qGamma q z * qDigamma q z) z := by
  have hdiff : DifferentiableAt ℂ (qGamma q) z :=
    (differentiableOn_qGamma hq0 hq1).differentiableAt
      ((isOpen_isQGammaRegular hq0 hq1).mem_nhds hz)
  have hld := logDeriv_qGamma hq0 hq1 hz
  rw [logDeriv_apply] at hld
  have hderiv : deriv (qGamma q) z = qGamma q z * qDigamma q z := by
    rw [(div_eq_iff (qGamma_ne_zero_of_isQGammaRegular hq0 hq1 hz)).mp hld, mul_comm]
  exact hderiv ▸ hdiff.hasDerivAt

/-- Difference equation for Jackson's $q$-digamma function:
$\psi_q(z + 1) - \psi_q(z) = -\frac{(\log q)\,q^z}{1 - q^z}$. -/
theorem qDigamma_add_one_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) (hz0 : 1 - (q : ℂ) ^ z ≠ 0) :
    qDigamma q (z + 1) - qDigamma q z = -((Real.log q : ℂ) * (q : ℂ) ^ z) / (1 - (q : ℂ) ^ z) := by
  have _ := hz0
  have hsum : Summable (fun n : ℕ ↦ qDigammaTerm q n z) := summable_qDigammaTerm hq0 hq1 hz
  have hshift := hsum.tsum_eq_zero_add
  have hterm_shift (n : ℕ) : qDigammaTerm q n (z + 1) = qDigammaTerm q (n + 1) z := by
    dsimp only [qDigammaTerm]
    have heq : (n : ℂ) + (z + 1) = ((n + 1 : ℕ) : ℂ) + z := by push_cast; ring
    rw [heq]
  rw [qDigamma_def, qDigamma_def]
  change (-((Real.log (1 - q) : ℝ) : ℂ) + (Real.log q : ℂ) * ∑' n : ℕ, qDigammaTerm q n (z + 1)) -
    (-((Real.log (1 - q) : ℝ) : ℂ) + (Real.log q : ℂ) * ∑' n : ℕ, qDigammaTerm q n z) =
    -((Real.log q : ℂ) * (q : ℂ) ^ z) / (1 - (q : ℂ) ^ z)
  simp_rw [hterm_shift]
  rw [hshift]
  dsimp only [qDigammaTerm]
  simp only [Nat.cast_zero, zero_add]
  ring

/-- Complex analyticity of Jackson's $q$-digamma function at every regular point $z$. -/
theorem analyticAt_qDigamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : IsQGammaRegular q z) : AnalyticAt ℂ (qDigamma q) z := by
  obtain ⟨U, hU_open, hzU, hU_reg, N, C, _, hbound⟩ := exists_open_nhds_geometric hq0 hq1 hz
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  let f : ℕ → ℂ → ℂ := fun n w ↦ qDigammaTerm q (n + N) w
  have hf_diff (n : ℕ) : DifferentiableOn ℂ (f n) U := by
    intro w hw
    have hd_num : DifferentiableAt ℂ (fun u : ℂ ↦ (q : ℂ) ^ (((n + N : ℕ) : ℂ) + u)) w :=
      (((differentiableAt_const ((n + N : ℕ) : ℂ)).add differentiableAt_id).const_cpow
        (Or.inl hqC))
    have hd_den : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - (q : ℂ) ^ (((n + N : ℕ) : ℂ) + u)) w :=
      (differentiableAt_const (1 : ℂ)).sub hd_num
    exact (hd_num.div hd_den (hU_reg w hw (n + N))).differentiableWithinAt
  have hgeom : Summable (fun n : ℕ ↦ 2 * C * q ^ (n + N)) :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left (2 * C)).comp_injective
      (add_left_injective N)
  have htail_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, f n w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hgeom hf_diff hU_open fun n w hw ↦ ?_
    obtain ⟨hnum, hden⟩ := hbound (n + N) (Nat.le_add_left N n) w hw
    dsimp only [f, qDigammaTerm]
    rw [norm_div]
    calc ‖(q : ℂ) ^ (((n + N : ℕ) : ℂ) + w)‖ / ‖1 - (q : ℂ) ^ (((n + N : ℕ) : ℂ) + w)‖
        ≤ (C * q ^ (n + N)) / (1 / 2) := by gcongr
      _ = 2 * C * q ^ (n + N) := by ring
  have hhead_diff :
      DifferentiableOn ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.range N, qDigammaTerm q n w) U := by
    refine DifferentiableOn.fun_sum fun n _ w hw ↦ ?_
    have hd_num : DifferentiableAt ℂ (fun u : ℂ ↦ (q : ℂ) ^ ((n : ℂ) + u)) w :=
      (((differentiableAt_const (n : ℂ)).add differentiableAt_id).const_cpow (Or.inl hqC))
    have hd_den : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - (q : ℂ) ^ ((n : ℂ) + u)) w :=
      (differentiableAt_const (1 : ℂ)).sub hd_num
    exact (hd_num.div hd_den (hU_reg w hw n)).differentiableWithinAt
  have hsum_diffOn : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, qDigammaTerm q n w) U :=
    (hhead_diff.add htail_diff).congr fun w hw ↦
      ((summable_qDigammaTerm hq0 hq1 (hU_reg w hw)).sum_add_tsum_nat_add N).symm
  have hq_diffOn : DifferentiableOn ℂ (qDigamma q) U :=
    (differentiableOn_const _).add ((differentiableOn_const _).mul hsum_diffOn)
  exact hq_diffOn.analyticAt (hU_open.mem_nhds hzU)

/-- Real-axis reality of Jackson's $q$-digamma function: $\mathrm{Im}\,\psi_q(x) = 0$ for every
regular real point $x \in \mathbb{R}$. -/
@[simp]
theorem im_qDigamma_ofReal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ}
    (hx : IsQGammaRegular q x) : (qDigamma q x).im = 0 := by
  have _ := hq1; have _ := hx
  rw [qDigamma_def]
  have hterm_real (n : ℕ) :
      (q : ℂ) ^ ((n : ℂ) + (x : ℂ)) / (1 - (q : ℂ) ^ ((n : ℂ) + (x : ℂ))) =
        ((q ^ ((n : ℝ) + x) / (1 - q ^ ((n : ℝ) + x)) : ℝ) : ℂ) := by
    have hpow : (q : ℂ) ^ ((n : ℂ) + (x : ℂ)) = ((q ^ ((n : ℝ) + x) : ℝ) : ℂ) := by
      rw [show (n : ℂ) + (x : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow hq0.le]
    rw [hpow]
    push_cast
    rfl
  simp_rw [hterm_real]
  have htsum :
      (∑' n : ℕ, ((q ^ ((n : ℝ) + x) / (1 - q ^ ((n : ℝ) + x)) : ℝ) : ℂ)) =
        ((∑' n : ℕ, q ^ ((n : ℝ) + x) / (1 - q ^ ((n : ℝ) + x)) : ℝ) : ℂ) :=
    (Complex.ofReal_tsum _).symm
  rw [htsum, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.ofReal_im]

/-- Real-axis reality of the derivative of Jackson's $q$-digamma function at $z = 1$:
$\mathrm{Im}\,\psi_q'(1) = 0$. -/
@[simp]
theorem im_deriv_qDigamma_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (deriv (qDigamma q) 1).im = 0 := by
  have hdiff : DifferentiableAt ℂ (qDigamma q) 1 :=
    (analyticAt_qDigamma hq0 hq1 (isQGammaRegular_one hq0 hq1)).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ ↦ qDigamma q (t : ℂ)) (deriv (qDigamma q) 1) 1 := by
    simpa using hdiff.hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ ↦ (qDigamma q (t : ℂ)).im) (deriv (qDigamma q) 1).im 1 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) h1
  have hev : (fun t : ℝ ↦ (qDigamma q (t : ℂ)).im) =ᶠ[𝓝 (1 : ℝ)] 0 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact im_qDigamma_ofReal hq0 hq1 (isQGammaRegular_of_re_pos hq0 hq1 (by simpa using ht))
  have h3 : HasDerivAt (fun t : ℝ ↦ (qDigamma q (t : ℂ)).im) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  exact h2.unique h3

/-- Third-order odd Taylor remainder estimate for Jackson's $q$-digamma function around $z = 1$:
$\psi_q(1 - x) - \psi_q(1 + x) + 2\,\psi_q'(1)\,x = O(x^3)$ as $x \to 0$. -/
theorem isBigO_qDigamma_one_sub_sub_add {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (fun x : ℂ ↦ qDigamma q (1 - x) - qDigamma q (1 + x) + 2 * deriv (qDigamma q) 1 * x)
      =O[𝓝 0] (fun x : ℂ ↦ x ^ 3) := by
  obtain ⟨p, hp⟩ := analyticAt_qDigamma hq0 hq1 (isQGammaRegular_one hq0 hq1)
  have hplus :
      (fun x : ℂ ↦ qDigamma q (1 + x) - p.partialSum 3 x) =O[𝓝 0] (fun x : ℂ ↦ ‖x‖ ^ 3) :=
    hp.isBigO_sub_partialSum_pow 3
  have hminus :
      (fun x : ℂ ↦ qDigamma q (1 - x) - p.partialSum 3 (-x)) =O[𝓝 0] (fun x : ℂ ↦ ‖x‖ ^ 3) := by
    have hcomp :=
      hplus.comp_tendsto (k := fun x : ℂ ↦ -x) (by simpa using continuous_neg.tendsto (0 : ℂ))
    refine hcomp.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · simp [sub_eq_add_neg]
    · simp
  have hdiff := hminus.sub hplus
  have hderiv : p 1 (fun _ ↦ (1 : ℂ)) = deriv (qDigamma q) 1 := hp.deriv.symm
  have halg (x : ℂ) :
      (qDigamma q (1 - x) - p.partialSum 3 (-x)) - (qDigamma q (1 + x) - p.partialSum 3 x) =
        qDigamma q (1 - x) - qDigamma q (1 + x) + 2 * deriv (qDigamma q) 1 * x := by
    have hp_neg (n : ℕ) : p n (fun _ ↦ -x) = (-1 : ℂ) ^ n * p n (fun _ ↦ x) := by
      have h1 := (p n).map_smul_univ (fun _ ↦ (-1 : ℂ)) (fun _ ↦ x)
      simpa [smul_eq_mul] using h1
    have hp1 : p 1 (fun _ ↦ x) = deriv (qDigamma q) 1 * x := by
      have h1 := (p 1).map_smul_univ (fun _ ↦ x) (fun _ ↦ (1 : ℂ))
      simpa [smul_eq_mul, hderiv, mul_comm] using h1
    have hps : p.partialSum 3 (-x) - p.partialSum 3 x = -2 * deriv (qDigamma q) 1 * x := by
      simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hp_neg 0, hp_neg 1, hp_neg 2, hp1]
      ring
    linear_combination -hps
  refine (hdiff.congr_left halg).trans ?_
  refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun x ↦ ?_⟩
  simp [norm_pow]

end QCalculus
