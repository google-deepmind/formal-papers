/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Counting
public import PaperLib.Analysis.Spectral.DirichletMaxMin.WeylBracketing

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Classical Dirichlet Weyl Asymptotic Law on Jordan-Measurable Open Domains

Proves Hermann Weyl's asymptotic law for the Courant–Fischer variational Dirichlet eigenvalues
`dirichletVariationalEigenvalue` and counting function `dirichletCountingLe` on an arbitrary
bounded Jordan-measurable open set $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$,
$\mathrm{vol}(\partial\Omega) = 0$), together with its little-$o$ remainder, asymptotic equivalence,
offset-agnostic discrete eigenvalue asymptotics, and spectral volume recovery formulas.

## Main declarations

* `TauCeti.PDE.dirichletWeylCoeff`, `TauCeti.PDE.dirichletWeylCoeff_def`,
  `TauCeti.PDE.dirichletWeylCoeff_pos`, `TauCeti.PDE.dirichletWeylCoeff_one`,
  `TauCeti.PDE.dirichletWeylCoeff_two`, `TauCeti.PDE.dirichletWeylCoeff_three`: universal
  $d$-dimensional Dirichlet Weyl constant $\omega_d / (2\pi)^d$, positivity in every dimension,
  and closed-form evaluations in dimensions $1$, $2$, and $3$.
* `TauCeti.PDE.tendsto_dirichletCountingLe_div_rpow`: classical counting-function Weyl law
  $\lambda^{-d/2} N_\Omega(\lambda) \to \omega_d \mathrm{vol}(\Omega) / (2\pi)^d$ as
  $\lambda \to \infty$.
* `TauCeti.PDE.isLittleO_dirichletCountingLe_sub_weyl`,
  `TauCeti.PDE.isEquivalent_dirichletCountingLe_weyl`,
  `TauCeti.PDE.tendsto_dirichletCountingLe_div_weyl`: subleading $o(\lambda^{d/2})$ remainder and
  asymptotic equivalence $N_\Omega(\lambda) \sim (\omega_d \mathrm{vol}(\Omega) / (2\pi)^d)
  \lambda^{d/2}$ on nonempty domains.
* `TauCeti.PDE.tendsto_div_dirichletVariationalEigenvalue_rpow_offset`,
  `TauCeti.PDE.tendsto_dirichletVariationalEigenvalue_div_rpow_offset`,
  `TauCeti.PDE.volume_real_eq_lim_counting_div_weylCoeff`,
  `TauCeti.PDE.volume_real_eq_lim_offset_eigenvalues`: offset-agnostic discrete eigenvalue
  asymptotics for $\lambda_{k + k_0}(\Omega)$ ($k_0 \in \mathbb{N}$) and spectral recovery of
  $\mathrm{vol}(\Omega)$.
* `TauCeti.PDE.volume_frontier_openBox_eq_zero`,
  `TauCeti.PDE.tendsto_dirichletCountingLe_unitSquareDomain_div`,
  `TauCeti.PDE.tendsto_dirichletVariationalEigenvalue_unitSquareDomain_div_offset`,
  `TauCeti.PDE.tendsto_dirichletCountingLe_openBox_one_two_three_div_rpow`,
  `TauCeti.PDE.limUnder_offset_eigenvalues_openBox_one_two_three`: Jordan measurability of open
  coordinate boxes and concrete $2$- and $3$-dimensional Weyl-law benchmarks.

## References

* Eldar Sultanow, Andreas Hatziiliou, *Hearing the Sides: Recovering a Planar Rectangle from
  Eigenvalues*, arXiv:2511.23047 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Asymptotics Bornology Filter Function _root_.MeasureTheory Metric Set TopologicalSpace
open scoped Asymptotics ENNReal InnerProductSpace Real Topology

/-! ### Universal $d$-Dimensional Dirichlet Weyl Constant -/

section WeylCoefficient

/-- The universal $d$-dimensional Dirichlet Weyl constant $\omega_d / (2\pi)^d$, where $\omega_d$
is the Lebesgue volume of the Euclidean unit ball in `EuclideanSpace ℝ (Fin d)`. -/
def dirichletWeylCoeff (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal / (2 * Real.pi) ^ d

/-- Definitional unfolding of `TauCeti.PDE.dirichletWeylCoeff`. -/
theorem dirichletWeylCoeff_def (d : ℕ) :
    dirichletWeylCoeff d =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal / (2 * Real.pi) ^ d := by
  rw [dirichletWeylCoeff]

/-- For every dimension $d \in \mathbb{N}$, `dirichletWeylCoeff d` is strictly positive. -/
theorem dirichletWeylCoeff_pos (d : ℕ) : 0 < dirichletWeylCoeff d := by
  rw [dirichletWeylCoeff_def]
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  exact div_pos (ENNReal.toReal_pos hball_pos.ne' measure_ball_lt_top.ne)
    (pow_pos (mul_pos two_pos Real.pi_pos) d)

/-- Closed-form evaluation in dimension $1$: $\mathrm{dirichletWeylCoeff}(1) = 1 / \pi$. -/
theorem dirichletWeylCoeff_one : dirichletWeylCoeff 1 = 1 / Real.pi := by
  rw [dirichletWeylCoeff_def, EuclideanSpace.volume_ball, Fintype.card_fin]
  have hGamma : Real.Gamma ((1 : ℕ) / 2 + 1 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Nat.cast_one, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [ENNReal.ofReal_one, one_pow, one_mul, hGamma, pow_one,
    show Real.sqrt Real.pi / (1 / 2 * Real.sqrt Real.pi) = 2 by field_simp,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- Closed-form evaluation in dimension $2$: $\mathrm{dirichletWeylCoeff}(2) = 1 / (4\pi)$. -/
theorem dirichletWeylCoeff_two : dirichletWeylCoeff 2 = 1 / (4 * Real.pi) := by
  rw [dirichletWeylCoeff_def, EuclideanSpace.volume_ball, Fintype.card_fin]
  have hGamma : Real.Gamma ((2 : ℕ) / 2 + 1 : ℝ) = 1 := by
    rw [show ((2 : ℕ) / 2 + 1 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  rw [ENNReal.ofReal_one, one_pow, one_mul, hGamma, div_one, Real.sq_sqrt Real.pi_pos.le,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  field_simp [Real.pi_ne_zero]; ring

/-- Closed-form evaluation in dimension $3$: $\mathrm{dirichletWeylCoeff}(3) = 1 / (6\pi^2)$. -/
theorem dirichletWeylCoeff_three : dirichletWeylCoeff 3 = 1 / (6 * Real.pi ^ 2) := by
  rw [dirichletWeylCoeff_def, EuclideanSpace.volume_ball, Fintype.card_fin]
  have hGamma : Real.Gamma ((3 : ℕ) / 2 + 1 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show ((3 : ℕ) / 2 + 1 : ℝ) = (1 / 2 + 1) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpow : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [ENNReal.ofReal_one, one_pow, one_mul, hGamma, hpow,
    show Real.pi * Real.sqrt Real.pi / (3 / 4 * Real.sqrt Real.pi) = 4 / 3 * Real.pi by
      field_simp,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [Real.pi_ne_zero]; ring

end WeylCoefficient

/-! ### Counting-Function Weyl Asymptotic Law -/

section CountingWeylLaw

private lemma tendsto_one_add_inv_rpow (a : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 + x⁻¹) ^ a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_inv_atTop_zero
  rw [add_zero] at h1
  simpa only [Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp h1

private lemma tendsto_one_sub_inv_rpow (a : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 - x⁻¹) ^ a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_zero
  rw [sub_zero] at h1
  simpa only [Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp h1

private lemma volume_real_pos_of_isBounded {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
  ENNReal.toReal_pos (Omega.isOpen.measure_pos volume hne).ne' hbd.measure_lt_top.ne

private lemma eventually_gt_dirichletCountingLe_div_rpow {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {b : ℝ}
    (hb : b < dirichletWeylCoeff d * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal) :
    ∀ᶠ lam : ℝ in atTop,
      b < (dirichletCountingLe Omega lam : ℝ) / lam ^ ((d : ℝ) / 2) := by
  rcases lt_or_ge b 0 with hb_neg | hb_nn
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact hb_neg.trans_le (div_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hlam _).le)
  set C : ℝ := dirichletWeylCoeff d
  set V : ℝ := (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal
  have hC : 0 < C := dirichletWeylCoeff_pos d
  have hbC : b / C < V := (div_lt_iff₀ hC).mpr (by linarith)
  have hbc_nn : 0 ≤ b / C := div_nonneg hb_nn hC.le
  set q : ℝ := (b / C + V) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hq_lt : q < V := by dsimp only [q]; linarith
  have hb_lt_Cq : b < C * q := by
    have hlt : b / C < q := by dsimp only [q]; linarith
    rwa [div_lt_iff₀ hC, mul_comm] at hlt
  obtain ⟨n, hn⟩ := ((tendsto_order.mp (tendsto_card_innerCubeGrid_mul_pow hbd)).1 q hq_lt).exists
  set r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by positivity
  let J := innerCubeGrid Omega hbd r
  have hJ_vol : q < (J.card : ℝ) * r ^ d := hn
  have hJ_pos : 1 ≤ J.card := by
    by_contra h0
    have hJ0 : J.card = 0 := by omega
    rw [hJ0, Nat.cast_zero, zero_mul] at hJ_vol
    linarith
  let Npos (lam : ℝ) : ℕ :=
    {m : Fin d → ℕ | (∀ i, 0 < m i) ∧ ∑ i : Fin d, ((m i : ℝ) * Real.pi / r) ^ 2 ≤ lam}.ncard
  have hlim_box : Tendsto (fun lam : ℝ ↦ (Npos lam : ℝ) / lam ^ ((d : ℝ) / 2)) atTop
      (𝓝 (C * r ^ d)) := by
    have h := tendsto_posOrthantEllipsoid_ncard_div_rpow (d := d) (L := fun _ ↦ r) (fun _ ↦ hr)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_mul_eq_mul_div,
      ← dirichletWeylCoeff_def] at h
    exact h
  have hlim_J : Tendsto (fun lam : ℝ ↦ (J.card : ℝ) * ((Npos lam : ℝ) / lam ^ ((d : ℝ) / 2)))
      atTop (𝓝 (C * ((J.card : ℝ) * r ^ d))) := by
    simpa only [show (J.card : ℝ) * (C * r ^ d) = C * ((J.card : ℝ) * r ^ d) by ring] using
      hlim_box.const_mul (J.card : ℝ)
  have hb_lt_lim : b < C * ((J.card : ℝ) * r ^ d) :=
    hb_lt_Cq.trans (mul_lt_mul_of_pos_left hJ_vol hC)
  have hCrd_pos : 0 < C * r ^ d := mul_pos hC (pow_pos hr d)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_order.mp hlim_box).1 0 hCrd_pos,
    (tendsto_order.mp hlim_J).1 b hb_lt_lim] with lam hlam hN_pos hJ_gt
  have hN1 : 1 ≤ Npos lam := by
    have hcast_pos : (0 : ℝ) < (Npos lam : ℝ) :=
      (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hlam _)).mp hN_pos
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hcast_pos)
  let a : (Fin d → ℤ) → Fin d → ℝ := fun k i ↦ r * (k i : ℝ)
  let b_end : (Fin d → ℤ) → Fin d → ℝ := fun k i ↦ r * ((k i : ℝ) + 1)
  have hab : ∀ k ∈ J, ∀ i, a k i < b_end k i := fun _ _ _ ↦ by dsimp only [a, b_end]; linarith
  have hsub : ∀ k ∈ J, openBox (a k) (b_end k) ≤ Omega := fun k hk ↦ by
    simpa only [scaledUnitOpenCube_def, a, b_end] using (mem_innerCubeGrid_iff hr).mp hk
  have hdisj : (J : Set (Fin d → ℤ)).PairwiseDisjoint
      (fun k ↦ (openBox (a k) (b_end k) : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun k₁ _ k₂ _ hne_k ↦ by
      have hd : Disjoint (scaledUnitOpenCube r k₁ : Set (EuclideanSpace ℝ (Fin d)))
          (scaledUnitOpenCube r k₂ : Set (EuclideanSpace ℝ (Fin d))) :=
        pairwise_disjoint_scaledUnitOpenCube hr hne_k
      simpa only [scaledUnitOpenCube_def, a, b_end] using hd
  have hsum_eq : (∑ k ∈ J,
      {m : Fin d → ℕ | (∀ i, 0 < m i) ∧
        ∑ i : Fin d, ((m i : ℝ) * Real.pi / (b_end k i - a k i)) ^ 2 ≤ lam}.ncard) =
      J.card * Npos lam := by
    have hterm : ∀ k : Fin d → ℤ,
        {m : Fin d → ℕ | (∀ i, 0 < m i) ∧
          ∑ i : Fin d, ((m i : ℝ) * Real.pi / (b_end k i - a k i)) ^ 2 ≤ lam}.ncard =
        Npos lam := fun k ↦ by
      have hdiff : ∀ i : Fin d, b_end k i - a k i = r := fun i ↦ by dsimp only [a, b_end]; ring
      simp_rw [hdiff]; rfl
    simp_rw [hterm, Finset.sum_const, smul_eq_mul]
  have hJN_pos : 1 ≤ J.card * Npos lam := Nat.mul_pos hJ_pos hN1
  have heig_le : dirichletVariationalEigenvalue Omega (J.card * Npos lam) ≤ lam := by
    have h := dirichletVariationalEigenvalue_le_of_disjoint_openBox hab hsub hdisj
      (lam := lam) (by rwa [hsum_eq])
    rwa [hsum_eq] at h
  have hcnt_ge : J.card * Npos lam ≤ dirichletCountingLe Omega lam :=
    (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hne
      (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne lam) hJN_pos).mp heig_le
  have hdiv_le : (J.card : ℝ) * ((Npos lam : ℝ) / lam ^ ((d : ℝ) / 2)) ≤
      (dirichletCountingLe Omega lam : ℝ) / lam ^ ((d : ℝ) / 2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt_ge) (Real.rpow_pos_of_pos hlam _).le
  exact hJ_gt.trans_le hdiv_le

private lemma eventually_lt_dirichletCountingLe_div_rpow {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0)
    {b : ℝ}
    (hb : dirichletWeylCoeff d * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal < b) :
    ∀ᶠ lam : ℝ in atTop,
      (dirichletCountingLe Omega lam : ℝ) / lam ^ ((d : ℝ) / 2) < b := by
  set C : ℝ := dirichletWeylCoeff d
  set V : ℝ := (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal
  have hC : 0 < C := dirichletWeylCoeff_pos d
  have hVbC : V < b / C := (lt_div_iff₀ hC).mpr (by linarith)
  set q : ℝ := (V + b / C) / 2
  have hVq : V < q := by dsimp only [q]; linarith
  have hCq_lt : C * q < b := by
    have hlt : q < b / C := by dsimp only [q]; linarith
    rwa [lt_div_iff₀ hC, mul_comm] at hlt
  obtain ⟨n, hn⟩ :=
    ((tendsto_order.mp (tendsto_card_outerCubeGrid_mul_pow hbd hfront)).2 q hVq).exists
  set r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by positivity
  let K := outerCubeGrid Omega hbd r
  have hK_vol : (K.card : ℝ) * r ^ d < q := hn
  let Mfreq (μ : ℝ) : ℕ :=
    {m : Fin d → ℕ | Real.pi ^ 2 * ∑ i : Fin d, (m i : ℝ) ^ 2 < μ * r ^ 2}.ncard
  have hlim_cube : Tendsto
      (fun lam : ℝ ↦ (Mfreq (lam + 1) : ℝ) / (lam + 1) ^ ((d : ℝ) / 2)) atTop
      (𝓝 (C * r ^ d)) := by
    have h := (tendsto_nonnegCubeFreq_ncard_div_rpow (d := d) hr).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    rw [← div_mul_eq_mul_div, ← dirichletWeylCoeff_def] at h
    simpa only [Function.comp_def, id_eq] using h
  have hlim_K : Tendsto
      (fun lam : ℝ ↦
        (K.card : ℝ) * ((Mfreq (lam + 1) : ℝ) / (lam + 1) ^ ((d : ℝ) / 2)) *
          (1 + lam⁻¹) ^ ((d : ℝ) / 2))
      atTop (𝓝 (C * ((K.card : ℝ) * r ^ d))) := by
    have h := (hlim_cube.const_mul (K.card : ℝ)).mul (tendsto_one_add_inv_rpow ((d : ℝ) / 2))
    simpa only [show (K.card : ℝ) * (C * r ^ d) * 1 = C * ((K.card : ℝ) * r ^ d) by ring] using h
  have hlim_lt_b : C * ((K.card : ℝ) * r ^ d) < b :=
    (mul_lt_mul_of_pos_left hK_vol hC).trans hCq_lt
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_order.mp hlim_K).2 b hlim_lt_b] with lam hlam hK_lt
  have heig_ge := le_dirichletVariationalEigenvalue_of_scaledUnitOpenCube_cover hne hr K
    (volume_diff_biUnion_outerCubeGrid_eq_zero hbd hr) (lam + 1)
  have hlt_eig : lam < dirichletVariationalEigenvalue Omega (K.card * Mfreq (lam + 1) + 1) :=
    (lt_add_one lam).trans_le heig_ge
  have hcnt_lt : dirichletCountingLe Omega lam < K.card * Mfreq (lam + 1) + 1 :=
    (lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt hne
      (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne lam)
      (Nat.succ_le_succ (Nat.zero_le _))).mp hlt_eig
  have hcnt_le : (dirichletCountingLe Omega lam : ℝ) ≤ (K.card : ℝ) * (Mfreq (lam + 1) : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp hcnt_lt
  have hpow_pos : 0 < lam ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
  have hpow1_pos : 0 < (lam + 1) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hratio_eq : (lam + 1) ^ ((d : ℝ) / 2) / lam ^ ((d : ℝ) / 2) =
      (1 + lam⁻¹) ^ ((d : ℝ) / 2) := by
    rw [← Real.div_rpow (by linarith) hlam.le, add_div, div_self hlam.ne', one_div]
  have hdiv_le : (dirichletCountingLe Omega lam : ℝ) / lam ^ ((d : ℝ) / 2) ≤
      (K.card : ℝ) * ((Mfreq (lam + 1) : ℝ) / (lam + 1) ^ ((d : ℝ) / 2)) *
        (1 + lam⁻¹) ^ ((d : ℝ) / 2) := by
    calc (dirichletCountingLe Omega lam : ℝ) / lam ^ ((d : ℝ) / 2)
        ≤ ((K.card : ℝ) * (Mfreq (lam + 1) : ℝ)) / lam ^ ((d : ℝ) / 2) :=
          div_le_div_of_nonneg_right hcnt_le hpow_pos.le
      _ = (K.card : ℝ) * ((Mfreq (lam + 1) : ℝ) / (lam + 1) ^ ((d : ℝ) / 2)) *
            ((lam + 1) ^ ((d : ℝ) / 2) / lam ^ ((d : ℝ) / 2)) := by
          field_simp [hpow_pos.ne', hpow1_pos.ne']
      _ = (K.card : ℝ) * ((Mfreq (lam + 1) : ℝ) / (lam + 1) ^ ((d : ℝ) / 2)) *
            (1 + lam⁻¹) ^ ((d : ℝ) / 2) := by rw [hratio_eq]
  exact hdiv_le.trans_lt hK_lt

/-- **Classical $d$-dimensional Dirichlet Weyl asymptotic law**: for any bounded open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with Jordan-null boundary
$\mathrm{vol}(\partial\Omega) = 0$,
$\lambda^{-d/2} N_\Omega(\lambda) \to \mathrm{dirichletWeylCoeff}(d) \cdot \mathrm{vol}(\Omega)$
as $\lambda \to \infty$. -/
theorem tendsto_dirichletCountingLe_div_rpow {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    Tendsto
      (fun lam : ℝ ↦ (dirichletCountingLe Omega lam : ℝ) / lam ^ ((d : ℝ) / 2))
      atTop
      (𝓝 (dirichletWeylCoeff d *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal)) := by
  rcases (Omega : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hempty | hne
  · have hbot : Omega = ⊥ := Opens.ext hempty
    subst hbot
    simp only [dirichletCountingLe_bot, Nat.cast_zero, zero_div, Opens.coe_bot, measure_empty,
      ENNReal.toReal_zero, mul_zero]
    exact tendsto_const_nhds
  · exact tendsto_order.mpr
      ⟨fun _ hb ↦ eventually_gt_dirichletCountingLe_div_rpow hbd hne hb,
        fun _ hb ↦ eventually_lt_dirichletCountingLe_div_rpow hbd hne hfront hb⟩

/-- **Subleading little-$o$ remainder form of the Dirichlet Weyl law**: for any bounded open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with $\mathrm{vol}(\partial\Omega) = 0$,
$N_\Omega(\lambda) - \mathrm{dirichletWeylCoeff}(d) \cdot \mathrm{vol}(\Omega) \cdot \lambda^{d/2}
= o(\lambda^{d/2})$ as $\lambda \to \infty$. -/
theorem isLittleO_dirichletCountingLe_sub_weyl {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    (fun lam : ℝ ↦
      (dirichletCountingLe Omega lam : ℝ) -
        dirichletWeylCoeff d *
          (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal *
          lam ^ ((d : ℝ) / 2)) =o[atTop]
      (fun lam : ℝ ↦ lam ^ ((d : ℝ) / 2)) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam h0
    exact absurd h0 (Real.rpow_pos_of_pos hlam _).ne')]
  have hsub := (tendsto_dirichletCountingLe_div_rpow hbd hfront).sub
    (tendsto_const_nhds (x := dirichletWeylCoeff d *
      (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hlam _).ne']

/-- **Asymptotic equivalence form of the Dirichlet Weyl law**: for any nonempty bounded open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with $\mathrm{vol}(\partial\Omega) = 0$,
$N_\Omega(\lambda) \sim \mathrm{dirichletWeylCoeff}(d) \cdot \mathrm{vol}(\Omega) \cdot
\lambda^{d/2}$ as $\lambda \to \infty$. -/
theorem isEquivalent_dirichletCountingLe_weyl {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    (fun lam : ℝ ↦ (dirichletCountingLe Omega lam : ℝ)) ~[atTop]
      (fun lam : ℝ ↦
        dirichletWeylCoeff d *
          (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal *
          lam ^ ((d : ℝ) / 2)) :=
  (isLittleO_dirichletCountingLe_sub_weyl hbd hfront).const_mul_right
    (mul_pos (dirichletWeylCoeff_pos d) (volume_real_pos_of_isBounded hbd hne)).ne'

/-- **Ratio-limit form of the Dirichlet Weyl law**: for any nonempty bounded open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with $\mathrm{vol}(\partial\Omega) = 0$,
$N_\Omega(\lambda) / \bigl(\mathrm{dirichletWeylCoeff}(d) \cdot \mathrm{vol}(\Omega) \cdot
\lambda^{d/2}\bigr) \to 1$ as $\lambda \to \infty$. -/
theorem tendsto_dirichletCountingLe_div_weyl {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    Tendsto
      (fun lam : ℝ ↦
        (dirichletCountingLe Omega lam : ℝ) /
          (dirichletWeylCoeff d *
            (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal *
            lam ^ ((d : ℝ) / 2)))
      atTop (𝓝 1) := by
  have hCV_ne : dirichletWeylCoeff d *
      (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ≠ 0 :=
    (mul_pos (dirichletWeylCoeff_pos d) (volume_real_pos_of_isBounded hbd hne)).ne'
  have h := (tendsto_dirichletCountingLe_div_rpow hbd hfront).div_const
    (dirichletWeylCoeff d * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal)
  rw [div_self hCV_ne] at h
  exact h.congr fun lam ↦ by rw [div_div, mul_comm (lam ^ ((d : ℝ) / 2))]

end CountingWeylLaw

/-! ### Offset-Agnostic Eigenvalue Asymptotics and Spectral Volume Recovery -/

section EigenvalueAndVolumeAsymptotics

private lemma tendsto_nat_div_dirichletVariationalEigenvalue_rpow {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) / dirichletVariationalEigenvalue Omega n ^ ((d : ℝ) / 2))
      atTop
      (𝓝 (dirichletWeylCoeff d *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal)) := by
  let eig : ℕ → ℝ := dirichletVariationalEigenvalue Omega
  have heig_top : Tendsto eig atTop atTop :=
    tendsto_dirichletVariationalEigenvalue_atTop_of_isBounded hbd hne
  have heig_sub_top : Tendsto (fun n : ℕ ↦ eig n - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) heig_top
  have hweyl := tendsto_dirichletCountingLe_div_rpow hbd hfront
  have hup_lim : Tendsto
      (fun n : ℕ ↦ (dirichletCountingLe Omega (eig n) : ℝ) / eig n ^ ((d : ℝ) / 2))
      atTop
      (𝓝 (dirichletWeylCoeff d *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal)) :=
    hweyl.comp heig_top
  have hlow_lim : Tendsto
      (fun n : ℕ ↦
        ((dirichletCountingLe Omega (eig n - 1) : ℝ) / (eig n - 1) ^ ((d : ℝ) / 2)) *
          (1 - (eig n)⁻¹) ^ ((d : ℝ) / 2))
      atTop
      (𝓝 (dirichletWeylCoeff d *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal)) := by
    simpa only [Function.comp_def, mul_one] using
      (hweyl.comp heig_sub_top).mul ((tendsto_one_sub_inv_rpow ((d : ℝ) / 2)).comp heig_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ), heig_top.eventually_gt_atTop (1 : ℝ)]
      with n hn1 heig1
    have hlt : eig n - 1 < eig n := sub_lt_self _ zero_lt_one
    have hcnt_lt : dirichletCountingLe Omega (eig n - 1) < n :=
      (lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt hne
        (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne (eig n - 1))
        hn1).mp hlt
    have hcnt_le : (dirichletCountingLe Omega (eig n - 1) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hcnt_lt.le
    have hpos_eig : 0 < eig n := zero_lt_one.trans heig1
    have hpos_sub : 0 < eig n - 1 := sub_pos.mpr heig1
    have hpow_pos : 0 < eig n ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hpos_eig _
    have hpow_sub_pos : 0 < (eig n - 1) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hpos_sub _
    have hratio : (eig n - 1) ^ ((d : ℝ) / 2) / eig n ^ ((d : ℝ) / 2) =
        (1 - (eig n)⁻¹) ^ ((d : ℝ) / 2) := by
      rw [← Real.div_rpow hpos_sub.le hpos_eig.le, sub_div, div_self hpos_eig.ne', one_div]
    calc ((dirichletCountingLe Omega (eig n - 1) : ℝ) / (eig n - 1) ^ ((d : ℝ) / 2)) *
          (1 - (eig n)⁻¹) ^ ((d : ℝ) / 2)
        = ((dirichletCountingLe Omega (eig n - 1) : ℝ) / (eig n - 1) ^ ((d : ℝ) / 2)) *
            ((eig n - 1) ^ ((d : ℝ) / 2) / eig n ^ ((d : ℝ) / 2)) := by rw [hratio]
      _ = (dirichletCountingLe Omega (eig n - 1) : ℝ) / eig n ^ ((d : ℝ) / 2) := by
          field_simp [hpow_pos.ne', hpow_sub_pos.ne']
      _ ≤ (n : ℝ) / eig n ^ ((d : ℝ) / 2) := div_le_div_of_nonneg_right hcnt_le hpow_pos.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ), heig_top.eventually_gt_atTop (0 : ℝ)]
      with n hn1 heig0
    have hcnt_ge : n ≤ dirichletCountingLe Omega (eig n) :=
      le_dirichletCountingLe_self hne hn1
        (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne (eig n))
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt_ge)
      (Real.rpow_pos_of_pos heig0 _).le

/-- **Offset-agnostic discrete Weyl law for eigenvalue ratios**: for any nonempty bounded open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with $\mathrm{vol}(\partial\Omega) = 0$ and any fixed
index offset $k_0 \in \mathbb{N}$,
$k / \lambda_{k + k_0}(\Omega)^{d/2} \to \mathrm{dirichletWeylCoeff}(d) \cdot
\mathrm{vol}(\Omega)$ as $k \to \infty$. -/
theorem tendsto_div_dirichletVariationalEigenvalue_rpow_offset {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0)
    (k₀ : ℕ) :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ) / dirichletVariationalEigenvalue Omega (k + k₀) ^ ((d : ℝ) / 2))
      atTop
      (𝓝 (dirichletWeylCoeff d *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal)) := by
  have hshift := (tendsto_nat_div_dirichletVariationalEigenvalue_rpow hbd hne hfront).comp
    (tendsto_add_atTop_nat k₀)
  have hrat : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + k₀ : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 + (k₀ : ℝ) * (k : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      have hden : Tendsto (fun k : ℕ ↦ 1 + (k₀ : ℝ) * (k : ℝ)⁻¹) atTop (𝓝 (1 + (k₀ : ℝ) * 0)) :=
        tendsto_const_nhds.add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (k₀ : ℝ))
      rw [mul_zero, add_zero] at hden
      simpa only [inv_one] using hden.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hk_ne]
  have hprod := hrat.mul hshift
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk1
  dsimp only [Function.comp_apply]
  have hkk₀_ne : ((k + k₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hkk₀_ne]

/-- **Offset-agnostic Weyl eigenvalue growth law**: for any nonempty bounded open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with $\mathrm{vol}(\partial\Omega) = 0$ and any fixed
index offset $k_0 \in \mathbb{N}$,
$\lambda_{k + k_0}(\Omega) / k^{2/d} \to 4\pi^2 / \bigl(\omega_d \,
\mathrm{vol}(\Omega)\bigr)^{2/d}$ as $k \to \infty$. -/
theorem tendsto_dirichletVariationalEigenvalue_div_rpow_offset {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0)
    (k₀ : ℕ) :
    Tendsto
      (fun k : ℕ ↦ dirichletVariationalEigenvalue Omega (k + k₀) / (k : ℝ) ^ ((2 : ℝ) / d))
      atTop
      (𝓝 (4 * Real.pi ^ 2 /
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal) ^ ((2 : ℝ) / d))) := by
  set C : ℝ := dirichletWeylCoeff d
  set V : ℝ := (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal
  set ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hC : 0 < C := dirichletWeylCoeff_pos d
  have hV : 0 < V := volume_real_pos_of_isBounded hbd hne
  have hω : 0 < ω := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne
  have hCV : 0 < C * V := mul_pos hC hV
  have hrpow := (Real.continuousAt_rpow_const (C * V) (-((2 : ℝ) / d))
    (Or.inl hCV.ne')).tendsto.comp
      (tendsto_div_dirichletVariationalEigenvalue_rpow_offset hbd hne hfront k₀)
  have hlim_eq : (C * V) ^ (-((2 : ℝ) / d)) = 4 * Real.pi ^ 2 / (ω * V) ^ ((2 : ℝ) / d) := by
    have hCV_eq : C * V = (ω * V) / (2 * Real.pi) ^ d := by
      dsimp only [C]; rw [dirichletWeylCoeff_def, div_mul_eq_mul_div]
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    rw [Real.rpow_neg hCV.le, hCV_eq,
      Real.div_rpow (mul_pos hω hV).le (pow_pos h2pi_pos d).le, inv_div,
      ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_mul h2pi_pos.le,
      mul_div_cancel₀ _ hd_ne, Real.rpow_two]
    ring
  rw [hlim_eq] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk1
  dsimp only [Function.comp_apply]
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
  have heig_pos : 0 < dirichletVariationalEigenvalue Omega (k + k₀) :=
    dirichletVariationalEigenvalue_pos_of_isBounded hbd hne (by omega)
  have hpow_pos : 0 < dirichletVariationalEigenvalue Omega (k + k₀) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos heig_pos _
  rw [Real.rpow_neg (div_pos hk_pos hpow_pos).le, Real.div_rpow hk_pos.le hpow_pos.le, inv_div,
    ← Real.rpow_mul heig_pos.le,
    show (d : ℝ) / 2 * ((2 : ℝ) / d) = 1 by field_simp [hd_ne], Real.rpow_one]

/-- **Spectral recovery of Lebesgue volume from the counting function**: for any bounded open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with $\mathrm{vol}(\partial\Omega) = 0$,
$\mathrm{vol}(\Omega) = \lim_{\lambda \to \infty}
N_\Omega(\lambda) / \bigl(\mathrm{dirichletWeylCoeff}(d) \cdot \lambda^{d/2}\bigr)$. -/
theorem volume_real_eq_lim_counting_div_weylCoeff {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal =
      limUnder atTop (fun lam : ℝ ↦
        (dirichletCountingLe Omega lam : ℝ) /
          (dirichletWeylCoeff d * lam ^ ((d : ℝ) / 2))) := by
  have h := (tendsto_dirichletCountingLe_div_rpow hbd hfront).div_const (dirichletWeylCoeff d)
  rw [mul_div_cancel_left₀ _ (dirichletWeylCoeff_pos d).ne'] at h
  exact (h.congr fun lam ↦ by rw [div_div, mul_comm]).limUnder_eq.symm

/-- **Offset-agnostic spectral recovery of Lebesgue volume from eigenvalues**: for any nonempty
bounded open set $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with
$\mathrm{vol}(\partial\Omega) = 0$ and any fixed index offset $k_0 \in \mathbb{N}$,
$\mathrm{vol}(\Omega) = \lim_{k \to \infty}
k / \bigl(\mathrm{dirichletWeylCoeff}(d) \cdot \lambda_{k + k_0}(\Omega)^{d/2}\bigr)$. -/
theorem volume_real_eq_lim_offset_eigenvalues {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfront : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0)
    (k₀ : ℕ) :
    (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal =
      limUnder atTop (fun k : ℕ ↦
        (k : ℝ) /
          (dirichletWeylCoeff d *
            dirichletVariationalEigenvalue Omega (k + k₀) ^ ((d : ℝ) / 2))) := by
  have h := (tendsto_div_dirichletVariationalEigenvalue_rpow_offset hbd hne hfront k₀).div_const
    (dirichletWeylCoeff d)
  rw [mul_div_cancel_left₀ _ (dirichletWeylCoeff_pos d).ne'] at h
  exact (h.congr fun k ↦ by rw [div_div, mul_comm]).limUnder_eq.symm

end EigenvalueAndVolumeAsymptotics

/-! ### Jordan Measurability of Open Boxes and Concrete $2$D / $3$D Benchmarks -/

section ConcreteBenchmarks

/-- Every open coordinate box $\prod_{i \in \iota} (a_i, b_i)$ on a finite index type $\iota$ has
Lebesgue-null topological boundary. -/
theorem volume_frontier_openBox_eq_zero {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    volume (frontier (openBox a b : Set (EuclideanSpace ℝ ι))) = 0 := by
  classical
  have hhyp : ∀ (i : ι) (c : ℝ), volume {x : EuclideanSpace ℝ ι | x i = c} = 0 := fun i c ↦ by
    rw [show {x : EuclideanSpace ℝ ι | x i = c} =
        {x | ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = c} by
      ext x; simp]
    exact Measure.addHaar_setOf_inner_eq volume (by simp : EuclideanSpace.single i (1 : ℝ) ≠ 0) c
  refine measure_mono_null (t := ⋃ i : ι, ({x | x i = a i} ∪ {x | x i = b i})) (fun x hx ↦ ?_)
    (measure_iUnion_null fun i ↦ measure_union_null (hhyp i (a i)) (hhyp i (b i)))
  obtain ⟨i, hxi⟩ := mem_frontier_openBox_exists_eq a b hx
  exact mem_iUnion.mpr ⟨i, hxi⟩

/-- Concrete $2$-dimensional Weyl counting benchmark on the planar unit square $(0, 1)^2$:
$N_{(0, 1)^2}(\lambda) / \lambda \to 1 / (4\pi)$ as $\lambda \to \infty$. -/
theorem tendsto_dirichletCountingLe_unitSquareDomain_div :
    Tendsto
      (fun lam : ℝ ↦ (dirichletCountingLe unitSquareDomain lam : ℝ) / lam)
      atTop (𝓝 (1 / (4 * Real.pi))) := by
  have hbd : IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitSquareDomain_def]; exact isBounded_openBox _ _
  have hfr : volume (frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    rw [unitSquareDomain_def]; exact volume_frontier_openBox_eq_zero _ _
  have hvol : (volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 1 := by
    rw [unitSquareDomain_def, volume_real_openBox (fun _ ↦ zero_le_one)]; norm_num
  have h := tendsto_dirichletCountingLe_div_rpow hbd hfr
  rw [dirichletWeylCoeff_two, hvol, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

/-- Concrete $2$-dimensional offset-agnostic eigenvalue benchmark on $(0, 1)^2$: for every offset
$k_0 \in \mathbb{N}$, $\lambda_{k + k_0}((0, 1)^2) / k \to 4\pi$ as $k \to \infty$. -/
theorem tendsto_dirichletVariationalEigenvalue_unitSquareDomain_div_offset (k₀ : ℕ) :
    Tendsto
      (fun k : ℕ ↦ dirichletVariationalEigenvalue unitSquareDomain (k + k₀) / (k : ℝ))
      atTop (𝓝 (4 * Real.pi)) := by
  have hbd : IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitSquareDomain_def]; exact isBounded_openBox _ _
  have hne : (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    rw [unitSquareDomain_def, nonempty_openBox_iff]; exact fun _ ↦ zero_lt_one
  have hfr : volume (frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    rw [unitSquareDomain_def]; exact volume_frontier_openBox_eq_zero _ _
  have hvol : (volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 1 := by
    rw [unitSquareDomain_def, volume_real_openBox (fun _ ↦ zero_le_one)]; norm_num
  have hball : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal = Real.pi := by
    have hc := dirichletWeylCoeff_two
    rw [dirichletWeylCoeff_def] at hc
    have h2pi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos two_pos Real.pi_pos).ne'
    have := (div_eq_iff h2pi).mp hc
    calc (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
        = 1 / (4 * Real.pi) * (2 * Real.pi) ^ 2 := this
      _ = Real.pi := by field_simp [Real.pi_ne_zero]; ring
  have h := tendsto_dirichletVariationalEigenvalue_div_rpow_offset hbd hne hfr k₀
  rw [hball, hvol, mul_one, show (2 : ℝ) / (2 : ℕ) = 1 by norm_num, Real.rpow_one,
    show 4 * Real.pi ^ 2 / Real.pi = 4 * Real.pi by field_simp [Real.pi_ne_zero]] at h
  exact h.congr fun k ↦ by rw [Real.rpow_one]

/-- Concrete $3$-dimensional Weyl counting benchmark on the box $(0, 1) \times (0, 2) \times
(0, 3)$ of volume $6$:
$\lambda^{-3/2} N_{(0,1)\times(0,2)\times(0,3)}(\lambda) \to 1 / \pi^2$ as $\lambda \to \infty$. -/
theorem tendsto_dirichletCountingLe_openBox_one_two_three_div_rpow :
    Tendsto
      (fun lam : ℝ ↦
        (dirichletCountingLe (openBox (![0, 0, 0] : Fin 3 → ℝ) ![1, 2, 3]) lam : ℝ) /
          lam ^ ((3 : ℝ) / 2))
      atTop (𝓝 (1 / Real.pi ^ 2)) := by
  let a : Fin 3 → ℝ := ![0, 0, 0]
  let b : Fin 3 → ℝ := ![1, 2, 3]
  have hab_le : ∀ i : Fin 3, a i ≤ b i := fun i ↦ by fin_cases i <;> norm_num [a, b]
  have hvol : (volume (openBox a b : Set (EuclideanSpace ℝ (Fin 3)))).toReal = 6 := by
    rw [volume_real_openBox hab_le, Fin.prod_univ_three]; norm_num [a, b]
  have h := tendsto_dirichletCountingLe_div_rpow (isBounded_openBox a b)
    (volume_frontier_openBox_eq_zero a b)
  rw [dirichletWeylCoeff_three, hvol,
    show (1 : ℝ) / (6 * Real.pi ^ 2) * 6 = 1 / Real.pi ^ 2 by field_simp [Real.pi_ne_zero]] at h
  exact h

/-- Concrete $3$-dimensional offset-agnostic spectral volume recovery on
$(0, 1) \times (0, 2) \times (0, 3)$: for every offset $k_0 \in \mathbb{N}$, the Weyl eigenvalue
limit recovers the exact volume $6$. -/
theorem limUnder_offset_eigenvalues_openBox_one_two_three (k₀ : ℕ) :
    limUnder atTop
      (fun k : ℕ ↦
        (k : ℝ) /
          (dirichletWeylCoeff 3 *
            dirichletVariationalEigenvalue
              (openBox (![0, 0, 0] : Fin 3 → ℝ) ![1, 2, 3]) (k + k₀) ^ ((3 : ℝ) / 2))) = 6 := by
  let a : Fin 3 → ℝ := ![0, 0, 0]
  let b : Fin 3 → ℝ := ![1, 2, 3]
  have hab : ∀ i : Fin 3, a i < b i := fun i ↦ by fin_cases i <;> norm_num [a, b]
  have hne : (openBox a b : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
    (nonempty_openBox_iff a b).mpr hab
  have hvol : (volume (openBox a b : Set (EuclideanSpace ℝ (Fin 3)))).toReal = 6 := by
    rw [volume_real_openBox (fun i ↦ (hab i).le), Fin.prod_univ_three]; norm_num [a, b]
  have hv := (volume_real_eq_lim_offset_eigenvalues (isBounded_openBox a b) hne
    (volume_frontier_openBox_eq_zero a b) k₀).symm
  simpa only [Nat.cast_ofNat, a, b, hvol] using hv

end ConcreteBenchmarks

end TauCeti.PDE
