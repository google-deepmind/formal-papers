/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.PolynomialHeatOp
public import Mathlib.FieldTheory.Separable

import PaperLib.Analysis.KineticTransport.BackwardHeatPolynomials
import Mathlib.Topology.Algebra.Polynomial

/-!
# Strict Backward-Heat Smoothing of Multiple Real Roots

This module proves that for any strict backward-heat parameter $s > 0$, the operator
$\mathcal{T}_{-s} = \exp(-\frac{s}{2}\partial_X^2)$ maps every nonzero real-rooted polynomial
$P \in \mathbb{R}[X]$ to a separable polynomial with strictly simple real roots
(`nodup_roots_heatPolyOp_neg`, `separable_heatPolyOp_neg`).

## Main declarations

- `KineticTransport.nodup_roots_heatPolyOp_neg`
- `KineticTransport.separable_heatPolyOp_neg`

## References

* Huang Qian, Chen Yihong, Yong Wen-An, *Discrete-velocity-direction models of BGK-type with
  minimum entropy: I. Basic idea*, arXiv:2206.00572 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace KineticTransport

open Filter Topology Polynomial

private lemma splits_iterate_derivative (n : ℕ) {P : ℝ[X]} (hP : P.Splits) :
    (Polynomial.derivative^[n] P).Splits := by
  induction n generalizing P with
  | zero => exact hP
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (splits_derivative hP)

private lemma rootMultiplicity_derivative_of_pos {F : ℝ[X]} (hF : F ≠ 0) {x₀ : ℝ}
    (hm : 1 ≤ F.rootMultiplicity x₀) :
    Polynomial.derivative F ≠ 0 ∧
      (Polynomial.derivative F).rootMultiplicity x₀ = F.rootMultiplicity x₀ - 1 := by
  let m := F.rootMultiplicity x₀
  obtain ⟨G, hFG, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF x₀
  change F = (X - C x₀) ^ m * G at hFG
  have hGx : G.eval x₀ ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hder : Polynomial.derivative F =
      (X - C x₀) ^ (m - 1) * (C (m : ℝ) * G + (X - C x₀) * Polynomial.derivative G) := by
    conv_lhs => rw [hFG, Polynomial.derivative_mul, hm_eq]
    rw [Polynomial.derivative_pow_succ, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, ← hm_eq]
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_eq.symm
    have hC : C (((m - 1 : ℕ) : ℝ) + 1) = C (m : ℝ) := by rw [hcast]
    simp only [Polynomial.C_add, C_eq_natCast, map_one] at hC ⊢
    rw [hC, show (X - C x₀) ^ m = (X - C x₀) ^ (m - 1) * (X - C x₀) by rw [← pow_succ, ← hm_eq]]
    ring
  let H := C (m : ℝ) * G + (X - C x₀) * Polynomial.derivative G
  have hHx : H.eval x₀ ≠ 0 := by
    simp only [H, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hGx
  have hF'0 : Polynomial.derivative F ≠ 0 := by
    rw [hder]
    exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x₀))
      (fun h0 ↦ hHx (by dsimp [H]; rw [h0, Polynomial.eval_zero]))
  refine ⟨hF'0, ?_⟩
  rw [hder, Polynomial.rootMultiplicity_mul (hder ▸ hF'0),
    Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero hHx, add_zero]

private lemma iterate_derivative_rootMultiplicity_two {F : ℝ[X]} (hF : F ≠ 0) {x₀ : ℝ}
    {k : ℕ} (hm : F.rootMultiplicity x₀ = k + 2) :
    Polynomial.derivative^[k] F ≠ 0 ∧
      (Polynomial.derivative^[k] F).rootMultiplicity x₀ = 2 := by
  induction k generalizing F with
  | zero => exact ⟨hF, hm⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hF', hm'⟩ := rootMultiplicity_derivative_of_pos hF (by rw [hm]; omega)
    exact ih hF' (by omega)

private lemma tail_bound_heatPolyOp (S₀ : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x ∈ Set.Icc a b, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      |∑ j ∈ Finset.Ico 2 (S₀.natDegree + 1),
        ((δ / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] S₀).eval x| ≤
        δ ^ 2 * M₂ := by
  have hI_nonemp : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  have hbd_each : ∀ j : ℕ, ∃ B_j : ℝ, 0 ≤ B_j ∧
      ∀ x ∈ Set.Icc a b, |(Polynomial.derivative^[2 * j] S₀).eval x| /
        (2 ^ j * (j.factorial : ℝ)) ≤ B_j := by
    intro j
    let f : ℝ → ℝ := fun x ↦ |(Polynomial.derivative^[2 * j] S₀).eval x| /
      (2 ^ j * (j.factorial : ℝ))
    have hf : ContinuousOn f (Set.Icc a b) :=
      ((continuous_abs.comp (Polynomial.continuous (Polynomial.derivative^[2 * j] S₀))).div_const
        _).continuousOn
    obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn hI_nonemp hf
    exact ⟨f xm, by positivity, fun x hx ↦ hxm hx⟩
  choose B hB_nonneg hB using hbd_each
  refine ⟨∑ j ∈ Finset.Ico 2 (S₀.natDegree + 1), B j,
    Finset.sum_nonneg fun j _ ↦ hB_nonneg j, fun x hx δ hδ0 hδ1 ↦ ?_⟩
  rw [Finset.mul_sum]
  calc |∑ j ∈ Finset.Ico 2 (S₀.natDegree + 1),
          ((δ / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] S₀).eval x|
      ≤ ∑ j ∈ Finset.Ico 2 (S₀.natDegree + 1),
          |((δ / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] S₀).eval x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico 2 (S₀.natDegree + 1), δ ^ 2 * B j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hδj : δ ^ j ≤ δ ^ 2 := pow_le_pow_of_le_one hδ0 hδ1 hj.1
        have hrew : |((δ / 2) ^ j / (j.factorial : ℝ)) *
            (Polynomial.derivative^[2 * j] S₀).eval x| =
            δ ^ j * (|(Polynomial.derivative^[2 * j] S₀).eval x| /
              (2 ^ j * (j.factorial : ℝ))) := by
          rw [div_pow, div_div, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hδ0 j),
            abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j * (j.factorial : ℝ))]
          ring
        rw [hrew]
        exact mul_le_mul hδj (hB j x hx) (by positivity) (sq_nonneg δ)

private lemma eval_heatPolyOp_pos_on_Icc {S₀ H₁ : ℝ[X]} {x₀ a l r M₂ δ : ℝ}
    (hS0 : S₀ = (X - C x₀) ^ 2 * H₁)
    (hball : ∀ x ∈ Set.Icc l r, 0 < H₁.eval x ∧ a < (Polynomial.derivative^[2] S₀).eval x)
    (hM₂ : ∀ x ∈ Set.Icc l r, ∀ δ' : ℝ, 0 ≤ δ' → δ' ≤ 1 →
      |∑ j ∈ Finset.Ico 2 (S₀.natDegree + 1),
        ((δ' / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] S₀).eval x| ≤
        δ' ^ 2 * M₂)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδsmall : δ * M₂ < a / 4) :
    ∀ x ∈ Set.Icc l r, 0 < (heatPolyOp δ S₀).eval x := by
  intro x hx
  have hx_ball := hball x hx
  have hH1 : H₁ ≠ 0 := fun h0 ↦ by simp [h0] at hx_ball
  have hS0deg : 2 ≤ S₀.natDegree := by
    rw [hS0, Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x₀)) hH1,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    omega
  have hsplit : (heatPolyOp δ S₀).eval x =
      S₀.eval x + (δ / 2) * (Polynomial.derivative^[2] S₀).eval x +
        ∑ j ∈ Finset.Ico 2 (S₀.natDegree + 1),
          ((δ / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] S₀).eval x := by
    rw [heatPolyOp_def, Polynomial.eval_finsetSum]
    have hunion : Finset.range (S₀.natDegree + 1) =
        {0, 1} ∪ Finset.Ico 2 (S₀.natDegree + 1) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (S₀.natDegree + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hj1 hj2
      omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_pair zero_ne_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_self one_ne_zero, one_mul, Nat.mul_zero, Function.iterate_zero_apply, pow_one,
      Nat.factorial_one, div_one, Nat.mul_one]
  have hS0_nonneg : 0 ≤ S₀.eval x := by
    rw [hS0, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact mul_nonneg (sq_nonneg _) hx_ball.1.le
  have htail := neg_abs_le
    (∑ j ∈ Finset.Ico 2 (S₀.natDegree + 1),
      ((δ / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] S₀).eval x)
  have htail2 := hM₂ x hx δ hδ0.le hδ1
  have habs_nn : 0 ≤ δ ^ 2 * M₂ := (abs_nonneg _).trans htail2
  have hdiv : (δ / 2) * a < (δ / 2) * (Polynomial.derivative^[2] S₀).eval x :=
    mul_lt_mul_of_pos_left hx_ball.2 (half_pos hδ0)
  have hsmall' : δ ^ 2 * M₂ < δ * a / 4 := by nlinarith
  rw [hsplit]
  linarith

private lemma heatPolyOp_pos_shift_tendsto_coeff (R₀ : ℝ[X]) {δseq : ℕ → ℝ}
    (hδ : Tendsto δseq atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n ↦ (heatPolyOp (δseq n) R₀).coeff j) atTop (𝓝 (R₀.coeff j)) := by
  simp_rw [heatPolyOp_def, Polynomial.finsetSum_coeff]
  have h0 : R₀.coeff j = (heatPolyOp 0 R₀).coeff j := by rw [heatPolyOp_zero]
  rw [h0, heatPolyOp_def, Polynomial.finsetSum_coeff]
  refine tendsto_finsetSum _ fun m _ ↦ ?_
  simp only [Polynomial.coeff_C_mul]
  exact (((hδ.div_const 2).pow m).div_const (m.factorial : ℝ)).mul tendsto_const_nhds

private lemma absurd_rootMultiplicity_two_heatPolyOp_neg {s x₀ : ℝ} (hs : 0 < s)
    (P₀ R₀ : ℝ[X]) (hP0m : P₀.Monic) (hP0s : P₀.Splits) (hR0_eq : R₀ = heatPolyOp (-s) P₀)
    (hR0_mult : R₀.rootMultiplicity x₀ = 2) : False := by
  have hR0m : R₀.Monic := hR0_eq ▸ Monic.heatPolyOp hP0m (-s)
  obtain ⟨H, hR0H, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd R₀ hR0m.ne_zero x₀
  rw [hR0_mult] at hR0H
  have hHx₀ : H.eval x₀ ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let σ : ℝ := if 0 < H.eval x₀ then 1 else -1
  let S₀ : ℝ[X] := C σ * R₀
  let H₁ : ℝ[X] := C σ * H
  have hH1x₀ : 0 < H₁.eval x₀ := by
    dsimp [H₁, σ]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    split_ifs with hpos
    · linarith
    · have hneg : H.eval x₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hHx₀
      linarith
  have hS0_eq : S₀ = (X - C x₀) ^ 2 * H₁ := by dsimp [S₀, H₁]; rw [hR0H]; ring
  have hS0''_x₀ : (Polynomial.derivative^[2] S₀).eval x₀ = 2 * H₁.eval x₀ := by
    change (Polynomial.derivative (Polynomial.derivative S₀)).eval x₀ = 2 * H₁.eval x₀
    rw [hS0_eq]
    simp only [sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, map_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero]
    ring
  let a := H₁.eval x₀
  have hev1 : ∀ᶠ x in 𝓝 x₀, 0 < H₁.eval x :=
    (Polynomial.continuous H₁).continuousAt.eventually (lt_mem_nhds hH1x₀)
  have hev2 : ∀ᶠ x in 𝓝 x₀, a < (Polynomial.derivative^[2] S₀).eval x := by
    refine (Polynomial.continuous (Polynomial.derivative^[2] S₀)).continuousAt.eventually
      (lt_mem_nhds ?_)
    dsimp only
    rw [hS0''_x₀]
    linarith
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  have hball_Icc : ∀ x ∈ Set.Icc (x₀ - η / 2) (x₀ + η / 2),
      0 < H₁.eval x ∧ a < (Polynomial.derivative^[2] S₀).eval x := fun x hx ↦ by
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨M₂, _, hM₂⟩ := tail_bound_heatPolyOp S₀ (by linarith : x₀ - η / 2 ≤ x₀ + η / 2)
  let δseq : ℕ → ℝ := fun n ↦ s / (n + 2 : ℝ)
  let Q : ℕ → ℝ[X] := fun n ↦ heatPolyOp (-(s - δseq n)) P₀
  have hQeq : ∀ n, Q n = heatPolyOp (δseq n) R₀ := fun n ↦ by
    dsimp [Q]
    rw [hR0_eq, heatPolyOp_comp, show δseq n + -s = -(s - δseq n) by ring]
  have hQs : ∀ n, (Q n).Splits := fun n ↦ by
    apply splits_heatPolyOp_neg _ hP0s
    have : s / (n + 2 : ℝ) ≤ s := div_le_self hs.le (by linarith)
    dsimp [δseq]
    linarith
  have hδ_lim : Tendsto δseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  obtain ⟨w, z, ψ, hψ, hz_root, hzw, hR0_prod⟩ :=
    exists_roots_tendsto_of_tendsto_monic_splits (fun n ↦ Monic.heatPolyOp hP0m _)
      (fun n ↦ natDegree_heatPolyOp _ P₀) hQs hR0m (hR0_eq ▸ natDegree_heatPolyOp (-s) P₀)
      (fun j _ ↦ by simpa only [← hQeq] using heatPolyOp_pos_shift_tendsto_coeff R₀ hδ_lim j)
  have hx0_eval : R₀.eval x₀ = 0 := by rw [hR0H]; simp
  rw [hR0_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hx0_eval
  obtain ⟨i₀, _, hi₀⟩ := hx0_eval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi₀
  have hzi₀ : Tendsto (fun n ↦ z n i₀) atTop (𝓝 x₀) := hi₀ ▸ hzw i₀
  have hev_z : ∀ᶠ n in atTop, z n i₀ ∈ Set.Icc (x₀ - η / 2) (x₀ + η / 2) :=
    hzi₀.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hδψ_lim : Tendsto (fun n ↦ δseq (ψ n)) atTop (𝓝 0) := hδ_lim.comp hψ.tendsto_atTop
  have hev_δ1 : ∀ᶠ n in atTop, δseq (ψ n) ≤ 1 := hδψ_lim.eventually (ge_mem_nhds zero_lt_one)
  have hev_δ2 : ∀ᶠ n in atTop, δseq (ψ n) * M₂ < a / 4 := by
    have h0 : Tendsto (fun n ↦ δseq (ψ n) * M₂) atTop (𝓝 0) := by
      simpa using hδψ_lim.mul (tendsto_const_nhds (x := M₂))
    exact h0.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hNz, hN1, hN2⟩ := (hev_z.and (hev_δ1.and hev_δ2)).exists
  have hδpos : 0 < δseq (ψ N) := by dsimp [δseq]; positivity
  have hS_pos := eval_heatPolyOp_pos_on_Icc hS0_eq hball_Icc hM₂
    hδpos hN1 hN2 (z N i₀) hNz
  have hrel : (heatPolyOp (δseq (ψ N)) S₀).eval (z N i₀) =
      σ * (heatPolyOp (δseq (ψ N)) R₀).eval (z N i₀) := by
    dsimp [S₀]
    rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C]
  have hQ0 : (heatPolyOp (δseq (ψ N)) R₀).eval (z N i₀) = 0 := by
    rw [← hQeq (ψ N)]
    exact hz_root N i₀
  rw [hQ0, mul_zero] at hrel
  linarith

/-- Strict backward-heat smoothing of multiple real roots: for $s > 0$ and any nonzero real-rooted
polynomial $P \in \mathbb{R}[X]$, every root of $\mathcal{T}_{-s}(P)$ in $\mathbb{R}$ is simple. -/
theorem nodup_roots_heatPolyOp_neg {s : ℝ} (hs : 0 < s) {P : ℝ[X]} (hP0 : P ≠ 0)
    (hP : P.Splits) : (heatPolyOp (-s) P).roots.Nodup := by
  classical
  by_contra hnot
  rw [Multiset.nodup_iff_count_le_one] at hnot
  push Not at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  have hR0 : heatPolyOp (-s) P ≠ 0 := (heatPolyOp_ne_zero_iff (-s) P).mpr hP0
  rw [Polynomial.count_roots] at hx₀
  let k := (heatPolyOp (-s) P).rootMultiplicity x₀ - 2
  have hmk : (heatPolyOp (-s) P).rootMultiplicity x₀ = k + 2 := by omega
  have hiter_comm : ∀ n : ℕ,
      heatPolyOp (-s) (Polynomial.derivative^[n] P) =
        Polynomial.derivative^[n] (heatPolyOp (-s) P) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', heatPolyOp_derivative, ih, Function.iterate_succ_apply']
  let P₁ := Polynomial.derivative^[k] P
  have hP1s : P₁.Splits := splits_iterate_derivative k hP
  obtain ⟨hR1_ne, hR1_mult⟩ := iterate_derivative_rootMultiplicity_two hR0 hmk
  rw [← hiter_comm k] at hR1_ne hR1_mult
  have hP1_ne : P₁ ≠ 0 := (heatPolyOp_ne_zero_iff (-s) P₁).mp hR1_ne
  have hlead : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP1_ne
  let P₀ := C P₁.leadingCoeff⁻¹ * P₁
  have hP0m : P₀.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlead]
  have hP0s : P₀.Splits := Polynomial.Splits.mul (Polynomial.Splits.C _) hP1s
  let R₀ := heatPolyOp (-s) P₀
  have hR0_eq : R₀ = C P₁.leadingCoeff⁻¹ * heatPolyOp (-s) P₁ := by
    dsimp only [R₀, P₀]
    rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul]
  have hR0_mult : R₀.rootMultiplicity x₀ = 2 := by
    rw [hR0_eq, Polynomial.rootMultiplicity_C_mul (inv_ne_zero hlead), hR1_mult]
  exact absurd_rootMultiplicity_two_heatPolyOp_neg hs P₀ R₀ hP0m hP0s rfl hR0_mult

/-- For $s > 0$, any nonzero real-rooted polynomial $P \in \mathbb{R}[X]$ is mapped by
$\mathcal{T}_{-s}$ to a separable polynomial. -/
theorem separable_heatPolyOp_neg {s : ℝ} (hs : 0 < s) {P : ℝ[X]} (hP0 : P ≠ 0)
    (hP : P.Splits) : (heatPolyOp (-s) P).Separable := by
  classical
  let R := heatPolyOp (-s) P
  have hR0 : R ≠ 0 := (heatPolyOp_ne_zero_iff (-s) P).mpr hP0
  have hRs : R.Splits := splits_heatPolyOp_neg hs.le hP
  have hRnd : R.roots.Nodup := nodup_roots_heatPolyOp_neg hs hP0 hP
  have hlead : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
  let Q := C R.leadingCoeff⁻¹ * R
  have hQm : Q.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlead]
  have hQs : Q.Splits := Polynomial.Splits.mul (Polynomial.Splits.C _) hRs
  have hQnd : Q.roots.Nodup := by
    dsimp [Q]
    rw [Polynomial.roots_C_mul R (inv_ne_zero hlead)]
    exact hRnd
  obtain ⟨k, r, m, hr, hm, hmc, hQeq⟩ := monic_splits_factorization hQm hQs
  have hm1 : ∀ i : Fin k, m i = 1 := fun i ↦ by
    have hle : m i ≤ 1 := hmc i ▸ Multiset.nodup_iff_count_le_one.mp hQnd (r i)
    have hge := hm i
    omega
  have hQprod : Q = ∏ i : Fin k, (X - C (r i)) := by
    rw [hQeq]
    refine Finset.prod_congr rfl fun i _ ↦ by rw [hm1 i, pow_one]
  have hQsep : Q.Separable := by
    rw [hQprod]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hr.injective
  have hRQ : R = Q * C R.leadingCoeff := by
    dsimp [Q]
    rw [mul_comm _ (C R.leadingCoeff), ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlead,
      map_one, one_mul]
  change R.Separable
  rw [hRQ]
  exact hQsep.mul_unit (Polynomial.isUnit_C.mpr hlead.isUnit)

end KineticTransport
