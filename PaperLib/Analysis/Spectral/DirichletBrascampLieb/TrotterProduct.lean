/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletBrascampLieb.ResolventConvergence

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Trotter Product Formula for the Killed Heat Semigroup

Establishes the quantitative scalar Trotter approximation bound
`0 ≤ exp(-n(1 - s)) - s^n ≤ 2n / (n - 1)^2` on `[0, 1]`, strong operator continuity and
eigenvector action for the real continuous functional calculus on `[0, 1]` via Bernstein
polynomials, and strong Trotter product convergence
`F_Ω(T / n)^n f → exp(-T (-Δ_Ω)) f := ψ_T(R₀) f` in `L²(Ω)` for every bounded convex nonempty
open set `Ω` and `T > 0` under standard Lean axioms.

## Main declarations

* `Spectral.scalar_trotter_bound`: sharp error bound for `exp(-n(1 - s)) - s^n` on `[0, 1]`.
* `Spectral.tendsto_cfc_of_strong_tendsto`: strong operator continuity of continuous functional
  calculus on positive contractions `[0, 1]`.
* `Spectral.cfc_apply_eq_smul_of_apply_eq_smul`: action of `cfc g A` on an eigenvector of `A`.
* `Spectral.trotterWeight`, `Spectral.continuous_trotterWeight`: the continuous Trotter symbol
  `ψ_T(r) = exp(-T (r⁻¹ - 1))` for `r > 0` and `0` for `r ≤ 0`.
* `Spectral.norm_cfc_trotterWeight_killedHeatResolvent_sub_pow_le`: operator norm comparison
  `‖ψ_T(R_{T/n}) - F_Ω(T/n)^n‖ ≤ 2n / (n - 1)^2`.
* `Spectral.tendsto_killedHeatOp_pow_div`, `Spectral.tendsto_inner_killedHeatOp_pow_div`: strong
  and quadratic-form Trotter convergence `F_Ω(T/n)^n f → ψ_T(R₀) f` as `n → ∞`.

## References

* Trí Minh Lê, Khai-Hoan Nguyen-Dang, *Impossibility of a nontrivial Brunn--Minkowski inequality
  for higher Dirichlet eigenvalue*, arXiv:2607.04418 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Spectral

open Filter _root_.MeasureTheory Metric Set TauCeti.PDE TopologicalSpace Topology
open scoped InnerProductSpace Real

/-! ### Scalar Trotter Product Estimate -/

section ScalarTrotter

private lemma exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-Real.exp (-t) - (-1 + t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1 : ℝ)) t :=
      (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + t) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      convert hsub.fun_add hpow using 1
      ring
    convert h1.fun_sub h2 using 1
    ring
  have hf_anti : Antitone f := by
    refine antitone_of_deriv_nonpos (fun t ↦ (hf_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hf_deriv t).deriv]
    have hexp : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
    linarith
  have hle : f u ≤ f 0 := hf_anti hu
  dsimp only [f] at hle
  norm_num at hle
  linarith

private lemma sq_mul_exp_neg_le_four {v : ℝ} (hv : 0 ≤ v) :
    v ^ 2 * Real.exp (-v) ≤ 4 := by
  have hexp_half : v / 2 ≤ Real.exp (v / 2) := by
    linarith [Real.add_one_le_exp (v / 2)]
  have hsq : (v / 2) ^ 2 ≤ (Real.exp (v / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hexp_half 2
  have hexp2 : (Real.exp (v / 2)) ^ 2 = Real.exp v := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hexp2] at hsq
  have hpos : 0 < Real.exp v := Real.exp_pos v
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

/-- Quantitative scalar Trotter estimate on `[0, 1]`: for `n ≥ 2` and `s ∈ [0, 1]`,
`0 ≤ exp(-n (1 - s)) - s^n ≤ 2 n / (n - 1)^2`. -/
theorem scalar_trotter_bound {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ Real.exp (-((n : ℝ) * (1 - s))) - s ^ n ∧
      Real.exp (-((n : ℝ) * (1 - s))) - s ^ n ≤ 2 * (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
  set u : ℝ := 1 - s
  have hu0 : 0 ≤ u := sub_nonneg.2 hs.2
  set y : ℝ := Real.exp (-u)
  have hs0 : 0 ≤ s := hs.1
  have hsy : s ≤ y := by
    simpa [y, u, sub_eq_neg_add] using Real.add_one_le_exp (s - 1)
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hu0)
  have hy_pow : y ^ n = Real.exp (-((n : ℝ) * (1 - s))) := by
    dsimp only [y, u]
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [← hy_pow]
  have hdiff_nonneg : 0 ≤ y ^ n - s ^ n :=
    sub_nonneg.2 (pow_le_pow_left₀ hs0 hsy n)
  refine ⟨hdiff_nonneg, ?_⟩
  have hgeom : (∑ i ∈ Finset.range n, y ^ i * s ^ (n - 1 - i)) * (y - s) = y ^ n - s ^ n :=
    (Commute.all y s).geom_sum₂_mul n
  have hterm : ∀ i ∈ Finset.range n, y ^ i * s ^ (n - 1 - i) ≤ y ^ (n - 1) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.1 hi
    have hpow : s ^ (n - 1 - i) ≤ y ^ (n - 1 - i) :=
      pow_le_pow_left₀ hs0 hsy (n - 1 - i)
    calc y ^ i * s ^ (n - 1 - i)
        ≤ y ^ i * y ^ (n - 1 - i) := mul_le_mul_of_nonneg_left hpow (pow_nonneg (hs0.trans hsy) i)
      _ = y ^ (i + (n - 1 - i)) := (pow_add y i (n - 1 - i)).symm
      _ = y ^ (n - 1) := by congr 1; omega
  have hsum_le : ∑ i ∈ Finset.range n, y ^ i * s ^ (n - 1 - i) ≤ (n : ℝ) * y ^ (n - 1) := by
    calc ∑ i ∈ Finset.range n, y ^ i * s ^ (n - 1 - i)
        ≤ ∑ _ ∈ Finset.range n, y ^ (n - 1) := Finset.sum_le_sum hterm
      _ = (n : ℝ) * y ^ (n - 1) := by simp
  have hys : y - s ≤ u ^ 2 / 2 := by
    have h := exp_neg_le_one_sub_add_half_sq hu0
    dsimp only [y, u] at h ⊢
    linarith
  have hys0 : 0 ≤ y - s := sub_nonneg.2 hsy
  have hprod : y ^ n - s ^ n ≤ (n : ℝ) * y ^ (n - 1) * (u ^ 2 / 2) := by
    rw [← hgeom]
    have hnn : 0 ≤ (n : ℝ) * y ^ (n - 1) :=
      mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hs0.trans hsy) _)
    exact mul_le_mul hsum_le hys hys0 hnn
  set m : ℕ := n - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact Nat.cast_pos.2 this
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by
    have : 1 ≤ n := by omega
    simp [m, Nat.cast_sub this]
  set v : ℝ := (m : ℝ) * u
  have hv0 : 0 ≤ v := mul_nonneg hm_pos.le hu0
  have hym : y ^ (n - 1) = Real.exp (-v) := by
    dsimp only [y, v, m]
    rw [← Real.exp_natCast_mul]
    ring_nf
  have halg : (n : ℝ) * y ^ (n - 1) * (u ^ 2 / 2) =
      ((n : ℝ) / (2 * (m : ℝ) ^ 2)) * (v ^ 2 * Real.exp (-v)) := by
    rw [hym]
    dsimp only [v]
    field_simp [hm_pos.ne']
  have hfinal : ((n : ℝ) / (2 * (m : ℝ) ^ 2)) * (v ^ 2 * Real.exp (-v)) ≤
      2 * (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
    have h4 := sq_mul_exp_neg_le_four hv0
    have hmul := mul_le_mul_of_nonneg_left h4
      (div_nonneg (Nat.cast_nonneg n) (by positivity : 0 ≤ 2 * (m : ℝ) ^ 2))
    refine hmul.trans_eq ?_
    rw [← hm_eq]
    field_simp [hm_pos.ne']
    ring
  exact hprod.trans (halg.symm ▸ hfinal)

end ScalarTrotter

/-! ### Strong Operator Continuity and Eigenvector Action for Continuous Functional Calculus -/

section FunctionalCalculusSOT

private lemma spectrum_subset_Icc_zero_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    spectrum ℝ A ⊆ Set.Icc (0 : ℝ) 1 := by
  intro s hs
  have hSA : IsSelfAdjoint A := hA0.isSelfAdjoint
  exact ⟨spectrum_nonneg_of_nonneg hA0 hs, (CFC.le_one_iff A hSA).1 hA1 s hs⟩

private noncomputable def bernsteinPoly (n : ℕ) (f : C(unitInterval, ℝ)) (s : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (n.choose (k : ℕ) : ℝ) * s ^ (k : ℕ) * (1 - s) ^ (n - (k : ℕ)) *
    f (bernstein.z k)

private lemma continuous_bernsteinPoly (n : ℕ) (f : C(unitInterval, ℝ)) :
    Continuous (bernsteinPoly n f) := by
  unfold bernsteinPoly
  fun_prop

private lemma bernsteinPoly_eq_bernsteinApproximation (n : ℕ) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    bernsteinPoly n f (x : ℝ) = bernsteinApproximation n f x := by
  simp only [bernsteinPoly, bernsteinApproximation.apply, bernstein_apply, smul_eq_mul]

private lemma cfc_bernsteinPoly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (n : ℕ) (f : C(unitInterval, ℝ)) {A : H →L[ℝ] H}
    (hSA : IsSelfAdjoint A) :
    cfc (bernsteinPoly n f) A =
      ∑ k : Fin (n + 1), ((n.choose (k : ℕ) : ℝ) * f (bernstein.z k)) •
        (A ^ (k : ℕ) * (1 - A) ^ (n - (k : ℕ))) := by
  have hterm (k : Fin (n + 1)) :
      (fun s : ℝ ↦ (n.choose (k : ℕ) : ℝ) * s ^ (k : ℕ) * (1 - s) ^ (n - (k : ℕ)) *
        f (bernstein.z k)) =
      fun s : ℝ ↦ ((n.choose (k : ℕ) : ℝ) * f (bernstein.z k)) *
        (s ^ (k : ℕ) * (1 - s) ^ (n - (k : ℕ))) := by
    ext s
    ring
  have hpoly : bernsteinPoly n f = ∑ k : Fin (n + 1), fun s : ℝ ↦
      (n.choose (k : ℕ) : ℝ) * s ^ (k : ℕ) * (1 - s) ^ (n - (k : ℕ)) * f (bernstein.z k) := by
    ext s
    simp [bernsteinPoly]
  rw [hpoly, cfc_sum_univ _ A (fun k ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hterm k, cfc_const_mul _ _ A (by fun_prop),
    cfc_mul (fun s : ℝ ↦ s ^ (k : ℕ)) (fun s : ℝ ↦ (1 - s) ^ (n - (k : ℕ))) A
      (by fun_prop) (by fun_prop),
    cfc_pow_id A (k : ℕ), cfc_pow (fun s : ℝ ↦ 1 - s) (n - (k : ℕ)) A (by fun_prop),
    cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ s) A continuousOn_const continuousOn_id,
    cfc_const_one (R := ℝ) A, cfc_id' (R := ℝ) A]

private lemma tendsto_mul_of_strong_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    {T : ℕ → H →L[ℝ] H} {T₀ : H →L[ℝ] H} {S : ℕ → H →L[ℝ] H} {S₀ : H →L[ℝ] H}
    {M : ℝ} (hM : ∀ m, ‖T m‖ ≤ M)
    (hT : ∀ x, Tendsto (fun m ↦ T m x) atTop (𝓝 (T₀ x)))
    (hS : ∀ x, Tendsto (fun m ↦ S m x) atTop (𝓝 (S₀ x)))
    (x : H) :
    Tendsto (fun m ↦ (T m * S m) x) atTop (𝓝 ((T₀ * S₀) x)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (T 0)).trans (hM 0)
  have h1 : Tendsto (fun m ↦ T m (S m x - S₀ x)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hnorm : Tendsto (fun m ↦ M * ‖S m x - S₀ x‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.1
        (by simpa [sub_self] using (hS x).sub_const (S₀ x)))
    refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_) hnorm
    exact (ContinuousLinearMap.le_opNorm (T m) _).trans
      (mul_le_mul_of_nonneg_right (hM m) (norm_nonneg _))
  have h2 : Tendsto (fun m ↦ T m (S₀ x)) atTop (𝓝 (T₀ (S₀ x))) := hT (S₀ x)
  have hsum : Tendsto (fun m ↦ T m (S m x - S₀ x) + T m (S₀ x)) atTop (𝓝 ((T₀ * S₀) x)) := by
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h1.add h2
  refine hsum.congr' (Eventually.of_forall fun m ↦ ?_)
  simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private lemma tendsto_pow_of_strong_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    {T : ℕ → H →L[ℝ] H} {T₀ : H →L[ℝ] H} {M : ℝ} (hM : ∀ m, ‖T m‖ ≤ M)
    (hT : ∀ x, Tendsto (fun m ↦ T m x) atTop (𝓝 (T₀ x)))
    (k : ℕ) (x : H) :
    Tendsto (fun m ↦ (T m ^ k) x) atTop (𝓝 ((T₀ ^ k) x)) := by
  induction k generalizing x with
  | zero => simp [pow_zero]
  | succ k ih =>
    simpa only [pow_succ'] using tendsto_mul_of_strong_tendsto hM hT ih x

private lemma norm_le_one_of_Icc_zero_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) : ‖A‖ ≤ 1 := by
  have hSA : IsSelfAdjoint A := hA0.isSelfAdjoint
  rw [← cfc_id' (R := ℝ) A]
  refine norm_cfc_le zero_le_one fun s hs ↦ ?_
  have hsI := spectrum_subset_Icc_zero_one hA0 hA1 hs
  rw [Real.norm_of_nonneg hsI.1]
  exact hsI.2

/-- Strong operator continuity of the real continuous functional calculus on positive contractions
`0 ≤ A ≤ 1` in a real Hilbert space. -/
theorem tendsto_cfc_of_strong_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : ℕ → H →L[ℝ] H} {A₀ : H →L[ℝ] H}
    (hA0 : ∀ m, 0 ≤ A m) (hA1 : ∀ m, A m ≤ 1)
    (hA₀0 : 0 ≤ A₀) (hA₀1 : A₀ ≤ 1)
    (hstrong : ∀ x : H, Tendsto (fun m ↦ A m x) atTop (𝓝 (A₀ x)))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (x : H) :
    Tendsto (fun m ↦ cfc g (A m) x) atTop (𝓝 (cfc g A₀ x)) := by
  let gI : C(unitInterval, ℝ) := ⟨fun y ↦ g y.val, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have hnorm_A (m : ℕ) : ‖A m‖ ≤ 1 := norm_le_one_of_Icc_zero_one (hA0 m) (hA1 m)
  have hnorm_one : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have hnorm_subA (m : ℕ) : ‖1 - A m‖ ≤ 2 := by
    linarith [norm_sub_le (1 : H →L[ℝ] H) (A m), hnorm_one, hnorm_A m]
  have hstrong_sub (y : H) : Tendsto (fun m ↦ (1 - A m) y) atTop (𝓝 ((1 - A₀) y)) :=
    tendsto_const_nhds.sub (hstrong y)
  have hpoly_tendsto (n : ℕ) :
      Tendsto (fun m ↦ cfc (bernsteinPoly n gI) (A m) x) atTop
        (𝓝 (cfc (bernsteinPoly n gI) A₀ x)) := by
    simp_rw [cfc_bernsteinPoly n gI (hA0 _).isSelfAdjoint,
      cfc_bernsteinPoly n gI hA₀0.isSelfAdjoint]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    refine tendsto_const_nhds.smul ?_
    exact tendsto_mul_of_strong_tendsto (M := 1)
      (fun m ↦ by
        by_cases hk : (k : ℕ) = 0
        · rw [hk, pow_zero]
          exact hnorm_one
        · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hk)).trans
            (pow_le_one₀ (norm_nonneg _) (hnorm_A m)))
      (fun y ↦ tendsto_pow_of_strong_tendsto hnorm_A hstrong (k : ℕ) y)
      (fun y ↦ tendsto_pow_of_strong_tendsto hnorm_subA hstrong_sub (n - (k : ℕ)) y) x
  have hcfc_diff (n : ℕ) {B : H →L[ℝ] H} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
      ‖cfc g B - cfc (bernsteinPoly n gI) B‖ ≤ dist (bernsteinApproximation n gI) gI := by
    have hSA : IsSelfAdjoint B := hB0.isSelfAdjoint
    have hsp : spectrum ℝ B ⊆ Set.Icc (0 : ℝ) 1 := spectrum_subset_Icc_zero_one hB0 hB1
    rw [← cfc_sub g (bernsteinPoly n gI) B (hg.mono hsp)
      (continuous_bernsteinPoly n gI).continuousOn]
    refine norm_cfc_le dist_nonneg fun s hs ↦ ?_
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := hsp hs
    let sx : unitInterval := ⟨s, hsI⟩
    change ‖gI sx - bernsteinPoly n gI sx.val‖ ≤ dist (bernsteinApproximation n gI) gI
    rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm,
      bernsteinPoly_eq_bernsteinApproximation n gI sx]
    exact ContinuousMap.dist_apply_le_dist sx
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (bernsteinApproximation_uniform gI)
    (ε / (3 * (‖x‖ + 1))) (by positivity)).exists
  have happrox : dist (bernsteinApproximation n gI) gI * ‖x‖ < ε / 3 := by
    have hxpos : 0 < ‖x‖ + 1 := by positivity
    calc dist (bernsteinApproximation n gI) gI * ‖x‖
        ≤ dist (bernsteinApproximation n gI) gI * (‖x‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < (ε / (3 * (‖x‖ + 1))) * (‖x‖ + 1) := mul_lt_mul_of_pos_right hn hxpos
      _ = ε / 3 := by field_simp [hxpos.ne']
  have hev := (Metric.tendsto_nhds.1 (hpoly_tendsto n) (ε / 3) (by positivity))
  filter_upwards [hev] with m hm
  have h1 : ‖cfc g (A m) x - cfc (bernsteinPoly n gI) (A m) x‖ < ε / 3 := by
    calc ‖cfc g (A m) x - cfc (bernsteinPoly n gI) (A m) x‖
        = ‖(cfc g (A m) - cfc (bernsteinPoly n gI) (A m)) x‖ := rfl
      _ ≤ ‖cfc g (A m) - cfc (bernsteinPoly n gI) (A m)‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ x
      _ ≤ dist (bernsteinApproximation n gI) gI * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hcfc_diff n (hA0 m) (hA1 m)) (norm_nonneg x)
      _ < ε / 3 := happrox
  have h3 : ‖cfc (bernsteinPoly n gI) A₀ x - cfc g A₀ x‖ < ε / 3 := by
    calc ‖cfc (bernsteinPoly n gI) A₀ x - cfc g A₀ x‖
        = ‖cfc g A₀ x - cfc (bernsteinPoly n gI) A₀ x‖ := norm_sub_rev _ _
      _ = ‖(cfc g A₀ - cfc (bernsteinPoly n gI) A₀) x‖ := rfl
      _ ≤ ‖cfc g A₀ - cfc (bernsteinPoly n gI) A₀‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ x
      _ ≤ dist (bernsteinApproximation n gI) gI * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hcfc_diff n hA₀0 hA₀1) (norm_nonneg x)
      _ < ε / 3 := happrox
  rw [dist_eq_norm] at hm ⊢
  calc ‖cfc g (A m) x - cfc g A₀ x‖
      = ‖(cfc g (A m) x - cfc (bernsteinPoly n gI) (A m) x) +
          (cfc (bernsteinPoly n gI) (A m) x - cfc (bernsteinPoly n gI) A₀ x) +
          (cfc (bernsteinPoly n gI) A₀ x - cfc g A₀ x)‖ := by
        congr 1
        abel
    _ ≤ ‖cfc g (A m) x - cfc (bernsteinPoly n gI) (A m) x‖ +
          ‖cfc (bernsteinPoly n gI) (A m) x - cfc (bernsteinPoly n gI) A₀ x‖ +
          ‖cfc (bernsteinPoly n gI) A₀ x - cfc g A₀ x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 hm) h3
    _ = ε := by ring

private lemma pow_apply_eq_smul_of_apply_eq_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) {r : ℝ} {x : H} (hx : T x = r • x) (k : ℕ) :
    (T ^ k) x = r ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul, hx,
      smul_smul, mul_comm, ← pow_succ']

/-- Action of `cfc g A` on an eigenvector: if `0 ≤ A ≤ 1`, `A x = r • x` with `r ∈ [0, 1]`, and
`g` is continuous on `[0, 1]`, then `cfc g A x = g r • x`. -/
theorem cfc_apply_eq_smul_of_apply_eq_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {x : H} (hx : A x = r • x) :
    cfc g A x = g r • x := by
  let gI : C(unitInterval, ℝ) := ⟨fun y ↦ g y.val, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have hSA : IsSelfAdjoint A := hA0.isSelfAdjoint
  have hsp : spectrum ℝ A ⊆ Set.Icc (0 : ℝ) 1 := spectrum_subset_Icc_zero_one hA0 hA1
  have hsubx : (1 - A) x = (1 - r) • x := by
    simp [sub_apply, hx, sub_smul]
  have hpoly (n : ℕ) : cfc (bernsteinPoly n gI) A x = bernsteinPoly n gI r • x := by
    rw [cfc_bernsteinPoly n gI hSA]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    simp_rw [pow_apply_eq_smul_of_apply_eq_smul (1 - A) hsubx, map_smul,
      pow_apply_eq_smul_of_apply_eq_smul A hx, smul_smul, bernsteinPoly, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ring
  have hleft : Tendsto (fun n ↦ cfc (bernsteinPoly n gI) A x) atTop (𝓝 (cfc g A x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun n ↦ dist (bernsteinApproximation n gI) gI * ‖x‖) atTop (𝓝 0) := by
      have hd : Tendsto (fun n ↦ dist (bernsteinApproximation n gI) gI) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 (bernsteinApproximation_uniform gI)
      simpa using hd.mul tendsto_const_nhds
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    have hdiff_norm : ‖cfc (bernsteinPoly n gI) A - cfc g A‖ ≤
        dist (bernsteinApproximation n gI) gI := by
      rw [← cfc_sub (bernsteinPoly n gI) g A (continuous_bernsteinPoly n gI).continuousOn
        (hg.mono hsp)]
      refine norm_cfc_le dist_nonneg fun s hs ↦ ?_
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := hsp hs
      let sx : unitInterval := ⟨s, hsI⟩
      change ‖bernsteinPoly n gI sx.val - gI sx‖ ≤ dist (bernsteinApproximation n gI) gI
      rw [Real.norm_eq_abs, ← Real.dist_eq, bernsteinPoly_eq_bernsteinApproximation n gI sx]
      exact ContinuousMap.dist_apply_le_dist sx
    exact (ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg x))
  have hright : Tendsto (fun n ↦ bernsteinPoly n gI r • x) atTop (𝓝 (g r • x)) := by
    refine Tendsto.smul ?_ tendsto_const_nhds
    rw [tendsto_iff_dist_tendsto_zero]
    have hd : Tendsto (fun n ↦ dist (bernsteinApproximation n gI) gI) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 (bernsteinApproximation_uniform gI)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hd
    let rx : unitInterval := ⟨r, hr⟩
    change dist (bernsteinPoly n gI rx.val) (gI rx) ≤ dist (bernsteinApproximation n gI) gI
    rw [bernsteinPoly_eq_bernsteinApproximation n gI rx]
    exact ContinuousMap.dist_apply_le_dist rx
  have heq : (fun n ↦ cfc (bernsteinPoly n gI) A x) = fun n ↦ bernsteinPoly n gI r • x :=
    funext hpoly
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

end FunctionalCalculusSOT

/-! ### Trotter Product Convergence for the Killed Heat Semigroup -/

section TrotterWeightAndConvergence

/-- Continuous Trotter symbol `ψ_T(r) = exp(-T (r⁻¹ - 1))` for `r > 0` and `0` for `r ≤ 0`,
converting the shifted Dirichlet resolvent `R₀ = (-Δ + 1)⁻¹` into `ψ_T(R₀) = exp(T Δ)`. -/
def trotterWeight (T r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else Real.exp (-T * (r⁻¹ - 1))

/-- Defining formula for `trotterWeight`. -/
theorem trotterWeight_def (T r : ℝ) :
    trotterWeight T r = if r ≤ 0 then 0 else Real.exp (-T * (r⁻¹ - 1)) := by
  rfl

/-- Evaluation of `trotterWeight` at positive arguments `r > 0`. -/
theorem trotterWeight_of_pos (T : ℝ) {r : ℝ} (hr : 0 < r) :
    trotterWeight T r = Real.exp (-T * (r⁻¹ - 1)) := by
  simp [trotterWeight, hr.not_ge]

/-- Vanishing of `trotterWeight` on nonpositive arguments `r ≤ 0`. -/
theorem trotterWeight_of_nonpos (T : ℝ) {r : ℝ} (hr : r ≤ 0) :
    trotterWeight T r = 0 := by
  simp [trotterWeight, hr]

/-- Nonnegativity of `trotterWeight`. -/
theorem trotterWeight_nonneg (T r : ℝ) : 0 ≤ trotterWeight T r := by
  by_cases hr : r ≤ 0
  · simp [trotterWeight, hr]
  · simp [trotterWeight, hr, (Real.exp_pos _).le]

/-- Continuity of `trotterWeight T` on `ℝ` for `T > 0`. -/
theorem continuous_trotterWeight {T : ℝ} (hT : 0 < T) : Continuous (trotterWeight T) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  rcases lt_trichotomy r₀ 0 with hr₀ | rfl | hr₀
  · have hev : trotterWeight T =ᶠ[𝓝 r₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr₀] with r hr
      exact trotterWeight_of_nonpos T (le_of_lt hr)
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, trotterWeight_of_nonpos T le_rfl, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := (Real.tendsto_exp_atBot.eventually (gt_mem_nhds hε)).exists_forall_of_atBot
    let δ : ℝ := (|M| / T + 2)⁻¹
    have hδ : 0 < δ := by positivity
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun r hr ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (trotterWeight_nonneg T r)]
    by_cases hr0 : r ≤ 0
    · simpa [trotterWeight_of_nonpos T hr0] using hε
    · have hrpos : 0 < r := not_le.1 hr0
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hrpos] at hr
      have hrinv : |M| / T + 2 < r⁻¹ := (lt_inv_comm₀ hrpos (by positivity)).1 hr
      have harg : -T * (r⁻¹ - 1) ≤ M := by
        have h1 : |M| / T + 1 ≤ r⁻¹ - 1 := by linarith
        have h2 : T * (|M| / T + 1) ≤ T * (r⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hT.le
        have h3 : |M| ≤ T * (r⁻¹ - 1) := by
          calc |M| = T * (|M| / T) := by field_simp [hT.ne']
            _ ≤ T * (|M| / T + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
              hT.le
            _ ≤ T * (r⁻¹ - 1) := h2
        linarith [neg_abs_le M]
      rw [trotterWeight_of_pos T hrpos]
      exact hM _ harg
  · have hev : trotterWeight T =ᶠ[𝓝 r₀] fun r ↦ Real.exp (-T * (r⁻¹ - 1)) := by
      filter_upwards [Ioi_mem_nhds hr₀] with r hr
      exact trotterWeight_of_pos T hr
    have hcont : ContinuousAt (fun r : ℝ ↦ Real.exp (-T * (r⁻¹ - 1))) r₀ :=
      Real.continuous_exp.continuousAt.comp
        ((((continuousAt_id.inv₀ hr₀.ne').sub continuousAt_const).const_mul (-T)))
    exact hcont.congr hev.symm

/-- Composition identity on `[0, 1]`: for `T > 0`, `n ≥ 1`, `τ = T / n`, and `s ∈ [0, 1]`,
`ψ_T((1 + τ⁻¹ (1 - s))⁻¹) = exp(-n (1 - s))`. -/
theorem trotterWeight_comp_resolvent {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    trotterWeight T ((1 + (T / (n : ℝ))⁻¹ * (1 - s))⁻¹) =
      Real.exp (-((n : ℝ) * (1 - s))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hτ_pos : 0 < T / (n : ℝ) := div_pos hT hn_pos
  have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hden : 1 ≤ 1 + (T / (n : ℝ))⁻¹ * (1 - s) := by
    linarith [mul_nonneg (inv_nonneg.2 hτ_pos.le) h1s]
  have hrpos : 0 < (1 + (T / (n : ℝ))⁻¹ * (1 - s))⁻¹ := inv_pos.2 (by linarith)
  rw [trotterWeight_of_pos T hrpos, inv_inv]
  congr 1
  field_simp [hT.ne', hn_pos.ne']
  ring

/-- Operator-norm Trotter comparison: for any measurable `Ω ⊆ E`, `T > 0`, and `n ≥ 2`,
`‖cfc (trotterWeight T) (killedHeatResolvent hΩ (T / n)) - killedHeatOp hΩ (T / n) ^ n‖ ≤
  2n / (n - 1)^2`. -/
theorem norm_cfc_trotterWeight_killedHeatResolvent_sub_pow_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} (hΩ : MeasurableSet Ω)
    {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n) :
    ‖cfc (trotterWeight T) (killedHeatResolvent hΩ (T / (n : ℝ))) -
        killedHeatOp hΩ (T / (n : ℝ)) ^ n‖ ≤
      2 * (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hτ_pos : 0 < T / (n : ℝ) := div_pos hT (Nat.cast_pos.2 hn1)
  let τ : ℝ := T / (n : ℝ)
  let F := killedHeatOp hΩ τ
  have hSA : IsSelfAdjoint F := isSelfAdjoint_killedHeatOp hΩ τ
  have hsp : spectrum ℝ F ⊆ Set.Icc (0 : ℝ) 1 :=
    spectrum_subset_Icc_zero_one (killedHeatOp_nonneg hΩ τ) (killedHeatOp_le_one hΩ τ)
  let ϕ : ℝ → ℝ := fun s ↦ (1 + τ⁻¹ * (1 - s))⁻¹
  have hϕ_cont : ContinuousOn ϕ (spectrum ℝ F) := by
    refine ContinuousOn.inv₀
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
      fun s hs ↦ ?_
    have h1s : 0 ≤ 1 - s := sub_nonneg.2 (hsp hs).2
    linarith [mul_nonneg (inv_nonneg.2 hτ_pos.le) h1s]
  have hcomp : cfc (trotterWeight T) (killedHeatResolvent hΩ τ) =
      cfc (fun s ↦ Real.exp (-((n : ℝ) * (1 - s)))) F := by
    rw [killedHeatResolvent_of_pos hΩ hτ_pos,
      ← cfc_comp' (trotterWeight T) ϕ F (continuous_trotterWeight hT).continuousOn hϕ_cont hSA]
    refine cfc_congr fun s hs ↦ ?_
    exact trotterWeight_comp_resolvent hT hn1 (hsp hs)
  have hpow : F ^ n = cfc (fun s : ℝ ↦ s ^ n) F := (cfc_pow_id F n hSA).symm
  rw [hcomp, hpow, ← cfc_sub (fun s ↦ Real.exp (-((n : ℝ) * (1 - s)))) (fun s : ℝ ↦ s ^ n) F
    (by fun_prop) (by fun_prop)]
  have hc0 : 0 ≤ 2 * (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by positivity
  refine norm_cfc_le hc0 fun s hs ↦ ?_
  have hbnd := scalar_trotter_bound hn (hsp hs)
  rw [Real.norm_of_nonneg hbnd.1]
  exact hbnd.2

/-- **Trotter product formula**: for a bounded convex nonempty open set `Ω ⊆ EuclideanSpace ℝ ι`,
every `T > 0`, and every `f ∈ L²(Ω)`, the iterated killed heat semigroup converges strongly to
`ψ_T(R₀) f`: `killedHeatOp Ω.isOpen.measurableSet (T / n)^n f →
cfc (trotterWeight T) (shiftedDirichletResolvent Ω) f` as `n → ∞`. -/
theorem tendsto_killedHeatOp_pow_div {ι : Type*} [Fintype ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} (hConv : Convex ℝ (Ω : Set (EuclideanSpace ℝ ι)))
    (hNe : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {T : ℝ} (hT : 0 < T) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    Tendsto (fun n : ℕ ↦ (killedHeatOp Ω.isOpen.measurableSet (T / (n : ℝ)) ^ n) f)
      atTop (𝓝 (cfc (trotterWeight T) (shiftedDirichletResolvent Ω) f)) := by
  let hΩ : MeasurableSet (Ω : Set (EuclideanSpace ℝ ι)) := Ω.isOpen.measurableSet
  have hτ_tendsto : Tendsto (fun n : ℕ ↦ T / (n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos hT (Nat.cast_pos.2 hn)
  have hres_strong : ∀ x : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))),
      Tendsto (fun n : ℕ ↦ killedHeatResolvent hΩ (T / (n : ℝ)) x)
        atTop (𝓝 (shiftedDirichletResolvent Ω x)) := fun x ↦
    (tendsto_killedHeatResolvent hConv hNe hBdd x).comp hτ_tendsto
  have hcfc_lim : Tendsto
      (fun n : ℕ ↦ cfc (trotterWeight T) (killedHeatResolvent hΩ (T / (n : ℝ))) f)
      atTop (𝓝 (cfc (trotterWeight T) (shiftedDirichletResolvent Ω) f)) :=
    tendsto_cfc_of_strong_tendsto
      (fun n ↦ killedHeatResolvent_nonneg hΩ _) (fun n ↦ killedHeatResolvent_le_one hΩ _)
      (shiftedDirichletResolvent_nonneg Ω) (shiftedDirichletResolvent_le_one Ω)
      hres_strong (continuous_trotterWeight hT).continuousOn f
  have hdiff_lim : Tendsto
      (fun n : ℕ ↦ (killedHeatOp hΩ (T / (n : ℝ)) ^ n) f -
        cfc (trotterWeight T) (killedHeatResolvent hΩ (T / (n : ℝ))) f)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrate : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) / ((n : ℝ) - 1) ^ 2) * ‖f‖) atTop (𝓝 0) := by
      have hrate0 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) / ((n : ℝ) - 1) ^ 2) atTop (𝓝 0) := by
        have h4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp (tendsto_sub_atTop_nat 1)
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h4
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
          have : 1 ≤ n := by omega
          simp [Nat.cast_sub this]
        have hn_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - 1) := by omega
          exact_mod_cast this
        rw [hcast]
        calc 2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2
            ≤ 2 * (2 * ((n - 1 : ℕ) : ℝ)) / ((n - 1 : ℕ) : ℝ) ^ 2 := by gcongr
          _ = 4 / ((n - 1 : ℕ) : ℝ) := by field_simp [hm_pos.ne']; ring
      simpa using hrate0.mul tendsto_const_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrate
    filter_upwards [eventually_ge_atTop 2] with n hn
    calc ‖(killedHeatOp hΩ (T / (n : ℝ)) ^ n) f -
            cfc (trotterWeight T) (killedHeatResolvent hΩ (T / (n : ℝ))) f‖
        = ‖cfc (trotterWeight T) (killedHeatResolvent hΩ (T / (n : ℝ))) f -
            (killedHeatOp hΩ (T / (n : ℝ)) ^ n) f‖ := norm_sub_rev _ _
      _ = ‖(cfc (trotterWeight T) (killedHeatResolvent hΩ (T / (n : ℝ))) -
            killedHeatOp hΩ (T / (n : ℝ)) ^ n) f‖ := rfl
      _ ≤ ‖cfc (trotterWeight T) (killedHeatResolvent hΩ (T / (n : ℝ))) -
            killedHeatOp hΩ (T / (n : ℝ)) ^ n‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ f
      _ ≤ (2 * (n : ℝ) / ((n : ℝ) - 1) ^ 2) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (norm_cfc_trotterWeight_killedHeatResolvent_sub_pow_le hΩ hT hn) (norm_nonneg f)
  simpa using hcfc_lim.add hdiff_lim

/-- Quadratic-form version of `Spectral.tendsto_killedHeatOp_pow_div`. -/
theorem tendsto_inner_killedHeatOp_pow_div {ι : Type*} [Fintype ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} (hConv : Convex ℝ (Ω : Set (EuclideanSpace ℝ ι)))
    (hNe : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {T : ℝ} (hT : 0 < T) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    Tendsto (fun n : ℕ ↦ ⟪f, (killedHeatOp Ω.isOpen.measurableSet (T / (n : ℝ)) ^ n) f⟫_ℝ)
      atTop (𝓝 ⟪f, cfc (trotterWeight T) (shiftedDirichletResolvent Ω) f⟫_ℝ) :=
  ((innerSL ℝ f).continuous.tendsto _).comp (tendsto_killedHeatOp_pow_div hConv hNe hBdd hT f)

end TrotterWeightAndConvergence

end Spectral

end
