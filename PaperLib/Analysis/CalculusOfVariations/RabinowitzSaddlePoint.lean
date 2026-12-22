/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import Mathlib.Analysis.Normed.Lp.ProdLp

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Finite-Dimensional Rabinowitz Saddle Point Theorem

This module proves the finite-dimensional Rabinowitz saddle point theorem on the $L^2$-product
`WithLp 2 (Y × Z)` of two finite-dimensional real inner product spaces, using Temam's acute-angle
zero theorem (`exists_zero_of_inner_pos_on_sphere_of_continuousOn`) for the topological linking
intersection and the Ekeland path-space minimax theorem
(`TauCeti.exists_isPalaisSmaleSeqAt_minimaxValue`) for the Palais--Smale sequence at the minimax
level.

## Main declarations

- `CriticalPoint.saddlePoint_linking_hit`: every continuous map on the closed ball
  `Metric.closedBall (0 : Y) R` agreeing with `y ↦ (y, 0)` on the sphere `‖y‖ = R` hits the slice
  `{y₀} × Z` whenever `‖y₀‖ < R`.
- `CriticalPoint.exists_critPt_finiteDim_saddlePoint`: finite-dimensional Rabinowitz saddle point
  theorem under the levelwise Palais--Smale condition on `[m, M]`.
- `CriticalPoint.exists_critPt_finiteDim_saddlePoint_of_bdd_ps`: finite-dimensional Rabinowitz
  saddle point theorem assuming only norm-boundedness of Palais--Smale sequences at levels in
  `[m, M]`.
- `CriticalPoint.exists_critPt_finiteDim_saddlePoint_witness`: example instantiating
  `CriticalPoint.exists_critPt_finiteDim_saddlePoint_of_bdd_ps` on the quadratic saddle functional
  `φ(y, z) = -‖y‖^2 + ‖z‖^2` on `WithLp 2 (ℝ × ℝ)`.
-/

public section

open Filter Set Topology

namespace CriticalPoint

/-- **Topological linking lemma for the saddle point theorem**: let $Y$ be a finite-dimensional
real inner product space, $Z$ a normed additive commutative group, $y_0 \in Y$, and $R > \|y_0\|$.
Every continuous map $\gamma : \overline{B}_Y(0, R) \to Y \times_2 Z$ agreeing with
$y \mapsto (y, 0)$ on the sphere $\|y\| = R$ attains the first-coordinate value $y_0$ at some point
$y \in \overline{B}_Y(0, R)$. -/
theorem saddlePoint_linking_hit
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z]
    {y₀ : Y} {R : ℝ} (hR : ‖y₀‖ < R)
    (γ : C(Metric.closedBall (0 : Y) R, WithLp 2 (Y × Z)))
    (hbdry : ∀ y : Metric.closedBall (0 : Y) R,
      ‖(y : Y)‖ = R → γ y = WithLp.toLp 2 ((y : Y), (0 : Z))) :
    ∃ y : Metric.closedBall (0 : Y) R, WithLp.fst (γ y) = y₀ := by
  classical
  have hR_pos : 0 < R := (norm_nonneg y₀).trans_lt hR
  let P : Y → Y := fun y ↦
    if h : y ∈ Metric.closedBall (0 : Y) R then WithLp.fst (γ ⟨y, h⟩) - y₀ else 0
  have hP_cont : ContinuousOn P (Metric.closedBall (0 : Y) R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (((WithLp.continuous_fst 2 Y Z).comp γ.continuous).sub
      (continuous_const (y := y₀))).congr fun y ↦ by
        simp only [Set.domRestrict_apply, P, y.property, ↓reduceDIte]
        rfl
  have hP_pos : ∀ y : Y, ‖y‖ = R → 0 < inner ℝ (P y) y := by
    intro y hy
    have hmem : y ∈ Metric.closedBall (0 : Y) R := by
      rw [Metric.mem_closedBall, dist_zero_right, hy]
    have hPy : P y = y - y₀ := by
      simp only [P, hmem, ↓reduceDIte]
      rw [hbdry ⟨y, hmem⟩ hy]
      rfl
    rw [hPy, inner_sub_left, real_inner_self_eq_norm_sq, hy]
    have hcs : inner ℝ y₀ y ≤ ‖y₀‖ * R := by
      simpa only [hy] using real_inner_le_norm y₀ y
    have hprod : 0 < R * (R - ‖y₀‖) := mul_pos hR_pos (sub_pos.mpr hR)
    nlinarith
  obtain ⟨y, hy_le, hPy⟩ :=
    exists_zero_of_inner_pos_on_sphere_of_continuousOn hR_pos hP_cont hP_pos
  have hmem : y ∈ Metric.closedBall (0 : Y) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  refine ⟨⟨y, hmem⟩, ?_⟩
  simp only [P, hmem, ↓reduceDIte] at hPy
  exact sub_eq_zero.mp hPy

/-- **Finite-dimensional Rabinowitz saddle point theorem**: let $Y$ and $Z$ be finite-dimensional
real inner product spaces and $\varphi \in C^1(Y \times_2 Z, \mathbb{R})$. Suppose there exist
$y_0 \in Y$ and $R, m, b, M \in \mathbb{R}$ with $\|y_0\| < R$ and $b < m$ such that
$\varphi(y_0, z) \ge m$ for all $z \in Z$, $\varphi(y, 0) \le b$ for all $y \in Y$ with $\|y\| = R$,
and $\varphi(y, 0) \le M$ for all $y \in Y$ with $\|y\| \le R$. If $\varphi$ satisfies the
Palais--Smale condition at every level $c \in [m, M]$, then $\varphi$ admits a critical point
$u \in Y \times_2 Z$ with $m \le \varphi(u) \le M$. -/
theorem exists_critPt_finiteDim_saddlePoint
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {φ : WithLp 2 (Y × Z) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {y₀ : Y} {R m b M : ℝ} (hR : ‖y₀‖ < R) (hbm : b < m)
    (hlower : ∀ z : Z, m ≤ φ (WithLp.toLp 2 (y₀, z)))
    (hbdry : ∀ y : Y, ‖y‖ = R → φ (WithLp.toLp 2 (y, 0)) ≤ b)
    (hupper : ∀ y : Y, ‖y‖ ≤ R → φ (WithLp.toLp 2 (y, 0)) ≤ M)
    (hps : ∀ c ∈ Set.Icc m M, TauCeti.IsPalaisSmaleAt φ c) :
    ∃ u : WithLp 2 (Y × Z), fderiv ℝ φ u = 0 ∧ m ≤ φ u ∧ φ u ≤ M := by
  have hR_nonneg : 0 ≤ R := (norm_nonneg y₀).trans hR.le
  let K := Metric.closedBall (0 : Y) R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Y) R)
  have : Nonempty K := ⟨⟨0, Metric.mem_closedBall_self hR_nonneg⟩⟩
  have : FiniteDimensional ℝ (WithLp 2 (Y × Z)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.toLinearEquiv.finiteDimensional
  let K₀ : Set K := {y : K | ‖(y : Y)‖ = R}
  have hK₀ : IsClosed K₀ :=
    isClosed_eq (continuous_norm.comp continuous_subtypeVal) continuous_const
  let g₀ : C(K, WithLp 2 (Y × Z)) :=
    ⟨fun y ↦ WithLp.toLp 2 ((y : Y), (0 : Z)),
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.continuous.comp
        (continuous_subtypeVal.prodMk continuous_const)⟩
  have hm_le : ∀ γ ∈ TauCeti.minimaxPathSpace K₀ g₀, m ≤ TauCeti.pathSupremum φ γ := by
    intro γ hγ
    have hγ_bdry : ∀ y : K, ‖(y : Y)‖ = R → γ y = WithLp.toLp 2 ((y : Y), (0 : Z)) := by
      intro y hy
      exact TauCeti.mem_minimaxPathSpace_iff.mp hγ y hy
    obtain ⟨y, hy⟩ := saddlePoint_linking_hit hR γ hγ_bdry
    have hγy : γ y = WithLp.toLp 2 (y₀, WithLp.snd (γ y)) := by
      rw [← hy]
      rfl
    calc
      m ≤ φ (WithLp.toLp 2 (y₀, WithLp.snd (γ y))) := hlower (WithLp.snd (γ y))
      _ = φ (γ y) := by rw [← hγy]
      _ ≤ TauCeti.pathSupremum φ γ := TauCeti.le_pathSupremum hφ.continuous γ y
  have hbdd : BddBelow (TauCeti.pathSupremum φ '' TauCeti.minimaxPathSpace K₀ g₀) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact hm_le γ hγ
  set c : ℝ := TauCeti.minimaxValue φ K₀ g₀
  have hcm : m ≤ c := TauCeti.le_minimaxValue hm_le
  have hcM : c ≤ M := by
    have hle_g₀ : c ≤ TauCeti.pathSupremum φ g₀ :=
      TauCeti.minimaxValue_le_pathSupremum hbdd (TauCeti.self_mem_minimaxPathSpace K₀ g₀)
    have hg₀_le : TauCeti.pathSupremum φ g₀ ≤ M := by
      refine (TauCeti.pathSupremum_le_iff hφ.continuous).mpr fun y ↦ hupper y ?_
      simpa only [K, Metric.mem_closedBall, dist_zero_right] using y.property
    exact hle_g₀.trans hg₀_le
  have hboundary : ∀ y ∈ K₀, φ (g₀ y) < c := fun y hy ↦
    (hbdry y hy).trans_lt (hbm.trans_le hcm)
  obtain ⟨u_seq, hu_ps⟩ :=
    TauCeti.exists_isPalaisSmaleSeqAt_minimaxValue hK₀ hφ hbdd hboundary
  obtain ⟨u, σ, hσ, hlim⟩ := TauCeti.isPalaisSmaleAt_iff.mp (hps c ⟨hcm, hcM⟩) u_seq hu_ps
  have hsub := hu_ps.comp_strictMono hσ
  have hφu : φ u = c :=
    tendsto_nhds_unique ((hφ.continuous.tendsto u).comp hlim) hsub.tendsto_apply
  have hdf_zero : ‖fderiv ℝ φ u‖ = 0 := tendsto_nhds_unique
    (((hφ.continuous_fderiv one_ne_zero).norm.tendsto u).comp hlim) hsub.tendsto_norm_fderiv
  have hdf0 : fderiv ℝ φ u = 0 := by rwa [norm_eq_zero] at hdf_zero
  exact ⟨u, hdf0, hφu ▸ hcm, hφu ▸ hcM⟩

/-- **Finite-dimensional Rabinowitz saddle point theorem (bounded Palais--Smale sequences)**:
in finite dimensions, norm-boundedness of every Palais--Smale sequence at levels in $[m, M]$
already implies the Palais--Smale condition on $[m, M]$ by Bolzano--Weierstrass compactness of
closed balls, yielding a critical point $u \in Y \times_2 Z$ with $m \le \varphi(u) \le M$. -/
theorem exists_critPt_finiteDim_saddlePoint_of_bdd_ps
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {φ : WithLp 2 (Y × Z) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {y₀ : Y} {R m b M : ℝ} (hR : ‖y₀‖ < R) (hbm : b < m)
    (hlower : ∀ z : Z, m ≤ φ (WithLp.toLp 2 (y₀, z)))
    (hbdry : ∀ y : Y, ‖y‖ = R → φ (WithLp.toLp 2 (y, 0)) ≤ b)
    (hupper : ∀ y : Y, ‖y‖ ≤ R → φ (WithLp.toLp 2 (y, 0)) ≤ M)
    (hbdd : ∀ c ∈ Set.Icc m M, ∀ u : ℕ → WithLp 2 (Y × Z),
      TauCeti.IsPalaisSmaleSeqAt φ c u → ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) :
    ∃ u : WithLp 2 (Y × Z), fderiv ℝ φ u = 0 ∧ m ≤ φ u ∧ φ u ≤ M := by
  have : FiniteDimensional ℝ (WithLp 2 (Y × Z)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.toLinearEquiv.finiteDimensional
  refine exists_critPt_finiteDim_saddlePoint hφ hR hbm hlower hbdry hupper ?_
  intro c hc
  refine TauCeti.isPalaisSmaleAt_iff.mpr fun u hu ↦ ?_
  obtain ⟨C, hC⟩ := hbdd c hc u hu
  have hmem : ∀ n, u n ∈ Metric.closedBall (0 : WithLp 2 (Y × Z)) C := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hC n
  obtain ⟨uStar, _, σ, hσ, hlim⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (Y × Z)) C).tendsto_subseq hmem
  exact ⟨uStar, σ, hσ, hlim⟩

/-- Example showing that the quadratic saddle functional
$\varphi(y, z) = -\|y\|^2 + \|z\|^2$ on $\mathbb{R} \times_2 \mathbb{R}$ satisfies all hypotheses
of `exists_critPt_finiteDim_saddlePoint_of_bdd_ps` at $y_0 = 0$, $R = 1$, $m = 0$, $b = -1$,
$M = 0$, and consequently admits a critical point at level $0$. -/
theorem exists_critPt_finiteDim_saddlePoint_witness :
    let φ : WithLp 2 (ℝ × ℝ) → ℝ := fun u ↦ -‖WithLp.fst u‖ ^ 2 + ‖WithLp.snd u‖ ^ 2
    ContDiff ℝ 1 φ ∧
    (∀ z : ℝ, (0 : ℝ) ≤ φ (WithLp.toLp 2 ((0 : ℝ), z))) ∧
    (∀ y : ℝ, ‖y‖ = (1 : ℝ) → φ (WithLp.toLp 2 (y, (0 : ℝ))) ≤ -1) ∧
    (∀ y : ℝ, ‖y‖ ≤ (1 : ℝ) → φ (WithLp.toLp 2 (y, (0 : ℝ))) ≤ 0) ∧
    (∀ c ∈ Set.Icc (0 : ℝ) 0, ∀ u : ℕ → WithLp 2 (ℝ × ℝ),
      TauCeti.IsPalaisSmaleSeqAt φ c u → ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) ∧
    (∃ u : WithLp 2 (ℝ × ℝ), fderiv ℝ φ u = 0 ∧ (0 : ℝ) ≤ φ u ∧ φ u ≤ 0) := by
  intro φ
  have hφ_eq : φ = fun u ↦ -(WithLp.fstL 2 ℝ ℝ ℝ u) ^ 2 + (WithLp.sndL 2 ℝ ℝ ℝ u) ^ 2 := by
    ext u
    simp only [φ, WithLp.fstL_apply, WithLp.sndL_apply, Real.norm_eq_abs, sq_abs]
  have hφ : ContDiff ℝ 1 φ := by
    rw [hφ_eq]
    exact (((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.pow 2).neg).add ((WithLp.sndL 2 ℝ ℝ ℝ).contDiff.pow 2)
  have hderiv : ∀ u : WithLp 2 (ℝ × ℝ), HasFDerivAt φ
      ((-2 * WithLp.fst u) • WithLp.fstL 2 ℝ ℝ ℝ + (2 * WithLp.snd u) • WithLp.sndL 2 ℝ ℝ ℝ)
      u := by
    intro u
    rw [hφ_eq]
    have h1 : HasFDerivAt (fun v : WithLp 2 (ℝ × ℝ) ↦ -(WithLp.fstL 2 ℝ ℝ ℝ v) ^ 2)
        ((-2 * WithLp.fst u) • WithLp.fstL 2 ℝ ℝ ℝ) u := by
      convert (((WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt (x := u)).pow 2).neg using 1
      ext h
      simp only [neg_apply, smul_apply, WithLp.fstL_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have h2 : HasFDerivAt (fun v : WithLp 2 (ℝ × ℝ) ↦ (WithLp.sndL 2 ℝ ℝ ℝ v) ^ 2)
        ((2 * WithLp.snd u) • WithLp.sndL 2 ℝ ℝ ℝ) u := by
      convert ((WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt (x := u)).pow 2 using 1
      ext h
      simp only [smul_apply, WithLp.sndL_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]
    exact h1.add h2
  have hlower : ∀ z : ℝ, (0 : ℝ) ≤ φ (WithLp.toLp 2 ((0 : ℝ), z)) := by
    intro z
    change (0 : ℝ) ≤ -‖(0 : ℝ)‖ ^ 2 + ‖z‖ ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_add]
    positivity
  have hbdry : ∀ y : ℝ, ‖y‖ = (1 : ℝ) → φ (WithLp.toLp 2 (y, (0 : ℝ))) ≤ -1 := by
    intro y hy
    change -‖y‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 ≤ -1
    simp only [hy, one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, le_refl]
  have hcap : ∀ y : ℝ, ‖y‖ ≤ (1 : ℝ) → φ (WithLp.toLp 2 (y, (0 : ℝ))) ≤ 0 := by
    intro y _
    change -‖y‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 ≤ 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Left.neg_nonpos_iff]
    positivity
  have hps : ∀ c ∈ Set.Icc (0 : ℝ) 0, ∀ u : ℕ → WithLp 2 (ℝ × ℝ),
      TauCeti.IsPalaisSmaleSeqAt φ c u → ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C := by
    intro c _ u hu
    have hnorm_le : ∀ n : ℕ, 2 * ‖u n‖ ≤ ‖fderiv ℝ φ (u n)‖ := by
      intro n
      let v : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (-WithLp.fst (u n), WithLp.snd (u n))
      have hv_norm : ‖v‖ = ‖u n‖ := by
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        change √(‖-WithLp.fst (u n)‖ ^ 2 + ‖WithLp.snd (u n)‖ ^ 2) =
          √(‖WithLp.fst (u n)‖ ^ 2 + ‖WithLp.snd (u n)‖ ^ 2)
        rw [norm_neg]
      have hval : fderiv ℝ φ (u n) v = 2 * ‖u n‖ ^ 2 := by
        rw [(hderiv (u n)).fderiv]
        have hfst : WithLp.fst v = -WithLp.fst (u n) := rfl
        have hsnd : WithLp.snd v = WithLp.snd (u n) := rfl
        simp only [add_apply, smul_apply, WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul,
          hfst, hsnd]
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      have hle : 2 * ‖u n‖ ^ 2 ≤ ‖fderiv ℝ φ (u n)‖ * ‖u n‖ := by
        calc
          2 * ‖u n‖ ^ 2 = |fderiv ℝ φ (u n) v| := by
            rw [hval, abs_of_nonneg (by positivity)]
          _ = ‖fderiv ℝ φ (u n) v‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ φ (u n)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
          _ = ‖fderiv ℝ φ (u n)‖ * ‖u n‖ := by rw [hv_norm]
      rcases eq_or_lt_of_le (norm_nonneg (u n)) with h0 | hpos
      · rw [← h0, mul_zero]
        exact norm_nonneg _
      · nlinarith
    have hbdd_df : Bornology.IsBounded (Set.range fun n ↦ ‖fderiv ℝ φ (u n)‖) :=
      Metric.isBounded_range_of_tendsto _ hu.tendsto_norm_fderiv
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd_df
    refine ⟨B / 2, fun n ↦ ?_⟩
    have hn : ‖fderiv ℝ φ (u n)‖ ≤ B := by
      have h := hB (‖fderiv ℝ φ (u n)‖) ⟨n, rfl⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    linarith [hnorm_le n]
  exact ⟨hφ, hlower, hbdry, hcap, hps,
    exists_critPt_finiteDim_saddlePoint_of_bdd_ps (y₀ := (0 : ℝ)) (R := 1) (m := 0)
      (b := -1) (M := 0) hφ (by simp) (by norm_num) hlower hbdry hcap hps⟩

end CriticalPoint
