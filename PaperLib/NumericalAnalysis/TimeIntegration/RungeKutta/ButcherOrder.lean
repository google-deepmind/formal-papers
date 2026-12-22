module

public import PaperLib.NumericalAnalysis.TimeIntegration.AutonomousTaylor
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.KuttaThreeEighths
public import PaperLib.NumericalAnalysis.TimeIntegration.RKMK
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK
public import PaperLib.NumericalAnalysis.TimeIntegration.SymmetricAdjoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor

/-!
# Runge–Kutta Butcher Order Conditions, Classical Tableaux, and Global Convergence

Equivalence between the eight explicit fourth-order Butcher algebraic equations (`IsOrderFour`) and
the rooted-tree order-4 condition (`IsOrder 4`), algebraic stage-count barriers for explicit
node-consistent Runge–Kutta methods (`s = 1, 3`, complementing `not_isOrderThree_of_two_stage`),
canonical classical Runge–Kutta tableaux (`implicitTrapezoidTableau := outerThetaTableau (1 / 2)`,
together with norm, step-map, and exact-order extensions for upstream `classicRK4Tableau`,
`NumericalAnalysis.explicitMidpointTableau`, `ButcherTableau.kuttaRK3Tableau`, and
`ButcherTableau.kuttaThreeEighths`), general Banach-space order-1 local truncation error bounds,
and the general one-step Runge–Kutta global convergence theorem.

## Main declarations

- `ButcherTableau.isOrderFour_iff_isOrder_four`: equivalence of `ButcherTableau.IsOrderFour` and
  `ButcherTableau.IsOrder 4` under node consistency.
- `ButcherTableau.not_isOrderTwo_of_isExplicit_one`,
  `ButcherTableau.not_isOrderFour_of_isExplicit_three`: explicit stage-count barriers for orders 2
  and 4 (complementing upstream `ButcherTableau.not_isOrderThree_of_two_stage`).
- `NumericalAnalysis.RungeKutta.classicRK4Tableau_isOrderFour`,
  `NumericalAnalysis.RungeKutta.classicRK4Tableau_rowSumNorm`,
  `NumericalAnalysis.RungeKutta.classicRK4Tableau_weightNorm`,
  `NumericalAnalysis.RungeKutta.classicRK4Tableau_explicitStep_eq_rk4Step`: norm, order-4, and
  step-map properties of the classical 4-stage RK4 tableau.
- `NumericalAnalysis.RungeKutta.implicitTrapezoidTableau`,
  `NumericalAnalysis.RungeKutta.explicitMidpointTableau_rowSumNorm`,
  `NumericalAnalysis.RungeKutta.explicitMidpointTableau_weightNorm`,
  `NumericalAnalysis.RungeKutta.not_explicitMidpointTableau_isOrderThree`,
  `NumericalAnalysis.RungeKutta.explicitMidpointTableau_explicitStep_apply`,
  `NumericalAnalysis.RungeKutta.not_kuttaRK3Tableau_isOrderFour`,
  `NumericalAnalysis.RungeKutta.kuttaThreeEighths_rowSumNorm`,
  `NumericalAnalysis.RungeKutta.kuttaThreeEighths_isOrder_four`,
  `NumericalAnalysis.RungeKutta.not_kuttaThreeEighths_isOrder_five`: classical implicit trapezoid
  API and exact-order/norm extensions of upstream canonical tableaux.
- `ButcherTableau.norm_stageOut_sub_exact_le_of_isOrderOne`,
  `ButcherTableau.norm_rkStep_local_error_le_of_isOrderOne`,
  `ButcherTableau.norm_explicitStep_local_error_le_of_isOrderOne`: general order-1 local truncation
  error bounds for arbitrary `s`-stage implicit or explicit Butcher tableaux in any real normed
  space.
- `NumericalAnalysis.RungeKutta.rk_global_error_bound`,
  `NumericalAnalysis.RungeKutta.rk_global_error_bound_of_eq_zero`,
  `NumericalAnalysis.RungeKutta.explicitRK_global_error_bound`,
  `NumericalAnalysis.RungeKutta.rk_global_error_orderOne_flowOfLipschitz`: general Banach-space
  Runge–Kutta global convergence theorems (implicit contraction and explicit unconditional forms).
- `NumericalAnalysis.RungeKutta.exists_butcherOrder_hierarchy_witnesses`: combined separation and
  sharpness witness across orders 1 through 4 and explicit stage-count barriers.

## References

* Daniel Doehring, Michael Schlottke-Lakemper, Gregor J. Gassner, Manuel Torrilhon, *Multirate
  Time-Integration based on Dynamic ODE Partitioning through Adaptively Refined Meshes for
  Compressible Fluid Dynamics*, arXiv:2403.05144 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### Fourth-Order Algebraic Equivalence and Explicit Stage-Count Barriers -/

namespace ButcherTableau

section OrderFourAndBarriers

variable {s : ℕ}

/-- For any node-consistent Butcher tableau, the eight explicit fourth-order algebraic equations
`ButcherTableau.IsOrderFour` are equivalent to the rooted-tree order-4 condition
`ButcherTableau.IsOrder 4`. -/
theorem isOrderFour_iff_isOrder_four {T : ButcherTableau s} (hnc : T.IsNodeConsistent) :
    T.IsOrderFour ↔ T.IsOrder 4 := by
  rw [isOrderFour_iff, isOrder_four_iff hnc]
  have hmixed :
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) =
        ∑ i : Fin s, T.weights i * T.nodes i * Matrix.mulVec T.matrix T.nodes i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have htall :
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) =
        ∑ i : Fin s, T.weights i * Matrix.mulVec T.matrix (fun j ↦ T.nodes j ^ 2) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hchain :
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          T.weights i * T.matrix i j * T.matrix j k * T.nodes k) =
        ∑ i : Fin s, T.weights i * Matrix.mulVec T.matrix (Matrix.mulVec T.matrix T.nodes) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmixed, htall, hchain]
  constructor
  · rintro ⟨h3, h1, h2, h4, h5⟩
    exact ⟨h3, h1, h4, h2, h5⟩
  · rintro ⟨h3, h1, h4, h2, h5⟩
    exact ⟨h3, h1, h2, h4, h5⟩

/-- No explicit 1-stage node-consistent Butcher tableau satisfies the classical order-2
conditions. -/
theorem not_isOrderTwo_of_isExplicit_one (T : ButcherTableau 1) (hT : T.IsExplicit)
    (hnc : T.IsNodeConsistent) : ¬ T.IsOrderTwo := by
  intro h2
  have hc0 : T.nodes 0 = 0 := by
    rw [isNodeConsistent_iff.mp hnc 0, Fin.sum_univ_one]
    exact hT 0 0 le_rfl
  have hbc := (isOrderTwo_iff.mp h2).2
  rw [Fin.sum_univ_one, hc0, mul_zero] at hbc
  norm_num at hbc

/-- No explicit 3-stage node-consistent Butcher tableau satisfies the classical order-4
conditions. -/
theorem not_isOrderFour_of_isExplicit_three (T : ButcherTableau 3) (hT : T.IsExplicit)
    (hnc : T.IsNodeConsistent) : ¬ T.IsOrderFour := by
  intro h4
  have hc0 : T.nodes 0 = 0 := by
    rw [isNodeConsistent_iff.mp hnc 0, Fin.sum_univ_three]
    rw [hT 0 0 le_rfl, hT 0 1 (by decide), hT 0 2 (by decide), add_zero, add_zero]
  have hchain := (isOrderFour_iff.mp h4).2.2.2.2
  have hzero : ∀ i j k : Fin 3,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k = 0 := fun i j k ↦ by
    by_cases hij : i ≤ j
    · rw [hT i j hij, mul_zero, zero_mul, zero_mul]
    · by_cases hjk : j ≤ k
      · rw [hT j k hjk, mul_zero, zero_mul]
      · have hk0 : k = 0 := by omega
        rw [hk0, hc0, mul_zero]
  simp_rw [hzero, Finset.sum_const_zero] at hchain
  norm_num at hchain

end OrderFourAndBarriers

/-! ### General First-Order Local Truncation Error for Arbitrary Butcher Tableaux -/

section GeneralOrderOneLocalError

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_le_of_hasDerivWithinAt_le {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt G (G' u) (Set.Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma hasDerivWithinAt_iterated_sub_c2 {y : ℝ → E} {h u : ℝ} {k : ℕ} (hh : 0 < h)
    (hk : (k : WithTop ℕ∞) < 2) (hy : ContDiffOn ℝ 2 y (Set.Icc 0 h))
    (hu : u ∈ Set.Icc 0 h) :
    HasDerivWithinAt (fun t ↦ iteratedDerivWithin k y (Set.Icc 0 h) (h - t))
      ((-1 : ℝ) • iteratedDerivWithin (k + 1) y (Set.Icc 0 h) (h - u)) (Set.Icc 0 h) u := by
  have hm : Set.MapsTo (fun t : ℝ ↦ h - t) (Set.Icc 0 h) (Set.Icc 0 h) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hderiv :
      HasDerivWithinAt (iteratedDerivWithin k y (Set.Icc 0 h))
        (iteratedDerivWithin (k + 1) y (Set.Icc 0 h) (h - u)) (Set.Icc 0 h) (h - u) := by
    rw [iteratedDerivWithin_succ]
    exact (hy.differentiableOn_iteratedDerivWithin hk (uniqueDiffOn_Icc hh)
      (h - u) (hm hu)).hasDerivWithinAt
  exact hderiv.scomp u
    (by simpa using (hasDerivWithinAt_id u (Set.Icc 0 h)).const_sub h) hm

private lemma norm_euler_remainder_le_of_c2 {y : ℝ → E} {h M₂ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 h))
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂) :
    ‖y 0 + h • iteratedDerivWithin 1 y (Set.Icc 0 h) 0 - y h‖ ≤ M₂ / 2 * h ^ 2 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc 0 h)
  let y2 := iteratedDerivWithin 2 y (Set.Icc 0 h)
  let G : ℝ → E := fun u ↦ y (h - u) + u • y1 (h - u) - y h
  have hres := norm_le_of_hasDerivWithinAt_le (G := G) (G' := fun u ↦ -(u • y2 (h - u)))
    (B := fun u ↦ M₂ * u ^ 2 / 2) (B' := fun u ↦ M₂ * u) (b := h) hh.le
    (by simp [G]) (by simp)
    (fun u hu ↦ by
      have h0 : HasDerivWithinAt (fun t ↦ y (h - t)) ((-1 : ℝ) • y1 (h - u)) (Set.Icc 0 h) u := by
        simpa [y1] using hasDerivWithinAt_iterated_sub_c2 (k := 0) hh (by norm_num) hy hu
      have h1 := hasDerivWithinAt_iterated_sub_c2 (k := 1) hh (by norm_num) hy hu
      exact ((h0.add ((hasDerivWithinAt_id u _).smul h1)).sub_const (y h)).congr_deriv
        (by dsimp only [y1, y2, id]; module))
    (fun u ↦ (((hasDerivAt_pow 2 u).const_mul M₂).div_const 2).congr_deriv (by ring))
    (fun u hu ↦ by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, mul_comm M₂ u]
      exact mul_le_mul_of_nonneg_left
        (hM₂ (h - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩) hu.1)
  have heq : y 0 + h • y1 0 - y h = G h := by simp [G]
  rw [heq]
  exact hres.trans_eq (by ring)

/-- Stage displacement bound for any stage solution `Y` of an arbitrary `s`-stage Butcher tableau
`T` under `h * T.rowSumNorm * L ≤ θ < 1`:
`‖Y i - y₀‖ ≤ h * T.rowSumNorm * ‖f y₀‖ / (1 - θ)` for every stage `i : Fin s`. -/
theorem norm_stage_sub_init_le (T : ButcherTableau s) {f : E → E} {L θ h : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hθ_lt : θ < 1) (hstep : h * T.rowSumNorm * L ≤ θ)
    {y₀ : E} {Y : Fin s → E} (hY : T.IsStageSolution f h y₀ Y) (i : Fin s) :
    ‖Y i - y₀‖ ≤ h * T.rowSumNorm * ‖f y₀‖ / (1 - θ) := by
  let δ : Fin s → E := fun j ↦ Y j - y₀
  have hcomp : ∀ k : Fin s, ‖δ k‖ ≤ h * T.rowSumNorm * ‖f y₀‖ + θ * ‖δ‖ := fun k ↦ by
    have hk := isStageSolution_iff_forall.mp hY k
    have hdiff : δ k = h • ∑ j : Fin s, T.matrix k j • (f (Y j) - f y₀) +
        h • ∑ j : Fin s, T.matrix k j • f y₀ := by
      dsimp only [δ]
      rw [← hk, add_sub_cancel_left, ← smul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, sub_add_cancel]
    have h1 : ‖h • ∑ j : Fin s, T.matrix k j • (f (Y j) - f y₀)‖ ≤ θ * ‖δ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      calc
        h * ‖∑ j : Fin s, T.matrix k j • (f (Y j) - f y₀)‖
            ≤ h * ∑ j : Fin s, ‖T.matrix k j • (f (Y j) - f y₀)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh
        _ = h * ∑ j : Fin s, |T.matrix k j| * ‖f (Y j) - f y₀‖ := by simp [norm_smul]
        _ ≤ h * ∑ j : Fin s, |T.matrix k j| * (L * ‖δ‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((hf (Y j) y₀).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm δ j) hL))
            (abs_nonneg _)) hh
        _ = h * (∑ j : Fin s, |T.matrix k j|) * L * ‖δ‖ := by rw [← Finset.sum_mul]; ring
        _ ≤ h * T.rowSumNorm * L * ‖δ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm k) hh) hL) (norm_nonneg _)
        _ ≤ θ * ‖δ‖ := mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
    have h2 : ‖h • ∑ j : Fin s, T.matrix k j • f y₀‖ ≤ h * T.rowSumNorm * ‖f y₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      calc
        h * ‖∑ j : Fin s, T.matrix k j • f y₀‖
            ≤ h * ∑ j : Fin s, ‖T.matrix k j • f y₀‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh
        _ = h * (∑ j : Fin s, |T.matrix k j|) * ‖f y₀‖ := by
          simp only [norm_smul, Real.norm_eq_abs, ← Finset.sum_mul]; ring
        _ ≤ h * T.rowSumNorm * ‖f y₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm k) hh) (norm_nonneg _)
    rw [hdiff]
    exact (norm_add_le _ _).trans (by linarith)
  have hθ_nn : 0 ≤ θ := le_trans (mul_nonneg (mul_nonneg hh T.rowSumNorm_nonneg) hL) hstep
  have hsup : ‖δ‖ ≤ h * T.rowSumNorm * ‖f y₀‖ + θ * ‖δ‖ :=
    (pi_norm_le_iff_of_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg hh T.rowSumNorm_nonneg) (norm_nonneg _))
        (mul_nonneg hθ_nn (norm_nonneg _)))).2 hcomp
  have hδ_le : ‖δ‖ ≤ h * T.rowSumNorm * ‖f y₀‖ / (1 - θ) := by
    rw [le_div_iff₀ (sub_pos.mpr hθ_lt)]; linarith
  exact (norm_le_pi_norm δ i).trans hδ_le

/-- **General First-Order Local Truncation Error**: for any `s`-stage Butcher tableau `T`
satisfying `T.IsOrderOne`, any `L`-Lipschitz vector field `f : E → E` on a real normed space `E`,
any `C^2` solution `y` of `y' = f(y)` on `[0, h]` (`h > 0`) with `‖f (y 0)‖ ≤ M₁` and
`‖y''(t)‖ ≤ M₂`, and any stage solution `Y` under `h * T.rowSumNorm * L ≤ θ < 1`,
`‖T.stageOut f h (y 0) Y - y h‖ ≤ (M₂ / 2 + T.weightNorm * T.rowSumNorm * L * M₁ / (1 - θ)) * h^2`.
-/
theorem norm_stageOut_sub_exact_le_of_isOrderOne (T : ButcherTableau s) (h1 : T.IsOrderOne)
    {f : E → E} {y : ℝ → E} {L θ h M₁ M₂ : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hθ_lt : θ < 1) (hstep : h * T.rowSumNorm * L ≤ θ)
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 h))
    (hy_ode : HasDerivWithinAt y (f (y 0)) (Set.Icc 0 h) 0)
    (hM₁ : ‖f (y 0)‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂)
    {Y : Fin s → E} (hY : T.IsStageSolution f h (y 0) Y) :
    ‖T.stageOut f h (y 0) Y - y h‖ ≤
      (M₂ / 2 + T.weightNorm * T.rowSumNorm * L * M₁ / (1 - θ)) * h ^ 2 := by
  have hy1_0 : iteratedDerivWithin 1 y (Set.Icc 0 h) 0 = f (y 0) := by
    rw [iteratedDerivWithin_one]
    exact hy_ode.derivWithin (uniqueDiffOn_Icc hh 0 ⟨le_rfl, hh.le⟩)
  have heuler : ‖y 0 + h • f (y 0) - y h‖ ≤ M₂ / 2 * h ^ 2 := by
    rw [← hy1_0]; exact norm_euler_remainder_le_of_c2 hh hy hM₂
  have hsplit : T.stageOut f h (y 0) Y - y h =
      (y 0 + h • f (y 0) - y h) + h • ∑ i : Fin s, T.weights i • (f (Y i) - f (y 0)) := by
    have hsum_b : ∑ i : Fin s, T.weights i • f (y 0) = f (y 0) := by
      rw [← Finset.sum_smul, isOrderOne_iff.mp h1, one_smul]
    rw [stageOut_apply]
    have hsub : (∑ i : Fin s, T.weights i • f (Y i)) - f (y 0) =
        ∑ i : Fin s, T.weights i • (f (Y i) - f (y 0)) := by
      conv_lhs => rw [← hsum_b]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    have hadd : y 0 + h • ∑ i : Fin s, T.weights i • f (Y i) =
        (y 0 + h • f (y 0)) + h • ∑ i : Fin s, T.weights i • (f (Y i) - f (y 0)) := by
      rw [← hsub, smul_sub]; abel
    rw [hadd]; abel
  have hpert : ‖h • ∑ i : Fin s, T.weights i • (f (Y i) - f (y 0))‖ ≤
      T.weightNorm * T.rowSumNorm * L * M₁ / (1 - θ) * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hstage : ∀ i : Fin s, ‖f (Y i) - f (y 0)‖ ≤
        L * (h * T.rowSumNorm * M₁ / (1 - θ)) := fun i ↦ by
      calc
        ‖f (Y i) - f (y 0)‖ ≤ L * ‖Y i - y 0‖ := hf (Y i) (y 0)
        _ ≤ L * (h * T.rowSumNorm * ‖f (y 0)‖ / (1 - θ)) :=
          mul_le_mul_of_nonneg_left
            (T.norm_stage_sub_init_le hh.le hL hf hθ_lt hstep hY i) hL
        _ ≤ L * (h * T.rowSumNorm * M₁ / (1 - θ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM₁ (mul_nonneg hh.le T.rowSumNorm_nonneg))
            (sub_pos.mpr hθ_lt).le) hL
    calc
      h * ‖∑ i : Fin s, T.weights i • (f (Y i) - f (y 0))‖
          ≤ h * ∑ i : Fin s, ‖T.weights i • (f (Y i) - f (y 0))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh.le
      _ = h * ∑ i : Fin s, |T.weights i| * ‖f (Y i) - f (y 0)‖ := by simp [norm_smul]
      _ ≤ h * ∑ i : Fin s, |T.weights i| * (L * (h * T.rowSumNorm * M₁ / (1 - θ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hstage i) (abs_nonneg _)) hh.le
      _ = T.weightNorm * T.rowSumNorm * L * M₁ / (1 - θ) * h ^ 2 := by
        rw [← Finset.sum_mul, ← T.weightNorm_def]; ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

/-- Specialization of `norm_stageOut_sub_exact_le_of_isOrderOne` to the Banach-contraction step
`T.rkStep`. -/
theorem norm_rkStep_local_error_le_of_isOrderOne [CompleteSpace E] (T : ButcherTableau s)
    (h1 : T.IsOrderOne) {f : E → E} {y : ℝ → E} {L θ h M₁ M₂ : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hstep : |h| * T.rowSumNorm * L ≤ θ)
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 h))
    (hy_ode : HasDerivWithinAt y (f (y 0)) (Set.Icc 0 h) 0)
    (hM₁ : ‖f (y 0)‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂) :
    ‖T.rkStep hf hL hθ hstep (y 0) - y h‖ ≤
      (M₂ / 2 + T.weightNorm * T.rowSumNorm * L * M₁ / (1 - θ)) * h ^ 2 := by
  have hstep' : h * T.rowSumNorm * L ≤ θ := by rwa [abs_of_pos hh] at hstep
  exact T.norm_stageOut_sub_exact_le_of_isOrderOne h1 hh hL hf hθ.2 hstep' hy hy_ode hM₁ hM₂
    (T.isStageSolution_stages hf hL hθ hstep (y 0))

/-- Specialization of `norm_stageOut_sub_exact_le_of_isOrderOne` to `T.explicitStep` for explicit
order-1 tableaux without completeness. -/
theorem norm_explicitStep_local_error_le_of_isOrderOne (T : ButcherTableau s) (hT : T.IsExplicit)
    (h1 : T.IsOrderOne) {f : E → E} {y : ℝ → E} {L θ h M₁ M₂ : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hθ_lt : θ < 1) (hstep : h * T.rowSumNorm * L ≤ θ)
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 h))
    (hy_ode : HasDerivWithinAt y (f (y 0)) (Set.Icc 0 h) 0)
    (hM₁ : ‖f (y 0)‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂) :
    ‖T.explicitStep f h (y 0) - y h‖ ≤
      (M₂ / 2 + T.weightNorm * T.rowSumNorm * L * M₁ / (1 - θ)) * h ^ 2 :=
  T.norm_stageOut_sub_exact_le_of_isOrderOne h1 hh hL hf hθ_lt hstep hy hy_ode hM₁ hM₂
    (T.isStageSolution_explicitStages hT f h (y 0))

end GeneralOrderOneLocalError

end ButcherTableau

/-! ### Classical Runge–Kutta Tableaux and Global Convergence -/

namespace NumericalAnalysis.RungeKutta

section ClassicRK4Bridge

/-- The classical 4-stage RK4 tableau satisfies `ButcherTableau.IsOrderFour`. -/
theorem classicRK4Tableau_isOrderFour : classicRK4Tableau.IsOrderFour :=
  (ButcherTableau.isOrderFour_iff_isOrder_four classicRK4Tableau_isNodeConsistent).2
    classicRK4Tableau_isOrder_four

/-- The `ℓ^∞` row-sum norm of `classicRK4Tableau` equals `1`. -/
@[simp, grind =] lemma classicRK4Tableau_rowSumNorm : classicRK4Tableau.rowSumNorm = 1 := by
  have hle : classicRK4Tableau.rowSumNorm ≤ 1 := by
    rw [ButcherTableau.rowSumNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦ by
      fin_cases i
      · simp [classicRK4Tableau_matrix_apply]
      · simp [Fin.sum_univ_four, classicRK4Tableau_matrix_apply]
      · simp [Fin.sum_univ_four, classicRK4Tableau_matrix_apply]
      · simp [Fin.sum_univ_four, classicRK4Tableau_matrix_apply]
  have hge : 1 ≤ classicRK4Tableau.rowSumNorm := by
    have h3 := classicRK4Tableau.sum_abs_matrix_le_rowSumNorm 3
    simp [Fin.sum_univ_four, classicRK4Tableau_matrix_apply] at h3
    linarith
  exact le_antisymm hle hge

/-- The `ℓ^1` weight norm of `classicRK4Tableau` equals `1`. -/
@[simp, grind =] lemma classicRK4Tableau_weightNorm : classicRK4Tableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_four]
  simp [classicRK4Tableau_weights_apply]
  norm_num

/-- On any autonomous vector field `f : E → E` over a real vector space `E`, the explicit
Runge–Kutta step `classicRK4Tableau.explicitStep f h y₀` coincides identically with
`rk4Step (fun _ ↦ f) h 0 y₀` from `RungeKuttaFour`. -/
theorem classicRK4Tableau_explicitStep_eq_rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) :
    classicRK4Tableau.explicitStep f h y₀ = rk4Step (fun _ ↦ f) h 0 y₀ := by
  have hY0 : classicRK4Tableau.explicitStages f h y₀ 0 = y₀ :=
    classicRK4Tableau.explicitStages_zero f h y₀
  have hY1 : classicRK4Tableau.explicitStages f h y₀ 1 = y₀ + (h / 2) • f y₀ := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [classicRK4Tableau_matrix_apply, hY0, smul_smul, div_eq_mul_inv]
  have hY2 : classicRK4Tableau.explicitStages f h y₀ 2 =
      y₀ + (h / 2) • f (y₀ + (h / 2) • f y₀) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [classicRK4Tableau_matrix_apply, hY1, smul_smul, div_eq_mul_inv]
  have hY3 : classicRK4Tableau.explicitStages f h y₀ 3 =
      y₀ + h • f (y₀ + (h / 2) • f (y₀ + (h / 2) • f y₀)) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [classicRK4Tableau_matrix_apply, hY2]
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_four,
    rk4Step_apply, rk4Increment_apply, rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply,
    rk4Stage1_apply]
  simp only [classicRK4Tableau_weights_apply, hY0, hY1, hY2, hY3, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  module

end ClassicRK4Bridge

/-! ### Implicit Trapezoid (Crank–Nicolson / 2-Stage Lobatto IIIA) Tableau -/

section ImplicitTrapezoid

/-- The 2-stage implicit trapezoidal (Crank–Nicolson / Lobatto IIIA) Butcher tableau with
`A = [[0, 0], [1/2, 1/2]]`, `b = (1/2, 1/2)`, and `c = (0, 1)`, realized as the canonical
`θ = 1 / 2` instance of `ButcherTableau.outerThetaTableau`. -/
noncomputable def implicitTrapezoidTableau : ButcherTableau 2 :=
  ButcherTableau.outerThetaTableau (1 / 2)

/-- Definitional unfolding of `implicitTrapezoidTableau` as
`ButcherTableau.outerThetaTableau (1 / 2)`. -/
lemma implicitTrapezoidTableau_def :
    implicitTrapezoidTableau = ButcherTableau.outerThetaTableau (1 / 2) := by rfl

/-- Entry `(0, 0)` of `implicitTrapezoidTableau.matrix`. -/
@[simp, grind =] lemma implicitTrapezoidTableau_matrix_zero_zero :
    implicitTrapezoidTableau.matrix 0 0 = 0 := by
  exact ButcherTableau.outerThetaTableau_matrix_zero_zero (1 / 2)

/-- Entry `(0, 1)` of `implicitTrapezoidTableau.matrix`. -/
@[simp, grind =] lemma implicitTrapezoidTableau_matrix_zero_one :
    implicitTrapezoidTableau.matrix 0 1 = 0 := by
  exact ButcherTableau.outerThetaTableau_matrix_zero_one (1 / 2)

/-- Entry `(1, 0)` of `implicitTrapezoidTableau.matrix`. -/
@[simp, grind =] lemma implicitTrapezoidTableau_matrix_one_zero :
    implicitTrapezoidTableau.matrix 1 0 = 1 / 2 := by
  rw [implicitTrapezoidTableau_def, ButcherTableau.outerThetaTableau_matrix_one_zero]
  norm_num

/-- Entry `(1, 1)` of `implicitTrapezoidTableau.matrix`. -/
@[simp, grind =] lemma implicitTrapezoidTableau_matrix_one_one :
    implicitTrapezoidTableau.matrix 1 1 = 1 / 2 := by
  exact ButcherTableau.outerThetaTableau_matrix_one_one (1 / 2)

/-- Quadrature weights of `implicitTrapezoidTableau`. -/
@[simp, grind =] lemma implicitTrapezoidTableau_weights_apply (i : Fin 2) :
    implicitTrapezoidTableau.weights i = 1 / 2 := by
  fin_cases i
  · rw [implicitTrapezoidTableau_def, Fin.zero_eta, ButcherTableau.outerThetaTableau_weights_zero]
    norm_num
  · exact ButcherTableau.outerThetaTableau_weights_one (1 / 2)

/-- First node of `implicitTrapezoidTableau`. -/
@[simp, grind =] lemma implicitTrapezoidTableau_nodes_zero :
    implicitTrapezoidTableau.nodes 0 = 0 := by
  exact ButcherTableau.outerThetaTableau_nodes_zero (1 / 2)

/-- Second node of `implicitTrapezoidTableau`. -/
@[simp, grind =] lemma implicitTrapezoidTableau_nodes_one :
    implicitTrapezoidTableau.nodes 1 = 1 := by
  exact ButcherTableau.outerThetaTableau_nodes_one (1 / 2)

/-- The `ℓ^∞` row-sum norm of `implicitTrapezoidTableau` equals `1`. -/
@[simp, grind =] lemma implicitTrapezoidTableau_rowSumNorm :
    implicitTrapezoidTableau.rowSumNorm = 1 := by
  have hle : implicitTrapezoidTableau.rowSumNorm ≤ 1 := by
    rw [ButcherTableau.rowSumNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦ by
      fin_cases i
      · simp [Fin.sum_univ_two]
      · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two,
          implicitTrapezoidTableau_matrix_one_zero, implicitTrapezoidTableau_matrix_one_one]
        norm_num
  have hge : 1 ≤ implicitTrapezoidTableau.rowSumNorm := by
    have h1 := implicitTrapezoidTableau.sum_abs_matrix_le_rowSumNorm 1
    simp only [Fin.sum_univ_two, Fin.isValue, implicitTrapezoidTableau_matrix_one_zero,
      implicitTrapezoidTableau_matrix_one_one] at h1
    norm_num at h1; linarith
  exact le_antisymm hle hge

/-- The `ℓ^1` weight norm of `implicitTrapezoidTableau` equals `1`. -/
@[simp, grind =] lemma implicitTrapezoidTableau_weightNorm :
    implicitTrapezoidTableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_two]
  norm_num

/-- `implicitTrapezoidTableau` is node-consistent. -/
theorem implicitTrapezoidTableau_isNodeConsistent :
    implicitTrapezoidTableau.IsNodeConsistent := by
  exact ButcherTableau.outerThetaTableau_isNodeConsistent (1 / 2)

/-- `implicitTrapezoidTableau` is diagonally implicit (lower triangular). -/
theorem implicitTrapezoidTableau_isDiagonallyImplicit :
    implicitTrapezoidTableau.IsDiagonallyImplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `implicitTrapezoidTableau` is not explicit. -/
theorem not_implicitTrapezoidTableau_isExplicit :
    ¬ implicitTrapezoidTableau.IsExplicit := by
  intro h
  have h11 := h 1 1 le_rfl
  norm_num at h11

/-- `implicitTrapezoidTableau` satisfies the classical order-2 Butcher conditions. -/
theorem implicitTrapezoidTableau_isOrderTwo : implicitTrapezoidTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  constructor
  · simp
  · simp [Fin.sum_univ_two]

/-- `implicitTrapezoidTableau` violates the classical order-3 Butcher conditions. -/
theorem not_implicitTrapezoidTableau_isOrderThree : ¬ implicitTrapezoidTableau.IsOrderThree := by
  intro h3
  have hquad := (ButcherTableau.isOrderThree_iff.mp h3).2.1
  simp [Fin.sum_univ_two] at hquad

/-- Stage-equation characterization of the implicit trapezoidal method on any real module `E`:
`Y 0 = y₀` and `Y 1 = y₀ + (h / 2) • (f y₀ + f (Y 1))`. -/
theorem isStageSolution_implicitTrapezoidTableau_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin 2 → E) :
    implicitTrapezoidTableau.IsStageSolution f h y₀ Y ↔
      Y 0 = y₀ ∧ Y 1 = y₀ + (h / 2) • (f y₀ + f (Y 1)) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  constructor
  · intro hY
    have h0 := hY 0
    have h1 := hY 1
    simp only [Fin.sum_univ_two, implicitTrapezoidTableau_matrix_zero_zero,
      implicitTrapezoidTableau_matrix_zero_one, zero_smul, add_zero, smul_zero] at h0
    simp only [Fin.sum_univ_two, implicitTrapezoidTableau_matrix_one_zero,
      implicitTrapezoidTableau_matrix_one_one, ← h0] at h1
    refine ⟨h0.symm, ?_⟩
    rw [← smul_add, smul_smul, mul_one_div] at h1
    exact h1.symm
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simp [Fin.sum_univ_two, h0]
    · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two,
        implicitTrapezoidTableau_matrix_one_zero, implicitTrapezoidTableau_matrix_one_one, h0]
      rw [← smul_add, smul_smul, mul_one_div]
      exact h1.symm

/-- Because `implicitTrapezoidTableau` is stiffly accurate (its last row equals its weight vector),
its stage readout coincides with the final stage `Y 1`. -/
theorem stageOut_implicitTrapezoidTableau_eq_stage_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin 2 → E}
    (hY : implicitTrapezoidTableau.IsStageSolution f h y₀ Y) :
    implicitTrapezoidTableau.stageOut f h y₀ Y = Y 1 := by
  rw [ButcherTableau.stageOut_apply, ← ButcherTableau.isStageSolution_iff_forall.mp hY 1]
  refine congrArg (fun v ↦ y₀ + h • v) (Finset.sum_congr rfl fun j _ ↦ ?_)
  fin_cases j
  · simp
  · simp

end ImplicitTrapezoid

/-! ### Extensions of Explicit Midpoint RK2, Kutta RK3, and Kutta 3/8-Rule RK4 -/

section ExplicitClassicalTableaux

/-- The `ℓ^∞` row-sum norm of `NumericalAnalysis.explicitMidpointTableau` equals `1 / 2`. -/
@[simp, grind =] lemma explicitMidpointTableau_rowSumNorm :
    NumericalAnalysis.explicitMidpointTableau.rowSumNorm = 1 / 2 := by
  have hm00 : NumericalAnalysis.explicitMidpointTableau.matrix 0 0 = 0 := rfl
  have hm01 : NumericalAnalysis.explicitMidpointTableau.matrix 0 1 = 0 := rfl
  have hm10 : NumericalAnalysis.explicitMidpointTableau.matrix 1 0 = 1 / 2 := rfl
  have hm11 : NumericalAnalysis.explicitMidpointTableau.matrix 1 1 = 0 := rfl
  have hle : NumericalAnalysis.explicitMidpointTableau.rowSumNorm ≤ 1 / 2 := by
    rw [ButcherTableau.rowSumNorm_def]
    change (((Finset.univ.sup fun i : Fin 2 ↦
      ∑ j : Fin 2, ‖NumericalAnalysis.explicitMidpointTableau.matrix i j‖₊) : NNReal) : ℝ) ≤
      (((1 / 2 : NNReal) : NNReal) : ℝ)
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
    fin_cases i
    · rw [Fin.sum_univ_two]
      change ‖NumericalAnalysis.explicitMidpointTableau.matrix 0 0‖₊ +
        ‖NumericalAnalysis.explicitMidpointTableau.matrix 0 1‖₊ ≤ 1 / 2
      simp [hm00, hm01]
    · rw [Fin.sum_univ_two]
      change ‖NumericalAnalysis.explicitMidpointTableau.matrix 1 0‖₊ +
        ‖NumericalAnalysis.explicitMidpointTableau.matrix 1 1‖₊ ≤ 1 / 2
      rw [hm10, hm11, nnNorm_zero, add_zero, ← NNReal.coe_le_coe]
      norm_num
  have hge : 1 / 2 ≤ NumericalAnalysis.explicitMidpointTableau.rowSumNorm := by
    have h1 := NumericalAnalysis.explicitMidpointTableau.sum_abs_matrix_le_rowSumNorm 1
    rw [Fin.sum_univ_two, hm10, hm11] at h1
    norm_num at h1; linarith
  exact le_antisymm hle hge

/-- The `ℓ^1` weight norm of `NumericalAnalysis.explicitMidpointTableau` equals `1`. -/
@[simp, grind =] lemma explicitMidpointTableau_weightNorm :
    NumericalAnalysis.explicitMidpointTableau.weightNorm = 1 := by
  have hb0 : NumericalAnalysis.explicitMidpointTableau.weights 0 = 0 := rfl
  have hb1 : NumericalAnalysis.explicitMidpointTableau.weights 1 = 1 := rfl
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_two, hb0, hb1]
  norm_num

/-- `NumericalAnalysis.explicitMidpointTableau` violates the classical order-3 Butcher
conditions. -/
theorem not_explicitMidpointTableau_isOrderThree :
    ¬ NumericalAnalysis.explicitMidpointTableau.IsOrderThree :=
  ButcherTableau.not_isOrderThree_of_two_stage
    NumericalAnalysis.explicitMidpointTableau_isExplicit
    NumericalAnalysis.explicitMidpointTableau_isNodeConsistent

/-- Explicit closed-form one-step formula for the explicit midpoint RK2 method:
`y₀ + h • f (y₀ + (h / 2) • f y₀)`. -/
theorem explicitMidpointTableau_explicitStep_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) :
    NumericalAnalysis.explicitMidpointTableau.explicitStep f h y₀ =
      y₀ + h • f (y₀ + (h / 2) • f y₀) := by
  have hm10 : NumericalAnalysis.explicitMidpointTableau.matrix 1 0 = 1 / 2 := rfl
  have hb0 : NumericalAnalysis.explicitMidpointTableau.weights 0 = 0 := rfl
  have hb1 : NumericalAnalysis.explicitMidpointTableau.weights 1 = 1 := rfl
  have h0 : NumericalAnalysis.explicitMidpointTableau.explicitStages f h y₀ 0 = y₀ :=
    NumericalAnalysis.explicitMidpointTableau.explicitStages_zero f h y₀
  have h1 : NumericalAnalysis.explicitMidpointTableau.explicitStages f h y₀ 1 =
      y₀ + (h / 2) • f y₀ := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_two]
    simp [h0, hm10, smul_smul, div_eq_mul_inv]
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_two]
  simp [h1, hb0, hb1]

/-- `ButcherTableau.kuttaRK3Tableau` violates the classical order-4 Butcher conditions. -/
theorem not_kuttaRK3Tableau_isOrderFour : ¬ ButcherTableau.kuttaRK3Tableau.IsOrderFour :=
  ButcherTableau.not_isOrderFour_of_isExplicit_three ButcherTableau.kuttaRK3Tableau
    ButcherTableau.kuttaRK3Tableau_isExplicit ButcherTableau.kuttaRK3Tableau_isNodeConsistent

/-- The `ℓ^∞` row-sum norm of `ButcherTableau.kuttaThreeEighths` equals `3`. -/
@[simp, grind =] lemma kuttaThreeEighths_rowSumNorm :
    ButcherTableau.kuttaThreeEighths.rowSumNorm = 3 := by
  have hle : ButcherTableau.kuttaThreeEighths.rowSumNorm ≤ 3 := by
    rw [ButcherTableau.rowSumNorm_def]
    change (((Finset.univ.sup fun i : Fin 4 ↦
      ∑ j : Fin 4, ‖ButcherTableau.kuttaThreeEighths.matrix i j‖₊) : NNReal) : ℝ) ≤
      (((3 : NNReal) : NNReal) : ℝ)
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
    rw [← NNReal.coe_le_coe]
    fin_cases i
    · simp [ButcherTableau.kuttaThreeEighths_matrix_of_le]
    · simp [Fin.sum_univ_four, ButcherTableau.kuttaThreeEighths_matrix_of_le,
        ButcherTableau.kuttaThreeEighths_matrix_one_zero]
      norm_num
    · simp [Fin.sum_univ_four, ButcherTableau.kuttaThreeEighths_matrix_of_le,
        ButcherTableau.kuttaThreeEighths_matrix_two_zero,
        ButcherTableau.kuttaThreeEighths_matrix_two_one]
      norm_num
    · simp [Fin.sum_univ_four, ButcherTableau.kuttaThreeEighths_matrix_of_le,
        ButcherTableau.kuttaThreeEighths_matrix_three_zero,
        ButcherTableau.kuttaThreeEighths_matrix_three_one,
        ButcherTableau.kuttaThreeEighths_matrix_three_two]
      norm_num
  have hge : 3 ≤ ButcherTableau.kuttaThreeEighths.rowSumNorm := by
    have h3 := ButcherTableau.kuttaThreeEighths.sum_abs_matrix_le_rowSumNorm 3
    simp [Fin.sum_univ_four, ButcherTableau.kuttaThreeEighths_matrix_of_le,
      ButcherTableau.kuttaThreeEighths_matrix_three_zero,
      ButcherTableau.kuttaThreeEighths_matrix_three_one,
      ButcherTableau.kuttaThreeEighths_matrix_three_two] at h3
    norm_num at h3; linarith
  exact le_antisymm hle hge

/-- `ButcherTableau.kuttaThreeEighths` satisfies the rooted-tree order-4 condition `IsOrder 4`. -/
theorem kuttaThreeEighths_isOrder_four : ButcherTableau.kuttaThreeEighths.IsOrder 4 :=
  (ButcherTableau.isOrderFour_iff_isOrder_four ButcherTableau.kuttaThreeEighths_isNodeConsistent).1
    ButcherTableau.kuttaThreeEighths_isOrderFour

/-- `ButcherTableau.kuttaThreeEighths` violates the order-5 rooted-tree condition `IsOrder 5`. -/
theorem not_kuttaThreeEighths_isOrder_five : ¬ ButcherTableau.kuttaThreeEighths.IsOrder 5 := by
  intro h5
  have hcond := ((ButcherTableau.isOrder_five_iff
    ButcherTableau.kuttaThreeEighths_isNodeConsistent).mp h5).2.1
  simp [Fin.sum_univ_four, ButcherTableau.kuttaThreeEighths_weights_zero,
    ButcherTableau.kuttaThreeEighths_weights_one, ButcherTableau.kuttaThreeEighths_weights_two,
    ButcherTableau.kuttaThreeEighths_weights_three, ButcherTableau.kuttaThreeEighths_nodes_zero,
    ButcherTableau.kuttaThreeEighths_nodes_one, ButcherTableau.kuttaThreeEighths_nodes_two,
    ButcherTableau.kuttaThreeEighths_nodes_three] at hcond
  norm_num at hcond

end ExplicitClassicalTableaux

/-! ### General Runge–Kutta Global Convergence Theorems -/

section GlobalConvergence

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **General Runge–Kutta Global Convergence Theorem (Implicit Contraction Form)**:
for any `s`-stage Butcher tableau `T`, `L`-Lipschitz vector field `f : E → E` on a real Banach space
`E`, contraction parameter `θ ∈ [0, 1)`, step size `0 ≤ h` with `|h| * T.rowSumNorm * L ≤ θ`, and
reference trajectory `y : ℝ → E` whose single-step local truncation error satisfies
`‖T.rkStep hf hL hθ hh (y (m * h)) - y ((m + 1) * h)‖ ≤ C_loc * h^(p + 1)` for all `m < n`,
the iterated Runge–Kutta trajectory satisfies
`‖(T.rkStep ...)^[n] y₀ - y (n * h)‖ ≤ exp (Λ * (n * h)) * ‖y₀ - y 0‖ + C_loc * h^p * ψ_Λ(n * h)`
with effective Lipschitz constant `Λ = T.weightNorm * L / (1 - θ)`. -/
theorem rk_global_error_bound [CompleteSpace E] (T : ButcherTableau s)
    {f : E → E} {y : ℝ → E} {L θ h C_loc : ℝ} {p n : ℕ} (y₀ : E)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh_nonneg : 0 ≤ h)
    (hh : |h| * T.rowSumNorm * L ≤ θ) (hC : 0 ≤ C_loc)
    (hloc : ∀ m < n,
      ‖T.rkStep hf hL hθ hh (y (m * h)) - y (((m : ℝ) + 1) * h)‖ ≤ C_loc * h ^ (p + 1)) :
    let Λ : ℝ := T.weightNorm * L / (1 - θ)
    ‖(T.rkStep hf hL hθ hh)^[n] y₀ - y (n * h)‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (n * h) := by
  intro Λ
  have hΛ : 0 ≤ Λ := div_nonneg (mul_nonneg T.weightNorm_nonneg hL) (sub_pos.mpr hθ.2).le
  let Φ : ℝ → E → E := fun _ ↦ T.rkStep hf hL hθ hh
  have hstab : ∀ u v : E, ‖Φ h u - Φ h v‖ ≤ (1 + h * Λ) * ‖u - v‖ := fun u v ↦ by
    have hstep := T.norm_rkStep_sub_le hf hL hθ hh u v
    rwa [abs_of_nonneg hh_nonneg] at hstep
  have hgeom : ‖(Φ h)^[n] y₀ - y (n * h)‖ ≤
      (1 + h * Λ) ^ n * ‖y₀ - y 0‖ +
        C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm := ih fun k hk ↦ hloc k (Nat.lt_succ_of_lt hk)
      rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      have hsplit : Φ h ((Φ h)^[m] y₀) - y (((m : ℝ) + 1) * h) =
          (Φ h ((Φ h)^[m] y₀) - Φ h (y (m * h))) +
            (Φ h (y (m * h)) - y (((m : ℝ) + 1) * h)) := by abel
      calc
        ‖Φ h ((Φ h)^[m] y₀) - y (((m : ℝ) + 1) * h)‖
            ≤ ‖Φ h ((Φ h)^[m] y₀) - Φ h (y (m * h))‖ +
                ‖Φ h (y (m * h)) - y (((m : ℝ) + 1) * h)‖ := hsplit ▸ norm_add_le _ _
        _ ≤ (1 + h * Λ) * ‖(Φ h)^[m] y₀ - y (m * h)‖ + C_loc * h ^ (p + 1) :=
          add_le_add (hstab _ _) (hloc m (Nat.lt_succ_self m))
        _ ≤ (1 + h * Λ) * ((1 + h * Λ) ^ m * ‖y₀ - y 0‖ +
              C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) +
              C_loc * h ^ (p + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl
        _ = (1 + h * Λ) ^ (m + 1) * ‖y₀ - y 0‖ +
              C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range (m + 1), (1 + h * Λ) ^ j := by
          rw [Finset.sum_range_succ']
          simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
          ring
  have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := calc
    (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
    _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hsum : h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ (n * h) := by
    rcases hΛ.eq_or_lt with hΛ0 | hΛ_pos
    · rw [← hΛ0]; simp [mul_comm]
    · rcases hh_nonneg.eq_or_lt with rfl | hh_pos
      · simp
      · have hhΛ_pos : 0 < h * Λ := mul_pos hh_pos hΛ_pos
        rw [geom_sum_eq (by linarith), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
        have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
            ((1 + h * Λ) ^ n - 1) / Λ := by
          have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
        rw [hident]
        exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le
  calc
    ‖(Φ h)^[n] y₀ - y (n * h)‖
        ≤ (1 + h * Λ) ^ n * ‖y₀ - y 0‖ +
            C_loc * h ^ p * (h * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) :=
          hgeom.trans_eq (by rw [pow_succ]; ring)
    _ ≤ Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (n * h) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (pow_nonneg hh_nonneg p)))

/-- Uniform horizon form of `rk_global_error_bound` when starting from exact initial data `y 0`
with strictly positive effective Lipschitz constant `Λ = T.weightNorm * L / (1 - θ) > 0` and
`n * h ≤ T_end`:
`‖(T.rkStep ...)^[n] (y 0) - y (n * h)‖ ≤ C_loc * ((exp (Λ * T_end) - 1) / Λ) * h ^ p`. -/
theorem rk_global_error_bound_of_eq_zero [CompleteSpace E] (T : ButcherTableau s)
    {f : E → E} {y : ℝ → E} {L θ h C_loc T_end : ℝ} {p n : ℕ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh_nonneg : 0 ≤ h)
    (hh : |h| * T.rowSumNorm * L ≤ θ) (hC : 0 ≤ C_loc)
    (hΛ_pos : 0 < T.weightNorm * L / (1 - θ)) (hnT : (n : ℝ) * h ≤ T_end)
    (hloc : ∀ m < n,
      ‖T.rkStep hf hL hθ hh (y (m * h)) - y (((m : ℝ) + 1) * h)‖ ≤ C_loc * h ^ (p + 1)) :
    let Λ : ℝ := T.weightNorm * L / (1 - θ)
    ‖(T.rkStep hf hL hθ hh)^[n] (y 0) - y (n * h)‖ ≤
      C_loc * ((Real.exp (Λ * T_end) - 1) / Λ) * h ^ p := by
  intro Λ
  have hbase := rk_global_error_bound T (y 0) hf hL hθ hh_nonneg hh hC hloc
  simp only [sub_self, norm_zero, mul_zero, zero_add] at hbase
  rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne'] at hbase
  have hexp : Real.exp (Λ * (n * h)) ≤ Real.exp (Λ * T_end) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT hΛ_pos.le)
  have hdiv : (Real.exp (Λ * (n * h)) - 1) / Λ ≤ (Real.exp (Λ * T_end) - 1) / Λ :=
    div_le_div_of_nonneg_right (by linarith) hΛ_pos.le
  calc
    ‖(T.rkStep hf hL hθ hh)^[n] (y 0) - y (n * h)‖
        ≤ C_loc * h ^ p * ((Real.exp (Λ * (n * h)) - 1) / Λ) := hbase
    _ ≤ C_loc * h ^ p * ((Real.exp (Λ * T_end) - 1) / Λ) :=
      mul_le_mul_of_nonneg_left hdiv (mul_nonneg hC (pow_nonneg hh_nonneg p))
    _ = C_loc * ((Real.exp (Λ * T_end) - 1) / Λ) * h ^ p := by ring

/-- **Unconditional Explicit Runge–Kutta Global Convergence Theorem**:
for any `s`-stage Butcher tableau `T` using forward substitution `T.explicitStep f h` (requiring no
completeness and no step-size contraction bound), `L`-Lipschitz `f : E → E` on a real normed space
`E`, step size `0 < h ≤ h₀`, and local truncation error bound `C_loc * h^(p + 1)`, the iterated
explicit RK trajectory obeys the exponential `gronwallEnvelope` global error bound with
`Λ = T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1)`. -/
theorem explicitRK_global_error_bound (T : ButcherTableau s)
    {f : E → E} {y : ℝ → E} {L h₀ h C_loc : ℝ} {p n : ℕ} (y₀ : E)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hh : h ∈ Set.Ioc 0 h₀) (hC : 0 ≤ C_loc)
    (hloc : ∀ m < n,
      ‖T.explicitStep f h (y (m * h)) - y (((m : ℝ) + 1) * h)‖ ≤ C_loc * h ^ (p + 1)) :
    let Λ : ℝ := T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1)
    ‖(T.explicitStep f h)^[n] y₀ - y (n * h)‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (n * h) := by
  intro Λ
  have hh_pos : 0 < h := hh.1
  have hh₀ : 0 ≤ h₀ := hh_pos.le.trans hh.2
  have hΛ : 0 ≤ Λ := by
    dsimp only [Λ]
    have hw := T.weightNorm_nonneg
    have hr := T.rowSumNorm_nonneg
    positivity
  have hlip := T.hasLipschitzIncrement_explicitStep hL hf h₀
  have hstab : ∀ u v : E, ‖T.explicitStep f h u - T.explicitStep f h v‖ ≤
      (1 + h * Λ) * ‖u - v‖ := fun u v ↦ hlip.norm_sub_le hh u v
  have hgeom : ‖(T.explicitStep f h)^[n] y₀ - y (n * h)‖ ≤
      (1 + h * Λ) ^ n * ‖y₀ - y 0‖ +
        C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm := ih fun k hk ↦ hloc k (Nat.lt_succ_of_lt hk)
      rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      have hsplit : T.explicitStep f h ((T.explicitStep f h)^[m] y₀) - y (((m : ℝ) + 1) * h) =
          (T.explicitStep f h ((T.explicitStep f h)^[m] y₀) - T.explicitStep f h (y (m * h))) +
            (T.explicitStep f h (y (m * h)) - y (((m : ℝ) + 1) * h)) := by abel
      calc
        ‖T.explicitStep f h ((T.explicitStep f h)^[m] y₀) - y (((m : ℝ) + 1) * h)‖
            ≤ ‖T.explicitStep f h ((T.explicitStep f h)^[m] y₀) - T.explicitStep f h (y (m * h))‖ +
                ‖T.explicitStep f h (y (m * h)) - y (((m : ℝ) + 1) * h)‖ :=
              hsplit ▸ norm_add_le _ _
        _ ≤ (1 + h * Λ) * ‖(T.explicitStep f h)^[m] y₀ - y (m * h)‖ + C_loc * h ^ (p + 1) :=
          add_le_add (hstab _ _) (hloc m (Nat.lt_succ_self m))
        _ ≤ (1 + h * Λ) * ((1 + h * Λ) ^ m * ‖y₀ - y 0‖ +
              C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) +
              C_loc * h ^ (p + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl
        _ = (1 + h * Λ) ^ (m + 1) * ‖y₀ - y 0‖ +
              C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range (m + 1), (1 + h * Λ) ^ j := by
          rw [Finset.sum_range_succ']
          simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
          ring
  have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := calc
    (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
    _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hsum : h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ (n * h) := by
    rcases hΛ.eq_or_lt with hΛ0 | hΛ_pos
    · rw [← hΛ0]; simp [mul_comm]
    · have hhΛ_pos : 0 < h * Λ := mul_pos hh_pos hΛ_pos
      rw [geom_sum_eq (by linarith), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le
  calc
    ‖(T.explicitStep f h)^[n] y₀ - y (n * h)‖
        ≤ (1 + h * Λ) ^ n * ‖y₀ - y 0‖ +
            C_loc * h ^ p * (h * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) :=
          hgeom.trans_eq (by rw [pow_succ]; ring)
    _ ≤ Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (n * h) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (pow_nonneg hh_pos.le p)))

/-- **End-to-End First-Order Global Convergence on `TauCeti.flowOfLipschitz`**:
any `s`-stage order-1 Butcher tableau `T` applied to a `K`-Lipschitz vector field `f` on a real
Banach space `E` converges globally at rate `O(h)` to `TauCeti.flowOfLipschitz f hf` along any
trajectory that is `C^2` on `[0, T_end]` with uniform first- and second-derivative bounds `M₁, M₂`
on `[0, T_end]`. -/
theorem rk_global_error_orderOne_flowOfLipschitz [CompleteSpace E] (T : ButcherTableau s)
    (h1 : T.IsOrderOne) {f : E → E} {K : NNReal} (hf : LipschitzWith K f)
    {θ h T_end M₁ M₂ : ℝ} {n : ℕ} (y₀ x₀ : E)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh_pos : 0 < h)
    (hh : |h| * T.rowSumNorm * (K : ℝ) ≤ θ) (hnT : (n : ℝ) * h ≤ T_end)
    (hflow_c2 : ContDiffOn ℝ 2 (fun t ↦ TauCeti.flowOfLipschitz f hf t x₀) (Set.Icc 0 T_end))
    (hM₁ : ∀ t ∈ Set.Icc 0 T_end, ‖f (TauCeti.flowOfLipschitz f hf t x₀)‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc 0 T_end,
      ‖iteratedDerivWithin 2 (fun u ↦ TauCeti.flowOfLipschitz f hf u x₀)
        (Set.Icc 0 T_end) t‖ ≤ M₂) :
    let hf' : ∀ u v : E, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ by
      simpa [dist_eq_norm] using hf.dist_le_mul u v
    let Λ : ℝ := T.weightNorm * (K : ℝ) / (1 - θ)
    let C_loc : ℝ := M₂ / 2 + T.weightNorm * T.rowSumNorm * (K : ℝ) * M₁ / (1 - θ)
    ‖(T.rkStep hf' K.coe_nonneg hθ hh)^[n] y₀ - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C_loc * h * gronwallEnvelope Λ (n * h) := by
  intro hf' Λ C_loc
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz f hf t x₀
  have hy0 : y 0 = x₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz f hf) x₀
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T_end :=
    ⟨le_rfl, (mul_nonneg (Nat.cast_nonneg n) hh_pos.le).trans hnT⟩
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0_mem)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0_mem)
  have hC : 0 ≤ C_loc := by
    dsimp only [C_loc]
    have hw := T.weightNorm_nonneg
    have hr := T.rowSumNorm_nonneg
    have hK := K.coe_nonneg
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
    positivity
  have hbound := rk_global_error_bound (y := y) (p := 1) (n := n) (C_loc := C_loc)
    T y₀ hf' K.coe_nonneg hθ hh_pos.le hh hC (fun m hm ↦ ?_)
  · simpa [y, hy0, pow_one] using hbound
  · let y_shift : ℝ → E := fun τ ↦ y (m * h + τ)
    have hsub : Set.MapsTo (fun τ : ℝ ↦ (m : ℝ) * h + τ) (Set.Icc 0 h) (Set.Icc 0 T_end) := by
      intro τ hτ
      have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hm
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) m, hτ.1],
        by nlinarith [mul_le_mul_of_nonneg_right hm1 hh_pos.le, hτ.2]⟩
    have hy_shift_c2 : ContDiffOn ℝ 2 y_shift (Set.Icc 0 h) :=
      hflow_c2.comp (contDiffOn_const.add contDiffOn_id) hsub
    have hy_shift_ode : HasDerivWithinAt y_shift (f (y_shift 0)) (Set.Icc 0 h) 0 := by
      have hd : HasDerivAt (fun τ ↦ TauCeti.flowOfLipschitz f hf ((m : ℝ) * h + τ) x₀)
          (f (TauCeti.flowOfLipschitz f hf ((m : ℝ) * h + 0) x₀)) 0 := by
        have hflow_d := TauCeti.hasDerivAt_flowOfLipschitz hf x₀ ((m : ℝ) * h + 0)
        simpa [Function.comp_def] using
          hflow_d.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_add ((m : ℝ) * h))
      exact hd.hasDerivWithinAt
    have hM₁_0 : ‖f (y_shift 0)‖ ≤ M₁ := by
      have hm0 : (m : ℝ) * h ∈ Set.Icc 0 T_end := by
        simpa using hsub ⟨le_rfl, hh_pos.le⟩
      simpa [y_shift, y] using hM₁ ((m : ℝ) * h) hm0
    have hM₂_shift : ∀ τ ∈ Set.Icc 0 h,
        ‖iteratedDerivWithin 2 y_shift (Set.Icc 0 h) τ‖ ≤ M₂ := fun τ hτ ↦ by
      have heq_d2 : iteratedDerivWithin 2 y_shift (Set.Icc 0 h) τ =
          iteratedDerivWithin 2 y (Set.Icc 0 T_end) ((m : ℝ) * h + τ) := by
        have hd1 : ∀ u ∈ Set.Icc 0 h,
            iteratedDerivWithin 1 y_shift (Set.Icc 0 h) u =
              iteratedDerivWithin 1 y (Set.Icc 0 T_end) ((m : ℝ) * h + u) := fun u hu ↦ by
          rw [iteratedDerivWithin_one, iteratedDerivWithin_one]
          have hd_y : HasDerivWithinAt y (derivWithin y (Set.Icc 0 T_end) ((m : ℝ) * h + u))
              (Set.Icc 0 T_end) ((m : ℝ) * h + u) :=
            (hflow_c2.differentiableOn (by norm_num) _ (hsub hu)).hasDerivWithinAt
          have hd_comp : HasDerivWithinAt y_shift
              (derivWithin y (Set.Icc 0 T_end) ((m : ℝ) * h + u)) (Set.Icc 0 h) u := by
            simpa [y_shift, Function.comp_def] using
              hd_y.scomp u ((hasDerivWithinAt_id u (Set.Icc 0 h)).const_add _) hsub
          exact hd_comp.derivWithin (uniqueDiffOn_Icc hh_pos u hu)
        nth_rw 1 [iteratedDerivWithin_succ]
        nth_rw 2 [iteratedDerivWithin_succ]
        have hcongr : derivWithin (iteratedDerivWithin 1 y_shift (Set.Icc 0 h)) (Set.Icc 0 h) τ =
            derivWithin (fun u ↦ iteratedDerivWithin 1 y (Set.Icc 0 T_end) ((m : ℝ) * h + u))
              (Set.Icc 0 h) τ := derivWithin_congr hd1 (hd1 τ hτ)
        rw [hcongr]
        have hT_pos : 0 < T_end := by
          have hm1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt hm)
          nlinarith
        have hd_y1 : HasDerivWithinAt (iteratedDerivWithin 1 y (Set.Icc 0 T_end))
            (derivWithin (iteratedDerivWithin 1 y (Set.Icc 0 T_end)) (Set.Icc 0 T_end)
              ((m : ℝ) * h + τ))
            (Set.Icc 0 T_end) ((m : ℝ) * h + τ) :=
          (hflow_c2.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hT_pos)
            _ (hsub hτ)).hasDerivWithinAt
        have hd_comp1 : HasDerivWithinAt
            (fun u ↦ iteratedDerivWithin 1 y (Set.Icc 0 T_end) ((m : ℝ) * h + u))
            (derivWithin (iteratedDerivWithin 1 y (Set.Icc 0 T_end)) (Set.Icc 0 T_end)
              ((m : ℝ) * h + τ))
            (Set.Icc 0 h) τ := by
          simpa [Function.comp_def] using
            hd_y1.scomp τ ((hasDerivWithinAt_id τ (Set.Icc 0 h)).const_add _) hsub
        exact hd_comp1.derivWithin (uniqueDiffOn_Icc hh_pos τ hτ)
      rw [heq_d2]
      exact hM₂ ((m : ℝ) * h + τ) (hsub hτ)
    have hloc_m := T.norm_rkStep_local_error_le_of_isOrderOne h1 hh_pos K.coe_nonneg hf' hθ hh
      hy_shift_c2 hy_shift_ode hM₁_0 hM₂_shift
    have harg1 : y_shift 0 = y ((m : ℝ) * h) := by simp [y_shift]
    have harg2 : y_shift h = y (((m : ℝ) + 1) * h) := by simp [y_shift]; congr 1; ring
    simpa [harg1, harg2, C_loc] using hloc_m

end GlobalConvergence

/-! ### Order-Hierarchy and Stage-Barrier Separation Witnesses -/

section Witnesses

/-- Combined non-vacuity and sharpness witness for the Butcher algebraic order hierarchy:
concrete tableaux achieve exact orders 1 (`forwardEulerTableau`), 2
(`NumericalAnalysis.explicitMidpointTableau` and `implicitTrapezoidTableau`), 3
(`ButcherTableau.kuttaRK3Tableau`), and 4 (`classicRK4Tableau` and
`ButcherTableau.kuttaThreeEighths`), while explicit node-consistent tableaux with `s = 1, 2, 3`
stages cannot reach orders 2, 3, and 4 respectively. -/
theorem exists_butcherOrder_hierarchy_witnesses :
    (forwardEulerTableau.IsExplicit ∧ forwardEulerTableau.IsOrderOne ∧
        ¬ forwardEulerTableau.IsOrderTwo) ∧
      (NumericalAnalysis.explicitMidpointTableau.IsExplicit ∧
        NumericalAnalysis.explicitMidpointTableau.IsOrderTwo ∧
        ¬ NumericalAnalysis.explicitMidpointTableau.IsOrderThree) ∧
      (¬ implicitTrapezoidTableau.IsExplicit ∧ implicitTrapezoidTableau.IsOrderTwo ∧
        ¬ implicitTrapezoidTableau.IsOrderThree) ∧
      (ButcherTableau.kuttaRK3Tableau.IsExplicit ∧
        ButcherTableau.kuttaRK3Tableau.IsOrderThree ∧
        ¬ ButcherTableau.kuttaRK3Tableau.IsOrderFour) ∧
      (classicRK4Tableau.IsExplicit ∧ classicRK4Tableau.IsOrderFour ∧
        ¬ classicRK4Tableau.IsOrder 5) ∧
      (ButcherTableau.kuttaThreeEighths.IsExplicit ∧
        ButcherTableau.kuttaThreeEighths.IsOrderFour ∧
        ¬ ButcherTableau.kuttaThreeEighths.IsOrder 5) ∧
      (∀ T : ButcherTableau 1, T.IsExplicit → T.IsNodeConsistent → ¬ T.IsOrderTwo) ∧
      (∀ T : ButcherTableau 2, T.IsExplicit → T.IsNodeConsistent → ¬ T.IsOrderThree) ∧
      (∀ T : ButcherTableau 3, T.IsExplicit → T.IsNodeConsistent → ¬ T.IsOrderFour) :=
  ⟨⟨forwardEulerTableau_isExplicit, forwardEulerTableau_isOrderOne,
      not_forwardEulerTableau_isOrderTwo⟩,
    ⟨NumericalAnalysis.explicitMidpointTableau_isExplicit,
      NumericalAnalysis.explicitMidpointTableau_isOrderTwo,
      not_explicitMidpointTableau_isOrderThree⟩,
    ⟨not_implicitTrapezoidTableau_isExplicit, implicitTrapezoidTableau_isOrderTwo,
      not_implicitTrapezoidTableau_isOrderThree⟩,
    ⟨ButcherTableau.kuttaRK3Tableau_isExplicit, ButcherTableau.kuttaRK3Tableau_isOrderThree,
      not_kuttaRK3Tableau_isOrderFour⟩,
    ⟨classicRK4Tableau_isExplicit, classicRK4Tableau_isOrderFour,
      not_classicRK4Tableau_isOrder_five⟩,
    ⟨ButcherTableau.kuttaThreeEighths_isExplicit, ButcherTableau.kuttaThreeEighths_isOrderFour,
      not_kuttaThreeEighths_isOrder_five⟩,
    ButcherTableau.not_isOrderTwo_of_isExplicit_one,
    fun _ ↦ ButcherTableau.not_isOrderThree_of_two_stage,
    ButcherTableau.not_isOrderFour_of_isExplicit_three⟩

end Witnesses

end NumericalAnalysis.RungeKutta
