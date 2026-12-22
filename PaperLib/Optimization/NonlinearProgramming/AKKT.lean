module

public import PaperLib.Optimization.NonlinearProgramming.MFCQ

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.Relations

/-!
# Approximate KKT Conditions, AKKT-Regularity, and RCPLD

Sequential optimality conditions, unqualified first-order necessity, AKKT-regularity (cone
continuity property), and Relaxed Constant Positive Linear Dependence (RCPLD) for smooth
nonlinear programs $\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$:

1. **Approximate KKT (`IsAKKTPoint`)**: definition, `_def`/`_iff` API, `IsKKTPoint.isAKKTPoint`,
   gradient equivalence (`isAKKTPoint_iff_gradient`), and zeroing inactive multipliers
   (`IsAKKTPoint.exists_zero_inactive`).
2. **Unqualified AKKT necessity (`isAKKTPoint_of_isLocalMinOn`)**: every $C^1$ local minimizer
   on a finite-dimensional real inner product space is an AKKT point via a localized external
   quadratic penalty.
3. **AKKT-regularity (`akktCone`, `HasAKKTRegularity`)**: cone continuity property, AKKT-to-KKT
   recovery (`exists_isKKTPoint_of_isAKKTPoint_hasAKKTRegularity`), and minimal constraint
   qualification characterization over all $C^1$ objectives (`hasAKKTRegularity_iff_forall_obj`).
4. **Positive linear dependence, MFCQ equivalence, and RCPLD**:
   `Optimization.IsPosLinearDependent`, `hasMFCQ_iff_not_isPosLinearDependent`, `HasRCPLD`,
   `HasMFCQ.hasRCPLD`, and `HasRCPLD.hasAKKTRegularity`.
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: duplicate equalities satisfying RCPLD and
   AKKT-regularity while failing MFCQ (`exists_hasRCPLD_not_hasMFCQ_fin2`), and a tangential
   equality minimizer satisfying AKKT while failing KKT and AKKT-regularity
   (`exists_isAKKTPoint_not_isKKTPoint_fin2`).

## Main declarations

- `Optimization.NonlinearProgram.IsAKKTPoint`, `isAKKTPoint_def`, `isAKKTPoint_iff`,
  `IsKKTPoint.isAKKTPoint`, `isAKKTPoint_iff_gradient`, `IsAKKTPoint.exists_zero_inactive`.
- `Optimization.NonlinearProgram.isAKKTPoint_of_isLocalMinOn`.
- `Optimization.NonlinearProgram.akktCone`, `akktCone_def`, `mem_akktCone_iff`,
  `HasAKKTRegularity`, `hasAKKTRegularity_def`, `hasAKKTRegularity_iff`,
  `exists_isKKTPoint_of_isAKKTPoint_hasAKKTRegularity`, `hasAKKTRegularity_iff_forall_obj`.
- `Optimization.IsPosLinearDependent`, `isPosLinearDependent_def`, `isPosLinearDependent_iff`,
  `Optimization.NonlinearProgram.hasMFCQ_iff_not_isPosLinearDependent`,
  `Optimization.NonlinearProgram.HasRCPLD`, `hasRCPLD_def`, `hasRCPLD_iff`,
  `HasRCPLD.hasAKKTRegularity`, `HasMFCQ.hasRCPLD`.
- `Optimization.exists_hasRCPLD_not_hasMFCQ_fin2`,
  `Optimization.exists_isAKKTPoint_not_isKKTPoint_fin2`.

## References

* Christian Kanzow, Felix Weiß, *An Exact Penalty Approach for General $ \ell_0 $-Sparse
  Optimization Problems*, arXiv:2312.15706 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization

namespace NonlinearProgram

/-! ### 1. Approximate KKT (AKKT) Sequential Optimality Condition -/

section AKKTDefs
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Approximate Karush–Kuhn–Tucker (AKKT) sequential optimality condition at `x`: `x` is
feasible and there exist sequences `xSeq → x`, `μSeq`, and `lamSeq ≥ 0` such that the dual
stationarity residual tends to `0` in `StrongDual ℝ E` and `min (P.ineqCon j (xSeq k)) (lamSeq k j)
→ 0` for each inequality index `j`. -/
def IsAKKTPoint (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  P.IsFeasible x ∧
    ∃ (xSeq : ℕ → E) (μSeq : ℕ → ιEq → ℝ) (lamSeq : ℕ → ιIneq → ℝ),
      Tendsto xSeq atTop (𝓝 x) ∧ (∀ k j, 0 ≤ lamSeq k j) ∧
      Tendsto (fun k ↦ fderiv ℝ P.obj (xSeq k) -
          (∑ i, μSeq k i • fderiv ℝ (P.eqCon i) (xSeq k)) -
          (∑ j, lamSeq k j • fderiv ℝ (P.ineqCon j) (xSeq k))) atTop (𝓝 0) ∧
      (∀ j, Tendsto (fun k ↦ min (P.ineqCon j (xSeq k)) (lamSeq k j)) atTop (𝓝 0))

/-- Definitional unfolding of `NonlinearProgram.IsAKKTPoint`. -/
theorem isAKKTPoint_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.IsAKKTPoint x = (P.IsFeasible x ∧
      ∃ (xSeq : ℕ → E) (μSeq : ℕ → ιEq → ℝ) (lamSeq : ℕ → ιIneq → ℝ),
        Tendsto xSeq atTop (𝓝 x) ∧ (∀ k j, 0 ≤ lamSeq k j) ∧
        Tendsto (fun k ↦ fderiv ℝ P.obj (xSeq k) -
          (∑ i, μSeq k i • fderiv ℝ (P.eqCon i) (xSeq k)) -
          (∑ j, lamSeq k j • fderiv ℝ (P.ineqCon j) (xSeq k))) atTop (𝓝 0) ∧
        (∀ j, Tendsto (fun k ↦ min (P.ineqCon j (xSeq k)) (lamSeq k j)) atTop (𝓝 0))) := rfl

@[simp, grind =] theorem isAKKTPoint_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.IsAKKTPoint x ↔ P.IsFeasible x ∧
      ∃ (xSeq : ℕ → E) (μSeq : ℕ → ιEq → ℝ) (lamSeq : ℕ → ιIneq → ℝ),
        Tendsto xSeq atTop (𝓝 x) ∧ (∀ k j, 0 ≤ lamSeq k j) ∧
        Tendsto (fun k ↦ fderiv ℝ P.obj (xSeq k) -
          (∑ i, μSeq k i • fderiv ℝ (P.eqCon i) (xSeq k)) -
          (∑ j, lamSeq k j • fderiv ℝ (P.ineqCon j) (xSeq k))) atTop (𝓝 0) ∧
        (∀ j, Tendsto (fun k ↦ min (P.ineqCon j (xSeq k)) (lamSeq k j)) atTop (𝓝 0)) := Iff.rfl

/-- Every KKT point is an AKKT point via constant primal-dual sequences. -/
theorem IsKKTPoint.isAKKTPoint {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (h : P.IsKKTPoint x μ lam) : P.IsAKKTPoint x := by
  refine ⟨h.1, fun _ ↦ x, fun _ ↦ μ, fun _ ↦ lam, tendsto_const_nhds, fun _ j ↦ h.2.1 j,
    by simp [h.stationarity], fun j ↦ ?_⟩
  have hmin : min (P.ineqCon j x) (lam j) = 0 := by
    rcases mul_eq_zero.1 (h.compl_slackness j) with hlam | hin
    · rw [hlam]; exact min_eq_right (h.1.2 j)
    · rw [hin]; exact min_eq_left (h.2.1 j)
  simp [hmin]

/-- Under continuity of all inequality constraints and their Fréchet derivatives at `x`, an AKKT
point admits witness sequences `(xSeq, μSeq, lamSeq)` with `lamSeq k j = 0` for all inactive
indices `j ∉ P.activeSet x`. -/
theorem IsAKKTPoint.exists_zero_inactive {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (h : P.IsAKKTPoint x) (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x) :
    ∃ (xSeq : ℕ → E) (μSeq : ℕ → ιEq → ℝ) (lamSeq : ℕ → ιIneq → ℝ),
      Tendsto xSeq atTop (𝓝 x) ∧ (∀ k j, 0 ≤ lamSeq k j) ∧
      (∀ k j, j ∉ P.activeSet x → lamSeq k j = 0) ∧
      Tendsto (fun k ↦ fderiv ℝ P.obj (xSeq k) -
          (∑ i, μSeq k i • fderiv ℝ (P.eqCon i) (xSeq k)) -
          (∑ j, lamSeq k j • fderiv ℝ (P.ineqCon j) (xSeq k))) atTop (𝓝 0) ∧
      (∀ j, Tendsto (fun k ↦ min (P.ineqCon j (xSeq k)) (lamSeq k j)) atTop (𝓝 0)) := by
  classical
  obtain ⟨hx, xSeq, μSeq, lamSeq, hx_tend, hlam_nn, hstat, hcomp⟩ := h
  let lam' : ℕ → ιIneq → ℝ := fun k j ↦ if j ∈ P.activeSet x then lamSeq k j else 0
  have hlam_inact : ∀ j, j ∉ P.activeSet x → Tendsto (fun k ↦ lamSeq k j) atTop (𝓝 0) := by
    intro j hj
    have hpos : 0 < P.ineqCon j x := hx.ineqCon_pos_of_not_mem_activeSet hj
    have hg_ev := ((hIneqCont j).tendsto.comp hx_tend).eventually (Ioi_mem_nhds (half_lt_self hpos))
    have hm_ev := (hcomp j).eventually (Iio_mem_nhds (half_pos hpos))
    refine (hcomp j).congr' ((hg_ev.and hm_ev).mono fun k ⟨hgk, hmk⟩ ↦ ?_)
    dsimp only [Function.comp_apply] at hgk
    rcases min_choice (P.ineqCon j (xSeq k)) (lamSeq k j) with hm | hm
    · exfalso; linarith
    · exact hm
  have hdiff_tend : Tendsto (fun k ↦ ∑ j : ιIneq,
      (lamSeq k j - lam' k j) • fderiv ℝ (P.ineqCon j) (xSeq k)) atTop (𝓝 0) := by
    rw [show (0 : StrongDual ℝ E) = ∑ _j : ιIneq, (0 : StrongDual ℝ E) from by simp]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    by_cases hj : j ∈ P.activeSet x
    · rw [show (fun k ↦ (lamSeq k j - lam' k j) • fderiv ℝ (P.ineqCon j) (xSeq k)) = fun _ ↦ 0
        from funext fun k ↦ by simp only [lam', hj, ↓reduceIte, sub_self, zero_smul]]
      exact tendsto_const_nhds
    · have hlam0 : Tendsto (fun k ↦ lamSeq k j - lam' k j) atTop (𝓝 0) := by
        simpa only [lam', hj, ↓reduceIte, sub_zero] using hlam_inact j hj
      simpa using hlam0.smul ((hIneqDeriv j).tendsto.comp hx_tend)
  have hstat' : Tendsto (fun k ↦ fderiv ℝ P.obj (xSeq k) -
      (∑ i, μSeq k i • fderiv ℝ (P.eqCon i) (xSeq k)) -
      (∑ j, lam' k j • fderiv ℝ (P.ineqCon j) (xSeq k))) atTop (𝓝 0) := by
    have hcomb := hstat.add hdiff_tend; rw [zero_add] at hcomb
    exact hcomb.congr fun k ↦ by simp only [sub_smul, Finset.sum_sub_distrib]; abel
  refine ⟨xSeq, μSeq, lam', hx_tend, fun k j ↦ by
      dsimp only [lam']; split_ifs <;> [exact hlam_nn k j; exact le_rfl],
    fun k j hj ↦ by simp only [lam', hj, ↓reduceIte], hstat', fun j ↦ ?_⟩
  by_cases hj : j ∈ P.activeSet x
  · exact (hcomp j).congr fun k ↦ by simp only [lam', hj, ↓reduceIte]
  · have hg_ev := (((hIneqCont j).tendsto.comp hx_tend).eventually
      (Ioi_mem_nhds (hx.ineqCon_pos_of_not_mem_activeSet hj))).mono fun _ h ↦ h.le
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hg_ev.mono fun k hgk ↦ by
      dsimp only [Function.comp_apply] at hgk
      simp only [lam', hj, ↓reduceIte]; exact (min_eq_right hgk).symm)

end AKKTDefs

section AKKTGradient
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Equivalent Riesz-gradient characterization of `IsAKKTPoint` on a complete real inner product
space. -/
theorem isAKKTPoint_iff_gradient (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.IsAKKTPoint x ↔ P.IsFeasible x ∧
      ∃ (xSeq : ℕ → E) (μSeq : ℕ → ιEq → ℝ) (lamSeq : ℕ → ιIneq → ℝ),
        Tendsto xSeq atTop (𝓝 x) ∧ (∀ k j, 0 ≤ lamSeq k j) ∧
        Tendsto (fun k ↦ ∇ P.obj (xSeq k) - (∑ i, μSeq k i • ∇ (P.eqCon i) (xSeq k)) -
            (∑ j, lamSeq k j • ∇ (P.ineqCon j) (xSeq k))) atTop (𝓝 0) ∧
        (∀ j, Tendsto (fun k ↦ min (P.ineqCon j (xSeq k)) (lamSeq k j)) atTop (𝓝 0)) := by
  let e := InnerProductSpace.toDual ℝ E
  rw [isAKKTPoint_iff]
  refine and_congr_right fun _ ↦ exists_congr fun xSeq ↦ exists_congr fun μSeq ↦
    exists_congr fun lamSeq ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ ?_
  have heq : ∀ k, e (∇ P.obj (xSeq k) - (∑ i, μSeq k i • ∇ (P.eqCon i) (xSeq k)) -
      (∑ j, lamSeq k j • ∇ (P.ineqCon j) (xSeq k))) =
      fderiv ℝ P.obj (xSeq k) - (∑ i, μSeq k i • fderiv ℝ (P.eqCon i) (xSeq k)) -
        (∑ j, lamSeq k j • fderiv ℝ (P.ineqCon j) (xSeq k)) := fun k ↦ by
    simp [e, map_sub, map_sum, map_smul]
  constructor
  · intro h
    have hsymm : Tendsto (fun k ↦ e.symm (fderiv ℝ P.obj (xSeq k) -
        (∑ i, μSeq k i • fderiv ℝ (P.eqCon i) (xSeq k)) -
        (∑ j, lamSeq k j • fderiv ℝ (P.ineqCon j) (xSeq k)))) atTop (𝓝 (e.symm 0)) :=
      e.symm.continuous.continuousAt.tendsto.comp h
    simpa [← heq] using hsymm
  · intro h
    have hf : Tendsto (fun k ↦ e (∇ P.obj (xSeq k) - (∑ i, μSeq k i • ∇ (P.eqCon i) (xSeq k)) -
        (∑ j, lamSeq k j • ∇ (P.ineqCon j) (xSeq k)))) atTop (𝓝 (e 0)) :=
      e.continuous.continuousAt.tendsto.comp h
    simpa [heq] using hf

end AKKTGradient

/-! ### 2. Unqualified AKKT Necessity via External Quadratic Penalty -/

section Necessity

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs; simp [max_eq_left (le_of_lt hs)]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with s hs
    have hs_lt : |s| < c := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    have hsq : (max 0 s) ^ 2 ≤ |s| ^ 2 := sq_le_sq'
      (by linarith [le_max_left (0 : ℝ) s, abs_nonneg s]) (max_le (abs_nonneg s) (le_abs_self s))
    have hcs : |s| * |s| ≤ c * |s| := mul_le_mul_of_nonneg_right hs_lt.le (abs_nonneg s)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max 0 s))] using
      hsq.trans (by simpa [sq] using hcs)
  · rw [max_eq_right ht.le]
    refine (((hasDerivAt_id t).pow 2).congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_right (le_of_lt hs)]

private lemma hasFDerivAt_penalty {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x y : E} (k : ℕ)
    (hf : DifferentiableAt ℝ P.obj y) (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) y)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) y) :
    HasFDerivAt (fun z ↦ P.obj z + (1 / 2 : ℝ) * ‖z - x‖ ^ 2 + (((k : ℝ) + 1) / 2) *
        ((∑ i, (P.eqCon i z) ^ 2) + ∑ j, (max 0 (-P.ineqCon j z)) ^ 2))
      (fderiv ℝ P.obj y + innerSL ℝ (y - x) +
        (∑ i, (((k : ℝ) + 1) * P.eqCon i y) • fderiv ℝ (P.eqCon i) y) -
        (∑ j, (((k : ℝ) + 1) * max 0 (-P.ineqCon j y)) • fderiv ℝ (P.ineqCon j) y)) y := by
  have hnorm : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖z - x‖ ^ 2) (innerSL ℝ (y - x)) y :=
    ((((hasFDerivAt_id y).sub_const x).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp)
  have heq_sum : HasFDerivAt (fun z ↦ ∑ i : ιEq, (P.eqCon i z) ^ 2)
      (∑ i : ιEq, (2 * P.eqCon i y) • fderiv ℝ (P.eqCon i) y) y := HasFDerivAt.fun_sum fun i _ ↦
    ((hEq i).hasFDerivAt.pow 2).congr_fderiv (by ext v; simp [pow_one])
  have hineq_sum : HasFDerivAt (fun z ↦ ∑ j : ιIneq, (max 0 (-P.ineqCon j z)) ^ 2)
      (∑ j : ιIneq, (-(2 * max 0 (-P.ineqCon j y))) • fderiv ℝ (P.ineqCon j) y) y :=
    HasFDerivAt.fun_sum fun j _ ↦ by
      have hcomp := (hasDerivAt_max_zero_sq (-P.ineqCon j y)).comp_hasFDerivAt y
        (hIneq j).hasFDerivAt.neg
      exact hcomp.congr_fderiv (by ext v; simp)
  have hpen := (heq_sum.fun_add hineq_sum).const_mul (((k : ℝ) + 1) / 2)
  refine ((hf.hasFDerivAt.fun_add hnorm).fun_add hpen).congr_fderiv ?_
  have hA : ∑ i : ιEq, (((k : ℝ) + 1) / 2) • (2 * P.eqCon i y) • fderiv ℝ (P.eqCon i) y =
      ∑ i : ιEq, (((k : ℝ) + 1) * P.eqCon i y) • fderiv ℝ (P.eqCon i) y :=
    Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; ring
  have hB : ∑ j : ιIneq,
      (((k : ℝ) + 1) / 2) • (-(2 * max 0 (-P.ineqCon j y))) • fderiv ℝ (P.ineqCon j) y =
      -(∑ j : ιIneq, (((k : ℝ) + 1) * max 0 (-P.ineqCon j y)) • fderiv ℝ (P.ineqCon j) y) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← neg_smul]; congr 1; ring
  rw [smul_add, Finset.smul_sum, Finset.smul_sum, hA, hB]; abel

private lemma min_ineq_penalty_abs_le (a c : ℝ) (hc : 0 ≤ c) :
    |min a (c * max 0 (-a))| ≤ max 0 (-a) := by
  by_cases ha : 0 ≤ a
  · simp [max_eq_left (neg_nonpos.2 ha), min_eq_right ha]
  · have hneg : a < 0 := lt_of_not_ge ha
    rw [min_eq_left (hneg.le.trans (mul_nonneg hc (le_max_left 0 (-a)))), abs_of_neg hneg,
      max_eq_right (neg_pos.2 hneg).le]

private lemma penalty_min_seq_tendsto {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {r : ℝ}
    (hcd_ball : ∀ y ∈ Metric.closedBall x r, (y ∈ P.feasibleSet → P.obj x ≤ P.obj y) ∧
      ContDiffAt ℝ 1 P.obj y ∧ (∀ i, ContDiffAt ℝ 1 (P.eqCon i) y) ∧
      (∀ j, ContDiffAt ℝ 1 (P.ineqCon j) y))
    {xSeq : ℕ → E} (hxSeq_ball : ∀ k, xSeq k ∈ Metric.closedBall x r)
    (hquad_le : ∀ k, P.obj (xSeq k) + (1 / 2 : ℝ) * ‖xSeq k - x‖ ^ 2 ≤ P.obj x)
    (hpen_tend : Tendsto (fun k ↦ (∑ i, (P.eqCon i (xSeq k)) ^ 2) +
      ∑ j, (max 0 (-P.ineqCon j (xSeq k))) ^ 2) atTop (𝓝 0)) :
    Tendsto xSeq atTop (𝓝 x) := by
  let pen : E → ℝ := fun y ↦ (∑ i, (P.eqCon i y) ^ 2) + ∑ j, (max 0 (-P.ineqCon j y)) ^ 2
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_dist⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.2 fun N ↦ hfreq N)
  obtain ⟨xbar, hxbar_ball, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closedBall x r).tendsto_subseq fun n ↦ hxSeq_ball (φ n)
  have hpen_bar_cont : ContinuousAt pen xbar := ContinuousAt.add
    (tendsto_finsetSum _ fun i _ ↦ ((hcd_ball xbar hxbar_ball).2.2.1 i).continuousAt.pow 2)
    (tendsto_finsetSum _ fun j _ ↦
      (continuousAt_const.max (((hcd_ball xbar hxbar_ball).2.2.2 j).continuousAt.neg)).pow 2)
  have hpen_bar : pen xbar = 0 := tendsto_nhds_unique
    (hpen_bar_cont.tendsto.comp hψ_tend) (hpen_tend.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
  have hbar_feas : P.IsFeasible xbar := by
    have h1 : 0 ≤ ∑ i : ιEq, (P.eqCon i xbar) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ j : ιIneq, (max 0 (-P.ineqCon j xbar)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have heq0 : ∑ i : ιEq, (P.eqCon i xbar) ^ 2 = 0 := by
      have hs := hpen_bar; dsimp only [pen] at hs; linarith
    have hineq0 : ∑ j : ιIneq, (max 0 (-P.ineqCon j xbar)) ^ 2 = 0 := by
      have hs := hpen_bar; dsimp only [pen] at hs; linarith
    refine (P.isFeasible_iff xbar).2 ⟨fun i ↦ sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 heq0 i (Finset.mem_univ i)),
      fun j ↦ ?_⟩
    have hmax0 : max 0 (-P.ineqCon j xbar) = 0 := sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hineq0 j (Finset.mem_univ j))
    linarith [le_max_right (0 : ℝ) (-P.ineqCon j xbar)]
  have hobj_bar_ge : P.obj x ≤ P.obj xbar := (hcd_ball xbar hxbar_ball).1 hbar_feas
  have hquad_tend : Tendsto (fun n ↦ P.obj (xSeq (φ (ψ n))) +
      (1 / 2 : ℝ) * ‖xSeq (φ (ψ n)) - x‖ ^ 2) atTop
      (𝓝 (P.obj xbar + (1 / 2 : ℝ) * ‖xbar - x‖ ^ 2)) :=
    ((hcd_ball xbar hxbar_ball).2.1.continuousAt.tendsto.comp hψ_tend).add
      (tendsto_const_nhds.mul (((hψ_tend.sub tendsto_const_nhds).norm).pow 2))
  have hbar_quad : P.obj xbar + (1 / 2 : ℝ) * ‖xbar - x‖ ^ 2 ≤ P.obj x :=
    le_of_tendsto hquad_tend (Eventually.of_forall fun n ↦ hquad_le (φ (ψ n)))
  have hbar_eq : xbar = x := by
    have hsq0 : ‖xbar - x‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
  have hdist_ge : ε ≤ dist xbar x :=
    ge_of_tendsto (hψ_tend.dist tendsto_const_nhds) (Eventually.of_forall fun n ↦ hφ_dist (ψ n))
  rw [hbar_eq, dist_self] at hdist_ge; linarith

/-- **Unqualified AKKT necessity**: on a finite-dimensional real inner product space `E`, every
$C^1$ local minimizer `x` on `P.feasibleSet` is an AKKT point of `P`, without any constraint
qualification. -/
theorem isAKKTPoint_of_isLocalMinOn {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hf : ContDiffAt ℝ 1 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) :
    P.IsAKKTPoint x := by
  classical
  have hmin' : ∀ᶠ y in 𝓝 x, y ∈ P.feasibleSet → P.obj x ≤ P.obj y := by
    simpa [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] using hmin
  have hall_ev := hmin'.and ((hf.eventually (by norm_num)).and
    ((Filter.eventually_all.2 fun i ↦ (hEq i).eventually (by norm_num)).and
      (Filter.eventually_all.2 fun j ↦ (hIneq j).eventually (by norm_num))))
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.eventually_nhds_iff.1 hall_ev
  let r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
  have hcd_ball : ∀ y ∈ Metric.closedBall x r, (y ∈ P.feasibleSet → P.obj x ≤ P.obj y) ∧
      ContDiffAt ℝ 1 P.obj y ∧ (∀ i, ContDiffAt ℝ 1 (P.eqCon i) y) ∧
      (∀ j, ContDiffAt ℝ 1 (P.ineqCon j) y) := fun y hy ↦
    hr₀_ball (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (half_lt_self hr₀)))
  let pen : E → ℝ := fun y ↦ (∑ i, (P.eqCon i y) ^ 2) + ∑ j, (max 0 (-P.ineqCon j y)) ^ 2
  let Φ : ℕ → E → ℝ := fun k y ↦ P.obj y + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 + (((k : ℝ) + 1) / 2) * pen y
  have hpen_nn : ∀ y, 0 ≤ pen y := fun y ↦ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpen_x : pen x = 0 := by
    have h1 : ∑ i : ιEq, (P.eqCon i x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [((P.isFeasible_iff x).1 hx).1 i]; norm_num
    have h2 : ∑ j : ιIneq, (max 0 (-P.ineqCon j x)) ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [max_eq_left (neg_nonpos.2 (((P.isFeasible_iff x).1 hx).2 j))]; norm_num
    simp [pen, h1, h2]
  have hobj_cont : ContinuousOn P.obj (Metric.closedBall x r) := fun y hy ↦
    (hcd_ball y hy).2.1.continuousAt.continuousWithinAt
  have hpen_cont : ContinuousOn pen (Metric.closedBall x r) := fun y hy ↦
    (ContinuousAt.add (tendsto_finsetSum _ fun i _ ↦ ((hcd_ball y hy).2.2.1 i).continuousAt.pow 2)
      (tendsto_finsetSum _ fun j _ ↦ (continuousAt_const.max
        (((hcd_ball y hy).2.2.2 j).continuousAt.neg)).pow 2)).continuousWithinAt
  have hΦ_cont : ∀ k, ContinuousOn (Φ k) (Metric.closedBall x r) := fun k ↦
    (hobj_cont.add (continuousOn_const.mul
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)).add
      (continuousOn_const.mul hpen_cont)
  have hne : (Metric.closedBall x r).Nonempty := ⟨x, Metric.mem_closedBall_self hr.le⟩
  choose xSeq hxSeq_ball hxSeq_min using
    fun k ↦ (isCompact_closedBall x r).exists_isMinOn hne (hΦ_cont k)
  obtain ⟨xM, _, hxM_min⟩ := (isCompact_closedBall x r).exists_isMinOn hne hobj_cont
  have hΦ_le : ∀ k, Φ k (xSeq k) ≤ P.obj x := fun k ↦ by
    simpa [Φ, hpen_x] using hxSeq_min k (Metric.mem_closedBall_self hr.le)
  have hpen_tend : Tendsto (fun k ↦ pen (xSeq k)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ 2 * (P.obj x - P.obj xM) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ hpen_nn (xSeq k)) (fun k ↦ ?_)
    have hM : P.obj xM ≤ P.obj (xSeq k) := hxM_min (hxSeq_ball k)
    have h2 := hΦ_le k; have hsq : 0 ≤ (1 / 2 : ℝ) * ‖xSeq k - x‖ ^ 2 := by positivity
    dsimp only [Φ] at h2; rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith
  have hx_tend : Tendsto xSeq atTop (𝓝 x) := penalty_min_seq_tendsto P hcd_ball hxSeq_ball
    (fun k ↦ by
      have h2 := hΦ_le k
      have hp : 0 ≤ (((k : ℝ) + 1) / 2) * pen (xSeq k) := mul_nonneg (by positivity) (hpen_nn _)
      dsimp only [Φ] at h2; linarith) hpen_tend
  let μSeq : ℕ → ιEq → ℝ := fun k i ↦ -(((k : ℝ) + 1) * P.eqCon i (xSeq k))
  let lamSeq : ℕ → ιIneq → ℝ := fun k j ↦ ((k : ℝ) + 1) * max 0 (-P.ineqCon j (xSeq k))
  have hstat_ev : ∀ᶠ k in atTop, fderiv ℝ P.obj (xSeq k) -
      (∑ i, μSeq k i • fderiv ℝ (P.eqCon i) (xSeq k)) -
      (∑ j, lamSeq k j • fderiv ℝ (P.ineqCon j) (xSeq k)) = -innerSL ℝ (xSeq k - x) := by
    filter_upwards [hx_tend.eventually (Metric.ball_mem_nhds x hr)] with k hk_ball
    have hk_cball : xSeq k ∈ Metric.closedBall x r := Metric.ball_subset_closedBall hk_ball
    have hloc : IsLocalMin (Φ k) (xSeq k) := by
      change ∀ᶠ y in 𝓝 (xSeq k), Φ k (xSeq k) ≤ Φ k y
      filter_upwards [Metric.isOpen_ball.mem_nhds hk_ball] with y hy
      exact hxSeq_min k (Metric.ball_subset_closedBall hy)
    have hfd_val := (hasFDerivAt_penalty P (x := x) k
      ((hcd_ball _ hk_cball).2.1.differentiableAt one_ne_zero)
      (fun i ↦ ((hcd_ball _ hk_cball).2.2.1 i).differentiableAt one_ne_zero)
      (fun j ↦ ((hcd_ball _ hk_cball).2.2.2 j).differentiableAt one_ne_zero)).fderiv
    change fderiv ℝ (Φ k) (xSeq k) = _ at hfd_val
    rw [IsLocalMin.fderiv_eq_zero hloc] at hfd_val; ext v
    have hv := congr_arg (fun L : StrongDual ℝ E ↦ L v) hfd_val
    simp only [zero_apply, add_apply, sub_apply, FunLike.coe_smul, FunLike.coe_sum,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, neg_apply] at hv ⊢
    simp only [μSeq, lamSeq, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]; linarith
  have hinner_tend : Tendsto (fun k ↦ -innerSL ℝ (xSeq k - x)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ xSeq k - x) atTop (𝓝 0) := by
      simpa using hx_tend.sub (tendsto_const_nhds (x := x))
    have hneg : Tendsto (fun k ↦ -innerSL ℝ (xSeq k - x)) atTop (𝓝 (-innerSL ℝ 0)) :=
      ((innerSL ℝ (E := E)).continuous.neg.continuousAt.tendsto.comp hsub)
    simpa only [map_zero, neg_zero] using hneg
  refine (P.isAKKTPoint_iff x).2 ⟨hx, xSeq, μSeq, lamSeq, hx_tend,
    fun k j ↦ mul_nonneg (by positivity) (le_max_left 0 _),
    hinner_tend.congr' (EventuallyEq.symm hstat_ev), fun j ↦ ?_⟩
  have hmax_sq_tend : Tendsto (fun k ↦ (max 0 (-P.ineqCon j (xSeq k))) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpen_tend (fun _ ↦ sq_nonneg _)
      (fun k ↦ by
        have h1 := Finset.single_le_sum (f := fun m : ιIneq ↦ (max 0 (-P.ineqCon m (xSeq k))) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ i : ιEq, (P.eqCon i (xSeq k)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        dsimp only [pen]; linarith)
  have hmax_tend : Tendsto (fun k ↦ max 0 (-P.ineqCon j (xSeq k))) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (le_max_left 0 _)] using hmax_sq_tend.sqrt
  exact (tendsto_zero_iff_abs_tendsto_zero _).2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax_tend
      (fun _ ↦ abs_nonneg _) (fun k ↦ min_ineq_penalty_abs_le _ _ (by positivity)))

end Necessity

/-! ### 3. AKKT-Regularity (Cone Continuity Property) -/

section AKKTRegularity
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- The AKKT cone relative to `x` evaluated at `y`: dual vectors expressible as linear
combinations of equality constraint derivatives at `y` plus nonnegative combinations of active
inequality derivatives (with respect to `P.activeSet x`) evaluated at `y`. -/
def akktCone (P : NonlinearProgram E ιEq ιIneq) (x y : E) : Set (StrongDual ℝ E) :=
  {w | ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧
    (∀ j, j ∉ P.activeSet x → lam j = 0) ∧
    w = (∑ i, μ i • fderiv ℝ (P.eqCon i) y) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) y)}

/-- Definitional unfolding of `NonlinearProgram.akktCone`. -/
theorem akktCone_def (P : NonlinearProgram E ιEq ιIneq) (x y : E) :
    P.akktCone x y = {w | ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧
      (∀ j, j ∉ P.activeSet x → lam j = 0) ∧
      w = (∑ i, μ i • fderiv ℝ (P.eqCon i) y) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) y)} := rfl

@[simp, grind =] theorem mem_akktCone_iff (P : NonlinearProgram E ιEq ιIneq) {x y : E}
    {w : StrongDual ℝ E} :
    w ∈ P.akktCone x y ↔ ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), (∀ j, 0 ≤ lam j) ∧
      (∀ j, j ∉ P.activeSet x → lam j = 0) ∧
      w = (∑ i, μ i • fderiv ℝ (P.eqCon i) y) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) y) :=
  Iff.rfl

/-- AKKT-regularity (cone continuity property) at `x`: the set-valued map
`y ↦ P.akktCone x y` is outer semicontinuous at `x` along convergent sequences. -/
def HasAKKTRegularity (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  ∀ (ySeq : ℕ → E) (wSeq : ℕ → StrongDual ℝ E) (w : StrongDual ℝ E),
    Tendsto ySeq atTop (𝓝 x) → (∀ k, wSeq k ∈ P.akktCone x (ySeq k)) →
    Tendsto wSeq atTop (𝓝 w) → w ∈ P.akktCone x x

/-- Definitional unfolding of `NonlinearProgram.HasAKKTRegularity`. -/
theorem hasAKKTRegularity_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasAKKTRegularity x =
      (∀ (ySeq : ℕ → E) (wSeq : ℕ → StrongDual ℝ E) (w : StrongDual ℝ E),
        Tendsto ySeq atTop (𝓝 x) → (∀ k, wSeq k ∈ P.akktCone x (ySeq k)) →
        Tendsto wSeq atTop (𝓝 w) → w ∈ P.akktCone x x) := rfl

@[simp, grind =] theorem hasAKKTRegularity_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasAKKTRegularity x ↔
      ∀ (ySeq : ℕ → E) (wSeq : ℕ → StrongDual ℝ E) (w : StrongDual ℝ E),
        Tendsto ySeq atTop (𝓝 x) → (∀ k, wSeq k ∈ P.akktCone x (ySeq k)) →
        Tendsto wSeq atTop (𝓝 w) → w ∈ P.akktCone x x := Iff.rfl

/-- **AKKT-to-KKT recovery under AKKT-regularity**: if `x` is an AKKT point of `P`, `P` satisfies
AKKT-regularity at `x`, `fderiv ℝ P.obj` is continuous at `x`, and each `P.ineqCon j` and its
Fréchet derivative are continuous at `x`, then `x` admits KKT multipliers `(μ, lam)`. -/
theorem exists_isKKTPoint_of_isAKKTPoint_hasAKKTRegularity (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (hakkt : P.IsAKKTPoint x) (hreg : P.HasAKKTRegularity x)
    (hObjDeriv : ContinuousAt (fderiv ℝ P.obj) x)
    (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  obtain ⟨xSeq, μSeq, lamSeq, hx_tend, hlam_nn, hlam_zero, hstat, -⟩ :=
    hakkt.exists_zero_inactive hIneqCont hIneqDeriv
  let wSeq : ℕ → StrongDual ℝ E := fun k ↦
    (∑ i, μSeq k i • fderiv ℝ (P.eqCon i) (xSeq k)) +
    (∑ j, lamSeq k j • fderiv ℝ (P.ineqCon j) (xSeq k))
  have hw_mem : ∀ k, wSeq k ∈ P.akktCone x (xSeq k) := fun k ↦
    (P.mem_akktCone_iff).2 ⟨μSeq k, lamSeq k, fun j ↦ hlam_nn k j, fun j hj ↦ hlam_zero k j hj, rfl⟩
  have hw_tend : Tendsto wSeq atTop (𝓝 (fderiv ℝ P.obj x)) := by
    have hsub := (hObjDeriv.tendsto.comp hx_tend).sub hstat
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by dsimp only [wSeq, Function.comp_apply]; abel
  obtain ⟨μ, lam, hlam, hzero, hfd⟩ :=
    (P.mem_akktCone_iff).1 (hreg xSeq wSeq (fderiv ℝ P.obj x) hx_tend hw_mem hw_tend)
  refine ⟨μ, lam, (P.isAKKTPoint_iff x).1 hakkt |>.1, hlam, fun j ↦ ?_, by
    rw [sub_sub, ← hfd, sub_self]⟩
  by_cases hj : j ∈ P.activeSet x
  · rw [(P.mem_activeSet_iff).1 hj, mul_zero]
  · rw [hzero j hj, zero_mul]

end AKKTRegularity

section AKKTRegularityChar
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Minimal CQ characterization of AKKT-regularity**: assuming `P.IsFeasible x` and continuity of
all inequality constraints and their Fréchet derivatives at `x`, `P.HasAKKTRegularity x` holds iff
for every $C^1$ objective `f : E → ℝ`, any AKKT point at `x` for `{ P with obj := f }` admits KKT
multipliers. -/
theorem hasAKKTRegularity_iff_forall_obj (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hx : P.IsFeasible x) (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x) :
    P.HasAKKTRegularity x ↔
      ∀ f : E → ℝ, ContDiff ℝ 1 f →
        ({ P with obj := f }.IsAKKTPoint x →
          ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), { P with obj := f }.IsKKTPoint x μ lam) := by
  constructor
  · intro hreg f hf hakkt
    exact ({ P with obj := f }).exists_isKKTPoint_of_isAKKTPoint_hasAKKTRegularity hakkt hreg
      (hf.contDiffAt.continuousAt_fderiv one_ne_zero) hIneqCont hIneqDeriv
  · intro hall ySeq wSeq w hy_tend hw_mem hw_tend
    let Pw : NonlinearProgram E ιEq ιIneq := { P with obj := w }
    choose μSeq lamSeq hlam_nn hlam_zero hwSeq_eq using fun k ↦ (P.mem_akktCone_iff).1 (hw_mem k)
    have hPw_akkt : Pw.IsAKKTPoint x := by
      refine (Pw.isAKKTPoint_iff x).2 ⟨hx, ySeq, μSeq, lamSeq, hy_tend, hlam_nn, ?_, fun j ↦ ?_⟩
      · have hdiff : Tendsto (fun k ↦ w - wSeq k) atTop (𝓝 (w - w)) :=
          tendsto_const_nhds.sub hw_tend
        rw [sub_self] at hdiff
        refine hdiff.congr fun k ↦ ?_
        dsimp only [Pw]
        rw [show fderiv ℝ w (ySeq k) = w from w.hasFDerivAt.fderiv, hwSeq_eq k, sub_sub]
      · by_cases hj : j ∈ P.activeSet x
        · have hg0 : P.ineqCon j x = 0 := (P.mem_activeSet_iff).1 hj
          have hg_tend : Tendsto (fun k ↦ P.ineqCon j (ySeq k)) atTop (𝓝 0) := by
            have hc : Tendsto (P.ineqCon j ∘ ySeq) atTop (𝓝 (P.ineqCon j x)) :=
              (hIneqCont j).tendsto.comp hy_tend
            rwa [hg0] at hc
          have hmin0 : Tendsto (fun k ↦ min (P.ineqCon j (ySeq k)) (0 : ℝ)) atTop (𝓝 0) := by
            simpa using hg_tend.min (tendsto_const_nhds (x := (0 : ℝ)))
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin0 hg_tend
            (fun k ↦ min_le_min_left _ (hlam_nn k j)) (fun k ↦ min_le_left _ _)
        · have hg_ev := (((hIneqCont j).tendsto.comp hy_tend).eventually
            (Ioi_mem_nhds (hx.ineqCon_pos_of_not_mem_activeSet hj))).mono fun _ h ↦ h.le
          exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hg_ev.mono fun k hgk ↦ by
            dsimp only [Pw, Function.comp_apply] at hgk ⊢
            rw [hlam_zero k j hj]; exact (min_eq_right hgk).symm)
    obtain ⟨μ, lam, hkkt⟩ := hall w w.contDiff hPw_akkt
    refine (P.mem_akktCone_iff).2 ⟨μ, lam, hkkt.2.1, fun j hj ↦
      hkkt.lam_eq_zero_of_not_mem_activeSet hj, ?_⟩
    have hst := hkkt.stationarity
    rw [show fderiv ℝ Pw.obj x = w from w.hasFDerivAt.fderiv, sub_sub, sub_eq_zero] at hst
    exact hst

end AKKTRegularityChar

end NonlinearProgram

/-! ### 4. Positive Linear Dependence, MFCQ Equivalence, and RCPLD -/

section PosLinearDependence

/-- Two finite families `c : κ → V` and `a : ι → V` in a real vector space are positively linearly
dependent if there exist `μ : κ → ℝ` and `lam : ι → ℝ` with `0 ≤ lam`, `(μ, lam) ≠ (0, 0)`, and
`(∑ i, μ i • c i) + (∑ j, lam j • a j) = 0`. -/
def IsPosLinearDependent {V κ ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ] [Fintype ι]
    (c : κ → V) (a : ι → V) : Prop :=
  ∃ (μ : κ → ℝ) (lam : ι → ℝ), (∀ j, 0 ≤ lam j) ∧ (μ ≠ 0 ∨ lam ≠ 0) ∧
    (∑ i, μ i • c i) + (∑ j, lam j • a j) = 0

/-- Definitional unfolding of `Optimization.IsPosLinearDependent`. -/
theorem isPosLinearDependent_def {V κ ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype κ] [Fintype ι] (c : κ → V) (a : ι → V) :
    IsPosLinearDependent c a =
      (∃ (μ : κ → ℝ) (lam : ι → ℝ), (∀ j, 0 ≤ lam j) ∧ (μ ≠ 0 ∨ lam ≠ 0) ∧
        (∑ i, μ i • c i) + (∑ j, lam j • a j) = 0) := rfl

@[simp, grind =] theorem isPosLinearDependent_iff {V κ ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype κ] [Fintype ι] (c : κ → V) (a : ι → V) :
    IsPosLinearDependent c a ↔
      ∃ (μ : κ → ℝ) (lam : ι → ℝ), (∀ j, 0 ≤ lam j) ∧ (μ ≠ 0 ∨ lam ≠ 0) ∧
        (∑ i, μ i • c i) + (∑ j, lam j • a j) = 0 := Iff.rfl

end PosLinearDependence

namespace NonlinearProgram

section MFCQPosDep
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Dual characterization of MFCQ via positive linear dependence**: on any real seminormed space
`E` with finitely many constraints, `P.HasMFCQ x` holds iff the equality derivatives and active
inequality derivatives at `x` are not positively linearly dependent. -/
theorem hasMFCQ_iff_not_isPosLinearDependent (P : NonlinearProgram E ιEq ιIneq) (x : E)
    [DecidablePred fun j : ιIneq ↦ j ∈ P.activeSet x] :
    P.HasMFCQ x ↔ ¬ IsPosLinearDependent (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
      (fun j : {j : ιIneq // j ∈ P.activeSet x} ↦ fderiv ℝ (P.ineqCon j.val) x) := by
  classical
  let A := {j : ιIneq // j ∈ P.activeSet x}
  let c : ιEq → StrongDual ℝ E := fun i ↦ fderiv ℝ (P.eqCon i) x
  let a : A → StrongDual ℝ E := fun j ↦ fderiv ℝ (P.ineqCon j.val) x
  change P.HasMFCQ x ↔ ¬ IsPosLinearDependent c a
  constructor
  · intro hmfcq hdep
    obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ := (P.hasMFCQ_iff x).1 hmfcq
    obtain ⟨μ, lam, hlam_nn, hne, hsum⟩ := (isPosLinearDependent_iff c a).1 hdep
    have hsum_d : ∑ j : A, lam j * a j d = 0 := by
      have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L d) hsum
      simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, zero_apply] at h0
      have hcz : ∑ i : ιEq, μ i * c i d = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hdEq i, mul_zero]
      linarith
    have hlam0 : lam = 0 := funext fun j ↦ (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun
      m _ ↦ mul_nonneg (hlam_nn m) (hdIneq m.val m.property).le).1 hsum_d j
        (Finset.mem_univ j))).resolve_right (hdIneq j.val j.property).ne'
    have hμ0 : μ = 0 :=
      funext ((Fintype.linearIndependent_iff.1 hEqIndep) μ (by simpa [hlam0] using hsum))
    rcases hne with h | h <;> exact h (by assumption)
  · intro hnot
    refine (P.hasMFCQ_iff x).2 ⟨Fintype.linearIndependent_iff.2 fun μ hμ ↦ ?_, ?_⟩
    · by_contra hμ0
      exact hnot ((isPosLinearDependent_iff c a).2
        ⟨μ, 0, fun _ ↦ le_rfl, Or.inl fun h0 ↦ hμ0 (congr_fun h0), by simpa using hμ⟩)
    · have hex_j : ∀ j₀ : A,
          ∃ dj : E, (∀ i, c i dj = 0) ∧ (∀ j : A, 0 ≤ a j dj) ∧ 0 < a j₀ dj := by
        intro j₀; by_contra hno; push Not at hno
        obtain ⟨α, hα_nn, ν, hαν⟩ :=
          (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
            (fun j : A ↦ -(a j).toLinearMap) (fun i : ιEq ↦ (c i).toLinearMap)
            (a j₀).toLinearMap).1 fun d ha hc ↦
              hno d hc fun j ↦ by simpa using ha j
        let lam : A → ℝ := fun j ↦ α j + if j = j₀ then 1 else 0
        have hlam_ne : lam ≠ 0 := fun h0 ↦ by
          have hv := congr_fun h0 j₀; simp only [lam, ↓reduceIte, Pi.zero_apply] at hv
          have h0_le : 0 ≤ α j₀ := hα_nn j₀
          linarith
        have hsum_eq : (∑ i, (-ν i) • c i) + (∑ j, lam j • a j) = 0 := by
          ext d
          have hd := congr_arg (fun L : Module.Dual ℝ E ↦ L d) hαν
          simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            LinearMap.neg_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, mul_neg,
            Finset.sum_neg_distrib] at hd
          simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, zero_apply, lam, add_mul, Finset.sum_add_distrib,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            neg_mul, Finset.sum_neg_distrib]
          linarith
        exact hnot ((isPosLinearDependent_iff c a).2
          ⟨-ν, lam, fun j ↦ by
            have hj : 0 ≤ α j := hα_nn j
            dsimp only [lam]; split_ifs <;> linarith,
            Or.inr hlam_ne, hsum_eq⟩)
      choose dOf hdOf using hex_j
      refine ⟨∑ j₀ : A, dOf j₀, fun i ↦ ?_, fun j hj ↦ ?_⟩
      · rw [map_sum]; exact Finset.sum_eq_zero fun j₀ _ ↦ (hdOf j₀).1 i
      · rw [map_sum]
        exact lt_of_lt_of_le (hdOf ⟨j, hj⟩).2.2 (Finset.single_le_sum
          (f := fun j₀ : A ↦ a ⟨j, hj⟩ (dOf j₀)) (fun j₀ _ ↦ (hdOf j₀).2.1 ⟨j, hj⟩)
          (Finset.mem_univ (⟨j, hj⟩ : A)))

end MFCQPosDep

section RCPLDDefs
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Relaxed Constant Positive Linear Dependence (RCPLD)** at `x`: on some neighborhood `U ∈ 𝓝 x`,
the span of equality constraint derivatives has constant dimension, and for every equality basis
`I : Finset ιEq` at `x` and active subset `J ⊆ P.activeSet x`, positive linear dependence of
`(I, J)` at `x` prevents linear independence of `(I, J)` everywhere on `U`. -/
def HasRCPLD (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, (∀ y ∈ U, Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : ιEq ↦
      fderiv ℝ (P.eqCon i) y))) = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : ιEq ↦
      fderiv ℝ (P.eqCon i) x)))) ∧
    ∀ (I : Finset ιEq), LinearIndependent ℝ (fun i : I ↦ fderiv ℝ (P.eqCon i.val) x) →
      Submodule.span ℝ (Set.range fun i : I ↦ fderiv ℝ (P.eqCon i.val) x) =
        Submodule.span ℝ (Set.range fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) →
      ∀ (J : Finset ιIneq), (J : Set ιIneq) ⊆ P.activeSet x → IsPosLinearDependent
          (fun i : I ↦ fderiv ℝ (P.eqCon i.val) x) (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) x) →
        ∀ y ∈ U, ¬ LinearIndependent ℝ (Sum.elim (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y)
          (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) y))

/-- Definitional unfolding of `NonlinearProgram.HasRCPLD`. -/
theorem hasRCPLD_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasRCPLD x = (∃ U ∈ 𝓝 x, (∀ y ∈ U, Module.finrank ℝ (Submodule.span ℝ (Set.range
        (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y))) = Module.finrank ℝ (Submodule.span ℝ
        (Set.range (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)))) ∧
      ∀ (I : Finset ιEq), LinearIndependent ℝ (fun i : I ↦ fderiv ℝ (P.eqCon i.val) x) →
        Submodule.span ℝ (Set.range fun i : I ↦ fderiv ℝ (P.eqCon i.val) x) =
          Submodule.span ℝ (Set.range fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) →
        ∀ (J : Finset ιIneq), (J : Set ιIneq) ⊆ P.activeSet x → IsPosLinearDependent
            (fun i : I ↦ fderiv ℝ (P.eqCon i.val) x) (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) x) →
          ∀ y ∈ U, ¬ LinearIndependent ℝ (Sum.elim (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y)
            (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) y))) := rfl

@[simp, grind =] theorem hasRCPLD_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.HasRCPLD x ↔ ∃ U ∈ 𝓝 x, (∀ y ∈ U, Module.finrank ℝ (Submodule.span ℝ (Set.range
        (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y))) = Module.finrank ℝ (Submodule.span ℝ
        (Set.range (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)))) ∧
      ∀ (I : Finset ιEq), LinearIndependent ℝ (fun i : I ↦ fderiv ℝ (P.eqCon i.val) x) →
        Submodule.span ℝ (Set.range fun i : I ↦ fderiv ℝ (P.eqCon i.val) x) =
          Submodule.span ℝ (Set.range fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) →
        ∀ (J : Finset ιIneq), (J : Set ιIneq) ⊆ P.activeSet x → IsPosLinearDependent
            (fun i : I ↦ fderiv ℝ (P.eqCon i.val) x) (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) x) →
          ∀ y ∈ U, ¬ LinearIndependent ℝ (Sum.elim (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y)
            (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) y)) := Iff.rfl

end RCPLDDefs

section RCPLDNormed
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **MFCQ implies RCPLD**: if `ιEq` is finite, every equality derivative `fderiv ℝ (P.eqCon i)`
is continuous at `x`, and `P.HasMFCQ x`, then `P.HasRCPLD x`. -/
theorem HasMFCQ.hasRCPLD [Finite ιEq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hmfcq : P.HasMFCQ x) (hEqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.eqCon i)) x) :
    P.HasRCPLD x := by
  classical
  cases nonempty_fintype ιEq
  obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ := (P.hasMFCQ_iff x).1 hmfcq
  let U : Set E := {y | LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y)}
  refine (P.hasRCPLD_iff x).2 ⟨U, (continuousAt_pi.2 hEqDeriv).eventually hEqIndep.eventually,
    fun y hy ↦ (finrank_span_eq_card (show LinearIndependent ℝ
      (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y) from hy)).trans (finrank_span_eq_card hEqIndep).symm,
    fun I hI_indep _ J hJ_sub hpos _ _ ↦ ?_⟩
  exfalso; obtain ⟨μ, lam, hlam_nn, hne, hsum⟩ := (isPosLinearDependent_iff _ _).1 hpos
  have hsum_d : ∑ j : J, lam j * fderiv ℝ (P.ineqCon j.val) x d = 0 := by
    have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L d) hsum
    simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, zero_apply] at h0
    have hcz : ∑ i : I, μ i * fderiv ℝ (P.eqCon i.val) x d = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hdEq i.val, mul_zero]
    linarith
  have hlam0 : lam = 0 := funext fun j ↦ (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun
    m _ ↦ mul_nonneg (hlam_nn m) (hdIneq m.val (hJ_sub m.property)).le).1 hsum_d j
      (Finset.mem_univ j))).resolve_right (hdIneq j.val (hJ_sub j.property)).ne'
  have hsum_μ : ∑ i : I, μ i • fderiv ℝ (P.eqCon i.val) x = 0 := by
    have h0 : ∑ j : J, lam j • fderiv ℝ (P.ineqCon j.val) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hlam0, Pi.zero_apply, zero_smul]
    rwa [h0, add_zero] at hsum
  have hμ0 : μ = 0 := funext ((Fintype.linearIndependent_iff.1 hI_indep) μ hsum_μ)
  rcases hne with h | h <;> [exact h hμ0; exact h hlam0]

end RCPLDNormed

section RCPLDKernel

private lemma exists_frequently_eq_of_finite_akkt {α : Type*} [Finite α] (idx : ℕ → α) :
    ∃ a : α, ∃ᶠ n : ℕ in atTop, idx n = a := by
  obtain ⟨a, hainf⟩ := Finite.exists_infinite_fiber idx
  refine ⟨a, Filter.frequently_atTop.2 fun N ↦ ?_⟩; by_contra! hno
  exact ((Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge
    exact hno n hge (Set.mem_singleton_iff.1 hn)).not_infinite (Set.infinite_coe_iff.1 hainf)

private noncomputable def unboundedSubseq {α : Type*} [NormedAddCommGroup α] (p : ℕ → α)
    (hunb : ∀ (B : ℝ) (N : ℕ), ∃ n ≥ N, B ≤ ‖p n‖) : ℕ → ℕ
  | 0 => Classical.choose (hunb 1 0)
  | m + 1 => Classical.choose (hunb ((m : ℝ) + 2) (unboundedSubseq p hunb m + 1))

private lemma unboundedSubseq_strictMono {α : Type*} [NormedAddCommGroup α] (p : ℕ → α)
    (hunb : ∀ (B : ℝ) (N : ℕ), ∃ n ≥ N, B ≤ ‖p n‖) : StrictMono (unboundedSubseq p hunb) :=
  strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hunb ((n : ℝ) + 2) (unboundedSubseq p hunb n + 1))).1

private lemma unboundedSubseq_ge {α : Type*} [NormedAddCommGroup α] (p : ℕ → α)
    (hunb : ∀ (B : ℝ) (N : ℕ), ∃ n ≥ N, B ≤ ‖p n‖) (n : ℕ) :
    (n : ℝ) + 1 ≤ ‖p (unboundedSubseq p hunb n)‖ := by
  cases n with
  | zero => simpa [unboundedSubseq] using (Classical.choose_spec (hunb 1 0)).2
  | succ m =>
    have hs := (Classical.choose_spec (hunb ((m : ℝ) + 2) (unboundedSubseq p hunb m + 1))).2
    dsimp only [unboundedSubseq]; push_cast; linarith

private lemma conic_limit_of_not_isPosLinearDependent {V I J : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Fintype I] [Fintype J] {c : ℕ → I → V} {a : ℕ → J → V}
    {c₀ : I → V} {a₀ : J → V} {wSeq : ℕ → V} {w : V}
    (hc : ∀ i, Tendsto (fun n ↦ c n i) atTop (𝓝 (c₀ i)))
    (ha : ∀ j, Tendsto (fun n ↦ a n j) atTop (𝓝 (a₀ j)))
    (hw : Tendsto wSeq atTop (𝓝 w)) (hnot : ¬ IsPosLinearDependent c₀ a₀)
    (hrep : ∀ n, ∃ (μ : I → ℝ) (lam : J → ℝ), (∀ j, 0 ≤ lam j) ∧
      wSeq n = (∑ i, μ i • c n i) + (∑ j, lam j • a n j)) :
    ∃ (μ : I → ℝ) (lam : J → ℝ), (∀ j, 0 ≤ lam j) ∧
      w = (∑ i, μ i • c₀ i) + (∑ j, lam j • a₀ j) := by
  classical
  choose μSeq lamSeq hlam_nn hwSeq_eq using hrep
  let p : ℕ → (I → ℝ) × (J → ℝ) := fun n ↦ (μSeq n, lamSeq n)
  have hbdd : ∃ B : ℝ, ∀ n, ‖p n‖ ≤ B := by
    by_contra hunb
    have hunb' : ∀ (B : ℝ) (N : ℕ), ∃ n ≥ N, B ≤ ‖p n‖ := fun B N ↦ by
      by_contra hle; push Not at hle
      let B' : ℝ := max B (Finset.sup' (Finset.range (N + 1))
        ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun n ↦ ‖p n‖)
      refine hunb ⟨B', fun n ↦ ?_⟩
      by_cases hn : n < N
      · exact (Finset.le_sup' (fun m ↦ ‖p m‖)
          (Finset.mem_range.2 (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _)
      · exact (hle n (not_lt.1 hn)).le.trans (le_max_left _ _)
    let ψ : ℕ → ℕ := unboundedSubseq p hunb'
    have hψ_mono : StrictMono ψ := unboundedSubseq_strictMono p hunb'
    have hψ_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ ‖p (ψ n)‖ := unboundedSubseq_ge p hunb'
    have hnorm_pos : ∀ n, 0 < ‖p (ψ n)‖ := fun n ↦ by linarith [hψ_ge n]
    let q : ℕ → (I → ℝ) × (J → ℝ) := fun n ↦ (‖p (ψ n)‖)⁻¹ • p (ψ n)
    have hq_sphere : ∀ n, q n ∈ Metric.sphere (0 : (I → ℝ) × (J → ℝ)) 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hnorm_pos n).ne']
    obtain ⟨q₀, hq₀_mem, α, hα_mono, hα_tend⟩ :=
      (isCompact_sphere (0 : (I → ℝ) × (J → ℝ)) 1).tendsto_subseq hq_sphere
    have hcomp_mono : Tendsto (ψ ∘ α) atTop atTop := (hψ_mono.comp hα_mono).tendsto_atTop
    have hinv_tend : Tendsto (fun n ↦ (‖p (ψ (α n))‖)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ hψ_ge (α n))
        ((tendsto_natCast_atTop_atTop.comp hα_mono.tendsto_atTop).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))))
    have h0_lhs : Tendsto (fun n ↦ (‖p (ψ (α n))‖)⁻¹ • wSeq (ψ (α n))) atTop (𝓝 0) := by
      simpa using hinv_tend.smul (hw.comp hcomp_mono)
    have h0_rhs : Tendsto (fun n ↦ (∑ i : I, (q (α n)).1 i • c (ψ (α n)) i) +
        (∑ j : J, (q (α n)).2 j • a (ψ (α n)) j)) atTop
        (𝓝 ((∑ i : I, q₀.1 i • c₀ i) + (∑ j : J, q₀.2 j • a₀ j))) :=
      (tendsto_finsetSum _ fun i _ ↦ (((continuous_apply i).comp
        continuous_fst).continuousAt.tendsto.comp hα_tend).smul ((hc i).comp hcomp_mono)).add
        (tendsto_finsetSum _ fun j _ ↦ (((continuous_apply j).comp
          continuous_snd).continuousAt.tendsto.comp hα_tend).smul ((ha j).comp hcomp_mono))
    have heq_seq : ∀ n, (‖p (ψ (α n))‖)⁻¹ • wSeq (ψ (α n)) =
        (∑ i : I, (q (α n)).1 i • c (ψ (α n)) i) +
        (∑ j : J, (q (α n)).2 j • a (ψ (α n)) j) := fun n ↦ by
      rw [hwSeq_eq (ψ (α n)), smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp [q, p, smul_smul]
    have hsum0 : (∑ i : I, q₀.1 i • c₀ i) + (∑ j : J, q₀.2 j • a₀ j) = 0 :=
      tendsto_nhds_unique h0_rhs (h0_lhs.congr fun n ↦ heq_seq n)
    have hq₀_ne : q₀.1 ≠ 0 ∨ q₀.2 ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hq0 : q₀ = 0 := Prod.ext hboth.1 hboth.2
      rw [Metric.mem_sphere, dist_zero_right, hq0, norm_zero] at hq₀_mem; norm_num at hq₀_mem
    exact hnot ((isPosLinearDependent_iff c₀ a₀).2 ⟨q₀.1, q₀.2, fun j ↦ ge_of_tendsto
      (((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hα_tend)
      (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.2 (hnorm_pos (α n)).le)
        (hlam_nn (ψ (α n)) j)), hq₀_ne, hsum0⟩)
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨pbar, -, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closedBall (0 : (I → ℝ) × (J → ℝ)) B).tendsto_subseq
      fun n ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hB n)
  have hw_lim : Tendsto (fun n ↦ (∑ i : I, (p (ψ n)).1 i • c (ψ n) i) +
      (∑ j : J, (p (ψ n)).2 j • a (ψ n) j)) atTop
      (𝓝 ((∑ i : I, pbar.1 i • c₀ i) + (∑ j : J, pbar.2 j • a₀ j))) :=
    (tendsto_finsetSum _ fun i _ ↦ (((continuous_apply i).comp
      continuous_fst).continuousAt.tendsto.comp hψ_tend).smul
        ((hc i).comp hψ_mono.tendsto_atTop)).add
      (tendsto_finsetSum _ fun j _ ↦ (((continuous_apply j).comp
        continuous_snd).continuousAt.tendsto.comp hψ_tend).smul
          ((ha j).comp hψ_mono.tendsto_atTop))
  refine ⟨pbar.1, pbar.2, fun j ↦ ge_of_tendsto
    (((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hψ_tend)
    (Eventually.of_forall fun n ↦ hlam_nn (ψ n) j),
    tendsto_nhds_unique (hw.comp hψ_mono.tendsto_atTop)
      (hw_lim.congr fun n ↦ (hwSeq_eq (ψ n)).symm)⟩

private lemma exists_linearIndependent_subfamily_span_eq {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [Finite ι] (v : ι → V) :
    ∃ B : Finset ι, LinearIndependent ℝ (fun i : B ↦ v i.val) ∧
      Submodule.span ℝ (Set.range fun i : B ↦ v i.val) = Submodule.span ℝ (Set.range v) := by
  classical
  obtain ⟨t, hts, hspan, hindep⟩ := exists_linearIndependent ℝ (Set.range v)
  have hts_fin : t.Finite := (Set.finite_range v).subset hts
  choose f hf using fun x : t ↦ hts x.property
  have : Fintype t := hts_fin.fintype
  let B : Finset ι := Finset.univ.image f
  have hrange : Set.range (fun i : B ↦ v i.val) = t := by
    ext z; constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi; dsimp only; rw [hf x]; exact x.property
    · intro hz
      exact ⟨⟨f ⟨z, hz⟩, Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩⟩, hf ⟨z, hz⟩⟩
  have hinj : Function.Injective (fun i : B ↦ v i.val) := by
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.1 hi₁
    obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.1 hi₂
    have hx : x₁ = x₂ := Subtype.ext (by rw [← hf x₁, ← hf x₂]; exact heq)
    subst hx; rfl
  refine ⟨B, ?_, by rw [hrange, hspan]⟩
  have hli_range : LinearIndependent ℝ ((↑) : Set.range (fun i : B ↦ v i.val) → V) := by
    rw [hrange]; exact hindep
  exact hli_range.comp (fun i : B ↦ ⟨v i.val, ⟨i, rfl⟩⟩) fun _ _ hab ↦ hinj (Subtype.mk.inj hab)

private lemma exists_linearIndependent_conic_combination {V κ ι : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype κ] [Fintype ι] (c : κ → V) (a : ι → V) (w : V)
    (hc : LinearIndependent ℝ c)
    (hrep : ∃ (μ : κ → ℝ) (lam : ι → ℝ), (∀ j, 0 ≤ lam j) ∧
      w = (∑ i, μ i • c i) + (∑ j, lam j • a j)) :
    ∃ (I : Finset ι) (μ : κ → ℝ) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧ (∀ j, j ∉ I → lam j = 0) ∧
      LinearIndependent ℝ (Sum.elim c (fun j : I ↦ a j.val)) ∧
      w = (∑ i, μ i • c i) + (∑ j, lam j • a j) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (μ : κ → ℝ) (lam : ι → ℝ),
      (Finset.univ.filter (fun j : ι ↦ lam j ≠ 0)).card ≤ n → (∀ j, 0 ≤ lam j) →
      w = (∑ i, μ i • c i) + (∑ j, lam j • a j) →
      ∃ (I : Finset ι) (μ' : κ → ℝ) (lam' : ι → ℝ),
        (∀ j, 0 ≤ lam' j) ∧ (∀ j, j ∉ I → lam' j = 0) ∧
        LinearIndependent ℝ (Sum.elim c (fun j : I ↦ a j.val)) ∧
        w = (∑ i, μ' i • c i) + (∑ j, lam' j • a j) by
    obtain ⟨μ, lam, hnn, hw⟩ := hrep
    exact h _ μ lam le_rfl hnn hw
  intro n
  induction n with
  | zero =>
    intro μ lam hcard hnn hw
    have hlam0 : ∀ j, lam j = 0 := fun j ↦ by
      by_contra hne
      have hpos : 0 < (Finset.univ.filter (fun j : ι ↦ lam j ≠ 0)).card :=
        Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩⟩
      omega
    refine ⟨∅, μ, lam, hnn, fun j _ ↦ hlam0 j, ?_, hw⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    rcases x with i | ⟨j, hj⟩
    · have hg' : ∑ i : κ, g (Sum.inl i) • c i = 0 := by
        simpa [Fintype.sum_sum_type] using hg
      exact Fintype.linearIndependent_iff.1 hc (fun i ↦ g (Sum.inl i)) hg' i
    · exact (Finset.notMem_empty j hj).elim
  | succ n ih =>
    intro μ lam hcard hnn hw
    let I : Finset ι := Finset.univ.filter (fun j : ι ↦ lam j ≠ 0)
    by_cases hli : LinearIndependent ℝ (Sum.elim c (fun j : I ↦ a j.val))
    · exact ⟨I, μ, lam, hnn, fun j hj ↦ by simpa [I] using hj, hli, hw⟩
    · rw [Fintype.linearIndependent_iff] at hli; push Not at hli
      obtain ⟨g, hg_sum, x₀, hx₀⟩ := hli
      let u₀ : κ → ℝ := fun i ↦ g (Sum.inl i)
      let v₀ : ι → ℝ := fun j ↦ if hj : j ∈ I then g (Sum.inr ⟨j, hj⟩) else 0
      have huv₀ : (∑ i, u₀ i • c i) + (∑ j, v₀ j • a j) = 0 := by
        rw [Fintype.sum_sum_type] at hg_sum
        have hsum_v : ∑ j : ι, v₀ j • a j = ∑ j : I, g (Sum.inr j) • a j.val := by
          rw [← Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [v₀, hj],
            ← Finset.sum_coe_sort I fun j ↦ v₀ j • a j]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [v₀, j.property]
        simpa [u₀, hsum_v] using hg_sum
      have hv₀_ne : ∃ j : ι, v₀ j ≠ 0 := by
        by_contra hall; push Not at hall
        have hu0 : ∀ i, u₀ i = 0 := Fintype.linearIndependent_iff.1 hc u₀ (by
          have hvz : ∑ j : ι, v₀ j • a j = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_smul]
          rwa [hvz, add_zero] at huv₀)
        rcases x₀ with i | ⟨j, hj⟩
        · exact hx₀ (hu0 i)
        · exact hx₀ (by simpa [v₀, hj] using hall j)
      obtain ⟨j₁, hj₁⟩ := hv₀_ne
      have hex_pos : ∃ (u : κ → ℝ) (v : ι → ℝ),
          (∑ i, u i • c i) + (∑ j, v j • a j) = 0 ∧
          (∀ j, lam j = 0 → v j = 0) ∧ ∃ j, 0 < v j := by
        rcases lt_or_gt_of_ne hj₁ with hlt | hgt
        · refine ⟨-u₀, -v₀, ?_, fun j hj ↦ ?_, j₁, neg_pos.2 hlt⟩
          · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, ← neg_add, huv₀, neg_zero]
          · simp [v₀, I, hj]
        · exact ⟨u₀, v₀, huv₀, fun j hj ↦ by simp [v₀, I, hj], j₁, hgt⟩
      obtain ⟨u, v, huv, hv_zero, hv_pos⟩ := hex_pos
      obtain ⟨s, -, hnn', hssub⟩ := TauCeti.exists_pos_sub_smul_nonneg_support_ssubset
        (c := lam) (k := v) (fun j ↦ hnn j) (Set.toFinite _) hv_zero hv_pos
      have hcard_lt : (Finset.univ.filter (fun j : ι ↦ (lam - s • v) j ≠ 0)).card < I.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
        · rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ j, hssub.1 hj.2⟩
        · apply hssub.2
          intro j hj
          have hmem : j ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact hmem.2
      refine ih (μ - s • u) (lam - s • v) (Nat.lt_succ_iff.1 (lt_of_lt_of_le hcard_lt hcard))
        (fun j ↦ hnn' j) ?_
      have hcomb : (∑ i, (μ - s • u) i • c i) + (∑ j, (lam - s • v) j • a j) =
          ((∑ i, μ i • c i) + (∑ j, lam j • a j)) -
            s • ((∑ i, u i • c i) + (∑ j, v j • a j)) := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib,
          smul_add, Finset.smul_sum, smul_smul]
        abel
      rw [hcomb, huv, smul_zero, sub_zero, ← hw]

private lemma akktCone_basis_caratheodory {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq] (P : NonlinearProgram E ιEq ιIneq)
    {x y : E} (I : Finset ιEq)
    (hI_indep : LinearIndependent ℝ (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y))
    (hI_span : Submodule.span ℝ (Set.range fun i : I ↦ fderiv ℝ (P.eqCon i.val) y) =
      Submodule.span ℝ (Set.range fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y))
    {w : StrongDual ℝ E} (hw : w ∈ P.akktCone x y) :
    ∃ (J : Finset ιIneq) (μ : I → ℝ) (lam : J → ℝ), (J : Set ιIneq) ⊆ P.activeSet x ∧
      (∀ j, 0 ≤ lam j) ∧ LinearIndependent ℝ (Sum.elim (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y)
        (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) y)) ∧
      w = (∑ i : I, μ i • fderiv ℝ (P.eqCon i.val) y) +
        (∑ j : J, lam j • fderiv ℝ (P.ineqCon j.val) y) := by
  classical
  obtain ⟨μ₀, lam₀, hlam₀_nn, hlam₀_zero, hw_eq⟩ := (P.mem_akktCone_iff).1 hw
  obtain ⟨μ₁, hμ₁_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (by
    rw [hI_span]; exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩) :
      ∑ i : ιEq, μ₀ i • fderiv ℝ (P.eqCon i) y ∈ _)
  let A := {j : ιIneq // j ∈ P.activeSet x}
  have hsum_A : ∑ j : ιIneq, lam₀ j • fderiv ℝ (P.ineqCon j) y =
      ∑ j : A, lam₀ j.val • fderiv ℝ (P.ineqCon j.val) y := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet x)]
    have hin : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ P.activeSet x),
        lam₀ j • fderiv ℝ (P.ineqCon j) y = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [hlam₀_zero j (Finset.mem_filter.1 hj).2, zero_smul]
    rw [hin, add_zero]
    exact Finset.sum_subtype (Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x))
      (p := fun j : ιIneq ↦ j ∈ P.activeSet x) (fun _ ↦ by simp)
      (fun j ↦ lam₀ j • fderiv ℝ (P.ineqCon j) y)
  obtain ⟨J_A, μ', lam', hlam'_nn, hlam'_supp, hli', hw'⟩ :=
    exists_linearIndependent_conic_combination
      (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y)
      (fun j : A ↦ fderiv ℝ (P.ineqCon j.val) y) w hI_indep
      ⟨μ₁, fun j ↦ lam₀ j.val, fun j ↦ hlam₀_nn j.val, by rw [hw_eq, ← hμ₁_eq, hsum_A]⟩
  let J : Finset ιIneq := J_A.image Subtype.val
  have hJ_sub : (J : Set ιIneq) ⊆ P.activeSet x := fun j hj ↦ by
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj); exact a'.property
  let eJ : J_A ≃ J :=
    { toFun := fun a' ↦ ⟨a'.val, Finset.mem_image.2 ⟨a', a'.property, rfl⟩⟩
      invFun := fun j ↦ ⟨⟨j.val, hJ_sub j.property⟩, by
        obtain ⟨a', _, ha_eq⟩ := Finset.mem_image.1 j.property
        rwa [← show a' = ⟨j.val, hJ_sub j.property⟩ from Subtype.ext ha_eq]⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have hli_J : LinearIndependent ℝ (Sum.elim (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y)
      (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) y)) := by
    rw [show Sum.elim (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y)
        (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) y) =
            (Sum.elim (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y)
        (fun a' : J_A ↦ fderiv ℝ (P.ineqCon a'.val.val) y)) ∘ Sum.map id eJ.symm from by
      ext k; cases k <;> rfl]
    exact hli'.comp _ (Function.injective_id.sumMap eJ.symm.injective)
  have hsum_J : ∑ j : A, lam' j • fderiv ℝ (P.ineqCon j.val) y =
      ∑ j : J, lam' ⟨j.val, hJ_sub j.property⟩ • fderiv ℝ (P.ineqCon j.val) y := by
    rw [← Finset.sum_subset (Finset.subset_univ J_A) fun a' _ ha' ↦ by
        rw [hlam'_supp a' ha', zero_smul],
      ← Finset.sum_coe_sort J_A (fun a' ↦ lam' a' • fderiv ℝ (P.ineqCon a'.val) y)]
    exact Fintype.sum_equiv eJ _ _ fun _ ↦ rfl
  exact ⟨J, μ', fun j ↦ lam' ⟨j.val, hJ_sub j.property⟩, hJ_sub, fun j ↦ hlam'_nn ⟨j.val, hJ_sub
      j.property⟩,
    hli_J, by rw [hw', hsum_J]⟩

private lemma sum_finset_cast {α M : Type*} [AddCommMonoid M] [Module ℝ M] {J₁ J₂ : Finset α}
    (h : J₁ = J₂) (c : J₁ → ℝ) (f : α → M) :
    (∑ j : J₁, c j • f j.val) = ∑ j : J₂, c ⟨j.val, h ▸ j.property⟩ • f j.val := by subst h; rfl

/-- **RCPLD implies AKKT-regularity**: if `ιEq` and `ιIneq` are finite, all constraint Fréchet
derivatives are continuous at `x`, and `P.HasRCPLD x`, then `P.HasAKKTRegularity x`. -/
theorem HasRCPLD.hasAKKTRegularity {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hrcpld : P.HasRCPLD x) (hEqDeriv : ∀ i, ContinuousAt (fderiv ℝ (P.eqCon i)) x)
    (hIneqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) x) : P.HasAKKTRegularity x := by
  classical
  obtain ⟨U, hU_mem, hfinrank, hdep⟩ := (P.hasRCPLD_iff x).1 hrcpld
  obtain ⟨I, hI_indep_x, hI_span_x⟩ :=
    exists_linearIndependent_subfamily_span_eq
      (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
  have hV_mem : {y | LinearIndependent ℝ (fun i : I ↦ fderiv ℝ (P.eqCon i.val) y)} ∈ 𝓝 x :=
    (continuousAt_pi.2 fun i : I ↦ hEqDeriv i.val).eventually hI_indep_x.eventually
  refine (P.hasAKKTRegularity_iff x).2 fun ySeq wSeq w hy_tend hw_mem hw_tend ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hy_tend.eventually (Filter.inter_mem hU_mem hV_mem))
  have hspan_y : ∀ k, K₀ ≤ k →
      Submodule.span ℝ (Set.range fun i : I ↦ fderiv ℝ (P.eqCon i.val) (ySeq k)) =
      Submodule.span ℝ (Set.range fun i : ιEq ↦ fderiv ℝ (P.eqCon i) (ySeq k)) := fun k hk ↦ by
    let S_I := Submodule.span ℝ (Set.range fun i : I ↦ fderiv ℝ (P.eqCon i.val) (ySeq k))
    let S_all := Submodule.span ℝ (Set.range fun i : ιEq ↦ fderiv ℝ (P.eqCon i) (ySeq k))
    have : Module.Finite ℝ S_all := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩)) ?_
    rw [finrank_span_eq_card (hK₀ k hk).2, show Module.finrank ℝ S_all = Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)) from
      hfinrank (ySeq k) (hK₀ k hk).1, ← hI_span_x, finrank_span_eq_card hI_indep_x]
  choose J_of μ_of lam_of hJ_sub hlam_nn hli_of hwSeq_rep using fun k : ℕ ↦
    P.akktCone_basis_caratheodory I (hK₀ (k + K₀) (Nat.le_add_left _ _)).2
      (hspan_y (k + K₀) (Nat.le_add_left _ _)) (hw_mem (k + K₀))
  obtain ⟨J, hJ_freq⟩ := exists_frequently_eq_of_finite_akkt J_of
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hJ_freq
  have hJ_sub' : (J : Set ιIneq) ⊆ P.activeSet x := hφ_eq 0 ▸ hJ_sub (φ 0)
  have hnot_dep : ¬ IsPosLinearDependent (fun i : I ↦ fderiv ℝ (P.eqCon i.val) x)
      (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) x) := fun hpos ↦ by
    have hli0' : LinearIndependent ℝ (Sum.elim (fun i : I ↦ fderiv ℝ (P.eqCon i.val)
        (ySeq (φ 0 + K₀))) (fun j : J ↦ fderiv ℝ (P.ineqCon j.val) (ySeq (φ 0 + K₀)))) := by
      rw [← hφ_eq 0]; exact hli_of (φ 0)
    exact hdep I hI_indep_x hI_span_x J hJ_sub' hpos (ySeq (φ 0 + K₀))
      (hK₀ (φ 0 + K₀) (Nat.le_add_left _ _)).1 hli0'
  have hshift_idx : Tendsto (fun n ↦ φ n + K₀) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right (φ n) K₀) hφ_mono.tendsto_atTop
  have hshift : Tendsto (fun n ↦ ySeq (φ n + K₀)) atTop (𝓝 x) := hy_tend.comp hshift_idx
  have hw_shift : Tendsto (fun n ↦ wSeq (φ n + K₀)) atTop (𝓝 w) := hw_tend.comp hshift_idx
  obtain ⟨μ, lam, hlam_pos, hw_rep⟩ := conic_limit_of_not_isPosLinearDependent
    (fun i : I ↦ (hEqDeriv i.val).tendsto.comp hshift)
    (fun j : J ↦ (hIneqDeriv j.val).tendsto.comp hshift) hw_shift hnot_dep (fun n ↦
      ⟨μ_of (φ n), fun j ↦ lam_of (φ n) ⟨j.val, (hφ_eq n) ▸ j.property⟩, fun j ↦ hlam_nn (φ n) _, by
        dsimp only [Function.comp_apply]
        rw [hwSeq_rep (φ n), sum_finset_cast (hφ_eq n) _
          (fun a ↦ fderiv ℝ (P.ineqCon a) (ySeq (φ n + K₀)))]⟩)
  let μ_all : ιEq → ℝ := fun i ↦ if hi : i ∈ I then μ ⟨i, hi⟩ else 0
  let lam_all : ιIneq → ℝ := fun j ↦ if hj : j ∈ J then lam ⟨j, hj⟩ else 0
  have hsum_I : ∑ i : ιEq, μ_all i • fderiv ℝ (P.eqCon i) x =
      ∑ i : I, μ i • fderiv ℝ (P.eqCon i.val) x := by
    rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [μ_all, hi],
      ← Finset.sum_coe_sort I fun i ↦ μ_all i • fderiv ℝ (P.eqCon i) x]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [μ_all, i.property]
  have hsum_J : ∑ j : ιIneq, lam_all j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : J, lam j • fderiv ℝ (P.ineqCon j.val) x := by
    rw [← Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [lam_all, hj],
      ← Finset.sum_coe_sort J fun j ↦ lam_all j • fderiv ℝ (P.ineqCon j) x]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [lam_all, j.property]
  refine (P.mem_akktCone_iff).2 ⟨μ_all, lam_all, fun j ↦ by
      dsimp only [lam_all]; split_ifs with h <;> [exact hlam_pos ⟨j, h⟩; exact le_rfl],
    fun j hj ↦ by simp [lam_all, show j ∉ J from fun hmem ↦ hj (hJ_sub' hmem)],
    by rw [hsum_I, hsum_J, hw_rep]⟩

end RCPLDKernel

end NonlinearProgram

/-! ### 5. Concrete Separation Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_coord (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

/-- Positive witness separating RCPLD and AKKT-regularity from MFCQ on
`EuclideanSpace ℝ (Fin 2)`: duplicate equality constraints `h₁(y) = y 0` and `h₂(y) = y 0`
at `x = 0` satisfy `HasRCPLD` and `HasAKKTRegularity`, while `HasMFCQ` fails. -/
theorem exists_hasRCPLD_not_hasMFCQ_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 2) Empty)
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ P.HasRCPLD x ∧ P.HasAKKTRegularity x ∧ ¬ P.HasMFCQ x := by
  let P : NonlinearProgram R2 (Fin 2) Empty := ⟨fun y ↦ y 1, fun _ y ↦ y 0, isEmptyElim⟩
  have hfeas : P.IsFeasible 0 := ⟨fun _ ↦ by simp [P], isEmptyElim⟩
  have hderiv : ∀ (i : Fin 2) (y : R2), fderiv ℝ (P.eqCon i) y = proj2 0 :=
    fun _ y ↦ fderiv_coord 0 y
  have hrcpld : P.HasRCPLD 0 := by
    refine (P.hasRCPLD_iff 0).2 ⟨Set.univ, Filter.univ_mem, fun y _ ↦ ?_,
      fun I hI_indep _ J _ hpos _ _ ↦ ?_⟩
    · have hfun : ∀ z : R2, (fun i : Fin 2 ↦ fderiv ℝ (P.eqCon i) z) = fun _ ↦ proj2 0 :=
        fun z ↦ funext fun i ↦ hderiv i z
      rw [hfun y, hfun 0]
    · exfalso; obtain ⟨μ, lam, _, hne, hsum⟩ := (isPosLinearDependent_iff _ _).1 hpos
      have hJ : J = ∅ := Finset.eq_empty_of_forall_notMem fun a _ ↦ isEmptyElim a; subst hJ
      have hlam0 : lam = 0 := funext fun j ↦ (Finset.notMem_empty j.val j.property).elim
      have hμ0 : μ = 0 :=
        funext ((Fintype.linearIndependent_iff.1 hI_indep) μ (by simpa [hlam0] using hsum))
      rcases hne with h | h <;> [exact h hμ0; exact h hlam0]
  have hakkt_reg : P.HasAKKTRegularity 0 := hrcpld.hasAKKTRegularity
    (fun i ↦ by rw [show fderiv ℝ (P.eqCon i) = fun _ ↦ proj2 0 from funext (hderiv i)]
                exact continuousAt_const) isEmptyElim
  have hnot_mfcq : ¬ P.HasMFCQ 0 := fun hmfcq ↦ by
    obtain ⟨hEqIndep, -⟩ := (P.hasMFCQ_iff 0).1 hmfcq
    have hsum : ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else -1) • fderiv ℝ (P.eqCon i) 0 = 0 := by
      simp [Fin.sum_univ_two, hderiv]
    have h0 := (Fintype.linearIndependent_iff.1 hEqIndep)
      (fun i ↦ if i = 0 then 1 else -1) hsum 0
    norm_num at h0
  exact ⟨P, 0, hfeas, hrcpld, hakkt_reg, hnot_mfcq⟩

/-- Witness separating AKKT optimality from KKT optimality and AKKT-regularity on
`EuclideanSpace ℝ (Fin 2)`: minimizing `f(y) = y 0` subject to
`h(y) = (1 / 2) * (y 0 - 1) ^ 2 + (1 / 2) * (y 1 - 1) ^ 2 = 0` at `x = (1, 1)` is feasible and
globally minimal (hence an AKKT point), yet admits no KKT multipliers and fails AKKT-regularity. -/
theorem exists_isAKKTPoint_not_isKKTPoint_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty)
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x ∧ P.IsAKKTPoint x ∧
      (¬ ∃ (μ : Fin 1 → ℝ) (lam : Empty → ℝ), P.IsKKTPoint x μ lam) ∧
      ¬ P.HasAKKTRegularity x := by
  let P : NonlinearProgram R2 (Fin 1) Empty :=
    ⟨fun y ↦ y 0, fun _ y ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2 + (1 / 2 : ℝ) * (y 1 - 1) ^ 2,
      isEmptyElim⟩
  let x : R2 := WithLp.toLp 2 ![1, 1]; have hx0 : x 0 = 1 := rfl; have hx1 : x 1 = 1 := rfl
  have hfeas : P.IsFeasible x := ⟨fun _ ↦ by
    change (1 / 2 : ℝ) * (x 0 - 1) ^ 2 + (1 / 2 : ℝ) * (x 1 - 1) ^ 2 = 0
    rw [hx0, hx1]; norm_num, isEmptyElim⟩
  have hmin : IsMinOn P.obj P.feasibleSet x := fun y hy ↦ by
    have heq : (1 / 2 : ℝ) * (y 0 - 1) ^ 2 + (1 / 2 : ℝ) * (y 1 - 1) ^ 2 = 0 := hy.1 0
    have hsq0 : (y 0 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1 - 1)]
    change x 0 ≤ y 0; rw [hx0, sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)]
  have hobj_cd : ContDiff ℝ 1 P.obj := (proj2 0).contDiff
  have heq_cd : ∀ i, ContDiff ℝ 1 (P.eqCon i) := fun _ ↦
    (contDiff_const.mul (((proj2 0).contDiff.sub contDiff_const).pow 2)).add
      (contDiff_const.mul (((proj2 1).contDiff.sub contDiff_const).pow 2))
  have hakkt : P.IsAKKTPoint x := P.isAKKTPoint_of_isLocalMinOn hfeas hmin.isLocalMinOn
    hobj_cd.contDiffAt (fun i ↦ (heq_cd i).contDiffAt) isEmptyElim
  have hderiv_obj : fderiv ℝ P.obj x = proj2 0 := fderiv_coord 0 x
  have hderiv_eq : fderiv ℝ (P.eqCon 0) x = 0 := by
    have h0 : HasFDerivAt (fun y : R2 ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2) (0 : StrongDual ℝ R2) x := by
      simpa [proj2_apply, hx0] using
        (((proj2 0).hasFDerivAt (x := x).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)
    have h1 : HasFDerivAt (fun y : R2 ↦ (1 / 2 : ℝ) * (y 1 - 1) ^ 2) (0 : StrongDual ℝ R2) x := by
      simpa [proj2_apply, hx1] using
        (((proj2 1).hasFDerivAt (x := x).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)
    simpa [P] using (h0.fun_add h1).fderiv
  have hnokkt : ¬ ∃ (μ : Fin 1 → ℝ) (lam : Empty → ℝ), P.IsKKTPoint x μ lam := by
    rintro ⟨μ, lam, hkkt⟩; have hst := hkkt.stationarity
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hderiv_obj,
      hderiv_eq, smul_zero, sub_zero, Finset.univ_eq_empty, Finset.sum_empty] at hst
    have he := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hst
    norm_num [proj2_apply, e0] at he
  exact ⟨P, x, hfeas, hmin, hakkt, hnokkt, fun hreg ↦ hnokkt
    (P.exists_isKKTPoint_of_isAKKTPoint_hasAKKTRegularity hakkt hreg
      (hobj_cd.contDiffAt.continuousAt_fderiv one_ne_zero) isEmptyElim isEmptyElim)⟩

end Witnesses

end Optimization
