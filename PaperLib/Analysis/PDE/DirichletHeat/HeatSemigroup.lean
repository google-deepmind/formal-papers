/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletHeat.SineReconstruction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal

/-!
# The 1D Dirichlet Heat Contraction Semigroup on $L^2((0, 1))$

Defines the $C_0$ contraction semigroup `(e^{t Δ_D})_{t ≥ 0}` on `DirichletHeat.L2₀` via diagonal
multiplication on `TauCeti.PDE.unitIntervalSineHilbertBasis`, proves the semigroup identity, the
sharp exponential decay bound `‖e^{t Δ_D}‖ ≤ exp(-π^2 t)`, strong and joint continuity on
`ℝ × L2₀`, and smooth $C^0([0, ∞); H^2(0, 1)) ∩ C^1([0, ∞); L^2(0, 1))$ trajectories from initial
data satisfying `DirichletHeat.HasDirichletZeroBC`.

## Main declarations

* `DirichletHeat.unitIntervalHeatSemigroup`, `DirichletHeat.unitIntervalHeatSemigroup_repr`,
  `DirichletHeat.unitIntervalHeatSemigroup_def`.
* `DirichletHeat.unitIntervalHeatSemigroup_of_nonpos`,
  `DirichletHeat.unitIntervalHeatSemigroup_zero`,
  `DirichletHeat.unitIntervalHeatSemigroup_add`,
  `DirichletHeat.norm_unitIntervalHeatSemigroup_apply_le`,
  `DirichletHeat.norm_unitIntervalHeatSemigroup_apply_le_norm`,
  `DirichletHeat.norm_unitIntervalHeatSemigroup_le`.
* `DirichletHeat.continuous_unitIntervalHeatSemigroup_apply`,
  `DirichletHeat.continuous_unitIntervalHeatSemigroup_uncurry`,
  `DirichletHeat.exists_h2_unitIntervalHeatSemigroup_sol`.

## References

* Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings,
  *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*, arXiv:2401.02516 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletHeat

open Filter MeasureTheory Set Topology TopologicalSpace TauCeti
open TauCeti.PDE (unitIntervalSineHilbertBasis)
open scoped ContDiff ENNReal InnerProductSpace Real

private lemma tendsto_iff_norm_sub_zero {α E : Type*} [NormedAddCommGroup E]
    {f : α → E} {l : Filter α} {a : E} :
    Tendsto f l (𝓝 a) ↔ Tendsto (fun x ↦ ‖f x - a‖) l (𝓝 0) :=
  tendsto_sub_nhds_zero_iff.symm.trans tendsto_zero_iff_norm_tendsto_zero

private lemma exp_neg_mul_le_one {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    Real.exp (-μ * t) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith)

private lemma summable_lp_sq (f : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun k : ℕ ↦ (f k) ^ 2 := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using
    (memℓp_gen_iff (by norm_num)).1 f.memℓp

private lemma lp_norm_sq_eq_tsum (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖f‖ ^ 2 = ∑' k : ℕ, (f k) ^ 2 := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f

private lemma tendsto_sum_sq_zero {ι : Type*} {l : Filter ι}
    (a : ι → ℕ → ℝ) (w : ℕ → ℝ) (hpt : ∀ k, Tendsto (fun s ↦ a s k) l (𝓝 0)) (N : ℕ) :
    Tendsto (fun s ↦ ∑ k ∈ Finset.range N, (a s k * w k) ^ 2) l (𝓝 0) := by
  induction N with
  | zero => simp [tendsto_const_nhds]
  | succ n ih =>
    simpa [Finset.sum_range_succ] using ih.add (by simpa using ((hpt n).mul_const (w n)).pow 2)

private lemma tendsto_tsum_sq_zero {ι : Type*} {l : Filter ι}
    (a : ι → ℕ → ℝ) (w : ℕ → ℝ) (hw : Summable fun k : ℕ ↦ (w k) ^ 2)
    {M : ℝ} (hM : 0 ≤ M) (hbnd : ∀ᶠ s in l, ∀ k, |a s k| ≤ M)
    (hpt : ∀ k, Tendsto (fun s ↦ a s k) l (𝓝 0)) :
    Tendsto (fun s ↦ ∑' k : ℕ, (a s k * w k) ^ 2) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hMpos : 0 < M ^ 2 + 1 := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hw.hasSum.tendsto_sum_nat)
    (ε / (2 * (M ^ 2 + 1))) (by positivity)
  have hTailW : ∑' k : ℕ, (w (k + N)) ^ 2 < ε / (2 * (M ^ 2 + 1)) := by
    have hsplit := hw.sum_add_tsum_nat_add N
    have hsub := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by
      have := hw.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _; linarith), neg_sub] at hsub
    linarith
  have hFin : ∀ᶠ s in l, ∑ k ∈ Finset.range N, (a s k * w k) ^ 2 < ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.1 (tendsto_sum_sq_zero a w hpt N))
      (ε / 2) (half_pos hε)] with s hs
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hs
  filter_upwards [hbnd, hFin] with s hs_bnd hs_fin
  have hSumS : Summable fun k : ℕ ↦ (a s k * w k) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hs_bnd k))
        (sq_nonneg _)) (hw.mul_left (M ^ 2))
  have hTailS : ∑' k : ℕ, (a s (k + N) * w (k + N)) ^ 2 ≤ M ^ 2 * ∑' k : ℕ, (w (k + N)) ^ 2 := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff N).2 hSumS)
      (((summable_nat_add_iff N).2 hw).mul_left (M ^ 2))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hs_bnd (k + N)))
      (sq_nonneg _)
  have hTailLt : M ^ 2 * ∑' k : ℕ, (w (k + N)) ^ 2 < ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hTailW.le (sq_nonneg M)
    have h2 : M ^ 2 * (ε / (2 * (M ^ 2 + 1))) < ε / 2 := by
      rw [show M ^ 2 * (ε / (2 * (M ^ 2 + 1))) = (ε / 2) * (M ^ 2 / (M ^ 2 + 1)) by
        field_simp]
      exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one hMpos).2 (by linarith))
    exact lt_of_le_of_lt h1 h2
  have hsplit := hSumS.sum_add_tsum_nat_add N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _), ← hsplit]
  linarith

/-- The Dirichlet heat contraction semigroup $(e^{t \Delta_D})_{t \ge 0}$ on $L^2((0, 1))$
(extended continuously to $t \le 0$ as the identity). -/
def unitIntervalHeatSemigroup (t : ℝ) : L2₀ →L[ℝ] L2₀ :=
  unitIntervalSineHilbertBasis.diagonal
    ⟨fun k ↦ Real.exp (-dirichletHeatEigenval k * max t 0),
      memℓp_infty ⟨Real.exp (-Real.pi ^ 2 * max t 0), by
        rintro _ ⟨k, rfl⟩
        simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right (neg_le_neg (pi_sq_le_dirichletHeatEigenval k))
          (le_max_right t 0)⟩⟩

/-- Modal representation of `DirichletHeat.unitIntervalHeatSemigroup t f`. -/
@[simp, grind =]
theorem unitIntervalHeatSemigroup_repr (t : ℝ) (f : L2₀) (k : ℕ) :
    unitIntervalSineHilbertBasis.repr (unitIntervalHeatSemigroup t f) k =
      Real.exp (-dirichletHeatEigenval k * max t 0) * unitIntervalSineHilbertBasis.repr f k := by
  simp [unitIntervalHeatSemigroup]

/-- Definitional modal-coordinate formula for `DirichletHeat.unitIntervalHeatSemigroup`. -/
theorem unitIntervalHeatSemigroup_def (t : ℝ) (f : L2₀) :
    (unitIntervalSineHilbertBasis.repr (unitIntervalHeatSemigroup t f) : ℕ → ℝ) =
      fun k ↦ Real.exp (-dirichletHeatEigenval k * max t 0) *
        unitIntervalSineHilbertBasis.repr f k :=
  funext (unitIntervalHeatSemigroup_repr t f)

/-- For $t \le 0$, `DirichletHeat.unitIntervalHeatSemigroup t` reduces to the identity on
`DirichletHeat.L2₀`. -/
theorem unitIntervalHeatSemigroup_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    unitIntervalHeatSemigroup t = ContinuousLinearMap.id ℝ L2₀ := by
  refine ContinuousLinearMap.ext fun f ↦ unitIntervalSineHilbertBasis.repr.injective
    (lp.ext (funext fun k ↦ ?_))
  rw [unitIntervalHeatSemigroup_repr, max_eq_right ht, mul_zero, Real.exp_zero, one_mul,
    ContinuousLinearMap.id_apply]

/-- At $t = 0$, `DirichletHeat.unitIntervalHeatSemigroup 0` is the identity operator. -/
@[simp]
theorem unitIntervalHeatSemigroup_zero :
    unitIntervalHeatSemigroup 0 = ContinuousLinearMap.id ℝ L2₀ :=
  unitIntervalHeatSemigroup_of_nonpos le_rfl

/-- Semigroup composition law `e^{(s + t) Δ_D} f = e^{s Δ_D} (e^{t Δ_D} f)` for $s, t \ge 0$. -/
theorem unitIntervalHeatSemigroup_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : L2₀) :
    unitIntervalHeatSemigroup (s + t) f =
      unitIntervalHeatSemigroup s (unitIntervalHeatSemigroup t f) := by
  refine unitIntervalSineHilbertBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [unitIntervalHeatSemigroup_repr, unitIntervalHeatSemigroup_repr,
    unitIntervalHeatSemigroup_repr, max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht,
    ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Exponential decay bound
$\Vert e^{t \Delta_D} f \Vert_{L^2} \le e^{-\pi^2 t} \Vert f \Vert_{L^2}$ for $t \ge 0$. -/
theorem norm_unitIntervalHeatSemigroup_apply_le {t : ℝ} (ht : 0 ≤ t) (f : L2₀) :
    ‖unitIntervalHeatSemigroup t f‖ ≤ Real.exp (-Real.pi ^ 2 * t) * ‖f‖ := by
  let B := unitIntervalSineHilbertBasis
  have hsum : ‖B.repr (unitIntervalHeatSemigroup t f)‖ ^ 2 ≤
      (Real.exp (-Real.pi ^ 2 * t) * ‖f‖) ^ 2 := by
    rw [mul_pow, lp_norm_sq_eq_tsum (B.repr (unitIntervalHeatSemigroup t f)), ← B.repr.norm_map f,
      lp_norm_sq_eq_tsum (B.repr f), ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_lp_sq (B.repr (unitIntervalHeatSemigroup t f)))
      ((summable_lp_sq (B.repr f)).mul_left _)
    rw [unitIntervalHeatSemigroup_repr, max_eq_left ht, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (neg_le_neg (pi_sq_le_dirichletHeatEigenval k)) ht) (by norm_num)
  rw [← B.repr.norm_map (unitIntervalHeatSemigroup t f)]
  rw [← abs_of_nonneg (norm_nonneg (B.repr (unitIntervalHeatSemigroup t f))),
    ← abs_of_nonneg (mul_nonneg (Real.exp_pos (-Real.pi ^ 2 * t)).le (norm_nonneg f))]
  exact sq_le_sq.1 hsum

/-- Contraction bound $\Vert e^{t \Delta_D} f \Vert_{L^2} \le \Vert f \Vert_{L^2}$ for all
$t \in \mathbb{R}$. -/
theorem norm_unitIntervalHeatSemigroup_apply_le_norm (t : ℝ) (f : L2₀) :
    ‖unitIntervalHeatSemigroup t f‖ ≤ ‖f‖ := by
  rcases le_total t 0 with ht | ht
  · rw [unitIntervalHeatSemigroup_of_nonpos ht, ContinuousLinearMap.id_apply]
  · exact (norm_unitIntervalHeatSemigroup_apply_le ht f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (exp_neg_mul_le_one (sq_nonneg Real.pi) ht))

/-- Operator norm bound $\Vert e^{t \Delta_D} \Vert \le e^{-\pi^2 t}$ for $t \ge 0$. -/
theorem norm_unitIntervalHeatSemigroup_le {t : ℝ} (ht : 0 ≤ t) :
    ‖unitIntervalHeatSemigroup t‖ ≤ Real.exp (-Real.pi ^ 2 * t) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    (fun f ↦ norm_unitIntervalHeatSemigroup_apply_le ht f)

/-- Strong continuity $t \mapsto e^{t \Delta_D} f$ in $L^2((0, 1))$. -/
theorem continuous_unitIntervalHeatSemigroup_apply (f : L2₀) :
    Continuous fun t : ℝ ↦ unitIntervalHeatSemigroup t f := by
  let B := unitIntervalSineHilbertBasis
  rw [continuous_iff_continuousAt]
  intro t₀
  have hnorm : ∀ t : ℝ, ‖unitIntervalHeatSemigroup t f - unitIntervalHeatSemigroup t₀ f‖ ^ 2 =
      ∑' k : ℕ, ((Real.exp (-dirichletHeatEigenval k * max t 0) -
        Real.exp (-dirichletHeatEigenval k * max t₀ 0)) * B.repr f k) ^ 2 := fun t ↦ by
    rw [← B.repr.norm_map, lp_norm_sq_eq_tsum]
    exact tsum_congr fun k ↦ by
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply, unitIntervalHeatSemigroup_repr,
        unitIntervalHeatSemigroup_repr, sub_mul]
  have hsq : Tendsto (fun t ↦ ‖unitIntervalHeatSemigroup t f -
      unitIntervalHeatSemigroup t₀ f‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    simp_rw [hnorm]
    refine tendsto_tsum_sq_zero _ _ (summable_lp_sq (B.repr f)) (by norm_num : (0 : ℝ) ≤ 2)
      (Eventually.of_forall fun t k ↦ ?_) fun k ↦ by
        have hc : Continuous fun s : ℝ ↦ Real.exp (-dirichletHeatEigenval k * max s 0) -
            Real.exp (-dirichletHeatEigenval k * max t₀ 0) := by fun_prop
        simpa using hc.tendsto t₀
    have h1 := exp_neg_mul_le_one (dirichletHeatEigenval_pos k).le (le_max_right t 0)
    have h2 := exp_neg_mul_le_one (dirichletHeatEigenval_pos k).le (le_max_right t₀ 0)
    exact (abs_sub _ _).trans (by
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_zero.2 (hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _))

/-- Joint continuity $(t, f) \mapsto e^{t \Delta_D} f$ on $\mathbb{R} \times L^2((0, 1))$. -/
theorem continuous_unitIntervalHeatSemigroup_uncurry :
    Continuous fun p : ℝ × L2₀ ↦ unitIntervalHeatSemigroup p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, f₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_zero]
  have hle : ∀ p : ℝ × L2₀, ‖unitIntervalHeatSemigroup p.1 p.2 -
      unitIntervalHeatSemigroup t₀ f₀‖ ≤ ‖p.2 - f₀‖ +
      ‖unitIntervalHeatSemigroup p.1 f₀ - unitIntervalHeatSemigroup t₀ f₀‖ := fun p ↦ by
    rw [show unitIntervalHeatSemigroup p.1 p.2 - unitIntervalHeatSemigroup t₀ f₀ =
        unitIntervalHeatSemigroup p.1 (p.2 - f₀) +
          (unitIntervalHeatSemigroup p.1 f₀ - unitIntervalHeatSemigroup t₀ f₀) by
      rw [map_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_unitIntervalHeatSemigroup_apply_le_norm p.1 (p.2 - f₀)
  have hsum : Tendsto (fun p : ℝ × L2₀ ↦ ‖p.2 - f₀‖ +
      ‖unitIntervalHeatSemigroup p.1 f₀ - unitIntervalHeatSemigroup t₀ f₀‖) (𝓝 (t₀, f₀)) (𝓝 0) := by
    have hc1 : Continuous fun p : ℝ × L2₀ ↦ ‖p.2 - f₀‖ := by fun_prop
    have hc2 : Continuous fun p : ℝ × L2₀ ↦
        ‖unitIntervalHeatSemigroup p.1 f₀ - unitIntervalHeatSemigroup t₀ f₀‖ :=
      (((continuous_unitIntervalHeatSemigroup_apply f₀).comp continuous_fst).sub
        continuous_const).norm
    have h1 : Tendsto (fun p : ℝ × L2₀ ↦ ‖p.2 - f₀‖) (𝓝 (t₀, f₀)) (𝓝 0) := by
      simpa using hc1.tendsto (t₀, f₀)
    have h2 : Tendsto (fun p : ℝ × L2₀ ↦ ‖unitIntervalHeatSemigroup p.1 f₀ -
        unitIntervalHeatSemigroup t₀ f₀‖) (𝓝 (t₀, f₀)) (𝓝 0) := by
      simpa using hc2.tendsto (t₀, f₀)
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ norm_nonneg _) hle

private lemma abs_slope_exp_add_le {μ t s : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hne : s ≠ t) :
    |(s - t)⁻¹ * (Real.exp (-μ * s) - Real.exp (-μ * t)) / μ + Real.exp (-μ * t)| ≤ 2 := by
  have hd : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-μ * x)) (-μ * Real.exp (-μ * r)) r :=
    fun r ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -μ * x) (-μ) r := by
        simpa using (hasDerivAt_id r).const_mul (-μ)
      have hexp := (Real.hasDerivAt_exp (-μ * r)).comp r hlin
      change HasDerivAt (fun x : ℝ ↦ Real.exp (-μ * x)) (Real.exp (-μ * r) * (-μ)) r at hexp
      rwa [mul_comm] at hexp
  have hcont : Continuous fun r : ℝ ↦ Real.exp (-μ * r) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hmvt : ∃ c ∈ Ioo (min s t) (max s t),
      -μ * Real.exp (-μ * c) = (Real.exp (-μ * s) - Real.exp (-μ * t)) / (s - t) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont.continuousOn (fun r _ ↦ hd r)
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨c, hc, by rw [hce, ← neg_div_neg_eq, neg_sub, neg_sub]⟩
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope _ _ hgt hcont.continuousOn (fun r _ ↦ hd r)
      rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact ⟨c, hc, hce⟩
  obtain ⟨c, hc, hce⟩ := hmvt
  have heq : (s - t)⁻¹ * (Real.exp (-μ * s) - Real.exp (-μ * t)) / μ + Real.exp (-μ * t) =
      -Real.exp (-μ * c) + Real.exp (-μ * t) := by
    have hneμ := hμ.ne'
    rw [show (s - t)⁻¹ * (Real.exp (-μ * s) - Real.exp (-μ * t)) / μ =
      ((Real.exp (-μ * s) - Real.exp (-μ * t)) / (s - t)) / μ by ring, ← hce]
    field_simp
  rw [heq]
  have h1 := exp_neg_mul_le_one hμ.le (le_trans (le_min hs ht) hc.1.le)
  have h2 := exp_neg_mul_le_one hμ.le ht
  exact (abs_add_le _ _).trans (by
    rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)

/-- Smooth $H^2$ semigroup trajectory for `HasDirichletZeroBC u₀`: $t \mapsto e^{t\Delta_D} u_0$
lifts continuously to `H2₀` on $[0, \infty)$ and is $C^1([0, \infty); L^2(0, 1))$ solving
$\partial_t u = u''$. -/
theorem exists_h2_unitIntervalHeatSemigroup_sol {u₀ : H2₀} (hu₀ : HasDirichletZeroBC u₀) :
    ∃ sol : ℝ → H2₀, ContinuousOn sol (Ici 0) ∧ sol 0 = u₀ ∧
      (∀ t ≥ 0, Wkp.value 2 (sol t) = unitIntervalHeatSemigroup t (Wkp.value 2 u₀) ∧
        HasDirichletZeroBC (sol t) ∧
        HasDerivWithinAt (fun s ↦ Wkp.value 2 (sol s)) (h2SecondDerivLp (sol t)) (Ici 0) t) ∧
      ContDiffOn ℝ 1 (fun s ↦ Wkp.value 2 (sol s)) (Ici 0) := by
  let B := unitIntervalSineHilbertBasis
  let u₀L2 : L2₀ := Wkp.value 2 u₀
  have hc_sum : ∀ t : ℝ, Summable fun k : ℕ ↦
      (dirichletHeatEigenval k * B.repr (unitIntervalHeatSemigroup t u₀L2) k) ^ 2 := fun t ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hasSum_eigenval_sq_mul_repr_sq_of_hasDirichletZeroBC hu₀).summable
    rw [unitIntervalHeatSemigroup_repr, show (dirichletHeatEigenval k *
        (Real.exp (-dirichletHeatEigenval k * max t 0) * B.repr u₀L2 k)) ^ 2 =
      (Real.exp (-dirichletHeatEigenval k * max t 0)) ^ 2 *
      (dirichletHeatEigenval k ^ 2 * B.repr u₀L2 k ^ 2) by ring]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (Real.exp_pos _).le
      (exp_neg_mul_le_one (dirichletHeatEigenval_pos k).le (le_max_right t 0)))
  choose solBase hsolBC hsolRepr using fun t ↦ exists_h2_hasDirichletZeroBC_of_summable (hc_sum t)
  let sol : ℝ → H2₀ := fun t ↦ if t = 0 then u₀ else solBase t
  have hsol_val : ∀ t : ℝ, Wkp.value 2 (sol t) = unitIntervalHeatSemigroup t u₀L2 := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp [sol, u₀L2]
    · simp only [sol, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      exact B.repr.injective (lp.ext (funext (hsolRepr t)))
  have hsol_BC : ∀ t : ℝ, HasDirichletZeroBC (sol t) := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simpa [sol] using hu₀
    · simpa [sol, ht] using hsolBC t
  have hsol_dd : ∀ t : ℝ, h2SecondDerivLp (sol t) =
      unitIntervalHeatSemigroup t (h2SecondDerivLp u₀) := fun t ↦ by
    refine B.repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [repr_h2SecondDerivLp_of_hasDirichletZeroBC (hsol_BC t) k, hsol_val t,
      unitIntervalHeatSemigroup_repr, unitIntervalHeatSemigroup_repr,
      repr_h2SecondDerivLp_of_hasDirichletZeroBC hu₀ k]; ring
  obtain ⟨C, _, hEhr⟩ := exists_norm_h2_le_norm_value_add_norm_h2SecondDerivLp
  have hsol_cont : Continuous sol := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, tendsto_iff_norm_sub_zero]
    have hle : ∀ t : ℝ, ‖sol t - sol t₀‖ ≤ C * (‖unitIntervalHeatSemigroup t u₀L2 -
        unitIntervalHeatSemigroup t₀ u₀L2‖ + ‖unitIntervalHeatSemigroup t (h2SecondDerivLp u₀) -
        unitIntervalHeatSemigroup t₀ (h2SecondDerivLp u₀)‖) := fun t ↦ by
      have h1 := hEhr (sol t - sol t₀)
      rwa [← Wkp.valueL_apply 2, map_sub, Wkp.valueL_apply, Wkp.valueL_apply, h2SecondDerivLp_sub,
        hsol_val t, hsol_val t₀, hsol_dd t, hsol_dd t₀] at h1
    have hlim : Tendsto (fun t ↦ C * (‖unitIntervalHeatSemigroup t u₀L2 -
        unitIntervalHeatSemigroup t₀ u₀L2‖ + ‖unitIntervalHeatSemigroup t (h2SecondDerivLp u₀) -
        unitIntervalHeatSemigroup t₀ (h2SecondDerivLp u₀)‖)) (𝓝 t₀) (𝓝 0) := by
      have h1 := tendsto_iff_norm_sub_zero.1
        ((continuous_unitIntervalHeatSemigroup_apply u₀L2).tendsto t₀)
      have h2 := tendsto_iff_norm_sub_zero.1
        ((continuous_unitIntervalHeatSemigroup_apply (h2SecondDerivLp u₀)).tendsto t₀)
      simpa using (h1.add h2).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) hle
  have hw2 : Summable fun k : ℕ ↦ (dirichletHeatEigenval k * B.repr u₀L2 k) ^ 2 := by
    simpa [mul_pow] using (hasSum_eigenval_sq_mul_repr_sq_of_hasDirichletZeroBC hu₀).summable
  have hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ Wkp.value 2 (sol s))
      (h2SecondDerivLp (sol t)) (Ici 0) t := fun t ht ↦ by
    simp_rw [hsol_val]
    rw [hsol_dd t, hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_zero]
    have hnorm : ∀ s ∈ Ici (0 : ℝ) \ {t},
        ‖slope (fun r ↦ unitIntervalHeatSemigroup r u₀L2) t s -
          unitIntervalHeatSemigroup t (h2SecondDerivLp u₀)‖ ^ 2 =
        ∑' k : ℕ, (((s - t)⁻¹ * (Real.exp (-dirichletHeatEigenval k * s) -
          Real.exp (-dirichletHeatEigenval k * t)) / dirichletHeatEigenval k +
          Real.exp (-dirichletHeatEigenval k * t)) *
          (dirichletHeatEigenval k * B.repr u₀L2 k)) ^ 2 := fun s hs ↦ by
      rw [← B.repr.norm_map, lp_norm_sq_eq_tsum]
      refine tsum_congr fun k ↦ congrArg (· ^ 2) ?_
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply, slope_def_module, map_smul, map_sub,
        FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        unitIntervalHeatSemigroup_repr, unitIntervalHeatSemigroup_repr,
        unitIntervalHeatSemigroup_repr, repr_h2SecondDerivLp_of_hasDirichletZeroBC hu₀ k,
        max_eq_left hs.1, max_eq_left ht]
      have hpos := (dirichletHeatEigenval_pos k).ne'
      field_simp; ring
    have hsq_lim : Tendsto (fun s ↦ ‖slope (fun r ↦ unitIntervalHeatSemigroup r u₀L2) t s -
        unitIntervalHeatSemigroup t (h2SecondDerivLp u₀)‖ ^ 2) (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
      refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hnorm s hs).symm) ?_
      refine tendsto_tsum_sq_zero _ (fun k ↦ dirichletHeatEigenval k * B.repr u₀L2 k) hw2
        (by norm_num : (0 : ℝ) ≤ 2)
        (eventually_nhdsWithin_of_forall fun s hs k ↦
          abs_slope_exp_add_le (dirichletHeatEigenval_pos k) ht hs.1 hs.2)
        fun k ↦ ?_
      have hdexp : HasDerivAt (fun r ↦ Real.exp (-dirichletHeatEigenval k * r))
          (-dirichletHeatEigenval k * Real.exp (-dirichletHeatEigenval k * t)) t := by
        have hlin : HasDerivAt (fun r : ℝ ↦ -dirichletHeatEigenval k * r)
            (-dirichletHeatEigenval k) t := by
          simpa using (hasDerivAt_id t).const_mul (-dirichletHeatEigenval k)
        have hexp := (Real.hasDerivAt_exp (-dirichletHeatEigenval k * t)).comp t hlin
        change HasDerivAt (fun r : ℝ ↦ Real.exp (-dirichletHeatEigenval k * r))
          (Real.exp (-dirichletHeatEigenval k * t) * (-dirichletHeatEigenval k)) t at hexp
        rwa [mul_comm] at hexp
      have hslp : Tendsto (slope (fun r ↦ Real.exp (-dirichletHeatEigenval k * r)) t)
          (𝓝[Ici 0 \ {t}] t)
          (𝓝 (-dirichletHeatEigenval k * Real.exp (-dirichletHeatEigenval k * t))) :=
        (hasDerivAt_iff_tendsto_slope.1 hdexp).mono_left
          (nhdsWithin_mono t (fun _ h ↦ h.2))
      have hlin : Tendsto (fun s ↦ slope (fun r ↦ Real.exp (-dirichletHeatEigenval k * r)) t s /
          dirichletHeatEigenval k + Real.exp (-dirichletHeatEigenval k * t))
          (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
        have hpos := (dirichletHeatEigenval_pos k).ne'
        have h0 := (hslp.div_const (dirichletHeatEigenval k)).add_const
          (Real.exp (-dirichletHeatEigenval k * t))
        have hlim0 : -dirichletHeatEigenval k * Real.exp (-dirichletHeatEigenval k * t) /
            dirichletHeatEigenval k + Real.exp (-dirichletHeatEigenval k * t) = 0 := by
          field_simp; ring
        rwa [hlim0] at h0
      exact hlin.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ by rw [slope_def_field]; ring)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun s ↦ Real.sqrt_sq (norm_nonneg _)
  have hC1 : ContDiffOn ℝ 1 (fun s ↦ Wkp.value 2 (sol s)) (Ici 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    have hcont_dd : ContinuousOn (fun t ↦ h2SecondDerivLp (sol t)) (Ici 0) := by
      simp_rw [hsol_dd]
      exact (continuous_unitIntervalHeatSemigroup_apply (h2SecondDerivLp u₀)).continuousOn
    exact hcont_dd.congr fun t ht ↦ (hderiv t ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)
  exact ⟨sol, hsol_cont.continuousOn, by simp [sol],
    fun t ht ↦ ⟨hsol_val t, hsol_BC t, hderiv t ht⟩, hC1⟩

end DirichletHeat

end
