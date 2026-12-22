/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.EllipticPDE.CalderonZygmund
import PaperLib.Analysis.EllipticPDE.DirichletExistence
import PaperLib.Analysis.EllipticPDE.DirichletLaplacian
import PaperLib.Analysis.EllipticPDE.DirichletOperator
import PaperLib.Analysis.FixedPoint.SchaeferRetraction
import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Semilinear Elliptic Dirichlet Systems on Balls and Exhausting-Ball Compactness

General, dimension-independent tools for classical semilinear Poisson and Dirichlet systems on
Euclidean balls and exhausting-ball limits on $\mathbb{R}^{d+1}$:

1. Classical interior extremum principles on Euclidean balls with zero spherical boundary values.
2. Scale-uniform interior $C^1$ estimates on unit balls and concentric $(L - 1)$-balls from
   $L^\infty$ bounds on $u$ and $\Delta u$ via interior Calderón–Zygmund and Morrey estimates.
3. Scale-uniform interior $C^{2,\alpha}$ estimates on unit balls and concentric $(L - 2)$-balls
   from $L^\infty$ bounds on $u, \Delta u$ and an $\alpha$-Hölder bound on $\Delta u$.
4. Boundary $C^2$ extension on closed balls for `DirichletC2AlphaSpace` and unconditional Schaefer
   existence for semilinear Dirichlet systems $\Delta u = F(x, u)$ on Euclidean balls.
5. Whole-space $C^2(\mathbb{R}^{d+1}; \mathbb{R}^m)$ diagonal compactness on exhausting balls.
6. Explicit radial quadratic Dirichlet witnesses and harmonic linear sharpness counterexamples.

## Main declarations

* `TauCeti.PDE.laplacian_nonpos_of_isLocalMax`, `TauCeti.PDE.laplacian_nonneg_of_isLocalMin`,
  `TauCeti.PDE.exists_interior_max_ball_of_zero_sphere`,
  `TauCeti.PDE.exists_interior_min_ball_of_zero_sphere`
* `TauCeti.PDE.exists_norm_fderiv_le_of_laplacian_bound_ball`,
  `TauCeti.PDE.exists_norm_fderiv_le_closedBall_sub_one`
* `TauCeti.PDE.exists_interior_c2alpha_of_laplacian_holder_ball`,
  `TauCeti.PDE.exists_c2alpha_closedBall_sub_two`
* `TauCeti.PDE.DirichletC2AlphaSpace.contDiffOn_closedBall`,
  `TauCeti.PDE.exists_semilinear_ballDirichlet_solution`,
  `TauCeti.PDE.exists_semilinear_ballDirichlet_solution_of_contDiff`
* `TauCeti.PDE.exists_contDiff_two_wholeSpace_of_exhausting_balls`
* `TauCeti.PDE.radialQuadraticBall`, `TauCeti.PDE.radialQuadraticBall_spec`,
  `TauCeti.PDE.not_exists_norm_fderiv_le_of_laplacian_eq_zero_ball`
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. Classical interior extremum principle for the Euclidean Laplacian -/

section InteriorExtremum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At an interior local maximum of a $C^2$ scalar function on a finite-dimensional real inner
product space, the Fréchet derivative vanishes and the Laplacian is nonpositive. -/
theorem laplacian_nonpos_of_isLocalMax {u : E → ℝ} {x₀ : E}
    (hu : ContDiffAt ℝ 2 u x₀) (hmax : IsLocalMax u x₀) :
    fderiv ℝ u x₀ = 0 ∧ Δ u x₀ ≤ 0 :=
  ⟨hmax.fderiv_eq_zero, _root_.TauCeti.laplacian_nonpos_of_isLocalMax hu hmax⟩

/-- At an interior local minimum of a $C^2$ scalar function on a finite-dimensional real inner
product space, the Fréchet derivative vanishes and the Laplacian is nonnegative. -/
theorem laplacian_nonneg_of_isLocalMin {u : E → ℝ} {x₀ : E}
    (hu : ContDiffAt ℝ 2 u x₀) (hmin : IsLocalMin u x₀) :
    fderiv ℝ u x₀ = 0 ∧ 0 ≤ Δ u x₀ :=
  ⟨hmin.fderiv_eq_zero, _root_.TauCeti.laplacian_nonneg_of_isLocalMin hu hmin⟩

/-- If $u$ is continuous on $\overline{B}_L(c)$, $C^2$ on $B_L(c)$, vanishes on $\partial B_L(c)$,
and takes a positive value in $B_L(c)$, then $u$ attains its global maximum over $\overline{B}_L(c)$
at an interior point $x_0 \in B_L(c)$ where $u(x_0) > 0$, $Du(x_0) = 0$, and $\Delta u(x_0) \le 0$.
-/
theorem exists_interior_max_ball_of_zero_sphere {c : E} {L : ℝ}
    {u : E → ℝ} (hu_cont : ContinuousOn u (closedBall c L)) (hu_cd : ContDiffOn ℝ 2 u (ball c L))
    (hu_sph : ∀ x ∈ sphere c L, u x = 0) (hpos : ∃ x ∈ ball c L, 0 < u x) :
    ∃ x₀ ∈ ball c L,
      IsMaxOn u (closedBall c L) x₀ ∧ 0 < u x₀ ∧ fderiv ℝ u x₀ = 0 ∧ Δ u x₀ ≤ 0 := by
  obtain ⟨x₁, hx₁, hux₁⟩ := hpos
  obtain ⟨x₀, hx₀_cb, hx₀_max⟩ :=
    (isCompact_closedBall c L).exists_isMaxOn ⟨x₁, ball_subset_closedBall hx₁⟩ hu_cont
  have hpos₀ : 0 < u x₀ := hux₁.trans_le (isMaxOn_iff.mp hx₀_max x₁ (ball_subset_closedBall hx₁))
  have hx₀_ball : x₀ ∈ ball c L := by
    rcases eq_or_lt_of_le (mem_closedBall.mp hx₀_cb) with hdist | hlt
    · exact absurd (hu_sph x₀ (mem_sphere.mpr hdist)) hpos₀.ne'
    · exact mem_ball.mpr hlt
  have hloc : IsLocalMax u x₀ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀_ball) fun y hy ↦
      isMaxOn_iff.mp hx₀_max y (ball_subset_closedBall hy)
  obtain ⟨hf0, hΔ0⟩ :=
    laplacian_nonpos_of_isLocalMax (hu_cd.contDiffAt (isOpen_ball.mem_nhds hx₀_ball)) hloc
  exact ⟨x₀, hx₀_ball, hx₀_max, hpos₀, hf0, hΔ0⟩

/-- If $u$ is continuous on $\overline{B}_L(c)$, $C^2$ on $B_L(c)$, vanishes on $\partial B_L(c)$,
and takes a negative value in $B_L(c)$, then $u$ attains its global minimum over $\overline{B}_L(c)$
at an interior point $x_0 \in B_L(c)$ where $u(x_0) < 0$, $Du(x_0) = 0$, and $\Delta u(x_0) \ge 0$.
-/
theorem exists_interior_min_ball_of_zero_sphere {c : E} {L : ℝ}
    {u : E → ℝ} (hu_cont : ContinuousOn u (closedBall c L)) (hu_cd : ContDiffOn ℝ 2 u (ball c L))
    (hu_sph : ∀ x ∈ sphere c L, u x = 0) (hneg : ∃ x ∈ ball c L, u x < 0) :
    ∃ x₀ ∈ ball c L,
      IsMinOn u (closedBall c L) x₀ ∧ u x₀ < 0 ∧ fderiv ℝ u x₀ = 0 ∧ 0 ≤ Δ u x₀ := by
  obtain ⟨x₁, hx₁, hux₁⟩ := hneg
  obtain ⟨x₀, hx₀_ball, hx₀_max, hpos₀, hf0, hΔ0⟩ :=
    exists_interior_max_ball_of_zero_sphere hu_cont.neg hu_cd.neg
      (fun x hx ↦ by simp [hu_sph x hx]) ⟨x₁, hx₁, neg_pos.mpr hux₁⟩
  exact ⟨x₀, hx₀_ball, fun y hy ↦ neg_le_neg_iff.mp (isMaxOn_iff.mp hx₀_max y hy),
    neg_pos.mp hpos₀, by simpa only [fderiv_neg, neg_eq_zero] using hf0,
    by simpa only [laplacian_neg, Pi.neg_apply, neg_nonpos] using hΔ0⟩

end InteriorExtremum

/-! ### 2. Uniform interior $C^1$ estimate on balls from $L^\infty$ bounds on $u$ and $\Delta u$ -/

section InteriorC1

private lemma memLp_and_lpNorm_le_of_continuousOn_ball {n : ℕ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) {c : EuclideanSpace ℝ (Fin n)} {R M : ℝ}
    (hM : 0 ≤ M) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g (ball c R)) (hg_bdd : ∀ x ∈ ball c R, |g x| ≤ M) :
    MemLp g p (volume.restrict (ball c R)) ∧
      lpNorm g p (volume.restrict (ball c R)) ≤ volume.real (ball c R) ^ p.toReal⁻¹ * M := by
  let μ := volume.restrict (ball c R)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmeas : AEStronglyMeasurable g μ := hg_cont.aestronglyMeasurable measurableSet_ball
  have hae : ∀ᵐ x ∂μ, ‖g x‖ ≤ M := (ae_restrict_iff' measurableSet_ball).mpr
    (Filter.Eventually.of_forall fun x hx ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x hx)
  refine ⟨MemLp.of_bound hmeas M hae, ?_⟩
  have hfin : μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (inv_pos.mpr (ENNReal.toReal_pos hp0 hp_top)).le (measure_lt_top _ _).ne)
      ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin (eLpNorm_le_of_ae_bound hmeas hae)
  rwa [toReal_eLpNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hM, Measure.restrict_apply_univ, ← Measure.real_def] at hle

private lemma exists_cz_unit_ball (d : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {M₀ M_F : ℝ}, 0 ≤ M₀ → 0 ≤ M_F →
        ∀ {v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
          ContDiffOn ℝ 2 v (ball 0 1) →
          (∀ y ∈ ball 0 1, |v y| ≤ M₀) →
          (∀ y ∈ ball 0 1, |Δ v y| ≤ M_F) →
          lpNorm (fderiv ℝ v) p (volume.restrict (closedBall 0 (3 / 4))) ≤ A * (M₀ + M_F) ∧
          lpNorm (iteratedFDeriv ℝ 2 v) p (volume.restrict (closedBall 0 (3 / 4))) ≤
            A * (M₀ + M_F) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let Omega : Opens E := ⟨ball 0 1, isOpen_ball⟩
  let K : Set E := closedBall (0 : E) (3 / 4)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨C_cz, hC_cz, hcz⟩ := exists_lpNorm_add_fderiv_add_iteratedFDeriv_le_of_contDiffOn
    (p := p) (Omega := Omega) (Nat.succ_pos d) hp1 hp_top (isCompact_closedBall 0 (3 / 4))
    (closedBall_subset_ball (by norm_num)) (a := fun _ ↦ 1) continuousOn_const
    (fun x hx ↦ ⟨1, zero_lt_one, (uniformlyEllipticOn_const_one_one _).lower_bound hx⟩)
    (b := 0) (β := 0) aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
    (c := 0) (γ := 0) aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
  let V₁ : ℝ := volume.real (ball (0 : E) 1) ^ p.toReal⁻¹
  have hV₁_nn : 0 ≤ V₁ := Real.rpow_nonneg measureReal_nonneg _
  refine ⟨C_cz * V₁, mul_nonneg hC_cz hV₁_nn, fun {M₀ M_F} hM₀ hMF {v} hv_cd hv_b0 hv_bF ↦ ?_⟩
  obtain ⟨hv_lp, hv_norm⟩ := memLp_and_lpNorm_le_of_continuousOn_ball hp0 hp_top hM₀
    hv_cd.continuousOn hv_b0
  obtain ⟨hLv_lp, hLv_norm⟩ := memLp_and_lpNorm_le_of_continuousOn_ball hp0 hp_top hMF
    ((hv_cd.continuousOn_laplacian isOpen_ball).congr
      fun y _ ↦ nonDivergenceOp_one_zero_zero_eq_laplacian v y)
    fun y hy ↦ by rw [nonDivergenceOp_one_zero_zero_eq_laplacian]; exact hv_bF y hy
  have hcz_v := hcz hv_cd hv_lp hLv_lp
  have hrhs : C_cz * (lpNorm (nonDivergenceOp (fun _ ↦ 1) 0 0 v) p (volume.restrict Omega) +
      lpNorm v p (volume.restrict Omega)) ≤ C_cz * V₁ * (M₀ + M_F) :=
    (mul_le_mul_of_nonneg_left (add_le_add hLv_norm hv_norm) hC_cz).trans_eq (by ring)
  have h0 : 0 ≤ lpNorm v p (volume.restrict K) := lpNorm_nonneg
  have h1 : 0 ≤ lpNorm (fderiv ℝ v) p (volume.restrict K) := lpNorm_nonneg
  have h2 : 0 ≤ lpNorm (iteratedFDeriv ℝ 2 v) p (volume.restrict K) := lpNorm_nonneg
  exact ⟨by linarith, by linarith⟩

/-- **Uniform interior $C^1$ estimate on unit balls for the Euclidean Laplacian.**
For every $d \in \mathbb{N}$, there exists $C > 0$ depending only on $d$ such that every
$u \in C^2(B_1(x_0))$ with $|u| \le M_0$ and $|\Delta u| \le M_F$ on $B_1(x_0)$ satisfies
$\|Du(x_0)\| \le C (M_0 + M_F)$. -/
theorem exists_norm_fderiv_le_of_laplacian_bound_ball (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 1))) (M₀ M_F : ℝ),
        0 ≤ M₀ → 0 ≤ M_F →
        ∀ u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
          ContDiffOn ℝ 2 u (ball x₀ 1) →
          (∀ x ∈ ball x₀ 1, |u x| ≤ M₀) →
          (∀ x ∈ ball x₀ 1, |Δ u x| ≤ M_F) →
          ‖fderiv ℝ u x₀‖ ≤ C * (M₀ + M_F) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let p_nn : ℝ≥0 := 2 * (d + 1 : ℝ≥0)
  let p : ℝ≥0∞ := (p_nn : ℝ≥0∞)
  have hp_fin : (finrank ℝ E : ℝ≥0) < p_nn := by
    rw [finrank_euclideanSpace_fin]
    dsimp only [p_nn]; exact_mod_cast (by omega : d + 1 < 2 * (d + 1))
  have hp1 : 1 < p := by dsimp only [p, p_nn]; exact_mod_cast (by omega : 1 < 2 * (d + 1))
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_top : p ≠ ⊤ := ENNReal.coe_ne_top
  let K : Set E := closedBall 0 (3 / 4)
  obtain ⟨A_cz, hA_cz, hcz⟩ := exists_cz_unit_ball d hp1 hp_top
  let ω₁ : ℝ := volume.real (ball (0 : E) 1)
  let ω₁₂ : ℝ := volume.real (ball (0 : E) (1 / 2))
  have hω₁_pos : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hω₁₂_pos : 0 < ω₁₂ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  let K_m : ℝ := (finrank ℝ E : ℝ) * ω₁ * ((p_nn : ℝ) - 1) / ((p_nn : ℝ) - finrank ℝ E)
  let C_m : ℝ := 2 ^ (finrank ℝ E + 1) / ((finrank ℝ E : ℝ) * ω₁) *
    K_m ^ (1 - 1 / (p_nn : ℝ)) * (2 * (3 / 4 : ℝ)) ^ (1 - (finrank ℝ E : ℝ) / p_nn)
  have hKm_nn : 0 ≤ K_m := by
    have hlt : (finrank ℝ E : ℝ) < p_nn := by exact_mod_cast hp_fin
    have hgt1 : (1 : ℝ) ≤ finrank ℝ E := by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast Nat.succ_pos d
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have hCm_nn : 0 ≤ C_m := by positivity
  let V₁₂_inv : ℝ := (ω₁₂ ^ p.toReal⁻¹)⁻¹
  have hV₁₂_pos : 0 < ω₁₂ ^ p.toReal⁻¹ := Real.rpow_pos_of_pos hω₁₂_pos _
  let C_tot : ℝ := (V₁₂_inv + C_m) * A_cz + 1
  refine ⟨C_tot, by positivity, fun x₀ M₀ M_F hM₀ hMF u hu hb0 hbF ↦ ?_⟩
  let v : E → ℝ := fun y ↦ u (y + x₀)
  have hmap : MapsTo (fun y : E ↦ y + x₀) (ball 0 1) (ball x₀ 1) := fun y hy ↦ by
    simpa only [mem_ball, dist_add_self_left, dist_zero_right] using hy
  have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) :=
    hu.comp (contDiff_id.add contDiff_const).contDiffOn hmap
  obtain ⟨h1_le, h2_le⟩ := hcz hM₀ hMF hv_cd (fun y hy ↦ hb0 (y + x₀) (hmap hy))
    (fun y hy ↦ by rw [congrFun (laplacian_comp_add_right u x₀) y]; exact hbF (y + x₀) (hmap hy))
  have hg_cont : ContinuousOn (fderiv ℝ v) (ball 0 1) :=
    hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hsub12 : closedBall (0 : E) (1 / 2) ⊆ ball 0 (3 / 4) := closedBall_subset_ball (by norm_num)
  obtain ⟨y₀, hy₀_cb, hy₀_min⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_isMinOn
    ⟨0, mem_closedBall_self (by norm_num)⟩
    (hg_cont.mono (hsub12.trans (ball_subset_ball (by norm_num)))).norm
  have hy₀_bound : ‖fderiv ℝ v y₀‖ ≤ V₁₂_inv * (A_cz * (M₀ + M_F)) := by
    have hsub_K : ball (0 : E) (1 / 2) ⊆ K :=
      ball_subset_closedBall.trans (hsub12.trans ball_subset_closedBall)
    have hmem_K : MemLp (fderiv ℝ v) p (volume.restrict K) :=
      (hg_cont.mono (closedBall_subset_ball (by norm_num))).memLp_restrict_of_subset_isCompact
        (isCompact_closedBall 0 (3 / 4)) isClosed_closedBall.measurableSet Subset.rfl p
    have he1 : eLpNorm (fun _ : E ↦ ‖fderiv ℝ v y₀‖) p (volume.restrict (ball 0 (1 / 2))) ≤
        eLpNorm (fderiv ℝ v) p (volume.restrict (ball 0 (1 / 2))) :=
      eLpNorm_mono_eNorm_ae aestronglyMeasurable_const
        ((ae_restrict_iff' measurableSet_ball).mpr
          (Filter.Eventually.of_forall fun y hy ↦ by
            rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (norm_nonneg _)]
            exact isMinOn_iff.mp hy₀_min y (ball_subset_closedBall hy)))
    have hm := ENNReal.toReal_mono hmem_K.eLpNorm_ne_top
      (he1.trans (eLpNorm_mono_measure (fderiv ℝ v) (Measure.restrict_mono hsub_K le_rfl)))
    rw [eLpNorm_const' _ hp0 hp_top, one_div p.toReal, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg (norm_nonneg _), ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
      ← Measure.real_def, mul_comm, toReal_eLpNorm] at hm
    calc ‖fderiv ℝ v y₀‖
        = V₁₂_inv * (ω₁₂ ^ p.toReal⁻¹ * ‖fderiv ℝ v y₀‖) := by
          dsimp only [V₁₂_inv]; rw [inv_mul_cancel_left₀ hV₁₂_pos.ne']
      _ ≤ V₁₂_inv * (A_cz * (M₀ + M_F)) :=
          mul_le_mul_of_nonneg_left (hm.trans h1_le) (inv_nonneg.mpr hV₁₂_pos.le)
  have hg_cd1 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball 0 (3 / 4)) :=
    (hv_cd.fderiv_of_isOpen isOpen_ball (m := 1) le_rfl).mono (ball_subset_ball (by norm_num))
  have hmorrey := enorm_sub_le_of_mem_ball_of_finrank_lt (μ := volume) hg_cd1
    (mem_ball_self (by norm_num)) (hsub12 hy₀_cb) hp_fin
  have heLp_le : eLpNorm (fderiv ℝ (fderiv ℝ v)) p (volume.restrict (ball 0 (3 / 4))) ≤
      eLpNorm (iteratedFDeriv ℝ 2 v) p (volume.restrict K) := by
    refine (eLpNorm_congr_norm_ae
      ((hg_cd1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).aestronglyMeasurable
        measurableSet_ball)
      (((ContinuousOn.continuousOn_iteratedFDeriv hv_cd isOpen_ball le_rfl).mono
        (ball_subset_ball (by norm_num))).aestronglyMeasurable measurableSet_ball)
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one])).trans_le
      (eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl))
  have hK_mem : MemLp (iteratedFDeriv ℝ 2 v) p (volume.restrict K) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hv_cd isOpen_ball le_rfl).mono
      (closedBall_subset_ball (by norm_num))).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall 0 (3 / 4)) isClosed_closedBall.measurableSet Subset.rfl p
  have hsub_bound : ‖fderiv ℝ v 0 - fderiv ℝ v y₀‖ ≤ C_m * (A_cz * (M₀ + M_F)) := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_mem.eLpNorm_ne_top)
      (hmorrey.trans (by gcongr))
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCm_nn, toReal_eLpNorm] at hto
    exact hto.trans (mul_le_mul_of_nonneg_left h2_le hCm_nn)
  have hf0 : fderiv ℝ v 0 = fderiv ℝ u x₀ := by
    simpa only [v, zero_add] using (fderiv_comp_add_right x₀ (f := u) (x := (0 : E)))
  rw [← hf0]
  calc ‖fderiv ℝ v 0‖ ≤ ‖fderiv ℝ v 0 - fderiv ℝ v y₀‖ + ‖fderiv ℝ v y₀‖ := norm_le_norm_sub_add _ _
    _ ≤ C_m * (A_cz * (M₀ + M_F)) + V₁₂_inv * (A_cz * (M₀ + M_F)) :=
        add_le_add hsub_bound hy₀_bound
    _ ≤ C_tot * (M₀ + M_F) := by dsimp only [C_tot]; nlinarith

/-- **Uniform interior $C^1$ estimate on concentric balls $\overline{B}_{L-1}(0) \subset B_L(0)$.**
For every $d \in \mathbb{N}$, there exists $C > 0$ depending only on $d$ (independent of $L$) such
that for every $L > 1$ and $u \in C^2(B_L(0))$ with $|u| \le M_0$ and $|\Delta u| \le M_F$ on
$B_L(0)$, $\|Du(x)\| \le C (M_0 + M_F)$ holds for all $x \in \overline{B}_{L-1}(0)$. -/
theorem exists_norm_fderiv_le_closedBall_sub_one (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L M₀ M_F : ℝ}, 1 < L → 0 ≤ M₀ → 0 ≤ M_F →
        ∀ {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
          ContDiffOn ℝ 2 u (ball 0 L) →
          (∀ x ∈ ball 0 L, |u x| ≤ M₀) →
          (∀ x ∈ ball 0 L, |Δ u x| ≤ M_F) →
          ∀ x ∈ closedBall 0 (L - 1), ‖fderiv ℝ u x‖ ≤ C * (M₀ + M_F) := by
  obtain ⟨C, hC, hest⟩ := exists_norm_fderiv_le_of_laplacian_bound_ball d
  refine ⟨C, hC, fun {L M₀ M_F} hL hM₀ hMF {u} hu hb0 hbF x hx ↦ ?_⟩
  have hsub : ball x 1 ⊆ ball 0 L := fun y hy ↦ by
    rw [mem_ball] at hy ⊢; linarith [dist_triangle y x 0, mem_closedBall.mp hx]
  exact hest x _ _ hM₀ hMF _ (hu.mono hsub) (fun y hy ↦ hb0 y (hsub hy))
    (fun y hy ↦ hbF y (hsub hy))

end InteriorC1

/-! ### 3. Uniform interior $C^{2,\alpha}$ estimate on balls and concentric-ball patching -/

section InteriorC2Alpha

/-- **Uniform interior $C^{2,\alpha}$ estimate on unit balls for the Euclidean Laplacian.**
For every $d \in \mathbb{N}$ and $0 < \alpha < 1$, there exists $C > 0$ depending only on
$(d, \alpha)$ such that every $u \in C^2(B_1(x_0))$ with $|u| \le M_0$, $|\Delta u| \le M_F$, and
$[\Delta u]_{\alpha; B_1(x_0)} \le K_F$ satisfies $\|D^2 u(x)\| \le C (M_0 + M_F + K_F)$ and
$[D^2 u]_{\alpha; \overline{B}_{1/3}(x_0)} \le C (M_0 + M_F + K_F)$ on $\overline{B}_{1/3}(x_0)$. -/
theorem exists_interior_c2alpha_of_laplacian_holder_ball (d : ℕ) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 1))) (M₀ M_F K_F : ℝ),
        0 ≤ M₀ → 0 ≤ M_F → 0 ≤ K_F →
        ∀ u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
          ContDiffOn ℝ 2 u (ball x₀ 1) →
          (∀ x ∈ ball x₀ 1, |u x| ≤ M₀) →
          (∀ x ∈ ball x₀ 1, |Δ u x| ≤ M_F) →
          HolderOnWith K_F.toNNReal α (Δ u) (ball x₀ 1) →
          (∀ x ∈ closedBall x₀ (1 / 3),
            ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + M_F + K_F)) ∧
          HolderOnWith (C * (M₀ + M_F + K_F)).toNNReal α
            (iteratedFDeriv ℝ 2 u) (closedBall x₀ (1 / 3)) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let K : Set E := closedBall 0 (3 / 4)
  obtain ⟨A_cz, hA_cz, hcz⟩ := exists_cz_unit_ball d ENNReal.one_lt_two ENNReal.ofNat_ne_top
  obtain ⟨C_sch, hC_sch, hsch⟩ := exists_holderOnWith_iteratedFDeriv_two_of_laplacian
    (n := d) hα hα1
  let R_th : ℝ := 1 / 4
  let A_th : ℝ := R_th ^ (-(((d : ℝ) + 1) / 2 + α))
  have hA_nn : 0 ≤ A_th := by dsimp only [A_th, R_th]; positivity
  let C_hol : ℝ := C_sch * (1 + A_th * A_cz)
  have hChol_nn : 0 ≤ C_hol := by positivity
  let ε : ℝ := 1 / 12
  let C_sup : ℝ := 2 / ε ^ 2 + 3 * C_hol * ε ^ (α : ℝ)
  let C_tot : ℝ := max C_hol C_sup + 1
  refine ⟨C_tot, by positivity, fun x₀ M₀ M_F K_F hM₀ hMF hKF u hu hb0 hbF hHF ↦ ?_⟩
  let v : E → ℝ := fun y ↦ u (y + x₀)
  have hmap : MapsTo (fun y : E ↦ y + x₀) (ball 0 1) (ball x₀ 1) := fun y hy ↦ by
    simpa only [mem_ball, dist_add_self_left, dist_zero_right] using hy
  have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) :=
    hu.comp (contDiff_id.add contDiff_const).contDiffOn hmap
  have hv_b0 : ∀ y ∈ ball (0 : E) 1, |v y| ≤ M₀ := fun y hy ↦ hb0 (y + x₀) (hmap hy)
  have hv_Δ_eq : Δ v = fun y ↦ Δ u (y + x₀) := laplacian_comp_add_right u x₀
  obtain ⟨-, h2_le⟩ := hcz hM₀ hMF hv_cd hv_b0
    (fun y hy ↦ by rw [hv_Δ_eq]; exact hbF (y + x₀) (hmap hy))
  let S : Set E := closedBall 0 (1 / 2)
  have hth_sub_K : thickening R_th S ⊆ K := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := mem_thickening_iff.mp hy
    rw [mem_closedBall]; dsimp only [R_th] at hzy
    linarith [dist_triangle y z 0, mem_closedBall.mp hz]
  have hcth_sub : cthickening R_th S ⊆ ball 0 1 :=
    (cthickening_subset_thickening' (by norm_num : (0 : ℝ) < 3 / 8)
      (by dsimp only [R_th]; norm_num) S).trans fun y hy ↦ by
      obtain ⟨z, hz, hzy⟩ := mem_thickening_iff.mp hy
      rw [mem_ball]; linarith [dist_triangle y z 0, mem_closedBall.mp hz]
  have hHv_Δ : HolderOnWith K_F.toNNReal α (Δ v) (thickening R_th S) :=
    HolderOnWith.of_dist_le fun y hy z hz ↦ by
      rw [hv_Δ_eq]
      simpa only [dist_add_right] using hHF.dist_le
        (hmap (closedBall_subset_ball (by norm_num) (hth_sub_K hy)))
        (hmap (closedBall_subset_ball (by norm_num) (hth_sub_K hz)))
  have hsch_v := hsch isOpen_ball hv_cd isBounded_closedBall (by dsimp only [R_th]; norm_num)
    hcth_sub hHv_Δ
  have hK_mem2 : MemLp (iteratedFDeriv ℝ 2 v) 2 (volume.restrict K) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hv_cd isOpen_ball le_rfl).mono
      (closedBall_subset_ball (by norm_num))).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall 0 (3 / 4)) isClosed_closedBall.measurableSet Subset.rfl 2
  have hth_lp_le :
      (eLpNorm (iteratedFDeriv ℝ 2 v) 2 (volume.restrict (thickening R_th S))).toReal ≤
        A_cz * (M₀ + M_F) := by
    have hm := ENNReal.toReal_mono hK_mem2.eLpNorm_ne_top
      (eLpNorm_mono_measure (iteratedFDeriv ℝ 2 v) (Measure.restrict_mono hth_sub_K le_rfl))
    rw [toReal_eLpNorm] at hm
    exact hm.trans h2_le
  have hHv_S : HolderOnWith (C_hol * (M₀ + M_F + K_F)).toNNReal α (iteratedFDeriv ℝ 2 v) S := by
    refine hsch_v.mono_const ?_
    rw [Real.toNNReal_le_toNNReal_iff (mul_nonneg hChol_nn (by positivity)),
      Real.coe_toNNReal _ hKF]
    have hsum_le : M₀ + M_F ≤ M₀ + M_F + K_F := by linarith
    have hK_le : K_F ≤ M₀ + M_F + K_F := by linarith
    calc C_sch * (K_F + A_th *
            (eLpNorm (iteratedFDeriv ℝ 2 v) 2 (volume.restrict (thickening R_th S))).toReal)
        ≤ C_sch * (K_F + A_th * (A_cz * (M₀ + M_F))) := by gcongr
      _ ≤ C_sch * ((M₀ + M_F + K_F) + A_th * (A_cz * (M₀ + M_F + K_F))) := by gcongr
      _ = C_hol * (M₀ + M_F + K_F) := by dsimp only [C_hol]; ring
  have hshift2 : ∀ x : E, iteratedFDeriv ℝ 2 v (x - x₀) = iteratedFDeriv ℝ 2 u x := fun x ↦ by
    simpa only [v, sub_add_cancel] using
      congrFun (iteratedFDeriv_comp_add_right' 2 x₀ (f := u)) (x - x₀)
  refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [← hshift2 x]
    have hx' : x - x₀ ∈ closedBall (0 : E) (1 / 3) := by
      simpa only [mem_closedBall, dist_zero_right, ← dist_eq_norm] using hx
    have hsub_eps : closedBall (x - x₀) (2 * ε) ⊆ S := fun w hw ↦ by
      rw [mem_closedBall] at hw ⊢; dsimp only [ε] at hw
      linarith [dist_triangle w (x - x₀) 0, mem_closedBall.mp hx']
    have hinterp := hHv_S.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hv_cd
      (closedBall_subset_ball (by norm_num))
      (fun w hw ↦ by rw [Real.norm_eq_abs]; exact hv_b0 w (closedBall_subset_ball (by norm_num) hw))
      (by dsimp only [ε]; norm_num) hsub_eps
    rw [Real.coe_toNNReal _ (mul_nonneg hChol_nn (by positivity))] at hinterp
    have hle_sup : C_sup ≤ C_tot :=
      (le_max_right C_hol C_sup).trans (by dsimp only [C_tot]; linarith)
    calc ‖iteratedFDeriv ℝ 2 v (x - x₀)‖
        ≤ 2 * (M₀ + M_F + K_F) / ε ^ 2 + 3 * (C_hol * (M₀ + M_F + K_F)) * ε ^ (α : ℝ) :=
          hinterp.trans (by gcongr; linarith)
      _ = C_sup * (M₀ + M_F + K_F) := by dsimp only [C_sup]; ring
      _ ≤ C_tot * (M₀ + M_F + K_F) := mul_le_mul_of_nonneg_right hle_sup (by positivity)
  · rw [← hshift2 x, ← hshift2 y]
    have hx' : x - x₀ ∈ S := by
      simpa only [S, mem_closedBall, dist_zero_right, ← dist_eq_norm] using
        (mem_closedBall.mp hx).trans (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    have hy' : y - x₀ ∈ S := by
      simpa only [S, mem_closedBall, dist_zero_right, ← dist_eq_norm] using
        (mem_closedBall.mp hy).trans (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    have hd := hHv_S.dist_le hx' hy'
    rw [dist_sub_right] at hd
    refine hd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    rw [Real.coe_toNNReal _ (mul_nonneg hChol_nn (by positivity)),
      Real.coe_toNNReal _ (by positivity)]
    exact mul_le_mul_of_nonneg_right
      ((le_max_left C_hol C_sup).trans (by dsimp only [C_tot]; linarith)) (by positivity)

/-- **Uniform interior $C^{2,\alpha}$ estimate on $\overline{B}_{L-2}(0) \subset B_L(0)$.**
For every $d \in \mathbb{N}$ and $0 < \alpha < 1$, there exists $C' > 0$ depending only on
$(d, \alpha)$ (independent of $L$) such that for every $L > 2$ and $u \in C^2(B_L(0))$ with
$|u| \le M_0$ and $|\Delta u| \le M_F$ on $B_L(0)$ and $[\Delta u]_{\alpha; B_{L-1}(0)} \le K_F$,
both $\|D^2 u(x)\| \le C' (M_0 + M_F + K_F)$ and
$[D^2 u]_{\alpha; \overline{B}_{L-2}(0)} \le C' (M_0 + M_F + K_F)$ hold on $\overline{B}_{L-2}(0)$.
-/
theorem exists_c2alpha_closedBall_sub_two (d : ℕ) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {L M₀ M_F K_F : ℝ}, 2 < L → 0 ≤ M₀ → 0 ≤ M_F → 0 ≤ K_F →
        ∀ {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
          ContDiffOn ℝ 2 u (ball 0 L) →
          (∀ x ∈ ball 0 L, |u x| ≤ M₀) →
          (∀ x ∈ ball 0 L, |Δ u x| ≤ M_F) →
          HolderOnWith K_F.toNNReal α (Δ u) (ball 0 (L - 1)) →
          (∀ x ∈ closedBall 0 (L - 2),
            ‖iteratedFDeriv ℝ 2 u x‖ ≤ C' * (M₀ + M_F + K_F)) ∧
          HolderOnWith (C' * (M₀ + M_F + K_F)).toNNReal α
            (iteratedFDeriv ℝ 2 u) (closedBall 0 (L - 2)) := by
  obtain ⟨C, hC, hest⟩ := exists_interior_c2alpha_of_laplacian_holder_ball d hα hα1
  let C' : ℝ := C * (1 + 2 * (3 : ℝ) ^ (α : ℝ))
  have hCC' : C ≤ C' := by
    have h3 : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ (α : ℝ) := by positivity
    dsimp only [C']; nlinarith
  refine ⟨C', by positivity, fun {L M₀ M_F K_F} hL hM₀ hMF hKF {u} hu hb0 hbF hHF ↦ ?_⟩
  have hloc : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (L - 2),
      (∀ z ∈ closedBall x (1 / 3), ‖iteratedFDeriv ℝ 2 u z‖ ≤ C * (M₀ + M_F + K_F)) ∧
      HolderOnWith (C * (M₀ + M_F + K_F)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x (1 / 3)) := fun x hx ↦ by
    have hsub1 : ball x 1 ⊆ ball 0 (L - 1) := fun y hy ↦ by
      rw [mem_ball] at hy ⊢; linarith [dist_triangle y x 0, mem_closedBall.mp hx]
    have hsubL : ball x 1 ⊆ ball 0 L := hsub1.trans (ball_subset_ball (by linarith))
    exact hest x M₀ M_F K_F hM₀ hMF hKF u (hu.mono hsubL)
      (fun y hy ↦ hb0 y (hsubL hy)) (fun y hy ↦ hbF y (hsubL hy)) (hHF.mono hsub1)
  have hsup : ∀ x ∈ closedBall 0 (L - 2), ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + M_F + K_F) :=
    fun x hx ↦ (hloc x hx).1 x (mem_closedBall_self (by norm_num))
  refine ⟨fun x hx ↦ (hsup x hx).trans (mul_le_mul_of_nonneg_right hCC' (by positivity)), ?_⟩
  refine (HolderOnWith.of_dist_lt_of_dist_le
    (K := (C * (M₀ + M_F + K_F)).toNNReal) (D := (2 * C * (M₀ + M_F + K_F)).toNNReal)
    (δ := (1 / 3 : ℝ≥0)) (by norm_num)
    (fun x hx y _ hxy ↦ (hloc x hx).2.dist_le (mem_closedBall_self (by norm_num))
      (mem_closedBall.mpr (by rw [dist_comm]; exact_mod_cast hxy.le)))
    (fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact (dist_le_norm_add_norm _ _).trans (by linarith [hsup x hx, hsup y hy]))).mono_const ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), one_div,
    Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num), inv_inv]
  dsimp only [C']; exact le_of_eq (by ring)

end InteriorC2Alpha

/-! ### 4. Boundary $C^2$ extension and Schaefer existence on Euclidean balls -/

section SemilinearBallDirichlet

private lemma equicontinuous_of_lip_add_holder {X Y ι : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : ι → C(X, Y)} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {α : ℝ} (hα : 0 < α)
    (hdist : ∀ j x y, dist (f j x) (f j y) ≤ C₁ * dist x y + C₂ * dist x y ^ α) :
    Equicontinuous (fun j ↦ ⇑(f j)) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let D : ℝ := 2 * (C₁ + C₂ + 1)
  have hD : 0 < D := by positivity
  refine ⟨min (ε / D) ((ε / D) ^ α⁻¹),
    lt_min (div_pos hε hD) (Real.rpow_pos_of_pos (div_pos hε hD) _), fun y hy j ↦ ?_⟩
  rw [dist_comm] at hy
  have hy1 : dist x y ≤ ε / D := hy.le.trans (min_le_left _ _)
  have hy2 : dist x y ^ α ≤ ε / D :=
    (Real.rpow_le_rpow dist_nonneg (hy.le.trans (min_le_right _ _)) hα.le).trans_eq
      (by rw [← Real.rpow_mul (div_nonneg hε.le hD.le), inv_mul_cancel₀ hα.ne', Real.rpow_one])
  calc dist (f j x) (f j y) ≤ C₁ * dist x y + C₂ * dist x y ^ α := hdist j x y
    _ ≤ (C₁ + C₂) * (ε / D) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hy1 hC₁) (mul_le_mul_of_nonneg_left hy2 hC₂)
    _ < D * (ε / D) := mul_lt_mul_of_pos_right (by change C₁ + C₂ < 2 * (C₁ + C₂ + 1); linarith)
        (div_pos hε hD)
    _ = ε := mul_div_cancel₀ ε hD.ne'

/-- Every element of `DirichletC2AlphaSpace α isOpen_ball` (`0 < α`, `0 < L`) on an open ball in a
real normed space is $C^2$ up to the boundary, i.e., `ContDiffOn ℝ 2` on `closedBall c L`. -/
theorem DirichletC2AlphaSpace.contDiffOn_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ≥0} (hα : 0 < α) {c : E} {L : ℝ} (hL : 0 < L)
    (u : DirichletC2AlphaSpace α (isOpen_ball (x := c) (ε := L))) :
    ContDiffOn ℝ 2 (u : E → ℝ) (closedBall c L) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [show (u : E → ℝ) = fun _ ↦ u c from funext fun x ↦ congrArg u (Subsingleton.elim x c)]
    exact contDiffOn_const
  have hcl : closure (ball c L) = closedBall c L := closure_ball c hL.ne'
  let sB : Set (closedBall c L) := {x | x.val ∈ ball c L}
  have hsB : Dense sB := by
    rw [dense_iff_inter_open]
    rintro W hW ⟨x, hxW⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    have hxcl : x.val ∈ closure (ball c L) := by rw [hcl]; exact x.property
    obtain ⟨y, hyV, hyB⟩ := mem_closure_iff.mp hxcl V hV hxW
    exact ⟨⟨y, ball_subset_closedBall hyB⟩, hyV, hyB⟩
  have hH2_ball : HolderOnWith ‖u.hess‖₊ α (fderiv ℝ (fderiv ℝ (u : E → ℝ))) (ball c L) :=
    (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr u.holderOnWith_iteratedFDeriv_two
  obtain ⟨G₂, hG₂_hol, hG₂_eq⟩ :=
    (HolderOnWith.of_dist_le (s := sB)
      (f := fun x : closedBall c L ↦ fderiv ℝ (fderiv ℝ (u : E → ℝ)) x.val)
      fun _ hx _ hy ↦ hH2_ball.dist_le hx hy).extend_of_dense hsB
  have hLip1 : LipschitzOnWith ‖u‖₊ (fderiv ℝ (u : E → ℝ)) (ball c L) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun _ hy ↦ (u.hasFDerivAt_fderiv_of_mem hy).differentiableAt)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, u.fderiv_fderiv_eq hy]
        exact (u.hess.norm_apply_le ⟨y, hy⟩).trans u.norm_hess_le)
      (convex_ball c L)
  obtain ⟨G₁, hG₁_hol, hG₁_eq⟩ :=
    (HolderOnWith.of_dist_le (C := ‖u‖₊) (s := sB) (r := 1)
      (f := fun x : closedBall c L ↦ fderiv ℝ (u : E → ℝ) x.val) fun x hx y hy ↦ by
      rw [NNReal.coe_one, Real.rpow_one, Subtype.dist_eq]
      exact hLip1.dist_le_mul x.val hx y.val hy).extend_of_dense hsB
  let g₁ : E → (E →L[ℝ] ℝ) := extendZero (closedBall c L) G₁
  let g₂ : E → (E →L[ℝ] E →L[ℝ] ℝ) := extendZero (closedBall c L) G₂
  have hg₁_cont : ContinuousOn g₁ (closedBall c L) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hG₁_hol.continuous zero_lt_one).congr fun x ↦ (extendZero_of_mem G₁ x.property).symm
  have hg₂_cont : ContinuousOn g₂ (closedBall c L) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hG₂_hol.continuous hα).congr fun x ↦ (extendZero_of_mem G₂ x.property).symm
  have hg₁_ball : ∀ y ∈ ball c L, fderiv ℝ (u : E → ℝ) y = g₁ y := fun y hy ↦ by
    have hcb : y ∈ closedBall c L := ball_subset_closedBall hy
    rw [show g₁ y = G₁ ⟨y, hcb⟩ from extendZero_of_mem G₁ hcb]
    exact hG₁_eq (x := ⟨y, hcb⟩) hy
  have hg₂_ball : ∀ y ∈ ball c L, fderiv ℝ g₁ y = g₂ y := fun y hy ↦ by
    have hcb : y ∈ closedBall c L := ball_subset_closedBall hy
    have hev : g₁ =ᶠ[𝓝 y] fderiv ℝ (u : E → ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ (hg₁_ball z hz).symm
    rw [hev.fderiv_eq, show g₂ y = G₂ ⟨y, hcb⟩ from extendZero_of_mem G₂ hcb]
    exact hG₂_eq (x := ⟨y, hcb⟩) hy
  have hu_fdw : ∀ x ∈ closedBall c L, HasFDerivWithinAt (u : E → ℝ) (g₁ x) (closedBall c L) x := by
    intro x hx; rw [← hcl]
    exact hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun _ hy ↦ (u.hasFDerivAt_of_mem hy).differentiableAt.differentiableWithinAt)
      (convex_ball c L) isOpen_ball
      (fun y hy ↦ (u.continuousOn_closure y hy).mono subset_closure)
      (Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hg₁_ball y hy).symm)
        ((hg₁_cont x hx).mono ball_subset_closedBall))
  have hg₁_fdw : ∀ x ∈ closedBall c L, HasFDerivWithinAt g₁ (g₂ x) (closedBall c L) x := by
    intro x hx; rw [← hcl]
    exact hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy ↦ ((u.hasFDerivAt_fderiv_of_mem hy).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy)
          fun z hz ↦ (hg₁_ball z hz).symm)).differentiableAt.differentiableWithinAt)
      (convex_ball c L) isOpen_ball
      (fun y hy ↦ (hg₁_cont y (hcl ▸ hy)).mono ball_subset_closedBall)
      (Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hg₂_ball y hy).symm)
        ((hg₂_cont x hx).mono ball_subset_closedBall))
  have hud : UniqueDiffOn ℝ (closedBall c L) := uniqueDiffOn_convex (convex_closedBall c L)
    ⟨c, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hL)⟩
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderivWithin hud]
  refine ⟨fun x hx ↦ (hu_fdw x hx).differentiableWithinAt, by simp,
    ContDiffOn.congr ?_ fun x hx ↦ (hu_fdw x hx).fderivWithin (hud x hx)⟩
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderivWithin hud]
  refine ⟨fun x hx ↦ (hg₁_fdw x hx).differentiableWithinAt, by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  exact hg₂_cont.congr fun x hx ↦ (hg₁_fdw x hx).fderivWithin (hud x hx)

private lemma exists_ball_w2p_inverse {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {c : EuclideanSpace ℝ (Fin (d + 1))} {L : ℝ} (hL : 0 < L) :
    ∃ invL : Lp ℝ p (volume.restrict (ball c L)) →L[ℝ]
        DirichletW2p.ZeroTraceW2p volume ⟨ball c L, isOpen_ball⟩ p,
      ∀ u : DirichletW2p.ZeroTraceW2p volume ⟨ball c L, isOpen_ball⟩ p,
        invL (DirichletW2p.laplacianZeroTraceL (p := p) ⟨ball c L, isOpen_ball⟩ u) = u := by
  let Omega : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball c L, isOpen_ball⟩
  have hn : 0 < d + 1 := Nat.succ_pos d
  obtain ⟨C_w2p, -, hw2p⟩ := DirichletW2p.calderonZygmund_dirichlet_w2p_existsUnique_volume
    (p := p) (Omega := Omega) hn hp1 hp_top (isC11Domain_ball hn c hL)
    (a := fun _ ↦ 1) (b := 0) (c := 0) (lam := 1) (Lam := 1) (β := 0) (γ := 0)
    continuousOn_const (uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  let L₀ := DirichletW2p.laplacianZeroTraceL (p := p) Omega
  have hbij : Function.Bijective L₀ := ⟨fun u₁ u₂ h ↦ Subtype.ext (((hw2p (L₀ u₁)).1.unique
      ⟨DirichletW2p.mem_zeroTraceW2pSubmodule.mp u₁.property,
        (DirichletW2p.laplacianZeroTraceL_apply_ae Omega u₁).symm⟩
      ⟨DirichletW2p.mem_zeroTraceW2pSubmodule.mp u₂.property, by
        have hae2 := (DirichletW2p.laplacianZeroTraceL_apply_ae Omega u₂).symm
        change strongNonDivergenceOp (fun _ ↦ 1) 0 0 u₂.val =ᵐ[volume.restrict Omega] L₀ u₂ at hae2
        rwa [← h] at hae2⟩)),
    fun f ↦ by
      obtain ⟨u, ⟨hu_tr, hu_op⟩, -⟩ := (hw2p f).1
      exact ⟨⟨u, DirichletW2p.mem_zeroTraceW2pSubmodule.mpr hu_tr⟩,
        Lp.ext ((DirichletW2p.laplacianZeroTraceL_apply_ae Omega _).trans hu_op)⟩⟩
  let L_eq := LinearEquiv.ofBijective L₀.toLinearMap hbij
  refine ⟨L_eq.symm.toLinearMap.mkContinuous C_w2p fun f ↦ ?_, fun u ↦ L_eq.symm_apply_apply u⟩
  have happly : L₀ (L_eq.symm f) = f := L_eq.apply_symm_apply f
  have hae := (DirichletW2p.laplacianZeroTraceL_apply_ae Omega (L_eq.symm f)).symm
  change strongNonDivergenceOp (fun _ ↦ 1) 0 0 (L_eq.symm f).val =ᵐ[volume.restrict Omega]
    L₀ (L_eq.symm f) at hae
  rw [happly] at hae
  exact (hw2p f).2 (L_eq.symm f).val
    (DirichletW2p.mem_zeroTraceW2pSubmodule.mp (L_eq.symm f).property) hae

private lemma memLp_iteratedFDeriv_dirichletC2Alpha_ball {d : ℕ} {p : ℝ≥0∞} {α : ℝ≥0}
    {c : EuclideanSpace ℝ (Fin (d + 1))} {L : ℝ}
    (U : DirichletC2AlphaSpace α (isOpen_ball (x := c) (ε := L))) :
    ∀ k ≤ 2, MemLp (iteratedFDeriv ℝ k (U : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) p
      (volume.restrict (ball c L)) := by
  intro k hk
  have : IsFiniteMeasure (volume.restrict (ball c L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound ((ContinuousOn.continuousOn_iteratedFDeriv U.contDiffOn_two isOpen_ball
    (by exact_mod_cast hk)).aestronglyMeasurable measurableSet_ball) ‖U‖
    ((ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_))
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact U.abs_le_norm (subset_closure hx)
  · rw [norm_iteratedFDeriv_one]; exact U.norm_fderiv_le_norm hx
  · exact U.norm_iteratedFDeriv_two_le_norm hx

private def zeroTraceW2pToW1p0L {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
    DirichletW2p.ZeroTraceW2p volume Omega p →L[ℝ] W1p0 volume Omega p :=
  ContinuousLinearMap.codRestrict ((Wkp.firstOrderL 1).comp (Submodule.subtypeL _))
    (w1p0Submodule volume Omega p).toSubmodule fun u ↦ by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Wkp.firstOrderL_apply]
      exact DirichletW2p.mem_zeroTraceW2pSubmodule.mp u.property

private lemma zeroTraceW2pToW1p0L_value {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (W : DirichletW2p.ZeroTraceW2p volume Omega p) :
    W1p.value (zeroTraceW2pToW1p0L Omega W).val = Wkp.value 2 W.val := by
  rw [zeroTraceW2pToW1p0L, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Wkp.firstOrderL_apply,
    Wkp.value_firstOrder]

private lemma exists_w1p0_morrey_projection {d : ℕ} {p_nn : ℝ≥0}
    [Fact (1 ≤ (p_nn : ℝ≥0∞))]
    (hp_fin : (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ≥0) < p_nn)
    (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
    ∃ M_lin : W1p0 volume Omega (p_nn : ℝ≥0∞) →L[ℝ]
        HolderSpace (1 - finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) / p_nn)
          (EuclideanSpace ℝ (Fin (d + 1))) ℝ,
      ∀ w : W1p0 volume Omega (p_nn : ℝ≥0∞),
        (W1p.value w.val : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
          =ᵐ[volume.restrict Omega] M_lin w := by
  let p : ℝ≥0∞ := (p_nn : ℝ≥0∞)
  let extL : W1p0 volume Omega p →L[ℝ] W1p volume ⊤ p :=
    (w1p0Submodule volume ⊤ p).toSubmodule.subtypeL.comp (W1p0.extendByZeroL (le_top : Omega ≤ ⊤))
  refine ⟨(W1p.morreyEmbedding (mu := volume) hp_fin).comp extL, fun w ↦ ?_⟩
  have hmor := ae_restrict_of_ae (s := Omega)
    (W1p.value_ae_eq_morreyEmbedding (mu := volume) hp_fin (extL w))
  have hz : (W1p.value (extL w) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict Omega] W1p.value w.val := by
    change (W1p.value (W1p0.extendByZeroL le_top w : W1p volume ⊤ p) :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict Omega] W1p.value w.val
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ_restrict ℝ Omega.isOpen.nullMeasurableSet (subset_univ _)
      (W1p.value w.val)
  exact hz.symm.trans hmor

private lemma exists_ball_poisson_holder_solver {d : ℕ}
    {c : EuclideanSpace ℝ (Fin (d + 1))} {L : ℝ} (hL : 0 < L) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (α : ℝ≥0), p ≠ 0 ∧ p ≠ ⊤ ∧ 0 < α ∧ α < 1 ∧
      ∃ P_lin : Lp ℝ p (volume.restrict (ball c L)) →L[ℝ]
          HolderSpace α (EuclideanSpace ℝ (Fin (d + 1))) ℝ,
        ∀ (U : DirichletC2AlphaSpace α (isOpen_ball (x := c) (ε := L)))
          (f : Lp ℝ p (volume.restrict (ball c L))),
          (fun x ↦ Δ (U : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x)
            =ᵐ[volume.restrict (ball c L)] f →
          EqOn (U : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (P_lin f) (closedBall c L) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hn : 0 < d + 1 := Nat.succ_pos d
  let p_nn : ℝ≥0 := 2 * (d + 1 : ℝ≥0)
  let p : ℝ≥0∞ := (p_nn : ℝ≥0∞)
  have hp_fact : Fact (1 ≤ p) :=
    ⟨by dsimp only [p, p_nn]; exact_mod_cast (by omega : 1 ≤ 2 * (d + 1))⟩
  have hp1 : 1 < p := by dsimp only [p, p_nn]; exact_mod_cast (by omega : 1 < 2 * (d + 1))
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_top : p ≠ ⊤ := ENNReal.coe_ne_top
  have hp_fin : (finrank ℝ E : ℝ≥0) < p_nn := by
    rw [finrank_euclideanSpace_fin]
    dsimp only [p_nn]; exact_mod_cast (by omega : d + 1 < 2 * (d + 1))
  let α : ℝ≥0 := 1 - (finrank ℝ E : ℝ≥0) / p_nn
  have hα : 0 < α := tsub_pos_of_lt ((div_lt_one (zero_le.trans_lt hp_fin)).2 hp_fin)
  have hα1 : α < 1 := tsub_lt_self zero_lt_one
    (div_pos (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hn) (zero_le.trans_lt hp_fin))
  let Omega : Opens E := ⟨ball c L, isOpen_ball⟩
  obtain ⟨invL, hinvL⟩ := exists_ball_w2p_inverse hp1 hp_top hL
  obtain ⟨M_lin, hM_ae⟩ := exists_w1p0_morrey_projection hp_fin Omega
  let P_lin := M_lin.comp ((zeroTraceW2pToW1p0L Omega).comp invL)
  refine ⟨p, hp_fact, α, hp0, hp_top, hα, hα1, P_lin, fun U f hUf ↦ ?_⟩
  obtain ⟨w_u, hw_u⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := Omega)
    (p := p) 2 U.contDiffOn_two (memLp_iteratedFDeriv_dirichletC2Alpha_ball U)
  let W_u : DirichletW2p.ZeroTraceW2p volume Omega p :=
    ⟨w_u, DirichletW2p.mem_zeroTraceW2pSubmodule.mpr
      (W1p.mem_w1p0Submodule_of_continuousOn_closure hp_top isBounded_ball U.continuousOn_closure
        (fun _ hz ↦ U.eq_zero_of_mem_frontier hz) (by rw [Wkp.value_firstOrder]; exact hw_u))⟩
  have hL_Wu : DirichletW2p.laplacianZeroTraceL (p := p) Omega W_u = f := Lp.ext (by
    filter_upwards [DirichletW2p.laplacianZeroTraceL_apply_ae Omega W_u,
      strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn (fun _ ↦ 1) 0 0 w_u
        U.contDiffOn_two hw_u, hUf] with x h1 h2 h3
    rw [h1, h2, nonDivergenceOp_one_zero_zero_eq_laplacian, h3])
  have hWu_eq : W_u = invL f := by rw [← hL_Wu, hinvL]
  have hae_UP : (U : E → ℝ) =ᵐ[volume.restrict (ball c L)] P_lin f := by
    refine hw_u.symm.trans ?_
    rw [congrArg (fun z : DirichletW2p.ZeroTraceW2p volume Omega p ↦ Wkp.value 2 z.val) hWu_eq,
      ← zeroTraceW2pToW1p0L_value Omega (invL f)]
    exact hM_ae (zeroTraceW2pToW1p0L Omega (invL f))
  have hcl : closure (ball c L) = closedBall c L := closure_ball c hL.ne'
  have hU_cont : ContinuousOn (U : E → ℝ) (closedBall c L) := hcl ▸ U.continuousOn_closure
  have hP_cont : ContinuousOn (P_lin f) (closedBall c L) := (P_lin f).continuous.continuousOn
  exact (Measure.eqOn_open_of_ae_eq hae_UP isOpen_ball (hU_cont.mono ball_subset_closedBall)
    (hP_cont.mono ball_subset_closedBall)).of_subset_closure hU_cont hP_cont
    ball_subset_closedBall hcl.ge

/-- **Unconditional Schaefer existence for semilinear Dirichlet systems on Euclidean balls.**
Let $B_L(c) \subset \mathbb{R}^{d+1}$ ($L > 0$) and let
$F : \mathbb{R}^{d+1} \times \mathbb{R}^m \to \mathbb{R}^m$ be locally Lipschitz on
$\overline{B}_L(c) \times \overline{B}_R(0)$ for every $R \ge 0$. Suppose every classical solution
$u \in C^2(\overline{B}_L(c); \mathbb{R}^m)$ of $\Delta u_i = \theta F(x, u)_i$ in $B_L(c)$ with
$u = 0$ on $\partial B_L(c)$ ($\theta \in [0, 1]$) satisfies $\|u(x)\| \le R_0$ ($R_0 \ge 0$).
Then there exists $u \in C^2(\overline{B}_L(c); \mathbb{R}^m)$ vanishing on $\partial B_L(c)$,
solving $\Delta u_i = F(x, u)_i$ in $B_L(c)$, and satisfying $\|u(x)\| \le R_0$ on
$\overline{B}_L(c)$. -/
theorem exists_semilinear_ballDirichlet_solution {d m : ℕ}
    {c : EuclideanSpace ℝ (Fin (d + 1))} {L R₀ : ℝ} (hL : 0 < L) (hR₀ : 0 ≤ R₀)
    {F : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_lip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
      LipschitzOnWith K (Function.uncurry F)
        (closedBall c L ×ˢ closedBall (0 : Fin m → ℝ) R))
    (hapriori : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ∀ u : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ),
        ContDiffOn ℝ 2 u (closedBall c L) →
        (∀ x ∈ sphere c L, u x = 0) →
        (∀ x ∈ ball c L, ∀ i : Fin m, Δ (fun y ↦ u y i) x = θ * F x (u x) i) →
        ∀ x ∈ closedBall c L, ‖u x‖ ≤ R₀) :
    ∃ u : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ),
      ContDiffOn ℝ 2 u (closedBall c L) ∧
      (∀ x ∈ sphere c L, u x = 0) ∧
      (∀ x ∈ ball c L, ∀ i : Fin m, Δ (fun y ↦ u y i) x = F x (u x) i) ∧
      (∀ x ∈ closedBall c L, ‖u x‖ ≤ R₀) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hfr : frontier (ball c L) = sphere c L := frontier_ball c hL.ne'
  obtain ⟨p, _, α, hp0, hp_top, hα, hα1, P_lin, hP_ident⟩ := exists_ball_poisson_holder_solver hL
  let X := C(closedBall c L, Fin m → ℝ)
  let raw_rhs : X → Fin m → E → ℝ := fun v i ↦ extendZero (closedBall c L) fun x ↦ F x.val (v x) i
  have hraw_lip_bdd : ∀ (R : ℝ) (hR : 0 ≤ R),
      ∃ (K_R : ℝ≥0) (M_R : ℝ), 0 ≤ M_R ∧
        LipschitzOnWith K_R (Function.uncurry F) (closedBall c L ×ˢ closedBall 0 R) ∧
        ∀ v : X, ‖v‖ ≤ R → ∀ i : Fin m,
          ContinuousOn (raw_rhs v i) (closedBall c L) ∧
          ∀ x ∈ closedBall c L, |raw_rhs v i x| ≤ M_R := by
    intro R hR
    obtain ⟨K_R, hKR⟩ := hF_lip R hR
    refine ⟨K_R, ‖F c 0‖ + K_R * (L + R), by positivity, hKR, fun v hv i ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_apply i).comp
        (hKR.continuousOn.comp_continuous (continuous_subtypeVal.prodMk v.continuous) fun x ↦
          ⟨x.property, mem_closedBall_zero_iff.mpr ((v.norm_coe_le_norm x).trans hv)⟩)).congr
        fun x ↦ (extendZero_of_mem _ x.property).symm
    · rw [show raw_rhs v i x = F x (v ⟨x, hx⟩) i from extendZero_of_mem _ hx, ← Real.norm_eq_abs]
      refine (norm_le_pi_norm (F x (v ⟨x, hx⟩)) i).trans ?_
      have hd := hKR.dist_le_mul (x, v ⟨x, hx⟩)
        ⟨hx, mem_closedBall_zero_iff.mpr ((v.norm_coe_le_norm ⟨x, hx⟩).trans hv)⟩
        (c, 0) ⟨mem_closedBall_self hL.le, mem_closedBall_self hR⟩
      have hdp : dist (x, v ⟨x, hx⟩) (c, (0 : Fin m → ℝ)) ≤ L + R := by
        rw [Prod.dist_eq, max_le_iff]
        exact ⟨(mem_closedBall.mp hx).trans (by linarith),
          (dist_zero_right _).trans_le (((v.norm_coe_le_norm _).trans hv).trans (by linarith))⟩
      calc ‖F x (v ⟨x, hx⟩)‖ ≤ ‖F c 0‖ + dist (F x (v ⟨x, hx⟩)) (F c 0) := by
            rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
        _ ≤ ‖F c 0‖ + K_R * (L + R) :=
            add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left hdp K_R.coe_nonneg))
  have hg_mem : ∀ (v : X) (i : Fin m), MemLp (raw_rhs v i) p (volume.restrict (ball c L)) :=
    fun v i ↦ by
      obtain ⟨_, M_R, hMR, _, hspec⟩ := hraw_lip_bdd ‖v‖ (norm_nonneg v)
      obtain ⟨hc, hb⟩ := hspec v le_rfl i
      exact (memLp_and_lpNorm_le_of_continuousOn_ball hp0 hp_top hMR
        (hc.mono ball_subset_closedBall) fun x hx ↦ hb x (ball_subset_closedBall hx)).1
  let g_lp : X → Fin m → Lp ℝ p (volume.restrict (ball c L)) :=
    fun v i ↦ (hg_mem v i).toLp (raw_rhs v i)
  let T : X → X := fun v ↦ ⟨fun x i ↦ P_lin (g_lp v i) x.val,
    continuous_pi fun i ↦ (P_lin (g_lp v i)).continuous.comp continuous_subtypeVal⟩
  have hT_cont : Continuous T := by
    rw [continuous_iff_continuousAt]; intro v₀
    let R := ‖v₀‖ + 1
    have hR_nn : 0 ≤ R := by positivity
    obtain ⟨K_R, _, -, hKR, hspec_R⟩ := hraw_lip_bdd R hR_nn
    let V_L : ℝ := volume.real (ball c L) ^ p.toReal⁻¹
    have hVL_nn : 0 ≤ V_L := Real.rpow_nonneg measureReal_nonneg _
    have hg_cont : ∀ i : Fin m, ContinuousAt (fun v : X ↦ g_lp v i) v₀ := fun i ↦ by
      rw [Metric.continuousAt_iff]; intro ε hε
      let C_lip : ℝ := V_L * K_R + 1
      have hClip : 0 < C_lip := by positivity
      refine ⟨min 1 (ε / C_lip), lt_min zero_lt_one (div_pos hε hClip), fun v hv ↦ ?_⟩
      have hvR : ‖v‖ ≤ R := by
        have hd : ‖v - v₀‖ < 1 := by simpa only [dist_eq_norm] using hv.trans_le (min_le_left _ _)
        linarith [norm_sub_norm_le v v₀]
      have hv₀R : ‖v₀‖ ≤ R := by dsimp only [R]; linarith
      have hdiff : ∀ x ∈ ball c L, |raw_rhs v i x - raw_rhs v₀ i x| ≤ K_R * dist v v₀ := by
        intro x hx; have hcb := ball_subset_closedBall hx
        rw [show raw_rhs v i x = F x (v ⟨x, hcb⟩) i from extendZero_of_mem _ hcb,
          show raw_rhs v₀ i x = F x (v₀ ⟨x, hcb⟩) i from extendZero_of_mem _ hcb,
          ← Real.norm_eq_abs, ← Pi.sub_apply]
        refine (norm_le_pi_norm _ i).trans ?_
        rw [← dist_eq_norm]
        refine (hKR.dist_le_mul (x, v ⟨x, hcb⟩)
          ⟨hcb, mem_closedBall_zero_iff.mpr ((v.norm_coe_le_norm _).trans hvR)⟩
          (x, v₀ ⟨x, hcb⟩)
          ⟨hcb, mem_closedBall_zero_iff.mpr ((v₀.norm_coe_le_norm _).trans hv₀R)⟩).trans ?_
        gcongr; rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact ContinuousMap.dist_apply_le_dist (⟨x, hcb⟩ : closedBall c L)
      obtain ⟨_, hlp_le⟩ := memLp_and_lpNorm_le_of_continuousOn_ball hp0 hp_top
        (mul_nonneg K_R.coe_nonneg dist_nonneg)
        (((hspec_R v hvR i).1.sub (hspec_R v₀ hv₀R i).1).mono ball_subset_closedBall) hdiff
      rw [dist_eq_norm, Lp.norm_def]
      have hcongr : eLpNorm (g_lp v i - g_lp v₀ i) p (volume.restrict (ball c L)) =
          eLpNorm (raw_rhs v i - raw_rhs v₀ i) p (volume.restrict (ball c L)) :=
        eLpNorm_congr_ae (by
          filter_upwards [Lp.coeFn_sub (g_lp v i) (g_lp v₀ i), (hg_mem v i).coeFn_toLp,
            (hg_mem v₀ i).coeFn_toLp] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply])
      rw [hcongr, toReal_eLpNorm]
      calc lpNorm (raw_rhs v i - raw_rhs v₀ i) p (volume.restrict (ball c L))
          ≤ C_lip * dist v v₀ :=
            hlp_le.trans (by dsimp only [C_lip]; nlinarith [dist_nonneg (x := v) (y := v₀)])
        _ < C_lip * (ε / C_lip) := mul_lt_mul_of_pos_left (hv.trans_le (min_le_right _ _)) hClip
        _ = ε := mul_div_cancel₀ ε hClip.ne'
    rw [Metric.continuousAt_iff']; intro ε hε
    filter_upwards [Filter.eventually_all.mpr fun i ↦
      Metric.tendsto_nhds.mp ((P_lin.continuous.tendsto _).comp (hg_cont i)) ε hε] with v hv
    rw [ContinuousMap.dist_lt_iff hε]; intro x
    rw [dist_pi_lt_iff hε]; intro i; rw [dist_eq_norm]
    have hv_norm : ‖P_lin (g_lp v i) - P_lin (g_lp v₀ i)‖ < ε := by
      simpa only [Function.comp_apply, dist_eq_norm] using hv i
    change ‖(P_lin (g_lp v i) - P_lin (g_lp v₀ i)) x.val‖ < ε
    exact ((P_lin (g_lp v i) - P_lin (g_lp v₀ i)).norm_apply_le x.val).trans_lt hv_norm
  obtain ⟨_, M_B, hMB, _, hspec_B⟩ := hraw_lip_bdd (R₀ + 1) (by positivity)
  let B_hol : ℝ := ‖P_lin‖ * (volume.real (ball c L) ^ p.toReal⁻¹ * M_B)
  have hBhol_nn : 0 ≤ B_hol := by positivity
  have hP_norm_le : ∀ (v : closedBall (0 : X) (R₀ + 1)) (i : Fin m),
      ‖P_lin (g_lp v.val i)‖ ≤ B_hol := fun v i ↦ by
    obtain ⟨hc, hb⟩ := hspec_B v.val (mem_closedBall_zero_iff.mp v.property) i
    obtain ⟨_, hlp_le⟩ := memLp_and_lpNorm_le_of_continuousOn_ball hp0 hp_top hMB
      (hc.mono ball_subset_closedBall) fun x hx ↦ hb x (ball_subset_closedBall hx)
    have hg_norm : ‖g_lp v.val i‖ ≤ volume.real (ball c L) ^ p.toReal⁻¹ * M_B := by
      rw [Lp.norm_def]
      exact (congrArg ENNReal.toReal (eLpNorm_congr_ae (hg_mem v.val i).coeFn_toLp)).trans_le hlp_le
    exact (P_lin.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg_norm (norm_nonneg P_lin))
  let fam : closedBall (0 : X) (R₀ + 1) → X := fun v ↦ T v.val
  have hK_cpt : IsCompact (closure (range fam)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (equicontinuous_of_lip_add_holder le_rfl hBhol_nn (NNReal.coe_pos.mpr hα) fun v x y ↦ by
        rw [zero_mul, zero_add, dist_pi_le_iff (by positivity)]; intro i
        exact ((P_lin (g_lp v.val i)).holderWith_nnnorm.dist_le x.val y.val).trans
          (mul_le_mul_of_nonneg_right (hP_norm_le v i) (Real.rpow_nonneg dist_nonneg _)))
      fun x ↦ ⟨closedBall 0 B_hol, isCompact_closedBall 0 B_hol, fun v ↦ by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hBhol_nn]; intro i
        exact ((P_lin (g_lp v.val i)).norm_apply_le x.val).trans (hP_norm_le v i)⟩
  have hboot : ∀ (v : X) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → v = θ • T v →
      ∃ u : E → (Fin m → ℝ),
        (∀ x : closedBall c L, u x.val = v x) ∧ ContDiffOn ℝ 2 u (closedBall c L) ∧
        (∀ x ∈ sphere c L, u x = 0) ∧
        (∀ x ∈ ball c L, ∀ i : Fin m, Δ (fun y ↦ u y i) x = θ * F x (u x) i) := by
    intro v θ hθ0 hθ1 hv_eq
    obtain ⟨K_v, M_v, _, hKv, hspec_v⟩ := hraw_lip_bdd ‖v‖ (norm_nonneg v)
    let C_v : ℝ≥0 := Finset.univ.sup fun i : Fin m ↦ ‖P_lin (θ • g_lp v i)‖₊
    have hv_apply : ∀ (x : closedBall c L) (i : Fin m), v x i = P_lin (θ • g_lp v i) x.val :=
      fun x i ↦ by
        have hx_eq := congrArg (fun w : X ↦ w x i) hv_eq
        change v x i = θ * P_lin (g_lp v i) x.val at hx_eq
        rw [hx_eq, map_smul, HolderSpace.smul_apply, smul_eq_mul]
    have hv_hol : ∀ x y : closedBall c L, dist (v x) (v y) ≤ C_v * dist x y ^ (α : ℝ) := by
      intro x y; rw [dist_pi_le_iff (by positivity)]; intro i
      rw [hv_apply x i, hv_apply y i]
      refine ((P_lin (θ • g_lp v i)).holderWith_nnnorm.dist_le x.val y.val).trans ?_
      rw [Subtype.dist_eq]; gcongr
      exact_mod_cast Finset.le_sup (f := fun j : Fin m ↦ ‖P_lin (θ • g_lp v j)‖₊)
        (Finset.mem_univ i)
    have hU_ex : ∀ i : Fin m, ∃ U : DirichletC2AlphaSpace α (isOpen_ball (x := c) (ε := L)),
        (∀ x : closedBall c L, U x.val = v x i) ∧
        (∀ x (hx : x ∈ ball c L),
          Δ (U : E → ℝ) x = θ * F x (v ⟨x, ball_subset_closedBall hx⟩) i) := by
      intro i
      let rhs_i : E → ℝ := fun x ↦ θ * raw_rhs v i x
      have hrhs_bdd : ∀ x ∈ ball c L, ‖rhs_i x‖ ≤ M_v := fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans
          ((hspec_v v le_rfl i).2 x (ball_subset_closedBall hx))
      let D_L : ℝ≥0 := ((2 * L) ^ (1 - (α : ℝ))).toNNReal
      have hrhs_hol : HolderOnWith (K_v * max D_L C_v) α rhs_i (ball c L) := by
        refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        have hxcb := ball_subset_closedBall hx
        have hycb := ball_subset_closedBall hy
        have hdiff : rhs_i x - rhs_i y = θ * (F x (v ⟨x, hxcb⟩) i - F y (v ⟨y, hycb⟩) i) := by
          dsimp only [rhs_i, raw_rhs]
          rw [extendZero_of_mem _ hxcb, extendZero_of_mem _ hycb]; ring
        rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg hθ0]
        refine (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans ?_
        have hfl1 : |F x (v ⟨x, hxcb⟩) i - F y (v ⟨y, hycb⟩) i| ≤
            dist (F x (v ⟨x, hxcb⟩)) (F y (v ⟨y, hycb⟩)) := by
          rw [← Real.norm_eq_abs, ← Pi.sub_apply, dist_eq_norm]; exact norm_le_pi_norm _ i
        refine (hfl1.trans (hKv.dist_le_mul
          (x, v ⟨x, hxcb⟩) ⟨hxcb, mem_closedBall_zero_iff.mpr (v.norm_coe_le_norm _)⟩
          (y, v ⟨y, hycb⟩) ⟨hycb, mem_closedBall_zero_iff.mpr (v.norm_coe_le_norm _)⟩)).trans ?_
        rw [Prod.dist_eq]
        have hd_xy : dist x y ≤ (D_L : ℝ) * dist x y ^ (α : ℝ) := by
          by_cases hd0 : dist x y = 0
          · rw [hd0, Real.zero_rpow (NNReal.coe_ne_zero.mpr hα.ne'), mul_zero]
          · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
            have hd_2L : dist x y ≤ 2 * L := by
              linarith [dist_triangle_right x y c, mem_ball.mp hx, mem_ball.mp hy]
            have h1α : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hα1.le)
            calc dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
                  rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
              _ ≤ (2 * L) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) :=
                  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hd_2L h1α)
                    (Real.rpow_nonneg dist_nonneg _)
              _ = (D_L : ℝ) * dist x y ^ (α : ℝ) := by
                  dsimp only [D_L]; rw [Real.coe_toNNReal _ (by positivity)]
        calc (K_v : ℝ) * max (dist x y) (dist (v ⟨x, hxcb⟩) (v ⟨y, hycb⟩))
            ≤ (K_v : ℝ) * ((max D_L C_v : ℝ≥0) * dist x y ^ (α : ℝ)) := by
              gcongr
              rw [NNReal.coe_max, max_mul_of_nonneg _ _ (Real.rpow_nonneg dist_nonneg _)]
              exact max_le_max hd_xy (hv_hol ⟨x, hxcb⟩ ⟨y, hycb⟩)
          _ = ((K_v * max D_L C_v : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
      obtain ⟨U, hU_Δ⟩ := exists_dirichlet_laplacian_solution hα hα1
        (isC2AlphaDomain_ball (Nat.succ_pos d) c hL hα1.le)
        (holderSpaceOfHolderOnWith hα rhs_i hrhs_bdd hrhs_hol)
      have heq_cb := hP_ident U (θ • g_lp v i) (by
        filter_upwards [Lp.coeFn_smul θ (g_lp v i), (hg_mem v i).coeFn_toLp,
          ae_restrict_mem measurableSet_ball] with x h1 h2 hx
        rw [hU_Δ ⟨x, hx⟩, holderSpaceOfHolderOnWith_apply, h1, Pi.smul_apply, smul_eq_mul, h2])
      refine ⟨U, fun x ↦ (heq_cb x.property).trans (hv_apply x i).symm, fun x hx ↦ ?_⟩
      rw [hU_Δ ⟨x, hx⟩, holderSpaceOfHolderOnWith_apply]
      dsimp only [rhs_i, raw_rhs]; rw [extendZero_of_mem _ (ball_subset_closedBall hx)]
    choose U hU_val hU_pde using hU_ex
    refine ⟨fun x i ↦ U i x, fun x ↦ funext fun i ↦ hU_val i x,
      contDiffOn_pi.mpr fun i ↦ (U i).contDiffOn_closedBall hα hL,
      fun x hx ↦ funext fun i ↦ (U i).eq_zero_of_mem_frontier (hfr.symm ▸ hx), fun x hx i ↦ ?_⟩
    have hv_eq_U : v ⟨x, ball_subset_closedBall hx⟩ = fun j ↦ U j x :=
      funext fun j ↦ (hU_val j ⟨x, ball_subset_closedBall hx⟩).symm
    rw [hU_pde i x hx, hv_eq_U]
  have hS : SchaeferBounded T R₀ := fun v θ hθ0 hθ1 hv_eq ↦ by
    obtain ⟨u, hu_val, hu_cd, hu_sph, hu_pde⟩ := hboot v θ hθ0 hθ1 hv_eq
    exact (ContinuousMap.norm_le _ hR₀).mpr fun x ↦
      hu_val x ▸ hapriori θ hθ0 hθ1 u hu_cd hu_sph hu_pde x.val x.property
  obtain ⟨v_fp, hv_mem, hv_fp⟩ := exists_fixed_point_of_schaeferBounded hR₀ hS hT_cont hK_cpt
    fun v hv ↦ subset_closure ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨u, hu_val, hu_cd, hu_sph, hu_pde⟩ :=
    hboot v_fp 1 zero_le_one le_rfl (by rw [one_smul, hv_fp])
  refine ⟨u, hu_cd, hu_sph, fun x hx i ↦ by simpa only [one_mul] using hu_pde x hx i, fun x hx ↦ ?_⟩
  rw [show u x = v_fp ⟨x, hx⟩ from hu_val ⟨x, hx⟩]
  exact (v_fp.norm_coe_le_norm ⟨x, hx⟩).trans (mem_closedBall_zero_iff.mp hv_mem)

/-- Specialization of `exists_semilinear_ballDirichlet_solution` to $C^1$ nonlinearities
$F \in C^1(\mathbb{R}^{d+1} \times \mathbb{R}^m; \mathbb{R}^m)$. -/
theorem exists_semilinear_ballDirichlet_solution_of_contDiff {d m : ℕ}
    {c : EuclideanSpace ℝ (Fin (d + 1))} {L R₀ : ℝ} (hL : 0 < L) (hR₀ : 0 ≤ R₀)
    {F : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hapriori : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ∀ u : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ),
        ContDiffOn ℝ 2 u (closedBall c L) →
        (∀ x ∈ sphere c L, u x = 0) →
        (∀ x ∈ ball c L, ∀ i : Fin m, Δ (fun y ↦ u y i) x = θ * F x (u x) i) →
        ∀ x ∈ closedBall c L, ‖u x‖ ≤ R₀) :
    ∃ u : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ),
      ContDiffOn ℝ 2 u (closedBall c L) ∧
      (∀ x ∈ sphere c L, u x = 0) ∧
      (∀ x ∈ ball c L, ∀ i : Fin m, Δ (fun y ↦ u y i) x = F x (u x) i) ∧
      (∀ x ∈ closedBall c L, ‖u x‖ ≤ R₀) := by
  refine exists_semilinear_ballDirichlet_solution hL hR₀ (fun R _ ↦ ?_) hapriori
  obtain ⟨M, hM⟩ := ((isCompact_closedBall c L).prod
    (isCompact_closedBall (0 : Fin m → ℝ) R)).exists_bound_of_continuousOn
    (hF.continuous_fderiv one_ne_zero).norm.continuousOn
  refine ⟨M.toNNReal, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun p _ ↦ hF.differentiable one_ne_zero p) (fun p hp ↦ ?_)
    ((convex_closedBall c L).prod (convex_closedBall 0 R))⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  have hMp : ‖fderiv ℝ (Function.uncurry F) p‖ ≤ M := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM p hp
  exact hMp.trans (Real.le_coe_toNNReal M)

end SemilinearBallDirichlet

/-! ### 5. Exhausting-ball $C^2(\mathbb{R}^{d+1}; \mathbb{R}^m)$ diagonal compactness -/

section ExhaustingBalls

private abbrev JetSpace (d m : ℕ) :=
  Fin m → ℝ × (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)

private def jetOnBall {d m : ℕ} {L : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hu_cd : ∀ k, ContDiffOn ℝ 2 (u k) (ball 0 (L k))) (N k : ℕ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((N : ℝ) + 1), JetSpace d m) :=
  if hk : (N : ℝ) + 3 < L k then
    ⟨fun x i ↦ (u k x.val i, fderiv ℝ (fun y ↦ u k y i) x.val,
        fderiv ℝ (fderiv ℝ (fun y ↦ u k y i)) x.val), by
      have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((N : ℝ) + 1) ⊆ ball 0 (L k) :=
        fun x hx ↦ by rw [mem_ball]; linarith [mem_closedBall.mp hx]
      refine continuous_pi fun i ↦ ?_
      have hcd := contDiffOn_pi.mp (hu_cd k) i
      exact ((hcd.continuousOn.mono hsub).comp_continuous continuous_subtypeVal
        Subtype.prop).prodMk
        ((((hcd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hsub).comp_continuous
          continuous_subtypeVal Subtype.prop).prodMk
          ((((hcd.fderiv_of_isOpen isOpen_ball (m := 1) le_rfl).continuousOn_fderiv_of_isOpen
            isOpen_ball le_rfl).mono hsub).comp_continuous continuous_subtypeVal Subtype.prop))⟩
  else 0

private lemma jetOnBall_of_lt {d m : ℕ} {L : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hu_cd : ∀ k, ContDiffOn ℝ 2 (u k) (ball 0 (L k))) {N k : ℕ} (hk : (N : ℝ) + 3 < L k)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((N : ℝ) + 1)) (i : Fin m) :
    jetOnBall hu_cd N k x i =
      (u k x.val i, fderiv ℝ (fun y ↦ u k y i) x.val,
        fderiv ℝ (fderiv ℝ (fun y ↦ u k y i)) x.val) := by
  rw [jetOnBall, dite_eq_left hk]; rfl

private lemma jetOnBall_of_not_lt {d m : ℕ} {L : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hu_cd : ∀ k, ContDiffOn ℝ 2 (u k) (ball 0 (L k))) {N k : ℕ} (hk : ¬ ((N : ℝ) + 3 < L k)) :
    jetOnBall hu_cd N k = 0 := by
  rw [jetOnBall, dite_eq_right hk]

private lemma isCompact_closure_range_jetOnBall {d m : ℕ} {L : ℕ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hu_cd : ∀ k, ContDiffOn ℝ 2 (u k) (ball 0 (L k)))
    {M₀ : ℝ} (hu_bdd : ∀ k, ∀ x ∈ ball 0 (L k), ‖u k x‖ ≤ M₀)
    {α : ℝ≥0} (hα : 0 < α) {M₁ M₂ K₂ : ℕ → ℝ}
    (hM₁ : ∀ (N k : ℕ), (N : ℝ) + 3 < L k → ∀ x ∈ closedBall 0 ((N : ℝ) + 1), ∀ i : Fin m,
      ‖fderiv ℝ (fun y ↦ u k y i) x‖ ≤ M₁ N)
    (hM₂ : ∀ (N k : ℕ), (N : ℝ) + 3 < L k → ∀ x ∈ closedBall 0 ((N : ℝ) + 1), ∀ i : Fin m,
      ‖iteratedFDeriv ℝ 2 (fun y ↦ u k y i) x‖ ≤ M₂ N)
    (hK₂ : ∀ (N k : ℕ), (N : ℝ) + 3 < L k → ∀ i : Fin m,
      HolderOnWith (K₂ N).toNNReal α (iteratedFDeriv ℝ 2 (fun y ↦ u k y i))
        (closedBall 0 ((N : ℝ) + 1)))
    (N : ℕ) :
    IsCompact (closure (range (jetOnBall hu_cd N))) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let B : Set E := closedBall 0 ((N : ℝ) + 1)
  have hB_sub : ∀ {k : ℕ}, (N : ℝ) + 3 < L k → B ⊆ ball 0 (L k) := fun hk x hx ↦ by
    rw [mem_ball]; linarith [mem_closedBall.mp hx]
  let C₁ : ℝ := max (max (M₁ N) 0) (max (M₂ N) 0)
  let C₂ : ℝ := max (K₂ N) 0
  let Q_rad : ℝ := max (max M₀ 0) C₁
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hQ : 0 ≤ Q_rad := by positivity
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (equicontinuous_of_lip_add_holder hC₁ hC₂ (NNReal.coe_pos.mpr hα) fun k x y ↦ ?_)
    fun x ↦ ⟨closedBall 0 Q_rad, isCompact_closedBall 0 Q_rad, fun k ↦ ?_⟩
  · by_cases hk : (N : ℝ) + 3 < L k
    · rw [dist_pi_le_iff (by positivity)]; intro i
      rw [jetOnBall_of_lt hu_cd hk x i, jetOnBall_of_lt hu_cd hk y i, Prod.dist_eq, Prod.dist_eq]
      have hcd_i := contDiffOn_pi.mp (hu_cd k) i
      have hlip0 : LipschitzOnWith C₁.toNNReal (fun z ↦ u k z i) B :=
        Convex.lipschitzOnWith_of_nnNorm_fderiv_le
          (fun z hz ↦ (hcd_i.contDiffAt
            (isOpen_ball.mem_nhds (hB_sub hk hz))).differentiableAt two_ne_zero)
          (fun z hz ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC₁]
            exact (hM₁ N k hk z hz i).trans ((le_max_left _ _).trans (le_max_left _ _)))
          (convex_closedBall 0 _)
      have hlip1 : LipschitzOnWith C₁.toNNReal (fderiv ℝ (fun z ↦ u k z i)) B :=
        Convex.lipschitzOnWith_of_nnNorm_fderiv_le
          (fun z hz ↦ ((hcd_i.fderiv_of_isOpen isOpen_ball (m := 1) le_rfl).contDiffAt
            (isOpen_ball.mem_nhds (hB_sub hk hz))).differentiableAt one_ne_zero)
          (fun z hz ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC₁,
              ← continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ),
              LinearIsometryEquiv.norm_map]
            exact (hM₂ N k hk z hz i).trans ((le_max_left _ _).trans (le_max_right _ _)))
          (convex_closedBall 0 _)
      have hd0 : dist (u k x.val i) (u k y.val i) ≤ C₁ * dist x y := by
        simpa only [Real.coe_toNNReal _ hC₁, Subtype.dist_eq] using
          hlip0.dist_le_mul x.val x.property y.val y.property
      have hd1 : dist (fderiv ℝ (fun z ↦ u k z i) x.val)
          (fderiv ℝ (fun z ↦ u k z i) y.val) ≤ C₁ * dist x y := by
        simpa only [Real.coe_toNNReal _ hC₁, Subtype.dist_eq] using
          hlip1.dist_le_mul x.val x.property y.val y.property
      have hd2 : dist (fderiv ℝ (fderiv ℝ (fun z ↦ u k z i)) x.val)
          (fderiv ℝ (fderiv ℝ (fun z ↦ u k z i)) y.val) ≤ C₂ * dist x y ^ (α : ℝ) := by
        have hh := ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr
          (hK₂ N k hk i)).dist_le x.property y.property
        refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
        rw [← Real.coe_toNNReal C₂ hC₂]
        exact NNReal.coe_le_coe.mpr (Real.toNNReal_mono (le_max_left _ _))
      have h1n : 0 ≤ C₁ * dist x y := mul_nonneg hC₁ dist_nonneg
      have h2n : 0 ≤ C₂ * dist x y ^ (α : ℝ) := mul_nonneg hC₂ (Real.rpow_nonneg dist_nonneg _)
      exact max_le (hd0.trans (le_add_of_nonneg_right h2n))
        (max_le (hd1.trans (le_add_of_nonneg_right h2n)) (hd2.trans (le_add_of_nonneg_left h1n)))
    · rw [jetOnBall_of_not_lt hu_cd hk]; simp only [zero_apply, dist_self]
      positivity
  · rw [mem_closedBall_zero_iff]
    by_cases hk : (N : ℝ) + 3 < L k
    · rw [pi_norm_le_iff_of_nonneg hQ]; intro i
      rw [jetOnBall_of_lt hu_cd hk x i, Prod.norm_def, Prod.norm_def]
      dsimp only
      refine max_le (((norm_le_pi_norm (u k x.val) i).trans (hu_bdd k x.val
          (hB_sub hk x.property))).trans
        ((le_max_left M₀ 0).trans (le_max_left _ _))) (max_le ?_ ?_)
      · exact (hM₁ N k hk x.val x.property i).trans
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      · rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ),
          LinearIsometryEquiv.norm_map]
        exact (hM₂ N k hk x.val x.property i).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · rw [jetOnBall_of_not_lt hu_cd hk]; simp only [zero_apply, norm_zero, hQ]

private lemma hasFDerivAt_of_exhausting_uniform_on_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℕ → ℝ} {f : ℕ → E → F} {g : ℕ → E → (E →L[ℝ] F)}
    {f_lim : E → F} {g_lim : E → (E →L[ℝ] F)}
    (hf_deriv : ∀ k, ∀ y ∈ ball (0 : E) (L k), HasFDerivAt (f k) (g k y) y)
    {φ : ℕ → ℕ} (hLφ : Tendsto (L ∘ φ) atTop atTop) {N : ℕ}
    (hf_pt : ∀ y ∈ ball (0 : E) ((N : ℝ) + 1), Tendsto (fun k ↦ f (φ k) y) atTop (𝓝 (f_lim y)))
    (hg_unif : TendstoUniformlyOn (fun k ↦ g (φ k)) g_lim atTop (ball (0 : E) ((N : ℝ) + 1)))
    {x : E} (hx : x ∈ ball (0 : E) ((N : ℝ) + 1)) :
    HasFDerivAt f_lim (g_lim x) x := by
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hLφ ((N : ℝ) + 2))
  refine hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
    (hg_unif.seq_tendstoUniformlyOn (fun k ↦ k + k₀) (tendsto_add_atTop_nat k₀))
    (fun k y hy ↦ hf_deriv (φ (k + k₀)) y (by
      have h := hk₀ (k + k₀) (Nat.le_add_left k₀ k)
      dsimp only [Function.comp_apply] at h
      rw [mem_ball] at hy ⊢; linarith))
    (fun y hy ↦ (hf_pt y hy).comp (tendsto_add_atTop_nat k₀)) hx

private lemma contDiff_two_of_uniform_jet_on_balls {d m : ℕ}
    {L : ℕ → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hu_cd : ∀ k, ContDiffOn ℝ 2 (u k) (ball 0 (L k)))
    {φ : ℕ → ℕ} (hLφ : Tendsto (L ∘ φ) atTop atTop)
    {v : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    {g₁ : EuclideanSpace ℝ (Fin (d + 1)) → Fin m → (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)}
    {g₂ : EuclideanSpace ℝ (Fin (d + 1)) → Fin m →
      (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)}
    (hunif_BN : ∀ N : ℕ,
      TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (closedBall 0 ((N : ℝ) + 1)) ∧
      ∀ i : Fin m,
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fun y ↦ u (φ k) y i))
          (fun x ↦ g₁ x i) atTop (closedBall 0 ((N : ℝ) + 1)) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (fun y ↦ u (φ k) y i)))
          (fun x ↦ g₂ x i) atTop (closedBall 0 ((N : ℝ) + 1)))
    (hg₂_cont : ∀ (N : ℕ) (i : Fin m),
      ContinuousOn (fun y ↦ g₂ y i) (closedBall 0 ((N : ℝ) + 1))) :
    ContDiff ℝ 2 v ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin (d + 1))),
        fderiv ℝ (fun y ↦ v y i) x = g₁ x i) ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin (d + 1))),
        fderiv ℝ (fderiv ℝ (fun y ↦ v y i)) x = g₂ x i) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hv_d1 : ∀ (i : Fin m) (x : E), HasFDerivAt (fun y ↦ v y i) (g₁ x i) x := fun i x ↦ by
    let N : ℕ := ⌊‖x‖⌋₊
    have hx : x ∈ ball (0 : E) ((N : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖
    exact hasFDerivAt_of_exhausting_uniform_on_ball
      (fun k y hy ↦ (((contDiffOn_pi.mp (hu_cd k) i).contDiffAt
        (isOpen_ball.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt)
      hLφ
      (fun y hy ↦ (continuous_apply i).continuousAt.tendsto.comp
        ((hunif_BN N).1.tendsto_at (ball_subset_closedBall hy)))
      (((hunif_BN N).2 i).1.mono ball_subset_closedBall) hx
  have hv_d2 : ∀ (i : Fin m) (x : E), HasFDerivAt (fun y ↦ g₁ y i) (g₂ x i) x := fun i x ↦ by
    let N : ℕ := ⌊‖x‖⌋₊
    have hx : x ∈ ball (0 : E) ((N : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖
    exact hasFDerivAt_of_exhausting_uniform_on_ball
      (fun k y hy ↦ ((((contDiffOn_pi.mp (hu_cd k) i).fderiv_of_isOpen isOpen_ball
        (m := 1) le_rfl).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        one_ne_zero).hasFDerivAt)
      hLφ
      (fun y hy ↦ (((hunif_BN N).2 i).1.tendsto_at (ball_subset_closedBall hy)))
      (((hunif_BN N).2 i).2.mono ball_subset_closedBall) hx
  have hf1_eq : ∀ (i : Fin m) (x : E), fderiv ℝ (fun y ↦ v y i) x = g₁ x i :=
    fun i x ↦ (hv_d1 i x).fderiv
  have hf2_eq : ∀ (i : Fin m) (x : E), fderiv ℝ (fderiv ℝ (fun y ↦ v y i)) x = g₂ x i :=
    fun i x ↦ by
      rw [show fderiv ℝ (fun y ↦ v y i) = fun y ↦ g₁ y i from funext (hf1_eq i)]
      exact (hv_d2 i x).fderiv
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, hf1_eq, hf2_eq⟩
  refine (contDiff_succ_iff_fderiv (n := (1 : ℕ))).mpr
    ⟨fun x ↦ (hv_d1 i x).differentiableAt, by simp, ?_⟩
  refine (contDiff_succ_iff_fderiv (n := (0 : ℕ))).mpr ⟨fun x ↦ by
    rw [show fderiv ℝ (fun y ↦ v y i) = fun y ↦ g₁ y i from funext (hf1_eq i)]
    exact (hv_d2 i x).differentiableAt, by simp, ?_⟩
  rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]; intro x
  exact ((hg₂_cont ⌊‖x‖⌋₊ i).congr fun y _ ↦ hf2_eq i y).continuousAt
    (Filter.mem_of_superset (isOpen_ball.mem_nhds (by
      rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖)) ball_subset_closedBall)

/-- **Exhausting-ball $C^2(\mathbb{R}^{d+1}; \mathbb{R}^m)$ diagonal compactness.**
Suppose $L_k \to \infty$ and $u_k \in C^2(B_{L_k}(0); \mathbb{R}^m)$ solve
$\Delta (u_k)_i = F(x, u_k)_i$ on $B_{L_k}(0)$ with $\|u_k(x)\| \le M_0$ and local interior
$C^{2,\alpha}$ bounds on every $\overline{B}_{N+1}(0)$ once $L_k > N + 3$. Then there exist a
strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ and an entire solution
$v \in C^2(\mathbb{R}^{d+1}; \mathbb{R}^m)$ satisfying $\|v(x)\| \le M_0$ and
$\Delta v_i = F(x, v)_i$ on $\mathbb{R}^{d+1}$, with $u_{\varphi(k)}$, $Du_{\varphi(k)}$, and
$D^2 u_{\varphi(k)}$ converging uniformly on every $\overline{B}_R(0)$ ($R > 0$). -/
theorem exists_contDiff_two_wholeSpace_of_exhausting_balls {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : Continuous (Function.uncurry F))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)}
    (hu_cd : ∀ k, ContDiffOn ℝ 2 (u k) (ball 0 (L k)))
    (hu_pde : ∀ k, ∀ x ∈ ball 0 (L k), ∀ i : Fin m,
      Δ (fun y ↦ u k y i) x = F x (u k x) i)
    {M₀ : ℝ} (hu_bdd : ∀ k, ∀ x ∈ ball 0 (L k), ‖u k x‖ ≤ M₀)
    {α : ℝ≥0} (hα : 0 < α)
    {M₁ M₂ K₂ : ℕ → ℝ}
    (hM₁ : ∀ (N k : ℕ), (N : ℝ) + 3 < L k → ∀ x ∈ closedBall 0 ((N : ℝ) + 1), ∀ i : Fin m,
      ‖fderiv ℝ (fun y ↦ u k y i) x‖ ≤ M₁ N)
    (hM₂ : ∀ (N k : ℕ), (N : ℝ) + 3 < L k → ∀ x ∈ closedBall 0 ((N : ℝ) + 1), ∀ i : Fin m,
      ‖iteratedFDeriv ℝ 2 (fun y ↦ u k y i) x‖ ≤ M₂ N)
    (hK₂ : ∀ (N k : ℕ), (N : ℝ) + 3 < L k → ∀ i : Fin m,
      HolderOnWith (K₂ N).toNNReal α (iteratedFDeriv ℝ 2 (fun y ↦ u k y i))
        (closedBall 0 ((N : ℝ) + 1))) :
    ∃ (v : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiff ℝ 2 v ∧
      (∀ x, ‖v x‖ ≤ M₀) ∧
      (∀ x (i : Fin m), Δ (fun y ↦ v y i) x = F x (v x) i) ∧
      ∀ R : ℝ, 0 < R →
        TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (closedBall 0 R) ∧
        ∀ i : Fin m,
          TendstoUniformlyOn (fun k ↦ fderiv ℝ (fun y ↦ u (φ k) y i))
            (fderiv ℝ (fun y ↦ v y i)) atTop (closedBall 0 R) ∧
          TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 (fun y ↦ u (φ k) y i))
            (iteratedFDeriv ℝ 2 (fun y ↦ v y i)) atTop (closedBall 0 R) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let B : ℕ → Set E := fun N ↦ closedBall 0 ((N : ℝ) + 1)
  have hB_sub : ∀ {N k : ℕ}, (N : ℝ) + 3 < L k → B N ⊆ ball 0 (L k) := fun hk x hx ↦ by
    rw [mem_ball]; linarith [mem_closedBall.mp hx]
  have hKN_cpt : ∀ N : ℕ, IsCompact (closure (range (jetOnBall hu_cd N))) :=
    isCompact_closure_range_jetOnBall hu_cd hu_bdd hα hM₁ hM₂ hK₂
  obtain ⟨j_lim, -, φ, hφ, hlim_pi⟩ := (isCompact_univ_pi hKN_cpt).tendsto_subseq
    fun k N _ ↦ subset_closure ⟨k, rfl⟩
  have hlim_N : ∀ N : ℕ, Tendsto (fun k ↦ jetOnBall hu_cd N (φ k)) atTop (𝓝 (j_lim N)) :=
    tendsto_pi_nhds.mp hlim_pi
  have hLφ : Tendsto (L ∘ φ) atTop atTop := hL.comp hφ.tendsto_atTop
  have hj_compat : ∀ {N M : ℕ} (hNM : N ≤ M) {x : E} (hxN : x ∈ B N) (hxM : x ∈ B M),
      j_lim N ⟨x, hxN⟩ = j_lim M ⟨x, hxM⟩ := fun {N M} hNM {x} hxN hxM ↦ by
    refine tendsto_nhds_unique
      (((ContinuousMap.evalCLM ℝ (⟨x, hxN⟩ : B N)).continuous.tendsto _).comp (hlim_N N))
      ((((ContinuousMap.evalCLM ℝ (⟨x, hxM⟩ : B M)).continuous.tendsto _).comp (hlim_N M)).congr'
        ?_)
    filter_upwards [tendsto_atTop.mp hLφ ((M : ℝ) + 4)] with k hk
    have hkM : (M : ℝ) + 3 < L (φ k) := by dsimp only [Function.comp_apply] at hk; linarith
    have hkN : (N : ℝ) + 3 < L (φ k) := by
      have : (N : ℝ) ≤ M := Nat.cast_le.mpr hNM; linarith
    funext i
    change jetOnBall hu_cd M (φ k) ⟨x, hxM⟩ i = jetOnBall hu_cd N (φ k) ⟨x, hxN⟩ i
    rw [jetOnBall_of_lt hu_cd hkM ⟨x, hxM⟩ i, jetOnBall_of_lt hu_cd hkN ⟨x, hxN⟩ i]
  let Nx : E → ℕ := fun x ↦ ⌊‖x‖⌋₊
  have hx_mem : ∀ x : E, x ∈ B (Nx x) := fun x ↦ by
    rw [mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖x‖).le
  let v : E → (Fin m → ℝ) := fun x i ↦ (j_lim (Nx x) ⟨x, hx_mem x⟩ i).1
  let g₁ : E → Fin m → (E →L[ℝ] ℝ) := fun x i ↦ (j_lim (Nx x) ⟨x, hx_mem x⟩ i).2.1
  let g₂ : E → Fin m → (E →L[ℝ] E →L[ℝ] ℝ) := fun x i ↦ (j_lim (Nx x) ⟨x, hx_mem x⟩ i).2.2
  have hj_eq : ∀ (N : ℕ) (x : B N) (i : Fin m),
      j_lim N x i = (v x.val i, g₁ x.val i, g₂ x.val i) := fun N x i ↦ by
    let M := max N (Nx x.val)
    have hxM : x.val ∈ B M := closedBall_subset_closedBall
      (by have : (N : ℝ) ≤ M := Nat.cast_le.mpr (le_max_left _ _); linarith) x.property
    exact congrFun ((hj_compat (le_max_left N (Nx x.val)) x.property hxM).trans
      (hj_compat (le_max_right N (Nx x.val)) (hx_mem x.val) hxM).symm) i
  have hunif_BN : ∀ N : ℕ,
      TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (B N) ∧
      ∀ i : Fin m,
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fun y ↦ u (φ k) y i))
          (fun x ↦ g₁ x i) atTop (B N) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (fun y ↦ u (φ k) y i)))
          (fun x ↦ g₂ x i) atTop (B N) := fun N ↦ by
    have hdist_0 : ∀ ε > 0, ∀ᶠ k in atTop,
        (N : ℝ) + 3 < L (φ k) ∧ dist (jetOnBall hu_cd N (φ k)) (j_lim N) < ε := fun ε hε ↦
      ((tendsto_atTop.mp hLφ ((N : ℝ) + 4)).and (Metric.tendsto_nhds.mp (hlim_N N) ε hε)).mono
        fun k ⟨hk1, hk2⟩ ↦ ⟨by dsimp only [Function.comp_apply] at hk1; linarith, hk2⟩
    have hcomp_lt : ∀ {k : ℕ} (hk : (N : ℝ) + 3 < L (φ k)) {ε : ℝ} (hε : 0 < ε),
        dist (jetOnBall hu_cd N (φ k)) (j_lim N) < ε →
        ∀ x (hx : x ∈ B N) (i : Fin m),
          dist (u (φ k) x i) (v x i) < ε ∧
          dist (fderiv ℝ (fun y ↦ u (φ k) y i) x) (g₁ x i) < ε ∧
          dist (fderiv ℝ (fderiv ℝ (fun y ↦ u (φ k) y i)) x) (g₂ x i) < ε := by
      intro k hk ε hε hd x hx i
      have hpt := (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : B N)).trans_lt hd
      rw [dist_pi_lt_iff hε] at hpt
      have hi := hpt i
      rw [jetOnBall_of_lt hu_cd hk ⟨x, hx⟩ i, hj_eq N ⟨x, hx⟩ i, Prod.dist_eq, Prod.dist_eq] at hi
      exact ⟨(le_max_left _ _).trans_lt hi,
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hi,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hi⟩
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (hdist_0 ε hε).mono fun k ⟨hk, hd⟩ x hx ↦
      by rw [dist_comm, dist_pi_lt_iff hε]; exact fun i ↦ (hcomp_lt hk hε hd x hx i).1,
      fun i ↦ ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        (hdist_0 ε hε).mono fun k ⟨hk, hd⟩ x hx ↦ by
          rw [dist_comm]; exact (hcomp_lt hk hε hd x hx i).2.1,
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
          (hdist_0 ε hε).mono fun k ⟨hk, hd⟩ x hx ↦ by
            rw [dist_comm]; exact (hcomp_lt hk hε hd x hx i).2.2⟩⟩
  have hg₂_cont : ∀ (N : ℕ) (i : Fin m), ContinuousOn (fun y : E ↦ g₂ y i) (B N) := fun N i ↦
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_snd.comp (continuous_snd.comp
        ((continuous_apply i).comp (j_lim N).continuous))).congr
        fun y ↦ congrArg (fun p ↦ p.2.2) (hj_eq N y i))
  obtain ⟨hv_cd, hf1_eq, hf2_eq⟩ := contDiff_two_of_uniform_jet_on_balls hu_cd hLφ hunif_BN hg₂_cont
  refine ⟨v, φ, hφ, hv_cd, fun x ↦ ?_, fun x i ↦ ?_, fun R _ ↦ ?_⟩
  · refine le_of_tendsto ((hunif_BN (Nx x)).1.tendsto_at (hx_mem x)).norm ?_
    filter_upwards [tendsto_atTop.mp hLφ ((Nx x : ℝ) + 4)] with k hk
    have hk' : (Nx x : ℝ) + 3 < L (φ k) := by dsimp only [Function.comp_apply] at hk; linarith
    exact hu_bdd (φ k) x (hB_sub hk' (hx_mem x))
  · have hΔ_lim : Tendsto (fun k ↦ Δ (fun y ↦ u (φ k) y i) x) atTop (𝓝 (Δ (fun y ↦ v y i) x)) := by
      have h_eq1 : ∀ k, Δ (fun y ↦ u (φ k) y i) x =
          traceL (fderiv ℝ (fderiv ℝ (fun y ↦ u (φ k) y i)) x) :=
        fun k ↦ laplacian_eq_traceL (fun y ↦ u (φ k) y i) x
      have h_eq2 : Δ (fun y ↦ v y i) x = traceL (g₂ x i) := by
        rw [laplacian_eq_traceL (fun y ↦ v y i) x, hf2_eq i x]
      simp_rw [h_eq1, h_eq2]
      exact (traceL.continuous.tendsto _).comp (((hunif_BN (Nx x)).2 i).2.tendsto_at (hx_mem x))
    have hF_lim : Tendsto (fun k ↦ F x (u (φ k) x) i) atTop (𝓝 (F x (v x) i)) :=
      (continuous_apply i).continuousAt.tendsto.comp ((hF_cont.tendsto (x, v x)).comp
        (tendsto_const_nhds.prodMk_nhds ((hunif_BN (Nx x)).1.tendsto_at (hx_mem x))))
    refine tendsto_nhds_unique hΔ_lim (hF_lim.congr' ?_)
    filter_upwards [tendsto_atTop.mp hLφ ((Nx x : ℝ) + 4)] with k hk
    have hk' : (Nx x : ℝ) + 3 < L (φ k) := by dsimp only [Function.comp_apply] at hk; linarith
    exact (hu_pde (φ k) x (hB_sub hk' (hx_mem x)) i).symm
  · let N := ⌈R⌉₊
    have hsub : closedBall (0 : E) R ⊆ B N :=
      closedBall_subset_closedBall ((Nat.le_ceil R).trans (by linarith))
    refine ⟨(hunif_BN N).1.mono hsub, fun i ↦
      ⟨by simpa only [funext (hf1_eq i)] using ((hunif_BN N).2 i).1.mono hsub,
       Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        (Metric.tendstoUniformlyOn_iff.mp (((hunif_BN N).2 i).2.mono hsub) ε hε).mono
          fun k hk x hx ↦ by
            rw [← (continuousMultilinearCurryFin2 ℝ E ℝ).isometry.dist_eq,
              continuousMultilinearCurryFin2_iteratedFDeriv_two,
              continuousMultilinearCurryFin2_iteratedFDeriv_two, hf2_eq i x]
            exact hk x hx⟩⟩

end ExhaustingBalls

/-! ### 6. Explicit radial quadratic witness and gradient-estimate sharpness -/

section WitnessesAndSharpness

/-- Explicit radial quadratic Dirichlet Poisson solution
$q_{d,L}(x) = (\|x\|^2 - L^2) / (2 (d + 1))$ on $\mathbb{R}^{d+1}$. -/
def radialQuadraticBall (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (‖x‖ ^ 2 - L ^ 2) / (2 * (d + 1 : ℝ))

/-- Function-level unfolding of `TauCeti.PDE.radialQuadraticBall`. -/
theorem radialQuadraticBall_def (d : ℕ) (L : ℝ) :
    radialQuadraticBall d L = fun x ↦ (‖x‖ ^ 2 - L ^ 2) / (2 * (d + 1 : ℝ)) := by
  ext x; rw [radialQuadraticBall]

/-- Pointwise evaluation of `TauCeti.PDE.radialQuadraticBall`. -/
@[simp, grind =]
theorem radialQuadraticBall_apply (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    radialQuadraticBall d L x = (‖x‖ ^ 2 - L ^ 2) / (2 * (d + 1 : ℝ)) := by
  rw [radialQuadraticBall]

/-- Active `[Nontrivial]` witness: `radialQuadraticBall d L` ($L > 0$) is $C^\infty$ on
$\mathbb{R}^{d+1}$, vanishes on $\partial B_L(0)$, solves $\Delta q_{d,L} = 1$ everywhere, and
satisfies $q_{d,L}(0) = -L^2 / (2(d+1)) < 0$. -/
theorem radialQuadraticBall_spec {d : ℕ} {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ ⊤ (radialQuadraticBall d L) ∧
    (∀ x ∈ sphere 0 L, radialQuadraticBall d L x = 0) ∧
    (∀ x, Δ (radialQuadraticBall d L) x = 1) ∧
    radialQuadraticBall d L 0 < 0 := by
  have hd : (0 : ℝ) < 2 * (d + 1 : ℝ) := by positivity
  refine ⟨by
      rw [radialQuadraticBall_def]
      exact ((contDiff_norm_sq ℝ).sub contDiff_const).div_const _,
    fun x hx ↦ by
      rw [radialQuadraticBall_apply, mem_sphere_zero_iff_norm.mp hx, sub_self, zero_div],
    fun x ↦ ?_, by
      rw [radialQuadraticBall_apply, norm_zero]
      exact div_neg_of_neg_of_pos (by nlinarith) hd⟩
  let q : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    (fun y ↦ ‖y‖ ^ 2) - fun _ ↦ L ^ 2
  have hq_cd : ContDiffAt ℝ 2 q x :=
    ((contDiff_norm_sq ℝ).contDiffAt (n := 2)).sub contDiffAt_const
  have heq : radialQuadraticBall d L = (2 * (d + 1 : ℝ))⁻¹ • q := by
    ext y; simp [radialQuadraticBall_apply, q, div_eq_inv_mul]
  rw [heq, laplacian_smul _ hq_cd, smul_eq_mul,
    ((contDiff_norm_sq ℝ).contDiffAt (x := x)).laplacian_sub contDiffAt_const,
    laplacian_norm_sq, laplacian_const, Pi.zero_apply, sub_zero, finrank_euclideanSpace_fin]
  push_cast; exact inv_mul_cancel₀ hd.ne'

/-- **Sharpness of the $L^\infty$ term $M_0$ in `exists_norm_fderiv_le_of_laplacian_bound_ball`.**
There is no constant $C \in \mathbb{R}$ bounding $\|Du(0)\| \le C M_F$ from $|\Delta u| \le M_F$
alone on $B_1(0) \subset \mathbb{R}^{d+1}$: the harmonic coordinate projection $u(x) = x_0$ has
$\Delta u \equiv 0$ ($M_F = 0$) and $\|Du(0)\| = 1$. -/
theorem not_exists_norm_fderiv_le_of_laplacian_eq_zero_ball (d : ℕ) :
    ¬ ∃ C : ℝ, ∀ (M_F : ℝ), 0 ≤ M_F →
      ∀ u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (∀ x ∈ ball 0 1, |Δ u x| ≤ M_F) →
        ‖fderiv ℝ u 0‖ ≤ C * M_F := by
  rintro ⟨C, hC⟩
  let l : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hΔ : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), Δ (⇑l) x = 0 := fun x ↦ by
    have hf1 : fderiv ℝ (⇑l) = fun _ ↦ l := funext fun _ ↦ l.fderiv
    rw [laplacian_eq_traceL, hf1, fderiv_const_apply, map_zero]
  have hbound := hC 0 le_rfl (⇑l) l.contDiff.contDiffOn fun x _ ↦ by rw [hΔ x, abs_zero]
  rw [l.fderiv, mul_zero] at hbound
  have h1 : (1 : ℝ) ≤ ‖l‖ := by
    simpa [l] using l.le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
  linarith

end WitnessesAndSharpness

end TauCeti.PDE
