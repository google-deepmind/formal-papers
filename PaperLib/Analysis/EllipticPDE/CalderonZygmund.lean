module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Sobolev
import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Bootstrap
import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Regularity
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Topology.Instances.Matrix

/-!
# Full Interior Calderón–Zygmund `W^{2,p}` Estimates

This module establishes scale-invariant interior `W^{2,p}` gradient interpolation on concentric
balls and compact subsets, derives full interior Calderón–Zygmund `W^{2,p}` estimates (`1 < p < ∞`)
covering function, gradient, and Hessian norms on compact subsets and relatively compact open
subdomains, proves classical `C²(Ω)` interior `W^{2,p}` bounds without global derivative
assumptions and coercive homogeneous-Dirichlet `W^{2,n}` estimates via the
Aleksandrov–Bakelman–Pucci maximum principle, and provides non-vacuity and sharpness witnesses.

## Main declarations

* `TauCeti.PDE.exists_lpNorm_iteratedGradient_lowerOrder_ball_le`: scale-invariant concentric-ball
  gradient interpolation with constant depending only on the dimension `n`.
* `TauCeti.PDE.exists_isCompact_lpNorm_iteratedGradient_lowerOrder_le`: compact-subset interior
  gradient interpolation independent of `u` and `p ∈ [1, ∞)`.
* `TauCeti.PDE.exists_lpNorm_value_add_iteratedGradient_le_of_strongNonDivergenceOp_ae_eq`: full
  interior `W^{2,p}` estimate on compact subsets covering `u`, `∇u`, and `D²u`.
* `TauCeti.PDE.exists_norm_restrictL_le_of_strongNonDivergenceOp_ae_eq`: full interior `W^{2,p}(V)`
  graph-norm bound on relatively compact open subdomains `V ⊆ Ω`.
* `TauCeti.PDE.exists_lpNorm_add_fderiv_add_iteratedFDeriv_le_of_contDiffOn`: classical `C²(Ω)`
  interior `W^{2,p}` estimate requiring only `w ∈ Lᵖ(Ω)` and `ℒ_{a,b,c} w ∈ Lᵖ(Ω)`.
* `TauCeti.PDE.exists_norm_restrictL_le_of_strongNonDivergenceOp_zero_frontier`: coercive
  homogeneous-Dirichlet `W^{2,n}(V)` bound `‖u|_V‖_{W^{2,n}(V)} ≤ C_V ‖f‖_{Lⁿ(Ω)}` (`n ≥ 2`).
* `TauCeti.PDE.memLp_and_pos_lpNorm_iteratedFDeriv_half_norm_sq`,
  `TauCeti.PDE.not_uniformlyEllipticOn_zero`,
  `TauCeti.PDE.not_exists_lpNorm_iteratedFDeriv_half_norm_sq_le_nonDivergenceOp_zero`: positive
  quadratic witness and failure of pure Hessian bounds without uniform ellipticity.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

namespace PDE

/-! ### Scale-invariant interior `W^{2,p}` gradient interpolation -/

section Interpolation

/-- Uniform-in-`(μ, p)` cutoff gradient interpolation between concentric balls, extracting the
cutoff constant `c₀` solely from the ambient dimension `n`. -/
private theorem exists_lpNorm_gradient_ball_le_uniform (n : ℕ) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧
      ∀ {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
        {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ⊤ →
        ∀ {Omega : Opens (EuclideanSpace ℝ (Fin n))} (u : Wkp mu Omega p 2)
          {x₀ : EuclideanSpace ℝ (Fin n)} {s t : ℝ},
          0 < s → s < t → ball x₀ t ⊆ Omega → ∀ {ε : ℝ}, 0 < ε →
          lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict (ball x₀ s)) ≤
            ε * (lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict (ball x₀ t)) +
              c₀ / (t - s) *
                lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                  (mu.restrict (ball x₀ t)) +
              c₀ / (t - s) ^ 2 * lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t))) +
            (n : ℝ) ^ 2 / ε * lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t)) := by
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  refine ⟨4 * c, by positivity, fun {mu _ p _} hp_top {Omega} u {x₀ s t} hs hst ht {ε} hε ↦ ?_⟩
  set m := (s + t) / 2 with hm
  obtain ⟨η, hη, hηr, hη1, hηts, hηg, hηh⟩ := hcut x₀ hs.le (show s < m by linarith)
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ t, isOpen_ball⟩
  have hU : U ≤ Omega := fun x hx ↦ ht hx
  have hsU : ball x₀ s ⊆ U := ball_subset_ball hst.le
  set v := Wkp.restrictL hU 2 u with hv
  have hcpt : HasCompactSupport η :=
    (isCompact_closedBall x₀ m).of_isClosed_subset (isClosed_tsupport η) hηts
  have hηU : tsupport η ⊆ U := hηts.trans (closedBall_subset_ball (by linarith))
  have hηabs : ∀ x, |η x| ≤ 1 := fun x ↦
    abs_le.2 ⟨by linarith [(hηr ⟨x, rfl⟩).1], (hηr ⟨x, rfl⟩).2⟩
  have hvg : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[mu.restrict U]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    rw [hv, Wkp.lowerOrder_restrictL]
    exact Wkp.iteratedGradient_restrictL_ae hU 0 (Wkp.lowerOrder 1 u)
  have hms : m - s = (t - s) / 2 := by rw [hm]; ring
  have hm1 : 2 * (c / (m - s)) = 4 * c / (t - s) := by
    rw [hms]; field_simp; ring
  have hm2 : c / (m - s) ^ 2 = 4 * c / (t - s) ^ 2 := by
    rw [hms]; field_simp; ring
  have key := Wkp.lpNorm_gradient_le_of_cutoff hp_top (u := v) isOpen_ball hη hcpt hηU hηabs
    (hη1.mono ball_subset_closedBall) hηg hηh hε
  rw [hm1, hm2, finrank_euclideanSpace_fin,
    Lp.norm_eq_lpNorm_of_ae_eq (Wkp.value_restrictL_ae hU 2 u),
    Lp.norm_eq_lpNorm_of_ae_eq hvg,
    Lp.norm_eq_lpNorm_of_ae_eq (Wkp.iteratedGradient_restrictL_ae hU 1 u)] at key
  rw [← lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hsU hvg), add_assoc]
  exact key

/-- **Scale-invariant interior `W^{2,p}` gradient interpolation on concentric balls.**
There exists `C > 0`, depending only on the dimension `n`, such that for every additive Haar
measure `μ` on `ℝⁿ`, every `1 ≤ p < ∞`, every open `Ω ⊆ ℝⁿ`, every `u ∈ W^{2,p}(Ω, μ)`, and all
concentric balls `B_r(x₀) ⊂ B_R(x₀) ⊆ Ω` (`0 < r < R`),
`‖∇u‖_{Lᵖ(B_r)} ≤ C ((R - r) ‖H_u‖_{Lᵖ(B_R)} + (R - r)⁻¹ ‖u‖_{Lᵖ(B_R)})`. -/
theorem exists_lpNorm_iteratedGradient_lowerOrder_ball_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
        {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ⊤ →
        ∀ {Omega : Opens (EuclideanSpace ℝ (Fin n))} (u : Wkp mu Omega p 2)
          {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ},
          0 < r → r < R → ball x₀ R ⊆ Omega →
          lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict (ball x₀ r)) ≤
            C * ((R - r) * lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict (ball x₀ R)) +
              (R - r)⁻¹ * lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ R))) := by
  obtain ⟨c₀, hc₀, hball⟩ := exists_lpNorm_gradient_ball_le_uniform n
  obtain ⟨C_abs, hC_abs, habs⟩ :=
    exists_le_mul_mul_rpow_add_of_le_mul_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) 1
  set K₀ : ℝ := max (1 / (2 * (c₀ + 1))) (c₀ / (2 * (c₀ + 1)) + 2 * (c₀ + 1) * (n : ℝ) ^ 2)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_abs * K₀, mul_pos hC_abs hK₀_pos,
    fun {mu _ p _} hp_top {Omega} u {x₀ r R} hr hrR hR ↦ ?_⟩
  set h : ℝ → ℝ := fun σ ↦
    lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict (ball x₀ σ))
  set M₂ : ℝ := lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict (ball x₀ R))
  set M₀ : ℝ := lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ R))
  have hM₂0 : 0 ≤ M₂ := lpNorm_nonneg
  have hM₀0 : 0 ≤ M₀ := lpNorm_nonneg
  set A : ℝ := (c₀ / (2 * (c₀ + 1)) + 2 * (c₀ + 1) * (n : ℝ) ^ 2) * M₀
  set B : ℝ := (R - r) / (2 * (c₀ + 1)) * M₂
  have hdR : 0 < R - r := sub_pos.2 hrR
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hmono_grad : ∀ {σ : ℝ}, σ ≤ R → h σ ≤ h R := fun {σ} hσ ↦
    lpNorm_mono_measure ((Lp.memLp _).mono_measure (Measure.restrict_mono hR le_rfl))
      (Measure.restrict_mono (ball_subset_ball hσ) le_rfl)
  have hbdd : BddAbove (h '' Icc r R) := ⟨h R, by
    rintro _ ⟨σ, hσ, rfl⟩
    exact hmono_grad hσ.2⟩
  have hstep : ∀ s t, r ≤ s → s < t → t ≤ R →
      h s ≤ 1 / 2 * h t + A * (t - s) ^ (-(1 : ℝ)) + B := by
    intro s t hrs hst htR
    have hs0 : 0 < s := hr.trans_le hrs
    have hts : 0 < t - s := sub_pos.2 hst
    have htΩ : ball x₀ t ⊆ Omega := (ball_subset_ball htR).trans hR
    set ε : ℝ := (t - s) / (2 * (c₀ + 1))
    have hε : 0 < ε := by positivity
    have hcut_step := hball hp_top u hs0 hst htΩ hε
    have hk_le : lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict (ball x₀ t)) ≤ M₂ :=
      lpNorm_mono_measure ((Lp.memLp _).mono_measure (Measure.restrict_mono hR le_rfl))
        (Measure.restrict_mono (ball_subset_ball htR) le_rfl)
    have hy_le : lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t)) ≤ M₀ :=
      lpNorm_mono_measure ((Lp.memLp _).mono_measure (Measure.restrict_mono hR le_rfl))
        (Measure.restrict_mono (ball_subset_ball htR) le_rfl)
    have hht0 : 0 ≤ h t := lpNorm_nonneg
    have hε_le : ε ≤ (R - r) / (2 * (c₀ + 1)) := by
      simp only [ε]
      gcongr
    have hterm_B : ε * lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict (ball x₀ t)) ≤ B := by
      calc ε * lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict (ball x₀ t))
          ≤ (R - r) / (2 * (c₀ + 1)) * M₂ :=
            mul_le_mul hε_le hk_le lpNorm_nonneg (by positivity)
        _ = B := rfl
    have hterm_h : ε * (c₀ / (t - s) * h t) ≤ 1 / 2 * h t := by
      have heq : ε * (c₀ / (t - s) * h t) = c₀ / (2 * (c₀ + 1)) * h t := by
        simp only [ε]
        field_simp
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ hht0
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have hterm_A : ε * (c₀ / (t - s) ^ 2 * lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t))) +
        (n : ℝ) ^ 2 / ε * lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t)) ≤
        A * (t - s) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      have heq : ε * (c₀ / (t - s) ^ 2 * lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t))) +
          (n : ℝ) ^ 2 / ε * lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t)) =
          (c₀ / (2 * (c₀ + 1)) + 2 * (c₀ + 1) * (n : ℝ) ^ 2) *
            lpNorm (Wkp.value 2 u) p (mu.restrict (ball x₀ t)) * (t - s)⁻¹ := by
        simp only [ε]
        field_simp
      rw [heq]
      simp only [A]
      gcongr
    linarith [hcut_step]
  have habs_res := habs hrR hA0 hB0 hbdd hstep
  rw [Real.rpow_neg_one] at habs_res
  refine habs_res.trans ?_
  have hB_le : B ≤ K₀ * ((R - r) * M₂) := by
    have heq : B = 1 / (2 * (c₀ + 1)) * ((R - r) * M₂) := by simp only [B]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hA_le : A * (R - r)⁻¹ ≤ K₀ * ((R - r)⁻¹ * M₀) := by
    have heq : A * (R - r)⁻¹ =
        (c₀ / (2 * (c₀ + 1)) + 2 * (c₀ + 1) * (n : ℝ) ^ 2) * ((R - r)⁻¹ * M₀) := by
      simp only [A]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hsum : A * (R - r)⁻¹ + B ≤ K₀ * ((R - r) * M₂ + (R - r)⁻¹ * M₀) := by
    linarith
  calc C_abs * (A * (R - r)⁻¹ + B)
      ≤ C_abs * (K₀ * ((R - r) * M₂ + (R - r)⁻¹ * M₀)) :=
        mul_le_mul_of_nonneg_left hsum hC_abs.le
    _ = C_abs * K₀ * ((R - r) * M₂ + (R - r)⁻¹ * M₀) := by ring

/-- **Interior `W^{2,p}` gradient interpolation on compact subsets.**
For every open `Ω ⊆ ℝⁿ` and compact `K ⊆ Ω`, there exist a compact `K' ⊆ Ω` with `K ⊆ K'` and a
constant `C_K ≥ 0`, independent of `μ`, `p ∈ [1, ∞)`, and `u`, such that every
`u ∈ W^{2,p}(Ω, μ)` satisfies
`‖∇u‖_{Lᵖ(K, μ)} ≤ C_K (‖H_u‖_{Lᵖ(K', μ)} + ‖u‖_{Lᵖ(Ω, μ)})`. -/
theorem exists_isCompact_lpNorm_iteratedGradient_lowerOrder_le {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ K' : Set (EuclideanSpace ℝ (Fin n)), IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ Omega ∧
      ∃ C_K : ℝ, 0 ≤ C_K ∧
        ∀ {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
          {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ⊤ →
          ∀ u : Wkp mu Omega p 2,
            lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict K) ≤
              C_K * (lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict K') +
                lpNorm (Wkp.value 2 u) p (mu.restrict Omega)) := by
  obtain ⟨C, hC, hball⟩ := exists_lpNorm_iteratedGradient_lowerOrder_ball_le n
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ closedBall x (2 * r) ⊆ Omega := fun x hx ↦ by
    obtain ⟨ρ, hρ, hρΩ⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds (hKΩ hx))
    refine ⟨ρ / 2, half_pos hρ, ?_⟩
    rwa [mul_div_cancel₀ ρ two_ne_zero]
  choose! r hr hrΩ using hrad
  obtain ⟨t, htK, hcover⟩ :=
    hK.elim_nhds_subcover (fun x ↦ ball x (r x)) fun x hx ↦ ball_mem_nhds x (hr x hx)
  set K' : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ t, closedBall x (2 * r x)
  have hK'_cpt : IsCompact K' :=
    t.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (2 * r x)
  have hKK' : K ⊆ K' := hcover.trans <|
    Set.biUnion_mono Subset.rfl fun x hxt ↦
      (ball_subset_ball (by linarith [hr x (htK x hxt)])).trans ball_subset_closedBall
  have hK'Ω : K' ⊆ Omega := Set.iUnion₂_subset fun x hxt ↦ hrΩ x (htK x hxt)
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ C * max (r x) (r x)⁻¹
  have hw0 : ∀ x ∈ t, 0 ≤ w x := fun x hxt ↦
    mul_nonneg hC.le (le_trans (hr x (htK x hxt)).le (le_max_left _ _))
  refine ⟨K', hK'_cpt, hKK', hK'Ω, ∑ x ∈ t, w x, Finset.sum_nonneg hw0,
    fun {mu _ p _} hp_top u ↦ ?_⟩
  have hfin : ∀ x ∈ t, eLpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
      (mu.restrict (ball x (r x))) ≠ ⊤ := fun x hxt ↦
    ((Lp.memLp _).mono_measure (Measure.restrict_mono
      (((ball_subset_ball (by linarith [hr x (htK x hxt)])).trans ball_subset_closedBall).trans
        (hrΩ x (htK x hxt))) le_rfl)).eLpNorm_ne_top
  calc lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (mu.restrict K)
      ≤ ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
          (mu.restrict (ball x (r x))) := by
        rw [← toReal_eLpNorm]
        simp_rw [← toReal_eLpNorm]
        rw [← ENNReal.toReal_sum hfin]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin)
          ((eLpNorm_mono_measure _ (Measure.restrict_mono hcover le_rfl)).trans
            (eLpNorm_restrict_biUnion_finset_le _ (Fact.out : 1 ≤ p) t _))
    _ ≤ ∑ x ∈ t, w x * (lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict K') +
          lpNorm (Wkp.value 2 u) p (mu.restrict Omega)) := by
        refine Finset.sum_le_sum fun x hxt ↦ ?_
        have hxK : x ∈ K := htK x hxt
        have hr_pos : 0 < r x := hr x hxK
        have hbK' : ball x (2 * r x) ⊆ K' :=
          fun z hz ↦ Set.mem_biUnion hxt (ball_subset_closedBall hz)
        have hbΩ : ball x (2 * r x) ⊆ Omega := hbK'.trans hK'Ω
        have hstep := hball hp_top u hr_pos (by linarith) hbΩ
        rw [show 2 * r x - r x = r x by ring] at hstep
        have hH_le : lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict (ball x (2 * r x))) ≤
            lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict K') :=
          lpNorm_mono_measure ((Lp.memLp _).mono_measure (Measure.restrict_mono hK'Ω le_rfl))
            (Measure.restrict_mono hbK' le_rfl)
        have hV_le : lpNorm (Wkp.value 2 u) p (mu.restrict (ball x (2 * r x))) ≤
            lpNorm (Wkp.value 2 u) p (mu.restrict Omega) :=
          lpNorm_mono_measure (Lp.memLp _) (Measure.restrict_mono hbΩ le_rfl)
        refine hstep.trans ?_
        simp only [w, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        rw [mul_add]
        exact add_le_add
          (mul_le_mul (le_max_left _ _) hH_le lpNorm_nonneg
            (hr_pos.le.trans (le_max_left _ _)))
          (mul_le_mul (le_max_right _ _) hV_le lpNorm_nonneg
            ((inv_pos.2 hr_pos).le.trans (le_max_right _ _)))
    _ = (∑ x ∈ t, w x) * (lpNorm (Wkp.iteratedGradient 1 u) p (mu.restrict K') +
          lpNorm (Wkp.value 2 u) p (mu.restrict Omega)) := (Finset.sum_mul _ _ _).symm

end Interpolation

/-! ### Full interior Calderón–Zygmund `W^{2,p}` regularity -/

section CalderonZygmund

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Full interior Calderón–Zygmund `W^{2,p}` regularity on compact subsets.**
Let `0 < n` and `1 < p < ∞`, let `Ω ⊆ ℝⁿ` be open, let `a` be continuous and pointwise elliptic on
`Ω`, and let `b, c` be Lebesgue measurable on `Ω` with `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere
on `Ω`. For every compact `K ⊆ Ω`, there exists `C ≥ 0` such that every `u ∈ W^{2,p}(Ω)` and
`f ∈ Lᵖ(Ω)` solving `strongNonDivergenceOp a b c u = f` almost everywhere on `Ω` satisfy
`‖u‖_{Lᵖ(K)} + ‖∇u‖_{Lᵖ(K)} + ‖H_u‖_{Lᵖ(K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. -/
theorem exists_lpNorm_value_add_iteratedGradient_le_of_strongNonDivergenceOp_ae_eq
    (hn : 0 < n) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKΩ : K ⊆ Omega)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hcont : ContinuousOn a Omega)
    (hell : ∀ x ∈ Omega, ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β)
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
        strongNonDivergenceOp a b c u =ᵐ[volume.restrict Omega] f →
        lpNorm (Wkp.value 2 u) p (volume.restrict K) +
          lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict K) +
          lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K) ≤
          C * (‖f‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨K', hK'_cpt, hKK', hK'Ω, C₁, hC₁, hint⟩ :=
    exists_isCompact_lpNorm_iteratedGradient_lowerOrder_le hK hKΩ
  have _ := hn
  obtain ⟨C₂, hcz⟩ :=
    exists_lpNorm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_continuousAt
      hp hp_top hK'_cpt hK'Ω (hcont.aestronglyMeasurable Omega.isOpen.measurableSet)
      (fun x hx ↦ hcont.continuousAt (Omega.isOpen.mem_nhds (hK'Ω hx)))
      (fun x hx ↦ hell x (hK'Ω hx)) hb hbβ hc hcγ
  set C₂' : ℝ := max C₂ 0
  have hC₂' : 0 ≤ C₂' := le_max_right _ _
  refine ⟨1 + C₁ + (1 + C₁) * C₂', by positivity, fun u f heq ↦ ?_⟩
  have hHK' : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K') ≤
      C₂' * (‖f‖ + ‖Wkp.value 2 u‖) := by
    refine (hcz u f ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    filter_upwards [heq] with x hx
    rwa [strongNonDivergenceOp_apply] at hx
  have hGK : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict K) ≤
      C₁ * (lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K') + ‖Wkp.value 2 u‖) := by
    have h := hint (mu := volume) (p := p) hp_top u
    rwa [← Lp.norm_eq_lpNorm_of_ae_eq Filter.EventuallyEq.rfl] at h
  have hHK : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K) ≤
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K') :=
    lpNorm_mono_measure ((Lp.memLp _).mono_measure (Measure.restrict_mono hK'Ω le_rfl))
      (Measure.restrict_mono hKK' le_rfl)
  have hVK : lpNorm (Wkp.value 2 u) p (volume.restrict K) ≤ ‖Wkp.value 2 u‖ :=
    lpNorm_le_norm_of_ae_eq_of_le (Measure.restrict_mono hKΩ le_rfl) Filter.EventuallyEq.rfl
  have hVS : ‖Wkp.value 2 u‖ ≤ ‖f‖ + ‖Wkp.value 2 u‖ :=
    le_add_of_nonneg_left (norm_nonneg f)
  have hC₁H : C₁ * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K') ≤
      C₁ * (C₂' * (‖f‖ + ‖Wkp.value 2 u‖)) :=
    mul_le_mul_of_nonneg_left hHK' hC₁
  have hC₁V : C₁ * ‖Wkp.value 2 u‖ ≤ C₁ * (‖f‖ + ‖Wkp.value 2 u‖) :=
    mul_le_mul_of_nonneg_left hVS hC₁
  have hrhs : (1 + C₁ + (1 + C₁) * C₂') * (‖f‖ + ‖Wkp.value 2 u‖) =
      (‖f‖ + ‖Wkp.value 2 u‖) +
        (C₁ * (C₂' * (‖f‖ + ‖Wkp.value 2 u‖)) + C₁ * (‖f‖ + ‖Wkp.value 2 u‖)) +
        C₂' * (‖f‖ + ‖Wkp.value 2 u‖) := by ring
  rw [hrhs]
  linarith

/-- **Full interior Calderón–Zygmund `W^{2,p}(V)` regularity on relatively compact subdomains.**
Under the hypotheses of
`exists_lpNorm_value_add_iteratedGradient_le_of_strongNonDivergenceOp_ae_eq`, for every open
`V ≤ Ω` with compact closure `closure V ⊆ Ω`, there exists `C_V ≥ 0` such that every strong
solution `u ∈ W^{2,p}(Ω)` of `strongNonDivergenceOp a b c u = f ∈ Lᵖ(Ω)` satisfies
`‖Wkp.restrictL hV 2 u‖ ≤ C_V (‖f‖ + ‖Wkp.value 2 u‖)`. -/
theorem exists_norm_restrictL_le_of_strongNonDivergenceOp_ae_eq
    (hn : 0 < n) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega V : Opens (EuclideanSpace ℝ (Fin n))} (hV : V ≤ Omega)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hVcl : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ Omega)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hcont : ContinuousOn a Omega)
    (hell : ∀ x ∈ Omega, ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β)
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ) :
    ∃ C_V : ℝ, 0 ≤ C_V ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
        strongNonDivergenceOp a b c u =ᵐ[volume.restrict Omega] f →
        ‖Wkp.restrictL hV 2 u‖ ≤ C_V * (‖f‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨C, hC, hfull⟩ :=
    exists_lpNorm_value_add_iteratedGradient_le_of_strongNonDivergenceOp_ae_eq
      hn hp hp_top hVc hVcl hcont hell hb hbβ hc hcγ
  refine ⟨C, hC, fun u f heq ↦ ?_⟩
  set v := Wkp.restrictL hV 2 u with hv
  have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 v
  have h0 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 (Wkp.lowerOrder 1 v)
  have hval_eq : Wkp.lowerOrder 0 (Wkp.lowerOrder 1 v) = Wkp.value 2 v := by
    rw [← Wkp.value_zero (Wkp.lowerOrder 0 (Wkp.lowerOrder 1 v)), ← Wkp.value_succ,
      ← Wkp.value_succ]
  rw [hval_eq] at h0
  have hvg : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict V]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    rw [hv, Wkp.lowerOrder_restrictL]
    exact Wkp.iteratedGradient_restrictL_ae hV 0 (Wkp.lowerOrder 1 u)
  have hnV : ‖Wkp.value 2 v‖ = lpNorm (Wkp.value 2 u) p (volume.restrict V) :=
    Lp.norm_eq_lpNorm_of_ae_eq (Wkp.value_restrictL_ae hV 2 u)
  have hnG : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ =
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict V) :=
    Lp.norm_eq_lpNorm_of_ae_eq hvg
  have hnH : ‖Wkp.iteratedGradient 1 v‖ =
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict V) :=
    Lp.norm_eq_lpNorm_of_ae_eq (Wkp.iteratedGradient_restrictL_ae hV 1 u)
  have hmV : lpNorm (Wkp.value 2 u) p (volume.restrict V) ≤
      lpNorm (Wkp.value 2 u) p (volume.restrict (closure (V : Set _))) :=
    lpNorm_mono_measure ((Lp.memLp _).mono_measure (Measure.restrict_mono hVcl le_rfl))
      (Measure.restrict_mono subset_closure le_rfl)
  have hmG : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict V) ≤
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
        (volume.restrict (closure (V : Set _))) :=
    lpNorm_mono_measure ((Lp.memLp _).mono_measure (Measure.restrict_mono hVcl le_rfl))
      (Measure.restrict_mono subset_closure le_rfl)
  have hmH : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict V) ≤
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (closure (V : Set _))) :=
    lpNorm_mono_measure ((Lp.memLp _).mono_measure (Measure.restrict_mono hVcl le_rfl))
      (Measure.restrict_mono subset_closure le_rfl)
  linarith [hfull u f heq]

end CalderonZygmund

/-! ### Classical `C²` interior estimate and coercive `W^{2,n}` Dirichlet bound -/

section ClassicalAndDirichlet

/-- **Classical `C²(Ω)` interior `W^{2,p}` estimate without global derivative bounds.**
Let `0 < n` and `1 < p < ∞`, let `Ω ⊆ ℝⁿ` be open and `K ⊆ Ω` compact, and let `a, b, c` satisfy
the hypotheses of the interior Calderón–Zygmund theorem on `Ω`. There exists `C ≥ 0` such that
every `w ∈ C²(Ω)` with `w ∈ Lᵖ(Ω)` and `nonDivergenceOp a b c w ∈ Lᵖ(Ω)` obeys
`‖w‖_{Lᵖ(K)} + ‖Dw‖_{Lᵖ(K)} + ‖D²w‖_{Lᵖ(K)} ≤ C (‖ℒ_{a,b,c} w‖_{Lᵖ(Ω)} + ‖w‖_{Lᵖ(Ω)})`. -/
theorem exists_lpNorm_add_fderiv_add_iteratedFDeriv_le_of_contDiffOn
    {n : ℕ} {p : ℝ≥0∞} (hn : 0 < n) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKΩ : K ⊆ Omega)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hcont : ContinuousOn a Omega)
    (hell : ∀ x ∈ Omega, ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β)
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiffOn ℝ 2 w Omega →
        MemLp w p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        MemLp (nonDivergenceOp a b c w) p
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        lpNorm w p (volume.restrict K) + lpNorm (fderiv ℝ w) p (volume.restrict K) +
          lpNorm (iteratedFDeriv ℝ 2 w) p (volume.restrict K) ≤
          C * (lpNorm (nonDivergenceOp a b c w) p
              (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) +
            lpNorm w p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨W_set, hWo, hKW, hWcl, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK Omega.isOpen hKΩ
  let W : Opens (EuclideanSpace ℝ (Fin n)) := ⟨W_set, hWo⟩
  have hWΩ : (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ Omega := subset_closure.trans hWcl
  obtain ⟨C, hC, hcz⟩ :=
    exists_lpNorm_value_add_iteratedGradient_le_of_strongNonDivergenceOp_ae_eq (p := p)
      hn hp hp_top hK hKW (hcont.mono hWΩ) (fun x hx ↦ hell x (hWΩ hx))
      (hb.mono_measure (Measure.restrict_mono hWΩ le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hWΩ hbβ)
      (hc.mono_measure (Measure.restrict_mono hWΩ le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hWΩ hcγ)
  refine ⟨C, hC, fun {w} hw hw_lp hLw_lp ↦ ?_⟩
  obtain ⟨u_W, hu_W⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := W) (p := p) 2 Omega.isOpen hw hWc subset_closure hWcl
  have hLw_W : MemLp (nonDivergenceOp a b c w) p (volume.restrict W) :=
    hLw_lp.mono_measure (Measure.restrict_mono hWΩ le_rfl)
  set f_W : Lp ℝ p (volume.restrict W) := hLw_W.toLp (nonDivergenceOp a b c w)
  have heq_W : strongNonDivergenceOp a b c u_W =ᵐ[volume.restrict W] f_W :=
    (strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn a b c u_W (hw.mono hWΩ)
      hu_W).trans hLw_W.coeFn_toLp.symm
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have h0_eq : lpNorm w p (volume.restrict K) =
      lpNorm (Wkp.value 2 u_W) p (volume.restrict K) :=
    (lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hKW hu_W)).symm
  have h1_eq : lpNorm (fderiv ℝ w) p (volume.restrict K) =
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_W)) p (volume.restrict K) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    congr 1
    refine eLpNorm_congr_norm_ae
      (((hw.continuousOn_fderiv_of_isOpen Omega.isOpen (by norm_num)).mono hKΩ).aestronglyMeasurable
        hK_meas)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hKW le_rfl)) ?_
    have hG := ae_restrict_of_ae_restrict_of_subset hKW
      (Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 u_W)
        ((hw.mono hWΩ).of_le (by norm_num)) (by simpa only [Wkp.value_succ] using hu_W))
    filter_upwards [hG] with x hx
    rw [hx, norm_iteratedGradientChain, norm_iteratedFDeriv_one]
  have h2_eq : lpNorm (iteratedFDeriv ℝ 2 w) p (volume.restrict K) =
      lpNorm (Wkp.iteratedGradient 1 u_W) p (volume.restrict K) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    congr 1
    refine eLpNorm_congr_norm_ae
      (((ContinuousOn.continuousOn_iteratedFDeriv hw Omega.isOpen le_rfl).mono
        hKΩ).aestronglyMeasurable hK_meas)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hKW le_rfl)) ?_
    have hH := ae_restrict_of_ae_restrict_of_subset hKW
      (Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u_W (hw.mono hWΩ) hu_W)
    filter_upwards [hH] with x hx
    rw [hx, norm_iteratedGradientChain]
  have hf_le : ‖f_W‖ ≤
      lpNorm (nonDivergenceOp a b c w) p
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq hLw_W.coeFn_toLp]
    exact lpNorm_mono_measure hLw_lp (Measure.restrict_mono hWΩ le_rfl)
  have hu_le : ‖Wkp.value 2 u_W‖ ≤
      lpNorm w p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq hu_W]
    exact lpNorm_mono_measure hw_lp (Measure.restrict_mono hWΩ le_rfl)
  rw [h0_eq, h1_eq, h2_eq]
  exact (hcz u_W f_W heq_W).trans (mul_le_mul_of_nonneg_left (add_le_add hf_le hu_le) hC)

/-- One-sided Aleksandrov–Bakelman–Pucci bound for strong solutions with homogeneous Dirichlet
boundary values under symmetric uniformly elliptic principal coefficients. -/
private theorem le_mul_norm_of_strongNonDivergenceOp_zero_frontier
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 0 < n) (hp : p = n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (hcont : ContinuousOn a Omega) (hsymm : ∀ x ∈ Omega, (a x).IsSymm)
    (hell : UniformlyEllipticOn Omega a lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (ū : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega))
    (hu_cont : ContinuousOn ū (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hfront : ∀ z ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))), ū z ≤ 0)
    (hū : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega] ū)
    (heq : strongNonDivergenceOp a 0 0 u =ᵐ[volume.restrict Omega] f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Omega) :
    ū x ≤ diam (Omega : Set (EuclideanSpace ℝ (Fin n))) /
        ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (n : ℝ)⁻¹ * lam) *
      ‖f‖ := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hp_card : p = Fintype.card (Fin n) := by rw [hcard, hp]
  have hlam : 0 < lam := hell.pos
  have ha_posDef : ∀ᵐ y ∂volume.restrict (upperContactSet ū Omega), (a y).PosDef :=
    ae_restrict_of_ae_restrict_of_subset upperContactSet_subset
      ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun y hyΩ ↦
        hell.posDef hyΩ (hsymm y hyΩ))
  have hf_le : ∀ᵐ y ∂volume.restrict (upperContactSet ū Omega),
      f y ≤ ∑ i, ∑ j, a y i j * Wkp.iteratedGradient 1 u y (EuclideanSpace.single j 1) i := by
    refine ae_restrict_of_ae_restrict_of_subset upperContactSet_subset ?_
    filter_upwards [heq, ae_restrict_mem Omega.isOpen.measurableSet] with y hy hyΩ
    rw [← hy, strongNonDivergenceOp_apply]
    simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    have hswap : ∑ i, ∑ j, a y i j * Wkp.iteratedGradient 1 u y (EuclideanSpace.single i 1) j =
        ∑ i, ∑ j, a y i j * Wkp.iteratedGradient 1 u y (EuclideanSpace.single j 1) i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [(hsymm y hyΩ).apply j i]
    exact hswap.le
  set q : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹
  have hq_meas : AEStronglyMeasurable q
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    aestronglyMeasurable_negPart_div_det_rpow
      (hcont.aestronglyMeasurable Omega.isOpen.measurableSet) (Lp.aestronglyMeasurable f)
  have hq_dom : ∀ᵐ y ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ‖q y‖ ≤ ‖(lam⁻¹ • (f : EuclideanSpace ℝ (Fin n) → ℝ)) y‖ := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with y hyΩ
    have hdet_ge : lam ^ Fintype.card (Fin n) ≤ (a y).det :=
      hell.pow_card_le_det hyΩ (hsymm y hyΩ)
    have hrpow_ge : lam ≤ (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹ := by
      have h1 := Real.rpow_le_rpow (pow_nonneg hlam.le _) hdet_ge
        (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (Fin n))))
      rwa [Real.pow_rpow_inv_natCast hlam.le (by rw [hcard]; exact hn.ne')] at h1
    have hq_nonneg : 0 ≤ q y :=
      div_nonneg (negPart_nonneg _)
        (hlam.le.trans hrpow_ge)
    rw [Real.norm_of_nonneg hq_nonneg, Pi.smul_apply, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.2 hlam.le), Real.norm_eq_abs]
    calc (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹
        ≤ (f y)⁻ / lam := div_le_div_of_nonneg_left (negPart_nonneg _) hlam hrpow_ge
      _ ≤ |f y| / lam := by
          gcongr
          rw [negPart_def]
          exact max_le (neg_le_abs _) (abs_nonneg _)
      _ = lam⁻¹ * |f y| := div_eq_inv_mul _ _
  have hdom_lp : MemLp (lam⁻¹ • (f : EuclideanSpace ℝ (Fin n) → ℝ))
      (Fintype.card (Fin n)) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [← hp_card]
    exact (Lp.memLp f).const_smul lam⁻¹
  have hq_lpΩ : MemLp q (Fintype.card (Fin n))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    hdom_lp.mono hq_meas hq_dom
  have hq_lpΓ : MemLp q (Fintype.card (Fin n)) (volume.restrict (upperContactSet ū Omega)) :=
    hq_lpΩ.mono_measure (Measure.restrict_mono upperContactSet_subset le_rfl)
  have habp := le_add_mul_eLpNorm_negPart_div_det_rpow_of_wkp hΩb hp_card u hu_cont hū
    ha_posDef hf_le hq_lpΓ hfront hx
  rw [zero_add] at habp
  have hq_norm_le : (eLpNorm q (Fintype.card (Fin n))
      (volume.restrict (upperContactSet ū Omega))).toReal ≤ lam⁻¹ * ‖f‖ := by
    calc (eLpNorm q (Fintype.card (Fin n))
            (volume.restrict (upperContactSet ū Omega))).toReal
        ≤ (eLpNorm q (Fintype.card (Fin n))
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))).toReal :=
          ENNReal.toReal_mono hq_lpΩ.eLpNorm_ne_top
            (eLpNorm_mono_measure q (Measure.restrict_mono upperContactSet_subset le_rfl))
      _ ≤ (eLpNorm (lam⁻¹ • (f : EuclideanSpace ℝ (Fin n) → ℝ)) (Fintype.card (Fin n))
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))).toReal :=
          ENNReal.toReal_mono hdom_lp.eLpNorm_ne_top (eLpNorm_mono_ae hq_meas hq_dom)
      _ = lam⁻¹ * ‖f‖ := by
          rw [← hp_card, toReal_eLpNorm, lpNorm_const_smul,
            coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hlam.le),
            ← Lp.norm_eq_lpNorm_of_ae_eq Filter.EventuallyEq.rfl]
  have hω_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hcoef_nonneg : 0 ≤ diam (Omega : Set (EuclideanSpace ℝ (Fin n))) /
      ((Fintype.card (Fin n) : ℝ) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^
          (Fintype.card (Fin n) : ℝ)⁻¹) :=
    div_nonneg diam_nonneg (by positivity)
  refine habp.trans ?_
  calc diam (Omega : Set (EuclideanSpace ℝ (Fin n))) /
          ((Fintype.card (Fin n) : ℝ) *
            (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^
              (Fintype.card (Fin n) : ℝ)⁻¹) *
          (eLpNorm q (Fintype.card (Fin n))
            (volume.restrict (upperContactSet ū Omega))).toReal
      ≤ diam (Omega : Set (EuclideanSpace ℝ (Fin n))) /
          ((Fintype.card (Fin n) : ℝ) *
            (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^
              (Fintype.card (Fin n) : ℝ)⁻¹) * (lam⁻¹ * ‖f‖) :=
        mul_le_mul_of_nonneg_left hq_norm_le hcoef_nonneg
    _ = _ := by
        rw [hcard, inv_mul_eq_div, div_mul_div_comm, ← div_mul_eq_mul_div]

/-- **Coercive homogeneous-Dirichlet `W^{2,n}(V)` interior bound.**
Suppose `n ≥ 2` and `Ω ⊆ ℝⁿ` is bounded and open, and let `a` be continuous, pointwise symmetric,
and uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ`. For every open `V ≤ Ω` with
`closure V ⊆ Ω`, there exists `C_V ≥ 0` such that every `u ∈ W^{2,n}(Ω)` admitting a representative
`ū ∈ C⁰(closure Ω)` with `ū = 0` on `frontier Ω` and solving
`strongNonDivergenceOp a 0 0 u = f ∈ Lⁿ(Ω)` almost everywhere on `Ω` satisfies
`‖Wkp.restrictL hV 2 u‖ ≤ C_V ‖f‖`. -/
theorem exists_norm_restrictL_le_of_strongNonDivergenceOp_zero_frontier
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) (hp : p = n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (hcont : ContinuousOn a Omega) (hsymm : ∀ x ∈ Omega, (a x).IsSymm)
    (hell : UniformlyEllipticOn Omega a lam Lam)
    {V : Opens (EuclideanSpace ℝ (Fin n))} (hV : V ≤ Omega)
    (hVcl : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ Omega) :
    ∃ C_V : ℝ, 0 ≤ C_V ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
        (ū : EuclideanSpace ℝ (Fin n) → ℝ)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
        ContinuousOn ū (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ z ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))), ū z = 0) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega] ū →
        strongNonDivergenceOp a 0 0 u =ᵐ[volume.restrict Omega] f →
        ‖Wkp.restrictL hV 2 u‖ ≤ C_V * ‖f‖ := by
  have hn_pos : 0 < n := by omega
  have hp1 : 1 < p := by rw [hp]; exact_mod_cast hn
  have hp_top : p ≠ ⊤ := by rw [hp]; exact ENNReal.natCast_ne_top n
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hΩb.subset (SetLike.coe_subset_coe.2 hV)).isCompact_closure
  obtain ⟨C₁, hC₁, hcz⟩ := exists_norm_restrictL_le_of_strongNonDivergenceOp_ae_eq
    (p := p) (b := 0) (β := 0) (c := 0) (γ := 0) hn_pos hp1 hp_top hV hVc hVcl hcont
    (fun x hx ↦ ⟨lam, hell.pos, hell.lower_bound hx⟩)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by simp)
  set K_abp : ℝ := diam (Omega : Set (EuclideanSpace ℝ (Fin n))) /
    ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (n : ℝ)⁻¹ * lam)
  have hω_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hlam : 0 < lam := hell.pos
  have hK_nonneg : 0 ≤ K_abp := div_nonneg diam_nonneg (by positivity)
  set C₂ : ℝ := volume.real (Omega : Set (EuclideanSpace ℝ (Fin n))) ^ p.toReal⁻¹ * K_abp
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  refine ⟨C₁ * (1 + C₂), by positivity, fun u ū f hu_cont hfront hū heq ↦ ?_⟩
  have habs : ∀ x ∈ Omega, |ū x| ≤ K_abp * ‖f‖ := by
    intro x hx
    have hupper := le_mul_norm_of_strongNonDivergenceOp_zero_frontier hn_pos hp hΩb hcont hsymm
      hell u ū f hu_cont (fun z hz ↦ (hfront z hz).le) hū heq hx
    have hū_neg : (Wkp.value 2 (-u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
        -ū := by
      rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
      exact (Lp.coeFn_neg (Wkp.value 2 u)).trans hū.neg
    have heq_neg : strongNonDivergenceOp a 0 0 (-u) =ᵐ[volume.restrict Omega] (-f : Lp ℝ p _) :=
      (strongNonDivergenceOp_neg_ae a 0 0 u).trans
        (heq.neg.trans (Lp.coeFn_neg f).symm)
    have hlower := le_mul_norm_of_strongNonDivergenceOp_zero_frontier hn_pos hp hΩb hcont hsymm
      hell (-u) (-ū) (-f) hu_cont.neg (fun z hz ↦ by simp [hfront z hz]) hū_neg heq_neg hx
    rw [Pi.neg_apply, norm_neg] at hlower
    exact abs_le.2 ⟨by linarith, hupper⟩
  have hval_bound : ‖Wkp.value 2 u‖ ≤ C₂ * ‖f‖ := by
    have hmem := Lp.memLp (Wkp.value 2 u)
    have htoLp : hmem.toLp (Wkp.value 2 u) = Wkp.value 2 u := Lp.toLp_coeFn _ _
    have hbound := hmem.norm_toLp_le_measureReal_rpow_mul hp_top hΩb.measure_lt_top.ne
      (M := K_abp * ‖f‖) (by
        filter_upwards [hū, ae_restrict_mem Omega.isOpen.measurableSet] with x hux hxΩ
        rw [hux, Real.norm_eq_abs]
        exact habs x hxΩ)
    rw [htoLp, ← mul_assoc] at hbound
    exact hbound
  calc ‖Wkp.restrictL hV 2 u‖
      ≤ C₁ * (‖f‖ + ‖Wkp.value 2 u‖) := hcz u f heq
    _ ≤ C₁ * (‖f‖ + C₂ * ‖f‖) := mul_le_mul_of_nonneg_left (by linarith) hC₁
    _ = C₁ * (1 + C₂) * ‖f‖ := by ring

end ClassicalAndDirichlet

/-! ### Positive quadratic witness and sharpness without uniform ellipticity -/

section Sharpness

/-- Pointwise norm of the second iterated Fréchet derivative of `q(x) = (1 / 2) ‖x‖²` in positive
dimension: `‖D²q(x)‖ = 1` everywhere. -/
private theorem norm_iteratedFDeriv_two_half_norm_sq {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x‖ = 1 := by
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hsmul : q = (1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 := rfl
  have hsnd : fderiv ℝ (fderiv ℝ q) x =
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    rw [hsmul, fderiv_fderiv_const_smul, fderiv_norm_sq,
      fderiv_const_smul L.differentiableAt, L.fderiv]
    ext u v
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, L]
    ring
  have hnorm_eq : ‖iteratedFDeriv ℝ 2 q x‖ = ‖fderiv ℝ (fderiv ℝ q) x‖ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  rw [hnorm_eq, hsnd]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun u v ↦ ?_
    simpa [Real.norm_eq_abs, one_mul] using abs_real_inner_le_norm u v
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have h1 := (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).le_opNorm₂ e₀ e₀
    have heval : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) e₀ e₀‖ = 1 := by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, he₀]
      norm_num
    rwa [heval, he₀, mul_one, mul_one] at h1

/-- Active positive witness for the classical and strong Calderón–Zygmund estimates on
`B₁(0) ⊂ B₂(0)` in dimension `n ≥ 1` for `1 ≤ p < ∞`: the smooth quadratic
`q(x) = (1 / 2) ‖x‖²` satisfies `q ∈ Lᵖ(B₂(0))`, `ℒ_{1,0,0} q ∈ Lᵖ(B₂(0))`, and strictly positive
Hessian norm `‖D²q‖_{Lᵖ(B₁(0))} = |B₁(0)|^{1/p} > 0`. -/
theorem memLp_and_pos_lpNorm_iteratedFDeriv_half_norm_sq {n : ℕ} {p : ℝ≥0∞}
    (hn : 0 < n) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) :
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ContDiff ℝ ∞ q ∧
      MemLp q p (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 2)) ∧
      MemLp (nonDivergenceOp (fun _ ↦ 1) 0 0 q) p
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 2)) ∧
      lpNorm (iteratedFDeriv ℝ 2 q) p (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) =
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ p.toReal⁻¹ ∧
      0 < lpNorm (iteratedFDeriv ℝ 2 q) p
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  intro q
  have hq_smooth : ContDiff ℝ ∞ q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hq_lp : MemLp q p (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 2)) :=
    MemLp.of_bound (hq_smooth.continuous.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) 2
      ((ae_restrict_iff' measurableSet_ball).2 <| Filter.Eventually.of_forall fun x hx ↦ by
        have hx2 : ‖x‖ ≤ 2 := (mem_ball_zero_iff.1 hx).le
        dsimp only [q]
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [norm_nonneg x])
  have hLq_eq : nonDivergenceOp (fun _ ↦ 1) 0 0 q = fun _ ↦ (n : ℝ) :=
    funext (nonDivergenceOp_one_zero_zero_half_norm_sq n)
  have hLq_lp : MemLp (nonDivergenceOp (fun _ ↦ 1) 0 0 q) p
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 2)) := by
    rw [hLq_eq]
    exact memLp_const (n : ℝ)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hnorm_eq : lpNorm (iteratedFDeriv ℝ 2 q) p
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ p.toReal⁻¹ := by
    have heLp : eLpNorm (iteratedFDeriv ℝ 2 q) p
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) =
        eLpNorm (1 : EuclideanSpace ℝ (Fin n) → ℝ) p
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
      refine eLpNorm_congr_norm_ae
        ((hq_smooth.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self)
        aestronglyMeasurable_const
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_iteratedFDeriv_two_half_norm_sq hn x, Pi.one_apply, norm_one]
    rw [← toReal_eLpNorm, heLp, toReal_eLpNorm, lpNorm_one' hp0 hp_top,
      measureReal_restrict_apply_univ]
  have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨hq_smooth, hq_lp, hLq_lp, hnorm_eq, ?_⟩
  rw [hnorm_eq]
  exact Real.rpow_pos_of_pos hvol_pos _

/-- The degenerate zero coefficient field fails `UniformlyEllipticOn` on every nonempty domain in
positive dimension. -/
theorem not_uniformlyEllipticOn_zero {X : Type*} {n : ℕ} (hn : 0 < n) {Ω : Set X}
    (hΩ : Ω.Nonempty) (lam Lam : ℝ) :
    ¬ UniformlyEllipticOn Ω (0 : X → Matrix (Fin n) (Fin n) ℝ) lam Lam := by
  intro h
  obtain ⟨x, hx⟩ := hΩ
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hlow := h.lower_bound hx e₀
  simp only [Pi.zero_apply, Matrix.toQuadraticForm'_apply, Matrix.zero_mulVec, dotProduct_zero,
    he₀, one_pow, mul_one] at hlow
  linarith [h.pos]

/-- Failure of pure Calderón–Zygmund Hessian bounds without uniform ellipticity: for the degenerate
zero matrix field `a = 0` in dimension `n ≥ 1` and `1 ≤ p < ∞`, no constant `C` can satisfy
`‖D²q‖_{Lᵖ(B₁(0))} ≤ C ‖ℒ_{0,0,0} q‖_{Lᵖ(B₂(0))}` for `q(x) = (1 / 2) ‖x‖²`. -/
theorem not_exists_lpNorm_iteratedFDeriv_half_norm_sq_le_nonDivergenceOp_zero
    {n : ℕ} {p : ℝ≥0∞} (hn : 0 < n) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ¬ ∃ C : ℝ,
      lpNorm (iteratedFDeriv ℝ 2 fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) p
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
      C * lpNorm (nonDivergenceOp 0 0 0 fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) p
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 2)) := by
  rintro ⟨C, hC⟩
  have hpos := (memLp_and_pos_lpNorm_iteratedFDeriv_half_norm_sq hn hp1 hp_top).2.2.2.2
  have hzero : (nonDivergenceOp 0 0 0 fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      0 := by
    ext x
    simp [nonDivergenceOp_apply]
  rw [hzero, lpNorm_zero, mul_zero] at hC
  linarith

end Sharpness

end PDE

end TauCeti
