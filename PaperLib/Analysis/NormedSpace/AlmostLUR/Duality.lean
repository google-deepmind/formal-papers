module

public import PaperLib.Analysis.NormedSpace.AlmostLUR.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.LinearIsometry
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Norming
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Dual and Bidual Characterization Theorems for Almost LUR Points

This module proves the complete dual equivalence for sphere-rotund / `w*`-ALUR functionals
(`NormedSpace.tfae_isSphereRotundPoint_strongDual`), the Eberlein--Šmulian cluster-to-subsequence
upgrade (`NormedSpace.tendsto_subseq_toWeakSpace_of_forall_weakStar_cluster`), the eight-way bidual
characterization of nearly rotund and CWALUR points (`NormedSpace.tfae_isNearlyRotundPoint_bidual`),
and positive and sharpness witnesses on `ℝ`, `EuclideanSpace ℝ (Fin 2)`, `WithLp ⊤ (ℝ × ℝ)`, and
`StrongDual ℝ (WithLp 1 (ℝ × ℝ))`.

## Main declarations

* `NormedSpace.tfae_isSphereRotundPoint_strongDual`: six-way equivalence between sphere rotundity,
  `w*`-ALUR, asymptotic norming by `B_E`, nested-ball `w*`-convergence, nested-ball uniqueness,
  and affine half-space unions.
* `NormedSpace.tendsto_subseq_toWeakSpace_of_forall_weakStar_cluster`: cluster-to-subsequence
  upgrade via metrizability of separable weakly compact sets.
* `NormedSpace.tfae_isNearlyRotundPoint_bidual`: eight-way bidual equivalence for nearly rotund
  and CWALUR points.
* Positive and sharpness witnesses on `ℝ`, `EuclideanSpace ℝ (Fin 2)`, `WithLp ⊤ (ℝ × ℝ)`, and
  `StrongDual ℝ (WithLp 1 (ℝ × ℝ))`.

## References

* Constantin Zalinescu, *On the definition of "almost LUR (ALUR)" notion*, arXiv:2502.11637
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal

namespace NormedSpace

section SharedHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma weakStar_cluster_bound {u' : ℕ → StrongDual ℝ F} {y' : StrongDual ℝ F}
    (hcluster : MapClusterPt (StrongDual.toWeakDual y') atTop
      (fun n ↦ StrongDual.toWeakDual (u' n)))
    (v : F) {a : ℝ} (hle : a ≤ liminf (fun n ↦ u' n v) atTop)
    (hb : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ u' n v)) : a ≤ y' v := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, a - ε / 2 < u' n v :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le (sub_lt_self a (half_pos hε)) hle) hb
  have hfreq_ball : ∃ᶠ n in atTop, u' n v < y' v + ε / 2 := by
    have hnhds : {φ : WeakDual ℝ F | φ v < y' v + ε / 2} ∈ 𝓝 (StrongDual.toWeakDual y') :=
      (isOpen_lt (WeakDual.continuous_eval continuous_id v) continuous_const).mem_nhds
        (lt_add_of_pos_right _ (half_pos hε))
    exact (hcluster.frequently hnhds).mono fun _ hn ↦ hn
  obtain ⟨n, h1, h2⟩ := (hev.and_frequently hfreq_ball).exists
  linarith

private lemma mapClusterPt_mem_closedBall {u' : ℕ → StrongDual ℝ F} (hu' : ∀ n, ‖u' n‖ ≤ 1)
    {yw : WeakDual ℝ F}
    (hcl : MapClusterPt yw atTop (fun n ↦ StrongDual.toWeakDual (u' n))) :
    ‖WeakDual.toStrongDual yw‖ ≤ 1 := by
  have hcomp : IsCompact (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ F) 1) :=
    WeakDual.isCompact_closedBall 0 1
  have hmem : ∀ᶠ n in atTop, StrongDual.toWeakDual (u' n) ∈
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ F) 1 :=
    Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.2 (hu' n)
  exact mem_closedBall_zero_iff.1 (hcomp.isClosed.mem_of_mapClusterPt hcl hmem)

private lemma norm_midpoint_eq_one_of_limLiminf {x' : StrongDual ℝ F} (hx' : ‖x'‖ = 1)
    {u' : ℕ → StrongDual ℝ F} {v : ℕ → F} (hv : ∀ m, ‖v m‖ ≤ 1)
    (hlim : IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (u' n + x')) (v m)) 1)
    {y' : StrongDual ℝ F} (hy' : ‖y'‖ ≤ 1)
    (hcl : MapClusterPt (StrongDual.toWeakDual y') atTop
      (fun n ↦ StrongDual.toWeakDual (u' n))) :
    ‖(1 / 2 : ℝ) • (y' + x')‖ = 1 := by
  rw [Filter.isLimLiminf_iff] at hlim
  have hmid_norm_le : ‖(1 / 2 : ℝ) • (y' + x')‖ ≤ 1 := by
    calc ‖(1 / 2 : ℝ) • (y' + x')‖ = (1 / 2 : ℝ) * ‖y' + x'‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (‖y'‖ + ‖x'‖) := by gcongr; exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (1 + 1) := by linarith
      _ = 1 := by norm_num
  have hmid_le (m : ℕ) : liminf (fun n ↦ ((1 / 2 : ℝ) • (u' n + x')) (v m)) atTop ≤
      ‖(1 / 2 : ℝ) • (y' + x')‖ := by
    have hcl_mid : MapClusterPt (StrongDual.toWeakDual ((1 / 2 : ℝ) • (y' + x'))) atTop
        (fun n ↦ StrongDual.toWeakDual ((1 / 2 : ℝ) • (u' n + x'))) := by
      have hcont : Continuous (fun φ : WeakDual ℝ F ↦
          (1 / 2 : ℝ) • (φ + StrongDual.toWeakDual x')) :=
        (continuous_id.add continuous_const).const_smul (1 / 2 : ℝ)
      have h := hcl.tendsto_comp (hcont.tendsto (StrongDual.toWeakDual y'))
      simpa [Function.comp_def] using h
    have h1 := weakStar_cluster_bound hcl_mid (v m) le_rfl (hlim.1 m).1
    have h2 : ((1 / 2 : ℝ) • (y' + x')) (v m) ≤ ‖(1 / 2 : ℝ) • (y' + x')‖ :=
      (le_abs_self _).trans ((((1 / 2 : ℝ) • (y' + x')).le_opNorm _).trans <|
        mul_le_of_le_one_right (norm_nonneg _) (hv m))
    exact h1.trans h2
  exact le_antisymm hmid_norm_le (le_of_tendsto hlim.2 (Eventually.of_forall hmid_le))

private lemma isLimLiminf_of_asymptoticallyNormed {x' : StrongDual ℝ F} (hx' : ‖x'‖ ≤ 1)
    {u' : ℕ → StrongDual ℝ F} (hu' : ∀ n, ‖u' n‖ ≤ 1)
    (hasym : IsAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (u' n + x'))
      (inclusionInDoubleDual ℝ F '' closedBall (0 : F) 1)) :
    ∃ v : ℕ → F, (∀ m, ‖v m‖ ≤ 1) ∧
      IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (u' n + x')) (v m)) 1 := by
  rw [isAsymptoticallyNormed_image_inclusionInDoubleDual_iff] at hasym
  have hchoice : ∀ m : ℕ, ∃ v : F, ‖v‖ ≤ 1 ∧ ∃ N : ℕ, ∀ n ≥ N,
      1 - 1 / ((m : ℝ) + 1) < ((1 / 2 : ℝ) • (u' n + x')) v := by
    intro m
    obtain ⟨v, hv, N, hN⟩ := hasym (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨v, mem_closedBall_zero_iff.1 hv, N, hN⟩
  choose v hv N hN using hchoice
  have hnorm_row (m n : ℕ) : ((1 / 2 : ℝ) • (u' n + x')) (v m) ≤ 1 := by
    calc ((1 / 2 : ℝ) • (u' n + x')) (v m)
        ≤ ‖((1 / 2 : ℝ) • (u' n + x')) (v m)‖ := le_abs_self _
      _ ≤ ‖(1 / 2 : ℝ) • (u' n + x')‖ * ‖v m‖ := ((1 / 2 : ℝ) • (u' n + x')).le_opNorm _
      _ ≤ ((1 / 2 : ℝ) * (‖u' n‖ + ‖x'‖)) * 1 := by
          gcongr
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          · exact hv m
      _ ≤ ((1 / 2 : ℝ) * (1 + 1)) * 1 := by gcongr; exact hu' n
      _ = 1 := by norm_num
  refine ⟨v, hv, Filter.isLimLiminf_of_eventually_ge_le
    (by simpa only [sub_zero, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds
    (fun m ↦ eventually_atTop.2 ⟨N m, fun n hn ↦ (hN m n hn).le⟩)
    (fun m ↦ Eventually.of_forall (hnorm_row m))⟩

private lemma isLimLiminf_of_unboundedNestedBalls {x' : StrongDual ℝ F} (hx' : ‖x'‖ = 1)
    {c : ℕ → F} {r : ℕ → ℝ} (hr : IsUnboundedNestedBalls c r)
    (hx_bdd : BddBelow (x' '' ⋃ n, ball (c n) (r n)))
    {y' : ℕ → StrongDual ℝ F} (hy' : ∀ n, ‖y' n‖ = 1)
    (hy_bdd : BddBelow (Set.range fun n ↦ sInf (y' n '' ball (c n) (r n)))) :
    ∃ v : ℕ → F, (∀ m, ‖v m‖ ≤ 1) ∧
      IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (y' n + x')) (v m)) 1 := by
  obtain ⟨hr_pos, hr_ball, _, hr_top⟩ := isUnboundedNestedBalls_iff.1 hr
  obtain ⟨C₁, hC₁⟩ := hx_bdd
  obtain ⟨C₂, hC₂⟩ := hy_bdd
  let C : ℝ := min C₁ C₂ - ‖c 0‖
  let v : ℕ → F := fun m ↦ (r m)⁻¹ • (c m - c 0)
  have hv_norm (m : ℕ) : ‖v m‖ ≤ 1 := by
    have hc0 : c 0 ∈ ball (c m) (r m) := hr_ball (Nat.zero_le m) (mem_ball_self (hr_pos 0))
    have hm_pos : 0 < r m := hr_pos m
    rw [norm_smul_of_nonneg (inv_nonneg.2 hm_pos.le), inv_mul_le_one₀ hm_pos]
    rw [mem_ball_iff_norm] at hc0
    simpa [norm_sub_rev] using hc0.le
  have hball_le (f' : StrongDual ℝ F) (hf' : ‖f'‖ = 1) {m n : ℕ} (hmn : m ≤ n) :
      sInf (f' '' ball (c n) (r n)) ≤ sInf (f' '' ball (c m) (r m)) := by
    refine csInf_le_csInf ?_ ((nonempty_ball.2 (hr_pos m)).image _) (Set.image_mono (hr_ball hmn))
    refine ⟨f' (c n) - r n * ‖f'‖, fun _ ⟨z, hz, hz_eq⟩ ↦ ?_⟩
    rw [← hz_eq]
    have htri : f' (c n) - f' z ≤ ‖f'‖ * r n := by
      calc f' (c n) - f' z = f' (c n - z) := (map_sub _ _ _).symm
        _ ≤ ‖f' (c n - z)‖ := le_abs_self _
        _ ≤ ‖f'‖ * ‖c n - z‖ := f'.le_opNorm _
        _ = ‖f'‖ * ‖z - c n‖ := by rw [norm_sub_rev]
        _ ≤ ‖f'‖ * r n := mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hz).le (norm_nonneg _)
    linarith
  have hy_low (m n : ℕ) (hmn : m ≤ n) : 1 + C / r m ≤ y' n (v m) := by
    have hinf_le := hball_le (y' n) (hy' n) hmn
    have hn_eq : sInf (y' n '' ball (c n) (r n)) = y' n (c n) - r n := by
      rw [sInf_image_ball_eq (y' n) (c n) (hr_pos n), hy' n, mul_one]
    have hC2 : C₂ ≤ y' n (c n) - r n := by
      simpa only [hn_eq] using hC₂ (mem_range_self n)
    have hm_eq : sInf (y' n '' ball (c m) (r m)) = y' n (c m) - r m := by
      rw [sInf_image_ball_eq (y' n) (c m) (hr_pos m), hy' n, mul_one]
    have hc0_bound : y' n (c 0) ≤ ‖c 0‖ :=
      (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs, hy' n, one_mul] using (y' n).le_opNorm (c 0))
    have hC_sub : C₂ - ‖c 0‖ ≤ y' n (c m - c 0) - r m := by
      rw [hn_eq, hm_eq] at hinf_le
      rw [map_sub]
      linarith
    have hm_pos : 0 < r m := hr_pos m
    have hC_le : C ≤ C₂ - ‖c 0‖ := sub_le_sub_right (min_le_right _ _) _
    have h1 : r m + C ≤ y' n (c m - c 0) := by linarith
    calc 1 + C / r m = (r m + C) / r m := by field_simp [hm_pos.ne']
      _ ≤ y' n (c m - c 0) / r m := by gcongr
      _ = y' n (v m) := by simp [v, div_eq_inv_mul]
  have hx_low (m : ℕ) : 1 + C / r m ≤ x' (v m) := by
    have hball_ge : C₁ ≤ x' (c m) - r m := by
      have hsub : C₁ ≤ sInf (x' '' ball (c m) (r m)) := by
        refine le_csInf ((nonempty_ball.2 (hr_pos m)).image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hC₁ ⟨z, mem_iUnion.2 ⟨m, hz⟩, rfl⟩
      rwa [sInf_image_ball_eq x' (c m) (hr_pos m), hx', mul_one] at hsub
    have hc0_bound : x' (c 0) ≤ ‖c 0‖ :=
      (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs, hx', one_mul] using x'.le_opNorm (c 0))
    have hm_pos : 0 < r m := hr_pos m
    have hC_le : C ≤ C₁ - ‖c 0‖ := sub_le_sub_right (min_le_left _ _) _
    have h1 : r m + C ≤ x' (c m - c 0) := by rw [map_sub]; linarith
    calc 1 + C / r m = (r m + C) / r m := by field_simp [hm_pos.ne']
      _ ≤ x' (c m - c 0) / r m := by gcongr
      _ = x' (v m) := by simp [v, div_eq_inv_mul]
  have hasym : IsAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (y' n + x'))
      (inclusionInDoubleDual ℝ F '' closedBall (0 : F) 1) := by
    rw [isAsymptoticallyNormed_image_inclusionInDoubleDual_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hr_top.eventually_gt_atTop (|C| / ε))
    have hcr : -ε < C / r m := by
      have hr_pos' : 0 < r m := hr_pos m
      have h1 : |C| < r m * ε := (div_lt_iff₀ hε).1 (hm m le_rfl)
      have h2 : -|C| ≤ C := neg_abs_le C
      rw [lt_div_iff₀ hr_pos']
      linarith
    refine ⟨v m, mem_closedBall_zero_iff.2 (hv_norm m), m, fun n hn ↦ ?_⟩
    have h1 := hy_low m n hn
    have h2 := hx_low m
    have havg : ((1 / 2 : ℝ) • (y' n + x')) (v m) = (y' n (v m) + x' (v m)) / 2 := by
      simp only [smul_apply, add_apply, smul_eq_mul]; ring
    linarith
  exact isLimLiminf_of_asymptoticallyNormed hx'.le (fun n ↦ (hy' n).le) hasym

private lemma exists_unboundedNestedBalls_of_norm_midpoint_eq_one (x' y' : StrongDual ℝ F)
    (hx' : ‖x'‖ = 1) (hy' : ‖y'‖ = 1) (hmid : ‖(1 / 2 : ℝ) • (x' + y')‖ = 1) :
    ∃ (c : ℕ → F) (r : ℕ → ℝ), IsUnboundedNestedBalls c r ∧
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) ∧
      BddBelow (y' '' ⋃ n, ball (c n) (r n)) ∧
      ∀ z ∈ ⋃ n, ball (c n) (r n), (-1 : ℝ) ≤ y' z := by
  let δ : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 2)
  have hδ_pos (n : ℕ) : 0 < δ n := by positivity
  have hδ_sum : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), δ i < 1 / 2 := by
    intro n
    have hgeom : ∑ i ∈ Finset.range (n + 1), ((2 : ℝ)⁻¹) ^ i =
        2 * (1 - ((2 : ℝ)⁻¹) ^ (n + 1)) := by
      rw [geom_sum_eq (by norm_num)]; ring
    calc ∑ i ∈ Finset.range (n + 1), δ i
        = (2 : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range (n + 1), ((2 : ℝ)⁻¹) ^ i := by
          simp only [δ, pow_add, mul_comm _ (((2 : ℝ)⁻¹) ^ 2), Finset.mul_sum]
      _ = (1 / 2 : ℝ) * (1 - ((2 : ℝ)⁻¹) ^ (n + 1)) := by rw [hgeom]; ring
      _ < (1 / 2 : ℝ) * 1 := by gcongr; exact sub_lt_self 1 (by positivity)
      _ = 1 / 2 := by ring
  have hchoice : ∀ n : ℕ, ∃ u : F, ‖u‖ ≤ 1 ∧ 2 - δ n < x' u + y' u := by
    intro n
    have hlt : 1 - δ n / 2 < ‖(1 / 2 : ℝ) • (x' + y')‖ := by rw [hmid]; linarith [hδ_pos n]
    obtain ⟨u, hu, hfu⟩ := ((1 / 2 : ℝ) • (x' + y')).exists_lt_apply_of_lt_opNorm hlt
    rcases le_total 0 (((1 / 2 : ℝ) • (x' + y')) u) with h0 | h0
    · rw [Real.norm_of_nonneg h0] at hfu
      have huv : ((1 / 2 : ℝ) • (x' + y')) u = (x' u + y' u) / 2 := by
        simp only [smul_apply, add_apply, smul_eq_mul]; ring
      exact ⟨u, hu.le, by linarith⟩
    · rw [Real.norm_of_nonpos h0] at hfu
      have huv : -(((1 / 2 : ℝ) • (x' + y')) u) = (x' (-u) + y' (-u)) / 2 := by
        simp only [map_neg, smul_apply, add_apply, smul_eq_mul]; ring
      exact ⟨-u, by simpa using hu.le, by linarith⟩
  choose u hu hu_sum using hchoice
  have hu_x (n : ℕ) : 1 - δ n < x' (u n) := by
    have hyu : y' (u n) ≤ 1 :=
      (le_abs_self _).trans ((y'.le_opNorm _).trans (by rw [hy', one_mul]; exact hu n))
    linarith [hu_sum n]
  have hu_y (n : ℕ) : 1 - δ n < y' (u n) := by
    have hxu : x' (u n) ≤ 1 :=
      (le_abs_self _).trans ((x'.le_opNorm _).trans (by rw [hx', one_mul]; exact hu n))
    linarith [hu_sum n]
  let c : ℕ → F := fun n ↦ ∑ i ∈ Finset.range (n + 1), u i
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1 + ∑ i ∈ Finset.range (n + 1), δ i
  have hr_pos (n : ℕ) : 0 < r n := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range (n + 1), δ i := Finset.sum_nonneg fun i _ ↦ (hδ_pos i).le
    linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun n ↦ by
    simp only [r, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith [hδ_pos (n + 1)]
  have hr_top : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    have hsum : 0 ≤ ∑ i ∈ Finset.range (n + 1), δ i := Finset.sum_nonneg fun i _ ↦ (hδ_pos i).le
    dsimp [r]; linarith
  have hball_mono : Monotone (fun n ↦ ball (c n) (r n)) := by
    refine monotone_nat_of_le_succ fun n z hz ↦ ?_
    rw [mem_ball_iff_norm] at hz ⊢
    have hc_step : c (n + 1) = c n + u (n + 1) := by simp [c, Finset.sum_range_succ]
    have hr_step : r (n + 1) = r n + 1 + δ (n + 1) := by
      simp only [r, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring
    calc ‖z - c (n + 1)‖ = ‖(z - c n) - u (n + 1)‖ := by rw [hc_step]; abel_nf
      _ ≤ ‖z - c n‖ + ‖u (n + 1)‖ := norm_sub_le _ _
      _ < r n + 1 := add_lt_add_of_lt_of_le hz (hu (n + 1))
      _ < r (n + 1) := by rw [hr_step]; linarith [hδ_pos (n + 1)]
  have hnest : IsUnboundedNestedBalls c r :=
    isUnboundedNestedBalls_iff.2 ⟨hr_pos, hball_mono, hr_mono, hr_top⟩
  have hball_low (f' : StrongDual ℝ F) (hf' : ‖f'‖ = 1) (hfu : ∀ i, 1 - δ i < f' (u i)) :
      ∀ z ∈ ⋃ n, ball (c n) (r n), (-1 : ℝ) ≤ f' z := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    have hinf_gt : (-1 : ℝ) < sInf (f' '' ball (c n) (r n)) := by
      rw [sInf_image_ball_eq f' (c n) (hr_pos n), hf', mul_one]
      have hsum_eq : f' (c n) - r n = ∑ i ∈ Finset.range (n + 1), (f' (u i) - 1 - δ i) := by
        simp only [c, r, map_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        push_cast; ring
      have hterm_gt : ∑ i ∈ Finset.range (n + 1), (-2 * δ i) <
          ∑ i ∈ Finset.range (n + 1), (f' (u i) - 1 - δ i) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ n)⟩ fun i _ ↦ by
          linarith [hfu i]
      have hsum2 :
          ∑ i ∈ Finset.range (n + 1), (-2 * δ i) = -2 * ∑ i ∈ Finset.range (n + 1), δ i := by
        rw [← Finset.mul_sum]
      linarith [hδ_sum n]
    have hmem_le : sInf (f' '' ball (c n) (r n)) ≤ f' z :=
      csInf_le ⟨f' (c n) - r n * ‖f'‖, fun _ ⟨w, hw, hw_eq⟩ ↦ by
        rw [← hw_eq]
        have htri : f' (c n) - f' w ≤ ‖f'‖ * r n := by
          calc f' (c n) - f' w = f' (c n - w) := (map_sub _ _ _).symm
            _ ≤ ‖f' (c n - w)‖ := le_abs_self _
            _ ≤ ‖f'‖ * ‖c n - w‖ := f'.le_opNorm _
            _ = ‖f'‖ * ‖w - c n‖ := by rw [norm_sub_rev]
            _ ≤ ‖f'‖ * r n := mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hw).le (norm_nonneg _)
        linarith⟩ (mem_image_of_mem f' hn)
    linarith
  exact ⟨c, r, hnest,
    ⟨-1, by rintro _ ⟨z, hz, rfl⟩; exact hball_low x' hx' hu_x z hz⟩,
    ⟨-1, by rintro _ ⟨z, hz, rfl⟩; exact hball_low y' hy' hu_y z hz⟩,
    hball_low y' hy' hu_y⟩

end SharedHelpers

section DualCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dual_tfae_1_to_2 (x' : StrongDual ℝ E) (hx' : ‖x'‖ = 1)
    (h1 : IsSphereRotundPoint x') : IsWeakStarAlmostLURPoint x' := by
  rw [isWeakStarAlmostLURPoint_iff]
  refine ⟨hx', fun u' v hu' hv hlim ↦ ?_⟩
  have hcomp : IsCompact (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1) :=
    WeakDual.isCompact_closedBall 0 1
  have hmem : ∀ᶠ n in atTop, StrongDual.toWeakDual (u' n) ∈
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1 :=
    Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.2 (hu' n)
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt hmem fun yw hyw hcl ↦ ?_
  let y' : StrongDual ℝ E := WeakDual.toStrongDual yw
  have hy'_norm : ‖y'‖ ≤ 1 := by simpa [y', mem_closedBall_zero_iff] using hyw
  have hyw_eq : yw = StrongDual.toWeakDual y' := (WeakDual.toWeakDual_toStrongDual yw).symm
  rw [hyw_eq] at hcl
  have hmid := norm_midpoint_eq_one_of_limLiminf hx' hv hlim hy'_norm hcl
  have hy'_eq : x' = y' :=
    (isSphereRotundPoint_iff_forall_le_one.1 h1).2 y' hy'_norm (by rwa [add_comm])
  rw [hyw_eq, ← hy'_eq]

private lemma dual_tfae_2_to_3 (x' : StrongDual ℝ E) (h2 : IsWeakStarAlmostLURPoint x') :
    ∀ u' : ℕ → StrongDual ℝ E, (∀ n, ‖u' n‖ ≤ 1) →
      IsAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (u' n + x'))
        (inclusionInDoubleDual ℝ E '' closedBall (0 : E) 1) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x')) := by
  intro u' hu' hasym
  obtain ⟨hx', h2'⟩ := isWeakStarAlmostLURPoint_iff.1 h2
  obtain ⟨v, hv, hlim⟩ := isLimLiminf_of_asymptoticallyNormed hx'.le hu' hasym
  exact h2' u' v hu' hv hlim

private lemma dual_tfae_3_to_4 (x' : StrongDual ℝ E) (hx' : ‖x'‖ = 1)
    (h3 : ∀ u' : ℕ → StrongDual ℝ E, (∀ n, ‖u' n‖ ≤ 1) →
      IsAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (u' n + x'))
        (inclusionInDoubleDual ℝ E '' closedBall (0 : E) 1) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x'))) :
    ∀ (c : ℕ → E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      ∀ y' : ℕ → StrongDual ℝ E, (∀ n, ‖y' n‖ = 1) →
      BddBelow (Set.range fun n ↦ sInf (y' n '' ball (c n) (r n))) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (y' n)) atTop (𝓝 (StrongDual.toWeakDual x')) := by
  intro c r hr hx_bdd y' hy' hy_bdd
  obtain ⟨v, hv, hlim⟩ := isLimLiminf_of_unboundedNestedBalls hx' hr hx_bdd hy' hy_bdd
  rw [Filter.isLimLiminf_iff] at hlim
  have hasym : IsAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (y' n + x'))
      (inclusionInDoubleDual ℝ E '' closedBall (0 : E) 1) := by
    rw [isAsymptoticallyNormed_image_inclusionInDoubleDual_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := eventually_atTop.1
      (hlim.2.eventually (Ioi_mem_nhds (sub_lt_self (1 : ℝ) (half_pos hε))))
    have hlt : 1 - ε < liminf (fun n ↦ ((1 / 2 : ℝ) • (y' n + x')) (v m)) atTop := by
      linarith [hm m le_rfl]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hlt (hlim.1 m).1)
    exact ⟨v m, mem_closedBall_zero_iff.2 (hv m), N, fun n hn ↦ hN n hn⟩
  exact h3 y' (fun n ↦ (hy' n).le) hasym

private lemma dual_tfae_4_to_5 (x' : StrongDual ℝ E)
    (h4 : ∀ (c : ℕ → E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      ∀ y' : ℕ → StrongDual ℝ E, (∀ n, ‖y' n‖ = 1) →
      BddBelow (Set.range fun n ↦ sInf (y' n '' ball (c n) (r n))) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (y' n)) atTop (𝓝 (StrongDual.toWeakDual x'))) :
    ∀ (c : ℕ → E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      ∀ y' : StrongDual ℝ E, ‖y'‖ = 1 → BddBelow (y' '' ⋃ n, ball (c n) (r n)) → y' = x' := by
  intro c r hr hx_bdd y' hy' hy_bdd
  obtain ⟨hr_pos, _, _, _⟩ := isUnboundedNestedBalls_iff.1 hr
  obtain ⟨C, hC⟩ := hy_bdd
  have hy_seq_bdd : BddBelow (Set.range fun n ↦ sInf (y' '' ball (c n) (r n))) := by
    refine ⟨C, fun _ ⟨n, hn⟩ ↦ ?_⟩
    rw [← hn]
    refine le_csInf ((nonempty_ball.2 (hr_pos n)).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hC ⟨z, mem_iUnion.2 ⟨n, hz⟩, rfl⟩
  have ht := h4 c r hr hx_bdd (fun _ ↦ y') (fun _ ↦ hy') hy_seq_bdd
  have heq : StrongDual.toWeakDual y' = StrongDual.toWeakDual x' :=
    tendsto_const_nhds_iff.1 ht
  simpa only [StrongDual.toStrongDual_toWeakDual] using congrArg WeakDual.toStrongDual heq

private lemma dual_tfae_5_to_6 (x' : StrongDual ℝ E) (hx' : ‖x'‖ = 1)
    (h5 : ∀ (c : ℕ → E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      ∀ y' : StrongDual ℝ E, ‖y'‖ = 1 → BddBelow (y' '' ⋃ n, ball (c n) (r n)) → y' = x') :
    ∀ (c : ℕ → E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      (⋃ n, ball (c n) (r n)) = {z : E | sInf (x' '' ⋃ n, ball (c n) (r n)) < x' z} := by
  intro c r hr hx_bdd
  obtain ⟨hr_pos, hr_ball, _, _⟩ := isUnboundedNestedBalls_iff.1 hr
  set B : Set E := ⋃ n, ball (c n) (r n)
  set α : ℝ := sInf (x' '' B)
  have hB_open : IsOpen B := isOpen_iUnion fun _ ↦ isOpen_ball
  have hB_conv : Convex ℝ B :=
    Directed.convex_iUnion (Monotone.directed_le hr_ball) (fun n ↦ convex_ball _ _)
  have hB_sub : B ⊆ {z : E | α < x' z} := by
    intro z hz
    change α < x' z
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_ball z hn
    have hinf_le : α ≤ sInf (x' '' ball z ε) :=
      csInf_le_csInf hx_bdd ((nonempty_ball.2 hε).image x')
        (Set.image_mono (hball.trans (subset_iUnion (fun k ↦ ball (c k) (r k)) n)))
    rw [sInf_image_ball_eq x' z hε, hx', mul_one] at hinf_le
    by_contra! hle
    linarith
  refine Subset.antisymm hB_sub fun z hz ↦ ?_
  by_contra hz_not
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hB_conv hB_open hz_not
  have hf_ne : f ≠ 0 := by
    rintro rfl
    have hc0 : c 0 ∈ B := mem_iUnion.2 ⟨0, mem_ball_self (hr_pos 0)⟩
    have := hf (c 0) hc0
    simp at this
  let y' : StrongDual ℝ E := ‖f‖⁻¹ • f
  have hy'_norm : ‖y'‖ = 1 := by
    dsimp only [y']
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg f)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hf_ne)]
  have hy'_bdd : BddBelow (y' '' B) := by
    refine ⟨y' z, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact mul_le_mul_of_nonneg_left (hf b hb).le (inv_nonneg.2 (norm_nonneg f))
  have hy'_eq : y' = x' := h5 c r hr hx_bdd y' hy'_norm hy'_bdd
  have hinf_le : y' z ≤ α := by
    rw [hy'_eq]
    refine le_csInf
      (Set.Nonempty.image x' ⟨c 0, mem_iUnion.2 ⟨0, mem_ball_self (hr_pos 0)⟩⟩) ?_
    rintro _ ⟨b, hb, rfl⟩
    rw [← hy'_eq]
    exact mul_le_mul_of_nonneg_left (hf b hb).le (inv_nonneg.2 (norm_nonneg f))
  have hz_mem : α < x' z := hz
  rw [hy'_eq] at hinf_le
  linarith

private lemma dual_tfae_6_to_1 (x' : StrongDual ℝ E) (hx' : ‖x'‖ = 1)
    (h6 : ∀ (c : ℕ → E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      (⋃ n, ball (c n) (r n)) = {z : E | sInf (x' '' ⋃ n, ball (c n) (r n)) < x' z}) :
    IsSphereRotundPoint x' := by
  rw [isSphereRotundPoint_iff]
  refine ⟨hx', fun y' hy' hmid ↦ ?_⟩
  by_contra hne
  obtain ⟨c, r, hnest, hx_bdd, _, hy_bdd⟩ :=
    exists_unboundedNestedBalls_of_norm_midpoint_eq_one x' y' hx' hy' hmid
  obtain ⟨hr_pos, _, _, _⟩ := isUnboundedNestedBalls_iff.1 hnest
  have hB_eq := h6 c r hnest hx_bdd
  have hc0_mem : c 0 ∈ ⋃ n, ball (c n) (r n) := mem_iUnion.2 ⟨0, mem_ball_self (hr_pos 0)⟩
  have hy_nonneg_of_x : ∀ v : E, 0 ≤ x' v → 0 ≤ y' v := by
    intro v hv
    by_contra hneg
    have hv_lt : y' v < 0 := not_le.1 hneg
    obtain ⟨t, ht_pos, ht_lt⟩ : ∃ t : ℝ, 0 < t ∧ y' (c 0) + t * y' v < -1 := by
      refine ⟨(|y' (c 0)| + 2) / (-y' v), div_pos (by positivity) (neg_pos.2 hv_lt), ?_⟩
      have hcalc : ((|y' (c 0)| + 2) / (-y' v)) * y' v = -(|y' (c 0)| + 2) := by
        field_simp [hv_lt.ne]
      linarith [le_abs_self (y' (c 0)), neg_abs_le (y' (c 0))]
    have hmem_H : c 0 + t • v ∈ ⋃ n, ball (c n) (r n) := by
      rw [hB_eq]
      change sInf (x' '' ⋃ n, ball (c n) (r n)) < x' (c 0 + t • v)
      have hc0_gt : sInf (x' '' ⋃ n, ball (c n) (r n)) < x' (c 0) :=
        show c 0 ∈ {z : E | sInf (x' '' ⋃ n, ball (c n) (r n)) < x' z} from hB_eq ▸ hc0_mem
      have hxv : x' (c 0 + t • v) = x' (c 0) + t * x' v := by simp
      nlinarith
    have hlow := hy_bdd _ hmem_H
    simp only [map_add, map_smul, smul_eq_mul] at hlow
    linarith
  have hker : LinearMap.ker x'.toLinearMap ≤ LinearMap.ker y'.toLinearMap := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hxv : x' v = 0 := hv
    have h1 : 0 ≤ y' v := hy_nonneg_of_x v hxv.ge
    have h2 : 0 ≤ y' (-v) := hy_nonneg_of_x (-v) (by rw [map_neg, hxv, neg_zero])
    change y' v = 0
    rw [map_neg] at h2
    linarith
  have hx0 : x' ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx'; norm_num at hx'
  obtain ⟨w, hw⟩ := ContinuousLinearMap.exists_ne_zero hx0
  let γ : ℝ := y' w / x' w
  have hγ_eq (z : E) : y' z = γ * x' z := by
    have hmem_ker : z - (x' z / x' w) • w ∈ LinearMap.ker x'.toLinearMap := by
      rw [LinearMap.mem_ker]
      change x' (z - (x' z / x' w) • w) = 0
      simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
    have hy_mem := hker hmem_ker
    rw [LinearMap.mem_ker] at hy_mem
    have hy0 : y' (z - (x' z / x' w) • w) = 0 := hy_mem
    simp only [map_sub, map_smul, smul_eq_mul] at hy0
    have hyz : y' z = (x' z / x' w) * y' w := sub_eq_zero.1 hy0
    rw [hyz]; dsimp [γ]; ring
  have hxw_pos : 0 < x' w ∨ 0 < x' (-w) := by
    rcases lt_trichotomy (x' w) 0 with hlt | heq | hgt
    · exact Or.inr (by rw [map_neg]; linarith)
    · exact absurd heq hw
    · exact Or.inl hgt
  have hγ_nonneg : 0 ≤ γ := by
    rcases hxw_pos with hpos | hpos
    · exact div_nonneg (hy_nonneg_of_x w hpos.le) hpos.le
    · have h1 : y' (-w) = γ * x' (-w) := hγ_eq (-w)
      have h2 : γ = y' (-w) / x' (-w) := eq_div_of_mul_eq hpos.ne' h1.symm
      rw [h2]
      exact div_nonneg (hy_nonneg_of_x (-w) hpos.le) hpos.le
  have hy_eq_smul : y' = γ • x' := by
    ext z
    simp only [smul_apply, smul_eq_mul]
    exact hγ_eq z
  have hγ_one : γ = 1 := by
    have hn := congrArg norm hy_eq_smul
    rw [hy', norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_nonneg, hx', mul_one] at hn
    exact hn.symm
  rw [hγ_one, one_smul] at hy_eq_smul
  exact hne hy_eq_smul.symm

/-- **Dual equivalence theorem** for sphere-rotund and `w*`-ALUR functionals: on any real normed
space `E` and unit functional `x' ∈ S_{E^*}`, the six geometric, sequential, asymptotic-norming,
nested-ball, and half-space characterizations are equivalent. -/
theorem tfae_isSphereRotundPoint_strongDual (x' : StrongDual ℝ E) (hx' : ‖x'‖ = 1) :
    List.TFAE
      [ IsSphereRotundPoint x',
        IsWeakStarAlmostLURPoint x',
        ∀ u' : ℕ → StrongDual ℝ E, (∀ n, ‖u' n‖ ≤ 1) →
          IsAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (u' n + x'))
            (inclusionInDoubleDual ℝ E '' closedBall (0 : E) 1) →
          Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x')),
        ∀ (c : ℕ → E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
          BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
          ∀ y' : ℕ → StrongDual ℝ E, (∀ n, ‖y' n‖ = 1) →
          BddBelow (Set.range fun n ↦ sInf (y' n '' ball (c n) (r n))) →
          Tendsto (fun n ↦ StrongDual.toWeakDual (y' n)) atTop (𝓝 (StrongDual.toWeakDual x')),
        ∀ (c : ℕ → E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
          BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
          ∀ y' : StrongDual ℝ E, ‖y'‖ = 1 → BddBelow (y' '' ⋃ n, ball (c n) (r n)) → y' = x',
        ∀ (c : ℕ → E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
          BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
          (⋃ n, ball (c n) (r n)) = {z : E | sInf (x' '' ⋃ n, ball (c n) (r n)) < x' z} ] := by
  tfae_have 1 → 2 := dual_tfae_1_to_2 x' hx'
  tfae_have 2 → 3 := dual_tfae_2_to_3 x'
  tfae_have 3 → 4 := dual_tfae_3_to_4 x' hx'
  tfae_have 4 → 5 := dual_tfae_4_to_5 x'
  tfae_have 5 → 6 := dual_tfae_5_to_6 x' hx'
  tfae_have 6 → 1 := dual_tfae_6_to_1 x' hx'
  tfae_finish

end DualCharacterization

section BidualAndCWALUR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cluster-to-subsequence upgrade**: if `{y n}` is a norm-bounded sequence in `E` such that every
weak-* cluster point of `inclusionInDoubleDualWeak ℝ E ∘ toWeakSpace ℝ E ∘ y` lies in the
canonical image of `E`, then `{y n}` has weakly compact closure in `E`, and every weak cluster
point `y₀` of `{y n}` is the weak limit of a subsequence of `{y n}`. -/
theorem tendsto_subseq_toWeakSpace_of_forall_weakStar_cluster
    {y : ℕ → E} (hb : Bornology.IsBounded (Set.range y))
    (hcl : ∀ φ : WeakDual ℝ (StrongDual ℝ E),
      MapClusterPt φ atTop (fun n ↦ inclusionInDoubleDualWeak ℝ E (toWeakSpace ℝ E (y n))) →
      φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E)) :
    IsCompact (closure (toWeakSpace ℝ E '' Set.range y)) ∧
      ∀ y₀ : E, MapClusterPt (toWeakSpace ℝ E y₀) atTop (fun n ↦ toWeakSpace ℝ E (y n)) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun n ↦ toWeakSpace ℝ E (y (σ n))) atTop (𝓝 (toWeakSpace ℝ E y₀)) := by
  classical
  have hrange : closure (inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' Set.range y)) ⊆
      Set.range (inclusionInDoubleDualWeak ℝ E) := by
    intro φ hφ
    by_cases hmem : φ ∈ inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' Set.range y)
    · rcases hmem with ⟨_, _, rfl⟩
      exact mem_range_self _
    · apply hcl φ
      rw [mapClusterPt_iff_frequently]
      simp_rw [Filter.frequently_atTop]
      intro U hU N
      obtain ⟨V, hV_sub, hV_open, hφV⟩ := mem_nhds_iff.1 hU
      let F : Set (WeakDual ℝ (StrongDual ℝ E)) :=
        ((Finset.range N).image
          (fun k ↦ inclusionInDoubleDualWeak ℝ E (toWeakSpace ℝ E (y k))) : Set _)
      have hF_closed : IsClosed F := (Finset.finite_toSet _).isClosed
      have hφF : φ ∉ F := by
        rintro hφ_in
        obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hφ_in)
        exact hmem ⟨_, mem_image_of_mem _ (mem_range_self k), hk_eq⟩
      obtain ⟨_, hmem_open, h_img⟩ := mem_closure_iff.1 hφ (V \ F) (hV_open.sdiff hF_closed)
        ⟨hφV, hφF⟩
      obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩ := h_img
      refine ⟨n, ?_, hV_sub hmem_open.1⟩
      by_contra! hlt
      exact hmem_open.2 (by
        simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        exact ⟨n, hlt, rfl⟩)
  have hcomp : IsCompact (closure (toWeakSpace ℝ E '' Set.range y)) :=
    isCompact_closure_weakSpace_of_isBounded ℝ E (toWeakSpace ℝ E '' Set.range y)
      (by simpa only [preimage_image_eq _ (toWeakSpace ℝ E).injective] using hb) hrange
  refine ⟨hcomp, fun y₀ hy₀ ↦ ?_⟩
  let K : Set E := (toWeakSpace ℝ E) ⁻¹' closure (toWeakSpace ℝ E '' Set.range y)
  let Y : Set E := closure (Submodule.span ℝ (Set.range y) : Set E)
  have hY_closed : IsClosed (toWeakSpace ℝ E '' Y) := by
    have hconv : Convex ℝ (Submodule.span ℝ (Set.range y) : Set E) :=
      (Submodule.span ℝ (Set.range y)).convex
    rw [show Y = closure (Submodule.span ℝ (Set.range y) : Set E) from rfl,
      hconv.toWeakSpace_closure ℝ]
    exact isClosed_closure
  have hK_sub_Y : K ⊆ Y := by
    intro z hz
    have hcl_sub : closure (toWeakSpace ℝ E '' Set.range y) ⊆ toWeakSpace ℝ E '' Y :=
      closure_minimal (Set.image_mono fun _ ⟨n, hn⟩ ↦
        hn ▸ subset_closure (Submodule.subset_span (mem_range_self n))) hY_closed
    obtain ⟨w, hwY, hwz⟩ := hcl_sub hz
    exact (toWeakSpace ℝ E).injective hwz ▸ hwY
  have hK_sep : TopologicalSpace.IsSeparable K :=
    (Set.countable_range y).isSeparable.span.closure.mono hK_sub_Y
  have hK_img : toWeakSpace ℝ E '' K = closure (toWeakSpace ℝ E '' Set.range y) :=
    (toWeakSpace ℝ E).surjective.image_preimage _
  let : TopologicalSpace.MetrizableSpace (toWeakSpace ℝ E '' K) :=
    TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact hK_sep (hK_img ▸ hcomp)
  have hy₀_mem : toWeakSpace ℝ E y₀ ∈ toWeakSpace ℝ E '' K := by
    rw [hK_img]
    exact isClosed_closure.mem_of_mapClusterPt hy₀
      (Eventually.of_forall fun n ↦ subset_closure (mem_image_of_mem _ (mem_range_self n)))
  let u_sub : ℕ → toWeakSpace ℝ E '' K := fun n ↦
    ⟨toWeakSpace ℝ E (y n), by
      rw [hK_img]; exact subset_closure (mem_image_of_mem _ (mem_range_self n))⟩
  let z_sub : toWeakSpace ℝ E '' K := ⟨toWeakSpace ℝ E y₀, hy₀_mem⟩
  have hz_cluster : MapClusterPt z_sub atTop u_sub := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    rw [nhds_subtype, mem_comap] at hU
    obtain ⟨V, hV_nhds, hVy⟩ := hU
    exact (mapClusterPt_iff_frequently.1 hy₀ V hV_nhds).mono fun n hn ↦ hVy hn
  obtain ⟨σ, hσ, hlim_sub⟩ := hz_cluster.tendsto_subseq
  exact ⟨σ, hσ, (continuous_subtypeVal.tendsto z_sub).comp hlim_sub⟩

private lemma norm_half_add_bidual_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ ψ : StrongDual ℝ (StrongDual ℝ F)) :
    ‖(1 / 2 : ℝ) • (φ + ψ)‖ ≤ (1 / 2 : ℝ) * (‖φ‖ + ‖ψ‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f' ↦ ?_
  calc ‖((1 / 2 : ℝ) • (φ + ψ)) f'‖
      = (1 / 2 : ℝ) * ‖φ f' + ψ f'‖ := by
        simp only [smul_apply, add_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * (‖φ f'‖ + ‖ψ f'‖) := by gcongr; exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (‖φ‖ * ‖f'‖ + ‖ψ‖ * ‖f'‖) := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ = ((1 / 2 : ℝ) * (‖φ‖ + ‖ψ‖)) * ‖f'‖ := by ring

private lemma bidual_tfae_0_to_1 (x : E) (hx : ‖x‖ = 1) (h0 : IsNearlyRotundPoint x) :
    ∀ (x'' : ℕ → StrongDual ℝ (StrongDual ℝ E)) (f : ℕ → StrongDual ℝ E),
      (∀ n, ‖x'' n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
      IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + x'' n)) (f m)) 1 →
      ∀ φ : WeakDual ℝ (StrongDual ℝ E),
        MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (x'' n)) →
        φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E) := by
  intro x'' f hx'' hf hlim φ hcl
  let y'' : StrongDual ℝ (StrongDual ℝ E) := WeakDual.toStrongDual φ
  have hy''_le : ‖y''‖ ≤ 1 := mapClusterPt_mem_closedBall hx'' hcl
  have hJx_norm : ‖inclusionInDoubleDual ℝ E x‖ = 1 := by
    rw [show inclusionInDoubleDual ℝ E x = inclusionInDoubleDualLi ℝ x from rfl,
      LinearIsometry.norm_map, hx]
  have hcl' : MapClusterPt (StrongDual.toWeakDual y'') atTop
      (fun n ↦ StrongDual.toWeakDual (x'' n)) := by
    simpa only [y'', WeakDual.toWeakDual_toStrongDual] using hcl
  have hlim' : IsLimLiminf
      (fun m n ↦ ((1 / 2 : ℝ) • (x'' n + inclusionInDoubleDual ℝ E x)) (f m)) 1 := by
    simpa only [add_comm] using hlim
  have hmid := norm_midpoint_eq_one_of_limLiminf hJx_norm hf hlim' hy''_le hcl'
  have hy''_eq : ‖y''‖ = 1 := by
    have htri : ‖(1 / 2 : ℝ) • (y'' + inclusionInDoubleDual ℝ E x)‖ ≤
        (1 / 2 : ℝ) * (‖y''‖ + 1) :=
      (norm_half_add_bidual_le y'' (inclusionInDoubleDual ℝ E x)).trans (by rw [hJx_norm])
    linarith
  have hy''_rng := (isNearlyRotundPoint_iff.1 h0).2 y'' hy''_eq (by rwa [add_comm])
  exact (toWeakDual_mem_range_inclusionInDoubleDualWeak_iff ℝ E y'').2 hy''_rng

private lemma bidual_tfae_1_to_6 (x : E) (hx : ‖x‖ = 1)
    (h1 : ∀ (x'' : ℕ → StrongDual ℝ (StrongDual ℝ E)) (f : ℕ → StrongDual ℝ E),
      (∀ n, ‖x'' n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
      IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + x'' n)) (f m)) 1 →
      ∀ φ : WeakDual ℝ (StrongDual ℝ E),
        MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (x'' n)) →
        φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E)) :
    ∀ x'' : ℕ → StrongDual ℝ (StrongDual ℝ E), (∀ n, ‖x'' n‖ ≤ 1) →
      IsAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + x'' n))
        (inclusionInDoubleDual ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) 1) →
      ∀ φ : WeakDual ℝ (StrongDual ℝ E),
        MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (x'' n)) →
        φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E) := by
  intro x'' hx'' hasym φ hcl
  have hJx_norm : ‖inclusionInDoubleDual ℝ E x‖ = 1 := by
    rw [show inclusionInDoubleDual ℝ E x = inclusionInDoubleDualLi ℝ x from rfl,
      LinearIsometry.norm_map, hx]
  have hasym' : IsAsymptoticallyNormed
      (fun n ↦ (1 / 2 : ℝ) • (x'' n + inclusionInDoubleDual ℝ E x))
      (inclusionInDoubleDual ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) 1) := by
    simpa only [add_comm] using hasym
  obtain ⟨f, hf, hlim⟩ := isLimLiminf_of_asymptoticallyNormed hJx_norm.le hx'' hasym'
  have hlim' : IsLimLiminf
      (fun m n ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + x'' n)) (f m)) 1 := by
    simpa only [add_comm] using hlim
  exact h1 x'' f hx'' hf hlim' φ hcl

private lemma bidual_tfae_6_to_0 (x : E) (hx : ‖x‖ = 1)
    (h6 : ∀ x'' : ℕ → StrongDual ℝ (StrongDual ℝ E), (∀ n, ‖x'' n‖ ≤ 1) →
      IsAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + x'' n))
        (inclusionInDoubleDual ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) 1) →
      ∀ φ : WeakDual ℝ (StrongDual ℝ E),
        MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (x'' n)) →
        φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E)) :
    IsNearlyRotundPoint x := by
  rw [isNearlyRotundPoint_iff]
  refine ⟨hx, fun φ hφ hmid ↦ ?_⟩
  have hasym : IsAsymptoticallyNormed
      (fun _ : ℕ ↦ (1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ))
      (inclusionInDoubleDual ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) 1) := by
    rw [isAsymptoticallyNormed_image_inclusionInDoubleDual_iff]
    intro ε hε
    obtain ⟨f, hf, hval⟩ :=
      ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)).exists_lt_apply_of_lt_opNorm
        (by rw [hmid]; exact sub_lt_self 1 hε)
    rcases le_total 0 (((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)) f) with hpos | hneg
    · rw [Real.norm_of_nonneg hpos] at hval
      exact ⟨f, mem_closedBall_zero_iff.2 hf.le, 0, fun _ _ ↦ hval⟩
    · rw [Real.norm_of_nonpos hneg] at hval
      refine ⟨-f, mem_closedBall_zero_iff.2 (by simpa using hf.le), 0, fun _ _ ↦ ?_⟩
      simpa only [map_neg] using hval
  have hcl : MapClusterPt (StrongDual.toWeakDual φ) atTop
      (fun _ : ℕ ↦ StrongDual.toWeakDual φ) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ StrongDual.toWeakDual φ) atTop _).mapClusterPt
  exact (toWeakDual_mem_range_inclusionInDoubleDualWeak_iff ℝ E φ).1
    (h6 (fun _ ↦ φ) (fun _ ↦ hφ.le) hasym (StrongDual.toWeakDual φ) hcl)

private lemma bidual_tfae_1_to_3 (x : E) (hx : ‖x‖ = 1)
    (h1 : ∀ (x'' : ℕ → StrongDual ℝ (StrongDual ℝ E)) (f : ℕ → StrongDual ℝ E),
      (∀ n, ‖x'' n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
      IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + x'' n)) (f m)) 1 →
      ∀ φ : WeakDual ℝ (StrongDual ℝ E),
        MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (x'' n)) →
        φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E)) :
    ∀ (c : ℕ → StrongDual ℝ E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
      BddBelow (inclusionInDoubleDual ℝ E x '' ⋃ n, ball (c n) (r n)) →
      ∀ y'' : ℕ → StrongDual ℝ (StrongDual ℝ E), (∀ n, ‖y'' n‖ = 1) →
      BddBelow (Set.range fun n ↦ sInf (y'' n '' ball (c n) (r n))) →
      ∀ φ : WeakDual ℝ (StrongDual ℝ E),
        MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (y'' n)) →
        φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E) := by
  intro c r hr hx_bdd y'' hy'' hy_bdd φ hcl
  have hJx_norm : ‖inclusionInDoubleDual ℝ E x‖ = 1 := by
    rw [show inclusionInDoubleDual ℝ E x = inclusionInDoubleDualLi ℝ x from rfl,
      LinearIsometry.norm_map, hx]
  obtain ⟨f, hf, hlim⟩ :=
    isLimLiminf_of_unboundedNestedBalls hJx_norm hr hx_bdd hy'' hy_bdd
  have hlim' : IsLimLiminf
      (fun m n ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + y'' n)) (f m)) 1 := by
    simpa only [add_comm] using hlim
  exact h1 y'' f (fun n ↦ (hy'' n).le) hf hlim' φ hcl

private lemma bidual_tfae_5_to_7 (x : E)
    (h5 : ∀ (c : ℕ → StrongDual ℝ E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
      BddBelow (inclusionInDoubleDual ℝ E x '' ⋃ n, ball (c n) (r n)) →
      ∀ y : ℕ → E, (∀ n, ‖y n‖ = 1) →
      BddBelow (Set.range fun n ↦
        sInf ((fun f : StrongDual ℝ E ↦ f (y n)) '' ball (c n) (r n))) →
      IsCompact (closure (toWeakSpace ℝ E '' Set.range y))) :
    ∀ (c : ℕ → StrongDual ℝ E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
      BddBelow (inclusionInDoubleDual ℝ E x '' ⋃ n, ball (c n) (r n)) →
      ∀ φ : StrongDual ℝ (StrongDual ℝ E), ‖φ‖ = 1 →
      BddBelow (φ '' ⋃ n, ball (c n) (r n)) →
      φ ∈ Set.range (inclusionInDoubleDual ℝ E) := by
  classical
  let : NormedAddCommGroup (StrongDual ℝ E) := ContinuousLinearMap.normedAddCommGroup
  let : NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ E)) :=
    ContinuousLinearMap.normedAddCommGroup
  intro c r hr hx_bdd φ hφ hφ_bdd
  obtain ⟨hr_pos, _, _, _⟩ := isUnboundedNestedBalls_iff.1 hr
  obtain ⟨C, hC⟩ := hφ_bdd
  let J := inclusionInDoubleDual ℝ E
  let M (s : Finset E) : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E)) :=
    Submodule.span ℝ (insert φ (J '' (s : Set E)))
  have hfinite (s : Finset E) : FiniteDimensional ℝ (M s) :=
    FiniteDimensional.span_of_finite ℝ ((s.finite_toSet.image J).insert φ)
  have hnorming (s : Finset E) : ∃ t : Finset (StrongDual ℝ E),
      (∀ f ∈ t, ‖f‖ ≤ 1) ∧ ∀ ψ ∈ M s, ∃ f ∈ t, ‖ψ‖ ≤ 2 * ‖ψ f‖ := by
    let := hfinite s
    exact (M s).exists_finset_norming (by norm_num)
  choose t ht hnorm using hnorming
  let ε : ℕ → ℝ := fun n ↦ 1 / (4 * ((n : ℝ) + 1) * (‖c n‖ + 1))
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hε_le (n : ℕ) : ε n ≤ 1 / 4 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg (c n)]
  have hg_ex : ∀ n : ℕ, ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ 1 - ε n < φ g := by
    intro n
    obtain ⟨g, hg, hval⟩ :=
      φ.exists_lt_apply_of_lt_opNorm (by rw [hφ]; exact sub_lt_self 1 (hε_pos n))
    rcases le_total 0 (φ g) with hpos | hneg
    · rw [Real.norm_of_nonneg hpos] at hval; exact ⟨g, hg.le, hval⟩
    · rw [Real.norm_of_nonpos hneg] at hval
      exact ⟨-g, by simpa using hg.le, by simpa only [map_neg] using hval⟩
  choose g hg hg_val using hg_ex
  have hstep (n : ℕ) (q : Finset E × Finset (StrongDual ℝ E)) :
      ∃ w : E, ‖w‖ < 1 + ε n ∧
        ∀ f ∈ insert (c n) (insert (g n) (q.2 ∪ t q.1)), f w = φ f := by
    let F : Finset (StrongDual ℝ E) := insert (c n) (insert (g n) (q.2 ∪ t q.1))
    obtain ⟨w, hw_norm, hw_eq⟩ := φ.exists_norm_lt_and_forall_apply_eq
      (ι := F) (fun f ↦ (f : StrongDual ℝ E)) (hε_pos n)
    rw [hφ] at hw_norm
    exact ⟨w, hw_norm, fun f hf ↦ hw_eq ⟨f, hf⟩⟩
  choose a ha_norm ha_eq using hstep
  let p : ℕ → Finset E × Finset (StrongDual ℝ E) :=
    Nat.rec (∅, ∅) (fun n q ↦ (insert (‖a n q‖⁻¹ • a n q) q.1, q.2 ∪ t q.1))
  let w (n : ℕ) : E := a n (p n)
  let y (n : ℕ) : E := ‖w n‖⁻¹ • w n
  have hp (n : ℕ) : p (n + 1) = (insert (y n) (p n).1, (p n).2 ∪ t (p n).1) := rfl
  have hw_gt (n : ℕ) : 1 - ε n < ‖w n‖ := by
    have hgn : φ (g n) = g n (w n) :=
      (ha_eq n (p n) (g n) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).symm
    have hle : g n (w n) ≤ ‖w n‖ :=
      (le_abs_self _).trans
        (((g n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hg n)))
    linarith [hg_val n]
  have hw_pos (n : ℕ) : 0 < ‖w n‖ := by linarith [hε_le n, hw_gt n]
  have hy_norm (n : ℕ) : ‖y n‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.2 (hw_pos n).le), inv_mul_cancel₀ (hw_pos n).ne']
  have hy_sub_w (n : ℕ) : ‖y n - w n‖ < ε n := by
    have hdiff : y n - w n = (‖w n‖⁻¹ - 1) • w n := by rw [sub_smul, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hinv_eq : |‖w n‖⁻¹ - 1| * ‖w n‖ = |1 - ‖w n‖| := by
      have h1 : |‖w n‖⁻¹ - 1| * ‖w n‖ = |(‖w n‖⁻¹ - 1) * ‖w n‖| := by
        rw [abs_mul, abs_of_pos (hw_pos n)]
      rw [h1, sub_mul, inv_mul_cancel₀ (hw_pos n).ne', one_mul]
    rw [hinv_eq]
    exact abs_lt.2 ⟨by linarith [ha_norm n (p n)], by linarith [hw_gt n]⟩
  have hy_bdd : BddBelow (Set.range fun n ↦
      sInf ((fun f : StrongDual ℝ E ↦ f (y n)) '' ball (c n) (r n))) := by
    refine ⟨C - 1, fun _ ⟨n, hn⟩ ↦ ?_⟩
    rw [← hn]
    let ey : StrongDual ℝ (StrongDual ℝ E) := J (y n)
    have hey_norm : ‖ey‖ = 1 := by
      rw [show ey = inclusionInDoubleDualLi ℝ (y n) from rfl, LinearIsometry.norm_map, hy_norm n]
    change C - 1 ≤ sInf (ey '' ball (c n) (r n))
    rw [sInf_image_ball_eq ey (c n) (hr_pos n), hey_norm, mul_one]
    have hφ_inf : C ≤ φ (c n) - r n := by
      have hle : C ≤ sInf (φ '' ball (c n) (r n)) := by
        refine le_csInf ((nonempty_ball.2 (hr_pos n)).image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hC ⟨z, mem_iUnion.2 ⟨n, hz⟩, rfl⟩
      rwa [sInf_image_ball_eq φ (c n) (hr_pos n), hφ, mul_one] at hle
    have hcn_eq : c n (w n) = φ (c n) := ha_eq n (p n) (c n) (Finset.mem_insert_self _ _)
    have hdiff_c : |ey (c n) - φ (c n)| ≤ 1 / 4 := by
      have hsub : ey (c n) - φ (c n) = c n (y n - w n) := by
        simp only [ey, J, dual_def, hcn_eq, map_sub]
      rw [hsub, ← Real.norm_eq_abs]
      calc ‖c n (y n - w n)‖ ≤ ‖c n‖ * ‖y n - w n‖ := (c n).le_opNorm _
        _ ≤ ‖c n‖ * ε n := mul_le_mul_of_nonneg_left (hy_sub_w n).le (norm_nonneg _)
        _ ≤ 1 / 4 := by
          dsimp [ε]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (c n)]
    linarith [abs_le.1 hdiff_c]
  have hK : IsCompact (closure (toWeakSpace ℝ E '' Set.range y)) :=
    h5 c r hr hx_bdd y hy_norm hy_bdd
  obtain ⟨z, σ, hσ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK
    (fun n ↦ mem_range_self n)
  have hmono₁ : Monotone (fun n ↦ (p n).1) := monotone_nat_of_le_succ fun n ↦ by
    rw [hp]; exact Finset.subset_insert _ _
  have hmono₂ : Monotone (fun n ↦ (p n).2) := monotone_nat_of_le_succ fun n ↦ by
    rw [hp]; exact Finset.subset_union_left
  have hMmono : Monotone (fun n ↦ M (p n).1) := fun i j hij ↦
    Submodule.span_mono (insert_subset_insert (image_mono (hmono₁ hij)))
  have hzero (n : ℕ) (f : StrongDual ℝ E) (hf : f ∈ t (p n).1) : (φ - J z) f = 0 := by
    have hfw (m : ℕ) (hm : n + 1 ≤ m) : f (w m) = φ f := by
      have hf' : f ∈ (p m).2 := hmono₂ hm (by simpa [hp] using Finset.mem_union_right (p n).2 hf)
      exact ha_eq m (p m) f (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ hf')))
    have happrox : Tendsto (fun m ↦ f (y m) - φ f) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine squeeze_zero_norm' ?_ hdiv
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      rw [← hfw m hm, ← map_sub]
      calc ‖f (y m - w m)‖ ≤ ‖f‖ * ‖y m - w m‖ := f.le_opNorm _
        _ ≤ 1 * ε m := mul_le_mul (ht _ f hf) (hy_sub_w m).le (norm_nonneg _) zero_le_one
        _ = (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) / (‖c m‖ + 1) := by dsimp [ε]; field_simp
        _ ≤ (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) / 1 := by gcongr; linarith [norm_nonneg (c m)]
        _ = (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) := div_one _
    have h1 : Tendsto (fun m ↦ f (y (σ m))) atTop (𝓝 (f z)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim f
    have h2 : f z - φ f = 0 :=
      tendsto_nhds_unique (h1.sub_const (φ f)) (happrox.comp hσ.tendsto_atTop)
    simp only [sub_apply, J, dual_def]
    linarith
  let L : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E)) := (⨆ n, M (p n).1).topologicalClosure
  have hL : φ - J z ∈ L := by
    have hφL : φ ∈ L := Submodule.le_topologicalClosure _
      ((le_iSup (fun n ↦ M (p n).1) 0) (Submodule.subset_span (mem_insert _ _)))
    have hJy (n : ℕ) : J (y n) ∈ L := Submodule.le_topologicalClosure _
      ((le_iSup (fun n ↦ M (p n).1) (n + 1))
        (Submodule.subset_span (mem_insert_of_mem _ ⟨y n, by simp [hp], rfl⟩)))
    let N := L.comap (J : E →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ E))
    have hNclosed : IsClosed (N : Set E) :=
      (⨆ n, M (p n).1).isClosed_topologicalClosure.preimage J.continuous
    have hzN : z ∈ N := N.convex.mem_of_tendsto_weak hNclosed (fun m ↦ hJy (σ m)) hlim
    exact L.sub_mem hφL hzN
  have hψ : φ - J z = 0 := (φ - J z).eq_zero_of_mem_topologicalClosure_iSup_of_norming hMmono
    (by norm_num) (fun n f hf ↦ ht (p n).1 f hf) (fun n g hg ↦ hnorm (p n).1 g hg) hL hzero
  exact ⟨z, (sub_eq_zero.1 hψ).symm⟩

/-- **Bidual characterization of nearly rotund and CWALUR points**: on any real normed space `E`
and unit vector `x ∈ S_E`, the eight bidual and weak-compactness characterizations (via
`IsLimLiminf`) are equivalent. -/
theorem tfae_isNearlyRotundPoint_bidual (x : E) (hx : ‖x‖ = 1) :
    List.TFAE
      [ IsNearlyRotundPoint x,
        ∀ (x'' : ℕ → StrongDual ℝ (StrongDual ℝ E)) (f : ℕ → StrongDual ℝ E),
          (∀ n, ‖x'' n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
          IsLimLiminf (fun m n ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + x'' n)) (f m)) 1 →
          ∀ φ : WeakDual ℝ (StrongDual ℝ E),
            MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (x'' n)) →
            φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E),
        IsWeaklyCompactAlmostLURPoint x,
        ∀ (c : ℕ → StrongDual ℝ E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
          BddBelow (inclusionInDoubleDual ℝ E x '' ⋃ n, ball (c n) (r n)) →
          ∀ y'' : ℕ → StrongDual ℝ (StrongDual ℝ E), (∀ n, ‖y'' n‖ = 1) →
          BddBelow (Set.range fun n ↦ sInf (y'' n '' ball (c n) (r n))) →
          ∀ φ : WeakDual ℝ (StrongDual ℝ E),
            MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (y'' n)) →
            φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E),
        ∀ φ : StrongDual ℝ (StrongDual ℝ E), ‖φ‖ = 1 →
          (∃ f : ℕ → StrongDual ℝ E, (∀ n, ‖f n‖ = 1) ∧
            Tendsto (fun n ↦ φ (f n)) atTop (𝓝 1) ∧
            Tendsto (fun n ↦ f n x) atTop (𝓝 1)) →
          φ ∈ Set.range (inclusionInDoubleDual ℝ E),
        ∀ (c : ℕ → StrongDual ℝ E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
          BddBelow (inclusionInDoubleDual ℝ E x '' ⋃ n, ball (c n) (r n)) →
          ∀ y : ℕ → E, (∀ n, ‖y n‖ = 1) →
          BddBelow (Set.range fun n ↦
            sInf ((fun f : StrongDual ℝ E ↦ f (y n)) '' ball (c n) (r n))) →
          IsCompact (closure (toWeakSpace ℝ E '' Set.range y)),
        ∀ x'' : ℕ → StrongDual ℝ (StrongDual ℝ E), (∀ n, ‖x'' n‖ ≤ 1) →
          IsAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + x'' n))
            (inclusionInDoubleDual ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) 1) →
          ∀ φ : WeakDual ℝ (StrongDual ℝ E),
            MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (x'' n)) →
            φ ∈ Set.range (inclusionInDoubleDualWeak ℝ E),
        ∀ (c : ℕ → StrongDual ℝ E) (r : ℕ → ℝ), IsUnboundedNestedBalls c r →
          BddBelow (inclusionInDoubleDual ℝ E x '' ⋃ n, ball (c n) (r n)) →
          ∀ φ : StrongDual ℝ (StrongDual ℝ E), ‖φ‖ = 1 →
          BddBelow (φ '' ⋃ n, ball (c n) (r n)) →
          φ ∈ Set.range (inclusionInDoubleDual ℝ E) ] := by
  tfae_have 1 → 2 := bidual_tfae_0_to_1 x hx
  tfae_have 2 → 7 := bidual_tfae_1_to_6 x hx
  tfae_have 7 → 1 := bidual_tfae_6_to_0 x hx
  tfae_have 1 → 5 := fun h0 φ hφ ⟨f, hf, hφf, hfx⟩ ↦ by
    have hJx : ‖inclusionInDoubleDual ℝ E x‖ = 1 := by
      rw [show inclusionInDoubleDual ℝ E x = inclusionInDoubleDualLi ℝ x from rfl,
        LinearIsometry.norm_map, hx]
    have hmid_le : ‖(1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)‖ ≤ 1 :=
      (norm_half_add_bidual_le (inclusionInDoubleDual ℝ E x) φ).trans (by linarith [hJx, hφ])
    have hmid_ge : 1 ≤ ‖(1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)‖ := by
      have hlim2 : Tendsto (fun n ↦ (φ (f n) + f n x) / 2) atTop (𝓝 1) := by
        simpa [show ((1 + 1 : ℝ) / 2) = 1 by norm_num] using (hφf.add hfx).div_const 2
      refine le_of_tendsto hlim2 (Eventually.of_forall fun n ↦ ?_)
      have hval : ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)) (f n) =
          (φ (f n) + f n x) / 2 := by
        simp only [smul_apply, add_apply, dual_def, smul_eq_mul]; ring
      rw [← hval]
      exact (le_abs_self _).trans
        ((((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)).le_opNorm _).trans
          (by rw [hf n, mul_one]))
    exact (isNearlyRotundPoint_iff.1 h0).2 φ hφ (le_antisymm hmid_le hmid_ge)
  tfae_have 5 → 1 := fun h4 ↦ isNearlyRotundPoint_iff.2 ⟨hx, fun φ hφ hmid ↦ by
    have hex : ∀ n : ℕ, ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧
        1 - 1 / ((n : ℝ) + 1) < ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)) f := fun n ↦ by
      have hlt : 1 - 1 / ((n : ℝ) + 1) < ‖(1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)‖ := by
        rw [hmid]; exact sub_lt_self 1 (by positivity)
      obtain ⟨u, hu, hu_val⟩ :=
        ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)).exists_lt_apply_of_lt_opNorm hlt
      have hu_pos : 0 < ‖u‖ := by
        by_contra h0
        have hu0 : u = 0 := norm_le_zero_iff.1 (not_lt.1 h0)
        rw [hu0, map_zero, norm_zero] at hu_val
        have hgt : 0 < 1 - 1 / ((n : ℝ) + 1) := by
          have : 1 / ((n : ℝ) + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        nlinarith [norm_nonneg (((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)) u)]
      let f0 : StrongDual ℝ E := ‖u‖⁻¹ • u
      have hf0 : ‖f0‖ = 1 := by
        dsimp only [f0]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      have hgt0 : 1 - 1 / ((n : ℝ) + 1) <
          ‖((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)) f0‖ := by
        have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
          have : 1 / ((n : ℝ) + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        have hmul : (1 - 1 / ((n : ℝ) + 1)) * ‖u‖ <
            ‖((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)) u‖ :=
          (mul_le_of_le_one_right hnn hu.le).trans_lt hu_val
        rw [show f0 = ‖u‖⁻¹ • u from rfl, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_eq_div, lt_div_iff₀ hu_pos]
        exact hmul
      rcases le_total 0 (((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)) f0) with hp | hn
      · rw [Real.norm_of_nonneg hp] at hgt0; exact ⟨f0, hf0, hgt0⟩
      · rw [Real.norm_of_nonpos hn] at hgt0
        exact ⟨-f0, by simpa using hf0, by simpa only [map_neg] using hgt0⟩
    choose f hf hf_val using hex
    have hfx_le (n : ℕ) : f n x ≤ 1 := by
      have := (le_abs_self _).trans ((f n).le_opNorm x)
      rwa [hf n, hx, one_mul] at this
    have hφf_le (n : ℕ) : φ (f n) ≤ 1 := by
      have := (le_abs_self _).trans (φ.le_opNorm (f n))
      rwa [hφ, hf n, one_mul] at this
    have havg (n : ℕ) : 2 - 2 / ((n : ℝ) + 1) < f n x + φ (f n) := by
      have h1 := hf_val n
      have h2 : ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + φ)) (f n) =
          (f n x + φ (f n)) / 2 := by
        simp only [smul_apply, add_apply, dual_def, smul_eq_mul]; ring
      rw [show (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) by ring]
      linarith
    have htend : Tendsto (fun n : ℕ ↦ 1 - 2 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hd : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero, sub_zero, mul_one_div] using tendsto_const_nhds.sub hd
    exact h4 φ hφ ⟨f, hf,
      tendsto_of_tendsto_of_tendsto_of_le_of_le htend tendsto_const_nhds
        (fun n ↦ by linarith [havg n, hfx_le n]) hφf_le,
      tendsto_of_tendsto_of_tendsto_of_le_of_le htend tendsto_const_nhds
        (fun n ↦ by linarith [havg n, hφf_le n]) hfx_le⟩⟩
  tfae_have 2 → 3 := fun h1 ↦ isWeaklyCompactAlmostLURPoint_iff.2 ⟨hx, fun u f hu hf hlim ↦ by
    have hb : Bornology.IsBounded (Set.range u) :=
      isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨n, rfl⟩; exact hu n⟩
    refine (tendsto_subseq_toWeakSpace_of_forall_weakStar_cluster hb fun φ hcl ↦ ?_).1
    have hlim' : IsLimLiminf
        (fun m n ↦
          ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ E x + inclusionInDoubleDual ℝ E (u n))) (f m))
        1 := by
      simpa [add_comm] using hlim
    have hnorm : ∀ n, ‖inclusionInDoubleDual ℝ E (u n)‖ ≤ 1 := fun n ↦ by
      rw [show inclusionInDoubleDual ℝ E (u n) = inclusionInDoubleDualLi ℝ (u n) from rfl,
        LinearIsometry.norm_map]
      exact hu n
    have hcl' : MapClusterPt φ atTop
        (fun n ↦ StrongDual.toWeakDual (inclusionInDoubleDual ℝ E (u n))) := by
      simpa [inclusionInDoubleDualWeak_apply] using hcl
    exact h1 (fun n ↦ inclusionInDoubleDual ℝ E (u n)) f hnorm hf hlim' φ hcl'⟩
  tfae_have 2 → 4 := bidual_tfae_1_to_3 x hx
  tfae_have 4 → 8 := fun h3 c r hr hx_bdd φ hφ hφ_bdd ↦ by
    obtain ⟨hr_pos, _, _, _⟩ := isUnboundedNestedBalls_iff.1 hr
    obtain ⟨C, hC⟩ := hφ_bdd
    have hseq_bdd : BddBelow (Set.range fun n ↦ sInf (φ '' ball (c n) (r n))) := by
      refine ⟨C, fun _ ⟨n, hn⟩ ↦ ?_⟩
      rw [← hn]
      refine le_csInf ((nonempty_ball.2 (hr_pos n)).image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hC ⟨z, mem_iUnion.2 ⟨n, hz⟩, rfl⟩
    have hcl : MapClusterPt (StrongDual.toWeakDual φ) atTop
        (fun _ : ℕ ↦ StrongDual.toWeakDual φ) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ StrongDual.toWeakDual φ) atTop _).mapClusterPt
    exact (toWeakDual_mem_range_inclusionInDoubleDualWeak_iff ℝ E φ).1
      (h3 c r hr hx_bdd (fun _ ↦ φ) (fun _ ↦ hφ) hseq_bdd (StrongDual.toWeakDual φ) hcl)
  tfae_have 3 → 6 := fun h2 c r hr hx_bdd y hy hy_bdd ↦ by
    have hJx_norm : ‖inclusionInDoubleDual ℝ E x‖ = 1 := by
      rw [show inclusionInDoubleDual ℝ E x = inclusionInDoubleDualLi ℝ x from rfl,
        LinearIsometry.norm_map, hx]
    let y'' : ℕ → StrongDual ℝ (StrongDual ℝ E) := fun n ↦ inclusionInDoubleDual ℝ E (y n)
    have hy'' : ∀ n, ‖y'' n‖ = 1 := fun n ↦ by
      rw [show y'' n = inclusionInDoubleDualLi ℝ (y n) from rfl,
        LinearIsometry.norm_map, hy n]
    obtain ⟨f, hf, hlim⟩ := isLimLiminf_of_unboundedNestedBalls hJx_norm hr hx_bdd hy'' hy_bdd
    have hlim' : IsLimLiminf (fun m n ↦ f m ((1 / 2 : ℝ) • (y n + x))) 1 := by
      simpa only [smul_apply, add_apply, dual_def, y'', smul_eq_mul, add_comm,
        map_smul, map_add] using hlim
    exact (isWeaklyCompactAlmostLURPoint_iff.1 h2).2 y f (fun n ↦ (hy n).le) hf hlim'
  tfae_have 6 → 8 := bidual_tfae_5_to_7 x
  tfae_have 8 → 1 := fun h7 ↦ isNearlyRotundPoint_iff.2 ⟨hx, fun φ hφ hmid ↦ by
    have hJx_norm : ‖inclusionInDoubleDual ℝ E x‖ = 1 := by
      rw [show inclusionInDoubleDual ℝ E x = inclusionInDoubleDualLi ℝ x from rfl,
        LinearIsometry.norm_map, hx]
    obtain ⟨c, r, hnest, hx_bdd, hφ_bdd, _⟩ :=
      exists_unboundedNestedBalls_of_norm_midpoint_eq_one (inclusionInDoubleDual ℝ E x) φ
        hJx_norm hφ hmid
    exact h7 c r hnest hx_bdd φ hφ hφ_bdd⟩
  tfae_finish

end BidualAndCWALUR

section Witnesses

/-- On `ℝ`, `1` is a sphere-rotund point. -/
theorem isSphereRotundPoint_real_one : IsSphereRotundPoint (1 : ℝ) :=
  IsSphereRotundPoint.of_strictConvexSpace (by simp)

/-- On `ℝ`, `1` is an ALUR point. -/
theorem isAlmostLURPoint_real_one : IsAlmostLURPoint (1 : ℝ) := by
  let := isLocallyUniformlyConvex_real
  exact isAlmostLURPoint_of_isLocallyUniformlyConvex (by simp)

/-- On the two-dimensional Euclidean dual `StrongDual ℝ (EuclideanSpace ℝ (Fin 2))`, every unit
functional is `w*`-ALUR. -/
theorem isWeakStarAlmostLURPoint_euclideanSpace_fin_two
    (x' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (hx' : ‖x'‖ = 1) :
    IsWeakStarAlmostLURPoint x' := by
  let : StrictConvexSpace ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toLinearIsometry.strictConvexSpace
  exact ((tfae_isSphereRotundPoint_strongDual x' hx').out 1 2).mp
    (IsSphereRotundPoint.of_strictConvexSpace hx')

/-- In `WithLp ⊤ (ℝ × ℝ)`, `(1, 1)` is a rotund point (`IsRotundPoint`) yet fails sphere-rotundity
(`IsSphereRotundPoint`). -/
theorem not_isSphereRotundPoint_toLp_top_one_one :
    ¬ IsSphereRotundPoint (WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ))) := by
  rw [isSphereRotundPoint_iff]
  rintro ⟨_, h⟩
  have h1 : ‖WithLp.toLp ⊤ ((1 : ℝ), (0 : ℝ))‖ = 1 := by
    rw [WithLp.prod_norm_eq_sup]; norm_num
  have hmid : ‖(1 / 2 : ℝ) • (WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ)) +
      WithLp.toLp ⊤ ((1 : ℝ), (0 : ℝ)))‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), WithLp.prod_norm_eq_sup]
    norm_num
  have heq := congrArg WithLp.snd (h _ h1 hmid)
  norm_num at heq

private noncomputable def dualWithLpOneEquiv :
    WithLp ⊤ (ℝ × ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (WithLp 1 (ℝ × ℝ)) := by
  let fwdFun : WithLp ⊤ (ℝ × ℝ) → StrongDual ℝ (WithLp 1 (ℝ × ℝ)) := fun a ↦
    a.fst • WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ + a.snd • WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ
  let invFun : StrongDual ℝ (WithLp 1 (ℝ × ℝ)) → WithLp ⊤ (ℝ × ℝ) := fun f ↦
    WithLp.toLp ⊤ (f (WithLp.toLp 1 (1, 0)), f (WithLp.toLp 1 (0, 1)))
  have hnorm (a : WithLp ⊤ (ℝ × ℝ)) : ‖fwdFun a‖ = ‖a‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ ?_
      have hval : fwdFun a x = a.fst * x.fst + a.snd * x.snd := by simp [fwdFun]
      have hx1 : ‖x‖ = ‖x.fst‖ + ‖x.snd‖ := WithLp.prod_norm_eq_of_L1 x
      have ha1 : |a.fst| ≤ ‖a‖ := by
        rw [WithLp.prod_norm_eq_sup, Real.norm_eq_abs]
        exact le_max_left _ _
      have ha2 : |a.snd| ≤ ‖a‖ := by
        rw [WithLp.prod_norm_eq_sup, Real.norm_eq_abs]
        exact le_max_right _ _
      calc ‖fwdFun a x‖ = |a.fst * x.fst + a.snd * x.snd| := by rw [hval, Real.norm_eq_abs]
        _ ≤ |a.fst| * |x.fst| + |a.snd| * |x.snd| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖a‖ * ‖x.fst‖ + ‖a‖ * ‖x.snd‖ := by gcongr <;> simp [Real.norm_eq_abs]
        _ = ‖a‖ * ‖x‖ := by rw [hx1, mul_add]
    · rw [WithLp.prod_norm_eq_sup]
      refine max_le ?_ ?_
      · simpa [fwdFun, Real.norm_eq_abs] using
          (fwdFun a).unit_le_opNorm (WithLp.toLp 1 (1, 0))
            (by rw [WithLp.prod_norm_eq_of_L1]; norm_num)
      · simpa [fwdFun, Real.norm_eq_abs] using
          (fwdFun a).unit_le_opNorm (WithLp.toLp 1 (0, 1))
            (by rw [WithLp.prod_norm_eq_of_L1]; norm_num)
  exact
    { toFun := fwdFun
      map_add' := fun a b ↦ by
        ext x
        simp only [fwdFun, add_apply, smul_apply, WithLp.add_fst, WithLp.add_snd, smul_eq_mul]
        ring
      map_smul' := fun c a ↦ by
        ext x
        simp only [fwdFun, add_apply, smul_apply, WithLp.smul_fst, WithLp.smul_snd,
          smul_eq_mul, RingHom.id_apply]
        ring
      invFun := invFun
      left_inv := fun a ↦ by
        apply WithLp.ofLp_injective ⊤
        ext <;> simp [fwdFun, invFun]
      right_inv := fun f ↦ by
        ext x
        have hx : x = x.fst • WithLp.toLp 1 (1, 0) + x.snd • WithLp.toLp 1 (0, 1) := by
          apply WithLp.ofLp_injective 1
          ext <;> simp
        conv_rhs => rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        simp [fwdFun, invFun, mul_comm]
      norm_map' := hnorm }

/-- On `WithLp 1 (ℝ × ℝ)`, the coordinate-sum functional `x' = pr₁ + pr₂` is an extreme point of
the dual closed unit ball (`IsRotundPoint`). -/
theorem isRotundPoint_strongDual_withLpOne_fst_add_snd :
    IsRotundPoint (WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ + WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ) := by
  have heq : WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ + WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ =
      dualWithLpOneEquiv (WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ))) := by
    ext x; simp [dualWithLpOneEquiv]
  rw [heq, dualWithLpOneEquiv.isRotundPoint_iff]
  exact isRotundPoint_toLp_top_one_one

/-- On `WithLp 1 (ℝ × ℝ)`, the coordinate-sum functional `x' = pr₁ + pr₂` fails sphere-rotundity
even though it is an extreme point of the dual unit ball. -/
theorem not_isSphereRotundPoint_strongDual_withLpOne_fst_add_snd :
    ¬ IsSphereRotundPoint (WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ + WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ) := by
  have heq : WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ + WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ =
      dualWithLpOneEquiv (WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ))) := by
    ext x; simp [dualWithLpOneEquiv]
  rw [heq, dualWithLpOneEquiv.isSphereRotundPoint_iff]
  exact not_isSphereRotundPoint_toLp_top_one_one

/-- On `WithLp 1 (ℝ × ℝ)`, the coordinate-sum functional `x' = pr₁ + pr₂` has norm `1` and fails
`IsWeakStarAlmostLURPoint`, illustrating Theorem E's sharpness against extreme-point rotundity. -/
theorem not_isWeakStarAlmostLURPoint_strongDual_withLpOne_fst_add_snd :
    ¬ IsWeakStarAlmostLURPoint (WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ + WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ) := by
  have hnorm : ‖WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ + WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ‖ = 1 := by
    have heq : WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ + WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ =
        dualWithLpOneEquiv (WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ))) := by
      ext x; simp [dualWithLpOneEquiv]
    rw [heq, dualWithLpOneEquiv.norm_map, WithLp.prod_norm_eq_sup]
    norm_num
  intro hw
  exact not_isSphereRotundPoint_strongDual_withLpOne_fst_add_snd <|
    ((tfae_isSphereRotundPoint_strongDual _ hnorm).out 2 1).mp hw

end Witnesses

end NormedSpace
