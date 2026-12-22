module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Symmetric Norming Sets, Minimax Simons Inequality, and Rainwater–Simons Limsup Identity

This module develops bipolar weak*-closed convex hulls for symmetric norming sets, the minimax
convex-hull formulation of Simons's inequality, and the Rainwater–Simons extreme-point limsup
identity on real locally convex and Banach spaces, together with concrete positive and
hypothesis-sharpness witnesses.

## Main declarations

* `WeakDual.toStrongDual_mem_extremePoints_iff`,
  `StrongDual.toWeakDual_mem_extremePoints_preimage_iff`: extreme-point transport between
  `StrongDual` and `WeakDual`.
* `StrongDual.closure_convexHull_toWeakDual_eq_closedBall`,
  `StrongDual.closure_convexHull_toWeakDual_eq_closedBall_of_sSup`,
  `StrongDual.toWeakDual_extremePoints_closedBall_subset_closure`,
  `StrongDual.extremePoints_closedBall_subset_of_isClosed_toWeakDual`: bipolar weak*-closed convex
  hull and Milman localization for symmetric norming sets.
* `NormedSpace.sInf_sSup_convexHull_le_sSup_limsup`: Simons's 1972 minimax limsup inequality.
* `StrongDual.exists_mem_extremePoints_closedBall_apply_eq_norm`,
  `StrongDual.extremePoints_closedBall_nonempty`,
  `StrongDual.limsup_le_sSup_limsup_extremePoints`, `StrongDual.sSup_limsup_extremePoints_eq`,
  `StrongDual.forall_tendsto_iff_forall_extremePoints_tendsto`,
  `NormedSpace.tendsto_toWeakSpace_iff_forall_extremePoints_tendsto`: Rainwater–Simons limsup
  identity and Rainwater's weak convergence theorem.
* `StrongDual.sSup_limsup_extremePoints_alternating_real`,
  `ZeroAtInftyContinuousMap.closure_convexHull_signedEval_toWeakDual`,
  `ZeroAtInftyContinuousMap.extremePoints_closedBall_strongDual_subset_signedEval`,
  `ZeroAtInftyContinuousMap.tendsto_toWeakSpace_iff_forall_apply_tendsto`,
  `NormedSpace.exists_not_extremePoints_closure_convexHull_subset_of_not_isCompact`,
  `NormedSpace.exists_sInf_sSup_convexHull_gt_sSup_limsup`: concrete witnesses and sharpness.

## References

* D. P. Milman, *Dokl. Akad. Nauk SSSR* 57 (1947), 119–122.
* J. Rainwater, *Proc. Amer. Math. Soc.* 14 (1963), 999.
* S. Simons, *Pacific J. Math.* 40 (1972), 703–708.
* M. Fabian et al., *Banach Space Theory*, Springer, 2011, Theorem 3.66, Fact 3.119, Theorem 3.124.
* Piotr Borodulin-Nadzieja, Barnabás Farkas, Sebastian Jachimek, Anna Pelczar-Barwacz, *The zoo
  of combinatorial Banach spaces*, arXiv:2404.01733 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology
open scoped ZeroAtInfty

/-! ### 1. Bipolar weak*-closed convex hull of a symmetric norming set -/

section BipolarNorming

namespace WeakDual

/-- Membership in `extremePoints ℝ` pulls back across `WeakDual.toStrongDual`. -/
@[simp, grind =]
theorem toStrongDual_mem_extremePoints_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {s : Set (StrongDual ℝ X)} {φ : WeakDual ℝ X} :
    WeakDual.toStrongDual φ ∈ extremePoints ℝ s ↔
      φ ∈ extremePoints ℝ (WeakDual.toStrongDual ⁻¹' s) := by
  simp only [mem_extremePoints_iff_left, mem_preimage]; constructor
  · rintro ⟨hφ, hex⟩
    refine ⟨hφ, fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ WeakDual.toStrongDual.injective ?_⟩
    have hmix' : a • WeakDual.toStrongDual ψ₁ + b • WeakDual.toStrongDual ψ₂ =
        WeakDual.toStrongDual φ := by
      simpa only [map_add, map_smul] using congrArg WeakDual.toStrongDual hmix
    exact hex (WeakDual.toStrongDual ψ₁) hψ₁ (WeakDual.toStrongDual ψ₂) hψ₂
      ⟨a, b, ha, hb, hab, hmix'⟩
  · rintro ⟨hφ, hex⟩
    refine ⟨hφ, fun f₁ hf₁ f₂ hf₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hmix' : a • StrongDual.toWeakDual f₁ + b • StrongDual.toWeakDual f₂ = φ := by
      simpa only [map_add, map_smul, WeakDual.toWeakDual_toStrongDual] using
        congrArg StrongDual.toWeakDual hmix
    exact congrArg WeakDual.toStrongDual <|
      hex (StrongDual.toWeakDual f₁) hf₁ (StrongDual.toWeakDual f₂) hf₂ ⟨a, b, ha, hb, hab, hmix'⟩

end WeakDual

namespace StrongDual

section ExtremeTransport

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Membership in `extremePoints ℝ` transports across `StrongDual.toWeakDual`. -/
@[simp, grind =]
theorem toWeakDual_mem_extremePoints_preimage_iff {s : Set (StrongDual ℝ X)}
    {f : StrongDual ℝ X} :
    StrongDual.toWeakDual f ∈ extremePoints ℝ (WeakDual.toStrongDual ⁻¹' s) ↔
      f ∈ extremePoints ℝ s := by
  rw [← WeakDual.toStrongDual_mem_extremePoints_iff, StrongDual.toStrongDual_toWeakDual]

end ExtremeTransport

section Normed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Bipolar weak*-closed convex hull of a symmetric norming set**: if `W ⊆ StrongDual ℝ X` is
symmetric (`∀ f ∈ W, -f ∈ W`), bounded by `1` in operator norm (`∀ f ∈ W, ‖f‖ ≤ 1`), and norms `X`
(`∀ x : X, ∀ r < ‖x‖, ∃ f ∈ W, r < |f x|`), then in `WeakDual ℝ X` the closure of the convex hull
of `StrongDual.toWeakDual '' W` equals `WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1`. -/
theorem closure_convexHull_toWeakDual_eq_closedBall {W : Set (StrongDual ℝ X)}
    (hsym : ∀ f ∈ W, -f ∈ W) (hle : ∀ f ∈ W, ‖f‖ ≤ 1)
    (hnorm : ∀ x : X, ∀ r < ‖x‖, ∃ f ∈ W, r < |f x|) :
    closure (convexHull ℝ (StrongDual.toWeakDual '' W)) =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
  have hsub : StrongDual.toWeakDual '' W ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
    rintro _ ⟨f, hf, rfl⟩; simpa [mem_closedBall_zero_iff] using hle f hf
  have hconv_ball : Convex ℝ (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1) :=
    (convex_closedBall (0 : StrongDual ℝ X) 1).linear_preimage WeakDual.toStrongDual.toLinearMap
  refine Subset.antisymm
    (closure_minimal (convexHull_min hsub hconv_ball) (WeakDual.isClosed_closedBall 0 1))
    fun φ hφ ↦ ?_
  by_contra hφK
  obtain ⟨l, u, hlu, huφ⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hφK
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply l
  have hfW : ∀ f ∈ W, |f x| < u := fun f hf ↦ by
    have hpos : f x < u := hx (StrongDual.toWeakDual f) ▸
      hlu _ (subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hf)))
    have hneg : -f x < u := by
      have h2 := hlu (StrongDual.toWeakDual (-f))
        (subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ (hsym f hf))))
      rwa [hx, StrongDual.toWeakDual_apply, neg_apply] at h2
    exact abs_lt.mpr ⟨by linarith, hpos⟩
  have hxu : ‖x‖ ≤ u := not_lt.mp fun hlt ↦
    let ⟨f, hf, hrf⟩ := hnorm x u hlt; hrf.not_ge (hfW f hf).le
  have hφx : l φ ≤ u := by
    rw [hx]
    exact (le_abs_self ((WeakDual.toStrongDual φ) x)).trans <|
      ((WeakDual.toStrongDual φ).le_opNorm x).trans <|
        (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp hφ)).trans hxu
  exact huφ.not_ge hφx

/-- Supremum version of `StrongDual.closure_convexHull_toWeakDual_eq_closedBall` for a nonempty
symmetric set `W ⊆ StrongDual ℝ X` satisfying `‖x‖ ≤ sSup ((fun f ↦ |f x|) '' W)`. -/
theorem closure_convexHull_toWeakDual_eq_closedBall_of_sSup {W : Set (StrongDual ℝ X)}
    (hne : W.Nonempty) (hsym : ∀ f ∈ W, -f ∈ W) (hle : ∀ f ∈ W, ‖f‖ ≤ 1)
    (hnorm : ∀ x : X, ‖x‖ ≤ sSup ((fun f : StrongDual ℝ X ↦ |f x|) '' W)) :
    closure (convexHull ℝ (StrongDual.toWeakDual '' W)) =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
  refine closure_convexHull_toWeakDual_eq_closedBall hsym hle fun x r hr ↦ ?_
  obtain hr0 | hr0 := lt_or_ge r 0
  · obtain ⟨f₀, hf₀⟩ := hne; exact ⟨f₀, hf₀, hr0.trans_le (abs_nonneg _)⟩
  · have hbdd : BddAbove ((fun f : StrongDual ℝ X ↦ |f x|) '' W) := ⟨‖x‖, by
      rintro _ ⟨f, hf, rfl⟩
      exact (f.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hle f hf))⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, hrf⟩ := (lt_csSup_iff hbdd (hne.image _)).mp (hr.trans_le (hnorm x))
    exact ⟨f, hf, hrf⟩

/-- Every extreme point of the closed unit ball of `StrongDual ℝ X` maps into the weak* closure of
any symmetric norming subset `W` of the closed unit ball. -/
theorem toWeakDual_extremePoints_closedBall_subset_closure {W : Set (StrongDual ℝ X)}
    (hsym : ∀ f ∈ W, -f ∈ W) (hle : ∀ f ∈ W, ‖f‖ ≤ 1)
    (hnorm : ∀ x : X, ∀ r < ‖x‖, ∃ f ∈ W, r < |f x|) {f : StrongDual ℝ X}
    (hf : f ∈ extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1)) :
    StrongDual.toWeakDual f ∈ closure (StrongDual.toWeakDual '' W) := by
  have hball := closure_convexHull_toWeakDual_eq_closedBall hsym hle hnorm
  have hf_ext : StrongDual.toWeakDual f ∈
      extremePoints ℝ (closure (convexHull ℝ (StrongDual.toWeakDual '' W))) := by
    rwa [hball, toWeakDual_mem_extremePoints_preimage_iff]
  exact TauCeti.extremePoints_closure_convexHull_subset_closure
    (hball ▸ WeakDual.isCompact_closedBall 0 1) hf_ext

/-- If `W ⊆ StrongDual ℝ X` is symmetric, bounded by `1`, norming, and has weak*-closed image in
`WeakDual ℝ X`, then `extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1) ⊆ W`. -/
theorem extremePoints_closedBall_subset_of_isClosed_toWeakDual {W : Set (StrongDual ℝ X)}
    (hsym : ∀ f ∈ W, -f ∈ W) (hle : ∀ f ∈ W, ‖f‖ ≤ 1)
    (hnorm : ∀ x : X, ∀ r < ‖x‖, ∃ f ∈ W, r < |f x|)
    (hcl : IsClosed (StrongDual.toWeakDual '' W)) :
    extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1) ⊆ W := by
  intro f hf
  have hmem := toWeakDual_extremePoints_closedBall_subset_closure hsym hle hnorm hf
  rw [hcl.closure_eq] at hmem; rcases hmem with ⟨g, hg, hfg⟩
  exact StrongDual.toWeakDual.injective hfg ▸ hg

end Normed

end StrongDual

end BipolarNorming

/-! ### 3. Simons's inequality (1972) -/

section SimonsInequality

private lemma isBoundedUnder_atTop_of_abs_le {u : ℕ → ℝ} {M : ℝ} (h : ∀ n, |u n| ≤ M) :
    Filter.IsBoundedUnder (· ≤ ·) atTop u :=
  ⟨M, eventually_map.mpr (Eventually.of_forall fun n ↦ (abs_le.mp (h n)).2)⟩

private lemma isCoboundedUnder_atTop_of_abs_le {u : ℕ → ℝ} {M : ℝ} (h : ∀ n, |u n| ≤ M) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
  Filter.IsCoboundedUnder.of_frequently_ge (Frequently.of_forall fun n ↦ (abs_le.mp (h n)).1)

private lemma limsup_le_of_abs_le {u : ℕ → ℝ} {M : ℝ} (h : ∀ n, |u n| ≤ M) :
    Filter.limsup u atTop ≤ M :=
  Filter.limsup_le_of_le (isCoboundedUnder_atTop_of_abs_le h)
    (Eventually.of_forall fun n ↦ (abs_le.mp (h n)).2)

private lemma limsup_comp_le_of_strictMono {u : ℕ → ℝ} {M : ℝ} (h : ∀ n, |u n| ≤ M)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Filter.limsup (fun k ↦ u (φ k)) atTop ≤ Filter.limsup u atTop :=
  le_of_forall_pos_le_add fun _ hδ ↦
    have hev := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right (Filter.limsup u atTop) hδ)
      (isBoundedUnder_atTop_of_abs_le h)
    Filter.limsup_le_of_le (isCoboundedUnder_atTop_of_abs_le fun k ↦ h (φ k))
      ((hφ.tendsto_atTop.eventually hev).mono fun _ hk ↦ hk.le)

namespace NormedSpace

private lemma hasSum_half_pow_succ : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 :=
  (hasSum_geometric_two' (1 : ℝ)).congr_fun fun j ↦ by
    rw [pow_succ', div_eq_mul_inv (1 / 2 : ℝ), ← inv_pow, one_div]

private lemma abs_le_of_mem_convexHull_range {Z : Type*} {z : ℕ → Z → ℝ} {M : ℝ}
    (hM : ∀ (n : ℕ) (ζ : Z), |z n ζ| ≤ M) {y : Z → ℝ}
    (hy : y ∈ convexHull ℝ (Set.range z)) (ζ : Z) : |y ζ| ≤ M := by
  refine abs_le.mpr (convexHull_min (t := {w : Z → ℝ | -M ≤ w ζ ∧ w ζ ≤ M}) ?_ ?_ hy)
  · rintro _ ⟨n, rfl⟩; exact abs_le.mp (hM n ζ)
  · rintro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma exists_hasSum_of_mem_convexHull_range {Z : Type*} {z : ℕ → Z → ℝ} {y : Z → ℝ}
    (hy : y ∈ convexHull ℝ (Set.range z)) :
    ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧ HasSum w 1 ∧ ∀ ζ : Z, y ζ = ∑' n, w n * z n ζ := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hy
  let w' : ℕ → ℝ := fun n ↦ if n ∈ s then w n else 0
  have hw'_sum : ∑ n ∈ s, w' n = 1 := hw1 ▸ Finset.sum_congr rfl fun n hn ↦ by simp [w', hn]
  refine ⟨w', fun n ↦ by by_cases hn : n ∈ s <;> simp [w', hn, hw0 n],
    hw'_sum ▸ hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [w', hn], fun ζ ↦ ?_⟩
  rw [Finset.affineCombination_eq_linear_combination s z w hw1,
    (hasSum_sum_of_ne_finset_zero fun n (hn : n ∉ s) ↦ by simp [w', hn] :
      HasSum (fun n ↦ w' n * z n ζ) _).tsum_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [w', hn]

private lemma exists_l1_combination_of_seq {Z : Type*} {z : ℕ → Z → ℝ} {M : ℝ}
    (hM : ∀ (n : ℕ) (ζ : Z), |z n ζ| ≤ M) {y : ℕ → Z → ℝ}
    (hy : ∀ j, y j ∈ convexHull ℝ (Set.range z)) :
    ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧ HasSum t 1 ∧
      ∀ ζ : Z, (∑' n, t n * z n ζ) = ∑' j, (1 / 2 : ℝ) ^ (j + 1) * y j ζ := by
  choose w hw0 hw1 hwy using fun j ↦ exists_hasSum_of_mem_convexHull_range (hy j)
  let f : ℕ → ℕ → ℝ := fun j n ↦ (1 / 2 : ℝ) ^ (j + 1) * w j n
  have hf_nn : ∀ j n, 0 ≤ f j n := fun j n ↦ mul_nonneg (by positivity) (hw0 j n)
  have hf_row : ∀ j, HasSum (f j) ((1 / 2 : ℝ) ^ (j + 1)) := fun j ↦ by
    simpa [f, mul_one] using (hw1 j).mul_left ((1 / 2 : ℝ) ^ (j + 1))
  have hf_summable : Summable (uncurry f) := by
    rw [summable_prod_of_nonneg fun ⟨j, n⟩ ↦ hf_nn j n]
    exact ⟨fun j ↦ (hf_row j).summable,
      hasSum_half_pow_succ.summable.congr fun j ↦ ((hf_row j).tsum_eq).symm⟩
  have hf_col : ∀ n, Summable (fun j ↦ f j n) := fun n ↦ hf_summable.prod_symm.prod_factor n
  let t : ℕ → ℝ := fun n ↦ ∑' j, f j n
  have ht_hasSum : HasSum t 1 := by
    have hfib := hf_summable.hasSum.prod_fiberwise hf_row
    have hprod : HasSum (uncurry f) 1 := (hfib.unique hasSum_half_pow_succ) ▸ hf_summable.hasSum
    exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod |>.prod_fiberwise fun n ↦ (hf_col n).hasSum
  refine ⟨t, fun n ↦ tsum_nonneg (hf_nn · n), ht_hasSum, fun ζ ↦ ?_⟩
  let g : ℕ → ℕ → ℝ := fun j n ↦ f j n * z n ζ
  have hg_sum : Summable (uncurry g) := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun ⟨j, n⟩ ↦ by
      rw [Real.norm_eq_abs, uncurry, abs_mul, abs_of_nonneg (hf_nn j n)]
      exact mul_le_mul_of_nonneg_left (hM n ζ) (hf_nn j n))
    (hf_summable.mul_right M)).of_norm
  calc ∑' n, t n * z n ζ
      = ∑' n, ∑' j, g j n := tsum_congr fun n ↦ tsum_mul_right.symm
    _ = ∑' j, ∑' n, g j n :=
        hg_sum.tsum_comm' (fun j ↦ hg_sum.prod_factor j) (fun n ↦ hg_sum.prod_symm.prod_factor n)
    _ = ∑' j, (1 / 2 : ℝ) ^ (j + 1) * y j ζ := tsum_congr fun j ↦ by
        rw [hwy j ζ, ← tsum_mul_left]; exact tsum_congr fun n ↦ by simp [g, f, mul_assoc]

private lemma abs_add_pow_smul_le {Z : Type*} {p u : Z → ℝ} {B M : ℝ} (k : ℕ)
    (hp : ∀ ζ, |p ζ| ≤ B) (hu : ∀ ζ, |u ζ| ≤ M) (ζ : Z) :
    |(p + (1 / 2 : ℝ) ^ k • u) ζ| ≤ B + M := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hmul : |(1 / 2 : ℝ) ^ k * u ζ| ≤ M := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hpow (hu ζ) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  exact (abs_add_le _ _).trans (add_le_add (hp ζ) hmul)

private lemma bddAbove_add_pow_smul {Z : Type*} {p u : Z → ℝ} {B M : ℝ} (k : ℕ)
    (hp : ∀ ζ, |p ζ| ≤ B) (hu : ∀ ζ, |u ζ| ≤ M) :
    BddAbove (Set.range (p + (1 / 2 : ℝ) ^ k • u)) :=
  ⟨B + M, by rintro _ ⟨ζ, rfl⟩; exact (abs_le.mp (abs_add_pow_smul_le k hp hu ζ)).2⟩

private lemma bddBelow_stepImage {Z : Type*} [Nonempty Z] {z : ℕ → Z → ℝ} {M B : ℝ}
    (hM : ∀ n ζ, |z n ζ| ≤ M) (k : ℕ) {p : Z → ℝ} (hp : ∀ ζ, |p ζ| ≤ B)
    {A : Set (Z → ℝ)} (hA : A ⊆ convexHull ℝ (Set.range z)) :
    BddBelow ((fun u : Z → ℝ ↦ sSup (Set.range (p + (1 / 2 : ℝ) ^ k • u))) '' A) := by
  obtain ⟨ζ₀⟩ := ‹Nonempty Z›
  refine ⟨-(B + M), ?_⟩; rintro _ ⟨u, hu, rfl⟩
  have huM : ∀ ζ, |u ζ| ≤ M := abs_le_of_mem_convexHull_range hM (hA hu)
  exact (abs_le.mp (abs_add_pow_smul_le k hp huM ζ₀)).1.trans
    (le_csSup (bddAbove_add_pow_smul k hp huM) (mem_range_self ζ₀))

private lemma exists_simons_seq {Z : Type*} {z : ℕ → Z → ℝ} {M δ : ℝ}
    (hM : ∀ n ζ, |z n ζ| ≤ M) (hδ : 0 < δ) :
    ∃ (s y : ℕ → Z → ℝ), s 0 = 0 ∧ (∀ k, s (k + 1) = s k + (1 / 2 : ℝ) ^ (k + 1) • y k) ∧
      (∀ k, ∃ B : ℝ, ∀ ζ, |s k ζ| ≤ B) ∧ (∀ k, y k ∈ convexHull ℝ (z '' Ici k)) ∧
      (∀ k, sSup (Set.range (s k + (1 / 2 : ℝ) ^ k • y k)) <
        sInf ((fun u : Z → ℝ ↦ sSup (Set.range (s k + (1 / 2 : ℝ) ^ k • u))) ''
          convexHull ℝ (z '' Ici k)) + δ * (1 / 2 : ℝ) ^ (2 * k + 1)) := by
  let C : ℕ → Set (Z → ℝ) := fun m ↦ convexHull ℝ (z '' Ici m)
  have hC_sub : ∀ m, C m ⊆ convexHull ℝ (Set.range z) := fun m ↦
    convexHull_mono (image_subset_range z (Ici m))
  have hC_ne : ∀ m, (C m).Nonempty := fun m ↦
    ⟨z m, subset_convexHull ℝ _ (mem_image_of_mem z self_mem_Ici)⟩
  let stepInf (k : ℕ) (p : Z → ℝ) : ℝ :=
    sInf ((fun u : Z → ℝ ↦ sSup (Set.range (p + (1 / 2 : ℝ) ^ k • u))) '' C k)
  have hstep : ∀ (k : ℕ) (p : {f : Z → ℝ // ∃ B : ℝ, ∀ ζ, |f ζ| ≤ B}),
      ∃ u ∈ C k, sSup (Set.range (p.val + (1 / 2 : ℝ) ^ k • u)) <
        stepInf k p.val + δ * (1 / 2 : ℝ) ^ (2 * k + 1) := fun k ⟨p, B, _⟩ ↦ by
    have hpos := mul_pos hδ (by positivity : (0 : ℝ) < (1 / 2) ^ (2 * k + 1))
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt ((hC_ne k).image _) (lt_add_of_pos_right (stepInf k p) hpos)
    exact ⟨u, hu, hlt⟩
  choose uChoose hu_mem hu_lt using hstep
  let state : ℕ → {f : Z → ℝ // ∃ B : ℝ, ∀ ζ, |f ζ| ≤ B} :=
    Nat.rec ⟨0, 0, fun _ ↦ by simp⟩ fun k st ↦
      ⟨st.val + (1 / 2 : ℝ) ^ (k + 1) • uChoose k st, let ⟨B, hB⟩ := st.property
        ⟨B + M, abs_add_pow_smul_le (k + 1) hB
          (abs_le_of_mem_convexHull_range hM (hC_sub k (hu_mem k st)))⟩⟩
  exact ⟨fun k ↦ (state k).val, fun k ↦ uChoose k (state k), rfl, fun _ ↦ rfl,
    fun k ↦ (state k).property, fun k ↦ hu_mem k (state k), fun k ↦ hu_lt k (state k)⟩

/-- **Simons's inequality (1972)**: if `Z` is nonempty, `z : ℕ → Z → ℝ` is uniformly bounded, and
every `ℓ¹`-convex combination `ζ ↦ ∑' n, t n * z n ζ` (`t n ≥ 0`, `HasSum t 1`) attains its
supremum at some point `ζ₀ : Z`, then
`sInf { sSup (Set.range y) | y ∈ convexHull ℝ (Set.range z) } ≤
  sSup (Set.range fun ζ : Z ↦ Filter.limsup (fun n ↦ z n ζ) Filter.atTop)`. -/
theorem sInf_sSup_convexHull_le_sSup_limsup {Z : Type*} [Nonempty Z] {z : ℕ → Z → ℝ}
    (hbdd : ∃ M : ℝ, ∀ (n : ℕ) (ζ : Z), |z n ζ| ≤ M)
    (hmax : ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → HasSum t 1 →
      ∃ ζ₀ : Z, ∀ ζ : Z, (∑' n, t n * z n ζ) ≤ ∑' n, t n * z n ζ₀) :
    sInf { sSup (Set.range y) | y ∈ convexHull ℝ (Set.range z) } ≤
      sSup (Set.range fun ζ : Z ↦ Filter.limsup (fun n ↦ z n ζ) Filter.atTop) := by
  classical
  obtain ⟨M, hM⟩ := hbdd
  let C : ℕ → Set (Z → ℝ) := fun m ↦ convexHull ℝ (z '' Ici m)
  have hC_sub : ∀ m, C m ⊆ convexHull ℝ (Set.range z) := fun m ↦
    convexHull_mono (image_subset_range z (Ici m))
  have hC_anti : Antitone C := fun m₁ m₂ hm ↦ convexHull_mono (image_mono (Ici_subset_Ici.mpr hm))
  have hC_ne : ∀ m, (C m).Nonempty := fun m ↦
    ⟨z m, subset_convexHull ℝ _ (mem_image_of_mem z self_mem_Ici)⟩
  let R : ℝ := sSup (Set.range fun ζ : Z ↦ Filter.limsup (fun n ↦ z n ζ) Filter.atTop)
  have hR_bdd : BddAbove (Set.range fun ζ : Z ↦ Filter.limsup (fun n ↦ z n ζ) Filter.atTop) :=
    ⟨M, by rintro _ ⟨ζ, rfl⟩; exact limsup_le_of_abs_le fun n ↦ hM n ζ⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s, y, hs_zero, hs_succ, hs_bdd, hy_mem, hy_lt⟩ := exists_simons_seq hM hε2
  let r : ℕ → ℝ := fun k ↦
    sInf ((fun u : Z → ℝ ↦ sSup (Set.range (s k + (1 / 2 : ℝ) ^ k • u))) '' C k)
  have hr_bdd : ∀ k, BddBelow
      ((fun u : Z → ℝ ↦ sSup (Set.range (s k + (1 / 2 : ℝ) ^ k • u))) '' C k) := fun k ↦
    let ⟨B, hB⟩ := hs_bdd k; bddBelow_stepImage hM k hB (hC_sub k)
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun k ↦ by
    refine le_csInf ((hC_ne (k + 1)).image _) ?_; rintro _ ⟨u, hu, rfl⟩
    have hmid_mem : (1 / 2 : ℝ) • y k + (1 / 2 : ℝ) • u ∈ C k :=
      convex_convexHull ℝ (z '' Ici k) (hy_mem k) (hC_anti (Nat.le_succ k) hu)
        (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq : s (k + 1) + (1 / 2 : ℝ) ^ (k + 1) • u =
        s k + (1 / 2 : ℝ) ^ k • ((1 / 2 : ℝ) • y k + (1 / 2 : ℝ) • u) := by
      ext ζ; simp only [hs_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]; ring
    dsimp only; rw [hmid_eq]; exact csInf_le (hr_bdd k) (mem_image_of_mem _ hmid_mem)
  obtain ⟨t, ht0, ht1, ht_eq⟩ := exists_l1_combination_of_seq hM (fun j ↦ hC_sub j (hy_mem j))
  obtain ⟨ζ₀, hζ₀⟩ := hmax t ht0 ht1
  have hy_abs : ∀ m ζ, |y m ζ| ≤ M := fun m ↦
    abs_le_of_mem_convexHull_range hM (hC_sub m (hy_mem m))
  have hy_sum : ∀ (k : ℕ) (ζ : Z),
      Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * y (k + j) ζ) := fun k ζ ↦
    Summable.of_norm_bounded (hasSum_half_pow_succ.summable.mul_right M) fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hy_abs (k + j) ζ) (by positivity)
  let tail : ℕ → Z → ℝ := fun k ζ ↦ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * y (k + j) ζ
  have hY_max : ∀ ζ : Z, tail 0 ζ ≤ tail 0 ζ₀ := fun ζ ↦ by
    simpa only [tail, Nat.zero_add, ht_eq] using hζ₀ ζ
  have htail_step : ∀ (k : ℕ) (ζ : Z),
      tail k ζ = (1 / 2 : ℝ) * y k ζ + (1 / 2 : ℝ) * tail (k + 1) ζ := fun k ζ ↦ by
    dsimp only [tail]; rw [(hy_sum k ζ).tsum_eq_zero_add]
    simp only [Nat.zero_add, pow_one, Nat.add_zero]
    congr 1; rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    rw [show k + (j + 1) = k + 1 + j by omega, pow_succ']; ring
  have hY_split : ∀ (k : ℕ) (ζ : Z), tail 0 ζ = s k ζ + (1 / 2 : ℝ) ^ k * tail k ζ := fun k ↦ by
    induction k with
    | zero => intro ζ; simp [hs_zero]
    | succ k ih =>
      intro ζ; rw [ih ζ, htail_step k ζ, hs_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]; ring
  have htail_abs : ∀ (k : ℕ) (ζ : Z), |tail k ζ| ≤ M := fun k ζ ↦
    (norm_tsum_le_tsum_norm (hy_sum k ζ).norm).trans <|
      ((hy_sum k ζ).abs.tsum_le_tsum (fun j ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hy_abs (k + j) ζ) (by positivity))
        (hasSum_half_pow_succ.summable.mul_right M)).trans_eq
        (by rw [tsum_mul_right, hasSum_half_pow_succ.tsum_eq, one_mul])
  have hr_le_Y : ∀ k, r k ≤ tail 0 ζ₀ := fun k ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
    have hpow0 : Tendsto (fun m : ℕ ↦ 2 * M * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (2 * M)
    obtain ⟨m, hm_ge, hm_lt⟩ :=
      ((eventually_ge_atTop k).and (hpow0.eventually (gt_mem_nhds hδ))).exists
    have hrm : r m ≤ tail 0 ζ₀ + 2 * M * (1 / 2 : ℝ) ^ m :=
      (csInf_le (hr_bdd m) (mem_image_of_mem _
        (subset_convexHull ℝ _ (mem_image_of_mem z self_mem_Ici)))).trans <|
        csSup_le (range_nonempty _) (by
          rintro _ ⟨ζ, rfl⟩; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
          nlinarith [hY_split m ζ, (abs_le.mp (htail_abs m ζ)).1, (abs_le.mp (hM m ζ)).2, hY_max ζ])
    linarith [hr_mono hm_ge]
  let T : ℕ → ℝ := fun k ↦ tail k ζ₀
  have hT_tele : ∀ k, T k ≤ T (k + 1) + (ε / 2) * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    obtain ⟨B, hB⟩ := hs_bdd k
    have hpt : s k ζ₀ + (1 / 2 : ℝ) ^ k * y k ζ₀ ≤ r k + (ε / 2) * (1 / 2 : ℝ) ^ (2 * k + 1) :=
      (le_csSup (bddAbove_add_pow_smul k hB (hy_abs k)) (mem_range_self ζ₀)).trans (hy_lt k).le
    have hcomb : (1 / 2 : ℝ) ^ k * y k ζ₀ ≤
        (1 / 2 : ℝ) ^ k * T k + (ε / 2) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
      linarith [hY_split k ζ₀, hr_le_Y k]
    have hmul' := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 ^ k)
    have hc1 : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * y k ζ₀) = y k ζ₀ := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    have hc2 : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * T k) = T k := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    have hp : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add, ← mul_assoc, ← mul_pow]; norm_num
    rw [mul_add, hc1, hc2, ← mul_left_comm, hp] at hmul'; linarith [htail_step k ζ₀]
  have hT_ind : ∀ k, T 0 ≤ T k + (ε / 2) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; linarith [hT_tele k]
  have hT_lower : ∀ k, r 0 ≤ T k + ε / 2 := fun k ↦ by
    have hsum_le : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 :=
      (hasSum_half_pow_succ.summable.sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity).trans_eq
        hasSum_half_pow_succ.tsum_eq
    nlinarith [hT_ind k, hr_le_Y 0]
  obtain ⟨K, hK⟩ := eventually_atTop.mp <| Filter.eventually_lt_of_limsup_lt
    (lt_of_le_of_lt (le_csSup hR_bdd (mem_range_self ζ₀)) (lt_add_of_pos_right R hε2))
    (isBoundedUnder_atTop_of_abs_le fun n ↦ hM n ζ₀)
  have hy_upper : ∀ m, K ≤ m → y m ζ₀ ≤ R + ε / 2 := fun m hm ↦ by
    refine convexHull_min (t := {w : Z → ℝ | w ζ₀ ≤ R + ε / 2}) ?_ ?_ (hy_mem m)
    · rintro _ ⟨n, hn, rfl⟩; exact (hK n (hm.trans (mem_Ici.mp hn))).le
    · intro u hu v hv a b ha hb hab
      change a * u ζ₀ + b * v ζ₀ ≤ R + ε / 2
      exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have hTK_le : T K ≤ R + ε / 2 :=
    ((hy_sum K ζ₀).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (hy_upper (K + j) (Nat.le_add_right K j)) (by positivity))
      (hasSum_half_pow_succ.summable.mul_right (R + ε / 2))).trans_eq
      (by rw [tsum_mul_right, hasSum_half_pow_succ.tsum_eq, one_mul])
  have hr0_eq : r 0 = sInf { sSup (Set.range y) | y ∈ convexHull ℝ (Set.range z) } := by
    have hC0 : C 0 = convexHull ℝ (Set.range z) := by simp [C]
    simp only [r, hs_zero, pow_zero, one_smul, zero_add, hC0]; rfl
  linarith [hT_lower K]

end NormedSpace

end SimonsInequality

/-! ### 4. Rainwater–Simons extreme-point limsup identity and Rainwater's theorem -/

section RainwaterSimons

namespace StrongDual

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma abs_apply_le_of_norm_le_one {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1) (v : X) :
    |f v| ≤ ‖v‖ := (f.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hf)

/-- In any real seminormed space `X`, for every `x : X` there exists an extreme point `f` of the
closed unit ball `Metric.closedBall (0 : StrongDual ℝ X) 1` satisfying `f x = ‖x‖`. -/
theorem exists_mem_extremePoints_closedBall_apply_eq_norm (x : X) :
    ∃ f ∈ extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1), f x = ‖x‖ := by
  let Bw : Set (WeakDual ℝ X) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1
  let F : Set (WeakDual ℝ X) := {ψ ∈ Bw | ψ x = ‖x‖}
  have hF_ne : F.Nonempty := let ⟨f, hf_norm, hfx⟩ := exists_dual_vector'' ℝ x
    ⟨StrongDual.toWeakDual f, mem_closedBall_zero_iff.mpr hf_norm, hfx⟩
  have hF_comp : IsCompact F := (WeakDual.isCompact_closedBall 0 1).inter_right
    (isClosed_eq (WeakDual.continuous_eval continuous_id x) continuous_const)
  have hBw_le : ∀ ψ ∈ Bw, ψ x ≤ ‖x‖ := fun ψ hψ ↦ (le_abs_self ((WeakDual.toStrongDual ψ) x)).trans
    (abs_apply_le_of_norm_le_one (mem_closedBall_zero_iff.mp hψ) x)
  have hF_ext : IsExtreme ℝ Bw F := by
    refine ⟨sep_subset _ _, fun ψ₁ hψ₁ ψ₂ hψ₂ ψ hψ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ⟨hψ₁, ?_⟩⟩
    have h1 := hBw_le ψ₁ hψ₁; have h2 := hBw_le ψ₂ hψ₂
    have heval : a * ψ₁ x + b * ψ₂ x = ‖x‖ := by
      simpa only [add_apply, smul_apply, smul_eq_mul, hψ.2] using
        congrArg (fun η : WeakDual ℝ X ↦ η x) hmix
    by_contra hne
    have ha_lt := mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 hne) ha
    have hb_le := mul_le_mul_of_nonneg_left h2 hb.le
    linarith [show a * ‖x‖ + b * ‖x‖ = ‖x‖ by rw [← add_mul, hab, one_mul]]
  obtain ⟨ψ₀, hψ₀⟩ := hF_comp.extremePoints_nonempty hF_ne
  refine ⟨WeakDual.toStrongDual ψ₀, ?_, (extremePoints_subset hψ₀).2⟩
  rw [WeakDual.toStrongDual_mem_extremePoints_iff]
  exact hF_ext.extremePoints_subset_extremePoints hψ₀

/-- The closed unit ball of `StrongDual ℝ X` has nonempty set of extreme points. -/
theorem extremePoints_closedBall_nonempty :
    (extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1)).Nonempty :=
  let ⟨f, hf, _⟩ := exists_mem_extremePoints_closedBall_apply_eq_norm (0 : X); ⟨f, hf⟩

private lemma bddAbove_limsup_closedBall {x : ℕ → X} (hx : Bornology.IsBounded (Set.range x)) :
    BddAbove { l : ℝ | ∃ g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
      l = Filter.limsup (fun n ↦ g (x n)) Filter.atTop } := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  refine ⟨max M 0, ?_⟩; rintro _ ⟨g, hg, rfl⟩
  exact limsup_le_of_abs_le fun n ↦
    (abs_apply_le_of_norm_le_one (mem_closedBall_zero_iff.mp hg) (x n)).trans <|
      (hM (x n) (mem_range_self n)).trans (le_max_left M 0)

end Seminormed

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Pointwise Rainwater–Simons inequality**: for any bounded sequence `x : ℕ → X` in a real
Banach space `X` and any functional `g` in the closed unit ball of `StrongDual ℝ X`,
`Filter.limsup (fun n ↦ g (x n)) Filter.atTop` is bounded above by the supremum of
`Filter.limsup (fun n ↦ f (x n)) Filter.atTop` over extreme points `f` of the dual unit ball. -/
theorem limsup_le_sSup_limsup_extremePoints {x : ℕ → X}
    (hx : Bornology.IsBounded (Set.range x)) {g : StrongDual ℝ X}
    (hg : g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1) :
    Filter.limsup (fun n ↦ g (x n)) Filter.atTop ≤
      sSup { l : ℝ | ∃ f ∈ extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1),
        l = Filter.limsup (fun n ↦ f (x n)) Filter.atTop } := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  let M' : ℝ := max M 0
  have hxM : ∀ n, ‖x n‖ ≤ M' := fun n ↦ (hM (x n) (mem_range_self n)).trans (le_max_left M 0)
  let E : Set (StrongDual ℝ X) := extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1)
  have hE_ne : Nonempty E := extremePoints_closedBall_nonempty.to_subtype
  have hf_norm : ∀ f : E, ‖f.val‖ ≤ 1 :=
      fun f ↦ mem_closedBall_zero_iff.mp (extremePoints_subset f.property)
  let S_ext : Set ℝ := { l : ℝ | ∃ f ∈ E, l = Filter.limsup (fun n ↦ f (x n)) Filter.atTop }
  have hS_ext_bdd : BddAbove S_ext := (bddAbove_limsup_closedBall hx).mono fun l hl ↦ by
    rcases hl with ⟨f, hf, rfl⟩; exact ⟨f, extremePoints_subset hf, rfl⟩
  have hg1 : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
  have hgbdd : ∀ n, |g (x n)| ≤ M' := fun n ↦ (abs_apply_le_of_norm_le_one hg1 (x n)).trans (hxM n)
  let L₀ : ℝ := Filter.limsup (fun n ↦ g (x n)) Filter.atTop
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_atTop_of_abs_le hgbdd)
      (sub_lt_self L₀ hε))
  let z : ℕ → E → ℝ := fun k f ↦ f.val (x (φ k))
  have hz_bdd : ∀ (k : ℕ) (f : E), |z k f| ≤ M' := fun k f ↦
    (abs_apply_le_of_norm_le_one (hf_norm f) (x (φ k))).trans (hxM (φ k))
  have hz_max : ∀ t : ℕ → ℝ, (∀ k, 0 ≤ t k) → HasSum t 1 →
      ∃ f₀ : E, ∀ f : E, (∑' k, t k * z k f) ≤ ∑' k, t k * z k f₀ := fun t ht0 ht1 ↦ by
    have hsum_x : Summable (fun k ↦ t k • x (φ k)) :=
      Summable.of_norm_bounded (ht1.summable.mul_right M') fun k ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht0 k)]
        exact mul_le_mul_of_nonneg_left (hxM (φ k)) (ht0 k)
    let w : X := ∑' k, t k • x (φ k)
    have heval : ∀ f : E, (∑' k, t k * z k f) = f.val w := fun f ↦ HasSum.tsum_eq <| by
      simpa only [map_smul, smul_eq_mul, z, w] using hsum_x.hasSum.mapL f.val
    obtain ⟨f₀, hf₀_mem, hf₀_eq⟩ := exists_mem_extremePoints_closedBall_apply_eq_norm w
    refine ⟨⟨f₀, hf₀_mem⟩, fun f ↦ ?_⟩; rw [heval f, heval ⟨f₀, hf₀_mem⟩, hf₀_eq]
    exact (le_abs_self _).trans (abs_apply_le_of_norm_le_one (hf_norm f) w)
  have hsimons := NormedSpace.sInf_sSup_convexHull_le_sSup_limsup ⟨M', hz_bdd⟩ hz_max
  have hlow : L₀ - ε ≤ sInf { sSup (Set.range y) | y ∈ convexHull ℝ (Set.range z) } := by
    refine le_csInf
      ⟨sSup (Set.range (z 0)), z 0, subset_convexHull ℝ _ (mem_range_self 0), rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; rw [convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s, c, hc0, hc1, rfl⟩ := hy
    rw [Finset.affineCombination_eq_linear_combination s z c hc1]
    let v : X := ∑ k ∈ s, c k • x (φ k)
    have hyv : ∀ f : E, (∑ k ∈ s, c k • z k) f = f.val v := fun f ↦ by
      simp [v, z, map_sum, map_smul, smul_eq_mul]
    have hgv : L₀ - ε ≤ g v := by
      have hsum : ∑ k ∈ s, c k * (L₀ - ε) ≤ ∑ k ∈ s, c k * g (x (φ k)) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hφ k).le (hc0 k hk)
      rw [← Finset.sum_mul, hc1, one_mul] at hsum
      simpa [v, map_sum, map_smul, smul_eq_mul] using hsum
    have hv_norm : g v ≤ ‖v‖ := (le_abs_self _).trans (abs_apply_le_of_norm_le_one hg1 v)
    obtain ⟨f₀, hf₀_mem, hf₀_eq⟩ := exists_mem_extremePoints_closedBall_apply_eq_norm v
    have hvM : ‖v‖ ≤ M' := by
      calc ‖v‖ ≤ ∑ k ∈ s, ‖c k • x (φ k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ s, c k * M' := Finset.sum_le_sum fun k hk ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc0 k hk)]
            exact mul_le_mul_of_nonneg_left (hxM (φ k)) (hc0 k hk)
        _ = M' := by rw [← Finset.sum_mul, hc1, one_mul]
    have hy_bdd : BddAbove (Set.range (∑ k ∈ s, c k • z k)) := ⟨M', by
      rintro _ ⟨f, rfl⟩; rw [hyv f]
      exact (le_abs_self _).trans ((abs_apply_le_of_norm_le_one (hf_norm f) v).trans hvM)⟩
    have hmax_le : ‖v‖ ≤ sSup (Set.range (∑ k ∈ s, c k • z k)) := by
      rw [← hf₀_eq, ← hyv ⟨f₀, hf₀_mem⟩]; exact le_csSup hy_bdd ⟨⟨f₀, hf₀_mem⟩, rfl⟩
    exact (hgv.trans hv_norm).trans hmax_le
  have hhigh : sSup (Set.range fun f : E ↦ Filter.limsup (fun k ↦ z k f) Filter.atTop) ≤
      sSup S_ext := by
    refine csSup_le (range_nonempty _) ?_; rintro _ ⟨f, rfl⟩
    have hfbdd : ∀ n, |f.val (x n)| ≤ M' := fun n ↦
      (abs_apply_le_of_norm_le_one (hf_norm f) (x n)).trans (hxM n)
    exact (limsup_comp_le_of_strictMono hfbdd hφ_mono).trans
        (le_csSup hS_ext_bdd ⟨f.val, f.property, rfl⟩)
  linarith [hlow.trans (hsimons.trans hhigh)]

/-- **Rainwater–Simons extreme-point limsup identity**: in any real Banach space `X`, for every
bounded sequence `x : ℕ → X`, the supremum of `Filter.limsup (fun n ↦ f (x n)) Filter.atTop` over
extreme points `f` of `Metric.closedBall (0 : StrongDual ℝ X) 1` equals the supremum over the
entire closed unit ball. -/
theorem sSup_limsup_extremePoints_eq {x : ℕ → X} (hx : Bornology.IsBounded (Set.range x)) :
    sSup { l : ℝ | ∃ f ∈ extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1),
      l = Filter.limsup (fun n ↦ f (x n)) Filter.atTop } =
    sSup { l : ℝ | ∃ g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
      l = Filter.limsup (fun n ↦ g (x n)) Filter.atTop } := by
  obtain ⟨f₀, hf₀⟩ := extremePoints_closedBall_nonempty (X := X)
  refine le_antisymm ?_ ?_
  · refine csSup_le_csSup (bddAbove_limsup_closedBall hx) ⟨_, f₀, hf₀, rfl⟩ fun l hl ↦ ?_
    rcases hl with ⟨f, hf, rfl⟩; exact ⟨f, extremePoints_subset hf, rfl⟩
  · refine csSup_le ⟨_, 0, mem_closedBall_self zero_le_one, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩; exact limsup_le_sSup_limsup_extremePoints hx hg

/-- **Rainwater's theorem (dual evaluation form)**: a bounded sequence `x : ℕ → X` in a real Banach
space satisfies `g (x n) → g x₀` for every `g : StrongDual ℝ X` if and only if `f (x n) → f x₀` for
every extreme point `f` of `Metric.closedBall (0 : StrongDual ℝ X) 1`. -/
theorem forall_tendsto_iff_forall_extremePoints_tendsto {x : ℕ → X}
    (hx : Bornology.IsBounded (Set.range x)) (x₀ : X) :
    (∀ g : StrongDual ℝ X, Tendsto (fun n ↦ g (x n)) atTop (𝓝 (g x₀))) ↔
      ∀ f ∈ extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1),
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀)) := by
  refine ⟨fun h f _ ↦ h f, fun hext ↦ ?_⟩
  let y : ℕ → X := fun n ↦ x n - x₀
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  have hy_bdd : Bornology.IsBounded (Set.range y) := isBounded_iff_forall_norm_le.mpr ⟨M + ‖x₀‖, by
    rintro _ ⟨n, rfl⟩
    exact (norm_sub_le (x n) x₀).trans (add_le_add (hM (x n) (mem_range_self n)) le_rfl)⟩
  let M' : ℝ := max (M + ‖x₀‖) 0
  have hyM : ∀ n, ‖y n‖ ≤ M' := fun n ↦
    ((norm_sub_le (x n) x₀).trans (add_le_add (hM (x n) (mem_range_self n)) le_rfl)).trans
      (le_max_left _ 0)
  have hsup_le : sSup { l : ℝ | ∃ f ∈ extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1),
      l = Filter.limsup (fun n ↦ f (y n)) atTop } ≤ 0 := by
    obtain ⟨f₀, hf₀⟩ := extremePoints_closedBall_nonempty (X := X)
    refine csSup_le ⟨_, f₀, hf₀, rfl⟩ ?_; rintro _ ⟨f, hf, rfl⟩
    have ht0 : Tendsto (fun n ↦ f (y n)) atTop (𝓝 0) := by
      simpa [y, map_sub, sub_self] using (hext f hf).sub_const (f x₀)
    exact ht0.limsup_eq.le
  have hball_zero : ∀ g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
      Tendsto (fun n ↦ g (y n)) atTop (𝓝 0) := fun g hg ↦ by
    have hg1 : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
    have hng : -g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
      simpa [mem_closedBall_zero_iff] using hg1
    have hgy_abs : ∀ n, |g (y n)| ≤ M' := fun n ↦
      (abs_apply_le_of_norm_le_one hg1 (y n)).trans (hyM n)
    have hngy_abs : ∀ n, |(-g) (y n)| ≤ M' := fun n ↦ by simpa [neg_apply] using hgy_abs n
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hev1 := Filter.eventually_lt_of_limsup_lt
      (lt_of_le_of_lt ((limsup_le_sSup_limsup_extremePoints hy_bdd hg).trans hsup_le) hε)
      (isBoundedUnder_atTop_of_abs_le hgy_abs)
    have hev2 := Filter.eventually_lt_of_limsup_lt
      (lt_of_le_of_lt ((limsup_le_sSup_limsup_extremePoints hy_bdd hng).trans hsup_le) hε)
      (isBoundedUnder_atTop_of_abs_le hngy_abs)
    filter_upwards [hev1, hev2] with n hn1 hn2
    rw [Real.dist_eq, sub_zero, abs_lt]; simp only [neg_apply] at hn2; exact ⟨by linarith, hn1⟩
  intro g; by_cases hg0 : ‖g‖ = 0
  · rw [norm_eq_zero.mp hg0]; simp
  · have hg_pos : 0 < ‖g‖ := (norm_nonneg g).lt_of_ne' hg0
    have hunit : ‖g‖⁻¹ • g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos),
        inv_mul_cancel₀ hg_pos.ne']
    have hgy : Tendsto (fun n ↦ g (y n)) atTop (𝓝 0) := by
      simpa [smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hg_pos.ne'] using
        (hball_zero _ hunit).const_mul ‖g‖
    simpa [y, map_sub] using hgy.add_const (g x₀)

end Banach

end StrongDual

namespace NormedSpace

/-- **Rainwater's theorem (1963)**: in a real Banach space `X`, a bounded sequence `x : ℕ → X`
converges weakly to `x₀ : X` if and only if `f (x n) → f x₀` for every extreme point `f` of
`Metric.closedBall (0 : StrongDual ℝ X) 1`. -/
theorem tendsto_toWeakSpace_iff_forall_extremePoints_tendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {x : ℕ → X} (hx : Bornology.IsBounded (Set.range x))
    (x₀ : X) :
    Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) ↔
      ∀ f ∈ extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ X) 1),
        Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.trans
    (StrongDual.forall_tendsto_iff_forall_extremePoints_tendsto hx x₀)

end NormedSpace

end RainwaterSimons

/-! ### 5. Concrete positive and sharpness witnesses (`ℝ`, `ℕ`, and `C₀(ℕ, ℝ)`) -/

section ConcreteWitnesses

namespace StrongDual

/-- Concrete evaluation of `StrongDual.sSup_limsup_extremePoints_eq` on `ℝ` for the bounded
alternating sequence `x n = (-1 : ℝ) ^ n`: the supremum over extreme points of the dual unit ball
equals `1`, whereas `0 ∈ convexHull ℝ (Set.range fun n : ℕ ↦ (-1 : ℝ) ^ n)`. -/
theorem sSup_limsup_extremePoints_alternating_real :
    sSup { l : ℝ | ∃ f ∈ extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ ℝ) 1),
      l = Filter.limsup (fun n : ℕ ↦ f ((-1 : ℝ) ^ n)) Filter.atTop } = 1 := by
  have hx_bdd : Bornology.IsBounded (Set.range fun n : ℕ ↦ (-1 : ℝ) ^ n) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩
  rw [sSup_limsup_extremePoints_eq hx_bdd]
  refine le_antisymm (csSup_le ⟨_, 0, mem_closedBall_self zero_le_one, rfl⟩ ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact limsup_le_of_abs_le fun n ↦
      (abs_apply_le_of_norm_le_one (mem_closedBall_zero_iff.mp hg) _).trans (by simp)
  · have hid_mem : ContinuousLinearMap.id ℝ ℝ ∈ Metric.closedBall (0 : StrongDual ℝ ℝ) 1 := by
      simp [ContinuousLinearMap.norm_id]
    have hfreq : ∃ᶠ n : ℕ in atTop, 1 ≤ (ContinuousLinearMap.id ℝ ℝ) ((-1 : ℝ) ^ n) :=
      Filter.frequently_atTop.mpr fun N ↦ ⟨2 * N, by omega, by simp [pow_mul]⟩
    exact (Filter.le_limsup_of_frequently_le hfreq
      (isBoundedUnder_atTop_of_abs_le (M := 1) fun n ↦ by simp)).trans
      (le_csSup (bddAbove_limsup_closedBall hx_bdd) ⟨ContinuousLinearMap.id ℝ ℝ, hid_mem, rfl⟩)

end StrongDual

namespace ZeroAtInftyContinuousMap

private lemma norm_evalCLM_c0_le_one (n : ℕ) : ‖(evalCLM ℝ n : StrongDual ℝ C₀(ℕ, ℝ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [one_mul] using norm_coe_le_norm x n

private lemma exists_lt_abs_evalCLM_c0 (x : C₀(ℕ, ℝ)) {r : ℝ} (hr : r < ‖x‖) :
    ∃ n : ℕ, r < |(evalCLM ℝ n : StrongDual ℝ C₀(ℕ, ℝ)) x| :=
  let ⟨n, hn⟩ := exists_norm_coe_eq_norm x
  ⟨n, (by rw [evalCLM_apply, ← Real.norm_eq_abs, hn] :
    |(evalCLM ℝ n : StrongDual ℝ C₀(ℕ, ℝ)) x| = ‖x‖) ▸ hr⟩

/-- On `C₀(ℕ, ℝ)`, the signed coordinate evaluations `{± evalCLM ℝ n | n : ℕ}` form a symmetric
norming subset whose weak*-closed convex hull in `WeakDual ℝ C₀(ℕ, ℝ)` is the closed unit ball. -/
theorem closure_convexHull_signedEval_toWeakDual :
    closure (convexHull ℝ (StrongDual.toWeakDual ''
      {f : StrongDual ℝ C₀(ℕ, ℝ) | ∃ n : ℕ, f = evalCLM ℝ n ∨ f = -evalCLM ℝ n})) =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
  refine StrongDual.closure_convexHull_toWeakDual_eq_closedBall ?_ ?_ fun x _ hr ↦
    let ⟨n, hn⟩ := exists_lt_abs_evalCLM_c0 x hr; ⟨evalCLM ℝ n, ⟨n, Or.inl rfl⟩, hn⟩
  · rintro f ⟨n, rfl | rfl⟩; exacts [⟨n, Or.inr rfl⟩, ⟨n, Or.inl (neg_neg _)⟩]
  · rintro f ⟨n, rfl | rfl⟩
    exacts [norm_evalCLM_c0_le_one n, (norm_neg _).trans_le (norm_evalCLM_c0_le_one n)]

/-- Every extreme point of the closed unit ball of `StrongDual ℝ C₀(ℕ, ℝ)` is a signed coordinate
evaluation `± evalCLM ℝ n` (proved via Milman's theorem and weak* nullity of `evalCLM ℝ n`). -/
theorem extremePoints_closedBall_strongDual_subset_signedEval :
    extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C₀(ℕ, ℝ)) 1) ⊆
      {f : StrongDual ℝ C₀(ℕ, ℝ) | ∃ n : ℕ, f = evalCLM ℝ n ∨ f = -evalCLM ℝ n} := by
  let W₀ : Set (StrongDual ℝ C₀(ℕ, ℝ)) :=
    {f : StrongDual ℝ C₀(ℕ, ℝ) | f = 0 ∨ ∃ n : ℕ, f = evalCLM ℝ n ∨ f = -evalCLM ℝ n}
  have hev_zero : Tendsto
      (fun n : ℕ ↦ StrongDual.toWeakDual (evalCLM ℝ n : StrongDual ℝ C₀(ℕ, ℝ))) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using tendsto_toWeakDual_evalCLM_cofinite ℝ (I := ℕ)
  have hW₀_eq : StrongDual.toWeakDual '' W₀ =
      insert 0 (Set.range fun n : ℕ ↦
        StrongDual.toWeakDual (evalCLM ℝ n : StrongDual ℝ C₀(ℕ, ℝ))) ∪
      insert 0 (Set.range fun n : ℕ ↦
        StrongDual.toWeakDual (-evalCLM ℝ n : StrongDual ℝ C₀(ℕ, ℝ))) := by
    ext φ; constructor
    · rintro ⟨f, rfl | ⟨n, rfl | rfl⟩, rfl⟩
      exacts [Or.inl (Or.inl (map_zero _)), Or.inl (Or.inr ⟨n, rfl⟩), Or.inr (Or.inr ⟨n, rfl⟩)]
    · rintro ((rfl | ⟨n, rfl⟩) | (rfl | ⟨n, rfl⟩))
      exacts [⟨0, Or.inl rfl, map_zero _⟩, ⟨evalCLM ℝ n, Or.inr ⟨n, Or.inl rfl⟩, rfl⟩,
        ⟨0, Or.inl rfl, map_zero _⟩, ⟨-evalCLM ℝ n, Or.inr ⟨n, Or.inr rfl⟩, rfl⟩]
  have hW₀_comp : IsCompact (StrongDual.toWeakDual '' W₀) := hW₀_eq ▸
    hev_zero.isCompact_insert_range.union (by simpa using hev_zero.neg.isCompact_insert_range)
  have hsub_W₀ : extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C₀(ℕ, ℝ)) 1) ⊆ W₀ := by
    refine StrongDual.extremePoints_closedBall_subset_of_isClosed_toWeakDual ?_ ?_ ?_
      hW₀_comp.isClosed
    · rintro f (rfl | ⟨n, rfl | rfl⟩)
      exacts [Or.inl neg_zero, Or.inr ⟨n, Or.inr rfl⟩, Or.inr ⟨n, Or.inl (neg_neg _)⟩]
    · rintro f (rfl | ⟨n, rfl | rfl⟩)
      exacts [by simp, norm_evalCLM_c0_le_one n, (norm_neg _).trans_le (norm_evalCLM_c0_le_one n)]
    · exact fun x _ hr ↦ let ⟨n, hn⟩ := exists_lt_abs_evalCLM_c0 x hr
        ⟨evalCLM ℝ n, Or.inr ⟨n, Or.inl rfl⟩, hn⟩
  intro f hf; rcases hsub_W₀ hf with rfl | hsigned
  · exfalso
    have hev_mem : (evalCLM ℝ 0 : StrongDual ℝ C₀(ℕ, ℝ)) ∈ Metric.closedBall 0 1 :=
      mem_closedBall_zero_iff.mpr (norm_evalCLM_c0_le_one 0)
    have hneg_mem : (-evalCLM ℝ 0 : StrongDual ℝ C₀(ℕ, ℝ)) ∈ Metric.closedBall 0 1 := by
      simp
    have hopen : (0 : StrongDual ℝ C₀(ℕ, ℝ)) ∈ openSegment ℝ (evalCLM ℝ 0) (-evalCLM ℝ 0) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext x; simp⟩
    have heq := (mem_extremePoints_iff_left.mp hf).2 _ hev_mem _ hneg_mem hopen
    have h1 := congrArg (fun g : StrongDual ℝ C₀(ℕ, ℝ) ↦ g (single 0 1)) heq; simp at h1
  · exact hsigned

/-- **Coordinatewise weak convergence in `C₀(ℕ, ℝ)` (via Rainwater's theorem)**: a bounded sequence
`u : ℕ → C₀(ℕ, ℝ)` converges weakly to `u₀ : C₀(ℕ, ℝ)` if and only if `u k m → u₀ m` as `k → ∞` for
every coordinate `m : ℕ`. -/
theorem tendsto_toWeakSpace_iff_forall_apply_tendsto {u : ℕ → C₀(ℕ, ℝ)}
    (hu : Bornology.IsBounded (Set.range u)) (u₀ : C₀(ℕ, ℝ)) :
    Tendsto (fun k ↦ toWeakSpace ℝ C₀(ℕ, ℝ) (u k)) atTop (𝓝 (toWeakSpace ℝ C₀(ℕ, ℝ) u₀)) ↔
      ∀ m : ℕ, Tendsto (fun k ↦ u k m) atTop (𝓝 (u₀ m)) := by
  rw [NormedSpace.tendsto_toWeakSpace_iff_forall_extremePoints_tendsto hu u₀]
  refine ⟨fun h m ↦ ?_, fun h f hf ↦ ?_⟩
  · have hw := (NormedSpace.tendsto_toWeakSpace_iff_forall_extremePoints_tendsto hu u₀).mpr h
    simpa only [evalCLM_apply] using
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw (evalCLM ℝ m)
  · rcases extremePoints_closedBall_strongDual_subset_signedEval hf with ⟨m, rfl | rfl⟩
    · simpa only [evalCLM_apply] using h m
    · simpa only [_root_.neg_apply, evalCLM_apply] using (h m).neg

end ZeroAtInftyContinuousMap

namespace NormedSpace

/-- **Sharpness of `IsCompact S` in Milman's theorem**: on `ℝ`, the non-compact open interval
`S = Ioo 0 1` has compact closed convex hull `closure (convexHull ℝ S) = Icc 0 1`, yet `0` is an
extreme point of `closure (convexHull ℝ S)` outside `S`. -/
theorem exists_not_extremePoints_closure_convexHull_subset_of_not_isCompact :
    ∃ S : Set ℝ, IsCompact (closure (convexHull ℝ S)) ∧ ¬ IsCompact S ∧
      ¬ (extremePoints ℝ (closure (convexHull ℝ S)) ⊆ S) := by
  have hcl : closure (convexHull ℝ (Ioo (0 : ℝ) 1)) = Icc 0 1 := by
    rw [(convex_Ioo (0 : ℝ) 1).convexHull_eq, closure_Ioo zero_ne_one]
  refine ⟨Ioo (0 : ℝ) 1, hcl ▸ isCompact_Icc, fun hcomp ↦ ?_, fun hsub ↦ ?_⟩
  · have hcl_eq := hcomp.isClosed.closure_eq
    rw [closure_Ioo zero_ne_one] at hcl_eq
    exact lt_irrefl 0 (hcl_eq ▸ left_mem_Icc.mpr zero_le_one).1
  · have h0_ext : (0 : ℝ) ∈ extremePoints ℝ (Icc (0 : ℝ) 1) :=
      mem_extremePoints_iff_left.mpr ⟨left_mem_Icc.mpr zero_le_one,
        fun x ⟨hx0, _⟩ y ⟨hy0, _⟩ ⟨a, b, ha, hb, _, hmix⟩ ↦ by
          simp only [smul_eq_mul] at hmix; nlinarith⟩
    exact lt_irrefl 0 (hsub (hcl.symm ▸ h0_ext)).1

/-- **Sharpness of boundary supremum attainment in Simons's inequality**: on `Z = ℕ`, there exists
a sequence `z : ℕ → ℕ → ℝ` uniformly bounded by `1` (whose `ℓ¹`-convex combinations fail to attain
their supremum on `ℕ`) such that
`sSup (Set.range fun ζ : ℕ ↦ Filter.limsup (fun n ↦ z n ζ) Filter.atTop) <
  sInf { sSup (Set.range y) | y ∈ convexHull ℝ (Set.range z) }`. -/
theorem exists_sInf_sSup_convexHull_gt_sSup_limsup :
    ∃ z : ℕ → ℕ → ℝ, (∀ n ζ : ℕ, |z n ζ| ≤ 1) ∧
      sSup (Set.range fun ζ : ℕ ↦ Filter.limsup (fun n ↦ z n ζ) Filter.atTop) <
        sInf { sSup (Set.range y) | y ∈ convexHull ℝ (Set.range z) } := by
  let z : ℕ → ℕ → ℝ := fun n ζ ↦ if n ≤ ζ then 1 else 0
  have hz_abs : ∀ n ζ : ℕ, |z n ζ| ≤ 1 := fun n ζ ↦ by dsimp [z]; split_ifs <;> norm_num
  refine ⟨z, hz_abs, ?_⟩
  have hrhs : sSup (Set.range fun ζ : ℕ ↦ Filter.limsup (fun n ↦ z n ζ) Filter.atTop) = 0 := by
    have hlim : ∀ ζ : ℕ, Filter.limsup (fun n ↦ z n ζ) Filter.atTop = 0 := fun ζ ↦ by
      have hev : ∀ᶠ n : ℕ in atTop, z n ζ = 0 := by
        filter_upwards [eventually_gt_atTop ζ] with n hn; simp [z, Nat.not_le.mpr hn]
      rw [Filter.limsup_congr hev, Filter.limsup_const]
    simp [hlim]
  have hlhs : 1 ≤ sInf { sSup (Set.range y) | y ∈ convexHull ℝ (Set.range z) } := by
    refine le_csInf
      ⟨sSup (Set.range (z 0)), z 0, subset_convexHull ℝ _ (mem_range_self 0), rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy_bdd : BddAbove (Set.range y) := ⟨1, by
      rintro _ ⟨ζ, rfl⟩; exact (abs_le.mp (abs_le_of_mem_convexHull_range hz_abs hy ζ)).2⟩
    rw [convexHull_range_eq_exists_affineCombination] at hy; obtain ⟨s, w, _, hw1, hcomb⟩ := hy
    rw [Finset.affineCombination_eq_linear_combination s z w hw1] at hcomb; let N : ℕ := s.sup id
    have hval : y N = 1 := by
      rw [← hcomb]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ n ∈ s, w n * z n N = ∑ n ∈ s, w n * 1 := Finset.sum_congr rfl fun n hn ↦ by
            have hnN : n ≤ N := Finset.le_sup (f := id) hn; simp [z, hnN]
        _ = 1 := by simp [hw1]
    exact hval ▸ le_csSup hy_bdd (mem_range_self N)
  rw [hrhs]; linarith

end NormedSpace

end ConcreteWitnesses
