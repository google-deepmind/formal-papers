/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import PaperLib.Analysis.Convex.LocallyUniformCompactness
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Locally Uniform Convergence of Convex Functions on Finite-Dimensional Spaces

Multidimensional Rockafellar convergence theorems (Rockafellar, *Convex Analysis*, Theorem 10.8)
and sharpness witnesses for pointwise convergent families of finite-valued convex functions on
open subsets of finite-dimensional real normed vector spaces:

1. **Simplicial cross-polytope local boundedness**: Given an open subset `s` of a finite-dimensional
   real normed space `E`, `x₀ ∈ s`, and a family `f : ι → E → ℝ` along a proper filter `l` that
   is eventually convex on `s` and converges pointwise on `s` to `g`, there exist `R > 0` and
   `C ≥ 0` with `Metric.ball x₀ (2 * R) ⊆ s` such that `|g z| ≤ C` and eventually `|f i z| ≤ C`
   for all `z ∈ Metric.ball x₀ (2 * R)` (`ConvexOn.eventually_abs_le_of_tendsto`).
2. **Uniform local Lipschitz equicontinuity**: Translating to `0` and applying
   `ConvexOn.lipschitzOnWith_ball_of_abs_le` yields a uniform Lipschitz constant on
   `Metric.ball x₀ R` for `g` and eventually `f i`
   (`ConvexOn.eventually_lipschitzOnWith_of_tendsto`).
3. **Locally uniform and compact-uniform convergence (Rockafellar Theorem 10.8)**: Pointwise
   convergence of eventually convex functions on an open set `s ⊆ E` upgrades automatically to
   uniform convergence on a compact neighborhood of every point of `s`
   (`ConvexOn.exists_nhds_tendstoUniformlyOn_of_tendsto`), locally uniform convergence on `s`
   (`ConvexOn.tendstoLocallyUniformlyOn_of_tendsto`), uniform convergence on every compact
   `K ⊆ s` (`ConvexOn.tendstoUniformlyOn_of_tendsto`), and global locally uniform convergence when
   `s = univ` (`ConvexOn.tendstoLocallyUniformly_of_tendsto_univ`).
4. **Non-vacuity witness and sharpness counterexamples**: On any nontrivial finite-dimensional `E`,
   `x ↦ (1 + (n + 1)⁻¹) * ‖x‖ ^ 2` converges locally uniformly to `‖·‖ ^ 2`
   (`ConvexOn.tendstoLocallyUniformly_one_add_inv_mul_norm_sq`); on the infinite-dimensional
   Hilbert space `ℓ²`, the convex coordinate projections `x ↦ |x n|` converge pointwise to `0` yet
   fail uniform convergence on every open ball (`ConvexOn.not_exists_ball_tendstoUniformlyOn_lp`);
   and on the non-open closed interval `Set.Icc (0 : ℝ) 1`, `x ↦ x ^ (n + 1)` converges pointwise
   yet fails locally uniform convergence (`ConvexOn.not_tendstoLocallyUniformlyOn_Icc_pow`).

## Main declarations

* Local bounds: `ConvexOn.eventually_abs_le_of_tendsto`,
  `ConvexOn.eventually_lipschitzOnWith_of_tendsto`
* Rockafellar Theorem 10.8: `ConvexOn.exists_nhds_tendstoUniformlyOn_of_tendsto`,
  `ConvexOn.tendstoLocallyUniformlyOn_of_tendsto`, `ConvexOn.tendstoUniformlyOn_of_tendsto`,
  `ConvexOn.tendstoLocallyUniformly_of_tendsto_univ`
* Witnesses and sharpness: `ConvexOn.tendstoLocallyUniformly_one_add_inv_mul_norm_sq`,
  `ConvexOn.not_exists_ball_tendstoUniformlyOn_lp`,
  `ConvexOn.not_tendstoLocallyUniformlyOn_Icc_pow`

## References

* John M. Ball, Christopher L. Horner, *Extension of convex functions from a hyperplane to a
  half-space*, arXiv:2311.02671 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology NNReal

namespace ConvexOn

/-! ### 1. Cross-polytope local boundedness and uniform local Lipschitz bounds -/

section LocalBounds

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma abs_le_of_crossPolytope {d : ℕ} {b : Module.Basis (Fin d) ℝ E}
    {s : Set E} {u : E → ℝ} {x₀ : E} {r R C₀ : ℝ}
    (hu : ConvexOn ℝ s u) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hball_sub : ball x₀ (2 * R) ⊆ s)
    (hx₀_s : x₀ ∈ s)
    (hpos_s : ∀ k : Fin d, x₀ + r • b k ∈ s)
    (hneg_s : ∀ k : Fin d, x₀ - r • b k ∈ s)
    (hK : ∀ z ∈ ball x₀ (2 * R), ∑ k : Fin d, |b.repr (z - x₀) k| / r ≤ 1)
    (hu_x₀ : |u x₀| ≤ C₀)
    (hu_pos : ∀ k : Fin d, |u (x₀ + r • b k)| ≤ C₀)
    (hu_neg : ∀ k : Fin d, |u (x₀ - r • b k)| ≤ C₀) :
    ∀ z ∈ ball x₀ (2 * R), |u z| ≤ 3 * C₀ := by
  let p : Fin d ⊕ Fin d → E := Sum.elim (fun k ↦ x₀ + r • b k) (fun k ↦ x₀ - r • b k)
  have hp_mem : ∀ j : Fin d ⊕ Fin d, p j ∈ s := fun j ↦ Sum.casesOn j hpos_s hneg_s
  have hup : ∀ z ∈ ball x₀ (2 * R), u z ≤ C₀ := fun z hz ↦ by
    let w : Fin d ⊕ Fin d → ℝ :=
      Sum.elim (fun k ↦ max (b.repr (z - x₀) k) 0 / r)
        (fun k ↦ max (-b.repr (z - x₀) k) 0 / r)
    have hw_nn : ∀ j : Fin d ⊕ Fin d, 0 ≤ w j := by
      rintro (k | k) <;> exact div_nonneg (le_max_right _ _) hr.le
    have hsum_w : ∑ j : Fin d ⊕ Fin d, w j = ∑ k : Fin d, |b.repr (z - x₀) k| / r := by
      rw [Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_div, max_zero_add_max_neg_zero_eq_abs_self]
    let v : ℝ := 1 - ∑ j : Fin d ⊕ Fin d, w j
    have hv_nn : 0 ≤ v := sub_nonneg.mpr (hsum_w ▸ hK z hz)
    have hv_sum : v + ∑ j : Fin d ⊕ Fin d, w j = 1 := sub_add_cancel 1 _
    have hpt : v • x₀ + ∑ j : Fin d ⊕ Fin d, w j • p j = z := by
      rw [Fintype.sum_sum_type]
      simp only [w, p, Sum.elim_inl, Sum.elim_inr, smul_add, smul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hsub_sum :
          (∑ k : Fin d, max (b.repr (z - x₀) k) 0 / r) +
              (∑ k : Fin d, max (-b.repr (z - x₀) k) 0 / r) =
            ∑ j : Fin d ⊕ Fin d, w j := by
        rw [Fintype.sum_sum_type]; rfl
      have hx_coeff : v + (∑ k : Fin d, max (b.repr (z - x₀) k) 0 / r) +
          (∑ k : Fin d, max (-b.repr (z - x₀) k) 0 / r) = 1 := by
        linarith
      have hcoord_sum :
          ∑ k : Fin d, ((max (b.repr (z - x₀) k) 0 / r) • (r • b k) -
              (max (-b.repr (z - x₀) k) 0 / r) • (r • b k)) = z - x₀ := by
        calc ∑ k : Fin d, ((max (b.repr (z - x₀) k) 0 / r) • (r • b k) -
                (max (-b.repr (z - x₀) k) 0 / r) • (r • b k))
            = ∑ k : Fin d, b.repr (z - x₀) k • b k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [smul_smul, smul_smul, div_mul_cancel₀ _ hr.ne',
                div_mul_cancel₀ _ hr.ne', ← sub_smul,
                max_zero_sub_max_neg_zero_eq_self]
          _ = z - x₀ := b.sum_repr (z - x₀)
      calc v • x₀ + ((∑ k : Fin d, max (b.repr (z - x₀) k) 0 / r) • x₀ +
              ∑ k : Fin d, (max (b.repr (z - x₀) k) 0 / r) • (r • b k) +
              ((∑ k : Fin d, max (-b.repr (z - x₀) k) 0 / r) • x₀ -
                ∑ k : Fin d, (max (-b.repr (z - x₀) k) 0 / r) • (r • b k)))
          = (v + (∑ k : Fin d, max (b.repr (z - x₀) k) 0 / r) +
                (∑ k : Fin d, max (-b.repr (z - x₀) k) 0 / r)) • x₀ +
              ∑ k : Fin d, ((max (b.repr (z - x₀) k) 0 / r) • (r • b k) -
                (max (-b.repr (z - x₀) k) 0 / r) • (r • b k)) := by
            simp only [add_smul, Finset.sum_sub_distrib, add_assoc]
            abel
        _ = (1 : ℝ) • x₀ + (z - x₀) := by rw [hx_coeff, hcoord_sum]
        _ = z := by rw [one_smul, add_sub_cancel]
    have hconv := hu.map_add_sum_le (fun j _ ↦ hw_nn j) hv_sum (fun j _ ↦ hp_mem j) hv_nn hx₀_s
    rw [hpt] at hconv
    have hterm : ∀ j : Fin d ⊕ Fin d, w j • u (p j) ≤ w j * C₀ := by
      rintro (k | k)
      · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hu_pos k)) (hw_nn (Sum.inl k))
      · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hu_neg k)) (hw_nn (Sum.inr k))
    have hsum_le : ∑ j : Fin d ⊕ Fin d, w j • u (p j) ≤ (∑ j : Fin d ⊕ Fin d, w j) * C₀ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ hterm j
    have hv_le : v • u x₀ ≤ v * C₀ :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu_x₀) hv_nn
    calc u z ≤ v • u x₀ + ∑ j : Fin d ⊕ Fin d, w j • u (p j) := hconv
      _ ≤ v * C₀ + (∑ j : Fin d ⊕ Fin d, w j) * C₀ := add_le_add hv_le hsum_le
      _ = (v + ∑ j : Fin d ⊕ Fin d, w j) * C₀ := by ring
      _ = C₀ := by rw [hv_sum, one_mul]
  intro z hz
  have hrefl : (2 : ℝ) • x₀ - z ∈ ball x₀ (2 * R) := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hrew : (2 : ℝ) • x₀ - z - x₀ = -(z - x₀) := by module
    rwa [hrew, norm_neg]
  have hmid := hu.2 (hball_sub hz) (hball_sub hrefl)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • ((2 : ℝ) • x₀ - z) = x₀ := by module
  rw [hpt] at hmid
  simp only [smul_eq_mul] at hmid
  have hlow : -(3 * C₀) ≤ u z := by
    linarith [hup z hz, hup _ hrefl, neg_le_abs (u x₀)]
  exact abs_le.2 ⟨hlow, (hup z hz).trans (by linarith)⟩

/-- **Simplicial cross-polytope local boundedness.** If `s ⊆ E` is open on a finite-dimensional
real normed space `E`, `x₀ ∈ s`, and `f : ι → E → ℝ` is eventually convex on `s` along a proper
filter `l` and converges pointwise on `s` to `g`, then there exist `R > 0` and `C ≥ 0` with
`Metric.ball x₀ (2 * R) ⊆ s` such that `|g z| ≤ C` on `Metric.ball x₀ (2 * R)` and eventually
`|f i z| ≤ C` on `Metric.ball x₀ (2 * R)`. -/
theorem eventually_abs_le_of_tendsto {l : Filter ι} [l.NeBot] {s : Set E}
    {f : ι → E → ℝ} {g : E → ℝ} (hs : IsOpen s) {x₀ : E} (hx₀ : x₀ ∈ s)
    (hf : ∀ᶠ i in l, ConvexOn ℝ s (f i))
    (hfg : ∀ x ∈ s, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    ∃ R > 0, ∃ C ≥ 0, ball x₀ (2 * R) ⊆ s ∧
      (∀ᶠ i in l, ∀ z ∈ ball x₀ (2 * R), |f i z| ≤ C) ∧
      (∀ z ∈ ball x₀ (2 * R), |g z| ≤ C) := by
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hs x₀ hx₀
  let b := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  let c : Fin d → E →L[ℝ] ℝ := fun k ↦
    ⟨b.coord k, (b.coord k).continuous_of_finiteDimensional⟩
  let S : ℝ := ∑ k : Fin d, ‖b k‖ + 1
  have hS : 1 ≤ S := le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
  have hS_pos : 0 < S := zero_lt_one.trans_le hS
  let r : ℝ := δ / (2 * S)
  have hr : 0 < r := div_pos hδ (by positivity)
  let K : ℝ := ∑ k : Fin d, ‖c k‖ + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  let R : ℝ := min (r / (2 * K)) (δ / 4)
  have hR : 0 < R := lt_min (div_pos hr (by positivity)) (by positivity)
  have hball_sub : ball x₀ (2 * R) ⊆ s :=
    (ball_subset_ball (by linarith [min_le_right (r / (2 * K)) (δ / 4)])).trans hδ_sub
  have hpos_s : ∀ k : Fin d, x₀ + r • b k ∈ s := fun k ↦ hδ_sub <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have hbk : ‖b k‖ ≤ S := (Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j))
      (Finset.mem_univ k)).trans (by linarith [le_refl S])
    calc r * ‖b k‖ ≤ r * S := mul_le_mul_of_nonneg_left hbk hr.le
      _ = δ / 2 := by simp only [r]; field_simp [hS_pos.ne']
      _ < δ := half_lt_self hδ
  have hneg_s : ∀ k : Fin d, x₀ - r • b k ∈ s := fun k ↦ hδ_sub <| by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr.le]
    have hbk : ‖b k‖ ≤ S := (Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j))
      (Finset.mem_univ k)).trans (by linarith [le_refl S])
    calc r * ‖b k‖ ≤ r * S := mul_le_mul_of_nonneg_left hbk hr.le
      _ = δ / 2 := by simp only [r]; field_simp [hS_pos.ne']
      _ < δ := half_lt_self hδ
  have hcoord_sum : ∀ z ∈ ball x₀ (2 * R), ∑ k : Fin d, |b.repr (z - x₀) k| / r ≤ 1 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hw_lt : ‖z - x₀‖ ≤ r / K := by
      have h2R : 2 * R ≤ r / K := by
        calc 2 * R ≤ 2 * (r / (2 * K)) :=
              mul_le_mul_of_nonneg_left (min_le_left (r / (2 * K)) (δ / 4)) (by norm_num)
          _ = r / K := by field_simp [hK_pos.ne']
      exact hz.le.trans h2R
    calc ∑ k : Fin d, |b.repr (z - x₀) k| / r
        = (∑ k : Fin d, |c k (z - x₀)|) / r := by
          rw [Finset.sum_div]; rfl
      _ ≤ (∑ k : Fin d, ‖c k‖ * ‖z - x₀‖) / r := by
          gcongr with k _
          simpa only [Real.norm_eq_abs] using (c k).le_opNorm (z - x₀)
      _ ≤ (K * ‖z - x₀‖) / r := by
          rw [← Finset.sum_mul]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hr.le
          linarith [le_refl K]
      _ ≤ (K * (r / K)) / r := by gcongr
      _ = 1 := by field_simp [hK_pos.ne', hr.ne']
  let C₀ : ℝ := (|g x₀| + 1) +
    ∑ k : Fin d, ((|g (x₀ + r • b k)| + 1) + (|g (x₀ - r • b k)| + 1))
  have hsum_nn : 0 ≤ ∑ k : Fin d, ((|g (x₀ + r • b k)| + 1) + (|g (x₀ - r • b k)| + 1)) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hC₀_x₀ : |g x₀| + 1 ≤ C₀ := by dsimp only [C₀]; linarith
  have hC₀_pos : ∀ k : Fin d, |g (x₀ + r • b k)| + 1 ≤ C₀ := fun k ↦ by
    have hk_le : |g (x₀ + r • b k)| + 1 ≤
        ∑ j : Fin d, ((|g (x₀ + r • b j)| + 1) + (|g (x₀ - r • b j)| + 1)) :=
      (le_add_of_nonneg_right (by positivity)).trans
        (Finset.single_le_sum (f := fun j ↦ (|g (x₀ + r • b j)| + 1) + (|g (x₀ - r • b j)| + 1))
          (fun j _ ↦ by positivity) (Finset.mem_univ k))
    dsimp only [C₀]
    linarith [abs_nonneg (g x₀)]
  have hC₀_neg : ∀ k : Fin d, |g (x₀ - r • b k)| + 1 ≤ C₀ := fun k ↦ by
    have hk_le : |g (x₀ - r • b k)| + 1 ≤
        ∑ j : Fin d, ((|g (x₀ + r • b j)| + 1) + (|g (x₀ - r • b j)| + 1)) :=
      (le_add_of_nonneg_left (by positivity)).trans
        (Finset.single_le_sum (f := fun j ↦ (|g (x₀ + r • b j)| + 1) + (|g (x₀ - r • b j)| + 1))
          (fun j _ ↦ by positivity) (Finset.mem_univ k))
    dsimp only [C₀]
    linarith [abs_nonneg (g x₀)]
  have hC₀_ge : 1 ≤ C₀ := by linarith [abs_nonneg (g x₀)]
  have hg_conv : ConvexOn ℝ s g := TauCeti.convexOn_of_tendsto hf hfg
  have hpt_x₀ : ∀ᶠ i in l, |f i x₀| ≤ |g x₀| + 1 := by
    filter_upwards [Metric.tendsto_nhds.1 (hfg x₀ hx₀) 1 zero_lt_one] with i hi
    rw [Real.dist_eq] at hi
    exact abs_le.2 ⟨by linarith [(abs_le.1 hi.le).1, neg_le_abs (g x₀)],
      by linarith [(abs_le.1 hi.le).2, le_abs_self (g x₀)]⟩
  have hpt_pos : ∀ᶠ i in l, ∀ k : Fin d, |f i (x₀ + r • b k)| ≤ |g (x₀ + r • b k)| + 1 := by
    rw [eventually_all]
    intro k
    filter_upwards [Metric.tendsto_nhds.1 (hfg _ (hpos_s k)) 1 zero_lt_one] with i hi
    rw [Real.dist_eq] at hi
    exact abs_le.2 ⟨by linarith [(abs_le.1 hi.le).1, neg_le_abs (g (x₀ + r • b k))],
      by linarith [(abs_le.1 hi.le).2, le_abs_self (g (x₀ + r • b k))]⟩
  have hpt_neg : ∀ᶠ i in l, ∀ k : Fin d, |f i (x₀ - r • b k)| ≤ |g (x₀ - r • b k)| + 1 := by
    rw [eventually_all]
    intro k
    filter_upwards [Metric.tendsto_nhds.1 (hfg _ (hneg_s k)) 1 zero_lt_one] with i hi
    rw [Real.dist_eq] at hi
    exact abs_le.2 ⟨by linarith [(abs_le.1 hi.le).1, neg_le_abs (g (x₀ - r • b k))],
      by linarith [(abs_le.1 hi.le).2, le_abs_self (g (x₀ - r • b k))]⟩
  refine ⟨R, hR, 3 * C₀, by linarith, hball_sub, ?_, ?_⟩
  · filter_upwards [hf, hpt_x₀, hpt_pos, hpt_neg] with i hi_conv hi_x₀ hi_pos hi_neg
    exact abs_le_of_crossPolytope hi_conv hr (by linarith) hball_sub hx₀ hpos_s hneg_s
      hcoord_sum (hi_x₀.trans hC₀_x₀) (fun k ↦ (hi_pos k).trans (hC₀_pos k))
      (fun k ↦ (hi_neg k).trans (hC₀_neg k))
  · exact abs_le_of_crossPolytope hg_conv hr (by linarith) hball_sub hx₀ hpos_s hneg_s
      hcoord_sum (by linarith) (fun k ↦ by linarith [hC₀_pos k]) (fun k ↦ by linarith [hC₀_neg k])

omit [FiniteDimensional ℝ E] in
private lemma convexOn_translate_ball {s : Set E} {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hu : ConvexOn ℝ s u) (hsub : ball x₀ R ⊆ s) :
    ConvexOn ℝ (ball (0 : E) R) (fun w ↦ u (x₀ + w)) := by
  refine ⟨convex_ball 0 R, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  have hz₁ : x₀ + w₁ ∈ s := hsub (by simpa [mem_ball, dist_eq_norm] using hw₁)
  have hz₂ : x₀ + w₂ ∈ s := hsub (by simpa [mem_ball, dist_eq_norm] using hw₂)
  have hpt : a • (x₀ + w₁) + b • (x₀ + w₂) = x₀ + (a • w₁ + b • w₂) := by
    calc a • (x₀ + w₁) + b • (x₀ + w₂)
        = (a + b) • x₀ + (a • w₁ + b • w₂) := by module
      _ = x₀ + (a • w₁ + b • w₂) := by rw [hab, one_smul]
  simpa only [hpt, smul_eq_mul] using hu.2 hz₁ hz₂ ha hb hab

omit [FiniteDimensional ℝ E] in
private lemma lipschitzOnWith_ball_of_abs_le_center {s : Set E} {u : E → ℝ} {x₀ : E} {R C : ℝ}
    (hu : ConvexOn ℝ s u) (hR : 0 < R) (hsub : ball x₀ (2 * R) ⊆ s)
    (hC : ∀ z ∈ ball x₀ (2 * R), |u z| ≤ C) :
    LipschitzOnWith (Real.toNNReal (2 * C / R)) u (ball x₀ R) := by
  have htr := (convexOn_translate_ball hu hsub).lipschitzOnWith_ball_of_abs_le hR fun w hw ↦
    hC (x₀ + w) (by simpa [mem_ball, dist_eq_norm] using hw)
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hw₁ : z₁ - x₀ ∈ ball (0 : E) R := by simpa [mem_ball, dist_eq_norm] using hz₁
  have hw₂ : z₂ - x₀ ∈ ball (0 : E) R := by simpa [mem_ball, dist_eq_norm] using hz₂
  have hdist := htr.dist_le_mul (z₁ - x₀) hw₁ (z₂ - x₀) hw₂
  simpa only [add_sub_cancel, dist_sub_right] using hdist

/-- **Uniform local Lipschitz equicontinuity under pointwise convergence.** Under the hypotheses of
`ConvexOn.eventually_abs_le_of_tendsto`, there exist `R > 0` and `K : ℝ≥0` such that
`Metric.ball x₀ R ⊆ s`, `g` is `K`-Lipschitz on `Metric.ball x₀ R`, and eventually `f i` is
`K`-Lipschitz on `Metric.ball x₀ R`. -/
theorem eventually_lipschitzOnWith_of_tendsto {l : Filter ι} [l.NeBot] {s : Set E}
    {f : ι → E → ℝ} {g : E → ℝ} (hs : IsOpen s) {x₀ : E} (hx₀ : x₀ ∈ s)
    (hf : ∀ᶠ i in l, ConvexOn ℝ s (f i))
    (hfg : ∀ x ∈ s, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    ∃ R > 0, ∃ K : ℝ≥0, ball x₀ R ⊆ s ∧
      (∀ᶠ i in l, LipschitzOnWith K (f i) (ball x₀ R)) ∧
      LipschitzOnWith K g (ball x₀ R) := by
  obtain ⟨R, hR, C, _, hsub, hfb, hgb⟩ := eventually_abs_le_of_tendsto hs hx₀ hf hfg
  have hg_conv : ConvexOn ℝ s g := TauCeti.convexOn_of_tendsto hf hfg
  refine ⟨R, hR, Real.toNNReal (2 * C / R), (ball_subset_ball (by linarith)).trans hsub, ?_,
    lipschitzOnWith_ball_of_abs_le_center hg_conv hR hsub hgb⟩
  filter_upwards [hf, hfb] with i hi_conv hi_b
  exact lipschitzOnWith_ball_of_abs_le_center hi_conv hR hsub hi_b

end LocalBounds

/-! ### 2. Rockafellar's Convergence Theorem (Theorem 10.8) -/

section RockafellarConvergence

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Multidimensional Rockafellar convergence (local neighborhood uniform form).** On an open set
`s ⊆ E` in a finite-dimensional real normed space `E`, if a filter family `f : ι → E → ℝ` is
eventually convex on `s` and converges pointwise on `s` to `g`, then every `x₀ ∈ s` has a
neighborhood `t ∈ 𝓝[s] x₀` on which `f` converges uniformly to `g`. -/
theorem exists_nhds_tendstoUniformlyOn_of_tendsto {l : Filter ι} {s : Set E}
    {f : ι → E → ℝ} {g : E → ℝ} (hs : IsOpen s)
    (hf : ∀ᶠ i in l, ConvexOn ℝ s (f i))
    (hfg : ∀ x ∈ s, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    ∀ x₀ ∈ s, ∃ t ∈ 𝓝[s] x₀, TendstoUniformlyOn f g l t := by
  intro x₀ hx₀
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨s, self_mem_nhdsWithin, by simp [TendstoUniformlyOn]⟩
  obtain ⟨R, hR, K, hsub, hflip, hglip⟩ :=
    eventually_lipschitzOnWith_of_tendsto hs hx₀ hf hfg
  refine ⟨closedBall x₀ (R / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x₀ (half_pos hR)), ?_⟩
  have hcb_sub : closedBall x₀ (R / 2) ⊆ ball x₀ R := closedBall_subset_ball (half_lt_self hR)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set L : ℝ := (K : ℝ) + 1
  have hL : 0 < L := by positivity
  set η : ℝ := ε / (3 * L)
  have hη : 0 < η := by positivity
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_closedBall x₀ (R / 2)).elim_finite_subcover_image
    (fun c (_ : c ∈ closedBall x₀ (R / 2)) ↦ Metric.isOpen_ball (x := c) (ε := η))
    (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self hη))
  have hpts : ∀ᶠ i in l, ∀ c ∈ t, dist (g c) (f i c) < ε / 3 := by
    have hfin : ∀ᶠ i in l, ∀ c ∈ ht_fin.toFinset, dist (g c) (f i c) < ε / 3 := by
      rw [Finset.eventually_all]
      intro c hc
      have hc_s : c ∈ s := hsub (hcb_sub (ht_sub (ht_fin.mem_toFinset.1 hc)))
      filter_upwards [Metric.tendsto_nhds.1 (hfg c hc_s) (ε / 3) (by positivity)] with i hi
      rwa [dist_comm]
    filter_upwards [hfin] with i hi c hc
    exact hi c (ht_fin.mem_toFinset.2 hc)
  filter_upwards [hflip, hpts] with i hlip hpt x hx
  obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.1 (ht_cov hx)
  have hc_ball : c ∈ ball x₀ R := hcb_sub (ht_sub hct)
  have hx_ball : x ∈ ball x₀ R := hcb_sub hx
  have hdist_xc : dist x c < η := hxc
  have h1 : dist (g x) (g c) ≤ (K : ℝ) * dist x c := hglip.dist_le_mul x hx_ball c hc_ball
  have h2 : dist (f i c) (f i x) ≤ (K : ℝ) * dist x c := by
    simpa only [dist_comm x c] using hlip.dist_le_mul c hc_ball x hx_ball
  have hKη : (K : ℝ) * dist x c < ε / 3 := by
    have hKL : (K : ℝ) * dist x c ≤ L * dist x c :=
      mul_le_mul_of_nonneg_right (by linarith [K.coe_nonneg]) dist_nonneg
    have hLη : L * dist x c < L * η := mul_lt_mul_of_pos_left hdist_xc hL
    have hcalc : L * η = ε / 3 := by simp only [η]; field_simp [hL.ne']
    linarith
  have htri1 := dist_triangle (g x) (g c) (f i c)
  have htri2 := dist_triangle (g x) (f i c) (f i x)
  linarith [hpt c hct]

/-- **Multidimensional Rockafellar convergence (locally uniform form).** On an open set `s ⊆ E` in
a finite-dimensional real normed space `E`, if a filter family `f : ι → E → ℝ` is eventually convex
on `s` and converges pointwise on `s` to `g`, then `f` converges locally uniformly to `g` on `s`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {l : Filter ι} {s : Set E}
    {f : ι → E → ℝ} {g : E → ℝ} (hs : IsOpen s)
    (hf : ∀ᶠ i in l, ConvexOn ℝ s (f i))
    (hfg : ∀ x ∈ s, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    TendstoLocallyUniformlyOn f g l s :=
  tendstoLocallyUniformlyOn_of_forall_exists_nhds
    (exists_nhds_tendstoUniformlyOn_of_tendsto hs hf hfg)

/-- **Multidimensional Rockafellar convergence (compact-subset form).** Under pointwise convergence
of eventually convex functions on an open set `s ⊆ E` in a finite-dimensional real normed space,
convergence is uniform on every compact subset `K ⊆ s`. -/
theorem tendstoUniformlyOn_of_tendsto {l : Filter ι} {s K : Set E}
    {f : ι → E → ℝ} {g : E → ℝ} (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hf : ∀ᶠ i in l, ConvexOn ℝ s (f i))
    (hfg : ∀ x ∈ s, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    TendstoUniformlyOn f g l K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).1
    (tendstoLocallyUniformlyOn_of_tendsto hs hf hfg) K hKs hK

/-- **Multidimensional Rockafellar convergence (global form).** If a filter family `f : ι → E → ℝ`
of eventually globally convex functions on a finite-dimensional real normed space `E` converges
pointwise on `E` to `g`, then `f` converges locally uniformly to `g` on `E`. -/
theorem tendstoLocallyUniformly_of_tendsto_univ {l : Filter ι}
    {f : ι → E → ℝ} {g : E → ℝ}
    (hf : ∀ᶠ i in l, ConvexOn ℝ univ (f i))
    (hfg : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    TendstoLocallyUniformly f g l :=
  tendstoLocallyUniformlyOn_univ.1
    (tendstoLocallyUniformlyOn_of_tendsto isOpen_univ hf fun x _ ↦ hfg x)

end RockafellarConvergence

/-! ### 3. Non-vacuity witness and sharpness counterexamples -/

section Witnesses

private lemma convexOn_univ_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hlin : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  exact hsq.trans hlin

/-- Positive `[Nontrivial]` witness on any finite-dimensional real normed space `E`: the convex
functions `f n x = (1 + (n + 1 : ℝ)⁻¹) * ‖x‖ ^ 2` differ strictly from `‖x‖ ^ 2` at some point
and converge locally uniformly on `E` to `‖x‖ ^ 2`. -/
theorem tendstoLocallyUniformly_one_add_inv_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] :
    (∀ n : ℕ, ConvexOn ℝ univ (fun x : E ↦ (1 + ((n : ℝ) + 1)⁻¹) * ‖x‖ ^ 2)) ∧
    (∃ x₀ : E, ∀ n : ℕ, (1 + ((n : ℝ) + 1)⁻¹) * ‖x₀‖ ^ 2 ≠ ‖x₀‖ ^ 2) ∧
    TendstoLocallyUniformly (fun (n : ℕ) (x : E) ↦ (1 + ((n : ℝ) + 1)⁻¹) * ‖x‖ ^ 2)
      (fun x : E ↦ ‖x‖ ^ 2) atTop := by
  have hconv : ∀ n : ℕ, ConvexOn ℝ univ (fun x : E ↦ (1 + ((n : ℝ) + 1)⁻¹) * ‖x‖ ^ 2) :=
    fun n ↦ convexOn_univ_norm_sq.smul (by positivity)
  have hne : ∃ x₀ : E, ∀ n : ℕ, (1 + ((n : ℝ) + 1)⁻¹) * ‖x₀‖ ^ 2 ≠ ‖x₀‖ ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    refine ⟨x₀, fun n h ↦ ?_⟩
    have hx₀_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx₀)
    have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    nlinarith
  refine ⟨hconv, hne,
    tendstoLocallyUniformly_of_tendsto_univ (Eventually.of_forall hconv) fun x ↦ ?_⟩
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul_const (‖x‖ ^ 2)

/-- **Infinite-dimensional sharpness.** On the Hilbert sequence space `ℓ² = lp (fun _ : ℕ ↦ ℝ) 2`,
the convex functions `f n x = |x n|` converge pointwise everywhere to `0`, yet fail uniform
convergence on every nonempty open ball `Metric.ball x₀ r` (`0 < r`). -/
theorem not_exists_ball_tendstoUniformlyOn_lp :
    let f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun n x ↦ |x n|
    (∀ n : ℕ, ConvexOn ℝ univ (f n)) ∧
    (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
    ¬ ∃ (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (r : ℝ), 0 < r ∧
      TendstoUniformlyOn f 0 atTop (ball x₀ r) := by
  intro f
  have hconv : ∀ n : ℕ, ConvexOn ℝ univ (f n) := fun n ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [f, smul_eq_mul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply]
      calc |a * x n + b * y n| ≤ |a * x n| + |b * y n| := abs_add_le _ _
        _ = a * |x n| + b * |y n| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
  have hpt : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := fun x ↦ by
    have hsum : Summable (fun n ↦ ‖x n‖ ^ (2 : ENNReal).toReal) :=
      (lp.memℓp x).summable (by norm_num)
    have hlim2 : Tendsto (fun n ↦ |x n| ^ 2) atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two] using
        hsum.tendsto_atTop_zero
    have hsqrt : Tendsto (fun n ↦ √(|x n| ^ 2)) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim2
    simpa only [f, Real.sqrt_sq_eq_abs, abs_abs, Real.sqrt_zero] using hsqrt
  refine ⟨hconv, hpt, ?_⟩
  rintro ⟨x₀, r, hr, hunif⟩
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hunif (r / 4) (by positivity))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (hpt x₀) (r / 4) (by positivity))
  set n : ℕ := max N₀ N₁
  let eₙ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1
  have hsingle_norm : ‖eₙ‖ = 1 := by
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    have hsum : (∑' i : ℕ, ‖eₙ i‖ ^ (2 : ENNReal).toReal) = 1 := by
      have hfn : (fun i : ℕ ↦ ‖eₙ i‖ ^ (2 : ENNReal).toReal) =
          fun i ↦ if i = n then (1 : ℝ) else 0 := by
        ext i
        by_cases hi : i = n
        · subst hi; simp [eₙ]
        · simp [eₙ, hi]
      rw [hfn, tsum_ite_eq]
    rw [hsum, Real.one_rpow]
  set y : lp (fun _ : ℕ ↦ ℝ) 2 := x₀ + (r / 2) • eₙ
  have hy_ball : y ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hsingle_norm, mul_one,
      Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have hy_dist : dist (0 : ℝ) (f n y) < r / 4 := hN₀ n (le_max_left N₀ N₁) y hy_ball
  have hx₀_lt : |x₀ n| < r / 4 := by
    simpa only [f, Real.dist_eq, sub_zero, abs_abs] using hN₁ n (le_max_right N₀ N₁)
  have hfn_ge : r / 4 < f n y := by
    have hy_val : y n = x₀ n + r / 2 := by
      dsimp only [y]
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp [eₙ]
    have htri : r / 2 - |x₀ n| ≤ |x₀ n + r / 2| := by
      have := abs_sub_abs_le_abs_sub (r / 2) (-x₀ n)
      rw [abs_of_pos (half_pos hr), abs_neg, sub_neg_eq_add, add_comm] at this
      exact this
    change r / 4 < |y n|
    rw [hy_val]
    linarith
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (abs_nonneg _)] at hy_dist
  linarith

/-- **Non-openness sharpness.** On the closed interval `Set.Icc (0 : ℝ) 1`, the convex functions
`f n x = x ^ (n + 1)` converge pointwise to `g x = if x < 1 then 0 else 1`, yet fail locally
uniform convergence on `Set.Icc (0 : ℝ) 1` (around `x = 1`). -/
theorem not_tendstoLocallyUniformlyOn_Icc_pow :
    let f : ℕ → ℝ → ℝ := fun n x ↦ x ^ (n + 1)
    let g : ℝ → ℝ := fun x ↦ if x < 1 then 0 else 1
    (∀ n : ℕ, ConvexOn ℝ (Icc (0 : ℝ) 1) (f n)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
    ¬ TendstoLocallyUniformlyOn f g atTop (Icc (0 : ℝ) 1) := by
  intro f g
  have hconv : ∀ n : ℕ, ConvexOn ℝ (Icc (0 : ℝ) 1) (f n) := fun n ↦
    (convexOn_pow (n + 1)).subset Icc_subset_Ici_self (convex_Icc 0 1)
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl | hx1
    · simp [f, g]
    · simp only [g, hx1, ↓reduceIte]
      have h0 : Tendsto (fun n : ℕ ↦ x ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.2 ⟨by linarith [hx.1], hx1⟩)
      simpa only [f, pow_succ, zero_mul] using h0.mul_const x
  refine ⟨hconv, hpt, fun hloc ↦ ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hloc
  obtain ⟨t, ht, hEV⟩ := hloc (1 / 4) (by norm_num) 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEV
  have hlim_seq : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrpow : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) ^ t) (𝓝 0) (𝓝 1) := by
      have hc := Real.continuous_const_rpow (by positivity : (1 / 2 : ℝ) ≠ 0)
      simpa only [Real.rpow_zero] using (hc.continuousAt (x := 0)).tendsto
    exact hrpow.comp hpow
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim_seq ε hε)
  set n : ℕ := max N M
  set x : ℝ := (1 / 2 : ℝ) ^ (((n : ℝ) + 1)⁻¹)
  have hx_lt_one : x < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hx_pos : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
  have hx_mem : x ∈ t := hball ⟨hM n (le_max_right N M), hx_pos, hx_lt_one.le⟩
  have hdist : dist (g x) (f n x) < 1 / 4 := hN n (le_max_left N M) x hx_mem
  have hfn_eq : f n x = 1 / 2 := by
    simp only [f, x, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ hne, Real.rpow_one]
  have hgx_eq : g x = 0 := by simp only [g, hx_lt_one, ↓reduceIte]
  rw [hfn_eq, hgx_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by norm_num)] at hdist
  norm_num at hdist

end Witnesses

end ConvexOn
