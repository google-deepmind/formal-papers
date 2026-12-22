module

public import PaperLib.Analysis.SequenceSpace.MaddoxSequence.Duals

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Grosse-Erdmann Matrix Characterizations on `ℓ_∞(p)`

This module proves Grosse-Erdmann's necessary and sufficient characterizations of infinite matrix
transformations from Maddox's variable-exponent bounded sequence space `ℓ_∞(p)` into `ℓ_∞(q)`,
`c₀(q)`, `c(q)`, and `ℓ(q)` (for `1 ≤ q_n ≤ Q < ∞`).

## Main results

* `PaperLib.SequenceSpace.memMatrixClass_maddoxLInfty_maddoxLInfty_iff`: characterization of
  `(ℓ_∞(p), ℓ_∞(q))`.
* `PaperLib.SequenceSpace.memMatrixClass_maddoxLInfty_maddoxC0_iff`: characterization of
  `(ℓ_∞(p), c₀(q))`.
* `PaperLib.SequenceSpace.memMatrixClass_maddoxLInfty_maddoxC_iff`: characterization of
  `(ℓ_∞(p), c(q))`.
* `PaperLib.SequenceSpace.memMatrixClass_maddoxLInfty_maddoxL_iff`: characterization of
  `(ℓ_∞(p), ℓ(q))` for `1 ≤ q_n ≤ Q < ∞`.

## References

* K.-G. Grosse-Erdmann, *Matrix transformations between the sequence spaces of Maddox*,
  J. Math. Anal. Appl. (1993), doi:10.1006/jmaa.1993.1398.
* C. G. Lascarides and I. J. Maddox, *Matrix transformations between some classes of sequences*,
  Math. Proc. Cambridge Philos. Soc. (1970), doi:10.1017/s0305004100001109.
* A. Wilansky, *Summability through Functional Analysis*, North-Holland (1984),
  doi:10.1016/s0304-0208(08)x7133-6.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*,
  Oxford University Press (2000), doi:10.1093/oso/9780198501657.001.0001.
* D. Jena, S. Dutta, *Fractional ordered Euler Riesz sequence space*, arXiv:2301.05828 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped BigOperators ENNReal ZeroAtInfty ComplexConjugate

namespace PaperLib.SequenceSpace

open _root_.SequenceSpace

/-! ### Section 1: Shared real-power, Baire-category, and row-functional helpers -/

section SharedHelpers

private lemma norm_phase_le_one {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : ‖conj z / (‖z‖ : 𝕜)‖ ≤ 1 := by
  simpa using div_self_le_one ‖z‖

private lemma mul_phase_eq_norm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    z * (conj z / (‖z‖ : 𝕜)) = (‖z‖ : 𝕜) := by
  rw [mul_div_assoc', mul_comm z (conj z), RCLike.conj_mul]
  rcases eq_or_ne (‖z‖ : 𝕜) 0 with hz | hz
  · simp [hz]
  · field_simp

private lemma rpow_le_max_one_rpow' {a r H : ℝ} (ha : 0 ≤ a) (hr₀ : 0 ≤ r) (hrH : r ≤ H) :
    a ^ r ≤ max 1 (a ^ H) :=
  (le_total a 1).elim (fun h ↦ (Real.rpow_le_one ha h hr₀).trans (le_max_left _ _))
    fun h ↦ (Real.rpow_le_rpow_of_exponent_le h hrH).trans (le_max_right _ _)

private lemma tsum_norm_le_of_finset_sum_le {𝕜 : Type*} [RCLike 𝕜] {u : ℕ → 𝕜} {C : ℝ}
    (hfin : ∀ K : Finset ℕ, ‖∑ k ∈ K, u k‖ ≤ C) :
    Summable (fun k ↦ ‖u k‖) ∧ ∑' k, ‖u k‖ ≤ 4 * C := by
  have hre_pos (K : Finset ℕ) : ∑ k ∈ K with 0 ≤ RCLike.re (u k), RCLike.re (u k) ≤ C := by
    let S := K.filter fun k ↦ 0 ≤ RCLike.re (u k)
    calc ∑ k ∈ S, RCLike.re (u k)
        = RCLike.re (∑ k ∈ S, u k) := by rw [map_sum]
      _ ≤ ‖∑ k ∈ S, u k‖ := RCLike.re_le_norm _
      _ ≤ C := hfin S
  have hre_neg (K : Finset ℕ) : ∑ k ∈ K with RCLike.re (u k) < 0, (-RCLike.re (u k)) ≤ C := by
    let S := K.filter fun k ↦ RCLike.re (u k) < 0
    calc ∑ k ∈ S, (-RCLike.re (u k))
        = -RCLike.re (∑ k ∈ S, u k) := by rw [Finset.sum_neg_distrib, map_sum]
      _ ≤ |RCLike.re (∑ k ∈ S, u k)| := neg_le_abs _
      _ ≤ ‖∑ k ∈ S, u k‖ := RCLike.abs_re_le_norm _
      _ ≤ C := hfin S
  have him_pos (K : Finset ℕ) : ∑ k ∈ K with 0 ≤ RCLike.im (u k), RCLike.im (u k) ≤ C := by
    let S := K.filter fun k ↦ 0 ≤ RCLike.im (u k)
    calc ∑ k ∈ S, RCLike.im (u k)
        = RCLike.im (∑ k ∈ S, u k) := by rw [map_sum]
      _ ≤ |RCLike.im (∑ k ∈ S, u k)| := le_abs_self _
      _ ≤ ‖∑ k ∈ S, u k‖ := RCLike.abs_im_le_norm _
      _ ≤ C := hfin S
  have him_neg (K : Finset ℕ) : ∑ k ∈ K with RCLike.im (u k) < 0, (-RCLike.im (u k)) ≤ C := by
    let S := K.filter fun k ↦ RCLike.im (u k) < 0
    calc ∑ k ∈ S, (-RCLike.im (u k))
        = -RCLike.im (∑ k ∈ S, u k) := by rw [Finset.sum_neg_distrib, map_sum]
      _ ≤ |RCLike.im (∑ k ∈ S, u k)| := neg_le_abs _
      _ ≤ ‖∑ k ∈ S, u k‖ := RCLike.abs_im_le_norm _
      _ ≤ C := hfin S
  have hfin_norm (K : Finset ℕ) : ∑ k ∈ K, ‖u k‖ ≤ 4 * C := by
    have hpt (k : ℕ) : ‖u k‖ ≤ |RCLike.re (u k)| + |RCLike.im (u k)| := by
      have h1 : u k = (RCLike.re (u k) : 𝕜) + (RCLike.im (u k) : 𝕜) * RCLike.I :=
        (RCLike.re_add_im (u k)).symm
      have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
      calc ‖u k‖ = ‖(RCLike.re (u k) : 𝕜) + (RCLike.im (u k) : 𝕜) * RCLike.I‖ := by
            conv_lhs => rw [h1]
        _ ≤ ‖(RCLike.re (u k) : 𝕜)‖ + ‖(RCLike.im (u k) : 𝕜) * RCLike.I‖ := norm_add_le _ _
        _ ≤ |RCLike.re (u k)| + |RCLike.im (u k)| := by
            rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
            exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hI)
    have hre_abs : ∑ k ∈ K, |RCLike.re (u k)| ≤ 2 * C := by
      rw [← Finset.sum_filter_add_sum_filter_not K (fun k ↦ 0 ≤ RCLike.re (u k))]
      have h1 : ∑ k ∈ K with 0 ≤ RCLike.re (u k), |RCLike.re (u k)| =
          ∑ k ∈ K with 0 ≤ RCLike.re (u k), RCLike.re (u k) :=
        Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (Finset.mem_filter.1 hk).2
      have h2 : ∑ k ∈ K with ¬ 0 ≤ RCLike.re (u k), |RCLike.re (u k)| =
          ∑ k ∈ K with RCLike.re (u k) < 0, (-RCLike.re (u k)) := by
        have hflt : K.filter (fun k ↦ ¬ 0 ≤ RCLike.re (u k)) =
            K.filter (fun k ↦ RCLike.re (u k) < 0) := by
          ext k; simp [not_le]
        rw [hflt]
        exact Finset.sum_congr rfl fun k hk ↦ abs_of_neg (Finset.mem_filter.1 hk).2
      rw [h1, h2]; linarith [hre_pos K, hre_neg K]
    have him_abs : ∑ k ∈ K, |RCLike.im (u k)| ≤ 2 * C := by
      rw [← Finset.sum_filter_add_sum_filter_not K (fun k ↦ 0 ≤ RCLike.im (u k))]
      have h1 : ∑ k ∈ K with 0 ≤ RCLike.im (u k), |RCLike.im (u k)| =
          ∑ k ∈ K with 0 ≤ RCLike.im (u k), RCLike.im (u k) :=
        Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (Finset.mem_filter.1 hk).2
      have h2 : ∑ k ∈ K with ¬ 0 ≤ RCLike.im (u k), |RCLike.im (u k)| =
          ∑ k ∈ K with RCLike.im (u k) < 0, (-RCLike.im (u k)) := by
        have hflt : K.filter (fun k ↦ ¬ 0 ≤ RCLike.im (u k)) =
            K.filter (fun k ↦ RCLike.im (u k) < 0) := by
          ext k; simp [not_le]
        rw [hflt]
        exact Finset.sum_congr rfl fun k hk ↦ abs_of_neg (Finset.mem_filter.1 hk).2
      rw [h1, h2]; linarith [him_pos K, him_neg K]
    calc ∑ k ∈ K, ‖u k‖ ≤ ∑ k ∈ K, (|RCLike.re (u k)| + |RCLike.im (u k)|) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = (∑ k ∈ K, |RCLike.re (u k)|) + ∑ k ∈ K, |RCLike.im (u k)| := Finset.sum_add_distrib
      _ ≤ 2 * C + 2 * C := add_le_add hre_abs him_abs
      _ = 4 * C := by ring
  have hsum : Summable fun k ↦ ‖u k‖ := summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_norm
  exact ⟨hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun m ↦ hfin_norm (Finset.range m))⟩

private lemma mem_maddoxLInfty_rpow_iff {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) (x : ℕ → 𝕜) :
    MemMaddoxLInfty p x ↔ ∃ N : ℕ, 2 ≤ N ∧ ∀ k, ‖x k‖ ≤ (N : ℝ) ^ (1 / p k) := by
  rw [memMaddoxLInfty_def]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max 2 B)
    refine ⟨N, by exact_mod_cast ((le_max_left 2 B).trans_lt hN).le, fun k ↦ ?_⟩
    have hpow : ‖x k‖ ^ p k ≤ (N : ℝ) := (hB ⟨k, rfl⟩).trans ((le_max_right 2 B).trans hN.le)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (one_div_pos.2 (hp k)).le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hp k).ne', Real.rpow_one] at hr
  · rintro ⟨N, _, hN⟩
    refine ⟨(N : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩
    have hr := Real.rpow_le_rpow (norm_nonneg _) (hN k) (hp k).le
    rwa [← Real.rpow_mul (Nat.cast_nonneg N), one_div_mul_cancel (hp k).ne', Real.rpow_one] at hr

private lemma mem_maddoxC0_le_rpow_eventually {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k) {x : ℕ → 𝕜} (hx : MemMaddoxC0 p x) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ k in atTop, ‖x k‖ ≤ (B : ℝ) ^ (-(1 / p k)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  rw [memMaddoxC0_def] at hx
  refine (hx.eventually (Iic_mem_nhds (inv_pos.2 hBpos))).mono fun k hk ↦ ?_
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk (one_div_pos.2 (hp k)).le
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hp k).ne', Real.rpow_one,
    ← Real.rpow_neg_one, ← Real.rpow_mul hBpos.le, neg_one_mul] at hr
  exact hr

private lemma tendsto_zero_of_tendsto_rpow' {q : ℕ → ℝ} (hq_pos : ∀ n, 0 < q n) {Q : ℝ}
    (hq_le : ∀ n, q n ≤ Q) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (ht : Tendsto (fun n ↦ s n ^ q n) atTop (𝓝 0)) : Tendsto s atTop (𝓝 0) := by
  have hQpos : 0 < Q := (hq_pos 0).trans_le (hq_le 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.rpow_const_nhds_zero (one_div_pos.2 hQpos))
    (Eventually.of_forall hs) ((ht.eventually (Iio_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_)
  exact rpow_le_rpow_inv_of_rpow_le_one (hs n) (hq_pos n) (hq_le n) hn.le

private lemma bddAbove_rpow_of_bddAbove {q : ℕ → ℝ} (hq_pos : ∀ n, 0 < q n) {Q : ℝ}
    (hq_le : ∀ n, q n ≤ Q) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (hsup : BddAbove (Set.range s)) :
    BddAbove (Set.range fun n ↦ s n ^ q n) := by
  obtain ⟨M, hM⟩ := hsup
  refine ⟨max 1 ((max 0 M) ^ Q), Set.forall_mem_range.2 fun n ↦ ?_⟩
  have hsn : s n ≤ max 0 M := (hM ⟨n, rfl⟩).trans (le_max_right _ _)
  exact (Real.rpow_le_rpow (hs n) hsn (hq_pos n).le).trans
    (rpow_le_max_one_rpow' (le_max_left 0 M) (hq_pos n).le (hq_le n))

private lemma baire_closedBall_complete {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {𝕜 : Type*} [RCLike 𝕜] {f : ℕ → E → 𝕜}
    (hf_add : ∀ n x y, f n (x + y) = f n x + f n y)
    (hf_sub : ∀ n x y, f n (x - y) = f n x - f n y)
    (hf_rsmul : ∀ n (c : ℝ) x, f n (c • x) = (c : 𝕜) * f n x)
    (hf_cont : ∀ n, Continuous (f n))
    (q : ℕ → ℝ) (hq_pos : ∀ n, 0 < q n) {Q : ℝ} (hq_le : ∀ n, q n ≤ Q)
    (hbdd : ∀ z : E, ‖z‖ ≤ 1 → BddAbove (Set.range fun n ↦ ‖f n z‖ ^ q n)) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ n : ℕ, ∀ u : E, ‖u‖ ≤ 1 → ‖f n u‖ ^ q n ≤ L₀ := by
  let B₁ : Set E := Metric.closedBall (0 : E) 1
  have hB₁_closed : IsClosed B₁ := Metric.isClosed_closedBall
  have : CompleteSpace B₁ := hB₁_closed.completeSpace_coe
  have : Nonempty B₁ := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let F : ℕ → Set B₁ := fun m ↦ {z | ∀ n : ℕ, ‖f n z.val‖ ^ q n ≤ (m + 1 : ℝ)}
  have hF_closed (m : ℕ) : IsClosed (F m) := by
    have heq : F m = ⋂ n : ℕ, {z : B₁ | ‖f n z.val‖ ^ q n ≤ (m + 1 : ℝ)} := by
      ext z; simp [F]
    rw [heq]
    exact isClosed_iInter fun n ↦ isClosed_le
      (((hf_cont n).comp continuous_subtypeVal).norm.rpow_const (fun _ ↦ Or.inr (hq_pos n).le))
      continuous_const
  have hF_cover : (⋃ m : ℕ, F m) = Set.univ := by
    ext z
    have hz : ‖z.val‖ ≤ 1 := by
      have hz' : dist z.val 0 ≤ 1 := Metric.mem_closedBall.1 z.property
      rwa [dist_zero_right] at hz'
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨B, hB⟩ := hbdd z.val hz
    obtain ⟨m, hm⟩ := exists_nat_gt B
    refine ⟨m, fun n ↦ (hB ⟨n, rfl⟩).trans ?_⟩
    exact hm.le.trans (by linarith)
  obtain ⟨m₀, hm₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨⟨z₀, hz₀_ball⟩, hz₀_int⟩ := hm₀
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz₀_int
  obtain ⟨r, hr_pos, hr_sub⟩ := hz₀_int
  let r₀ : ℝ := min r (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min hr_pos (by norm_num)
  have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_right _ _
  let z₁ : E := (1 - r₀ / 2) • z₀
  have hz₀_le : ‖z₀‖ ≤ 1 := by simpa [B₁] using hz₀_ball
  have hz₁_norm : ‖z₁‖ ≤ 1 - r₀ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hz₀_le
  have hz₁_dist : dist z₁ z₀ ≤ r₀ / 2 := by
    rw [dist_eq_norm, show z₁ - z₀ = (-r₀ / 2) • z₀ by
      dsimp only [z₁]; rw [sub_smul, one_smul]; ring_nf; simp [neg_div]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    nlinarith
  let δ : ℝ := r₀ / 4
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ⁻¹ ^ Q * (m₀ + 1 : ℝ), by positivity, fun n u hu ↦ ?_⟩
  have hδu : ‖δ • u‖ ≤ r₀ / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
    exact mul_le_of_le_one_right hδ_pos.le hu
  have hp_mem : z₁ + δ • u ∈ B₁ := by
    simp only [B₁, Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (by linarith)
  have hm_mem : z₁ - δ • u ∈ B₁ := by
    simp only [B₁, Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le _ _).trans (by linarith)
  have hp_dist : dist (⟨z₁ + δ • u, hp_mem⟩ : B₁) ⟨z₀, hz₀_ball⟩ < r := by
    change dist (z₁ + δ • u) z₀ < r
    calc dist (z₁ + δ • u) z₀ ≤ dist (z₁ + δ • u) z₁ + dist z₁ z₀ := dist_triangle _ _ _
      _ = ‖δ • u‖ + dist z₁ z₀ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ r₀ / 4 + r₀ / 2 := add_le_add hδu hz₁_dist
      _ < r₀ := by linarith
      _ ≤ r := min_le_left _ _
  have hm_dist : dist (⟨z₁ - δ • u, hm_mem⟩ : B₁) ⟨z₀, hz₀_ball⟩ < r := by
    change dist (z₁ - δ • u) z₀ < r
    calc dist (z₁ - δ • u) z₀ ≤ dist (z₁ - δ • u) z₁ + dist z₁ z₀ := dist_triangle _ _ _
      _ = ‖-(δ • u)‖ + dist z₁ z₀ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      _ ≤ r₀ / 4 + r₀ / 2 := by rw [norm_neg]; exact add_le_add hδu hz₁_dist
      _ < r₀ := by linarith
      _ ≤ r := min_le_left _ _
  have hp_bd : ‖f n (z₁ + δ • u)‖ ≤ (m₀ + 1 : ℝ) ^ (1 / q n) := by
    have h1 := hr_sub hp_dist n
    have hr1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1
      (one_div_pos.2 (hq_pos n)).le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hq_pos n).ne', Real.rpow_one] at hr1
  have hm_bd : ‖f n (z₁ - δ • u)‖ ≤ (m₀ + 1 : ℝ) ^ (1 / q n) := by
    have h1 := hr_sub hm_dist n
    have hr1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1
      (one_div_pos.2 (hq_pos n)).le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hq_pos n).ne', Real.rpow_one] at hr1
  have hdiff : f n (z₁ + δ • u) - f n (z₁ - δ • u) = (2 * δ : ℝ) • f n u := by
    rw [hf_add, hf_sub, hf_rsmul, hf_rsmul]
    simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
    ring
  have hfu_le : δ * ‖f n u‖ ≤ (m₀ + 1 : ℝ) ^ (1 / q n) := by
    have htri : ‖f n (z₁ + δ • u) - f n (z₁ - δ • u)‖ ≤ 2 * (m₀ + 1 : ℝ) ^ (1 / q n) :=
      (norm_sub_le _ _).trans (by linarith)
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)] at htri
    linarith
  have hnorm_u : ‖f n u‖ ≤ δ⁻¹ * (m₀ + 1 : ℝ) ^ (1 / q n) := by
    rw [← le_div_iff₀' hδ_pos, div_eq_inv_mul] at hfu_le
    exact hfu_le
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) hnorm_u (hq_pos n).le
  rw [Real.mul_rpow (inv_nonneg.2 hδ_pos.le) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), one_div_mul_cancel (hq_pos n).ne', Real.rpow_one] at hrpow
  refine hrpow.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  by_cases hδ1 : 1 ≤ δ⁻¹
  · exact Real.rpow_le_rpow_of_exponent_le hδ1 (hq_le n)
  · exfalso
    have hlt1 : δ⁻¹ < 1 := not_le.1 hδ1
    have h1lt : 1 < δ := (inv_lt_one_iff₀.1 hlt1).resolve_left (by linarith [inv_pos.2 hδ_pos])
    dsimp only [δ] at h1lt; linarith

private lemma cont_row_lp_infty {𝕜 : Type*} [RCLike 𝕜] {b : ℕ → 𝕜} (hb : Summable fun k ↦ ‖b k‖) :
    Continuous fun z : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ ∑' k, b k * z k := by
  let L : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗ[𝕜] 𝕜 :=
    { toFun z := ∑' k, b k * z k
      map_add' x y := by
        have hx : Summable fun k ↦ b k * x k :=
          (hb.mul_right ‖x‖).of_norm_bounded fun k ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (lp.norm_apply_le_norm ENNReal.top_ne_zero x k) (norm_nonneg _)
        have hy : Summable fun k ↦ b k * y k :=
          (hb.mul_right ‖y‖).of_norm_bounded fun k ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (lp.norm_apply_le_norm ENNReal.top_ne_zero y k) (norm_nonneg _)
        simp_rw [FunLike.coe_add, Pi.add_apply, mul_add]
        exact hx.tsum_add hy
      map_smul' c x := by
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          mul_left_comm _ c, tsum_mul_left] }
  refine (L.mkContinuous (∑' k, ‖b k‖) fun z ↦ ?_).continuous
  have hz : Summable fun k ↦ ‖b k * z k‖ :=
    (hb.mul_right ‖z‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm ENNReal.top_ne_zero z k) (norm_nonneg _)
  calc ‖∑' k, b k * z k‖ ≤ ∑' k, ‖b k * z k‖ := norm_tsum_le_tsum_norm hz
    _ ≤ ∑' k, ‖b k‖ * ‖z‖ := hz.tsum_le_tsum (fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (lp.norm_apply_le_norm ENNReal.top_ne_zero z k) (norm_nonneg _)) (hb.mul_right ‖z‖)
    _ = (∑' k, ‖b k‖) * ‖z‖ := tsum_mul_right

private lemma exists_row_l1_rpow_bound_of_lp_bound {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → ℕ → 𝕜}
    (hB_sum : ∀ n, Summable fun k ↦ ‖B n k‖) {q : ℕ → ℝ} (hq_pos : ∀ n, 0 < q n)
    {Q : ℝ} (hq_le : ∀ n, q n ≤ Q)
    (hbdd : ∀ z : lp (fun _ : ℕ ↦ 𝕜) ∞, ‖z‖ ≤ 1 →
      BddAbove (Set.range fun n ↦ ‖∑' k, B n k * z k‖ ^ q n)) :
    BddAbove (Set.range fun n ↦ (∑' k, ‖B n k‖) ^ q n) := by
  let f : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ → 𝕜 := fun n z ↦ ∑' k, B n k * z k
  have hf_sum (n : ℕ) (z : lp (fun _ : ℕ ↦ 𝕜) ∞) : Summable fun k ↦ B n k * z k :=
    ((hB_sum n).mul_right ‖z‖).of_norm_bounded fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero z k)
        (norm_nonneg _)
  obtain ⟨L₀, _, hL₀⟩ := baire_closedBall_complete
    (fun n z₁ z₂ ↦ by
      simp_rw [FunLike.coe_add, Pi.add_apply, mul_add]
      exact (hf_sum n z₁).tsum_add (hf_sum n z₂))
    (fun n z₁ z₂ ↦ by
      simp_rw [FunLike.coe_sub, Pi.sub_apply, mul_sub]
      exact (hf_sum n z₁).tsum_sub (hf_sum n z₂))
    (fun n c z ↦ by
      simp_rw [FunLike.coe_smul, Pi.smul_apply, RCLike.real_smul_eq_coe_mul, ← mul_assoc,
        mul_comm _ (c : 𝕜), mul_assoc, tsum_mul_left])
    (fun n ↦ cont_row_lp_infty (hB_sum n))
    q hq_pos hq_le hbdd
  refine ⟨L₀, Set.forall_mem_range.2 fun n ↦ ?_⟩
  have hfin (m : ℕ) : (∑ k ∈ Finset.range m, ‖B n k‖) ^ q n ≤ L₀ := by
    let u_seq : ℕ → 𝕜 := fun k ↦ if k < m then conj (B n k) / (‖B n k‖ : 𝕜) else 0
    have hu_mem : Memℓp u_seq ∞ :=
      memℓp_infty_iff.2 ⟨1, Set.forall_mem_range.2 fun k ↦ by
        dsimp only [u_seq]; split_ifs
        · exact norm_phase_le_one _
        · simp⟩
    let u : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨u_seq, hu_mem⟩
    have hu_norm : ‖u‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun k ↦ by
      change ‖u_seq k‖ ≤ 1; dsimp only [u_seq]; split_ifs
      · exact norm_phase_le_one _
      · simp
    have hfu : f n u = ((∑ k ∈ Finset.range m, ‖B n k‖ : ℝ) : 𝕜) := by
      dsimp only [f]
      have hsupp : ∀ k ∉ Finset.range m, B n k * u k = 0 := fun k hk ↦ by
        have hkm : ¬ k < m := by simpa [Finset.mem_range] using hk
        change B n k * u_seq k = 0; simp [u_seq, hkm]
      rw [tsum_eq_sum hsupp, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.1 hk
      change B n k * u_seq k = _
      simp only [u_seq, hkm, ↓reduceIte, mul_phase_eq_norm]
    have hbound := hL₀ n u hu_norm
    change ‖f n u‖ ^ q n ≤ L₀ at hbound
    rw [hfu, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      at hbound
    exact hbound
  have htend :
      Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, ‖B n k‖) ^ q n)
        atTop (𝓝 ((∑' k, ‖B n k‖) ^ q n)) :=
    ((hB_sum n).hasSum.tendsto_sum_nat).rpow_const (Or.inr (hq_pos n).le)
  exact le_of_tendsto htend (Eventually.of_forall hfin)

private lemma exists_finset_col_rpow_bound_of_lp_sum_bound {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → ℕ → 𝕜}
    (hB_sum : ∀ n, Summable fun k ↦ ‖B n k‖) {q : ℕ → ℝ} (hq1 : ∀ n, 1 ≤ q n)
    {Q : ℝ} (hq_le : ∀ n, q n ≤ Q)
    (hbdd : ∀ z : lp (fun _ : ℕ ↦ 𝕜) ∞, ‖z‖ ≤ 1 →
      Summable fun n ↦ ‖∑' k, B n k * z k‖ ^ q n) :
    (∀ K : Finset ℕ, Summable fun n ↦ ‖∑ k ∈ K, B n k‖ ^ q n) ∧
      BddAbove (Set.range fun K : Finset ℕ ↦ ∑' n, ‖∑ k ∈ K, B n k‖ ^ q n) := by
  have hq_pos (n : ℕ) : 0 < q n := zero_lt_one.trans_le (hq1 n)
  let f : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ → 𝕜 := fun n z ↦ ∑' k, B n k * z k
  have hf_sum (n : ℕ) (z : lp (fun _ : ℕ ↦ 𝕜) ∞) : Summable fun k ↦ B n k * z k :=
    ((hB_sum n).mul_right ‖z‖).of_norm_bounded fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero z k)
        (norm_nonneg _)
  let B₁ : Set (lp (fun _ : ℕ ↦ 𝕜) ∞) := Metric.closedBall 0 1
  have hB₁_closed : IsClosed B₁ := Metric.isClosed_closedBall
  have : CompleteSpace B₁ := hB₁_closed.completeSpace_coe
  have : Nonempty B₁ := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let F : ℕ → Set B₁ := fun m ↦ {z | ∀ J : Finset ℕ, ∑ n ∈ J, ‖f n z.val‖ ^ q n ≤ (m + 1 : ℝ)}
  have hF_closed (m : ℕ) : IsClosed (F m) := by
    have heq : F m = ⋂ J : Finset ℕ,
        {z : B₁ | ∑ n ∈ J, ‖f n z.val‖ ^ q n ≤ (m + 1 : ℝ)} := by ext z; simp [F]
    rw [heq]
    refine isClosed_iInter fun J ↦ isClosed_le ?_ continuous_const
    classical
    induction J using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert n J hnJ ih =>
      simp_rw [Finset.sum_insert hnJ]
      exact (((cont_row_lp_infty (hB_sum n)).comp continuous_subtypeVal).norm.rpow_const
        fun _ ↦ Or.inr (hq_pos n).le).add ih
  have hF_cover : (⋃ m : ℕ, F m) = Set.univ := by
    ext z
    have hz : ‖z.val‖ ≤ 1 := by
      have hz' : dist z.val 0 ≤ 1 := Metric.mem_closedBall.1 z.property
      rwa [dist_zero_right] at hz'
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hsum_z := hbdd z.val hz
    obtain ⟨m, hm⟩ := exists_nat_gt (∑' n, ‖f n z.val‖ ^ q n)
    refine ⟨m, fun J ↦ ?_⟩
    exact (hsum_z.sum_le_tsum J fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans
      (hm.le.trans (by linarith))
  obtain ⟨m₀, hm₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨⟨z₀, hz₀_ball⟩, hz₀_int⟩ := hm₀
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz₀_int
  obtain ⟨r, hr_pos, hr_sub⟩ := hz₀_int
  let r₀ : ℝ := min r (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min hr_pos (by norm_num)
  have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_right _ _
  let z₁ : lp (fun _ : ℕ ↦ 𝕜) ∞ := (1 - r₀ / 2) • z₀
  have hz₀_le : ‖z₀‖ ≤ 1 := by simpa [B₁] using hz₀_ball
  have hz₁_norm : ‖z₁‖ ≤ 1 - r₀ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hz₀_le
  have hz₁_dist : dist z₁ z₀ ≤ r₀ / 2 := by
    rw [dist_eq_norm, show z₁ - z₀ = (-r₀ / 2) • z₀ by
      dsimp only [z₁]; rw [sub_smul, one_smul]; ring_nf; simp [neg_div]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    nlinarith
  let δ : ℝ := r₀ / 4
  have hδ_pos : 0 < δ := by positivity
  have hK_bound (K : Finset ℕ) :
      Summable (fun n ↦ ‖∑ k ∈ K, B n k‖ ^ q n) ∧
        ∑' n, ‖∑ k ∈ K, B n k‖ ^ q n ≤ δ⁻¹ ^ Q * (m₀ + 1 : ℝ) := by
    classical
    let w_seq : ℕ → 𝕜 := fun k ↦ if k ∈ K then 1 else 0
    have hw_mem : Memℓp w_seq ∞ :=
      memℓp_infty_iff.2 ⟨1, Set.forall_mem_range.2 fun k ↦ by
        dsimp only [w_seq]; split_ifs <;> simp⟩
    let w : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨w_seq, hw_mem⟩
    have hw_norm : ‖w‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun k ↦ by
      change ‖w_seq k‖ ≤ 1; dsimp only [w_seq]; split_ifs <;> simp
    have hδw : ‖δ • w‖ ≤ r₀ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
      exact mul_le_of_le_one_right hδ_pos.le hw_norm
    have hp_mem : z₁ + δ • w ∈ B₁ := by
      simp only [B₁, Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (by linarith)
    have hm_mem : z₁ - δ • w ∈ B₁ := by
      simp only [B₁, Metric.mem_closedBall, dist_zero_right]
      exact (norm_sub_le _ _).trans (by linarith)
    have hp_dist : dist (⟨z₁ + δ • w, hp_mem⟩ : B₁) ⟨z₀, hz₀_ball⟩ < r := by
      change dist (z₁ + δ • w) z₀ < r
      calc dist (z₁ + δ • w) z₀ ≤ dist (z₁ + δ • w) z₁ + dist z₁ z₀ := dist_triangle _ _ _
        _ = ‖δ • w‖ + dist z₁ z₀ := by rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ r₀ / 4 + r₀ / 2 := add_le_add hδw hz₁_dist
        _ < r₀ := by linarith
        _ ≤ r := min_le_left _ _
    have hm_dist : dist (⟨z₁ - δ • w, hm_mem⟩ : B₁) ⟨z₀, hz₀_ball⟩ < r := by
      change dist (z₁ - δ • w) z₀ < r
      calc dist (z₁ - δ • w) z₀ ≤ dist (z₁ - δ • w) z₁ + dist z₁ z₀ := dist_triangle _ _ _
        _ = ‖-(δ • w)‖ + dist z₁ z₀ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        _ ≤ r₀ / 4 + r₀ / 2 := by rw [norm_neg]; exact add_le_add hδw hz₁_dist
        _ < r₀ := by linarith
        _ ≤ r := min_le_left _ _
    have hfin_J (J : Finset ℕ) :
        ∑ n ∈ J, ‖∑ k ∈ K, B n k‖ ^ q n ≤ δ⁻¹ ^ Q * (m₀ + 1 : ℝ) := by
      have hfn_w (n : ℕ) : f n w = ∑ k ∈ K, B n k := by
        dsimp only [f]
        have hsupp : ∀ k ∉ K, B n k * w k = 0 := fun k hk ↦ by
          change B n k * w_seq k = 0; simp [w_seq, hk]
        rw [tsum_eq_sum hsupp]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        change B n k * w_seq k = B n k; simp [w_seq, hk]
      have hterm (n : ℕ) :
          ‖f n w‖ ^ q n ≤ δ⁻¹ ^ Q *
            ((1 / 2 : ℝ) * ‖f n (z₁ + δ • w)‖ ^ q n + (1 / 2 : ℝ) * ‖f n (z₁ - δ • w)‖ ^ q n) := by
        have hlin : f n (δ • w) = (1 / 2 : ℝ) • (f n (z₁ + δ • w) - f n (z₁ - δ • w)) := by
          have h1 : f n (z₁ + δ • w) = f n z₁ + f n (δ • w) := by
            dsimp only [f]
            simp_rw [FunLike.coe_add, Pi.add_apply, mul_add]
            exact (hf_sum n z₁).tsum_add (hf_sum n (δ • w))
          have h2 : f n (z₁ - δ • w) = f n z₁ - f n (δ • w) := by
            dsimp only [f]
            simp_rw [FunLike.coe_sub, Pi.sub_apply, mul_sub]
            exact (hf_sum n z₁).tsum_sub (hf_sum n (δ • w))
          rw [h1, h2]
          simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_div, RCLike.ofReal_one,
            RCLike.ofReal_ofNat]
          ring
        have hfw_smul : f n (δ • w) = (δ : 𝕜) * f n w := by
          dsimp only [f]
          simp_rw [FunLike.coe_smul, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
            ← mul_assoc, mul_comm _ (δ : 𝕜), mul_assoc, tsum_mul_left]
        have hnorm_le : δ * ‖f n w‖ ≤
            (1 / 2 : ℝ) * ‖f n (z₁ + δ • w)‖ + (1 / 2 : ℝ) * ‖f n (z₁ - δ • w)‖ := by
          have hn1 : ‖f n (δ • w)‖ = δ * ‖f n w‖ := by
            rw [hfw_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hδ_pos.le]
          rw [← hn1, hlin, norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (1 / 2 : ℝ) * ‖f n (z₁ + δ • w) - f n (z₁ - δ • w)‖
              ≤ (1 / 2 : ℝ) * (‖f n (z₁ + δ • w)‖ + ‖f n (z₁ - δ • w)‖) :=
                mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
            _ = (1 / 2 : ℝ) * ‖f n (z₁ + δ • w)‖ + (1 / 2 : ℝ) * ‖f n (z₁ - δ • w)‖ := by ring
        have hconv := (convexOn_rpow (hq1 n)).2
          (Set.mem_Ici.2 (norm_nonneg (f n (z₁ + δ • w))))
          (Set.mem_Ici.2 (norm_nonneg (f n (z₁ - δ • w))))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hr1 : (δ * ‖f n w‖) ^ q n ≤
            (1 / 2 : ℝ) * ‖f n (z₁ + δ • w)‖ ^ q n + (1 / 2 : ℝ) * ‖f n (z₁ - δ • w)‖ ^ q n :=
          (Real.rpow_le_rpow (by positivity) hnorm_le (hq_pos n).le).trans
            (by simpa [smul_eq_mul] using hconv)
        rw [Real.mul_rpow hδ_pos.le (norm_nonneg _)] at hr1
        have hδ_inv : ‖f n w‖ ^ q n ≤ δ⁻¹ ^ q n *
            ((1 / 2 : ℝ) * ‖f n (z₁ + δ • w)‖ ^ q n + (1 / 2 : ℝ) * ‖f n (z₁ - δ • w)‖ ^ q n) := by
          rw [Real.inv_rpow hδ_pos.le, inv_mul_eq_div,
            le_div_iff₀' (Real.rpow_pos_of_pos hδ_pos (q n))]
          exact hr1
        refine hδ_inv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have hδ1 : 1 ≤ δ⁻¹ := by rw [one_le_inv₀ hδ_pos]; dsimp only [δ]; linarith
        exact Real.rpow_le_rpow_of_exponent_le hδ1 (hq_le n)
      calc ∑ n ∈ J, ‖∑ k ∈ K, B n k‖ ^ q n
          = ∑ n ∈ J, ‖f n w‖ ^ q n := Finset.sum_congr rfl fun n _ ↦ by rw [hfn_w n]
        _ ≤ ∑ n ∈ J, δ⁻¹ ^ Q *
              ((1 / 2 : ℝ) * ‖f n (z₁ + δ • w)‖ ^ q n + (1 / 2 : ℝ) * ‖f n (z₁ - δ • w)‖ ^ q n) :=
            Finset.sum_le_sum fun n _ ↦ hterm n
        _ = δ⁻¹ ^ Q *
              ((1 / 2 : ℝ) * (∑ n ∈ J, ‖f n (z₁ + δ • w)‖ ^ q n) +
                (1 / 2 : ℝ) * ∑ n ∈ J, ‖f n (z₁ - δ • w)‖ ^ q n) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ δ⁻¹ ^ Q * ((1 / 2 : ℝ) * (m₀ + 1 : ℝ) + (1 / 2 : ℝ) * (m₀ + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (hr_sub hp_dist J) (by positivity))
              (mul_le_mul_of_nonneg_left (hr_sub hm_dist J) (by positivity))) (by positivity)
        _ = δ⁻¹ ^ Q * (m₀ + 1 : ℝ) := by ring
    have hsum_K : Summable fun n ↦ ‖∑ k ∈ K, B n k‖ ^ q n :=
      summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hfin_J
    exact ⟨hsum_K, le_of_tendsto hsum_K.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun m ↦ hfin_J (Finset.range m))⟩
  exact ⟨fun K ↦ (hK_bound K).1, δ⁻¹ ^ Q * (m₀ + 1 : ℝ),
    Set.forall_mem_range.2 fun K ↦ (hK_bound K).2⟩

end SharedHelpers

/-! ### Section 2: Grosse-Erdmann matrix characterizations on `ℓ_∞(p)` -/

section GrosseErdmannLInfty

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_matrixTransform_le_tsum_rpow_inv {A : ℕ → ℕ → 𝕜} {p : ℕ → ℝ}
    {N : ℕ} (hsum : ∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k))
    {x : ℕ → 𝕜} (hx : ∀ k, ‖x k‖ ≤ (N : ℝ) ^ (1 / p k)) (n : ℕ) :
    ‖matrixTransform A x n‖ ≤ ∑' k, ‖A n k‖ * (N : ℝ) ^ (1 / p k) := by
  have hterm : Summable fun k ↦ ‖A n k * x k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)) (hsum n)
  rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (Summable.of_norm hterm)]
  exact (norm_tsum_le_tsum_norm hterm).trans (hterm.tsum_le_tsum (fun k ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)) (hsum n))

/-- **Grosse-Erdmann characterization of `(ℓ_∞(p), ℓ_∞(q))`**: for `p_k > 0` and
`0 < q_n ≤ Q < ∞`, `A ∈ (ℓ_∞(p), ℓ_∞(q))` iff for every integer `N ≥ 2`, every row satisfies
`∑_k ‖A n k‖ N^{1 / p_k} < ∞` and `sup_n (∑_k ‖A n k‖ N^{1 / p_k})^{q_n} < ∞`. -/
theorem memMatrixClass_maddoxLInfty_maddoxLInfty_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemMaddoxLInfty q y} ↔
      ∀ N : ℕ, 2 ≤ N → (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ∧
        BddAbove (Set.range fun n ↦ (∑' k, ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ^ q n) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  constructor
  · intro hA N hN
    have hA' := memMatrixClass_iff.1 hA
    have hsum (n : ℕ) : Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k) :=
      (mem_maddoxDualInfty_iff.1 (betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸ hA'.1 n)) N hN
    refine ⟨hsum, ?_⟩
    let cN : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
    let b : ℕ → ℕ → 𝕜 := fun n k ↦ A n k * cN k
    have hb_norm (n k : ℕ) : ‖b n k‖ = ‖A n k‖ * (N : ℝ) ^ (1 / p k) := by
      dsimp only [b, cN]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    have hb_sum (n : ℕ) : Summable fun k ↦ ‖b n k‖ := by
      simpa only [hb_norm] using hsum n
    have hbd := exists_row_l1_rpow_bound_of_lp_bound hb_sum hq_pos (fun n ↦ hQ ⟨n, rfl⟩)
      fun z hz ↦ by
        let x : ℕ → 𝕜 := fun k ↦ cN k * z k
        have hx : x ∈ {y | MemMaddoxLInfty p y} := by
          rw [Set.mem_ofPred_eq, mem_maddoxLInfty_rpow_iff hp]
          refine ⟨N, hN, fun k ↦ ?_⟩
          dsimp only [x, cN]
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
          exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg N) _)
            ((lp.norm_apply_le_norm ENNReal.top_ne_zero z k).trans hz)
        obtain ⟨M, hM⟩ := (memMaddoxLInfty_def q _).1 (hA'.2 x hx)
        refine ⟨M, Set.forall_mem_range.2 fun n ↦ ?_⟩
        have hrow : Summable fun k ↦ A n k * x k :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
            have heq : A n k * x k = b n k * z k := by dsimp only [b, x]; ring
            rw [heq, norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              ((lp.norm_apply_le_norm ENNReal.top_ne_zero z k).trans hz)) (hb_sum n))
        have hfn : ∑' k, b n k * z k = matrixTransform A x n := by
          rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hrow]
          exact tsum_congr fun k ↦ by dsimp only [b, x]; ring
        rw [hfn]; exact hM ⟨n, rfl⟩
    simpa only [hb_norm] using hbd
  · intro h
    refine memMatrixClass_iff.2 ⟨fun n ↦ betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸
      (mem_maddoxDualInfty_iff.2 fun N hN ↦ (h N hN).1 n), fun x hx ↦ ?_⟩
    obtain ⟨N, hN, hxN⟩ := (mem_maddoxLInfty_rpow_iff hp x).1 hx
    obtain ⟨hsum, M, hM⟩ := h N hN
    refine (memMaddoxLInfty_def q _).2 ⟨M, Set.forall_mem_range.2 fun n ↦ ?_⟩
    exact (Real.rpow_le_rpow (norm_nonneg _)
      (norm_matrixTransform_le_tsum_rpow_inv hsum hxN n) (hq_pos n).le).trans (hM ⟨n, rfl⟩)

/-- **Grosse-Erdmann characterization of `(ℓ_∞(p), c₀(q))`**: for `p_k > 0` and
`0 < q_n ≤ Q < ∞`, `A ∈ (ℓ_∞(p), c₀(q))` iff for every integer `N ≥ 2`, every row satisfies
`∑_k ‖A n k‖ N^{1 / p_k} < ∞` and `lim_{n → ∞} (∑_k ‖A n k‖ N^{1 / p_k})^{q_n} = 0`. -/
theorem memMatrixClass_maddoxLInfty_maddoxC0_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemMaddoxC0 q y} ↔
      ∀ N : ℕ, 2 ≤ N → (∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ∧
        Tendsto (fun n ↦ (∑' k, ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ^ q n) atTop (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  constructor
  · intro hA N hN
    have hA' := memMatrixClass_iff.1 hA
    have hsum (n : ℕ) : Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k) :=
      (mem_maddoxDualInfty_iff.1 (betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸ hA'.1 n)) N hN
    refine ⟨hsum, Metric.tendsto_atTop.2 fun η hη ↦ ?_⟩
    let b : ℕ → ℕ → ℝ := fun n k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k)
    have hb_nonneg (n k : ℕ) : 0 ≤ b n k := by positivity
    have hcol (k : ℕ) : Tendsto (fun n ↦ b n k ^ q n) atTop (𝓝 0) := by
      let x : ℕ → 𝕜 := fun j ↦ if j = k then (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜) else 0
      have hx : x ∈ {y | MemMaddoxLInfty p y} := by
        rw [Set.mem_ofPred_eq, mem_maddoxLInfty_rpow_iff hp]
        refine ⟨N, hN, fun j ↦ ?_⟩
        dsimp only [x]; split_ifs with hjk
        · subst hjk; rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
        · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hAx := (memMaddoxC0_def q _).1 (hA'.2 x hx)
      refine hAx.congr fun n ↦ ?_
      have hrow : matrixTransform A x n = A n k * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜) := by
        rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (summable_of_ne_finset_zero
          (s := {k}) fun j hj ↦ by simp [x, Finset.mem_singleton.not.1 hj]),
          tsum_eq_single k (fun j hj ↦ by simp [x, hj])]
        simp [x]
      rw [hrow, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    have hpref_zero (K : ℕ) :
        Tendsto (fun n ↦ (∑ k ∈ Finset.range K, b n k) ^ q n) atTop (𝓝 0) := by
      induction K with
      | zero =>
        simp [Real.zero_rpow (hq_pos _).ne']
      | succ K ih =>
        let C : ℝ := max 1 (2 ^ (Q - 1))
        refine squeeze_zero (fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hb_nonneg _ _) _)
          (fun n ↦ ?_) (by simpa using (ih.add (hcol K)).const_mul C)
        have hnorm := norm_add_rpow_le_const (∑ k ∈ Finset.range K, b n k) (b n K)
          (hq_pos n) (hQ ⟨n, rfl⟩)
        rw [Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ hb_nonneg _ _)
            (hb_nonneg n K)), Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hb_nonneg _ _),
          Real.norm_of_nonneg (hb_nonneg n K)] at hnorm
        rw [Finset.sum_range_succ]
        exact hnorm
    by_contra! hnot
    obtain ⟨ε, hε_pos, hε_lt⟩ := exists_between (lt_min hη zero_lt_one)
    have hinf : ∀ M : ℕ, ∃ n ≥ M, ε ≤ (∑' k, b n k) ^ q n := by
      intro M
      obtain ⟨n, hnM, hnge⟩ := hnot M
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)] at hnge
      exact ⟨n, hnM, (hε_lt.trans_le (min_le_left _ _)).le.trans hnge⟩
    have hstep : ∀ p_pair : ℕ × ℕ,
        ∃ next : ℕ × ℕ, p_pair.1 < next.1 ∧ p_pair.2 < next.2 ∧
          ε ≤ (∑' k, b next.1 k) ^ q next.1 ∧
          ∑ k ∈ Finset.range p_pair.2, b next.1 k < (1 / 5 : ℝ) * ε ^ (1 / q next.1) ∧
          ∑' k, b next.1 (k + next.2) < (1 / 5 : ℝ) * ε ^ (1 / q next.1) := by
      rintro ⟨n_prev, K_prev⟩
      have hpos_eps : 0 < (5 : ℝ) ^ (-Q) * ε := by positivity
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1
        ((hpref_zero K_prev).eventually (gt_mem_nhds hpos_eps))
      obtain ⟨n, hn_ge, hε_n⟩ := hinf (max (n_prev + 1) M₁)
      have hn_gt : n_prev < n := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hn_ge)
      have hpref_lt : (∑ k ∈ Finset.range K_prev, b n k) ^ q n < (5 : ℝ) ^ (-Q) * ε :=
        hM₁ n ((le_max_right _ _).trans hn_ge)
      have hpref_small : ∑ k ∈ Finset.range K_prev, b n k < (1 / 5 : ℝ) * ε ^ (1 / q n) := by
        have hqn : 0 < q n := hq_pos n
        have hqnQ : q n ≤ Q := hQ ⟨n, rfl⟩
        have hr1 := Real.rpow_lt_rpow (Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ hb_nonneg _ _) _) hpref_lt (one_div_pos.2 hqn)
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ hb_nonneg _ _),
          mul_one_div_cancel hqn.ne', Real.rpow_one,
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hε_pos.le,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)] at hr1
        have h5 : (5 : ℝ) ^ (-Q * (1 / q n)) ≤ (1 / 5 : ℝ) := by
          rw [show (1 / 5 : ℝ) = (5 : ℝ) ^ (-1 : ℝ) by norm_num]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) ?_
          have h1 : 1 ≤ Q * (q n)⁻¹ := by simpa only [div_eq_mul_inv] using (one_le_div hqn).2 hqnQ
          have h2 : 1 ≤ Q * (1 / q n) := by rw [one_div]; exact h1
          linarith
        exact hr1.trans_le (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hε_pos.le _))
      have htail_pos : 0 < (1 / 5 : ℝ) * ε ^ (1 / q n) := by positivity
      obtain ⟨K_raw, hK_raw⟩ := ((tendsto_sum_nat_add fun k ↦ b n k).eventually
        (gt_mem_nhds htail_pos)).exists
      let K : ℕ := max (K_prev + 1) K_raw
      have hK_gt : K_prev < K := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have htail_le : ∑' k, b n (k + K) ≤ ∑' k, b n (k + K_raw) := by
        have h1 := (hsum n).sum_add_tsum_nat_add K
        have h2 := (hsum n).sum_add_tsum_nat_add K_raw
        have hpref_mono : ∑ k ∈ Finset.range K_raw, b n k ≤ ∑ k ∈ Finset.range K, b n k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
            fun _ _ _ ↦ hb_nonneg _ _
        linarith
      exact ⟨(n, K), hn_gt, hK_gt, hε_n, hpref_small, htail_le.trans_lt hK_raw⟩
    choose next hnext using hstep
    let seq : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ p_prev ↦ next p_prev
    have hseq_step (j : ℕ) :
        (seq j).1 < (seq (j + 1)).1 ∧ (seq j).2 < (seq (j + 1)).2 ∧
        ε ≤ (∑' k, b (seq (j + 1)).1 k) ^ q (seq (j + 1)).1 ∧
        ∑ k ∈ Finset.range (seq j).2, b (seq (j + 1)).1 k <
          (1 / 5 : ℝ) * ε ^ (1 / q (seq (j + 1)).1) ∧
        ∑' k, b (seq (j + 1)).1 (k + (seq (j + 1)).2) <
          (1 / 5 : ℝ) * ε ^ (1 / q (seq (j + 1)).1) :=
      hnext (seq j)
    have hK_mono : StrictMono (fun j ↦ (seq j).2) :=
      strictMono_nat_of_lt_succ fun j ↦ (hseq_step j).2.1
    have hn_mono : StrictMono (fun j ↦ (seq j).1) :=
      strictMono_nat_of_lt_succ fun j ↦ (hseq_step j).1
    classical
    let z : ℕ → 𝕜 := fun k ↦
      if h : ∃ j : ℕ, (seq j).2 ≤ k ∧ k < (seq (j + 1)).2 then
        let j := Classical.choose h
        let n := (seq (j + 1)).1
        conj (A n k) / (‖A n k‖ : 𝕜)
      else 0
    have hz_norm (k : ℕ) : ‖z k‖ ≤ 1 := by
      dsimp only [z]; split_ifs
      · exact norm_phase_le_one _
      · simp
    let x : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜) * z k
    have hx : x ∈ {y | MemMaddoxLInfty p y} := by
      rw [Set.mem_ofPred_eq, mem_maddoxLInfty_rpow_iff hp]
      refine ⟨N, hN, fun k ↦ ?_⟩
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg N) _) (hz_norm k)
    have hAx := (memMaddoxC0_def q _).1 (hA'.2 x hx)
    have hlow (j : ℕ) : (5 : ℝ) ^ (-Q) * ε ≤ ‖matrixTransform A x (seq (j + 1)).1‖ ^
        q (seq (j + 1)).1 := by
      let n := (seq (j + 1)).1
      let K₁ := (seq j).2
      let K₂ := (seq (j + 1)).2
      have hK12 : K₁ ≤ K₂ := (hseq_step j).2.1.le
      have hAx_sum : Summable fun k ↦ A n k * x k :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [norm_mul, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), ← mul_assoc]
          exact mul_le_of_le_one_right (by positivity) (hz_norm k)) (hsum n))
      have hsplit : matrixTransform A x n =
          (∑ k ∈ Finset.range K₁, A n k * x k) +
            (∑ k ∈ Finset.Ico K₁ K₂, A n k * x k) +
            ∑' k, A n (k + K₂) * x (k + K₂) := by
        rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hAx_sum,
          ← hAx_sum.sum_add_tsum_nat_add K₂,
          ← Finset.sum_range_add_sum_Ico _ hK12]
      have hmid_eq : ∑ k ∈ Finset.Ico K₁ K₂, A n k * x k =
          ((∑ k ∈ Finset.Ico K₁ K₂, b n k : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hex : ∃ j', (seq j').2 ≤ k ∧ k < (seq (j' + 1)).2 := ⟨j, hk.1, hk.2⟩
        have hj'_eq : Classical.choose hex = j := by
          have hspec := Classical.choose_spec hex
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle := hK_mono.monotone (Nat.succ_le_of_lt hlt)
            linarith [hspec.2]
          · have hle := hK_mono.monotone (Nat.succ_le_of_lt hgt)
            linarith [hspec.1]
        have hzk : z k = conj (A n k) / (‖A n k‖ : 𝕜) := by
          dsimp only [z]
          rw [dite_eq_left hex]
          simp only [hj'_eq, n]
        calc A n k * x k = A n k * ((((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜) * z k) := rfl
          _ = (A n k * (conj (A n k) / (‖A n k‖ : 𝕜))) * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜) := by
              rw [hzk]; ring
          _ = (((‖A n k‖ * (N : ℝ) ^ (1 / p k) : ℝ)) : 𝕜) := by
              rw [mul_phase_eq_norm, RCLike.ofReal_mul]
      have htot_ge : ε ^ (1 / q n) ≤ ∑' k, b n k := by
        have hr := Real.rpow_le_rpow hε_pos.le (hseq_step j).2.2.1 (one_div_pos.2 (hq_pos n)).le
        rwa [← Real.rpow_mul (tsum_nonneg fun _ ↦ hb_nonneg _ _),
          mul_one_div_cancel (hq_pos n).ne', Real.rpow_one] at hr
      have htot_split : ∑' k, b n k =
          (∑ k ∈ Finset.range K₁, b n k) + (∑ k ∈ Finset.Ico K₁ K₂, b n k) +
            ∑' k, b n (k + K₂) := by
        rw [← (hsum n).sum_add_tsum_nat_add K₂, ← Finset.sum_range_add_sum_Ico _ hK12]
      have hmid_gt : (3 / 5 : ℝ) * ε ^ (1 / q n) < ∑ k ∈ Finset.Ico K₁ K₂, b n k := by
        linarith [(hseq_step j).2.2.2.1, (hseq_step j).2.2.2.2]
      have hhead_le : ‖∑ k ∈ Finset.range K₁, A n k * x k‖ ≤ ∑ k ∈ Finset.range K₁, b n k :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), ← mul_assoc]
          exact mul_le_of_le_one_right (by positivity) (hz_norm k))
      have htail_le : ‖∑' k, A n (k + K₂) * x (k + K₂)‖ ≤ ∑' k, b n (k + K₂) :=
        (norm_tsum_le_tsum_norm (hAx_sum.norm.comp_injective (add_left_injective K₂))).trans
          (((hAx_sum.norm).comp_injective (add_left_injective K₂)).tsum_le_tsum (fun k ↦ by
            rw [norm_mul, norm_mul, RCLike.norm_ofReal,
              abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), ← mul_assoc]
            exact mul_le_of_le_one_right (by positivity) (hz_norm (k + K₂)))
            ((hsum n).comp_injective (add_left_injective K₂)))
      have hnorm_gt : (1 / 5 : ℝ) * ε ^ (1 / q n) < ‖matrixTransform A x n‖ := by
        have hmid_norm : ‖∑ k ∈ Finset.Ico K₁ K₂, A n k * x k‖ =
            ∑ k ∈ Finset.Ico K₁ K₂, b n k := by
          rw [hmid_eq, RCLike.norm_ofReal,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hb_nonneg _ _)]
        have htri1 : ‖∑ k ∈ Finset.Ico K₁ K₂, A n k * x k‖ ≤
            ‖(∑ k ∈ Finset.range K₁, A n k * x k) + ∑ k ∈ Finset.Ico K₁ K₂, A n k * x k‖ +
              ‖∑ k ∈ Finset.range K₁, A n k * x k‖ := by
          have := norm_add_le
            ((∑ k ∈ Finset.range K₁, A n k * x k) + ∑ k ∈ Finset.Ico K₁ K₂, A n k * x k)
            (-(∑ k ∈ Finset.range K₁, A n k * x k))
          simpa using this
        have htri2 :
            ‖(∑ k ∈ Finset.range K₁, A n k * x k) + ∑ k ∈ Finset.Ico K₁ K₂, A n k * x k‖ ≤
              ‖matrixTransform A x n‖ + ‖∑' k, A n (k + K₂) * x (k + K₂)‖ := by
          rw [hsplit]
          have := norm_add_le
            ((∑ k ∈ Finset.range K₁, A n k * x k) + (∑ k ∈ Finset.Ico K₁ K₂, A n k * x k) +
              ∑' k, A n (k + K₂) * x (k + K₂))
            (-(∑' k, A n (k + K₂) * x (k + K₂)))
          simpa using this
        linarith [(hseq_step j).2.2.2.1, (hseq_step j).2.2.2.2]
      have hr := Real.rpow_le_rpow (by positivity) hnorm_gt.le (hq_pos n).le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hε_pos.le _),
        ← Real.rpow_mul hε_pos.le, one_div_mul_cancel (hq_pos n).ne', Real.rpow_one,
        one_div, Real.inv_rpow (by norm_num)] at hr
      have h5Q : (5 : ℝ) ^ (-Q) ≤ ((5 : ℝ) ^ q n)⁻¹ := by
        rw [← Real.rpow_neg (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hQ ⟨n, rfl⟩))
      exact (mul_le_mul_of_nonneg_right h5Q hε_pos.le).trans hr
    have hn1_mono : StrictMono (fun j : ℕ ↦ (seq (j + 1)).1) :=
      strictMono_nat_of_lt_succ fun j ↦ hn_mono (Nat.lt_succ_self (j + 1))
    have hcomp := hAx.comp hn1_mono.tendsto_atTop
    have hlim_ge := ge_of_tendsto hcomp (Eventually.of_forall hlow)
    linarith [show (0 : ℝ) < (5 : ℝ) ^ (-Q) * ε by positivity]
  · intro h
    refine memMatrixClass_iff.2 ⟨fun n ↦ betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸
      (mem_maddoxDualInfty_iff.2 fun N hN ↦ (h N hN).1 n), fun x hx ↦ ?_⟩
    obtain ⟨N, hN, hxN⟩ := (mem_maddoxLInfty_rpow_iff hp x).1 hx
    obtain ⟨hsum, htend⟩ := h N hN
    rw [Set.mem_ofPred_eq, memMaddoxC0_def]
    refine squeeze_zero (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_) htend
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_matrixTransform_le_tsum_rpow_inv hsum hxN n) (hq_pos n).le

private lemma exists_colLim_tsum_tendsto_zero_of_lInfty_c {B : ℕ → ℕ → 𝕜}
    (hB_sum : ∀ n, Summable fun k ↦ ‖B n k‖)
    (hB_conv : ∀ z : ℕ → 𝕜, MemLInftySeq z → MemConvergentSeq (matrixTransform B z)) :
    ∃ β : ℕ → 𝕜, Summable (fun k ↦ ‖β k‖) ∧
      Tendsto (fun n ↦ ∑' k, ‖B n k - β k‖) atTop (𝓝 0) := by
  have hcol_ex (k : ℕ) : ∃ l : 𝕜, Tendsto (fun n ↦ B n k) atTop (𝓝 l) := by
    let e : ℕ → 𝕜 := fun j ↦ if j = k then 1 else 0
    have he : MemLInftySeq e := (memLInftySeq_def _).2
      ⟨1, Set.forall_mem_range.2 fun j ↦ by dsimp only [e]; split_ifs <;> simp⟩
    obtain ⟨l, hl⟩ := (memConvergentSeq_def _).1 (hB_conv e he)
    refine ⟨l, hl.congr fun n ↦ ?_⟩
    rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (summable_of_ne_finset_zero
      (s := {k}) fun j hj ↦ by simp [e, Finset.mem_singleton.not.1 hj]),
      tsum_eq_single k (fun j hj ↦ by simp [e, hj])]
    simp [e]
  choose β hβ_lim using hcol_ex
  have hB_bdd : BddAbove (Set.range fun n ↦ (∑' k, ‖B n k‖) ^ (1 : ℝ)) :=
    exists_row_l1_rpow_bound_of_lp_bound hB_sum (fun _ ↦ zero_lt_one) (Q := 1) (fun _ ↦ le_rfl)
      fun z hz ↦ by
        have hz_mem : MemLInftySeq fun k ↦ z k := (memLInftySeq_def _).2
          ⟨1, Set.forall_mem_range.2 fun k ↦
            (lp.norm_apply_le_norm ENNReal.top_ne_zero z k).trans hz⟩
        obtain ⟨M, hM⟩ := (memLInftySeq_def _).1 (hB_conv _ hz_mem).memLInftySeq
        refine ⟨M, Set.forall_mem_range.2 fun n ↦ ?_⟩
        have hrow : Summable fun k ↦ B n k * z k :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              ((lp.norm_apply_le_norm ENNReal.top_ne_zero z k).trans hz)) (hB_sum n))
        have hmt : matrixTransform B (fun k ↦ z k) n = ∑' k, B n k * z k := by
          rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hrow]
        simpa only [Real.rpow_one, ← hmt] using hM ⟨n, rfl⟩
  obtain ⟨M, hM⟩ := hB_bdd
  have hβ_sum : Summable fun k ↦ ‖β k‖ := by
    refine summable_of_sum_le (c := M) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    refine le_of_tendsto (tendsto_finsetSum s fun k _ ↦ (hβ_lim k).norm)
      (Eventually.of_forall fun n ↦ ?_)
    have hMn : ∑' k, ‖B n k‖ ≤ M := by simpa only [Real.rpow_one] using hM ⟨n, rfl⟩
    exact ((hB_sum n).sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans hMn
  refine ⟨β, hβ_sum, ?_⟩
  let D : ℕ → ℕ → 𝕜 := fun n k ↦ B n k - β k
  have hD_sum (n : ℕ) : Summable fun k ↦ ‖D n k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_le _ _)
      ((hB_sum n).add hβ_sum)
  have hD_pref (K : ℕ) : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, ‖D n k‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range K) fun k _ ↦
      tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 (hβ_lim k))
  have hD_conv (z : ℕ → 𝕜) (hz : MemLInftySeq z) : MemConvergentSeq (matrixTransform D z) := by
    obtain ⟨C, hC⟩ := (memLInftySeq_def z).1 hz
    let C' : ℝ := max 0 C
    have hBz (n : ℕ) : Summable fun k ↦ B n k * z k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hC ⟨k, rfl⟩).trans (le_max_right 0 C)) (norm_nonneg _))
        ((hB_sum n).mul_right C'))
    have hβz : Summable fun k ↦ β k * z k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hC ⟨k, rfl⟩).trans (le_max_right 0 C)) (norm_nonneg _))
        (hβ_sum.mul_right C'))
    obtain ⟨l, hl⟩ := (memConvergentSeq_def _).1 (hB_conv z hz)
    refine (memConvergentSeq_def _).2 ⟨l - ∑' k, β k * z k, (hl.sub tendsto_const_nhds).congr
      fun n ↦ ?_⟩
    have hDz : Summable fun k ↦ D n k * z k :=
      ((hBz n).sub hβz).congr fun k ↦ by dsimp only [D]; ring
    rw [matrixTransform_apply, matrixTransform_apply,
      seriesLim_eq_tsum_of_summable (hBz n), seriesLim_eq_tsum_of_summable hDz,
      ← (hBz n).tsum_sub hβz]
    exact tsum_congr fun k ↦ by dsimp only [D]; ring
  rw [Metric.tendsto_atTop]
  by_contra! hnot
  obtain ⟨ε, hε_pos, hnot⟩ := hnot
  have hinf : ∀ m : ℕ, ∃ n ≥ m, ε ≤ ∑' k, ‖D n k‖ := fun m ↦ by
    obtain ⟨n, hnm, hnge⟩ := hnot m
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at hnge
    exact ⟨n, hnm, hnge⟩
  have hstep : ∀ p_pair : ℕ × ℕ,
      ∃ next : ℕ × ℕ, p_pair.1 < next.1 ∧ p_pair.2 < next.2 ∧
        ε ≤ ∑' k, ‖D next.1 k‖ ∧
        ∑ k ∈ Finset.range p_pair.2, ‖D next.1 k‖ < (1 / 5 : ℝ) * ε ∧
        ∑' k, ‖D next.1 (k + next.2)‖ < (1 / 5 : ℝ) * ε := by
    rintro ⟨n_prev, K_prev⟩
    have hsmall_pos : 0 < (1 / 5 : ℝ) * ε := by positivity
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1
      ((hD_pref K_prev).eventually (gt_mem_nhds hsmall_pos))
    obtain ⟨n, hn_ge, hε_n⟩ := hinf (max (n_prev + 1) M₁)
    have hn_gt : n_prev < n := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hn_ge)
    have hpref_small : ∑ k ∈ Finset.range K_prev, ‖D n k‖ < (1 / 5 : ℝ) * ε :=
      hM₁ n ((le_max_right _ _).trans hn_ge)
    obtain ⟨K_raw, hK_raw⟩ := ((tendsto_sum_nat_add fun k ↦ ‖D n k‖).eventually
      (gt_mem_nhds hsmall_pos)).exists
    let K : ℕ := max (K_prev + 1) K_raw
    have hK_gt : K_prev < K := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have htail_le : ∑' k, ‖D n (k + K)‖ ≤ ∑' k, ‖D n (k + K_raw)‖ := by
      have h1 := (hD_sum n).sum_add_tsum_nat_add K
      have h2 := (hD_sum n).sum_add_tsum_nat_add K_raw
      have hpref_mono : ∑ k ∈ Finset.range K_raw, ‖D n k‖ ≤ ∑ k ∈ Finset.range K, ‖D n k‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
          fun _ _ _ ↦ norm_nonneg _
      linarith
    exact ⟨(n, K), hn_gt, hK_gt, hε_n, hpref_small, htail_le.trans_lt hK_raw⟩
  choose next hnext using hstep
  let seq : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ p_prev ↦ next p_prev
  have hseq_step (j : ℕ) :
      (seq j).1 < (seq (j + 1)).1 ∧ (seq j).2 < (seq (j + 1)).2 ∧
      ε ≤ ∑' k, ‖D (seq (j + 1)).1 k‖ ∧
      ∑ k ∈ Finset.range (seq j).2, ‖D (seq (j + 1)).1 k‖ < (1 / 5 : ℝ) * ε ∧
      ∑' k, ‖D (seq (j + 1)).1 (k + (seq (j + 1)).2)‖ < (1 / 5 : ℝ) * ε :=
    hnext (seq j)
  have hK_mono : StrictMono (fun j ↦ (seq j).2) :=
    strictMono_nat_of_lt_succ fun j ↦ (hseq_step j).2.1
  have hn_mono : StrictMono (fun j ↦ (seq j).1) :=
    strictMono_nat_of_lt_succ fun j ↦ (hseq_step j).1
  classical
  let z : ℕ → 𝕜 := fun k ↦
    if h : ∃ j : ℕ, (seq j).2 ≤ k ∧ k < (seq (j + 1)).2 then
      let j := Classical.choose h
      let n := (seq (j + 1)).1
      (((-1 : ℝ) ^ j : ℝ) : 𝕜) * (conj (D n k) / (‖D n k‖ : 𝕜))
    else 0
  have hz_norm (k : ℕ) : ‖z k‖ ≤ 1 := by
    dsimp only [z]; split_ifs
    · rw [norm_mul, RCLike.norm_ofReal, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact norm_phase_le_one _
    · simp
  have hz_mem : MemLInftySeq z := (memLInftySeq_def z).2 ⟨1, Set.forall_mem_range.2 hz_norm⟩
  obtain ⟨l, hl⟩ := (memConvergentSeq_def _).1 (hD_conv z hz_mem)
  have hre_bound (j : ℕ) :
      |RCLike.re (matrixTransform D z (seq (j + 1)).1) -
        (-1 : ℝ) ^ j * ∑ k ∈ Finset.Ico (seq j).2 (seq (j + 1)).2, ‖D (seq (j + 1)).1 k‖| <
          (2 / 5 : ℝ) * ε := by
    let n := (seq (j + 1)).1
    let K₁ := (seq j).2
    let K₂ := (seq (j + 1)).2
    have hK12 : K₁ ≤ K₂ := (hseq_step j).2.1.le
    have hDz_sum : Summable fun k ↦ D n k * z k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hz_norm k)) (hD_sum n))
    have hsplit : matrixTransform D z n =
        (∑ k ∈ Finset.range K₁, D n k * z k) +
          (∑ k ∈ Finset.Ico K₁ K₂, D n k * z k) +
          ∑' k, D n (k + K₂) * z (k + K₂) := by
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hDz_sum,
        ← hDz_sum.sum_add_tsum_nat_add K₂, ← Finset.sum_range_add_sum_Ico _ hK12]
    have hmid_eq : ∑ k ∈ Finset.Ico K₁ K₂, D n k * z k =
        (((-1 : ℝ) ^ j * ∑ k ∈ Finset.Ico K₁ K₂, ‖D n k‖ : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_mul, RCLike.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hex : ∃ j', (seq j').2 ≤ k ∧ k < (seq (j' + 1)).2 := ⟨j, hk.1, hk.2⟩
      have hj'_eq : Classical.choose hex = j := by
        have hspec := Classical.choose_spec hex
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := hK_mono.monotone (Nat.succ_le_of_lt hlt)
          linarith [hspec.2]
        · have hle := hK_mono.monotone (Nat.succ_le_of_lt hgt)
          linarith [hspec.1]
      have hzk : z k = (((-1 : ℝ) ^ j : ℝ) : 𝕜) * (conj (D n k) / (‖D n k‖ : 𝕜)) := by
        dsimp only [z]; rw [dite_eq_left hex]; simp only [hj'_eq, n]
      calc D n k * z k = (((-1 : ℝ) ^ j : ℝ) : 𝕜) * (D n k * (conj (D n k) / (‖D n k‖ : 𝕜))) := by
            rw [hzk]; ring
        _ = (((-1 : ℝ) ^ j : ℝ) : 𝕜) * (‖D n k‖ : 𝕜) := by rw [mul_phase_eq_norm]
    have hhead_le : ‖∑ k ∈ Finset.range K₁, D n k * z k‖ ≤ ∑ k ∈ Finset.range K₁, ‖D n k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hz_norm k))
    have htail_le : ‖∑' k, D n (k + K₂) * z (k + K₂)‖ ≤ ∑' k, ‖D n (k + K₂)‖ :=
      (norm_tsum_le_tsum_norm (hDz_sum.norm.comp_injective (add_left_injective K₂))).trans
        (((hDz_sum.norm).comp_injective (add_left_injective K₂)).tsum_le_tsum (fun k ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hz_norm (k + K₂)))
          ((hD_sum n).comp_injective (add_left_injective K₂)))
    have hdiff : matrixTransform D z n -
        (((-1 : ℝ) ^ j * ∑ k ∈ Finset.Ico K₁ K₂, ‖D n k‖ : ℝ) : 𝕜) =
        (∑ k ∈ Finset.range K₁, D n k * z k) + ∑' k, D n (k + K₂) * z (k + K₂) := by
      rw [hsplit, hmid_eq]; ring
    have hnorm_lt : ‖matrixTransform D z n -
        (((-1 : ℝ) ^ j * ∑ k ∈ Finset.Ico K₁ K₂, ‖D n k‖ : ℝ) : 𝕜)‖ < (2 / 5 : ℝ) * ε := by
      rw [hdiff]
      have htri := norm_add_le (∑ k ∈ Finset.range K₁, D n k * z k)
        (∑' k, D n (k + K₂) * z (k + K₂))
      linarith [(hseq_step j).2.2.2.1, (hseq_step j).2.2.2.2]
    have hre_eq : RCLike.re (matrixTransform D z n -
        (((-1 : ℝ) ^ j * ∑ k ∈ Finset.Ico K₁ K₂, ‖D n k‖ : ℝ) : 𝕜)) =
        RCLike.re (matrixTransform D z n) -
          (-1 : ℝ) ^ j * ∑ k ∈ Finset.Ico K₁ K₂, ‖D n k‖ := by
      rw [map_sub, RCLike.ofReal_re]
    rw [← hre_eq]
    exact (RCLike.abs_re_le_norm _).trans_lt hnorm_lt
  have hmid_gt (j : ℕ) :
      (3 / 5 : ℝ) * ε < ∑ k ∈ Finset.Ico (seq j).2 (seq (j + 1)).2, ‖D (seq (j + 1)).1 k‖ := by
    have htot := (hD_sum (seq (j + 1)).1).sum_add_tsum_nat_add (seq (j + 1)).2
    rw [← Finset.sum_range_add_sum_Ico _ (hseq_step j).2.1.le] at htot
    linarith [(hseq_step j).2.2.1, (hseq_step j).2.2.2.1, (hseq_step j).2.2.2.2]
  have heven_mono : StrictMono (fun m : ℕ ↦ (seq (2 * m + 1)).1) :=
    strictMono_nat_of_lt_succ fun m ↦ hn_mono (show 2 * m + 1 < 2 * (m + 1) + 1 by omega)
  have hodd_mono : StrictMono (fun m : ℕ ↦ (seq (2 * m + 2)).1) :=
    strictMono_nat_of_lt_succ fun m ↦ hn_mono (show 2 * m + 2 < 2 * (m + 1) + 2 by omega)
  have hre_tend : Tendsto (fun n ↦ RCLike.re (matrixTransform D z n)) atTop (𝓝 (RCLike.re l)) :=
    (RCLike.reCLM.continuous.tendsto l).comp hl
  have hle_even : (1 / 5 : ℝ) * ε ≤ RCLike.re l :=
    ge_of_tendsto (hre_tend.comp heven_mono.tendsto_atTop) (Eventually.of_forall fun m ↦ by
      dsimp only [Function.comp_apply]
      have hb := (abs_lt.1 (hre_bound (2 * m))).1
      have hm := hmid_gt (2 * m)
      have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      rw [hpow, one_mul] at hb
      linarith)
  have hle_odd : RCLike.re l ≤ -(1 / 5 : ℝ) * ε :=
    le_of_tendsto (hre_tend.comp hodd_mono.tendsto_atTop) (Eventually.of_forall fun m ↦ by
      dsimp only [Function.comp_apply]
      have hb := (abs_lt.1 (hre_bound (2 * m + 1))).2
      have hm := hmid_gt (2 * m + 1)
      have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hpow, neg_one_mul] at hb
      linarith)
  linarith

private lemma memMatrixClass_scaled_lInfty_c {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q)) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemMaddoxC q y})
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ n, Summable fun k ↦ ‖A n k * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)‖) ∧
      ∀ z : ℕ → 𝕜, MemLInftySeq z →
        MemConvergentSeq
          (matrixTransform (fun n k ↦ A n k * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)) z) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hA' := memMatrixClass_iff.1 hA
  have hsum (n : ℕ) : Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k) :=
    (mem_maddoxDualInfty_iff.1 (betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸ hA'.1 n)) N hN
  let cN : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
  have hcN_norm (k : ℕ) : ‖cN k‖ = (N : ℝ) ^ (1 / p k) := by
    dsimp only [cN]; rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)]
  have hrow_norm (n : ℕ) : Summable fun k ↦ ‖A n k * cN k‖ := by
    refine (hsum n).congr fun k ↦ ?_
    rw [norm_mul, hcN_norm]
  refine ⟨hrow_norm, fun z hz ↦ ?_⟩
  obtain ⟨C, hC⟩ := (memLInftySeq_def z).1 hz
  let C' : ℝ := max 1 C
  have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_left 1 C)
  let z' : ℕ → 𝕜 := fun k ↦ ((C'⁻¹ : ℝ) : 𝕜) * z k
  have hz'_norm (k : ℕ) : ‖z' k‖ ≤ 1 := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hC'_pos.le),
      inv_mul_le_iff₀ hC'_pos, mul_one]
    exact (hC ⟨k, rfl⟩).trans (le_max_right 1 C)
  let x : ℕ → 𝕜 := fun k ↦ cN k * z' k
  have hx : x ∈ {y | MemMaddoxLInfty p y} := by
    rw [Set.mem_ofPred_eq, mem_maddoxLInfty_rpow_iff hp]
    refine ⟨N, hN, fun k ↦ ?_⟩
    rw [norm_mul, hcN_norm]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hNpos.le _) (hz'_norm k)
  obtain ⟨l, hl⟩ := (memConvergentSeq_def _).1 ((hA'.2 x hx).memConvergentSeq hq_pos hq_bdd)
  have hB_eq : matrixTransform (fun n k ↦ A n k * cN k) z =
      fun n ↦ (C' : 𝕜) * matrixTransform A x n := by
    ext n
    have hsum_z : Summable fun k ↦ (A n k * cN k) * z k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul, norm_mul, hcN_norm]
        exact mul_le_mul_of_nonneg_left ((hC ⟨k, rfl⟩).trans (le_max_right 1 C))
          (by positivity)) ((hsum n).mul_right C'))
    have hsum_x : Summable fun k ↦ A n k * x k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        dsimp only [x]
        rw [norm_mul, norm_mul, hcN_norm, ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (hz'_norm k)) (hsum n))
    rw [matrixTransform_apply, matrixTransform_apply,
      seriesLim_eq_tsum_of_summable hsum_z, seriesLim_eq_tsum_of_summable hsum_x,
      ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [x, z']
    have hC_cancel : (C' : 𝕜) * ((C'⁻¹ : ℝ) : 𝕜) = 1 := by
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hC'_pos.ne', RCLike.ofReal_one]
    calc (A n k * cN k) * z k = (A n k * cN k) * (1 * z k) := by ring
      _ = (A n k * cN k) * ((C' : 𝕜) * ((C'⁻¹ : ℝ) : 𝕜) * z k) := by rw [hC_cancel]
      _ = (C' : 𝕜) * (A n k * (cN k * (((C'⁻¹ : ℝ) : 𝕜) * z k))) := by ring
  rw [hB_eq, memConvergentSeq_def]
  exact ⟨(C' : 𝕜) * l, hl.const_mul (C' : 𝕜)⟩

/-- **Grosse-Erdmann characterization of `(ℓ_∞(p), c(q))`**: for `p_k > 0` and
`0 < q_n ≤ Q < ∞`, `A ∈ (ℓ_∞(p), c(q))` iff every row lies in `M_∞(p)` and there exists a
sequence `α : ℕ → 𝕜` such that `lim_{n → ∞} (∑_k ‖A n k - α k‖ N^{1 / p_k})^{q_n} = 0` for
every integer `N ≥ 2`. -/
theorem memMatrixClass_maddoxLInfty_maddoxC_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq_pos : ∀ n, 0 < q n) (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemMaddoxC q y} ↔
      (∀ N : ℕ, 2 ≤ N → ∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k)) ∧
      ∃ α : ℕ → 𝕜, ∀ N : ℕ, 2 ≤ N →
        (∀ n, Summable fun k ↦ ‖A n k - α k‖ * (N : ℝ) ^ (1 / p k)) ∧
        Tendsto (fun n ↦ (∑' k, ‖A n k - α k‖ * (N : ℝ) ^ (1 / p k)) ^ q n) atTop (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    have hsum (N : ℕ) (hN : 2 ≤ N) (n : ℕ) : Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k) :=
      (mem_maddoxDualInfty_iff.1 (betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸ hA'.1 n)) N hN
    have hsc₂ := memMatrixClass_scaled_lInfty_c hp hq_pos ⟨Q, hQ⟩ hA le_rfl
    obtain ⟨β₂, hβ₂_sum, hβ₂_tend⟩ :=
      exists_colLim_tsum_tendsto_zero_of_lInfty_c hsc₂.1 hsc₂.2
    let α : ℕ → 𝕜 := fun k ↦ (((2 : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜) * β₂ k
    have hα_lim (k : ℕ) : Tendsto (fun n ↦ A n k) atTop (𝓝 (α k)) := by
      have hcol : Tendsto (fun n ↦ A n k * (((2 : ℝ) ^ (1 / p k) : ℝ) : 𝕜) - β₂ k) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by
            have hmaj : Summable fun j ↦ ‖A n j * (((2 : ℝ) ^ (1 / p j) : ℝ) : 𝕜)‖ + ‖β₂ j‖ := by
              have h1 : Summable fun j ↦ ‖A n j * (((2 : ℝ) ^ (1 / p j) : ℝ) : 𝕜)‖ :=
                (hsum 2 le_rfl n).congr fun j ↦ by
                  rw [norm_mul, RCLike.norm_ofReal,
                    abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]
                  norm_cast
              exact h1.add hβ₂_sum
            exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun j ↦ norm_sub_le _ _) hmaj).le_tsum k fun _ _ ↦ norm_nonneg _) hβ₂_tend
      have hmul := (tendsto_sub_nhds_zero_iff.1 hcol).const_mul (((2 : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)
      refine hmul.congr fun n ↦ ?_
      rw [mul_comm (A n k), ← mul_assoc, ← RCLike.ofReal_mul, ← Real.rpow_add zero_lt_two,
        neg_add_cancel, Real.rpow_zero, RCLike.ofReal_one, one_mul]
    have hα_mem : α ∈ maddoxDualInfty p := by
      rw [mem_maddoxDualInfty_iff]
      intro N hN
      have hA_one : MemMatrixClass A {x | MemMaddoxLInfty p x}
          {y | MemMaddoxLInfty (fun _ : ℕ ↦ (1 : ℝ)) y} := by
        refine memMatrixClass_iff.2 ⟨hA'.1, fun x hx ↦ ?_⟩
        obtain ⟨M, hM⟩ := (memLInftySeq_def _).1
          ((hA'.2 x hx).memConvergentSeq hq_pos ⟨Q, hQ⟩).memLInftySeq
        refine (memMaddoxLInfty_def (fun _ : ℕ ↦ (1 : ℝ)) _).2
          ⟨M, Set.forall_mem_range.2 fun n ↦ ?_⟩
        simpa only [Real.rpow_one] using hM ⟨n, rfl⟩
      obtain ⟨_, M, hM⟩ :=
        (memMatrixClass_maddoxLInfty_maddoxLInfty_iff hp (fun _ ↦ zero_lt_one)
          ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A).1 hA_one N hN
      refine summable_of_sum_le (c := M) (fun _ ↦ by positivity) fun s ↦ ?_
      refine le_of_tendsto (tendsto_finsetSum s fun k _ ↦
        ((hα_lim k).norm.mul_const ((N : ℝ) ^ (1 / p k)))) (Eventually.of_forall fun n ↦ ?_)
      have hMn : ∑' k, ‖A n k‖ * (N : ℝ) ^ (1 / p k) ≤ M := by
        simpa only [Real.rpow_one] using hM ⟨n, rfl⟩
      exact ((hsum N hN n).sum_le_tsum s fun _ _ ↦ by positivity).trans hMn
    have hdiff_class :
        MemMatrixClass (fun n k ↦ A n k - α k) {x | MemMaddoxLInfty p x} {y | MemMaddoxC0 q y} := by
      refine memMatrixClass_iff.2 ⟨fun n ↦ betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸
        (mem_maddoxDualInfty_iff.2 fun N hN ↦
          Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
            have htri : ‖A n k - α k‖ ≤ ‖A n k‖ + ‖α k‖ := norm_sub_le _ _
            exact (mul_le_mul_of_nonneg_right htri
              (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq (add_mul _ _ _))
            ((hsum N hN n).add ((mem_maddoxDualInfty_iff.1 hα_mem) N hN))),
        fun x hx ↦ ?_⟩
      obtain ⟨l, hl⟩ := (memMaddoxC_def q _).1 (hA'.2 x hx)
      have hAx_lim : Tendsto (matrixTransform A x) atTop (𝓝 l) :=
        tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_norm_tendsto_zero.2
          (tendsto_zero_of_tendsto_rpow' hq_pos (fun n ↦ hQ ⟨n, rfl⟩)
            (fun _ ↦ norm_nonneg _) hl))
      obtain ⟨N, hN, hxN⟩ := (mem_maddoxLInfty_rpow_iff hp x).1 hx
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      let cN : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
      have hscN := memMatrixClass_scaled_lInfty_c hp hq_pos ⟨Q, hQ⟩ hA hN
      obtain ⟨β_N, hβN_sum, hβN_tend⟩ :=
        exists_colLim_tsum_tendsto_zero_of_lInfty_c hscN.1 hscN.2
      have hβN_eq (k : ℕ) : β_N k = α k * cN k := by
        have hcol : Tendsto (fun n ↦ A n k * cN k - β_N k) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ by
              have hmaj : Summable fun j ↦ ‖A n j * cN j‖ + ‖β_N j‖ := by
                have h1 : Summable fun j ↦ ‖A n j * cN j‖ :=
                  (hsum N hN n).congr fun j ↦ by
                    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)]
                exact h1.add hβN_sum
              exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
                (fun j ↦ norm_sub_le _ _) hmaj).le_tsum k fun _ _ ↦ norm_nonneg _) hβN_tend
        exact tendsto_nhds_unique (tendsto_sub_nhds_zero_iff.1 hcol)
          ((hα_lim k).mul_const _)
      let z : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜) * x k
      have hz_norm (k : ℕ) : ‖z k‖ ≤ 1 := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _),
          Real.rpow_neg hNpos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hNpos _), mul_one]
        exact hxN k
      have hAx_s (n : ℕ) : Summable fun k ↦ A n k * x k :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hxN k) (norm_nonneg _))
          (hsum N hN n))
      have hαx_s : Summable fun k ↦ α k * x k :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hxN k) (norm_nonneg _))
          ((mem_maddoxDualInfty_iff.1 hα_mem) N hN))
      have hAx_lim' : Tendsto (matrixTransform A x) atTop (𝓝 (∑' k, α k * x k)) := by
        have hdiff_s (n : ℕ) : Summable fun k ↦ ‖A n k * cN k - β_N k‖ := by
          have h1 : Summable fun k ↦ ‖A n k * cN k‖ :=
            (hsum N hN n).congr fun k ↦ by
              rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)]
          exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
            (h1.add hβN_sum)
        have hdz_s (n : ℕ) : Summable fun k ↦ (A n k * cN k - β_N k) * z k :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun k ↦ by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hz_norm k))
            (hdiff_s n))
        have hrow_eq (n : ℕ) :
            matrixTransform A x n - ∑' k, α k * x k =
              seriesLim fun k ↦ (A n k * cN k - β_N k) * z k := by
          rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (hAx_s n),
            seriesLim_eq_tsum_of_summable (hdz_s n), ← Summable.tsum_sub (hAx_s n) hαx_s]
          refine tsum_congr fun k ↦ ?_
          rw [hβN_eq k]
          dsimp only [z, cN]
          let c : 𝕜 := (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
          let cinv : 𝕜 := (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)
          have hcancel : c * cinv = 1 := by
            dsimp only [c, cinv]
            rw [← RCLike.ofReal_mul, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero,
              RCLike.ofReal_one]
          change A n k * x k - α k * x k = (A n k * c - α k * c) * (cinv * x k)
          calc A n k * x k - α k * x k = (A n k - α k) * (1 * x k) := by ring
            _ = (A n k - α k) * (c * cinv * x k) := by rw [hcancel]
            _ = (A n k * c - α k * c) * (cinv * x k) := by ring
        refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ ?_) hβN_tend)
        rw [hrow_eq n, seriesLim_eq_tsum_of_summable (hdz_s n)]
        exact (norm_tsum_le_tsum_norm (hdz_s n).norm).trans
          ((hdz_s n).norm.tsum_le_tsum (fun k ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hz_norm k)) (hdiff_s n))
      have hl_eq : l = ∑' k, α k * x k := tendsto_nhds_unique hAx_lim hAx_lim'
      rw [Set.mem_ofPred_eq, memMaddoxC0_def]
      refine hl.congr fun n ↦ ?_
      have hdiff_s : Summable fun k ↦ (A n k - α k) * x k :=
        ((hAx_s n).sub hαx_s).congr fun k ↦ by ring
      rw [matrixTransform_apply, matrixTransform_apply,
        seriesLim_eq_tsum_of_summable (hAx_s n), seriesLim_eq_tsum_of_summable hdiff_s,
        hl_eq, ← Summable.tsum_sub (hAx_s n) hαx_s]
      congr 2
      exact tsum_congr fun k ↦ by ring
    exact ⟨hsum, α, (memMatrixClass_maddoxLInfty_maddoxC0_iff hp hq_pos ⟨Q, hQ⟩ _).1 hdiff_class⟩
  · rintro ⟨hsum, α, hα⟩
    have hα_mem : α ∈ maddoxDualInfty p := by
      rw [mem_maddoxDualInfty_iff]
      intro N hN
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((hsum N hN 0).add ((hα N hN).1 0))
      have htri : ‖α k‖ ≤ ‖A 0 k‖ + ‖A 0 k - α k‖ := by
        calc ‖α k‖ = ‖A 0 k - (A 0 k - α k)‖ := by ring_nf
          _ ≤ ‖A 0 k‖ + ‖A 0 k - α k‖ := norm_sub_le _ _
      exact (mul_le_mul_of_nonneg_right htri
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq (add_mul _ _ _)
    have hdiff_class :
        MemMatrixClass (fun n k ↦ A n k - α k) {x | MemMaddoxLInfty p x} {y | MemMaddoxC0 q y} :=
      (memMatrixClass_maddoxLInfty_maddoxC0_iff hp hq_pos ⟨Q, hQ⟩ _).2 hα
    refine memMatrixClass_iff.2 ⟨fun n ↦ betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸
      (mem_maddoxDualInfty_iff.2 fun N hN ↦ hsum N hN n), fun x hx ↦ ?_⟩
    obtain ⟨N, hN, hxN⟩ := (mem_maddoxLInfty_rpow_iff hp x).1 hx
    have hαx_s : Summable fun k ↦ α k * x k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hxN k) (norm_nonneg _))
        ((mem_maddoxDualInfty_iff.1 hα_mem) N hN))
    refine (memMaddoxC_def q _).2 ⟨∑' k, α k * x k, ?_⟩
    have hdiff_mem := (memMaddoxC0_def q _).1 ((memMatrixClass_iff.1 hdiff_class).2 x hx)
    refine hdiff_mem.congr fun n ↦ ?_
    have hAx_s : Summable fun k ↦ A n k * x k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hxN k) (norm_nonneg _))
        (hsum N hN n))
    have hsub_s : Summable fun k ↦ (A n k - α k) * x k :=
      (hAx_s.sub hαx_s).congr fun k ↦ by ring
    rw [matrixTransform_apply, matrixTransform_apply,
      seriesLim_eq_tsum_of_summable hAx_s, seriesLim_eq_tsum_of_summable hsub_s,
      ← Summable.tsum_sub hAx_s hαx_s]
    congr 2
    exact tsum_congr fun k ↦ by ring

/-- **Grosse-Erdmann characterization of `(ℓ_∞(p), ℓ(q))`**: for `p_k > 0` and
`1 ≤ q_n ≤ Q < ∞`, `A ∈ (ℓ_∞(p), ℓ(q))` iff for every integer `N ≥ 2`, the finite-column sums
`∑'_n ‖∑_{k ∈ K} A n k N^{1 / p_k}‖^{q_n}` exist and are uniformly bounded over all finite `K ⊆ ℕ`.
-/
theorem memMatrixClass_maddoxLInfty_maddoxL_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq1 : ∀ n, 1 ≤ q n) (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemMaddoxL q y} ↔
      ∀ N : ℕ, 2 ≤ N →
        (∀ K : Finset ℕ, Summable fun n ↦
          ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)‖ ^ q n) ∧
        BddAbove (Set.range fun K : Finset ℕ ↦
          ∑' n, ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)‖ ^ q n) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  have hq_pos (n : ℕ) : 0 < q n := zero_lt_one.trans_le (hq1 n)
  constructor
  · intro hA N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hA' := memMatrixClass_iff.1 hA
    have hsum (n : ℕ) : Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k) :=
      (mem_maddoxDualInfty_iff.1 (betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸ hA'.1 n)) N hN
    let cN : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
    have hcN_norm (k : ℕ) : ‖cN k‖ = (N : ℝ) ^ (1 / p k) := by
      dsimp only [cN]; rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)]
    let b : ℕ → ℕ → 𝕜 := fun n k ↦ A n k * cN k
    have hb_sum (n : ℕ) : Summable fun k ↦ ‖b n k‖ := by
      simpa only [b, norm_mul, hcN_norm] using hsum n
    exact exists_finset_col_rpow_bound_of_lp_sum_bound hb_sum hq1 (fun n ↦ hQ ⟨n, rfl⟩)
      fun z hz ↦ by
        let x : ℕ → 𝕜 := fun k ↦ cN k * z k
        have hx : x ∈ {y | MemMaddoxLInfty p y} := by
          rw [Set.mem_ofPred_eq, mem_maddoxLInfty_rpow_iff hp]
          refine ⟨N, hN, fun k ↦ ?_⟩
          rw [norm_mul, hcN_norm]
          exact mul_le_of_le_one_right (Real.rpow_nonneg hNpos.le _)
            ((lp.norm_apply_le_norm ENNReal.top_ne_zero z k).trans hz)
        have hAx_sum := (memMaddoxL_def q _).1 (hA'.2 x hx)
        refine hAx_sum.congr fun n ↦ ?_
        have hrow : Summable fun k ↦ A n k * x k :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
            have heq : A n k * x k = b n k * z k := by dsimp only [b, x]; ring
            rw [heq, norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              ((lp.norm_apply_le_norm ENNReal.top_ne_zero z k).trans hz)) (hb_sum n))
        congr 2
        rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hrow]
        exact tsum_congr fun k ↦ by dsimp only [b, x]; ring
  · intro h
    have hrow_sum (N : ℕ) (hN : 2 ≤ N) (n : ℕ) :
        Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (1 / p k) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      let cN : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
      have hcN_norm (k : ℕ) : ‖cN k‖ = (N : ℝ) ^ (1 / p k) := by
        dsimp only [cN]; rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)]
      obtain ⟨hsum_K, C, hC⟩ := h N hN
      have hfin (K : Finset ℕ) : ‖∑ k ∈ K, A n k * cN k‖ ≤ (max 1 C) ^ (1 / q n) := by
        have h1 : ‖∑ k ∈ K, A n k * cN k‖ ^ q n ≤ max 1 C :=
          (((hsum_K K).le_tsum n fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans
            (hC ⟨K, rfl⟩)).trans (le_max_right 1 C)
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1
          (one_div_pos.2 (hq_pos n)).le
        rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hq_pos n).ne',
          Real.rpow_one] at hr
      have hts := tsum_norm_le_of_finset_sum_le hfin
      simpa only [norm_mul, hcN_norm] using hts.1
    refine memMatrixClass_iff.2 ⟨fun n ↦ betaDual_maddoxLInfty (𝕜 := 𝕜) hp ▸
      (mem_maddoxDualInfty_iff.2 fun N hN ↦ hrow_sum N hN n), fun x hx ↦ ?_⟩
    obtain ⟨N, hN, hxN⟩ := (mem_maddoxLInfty_rpow_iff hp x).1 hx
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    obtain ⟨hsum_K, C, hC⟩ := h N hN
    let cN : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
    have hcN_norm (k : ℕ) : ‖cN k‖ = (N : ℝ) ^ (1 / p k) := by
      dsimp only [cN]; rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)]
    let b : ℕ → ℕ → 𝕜 := fun n k ↦ A n k * cN k
    have hb_sum (n : ℕ) : Summable fun k ↦ ‖b n k‖ := by
      simpa only [b, norm_mul, hcN_norm] using hrow_sum N hN n
    let z : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜) * x k
    have hz_norm (k : ℕ) : ‖z k‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _),
        Real.rpow_neg hNpos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hNpos _), mul_one]
      exact hxN k
    have hcube := tsum_rpow_sum_mul_le_cube hq1 (fun n ↦ hQ ⟨n, rfl⟩) hb_sum hsum_K
      (fun K ↦ hC ⟨K, rfl⟩) hz_norm
    rw [Set.mem_ofPred_eq, memMaddoxL_def]
    refine hcube.1.congr fun n ↦ ?_
    have hAx_s : Summable fun k ↦ A n k * x k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hxN k) (norm_nonneg _))
        (hrow_sum N hN n))
    have heq : matrixTransform A x n = ∑' k, b n k * z k := by
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hAx_s]
      refine tsum_congr fun k ↦ ?_
      dsimp only [b, z, cN]
      let c : 𝕜 := (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
      let cinv : 𝕜 := (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)
      have hcancel : c * cinv = 1 := by
        dsimp only [c, cinv]
        rw [← RCLike.ofReal_mul, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero,
          RCLike.ofReal_one]
      change A n k * x k = (A n k * c) * (cinv * x k)
      calc A n k * x k = A n k * (1 * x k) := by ring
        _ = A n k * (c * cinv * x k) := by rw [hcancel]
        _ = (A n k * c) * (cinv * x k) := by ring
    rw [heq]

end GrosseErdmannLInfty

end PaperLib.SequenceSpace
