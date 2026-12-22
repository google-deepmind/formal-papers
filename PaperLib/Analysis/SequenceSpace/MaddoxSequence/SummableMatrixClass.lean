module

public import PaperLib.Analysis.SequenceSpace.MaddoxSequence.NullMatrixClass

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Grosse-Erdmann Matrix Characterizations into Variable-Exponent Summable Spaces `ℓ(q)`

This module proves Grosse-Erdmann's necessary and sufficient characterizations of infinite matrix
transformations from Maddox's variable-exponent null and convergent sequence spaces `c₀(p)` and
`c(p)` into `ℓ(q)` (for `1 ≤ q_n ≤ Q < ∞`), together with the classical `ℓ₁`-target
specializations at `q ≡ 1` for `ℓ_∞(p)`, `c₀(p)`, and `c(p)`.

## Main results

* **Matrix classes into `ℓ(q)`**:
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC0_maddoxL_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC_maddoxL_iff`.
* **Classical `ℓ₁`-target specializations (`q ≡ 1`)**:
  `PaperLib.SequenceSpace.memMatrixClass_maddoxLInfty_l1_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC0_l1_iff`,
  `PaperLib.SequenceSpace.memMatrixClass_maddoxC_l1_iff`.

## References

* Karl-Goswin Grosse-Erdmann, *Matrix Transformations between the Sequence Spaces of Maddox*,
  Journal of Mathematical Analysis and Applications, 1993, doi:10.1006/jmaa.1993.1398.
* C. G. Lascarides and I. J. Maddox, *Matrix transformations between some classes of sequences*,
  Mathematical Proceedings of the Cambridge Philosophical Society, 1970,
  doi:10.1017/s0305004100001109.
* Albert Wilansky, *Summability through Functional Analysis*, North-Holland, 1984,
  doi:10.1016/s0304-0208(08)x7133-6.
* Johann Boos and Peter Cass, *Classical and Modern Methods in Summability*, Oxford University
  Press, 2000, doi:10.1093/oso/9780198501657.001.0001.
* D. Jena, S. Dutta, *Fractional ordered Euler Riesz sequence space*, arXiv:2301.05828 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped BigOperators ENNReal ComplexConjugate

namespace PaperLib.SequenceSpace
open _root_.SequenceSpace

/-! ### Section 1: Private Baire-category and `ℓ₁`-norm helpers -/

section SummableHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_phase_le_one' (z : 𝕜) : ‖conj z / (‖z‖ : 𝕜)‖ ≤ 1 := by
  simpa using div_self_le_one ‖z‖

private lemma mul_phase_eq_norm' (z : 𝕜) :
    z * (conj z / (‖z‖ : 𝕜)) = (‖z‖ : 𝕜) := by
  rw [mul_div_assoc', mul_comm z (conj z), RCLike.conj_mul]
  rcases eq_or_ne (‖z‖ : 𝕜) 0 with hz | hz
  · simp [hz]
  · field_simp

private lemma tsum_norm_le_of_finset_sum_le' {u : ℕ → 𝕜} {C : ℝ}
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
            rw [← h1]
        _ ≤ ‖(RCLike.re (u k) : 𝕜)‖ + ‖(RCLike.im (u k) : 𝕜) * RCLike.I‖ := norm_add_le _ _
        _ ≤ |RCLike.re (u k)| + |RCLike.im (u k)| * 1 := by
            rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hI (abs_nonneg _))
        _ = |RCLike.re (u k)| + |RCLike.im (u k)| := by ring
    have hre_split : ∑ k ∈ K, |RCLike.re (u k)| ≤ 2 * C := by
      have hsum := Finset.sum_filter_add_sum_filter_not K (fun k ↦ 0 ≤ RCLike.re (u k))
        (fun k ↦ |RCLike.re (u k)|)
      have h1 : ∑ k ∈ K with 0 ≤ RCLike.re (u k), |RCLike.re (u k)| ≤ C :=
        (Finset.sum_congr rfl fun k hk ↦
          abs_of_nonneg (Finset.mem_filter.1 hk).2).trans_le (hre_pos K)
      have h2 : ∑ k ∈ K with ¬ 0 ≤ RCLike.re (u k), |RCLike.re (u k)| ≤ C := by
        have hsub : K.filter (fun k ↦ ¬ 0 ≤ RCLike.re (u k)) =
            K.filter (fun k ↦ RCLike.re (u k) < 0) := by
          ext k; simp [not_le]
        rw [hsub]
        exact (Finset.sum_congr rfl fun k hk ↦
          abs_of_neg (Finset.mem_filter.1 hk).2).trans_le (hre_neg K)
      linarith
    have him_split : ∑ k ∈ K, |RCLike.im (u k)| ≤ 2 * C := by
      have hsum := Finset.sum_filter_add_sum_filter_not K (fun k ↦ 0 ≤ RCLike.im (u k))
        (fun k ↦ |RCLike.im (u k)|)
      have h1 : ∑ k ∈ K with 0 ≤ RCLike.im (u k), |RCLike.im (u k)| ≤ C :=
        (Finset.sum_congr rfl fun k hk ↦
          abs_of_nonneg (Finset.mem_filter.1 hk).2).trans_le (him_pos K)
      have h2 : ∑ k ∈ K with ¬ 0 ≤ RCLike.im (u k), |RCLike.im (u k)| ≤ C := by
        have hsub : K.filter (fun k ↦ ¬ 0 ≤ RCLike.im (u k)) =
            K.filter (fun k ↦ RCLike.im (u k) < 0) := by
          ext k; simp [not_le]
        rw [hsub]
        exact (Finset.sum_congr rfl fun k hk ↦
          abs_of_neg (Finset.mem_filter.1 hk).2).trans_le (him_neg K)
      linarith
    calc ∑ k ∈ K, ‖u k‖ ≤ ∑ k ∈ K, (|RCLike.re (u k)| + |RCLike.im (u k)|) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = (∑ k ∈ K, |RCLike.re (u k)|) + ∑ k ∈ K, |RCLike.im (u k)| := Finset.sum_add_distrib
      _ ≤ 2 * C + 2 * C := add_le_add hre_split him_split
      _ = 4 * C := by ring
  have hsum : Summable fun k ↦ ‖u k‖ := summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_norm
  exact ⟨hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun m ↦ hfin_norm (Finset.range m))⟩

private lemma mem_maddoxC0_le_rpow_eventually' {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {x : ℕ → 𝕜}
    (hx : MemMaddoxC0 p x) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ k in atTop, ‖x k‖ ≤ (B : ℝ) ^ (-(1 / p k)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  rw [memMaddoxC0_def] at hx
  refine (hx.eventually (Iic_mem_nhds (inv_pos.2 hBpos))).mono fun k hk ↦ ?_
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk (one_div_pos.2 (hp k)).le
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hp k).ne', Real.rpow_one,
    ← Real.rpow_neg_one, ← Real.rpow_mul hBpos.le, neg_one_mul] at hr
  exact hr

private lemma exists_finset_col_rpow_bound_c0 {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_inf : ∃ h, 0 < h ∧ ∀ k, h ≤ p k) (hq1 : ∀ n, 1 ≤ q n) {Q : ℝ} (hq_le : ∀ n, q n ≤ Q)
    {A : ℕ → ℕ → 𝕜} (hA : MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxL q y})
    {N : ℕ} (hN : 2 ≤ N) (hsum : ∀ n, Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k))) :
    (∀ K : Finset ℕ, Summable fun n ↦
      ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)‖ ^ q n) ∧
    BddAbove (Set.range fun K : Finset ℕ ↦
      ∑' n, ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)‖ ^ q n) := by
  obtain ⟨h, hh_pos, hh_le⟩ := hp_inf
  have hq_pos (n : ℕ) : 0 < q n := zero_lt_one.trans_le (hq1 n)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_inv_le1 : (N : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  let cN : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)
  have hcN_norm (k : ℕ) : ‖cN k‖ = (N : ℝ) ^ (-(1 / p k)) := by
    dsimp only [cN]; rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)]
  let b : ℕ → ℕ → 𝕜 := fun n k ↦ A n k * cN k
  have hb_sum (n : ℕ) : Summable fun k ↦ ‖b n k‖ := by
    simpa only [b, norm_mul, hcN_norm] using hsum n
  let E : Submodule ℝ (lp (fun _ : ℕ ↦ 𝕜) ⊤) :=
    { carrier := {z | Tendsto (fun k ↦ z k) atTop (𝓝 0)}
      add_mem' := fun {u v} hu hv ↦ by simpa using hu.add hv
      zero_mem' := by simp
      smul_mem' := fun c {u} hu ↦ by simpa [FunLike.coe_smul] using hu.const_smul c }
  have hE_closed : IsClosed (E : Set (lp (fun _ : ℕ ↦ 𝕜) ⊤)) := by
    rw [isClosed_iff_nhds]
    intro l hl
    change Tendsto (fun k ↦ l k) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u, hu_ball, huE⟩ := hl (Metric.ball l (ε / 2)) (Metric.ball_mem_nhds l (half_pos hε))
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 huE (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 : dist (u k) (l k) < ε / 2 :=
      (dist_eq_norm _ _).trans_lt ((lp.norm_apply_le_norm ENNReal.top_ne_zero (u - l) k).trans_lt
        (by simpa [dist_eq_norm] using Metric.mem_ball.1 hu_ball))
    have h2 : dist (u k) 0 < ε / 2 := hK k hk
    calc dist (l k) 0 ≤ dist (l k) (u k) + dist (u k) 0 := dist_triangle _ _ _
      _ = dist (u k) (l k) + dist (u k) 0 := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have : CompleteSpace E := hE_closed.completeSpace_coe
  let B₁ : Set E := Metric.closedBall (0 : E) 1
  have : CompleteSpace B₁ := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B₁ := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let f : ℕ → E → 𝕜 := fun n z ↦ ∑' k, b n k * z.val k
  have hf_sum (n : ℕ) (z : E) : Summable fun k ↦ b n k * z.val k :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero z.val k)
        (norm_nonneg _)) ((hb_sum n).mul_right ‖z.val‖))
  have hf_cont (n : ℕ) : Continuous (f n) := by
    rw [Metric.continuous_iff]
    intro z ε hε
    let S_row : ℝ := (∑' k, ‖b n k‖) + 1
    have hS_pos : 0 < S_row := by
      have hts : 0 ≤ ∑' k : ℕ, ‖b n k‖ := tsum_nonneg fun k ↦ norm_nonneg (b n k)
      linarith
    refine ⟨ε / S_row, div_pos hε hS_pos, fun w hw ↦ ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have heq : f n w - f n z = ∑' k, b n k * (w.val k - z.val k) := by
      dsimp only [f]; rw [← (hf_sum n w).tsum_sub (hf_sum n z)]
      exact tsum_congr fun k ↦ by ring
    rw [heq]
    have hs_diff : Summable fun k ↦ ‖b n k * (w.val k - z.val k)‖ :=
      (((hf_sum n w).sub (hf_sum n z)).congr fun k ↦ by ring).norm
    refine (norm_tsum_le_tsum_norm hs_diff).trans_lt ((hs_diff.tsum_le_tsum (fun k ↦ ?_)
      ((hb_sum n).mul_right ‖w.val - z.val‖)).trans_lt ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (w.val - z.val) k) (norm_nonneg _)
    · rw [tsum_mul_right]
      have hlt : (∑' k, ‖b n k‖) < S_row := by dsimp only [S_row]; linarith
      rcases eq_or_ne ‖w.val - z.val‖ 0 with hw0 | hw_ne
      · rw [hw0, mul_zero]; exact hε
      · have hw_pos : 0 < ‖w.val - z.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw_ne)
        calc (∑' k, ‖b n k‖) * ‖w.val - z.val‖
            < S_row * ‖w.val - z.val‖ := mul_lt_mul_of_pos_right hlt hw_pos
          _ < S_row * (ε / S_row) := mul_lt_mul_of_pos_left hw hS_pos
          _ = ε := mul_div_cancel₀ _ hS_pos.ne'
  let F : ℕ → Set B₁ := fun m ↦
    {z | ∀ J : Finset ℕ, ∑ n ∈ J, ‖f n z.val‖ ^ q n ≤ (m + 1 : ℝ)}
  have hF_closed (m : ℕ) : IsClosed (F m) := by
    have heq : F m = ⋂ J : Finset ℕ, {z : B₁ | ∑ n ∈ J, ‖f n z.val‖ ^ q n ≤ (m + 1 : ℝ)} := by
      ext z; simp [F]
    rw [heq]
    refine isClosed_iInter fun J ↦ isClosed_le ?_ continuous_const
    induction J using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((hf_cont a).comp continuous_subtypeVal).norm.rpow_const
        (fun _ ↦ Or.inr (hq_pos a).le)).add ih
  have hF_cover : (⋃ m : ℕ, F m) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let x : ℕ → 𝕜 := fun k ↦ cN k * z.val.val k
    have hx : x ∈ {y | MemMaddoxC0 p y} := by
      rw [Set.mem_ofPred_eq, memMaddoxC0_def, Metric.tendsto_atTop]
      intro ε hε
      have hmin_pos : 0 < min (1 / 2 : ℝ) (ε ^ (1 / h)) :=
        lt_min (by norm_num) (Real.rpow_pos_of_pos hε _)
      obtain ⟨δ', hδ'_pos, hδ'_lt⟩ := exists_between hmin_pos
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 z.val.property δ' hδ'_pos
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hzk_lt : ‖z.val.val k‖ < δ' := by simpa [dist_zero_right] using hK k hk
      have hδ'_le1 : δ' ≤ 1 := hδ'_lt.le.trans ((min_le_left _ _).trans (by norm_num))
      have hxk_norm : ‖x k‖ = (N : ℝ) ^ (-(1 / p k)) * ‖z.val.val k‖ := by
        dsimp only [x]; rw [norm_mul, hcN_norm]
      rw [hxk_norm, Real.mul_rpow (Real.rpow_nonneg hNpos.le _) (norm_nonneg _),
        ← Real.rpow_mul hNpos.le, neg_mul, one_div_mul_cancel (hp k).ne', Real.rpow_neg_one]
      have hzk_rpow : ‖z.val.val k‖ ^ p k < ε := by
        have h1 : ‖z.val.val k‖ ^ p k ≤ δ' ^ p k :=
          Real.rpow_le_rpow (norm_nonneg _) hzk_lt.le (hp k).le
        have h2 : δ' ^ p k ≤ δ' ^ h :=
          Real.rpow_le_rpow_of_exponent_ge hδ'_pos hδ'_le1 (hh_le k)
        have h3 : δ' ^ h < ε := by
          have hr := Real.rpow_lt_rpow hδ'_pos.le
            (hδ'_lt.trans_le (min_le_right _ _)) hh_pos
          rwa [← Real.rpow_mul hε.le, one_div_mul_cancel hh_pos.ne', Real.rpow_one] at hr
        exact (h1.trans h2).trans_lt h3
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hN_inv_le1).trans_lt
        hzk_rpow
    have hAx_sum := (memMaddoxL_def q _).1 ((memMatrixClass_iff.1 hA).2 x hx)
    obtain ⟨m, hm⟩ := exists_nat_gt (∑' n, ‖matrixTransform A x n‖ ^ q n)
    refine ⟨m, fun J ↦ ?_⟩
    have hfn_eq (n : ℕ) : f n z.val = matrixTransform A x n := by
      have hs : Summable fun k ↦ A n k * x k :=
        (hf_sum n z.val).congr fun k ↦ by dsimp only [b, x]; ring
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hs]
      dsimp only [f]
      exact tsum_congr fun k ↦ by dsimp only [b, x]; ring
    simp_rw [hfn_eq]
    exact ((hAx_sum.sum_le_tsum J fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans hm.le).trans
      (by linarith)
  obtain ⟨m₀, hm₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨⟨z₀, hz₀_ball⟩, hz₀_int⟩ := hm₀
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz₀_int
  obtain ⟨r, hr_pos, hr_sub⟩ := hz₀_int
  let r₀ : ℝ := min r (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min hr_pos (by norm_num)
  have hr₀_le : r₀ ≤ 1 / 2 := min_le_right _ _
  let z₁ : E := (1 - r₀ / 2) • z₀
  have hz₀_le : ‖z₀‖ ≤ 1 := by simpa [B₁] using hz₀_ball
  have hz₁_norm : ‖z₁‖ ≤ 1 - r₀ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hz₀_le
  have hz₁_dist : dist z₁ z₀ ≤ r₀ / 2 := by
    rw [dist_eq_norm, show z₁ - z₀ = (-r₀ / 2) • z₀ by
      ext k
      simp only [z₁, Submodule.coe_sub, Submodule.coe_smul_of_tower, FunLike.coe_sub,
        FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul]
      push_cast
      ring]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    nlinarith
  let δ : ℝ := r₀ / 4
  have hδ_pos : 0 < δ := by positivity
  have hK_bound (K : Finset ℕ) :
      (Summable fun n ↦ ‖∑ k ∈ K, b n k‖ ^ q n) ∧
      ∑' n, ‖∑ k ∈ K, b n k‖ ^ q n ≤ δ⁻¹ ^ Q * (m₀ + 1 : ℝ) := by
    let w_seq : ℕ → 𝕜 := fun k ↦ if k ∈ K then 1 else 0
    have hw_mem : Memℓp w_seq ∞ :=
      memℓp_infty_iff.2 ⟨1, Set.forall_mem_range.2 fun k ↦ by
        dsimp only [w_seq]; split_ifs <;> simp⟩
    let w_lp : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨w_seq, hw_mem⟩
    have hw_lim : Tendsto (fun k ↦ w_lp k) atTop (𝓝 0) := by
      refine tendsto_atTop_of_eventually_const (i₀ := K.sup (fun i ↦ i) + 1) fun k hk ↦ ?_
      have hnot : k ∉ K := fun hmem ↦ by
        have := Finset.le_sup (f := fun i ↦ i) hmem
        omega
      simp [w_lp, w_seq, hnot]
    let w : E := ⟨w_lp, hw_lim⟩
    have hw_norm : ‖w‖ ≤ 1 := by
      change ‖w_lp‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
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
        _ = ‖δ • w‖ + dist z₁ z₀ := by rw [norm_neg]
        _ ≤ r₀ / 4 + r₀ / 2 := add_le_add hδw hz₁_dist
        _ < r₀ := by linarith
        _ ≤ r := min_le_left _ _
    have hfn_w (n : ℕ) : f n w = ∑ k ∈ K, b n k := by
      dsimp only [f]
      rw [tsum_eq_sum (s := K) fun k hk ↦ by simp [w, w_lp, w_seq, hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [w, w_lp, w_seq, hk]
    have hfin_J (J : Finset ℕ) : ∑ n ∈ J, ‖∑ k ∈ K, b n k‖ ^ q n ≤ δ⁻¹ ^ Q * (m₀ + 1 : ℝ) := by
      have hterm (n : ℕ) : ‖f n w‖ ^ q n ≤ δ⁻¹ ^ Q *
          ((1 / 2 : ℝ) * ‖f n (z₁ + δ • w)‖ ^ q n + (1 / 2 : ℝ) * ‖f n (z₁ - δ • w)‖ ^ q n) := by
        have hlin : (1 / 2 : ℝ) • (f n (z₁ + δ • w) - f n (z₁ - δ • w)) = f n (δ • w) := by
          have h1 : f n (z₁ + δ • w) = f n z₁ + f n (δ • w) := by
            dsimp only [f]
            simp_rw [show ∀ k, (z₁ + δ • w).val k =
                z₁.val k + (δ • w).val k from fun _ ↦ rfl, mul_add]
            exact (hf_sum n z₁).tsum_add (hf_sum n (δ • w))
          have h2 : f n (z₁ - δ • w) = f n z₁ - f n (δ • w) := by
            dsimp only [f]
            simp_rw [show ∀ k, (z₁ - δ • w).val k =
                z₁.val k - (δ • w).val k from fun _ ↦ rfl, mul_sub]
            exact (hf_sum n z₁).tsum_sub (hf_sum n (δ • w))
          rw [h1, h2]
          simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_div, RCLike.ofReal_one,
            RCLike.ofReal_ofNat]
          ring
        have hfw_smul : f n (δ • w) = (δ : 𝕜) * f n w := by
          dsimp only [f]
          simp_rw [Submodule.coe_smul_of_tower, FunLike.coe_smul, Pi.smul_apply,
            RCLike.real_smul_eq_coe_mul, ← mul_assoc, mul_comm _ (δ : 𝕜), mul_assoc, tsum_mul_left]
        have hnorm_le : δ * ‖f n w‖ ≤
            (1 / 2 : ℝ) * ‖f n (z₁ + δ • w)‖ + (1 / 2 : ℝ) * ‖f n (z₁ - δ • w)‖ := by
          have hn1 : ‖f n (δ • w)‖ = δ * ‖f n w‖ := by
            rw [hfw_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hδ_pos.le]
          rw [← hn1, ← hlin, norm_smul, Real.norm_of_nonneg (by positivity)]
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
      calc ∑ n ∈ J, ‖∑ k ∈ K, b n k‖ ^ q n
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
    have hsum_K : Summable fun n ↦ ‖∑ k ∈ K, b n k‖ ^ q n :=
      summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hfin_J
    exact ⟨hsum_K, le_of_tendsto hsum_K.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun m ↦ hfin_J (Finset.range m))⟩
  exact ⟨fun K ↦ (hK_bound K).1, δ⁻¹ ^ Q * (m₀ + 1 : ℝ),
    Set.forall_mem_range.2 fun K ↦ (hK_bound K).2⟩

end SummableHelpers

/-! ### Section 2: Grosse-Erdmann matrix characterizations into `ℓ(q)` and `ℓ₁` -/

section GrosseErdmannSummable

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Grosse-Erdmann characterization of `(c₀(p), ℓ(q))`**: for `0 < h ≤ p_k` and
`1 ≤ q_n ≤ Q < ∞`, `A ∈ (c₀(p), ℓ(q))` iff there exists an integer `N ≥ 2` such that the
finite-column sums `∑'_n ‖∑_{k ∈ K} A n k N^{-1 / p_k}‖^{q_n}` exist and are uniformly bounded
over all finite `K ⊆ ℕ`. -/
theorem memMatrixClass_maddoxC0_maddoxL_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_inf : ∃ h, 0 < h ∧ ∀ k, h ≤ p k) (hq1 : ∀ n, 1 ≤ q n)
    (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxL q y} ↔
      ∃ N : ℕ, 2 ≤ N ∧
        (∀ K : Finset ℕ, Summable fun n ↦
          ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)‖ ^ q n) ∧
        BddAbove (Set.range fun K : Finset ℕ ↦
          ∑' n, ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)‖ ^ q n) := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  have hq_pos (n : ℕ) : 0 < q n := zero_lt_one.trans_le (hq1 n)
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    have hlinf : MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxLInfty q y} := by
      refine memMatrixClass_iff.2 ⟨hA'.1, fun x hx ↦ ?_⟩
      have hs := (memMaddoxL_def q _).1 (hA'.2 x hx)
      refine (memMaddoxLInfty_def q _).2 ⟨∑' n, ‖matrixTransform A x n‖ ^ q n,
        Set.forall_mem_range.2 fun n ↦ hs.le_tsum n fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _⟩
    obtain ⟨N, hN, hsum, _⟩ :=
      (memMatrixClass_maddoxC0_maddoxLInfty_iff hp hq_pos ⟨Q, hQ⟩ A).1 hlinf
    exact ⟨N, hN, exists_finset_col_rpow_bound_c0 hp hp_inf hq1 (fun n ↦ hQ ⟨n, rfl⟩)
      hA hN hsum⟩
  · rintro ⟨N, hN, hsum_K, C, hC⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let cN : ℕ → 𝕜 := fun k ↦ (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)
    have hcN_norm (k : ℕ) : ‖cN k‖ = (N : ℝ) ^ (-(1 / p k)) := by
      dsimp only [cN]; rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)]
    have hrow_sum (n : ℕ) : Summable fun k ↦ ‖A n k‖ * (N : ℝ) ^ (-(1 / p k)) := by
      have hfin (K : Finset ℕ) : ‖∑ k ∈ K, A n k * cN k‖ ≤ (max 1 C) ^ (1 / q n) := by
        have h1 : ‖∑ k ∈ K, A n k * cN k‖ ^ q n ≤ max 1 C :=
          (((hsum_K K).le_tsum n fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans
            (hC ⟨K, rfl⟩)).trans (le_max_right 1 C)
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1
          (one_div_pos.2 (hq_pos n)).le
        rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hq_pos n).ne',
          Real.rpow_one] at hr
      have hts := tsum_norm_le_of_finset_sum_le' hfin
      simpa only [norm_mul, hcN_norm] using hts.1
    refine memMatrixClass_iff.2 ⟨fun n ↦ betaDual_maddoxC0 (𝕜 := 𝕜) hp ▸
      (mem_maddoxDualZero_iff.2 ⟨N, hN, hrow_sum n⟩), fun x hx ↦ ?_⟩
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (mem_maddoxC0_le_rpow_eventually' hp hx hN)
    let C_pref : ℝ :=
      (Finset.range (K₀ + 1)).sup' (by simp) fun j ↦ ‖x j‖ * (N : ℝ) ^ (1 / p j) + 1
    let Cx : ℝ := max 1 C_pref
    have hCx_ge1 : 1 ≤ Cx := le_max_left 1 C_pref
    have hCx_pos : 0 < Cx := zero_lt_one.trans_le hCx_ge1
    let z : ℕ → 𝕜 := fun k ↦ ((Cx⁻¹ : ℝ) : 𝕜) * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜) * x k
    have hz_norm (k : ℕ) : ‖z k‖ ≤ 1 := by
      rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.2 hCx_pos.le), abs_of_nonneg (Real.rpow_nonneg hNpos.le _),
        mul_assoc, inv_mul_le_iff₀ hCx_pos, mul_one, mul_comm]
      by_cases hk : K₀ ≤ k
      · have h1 := hK₀ k hk
        rw [Real.rpow_neg hNpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)] at h1
        exact h1.trans hCx_ge1
      · push Not at hk
        have hle := (Finset.le_sup' (fun j ↦ ‖x j‖ * (N : ℝ) ^ (1 / p j) + 1)
          (Finset.mem_range.2 (Nat.lt_succ_of_lt hk))).trans (le_max_right 1 C_pref)
        linarith
    let b : ℕ → ℕ → 𝕜 := fun n k ↦ A n k * cN k
    have hb_sum (n : ℕ) : Summable fun k ↦ ‖b n k‖ := by
      simpa only [b, norm_mul, hcN_norm] using hrow_sum n
    have hcube := tsum_rpow_sum_mul_le_cube hq1 (fun n ↦ hQ ⟨n, rfl⟩) hb_sum hsum_K
      (fun K ↦ hC ⟨K, rfl⟩) hz_norm
    rw [Set.mem_ofPred_eq, memMaddoxL_def]
    have hAx_s (n : ℕ) : Summable fun k ↦ A n k * x k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        have hxk : ‖x k‖ ≤ Cx * (N : ℝ) ^ (-(1 / p k)) := by
          have hz1 := hz_norm k
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg (inv_nonneg.2 hCx_pos.le),
            abs_of_nonneg (Real.rpow_nonneg hNpos.le _), mul_assoc, inv_mul_le_iff₀ hCx_pos,
            mul_one, mul_comm] at hz1
          rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)]
          exact hz1
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hxk (norm_nonneg _)).trans_eq (by ring))
        ((hrow_sum n).mul_left Cx))
    have hAx_eq (n : ℕ) : matrixTransform A x n = (Cx : 𝕜) * ∑' k, b n k * z k := by
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (hAx_s n), ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp only [b, z, cN]
      let c1 : 𝕜 := ((Cx : ℝ) : 𝕜)
      let c2 : 𝕜 := ((Cx⁻¹ : ℝ) : 𝕜)
      let d1 : 𝕜 := (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)
      let d2 : 𝕜 := (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)
      have hc : c1 * c2 = 1 := by
        dsimp only [c1, c2]
        rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hCx_pos.ne', RCLike.ofReal_one]
      have hd : d1 * d2 = 1 := by
        dsimp only [d1, d2]
        rw [← RCLike.ofReal_mul, ← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero,
          RCLike.ofReal_one]
      change A n k * x k = c1 * (A n k * d1 * (c2 * d2 * x k))
      calc A n k * x k = (c1 * c2) * (d1 * d2) * (A n k * x k) := by rw [hc, hd]; ring
        _ = c1 * (A n k * d1 * (c2 * d2 * x k)) := by ring
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hcube.1.mul_left (Cx ^ Q))
    rw [hAx_eq n, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hCx_pos.le,
      Real.mul_rpow hCx_pos.le (norm_nonneg _)]
    have hCxq : Cx ^ q n ≤ Cx ^ Q := Real.rpow_le_rpow_of_exponent_le hCx_ge1 (hQ ⟨n, rfl⟩)
    exact mul_le_mul_of_nonneg_right hCxq (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Grosse-Erdmann characterization of `(c(p), ℓ(q))`**. -/
theorem memMatrixClass_maddoxC_maddoxL_iff {p q : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hq1 : ∀ n, 1 ≤ q n) (hq_bdd : BddAbove (Set.range q)) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemMaddoxL q y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemMaddoxL q y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      Summable fun n ↦ ‖seriesLim (A n)‖ ^ q n := by
  obtain ⟨Q, hQ⟩ := hq_bdd
  have hq_pos (n : ℕ) : 0 < q n := zero_lt_one.trans_le (hq1 n)
  rw [memMatrixClass_maddoxC_iff_of_add_smul hp
    (fun {u v} hu hv ↦ by
      rw [Set.mem_ofPred_eq, memMaddoxL_def] at hu hv ⊢
      let C : ℝ := max 1 (2 ^ (Q - 1))
      refine ((hu.add hv).mul_left C).of_nonneg_of_le
        (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun n ↦ ?_
      rw [Pi.add_apply]
      exact norm_add_rpow_le_const (u n) (v n) (hq_pos n) (hQ ⟨n, rfl⟩))
    (fun c {u} hu ↦ by
      rw [Set.mem_ofPred_eq, memMaddoxL_def] at hu ⊢
      refine (hu.mul_left ((max 1 ‖c‖) ^ Q)).of_nonneg_of_le
        (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun n ↦ ?_
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow (norm_nonneg _) (le_max_right 1 _) (hq_pos n).le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) (hQ ⟨n, rfl⟩)))
        (Real.rpow_nonneg (norm_nonneg _) _))]
  simp only [Set.mem_ofPred_eq, memMaddoxL_def, matrixTransform_apply, mul_one]

/-- Characterization of `(ℓ_∞(p), ℓ₁)` for `p_k > 0`. -/
theorem memMatrixClass_maddoxLInfty_l1_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxLInfty p x} {y | MemL1Seq y} ↔
      ∀ N : ℕ, 2 ≤ N →
        (∀ K : Finset ℕ, Summable fun n ↦
          ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)‖) ∧
        BddAbove (Set.range fun K : Finset ℕ ↦
          ∑' n, ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (1 / p k) : ℝ) : 𝕜)‖) := by
  have hset : ({y : ℕ → 𝕜 | MemL1Seq y}) = {y | MemMaddoxL (fun _ : ℕ ↦ (1 : ℝ)) y} := by
    ext y; simp [memMaddoxL_one_iff]
  rw [hset, memMatrixClass_maddoxLInfty_maddoxL_iff hp (fun _ ↦ le_rfl)
    ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A]
  simp only [Real.rpow_one]

/-- Characterization of `(c₀(p), ℓ₁)` for `0 < h ≤ p_k`. -/
theorem memMatrixClass_maddoxC0_l1_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (hp_inf : ∃ h, 0 < h ∧ ∀ k, h ≤ p k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemL1Seq y} ↔
      ∃ N : ℕ, 2 ≤ N ∧
        (∀ K : Finset ℕ, Summable fun n ↦
          ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)‖) ∧
        BddAbove (Set.range fun K : Finset ℕ ↦
          ∑' n, ‖∑ k ∈ K, A n k * (((N : ℝ) ^ (-(1 / p k)) : ℝ) : 𝕜)‖) := by
  have hset : ({y : ℕ → 𝕜 | MemL1Seq y}) = {y | MemMaddoxL (fun _ : ℕ ↦ (1 : ℝ)) y} := by
    ext y; simp [memMaddoxL_one_iff]
  rw [hset, memMatrixClass_maddoxC0_maddoxL_iff hp hp_inf (fun _ ↦ le_rfl)
    ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A]
  simp only [Real.rpow_one]

/-- Characterization of `(c(p), ℓ₁)` for `0 < p_k`. -/
theorem memMatrixClass_maddoxC_l1_iff {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemMaddoxC p x} {y | MemL1Seq y} ↔
      MemMatrixClass A {x | MemMaddoxC0 p x} {y | MemL1Seq y} ∧
      (∀ n, MemCSSeq (A n)) ∧
      MemL1Seq (fun n ↦ seriesLim (A n)) := by
  have hset : ({y : ℕ → 𝕜 | MemL1Seq y}) = {y | MemMaddoxL (fun _ : ℕ ↦ (1 : ℝ)) y} := by
    ext y; simp [memMaddoxL_one_iff]
  rw [hset, memMatrixClass_maddoxC_maddoxL_iff hp (fun _ ↦ le_rfl)
    ⟨1, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩ A]
  simp only [Real.rpow_one, memL1Seq_def]

end GrosseErdmannSummable

end PaperLib.SequenceSpace
