module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries

/-!
# Suzuki's Asymptotic Regularity Lemma and Polyak's Power-Law Recurrences

This module develops two standalone discrete convergence and rate pillars underlying Halpern and
averaged fixed-point methods for monotone equations:

1. **Suzuki's Banach-space sequence lemma** (`suzuki_tendsto_norm_sub_zero`,
   `suzuki_tendsto_sub_zero`): in any real seminormed (or normed) space `E`, if bounded sequences
   `x, w : ℕ → E` and averaging weights `θ : ℕ → ℝ` in `[0, 1]` with
   `0 < liminf θ ≤ limsup θ < 1` satisfy `x (k + 1) = (1 - θ k) • x k + θ k • w k` and
   `limsup (‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) ≤ 0`, then `‖w k - x k‖ → 0` (and
   `w k - x k → 0` when `E` is normed). Both the liminf/limsup formulation and the direct eventual
   interval formulation (`∀ᶠ k in atTop, θ k ∈ Set.Icc a b` for `0 < a` and `b < 1`) are proved,
   together with explicit `Filter.IsBoundedUnder` guards ensuring `Filter.liminf` and
   `Filter.limsup` never evaluate totalized fallback defaults.
2. **Polyak's power-law contraction-perturbation recurrences**: for nonnegative scalar sequences
   `ξ : ℕ → ℝ` with shift `b > 0` and perturbation numerator `d ≥ 0`:
   - Sub-unit exponent `0 < q < 1` with `0 < c < b ^ q`: explicit constant and asymptotic
     `O((k + b)⁻¹)` and `O(k⁻¹)` bounds (`polyak_exists_bound_of_rpow_lt_one`,
     `polyak_isBigO_inv_of_rpow_lt_one`, `polyak_isBigO_inv_natCast_of_rpow_lt_one`).
   - Unit exponent `q = 1` across all three contraction regimes: `O((k + b)⁻¹)` when `1 < c < b`
     (`polyak_exists_bound_of_one_lt`, `polyak_isBigO_inv_of_one_lt`), `O((k + b)⁻¹ log k)` at
     `c = 1` (`polyak_exists_bound_of_eq_one`, `polyak_isBigO_log_div_add_of_eq_one`), and
     `O((k + b)⁻ᶜ)` when `0 < c < 1` (`polyak_exists_bound_of_lt_one`,
     `polyak_isBigO_inv_rpow_add_of_lt_one`).
3. **Sharpness counterexamples and non-Hilbert Banach witness**: concrete sharpness witnesses
   certifying necessity of `limsup θ < 1` (`suzuki_limsup_lt_one_sharp`) and `0 < liminf θ`
   (`suzuki_liminf_pos_sharp`) in Suzuki's lemma, a multidimensional `L^∞` witness on `Fin 2 → ℝ`
   (`suzuki_pi_fin2_witness`), and the exact harmonic-series witness `polyakCritSeq` certifying
   necessity of the logarithmic factor at `c = 1` (`not_polyakCritSeq_isBigO_inv_add`).

## Main declarations

- Suzuki's sequence lemma and boundedness guards:
  `MonotoneEquation.isBoundedUnder_norm_sub_of_isBounded`,
  `MonotoneEquation.isBoundedUnder_norm_step_diff_of_isBounded`,
  `MonotoneEquation.suzuki_tendsto_norm_sub_zero_of_eventually_Icc`,
  `MonotoneEquation.suzuki_tendsto_norm_sub_zero`,
  `MonotoneEquation.suzuki_tendsto_sub_zero_of_eventually_Icc`,
  `MonotoneEquation.suzuki_tendsto_sub_zero`.
- Polyak's sub-unit power-law recurrence (`0 < q < 1`):
  `MonotoneEquation.polyak_exists_bound_of_rpow_lt_one`,
  `MonotoneEquation.polyak_isBigO_inv_of_rpow_lt_one`,
  `MonotoneEquation.polyak_isBigO_inv_natCast_of_rpow_lt_one`.
- Polyak's unit-exponent recurrences (`q = 1`, three regimes):
  `MonotoneEquation.polyak_mul_le_max_of_one_lt`,
  `MonotoneEquation.polyak_exists_bound_of_one_lt`,
  `MonotoneEquation.polyak_isBigO_inv_of_one_lt`,
  `MonotoneEquation.polyak_isBigO_inv_natCast_of_one_lt`,
  `MonotoneEquation.polyak_mul_le_add_sum_of_eq_one`,
  `MonotoneEquation.polyak_exists_bound_of_eq_one`,
  `MonotoneEquation.polyak_isBigO_log_div_add_of_eq_one`,
  `MonotoneEquation.polyak_isBigO_log_div_natCast_of_eq_one`,
  `MonotoneEquation.polyak_rpow_mul_le_add_sum_of_lt_one`,
  `MonotoneEquation.polyak_exists_bound_of_lt_one`,
  `MonotoneEquation.polyak_isBigO_inv_rpow_add_of_lt_one`,
  `MonotoneEquation.polyak_isBigO_inv_rpow_natCast_of_lt_one`.
- Sharpness and intended-domain witnesses:
  `MonotoneEquation.suzukiOscX`, `MonotoneEquation.suzukiOscW`,
  `MonotoneEquation.suzuki_limsup_lt_one_sharp`,
  `MonotoneEquation.suzuki_liminf_pos_sharp`,
  `MonotoneEquation.suzuki_pi_fin2_witness`,
  `MonotoneEquation.polyakCritSeq`,
  `MonotoneEquation.mul_polyakCritSeq_eq_sum`,
  `MonotoneEquation.polyakCritSeq_succ`,
  `MonotoneEquation.polyakCritSeq_isBigO_log_div_add`,
  `MonotoneEquation.not_polyakCritSeq_isBigO_inv_add`,
  `MonotoneEquation.not_polyakCritSeq_isBigO_inv_natCast`.

## References

* Radu Ioan Boț, Dang-Khoa Nguyen, *Tikhonov regularization of monotone operator flows not only
  ensures strong convergence of the trajectories but also speeds up the vanishing of the
  residuals*, arXiv:2406.00852 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MonotoneEquation

/-! ### Section 1: Suzuki's Banach-Space Sequence Lemma -/

section SeminormedBounds

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma exists_pos_forall_norm_sub_le
    {x w : ℕ → E} (hx : Bornology.IsBounded (Set.range x))
    (hw : Bornology.IsBounded (Set.range w)) :
    ∃ M : ℝ, 0 < M ∧ ∀ r s : ℕ, ‖w r - x s‖ ≤ M := by
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.1 hx
  obtain ⟨Rw, hRw⟩ := isBounded_iff_forall_norm_le.1 hw
  refine ⟨max 1 (Rw + Rx), by positivity, fun r s ↦ ?_⟩
  exact (norm_sub_le (w r) (x s)).trans
    ((add_le_add (hRw (w r) ⟨r, rfl⟩) (hRx (x s) ⟨s, rfl⟩)).trans (le_max_right 1 (Rw + Rx)))

/-- Boundedness of `Set.range x` and `Set.range w` guarantees that `fun k ↦ ‖w k - x k‖` is
bounded both above and below along `atTop`. -/
theorem isBoundedUnder_norm_sub_of_isBounded
    {x w : ℕ → E} (hx : Bornology.IsBounded (Set.range x))
    (hw : Bornology.IsBounded (Set.range w)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖w k - x k‖) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖w k - x k‖) := by
  obtain ⟨M, _, hM⟩ := exists_pos_forall_norm_sub_le hx hw
  exact ⟨⟨M, eventually_map.2 (Eventually.of_forall fun k ↦ hM k k)⟩,
    ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩⟩

/-- Boundedness of `Set.range x` and `Set.range w` guarantees that the step-norm difference
`fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖` is bounded both above and below along `atTop`,
preventing `ConditionallyCompleteLinearOrder` fallback values in `Filter.limsup`. -/
theorem isBoundedUnder_norm_step_diff_of_isBounded
    {x w : ℕ → E} (hx : Bornology.IsBounded (Set.range x))
    (hw : Bornology.IsBounded (Set.range w)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) := by
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.1 hx
  obtain ⟨Rw, hRw⟩ := isBounded_iff_forall_norm_le.1 hw
  refine ⟨⟨2 * Rw, eventually_map.2 (Eventually.of_forall fun k ↦ ?_)⟩,
    ⟨-(2 * Rx), eventually_map.2 (Eventually.of_forall fun k ↦ ?_)⟩⟩
  · change ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖ ≤ 2 * Rw
    linarith [norm_sub_le (w (k + 1)) (w k), hRw _ ⟨k + 1, rfl⟩, hRw _ ⟨k, rfl⟩,
      norm_nonneg (x (k + 1) - x k)]
  · change -(2 * Rx) ≤ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖
    linarith [norm_sub_le (x (k + 1)) (x k), hRx _ ⟨k + 1, rfl⟩, hRx _ ⟨k, rfl⟩,
      norm_nonneg (w (k + 1) - w k)]

private lemma norm_sub_le_sum_Ico (w : ℕ → E) (k : ℕ) {i n : ℕ} (hin : i ≤ n) :
    ‖w (k + n) - w (k + i)‖ ≤ ∑ ℓ ∈ Finset.Ico i n, ‖w (k + ℓ + 1) - w (k + ℓ)‖ := by
  induction n, hin using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ← Nat.add_assoc]
    linarith [norm_sub_le_norm_sub_add_norm_sub (w (k + m + 1)) (w (k + m)) (w (k + i))]

end SeminormedBounds

section SuzukiSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private def suzukiProd (θ : ℕ → ℝ) (k n i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico i n, (1 - θ (k + j))

private lemma suzukiProd_self (θ : ℕ → ℝ) (k n : ℕ) : suzukiProd θ k n n = 1 := by
  simp [suzukiProd]

private lemma suzukiProd_eq_mul_succ (θ : ℕ → ℝ) (k : ℕ) {n i : ℕ} (hi : i < n) :
    suzukiProd θ k n i = (1 - θ (k + i)) * suzukiProd θ k n (i + 1) := by
  unfold suzukiProd
  rw [← Finset.insert_Ico_succ_left_eq_Ico hi, Finset.prod_insert (by simp)]
  rfl

private lemma suzukiProd_succ_sub (θ : ℕ → ℝ) (k : ℕ) {n i : ℕ} (hi : i < n) :
    suzukiProd θ k n (i + 1) - suzukiProd θ k n i =
      θ (k + i) * suzukiProd θ k n (i + 1) := by
  rw [suzukiProd_eq_mul_succ θ k hi]
  ring

private lemma suzukiProd_nonneg {θ : ℕ → ℝ} {k n : ℕ}
    (hθ : ∀ j < n, θ (k + j) ≤ 1) (i : ℕ) :
    0 ≤ suzukiProd θ k n i :=
  Finset.prod_nonneg fun j hj ↦ by linarith [hθ j (Finset.mem_Ico.1 hj).2]

private lemma pow_one_sub_le_suzukiProd_zero {θ : ℕ → ℝ} {b : ℝ} {k n : ℕ}
    (hb : b ≤ 1) (hθ : ∀ j < n, θ (k + j) ≤ b) :
    (1 - b) ^ n ≤ suzukiProd θ k n 0 := by
  calc (1 - b) ^ n
      = ∏ _j ∈ Finset.Ico 0 n, (1 - b) := by simp
    _ ≤ ∏ j ∈ Finset.Ico 0 n, (1 - θ (k + j)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by linarith)
          fun j hj ↦ by linarith [hθ j (Finset.mem_Ico.1 hj).2]
    _ = suzukiProd θ k n 0 := rfl

private lemma suzuki_weighted_sum_eq (θ : ℕ → ℝ) (k n : ℕ) :
    ∑ i ∈ Finset.range n,
        (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) *
          (∑ ℓ ∈ Finset.Ico i n, θ (k + ℓ)) =
      1 - suzukiProd θ k n 0 * (1 + ∑ ℓ ∈ Finset.range n, θ (k + ℓ)) := by
  let F : ℕ → ℝ := fun i ↦ suzukiProd θ k n i * (1 + ∑ ℓ ∈ Finset.Ico i n, θ (k + ℓ))
  have hstep : ∀ i ∈ Finset.range n,
      (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) * (∑ ℓ ∈ Finset.Ico i n, θ (k + ℓ)) =
        F (i + 1) - F i := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.1 hi
    have hsum : ∑ ℓ ∈ Finset.Ico i n, θ (k + ℓ) =
        θ (k + i) + ∑ ℓ ∈ Finset.Ico (i + 1) n, θ (k + ℓ) := by
      rw [← Finset.insert_Ico_succ_left_eq_Ico hi_lt, Finset.sum_insert (by simp)]
      rfl
    dsimp [F]
    rw [hsum, suzukiProd_eq_mul_succ θ k hi_lt]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub F n]
  simp [F, suzukiProd_self, Nat.Ico_zero_eq_range]

private lemma suzuki_step_sub_eq
    {x w : ℕ → E} {θ : ℕ → ℝ}
    (hstep : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • w k) (r : ℕ) :
    x (r + 1) - x r = θ r • (w r - x r) := by
  rw [hstep r, sub_smul, one_smul, smul_sub]
  abel

private lemma suzuki_anchor_sub_step_eq
    {x w : ℕ → E} {θ : ℕ → ℝ}
    (hstep : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • w k) (z : E) (r : ℕ) :
    z - x (r + 1) = (1 - θ r) • (z - x r) + θ r • (z - w r) := by
  have hz : z = (1 - θ r) • z + θ r • z := by rw [← add_smul, sub_add_cancel, one_smul]
  rw [hstep r, smul_sub, smul_sub]
  nth_rw 1 [hz]
  abel

private lemma suzuki_norm_sub_telescoping
    {x w : ℕ → E} {θ : ℕ → ℝ}
    (hstep : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • w k)
    (k n : ℕ) (hθ : ∀ j < n, θ (k + j) ∈ Set.Icc 0 1) :
    ‖w (k + n) - x (k + n)‖ ≤
      suzukiProd θ k n 0 * ‖w (k + n) - x k‖ +
        ∑ i ∈ Finset.range n,
          (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) * ‖w (k + n) - w (k + i)‖ := by
  let G : ℕ → ℝ := fun i ↦ suzukiProd θ k n i * ‖w (k + n) - x (k + i)‖
  have hle : ∀ i ∈ Finset.range n,
      G (i + 1) - G i ≤
        (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) * ‖w (k + n) - w (k + i)‖ := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.1 hi
    obtain ⟨hθ0, hθ1⟩ := hθ i hi_lt
    have hq_nonneg : 0 ≤ suzukiProd θ k n (i + 1) :=
      suzukiProd_nonneg (fun j hj ↦ (hθ j hj).2) (i + 1)
    have htri : ‖w (k + n) - x (k + (i + 1))‖ ≤
        (1 - θ (k + i)) * ‖w (k + n) - x (k + i)‖ + θ (k + i) * ‖w (k + n) - w (k + i)‖ := by
      rw [← Nat.add_assoc, suzuki_anchor_sub_step_eq hstep (w (k + n)) (k + i)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
    have hmul := mul_le_mul_of_nonneg_left htri hq_nonneg
    dsimp [G]
    rw [suzukiProd_eq_mul_succ θ k hi_lt]
    linarith
  have hsum := Finset.sum_le_sum hle
  rw [Finset.sum_range_sub G n] at hsum
  dsimp [G] at hsum
  rw [suzukiProd_self, one_mul] at hsum
  linarith

/-- Suzuki's Banach-space sequence lemma under eventual strict interior bounds
`∀ᶠ k in atTop, θ k ∈ Set.Icc a b` with `0 < a` and `b < 1`. -/
theorem suzuki_tendsto_norm_sub_zero_of_eventually_Icc
    {x w : ℕ → E} {θ : ℕ → ℝ} {a b : ℝ}
    (hx : Bornology.IsBounded (Set.range x))
    (hw : Bornology.IsBounded (Set.range w))
    (ha : 0 < a) (hb : b < 1)
    (hθ : ∀ᶠ k in atTop, θ k ∈ Set.Icc a b)
    (hstep : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • w k)
    (hdiff : Filter.limsup (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) atTop ≤ 0) :
    Tendsto (fun k ↦ ‖w k - x k‖) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := exists_pos_forall_norm_sub_le hx hw
  obtain ⟨hu_above, hu_below⟩ := isBoundedUnder_norm_sub_of_isBounded hx hw
  obtain ⟨hd_above, _⟩ := isBoundedUnder_norm_step_diff_of_isBounded hx hw
  set u : ℕ → ℝ := fun k ↦ ‖w k - x k‖
  set c : ℝ := Filter.limsup u atTop
  have hliminf_nonneg : 0 ≤ Filter.liminf u atTop :=
    le_liminf_of_le hu_above.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ norm_nonneg _)
  suffices hc_le : c ≤ 0 from
    tendsto_of_le_liminf_of_limsup_le hliminf_nonneg hc_le hu_above hu_below
  by_contra hc_pos_neg
  have hc_pos : 0 < c := lt_of_not_ge hc_pos_neg
  obtain ⟨n_raw, hn_raw⟩ := exists_nat_gt ((M + 1) / (c * a))
  set n : ℕ := max 1 n_raw
  have hn_arch : M + 1 < c * (1 + (n : ℝ) * a) := by
    have hn_gt : (M + 1) / (c * a) < (n : ℝ) :=
      hn_raw.trans_le (by exact_mod_cast le_max_right 1 n_raw)
    linarith [(div_lt_iff₀ (mul_pos hc_pos ha)).1 hn_gt]
  have h1b_pos : 0 < 1 - b := sub_pos.2 hb
  set δ : ℝ := (1 - b) ^ n / (2 * ((n : ℝ) + 2))
  have hδ_pos : 0 < δ := by positivity
  have hu_ev : ∀ᶠ r in atTop, u r < c + δ :=
    eventually_lt_of_limsup_lt (by linarith : c < c + δ) hu_above
  have hd_ev : ∀ᶠ r in atTop, ‖w (r + 1) - w r‖ - ‖x (r + 1) - x r‖ < δ :=
    eventually_lt_of_limsup_lt (hdiff.trans_lt hδ_pos) hd_above
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hθ.and (hu_ev.and hd_ev))
  obtain ⟨m, hm_ge, hm_gt⟩ := Filter.frequently_atTop.1
    (frequently_lt_of_lt_limsup hu_below.isCoboundedUnder_le (by linarith : c - δ < c)) (k₀ + n)
  set k : ℕ := m - n
  have hkn : k + n = m := by omega
  have hθ_k : ∀ j < n, θ (k + j) ∈ Set.Icc a b := fun j _ ↦ (hk₀ (k + j) (by omega)).1
  have hθ_Icc01 : ∀ j < n, θ (k + j) ∈ Set.Icc 0 1 := fun j hj ↦
    ⟨ha.le.trans (hθ_k j hj).1, (hθ_k j hj).2.trans hb.le⟩
  have hQ0_ge : (1 - b) ^ n ≤ suzukiProd θ k n 0 :=
    pow_one_sub_le_suzukiProd_zero hb.le (fun j hj ↦ (hθ_k j hj).2)
  have hQ0_pos : 0 < suzukiProd θ k n 0 := (pow_pos h1b_pos n).trans_le hQ0_ge
  have hdiff_Q_nonneg : ∀ i < n, 0 ≤ suzukiProd θ k n (i + 1) - suzukiProd θ k n i := fun i hi ↦ by
    rw [suzukiProd_succ_sub θ k hi]
    exact mul_nonneg (hθ_Icc01 i hi).1
      (suzukiProd_nonneg (fun j hj ↦ (hθ_Icc01 j hj).2) (i + 1))
  have hw_bound : ∀ i < n,
      ‖w (k + n) - w (k + i)‖ ≤ (c + δ) * (∑ ℓ ∈ Finset.Ico i n, θ (k + ℓ)) + (n : ℝ) * δ := by
    intro i hi
    have hterm : ∀ ℓ ∈ Finset.Ico i n,
        ‖w (k + ℓ + 1) - w (k + ℓ)‖ ≤ (c + δ) * θ (k + ℓ) + δ := by
      intro ℓ _
      obtain ⟨hθr, hur, hdr⟩ := hk₀ (k + ℓ) (by omega)
      have hx_le : ‖x (k + ℓ + 1) - x (k + ℓ)‖ ≤ (c + δ) * θ (k + ℓ) := by
        rw [suzuki_step_sub_eq hstep (k + ℓ), norm_smul, Real.norm_of_nonneg (ha.le.trans hθr.1),
          mul_comm]
        exact mul_le_mul_of_nonneg_right hur.le (ha.le.trans hθr.1)
      linarith
    have hsum_le := (norm_sub_le_sum_Ico w k hi.le).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul] at hsum_le
    linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n i :
      ((n - i : ℕ) : ℝ) ≤ (n : ℝ)) hδ_pos.le]
  let S : ℝ := ∑ i ∈ Finset.range n,
      (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) * (∑ ℓ ∈ Finset.Ico i n, θ (k + ℓ))
  have hsum_θ_ge : (n : ℝ) * a ≤ ∑ ℓ ∈ Finset.range n, θ (k + ℓ) := by
    calc (n : ℝ) * a = ∑ _ℓ ∈ Finset.range n, a := by simp
      _ ≤ ∑ ℓ ∈ Finset.range n, θ (k + ℓ) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ (hθ_k ℓ (Finset.mem_range.1 hℓ)).1
  have hS_le_na : S ≤ 1 - suzukiProd θ k n 0 * (1 + (n : ℝ) * a) := by
    rw [show S = _ from suzuki_weighted_sum_eq θ k n]; nlinarith
  have hS_le_one : S ≤ 1 := by
    linarith [(by positivity : 0 ≤ suzukiProd θ k n 0 * (1 + (n : ℝ) * a))]
  have hQ_tel : ∑ i ∈ Finset.range n, (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) =
      1 - suzukiProd θ k n 0 := by
    rw [Finset.sum_range_sub (fun i ↦ suzukiProd θ k n i) n, suzukiProd_self]
  have hmain := suzuki_norm_sub_telescoping hstep k n hθ_Icc01
  have hsum_w :
      ∑ i ∈ Finset.range n,
          (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) * ‖w (k + n) - w (k + i)‖ ≤
        (c + δ) * S + (n : ℝ) * δ * (1 - suzukiProd θ k n 0) := by
    calc ∑ i ∈ Finset.range n,
          (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) * ‖w (k + n) - w (k + i)‖
        ≤ ∑ i ∈ Finset.range n,
            (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) *
              ((c + δ) * (∑ ℓ ∈ Finset.Ico i n, θ (k + ℓ)) + (n : ℝ) * δ) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (hw_bound i (Finset.mem_range.1 hi)) (hdiff_Q_nonneg i (Finset.mem_range.1 hi))
      _ = (c + δ) * S + (n : ℝ) * δ * (1 - suzukiProd θ k n 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← hQ_tel, ← Finset.sum_mul]
          have hcomm : ∀ i ∈ Finset.range n,
              (suzukiProd θ k n (i + 1) - suzukiProd θ k n i) *
                ((c + δ) * ∑ ℓ ∈ Finset.Ico i n, θ (k + ℓ)) =
              (c + δ) * ((suzukiProd θ k n (i + 1) - suzukiProd θ k n i) *
                ∑ ℓ ∈ Finset.Ico i n, θ (k + ℓ)) := fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hcomm, ← Finset.mul_sum]
          ring
  have hu_kn_le : u (k + n) ≤
      suzukiProd θ k n 0 * M + c * (1 - suzukiProd θ k n 0 * (1 + (n : ℝ) * a)) +
        ((n : ℝ) + 1) * δ := by
    have h1 : suzukiProd θ k n 0 * ‖w (k + n) - x k‖ ≤ suzukiProd θ k n 0 * M :=
      mul_le_mul_of_nonneg_left (hM (k + n) k) hQ0_pos.le
    have h2 : (c + δ) * S ≤ c * (1 - suzukiProd θ k n 0 * (1 + (n : ℝ) * a)) + δ := by nlinarith
    have h3 : (n : ℝ) * δ * (1 - suzukiProd θ k n 0) ≤ (n : ℝ) * δ :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    dsimp [u]; linarith
  have hu_kn_ge : c - δ < u (k + n) := by rwa [hkn]
  have hQ_lower : (1 - b) ^ n ≤ suzukiProd θ k n 0 * (c * (1 + (n : ℝ) * a) - M) := by
    calc (1 - b) ^ n = (1 - b) ^ n * 1 := (mul_one _).symm
      _ ≤ suzukiProd θ k n 0 * (c * (1 + (n : ℝ) * a) - M) :=
          mul_le_mul hQ0_ge (by linarith) zero_le_one hQ0_pos.le
  have hδ_eval : ((n : ℝ) + 2) * δ = (1 - b) ^ n / 2 := by dsimp [δ]; field_simp
  linarith [pow_pos h1b_pos n]

/-- **Suzuki's Sequence Lemma**: for bounded sequences `x, w : ℕ → E` in a real seminormed space
and weights `θ : ℕ → ℝ` in `[0, 1]` satisfying `0 < liminf θ` and `limsup θ < 1`, if
`x (k + 1) = (1 - θ k) • x k + θ k • w k` and
`limsup (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) atTop ≤ 0`, then `‖w k - x k‖ → 0`. -/
theorem suzuki_tendsto_norm_sub_zero
    {x w : ℕ → E} {θ : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x))
    (hw : Bornology.IsBounded (Set.range w))
    (hθ_mem : ∀ k, θ k ∈ Set.Icc 0 1)
    (hθ_liminf : 0 < Filter.liminf θ atTop)
    (hθ_limsup : Filter.limsup θ atTop < 1)
    (hstep : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • w k)
    (hdiff : Filter.limsup (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) atTop ≤ 0) :
    Tendsto (fun k ↦ ‖w k - x k‖) atTop (𝓝 0) := by
  have hθ_below : IsBoundedUnder (· ≥ ·) atTop θ :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun k ↦ (hθ_mem k).1)⟩
  have hθ_above : IsBoundedUnder (· ≤ ·) atTop θ :=
    ⟨1, eventually_map.2 (Eventually.of_forall fun k ↦ (hθ_mem k).2)⟩
  have ha_ev : ∀ᶠ k in atTop, Filter.liminf θ atTop / 2 < θ k :=
    eventually_lt_of_lt_liminf (by linarith) hθ_below
  have hb_ev : ∀ᶠ k in atTop, θ k < (Filter.limsup θ atTop + 1) / 2 :=
    eventually_lt_of_limsup_lt (by linarith) hθ_above
  refine suzuki_tendsto_norm_sub_zero_of_eventually_Icc
    (a := Filter.liminf θ atTop / 2) (b := (Filter.limsup θ atTop + 1) / 2)
    hx hw (by positivity) (by linarith) ?_ hstep hdiff
  exact (ha_ev.and hb_ev).mono fun _ hk ↦ ⟨hk.1.le, hk.2.le⟩

end SuzukiSeminormed

section SuzukiNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normed-space corollary of `suzuki_tendsto_norm_sub_zero_of_eventually_Icc` yielding
`w k - x k → 0` under eventual interior bounds on `θ`. -/
theorem suzuki_tendsto_sub_zero_of_eventually_Icc
    {x w : ℕ → E} {θ : ℕ → ℝ} {a b : ℝ}
    (hx : Bornology.IsBounded (Set.range x))
    (hw : Bornology.IsBounded (Set.range w))
    (ha : 0 < a) (hb : b < 1)
    (hθ : ∀ᶠ k in atTop, θ k ∈ Set.Icc a b)
    (hstep : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • w k)
    (hdiff : Filter.limsup (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) atTop ≤ 0) :
    Tendsto (fun k ↦ w k - x k) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2
    (suzuki_tendsto_norm_sub_zero_of_eventually_Icc hx hw ha hb hθ hstep hdiff)

/-- Normed-space corollary of Suzuki's sequence lemma yielding `w k - x k → 0` under
`0 < liminf θ` and `limsup θ < 1`. -/
theorem suzuki_tendsto_sub_zero
    {x w : ℕ → E} {θ : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x))
    (hw : Bornology.IsBounded (Set.range w))
    (hθ_mem : ∀ k, θ k ∈ Set.Icc 0 1)
    (hθ_liminf : 0 < Filter.liminf θ atTop)
    (hθ_limsup : Filter.limsup θ atTop < 1)
    (hstep : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • w k)
    (hdiff : Filter.limsup (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) atTop ≤ 0) :
    Tendsto (fun k ↦ w k - x k) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2
    (suzuki_tendsto_norm_sub_zero hx hw hθ_mem hθ_liminf hθ_limsup hstep hdiff)

end SuzukiNormed

/-! ### Section 2: Polyak's Power-Law Contraction-Perturbation Recurrences -/

section PolyakPowerLaw

private lemma add_one_div_sub_one_le {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + b + 1) / ((k : ℝ) + b - 1) ≤ (b + 2) / b := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by linarith) hb]
  nlinarith

private lemma add_div_sub_one_le {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + b) / ((k : ℝ) + b - 1) ≤ (b + 1) / b := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by linarith) hb]
  nlinarith

private lemma isBigO_of_forall_ge_le {ξ g : ℕ → ℝ} {k₀ : ℕ} {C : ℝ}
    (hξ : ∀ k ≥ k₀, 0 ≤ ξ k) (hg : ∀ k ≥ k₀, 0 ≤ g k)
    (hle : ∀ k ≥ k₀, ξ k ≤ C * g k) :
    ξ =O[atTop] g := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (hξ k hk), Real.norm_of_nonneg (hg k hk)]
  exact hle k hk

/-! #### Part (1): Sub-unit exponent `0 < q < 1` -/

/-- Polyak's power-law recurrence bound for sub-unit exponent `0 < q < 1`: if `0 < b`, `0 ≤ d`,
`0 < c < b ^ q`, and `ξ (k + 1) ≤ (1 - c / (k + b) ^ q) * ξ k + d / ((k + b) ^ q * (k + b - 1))`
for all `k ≥ 1`, then there exists `C ≥ 0` such that `ξ k ≤ C / (k + b)` for all `k ≥ 1`. -/
theorem polyak_exists_bound_of_rpow_lt_one
    {ξ : ℕ → ℝ} {b c d q : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hc₀ : 0 < c) (hcb : c < b ^ q)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b) ^ q) * ξ k +
      d / (((k : ℝ) + b) ^ q * ((k : ℝ) + b - 1))) :
    ∃ C ≥ 0, ∀ k ≥ 1, ξ k ≤ C / ((k : ℝ) + b) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq₁
  set k₁ : ℕ := max 1 ⌈(2 / c) ^ (1 / (1 - q))⌉₊
  have hk₁_ge_one : 1 ≤ k₁ := le_max_left 1 _
  set M₁ : ℝ := max (((k₁ : ℝ) + b) * ξ k₁) (2 * d * (b + 2) / (c * b))
  have hM₁_nonneg : 0 ≤ M₁ := le_trans (by positivity) (le_max_right _ _)
  have htail : ∀ k ≥ k₁, ((k : ℝ) + b) * ξ k ≤ M₁ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ m hm ih =>
      have hm1 : 1 ≤ m := hk₁_ge_one.trans hm
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      set t : ℝ := (m : ℝ) + b
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
      have hctq : c < t ^ q := hcb.trans (Real.rpow_lt_rpow hb.le (by dsimp [t]; linarith) hq₀)
      have hhalf_pos : 0 ≤ 1 - (c / 2) / t ^ q := by
        rw [sub_nonneg, div_le_one htq_pos]; linarith
      have harch : t ^ q ≤ (c / 2) * t := by
        have ht_ge_pow : (2 / c) ^ (1 / (1 - q)) ≤ t := by
          have hceil : (2 / c) ^ (1 / (1 - q)) ≤ (⌈(2 / c) ^ (1 / (1 - q))⌉₊ : ℝ) :=
            Nat.le_ceil _
          have hk1_le : (⌈(2 / c) ^ (1 / (1 - q))⌉₊ : ℝ) ≤ (k₁ : ℝ) := by
            exact_mod_cast le_max_right 1 _
          have hm_le : (k₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          dsimp [t]; linarith
        have hrpow := Real.rpow_le_rpow (by positivity) ht_ge_pow h1q.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1q.ne', Real.rpow_one] at hrpow
        have hmul := mul_le_mul_of_nonneg_right hrpow htq_pos.le
        rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ c / 2)
        have hid : (c / 2) * ((2 / c) * t ^ q) = t ^ q := by field_simp
        linarith
      have hcoeff : (t + 1) * (1 - c / t ^ q) ≤ (1 - (c / 2) / t ^ q) * t := by
        have hnum : (t + 1) * (t ^ q - c) ≤ t * (t ^ q - c / 2) := by nlinarith
        have hdiv := (div_le_div_iff_of_pos_right htq_pos).2 hnum
        have hlhs : (t + 1) * (1 - c / t ^ q) = (t + 1) * (t ^ q - c) / t ^ q := by field_simp
        have hrhs : (1 - (c / 2) / t ^ q) * t = t * (t ^ q - c / 2) / t ^ q := by field_simp
        linarith
      have hpert : (t + 1) * (d / (t ^ q * (t - 1))) ≤ (d * (b + 2) / b) / t ^ q := by
        have h1 : (t + 1) * (d / (t ^ q * (t - 1))) = d * ((t + 1) / (t - 1)) / t ^ q := by
          field_simp
        rw [h1]
        refine div_le_div_of_nonneg_right ?_ htq_pos.le
        have hmul := mul_le_mul_of_nonneg_left (add_one_div_sub_one_le hb hm1) hd
        rwa [← mul_div_assoc d (b + 2) b] at hmul
      have hstep_m := mul_le_mul_of_nonneg_left (hrec m hm1) (by linarith : 0 ≤ t + 1)
      have hterm1 : (t + 1) * ((1 - c / t ^ q) * ξ m) ≤ (1 - (c / 2) / t ^ q) * M₁ := by
        calc (t + 1) * ((1 - c / t ^ q) * ξ m)
            = ((t + 1) * (1 - c / t ^ q)) * ξ m := by ring
          _ ≤ ((1 - (c / 2) / t ^ q) * t) * ξ m := mul_le_mul_of_nonneg_right hcoeff (hξ m hm1)
          _ = (1 - (c / 2) / t ^ q) * (t * ξ m) := by ring
          _ ≤ (1 - (c / 2) / t ^ q) * M₁ := mul_le_mul_of_nonneg_left ih hhalf_pos
      have hterm2 : (d * (b + 2) / b) / t ^ q ≤ ((c / 2) / t ^ q) * M₁ := by
        have heq : (d * (b + 2) / b) / t ^ q =
            ((c / 2) / t ^ q) * (2 * d * (b + 2) / (c * b)) := by field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have hcast : (((m + 1 : ℕ) : ℝ) + b) = t + 1 := by dsimp [t]; push_cast; ring
      rw [hcast]
      linarith
  have hfin_ne : (Finset.Icc 1 k₁).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk₁_ge_one⟩⟩
  set M₀ : ℝ := (Finset.Icc 1 k₁).sup' hfin_ne (fun j ↦ ((j : ℝ) + b) * ξ j)
  set C : ℝ := max M₀ M₁
  refine ⟨C, hM₁_nonneg.trans (le_max_right M₀ M₁), fun k hk ↦ ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < (k : ℝ) + b), mul_comm]
  by_cases hle : k ≤ k₁
  · exact (Finset.le_sup' (fun j : ℕ ↦ ((j : ℝ) + b) * ξ j)
      (Finset.mem_Icc.2 ⟨hk, hle⟩)).trans (le_max_left M₀ M₁)
  · exact (htail k (by omega)).trans (le_max_right M₀ M₁)

/-- Asymptotic `O((k + b)⁻¹)` decay for Polyak's sub-unit power-law recurrence (`0 < q < 1`). -/
theorem polyak_isBigO_inv_of_rpow_lt_one
    {ξ : ℕ → ℝ} {b c d q : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hc₀ : 0 < c) (hcb : c < b ^ q)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b) ^ q) * ξ k +
      d / (((k : ℝ) + b) ^ q * ((k : ℝ) + b - 1))) :
    (fun k : ℕ ↦ ξ k) =O[atTop] (fun k : ℕ ↦ 1 / ((k : ℝ) + b)) := by
  obtain ⟨C, _, hC⟩ := polyak_exists_bound_of_rpow_lt_one hξ hb hd hq₀ hq₁ hc₀ hcb hrec
  exact isBigO_of_forall_ge_le (k₀ := 1) hξ (fun _ _ ↦ by positivity)
    fun k hk ↦ (hC k hk).trans_eq (by ring)

/-- Asymptotic `O(k⁻¹)` decay for Polyak's sub-unit power-law recurrence (`0 < q < 1`). -/
theorem polyak_isBigO_inv_natCast_of_rpow_lt_one
    {ξ : ℕ → ℝ} {b c d q : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hc₀ : 0 < c) (hcb : c < b ^ q)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b) ^ q) * ξ k +
      d / (((k : ℝ) + b) ^ q * ((k : ℝ) + b - 1))) :
    (fun k : ℕ ↦ ξ k) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨C, hC_nonneg, hC⟩ := polyak_exists_bound_of_rpow_lt_one hξ hb hd hq₀ hq₁ hc₀ hcb hrec
  refine isBigO_of_forall_ge_le (k₀ := 1) (C := C) hξ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact (hC k hk).trans ((div_le_div_of_nonneg_left hC_nonneg hk_pos (by linarith)).trans_eq
    (by ring))

/-! #### Part (2), Case 1: Unit exponent `q = 1`, supercritical contraction `1 < c < b` -/

/-- Explicit inductive bound
`((k : ℝ) + b) * ξ k ≤ max ((1 + b) * ξ 1) (d * (b + 2) / ((c - 1) * b))`
for Polyak's unit-exponent recurrence in the supercritical regime `1 < c < b`. -/
theorem polyak_mul_le_max_of_one_lt
    {ξ : ℕ → ℝ} {b c d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hc₁ : 1 < c) (hcb : c < b)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) + b) * ξ k ≤ max ((1 + b) * ξ 1) (d * (b + 2) / ((c - 1) * b)) := by
  set C : ℝ := max ((1 + b) * ξ 1) (d * (b + 2) / ((c - 1) * b))
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => push_cast; exact le_max_left _ _
  | succ m hm ih =>
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    set t : ℝ := (m : ℝ) + b
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hc1_pos : 0 < c - 1 := sub_pos.2 hc₁
    have hcoeff_nonneg : 0 ≤ 1 - (c - 1) / t := by
      rw [sub_nonneg, div_le_one ht_pos]; dsimp [t]; linarith
    have hcoeff : (t + 1) * (1 - c / t) ≤ (1 - (c - 1) / t) * t := by
      have hid : (t + 1) * (1 - c / t) = (1 - (c - 1) / t) * t - c / t := by field_simp; ring
      linarith [(by positivity : 0 ≤ c / t)]
    have hstep := mul_le_mul_of_nonneg_left (hrec m hm) (by linarith : 0 ≤ t + 1)
    have hterm1 : (t + 1) * ((1 - c / t) * ξ m) ≤ (1 - (c - 1) / t) * C := by
      calc (t + 1) * ((1 - c / t) * ξ m)
          = ((t + 1) * (1 - c / t)) * ξ m := by ring
        _ ≤ ((1 - (c - 1) / t) * t) * ξ m := mul_le_mul_of_nonneg_right hcoeff (hξ m hm)
        _ = (1 - (c - 1) / t) * (t * ξ m) := by ring
        _ ≤ (1 - (c - 1) / t) * C := mul_le_mul_of_nonneg_left ih hcoeff_nonneg
    have hterm2 : (t + 1) * (d / (t * (t - 1))) ≤ ((c - 1) / t) * C := by
      have h1 : (t + 1) * (d / (t * (t - 1))) = d * ((t + 1) / (t - 1)) / t := by field_simp
      rw [h1]
      have hfrac := mul_le_mul_of_nonneg_left (add_one_div_sub_one_le hb hm) hd
      rw [← mul_div_assoc d (b + 2) b] at hfrac
      have hdiv := div_le_div_of_nonneg_right hfrac ht_pos.le
      have heq : (d * (b + 2) / b) / t =
          ((c - 1) / t) * (d * (b + 2) / ((c - 1) * b)) := by field_simp
      exact hdiv.trans (heq.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    have hcast : (((m + 1 : ℕ) : ℝ) + b) = t + 1 := by dsimp [t]; push_cast; ring
    rw [hcast]
    linarith

/-- Explicit `C / (k + b)` bound for Polyak's unit-exponent recurrence when `1 < c < b`. -/
theorem polyak_exists_bound_of_one_lt
    {ξ : ℕ → ℝ} {b c d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hc₁ : 1 < c) (hcb : c < b)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    ∃ C ≥ 0, ∀ k ≥ 1, ξ k ≤ C / ((k : ℝ) + b) := by
  have hc1_pos : 0 < c - 1 := sub_pos.2 hc₁
  refine ⟨max ((1 + b) * ξ 1) (d * (b + 2) / ((c - 1) * b)),
    le_trans (by positivity) (le_max_right _ _), fun k hk ↦ ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < (k : ℝ) + b), mul_comm]
  exact polyak_mul_le_max_of_one_lt hξ hb hd hc₁ hcb hrec k hk

/-- Asymptotic `O((k + b)⁻¹)` decay for Polyak's unit-exponent recurrence when `1 < c < b`. -/
theorem polyak_isBigO_inv_of_one_lt
    {ξ : ℕ → ℝ} {b c d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hc₁ : 1 < c) (hcb : c < b)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    (fun k : ℕ ↦ ξ k) =O[atTop] (fun k : ℕ ↦ 1 / ((k : ℝ) + b)) := by
  obtain ⟨C, _, hC⟩ := polyak_exists_bound_of_one_lt hξ hb hd hc₁ hcb hrec
  exact isBigO_of_forall_ge_le (k₀ := 1) hξ (fun _ _ ↦ by positivity)
    fun k hk ↦ (hC k hk).trans_eq (by ring)

/-- Asymptotic `O(k⁻¹)` decay for Polyak's unit-exponent recurrence when `1 < c < b`. -/
theorem polyak_isBigO_inv_natCast_of_one_lt
    {ξ : ℕ → ℝ} {b c d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hc₁ : 1 < c) (hcb : c < b)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    (fun k : ℕ ↦ ξ k) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨C, hC_nonneg, hC⟩ := polyak_exists_bound_of_one_lt hξ hb hd hc₁ hcb hrec
  refine isBigO_of_forall_ge_le (k₀ := 1) (C := C) hξ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact (hC k hk).trans ((div_le_div_of_nonneg_left hC_nonneg hk_pos (by linarith)).trans_eq
    (by ring))

/-! #### Part (2), Case 2: Unit exponent `q = 1`, critical contraction `c = 1` -/

/-- Telescoping harmonic-type upper bound on `((k : ℝ) + b) * ξ k` for Polyak's critical
contraction recurrence (`q = 1, c = 1`). -/
theorem polyak_mul_le_add_sum_of_eq_one
    {ξ : ℕ → ℝ} {b d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - 1 / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    ∀ k : ℕ, 1 ≤ k → ((k : ℝ) + b) * ξ k ≤
      (1 + b) * ξ 1 + (d * (b + 2) / b) * ∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + b) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    set t : ℝ := (m : ℝ) + b
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hcoeff : (t + 1) * (1 - 1 / t) ≤ t := by
      have hid : (t + 1) * (1 - 1 / t) = t - 1 / t := by field_simp; ring
      linarith [(by positivity : 0 < 1 / t)]
    have hstep := mul_le_mul_of_nonneg_left (hrec m hm) (by linarith : 0 ≤ t + 1)
    have hterm1 : (t + 1) * ((1 - 1 / t) * ξ m) ≤ t * ξ m := by
      calc (t + 1) * ((1 - 1 / t) * ξ m)
          = ((t + 1) * (1 - 1 / t)) * ξ m := by ring
        _ ≤ t * ξ m := mul_le_mul_of_nonneg_right hcoeff (hξ m hm)
    have hterm2 : (t + 1) * (d / (t * (t - 1))) ≤ (d * (b + 2) / b) * (1 / t) := by
      have h1 : (t + 1) * (d / (t * (t - 1))) = d * ((t + 1) / (t - 1)) / t := by field_simp
      rw [h1]
      have hfrac := mul_le_mul_of_nonneg_left (add_one_div_sub_one_le hb hm) hd
      rw [← mul_div_assoc d (b + 2) b] at hfrac
      exact (div_le_div_of_nonneg_right hfrac ht_pos.le).trans_eq (by ring)
    have hcast : (((m + 1 : ℕ) : ℝ) + b) = t + 1 := by dsimp [t]; push_cast; ring
    rw [Finset.sum_Ico_succ_top hm, mul_add, hcast]
    linarith

private lemma sum_Ico_one_div_add_le_two_mul_log {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + b) ≤ 2 * Real.log (k : ℝ) := by
  have hterm : ∀ j ∈ Finset.Ico 1 k,
      1 / ((j : ℝ) + b) ≤ 2 * (Real.log (((j + 1 : ℕ) : ℝ)) - Real.log (j : ℝ)) := by
    intro j hj
    have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have h1 : 1 / ((j : ℝ) + b) ≤ 2 * (1 / ((j : ℝ) + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hlog := Real.one_sub_inv_le_log_of_pos (x := ((j : ℝ) + 1) / (j : ℝ)) (by positivity)
    rw [inv_div, Real.log_div (by positivity) hj_pos.ne'] at hlog
    have hsub : 1 - (j : ℝ) / ((j : ℝ) + 1) = 1 / ((j : ℝ) + 1) := by field_simp; ring
    rw [hsub] at hlog
    push_cast
    linarith
  calc ∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + b)
      ≤ ∑ j ∈ Finset.Ico 1 k, 2 * (Real.log (((j + 1 : ℕ) : ℝ)) - Real.log (j : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ j ∈ Finset.Ico 1 k, (Real.log (((j + 1 : ℕ) : ℝ)) - Real.log (j : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * (Real.log (k : ℝ) - Real.log ((1 : ℕ) : ℝ)) := by
        rw [Finset.sum_Ico_sub (fun m : ℕ ↦ Real.log (m : ℝ)) hk]
    _ = 2 * Real.log (k : ℝ) := by simp

/-- Explicit `C * log k / (k + b)` bound for Polyak's critical recurrence (`q = 1, c = 1`) for
all `k ≥ 2`. -/
theorem polyak_exists_bound_of_eq_one
    {ξ : ℕ → ℝ} {b d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - 1 / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    ∃ C ≥ 0, ∀ k ≥ 2, ξ k ≤ C * Real.log (k : ℝ) / ((k : ℝ) + b) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hξ1 : 0 ≤ ξ 1 := hξ 1 le_rfl
  set C : ℝ := (1 + b) * ξ 1 / Real.log 2 + 2 * (d * (b + 2) / b)
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hlog_le : Real.log 2 ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have h1 : (1 + b) * ξ 1 ≤ ((1 + b) * ξ 1 / Real.log 2) * Real.log (k : ℝ) := by
    have hdiv := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (1 + b) * ξ 1 / Real.log 2)
    rwa [div_mul_cancel₀ _ hlog2.ne'] at hdiv
  have h2 : (d * (b + 2) / b) * ∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + b) ≤
      2 * (d * (b + 2) / b) * Real.log (k : ℝ) := by
    have hsum := mul_le_mul_of_nonneg_left (sum_Ico_one_div_add_le_two_mul_log hb hk1)
      (by positivity : 0 ≤ d * (b + 2) / b)
    linarith
  have htel := polyak_mul_le_add_sum_of_eq_one hξ hb hd hrec k hk1
  rw [le_div_iff₀ (by positivity : 0 < (k : ℝ) + b), mul_comm]
  dsimp [C]
  linarith

/-- Asymptotic `O(log k / (k + b))` decay for Polyak's critical recurrence (`q = 1, c = 1`). -/
theorem polyak_isBigO_log_div_add_of_eq_one
    {ξ : ℕ → ℝ} {b d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - 1 / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    (fun k : ℕ ↦ ξ k) =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ) / ((k : ℝ) + b)) := by
  obtain ⟨C, _, hC⟩ := polyak_exists_bound_of_eq_one hξ hb hd hrec
  refine isBigO_of_forall_ge_le (k₀ := 2) (fun k hk ↦ hξ k (by omega)) (fun k _ ↦ ?_)
    fun k hk ↦ (hC k hk).trans_eq (by ring)
  exact div_nonneg (Real.log_natCast_nonneg k) (by positivity)

/-- Asymptotic `O(log k / k)` decay for Polyak's critical recurrence (`q = 1, c = 1`). -/
theorem polyak_isBigO_log_div_natCast_of_eq_one
    {ξ : ℕ → ℝ} {b d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - 1 / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    (fun k : ℕ ↦ ξ k) =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) := by
  obtain ⟨C, hC_nonneg, hC⟩ := polyak_exists_bound_of_eq_one hξ hb hd hrec
  refine isBigO_of_forall_ge_le (k₀ := 2) (C := C) (fun k hk ↦ hξ k (by omega))
    (fun k _ ↦ div_nonneg (Real.log_natCast_nonneg k) (Nat.cast_nonneg k)) fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  exact (hC k hk).trans ((div_le_div_of_nonneg_left (by positivity) hk_pos (by linarith)).trans_eq
    (by ring))

/-! #### Part (2), Case 3: Unit exponent `q = 1`, subcritical contraction `0 < c < 1` -/

private lemma add_one_rpow_le_rpow_mul {t c : ℝ} (ht : 0 < t) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (t + 1) ^ c ≤ t ^ c * (1 + c / t) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hc₀ (sub_nonneg.2 hc₁)
    (by positivity : 0 ≤ 1 + 1 / t) zero_le_one (add_sub_cancel c 1)
  rw [Real.one_rpow, mul_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm (Real.rpow_pos_of_pos ht c).le
  have hlhs : t ^ c * (1 + 1 / t) ^ c = (t + 1) ^ c := by
    rw [← Real.mul_rpow ht.le (by positivity), show t * (1 + 1 / t) = t + 1 by field_simp]
  have hrhs : c * (1 + 1 / t) + (1 - c) * 1 = 1 + c / t := by ring
  rwa [hlhs, hrhs] at hmul

/-- Telescoping bound on `((k : ℝ) + b) ^ c * ξ k` for Polyak's subcritical recurrence
(`q = 1, 0 < c < 1`). -/
theorem polyak_rpow_mul_le_add_sum_of_lt_one
    {ξ : ℕ → ℝ} {b c d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hc₀ : 0 < c) (hc₁ : c < 1)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    ∀ k : ℕ, 1 ≤ k → ((k : ℝ) + b) ^ c * ξ k ≤
      (1 + b) ^ c * ξ 1 +
        (d * 2 ^ c * (b + 1) / b) * ∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + b) ^ (2 - c) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    set t : ℝ := (m : ℝ) + b
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht1_pos : 0 < t - 1 := by dsimp [t]; linarith
    have h1ct_nonneg : 0 ≤ 1 - c / t := by
      rw [sub_nonneg, div_le_one ht_pos]; dsimp [t]; linarith
    have hcoeff : (t + 1) ^ c * (1 - c / t) ≤ t ^ c := by
      have hc2_nonneg : 0 ≤ c ^ 2 / t ^ 2 := by positivity
      calc (t + 1) ^ c * (1 - c / t)
          ≤ (t ^ c * (1 + c / t)) * (1 - c / t) :=
            mul_le_mul_of_nonneg_right (add_one_rpow_le_rpow_mul ht_pos hc₀.le hc₁.le) h1ct_nonneg
        _ = t ^ c * (1 - c ^ 2 / t ^ 2) := by field_simp; ring
        _ ≤ t ^ c * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos ht_pos c).le
        _ = t ^ c := mul_one _
    have hpert : (t + 1) ^ c * (d / (t * (t - 1))) ≤
        (d * 2 ^ c * (b + 1) / b) * (1 / t ^ (2 - c)) := by
      have ht1_le : (t + 1) ^ c ≤ 2 ^ c * t ^ c := by
        rw [← Real.mul_rpow zero_le_two ht_pos.le]
        exact Real.rpow_le_rpow (by positivity) (by dsimp [t]; linarith) hc₀.le
      have hsub_le : 1 / (t - 1) ≤ ((b + 1) / b) / t := by
        rw [le_div_iff₀ ht_pos, one_div_mul_eq_div]
        exact add_div_sub_one_le hb hm
      have hmul1 : (t + 1) ^ c / (t * (t - 1)) ≤ (2 ^ c * (b + 1) / b) * (t ^ c / t ^ 2) := by
        have heq1 : (t + 1) ^ c / (t * (t - 1)) = ((t + 1) ^ c / t) * (1 / (t - 1)) := by
          field_simp
        rw [heq1]
        calc ((t + 1) ^ c / t) * (1 / (t - 1))
            ≤ ((2 ^ c * t ^ c) / t) * (((b + 1) / b) / t) :=
              mul_le_mul (div_le_div_of_nonneg_right ht1_le ht_pos.le) hsub_le
                (by positivity) (by positivity)
          _ = (2 ^ c * (b + 1) / b) * (t ^ c / t ^ 2) := by field_simp
      have hrpow_id : t ^ c / t ^ 2 = 1 / t ^ (2 - c) := by
        have hprod : t ^ c * t ^ (2 - c) = t ^ 2 := by
          rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_two]
        have ht2c_pos : 0 < t ^ (2 - c) := Real.rpow_pos_of_pos ht_pos (2 - c)
        rw [div_eq_div_iff (by positivity) ht2c_pos.ne', one_mul, hprod]
      rw [hrpow_id] at hmul1
      have hmul_d := mul_le_mul_of_nonneg_left hmul1 hd
      calc (t + 1) ^ c * (d / (t * (t - 1)))
          = d * ((t + 1) ^ c / (t * (t - 1))) := by ring
        _ ≤ d * ((2 ^ c * (b + 1) / b) * (1 / t ^ (2 - c))) := hmul_d
        _ = (d * 2 ^ c * (b + 1) / b) * (1 / t ^ (2 - c)) := by ring
    have hstep := mul_le_mul_of_nonneg_left (hrec m hm)
      (Real.rpow_pos_of_pos (by linarith : 0 < t + 1) c).le
    have hterm1 : (t + 1) ^ c * ((1 - c / t) * ξ m) ≤ t ^ c * ξ m := by
      calc (t + 1) ^ c * ((1 - c / t) * ξ m)
          = ((t + 1) ^ c * (1 - c / t)) * ξ m := by ring
        _ ≤ t ^ c * ξ m := mul_le_mul_of_nonneg_right hcoeff (hξ m hm)
    have hcast : (((m + 1 : ℕ) : ℝ) + b) = t + 1 := by dsimp [t]; push_cast; ring
    rw [Finset.sum_Ico_succ_top hm, mul_add, hcast]
    linarith

/-- Explicit `C / (k + b) ^ c` bound for Polyak's subcritical recurrence (`q = 1, 0 < c < 1`). -/
theorem polyak_exists_bound_of_lt_one
    {ξ : ℕ → ℝ} {b c d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hc₀ : 0 < c) (hc₁ : c < 1)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    ∃ C ≥ 0, ∀ k ≥ 1, ξ k ≤ C / ((k : ℝ) + b) ^ c := by
  have hsum_nat : Summable (fun j : ℕ ↦ 1 / (j : ℝ) ^ (2 - c)) :=
    Real.summable_one_div_nat_rpow.2 (by linarith)
  have htsum_nonneg : 0 ≤ ∑' j : ℕ, 1 / (j : ℝ) ^ (2 - c) :=
    tsum_nonneg fun j ↦ div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg j) _)
  have hξ1 : 0 ≤ ξ 1 := hξ 1 le_rfl
  set K : ℝ := d * 2 ^ c * (b + 1) / b
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  set C : ℝ := (1 + b) ^ c * ξ 1 + K * ∑' j : ℕ, 1 / (j : ℝ) ^ (2 - c)
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  have htel := polyak_rpow_mul_le_add_sum_of_lt_one hξ hb hd hc₀ hc₁ hrec k hk
  have hpart_le : ∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + b) ^ (2 - c) ≤
      ∑' j : ℕ, 1 / (j : ℝ) ^ (2 - c) := by
    calc ∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + b) ^ (2 - c)
        ≤ ∑ j ∈ Finset.Ico 1 k, 1 / (j : ℝ) ^ (2 - c) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hj).1
          exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hj_pos _)
            (Real.rpow_le_rpow hj_pos.le (by linarith) (by linarith))
      _ ≤ ∑' j : ℕ, 1 / (j : ℝ) ^ (2 - c) :=
          hsum_nat.sum_le_tsum (Finset.Ico 1 k)
            fun j _ ↦ div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg j) _)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < (k : ℝ) + b) c), mul_comm]
  have hK_mul := mul_le_mul_of_nonneg_left hpart_le hK_nonneg
  dsimp [C, K] at hK_mul ⊢
  linarith

/-- Asymptotic `O(1 / (k + b) ^ c)` decay for Polyak's subcritical recurrence
(`q = 1, 0 < c < 1`). -/
theorem polyak_isBigO_inv_rpow_add_of_lt_one
    {ξ : ℕ → ℝ} {b c d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hc₀ : 0 < c) (hc₁ : c < 1)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    (fun k : ℕ ↦ ξ k) =O[atTop] (fun k : ℕ ↦ 1 / ((k : ℝ) + b) ^ c) := by
  obtain ⟨C, _, hC⟩ := polyak_exists_bound_of_lt_one hξ hb hd hc₀ hc₁ hrec
  refine isBigO_of_forall_ge_le (k₀ := 1) hξ (fun k _ ↦ ?_)
    fun k hk ↦ (hC k hk).trans_eq (by ring)
  exact div_nonneg zero_le_one (Real.rpow_pos_of_pos (by positivity) c).le

/-- Asymptotic `O(1 / k ^ c)` decay for Polyak's subcritical recurrence (`q = 1, 0 < c < 1`). -/
theorem polyak_isBigO_inv_rpow_natCast_of_lt_one
    {ξ : ℕ → ℝ} {b c d : ℝ}
    (hξ : ∀ k ≥ 1, 0 ≤ ξ k) (hb : 0 < b) (hd : 0 ≤ d)
    (hc₀ : 0 < c) (hc₁ : c < 1)
    (hrec : ∀ k ≥ 1, ξ (k + 1) ≤ (1 - c / ((k : ℝ) + b)) * ξ k +
      d / (((k : ℝ) + b) * ((k : ℝ) + b - 1))) :
    (fun k : ℕ ↦ ξ k) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ c) := by
  obtain ⟨C, hC_nonneg, hC⟩ := polyak_exists_bound_of_lt_one hξ hb hd hc₀ hc₁ hrec
  refine isBigO_of_forall_ge_le (k₀ := 1) (C := C) hξ
    (fun k _ ↦ div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg k) c)) fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact (hC k hk).trans
    ((div_le_div_of_nonneg_left hC_nonneg (Real.rpow_pos_of_pos hk_pos c)
      (Real.rpow_le_rpow hk_pos.le (by linarith) hc₀.le)).trans_eq (by ring))

end PolyakPowerLaw

/-! ### Section 3: Sharpness Counterexamples and Non-Hilbert Banach Witnesses -/

section Witnesses

/-- Alternating sequence `x k = (-1) ^ k` witnessing sharpness of `limsup θ < 1` in Suzuki's
sequence lemma. -/
def suzukiOscX (k : ℕ) : ℝ := (-1 : ℝ) ^ k

/-- Function-level unfolding equation for `suzukiOscX`. -/
theorem suzukiOscX_def : suzukiOscX = fun k : ℕ ↦ (-1 : ℝ) ^ k := rfl

/-- Pointwise evaluation formula for `suzukiOscX`. -/
@[simp, grind =]
theorem suzukiOscX_apply (k : ℕ) : suzukiOscX k = (-1 : ℝ) ^ k := rfl

/-- Negated alternating sequence `w k = -((-1) ^ k)` paired with `suzukiOscX` at `θ ≡ 1`. -/
def suzukiOscW (k : ℕ) : ℝ := -((-1 : ℝ) ^ k)

/-- Function-level unfolding equation for `suzukiOscW`. -/
theorem suzukiOscW_def : suzukiOscW = fun k : ℕ ↦ -((-1 : ℝ) ^ k) := rfl

/-- Pointwise evaluation formula for `suzukiOscW`. -/
@[simp, grind =]
theorem suzukiOscW_apply (k : ℕ) : suzukiOscW k = -((-1 : ℝ) ^ k) := rfl

/-- **Sharpness of `limsup θ < 1` in Suzuki's Sequence Lemma**: `suzukiOscX`, `suzukiOscW`, and
`θ ≡ 1` satisfy boundedness, `θ k ∈ [0, 1]`, `0 < liminf θ`, the convex-combination recursion, and
`limsup (|w (k + 1) - w k| - |x (k + 1) - x k|) ≤ 0`, yet `|w k - x k| = 2` for every `k` so
`|w k - x k|` does not converge to `0`. -/
theorem suzuki_limsup_lt_one_sharp :
    let θ : ℕ → ℝ := fun _ ↦ 1
    Bornology.IsBounded (Set.range suzukiOscX) ∧
      Bornology.IsBounded (Set.range suzukiOscW) ∧
      (∀ k : ℕ, θ k ∈ Set.Icc 0 1) ∧
      0 < Filter.liminf θ atTop ∧
      (∀ k : ℕ, suzukiOscX (k + 1) = (1 - θ k) • suzukiOscX k + θ k • suzukiOscW k) ∧
      Filter.limsup
        (fun k ↦ ‖suzukiOscW (k + 1) - suzukiOscW k‖ - ‖suzukiOscX (k + 1) - suzukiOscX k‖)
        atTop ≤ 0 ∧
      (∀ k : ℕ, |suzukiOscW k - suzukiOscX k| = 2) ∧
      ¬ Tendsto (fun k ↦ |suzukiOscW k - suzukiOscX k|) atTop (𝓝 0) := by
  intro θ
  have hx_bdd : Bornology.IsBounded (Set.range suzukiOscX) :=
    isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨k, rfl⟩; simp⟩
  have hw_bdd : Bornology.IsBounded (Set.range suzukiOscW) :=
    isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨k, rfl⟩; simp⟩
  have hdiff_zero : ∀ k : ℕ,
      ‖suzukiOscW (k + 1) - suzukiOscW k‖ - ‖suzukiOscX (k + 1) - suzukiOscX k‖ = 0 := by
    intro k
    have hneg : suzukiOscW (k + 1) - suzukiOscW k = -(suzukiOscX (k + 1) - suzukiOscX k) := by
      simp [suzukiOscW, suzukiOscX]; ring
    rw [hneg, norm_neg, sub_self]
  have habs_two : ∀ k : ℕ, |suzukiOscW k - suzukiOscX k| = 2 := by
    intro k
    have heq : suzukiOscW k - suzukiOscX k = (-2 : ℝ) * (-1 : ℝ) ^ k := by
      simp [suzukiOscW, suzukiOscX]; ring
    rw [heq, abs_mul]
    norm_num
  refine ⟨hx_bdd, hw_bdd, fun k ↦ by simp [θ], by simp [θ, Filter.liminf_const],
    fun k ↦ by simp [θ, pow_succ], ?_, habs_two, ?_⟩
  · simp_rw [hdiff_zero, Filter.limsup_const]
    exact le_rfl
  · intro htend
    simp_rw [habs_two] at htend
    have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at h20

/-- **Sharpness of `0 < liminf θ` in Suzuki's Sequence Lemma**: constant sequences `x ≡ 0`,
`w ≡ 1`, and `θ ≡ 0` satisfy boundedness, `θ k ∈ [0, 1]`, `limsup θ < 1`, the recursion, and
`limsup (|w (k + 1) - w k| - |x (k + 1) - x k|) ≤ 0`, yet `|w k - x k| = 1` for every `k`. -/
theorem suzuki_liminf_pos_sharp :
    let x : ℕ → ℝ := fun _ ↦ 0
    let w : ℕ → ℝ := fun _ ↦ 1
    let θ : ℕ → ℝ := fun _ ↦ 0
    Bornology.IsBounded (Set.range x) ∧
      Bornology.IsBounded (Set.range w) ∧
      (∀ k : ℕ, θ k ∈ Set.Icc 0 1) ∧
      Filter.limsup θ atTop < 1 ∧
      (∀ k : ℕ, x (k + 1) = (1 - θ k) • x k + θ k • w k) ∧
      Filter.limsup (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) atTop ≤ 0 ∧
      ¬ Tendsto (fun k ↦ |w k - x k|) atTop (𝓝 0) := by
  intro x w θ
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨0, by rintro _ ⟨_, rfl⟩; simp [x]⟩,
    isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨_, rfl⟩; simp [w]⟩,
    fun k ↦ by simp [θ], by simp [θ, Filter.limsup_const],
    fun k ↦ by simp [x, w, θ], by simp [x, w, Filter.limsup_const], ?_⟩
  intro htend
  simp_rw [show ∀ k : ℕ, |w k - x k| = 1 from fun _ ↦ by norm_num [x, w]] at htend
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at h10

/-- Joint non-vacuity witness on the two-dimensional non-Hilbert Banach space `Fin 2 → ℝ`
(equipped with the `L^∞` supremum norm): Krasnoselskii–Mann damping of `z ↦ -z` at `θ ≡ 1 / 3`
from `![1, 2]` satisfies every hypothesis of `suzuki_tendsto_sub_zero` and converges to `0`. -/
theorem suzuki_pi_fin2_witness :
    let x : ℕ → (Fin 2 → ℝ) := fun k ↦ ((1 / 3 : ℝ) ^ k) • ![1, 2]
    let w : ℕ → (Fin 2 → ℝ) := fun k ↦ -x k
    Bornology.IsBounded (Set.range x) ∧
      Bornology.IsBounded (Set.range w) ∧
      (∀ k : ℕ, x k ≠ 0) ∧
      Tendsto (fun k ↦ w k - x k) atTop (𝓝 0) := by
  intro x w
  have hx_norm : ∀ k : ℕ, ‖x k‖ ≤ ‖(![1, 2] : Fin 2 → ℝ)‖ := by
    intro k
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (by norm_num))
  have hx_bdd : Bornology.IsBounded (Set.range x) :=
    isBounded_iff_forall_norm_le.2 ⟨‖(![1, 2] : Fin 2 → ℝ)‖, by rintro _ ⟨k, rfl⟩; exact hx_norm k⟩
  have hw_bdd : Bornology.IsBounded (Set.range w) :=
    isBounded_iff_forall_norm_le.2
      ⟨‖(![1, 2] : Fin 2 → ℝ)‖, by rintro _ ⟨k, rfl⟩; simpa [w] using hx_norm k⟩
  have hx_ne : ∀ k : ℕ, x k ≠ 0 := by
    intro k h0
    have hval := congr_fun h0 0
    dsimp [x] at hval
    linarith [(by positivity : (0 : ℝ) < (1 / 3 : ℝ) ^ k)]
  have hstep : ∀ k : ℕ, x (k + 1) = (1 - (1 / 3 : ℝ)) • x k + (1 / 3 : ℝ) • w k := by
    intro k
    dsimp [x, w]
    rw [smul_neg, ← sub_eq_add_neg, smul_smul, smul_smul, ← sub_smul]
    congr 1
    rw [pow_succ]
    ring
  have hdiff : Filter.limsup
      (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) atTop ≤ 0 := by
    have hzero : ∀ k : ℕ, ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖ = 0 := by
      intro k
      have hneg : w (k + 1) - w k = -(x (k + 1) - x k) := by dsimp [w]; abel
      rw [hneg, norm_neg, sub_self]
    simp_rw [hzero, Filter.limsup_const]
    exact le_rfl
  refine ⟨hx_bdd, hw_bdd, hx_ne, ?_⟩
  exact suzuki_tendsto_sub_zero hx_bdd hw_bdd (θ := fun _ ↦ 1 / 3)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (by simp [Filter.liminf_const])
    (by simp [Filter.limsup_const]; norm_num)
    hstep hdiff

/-- Critical Polyak sequence `polyakCritSeq k = (∑ j ∈ Ico 1 k, 1 / (j + 1)) / (k + 1)` solving
the `b = 2, c = 1, d = 1` recurrence with exact equality from `polyakCritSeq 1 = 0`. -/
noncomputable def polyakCritSeq (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + 1)) / ((k : ℝ) + 1)

/-- Function-level unfolding equation for `polyakCritSeq`. -/
theorem polyakCritSeq_def :
    polyakCritSeq = fun k : ℕ ↦ (∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + 1)) / ((k : ℝ) + 1) := rfl

/-- Pointwise evaluation formula for `polyakCritSeq`. -/
@[simp, grind =]
theorem polyakCritSeq_apply (k : ℕ) :
    polyakCritSeq k = (∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + 1)) / ((k : ℝ) + 1) := rfl

/-- Evaluation of `polyakCritSeq` at `0`. -/
theorem polyakCritSeq_zero : polyakCritSeq 0 = 0 := by
  simp [polyakCritSeq_apply]

/-- Evaluation of `polyakCritSeq` at `1`. -/
theorem polyakCritSeq_one : polyakCritSeq 1 = 0 := by
  simp [polyakCritSeq_apply]

/-- Nonnegativity of `polyakCritSeq k` for all `k : ℕ`. -/
theorem polyakCritSeq_nonneg (k : ℕ) : 0 ≤ polyakCritSeq k := by
  rw [polyakCritSeq_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- Exact harmonic partial-sum identity
`((k : ℝ) + 1) * polyakCritSeq k = ∑ j ∈ Ico 1 k, 1 / (j + 1)`. -/
theorem mul_polyakCritSeq_eq_sum (k : ℕ) :
    ((k : ℝ) + 1) * polyakCritSeq k = ∑ j ∈ Finset.Ico 1 k, 1 / ((j : ℝ) + 1) := by
  rw [polyakCritSeq_apply, mul_div_cancel₀ _ (by positivity)]

/-- `polyakCritSeq` satisfies Polyak's critical (`b = 2, c = 1, d = 1`) recurrence with exact
equality for every `k ≥ 1`. -/
theorem polyakCritSeq_succ {k : ℕ} (hk : 1 ≤ k) :
    polyakCritSeq (k + 1) =
      (1 - 1 / ((k : ℝ) + 2)) * polyakCritSeq k +
        1 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [polyakCritSeq_apply (k + 1), Finset.sum_Ico_succ_top hk, ← mul_polyakCritSeq_eq_sum k]
  have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  field_simp
  ring

/-- `polyakCritSeq` satisfies the upper bound `polyakCritSeq =O[atTop] (log k / (k + 2))` of
`polyak_isBigO_log_div_add_of_eq_one`. -/
theorem polyakCritSeq_isBigO_log_div_add :
    polyakCritSeq =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ) / ((k : ℝ) + 2)) := by
  refine polyak_isBigO_log_div_add_of_eq_one (b := 2) (d := 1)
    (fun k _ ↦ polyakCritSeq_nonneg k) (by norm_num) zero_le_one fun k hk ↦ ?_
  rw [polyakCritSeq_succ hk]
  ring_nf
  exact le_rfl

/-- **Sharpness of the `log k` factor at `c = 1` in Polyak's recurrence**: `polyakCritSeq`
satisfies all hypotheses of the critical `c = 1` recurrence (`b = 2, d = 1`), yet
`¬ (polyakCritSeq =O[atTop] (fun k ↦ 1 / (k + 2)))` by divergence of the harmonic series. -/
theorem not_polyakCritSeq_isBigO_inv_add :
    ¬ (polyakCritSeq =O[atTop] (fun k : ℕ ↦ 1 / ((k : ℝ) + 2))) := by
  intro hbigO
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C, hC⟩ := hbigO
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hC
  set B : ℝ := max (1 + max C 0) (∑ n ∈ Finset.range (max 2 k₀), (n : ℝ)⁻¹)
  have hsum_bdd : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ)⁻¹ ≤ B := by
    intro N
    by_cases hN : N < max 2 k₀
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN.le)
        fun _ _ _ ↦ by positivity).trans (le_max_right _ _)
    · have hN2 : 2 ≤ N := le_trans (le_max_left 2 k₀) (not_lt.1 hN)
      have hbound := hk₀ N (le_trans (le_max_right 2 k₀) (not_lt.1 hN))
      rw [Real.norm_of_nonneg (polyakCritSeq_nonneg N),
        Real.norm_of_nonneg (by positivity)] at hbound
      have hmul : ((N : ℝ) + 1) * polyakCritSeq N ≤ max C 0 := by
        calc ((N : ℝ) + 1) * polyakCritSeq N
            ≤ ((N : ℝ) + 2) * polyakCritSeq N :=
              mul_le_mul_of_nonneg_right (by linarith) (polyakCritSeq_nonneg N)
          _ ≤ ((N : ℝ) + 2) * (C * (1 / ((N : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left hbound (by positivity)
          _ = C := by field_simp
          _ ≤ max C 0 := le_max_left C 0
      rw [mul_polyakCritSeq_eq_sum] at hmul
      have hrange_le : ∑ n ∈ Finset.range N, (n : ℝ)⁻¹ ≤
          1 + ∑ j ∈ Finset.Ico 1 N, 1 / ((j : ℝ) + 1) := by
        have hsplit : ∑ n ∈ Finset.range N, (n : ℝ)⁻¹ =
            1 + ∑ n ∈ Finset.Ico 2 N, (n : ℝ)⁻¹ := by
          have h1 : Finset.range N = Finset.range 2 ∪ Finset.Ico 2 N := by
            ext x
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 N) := by
            rw [Finset.disjoint_left]
            intro a ha1 ha2
            simp only [Finset.mem_range, Finset.mem_Ico] at ha1 ha2
            omega
          rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_succ]
          simp
        rw [hsplit]
        refine add_le_add_right ?_ 1
        have hshift : ∑ n ∈ Finset.Ico 2 N, (n : ℝ)⁻¹ =
            ∑ j ∈ Finset.Ico 1 (N - 1), 1 / ((j : ℝ) + 1) := by
          refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Ico] at hn₁ hn₂; omega
          · intro j hj
            simp only [Finset.mem_Ico] at hj ⊢
            exact ⟨j + 1, ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel (by have := (Finset.mem_Ico.1 hn).1; omega)
            rw [hcast, one_div]
        rw [hshift]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          fun _ _ _ ↦ by positivity
      exact (hrange_le.trans (by linarith)).trans (le_max_left _ _)
  exact Real.not_summable_natCast_inv
    (summable_of_sum_range_le (fun _ ↦ by positivity) hsum_bdd)

/-- Corollary of `not_polyakCritSeq_isBigO_inv_add`: `polyakCritSeq` is not `O(1 / k)`. -/
theorem not_polyakCritSeq_isBigO_inv_natCast :
    ¬ (polyakCritSeq =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ))) := by
  intro hbigO
  refine not_polyakCritSeq_isBigO_inv_add (hbigO.trans ?_)
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_one_div,
    div_le_div_iff₀ hk_pos (by positivity)]
  linarith

end Witnesses

end MonotoneEquation
