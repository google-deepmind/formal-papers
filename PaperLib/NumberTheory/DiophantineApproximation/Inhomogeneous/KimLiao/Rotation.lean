/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.UniformRotation

/-!
# Uniform approximation by an irrational rotation

A rational approximation produces a finite orbit segment meeting a neighborhood of
each target. In the opposite regime, sufficiently small neighborhoods cannot contain
two distinct hits from the same segment. This forces a single positive time to work
at every sufficiently large scale.

## Main results

* `uniformInhomApproxSet_eq_Ico` gives the full half-open interval below the reciprocal
  of the simultaneous exponent.
* `uniformInhomApproxSet_eq_image_fract` identifies the set with the positive orbit
  above the exponent.

## References

* D. H. Kim and L. Liao, *Dirichlet uniformly well-approximated numbers*,
  Int. Math. Res. Not. IMRN 2019 (24), 7691–7732, Theorems 1 and 2, exterior regimes.
  DOI 10.1093/imrn/rny015.
-/

open Filter Function Set TauCeti DiophantineApproximation
open scoped ENNReal NNReal Topology

noncomputable section

namespace PaperLib.KimLiao

variable {α τ : ℝ}

/-! ### Rational grids and Dirichlet witnesses -/

section

/-- Every positive multiple of an irrational number has positive distance to the integers. -/
public theorem distInt_mul_pos (ha : Irrational α) {q : ℕ} (hq : 0 < q) :
    0 < Real.distInt ((q : ℝ) * α) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine (Real.distInt_nonneg _).lt_of_ne' fun h ↦ ?_
  obtain ⟨p, hp⟩ := Real.distInt_eq_zero_iff.mp h
  exact ha.ne_rat (p / q) (by push_cast; field_simp; linarith)

/-- For irrational `α` and radii tending to zero, the positive return times eventually
are at least any prescribed natural number. -/
public theorem eventually_le_of_distInt_mul_le (ha : Irrational α)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (N : ℕ) : ∀ᶠ Q in atTop, ∀ q : ℕ, 0 < q → Real.distInt (q * α) ≤ r Q → N ≤ q := by
  have h : ∀ᶠ Q in atTop, ∀ q ∈ Ioo 0 N, r Q < Real.distInt (q * α) :=
    (eventually_all_finite (finite_Ioo _ _)).mpr fun q hq ↦
      hr.eventually (gt_mem_nhds (distInt_mul_pos ha hq.left))
  filter_upwards [h] with Q hQ q hq h
  exact le_of_not_gt fun hlt ↦ (hQ q ⟨hq, hlt⟩).not_ge h

theorem eventually_rpow_lt_distInt {s : ℝ} (h : simultaneousExponent ![α] < ENNReal.ofReal s) :
    ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (-s) < Real.distInt (q * α) := by
  have fin : (simultaneousApproximationDenominators ![α] s).Finite :=
    not_infinite.mp fun hi ↦ h.not_ge (le_simultaneousExponent_of_infinite hi)
  obtain ⟨N, hN⟩ := fin.bddAbove
  filter_upwards [eventually_gt_atTop N] with q hq
  refine lt_of_not_ge fun hle ↦ hq.not_ge (hN ?_)
  rw [mem_simultaneousApproximationDenominators]
  refine ⟨by omega, ![round (q * α)], ?_⟩
  intro i
  fin_cases i
  simpa [Real.distInt_def] using hle

/-- The error at the denominator of a rational is the scaled approximation error. -/
public theorem abs_den_mul_sub_num_eq (α : ℝ) (r : ℚ) :
    |(r.den : ℝ) * α - r.num| = r.den * |α - r| := by
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  calc
    _ = |(r.den : ℝ) * (α - r)| := by
      rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hp.ne']
    _ = _ := by rw [abs_mul, abs_of_pos hp]

/-- Every point of the rational grid modulo one is reached by a positive multiple of
`r` no greater than its denominator. -/
public theorem exists_nat_mul_sub_int_eq_div_den (r : ℚ) (p : ℤ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ r.den ∧ ∃ l : ℤ, (n : ℝ) * (r : ℝ) - l = (p : ℝ) / r.den := by
  obtain ⟨a, b, hab⟩ := Rat.isCoprime_num_den r
  set q := (r.den : ℤ) with hqdef
  let z := a * p - 1
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast r.pos
  have h0 := Int.emod_nonneg z hq.ne'
  have h1 := Int.emod_lt_of_pos z hq
  let n := (z % q + 1).toNat
  have hn : (n : ℤ) = z % q + 1 := Int.toNat_of_nonneg (by omega)
  refine ⟨n, by omega, by omega, -(b * p + z / q * r.num), ?_⟩
  have e : (n : ℤ) * r.num - -(b * p + z / q * r.num) * q = p := by
    have hz := Int.emod_add_mul_ediv z q
    have hz' : (n : ℤ) + q * (z / q) = a * p := by rw [hn]; unfold z at *; omega
    linear_combination r.num * hz' + p * hab
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  rw [Rat.cast_def, ← mul_div_assoc, div_sub' hp.ne', mul_comm (r.den : ℝ)]
  congr 1
  rw [hqdef] at e
  exact_mod_cast e

/-- For positive `Q`, some reduced rational of denominator at most `Q` has scaled error
at most `1 / Q`. -/
public theorem exists_rat_abs_den_mul_sub_num_le (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ r : ℚ, r.den ≤ Q ∧ |(r.den : ℝ) * α - r.num| ≤ (Q : ℝ)⁻¹ := by
  obtain ⟨r, hr, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have h : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine ⟨r, hq, ?_⟩
  rw [abs_den_mul_sub_num_eq]
  calc
    _ ≤ r.den * (1 / (((Q : ℝ) + 1) * r.den)) := mul_le_mul_of_nonneg_left hr hp.le
    _ = ((Q : ℝ) + 1)⁻¹ := by field_simp
    _ ≤ _ := by gcongr; linarith

/-- An approximant of denominator at most `Q` and scaled error at most `1 / Q` gives a
positive hit by time `Q` within that error bound plus half the grid spacing. -/
public theorem exists_distInt_mul_sub_le_of_rat {Q : ℕ} {r : ℚ} (hden : r.den ≤ Q)
    (hr : |(r.den : ℝ) * α - r.num| ≤ (Q : ℝ)⁻¹) (y : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ Q ∧
      Real.distInt (n * α - y) ≤ (Q : ℝ)⁻¹ + 1 / 2 / r.den := by
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  obtain ⟨n, hn, hnq, l, hl⟩ := exists_nat_mul_sub_int_eq_div_den r (round (r.den * y))
  refine ⟨n, hn, hnq.trans hden, (Real.distInt_le_abs_sub_int _ l).trans ?_⟩
  rw [abs_den_mul_sub_num_eq] at hr
  have hx : |((n : ℝ) * α - y) - l| =
      |(n : ℝ) * (α - r) - (r.den * y - round (r.den * y)) / r.den| := by
    congr 1
    rw [sub_div, mul_div_cancel_left₀ _ hp.ne', ← hl]
    ring
  rw [hx]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, Nat.abs_cast]
    exact le_trans (by gcongr) hr
  · rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_sub_round _) hp.le

/-- A higher real power of a natural number eventually exceeds every fixed multiple
of a lower power. -/
public theorem eventually_mul_rpow_lt_rpow {s t C : ℝ} (hst : s < t) :
    ∀ᶠ Q : ℕ in atTop, C * (Q : ℝ) ^ s < (Q : ℝ) ^ t := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hst)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_gt_atTop C, eventually_gt_atTop 0] with Q h hQ
  have hp : (0 : ℝ) < Q := by exact_mod_cast hQ
  simp only [comp_apply] at h
  simpa only [← Real.rpow_add hp, sub_add_cancel] using
    mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hp s)

end

/-! ### The two exterior regimes -/

section

/-- For irrational `α`, the uniform approximation set is all of `[0, 1)` when
`ENNReal.ofReal τ` is below the reciprocal of `simultaneousExponent ![α]`. -/
public theorem uniformInhomApproxSet_eq_Ico (ha : Irrational α)
    (hw : ENNReal.ofReal τ < (simultaneousExponent ![α])⁻¹) :
    uniformInhomApproxSet α τ = Ico 0 1 := by
  rcases le_or_gt τ 0 with ht | ht
  · refine Subset.antisymm (fun _ h ↦ h.left) ?_
    exact (uniformInhomApproxSet_tau_zero α).symm.subset.trans (uniformInhomApproxSet_anti α ht)
  have hone : (1 : ℝ≥0∞) ≤ simultaneousExponent ![α] := by
    simpa using inv_card_le_simultaneousExponent ![α]
  have ht1 : τ < 1 := by
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
    simpa using hw.trans_le (ENNReal.inv_le_inv.mpr hone)
  have hw' : simultaneousExponent ![α] < ENNReal.ofReal τ⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos ht]
    simpa using ENNReal.inv_lt_inv.mpr hw
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_rpow_lt_distInt hw')
  refine Subset.antisymm (fun _ h ↦ h.left) fun y hy ↦ ⟨hy, ?_⟩
  have hinv : Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  filter_upwards [eventually_le_of_distInt_mul_le ha hinv N, eventually_gt_atTop 0,
    eventually_mul_rpow_lt_rpow (C := 2) (show (-1 : ℝ) < -τ by linarith)] with Q hbig hQ h2
  obtain ⟨r, hd, he⟩ := exists_rat_abs_den_mul_sub_num_le α hQ
  have hub := (Real.distInt_le_abs_sub_int _ r.num).trans he
  have hsmall := (hN _ (hbig _ r.pos hub)).trans_le hub
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hi := Real.rpow_lt_rpow (by positivity) hsmall ht
  rw [← Real.rpow_mul hp.le, neg_mul, inv_mul_cancel₀ ht.ne', Real.rpow_neg_one,
    Real.inv_rpow hq.le, ← Real.rpow_neg hq.le] at hi
  obtain ⟨n, hn, hnQ, hb⟩ := exists_distInt_mul_sub_le_of_rat hd he y
  refine ⟨n, hn, hnQ, hb.trans_lt ?_⟩
  rw [Real.rpow_neg_one] at h2
  rw [div_eq_mul_inv (1 / 2 : ℝ)]
  linarith

/-- The distance of the difference of two ordered return times to an integer, after
scaling by `α`, is at most the sum of the two errors at a common target. -/
public theorem distInt_sub_mul_le {m n : ℕ} {y : ℝ} (h : m ≤ n) :
    Real.distInt (((n - m : ℕ) : ℝ) * α) ≤
      Real.distInt (n * α - y) + Real.distInt (m * α - y) := by
  rw [Nat.cast_sub h, sub_mul]
  simpa only [neg_sub, Real.distInt_neg] using
    (Real.distInt_sub_le (n * α) y (m * α)).trans_eq
      (congrArg (Real.distInt (n * α - y) + ·)
        (show Real.distInt (y - m * α) = Real.distInt (m * α - y) by
          rw [← Real.distInt_neg, neg_sub]))

theorem eventually_two_mul_rpow_lt_distInt (ha : Irrational α)
    (hw : simultaneousExponent ![α] < ENNReal.ofReal τ) :
    ∀ᶠ Q : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ Q →
      2 * (Q : ℝ) ^ (-τ) < Real.distInt (d * α) := by
  have ht := ENNReal.ofReal_pos.mp (bot_le.trans_lt hw)
  obtain ⟨s, hs, hst⟩ := exists_between hw
  have hf := (hst.trans ENNReal.ofReal_lt_top).ne
  have hp := ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt hs)) hf
  have hl : s.toReal < τ := by
    have := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hst
    simpa [ENNReal.toReal_ofReal ht.le] using this
  rw [← ENNReal.ofReal_toReal hf] at hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_rpow_lt_distInt hs)
  have hr : Tendsto (fun Q : ℕ ↦ 2 * (Q : ℝ) ^ (-τ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ht).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 : ℝ)
  filter_upwards [eventually_le_of_distInt_mul_le ha hr N,
    eventually_mul_rpow_lt_rpow (C := 2) (neg_lt_neg hl)]
    with Q hbig h d hd hdQ
  refine lt_of_not_ge fun hle ↦ ?_
  exact hle.not_gt ((h.trans_le (Real.rpow_le_rpow_of_nonpos
    (by positivity) (Nat.cast_le.mpr hdQ) (neg_nonpos.mpr hp.le))).trans
      (hN d (hbig d hd hle)))

/-- For irrational `α` and `simultaneousExponent ![α] < ENNReal.ofReal τ`,
`uniformInhomApproxSet α τ` equals the set of fractional parts of the positive
integer multiples of `α`. -/
public theorem uniformInhomApproxSet_eq_image_fract (ha : Irrational α)
    (hw : simultaneousExponent ![α] < ENNReal.ofReal τ) :
    uniformInhomApproxSet α τ = (fun n : ℕ ↦ Int.fract (n * α)) '' Ici 1 := by
  have ht := ENNReal.ofReal_pos.mp (bot_le.trans_lt hw)
  apply Subset.antisymm
  · rintro y ⟨hy, hev⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hev.and ((eventually_gt_atTop 0).and (eventually_two_mul_rpow_lt_distInt ha hw)))
    obtain ⟨⟨n, hn, hnN, hd⟩, _⟩ := hN N le_rfl
    have hit (Q : ℕ) (hQ : N ≤ Q) : Real.distInt (n * α - y) < (Q : ℝ) ^ (-τ) := by
      induction Q, hQ using Nat.le_induction with
      | base => exact hd
      | succ Q hQ ih =>
        obtain ⟨⟨m, hm, hmQ, hmd⟩, _⟩ := hN (Q + 1) (by omega)
        obtain ⟨_, hpos, hsep⟩ := hN Q hQ
        have hp : (0 : ℝ) < Q := by exact_mod_cast hpos
        have hm' := hmd.trans_le (Real.rpow_le_rpow_of_nonpos hp
          (Nat.cast_le.mpr (Nat.le_succ Q)) (neg_nonpos.mpr ht.le))
        rcases lt_trichotomy m n with h | h | h
        · have h1 := hsep (n - m) (by omega) (by omega)
          linarith [distInt_sub_mul_le (α := α) (y := y) h.le]
        · exact h ▸ hmd
        · have h1 := hsep (m - n) (by omega) (by omega)
          linarith [distInt_sub_mul_le (α := α) (y := y) h.le]
    have h0 : Real.distInt (n * α - y) = 0 := by
      refine le_antisymm (le_of_tendsto_of_tendsto
        tendsto_const_nhds ((tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop)
        ((eventually_ge_atTop N).mono fun Q hQ ↦ (hit Q hQ).le)) (Real.distInt_nonneg _)
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
    exact ⟨n, hn, by dsimp only; rw [show (n : ℝ) * α = y + m by linarith,
      Int.fract_add_intCast, Int.fract_eq_self.mpr hy]⟩
  · rintro _ ⟨n, hn, rfl⟩
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    filter_upwards [eventually_ge_atTop n] with Q hQ
    refine ⟨n, hn, hQ, ?_⟩
    have h : (0 : ℝ) < Q := by exact_mod_cast lt_of_lt_of_le hn hQ
    rw [Int.fract, sub_sub_cancel, (Real.distInt_eq_zero_iff.mpr ⟨_, rfl⟩)]
    positivity

end

end PaperLib.KimLiao
