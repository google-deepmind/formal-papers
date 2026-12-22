module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Reflection

/-!
# Dixon's Addition and Double-Angle Formulas for `(3/2, 3)`

Analytic proofs of Dixon's addition formulas (`u ≠ v`) and double-angle formulas (`u = v`) for the
Fermat cubic trigonometric pair $(\sin_{3/2,3}, \cos_{3/2,3})$ on $[0, \pi_{3/2,3}/2)$:
letting $S(t) = \sin_{3/2,3}(t)$ and $R(t) = \cos_{3/2,3}(t)^{1/2}$, they satisfy the Fermat
cubic identity $S(t)^3 + R(t)^3 = 1$ and the closed differential system $S'(t) = R(t)^2$,
$R'(t) = -S(t)^2$.

## Main declarations

* `GeneralizedTrig.sinPQ_three_halves_three_rpow_add_cosPQ_rpow`: Fermat cubic identity
  $\sin_{3/2,3}(t)^3 + \cos_{3/2,3}(t)^{3/2} = 1$ on $[0, \pi_{3/2,3}/2)$.
* `GeneralizedTrig.hasDerivAt_cosPQ_three_halves_three_rpow_half`: differential equation
  $\frac{d}{dt}\cos_{3/2,3}(t)^{1/2} = -\sin_{3/2,3}(t)^2$ on $[0, \pi_{3/2,3}/2)$.
* `GeneralizedTrig.sinPQ_three_halves_three_denom_ne_zero`: non-vanishing of the Dixon denominator
  $\sin_{3/2,3}(u)\cos_{3/2,3}(v) - \cos_{3/2,3}(u)\sin_{3/2,3}(v)$ for distinct $u, v$ in
  $[0, \pi_{3/2,3}/2)$.
* `GeneralizedTrig.sinPQ_three_halves_three_add`,
  `GeneralizedTrig.cosPQ_three_halves_three_rpow_half_add`: Dixon's addition formulas for
  $\sin_{3/2,3}(u + v)$ and $\cos_{3/2,3}(u + v)^{1/2}$ with $u \ne v$.
* `GeneralizedTrig.sinPQ_three_halves_three_two_mul`,
  `GeneralizedTrig.cosPQ_three_halves_three_rpow_half_two_mul`,
  `GeneralizedTrig.sinPQ_three_halves_three_two_mul_coxForm`: double-angle formulas for
  $\sin_{3/2,3}(2u)$ and $\cos_{3/2,3}(2u)^{1/2}$ on $[0, \pi_{3/2,3}/4)$.

## References

* Hiroki Miyakawa, Shingo Takeuchi, *Applications of a duality between generalized trigonometric
  and hyperbolic functions*, arXiv:2011.06834 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Real Set TauCeti.Manifold

namespace GeneralizedTrig

/-! ### Private Fermat-cubic and ODE helpers for `(3/2, 3)` -/

private lemma abs_lt_piPQ_three_halves_three_div_two {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    ((|t| : ℝ) : EReal) < piPQ (3 / 2) 3 / 2 :=
  coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by rw [abs_of_nonneg ht.1]; exact ht.2

private lemma lt_piPQ_three_halves_three_div_two {t : ℝ}
    (ht : t < piPQFinite (3 / 2) 3 / 2) : (t : EReal) < piPQ (3 / 2) 3 / 2 :=
  coe_lt_piPQ_div_two_iff.mpr fun _ ↦ ht

private lemma cosPQ_three_halves_three_pos {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) : 0 < cosPQ (3 / 2) 3 t :=
  cosPQ_pos_of_abs_lt (by norm_num) (by norm_num) (abs_lt_piPQ_three_halves_three_div_two ht)

private lemma cosPQ_three_halves_three_rpow_half_sq {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    (cosPQ (3 / 2) 3 t ^ (1 / 2 : ℝ)) ^ 2 = cosPQ (3 / 2) 3 t := by
  have hc : 0 < cosPQ (3 / 2) 3 t := cosPQ_three_halves_three_pos ht
  rw [← rpow_natCast, ← rpow_mul hc.le]
  norm_num

private lemma cosPQ_three_halves_three_rpow_half_cube {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    (cosPQ (3 / 2) 3 t ^ (1 / 2 : ℝ)) ^ 3 = cosPQ (3 / 2) 3 t ^ (3 / 2 : ℝ) := by
  have hc : 0 < cosPQ (3 / 2) 3 t := cosPQ_three_halves_three_pos ht
  rw [← rpow_natCast, ← rpow_mul hc.le]
  norm_num

private lemma sinPQ_three_halves_three_lt_of_lt {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (hv : v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) (huv : u < v) :
    sinPQ (3 / 2) 3 u < sinPQ (3 / 2) 3 v :=
  strictMonoOn_sinPQ_halfPeriod (by norm_num) (by norm_num)
    (abs_lt_piPQ_three_halves_three_div_two hu) (abs_lt_piPQ_three_halves_three_div_two hv) huv

/-! ### Fermat cubic identity, differential equation, and denominator non-vanishing -/

/-- Fermat cubic identity `sinPQ (3 / 2) 3 t ^ 3 + cosPQ (3 / 2) 3 t ^ (3 / 2 : ℝ) = 1` on
`[0, piPQFinite (3 / 2) 3 / 2)`. -/
theorem sinPQ_three_halves_three_rpow_add_cosPQ_rpow {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    sinPQ (3 / 2) 3 t ^ 3 + cosPQ (3 / 2) 3 t ^ (3 / 2 : ℝ) = 1 := by
  have hpyth := cosPQ_rpow_add_sinPQ_rpow (p := 3 / 2) (q := 3) (by norm_num) (by norm_num) ht.1
    (lt_piPQ_three_halves_three_div_two ht.2)
  rw [← rpow_natCast (sinPQ (3 / 2) 3 t) 3]
  norm_num at hpyth ⊢
  linarith

/-- Differential equation `HasDerivAt (fun s ↦ cosPQ (3 / 2) 3 s ^ (1 / 2 : ℝ))
(-(sinPQ (3 / 2) 3 t ^ 2)) t` on `[0, piPQFinite (3 / 2) 3 / 2)`. -/
theorem hasDerivAt_cosPQ_three_halves_three_rpow_half {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    HasDerivAt (fun s : ℝ ↦ cosPQ (3 / 2) 3 s ^ (1 / 2 : ℝ)) (-(sinPQ (3 / 2) 3 t ^ 2)) t := by
  have hc : 0 < cosPQ (3 / 2) 3 t := cosPQ_three_halves_three_pos ht
  have hs : 0 ≤ sinPQ (3 / 2) 3 t :=
    (sinPQ_mem_Ico_of_mem_halfPeriod (by norm_num) (by norm_num) ht.1
      (lt_piPQ_three_halves_three_div_two ht.2)).1
  have hcos_d := hasDerivAt_cosPQ_of_abs_lt (p := 3 / 2) (q := 3) (by norm_num) (by norm_num)
    (abs_lt_piPQ_three_halves_three_div_two ht)
  rw [signedPower_of_nonneg (by norm_num) hs] at hcos_d
  have hpow := hcos_d.rpow_const (p := 1 / 2) (Or.inl hc.ne')
  refine hpow.congr_deriv ?_
  have hr_sq : cosPQ (3 / 2) 3 t ^ (1 / 2 : ℝ) * cosPQ (3 / 2) 3 t ^ (1 / 2 - 1 : ℝ) = 1 := by
    rw [← rpow_add hc, show (1 / 2 : ℝ) + (1 / 2 - 1) = 0 by norm_num, rpow_zero]
  rw [show (2 - 3 / 2 : ℝ) = 1 / 2 by norm_num, show (3 - 1 : ℝ) = 2 by norm_num,
    rpow_two (sinPQ (3 / 2) 3 t)]
  calc -(3 / (3 / 2)) * cosPQ (3 / 2) 3 t ^ (1 / 2 : ℝ) * sinPQ (3 / 2) 3 t ^ 2 *
        (1 / 2) * cosPQ (3 / 2) 3 t ^ (1 / 2 - 1 : ℝ)
      = -(sinPQ (3 / 2) 3 t ^ 2) *
          (cosPQ (3 / 2) 3 t ^ (1 / 2 : ℝ) * cosPQ (3 / 2) 3 t ^ (1 / 2 - 1 : ℝ)) := by ring
    _ = -(sinPQ (3 / 2) 3 t ^ 2) := by rw [hr_sq, mul_one]

private lemma sinPQ_three_halves_three_denom_neg_of_lt {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (hv : v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) (huv : u < v) :
    sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v - cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v < 0 := by
  have hSu0 : 0 ≤ sinPQ (3 / 2) 3 u :=
    (sinPQ_mem_Ico_of_mem_halfPeriod (by norm_num) (by norm_num) hu.1
      (lt_piPQ_three_halves_three_div_two hu.2)).1
  have hS_lt : sinPQ (3 / 2) 3 u < sinPQ (3 / 2) 3 v := sinPQ_three_halves_three_lt_of_lt hu hv huv
  have hSv_pos : 0 < sinPQ (3 / 2) 3 v := lt_of_le_of_lt hSu0 hS_lt
  have hS3_lt : sinPQ (3 / 2) 3 u ^ 3 < sinPQ (3 / 2) 3 v ^ 3 :=
    pow_lt_pow_left₀ hS_lt hSu0 (by positivity)
  have hCu_pos : 0 < cosPQ (3 / 2) 3 u := cosPQ_three_halves_three_pos hu
  have hCv_pos : 0 < cosPQ (3 / 2) 3 v := cosPQ_three_halves_three_pos hv
  have hC32_lt : cosPQ (3 / 2) 3 v ^ (3 / 2 : ℝ) < cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) := by
    linarith [sinPQ_three_halves_three_rpow_add_cosPQ_rpow hu,
      sinPQ_three_halves_three_rpow_add_cosPQ_rpow hv]
  have hC_lt : cosPQ (3 / 2) 3 v < cosPQ (3 / 2) 3 u := by
    by_contra hle
    push Not at hle
    have hpow := rpow_le_rpow hCu_pos.le hle (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith
  have h1 : sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v < sinPQ (3 / 2) 3 v * cosPQ (3 / 2) 3 v :=
    mul_lt_mul_of_pos_right hS_lt hCv_pos
  have h2 : sinPQ (3 / 2) 3 v * cosPQ (3 / 2) 3 v < sinPQ (3 / 2) 3 v * cosPQ (3 / 2) 3 u :=
    mul_lt_mul_of_pos_left hC_lt hSv_pos
  linarith

/-- Non-vanishing of the Dixon denominator `sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v -
cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v` for distinct `u, v ∈ [0, piPQFinite (3 / 2) 3 / 2)`. -/
theorem sinPQ_three_halves_three_denom_ne_zero {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (hv : v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) (hne : u ≠ v) :
    sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v - cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (sinPQ_three_halves_three_denom_neg_of_lt hu hv hlt).ne
  · have hneg := sinPQ_three_halves_three_denom_neg_of_lt hv hu hgt
    intro heq
    linarith

/-! ### Dixon addition formulas (`u ≠ v`) -/

private lemma dixon_add_of_lt {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (huv : u + v < piPQFinite (3 / 2) 3 / 2) (huv_lt : u < v) :
    sinPQ (3 / 2) 3 (u + v) =
        (sinPQ (3 / 2) 3 u ^ 2 * cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ) -
          cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * sinPQ (3 / 2) 3 v ^ 2) /
        (sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v - cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v) ∧
      cosPQ (3 / 2) 3 (u + v) ^ (1 / 2 : ℝ) =
        (sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) -
          cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ) * sinPQ (3 / 2) 3 v) /
        (sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v - cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v) := by
  set c : ℝ := u + v
  have hv_pos : 0 < v := lt_of_le_of_lt hu.1 huv_lt
  have hSc_pos : 0 < sinPQ (3 / 2) 3 c :=
    sinPQ_pos_of_mem_halfPeriod (by norm_num) (by norm_num) (by linarith [hu.1])
      (lt_piPQ_three_halves_three_div_two huv)
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · have hc_eq : c = v := by simp [c]
    simp only [sinPQ_zero (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3),
      cosPQ_zero (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3),
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, one_rpow,
      one_mul, zero_sub, hc_eq] at *
    refine ⟨?_, ?_⟩
    · rw [div_neg, neg_div, neg_neg, sq, mul_div_cancel_right₀ _ hSc_pos.ne']
    · rw [div_neg, neg_div, neg_neg, mul_div_cancel_right₀ _ hSc_pos.ne']
  let S : ℝ → ℝ := sinPQ (3 / 2) 3
  let R : ℝ → ℝ := fun t ↦ cosPQ (3 / 2) 3 t ^ (1 / 2 : ℝ)
  let D : ℝ → ℝ := fun t ↦ S t * R (c - t) ^ 2 - R t ^ 2 * S (c - t)
  let NF : ℝ → ℝ := fun t ↦ S t ^ 2 * R (c - t) - R t * S (c - t) ^ 2
  let NG : ℝ → ℝ := fun t ↦ S t * R t - R (c - t) * S (c - t)
  have ht_mem : ∀ t ∈ Icc 0 u, t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := fun t ht ↦
    ⟨ht.1, ht.2.trans_lt hu.2⟩
  have hct_mem : ∀ t ∈ Icc 0 u, c - t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := fun t ht ↦
    ⟨by linarith [ht.2, hv_pos], by linarith [ht.1, huv]⟩
  have ht_lt_ct : ∀ t ∈ Icc 0 u, t < c - t := fun t ht ↦ by linarith [ht.2, huv_lt]
  have hD_neg : ∀ t ∈ Icc 0 u, D t < 0 := fun t ht ↦ by
    have := sinPQ_three_halves_three_denom_neg_of_lt (ht_mem t ht) (hct_mem t ht) (ht_lt_ct t ht)
    simpa only [D, R, S, cosPQ_three_halves_three_rpow_half_sq (ht_mem t ht),
      cosPQ_three_halves_three_rpow_half_sq (hct_mem t ht)] using this
  have hS_d : ∀ t ∈ Icc 0 u, HasDerivAt S (R t ^ 2) t := fun t ht ↦ by
    have h := hasDerivAt_sinPQ (p := 3 / 2) (q := 3) (by norm_num) (by norm_num) t
    rwa [← cosPQ_three_halves_three_rpow_half_sq (ht_mem t ht)] at h
  have hR_d : ∀ t ∈ Icc 0 u, HasDerivAt R (-(S t ^ 2)) t := fun t ht ↦
    hasDerivAt_cosPQ_three_halves_three_rpow_half (ht_mem t ht)
  have hSc_d : ∀ t ∈ Icc 0 u, HasDerivAt (fun s ↦ S (c - s)) (-(R (c - t) ^ 2)) t := fun t ht ↦ by
    have h := (hasDerivAt_sinPQ (p := 3 / 2) (q := 3) (by norm_num) (by norm_num)
      (c - t)).comp t ((hasDerivAt_id t).const_sub c)
    rw [← cosPQ_three_halves_three_rpow_half_sq (hct_mem t ht)] at h
    exact h.congr_deriv (by ring)
  have hRc_d : ∀ t ∈ Icc 0 u, HasDerivAt (fun s ↦ R (c - s)) (S (c - t) ^ 2) t := fun t ht ↦ by
    have h := (hasDerivAt_cosPQ_three_halves_three_rpow_half (hct_mem t ht)).comp t
      ((hasDerivAt_id t).const_sub c)
    exact h.congr_deriv (by ring)
  have hD_d : ∀ t ∈ Icc 0 u, HasDerivAt D
      (2 * (R t ^ 2 * R (c - t) ^ 2 + S t * S (c - t) ^ 2 * R (c - t) +
        S t ^ 2 * R t * S (c - t))) t := fun t ht ↦ by
    have hd1 := (hS_d t ht).mul ((hRc_d t ht).pow 2)
    have hd2 := ((hR_d t ht).pow 2).mul (hSc_d t ht)
    exact (hd1.sub hd2).congr_deriv (by simp only [Pi.pow_apply]; ring)
  have hNF_d : ∀ t ∈ Icc 0 u, HasDerivAt NF
      (2 * (S t * R t ^ 2 * R (c - t) + S t ^ 2 * S (c - t) ^ 2 +
        R t * S (c - t) * R (c - t) ^ 2)) t := fun t ht ↦ by
    have hd1 := ((hS_d t ht).pow 2).mul (hRc_d t ht)
    have hd2 := (hR_d t ht).mul ((hSc_d t ht).pow 2)
    exact (hd1.sub hd2).congr_deriv (by simp only [Pi.pow_apply]; ring)
  have hNG_d : ∀ t ∈ Icc 0 u, HasDerivAt NG
      (R t ^ 3 - S t ^ 3 + R (c - t) ^ 3 - S (c - t) ^ 3) t := fun t ht ↦ by
    have hd1 := (hS_d t ht).mul (hR_d t ht)
    have hd2 := (hRc_d t ht).mul (hSc_d t ht)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have ha3 : ∀ t ∈ Icc 0 u, S t ^ 3 + R t ^ 3 = 1 := fun t ht ↦ by
    simpa only [S, R, cosPQ_three_halves_three_rpow_half_cube (ht_mem t ht)] using
      sinPQ_three_halves_three_rpow_add_cosPQ_rpow (ht_mem t ht)
  have hx3 : ∀ t ∈ Icc 0 u, S (c - t) ^ 3 + R (c - t) ^ 3 = 1 := fun t ht ↦ by
    simpa only [S, R, cosPQ_three_halves_three_rpow_half_cube (hct_mem t ht)] using
      sinPQ_three_halves_three_rpow_add_cosPQ_rpow (hct_mem t ht)
  have hF_deriv : ∀ t ∈ Ioo 0 u, HasDerivAt (fun s ↦ NF s / D s) 0 t := fun t ht ↦ by
    have htIcc : t ∈ Icc 0 u := ⟨ht.1.le, ht.2.le⟩
    refine ((hNF_d t htIcc).div (hD_d t htIcc) (hD_neg t htIcc).ne).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    have h1 := ha3 t htIcc
    have h2 := hx3 t htIcc
    linear_combination (2 * S t * R t * S (c - t) * R (c - t)) * (h2 - h1)
  have hG_deriv : ∀ t ∈ Ioo 0 u, HasDerivAt (fun s ↦ NG s / D s) 0 t := fun t ht ↦ by
    have htIcc : t ∈ Icc 0 u := ⟨ht.1.le, ht.2.le⟩
    refine ((hNG_d t htIcc).div (hD_d t htIcc) (hD_neg t htIcc).ne).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    have h1 := ha3 t htIcc
    have h2 := hx3 t htIcc
    linear_combination (D t + 2 * R t ^ 2 * S (c - t)) * (h2 - h1)
  have hF_cont : ContinuousOn (fun s ↦ NF s / D s) (Icc 0 u) :=
    fun t ht ↦ ((hNF_d t ht).continuousAt.div (hD_d t ht).continuousAt
      (hD_neg t ht).ne).continuousWithinAt
  have hG_cont : ContinuousOn (fun s ↦ NG s / D s) (Icc 0 u) :=
    fun t ht ↦ ((hNG_d t ht).continuousAt.div (hD_d t ht).continuousAt
      (hD_neg t ht).ne).continuousWithinAt
  obtain ⟨_, _, hFc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ NF s / D s) (fun _ ↦ 0)
    hu_pos hF_cont hF_deriv
  obtain ⟨_, _, hGc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ NG s / D s) (fun _ ↦ 0)
    hu_pos hG_cont hG_deriv
  have hFu : NF u / D u = NF 0 / D 0 := by
    linarith [(div_eq_zero_iff.mp hFc.symm).resolve_right (sub_ne_zero.mpr hu_pos.ne')]
  have hGu : NG u / D u = NG 0 / D 0 := by
    linarith [(div_eq_zero_iff.mp hGc.symm).resolve_right (sub_ne_zero.mpr hu_pos.ne')]
  have hF0 : NF 0 / D 0 = S c := by
    simp only [NF, D, S, R, sub_zero,
      sinPQ_zero (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3),
      cosPQ_zero (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3),
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, one_rpow,
      one_pow, one_mul, zero_sub]
    rw [neg_div_neg_eq, sq, mul_div_cancel_right₀ _ hSc_pos.ne']
  have hG0 : NG 0 / D 0 = R c := by
    simp only [NG, D, S, R, sub_zero,
      sinPQ_zero (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3),
      cosPQ_zero (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3),
      zero_mul, one_rpow, one_pow, one_mul, zero_sub]
    rw [neg_div_neg_eq, mul_div_cancel_right₀ _ hSc_pos.ne']
  have hDu : D u = sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v -
      cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v := by
    have hv_mem : v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := ⟨hv_pos.le, by linarith [hu.1, huv]⟩
    simp only [D, S, R, show c - u = v by simp [c],
      cosPQ_three_halves_three_rpow_half_sq hu, cosPQ_three_halves_three_rpow_half_sq hv_mem]
  have hNFu : NF u = sinPQ (3 / 2) 3 u ^ 2 * cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ) -
      cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * sinPQ (3 / 2) 3 v ^ 2 := by
    simp only [NF, S, R, show c - u = v by simp [c]]
  have hNGu : NG u = sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) -
      cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ) * sinPQ (3 / 2) 3 v := by
    simp only [NG, S, R, show c - u = v by simp [c]]
  exact ⟨by rw [← hNFu, ← hDu, hFu, hF0], by rw [← hNGu, ← hDu, hGu, hG0]⟩

/-- Dixon's addition formula for `sinPQ (3 / 2) 3 (u + v)` when
`u, v ∈ [0, piPQFinite (3 / 2) 3 / 2)`, `u + v < piPQFinite (3 / 2) 3 / 2`, and `u ≠ v`. -/
theorem sinPQ_three_halves_three_add {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (hv : v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (huv : u + v < piPQFinite (3 / 2) 3 / 2) (hne : u ≠ v) :
    sinPQ (3 / 2) 3 (u + v) =
      (sinPQ (3 / 2) 3 u ^ 2 * cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ) -
        cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * sinPQ (3 / 2) 3 v ^ 2) /
      (sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v - cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (dixon_add_of_lt hu huv hlt).1
  · have h := (dixon_add_of_lt hv (by linarith) hgt).1
    rw [add_comm] at h
    rw [h, ← neg_div_neg_eq]
    congr 1 <;> ring

/-- Dixon's addition formula for `cosPQ (3 / 2) 3 (u + v) ^ (1 / 2 : ℝ)` when
`u, v ∈ [0, piPQFinite (3 / 2) 3 / 2)`, `u + v < piPQFinite (3 / 2) 3 / 2`, and `u ≠ v`. -/
theorem cosPQ_three_halves_three_rpow_half_add {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (hv : v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (huv : u + v < piPQFinite (3 / 2) 3 / 2) (hne : u ≠ v) :
    cosPQ (3 / 2) 3 (u + v) ^ (1 / 2 : ℝ) =
      (sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) -
        cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ) * sinPQ (3 / 2) 3 v) /
      (sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v - cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (dixon_add_of_lt hu huv hlt).2
  · have h := (dixon_add_of_lt hv (by linarith) hgt).2
    rw [add_comm] at h
    rw [h, ← neg_div_neg_eq]
    congr 1 <;> ring

/-! ### Dixon double-angle formulas (`u = v`) -/

private lemma dixon_two_mul_aux {u : ℝ} (hu0 : 0 ≤ u) (hu : u < piPQFinite (3 / 2) 3 / 4) :
    sinPQ (3 / 2) 3 (2 * u) =
        sinPQ (3 / 2) 3 u * (1 + cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ)) /
          (cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * (1 + sinPQ (3 / 2) 3 u ^ 3)) ∧
      cosPQ (3 / 2) 3 (2 * u) ^ (1 / 2 : ℝ) =
        (cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) - sinPQ (3 / 2) 3 u ^ 3) /
          (cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * (1 + sinPQ (3 / 2) 3 u ^ 3)) := by
  have hconj3 : conjExponent (3 : ℝ) = 3 / 2 := by rw [conjExponent]; norm_num
  have hhalf_b : ∀ t ∈ Icc 0 u, t < piPQFinite (3 / 2) 3 / 4 := fun t ht ↦ ht.2.trans_lt hu
  have ht_mem : ∀ t ∈ Icc 0 u, t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := fun t ht ↦
    ⟨ht.1, by linarith [hhalf_b t ht]⟩
  let S : ℝ → ℝ := sinPQ (3 / 2) 3
  let R : ℝ → ℝ := fun t ↦ cosPQ (3 / 2) 3 t ^ (1 / 2 : ℝ)
  let W : ℝ → ℝ := fun t ↦ S t * (1 + R t ^ 3) / (R t * (1 + S t ^ 3))
  let Z : ℝ → ℝ := fun t ↦ (R t ^ 3 - S t ^ 3) / (R t * (1 + S t ^ 3))
  have hS0 : ∀ t ∈ Icc 0 u, 0 ≤ S t := fun t ht ↦
    (sinPQ_mem_Ico_of_mem_halfPeriod (by norm_num) (by norm_num) ht.1
      (lt_piPQ_three_halves_three_div_two (ht_mem t ht).2)).1
  have hR_pos : ∀ t ∈ Icc 0 u, 0 < R t := fun t ht ↦
    rpow_pos_of_pos (cosPQ_three_halves_three_pos (ht_mem t ht)) _
  have hSR_half : ∀ t ∈ Icc 0 u, S t ^ 3 < 1 / 2 ∧ 1 / 2 < R t ^ 3 := fun t ht ↦ by
    have h := sinPQ_conjExponent_rpow_lt_half (q := 3) (by norm_num) ht.1
      (by rw [hconj3]; exact hhalf_b t ht)
    rw [hconj3, ← cosPQ_three_halves_three_rpow_half_cube (ht_mem t ht)] at h
    refine ⟨?_, h.2⟩
    rw [← rpow_natCast (S t) 3]
    exact h.1
  have hZ_pos : ∀ t ∈ Icc 0 u, 0 < Z t := fun t ht ↦ by
    have hM_pos : 0 < R t * (1 + S t ^ 3) :=
      mul_pos (hR_pos t ht) (by linarith [pow_nonneg (hS0 t ht) 3])
    exact div_pos (by linarith [(hSR_half t ht).1, (hSR_half t ht).2]) hM_pos
  have hcub : ∀ t ∈ Icc 0 u, S t ^ 3 + R t ^ 3 = 1 := fun t ht ↦ by
    simpa only [S, R, cosPQ_three_halves_three_rpow_half_cube (ht_mem t ht)] using
      sinPQ_three_halves_three_rpow_add_cosPQ_rpow (ht_mem t ht)
  have hWZ_cub : ∀ t ∈ Icc 0 u, W t ^ 3 + Z t ^ 3 = 1 := fun t ht ↦ by
    have hM_ne : R t * (1 + S t ^ 3) ≠ 0 :=
      (mul_pos (hR_pos t ht) (by linarith [pow_nonneg (hS0 t ht) 3])).ne'
    have hR3 : R t ^ 3 = 1 - S t ^ 3 := by linarith [hcub t ht]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 3 hM_ne)]
    calc (S t * (1 + R t ^ 3)) ^ 3 + (R t ^ 3 - S t ^ 3) ^ 3
        = S t ^ 3 * (1 + (1 - S t ^ 3)) ^ 3 + ((1 - S t ^ 3) - S t ^ 3) ^ 3 := by
          rw [mul_pow, hR3]
      _ = (1 - S t ^ 3) * (1 + S t ^ 3) ^ 3 := by ring
      _ = R t ^ 3 * (1 + S t ^ 3) ^ 3 := by rw [← hR3]
      _ = (R t * (1 + S t ^ 3)) ^ 3 := by ring
  have hW_mem : ∀ t ∈ Icc 0 u, W t ∈ Ico (0 : ℝ) 1 := fun t ht ↦ by
    have hW0 : 0 ≤ W t := div_nonneg
      (mul_nonneg (hS0 t ht) (by linarith [(hR_pos t ht).le, pow_nonneg (hR_pos t ht).le 3]))
      (mul_pos (hR_pos t ht) (by linarith [pow_nonneg (hS0 t ht) 3])).le
    have hW3 : W t ^ 3 < 1 := by linarith [pow_pos (hZ_pos t ht) 3, hWZ_cub t ht]
    have hW1 : W t < 1 := by
      by_contra hge
      push Not at hge
      have : 1 ≤ W t ^ 3 := one_le_pow₀ hge
      linarith
    exact ⟨hW0, hW1⟩
  have hW_d : ∀ t ∈ Icc 0 u, HasDerivAt W (2 * Z t ^ 2) t := fun t ht ↦ by
    have hS_d : HasDerivAt S (R t ^ 2) t := by
      have h := hasDerivAt_sinPQ (p := 3 / 2) (q := 3) (by norm_num) (by norm_num) t
      rwa [← cosPQ_three_halves_three_rpow_half_sq (ht_mem t ht)] at h
    have hR_d : HasDerivAt R (-(S t ^ 2)) t :=
      hasDerivAt_cosPQ_three_halves_three_rpow_half (ht_mem t ht)
    have hN_d : HasDerivAt (fun s ↦ S s * (1 + R s ^ 3))
        (R t ^ 2 * (1 + R t ^ 3 - 3 * S t ^ 3)) t := by
      have hpow := (hasDerivAt_const t (1 : ℝ)).add (hR_d.pow 3)
      exact (hS_d.mul hpow).congr_deriv (by simp only [Pi.add_apply, Pi.pow_apply]; ring)
    have hM_d : HasDerivAt (fun s ↦ R s * (1 + S s ^ 3))
        (S t ^ 2 * (3 * R t ^ 3 - 1 - S t ^ 3)) t := by
      have hpow := (hasDerivAt_const t (1 : ℝ)).add (hS_d.pow 3)
      exact (hR_d.mul hpow).congr_deriv (by simp only [Pi.add_apply, Pi.pow_apply]; ring)
    have hM_ne : R t * (1 + S t ^ 3) ≠ 0 :=
      (mul_pos (hR_pos t ht) (by linarith [pow_nonneg (hS0 t ht) 3])).ne'
    refine (hN_d.div hM_d hM_ne).congr_deriv ?_
    dsimp only [Z]
    rw [div_pow, mul_div_assoc']
    congr 1
    have hR3 : R t ^ 3 = 1 - S t ^ 3 := by linarith [hcub t ht]
    calc R t ^ 2 * (1 + R t ^ 3 - 3 * S t ^ 3) * (R t * (1 + S t ^ 3)) -
          S t * (1 + R t ^ 3) * (S t ^ 2 * (3 * R t ^ 3 - 1 - S t ^ 3))
        = R t ^ 3 * (1 + R t ^ 3 - 3 * S t ^ 3) * (1 + S t ^ 3) -
            S t ^ 3 * (1 + R t ^ 3) * (3 * R t ^ 3 - 1 - S t ^ 3) := by ring
      _ = (1 - S t ^ 3) * (1 + (1 - S t ^ 3) - 3 * S t ^ 3) * (1 + S t ^ 3) -
            S t ^ 3 * (1 + (1 - S t ^ 3)) * (3 * (1 - S t ^ 3) - 1 - S t ^ 3) := by rw [hR3]
      _ = 2 * ((1 - S t ^ 3) - S t ^ 3) ^ 2 := by ring
      _ = 2 * (R t ^ 3 - S t ^ 3) ^ 2 := by rw [← hR3]
  have h2u_mem : 2 * u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := ⟨by linarith, by linarith⟩
  have hW_eq_sin : S (2 * u) = W u := by
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · simp [W, S, sinPQ_zero (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3)]
    have hdiff : ∀ t ∈ Ioo 0 u, HasDerivAt (fun s ↦ arcsinPQ (3 / 2) 3 (W s) - 2 * s) 0 t :=
      fun t ht ↦ by
        have htIcc : t ∈ Icc 0 u := ⟨ht.1.le, ht.2.le⟩
        have hWt_mem : W t ∈ Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [(hW_mem t htIcc).1], (hW_mem t htIcc).2⟩
        have harc := ((hasDerivAt_arcsinPQ (3 / 2) (q := 3) (by norm_num) hWt_mem).comp t
          (hW_d t htIcc)).sub ((hasDerivAt_id t).const_mul 2)
        refine harc.congr_deriv ?_
        have hZ3 : 1 - |W t| ^ (3 : ℝ) = Z t ^ 3 := by
          rw [abs_of_nonneg (hW_mem t htIcc).1, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            rpow_natCast]
          linarith [hWZ_cub t htIcc]
        rw [hZ3, ← rpow_natCast (Z t) 3, ← rpow_mul (hZ_pos t htIcc).le,
          show ((3 : ℕ) : ℝ) * -(1 / (3 / 2)) = (-2 : ℝ) by norm_num, rpow_neg (hZ_pos t htIcc).le,
          rpow_two]
        field_simp [(hZ_pos t htIcc).ne']
        ring
    have hcont : ContinuousOn (fun s ↦ arcsinPQ (3 / 2) 3 (W s) - 2 * s) (Icc 0 u) := by
      have hW_cont : ContinuousOn W (Icc 0 u) := fun t ht ↦
        (hW_d t ht).continuousAt.continuousWithinAt
      exact ((continuousOn_arcsinPQ_Icc (by norm_num : (1 : ℝ) < 3 / 2)
        (by norm_num : (0 : ℝ) < 3)).comp hW_cont fun t ht ↦
        ⟨by linarith [(hW_mem t ht).1], (hW_mem t ht).2.le⟩).sub
        (continuousOn_const.mul continuousOn_id)
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope
      (fun s ↦ arcsinPQ (3 / 2) 3 (W s) - 2 * s) (fun _ ↦ 0) hu_pos hcont hdiff
    have harc_eq : arcsinPQ (3 / 2) 3 (W u) = 2 * u := by
      have h0 : arcsinPQ (3 / 2) 3 (W 0) - 2 * 0 = 0 := by
        simp [W, S, sinPQ_zero (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3)]
      linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hu_pos.ne')]
    have hWu_Icc : W u ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(hW_mem u ⟨hu0, le_rfl⟩).1], (hW_mem u ⟨hu0, le_rfl⟩).2.le⟩
    have hsin := sinPQ_arcsinPQ_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (0 : ℝ) < 3) hWu_Icc
    rw [harc_eq] at hsin
    exact hsin
  have huIcc : u ∈ Icc 0 u := ⟨hu0, le_rfl⟩
  have hR_eq : R (2 * u) = Z u := by
    have h2u_cub : S (2 * u) ^ 3 + R (2 * u) ^ 3 = 1 := by
      simpa only [S, R, cosPQ_three_halves_three_rpow_half_cube h2u_mem] using
        sinPQ_three_halves_three_rpow_add_cosPQ_rpow h2u_mem
    rw [hW_eq_sin] at h2u_cub
    have hcube : R (2 * u) ^ 3 = Z u ^ 3 := by linarith [h2u_cub, hWZ_cub u huIcc]
    have hR2u_pos : 0 < R (2 * u) :=
      rpow_pos_of_pos (cosPQ_three_halves_three_pos h2u_mem) _
    have hZu_pos : 0 < Z u := hZ_pos u huIcc
    rcases lt_trichotomy (R (2 * u)) (Z u) with hlt | heq | hgt
    · exact absurd hcube (pow_lt_pow_left₀ hlt hR2u_pos.le (by positivity)).ne
    · exact heq
    · exact absurd hcube (pow_lt_pow_left₀ hgt hZu_pos.le (by positivity)).ne'
  dsimp only [S, R, W, Z] at hW_eq_sin hR_eq
  rw [cosPQ_three_halves_three_rpow_half_cube (ht_mem u huIcc)] at hW_eq_sin hR_eq
  exact ⟨hW_eq_sin, hR_eq⟩

/-- Dixon's double-angle formula for `sinPQ (3 / 2) 3 (2 * u)` on
`[0, piPQFinite (3 / 2) 3 / 4)`. -/
theorem sinPQ_three_halves_three_two_mul {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < piPQFinite (3 / 2) 3 / 4) :
    sinPQ (3 / 2) 3 (2 * u) =
      sinPQ (3 / 2) 3 u * (1 + cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ)) /
        (cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * (1 + sinPQ (3 / 2) 3 u ^ 3)) :=
  (dixon_two_mul_aux hu0 hu).1

/-- Dixon's double-angle formula for `cosPQ (3 / 2) 3 (2 * u) ^ (1 / 2 : ℝ)` on
`[0, piPQFinite (3 / 2) 3 / 4)` (with the repaired `1 / 2` exponent on `cosPQ` in the
denominator). -/
theorem cosPQ_three_halves_three_rpow_half_two_mul {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < piPQFinite (3 / 2) 3 / 4) :
    cosPQ (3 / 2) 3 (2 * u) ^ (1 / 2 : ℝ) =
      (cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) - sinPQ (3 / 2) 3 u ^ 3) /
        (cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) * (1 + sinPQ (3 / 2) 3 u ^ 3)) :=
  (dixon_two_mul_aux hu0 hu).2

/-- Alternative double-angle formula for `sinPQ (3 / 2) 3 (2 * u)` expressed purely in terms of
`sinPQ (3 / 2) 3 u` on `[0, piPQFinite (3 / 2) 3 / 4)`. -/
theorem sinPQ_three_halves_three_two_mul_coxForm {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < piPQFinite (3 / 2) 3 / 4) :
    sinPQ (3 / 2) 3 (2 * u) =
      sinPQ (3 / 2) 3 u * (2 - sinPQ (3 / 2) 3 u ^ 3) /
        ((1 - sinPQ (3 / 2) 3 u ^ 3) ^ (1 / 3 : ℝ) * (1 + sinPQ (3 / 2) 3 u ^ 3)) := by
  have hpi : 0 < piPQFinite (3 / 2) 3 := piPQFinite_pos (by norm_num) (by norm_num)
  have hu_mem : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := ⟨hu0, by linarith⟩
  have hCu : 0 < cosPQ (3 / 2) 3 u := cosPQ_three_halves_three_pos hu_mem
  have hcub := sinPQ_three_halves_three_rpow_add_cosPQ_rpow hu_mem
  have hcos_eq : cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) = 1 - sinPQ (3 / 2) 3 u ^ 3 := by linarith
  have hcos_half : cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) =
      (1 - sinPQ (3 / 2) 3 u ^ 3) ^ (1 / 3 : ℝ) := by
    rw [← hcos_eq, ← rpow_mul hCu.le]
    norm_num
  rw [sinPQ_three_halves_three_two_mul hu0 hu, hcos_eq, hcos_half]
  ring

end GeneralizedTrig

end
