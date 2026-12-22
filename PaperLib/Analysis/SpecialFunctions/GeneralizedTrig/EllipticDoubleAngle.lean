module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Reflection

/-!
# Quartic and Lemniscate Double-Angle Formulas

Double-angle formulas and exact quarter-period evaluations for the quartic parameter pairs
$(4/3, 4)$ (Edmunds–Gurka–Lang, *J. Approx. Theory* 2012) and $(2, 4)$ (Fagnano's lemniscate sine)
under standard Lean axioms.

## Main declarations

* `GeneralizedTrig.sinPQ_four_thirds_four_piPQFinite_quarter`,
  `GeneralizedTrig.sinPQ_four_thirds_four_two_mul`: Edmunds–Gurka–Lang double-angle formula and
  quarter-period evaluation $2^{-1/4}$ for $(4/3, 4)$.
* `GeneralizedTrig.sinPQ_two_four_piPQFinite_quarter`, `GeneralizedTrig.sinPQ_two_four_two_mul`:
  Fagnano's lemniscate double-angle formula and quarter-period evaluation $\sqrt{\sqrt{2} - 1}$ for
  $(2, 4)$.

## References

* Hiroki Miyakawa, Shingo Takeuchi, *Applications of a duality between generalized trigonometric
  and hyperbolic functions*, arXiv:2011.06834 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Real Set

namespace GeneralizedTrig

/-! ### Private calculus, domain, and power helpers -/

private lemma eq_of_pow_eq_of_nonneg {a b : ℝ} {n : ℕ} (hn : n ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ n = b ^ n) : a = b :=
  (rpow_left_inj ha hb (Nat.cast_ne_zero.mpr hn)).mp (by simpa only [rpow_natCast] using h)

private lemma eq_two_mul_of_hasDerivAt_zero {F G : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) (hcont : ContinuousOn (fun s ↦ G s - 2 * F s) (Icc 0 a))
    (hdiff : ∀ t ∈ Ioo 0 a, HasDerivAt (fun s ↦ G s - 2 * F s) 0 t) : G a = 2 * F a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hF0, hG0]
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ G s - 2 * F s) (fun _ ↦ 0)
    ha_pos hcont hdiff
  have h0 : G 0 - 2 * F 0 = 0 := by simp [hF0, hG0]
  linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ha_pos.ne')]

private lemma coe_lt_piPQ_of_one_lt {p q x : ℝ} (hx : x < piPQFinite p q / 2) :
    (x : EReal) < piPQ p q / 2 :=
  coe_lt_piPQ_div_two_iff.mpr fun _ ↦ hx

private lemma abs_lt_piPQ_of_Ico {p q x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite p q / 2)) :
    ((|x| : ℝ) : EReal) < piPQ p q / 2 :=
  coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by rw [abs_of_nonneg hx.1]; exact hx.2

private lemma hasDerivAt_sqrt_of_pos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : 0 < f x) : HasDerivAt (fun t ↦ √(f t)) (f' / (2 * √(f x))) x := by
  have h := hf.rpow_const (p := 1 / 2) (Or.inl hx.ne')
  simp only [← sqrt_eq_rpow] at h
  refine h.congr_deriv ?_
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg hx.le, ← sqrt_eq_rpow]
  ring

private lemma one_sub_six_mul_add_sq_pos {u : ℝ} (hu : u < 3 - 2 * √2) : 0 < 1 - 6 * u + u ^ 2 := by
  have hprod : 0 < (u - (3 - 2 * √2)) * (u - (3 + 2 * √2)) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith [one_lt_sqrt_two])
  nlinarith [sq_sqrt zero_le_two]

private lemma rpow_three_halves_eq_mul_sqrt {u : ℝ} (hu : 0 ≤ u) : u ^ (3 / 2 : ℝ) = u * √u := by
  rw [sqrt_eq_rpow, ← rpow_one_add' hu (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]; norm_num

private lemma rpow_one_third_cube {u : ℝ} (hu : 0 ≤ u) : (u ^ (1 / 3 : ℝ)) ^ 3 = u := by
  rw [← rpow_natCast, ← rpow_mul hu, show (1 / 3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num, rpow_one]

private lemma rpow_one_fourth_pow_four {u : ℝ} (hu : 0 ≤ u) : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
  rw [← rpow_natCast, ← rpow_mul hu, show (1 / 4 : ℝ) * ↑(4 : ℕ) = 1 by norm_num, rpow_one]

private lemma rpow_three_eq (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]

private lemma rpow_four_eq (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]

private lemma sqrt_pow_four {u : ℝ} (hu : 0 ≤ u) : (√u) ^ 4 = u ^ 2 := by
  rw [show (√u) ^ 4 = ((√u) ^ 2) ^ 2 by ring, sq_sqrt hu]

/-! ### Edmunds–Gurka–Lang `(4/3, 4)` double-angle formula and quarter-period value -/

/-- Quarter-period evaluation `sinPQ (4 / 3) 4 (piPQFinite (4 / 3) 4 / 4) = 1 / 2 ^ (1 / 4 : ℝ)`. -/
theorem sinPQ_four_thirds_four_piPQFinite_quarter :
    sinPQ (4 / 3) 4 (piPQFinite (4 / 3) 4 / 4) = 1 / (2 : ℝ) ^ (1 / 4 : ℝ) := by
  have hq4 := sinPQ_conjExponent_piPQFinite_div_four_rpow (q := 4) (by norm_num)
  rw [show conjExponent (4 : ℝ) = 4 / 3 by rw [conjExponent]; norm_num] at hq4
  have hpi : 0 < piPQFinite (4 / 3) 4 := piPQFinite_pos (by norm_num) (by norm_num)
  exact eq_of_pow_eq_of_nonneg (Nat.succ_ne_zero 3)
    (sinPQ_mem_Ico_of_mem_halfPeriod (by norm_num) (by norm_num) (by linarith)
      (coe_lt_piPQ_of_one_lt (by linarith))).1 (by positivity) (by
    rw [← rpow_four_eq, hq4, div_pow, one_pow, rpow_one_fourth_pow_four zero_le_two])

/-- Double-angle formula of Edmunds, Gurka, and Lang for `sinPQ (4 / 3) 4 (2 * x)` on
`[0, piPQFinite (4 / 3) 4 / 4)`. -/
theorem sinPQ_four_thirds_four_two_mul {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (4 / 3) 4 / 4)) :
    sinPQ (4 / 3) 4 (2 * x) =
      2 * sinPQ (4 / 3) 4 x * cosPQ (4 / 3) 4 x ^ (1 / 3 : ℝ) /
        √(1 + 4 * sinPQ (4 / 3) 4 x ^ 4 * cosPQ (4 / 3) 4 x ^ (4 / 3 : ℝ)) := by
  have hpi : 0 < piPQFinite (4 / 3) 4 := piPQFinite_pos (by norm_num) (by norm_num)
  have hconj4 : conjExponent (4 : ℝ) = 4 / 3 := by rw [conjExponent]; norm_num
  let S : ℝ → ℝ := sinPQ (4 / 3) 4
  let R : ℝ → ℝ := fun t ↦ cosPQ (4 / 3) 4 t ^ (1 / 3 : ℝ)
  let M : ℝ → ℝ := fun t ↦ 1 + 4 * S t ^ 4 * R t ^ 4
  let W : ℝ → ℝ := fun t ↦ 2 * S t * R t / √(M t)
  have ht_mem : ∀ t ∈ Icc 0 x, t ∈ Ico (0 : ℝ) (piPQFinite (4 / 3) 4 / 2) := fun t ht ↦
    ⟨ht.1, by linarith [ht.2, hx.2]⟩
  have hS0 : ∀ t ∈ Icc 0 x, 0 ≤ S t := fun t ht ↦ (sinPQ_mem_Ico_of_mem_halfPeriod (by norm_num)
    (by norm_num) ht.1 (coe_lt_piPQ_of_one_lt (ht_mem t ht).2)).1
  have hC_pos : ∀ t ∈ Icc 0 x, 0 < cosPQ (4 / 3) 4 t := fun t ht ↦
    cosPQ_pos_of_abs_lt (by norm_num) (by norm_num) (abs_lt_piPQ_of_Ico (ht_mem t ht))
  have hR_pos : ∀ t ∈ Icc 0 x, 0 < R t := fun t ht ↦ rpow_pos_of_pos (hC_pos t ht) _
  have hR4 : ∀ t ∈ Icc 0 x, R t ^ 4 = cosPQ (4 / 3) 4 t ^ (4 / 3 : ℝ) := fun t ht ↦ by
    dsimp only [R]; rw [← rpow_natCast, ← rpow_mul (hC_pos t ht).le]; norm_num
  have hpyth : ∀ t ∈ Icc 0 x, S t ^ 4 + R t ^ 4 = 1 := fun t ht ↦ by
    have h := cosPQ_rpow_add_sinPQ_rpow (p := 4 / 3) (q := 4) (by norm_num) (by norm_num) ht.1
      (coe_lt_piPQ_of_one_lt (ht_mem t ht).2)
    rw [rpow_four_eq] at h; linarith [hR4 t ht]
  have hSR_half : ∀ t ∈ Icc 0 x, S t ^ 4 < 1 / 2 ∧ 1 / 2 < R t ^ 4 := fun t ht ↦ by
    have h := sinPQ_conjExponent_rpow_lt_half (q := 4) (by norm_num) ht.1
      (by rw [hconj4]; exact lt_of_le_of_lt ht.2 hx.2)
    rw [hconj4, ← hR4 t ht] at h; exact ⟨by simpa only [← rpow_four_eq] using h.1, h.2⟩
  have hM_pos : ∀ t ∈ Icc 0 x, 0 < M t := fun t ht ↦ by
    have : 0 ≤ 4 * S t ^ 4 * R t ^ 4 := by positivity [hS0 t ht, (hR_pos t ht).le]
    dsimp only [M]; linarith
  have hS_d : ∀ t ∈ Icc 0 x, HasDerivAt S (R t ^ 3) t := fun t ht ↦ by
    have h := hasDerivAt_sinPQ (p := 4 / 3) (q := 4) (by norm_num) (by norm_num) t
    rwa [← rpow_one_third_cube (hC_pos t ht).le] at h
  have hR_d : ∀ t ∈ Icc 0 x, HasDerivAt R (-(S t ^ 3)) t := fun t ht ↦ by
    have hcos_d := hasDerivAt_cosPQ_of_abs_lt (p := 4 / 3) (q := 4) (by norm_num) (by norm_num)
      (abs_lt_piPQ_of_Ico (ht_mem t ht))
    rw [TauCeti.Manifold.signedPower_of_nonneg (by norm_num) (hS0 t ht),
      show (4 - 1 : ℝ) = 3 by norm_num] at hcos_d
    refine (hcos_d.rpow_const (p := 1 / 3) (Or.inl (hC_pos t ht).ne')).congr_deriv ?_
    rw [rpow_three_eq, show -(4 / (4 / 3)) * cosPQ (4 / 3) 4 t ^ (2 - 4 / 3 : ℝ) * S t ^ 3 *
          (1 / 3) * cosPQ (4 / 3) 4 t ^ (1 / 3 - 1 : ℝ) = -(S t ^ 3) *
            (cosPQ (4 / 3) 4 t ^ (2 - 4 / 3 : ℝ) * cosPQ (4 / 3) 4 t ^ (1 / 3 - 1 : ℝ)) by ring,
      ← rpow_add (hC_pos t ht), show (2 - 4 / 3 : ℝ) + (1 / 3 - 1) = 0 by norm_num, rpow_zero,
      mul_one]
  have hW_d : ∀ t ∈ Icc 0 x,
      HasDerivAt W (2 * (1 - 2 * S t ^ 4) ^ 3 / M t ^ (3 / 2 : ℝ)) t := fun t ht ↦ by
    have hR4' : R t ^ 4 = 1 - S t ^ 4 := by linarith [hpyth t ht]
    have hN_d : HasDerivAt (fun s ↦ 2 * S s * R s) (2 * (1 - 2 * S t ^ 4)) t :=
      (((hS_d t ht).const_mul 2).mul (hR_d t ht)).congr_deriv
        (by rw [show 2 * R t ^ 3 * R t + 2 * S t * -(S t ^ 3) =
            2 * (R t ^ 4 - S t ^ 4) by ring, hR4']; ring)
    have hM_d : HasDerivAt M (16 * S t ^ 3 * R t ^ 3 * (1 - 2 * S t ^ 4)) t := by
      refine (((((hS_d t ht).pow 4).const_mul 4).mul
        ((hR_d t ht).pow 4)).const_add 1).congr_deriv ?_
      simp only [Pi.pow_apply]
      rw [show 4 * (↑(4 : ℕ) * S t ^ (4 - 1) * R t ^ 3) * R t ^ 4 +
          4 * S t ^ 4 * (↑(4 : ℕ) * R t ^ (4 - 1) * -(S t ^ 3)) =
          16 * S t ^ 3 * R t ^ 3 * (R t ^ 4 - S t ^ 4) by ring, hR4']; ring
    refine (hN_d.div (hasDerivAt_sqrt_of_pos hM_d (hM_pos t ht))
      (sqrt_pos.mpr (hM_pos t ht)).ne').congr_deriv ?_
    rw [rpow_three_halves_eq_mul_sqrt (hM_pos t ht).le]
    field_simp [(sqrt_pos.mpr (hM_pos t ht)).ne', (hM_pos t ht).ne']
    rw [sq_sqrt (hM_pos t ht).le]; dsimp only [M]; rw [hR4']; ring
  have h1W_eq : ∀ t ∈ Icc 0 x, 1 - W t ^ 4 = ((1 - 2 * S t ^ 4) ^ 2 / M t) ^ 2 := fun t ht ↦ by
    have hR4' : R t ^ 4 = 1 - S t ^ 4 := by linarith [hpyth t ht]
    dsimp only [W]
    rw [div_pow, mul_pow, mul_pow, sqrt_pow_four (hM_pos t ht).le,
      one_sub_div (pow_ne_zero 2 (hM_pos t ht).ne'), div_pow]
    congr 1; dsimp only [M]; rw [hR4']; ring
  have hW_mem : ∀ t ∈ Icc 0 x, W t ∈ Ico (0 : ℝ) 1 := fun t ht ↦ by
    have hW0 : 0 ≤ W t := div_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (hS0 t ht)) (hR_pos t ht).le) (sqrt_nonneg _)
    have h1W_pos : 0 < 1 - W t ^ 4 := by
      have hdiff : 0 < 1 - 2 * S t ^ 4 := by linarith [(hSR_half t ht).1]
      rw [h1W_eq t ht]; positivity [hdiff, hM_pos t ht]
    exact ⟨hW0, by by_contra hge; push Not at hge; linarith [one_le_pow₀ hge (n := 4)]⟩
  have hcont : ContinuousOn (fun s ↦ arcsinPQ (4 / 3) 4 (W s) - 2 * s) (Icc 0 x) :=
    ((continuousOn_arcsinPQ_Icc (by norm_num : (1 : ℝ) < 4 / 3)
      (by norm_num : (0 : ℝ) < 4)).comp (fun t ht ↦ (hW_d t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ ⟨by linarith [(hW_mem t ht).1], (hW_mem t ht).2.le⟩).sub
      (continuousOn_const.mul continuousOn_id)
  have hdiff : ∀ t ∈ Ioo 0 x, HasDerivAt (fun s ↦ arcsinPQ (4 / 3) 4 (W s) - 2 * s) 0 t :=
    fun t ht ↦ by
      have htIcc : t ∈ Icc 0 x := Ioo_subset_Icc_self ht
      refine (((hasDerivAt_arcsinPQ (4 / 3) (q := 4) (by norm_num)
        ⟨by linarith [(hW_mem t htIcc).1], (hW_mem t htIcc).2⟩).comp t
        (hW_d t htIcc)).sub ((hasDerivAt_id t).const_mul 2)).congr_deriv ?_
      have hdiff_pos : 0 < 1 - 2 * S t ^ 4 := by linarith [(hSR_half t htIcc).1]
      have h1W : 1 - |W t| ^ (4 : ℝ) = ((1 - 2 * S t ^ 4) ^ 2 / M t) ^ 2 := by
        rw [abs_of_nonneg (hW_mem t htIcc).1, rpow_four_eq]; exact h1W_eq t htIcc
      rw [h1W, ← rpow_natCast _ 2,
        ← rpow_mul (div_pos (sq_pos_of_pos hdiff_pos) (hM_pos t htIcc)).le,
        show ((2 : ℕ) : ℝ) * -(1 / (4 / 3)) = -(3 / 2 : ℝ) by norm_num,
        div_rpow (sq_nonneg _) (hM_pos t htIcc).le, rpow_neg (sq_nonneg _),
        rpow_neg (hM_pos t htIcc).le, div_eq_mul_inv, inv_inv,
        ← rpow_natCast (1 - 2 * S t ^ 4) 2, ← rpow_mul hdiff_pos.le,
        show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast,
        show (((1 - 2 * S t ^ 4) ^ 3)⁻¹ * M t ^ (3 / 2 : ℝ)) *
            (2 * (1 - 2 * S t ^ 4) ^ 3 / M t ^ (3 / 2 : ℝ)) - 2 * 1 =
          2 * ((1 - 2 * S t ^ 4) ^ 3 * ((1 - 2 * S t ^ 4) ^ 3)⁻¹) *
            (M t ^ (3 / 2 : ℝ) / M t ^ (3 / 2 : ℝ)) - 2 by ring,
        mul_inv_cancel₀ (pow_pos hdiff_pos 3).ne',
        div_self (rpow_pos_of_pos (hM_pos t htIcc) _).ne']; ring
  have harc_eq : arcsinPQ (4 / 3) 4 (W x) = 2 * x := by
    simpa only [id_eq] using eq_two_mul_of_hasDerivAt_zero hx.1 (by simp) (by
      simp [W, S, sinPQ_zero (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (0 : ℝ) < 4)])
      hcont hdiff
  have hsin := sinPQ_arcsinPQ_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)
    (by norm_num : (0 : ℝ) < 4)
    (⟨by linarith [(hW_mem x ⟨hx.1, le_rfl⟩).1], (hW_mem x ⟨hx.1, le_rfl⟩).2.le⟩ : W x ∈ Icc (-1) 1)
  rw [harc_eq] at hsin; dsimp only [W, M, S, R] at hsin; rwa [hR4 x ⟨hx.1, le_rfl⟩] at hsin

/-! ### Fagnano `(2, 4)` lemniscate double-angle formula and quarter-period value -/

private lemma one_sub_two_four_W_pow_four {s : ℝ} (hs : s ^ 4 < 1) :
    1 - (2 * s * √(1 - s ^ 4) / (1 + s ^ 4)) ^ 4 =
      ((1 - 6 * s ^ 4 + s ^ 8) / (1 + s ^ 4) ^ 2) ^ 2 := by
  have h1s : 0 < 1 - s ^ 4 := by linarith
  have h1s_add : 0 < 1 + s ^ 4 := by positivity
  rw [div_pow, mul_pow, mul_pow, sqrt_pow_four h1s.le, one_sub_div (pow_ne_zero 4 h1s_add.ne'),
    div_pow, show ((1 + s ^ 4) ^ 2) ^ 2 = (1 + s ^ 4) ^ 4 by ring]
  congr 1; ring

private lemma two_four_W_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs : s ^ 4 < 1) :
    2 * s * √(1 - s ^ 4) / (1 + s ^ 4) ∈ Icc (-1 : ℝ) 1 := by
  have hW0 : 0 ≤ 2 * s * √(1 - s ^ 4) / (1 + s ^ 4) := by positivity
  have hW4 : (2 * s * √(1 - s ^ 4) / (1 + s ^ 4)) ^ 4 ≤ 1 := by
    have : 0 ≤ 1 - (2 * s * √(1 - s ^ 4) / (1 + s ^ 4)) ^ 4 := by
      rw [one_sub_two_four_W_pow_four hs]; positivity
    linarith
  exact ⟨by linarith, by
    by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by positivity : 4 ≠ 0)]⟩

private lemma arcsinPQ_two_four_W_eq {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ √(√2 - 1)) :
    arcsinPQ 2 4 (2 * t * √(1 - t ^ 4) / (1 + t ^ 4)) = 2 * arcsinPQ 2 4 t := by
  have hs0_sq : (√(√2 - 1)) ^ 2 = √2 - 1 := sq_sqrt (by linarith [one_lt_sqrt_two])
  have hs0_4 : (√(√2 - 1)) ^ 4 = 3 - 2 * √2 := by
    rw [show (√(√2 - 1)) ^ 4 = ((√(√2 - 1)) ^ 2) ^ 2 by ring, hs0_sq]
    nlinarith [sq_sqrt zero_le_two]
  have hs0_4_lt : (√(√2 - 1)) ^ 4 < 1 := by rw [hs0_4]; nlinarith [one_lt_sqrt_two]
  let W : ℝ → ℝ := fun s ↦ 2 * s * √(1 - s ^ 4) / (1 + s ^ 4)
  have hW_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt W (2 * (1 - 6 * s ^ 4 + s ^ 8) / (√(1 - s ^ 4) * (1 + s ^ 4) ^ 2)) s :=
    fun s hs ↦ by
      have hs4_lt : s ^ 4 < 1 :=
        lt_of_le_of_lt (pow_le_pow_left₀ hs.1.le (hs.2.le.trans ht) 4) hs0_4_lt
      have h1s : 0 < 1 - s ^ 4 := by linarith
      have h1s_add : 0 < 1 + s ^ 4 := by positivity
      have hsq_pos : 0 < √(1 - s ^ 4) := sqrt_pos.mpr h1s
      have hsq_d : HasDerivAt (fun r ↦ √(1 - r ^ 4)) (-(2 * s ^ 3) / √(1 - s ^ 4)) s := by
        refine (hasDerivAt_sqrt_of_pos ((hasDerivAt_pow 4 s).const_sub 1) h1s).congr_deriv ?_
        norm_num; field_simp [hsq_pos.ne']; ring
      have hN : HasDerivAt (fun r ↦ 2 * r * √(1 - r ^ 4))
          (2 * (1 - 3 * s ^ 4) / √(1 - s ^ 4)) s := by
        refine (((hasDerivAt_id s).const_mul 2).mul hsq_d).congr_deriv ?_
        simp only [id_eq]; field_simp [hsq_pos.ne']; rw [sq_sqrt h1s.le]; ring
      refine (hN.div ((hasDerivAt_pow 4 s).const_add 1) h1s_add.ne').congr_deriv ?_
      norm_num; field_simp [hsq_pos.ne', h1s_add.ne']; rw [sq_sqrt h1s.le]; ring
  have hW_cont : ContinuousOn W (Icc 0 t) :=
    ContinuousOn.div (continuousOn_const.mul continuousOn_id |>.mul
      (continuousOn_const.sub (continuousOn_id.pow 4)).sqrt) (by fun_prop)
      fun s _ ↦ (by positivity : (0 : ℝ) < 1 + s ^ 4).ne'
  have hcont : ContinuousOn (fun s ↦ arcsinPQ 2 4 (W s) - 2 * arcsinPQ 2 4 s) (Icc 0 t) := by
    have harc_W : ContinuousOn (fun s ↦ arcsinPQ 2 4 (W s)) (Icc 0 t) :=
      (continuousOn_arcsinPQ_Icc (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 4)).comp hW_cont fun s hs ↦ two_four_W_mem_Icc hs.1
          (lt_of_le_of_lt (pow_le_pow_left₀ hs.1 (hs.2.trans ht) 4) hs0_4_lt)
    have harc_s : ContinuousOn (fun s ↦ arcsinPQ 2 4 s) (Icc 0 t) :=
      (continuousOn_arcsinPQ_Icc (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 4)).mono fun s hs ↦ by
        have hs4 : s ^ 4 < 1 :=
          lt_of_le_of_lt (pow_le_pow_left₀ hs.1 (hs.2.trans ht) 4) hs0_4_lt
        exact ⟨by linarith [hs.1], by
          by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by positivity : 4 ≠ 0)]⟩
    exact harc_W.sub (harc_s.const_mul 2)
  have hdiff : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ arcsinPQ 2 4 (W r) - 2 * arcsinPQ 2 4 r) 0 s :=
    fun s hs ↦ by
      have hs4_lt : s ^ 4 < 1 :=
        lt_of_le_of_lt (pow_le_pow_left₀ hs.1.le (hs.2.le.trans ht) 4) hs0_4_lt
      have h1s : 0 < 1 - s ^ 4 := by linarith
      have h1s_add : 0 < 1 + s ^ 4 := by positivity
      have hs1 : s < 1 := by by_contra hge; push Not at hge; linarith [one_le_pow₀ hge (n := 4)]
      have hpoly_pos : 0 < 1 - 6 * s ^ 4 + s ^ 8 := by
        have hs4_lt_s0 : s ^ 4 < 3 - 2 * √2 := by
          rw [← hs0_4]; exact pow_lt_pow_left₀ (lt_of_lt_of_le hs.2 ht) hs.1.le (by positivity)
        simpa only [show (s ^ 4) ^ 2 = s ^ 8 by ring] using one_sub_six_mul_add_sq_pos hs4_lt_s0
      have hW_nonneg : 0 ≤ W s := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hs.1.le)
        (sqrt_nonneg _)) h1s_add.le
      have hW_lt1 : W s < 1 := by
        have h1W_pos : 0 < 1 - W s ^ 4 := by
          dsimp only [W]; rw [one_sub_two_four_W_pow_four hs4_lt]; positivity
        by_contra hge; push Not at hge; linarith [one_le_pow₀ hge (n := 4)]
      refine (((hasDerivAt_arcsinPQ 2 (q := 4) (by norm_num)
        (⟨by linarith, hW_lt1⟩ : W s ∈ Ioo (-1 : ℝ) 1)).comp s (hW_deriv s hs)).sub
        ((hasDerivAt_arcsinPQ 2 (q := 4) (by norm_num)
          (⟨by linarith [hs.1], hs1⟩ : s ∈ Ioo (-1 : ℝ) 1)).const_mul 2)).congr_deriv ?_
      have h1W : 1 - |W s| ^ (4 : ℝ) = ((1 - 6 * s ^ 4 + s ^ 8) / (1 + s ^ 4) ^ 2) ^ 2 := by
        rw [abs_of_nonneg hW_nonneg, rpow_four_eq]; exact one_sub_two_four_W_pow_four hs4_lt
      rw [h1W, ← rpow_natCast, ← rpow_mul (div_pos hpoly_pos (sq_pos_of_pos h1s_add)).le,
        show ((2 : ℕ) : ℝ) * -(1 / 2) = -1 by norm_num, rpow_neg_one, inv_div,
        show (1 - |s| ^ (4 : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 / √(1 - s ^ 4) by
          rw [abs_of_pos hs.1, rpow_four_eq, rpow_neg h1s.le, ← sqrt_eq_rpow, one_div],
        div_mul_div_comm, show (1 + s ^ 4) ^ 2 * (2 * (1 - 6 * s ^ 4 + s ^ 8)) /
            ((1 - 6 * s ^ 4 + s ^ 8) * (√(1 - s ^ 4) * (1 + s ^ 4) ^ 2)) =
            2 / √(1 - s ^ 4) by
          rw [show (1 + s ^ 4) ^ 2 * (2 * (1 - 6 * s ^ 4 + s ^ 8)) =
              ((1 + s ^ 4) ^ 2 * (1 - 6 * s ^ 4 + s ^ 8)) * 2 by ring,
            show (1 - 6 * s ^ 4 + s ^ 8) * (√(1 - s ^ 4) * (1 + s ^ 4) ^ 2) =
              ((1 + s ^ 4) ^ 2 * (1 - 6 * s ^ 4 + s ^ 8)) * √(1 - s ^ 4) by ring,
            mul_div_mul_left _ _ (mul_ne_zero (sq_pos_of_pos h1s_add).ne' hpoly_pos.ne')]]
      ring
  exact eq_two_mul_of_hasDerivAt_zero ht0 (by simp) (by simp [W]) hcont hdiff

/-- Quarter-period evaluation `sinPQ 2 4 (piPQFinite 2 4 / 4) = √(√2 - 1)`. -/
theorem sinPQ_two_four_piPQFinite_quarter :
    sinPQ 2 4 (piPQFinite 2 4 / 4) = √(√2 - 1) := by
  let s₀ : ℝ := √(√2 - 1)
  have hs0_pos : 0 < s₀ := sqrt_pos.mpr (by linarith [one_lt_sqrt_two])
  have hs0_sq : s₀ ^ 2 = √2 - 1 := sq_sqrt (by linarith [one_lt_sqrt_two])
  have hs0_4 : s₀ ^ 4 = 3 - 2 * √2 := by
    rw [show s₀ ^ 4 = (s₀ ^ 2) ^ 2 by ring, hs0_sq]; nlinarith [sq_sqrt zero_le_two]
  have hW_s0 : 2 * s₀ * √(1 - s₀ ^ 4) / (1 + s₀ ^ 4) = 1 := by
    rw [show 1 - s₀ ^ 4 = 2 * s₀ ^ 2 by rw [hs0_4, hs0_sq]; ring, sqrt_mul zero_le_two,
      sqrt_sq hs0_pos.le, show 1 + s₀ ^ 4 = 2 * √2 * s₀ ^ 2 by
        rw [hs0_4, hs0_sq]; nlinarith [sq_sqrt zero_le_two]]
    field_simp [hs0_pos.ne']
  have harc := arcsinPQ_two_four_W_eq hs0_pos.le le_rfl
  rw [hW_s0, arcsinPQ_one one_lt_two (by norm_num)] at harc
  have hs0_lt1 : s₀ < 1 := by
    by_contra hge; push Not at hge
    have : 1 ≤ s₀ ^ 4 := one_le_pow₀ hge; rw [hs0_4] at this; nlinarith [one_lt_sqrt_two]
  have hsin := sinPQ_arcsinPQ_of_one_lt one_lt_two (by norm_num : (0 : ℝ) < 4)
    (⟨by linarith [hs0_pos], hs0_lt1.le⟩ : s₀ ∈ Icc (-1 : ℝ) 1)
  rwa [show arcsinPQ 2 4 s₀ = piPQFinite 2 4 / 4 by linarith] at hsin

/-- Fagnano's double-angle formula for the lemniscate sine `sinPQ 2 4 (2 * x)` on
`[0, piPQFinite 2 4 / 4)`. -/
theorem sinPQ_two_four_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 4 / 4)) :
    sinPQ 2 4 (2 * x) =
      2 * sinPQ 2 4 x * cosPQ 2 4 x / (1 + sinPQ 2 4 x ^ 4) := by
  have hpi : 0 < piPQFinite 2 4 := piPQFinite_pos one_lt_two (by norm_num)
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ 2 4 / 2 :=
    abs_lt_piPQ_of_Ico ⟨hx.1, by linarith [hx.2]⟩
  have hs_mem := sinPQ_mem_Ico_of_mem_halfPeriod (p := 2) (q := 4) zero_lt_two (by norm_num) hx.1
    (coe_lt_piPQ_of_one_lt (by linarith [hx.2]))
  have hs_lt : sinPQ 2 4 x < √(√2 - 1) := by
    have hmono := strictMonoOn_sinPQ_halfPeriod (p := 2) (q := 4) zero_lt_two (by norm_num)
      hx_abs (abs_lt_piPQ_of_Ico ⟨by linarith, by linarith⟩) hx.2
    rwa [sinPQ_two_four_piPQFinite_quarter] at hmono
  have harc_W := arcsinPQ_two_four_W_eq hs_mem.1 hs_lt.le
  rw [arcsinPQ_sinPQ_of_abs_lt zero_lt_two (by norm_num) hx_abs] at harc_W
  have hsin := sinPQ_arcsinPQ_of_one_lt one_lt_two (by norm_num : (0 : ℝ) < 4)
    (two_four_W_mem_Icc hs_mem.1
      (by simpa using pow_lt_pow_left₀ hs_mem.2 hs_mem.1 (Nat.succ_ne_zero 3)))
  rwa [harc_W, ← show cosPQ 2 4 x = √(1 - sinPQ 2 4 x ^ 4) by
    rw [cosPQ_eq_one_sub_abs_sinPQ_rpow zero_lt_two (by norm_num) hx_abs,
      abs_of_nonneg hs_mem.1, rpow_four_eq, ← sqrt_eq_rpow]] at hsin

end GeneralizedTrig

end
