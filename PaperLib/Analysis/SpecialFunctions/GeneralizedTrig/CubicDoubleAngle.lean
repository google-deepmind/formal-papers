module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Dixon
public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.MultipleAngle

/-!
# Cubic Addition and Double-Angle Formulas for `(2, 3)`

Analytic proofs of the Cox–Shurman addition and double-angle formulas for the cubic generalized
sine $\sin_{2,3}$ on the full half-period $[0, \pi_{2,3})$ and $[0, \pi_{2,3}/2)$, derived from
Dixon's formulas for $(3/2, 3)$ across both $[0, \pi_{2,3}/2)$ and $[\pi_{2,3}/2, \pi_{2,3})$ via
conjugate reflection symmetry.

## Main declarations

* `GeneralizedTrig.sinPQ_two_three_eq_three_halves_three_Ico`,
  `GeneralizedTrig.cosPQ_two_three_eq_three_halves_three_Ico`: full-interval $(2, 3) \leftrightarrow
  (3/2, 3)$ sine and cosine reductions on $[0, \pi_{3/2,3}/2)$.
* `GeneralizedTrig.sinPQ_two_three_add_sym`, `GeneralizedTrig.sinPQ_two_three_add`,
  `GeneralizedTrig.sinPQ_two_three_two_mul`: symmetric and nonsymmetric Cox–Shurman addition
  formulas and double-angle formula for $(2, 3)$.

## References

* Hiroki Miyakawa, Shingo Takeuchi, *Applications of a duality between generalized trigonometric
  and hyperbolic functions*, arXiv:2011.06834 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Real Set

namespace GeneralizedTrig

/-! ### Private domain and reflection helpers -/

private lemma rpow_three_eq_pow_three (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
  rw [← rpow_natCast]; norm_num

private lemma piPQFinite_two_three_eq :
    piPQFinite 2 3 = (2 : ℝ) ^ (2 / 3 : ℝ) * (piPQFinite (3 / 2) 3 / 2) := by
  have h := piPQFinite_two_div_eq (q := 3) (by norm_num)
  rw [show conjExponent (3 : ℝ) = 3 / 2 by rw [conjExponent]; norm_num,
    rpow_add_one two_ne_zero] at h
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := rpow_pos_of_pos two_pos _
  field_simp [hpow.ne'] at h ⊢
  linarith

private lemma piPQFinite_two_three_div_two :
    piPQFinite 2 3 / 2 = (2 : ℝ) ^ (2 / 3 : ℝ) * (piPQFinite (3 / 2) 3 / 4) := by
  linarith [piPQFinite_two_three_eq]

private lemma cosPQ_three_halves_three_pos {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) : 0 < cosPQ (3 / 2) 3 t :=
  cosPQ_pos_of_abs_lt (by norm_num) (by norm_num)
    (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by rw [abs_of_nonneg ht.1]; exact ht.2)

private lemma cosPQ_three_halves_three_rpow_half_sq {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    (cosPQ (3 / 2) 3 t ^ (1 / 2 : ℝ)) ^ 2 = cosPQ (3 / 2) 3 t := by
  rw [← rpow_natCast, ← rpow_mul (cosPQ_three_halves_three_pos ht).le]
  norm_num

private lemma cosPQ_three_halves_three_rpow_half_cube {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    (cosPQ (3 / 2) 3 t ^ (1 / 2 : ℝ)) ^ 3 = cosPQ (3 / 2) 3 t ^ (3 / 2 : ℝ) := by
  rw [← rpow_natCast, ← rpow_mul (cosPQ_three_halves_three_pos ht).le]
  norm_num

private lemma sinPQ_two_three_cube_add_cosPQ_sq {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) (piPQFinite 2 3)) :
    sinPQ 2 3 z ^ 3 + cosPQ 2 3 z ^ 2 = 1 := by
  have hs0 : 0 ≤ sinPQ 2 3 z := by
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · rw [sinPQ_zero zero_lt_two (by norm_num)]
    · exact (sinPQ_pos_of_mem_Ioo one_lt_two (by norm_num) ⟨hz0, hz.2⟩).le
  have h := abs_sinPQ_rpow_add_abs_cosPQ_rpow (p := 2) (q := 3) one_lt_two (by norm_num) z
  rwa [abs_of_nonneg hs0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_two,
    sq_abs] at h

private lemma sinPQ_three_halves_three_nonneg {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) : 0 ≤ sinPQ (3 / 2) 3 t :=
  (sinPQ_mem_Ico_of_mem_halfPeriod (p := 3 / 2) (q := 3) (by norm_num) (by norm_num) ht.1
    (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ ht.2)).1

private lemma sinPQ_three_halves_three_quarter_pow :
    sinPQ (3 / 2) 3 (piPQFinite (3 / 2) 3 / 4) ^ 3 = 1 / 2 := by
  have h := sinPQ_conjExponent_piPQFinite_div_four_rpow (q := (3 : ℝ)) (by norm_num)
  rwa [show conjExponent (3 : ℝ) = 3 / 2 by rw [conjExponent]; norm_num,
    rpow_three_eq_pow_three] at h

private lemma cosPQ_three_halves_three_quarter_rpow :
    cosPQ (3 / 2) 3 (piPQFinite (3 / 2) 3 / 4) ^ (3 / 2 : ℝ) = 1 / 2 := by
  have h := cosPQ_conjExponent_piPQFinite_div_four_rpow (q := (3 : ℝ)) (by norm_num)
  rwa [show conjExponent (3 : ℝ) = 3 / 2 by rw [conjExponent]; norm_num] at h

private lemma sinPQ_three_halves_three_reflect {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    sinPQ (3 / 2) 3 (piPQFinite (3 / 2) 3 / 2 - u) = cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) ∧
      cosPQ (3 / 2) 3 (piPQFinite (3 / 2) 3 / 2 - u) ^ (1 / 2 : ℝ) = sinPQ (3 / 2) 3 u := by
  have hpi : 0 < piPQFinite (3 / 2) 3 := piPQFinite_pos (by norm_num) (by norm_num)
  have hT : 0 < piPQFinite (3 / 2) 3 / 2 := half_pos hpi
  set z : ℝ := (piPQFinite (3 / 2) 3 / 2 - u) / (piPQFinite (3 / 2) 3 / 2)
  have hz_Icc : z ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.2]) hT.le, (div_le_one hT).mpr (by linarith [hu.1])⟩
  have h1z : piPQFinite (3 / 2) 3 / 2 * (1 - z) = u := by
    dsimp only [z]; field_simp [hT.ne', hpi.ne']; ring
  have hz_mul : piPQFinite (3 / 2) 3 / 2 * z = piPQFinite (3 / 2) 3 / 2 - u :=
    mul_div_cancel₀ _ hT.ne'
  have hconj3 : conjExponent (3 : ℝ) = 3 / 2 := by rw [conjExponent]; norm_num
  have hconj32 : conjExponent (3 / 2 : ℝ) = 3 := by rw [conjExponent]; norm_num
  have hsin_ref := sinPQ_piPQFinite_div_two_mul_eq_cosPQ_rpow (p := 3 / 2) (q := 3)
    (by norm_num) (by norm_num) (Icc_subset_Icc_right (by norm_num) hz_Icc)
  have hcos_ref := cosPQ_piPQFinite_div_two_mul_eq_sinPQ_rpow (p := 3 / 2) (q := 3)
    (by norm_num) (by norm_num) hz_Icc
  rw [hconj3, hconj32, hz_mul, h1z, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hsin_ref
  rw [hconj3, hconj32, hz_mul, h1z, show (3 : ℝ) - 1 = 2 by norm_num] at hcos_ref
  refine ⟨hsin_ref, ?_⟩
  rw [hcos_ref, ← rpow_mul (sinPQ_three_halves_three_nonneg hu),
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, rpow_one]

/-! ### Cox–Shurman addition and double-angle formulas for `(2, 3)` -/

/-- Full-interval `(2, 3) ↔ (3/2, 3)` sine reduction on `[0, piPQFinite (3 / 2) 3 / 2)`. -/
theorem sinPQ_two_three_eq_three_halves_three_Ico {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    sinPQ 2 3 ((2 : ℝ) ^ (2 / 3 : ℝ) * u) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) := by
  have hconj3 : conjExponent (3 : ℝ) = 3 / 2 := by rw [conjExponent]; norm_num
  rcases lt_trichotomy u (piPQFinite (3 / 2) 3 / 4) with hlt | rfl | hgt
  · have h := sinPQ_two_rpow_mul (q := 3) (by norm_num) ⟨hu.1, by rwa [hconj3]⟩
    rwa [hconj3, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
  · have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := rpow_pos_of_pos two_pos _
    have hlhs : sinPQ 2 3 ((2 : ℝ) ^ (2 / 3 : ℝ) * (piPQFinite (3 / 2) 3 / 4)) = 1 := by
      rw [← piPQFinite_two_three_div_two, sinPQ_piPQFinite_div_two one_lt_two (by norm_num)]
    have hrhs_nonneg : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) *
        sinPQ (3 / 2) 3 (piPQFinite (3 / 2) 3 / 4) *
        cosPQ (3 / 2) 3 (piPQFinite (3 / 2) 3 / 4) ^ (1 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg hpow.le (sinPQ_three_halves_three_nonneg hu))
        (rpow_nonneg (cosPQ_three_halves_three_pos hu).le _)
    have hrhs_cube : ((2 : ℝ) ^ (2 / 3 : ℝ) * sinPQ (3 / 2) 3 (piPQFinite (3 / 2) 3 / 4) *
        cosPQ (3 / 2) 3 (piPQFinite (3 / 2) 3 / 4) ^ (1 / 2 : ℝ)) ^ 3 = 1 := by
      rw [mul_pow, mul_pow, ← rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3, ← rpow_mul zero_le_two,
        cosPQ_three_halves_three_rpow_half_cube hu,
        show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 2 by norm_num,
        sinPQ_three_halves_three_quarter_pow, cosPQ_three_halves_three_quarter_rpow]
      norm_num
    rw [hlhs]
    exact (pow_eq_one_iff_of_nonneg hrhs_nonneg (by norm_num)).mp hrhs_cube |>.symm
  · set u' : ℝ := piPQFinite (3 / 2) 3 / 2 - u
    have hu' : u' ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 4) :=
      ⟨by dsimp only [u']; linarith [hu.2], by dsimp only [u']; linarith⟩
    have hmul : (2 : ℝ) ^ (2 / 3 : ℝ) * u = piPQFinite 2 3 - (2 : ℝ) ^ (2 / 3 : ℝ) * u' := by
      rw [piPQFinite_two_three_eq]; dsimp only [u']; ring
    have h_small := sinPQ_two_rpow_mul (q := 3) (by norm_num) ⟨hu'.1, by rw [hconj3]; exact hu'.2⟩
    rw [hconj3, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h_small
    obtain ⟨hS', hC'⟩ := sinPQ_three_halves_three_reflect hu
    rw [hmul, sinPQ_piPQFinite_sub one_lt_two (by norm_num), h_small, hS', hC']; ring

/-- Full-interval `(2, 3) ↔ (3/2, 3)` cosine reduction on `[0, piPQFinite (3 / 2) 3 / 2)`. -/
theorem cosPQ_two_three_eq_three_halves_three_Ico {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    cosPQ 2 3 ((2 : ℝ) ^ (2 / 3 : ℝ) * u) =
      cosPQ (3 / 2) 3 u ^ (3 / 2 : ℝ) - sinPQ (3 / 2) 3 u ^ 3 := by
  have hconj3 : conjExponent (3 : ℝ) = 3 / 2 := by rw [conjExponent]; norm_num
  rcases lt_trichotomy u (piPQFinite (3 / 2) 3 / 4) with hlt | rfl | hgt
  · have h := cosPQ_two_rpow_mul (q := 3) (by norm_num) ⟨hu.1, by rwa [hconj3]⟩
    rwa [hconj3, rpow_three_eq_pow_three] at h
  · rw [← piPQFinite_two_three_div_two, cosPQ_piPQFinite_div_two one_lt_two (by norm_num),
      sinPQ_three_halves_three_quarter_pow, cosPQ_three_halves_three_quarter_rpow, sub_self]
  · set u' : ℝ := piPQFinite (3 / 2) 3 / 2 - u
    have hu' : u' ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 4) :=
      ⟨by dsimp only [u']; linarith [hu.2], by dsimp only [u']; linarith⟩
    have hpi33 : 0 < piPQFinite (3 / 2) 3 := piPQFinite_pos (by norm_num) (by norm_num)
    have hu'_mem : u' ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) :=
      ⟨hu'.1, by linarith [hu'.2, hpi33]⟩
    have hmul : (2 : ℝ) ^ (2 / 3 : ℝ) * u = piPQFinite 2 3 - (2 : ℝ) ^ (2 / 3 : ℝ) * u' := by
      rw [piPQFinite_two_three_eq]; dsimp only [u']; ring
    have h_small := cosPQ_two_rpow_mul (q := 3) (by norm_num) ⟨hu'.1, by rw [hconj3]; exact hu'.2⟩
    rw [hconj3, rpow_three_eq_pow_three] at h_small
    obtain ⟨hS', hC'⟩ := sinPQ_three_halves_three_reflect hu
    have hC'_32 : cosPQ (3 / 2) 3 u' ^ (3 / 2 : ℝ) = sinPQ (3 / 2) 3 u ^ 3 := by
      rw [← cosPQ_three_halves_three_rpow_half_cube hu'_mem, hC']
    rw [hmul, cosPQ_piPQFinite_sub one_lt_two (by norm_num), h_small, hS', hC'_32,
      cosPQ_three_halves_three_rpow_half_cube hu]; ring

private lemma two_three_in_three_halves_three {z : ℝ} (hz : z ∈ Ico (0 : ℝ) (piPQFinite 2 3)) :
    let u := z / (2 : ℝ) ^ (2 / 3 : ℝ)
    u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) ∧
      sinPQ 2 3 z = (2 : ℝ) ^ (2 / 3 : ℝ) * sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) ∧
      1 + cosPQ 2 3 z = 2 * (cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ)) ^ 3 ∧
      1 - cosPQ 2 3 z = 2 * sinPQ (3 / 2) 3 u ^ 3 ∧
      0 < cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := rpow_pos_of_pos two_pos _
  set u : ℝ := z / (2 : ℝ) ^ (2 / 3 : ℝ)
  have hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := by
    refine ⟨div_nonneg hz.1 hpow.le, ?_⟩
    rw [div_lt_iff₀' hpow, ← piPQFinite_two_three_eq]
    exact hz.2
  have hsin := sinPQ_two_three_eq_three_halves_three_Ico hu
  have hcos := cosPQ_two_three_eq_three_halves_three_Ico hu
  rw [mul_div_cancel₀ z hpow.ne'] at hsin hcos
  have hR_pos : 0 < cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ) :=
    rpow_pos_of_pos (cosPQ_three_halves_three_pos hu) _
  have hR3 := cosPQ_three_halves_three_rpow_half_cube hu
  have hpyth := sinPQ_three_halves_three_rpow_add_cosPQ_rpow hu
  refine ⟨hu, hsin, ?_, ?_, hR_pos⟩ <;> linarith

private lemma three_halves_three_denom_eq_rpow {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2))
    (hv : v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2)) :
    sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v - cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v =
      sinPQ (3 / 2) 3 u * (cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ)) ^ 2 -
        (cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ)) ^ 2 * sinPQ (3 / 2) 3 v := by
  rw [cosPQ_three_halves_three_rpow_half_sq hu, cosPQ_three_halves_three_rpow_half_sq hv]

private lemma two_three_sym_denom_eq {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 3)) (hy : y ∈ Ico (0 : ℝ) (piPQFinite 2 3)) :
    sinPQ 2 3 x * (1 + cosPQ 2 3 y) - sinPQ 2 3 y * (1 + cosPQ 2 3 x) =
      2 * (2 : ℝ) ^ (2 / 3 : ℝ) *
        cosPQ (3 / 2) 3 (x / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) *
        cosPQ (3 / 2) 3 (y / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) *
        (sinPQ (3 / 2) 3 (x / (2 : ℝ) ^ (2 / 3 : ℝ)) *
            cosPQ (3 / 2) 3 (y / (2 : ℝ) ^ (2 / 3 : ℝ)) -
          cosPQ (3 / 2) 3 (x / (2 : ℝ) ^ (2 / 3 : ℝ)) *
            sinPQ (3 / 2) 3 (y / (2 : ℝ) ^ (2 / 3 : ℝ))) := by
  obtain ⟨hu, hsx, hcx_add, _, _⟩ := two_three_in_three_halves_three hx
  obtain ⟨hv, hsy, hcy_add, _, _⟩ := two_three_in_three_halves_three hy
  rw [hsx, hsy, hcx_add, hcy_add, three_halves_three_denom_eq_rpow hu hv]
  ring

private lemma two_three_sym_denom_ne_zero {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 3)) (hy : y ∈ Ico (0 : ℝ) (piPQFinite 2 3))
    (hne : x ≠ y) :
    sinPQ 2 3 x * (1 + cosPQ 2 3 y) - sinPQ 2 3 y * (1 + cosPQ 2 3 x) ≠ 0 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := rpow_pos_of_pos two_pos _
  obtain ⟨hu, _, _, _, hRu_pos⟩ := two_three_in_three_halves_three hx
  obtain ⟨hv, _, _, _, hRv_pos⟩ := two_three_in_three_halves_three hy
  have huv_ne : x / (2 : ℝ) ^ (2 / 3 : ℝ) ≠ y / (2 : ℝ) ^ (2 / 3 : ℝ) := fun h ↦ hne (by
    have := congrArg (· * (2 : ℝ) ^ (2 / 3 : ℝ)) h
    simpa only [div_mul_cancel₀ _ hpow.ne'] using this)
  rw [two_three_sym_denom_eq hx hy]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow.ne') hRu_pos.ne')
    hRv_pos.ne') (sinPQ_three_halves_three_denom_ne_zero hu hv huv_ne)

/-- Symmetric Cox–Shurman addition formula for `sinPQ 2 3 (x + y)` on all of `[0, piPQFinite 2 3)`
for `x ≠ y` and `x + y < piPQFinite 2 3`. -/
theorem sinPQ_two_three_add_sym {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 3)) (hy : y ∈ Ico (0 : ℝ) (piPQFinite 2 3))
    (hxy : x + y < piPQFinite 2 3) (hne : x ≠ y) :
    sinPQ 2 3 (x + y) =
      2 * (sinPQ 2 3 x - sinPQ 2 3 y) *
          (sinPQ 2 3 x ^ 2 * (1 + cosPQ 2 3 y) - sinPQ 2 3 y ^ 2 * (1 + cosPQ 2 3 x)) /
        (sinPQ 2 3 x * (1 + cosPQ 2 3 y) - sinPQ 2 3 y * (1 + cosPQ 2 3 x)) ^ 2 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := rpow_pos_of_pos two_pos _
  set α : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  set u : ℝ := x / α
  set v : ℝ := y / α
  obtain ⟨hu, hsx, hcx_add, _, _⟩ := two_three_in_three_halves_three hx
  obtain ⟨hv, hsy, hcy_add, _, _⟩ := two_three_in_three_halves_three hy
  have huv_mem : u + v ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := by
    refine ⟨add_nonneg hu.1 hv.1, ?_⟩
    rw [show u + v = (x + y) / α by ring, div_lt_iff₀' hpow, ← piPQFinite_two_three_eq]; exact hxy
  have huv_ne : u ≠ v := fun h ↦ hne (by
    have := congrArg (· * α) h; simpa only [u, v, div_mul_cancel₀ _ hpow.ne'] using this)
  have hden_ne := two_three_sym_denom_ne_zero hx hy hne
  have hlhs := sinPQ_two_three_eq_three_halves_three_Ico huv_mem
  rw [show α * (u + v) = x + y by dsimp only [u, v]; field_simp [hpow.ne'],
    sinPQ_three_halves_three_add hu hv huv_mem.2 huv_ne,
    cosPQ_three_halves_three_rpow_half_add hu hv huv_mem.2 huv_ne] at hlhs
  set Su := sinPQ (3 / 2) 3 u
  set Sv := sinPQ (3 / 2) 3 v
  set Ru := cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ)
  set Rv := cosPQ (3 / 2) 3 v ^ (1 / 2 : ℝ)
  have hD_eq : sinPQ (3 / 2) 3 u * cosPQ (3 / 2) 3 v -
      cosPQ (3 / 2) 3 u * sinPQ (3 / 2) 3 v = Su * Rv ^ 2 - Ru ^ 2 * Sv :=
    three_halves_three_denom_eq_rpow hu hv
  have hden_eq' : sinPQ 2 3 x * (1 + cosPQ 2 3 y) - sinPQ 2 3 y * (1 + cosPQ 2 3 x) =
      2 * α * Ru * Rv * (Su * Rv ^ 2 - Ru ^ 2 * Sv) := by
    rw [two_three_sym_denom_eq hx hy, hD_eq]
  have hα3 : α ^ 3 = 4 := by
    dsimp only [α]; rw [← rpow_natCast α 3, ← rpow_mul zero_le_two]; norm_num
  have hD'_ne : Su * Rv ^ 2 - Ru ^ 2 * Sv ≠ 0 := by
    rw [← hD_eq]; exact sinPQ_three_halves_three_denom_ne_zero hu hv huv_ne
  have hlhs' : sinPQ 2 3 (x + y) =
      α * (Su ^ 2 * Rv - Ru * Sv ^ 2) * (Su * Ru - Rv * Sv) / (Su * Rv ^ 2 - Ru ^ 2 * Sv) ^ 2 := by
    rw [hlhs, hD_eq]; field_simp [hD'_ne]; dsimp only [α]; ring
  rw [hlhs', div_eq_div_iff (pow_ne_zero 2 hD'_ne) (pow_ne_zero 2 hden_ne),
    hden_eq', hsx, hsy, hcx_add, hcy_add]
  calc α * (Su ^ 2 * Rv - Ru * Sv ^ 2) * (Su * Ru - Rv * Sv) *
        (2 * α * Ru * Rv * (Su * Rv ^ 2 - Ru ^ 2 * Sv)) ^ 2
      = α ^ 3 * (4 * Ru ^ 2 * Rv ^ 2 * (Su ^ 2 * Rv - Ru * Sv ^ 2) * (Su * Ru - Rv * Sv)) *
          (Su * Rv ^ 2 - Ru ^ 2 * Sv) ^ 2 := by ring
    _ = 4 * α ^ 3 * Ru ^ 2 * Rv ^ 2 * (Su ^ 2 * Rv - Ru * Sv ^ 2) * (Su * Ru - Rv * Sv) *
          (Su * Rv ^ 2 - Ru ^ 2 * Sv) ^ 2 := by rw [hα3]; ring
    _ = 2 * (α * Su * Ru - α * Sv * Rv) *
          ((α * Su * Ru) ^ 2 * (2 * Rv ^ 3) - (α * Sv * Rv) ^ 2 * (2 * Ru ^ 3)) *
          (Su * Rv ^ 2 - Ru ^ 2 * Sv) ^ 2 := by ring

/-- Cox–Shurman addition formula with positivity hypothesis `0 < x`, for
`x, y ∈ [0, piPQFinite 2 3)`, `x + y < piPQFinite 2 3`, and `x ≠ y`. -/
theorem sinPQ_two_three_add {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 3)) (hy : y ∈ Ico (0 : ℝ) (piPQFinite 2 3))
    (hx0 : 0 < x) (hxy : x + y < piPQFinite 2 3) (hne : x ≠ y) :
    sinPQ 2 3 (x + y) =
      2 * (sinPQ 2 3 x - sinPQ 2 3 y) *
          ((1 - cosPQ 2 3 x) * (1 + cosPQ 2 3 y) - sinPQ 2 3 x * sinPQ 2 3 y ^ 2) /
        ((1 - cosPQ 2 3 x) * (1 + cosPQ 2 3 y) ^ 2 -
          2 * sinPQ 2 3 x ^ 2 * sinPQ 2 3 y * (1 + cosPQ 2 3 y) +
          sinPQ 2 3 x * sinPQ 2 3 y ^ 2 * (1 + cosPQ 2 3 x)) := by
  set sx := sinPQ 2 3 x
  set cx := cosPQ 2 3 x
  set sy := sinPQ 2 3 y
  set cy := cosPQ 2 3 y
  have hsx_pos : 0 < sx := sinPQ_pos_of_mem_Ioo one_lt_two (by norm_num) ⟨hx0, hx.2⟩
  have hpyth_x : sx ^ 3 + cx ^ 2 = 1 := sinPQ_two_three_cube_add_cosPQ_sq hx
  have hcx_ge : -1 ≤ cx :=
    (abs_le.mp (abs_cosPQ_le_one (p := 2) (q := 3) one_lt_two (by norm_num) x)).1
  have h1cx_pos : 0 < 1 + cx := by
    rcases eq_or_lt_of_le hcx_ge with hcm1 | hcgt
    · exfalso; rw [← hcm1] at hpyth_x; linarith [pow_pos hsx_pos 3]
    · linarith
  have hsym_den_ne : sx * (1 + cy) - sy * (1 + cx) ≠ 0 := two_three_sym_denom_ne_zero hx hy hne
  have hcs_den_eq : ((1 - cx) * (1 + cy) ^ 2 - 2 * sx ^ 2 * sy * (1 + cy) +
      sx * sy ^ 2 * (1 + cx)) * (1 + cx) = sx * (sx * (1 + cy) - sy * (1 + cx)) ^ 2 := by
    linear_combination (1 + cy) ^ 2 * (-hpyth_x)
  have hcs_den_ne : (1 - cx) * (1 + cy) ^ 2 - 2 * sx ^ 2 * sy * (1 + cy) +
      sx * sy ^ 2 * (1 + cx) ≠ 0 := fun h0 ↦
    hsym_den_ne (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by rw [← hcs_den_eq, h0, zero_mul])).resolve_left hsx_pos.ne'))
  have hnum_eq : ((1 - cx) * (1 + cy) - sx * sy ^ 2) * (1 + cx) =
      sx * (sx ^ 2 * (1 + cy) - sy ^ 2 * (1 + cx)) := by
    linear_combination (1 + cy) * (-hpyth_x)
  rw [sinPQ_two_three_add_sym hx hy hxy hne]
  change 2 * (sx - sy) * (sx ^ 2 * (1 + cy) - sy ^ 2 * (1 + cx)) /
        (sx * (1 + cy) - sy * (1 + cx)) ^ 2 =
      2 * (sx - sy) * ((1 - cx) * (1 + cy) - sx * sy ^ 2) /
        ((1 - cx) * (1 + cy) ^ 2 - 2 * sx ^ 2 * sy * (1 + cy) + sx * sy ^ 2 * (1 + cx))
  rw [div_eq_div_iff (pow_ne_zero 2 hsym_den_ne) hcs_den_ne]
  refine mul_right_cancel₀ h1cx_pos.ne' ?_
  calc 2 * (sx - sy) * (sx ^ 2 * (1 + cy) - sy ^ 2 * (1 + cx)) *
        ((1 - cx) * (1 + cy) ^ 2 - 2 * sx ^ 2 * sy * (1 + cy) + sx * sy ^ 2 * (1 + cx)) *
        (1 + cx)
      = 2 * (sx - sy) * (sx * (sx ^ 2 * (1 + cy) - sy ^ 2 * (1 + cx))) *
          (sx * (1 + cy) - sy * (1 + cx)) ^ 2 := by
        linear_combination 2 * (sx - sy) * (sx ^ 2 * (1 + cy) - sy ^ 2 * (1 + cx)) * hcs_den_eq
    _ = 2 * (sx - sy) * ((1 - cx) * (1 + cy) - sx * sy ^ 2) *
          (sx * (1 + cy) - sy * (1 + cx)) ^ 2 * (1 + cx) := by
        linear_combination -2 * (sx - sy) * (sx * (1 + cy) - sy * (1 + cx)) ^ 2 * hnum_eq

/-- Cox–Shurman double-angle formula for `sinPQ 2 3 (2 * x)` on `[0, piPQFinite 2 3 / 2)`. -/
theorem sinPQ_two_three_two_mul {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 3 / 2)) :
    sinPQ 2 3 (2 * x) =
      4 * sinPQ 2 3 x * cosPQ 2 3 x * (3 + cosPQ 2 3 x) ^ 3 /
        ((1 + cosPQ 2 3 x) * (8 + sinPQ 2 3 x ^ 3) ^ 2) := by
  have hpi : 0 < piPQFinite 2 3 := piPQFinite_pos one_lt_two (by norm_num)
  have hx_full : x ∈ Ico (0 : ℝ) (piPQFinite 2 3) := ⟨hx.1, by linarith [hx.2]⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := rpow_pos_of_pos two_pos _
  set α : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  set u : ℝ := x / α
  have hu0 : 0 ≤ u := div_nonneg hx.1 hpow.le
  have hu4 : u < piPQFinite (3 / 2) 3 / 4 := by
    rw [div_lt_iff₀' hpow, ← piPQFinite_two_three_div_two]
    exact hx.2
  have hu_mem : u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) :=
    ⟨hu0, by linarith [piPQFinite_pos (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3)]⟩
  have h2u_mem : 2 * u ∈ Ico (0 : ℝ) (piPQFinite (3 / 2) 3 / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨_, hsx, hcx_add, hcx_sub, hRu_pos⟩ := two_three_in_three_halves_three hx_full
  set Su := sinPQ (3 / 2) 3 u
  set Ru := cosPQ (3 / 2) 3 u ^ (1 / 2 : ℝ)
  set sx := sinPQ 2 3 x
  set cx := cosPQ 2 3 x
  have hR3 := cosPQ_three_halves_three_rpow_half_cube hu_mem
  have hcos_eq : cx = Ru ^ 3 - Su ^ 3 := by
    have h := cosPQ_two_three_eq_three_halves_three_Ico hu_mem
    rw [mul_div_cancel₀ x hpow.ne', ← hR3] at h
    exact h
  have hsx_nonneg : 0 ≤ sx :=
    (sinPQ_mem_Ico_of_mem_halfPeriod zero_lt_two (by norm_num) hx.1
      (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ hx.2)).1
  have hcx_pos : 0 < cx :=
    cosPQ_pos_of_abs_lt zero_lt_two (by norm_num)
      (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hpyth : sx ^ 3 + cx ^ 2 = 1 := sinPQ_two_three_cube_add_cosPQ_sq hx_full
  have hSu0 : 0 ≤ Su := sinPQ_three_halves_three_nonneg hu_mem
  have h1S3_pos : 0 < 1 + Su ^ 3 := by linarith [pow_nonneg hSu0 3]
  have h1cx_pos : 0 < 1 + cx := by linarith
  have h8sx_pos : 0 < 8 + sx ^ 3 := by linarith [pow_nonneg hsx_nonneg 3]
  have hlhs := sinPQ_two_three_eq_three_halves_three_Ico h2u_mem
  rw [show α * (2 * u) = 2 * x by dsimp only [u]; field_simp [hpow.ne'],
    sinPQ_three_halves_three_two_mul hu0 hu4,
    cosPQ_three_halves_three_rpow_half_two_mul hu0 hu4, ← hR3] at hlhs
  have h1R3 : 1 + Ru ^ 3 = (3 + cx) / 2 := by linarith
  have h1S3 : 1 + Su ^ 3 = (3 - cx) / 2 := by linarith
  have hR3_eq : Ru ^ 3 = (1 + cx) / 2 := by linarith
  have hprod_3 : (3 + cx) * (3 - cx) = 8 + sx ^ 3 := by linear_combination -hpyth
  change sinPQ 2 3 (2 * x) = 4 * sx * cx * (3 + cx) ^ 3 / ((1 + cx) * (8 + sx ^ 3) ^ 2)
  have hlhs' : sinPQ 2 3 (2 * x) =
      α * (Su * (1 + Ru ^ 3)) * (Ru ^ 3 - Su ^ 3) / (Ru * (1 + Su ^ 3) * (Ru * (1 + Su ^ 3))) := by
    change sinPQ 2 3 (2 * x) = α * (Su * (1 + Ru ^ 3) / (Ru * (1 + Su ^ 3))) *
      ((Ru ^ 3 - Su ^ 3) / (Ru * (1 + Su ^ 3))) at hlhs
    rw [hlhs]
    field_simp [hRu_pos.ne', h1S3_pos.ne']
  rw [hlhs', div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hRu_pos.ne' h1S3_pos.ne') (mul_ne_zero hRu_pos.ne' h1S3_pos.ne'))
    (mul_ne_zero h1cx_pos.ne' (pow_ne_zero 2 h8sx_pos.ne'))]
  calc α * (Su * (1 + Ru ^ 3)) * (Ru ^ 3 - Su ^ 3) * ((1 + cx) * (8 + sx ^ 3) ^ 2)
      = (α * Su * Ru) * (1 + Ru ^ 3) * (Ru ^ 3 - Su ^ 3) *
          ((1 + cx) * ((3 + cx) * (3 - cx)) ^ 2) / Ru := by
        rw [hprod_3]; field_simp [hRu_pos.ne']
    _ = sx * cx * ((3 + cx) / 2) * ((1 + cx) * (3 + cx) ^ 2 * (3 - cx) ^ 2) / Ru := by
        rw [← hsx, ← hcos_eq, h1R3]; ring
    _ = 4 * sx * cx * (3 + cx) ^ 3 * (Ru ^ 3 * ((3 - cx) / 2) ^ 2) / Ru := by
        rw [hR3_eq]; ring
    _ = 4 * sx * cx * (3 + cx) ^ 3 * (Ru * (1 + Su ^ 3) * (Ru * (1 + Su ^ 3))) := by
        rw [← h1S3]; field_simp [hRu_pos.ne']

end GeneralizedTrig

end
