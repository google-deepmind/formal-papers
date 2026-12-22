module

public import PaperLib.Analysis.Gabor.SplineWindow
public import PaperLib.Analysis.Gabor.ZibulskiZeevi

/-!
# Gabor Analysis: Cardinal B-Splines and the Lemvig–Nielsen Obstruction

Zak-transform properties and the Lemvig–Nielsen rational-density Gabor frame obstruction for the
centered cardinal B-splines `PaperLib.Gabor.centeredBSpline n` (`n ≥ 1`) defined in
`PaperLib.Analysis.Gabor.SplineWindow`, including:
- zero-frequency positivity of `(Z g)(x, 0)` for `centeredBSpline n` and its dilates `s ↦ Q_n(s/b)`;
- signed fractional part `Gabor.signedFract` (over Mathlib's `round`);
- the Zak-transform convolution recurrence and closed zero-interval theorem at `γ = k / R(b)`;
- the Lemvig–Nielsen Gabor frame obstruction (`n ≥ 2`, `b > 3/2`, `a * b = p / q`,
  `|F(b)| ≤ 1 / (n q)`) and separating witnesses at `n = 1` and `n = 2`.

## Main declarations

- Zero-frequency Zak transform (`Gabor`): `zakTransform_centeredBSpline_zero`,
  `zakTransform_centeredBSpline_div_zero_pos`, `zakTransform_centeredBSpline_div_zero_ne_zero`.
- Rounding and Zak-domain zero intervals (`Gabor`): `signedFract`, `signedFract_def`,
  `signedFract_apply`, `mem_Ico_signedFract`, `abs_signedFract_le`, `round_add_signedFract`,
  `two_le_round_of_three_div_two_lt`, `zakTransform_centeredBSpline_add_one_div`,
  `zakTransform_centeredBSpline_one_eq_zero_of_mem_Ioo`,
  `zakTransform_centeredBSpline_eq_zero_of_mem_Icc`,
  `zakTransform_centeredBSpline_add_int_eq_zero_of_mem_Icc`.
- Lemvig–Nielsen obstruction and witnesses (`Gabor`):
  `not_isGaborFrame_centeredBSpline_of_abs_fract_le`,
  `isGaborFrame_centeredBSpline_one_fifth_five_halves`,
  `not_isGaborFrame_centeredBSpline_two_one_fourth_two`,
  `not_isGaborFrame_centeredBSpline_two_two_ninths_nine_fourths`.

## References

* Alexander Stangl, Christina Frederick, *The frameset of the second-order B-Spline along
  $ab=1/q$*, arXiv:2609.00481 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Gabor

open PaperLib.Gabor

/-! ### 1. Zero-frequency Zak transform of centered B-splines -/

/-- At zero frequency, the Zak transform of `s ↦ (centeredBSpline n s : ℂ)` (`2 ≤ n`) is
identically `1`. -/
theorem zakTransform_centeredBSpline_zero {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    zakTransform (fun s ↦ (centeredBSpline n s : ℂ)) x 0 = 1 := by
  rw [zakTransform_def]
  simp_rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_tsum, sum_centeredBSpline_int_shift hn x, Complex.ofReal_one]

/-- For `1 ≤ n` and `1 / n < b`, the zero-frequency Zak transform of the dilated B-spline
`s ↦ (centeredBSpline n (s / b) : ℂ)` is real and strictly positive everywhere. -/
theorem zakTransform_centeredBSpline_div_zero_pos {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb : 1 / (n : ℝ) < b) (x : ℝ) :
    0 < (zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) x 0).re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb_pos : 0 < b := lt_trans (one_div_pos.mpr hn_pos) hb
  have hmem : MemWienerShiftSpace (fun s ↦ (centeredBSpline n (s / b) : ℂ)) :=
    (memWienerShiftSpace_centeredBSpline n).comp_div hb_pos.ne'
  have hsum_real : Summable (fun m : ℤ ↦ centeredBSpline n ((x - m) / b)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ centeredBSpline_nonneg n _) (fun m ↦ ?_)
      (hmem.summable_norm_shift x)
    rw [Complex.norm_real, Real.norm_of_nonneg (centeredBSpline_nonneg n _)]
  have hzak : zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) x 0 =
      ((∑' m : ℤ, centeredBSpline n ((x - m) / b) : ℝ) : ℂ) := by
    rw [zakTransform_def]
    simp_rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact (Complex.ofReal_tsum _).symm
  rw [hzak, Complex.ofReal_re]
  let m₀ : ℤ := ⌊x + 1 / 2⌋
  have hm₀_lo : -(1 / 2 : ℝ) ≤ x - (m₀ : ℝ) := by
    have h1 : (m₀ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    linarith
  have hm₀_hi : x - (m₀ : ℝ) < 1 / 2 := by
    have h2 : x + 1 / 2 < (m₀ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
    linarith
  have habs : |(x - m₀) / b| < (n : ℝ) / 2 := by
    rw [abs_div, abs_of_pos hb_pos, div_lt_iff₀ hb_pos]
    have hnb : 1 < (n : ℝ) * b := by rwa [div_lt_iff₀ hn_pos, mul_comm] at hb
    have hx_le : |x - m₀| ≤ 1 / 2 := abs_le.mpr ⟨hm₀_lo, hm₀_hi.le⟩
    linarith
  have hpos_m₀ : 0 < centeredBSpline n ((x - m₀) / b) :=
    centeredBSpline_pos_on_Ioo hn ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩
  exact hpos_m₀.trans_le (hsum_real.le_tsum m₀ fun _ _ ↦ centeredBSpline_nonneg n _)

/-- For `2 ≤ n` and `1 / 2 < b`, the zero-frequency Zak transform of
`s ↦ (centeredBSpline n (s / b) : ℂ)` never vanishes. -/
theorem zakTransform_centeredBSpline_div_zero_ne_zero {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hb : 1 / 2 < b) (x : ℝ) :
    zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) x 0 ≠ 0 := by
  have hnb : 1 / (n : ℝ) < b := lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hn)) hb
  have hpos := zakTransform_centeredBSpline_div_zero_pos (by omega) hnb x
  intro h0
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-! ### 2. Rounding, signed fractional part, and the Zak zero-interval theorem -/

/-- Signed fractional part `F(x) = x - round x ∈ [-1/2, 1/2)`. -/
def signedFract (x : ℝ) : ℝ := x - round x

/-- Definitional unfolding of `Gabor.signedFract`. -/
theorem signedFract_def (x : ℝ) : signedFract x = x - round x := by rfl

/-- Evaluation formula for `Gabor.signedFract`. -/
theorem signedFract_apply (x : ℝ) : signedFract x = x - round x := signedFract_def x

/-- The signed fractional part always lies in `[-1/2, 1/2)`. -/
theorem mem_Ico_signedFract (x : ℝ) : signedFract x ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [signedFract_apply, round_eq, Set.mem_Ico]
  exact ⟨by linarith [Int.floor_le (x + 1 / 2)], by linarith [Int.lt_floor_add_one (x + 1 / 2)]⟩

/-- Bound `|signedFract x| ≤ 1 / 2`. -/
theorem abs_signedFract_le (x : ℝ) : |signedFract x| ≤ 1 / 2 := abs_sub_round x

/-- Decomposition `round x + signedFract x = x`. -/
theorem round_add_signedFract (x : ℝ) : (round x : ℝ) + signedFract x = x := by
  rw [signedFract_apply]; ring

/-- If `3 / 2 < b`, then `2 ≤ round b`. -/
theorem two_le_round_of_three_div_two_lt {b : ℝ} (hb : 3 / 2 < b) : 2 ≤ round b := by
  rw [round_eq]
  exact Int.le_floor.mpr (by push_cast; linarith)

private lemma centeredBSpline_eq_zero_of_abs_gt (n : ℕ) {x : ℝ} (hx : (n : ℝ) / 2 < |x|) :
    centeredBSpline n x = 0 := by
  cases n with
  | zero => simp
  | succ k =>
    refine centeredBSpline_eq_zero_of_notMem (by omega) fun hmem ↦ ?_
    have habs : |x| ≤ ((k + 1 : ℕ) : ℝ) / 2 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    linarith

private lemma intervalIntegrable_centeredBSpline_div (n : ℕ) {b : ℝ} (hb : 0 < b)
    (m : ℤ) (a c : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ centeredBSpline n ((v - m) / b)) volume a c := by
  have hqmp : QuasiMeasurePreserving (fun v : ℝ ↦ (v - (m : ℝ)) / b) volume volume := by
    have h1 : QuasiMeasurePreserving (fun v : ℝ ↦ v - (m : ℝ)) volume volume :=
      (measurePreserving_sub_right volume (m : ℝ)).quasiMeasurePreserving
    have h2 : QuasiMeasurePreserving (fun v : ℝ ↦ b⁻¹ * v) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hb.ne')
    have hcomp := h2.comp h1
    simpa only [Function.comp_def, mul_comm b⁻¹, ← div_eq_mul_inv] using hcomp
  have hle_const : IntegrableOn (fun v : ℝ ↦ centeredBSpline n ((v - m) / b))
      (Set.uIoc a c) volume := by
    rw [Set.uIoc]
    refine (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · exact ((integrable_centeredBSpline n).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
        |>.mono_measure Measure.restrict_le_self)
    · filter_upwards with v
      rw [Real.norm_of_nonneg (centeredBSpline_nonneg n _)]
      exact centeredBSpline_le_one n _
  exact intervalIntegrable_iff.mpr hle_const

private lemma intervalIntegrable_centeredBSplineC_div (n : ℕ) {b : ℝ} (hb : 0 < b)
    (m : ℤ) (a c : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ (centeredBSpline n ((v - m) / b) : ℂ)) volume a c := by
  have h := intervalIntegrable_centeredBSpline_div n hb m a c
  exact ⟨h.1.ofReal, h.2.ofReal⟩

/-- Zak-transform convolution recurrence for dilated cardinal B-splines: for `1 ≤ n` and `b > 0`,
`(Z g_{n+1})(x, y) = (1 / b) * ∫ v in (x - b/2)..(x + b/2), (Z g_n)(v, y) dv` where
`g_n(s) = centeredBSpline n (s / b)`. -/
theorem zakTransform_centeredBSpline_add_one_div {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b)
    (x y : ℝ) :
    zakTransform (fun s ↦ (centeredBSpline (n + 1) (s / b) : ℂ)) x y =
      (1 / (b : ℂ)) * ∫ v in (x - b / 2)..(x + b / 2),
        zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) v y := by
  let S : Finset ℤ := Finset.Icc ⌊x - ((n + 1 : ℕ) : ℝ) * b / 2 - 1⌋
    ⌈x + ((n + 1 : ℕ) : ℝ) * b / 2 + 1⌉
  have hvan_next : ∀ m ∉ S, centeredBSpline (n + 1) ((x - m) / b) = 0 := fun m hm ↦ by
    refine centeredBSpline_eq_zero_of_abs_gt (n + 1) ?_
    rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb]
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hlt | hgt
    · have hm' : (m : ℝ) + 1 ≤ (⌊x - ((n + 1 : ℕ) : ℝ) * b / 2 - 1⌋ : ℝ) :=
        by exact_mod_cast Int.lt_iff_add_one_le.mp hlt
      have hfl := Int.floor_le (x - ((n + 1 : ℕ) : ℝ) * b / 2 - 1)
      exact lt_abs.mpr (Or.inl (by linarith))
    · have hm' : (⌈x + ((n + 1 : ℕ) : ℝ) * b / 2 + 1⌉ : ℝ) + 1 ≤ (m : ℝ) :=
        by exact_mod_cast Int.lt_iff_add_one_le.mp hgt
      have hce := Int.le_ceil (x + ((n + 1 : ℕ) : ℝ) * b / 2 + 1)
      exact lt_abs.mpr (Or.inr (by linarith))
  have hvan_prev : ∀ v ∈ Set.Icc (x - b / 2) (x + b / 2), ∀ m ∉ S,
      centeredBSpline n ((v - m) / b) = 0 := fun v hv m hm ↦ by
    refine centeredBSpline_eq_zero_of_abs_gt n ?_
    rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb]
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
    rw [Set.mem_Icc] at hv
    rcases hm with hlt | hgt
    · have hm' : (m : ℝ) + 1 ≤ (⌊x - ((n + 1 : ℕ) : ℝ) * b / 2 - 1⌋ : ℝ) :=
        by exact_mod_cast Int.lt_iff_add_one_le.mp hlt
      have hfl := Int.floor_le (x - ((n + 1 : ℕ) : ℝ) * b / 2 - 1)
      push_cast at hm' hfl ⊢
      exact lt_abs.mpr (Or.inl (by linarith [hv.1]))
    · have hm' : (⌈x + ((n + 1 : ℕ) : ℝ) * b / 2 + 1⌉ : ℝ) + 1 ≤ (m : ℝ) :=
        by exact_mod_cast Int.lt_iff_add_one_le.mp hgt
      have hce := Int.le_ceil (x + ((n + 1 : ℕ) : ℝ) * b / 2 + 1)
      push_cast at hm' hce ⊢
      exact lt_abs.mpr (Or.inr (by linarith [hv.2]))
  have hlhs : zakTransform (fun s ↦ (centeredBSpline (n + 1) (s / b) : ℂ)) x y =
      ∑ m ∈ S, (centeredBSpline (n + 1) ((x - m) / b) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * m * y) := by
    rw [zakTransform_def]
    exact tsum_eq_sum fun m hm ↦ by simp [hvan_next m hm]
  have hintegrand : ∀ v ∈ Set.uIcc (x - b / 2) (x + b / 2),
      zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) v y =
      ∑ m ∈ S, (centeredBSpline n ((v - m) / b) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * m * y) := fun v hv ↦ by
    rw [Set.uIcc_of_le (by linarith : x - b / 2 ≤ x + b / 2)] at hv
    rw [zakTransform_def]
    exact tsum_eq_sum fun m hm ↦ by simp [hvan_prev v hv m hm]
  have hint_m : ∀ m ∈ S, IntervalIntegrable (fun v : ℝ ↦
      (centeredBSpline n ((v - m) / b) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * m * y)) volume (x - b / 2) (x + b / 2) :=
    fun m _ ↦ (intervalIntegrable_centeredBSplineC_div n hb m (x - b / 2) (x + b / 2)).mul_const _
  rw [hlhs, intervalIntegral.integral_congr hintegrand,
    intervalIntegral.integral_finsetSum hint_m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]
  have hsingle : (1 / (b : ℂ)) * (∫ v in (x - b / 2)..(x + b / 2),
      (centeredBSpline n ((v - m) / b) : ℂ)) = (centeredBSpline (n + 1) ((x - m) / b) : ℂ) := by
    have hcomp : ∫ v in (x - b / 2)..(x + b / 2), centeredBSpline n ((v - m) / b) =
        b * centeredBSpline (n + 1) ((x - m) / b) := by
      rw [centeredBSpline_succ_apply hn,
        show (fun v : ℝ ↦ centeredBSpline n ((v - m) / b)) =
          (fun v : ℝ ↦ centeredBSpline n ((v - m) * b⁻¹)) by simp only [div_eq_mul_inv],
        intervalIntegral.integral_comp_sub_right (fun u ↦ centeredBSpline n (u * b⁻¹)) (m : ℝ),
        intervalIntegral.integral_comp_mul_right (fun w ↦ centeredBSpline n w) (inv_ne_zero hb.ne'),
        inv_inv, smul_eq_mul]
      congr 2 <;> field_simp [hb.ne'] <;> ring
    have hLift : ∫ v in (x - b / 2)..(x + b / 2), (centeredBSpline n ((v - m) / b) : ℂ) =
        ((∫ v in (x - b / 2)..(x + b / 2), centeredBSpline n ((v - m) / b) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm
        (intervalIntegrable_centeredBSpline_div n hb m (x - b / 2) (x + b / 2))
    rw [hLift, hcomp, Complex.ofReal_mul, ← mul_assoc, one_div,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'), one_mul]
  rw [← hsingle]
  ring

private lemma intervalIntegrable_zakTransform_centeredBSpline_div (n : ℕ) {b : ℝ} (hb : 0 < b)
    (y a c : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) u y)
      volume a c := by
  let lo : ℝ := min a c
  let hi : ℝ := max a c
  let S : Finset ℤ := Finset.Icc ⌊lo - (n : ℝ) * b / 2 - 1⌋ ⌈hi + (n : ℝ) * b / 2 + 1⌉
  have heq : Set.EqOn (fun u : ℝ ↦ zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) u y)
      (fun u : ℝ ↦ ∑ m ∈ S, (centeredBSpline n ((u - m) / b) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * m * y)) (Set.uIcc a c) := fun u hu ↦ by
    dsimp only
    rw [Set.mem_uIcc] at hu
    have hlo : lo ≤ u := by
      dsimp only [lo]
      rcases hu with h | h
      · exact (min_le_left _ _).trans h.1
      · exact (min_le_right _ _).trans h.1
    have hhi : u ≤ hi := by
      dsimp only [hi]
      rcases hu with h | h
      · exact h.2.trans (le_max_right _ _)
      · exact h.2.trans (le_max_left _ _)
    rw [zakTransform_def]
    refine tsum_eq_sum fun m hm ↦ ?_
    have hvan : centeredBSpline n ((u - m) / b) = 0 := by
      refine centeredBSpline_eq_zero_of_abs_gt n ?_
      rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb]
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
      rcases hm with hlt | hgt
      · have hm' : (m : ℝ) + 1 ≤ (⌊lo - (n : ℝ) * b / 2 - 1⌋ : ℝ) :=
          by exact_mod_cast Int.lt_iff_add_one_le.mp hlt
        have hfl := Int.floor_le (lo - (n : ℝ) * b / 2 - 1)
        exact lt_abs.mpr (Or.inl (by linarith))
      · have hm' : (⌈hi + (n : ℝ) * b / 2 + 1⌉ : ℝ) + 1 ≤ (m : ℝ) :=
          by exact_mod_cast Int.lt_iff_add_one_le.mp hgt
        have hce := Int.le_ceil (hi + (n : ℝ) * b / 2 + 1)
        exact lt_abs.mpr (Or.inr (by linarith))
    simp [hvan]
  have hint_sum : IntervalIntegrable (fun u : ℝ ↦ ∑ m ∈ S,
      (centeredBSpline n ((u - m) / b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * y))
      volume a c := by
    have hs := IntervalIntegrable.sum S (f := fun m u ↦
      (centeredBSpline n ((u - m) / b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * y))
      fun m _ ↦ (intervalIntegrable_centeredBSplineC_div n hb m a c).mul_const _
    simpa only [Finset.sum_fn] using hs
  exact hint_sum.congr fun u hu ↦ (heq (Set.Ioc_subset_Icc_self hu)).symm

private lemma exp_two_pi_I_div_pow_nat {k : ℤ} {N : ℤ} (hN : 2 ≤ N) :
    (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / N))) ^ N.toNat = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hN_cast : (N.toNat : ℂ) = (N : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ N)
  rw [← Complex.exp_natCast_mul, hN_cast,
    show (N : ℂ) * (2 * Real.pi * Complex.I * ((k : ℝ) / N)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN0]]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma exp_two_pi_I_div_ne_one {k N : ℤ} (hN : 2 ≤ N) (hk : ¬ N ∣ k) :
    Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / N)) ≠ 1 := by
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im] at him
  have hN0 : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : (k : ℝ) / (N : ℝ) = (m : ℝ) := by
    have him' : 2 * Real.pi * ((k : ℝ) / (N : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
      simpa [Complex.div_ofReal_re, Complex.div_ofReal_im] using him
    exact mul_left_cancel₀ hpi (by linarith)
  have hmul : (k : ℝ) = ((m * N : ℤ) : ℝ) := by
    push_cast; exact (div_eq_iff hN0).mp hreal
  exact hk ⟨m, Int.cast_inj.mp (by push_cast at hmul ⊢; linarith : (k : ℝ) = ((N * m : ℤ) : ℝ))⟩

private lemma sum_range_exp_two_pi_I_div {k N : ℤ} (hN : 2 ≤ N) (hk : ¬ N ∣ k) :
    ∑ j ∈ Finset.range N.toNat,
      (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / N))) ^ j = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / N))
  have hmul := geom_sum_mul ζ N.toNat
  rw [exp_two_pi_I_div_pow_nat hN, sub_self] at hmul
  exact mul_eq_zero.mp hmul |>.resolve_right (sub_ne_zero.mpr (exp_two_pi_I_div_ne_one hN hk))

private lemma integral_zakTransform_centeredBSpline_period_eq_zero (n : ℕ) {b : ℝ} (hb : 0 < b)
    {N k : ℤ} (hN : 2 ≤ N) (hk : ¬ N ∣ k) (a : ℝ) :
    ∫ u in a..(a + (N : ℝ)),
      zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) u ((k : ℝ) / N) = 0 := by
  let H : ℝ → ℂ := fun u ↦
    zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) u ((k : ℝ) / N)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / N))
  have hN_cast : (N.toNat : ℝ) = (N : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ N)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ ↦ a + (j : ℝ)) (n := N.toNat) (f := H) fun j _ ↦ by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        intervalIntegrable_zakTransform_centeredBSpline_div n hb ((k : ℝ) / N) (a + j)
          (a + j + 1)
  rw [Nat.cast_zero, add_zero, hN_cast] at hsplit
  change ∑ j ∈ Finset.range N.toNat, ∫ u in (a + (j : ℝ))..(a + ((j + 1 : ℕ) : ℝ)), H u =
    ∫ u in a..(a + (N : ℝ)), H u at hsplit
  rw [← hsplit]
  have hterm : ∀ j : ℕ, ∫ u in (a + (j : ℝ))..(a + ((j + 1 : ℕ) : ℝ)), H u =
      ζ ^ j * ∫ v in a..(a + 1), H v := fun j ↦ by
    rw [show a + ((j + 1 : ℕ) : ℝ) = (a + 1) + (j : ℝ) by push_cast; ring,
      ← intervalIntegral.integral_comp_add_right H (j : ℝ)]
    have hshift : ∀ v : ℝ, H (v + (j : ℝ)) = ζ ^ j * H v := fun v ↦ by
      dsimp only [H, ζ]
      rw [show v + (j : ℝ) = v + ((j : ℤ) : ℝ) by push_cast; rfl, zakTransform_add_int_left,
        ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
    simp_rw [hshift, intervalIntegral.integral_const_mul]
  change ∑ j ∈ Finset.range N.toNat, ∫ u in (a + (j : ℝ))..(a + ((j + 1 : ℕ) : ℝ)), H u = 0
  simp_rw [hterm]
  rw [← Finset.sum_mul, sum_range_exp_two_pi_I_div hN hk, zero_mul]

/-- Open zero interval for the order-`1` cardinal B-spline Zak transform: for `b > 3/2`,
`N = round b ≥ 2`, `ε = signedFract b`, and `¬ N ∣ k`, the Zak transform of `s ↦ Q_1(s / b)`
at frequency `k / N` vanishes on `(N / 2 + |ε| / 2, N / 2 + 1 - |ε| / 2)`. -/
theorem zakTransform_centeredBSpline_one_eq_zero_of_mem_Ioo {b : ℝ} (hb : 3 / 2 < b) {k : ℤ}
    (hk : ¬ round b ∣ k) {x : ℝ}
    (hx : x ∈ Set.Ioo ((round b : ℝ) / 2 + |signedFract b| / 2)
      ((round b : ℝ) / 2 + 1 - |signedFract b| / 2)) :
    zakTransform (fun s ↦ (centeredBSpline 1 (s / b) : ℂ)) x ((k : ℝ) / round b) = 0 := by
  let N : ℤ := round b
  let ε : ℝ := signedFract b
  have hN : 2 ≤ N := two_le_round_of_three_div_two_lt hb
  have hb_pos : 0 < b := by linarith
  have hb_eq : b = (N : ℝ) + ε := (round_add_signedFract b).symm
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / N))
  rw [Set.mem_Ioo] at hx
  have hlo_ε : ε ≤ |ε| := le_abs_self ε
  have hneg_ε : -ε ≤ |ε| := neg_le_abs ε
  have hx_lo_b : 0 < x - b / 2 := by linarith
  have hx_hi_b : x - b / 2 < 1 := by linarith
  have hy_lo_b : (N : ℝ) < x + b / 2 := by linarith
  have hy_hi_b : x + b / 2 < (N : ℝ) + 1 := by linarith
  have hterm : ∀ m : ℤ,
      (centeredBSpline 1 ((x - m) / b) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * m * ((k : ℝ) / N)) =
        if m ∈ Finset.Icc (1 : ℤ) N then ζ ^ m else 0 := fun m ↦ by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * m * ((k : ℝ) / N)) = ζ ^ m := by
      dsimp only [ζ]
      rw [← Complex.exp_intCast_mul]
      congr 1; push_cast; ring
    by_cases hm : m ∈ Finset.Icc (1 : ℤ) N
    · rw [Finset.mem_Icc] at hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
      have hmem : (x - m) / b ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        rw [Set.mem_Icc, le_div_iff₀ hb_pos, div_le_iff₀ hb_pos]
        exact ⟨by linarith, by linarith⟩
      simp only [Finset.mem_Icc.mpr hm, ↓reduceIte]
      rw [centeredBSpline_one_apply, Set.indicator_of_mem hmem, Complex.ofReal_one, one_mul, hexp]
    · simp only [hm, ↓reduceIte, centeredBSpline_one_apply]
      rw [Set.indicator_of_notMem, Complex.ofReal_zero, zero_mul]
      intro hmem
      rw [Set.mem_Icc, le_div_iff₀ hb_pos, div_le_iff₀ hb_pos] at hmem
      have h1 : (0 : ℤ) < m := by exact_mod_cast (by linarith [hmem.2] : (0 : ℝ) < (m : ℝ))
      have h2 : m < N + 1 := by exact_mod_cast (by linarith [hmem.1] : (m : ℝ) < (N : ℝ) + 1)
      exact hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [zakTransform_def]
  have htsum : ∑' m : ℤ, (centeredBSpline 1 ((x - m) / b) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * m * (((k : ℝ) / (round b : ℝ) : ℝ) : ℂ)) =
      ∑ m ∈ Finset.Icc (1 : ℤ) N, ζ ^ m := by
    have hterm' : ∀ m : ℤ,
        (centeredBSpline 1 ((x - m) / b) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * m * (((k : ℝ) / (round b : ℝ) : ℝ) : ℂ)) =
          if m ∈ Finset.Icc (1 : ℤ) N then ζ ^ m else 0 := fun m ↦ by
      simpa only [N, Complex.ofReal_div, Complex.ofReal_intCast] using hterm m
    simp_rw [hterm']
    rw [tsum_eq_sum (s := Finset.Icc (1 : ℤ) N) fun m hm ↦ by simp [hm]]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
  change ∑' m : ℤ, (centeredBSpline 1 ((x - m) / b) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * m * (((k : ℝ) / (round b : ℝ) : ℝ) : ℂ)) = 0
  rw [htsum]
  have hsum : ∑ m ∈ Finset.Icc (1 : ℤ) N, ζ ^ m =
      ζ * ∑ j ∈ Finset.range N.toNat, ζ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (m : ℤ) _ ↦ (m - 1).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hm1 : 0 ≤ m - 1 := by omega
      have hpow : (ζ : ℂ) ^ m = ζ * ζ ^ (m - 1).toNat := by
        have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
        rw [← zpow_natCast, Int.toNat_of_nonneg hm1, ← zpow_one_add₀ hζ0]
        congr 1; omega
      exact hpow
  rw [hsum, sum_range_exp_two_pi_I_div hN hk, mul_zero]

private lemma zakTransform_centeredBSpline_zero_interval_aux {b : ℝ} (hb : 3 / 2 < b) {k : ℤ}
    (hk : ¬ round b ∣ k) :
    ∀ n : ℕ,
      (1 ≤ n → ∀ x ∈ Set.Ioo ((n : ℝ) * (round b : ℝ) / 2 + (n : ℝ) * |signedFract b| / 2)
        ((n : ℝ) * (round b : ℝ) / 2 + 1 - (n : ℝ) * |signedFract b| / 2),
        zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) x ((k : ℝ) / round b) = 0) ∧
      (2 ≤ n → ∀ x ∈ Set.Icc ((n : ℝ) * (round b : ℝ) / 2 + (n : ℝ) * |signedFract b| / 2)
        ((n : ℝ) * (round b : ℝ) / 2 + 1 - (n : ℝ) * |signedFract b| / 2),
        zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) x
          ((k : ℝ) / round b) = 0) := by
  let N : ℤ := round b
  let ε : ℝ := signedFract b
  have hN : 2 ≤ N := two_le_round_of_three_div_two_lt hb
  have hb_pos : 0 < b := by linarith
  have hb_eq : b = (N : ℝ) + ε := (round_add_signedFract b).symm
  intro n
  induction n with
  | zero => exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ x hx ↦ ?_, fun h ↦ by omega⟩
      have hx' : x ∈ Set.Ioo ((round b : ℝ) / 2 + |signedFract b| / 2)
          ((round b : ℝ) / 2 + 1 - |signedFract b| / 2) := by
        simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hx
      exact zakTransform_centeredBSpline_one_eq_zero_of_mem_Ioo hb hk hx'
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hstep : ∀ x ∈ Set.Icc
          (((m + 2 : ℕ) : ℝ) * (N : ℝ) / 2 + ((m + 2 : ℕ) : ℝ) * |ε| / 2)
          (((m + 2 : ℕ) : ℝ) * (N : ℝ) / 2 + 1 - ((m + 2 : ℕ) : ℝ) * |ε| / 2),
          zakTransform (fun s ↦ (centeredBSpline (m + 2) (s / b) : ℂ)) x ((k : ℝ) / N) = 0 := by
        intro x hx
        rw [Set.mem_Icc] at hx
        rw [show m + 2 = (m + 1) + 1 from rfl,
          zakTransform_centeredBSpline_add_one_div hm1 hb_pos]
        let H : ℝ → ℂ := fun u ↦
          zakTransform (fun s ↦ (centeredBSpline (m + 1) (s / b) : ℂ)) u ((k : ℝ) / N)
        have hper := integral_zakTransform_centeredBSpline_period_eq_zero (m + 1) hb_pos hN hk
          (x - b / 2)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_zakTransform_centeredBSpline_div (m + 1) hb_pos ((k : ℝ) / N)
            (x - b / 2) (x - b / 2 + (N : ℝ)))
          (intervalIntegrable_zakTransform_centeredBSpline_div (m + 1) hb_pos ((k : ℝ) / N)
            (x - b / 2 + (N : ℝ)) (x + b / 2))
        change (∫ u in (x - b / 2)..(x - b / 2 + (N : ℝ)), H u) +
          (∫ u in (x - b / 2 + (N : ℝ))..(x + b / 2), H u) =
          ∫ u in (x - b / 2)..(x + b / 2), H u at hadj
        have hper' : ∫ u in (x - b / 2)..(x - b / 2 + (N : ℝ)), H u = 0 := hper
        change (1 / (b : ℂ)) * ∫ v in (x - b / 2)..(x + b / 2), H v = 0
        rw [← hadj, hper', zero_add]
        have h1 : x - b / 2 + (N : ℝ) = x + (N : ℝ) / 2 - ε / 2 := by rw [hb_eq]; ring
        have h2 : x + b / 2 = x + (N : ℝ) / 2 + ε / 2 := by rw [hb_eq]; ring
        rw [h1, h2]
        by_cases hε0 : ε = 0
        · simp [hε0]
        · have hA_lt_B : x + (N : ℝ) / 2 - |ε| / 2 < x + (N : ℝ) / 2 + |ε| / 2 := by
            have : 0 < |ε| := abs_pos.mpr hε0
            linarith
          have hint_AB :
              ∫ v in (x + (N : ℝ) / 2 - |ε| / 2)..(x + (N : ℝ) / 2 + |ε| / 2), H v = 0 := by
            rw [intervalIntegral.integral_of_le hA_lt_B.le]
            refine setIntegral_eq_zero_of_ae_eq_zero ?_
            have hcount :
                ({x + (N : ℝ) / 2 - |ε| / 2, x + (N : ℝ) / 2 + |ε| / 2} : Set ℝ).Countable :=
              (Set.toFinite _).countable
            filter_upwards [hcount.ae_notMem volume] with v hnot hv
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
            rw [Set.mem_Ioc] at hv
            have hv_sub : v - (N : ℝ) ∈ Set.Ioo
                (((m + 1 : ℕ) : ℝ) * (N : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * |ε| / 2)
                (((m + 1 : ℕ) : ℝ) * (N : ℝ) / 2 + 1 - ((m + 1 : ℕ) : ℝ) * |ε| / 2) := by
              push_cast at hx ⊢
              exact ⟨by linarith [hx.1, hv.1],
                by linarith [hx.2, hv.2, lt_of_le_of_ne hv.2 hnot.2]⟩
            have h0 := (ih.1 hm1) (v - (N : ℝ)) hv_sub
            have hv_eq : v = (v - (N : ℝ)) + (N : ℝ) := by ring
            dsimp only [H]
            rw [hv_eq, zakTransform_add_int_left, h0, mul_zero]
          rcases lt_or_gt_of_ne hε0 with hneg | hpos
          · have habs : |ε| = -ε := abs_of_neg hneg
            rw [intervalIntegral.integral_symm,
              show x + (N : ℝ) / 2 + ε / 2 = x + (N : ℝ) / 2 - |ε| / 2 by linarith,
              show x + (N : ℝ) / 2 - ε / 2 = x + (N : ℝ) / 2 + |ε| / 2 by linarith,
              hint_AB, neg_zero, mul_zero]
          · have habs : |ε| = ε := abs_of_pos hpos
            rw [show x + (N : ℝ) / 2 - ε / 2 = x + (N : ℝ) / 2 - |ε| / 2 by linarith,
              show x + (N : ℝ) / 2 + ε / 2 = x + (N : ℝ) / 2 + |ε| / 2 by linarith,
              hint_AB, mul_zero]
      exact ⟨fun _ x hx ↦ hstep x (Set.Ioo_subset_Icc_self hx), fun _ ↦ hstep⟩

/-- **Lemvig–Nielsen Zak zero-interval theorem** for `2 ≤ n`: for `b > 3/2`, `N = round b`,
`ε = signedFract b`, and `¬ N ∣ k`, the Zak transform of `s ↦ Q_n(s / b)` at frequency `k / N`
vanishes on the closed interval `[n N / 2 + n |ε| / 2, n N / 2 + 1 - n |ε| / 2]`. -/
theorem zakTransform_centeredBSpline_eq_zero_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hb : 3 / 2 < b) {k : ℤ} (hk : ¬ round b ∣ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((n : ℝ) * (round b : ℝ) / 2 + (n : ℝ) * |signedFract b| / 2)
      ((n : ℝ) * (round b : ℝ) / 2 + 1 - (n : ℝ) * |signedFract b| / 2)) :
    zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) x ((k : ℝ) / round b) = 0 :=
  (zakTransform_centeredBSpline_zero_interval_aux hb hk n).2 hn x hx

/-- Integer-shifted version of `zakTransform_centeredBSpline_eq_zero_of_mem_Icc`. -/
theorem zakTransform_centeredBSpline_add_int_eq_zero_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hb : 3 / 2 < b) {k : ℤ} (hk : ¬ round b ∣ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((n : ℝ) * (round b : ℝ) / 2 + (n : ℝ) * |signedFract b| / 2)
      ((n : ℝ) * (round b : ℝ) / 2 + 1 - (n : ℝ) * |signedFract b| / 2))
    (m : ℤ) :
    zakTransform (fun s ↦ (centeredBSpline n (s / b) : ℂ)) (x + m) ((k : ℝ) / round b) = 0 := by
  rw [zakTransform_add_int_left, zakTransform_centeredBSpline_eq_zero_of_mem_Icc hn hb hk hx,
    mul_zero]

/-! ### 3. Lemvig–Nielsen Gabor frame obstruction and separating witnesses -/

/-- **Lemvig–Nielsen Obstruction Theorem**: for any cardinal B-spline of order `n ≥ 2`, if
`b > 3/2`, `a * b = p / q` (`p, q ≥ 1`), and `|signedFract b| ≤ 1 / (n * q)`, then
`𝒢(Q_n, a, b)` is not a Gabor frame for `L²(ℝ, ℂ)`. -/
theorem not_isGaborFrame_centeredBSpline_of_abs_fract_le {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (hb : 3 / 2 < b) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : a * b = (p : ℝ) / q)
    (hfrac : |signedFract b| ≤ 1 / ((n : ℝ) * q)) :
    ¬ IsGaborFrame (fun s ↦ (centeredBSpline n s : ℂ)) a b := by
  have hb_pos : 0 < b := by linarith
  let g : ℝ → ℂ := fun y ↦ (centeredBSpline n (y / b) : ℂ)
  have hg_mem : MemWienerShiftSpace g :=
    (memWienerShiftSpace_centeredBSpline n).comp_div hb_pos.ne'
  have hg_cont : Continuous g := by
    have hC : Continuous (fun s ↦ (centeredBSpline n s : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_centeredBSpline hn)
    exact hC.comp (continuous_id.div_const b)
  rw [isGaborFrame_comp_div_iff hb_pos (fun s ↦ (centeredBSpline n s : ℂ)) a, hab]
  refine not_isGaborFrame_rat_one_of_rank_lt hg_mem hg_cont hp hq ?_
  let N : ℤ := round b
  let ε : ℝ := signedFract b
  have hN : 2 ≤ N := two_le_round_of_three_div_two_lt hb
  have hN_ndiv : ¬ N ∣ 1 := fun hdiv ↦ by
    have := Int.le_of_dvd zero_lt_one hdiv
    omega
  let t₀ : ℝ := (n : ℝ) * (N : ℝ) / 2 + (n : ℝ) * |ε| / 2
  let x₀ : ℝ := (1 : ℝ) / (N : ℝ)
  refine ⟨t₀, x₀, ?_⟩
  let A : Matrix (Fin q) (Fin p) ℂ := zibulskiZeeviMatrix g p q t₀ x₀
  let r₀ : Fin p := ⟨0, hp⟩
  have hcol0 : ∀ s : Fin q, A s r₀ = 0 := fun s ↦ by
    simp only [A, zibulskiZeeviMatrix_apply, r₀, Nat.cast_zero, zero_div, add_zero]
    let m : ℤ := (-(p : ℤ) * (s : ℤ)) / (q : ℤ)
    let j : ℤ := (-(p : ℤ) * (s : ℤ)) % (q : ℤ)
    have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hj0 : 0 ≤ j := Int.emod_nonneg _ hq_pos.ne'
    have hjq : j < (q : ℤ) := Int.emod_lt_of_pos _ hq_pos
    have hj_le : j ≤ (q : ℤ) - 1 := by omega
    have hdecomp : -((p : ℤ) * (s : ℤ)) = (q : ℤ) * m + j := by
      dsimp only [m, j]
      rw [neg_mul, Int.mul_ediv_add_emod]
    have ht_eq : t₀ - ((p : ℝ) / q) * s = (t₀ + (j : ℝ) / q) + (m : ℝ) := by
      have hdecompR : -((p : ℝ) * (s : ℝ)) = (q : ℝ) * (m : ℝ) + (j : ℝ) := by
        exact_mod_cast hdecomp
      field_simp [hq_ne]
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hnε : (n : ℝ) * |ε| ≤ 1 / (q : ℝ) := by
      rw [le_div_iff₀ hq_posR]
      have h1 := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hn_pos.le hq_posR.le)
      have h2 : (n : ℝ) * (q : ℝ) * (1 / ((n : ℝ) * (q : ℝ))) = 1 := by
        field_simp [hn_pos.ne', hq_posR.ne']
      linarith
    have hjR0 : 0 ≤ (j : ℝ) / q := div_nonneg (by exact_mod_cast hj0) hq_posR.le
    have hjR1 : (j : ℝ) / q ≤ 1 - 1 / (q : ℝ) := by
      rw [div_le_iff₀ hq_posR, sub_mul, one_mul, div_mul_cancel₀ _ hq_posR.ne']
      exact_mod_cast hj_le
    have hx_mem : t₀ + (j : ℝ) / q ∈
        Set.Icc ((n : ℝ) * (N : ℝ) / 2 + (n : ℝ) * |ε| / 2)
          ((n : ℝ) * (N : ℝ) / 2 + 1 - (n : ℝ) * |ε| / 2) :=
      ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
    rw [ht_eq, show x₀ = ((1 : ℤ) : ℝ) / round b by simp [x₀, N]]
    exact zakTransform_centeredBSpline_add_int_eq_zero_of_mem_Icc hn hb hN_ndiv hx_mem m
  have hv_ne : (Pi.single r₀ (1 : ℂ) : Fin p → ℂ) ≠ 0 := by
    intro h0
    have := congrFun h0 r₀
    simp at this
  have hker : A.mulVecLin (Pi.single r₀ (1 : ℂ) : Fin p → ℂ) = 0 := by
    ext s
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr])
      (fun h ↦ absurd (Finset.mem_univ r₀) h)]
    simp [hcol0 s]
  have hinj_not : ¬ Function.Injective A.mulVecLin := fun hinj ↦
    hv_ne (hinj (hker.trans (map_zero A.mulVecLin).symm))
  have hrank_le : A.rank ≤ p := Matrix.rank_le_width A
  have hrank_ne : A.rank ≠ p := fun heq ↦ by
    have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
    rw [Matrix.finrank_range_mulVecLin] at hnull
    have hker0 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 0 := by omega
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at hker0
    exact hinj_not hker0
  exact lt_of_le_of_ne hrank_le hrank_ne

private lemma zakTransform_one_five_halves_eq_sum (a x : ℝ) (lo hi : ℤ)
    (hlo_lt : (lo : ℝ) - 1 < a - 5 / 4) (hlo_le : a - 5 / 4 ≤ (lo : ℝ))
    (hhi_le : (hi : ℝ) ≤ a + 5 / 4) (hhi_lt : a + 5 / 4 < (hi : ℝ) + 1) :
    zakTransform (fun s ↦ (centeredBSpline 1 (s / (5 / 2)) : ℂ)) a x =
      ∑ m ∈ Finset.Icc lo hi, Complex.exp (2 * Real.pi * Complex.I * m * x) := by
  have hterm : ∀ m : ℤ,
      (centeredBSpline 1 ((a - m) / (5 / 2)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * m * x) =
        if m ∈ Finset.Icc lo hi then Complex.exp (2 * Real.pi * Complex.I * m * x) else 0 :=
    fun m ↦ by
      have hmem : (-1 / 2 : ℝ) ≤ (a - m) / (5 / 2) ∧ (a - m) / (5 / 2) ≤ 1 / 2 ↔
          a - 5 / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ a + 5 / 4 := by
        constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
      by_cases hm : m ∈ Finset.Icc lo hi
      · rw [Finset.mem_Icc] at hm
        have hm_lo : (lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        have hm_hi : (m : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hm.2
        have h1 : (a - m) / (5 / 2) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
          hmem.mpr ⟨hlo_le.trans hm_lo, hm_hi.trans hhi_le⟩
        simp only [Finset.mem_Icc.mpr hm, ↓reduceIte]
        rw [centeredBSpline_one_apply, Set.indicator_of_mem h1, Complex.ofReal_one, one_mul]
      · simp only [hm, ↓reduceIte, centeredBSpline_one_apply]
        rw [Set.indicator_of_notMem, Complex.ofReal_zero, zero_mul]
        intro h1
        obtain ⟨hl, hr⟩ := hmem.mp h1
        have hm1 : lo - 1 < m := by exact_mod_cast (by linarith : (lo : ℝ) - 1 < (m : ℝ))
        have hm2 : m < hi + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (hi : ℝ) + 1)
        exact hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [zakTransform_def]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Icc lo hi) fun m hm ↦ by simp [hm]]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp [hm]

/-- Positive separating witness at order `n = 1`: `𝒢(Q_1, 1/5, 5/2)` is a Gabor frame for
`L²(ℝ, ℂ)`, showing that `2 ≤ n` in `not_isGaborFrame_centeredBSpline_of_abs_fract_le` is sharp
(since `a * b = 1 / 2` and `|signedFract (5 / 2)| = 1 / 2 ≤ 1 / (1 * 2)`). -/
theorem isGaborFrame_centeredBSpline_one_fifth_five_halves :
    IsGaborFrame (fun s ↦ (centeredBSpline 1 s : ℂ)) (1 / 5) (5 / 2) := by
  rw [isGaborFrame_comp_div_iff (by norm_num : (0 : ℝ) < 5 / 2)]
  let h : ℝ → ℂ := fun s ↦ (centeredBSpline 1 (s / (5 / 2)) : ℂ)
  have hh : MemWienerShiftSpace h := (memWienerShiftSpace_centeredBSpline 1).comp_div (by norm_num)
  refine isGaborFrame_iff.mpr ⟨hh.memLp_two, isGaborFrameLp_iff.mpr ⟨3 / 4, 13,
    InnerProductSpace.isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun f ↦ ?_⟩⟩⟩
  have hHS := hasSum_norm_inner_gaborSystemLp_rat_one_zibulskiZeevi hh (p := 1) (q := 2)
    one_pos (by omega) f
  rw [show ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (1 / 5 : ℝ) * (5 / 2) by norm_num] at hHS
  have hnorm_f : ‖f‖ ^ 2 =
      ∫ u : ℝ × ℝ, ‖(zakTransformLp f : ℝ × ℝ → ℂ) u‖ ^ 2 ∂unitSquareMeasure := by
    rw [← zakTransformLp.norm_map f]
    have hL2 := congrArg (RCLike.re (K := ℂ))
      (L2.inner_def (f := zakTransformLp f) (g := zakTransformLp f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at hL2
    simpa only [inner_self_eq_norm_sq] using hL2
  have hstrip_eq :
      volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / ((1 : ℕ) : ℝ))) =
        unitSquareMeasure := by
    rw [unitSquareMeasure_def, Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict]
    simp
  let w : ℝ × ℝ → ℝ := fun u ↦ ∑ s : Fin 2, ‖zibulskiZeeviMatrix h 1 2 u.1 u.2 s 0‖ ^ 2
  have hfib_eq :
      (1 / ((1 : ℕ) : ℝ)) *
        ∫ u : ℝ × ℝ in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / ((1 : ℕ) : ℝ)),
          ∑ s : Fin 2, ‖∑ r : Fin 1,
            star (zibulskiZeeviMatrix h 1 2 u.1 u.2 s r) *
              (zakTransformLp f : ℝ × ℝ → ℂ) (u.1, u.2 + (r : ℝ) / ((1 : ℕ) : ℝ))‖ ^ 2
          ∂volume =
      ∫ u : ℝ × ℝ, w u * ‖(zakTransformLp f : ℝ × ℝ → ℂ) u‖ ^ 2 ∂unitSquareMeasure := by
    rw [Nat.cast_one, div_one, one_mul]
    rw [show Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 : ℝ) =
        Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / ((1 : ℕ) : ℝ)) by simp, hstrip_eq]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_div, add_zero,
      norm_mul, norm_star, mul_pow, ← Finset.sum_mul, w]
  have hw_bounds : ∀ u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.univ, u.1 ≠ 1 / 4 → u.1 ≠ 3 / 4 →
      3 / 4 ≤ w u ∧ w u ≤ 13 := by
    intro u hu hu1 hu3
    let t := u.1
    let x := u.2
    have ht : t ∈ Set.Ico (0 : ℝ) 1 := hu.1
    have hcos : Complex.exp (-(2 * Real.pi * Complex.I * x)) + 1 +
        Complex.exp (2 * Real.pi * Complex.I * x) =
        1 + 2 * ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos,
        show ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I * x by
          push_cast; ring,
        show -((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I * x) by
          push_cast; ring]
      ring
    have hsum_m1_1 : ∑ m ∈ Finset.Icc (-1 : ℤ) 1, Complex.exp (2 * Real.pi * Complex.I * m * x) =
        1 + 2 * ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
      rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
      rw [show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-1) * (x : ℂ)) =
            Complex.exp (-(2 * Real.pi * Complex.I * x)) by congr 1; ring,
        show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 * (x : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * x) by congr 1; ring,
        ← hcos]; ring
    have hsum_m1_0 : ‖∑ m ∈ Finset.Icc (-1 : ℤ) 0,
        Complex.exp (2 * Real.pi * Complex.I * m * x)‖ =
        ‖1 + Complex.exp (2 * Real.pi * Complex.I * x)‖ := by
      rw [show Finset.Icc (-1 : ℤ) 0 = {-1, 0} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
      have hexp_neg : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-1) * (x : ℂ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * x)) := by congr 1; ring
      have hfac : Complex.exp (-(2 * Real.pi * Complex.I * x)) + 1 =
          Complex.exp (-(2 * Real.pi * Complex.I * x)) *
            (1 + Complex.exp (2 * Real.pi * Complex.I * x)) := by
        rw [mul_add, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, add_comm]
      rw [hexp_neg, hfac, norm_mul,
        show -(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
          ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsum_0_1 : ∑ m ∈ Finset.Icc (0 : ℤ) 1, Complex.exp (2 * Real.pi * Complex.I * m * x) =
        1 + Complex.exp (2 * Real.pi * Complex.I * x) := by
      rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [Int.cast_zero, Int.cast_one]
    have hsum_0_2 : ‖∑ m ∈ Finset.Icc (0 : ℤ) 2, Complex.exp (2 * Real.pi * Complex.I * m * x)‖ =
        ‖1 + 2 * ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ)‖ := by
      rw [show Finset.Icc (0 : ℤ) 2 = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, mul_zero, zero_mul, Complex.exp_zero]
      have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 * (x : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * x) := by congr 1; ring
      have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 2 * (x : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * x + 2 * Real.pi * Complex.I * x) := by
        congr 1; ring
      have hfac : 1 + (Complex.exp (2 * Real.pi * Complex.I * x) +
          Complex.exp (2 * Real.pi * Complex.I * x + 2 * Real.pi * Complex.I * x)) =
          Complex.exp (2 * Real.pi * Complex.I * x) *
            (Complex.exp (-(2 * Real.pi * Complex.I * x)) + 1 +
              Complex.exp (2 * Real.pi * Complex.I * x)) := by
        rw [mul_add, mul_add, mul_one, ← Complex.exp_add, ← Complex.exp_add,
          add_neg_cancel, Complex.exp_zero]
        ring
      rw [h1, h2, hfac, norm_mul,
        show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
          ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        show Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-(2 * Real.pi * Complex.I * x)) by
          congr 1; push_cast; ring,
        show Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
            Complex.exp (2 * Real.pi * Complex.I * x) by
          congr 1; push_cast; ring,
        hcos]
    have hcases :
        (‖zakTransform h t x‖ = ‖1 + 2 * ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ)‖ ∧
          ‖zakTransform h (t - 1 / 2) x‖ = ‖1 + Complex.exp (2 * Real.pi * Complex.I * x)‖) ∨
        (‖zakTransform h t x‖ = ‖1 + Complex.exp (2 * Real.pi * Complex.I * x)‖ ∧
          ‖zakTransform h (t - 1 / 2) x‖ =
            ‖1 + 2 * ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ)‖) := by
      rcases lt_trichotomy t (1 / 4) with hlt1 | ht14 | hgt1
      · left
        have h1 := zakTransform_one_five_halves_eq_sum t x (-1) 1 (by push_cast; linarith [ht.1])
          (by push_cast; linarith) (by push_cast; linarith [ht.1]) (by push_cast; linarith)
        have h2 := zakTransform_one_five_halves_eq_sum (t - 1 / 2) x (-1) 0
          (by push_cast; linarith [ht.1]) (by push_cast; linarith)
          (by push_cast; linarith [ht.1]) (by push_cast; linarith)
        exact ⟨by rw [h1, hsum_m1_1], by rw [h2, hsum_m1_0]⟩
      · exact absurd ht14 hu1
      · rcases lt_trichotomy t (3 / 4) with hlt3 | ht34 | hgt3
        · right
          have h1 := zakTransform_one_five_halves_eq_sum t x 0 1 (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          have h2 := zakTransform_one_five_halves_eq_sum (t - 1 / 2) x (-1) 1
            (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith)
          exact ⟨by rw [h1, hsum_0_1], by rw [h2, hsum_m1_1]⟩
        · exact absurd ht34 hu3
        · left
          have h1 := zakTransform_one_five_halves_eq_sum t x 0 2 (by push_cast; linarith)
            (by push_cast; linarith [ht.2]) (by push_cast; linarith)
            (by push_cast; linarith [ht.2])
          have h2 := zakTransform_one_five_halves_eq_sum (t - 1 / 2) x 0 1
            (by push_cast; linarith) (by push_cast; linarith [ht.2])
            (by push_cast; linarith) (by push_cast; linarith [ht.2])
          exact ⟨by rw [h1, hsum_0_2], by rw [h2, hsum_0_1]⟩
    have hw_eq : w u = ‖zakTransform h t x‖ ^ 2 + ‖zakTransform h (t - 1 / 2) x‖ ^ 2 := by
      simp [w, t, x, Fin.sum_univ_two, zibulskiZeeviMatrix_apply]
    have hnorm1 : ‖1 + 2 * ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ)‖ ^ 2 =
        (1 + 2 * Real.cos (2 * Real.pi * x)) ^ 2 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm2 : ‖1 + Complex.exp (2 * Real.pi * Complex.I * x)‖ ^ 2 =
        2 + 2 * Real.cos (2 * Real.pi * x) := by
      rw [← Complex.normSq_eq_norm_sq,
        show 1 + Complex.exp (2 * Real.pi * Complex.I * x) =
          ((1 + Real.cos (2 * Real.pi * x) : ℝ) : ℂ) +
            ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
              ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          push_cast; ring,
        Complex.normSq_add_mul_I]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]
    have hquad : 3 / 4 ≤ (1 + 2 * Real.cos (2 * Real.pi * x)) ^ 2 +
        (2 + 2 * Real.cos (2 * Real.pi * x)) ∧
        (1 + 2 * Real.cos (2 * Real.pi * x)) ^ 2 +
          (2 + 2 * Real.cos (2 * Real.pi * x)) ≤ 13 := by
      have hcos_le : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _
      have hcos_ge : -1 ≤ Real.cos (2 * Real.pi * x) := Real.neg_one_le_cos _
      constructor <;> nlinarith [sq_nonneg (2 * Real.cos (2 * Real.pi * x) + 3 / 2)]
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [hw_eq, ha, hb, hnorm1, hnorm2]
    · exact hquad
    · exact ⟨by linarith [hquad.1], by linarith [hquad.2]⟩
  have hIco_u : ∀ᵐ u ∂unitSquareMeasure, u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.univ := by
    rw [unitSquareMeasure_def]
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)).mono
      fun u hu ↦ ⟨hu, trivial⟩
  have hae_u : ∀ᵐ u ∂unitSquareMeasure, 3 / 4 ≤ w u ∧ w u ≤ 13 := by
    have hnot : ∀ᵐ u ∂unitSquareMeasure, u.1 ∉ ({1 / 4, 3 / 4} : Set ℝ) := by
      rw [unitSquareMeasure_def]
      exact Measure.quasiMeasurePreserving_fst.ae
        (((Set.toFinite ({1 / 4, 3 / 4} : Set ℝ)).countable.ae_notMem volume).filter_mono
          (Measure.restrict_le_self.absolutelyContinuous.ae_le))
    filter_upwards [hIco_u, hnot] with u hu hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact hw_bounds u hu hne.1 hne.2
  have hw_meas : AEStronglyMeasurable w unitSquareMeasure := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun s _ ↦ ?_
    have hz_meas : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ zibulskiZeeviMatrix h 1 2 u.1 u.2 s 0)
        unitSquareMeasure := by
      let S : Finset ℤ := Finset.Icc (-3 : ℤ) 3
      let gsum : ℝ × ℝ → ℂ := fun u ↦ ∑ m ∈ S,
        h (u.1 - ((1 : ℕ) : ℝ) / 2 * (s : ℝ) - m) * Complex.exp (2 * Real.pi * Complex.I * m * u.2)
      have hgsum_meas : Measurable gsum := by
        refine Finset.measurable_sum S fun m _ ↦ Measurable.mul ?_ (by fun_prop)
        have hh_meas : Measurable h := by
          have heq : h = (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) ∘
              (fun s : ℝ ↦ s / (5 / 2)) := by
            ext y
            rw [Function.comp_apply]
            dsimp only [h]
            rw [centeredBSpline_one_apply]
            simp only [Set.indicator_apply, Set.mem_Icc]
            split_ifs <;> simp
          rw [heq]
          exact (measurable_const.indicator measurableSet_Icc).comp (measurable_id.div_const _)
        exact hh_meas.comp ((measurable_fst.sub measurable_const).sub measurable_const)
      refine hgsum_meas.aestronglyMeasurable.congr (hIco_u.mono fun u hu ↦ ?_)
      simp only [zibulskiZeeviMatrix_apply, Fin.val_zero, Nat.cast_zero, zero_div, add_zero,
        zakTransform_def, Nat.cast_one, Nat.cast_ofNat, gsum]
      refine (tsum_eq_sum fun m hm ↦ ?_).symm
      have hs_le : (s : ℝ) ≤ 1 := by
        have := s.isLt
        exact_mod_cast (by omega : s.val ≤ 1)
      have hs_ge : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      have hvan : h (u.1 - 1 / 2 * (s : ℝ) - m) = 0 := by
        simp only [h, centeredBSpline_one_apply]
        rw [Set.indicator_of_notMem, Complex.ofReal_zero]
        intro ⟨hlo, hhi⟩
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
        have hu1 := hu.1
        rw [Set.mem_Ico] at hu1
        rcases hm with hlt | hgt
        · have : (m : ℝ) ≤ -4 := by exact_mod_cast (by omega : m ≤ -4)
          linarith
        · have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
          linarith
      rw [hvan, zero_mul]
    exact hz_meas.norm.pow 2
  let F2 : ℝ × ℝ → ℝ := fun u ↦ ‖(zakTransformLp f : ℝ × ℝ → ℂ) u‖ ^ 2
  have hF2_int : Integrable F2 unitSquareMeasure := (Lp.memLp (zakTransformLp f)).norm.integrable_sq
  have hwF2_int : Integrable (fun u : ℝ × ℝ ↦ w u * F2 u) unitSquareMeasure :=
    (hF2_int.const_mul 13).mono' (hw_meas.mul hF2_int.aestronglyMeasurable)
      (hae_u.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hu.1]) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right hu.2 (sq_nonneg _))
  refine ⟨hHS.summable, ?_, ?_⟩
  · rw [hHS.tsum_eq, hfib_eq, hnorm_f, ← integral_const_mul]
    exact integral_mono_ae (hF2_int.const_mul (3 / 4)) hwF2_int (hae_u.mono fun u hu ↦
      mul_le_mul_of_nonneg_right hu.1 (sq_nonneg _))
  · rw [hHS.tsum_eq, hfib_eq, hnorm_f, ← integral_const_mul]
    exact integral_mono_ae hwF2_int (hF2_int.const_mul 13) (hae_u.mono fun u hu ↦
      mul_le_mul_of_nonneg_right hu.2 (sq_nonneg _))

/-- Negative witness at order `n = 2` with `signedFract 2 = 0`:
`𝒢(Q_2, 1/4, 2)` is not a Gabor frame for `L²(ℝ, ℂ)`. -/
theorem not_isGaborFrame_centeredBSpline_two_one_fourth_two :
    ¬ IsGaborFrame (fun s ↦ (centeredBSpline 2 s : ℂ)) (1 / 4) 2 := by
  refine not_isGaborFrame_centeredBSpline_of_abs_fract_le (n := 2) (by omega)
    (b := 2) (by norm_num) (p := 1) (q := 2) one_pos (by omega) (by norm_num) ?_
  rw [signedFract_apply, round_ofNat]; norm_num

/-- Negative witness at order `n = 2` with nonzero signed fractional part `F(9/4) = 1/4`:
`𝒢(Q_2, 2/9, 9/4)` is not a Gabor frame for `L²(ℝ, ℂ)` (`a * b = 1/2`, `|F(9/4)| = 1/(2 * 2)`). -/
theorem not_isGaborFrame_centeredBSpline_two_two_ninths_nine_fourths :
    ¬ IsGaborFrame (fun s ↦ (centeredBSpline 2 s : ℂ)) (2 / 9) (9 / 4) := by
  refine not_isGaborFrame_centeredBSpline_of_abs_fract_le (n := 2) (by omega)
    (b := 9 / 4) (by norm_num) (p := 1) (q := 2) one_pos (by omega) (by norm_num) ?_
  have hfl : round (9 / 4 : ℝ) = 2 := by
    rw [round_eq]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [signedFract_apply, hfl]; norm_num

end Gabor
