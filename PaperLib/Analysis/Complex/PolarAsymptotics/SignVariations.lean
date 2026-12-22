module

public import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
public import Mathlib.Data.List.SignVariations

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Data.List.SignVariations.Basic

/-!
# Power-Series Polar Asymptotics: Pólya–Szegő Sign Variations and Nonvanishing Density

Pólya–Szegő sign-variation density and nonvanishing density theorems for real Taylor sequences
governed by conjugate simple poles, built on the polar-asymptotics theory in
`PaperLib.Analysis.Complex.PolarAsymptotics.Basic`, together with positive and sharpness
witnesses.

## Main declarations

* **Pólya–Szegő & conjugate simple poles**: `List.tendsto_signVariations_range_add_one_div`,
  `Real.eventually_pos_and_limsup_div_card_filter_ne_zero_le_two`,
  `Complex.signVariations_and_limsup_of_conjugate_poles`.
* **Positive & sharpness witnesses**: `Complex.polarAsymptotics_witness_one_sub_inv`,
  `Complex.polarAsymptotics_witness_one_sub_inv_sq`,
  `Complex.polarAsymptotics_witness_conjugate_poles`,
  `Complex.polarAsymptotics_sharpness_pole_cancel`,
  `List.polarAsymptotics_sharpness_one_add_sq_inv`,
  `List.polarAsymptotics_sharpness_coeff_zero`.

## References

* Bernhard Heim, Markus Neuhauser, *Asymptotic expansion of Fourier coefficients of reciprocals
  of Eisenstein series*, arXiv:2101.07309 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Polynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal PowerSeries

/-! ### 4. Pólya–Szegő Sign-Variation and Nonvanishing Density Theorems -/

private def paritySign (k : ℤ) : SignType := if Even k then 1 else -1

private lemma paritySign_succ (k : ℤ) : paritySign (k + 1) = -paritySign k := by
  simp only [paritySign]; by_cases hk : Even k
  · simp [hk, Int.not_even_iff_odd.mpr hk.add_one]
  · simp [hk, (Int.not_even_iff_odd.mp hk).add_one]

private lemma paritySign_ne_zero (k : ℤ) : paritySign k ≠ 0 := by
  simp only [paritySign]; split_ifs <;> decide

private lemma two_mul_re_mul_exp_eq_sin (C : ℂ) (α : ℝ) (n : ℕ) :
    2 * (C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re = 2 * ‖C‖ *
      Real.sin (Real.pi * ((n : ℝ) * (α / Real.pi) + (1 / 2 - Complex.arg C / Real.pi))) := by
  have hexp : C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) = (‖C‖ : ℂ) *
      Complex.exp (((Complex.arg C - (n : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I C, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, show Real.pi * ((n : ℝ) * (α / Real.pi) +
      (1 / 2 - Complex.arg C / Real.pi)) = ((n : ℝ) * α - Complex.arg C) + Real.pi / 2 by
      field_simp [Real.pi_ne_zero]; ring,
    Real.sin_add_pi_div_two, ← Real.cos_neg ((n : ℝ) * α - Complex.arg C), neg_sub]; ring

private lemma sin_pi_mul_eq_parity {u η : ℝ} (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hsafe : ∀ k : ℤ, η ≤ |u - k|) : let k := ⌊u⌋
    (Even k → Real.sin (Real.pi * η) ≤ Real.sin (Real.pi * u)) ∧
      (Odd k → Real.sin (Real.pi * u) ≤ -Real.sin (Real.pi * η)) := by
  intro k
  have h1 : η ≤ u - k := by
    have hs := hsafe k; rwa [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le u))] at hs
  have h2 : η ≤ (k + 1) - u := by
    have hs := hsafe (k + 1); rwa [show u - ((k + 1 : ℤ) : ℝ) = -(((k : ℝ) + 1) - u) by
      push_cast; ring, abs_neg, abs_of_pos (sub_pos.mpr (Int.lt_floor_add_one u))] at hs
  have hsin_m : Real.sin (Real.pi * η) ≤ Real.sin (Real.pi * (u - k)) := by
    rcases le_or_gt (Real.pi * (u - k)) (Real.pi / 2) with ht | ht
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos, hη0]) ht (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
    · rw [← Real.sin_pi_sub (Real.pi * (u - k))]; exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos, hη0]) (by linarith) (by nlinarith [Real.pi_pos, h2])
  have hsh : Real.sin (Real.pi * u) = (-1 : ℝ) ^ k * Real.sin (Real.pi * (u - k)) := by
    rw [show Real.pi * u = Real.pi * (u - k) + (k : ℝ) * Real.pi by ring, Real.sin_add,
      Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero, mul_comm]
  exact ⟨fun hev ↦ by rw [hsh, hev.neg_one_zpow, one_mul]; exact hsin_m,
    fun hodd ↦ by rw [hsh, hodd.neg_one_zpow, neg_one_mul]; linarith⟩

private lemma safe_or_succ {δ β η : ℝ} (h2η_lt1 : 2 * η < δ) (h2η_lt2 : 2 * η < 1 - δ) (m : ℕ) :
    (∀ k : ℤ, η ≤ |((m : ℝ) * δ + β) - k|) ∨
      (∀ k : ℤ, η ≤ |(((m + 1 : ℕ) : ℝ) * δ + β) - k|) := by
  by_contra h; push Not at h; rcases h with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have hbd : |((k₂ - k₁ : ℤ) : ℝ) - δ| < 2 * η := by
    rw [show ((k₂ - k₁ : ℤ) : ℝ) - δ = (((m : ℝ) * δ + β) - k₁) -
      ((((m + 1 : ℕ) : ℝ) * δ + β) - k₂) by push_cast; ring]
    exact (abs_sub _ _).trans_lt ((add_lt_add hk₁ hk₂).trans_eq (by ring))
  rcases le_or_gt (k₂ - k₁) 0 with hle | hgt
  · have : ((k₂ - k₁ : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
    rw [abs_of_neg (by linarith [h2η_lt1, abs_nonneg (((m : ℝ) * δ + β) - k₁)])] at hbd; linarith
  · have : (1 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith [h2η_lt2, abs_nonneg (((m : ℝ) * δ + β) - k₁)])] at hbd; linarith

private lemma unsafe_neighbors {δ β η : ℝ} (hη0 : 0 < η) (h2η_lt1 : 2 * η < δ)
    (h2η_lt2 : 2 * η < 1 - δ) {m : ℕ}
    (hunsafe : ¬ ∀ k : ℤ, η ≤ |(((m + 1 : ℕ) : ℝ) * δ + β) - k|) :
    (∀ k : ℤ, η ≤ |((m : ℝ) * δ + β) - k|) ∧
      (∀ k : ℤ, η ≤ |(((m + 2 : ℕ) : ℝ) * δ + β) - k|) ∧
      ⌊((m + 2 : ℕ) : ℝ) * δ + β⌋ = ⌊((m : ℝ) * δ + β)⌋ + 1 := by
  push Not at hunsafe; obtain ⟨k, hk⟩ := hunsafe; obtain ⟨hk_lo, hk_hi⟩ := abs_sub_lt_iff.mp hk
  have hd1 : (m : ℝ) * δ + β = ((m + 1 : ℕ) : ℝ) * δ + β - δ := by push_cast; ring
  have hd2 : ((m + 2 : ℕ) : ℝ) * δ + β = ((m + 1 : ℕ) : ℝ) * δ + β + δ := by push_cast; ring
  have hfl1 : ⌊(m : ℝ) * δ + β⌋ = k - 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hfl2 : ⌊((m + 2 : ℕ) : ℝ) * δ + β⌋ = k :=
    Int.floor_eq_iff.mpr ⟨by linarith, by push_cast; linarith⟩
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, by rw [hfl1, hfl2]; omega⟩
  · rcases le_or_gt j (k - 1) with hj | hj
    · have : (j : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := Int.cast_le.mpr hj
      push_cast at this; rw [abs_of_pos (by linarith)]; linarith
    · have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : k ≤ j)
      rw [abs_of_neg (by linarith)]; linarith
  · rcases le_or_gt j k with hj | hj
    · have : (j : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hj; rw [abs_of_pos (by linarith)]; linarith
    · have : ((k + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j)
      push_cast at this; rw [abs_of_neg (by linarith)]; linarith

private lemma floor_succ_cases {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    ⌊((m + 1 : ℕ) : ℝ) * δ + β⌋ = ⌊(m : ℝ) * δ + β⌋ ∨
      ⌊((m + 1 : ℕ) : ℝ) * δ + β⌋ = ⌊(m : ℝ) * δ + β⌋ + 1 := by
  have hd : ((m + 1 : ℕ) : ℝ) * δ + β = ((m : ℝ) * δ + β) + δ := by push_cast; ring
  have h1 : ⌊(m : ℝ) * δ + β⌋ ≤ ⌊((m + 1 : ℕ) : ℝ) * δ + β⌋ :=
    Int.le_floor.mpr (by rw [hd]; linarith [Int.floor_le ((m : ℝ) * δ + β)])
  have h2 : ⌊((m + 1 : ℕ) : ℝ) * δ + β⌋ < ⌊(m : ℝ) * δ + β⌋ + 2 :=
    Int.floor_lt.mpr (by rw [hd]; push_cast; linarith [Int.lt_floor_add_one ((m : ℝ) * δ + β)])
  omega

private lemma signVariations_append_middle_opp {L : List ℝ} {y z : ℝ} {s : SignType}
    (hs_ne : s ≠ 0) (hL : List.lastSign L = s) (hz : SignType.sign z = -s) :
    List.signVariations (L ++ [y, z]) = List.signVariations L + 1 ∧
      List.lastSign (L ++ [y, z]) = SignType.sign z := by
  have hsz_ne : SignType.sign z ≠ 0 := by rw [hz]; cases s <;> simp_all
  rw [show L ++ [y, z] = (L ++ [y]) ++ [z] by simp, List.signVariations_append,
    List.signVariations_append, List.lastSign_append, List.lastSign_append,
    List.lastSign_singleton, List.lastSign_singleton, List.firstSign_singleton,
    List.firstSign_singleton, List.signVariations_singleton, List.signVariations_singleton,
    hL, add_zero, add_zero]
  refine ⟨?_, by simp [hsz_ne]⟩
  have hb : (if s * SignType.sign y = -1 then 1 else 0) +
      (if (if SignType.sign y = 0 then s else SignType.sign y) * SignType.sign z = -1
        then 1 else 0) = 1 := by
    rw [hz]; cases hs_c : s with
    | zero => exact absurd hs_c hs_ne | pos => cases SignType.sign y <;> decide
    | neg => cases SignType.sign y <;> decide
  omega

private lemma signVariations_safe_interval {x : ℕ → ℝ} {u : ℕ → ℝ} {δ β η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (h2η_lt1 : 2 * η < δ) (h2η_lt2 : 2 * η < 1 - δ)
    (hu : ∀ m : ℕ, u m = (m : ℝ) * δ + β) {m₀ : ℕ} (hsafe₀ : ∀ k : ℤ, η ≤ |u m₀ - k|)
    (hx_sign : ∀ k : ℕ, (∀ j : ℤ, η ≤ |u (m₀ + k) - j|) →
      x (m₀ + k) ≠ 0 ∧ SignType.sign (x (m₀ + k)) = paritySign ⌊u (m₀ + k)⌋) :
    ∀ k : ℕ, (∀ j : ℤ, η ≤ |u (m₀ + k) - j|) →
      List.signVariations ((List.range (k + 1)).map fun j ↦ x (m₀ + j)) =
        (⌊u (m₀ + k)⌋ - ⌊u m₀⌋).toNat ∧
      List.lastSign ((List.range (k + 1)).map fun j ↦ x (m₀ + j)) = SignType.sign (x (m₀ + k)) := by
  intro k; induction k using Nat.strong_induction_on with | _ k ih =>
    intro hsafe_k; rcases k with _ | k; · simp
    · by_cases hsafe_prev : ∀ j : ℤ, η ≤ |u (m₀ + k) - j|
      · obtain ⟨ih_sv, ih_last⟩ := ih k (Nat.lt_succ_self k) hsafe_prev
        have hfl_m : ⌊u m₀⌋ ≤ ⌊u (m₀ + k)⌋ := Int.floor_mono (by
          rw [hu m₀, hu (m₀ + k)]; push_cast
          nlinarith [hδ0.le, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
        have hsucc := floor_succ_cases (β := β) hδ0 hδ1 (m₀ + k); simp only [← hu] at hsucc
        have hx1 := hx_sign k hsafe_prev; have hx2 := hx_sign (k + 1) hsafe_k
        have hx2_s : SignType.sign (x (m₀ + (k + 1))) ≠ 0 := by
          rw [hx2.2]; exact paritySign_ne_zero _
        rw [show (List.range (k + 1 + 1)).map (fun j ↦ x (m₀ + j)) =
            (List.range (k + 1)).map (fun j ↦ x (m₀ + j)) ++ [x (m₀ + (k + 1))] by
            rw [List.range_succ, List.map_append, List.map_singleton],
          List.signVariations_append, List.lastSign_append, ih_sv, ih_last,
          List.firstSign_singleton, List.lastSign_singleton, List.signVariations_singleton,
          add_zero]
        refine ⟨?_, by simp [hx2_s]⟩
        rcases hsucc with heq | heq1
        · have hne : SignType.sign (x (m₀ + k)) * SignType.sign (x (m₀ + (k + 1))) ≠ -1 := by
            rw [hx1.2, hx2.2, show m₀ + (k + 1) = (m₀ + k) + 1 by omega, heq]
            cases paritySign ⌊u (m₀ + k)⌋ <;> decide
          simp only [hne, ↓reduceIte, add_zero]
          rw [show m₀ + (k + 1) = (m₀ + k) + 1 by omega, heq]
        · have heq' : SignType.sign (x (m₀ + k)) * SignType.sign (x (m₀ + (k + 1))) = -1 := by
            rw [hx1.2, hx2.2, show m₀ + (k + 1) = (m₀ + k) + 1 by omega, heq1, paritySign_succ]
            cases hps : paritySign ⌊u (m₀ + k)⌋ with
            | zero => exact absurd hps (paritySign_ne_zero _) | pos => decide | neg => decide
          simp only [heq', ↓reduceIte]; rw [show m₀ + (k + 1) = (m₀ + k) + 1 by omega, heq1]; omega
      · rcases k with _ | j; · exact absurd hsafe₀ (by simpa using hsafe_prev)
        · have hunsafe_mid : ¬ ∀ i : ℤ, η ≤ |(((m₀ + j + 1 : ℕ) : ℝ) * δ + β) - i| := by
            simpa only [← hu, show m₀ + j + 1 = m₀ + (j + 1) by omega] using hsafe_prev
          obtain ⟨hsafe_j, _, hfl_jump⟩ := unsafe_neighbors hη0 h2η_lt1 h2η_lt2 hunsafe_mid
          simp only [← hu] at hsafe_j hfl_jump; obtain ⟨ih_sv, ih_last⟩ := ih j (by omega) hsafe_j
          have hx_j := hx_sign j hsafe_j; have hx_j2 := hx_sign (j + 2) hsafe_k
          have hxj_s : SignType.sign (x (m₀ + j)) ≠ 0 := by rw [hx_j.2]; exact paritySign_ne_zero _
          have hfl_m : ⌊u m₀⌋ ≤ ⌊u (m₀ + j)⌋ := Int.floor_mono (by
            rw [hu m₀, hu (m₀ + j)]; push_cast
            nlinarith [hδ0.le, show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j])
          have hsplit : (List.range (j + 1 + 1 + 1)).map (fun i ↦ x (m₀ + i)) =
              (List.range (j + 1)).map (fun i ↦ x (m₀ + i)) ++
                [x (m₀ + (j + 1)), x (m₀ + (j + 2))] := by
            rw [List.range_succ, List.range_succ, List.map_append, List.map_append,
              List.map_singleton, List.map_singleton, List.append_assoc, List.singleton_append]
          have hlast_mid := signVariations_append_middle_opp
            (L := (List.range (j + 1)).map (fun i ↦ x (m₀ + i))) (y := x (m₀ + (j + 1)))
            (z := x (m₀ + (j + 2))) (s := SignType.sign (x (m₀ + j))) hxj_s ih_last (by
              rw [hx_j.2, hx_j2.2, show m₀ + (j + 2) = m₀ + j + 2 by omega, hfl_jump,
                paritySign_succ])
          rw [hsplit, hlast_mid.1, hlast_mid.2, ih_sv]
          exact ⟨by rw [show m₀ + (j + 1 + 1) = m₀ + j + 2 by omega, hfl_jump]; omega, rfl⟩

private lemma signVariations_map_neg_mul_pos {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (l : List ℕ) :
    List.signVariations (l.map fun m ↦ -a m * r ^ m) = List.signVariations (l.map a) := by
  have hsign : ∀ m : ℕ, SignType.sign (-a m * r ^ m) = -SignType.sign (a m) := fun m ↦ by
    have hrm := pow_pos hr m; rcases lt_trichotomy (a m) 0 with ham | ham | ham
    · rw [sign_pos (mul_pos (neg_pos.mpr ham) hrm), sign_neg ham]; decide
    · simp [ham]
    · rw [sign_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ham) hrm), sign_pos ham]
  rw [← List.signVariations_map_sign (l.map a),
    ← List.signVariations_map_sign (l.map fun m ↦ -a m * r ^ m),
    show (l.map fun m ↦ -a m * r ^ m).map SignType.sign =
      ((l.map a).map SignType.sign).map (fun s : SignType ↦ -s) by
      rw [List.map_map, List.map_map, List.map_map]; exact List.map_congr_left fun m _ ↦ hsign m]
  exact List.signVariations_map_of_sign_eq_neg (f := fun s : SignType ↦ -s)
    (fun s ↦ by cases s <;> decide) ((l.map a).map SignType.sign)

private lemma exists_safe_threshold {a : ℕ → ℝ} {r α : ℝ} {C : ℂ} (hα0 : 0 < α)
    (hαπ : α < Real.pi) (hC : C ≠ 0)
    (htend : Tendsto (fun n : ℕ ↦ (a n : ℂ) * (r : ℂ) ^ n +
      (2 * (C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℂ)) atTop (𝓝 0)) :
    let δ := α / Real.pi; let β := 1 / 2 - Complex.arg C / Real.pi
    let η := min δ (1 - δ) / 4; let u : ℕ → ℝ := fun m ↦ (m : ℝ) * δ + β
    let x : ℕ → ℝ := fun m ↦ -a m * r ^ m
    0 < δ ∧ δ < 1 ∧ 0 < η ∧ 2 * η < δ ∧ 2 * η < 1 - δ ∧ ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m →
      (∀ k : ℤ, η ≤ |u m - k|) → x m ≠ 0 ∧ SignType.sign (x m) = paritySign ⌊u m⌋ := by
  intro δ β η u x
  have hδ0 : 0 < δ := div_pos hα0 Real.pi_pos; have hδ1 : δ < 1 := (div_lt_one Real.pi_pos).mpr hαπ
  have hη0 : 0 < η := by positivity
  have h2η1 : 2 * η < δ := by dsimp [η]; linarith [min_le_left δ (1 - δ)]
  have h2η2 : 2 * η < 1 - δ := by dsimp [η]; linarith [min_le_right δ (1 - δ)]
  have hη_half : η ≤ 1 / 2 := by dsimp [η]; linarith [min_le_left δ (1 - δ)]
  have hreal : Tendsto (fun n : ℕ ↦ x n - 2 * ‖C‖ * Real.sin (Real.pi * u n)) atTop (𝓝 0) := by
    have hre : Tendsto (fun n : ℕ ↦ -((a n : ℂ) * (r : ℂ) ^ n +
        (2 * (C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℂ)).re) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, neg_zero, Complex.zero_re] using
        ((Complex.continuous_re.tendsto 0).comp htend).neg
    refine hre.congr fun n ↦ ?_
    rw [Complex.add_re, show ((a n : ℂ) * (r : ℂ) ^ n).re = a n * r ^ n by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re],
      show (2 * ((C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℂ)).re =
        2 * (C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re by
          rw [show (2 * ((C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℂ)) =
            (((2 * (C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℝ) : ℂ)) by
              push_cast; rfl, Complex.ofReal_re],
      two_mul_re_mul_exp_eq_sin C α n]; dsimp only [x, u, δ, β]; ring
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hreal) (2 * ‖C‖ * Real.sin (Real.pi * η))
    (mul_pos (mul_pos two_pos (norm_pos_iff.mpr hC)) (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hη0) (by nlinarith [Real.pi_pos, hη_half])))
  refine ⟨hδ0, hδ1, hη0, h2η1, h2η2, N₀, fun m hm hsafe ↦ ?_⟩
  have hdist := hN₀ m hm; rw [Real.dist_eq, sub_zero] at hdist
  have hpar := sin_pi_mul_eq_parity hη0 hη_half hsafe; have hA : 0 < 2 * ‖C‖ := mul_pos two_pos
    (norm_pos_iff.mpr hC)
  rcases Int.even_or_odd ⌊u m⌋ with hev | hodd
  · have hx_pos : 0 < x m := by
      linarith [mul_le_mul_of_nonneg_left (hpar.1 hev) hA.le, (abs_lt.mp hdist).1]
    simp [paritySign, hev, hx_pos.ne', sign_pos hx_pos]
  · have hx_neg : x m < 0 := by
      linarith [mul_le_mul_of_nonneg_left (hpar.2 hodd) hA.le, (abs_lt.mp hdist).2]
    simp [paritySign, Int.not_even_iff_odd.mpr hodd, hx_neg.ne, sign_neg hx_neg]

private lemma tendsto_of_conjugate_oscillation {a : ℕ → ℝ} {r α : ℝ} {C₀ : ℂ} (hr : 0 < r)
    (htend : Tendsto (fun n : ℕ ↦
      (a n : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ n + C₀ +
        star C₀ * (((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) /
          star ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (a n : ℂ) * (r : ℂ) ^ n +
      (2 * (C₀ * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℂ)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n : ℕ ↦ Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) *
      ((a n : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ n + C₀ +
        star C₀ * (((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) /
          star ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) ^ n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ ‖(a n : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ n +
        C₀ + star C₀ * (((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) /
          star ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) ^ n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using htend.norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (ht.congr fun n ↦ ?_)
    rw [show -Complex.I * (n : ℂ) * (α : ℂ) = (((-(n : ℝ) * α : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine hnorm.congr fun n ↦ ?_
  have hq_div : ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) /
      star ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) =
      Complex.exp (2 * Complex.I * (α : ℂ)) := by
    have hsq : star ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) =
        (r : ℂ) * Complex.exp (-(Complex.I * (α : ℂ))) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, mul_comm (r : ℂ)]
      simp [Complex.conj_I]
    rw [hsq, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.exp_sub]; congr 1
    ring
  rw [hq_div, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    show (n : ℂ) * (Complex.I * (α : ℂ)) = Complex.I * (n : ℂ) * (α : ℂ) by ring,
    show (n : ℂ) * (2 * Complex.I * (α : ℂ)) = 2 * Complex.I * (n : ℂ) * (α : ℂ) by ring,
    mul_add, mul_add,
    show Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) * ((a n : ℂ) * ((r : ℂ) ^ n *
      Complex.exp (Complex.I * (n : ℂ) * (α : ℂ)))) = (a n : ℂ) * (r : ℂ) ^ n by
      rw [show Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) * ((a n : ℂ) * ((r : ℂ) ^ n *
        Complex.exp (Complex.I * (n : ℂ) * (α : ℂ)))) = (a n : ℂ) * (r : ℂ) ^ n *
        (Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (α : ℂ))) by ring, ← Complex.exp_add,
        show -Complex.I * (n : ℂ) * (α : ℂ) + Complex.I * (n : ℂ) * (α : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one],
    show Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) *
      (star C₀ * Complex.exp (2 * Complex.I * (n : ℂ) * (α : ℂ))) =
      star (C₀ * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))) by
      rw [mul_left_comm, ← Complex.exp_add, star_mul, mul_comm (star (Complex.exp _)),
        Complex.star_def, ← Complex.exp_conj]; congr 2; simp [Complex.conj_I]; ring]
  linear_combination (by rw [Complex.star_def, Complex.add_conj]; push_cast; ring :
    C₀ * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ)) +
      star (C₀ * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))) =
      (2 * (C₀ * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℂ))

namespace List

/-- **Pólya–Szegő sign-variation theorem**: sign-variation density converges to `α / Real.pi`. -/
theorem tendsto_signVariations_range_add_one_div {a : ℕ → ℝ} {r α : ℝ} {C : ℂ}
    (hr : 0 < r) (hα0 : 0 < α) (hαπ : α < Real.pi) (hC : C ≠ 0)
    (htend : Tendsto (fun n : ℕ ↦ (a n : ℂ) * (r : ℂ) ^ n +
      (2 * (C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (List.signVariations ((List.range (n + 1)).map a) : ℝ) / (n : ℝ))
      atTop (𝓝 (α / Real.pi)) := by
  let δ := α / Real.pi; let β := 1 / 2 - Complex.arg C / Real.pi
  let η := min δ (1 - δ) / 4; let u : ℕ → ℝ := fun m ↦ (m : ℝ) * δ + β
  let x : ℕ → ℝ := fun m ↦ -a m * r ^ m
  obtain ⟨hδ0, hδ1, hη0, h2η1, h2η2, N₀, hx_sign⟩ :=
    exists_safe_threshold hα0 hαπ hC htend
  obtain ⟨m₀, hm₀_ge, hsafe₀⟩ : ∃ m₀ : ℕ, N₀ ≤ m₀ ∧ ∀ k : ℤ, η ≤ |u m₀ - k| := by
    rcases safe_or_succ (β := β) h2η1 h2η2 N₀ with h | h
    · exact ⟨N₀, le_rfl, h⟩
    · exact ⟨N₀ + 1, Nat.le_succ N₀, h⟩
  have h_mid : ∀ m : ℕ, m₀ ≤ m → (∀ k : ℤ, η ≤ |u m - k|) →
      List.signVariations ((List.range (m - m₀ + 1)).map fun j ↦ x (m₀ + j)) =
        (⌊u m⌋ - ⌊u m₀⌋).toNat := fun m hm hsafe_m ↦ by
    simpa only [Nat.add_sub_cancel' hm] using (signVariations_safe_interval hδ0 hδ1
      hη0 h2η1 h2η2 (fun _ ↦ rfl) hsafe₀ (fun k hsk ↦ hx_sign (m₀ + k)
      (hm₀_ge.trans (Nat.le_add_right m₀ k)) hsk) (m - m₀)
      (by simpa only [Nat.add_sub_cancel' hm] using hsafe_m)).1
  let K : ℝ := (List.signVariations ((List.range m₀).map x) : ℝ) + 2
  let C_lo : ℝ := δ + 1 + |β| + |((⌊u m₀⌋ : ℤ) : ℝ)|
  let C_hi : ℝ := K + |β| + |((⌊u m₀⌋ : ℤ) : ℝ)|
  have hboth : ∀ᶠ n : ℕ in atTop,
      δ - C_lo / (n : ℝ) ≤ (List.signVariations ((List.range (n + 1)).map a) : ℝ) / (n : ℝ) ∧
      (List.signVariations ((List.range (n + 1)).map a) : ℝ) / (n : ℝ) ≤ δ + C_hi / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (m₀ + 1)] with n hn
    classical
    let m : ℕ := if ∀ k : ℤ, η ≤ |u n - k| then n else n - 1
    have hm_cases : m = n ∨ m = n - 1 := by by_cases h : ∀ k : ℤ, η ≤ |u n - k| <;> simp [m, h]
    have hsafe_m : ∀ k : ℤ, η ≤ |u m - k| := by
      by_cases h : ∀ k : ℤ, η ≤ |u n - k|
      · simp [m, h]
      · simpa [m, h] using (safe_or_succ (β := β) h2η1 h2η2 (n - 1)).resolve_right
          (by simpa only [show (n - 1) + 1 = n by omega] using h)
    have hmn1 : m₀ ≤ m := by by_cases h : ∀ k : ℤ, η ≤ |u n - k| <;> simp [m, h] <;> omega
    have hmap : (List.range (n + 1)).map x = (List.range m₀).map x ++
        ((List.range (m - m₀ + 1)).map fun j ↦ x (m₀ + j)) ++
        ((List.range (n - m)).map fun j ↦ x (m + 1 + j)) := by
      rw [show n + 1 = (m + 1) + (n - m) by omega, List.range_add,
        show m + 1 = m₀ + (m - m₀ + 1) by omega, List.range_add,
        List.map_append, List.map_append, List.map_map, List.map_map]; rfl
    have hsuf : List.signVariations ((List.range (n - m)).map fun j ↦ x (m + 1 + j)) = 0 := by
      rcases hm_cases with hm_eq | hm_eq
      · simp [hm_eq]
      · rw [hm_eq, show n - (n - 1) = 1 by omega]; simp
    have hsv_eq : List.signVariations ((List.range (n + 1)).map a) =
        List.signVariations ((List.range m₀).map x) +
          (if List.lastSign ((List.range m₀).map x) *
            List.firstSign ((List.range (m - m₀ + 1)).map fun j ↦ x (m₀ + j)) = -1 then 1 else 0) +
          (⌊u m⌋ - ⌊u m₀⌋).toNat +
          (if List.lastSign ((List.range m₀).map x ++
            (List.range (m - m₀ + 1)).map fun j ↦ x (m₀ + j)) *
            List.firstSign ((List.range (n - m)).map fun j ↦ x (m + 1 + j)) = -1
            then 1 else 0) := by
      rw [← signVariations_map_neg_mul_pos hr (List.range (n + 1)), hmap,
        List.signVariations_append, List.signVariations_append, h_mid m hmn1 hsafe_m, hsuf,
        add_zero]
    have hloN : ((⌊u m⌋ - ⌊u m₀⌋).toNat : ℝ) ≤
        (List.signVariations ((List.range (n + 1)).map a) : ℝ) := by
      exact_mod_cast (by rw [hsv_eq]; omega :
        (⌊u m⌋ - ⌊u m₀⌋).toNat ≤ List.signVariations ((List.range (n + 1)).map a))
    have hhiN : (List.signVariations ((List.range (n + 1)).map a) : ℝ) ≤
        K + ((⌊u m⌋ - ⌊u m₀⌋).toNat : ℝ) := by
      dsimp only [K]; exact_mod_cast (by rw [hsv_eq]; split_ifs <;> omega :
        List.signVariations ((List.range (n + 1)).map a) ≤
          List.signVariations ((List.range m₀).map x) + 2 + (⌊u m⌋ - ⌊u m₀⌋).toNat)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmn : (n : ℝ) - 1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ (n : ℝ) := by
      rcases hm_cases with hm_eq | hm_eq
      · rw [hm_eq]; exact ⟨by linarith, le_rfl⟩
      · rw [hm_eq, Nat.cast_sub (by omega)]; exact ⟨by simp, by linarith⟩
    have hcast : ((⌊u m⌋ - ⌊u m₀⌋).toNat : ℝ) = (⌊u m⌋ : ℝ) - (⌊u m₀⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono (by
        rw [show u m₀ = (m₀ : ℝ) * δ + β from rfl, show u m = (m : ℝ) * δ + β from rfl]
        nlinarith [hδ0.le, show (m₀ : ℝ) ≤ (m : ℝ) by exact_mod_cast hmn1])))
    have hmδ : (n : ℝ) * δ - δ ≤ (m : ℝ) * δ ∧ (m : ℝ) * δ ≤ (n : ℝ) * δ :=
      ⟨by nlinarith [hδ0.le, hmn.1], by nlinarith [hδ0.le, hmn.2]⟩
    have hu_b : (m : ℝ) * δ + β - 1 - (⌊u m₀⌋ : ℝ) ≤ ((⌊u m⌋ - ⌊u m₀⌋).toNat : ℝ) ∧
        ((⌊u m⌋ - ⌊u m₀⌋).toNat : ℝ) ≤ (m : ℝ) * δ + β - (⌊u m₀⌋ : ℝ) := by
      rw [hcast]
      exact ⟨by linarith [Int.sub_one_lt_floor (u m), show u m = (m : ℝ) * δ + β from rfl],
        by linarith [Int.floor_le (u m), show u m = (m : ℝ) * δ + β from rfl]⟩
    refine ⟨(le_div_iff₀ hn_pos).mpr ?_, (div_le_iff₀ hn_pos).mpr ?_⟩
    · rw [show (δ - C_lo / (n : ℝ)) * (n : ℝ) = (n : ℝ) * δ - C_lo by field_simp]
      dsimp only [C_lo]; linarith [neg_abs_le β, le_abs_self ((⌊u m₀⌋ : ℤ) : ℝ)]
    · rw [show (δ + C_hi / (n : ℝ)) * (n : ℝ) = (n : ℝ) * δ + C_hi by field_simp]
      dsimp only [C_hi]; linarith [le_abs_self β, neg_abs_le ((⌊u m₀⌋ : ℤ) : ℝ)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ((tendsto_const_nhds (x := δ)).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)))
    (by simpa using ((tendsto_const_nhds (x := δ)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)))
    (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2)

end List

namespace Real

/-- **Pólya–Szegő nonvanishing density theorem**: eventually `#S_n > 0`, `n / #S_n` is
eventually bounded above, and `limsup (n / #S_n) ≤ 2`. -/
theorem eventually_pos_and_limsup_div_card_filter_ne_zero_le_two {a : ℕ → ℝ} {r α : ℝ} {C : ℂ}
    (hα0 : 0 < α) (hαπ : α < Real.pi) (hC : C ≠ 0)
    (htend : Tendsto (fun n : ℕ ↦ (a n : ℂ) * (r : ℂ) ^ n +
      (2 * (C * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℂ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, 0 < ((Finset.range n).filter fun m ↦ a m ≠ 0).card) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        (n : ℝ) / (((Finset.range n).filter fun m ↦ a m ≠ 0).card : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦
        (n : ℝ) / (((Finset.range n).filter fun m ↦ a m ≠ 0).card : ℝ)) atTop ≤ 2 := by
  classical
  obtain ⟨_, _, _, h2η1, h2η2, N₀, hx_sign⟩ :=
    exists_safe_threshold hα0 hαπ hC htend
  have hm_ne : ∀ m : ℕ, N₀ ≤ m → a m ≠ 0 ∨ a (m + 1) ≠ 0 := fun m hm ↦ by
    rcases safe_or_succ (β := 1 / 2 - Complex.arg C / Real.pi) h2η1 h2η2 m with
      hs | hs
    · exact Or.inl fun h0 ↦ (hx_sign m hm hs).1 (by simp [h0])
    · exact Or.inr fun h0 ↦ (hx_sign (m + 1) (by omega) hs).1 (by simp [h0])
  have hge : ∀ n : ℕ, N₀ + 2 ≤ n → 1 ≤ (n - N₀) / 2 ∧
      (n - N₀) / 2 ≤ ((Finset.range n).filter fun m ↦ a m ≠ 0).card := fun n hn ↦ by
    refine ⟨by omega, ?_⟩
    let f : ℕ → ℕ := fun j ↦ if a (N₀ + 2 * j) ≠ 0 then N₀ + 2 * j else N₀ + 2 * j + 1
    have hf_maps : ∀ j ∈ (Finset.range ((n - N₀) / 2) : Set ℕ),
        f j ∈ ((Finset.range n).filter fun m ↦ a m ≠ 0 : Set ℕ) := fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      by_cases ha : a (N₀ + 2 * j) ≠ 0; · simp [f, ha]; omega
      · simp only [f, ha, ↓reduceIte]
        exact ⟨by omega, (hm_ne (N₀ + 2 * j) (by omega)).resolve_left ha⟩
    have hf_inj : Set.InjOn f (Finset.range ((n - N₀) / 2) : Set ℕ) := fun j₁ _ j₂ _ heq ↦ by
      have hinv : ∀ j : ℕ, (f j - N₀) / 2 = j := fun j ↦ by dsimp only [f]; split_ifs <;> omega
      simpa [hinv] using congrArg (fun m ↦ (m - N₀) / 2) heq
    simpa using Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦
      (n : ℝ) / (((Finset.range n).filter fun m ↦ a m ≠ 0).card : ℝ)) :=
    Filter.isCoboundedUnder_le_of_le atTop fun _ ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlim_hi : Tendsto (fun n : ℕ ↦ (n : ℝ) / (((n : ℝ) - (N₀ : ℝ) - 1) / 2)) atTop (𝓝 2) := by
    have hinv := ((tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_nhds.div_atTop
      tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ ((N₀ : ℝ) + 1) / (n : ℝ)) atTop
      (𝓝 0))).div_const (2 : ℝ)).inv₀ (by norm_num : ((1 : ℝ) - 0) / 2 ≠ 0)
    norm_num at hinv; refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (N₀ + 2)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); field_simp; ring
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / (((Finset.range n).filter fun m ↦ a m ≠ 0).card : ℝ) ≤ 2 + ε := fun ε hε ↦ by
    filter_upwards [Filter.eventually_ge_atTop (N₀ + 2),
      hlim_hi.eventually (eventually_le_nhds (by linarith : (2 : ℝ) < 2 + ε))] with n hn hlt
    have hpos_lo : (0 : ℝ) < ((n : ℝ) - (N₀ : ℝ) - 1) / 2 := by
      have : (N₀ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : (((n : ℝ) - (N₀ : ℝ) - 1) / 2) ≤ (((n - N₀) / 2 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * (((n - N₀) / 2 : ℕ) : ℝ) + 1 + (N₀ : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * ((n - N₀) / 2) + 1 + N₀)
      linarith
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos_lo
      (h1.trans (by exact_mod_cast (hge n hn).2))).trans hlt
  refine ⟨?_, ⟨2 + 1, hbound 1 zero_lt_one⟩,
    le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hcob (hbound ε hε)⟩
  filter_upwards [Filter.eventually_ge_atTop (N₀ + 2)] with n hn
  exact lt_of_lt_of_le (hge n hn).1 (hge n hn).2

end Real

namespace Complex

/-- **Conjugate simple-pole sign-variation and nonvanishing density theorem**: for conjugate simple
poles `r e^{±iα}` (`0 < r < R`, `0 < α < π`) with conjugate-symmetric `f`, Taylor coeffs are real,
sign-variation density converges to `α / π`, eventually `#{m < n : a m ≠ 0} > 0`, the ratio
`n / #{m < n : a m ≠ 0}` is eventually bounded above, and
`limsup (n / #{m < n : a m ≠ 0}) ≤ 2`. -/
theorem signVariations_and_limsup_of_conjugate_poles {f : ℂ → ℂ} {r α R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R \ {(r : ℂ) * Complex.exp (Complex.I * (α : ℂ)),
      star ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ)))}))
    (hm₁ : meromorphicOrderAt f ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) = -1)
    (hm₂ : meromorphicOrderAt f (star ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) = -1)
    (hf_conj : ∀ z ∈ Metric.ball 0 R \ {(r : ℂ) * Complex.exp (Complex.I * (α : ℂ)),
      star ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ)))}, f (star z) = star (f z)) :
    let F : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
    let a : ℕ → ℝ := fun n ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re
    (∀ n : ℕ, F.coeff n = (a n : ℂ)) ∧
      Tendsto (fun n : ℕ ↦ (List.signVariations ((List.range (n + 1)).map a) : ℝ) / (n : ℝ))
        atTop (𝓝 (α / Real.pi)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < ((Finset.range n).filter fun m ↦ a m ≠ 0).card) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        (n : ℝ) / (((Finset.range n).filter fun m ↦ a m ≠ 0).card : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦
        (n : ℝ) / (((Finset.range n).filter fun m ↦ a m ≠ 0).card : ℝ)) atTop ≤ 2 := by
  intro F a; let q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (α : ℂ))
  let C₀ : ℂ := TauCeti.Contour.residue f q / q
  have hq_norm : ‖q‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hq_ne : q ≠ star q := fun h ↦ by
    have him := congrArg Complex.im h
    have hpos : 0 < q.im := by
      simp only [q, mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hα0 hαπ)
    simp only [Complex.star_def, Complex.conj_im] at him; linarith
  have hstar_norm : ‖star q‖ = ‖q‖ := Complex.norm_conj q
  have hq_pos : 0 < ‖q‖ := hq_norm.symm ▸ hr; have hqR : ‖q‖ < R := hq_norm.symm ▸ hrR
  have hF_real : ∀ n : ℕ, F.coeff n = (a n : ℂ) := fun n ↦ by
    have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 R \ {q, star q} := fun z hz ↦ by
      have hzn : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
      refine ⟨Metric.ball_subset_ball hrR.le hz, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ by rw [h, hq_norm] at hzn; exact hzn.false,
        fun h ↦ by rw [h, hstar_norm, hq_norm] at hzn; exact hzn.false⟩
    have han_r := (hf.mono hsub).analyticOnNhd Metric.isOpen_ball
    let Fc : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ star (F.coeff k)
    have hF_disc : PowerSeries.OnOpenDisc r F :=
      PowerSeries.onOpenDisc_of_le_radius (PowerSeries.le_radius_taylorMk hr han_r)
    have hFc_disc : PowerSeries.OnOpenDisc r Fc := by
      rw [PowerSeries.onOpenDisc_iff]; intro s hs hsr
      have hsr_r := PowerSeries.onOpenDisc_iff.mp hF_disc s hs hsr
      rw [PowerSeries.isRestricted_iff'] at hsr_r ⊢; simpa [Fc] using hsr_r
    have hev : F.evalAt =ᶠ[𝓝 (0 : ℂ)] Fc.evalAt :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr) fun z hz ↦ by
        have hz' : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have hFz : F.evalAt z = f z := ((PowerSeries.hasSum_taylorMk han_r hz :
          HasSum (fun k ↦ F.coeff k * z ^ k) (f z)).unique
          (by convert hF_disc.hasSum_evalAt hz' using 2)).symm
        have hsum_conj : HasSum (fun k : ℕ ↦ Fc.coeff k * z ^ k) (f z) := by
          have h1 := ((PowerSeries.hasSum_taylorMk han_r (by simpa [Metric.mem_ball] using hz :
            star z ∈ Metric.ball (0 : ℂ) r)).map Complex.conjCLE Complex.conjCLE.continuous)
          convert h1 using 1
          · ext k; dsimp only [Fc, F, Function.comp_apply]
            rw [PowerSeries.coeff_mk, Complex.conjCLE_apply, map_mul, map_pow, PowerSeries.coeff_mk,
              ← Complex.star_def, star_star]
          · rw [Complex.conjCLE_apply, ← Complex.star_def, hf_conj z (hsub hz), star_star]
        have hFcz : Fc.evalAt z = f z := (hsum_conj.unique
          (by convert hFc_disc.hasSum_evalAt hz' using 2)).symm
        rw [hFz, hFcz]
    have him0 : (F.coeff n).im = 0 := by
      have him := congrArg Complex.im (congrFun (FormalMultilinearSeries.ofScalars_series_injective
        ℂ ℂ (((PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hr
          hF_disc).hasFPowerSeriesAt.congr hev).eq_formalMultilinearSeries
          (PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hr
            hFc_disc).hasFPowerSeriesAt)) n)
      simp only [Fc, PowerSeries.coeff_mk, Complex.star_def, Complex.conj_im] at him
      dsimp only [F] at him ⊢; rw [PowerSeries.coeff_mk] at him ⊢; linarith
    exact Complex.ext (by simp [a, F]) (by simp [him0])
  have hres_conj : TauCeti.Contour.residue f (star q) = star (TauCeti.Contour.residue f q) := by
    have hmero2 := meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hm₂]; decide)
    have hstar_cont : Tendsto (fun z : ℂ ↦ star z) (𝓝[≠] (star q)) (𝓝[≠] q) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨(Complex.continuous_conj.tendsto (star q)).mono_left
        nhdsWithin_le_nhds |>.trans (by simp), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz h; exact hz (by simpa using congrArg star h)
    have hball_nhds : ∀ᶠ z in 𝓝[≠] (star q), z ∈ Metric.ball 0 R \ {q, star q} := by
      have hopen : IsOpen (Metric.ball (0 : ℂ) R \ {q}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨by simpa [Metric.mem_ball,
        dist_zero_right, hstar_norm, hq_norm] using hrR, hq_ne.symm⟩), self_mem_nhdsWithin]
        with z hz1 hz2; exact ⟨hz1.1, fun h ↦ h.elim hz1.2 hz2⟩
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero2 (((Complex.continuous_conj.tendsto
      _).comp ((TauCeti.Contour.tendsto_sub_mul_nhds_residue_of_order_eq_neg_one hm₁).comp
      hstar_cont)).congr' ?_)
    filter_upwards [hball_nhds] with z hz; dsimp only [Function.comp_apply]
    rw [← Complex.star_def, star_mul, star_sub, hf_conj z hz, star_star, star_star]
    dsimp only [q]; ring
  have hC₀ : C₀ ≠ 0 := div_ne_zero (residue_ne_zero_of_meromorphicOrderAt_eq_neg_one hm₁)
    (norm_pos_iff.mp hq_pos)
  have hosc := tendsto_of_conjugate_oscillation hr ((by
    refine (twoPoles_radius_hasSum_asymptotics hq_pos hqR hstar_norm hq_ne hf hm₁ hm₂).2.2.congr
      fun n ↦ ?_
    rw [← hF_real n, hres_conj]; dsimp only [F, C₀]; rw [PowerSeries.coeff_mk, star_div₀] :
    Tendsto (fun n : ℕ ↦ (a n : ℂ) * q ^ n + C₀ + star C₀ * (q / star q) ^ n) atTop (𝓝 0)))
  exact ⟨fun n ↦ by simpa [F, a] using hF_real n,
    List.tendsto_signVariations_range_add_one_div hr hα0 hαπ hC₀ hosc,
    Real.eventually_pos_and_limsup_div_card_filter_ne_zero_le_two hα0 hαπ hC₀ hosc⟩

end Complex

/-! ### 5. Positive and Sharpness Witnesses -/

namespace Complex

/-- **Simple-pole witness `(1 - z)⁻¹`**. -/
theorem polarAsymptotics_witness_one_sub_inv :
    let g : ℂ → ℂ := fun z ↦ 1 - z
    let G : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
    (G⁻¹).radius = 1 ∧ (∀ n : ℕ, (G⁻¹).coeff n = 1) ∧
      TauCeti.Contour.residue (fun z ↦ (g z)⁻¹) 1 = -1 ∧ Tendsto (fun n : ℕ ↦
        (G⁻¹).coeff n * (1 : ℂ) ^ (n + 1) + TauCeti.Contour.residue (fun z ↦ (g z)⁻¹) 1)
        atTop (𝓝 0) := by
  intro g G
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 2) := fun z _ ↦ analyticAt_const.sub analyticAt_id
  have hd : deriv g 1 = -1 := ((hasDerivAt_id (1 : ℂ)).const_sub 1).deriv
  have hspec := tendsto_taylorCoeff_inv_pow_simpleZero (q₀ := 1) (R := 2) (m := 1) (by simp)
    (by norm_num) hg (by simp [g]) (by simp [g]) (by rw [hd]; norm_num)
    (fun z hz ↦ sub_ne_zero.mpr (Ne.symm hz.2)) le_rfl
  have hG_inv : G⁻¹ = PowerSeries.mk 1 := by
    refine ((PowerSeries.eq_inv_iff_mul_eq_one (by simp [G, g])).mpr ?_).symm
    have hG_eq : G = 1 - PowerSeries.X := by
      ext k; rcases k with _ | _ | k; · simp [G, g]
      · have hd0 : deriv g 0 = -1 := ((hasDerivAt_id (0 : ℂ)).const_sub 1).deriv
        rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
          iteratedDeriv_one, hd0]; norm_num
      · have hd1 : deriv g = fun _ ↦ -1 := funext fun z ↦ ((hasDerivAt_id z).const_sub 1).deriv
        simp [G, iteratedDeriv_succ', hd1, PowerSeries.coeff_X]
    rw [hG_eq, mul_sub, mul_one]; ext k; rcases k with _ | k <;> simp [PowerSeries.coeff_succ_mul_X]
  have hres : TauCeti.Contour.residue (fun z ↦ (g z)⁻¹) 1 = -1 := by
    rw [TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero (hg 1 (by simp)) (by simp [g])
      (by rw [hd]; norm_num), hd]; norm_num
  exact ⟨by simpa using hspec.1, fun n ↦ by simp [hG_inv], hres, by simp [hG_inv, hres]⟩

/-- **Order-2 pole witness `(1 - z)⁻²`**. -/
theorem polarAsymptotics_witness_one_sub_inv_sq :
    let g : ℂ → ℂ := fun z ↦ 1 - z
    let G : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
    ((G⁻¹) ^ 2).radius = 1 ∧ Tendsto (fun n : ℕ ↦ ((G⁻¹) ^ 2).coeff n * (1 : ℂ) ^ n /
      ((n + 2 - 1).choose (2 - 1) : ℂ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ((G⁻¹) ^ 2).coeff n / ((G⁻¹) ^ 2).coeff (n + 1)) atTop (𝓝 1) := by
  intro g G
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 2) := fun z _ ↦ analyticAt_const.sub analyticAt_id
  have hd : deriv g 1 = -1 := ((hasDerivAt_id (1 : ℂ)).const_sub 1).deriv
  simpa [hd] using tendsto_taylorCoeff_inv_pow_simpleZero (q₀ := 1) (R := 2) (m := 2) (by simp)
    (by norm_num) hg (by simp [g]) (by simp [g]) (by rw [hd]; norm_num)
    (fun z hz ↦ sub_ne_zero.mpr (Ne.symm hz.2)) (by decide)

/-- **Conjugate simple-poles witness `(1 - 2 cos α · z + z²)⁻¹`** (`0 < α < Real.pi`). -/
theorem polarAsymptotics_witness_conjugate_poles {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    let f : ℂ → ℂ := fun z ↦ (1 - 2 * (Real.cos α : ℂ) * z + z ^ 2)⁻¹
    let a : ℕ → ℝ := fun n ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re
    (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).radius = 1 ∧
      Tendsto (fun n : ℕ ↦ (List.signVariations ((List.range (n + 1)).map a) : ℝ) / (n : ℝ))
        atTop (𝓝 (α / Real.pi)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < ((Finset.range n).filter fun m ↦ a m ≠ 0).card) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        (n : ℝ) / (((Finset.range n).filter fun m ↦ a m ≠ 0).card : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦
        (n : ℝ) / (((Finset.range n).filter fun m ↦ a m ≠ 0).card : ℝ)) atTop ≤ 2 := by
  intro f a; let q := Complex.exp (Complex.I * (α : ℂ))
  let g : ℂ → ℂ := fun z ↦ 1 - 2 * (Real.cos α : ℂ) * z + z ^ 2
  have hsum : q + star q = 2 * (Real.cos α : ℂ) := by
    rw [show q + star q = (2 * q.re : ℂ) by
        rw [Complex.star_def, Complex.add_conj]; push_cast; ring,
      show q.re = Real.cos α by simp [q, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]]
  have hg_fac : ∀ z : ℂ, g z = (z - q) * (z - star q) := fun z ↦ by
    have hprod : q * star q = 1 := by
      rw [Complex.star_def, Complex.mul_conj']
      simp [q, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    calc g z = z ^ 2 - (q + star q) * z + q * star q := by rw [hsum, hprod]; dsimp [g]; ring
      _ = (z - q) * (z - star q) := by ring
  have hq_norm : ‖q‖ = 1 := by simp [q, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hq_ne : q ≠ star q := fun h ↦ by
    have him := congrArg Complex.im h
    have hpos : 0 < q.im := by
      simp [q, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
        Real.sin_pos_of_pos_of_lt_pi hα0 hαπ]
    simp only [Complex.star_def, Complex.conj_im] at him; linarith
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 2 \ {q, star q}) := fun z hz ↦
    ((by fun_prop : AnalyticAt ℂ g z).inv (by
      rw [hg_fac]; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        at hz; exact mul_ne_zero (sub_ne_zero.mpr hz.2.1)
        (sub_ne_zero.mpr hz.2.2))).differentiableAt.differentiableWithinAt
  have hderiv_g : ∀ w : ℂ, deriv g w = 2 * w - 2 * (Real.cos α : ℂ) := fun w ↦
    (((hasDerivAt_const w 1).sub ((hasDerivAt_id w).const_mul
      (2 * (Real.cos α : ℂ)))).add (hasDerivAt_pow 2 w)).congr_deriv (by ring) |>.deriv
  have hd_q : deriv g q ≠ 0 := fun h0 ↦ hq_ne <| by
    have h0'' : 2 * q - (q + star q) = 0 := by rw [hsum, ← hderiv_g q]; exact h0
    linear_combination h0''
  have hd_sq : deriv g (star q) ≠ 0 := fun h0 ↦ hq_ne <| by
    have h0'' : 2 * star q - (q + star q) = 0 := by rw [hsum, ← hderiv_g (star q)]; exact h0
    linear_combination -h0''
  have hm₁ : meromorphicOrderAt f q = -1 := by
    simpa [f, g, one_div] using TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one
      (g := fun _ ↦ (1 : ℂ)) analyticAt_const one_ne_zero (by fun_prop) (by rw [hg_fac]; simp) hd_q
  have hm₂ : meromorphicOrderAt f (star q) = -1 := by
    simpa [f, g, one_div] using TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one
      (g := fun _ ↦ (1 : ℂ)) analyticAt_const one_ne_zero (by fun_prop) (by rw [hg_fac]; simp) hd_sq
  have hf_conj : ∀ z ∈ Metric.ball (0 : ℂ) 2 \ {q, star q}, f (star z) = star (f z) := fun z _ ↦ by
    simp only [f, Complex.star_def, map_inv₀, map_add, map_sub, map_one, map_mul, map_ofNat,
      Complex.conj_ofReal, map_pow]
  have hres := signVariations_and_limsup_of_conjugate_poles (r := 1) (R := 2) zero_lt_one
    (by norm_num) hα0 hαπ (by simpa using hf_diff) (by simpa using hm₁) (by simpa using hm₂)
    (by simpa using hf_conj)
  refine ⟨?_, hres.2.1, hres.2.2⟩
  simpa [hq_norm] using (twoPoles_radius_hasSum_asymptotics (q₁ := q) (q₂ := star q) (R := 2)
    (by simp [hq_norm]) (by simp [hq_norm]) (Complex.norm_conj q) hq_ne hf_diff hm₁ hm₂).1

/-- **Pole-cancellation sharpness witness**: `(z - 1) * (z - 1)⁻¹` has `meromorphicOrderAt = 0`,
`residue = 0` at `1`, and Maclaurin radius `⊤`. -/
theorem polarAsymptotics_sharpness_pole_cancel :
    let f : ℂ → ℂ := fun z ↦ (z - 1) * (z - 1)⁻¹
    meromorphicOrderAt f 1 = 0 ∧ TauCeti.Contour.residue f 1 = 0 ∧
      (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).radius = ⊤ := by
  intro f
  have hev1 : f =ᶠ[𝓝[≠] (1 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz; exact mul_inv_cancel₀ (sub_ne_zero.mpr hz)
  have hev0 : f =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact mul_inv_cancel₀ (sub_ne_zero.mpr fun h ↦ by
      rw [h, Metric.mem_ball, dist_zero_right, norm_one] at hz; exact (lt_irrefl 1) hz)
  refine ⟨by rw [meromorphicOrderAt_congr hev1, analyticAt_const.meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]; rfl,
    by rw [TauCeti.Contour.residue_congr_nhdsNE hev1]
       exact TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const, ?_⟩
  have hmk : (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) = 1 := by
    ext n; rw [PowerSeries.coeff_mk, hev0.iteratedDeriv_eq, iteratedDeriv_const]
    rcases n with _ | n <;> simp [PowerSeries.coeff_one]
  rw [hmk, ← Polynomial.coe_one, PowerSeries.radius_coe]

end Complex

namespace List

/-- **Sharpness of `≤ 2` via `(1 + z²)⁻¹` (`α = π / 2`)**: attains sign-variation density `1 / 2`
and `limsup = 2`. -/
theorem polarAsymptotics_sharpness_one_add_sq_inv :
    let a : ℕ → ℝ := fun n ↦ if Even n then (-1 : ℝ) ^ (n / 2) else 0
    Tendsto (fun n : ℕ ↦ (List.signVariations ((List.range (n + 1)).map a) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / 2)) ∧ Filter.limsup (fun n : ℕ ↦
        (n : ℝ) / (((Finset.range n).filter fun m ↦ a m ≠ 0).card : ℝ)) atTop = 2 := by
  intro a
  have hosc : Tendsto (fun n : ℕ ↦ (a n : ℂ) * (1 : ℂ) ^ n + (2 * ((-1 / 2 : ℂ) *
      Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))).re : ℂ)) atTop (𝓝 0) := by
    have hzero : ∀ n : ℕ, (a n : ℂ) * (1 : ℂ) ^ n + (2 * ((-1 / 2 : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))).re : ℂ) = 0 := fun n ↦ by
      have hexp : Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
          (-Complex.I) ^ n := by
        rw [show -Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) = (n : ℂ) *
            (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_natCast_mul,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
          Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      rw [one_pow, mul_one, hexp]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hpow : (-Complex.I) ^ (2 * k) = ((-1 : ℂ) ^ k) := by rw [pow_mul, neg_sq, Complex.I_sq]
        have hre : ((-1 / 2 : ℂ) * ((-1 : ℂ) ^ k)).re = -1 / 2 * (-1 : ℝ) ^ k := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg,
            ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        simp only [a, even_two_mul k, ↓reduceIte, Nat.mul_div_cancel_left k two_pos, hpow, hre]
        push_cast; ring
      · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
        rw [show (-Complex.I) ^ (2 * k + 1) = (-1 : ℂ) ^ k * (-Complex.I) by
            rw [pow_succ, pow_mul, neg_sq, Complex.I_sq],
          show ((-1 / 2 : ℂ) * ((-1 : ℂ) ^ k * (-Complex.I))).re = 0 by
            rw [show (-1 / 2 : ℂ) * ((-1 : ℂ) ^ k * (-Complex.I)) =
              (((1 / 2 * (-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I) by push_cast; ring,
              Complex.mul_I_re, Complex.ofReal_im]; norm_num]; simp [a, hodd]
    simp_rw [hzero]; exact tendsto_const_nhds
  have hps := Real.eventually_pos_and_limsup_div_card_filter_ne_zero_le_two (a := a) (r := 1)
    (α := Real.pi / 2) (C := -1 / 2) (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
    (by norm_num) hosc
  refine ⟨?_, le_antisymm hps.2.2 ?_⟩
  · have hsv := List.tendsto_signVariations_range_add_one_div (a := a) (r := 1)
      (α := Real.pi / 2) (C := -1 / 2) zero_lt_one (half_pos Real.pi_pos)
      (half_lt_self Real.pi_pos) (by norm_num) hosc
    rwa [show Real.pi / 2 / Real.pi = 1 / 2 by field_simp [Real.pi_ne_zero]] at hsv
  · have hcard : ∀ k : ℕ, ((Finset.range (2 * k)).filter fun m ↦ a m ≠ 0).card = k := fun k ↦ by
      have heq : (Finset.range (2 * k)).filter (fun m ↦ a m ≠ 0) =
          (Finset.range k).image (2 * ·) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, a]; constructor
        · rintro ⟨hm, hne⟩; rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
          · exact ⟨j, by omega, rfl⟩
          · exact absurd (by simp [Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j)]) hne
        · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by simp [even_two_mul j]⟩
      rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ by omega, Finset.card_range]
    refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦
      ⟨2 * max N 1, by omega, ?_⟩) hps.2.1
    rw [hcard (max N 1), Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))))]

/-- **Zero-oscillation sharpness witness (`C = 0`)**. -/
theorem polarAsymptotics_sharpness_coeff_zero {α : ℝ} (hα0 : 0 < α) :
    let a : ℕ → ℝ := fun _ ↦ 0
    Tendsto (fun n : ℕ ↦ (a n : ℂ) * (1 : ℂ) ^ n +
      (2 * ((0 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (α : ℂ))).re : ℂ)) atTop (𝓝 0) ∧
      (∀ n : ℕ, List.signVariations ((List.range (n + 1)).map a) = 0) ∧
      (0 : ℝ) ≠ α / Real.pi ∧
      (∀ n : ℕ, ((Finset.range n).filter fun m ↦ a m ≠ 0).card = 0) := by
  intro a; refine ⟨by simp [a], fun n ↦ List.signVariations_eq_zero_of_forall_eq_zero (by simp [a]),
    (div_pos hα0 Real.pi_pos).ne, fun n ↦ by simp [a]⟩

end List
