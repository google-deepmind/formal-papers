module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Guruswami–Sudan List Decoding of Generalized Reed–Solomon Codes

This module formalizes the Sudan–Guruswami–Sudan bivariate interpolation and root-finding list
decoder for Generalized Reed–Solomon (`grsCode`) evaluation codes over arbitrary fields:

1. **Parameters, decoding threshold, and decoding radius**: `TauCeti.gsWeightBound`,
   `TauCeti.gsDecodingThreshold`, `TauCeti.gsDecodingRadius`, `TauCeti.gsAsymptoticRadius`, the
   strict threshold inequality `TauCeti.gsWeightBound_lt_s_mul_gsDecodingThreshold`, the exact
   real-radical formula `TauCeti.gsDecodingRadius_eq_floor_sqrt`, monotonicity in the multiplicity
   parameter `s` (`TauCeti.gsDecodingRadius_mono`), comparison with the asymptotic Guruswami–Sudan
   radius $n - 1 - \lfloor \sqrt{(k - 1) n} \rfloor$
   (`TauCeti.gsDecodingRadius_le_gsAsymptoticRadius`), and exact attainment for
   `s > (k - 1) * n` (`TauCeti.gsDecodingRadius_eq_gsAsymptoticRadius_of_gt`).
2. **Bivariate weighted degree, Taylor shifts, and Hasse multiplicity**: the `(1, w)`-weighted
   degree submodule `TauCeti.bivarWeightedDegreeLE`, its explicit coordinate isomorphism
   `TauCeti.bivarWeightedDegreeLEEquiv`, finite-dimensionality and exact dimension formula
   `TauCeti.finrank_bivarWeightedDegreeLE`, the Guruswami–Sudan monomial count inequality
   `TauCeti.gs_monomial_count_gt`, the bivariate Taylor shift automorphism
   `TauCeti.bivarShiftAlgEquiv`, Hasse multiplicity `TauCeti.HasBivarMultiplicityAt`, nonzero
   interpolant existence `TauCeti.exists_bivar_interpolant`, high-agreement factor divisibility
   `TauCeti.dvd_of_bivar_interpolant_of_agree`, and rational-function-field root finiteness
   `TauCeti.ncard_root_polynomial_degreeLT_le`.
3. **List decoder, ball-membership characterization, and list-size bound**: the list decoder
   `TauCeti.gsListDecode`, exact Hamming-ball membership equivalences
   `TauCeti.mem_gsListDecode_iff` and `TauCeti.mem_gsListDecode_iff_radius`, the polynomial
   list-size bound `TauCeti.card_gsListDecode_le`, and concrete multi-codeword list-decoding
   witnesses strictly beyond the half-minimum-distance barrier over $\mathbb{F}_7$ and
   $\mathbb{F}_{13}$.

## Main declarations

* `TauCeti.gsWeightBound`, `TauCeti.gsWeightBound_def`, `TauCeti.gsDecodingThreshold`,
  `TauCeti.gsDecodingThreshold_def`, `TauCeti.gsDecodingRadius`, `TauCeti.gsDecodingRadius_def`,
  `TauCeti.gsAsymptoticRadius`, `TauCeti.gsAsymptoticRadius_def`,
  `TauCeti.gsWeightBound_lt_s_mul_gsDecodingThreshold`,
  `TauCeti.gsDecodingRadius_eq_floor_sqrt`, `TauCeti.gsDecodingRadius_mono`,
  `TauCeti.gsDecodingRadius_le_gsAsymptoticRadius`,
  `TauCeti.gsDecodingRadius_eq_gsAsymptoticRadius_of_gt`,
  `TauCeti.gsDecodingThreshold_le_of_mul_lt`.
* `TauCeti.bivarWeightedDegreeLE`, `TauCeti.bivarWeightedDegreeLE_def`,
  `TauCeti.mem_bivarWeightedDegreeLE`, `TauCeti.coeff_eq_zero_of_mem_bivarWeightedDegreeLE`,
  `TauCeti.natDegree_le_of_mem_bivarWeightedDegreeLE`, `TauCeti.bivarWeightedDegreeLEEquiv`,
  `TauCeti.finite_bivarWeightedDegreeLE`, `TauCeti.finrank_bivarWeightedDegreeLE`,
  `TauCeti.gs_monomial_count_gt`.
* `TauCeti.bivarShiftAlgEquiv`, `TauCeti.bivarShiftAlgEquiv_def`,
  `TauCeti.bivarShiftAlgEquiv_C`, `TauCeti.bivarShiftAlgEquiv_Y`,
  `TauCeti.bivarShiftAlgEquiv_symm`, `TauCeti.eval_bivarShiftAlgEquiv`,
  `TauCeti.HasBivarMultiplicityAt`, `TauCeti.hasBivarMultiplicityAt_def`,
  `TauCeti.pow_X_sub_C_dvd_eval_of_hasBivarMultiplicityAt`, `TauCeti.exists_bivar_interpolant`,
  `TauCeti.dvd_of_bivar_interpolant_of_agree`, `TauCeti.ncard_root_polynomial_degreeLT_le`.
* `TauCeti.gsInterpolant`, `TauCeti.gsInterpolant_spec`, `TauCeti.gsListDecode`,
  `TauCeti.gsListDecode_def`, `TauCeti.mem_gsListDecode_iff`,
  `TauCeti.mem_gsListDecode_iff_radius`, `TauCeti.card_gsListDecode_le`,
  `TauCeti.card_gsListDecode_zero_le_one`, `TauCeti.card_gsListDecode_one_le`.
* `TauCeti.gsWeightBound_six_two_two`, `TauCeti.gsDecodingRadius_six_two_two`,
  `TauCeti.gsDecodingRadius_six_two_three`, `TauCeti.gsWeightBound_twelve_two_two`,
  `TauCeti.gsDecodingThreshold_twelve_two_two`, `TauCeti.gsDecodingRadius_twelve_two_two`,
  `TauCeti.gsWitnessEvalZMod13`, `TauCeti.injective_gsWitnessEvalZMod13`,
  `TauCeti.hammingMinDist_reedSolomonCode_zmod_thirteen`,
  `TauCeti.gsListDecode_zmod_thirteen_two_le_card_and_card_le_eight`.

## References

* Samin Riasat, Hessam Mahdavifar, *Decoding Analog Subspace Codes: Algorithms for
  Character-Polynomial Codes*, arXiv:2407.03606 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti

/-! ### 1. Parameters, decoding threshold, and decoding radius -/

section Parameters

/-- The Guruswami–Sudan `(1, k - 1)`-weighted degree bound
$c(n, k, s) = \lfloor \sqrt{(k - 1) n s (s + 1)} \rfloor$. -/
def gsWeightBound (n k s : ℕ) : ℕ :=
  Nat.floor (Real.sqrt (((k - 1) * n * s * (s + 1) : ℕ) : ℝ))

/-- Definitional expansion of `TauCeti.gsWeightBound`. -/
theorem gsWeightBound_def (n k s : ℕ) :
    gsWeightBound n k s = Nat.floor (Real.sqrt (((k - 1) * n * s * (s + 1) : ℕ) : ℝ)) := (rfl)

/-- The Guruswami–Sudan minimum agreement threshold
$T(n, k, s) = \lfloor c(n, k, s) / s \rfloor + 1$. -/
def gsDecodingThreshold (n k s : ℕ) : ℕ :=
  gsWeightBound n k s / s + 1

/-- Definitional expansion of `TauCeti.gsDecodingThreshold`. -/
theorem gsDecodingThreshold_def (n k s : ℕ) :
    gsDecodingThreshold n k s = gsWeightBound n k s / s + 1 := (rfl)

/-- The integer Guruswami–Sudan list-decoding radius
$\tau_{\mathrm{GS}}(n, k, s) = n - T(n, k, s) \in \mathbb{Z}$. -/
def gsDecodingRadius (n k s : ℕ) : ℤ :=
  (n : ℤ) - gsDecodingThreshold n k s

/-- Definitional expansion of `TauCeti.gsDecodingRadius`. -/
theorem gsDecodingRadius_def (n k s : ℕ) :
    gsDecodingRadius n k s = (n : ℤ) - gsDecodingThreshold n k s := (rfl)

/-- The limiting Guruswami–Sudan list-decoding radius
$\tau_{\infty}(n, k) = n - 1 - \lfloor \sqrt{(k - 1) n} \rfloor \in \mathbb{Z}$ as
$s \to \infty$. -/
def gsAsymptoticRadius (n k : ℕ) : ℤ :=
  (n : ℤ) - 1 - ⌊Real.sqrt (((k - 1) * n : ℕ) : ℝ)⌋

/-- Definitional expansion of `TauCeti.gsAsymptoticRadius`. -/
theorem gsAsymptoticRadius_def (n k : ℕ) :
    gsAsymptoticRadius n k = (n : ℤ) - 1 - ⌊Real.sqrt (((k - 1) * n : ℕ) : ℝ)⌋ := (rfl)

/-- For any positive multiplicity `s ≥ 1`, `gsWeightBound n k s < s * gsDecodingThreshold n k s`. -/
theorem gsWeightBound_lt_s_mul_gsDecodingThreshold {n k s : ℕ} (hs : 1 ≤ s) :
    gsWeightBound n k s < s * gsDecodingThreshold n k s := by
  rw [gsDecodingThreshold_def]
  exact Nat.lt_mul_div_succ (gsWeightBound n k s) hs

/-- For `x : ℝ` and an integer `s ≥ 1`, `⌊x * s⌋ / s = ⌊x⌋` in `ℤ`. -/
private lemma int_floor_mul_natCast_ediv (x : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    ⌊x * (s : ℝ)⌋ / (s : ℤ) = ⌊x⌋ := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hzs_pos : (0 : ℤ) < (s : ℤ) := Nat.cast_pos.mpr hs
  set m : ℤ := ⌊x⌋
  set z : ℤ := ⌊x * (s : ℝ)⌋
  have hm_le : (m : ℝ) ≤ x := Int.floor_le x
  have hx_lt : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have h1 : ((m * (s : ℤ) : ℤ) : ℝ) ≤ x * (s : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hm_le hs_pos.le
  have h2 : x * (s : ℝ) < ((m * (s : ℤ) + (s : ℤ) : ℤ) : ℝ) := by
    push_cast
    nlinarith
  have hz_ge : m * (s : ℤ) ≤ z := Int.le_floor.mpr h1
  have hz_lt : z < m * (s : ℤ) + (s : ℤ) := Int.floor_lt.mpr h2
  have hdiv : (s : ℤ) * (z / (s : ℤ)) + z % (s : ℤ) = z := Int.mul_ediv_add_emod z (s : ℤ)
  have hmod_ge : 0 ≤ z % (s : ℤ) := Int.emod_nonneg z hzs_pos.ne'
  have hmod_lt : z % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos z hzs_pos
  nlinarith

/-- Exact real-radical formula for the Guruswami–Sudan decoding radius at multiplicity `s ≥ 1`:
`gsDecodingRadius n k s = n - 1 - ⌊√((k - 1) n (1 + 1 / s))⌋`. -/
theorem gsDecodingRadius_eq_floor_sqrt {n k s : ℕ} (hs : 1 ≤ s) :
    gsDecodingRadius n k s =
      (n : ℤ) - 1 - ⌊Real.sqrt (((k - 1) * n : ℕ) * (1 + 1 / (s : ℝ)))⌋ := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hrad :
      (((k - 1) * n * s * (s + 1) : ℕ) : ℝ) =
        (((k - 1) * n : ℕ) : ℝ) * (1 + 1 / (s : ℝ)) * (s : ℝ) ^ 2 := by
    push_cast
    field_simp [hs_ne]
  have hsqrt :
      Real.sqrt (((k - 1) * n * s * (s + 1) : ℕ) : ℝ) =
        Real.sqrt ((((k - 1) * n : ℕ) : ℝ) * (1 + 1 / (s : ℝ))) * (s : ℝ) := by
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq hs_pos.le]
  have hfloor :
      (gsWeightBound n k s : ℤ) =
        ⌊Real.sqrt ((((k - 1) * n : ℕ) : ℝ) * (1 + 1 / (s : ℝ))) * (s : ℝ)⌋ := by
    rw [gsWeightBound_def, ← hsqrt, Int.natCast_floor_eq_floor (Real.sqrt_nonneg _)]
  rw [gsDecodingRadius_def, gsDecodingThreshold_def]
  push_cast
  rw [hfloor, int_floor_mul_natCast_ediv _ hs, Nat.cast_mul]
  ring

/-- The Guruswami–Sudan decoding radius is monotone nondecreasing in the multiplicity parameter
`s ≥ 1`. -/
theorem gsDecodingRadius_mono {n k s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hle : s₁ ≤ s₂) :
    gsDecodingRadius n k s₁ ≤ gsDecodingRadius n k s₂ := by
  have hs₂ : 1 ≤ s₂ := hs₁.trans hle
  rw [gsDecodingRadius_eq_floor_sqrt hs₁, gsDecodingRadius_eq_floor_sqrt hs₂]
  have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs₁
  have hs₁_le : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hle
  have hdiv : 1 / (s₂ : ℝ) ≤ 1 / (s₁ : ℝ) := one_div_le_one_div_of_le hs₁_pos hs₁_le
  have hrad :
      (((k - 1) * n : ℕ) : ℝ) * (1 + 1 / (s₂ : ℝ)) ≤
        (((k - 1) * n : ℕ) : ℝ) * (1 + 1 / (s₁ : ℝ)) := by
    gcongr
  have hfl :
      ⌊Real.sqrt ((((k - 1) * n : ℕ) : ℝ) * (1 + 1 / (s₂ : ℝ)))⌋ ≤
        ⌊Real.sqrt ((((k - 1) * n : ℕ) : ℝ) * (1 + 1 / (s₁ : ℝ)))⌋ :=
    Int.floor_mono (Real.sqrt_le_sqrt hrad)
  linarith

/-- For every multiplicity `s ≥ 1`, the Guruswami–Sudan decoding radius never exceeds the
asymptotic radius `gsAsymptoticRadius n k`. -/
theorem gsDecodingRadius_le_gsAsymptoticRadius {n k s : ℕ} (hs : 1 ≤ s) :
    gsDecodingRadius n k s ≤ gsAsymptoticRadius n k := by
  rw [gsDecodingRadius_eq_floor_sqrt hs, gsAsymptoticRadius_def]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hrad :
      (((k - 1) * n : ℕ) : ℝ) ≤ (((k - 1) * n : ℕ) : ℝ) * (1 + 1 / (s : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 1 + 1 / (s : ℝ) := le_add_of_nonneg_right (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) ((k - 1) * n)]
  have hfl :
      ⌊Real.sqrt (((k - 1) * n : ℕ) : ℝ)⌋ ≤
        ⌊Real.sqrt ((((k - 1) * n : ℕ) : ℝ) * (1 + 1 / (s : ℝ)))⌋ :=
    Int.floor_mono (Real.sqrt_le_sqrt hrad)
  linarith

/-- Once the multiplicity parameter satisfies `(k - 1) * n < s`, the Guruswami–Sudan decoding
radius equals its limiting value `gsAsymptoticRadius n k`. -/
theorem gsDecodingRadius_eq_gsAsymptoticRadius_of_gt {n k s : ℕ} (hs : (k - 1) * n < s) :
    gsDecodingRadius n k s = gsAsymptoticRadius n k := by
  have hs1 : 1 ≤ s := by omega
  set M : ℕ := (k - 1) * n
  set m : ℕ := Nat.floor (Real.sqrt (M : ℝ))
  have hm_le : (m : ℝ) ≤ Real.sqrt (M : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt_lt : Real.sqrt (M : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt (M : ℝ))
  have hM_lt_sq : (M : ℝ) < ((m : ℝ) + 1) ^ 2 := by
    have hsq : Real.sqrt (M : ℝ) ^ 2 < ((m : ℝ) + 1) ^ 2 :=
      pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (Nat.cast_nonneg M)] at hsq
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hM_lt_s : (M : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hs
  have hdiv_lt : (M : ℝ) / (s : ℝ) < 1 := (div_lt_one hs_pos).mpr hM_lt_s
  have hM_nat : M + 1 ≤ (m + 1) ^ 2 := by
    have hcast : ((M : ℝ) : ℝ) < (((m + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact hM_lt_sq
    exact Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hcast)
  have hrad_ge : (m : ℝ) ^ 2 ≤ (M : ℝ) * (1 + 1 / (s : ℝ)) := by
    have hsq : (m : ℝ) ^ 2 ≤ (M : ℝ) := by
      have hpow : (m : ℝ) ^ 2 ≤ Real.sqrt (M : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg M)] at hpow
    have h1 : (1 : ℝ) ≤ 1 + 1 / (s : ℝ) := le_add_of_nonneg_right (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hrad_lt : (M : ℝ) * (1 + 1 / (s : ℝ)) < ((m : ℝ) + 1) ^ 2 := by
    have h1 : (M : ℝ) * (1 + 1 / (s : ℝ)) = (M : ℝ) + (M : ℝ) / (s : ℝ) := by ring
    have h2 : ((M + 1 : ℕ) : ℝ) ≤ (((m + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hM_nat
    push_cast at h2
    linarith
  have hsqrt2_ge : (m : ℝ) ≤ Real.sqrt ((M : ℝ) * (1 + 1 / (s : ℝ))) :=
    Real.le_sqrt_of_sq_le hrad_ge
  have hsqrt2_lt : Real.sqrt ((M : ℝ) * (1 + 1 / (s : ℝ))) < (m : ℝ) + 1 :=
    (Real.sqrt_lt' (by positivity)).mpr hrad_lt
  have hfl1 : ⌊Real.sqrt (M : ℝ)⌋ = (m : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨hm_le, by push_cast; exact hsqrt_lt⟩
  have hfl2 : ⌊Real.sqrt ((M : ℝ) * (1 + 1 / (s : ℝ)))⌋ = (m : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨hsqrt2_ge, by push_cast; exact hsqrt2_lt⟩
  rw [gsDecodingRadius_eq_floor_sqrt hs1, gsAsymptoticRadius_def]
  change (n : ℤ) - 1 - ⌊Real.sqrt ((M : ℝ) * (1 + 1 / (s : ℝ)))⌋ =
    (n : ℤ) - 1 - ⌊Real.sqrt (M : ℝ)⌋
  rw [hfl1, hfl2]

/-- Sufficient rate condition for the Guruswami–Sudan decoding threshold not to exceed the block
length `n`: whenever `1 ≤ n`, `1 ≤ s`, and `(k - 1) * (s + 1) < n * s`, one has
`gsDecodingThreshold n k s ≤ n` (equivalently `0 ≤ gsDecodingRadius n k s`). -/
theorem gsDecodingThreshold_le_of_mul_lt {n k s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hlt : (k - 1) * (s + 1) < n * s) :
    gsDecodingThreshold n k s ≤ n := by
  have hprod : (k - 1) * n * s * (s + 1) < (n * s) ^ 2 := by
    calc (k - 1) * n * s * (s + 1) = (n * s) * ((k - 1) * (s + 1)) := by ring
      _ < (n * s) * (n * s) := Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hn hs)
      _ = (n * s) ^ 2 := by ring
  have hsqrt : Real.sqrt (((k - 1) * n * s * (s + 1) : ℕ) : ℝ) < ((n * s : ℕ) : ℝ) := by
    refine (Real.sqrt_lt' (Nat.cast_pos.mpr (Nat.mul_pos hn hs))).mpr ?_
    exact_mod_cast hprod
  have hfloor : gsWeightBound n k s < n * s := by
    rw [gsWeightBound_def]
    exact (Nat.floor_lt (Real.sqrt_nonneg _)).mpr hsqrt
  have hdiv : gsWeightBound n k s / s < n :=
    (Nat.div_lt_iff_lt_mul hs).mpr (by simpa [mul_comm] using hfloor)
  rw [gsDecodingThreshold_def]
  omega

end Parameters

/-! ### 2. Bivariate weighted degree and monomial count inequality -/

section BivariateDegree

/-- The `F`-submodule `bivarWeightedDegreeLE F w c ≤ F[X][Y]` of bivariate polynomials
$Q(X, Y) = \sum_j q_j(X) Y^j$ of `(1, w)`-weighted degree at most `c`, defined by requiring
$\deg q_j < c + 1 - w j$ for every `j : ℕ`. -/
def bivarWeightedDegreeLE (F : Type*) [Semiring F] (w c : ℕ) : Submodule F F[X][Y] where
  carrier := {Q : F[X][Y] | ∀ j : ℕ, (Q.coeff j).degree < (c + 1 - w * j : ℕ)}
  zero_mem' j := by simp
  add_mem' {P Q} hP hQ j := by
    rw [Polynomial.coeff_add]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (hP j) (hQ j))
  smul_mem' a {Q} hQ j := by
    rw [AddMonoidAlgebra.coeff_smul_apply]
    exact (Polynomial.degree_smul_le a (Q.coeff j)).trans_lt (hQ j)

/-- Definitional expansion of `TauCeti.bivarWeightedDegreeLE`. -/
theorem bivarWeightedDegreeLE_def (F : Type*) [Semiring F] (w c : ℕ) :
    (bivarWeightedDegreeLE F w c : Set F[X][Y]) =
      {Q : F[X][Y] | ∀ j : ℕ, (Q.coeff j).degree < (c + 1 - w * j : ℕ)} := (rfl)

/-- Membership in `bivarWeightedDegreeLE F w c` holds if and only if every `Y^j`-coefficient has
`X`-degree strictly less than `c + 1 - w * j`. -/
theorem mem_bivarWeightedDegreeLE {F : Type*} [Semiring F] {w c : ℕ} {Q : F[X][Y]} :
    Q ∈ bivarWeightedDegreeLE F w c ↔
      ∀ j : ℕ, (Q.coeff j).degree < (c + 1 - w * j : ℕ) := Iff.rfl

/-- For `1 ≤ w` and `Q ∈ bivarWeightedDegreeLE F w c`, all `Y^j`-coefficients with `c / w < j`
vanish identically. -/
theorem coeff_eq_zero_of_mem_bivarWeightedDegreeLE {F : Type*} [Semiring F] {w c j : ℕ}
    (hw : 1 ≤ w) {Q : F[X][Y]} (hQ : Q ∈ bivarWeightedDegreeLE F w c) (hj : c / w < j) :
    Q.coeff j = 0 := by
  have h1 : c < w * (c / w + 1) := Nat.lt_mul_div_succ c hw
  have h2 : w * (c / w + 1) ≤ w * j := Nat.mul_le_mul_left w hj
  have hsub : c + 1 - w * j = 0 := by omega
  have hdeg := hQ j
  rw [hsub, Nat.cast_zero] at hdeg
  exact Polynomial.degree_eq_bot.mp (by
    cases hd : (Q.coeff j).degree with
    | bot => rfl
    | coe d =>
      rw [hd] at hdeg
      exact absurd hdeg (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))

/-- For `1 ≤ w`, every `Q ∈ bivarWeightedDegreeLE F w c` has `Y`-degree `Q.natDegree ≤ c / w`. -/
theorem natDegree_le_of_mem_bivarWeightedDegreeLE {F : Type*} [Semiring F] {w c : ℕ}
    (hw : 1 ≤ w) {Q : F[X][Y]} (hQ : Q ∈ bivarWeightedDegreeLE F w c) :
    Q.natDegree ≤ c / w :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦
    coeff_eq_zero_of_mem_bivarWeightedDegreeLE hw hQ hj

private lemma coeff_sum_fin_monomial {R : Type*} [Semiring R] (n : ℕ) (g : Fin n → R) (m : ℕ) :
    (∑ j : Fin n, Polynomial.monomial j.val (g j)).coeff m =
      if hm : m < n then g ⟨m, hm⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hm
  · rw [Finset.sum_eq_single_of_mem ⟨m, hm⟩ (Finset.mem_univ _)]
    · simp
    · intro j _ hne
      have hj : j.val ≠ m := fun h ↦ hne (Fin.ext h)
      simp [hj]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : j.val ≠ m := fun h ↦ hm (h ▸ j.isLt)
    simp [hj]

/-- When `1 ≤ w`, `bivarWeightedDegreeLE F w c` is canonically `F`-linearly isomorphic to the
coordinate space `((j : Fin (c / w + 1)) × Fin (c + 1 - w * j.1)) → F` indexed by `(1, w)`-bounded
monomial exponents `(j, u)`. -/
def bivarWeightedDegreeLEEquiv (F : Type*) [Semiring F] {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    bivarWeightedDegreeLE F w c ≃ₗ[F]
      ((j : Fin (c / w + 1)) × Fin (c + 1 - w * j.val) → F) where
  toFun Q idx := (Q.val.coeff idx.1.val).coeff idx.2.val
  invFun f :=
    ⟨∑ j : Fin (c / w + 1),
        Polynomial.monomial j.val
          (∑ u : Fin (c + 1 - w * j.val), Polynomial.monomial u.val (f ⟨j, u⟩)),
      by
        intro j'
        rw [coeff_sum_fin_monomial]
        split_ifs with hj'
        · rw [← Polynomial.mem_degreeLT]
          refine Submodule.sum_mem _ fun u _ ↦ ?_
          exact Polynomial.monomial_coe_mem_degreeLT u (f ⟨⟨j', hj'⟩, u⟩)
        · have h1 : c < w * (c / w + 1) := Nat.lt_mul_div_succ c hw
          have h2 : w * (c / w + 1) ≤ w * j' := Nat.mul_le_mul_left w (by omega)
          have hsub : c + 1 - w * j' = 0 := by omega
          simp [hsub]⟩
  map_add' P Q := by
    ext ⟨j, u⟩
    simp
  map_smul' a Q := by
    ext ⟨j, u⟩
    simp
  left_inv := fun ⟨Q, hQ⟩ ↦ by
    ext j' u'
    simp only [coeff_sum_fin_monomial]
    split_ifs with hj'
    · rw [coeff_sum_fin_monomial]
      split_ifs with hu'
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_degree_lt
          ((hQ j').trans_le (Nat.cast_le.mpr (by omega)))).symm
    · rw [coeff_eq_zero_of_mem_bivarWeightedDegreeLE hw hQ (by omega)]
  right_inv f := by
    ext ⟨j, u⟩
    simp only [coeff_sum_fin_monomial, j.isLt, u.isLt, ↓reduceDIte]

/-- When `1 ≤ w`, `bivarWeightedDegreeLE F w c` is a finite `F`-module. -/
theorem finite_bivarWeightedDegreeLE (F : Type*) [Semiring F] {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    Module.Finite F (bivarWeightedDegreeLE F w c) :=
  Module.Finite.equiv (bivarWeightedDegreeLEEquiv F hw c).symm

/-- When `1 ≤ w` and `F` satisfies `StrongRankCondition` (in particular for any field `F`), the
dimension of `bivarWeightedDegreeLE F w c` equals
$\sum_{j = 0}^{\lfloor c / w \rfloor} (c + 1 - w j)$. -/
theorem finrank_bivarWeightedDegreeLE (F : Type*) [Ring F] [StrongRankCondition F]
    {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    Module.finrank F (bivarWeightedDegreeLE F w c) =
      ∑ j ∈ Finset.range (c / w + 1), (c + 1 - w * j) := by
  rw [(bivarWeightedDegreeLEEquiv F hw c).finrank_eq, Module.finrank_pi, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ c + 1 - w * k) (c / w + 1)

private lemma two_mul_sum_arithmetic_int (c w : ℕ) :
    ∀ M : ℕ,
      2 * ∑ j ∈ Finset.range (M + 1), ((c : ℤ) + 1 - (w : ℤ) * (j : ℤ)) =
        ((M : ℤ) + 1) * (2 * (c : ℤ) + 2 - (w : ℤ) * (M : ℤ))
  | 0 => by simp; ring
  | M + 1 => by
    rw [Finset.sum_range_succ, mul_add, two_mul_sum_arithmetic_int c w M]
    push_cast
    ring

/-- **Guruswami–Sudan monomial count inequality**: for `1 ≤ w`, `1 ≤ n`, `1 ≤ s`, and
$c = \lfloor \sqrt{w n s (s + 1)} \rfloor$, the dimension $\sum_{j = 0}^{\lfloor c / w \rfloor}
(c + 1 - w j)$ of `bivarWeightedDegreeLE F w c` strictly exceeds the number $n \binom{s + 1}{2}$
of homogeneous linear interpolation constraints. -/
theorem gs_monomial_count_gt {w n s : ℕ} (hw : 1 ≤ w) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    n * (s * (s + 1) / 2) <
      ∑ j ∈ Finset.range (Nat.floor (Real.sqrt ((w * n * s * (s + 1) : ℕ) : ℝ)) / w + 1),
        (Nat.floor (Real.sqrt ((w * n * s * (s + 1) : ℕ) : ℝ)) + 1 - w * j) := by
  have _ := hn
  have _ := hs
  set c : ℕ := Nat.floor (Real.sqrt ((w * n * s * (s + 1) : ℕ) : ℝ))
  set S : ℕ := ∑ j ∈ Finset.range (c / w + 1), (c + 1 - w * j)
  set q₀ : ℕ := c / w
  set r₀ : ℕ := c % w
  have hw_pos : 0 < w := hw
  have hdiv : w * q₀ + r₀ = c := Nat.div_add_mod c w
  have hmod : r₀ < w := Nat.mod_lt c hw_pos
  have hsum_cast :
      (S : ℤ) = ∑ j ∈ Finset.range (q₀ + 1), ((c : ℤ) + 1 - (w : ℤ) * (j : ℤ)) := by
    simp only [S, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ q₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hwj_le : w * j ≤ c := (Nat.mul_le_mul_left w hj_le).trans (hdiv ▸ Nat.le_add_right _ _)
    omega
  have h2S : 2 * (S : ℤ) = ((q₀ : ℤ) + 1) * (2 * (c : ℤ) + 2 - (w : ℤ) * (q₀ : ℤ)) := by
    rw [hsum_cast, two_mul_sum_arithmetic_int]
  have hw2S :
      (w : ℤ) * (2 * (S : ℤ)) =
        ((c : ℤ) + 1) ^ 2 + ((c : ℤ) + 1) * (w : ℤ) +
          ((r₀ : ℤ) + 1) * ((w : ℤ) - 1 - (r₀ : ℤ)) := by
    have hdiv_z : (w : ℤ) * (q₀ : ℤ) = (c : ℤ) - (r₀ : ℤ) := by omega
    calc (w : ℤ) * (2 * (S : ℤ))
        = ((w : ℤ) * (q₀ : ℤ) + (w : ℤ)) * (2 * (c : ℤ) + 2 - (w : ℤ) * (q₀ : ℤ)) := by
            rw [h2S]; ring
      _ = ((c : ℤ) - (r₀ : ℤ) + (w : ℤ)) * (2 * (c : ℤ) + 2 - ((c : ℤ) - (r₀ : ℤ))) := by
            rw [hdiv_z]
      _ = ((c : ℤ) + 1) ^ 2 + ((c : ℤ) + 1) * (w : ℤ) +
            ((r₀ : ℤ) + 1) * ((w : ℤ) - 1 - (r₀ : ℤ)) := by ring
  have hrem_nonneg : 0 ≤ ((r₀ : ℤ) + 1) * ((w : ℤ) - 1 - (r₀ : ℤ)) := by
    have h1 : (0 : ℤ) ≤ (r₀ : ℤ) + 1 := by positivity
    have h2 : (0 : ℤ) ≤ (w : ℤ) - 1 - (r₀ : ℤ) := by omega
    exact mul_nonneg h1 h2
  have hcw_nonneg : 0 ≤ ((c : ℤ) + 1) * (w : ℤ) := by positivity
  have hsq_le : ((c : ℤ) + 1) ^ 2 ≤ (w : ℤ) * (2 * (S : ℤ)) := by linarith
  have hsqrt_lt : Real.sqrt ((w * n * s * (s + 1) : ℕ) : ℝ) < (c : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hrad_lt : ((w * n * s * (s + 1) : ℕ) : ℝ) < ((c : ℝ) + 1) ^ 2 := by
    have hsq : Real.sqrt ((w * n * s * (s + 1) : ℕ) : ℝ) ^ 2 < ((c : ℝ) + 1) ^ 2 :=
      pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  have hrad_lt_z : ((w * n * s * (s + 1) : ℕ) : ℤ) < ((c : ℤ) + 1) ^ 2 := by
    exact_mod_cast hrad_lt
  have hlt_w : (w : ℤ) * ((n : ℤ) * ((s : ℤ) * ((s : ℤ) + 1))) < (w : ℤ) * (2 * (S : ℤ)) := by
    push_cast at hrad_lt_z
    linarith
  have hlt_z : (n : ℤ) * ((s : ℤ) * ((s : ℤ) + 1)) < 2 * (S : ℤ) :=
    lt_of_mul_lt_mul_left hlt_w (Nat.cast_nonneg w)
  have hlt_nat : n * (s * (s + 1)) < 2 * S := by exact_mod_cast hlt_z
  have hdiv2 : 2 * (s * (s + 1) / 2) ≤ s * (s + 1) := Nat.mul_div_le (s * (s + 1)) 2
  have hmul_div2 : 2 * (n * (s * (s + 1) / 2)) ≤ n * (s * (s + 1)) := by
    calc 2 * (n * (s * (s + 1) / 2)) = n * (2 * (s * (s + 1) / 2)) := by ring
      _ ≤ n * (s * (s + 1)) := Nat.mul_le_mul_left n hdiv2
  omega

end BivariateDegree

/-! ### 3. Bivariate Taylor shift, multiplicity, interpolation, and root bounds -/

section BivariateShiftAndMultiplicity

/-- The `F`-algebra automorphism `bivarShiftAlgEquiv F α β : F[X][Y] ≃ₐ[F] F[X][Y]` sending
$Q(X, Y)$ to $Q(X + \alpha, Y + \beta)$, constructed by composing coefficient-wise translation
$X \mapsto X + \alpha$ with outer translation $Y \mapsto Y + \beta$. -/
def bivarShiftAlgEquiv (F : Type*) [CommRing F] (α β : F) : F[X][Y] ≃ₐ[F] F[X][Y] :=
  (Polynomial.mapAlgEquiv (Polynomial.taylorEquiv α)).trans
    ((Polynomial.taylorEquiv (Polynomial.C β)).restrictScalars F)

/-- Definitional expansion of `TauCeti.bivarShiftAlgEquiv`. -/
theorem bivarShiftAlgEquiv_def (F : Type*) [CommRing F] (α β : F) :
    bivarShiftAlgEquiv F α β =
      (Polynomial.mapAlgEquiv (Polynomial.taylorEquiv α)).trans
        ((Polynomial.taylorEquiv (Polynomial.C β)).restrictScalars F) := (rfl)

/-- Evaluating `bivarShiftAlgEquiv F α β` on `Q` applies `taylor (C β)` after coefficient-wise
`taylor α`. -/
@[simp]
theorem bivarShiftAlgEquiv_apply {F : Type*} [CommRing F] (α β : F) (Q : F[X][Y]) :
    bivarShiftAlgEquiv F α β Q =
      Polynomial.taylor (Polynomial.C β) (Q.map (Polynomial.taylorAlgHom α).toRingHom) := by
  rw [bivarShiftAlgEquiv_def, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    Polynomial.coe_mapAlgEquiv]
  rfl

/-- Action of `bivarShiftAlgEquiv F α β` on a polynomial `C p` independent of `Y`. -/
theorem bivarShiftAlgEquiv_C {F : Type*} [CommRing F] (α β : F) (p : F[X]) :
    bivarShiftAlgEquiv F α β (Polynomial.C p) =
      Polynomial.C (p.comp (Polynomial.X + Polynomial.C α)) := by
  rw [bivarShiftAlgEquiv_apply, Polynomial.map_C, Polynomial.taylor_C]
  rfl

/-- Action of `bivarShiftAlgEquiv F α β` on the outer indeterminate `Y`. -/
theorem bivarShiftAlgEquiv_Y {F : Type*} [CommRing F] (α β : F) :
    bivarShiftAlgEquiv F α β Y = Y + Polynomial.C (Polynomial.C β) := by
  rw [bivarShiftAlgEquiv_apply, Polynomial.map_X, Polynomial.taylor_X]

/-- The inverse of `bivarShiftAlgEquiv F α β` is `bivarShiftAlgEquiv F (-α) (-β)`. -/
@[simp]
theorem bivarShiftAlgEquiv_symm {F : Type*} [CommRing F] (α β : F) :
    (bivarShiftAlgEquiv F α β).symm = bivarShiftAlgEquiv F (-α) (-β) := by
  refine AlgEquiv.ext fun Q ↦ ?_
  rw [AlgEquiv.symm_apply_eq, bivarShiftAlgEquiv_apply, bivarShiftAlgEquiv_apply]
  have h1 :
      (Polynomial.taylor (Polynomial.C (-β)) (Q.map (Polynomial.taylorAlgHom (-α)).toRingHom)).map
          (Polynomial.taylorAlgHom α).toRingHom =
        Polynomial.taylor (Polynomial.C (-β)) Q := by
    rw [Polynomial.map_taylor, Polynomial.map_map]
    have hcomp :
        (Polynomial.taylorAlgHom α).toRingHom.comp (Polynomial.taylorAlgHom (-α)).toRingHom =
          RingHom.id F[X] := by
      refine RingHom.ext fun p ↦ ?_
      simp [Polynomial.taylor_taylor]
    have hconst :
        (Polynomial.taylorAlgHom α).toRingHom (Polynomial.C (-β)) = Polynomial.C (-β) := by
      simp
    rw [hcomp, Polynomial.map_id, hconst]
  rw [h1, Polynomial.taylor_taylor, ← Polynomial.C_add, add_neg_cancel, Polynomial.C_0,
    Polynomial.taylor_zero]

/-- Evaluating the shifted bivariate polynomial `bivarShiftAlgEquiv F α β Q` at
`g(X + α) - β` equals `(Q(X, g(X)))(X + α)`. -/
theorem eval_bivarShiftAlgEquiv {F : Type*} [CommRing F] (α β : F) (Q : F[X][Y]) (g : F[X]) :
    (bivarShiftAlgEquiv F α β Q).eval (g.comp (Polynomial.X + Polynomial.C α) - Polynomial.C β) =
      (Q.eval g).comp (Polynomial.X + Polynomial.C α) := by
  rw [bivarShiftAlgEquiv_apply, Polynomial.taylor_eval_sub, Polynomial.eval_map]
  change Q.eval₂ (Polynomial.taylorAlgHom α).toRingHom (Polynomial.taylor α g) =
    Polynomial.taylor α (Q.eval g)
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [Polynomial.eval₂_add, Polynomial.eval_add, map_add, h₁, h₂]
  | monomial n a =>
    simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial, Polynomial.taylor_apply,
      Polynomial.mul_comp, Polynomial.pow_comp]

/-- A bivariate polynomial `Q : F[X][Y]` vanishes at `(α, β)` with Hasse multiplicity at least
`s` if every `(X^u Y^v)`-coefficient of `bivarShiftAlgEquiv F α β Q` with `u + v < s` vanishes. -/
def HasBivarMultiplicityAt {F : Type*} [CommRing F] (Q : F[X][Y]) (α β : F) (s : ℕ) : Prop :=
  ∀ u v : ℕ, u + v < s → ((bivarShiftAlgEquiv F α β Q).coeff v).coeff u = 0

/-- Definitional expansion of `TauCeti.HasBivarMultiplicityAt`. -/
theorem hasBivarMultiplicityAt_def {F : Type*} [CommRing F] (Q : F[X][Y]) (α β : F) (s : ℕ) :
    HasBivarMultiplicityAt Q α β s ↔
      ∀ u v : ℕ, u + v < s → ((bivarShiftAlgEquiv F α β Q).coeff v).coeff u = 0 := Iff.rfl

/-- If `Q : F[X][Y]` has multiplicity at least `s` at `(α, β)` and `g : F[X]` passes through
`(α, β)` (`g.eval α = β`), then `(X - C α) ^ s` divides `Q.eval g` in `F[X]`. -/
theorem pow_X_sub_C_dvd_eval_of_hasBivarMultiplicityAt {F : Type*} [CommRing F]
    {Q : F[X][Y]} {α β : F} {s : ℕ} (hmult : HasBivarMultiplicityAt Q α β s)
    {g : F[X]} (hg : g.eval α = β) :
    (Polynomial.X - Polynomial.C α) ^ s ∣ Q.eval g := by
  let Qs : F[X][Y] := bivarShiftAlgEquiv F α β Q
  let h : F[X] := g.comp (Polynomial.X + Polynomial.C α) - Polynomial.C β
  have hh0 : h.coeff 0 = 0 := by
    change (Polynomial.taylor α g - Polynomial.C β).coeff 0 = 0
    rw [Polynomial.coeff_sub, Polynomial.taylor_coeff_zero, Polynomial.coeff_C_zero, hg, sub_self]
  have hXdvd : Polynomial.X ∣ h := Polynomial.X_dvd_iff.mpr hh0
  have hXs_dvd_eval : Polynomial.X ^ s ∣ Qs.eval h := by
    rw [Polynomial.eval_eq_sum_range' (n := Qs.natDegree + 1) (Nat.lt_succ_self _)]
    refine Finset.dvd_sum fun j _ ↦ ?_
    by_cases hjs : s ≤ j
    · exact dvd_mul_of_dvd_right
        ((pow_dvd_pow Polynomial.X hjs).trans (pow_dvd_pow_of_dvd hXdvd j)) _
    · push Not at hjs
      have hcoeff_dvd : Polynomial.X ^ (s - j) ∣ Qs.coeff j := by
        rw [Polynomial.X_pow_dvd_iff]
        intro u hu
        exact hmult u j (by omega)
      have hpow_dvd : Polynomial.X ^ j ∣ h ^ j := pow_dvd_pow_of_dvd hXdvd j
      have hmul := mul_dvd_mul hcoeff_dvd hpow_dvd
      rwa [← pow_add, Nat.sub_add_cancel hjs.le] at hmul
  rw [eval_bivarShiftAlgEquiv] at hXs_dvd_eval
  have happly := map_dvd (Polynomial.taylorAlgHom (-α)).toRingHom hXs_dvd_eval
  have hlhs :
      (Polynomial.taylorAlgHom (-α)).toRingHom (Polynomial.X ^ s) =
        (Polynomial.X - Polynomial.C α) ^ s := by
    simp [sub_eq_add_neg]
  have hrhs :
      (Polynomial.taylorAlgHom (-α)).toRingHom ((Q.eval g).comp (Polynomial.X + Polynomial.C α)) =
        Q.eval g := by
    change Polynomial.taylor (-α) (Polynomial.taylor α (Q.eval g)) = Q.eval g
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  rwa [hlhs, hrhs] at happly

private lemma card_filter_lt_fin_prod (s : ℕ) :
    (Finset.univ.filter fun uv : Fin s × Fin s ↦ uv.1.val + uv.2.val < s).card =
      s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    let S₁ : Finset (Fin (s + 1) × Fin (s + 1)) :=
      Finset.univ.filter fun uv ↦ uv.1.val + uv.2.val < s + 1
    let A : Finset (Fin (s + 1) × Fin (s + 1)) :=
      Finset.univ.filter fun uv ↦ uv.1.val + uv.2.val < s
    let B : Finset (Fin (s + 1) × Fin (s + 1)) :=
      Finset.univ.filter fun uv ↦ uv.1.val + uv.2.val = s
    have hunion : S₁ = A ∪ B := by
      ext uv
      simp only [S₁, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro uv hA hB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      omega
    have hA_card :
        A.card = (Finset.univ.filter fun uv : Fin s × Fin s ↦ uv.1.val + uv.2.val < s).card := by
      refine Finset.card_bij (fun uv huv ↦
        (⟨uv.1.val, by simp only [A, Finset.mem_filter] at huv; omega⟩,
         ⟨uv.2.val, by simp only [A, Finset.mem_filter] at huv; omega⟩)) ?_ ?_ ?_
      · intro uv huv
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        exact huv
      · intro uv₁ _ uv₂ _ h
        ext
        · exact congrArg (fun p : Fin s × Fin s ↦ p.1.val) h
        · exact congrArg (fun p : Fin s × Fin s ↦ p.2.val) h
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
        refine ⟨(uv.1.castSucc, uv.2.castSucc), ?_, by ext <;> rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact huv
    have hB_card : B.card = s + 1 := by
      refine (Finset.card_bij (fun uv _ ↦ uv.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
      · intro uv₁ huv₁ uv₂ huv₂ h1
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at huv₁ huv₂
        ext
        · exact congrArg Fin.val h1
        · have : uv₁.1.val = uv₂.1.val := congrArg Fin.val h1
          omega
      · intro u _
        refine ⟨(u, ⟨s - u.val, by omega⟩), ?_, rfl⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    change S₁.card = _
    rw [hunion, Finset.card_union_of_disjoint hdisj, hA_card, ih, hB_card]
    have hstep : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
    omega

/-- **Existence of a nonzero Guruswami–Sudan interpolating polynomial**: for any field `F`,
`2 ≤ k`, `1 ≤ n`, `1 ≤ s`, and nodes `(α i, β i)`, there exists a nonzero polynomial
`Q ∈ bivarWeightedDegreeLE F (k - 1) (gsWeightBound n k s)` vanishing at every `(α i, β i)` with
multiplicity at least `s`. -/
theorem exists_bivar_interpolant {F : Type*} [Field F] {n k s : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s) (α β : Fin n → F) :
    ∃ Q ∈ bivarWeightedDegreeLE F (k - 1) (gsWeightBound n k s),
      Q ≠ 0 ∧ ∀ i : Fin n, HasBivarMultiplicityAt Q (α i) (β i) s := by
  have hw : 1 ≤ k - 1 := by omega
  set c : ℕ := gsWeightBound n k s
  let SubIdx := {uv : Fin s × Fin s // uv.1.val + uv.2.val < s}
  let Idx := Fin n × SubIdx
  let Φ : bivarWeightedDegreeLE F (k - 1) c →ₗ[F] (Idx → F) :=
    { toFun := fun Q idx ↦
        ((bivarShiftAlgEquiv F (α idx.1)
            (β idx.1) Q.val).coeff idx.2.val.2.val).coeff idx.2.val.1.val
      map_add' := fun P Q ↦ by ext idx; simp
      map_smul' := fun a Q ↦ by ext idx; simp }
  have hfin_dom : Module.Finite F (bivarWeightedDegreeLE F (k - 1) c) :=
    finite_bivarWeightedDegreeLE F hw c
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange_le : Module.finrank F (LinearMap.range Φ) ≤ Module.finrank F (Idx → F) :=
    Submodule.finrank_le _
  have hidx_card : Fintype.card Idx = n * (s * (s + 1) / 2) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype]
    exact card_filter_lt_fin_prod s
  have hcod_finrank : Module.finrank F (Idx → F) = n * (s * (s + 1) / 2) := by
    rw [Module.finrank_pi, hidx_card]
  have hdom_finrank :
      Module.finrank F (bivarWeightedDegreeLE F (k - 1) c) =
        ∑ j ∈ Finset.range (c / (k - 1) + 1), (c + 1 - (k - 1) * j) :=
    finrank_bivarWeightedDegreeLE F hw c
  have hgt :
      n * (s * (s + 1) / 2) <
        ∑ j ∈ Finset.range (c / (k - 1) + 1), (c + 1 - (k - 1) * j) :=
    gs_monomial_count_gt hw hn hs
  have hker_pos : 0 < Module.finrank F (LinearMap.ker Φ) := by omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨⟨Q, hQ_deg⟩, hQ_ker, hQ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨Q, hQ_deg, fun hQ0 ↦ hQ_ne (Subtype.ext hQ0), fun i u v huv ↦ ?_⟩
  have hu : u < s := by omega
  have hv : v < s := by omega
  have h0 := congrFun (LinearMap.mem_ker.mp hQ_ker) (i, ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩)
  exact h0

/-- For `1 ≤ k`, `Q ∈ bivarWeightedDegreeLE F (k - 1) c`, and `g ∈ Polynomial.degreeLT F k`, the
univariate specialization `Q.eval g.1` has degree strictly less than `c + 1`. -/
theorem degree_eval_lt_of_mem_bivarWeightedDegreeLE {F : Type*} [CommRing F] {k c : ℕ}
    (hk : 1 ≤ k) {Q : F[X][Y]} (hQ : Q ∈ bivarWeightedDegreeLE F (k - 1) c)
    (g : Polynomial.degreeLT F k) :
    (Q.eval g.val).degree < (c + 1 : ℕ) := by
  obtain ⟨w, rfl⟩ : ∃ w, k = w + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hQ
  rw [Polynomial.eval_eq_sum_range' (n := Q.natDegree + 1) (Nat.lt_succ_self _),
    ← Polynomial.mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Polynomial.mem_degreeLT]
  by_cases hqj : Q.coeff j = 0
  · simp [hqj]
  · have hq_deg : (Q.coeff j).degree < (c + 1 - w * j : ℕ) := hQ j
    have hsub_pos : 0 < c + 1 - w * j := by
      by_contra h0
      have h0' : c + 1 - w * j = 0 := by omega
      rw [h0', Nat.cast_zero] at hq_deg
      exact hqj (Polynomial.degree_eq_bot.mp (by
        cases hd : (Q.coeff j).degree with
        | bot => rfl
        | coe d =>
          rw [hd] at hq_deg
          exact absurd hq_deg (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d)))))
    have hwj_le : w * j ≤ c := by omega
    have hg_deg : g.val.degree ≤ (w : WithBot ℕ) := by
      cases hd : g.val.degree with
      | bot => exact bot_le
      | coe d =>
        have hlt := Polynomial.mem_degreeLT.mp g.property
        rw [hd] at hlt
        have hd_le : d ≤ w := Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
        exact WithBot.coe_le_coe.mpr hd_le
    have hpow_deg : (g.val ^ j).degree ≤ ((w * j : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_pow_le g.val j).trans ?_
      calc j • g.val.degree ≤ j • (w : WithBot ℕ) := nsmul_le_nsmul_right hg_deg j
        _ = ((w * j : ℕ) : WithBot ℕ) := by simp [mul_comm]
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    cases h1 : (Q.coeff j).degree with
    | bot => simp
    | coe d₁ =>
      cases h2 : (g.val ^ j).degree with
      | bot => simp
      | coe d₂ =>
        rw [h1] at hq_deg
        rw [h2] at hpow_deg
        have hd₁ : d₁ < c + 1 - w * j := WithBot.coe_lt_coe.mp hq_deg
        have hd₂ : d₂ ≤ w * j := WithBot.coe_le_coe.mp hpow_deg
        have hsum_lt : d₁ + d₂ < c + 1 := by omega
        exact WithBot.coe_lt_coe.mpr hsum_lt

/-- **Guruswami–Sudan factorization criterion**: if `Q ∈ bivarWeightedDegreeLE F (k - 1) c` has
multiplicity at least `s` at every `(α i, β i)` for an injective locus `α`, and `g` has degree
`< k` with `c < s * |{i | g(α i) = β i}|`, then `Q.eval g = 0` and `(Y - C g) ∣ Q`. -/
theorem dvd_of_bivar_interpolant_of_agree {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {k c s : ℕ} (hk : 1 ≤ k) {Q : F[X][Y]} (hQ : Q ∈ bivarWeightedDegreeLE F (k - 1) c)
    {α β : ι → F} (hmult : ∀ i, HasBivarMultiplicityAt Q (α i) (β i) s)
    (hα : Function.Injective α) (g : Polynomial.degreeLT F k)
    (hcard : c < s * (Finset.univ.filter fun i ↦ g.val.eval (α i) = β i).card) :
    Q.eval g.val = 0 ∧ (Y - Polynomial.C g.val) ∣ Q := by
  let S : Finset ι := Finset.univ.filter fun i ↦ g.val.eval (α i) = β i
  let P : F[X] := ∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ s
  have hP_dvd : P ∣ Q.eval g.val := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun i hi ↦ ?_
    · exact (Polynomial.pairwise_coprime_X_sub_C hα hij).pow
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact pow_X_sub_C_dvd_eval_of_hasBivarMultiplicityAt (hmult i) hi
  have hP_deg : P.natDegree = S.card * s := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (α i)).pow s]
    simp [Polynomial.natDegree_pow]
  have heval0 : Q.eval g.val = 0 := by
    by_contra hne
    have hdeg_le : P.natDegree ≤ (Q.eval g.val).natDegree :=
      Polynomial.natDegree_le_of_dvd hP_dvd hne
    have hdeg_lt : (Q.eval g.val).degree < (c + 1 : ℕ) :=
      degree_eval_lt_of_mem_bivarWeightedDegreeLE hk hQ g
    have hnat_lt : (Q.eval g.val).natDegree < c + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hdeg_lt
    rw [hP_deg, mul_comm] at hdeg_le
    change c < s * S.card at hcard
    omega
  exact ⟨heval0, Polynomial.dvd_iff_isRoot.mpr heval0⟩

/-- **Rational-function root bound**: for `1 ≤ w` and any nonzero `Q ∈ bivarWeightedDegreeLE F w c`
over a field `F`, the set of degree-`< (w + 1)` polynomials `g` such that `(Y - C g) ∣ Q` is
finite of cardinality at most `c / w`. -/
theorem ncard_root_polynomial_degreeLT_le {F : Type*} [Field F] {w c : ℕ} (hw : 1 ≤ w)
    {Q : F[X][Y]} (hQ : Q ∈ bivarWeightedDegreeLE F w c) (hQ0 : Q ≠ 0) :
    {g : Polynomial.degreeLT F (w + 1) | (Y - Polynomial.C g.val) ∣ Q}.Finite ∧
      {g : Polynomial.degreeLT F (w + 1) | (Y - Polynomial.C g.val) ∣ Q}.ncard ≤ c / w := by
  classical
  let ιK : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  let QK : Polynomial (RatFunc F) := Q.map ιK
  have hιK_inj : Function.Injective ιK := RatFunc.algebraMap_injective F
  have hQK0 : QK ≠ 0 := (Polynomial.map_ne_zero_iff hιK_inj).mpr hQ0
  let ψ : Polynomial.degreeLT F (w + 1) → RatFunc F := fun g ↦ ιK g.val
  have hψ_inj : Function.Injective ψ := hιK_inj.comp Subtype.val_injective
  let S : Set (Polynomial.degreeLT F (w + 1)) := {g | (Y - Polynomial.C g.val) ∣ Q}
  have himg_sub : ψ '' S ⊆ (QK.roots.toFinset : Set (RatFunc F)) := by
    rintro _ ⟨g, hg, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQK0,
      ← Polynomial.dvd_iff_isRoot]
    have hdvd := map_dvd (Polynomial.mapRingHom ιK) hg
    simpa [QK, ψ] using hdvd
  have himg_fin : (ψ '' S).Finite := (QK.roots.toFinset.finite_toSet).subset himg_sub
  have hS_fin : S.Finite := himg_fin.of_finite_image hψ_inj.injOn
  refine ⟨hS_fin, ?_⟩
  calc S.ncard = (ψ '' S).ncard := (Set.ncard_image_of_injective S hψ_inj).symm
    _ ≤ (QK.roots.toFinset : Set (RatFunc F)).ncard :=
        Set.ncard_le_ncard himg_sub QK.roots.toFinset.finite_toSet
    _ = QK.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card QK.roots := Multiset.toFinset_card_le _
    _ ≤ QK.natDegree := Polynomial.card_roots' QK
    _ = Q.natDegree := Polynomial.natDegree_map_eq_of_injective hιK_inj Q
    _ ≤ c / w := natDegree_le_of_mem_bivarWeightedDegreeLE hw hQ

end BivariateShiftAndMultiplicity

/-! ### 4. Guruswami–Sudan list decoder and list-size bounds -/

section ListDecoder

/-- Chosen nonzero Guruswami–Sudan interpolating polynomial `Q ∈ bivarWeightedDegreeLE F (k - 1)
(gsWeightBound n k s)` for nodes `(α i, (v i)⁻¹ * y i)`. -/
noncomputable def gsInterpolant {F : Type*} [Field F] {n k s : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s) (α : Fin n → F) (v : Fin n → Fˣ)
    (y : Fin n → F) : F[X][Y] :=
  Classical.choose (exists_bivar_interpolant hk hn hs α fun i ↦ (v i : F)⁻¹ * y i)

/-- Specification of `TauCeti.gsInterpolant`: weighted degree bound, nonvanishing, and
multiplicity `s` at every node `(α i, (v i)⁻¹ * y i)`. -/
theorem gsInterpolant_spec {F : Type*} [Field F] {n k s : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s) (α : Fin n → F) (v : Fin n → Fˣ)
    (y : Fin n → F) :
    gsInterpolant hk hn hs α v y ∈ bivarWeightedDegreeLE F (k - 1) (gsWeightBound n k s) ∧
      gsInterpolant hk hn hs α v y ≠ 0 ∧
      ∀ i : Fin n, HasBivarMultiplicityAt (gsInterpolant hk hn hs α v y)
        (α i) ((v i : F)⁻¹ * y i) s :=
  Classical.choose_spec (exists_bivar_interpolant hk hn hs α fun i ↦ (v i : F)⁻¹ * y i)

/-- The **Guruswami–Sudan list decoder** `gsListDecode α v k s y` returning the finite set of all
message polynomials `g ∈ Polynomial.degreeLT F k` whose GRS encoding `grsEvalLinearMap α v k g`
lies within Hamming distance `n - gsDecodingThreshold n k s` (equivalently `gsDecodingRadius n k s`
in `ℤ`) of the received word `y`. -/
noncomputable def gsListDecode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (v : Fin n → Fˣ) (k s : ℕ) (y : Fin n → F) :
    Finset (Polynomial.degreeLT F k) := by
  classical
  by_cases h : 1 ≤ s ∧ gsDecodingThreshold n k s ≤ n
  · rcases h with ⟨hs, ht⟩
    match k with
    | 0 =>
      exact ({0} : Finset (Polynomial.degreeLT F 0)).filter fun g ↦
        hammingDist y (grsEvalLinearMap α v 0 g) ≤ n - gsDecodingThreshold n 0 s
    | 1 =>
      exact ({0} ∪ Finset.univ.image fun i : Fin n ↦
          ⟨Polynomial.C ((v i : F)⁻¹ * y i),
            Polynomial.mem_degreeLT.mpr
              (Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr Nat.one_pos))⟩).filter
        fun g ↦ hammingDist y (grsEvalLinearMap α v 1 g) ≤ n - gsDecodingThreshold n 1 s
    | k' + 2 =>
      have hk : 2 ≤ k' + 2 := by omega
      have hn : 1 ≤ n := by
        rw [gsDecodingThreshold_def] at ht
        exact (Nat.le_add_left 1 _).trans ht
      let Q := gsInterpolant hk hn hs α v y
      have hQ := gsInterpolant_spec hk hn hs α v y
      have hfin : {g : Polynomial.degreeLT F (k' + 2) | (Y - Polynomial.C g.val) ∣ Q}.Finite :=
        (ncard_root_polynomial_degreeLT_le (w := k' + 1) (by omega) hQ.1 hQ.2.1).1
      exact hfin.toFinset.filter fun g ↦
        hammingDist y (grsEvalLinearMap α v (k' + 2) g) ≤ n - gsDecodingThreshold n (k' + 2) s
  · exact ∅

/-- Definitional expansion of `TauCeti.gsListDecode`. -/
theorem gsListDecode_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (v : Fin n → Fˣ) (k s : ℕ) (y : Fin n → F) :
    gsListDecode α v k s y =
      (by
        classical
        by_cases h : 1 ≤ s ∧ gsDecodingThreshold n k s ≤ n
        · rcases h with ⟨hs, ht⟩
          match k with
          | 0 =>
            exact ({0} : Finset (Polynomial.degreeLT F 0)).filter fun g ↦
              hammingDist y (grsEvalLinearMap α v 0 g) ≤ n - gsDecodingThreshold n 0 s
          | 1 =>
            exact ({0} ∪ Finset.univ.image fun i : Fin n ↦
                ⟨Polynomial.C ((v i : F)⁻¹ * y i),
                  Polynomial.mem_degreeLT.mpr
                    (Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr Nat.one_pos))⟩).filter
              fun g ↦ hammingDist y (grsEvalLinearMap α v 1 g) ≤ n - gsDecodingThreshold n 1 s
          | k' + 2 =>
            have hk : 2 ≤ k' + 2 := by omega
            have hn : 1 ≤ n := by
              rw [gsDecodingThreshold_def] at ht
              exact (Nat.le_add_left 1 _).trans ht
            let Q := gsInterpolant hk hn hs α v y
            have hQ := gsInterpolant_spec hk hn hs α v y
            have hfin : {g : Polynomial.degreeLT F (k' +
                2) | (Y - Polynomial.C g.val) ∣ Q}.Finite :=
              (ncard_root_polynomial_degreeLT_le (w := k' + 1) (by omega) hQ.1 hQ.2.1).1
            exact hfin.toFinset.filter fun g ↦
              hammingDist y (grsEvalLinearMap α v (k' + 2) g) ≤ n - gsDecodingThreshold n (k' + 2) s
        · exact ∅) := (rfl)

/-- **Guruswami–Sudan list-decoding correctness (`ℕ`-radius form)**: when `α` is injective,
`1 ≤ s`, and `gsDecodingThreshold n k s ≤ n`, `g ∈ gsListDecode α v k s y` holds if and only if
`hammingDist y (grsEvalLinearMap α v k g) ≤ n - gsDecodingThreshold n k s`. -/
theorem mem_gsListDecode_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ) {k s : ℕ}
    (hs : 1 ≤ s) (ht : gsDecodingThreshold n k s ≤ n)
    (y : Fin n → F) (g : Polynomial.degreeLT F k) :
    g ∈ gsListDecode α v k s y ↔
      hammingDist y (grsEvalLinearMap α v k g) ≤ n - gsDecodingThreshold n k s := by
  classical
  rw [gsListDecode_def]
  split_ifs with h
  · cases k with
    | zero =>
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_right_iff_imp]
      intro _
      ext1
      have hdeg := Polynomial.mem_degreeLT.mp g.property
      rw [Nat.cast_zero] at hdeg
      exact Polynomial.degree_eq_bot.mp (by
        cases hd : g.val.degree with
        | bot => rfl
        | coe d =>
          rw [hd] at hdeg
          exact absurd hdeg (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
    | succ k₁ =>
      cases k₁ with
      | zero =>
        change gsDecodingThreshold n 1 s ≤ n at ht
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hdist
        have hwb : gsWeightBound n 1 s = 0 := by simp [gsWeightBound_def]
        have hth : gsDecodingThreshold n 1 s = 1 := by simp [gsDecodingThreshold_def, hwb]
        let A : Finset (Fin n) := Finset.univ.filter fun i ↦ y i = grsEvalLinearMap α v 1 g i
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun i ↦ y i = grsEvalLinearMap α v 1 g i)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hdist_eq :
            (Finset.univ.filter fun i : Fin n ↦ ¬ y i = grsEvalLinearMap α v 1 g i).card =
              hammingDist y (grsEvalLinearMap α v 1 g) := by
          simp [hammingDist, ne_eq]
        rw [hdist_eq] at hpart
        rw [hth] at hdist ht
        have hA_pos : 0 < A.card := by
          change A.card + hammingDist y (grsEvalLinearMap α v 1 g) = n at hpart
          omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hA_pos
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, grsEvalLinearMap_apply] at hi
        have hcoeff0 : g.val = Polynomial.C (g.val.coeff 0) := by
          ext m
          cases m with
          | zero => simp
          | succ m =>
            simp only [Polynomial.coeff_C_succ]
            exact Polynomial.coeff_eq_zero_of_degree_lt
              ((Polynomial.mem_degreeLT.mp g.property).trans_le (Nat.cast_le.mpr (by omega)))
        have heval_i : g.val.coeff 0 = (v i : F)⁻¹ * y i := by
          have h1 : g.val.eval (α i) = (v i : F)⁻¹ * y i := by
            rw [hi, inv_mul_cancel_left₀ (Units.ne_zero (v i))]
          rw [hcoeff0, Polynomial.eval_C] at h1
          exact h1
        right
        refine ⟨i, Subtype.ext ?_⟩
        rw [hcoeff0, heval_i]
      | succ k' =>
        dsimp only
        change gsDecodingThreshold n (k' + 2) s ≤ n at ht
        have hk : 2 ≤ k' + 2 := by omega
        have hn : 1 ≤ n := by
          rw [gsDecodingThreshold_def] at ht
          exact (Nat.le_add_left 1 _).trans ht
        let Q := gsInterpolant hk hn hs α v y
        have hQ := gsInterpolant_spec hk hn hs α v y
        have hfin : {g : Polynomial.degreeLT F (k' + 2) | (Y - Polynomial.C g.val) ∣ Q}.Finite :=
          (ncard_root_polynomial_degreeLT_le (w := k' + 1) (by omega) hQ.1 hQ.2.1).1
        rw [Finset.mem_filter, hfin.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
        intro hdist
        let β : Fin n → F := fun i ↦ (v i : F)⁻¹ * y i
        let A : Finset (Fin n) := Finset.univ.filter fun i ↦ g.val.eval (α i) = β i
        let A' : Finset (Fin n) :=
          Finset.univ.filter fun i ↦ y i = grsEvalLinearMap α v (k' + 2) g i
        have hAA' : A = A' := by
          ext i
          simp only [A, A', β, Finset.mem_filter, Finset.mem_univ, true_and, grsEvalLinearMap_apply]
          constructor
          · intro h
            rw [h, mul_inv_cancel_left₀ (Units.ne_zero (v i))]
          · intro h
            rw [h, inv_mul_cancel_left₀ (Units.ne_zero (v i))]
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun i ↦ y i = grsEvalLinearMap α v (k' + 2) g i)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hdist_eq :
            (Finset.univ.filter fun i : Fin n ↦ ¬ y i = grsEvalLinearMap α v (k' + 2) g i).card =
              hammingDist y (grsEvalLinearMap α v (k' + 2) g) := by
          simp [hammingDist, ne_eq]
        rw [hdist_eq] at hpart
        have hA_ge : gsDecodingThreshold n (k' + 2) s ≤ A.card := by
          rw [hAA']
          change A'.card + hammingDist y (grsEvalLinearMap α v (k' + 2) g) = n at hpart
          omega
        have hlt_sA : gsWeightBound n (k' + 2) s < s * A.card :=
          (gsWeightBound_lt_s_mul_gsDecodingThreshold hs).trans_le (Nat.mul_le_mul_left s hA_ge)
        exact (dvd_of_bivar_interpolant_of_agree (by omega) hQ.1 hQ.2.2 hα g hlt_sA).2
  · exact absurd ⟨hs, ht⟩ h

/-- **Guruswami–Sudan list-decoding correctness (`ℤ`-radius form)**: unconditionally for all
`n, k, s` with `1 ≤ s` and any injective evaluation locus `α`, `g ∈ gsListDecode α v k s y` holds
if and only if `(hammingDist y (grsEvalLinearMap α v k g) : ℤ) ≤ gsDecodingRadius n k s`. -/
theorem mem_gsListDecode_iff_radius {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ) {k s : ℕ}
    (hs : 1 ≤ s) (y : Fin n → F) (g : Polynomial.degreeLT F k) :
    g ∈ gsListDecode α v k s y ↔
      (hammingDist y (grsEvalLinearMap α v k g) : ℤ) ≤ gsDecodingRadius n k s := by
  by_cases ht : gsDecodingThreshold n k s ≤ n
  · rw [mem_gsListDecode_iff hα v hs ht y g, gsDecodingRadius_def]
    omega
  · have hemp : gsListDecode α v k s y = ∅ := by
      classical
      rw [gsListDecode_def]
      split_ifs with h
      · exact absurd h.2 ht
      · rfl
    rw [hemp, gsDecodingRadius_def]
    simp only [Finset.notMem_empty, false_iff]
    omega

/-- **Guruswami–Sudan polynomial list-size bound**: for `2 ≤ k` and `1 ≤ s`, the list returned by
`gsListDecode α v k s y` contains at most `gsWeightBound n k s / (k - 1)` codewords. -/
theorem card_gsListDecode_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (v : Fin n → Fˣ) {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (y : Fin n → F) :
    (gsListDecode α v k s y).card ≤ gsWeightBound n k s / (k - 1) := by
  classical
  by_cases ht : gsDecodingThreshold n k s ≤ n
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [gsListDecode_def]
    split_ifs with h
    · dsimp only
      have hn : 1 ≤ n := by
        rw [gsDecodingThreshold_def] at ht
        exact (Nat.le_add_left 1 _).trans ht
      let Q := gsInterpolant hk hn hs α v y
      have hQ := gsInterpolant_spec hk hn hs α v y
      have hroot := ncard_root_polynomial_degreeLT_le (w := k' + 1) (by omega) hQ.1 hQ.2.1
      have hfin := hroot.1
      calc (hfin.toFinset.filter fun g ↦
              hammingDist y (grsEvalLinearMap α v (k' + 2) g) ≤
                n - gsDecodingThreshold n (k' + 2) s).card
          ≤ hfin.toFinset.card := Finset.card_filter_le _ _
        _ = {g : Polynomial.degreeLT F (k' + 2) | (Y - Polynomial.C g.val) ∣ Q}.ncard :=
            (Set.ncard_eq_toFinset_card _ hfin).symm
        _ ≤ gsWeightBound n (k' + 2) s / (k' + 1) := hroot.2
    · exact absurd ⟨hs, ht⟩ h
  · have hemp : gsListDecode α v k s y = ∅ := by
      rw [gsListDecode_def]
      split_ifs with h
      · exact absurd h.2 ht
      · rfl
    simp [hemp]

/-- At `k = 0`, `gsListDecode α v 0 s y` contains at most one polynomial (the zero polynomial). -/
theorem card_gsListDecode_zero_le_one {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (v : Fin n → Fˣ) (s : ℕ) (y : Fin n → F) :
    (gsListDecode α v 0 s y).card ≤ 1 := by
  classical
  rw [gsListDecode_def]
  split_ifs with h
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · simp

/-- At `k = 1`, `gsListDecode α v 1 s y` contains at most `n` polynomials. -/
theorem card_gsListDecode_one_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (v : Fin n → Fˣ) (s : ℕ) (y : Fin n → F) :
    (gsListDecode α v 1 s y).card ≤ n := by
  classical
  by_cases h : 1 ≤ s ∧ gsDecodingThreshold n 1 s ≤ n
  · rcases h with ⟨hs, ht⟩
    have hwb : gsWeightBound n 1 s = 0 := by simp [gsWeightBound_def]
    have hth : gsDecodingThreshold n 1 s = 1 := by simp [gsDecodingThreshold_def, hwb]
    have hsub :
        gsListDecode α v 1 s y ⊆
          Finset.univ.image fun i : Fin n ↦
            ⟨Polynomial.C ((v i : F)⁻¹ * y i),
              Polynomial.mem_degreeLT.mpr
                (Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr Nat.one_pos))⟩ := by
      intro g hg
      rw [gsListDecode_def] at hg
      split_ifs at hg with h'
      · rw [Finset.mem_filter] at hg
        have hdist := hg.2
        let A : Finset (Fin n) := Finset.univ.filter fun i ↦ y i = grsEvalLinearMap α v 1 g i
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun i ↦ y i = grsEvalLinearMap α v 1 g i)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hdist_eq :
            (Finset.univ.filter fun i : Fin n ↦ ¬ y i = grsEvalLinearMap α v 1 g i).card =
              hammingDist y (grsEvalLinearMap α v 1 g) := by
          simp [hammingDist, ne_eq]
        rw [hdist_eq] at hpart
        rw [hth] at hdist ht
        have hA_pos : 0 < A.card := by
          change A.card + hammingDist y (grsEvalLinearMap α v 1 g) = n at hpart
          omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hA_pos
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, grsEvalLinearMap_apply] at hi
        have hcoeff0 : g.val = Polynomial.C (g.val.coeff 0) := by
          ext m
          cases m with
          | zero => simp
          | succ m =>
            simp only [Polynomial.coeff_C_succ]
            exact Polynomial.coeff_eq_zero_of_degree_lt
              ((Polynomial.mem_degreeLT.mp g.property).trans_le (Nat.cast_le.mpr (by omega)))
        have heval_i : g.val.coeff 0 = (v i : F)⁻¹ * y i := by
          have h1 : g.val.eval (α i) = (v i : F)⁻¹ * y i := by
            rw [hi, inv_mul_cancel_left₀ (Units.ne_zero (v i))]
          rw [hcoeff0, Polynomial.eval_C] at h1
          exact h1
        rw [Finset.mem_image]
        refine ⟨i, Finset.mem_univ i, Subtype.ext ?_⟩
        rw [hcoeff0, heval_i]
      · exact absurd ⟨hs, ht⟩ h'
    calc (gsListDecode α v 1 s y).card
        ≤ (Finset.univ.image fun i : Fin n ↦
            (⟨Polynomial.C ((v i : F)⁻¹ * y i),
              Polynomial.mem_degreeLT.mpr
                (Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr Nat.one_pos))⟩ :
              Polynomial.degreeLT F 1)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  · rw [gsListDecode_def]
    split_ifs
    simp

end ListDecoder

/-! ### 5. Concrete list-decoding witnesses over finite fields -/

section ConcreteWitnesses

/-- Local primality fact for `7`, used to synthesize `Field (ZMod 7)`. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Local primality fact for `13`, used to synthesize `Field (ZMod 13)`. -/
local instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- For `(n, k, s) = (6, 2, 2)` (relevant to `[6, 2, 5]_7` Reed–Solomon codes), the weighted
degree bound is `gsWeightBound 6 2 2 = 6`. -/
theorem gsWeightBound_six_two_two : gsWeightBound 6 2 2 = 6 := by
  rw [gsWeightBound_def]
  have hrad : (((2 - 1) * 6 * 2 * (2 + 1) : ℕ) : ℝ) = (6 : ℝ) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]
  exact Nat.floor_natCast 6

/-- For `(n, k, s) = (6, 2, 2)`, the Guruswami–Sudan decoding radius is `2`, matching the unique
decoding radius `(5 - 1) / 2 = 2`. -/
theorem gsDecodingRadius_six_two_two : gsDecodingRadius 6 2 2 = 2 := by
  rw [gsDecodingRadius_def, gsDecodingThreshold_def, gsWeightBound_six_two_two]
  norm_num

/-- Increasing the multiplicity to `s = 3` at `(n, k) = (6, 2)` yields `gsWeightBound 6 2 3 = 8`
and `gsDecodingRadius 6 2 3 = 3`, strictly exceeding the unique decoding radius `2`. -/
theorem gsDecodingRadius_six_two_three : gsDecodingRadius 6 2 3 = 3 := by
  have hwb : gsWeightBound 6 2 3 = 8 := by
    rw [gsWeightBound_def]
    have hge : (8 : ℝ) ≤ Real.sqrt (((2 - 1) * 6 * 3 * (3 + 1) : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hlt : Real.sqrt (((2 - 1) * 6 * 3 * (3 + 1) : ℕ) : ℝ) < (8 : ℝ) + 1 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨hge, hlt⟩
  rw [gsDecodingRadius_def, gsDecodingThreshold_def, hwb]
  norm_num

/-- For `(n, k, s) = (12, 2, 2)` (relevant to `[12, 2, 11]_{13}` Reed–Solomon codes), the weighted
degree bound is `gsWeightBound 12 2 2 = 8`. -/
theorem gsWeightBound_twelve_two_two : gsWeightBound 12 2 2 = 8 := by
  rw [gsWeightBound_def]
  have hge : (8 : ℝ) ≤ Real.sqrt (((2 - 1) * 12 * 2 * (2 + 1) : ℕ) : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hlt : Real.sqrt (((2 - 1) * 12 * 2 * (2 + 1) : ℕ) : ℝ) < (8 : ℝ) + 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨hge, hlt⟩

/-- For `(n, k, s) = (12, 2, 2)`, the agreement threshold is `gsDecodingThreshold 12 2 2 = 5`. -/
theorem gsDecodingThreshold_twelve_two_two : gsDecodingThreshold 12 2 2 = 5 := by
  rw [gsDecodingThreshold_def, gsWeightBound_twelve_two_two]

/-- For `(n, k, s) = (12, 2, 2)`, the decoding radius is `gsDecodingRadius 12 2 2 = 7`
(i.e. `12 - gsDecodingThreshold 12 2 2 = 7`), strictly exceeding the unique decoding radius
`(11 - 1) / 2 = 5`. -/
theorem gsDecodingRadius_twelve_two_two : gsDecodingRadius 12 2 2 = 7 := by
  rw [gsDecodingRadius_def, gsDecodingThreshold_twelve_two_two]
  norm_num

/-- Standard 12-point evaluation locus `i ↦ (i : ZMod 13)` on `Fin 12`. -/
def gsWitnessEvalZMod13 : Fin 12 → ZMod 13 :=
  fun i ↦ (i.val : ZMod 13)

/-- `gsWitnessEvalZMod13` is injective on `Fin 12`. -/
theorem injective_gsWitnessEvalZMod13 : Function.Injective gsWitnessEvalZMod13 := by
  intro i j hij
  have hi : ZMod.val ((i.val : ZMod 13)) = i.val := ZMod.val_natCast_of_lt (by omega)
  have hj : ZMod.val ((j.val : ZMod 13)) = j.val := ZMod.val_natCast_of_lt (by omega)
  ext
  rw [← hi, ← hj]
  exact congrArg ZMod.val hij

/-- The `[12, 2, 11]_{13}` Reed–Solomon code `reedSolomonCode gsWitnessEvalZMod13 2` has exact
minimum Hamming distance `11`, so its unique decoding radius is `5 < 7`. -/
theorem hammingMinDist_reedSolomonCode_zmod_thirteen :
    (reedSolomonCode gsWitnessEvalZMod13 2 : Set (Fin 12 → ZMod 13)).hammingMinDist = 11 :=
  hammingMinDist_reedSolomonCode injective_gsWitnessEvalZMod13 (by omega) (by simp)

/-- **Non-vacuity and multi-codeword list-decoding witness beyond unique decoding**: for the
`[12, 2, 11]_{13}` Reed–Solomon code over `ZMod 13` with multiplicity `s = 2`, the received word
`y = ![0, 0, 0, 0, 0, 5, 6, 7, 8, 1, 1, 1]` lies at Hamming distance `7` (exceeding the unique
decoding radius `5`) from both distinct codewords corresponding to `0` and `X`, and `gsListDecode`
recovers both codewords with `2 ≤ (gsListDecode gsWitnessEvalZMod13 1 2 2 y).card ≤ 8`. -/
theorem gsListDecode_zmod_thirteen_two_le_card_and_card_le_eight :
    let y : Fin 12 → ZMod 13 := ![0, 0, 0, 0, 0, 5, 6, 7, 8, 1, 1, 1]
    let g₁ : Polynomial.degreeLT (ZMod 13) 2 :=
      ⟨0, Polynomial.mem_degreeLT.mpr (WithBot.bot_lt_coe 2)⟩
    let g₂ : Polynomial.degreeLT (ZMod 13) 2 :=
      ⟨Polynomial.X, Polynomial.mem_degreeLT.mpr
        (Polynomial.degree_X_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.one_lt_two))⟩
    g₁ ≠ g₂ ∧
      g₁ ∈ gsListDecode gsWitnessEvalZMod13 1 2 2 y ∧
      g₂ ∈ gsListDecode gsWitnessEvalZMod13 1 2 2 y ∧
      2 ≤ (gsListDecode gsWitnessEvalZMod13 1 2 2 y).card ∧
      (gsListDecode gsWitnessEvalZMod13 1 2 2 y).card ≤ 8 := by
  intro y g₁ g₂
  have hne : g₁ ≠ g₂ := by
    intro h
    have hcoeff : g₁.val.coeff 1 = g₂.val.coeff 1 := congrArg (fun p ↦ p.val.coeff 1) h
    simp [g₁, g₂] at hcoeff
  have ht : gsDecodingThreshold 12 2 2 ≤ 12 := by
    rw [gsDecodingThreshold_twelve_two_two]
    omega
  have hd₁ : hammingDist y (grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₁) ≤
      12 - gsDecodingThreshold 12 2 2 := by
    rw [gsDecodingThreshold_twelve_two_two]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 12)))
      (fun i ↦ y i = grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₁ i)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hdist_eq :
        (Finset.univ.filter fun i : Fin 12 ↦
            ¬ y i = grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₁ i).card =
          hammingDist y (grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₁) := by
      simp [hammingDist, ne_eq]
    rw [hdist_eq] at hpart
    have hsub : ({0, 1, 2, 3, 4} : Finset (Fin 12)) ⊆
        Finset.univ.filter fun i ↦ y i = grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₁ i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, grsEvalLinearMap_apply,
        Pi.one_apply, Units.val_one, one_mul, g₁, Polynomial.eval_zero]
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hcard5 : ({0, 1, 2, 3, 4} : Finset (Fin 12)).card = 5 := by decide
    have hge5 : 5 ≤ (Finset.univ.filter fun i ↦
        y i = grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₁ i).card :=
      hcard5 ▸ Finset.card_le_card hsub
    omega
  have hd₂ : hammingDist y (grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₂) ≤
      12 - gsDecodingThreshold 12 2 2 := by
    rw [gsDecodingThreshold_twelve_two_two]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 12)))
      (fun i ↦ y i = grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₂ i)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hdist_eq :
        (Finset.univ.filter fun i : Fin 12 ↦
            ¬ y i = grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₂ i).card =
          hammingDist y (grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₂) := by
      simp [hammingDist, ne_eq]
    rw [hdist_eq] at hpart
    have hsub : ({0, 5, 6, 7, 8} : Finset (Fin 12)) ⊆
        Finset.univ.filter fun i ↦ y i = grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₂ i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, grsEvalLinearMap_apply,
        Pi.one_apply, Units.val_one, one_mul, g₂, Polynomial.eval_X, gsWitnessEvalZMod13]
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hcard5 : ({0, 5, 6, 7, 8} : Finset (Fin 12)).card = 5 := by decide
    have hge5 : 5 ≤ (Finset.univ.filter fun i ↦
        y i = grsEvalLinearMap gsWitnessEvalZMod13 1 2 g₂ i).card :=
      hcard5 ▸ Finset.card_le_card hsub
    omega
  have hm₁ : g₁ ∈ gsListDecode gsWitnessEvalZMod13 1 2 2 y :=
    (mem_gsListDecode_iff injective_gsWitnessEvalZMod13 1 (by omega) ht y g₁).mpr hd₁
  have hm₂ : g₂ ∈ gsListDecode gsWitnessEvalZMod13 1 2 2 y :=
    (mem_gsListDecode_iff injective_gsWitnessEvalZMod13 1 (by omega) ht y g₂).mpr hd₂
  have hpair_sub : ({g₁, g₂} : Finset (Polynomial.degreeLT (ZMod 13) 2)) ⊆
      gsListDecode gsWitnessEvalZMod13 1 2 2 y := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hm₁
    · exact hm₂
  have hpair_card : ({g₁, g₂} : Finset (Polynomial.degreeLT (ZMod 13) 2)).card = 2 :=
    Finset.card_pair hne
  have hge2 : 2 ≤ (gsListDecode gsWitnessEvalZMod13 1 2 2 y).card :=
    hpair_card.symm.trans_le (Finset.card_le_card hpair_sub)
  have hle8 : (gsListDecode gsWitnessEvalZMod13 1 2 2 y).card ≤ 8 := by
    calc (gsListDecode gsWitnessEvalZMod13 1 2 2 y).card
        ≤ gsWeightBound 12 2 2 / (2 - 1) :=
          card_gsListDecode_le gsWitnessEvalZMod13 1 (by omega) (by omega) y
      _ = 8 := by rw [gsWeightBound_twelve_two_two]
  exact ⟨hne, hm₁, hm₂, hge2, hle8⟩

end ConcreteWitnesses

end TauCeti
