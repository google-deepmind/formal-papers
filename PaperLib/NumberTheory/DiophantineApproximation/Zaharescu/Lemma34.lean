/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq

import Mathlib.NumberTheory.DiophantineApproximation.Basic
import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.IwaniecAppendix

/-!
# Lemmas 3 and 4 of Zaharescu (1995)

Elementary Diophantine representation of squares `n² = x₁ k₁ + x₂ k₂` with small coefficients:
- `dirichlet_approx`: a specialization of Dirichlet’s approximation theorem.
- `zaharescu_lemma3`: given `a k₂ ≡ c² (mod k₁)` with `|a| ≤ H` and `(c, k₁) = 1`, produce
  `1 ≤ n ≤ N` and `n² = x₁ k₁ + x₂ k₂` with
  `|x₁|, |x₂| ≤ 5 ((k₁ + k₂)^(1/2) H^(1/2) + k₁ (k₁ + k₂) H / N²)`.
- `zaharescu_lemma4`: combining `zaharescu_lemma3` with `iwaniec_appendix_corollary`, for any
  `ε > 0` and coprime `1 ≤ k₁ ≤ k₂`, produce `1 ≤ n ≤ N` and `n² = x₁ k₁ + x₂ k₂` with
  `|x₁|, |x₂| ≤ C (k₂^(1/2 + ε) + k₂^(2 + ε) / N²)`.
-/

public section

namespace Zaharescu

/-- Dirichlet's approximation theorem with an integer witness: for any `θ : ℝ` and `1 ≤ N`,
there exist `1 ≤ n ≤ N` and `r : ℤ` with `|n * θ - r| ≤ 1 / N`. -/
private lemma dirichlet_approx (θ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (n : ℕ) (r : ℤ), 1 ≤ n ∧ n ≤ N ∧ |(n : ℝ) * θ - (r : ℝ)| ≤ 1 / (N : ℝ) := by
  obtain ⟨n, hn, hnN, h⟩ := Real.exists_nat_abs_mul_sub_round_le θ hN
  exact ⟨n, round (n * θ), hn, hnN, h.trans
    (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right zero_le_one))⟩

/-- **Lemma 3 of Zaharescu (1995)** (eq. (8), p. 383):
Given `k₁, k₂ ≥ 1`, `a, c : ℤ` with `|a| ≤ H` (`1 ≤ H`), `gcd(c, k₁) = 1`, and
`a * k₂ ≡ c² [ZMOD k₁]`, for every `N ≥ 1` there exist `1 ≤ n ≤ N` and `x₁, x₂ : ℤ` with
`n² = x₁ * k₁ + x₂ * k₂` and
`|x₁|, |x₂| ≤ 5 * ((k₁ + k₂)^(1/2) * H^(1/2) + k₁ * (k₁ + k₂) * H / N²)`. -/
theorem zaharescu_lemma3 {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (a c : ℤ) (H : ℝ) (hH : 1 ≤ H) (ha_le : |(a : ℝ)| ≤ H)
    (hc_cop : Int.gcd c k₁ = 1)
    (hcong : a * (k₂ : ℤ) ≡ c ^ 2 [ZMOD (k₁ : ℤ)])
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ (n : ℕ) (x₁ x₂ : ℤ), 1 ≤ n ∧ n ≤ N ∧
      (n : ℤ) ^ 2 = x₁ * (k₁ : ℤ) + x₂ * (k₂ : ℤ) ∧
      |(x₁ : ℝ)| ≤ 5 * (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) +
        (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * H / (N : ℝ) ^ 2) ∧
      |(x₂ : ℝ)| ≤ 5 * (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) +
        (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * H / (N : ℝ) ^ 2) := by
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
  have hH_pos : (0 : ℝ) < H := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- Optimal cutoff N_opt = (H * k₁^2 * (k₁ + k₂))^(1/4) ≥ 1
  let N_opt : ℝ := (H * (k₁ : ℝ) ^ 2 * ((k₁ : ℝ) + (k₂ : ℝ))) ^ (1 / 4 : ℝ)
  have hN_opt_ge1 : 1 ≤ N_opt := by
    refine Real.one_le_rpow ?_ (by norm_num)
    have h1 : (1 : ℝ) ≤ (k₁ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk₁)
    have h2 : (1 : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) := by
      have : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
      linarith
    have h3 : (1 : ℝ) ≤ H * (k₁ : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hN_opt_pos : 0 < N_opt := by linarith
  let N₀ : ℕ := min N (Nat.floor N_opt)
  have hfloor_ge1 : 1 ≤ Nat.floor N_opt :=
    Nat.le_floor (by simpa using hN_opt_ge1)
  have hN₀_ge1 : 1 ≤ N₀ := le_min hN hfloor_ge1
  have hN₀_le_N : N₀ ≤ N := min_le_left _ _
  have hN₀_le_opt : (N₀ : ℝ) ≤ N_opt :=
    (by exact_mod_cast min_le_right N (Nat.floor N_opt) : (N₀ : ℝ) ≤ (Nat.floor N_opt : ℝ)).trans
      (Nat.floor_le hN_opt_pos.le)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
  -- Find modular inverse cbar of c mod k₁
  have hcopZ : IsCoprime c (k₁ : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hc_cop
  rcases hcopZ with ⟨cbar, bk, hbez⟩
  have hcbar : c * cbar ≡ 1 [ZMOD (k₁ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨bk, by linarith⟩
  -- Apply Dirichlet's approximation theorem to cbar / k₁ with parameter N₀
  obtain ⟨n, r, hn1, hn_le_N₀, hdir⟩ := dirichlet_approx ((cbar : ℝ) / (k₁ : ℝ)) hN₀_ge1
  let t : ℤ := (n : ℤ) * cbar - r * (k₁ : ℤ)
  have ht_le : |(t : ℝ)| ≤ (k₁ : ℝ) / (N₀ : ℝ) := by
    have ht_eq : (t : ℝ) = (k₁ : ℝ) * ((n : ℝ) * ((cbar : ℝ) / (k₁ : ℝ)) - (r : ℝ)) := by
      dsimp only [t]; push_cast; field_simp [hk₁_pos.ne']
    rw [ht_eq, abs_mul, abs_of_pos hk₁_pos]
    calc
      (k₁ : ℝ) * |(n : ℝ) * ((cbar : ℝ) / (k₁ : ℝ)) - (r : ℝ)|
        ≤ (k₁ : ℝ) * (1 / (N₀ : ℝ)) := mul_le_mul_of_nonneg_left hdir hk₁_pos.le
      _ = (k₁ : ℝ) / (N₀ : ℝ) := by ring
  -- Congruence: n^2 ≡ a * t^2 * k₂ [ZMOD k₁]
  have hct : c * t ≡ (n : ℤ) [ZMOD (k₁ : ℤ)] := by
    have h1 : t ≡ (n : ℤ) * cbar [ZMOD (k₁ : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨r, by dsimp only [t]; ring⟩
    have h2 : c * t ≡ (n : ℤ) * (c * cbar) [ZMOD (k₁ : ℤ)] := by
      have := h1.mul_left c
      simpa [mul_left_comm, mul_comm, mul_assoc] using this
    have h3 : (n : ℤ) * (c * cbar) ≡ (n : ℤ) * 1 [ZMOD (k₁ : ℤ)] := hcbar.mul_left (n : ℤ)
    simpa using h2.trans h3
  let x₂ : ℤ := a * t ^ 2
  have hn2_mod : (n : ℤ) ^ 2 ≡ x₂ * (k₂ : ℤ) [ZMOD (k₁ : ℤ)] := by
    have h1 : (n : ℤ) ^ 2 ≡ (c * t) ^ 2 [ZMOD (k₁ : ℤ)] := (hct.symm).pow 2
    have h2 : (c * t) ^ 2 = c ^ 2 * t ^ 2 := by ring
    have h3 : c ^ 2 * t ^ 2 ≡ (a * (k₂ : ℤ)) * t ^ 2 [ZMOD (k₁ : ℤ)] := hcong.symm.mul_right (t ^ 2)
    have h4 : (a * (k₂ : ℤ)) * t ^ 2 = x₂ * (k₂ : ℤ) := by dsimp only [x₂]; ring
    exact h1.trans (h2 ▸ h3.trans (h4 ▸ Int.ModEq.refl _))
  obtain ⟨x₁, hx₁_eq⟩ := Int.modEq_iff_dvd.mp hn2_mod.symm
  have hrep : (n : ℤ) ^ 2 = x₁ * (k₁ : ℤ) + x₂ * (k₂ : ℤ) := by linarith
  -- Bound both |x₁| and |x₂| via N₀^2 / k₁ + H * k₁ * (k₁ + k₂) / N₀^2
  have hx₂_le : |(x₂ : ℝ)| ≤ H * (k₁ : ℝ) ^ 2 / (N₀ : ℝ) ^ 2 := by
    dsimp only [x₂]
    push_cast
    rw [abs_mul, abs_pow]
    have ht2 : |(t : ℝ)| ^ 2 ≤ ((k₁ : ℝ) / (N₀ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ht_le 2
    calc
      |(a : ℝ)| * |(t : ℝ)| ^ 2 ≤ H * ((k₁ : ℝ) / (N₀ : ℝ)) ^ 2 :=
        mul_le_mul ha_le ht2 (sq_nonneg _) hH_pos.le
      _ = H * (k₁ : ℝ) ^ 2 / (N₀ : ℝ) ^ 2 := by rw [div_pow]; ring
  have hx₁_le : |(x₁ : ℝ)| ≤ (N₀ : ℝ) ^ 2 / (k₁ : ℝ) +
      H * (k₁ : ℝ) * (k₂ : ℝ) / (N₀ : ℝ) ^ 2 := by
    have hx₁R : (x₁ : ℝ) = ((n : ℝ) ^ 2 - (x₂ : ℝ) * (k₂ : ℝ)) / (k₁ : ℝ) := by
      have hR : (n : ℝ) ^ 2 = (x₁ : ℝ) * (k₁ : ℝ) + (x₂ : ℝ) * (k₂ : ℝ) := by exact_mod_cast hrep
      field_simp [hk₁_pos.ne']; linarith
    rw [hx₁R, abs_div, abs_of_pos hk₁_pos]
    have htri : |(n : ℝ) ^ 2 - (x₂ : ℝ) * (k₂ : ℝ)| ≤
        (n : ℝ) ^ 2 + |(x₂ : ℝ)| * (k₂ : ℝ) := by
      calc
        |(n : ℝ) ^ 2 - (x₂ : ℝ) * (k₂ : ℝ)|
          ≤ |(n : ℝ) ^ 2| + |(x₂ : ℝ) * (k₂ : ℝ)| := abs_sub _ _
        _ = (n : ℝ) ^ 2 + |(x₂ : ℝ)| * (k₂ : ℝ) := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos hk₂_pos]
    have hn2 : (n : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn_le_N₀) 2
    have hterm2 : |(x₂ : ℝ)| * (k₂ : ℝ) / (k₁ : ℝ) ≤ H * (k₁ : ℝ) * (k₂ : ℝ) / (N₀ : ℝ) ^ 2 := by
      calc
        |(x₂ : ℝ)| * (k₂ : ℝ) / (k₁ : ℝ)
          ≤ (H * (k₁ : ℝ) ^ 2 / (N₀ : ℝ) ^ 2) * (k₂ : ℝ) / (k₁ : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx₂_le hk₂_pos.le) hk₁_pos.le
        _ = H * (k₁ : ℝ) * (k₂ : ℝ) / (N₀ : ℝ) ^ 2 := by field_simp [hk₁_pos.ne']
    calc
      |(n : ℝ) ^ 2 - (x₂ : ℝ) * (k₂ : ℝ)| / (k₁ : ℝ)
        ≤ ((n : ℝ) ^ 2 + |(x₂ : ℝ)| * (k₂ : ℝ)) / (k₁ : ℝ) :=
        div_le_div_of_nonneg_right htri hk₁_pos.le
      _ = (n : ℝ) ^ 2 / (k₁ : ℝ) + |(x₂ : ℝ)| * (k₂ : ℝ) / (k₁ : ℝ) := add_div _ _ _
      _ ≤ (N₀ : ℝ) ^ 2 / (k₁ : ℝ) + H * (k₁ : ℝ) * (k₂ : ℝ) / (N₀ : ℝ) ^ 2 :=
        add_le_add (div_le_div_of_nonneg_right hn2 hk₁_pos.le) hterm2
  -- Key balancing estimates for N₀
  have hN_opt_sq : N_opt ^ 2 = (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) *
      H ^ (1 / 2 : ℝ) := by
    dsimp only [N_opt]
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    have hhalf : (1 / 4 : ℝ) * (2 : ℕ) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hH_pos.le (sq_nonneg _),
      ← Real.rpow_natCast (k₁ : ℝ), ← Real.rpow_mul hk₁_pos.le]
    have h1 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
    ring
  have htermA : (N₀ : ℝ) ^ 2 / (k₁ : ℝ) ≤ ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) *
      H ^ (1 / 2 : ℝ) := by
    calc
      (N₀ : ℝ) ^ 2 / (k₁ : ℝ) ≤ N_opt ^ 2 / (k₁ : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hN₀_pos.le hN₀_le_opt 2) hk₁_pos.le
      _ = ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by
        rw [hN_opt_sq]; field_simp [hk₁_pos.ne']
  have htermB : H * (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) / (N₀ : ℝ) ^ 2 ≤
      4 * (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) +
        (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * H / (N : ℝ) ^ 2) := by
    by_cases hmin : N ≤ Nat.floor N_opt
    · have hN₀_eq : (N₀ : ℝ) = (N : ℝ) := by
        dsimp only [N₀]; rw [min_eq_left hmin]
      rw [hN₀_eq]
      have hpos1 : 0 ≤ ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by positivity
      have hpos2 : 0 ≤ (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * H / (N : ℝ) ^ 2 := by positivity
      have heq : H * (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) / (N : ℝ) ^ 2 =
          (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * H / (N : ℝ) ^ 2 := by ring
      linarith
    · have hN₀_eq : N₀ = Nat.floor N_opt := min_eq_right (le_of_not_ge hmin)
      have hN₀_lo : N_opt / 2 ≤ (N₀ : ℝ) := by
        rw [hN₀_eq]
        have hlt := Nat.lt_floor_add_one N_opt
        have hf1 : (1 : ℝ) ≤ (Nat.floor N_opt : ℝ) := by exact_mod_cast hfloor_ge1
        linarith
      have hsq_lo : N_opt ^ 2 / 4 ≤ (N₀ : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hN₀_lo 2
        rw [div_pow] at h1; norm_num at h1; exact h1
      have h1 : H * (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) / (N₀ : ℝ) ^ 2 ≤
          4 * (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) := by
        calc
          H * (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) / (N₀ : ℝ) ^ 2
            ≤ H * (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) / (N_opt ^ 2 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lo
          _ = 4 * (H * (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) / N_opt ^ 2) := by ring
          _ = 4 * (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) := by
            rw [hN_opt_sq]
            have hksq : ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) =
                (k₁ : ℝ) + (k₂ : ℝ) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
            have hHsq : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by
              rw [← Real.rpow_add hH_pos]; norm_num
            have hne1 : ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
            have hne2 : H ^ (1 / 2 : ℝ) ≠ 0 := by positivity
            field_simp [hk₁_pos.ne', hne1, hne2]
            calc
              H * ((k₁ : ℝ) + (k₂ : ℝ))
                = (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) *
                    (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * ((k₁ : ℝ) +
                        (k₂ : ℝ)) ^ (1 / 2 : ℝ)) := by
                  rw [hHsq, hksq]
              _ = _ := by ring
      have hpos2 : 0 ≤ (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * H / (N : ℝ) ^ 2 := by positivity
      linarith
  refine ⟨n, x₁, x₂, hn1, le_trans hn_le_N₀ hN₀_le_N, hrep, ?_, ?_⟩
  · have h2 : H * (k₁ : ℝ) * (k₂ : ℝ) / (N₀ : ℝ) ^ 2 ≤
        H * (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) / (N₀ : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    have hpos2 : 0 ≤ (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * H / (N : ℝ) ^ 2 := by positivity
    linarith
  · have h2 : H * (k₁ : ℝ) ^ 2 / (N₀ : ℝ) ^ 2 ≤
        H * (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) / (N₀ : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hpos : 0 ≤ H * (k₁ : ℝ) * (k₂ : ℝ) := by positivity
      linarith
    have hpos1 : 0 ≤ ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by positivity
    have hpos2 : 0 ≤ (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * H / (N : ℝ) ^ 2 := by positivity
    linarith

/-- **Lemma 4 of Zaharescu (1995)** (p. 384):
For every `ε > 0`, there is `C > 0` such that for all coprime `1 ≤ k₁ ≤ k₂` and `N ≥ 1`,
there exist `1 ≤ n ≤ N` and `x₁, x₂ : ℤ` with `n² = x₁ * k₁ + x₂ * k₂` and
`|x₁|, |x₂| ≤ C * (k₂^(1/2 + ε) + k₂^(2 + ε) / N²)`. -/
theorem zaharescu_lemma4 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k₁ k₂ N : ℕ), 1 ≤ k₁ → k₁ ≤ k₂ → 1 ≤ N → Nat.Coprime k₁ k₂ →
      ∃ (n : ℕ) (x₁ x₂ : ℤ), 1 ≤ n ∧ n ≤ N ∧
        (n : ℤ) ^ 2 = x₁ * (k₁ : ℤ) + x₂ * (k₂ : ℤ) ∧
        |(x₁ : ℝ)| ≤ C * ((k₂ : ℝ) ^ (1 / 2 + ε) + (k₂ : ℝ) ^ (2 + ε) / (N : ℝ) ^ 2) ∧
        |(x₂ : ℝ)| ≤ C * ((k₂ : ℝ) ^ (1 / 2 + ε) + (k₂ : ℝ) ^ (2 + ε) / (N : ℝ) ^ 2) := by
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨B₀, hIw⟩ := iwaniec_appendix_corollary hδ
  let C : ℝ := max (max (B₀ : ℝ) 1) 120
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun k₁ k₂ N hk₁ hk₁₂ hN hcop => ?_⟩
  have hk₂ : 1 ≤ k₂ := le_trans hk₁ hk₁₂
  have hk₂R1 : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (k₂ : ℝ) ^ (1 / 2 + ε) := Real.one_le_rpow hk₂R1 (by positivity)
  have hterm2_nonneg : 0 ≤ (k₂ : ℝ) ^ (2 + ε) / (N : ℝ) ^ 2 := by positivity
  by_cases heq : k₁ = k₂
  · -- k₁ = k₂ = 1: take n = 1, x₁ = 1, x₂ = 0
    subst heq
    have hk1_eq : k₁ = 1 := by
      have : Nat.gcd k₁ k₁ = 1 := hcop
      simpa using this
    subst hk1_eq
    refine ⟨1, 1, 0, le_rfl, hN, by norm_num, ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      simp only [Int.cast_one, abs_one, Nat.cast_one]
      nlinarith
    · simp only [Int.cast_zero, abs_zero]
      positivity
  · have hk₁_lt : k₁ < k₂ := lt_of_le_of_ne hk₁₂ heq
    by_cases hsmall : k₂ < B₀
    · -- Small k₂ < B₀: take n = 1 and Bézout solution with |x₁|, |x₂| ≤ k₂ < B₀ ≤ C
      have hcopZ : IsCoprime (k₁ : ℤ) (k₂ : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd] using hcop
      rcases hcopZ with ⟨u, v, huv⟩
      have hk₂Z : (0 : ℤ) < (k₂ : ℤ) := by exact_mod_cast hk₂
      let x₁ : ℤ := u % (k₂ : ℤ)
      have hx₁_ge : 0 ≤ x₁ := Int.emod_nonneg u hk₂Z.ne'
      have hx₁_lt : x₁ < (k₂ : ℤ) := Int.emod_lt_of_pos u hk₂Z
      have hmod1 : x₁ * (k₁ : ℤ) ≡ 1 [ZMOD (k₂ : ℤ)] := by
        have h1 : x₁ ≡ u [ZMOD (k₂ : ℤ)] := Int.mod_modEq u (k₂ : ℤ)
        have h2 : u * (k₁ : ℤ) ≡ 1 [ZMOD (k₂ : ℤ)] := by
          rw [Int.modEq_iff_dvd]; exact ⟨v, by linarith⟩
        exact (h1.mul_right (k₁ : ℤ)).trans h2
      obtain ⟨x₂, hx₂_eq⟩ := Int.modEq_iff_dvd.mp hmod1
      have hrep : (1 : ℤ) ^ 2 = x₁ * (k₁ : ℤ) + x₂ * (k₂ : ℤ) := by linarith
      have hx₁_abs : |(x₁ : ℝ)| ≤ (k₂ : ℝ) := by
        rw [abs_of_nonneg (by exact_mod_cast hx₁_ge)]
        exact_mod_cast hx₁_lt.le
      have hx₂_abs : |(x₂ : ℝ)| ≤ (k₂ : ℝ) := by
        have h1 : x₂ * (k₂ : ℤ) = 1 - x₁ * (k₁ : ℤ) := by linarith
        have h2 : -(k₂ : ℤ) * (k₂ : ℤ) ≤ x₂ * (k₂ : ℤ) := by nlinarith
        have h3 : x₂ * (k₂ : ℤ) ≤ (k₂ : ℤ) * (k₂ : ℤ) := by nlinarith
        have h4 : -(k₂ : ℤ) ≤ x₂ := by nlinarith
        have h5 : x₂ ≤ (k₂ : ℤ) := by nlinarith
        rw [abs_le]
        exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
      have hk₂_le_C : (k₂ : ℝ) ≤ C :=
        (by exact_mod_cast hsmall.le : (k₂ : ℝ) ≤ (B₀ : ℝ)).trans
          (le_trans (le_max_left _ _) (le_max_left _ _))
      refine ⟨1, x₁, x₂, le_rfl, hN, hrep, ?_, ?_⟩
      · calc
          |(x₁ : ℝ)| ≤ (k₂ : ℝ) := hx₁_abs
          _ ≤ C * 1 := by linarith
          _ ≤ C * ((k₂ : ℝ) ^ (1 / 2 + ε) + (k₂ : ℝ) ^ (2 + ε) / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
      · calc
          |(x₂ : ℝ)| ≤ (k₂ : ℝ) := hx₂_abs
          _ ≤ C * 1 := by linarith
          _ ≤ C * ((k₂ : ℝ) ^ (1 / 2 + ε) + (k₂ : ℝ) ^ (2 + ε) / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
    · -- Large k₂ ≥ B₀: apply Iwaniec's Appendix Corollary + Lemma 3
      push Not at hsmall
      obtain ⟨a, m, c, ha1, ha_lt, hm1, hm_lt, _, hcop_ab, hcong⟩ :=
        hIw k₁ k₂ hk₁ hk₁_lt hsmall hcop
      let b : ℕ := k₁ * m + k₂
      have hb1 : 1 ≤ b := by dsimp only [b]; omega
      have hcop_k₁b : Nat.Coprime k₁ b := by
        dsimp only [b]
        rw [add_comm, mul_comm k₁ m, Nat.coprime_add_mul_right_right]
        exact hcop
      have hc_cop : Int.gcd (c : ℤ) b = 1 := by
        have hcop_prod : Nat.Coprime (a * k₁) b := hcop_ab.mul_left hcop_k₁b
        have hcop_c2 : Nat.Coprime (c ^ 2) b := by
          have hmodN : a * k₁ ≡ c ^ 2 [MOD b] := Int.natCast_modEq_iff.mp (by simpa [b] using hcong)
          rw [Nat.Coprime]
          have hgcd_eq : Nat.gcd (c ^ 2) b = Nat.gcd (a * k₁) b :=
            (Nat.ModEq.gcd_eq hmodN.symm)
          rw [hgcd_eq]
          exact hcop_prod
        have hcop_c : Nat.Coprime c b :=
          Nat.Coprime.coprime_dvd_left (dvd_pow_self c (by norm_num)) hcop_c2
        simpa [Int.gcd] using hcop_c
      have haR_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      obtain ⟨n, u₁, u₂, hn1, hn_le, hrep_u, hu₁, hu₂⟩ :=
        zaharescu_lemma3 hb1 hk₁ (a : ℤ) (c : ℤ) (a : ℝ) haR_ge1
          (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]) hc_cop hcong N hN
      let x₁ : ℤ := u₁ * (m : ℤ) + u₂
      let x₂ : ℤ := u₁
      have hrep : (n : ℤ) ^ 2 = x₁ * (k₁ : ℤ) + x₂ * (k₂ : ℤ) := by
        dsimp only [x₁, x₂]
        have hbZ : (b : ℤ) = (k₁ : ℤ) * (m : ℤ) + (k₂ : ℤ) := by dsimp only [b]; push_cast; rfl
        rw [hbZ] at hrep_u
        linarith
      -- Bound b ≤ 2 * k₂^(1 + δ) and b + k₁ ≤ 3 * k₂^(1 + δ)
      have hb_le : (b : ℝ) ≤ 2 * (k₂ : ℝ) ^ (1 + δ) := by
        have h1 : (k₁ : ℝ) * (m : ℝ) ≤ (k₂ : ℝ) * (k₂ : ℝ) ^ δ :=
          mul_le_mul (by exact_mod_cast hk₁₂) hm_lt.le (by positivity) (by positivity)
        have h2 : (k₂ : ℝ) ≤ (k₂ : ℝ) * (k₂ : ℝ) ^ δ := by
          have : (1 : ℝ) ≤ (k₂ : ℝ) ^ δ := Real.one_le_rpow hk₂R1 hδ.le
          nlinarith
        have h3 : (k₂ : ℝ) * (k₂ : ℝ) ^ δ = (k₂ : ℝ) ^ (1 + δ) := by
          rw [Real.rpow_add hk₂_pos, Real.rpow_one]
        dsimp only [b]; push_cast; linarith
      have hbk₁_le : (b : ℝ) + (k₁ : ℝ) ≤ 3 * (k₂ : ℝ) ^ (1 + δ) := by
        have h1 : (k₁ : ℝ) ≤ (k₂ : ℝ) ^ (1 + δ) := by
          have : (k₂ : ℝ) ≤ (k₂ : ℝ) ^ (1 + δ) := by
            conv_lhs => rw [← Real.rpow_one (k₂ : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hk₂R1 (by linarith)
          exact (by exact_mod_cast hk₁₂ : (k₁ : ℝ) ≤ (k₂ : ℝ)).trans this
        linarith
      -- Bound the Lemma 3 RHS: ≤ 30 * (k₂^(1/2 + δ) + k₂^(2 + 3*δ) / N^2)
      have hL3_bound :
          5 * (((b : ℝ) + (k₁ : ℝ)) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ) +
            (b : ℝ) * ((b : ℝ) + (k₁ : ℝ)) * (a : ℝ) / (N : ℝ) ^ 2) ≤
          30 * ((k₂ : ℝ) ^ (1 / 2 + δ) + (k₂ : ℝ) ^ (2 + 3 * δ) / (N : ℝ) ^ 2) := by
        have hterm1 : ((b : ℝ) + (k₁ : ℝ)) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ) ≤
            2 * (k₂ : ℝ) ^ (1 / 2 + δ) := by
          have h1 : ((b : ℝ) + (k₁ : ℝ)) ^ (1 / 2 : ℝ) ≤
              (3 : ℝ) ^ (1 / 2 : ℝ) * (k₂ : ℝ) ^ ((1 + δ) * (1 / 2)) := by
            calc
              ((b : ℝ) + (k₁ : ℝ)) ^ (1 / 2 : ℝ)
                ≤ (3 * (k₂ : ℝ) ^ (1 + δ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hbk₁_le (by norm_num)
              _ = (3 : ℝ) ^ (1 / 2 : ℝ) * (k₂ : ℝ) ^ ((1 + δ) * (1 / 2)) := by
                rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk₂_pos.le]
          have h2 : (a : ℝ) ^ (1 / 2 : ℝ) ≤ (k₂ : ℝ) ^ (δ * (1 / 2)) := by
            have := Real.rpow_le_rpow (by positivity) ha_lt.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rwa [← Real.rpow_mul hk₂_pos.le] at this
          have h3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
            have hsq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
              rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (1 / 2 : ℝ)]
          calc
            ((b : ℝ) + (k₁ : ℝ)) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ)
              ≤ ((3 : ℝ) ^ (1 / 2 : ℝ) * (k₂ : ℝ) ^ ((1 + δ) * (1 / 2))) *
                  (k₂ : ℝ) ^ (δ * (1 / 2)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (3 : ℝ) ^ (1 / 2 : ℝ) * (k₂ : ℝ) ^ (1 / 2 + δ) := by
              rw [mul_assoc, ← Real.rpow_add hk₂_pos]; congr 2; ring
            _ ≤ 2 * (k₂ : ℝ) ^ (1 / 2 + δ) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
        have hterm2 : (b : ℝ) * ((b : ℝ) + (k₁ : ℝ)) * (a : ℝ) / (N : ℝ) ^ 2 ≤
            6 * ((k₂ : ℝ) ^ (2 + 3 * δ) / (N : ℝ) ^ 2) := by
          have hnum : (b : ℝ) * ((b : ℝ) + (k₁ : ℝ)) * (a : ℝ) ≤ 6 * (k₂ : ℝ) ^ (2 + 3 * δ) := by
            calc
              (b : ℝ) * ((b : ℝ) + (k₁ : ℝ)) * (a : ℝ)
                ≤ (2 * (k₂ : ℝ) ^ (1 + δ)) * (3 * (k₂ : ℝ) ^ (1 + δ)) * (k₂ : ℝ) ^ δ :=
                mul_le_mul (mul_le_mul hb_le hbk₁_le (by positivity) (by positivity))
                  ha_lt.le (by positivity) (by positivity)
              _ = 6 * ((k₂ : ℝ) ^ (1 + δ) * (k₂ : ℝ) ^ (1 + δ) * (k₂ : ℝ) ^ δ) := by ring
              _ = 6 * (k₂ : ℝ) ^ (2 + 3 * δ) := by
                rw [← Real.rpow_add hk₂_pos, ← Real.rpow_add hk₂_pos]; congr 2; ring
          calc
            (b : ℝ) * ((b : ℝ) + (k₁ : ℝ)) * (a : ℝ) / (N : ℝ) ^ 2
              ≤ 6 * (k₂ : ℝ) ^ (2 + 3 * δ) / (N : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = 6 * ((k₂ : ℝ) ^ (2 + 3 * δ) / (N : ℝ) ^ 2) := by ring
        have hpos1 : 0 ≤ (k₂ : ℝ) ^ (1 / 2 + δ) := by positivity
        linarith
      have hu₁' : |(u₁ : ℝ)| ≤ 30 * ((k₂ : ℝ) ^ (1 / 2 + δ) + (k₂ : ℝ) ^ (2 +
          3 * δ) / (N : ℝ) ^ 2) :=
        hu₁.trans hL3_bound
      have hu₂' : |(u₂ : ℝ)| ≤ 30 * ((k₂ : ℝ) ^ (1 / 2 + δ) + (k₂ : ℝ) ^ (2 +
          3 * δ) / (N : ℝ) ^ 2) :=
        hu₂.trans hL3_bound
      have hC120 : (120 : ℝ) ≤ C := le_max_right _ _
      have hδ4 : 4 * δ ≤ ε := by
        have : δ ≤ ε / 4 := min_le_left _ _
        linarith
      have hpow1_le : (k₂ : ℝ) ^ (1 / 2 + 2 * δ) ≤ (k₂ : ℝ) ^ (1 / 2 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hk₂R1 (by linarith)
      have hpow2_le : (k₂ : ℝ) ^ (2 + 4 * δ) ≤ (k₂ : ℝ) ^ (2 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hk₂R1 (by linarith)
      have hk₂δ_ge1 : (1 : ℝ) ≤ (k₂ : ℝ) ^ δ := Real.one_le_rpow hk₂R1 hδ.le
      refine ⟨n, x₁, x₂, hn1, hn_le, hrep, ?_, ?_⟩
      · -- |x₁| = |u₁ * m + u₂| ≤ |u₁| * k₂^δ + |u₂| ≤ 2 * k₂^δ * 30 * (...)
        have hx₁_tri : |(x₁ : ℝ)| ≤ |(u₁ : ℝ)| * (k₂ : ℝ) ^ δ + |(u₂ : ℝ)| := by
          dsimp only [x₁]; push_cast
          calc
            |(u₁ : ℝ) * (m : ℝ) + (u₂ : ℝ)| ≤ |(u₁ : ℝ) * (m : ℝ)| + |(u₂ : ℝ)| := abs_add_le _ _
            _ = |(u₁ : ℝ)| * (m : ℝ) + |(u₂ : ℝ)| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
            _ ≤ |(u₁ : ℝ)| * (k₂ : ℝ) ^ δ + |(u₂ : ℝ)| := by
              gcongr
        have hx₁_step : |(u₁ : ℝ)| * (k₂ : ℝ) ^ δ + |(u₂ : ℝ)| ≤
            60 * (k₂ : ℝ) ^ δ * ((k₂ : ℝ) ^ (1 / 2 + δ) + (k₂ : ℝ) ^ (2 +
                3 * δ) / (N : ℝ) ^ 2) := by
          have h1 : |(u₁ : ℝ)| * (k₂ : ℝ) ^ δ ≤
              30 * (k₂ : ℝ) ^ δ * ((k₂ : ℝ) ^ (1 / 2 + δ) + (k₂ : ℝ) ^ (2 +
                  3 * δ) / (N : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_right hu₁' (by positivity : 0 ≤ (k₂ : ℝ) ^ δ)
            linarith
          have h2 : |(u₂ : ℝ)| ≤
              30 * (k₂ : ℝ) ^ δ * ((k₂ : ℝ) ^ (1 / 2 + δ) + (k₂ : ℝ) ^ (2 +
                  3 * δ) / (N : ℝ) ^ 2) := by
            have h0 : 0 ≤ (k₂ : ℝ) ^ (1 / 2 + δ) + (k₂ : ℝ) ^ (2 + 3 * δ) / (N : ℝ) ^ 2 := by
              positivity
            nlinarith only [hk₂δ_ge1, h0, hu₂']
          linarith
        have hmul_in : (k₂ : ℝ) ^ δ * ((k₂ : ℝ) ^ (1 / 2 + δ) + (k₂ : ℝ) ^ (2 +
            3 * δ) / (N : ℝ) ^ 2) =
            (k₂ : ℝ) ^ (1 / 2 + 2 * δ) + (k₂ : ℝ) ^ (2 + 4 * δ) / (N : ℝ) ^ 2 := by
          rw [mul_add, ← Real.rpow_add hk₂_pos, mul_div_assoc', ← Real.rpow_add hk₂_pos]
          have e1 : δ + (1 / 2 + δ) = 1 / 2 + 2 * δ := by ring
          have e2 : δ + (2 + 3 * δ) = 2 + 4 * δ := by ring
          rw [e1, e2]
        calc
          |(x₁ : ℝ)| ≤ 60 * ((k₂ : ℝ) ^ (1 / 2 + 2 * δ) +
              (k₂ : ℝ) ^ (2 + 4 * δ) / (N : ℝ) ^ 2) := by
            rw [mul_assoc, hmul_in] at hx₁_step
            exact hx₁_tri.trans hx₁_step
          _ ≤ C * ((k₂ : ℝ) ^ (1 / 2 + ε) + (k₂ : ℝ) ^ (2 + ε) / (N : ℝ) ^ 2) := by
            have hsum_le : (k₂ : ℝ) ^ (1 / 2 + 2 * δ) + (k₂ : ℝ) ^ (2 + 4 * δ) / (N : ℝ) ^ 2 ≤
                (k₂ : ℝ) ^ (1 / 2 + ε) + (k₂ : ℝ) ^ (2 + ε) / (N : ℝ) ^ 2 :=
              add_le_add hpow1_le (div_le_div_of_nonneg_right hpow2_le (sq_nonneg _))
            exact mul_le_mul (by linarith) hsum_le (by positivity) hC_pos.le
      · -- |x₂| = |u₁| ≤ 30 * (...) ≤ C * (...)
        have h1 : (k₂ : ℝ) ^ (1 / 2 + δ) ≤ (k₂ : ℝ) ^ (1 / 2 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hk₂R1 (by linarith)
        have h2 : (k₂ : ℝ) ^ (2 + 3 * δ) ≤ (k₂ : ℝ) ^ (2 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hk₂R1 (by linarith)
        have hsum_le : (k₂ : ℝ) ^ (1 / 2 + δ) + (k₂ : ℝ) ^ (2 + 3 * δ) / (N : ℝ) ^ 2 ≤
            (k₂ : ℝ) ^ (1 / 2 + ε) + (k₂ : ℝ) ^ (2 + ε) / (N : ℝ) ^ 2 :=
          add_le_add h1 (div_le_div_of_nonneg_right h2 (sq_nonneg _))
        exact hu₁'.trans (mul_le_mul (by linarith) hsum_le (by positivity) hC_pos.le)

end Zaharescu

end
