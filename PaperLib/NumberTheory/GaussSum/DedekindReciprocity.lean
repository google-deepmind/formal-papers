module

public import PaperLib.NumberTheory.GaussSum.JacobiKloosterman

import PaperLib.NumberTheory.GaussSum.LandsbergSchaar

/-!
# Unified Modular Inversion, Gauss–Dedekind Reciprocity, and Jacobi–Kloosterman Reduction

This module establishes the residue-cancellation evaluation of the dual half-period Gauss sum
difference modulo `4 * a`, proves the parity-free modular inversion law and general Gauss–Dedekind
reciprocity formula for the antisymmetrized index-`2` shifted Gauss sum difference
`GaussSum.shiftedGaussDiff`, and deduces the exact reduction of antisymmetrized index-`2`
Jacobi–Kloosterman differences `GaussSum.indexTwoJacobiKloostermanSum` to Dedekind-`η⁻³` twisted
Kloosterman sums `GaussSum.etaInvCubeKloostermanSum`.

## Main declarations

- `GaussSum.halfPeriodGaussSum_sub_dual_eq_shiftedGaussDiff`: dual modulo-`4 * a` residue
  cancellation expressing $S(-c, -2 a + 2 r, 4 a) - S(-c, -2 a - 2 r, 4 a)$ via
  `GaussSum.shiftedGaussDiff`.
- `GaussSum.shiftedGaussDiff_modular_inversion`: parity-free modular inversion
  $F(c, a, r) = e_8(3)\,e_{8 a c}(-a^2 - c^2 - r^2)\,F(a, -c, r)$ for $a, c > 0$.
- `GaussSum.shiftedGaussDiff_eq_neg_two_mul_dedekindPhaseTerm`,
  `GaussSum.shiftedGaussDiff_eq_gauss_dedekind`, `GaussSum.shiftedGaussDiff_one_right`: general
  Gauss–Dedekind reciprocity $F(c, a, r) = -2\,g_0(c, a, d, r)$ and its inverse-free $r = 1$
  specialization.
- `GaussSum.indexTwoJacobiKloostermanSum_sub_neg_eq_zero_of_even`,
  `GaussSum.indexTwoJacobiKloostermanSum_sub_neg_eq_etaInvCubeKloostermanSum`,
  `GaussSum.eight_dvd_one_sub_discr_of_odd`, `GaussSum.one_sub_discr_ediv_eight_of_odd`,
  `GaussSum.indexTwoJacobiKloostermanSum_sub_neg_eq_of_odd`: even-`r'` vanishing and exact
  $\eta^{-3}$-Kloosterman reduction of $K_c^{(2)}(0, 1, n', r'; \psi) -
  K_c^{(2)}(0, 1, n', -r'; \psi)$.

## References

* Helen W. J. Zhang, Ying Zhong, *Asymptotics for k-crank of k-colored partitions*,
  arXiv:2304.06316 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussSum

open Complex Finset
open scoped Real

private lemma sum_range_four_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ∑ n ∈ range (4 * a), f n =
      (∑ k ∈ range a, f (4 * k)) + (∑ k ∈ range a, f (4 * k + 1)) +
        (∑ k ∈ range a, f (4 * k + 2)) + (∑ k ∈ range a, f (4 * k + 3)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 4 * (a + 1) = 4 * a + 4 by ring]
    simp only [sum_range_succ, ih]; abel

private lemma sum_range_two_mul_even {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ∑ m ∈ range (2 * a), f (2 * m) =
      (∑ k ∈ range a, f (4 * k)) + (∑ k ∈ range a, f (4 * k + 2)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2 * (a + 1) = 2 * a + 2 by ring]
    simp only [sum_range_succ, ih, show 2 * (2 * a + 1) = 4 * a + 2 by ring,
      show 2 * (2 * a) = 4 * a by ring]; abel

private lemma exists_int_inv_modEq_one {a : ℤ} {c : ℕ} (ha : Nat.Coprime a.natAbs c) :
    ∃ d : ℤ, a * d ≡ 1 [ZMOD (c : ℤ)] := by
  obtain ⟨u, v, huv⟩ := (Int.isCoprime_iff_nat_coprime (b := (c : ℤ))).mpr (by simpa using ha)
  exact ⟨u, Int.modEq_iff_dvd.mpr ⟨v, by linarith⟩⟩

/-- Residue-class cancellation modulo $4 a$ for the dual half-period Gauss sum difference ($a > 0$):
$S(-c, -2 a + 2 r, 4 a) - S(-c, -2 a - 2 r, 4 a) = 2 i\,e_{8 a}(-c)\sqrt{a}\,F(a, -c, r)$. -/
theorem halfPeriodGaussSum_sub_dual_eq_shiftedGaussDiff {a : ℕ} (ha : 0 < a) (c r : ℤ) :
    halfPeriodGaussSum (-c) (-2 * (a : ℤ) + 2 * r) (4 * a) -
        halfPeriodGaussSum (-c) (-2 * (a : ℤ) - 2 * r) (4 * a) =
      2 * I * modAddExp (8 * (a : ℤ)) (-c) * (Real.sqrt a : ℂ) * shiftedGaussDiff a (-c) r := by
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  set g : ℤ → ℕ → ℂ := fun σ n ↦
    exp (π * I * ((-c * (n : ℤ) ^ 2 + (-2 * (a : ℤ) + 2 * σ) * (n : ℤ) : ℤ) : ℂ) /
      ((4 * a : ℕ) : ℂ))
  have hS (σ : ℤ) : halfPeriodGaussSum (-c) (-2 * (a : ℤ) + 2 * σ) (4 * a) =
      ∑ n ∈ range (4 * a), g σ n := halfPeriodGaussSum_def _ _ _
  have hS_neg : halfPeriodGaussSum (-c) (-2 * (a : ℤ) - 2 * r) (4 * a) =
      ∑ n ∈ range (4 * a), g (-r) n := by
    rw [show -2 * (a : ℤ) - 2 * r = -2 * (a : ℤ) + 2 * (-r) by ring]; exact hS (-r)
  have heven : (∑ m ∈ range (2 * a), g r (2 * m)) = ∑ m ∈ range (2 * a), g (-r) (2 * m) := by
    refine sum_bij (fun m _ ↦ if m = 0 then 0 else 2 * a - m)
      (fun m hm ↦ by split_ifs <;> [exact mem_range.mpr (by omega);
        exact mem_range.mpr (by have := mem_range.mp hm; omega)])
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have := mem_range.mp hm₁; have := mem_range.mp hm₂; split_ifs at h <;> omega)
      (fun m hm ↦ ⟨if m = 0 then 0 else 2 * a - m,
        by split_ifs <;> [exact mem_range.mpr (by omega);
          exact mem_range.mpr (by have := mem_range.mp hm; omega)],
        by have := mem_range.mp hm; split_ifs <;> omega⟩)
      (fun m hm ↦ ?_)
    have hm_lt := mem_range.mp hm
    split_ifs with hm0
    · subst hm0; simp [g]
    · dsimp only [g]
      rw [show ((2 * (2 * a - m) : ℕ) : ℤ) = 4 * (a : ℤ) - 2 * (m : ℤ) by omega,
        show π * I * ((-c * (4 * (a : ℤ) - 2 * (m : ℤ)) ^ 2 +
              (-2 * (a : ℤ) + 2 * (-r)) * (4 * (a : ℤ) - 2 * (m : ℤ)) : ℤ) : ℂ) /
                ((4 * a : ℕ) : ℂ) =
            π * I * ((-c * ((2 * m : ℕ) : ℤ) ^ 2 +
              (-2 * (a : ℤ) + 2 * r) * ((2 * m : ℕ) : ℤ) : ℤ) : ℂ) / ((4 * a : ℕ) : ℂ) +
            ((-2 * (a : ℤ) * c + 2 * c * (m : ℤ) - (a : ℤ) - r + (m : ℤ) : ℤ) : ℂ) * (2 * π * I) by
          push_cast; field_simp; ring,
        exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hmod1 (σ : ℤ) : ∑ k ∈ range a, g σ (4 * k + 1) =
      -I * modAddExp (8 * (a : ℤ)) (-c) * (Real.sqrt a : ℂ) * shiftedGaussSum a (-c) (-σ) := by
    have hsqrt_ne : (Real.sqrt a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    rw [shiftedGaussSum_def, genQuadGaussSum_def, Int.natAbs_natCast, Int.cast_natCast, neg_neg,
      show -c - -σ = -c + σ by ring,
      show -I * modAddExp (8 * (a : ℤ)) (-c) * (Real.sqrt a : ℂ) *
          (modAddExp (4 * (a : ℤ)) σ / (Real.sqrt a : ℂ) *
            ∑ n ∈ range a, exp (2 * π * I * (((2 * -c * (n : ℤ) ^ 2 +
              (-c + σ) * (n : ℤ) : ℤ) : ℂ)) / (a : ℂ))) =
        (-I * modAddExp (8 * (a : ℤ)) (-c) * modAddExp (4 * (a : ℤ)) σ) *
          ∑ n ∈ range a, exp (2 * π * I * (((2 * -c * (n : ℤ) ^ 2 +
            (-c + σ) * (n : ℤ) : ℤ) : ℂ)) / (a : ℂ)) by field_simp,
      mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    rw [modAddExp_def, modAddExp_def, show -I = exp (-(π / 2 * I)) by
        rw [exp_neg, exp_pi_div_two_mul_I, inv_I],
      ← exp_add, ← exp_add, ← exp_add,
      ← mul_one (exp (π * I * ((-c * ((4 * k + 1 : ℕ) : ℤ) ^ 2 +
        (-2 * (a : ℤ) + 2 * σ) * ((4 * k + 1 : ℕ) : ℤ) : ℤ) : ℂ) / ((4 * a : ℕ) : ℂ))),
      ← exp_int_mul_two_pi_mul_I (k : ℤ), ← exp_add]
    congr 1; push_cast; field_simp; ring
  have hmod3 (σ : ℤ) : ∑ k ∈ range a, g σ (4 * k + 3) = -∑ k ∈ range a, g (-σ) (4 * k + 1) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun k _ ↦ a - 1 - k)
      (fun k hk ↦ mem_range.mpr (by have := mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by have := mem_range.mp hk₁; have := mem_range.mp hk₂; omega)
      (fun k hk ↦ ⟨a - 1 - k, mem_range.mpr (by have := mem_range.mp hk; omega),
        by have := mem_range.mp hk; omega⟩)
      (fun k hk ↦ ?_)
    have hk_lt := mem_range.mp hk
    dsimp only [g]
    set m : ℤ := ((4 * (a - 1 - k) + 1 : ℕ) : ℤ)
    rw [show ((4 * k + 3 : ℕ) : ℤ) = 4 * (a : ℤ) - m by dsimp only [m]; omega,
      show π * I * ((-c * (4 * (a : ℤ) - m) ^ 2 +
            (-2 * (a : ℤ) + 2 * σ) * (4 * (a : ℤ) - m) : ℤ) : ℂ) / ((4 * a : ℕ) : ℂ) =
          (π * I + ((-2 * (a : ℤ) * c + c * m - (a : ℤ) + σ +
            2 * ((a - 1 - k : ℕ) : ℤ) : ℤ) : ℂ) * (2 * π * I)) +
          π * I * ((-c * m ^ 2 + (-2 * (a : ℤ) + 2 * (-σ)) * m : ℤ) : ℂ) / ((4 * a : ℕ) : ℂ) by
        dsimp only [m]; push_cast; field_simp; ring,
      exp_add, exp_add, exp_pi_mul_I, exp_int_mul_two_pi_mul_I, mul_one, neg_one_mul]
  have heven_r := sum_range_two_mul_even (g r) a
  have heven_nr := sum_range_two_mul_even (g (-r)) a
  rw [hS, hS_neg, sum_range_four_mul (g r) a, sum_range_four_mul (g (-r)) a,
    hmod3 r, hmod3 (-r), neg_neg, hmod1 r, hmod1 (-r), neg_neg, shiftedGaussDiff_def]
  linear_combination heven - heven_r + heven_nr

/-- **Parity-free modular inversion of `GaussSum.shiftedGaussDiff`**: for positive integers
$a, c > 0$ and every $r \in \mathbb{Z}$,
$F(c, a, r) = e_8(3)\,e_{8 a c}(-a^2 - c^2 - r^2)\,F(a, -c, r)$. -/
theorem shiftedGaussDiff_modular_inversion {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (r : ℤ) :
    shiftedGaussDiff c (a : ℤ) r =
      modAddExp 8 3 * modAddExp (8 * (a : ℤ) * (c : ℤ)) (-((a : ℤ) ^ 2) - (c : ℤ) ^ 2 - r ^ 2) *
        shiftedGaussDiff a (-(c : ℤ)) r := by
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hsqrta_ne : (Real.sqrt a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hsqrtc_ne : (Real.sqrt c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hshift (σ : ℤ) : shiftedGaussSum c (a : ℤ) σ =
      1 / (2 * (Real.sqrt a : ℂ)) * exp (π * I / 4) *
        modAddExp (8 * (a : ℤ) * (c : ℤ)) (-((a : ℤ) ^ 2) - σ ^ 2) *
        halfPeriodGaussSum (-(c : ℤ)) (-2 * (a : ℤ) + 2 * σ) (4 * a) := by
    have hls := halfPeriodGaussSum_landsberg_schaar (Nat.mul_pos (by decide : 0 < 4) ha) hc
      (⟨2 * (a : ℤ) * (c : ℤ) + (a : ℤ) - σ, by push_cast; ring⟩ :
        2 ∣ ((4 * a : ℕ) : ℤ) * (c : ℤ) + 2 * ((a : ℤ) - σ))
    rw [show ((4 * a : ℕ) : ℤ) = 2 * (2 * (a : ℤ)) by push_cast; ring, halfPeriodGaussSum_two_mul,
      show -(2 * ((a : ℤ) - σ)) = -2 * (a : ℤ) + 2 * σ by ring,
      show (Real.sqrt ((c : ℝ) / ((4 * a : ℕ) : ℝ)) : ℂ) =
          (Real.sqrt c : ℂ) / (2 * (Real.sqrt a : ℂ)) by
        rw [Real.sqrt_div (Nat.cast_nonneg c), Nat.cast_mul, Real.sqrt_mul (by positivity),
          show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, ofReal_div,
          ofReal_mul, ofReal_ofNat]] at hls
    have hexp : modAddExp (4 * (c : ℤ)) (-σ) *
        exp (-(π * I * ((2 * ((a : ℤ) - σ) : ℤ) : ℂ) ^ 2 /
          (4 * ((4 * a : ℕ) : ℂ) * (c : ℂ)))) =
        modAddExp (8 * (a : ℤ) * (c : ℤ)) (-((a : ℤ) ^ 2) - σ ^ 2) := by
      rw [modAddExp_def, modAddExp_def, ← exp_add]; congr 1; push_cast; field_simp; ring
    rw [shiftedGaussSum_def, hls]
    have hrearr : modAddExp (4 * (c : ℤ)) (-σ) / (Real.sqrt c : ℂ) *
        ((Real.sqrt c : ℂ) / (2 * (Real.sqrt a : ℂ)) * exp (π * I / 4) *
          exp (-(π * I * ((2 * ((a : ℤ) - σ) : ℤ) : ℂ) ^ 2 /
            (4 * ((4 * a : ℕ) : ℂ) * (c : ℂ)))) *
          halfPeriodGaussSum (-(c : ℤ)) (-2 * (a : ℤ) + 2 * σ) (4 * a)) =
        1 / (2 * (Real.sqrt a : ℂ)) * exp (π * I / 4) *
          (modAddExp (4 * (c : ℤ)) (-σ) *
            exp (-(π * I * ((2 * ((a : ℤ) - σ) : ℤ) : ℂ) ^ 2 /
              (4 * ((4 * a : ℕ) : ℂ) * (c : ℂ))))) *
          halfPeriodGaussSum (-(c : ℤ)) (-2 * (a : ℤ) + 2 * σ) (4 * a) := by
      field_simp
    rw [hrearr, hexp]
  have hshift_neg := hshift (-r)
  rw [neg_sq, show -2 * (a : ℤ) + 2 * (-r) = -2 * (a : ℤ) - 2 * r by ring] at hshift_neg
  have hexp_prod : exp (π * I / 4) * I *
      (modAddExp (8 * (a : ℤ) * (c : ℤ)) (-((a : ℤ) ^ 2) - r ^ 2) *
        modAddExp (8 * (a : ℤ)) (-(c : ℤ))) =
      modAddExp 8 3 *
        modAddExp (8 * (a : ℤ) * (c : ℤ)) (-((a : ℤ) ^ 2) - (c : ℤ) ^ 2 - r ^ 2) := by
    rw [show exp (π * I / 4) * I = exp (π * I / 4 + π / 2 * I) by
        rw [exp_add, exp_pi_div_two_mul_I],
      modAddExp_def, modAddExp_def, modAddExp_def, modAddExp_def, ← exp_add, ← exp_add, ← exp_add]
    congr 1; push_cast; field_simp; ring
  rw [shiftedGaussDiff_def, hshift r, hshift_neg, ← mul_sub,
    halfPeriodGaussSum_sub_dual_eq_shiftedGaussDiff ha (c : ℤ) r]
  have hcancel : 1 / (2 * (Real.sqrt a : ℂ)) * exp (π * I / 4) *
      modAddExp (8 * (a : ℤ) * (c : ℤ)) (-((a : ℤ) ^ 2) - r ^ 2) *
      (2 * I * modAddExp (8 * (a : ℤ)) (-(c : ℤ)) * (Real.sqrt a : ℂ) *
        shiftedGaussDiff a (-(c : ℤ)) r) =
      (exp (π * I / 4) * I *
        (modAddExp (8 * (a : ℤ) * (c : ℤ)) (-((a : ℤ) ^ 2) - r ^ 2) *
          modAddExp (8 * (a : ℤ)) (-(c : ℤ)))) * shiftedGaussDiff a (-(c : ℤ)) r := by
    field_simp
  rw [hcancel, hexp_prod]

/-- **General Gauss–Dedekind reciprocity**: for every positive integer $c > 0$, every integer
$a \in \mathbb{Z}$ with $\gcd(|a|, c) = 1$, every modular inverse $d \in \mathbb{Z}$ satisfying
$a d \equiv 1 \pmod{c}$, and every $r \in \mathbb{Z}$, $F(c, a, r) = -2\,g_0(c, a, d, r)$. -/
theorem shiftedGaussDiff_eq_neg_two_mul_dedekindPhaseTerm {c : ℕ} (hc : 0 < c) {a : ℤ}
    (ha : Nat.Coprime a.natAbs c) {d : ℤ} (hd : a * d ≡ 1 [ZMOD (c : ℤ)]) (r : ℤ) :
    shiftedGaussDiff c a r = -2 * dedekindPhaseTerm c a d r := by
  induction c using Nat.strong_induction_on generalizing a d with
  | ind c ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hc) with rfl | hc2
    · exact shiftedGaussDiff_one_left a d r
    · have hcZ : (c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      set a₀ : ℕ := (a % (c : ℤ)).toNat
      have ha_mod_nn : 0 ≤ a % (c : ℤ) := Int.emod_nonneg a hcZ
      have ha₀Z : (a₀ : ℤ) = a % (c : ℤ) := Int.toNat_of_nonneg ha_mod_nn
      have ha_decomp : a = (a₀ : ℤ) + a / (c : ℤ) * (c : ℤ) := by
        rw [ha₀Z, Int.emod_def]; ring
      have ha₀_cop : Nat.Coprime a₀ c := by
        have h : Nat.Coprime (a₀ : ℤ).natAbs c := by
          have hg : Int.gcd (a % (c : ℤ)) (c : ℤ) = Int.gcd a (c : ℤ) := Int.gcd_emod a (c : ℤ)
          rw [← ha₀Z, Int.gcd_eq_natAbs_gcd_natAbs, Int.gcd_eq_natAbs_gcd_natAbs,
            Int.natAbs_natCast] at hg
          exact Nat.coprime_iff_gcd_eq_one.mpr (hg.trans ha.gcd_eq_one)
        simpa using h
      have ha₀_pos : 0 < a₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at ha₀_cop; omega
      have ha₀_lt : a₀ < c := by
        have hlt : a % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos a (Nat.cast_pos.mpr hc)
        omega
      have hd₁ : (a₀ : ℤ) * d ≡ 1 [ZMOD (c : ℤ)] := by
        have h := mul_modEq_one_add_mul (-(a / (c : ℤ))) hd
        rwa [show a + -(a / (c : ℤ)) * (c : ℤ) = (a₀ : ℤ) by linear_combination ha_decomp] at h
      have hcop_neg_c : Nat.Coprime (-(c : ℤ)).natAbs a₀ := by
        simpa using ha₀_cop.symm
      obtain ⟨d₂, hd₂⟩ := exists_int_inv_modEq_one hcop_neg_c
      have hih := ih a₀ ha₀_lt ha₀_pos hcop_neg_c hd₂
      rw [ha_decomp, shiftedGaussDiff_add_mul, dedekindPhaseTerm_add_mul hc,
        shiftedGaussDiff_modular_inversion ha₀_pos hc r, hih,
        dedekindPhaseTerm_reciprocity ha₀_pos hc ha₀_cop hd₁ hd₂ r]
      ring

/-- Explicit formula for **general Gauss–Dedekind reciprocity**: for $c > 0$, $\gcd(|a|, c) = 1$,
$a d \equiv 1 \pmod{c}$, and $r \in \mathbb{Z}$,
$F(c, a, r) = -2 i \left(\frac{-4}{r}\right) e_{8 c}(d(1 - r^2))\,e^{-3\pi i s(a, c)}$. -/
theorem shiftedGaussDiff_eq_gauss_dedekind {c : ℕ} (hc : 0 < c) {a : ℤ}
    (ha : Nat.Coprime a.natAbs c) {d : ℤ} (hd : a * d ≡ 1 [ZMOD (c : ℤ)]) (r : ℤ) :
    shiftedGaussDiff c a r =
      -2 * I * (TauCeti.kroneckerSym (-4) r : ℂ) * modAddExp (8 * (c : ℤ)) (d * (1 - r ^ 2)) *
        exp (-3 * π * I * (TauCeti.dedekindSum a (c : ℤ) : ℂ)) := by
  rw [shiftedGaussDiff_eq_neg_two_mul_dedekindPhaseTerm hc ha hd r, dedekindPhaseTerm_def]; ring

/-- Inverse-free specialization of Gauss–Dedekind reciprocity at $r = 1$: for $c > 0$ and
$\gcd(|a|, c) = 1$, $F(c, a, 1) = -2 i\,e^{-3\pi i s(a, c)}$. -/
theorem shiftedGaussDiff_one_right {c : ℕ} (hc : 0 < c) {a : ℤ} (ha : Nat.Coprime a.natAbs c) :
    shiftedGaussDiff c a 1 =
      -2 * I * exp (-3 * π * I * (TauCeti.dedekindSum a (c : ℤ) : ℂ)) := by
  obtain ⟨d, hd⟩ := exists_int_inv_modEq_one ha
  rw [shiftedGaussDiff_eq_gauss_dedekind hc ha hd 1, one_pow, sub_self, mul_zero,
    modAddExp_zero_right, TauCeti.kroneckerSym_one_right, Int.cast_one, mul_one, mul_one]

/-- Vanishing of the antisymmetrized index-$2$ Jacobi–Kloosterman difference at even $r'$: for
$c > 0$ and $2 \mid r'$, $K_c^{(2)}(0, 1, n', r'; \psi) - K_c^{(2)}(0, 1, n', -r'; \psi) = 0$. -/
theorem indexTwoJacobiKloostermanSum_sub_neg_eq_zero_of_even {c : ℕ} (hc : 0 < c) (n' : ℤ)
    {r' : ℤ} (hr' : 2 ∣ r') (ψ : ℤ → ℂ) :
    indexTwoJacobiKloostermanSum c 0 1 n' r' ψ -
      indexTwoJacobiKloostermanSum c 0 1 n' (-r') ψ = 0 := by
  have hsqrt_ne : (1 / (Real.sqrt c : ℂ)) ≠ 0 :=
    one_div_ne_zero (ofReal_ne_zero.mpr (by positivity))
  apply mul_left_cancel₀ hsqrt_ne
  rw [mul_zero, indexTwoJacobiKloostermanSum_sub_neg_eq hc]
  refine sum_eq_zero fun d hd ↦ ?_
  have hcop : d.Coprime c := (mem_filter.mp hd).2
  have hbez := Nat.gcd_eq_gcd_ab d c; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hcop_gcdA : Nat.Coprime (d.gcdA c).natAbs c :=
    (Int.isCoprime_iff_nat_coprime.mp ⟨d, d.gcdB c, by linarith⟩ :
      Nat.Coprime (d.gcdA c).natAbs (c : ℤ).natAbs)
  rw [shiftedGaussDiff_eq_zero_of_even hc hcop_gcdA hr', mul_zero]

/-- **Exact $\eta^{-3}$-Kloosterman reduction** of the antisymmetrized index-$2$
Jacobi–Kloosterman sum difference for $c > 0$ and every $r' \in \mathbb{Z}$:
$\frac{1}{\sqrt{c}}\bigl(K_c^{(2)}(0, 1, n', r'; \psi) - K_c^{(2)}(0, 1, n', -r'; \psi)\bigr) =
-2 i \left(\frac{-4}{r'}\right) S_{\eta^{-3}}(n' + \lfloor (1 - r'^2) / 8 \rfloor, c; \psi)$. -/
theorem indexTwoJacobiKloostermanSum_sub_neg_eq_etaInvCubeKloostermanSum {c : ℕ} (hc : 0 < c)
    (n' r' : ℤ) (ψ : ℤ → ℂ) :
    1 / (Real.sqrt c : ℂ) * (indexTwoJacobiKloostermanSum c 0 1 n' r' ψ -
        indexTwoJacobiKloostermanSum c 0 1 n' (-r') ψ) =
      -2 * I * (TauCeti.kroneckerSym (-4) r' : ℂ) *
        etaInvCubeKloostermanSum (n' + (1 - r' ^ 2) / 8) c ψ := by
  by_cases hr'2 : 2 ∣ r'
  · rw [indexTwoJacobiKloostermanSum_sub_neg_eq_zero_of_even hc n' hr'2 ψ, mul_zero,
      kroneckerSym_neg_four_left, ite_eq_left hr'2, Int.cast_zero, mul_zero, zero_mul]
  · have hodd : Odd r' := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hr'2)
    rw [indexTwoJacobiKloostermanSum_sub_neg_eq hc, etaInvCubeKloostermanSum_def, mul_sum]
    refine sum_congr rfl fun d hd ↦ ?_
    have hcop : d.Coprime c := (mem_filter.mp hd).2
    have hbez := Nat.gcd_eq_gcd_ab d c; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hcop_gcdA : Nat.Coprime (d.gcdA c).natAbs c :=
      (Int.isCoprime_iff_nat_coprime.mp ⟨d, d.gcdB c, by linarith⟩ :
        Nat.Coprime (d.gcdA c).natAbs (c : ℤ).natAbs)
    have hinv : d.gcdA c * (d : ℤ) ≡ 1 [ZMOD (c : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨d.gcdB c, by linarith⟩
    rw [shiftedGaussDiff_eq_gauss_dedekind hc hcop_gcdA hinv r',
      modAddExp_eight_mul_one_sub_sq hc (d : ℤ) hodd,
      TauCeti.dedekindSum_eq_of_mul_modEq_one hinv]
    have hexp : modAddExp (c : ℤ) (n' * (d : ℤ)) *
        modAddExp (c : ℤ) ((d : ℤ) * ((1 - r' ^ 2) / 8)) =
        modAddExp (c : ℤ) ((n' + (1 - r' ^ 2) / 8) * (d : ℤ)) := by
      rw [← modAddExp_add]; congr 1; ring
    linear_combination -2 * I * (TauCeti.kroneckerSym (-4) r' : ℂ) *
      exp (-3 * π * I * (TauCeti.dedekindSum (d : ℤ) (c : ℤ) : ℂ)) * ψ (d : ℤ) * hexp

/-- For odd $r' \in \mathbb{Z}$ and any $n' \in \mathbb{Z}$, $8$ divides $1 - (r'^2 - 8 n')$. -/
theorem eight_dvd_one_sub_discr_of_odd {r' : ℤ} (hr' : Odd r') (n' : ℤ) :
    8 ∣ 1 - (r' ^ 2 - 8 * n') := by
  obtain ⟨k, hk⟩ := eight_dvd_one_sub_sq_of_odd hr'
  exact ⟨k + n', by linarith⟩

/-- Quotient identity $(1 - D') / 8 = n' + (1 - r'^2) / 8$ for $D' = r'^2 - 8 n'$ and odd $r'$,
together with its absolute-value form $(|D'| + 1) / 8$ when $D' < 0$. -/
theorem one_sub_discr_ediv_eight_of_odd {r' : ℤ} (hr' : Odd r') (n' : ℤ) :
    (1 - (r' ^ 2 - 8 * n')) / 8 = n' + (1 - r' ^ 2) / 8 ∧
      (r' ^ 2 - 8 * n' < 0 →
        (1 - (r' ^ 2 - 8 * n')) / 8 = (((r' ^ 2 - 8 * n').natAbs : ℤ) + 1) / 8) := by
  obtain ⟨k, hk⟩ := eight_dvd_one_sub_sq_of_odd hr'
  refine ⟨by omega, fun hneg ↦ ?_⟩
  have habs : ((r' ^ 2 - 8 * n').natAbs : ℤ) = -(r' ^ 2 - 8 * n') := by
    have := Int.ofNat_natAbs_of_nonpos hneg.le; omega
  omega

/-- Discriminant form of the $\eta^{-3}$-Kloosterman reduction for $c > 0$ and odd $r'$:
$\frac{1}{\sqrt{c}}\bigl(K_c^{(2)}(0, 1, n', r'; \psi) - K_c^{(2)}(0, 1, n', -r'; \psi)\bigr) =
2 \left(\frac{-4}{r'}\right) e^{3\pi i / 2}\,S_{\eta^{-3}}((1 - (r'^2 - 8 n')) / 8, c; \psi)$. -/
theorem indexTwoJacobiKloostermanSum_sub_neg_eq_of_odd {c : ℕ} (hc : 0 < c) (n' : ℤ) {r' : ℤ}
    (hr' : Odd r') (ψ : ℤ → ℂ) :
    1 / (Real.sqrt c : ℂ) * (indexTwoJacobiKloostermanSum c 0 1 n' r' ψ -
        indexTwoJacobiKloostermanSum c 0 1 n' (-r') ψ) =
      2 * (TauCeti.kroneckerSym (-4) r' : ℂ) * exp (3 * π * I / 2) *
        etaInvCubeKloostermanSum ((1 - (r' ^ 2 - 8 * n')) / 8) c ψ := by
  rw [indexTwoJacobiKloostermanSum_sub_neg_eq_etaInvCubeKloostermanSum hc n' r' ψ,
    ← (one_sub_discr_ediv_eight_of_odd hr' n').1,
    show exp (3 * π * I / 2) = -I by
      rw [show 3 * π * I / 2 = π * I + π / 2 * I by ring, exp_add, exp_pi_mul_I,
        exp_pi_div_two_mul_I]; ring]
  ring

end GaussSum
