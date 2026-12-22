module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.Analysis.CompactAbelianProjection.SidonMonomial
import PaperLib.NumberTheory.SteinhausMultiplicative.ShellReciprocalLower
import PaperLib.NumberTheory.SteinhausMultiplicative.ShellReciprocalMoments
import PaperLib.NumberTheory.SteinhausMultiplicative.SmoothRoughEnergy
import PaperLib.NumberTheory.SteinhausMultiplicative.UniformSatheSelberg
import PaperLib.NumberTheory.SteinhausMultiplicative.UniformShellLower
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bondarenko–Seip Homogeneous Steinhaus First-Moment Lower Bound

This module proves the universal Bondarenko–Seip lower bound
$$c \sqrt{|N_\Omega(m, x)|} \le M_1\bigl(N_\Omega(m, x)\bigr)$$
uniformly for all $x \ge 16$ and $1 \le m \le \frac{\log\log x}{2 e}$ under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), via:

1. Smooth/rough prime-coordinate Weissler reduction
   (`SmoothRoughEnergy.smoothRough_weissler_lower_bound`) on `Fin r₀ → Circle`, isolating
   single-prime linear terms `S_poly` on rough primes $p \in (\sqrt{x}, x]$.
2. $L^1$–$L^2$–$L^4$ interpolation
   (`PontryaginDual.integral_sq_pow_three_le_integral_sq_mul_integral_pow_four`) combined with
   Parseval moments (`SmoothRoughEnergy.integral_norm_sq_omegaShell_pi`,
   `SmoothRoughEnergy.integral_norm_sq_mul_omegaShell_pi`), the reciprocal lower bound
   (`ShellReciprocalLower.sum_omegaShell_inv_ge`), GCD four-tuple energy
   (`SmoothRoughEnergy.sum_gcd_quad_omegaShell_energy_le`, `ShellReciprocalMoments`), and
   `UniformSatheSelberg`.

## Main declarations

- `SteinhausMultiplicative.steinhausFirstMoment_omegaShell_lower_bound`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory MeasureTheory.Measure Set
open scoped Nat Real

namespace SteinhausMultiplicative

/-! ### 1. Elementary Helpers for Subcritical Smooth/Rough Splitting -/

private lemma integrable_of_cont_haarProb {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Group X] [IsTopologicalGroup X]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) :
    Integrable f (TauCeti.haarProb X) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_coe_zpow (k : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ k := by
  have h : (fun z : Circle ↦ (z : ℂ) ^ k) =
      (fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ z ^ k :=
    funext fun z ↦ (Circle.coe_zpow z k).symm
  rw [h]
  exact continuous_subtypeVal.comp (continuous_zpow k)

private lemma continuous_pi_zpow {n : ℕ} (α : Fin n → ℤ) :
    Continuous fun z : Fin n → Circle ↦ ∏ j : Fin n, (z j : ℂ) ^ (α j) :=
  continuous_finsetProd _ fun j _ ↦ (continuous_coe_zpow (α j)).comp (continuous_apply j)

private lemma continuous_pi_primeExp {r : ℕ} (n : ℕ) :
    Continuous fun z : Fin r → Circle ↦ ∏ i : Fin r, (z i : ℂ) ^ (primeExpFinsupp n i.val) :=
  continuous_pi_zpow (fun i ↦ primeExpFinsupp n i.val)

private lemma exp_one_lt_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : Real.exp 1 < Real.log x := by
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have h16 : Real.exp 1 < Real.log 16 := by
    rw [hlog16]; linarith only [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  exact h16.trans_le (Real.log_le_log (by norm_num) hx)

private lemma two_pow_mem_omegaShell_subcrit {x : ℝ} {m : ℕ} (hx : 16 ≤ x)
    (hm : (m : ℝ) ≤ Real.log (Real.log x) / (2 * Real.exp 1)) :
    2 ^ m ∈ omegaShell m x := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hx)
  have hl2_le : Real.log 2 ≤ 2 * Real.exp 1 := by
    linarith only [Real.log_two_lt_d9, Real.exp_one_gt_d9]
  have hm_log2 : (m : ℝ) * Real.log 2 ≤ Real.log (Real.log x) :=
    (mul_le_mul_of_nonneg_left hl2_le (Nat.cast_nonneg m)).trans
      ((le_div_iff₀ (by positivity)).mp hm)
  have hll_le_log : Real.log (Real.log x) ≤ Real.log x := by
    linarith only [Real.log_le_sub_one_of_pos hlogx_pos]
  have hpow_le : (2 : ℝ) ^ m ≤ x := by
    rw [← Real.exp_log (pow_pos zero_lt_two m), ← Real.exp_log hx_pos, Real.log_pow]
    exact Real.exp_le_exp.mpr (hm_log2.trans hll_le_log)
  exact mem_omegaShell.mpr ⟨Nat.one_le_two_pow, by exact_mod_cast hpow_le,
    ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two⟩

private lemma one_sub_mul_le_one_sub_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ j : ℕ, 1 - (j : ℝ) * a ≤ (1 - a) ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := one_sub_mul_le_one_sub_pow ha0 ha1 j
    have h1ma_nn : 0 ≤ 1 - a := by linarith only [ha1]
    have h1 : (1 - (j : ℝ) * a) * (1 - a) ≤ (1 - a) ^ j * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1ma_nn
    have h2 : 1 - ((j + 1 : ℕ) : ℝ) * a ≤ (1 - (j : ℝ) * a) * (1 - a) := by
      push_cast; nlinarith only [mul_nonneg (Nat.cast_nonneg j) (sq_nonneg a)]
    exact h2.trans (h1.trans_eq (pow_succ _ _).symm)

private lemma sqrt_lt_nthPrime_add {x : ℝ} {r₀ r₁ : ℕ}
    (hr₀ : r₀ = Nat.primeCounting ⌊√x⌋₊) (hr : r₀ + r₁ = Nat.primeCounting ⌊x⌋₊)
    (l : Fin r₁) :
    √x < (nthPrime (r₀ + l.val) : ℝ) ∧ nthPrime (r₀ + l.val) ≤ ⌊x⌋₊ := by
  have hlt_floor : ⌊√x⌋₊ < nthPrime (r₀ + l.val) := by
    by_contra hle
    have hk := nthPrime_le_iff_lt_primeCounting.mp (not_lt.mp hle)
    rw [← hr₀] at hk
    omega
  have hsqrt_lt : √x < (nthPrime (r₀ + l.val) : ℝ) := by
    have h1 : √x < ((⌊√x⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one √x
    have h2 : ((⌊√x⌋₊ + 1 : ℕ) : ℝ) ≤ (nthPrime (r₀ + l.val) : ℝ) := by exact_mod_cast hlt_floor
    push_cast at h2; linarith only [h1, h2]
  have hle_x : nthPrime (r₀ + l.val) ≤ ⌊x⌋₊ :=
    nthPrime_le_iff_lt_primeCounting.mpr (by rw [← hr]; exact Nat.add_lt_add_left l.isLt r₀)
  exact ⟨hsqrt_lt, hle_x⟩

/-! ### 2. Bondarenko–Seip Homogeneous Steinhaus Lower Bound -/

/-- **Bondarenko–Seip Homogeneous Steinhaus Lower Bound**: there exists a universal constant
$c > 0$ such that for all real $x \ge 16$ and all integers $m \ge 1$ satisfying
$m \le \frac{\log\log x}{2 e}$,
$$c \sqrt{|N_\Omega(m, x)|} \le M_1\bigl(N_\Omega(m, x)\bigr).$$ -/
theorem steinhausFirstMoment_omegaShell_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ) (m : ℕ), 16 ≤ x → 1 ≤ m →
      (m : ℝ) ≤ Real.log (Real.log x) / (2 * Real.exp 1) →
        c * √((omegaShell m x).card : ℝ) ≤ steinhausFirstMoment (omegaShell m x) := by
  obtain ⟨x₀, c₁_sel, c₂_sel, hx₀16, hc₁_sel_pos, hc₁₂_sel, hsel⟩ :=
    uniform_selberg_omega_shell_bounds 1 zero_lt_one one_lt_two
  obtain ⟨X₁, hX₁16, hpi_bds⟩ := exists_card_omegaShell_one_bounds
  obtain ⟨X_low, c_low, hX_low16, hc_low_pos, hinv_lo⟩ := sum_omegaShell_inv_ge
  obtain ⟨X_U, C_U, hX_U16, hC_U_pos, hinv_hi⟩ := sum_omegaShell_inv_le_of_le_log_log
  obtain ⟨C_T, hC_T_pos, hpair_hi⟩ := sum_omegaShell_pair_max_inv_sq_le
  have hc₂_sel_pos : 0 < c₂_sel := hc₁_sel_pos.trans_le hc₁₂_sel
  set X_min : ℝ := max 16 (max x₀ (max (X₁ ^ 2) (max (X_low ^ 4)
    (max (X_U ^ 2) (max (12 ^ 4) (Real.exp (Real.exp (2 * Real.log 4))))))))
  have hX_min_ge16 : 16 ≤ X_min := le_max_left _ _
  have hX_min_pos : 0 < X_min := by linarith only [hX_min_ge16]
  set c₂ : ℝ := c_low / 16
  set C₄ : ℝ := (27 / 8 : ℝ) * C_U ^ 2 * C_T
  have hc₂_pos : 0 < c₂ := by positivity
  have hC₄_pos : 0 < C₄ := by positivity
  set c_main : ℝ := √(c₂ ^ 3 / (C₄ * c₂_sel))
  have hc_main_pos : 0 < c_main := Real.sqrt_pos.mpr (by positivity)
  set c : ℝ := min ((2 : ℝ) ^ (-(1 : ℝ) / 2)) (min (1 / √X_min) c_main)
  have hc_pos : 0 < c := lt_min (by positivity) (lt_min (by positivity) hc_main_pos)
  refine ⟨c, hc_pos, fun x m hx16 hm1 hm_le ↦ ?_⟩
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have h1 := (steinhausFirstMoment_bounds_of_cardFactors_le (m := 1) (J := omegaShell 1 x)
      (fun _ hn ↦ (mem_omegaShell.mp hn).1)
      (fun _ hn ↦ (mem_omegaShell.mp hn).2.2.le)).1
    have hcoe : (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by norm_num
    rw [hcoe] at h1
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans h1
  · by_cases hx_min : x < X_min
    · have hne : (omegaShell m x).Nonempty :=
        ⟨2 ^ m, two_pow_mem_omegaShell_subcrit hx16 hm_le⟩
      have hmom_ge1 : 1 ≤ steinhausFirstMoment (omegaShell m x) :=
        (steinhausFirstMoment_bounds_of_nonempty (fun _ hn ↦ (mem_omegaShell.mp hn).1) hne).1
      have hsub_Icc : omegaShell m x ⊆ Finset.Icc 1 ⌊x⌋₊ := fun _ hn ↦
        Finset.mem_Icc.mpr ⟨(mem_omegaShell.mp hn).1, Nat.le_floor (mem_omegaShell.mp hn).2.1⟩
      have hcard_le : ((omegaShell m x).card : ℝ) ≤ X_min := by
        calc ((omegaShell m x).card : ℝ)
            ≤ ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub_Icc
          _ = (⌊x⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
          _ ≤ x := Nat.floor_le (by linarith only [hx16])
          _ ≤ X_min := hx_min.le
      have hsqrt_le : √((omegaShell m x).card : ℝ) ≤ √X_min := Real.sqrt_le_sqrt hcard_le
      have hsqrtX_pos : 0 < √X_min := Real.sqrt_pos.mpr hX_min_pos
      calc c * √((omegaShell m x).card : ℝ)
          ≤ (1 / √X_min) * √((omegaShell m x).card : ℝ) :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
              (Real.sqrt_nonneg _)
        _ ≤ (1 / √X_min) * √X_min := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = 1 := one_div_mul_cancel hsqrtX_pos.ne'
        _ ≤ steinhausFirstMoment (omegaShell m x) := hmom_ge1
    · push Not at hx_min
      have hx_x₀ : x₀ ≤ x :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hx_min
      have hx_X₁sq : X₁ ^ 2 ≤ x :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_min
      have hx_Xlow4 : X_low ^ 4 ≤ x :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))).trans hx_min
      have hx_XU2 : X_U ^ 2 ≤ x :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hx_min
      have hx_12_4 : (12 : ℝ) ^ 4 ≤ x :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hx_min
      have hx_exp2 : Real.exp (Real.exp (2 * Real.log 4)) ≤ x :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hx_min
      have hx_pos : 0 < x := by linarith only [hx16]
      have hlogx_gt : Real.exp 1 < Real.log x := exp_one_lt_log_of_sixteen_le hx16
      have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans hlogx_gt
      set L : ℝ := Real.log (Real.log x)
      have hL_ge : 2 * Real.log 4 ≤ L := by
        have h1 : Real.exp (2 * Real.log 4) ≤ Real.log x := by
          rw [← Real.log_exp (Real.exp (2 * Real.log 4))]
          exact Real.log_le_log (Real.exp_pos _) hx_exp2
        rw [← Real.log_exp (2 * Real.log 4)]
        exact Real.log_le_log (Real.exp_pos _) h1
      have hL_gt1 : 1 < L := by
        have h16 : Real.exp 1 < Real.log x := hlogx_gt
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) h16
      have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
      set j := m - 1
      have hj1 : 1 ≤ j := by omega
      have hjm : j + 1 = m := by omega
      set Y : ℝ := √x
      have hY_pos : 0 < Y := Real.sqrt_pos.mpr hx_pos
      have hY_XU : X_U ≤ Y := by
        rw [← Real.sqrt_sq (by linarith only [hX_U16] : 0 ≤ X_U)]
        exact Real.sqrt_le_sqrt hx_XU2
      have hY_X₁ : X₁ ≤ Y := by
        rw [← Real.sqrt_sq (by linarith only [hX₁16] : 0 ≤ X₁)]
        exact Real.sqrt_le_sqrt hx_X₁sq
      have hY_16 : 16 ≤ Y := hX_U16.trans hY_XU
      have hY_le_x : Y ≤ x := by
        have hx1 : 1 ≤ x := by linarith only [hx16]
        calc Y = √x := rfl
          _ ≤ √(x * x) := Real.sqrt_le_sqrt (le_mul_of_one_le_right hx_pos.le hx1)
          _ = x := Real.sqrt_mul_self hx_pos.le
      set r₀ : ℕ := Nat.primeCounting ⌊Y⌋₊
      have hr₀_le : r₀ ≤ Nat.primeCounting ⌊x⌋₊ :=
        Nat.monotone_primeCounting (Nat.floor_mono hY_le_x)
      set r₁ : ℕ := Nat.primeCounting ⌊x⌋₊ - r₀
      have hr_sum : r₀ + r₁ = Nat.primeCounting ⌊x⌋₊ := Nat.add_sub_of_le hr₀_le
      let p_of : Fin r₁ → ℕ := fun l ↦ nthPrime (r₀ + l.val)
      have hp_pos : ∀ l : Fin r₁, (0 : ℝ) < (p_of l : ℝ) := fun l ↦ by
        exact_mod_cast (prime_nthPrime (r₀ + l.val)).pos
      have hy_div_le : ∀ l : Fin r₁, x / (p_of l : ℝ) ≤ Y := fun l ↦ by
        have hlt := (sqrt_lt_nthPrime_add rfl hr_sum l).1
        have hp_ge : Y ≤ (p_of l : ℝ) := hlt.le
        refine (div_le_iff₀ (hp_pos l)).mpr ?_
        calc x = Y * Y := (Real.mul_self_sqrt hx_pos.le).symm
          _ ≤ Y * (p_of l : ℝ) := mul_le_mul_of_nonneg_left hp_ge hY_pos.le
      let S_poly : Fin r₁ → (Fin r₀ → Circle) → ℂ := fun l z₁ ↦
        ∑ b ∈ omegaShell j (x / (p_of l : ℝ)),
          ∏ i : Fin r₀, (z₁ i : ℂ) ^ (primeExpFinsupp b i.val)
      have hS_cont : ∀ l : Fin r₁, Continuous (S_poly l) := fun l ↦
        continuous_finsetSum _ fun b _ ↦ continuous_pi_primeExp b
      let gfun : (Fin r₀ → Circle) → ℝ := fun z₁ ↦
        Real.sqrt ((2 : ℝ)⁻¹ * ∑ l : Fin r₁, ‖S_poly l z₁‖ ^ 2)
      have hg_cont : Continuous gfun := by
        refine Continuous.sqrt (continuous_const.mul (continuous_finsetSum _ fun l _ ↦ ?_))
        exact (hS_cont l).norm.pow 2
      let g : C(Fin r₀ → Circle, ℝ) := ⟨gfun, hg_cont⟩
      have hg_nn : ∀ z₁ : Fin r₀ → Circle, 0 ≤ g z₁ := fun _ ↦ Real.sqrt_nonneg _
      have hg_le_M1 : ∫ z₁ : Fin r₀ → Circle, g z₁ ∂TauCeti.haarProb (Fin r₀ → Circle) ≤
          steinhausFirstMoment (omegaShell m x) := by
        rw [← hjm]
        exact smoothRough_weissler_lower_bound (by linarith only [hx16]) j rfl hr_sum
      have hL_Y_eq : Real.log (Real.log Y) = L - Real.log 2 := by
        have hlogY : Real.log Y = (1 / 2 : ℝ) * Real.log x := by
          dsimp [Y]; rw [Real.log_sqrt hx_pos.le]; ring
        rw [hlogY, show (1 / 2 : ℝ) * Real.log x = Real.log x / 2 by ring,
          Real.log_div hlogx_pos.ne' two_ne_zero]
      have hlogY_pos : 0 < Real.log Y :=
        (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hY_16)
      have hL_Y_pos : 0 < Real.log (Real.log Y) := by
        have h1 : 1 < Real.log Y :=
          lt_trans (by linarith only [Real.exp_one_gt_d9]) (exp_one_lt_log_of_sixteen_le hY_16)
        exact Real.log_pos h1
      have hj_le_LY2e : (j : ℝ) ≤ Real.log (Real.log Y) / (2 * Real.exp 1) := by
        have hjm_real : (j : ℝ) = (m : ℝ) - 1 := by
          rw [← hjm]; push_cast; ring
        have hl2_le : Real.log 2 / (2 * Real.exp 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith only [Real.log_two_lt_d9, Real.exp_one_gt_d9]
        rw [hjm_real, hL_Y_eq]
        linarith only [hm_le, hl2_le, show (L - Real.log 2) / (2 * Real.exp 1) =
          L / (2 * Real.exp 1) - Real.log 2 / (2 * Real.exp 1) by ring]
      set S_scale : ℝ := x / Real.log x * L ^ j / (j.factorial : ℝ)
      have hS_scale_pos : 0 < S_scale := by positivity
      have hI₂_ge : c₂ * S_scale ≤ ∫ z₁ : Fin r₀ → Circle, g z₁ ^ 2
          ∂TauCeti.haarProb (Fin r₀ → Circle) := by
        have hg_sq : ∀ z₁ : Fin r₀ → Circle,
            g z₁ ^ 2 = (2 : ℝ)⁻¹ * ∑ l : Fin r₁, ‖S_poly l z₁‖ ^ 2 := fun z₁ ↦
          Real.sq_sqrt (by positivity)
        simp_rw [hg_sq]
        have hint_l : ∀ l : Fin r₁, Integrable (fun z₁ : Fin r₀ → Circle ↦ ‖S_poly l z₁‖ ^ 2)
            (TauCeti.haarProb (Fin r₀ → Circle)) := fun l ↦
          integrable_of_cont_haarProb ((hS_cont l).norm.pow 2)
        rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
        have hterm_eq : ∀ l : Fin r₁,
            ∫ z₁ : Fin r₀ → Circle, ‖S_poly l z₁‖ ^ 2 ∂TauCeti.haarProb (Fin r₀ → Circle) =
              ((omegaShell j (x / (p_of l : ℝ))).card : ℝ) := fun l ↦
          integral_norm_sq_omegaShell_pi rfl _ (hy_div_le l)
        simp_rw [hterm_eq]
        set Z := x ^ ((1 : ℝ) / 4)
        have hZ_pos : 0 < Z := Real.rpow_pos_of_pos hx_pos _
        have hZ_Xlow : X_low ≤ Z := by
          have h1 : (X_low ^ 4) ^ ((1 : ℝ) / 4) ≤ Z :=
            Real.rpow_le_rpow (by positivity) hx_Xlow4 (by positivity)
          have h2 : (X_low ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = X_low := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hX_low16])]
            norm_num
          exact h2 ▸ h1
        have hZ_12 : 12 ≤ Z := by
          have h1 : ((12 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ Z :=
            Real.rpow_le_rpow (by positivity) hx_12_4 (by positivity)
          have h2 : ((12 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 12 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact h2 ▸ h1
        have hZ_le_Y : Z ≤ Y := by
          dsimp [Z, Y]
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)
        have hswap_sum :
            ∑ b ∈ omegaShell j Z,
                ((Finset.univ.filter fun l : Fin r₁ ↦
                  b ∈ omegaShell j (x / (p_of l : ℝ))).card : ℝ) ≤
              ∑ l : Fin r₁, ((omegaShell j (x / (p_of l : ℝ))).card : ℝ) := by
          have h1 : ∀ l : Fin r₁, ((omegaShell j (x / (p_of l : ℝ))).card : ℝ) =
              ∑ b ∈ omegaShell j Y,
                if b ∈ omegaShell j (x / (p_of l : ℝ)) then (1 : ℝ) else 0 := fun l ↦ by
            have hsub : omegaShell j (x / (p_of l : ℝ)) ⊆ omegaShell j Y :=
              omegaShell_mono (hy_div_le l)
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
              Finset.sum_const, nsmul_eq_mul, mul_one]
          simp_rw [h1]
          rw [Finset.sum_comm]
          have h2 : ∑ b ∈ omegaShell j Z,
                ((Finset.univ.filter fun l : Fin r₁ ↦
                  b ∈ omegaShell j (x / (p_of l : ℝ))).card : ℝ) =
              ∑ b ∈ omegaShell j Z, ∑ l : Fin r₁,
                if b ∈ omegaShell j (x / (p_of l : ℝ)) then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h2]
          exact Finset.sum_le_sum_of_subset_of_nonneg (omegaShell_mono hZ_le_Y)
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        have hcount_b : ∀ b ∈ omegaShell j Z,
            (1 / 4 : ℝ) * (x / Real.log x) * (b : ℝ)⁻¹ ≤
              ((Finset.univ.filter fun l : Fin r₁ ↦
                b ∈ omegaShell j (x / (p_of l : ℝ))).card : ℝ) := fun b hb ↦ by
          obtain ⟨hb1, hbZ, hΩb⟩ := mem_omegaShell.mp hb
          have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
          have hxb_ge : x ^ ((3 : ℝ) / 4) ≤ x / (b : ℝ) := by
            rw [le_div_iff₀ hb_pos]
            calc x ^ ((3 : ℝ) / 4) * (b : ℝ)
                ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_left hbZ (by positivity)
              _ = x ^ (((3 : ℝ) / 4) + ((1 : ℝ) / 4)) := (Real.rpow_add hx_pos _ _).symm
              _ = x := by norm_num
          have hxb_X₁ : X₁ ≤ x / (b : ℝ) := by
            have h1 : Y ≤ x ^ ((3 : ℝ) / 4) := by
              dsimp [Y]; rw [Real.sqrt_eq_rpow]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)
            exact (hY_X₁.trans h1).trans hxb_ge
          have hxb_le_x : x / (b : ℝ) ≤ x := div_le_self hx_pos.le (by exact_mod_cast hb1)
          have hpi_xb := (hpi_bds (x / (b : ℝ)) hxb_X₁).1
          have hpi_Y := (hpi_bds Y hY_X₁).2
          rw [card_omegaShell_one] at hpi_xb hpi_Y
          have hpc_le : Nat.primeCounting ⌊x / (b : ℝ)⌋₊ ≤ Nat.primeCounting ⌊x⌋₊ :=
            Nat.monotone_primeCounting (Nat.floor_mono hxb_le_x)
          have hcard_ge_nat :
              Nat.primeCounting ⌊x / (b : ℝ)⌋₊ - r₀ ≤
                (Finset.univ.filter fun l : Fin r₁ ↦
                  b ∈ omegaShell j (x / (p_of l : ℝ))).card := by
            rcases le_or_gt (Nat.primeCounting ⌊x / (b : ℝ)⌋₊) r₀ with hle | hlt
            · rw [Nat.sub_eq_zero_of_le hle]; exact Nat.zero_le _
            · have hr₁_pos : 0 < r₁ := by omega
              let φk : ℕ → Fin r₁ := fun k ↦ ⟨min (k - r₀) (r₁ - 1), by omega⟩
              rw [← Nat.card_Ico r₀ (Nat.primeCounting ⌊x / (b : ℝ)⌋₊)]
              refine Finset.card_le_card_of_injOn φk ?_ ?_
              · intro k hk
                rw [Finset.coe_Ico] at hk
                have hk_lt : k - r₀ < r₁ := by
                  have hlt_sum : k < r₀ + r₁ := by rw [hr_sum]; exact hk.2.trans_le hpc_le
                  omega
                have hφ_eq : (φk k).val = k - r₀ := Nat.min_eq_left (by omega)
                rw [Finset.mem_coe, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, mem_omegaShell.mpr ⟨hb1, ?_, hΩb⟩⟩
                have hp_le_xb : p_of (φk k) ≤ ⌊x / (b : ℝ)⌋₊ := by
                  dsimp [p_of]; rw [hφ_eq, Nat.add_sub_cancel' hk.1]
                  exact nthPrime_le_iff_lt_primeCounting.mpr hk.2
                have hp_real : (p_of (φk k) : ℝ) ≤ x / (b : ℝ) :=
                  (Nat.cast_le.mpr hp_le_xb).trans (Nat.floor_le (by positivity))
                have hp_pos : (0 : ℝ) < (p_of (φk k) : ℝ) := by
                  exact_mod_cast (prime_nthPrime _).pos
                rw [le_div_iff₀ hp_pos]
                exact ((le_div_iff₀ hb_pos).mp hp_real).trans_eq' (mul_comm _ _)
              · intro k₁ hk₁ k₂ hk₂ heq
                rw [Finset.coe_Ico, Set.mem_Ico] at hk₁ hk₂
                have hk₁_lt : k₁ < r₀ + r₁ := by rw [hr_sum]; exact hk₁.2.trans_le hpc_le
                have hk₂_lt : k₂ < r₀ + r₁ := by rw [hr_sum]; exact hk₂.2.trans_le hpc_le
                have hval := congrArg Fin.val heq
                dsimp [φk] at hval
                rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hval
                omega
          have hcard_ge_real :
              (Nat.primeCounting ⌊x / (b : ℝ)⌋₊ : ℝ) - (r₀ : ℝ) ≤
                ((Finset.univ.filter fun l : Fin r₁ ↦
                  b ∈ omegaShell j (x / (p_of l : ℝ))).card : ℝ) := by
            have hcast : (Nat.primeCounting ⌊x / (b : ℝ)⌋₊ : ℝ) - (r₀ : ℝ) ≤
                ((Nat.primeCounting ⌊x / (b : ℝ)⌋₊ - r₀ : ℕ) : ℝ) := by
              by_cases hle : r₀ ≤ Nat.primeCounting ⌊x / (b : ℝ)⌋₊
              · rw [Nat.cast_sub hle]
              · have h0 : Nat.primeCounting ⌊x / (b : ℝ)⌋₊ - r₀ = 0 := by omega
                rw [h0, Nat.cast_zero]
                have hlt : (Nat.primeCounting ⌊x / (b : ℝ)⌋₊ : ℝ) < (r₀ : ℝ) := by
                  exact_mod_cast (not_le.mp hle)
                linarith only [hlt]
            exact hcast.trans (by exact_mod_cast hcard_ge_nat)
          have hlog_xb_pos : 0 < Real.log (x / (b : ℝ)) := by
            have h16_xb : 16 ≤ x / (b : ℝ) := hX₁16.trans hxb_X₁
            exact (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le h16_xb)
          have hlog_xb_le : Real.log (x / (b : ℝ)) ≤ Real.log x :=
            Real.log_le_log (by positivity) hxb_le_x
          have hpi_xb_lo : (1 / 2 : ℝ) * (x / (b : ℝ)) / Real.log x ≤
              (Nat.primeCounting ⌊x / (b : ℝ)⌋₊ : ℝ) := by
            have h1 : (1 / 2 : ℝ) * (x / (b : ℝ)) / Real.log x ≤
                (1 / 2 : ℝ) * ((x / (b : ℝ)) / Real.log (x / (b : ℝ))) := by
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) hlog_xb_pos hlog_xb_le) (by positivity)
            exact h1.trans hpi_xb
          have hr₀_hi : (r₀ : ℝ) ≤ 3 * Y / Real.log x := by
            have hlogY_eq : Real.log Y = (1 / 2 : ℝ) * Real.log x := by
              dsimp [Y]; rw [Real.log_sqrt hx_pos.le]; ring
            refine hpi_Y.trans_eq ?_
            rw [hlogY_eq]
            field_simp [hlogx_pos.ne']
          have hY_dom : 3 * Y ≤ (1 / 4 : ℝ) * (x / (b : ℝ)) := by
            have hYZ_x34 : Y * Z = x ^ ((3 : ℝ) / 4) := by
              dsimp [Y, Z]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
            have hx_34_x : x ^ ((3 : ℝ) / 4) * 12 ≤ x := by
              calc x ^ ((3 : ℝ) / 4) * 12
                  ≤ x ^ ((3 : ℝ) / 4) * Z := mul_le_mul_of_nonneg_left hZ_12 (by positivity)
                _ = x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := rfl
                _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
            have hYb : 12 * Y * (b : ℝ) ≤ x := by
              calc 12 * Y * (b : ℝ) ≤ 12 * Y * Z := mul_le_mul_of_nonneg_left hbZ (by positivity)
                _ = (Y * Z) * 12 := by ring
                _ = x ^ ((3 : ℝ) / 4) * 12 := by rw [hYZ_x34]
                _ ≤ x := hx_34_x
            rw [mul_div_assoc', le_div_iff₀ hb_pos]
            linarith only [hYb]
          have hr₀_dom : (r₀ : ℝ) ≤ (1 / 4 : ℝ) * (x / (b : ℝ)) / Real.log x := by
            exact hr₀_hi.trans (div_le_div_of_nonneg_right hY_dom hlogx_pos.le)
          have hfinal_diff : (1 / 4 : ℝ) * (x / Real.log x) * (b : ℝ)⁻¹ =
              (1 / 2 : ℝ) * (x / (b : ℝ)) / Real.log x -
                (1 / 4 : ℝ) * (x / (b : ℝ)) / Real.log x := by
            ring
          linarith only [hcard_ge_real, hpi_xb_lo, hr₀_dom, hfinal_diff]
        have hj_le_LZ : (j : ℝ) ≤ Real.log (Real.log Z) := by
          have hlogZ : Real.log Z = (1 / 4 : ℝ) * Real.log x := by
            dsimp [Z]; rw [Real.log_rpow hx_pos]
          have hLLZ : Real.log (Real.log Z) = L - Real.log 4 := by
            rw [hlogZ, show (1 / 4 : ℝ) * Real.log x = Real.log x / 4 by ring,
              Real.log_div hlogx_pos.ne' (by norm_num)]
          have h2e_ge2 : (2 : ℝ) ≤ 2 * Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have hj_le_L2 : (j : ℝ) ≤ L / 2 := by
            have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
            have hdiv : L / (2 * Real.exp 1) ≤ L / 2 :=
              div_le_div_of_nonneg_left hL_pos.le zero_lt_two h2e_ge2
            exact hj_le_m.trans (hm_le.trans hdiv)
          rw [hLLZ]
          linarith only [hj_le_L2, hL_ge]
        have hsum_inv_lo := hinv_lo Z j hZ_Xlow hj1 hj_le_LZ
        have hLLZ_pow : (1 / 2 : ℝ) * L ^ j ≤ (Real.log (Real.log Z)) ^ j := by
          have hlogZ : Real.log Z = (1 / 4 : ℝ) * Real.log x := by
            dsimp [Z]; rw [Real.log_rpow hx_pos]
          have hLLZ : Real.log (Real.log Z) = L - Real.log 4 := by
            rw [hlogZ, show (1 / 4 : ℝ) * Real.log x = Real.log x / 4 by ring,
              Real.log_div hlogx_pos.ne' (by norm_num)]
          rw [hLLZ]
          have hl4_lt : Real.log 4 ≤ Real.exp 1 := by
            have hl4_eq : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
            linarith only [hl4_eq, Real.log_two_lt_d9, Real.exp_one_gt_d9]
          have hl4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have ha0 : 0 ≤ Real.log 4 / L := div_nonneg hl4_pos hL_pos.le
          have ha1 : Real.log 4 / L ≤ 1 := (div_le_one hL_pos).mpr
            (by linarith only [hL_ge, hl4_pos])
          have hbern := one_sub_mul_le_one_sub_pow ha0 ha1 j
          have hj_mul : (j : ℝ) * (Real.log 4 / L) ≤ 1 / 2 := by
            have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
            have h1 : (j : ℝ) * (Real.log 4 / L) ≤ (L / (2 * Real.exp 1)) * (Real.log 4 / L) :=
              mul_le_mul_of_nonneg_right (hj_le_m.trans hm_le) ha0
            have h2 :
                (L / (2 * Real.exp 1)) * (Real.log 4 / L) = Real.log 4 / (2 * Real.exp 1) := by
              field_simp [hL_pos.ne', (Real.exp_pos 1).ne']
            have h3 : Real.log 4 / (2 * Real.exp 1) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) two_pos]
              linarith only [hl4_lt]
            exact h1.trans (h2.trans_le h3)
          have h1m : (1 / 2 : ℝ) ≤ (1 - Real.log 4 / L) ^ j := by
            linarith only [hbern, hj_mul]
          have hrew : L - Real.log 4 = L * (1 - Real.log 4 / L) := by
            field_simp [hL_pos.ne']
          rw [hrew, mul_pow]
          calc (1 / 2 : ℝ) * L ^ j = L ^ j * (1 / 2 : ℝ) := mul_comm _ _
            _ ≤ L ^ j * (1 - Real.log 4 / L) ^ j :=
                mul_le_mul_of_nonneg_left h1m (pow_nonneg hL_pos.le j)
        have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
        calc c₂ * S_scale
            = (2 : ℝ)⁻¹ * ((1 / 4 : ℝ) * (x / Real.log x) *
                (c_low * (((1 / 2 : ℝ) * L ^ j) / (j.factorial : ℝ)))) := by
              dsimp [c₂, S_scale]; ring
          _ ≤ (2 : ℝ)⁻¹ * ((1 / 4 : ℝ) * (x / Real.log x) *
                (c_low * ((Real.log (Real.log Z)) ^ j / (j.factorial : ℝ)))) := by
              gcongr
          _ ≤ (2 : ℝ)⁻¹ * ((1 / 4 : ℝ) * (x / Real.log x) *
                ∑ b ∈ omegaShell j Z, (b : ℝ)⁻¹) := by
              gcongr
          _ = (2 : ℝ)⁻¹ * ∑ b ∈ omegaShell j Z, (1 / 4 : ℝ) * (x / Real.log x) * (b : ℝ)⁻¹ := by
              rw [Finset.mul_sum]
          _ ≤ (2 : ℝ)⁻¹ * ∑ b ∈ omegaShell j Z,
                ((Finset.univ.filter fun l : Fin r₁ ↦
                  b ∈ omegaShell j (x / (p_of l : ℝ))).card : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcount_b) (by positivity)
          _ ≤ (2 : ℝ)⁻¹ * ∑ l : Fin r₁, ((omegaShell j (x / (p_of l : ℝ))).card : ℝ) :=
              mul_le_mul_of_nonneg_left hswap_sum (by positivity)
      have hI₄_le : ∫ z₁ : Fin r₀ → Circle, g z₁ ^ 4 ∂TauCeti.haarProb (Fin r₀ → Circle) ≤
          C₄ * S_scale ^ 2 := by
        have hg_pow4 : ∀ z₁ : Fin r₀ → Circle,
            g z₁ ^ 4 = (4 : ℝ)⁻¹ * ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₁,
              ‖S_poly l₁ z₁‖ ^ 2 * ‖S_poly l₂ z₁‖ ^ 2 := fun z₁ ↦ by
          have hg2 : g z₁ ^ 2 = (2 : ℝ)⁻¹ * ∑ l : Fin r₁, ‖S_poly l z₁‖ ^ 2 :=
            Real.sq_sqrt (by positivity)
          calc g z₁ ^ 4 = (g z₁ ^ 2) ^ 2 := by ring
            _ = ((2 : ℝ)⁻¹ * ∑ l : Fin r₁, ‖S_poly l z₁‖ ^ 2) ^ 2 := by rw [hg2]
            _ = (4 : ℝ)⁻¹ * (∑ l : Fin r₁, ‖S_poly l z₁‖ ^ 2) ^ 2 := by ring
            _ = (4 : ℝ)⁻¹ * ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₁,
                  ‖S_poly l₁ z₁‖ ^ 2 * ‖S_poly l₂ z₁‖ ^ 2 := by
                rw [sq, Finset.sum_mul_sum]
        simp_rw [hg_pow4]
        have hint_pair : ∀ l₁ l₂ : Fin r₁,
            Integrable (fun z₁ : Fin r₀ → Circle ↦ ‖S_poly l₁ z₁‖ ^ 2 * ‖S_poly l₂ z₁‖ ^ 2)
              (TauCeti.haarProb (Fin r₀ → Circle)) := fun l₁ l₂ ↦
          integrable_of_cont_haarProb (((hS_cont l₁).norm.pow 2).mul ((hS_cont l₂).norm.pow 2))
        have hint_row : ∀ l₁ : Fin r₁,
            Integrable (fun z₁ : Fin r₀ → Circle ↦
                ∑ l₂ : Fin r₁, ‖S_poly l₁ z₁‖ ^ 2 * ‖S_poly l₂ z₁‖ ^ 2)
              (TauCeti.haarProb (Fin r₀ → Circle)) := fun l₁ ↦
          integrable_of_cont_haarProb
            (continuous_finsetSum Finset.univ fun l₂ _ ↦
              ((hS_cont l₁).norm.pow 2).mul ((hS_cont l₂).norm.pow 2))
        rw [integral_const_mul, integral_finsetSum Finset.univ fun l₁ _ ↦ hint_row l₁]
        have hrow_eq : ∀ l₁ : Fin r₁,
            ∫ z₁ : Fin r₀ → Circle,
                (∑ l₂ : Fin r₁, ‖S_poly l₁ z₁‖ ^ 2 * ‖S_poly l₂ z₁‖ ^ 2)
                ∂TauCeti.haarProb (Fin r₀ → Circle) =
              ∑ l₂ : Fin r₁,
                (((omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ)) ×ˢ
                    omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ))).filter
                  fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2).card : ℝ) := fun l₁ ↦ by
          rw [integral_finsetSum Finset.univ fun l₂ _ ↦ hint_pair l₁ l₂]
          refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
          exact integral_norm_sq_mul_omegaShell_pi rfl (hy_div_le l₁) (hy_div_le l₂)
        simp_rw [hrow_eq]
        let Q_Y := (omegaShell j Y ×ˢ omegaShell j Y ×ˢ omegaShell j Y ×ˢ omegaShell j Y).filter
          fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2
        have hswap_quad :
            ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₁,
                (((omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ)) ×ˢ
                    omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ))).filter
                  fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2).card : ℝ) =
              ∑ q ∈ Q_Y,
                ((Finset.univ.filter fun l₁ : Fin r₁ ↦
                    q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                      q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ))).card : ℝ) *
                ((Finset.univ.filter fun l₂ : Fin r₁ ↦
                    q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                      q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ))).card : ℝ) := by
          have hcard_l : ∀ l₁ l₂ : Fin r₁,
              (((omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ)) ×ˢ
                  omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ))).filter
                fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2).card : ℝ) =
              ∑ q ∈ Q_Y,
                (if q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                      q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) then (1 : ℝ) else 0) *
                (if q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                      q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ)) then (1 : ℝ) else 0) := by
            intro l₁ l₂
            have hy₁ : omegaShell j (x / (p_of l₁ : ℝ)) ⊆ omegaShell j Y :=
              omegaShell_mono (hy_div_le l₁)
            have hy₂ : omegaShell j (x / (p_of l₂ : ℝ)) ⊆ omegaShell j Y :=
              omegaShell_mono (hy_div_le l₂)
            have hsub_Q :
                ((omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ)) ×ˢ
                    omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ))).filter
                  fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2) =
                Q_Y.filter fun q ↦
                  (q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                    q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ))) ∧
                  (q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                    q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ))) := by
              ext ⟨b₁, b₂, b₃, b₄⟩
              simp only [Q_Y, Finset.mem_filter, Finset.mem_product]
              constructor
              · rintro ⟨⟨hb₁, hb₂, hb₃, hb₄⟩, hmul⟩
                exact ⟨⟨⟨hy₁ hb₁, hy₂ hb₂, hy₁ hb₃, hy₂ hb₄⟩, hmul⟩, ⟨hb₁, hb₃⟩, ⟨hb₂, hb₄⟩⟩
              · rintro ⟨⟨_, hmul⟩, ⟨hb₁, hb₃⟩, ⟨hb₂, hb₄⟩⟩
                exact ⟨⟨hb₁, hb₂, hb₃, hb₄⟩, hmul⟩
            rw [hsub_Q, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases h1 : q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) <;>
              by_cases h2 : q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ)) <;>
              simp only [h1, h2, Nat.cast_one, Nat.cast_zero, and_true, and_false,
                ↓reduceIte, mul_one, mul_zero]
          simp_rw [hcard_l]
          have hinner_comm : ∀ q ∈ Q_Y,
              (∑ l₁ : Fin r₁, ∑ l₂ : Fin r₁,
                (if q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                      q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) then (1 : ℝ) else 0) *
                (if q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                      q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ)) then (1 : ℝ) else 0)) =
              ((Finset.univ.filter fun l₁ : Fin r₁ ↦
                  q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                    q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ))).card : ℝ) *
              ((Finset.univ.filter fun l₂ : Fin r₁ ↦
                  q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                    q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ))).card : ℝ) := by
            intro q _
            rw [← Finset.sum_mul_sum]
            congr 1 <;> rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcomm1 :
              (∑ l₁ : Fin r₁, ∑ l₂ : Fin r₁, ∑ q ∈ Q_Y,
                (if q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                      q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) then (1 : ℝ) else 0) *
                (if q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                      q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ)) then (1 : ℝ) else 0)) =
              ∑ l₁ : Fin r₁, ∑ q ∈ Q_Y, ∑ l₂ : Fin r₁,
                (if q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                      q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) then (1 : ℝ) else 0) *
                (if q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                      q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ)) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [hcomm1, Finset.sum_comm]
          exact Finset.sum_congr rfl hinner_comm
        have hpair_pi_le : ∀ {a b : ℕ}, a ∈ omegaShell j Y → b ∈ omegaShell j Y →
            ((Finset.univ.filter fun l : Fin r₁ ↦
                a ∈ omegaShell j (x / (p_of l : ℝ)) ∧
                  b ∈ omegaShell j (x / (p_of l : ℝ))).card : ℝ) ≤
              3 * (x / Real.log x) * (max a b : ℝ)⁻¹ := by
          intro a b ha hb
          have ha_pos := (mem_omegaShell.mp ha).1
          have hb_pos := (mem_omegaShell.mp hb).1
          have ha_Y := (mem_omegaShell.mp ha).2.1
          have hb_Y := (mem_omegaShell.mp hb).2.1
          have hm_pos : (0 : ℝ) < (max a b : ℝ) := by
            exact_mod_cast lt_of_lt_of_le ha_pos (le_max_left a b)
          have hm_le_Y : (max a b : ℝ) ≤ Y := max_le ha_Y hb_Y
          have hxm_ge_Y : Y ≤ x / (max a b : ℝ) := by
            rw [le_div_iff₀ hm_pos]
            calc Y * (max a b : ℝ) ≤ Y * Y := mul_le_mul_of_nonneg_left hm_le_Y hY_pos.le
              _ = x := Real.mul_self_sqrt hx_pos.le
          have hxm_X₁ : X₁ ≤ x / (max a b : ℝ) := hY_X₁.trans hxm_ge_Y
          have hcard_le :
              (Finset.univ.filter fun l : Fin r₁ ↦
                  a ∈ omegaShell j (x / (p_of l : ℝ)) ∧
                    b ∈ omegaShell j (x / (p_of l : ℝ))).card ≤
                Nat.primeCounting ⌊x / (max a b : ℝ)⌋₊ := by
            rw [← Nat.primesLE_card_eq_primeCounting]
            refine Finset.card_le_card_of_injOn p_of ?_ ?_
            · intro l hl
              rw [Finset.mem_coe, Finset.mem_filter] at hl
              have hap := (mem_omegaShell.mp hl.2.1).2.1
              have hbp := (mem_omegaShell.mp hl.2.2).2.1
              have hpl_pos : (0 : ℝ) < (p_of l : ℝ) := by exact_mod_cast (prime_nthPrime _).pos
              have hp_a : (p_of l : ℝ) ≤ x / (a : ℝ) := by
                rw [le_div_iff₀ hpl_pos, mul_comm] at hap
                exact (le_div_iff₀ (by exact_mod_cast ha_pos)).mpr hap
              have hp_b : (p_of l : ℝ) ≤ x / (b : ℝ) := by
                rw [le_div_iff₀ hpl_pos, mul_comm] at hbp
                exact (le_div_iff₀ (by exact_mod_cast hb_pos)).mpr hbp
              have hp_max : (p_of l : ℝ) ≤ x / (max a b : ℝ) := by
                rcases le_total (a : ℝ) (b : ℝ) with hab | hba
                · rw [max_eq_right hab]; exact hp_b
                · rw [max_eq_left hba]; exact hp_a
              exact Finset.mem_coe.mpr (Nat.mem_primesLE.mpr
                ⟨Nat.le_floor hp_max, prime_nthPrime _⟩)
            · intro l₁ _ l₂ _ heq
              have hval : r₀ + l₁.val = r₀ + l₂.val := nthPrime_strictMono.injective heq
              exact Fin.ext (by omega)
          have hpi_hi := (hpi_bds (x / (max a b : ℝ)) hxm_X₁).2
          rw [card_omegaShell_one] at hpi_hi
          have hlog_xm_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / (max a b : ℝ)) := by
            have hlogY : Real.log Y = (1 / 2 : ℝ) * Real.log x := by
              dsimp [Y]; rw [Real.log_sqrt hx_pos.le]; ring
            rw [← hlogY]
            exact Real.log_le_log hY_pos hxm_ge_Y
          have hlog_xm_pos : 0 < Real.log (x / (max a b : ℝ)) :=
            lt_of_lt_of_le (by positivity) hlog_xm_ge
          calc ((Finset.univ.filter fun l : Fin r₁ ↦
                  a ∈ omegaShell j (x / (p_of l : ℝ)) ∧
                    b ∈ omegaShell j (x / (p_of l : ℝ))).card : ℝ)
              ≤ (Nat.primeCounting ⌊x / (max a b : ℝ)⌋₊ : ℝ) := by exact_mod_cast hcard_le
            _ ≤ (3 / 2 : ℝ) * ((x / (max a b : ℝ)) / Real.log (x / (max a b : ℝ))) := hpi_hi
            _ ≤ (3 / 2 : ℝ) * ((x / (max a b : ℝ)) / ((1 / 2 : ℝ) * Real.log x)) := by
                gcongr
            _ = 3 * (x / Real.log x) * (max a b : ℝ)⁻¹ := by
                field_simp [hlogx_pos.ne', hm_pos.ne']
        have hQ_bound :
            ∑ q ∈ Q_Y,
                ((Finset.univ.filter fun l₁ : Fin r₁ ↦
                    q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                      q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ))).card : ℝ) *
                ((Finset.univ.filter fun l₂ : Fin r₁ ↦
                    q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                      q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ))).card : ℝ) ≤
              9 * (x / Real.log x) ^ 2 *
                ∑ q ∈ Q_Y, (max q.1 q.2.2.1 : ℝ)⁻¹ * (max q.2.1 q.2.2.2 : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq ↦ ?_
          obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hq
          obtain ⟨hb₁, hmem2⟩ := Finset.mem_product.mp hmem
          obtain ⟨hb₂, hmem3⟩ := Finset.mem_product.mp hmem2
          obtain ⟨hb₃, hb₄⟩ := Finset.mem_product.mp hmem3
          have h13 := hpair_pi_le hb₁ hb₃
          have h24 := hpair_pi_le hb₂ hb₄
          calc _ ≤ (3 * (x / Real.log x) * (max q.1 q.2.2.1 : ℝ)⁻¹) *
                  (3 * (x / Real.log x) * (max q.2.1 q.2.2.2 : ℝ)⁻¹) :=
                mul_le_mul h13 h24 (by positivity) (by positivity)
            _ = 9 * (x / Real.log x) ^ 2 *
                  ((max q.1 q.2.2.1 : ℝ)⁻¹ * (max q.2.1 q.2.2.2 : ℝ)⁻¹) := by ring
        have hj_le_LY2e' : (j : ℝ) ≤ Real.log (Real.log Y) / (2 * Real.exp 1) := hj_le_LY2e
        have hg_energy := sum_gcd_quad_omegaShell_energy_le Y j
        have hr_term_le : ∀ r ∈ Finset.Icc 0 j,
            (∑ u ∈ omegaShell (j - r) Y, (u : ℝ)⁻¹) *
              (∑ y ∈ omegaShell (j - r) Y, (y : ℝ)⁻¹) *
              (∑ v ∈ omegaShell r Y, ∑ w ∈ omegaShell r Y, ((max v w : ℝ) ^ 2)⁻¹) ≤
            C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2 *
              (9 / (2 * Real.exp 1) ^ 2) ^ r := fun r hr ↦ by
          have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
          have hjr_le : ((j - r : ℕ) : ℝ) ≤ Real.log (Real.log Y) / (2 * Real.exp 1) :=
            (by exact_mod_cast Nat.sub_le j r : ((j - r : ℕ) : ℝ) ≤ j).trans hj_le_LY2e'
          have hu_hi := hinv_hi Y (j - r) hY_XU hjr_le
          have hshift := pow_div_factorial_sub_le hL_Y_pos hrj hj_le_LY2e'
          have hLY_le_L : Real.log (Real.log Y) ≤ L := by
            rw [hL_Y_eq]; linarith only [Real.log_two_gt_d9]
          have hu_le : ∑ u ∈ omegaShell (j - r) Y, (u : ℝ)⁻¹ ≤
              C_U * ((1 / (2 * Real.exp 1)) ^ r * (L ^ j / (j.factorial : ℝ))) := by
            have hpow_le : (Real.log (Real.log Y)) ^ j / (j.factorial : ℝ) ≤
                L ^ j / (j.factorial : ℝ) :=
              div_le_div_of_nonneg_right
                (pow_le_pow_left₀ hL_Y_pos.le hLY_le_L j) (Nat.cast_nonneg _)
            calc ∑ u ∈ omegaShell (j - r) Y, (u : ℝ)⁻¹
                ≤ C_U * ((Real.log (Real.log Y)) ^ (j - r) / ((j - r).factorial : ℝ)) := by
                  simpa only [mul_div_assoc] using hu_hi
              _ ≤ C_U * ((1 / (2 * Real.exp 1)) ^ r *
                    ((Real.log (Real.log Y)) ^ j / (j.factorial : ℝ))) :=
                  mul_le_mul_of_nonneg_left hshift hC_U_pos.le
              _ ≤ C_U * ((1 / (2 * Real.exp 1)) ^ r * (L ^ j / (j.factorial : ℝ))) := by
                  gcongr
          have hp_hi := hpair_hi Y (by linarith only [hY_16] : 1 ≤ Y) r
          calc (∑ u ∈ omegaShell (j - r) Y, (u : ℝ)⁻¹) *
                (∑ y ∈ omegaShell (j - r) Y, (y : ℝ)⁻¹) *
                (∑ v ∈ omegaShell r Y, ∑ w ∈ omegaShell r Y, ((max v w : ℝ) ^ 2)⁻¹)
              ≤ (C_U * ((1 / (2 * Real.exp 1)) ^ r * (L ^ j / (j.factorial : ℝ)))) *
                  (C_U * ((1 / (2 * Real.exp 1)) ^ r * (L ^ j / (j.factorial : ℝ)))) *
                  (C_T * 9 ^ r) := by
                refine mul_le_mul (mul_le_mul hu_le hu_le (by positivity) (by positivity))
                  hp_hi (by positivity) (by positivity)
            _ = C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2 *
                  (9 / (2 * Real.exp 1) ^ 2) ^ r := by
                have hpow_eq : ((1 / (2 * Real.exp 1)) ^ r) ^ 2 * (9 : ℝ) ^ r =
                    (9 / (2 * Real.exp 1) ^ 2) ^ r := by
                  rw [← pow_mul, mul_comm r 2, pow_mul, ← mul_pow]
                  congr 1; ring
                calc (C_U * ((1 / (2 * Real.exp 1)) ^ r * (L ^ j / (j.factorial : ℝ)))) *
                      (C_U * ((1 / (2 * Real.exp 1)) ^ r * (L ^ j / (j.factorial : ℝ)))) *
                      (C_T * 9 ^ r)
                    = C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2 *
                        (((1 / (2 * Real.exp 1)) ^ r) ^ 2 * (9 : ℝ) ^ r) := by ring
                  _ = C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2 *
                        (9 / (2 * Real.exp 1) ^ 2) ^ r := by rw [hpow_eq]
        have hgeom_sum :
            ∑ r ∈ Finset.Icc 0 j, (9 / (2 * Real.exp 1) ^ 2) ^ r ≤ (3 / 2 : ℝ) := by
          have hq_le : 9 / (2 * Real.exp 1) ^ 2 ≤ (1 / 3 : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have he27 : (27 : ℝ) ≤ (2 * Real.exp 1) ^ 2 := by
              nlinarith only [Real.exp_one_gt_d9]
            linarith only [he27]
          have hsub : Finset.Icc 0 j = Finset.range (j + 1) := by
            ext r; simp [Finset.mem_Icc, Finset.mem_range]
          calc ∑ r ∈ Finset.Icc 0 j, (9 / (2 * Real.exp 1) ^ 2) ^ r
              ≤ ∑ r ∈ Finset.Icc 0 j, (1 / 3 : ℝ) ^ r := Finset.sum_le_sum fun r _ ↦
                pow_le_pow_left₀ (by positivity) hq_le r
            _ = ∑ r ∈ Finset.range (j + 1), (1 / 3 : ℝ) ^ r := by rw [hsub]
            _ = ((1 / 3 : ℝ) ^ (j + 1) - 1) / ((1 / 3 : ℝ) - 1) :=
                geom_sum_eq (by norm_num) _
            _ = (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (j + 1)) := by ring
            _ ≤ (3 / 2 : ℝ) * 1 := by
                have hpow_nn : 0 ≤ (1 / 3 : ℝ) ^ (j + 1) := by positivity
                linarith only [hpow_nn]
            _ = 3 / 2 := mul_one _
        have hsum_Q_le :
            ∑ q ∈ Q_Y, (max q.1 q.2.2.1 : ℝ)⁻¹ * (max q.2.1 q.2.2.2 : ℝ)⁻¹ ≤
              (3 / 2 : ℝ) * C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2 := by
          calc ∑ q ∈ Q_Y, (max q.1 q.2.2.1 : ℝ)⁻¹ * (max q.2.1 q.2.2.2 : ℝ)⁻¹
              ≤ ∑ r ∈ Finset.Icc 0 j,
                  (∑ u ∈ omegaShell (j - r) Y, (u : ℝ)⁻¹) *
                  (∑ y ∈ omegaShell (j - r) Y, (y : ℝ)⁻¹) *
                  (∑ v ∈ omegaShell r Y, ∑ w ∈ omegaShell r Y, ((max v w : ℝ) ^ 2)⁻¹) := hg_energy
            _ ≤ ∑ r ∈ Finset.Icc 0 j,
                  C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2 *
                    (9 / (2 * Real.exp 1) ^ 2) ^ r := Finset.sum_le_sum hr_term_le
            _ = C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2 *
                  ∑ r ∈ Finset.Icc 0 j, (9 / (2 * Real.exp 1) ^ 2) ^ r :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2 * (3 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
            _ = (3 / 2 : ℝ) * C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2 := by ring
        calc (4 : ℝ)⁻¹ * ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₁,
                (((omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ)) ×ˢ
                    omegaShell j (x / (p_of l₁ : ℝ)) ×ˢ omegaShell j (x / (p_of l₂ : ℝ))).filter
                  fun q ↦ q.1 * q.2.1 = q.2.2.1 * q.2.2.2).card : ℝ)
            = (4 : ℝ)⁻¹ * ∑ q ∈ Q_Y,
                ((Finset.univ.filter fun l₁ : Fin r₁ ↦
                    q.1 ∈ omegaShell j (x / (p_of l₁ : ℝ)) ∧
                      q.2.2.1 ∈ omegaShell j (x / (p_of l₁ : ℝ))).card : ℝ) *
                ((Finset.univ.filter fun l₂ : Fin r₁ ↦
                    q.2.1 ∈ omegaShell j (x / (p_of l₂ : ℝ)) ∧
                      q.2.2.2 ∈ omegaShell j (x / (p_of l₂ : ℝ))).card : ℝ) := by
              rw [hswap_quad]
          _ ≤ (4 : ℝ)⁻¹ * (9 * (x / Real.log x) ^ 2 *
                ∑ q ∈ Q_Y, (max q.1 q.2.2.1 : ℝ)⁻¹ * (max q.2.1 q.2.2.2 : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hQ_bound (by positivity)
          _ ≤ (4 : ℝ)⁻¹ * (9 * (x / Real.log x) ^ 2 *
                ((3 / 2 : ℝ) * C_U ^ 2 * C_T * (L ^ j / (j.factorial : ℝ)) ^ 2)) := by
              gcongr
          _ = C₄ * S_scale ^ 2 := by
              dsimp [C₄, S_scale]; ring
      have hinterp :=
        PontryaginDual.integral_sq_pow_three_le_integral_sq_mul_integral_pow_four g hg_nn
      set I₁ := ∫ z₁ : Fin r₀ → Circle, g z₁ ∂TauCeti.haarProb (Fin r₀ → Circle)
      set I₂ := ∫ z₁ : Fin r₀ → Circle, g z₁ ^ 2 ∂TauCeti.haarProb (Fin r₀ → Circle)
      set I₄ := ∫ z₁ : Fin r₀ → Circle, g z₁ ^ 4 ∂TauCeti.haarProb (Fin r₀ → Circle)
      have hm_sel : (m : ℝ) ≤ (2 - 1) * L := by
        have h2e_ge1 : (1 : ℝ) ≤ 2 * Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hdiv : L / (2 * Real.exp 1) ≤ L := div_le_self hL_pos.le h2e_ge1
        linarith only [hm_le, hdiv]
      have hcard_sel : ((omegaShell m x).card : ℝ) ≤ c₂_sel * S_scale := by
        have h1 := (hsel x m hx_x₀ hm1 hm_sel).2
        simpa only [S_scale, hjm, Nat.add_sub_cancel, mul_div_assoc] using h1
      have hI₁_nn : 0 ≤ I₁ := integral_nonneg hg_nn
      have hI₁_sq_ge : c_main ^ 2 * ((omegaShell m x).card : ℝ) ≤ I₁ ^ 2 := by
        have hpow3 : c₂ ^ 3 * S_scale ^ 3 ≤ I₁ ^ 2 * (C₄ * S_scale ^ 2) := by
          calc c₂ ^ 3 * S_scale ^ 3 = (c₂ * S_scale) ^ 3 := by ring
            _ ≤ I₂ ^ 3 := pow_le_pow_left₀ (by positivity) hI₂_ge 3
            _ ≤ I₁ ^ 2 * I₄ := hinterp
            _ ≤ I₁ ^ 2 * (C₄ * S_scale ^ 2) :=
                mul_le_mul_of_nonneg_left hI₄_le (sq_nonneg I₁)
        have hS2_pos : 0 < S_scale ^ 2 := pow_pos hS_scale_pos 2
        have hI₁_S : c₂ ^ 3 * S_scale ≤ I₁ ^ 2 * C₄ := by
          refine le_of_mul_le_mul_right ?_ hS2_pos
          linarith only [hpow3,
            show (c₂ ^ 3 * S_scale) * S_scale ^ 2 = c₂ ^ 3 * S_scale ^ 3 by ring,
            show (I₁ ^ 2 * C₄) * S_scale ^ 2 = I₁ ^ 2 * (C₄ * S_scale ^ 2) by ring]
        have hcard_S : ((omegaShell m x).card : ℝ) / c₂_sel ≤ S_scale :=
          (div_le_iff₀ hc₂_sel_pos).mpr (by linarith only [hcard_sel])
        have h1 : (c₂ ^ 3 / C₄) * (((omegaShell m x).card : ℝ) / c₂_sel) ≤ I₁ ^ 2 := by
          have hS_le : (c₂ ^ 3 / C₄) * S_scale ≤ I₁ ^ 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hC₄_pos]
            exact hI₁_S
          exact (mul_le_mul_of_nonneg_left hcard_S (by positivity)).trans hS_le
        have hcm_sq : c_main ^ 2 = c₂ ^ 3 / (C₄ * c₂_sel) :=
          Real.sq_sqrt (by positivity)
        have hrew : c_main ^ 2 * ((omegaShell m x).card : ℝ) =
            (c₂ ^ 3 / C₄) * (((omegaShell m x).card : ℝ) / c₂_sel) := by
          rw [hcm_sq]; ring
        linarith only [h1, hrew]
      have hc_main_mul : c_main * √((omegaShell m x).card : ℝ) ≤ I₁ := by
        calc c_main * √((omegaShell m x).card : ℝ)
            = √(c_main ^ 2) * √((omegaShell m x).card : ℝ) := by
              rw [Real.sqrt_sq hc_main_pos.le]
          _ = √(c_main ^ 2 * ((omegaShell m x).card : ℝ)) :=
              (Real.sqrt_mul (sq_nonneg c_main) _).symm
          _ ≤ √(I₁ ^ 2) := Real.sqrt_le_sqrt hI₁_sq_ge
          _ = I₁ := Real.sqrt_sq hI₁_nn
      calc c * √((omegaShell m x).card : ℝ)
          ≤ c_main * √((omegaShell m x).card : ℝ) :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
              (Real.sqrt_nonneg _)
        _ ≤ I₁ := hc_main_mul
        _ ≤ steinhausFirstMoment (omegaShell m x) := hg_le_M1

end SteinhausMultiplicative

end

end

