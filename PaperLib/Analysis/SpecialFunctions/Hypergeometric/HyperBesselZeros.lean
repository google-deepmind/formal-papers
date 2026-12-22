module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBessel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Polynomial.Roots

/-!
# Positive Zeros, Aktas–Baricz–Singh Bounds, and Monotonicity of Hyper-Bessel Functions

Existence, positivity, sharp Aktas–Baricz–Singh (2019) bounds, and strict monotonicity up to the
first positive zero for `Hypergeometric.normHyperBessel σ` and `Hypergeometric.hyperBesselSeries σ`
(`m > 0`, `∀ j, -1 < σ j`):

1. Positivity on `[0, μ₁⁻¹]` via alternating term pairing on `hasSum_hyperBesselSeries`.
2. Inductive Laplace–Beta identity reducing order `m + 1` to `m` down to `Real.besselJ`.
3. First positive zero `hyperBesselFirstZero σ` and lower bound `(m + 1) * μ₁(σ)^(-1/(m+1))`.
4. Iterated Euler-shift Rolle operators `P ↦ P + a⁻¹ X P'` and Newton power sums giving the
   upper bound `(m + 1) * (μ₁(σ) - μ₂(σ))^(-1/(m+1))` and `StrictAntiOn` on `[0, j_{σ,1}]`.
5. Sharpness witness `m = 1`, `σ = ![(-1 / 2 : ℝ)]` (`Real.cos`, zero `π / 2`, `√2 < π / 2 < √3`).

## Main declarations

* Positivity & sign change: `Hypergeometric.hyperBesselSeries_pos_of_le_inv_mu1`,
  `Hypergeometric.normHyperBessel_pos_of_le_aktasBariczSingh`,
  `Hypergeometric.integral_exp_neg_mul_rpow_mul_hyperBesselSeries`,
  `Hypergeometric.exists_hyperBesselSeries_neg`.
* First zero & lower bound: `Hypergeometric.hyperBesselSeriesFirstZero`,
  `Hypergeometric.hyperBesselSeriesFirstZero_def`, `Hypergeometric.hyperBesselFirstZero`,
  `Hypergeometric.hyperBesselFirstZero_def`, `Hypergeometric.hyperBesselFirstZero_eq_mul_rpow`,
  `Hypergeometric.inv_mu1_lt_hyperBesselSeriesFirstZero`,
  `Hypergeometric.hyperBesselSeriesFirstZero_pos`, `Hypergeometric.hyperBesselSeries_firstZero`,
  `Hypergeometric.hyperBesselSeries_pos_of_lt_firstZero`, `Hypergeometric.hyperBesselFirstZero_pos`,
  `Hypergeometric.normHyperBessel_firstZero`, `Hypergeometric.hyperBessel_firstZero`,
  `Hypergeometric.normHyperBessel_pos_of_lt_firstZero`,
  `Hypergeometric.hyperBesselFirstZero_gt_aktasBariczSingh`.
* Upper bound, monotonicity & witness:
  `Hypergeometric.hyperBesselSeriesFirstZero_lt_inv_mu1_sub_mu2`,
  `Hypergeometric.hyperBesselFirstZero_lt_aktasBariczSingh`,
  `Hypergeometric.strictAntiOn_hyperBesselSeries_firstZero`,
  `Hypergeometric.strictAntiOn_normHyperBessel_firstZero`,
  `Hypergeometric.normHyperBessel_neg_one_half_eq_cos`,
  `Hypergeometric.hyperBesselFirstZero_neg_one_half`.

## References

* R B Paris, *Asymptotics of some integrals involving modified Bessel and hyper-Bessel
  functions*, arXiv:2102.02663 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped ContDiff Nat Topology

namespace Hypergeometric

/-! ### 1. Positivity on `[0, μ₁⁻¹]` via Alternating Term Pairing -/

private lemma rpow_div_succ_pow_succ {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / (m + 1))) ^ (m + 1) = x := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [← Real.rpow_natCast _ (m + 1), ← Real.rpow_mul hx,
    show (1 : ℝ) / (m + 1) * ((m + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp [hm1.ne'],
    Real.rpow_one]

private lemma rpow_neg_div_succ_eq {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 : ℝ) / (m + 1)) = x⁻¹ ^ ((1 : ℝ) / (m + 1)) := by
  rw [Real.inv_rpow hx, ← Real.rpow_neg hx, neg_div]

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ range (2 * N), f k = ∑ r ∈ range N, (f (2 * r) + f (2 * r + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

private lemma hyperBesselMu_mul_le_one {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (hyperBesselMu σ 1)⁻¹) {k : ℕ} (hk : 1 ≤ k) :
    hyperBesselMu σ k * u ≤ 1 := by
  have hmu1 := hyperBesselMu_pos hσ le_rfl
  have hle := hyperBesselMu_antitoneOn hσ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk
  calc hyperBesselMu σ k * u ≤ hyperBesselMu σ 1 * u := mul_le_mul_of_nonneg_right hle hu0
    _ ≤ hyperBesselMu σ 1 * (hyperBesselMu σ 1)⁻¹ := mul_le_mul_of_nonneg_left hu1 hmu1.le
    _ = 1 := mul_inv_cancel₀ hmu1.ne'

private lemma hyperBesselSeriesTerm_even_add_odd_nonneg {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (hyperBesselMu σ 1)⁻¹)
    (r : ℕ) :
    0 ≤ (-1 : ℝ) ^ (2 * r) * (∏ i ∈ Icc 1 (2 * r), hyperBesselMu σ i) * u ^ (2 * r) /
          ((2 * r)! : ℝ) +
        (-1 : ℝ) ^ (2 * r + 1) * (∏ i ∈ Icc 1 (2 * r + 1), hyperBesselMu σ i) *
          u ^ (2 * r + 1) / ((2 * r + 1)! : ℝ) := by
  have hfac : (((2 * r + 1)! : ℕ) : ℝ) = ((2 * r : ℝ) + 1) * ((2 * r)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hprod : 0 ≤ ∏ i ∈ Icc 1 (2 * r), hyperBesselMu σ i :=
    prod_nonneg fun i hi ↦ (hyperBesselMu_pos hσ (mem_Icc.mp hi).1).le
  have h1 := hyperBesselMu_mul_le_one hσ hu0 hu1 (by omega : 1 ≤ 2 * r + 1)
  have hden : (1 : ℝ) ≤ (2 * r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
  rw [show (-1 : ℝ) ^ (2 * r) = 1 by simp [pow_mul],
    show (-1 : ℝ) ^ (2 * r + 1) = -1 by simp [pow_succ, pow_mul],
    prod_Icc_succ_top (Nat.le_add_left 1 (2 * r)) (hyperBesselMu σ), hfac, pow_succ u (2 * r),
    show 1 * (∏ i ∈ Icc 1 (2 * r), hyperBesselMu σ i) * u ^ (2 * r) / ((2 * r)! : ℝ) +
      -1 * ((∏ i ∈ Icc 1 (2 * r), hyperBesselMu σ i) * hyperBesselMu σ (2 * r + 1)) *
        (u ^ (2 * r) * u) / (((2 * r : ℝ) + 1) * ((2 * r)! : ℝ)) =
      ((∏ i ∈ Icc 1 (2 * r), hyperBesselMu σ i) * u ^ (2 * r) / ((2 * r)! : ℝ)) *
        (1 - hyperBesselMu σ (2 * r + 1) * u / ((2 * r : ℝ) + 1)) by
      field_simp [show ((2 * r)! : ℝ) ≠ 0 by positivity,
        show ((2 * r : ℝ) + 1) ≠ 0 by positivity]; ring]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (h1.trans hden)))

private lemma hyperBesselSeriesTerm_two_three_pos {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ (hyperBesselMu σ 1)⁻¹) :
    0 < (-1 : ℝ) ^ 2 * (∏ i ∈ Icc 1 2, hyperBesselMu σ i) * u ^ 2 / ((2! : ℕ) : ℝ) +
        (-1 : ℝ) ^ 3 * (∏ i ∈ Icc 1 3, hyperBesselMu σ i) * u ^ 3 / ((3! : ℕ) : ℝ) := by
  have hprod2 : 0 < ∏ i ∈ Icc 1 2, hyperBesselMu σ i :=
    prod_pos fun i hi ↦ hyperBesselMu_pos hσ (mem_Icc.mp hi).1
  have h1 := hyperBesselMu_mul_le_one hσ hu0.le hu1 (by omega : 1 ≤ 3)
  rw [prod_Icc_succ_top (a := 1) (b := 2) (by omega) (hyperBesselMu σ),
    show (-1 : ℝ) ^ 2 * (∏ i ∈ Icc 1 2, hyperBesselMu σ i) * u ^ 2 / ((2! : ℕ) : ℝ) +
      (-1 : ℝ) ^ 3 * ((∏ i ∈ Icc 1 2, hyperBesselMu σ i) * hyperBesselMu σ 3) *
        u ^ 3 / ((3! : ℕ) : ℝ) =
      ((∏ i ∈ Icc 1 2, hyperBesselMu σ i) * u ^ 2 / 2) * (1 - hyperBesselMu σ 3 * u / 3) by
      norm_num [Nat.factorial]; ring]
  exact mul_pos (by positivity) (sub_pos.mpr (by linarith))

/-- Strict positivity of `hyperBesselSeries σ u` on `[0, μ₁(σ)⁻¹]` whenever `∀ j, -1 < σ j`. -/
theorem hyperBesselSeries_pos_of_le_inv_mu1 {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (hyperBesselMu σ 1)⁻¹) :
    0 < hyperBesselSeries σ u := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · rw [hyperBesselSeries_zero]; exact zero_lt_one
  let g : ℕ → ℝ :=
    fun k ↦ (-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * u ^ k / (k ! : ℝ)
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (2 * N), g k) atTop
      (𝓝 (hyperBesselSeries σ u)) :=
    (hasSum_hyperBesselSeries σ u).tendsto_sum_nat.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hbound : ∀ᶠ N in atTop, g 2 + g 3 ≤ ∑ k ∈ range (2 * N), g k := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [sum_range_two_mul, show range N = insert 0 (insert 1 (Finset.Ico 2 N)) from by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      sum_insert (by simp), sum_insert (by simp)]
    have h0 := hyperBesselSeriesTerm_even_add_odd_nonneg hσ hu_pos.le hu1 0
    have hrest : 0 ≤ ∑ r ∈ Finset.Ico 2 N, (g (2 * r) + g (2 * r + 1)) :=
      sum_nonneg fun r _ ↦ hyperBesselSeriesTerm_even_add_odd_nonneg hσ hu_pos.le hu1 r
    have h1 : g (2 * 1) + g (2 * 1 + 1) = g 2 + g 3 := by norm_num
    dsimp only [g] at h0 h1 ⊢; linarith
  exact lt_of_lt_of_le (hyperBesselSeriesTerm_two_three_pos hσ hu_pos hu1)
    (ge_of_tendsto htend hbound)

/-- Strict positivity of `normHyperBessel σ x` on
`[0, (m + 1) * μ₁(σ) ^ (-1 / (m + 1))]` whenever `∀ j, -1 < σ j`. -/
theorem normHyperBessel_pos_of_le_aktasBariczSingh {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ ((m : ℝ) + 1) * (hyperBesselMu σ 1) ^ (-(1 : ℝ) / (m + 1))) :
    0 < normHyperBessel σ x := by
  rw [normHyperBessel_eq_hyperBesselSeries]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmu1 := hyperBesselMu_pos hσ le_rfl
  have hxdiv : x / ((m : ℝ) + 1) ≤ (hyperBesselMu σ 1) ^ (-(1 : ℝ) / (m + 1)) :=
    (div_le_iff₀ hm1).mpr (by linarith)
  have hpow := pow_le_pow_left₀ (div_nonneg hx0 hm1.le) hxdiv (m + 1)
  rw [rpow_neg_div_succ_eq hmu1.le, rpow_div_succ_pow_succ (inv_pos.mpr hmu1).le] at hpow
  exact hyperBesselSeries_pos_of_le_inv_mu1 hσ (pow_nonneg (div_nonneg hx0 hm1.le) _) hpow

/-! ### 2. Inductive Laplace–Beta Identity and Sign Change -/

private lemma prod_Icc_hyperBesselMu_mul_gamma {m : ℕ} {σ : Fin (m + 1) → ℝ}
    (hσ : ∀ j : Fin (m + 1), -1 < σ j) (k : ℕ) :
    (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * Real.Gamma (σ (Fin.last m) + 1 + (k : ℝ)) =
      (∏ i ∈ Icc 1 k, hyperBesselMu (fun j : Fin m ↦ σ j.castSucc) i) *
        Real.Gamma (σ (Fin.last m) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : hyperBesselMu σ (k + 1) =
        hyperBesselMu (fun j : Fin m ↦ σ j.castSucc) (k + 1) *
          (σ (Fin.last m) + ((k + 1 : ℕ) : ℝ))⁻¹ := by
      simp only [hyperBesselMu_apply]
      exact Fin.prod_univ_castSucc (fun j : Fin (m + 1) ↦ (σ j + ((k + 1 : ℕ) : ℝ))⁻¹)
    have hpos : 0 < σ (Fin.last m) + 1 + (k : ℝ) := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith [hσ (Fin.last m)]
    have hne : σ (Fin.last m) + ((k + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; linarith
    have hgam : Real.Gamma (σ (Fin.last m) + 1 + ((k + 1 : ℕ) : ℝ)) =
        (σ (Fin.last m) + ((k + 1 : ℕ) : ℝ)) * Real.Gamma (σ (Fin.last m) + 1 + (k : ℝ)) := by
      rw [show σ (Fin.last m) + 1 + ((k + 1 : ℕ) : ℝ) = (σ (Fin.last m) + 1 + (k : ℝ)) + 1 by
        push_cast; ring, Real.Gamma_add_one hpos.ne']
      congr 1; push_cast; ring
    rw [prod_Icc_succ_top (Nat.le_add_left 1 k) (hyperBesselMu σ),
      prod_Icc_succ_top (Nat.le_add_left 1 k) (hyperBesselMu (fun j : Fin m ↦ σ j.castSucc)),
      hsplit, hgam]
    calc _ = ((∏ i ∈ Icc 1 k, hyperBesselMu σ i) * Real.Gamma (σ (Fin.last m) + 1 + (k : ℝ))) *
          hyperBesselMu (fun j : Fin m ↦ σ j.castSucc) (k + 1) *
          ((σ (Fin.last m) + ((k + 1 : ℕ) : ℝ))⁻¹ * (σ (Fin.last m) + ((k + 1 : ℕ) : ℝ))) := by
          ring
      _ = _ := by rw [ih, inv_mul_cancel₀ hne]; ring

private lemma exists_bound_prod_hyperBesselMu {m : ℕ} {σ : Fin (m + 1) → ℝ}
    (hσ : ∀ j : Fin (m + 1), -1 < σ j) (u : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * |u| ^ k ≤ C * (1 / 2 : ℝ) ^ k := by
  set M : ℝ := 2 * (|u| + 1)
  have hM : 0 < M := by positivity
  set K : ℕ := max 2 (Nat.ceil (M - σ (Fin.last m)) + 1)
  let f : ℕ → ℝ := fun i ↦ M * hyperBesselMu σ i
  have hf_nn : ∀ i, 1 ≤ i → 0 ≤ f i := fun i hi ↦ mul_nonneg hM.le (hyperBesselMu_pos hσ hi).le
  have hf_le : ∀ i, K ≤ i → f i ≤ 1 := fun i hi ↦ by
    have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast le_trans (le_max_left _ _) hi
    have hiM : M - σ (Fin.last m) ≤ i := (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hi))
    have hsplit : hyperBesselMu σ i =
        (∏ j : Fin m, (σ j.castSucc + (i : ℝ))⁻¹) * (σ (Fin.last m) + (i : ℝ))⁻¹ := by
      simp only [hyperBesselMu_apply]
      exact Fin.prod_univ_castSucc (fun j : Fin (m + 1) ↦ (σ j + (i : ℝ))⁻¹)
    have hprod : ∏ j : Fin m, (σ j.castSucc + (i : ℝ))⁻¹ ≤ 1 := prod_le_one₀
      (fun j _ ↦ inv_nonneg.mpr (by linarith [hσ j.castSucc]))
      (fun j _ ↦ inv_le_one_of_one_le₀ (by linarith [hσ j.castSucc]))
    have hmu : hyperBesselMu σ i ≤ M⁻¹ := by
      rw [hsplit]; simpa using mul_le_mul hprod (inv_anti₀ hM (by linarith))
        (inv_nonneg.mpr (by linarith)) zero_le_one
    exact (mul_le_mul_of_nonneg_left hmu hM.le).trans_eq (mul_inv_cancel₀ hM.ne')
  let C : ℝ := ∏ i ∈ Icc 1 K, max (f i) 1
  have hC1 : 1 ≤ C := one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hbd : ∀ k : ℕ, ∏ i ∈ Icc 1 k, f i ≤ C := fun k ↦ by
    induction k with
    | zero => simpa using hC1
    | succ k ih =>
      by_cases hk : k + 1 ≤ K
      · exact (prod_le_prod₀ (fun i hi ↦ hf_nn i (mem_Icc.mp hi).1) fun _ _ ↦
          le_max_left _ _).trans (prod_le_prod_of_subset_of_one_le₀ (Icc_subset_Icc_right hk)
            (fun _ _ ↦ le_trans zero_le_one (le_max_right _ _)) fun _ _ _ ↦ le_max_right _ _)
      · rw [prod_Icc_succ_top (Nat.le_add_left 1 k) f]
        simpa using mul_le_mul ih (hf_le (k + 1) (by omega)) (hf_nn _ (by omega)) (by positivity)
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  have hfac : ∏ i ∈ Icc 1 k, f i = M ^ k * ∏ i ∈ Icc 1 k, hyperBesselMu σ i := by
    simp only [f, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hmu : ∏ i ∈ Icc 1 k, hyperBesselMu σ i ≤ C * M⁻¹ ^ k := by
    have := hbd k; rw [hfac] at this
    rwa [inv_pow, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  calc (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * |u| ^ k
      ≤ (C * M⁻¹ ^ k) * (|u| + 1) ^ k := mul_le_mul hmu
        (pow_le_pow_left₀ (abs_nonneg u) (by linarith) k) (by positivity) (by positivity)
    _ = C * (1 / 2 : ℝ) ^ k := by
        rw [mul_assoc, ← mul_pow]; congr 2; dsimp [M]; field_simp [show |u| + 1 ≠ 0 by positivity]

/-- **Inductive Laplace–Beta identity** for `hyperBesselSeries`: integrating out the last
parameter `σ (Fin.last m)` reduces the order from `m + 1` to `m`. -/
theorem integral_exp_neg_mul_rpow_mul_hyperBesselSeries {m : ℕ} {σ : Fin (m + 1) → ℝ}
    (hσ : ∀ j : Fin (m + 1), -1 < σ j) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (σ (Fin.last m)) * hyperBesselSeries σ (u * t) =
      Real.Gamma (σ (Fin.last m) + 1) * hyperBesselSeries (fun j : Fin m ↦ σ j.castSucc) u := by
  set ν : ℝ := σ (Fin.last m)
  have hν : -1 < ν := hσ (Fin.last m)
  obtain ⟨C, hC, hC_bd⟩ := exists_bound_prod_hyperBesselMu hσ u
  let F : ℕ → ℝ → ℝ := fun k t ↦ Real.exp (-t) * t ^ ν *
    ((-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * (u * t) ^ k / (k ! : ℝ))
  let bound : ℕ → ℝ → ℝ := fun k t ↦ C * (Real.exp (-t) * t ^ ν) * ((t / 2) ^ k / (k ! : ℝ))
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (F k) (Set.Ioi (0 : ℝ)) := fun t (ht : 0 < t) ↦
      (((Real.continuous_exp.continuousAt.comp continuousAt_neg).mul
        (continuousAt_id.rpow_const (Or.inl ht.ne'))).mul
        ((continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).pow k)).div_const
          _)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_le (k : ℕ) : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖F k t‖ ≤ bound k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hmu_nn : 0 ≤ ∏ i ∈ Icc 1 k, hyperBesselMu σ i :=
      prod_nonneg fun i hi ↦ (hyperBesselMu_pos hσ (mem_Icc.mp hi).1).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos ht _), abs_div, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg hmu_nn, abs_pow, abs_mul, abs_of_pos ht, mul_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (k ! : ℝ))]
    have hbd := hC_bd k
    have hmul : (Real.exp (-t) * t ^ ν) *
        ((∏ i ∈ Icc 1 k, hyperBesselMu σ i) * (|u| ^ k * t ^ k) / (k ! : ℝ)) ≤
        (Real.exp (-t) * t ^ ν) * ((C * (1 / 2 : ℝ) ^ k) * t ^ k / (k ! : ℝ)) := by
      rw [← mul_assoc (∏ i ∈ Icc 1 k, hyperBesselMu σ i)]; gcongr
    refine hmul.trans_eq ?_; dsimp [bound]; rw [div_eq_mul_inv t 2, mul_pow, one_div]; ring
  have hbound_int : Integrable (fun t : ℝ ↦ ∑' k : ℕ, bound k t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have htsum : (fun t : ℝ ↦ ∑' k : ℕ, bound k t) =
        fun t : ℝ ↦ C * (Real.exp (-((1 / 2 : ℝ) * t)) * t ^ ((ν + 1) - 1)) := by
      ext t
      have hexp : ∑' k : ℕ, (t / 2) ^ k / (k ! : ℝ) = Real.exp (t / 2) := by
        rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (t / 2)).tsum_eq
      rw [tsum_mul_left, hexp, show C * (Real.exp (-t) * t ^ ν) * Real.exp (t / 2) =
          C * ((Real.exp (-t) * Real.exp (t / 2)) * t ^ ν) by ring, ← Real.exp_add]
      congr 2 <;> ring_nf
    rw [htsum]
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (f := fun s : ℝ ↦ Real.exp (-s) * s ^ ((ν + 1) - 1)) 0 (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by simpa using Real.GammaIntegral_convergent (s := ν + 1) (by linarith))
    refine IntegrableOn.congr_fun (hcomp.const_mul (C * (1 / 2 : ℝ) ^ (-ν)))
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    rw [Real.mul_rpow (by positivity) ht.le, show ν + 1 - 1 = ν by ring,
      show C * (1 / 2 : ℝ) ^ (-ν) * (Real.exp (-((1 / 2 : ℝ) * t)) *
        ((1 / 2 : ℝ) ^ ν * t ^ ν)) = C * (((1 / 2 : ℝ) ^ (-ν) * (1 / 2 : ℝ) ^ ν) *
        (Real.exp (-((1 / 2 : ℝ) * t)) * t ^ ν)) by ring,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), neg_add_cancel, Real.rpow_zero, one_mul]
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun t ↦ (Real.summable_pow_div_factorial (t / 2)).mul_left _)
    hbound_int (Eventually.of_forall fun t ↦ (hasSum_hyperBesselSeries σ (u * t)).mul_left _)
  have hterm (k : ℕ) : ∫ t in Set.Ioi (0 : ℝ), F k t = Real.Gamma (ν + 1) *
      ((-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu (fun j : Fin m ↦ σ j.castSucc) i) *
        u ^ k / (k ! : ℝ)) := by
    have hF_eq : Set.EqOn (F k) (fun t : ℝ ↦
        ((-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * u ^ k / (k ! : ℝ)) *
          (t ^ ((ν + 1 + (k : ℝ)) - 1) * Real.exp (-(1 * t)))) (Set.Ioi 0) :=
      fun t (ht : 0 < t) ↦ by
        dsimp only [F]; rw [mul_pow, ← Real.rpow_natCast t k, one_mul,
          show t ^ ((ν + 1 + (k : ℝ)) - 1) = t ^ ν * t ^ (k : ℝ) by
            rw [← Real.rpow_add ht]; congr 1; ring]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hF_eq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith [k.cast_nonneg (α := ℝ)]) one_pos,
      div_one, Real.one_rpow, one_mul]
    have hmul := prod_Icc_hyperBesselMu_mul_gamma hσ k
    dsimp only [ν] at hmul ⊢
    rw [show ((-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * u ^ k / (k ! : ℝ)) *
        Real.Gamma (σ (Fin.last m) + 1 + (k : ℝ)) = (-1 : ℝ) ^ k *
        ((∏ i ∈ Icc 1 k, hyperBesselMu σ i) * Real.Gamma (σ (Fin.last m) + 1 + (k : ℝ))) *
        u ^ k / (k ! : ℝ) by ring, hmul]; ring
  exact hdom.unique (by
    simp_rw [hterm]
    exact (hasSum_hyperBesselSeries (fun j : Fin m ↦ σ j.castSucc) u).mul_left _)

private lemma exists_besselJ_pos_and_neg_of_neg_half_lt {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ 0 < Real.besselJ ν x₁ ∧ Real.besselJ ν x₂ < 0 := by
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le hν 1
  have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set B : ℝ := max 1 (2 * C / Real.sqrt (2 / Real.pi) + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB2 : 2 * C / Real.sqrt (2 / Real.pi) < B := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt ((B - (ν * Real.pi / 2 + Real.pi / 4)) / (2 * Real.pi))
  set x₁ : ℝ := (2 * (k : ℝ)) * Real.pi + ν * Real.pi / 2 + Real.pi / 4
  set x₂ : ℝ := (2 * (k : ℝ) + 1) * Real.pi + ν * Real.pi / 2 + Real.pi / 4
  have hx₁_ge : B ≤ x₁ := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk; dsimp [x₁]; linarith
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₁_lt : x₁ < x₂ := by dsimp [x₁, x₂]; linarith [Real.pi_pos]
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans hx₁_lt
  have herr (x : ℝ) (hx : B ≤ x) : C * x ^ (-2 : ℝ) < Real.sqrt (2 / Real.pi) := by
    have hB_pos : 0 < B := zero_lt_one.trans_le hB1
    have hx1 : 1 ≤ x := hB1.trans hx
    have hdiv : C * x ^ (-2 : ℝ) ≤ C / B := by
      rw [Real.rpow_neg (hB_pos.trans_le hx).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hC hB_pos (hx.trans (by nlinarith))
    have hCB : C / B < Real.sqrt (2 / Real.pi) / 2 := by
      rw [div_lt_div_iff₀ hB_pos two_pos]; have := (div_lt_iff₀ hsqrt_pos).mp hB2; linarith
    linarith
  have hcos_at (y s : ℝ) (hy : 0 < y) (hc : Real.cos (y - ν * Real.pi / 2 - Real.pi / 4) = s)
      (hs : Real.sin (y - ν * Real.pi / 2 - Real.pi / 4) = 0) :
      Real.hankelCosApprox ν 1 y = s * Real.sqrt (2 / Real.pi) * y ^ (-(1 / 2 : ℝ)) := by
    rw [Real.hankelCosApprox_def, Real.hankelEvenPoly_def, Real.hankelOddPoly_def, sum_range_one,
      sum_range_one, Real.hankelPhase_def,
      show (-1 : ℝ) ^ 0 * Real.hankelCoeff ν 0 * (y ^ (2 * 0))⁻¹ = 1 by
        rw [Real.hankelCoeff_zero]; norm_num,
      hc, hs, zero_mul, sub_zero, show 2 / (Real.pi * y) = (2 / Real.pi) * y⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow y, Real.rpow_neg hy.le]
    ring
  have hcos1 := hcos_at x₁ 1 hx₁_pos
    (by rw [show x₁ - ν * Real.pi / 2 - Real.pi / 4 = (k : ℝ) * (2 * Real.pi) by
      dsimp [x₁]; ring, Real.cos_nat_mul_two_pi])
    (by rw [show x₁ - ν * Real.pi / 2 - Real.pi / 4 = (k : ℝ) * (2 * Real.pi) by
      dsimp [x₁]; ring]; simpa using Real.sin_add_nat_mul_two_pi 0 k)
  have hcos2 := hcos_at x₂ (-1) hx₂_pos
    (by rw [show x₂ - ν * Real.pi / 2 - Real.pi / 4 = Real.pi + (k : ℝ) * (2 * Real.pi) by
      dsimp [x₂]; ring, Real.cos_add_nat_mul_two_pi, Real.cos_pi])
    (by rw [show x₂ - ν * Real.pi / 2 - Real.pi / 4 = Real.pi + (k : ℝ) * (2 * Real.pi) by
      dsimp [x₂]; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi])
  have hpow (y : ℝ) (hy : 0 < y) :
      y ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) = y ^ (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have hJ1 : 0 < Real.besselJ ν x₁ := by
    have h1 := (abs_sub_le_iff.mp (hbd x₁ (hB1.trans hx₁_ge))).2
    rw [hcos1, hpow x₁ hx₁_pos] at h1
    linarith [mul_pos (sub_pos.mpr (herr x₁ hx₁_ge)) (Real.rpow_pos_of_pos hx₁_pos (-(1 / 2 : ℝ)))]
  have hJ2 : Real.besselJ ν x₂ < 0 := by
    have h2 := (abs_sub_le_iff.mp (hbd x₂ (hB1.trans (hx₁_ge.trans hx₁_lt.le)))).1
    rw [hcos2, hpow x₂ hx₂_pos] at h2
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr (herr x₂ (hx₁_ge.trans hx₁_lt.le)))
      (Real.rpow_pos_of_pos hx₂_pos (-(1 / 2 : ℝ)))]
  exact ⟨x₁, x₂, hx₁_pos, hx₁_lt, hJ1, hJ2⟩

private lemma hasDerivAt_rpow_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ (ν + 1) * Real.besselJ (ν + 1) y)
      (x ^ (ν + 1) * Real.besselJ ν x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (ν + 1)) ((ν + 1) * x ^ ν) x := by
    simpa [add_sub_cancel_right] using (hasDerivAt_id' x).rpow_const (p := ν + 1) (Or.inl hx.ne')
  refine (hpow.mul (Real.hasDerivAt_besselJ (ν + 1) hx)).congr_deriv ?_
  have hrec := Real.two_mul_self_mul_besselJ (ν + 1) x
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec
  rw [show ν + 1 + 1 = ν + 2 by ring, Real.rpow_add hx, Real.rpow_one]
  have h1 : (ν + 1) * x ^ ν * Real.besselJ (ν + 1) x +
      (x ^ ν * x) * ((ν + 1) / x * Real.besselJ (ν + 1) x - Real.besselJ (ν + 2) x) =
      x ^ ν * (2 * (ν + 1) * Real.besselJ (ν + 1) x - x * Real.besselJ (ν + 2) x) := by
    field_simp [hx.ne']; ring
  rw [h1]; linear_combination x ^ ν * hrec

private lemma exists_besselJ_neg_of_neg_one_lt {ν : ℝ} (hν : -1 < ν) :
    ∃ x : ℝ, 0 < x ∧ Real.besselJ ν x < 0 := by
  by_cases hhalf : -1 / 2 < ν
  · obtain ⟨_, x₂, hx₁, hxlt, _, hJ2⟩ := exists_besselJ_pos_and_neg_of_neg_half_lt hhalf
    exact ⟨x₂, hx₁.trans hxlt, hJ2⟩
  · obtain ⟨x₁, x₂, hx₁, hxlt, hJ1, hJ2⟩ :=
      exists_besselJ_pos_and_neg_of_neg_half_lt (by linarith : -1 / 2 < ν + 1)
    let g : ℝ → ℝ := fun y ↦ y ^ (ν + 1) * Real.besselJ (ν + 1) y
    have hcont : ContinuousOn g (Set.Icc x₁ x₂) := fun y hy ↦
      (hasDerivAt_rpow_mul_besselJ ν (hx₁.trans_le hy.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun y ↦ y ^ (ν + 1) * Real.besselJ ν y) hxlt hcont
      (fun y hy ↦ hasDerivAt_rpow_mul_besselJ ν (hx₁.trans hy.1))
    have hc_pos : 0 < c := hx₁.trans hc.1
    have hslope_neg : c ^ (ν + 1) * Real.besselJ ν c < 0 := by
      rw [hslope]
      exact div_neg_of_neg_of_pos (sub_neg.mpr ((mul_neg_of_pos_of_neg
        (Real.rpow_pos_of_pos (hx₁.trans hxlt) _) hJ2).trans
        (mul_pos (Real.rpow_pos_of_pos hx₁ _) hJ1))) (sub_pos.mpr hxlt)
    exact ⟨c, hc_pos, (mul_neg_iff.mp hslope_neg).resolve_right
      (fun ⟨h, _⟩ ↦ (Real.rpow_pos_of_pos hc_pos _).not_ge h.le) |>.2⟩

/-- For every order `m > 0` and parameter tuple `σ : Fin m → ℝ` with `∀ j, -1 < σ j`,
`hyperBesselSeries σ` takes strictly negative values on `(0, ∞)`. -/
theorem exists_hyperBesselSeries_neg {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    ∃ u : ℝ, 0 < u ∧ hyperBesselSeries σ u < 0 := by
  induction m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨x, hx, hJ⟩ := exists_besselJ_neg_of_neg_one_lt (hσ 0)
      have hid := rpow_mul_normHyperBessel_finOne (ν := σ 0)
        (fun n : ℕ ↦ by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith [hσ 0]) x
      rw [show ![σ 0] = σ from by ext j; fin_cases j; rfl,
        normHyperBessel_eq_hyperBesselSeries] at hid
      simp only [Nat.cast_one, one_add_one_eq_two] at hid
      have hrhs : Real.Gamma (1 + σ 0) * Real.besselJ (σ 0) x < 0 :=
        mul_neg_of_pos_of_neg (Real.Gamma_pos_of_pos (by linarith [hσ 0])) hJ
      rw [← hid] at hrhs
      exact ⟨(x / 2) ^ 2, sq_pos_of_pos (half_pos hx), (mul_neg_iff.mp hrhs).resolve_right
        (fun ⟨h, _⟩ ↦ (Real.rpow_pos_of_pos (half_pos hx) _).not_ge h.le) |>.2⟩
    | succ k =>
      by_contra! hnonneg
      obtain ⟨u, hu_pos, hu_neg⟩ := ih (Nat.succ_pos k) fun j ↦ hσ j.castSucc
      have hint_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t) * t ^ (σ (Fin.last (k + 1))) * hyperBesselSeries σ (u * t) :=
        setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ mul_nonneg
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos ht _).le)
          (hnonneg (u * t) (mul_pos hu_pos ht))
      rw [integral_exp_neg_mul_rpow_mul_hyperBesselSeries hσ u] at hint_nn
      exact (mul_neg_of_pos_of_neg (Real.Gamma_pos_of_pos (by linarith [hσ (Fin.last (k + 1))]))
        hu_neg).not_ge hint_nn

/-! ### 3. First Positive Zero and Aktas–Baricz–Singh Lower Bound -/

/-- First positive zero of the alternating hyper-Bessel power series `hyperBesselSeries σ`. -/
def hyperBesselSeriesFirstZero {m : ℕ} (σ : Fin m → ℝ) : ℝ :=
  sInf {u : ℝ | 0 < u ∧ hyperBesselSeries σ u = 0}

/-- Definitional expansion of `Hypergeometric.hyperBesselSeriesFirstZero`. -/
theorem hyperBesselSeriesFirstZero_def {m : ℕ} (σ : Fin m → ℝ) :
    hyperBesselSeriesFirstZero σ = sInf {u : ℝ | 0 < u ∧ hyperBesselSeries σ u = 0} := by rfl

/-- First positive zero of `normHyperBessel σ` (and `hyperBessel σ` for `∀ j, -1 < σ j`). -/
def hyperBesselFirstZero {m : ℕ} (σ : Fin m → ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ normHyperBessel σ x = 0}

/-- Definitional expansion of `Hypergeometric.hyperBesselFirstZero`. -/
theorem hyperBesselFirstZero_def {m : ℕ} (σ : Fin m → ℝ) :
    hyperBesselFirstZero σ = sInf {x : ℝ | 0 < x ∧ normHyperBessel σ x = 0} := by rfl

private lemma hyperBesselSeriesFirstZero_mem {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    hyperBesselSeriesFirstZero σ ∈ {u : ℝ | 0 < u ∧ hyperBesselSeries σ u = 0} := by
  have hne : ({u : ℝ | 0 < u ∧ hyperBesselSeries σ u = 0}).Nonempty := by
    obtain ⟨u₁, hu₁_pos, hu₁_neg⟩ := exists_hyperBesselSeries_neg hm hσ
    obtain ⟨u₀, hu₀, hz⟩ := intermediate_value_Icc' hu₁_pos.le
      (continuous_hyperBesselSeries σ).continuousOn
      ⟨hu₁_neg.le, by rw [hyperBesselSeries_zero]; exact zero_le_one⟩
    exact ⟨u₀, lt_of_le_of_ne hu₀.1 fun h ↦ by
      rw [← h, hyperBesselSeries_zero] at hz; exact one_ne_zero hz, hz⟩
  have hcl : IsClosed {u : ℝ | 0 < u ∧ hyperBesselSeries σ u = 0} := by
    have hmu := inv_pos.mpr (hyperBesselMu_pos hσ le_rfl)
    have heq : {u : ℝ | 0 < u ∧ hyperBesselSeries σ u = 0} =
        Set.Ici (hyperBesselMu σ 1)⁻¹ ∩ (hyperBesselSeries σ) ⁻¹' {0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage]
      exact ⟨fun ⟨hu0, huz⟩ ↦ ⟨by_contra fun hlt ↦
        (hyperBesselSeries_pos_of_le_inv_mu1 hσ hu0.le (not_le.mp hlt).le).ne' huz, huz⟩,
        fun ⟨hu1, huz⟩ ↦ ⟨hmu.trans_le hu1, huz⟩⟩
    rw [heq]
    exact isClosed_Ici.inter (isClosed_singleton.preimage (continuous_hyperBesselSeries σ))
  rw [hyperBesselSeriesFirstZero_def]; exact hcl.csInf_mem hne ⟨0, fun (_ : ℝ) hu ↦ hu.1.le⟩

/-- Sharp lower bound `μ₁(σ)⁻¹ < hyperBesselSeriesFirstZero σ`. -/
theorem inv_mu1_lt_hyperBesselSeriesFirstZero {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    (hyperBesselMu σ 1)⁻¹ < hyperBesselSeriesFirstZero σ := by
  obtain ⟨hpos, hz⟩ := hyperBesselSeriesFirstZero_mem hm hσ
  by_contra! hle; exact (hyperBesselSeries_pos_of_le_inv_mu1 hσ hpos.le hle).ne' hz

/-- Positivity `0 < hyperBesselSeriesFirstZero σ` for `m > 0` and `∀ j, -1 < σ j`. -/
theorem hyperBesselSeriesFirstZero_pos {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : 0 < hyperBesselSeriesFirstZero σ :=
  (hyperBesselSeriesFirstZero_mem hm hσ).1

/-- Zero property `hyperBesselSeries σ (hyperBesselSeriesFirstZero σ) = 0`. -/
theorem hyperBesselSeries_firstZero {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : hyperBesselSeries σ (hyperBesselSeriesFirstZero σ) = 0 :=
  (hyperBesselSeriesFirstZero_mem hm hσ).2

/-- Strict positivity of `hyperBesselSeries σ` on `[0, hyperBesselSeriesFirstZero σ)`. -/
theorem hyperBesselSeries_pos_of_lt_firstZero {m : ℕ} {σ : Fin m → ℝ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < hyperBesselSeriesFirstZero σ) :
    0 < hyperBesselSeries σ u := by
  have hbdd : BddBelow {u : ℝ | 0 < u ∧ hyperBesselSeries σ u = 0} :=
    ⟨0, fun (_ : ℝ) hu ↦ hu.1.le⟩
  by_contra! hle
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hu0
      (continuous_hyperBesselSeries σ).continuousOn
      ⟨hlt.le, by rw [hyperBesselSeries_zero]; exact zero_le_one⟩
    have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by
      rw [← h, hyperBesselSeries_zero] at hc0; exact one_ne_zero hc0
    have hle' := csInf_le hbdd ⟨hc_pos, hc0⟩
    rw [← hyperBesselSeriesFirstZero_def] at hle'; linarith [hc.2]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 fun h ↦ by
      rw [← h, hyperBesselSeries_zero] at heq; exact one_ne_zero heq
    have hle' := csInf_le hbdd ⟨hu_pos, heq⟩
    rw [← hyperBesselSeriesFirstZero_def] at hle'; linarith

/-- Exact power relation between `hyperBesselFirstZero` and `hyperBesselSeriesFirstZero`. -/
theorem hyperBesselFirstZero_eq_mul_rpow {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    hyperBesselFirstZero σ =
      ((m : ℝ) + 1) * (hyperBesselSeriesFirstZero σ) ^ ((1 : ℝ) / (m + 1)) := by
  set u₁ := hyperBesselSeriesFirstZero σ
  have hu₁_pos := hyperBesselSeriesFirstZero_pos hm hσ
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set x₁ : ℝ := ((m : ℝ) + 1) * u₁ ^ ((1 : ℝ) / (m + 1))
  have hx₁_mem : x₁ ∈ {x : ℝ | 0 < x ∧ normHyperBessel σ x = 0} := ⟨by positivity, by
    rw [normHyperBessel_eq_hyperBesselSeries, show x₁ / ((m : ℝ) + 1) = u₁ ^ ((1 : ℝ) / (m + 1))
      by dsimp [x₁]; exact mul_div_cancel_left₀ _ hm1.ne', rpow_div_succ_pow_succ hu₁_pos.le,
      hyperBesselSeries_firstZero hm hσ]⟩
  rw [hyperBesselFirstZero_def]
  refine le_antisymm (csInf_le ⟨0, fun (_ : ℝ) hx ↦ hx.1.le⟩ hx₁_mem)
    (le_csInf ⟨x₁, hx₁_mem⟩ fun x ⟨hx_pos, hxz⟩ ↦ ?_)
  rw [normHyperBessel_eq_hyperBesselSeries] at hxz
  have hu_le : u₁ ≤ (x / ((m : ℝ) + 1)) ^ (m + 1) :=
    csInf_le ⟨0, fun (_ : ℝ) hu ↦ hu.1.le⟩ ⟨pow_pos (div_pos hx_pos hm1) _, hxz⟩
  have hrpow := Real.rpow_le_rpow hu₁_pos.le hu_le (by positivity : (0 : ℝ) ≤ 1 / (m + 1))
  rwa [← Real.rpow_natCast _ (m + 1), ← Real.rpow_mul (div_pos hx_pos hm1).le,
    show ((m + 1 : ℕ) : ℝ) * ((1 : ℝ) / (m + 1)) = 1 by push_cast; field_simp [hm1.ne'],
    Real.rpow_one, le_div_iff₀ hm1, mul_comm] at hrpow

/-- Strict positivity `0 < hyperBesselFirstZero σ` for `m > 0` and `∀ j, -1 < σ j`. -/
theorem hyperBesselFirstZero_pos {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : 0 < hyperBesselFirstZero σ := by
  rw [hyperBesselFirstZero_eq_mul_rpow hm hσ]
  have := hyperBesselSeriesFirstZero_pos hm hσ; positivity

/-- Zero property `normHyperBessel σ (hyperBesselFirstZero σ) = 0`. -/
theorem normHyperBessel_firstZero {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : normHyperBessel σ (hyperBesselFirstZero σ) = 0 := by
  rw [normHyperBessel_eq_hyperBesselSeries, hyperBesselFirstZero_eq_mul_rpow hm hσ,
    mul_div_cancel_left₀ _ (by positivity : ((m : ℝ) + 1) ≠ 0),
    rpow_div_succ_pow_succ (hyperBesselSeriesFirstZero_pos hm hσ).le,
    hyperBesselSeries_firstZero hm hσ]

/-- Zero property `hyperBessel σ (hyperBesselFirstZero σ) = 0`. -/
theorem hyperBessel_firstZero {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : hyperBessel σ (hyperBesselFirstZero σ) = 0 := by
  rw [hyperBessel_apply, normHyperBessel_firstZero hm hσ, mul_zero]

/-- Strict positivity of `normHyperBessel σ` on `[0, hyperBesselFirstZero σ)`. -/
theorem normHyperBessel_pos_of_lt_firstZero {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {x : ℝ} (hx : x ∈ Set.Ico 0 (hyperBesselFirstZero σ)) :
    0 < normHyperBessel σ x := by
  rw [normHyperBessel_eq_hyperBesselSeries]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hxdiv : x / ((m : ℝ) + 1) < (hyperBesselSeriesFirstZero σ) ^ ((1 : ℝ) / (m + 1)) :=
    (div_lt_iff₀ hm1).mpr (by simpa [hyperBesselFirstZero_eq_mul_rpow hm hσ, mul_comm] using hx.2)
  have hpow := pow_lt_pow_left₀ hxdiv (div_nonneg hx.1 hm1.le) (Nat.succ_ne_zero m)
  rw [rpow_div_succ_pow_succ (hyperBesselSeriesFirstZero_pos hm hσ).le] at hpow
  exact hyperBesselSeries_pos_of_lt_firstZero (pow_nonneg (div_nonneg hx.1 hm1.le) _) hpow

/-- **Aktas–Baricz–Singh lower bound**:
`(m + 1) * μ₁(σ) ^ (-1 / (m + 1)) < hyperBesselFirstZero σ`. -/
theorem hyperBesselFirstZero_gt_aktasBariczSingh {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    ((m : ℝ) + 1) * (hyperBesselMu σ 1) ^ (-(1 : ℝ) / (m + 1)) < hyperBesselFirstZero σ := by
  rw [hyperBesselFirstZero_eq_mul_rpow hm hσ]
  have hmu1 := hyperBesselMu_pos hσ le_rfl
  rw [rpow_neg_div_succ_eq hmu1.le]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (inv_pos.mpr hmu1).le
    (inv_mu1_lt_hyperBesselSeriesFirstZero hm hσ) (by positivity)) (by positivity)

/-! ### 4. Aktas–Baricz–Singh Upper Bound and Strict Monotonicity -/

private def eulerShiftOp (a : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P + C a⁻¹ * X * P.derivative

private lemma eulerShiftOp_coeff (a : ℝ) (P : ℝ[X]) (k : ℕ) :
    (eulerShiftOp a P).coeff k = (1 + (k : ℝ) / a) * P.coeff k := by
  rw [eulerShiftOp, coeff_add, mul_assoc, coeff_C_mul]
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma eulerShiftOp_natDegree {a : ℝ} (ha : 0 < a) (P : ℝ[X]) :
    (eulerShiftOp a P).natDegree = P.natDegree := by
  by_cases hP : P = 0
  · simp [eulerShiftOp, hP]
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [eulerShiftOp_coeff, coeff_eq_zero_of_natDegree_lt hk, mul_zero])
    (le_natDegree_of_ne_zero ?_)
  rw [eulerShiftOp_coeff]
  exact mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr hP)

private lemma eulerShiftOp_eval_zero (a : ℝ) (P : ℝ[X]) : (eulerShiftOp a P).eval 0 = P.eval 0 := by
  simp [eulerShiftOp]

private def PosRootPoly (N : ℕ) (P : ℝ[X]) : Prop :=
  ∃ r : Fin N → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧ P = ∏ i : Fin N, (1 - C (r i)⁻¹ * X)

private lemma prod_one_sub_C_inv_mul_X_eq {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ∏ i ∈ s, (1 - C (f i)⁻¹ * X) = C (∏ i ∈ s, -(f i)⁻¹) * ∏ i ∈ s, (X - C (f i)) := by
  have hfac : ∀ i ∈ s, (1 - C (f i)⁻¹ * X : ℝ[X]) = C (-(f i)⁻¹) * (X - C (f i)) := fun i hi ↦ by
    simp only [map_neg, mul_sub, neg_mul, sub_neg_eq_add, ← map_mul, inv_mul_cancel₀ (hf i hi),
      map_one]; ring
  rw [prod_congr rfl hfac, prod_mul_distrib, map_prod]

private lemma posRootPoly_eval_zero {N : ℕ} {P : ℝ[X]} (hP : PosRootPoly N P) : P.eval 0 = 1 := by
  obtain ⟨r, _, _, rfl⟩ := hP; simp [eval_prod]

private lemma posRootPoly_natDegree {N : ℕ} {P : ℝ[X]} (hP : PosRootPoly N P) :
    P.natDegree = N := by
  obtain ⟨r, _, hr_pos, rfl⟩ := hP
  rw [prod_one_sub_C_inv_mul_X_eq univ fun i _ ↦ (hr_pos i).ne']
  have hc : (∏ i : Fin N, -(r i)⁻¹) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ neg_ne_zero.mpr (inv_ne_zero (hr_pos i).ne')
  rw [natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card, card_fin]

private lemma eulerShiftOp_posRootPoly {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) {P : ℝ[X]}
    (hP : PosRootPoly N P) : PosRootPoly N (eulerShiftOp a P) := by
  cases N with
  | zero => omega
  | succ n =>
    have hP0 := posRootPoly_eval_zero hP
    have hP_deg := posRootPoly_natDegree hP
    obtain ⟨r, hr_mono, hr_pos, rfl⟩ := hP
    let Q : ℝ[X] := eulerShiftOp a (∏ i : Fin (n + 1), (1 - C (r i)⁻¹ * X))
    have hQ0 : Q.eval 0 = 1 := by rw [eulerShiftOp_eval_zero, hP0]
    have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0
    have hQ_deg : Q.natDegree = n + 1 := by rw [eulerShiftOp_natDegree ha, hP_deg]
    have hPr : ∀ i : Fin (n + 1), (∏ j : Fin (n + 1), (1 - C (r j)⁻¹ * X)).eval (r i) = 0 :=
      fun i ↦ by rw [eval_prod]; exact prod_eq_zero (mem_univ i) (by simp [(hr_pos i).ne'])
    let f : ℝ → ℝ := fun x ↦ x ^ a * (∏ j : Fin (n + 1), (1 - C (r j)⁻¹ * X)).eval x
    have hf_cont : Continuous f :=
      (continuous_iff_continuousAt.mpr fun x ↦ Real.continuousAt_rpow_const x a (Or.inr ha.le)).mul
        (∏ j : Fin (n + 1), (1 - C (r j)⁻¹ * X)).differentiable.continuous
    have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (x ^ (a - 1) * a * Q.eval x) x := fun x hx ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ a) (a * x ^ (a - 1)) x := by
        simpa using (hasDerivAt_id' x).rpow_const (p := a) (Or.inl hx.ne')
      refine (h1.mul ((∏ j : Fin (n + 1), (1 - C (r j)⁻¹ * X)).hasDerivAt x)).congr_deriv ?_
      have hxa : x ^ a = x ^ (a - 1) * x := by
        simpa [sub_add_cancel, Real.rpow_one] using Real.rpow_add hx (a - 1) 1
      simp only [Q, eulerShiftOp, eval_add, eval_mul, eval_C, eval_X]
      rw [hxa]; field_simp [ha.ne']
    have hrolle : ∀ u v : ℝ, 0 ≤ u → u < v → f u = 0 → f v = 0 →
        ∃ c ∈ Set.Ioo u v, Q.eval c = 0 := fun u v hu huv hfu hfv ↦ by
      obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero huv hf_cont.continuousOn (hfu.trans hfv.symm)
      rw [(hf_deriv c (hu.trans_lt hc.1)).deriv] at hd
      exact ⟨c, hc, (mul_eq_zero.mp hd).resolve_left
        (mul_ne_zero (Real.rpow_pos_of_pos (hu.trans_lt hc.1) _).ne' ha.ne')⟩
    have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow ha.ne']
    have hfr : ∀ i : Fin (n + 1), f (r i) = 0 := fun i ↦ by simp [f, hPr i]
    have hs0 := hrolle 0 (r 0) le_rfl (hr_pos 0) hf0 (hfr 0)
    have hstep : ∀ k : Fin n, ∃ sk ∈ Set.Ioo (r k.castSucc) (r k.succ), Q.eval sk = 0 :=
      fun k ↦ hrolle _ _ (hr_pos _).le (hr_mono (Fin.castSucc_lt_succ (i := k))) (hfr _) (hfr _)
    let s : Fin (n + 1) → ℝ := Fin.cons (Classical.choose hs0) (fun k ↦ Classical.choose (hstep k))
    have hs_pos : ∀ i : Fin (n + 1), 0 < s i :=
      Fin.cases (Classical.choose_spec hs0).1.1
        (fun k ↦ (hr_pos _).trans (Classical.choose_spec (hstep k)).1.1)
    have hs_z : ∀ i : Fin (n + 1), Q.eval (s i) = 0 :=
      Fin.cases (Classical.choose_spec hs0).2 (fun k ↦ (Classical.choose_spec (hstep k)).2)
    have hs_mono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      have hi1 : s i.castSucc < r i.castSucc := by
        rcases Nat.eq_zero_or_pos i.val with h0 | hpos
        · rw [show i.castSucc = 0 from Fin.ext h0]; dsimp only [s]; rw [Fin.cons_zero]
          exact (Classical.choose_spec hs0).1.2
        · let j : Fin n := ⟨i.val - 1, by omega⟩
          rw [show i.castSucc = j.succ from Fin.ext (by simp [j]; omega)]
          dsimp only [s]; rw [Fin.cons_succ]; exact (Classical.choose_spec (hstep j)).1.2
      exact hi1.trans (by
        dsimp only [s]; rw [Fin.cons_succ]; exact (Classical.choose_spec (hstep i)).1.1)
    let S : Finset ℝ := univ.image s
    have hS_card : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hs_mono.injective, card_fin]
    have hS_le : S.val ≤ Q.roots := (Multiset.le_iff_subset S.nodup).mpr fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_def.mpr hx); exact (mem_roots hQ_ne).mpr (hs_z i)
    have hroots_card : Q.roots.card = Q.natDegree := le_antisymm (card_roots' Q)
      (by rw [hQ_deg, ← hS_card]; exact Multiset.card_le_card hS_le)
    have hS_eq : S.val = Q.roots := Multiset.eq_of_le_of_card_le hS_le
      (by change Q.roots.card ≤ S.card; rw [hroots_card, hQ_deg, hS_card])
    have hQ_fac := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots_card
    rw [← hS_eq] at hQ_fac
    have hprod_S : (S.val.map fun a ↦ X - C a).prod = ∏ i : Fin (n + 1), (X - C (s i)) :=
      prod_image fun i _ j _ hij ↦ hs_mono.injective hij
    have hXsub : ∏ i : Fin (n + 1), (X - C (s i)) =
        C (∏ i : Fin (n + 1), -s i) * ∏ i : Fin (n + 1), (1 - C (s i)⁻¹ * X) := by
      have hfac (i : Fin (n + 1)) : (X - C (s i) : ℝ[X]) = C (-s i) * (1 - C (s i)⁻¹ * X) := by
        rw [mul_sub, mul_one, map_neg, neg_mul, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ (hs_pos i).ne', map_one, one_mul]; ring
      rw [prod_congr rfl fun i _ ↦ hfac i, prod_mul_distrib, map_prod]
    rw [hprod_S, hXsub, ← mul_assoc, ← map_mul] at hQ_fac
    have hc_one : Q.leadingCoeff * ∏ i : Fin (n + 1), -s i = 1 := by
      simpa [hQ0, eval_prod] using congrArg (fun p : ℝ[X] ↦ p.eval 0) hQ_fac
    exact ⟨s, hs_mono, hs_pos, by change Q = _; rw [← hQ_fac, hc_one, map_one, one_mul]⟩

private lemma comp_C_mul_X_posRootPoly {N : ℕ} {s : ℝ} (hs : 0 < s) {P : ℝ[X]}
    (hP : PosRootPoly N P) : PosRootPoly N (P.comp (C s * X)) := by
  obtain ⟨r, hr_mono, hr_pos, rfl⟩ := hP
  refine ⟨fun i ↦ r i / s, fun i j hij ↦ div_lt_div_of_pos_right (hr_mono hij) hs,
    fun i ↦ div_pos (hr_pos i) hs, ?_⟩
  simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← map_mul, inv_div, div_eq_mul_inv, mul_comm s (r i)⁻¹]

private def iterEulerShift (b : ℝ) : ℕ → ℝ[X] → ℝ[X]
  | 0, P => P
  | M + 1, P => eulerShiftOp (b + (M : ℝ)) (iterEulerShift b M P)

private lemma iterEulerShift_posRootPoly {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 < b) (M : ℕ)
    {P : ℝ[X]} (hP : PosRootPoly N P) : PosRootPoly N (iterEulerShift b M P) := by
  induction M with
  | zero => exact hP
  | succ M ih => exact eulerShiftOp_posRootPoly hN (by positivity) ih

private lemma iterEulerShift_coeff (b : ℝ) (M : ℕ) (P : ℝ[X]) (k : ℕ) :
    (iterEulerShift b M P).coeff k =
      (∏ j ∈ range M, (1 + (k : ℝ) / (b + (j : ℝ)))) * P.coeff k := by
  induction M with
  | zero => simp [iterEulerShift]
  | succ M ih => rw [iterEulerShift, eulerShiftOp_coeff, ih, prod_range_succ]; ring

private def multiEulerShift : {m : ℕ} → (Fin m → ℝ) → ℕ → ℝ[X] → ℝ[X]
  | 0, _, _, P => P
  | _ + 1, σ, M, P =>
      iterEulerShift (σ (Fin.last _) + 1) M (multiEulerShift (fun j ↦ σ j.castSucc) M P)

private lemma multiEulerShift_posRootPoly {N : ℕ} (hN : 1 ≤ N) {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) (M : ℕ) {P : ℝ[X]} (hP : PosRootPoly N P) :
    PosRootPoly N (multiEulerShift σ M P) := by
  induction m with
  | zero => exact hP
  | succ m ih =>
    exact iterEulerShift_posRootPoly hN (by linarith [hσ (Fin.last m)]) M
      (ih fun j ↦ hσ j.castSucc)

private lemma multiEulerShift_coeff : {m : ℕ} → (σ : Fin m → ℝ) → (M : ℕ) → (P : ℝ[X]) →
    (k : ℕ) → (multiEulerShift σ M P).coeff k =
      (∏ r : Fin m, ∏ j ∈ range M, (1 + (k : ℝ) / (σ r + 1 + (j : ℝ)))) * P.coeff k
  | 0, _, _, P, k => by simp [multiEulerShift]
  | _ + 1, σ, M, P, k => by
    rw [multiEulerShift, iterEulerShift_coeff,
      multiEulerShift_coeff (fun j ↦ σ j.castSucc) M P k,
      Fin.prod_univ_castSucc (fun r ↦ ∏ j ∈ range M, (1 + (k : ℝ) / (σ r + 1 + (j : ℝ))))]
    ring

private lemma prod_range_one_add_div {b : ℝ} (hb : 0 < b) (M k : ℕ) :
    ∏ j ∈ range M, (1 + (k : ℝ) / (b + (j : ℝ))) =
      (∏ i ∈ range k, (b + (M : ℝ) + (i : ℝ))) / (∏ i ∈ range k, (b + (i : ℝ))) := by
  induction M with
  | zero =>
    have hne : (∏ i ∈ range k, (b + (i : ℝ))) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    simp [hne]
  | succ M ih =>
    rw [prod_range_succ, ih]
    have hbm : b + (M : ℝ) ≠ 0 := by positivity
    have hden : (∏ i ∈ range k, (b + (i : ℝ))) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    have h1 : 1 + (k : ℝ) / (b + (M : ℝ)) = (b + (M : ℝ) + (k : ℝ)) / (b + (M : ℝ)) := by
      field_simp [hbm]
    have hnum : (∏ i ∈ range k, (b + (M : ℝ) + (i : ℝ))) * (b + (M : ℝ) + (k : ℝ)) =
        (∏ i ∈ range k, (b + ((M + 1 : ℕ) : ℝ) + (i : ℝ))) * (b + (M : ℝ)) := by
      rw [← prod_range_succ (fun i ↦ b + (M : ℝ) + (i : ℝ)) k,
        prod_range_succ' (fun i ↦ b + (M : ℝ) + (i : ℝ)) k]
      simp only [Nat.cast_zero, add_zero]
      exact congrArg (· * (b + (M : ℝ))) (prod_congr rfl fun i _ ↦ by push_cast; ring)
    rw [h1, div_mul_div_comm, hnum]; field_simp [hbm, hden]

private lemma newton_power_sums {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    let P : ℝ[X] := ∏ i ∈ s, (1 - C (f i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 = -(∑ i ∈ s, f i) ∧
      (P.coeff 1) ^ 2 - 2 * P.coeff 2 = ∑ i ∈ s, (f i) ^ 2 ∧
      -(P.coeff 1) ^ 3 + 3 * P.coeff 1 * P.coeff 2 - 3 * P.coeff 3 = ∑ i ∈ s, (f i) ^ 3 := by
  classical
  induction s using Finset.induction with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    set Q : ℝ[X] := ∏ i ∈ s, (1 - C (f i) * X)
    have hprod : ∏ i ∈ insert a s, (1 - C (f i) * X) = Q - C (f a) * (X * Q) := by
      rw [prod_insert ha]; ring
    have hc0 : (Q - C (f a) * (X * Q)).coeff 0 = 1 := by
      rw [coeff_sub, coeff_C_mul, coeff_X_mul_zero, mul_zero, sub_zero, h0]
    have hc1 : (Q - C (f a) * (X * Q)).coeff 1 = Q.coeff 1 - f a := by
      rw [coeff_sub, coeff_C_mul, coeff_X_mul, h0, mul_one]
    have hc2 : (Q - C (f a) * (X * Q)).coeff 2 = Q.coeff 2 - f a * Q.coeff 1 := by
      rw [coeff_sub, coeff_C_mul, coeff_X_mul]
    have hc3 : (Q - C (f a) * (X * Q)).coeff 3 = Q.coeff 3 - f a * Q.coeff 2 := by
      rw [coeff_sub, coeff_C_mul, coeff_X_mul]
    rw [hprod]; exact ⟨hc0, by rw [hc1, h1, sum_insert ha]; ring,
      by rw [hc1, hc2, sum_insert ha, ← h2]; ring,
      by rw [hc1, hc2, hc3, sum_insert ha, ← h3]; ring⟩

private lemma posRootPoly_antitone_and_bound {N : ℕ} (hN : 1 ≤ N) {P : ℝ[X]}
    (hP : PosRootPoly N P) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ P.eval r₀ = 0 ∧ AntitoneOn (fun x ↦ P.eval x) (Set.Icc 0 r₀) ∧
      0 < -(P.coeff 1) ^ 3 + 3 * P.coeff 1 * P.coeff 2 - 3 * P.coeff 3 ∧
      r₀ ≤ ((P.coeff 1) ^ 2 - 2 * P.coeff 2) /
        (-(P.coeff 1) ^ 3 + 3 * P.coeff 1 * P.coeff 2 - 3 * P.coeff 3) := by
  obtain ⟨r, hr_mono, hr_pos, hP_eq⟩ := hP
  set r₀ := r ⟨0, hN⟩
  have hr₀_pos : 0 < r₀ := hr_pos ⟨0, hN⟩
  have hPr₀ : P.eval r₀ = 0 := by
    rw [hP_eq, eval_prod]
    exact prod_eq_zero (mem_univ (⟨0, hN⟩ : Fin N)) (by simp [r₀, hr₀_pos.ne'])
  have hanti : AntitoneOn (fun x ↦ P.eval x) (Set.Icc 0 r₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r₀) P.differentiable.continuous.continuousOn
      P.differentiable.differentiableOn fun x hx ↦ ?_
    rw [(P.hasDerivAt x).deriv, hP_eq, derivative_prod_finset]
    simp only [eval_finsetSum, eval_mul, eval_prod]
    refine sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (prod_nonneg fun b _ ↦ ?_) (by simp [(inv_pos.mpr (hr_pos a)).le])
    have hxb : x ≤ r b := (interior_subset hx).2.trans
      (hr_mono.monotone (show (⟨0, hN⟩ : Fin N) ≤ b from Nat.zero_le b.val))
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have : (r b)⁻¹ * x ≤ 1 := by rw [inv_mul_eq_div, div_le_one (hr_pos b)]; exact hxb
    linarith
  have hnewt := newton_power_sums (univ : Finset (Fin N)) (fun i ↦ (r i)⁻¹)
  rw [← hP_eq] at hnewt; rcases hnewt with ⟨_, _, hs2, hs3⟩
  have hs3_pos : 0 < -(P.coeff 1) ^ 3 + 3 * P.coeff 1 * P.coeff 2 - 3 * P.coeff 3 := by
    rw [hs3]; exact sum_pos (fun i _ ↦ pow_pos (inv_pos.mpr (hr_pos i)) 3) ⟨⟨0, hN⟩, mem_univ _⟩
  have hs_le : ∑ i : Fin N, (r i)⁻¹ ^ 3 ≤ r₀⁻¹ * ∑ i : Fin N, (r i)⁻¹ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := inv_anti₀ hr₀_pos
      (hr_mono.monotone (show (⟨0, hN⟩ : Fin N) ≤ i from Nat.zero_le i.val))
    rw [show (r i)⁻¹ ^ 3 = (r i)⁻¹ * (r i)⁻¹ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  rw [← hs3, ← hs2] at hs_le
  refine ⟨r₀, hr₀_pos, hPr₀, hanti, hs3_pos, (le_div_iff₀ hs3_pos).mpr ?_⟩
  calc r₀ * (-(P.coeff 1) ^ 3 + 3 * P.coeff 1 * P.coeff 2 - 3 * P.coeff 3)
      ≤ r₀ * (r₀⁻¹ * ((P.coeff 1) ^ 2 - 2 * P.coeff 2)) :=
        mul_le_mul_of_nonneg_left hs_le hr₀_pos.le
    _ = (P.coeff 1) ^ 2 - 2 * P.coeff 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hr₀_pos.ne', one_mul]

private lemma prod_one_sub_C_mul_X_coeff_abs_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, |f i| ≤ B) (k : ℕ) :
    |(∏ i ∈ s, (1 - C (f i) * X)).coeff k| ≤ (s.card.choose k : ℝ) * B ^ k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, |f i| ≤ B := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hprod : ∏ i ∈ insert a s, (1 - C (f i) * X) =
        (∏ i ∈ s, (1 - C (f i) * X)) - C (f a) * (X * ∏ i ∈ s, (1 - C (f i) * X)) := by
      rw [prod_insert ha]; ring
    rw [hprod]
    cases k with
    | zero =>
      simpa [coeff_sub, coeff_C_mul, coeff_X_mul_zero, card_insert_of_notMem ha] using ih hfs 0
    | succ k =>
      rw [coeff_sub, coeff_C_mul, coeff_X_mul, card_insert_of_notMem ha,
        Nat.choose_succ_succ', Nat.cast_add]
      have htri : |(∏ i ∈ s, (1 - C (f i) * X)).coeff (k + 1) -
            f a * (∏ i ∈ s, (1 - C (f i) * X)).coeff k| ≤
          |(∏ i ∈ s, (1 - C (f i) * X)).coeff (k + 1)| +
            |f a| * |(∏ i ∈ s, (1 - C (f i) * X)).coeff k| := by
        simpa [abs_mul] using abs_sub ((∏ i ∈ s, (1 - C (f i) * X)).coeff (k + 1))
          (f a * (∏ i ∈ s, (1 - C (f i) * X)).coeff k)
      refine htri.trans ((add_le_add (ih hfs (k + 1))
        (mul_le_mul (hf a (mem_insert_self a s)) (ih hfs k) (abs_nonneg _) hB)).trans_eq ?_)
      rw [pow_succ']; ring

private lemma prod_one_sub_C_mul_X_coeff_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hf : ∀ i ∈ s, |f i| ≤ B)
    (hg : ∀ i ∈ s, |g i| ≤ B) (hfg : ∀ i ∈ s, |f i - g i| ≤ ε) (k : ℕ) :
    |(∏ i ∈ s, (1 - C (f i) * X)).coeff k - (∏ i ∈ s, (1 - C (g i) * X)).coeff k| ≤
      (k : ℝ) * ε * (s.card.choose k : ℝ) * B ^ (k - 1) := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    simp only [prod_empty, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg k.cast_nonneg hε) (Nat.cast_nonneg _))
      (pow_nonneg hB _)
  | @insert a s ha ih =>
    set P : ℝ[X] := ∏ i ∈ s, (1 - C (f i) * X)
    set Q : ℝ[X] := ∏ i ∈ s, (1 - C (g i) * X)
    have hfs : ∀ i ∈ s, |f i| ≤ B := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, |g i| ≤ B := fun i hi ↦ hg i (mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, |f i - g i| ≤ ε := fun i hi ↦ hfg i (mem_insert_of_mem hi)
    have hdiff : ∏ i ∈ insert a s, (1 - C (f i) * X) -
        ∏ i ∈ insert a s, (1 - C (g i) * X) =
        (P - Q) - C (f a) * (X * (P - Q)) - C (f a - g a) * (X * Q) := by
      rw [prod_insert ha, prod_insert ha]
      change (1 - C (f a) * X) * P - (1 - C (g a) * X) * Q = _; simp only [map_sub]; ring
    rw [← coeff_sub, hdiff]
    cases k with
    | zero => simpa [coeff_sub, coeff_C_mul, coeff_X_mul_zero] using ih hfs hgs hfgs 0
    | succ k =>
      rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_X_mul,
        card_insert_of_notMem ha, Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_cancel]
      have h1 := ih hfs hgs hfgs (k + 1)
      have h2 := ih hfs hgs hfgs k
      have h3 := prod_one_sub_C_mul_X_coeff_abs_le s g hB hgs k
      simp only [coeff_sub, Nat.add_sub_cancel] at h1 h2 ⊢
      have hBmul : B * ((k : ℝ) * ε * (s.card.choose k : ℝ) * B ^ (k - 1)) =
          (k : ℝ) * ε * (s.card.choose k : ℝ) * B ^ k := by
        cases k <;> simp [pow_succ']; ring
      have hab : |P.coeff (k + 1) - Q.coeff (k + 1) - f a * (P.coeff k - Q.coeff k)| ≤
          |P.coeff (k + 1) - Q.coeff (k + 1)| + |f a| * |P.coeff k - Q.coeff k| := by
        simpa [abs_mul] using
          abs_sub (P.coeff (k + 1) - Q.coeff (k + 1)) (f a * (P.coeff k - Q.coeff k))
      have htri : |P.coeff (k + 1) - Q.coeff (k + 1) - f a * (P.coeff k - Q.coeff k) -
          (f a - g a) * Q.coeff k| ≤ |P.coeff (k + 1) - Q.coeff (k + 1)| +
            |f a| * |P.coeff k - Q.coeff k| + |f a - g a| * |Q.coeff k| :=
        (abs_sub _ _).trans (add_le_add hab (abs_mul _ _).le)
      refine htri.trans ((add_le_add (add_le_add h1 (mul_le_mul (hf a (mem_insert_self a s)) h2
        (abs_nonneg _) hB)) (mul_le_mul (hfg a (mem_insert_self a s)) h3
          (abs_nonneg _) hε)).trans_eq ?_)
      rw [hBmul]; push_cast; ring

private lemma tendsto_finset_prod' {ι α : Type*} {F : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (g i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) F (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma choose_mul_inv_pow_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (N.choose k : ℝ) * (N : ℝ)⁻¹ ^ k ≤ (k ! : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hbd : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k ! : ℝ) := by
    simpa using (Nat.choose_le_pow_div k N : (N.choose k : ℝ) ≤ ((N : ℝ) ^ k) / (k ! : ℝ))
  calc (N.choose k : ℝ) * (N : ℝ)⁻¹ ^ k
      ≤ ((N : ℝ) ^ k / (k ! : ℝ)) * (N : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right hbd (by positivity)
    _ = (k ! : ℝ)⁻¹ := by
        rw [inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero k hNpos.ne'), one_div]

private def basePoly (N : ℕ) : ℝ[X] :=
  ∏ i : Fin N, (1 - C ((N : ℝ) + ((i : ℝ) + 1) / ((N ^ 2 : ℕ) : ℝ))⁻¹ * X)

private def approxPoly {m : ℕ} (σ : Fin m → ℝ) (N : ℕ) : ℝ[X] :=
  (multiEulerShift σ (N ^ 2) (basePoly N)).comp (C (((N ^ 2 : ℕ) : ℝ)⁻¹ ^ m) * X)

private lemma posRootPoly_approxPoly {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j)
    {N : ℕ} (hN : 1 ≤ N) : PosRootPoly N (approxPoly σ N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine comp_C_mul_X_posRootPoly (by positivity) (multiEulerShift_posRootPoly hN hσ (N ^ 2) ?_)
  refine ⟨fun i : Fin N ↦ (N : ℝ) + ((i : ℝ) + 1) / ((N ^ 2 : ℕ) : ℝ),
    fun i j hij ↦ ?_, fun _ ↦ by positivity, rfl⟩
  have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  dsimp only; gcongr

private lemma prod_range_hyperBesselMu {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) :
    (∏ r : Fin m, ∏ i ∈ range k, (σ r + 1 + (i : ℝ)))⁻¹ =
      ∏ i ∈ Icc 1 k, hyperBesselMu σ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [prod_range_succ, prod_mul_distrib, mul_inv]
    rw [ih, prod_Icc_succ_top (Nat.le_add_left 1 k) (hyperBesselMu σ)]
    congr 1; rw [hyperBesselMu_apply, ← prod_inv_distrib]
    exact prod_congr rfl fun r _ ↦ by congr 1; push_cast; ring

private lemma basePoly_coeff_abs_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    |(basePoly N).coeff k| ≤ (k ! : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hbd : ∀ i ∈ (univ : Finset (Fin N)),
      |((N : ℝ) + ((i : ℝ) + 1) / ((N ^ 2 : ℕ) : ℝ))⁻¹| ≤ (N : ℝ)⁻¹ := fun i _ ↦ by
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_anti₀ hNpos (le_add_of_nonneg_right (by positivity))
  have h1 := prod_one_sub_C_mul_X_coeff_abs_le univ
    (fun i : Fin N ↦ ((N : ℝ) + ((i : ℝ) + 1) / ((N ^ 2 : ℕ) : ℝ))⁻¹)
    (inv_nonneg.mpr hNpos.le) hbd k
  rw [card_fin] at h1; exact h1.trans (choose_mul_inv_pow_le hN k)

private lemma descFactorial_div_pow_eq_prod {N k : ℕ} (hk : k ≤ N) :
    (N.descFactorial k : ℝ) / (N : ℝ) ^ k = ∏ j ∈ range k, (1 - (j : ℝ) / (N : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ',
      ← div_mul_div_comm, ih (by omega), prod_range_succ, mul_comm (∏ j ∈ _, _)]
    congr 1; field_simp [hN0]

private lemma basePoly_coeff_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (basePoly N).coeff k) atTop (𝓝 ((-1 : ℝ) ^ k / (k ! : ℝ))) := by
  let E : ℕ → ℝ[X] := fun N ↦ ∏ _i : Fin N, (1 - C (N : ℝ)⁻¹ * X)
  have hE_coeff : ∀ N ≥ 1, (E N).coeff k = (-1 : ℝ) ^ k * ((N.choose k : ℝ) / (N : ℝ) ^ k) :=
    fun N _ ↦ by
      have hE_eq : E N = ((1 + X) ^ N).comp (C (-(N : ℝ)⁻¹) * X) := by
        simp only [E, prod_const, card_fin, pow_comp, add_comp, one_comp, X_comp, map_neg,
          ← sub_eq_add_neg, neg_mul]
      rw [hE_eq, comp_C_mul_X_coeff, coeff_one_add_X_pow, neg_eq_neg_one_mul (N : ℝ)⁻¹,
        mul_pow, inv_pow]; ring
  have hdiff : ∀ N ≥ 1, |(basePoly N).coeff k - (E N).coeff k| ≤
      (k : ℝ) / (k ! : ℝ) * ((N : ℝ)⁻¹ ^ 2) := fun N hN ↦ by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hbd1 : ∀ i ∈ (univ : Finset (Fin N)),
        |((N : ℝ) + ((i : ℝ) + 1) / ((N ^ 2 : ℕ) : ℝ))⁻¹| ≤ (N : ℝ)⁻¹ := fun i _ ↦ by
      rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_anti₀ hNpos (le_add_of_nonneg_right (by positivity))
    have hfg : ∀ i ∈ (univ : Finset (Fin N)),
        |((N : ℝ) + ((i : ℝ) + 1) / ((N ^ 2 : ℕ) : ℝ))⁻¹ - (N : ℝ)⁻¹| ≤ (N : ℝ)⁻¹ ^ 3 := by
      intro i _
      set d : ℝ := (N : ℝ) + ((i : ℝ) + 1) / ((N ^ 2 : ℕ) : ℝ)
      have hd_ge : (N : ℝ) ≤ d := le_add_of_nonneg_right (by positivity)
      have hi1 : ((i : ℝ) + 1) ≤ N := by exact_mod_cast i.isLt
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hNpos hd_ge)),
        inv_sub_inv hNpos.ne' (by positivity), show d - (N : ℝ) = ((i : ℝ) + 1) /
          ((N ^ 2 : ℕ) : ℝ) by dsimp [d]; ring, mul_comm (N : ℝ) d, div_le_iff₀ (by positivity)]
      calc ((i : ℝ) + 1) / ((N ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((N : ℝ) ^ 2) := by
            push_cast; exact div_le_div_of_nonneg_right hi1 (by positivity)
        _ = (N : ℝ)⁻¹ ^ 3 * ((N : ℝ) * (N : ℝ)) := by rw [inv_pow]; field_simp [hNpos.ne']
        _ ≤ (N : ℝ)⁻¹ ^ 3 * (d * (N : ℝ)) := by gcongr
    have hsub := prod_one_sub_C_mul_X_coeff_sub_le univ
      (fun i : Fin N ↦ ((N : ℝ) + ((i : ℝ) + 1) / ((N ^ 2 : ℕ) : ℝ))⁻¹)
      (fun _ : Fin N ↦ (N : ℝ)⁻¹) (inv_nonneg.mpr hNpos.le) (by positivity) hbd1
      (fun _ _ ↦ le_of_eq (abs_of_pos (inv_pos.mpr hNpos))) hfg k
    rw [card_fin] at hsub
    refine hsub.trans ?_
    cases k with
    | zero => simp
    | succ k' =>
      calc ((k' + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ ^ 3 * (N.choose (k' + 1) : ℝ) *
            (N : ℝ)⁻¹ ^ (k' + 1 - 1)
          = ((k' + 1 : ℕ) : ℝ) * ((N.choose (k' + 1) : ℝ) * (N : ℝ)⁻¹ ^ (k' + 1)) *
            ((N : ℝ)⁻¹ ^ 2) := by rw [Nat.add_sub_cancel]; ring
        _ ≤ ((k' + 1 : ℕ) : ℝ) * (((k' + 1 : ℕ)! : ℝ)⁻¹) * ((N : ℝ)⁻¹ ^ 2) := by
            gcongr; exact choose_mul_inv_pow_le hN (k' + 1)
        _ = _ := by rw [div_eq_mul_inv]
  have hE_tend : Tendsto (fun N : ℕ ↦ (E N).coeff k) atTop (𝓝 ((-1 : ℝ) ^ k / (k ! : ℝ))) := by
    have hprod : Tendsto (fun N : ℕ ↦ ∏ j ∈ range k, (1 - (j : ℝ) / (N : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_finset_prod' (range k) (fun j (N : ℕ) ↦ 1 - (j : ℝ) / (N : ℝ))
        (fun _ ↦ 1) fun j _ ↦ by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (j : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hfac : ∀ᶠ N : ℕ in atTop, (N.choose k : ℝ) / (N : ℝ) ^ k =
        (∏ j ∈ range k, (1 - (j : ℝ) / (N : ℝ))) / (k ! : ℝ) := by
      filter_upwards [eventually_ge_atTop (max 1 k : ℕ)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hk0 : (k ! : ℝ) ≠ 0 := by positivity
      rw [← descFactorial_div_pow_eq_prod (le_trans (le_max_right _ _) hN),
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; field_simp [hN0, hk0]
    have hch_tend : Tendsto (fun N : ℕ ↦ (N.choose k : ℝ) / (N : ℝ) ^ k) atTop (𝓝 ((k ! : ℝ)⁻¹)) :=
      (Tendsto.congr' (hfac.mono fun _ h ↦ h.symm)) (by simpa using hprod.div_const (k ! : ℝ))
    exact (Tendsto.congr' ((eventually_atTop.mpr ⟨1, hE_coeff⟩).mono fun _ h ↦ h.symm))
      (by simpa [div_eq_mul_inv] using hch_tend.const_mul ((-1 : ℝ) ^ k))
  have hzero : Tendsto (fun N : ℕ ↦ (basePoly N).coeff k - (E N).coeff k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun N : ℕ ↦ (k : ℝ) / (k ! : ℝ) * ((N : ℝ)⁻¹ ^ 2)) ?_ ?_)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      simpa [Real.norm_eq_abs] using hdiff N hN
    · have ht := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by simpa using ht.pow 2
      simpa using hinv.const_mul ((k : ℝ) / (k ! : ℝ))
  simpa using hzero.add hE_tend

private lemma approxPoly_coeff_eq {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j)
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (approxPoly σ N).coeff k =
      (∏ r : Fin m, ∏ i ∈ range k, (1 + (σ r + 1 + (i : ℝ)) / ((N ^ 2 : ℕ) : ℝ))) *
        (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * (basePoly N).coeff k := by
  have hMpos : (0 : ℝ) < ((N ^ 2 : ℕ) : ℝ) := by positivity
  rw [approxPoly, comp_C_mul_X_coeff, multiEulerShift_coeff]
  have hpow : (((N ^ 2 : ℕ) : ℝ)⁻¹ ^ m) ^ k = ∏ _r : Fin m, ((N ^ 2 : ℕ) : ℝ)⁻¹ ^ k := by
    rw [prod_const, card_fin, ← pow_mul, ← pow_mul, mul_comm m k]
  rw [mul_assoc, mul_comm ((basePoly N).coeff k), ← mul_assoc, hpow, ← prod_mul_distrib]
  have hfac (r : Fin m) :
      (∏ j ∈ range (N ^ 2), (1 + (k : ℝ) / (σ r + 1 + (j : ℝ)))) * ((N ^ 2 : ℕ) : ℝ)⁻¹ ^ k =
        (∏ i ∈ range k, (1 + (σ r + 1 + (i : ℝ)) / ((N ^ 2 : ℕ) : ℝ))) *
          (∏ i ∈ range k, (σ r + 1 + (i : ℝ)))⁻¹ := by
    rw [prod_range_one_add_div (by linarith [hσ r]) (N ^ 2) k, div_eq_mul_inv, mul_right_comm]
    congr 1
    rw [show ((N ^ 2 : ℕ) : ℝ)⁻¹ ^ k = ∏ _i ∈ range k, ((N ^ 2 : ℕ) : ℝ)⁻¹ by simp,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_; field_simp [hMpos.ne']; push_cast; ring
  rw [prod_congr rfl fun r _ ↦ hfac r, prod_mul_distrib,
    prod_inv_distrib (f := fun r : Fin m ↦ ∏ i ∈ range k, (σ r + 1 + (i : ℝ))),
    prod_range_hyperBesselMu σ k]

private lemma approxPoly_coeff_tendsto {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j)
    (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (approxPoly σ N).coeff k) atTop
      (𝓝 ((-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) / (k ! : ℝ))) := by
  have htM : Tendsto (fun N : ℕ ↦ ((N ^ 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun n hn ↦ hn.trans (Nat.le_self_pow two_ne_zero n)⟩)
  have hfac : Tendsto (fun N : ℕ ↦ ∏ r : Fin m, ∏ i ∈ range k,
      (1 + (σ r + 1 + (i : ℝ)) / ((N ^ 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h1 := tendsto_finset_prod' (univ : Finset (Fin m))
      (fun r N ↦ ∏ i ∈ range k, (1 + (σ r + 1 + (i : ℝ)) / ((N ^ 2 : ℕ) : ℝ))) (fun _ ↦ 1)
      fun r _ ↦ by
        have ht := tendsto_finset_prod' (range k)
          (fun i (N : ℕ) ↦ 1 + (σ r + 1 + (i : ℝ)) / ((N ^ 2 : ℕ) : ℝ)) (fun _ ↦ 1) fun i _ ↦ by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              ((tendsto_const_nhds (x := σ r + 1 + (i : ℝ))).div_atTop htM)
        rwa [prod_const_one] at ht
    rwa [prod_const_one] at h1
  have hlim := (hfac.mul_const (∏ i ∈ Icc 1 k, hyperBesselMu σ i)).mul (basePoly_coeff_tendsto k)
  refine (Tendsto.congr' ((eventually_ge_atTop 1).mono fun _ hN ↦
    (approxPoly_coeff_eq hσ hN k).symm)) ?_
  convert hlim using 2; ring

private lemma approxPoly_coeff_abs_le {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ k : ℕ, |(approxPoly σ N).coeff k| ≤
      (2 ^ m : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) / (k ! : ℝ) := by
  let B : ℕ := 2 + ∑ r : Fin m, Nat.ceil |σ r + 1|
  refine ⟨B, by omega, fun N hN k ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (by omega) hN
  have hmu_nn : 0 ≤ ∏ i ∈ Icc 1 k, hyperBesselMu σ i :=
    prod_nonneg fun i hi ↦ (hyperBesselMu_pos hσ (mem_Icc.mp hi).1).le
  by_cases hk : k ≤ N
  · rw [approxPoly_coeff_eq hσ hN1 k, abs_mul, abs_mul]
    have hpos (r : Fin m) (i : ℕ) : 0 ≤ 1 + (σ r + 1 + (i : ℝ)) / ((N ^ 2 : ℕ) : ℝ) := by
      have : 0 < σ r + 1 := by linarith [hσ r]
      positivity
    have hfac (r : Fin m) :
        ∏ i ∈ range k, (1 + (σ r + 1 + (i : ℝ)) / ((N ^ 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ k :=
      (prod_le_prod₀ (g := fun _ ↦ (2 : ℝ)) (fun i _ ↦ hpos r i) fun i hi ↦ by
        have hBr : |σ r + 1| ≤ (B : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
          ((single_le_sum (fun r _ ↦ Nat.zero_le (Nat.ceil |σ r + 1|)) (mem_univ r)).trans
            (Nat.le_add_left _ 2)))
        have hiN : (i : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le.trans hk
        have hnum : σ r + 1 + (i : ℝ) ≤ 2 * (N : ℝ) := by
          linarith [le_abs_self (σ r + 1), (by exact_mod_cast hN : (B : ℝ) ≤ N)]
        have hdiv : (σ r + 1 + (i : ℝ)) / ((N ^ 2 : ℕ) : ℝ) ≤ 1 := by
          have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
          rw [div_le_one (by positivity)]; push_cast; nlinarith
        linarith).trans_eq (by rw [prod_const, card_range])
    have hprod_le : |∏ r : Fin m, ∏ i ∈ range k,
        (1 + (σ r + 1 + (i : ℝ)) / ((N ^ 2 : ℕ) : ℝ))| ≤ (2 ^ m : ℝ) ^ k := by
      rw [abs_of_nonneg (prod_nonneg fun r _ ↦ prod_nonneg fun i _ ↦ hpos r i)]
      exact (prod_le_prod₀ (fun r _ ↦ prod_nonneg fun i _ ↦ hpos r i) fun r _ ↦ hfac r).trans_eq
        (by rw [prod_const, card_fin, ← pow_mul, ← pow_mul, mul_comm])
    rw [abs_of_nonneg hmu_nn, div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hprod_le hmu_nn)
      (basePoly_coeff_abs_le hN1 k) (abs_nonneg _) (by positivity)
  · have hdeg := posRootPoly_natDegree (posRootPoly_approxPoly hσ hN1)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (approxPoly σ N).natDegree < k), abs_zero]
    exact div_nonneg (mul_nonneg (by positivity) hmu_nn) (by positivity)

private lemma approxPoly_eval_sub_tendsto {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {R : ℝ} (hR : 0 ≤ R) :
    let err : ℕ → ℝ := fun N ↦ ∑' k : ℕ,
      |(approxPoly σ N).coeff k -
        (-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) / (k ! : ℝ)| * R ^ k
    (∀ N ≥ 1, ∀ u ∈ Set.Icc 0 R, |(approxPoly σ N).eval u - hyperBesselSeries σ u| ≤ err N) ∧
      Tendsto err atTop (𝓝 0) := by
  classical
  let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) / (k ! : ℝ)
  let bound : ℕ → ℝ := fun k ↦
    2 * ((2 ^ m : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) / (k ! : ℝ) * R ^ k)
  have hmu_nn (k : ℕ) : 0 ≤ ∏ i ∈ Icc 1 k, hyperBesselMu σ i :=
    prod_nonneg fun i hi ↦ (hyperBesselMu_pos hσ (mem_Icc.mp hi).1).le
  have hbound_sum : Summable bound :=
    ((hasSum_hyperBesselSeries σ (-((2 ^ m : ℝ) * R))).summable.mul_left 2).congr fun k ↦ by
      dsimp [bound]; rw [neg_eq_neg_one_mul ((2 ^ m : ℝ) * R), mul_pow, mul_pow]
      have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
      linear_combination (2 * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) *
        ((2 ^ m : ℝ) ^ k * R ^ k) / (k ! : ℝ)) * hpow
  have hc_le (k : ℕ) : |c k| * R ^ k ≤
      (2 ^ m : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) / (k ! : ℝ) * R ^ k := by
    have hc_eq : |c k| = (∏ i ∈ Icc 1 k, hyperBesselMu σ i) / (k ! : ℝ) := by
      dsimp [c]; rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (hmu_nn k), abs_of_pos (by positivity : (0 : ℝ) < (k ! : ℝ))]
    have hpow1 : (1 : ℝ) ≤ (2 ^ m : ℝ) ^ k :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_pow m 2 two_pos)
    rw [hc_eq, mul_div_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow1 (div_nonneg (hmu_nn k) (by positivity))) (pow_nonneg hR k)
  have hs_c : Summable (fun k : ℕ ↦ |c k| * R ^ k) :=
    hbound_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
      have := hc_le k; dsimp [bound]; linarith [show (0 : ℝ) ≤ |c k| * R ^ k by positivity]
  refine ⟨fun N _ u hu ↦ ?_, ?_⟩
  · have hpoly : (approxPoly σ N).eval u = ∑' k : ℕ, (approxPoly σ N).coeff k * u ^ k := by
      rw [eval_eq_sum_range, tsum_eq_sum]; intro k hk
      rw [Finset.mem_range, not_lt] at hk; rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul]
    have hser : hyperBesselSeries σ u = ∑' k : ℕ, c k * u ^ k :=
      (hasSum_hyperBesselSeries σ u).tsum_eq.symm.trans (tsum_congr fun k ↦ by dsimp [c]; ring)
    have hs1 : Summable (fun k : ℕ ↦ (approxPoly σ N).coeff k * u ^ k) :=
      summable_of_ne_finset_zero (s := range ((approxPoly σ N).natDegree + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul]
    have hs1_R : Summable (fun k : ℕ ↦ |(approxPoly σ N).coeff k| * R ^ k) :=
      summable_of_ne_finset_zero (s := range ((approxPoly σ N).natDegree + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        rw [coeff_eq_zero_of_natDegree_lt hk, abs_zero, zero_mul]
    have hs2 : Summable (fun k : ℕ ↦ c k * u ^ k) :=
      (hasSum_hyperBesselSeries σ u).summable.congr fun k ↦ by dsimp [c]; ring
    have hs_diff : Summable (fun k : ℕ ↦ |(approxPoly σ N).coeff k - c k| * R ^ k) :=
      (hs1_R.add hs_c).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
        simpa [add_mul] using mul_le_mul_of_nonneg_right
          (abs_sub ((approxPoly σ N).coeff k) (c k)) (pow_nonneg hR k)
    have hbd_u (k : ℕ) :
        ‖((approxPoly σ N).coeff k - c k) * u ^ k‖ ≤ |(approxPoly σ N).coeff k - c k| * R ^ k := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.1 k)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 k) (abs_nonneg _)
    have hnorm_sum := hs_diff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_u
    rw [hpoly, hser, ← hs1.tsum_sub hs2,
      show ∑' k : ℕ, ((approxPoly σ N).coeff k * u ^ k - c k * u ^ k) =
        ∑' k : ℕ, ((approxPoly σ N).coeff k - c k) * u ^ k from tsum_congr fun k ↦ by ring]
    exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum hbd_u hs_diff)
  · obtain ⟨N₀, _, hbd⟩ := approxPoly_coeff_abs_le hσ
    have ht : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, |(approxPoly σ N).coeff k - c k| * R ^ k) atTop
        (𝓝 (∑' _k : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k ↦ ?_) ?_
      · simpa [Real.norm_eq_abs, c] using
          (((approxPoly_coeff_tendsto hσ k).sub_const (c k)).norm).mul_const (R ^ k)
      · filter_upwards [eventually_ge_atTop N₀] with N hN k
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right (hbd N hN k) (pow_nonneg hR k)
        have h2 := hc_le k
        have htri := mul_le_mul_of_nonneg_right (abs_sub ((approxPoly σ N).coeff k) (c k))
          (pow_nonneg hR k)
        rw [add_mul] at htri; dsimp [bound]; linarith
    simpa [c, tsum_zero] using ht

private lemma mu_sq_lt_mul_mu {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    hyperBesselMu σ 2 ^ 2 < hyperBesselMu σ 1 * hyperBesselMu σ 3 := by
  simp only [hyperBesselMu_apply]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]; push_cast
  refine Finset.prod_lt_prod₀
    (fun j _ ↦ by have : 0 < σ j + 2 := (by linarith [hσ j]); positivity)
    (fun j _ ↦ ?_) ⟨⟨0, hm⟩, mem_univ _, ?_⟩
  · have h1 : 0 < σ j + 1 := by linarith [hσ j]
    rw [sq, ← mul_inv, ← mul_inv]; exact (inv_strictAnti₀ (by nlinarith) (by nlinarith)).le
  · have h1 : 0 < σ ⟨0, hm⟩ + 1 := by linarith [hσ ⟨0, hm⟩]
    rw [sq, ← mul_inv, ← mul_inv]; exact inv_strictAnti₀ (by nlinarith) (by nlinarith)

private lemma exists_approxPoly_root_subseq {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    ∃ (c : ℝ) (ψ : ℕ → ℕ) (r : ℕ → ℝ),
      0 < c ∧ c < (hyperBesselMu σ 1 - hyperBesselMu σ 2)⁻¹ ∧
      hyperBesselSeries σ c = 0 ∧ StrictMono ψ ∧ Tendsto r atTop (𝓝 c) ∧
      (∀ n, 1 ≤ ψ n ∧ 0 < r n ∧
        AntitoneOn (fun x ↦ (approxPoly σ (ψ n)).eval x) (Set.Icc 0 (r n))) ∧
      ∀ R ≥ 0, ∀ u ∈ Set.Icc 0 R,
        Tendsto (fun k ↦ (approxPoly σ (ψ k)).eval u) atTop (𝓝 (hyperBesselSeries σ u)) := by
  set μ₁ := hyperBesselMu σ 1; set μ₂ := hyperBesselMu σ 2; set μ₃ := hyperBesselMu σ 3
  have hμ₁ : 0 < μ₁ := hyperBesselMu_pos hσ (k := 1) (by omega)
  have hμ₂ : 0 < μ₂ := hyperBesselMu_pos hσ (k := 2) (by omega)
  have hμ₃ : 0 < μ₃ := hyperBesselMu_pos hσ (k := 3) (by omega)
  have hμ₁₂ : 0 < μ₁ - μ₂ := sub_pos.mpr (hyperBesselMu_strictAnti hm hσ
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by omega)) (by omega))
  set L₂ : ℝ := μ₁ * (μ₁ - μ₂)
  set L₃ : ℝ := μ₁ ^ 3 - (3 / 2 : ℝ) * μ₁ ^ 2 * μ₂ + (1 / 2 : ℝ) * μ₁ * μ₂ * μ₃
  have hL₂ : 0 < L₂ := mul_pos hμ₁ hμ₁₂
  have hmul : 0 < (μ₁ + μ₃ - 2 * μ₂) * (μ₁ + μ₃ + 2 * μ₂) := by
    nlinarith [sq_nonneg (μ₁ - μ₃), mu_sq_lt_mul_mu hm hσ]
  have hμ₁₂₃ : 0 < μ₁ - 2 * μ₂ + μ₃ := by
    linarith [(mul_pos_iff_of_pos_right (by positivity : 0 < μ₁ + μ₃ + 2 * μ₂)).mp hmul]
  have hdiff_pos : 0 < L₃ - L₂ * (μ₁ - μ₂) := by
    rw [show L₃ - L₂ * (μ₁ - μ₂) = (1 / 2 : ℝ) * μ₁ * μ₂ * (μ₁ - 2 * μ₂ + μ₃) by
      dsimp [L₂, L₃]; ring]; positivity
  have hL₃ : 0 < L₃ := by have := mul_pos hL₂ hμ₁₂; linarith
  have hL_lt : L₂ / L₃ < (μ₁ - μ₂)⁻¹ := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hL₃ hμ₁₂, one_mul]; linarith
  set m₀ : ℝ := (L₂ / L₃ + (μ₁ - μ₂)⁻¹) / 2
  have hm₀_gt : L₂ / L₃ < m₀ := by dsimp [m₀]; linarith
  have hm₀_lt : m₀ < (μ₁ - μ₂)⁻¹ := by dsimp [m₀]; linarith
  have hm₀_pos : 0 < m₀ := lt_trans (div_pos hL₂ hL₃) hm₀_gt
  let s₂ : ℕ → ℝ := fun N ↦ ((approxPoly σ N).coeff 1) ^ 2 - 2 * (approxPoly σ N).coeff 2
  let s₃ : ℕ → ℝ := fun N ↦ -((approxPoly σ N).coeff 1) ^ 3 +
    3 * (approxPoly σ N).coeff 1 * (approxPoly σ N).coeff 2 - 3 * (approxPoly σ N).coeff 3
  have hroot (n : ℕ) := posRootPoly_antitone_and_bound (Nat.succ_pos n)
    (posRootPoly_approxPoly hσ (Nat.succ_pos n))
  let r₀ : ℕ → ℝ := fun n ↦ Classical.choose (hroot n)
  have hc1 : Tendsto (fun N ↦ (approxPoly σ N).coeff 1) atTop (𝓝 (-μ₁)) := by
    simpa [μ₁, show Finset.Icc 1 1 = {1} by decide] using approxPoly_coeff_tendsto hσ 1
  have hc2 : Tendsto (fun N ↦ (approxPoly σ N).coeff 2) atTop (𝓝 (μ₁ * μ₂ / 2)) := by
    have h := approxPoly_coeff_tendsto hσ 2
    rw [show Finset.Icc 1 2 = {1, 2} by decide, prod_pair (by decide)] at h
    simpa [μ₁, μ₂, Nat.factorial] using h
  have hc3 : Tendsto (fun N ↦ (approxPoly σ N).coeff 3) atTop (𝓝 (-μ₁ * μ₂ * μ₃ / 6)) := by
    have h := approxPoly_coeff_tendsto hσ 3
    have h3 : ∏ i ∈ Finset.Icc 1 3, hyperBesselMu σ i = μ₁ * μ₂ * μ₃ := by
      rw [prod_Icc_succ_top (by omega), show Finset.Icc 1 2 = {1, 2} by decide,
        prod_pair (by decide)]
    rw [h3] at h; convert h using 2; norm_num [Nat.factorial]
  have hs₂_tend : Tendsto s₂ atTop (𝓝 L₂) := by
    convert (hc1.pow 2).sub (hc2.const_mul 2) using 2; dsimp [L₂]; ring
  have hs₃_tend : Tendsto s₃ atTop (𝓝 L₃) := by
    convert (((hc1.pow 3).neg).add ((hc1.const_mul 3).mul hc2)).sub (hc3.const_mul 3) using 2
    dsimp [L₃]; ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp (hs₂_tend.div hs₃_tend hL₃.ne')).2 m₀ hm₀_gt)
  have hx_mem (n : ℕ) : r₀ (n + N₁) ∈ Set.Icc 0 m₀ :=
    let hsp := Classical.choose_spec (hroot (n + N₁))
    ⟨hsp.1.le, hsp.2.2.2.2.trans (hN₁ (n + N₁ + 1) (by omega)).le⟩
  obtain ⟨c, hc_mem, idx, hidx_mono, hc_tend⟩ := isCompact_Icc.tendsto_subseq hx_mem
  let ψ : ℕ → ℕ := fun n ↦ idx n + N₁ + 1
  let r : ℕ → ℝ := fun n ↦ r₀ (idx n + N₁)
  have hψ_mono : StrictMono ψ := fun i j hij ↦ by dsimp [ψ]; have := hidx_mono hij; omega
  have hψ_top : Tendsto ψ atTop atTop := tendsto_atTop_atTop.mpr
    fun b ↦ ⟨b, fun n hn ↦ le_trans hn (le_trans (hidx_mono.id_le n) (by dsimp [ψ]; omega))⟩
  obtain ⟨herr_bd, herr_tend⟩ := approxPoly_eval_sub_tendsto hσ hm₀_pos.le
  have hzero_seq : Tendsto (fun n ↦ hyperBesselSeries σ (r n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (herr_tend.comp hψ_top))
    have hsp := Classical.choose_spec (hroot (idx n + N₁))
    have hbd := herr_bd (ψ n) (by dsimp [ψ]; omega) (r n) (hx_mem (idx n))
    change |(approxPoly σ (idx n + N₁ + 1)).eval (r₀ (idx n + N₁)) -
      hyperBesselSeries σ (r n)| ≤ _ at hbd
    rw [hsp.2.1, zero_sub, abs_neg] at hbd; simpa [Real.norm_eq_abs] using hbd
  have hc_z : hyperBesselSeries σ c = 0 :=
    tendsto_nhds_unique ((continuous_hyperBesselSeries σ).continuousAt.tendsto.comp hc_tend)
      hzero_seq
  have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 fun h0 ↦ by
    rw [← h0, hyperBesselSeries_zero] at hc_z; exact one_ne_zero hc_z
  refine ⟨c, ψ, r, hc_pos, hc_mem.2.trans_lt hm₀_lt, hc_z, hψ_mono, hc_tend, fun n ↦
      ⟨by dsimp [ψ]; omega, (Classical.choose_spec (hroot (idx n + N₁))).1,
        (Classical.choose_spec (hroot (idx n + N₁))).2.2.1⟩, fun R hR u hu ↦ ?_⟩
  obtain ⟨hb, ht⟩ := approxPoly_eval_sub_tendsto hσ hR
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa [Real.norm_eq_abs] using hb (ψ k) (by dsimp [ψ]; omega) u hu)
    (ht.comp hψ_top))

/-- **Aktas–Baricz–Singh upper bound** on the series zero:
`hyperBesselSeriesFirstZero σ < (μ₁(σ) - μ₂(σ))⁻¹` for `m > 0` and `∀ j, -1 < σ j`. -/
theorem hyperBesselSeriesFirstZero_lt_inv_mu1_sub_mu2 {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    hyperBesselSeriesFirstZero σ < (hyperBesselMu σ 1 - hyperBesselMu σ 2)⁻¹ := by
  obtain ⟨c, _, _, hc_pos, hc_lt, hc_z, _⟩ := exists_approxPoly_root_subseq hm hσ
  have hcs : hyperBesselSeriesFirstZero σ ≤ c :=
    hyperBesselSeriesFirstZero_def σ ▸ csInf_le ⟨0, fun (_ : ℝ) hu ↦ hu.1.le⟩ ⟨hc_pos, hc_z⟩
  exact hcs.trans_lt hc_lt

/-- Strict antitonicity of `hyperBesselSeries σ` on `[0, hyperBesselSeriesFirstZero σ]`. -/
theorem strictAntiOn_hyperBesselSeries_firstZero {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    StrictAntiOn (hyperBesselSeries σ) (Set.Icc 0 (hyperBesselSeriesFirstZero σ)) := by
  obtain ⟨c, ψ, r, hc_pos, _, hc_z, _, hc_tend, hr_prop, hpt_tend⟩ :=
    exists_approxPoly_root_subseq hm hσ
  have hcs : hyperBesselSeriesFirstZero σ ≤ c :=
    hyperBesselSeriesFirstZero_def σ ▸ csInf_le ⟨0, fun (_ : ℝ) hu ↦ hu.1.le⟩ ⟨hc_pos, hc_z⟩
  have hanti_open : AntitoneOn (hyperBesselSeries σ)
      (Set.Ico 0 (hyperBesselSeriesFirstZero σ)) := by
    intro u hu v hv huv
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hc_tend).1 v (hv.2.trans_le hcs))
    exact le_of_tendsto_of_tendsto
      (hpt_tend (max (0 : ℝ) v) (le_max_left _ _) v ⟨hv.1, le_max_right _ _⟩)
      (hpt_tend (max (0 : ℝ) v) (le_max_left _ _) u ⟨hu.1, huv.trans (le_max_right _ _)⟩)
      (eventually_atTop.mpr ⟨N, fun n hn ↦
        (hr_prop n).2.2 ⟨hu.1, huv.trans (hN n hn).le⟩ ⟨hv.1, (hN n hn).le⟩ huv⟩)
  intro u hu v hv huv
  rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
  · rw [hyperBesselSeries_firstZero hm hσ]; exact hyperBesselSeries_pos_of_lt_firstZero hu.1 huv
  · refine lt_of_le_of_ne (hanti_open ⟨hu.1, huv.trans hv_lt⟩ ⟨hv.1, hv_lt⟩ huv.le) fun heq ↦ ?_
    have hconst : ∀ w ∈ Set.Ioo u v, hyperBesselSeries σ w = hyperBesselSeries σ u := fun w hw ↦
      le_antisymm
        (hanti_open ⟨hu.1, huv.trans hv_lt⟩ ⟨hu.1.trans hw.1.le, hw.2.trans hv_lt⟩ hw.1.le)
        (heq.symm.le.trans
          (hanti_open ⟨hu.1.trans hw.1.le, hw.2.trans hv_lt⟩ ⟨hv.1, hv_lt⟩ hw.2.le))
    have hglob := (analyticOnNhd_hyperBesselSeries σ).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_univ (Set.mem_univ ((u + v) / 2))
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo u v, Ioo_mem_nhds (by linarith) (by linarith), hconst⟩)
    have h0 := hglob (Set.mem_univ 0)
    have h1 := hglob (Set.mem_univ (hyperBesselSeriesFirstZero σ))
    rw [hyperBesselSeries_zero] at h0; rw [hyperBesselSeries_firstZero hm hσ] at h1
    exact one_ne_zero (h0.trans h1.symm)

/-! ### 5. Main Upper Bound and Strict Monotonicity for `normHyperBessel` -/

/-- **Aktas–Baricz–Singh upper bound**:
`hyperBesselFirstZero σ < (m + 1) * (μ₁(σ) - μ₂(σ)) ^ (-1 / (m + 1))`. -/
theorem hyperBesselFirstZero_lt_aktasBariczSingh {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    hyperBesselFirstZero σ <
      ((m : ℝ) + 1) * (hyperBesselMu σ 1 - hyperBesselMu σ 2) ^ (-(1 : ℝ) / (m + 1)) := by
  rw [hyperBesselFirstZero_eq_mul_rpow hm hσ]
  have hμ₁₂ : 0 < hyperBesselMu σ 1 - hyperBesselMu σ 2 :=
    sub_pos.mpr (hyperBesselMu_strictAnti hm hσ (by simp) (by simp) (by omega))
  rw [rpow_neg_div_succ_eq hμ₁₂.le]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hyperBesselSeriesFirstZero_pos hm hσ).le
    (hyperBesselSeriesFirstZero_lt_inv_mu1_sub_mu2 hm hσ) (by positivity)) (by positivity)

/-- Strict antitonicity of `normHyperBessel σ` on `[0, hyperBesselFirstZero σ]`. -/
theorem strictAntiOn_normHyperBessel_firstZero {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    StrictAntiOn (normHyperBessel σ) (Set.Icc 0 (hyperBesselFirstZero σ)) := by
  intro x hx y hy hxy
  rw [normHyperBessel_eq_hyperBesselSeries, normHyperBessel_eq_hyperBesselSeries]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpow_lt := pow_lt_pow_left₀ (div_lt_div_of_pos_right hxy hm1)
    (div_nonneg hx.1 hm1.le) (Nat.succ_ne_zero m)
  have hdiv_le : y / ((m : ℝ) + 1) ≤ (hyperBesselSeriesFirstZero σ) ^ ((1 : ℝ) / (m + 1)) :=
    (div_le_iff₀ hm1).mpr (by simpa [hyperBesselFirstZero_eq_mul_rpow hm hσ, mul_comm] using hy.2)
  have hy_pow := (pow_le_pow_left₀ (div_nonneg hy.1 hm1.le) hdiv_le (m + 1)).trans_eq
    (rpow_div_succ_pow_succ (hyperBesselSeriesFirstZero_pos hm hσ).le)
  exact strictAntiOn_hyperBesselSeries_firstZero hm hσ
    ⟨pow_nonneg (div_nonneg hx.1 hm1.le) _, hpow_lt.le.trans hy_pow⟩
    ⟨pow_nonneg (div_nonneg hy.1 hm1.le) _, hy_pow⟩ hpow_lt

/-! ### 6. Concrete Sharpness Witness (`m = 1`, `σ = ![(-1 / 2 : ℝ)]`) -/

/-- Exact trigonometric identity `normHyperBessel ![(-1 / 2 : ℝ)] x = Real.cos x`. -/
theorem normHyperBessel_neg_one_half_eq_cos (x : ℝ) :
    normHyperBessel ![(-1 / 2 : ℝ)] x = Real.cos x := by
  have hpos : ∀ y : ℝ, 0 < y → normHyperBessel ![(-1 / 2 : ℝ)] y = Real.cos y := fun y hy ↦ by
    have hid := rpow_mul_normHyperBessel_finOne (ν := (-1 / 2 : ℝ))
      (fun k : ℕ ↦ by linarith [k.cast_nonneg (α := ℝ)]) y
    rw [Real.besselJ_neg_one_half hy, show 1 + (-1 / 2 : ℝ) = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq] at hid
    have hrpow : (y / 2) ^ (-1 / 2 : ℝ) = Real.sqrt (2 / y) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (half_pos hy).le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_inv, inv_div]
    have hgam : Real.sqrt Real.pi * Real.sqrt (2 / (Real.pi * y)) = Real.sqrt (2 / y) := by
      rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; field_simp [Real.pi_pos.ne']
    rw [hrpow, ← mul_assoc, hgam] at hid
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne' hid
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heven : normHyperBessel ![(-1 / 2 : ℝ)] (-x) = normHyperBessel ![(-1 / 2 : ℝ)] x := by
      simp only [normHyperBessel_apply, Nat.cast_one, neg_div]
      rw [show (1 : ℕ) + 1 = 2 from rfl, neg_sq]
    rw [← heven, hpos (-x) (neg_pos.mpr hx), Real.cos_neg]
  · rw [normHyperBessel_zero, Real.cos_zero]
  · exact hpos x hx

/-- Exact first positive zero `hyperBesselFirstZero ![(-1 / 2 : ℝ)] = π / 2`, strictly enclosed
by the Aktas–Baricz–Singh bounds `√2 < π / 2 < √3`. -/
theorem hyperBesselFirstZero_neg_one_half :
    hyperBesselFirstZero ![(-1 / 2 : ℝ)] = Real.pi / 2 ∧
      Real.sqrt 2 < hyperBesselFirstZero ![(-1 / 2 : ℝ)] ∧
      hyperBesselFirstZero ![(-1 / 2 : ℝ)] < Real.sqrt 3 := by
  have hpi2 : hyperBesselFirstZero ![(-1 / 2 : ℝ)] = Real.pi / 2 := by
    rw [hyperBesselFirstZero_def]
    refine le_antisymm (csInf_le ⟨0, fun (_ : ℝ) h ↦ h.1.le⟩ ⟨half_pos Real.pi_pos, ?_⟩)
      (le_csInf ⟨Real.pi / 2, half_pos Real.pi_pos, ?_⟩ fun x ⟨hx0, hxz⟩ ↦ ?_)
    · rw [normHyperBessel_neg_one_half_eq_cos, Real.cos_pi_div_two]
    · rw [normHyperBessel_neg_one_half_eq_cos, Real.cos_pi_div_two]
    · by_contra! hlt
      have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      rw [← normHyperBessel_neg_one_half_eq_cos x, hxz] at hcos; exact lt_irrefl 0 hcos
  refine ⟨hpi2, ?_, ?_⟩
  · rw [hpi2, Real.sqrt_lt' (half_pos Real.pi_pos)]; nlinarith [Real.pi_gt_d2]
  · rw [hpi2, Real.lt_sqrt (half_pos Real.pi_pos).le]; nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]

end Hypergeometric
