module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PaperLib.NumberTheory.LFunctions.KorobovWeyl
public import PaperLib.NumberTheory.LFunctions.PostnikovPoly

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bilinear Reductions and Exponential Saving Extraction for Prime-Power Character Sums

Establishes the bilinear shift-and-Taylor reductions and multi-coordinate Korobov exponential
saving extraction for twisted character sums `∑_{N < n ≤ M} χ(n) n^{-it}` of Dirichlet
characters modulo prime powers `q = p ^ γ`.

## Main declarations

* `DirichletCharacter.norm_sum_mul_cpow_neg_I_le_bilinear_postnikov`: bilinear shift and Taylor
  reduction of `∑_{N < n ≤ M} χ(n) n^{-it}` to `bilinearWeylSum` via `PostnikovPoly`.
* `DirichletCharacter.norm_sum_mul_cpow_neg_I_le_bilinear_periodic`: prime-power periodic shift
  reduction when `γ ≤ κ` (so `p ^ γ ∣ p ^ κ`).
* `DirichletCharacter.norm_sum_mul_cpow_neg_I_le_bilinear_period` and
  `DirichletCharacter.norm_sum_mul_cpow_neg_I_le_bilinear_mul_period`: full-period (`q * x * y`)
  and multiple-period (`(q * d) * x * y`) bilinear shift reductions (valid for any `q ≥ 1`).
* `DirichletCharacter.norm_bilinearWeylSum_le_of_good_set_exp`: exponential saving extraction from
  `norm_bilinearWeylSum_pow_le_of_good_set` with `r = C_r * K`.
* `DirichletCharacter.sum_minInvDist_le_saving_of_rat_approx`: rational-approximation reduction
  into the `Δ * (9 * s^2 * (X * Y)^(j+1))` format.
-/

@[expose] public section

open Complex Real Finset Filter

namespace DirichletCharacter

/-! ### Section 1: Elementary Analytic and Bilinear Shift Lemmas -/

/-- Taylor remainder bound for `log (1 + u)` on `0 ≤ u`:
`|log (1 + u) - ∑_{j < K} (-1)^j u^(j+1) / (j + 1)| ≤ u^(K + 1) / (K + 1)`. -/
private lemma abs_log_one_add_sub_taylor_le (K : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.log (1 + u) -
        ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)| ≤
      u ^ (K + 1) / ((K + 1 : ℕ) : ℝ) := by
  let g : ℝ → ℝ := fun x ↦
    Real.log (1 + x) -
      ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  let h : ℝ → ℝ := fun x ↦ x ^ (K + 1) / ((K + 1 : ℕ) : ℝ)
  have hderiv_g : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g ((-x) ^ K / (1 + x)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa [one_div] using (hasDerivAt_id x |>.const_add 1).log hx1.ne'
    have hsum : HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * t ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        (∑ j ∈ Finset.range K, (-x) ^ j) x := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * x ^ j) x := by
        simpa using hasDerivAt_pow (j + 1) x
      have hd2 := (hd1.const_mul ((-1 : ℝ) ^ j)).div_const ((j + 1 : ℕ) : ℝ)
      convert hd2 using 1
      have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [show (-x) ^ j = (-1 : ℝ) ^ j * x ^ j by rw [← mul_pow, neg_one_mul]]
      field_simp [hj0]
    convert hlog.sub hsum using 1
    have hgeom := geom_sum_mul (-x) K
    have h1 : -x - 1 = -(1 + x) := by ring
    rw [h1] at hgeom
    field_simp [hx1.ne']
    linear_combination -hgeom
  have hderiv_h : ∀ x : ℝ, HasDerivAt h (x ^ K) x := fun x ↦ by
    have hd := (hasDerivAt_pow (K + 1) x).div_const ((K + 1 : ℕ) : ℝ)
    convert hd using 1
    have hK0 : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
    rw [Nat.add_sub_cancel]
    field_simp [hK0]
  have hbd_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u, |(-x) ^ K / (1 + x)| ≤ x ^ K := fun x hx ↦ by
    have hx1 : 1 ≤ 1 + x := by linarith [hx.1]
    rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hx.1, abs_of_pos (by linarith : 0 < 1 + x)]
    exact div_le_self (pow_nonneg hx.1 K) hx1
  have hsub1 : g u ≤ h u := by
    have hmono : MonotoneOn (fun x ↦ h x - g x) (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun x hx ↦ ((hderiv_h x).sub (hderiv_g x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ ((hderiv_h x).sub (hderiv_g x (interior_subset hx)))
          |>.differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      have hxs : x ∈ Set.Icc 0 u := interior_subset hx
      have hd : HasDerivAt (fun x ↦ h x - g x) (x ^ K - (-x) ^ K / (1 + x)) x :=
        (hderiv_h x).sub (hderiv_g x hxs)
      rw [hd.deriv]
      linarith [(abs_le.mp (hbd_deriv x hxs)).2]
    have h0 : h 0 - g 0 ≤ h u - g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    have hg0 : g 0 = 0 := by simp [g, zero_pow (Nat.succ_ne_zero _)]
    have hh0 : h 0 = 0 := by simp [h, zero_pow (Nat.succ_ne_zero K)]
    linarith
  have hsub2 : -h u ≤ g u := by
    have hmono : MonotoneOn (fun x ↦ h x + g x) (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun x hx ↦ ((hderiv_h x).add (hderiv_g x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ ((hderiv_h x).add (hderiv_g x (interior_subset hx)))
          |>.differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      have hxs : x ∈ Set.Icc 0 u := interior_subset hx
      have hd : HasDerivAt (fun x ↦ h x + g x) (x ^ K + (-x) ^ K / (1 + x)) x :=
        (hderiv_h x).add (hderiv_g x hxs)
      rw [hd.deriv]
      linarith [(abs_le.mp (hbd_deriv x hxs)).1]
    have h0 : h 0 + g 0 ≤ h u + g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    have hg0 : g 0 = 0 := by simp [g, zero_pow (Nat.succ_ne_zero _)]
    have hh0 : h 0 = 0 := by simp [h, zero_pow (Nat.succ_ne_zero K)]
    linarith
  exact abs_le.mpr ⟨hsub2, hsub1⟩

/-- Phase perturbation inequality: `‖exp (I * a) - exp (I * b)‖ ≤ |a - b|`. -/
private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have hfactor : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set δ : ℝ := a - b
  have hsq : ‖Complex.exp ((δ : ℂ) * I) - 1‖ = 2 * |Real.sin (δ / 2)| := by
    have hsq2 : ‖Complex.exp ((δ : ℂ) * I) - 1‖ ^ 2 = (2 * |Real.sin (δ / 2)|) ^ 2 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        one_re, one_im, I_re, I_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
      have hcos : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (δ / 2)
        rw [show 2 * (δ / 2) = δ by ring] at h
        linarith [Real.sin_sq_add_cos_sq (δ / 2)]
      have hsin : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
        have h := Real.sin_two_mul (δ / 2)
        rwa [show 2 * (δ / 2) = δ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (δ / 2)
      rw [hcos, hsin, mul_pow, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (Complex.exp ((δ : ℂ) * I) - 1), abs_nonneg (Real.sin (δ / 2))]
  rw [hsq]
  have hsin_le : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at hsin_le
  linarith

/-- Shifting an interval sum `∑_{n ∈ Icc (N+1) M} f n` by `d` incurs boundary error at most
`2 * d` when `‖f n‖ ≤ 1` for all `n`. -/
private lemma norm_sum_Icc_sub_shift_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (N M d : ℕ) :
    ‖(∑ n ∈ Finset.Icc (N + 1) M, f n) - (∑ m ∈ Finset.Icc (N + 1) M, f (m + d))‖ ≤
      2 * (d : ℝ) := by
  classical
  set S : Finset ℕ := Finset.Icc (N + 1) M
  set T : Finset ℕ := S.image (· + d)
  have hshift : ∑ n ∈ S, f (n + d) = ∑ m ∈ T, f m :=
    (Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)).symm
  rw [hshift]
  have hdecomp : (∑ n ∈ S, f n) - (∑ m ∈ T, f m) =
      (∑ n ∈ S \ T, f n) - (∑ m ∈ T \ S, f m) := by
    have h1 : (∑ n ∈ S \ T, f n) + (∑ n ∈ S ∩ T, f n) = ∑ n ∈ S, f n := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
    have h2 : (∑ m ∈ T \ S, f m) + (∑ m ∈ T ∩ S, f m) = ∑ m ∈ T, f m := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2
    linear_combination h2 - h1
  rw [hdecomp]
  have hST_sub : S \ T ⊆ Finset.Ico (N + 1) (N + 1 + d) := by
    intro n hn
    rcases Finset.mem_sdiff.mp hn with ⟨hnS, hnT⟩
    rcases Finset.mem_Icc.mp hnS with ⟨h1, h2⟩
    refine Finset.mem_Ico.mpr ⟨h1, ?_⟩
    by_contra hge
    push Not at hge
    apply hnT
    exact Finset.mem_image.mpr ⟨n - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hTS_sub : T \ S ⊆ Finset.Icc (M + 1) (M + d) := by
    intro m hm
    rcases Finset.mem_sdiff.mp hm with ⟨hmT, hmS⟩
    rcases Finset.mem_image.mp hmT with ⟨n, hnS, rfl⟩
    rcases Finset.mem_Icc.mp hnS with ⟨h1, h2⟩
    refine Finset.mem_Icc.mpr ⟨?_, by omega⟩
    by_contra hlt
    push Not at hlt
    exact hmS (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hcard1 : (S \ T).card ≤ d := by
    refine (Finset.card_le_card hST_sub).trans ?_
    rw [Nat.card_Ico]; omega
  have hcard2 : (T \ S).card ≤ d := by
    refine (Finset.card_le_card hTS_sub).trans ?_
    rw [Nat.card_Icc]; omega
  calc ‖(∑ n ∈ S \ T, f n) - (∑ m ∈ T \ S, f m)‖
      ≤ ‖∑ n ∈ S \ T, f n‖ + ‖∑ m ∈ T \ S, f m‖ := norm_sub_le _ _
    _ ≤ (∑ n ∈ S \ T, ‖f n‖) + (∑ m ∈ T \ S, ‖f m‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ _n ∈ S \ T, (1 : ℝ)) + (∑ _m ∈ T \ S, (1 : ℝ)) :=
          add_le_add (Finset.sum_le_sum fun n _ ↦ hf n) (Finset.sum_le_sum fun m _ ↦ hf m)
    _ = ((S \ T).card : ℝ) + ((T \ S).card : ℝ) := by simp
    _ ≤ (d : ℝ) + (d : ℝ) := add_le_add (Nat.cast_le.mpr hcard1) (Nat.cast_le.mpr hcard2)
    _ = 2 * (d : ℝ) := by ring

/-- Every complex Dirichlet character satisfies `‖χ x‖ ≤ 1`. -/
private lemma norm_dirichletChar_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ZMod q) : ‖χ x‖ ≤ 1 := by
  by_cases hu : IsUnit x
  · have hpow : (χ x) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
      rw [← map_pow]
      have h1 : x ^ Fintype.card (ZMod q)ˣ = 1 := by
        have hcard := congrArg Units.val (pow_card_eq_one (x := hu.unit))
        simpa only [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one] using hcard
      rw [h1, map_one]
    have hnorm : ‖χ x‖ ^ (Fintype.card (ZMod q)ˣ) = 1 := by rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : 1 ^ Fintype.card (ZMod q)ˣ < ‖χ x‖ ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
    rw [one_pow] at this; linarith
  · rw [χ.map_nonunit hu, norm_zero]; exact zero_le_one

/-- Generic bilinear shift and Taylor reduction for `∑_{N < n ≤ M} χ(n) n^{-it}` given a
decidable predicate `P : ℕ → Prop` (such that `χ (n + D * x * y) = 0` when `¬ P n`) and a
polynomial phase `φ` on arithmetic progressions of step `D` when `P n` holds. -/
private lemma norm_sum_mul_cpow_neg_I_le_bilinear_of_phase {q D K X Y N M : ℕ} [NeZero q]
    (P : ℕ → Prop) [DecidablePred P] (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hN : 1 ≤ N) (hM2N : M ≤ 2 * N) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (φ : ℕ → ℕ → ℝ)
    (hvanish : ∀ n : ℕ, ¬ P n → ∀ x y : ℕ, χ ((n + D * x * y : ℕ) : ZMod q) = 0)
    (hφ : ∀ n : ℕ, P n → ∀ x y : ℕ,
      χ ((n + D * x * y : ℕ) : ZMod q) =
        χ (n : ZMod q) * Complex.exp (2 * π * I *
          ((∑ j ∈ Finset.range K, φ n j * ((x : ℝ) * (y : ℝ)) ^ (j + 1) : ℝ) : ℂ))) :
    let θ : ℕ → Fin K → ℝ := fun n j ↦
      φ n (j : ℕ) -
        (-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
          ((D : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1)
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      2 * ((D * X * Y : ℕ) : ℝ) +
        |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) +
        (1 / ((X : ℝ) * (Y : ℝ))) *
          ∑ n ∈ (Finset.Icc (N + 1) M).filter P,
            ‖bilinearWeylSum K X Y (θ n)‖ := by
  intro θ
  have hXY_pos : (0 : ℝ) < (X : ℝ) * (Y : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set S : ℂ := ∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
  let f : ℕ → ℂ := fun n ↦ χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
  have hf_le : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n ↦ by
    dsimp only [f]
    rw [norm_mul]
    rcases eq_or_ne n 0 with rfl | hn0
    · by_cases ht0 : -(I * (t : ℂ)) = 0
      · rw [ht0, Complex.cpow_zero, norm_one, mul_one, Nat.cast_zero]
        exact norm_dirichletChar_le_one χ 0
      · simp only [Nat.cast_zero, Complex.zero_cpow ht0, norm_zero, mul_zero]
        exact zero_le_one
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hcp : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
      rw [hcp, mul_one]
      exact norm_dirichletChar_le_one χ n
  have havg : ‖S - (1 / (((X : ℝ) * (Y : ℝ) : ℝ) : ℂ)) *
        ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
          ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y)‖ ≤
      2 * ((D * X * Y : ℕ) : ℝ) := by
    have hdiff : S - (1 / (((X : ℝ) * (Y : ℝ) : ℝ) : ℂ)) *
          ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
            ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y) =
        (1 / (((X : ℝ) * (Y : ℝ) : ℝ) : ℂ)) *
          ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
            (S - ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y)) := by
      have hXY_c : (((X : ℝ) * (Y : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hXY_pos.ne'
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hXY_c]
      push_cast; ring
    rw [hdiff, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hXY_pos.le]
    have hsum_le : ‖∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
          (S - ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y))‖ ≤
        ((X : ℝ) * (Y : ℝ)) * (2 * ((D * X * Y : ℕ) : ℝ)) := by
      calc _ ≤ ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
              ‖S - ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _x ∈ Finset.range X, ∑ _y ∈ Finset.range Y,
              (2 * ((D * X * Y : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
            refine (norm_sum_Icc_sub_shift_le f hf_le N M (D * x * y)).trans ?_
            have hle : D * x * y ≤ D * X * Y :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.mem_range.mp hx).le)
                (Finset.mem_range.mp hy).le
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) zero_le_two
        _ = ((X : ℝ) * (Y : ℝ)) * (2 * ((D * X * Y : ℕ) : ℝ)) := by simp [mul_assoc]
    calc ((X : ℝ) * (Y : ℝ))⁻¹ * _
        ≤ ((X : ℝ) * (Y : ℝ))⁻¹ *
            (((X : ℝ) * (Y : ℝ)) * (2 * ((D * X * Y : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * ((D * X * Y : ℕ) : ℝ) := by field_simp [hXY_pos.ne']
  have hswap : ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
        ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y) =
      ∑ n ∈ (Finset.Icc (N + 1) M).filter P,
        ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, f (n + D * x * y) := by
    have hstep_a : ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
          ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y) =
        ∑ n ∈ Finset.Icc (N + 1) M,
          ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, f (n + D * x * y) := by
      have h1 : ∀ x ∈ Finset.range X,
          ∑ y ∈ Finset.range Y, ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y) =
            ∑ n ∈ Finset.Icc (N + 1) M, ∑ y ∈ Finset.range Y, f (n + D * x * y) :=
        fun x _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hstep_a]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnf ↦ ?_
    have hnotP : ¬ P n := fun hPn ↦ hnf (Finset.mem_filter.mpr ⟨hn, hPn⟩)
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    dsimp only [f]
    rw [hvanish n hnotP x y, zero_mul]
  have hterm_n : ∀ n ∈ (Finset.Icc (N + 1) M).filter P,
      ‖∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, f (n + D * x * y)‖ ≤
        ‖bilinearWeylSum K X Y (θ n)‖ +
          ((X : ℝ) * (Y : ℝ)) * |t| * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) := by
    intro n hn
    have hn_icc : n ∈ Finset.Icc (N + 1) M := (Finset.mem_filter.mp hn).1
    have hPn : P n := (Finset.mem_filter.mp hn).2
    have hn_gt : N < n := by have := (Finset.mem_Icc.mp hn_icc).1; omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hfn_norm : ‖f n‖ ≤ 1 := hf_le n
    have happrox_xy : ∀ x ∈ Finset.range X, ∀ y ∈ Finset.range Y,
        ‖f (n + D * x * y) -
          f n * Complex.exp (2 * π * I *
            ((∑ j : Fin K, θ n j *
              ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖ ≤
          |t| * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) := by
      intro x hx y hy
      set u : ℝ := ((D : ℝ) * ((x : ℝ) * (y : ℝ))) / (n : ℝ)
      have hu_nn : 0 ≤ u := by positivity
      have hu_le : u ≤ ((D * X * Y : ℕ) : ℝ) / (N : ℝ) := by
        have hnum : (D : ℝ) * ((x : ℝ) * (y : ℝ)) ≤ ((D * X * Y : ℕ) : ℝ) := by
          have hnat : D * (x * y) ≤ D * X * Y := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left _
              (Nat.mul_le_mul (Finset.mem_range.mp hx).le (Finset.mem_range.mp hy).le)
          exact_mod_cast hnat
        calc u ≤ ((D * X * Y : ℕ) : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right hnum hn_pos.le
          _ ≤ ((D * X * Y : ℕ) : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hN_pos (Nat.cast_le.mpr hn_gt.le)
      have hχ_shift := hφ n hPn x y
      have hcpow_shift : ((n + D * x * y : ℕ) : ℂ) ^ (-(I * (t : ℂ))) =
          (n : ℂ) ^ (-(I * (t : ℂ))) *
            Complex.exp (((-t * Real.log (1 + u) : ℝ) : ℂ) * I) := by
        have h1u_pos : 0 < 1 + u := by linarith
        have hpos_sum : (0 : ℝ) < ((n + D * x * y : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul_r : ((n + D * x * y : ℕ) : ℝ) = (n : ℝ) * (1 + u) := by
          dsimp only [u]; push_cast; field_simp [hn_pos.ne']
        have hne_sum : (((n + D * x * y : ℕ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hpos_sum.ne'
        have hne_n : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hne_sum,
          ← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hne_n, ← Complex.exp_add]
        congr 1
        rw [← Complex.ofReal_log hpos_sum.le, ← Complex.ofReal_log hn_pos.le,
          hmul_r, Real.log_mul hn_pos.ne' h1u_pos.ne']
        push_cast; ring
      set Pr : ℝ := ∑ j ∈ Finset.range K, φ n j * ((x : ℝ) * (y : ℝ)) ^ (j + 1)
      set Tsum : ℝ :=
        ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
      have hphase_eq : 2 * π * I *
            ((∑ j : Fin K, θ n j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ) =
          2 * π * I * (Pr : ℂ) + (((-t * Tsum : ℝ) : ℂ) * I) := by
        have hsum_split : ∑ j : Fin K, θ n j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) =
            Pr - t / (2 * π) * Tsum := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦
            (φ n j - (-1 : ℝ) ^ j * t / (2 * π * ((j + 1 : ℕ) : ℝ)) *
              ((D : ℝ) / (n : ℝ)) ^ (j + 1)) * ((x : ℝ) * (y : ℝ)) ^ (j + 1))]
          simp only [sub_mul, Finset.sum_sub_distrib, Pr, Tsum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [u]
          have hpow_u : ((D : ℝ) * ((x : ℝ) * (y : ℝ)) / (n : ℝ)) ^ (j + 1) =
              ((D : ℝ) / (n : ℝ)) ^ (j + 1) * ((x : ℝ) * (y : ℝ)) ^ (j + 1) := by
            rw [div_pow, mul_pow, div_pow]; ring
          rw [hpow_u]
          have hpi : (2 * π : ℝ) ≠ 0 := by positivity
          have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          field_simp [hpi, hj0]
        rw [hsum_split]; push_cast
        have hpi : (2 * (π : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        field_simp [hpi]; ring
      have hfactor : f (n + D * x * y) -
          f n * Complex.exp (2 * π * I *
            ((∑ j : Fin K, θ n j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ)) =
          f n * Complex.exp (2 * π * I * (Pr : ℂ)) *
            (Complex.exp (((-t * Real.log (1 + u) : ℝ) : ℂ) * I) -
              Complex.exp (((-t * Tsum : ℝ) : ℂ) * I)) := by
        dsimp only [f]
        rw [hχ_shift, hcpow_shift, hphase_eq, Complex.exp_add]
        ring
      rw [hfactor, norm_mul, norm_mul]
      have hexpP : ‖Complex.exp (2 * π * I * (Pr : ℂ))‖ = 1 := by
        rw [show 2 * π * I * (Pr : ℂ) = ((2 * π * Pr : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hexpP, mul_one]
      calc ‖f n‖ * ‖Complex.exp (((-t * Real.log (1 + u) : ℝ) : ℂ) * I) -
              Complex.exp (((-t * Tsum : ℝ) : ℂ) * I)‖
          ≤ 1 * |-t * Real.log (1 + u) - (-t * Tsum)| :=
            mul_le_mul hfn_norm (norm_exp_I_sub_exp_I_le _ _) (norm_nonneg _) zero_le_one
        _ = |t| * |Real.log (1 + u) - Tsum| := by
            rw [one_mul, show -t * Real.log (1 + u) - -t * Tsum = (-t) * (Real.log (1 + u) - Tsum)
              by ring, abs_mul, abs_neg]
        _ ≤ |t| * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (abs_log_one_add_sub_taylor_le K hu_nn) (abs_nonneg t)
        _ ≤ |t| * u ^ (K + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
            exact div_le_self (pow_nonneg hu_nn _) (by exact_mod_cast (by omega : 1 ≤ K + 1))
        _ ≤ |t| * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_nn hu_le _) (abs_nonneg t)
    let g_xy : ℕ → ℕ → ℂ := fun x y ↦
      Complex.exp (2 * π * I *
        ((∑ j : Fin K, θ n j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))
    have hweyl_eq : bilinearWeylSum K X Y (θ n) =
        ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, g_xy x y := rfl
    have hsplit : ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, f (n + D * x * y) =
        f n * bilinearWeylSum K X Y (θ n) +
          ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
            (f (n + D * x * y) - f n * g_xy x y) := by
      rw [hweyl_eq]
      simp only [Finset.mul_sum, Finset.sum_sub_distrib, add_sub_cancel]
    rw [hsplit]
    calc _ ≤ ‖f n * bilinearWeylSum K X Y (θ n)‖ +
            ‖∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
              (f (n + D * x * y) - f n * g_xy x y)‖ :=
          norm_add_le _ _
      _ ≤ ‖bilinearWeylSum K X Y (θ n)‖ +
            ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
              (|t| * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1)) := by
          refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy ↦ happrox_xy x hx y hy)))
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hfn_norm
      _ = ‖bilinearWeylSum K X Y (θ n)‖ +
            ((X : ℝ) * (Y : ℝ)) * |t| * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) := by
          simp [mul_assoc]
  have hcard_filt : (((Finset.Icc (N + 1) M).filter P).card : ℝ) ≤ (N : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Icc (N + 1) M) P
    have h2 : (Finset.Icc (N + 1) M).card ≤ N := by rw [Nat.card_Icc]; omega
    exact Nat.cast_le.mpr (h1.trans h2)
  have htri : ‖S‖ ≤ ‖S - (1 / (((X : ℝ) * (Y : ℝ) : ℝ) : ℂ)) *
        ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
          ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y)‖ +
      ‖(1 / (((X : ℝ) * (Y : ℝ) : ℝ) : ℂ)) *
        ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
          ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y)‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (S - (1 / (((X : ℝ) * (Y : ℝ) : ℝ) : ℂ)) *
        ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
          ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y))
      ((1 / (((X : ℝ) * (Y : ℝ) : ℝ) : ℂ)) *
        ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
          ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y))
  have hmain_le : ‖(1 / (((X : ℝ) * (Y : ℝ) : ℝ) : ℂ)) *
        ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
          ∑ n ∈ Finset.Icc (N + 1) M, f (n + D * x * y)‖ ≤
      |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) +
        (1 / ((X : ℝ) * (Y : ℝ))) *
          ∑ n ∈ (Finset.Icc (N + 1) M).filter P,
            ‖bilinearWeylSum K X Y (θ n)‖ := by
    rw [hswap, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hXY_pos.le]
    have hsum_n : ‖∑ n ∈ (Finset.Icc (N + 1) M).filter P,
          ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, f (n + D * x * y)‖ ≤
        (∑ n ∈ (Finset.Icc (N + 1) M).filter P,
          ‖bilinearWeylSum K X Y (θ n)‖) +
          ((X : ℝ) * (Y : ℝ)) * |t| * (N : ℝ) *
            (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) := by
      calc _ ≤ ∑ n ∈ (Finset.Icc (N + 1) M).filter P,
              ‖∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, f (n + D * x * y)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ (Finset.Icc (N + 1) M).filter P,
              (‖bilinearWeylSum K X Y (θ n)‖ +
                ((X : ℝ) * (Y : ℝ)) * |t| *
                  (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1)) :=
            Finset.sum_le_sum hterm_n
        _ = (∑ n ∈ (Finset.Icc (N + 1) M).filter P,
              ‖bilinearWeylSum K X Y (θ n)‖) +
            (((Finset.Icc (N + 1) M).filter P).card : ℝ) *
              (((X : ℝ) * (Y : ℝ)) * |t| *
                (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (∑ n ∈ (Finset.Icc (N + 1) M).filter P,
              ‖bilinearWeylSum K X Y (θ n)‖) +
            (N : ℝ) * (((X : ℝ) * (Y : ℝ)) * |t| *
              (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1)) := by gcongr
        _ = _ := by ring
    calc ((X : ℝ) * (Y : ℝ))⁻¹ * _
        ≤ ((X : ℝ) * (Y : ℝ))⁻¹ *
            ((∑ n ∈ (Finset.Icc (N + 1) M).filter P,
                ‖bilinearWeylSum K X Y (θ n)‖) +
              ((X : ℝ) * (Y : ℝ)) * |t| * (N : ℝ) *
                (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1)) :=
          mul_le_mul_of_nonneg_left hsum_n (by positivity)
      _ = |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) +
            (1 / ((X : ℝ) * (Y : ℝ))) *
              ∑ n ∈ (Finset.Icc (N + 1) M).filter P,
                ‖bilinearWeylSum K X Y (θ n)‖ := by field_simp [hXY_pos.ne']; ring
  linarith

/-- **Bilinear shift and Taylor reduction for twisted prime-power character sums**:
given `p` prime, `κ ≥ 2`, `κ < γ`, `K ≥ 1` with
`γ + (postnikovLcm K).factorization p ≤ κ * (K + 1)`, `X, Y ≥ 1`, `N < M ≤ 2 * N`, and
`χ : DirichletCharacter ℂ (p ^ γ)`, there exists `A < p ^ (γ - κ)` (with `¬ (p ∣ A)` when
`χ.IsPrimitive`) such that
`‖∑_{n ∈ Icc (N+1) M} χ n * n^(-I * t)‖` is bounded by
`2 * p^κ * X * Y + |t| * N * (p^κ * X * Y / N)^(K+1) +
  (1 / (X * Y)) * ∑_{n ∈ Icc (N+1) M, ¬(p ∣ n)} ‖bilinearWeylSum K X Y (θ n)‖`,
where `θ n j` combines `postnikovPhaseCoeff p κ γ A n j` with the Taylor log-phase. -/
theorem norm_sum_mul_cpow_neg_I_le_bilinear_postnikov {p κ γ K X Y N M : ℕ}
    (hp : p.Prime) (hκ : 2 ≤ κ) (hκγ : κ < γ) (hK : 1 ≤ K)
    (hγK : γ + (postnikovLcm K).factorization p ≤ κ * (K + 1))
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hN : 1 ≤ N) (hM2N : M ≤ 2 * N)
    (χ : DirichletCharacter ℂ (p ^ γ)) (t : ℝ) :
    ∃ A : ℕ, A < p ^ (γ - κ) ∧ (χ.IsPrimitive → ¬ (p ∣ A)) ∧
      let θ : ℕ → Fin K → ℝ := fun n j ↦
        postnikovPhaseCoeff p κ γ A (n : ℤ) (j : ℕ) -
          (-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
            (((p ^ κ : ℕ) : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1)
      ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
        2 * ((p ^ κ * X * Y : ℕ) : ℝ) +
          |t| * (N : ℝ) * (((p ^ κ * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) +
          (1 / ((X : ℝ) * (Y : ℝ))) *
            ∑ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ ¬ (p ∣ n)),
              ‖bilinearWeylSum K X Y (θ n)‖ := by
  have : NeZero (p ^ γ) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨A, hAlt, hprim, hphase⟩ := exists_postnikov_poly_phase hp hκ hκγ hK hγK χ
  refine ⟨A, hAlt, hprim, ?_⟩
  refine norm_sum_mul_cpow_neg_I_le_bilinear_of_phase (q := p ^ γ) (D := p ^ κ) (K := K)
    (P := fun n ↦ ¬ (p ∣ n)) hX hY hN hM2N χ t
    (fun n j ↦ postnikovPhaseCoeff p κ γ A (n : ℤ) j)
    (fun n hdvd x y ↦ by
      have hdvd' : p ∣ n := not_not.mp hdvd
      have hnot_unit : ¬ IsUnit ((n + p ^ κ * x * y : ℕ) : ZMod (p ^ γ)) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have h1 : p ∣ n + p ^ κ * x * y :=
          dvd_add hdvd' (((dvd_pow_self p (by omega)).mul_right _).mul_right _)
        have h2 : p ∣ p ^ γ := dvd_pow_self p (by omega)
        exact hp.not_dvd_one (Nat.dvd_gcd h1 h2 |> fun h ↦ by rwa [hcop.gcd_eq_one] at h)
      exact χ.map_nonunit hnot_unit)
    (fun n hndvd x y ↦ by
      have hcop_n : IsCoprime (n : ℤ) (p : ℤ) := by
        exact_mod_cast (hp.coprime_iff_not_dvd.mpr hndvd).symm
      have hcast : ((n + p ^ κ * x * y : ℕ) : ZMod (p ^ γ)) =
          (((n : ℤ) + (p : ℤ) ^ κ * ((x * y : ℕ) : ℤ) : ℤ) : ZMod (p ^ γ)) := by
        push_cast; ring
      rw [hcast, hphase (n : ℤ) ((x * y : ℕ) : ℤ) hcop_n, Int.cast_natCast]
      have hsum_eq : ∑ j ∈ Finset.range K,
            postnikovPhaseCoeff p κ γ A (n : ℤ) j * (((x * y : ℕ) : ℤ) : ℝ) ^ (j + 1) =
          ∑ j ∈ Finset.range K,
            postnikovPhaseCoeff p κ γ A (n : ℤ) j * ((x : ℝ) * (y : ℝ)) ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
      rw [hsum_eq])

/-- Periodic bilinear reduction when `γ ≤ κ` (so `p ^ γ ∣ p ^ κ` and `χ` is constant
on shifts). -/
theorem norm_sum_mul_cpow_neg_I_le_bilinear_periodic {p κ γ K X Y N M : ℕ}
    (hp : p.Prime) (hγ : 1 ≤ γ) (hγκ : γ ≤ κ)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hN : 1 ≤ N) (hM2N : M ≤ 2 * N)
    (χ : DirichletCharacter ℂ (p ^ γ)) (t : ℝ) :
    let θ : ℕ → Fin K → ℝ := fun n j ↦
      -((-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
        (((p ^ κ : ℕ) : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1))
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      2 * ((p ^ κ * X * Y : ℕ) : ℝ) +
        |t| * (N : ℝ) * (((p ^ κ * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) +
        (1 / ((X : ℝ) * (Y : ℝ))) *
          ∑ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ ¬ (p ∣ n)),
            ‖bilinearWeylSum K X Y (θ n)‖ := by
  have : NeZero (p ^ γ) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h0 := norm_sum_mul_cpow_neg_I_le_bilinear_of_phase (q := p ^ γ) (D := p ^ κ) (K := K)
    (P := fun n ↦ ¬ (p ∣ n)) hX hY hN hM2N χ t (fun _ _ ↦ 0)
    (fun n hdvd x y ↦ by
      have hdvd' : p ∣ n := not_not.mp hdvd
      have hnot_unit : ¬ IsUnit ((n + p ^ κ * x * y : ℕ) : ZMod (p ^ γ)) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have h1 : p ∣ n + p ^ κ * x * y :=
          dvd_add hdvd' (((dvd_pow_self p (by omega)).mul_right _).mul_right _)
        have h2 : p ∣ p ^ γ := dvd_pow_self p (by omega)
        exact hp.not_dvd_one (Nat.dvd_gcd h1 h2 |> fun h ↦ by rwa [hcop.gcd_eq_one] at h)
      exact χ.map_nonunit hnot_unit)
    (fun n _ x y ↦ by
      have hdvd : p ^ γ ∣ p ^ κ * x * y := ((pow_dvd_pow p hγκ).mul_right x).mul_right y
      have hzero : ((p ^ κ * x * y : ℕ) : ZMod (p ^ γ)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simp only [Nat.cast_add, hzero, add_zero, zero_mul, Finset.sum_const_zero,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one])
  simpa only [zero_sub] using h0

/-! ### Section 2: Multi-Coordinate Korobov Saving Extraction Helper -/

/-- Auxiliary elementary inequality: `(1 - 1 / x) ^ m ≤ exp (-m / x)` for `x ≥ 1`. -/
private lemma one_sub_inv_pow_le_exp {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    (1 - 1 / x) ^ m ≤ Real.exp (-(m : ℝ) / x) := by
  have h1 : 0 ≤ 1 - 1 / x := by
    have : 1 / x ≤ 1 := div_le_one_of_le₀ hx (by positivity)
    linarith
  have h2 : 1 - 1 / x ≤ Real.exp (-(1 / x)) := by
    have := Real.add_one_le_exp (-(1 / x))
    linarith
  calc (1 - 1 / x) ^ m ≤ (Real.exp (-(1 / x))) ^ m := pow_le_pow_left₀ h1 h2 m
    _ = Real.exp ((m : ℝ) * (-(1 / x))) := (Real.exp_natCast_mul m _).symm
    _ = Real.exp (-(m : ℝ) / x) := by congr 1; ring

/-- Auxiliary extraction: from a good coordinate set `J ⊆ Fin K` with `c₁ * K ≤ J.card` and
uniform saving `Δ ≤ (X * Y) ^ (-α * K)` on `J` (with `r = C_r * K`, `s = (2 + C_r) * K ^ 2`,
and `exp (-C_r) ≤ c₁ * α / 2`), we obtain a clean exponential saving
`‖bilinearWeylSum K X Y θ‖ ≤
  (X * Y) * exp (-(c₁ * α / (16 * (2 + C_r)^2)) * log (X * Y) / K^2)`
provided `K ≥ 2` and
`(12 * (2 + C_r)^2) * K * log (9 * (2 + C_r)^2 * K^4) ≤ (c₁ * α / 4) * log (X * Y)`. -/
theorem norm_bilinearWeylSum_le_of_good_set_exp
    {K X Y C_r : ℕ} {c₁ α : ℝ} (hK : 2 ≤ K) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hc₁ : 0 < c₁) (hα : 0 < α)
    (hCr : Real.exp (-(C_r : ℝ)) ≤ c₁ * α / 2)
    (θ : Fin K → ℝ) (J : Finset (Fin K))
    (hJ_card : c₁ * (K : ℝ) ≤ (J.card : ℝ))
    (hgood : ∀ j ∈ J,
      ∑ u ∈ Finset.Icc (-(((2 * K ^ 2 + (C_r * K) * K) * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
          (((2 * K ^ 2 + (C_r * K) * K) * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
        minInvDist
            (2 * (((2 * K ^ 2 + (C_r * K) * K) * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1)
            (θ j * (u : ℝ)) ≤
        ((X : ℝ) * (Y : ℝ)) ^ (-α * (K : ℝ)) *
          (9 * ((2 * K ^ 2 + (C_r * K) * K : ℕ) : ℝ) ^ 2 *
            ((X : ℝ) * (Y : ℝ)) ^ ((j : ℕ) + 1)))
    (hXY_large :
      (12 * ((2 + C_r : ℕ) : ℝ) ^ 2) * (K : ℝ) *
          Real.log (9 * ((2 + C_r : ℕ) : ℝ) ^ 2 * (K : ℝ) ^ 4) ≤
        (c₁ * α / 4) * Real.log ((X : ℝ) * (Y : ℝ))) :
    let s_coeff : ℝ := ((2 + C_r : ℕ) : ℝ)
    ‖bilinearWeylSum K X Y θ‖ ≤
      ((X : ℝ) * (Y : ℝ)) *
        Real.exp (-(c₁ * α / (16 * s_coeff ^ 2)) *
          Real.log ((X : ℝ) * (Y : ℝ)) / (K : ℝ) ^ 2) := by
  intro s_coeff
  let r : ℕ := C_r * K
  let s : ℕ := 2 * K ^ 2 + r * K
  let XY : ℝ := (X : ℝ) * (Y : ℝ)
  have hXY_ge1 : 1 ≤ XY := by
    have hX1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
    have hY1 : (1 : ℝ) ≤ Y := Nat.one_le_cast.mpr hY
    exact one_le_mul_of_one_le_of_one_le hX1 hY1
  have hXY_pos : 0 < XY := by linarith
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hs_eq : (s : ℝ) = s_coeff * (K : ℝ) ^ 2 := by
    dsimp only [s, r, s_coeff]; push_cast; ring
  have hs_coeff_ge2 : (2 : ℝ) ≤ s_coeff := by
    dsimp only [s_coeff]; exact_mod_cast (by omega : 2 ≤ 2 + C_r)
  have hbase := norm_bilinearWeylSum_pow_le_of_good_set (r := r) hK hX hY θ J hgood
  have hdef : (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r ≤
      (c₁ * α / 2) * (K : ℝ) ^ 2 := by
    have hK_le : (K : ℝ) * ((K : ℝ) + 1) / 2 ≤ (K : ℝ) ^ 2 := by nlinarith
    have hexp : (1 - 1 / (K : ℝ)) ^ r ≤ Real.exp (-(C_r : ℝ)) := by
      calc (1 - 1 / (K : ℝ)) ^ r ≤ Real.exp (-(r : ℝ) / (K : ℝ)) :=
            one_sub_inv_pow_le_exp (by linarith) r
        _ = Real.exp (-(C_r : ℝ)) := by
            congr 1; dsimp only [r]; push_cast; field_simp [hK_pos.ne']
    have h1 : (1 - 1 / (K : ℝ)) ^ r ≤ c₁ * α / 2 := hexp.trans hCr
    have hnn : 0 ≤ (1 - 1 / (K : ℝ)) ^ r := pow_nonneg (by
      have : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hK_pos.le
      linarith) r
    calc (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r
        ≤ (K : ℝ) ^ 2 * (c₁ * α / 2) := mul_le_mul hK_le h1 hnn (by positivity)
      _ = (c₁ * α / 2) * (K : ℝ) ^ 2 := by ring
  have hΔ_pow : (XY ^ (-α * (K : ℝ))) ^ J.card ≤ XY ^ (-(c₁ * α) * (K : ℝ) ^ 2) := by
    rw [← Real.rpow_natCast (XY ^ (-α * (K : ℝ))) J.card, ← Real.rpow_mul hXY_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hXY_ge1 ?_
    have : (c₁ * (K : ℝ)) * (α * (K : ℝ)) ≤ (J.card : ℝ) * (α * (K : ℝ)) :=
      mul_le_mul_of_nonneg_right hJ_card (by positivity)
    linarith
  have hXY_comb :
      XY ^ ((K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r) *
        (XY ^ (-α * (K : ℝ))) ^ J.card ≤
      Real.exp (-(c₁ * α / 2) * (K : ℝ) ^ 2 * Real.log XY) := by
    calc _ ≤ XY ^ ((c₁ * α / 2) * (K : ℝ) ^ 2) * XY ^ (-(c₁ * α) * (K : ℝ) ^ 2) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hXY_ge1 hdef) hΔ_pow
            (by positivity) (by positivity)
      _ = XY ^ (-(c₁ * α / 2) * (K : ℝ) ^ 2) := by
          rw [← Real.rpow_add hXY_pos]; congr 1; ring
      _ = Real.exp (-(c₁ * α / 2) * (K : ℝ) ^ 2 * Real.log XY) := by
          rw [Real.rpow_def_of_pos hXY_pos]; congr 1; ring
  let B : ℝ := 9 * s_coeff ^ 2 * (K : ℝ) ^ 4
  have hpref : (4 * (s : ℝ)) ^ (4 * K ^ 3 + 8 * r * s) * (9 * (s : ℝ) ^ 2) ^ K ≤
      Real.exp ((12 * s_coeff ^ 2) * (K : ℝ) ^ 3 * Real.log B) := by
    have hK_ge1 : (1 : ℝ) ≤ K := by linarith
    have hK2_le_K4 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      calc (K : ℝ) ^ 2 = (K : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (K : ℝ) ^ 2 * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = (K : ℝ) ^ 4 := by ring
    have h4s_le : 4 * (s : ℝ) ≤ B := by
      dsimp only [B]
      rw [hs_eq, ← mul_assoc]
      have hsc_le : 4 * s_coeff ≤ 9 * s_coeff ^ 2 := by nlinarith
      exact mul_le_mul hsc_le hK2_le_K4 (sq_nonneg _) (by positivity)
    have h9s_le : 9 * (s : ℝ) ^ 2 = B := by
      dsimp only [B]; rw [hs_eq]; ring
    have hbase_ge1 : 1 ≤ B := by
      dsimp only [B]
      have h1 : (1 : ℝ) ≤ s_coeff ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ (K : ℝ) ^ 4 := one_le_pow₀ hK_ge1
      nlinarith
    have hbase_pos : 0 < B := by linarith
    have hexp_le : ((4 * K ^ 3 + 8 * r * s + K : ℕ) : ℝ) ≤
        (12 * s_coeff ^ 2) * (K : ℝ) ^ 3 := by
      have hnat : 4 * K ^ 3 + 8 * r * s + K ≤ 12 * (2 + C_r) ^ 2 * K ^ 3 := by
        have hr_le : r ≤ (2 + C_r) * K := by dsimp only [r]; nlinarith
        have hs_eq_n : s = (2 + C_r) * K ^ 2 := by dsimp only [s, r]; ring
        have h1 : 8 * r * s ≤ 8 * (2 + C_r) ^ 2 * K ^ 3 := by
          rw [hs_eq_n]
          calc 8 * r * ((2 + C_r) * K ^ 2)
              ≤ 8 * ((2 + C_r) * K) * ((2 + C_r) * K ^ 2) := by gcongr
            _ = 8 * (2 + C_r) ^ 2 * K ^ 3 := by ring
        have h2 : K ≤ K ^ 3 := by
          have : 1 ≤ K ^ 2 := by nlinarith
          calc K = K * 1 := (mul_one K).symm
            _ ≤ K * K ^ 2 := Nat.mul_le_mul_left K this
            _ = K ^ 3 := by ring
        have h3 : 5 ≤ 4 * (2 + C_r) ^ 2 := by nlinarith
        have h4 : 5 * K ^ 3 ≤ 4 * (2 + C_r) ^ 2 * K ^ 3 := Nat.mul_le_mul_right (K ^ 3) h3
        calc 4 * K ^ 3 + 8 * r * s + K
            ≤ 4 * K ^ 3 + 8 * (2 + C_r) ^ 2 * K ^ 3 + K ^ 3 := by omega
          _ = 5 * K ^ 3 + 8 * (2 + C_r) ^ 2 * K ^ 3 := by ring
          _ ≤ 4 * (2 + C_r) ^ 2 * K ^ 3 + 8 * (2 + C_r) ^ 2 * K ^ 3 := Nat.add_le_add_right h4 _
          _ = 12 * (2 + C_r) ^ 2 * K ^ 3 := by ring
      have hcast : ((4 * K ^ 3 + 8 * r * s + K : ℕ) : ℝ) ≤
          ((12 * (2 + C_r) ^ 2 * K ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa only [s_coeff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    calc (4 * (s : ℝ)) ^ (4 * K ^ 3 + 8 * r * s) * (9 * (s : ℝ) ^ 2) ^ K
        ≤ B ^ (4 * K ^ 3 + 8 * r * s) * B ^ K := by
          rw [h9s_le]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4s_le _)
            (by positivity)
      _ = B ^ (4 * K ^ 3 + 8 * r * s + K) := (pow_add _ _ _).symm
      _ = Real.exp (((4 * K ^ 3 + 8 * r * s + K : ℕ) : ℝ) * Real.log B) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]; congr 1; ring
      _ ≤ Real.exp ((12 * s_coeff ^ 2) * (K : ℝ) ^ 3 * Real.log B) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_le (Real.log_nonneg hbase_ge1))
  have hpref_vs_save :
      (12 * s_coeff ^ 2) * (K : ℝ) ^ 3 * Real.log B +
        -(c₁ * α / 2) * (K : ℝ) ^ 2 * Real.log XY ≤
      -(c₁ * α / 4) * (K : ℝ) ^ 2 * Real.log XY := by
    have hmul : (K : ℝ) ^ 2 * ((12 * s_coeff ^ 2) * (K : ℝ) * Real.log B) ≤
        (K : ℝ) ^ 2 * ((c₁ * α / 4) * Real.log XY) :=
      mul_le_mul_of_nonneg_left hXY_large (sq_nonneg (K : ℝ))
    have hL : (K : ℝ) ^ 2 * ((12 * s_coeff ^ 2) * (K : ℝ) * Real.log B) =
        (12 * s_coeff ^ 2) * (K : ℝ) ^ 3 * Real.log B := by ring
    have hR : (K : ℝ) ^ 2 * ((c₁ * α / 4) * Real.log XY) =
        (c₁ * α / 4) * (K : ℝ) ^ 2 * Real.log XY := by ring
    rw [hL, hR] at hmul
    linarith
  have hpow_le : ‖bilinearWeylSum K X Y θ‖ ^ (4 * s ^ 2) ≤
      (XY * Real.exp (-(c₁ * α / (16 * s_coeff ^ 2)) * Real.log XY / (K : ℝ) ^ 2)) ^
        (4 * s ^ 2) := by
    have hexp_mul :
        (Real.exp (-(c₁ * α / (16 * s_coeff ^ 2)) * Real.log XY / (K : ℝ) ^ 2)) ^ (4 * s ^ 2) =
        Real.exp (-(c₁ * α / 4) * (K : ℝ) ^ 2 * Real.log XY) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      rw [hs_eq]
      have hs_ne : s_coeff ≠ 0 := by linarith
      field_simp [hs_ne, hK_pos.ne']
      ring
    rw [mul_pow, hexp_mul]
    have h1 := mul_le_mul hpref hXY_comb (by positivity) (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hXY_pos.le (4 * s ^ 2))
    have h3 : XY ^ (4 * s ^ 2) *
        (Real.exp ((12 * s_coeff ^ 2) * (K : ℝ) ^ 3 * Real.log B) *
          Real.exp (-(c₁ * α / 2) * (K : ℝ) ^ 2 * Real.log XY)) ≤
        XY ^ (4 * s ^ 2) * Real.exp (-(c₁ * α / 4) * (K : ℝ) ^ 2 * Real.log XY) := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpref_vs_save)
        (pow_nonneg hXY_pos.le (4 * s ^ 2))
    have hbase' : ‖bilinearWeylSum K X Y θ‖ ^ (4 * s ^ 2) ≤
        XY ^ (4 * s ^ 2) *
          (((4 * (s : ℝ)) ^ (4 * K ^ 3 + 8 * r * s) * (9 * (s : ℝ) ^ 2) ^ K) *
            (XY ^ ((K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r) *
              (XY ^ (-α * (K : ℝ))) ^ J.card)) := by
      refine hbase.trans_eq ?_; ring
    exact hbase'.trans (h2.trans h3)
  have h4s_ne : 4 * s ^ 2 ≠ 0 := by
    have hs1 : 1 ≤ s := by
      dsimp only [s, r]
      have : 4 ≤ K ^ 2 := by nlinarith
      omega
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega))
  have hRHS_nn : 0 ≤ XY *
      Real.exp (-(c₁ * α / (16 * s_coeff ^ 2)) * Real.log XY / (K : ℝ) ^ 2) :=
    mul_nonneg hXY_pos.le (Real.exp_pos _).le
  exact le_of_pow_le_pow_left₀ h4s_ne hRHS_nn hpow_le

/-- Helper reducing `sum_minInvDist_le_of_rat_approx` into the `Δ * (9 * s^2 * (X * Y)^(j+1))`
format required by `norm_bilinearWeylSum_le_of_good_set_exp`. -/
theorem sum_minInvDist_le_saving_of_rat_approx {s X Y j q : ℕ} {a : ℤ} {θ Δ : ℝ}
    (hs : 1 ≤ s) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hq : 1 ≤ q)
    (hcop : Int.gcd a (q : ℤ) = 1)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤
      1 / (4 * (q : ℝ) * (2 * ((s * Y ^ (j + 1) : ℕ) : ℝ) + 1)))
    (h1 : 8 / (q : ℝ) ≤ Δ)
    (h2 : 12 / ((X : ℝ) ^ (j + 1)) ≤ Δ)
    (h3 : 2 * (1 + Real.log (q : ℝ)) / ((Y : ℝ) ^ (j + 1)) ≤ Δ)
    (h4 : 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) / (((X : ℝ) * (Y : ℝ)) ^ (j + 1)) ≤ Δ) :
    ∑ u ∈ Finset.Icc (-((s * X ^ (j + 1) : ℕ) : ℤ)) ((s * X ^ (j + 1) : ℕ) : ℤ),
      minInvDist (2 * ((s * Y ^ (j + 1) : ℕ) : ℝ) + 1) (θ * (u : ℝ)) ≤
      Δ * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by
  set U : ℕ := s * X ^ (j + 1)
  set V : ℝ := 2 * ((s * Y ^ (j + 1) : ℕ) : ℝ) + 1
  have hV_ge1 : 1 ≤ V := by
    dsimp only [V]; linarith [Nat.cast_nonneg (α := ℝ) (s * Y ^ (j + 1))]
  have hbase := sum_minInvDist_le_of_rat_approx (U := U) hq hV_ge1 hcop happrox
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hV_le : V ≤ 3 * (s : ℝ) * (Y : ℝ) ^ (j + 1) := by
    dsimp only [V]
    have h1' : (1 : ℝ) ≤ (s : ℝ) * (Y : ℝ) ^ (j + 1) := by
      have : (1 : ℝ) ≤ (Y : ℝ) ^ (j + 1) := one_le_pow₀ (Nat.one_le_cast.mpr hY)
      nlinarith
    push_cast; linarith
  have hU_eq : (U : ℝ) = (s : ℝ) * (X : ℝ) ^ (j + 1) := by dsimp only [U]; push_cast; ring
  have hXY_pow : ((X : ℝ) * (Y : ℝ)) ^ (j + 1) = (X : ℝ) ^ (j + 1) * (Y : ℝ) ^ (j + 1) :=
    mul_pow _ _ _
  have hS : (0 : ℝ) < 9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1) := by positivity
  have hs_le_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have h1_le_sq : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have ht1 : (2 * ((U : ℝ) / (q : ℝ))) * (3 * V) ≤
      (Δ / 4) * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by
    calc _ ≤ (2 * ((U : ℝ) / (q : ℝ))) *
            (3 * (3 * (s : ℝ) * (Y : ℝ) ^ (j + 1))) := by gcongr
      _ = ((8 / (q : ℝ)) / 4) * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by
          rw [hU_eq, hXY_pow]; ring
      _ ≤ (Δ / 4) * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by gcongr
  have ht2 : 3 * (3 * V) ≤
      (Δ / 4) * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by
    calc 3 * (3 * V) ≤ 3 * (3 * (3 * (s : ℝ) * (Y : ℝ) ^ (j + 1))) := by gcongr
      _ = 27 * (s : ℝ) * (Y : ℝ) ^ (j + 1) := by ring
      _ ≤ 27 * (s : ℝ) ^ 2 * (Y : ℝ) ^ (j + 1) := by
          nlinarith [hs_le_sq, pow_nonneg hYpos.le (j + 1)]
      _ = ((12 / (X : ℝ) ^ (j + 1)) / 4) *
            (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by
          rw [hXY_pow]; field_simp [pow_ne_zero (j + 1) hXpos.ne']; ring
      _ ≤ (Δ / 4) * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by gcongr
  have ht3 : (2 * ((U : ℝ) / (q : ℝ))) * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
      (Δ / 4) * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by
    calc _ = 4 * (s : ℝ) * (X : ℝ) ^ (j + 1) * (1 + Real.log (q : ℝ)) := by
            rw [hU_eq]; field_simp [hq_pos.ne']; ring
      _ ≤ 4.5 * (s : ℝ) ^ 2 * (X : ℝ) ^ (j + 1) * (1 + Real.log (q : ℝ)) := by
            have hnn : 0 ≤ (X : ℝ) ^ (j + 1) * (1 + Real.log (q : ℝ)) := by positivity
            nlinarith [hs_le_sq]
      _ = ((2 * (1 + Real.log (q : ℝ)) / (Y : ℝ) ^ (j + 1)) / 4) *
            (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by
            rw [hXY_pow]; field_simp [pow_ne_zero (j + 1) hYpos.ne']; ring
      _ ≤ (Δ / 4) * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by gcongr
  have ht4 : 3 * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
      (Δ / 4) * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by
    calc _ = 6 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
      _ ≤ 9 * (s : ℝ) ^ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
            have hnn : 0 ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by positivity
            nlinarith [h1_le_sq]
      _ = ((4 * (q : ℝ) * (1 + Real.log (q : ℝ)) / ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) / 4) *
            (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by
            field_simp [pow_ne_zero (j + 1) (mul_pos hXpos hYpos).ne']
      _ ≤ (Δ / 4) * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ (j + 1)) := by gcongr
  refine hbase.trans ?_
  have hexp : (2 * ((U : ℝ) / (q : ℝ)) + 3) *
        (3 * V + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) =
      (2 * ((U : ℝ) / (q : ℝ))) * (3 * V) + 3 * (3 * V) +
        (2 * ((U : ℝ) / (q : ℝ))) * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) +
        3 * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by ring
  rw [hexp]; linarith

/-- **Bilinear shift and Taylor reduction using full-period shifts `q * x * y`** (for any modulus
`q ≥ 1` and Dirichlet character `χ : DirichletCharacter ℂ q`, including `q = 1`): since
`χ (n + q * x * y) = χ n` identically, the character phase vanishes completely. -/
theorem norm_sum_mul_cpow_neg_I_le_bilinear_period {q K X Y N M : ℕ}
    (hq : 1 ≤ q) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hN : 1 ≤ N) (hM2N : M ≤ 2 * N)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    let θ : ℕ → Fin K → ℝ := fun n j ↦
      -((-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
        ((q : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1))
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      2 * ((q * X * Y : ℕ) : ℝ) +
        |t| * (N : ℝ) * (((q * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) +
        (1 / ((X : ℝ) * (Y : ℝ))) *
          ∑ n ∈ Finset.Icc (N + 1) M, ‖bilinearWeylSum K X Y (θ n)‖ := by
  have : NeZero q := ⟨by omega⟩
  have h0 := norm_sum_mul_cpow_neg_I_le_bilinear_of_phase (q := q) (D := q) (K := K)
    (P := fun _ ↦ True) hX hY hN hM2N χ t (fun _ _ ↦ 0)
    (fun _ hfalse _ _ ↦ absurd trivial hfalse)
    (fun n _ x y ↦ by
      have hcast : ((n + q * x * y : ℕ) : ZMod q) = (n : ZMod q) := by
        push_cast; rw [ZMod.natCast_self, zero_mul, zero_mul, add_zero]
      simp only [hcast, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one])
  simpa only [zero_sub, Finset.filter_true] using h0

/-- **Bilinear shift and Taylor reduction using any multiple `D` of the modulus `q`**
(`q ∣ D`): since `χ (n + D * x * y) = χ n` identically, the character phase vanishes completely.
This generalizes `norm_sum_mul_cpow_neg_I_le_bilinear_period` to arbitrary step sizes `D`
divisible by `q` (useful when `q` is small and `|t|` is large). -/
theorem norm_sum_mul_cpow_neg_I_le_bilinear_mul_period {q D K X Y N M : ℕ}
    (hq : 1 ≤ q) (hqD : q ∣ D) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hN : 1 ≤ N) (hM2N : M ≤ 2 * N)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    let θ : ℕ → Fin K → ℝ := fun n j ↦
      -((-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
        ((D : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1))
    ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      2 * ((D * X * Y : ℕ) : ℝ) +
        |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) +
        (1 / ((X : ℝ) * (Y : ℝ))) *
          ∑ n ∈ Finset.Icc (N + 1) M, ‖bilinearWeylSum K X Y (θ n)‖ := by
  have : NeZero q := ⟨by omega⟩
  have h0 := norm_sum_mul_cpow_neg_I_le_bilinear_of_phase (q := q) (D := D) (K := K)
    (P := fun _ ↦ True) hX hY hN hM2N χ t (fun _ _ ↦ 0)
    (fun _ hfalse _ _ ↦ absurd trivial hfalse)
    (fun n _ x y ↦ by
      have hdvd : q ∣ D * x * y := (hqD.mul_right x).mul_right y
      have hzero : ((D * x * y : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simp only [Nat.cast_add, hzero, add_zero, zero_mul, Finset.sum_const_zero,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one])
  simpa only [zero_sub, Finset.filter_true] using h0

end DirichletCharacter
