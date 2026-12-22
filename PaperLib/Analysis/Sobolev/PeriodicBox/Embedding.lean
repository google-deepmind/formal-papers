module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Supercritical Sobolev Embedding, Banach Algebra, and Fourier Projection on Rectangular Boxes

This module develops the supercritical (`s > d / 2`) embedding and algebra theory together with
symmetric Fourier spectral projections for periodic box Sobolev spaces `PeriodicBoxSobolev L s`:

1. **Supercritical weight summability and absolute Fourier summability**: for `s > d / 2`, the
   inverse Sobolev weights `(1 + freqSq L k) ^ (-s)` are summable over `ℤᵈ`, yielding
   `embeddingConst L s` and `∑' k, ‖u.coeff k‖ ≤ embeddingConst L s * ‖u‖`.
2. **Continuous periodic synthesis (`Hˢ ↪ C_per(ℝᵈ) ↪ L∞(Ω)`)**: pointwise Fourier synthesis
   `eval a b u` defines a continuous periodic function agreeing almost everywhere on
   `boxDomain a b` with `toL2 a b hab (inclusion _ u)`, with uniform and `L∞` bounds controlled by
   `embeddingConst`.
3. **Banach algebra multiplication, bounded-potential multipliers, and cubic nonlinearity**:
   discrete convolution `mul hs u v` equips `PeriodicBoxSobolev L s` (`s > d / 2`) with a
   commutative associative product satisfying `‖mul hs u v‖ ≤ algConst L s * ‖u‖ * ‖v‖`
   (`algConst L s = 2 ^ (s + 1) * embeddingConst L s`), tame `L²` product estimates, bounded
   multiplication `mulByBounded` on `H⁰`, and local Lipschitz estimates for `cubic hs u = |u|² u`.
4. **Symmetric Fourier projection `P_N`, quantitative error, and frequency separation**:
   the orthogonal projection `proj L s N` onto `modeBox d N` (`|k j| ≤ ⌊N / 2⌋`) preserves
   conjugation/reality, satisfies
   `‖u - P_N u‖_{Hʳ} ≤ (maxLen L / π) ^ (s - r) * N ^ (-(s - r)) * ‖u‖_{Hˢ}` (`r ≤ s`, `N ≥ 1`),
   converges strongly to the identity, lifts to arbitrary regularity (`projLift`), and satisfies
   low-frequency product orthogonality and `P_{N/2} ((W - P_N W) * P_{N/2} φ) = 0`.

## Main declarations

* Supercritical weights & `ℓ¹` bound: `PeriodicBox.summable_inv_one_add_freqSq_rpow`,
  `PeriodicBox.embeddingConst`, `PeriodicBox.embeddingConst_pos`,
  `PeriodicBox.summable_norm_coeff`, `PeriodicBox.tsum_norm_coeff_le`.
* Continuous synthesis & `L∞` embedding: `PeriodicBox.eval`, `PeriodicBox.hasSum_eval`,
  `PeriodicBox.norm_eval_le`, `PeriodicBox.continuous_eval`, `PeriodicBox.eval_periodic`,
  `PeriodicBox.boxFourierCoeff_eval`, `PeriodicBox.toL2_inclusion_ae_eq_eval`,
  `PeriodicBox.eLpNorm_toL2_inclusion_le`, `PeriodicBox.evalSupNorm`,
  `PeriodicBox.evalSupNorm_le`.
* Banach algebra, bounded multipliers & cubic nonlinearity: `PeriodicBox.algConst`,
  `PeriodicBox.mul`, `PeriodicBox.norm_mul_le`, `PeriodicBox.eval_mul`,
  `PeriodicBox.toL2_inclusion_mul_ae_eq`, `PeriodicBox.norm_toL2_mul_le`,
  `PeriodicBox.norm_inclusion_mul_le`, `PeriodicBox.ofBounded`, `PeriodicBox.mulByBounded`,
  `PeriodicBox.toL2_mulByBounded_ae_eq`, `PeriodicBox.norm_mulByBounded_le`,
  `PeriodicBox.mulByBounded_eval_eq_mul`, `PeriodicBox.cubic`, `PeriodicBox.eval_cubic`,
  `PeriodicBox.norm_cubic_le`, `PeriodicBox.norm_cubic_sub_le`,
  `PeriodicBox.norm_inclusion_cubic_sub_le`,
  `PeriodicBox.norm_inclusion_cubic_sub_le_evalSupNorm`.
* Spectral projection & frequency separation: `PeriodicBox.modeBox`, `PeriodicBox.proj`,
  `PeriodicBox.maxLen`, `PeriodicBox.norm_inclusion_sub_proj_le_self`,
  `PeriodicBox.norm_inclusion_sub_proj_le`, `PeriodicBox.tendsto_proj`, `PeriodicBox.projLift`,
  `PeriodicBox.eval_projLift`, `PeriodicBox.inner_sub_proj_mul_proj_half_eq_zero`,
  `PeriodicBox.proj_half_mul_sub_proj_mul_proj_half_eq_zero`.

## References

* Alessandro Duca, Vahagn Nersesyan, *Bilinear control and growth of Sobolev norms for the
  nonlinear Schr\"odinger equation*, arXiv:2101.12103 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace DiscreteConvolution

namespace PeriodicBox

/-! ### 1. Supercritical Weight Summability and Absolute Fourier Summability -/

section SupercriticalSummability

variable {d : ℕ}

/-- Every supercritical regularity order `s > d / 2` is nonnegative. -/
theorem nonneg_of_div_two_lt {s : ℝ} (hs : (d : ℝ) / 2 < s) : (0 : ℝ) ≤ s := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

private theorem summable_one_add_mul_sq_rpow {a r : ℝ} (ha : 0 < a) (hr : 1 / 2 < r) :
    Summable fun n : ℤ ↦ (1 + a * (n : ℝ) ^ 2) ^ (-r) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (b := 2 * r) (by linarith)).mul_left (a ^ (-r))) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  have h1 : 0 < a * (n : ℝ) ^ 2 := mul_pos ha (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hn))
  rw [Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow_of_nonpos h1 (le_add_of_nonneg_left zero_le_one) (by linarith)).trans_eq
    ?_
  rw [Real.mul_rpow ha.le (sq_nonneg _), ← sq_abs (n : ℝ), ← Real.rpow_natCast |(n : ℝ)| 2,
    ← Real.rpow_mul (abs_nonneg _)]
  congr 2; push_cast; ring

private theorem summable_fin_prod_of_nonneg :
    ∀ {m : ℕ} {f : Fin m → ℤ → ℝ}, (∀ j n, 0 ≤ f j n) → (∀ j, Summable (f j)) →
      Summable fun k : Fin m → ℤ ↦ ∏ j : Fin m, f j (k j)
  | 0, _, _, _ => Summable.of_finite
  | m + 1, f, hnn, hf => by
    have ih := summable_fin_prod_of_nonneg (f := fun j : Fin m ↦ f j.succ)
      (fun j n ↦ hnn j.succ n) (fun j ↦ hf j.succ)
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℤ)).summable_iff]
    exact ((hf 0).mul_of_nonneg ih (fun n ↦ hnn 0 n)
      (fun k ↦ Finset.prod_nonneg fun j _ ↦ hnn j.succ (k j))).congr fun p ↦ by
      simp [Fin.prod_univ_succ]

/-- For `s > d / 2`, the inverse Sobolev weights `(1 + freqSq L k) ^ (-s)` are summable over
`ℤᵈ`. -/
theorem summable_inv_one_add_freqSq_rpow (L : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    Summable fun k : Fin d → ℤ ↦ (1 + freqSq L k) ^ (-s) := by
  cases d with
  | zero => exact Summable.of_finite
  | succ n =>
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
    have hr : 1 / 2 < s / ((n + 1 : ℕ) : ℝ) := by rw [div_lt_div_iff₀ two_pos hm_pos]; linarith
    let f : Fin (n + 1) → ℤ → ℝ := fun j z ↦
      (1 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi / safeLen (L j)) ^ 2 * (z : ℝ) ^ 2) ^
        (-(s / ((n + 1 : ℕ) : ℝ)))
    have hf_sum (j : Fin (n + 1)) : Summable (f j) :=
      summable_one_add_mul_sq_rpow (by have := safeLen_pos (L j); positivity) hr
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) _)
      (fun k ↦ ?_) (summable_fin_prod_of_nonneg (fun _ _ ↦ by positivity) hf_sum)
    have hw : ∑ _j : Fin (n + 1), ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hm_pos.ne']
    have hamgm :
        ∏ j : Fin (n + 1), (1 + ((n + 1 : ℕ) : ℝ) * freq L k j ^ 2) ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤
          1 + freqSq L k := by
      refine (Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin (n + 1) ↦ ((n + 1 : ℕ) : ℝ)⁻¹)
        (fun j ↦ 1 + ((n + 1 : ℕ) : ℝ) * freq L k j ^ 2)
        (fun _ _ ↦ inv_nonneg.2 hm_pos.le) hw (fun j _ ↦ by positivity)).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← freqSq_def, mul_add,
        inv_mul_cancel₀ hm_pos.ne', ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    have hprod_pos :
        0 < ∏ j : Fin (n + 1),
          (1 + ((n + 1 : ℕ) : ℝ) * freq L k j ^ 2) ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
      Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (by positivity) _
    refine (Real.rpow_le_rpow_of_nonpos hprod_pos hamgm (by linarith [nonneg_of_div_two_lt hs]))
      |>.trans_eq ?_
    rw [← Real.finsetProd_rpow Finset.univ _ (fun j _ ↦ by positivity) (-s)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_mul (by positivity), freq_def]; congr 1 <;> ring

/-- The supercritical Sobolev embedding constant
`C_{s,L} = √((boxVol L)⁻¹ * ∑' k, (1 + freqSq L k) ^ (-s))`. -/
def embeddingConst (L : Fin d → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt ((boxVol L)⁻¹ * ∑' k : Fin d → ℤ, (1 + freqSq L k) ^ (-s))

theorem embeddingConst_def (L : Fin d → ℝ) (s : ℝ) :
    embeddingConst L s =
      Real.sqrt ((boxVol L)⁻¹ * ∑' k : Fin d → ℤ, (1 + freqSq L k) ^ (-s)) := by rfl

theorem embeddingConst_nonneg (L : Fin d → ℝ) (s : ℝ) : 0 ≤ embeddingConst L s :=
  Real.sqrt_nonneg _

theorem embeddingConst_pos (L : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    0 < embeddingConst L s := by
  rw [embeddingConst_def, Real.sqrt_pos]
  exact mul_pos (inv_pos.2 (boxVol_pos L)) <|
    (summable_inv_one_add_freqSq_rpow L hs).tsum_pos
      (fun k ↦ Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) _) 0 (by simp)

theorem embeddingConst_sq (L : Fin d → ℝ) (s : ℝ) :
    embeddingConst L s ^ 2 = (boxVol L)⁻¹ * ∑' k : Fin d → ℤ, (1 + freqSq L k) ^ (-s) := by
  rw [embeddingConst_def, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.2 (boxVol_pos L).le)
    (tsum_nonneg fun k ↦ Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) _)

private theorem summable_norm_coeff_and_tsum_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) :
    Summable (fun k ↦ ‖u.coeff k‖) ∧ ∑' k, ‖u.coeff k‖ ≤ embeddingConst L s * ‖u‖ := by
  have hsq (k : Fin d → ℤ) :
      ((normWeight L s k)⁻¹) ^ (2 : ℝ) = (boxVol L)⁻¹ * (1 + freqSq L k) ^ (-s) := by
    rw [Real.rpow_two, inv_pow, normWeight_sq, mul_inv,
      Real.rpow_neg (by linarith [freqSq_nonneg L k])]
  have hg : HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ (2 : ℝ)) (‖u‖ ^ 2) := by
    convert hasSum_norm_sq u using 2 with k; rw [Real.rpow_two, mul_pow, normWeight_sq]
  obtain ⟨h₁, h₂⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun k ↦ inv_nonneg.2 (normWeight_nonneg L s k))
    (fun k ↦ mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))
    (by simpa only [hsq] using (summable_inv_one_add_freqSq_rpow L hs).mul_left (boxVol L)⁻¹)
    hg.summable
  have hkey (k : Fin d → ℤ) : (normWeight L s k)⁻¹ * (normWeight L s k * ‖u.coeff k‖) =
      ‖u.coeff k‖ := by rw [← mul_assoc, inv_mul_cancel₀ (normWeight_pos L s k).ne', one_mul]
  simp only [hkey] at h₁ h₂
  refine ⟨h₁, h₂.trans_eq ?_⟩
  rw [hg.tsum_eq, tsum_congr hsq, tsum_mul_left, ← Real.sqrt_eq_rpow, ← embeddingConst_def,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- For `s > d / 2`, the Fourier coefficients of `u` are absolutely summable. -/
theorem summable_norm_coeff {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) : Summable fun k ↦ ‖u.coeff k‖ :=
  (summable_norm_coeff_and_tsum_le hs u).1

/-- For `s > d / 2`, `∑' k, ‖u.coeff k‖ ≤ embeddingConst L s * ‖u‖`. -/
theorem tsum_norm_coeff_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) : ∑' k, ‖u.coeff k‖ ≤ embeddingConst L s * ‖u‖ :=
  (summable_norm_coeff_and_tsum_le hs u).2

end SupercriticalSummability

/-! ### 2. Pointwise Continuous Synthesis and `L∞` Embedding -/

section ContinuousSynthesis

variable {d : ℕ}

@[simp] theorem norm_boxChar (a b : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖boxChar a b k x‖ = 1 := by rw [boxChar_def, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem continuous_boxChar (a b : Fin d → ℝ) (k : Fin d → ℤ) : Continuous (boxChar a b k) := by
  rw [show boxChar a b k = fun x ↦
    Complex.exp (Complex.I * ((∑ j, freq (fun i ↦ b i - a i) k j * (x j - a j) : ℝ) : ℂ)) from
      funext (boxChar_def a b k)]
  exact Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp <|
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).sub continuous_const)

@[simp] theorem boxChar_zero (a b : Fin d → ℝ) (x : Fin d → ℝ) : boxChar a b 0 x = 1 := by
  simp [boxChar_def]

theorem boxChar_add (a b : Fin d → ℝ) (k m : Fin d → ℤ) (x : Fin d → ℝ) :
    boxChar a b (k + m) x = boxChar a b k x * boxChar a b m x := by
  rw [boxChar_def, boxChar_def, boxChar_def, ← Complex.exp_add]
  congr 1; simp only [freq_add, add_mul, Finset.sum_add_distrib, Complex.ofReal_add, mul_add]

theorem boxChar_sub (a b : Fin d → ℝ) (k m : Fin d → ℤ) (x : Fin d → ℝ) :
    boxChar a b (k - m) x = boxChar a b k x * starRingEnd ℂ (boxChar a b m x) := by
  rw [sub_eq_add_neg, boxChar_add, starRingEnd_boxChar]

/-- Each `boxChar a b k` is periodic with respect to `∏ j, (b j - a j) ℤ` when `a j < b j`. -/
theorem boxChar_periodic {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) (k : Fin d → ℤ)
    (x : Fin d → ℝ) (n : Fin d → ℤ) :
    boxChar a b k (fun j ↦ x j + (n j : ℝ) * (b j - a j)) = boxChar a b k x := by
  rw [boxChar_def, boxChar_def]
  have hsum :
      (∑ j, freq (fun i ↦ b i - a i) k j * (x j + (n j : ℝ) * (b j - a j) - a j)) =
        (∑ j, freq (fun i ↦ b i - a i) k j * (x j - a j)) +
          ((∑ j, k j * n j : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hL : b j - a j ≠ 0 := (sub_pos.2 (hab j)).ne'
    rw [freq_of_pos (sub_pos.2 (hab j))]; push_cast; field_simp [hL]; ring
  rw [hsum, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h1 : Complex.exp (Complex.I * ((((∑ j, k j * n j : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
      1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (∑ j, k j * n j) using 2; push_cast; ring
  rw [h1, mul_one]

/-- Pointwise Fourier synthesis `eval a b u x = ∑' k, u.coeff k * boxChar a b k x`. -/
def eval (a b : Fin d → ℝ) {s : ℝ} (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (x : Fin d → ℝ) : ℂ :=
  ∑' k : Fin d → ℤ, u.coeff k * boxChar a b k x

theorem eval_def (a b : Fin d → ℝ) {s : ℝ} (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (x : Fin d → ℝ) : eval a b u x = ∑' k : Fin d → ℤ, u.coeff k * boxChar a b k x := by rfl

private theorem summable_coeff_mul_boxChar (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    Summable fun k ↦ u.coeff k * boxChar a b k x :=
  (summable_norm_coeff hs u).of_norm_bounded fun k ↦ by rw [norm_mul, norm_boxChar, mul_one]

/-- For `s > d / 2`, the Fourier series of `u` converges unconditionally at every `x : ℝᵈ`. -/
theorem hasSum_eval (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    HasSum (fun k ↦ u.coeff k * boxChar a b k x) (eval a b u x) :=
  (summable_coeff_mul_boxChar a b hs u x).hasSum

/-- Pointwise uniform bound `‖eval a b u x‖ ≤ embeddingConst (b - a) s * ‖u‖` for `s > d / 2`. -/
theorem norm_eval_le (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    ‖eval a b u x‖ ≤ embeddingConst (fun j ↦ b j - a j) s * ‖u‖ := by
  have hsn : Summable fun k ↦ ‖u.coeff k * boxChar a b k x‖ := by
    simpa only [norm_mul, norm_boxChar, mul_one] using summable_norm_coeff hs u
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  simpa only [norm_mul, norm_boxChar, mul_one] using tsum_norm_coeff_le hs u

/-- For `s > d / 2`, the Fourier synthesis `eval a b u` is continuous on `ℝᵈ`. -/
theorem continuous_eval (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) : Continuous (eval a b u) :=
  continuous_tsum (fun k ↦ continuous_const.mul (continuous_boxChar a b k))
    (summable_norm_coeff hs u) fun k x ↦ by rw [norm_mul, norm_boxChar, mul_one]

theorem eval_periodic {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) (n : Fin d → ℤ) :
    eval a b u (fun j ↦ x j + (n j : ℝ) * (b j - a j)) = eval a b u x :=
  tsum_congr fun k ↦ by rw [boxChar_periodic hab]

@[simp] theorem eval_zero (a b : Fin d → ℝ) {s : ℝ} (x : Fin d → ℝ) :
    eval a b (0 : PeriodicBoxSobolev (fun j ↦ b j - a j) s) x = 0 := by simp [eval_def]

theorem eval_add (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    eval a b (u + v) x = eval a b u x + eval a b v x := by
  rw [eval_def, eval_def, eval_def,
    ← (summable_coeff_mul_boxChar a b hs u x).tsum_add (summable_coeff_mul_boxChar a b hs v x)]
  exact tsum_congr fun k ↦ by simp [add_mul]

theorem eval_sub (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    eval a b (u - v) x = eval a b u x - eval a b v x := by
  rw [eval_def, eval_def, eval_def,
    ← (summable_coeff_mul_boxChar a b hs u x).tsum_sub (summable_coeff_mul_boxChar a b hs v x)]
  exact tsum_congr fun k ↦ by simp [sub_mul]

theorem eval_neg (a b : Fin d → ℝ) {s : ℝ} (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (x : Fin d → ℝ) : eval a b (-u) x = -eval a b u x := by
  rw [eval_def, eval_def, ← tsum_neg]; exact tsum_congr fun k ↦ by simp

theorem eval_smul (a b : Fin d → ℝ) {s : ℝ} (c : ℂ)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    eval a b (c • u) x = c * eval a b u x := by
  rw [eval_def, eval_def, ← tsum_mul_left]; exact tsum_congr fun k ↦ by simp [mul_assoc]

theorem eval_conj (a b : Fin d → ℝ) {s : ℝ} (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (x : Fin d → ℝ) : eval a b (conj u) x = starRingEnd ℂ (eval a b u x) := by
  rw [eval_def, eval_def, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum,
    ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  exact tsum_congr fun k ↦ by simp [starRingEnd_boxChar]

@[simp] theorem eval_single (a b : Fin d → ℝ) {s : ℝ} (k : Fin d → ℤ) (c : ℂ) (x : Fin d → ℝ) :
    eval a b (single (fun j ↦ b j - a j) s k c) x = c * boxChar a b k x := by
  rw [eval_def, tsum_eq_single k fun m hm ↦ by simp [hm]]; simp

@[simp] theorem eval_inclusion (a b : Fin d → ℝ) {t s : ℝ} (h : t ≤ s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    eval a b (inclusion h u) x = eval a b u x := by simp [eval_def]

/-- The restricted Lebesgue measure on an open bounded box `boxDomain a b` is finite. -/
theorem isFiniteMeasure_boxDomain {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    IsFiniteMeasure (volume.restrict (boxDomain a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_boxDomain hab]; exact ENNReal.ofReal_lt_top⟩

private theorem boxFourierCoeff_congr_ae {a b : Fin d → ℝ} {f g : (Fin d → ℝ) → ℂ}
    (h : f =ᵐ[volume.restrict (boxDomain a b)] g) (k : Fin d → ℤ) :
    boxFourierCoeff a b f k = boxFourierCoeff a b g k := by
  rw [boxFourierCoeff_def, boxFourierCoeff_def]
  congr 1; exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Orthogonality of Fourier characters on `boxDomain a b`. -/
theorem boxFourierCoeff_boxChar (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (m k : Fin d → ℤ) :
    boxFourierCoeff a b (boxChar a b m) k = if k = m then 1 else 0 := by
  have h1 := toL2_single a b hab m 1
  have h2 := boxFourierCoeff_toL2 a b hab (single (fun j ↦ b j - a j) 0 m 1) k
  rw [single_coeff] at h2; rw [← h2]
  exact boxFourierCoeff_congr_ae (h1.symm.mono fun x hx ↦ by simpa using hx) k

/-- For `s > d / 2`, the box Fourier coefficients of `eval a b u` recover `u.coeff`. -/
@[simp] theorem boxFourierCoeff_eval (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (k : Fin d → ℤ) :
    boxFourierCoeff a b (eval a b u) k = u.coeff k := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  let μ := volume.restrict (boxDomain a b)
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun m x ↦
    u.coeff m * boxChar a b m x * starRingEnd ℂ (boxChar a b k x)
  have hF_int (m : Fin d → ℤ) : Integrable (F m) μ :=
    Integrable.of_bound
      ((continuous_const.mul (continuous_boxChar a b m)).mul
        (Complex.continuous_conj.comp (continuous_boxChar a b k))).aestronglyMeasurable
      ‖u.coeff m‖ (Eventually.of_forall fun x ↦ by simp [F])
  have hF_sum : Summable fun m ↦ ∫ x, ‖F m x‖ ∂μ := by
    have hnorm (m : Fin d → ℤ) : ∫ x, ‖F m x‖ ∂μ = ‖u.coeff m‖ * μ.real Set.univ := by
      simp_rw [show ∀ x, ‖F m x‖ = ‖u.coeff m‖ from fun x ↦ by simp [F], integral_const,
        smul_eq_mul, mul_comm]
    simpa only [hnorm] using (summable_norm_coeff hs u).mul_right (μ.real Set.univ)
  have heq : (fun x ↦ eval a b u x * starRingEnd ℂ (boxChar a b k x)) = fun x ↦ ∑' m, F m x :=
    funext fun x ↦ by rw [eval_def, ← tsum_mul_right]
  rw [boxFourierCoeff_def, heq, ← integral_tsum_of_summable_integral_norm hF_int hF_sum,
    ← tsum_mul_left]
  have hterm (m : Fin d → ℤ) :
      ((boxVol (fun i ↦ b i - a i) : ℝ) : ℂ)⁻¹ * ∫ x, F m x ∂μ =
        u.coeff m * if k = m then 1 else 0 := by
    have hmul : (∫ x, F m x ∂μ) =
        u.coeff m * ∫ x, boxChar a b m x * starRingEnd ℂ (boxChar a b k x) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [F, mul_assoc])
    rw [hmul, mul_left_comm, ← boxFourierCoeff_def, boxFourierCoeff_boxChar a b hab m k]
  rw [tsum_congr hterm, tsum_eq_single k fun m hm ↦ by simp [Ne.symm hm]]; simp

/-- Compatibility of continuous synthesis with `toL2`: for `s > d / 2`,
`toL2 a b hab (inclusion _ u)` agrees almost everywhere on `boxDomain a b` with `eval a b u`. -/
theorem toL2_inclusion_ae_eq_eval (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    (toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u) : (Fin d → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)] eval a b u := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  have hmem : MemLp (eval a b u) 2 (volume.restrict (boxDomain a b)) :=
    MemLp.of_bound (continuous_eval a b hs u).aestronglyMeasurable
      (embeddingConst (fun j ↦ b j - a j) s * ‖u‖) (Eventually.of_forall (norm_eval_le a b hs u))
  have hL2 : toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u) = hmem.toLp (eval a b u) := by
    apply (toL2 a b hab).symm.injective; ext k
    rw [LinearIsometryEquiv.symm_apply_apply, inclusion_coeff, toL2_symm_coeff,
      boxFourierCoeff_congr_ae hmem.coeFn_toLp, boxFourierCoeff_eval a b hab hs u k]
  rw [hL2]; exact hmem.coeFn_toLp

/-- `L∞(Ω)` embedding bound for `s > d / 2`. -/
theorem eLpNorm_toL2_inclusion_le (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    eLpNorm (toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u)) ⊤
        (volume.restrict (boxDomain a b)) ≤
      ENNReal.ofReal (embeddingConst (fun j ↦ b j - a j) s * ‖u‖) := by
  rw [eLpNorm_congr_ae (toL2_inclusion_ae_eq_eval a b hab hs u),
    eLpNorm_exponent_top (continuous_eval a b hs u).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (norm_eval_le a b hs u))

theorem eval_injective (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    Function.Injective (eval a b (s := s)) := fun u v huv ↦
  PeriodicBoxSobolev.ext <| funext fun k ↦ by
    rw [← boxFourierCoeff_eval a b hab hs u k, huv, boxFourierCoeff_eval a b hab hs v k]

/-- The uniform supremum norm `⨆ x, ‖eval a b u x‖` of the continuous synthesis `eval a b u`. -/
def evalSupNorm (a b : Fin d → ℝ) {s : ℝ} (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) : ℝ :=
  ⨆ x : Fin d → ℝ, ‖eval a b u x‖

theorem evalSupNorm_def (a b : Fin d → ℝ) {s : ℝ}
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    evalSupNorm a b u = ⨆ x : Fin d → ℝ, ‖eval a b u x‖ := by rfl

theorem bddAbove_range_norm_eval (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    BddAbove (Set.range fun x ↦ ‖eval a b u x‖) :=
  ⟨embeddingConst (fun j ↦ b j - a j) s * ‖u‖, by rintro _ ⟨x, rfl⟩; exact norm_eval_le a b hs u x⟩

theorem evalSupNorm_nonneg (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) : 0 ≤ evalSupNorm a b u :=
  (norm_nonneg (eval a b u 0)).trans (le_ciSup (bddAbove_range_norm_eval a b hs u) 0)

theorem norm_eval_le_evalSupNorm (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    ‖eval a b u x‖ ≤ evalSupNorm a b u := le_ciSup (bddAbove_range_norm_eval a b hs u) x

theorem evalSupNorm_le (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    evalSupNorm a b u ≤ embeddingConst (fun j ↦ b j - a j) s * ‖u‖ :=
  ciSup_le (norm_eval_le a b hs u)

end ContinuousSynthesis

/-! ### 3. Banach Algebra Multiplication, Bounded Multipliers, and Cubic Nonlinearity -/

section BanachAlgebra

variable {d : ℕ}

/-- The Banach algebra constant `C_alg(L, s) = 2 ^ (s + 1) * embeddingConst L s`. -/
def algConst (L : Fin d → ℝ) (s : ℝ) : ℝ := (2 : ℝ) ^ (s + 1) * embeddingConst L s

theorem algConst_def (L : Fin d → ℝ) (s : ℝ) :
    algConst L s = (2 : ℝ) ^ (s + 1) * embeddingConst L s := by rfl

theorem algConst_nonneg (L : Fin d → ℝ) (s : ℝ) : 0 ≤ algConst L s :=
  mul_nonneg (by positivity) (embeddingConst_nonneg L s)

theorem algConst_pos (L : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) : 0 < algConst L s :=
  mul_pos (by positivity) (embeddingConst_pos L hs)

private theorem sobolevWeight_add_le_sum (L : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (k m : Fin d → ℤ) :
    sobolevWeight L s (k + m) ≤ (2 : ℝ) ^ s * (sobolevWeight L s k + sobolevWeight L s m) := by
  have hk : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
  have hm : 0 < 1 + freqSq L m := by linarith [freqSq_nonneg L m]
  have hfreq : freqSq L (k + m) ≤ 2 * freqSq L k + 2 * freqSq L m := by
    rw [freqSq_def, freqSq_def, freqSq_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [freq_add]; nlinarith [sq_nonneg (freq L k j - freq L m j)]
  have hmax : 1 + freqSq L (k + m) ≤ 4 * max (1 + freqSq L k) (1 + freqSq L m) := by
    linarith [le_max_left (1 + freqSq L k) (1 + freqSq L m),
      le_max_right (1 + freqSq L k) (1 + freqSq L m)]
  have h4 : (4 : ℝ) ^ (s / 2) = (2 : ℝ) ^ s := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hmax_le :
      (max (1 + freqSq L k) (1 + freqSq L m)) ^ (s / 2) ≤
        sobolevWeight L s k + sobolevWeight L s m := by
    rcases le_total (1 + freqSq L k) (1 + freqSq L m) with hkm | hmk
    · rw [max_eq_right hkm, ← sobolevWeight_def]
      exact le_add_of_nonneg_left (sobolevWeight_nonneg L s k)
    · rw [max_eq_left hmk, ← sobolevWeight_def]
      exact le_add_of_nonneg_right (sobolevWeight_nonneg L s m)
  calc
    sobolevWeight L s (k + m) ≤ (4 * max (1 + freqSq L k) (1 + freqSq L m)) ^ (s / 2) := by
      rw [sobolevWeight_def]
      exact Real.rpow_le_rpow (by linarith [freqSq_nonneg L (k + m)]) hmax (by linarith)
    _ = (2 : ℝ) ^ s * (max (1 + freqSq L k) (1 + freqSq L m)) ^ (s / 2) := by
      rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hk.le), h4]
    _ ≤ (2 : ℝ) ^ s * (sobolevWeight L s k + sobolevWeight L s m) := by gcongr

private theorem tsum_enorm_coeff_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) :
    (∑' k, ‖u.coeff k‖ₑ) ≤ ENNReal.ofReal (embeddingConst L s * ‖u‖) := by
  have h1 : (∑' k, ‖u.coeff k‖ₑ) = ENNReal.ofReal (∑' k, ‖u.coeff k‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (summable_norm_coeff hs u)]
    exact tsum_congr fun k ↦ (ofReal_norm _).symm
  rw [h1]; exact ENNReal.ofReal_le_ofReal (tsum_norm_coeff_le hs u)

private theorem tsum_sq_enormWeight_mul_enorm_eq {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBoxSobolev L s) :
    (∑' k, (ENNReal.ofReal (normWeight L s k) * ‖u.coeff k‖ₑ) ^ 2) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hsum : HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
    convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)),
    ENNReal.ofReal_mul (normWeight_nonneg L s k), ofReal_norm]

private theorem summable_coeff_mul_sub {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    Summable fun m ↦ u.coeff m * v.coeff (k - m) := by
  have hbound (m : Fin d → ℤ) : ‖v.coeff (k - m)‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖v‖ := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L))]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (norm_coeff_le v (k - m))
    rw [normWeight_def]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_sobolevWeight L (nonneg_of_div_two_lt hs) _)
  exact ((summable_norm_coeff hs u).mul_right ((Real.sqrt (boxVol L))⁻¹ * ‖v‖)).of_norm_bounded
    fun m ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound m) (norm_nonneg _)

private theorem tsum_sq_conv_enorm_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) :
    ∑' k, (ENNReal.ofReal (normWeight L s k) *
        ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤
      ENNReal.ofReal ((algConst L s * ‖u‖ * ‖v‖) ^ 2) := by
  let ω : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (normWeight L s k)
  let α : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ‖u.coeff k‖ₑ
  let β : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ‖v.coeff k‖ₑ
  have hω (k m : Fin d → ℤ) : ω (k + m) ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * (ω k + ω m) := by
    simp only [ω, ← ENNReal.ofReal_add (normWeight_nonneg L s k) (normWeight_nonneg L s m),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [normWeight_def]
    have h := mul_le_mul_of_nonneg_left
      (sobolevWeight_add_le_sum L (nonneg_of_div_two_lt hs) k m) (Real.sqrt_nonneg (boxVol L))
    linarith
  have hpt (k : Fin d → ℤ) : ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ ≤ (α ⋆ᵣ₊ β) k := by
    rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.subLeft k).tsum_eq]
    refine eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun m ↦ ?_)
    simp only [α, β, Equiv.subLeft_apply, sub_sub_cancel, eNorm_mul, le_rfl]
  calc
    ∑' k, (ω k * ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤
        ∑' k, (ω k * (α ⋆ᵣ₊ β) k) ^ 2 := _root_.tsum_le_tsum fun k ↦ by gcongr; exact hpt k
    _ ≤ 2 * ENNReal.ofReal ((2 : ℝ) ^ s) ^ 2 *
          ((∑' k, β k) ^ 2 * (∑' k, (ω k * α k) ^ 2) +
            (∑' k, α k) ^ 2 * ∑' k, (ω k * β k) ^ 2) :=
      DiscreteConvolution.tsum_sq_mul_addRingConvolution_le hω α β
    _ ≤ 2 * ENNReal.ofReal ((2 : ℝ) ^ s) ^ 2 *
          (ENNReal.ofReal (embeddingConst L s * ‖v‖) ^ 2 * ENNReal.ofReal (‖u‖ ^ 2) +
            ENNReal.ofReal (embeddingConst L s * ‖u‖) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2)) := by
      rw [tsum_sq_enormWeight_mul_enorm_eq u, tsum_sq_enormWeight_mul_enorm_eq v]
      gcongr; exacts [tsum_enorm_coeff_le hs v, tsum_enorm_coeff_le hs u]
    _ = ENNReal.ofReal ((algConst L s * ‖u‖ * ‖v‖) ^ 2) := by
      have hC : 0 ≤ embeddingConst L s := embeddingConst_nonneg L s
      rw [← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (mul_nonneg hC (norm_nonneg v)),
        ← ENNReal.ofReal_pow (mul_nonneg hC (norm_nonneg u)),
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [algConst_def, Real.rpow_add two_pos, Real.rpow_one]; ring

/-- Pointwise (Fourier-convolution) multiplication on `PeriodicBoxSobolev L s` for `s > d / 2`. -/
def mul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u v : PeriodicBoxSobolev L s) :
    PeriodicBoxSobolev L s where
  coeff k := ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m)
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    have hle : ∑' k, ENNReal.ofReal
        ((normWeight L s k * ‖∑' m, u.coeff m * v.coeff (k - m)‖) ^ 2) ≤
        ENNReal.ofReal ((algConst L s * ‖u‖ * ‖v‖) ^ 2) := by
      refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) (tsum_sq_conv_enorm_le hs u v)
      rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)),
        ENNReal.ofReal_mul (normWeight_nonneg L s k), ofReal_norm]
    have hsum := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).congr
      fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    convert hsum using 1
    ext k; simp [ENNReal.toReal_ofNat, Real.norm_of_nonneg (normWeight_nonneg L s k)]

theorem mul_def {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u v : PeriodicBoxSobolev L s) :
    (mul hs u v).coeff = fun k ↦ ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl

@[simp] theorem mul_coeff {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (mul hs u v).coeff k = ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl

/-- **Banach algebra product bound**: `‖mul hs u v‖ ≤ algConst L s * ‖u‖ * ‖v‖`. -/
theorem norm_mul_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) : ‖mul hs u v‖ ≤ algConst L s * ‖u‖ * ‖v‖ := by
  have hsq : ENNReal.ofReal (‖mul hs u v‖ ^ 2) ≤ ENNReal.ofReal ((algConst L s * ‖u‖ * ‖v‖) ^ 2) :=
    (tsum_sq_enormWeight_mul_enorm_eq (mul hs u v)).symm.trans_le (tsum_sq_conv_enorm_le hs u v)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (algConst_nonneg L s) (norm_nonneg u)) (norm_nonneg v))
    two_ne_zero).1 ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq)

theorem mul_comm {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) : mul hs u v = mul hs v u := by
  ext k; simp only [mul_coeff]
  rw [← (Equiv.subLeft k).tsum_eq]; exact tsum_congr fun m ↦ by simp [_root_.mul_comm]

theorem mul_assoc {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v w : PeriodicBoxSobolev L s) : mul hs (mul hs u v) w = mul hs u (mul hs v w) := by
  have hconv (a b : PeriodicBoxSobolev L s) : (mul hs a b).coeff = a.coeff ⋆ᵣ₊ b.coeff := by
    ext k
    rw [mul_coeff, DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.subLeft k).tsum_eq]
    exact tsum_congr fun m ↦ by simp
  have hexists (a b : PeriodicBoxSobolev L s) :
      DiscreteConvolution.AddConvolutionExists (.mul ℕ ℂ) a.coeff b.coeff := fun k ↦ by
    rw [DiscreteConvolution.AddConvolutionExistsAt,
      ← (DiscreteConvolution.addFiberEquivSub k).summable_iff]
    simpa only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel, LinearMap.mul_apply',
      DiscreteConvolution.coe_addFiberEquivSub_apply] using
        (Equiv.subLeft k).summable_iff.2 (summable_coeff_mul_sub hs a b k)
  have htriple (k : Fin d → ℤ) :
      Summable fun σ : Σ p : DiscreteConvolution.addFiber k,
        DiscreteConvolution.addFiber p.val.1 ↦
          u.coeff σ.2.val.1 * v.coeff σ.2.val.2 * w.coeff σ.1.val.2 := by
    let emb : (Σ p : DiscreteConvolution.addFiber k, DiscreteConvolution.addFiber p.val.1) →
        ((Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → ℤ) := fun σ ↦ ((σ.2.val.1, σ.2.val.2), σ.1.val.2)
    have hinj : Function.Injective emb := by
      rintro ⟨⟨⟨m₁, c₁⟩, h₁⟩, ⟨⟨a₁, b₁⟩, hab₁⟩⟩ ⟨⟨⟨m₂, c₂⟩, h₂⟩, ⟨⟨a₂, b₂⟩, hab₂⟩⟩ heq
      simp only [emb, Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      rw [DiscreteConvolution.mem_addFiber] at hab₁ hab₂
      have hm : m₁ = m₂ := hab₁.symm.trans hab₂
      subst hm; rfl
    have hsum3 := ((summable_norm_coeff hs u).mul_of_nonneg (summable_norm_coeff hs v)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_of_nonneg
      (summable_norm_coeff hs w) (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _)
    exact (hsum3.comp_injective hinj).of_norm_bounded fun σ ↦ by simp [emb]
  ext k
  simpa only [hconv] using
    congrFun (DiscreteConvolution.addRingConvolution_assoc (hexists u v) (hexists v w) htriple) k

theorem add_mul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v w : PeriodicBoxSobolev L s) : mul hs (u + v) w = mul hs u w + mul hs v w := by
  ext k; simp only [mul_coeff, add_coeff, _root_.add_mul]
  exact (summable_coeff_mul_sub hs u w k).tsum_add (summable_coeff_mul_sub hs v w k)

theorem mul_add {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v w : PeriodicBoxSobolev L s) : mul hs u (v + w) = mul hs u v + mul hs u w := by
  ext k; simp only [mul_coeff, add_coeff, _root_.mul_add]
  exact (summable_coeff_mul_sub hs u v k).tsum_add (summable_coeff_mul_sub hs u w k)

theorem sub_mul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v w : PeriodicBoxSobolev L s) : mul hs (u - v) w = mul hs u w - mul hs v w := by
  ext k; simp only [mul_coeff, sub_coeff, _root_.sub_mul]
  exact (summable_coeff_mul_sub hs u w k).tsum_sub (summable_coeff_mul_sub hs v w k)

theorem mul_sub {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v w : PeriodicBoxSobolev L s) : mul hs u (v - w) = mul hs u v - mul hs u w := by
  ext k; simp only [mul_coeff, sub_coeff, _root_.mul_sub]
  exact (summable_coeff_mul_sub hs u v k).tsum_sub (summable_coeff_mul_sub hs u w k)

theorem smul_mul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (c : ℂ)
    (u v : PeriodicBoxSobolev L s) : mul hs (c • u) v = c • mul hs u v := by
  ext k; simp only [mul_coeff, smul_coeff, _root_.mul_assoc, tsum_mul_left]

theorem mul_smul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (c : ℂ)
    (u v : PeriodicBoxSobolev L s) : mul hs u (c • v) = c • mul hs u v := by
  ext k; simp only [mul_coeff, smul_coeff, mul_left_comm, tsum_mul_left]

@[simp] theorem zero_mul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) : mul hs 0 u = 0 := by ext k; simp

@[simp] theorem mul_zero {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) : mul hs u 0 = 0 := by ext k; simp

theorem conj_mul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) : conj (mul hs u v) = mul hs (conj u) (conj v) := by
  ext k; simp only [conj_coeff, mul_coeff]
  rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul]; congr 2; abel_nf

/-- Pointwise evaluation is multiplicative: `eval a b (mul hs u v) x = eval a b u x * eval a b v x`
for `s > d / 2`. -/
theorem eval_mul (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    eval a b (mul hs u v) x = eval a b u x * eval a b v x := by
  have hu : Summable fun m ↦ ‖u.coeff m * boxChar a b m x‖ := by
    simpa only [norm_mul, norm_boxChar, mul_one] using summable_norm_coeff hs u
  have hv : Summable fun m ↦ ‖v.coeff m * boxChar a b m x‖ := by
    simpa only [norm_mul, norm_boxChar, mul_one] using summable_norm_coeff hs v
  have h := DiscreteConvolution.hasSum_tsum_mul_sub hu hv
  rw [← eval_def, ← eval_def] at h
  have hterm (k : Fin d → ℤ) :
      (mul hs u v).coeff k * boxChar a b k x =
        ∑' m, (u.coeff m * boxChar a b m x) * (v.coeff (k - m) * boxChar a b (k - m) x) := by
    rw [mul_coeff, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    rw [show boxChar a b k x = boxChar a b m x * boxChar a b (k - m) x by
      rw [← boxChar_add, add_sub_cancel]]
    ring
  rw [eval_def]; exact (h.congr_fun hterm).tsum_eq

/-- Compatibility of `mul` with pointwise multiplication in `L²(Ω)`. -/
theorem toL2_inclusion_mul_ae_eq (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    (toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) (mul hs u v)) : (Fin d → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)]
      fun x ↦ (toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u) x) *
        (toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) v) x) := by
  filter_upwards [toL2_inclusion_ae_eq_eval a b hab hs (mul hs u v),
    toL2_inclusion_ae_eq_eval a b hab hs u, toL2_inclusion_ae_eq_eval a b hab hs v] with x h1 h2 h3
  rw [h1, h2, h3, eval_mul a b hs u v x]

private theorem norm_L2_le_of_ae_mul_bound {a b : Fin d → ℝ} {hab : ∀ j, a j < b j}
    {u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ᵐ x ∂volume.restrict (boxDomain a b),
      ‖(toL2 a b hab u) x‖ ≤ M * ‖(toL2 a b hab v) x‖) : ‖u‖ ≤ M * ‖v‖ := by
  let μ := volume.restrict (boxDomain a b)
  have he : eLpNorm (toL2 a b hab u) 2 μ ≤ ENNReal.ofReal M * eLpNorm (toL2 a b hab v) 2 μ := by
    have h1 := eLpNorm_mono_ae (p := 2) (g := M • (toL2 a b hab v : (Fin d → ℝ) → ℂ))
      (Lp.aestronglyMeasurable _) <| hle.mono fun x hx ↦ by
        rwa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]
    rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM] at h1
  rw [← norm_toL2 a b hab u, ← norm_toL2 a b hab v, Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) he).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

/-- Tame `L²` product estimate with `evalSupNorm`:
`‖inclusion _ (mul hs u v)‖ ≤ evalSupNorm a b u * ‖inclusion _ v‖`. -/
theorem norm_toL2_mul_le (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    ‖inclusion (nonneg_of_div_two_lt hs) (mul hs u v)‖ ≤
      evalSupNorm a b u * ‖inclusion (nonneg_of_div_two_lt hs) v‖ := by
  refine norm_L2_le_of_ae_mul_bound (hab := hab) (evalSupNorm_nonneg a b hs u) ?_
  filter_upwards [toL2_inclusion_mul_ae_eq a b hab hs u v,
    toL2_inclusion_ae_eq_eval a b hab hs u] with x h1 h2
  rw [h1, h2, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_eval_le_evalSupNorm a b hs u x) (norm_nonneg _)

/-- Tame `L²` product estimate for arbitrary side lengths `L`:
`‖inclusion _ (mul hs u v)‖ ≤ embeddingConst L s * ‖u‖ * ‖inclusion _ v‖`. -/
theorem norm_inclusion_mul_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) :
    ‖inclusion (nonneg_of_div_two_lt hs) (mul hs u v)‖ ≤
      embeddingConst L s * ‖u‖ * ‖inclusion (nonneg_of_div_two_lt hs) v‖ := by
  have h0s : 0 ≤ s := nonneg_of_div_two_lt hs
  let α : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ‖u.coeff k‖ₑ
  let β : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ‖v.coeff k‖ₑ
  have hpt (k : Fin d → ℤ) : ‖(mul hs u v).coeff k‖ₑ ≤ (α ⋆ᵣ₊ β) k := by
    rw [mul_coeff, DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.subLeft k).tsum_eq]
    refine eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun m ↦ ?_)
    simp only [α, β, Equiv.subLeft_apply, sub_sub_cancel, eNorm_mul, le_rfl]
  have hnorm0 (w : PeriodicBoxSobolev L 0) :
      ENNReal.ofReal (‖w‖ ^ 2) = ENNReal.ofReal (boxVol L) * ∑' k, ‖w.coeff k‖ₑ ^ 2 := by
    rw [← tsum_sq_enormWeight_mul_enorm_eq w, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [mul_pow, ← ENNReal.ofReal_pow (normWeight_nonneg L 0 k), normWeight_sq,
      Real.rpow_zero, mul_one]
  have hsq :
      ENNReal.ofReal (‖inclusion h0s (mul hs u v)‖ ^ 2) ≤
        ENNReal.ofReal ((embeddingConst L s * ‖u‖ * ‖inclusion h0s v‖) ^ 2) := by
    calc
      ENNReal.ofReal (‖inclusion h0s (mul hs u v)‖ ^ 2) =
          ENNReal.ofReal (boxVol L) * ∑' k, ‖(mul hs u v).coeff k‖ₑ ^ 2 := by
        simpa only [inclusion_coeff] using hnorm0 (inclusion h0s (mul hs u v))
      _ ≤ ENNReal.ofReal (boxVol L) * ∑' k, (α ⋆ᵣ₊ β) k ^ 2 := by gcongr with k; exact hpt k
      _ ≤ ENNReal.ofReal (boxVol L) * ((∑' k, α k) ^ 2 * ∑' k, β k ^ 2) := by
        gcongr; exact DiscreteConvolution.tsum_addRingConvolution_sq_le' α β
      _ = (∑' k, α k) ^ 2 * (ENNReal.ofReal (boxVol L) * ∑' k, β k ^ 2) := by ring
      _ ≤ ENNReal.ofReal (embeddingConst L s * ‖u‖) ^ 2 *
            ENNReal.ofReal (‖inclusion h0s v‖ ^ 2) := by
        rw [hnorm0 (inclusion h0s v)]; simp only [inclusion_coeff, β]
        gcongr; exact tsum_enorm_coeff_le hs u
      _ = ENNReal.ofReal ((embeddingConst L s * ‖u‖ * ‖inclusion h0s v‖) ^ 2) := by
        rw [← ENNReal.ofReal_pow (mul_nonneg (embeddingConst_nonneg L s) (norm_nonneg u)),
          ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (embeddingConst_nonneg L s) (norm_nonneg u)) (norm_nonneg _))
    two_ne_zero).1 ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq)

section BoundedMultiplier

variable (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (W : (Fin d → ℝ) → ℂ)
  (hWm : AEStronglyMeasurable W (volume.restrict (boxDomain a b)))
  (hWb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖W x‖ ≤ M)

/-- View an essentially bounded measurable function `W` on `boxDomain a b` as an element of
`PeriodicBoxSobolev (b - a) 0`. -/
def ofBounded : PeriodicBoxSobolev (fun j ↦ b j - a j) 0 :=
  let _ : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  (toL2 a b hab).symm
    ((MemLp.of_bound hWm (Classical.choose hWb) (Classical.choose_spec hWb)).toLp W)

theorem ofBounded_def :
    ofBounded a b hab W hWm hWb =
      let _ : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
      (toL2 a b hab).symm
        ((MemLp.of_bound hWm (Classical.choose hWb) (Classical.choose_spec hWb)).toLp W) := by rfl

theorem toL2_ofBounded_ae_eq :
    (toL2 a b hab (ofBounded a b hab W hWm hWb) : (Fin d → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)] W := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  rw [ofBounded_def, LinearIsometryEquiv.apply_symm_apply]
  exact (MemLp.of_bound hWm (Classical.choose hWb) (Classical.choose_spec hWb)).coeFn_toLp

@[simp] theorem ofBounded_coeff (k : Fin d → ℤ) :
    (ofBounded a b hab W hWm hWb).coeff k = boxFourierCoeff a b W k := by
  rw [← boxFourierCoeff_toL2 a b hab]
  exact boxFourierCoeff_congr_ae (toL2_ofBounded_ae_eq a b hab W hWm hWb) k

/-- Square-integrability of `x ↦ W x * toL2 a b hab u x` for an essentially bounded multiplier. -/
theorem mulByBounded_memLp (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (W : (Fin d → ℝ) → ℂ)
    (hWm : AEStronglyMeasurable W (volume.restrict (boxDomain a b)))
    (hWb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖W x‖ ≤ M)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    MemLp (fun x ↦ W x * toL2 a b hab u x) 2 (volume.restrict (boxDomain a b)) :=
  (Lp.memLp (toL2 a b hab u)).of_le_mul (hWm.mul (Lp.aestronglyMeasurable _)) <|
    (Classical.choose_spec hWb).mono fun x hx ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Pointwise multiplication on `PeriodicBoxSobolev (b - a) 0` by an essentially bounded
measurable potential `W` on `boxDomain a b`. -/
def mulByBounded :
    PeriodicBoxSobolev (fun j ↦ b j - a j) 0 →L[ℂ] PeriodicBoxSobolev (fun j ↦ b j - a j) 0 :=
  let M₀ := max (Classical.choose hWb) 0
  let f : PeriodicBoxSobolev (fun j ↦ b j - a j) 0 → PeriodicBoxSobolev (fun j ↦ b j - a j) 0 :=
    fun u ↦ (toL2 a b hab).symm ((mulByBounded_memLp a b hab W hWm hWb u).toLp _)
  have hf_ae (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
      (toL2 a b hab (f u) : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)]
        fun x ↦ W x * toL2 a b hab u x := by
    change (toL2 a b hab ((toL2 a b hab).symm _) : (Fin d → ℝ) → ℂ) =ᵐ[_] _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (mulByBounded_memLp a b hab W hWm hWb u).coeFn_toLp
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ by
        apply (toL2 a b hab).injective; apply Lp.ext
        have hadd : (toL2 a b hab (f u + f v) : (Fin d → ℝ) → ℂ) =ᵐ[
            volume.restrict (boxDomain a b)]
            fun x ↦ toL2 a b hab (f u) x + toL2 a b hab (f v) x := by
          rw [map_add]; exact Lp.coeFn_add _ _
        have huv : (toL2 a b hab (u + v) : (Fin d → ℝ) → ℂ) =ᵐ[
            volume.restrict (boxDomain a b)] fun x ↦ toL2 a b hab u x + toL2 a b hab v x := by
          rw [map_add]; exact Lp.coeFn_add _ _
        filter_upwards [hf_ae (u + v), hadd, hf_ae u, hf_ae v, huv] with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4, h5, _root_.mul_add]
      map_smul' := fun c u ↦ by
        apply (toL2 a b hab).injective; apply Lp.ext
        have hsm1 : (toL2 a b hab (c • f u) : (Fin d → ℝ) → ℂ) =ᵐ[
            volume.restrict (boxDomain a b)] fun x ↦ c * toL2 a b hab (f u) x := by
          rw [map_smul]; exact Lp.coeFn_smul _ _
        have hsm2 : (toL2 a b hab (c • u) : (Fin d → ℝ) → ℂ) =ᵐ[
            volume.restrict (boxDomain a b)] fun x ↦ c * toL2 a b hab u x := by
          rw [map_smul]; exact Lp.coeFn_smul _ _
        filter_upwards [hf_ae (c • u), hsm1, hf_ae u, hsm2] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, h3, h4, mul_left_comm] }
    M₀ fun u ↦ by
      change ‖f u‖ ≤ M₀ * ‖u‖
      refine norm_L2_le_of_ae_mul_bound (hab := hab) (le_max_right _ _) ?_
      filter_upwards [hf_ae u, Classical.choose_spec hWb] with x hx hWx
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hWx.trans (le_max_left _ _)) (norm_nonneg _)

theorem mulByBounded_def (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    mulByBounded a b hab W hWm hWb u =
      (toL2 a b hab).symm ((mulByBounded_memLp a b hab W hWm hWb u).toLp _) := by rfl

theorem toL2_mulByBounded_ae_eq (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    (toL2 a b hab (mulByBounded a b hab W hWm hWb u) : (Fin d → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)] fun x ↦ W x * (toL2 a b hab u) x := by
  rw [mulByBounded_def, LinearIsometryEquiv.apply_symm_apply]
  exact (mulByBounded_memLp a b hab W hWm hWb u).coeFn_toLp

theorem norm_mulByBounded_le {M : ℝ}
    (hW : ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖W x‖ ≤ M) (hM : 0 ≤ M)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    ‖mulByBounded a b hab W hWm hWb u‖ ≤ M * ‖u‖ :=
  norm_L2_le_of_ae_mul_bound (hab := hab) hM <| by
    filter_upwards [toL2_mulByBounded_ae_eq a b hab W hWm hWb u, hW] with x hx hWx
    rw [hx, norm_mul]; exact mul_le_mul_of_nonneg_right hWx (norm_nonneg _)

end BoundedMultiplier

theorem mulByBounded_congr_ae (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {W₁ W₂ : (Fin d → ℝ) → ℂ}
    (h1m : AEStronglyMeasurable W₁ (volume.restrict (boxDomain a b)))
    (h1b : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖W₁ x‖ ≤ M)
    (h2m : AEStronglyMeasurable W₂ (volume.restrict (boxDomain a b)))
    (h2b : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖W₂ x‖ ≤ M)
    (hW : W₁ =ᵐ[volume.restrict (boxDomain a b)] W₂) :
    mulByBounded a b hab W₁ h1m h1b = mulByBounded a b hab W₂ h2m h2b := by
  ext1 u; apply (toL2 a b hab).injective; apply Lp.ext
  filter_upwards [toL2_mulByBounded_ae_eq a b hab W₁ h1m h1b u,
    toL2_mulByBounded_ae_eq a b hab W₂ h2m h2b u, hW] with x h1 h2 hx
  rw [h1, h2, hx]

/-- When `W = eval a b w` for `w ∈ Hˢ` (`s > d / 2`), `mulByBounded` agrees on `Hˢ` with `mul`. -/
theorem mulByBounded_eval_eq_mul (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (w u : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (hm : AEStronglyMeasurable (eval a b w) (volume.restrict (boxDomain a b)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖eval a b w x‖ ≤ M) :
    mulByBounded a b hab (eval a b w) hm hb (inclusion (nonneg_of_div_two_lt hs) u) =
      inclusion (nonneg_of_div_two_lt hs) (mul hs w u) := by
  apply (toL2 a b hab).injective; apply Lp.ext
  filter_upwards [toL2_mulByBounded_ae_eq a b hab (eval a b w) hm hb
      (inclusion (nonneg_of_div_two_lt hs) u),
    toL2_inclusion_mul_ae_eq a b hab hs w u,
    toL2_inclusion_ae_eq_eval a b hab hs w] with x h1 h2 h3
  rw [h1, h2, h3]

/-- The cubic nonlinearity `u ↦ |u|² u = (u * conj u) * u` on `PeriodicBoxSobolev L s`. -/
def cubic {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s) :
    PeriodicBoxSobolev L s := mul hs (mul hs u (conj u)) u

theorem cubic_def {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s) :
    cubic hs u = mul hs (mul hs u (conj u)) u := by rfl

theorem eval_cubic (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    eval a b (cubic hs u) x = ((‖eval a b u x‖ ^ 2 : ℝ) : ℂ) * eval a b u x := by
  rw [cubic_def, eval_mul a b hs, eval_mul a b hs, eval_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem norm_cubic_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) : ‖cubic hs u‖ ≤ algConst L s ^ 2 * ‖u‖ ^ 3 := by
  have h2 := norm_mul_le hs u (conj u); rw [norm_conj] at h2
  rw [cubic_def]
  refine (norm_mul_le hs _ u).trans <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (algConst_nonneg L s))
      (norm_nonneg u)).trans_eq (by ring)

private theorem cubic_sub_cubic {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) :
    cubic hs u - cubic hs v =
      mul hs (mul hs (u - v) (conj u)) u + mul hs (mul hs v (conj u)) (u - v) +
        mul hs (mul hs v (conj (u - v))) v := by
  have hcs : conj (u - v) = conj u - conj v := by ext k; simp
  rw [cubic_def, cubic_def, sub_mul, sub_mul, mul_sub, hcs, mul_sub, sub_mul]; abel

/-- **Cubic local Lipschitz estimate in `Hˢ`** (`s > d / 2`). -/
theorem norm_cubic_sub_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) :
    ‖cubic hs u - cubic hs v‖ ≤
      algConst L s ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
  have hC : 0 ≤ algConst L s := algConst_nonneg L s
  have hterm (a b c : PeriodicBoxSobolev L s) :
      ‖mul hs (mul hs a b) c‖ ≤ algConst L s ^ 2 * ‖a‖ * ‖b‖ * ‖c‖ :=
    (norm_mul_le hs _ _).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_mul_le hs a b) hC)
        (norm_nonneg c)).trans_eq (by ring)
  rw [cubic_sub_cubic]
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  have h := add_le_add (add_le_add (hterm (u - v) (conj u) u) (hterm v (conj u) (u - v)))
    (hterm v (conj (u - v)) v)
  simp only [norm_conj] at h; linarith

/-- **Cubic local Lipschitz estimate in `L²`** via `embeddingConst` (`s > d / 2`). -/
theorem norm_inclusion_cubic_sub_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) :
    ‖inclusion (nonneg_of_div_two_lt hs) (cubic hs u - cubic hs v)‖ ≤
      embeddingConst L s ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) *
        ‖inclusion (nonneg_of_div_two_lt hs) (u - v)‖ := by
  have h0s : 0 ≤ s := nonneg_of_div_two_lt hs
  have hC : 0 ≤ embeddingConst L s := embeddingConst_nonneg L s
  have hterm (a b c : PeriodicBoxSobolev L s) :
      ‖inclusion h0s (mul hs a (mul hs b c))‖ ≤
        embeddingConst L s ^ 2 * ‖a‖ * ‖b‖ * ‖inclusion h0s c‖ :=
    (norm_inclusion_mul_le hs a _).trans <|
      (mul_le_mul_of_nonneg_left (norm_inclusion_mul_le hs b c) (by positivity)).trans_eq (by ring)
  have h1 : mul hs (mul hs (u - v) (conj u)) u = mul hs u (mul hs (conj u) (u - v)) := by
    rw [mul_comm hs (u - v), mul_comm hs _ u, ← mul_assoc]
  have hconj0 : ‖inclusion h0s (conj (u - v))‖ = ‖inclusion h0s (u - v)‖ := by
    rw [show inclusion h0s (conj (u - v)) = conj (inclusion h0s (u - v)) by ext k; simp, norm_conj]
  rw [cubic_sub_cubic, h1, mul_assoc hs v (conj u), mul_comm hs (mul hs v _), map_add, map_add]
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  have h := add_le_add (add_le_add (hterm u (conj u) (u - v)) (hterm v (conj u) (u - v)))
    (hterm v v (conj (u - v)))
  rw [hconj0, norm_conj] at h; linarith

/-- **Cubic local Lipschitz estimate in `L²`** via `evalSupNorm` (`s > d / 2`, `a j < b j`). -/
theorem norm_inclusion_cubic_sub_le_evalSupNorm (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    ‖inclusion (nonneg_of_div_two_lt hs) (cubic hs u - cubic hs v)‖ ≤
      3 * (max (evalSupNorm a b u) (evalSupNorm a b v)) ^ 2 *
        ‖inclusion (nonneg_of_div_two_lt hs) (u - v)‖ := by
  let M := max (evalSupNorm a b u) (evalSupNorm a b v)
  have hM : 0 ≤ M := (evalSupNorm_nonneg a b hs u).trans (le_max_left _ _)
  refine norm_L2_le_of_ae_mul_bound (hab := hab) (by positivity) ?_
  filter_upwards [toL2_inclusion_ae_eq_eval a b hab hs (cubic hs u - cubic hs v),
    toL2_inclusion_ae_eq_eval a b hab hs (u - v)] with x h1 h2
  rw [h1, h2]
  set z := eval a b u x; set w := eval a b v x
  have hz : ‖z‖ ≤ M := (norm_eval_le_evalSupNorm a b hs u x).trans (le_max_left _ _)
  have hw : ‖w‖ ≤ M := (norm_eval_le_evalSupNorm a b hs v x).trans (le_max_right _ _)
  have hdiff : eval a b (cubic hs u - cubic hs v) x =
      (z - w) * (starRingEnd ℂ z * z) + w * starRingEnd ℂ z * (z - w) +
        w * w * starRingEnd ℂ (z - w) := by
    rw [eval_sub a b hs, eval_cubic a b hs, eval_cubic a b hs, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.mul_conj, map_sub]; ring
  rw [hdiff, eval_sub a b hs]
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  have hsum : ‖z‖ * ‖z‖ + ‖w‖ * ‖z‖ + ‖w‖ * ‖w‖ ≤ 3 * M ^ 2 := by
    nlinarith [norm_nonneg z, norm_nonneg w]
  calc
    ‖z - w‖ * (‖z‖ * ‖z‖) + ‖w‖ * ‖z‖ * ‖z - w‖ + ‖w‖ * ‖w‖ * ‖z - w‖ =
        (‖z‖ * ‖z‖ + ‖w‖ * ‖z‖ + ‖w‖ * ‖w‖) * ‖z - w‖ := by ring
    _ ≤ 3 * M ^ 2 * ‖z - w‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

end BanachAlgebra

/-! ### 4. Symmetric Fourier Projection, Quantitative Error, and Frequency Separation -/

section SpectralProjection

variable {d : ℕ}

/-- The symmetric frequency box `𝒮_N = {k ∈ ℤᵈ : ∀ j, |k j| ≤ ⌊N / 2⌋}`. -/
def modeBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((N / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ)

theorem modeBox_def (d N : ℕ) :
    modeBox d N =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((N / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ) := by rfl

@[simp] theorem mem_modeBox {N : ℕ} {k : Fin d → ℤ} :
    k ∈ modeBox d N ↔ ∀ j, |k j| ≤ (N / 2 : ℕ) := by
  simp only [modeBox_def, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem neg_mem_modeBox {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ modeBox d N) : -k ∈ modeBox d N := by
  rw [mem_modeBox] at hk ⊢; intro j; simpa using hk j

theorem neg_mem_modeBox_iff {N : ℕ} {k : Fin d → ℤ} :
    -k ∈ modeBox d N ↔ k ∈ modeBox d N :=
  ⟨fun h ↦ by simpa using neg_mem_modeBox h, neg_mem_modeBox⟩

theorem zero_mem_modeBox (d N : ℕ) : (0 : Fin d → ℤ) ∈ modeBox d N := by
  rw [mem_modeBox]; intro _; simp only [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _

@[simp] theorem card_modeBox (d N : ℕ) : (modeBox d N).card = (2 * (N / 2) + 1) ^ d := by
  rw [modeBox_def, Fintype.card_piFinset_const, Int.card_Icc]; congr 1; omega

theorem modeBox_mono {M N : ℕ} (h : M ≤ N) : modeBox d M ⊆ modeBox d N := fun k hk ↦ by
  rw [mem_modeBox] at hk ⊢
  exact fun j ↦ (hk j).trans (by exact_mod_cast Nat.div_le_div_right h)

/-- Key frequency-separation arithmetic: `k, m ∈ modeBox d (N / 2) → k - m ∈ modeBox d N`. -/
theorem sub_mem_modeBox_of_mem_half {N : ℕ} {k m : Fin d → ℤ} (hk : k ∈ modeBox d (N / 2))
    (hm : m ∈ modeBox d (N / 2)) : k - m ∈ modeBox d N := by
  rw [mem_modeBox] at hk hm ⊢; intro j
  have h1 := hk j; have h2 := hm j
  have htri : |(k - m) j| ≤ |k j| + |m j| := abs_sub (k j) (m j)
  have hdiv : ((N / 2 / 2 : ℕ) : ℤ) + ((N / 2 / 2 : ℕ) : ℤ) ≤ ((N / 2 : ℕ) : ℤ) := by omega
  linarith

private theorem exists_mem_modeBox (k : Fin d → ℤ) : ∃ N : ℕ, k ∈ modeBox d N := by
  refine ⟨2 * Finset.univ.sup (fun j : Fin d ↦ (k j).natAbs), ?_⟩
  rw [mem_modeBox]; intro j
  have hle := Finset.le_sup (f := fun i : Fin d ↦ (k i).natAbs) (Finset.mem_univ j)
  rw [Nat.mul_div_cancel_left _ two_pos, ← Int.natCast_natAbs]; exact_mod_cast hle

private theorem proj_memℓp (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    Memℓp (fun k ↦ normWeight L s k • if k ∈ modeBox d N then u.coeff k else 0) 2 := by
  refine u.memℓp.mono' fun k ↦ ?_; split_ifs
  · exact le_rfl
  · simp only [smul_zero, norm_zero]; exact norm_nonneg _

private theorem norm_proj_aux_le (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    ‖(⟨fun k ↦ if k ∈ modeBox d N then u.coeff k else 0, proj_memℓp L s N u⟩ :
        PeriodicBoxSobolev L s)‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  have hsq : ‖(⟨fun k ↦ if k ∈ modeBox d N then u.coeff k else 0, proj_memℓp L s N u⟩ :
      PeriodicBoxSobolev L s)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _) (hasSum_norm_sq u)
    dsimp only; split_ifs
    · exact le_rfl
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_le_mul_of_nonneg_left (sq_nonneg _)
        (mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) _))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- The orthogonal Fourier spectral projection `P_N` onto `modeBox d N`. -/
def proj (L : Fin d → ℝ) (s : ℝ) (N : ℕ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ if k ∈ modeBox d N then u.coeff k else 0, proj_memℓp L s N u⟩
      map_add' := fun u v ↦ by
        ext k; change (if k ∈ modeBox d N then u.coeff k + v.coeff k else 0) =
          (if k ∈ modeBox d N then u.coeff k else 0) + (if k ∈ modeBox d N then v.coeff k else 0)
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext k; change (if k ∈ modeBox d N then c * u.coeff k else 0) =
          c * (if k ∈ modeBox d N then u.coeff k else 0)
        split_ifs <;> simp }
    1 (norm_proj_aux_le L s N)

theorem proj_def (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    (proj L s N u).coeff = fun k ↦ if k ∈ modeBox d N then u.coeff k else 0 := by rfl

@[simp] theorem proj_coeff (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) : (proj L s N u).coeff k = if k ∈ modeBox d N then u.coeff k else 0 := by rfl

@[simp] theorem proj_idem (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    proj L s N (proj L s N u) = proj L s N u := by
  ext k; simp only [proj_coeff]; split_ifs <;> rfl

theorem norm_proj_le (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    ‖proj L s N u‖ ≤ ‖u‖ := by have h := norm_proj_aux_le L s N u; rwa [one_mul] at h

theorem inner_proj_left (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u v : PeriodicBoxSobolev L s) :
    ⟪proj L s N u, v⟫_ℂ = ⟪u, proj L s N v⟫_ℂ := by
  refine (hasSum_inner (proj L s N u) v).unique ?_
  convert hasSum_inner u (proj L s N v) using 2 with k
  simp only [proj_coeff]; split_ifs <;> simp

theorem inner_proj_sub_proj (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u v : PeriodicBoxSobolev L s) :
    ⟪proj L s N u, v - proj L s N v⟫_ℂ = 0 := by
  rw [inner_sub_right, ← inner_proj_left, proj_idem, sub_self]

theorem inner_sub_proj_eq (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u v : PeriodicBoxSobolev L s) :
    ⟪u - proj L s N u, v⟫_ℂ = ⟪u - proj L s N u, v - proj L s N v⟫_ℂ := by
  have h0 : ⟪u - proj L s N u, proj L s N v⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_proj_sub_proj, map_zero]
  rw [inner_sub_right, h0, sub_zero]

theorem norm_sq_eq_norm_proj_sq_add (L : Fin d → ℝ) (s : ℝ) (N : ℕ)
    (u : PeriodicBoxSobolev L s) : ‖u‖ ^ 2 = ‖proj L s N u‖ ^ 2 + ‖u - proj L s N u‖ ^ 2 := by
  conv_lhs => rw [show u = proj L s N u + (u - proj L s N u) by abel]
  rw [@norm_add_sq ℂ, inner_proj_sub_proj, map_zero, MulZeroClass.mul_zero, add_zero]

theorem norm_sub_proj_le (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    ‖u - proj L s N u‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [norm_sq_eq_norm_proj_sq_add L s N u]; exact le_add_of_nonneg_left (sq_nonneg _)

theorem proj_conj (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    proj L s N (conj u) = conj (proj L s N u) := by
  ext k; simp only [proj_coeff, conj_coeff, neg_mem_modeBox_iff]; split_ifs <;> simp

theorem proj_comm_inclusion (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (N : ℕ)
    (u : PeriodicBoxSobolev L s) :
    inclusion h (proj L s N u) = proj L t N (inclusion h u) := by ext k; simp

theorem proj_eq_sum_single (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    proj L s N u = ∑ k ∈ modeBox d N, single L s k (u.coeff k) := by ext m; simp [sum_coeff]

/-- Strong convergence of spectral projections: `P_N u → u` in `PeriodicBoxSobolev L s`. -/
theorem tendsto_proj (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    Tendsto (fun N ↦ proj L s N u) atTop (𝓝 u) := by
  have hbound : Summable fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2 := by
    convert (hasSum_norm_sq u).summable using 1; ext k; rw [mul_pow, normWeight_sq]
  refine tendsto_of_tendsto_coeff hbound (fun k ↦ ?_) (Eventually.of_forall fun N k ↦ ?_)
  · obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN; simp [proj_coeff, modeBox_mono hN hN₀]
  · simp only [proj_coeff]; split_ifs
    · rw [sub_self, norm_zero, MulZeroClass.mul_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [zero_sub, norm_neg]

/-- The maximal safeguarded side length `max_j safeLen (L j)` (or `0` when `d = 0`). -/
def maxLen (L : Fin d → ℝ) : ℝ :=
  if h : 0 < d then
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 h))
      (fun j ↦ safeLen (L j))
  else 0

theorem maxLen_def (L : Fin d → ℝ) :
    maxLen L =
      if h : 0 < d then
        Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 h))
          (fun j ↦ safeLen (L j))
      else 0 := by rfl

theorem maxLen_nonneg (L : Fin d → ℝ) : 0 ≤ maxLen L := by
  rw [maxLen_def]; split_ifs with h
  · exact (safeLen_pos (L ⟨0, h⟩)).le.trans
      (Finset.le_sup' (fun j ↦ safeLen (L j)) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

theorem le_maxLen (L : Fin d → ℝ) (j : Fin d) : safeLen (L j) ≤ maxLen L := by
  rw [maxLen_def, dite_eq_left (Fin.pos j)]
  exact Finset.le_sup' (fun i ↦ safeLen (L i)) (Finset.mem_univ j)

theorem maxLen_pos (L : Fin d → ℝ) (hd : 0 < d) : 0 < maxLen L :=
  (safeLen_pos (L ⟨0, hd⟩)).trans_le (le_maxLen L ⟨0, hd⟩)

/-- **Quantitative spectral projection error (self-tail form)**: for `N ≥ 1` and `r ≤ s`,
`‖inclusion hrs (u - P_N u)‖ ≤ (maxLen L / π) ^ (s - r) * N ^ (-(s - r)) * ‖u - P_N u‖`. -/
theorem norm_inclusion_sub_proj_le_self {L : Fin d → ℝ} {r s : ℝ} (hrs : r ≤ s) {N : ℕ}
    (hN : 1 ≤ N) (u : PeriodicBoxSobolev L s) :
    ‖inclusion hrs (u - proj L s N u)‖ ≤
      (maxLen L / Real.pi) ^ (s - r) * (N : ℝ) ^ (-(s - r)) * ‖u - proj L s N u‖ := by
  set C : ℝ := (maxLen L / Real.pi) ^ (s - r) * (N : ℝ) ^ (-(s - r))
  have hC : 0 ≤ C := by have := maxLen_nonneg L; have := Real.pi_pos; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
  have hpt (k : Fin d → ℤ) :
      boxVol L * (1 + freqSq L k) ^ r * ‖(inclusion hrs (u - proj L s N u)).coeff k‖ ^ 2 ≤
        C ^ 2 * (boxVol L * (1 + freqSq L k) ^ s * ‖(u - proj L s N u).coeff k‖ ^ 2) := by
    by_cases hk : k ∈ modeBox d N
    · simp only [inclusion_coeff, sub_coeff, proj_coeff, hk, ↓reduceIte, sub_self, norm_zero,
        zero_pow two_ne_zero, MulZeroClass.mul_zero, le_rfl]
    · rw [mem_modeBox] at hk; push Not at hk; obtain ⟨j, hj⟩ := hk
      have hLmax : 0 < maxLen L := (safeLen_pos (L j)).trans_le (le_maxLen L j)
      have hkj : (N : ℝ) / 2 ≤ |(k j : ℝ)| := by
        have h1 : (((N / 2 + 1 : ℕ) : ℤ) : ℝ) ≤ ((|k j| : ℤ) : ℝ) := by
          exact_mod_cast (by omega : ((N / 2 + 1 : ℕ) : ℤ) ≤ |k j|)
        have h2 : (N : ℝ) < 2 * ((N / 2 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N < 2 * (N / 2 + 1))
        simp only [Int.cast_natCast, Int.cast_abs] at h1; linarith
      have hfreq : Real.pi * (N : ℝ) / maxLen L ≤ |freq L k j| := by
        rw [freq_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
          abs_of_pos (safeLen_pos (L j))]
        have h1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hkj (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
          (safeLen_pos (L j)) (le_maxLen L j)
        linarith [show 2 * Real.pi * ((N : ℝ) / 2) / maxLen L = Real.pi * (N : ℝ) / maxLen L by
          ring]
      have hsq : (Real.pi * (N : ℝ) / maxLen L) ^ 2 ≤ 1 + freqSq L k := by
        have h1 : (Real.pi * (N : ℝ) / maxLen L) ^ 2 ≤ freq L k j ^ 2 := by
          rw [← sq_abs (freq L k j)]; exact pow_le_pow_left₀ (by positivity) hfreq 2
        have h2 : freq L k j ^ 2 ≤ freqSq L k := by
          rw [freqSq_def]
          exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i)) (Finset.mem_univ j)
        linarith
      have hrpow : (1 + freqSq L k) ^ (r - s) ≤ C ^ 2 := by
        have hbase : 0 < Real.pi * (N : ℝ) / maxLen L := by positivity
        refine (Real.rpow_le_rpow_of_nonpos (pow_pos hbase 2) hsq (sub_nonpos.2 hrs)).trans_eq ?_
        rw [← Real.rpow_natCast (Real.pi * (N : ℝ) / maxLen L) 2, ← Real.rpow_mul hbase.le,
          show (2 : ℕ) * (r - s) = (-(s - r)) * (2 : ℕ) by push_cast; ring,
          Real.rpow_mul hbase.le, Real.rpow_natCast]
        congr 1
        rw [show Real.pi * (N : ℝ) / maxLen L = (maxLen L / Real.pi)⁻¹ * (N : ℝ) by
          field_simp [hLmax.ne', Real.pi_pos.ne'],
          Real.mul_rpow (by positivity) hNpos.le, Real.rpow_neg (by positivity),
          Real.inv_rpow (by positivity), inv_inv]
      have hfactor : (1 + freqSq L k) ^ r ≤ C ^ 2 * (1 + freqSq L k) ^ s := by
        have hpos : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
        rw [show r = (r - s) + s by ring, Real.rpow_add hpos]
        exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hpos.le s)
      simp only [inclusion_coeff]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfactor (boxVol_pos L).le)
        (sq_nonneg ‖(u - proj L s N u).coeff k‖)
      linarith
  have hnorm_sq : ‖inclusion hrs (u - proj L s N u)‖ ^ 2 ≤ (C * ‖u - proj L s N u‖) ^ 2 := by
    rw [mul_pow]
    exact hasSum_le hpt (hasSum_norm_sq (inclusion hrs (u - proj L s N u)))
      ((hasSum_norm_sq (u - proj L s N u)).mul_left (C ^ 2))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hnorm_sq

/-- **Quantitative spectral projection error**: for `N ≥ 1` and `r ≤ s`,
`‖inclusion hrs (u - P_N u)‖ ≤ (maxLen L / π) ^ (s - r) * N ^ (-(s - r)) * ‖u‖`. -/
theorem norm_inclusion_sub_proj_le {L : Fin d → ℝ} {r s : ℝ} (hrs : r ≤ s) {N : ℕ}
    (hN : 1 ≤ N) (u : PeriodicBoxSobolev L s) :
    ‖inclusion hrs (u - proj L s N u)‖ ≤
      (maxLen L / Real.pi) ^ (s - r) * (N : ℝ) ^ (-(s - r)) * ‖u‖ :=
  (norm_inclusion_sub_proj_le_self hrs hN u).trans <|
    mul_le_mul_of_nonneg_left (norm_sub_proj_le L s N u) <| by
      have := maxLen_nonneg L; have := Real.pi_pos; positivity

/-- Lift the finite-mode spectral projection `P_N u` from `Hˢ` to arbitrary regularity `Hˢ'`. -/
def projLift (L : Fin d → ℝ) (s s' : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    PeriodicBoxSobolev L s' := ∑ k ∈ modeBox d N, single L s' k (u.coeff k)

theorem projLift_def (L : Fin d → ℝ) (s s' : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    projLift L s s' N u = ∑ k ∈ modeBox d N, single L s' k (u.coeff k) := by rfl

@[simp] theorem projLift_coeff (L : Fin d → ℝ) (s s' : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (projLift L s s' N u).coeff k = if k ∈ modeBox d N then u.coeff k else 0 := by
  simp [projLift_def, sum_coeff]

@[simp] theorem projLift_same (L : Fin d → ℝ) (s : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    projLift L s s N u = proj L s N u := by ext k; simp

@[simp] theorem inclusion_projLift (L : Fin d → ℝ) {r s s' : ℝ} (h : r ≤ s') (N : ℕ)
    (u : PeriodicBoxSobolev L s) :
    inclusion h (projLift L s s' N u) = projLift L s r N u := by ext k; simp

theorem projLift_conj (L : Fin d → ℝ) (s s' : ℝ) (N : ℕ) (u : PeriodicBoxSobolev L s) :
    projLift L s s' N (conj u) = conj (projLift L s s' N u) := by
  ext k; simp only [projLift_coeff, conj_coeff, neg_mem_modeBox_iff]; split_ifs <;> simp

theorem eval_projLift (a b : Fin d → ℝ) (s s' : ℝ) (N : ℕ)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    eval a b (projLift (fun j ↦ b j - a j) s s' N u) x =
      ∑ k ∈ modeBox d N, u.coeff k * boxChar a b k x := by
  rw [eval_def, tsum_eq_sum (s := modeBox d N) fun k hk ↦ by simp [hk]]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]

theorem eval_projLift_im_eq_zero (a b : Fin d → ℝ) (s s' : ℝ) (N : ℕ)
    {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hu : conj u = u) (x : Fin d → ℝ) :
    (eval a b (projLift (fun j ↦ b j - a j) s s' N u) x).im = 0 := by
  have h := eval_conj a b (projLift (fun j ↦ b j - a j) s s' N u) x
  rw [← projLift_conj, hu] at h; exact Complex.conj_eq_iff_im.1 h.symm

theorem toL2_proj_ae_eq_sum (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (N : ℕ)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    (toL2 a b hab (proj (fun j ↦ b j - a j) 0 N u) : (Fin d → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)]
      fun x ↦ ∑ k ∈ modeBox d N, u.coeff k * boxChar a b k x := by
  have hs : (d : ℝ) / 2 < (d : ℝ) + 1 := by
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  rw [show proj (fun j ↦ b j - a j) 0 N u = inclusion (nonneg_of_div_two_lt hs)
    (projLift (fun j ↦ b j - a j) 0 ((d : ℝ) + 1) N u) by ext k; simp]
  exact (toL2_inclusion_ae_eq_eval a b hab hs _).trans <|
    Eventually.of_forall fun x ↦ eval_projLift a b 0 ((d : ℝ) + 1) N u x

theorem continuous_eval_projLift (a b : Fin d → ℝ) (s s' : ℝ) (N : ℕ)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    Continuous (eval a b (projLift (fun j ↦ b j - a j) s s' N u)) := by
  rw [show eval a b (projLift (fun j ↦ b j - a j) s s' N u) =
    fun x ↦ ∑ k ∈ modeBox d N, u.coeff k * boxChar a b k x from
      funext (eval_projLift a b s s' N u)]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_boxChar a b k)

theorem norm_eval_projLift_le (a b : Fin d → ℝ) (s s' : ℝ) (N : ℕ)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    ‖eval a b (projLift (fun j ↦ b j - a j) s s' N u) x‖ ≤
      ∑ k ∈ modeBox d N, ‖u.coeff k‖ := by
  rw [eval_projLift]
  exact (norm_sum_le _ _).trans_eq <|
    Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_boxChar, mul_one]

/-- **Low-frequency product orthogonality**: for every `N : ℕ` and `W, φ, ψ ∈ H⁰(Ω)`,
`∫_Ω conj (W - P_N W) * (P_{N/2} φ * conj (P_{N/2} ψ)) = 0`. -/
theorem inner_sub_proj_mul_proj_half_eq_zero (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (N : ℕ)
    (W φ ψ : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    ∫ x in boxDomain a b,
      starRingEnd ℂ ((toL2 a b hab (W - proj (fun j ↦ b j - a j) 0 N W)) x) *
        ((toL2 a b hab (proj (fun j ↦ b j - a j) 0 (N / 2) φ)) x *
          starRingEnd ℂ ((toL2 a b hab (proj (fun j ↦ b j - a j) 0 (N / 2) ψ)) x)) = 0 := by
  let μ := volume.restrict (boxDomain a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hab
  let gW : (Fin d → ℝ) → ℂ := toL2 a b hab (W - proj (fun j ↦ b j - a j) 0 N W)
  have hgW_int : Integrable gW μ := (Lp.memLp _).integrable one_le_two
  have hint_term (m k : Fin d → ℤ) :
      Integrable (fun x ↦ φ.coeff m * starRingEnd ℂ (ψ.coeff k) *
        starRingEnd ℂ (gW x * starRingEnd ℂ (boxChar a b (m - k) x))) μ :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp <|
      hgW_int.mul_bdd (c := 1)
        (Complex.continuous_conj.comp (continuous_boxChar a b (m - k))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp)).const_mul _
  have hae : (fun x ↦ starRingEnd ℂ (gW x) *
      ((toL2 a b hab (proj (fun j ↦ b j - a j) 0 (N / 2) φ)) x *
        starRingEnd ℂ ((toL2 a b hab (proj (fun j ↦ b j - a j) 0 (N / 2) ψ)) x))) =ᵐ[μ]
      fun x ↦ ∑ m ∈ modeBox d (N / 2), ∑ k ∈ modeBox d (N / 2),
        φ.coeff m * starRingEnd ℂ (ψ.coeff k) *
          starRingEnd ℂ (gW x * starRingEnd ℂ (boxChar a b (m - k) x)) := by
    filter_upwards [toL2_proj_ae_eq_sum a b hab (N / 2) φ,
      toL2_proj_ae_eq_sum a b hab (N / 2) ψ] with x hφ hψ
    rw [hφ, hψ, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, boxChar_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [integral_congr_ae hae,
    integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ hint_term m k]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint_term m k]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [integral_const_mul, integral_conj]
  have hfc := boxFourierCoeff_toL2 a b hab (W - proj (fun j ↦ b j - a j) 0 N W) (m - k)
  simp only [sub_coeff, proj_coeff, sub_mem_modeBox_of_mem_half hm hk, ↓reduceIte, sub_self,
    boxFourierCoeff_def] at hfc
  have hzero := (mul_eq_zero.1 hfc).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.2 (boxVol_pos _).ne'))
  rw [hzero, map_zero, MulZeroClass.mul_zero]

/-- **Exact frequency separation identity**: for every essentially bounded measurable potential `W`
on `boxDomain a b`, every `φ ∈ H⁰(Ω)`, and every `N : ℕ`,
`P_{N/2} ((W - P_N W) * P_{N/2} φ) = 0`. -/
theorem proj_half_mul_sub_proj_mul_proj_half_eq_zero (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (W : (Fin d → ℝ) → ℂ) (hWm : AEStronglyMeasurable W (volume.restrict (boxDomain a b)))
    (hWb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b), ‖W x‖ ≤ M) (s : ℝ) (N : ℕ)
    (hDm : AEStronglyMeasurable
      (fun x ↦ W x - eval a b (projLift (fun j ↦ b j - a j) 0 s N
        (ofBounded a b hab W hWm hWb)) x)
      (volume.restrict (boxDomain a b)))
    (hDb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (boxDomain a b),
      ‖W x - eval a b (projLift (fun j ↦ b j - a j) 0 s N
        (ofBounded a b hab W hWm hWb)) x‖ ≤ M)
    (φ : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    proj (fun j ↦ b j - a j) 0 (N / 2)
      (mulByBounded a b hab
        (fun x ↦ W x - eval a b (projLift (fun j ↦ b j - a j) 0 s N
          (ofBounded a b hab W hWm hWb)) x)
        hDm hDb (proj (fun j ↦ b j - a j) 0 (N / 2) φ)) = 0 := by
  let μ := volume.restrict (boxDomain a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hab
  let WL2 := ofBounded a b hab W hWm hWb
  let Wdiff : (Fin d → ℝ) → ℂ := fun x ↦ W x - eval a b (projLift _ 0 s N WL2) x
  have hWdiff_int : Integrable Wdiff μ :=
    Integrable.of_bound hDm (Classical.choose hDb) (Classical.choose_spec hDb)
  have hWdiff_ae : Wdiff =ᵐ[μ] toL2 a b hab (WL2 - proj (fun j ↦ b j - a j) 0 N WL2) := by
    have hsub : (toL2 a b hab (WL2 - proj (fun j ↦ b j - a j) 0 N WL2) : (Fin d → ℝ) → ℂ) =ᵐ[μ]
        fun x ↦ toL2 a b hab WL2 x - toL2 a b hab (proj (fun j ↦ b j - a j) 0 N WL2) x := by
      rw [map_sub]; exact Lp.coeFn_sub _ _
    have hWL2 : (toL2 a b hab WL2 : (Fin d → ℝ) → ℂ) =ᵐ[μ] W :=
      toL2_ofBounded_ae_eq a b hab W hWm hWb
    filter_upwards [hWL2, toL2_proj_ae_eq_sum a b hab N WL2, hsub] with x h1 h2 h3
    simp only [Wdiff, eval_projLift, h3, h1, h2]
  have hWdiff_fc (q : Fin d → ℤ) (hq : q ∈ modeBox d N) : boxFourierCoeff a b Wdiff q = 0 := by
    rw [boxFourierCoeff_congr_ae hWdiff_ae q, boxFourierCoeff_toL2]; simp [hq]
  ext k; simp only [proj_coeff, zero_coeff]
  split_ifs with hk
  · rw [← boxFourierCoeff_toL2 a b hab]
    have hae : (toL2 a b hab (mulByBounded a b hab Wdiff hDm hDb
          (proj (fun j ↦ b j - a j) 0 (N / 2) φ)) : (Fin d → ℝ) → ℂ) =ᵐ[μ]
        fun x ↦ Wdiff x * ∑ m ∈ modeBox d (N / 2), φ.coeff m * boxChar a b m x := by
      filter_upwards [toL2_mulByBounded_ae_eq a b hab Wdiff hDm hDb _,
        toL2_proj_ae_eq_sum a b hab (N / 2) φ] with x h1 h2; rw [h1, h2]
    rw [boxFourierCoeff_congr_ae hae k, boxFourierCoeff_def]
    have hsum_eq (x : Fin d → ℝ) :
        (Wdiff x * ∑ m ∈ modeBox d (N / 2), φ.coeff m * boxChar a b m x) *
          starRingEnd ℂ (boxChar a b k x) =
        ∑ m ∈ modeBox d (N / 2),
          φ.coeff m * (Wdiff x * starRingEnd ℂ (boxChar a b (k - m) x)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show starRingEnd ℂ (boxChar a b (k - m) x) =
        boxChar a b m x * starRingEnd ℂ (boxChar a b k x) by
          rw [boxChar_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
            _root_.mul_comm]]
      ring
    simp_rw [hsum_eq]
    rw [integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [integral_const_mul, mul_left_comm, ← boxFourierCoeff_def,
        hWdiff_fc (k - m) (sub_mem_modeBox_of_mem_half hk hm), MulZeroClass.mul_zero]
    · exact fun m _ ↦ (hWdiff_int.mul_bdd (c := 1)
        (Complex.continuous_conj.comp (continuous_boxChar a b (k - m))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp)).const_mul _
  · rfl

end SpectralProjection

end PeriodicBox
