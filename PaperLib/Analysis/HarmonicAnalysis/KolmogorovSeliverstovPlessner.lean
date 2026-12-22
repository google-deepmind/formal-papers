module

public import PaperLib.Analysis.Fourier.RectangularPartialSum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kolmogorov–Seliverstov–Plessner Maximal Inequality on the Torus

This module proves the multidimensional Kolmogorov–Seliverstov–Plessner (KSP) $L^2$ maximal
inequality for rectangular Fourier partial sums on the arbitrary-period torus `ι → AddCircle T`
(`{ι : Type*} [Fintype ι]`, `{T : ℝ} [Fact (0 < T)]`) equipped with the normalized Haar
probability measure `AddCircle.haarTorus T ι`, together with its one-dimensional specializations
on `AddCircle T`:

1. **One-dimensional Dirichlet kernel estimates and orthogonality**: the uniform peak bound
   `‖circleDirichletKernel N x‖ ≤ 2 * N + 1`, the inverse-distance tail bound
   `‖circleDirichletKernel N (t : AddCircle T)‖ ≤ T / (2 * |t|)` for `0 < |t| ≤ T / 2`, exact
   $L^2$-inner-product orthogonality `circleDirichletKernel M * conj (circleDirichletKernel N)`
   evaluating to `circleDirichletKernel (min M N)`, and the logarithmic majorant bound
   `∫ z, sup_{m ≤ N} ‖D_m(x - z)‖ / √(log(m + 2)) ∂haarAddCircle ≤ C * √(log(N + 2))`.
2. **Multidimensional KSP maximal inequality**: via a measurable finite-box selector and
   $TT^*$ duality combined with product Haar factorization (`integral_fintype_prod_eq_prod`) and
   symmetric kernel domination, for every finite box `M : ι → ℕ` and every `f ∈ L²`, the
   finite-box maximal function `sup_{n ≤ M} ‖rectPartialSum n f x‖ / ∏ j, √(log(n j + 2))` and
   the unrestricted `lintegral` supremum over `n : ι → ℕ` satisfy `L²` bounds with constant
   `C ^ Fintype.card ι` independent of `M`, `T`, and `f`.
3. **One-dimensional specializations and `N = 0` base cases**: specializations to `AddCircle T`
   via `MeasurableEquiv.funUnique Unit (AddCircle T)` together with explicit `N = 0` / `M = 0`
   Cauchy–Schwarz base-case bounds under standard Lean axioms.

## Main declarations

* `AddCircle.norm_circleDirichletKernel_le`, `AddCircle.norm_circleDirichletKernel_coe_le_inv`,
  `AddCircle.integral_circleDirichletKernel_mul_conj`,
  `AddCircle.integral_ksp_kernel_majorant_le`: one-dimensional Dirichlet kernel bounds,
  orthogonality, and logarithmic majorant integral estimate.
* `AddCircle.rectNatBox`, `AddCircle.rectNatBox_def`, `AddCircle.mem_rectNatBox_iff`,
  `AddCircle.rectNatBox_nonempty`: finite rectangular multi-index boxes in `ι → ℕ`.
* `AddCircle.exists_integral_sup_rectPartialSum_div_sqrt_log_sq_le`,
  `AddCircle.exists_lintegral_sup_rectPartialSum_div_sqrt_log_sq_le`,
  `AddCircle.exists_lintegral_iSup_rectPartialSum_div_sqrt_log_sq_le`: multidimensional
  Kolmogorov–Seliverstov–Plessner `L²` maximal inequalities.
* `AddCircle.exists_integral_sup_circlePartialSum_div_sqrt_log_sq_le`,
  `AddCircle.exists_lintegral_iSup_circlePartialSum_div_sqrt_log_sq_le`,
  `AddCircle.integral_sup_circlePartialSum_zero_div_sqrt_log_sq_le`,
  `AddCircle.integral_sup_rectPartialSum_zero_div_sqrt_log_sq_le`: one-dimensional KSP
  maximal inequalities and `N = 0` / `M = 0` base-case bounds.

## References

* Ushangi Goginava, *A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular
  Fourier Series*, arXiv:2606.21637 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal Finset NNReal Topology

namespace AddCircle

/-! ### 1. One-Dimensional Dirichlet Kernel Bounds, Orthogonality, and Majorant -/

section DirichletKernelBounds

/-- Uniform pointwise peak bound `‖circleDirichletKernel N x‖ ≤ 2 * N + 1` on `AddCircle T`. -/
theorem norm_circleDirichletKernel_le {T : ℝ} (N : ℕ) (x : AddCircle T) :
    ‖circleDirichletKernel N x‖ ≤ 2 * (N : ℝ) + 1 := by
  rw [congr_fun (circleDirichletKernel_def (T := T) N) x]
  refine (norm_sum_le _ _).trans_eq ?_
  calc ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖fourier k x‖
      = ∑ _k ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [fourier_apply, Circle.norm_coe]
    _ = 2 * (N : ℝ) + 1 := by
          simp only [Finset.sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul, mul_one]
          have hcard : ((N : ℤ) + 1 + N).toNat = 2 * N + 1 := by omega
          rw [hcard]
          push_cast
          ring

/-- Inverse-distance tail bound `‖circleDirichletKernel N (t : AddCircle T)‖ ≤ T / (2 * |t|)`
for `t ≠ 0` and `|t| ≤ T / 2`. -/
theorem norm_circleDirichletKernel_coe_le_inv {T : ℝ} (N : ℕ) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| ≤ T / 2) :
    ‖circleDirichletKernel N (t : AddCircle T)‖ ≤ T / (2 * |t|) := by
  have ht_pos : 0 < |t| := abs_pos.mpr ht0
  have hT_pos : 0 < T := by linarith
  have hθ_le : Real.pi * |t| / T ≤ Real.pi / 2 :=
    (div_le_iff₀ hT_pos).mpr ((mul_le_mul_of_nonneg_left ht Real.pi_pos.le).trans_eq (by ring))
  have hjordan : 2 * |t| / T ≤ Real.sin (Real.pi * |t| / T) := by
    simpa only [show 2 / Real.pi * (Real.pi * |t| / T) = 2 * |t| / T by
      field_simp [Real.pi_ne_zero]] using Real.mul_le_sin (by positivity) hθ_le
  have hsin_abs : |Real.sin (Real.pi * t / T)| = Real.sin (Real.pi * |t| / T) := by
    have hnonneg : 0 ≤ Real.sin (Real.pi * |t| / T) := le_trans (by positivity) hjordan
    rcases le_total 0 t with ht_ge | ht_le
    · rw [abs_of_nonneg ht_ge] at hnonneg ⊢; exact abs_of_nonneg hnonneg
    · rw [abs_of_nonpos ht_le] at hnonneg ⊢
      have harg : Real.pi * (-t) / T = -(Real.pi * t / T) := by ring
      rw [harg, Real.sin_neg] at hnonneg ⊢
      rw [← abs_neg, abs_of_nonneg hnonneg]
  have hsin_ge : 2 * |t| / T ≤ |Real.sin (Real.pi * t / T)| := hsin_abs ▸ hjordan
  have hsin_ne : Real.sin (Real.pi * t / T) ≠ 0 := fun hz ↦ by
    have : (0 : ℝ) < 2 * |t| / T := by positivity
    rw [hz, abs_zero] at hsin_ge; linarith
  rw [circleDirichletKernel_coe_of_sin_ne_zero N hsin_ne, Complex.norm_real, Real.norm_eq_abs,
    abs_div]
  calc |Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t / T)| / |Real.sin (Real.pi * t / T)|
      ≤ 1 / (2 * |t| / T) :=
          div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) hsin_ge
    _ = T / (2 * |t|) := by field_simp [hT_pos.ne', ht0]

private lemma fourier_sub_eq {T : ℝ} (k : ℤ) (x y : AddCircle T) :
    fourier k (x - y) = fourier k x * fourier (-k) y := by
  rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add, smul_neg, neg_smul,
    toCircle_add, Circle.coe_mul]

/-- Exact $L^2$-orthogonality of shifted one-dimensional Dirichlet kernels on `AddCircle T`. -/
theorem integral_circleDirichletKernel_mul_conj {T : ℝ} [Fact (0 < T)] (M N : ℕ)
    (x z : AddCircle T) :
    ∫ y : AddCircle T,
        circleDirichletKernel M (x - y) * starRingEnd ℂ (circleDirichletKernel N (z - y))
          ∂haarAddCircle =
      circleDirichletKernel (min M N) (x - z) := by
  classical
  have hfun (y : AddCircle T) :
      circleDirichletKernel M (x - y) * starRingEnd ℂ (circleDirichletKernel N (z - y)) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ∑ l ∈ Finset.Icc (-(N : ℤ)) N,
          (fourier k x * fourier (-l) z) * (fourier (-k) y * fourier l y) := by
    rw [congr_fun (circleDirichletKernel_def (T := T) M) (x - y),
      congr_fun (circleDirichletKernel_def (T := T) N) (z - y), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [fourier_sub_eq k x y, ← fourier_neg, fourier_sub_eq (-l) z y, neg_neg]; ring
  simp_rw [hfun]
  have hint1 (k : ℤ) :
      Integrable (fun y : AddCircle T ↦ ∑ l ∈ Finset.Icc (-(N : ℤ)) N,
          (fourier k x * fourier (-l) z) * (fourier (-k) y * fourier l y)) haarAddCircle :=
    (by fun_prop : Continuous fun y : AddCircle T ↦ ∑ l ∈ Finset.Icc (-(N : ℤ)) N,
      (fourier k x * fourier (-l) z) *
        (fourier (-k) y * fourier l y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 (k l : ℤ) :
      Integrable (fun y : AddCircle T ↦
          (fourier k x * fourier (-l) z) * (fourier (-k) y * fourier l y)) haarAddCircle :=
    (by fun_prop : Continuous fun y : AddCircle T ↦ (fourier k x * fourier (-l) z) *
      (fourier (-k) y * fourier l y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have horth (k l : ℤ) :
      ∫ y : AddCircle T, fourier (-k) y * fourier l y ∂haarAddCircle =
        if k = l then (1 : ℂ) else 0 := by
    have hc : fourierCoeff (fourier (T := T) l) k =
        ∫ y : AddCircle T, fourier (-k) y * fourier l y ∂haarAddCircle := rfl
    rw [← hc, fourierCoeff_fourier, Pi.single_apply]
  rw [integral_finsetSum _ fun k _ ↦ hint1 k]
  have hrow (k : ℤ) :
      ∫ y : AddCircle T, (∑ l ∈ Finset.Icc (-(N : ℤ)) N,
          (fourier k x * fourier (-l) z) * (fourier (-k) y * fourier l y)) ∂haarAddCircle =
        ∑ l ∈ Finset.Icc (-(N : ℤ)) N,
          (fourier k x * fourier (-l) z) * if k = l then (1 : ℂ) else 0 := by
    rw [integral_finsetSum _ fun l _ ↦ hint2 k l]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, horth k l]
  simp_rw [hrow]
  have hinner (k : ℤ) :
      ∑ l ∈ Finset.Icc (-(N : ℤ)) N,
          (fourier k x * fourier (-l) z) * (if k = l then (1 : ℂ) else 0) =
        if k ∈ Finset.Icc (-(N : ℤ)) N then fourier k (x - z) else 0 := by
    by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
    · rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm]) (fun h ↦ absurd hk h)]
      simp only [↓reduceIte, mul_one, hk]; exact (fourier_sub_eq k x z).symm
    · rw [Finset.sum_eq_zero fun l hl ↦ by simp [show k ≠ l from fun h ↦ hk (h ▸ hl)]]
      simp [hk]
  simp_rw [hinner]
  have hinter : Finset.Icc (-(M : ℤ)) M ∩ Finset.Icc (-(N : ℤ)) N =
      Finset.Icc (-((min M N : ℕ) : ℤ)) ((min M N : ℕ) : ℤ) := by
    ext k; simp only [Finset.mem_inter, Finset.mem_Icc]; omega
  rw [Finset.sum_ite_mem, hinter, congr_fun (circleDirichletKernel_def (T := T) (min M N)) (x - z)]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

private lemma div_sqrt_log_le_two_mul {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    a / Real.sqrt (Real.log a) ≤ 2 * (b / Real.sqrt (Real.log b)) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  have hlog_ge : 1 / 2 < Real.log a :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two ha)
  have hsq : a ^ 2 * Real.log b ≤ 4 * b ^ 2 * Real.log a := by
    have h1 : a ^ 2 ≤ b ^ 2 := by nlinarith
    have h2 : a * b ≤ b ^ 2 := by nlinarith
    have h3 : 0 ≤ a ^ 2 := sq_nonneg a
    have h4 : b ^ 2 ≤ 2 * b ^ 2 * Real.log a := by
      have : 1 ≤ 2 * Real.log a := by linarith
      nlinarith [sq_nonneg b]
    have h5 : 0 ≤ b ^ 2 * Real.log a := mul_nonneg (sq_nonneg b) hloga.le
    calc a ^ 2 * Real.log b
        = a ^ 2 * Real.log a + a ^ 2 * Real.log (b / a) := by
            rw [Real.log_div hb_pos.ne' ha_pos.ne']; ring
      _ ≤ a ^ 2 * Real.log a + a ^ 2 * (b / a - 1) := by
            gcongr; exact Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      _ = a ^ 2 * Real.log a + a * b - a ^ 2 := by field_simp [ha_pos.ne']; ring
      _ ≤ 4 * b ^ 2 * Real.log a := by nlinarith
  calc a / Real.sqrt (Real.log a)
      = Real.sqrt ((a / Real.sqrt (Real.log a)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ = Real.sqrt (a ^ 2 / Real.log a) := by rw [div_pow, Real.sq_sqrt hloga.le]
    _ ≤ Real.sqrt (4 * b ^ 2 / Real.log b) :=
          Real.sqrt_le_sqrt ((div_le_div_iff₀ hloga hlogb).mpr hsq)
    _ = Real.sqrt ((2 * (b / Real.sqrt (Real.log b))) ^ 2) := by
          rw [mul_pow, div_pow, Real.sq_sqrt hlogb.le]; ring_nf
    _ = 2 * (b / Real.sqrt (Real.log b)) := Real.sqrt_sq (by positivity)

private lemma continuous_finset_sup' {α X : Type*} [TopologicalSpace X] (S : Finset α)
    (hS : S.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun x ↦ S.sup' hS (fun a ↦ f a x)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
      have h_eq : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun b ↦ f b x)) =
          (fun x ↦ f a x) ⊔ (fun x ↦ s.sup' hs (fun b ↦ f b x)) :=
        funext fun x ↦ by rw [Finset.sup'_cons (H := hs), Pi.sup_apply]
      rw [h_eq]
      exact (hf a (Finset.mem_cons_self a s)).sup'
        (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private def kspKernelMaj {T : ℝ} (N : ℕ) (x : AddCircle T) : ℝ :=
  (Finset.Iic N).sup' Finset.nonempty_Iic fun m ↦
    ‖circleDirichletKernel m x‖ / Real.sqrt (Real.log ((m : ℝ) + 2))

private lemma kspKernelMaj_nonneg {T : ℝ} (N : ℕ) (x : AddCircle T) :
    0 ≤ kspKernelMaj N x :=
  le_trans (by positivity) (Finset.le_sup' (f := fun m : ℕ ↦
    ‖circleDirichletKernel m x‖ / Real.sqrt (Real.log ((m : ℝ) + 2)))
    (Finset.mem_Iic.mpr (Nat.zero_le N)))

private lemma kspKernelMaj_neg {T : ℝ} (N : ℕ) (x : AddCircle T) :
    kspKernelMaj N (-x) = kspKernelMaj N x := by
  simp only [kspKernelMaj, circleDirichletKernel_neg]

private lemma continuous_kspKernelMaj {T : ℝ} (N : ℕ) :
    Continuous (kspKernelMaj (T := T) N) :=
  continuous_finset_sup' (Finset.Iic N) Finset.nonempty_Iic _ fun m _ ↦
    ((continuous_circleDirichletKernel m).norm).div_const _

private lemma kspKernelMaj_le_small {T : ℝ} (N : ℕ) (x : AddCircle T) :
    kspKernelMaj N x ≤ 4 * ((N : ℝ) + 2) / Real.sqrt (Real.log ((N : ℝ) + 2)) := by
  refine Finset.sup'_le _ _ fun m hm ↦ ?_
  rw [Finset.mem_Iic] at hm
  have hlogm : 0 < Real.sqrt (Real.log ((m : ℝ) + 2)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have h1 : ‖circleDirichletKernel m x‖ / Real.sqrt (Real.log ((m : ℝ) + 2)) ≤
      2 * ((m : ℝ) + 2) / Real.sqrt (Real.log ((m : ℝ) + 2)) :=
    div_le_div_of_nonneg_right
      ((norm_circleDirichletKernel_le m x).trans (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      hlogm.le
  have h2 := div_sqrt_log_le_two_mul (a := (m : ℝ) + 2) (b := (N : ℝ) + 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by exact_mod_cast Nat.add_le_add_right hm 2)
  calc ‖circleDirichletKernel m x‖ / Real.sqrt (Real.log ((m : ℝ) + 2))
      ≤ 2 * (((m : ℝ) + 2) / Real.sqrt (Real.log ((m : ℝ) + 2))) := by
          simpa [mul_div_assoc'] using h1
    _ ≤ 2 * (2 * (((N : ℝ) + 2) / Real.sqrt (Real.log ((N : ℝ) + 2)))) := by linarith
    _ = 4 * ((N : ℝ) + 2) / Real.sqrt (Real.log ((N : ℝ) + 2)) := by ring

private lemma kspKernelMaj_coe_le_tail {T : ℝ} (N : ℕ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| ≤ T / 2) :
    kspKernelMaj N (t : AddCircle T) ≤
      6 * T / (|t| * Real.sqrt (Real.log (T / (2 * |t|) + 2))) := by
  have ht_pos : 0 < |t| := abs_pos.mpr ht0
  have hT_pos : 0 < T := by linarith
  have h1_le : 1 ≤ T / (2 * |t|) := (one_le_div (by positivity)).mpr (by linarith)
  have hlogb : 0 < Real.sqrt (Real.log (T / (2 * |t|) + 2)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  refine Finset.sup'_le _ _ fun m _ ↦ ?_
  have hlogm : 0 < Real.sqrt (Real.log ((m : ℝ) + 2)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  by_cases hm : (m : ℝ) ≤ T / (2 * |t|)
  · have h1 : ‖circleDirichletKernel m (t : AddCircle T)‖ / Real.sqrt (Real.log ((m : ℝ) + 2)) ≤
        2 * (((m : ℝ) + 2) / Real.sqrt (Real.log ((m : ℝ) + 2))) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right ((norm_circleDirichletKernel_le m (t : AddCircle T)).trans
        (by linarith [Nat.cast_nonneg (α := ℝ) m])) hlogm.le
    have h2 := div_sqrt_log_le_two_mul (a := (m : ℝ) + 2) (b := T / (2 * |t|) + 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
    have h3 : T / (2 * |t|) + 2 ≤ 3 * (T / (2 * |t|)) := by linarith
    calc ‖circleDirichletKernel m (t : AddCircle T)‖ / Real.sqrt (Real.log ((m : ℝ) + 2))
        ≤ 2 * (2 * ((T / (2 * |t|) + 2) / Real.sqrt (Real.log (T / (2 * |t|) + 2)))) := by
            linarith
      _ = 4 * (T / (2 * |t|) + 2) / Real.sqrt (Real.log (T / (2 * |t|) + 2)) := by ring
      _ ≤ 4 * (3 * (T / (2 * |t|))) / Real.sqrt (Real.log (T / (2 * |t|) + 2)) := by gcongr
      _ = 6 * T / (|t| * Real.sqrt (Real.log (T / (2 * |t|) + 2))) := by
            field_simp [ht_pos.ne', hlogb.ne']; ring
  · rw [not_le] at hm
    have hlog_mono : Real.sqrt (Real.log (T / (2 * |t|) + 2)) ≤
        Real.sqrt (Real.log ((m : ℝ) + 2)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))
    calc ‖circleDirichletKernel m (t : AddCircle T)‖ / Real.sqrt (Real.log ((m : ℝ) + 2))
        ≤ (T / (2 * |t|)) / Real.sqrt (Real.log (T / (2 * |t|) + 2)) :=
            div_le_div₀ (by positivity) (norm_circleDirichletKernel_coe_le_inv m ht0 ht)
              hlogb hlog_mono
      _ = (T / 2) / (|t| * Real.sqrt (Real.log (T / (2 * |t|) + 2))) := by
            field_simp [ht_pos.ne', hlogb.ne']
      _ ≤ (6 * T) / (|t| * Real.sqrt (Real.log (T / (2 * |t|) + 2))) := by gcongr; linarith

private lemma hasDerivAt_neg_sqrt_log_inv {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ -Real.sqrt (Real.log (T / (2 * s) + 2)))
      (T / (2 * r * (T + 4 * r) * Real.sqrt (Real.log (T / (2 * r) + 2)))) r := by
  have hu_pos : 0 < T / (2 * r) + 2 := by positivity
  have hlog_pos : 0 < Real.log (T / (2 * r) + 2) :=
    Real.log_pos (by linarith [div_pos hT (mul_pos two_pos hr)])
  have hd_inner : HasDerivAt (fun s : ℝ ↦ T / (2 * s) + 2) (-T / (2 * r ^ 2)) r := by
    have hmul : HasDerivAt (fun s : ℝ ↦ (T / 2) * s⁻¹ + 2) ((T / 2) * (-(r ^ 2)⁻¹)) r := by
      simpa using ((hasDerivAt_inv hr.ne').const_mul (T / 2)).add_const 2
    rw [show (fun s : ℝ ↦ (T / 2) * s⁻¹ + 2) = fun s : ℝ ↦ T / (2 * s) + 2 from
      funext fun s ↦ by ring] at hmul
    convert hmul using 1; ring
  have hd_neg := (HasDerivAt.sqrt (HasDerivAt.log hd_inner hu_pos.ne') hlog_pos.ne').neg
  have hT4r : T + 4 * r ≠ 0 := by positivity
  have hsqrt : Real.sqrt (Real.log (T / (2 * r) + 2)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
  have hu_eq : T / (2 * r) + 2 = (T + 4 * r) / (2 * r) := by field_simp [hr.ne']; ring
  have hderiv_eq : -(((-T / (2 * r ^ 2)) / (T / (2 * r) + 2)) /
      (2 * Real.sqrt (Real.log (T / (2 * r) + 2)))) =
      T / (2 * r * (T + 4 * r) * Real.sqrt (Real.log (T / (2 * r) + 2))) := by
    rw [hu_eq]; field_simp [hr.ne', hT4r, hsqrt]
  exact hderiv_eq ▸ hd_neg

private lemma continuousOn_ksp_antideriv_deriv {T a b : ℝ} (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn
      (fun r : ℝ ↦ T / (2 * r * (T + 4 * r) * Real.sqrt (Real.log (T / (2 * r) + 2))))
      (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  refine continuousOn_const.div ?_ fun r hr ↦ ?_
  · refine ((continuousOn_const.mul continuousOn_id).mul
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).mul
      (ContinuousOn.sqrt (ContinuousOn.log ?_ fun (r : ℝ) (hr : r ∈ Set.Icc a b) ↦ ?_))
    · exact (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun (r : ℝ) (hr : r ∈ Set.Icc a b) ↦
          mul_ne_zero two_ne_zero (lt_of_lt_of_le ha hr.1).ne').add continuousOn_const
    · linarith [div_pos hT (mul_pos two_pos (lt_of_lt_of_le ha hr.1))]
  · have hlog : 0 < Real.log (T / (2 * r) + 2) :=
      Real.log_pos (by linarith [div_pos hT (mul_pos two_pos (lt_of_lt_of_le ha hr.1))])
    have hsqrt : Real.sqrt (Real.log (T / (2 * r) + 2)) ≠ 0 := (Real.sqrt_pos.mpr hlog).ne'
    have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
    positivity

/-- Logarithmic majorant integral estimate for the one-dimensional Dirichlet kernel family:
`∫ z, sup_{m ≤ N} ‖D_m(x - z)‖ / √(log(m + 2)) ∂haarAddCircle ≤ C * √(log(N + 2))`. -/
theorem integral_ksp_kernel_majorant_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) [Fact (0 < T)] (N : ℕ) (x : AddCircle T),
      ∫ z : AddCircle T,
          (Finset.Iic N).sup' Finset.nonempty_Iic
            (fun m ↦ ‖circleDirichletKernel m (x - z)‖ / Real.sqrt (Real.log ((m : ℝ) + 2)))
            ∂haarAddCircle ≤
        C * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
  refine ⟨160, by norm_num, fun T hT N x ↦ ?_⟩
  have hT_pos : 0 < T := hT.out
  have hshift :
      ∫ z : AddCircle T, kspKernelMaj N (x - z) ∂haarAddCircle =
        ∫ y : AddCircle T, kspKernelMaj N y ∂haarAddCircle := by
    rw [show (fun z : AddCircle T ↦ kspKernelMaj N (x - z)) =
        fun z ↦ kspKernelMaj N (z + (-x)) from funext fun z ↦ by
      rw [← kspKernelMaj_neg N (x - z), neg_sub, sub_eq_add_neg]]
    exact integral_add_right_eq_self (μ := haarAddCircle) (kspKernelMaj N) (-x)
  change ∫ z : AddCircle T, kspKernelMaj N (x - z) ∂haarAddCircle ≤
    160 * Real.sqrt (Real.log ((N : ℝ) + 2))
  rw [hshift, AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage T (-T / 2) (kspKernelMaj (T := T) N),
    show (-T / 2 : ℝ) + T = T / 2 by ring]
  set a : ℝ := T / (2 * ((N : ℝ) + 1))
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ T / 2 :=
    div_le_div_of_nonneg_left hT_pos.le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hcont_lift : Continuous fun t : ℝ ↦ kspKernelMaj (T := T) N (t : AddCircle T) :=
    (continuous_kspKernelMaj N).comp (AddCircle.continuous_mk' T)
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ kspKernelMaj (T := T) N (t : AddCircle T)) volume (-T / 2) (-a) :=
    hcont_lift.intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ kspKernelMaj (T := T) N (t : AddCircle T)) volume (-a) a :=
    hcont_lift.intervalIntegrable _ _
  have hint3 : IntervalIntegrable
      (fun t : ℝ ↦ kspKernelMaj (T := T) N (t : AddCircle T)) volume a (T / 2) :=
    hcont_lift.intervalIntegrable _ _
  have hsplit :
      ∫ t in (-T / 2)..(T / 2), kspKernelMaj (T := T) N (t : AddCircle T) =
        (∫ t in (-T / 2)..(-a), kspKernelMaj (T := T) N (t : AddCircle T)) +
          (∫ t in (-a)..a, kspKernelMaj (T := T) N (t : AddCircle T)) +
          (∫ t in a..(T / 2), kspKernelMaj (T := T) N (t : AddCircle T)) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
    linarith
  have hsymm :
      ∫ t in (-T / 2)..(-a), kspKernelMaj (T := T) N (t : AddCircle T) =
        ∫ t in a..(T / 2), kspKernelMaj (T := T) N (t : AddCircle T) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := a) (b := T / 2)
      (fun t : ℝ ↦ kspKernelMaj (T := T) N (t : AddCircle T))
    rw [show (fun t : ℝ ↦ kspKernelMaj (T := T) N ((-t : ℝ) : AddCircle T)) =
        fun t : ℝ ↦ kspKernelMaj (T := T) N (t : AddCircle T) from funext fun t ↦ by
      rw [QuotientAddGroup.mk_neg, kspKernelMaj_neg],
      show -(T / 2) = -T / 2 by ring] at hcomp
    exact hcomp.symm
  have hlogN_ge : 1 / 2 < Real.log ((N : ℝ) + 2) :=
    half_lt_log_two.trans_le
      (Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  have hsqrtN_pos : 0 < Real.sqrt (Real.log ((N : ℝ) + 2)) := Real.sqrt_pos.mpr (by linarith)
  have hcenter :
      ∫ t in (-a)..a, kspKernelMaj (T := T) N (t : AddCircle T) ≤
        16 * T * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
    have hle := intervalIntegral.integral_mono_on (by linarith) hint2 intervalIntegrable_const
      fun t _ ↦ kspKernelMaj_le_small N (t : AddCircle T)
    rw [intervalIntegral.integral_const, smul_eq_mul, show a - -a = 2 * a by ring,
      show 2 * a = T / ((N : ℝ) + 1) by dsimp only [a]; field_simp] at hle
    have hN_ratio : ((N : ℝ) + 2) / ((N : ℝ) + 1) ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hrecip : 1 / Real.sqrt (Real.log ((N : ℝ) + 2)) ≤
        2 * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
      rw [div_le_iff₀ hsqrtN_pos]
      have hsq : Real.sqrt (Real.log ((N : ℝ) + 2)) * Real.sqrt (Real.log ((N : ℝ) + 2)) =
          Real.log ((N : ℝ) + 2) := Real.mul_self_sqrt (by linarith)
      linarith
    calc ∫ t in (-a)..a, kspKernelMaj (T := T) N (t : AddCircle T)
        ≤ (T / ((N : ℝ) + 1)) * (4 * ((N : ℝ) + 2) / Real.sqrt (Real.log ((N : ℝ) + 2))) := hle
      _ = 4 * T * (((N : ℝ) + 2) / ((N : ℝ) + 1)) * (1 / Real.sqrt (Real.log ((N : ℝ) + 2))) := by
            ring
      _ ≤ 4 * T * 2 * (2 * Real.sqrt (Real.log ((N : ℝ) + 2))) := by gcongr
      _ = 16 * T * Real.sqrt (Real.log ((N : ℝ) + 2)) := by ring
  have htail :
      ∫ t in a..(T / 2), kspKernelMaj (T := T) N (t : AddCircle T) ≤
        72 * T * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
    let F' : ℝ → ℝ := fun r ↦
      T / (2 * r * (T + 4 * r) * Real.sqrt (Real.log (T / (2 * r) + 2)))
    have hF'_int : IntervalIntegrable F' volume a (T / 2) :=
      (continuousOn_ksp_antideriv_deriv hT_pos ha_pos ha_le).intervalIntegrable
    have hpt : ∀ r ∈ Set.Icc a (T / 2),
        kspKernelMaj (T := T) N (r : AddCircle T) ≤ 36 * T * F' r := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr.1
      have hmaj := kspKernelMaj_coe_le_tail (T := T) N hr_pos.ne'
        (abs_le.mpr ⟨by linarith, hr.2⟩)
      rw [abs_of_pos hr_pos] at hmaj
      have hlogr : 0 < Real.sqrt (Real.log (T / (2 * r) + 2)) :=
        Real.sqrt_pos.mpr (Real.log_pos (by linarith [div_pos hT_pos (mul_pos two_pos hr_pos)]))
      have hden_le : 2 * r * (T + 4 * r) ≤ 6 * T * r := by nlinarith [hr.2]
      have hstep : 1 / (r * Real.sqrt (Real.log (T / (2 * r) + 2))) ≤ 6 * F' r := by
        dsimp only [F']
        rw [show 6 * (T / (2 * r * (T + 4 * r) * Real.sqrt (Real.log (T / (2 * r) + 2)))) =
            (6 * T) / (2 * r * (T + 4 * r) * Real.sqrt (Real.log (T / (2 * r) + 2))) by ring,
          div_le_div_iff₀ (mul_pos hr_pos hlogr) (by positivity)]
        calc 1 * (2 * r * (T + 4 * r) * Real.sqrt (Real.log (T / (2 * r) + 2)))
            = (2 * r * (T + 4 * r)) * Real.sqrt (Real.log (T / (2 * r) + 2)) := by ring
          _ ≤ (6 * T * r) * Real.sqrt (Real.log (T / (2 * r) + 2)) := by gcongr
          _ = 6 * T * (r * Real.sqrt (Real.log (T / (2 * r) + 2))) := by ring
      calc kspKernelMaj (T := T) N (r : AddCircle T)
          ≤ 6 * T * (1 / (r * Real.sqrt (Real.log (T / (2 * r) + 2)))) := hmaj.trans_eq (by ring)
        _ ≤ 6 * T * (6 * F' r) := by gcongr
        _ = 36 * T * F' r := by ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ by
      rw [Set.uIcc_of_le ha_le] at hr
      exact hasDerivAt_neg_sqrt_log_inv hT_pos (lt_of_lt_of_le ha_pos hr.1)) hF'_int
    have hlog3 : Real.log ((N : ℝ) + 3) ≤ 2 * Real.log ((N : ℝ) + 2) := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h1 := Real.log_le_log (by linarith) (show (N : ℝ) + 3 ≤ 2 * ((N : ℝ) + 2) by linarith)
      rw [Real.log_mul two_ne_zero (by linarith)] at h1
      have h2 := Real.log_le_log zero_lt_two (show (2 : ℝ) ≤ (N : ℝ) + 2 by linarith)
      linarith
    have hsqrt3 : Real.sqrt (Real.log ((N : ℝ) + 3)) ≤ 2 * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
      have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
      calc Real.sqrt (Real.log ((N : ℝ) + 3))
          ≤ Real.sqrt (2 * Real.log ((N : ℝ) + 2)) := Real.sqrt_le_sqrt hlog3
        _ ≤ Real.sqrt (4 * Real.log ((N : ℝ) + 2)) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]
    calc ∫ r in a..(T / 2), kspKernelMaj (T := T) N (r : AddCircle T)
        ≤ ∫ r in a..(T / 2), 36 * T * F' r :=
            intervalIntegral.integral_mono_on ha_le hint3 (hF'_int.const_mul (36 * T)) hpt
      _ = 36 * T * ∫ r in a..(T / 2), F' r := intervalIntegral.integral_const_mul _ _
      _ = 36 * T * (Real.sqrt (Real.log ((N : ℝ) + 3)) -
            Real.sqrt (Real.log (T / (2 * (T / 2)) + 2))) := by
            rw [hftc, show T / (2 * a) + 2 = (N : ℝ) + 3 by dsimp only [a]; field_simp; ring]; ring
      _ ≤ 36 * T * Real.sqrt (Real.log ((N : ℝ) + 3)) := by
            have : 0 ≤ Real.sqrt (Real.log (T / (2 * (T / 2)) + 2)) := Real.sqrt_nonneg _; nlinarith
      _ ≤ 36 * T * (2 * Real.sqrt (Real.log ((N : ℝ) + 2))) := by gcongr
      _ = 72 * T * Real.sqrt (Real.log ((N : ℝ) + 2)) := by ring
  have hfull :
      ∫ t in (-T / 2)..(T / 2), kspKernelMaj (T := T) N (t : AddCircle T) ≤
        160 * T * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
    rw [hsplit, hsymm]; linarith
  calc T⁻¹ * ∫ t in (-T / 2)..(T / 2), kspKernelMaj (T := T) N (t : AddCircle T)
      ≤ T⁻¹ * (160 * T * Real.sqrt (Real.log ((N : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hfull (inv_nonneg.mpr hT_pos.le)
    _ = 160 * Real.sqrt (Real.log ((N : ℝ) + 2)) := by field_simp [hT_pos.ne']

end DirichletKernelBounds

/-! ### 2. Multidimensional Kolmogorov–Seliverstov–Plessner Maximal Inequality -/

section MultidimKSP

/-- Finite rectangular multi-index box `∏ j, [0, M j]` in `ι → ℕ`. -/
def rectNatBox {ι : Type*} [Fintype ι] (M : ι → ℕ) : Finset (ι → ℕ) := by
  classical
  exact Fintype.piFinset fun j ↦ Finset.Iic (M j)

/-- Definitional characterization of `AddCircle.rectNatBox`. -/
theorem rectNatBox_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ℕ) :
    rectNatBox M = Fintype.piFinset fun j ↦ Finset.Iic (M j) := by
  classical
  ext n; simp [rectNatBox, Fintype.mem_piFinset]

/-- Coordinatewise membership criterion for `AddCircle.rectNatBox`. -/
@[simp, grind =] theorem mem_rectNatBox_iff {ι : Type*} [Fintype ι] (M : ι → ℕ) (n : ι → ℕ) :
    n ∈ rectNatBox M ↔ ∀ j : ι, n j ≤ M j := by
  classical
  simp [rectNatBox, Fintype.mem_piFinset]

/-- Every `AddCircle.rectNatBox M` is nonempty (containing `0`). -/
@[simp] theorem rectNatBox_nonempty {ι : Type*} [Fintype ι] (M : ι → ℕ) :
    (rectNatBox M).Nonempty :=
  ⟨0, (mem_rectNatBox_iff M 0).mpr fun _ ↦ Nat.zero_le _⟩

private def kspWeight {ι : Type*} [Fintype ι] (n : ι → ℕ) : ℝ :=
  ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))

private lemma kspWeight_pos {ι : Type*} [Fintype ι] (n : ι → ℕ) : 0 < kspWeight n :=
  Finset.prod_pos fun j _ ↦
    Real.sqrt_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n j)]))

private def listArgmax {α X : Type*} (g : α → X → ℝ) : α → List α → X → α
  | best, [], _ => best
  | best, a :: as, x =>
      let rest := listArgmax g best as x
      if g a x ≤ g rest x then rest else a

private lemma listArgmax_mem {α X : Type*} (g : α → X → ℝ) {S : Finset α}
    (best : α) (hbest : best ∈ S) (as : List α) (has : ∀ a ∈ as, a ∈ S) (x : X) :
    listArgmax g best as x ∈ S := by
  induction as with
  | nil => exact hbest
  | cons a as ih =>
      dsimp only [listArgmax]
      split_ifs
      · exact ih (fun b hb ↦ has b (List.mem_cons_of_mem a hb))
      · exact has a List.mem_cons_self

private lemma le_listArgmax {α X : Type*} (g : α → X → ℝ) (best : α) (as : List α) (x : X) :
    g best x ≤ g (listArgmax g best as x) x ∧ ∀ a ∈ as, g a x ≤ g (listArgmax g best as x) x := by
  induction as with
  | nil => exact ⟨le_rfl, fun _ ha ↦ absurd ha List.not_mem_nil⟩
  | cons a as ih =>
      dsimp only [listArgmax]
      split_ifs with h
      · exact ⟨ih.1, fun b hb ↦ (List.mem_cons.mp hb).elim (fun h_eq ↦ h_eq ▸ h) (ih.2 b)⟩
      · have hlt : g (listArgmax g best as x) x ≤ g a x := (not_le.mp h).le
        exact ⟨ih.1.trans hlt, fun b hb ↦
          (List.mem_cons.mp hb).elim (fun h_eq ↦ h_eq ▸ le_rfl) fun hb' ↦ (ih.2 b hb').trans hlt⟩

private lemma listArgmax_measurable {α X : Type*} [MeasurableSpace X]
    (g : α → X → ℝ) (hg : ∀ a, Measurable (g a)) (best : α) (as : List α) :
    Measurable (fun x ↦ g (listArgmax g best as x) x) ∧
      ∀ n : α, MeasurableSet {x | listArgmax g best as x = n} := by
  induction as with
  | nil =>
      refine ⟨hg best, fun n ↦ ?_⟩
      by_cases h : best = n <;> simp [listArgmax, h]
  | cons a as ih =>
      let rest : X → α := listArgmax g best as
      let s : Set X := {x | g a x ≤ g (rest x) x}
      have hs : MeasurableSet s := measurableSet_le (hg a) ih.1
      have h_eval :
          (fun x ↦ g (listArgmax g best (a :: as) x) x) =
            fun x ↦ if x ∈ s then g (rest x) x else g a x := by
        ext x; change g (if g a x ≤ g (rest x) x then rest x else a) x = _
        by_cases h : g a x ≤ g (rest x) x <;> simp [s, h]
      refine ⟨h_eval ▸ Measurable.ite hs ih.1 (hg a), fun n ↦ ?_⟩
      have h_eq : {x | listArgmax g best (a :: as) x = n} =
          (s ∩ {x | rest x = n}) ∪ (sᶜ ∩ {x | a = n}) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, s,
          listArgmax, rest]
        split_ifs with h <;> simp [h]
      rw [h_eq]
      have ha_n : MeasurableSet {x : X | a = n} := by by_cases h : a = n <;> simp [h]
      exact (hs.inter (ih.2 n)).union (hs.compl.inter ha_n)

private lemma sq_integral_mul_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  have hu2 : Integrable (fun x ↦ u x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hu.integrable_norm_pow (by norm_num)
  have hv2 : Integrable (fun x ↦ v x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hv.integrable_norm_pow (by norm_num)
  have huv : Integrable (fun x ↦ u x * v x) μ := hu.integrable_mul hv
  have hquad (t : ℝ) : 0 ≤ (∫ x, v x ^ 2 ∂μ) * t ^ 2 - 2 * (∫ x, u x * v x ∂μ) * t +
      (∫ x, u x ^ 2 ∂μ) := by
    have h0 : 0 ≤ ∫ x, (u x - t * v x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (u x - t * v x) ^ 2) =
        fun x ↦ (t ^ 2 * v x ^ 2 - 2 * t * (u x * v x)) + u x ^ 2 := funext fun x ↦ by ring
    have heq0 : ∫ x, (t ^ 2 * v x ^ 2 - 2 * t * (u x * v x)) + u x ^ 2 ∂μ =
        t ^ 2 * ∫ x, v x ^ 2 ∂μ - 2 * t * ∫ x, u x * v x ∂μ + ∫ x, u x ^ 2 ∂μ := by
      have h12 : Integrable (fun x ↦ t ^ 2 * v x ^ 2 - 2 * t * (u x * v x)) μ :=
        (hv2.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))
      rw [integral_add h12 hu2,
        integral_sub (hv2.const_mul (t ^ 2)) (huv.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [hexp, heq0] at h0; linarith
  set A : ℝ := ∫ x, v x ^ 2 ∂μ
  set B : ℝ := ∫ x, u x * v x ∂μ
  set C : ℝ := ∫ x, u x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad ((C + 1) / (2 * B))
      rw [← hA0, zero_mul, zero_sub] at h1
      have hmul : -2 * B * ((C + 1) / (2 * B)) = -(C + 1) := by field_simp [hne]
      linarith
    rw [hB0, zero_pow two_ne_zero]
    exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hA
  · have hthis := hquad (B / A)
    have hmul : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hmul, sub_nonneg, div_le_iff₀ hA_pos] at hthis
    linarith [mul_comm C A]

private lemma integrable_prob_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : StronglyMeasurable g) (B : ℝ)
    (hB : ∀ x, 0 ≤ g x ∧ g x ≤ B) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hB x).1]; exact (hB x).2)

private lemma norm_integral_le_prob_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) : ‖∫ x, g x ∂μ‖ ≤ B :=
  (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B)
      (ae_of_all _ hB)).trans_eq (by simp)

private lemma ksp_ttstar_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f h : X → ℂ} {K : X → X → ℂ} {L : X → X → ℝ} {R : ℝ}
    (hf : MemLp f 2 μ) (hh_sm : StronglyMeasurable h) (hh_bdd : ∃ Bh, ∀ x, ‖h x‖ ≤ Bh)
    (hK_sm : StronglyMeasurable (Function.uncurry K))
    (hK_bdd : ∃ BK, ∀ x y, ‖K x y‖ ≤ BK)
    (hh_eq : ∀ x, h x = ∫ y, K x y * f y ∂μ)
    (hL_eq : ∀ x z, ‖∫ y, K x y * starRingEnd ℂ (K z y) ∂μ‖ = L x z)
    (hL_symm : ∀ x z, L x z = L z x)
    (hL_row : ∀ x, ∫ z, L x z ∂μ ≤ R) (hR_nonneg : 0 ≤ R) :
    ∫ x, ‖h x‖ ^ 2 ∂μ ≤ R * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  obtain ⟨Bh, hBh⟩ := hh_bdd; obtain ⟨BK, hBK⟩ := hK_bdd
  let Bh0 : ℝ := max Bh 0; let BK0 : ℝ := max BK 0
  have hh_bdd0 (x : X) : ‖h x‖ ≤ Bh0 := (hBh x).trans (le_max_left _ _)
  have hK_bdd0 (x y : X) : ‖K x y‖ ≤ BK0 := (hBK x y).trans (le_max_left _ _)
  have hBh0 : 0 ≤ Bh0 := le_max_right _ _
  have hBK0 : 0 ≤ BK0 := le_max_right _ _
  let I : ℝ := ∫ x, ‖h x‖ ^ 2 ∂μ
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hh_sq_int_r : Integrable (fun x ↦ ‖h x‖ ^ 2) μ :=
    integrable_prob_of_le (hh_sm.norm.pow 2) (Bh0 ^ 2) fun x ↦
      ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hh_bdd0 x) 2⟩
  have hI_complex : ((I : ℝ) : ℂ) = ∫ x, starRingEnd ℂ (h x) * h x ∂μ := by
    rw [show (fun x ↦ starRingEnd ℂ (h x) * h x) = fun x ↦ ((‖h x‖ ^ 2 : ℝ) : ℂ) from
      funext fun x ↦ by rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]]
    exact (Complex.ofRealCLM.integral_comp_comm hh_sq_int_r).symm
  have hconjK_sm : StronglyMeasurable (fun p : X × X ↦ starRingEnd ℂ (h p.1) * K p.1 p.2) :=
    ((Complex.conjCLE.continuous.comp_stronglyMeasurable hh_sm).comp_measurable
      measurable_fst).mul hK_sm
  have hI_swap : ((I : ℝ) : ℂ) = ∫ y, (∫ x, starRingEnd ℂ (h x) * K x y ∂μ) * f y ∂μ := by
    have hint_prod :
        Integrable (Function.uncurry fun x y ↦ starRingEnd ℂ (h x) * (K x y * f y))
          (μ.prod μ) := by
      rw [show (Function.uncurry fun x y ↦ starRingEnd ℂ (h x) * (K x y * f y)) =
          fun p : X × X ↦ (starRingEnd ℂ (h p.1) * K p.1 p.2) • f p.2 from
        funext fun ⟨x, y⟩ ↦ by simp only [Function.uncurry_apply_pair, smul_eq_mul, mul_assoc]]
      exact (MeasureTheory.Integrable.comp_snd (hf.integrable one_le_two) μ).bdd_mul
        (c := Bh0 * BK0) hconjK_sm.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hh_bdd0 x) (hK_bdd0 x y) (norm_nonneg _) hBh0)
    calc ((I : ℝ) : ℂ)
        = ∫ x, starRingEnd ℂ (h x) * ∫ y, K x y * f y ∂μ ∂μ := by
            rw [hI_complex]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← hh_eq x])
      _ = ∫ x, ∫ y, starRingEnd ℂ (h x) * (K x y * f y) ∂μ ∂μ :=
            integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [integral_const_mul])
      _ = ∫ y, ∫ x, starRingEnd ℂ (h x) * (K x y * f y) ∂μ ∂μ :=
            MeasureTheory.integral_integral_swap hint_prod
      _ = ∫ y, (∫ x, starRingEnd ℂ (h x) * K x y ∂μ) * f y ∂μ :=
            integral_congr_ae (ae_of_all _ fun y ↦ by
              dsimp only; simp_rw [← mul_assoc, integral_mul_const])
  let Z : X → ℂ := fun y ↦ ∫ x, starRingEnd ℂ (h x) * K x y ∂μ
  have hZ_sm : StronglyMeasurable Z := hconjK_sm.integral_prod_left
  have hZ_bdd (y : X) : ‖Z y‖ ≤ Bh0 * BK0 :=
    norm_integral_le_prob_const (Bh0 * BK0) fun x ↦ by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hh_bdd0 x) (hK_bdd0 x y) (norm_nonneg _) hBh0
  have hI_cs : I ^ 2 ≤ (∫ y, ‖Z y‖ ^ 2 ∂μ) * ∫ y, ‖f y‖ ^ 2 ∂μ := by
    have hI_le : I ≤ ∫ y, ‖Z y‖ * ‖f y‖ ∂μ := by
      rw [show I = ‖((I : ℝ) : ℂ)‖ by rw [Complex.norm_real, Real.norm_of_nonneg hI_nonneg],
        hI_swap]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [Z]; rw [norm_mul]))
    have hZ_mem : MemLp (fun y ↦ ‖Z y‖) 2 μ :=
      MemLp.of_bound hZ_sm.norm.aestronglyMeasurable (Bh0 * BK0) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hZ_bdd y)
    exact (pow_le_pow_left₀ hI_nonneg hI_le 2).trans (sq_integral_mul_le_integral_sq hZ_mem hf.norm)
  let J : ℝ := ∫ y, ‖Z y‖ ^ 2 ∂μ
  have hJ_nonneg : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  have hJ_complex : ((J : ℝ) : ℂ) = ∫ y, Z y * starRingEnd ℂ (Z y) ∂μ := by
    have hJ_int : Integrable (fun y ↦ ‖Z y‖ ^ 2) μ :=
      integrable_prob_of_le (hZ_sm.norm.pow 2) ((Bh0 * BK0) ^ 2) fun y ↦
        ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hZ_bdd y) 2⟩
    rw [show (fun y ↦ Z y * starRingEnd ℂ (Z y)) = fun y ↦ ((‖Z y‖ ^ 2 : ℝ) : ℂ) from
      funext fun y ↦ by rw [Complex.mul_conj', Complex.ofReal_pow]]
    exact (Complex.ofRealCLM.integral_comp_comm hJ_int).symm
  let F : X → X → X → ℂ := fun y x z ↦
    (starRingEnd ℂ (h x) * h z) * (K x y * starRingEnd ℂ (K z y))
  have hF_bdd (y x z : X) : ‖F y x z‖ ≤ Bh0 ^ 2 * BK0 ^ 2 := by
    dsimp only [F]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    exact mul_le_mul (by rw [sq]; exact mul_le_mul (hh_bdd0 x) (hh_bdd0 z) (norm_nonneg _) hBh0)
      (by rw [sq]; exact mul_le_mul (hK_bdd0 x y) (hK_bdd0 z y) (norm_nonneg _) hBK0)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg Bh0)
  have hF_sm : StronglyMeasurable (fun q : X × X × X ↦ F q.1 q.2.1 q.2.2) :=
    (((Complex.conjCLE.continuous.comp_stronglyMeasurable hh_sm).comp_measurable
        (measurable_fst.comp measurable_snd)).mul
      (hh_sm.comp_measurable (measurable_snd.comp measurable_snd))).mul
      ((hK_sm.comp_measurable (Measurable.prodMk (measurable_fst.comp measurable_snd)
          measurable_fst)).mul
        ((Complex.conjCLE.continuous.comp_stronglyMeasurable hK_sm).comp_measurable
          (Measurable.prodMk (measurable_snd.comp measurable_snd) measurable_fst)))
  have hZ_prod (y : X) : Z y * starRingEnd ℂ (Z y) = ∫ x, ∫ z, F y x z ∂μ ∂μ := by
    have hconj : starRingEnd ℂ (Z y) = ∫ z, h z * starRingEnd ℂ (K z y) ∂μ := by
      dsimp only [Z]; rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [map_mul])
    calc Z y * starRingEnd ℂ (Z y)
        = ∫ x, (starRingEnd ℂ (h x) * K x y) * starRingEnd ℂ (Z y) ∂μ := by
            rw [integral_mul_const]
      _ = ∫ x, ∫ z, (starRingEnd ℂ (h x) * K x y) * (h z * starRingEnd ℂ (K z y)) ∂μ ∂μ :=
            integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hconj, ← integral_const_mul])
      _ = ∫ x, ∫ z, F y x z ∂μ ∂μ := integral_congr_ae (ae_of_all _ fun x ↦
            integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [F]; ring))
  have hJ_swap :
      ((J : ℝ) : ℂ) =
        ∫ x, ∫ z, (starRingEnd ℂ (h x) * h z) * ∫ y, K x y * starRingEnd ℂ (K z y) ∂μ ∂μ ∂μ := by
    have hF_yxz : StronglyMeasurable (fun q : (X × X) × X ↦ F q.1.1 q.1.2 q.2) :=
      hF_sm.comp_measurable (Measurable.prodMk (measurable_fst.comp measurable_fst)
        (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd))
    have hF₁_int : Integrable (Function.uncurry fun y x ↦ ∫ z, F y x z ∂μ) (μ.prod μ) :=
      Integrable.of_bound hF_yxz.integral_prod_right'.aestronglyMeasurable
        (Bh0 ^ 2 * BK0 ^ 2) (ae_of_all _ fun ⟨y, x⟩ ↦
          norm_integral_le_prob_const (Bh0 ^ 2 * BK0 ^ 2) (hF_bdd y x))
    have hF_yz_int (x : X) : Integrable (Function.uncurry fun y z ↦ F y x z) (μ.prod μ) :=
      Integrable.of_bound (hF_sm.comp_measurable (Measurable.prodMk measurable_fst
        (Measurable.prodMk measurable_const measurable_snd))).aestronglyMeasurable
        (Bh0 ^ 2 * BK0 ^ 2) (ae_of_all _ fun ⟨y, z⟩ ↦ hF_bdd y x z)
    calc ((J : ℝ) : ℂ)
        = ∫ y, ∫ x, ∫ z, F y x z ∂μ ∂μ ∂μ := by
            rw [hJ_complex]; exact integral_congr_ae (ae_of_all _ hZ_prod)
      _ = ∫ x, ∫ y, ∫ z, F y x z ∂μ ∂μ ∂μ := MeasureTheory.integral_integral_swap hF₁_int
      _ = ∫ x, ∫ z, ∫ y, F y x z ∂μ ∂μ ∂μ := integral_congr_ae (ae_of_all _ fun x ↦
            MeasureTheory.integral_integral_swap (hF_yz_int x))
      _ = ∫ x, ∫ z, (starRingEnd ℂ (h x) * h z) *
            ∫ y, K x y * starRingEnd ℂ (K z y) ∂μ ∂μ ∂μ := integral_congr_ae (ae_of_all _ fun x ↦
              integral_congr_ae (ae_of_all _ fun z ↦ by simp_rw [F, integral_const_mul]))
  have hL_nonneg (x z : X) : 0 ≤ L x z := by rw [← hL_eq x z]; exact norm_nonneg _
  have hL_bdd (x z : X) : L x z ≤ BK0 ^ 2 := by
    rw [← hL_eq x z]
    exact norm_integral_le_prob_const (BK0 ^ 2) fun y ↦ by
      rw [norm_mul, Complex.norm_conj, sq]
      exact mul_le_mul (hK_bdd0 x y) (hK_bdd0 z y) (norm_nonneg _) hBK0
  have hL_sm : StronglyMeasurable (Function.uncurry L) := by
    rw [show Function.uncurry L = fun p : X × X ↦ ‖∫ y, K p.1 y * starRingEnd ℂ (K p.2 y) ∂μ‖ from
      funext fun ⟨x, z⟩ ↦ (hL_eq x z).symm]
    have hK2 : StronglyMeasurable
        (fun q : (X × X) × X ↦ K q.1.1 q.2 * starRingEnd ℂ (K q.1.2 q.2)) :=
      (hK_sm.comp_measurable
        (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd)).mul
        ((Complex.conjCLE.continuous.comp_stronglyMeasurable hK_sm).comp_measurable
          (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd))
    exact hK2.integral_prod_right'.norm
  have hL_prod_bdd (x z : X) (hx : ‖h x‖ ≤ Bh0) (hz : ‖h z‖ ≤ Bh0) :
      0 ≤ ‖h x‖ * ‖h z‖ * L x z ∧ ‖h x‖ * ‖h z‖ * L x z ≤ Bh0 ^ 2 * BK0 ^ 2 :=
    ⟨mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hL_nonneg x z),
      mul_le_mul (by rw [sq]; exact mul_le_mul hx hz (norm_nonneg _) hBh0)
        (hL_bdd x z) (hL_nonneg x z) (sq_nonneg Bh0)⟩
  have hprod_int : Integrable (Function.uncurry fun x z ↦ ‖h x‖ ^ 2 * L x z) (μ.prod μ) :=
    integrable_prob_of_le (((hh_sm.norm.pow 2).comp_measurable measurable_fst).mul hL_sm)
      (Bh0 ^ 2 * BK0 ^ 2) fun ⟨x, z⟩ ↦ ⟨mul_nonneg (sq_nonneg _) (hL_nonneg x z),
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hh_bdd0 x) 2)
          (hL_bdd x z) (hL_nonneg x z) (sq_nonneg Bh0)⟩
  have hprod_int_symm : Integrable (Function.uncurry fun x z ↦ ‖h z‖ ^ 2 * L x z) (μ.prod μ) :=
    integrable_prob_of_le (((hh_sm.norm.pow 2).comp_measurable measurable_snd).mul hL_sm)
      (Bh0 ^ 2 * BK0 ^ 2) fun ⟨x, z⟩ ↦ ⟨mul_nonneg (sq_nonneg _) (hL_nonneg x z),
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hh_bdd0 z) 2)
          (hL_bdd x z) (hL_nonneg x z) (sq_nonneg Bh0)⟩
  have hJ_le_I : J ≤ R * I := by
    have hinner_int : Integrable (fun x ↦ ∫ z, ‖h x‖ * ‖h z‖ * L x z ∂μ) μ := by
      have hsm : StronglyMeasurable (Function.uncurry fun x z ↦ ‖h x‖ * ‖h z‖ * L x z) :=
        (((hh_sm.norm.comp_measurable measurable_fst).mul
          (hh_sm.norm.comp_measurable measurable_snd)).mul hL_sm)
      refine integrable_prob_of_le hsm.integral_prod_right (Bh0 ^ 2 * BK0 ^ 2) fun x ↦
        ⟨integral_nonneg fun z ↦ (hL_prod_bdd x z (hh_bdd0 x) (hh_bdd0 z)).1, ?_⟩
      exact (integral_mono_of_nonneg
        (ae_of_all _ fun z ↦ (hL_prod_bdd x z (hh_bdd0 x) (hh_bdd0 z)).1) (integrable_const _)
        (ae_of_all _ fun z ↦ (hL_prod_bdd x z (hh_bdd0 x) (hh_bdd0 z)).2)).trans_eq (by simp)
    have h1 : J ≤ ∫ x, ∫ z, ‖h x‖ * ‖h z‖ * L x z ∂μ ∂μ := by
      rw [show J = ‖((J : ℝ) : ℂ)‖ by rw [Complex.norm_real, Real.norm_of_nonneg hJ_nonneg],
        hJ_swap]
      exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) hinner_int
        (ae_of_all _ fun x ↦ (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun z ↦ by
            dsimp only; rw [norm_mul, norm_mul, Complex.norm_conj, hL_eq x z]))))
    have h2 : ∫ x, ∫ z, ‖h x‖ * ‖h z‖ * L x z ∂μ ∂μ ≤
        (1 / 2 : ℝ) * (∫ x, ∫ z, ‖h x‖ ^ 2 * L x z ∂μ ∂μ) +
          (1 / 2 : ℝ) * (∫ x, ∫ z, ‖h z‖ ^ 2 * L x z ∂μ ∂μ) := by
      have h_int1 := hprod_int.integral_prod_left; have h_int2 := hprod_int_symm.integral_prod_left
      rw [show (1 / 2 : ℝ) * (∫ x, ∫ z, ‖h x‖ ^ 2 * L x z ∂μ ∂μ) +
            (1 / 2 : ℝ) * (∫ x, ∫ z, ‖h z‖ ^ 2 * L x z ∂μ ∂μ) =
          ∫ x, (1 / 2 : ℝ) * (∫ z, ‖h x‖ ^ 2 * L x z ∂μ) +
            (1 / 2 : ℝ) * (∫ z, ‖h z‖ ^ 2 * L x z ∂μ) ∂μ by
        rw [← integral_const_mul, ← integral_const_mul]
        exact (integral_add (h_int1.const_mul _) (h_int2.const_mul _)).symm]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun x ↦ integral_nonneg fun z ↦ (hL_prod_bdd x z (hh_bdd0 x) (hh_bdd0 z)).1)
        ((h_int1.const_mul _).add (h_int2.const_mul _)) (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hx1 : Integrable (fun z ↦ ‖h x‖ ^ 2 * L x z) μ :=
        integrable_prob_of_le ((hL_sm.comp_measurable
          (Measurable.prodMk measurable_const measurable_id)).const_mul _) (Bh0 ^ 2 * BK0 ^ 2)
          fun z ↦ ⟨mul_nonneg (sq_nonneg _) (hL_nonneg x z),
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hh_bdd0 x) 2)
              (hL_bdd x z) (hL_nonneg x z) (sq_nonneg Bh0)⟩
      have hx2 : Integrable (fun z ↦ ‖h z‖ ^ 2 * L x z) μ :=
        integrable_prob_of_le ((hh_sm.norm.pow 2).mul (hL_sm.comp_measurable
          (Measurable.prodMk measurable_const measurable_id))) (Bh0 ^ 2 * BK0 ^ 2)
          fun z ↦ ⟨mul_nonneg (sq_nonneg _) (hL_nonneg x z),
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hh_bdd0 z) 2)
              (hL_bdd x z) (hL_nonneg x z) (sq_nonneg Bh0)⟩
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hx1.const_mul _) (hx2.const_mul _)]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun z ↦ (hL_prod_bdd x z (hh_bdd0 x) (hh_bdd0 z)).1)
        ((hx1.const_mul _).add (hx2.const_mul _)) (ae_of_all _ fun z ↦ ?_)
      have hcs := two_mul_le_add_sq ‖h x‖ ‖h z‖
      nlinarith [hL_nonneg x z]
    have hswap_symm :
        ∫ x, ∫ z, ‖h z‖ ^ 2 * L x z ∂μ ∂μ = ∫ x, ∫ z, ‖h x‖ ^ 2 * L x z ∂μ ∂μ := by
      rw [MeasureTheory.integral_integral_swap hprod_int_symm]
      exact integral_congr_ae (ae_of_all _ fun z ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [hL_symm x z]))
    have hdiag : ∫ x, ∫ z, ‖h x‖ ^ 2 * L x z ∂μ ∂μ ≤ R * I := by
      rw [show (fun x ↦ ∫ z, ‖h x‖ ^ 2 * L x z ∂μ) = fun x ↦ ‖h x‖ ^ 2 * ∫ z, L x z ∂μ from
        funext fun x ↦ integral_const_mul _ _, ← integral_const_mul]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ hL_nonneg _ _))
        (hh_sq_int_r.const_mul R) (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [mul_comm R]
      exact mul_le_mul_of_nonneg_left (hL_row x) (sq_nonneg _)
    rw [hswap_symm] at h2
    linarith [h1.trans h2]
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hI_pos
  · change I ≤ R * ∫ x, ‖f x‖ ^ 2 ∂μ
    rw [← hI0]; exact mul_nonneg hR_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hI2 : I ^ 2 ≤ (R * I) * ∫ y, ‖f y‖ ^ 2 ∂μ :=
      hI_cs.trans (mul_le_mul_of_nonneg_right hJ_le_I (integral_nonneg fun _ ↦ sq_nonneg _))
    exact le_of_mul_le_mul_left (by
      linarith [show I * I = I ^ 2 by ring,
        show I * (R * ∫ y, ‖f y‖ ^ 2 ∂μ) = (R * I) * ∫ y, ‖f y‖ ^ 2 ∂μ by ring]) hI_pos

/-- **Multidimensional Kolmogorov–Seliverstov–Plessner $L^2$ maximal inequality** on finite
rectangular boxes `AddCircle.rectNatBox M` in `ι → AddCircle T`. -/
theorem exists_integral_sup_rectPartialSum_div_sqrt_log_sq_le :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι] (M : ι → ℕ)
      (f : (ι → AddCircle T) → ℂ), MemLp f 2 (haarTorus T ι) →
      ∫ x : ι → AddCircle T,
        ((rectNatBox M).sup' (rectNatBox_nonempty M) fun n ↦
          ‖rectPartialSum n f x‖ /
            ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))) ^ 2 ∂(haarTorus T ι) ≤
        (C : ℝ) ^ Fintype.card ι * ∫ x : ι → AddCircle T, ‖f x‖ ^ 2 ∂(haarTorus T ι) := by
  classical
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := integral_ksp_kernel_majorant_le
  let C : ℝ≥0 := max 1 ⟨C₀, hC₀_nonneg⟩
  refine ⟨C, le_max_left _ _, fun {T} hT {ι} _ M f hf ↦ ?_⟩
  let μ : Measure (ι → AddCircle T) := haarTorus T ι
  let g : (ι → ℕ) → (ι → AddCircle T) → ℝ := fun n x ↦ ‖rectPartialSum n f x‖ / kspWeight n
  let N : (ι → AddCircle T) → (ι → ℕ) := listArgmax g 0 (rectNatBox M).toList
  have hN_mem (x : ι → AddCircle T) : N x ∈ rectNatBox M :=
    listArgmax_mem g 0 ((mem_rectNatBox_iff M 0).mpr fun _ ↦ Nat.zero_le _)
      (rectNatBox M).toList (fun _ ha ↦ Finset.mem_toList.mp ha) x
  have hN_max (x : ι → AddCircle T) :
      g (N x) x = (rectNatBox M).sup' (rectNatBox_nonempty M) (fun n ↦ g n x) := by
    refine le_antisymm (Finset.le_sup' (fun n ↦ g n x) (hN_mem x))
      (Finset.sup'_le _ _ fun n hn ↦ ?_)
    exact (le_listArgmax g 0 (rectNatBox M).toList x).2 n (Finset.mem_toList.mpr hn)
  have hN_meas := listArgmax_measurable g
    (fun n ↦ (((continuous_rectPartialSum n f).norm).div_const _).measurable)
    0 (rectNatBox M).toList
  let h : (ι → AddCircle T) → ℂ := fun x ↦
    ((kspWeight (N x) : ℝ) : ℂ)⁻¹ * rectPartialSum (N x) f x
  have hh_norm (x : ι → AddCircle T) :
      ‖h x‖ = (rectNatBox M).sup' (rectNatBox_nonempty M) fun n ↦
        ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)) := by
    dsimp only [h]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (kspWeight_pos (N x)).le,
      inv_mul_eq_div]
    exact hN_max x
  have hh_sum (x : ι → AddCircle T) :
      h x = ∑ n ∈ rectNatBox M,
        {y : ι → AddCircle T | N y = n}.indicator
          (fun y ↦ ((kspWeight n : ℝ) : ℂ)⁻¹ * rectPartialSum n f y) x := by
    rw [Finset.sum_eq_single (N x) (fun n _ hne ↦ Set.indicator_of_notMem hne.symm _)
      (fun hmem ↦ absurd (hN_mem x) hmem)]
    simp [h]
  have hh_sm : StronglyMeasurable h := by
    rw [funext hh_sum]
    exact Finset.stronglyMeasurable_fun_sum _ fun n _ ↦
      (continuous_const.mul (continuous_rectPartialSum n f)).stronglyMeasurable.indicator
        (hN_meas.2 n)
  have hB_n (n : ι → ℕ) : ∃ Bn : ℝ, ∀ x : ι → AddCircle T,
      ‖((kspWeight n : ℝ) : ℂ)⁻¹ * rectPartialSum n f x‖ ≤ Bn :=
    let ⟨Bn, hBn⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_const.mul (continuous_rectPartialSum n f)).continuousOn
    ⟨Bn, fun x ↦ hBn x (Set.mem_univ x)⟩
  choose Bn hBn using hB_n
  have hh_bdd : ∃ Bh : ℝ, ∀ x : ι → AddCircle T, ‖h x‖ ≤ Bh := by
    refine ⟨∑ n ∈ rectNatBox M, max (Bn n) 0, fun x ↦ ?_⟩
    rw [hh_sum x]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    by_cases hx : N x = n
    · rw [Set.indicator_of_mem hx]; exact (hBn n x).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
  let K : (ι → AddCircle T) → (ι → AddCircle T) → ℂ := fun x y ↦
    ((kspWeight (N x) : ℝ) : ℂ)⁻¹ * ∏ j : ι, circleDirichletKernel (N x j) (x j - y j)
  have hK_sm : StronglyMeasurable (Function.uncurry K) := by
    have heq : Function.uncurry K = fun p ↦ ∑ n ∈ rectNatBox M,
        (Prod.fst ⁻¹' {u : ι → AddCircle T | N u = n}).indicator
          (fun p : (ι → AddCircle T) × (ι → AddCircle T) ↦
            ((kspWeight n : ℝ) : ℂ)⁻¹ * ∏ j : ι, circleDirichletKernel (n j) (p.1 j - p.2 j))
          p := by
      ext ⟨x, y⟩
      rw [Finset.sum_eq_single (N x)
        (fun n _ hne ↦ Set.indicator_of_notMem (by simp [hne.symm]) _)
        (fun hmem ↦ absurd (hN_mem x) hmem)]
      simp [K]
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum _ fun n _ ↦ ?_
    have hcont : Continuous fun p : (ι → AddCircle T) × (ι → AddCircle T) ↦
        ((kspWeight n : ℝ) : ℂ)⁻¹ * ∏ j : ι, circleDirichletKernel (n j) (p.1 j - p.2 j) :=
      continuous_const.mul (continuous_finsetProd _ fun j _ ↦
        (continuous_circleDirichletKernel (n j)).comp
          ((continuous_apply j).comp continuous_fst |>.sub
            ((continuous_apply j).comp continuous_snd)))
    exact hcont.stronglyMeasurable.indicator ((hN_meas.2 n).preimage measurable_fst)
  have hK_bdd : ∃ BK : ℝ, ∀ x y : ι → AddCircle T, ‖K x y‖ ≤ BK := by
    refine ⟨(kspWeight (0 : ι → ℕ))⁻¹ * ∏ j : ι, (2 * (M j : ℝ) + 1), fun x y ↦ ?_⟩
    dsimp only [K]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (kspWeight_pos (N x)).le,
      norm_prod]
    have hw0 : kspWeight (0 : ι → ℕ) ≤ kspWeight (N x) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦
        Real.sqrt_le_sqrt (Real.log_le_log (by norm_num)
          (by exact_mod_cast Nat.add_le_add_right (Nat.zero_le (N x j)) 2))
    have hprod_le : ∏ j : ι, ‖circleDirichletKernel (N x j) (x j - y j)‖ ≤
        ∏ j : ι, (2 * (M j : ℝ) + 1) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
        (norm_circleDirichletKernel_le (N x j) (x j - y j)).trans (by
          have hj : (N x j : ℝ) ≤ M j :=
            by exact_mod_cast (mem_rectNatBox_iff M (N x)).mp (hN_mem x) j
          linarith)
    exact mul_le_mul (inv_anti₀ (kspWeight_pos 0) hw0) hprod_le
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (inv_nonneg.mpr (kspWeight_pos 0).le)
  have hh_eq (x : ι → AddCircle T) : h x = ∫ y : ι → AddCircle T, K x y * f y ∂μ := by
    dsimp only [h, K]
    rw [rectPartialSum_eq_integral_prod_dirichlet (N x) (hf.integrable one_le_two) x,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [smul_eq_mul, mul_assoc])
  have hK_orth (x z : ι → AddCircle T) :
      ∫ y : ι → AddCircle T, K x y * starRingEnd ℂ (K z y) ∂μ =
        ((kspWeight (N x) * kspWeight (N z) : ℝ) : ℂ)⁻¹ *
          ∏ j : ι, circleDirichletKernel (min (N x j) (N z j)) (x j - z j) := by
    have hfun (y : ι → AddCircle T) :
        K x y * starRingEnd ℂ (K z y) =
          ((kspWeight (N x) * kspWeight (N z) : ℝ) : ℂ)⁻¹ *
            ∏ j : ι, (circleDirichletKernel (N x j) (x j - y j) *
              starRingEnd ℂ (circleDirichletKernel (N z j) (z j - y j))) := by
      dsimp only [K]
      rw [map_mul, map_inv₀, Complex.conj_ofReal, map_prod, Finset.prod_mul_distrib]
      push_cast; ring
    simp_rw [hfun, integral_const_mul]
    congr 1
    dsimp only [μ]
    rw [haarTorus_def, MeasureTheory.integral_fintype_prod_eq_prod
      (fun j : ι ↦ fun w : AddCircle T ↦
        circleDirichletKernel (N x j) (x j - w) *
          starRingEnd ℂ (circleDirichletKernel (N z j) (z j - w)))]
    exact Finset.prod_congr rfl fun j _ ↦
      integral_circleDirichletKernel_mul_conj (N x j) (N z j) (x j) (z j)
  let L : (ι → AddCircle T) → (ι → AddCircle T) → ℝ := fun x z ↦
    (∏ j : ι, ‖circleDirichletKernel (min (N x j) (N z j)) (x j - z j)‖) /
      (kspWeight (N x) * kspWeight (N z))
  have hL_eq (x z : ι → AddCircle T) :
      ‖∫ y : ι → AddCircle T, K x y * starRingEnd ℂ (K z y) ∂μ‖ = L x z := by
    rw [hK_orth x z, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos (kspWeight_pos (N x)) (kspWeight_pos (N z))).le, norm_prod,
      inv_mul_eq_div]
  have hL_symm (x z : ι → AddCircle T) : L x z = L z x := by
    dsimp only [L]
    have hnum : (∏ j : ι, ‖circleDirichletKernel (min (N x j) (N z j)) (x j - z j)‖) =
        ∏ j : ι, ‖circleDirichletKernel (min (N z j) (N x j)) (z j - x j)‖ :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [min_comm, ← circleDirichletKernel_neg (min (N z j) (N x j)) (x j - z j), neg_sub]
    rw [hnum, mul_comm (kspWeight (N x)) (kspWeight (N z))]
  have hL_row (x : ι → AddCircle T) :
      ∫ z : ι → AddCircle T, L x z ∂μ ≤ (C : ℝ) ^ Fintype.card ι := by
    have hpt (z : ι → AddCircle T) :
        L x z ≤ ∏ j : ι, ((Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
          kspKernelMaj (T := T) (N x j) (x j - z j)) := by
      have hfactor (j : ι) :
          ‖circleDirichletKernel (min (N x j) (N z j)) (x j - z j)‖ /
            (Real.sqrt (Real.log ((N x j : ℝ) + 2)) * Real.sqrt (Real.log ((N z j : ℝ) + 2))) ≤
          (Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
            kspKernelMaj (T := T) (N x j) (x j - z j) := by
        have hpx : 0 < Real.sqrt (Real.log ((N x j : ℝ) + 2)) :=
          Real.sqrt_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (N x j)]))
        have hm_pos : 0 < Real.sqrt (Real.log (((min (N x j) (N z j) : ℕ) : ℝ) + 2)) :=
          Real.sqrt_pos.mpr
            (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (min (N x j) (N z j))]))
        have hqz : Real.sqrt (Real.log (((min (N x j) (N z j) : ℕ) : ℝ) + 2)) ≤
            Real.sqrt (Real.log ((N z j : ℝ) + 2)) := Real.sqrt_le_sqrt (Real.log_le_log
              (by linarith [Nat.cast_nonneg (α := ℝ) (min (N x j) (N z j))])
              (by exact_mod_cast Nat.add_le_add_right (min_le_right (N x j) (N z j)) 2))
        have hmaj : ‖circleDirichletKernel (min (N x j) (N z j)) (x j - z j)‖ /
            Real.sqrt (Real.log (((min (N x j) (N z j) : ℕ) : ℝ) + 2)) ≤
            kspKernelMaj (T := T) (N x j) (x j - z j) := Finset.le_sup' (f := fun m : ℕ ↦
              ‖circleDirichletKernel m (x j - z j)‖ / Real.sqrt (Real.log ((m : ℝ) + 2)))
              (Finset.mem_Iic.mpr (min_le_left (N x j) (N z j)))
        calc ‖circleDirichletKernel (min (N x j) (N z j)) (x j - z j)‖ /
              (Real.sqrt (Real.log ((N x j : ℝ) + 2)) * Real.sqrt (Real.log ((N z j : ℝ) + 2)))
            ≤ ‖circleDirichletKernel (min (N x j) (N z j)) (x j - z j)‖ /
                (Real.sqrt (Real.log ((N x j : ℝ) + 2)) *
                  Real.sqrt (Real.log (((min (N x j) (N z j) : ℕ) : ℝ) + 2))) :=
                div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hpx hm_pos)
                  (mul_le_mul_of_nonneg_left hqz hpx.le)
          _ = (Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
                (‖circleDirichletKernel (min (N x j) (N z j)) (x j - z j)‖ /
                  Real.sqrt (Real.log (((min (N x j) (N z j) : ℕ) : ℝ) + 2))) := by ring
          _ ≤ (Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
                kspKernelMaj (T := T) (N x j) (x j - z j) :=
                mul_le_mul_of_nonneg_left hmaj (inv_nonneg.mpr hpx.le)
      dsimp only [L, kspWeight]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hfactor j
    have hintL : Integrable (fun z : ι → AddCircle T ↦ L x z) μ := by
      rw [show (fun z : ι → AddCircle T ↦ L x z) =
          fun z ↦ ‖∫ y : ι → AddCircle T, K x y * starRingEnd ℂ (K z y) ∂μ‖ from
        funext fun z ↦ (hL_eq x z).symm]
      obtain ⟨BK, hBK⟩ := hK_bdd
      have hK2 : StronglyMeasurable (fun q : (ι → AddCircle T) × (ι → AddCircle T) ↦
          K x q.2 * starRingEnd ℂ (K q.1 q.2)) :=
        ((hK_sm.comp_measurable (Measurable.prodMk measurable_const measurable_snd)).mul
          ((Complex.conjCLE.continuous.comp_stronglyMeasurable hK_sm).comp_measurable
            (Measurable.prodMk measurable_fst measurable_snd)))
      exact integrable_prob_of_le hK2.integral_prod_right'.norm ((max BK 0) ^ 2) fun z ↦
        ⟨norm_nonneg _, norm_integral_le_prob_const ((max BK 0) ^ 2) fun y ↦ by
          rw [norm_mul, Complex.norm_conj, sq]
          exact mul_le_mul ((hBK x y).trans (le_max_left _ _))
            ((hBK z y).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)⟩
    have hint_prod : Integrable (fun z : ι → AddCircle T ↦
        ∏ j : ι, ((Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
          kspKernelMaj (T := T) (N x j) (x j - z j))) μ :=
      (continuous_finsetProd _ fun j _ ↦ continuous_const.mul ((continuous_kspKernelMaj
        (N x j)).comp (continuous_const.sub (continuous_apply j)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hfact :
        ∫ z : ι → AddCircle T, ∏ j : ι, ((Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
            kspKernelMaj (T := T) (N x j) (x j - z j)) ∂μ =
          ∏ j : ι, ((Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
            ∫ w : AddCircle T, kspKernelMaj (T := T) (N x j) (x j - w) ∂haarAddCircle) := by
      dsimp only [μ]
      rw [haarTorus_def, MeasureTheory.integral_fintype_prod_eq_prod (fun j : ι ↦ fun w ↦
        (Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ * kspKernelMaj (T := T) (N x j) (x j - w))]
      exact Finset.prod_congr rfl fun j _ ↦ integral_const_mul _ _
    have hcoord_le (j : ι) :
        (Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
            ∫ w : AddCircle T, kspKernelMaj (T := T) (N x j) (x j - w) ∂haarAddCircle ≤
          (C : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt (Real.log ((N x j : ℝ) + 2)) :=
        Real.sqrt_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (N x j)]))
      calc (Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
              ∫ w : AddCircle T, kspKernelMaj (T := T) (N x j) (x j - w) ∂haarAddCircle
          ≤ (Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
              (C₀ * Real.sqrt (Real.log ((N x j : ℝ) + 2))) := by gcongr; exact hC₀ T (N x j) (x j)
        _ = C₀ := by field_simp [hsqrt_pos.ne']
        _ ≤ (C : ℝ) := le_max_right _ _
    calc ∫ z : ι → AddCircle T, L x z ∂μ
        ≤ ∏ j : ι, ((Real.sqrt (Real.log ((N x j : ℝ) + 2)))⁻¹ *
            ∫ w : AddCircle T, kspKernelMaj (T := T) (N x j) (x j - w) ∂haarAddCircle) :=
            (integral_mono hintL hint_prod hpt).trans_eq hfact
      _ ≤ ∏ _j : ι, (C : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦
            mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
              (integral_nonneg fun _ ↦ kspKernelMaj_nonneg _ _)) fun j _ ↦ hcoord_le j
      _ = (C : ℝ) ^ Fintype.card ι := by simp
  have hbound := ksp_ttstar_bound hf hh_sm hh_bdd hK_sm hK_bdd hh_eq hL_eq hL_symm hL_row
    (pow_nonneg C.coe_nonneg _)
  have heq_I :
      ∫ x : ι → AddCircle T, ((rectNatBox M).sup' (rectNatBox_nonempty M) fun n ↦
          ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))) ^ 2 ∂μ =
        ∫ x : ι → AddCircle T, ‖h x‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hh_norm x])
  rwa [heq_I]

private lemma ofReal_sup'_rectNatBox_eq {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    (M : ι → ℕ) (f : (ι → AddCircle T) → ℂ) (x : ι → AddCircle T) :
    ENNReal.ofReal ((rectNatBox M).sup' (rectNatBox_nonempty M) fun n ↦
        ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))) =
      ⨆ n ∈ rectNatBox M,
        ‖rectPartialSum n f x‖ₑ /
          ENNReal.ofReal (∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_mem_eq_sup' (rectNatBox_nonempty M)
      (fun n ↦ ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)))
    rw [hmax]
    change ENNReal.ofReal (‖rectPartialSum n₀ f x‖ / kspWeight n₀) ≤ _
    rw [ENNReal.ofReal_div_of_pos (kspWeight_pos n₀), ofReal_norm]
    exact le_iSup₂ (f := fun n (_ : n ∈ rectNatBox M) ↦ ‖rectPartialSum n f x‖ₑ /
      ENNReal.ofReal (∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)))) n₀ hn₀
  · refine iSup₂_le fun n hn ↦ ?_
    change _ / ENNReal.ofReal (kspWeight n) ≤ _
    rw [← ofReal_norm, ← ENNReal.ofReal_div_of_pos (kspWeight_pos n)]
    exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun m : ι → ℕ ↦
      ‖rectPartialSum m f x‖ / ∏ j : ι, Real.sqrt (Real.log ((m j : ℝ) + 2))) hn)

/-- Lower Lebesgue integral (`lintegral`) version of the multidimensional finite-box KSP
$L^2$ maximal inequality on `ι → AddCircle T`. -/
theorem exists_lintegral_sup_rectPartialSum_div_sqrt_log_sq_le :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι] (M : ι → ℕ)
      (f : (ι → AddCircle T) → ℂ), MemLp f 2 (haarTorus T ι) →
      ∫⁻ x : ι → AddCircle T,
        (⨆ n ∈ rectNatBox M,
          ‖rectPartialSum n f x‖ₑ /
            ENNReal.ofReal (∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)))) ^ 2
          ∂(haarTorus T ι) ≤
        (C : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x : ι → AddCircle T, ‖f x‖ₑ ^ 2 ∂(haarTorus T ι) := by
  obtain ⟨C, hC1, hC⟩ := exists_integral_sup_rectPartialSum_div_sqrt_log_sq_le
  refine ⟨C, hC1, fun {T} _ {ι} _ M f hf ↦ ?_⟩
  let G : (ι → AddCircle T) → ℝ := fun x ↦
    (rectNatBox M).sup' (rectNatBox_nonempty M) fun n ↦
      ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))
  have hG_nonneg (x : ι → AddCircle T) : 0 ≤ G x :=
    le_trans (by positivity) (Finset.le_sup' (fun n : ι → ℕ ↦
      ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)))
      ((mem_rectNatBox_iff M 0).mpr fun _ ↦ Nat.zero_le _))
  have hG_int : Integrable (fun x : ι → AddCircle T ↦ G x ^ 2) (haarTorus T ι) :=
    ((continuous_finset_sup' (rectNatBox M) (rectNatBox_nonempty M) _ fun n _ ↦
      ((continuous_rectPartialSum n f).norm).div_const _).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hLHS :
      ENNReal.ofReal (∫ x : ι → AddCircle T, G x ^ 2 ∂(haarTorus T ι)) =
        ∫⁻ x : ι → AddCircle T,
          (⨆ n ∈ rectNatBox M,
            ‖rectPartialSum n f x‖ₑ /
              ENNReal.ofReal (∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)))) ^ 2
            ∂(haarTorus T ι) := by
    rw [ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.ofReal_pow (hG_nonneg x), ofReal_sup'_rectNatBox_eq]
  have hRHS :
      ENNReal.ofReal ((C : ℝ) ^ Fintype.card ι *
          ∫ x : ι → AddCircle T, ‖f x‖ ^ 2 ∂(haarTorus T ι)) =
        (C : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x : ι → AddCircle T, ‖f x‖ₑ ^ 2 ∂(haarTorus T ι) := by
    rw [ENNReal.ofReal_mul (pow_nonneg C.coe_nonneg _), ENNReal.ofReal_pow C.coe_nonneg,
      ENNReal.ofReal_coe_nnreal,
      ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num))
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1
    exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hLHS, ← hRHS]
  exact ENNReal.ofReal_le_ofReal (hC M f hf)

/-- Unrestricted multidimensional Kolmogorov–Seliverstov–Plessner $L^2$ maximal inequality
for rectangular Fourier partial sums on `ι → AddCircle T`. -/
theorem exists_lintegral_iSup_rectPartialSum_div_sqrt_log_sq_le :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
      (f : (ι → AddCircle T) → ℂ), MemLp f 2 (haarTorus T ι) →
      ∫⁻ x : ι → AddCircle T,
        (⨆ n : ι → ℕ,
          ‖rectPartialSum n f x‖ₑ /
            ENNReal.ofReal (∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)))) ^ 2
          ∂(haarTorus T ι) ≤
        (C : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x : ι → AddCircle T, ‖f x‖ₑ ^ 2 ∂(haarTorus T ι) := by
  obtain ⟨C, hC1, hC⟩ := exists_lintegral_sup_rectPartialSum_div_sqrt_log_sq_le
  refine ⟨C, hC1, fun {T} _ {ι} _ f hf ↦ ?_⟩
  let g_e : (ι → ℕ) → (ι → AddCircle T) → ℝ≥0∞ := fun n x ↦
    ‖rectPartialSum n f x‖ₑ / ENNReal.ofReal (∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)))
  let S : ℕ → (ι → AddCircle T) → ℝ≥0∞ := fun K x ↦ ⨆ n ∈ rectNatBox (fun _ : ι ↦ K), g_e n x
  have hS_meas (K : ℕ) : Measurable fun x : ι → AddCircle T ↦ S K x ^ 2 := by
    have heq : S K = fun x ↦ ENNReal.ofReal ((rectNatBox (fun _ : ι ↦ K)).sup'
        (rectNatBox_nonempty _) fun n ↦
          ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))) :=
      funext fun x ↦ (ofReal_sup'_rectNatBox_eq (fun _ : ι ↦ K) f x).symm
    have hcont : Continuous fun x : ι → AddCircle T ↦
        (rectNatBox (fun _ : ι ↦ K)).sup' (rectNatBox_nonempty _) fun n ↦
          ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)) :=
      continuous_finset_sup' _ (rectNatBox_nonempty _) _ fun n _ ↦
        ((continuous_rectPartialSum n f).norm).div_const _
    rw [heq]; exact (ENNReal.continuous_ofReal.comp hcont).measurable.pow_const 2
  have hS_mono : Monotone fun K x ↦ S K x ^ 2 := fun K₁ K₂ hK x ↦
    pow_le_pow_left (iSup₂_le fun n hn ↦
      le_iSup₂ (f := fun m (_ : m ∈ rectNatBox (fun _ : ι ↦ K₂)) ↦ g_e m x) n
        ((mem_rectNatBox_iff _ _).mpr fun j ↦ ((mem_rectNatBox_iff _ _).mp hn j).trans hK)) 2
  have hiSup_eq (x : ι → AddCircle T) :
      (⨆ n : ι → ℕ, g_e n x) ^ 2 = ⨆ K : ℕ, S K x ^ 2 := by
    have h1 : (⨆ n : ι → ℕ, g_e n x) = ⨆ K : ℕ, S K x :=
      le_antisymm (iSup_le fun n ↦
        (le_iSup₂ (f := fun m (_ : m ∈ rectNatBox (fun _ : ι ↦ Finset.univ.sup n)) ↦ g_e m x) n
          ((mem_rectNatBox_iff _ _).mpr fun j ↦ Finset.le_sup (Finset.mem_univ j))).trans
          (le_iSup (fun K ↦ S K x) (Finset.univ.sup n)))
        (iSup_le fun _ ↦ iSup₂_le fun n _ ↦ le_iSup (fun m ↦ g_e m x) n)
    rw [h1]
    refine le_antisymm ?_ (iSup_le fun K ↦ pow_le_pow_left (le_iSup (fun K ↦ S K x) K) 2)
    rw [sq, ENNReal.iSup_mul]
    refine iSup_le fun K₁ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun K₂ ↦ ?_
    have hle (A B : ℕ) (hAB : A ≤ B) : S A x ≤ S B x := iSup₂_le fun n hn ↦
      le_iSup₂ (f := fun m (_ : m ∈ rectNatBox (fun _ : ι ↦ B)) ↦ g_e m x) n
        ((mem_rectNatBox_iff _ _).mpr fun j ↦ ((mem_rectNatBox_iff _ _).mp hn j).trans hAB)
    exact (mul_le_mul' (hle K₁ (max K₁ K₂) (le_max_left _ _))
      (hle K₂ (max K₁ K₂) (le_max_right _ _))).trans_eq (sq _).symm |>.trans
      (le_iSup (fun K ↦ S K x ^ 2) (max K₁ K₂))
  change ∫⁻ x : ι → AddCircle T, (⨆ n : ι → ℕ, g_e n x) ^ 2 ∂(haarTorus T ι) ≤ _
  simp_rw [hiSup_eq]
  rw [lintegral_iSup hS_meas hS_mono]
  exact iSup_le fun K ↦ hC (fun _ : ι ↦ K) f hf

end MultidimKSP

/-! ### 3. One-Dimensional Specializations and Base-Case Estimates -/

section OneDimSpecializations

private lemma mFourierCoeff_comp_funUnique {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℂ)
    (k : Unit → ℤ) :
    mFourierCoeff (f ∘ MeasurableEquiv.funUnique Unit (AddCircle T)) k = fourierCoeff f (k ()) := by
  let e : (Unit → AddCircle T) ≃ᵐ AddCircle T := MeasurableEquiv.funUnique Unit (AddCircle T)
  have he_mp : MeasurePreserving e (haarTorus T Unit) haarAddCircle := by
    rw [haarTorus_def]; exact MeasureTheory.measurePreserving_funUnique haarAddCircle Unit
  rw [mFourierCoeff_def, fourierCoeff, show (fun x : Unit → AddCircle T ↦
      mFourier (-k) x • (f ∘ e) x) = fun x ↦ fourier (-(k ())) (e x) • f (e x) from
    funext fun x ↦ by rw [Function.comp_apply, mFourier_apply, Fintype.prod_unique]; rfl]
  exact he_mp.integral_comp' (fun y : AddCircle T ↦ fourier (-(k ())) y • f y)

private lemma rectPartialSum_unit_comp_symm {T : ℝ} [Fact (0 < T)] (n : ℕ)
    (f : AddCircle T → ℂ) (y : AddCircle T) :
    rectPartialSum (fun _ : Unit ↦ n) (f ∘ MeasurableEquiv.funUnique Unit (AddCircle T))
        ((MeasurableEquiv.funUnique Unit (AddCircle T)).symm y) =
      circlePartialSum n f y := by
  rw [rectPartialSum_apply, circlePartialSum_apply]
  refine Finset.sum_equiv (Equiv.funUnique Unit ℤ)
    (fun k ↦ by
      simp only [mem_rectBox_iff, Finset.mem_Icc]
      exact ⟨fun h ↦ h (), fun h _ ↦ h⟩)
    (fun k _ ↦ by
      rw [mFourier_apply, Fintype.prod_unique, mFourierCoeff_comp_funUnique]
      rfl)

private lemma rectPartialSum_unit_eq {T : ℝ} [Fact (0 < T)] (n : Unit → ℕ)
    (f : AddCircle T → ℂ) (y : AddCircle T) :
    rectPartialSum n (f ∘ MeasurableEquiv.funUnique Unit (AddCircle T))
        ((MeasurableEquiv.funUnique Unit (AddCircle T)).symm y) =
      circlePartialSum (n ()) f y := by
  rw [show n = fun _ : Unit ↦ n () from funext fun _ ↦ rfl, rectPartialSum_unit_comp_symm]

/-- One-dimensional finite-box Kolmogorov–Seliverstov–Plessner $L^2$ maximal inequality on
`AddCircle T`. -/
theorem exists_integral_sup_circlePartialSum_div_sqrt_log_sq_le :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {T : ℝ} [Fact (0 < T)] (N : ℕ) (f : AddCircle T → ℂ),
      MemLp f 2 haarAddCircle →
      ∫ x : AddCircle T,
        ((Finset.Iic N).sup' Finset.nonempty_Iic fun n ↦
          ‖circlePartialSum n f x‖ / Real.sqrt (Real.log ((n : ℝ) + 2))) ^ 2 ∂haarAddCircle ≤
        (C : ℝ) * ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle := by
  obtain ⟨C, hC1, hC⟩ := exists_integral_sup_rectPartialSum_div_sqrt_log_sq_le
  refine ⟨C, hC1, fun {T} _ N f hf ↦ ?_⟩
  let e : (Unit → AddCircle T) ≃ᵐ AddCircle T := MeasurableEquiv.funUnique Unit (AddCircle T)
  have he_mp : MeasurePreserving e (haarTorus T Unit) haarAddCircle := by
    rw [haarTorus_def]; exact MeasureTheory.measurePreserving_funUnique haarAddCircle Unit
  have hsup (y : AddCircle T) :
      ((Finset.Iic N).sup' Finset.nonempty_Iic fun n ↦
          ‖circlePartialSum n f y‖ / Real.sqrt (Real.log ((n : ℝ) + 2))) =
        (rectNatBox (fun _ : Unit ↦ N)).sup' (rectNatBox_nonempty _) fun n ↦
          ‖rectPartialSum n (f ∘ e) (e.symm y)‖ /
            ∏ j : Unit, Real.sqrt (Real.log ((n j : ℝ) + 2)) := by
    refine le_antisymm (Finset.sup'_le _ _ fun n hn ↦ ?_) (Finset.sup'_le _ _ fun n hn ↦ ?_)
    · have hterm : ‖circlePartialSum n f y‖ / Real.sqrt (Real.log ((n : ℝ) + 2)) =
          ‖rectPartialSum (fun _ : Unit ↦ n) (f ∘ e) (e.symm y)‖ /
            ∏ j : Unit, Real.sqrt (Real.log (((fun _ : Unit ↦ n) j : ℝ) + 2)) := by
        rw [rectPartialSum_unit_comp_symm, Fintype.prod_unique]
      rw [hterm]
      exact Finset.le_sup' (f := fun m : Unit → ℕ ↦ ‖rectPartialSum m (f ∘ e) (e.symm y)‖ /
        ∏ j : Unit, Real.sqrt (Real.log ((m j : ℝ) + 2)))
        ((mem_rectNatBox_iff _ _).mpr fun _ ↦ Finset.mem_Iic.mp hn)
    · have hterm : ‖rectPartialSum n (f ∘ e) (e.symm y)‖ /
            ∏ j : Unit, Real.sqrt (Real.log ((n j : ℝ) + 2)) =
          ‖circlePartialSum (n ()) f y‖ / Real.sqrt (Real.log ((n () : ℝ) + 2)) := by
        rw [rectPartialSum_unit_eq,
          Fintype.prod_unique (fun j : Unit ↦ Real.sqrt (Real.log ((n j : ℝ) + 2)))]
      rw [hterm]
      exact Finset.le_sup' (f := fun m : ℕ ↦
        ‖circlePartialSum m f y‖ / Real.sqrt (Real.log ((m : ℝ) + 2)))
        (Finset.mem_Iic.mpr ((mem_rectNatBox_iff _ _).mp hn ()))
  have hLHS :
      ∫ y : AddCircle T,
          ((Finset.Iic N).sup' Finset.nonempty_Iic fun n ↦
            ‖circlePartialSum n f y‖ / Real.sqrt (Real.log ((n : ℝ) + 2))) ^ 2 ∂haarAddCircle =
        ∫ x : Unit → AddCircle T,
          ((rectNatBox (fun _ : Unit ↦ N)).sup' (rectNatBox_nonempty _) fun n ↦
            ‖rectPartialSum n (f ∘ e) x‖ /
              ∏ j : Unit, Real.sqrt (Real.log ((n j : ℝ) + 2))) ^ 2 ∂(haarTorus T Unit) := by
    simp_rw [hsup]
    exact he_mp.symm.integral_comp' (fun x : Unit → AddCircle T ↦
      ((rectNatBox (fun _ : Unit ↦ N)).sup' (rectNatBox_nonempty _) fun n ↦
        ‖rectPartialSum n (f ∘ e) x‖ /
          ∏ j : Unit, Real.sqrt (Real.log ((n j : ℝ) + 2))) ^ 2)
  have hRHS := he_mp.integral_comp' (fun y : AddCircle T ↦ ‖f y‖ ^ 2)
  have hbound := hC (fun _ : Unit ↦ N) (f ∘ e) (hf.comp_measurePreserving he_mp)
  simp only [Fintype.card_unique, pow_one] at hbound
  rwa [hLHS, ← hRHS]

/-- Unrestricted one-dimensional Kolmogorov–Seliverstov–Plessner $L^2$ maximal inequality on
`AddCircle T` in `lintegral` form. -/
theorem exists_lintegral_iSup_circlePartialSum_div_sqrt_log_sq_le :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℂ),
      MemLp f 2 haarAddCircle →
      ∫⁻ x : AddCircle T,
        (⨆ n : ℕ, ‖circlePartialSum n f x‖ₑ /
          ENNReal.ofReal (Real.sqrt (Real.log ((n : ℝ) + 2)))) ^ 2 ∂haarAddCircle ≤
        (C : ℝ≥0∞) * ∫⁻ x : AddCircle T, ‖f x‖ₑ ^ 2 ∂haarAddCircle := by
  obtain ⟨C, hC1, hC⟩ := exists_lintegral_iSup_rectPartialSum_div_sqrt_log_sq_le
  refine ⟨C, hC1, fun {T} _ f hf ↦ ?_⟩
  let e : (Unit → AddCircle T) ≃ᵐ AddCircle T := MeasurableEquiv.funUnique Unit (AddCircle T)
  have he_mp : MeasurePreserving e (haarTorus T Unit) haarAddCircle := by
    rw [haarTorus_def]; exact MeasureTheory.measurePreserving_funUnique haarAddCircle Unit
  have hsup (y : AddCircle T) :
      (⨆ n : ℕ, ‖circlePartialSum n f y‖ₑ /
          ENNReal.ofReal (Real.sqrt (Real.log ((n : ℝ) + 2)))) =
        ⨆ n : Unit → ℕ, ‖rectPartialSum n (f ∘ e) (e.symm y)‖ₑ /
          ENNReal.ofReal (∏ j : Unit, Real.sqrt (Real.log ((n j : ℝ) + 2))) := by
    refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ ?_)
    · have hterm : ‖circlePartialSum n f y‖ₑ /
            ENNReal.ofReal (Real.sqrt (Real.log ((n : ℝ) + 2))) =
          ‖rectPartialSum (fun _ : Unit ↦ n) (f ∘ e) (e.symm y)‖ₑ /
            ENNReal.ofReal (∏ j : Unit, Real.sqrt (Real.log (((fun _ : Unit ↦ n) j : ℝ) + 2))) := by
        rw [rectPartialSum_unit_comp_symm, Fintype.prod_unique]
      rw [hterm]
      exact le_iSup (fun m : Unit → ℕ ↦ ‖rectPartialSum m (f ∘ e) (e.symm y)‖ₑ /
        ENNReal.ofReal (∏ j : Unit, Real.sqrt (Real.log ((m j : ℝ) + 2)))) (fun _ : Unit ↦ n)
    · have hterm : ‖rectPartialSum n (f ∘ e) (e.symm y)‖ₑ /
            ENNReal.ofReal (∏ j : Unit, Real.sqrt (Real.log ((n j : ℝ) + 2))) =
          ‖circlePartialSum (n ()) f y‖ₑ /
            ENNReal.ofReal (Real.sqrt (Real.log ((n () : ℝ) + 2))) := by
        rw [rectPartialSum_unit_eq,
          Fintype.prod_unique (fun j : Unit ↦ Real.sqrt (Real.log ((n j : ℝ) + 2)))]
      rw [hterm]
      exact le_iSup (fun m : ℕ ↦ ‖circlePartialSum m f y‖ₑ /
        ENNReal.ofReal (Real.sqrt (Real.log ((m : ℝ) + 2)))) (n ())
  have hLHS :
      ∫⁻ y : AddCircle T,
          (⨆ n : ℕ, ‖circlePartialSum n f y‖ₑ /
            ENNReal.ofReal (Real.sqrt (Real.log ((n : ℝ) + 2)))) ^ 2 ∂haarAddCircle =
        ∫⁻ x : Unit → AddCircle T,
          (⨆ n : Unit → ℕ, ‖rectPartialSum n (f ∘ e) x‖ₑ /
            ENNReal.ofReal (∏ j : Unit, Real.sqrt (Real.log ((n j : ℝ) + 2)))) ^ 2
            ∂(haarTorus T Unit) := by
    simp_rw [hsup]
    exact he_mp.symm.lintegral_comp_emb e.symm.measurableEmbedding (fun x : Unit → AddCircle T ↦
      (⨆ n : Unit → ℕ, ‖rectPartialSum n (f ∘ e) x‖ₑ /
        ENNReal.ofReal (∏ j : Unit, Real.sqrt (Real.log ((n j : ℝ) + 2)))) ^ 2)
  have hRHS := he_mp.lintegral_comp_emb e.measurableEmbedding (fun y : AddCircle T ↦ ‖f y‖ₑ ^ 2)
  have hbound := hC (f ∘ e) (hf.comp_measurePreserving he_mp)
  simp only [Fintype.card_unique, pow_one] at hbound
  rwa [hLHS, ← hRHS]

private lemma prob_norm_integral_sq_le_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℂ} (hg : MemLp g 2 μ) :
    ‖∫ y, g y ∂μ‖ ^ 2 ≤ ∫ y, ‖g y‖ ^ 2 ∂μ := by
  have h1 : MemLp (fun _ : X ↦ (1 : ℝ)) 2 μ :=
    MemLp.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ ↦ by norm_num)
  have hcs := sq_integral_mul_le_integral_sq h1 hg.norm
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm g) 2).trans hcs

/-- Explicit `N = 0` Cauchy–Schwarz base case for the one-dimensional KSP maximal functional on
`AddCircle T`. -/
theorem integral_sup_circlePartialSum_zero_div_sqrt_log_sq_le {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℂ} (hf : MemLp f 2 haarAddCircle) :
    ∫ x : AddCircle T,
        ((Finset.Iic 0).sup' Finset.nonempty_Iic fun n ↦
          ‖circlePartialSum n f x‖ / Real.sqrt (Real.log ((n : ℝ) + 2))) ^ 2 ∂haarAddCircle ≤
      (Real.log 2)⁻¹ * ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : (fun x : AddCircle T ↦ ((Finset.Iic 0).sup' Finset.nonempty_Iic fun n ↦
      ‖circlePartialSum n f x‖ / Real.sqrt (Real.log ((n : ℝ) + 2))) ^ 2) =
      fun _ ↦ ‖fourierCoeff f 0‖ ^ 2 / Real.log 2 := by
    ext x
    have hIic0 : Finset.Iic 0 = {0} := rfl
    simp only [hIic0, Finset.sup'_singleton, circlePartialSum_zero_left, Nat.cast_zero, zero_add,
      div_pow, Real.sq_sqrt hlog2.le]
  have hcs : ‖fourierCoeff f 0‖ ^ 2 ≤ ∫ y : AddCircle T, ‖f y‖ ^ 2 ∂haarAddCircle := by
    rw [show fourierCoeff f 0 = ∫ y : AddCircle T, f y ∂haarAddCircle by simp [fourierCoeff]]
    exact prob_norm_integral_sq_le_integral_sq hf
  rw [heq, integral_const, probReal_univ, one_smul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hlog2.le)

/-- Explicit `M = 0` Cauchy–Schwarz base case for the multidimensional KSP maximal functional on
`ι → AddCircle T`. -/
theorem integral_sup_rectPartialSum_zero_div_sqrt_log_sq_le {T : ℝ} [Fact (0 < T)]
    {ι : Type*} [Fintype ι] {f : (ι → AddCircle T) → ℂ} (hf : MemLp f 2 (haarTorus T ι)) :
    ∫ x : ι → AddCircle T,
        ((rectNatBox (0 : ι → ℕ)).sup' (rectNatBox_nonempty (0 : ι → ℕ)) fun n ↦
          ‖rectPartialSum n f x‖ /
            ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))) ^ 2 ∂(haarTorus T ι) ≤
      (Real.log 2)⁻¹ ^ Fintype.card ι * ∫ x : ι → AddCircle T, ‖f x‖ ^ 2 ∂(haarTorus T ι) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hboxZ0 : rectBox (0 : ι → ℕ) = {0} := by
    ext k
    simp only [mem_rectBox_iff, Pi.zero_apply, Nat.cast_zero, neg_zero, Finset.mem_singleton,
      funext_iff]
    exact ⟨fun h j ↦ by have := h j; omega, fun h j ↦ by rw [h j]; exact ⟨le_rfl, le_rfl⟩⟩
  have hS0 (x : ι → AddCircle T) : rectPartialSum (0 : ι → ℕ) f x = mFourierCoeff f 0 := by
    rw [rectPartialSum_apply, hboxZ0, Finset.sum_singleton, mFourier_zero, FunLike.coe_one,
      Pi.one_apply, one_smul]
  have heq : (fun x : ι → AddCircle T ↦
      ((rectNatBox (0 : ι → ℕ)).sup' (rectNatBox_nonempty (0 : ι → ℕ)) fun n ↦
        ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))) ^ 2) =
      fun _ ↦ ‖mFourierCoeff f 0‖ ^ 2 * (Real.log 2)⁻¹ ^ Fintype.card ι := by
    ext x
    obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_mem_eq_sup' (rectNatBox_nonempty (0 : ι → ℕ))
      (fun n ↦ ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2)))
    have hn0 : n₀ = 0 :=
      funext fun j ↦ Nat.le_zero.mp ((mem_rectNatBox_iff (0 : ι → ℕ) n₀).mp hn₀ j)
    subst hn0
    change ((rectNatBox (0 : ι → ℕ)).sup' (rectNatBox_nonempty (0 : ι → ℕ)) fun n ↦
      ‖rectPartialSum n f x‖ / ∏ j : ι, Real.sqrt (Real.log ((n j : ℝ) + 2))) ^ 2 = _
    rw [hmax, hS0 x]
    have hprod : (∏ _j : ι, Real.sqrt (Real.log (((0 : ℕ) : ℝ) + 2))) ^ 2 =
        (Real.log 2) ^ Fintype.card ι := by
      simp only [Nat.cast_zero, zero_add, Finset.prod_const, Finset.card_univ]
      rw [← pow_mul, mul_comm (Fintype.card ι) 2, pow_mul, Real.sq_sqrt hlog2.le]
    rw [div_pow]
    change ‖mFourierCoeff f 0‖ ^ 2 / (∏ _j : ι, Real.sqrt (Real.log (((0 : ℕ) : ℝ) + 2))) ^ 2 = _
    rw [hprod, div_eq_mul_inv, inv_pow]
  have hcs : ‖mFourierCoeff f 0‖ ^ 2 ≤ ∫ y : ι → AddCircle T, ‖f y‖ ^ 2 ∂(haarTorus T ι) := by
    rw [show mFourierCoeff f 0 = ∫ y : ι → AddCircle T, f y ∂(haarTorus T ι) by
      simp [mFourierCoeff_def, mFourier_zero]]
    exact prob_norm_integral_sq_le_integral_sq hf
  rw [heq, integral_const, probReal_univ, one_smul, mul_comm (‖mFourierCoeff f 0‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left hcs (pow_nonneg (inv_nonneg.mpr hlog2.le) _)

end OneDimSpecializations

end AddCircle
