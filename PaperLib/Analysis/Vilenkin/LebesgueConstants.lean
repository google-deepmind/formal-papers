module

public import PaperLib.Analysis.Fourier.Vilenkin.System

import PaperLib.Analysis.DiscreteMarcinkiewicz.CircularMetric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Vilenkin Lebesgue Constants, Cyclic Dirichlet Kernel Bounds, and Cesàro Averages

This module develops the theory of Lebesgue constants $L_n = \|D_n\|_{L^1(G_m)}$ for the Vilenkin
Dirichlet kernels on `Vilenkin.Group m`, cyclic Dirichlet kernel estimates on `ZMod M`, the
uniform logarithmic upper bound $L_n \le C \log n$, and the two-sided Cesàro average estimate
$c_1 \log n \le \frac{1}{n} \sum_{k = 1}^n L_k \le c_2 \log n$ for $n \ge 2$.

## Main declarations

- `Vilenkin.lebesgueConst`: the $n$-th Vilenkin Lebesgue constant
  `∫ x, ‖dirichletKernel m n x‖ ∂haarMeasure m hm`, with `lebesgueConst_def`,
  `lebesgueConst_zero`, `lebesgueConst_one`, `lebesgueConst_radix`, `lebesgueConst_nonneg`,
  `one_le_lebesgueConst`, `eLpNorm_dirichletKernel`, and
  `integral_norm_partialSum_le_lebesgueConst`.
- `Vilenkin.cyclicDirichletKernel`: the 1D cyclic Dirichlet kernel on `ZMod M`, together with
  `Vilenkin.norm_sum_rademacher_pow_integral` and the uniform 1D logarithmic upper bounds
  `Vilenkin.inv_mul_sum_norm_sum_stdAddChar_le_log` and
  `Vilenkin.inv_mul_sum_norm_cyclicDirichletKernel_le_log`.
- `Vilenkin.lebesgueConstUpperConst`, `Vilenkin.lebesgueConst_le_upperConst_mul_log`,
  `Vilenkin.lebesgueConst_le_log`: uniform logarithmic upper bound $L_n \le C \log n$ for
  all bases `m` (`∀ k, 2 ≤ m k`) and `n ≥ 2`.
- `Vilenkin.lebesgueConstCesaroLowerConst`, `Vilenkin.lebesgueConst_cesaro_lower`,
  `Vilenkin.lebesgueConst_cesaro_bounds`: uniform two-sided Cesàro average bounds for
  `n⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k` (`n ≥ 2`).

## References

* G. Tutberidze, *A note on the strong convergence of partial sums with respect to Vilenkin
  system*, arXiv:1802.00341 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace Vilenkin

open PaperLib.Vilenkin

/-! ### Section 1: Vilenkin Lebesgue constants and basic API -/

/-- The `n`-th Vilenkin Lebesgue constant `L_n = ∫ x, ‖dirichletKernel m n x‖ ∂haarMeasure m hm`. -/
noncomputable def lebesgueConst (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) : ℝ :=
  ∫ x, ‖dirichletKernel m n x‖ ∂haarMeasure m hm

/-- Definitional unfolding of `Vilenkin.lebesgueConst`. -/
theorem lebesgueConst_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    lebesgueConst m hm n = ∫ x, ‖dirichletKernel m n x‖ ∂haarMeasure m hm :=
  rfl

/-- The `0`-th Vilenkin Lebesgue constant is `0`. -/
@[simp]
theorem lebesgueConst_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : lebesgueConst m hm 0 = 0 := by
  simp [lebesgueConst_def]

/-- The `1`-st Vilenkin Lebesgue constant is `1`. -/
@[simp]
theorem lebesgueConst_one (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : lebesgueConst m hm 1 = 1 := by
  simp [lebesgueConst_def]

/-- Every radix-scale Vilenkin Lebesgue constant `lebesgueConst m hm (radix m k)` equals `1`. -/
@[simp]
theorem lebesgueConst_radix (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    lebesgueConst m hm (radix m k) = 1 := by
  rw [lebesgueConst_def, integral_norm_dirichletKernel_radix hm k]

/-- Every Vilenkin Lebesgue constant is nonnegative. -/
theorem lebesgueConst_nonneg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    0 ≤ lebesgueConst m hm n :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- For `n ≥ 1`, the Haar integral of `dirichletKernel m n` is `1`. -/
theorem integral_dirichletKernel (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, dirichletKernel m n x ∂haarMeasure m hm = 1 := by
  have hfun : (fun x ↦ dirichletKernel m n x) = fun x ↦ ∑ k ∈ Finset.range n, vilenkinFun m k x :=
    funext fun x ↦ dirichletKernel_def m n x
  have hint : ∀ k ∈ Finset.range n, Integrable (vilenkinFun m k) (haarMeasure m hm) :=
    fun k _ ↦ (memLp_vilenkinFun hm k 1).integrable le_rfl
  rw [hfun, integral_finsetSum _ hint]
  have hterm : ∀ k ∈ Finset.range n,
      ∫ x, vilenkinFun m k x ∂haarMeasure m hm = if k = 0 then (1 : ℂ) else 0 := fun k _ ↦ by
    simpa [vilenkinFun_zero] using integral_vilenkinFun_mul_conj hm k 0
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hn)]

/-- Every Vilenkin Lebesgue constant of order `n ≥ 1` is at least `1`. -/
theorem one_le_lebesgueConst (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ lebesgueConst m hm n := by
  calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    _ = ‖∫ x, dirichletKernel m n x ∂haarMeasure m hm‖ := by rw [integral_dirichletKernel m hm hn]
    _ ≤ ∫ x, ‖dirichletKernel m n x‖ ∂haarMeasure m hm := norm_integral_le_integral_norm _
    _ = lebesgueConst m hm n := (lebesgueConst_def m hm n).symm

/-- `eLpNorm` representation of `lebesgueConst m hm n`:
`eLpNorm (dirichletKernel m n) 1 (haarMeasure m hm) = ENNReal.ofReal (lebesgueConst m hm n)`. -/
theorem eLpNorm_dirichletKernel (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    eLpNorm (dirichletKernel m n) 1 (haarMeasure m hm) =
      ENNReal.ofReal (lebesgueConst m hm n) := by
  rw [lebesgueConst_def,
    eLpNorm_one_eq_lintegral_eNorm (integrable_dirichletKernel m hm n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_dirichletKernel m hm n)]

/-- $L^1$ partial sum operator bound in terms of `lebesgueConst`:
`∫ x, ‖partialSum m hm n f x‖ ∂μ ≤ (∫ x, ‖f x‖ ∂μ) * lebesgueConst m hm n`. -/
theorem integral_norm_partialSum_le_lebesgueConst (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    ∫ x, ‖partialSum m hm n f x‖ ∂haarMeasure m hm ≤
      (∫ x, ‖f x‖ ∂haarMeasure m hm) * lebesgueConst m hm n :=
  integral_norm_partialSum_le hm n hf

/-! ### Section 2: Cyclic Dirichlet kernel on `ZMod M` and 1D upper bound -/

/-- The 1D cyclic Dirichlet kernel of length `s` on `ZMod M`:
`∑ u ∈ Finset.range s, exp (2 * π * I * (u * x.val) / M)`. -/
noncomputable def cyclicDirichletKernel (M s : ℕ) (x : ZMod M) : ℂ :=
  ∑ u ∈ Finset.range s,
    Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) * (x.val : ℂ)) / (M : ℂ))

/-- Definitional unfolding of `Vilenkin.cyclicDirichletKernel`. -/
theorem cyclicDirichletKernel_def (M s : ℕ) (x : ZMod M) :
    cyclicDirichletKernel M s x =
      ∑ u ∈ Finset.range s,
        Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) * (x.val : ℂ)) / (M : ℂ)) :=
  rfl

/-- Characterization of `cyclicDirichletKernel M s` via `ZMod.stdAddChar` when `NeZero M`. -/
theorem cyclicDirichletKernel_eq_sum_stdAddChar (M s : ℕ) [NeZero M] (x : ZMod M) :
    cyclicDirichletKernel M s x = ∑ u ∈ Finset.range s, ZMod.stdAddChar ((u : ZMod M) * x) := by
  rw [cyclicDirichletKernel_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hx : ZMod.stdAddChar x =
      Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    have hcast : ((x.val : ℕ) : ZMod M) = (((x.val : ℤ)) : ZMod M) := by rw [Int.cast_natCast]
    rw [hcast, ZMod.stdAddChar_coe]; push_cast; rfl
  conv_rhs => rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hx, ← Complex.exp_natCast_mul]
  congr 1; ring

/-- The `0`-th cyclic Dirichlet kernel vanishes identically. -/
@[simp]
theorem cyclicDirichletKernel_zero (M : ℕ) (x : ZMod M) : cyclicDirichletKernel M 0 x = 0 := by
  simp [cyclicDirichletKernel_def]

/-- Evaluation of `cyclicDirichletKernel M s` at `0 : ZMod M` equals `(s : ℂ)`. -/
@[simp]
theorem cyclicDirichletKernel_zero_arg (M s : ℕ) : cyclicDirichletKernel M s 0 = s := by
  simp [cyclicDirichletKernel_def]

/-- Pointwise bound `‖cyclicDirichletKernel M s x‖ ≤ s`. -/
theorem norm_cyclicDirichletKernel_le (M s : ℕ) (x : ZMod M) :
    ‖cyclicDirichletKernel M s x‖ ≤ s := by
  rw [cyclicDirichletKernel_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ u ∈ Finset.range s,
      ‖Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) * (x.val : ℂ)) / (M : ℂ))‖ = 1 := by
    intro u _
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) * (x.val : ℂ)) / (M : ℂ) =
        ((2 * Real.pi * ((u : ℝ) * (x.val : ℝ)) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]; exact Complex.norm_exp_ofReal_mul_I _
  simp [Finset.sum_congr rfl hterm]

private lemma sum_range_zmod_eq {α : Type*} [AddCommMonoid α] (N : ℕ) [NeZero N]
    (f : ZMod N → α) :
    ∑ a ∈ Finset.range N, f (a : ZMod N) = ∑ y : ZMod N, f y := by
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod N)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro a₁ ha₁ a₂ ha₂ h_eq
    have hval := congrArg ZMod.val h_eq
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 ha₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 ha₂)] at hval
  · intro y _; exact ⟨y.val, Finset.mem_range.2 (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩

/-- Reduction of the cylinder-weighted Rademacher polynomial $L^1$ norm to the 1D average on
`ZMod (m j)`. -/
theorem norm_sum_rademacher_pow_integral {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (j s : ℕ) :
    ∫ x, ‖dirichletKernel m (radix m j) x * ∑ u ∈ Finset.range s, rademacher m j x ^ u‖
        ∂haarMeasure m hm =
      (let _ : NeZero (m j) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm j))⟩
       (m j : ℝ)⁻¹ * ∑ y : ZMod (m j),
         ‖∑ u ∈ Finset.range s, ZMod.stdAddChar ((u : ZMod (m j)) * y)‖) := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  let _ : NeZero (m j) := ⟨(hmpos j).ne'⟩
  have hpt :
      (fun x : Group m ↦
          ‖dirichletKernel m (radix m j) x * ∑ u ∈ Finset.range s, rademacher m j x ^ u‖) =
        (zeroCylinder m j).indicator
          fun x ↦ (radix m j : ℝ) * ‖∑ u ∈ Finset.range s, rademacher m j x ^ u‖ := by
    ext x; rw [dirichletKernel_radix hm j x]
    by_cases hx : x ∈ zeroCylinder m j
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_mul, Complex.norm_natCast]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, norm_zero]
  have hdep :
      DependsOn (fun x : Group m ↦ (radix m j : ℝ) * ‖∑ u ∈ Finset.range s, rademacher m j x ^ u‖)
        (Finset.range (j + 1)) := fun x y hxy ↦ by dsimp only; rw [dependsOn_rademacher m j hxy]
  rw [hpt, integral_indicator (measurableSet_zeroCylinder m j),
    setIntegral_zeroCylinder_of_dependsOn_range hm hdep, smul_eq_mul, radix_succ, Nat.cast_mul,
    mul_inv, ← Finset.mul_sum]
  have hMj : (radix m j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (radix_ne_zero hmpos j)
  rw [mul_assoc (m j : ℝ)⁻¹, ← mul_assoc (radix m j : ℝ)⁻¹, inv_mul_cancel₀ hMj, one_mul]
  congr 1
  have hterm :
      ∀ a ∈ Finset.range (m j),
        ‖∑ u ∈ Finset.range s, rademacher m j (fun k ↦ if k = j then (a : ZMod (m k)) else 0) ^ u‖ =
          ‖∑ u ∈ Finset.range s, ZMod.stdAddChar ((u : ZMod (m j)) * (a : ZMod (m j)))‖ := by
    intro a _; congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [rademacher_eq_stdAddChar, ite_eq_left rfl, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [Finset.sum_congr rfl hterm,
    sum_range_zmod_eq (m j) fun y : ZMod (m j) ↦
      ‖∑ u ∈ Finset.range s, ZMod.stdAddChar ((u : ZMod (m j)) * y)‖]

/-- Reduction of the cylinder-weighted Rademacher polynomial $L^1$ norm to the average of
`cyclicDirichletKernel`. -/
theorem norm_sum_rademacher_pow_integral_eq_cyclic {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (j s : ℕ) :
    ∫ x, ‖dirichletKernel m (radix m j) x * ∑ u ∈ Finset.range s, rademacher m j x ^ u‖
        ∂haarMeasure m hm =
      (let _ : NeZero (m j) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm j))⟩
       (m j : ℝ)⁻¹ * ∑ y : ZMod (m j), ‖cyclicDirichletKernel (m j) s y‖) := by
  let _ : NeZero (m j) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm j))⟩
  rw [norm_sum_rademacher_pow_integral hm j s]; dsimp only
  simp_rw [cyclicDirichletKernel_eq_sum_stdAddChar]

/-- Formula for `lebesgueConst m hm (s * radix m j)` when `s ≤ m j`. -/
theorem lebesgueConst_mul_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {s j : ℕ} (hs : s ≤ m j) :
    lebesgueConst m hm (s * radix m j) =
      (let _ : NeZero (m j) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm j))⟩
       (m j : ℝ)⁻¹ * ∑ y : ZMod (m j), ‖cyclicDirichletKernel (m j) s y‖) := by
  rw [lebesgueConst_def, ← norm_sum_rademacher_pow_integral_eq_cyclic hm j s]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [dirichletKernel_mul_radix hm hs x])

private lemma norm_sum_stdAddChar_range_le_div {M : ℕ} [NeZero M] (s : ℕ) {y : ZMod M}
    (hy : y ≠ 0) :
    ‖∑ u ∈ Finset.range s, ZMod.stdAddChar ((u : ZMod M) * y)‖ ≤
      (M : ℝ) / (2 * ZMod.circDist M y 0) := by
  have hsum_pow : ∑ u ∈ Finset.range s, ZMod.stdAddChar ((u : ZMod M) * y) =
      ∑ u ∈ Finset.range s, ZMod.stdAddChar y ^ u :=
    Finset.sum_congr rfl fun u _ ↦ by rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hgeom : (ZMod.stdAddChar y - 1) * ∑ u ∈ Finset.range s, ZMod.stdAddChar y ^ u =
      ZMod.stdAddChar y ^ s - 1 := mul_geom_sum (ZMod.stdAddChar y) s
  have hnum : ‖ZMod.stdAddChar y ^ s - 1‖ ≤ 2 := by
    calc ‖ZMod.stdAddChar y ^ s - 1‖ ≤ ‖ZMod.stdAddChar y ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, (ZMod.stdAddChar (N := M)).norm_apply y]; norm_num
  have hdy_pos : 0 < ZMod.circDistNat M y :=
    Nat.pos_of_ne_zero fun h ↦ hy ((ZMod.circDistNat_eq_zero_iff y).1 h)
  have hden_pos : 0 < 4 * ZMod.circDist M y 0 / (M : ℝ) := by
    have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
    rw [ZMod.circDist_sub_zero]; positivity
  have hden_le := ZMod.four_mul_circDist_div_le_norm_one_sub_stdAddChar y
  have h1_pos : 0 < ‖ZMod.stdAddChar y - 1‖ := by
    rw [norm_sub_rev]; exact lt_of_lt_of_le hden_pos hden_le
  have hdiv : ‖∑ u ∈ Finset.range s, ZMod.stdAddChar y ^ u‖ ≤ 2 / ‖1 - ZMod.stdAddChar y‖ := by
    rw [← norm_sub_rev (ZMod.stdAddChar y) 1, le_div_iff₀ h1_pos, mul_comm, ← norm_mul, hgeom]
    exact hnum
  rw [hsum_pow]
  refine hdiv.trans ((div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le).trans_eq ?_)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hd0 : ZMod.circDist M y 0 ≠ 0 := by
    rw [ZMod.circDist_sub_zero]; exact (Nat.cast_pos.2 hdy_pos).ne'
  field_simp [hM0, hd0]; norm_num

private lemma sum_Icc_succ_eq_harmonic_sub {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (k : ℝ)⁻¹ = (harmonic b : ℝ) - (harmonic a : ℝ) := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) :=
    Finset.disjoint_left.2 fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum : (∑ k ∈ Finset.Icc 1 b, (k : ℝ)⁻¹) =
      (∑ k ∈ Finset.Icc 1 a, (k : ℝ)⁻¹) + ∑ k ∈ Finset.Icc (a + 1) b, (k : ℝ)⁻¹ := by
    rw [hunion, Finset.sum_union hdisj]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]; linarith

/-- Uniform 1D logarithmic upper bound on `ZMod M`:
for `2 ≤ M` and `1 ≤ s ≤ M`, the average of `‖∑ u < s, stdAddChar (u * y)‖` is at most
`3 + Real.log s`. -/
theorem inv_mul_sum_norm_sum_stdAddChar_le_log (M s : ℕ) [NeZero M] (hM : 2 ≤ M)
    (hs1 : 1 ≤ s) (hsM : s ≤ M) :
    (M : ℝ)⁻¹ * ∑ y : ZMod M, ‖∑ u ∈ Finset.range s, ZMod.stdAddChar ((u : ZMod M) * y)‖ ≤
      3 + Real.log s := by
  have hMpos : (0 : ℝ) < M := by positivity
  set f : ZMod M → ℝ := fun y ↦ ‖∑ u ∈ Finset.range s, ZMod.stdAddChar ((u : ZMod M) * y)‖
  let K : ℕ := M / (2 * s)
  set S₁ : Finset (ZMod M) := (Finset.univ.erase 0).filter fun y ↦ ZMod.circDistNat M y ≤ K
  set S₂ : Finset (ZMod M) := (Finset.univ.erase 0).filter fun y ↦ ¬ ZMod.circDistNat M y ≤ K
  have hsplit : ∑ y : ZMod M, f y = f 0 + ∑ y ∈ S₁, f y + ∑ y ∈ S₂, f y := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : ZMod M)),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase 0)
        (fun y ↦ ZMod.circDistNat M y ≤ K), add_assoc]
  have hf0 : (M : ℝ)⁻¹ * f 0 ≤ 1 := by
    have h0 : f 0 = s := by
      dsimp only [f]
      rw [← cyclicDirichletKernel_eq_sum_stdAddChar, cyclicDirichletKernel_zero_arg,
        Complex.norm_natCast]
    rw [h0, inv_mul_le_iff₀ hMpos, mul_one]; exact_mod_cast hsM
  have hS₁ : (M : ℝ)⁻¹ * ∑ y ∈ S₁, f y ≤ 1 := by
    have hcard : S₁.card ≤ 2 * K := by
      have hsub : insert (0 : ZMod M) S₁ ⊆
          Finset.univ.filter fun y : ZMod M ↦ ZMod.circDistNat M y < K + 1 := by
        intro y hy
        simp only [Finset.mem_insert, S₁, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, ne_eq, true_and, and_true] at hy ⊢
        rcases hy with rfl | ⟨_, hyK⟩
        · simp
        · exact Nat.lt_succ_of_le hyK
      have hle := (Finset.card_le_card hsub).trans
        (ZMod.card_circDistNat_lt_le (N := M) (Nat.succ_pos K))
      rw [Finset.card_insert_of_notMem (by simp [S₁] : (0 : ZMod M) ∉ S₁)] at hle
      exact Nat.succ_le_succ_iff.1 (hle.trans_eq (by omega))
    have hsum_le : ∑ y ∈ S₁, f y ≤ (M : ℝ) := by
      calc ∑ y ∈ S₁, f y ≤ ∑ _ ∈ S₁, (s : ℝ) := Finset.sum_le_sum fun y _ ↦ by
            dsimp only [f]; rw [← cyclicDirichletKernel_eq_sum_stdAddChar]
            exact norm_cyclicDirichletKernel_le M s y
        _ = (S₁.card : ℝ) * (s : ℝ) := by simp
        _ ≤ ((2 * K : ℕ) : ℝ) * (s : ℝ) := by gcongr
        _ ≤ (M : ℝ) := by
          norm_cast; calc 2 * K * s = K * (2 * s) := by ring
            _ ≤ M := Nat.div_mul_le_self M (2 * s)
    rwa [inv_mul_le_iff₀ hMpos, mul_one]
  have hS₂ : (M : ℝ)⁻¹ * ∑ y ∈ S₂, f y ≤ 1 + Real.log s := by
    have hS₂_eq : S₂ = (Finset.Icc (K + 1) (M / 2)).biUnion
        (fun k ↦ Finset.univ.filter fun y : ZMod M ↦ ZMod.circDistNat M y = k) := by
      ext y
      simp only [S₂, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and,
        and_true, Finset.mem_biUnion, Finset.mem_Icc]
      refine ⟨fun ⟨_, hy⟩ ↦ ⟨ZMod.circDistNat M y, ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge hy),
        ZMod.circDistNat_le_half y⟩, rfl⟩, ?_⟩
      rintro ⟨k, ⟨hk1, _⟩, hyk⟩
      have hne0 : y ≠ 0 := fun h0 ↦ by
        subst h0; simp only [ZMod.circDistNat_zero] at hyk
        exact Nat.not_succ_le_zero K (hyk ▸ hk1)
      exact ⟨hne0, Nat.not_le.2 (lt_of_lt_of_le (Nat.lt_succ_self K) (hyk ▸ hk1))⟩
    have hdisj : (Finset.Icc (K + 1) (M / 2) : Set ℕ).PairwiseDisjoint
        (fun k ↦ Finset.univ.filter fun y : ZMod M ↦ ZMod.circDistNat M y = k) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun _ h1 h2 ↦
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hshell : ∀ k ∈ Finset.Icc (K + 1) (M / 2),
        ∑ y ∈ Finset.univ.filter (fun y : ZMod M ↦ ZMod.circDistNat M y = k), f y ≤
          (M : ℝ) * (k : ℝ)⁻¹ := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hk_pos_n : 0 < k := lt_of_lt_of_le (Nat.succ_pos K) hk.1
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos_n
      calc
        ∑ y ∈ Finset.univ.filter (fun y : ZMod M ↦ ZMod.circDistNat M y = k), f y
            ≤ ∑ _ ∈ Finset.univ.filter (fun y : ZMod M ↦ ZMod.circDistNat M y = k),
                ((M : ℝ) / (2 * (k : ℝ))) := Finset.sum_le_sum fun y hy ↦ by
              have hyk : ZMod.circDistNat M y = k := (Finset.mem_filter.1 hy).2
              have hy0 : y ≠ 0 := fun h0 ↦ by
                subst h0; simp only [ZMod.circDistNat_zero] at hyk; exact hk_pos_n.ne hyk
              simpa [ZMod.circDist_sub_zero, hyk] using norm_sum_stdAddChar_range_le_div s hy0
        _ = ((Finset.univ.filter (fun y : ZMod M ↦ ZMod.circDistNat M y = k)).card : ℝ) *
              ((M : ℝ) / (2 * (k : ℝ))) := by simp
        _ ≤ (2 : ℝ) * ((M : ℝ) / (2 * (k : ℝ))) := by
            gcongr; exact_mod_cast ZMod.card_circDistNat_eq_le_two (N := M) k
        _ = (M : ℝ) * (k : ℝ)⁻¹ := by field_simp [hkpos.ne']
    have hsum_Icc : (M : ℝ)⁻¹ * ∑ y ∈ S₂, f y ≤ ∑ k ∈ Finset.Icc (K + 1) (M / 2), (k : ℝ)⁻¹ := by
      rw [hS₂_eq, Finset.sum_biUnion hdisj]
      calc (M : ℝ)⁻¹ * ∑ k ∈ Finset.Icc (K + 1) (M / 2),
              ∑ y ∈ Finset.univ.filter (fun y : ZMod M ↦ ZMod.circDistNat M y = k), f y
            ≤ (M : ℝ)⁻¹ * ∑ k ∈ Finset.Icc (K + 1) (M / 2), (M : ℝ) * (k : ℝ)⁻¹ := by
              gcongr; exact hshell _ ‹_›
        _ = ∑ k ∈ Finset.Icc (K + 1) (M / 2), (k : ℝ)⁻¹ := by
          rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
    refine hsum_Icc.trans ?_
    by_cases hKM : K + 1 ≤ M / 2
    · rw [sum_Icc_succ_eq_harmonic_sub (le_trans (Nat.le_succ K) hKM)]
      have hhar1 := harmonic_le_one_add_log (M / 2)
      have hhar2 := log_add_one_le_harmonic K
      have hM2_le : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
        rw [le_div_iff₀ zero_lt_two]; exact_mod_cast Nat.div_mul_le_self M 2
      have hlog1 := Real.log_le_log
        (Nat.cast_pos.2 (lt_of_lt_of_le (Nat.succ_pos K) hKM) : (0 : ℝ) < (M / 2 : ℕ)) hM2_le
      have hKs_le : (M : ℝ) / (2 * (s : ℝ)) ≤ ((K + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self K) (by omega)).le
      have hlog2 := Real.log_le_log (by positivity : (0 : ℝ) < (M : ℝ) / (2 * s)) hKs_le
      have hlog_eq : Real.log ((M : ℝ) / 2) - Real.log ((M : ℝ) / (2 * (s : ℝ))) = Real.log s := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hMpos.ne', hs0]
      linarith
    · rw [Finset.Icc_eq_empty hKM, Finset.sum_empty]
      linarith [Real.log_nonneg (by exact_mod_cast hs1 : (1 : ℝ) ≤ s)]
  rw [hsplit, mul_add, mul_add]; linarith

/-- Uniform 1D logarithmic upper bound on `ZMod M` in terms of `Real.log M`. -/
theorem inv_mul_sum_norm_sum_stdAddChar_le_log_base (M s : ℕ) [NeZero M] (hM : 2 ≤ M)
    (hs1 : 1 ≤ s) (hsM : s ≤ M) :
    (M : ℝ)⁻¹ * ∑ y : ZMod M, ‖∑ u ∈ Finset.range s, ZMod.stdAddChar ((u : ZMod M) * y)‖ ≤
      3 + Real.log M :=
  (inv_mul_sum_norm_sum_stdAddChar_le_log M s hM hs1 hsM).trans <| by gcongr

/-- Uniform 1D logarithmic upper bound for `cyclicDirichletKernel M s` in terms of `Real.log s`. -/
theorem inv_mul_sum_norm_cyclicDirichletKernel_le_log (M s : ℕ) [NeZero M] (hM : 2 ≤ M)
    (hs1 : 1 ≤ s) (hsM : s ≤ M) :
    (M : ℝ)⁻¹ * ∑ y : ZMod M, ‖cyclicDirichletKernel M s y‖ ≤ 3 + Real.log s := by
  simpa only [cyclicDirichletKernel_eq_sum_stdAddChar] using
    inv_mul_sum_norm_sum_stdAddChar_le_log M s hM hs1 hsM

/-- Uniform 1D logarithmic upper bound for `cyclicDirichletKernel M s` in terms of `Real.log M`. -/
theorem inv_mul_sum_norm_cyclicDirichletKernel_le_log_base (M s : ℕ) [NeZero M] (hM : 2 ≤ M)
    (hs1 : 1 ≤ s) (hsM : s ≤ M) :
    (M : ℝ)⁻¹ * ∑ y : ZMod M, ‖cyclicDirichletKernel M s y‖ ≤ 3 + Real.log M :=
  (inv_mul_sum_norm_cyclicDirichletKernel_le_log M s hM hs1 hsM).trans <| by gcongr

/-! ### Section 3: Logarithmic upper bound for Vilenkin Lebesgue constants -/

private lemma exists_radix_le_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ} (hn : 1 ≤ n) :
    ∃ N : ℕ, radix m N ≤ n ∧ n < radix m (N + 1) := by
  have hex : ∃ k, n < radix m k :=
    ⟨n, lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2)) (two_pow_le_radix hm n)⟩
  classical
  have hk_lt : n < radix m (Nat.find hex) := Nat.find_spec hex
  have hkne0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    have h0' := hk_lt; rw [h0, radix_zero] at h0'; omega
  obtain ⟨N, hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero hkne0
  rw [hN_eq] at hk_lt
  exact ⟨N, Nat.not_lt.1 (Nat.find_min hex (by omega)), hk_lt⟩

/-- Explicit absolute constant `2 * (3 / Real.log 2 + 1)` in the Lebesgue constant upper bound. -/
noncomputable def lebesgueConstUpperConst : ℝ :=
  2 * (3 / Real.log 2 + 1)

/-- Definitional unfolding of `Vilenkin.lebesgueConstUpperConst`. -/
theorem lebesgueConstUpperConst_def :
    lebesgueConstUpperConst = 2 * (3 / Real.log 2 + 1) :=
  rfl

/-- Positivity of `Vilenkin.lebesgueConstUpperConst`. -/
theorem lebesgueConstUpperConst_pos : 0 < lebesgueConstUpperConst := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [lebesgueConstUpperConst_def]; positivity

private lemma log_radix_eq_sum_log (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (N : ℕ) :
    Real.log (radix m N) = ∑ j ∈ Finset.range N, Real.log (m j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
    rw [radix_succ, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hmpos N).ne')
      (Nat.cast_ne_zero.2 (radix_ne_zero hmpos N)), Finset.sum_range_succ, ih, add_comm]

/-- Explicit logarithmic upper bound `lebesgueConst m hm n ≤ lebesgueConstUpperConst * Real.log n`
for all `m` (`∀ k, 2 ≤ m k`) and `n ≥ 2`. -/
theorem lebesgueConst_le_upperConst_mul_log (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) {n : ℕ}
    (hn : 2 ≤ n) :
    lebesgueConst m hm n ≤ lebesgueConstUpperConst * Real.log n := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  obtain ⟨N, hMN_le, hn_lt⟩ := exists_radix_le_lt hm (by omega : 1 ≤ n)
  let term : ℕ → Group m → ℝ := fun j x ↦
    ‖dirichletKernel m (radix m j) x *
      ∑ s ∈ Finset.range (digit m n j), rademacher m j x ^ s‖
  have hpt : ∀ x : Group m, ‖dirichletKernel m n x‖ ≤ ∑ j ∈ Finset.range (N + 1), term j x := by
    intro x; rw [dirichletKernel_digit_decomp hm hn_lt x]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hprod_norm : ‖∏ l ∈ Finset.Ico (j + 1) (N + 1), rademacher m l x ^ digit m n l‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun l _ ↦ by rw [norm_pow, norm_rademacher, one_pow]
    dsimp only [term]; rw [mul_assoc, norm_mul, hprod_norm, one_mul]
  have hint_term : ∀ j ∈ Finset.range (N + 1), Integrable (term j) (haarMeasure m hm) := fun j _ ↦
    (integrable_of_dependsOn_range hm (N := j + 1) fun x y hxy ↦ by
      rw [dependsOn_dirichletKernel hm (radix_le_radix hmpos (Nat.le_succ j)) hxy,
        dependsOn_rademacher m j hxy]).norm
  have hL_le : lebesgueConst m hm n ≤
      ∑ j ∈ Finset.range (N + 1), ∫ x, term j x ∂haarMeasure m hm := by
    rw [lebesgueConst_def, ← integral_finsetSum _ hint_term]
    exact integral_mono (integrable_dirichletKernel m hm n).norm
      (integrable_finsetSum _ hint_term) hpt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_nn : 0 ≤ 3 / Real.log 2 + 1 := by positivity
  have hterm_le : ∀ j ∈ Finset.range N,
      ∫ x, term j x ∂haarMeasure m hm ≤ (3 / Real.log 2 + 1) * Real.log (m j) := by
    intro j _
    by_cases hdz : digit m n j = 0
    · have h0 : term j = fun _ ↦ 0 := funext fun x ↦ by simp [term, hdz]
      rw [h0, integral_zero]
      exact mul_nonneg hC_nn (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (hmpos j)))
    · have hd1 : 1 ≤ digit m n j := Nat.one_le_iff_ne_zero.2 hdz
      have hdm : digit m n j ≤ m j := (digit_lt (hmpos j) n).le
      let _ : NeZero (m j) := ⟨(hmpos j).ne'⟩
      have h1 := (norm_sum_rademacher_pow_integral hm j (digit m n j)).le.trans
        (inv_mul_sum_norm_sum_stdAddChar_le_log_base (m j) (digit m n j) (hm j) hd1 hdm)
      have hlog2_le := Real.log_le_log (by norm_num) (by exact_mod_cast hm j : (2 : ℝ) ≤ m j)
      have h3 : 3 ≤ (3 / Real.log 2) * Real.log (m j) := by
        calc 3 = (3 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
          _ ≤ (3 / Real.log 2) * Real.log (m j) := by gcongr
      linarith
  have htop_le : ∫ x, term N x ∂haarMeasure m hm ≤ (3 / Real.log 2 + 1) * Real.log n := by
    have hds : digit m n N = n / radix m N := by
      rw [digit_def, Nat.mod_eq_of_lt]; rw [radix_succ] at hn_lt
      exact (Nat.div_lt_iff_lt_mul (radix_pos hmpos N)).2 hn_lt
    have hd1 : 1 ≤ digit m n N := by rw [hds]; exact Nat.div_pos hMN_le (radix_pos hmpos N)
    have hdm : digit m n N ≤ m N := (digit_lt (hmpos N) n).le
    have hdn : digit m n N ≤ n := by rw [hds]; exact Nat.div_le_self n (radix m N)
    let _ : NeZero (m N) := ⟨(hmpos N).ne'⟩
    have h1 := (norm_sum_rademacher_pow_integral hm N (digit m n N)).le.trans
      (inv_mul_sum_norm_sum_stdAddChar_le_log (m N) (digit m n N) (hm N) hd1 hdm)
    have hlog2_le := Real.log_le_log (by norm_num) (by exact_mod_cast hn : (2 : ℝ) ≤ n)
    have h3 : 3 ≤ (3 / Real.log 2) * Real.log n := by
      calc 3 = (3 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (3 / Real.log 2) * Real.log n := by gcongr
    have hlog_dn :=
      Real.log_le_log (Nat.cast_pos.2 hd1) (by exact_mod_cast hdn : (digit m n N : ℝ) ≤ n)
    linarith
  have hlow_sum : ∑ j ∈ Finset.range N, ∫ x, term j x ∂haarMeasure m hm ≤
      (3 / Real.log 2 + 1) * Real.log n := by
    calc ∑ j ∈ Finset.range N, ∫ x, term j x ∂haarMeasure m hm
        ≤ ∑ j ∈ Finset.range N, (3 / Real.log 2 + 1) * Real.log (m j) := Finset.sum_le_sum hterm_le
      _ = (3 / Real.log 2 + 1) * Real.log (radix m N) := by
        rw [← Finset.mul_sum, log_radix_eq_sum_log m hm N]
      _ ≤ (3 / Real.log 2 + 1) * Real.log n := by gcongr; exact Nat.cast_pos.2 (radix_pos hmpos N)
  rw [Finset.sum_range_succ] at hL_le
  rw [lebesgueConstUpperConst_def]; linarith

/-- Uniform logarithmic upper bound for Vilenkin Lebesgue constants: there exists an absolute
constant `C > 0` independent of `m` and `n` such that `lebesgueConst m hm n ≤ C * Real.log n` for
all `n ≥ 2`. -/
theorem lebesgueConst_le_log :
    ∃ C > 0, ∀ (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ), 2 ≤ n →
      lebesgueConst m hm n ≤ C * Real.log n :=
  ⟨lebesgueConstUpperConst, lebesgueConstUpperConst_pos, fun m hm _ hn ↦
    lebesgueConst_le_upperConst_mul_log m hm hn⟩

/-! ### Section 4: Two-sided Cesàro average bounds for Vilenkin Lebesgue constants -/

private lemma norm_one_sub_stdAddChar_natMul_ge_sqrt_two {M d : ℕ} [NeZero M] {u : ZMod M}
    (hlo : M ≤ 4 * d * ZMod.circDistNat M u) (hhi : 2 * d * ZMod.circDistNat M u ≤ M) :
    Real.sqrt 2 ≤ ‖1 - ZMod.stdAddChar ((d : ZMod M) * u)‖ := by
  set y : ℕ := ZMod.circDistNat M u
  have hMpos_n : 0 < M := NeZero.pos M
  have hdy_lt : d * y < M := by nlinarith
  have hdy_le : d * y ≤ M - d * y := Nat.le_sub_of_add_le (by linarith)
  have hcirc_eq : ZMod.circDistNat M ((d : ZMod M) * u) = d * y := by
    by_cases hle : u.val ≤ M - u.val
    · have hy_eq : y = u.val := by
        change ZMod.circDistNat M u = u.val; rw [ZMod.circDistNat_def, min_eq_left hle]
      have hmul_val : ((d : ZMod M) * u).val = d * y := by
        rw [← ZMod.natCast_zmod_val u, ← hy_eq, ← Nat.cast_mul, ZMod.val_natCast_of_lt hdy_lt]
      rw [ZMod.circDistNat_def, hmul_val, min_eq_left hdy_le]
    · have hu_lt : u.val < M := u.val_lt
      have hu0 : u ≠ 0 := fun h0 ↦ by subst h0; simp at hle
      have hy_eq : y = M - u.val := by
        change ZMod.circDistNat M u = M - u.val; rw [ZMod.circDistNat_def, min_eq_right (by omega)]
      have hneg_val : (-u).val = y := by rw [ZMod.neg_val, ite_eq_right hu0, hy_eq]
      have hmul_val : ((d : ZMod M) * (-u)).val = d * y := by
        rw [← ZMod.natCast_zmod_val (-u), hneg_val, ← Nat.cast_mul, ZMod.val_natCast_of_lt hdy_lt]
      rw [← ZMod.circDistNat_neg ((d : ZMod M) * u),
        show -((d : ZMod M) * u) = (d : ZMod M) * (-u) by ring, ZMod.circDistNat_def, hmul_val,
        min_eq_left hdy_le]
  rw [ZMod.norm_one_sub_stdAddChar_eq_two_mul_sin, ZMod.circDist_sub_zero, hcirc_eq, Nat.cast_mul]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hMpos_n
  set θ : ℝ := Real.pi * ((d : ℝ) * (y : ℝ)) / (M : ℝ)
  have hθ_lo : Real.pi / 4 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by norm_num) hMpos]
    have hlo_r : (M : ℝ) ≤ 4 * (d : ℝ) * (y : ℝ) := by exact_mod_cast hlo
    nlinarith [Real.pi_pos]
  have hθ_hi : θ ≤ Real.pi / 2 := by
    dsimp only [θ]; rw [div_le_div_iff₀ hMpos (by norm_num)]
    have hhi_r : 2 * (d : ℝ) * (y : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhi
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4) hθ_hi hθ_lo
  rw [Real.sin_pi_div_four] at hsin; linarith

private lemma exists_shift_norm_one_sub_ge_sqrt_two (M : ℕ) [NeZero M] {u : ZMod M} (hu : u ≠ 0) :
    ∃ d : ℕ, 1 ≤ d ∧ 2 * d * ZMod.circDistNat M u ≤ M ∧
      Real.sqrt 2 ≤ ‖1 - ZMod.stdAddChar u ^ d‖ ∧
      (∀ s : ℕ, 2 ≤ s → M ≤ s * ZMod.circDistNat M u → 2 * d ≤ s) := by
  set y : ℕ := ZMod.circDistNat M u
  have hy_pos : 1 ≤ y := Nat.pos_of_ne_zero fun h ↦ hu ((ZMod.circDistNat_eq_zero_iff u).1 h)
  have hy_half : 2 * y ≤ M := ZMod.two_mul_circDistNat_le u
  let d : ℕ := if M < 4 * y then 1 else M / (2 * y)
  have hd1 : 1 ≤ d := by
    dsimp only [d]; split_ifs
    · exact le_rfl
    · exact le_trans (by omega : 1 ≤ 2) ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))
  have hd_hi : 2 * d * y ≤ M := by
    dsimp only [d]; split_ifs
    · simpa using hy_half
    · calc 2 * (M / (2 * y)) * y = (M / (2 * y)) * (2 * y) := by ring
        _ ≤ M := Nat.div_mul_le_self M (2 * y)
  have hd_lo : M ≤ 4 * d * y := by
    dsimp only [d]; split_ifs with h
    · omega
    · have h2y : 0 < 2 * y := by omega
      have hlt : M < (M / (2 * y) + 1) * (2 * y) := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) h2y
      have hge2 : 2 ≤ M / (2 * y) := (Nat.le_div_iff_mul_le h2y).2 (by omega)
      nlinarith
  have hd_s : ∀ s : ℕ, 2 ≤ s → M ≤ s * y → 2 * d ≤ s := fun s hs2 hsy ↦ by
    dsimp only [d]; split_ifs
    · omega
    · have hdiv : M / (2 * y) ≤ s / 2 := by
        calc M / (2 * y) ≤ (s * y) / (2 * y) := Nat.div_le_div_right hsy
          _ = s / 2 := by rw [mul_comm 2 y, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel s hy_pos]
      omega
  refine ⟨d, hd1, hd_hi, ?_, hd_s⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  exact norm_one_sub_stdAddChar_natMul_ge_sqrt_two hd_lo hd_hi

private lemma single_norm_add_mul_ge {z₀ R₀ ω : ℂ} {k : ℕ} (hω : ‖ω‖ = 1)
    (hR : ‖R₀‖ ≤ (1 / 2) * ‖z₀‖) : (1 / 2) * ‖z₀‖ ≤ ‖z₀ + R₀ * ω ^ k‖ := by
  have htri : ‖z₀‖ ≤ ‖z₀ + R₀ * ω ^ k‖ + ‖R₀ * ω ^ k‖ := by
    simpa [add_sub_cancel_right] using norm_sub_le (z₀ + R₀ * ω ^ k) (R₀ * ω ^ k)
  rw [norm_mul, norm_pow, hω, one_pow, mul_one] at htri; linarith

private lemma pair_norm_add_mul_ge {z₀ R₀ ω : ℂ} {d k : ℕ} (hω : ‖ω‖ = 1)
    (hd : Real.sqrt 2 ≤ ‖1 - ω ^ d‖) (hR : (1 / 2) * ‖z₀‖ < ‖R₀‖) :
    (Real.sqrt 2 / 2) * ‖z₀‖ ≤ ‖z₀ + R₀ * ω ^ k‖ + ‖z₀ + R₀ * ω ^ (k + d)‖ := by
  have h1 : (z₀ + R₀ * ω ^ k) - (z₀ + R₀ * ω ^ (k + d)) = R₀ * ω ^ k * (1 - ω ^ d) := by
    rw [pow_add]; ring
  have hnorm : ‖(z₀ + R₀ * ω ^ k) - (z₀ + R₀ * ω ^ (k + d))‖ = ‖R₀‖ * ‖1 - ω ^ d‖ := by
    rw [h1, norm_mul, norm_mul, norm_pow, hω, one_pow, mul_one]
  calc (Real.sqrt 2 / 2) * ‖z₀‖ = ((1 / 2) * ‖z₀‖) * Real.sqrt 2 := by ring
    _ ≤ ‖R₀‖ * ‖1 - ω ^ d‖ := by gcongr
    _ ≤ ‖z₀ + R₀ * ω ^ k‖ + ‖z₀ + R₀ * ω ^ (k + d)‖ := hnorm ▸ norm_sub_le _ _

private lemma sum_range_norm_add_mul_ge {M d : ℕ} (hM : 0 < M) (z₀ R₀ ω : ℂ) (hω : ‖ω‖ = 1)
    (hωM : ω ^ M = 1) (hd : Real.sqrt 2 ≤ ‖1 - ω ^ d‖) :
    (Real.sqrt 2 / 4) * (M : ℝ) * ‖z₀‖ ≤ ∑ k ∈ Finset.range M, ‖z₀ + R₀ * ω ^ k‖ := by
  have hsqrt_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  by_cases hR : ‖R₀‖ ≤ (1 / 2) * ‖z₀‖
  · calc (Real.sqrt 2 / 4) * (M : ℝ) * ‖z₀‖ ≤ (1 / 2) * (M : ℝ) * ‖z₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (norm_nonneg _)
      _ = ∑ _ ∈ Finset.range M, ((1 / 2) * ‖z₀‖) := by simp [mul_assoc, mul_left_comm]
      _ ≤ ∑ k ∈ Finset.range M, ‖z₀ + R₀ * ω ^ k‖ :=
        Finset.sum_le_sum fun _ _ ↦ single_norm_add_mul_ge hω hR
  · push Not at hR
    have hpow_mod : ∀ a : ℕ, ω ^ (a % M) = ω ^ a := fun a ↦ by
      conv_rhs => rw [← Nat.div_add_mod a M, pow_add, pow_mul, hωM, one_pow, one_mul]
    have hshift : ∑ k ∈ Finset.range M, ‖z₀ + R₀ * ω ^ (k + d)‖ =
        ∑ k ∈ Finset.range M, ‖z₀ + R₀ * ω ^ k‖ := by
      let _ : NeZero M := ⟨hM.ne'⟩
      have h1 : ∑ k ∈ Finset.range M, ‖z₀ + R₀ * ω ^ (k + d)‖ =
          ∑ y : ZMod M, ‖z₀ + R₀ * ω ^ (y.val + d)‖ := by
        rw [← sum_range_zmod_eq M fun y ↦ ‖z₀ + R₀ * ω ^ (y.val + d)‖]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
      have h2 : ∑ y : ZMod M, ‖z₀ + R₀ * ω ^ y.val‖ = ∑ k ∈ Finset.range M, ‖z₀ + R₀ * ω ^ k‖ := by
        rw [← sum_range_zmod_eq M fun y ↦ ‖z₀ + R₀ * ω ^ y.val‖]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
      rw [h1, ← h2]
      refine Fintype.sum_equiv (Equiv.addRight (d : ZMod M)) _ _ fun y ↦ ?_
      rw [Equiv.coe_addRight, ← hpow_mod (y.val + d), ← hpow_mod (y + (d : ZMod M)).val]
      congr 4; rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_mod]
    have h2sum :
        (Real.sqrt 2 / 2) * (M : ℝ) * ‖z₀‖ ≤ 2 * ∑ k ∈ Finset.range M, ‖z₀ + R₀ * ω ^ k‖ := by
      calc (Real.sqrt 2 / 2) * (M : ℝ) * ‖z₀‖ =
            ∑ _ ∈ Finset.range M, ((Real.sqrt 2 / 2) * ‖z₀‖) := by simp [mul_assoc, mul_left_comm]
        _ ≤ ∑ k ∈ Finset.range M, (‖z₀ + R₀ * ω ^ k‖ + ‖z₀ + R₀ * ω ^ (k + d)‖) :=
          Finset.sum_le_sum fun k _ ↦ pair_norm_add_mul_ge hω hd hR
        _ = 2 * ∑ k ∈ Finset.range M, ‖z₀ + R₀ * ω ^ k‖ := by
          rw [Finset.sum_add_distrib, hshift, two_mul]
    linarith

private lemma sum_range_norm_add_mul_ge_partial {s d : ℕ} (hds : 2 * d ≤ s)
    (z₀ R₀ ω : ℂ) (hω : ‖ω‖ = 1) (hd : Real.sqrt 2 ≤ ‖1 - ω ^ d‖) :
    (Real.sqrt 2 / 8) * (s : ℝ) * ‖z₀‖ ≤ ∑ k ∈ Finset.range s, ‖z₀ + R₀ * ω ^ k‖ := by
  have hsqrt_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  by_cases hR : ‖R₀‖ ≤ (1 / 2) * ‖z₀‖
  · calc (Real.sqrt 2 / 8) * (s : ℝ) * ‖z₀‖ ≤ (1 / 2) * (s : ℝ) * ‖z₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (norm_nonneg _)
      _ = ∑ _ ∈ Finset.range s, ((1 / 2) * ‖z₀‖) := by simp [mul_assoc, mul_left_comm]
      _ ≤ ∑ k ∈ Finset.range s, ‖z₀ + R₀ * ω ^ k‖ :=
        Finset.sum_le_sum fun _ _ ↦ single_norm_add_mul_ge hω hR
  · push Not at hR
    have hsub1 : ∑ k ∈ Finset.range (s - d), ‖z₀ + R₀ * ω ^ k‖ ≤
        ∑ k ∈ Finset.range s, ‖z₀ + R₀ * ω ^ k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le s d))
        fun _ _ _ ↦ norm_nonneg _
    have hsub2 : ∑ k ∈ Finset.range (s - d), ‖z₀ + R₀ * ω ^ (k + d)‖ ≤
        ∑ k ∈ Finset.range s, ‖z₀ + R₀ * ω ^ k‖ := by
      have himg : ∑ m ∈ (Finset.range (s - d)).image (· + d), ‖z₀ + R₀ * ω ^ m‖ =
          ∑ k ∈ Finset.range (s - d), ‖z₀ + R₀ * ω ^ (k + d)‖ :=
        Finset.sum_image fun _ _ _ _ hab ↦ Nat.add_right_cancel hab
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦ norm_nonneg _
      rcases Finset.mem_image.1 hm with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢; omega
    have hhalf : (s : ℝ) / 2 ≤ ((s - d : ℕ) : ℝ) := by
      rw [div_le_iff₀ zero_lt_two]; exact_mod_cast (by omega : s ≤ (s - d) * 2)
    have h2sum :
        (Real.sqrt 2 / 4) * (s : ℝ) * ‖z₀‖ ≤ 2 * ∑ k ∈ Finset.range s, ‖z₀ + R₀ * ω ^ k‖ := by
      calc (Real.sqrt 2 / 4) * (s : ℝ) * ‖z₀‖ =
            ((s : ℝ) / 2) * ((Real.sqrt 2 / 2) * ‖z₀‖) := by ring
        _ ≤ ((s - d : ℕ) : ℝ) * ((Real.sqrt 2 / 2) * ‖z₀‖) :=
          mul_le_mul_of_nonneg_right hhalf
            (mul_nonneg (div_nonneg (Real.sqrt_nonneg 2) (by norm_num)) (norm_nonneg z₀))
        _ = ∑ _ ∈ Finset.range (s - d), ((Real.sqrt 2 / 2) * ‖z₀‖) := by simp
        _ ≤ ∑ k ∈ Finset.range (s - d), (‖z₀ + R₀ * ω ^ k‖ + ‖z₀ + R₀ * ω ^ (k + d)‖) :=
          Finset.sum_le_sum fun k _ ↦ pair_norm_add_mul_ge hω hd hR
        _ ≤ 2 * ∑ k ∈ Finset.range s, ‖z₀ + R₀ * ω ^ k‖ := by rw [Finset.sum_add_distrib]; linarith
    linarith

private lemma digit_triple_decomp {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) {j r kj q : ℕ}
    (hr : r < radix m j) (hkj : kj < m j) :
    (∀ l ≥ j + 1, digit m (r + kj * radix m j + q * radix m (j + 1)) l =
      digit m (q * radix m (j + 1)) l) ∧
    digit m (r + kj * radix m j + q * radix m (j + 1)) j = kj ∧
    (∀ l < j, digit m (r + kj * radix m j + q * radix m (j + 1)) l = digit m r l) := by
  have hlt1 : r + kj * radix m j < radix m (j + 1) := by
    rw [radix_succ]
    calc r + kj * radix m j < radix m j + kj * radix m j := by omega
      _ = (kj + 1) * radix m j := by ring
      _ ≤ m j * radix m j := Nat.mul_le_mul_right _ hkj
  refine ⟨fun l hl ↦ ?_, ?_, fun l hl ↦ ?_⟩
  · obtain ⟨c, hc⟩ := radix_dvd_of_le m hl
    rw [digit_def, digit_def, hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (radix_pos hm (j + 1)), Nat.div_eq_of_lt hlt1, zero_add,
      Nat.mul_div_left _ (radix_pos hm (j + 1))]
  · have heq : r + kj * radix m j + q * radix m (j + 1) = r + (kj + q * m j) * radix m j := by
      rw [radix_succ]; ring
    rw [digit_def, heq, Nat.add_mul_div_right _ _ (radix_pos hm j), Nat.div_eq_of_lt hr, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkj]
  · obtain ⟨t, ht⟩ := radix_dvd_of_le m hl
    have heq : r + kj * radix m j + q * radix m (j + 1) =
        r + (kj * t + q * m j * t) * m l * radix m l := by rw [radix_succ, ht, radix_succ]; ring
    rw [digit_def, heq, Nat.add_mul_div_right _ _ (radix_pos hm l), Nat.add_mul_mod_self_right]; rfl

private lemma norm_dirichletKernel_on_annulus {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {j N r kj q : ℕ}
    (hj : j ≤ N) (hr : r < radix m j) (hkj : kj < m j)
    (hlt : r + kj * radix m j + q * radix m (j + 1) < radix m (N + 1))
    {x : Group m} (hxj : x ∈ zeroCylinder m j) (hxj1 : x ∉ zeroCylinder m (j + 1)) :
    ‖dirichletKernel m (r + kj * radix m j + q * radix m (j + 1)) x‖ =
      ‖(radix m j : ℂ) / (1 - rademacher m j x) +
        ((r : ℂ) - (radix m j : ℂ) / (1 - rademacher m j x)) * rademacher m j x ^ kj‖ := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  obtain ⟨hd_hi, hd_self, hd_lo⟩ := digit_triple_decomp hmpos hr hkj
  set k : ℕ := r + kj * radix m j + q * radix m (j + 1)
  set ω : ℂ := rademacher m j x
  set Φ : ℂ := ∏ l ∈ Finset.Ico (j + 1) (N + 1), rademacher m l x ^ digit m (q * radix m (j + 1)) l
  have hxj_ne0 : x j ≠ 0 := fun h0 ↦ hxj1 (by rw [zeroCylinder_succ]; exact ⟨hxj, h0⟩)
  have hω_ne1 : ω ≠ 1 := by
    let _ : NeZero (m j) := ⟨(hmpos j).ne'⟩
    dsimp only [ω]; rw [rademacher_eq_stdAddChar]
    exact fun h1 ↦ hxj_ne0 <| ZMod.injective_stdAddChar
      (h1.trans (AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m j))).symm)
  have h1ω_ne : 1 - ω ≠ 0 := sub_ne_zero.2 hω_ne1.symm
  have hrad_one : ∀ l < j, rademacher m l x = 1 := fun l hl ↦ by
    simp [rademacher_def, mem_zeroCylinder_iff.1 hxj l hl]
  have hDk_eq : dirichletKernel m k x =
      Φ * ((radix m j : ℂ) / (1 - ω) + ((r : ℂ) - (radix m j : ℂ) / (1 - ω)) * ω ^ kj) := by
    rw [dirichletKernel_digit_decomp hm hlt x]
    let term : ℕ → ℂ := fun i ↦
      (∏ l ∈ Finset.Ico (i + 1) (N + 1), rademacher m l x ^ digit m k l) *
        dirichletKernel m (radix m i) x * ∑ s ∈ Finset.range (digit m k i), rademacher m i x ^ s
    have hsplit : ∑ i ∈ Finset.range (N + 1), term i = (∑ i ∈ Finset.range j, term i) + term j := by
      have hIco : Finset.range (N + 1) = Finset.range (j + 1) ∪ Finset.Ico (j + 1) (N + 1) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) (N + 1)) :=
        Finset.disjoint_left.2 fun i h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hhi0 : ∑ i ∈ Finset.Ico (j + 1) (N + 1), term i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hnot : x ∉ zeroCylinder m i := fun hxi ↦
          hxj1 (zeroCylinder_anti (Finset.mem_Ico.1 hi).1 hxi)
        simp [term, dirichletKernel_radix_of_notMem hm hnot]
      rw [hIco, Finset.sum_union hdisj, hhi0, add_zero, Finset.sum_range_succ]
    have hprod_hi : ∏ l ∈ Finset.Ico (j + 1) (N + 1), rademacher m l x ^ digit m k l = Φ :=
      Finset.prod_congr rfl fun l hl ↦ by rw [hd_hi l (Finset.mem_Ico.1 hl).1]
    have hlow : ∑ i ∈ Finset.range j, term i = Φ * ω ^ kj * (r : ℂ) := by
      have hterm : ∀ i ∈ Finset.range j,
          term i = Φ * ω ^ kj * ((digit m r i : ℂ) * (radix m i : ℂ)) := by
        intro i hi; have hij : i < j := Finset.mem_range.1 hi
        have hIco_split : Finset.Ico (i + 1) (N + 1) =
            Finset.Ico (i + 1) j ∪ insert j (Finset.Ico (j + 1) (N + 1)) := by
          ext l; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
        have hdisj1 : Disjoint (Finset.Ico (i + 1) j) (insert j (Finset.Ico (j + 1) (N + 1))) :=
          Finset.disjoint_left.2 fun l h1 h2 ↦ by
            simp only [Finset.mem_Ico, Finset.mem_insert] at h1 h2; omega
        have hprod_low : ∏ l ∈ Finset.Ico (i + 1) j, rademacher m l x ^ digit m k l = 1 :=
          Finset.prod_eq_one fun l hl ↦ by rw [hrad_one l (Finset.mem_Ico.1 hl).2, one_pow]
        dsimp only [term]
        rw [hIco_split, Finset.prod_union hdisj1, Finset.prod_insert (by simp), hprod_low,
          hprod_hi, one_mul, hd_self,
          dirichletKernel_radix_of_mem hm (zeroCylinder_anti hij.le hxj),
          hrad_one i hij, hd_lo i hij]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum_r : ∑ i ∈ Finset.range j, (digit m r i : ℂ) * (radix m i : ℂ) = (r : ℂ) := by
        exact_mod_cast sum_digit_mul_radix_eq hmpos hr
      rw [hsum_r]
    have hmid : term j = Φ * (radix m j : ℂ) * ((1 - ω ^ kj) / (1 - ω)) := by
      have hgeom : ∑ s ∈ Finset.range kj, ω ^ s = (1 - ω ^ kj) / (1 - ω) := by
        rw [geom_sum_eq hω_ne1]; field_simp [h1ω_ne, sub_ne_zero.2 hω_ne1]; ring
      dsimp only [term]; rw [hprod_hi, hd_self, dirichletKernel_radix_of_mem hm hxj, hgeom]
    rw [hsplit, hlow, hmid]; field_simp [h1ω_ne]; ring
  have hΦ_norm : ‖Φ‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun l _ ↦ by rw [norm_pow, norm_rademacher, one_pow]
  rw [hDk_eq, norm_mul, hΦ_norm, one_mul]

private lemma sum_Icc_inv_le_zmod_inv_norm (M a : ℕ) (hM : 2 ≤ M) (ha : 1 ≤ a)
    {P : ZMod M → Prop} [DecidablePred P]
    (hP : ∀ k ∈ Finset.Icc a (M / 2), P (k : ZMod M)) :
    (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.Icc a (M / 2), (k : ℝ)⁻¹ ≤
      (let _ : NeZero M := ⟨by omega⟩
       (M : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter P, ‖1 - ZMod.stdAddChar y‖⁻¹) := by
  let _ : NeZero M := ⟨by omega⟩
  have hMpos : (0 : ℝ) < M := by positivity
  have hsub : ∑ k ∈ Finset.Icc a (M / 2), ‖1 - ZMod.stdAddChar (k : ZMod M)‖⁻¹ ≤
      ∑ y ∈ Finset.univ.filter P, ‖1 - ZMod.stdAddChar y‖⁻¹ := by
    have himg : ∑ k ∈ Finset.Icc a (M / 2), ‖1 - ZMod.stdAddChar (k : ZMod M)‖⁻¹ =
        ∑ y ∈ (Finset.Icc a (M / 2)).image (fun k : ℕ ↦ (k : ZMod M)),
          ‖1 - ZMod.stdAddChar y‖⁻¹ := by
      rw [Finset.sum_image]
      intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_)
      fun _ _ _ ↦ inv_nonneg.2 (norm_nonneg _)
    rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP k hk⟩
  calc (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.Icc a (M / 2), (k : ℝ)⁻¹
      = (M : ℝ)⁻¹ * ∑ k ∈ Finset.Icc a (M / 2), (M : ℝ) / (2 * Real.pi * (k : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hMpos.ne', Real.pi_ne_zero]
    _ ≤ (M : ℝ)⁻¹ * ∑ k ∈ Finset.Icc a (M / 2), ‖1 - ZMod.stdAddChar (k : ZMod M)‖⁻¹ := by
        gcongr with k hk; rw [Finset.mem_Icc] at hk
        have hkne0 : (k : ZMod M) ≠ 0 := fun h0 ↦ by
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
        have h1_pos : 0 < ‖1 - ZMod.stdAddChar (k : ZMod M)‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun h1 ↦ hkne0 <| ZMod.injective_stdAddChar <| by
            simpa using h1.symm)
        have hup := ZMod.norm_one_sub_stdAddChar_le (k : ZMod M)
        rw [ZMod.circDist_sub_zero, ZMod.circDistNat_def, ZMod.val_natCast_of_lt (by omega),
          min_eq_left (by omega)] at hup
        exact (inv_div (2 * Real.pi * (k : ℝ)) (M : ℝ)).symm.le.trans
          (inv_anti₀ h1_pos (hup.trans_eq (by ring)))
    _ ≤ (M : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter P, ‖1 - ZMod.stdAddChar y‖⁻¹ := by gcongr

private lemma inv_mul_sum_zmod_inv_norm_ge (M : ℕ) (hM : 2 ≤ M) :
    Real.log M / (4 * Real.pi) ≤
      (let _ : NeZero M := ⟨by omega⟩
       (M : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : ZMod M ↦ y ≠ 0),
         ‖1 - ZMod.stdAddChar y‖⁻¹) := by
  let _ : NeZero M := ⟨by omega⟩
  have h1 := sum_Icc_inv_le_zmod_inv_norm M 1 hM le_rfl (P := fun y : ZMod M ↦ y ≠ 0)
    fun k hk h0 ↦ by
      rw [Finset.mem_Icc] at hk
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have hhar : (1 / 2 : ℝ) * Real.log M ≤ (harmonic (M / 2) : ℝ) := by
    have hsq : (M : ℝ) ≤ ((M / 2 + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (by have h2 : 2 ≤ M / 2 + 1 := by omega
                         have hmul : M < 2 * (M / 2 + 1) := by omega
                         nlinarith : M ≤ (M / 2 + 1) ^ 2)
    have hlog_sq := Real.log_le_log (by positivity : (0 : ℝ) < M) hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_sq
    linarith [log_add_one_le_harmonic (M / 2)]
  have hsum_eq : ∑ k ∈ Finset.Icc 1 (M / 2), (k : ℝ)⁻¹ = (harmonic (M / 2) : ℝ) := by
    simp [harmonic_eq_sum_Icc]
  rw [hsum_eq] at h1
  calc Real.log M / (4 * Real.pi) = (2 * Real.pi)⁻¹ * ((1 / 2 : ℝ) * Real.log M) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * (harmonic (M / 2) : ℝ) := by gcongr
    _ ≤ _ := h1

private lemma inv_mul_sum_zmod_inv_norm_ge_of_lt (M s : ℕ) (hM : 2 ≤ M) (hs : 8 ≤ s)
    (hsM : s < M) :
    Real.log s / (16 * Real.pi) ≤
      (let _ : NeZero M := ⟨by omega⟩
       (M : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : ZMod M ↦ M ≤ s * ZMod.circDistNat M y),
         ‖1 - ZMod.stdAddChar y‖⁻¹) := by
  let _ : NeZero M := ⟨by omega⟩
  have h1 := sum_Icc_inv_le_zmod_inv_norm M (M / s + 1) hM (Nat.succ_pos _)
    (P := fun y : ZMod M ↦ M ≤ s * ZMod.circDistNat M y) fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have h8 : M / s ≤ M / 8 := Nat.div_le_div_left hs (by omega)
      have hkM : k < M := by omega
      rw [ZMod.circDistNat_def, ZMod.val_natCast_of_lt hkM, min_eq_left (by omega)]
      have hlt : M < (M / s + 1) * s := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
      nlinarith
  rw [sum_Icc_succ_eq_harmonic_sub (Nat.div_le_div_left (by omega) (by omega))] at h1
  have hhar_hi := log_add_one_le_harmonic (M / 2)
  have hhar_lo := harmonic_le_one_add_log (M / s)
  have hM2_le : (M : ℝ) / 2 ≤ ((M / 2 + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ zero_lt_two]; exact_mod_cast (by omega : M ≤ (M / 2 + 1) * 2)
  have hMs_pos : 1 ≤ M / s := Nat.div_pos hsM.le (by omega)
  have hMs_le : ((M / s : ℕ) : ℝ) ≤ (M : ℝ) / s := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self M s
  have hlog1 := Real.log_le_log (by positivity) hM2_le
  have hlog2 := Real.log_le_log (Nat.cast_pos.2 hMs_pos) hMs_le
  have hlog_eq : Real.log ((M : ℝ) / 2) - Real.log ((M : ℝ) / s) = Real.log s - Real.log 2 := by
    rw [← Real.log_div (by positivity) (by positivity),
      show ((M : ℝ) / 2) / ((M : ℝ) / s) = (s : ℝ) / 2 by
        have hM0 : (M : ℝ) ≠ 0 := by positivity
        field_simp [hM0],
      Real.log_div (by positivity) (by norm_num)]
  have hlog6 : Real.log 2 + 1 ≤ Real.log 6 := by
    rw [show Real.log 2 + 1 = Real.log (2 * Real.exp 1) by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]]
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_one_lt_three])
  have hlog8 : Real.log 6 ≤ (7 / 8 : ℝ) * Real.log s := by
    have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (6 : ℝ) ^ 8)
      (by norm_num : (6 : ℝ) ^ 8 ≤ (8 : ℝ) ^ 7)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog_pow
    have hlogs := Real.log_le_log (by norm_num) (by exact_mod_cast hs : (8 : ℝ) ≤ s)
    linarith
  have hdiff : (1 / 8 : ℝ) * Real.log s ≤ (harmonic (M / 2) : ℝ) - (harmonic (M / s) : ℝ) := by
    linarith
  calc Real.log s / (16 * Real.pi) = (2 * Real.pi)⁻¹ * ((1 / 8 : ℝ) * Real.log s) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * ((harmonic (M / 2) : ℝ) - (harmonic (M / s) : ℝ)) := by gcongr
    _ ≤ _ := h1

private lemma sum_range_mul_radix_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) (s M : ℕ) :
    ∑ k ∈ Finset.range (s * M), f k =
      ∑ q ∈ Finset.range s, ∑ r ∈ Finset.range M, f (r + q * M) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [add_comm]

private lemma setIntegral_zeroCylinder_ite_inv_norm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (j : ℕ) (P : ZMod (m j) → Prop) [DecidablePred P] (C : ℝ) :
    ∫ x in zeroCylinder m j,
        (if P (x j) then C * (radix m j : ℝ) * ‖1 - rademacher m j x‖⁻¹ else 0)
      ∂haarMeasure m hm =
      (let _ : NeZero (m j) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm j))⟩
       C * ((m j : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter P, ‖1 - ZMod.stdAddChar y‖⁻¹)) := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  let _ : NeZero (m j) := ⟨(hmpos j).ne'⟩
  let g : Group m → ℝ := fun x ↦
    if P (x j) then C * (radix m j : ℝ) * ‖1 - rademacher m j x‖⁻¹ else 0
  have hg_dep : DependsOn g (Finset.range (j + 1)) := fun x y hxy ↦ by
    have hxj : x j = y j := hxy j (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_self j)))
    dsimp only [g]; rw [hxj, dependsOn_rademacher m j hxy]
  change ∫ x in zeroCylinder m j, g x ∂haarMeasure m hm = _
  rw [setIntegral_zeroCylinder_of_dependsOn_range hm hg_dep, smul_eq_mul, radix_succ,
    Nat.cast_mul, mul_inv]
  have hterm : ∀ a ∈ Finset.range (m j),
      g (fun k ↦ if k = j then (a : ZMod (m k)) else 0) =
        if P (a : ZMod (m j)) then C * (radix m j : ℝ) * ‖1 - ZMod.stdAddChar (a : ZMod (m j))‖⁻¹
        else 0 := fun a _ ↦ by simp only [g, rademacher_eq_stdAddChar, ite_true]
  rw [Finset.sum_congr rfl hterm,
    sum_range_zmod_eq (m j) fun y : ZMod (m j) ↦
      if P y then C * (radix m j : ℝ) * ‖1 - ZMod.stdAddChar y‖⁻¹ else 0]
  have hsum_filt :
      (∑ y : ZMod (m j), if P y then C * (radix m j : ℝ) * ‖1 - ZMod.stdAddChar y‖⁻¹ else 0) =
        C * (radix m j : ℝ) * ∑ y ∈ Finset.univ.filter P, ‖1 - ZMod.stdAddChar y‖⁻¹ := by
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hsum_filt]
  have hMj0 : (radix m j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (radix_ne_zero hmpos j)
  field_simp [hMj0]

private lemma block_integral_le_cesaro {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n N s : ℕ}
    (hMN_le : radix m N ≤ n) (hs_def : s = n / radix m N) {L : ℝ} (hL : 0 ≤ L)
    (hI : L * ((s * radix m N : ℕ) : ℝ) ≤
      ∫ x, ∑ k ∈ Finset.range (s * radix m N), ‖dirichletKernel m k x‖ ∂haarMeasure m hm) :
    (1 / 2 : ℝ) * L ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  have hs1 : 1 ≤ s := by rw [hs_def]; exact Nat.div_pos hMN_le (radix_pos hmpos N)
  have hsMN_le : s * radix m N ≤ n := by rw [hs_def]; exact Nat.div_mul_le_self n (radix m N)
  have hsum_eq_int : ∑ k ∈ Finset.range (s * radix m N), lebesgueConst m hm k =
      ∫ x, ∑ k ∈ Finset.range (s * radix m N), ‖dirichletKernel m k x‖ ∂haarMeasure m hm := by
    simp only [lebesgueConst_def]
    exact (integral_finsetSum _ fun k _ ↦ (integrable_dirichletKernel m hm k).norm).symm
  have hsum_range_le : ∑ k ∈ Finset.range (s * radix m N), lebesgueConst m hm k ≤
      ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k := by
    cases hK : s * radix m N with
    | zero => exfalso; have := Nat.mul_pos hs1 (radix_pos hmpos N); omega
    | succ K =>
      rw [hK] at hsMN_le
      have h0 : ∑ k ∈ Finset.range (K + 1), lebesgueConst m hm k =
          ∑ k ∈ Finset.Icc 1 K, lebesgueConst m hm k := by
        rw [Finset.sum_range_succ', lebesgueConst_zero, add_zero]
        refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ heq; exact Nat.add_right_cancel heq
        · intro m' hm'; rw [Finset.mem_coe, Finset.mem_Icc] at hm'
          exact ⟨m' - 1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), by dsimp only; omega⟩
      rw [h0]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun _ _ _ ↦ lebesgueConst_nonneg m hm _
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (lt_of_lt_of_le (radix_pos hmpos N) hMN_le)
  have hrem : n < (s + 1) * radix m N := by
    have h := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (n / radix m N)) (radix_pos hmpos N)
    rwa [← hs_def] at h
  have hratio : (1 / 2 : ℝ) ≤ (n : ℝ)⁻¹ * ((s * radix m N : ℕ) : ℝ) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hnpos]
    have h2n : (n : ℝ) ≤ 2 * ((s * radix m N : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : n ≤ 2 * (s * radix m N))
    linarith
  have hle : L * ((s * radix m N : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k :=
    hI.trans (hsum_eq_int ▸ hsum_range_le)
  calc (1 / 2 : ℝ) * L ≤ ((n : ℝ)⁻¹ * ((s * radix m N : ℕ) : ℝ)) * L := by gcongr
    _ = (n : ℝ)⁻¹ * (L * ((s * radix m N : ℕ) : ℝ)) := by ring
    _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k := by gcongr

private lemma cesaro_lower_of_log_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n N s : ℕ}
    (hMN_le : radix m N ≤ n) (hn_lt : n < radix m (N + 1)) (hs_def : s = n / radix m N) :
    (Real.sqrt 2 / (32 * Real.pi)) * Real.log (radix m N) ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  have hsmN : s < m N := by
    rw [radix_succ] at hn_lt; rw [hs_def]; exact (Nat.div_lt_iff_lt_mul (radix_pos hmpos N)).2 hn_lt
  let F : Group m → ℝ := fun x ↦ ∑ k ∈ Finset.range (s * radix m N), ‖dirichletKernel m k x‖
  have hF_int : Integrable F (haarMeasure m hm) :=
    integrable_finsetSum _ fun k _ ↦ (integrable_dirichletKernel m hm k).norm
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let A : ℕ → Set (Group m) := fun j ↦ zeroCylinder m j \ zeroCylinder m (j + 1)
  have hAm : ∀ j, MeasurableSet (A j) := fun j ↦
    (measurableSet_zeroCylinder m j).diff (measurableSet_zeroCylinder m (j + 1))
  have hAdisj : (Finset.range N : Set ℕ).PairwiseDisjoint A := fun j₁ _ j₂ _ hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ hx1.2 (zeroCylinder_anti h hx2.1)
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ hx2.2 (zeroCylinder_anti h hx1.1)
  let C : ℝ := (Real.sqrt 2 / 4) * ((s * radix m N : ℕ) : ℝ)
  have hj_bound : ∀ j ∈ Finset.range N,
      (Real.sqrt 2 / (16 * Real.pi)) * Real.log (m j) * ((s * radix m N : ℕ) : ℝ) ≤
        ∫ x in A j, F x ∂haarMeasure m hm := by
    intro j hj; have hjN : j < N := Finset.mem_range.1 hj
    obtain ⟨t, ht⟩ := radix_dvd_of_le m (by omega : j + 1 ≤ N)
    let Q := s * t
    have hQ : Q * radix m (j + 1) = s * radix m N := by dsimp only [Q]; rw [ht]; ring
    have hF_pt : ∀ x ∈ A j, C * (radix m j : ℝ) * ‖1 - rademacher m j x‖⁻¹ ≤ F x := by
      intro x hx
      have hx0 : x j ≠ 0 := fun h0 ↦ hx.2 (by rw [zeroCylinder_succ]; exact ⟨hx.1, h0⟩)
      let _ : NeZero (m j) := ⟨(hmpos j).ne'⟩
      obtain ⟨d, _, _, hd, _⟩ := exists_shift_norm_one_sub_ge_sqrt_two (m j) hx0
      rw [← rademacher_eq_stdAddChar m j x] at hd
      have hz0_norm : ‖(radix m j : ℂ) / (1 - rademacher m j x)‖ =
          (radix m j : ℝ) * ‖1 - rademacher m j x‖⁻¹ := by
        rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
      have hF_decomp : F x = ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range (radix m j),
          ∑ kj ∈ Finset.range (m j),
            ‖dirichletKernel m (r + kj * radix m j + q * radix m (j + 1)) x‖ := by
        dsimp only [F]; rw [← hQ, sum_range_mul_radix_split _ Q (radix m (j + 1))]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [radix_succ, sum_range_mul_radix_split
          (fun u ↦ ‖dirichletKernel m (u + q * (m j * radix m j)) x‖) (m j) (radix m j),
          Finset.sum_comm]
      rw [hF_decomp]
      calc C * (radix m j : ℝ) * ‖1 - rademacher m j x‖⁻¹
          = ∑ _ ∈ Finset.range Q, ∑ _ ∈ Finset.range (radix m j),
              ((Real.sqrt 2 / 4) * (m j : ℝ) * ‖(radix m j : ℂ) / (1 - rademacher m j x)‖) := by
            rw [hz0_norm]; simp only [C, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hQM : ((Q * (m j * radix m j) : ℕ) : ℝ) = ((s * radix m N : ℕ) : ℝ) := by
              rw [← radix_succ, hQ]
            push_cast at hQM ⊢
            linear_combination -(Real.sqrt 2 / 4 * (radix m j : ℝ) *
              ‖1 - rademacher m j x‖⁻¹) * hQM
        _ ≤ ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range (radix m j), ∑ kj ∈ Finset.range (m j),
              ‖dirichletKernel m (r + kj * radix m j + q * radix m (j + 1)) x‖ := by
            refine Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦ ?_
            have hr_lt := Finset.mem_range.1 hr; have hq_lt := Finset.mem_range.1 hq
            refine (sum_range_norm_add_mul_ge (hmpos j) ((radix m j : ℂ) / (1 - rademacher m j x))
              ((r : ℂ) - (radix m j : ℂ) / (1 - rademacher m j x)) (rademacher m j x)
              (norm_rademacher m j x) (rademacher_pow_base (hmpos j) x) hd).trans
              (Finset.sum_le_sum fun kj hkj ↦ ?_)
            have hkj_lt := Finset.mem_range.1 hkj
            have hlt_sMN : r + kj * radix m j + q * radix m (j + 1) < s * radix m N := by
              rw [← hQ]
              have h1 : r + kj * radix m j < radix m (j + 1) := by
                rw [radix_succ]
                calc r + kj * radix m j < radix m j + kj * radix m j := by omega
                  _ = (kj + 1) * radix m j := by ring
                  _ ≤ m j * radix m j := Nat.mul_le_mul_right _ hkj_lt
              have h2 : q * radix m (j + 1) + radix m (j + 1) = (q + 1) * radix m (j + 1) := by ring
              calc r + kj * radix m j + q * radix m (j + 1) < (q + 1) * radix m (j + 1) := by omega
                _ ≤ Q * radix m (j + 1) := Nat.mul_le_mul_right _ hq_lt
            have hlt_N1 : r + kj * radix m j + q * radix m (j + 1) < radix m (N + 1) :=
              lt_of_lt_of_le hlt_sMN (by rw [radix_succ]; exact Nat.mul_le_mul_right _ hsmN.le)
            rw [norm_dirichletKernel_on_annulus hm hjN.le hr_lt hkj_lt hlt_N1 hx.1 hx.2]
    let g : Group m → ℝ :=
      fun x ↦ if x j ≠ 0 then C * (radix m j : ℝ) * ‖1 - rademacher m j x‖⁻¹ else 0
    have hg_dep : DependsOn g (Finset.range (j + 1)) := fun x y hxy ↦ by
      have hxj : x j = y j := hxy j (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_self j)))
      dsimp only [g]; rw [hxj, dependsOn_rademacher m j hxy]
    have hg_le_F : ∀ x ∈ zeroCylinder m j, g x ≤ (A j).indicator F x := fun x hx ↦ by
      by_cases hx0 : x j = 0
      · simp only [g, hx0, ne_eq, not_true_eq_false, ↓reduceIte]
        exact Set.indicator_nonneg (fun _ _ ↦ hF_nn _) _
      · have hxA : x ∈ A j := ⟨hx, by rw [zeroCylinder_succ]; exact fun h ↦ hx0 h.2⟩
        rw [Set.indicator_of_mem hxA]; simpa [g, C, hx0] using hF_pt x hxA
    have hset_mono : ∫ x in zeroCylinder m j, g x ∂haarMeasure m hm ≤
        ∫ x in A j, F x ∂haarMeasure m hm := by
      have hsub : A j ⊆ zeroCylinder m j := Set.sdiff_subset
      rw [← Set.inter_eq_right.2 hsub, ← setIntegral_indicator (hAm j)]
      exact setIntegral_mono_on (integrable_of_dependsOn_range hm hg_dep).integrableOn
        (hF_int.indicator (hAm j)).integrableOn (measurableSet_zeroCylinder m j) hg_le_F
    let _ : NeZero (m j) := ⟨(hmpos j).ne'⟩
    have hzmod := inv_mul_sum_zmod_inv_norm_ge (m j) (hm j)
    have hg_eval := setIntegral_zeroCylinder_ite_inv_norm hm j (fun y : ZMod (m j) ↦ y ≠ 0) C
    refine le_trans ?_ (hg_eval ▸ hset_mono)
    calc (Real.sqrt 2 / (16 * Real.pi)) * Real.log (m j) * ((s * radix m N : ℕ) : ℝ)
        = C * (Real.log (m j) / (4 * Real.pi)) := by dsimp only [C]; ring
      _ ≤ C * ((m j : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : ZMod (m j) ↦ y ≠ 0),
            ‖1 - ZMod.stdAddChar y‖⁻¹) := by gcongr
  have hI : (Real.sqrt 2 / (16 * Real.pi)) * Real.log (radix m N) * ((s * radix m N : ℕ) : ℝ) ≤
      ∫ x, F x ∂haarMeasure m hm := by
    calc (Real.sqrt 2 / (16 * Real.pi)) * Real.log (radix m N) * ((s * radix m N : ℕ) : ℝ)
        = ∑ j ∈ Finset.range N,
            (Real.sqrt 2 / (16 * Real.pi)) * Real.log (m j) * ((s * radix m N : ℕ) : ℝ) := by
          rw [log_radix_eq_sum_log m hm N, Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.range N, ∫ x in A j, F x ∂haarMeasure m hm := Finset.sum_le_sum hj_bound
      _ = ∫ x in ⋃ j ∈ Finset.range N, A j, F x ∂haarMeasure m hm :=
          (integral_biUnion_finset (Finset.range N) (fun j _ ↦ hAm j) hAdisj
            (fun j _ ↦ hF_int.integrableOn)).symm
      _ ≤ ∫ x, F x ∂haarMeasure m hm := setIntegral_le_integral hF_int (ae_of_all _ hF_nn)
  have hlog_nn : 0 ≤ Real.log (radix m N) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (radix_pos hmpos N))
  have hblk := block_integral_le_cesaro hm hMN_le hs_def
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg 2) (by positivity)) hlog_nn) hI
  rwa [← mul_assoc, show (1 / 2 : ℝ) * (Real.sqrt 2 / (16 * Real.pi)) =
    Real.sqrt 2 / (32 * Real.pi) by ring] at hblk

private lemma cesaro_lower_of_log_top_digit {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n N s : ℕ}
    (hMN_le : radix m N ≤ n) (hn_lt : n < radix m (N + 1)) (hs_def : s = n / radix m N)
    (hs8 : 8 ≤ s) :
    (Real.sqrt 2 / (256 * Real.pi)) * Real.log s ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  have hsmN : s < m N := by
    rw [radix_succ] at hn_lt; rw [hs_def]; exact (Nat.div_lt_iff_lt_mul (radix_pos hmpos N)).2 hn_lt
  let F : Group m → ℝ := fun x ↦ ∑ k ∈ Finset.range (s * radix m N), ‖dirichletKernel m k x‖
  have hF_int : Integrable F (haarMeasure m hm) :=
    integrable_finsetSum _ fun k _ ↦ (integrable_dirichletKernel m hm k).norm
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C : ℝ := (Real.sqrt 2 / 8) * ((s * radix m N : ℕ) : ℝ)
  let P : ZMod (m N) → Prop := fun y ↦ m N ≤ s * ZMod.circDistNat (m N) y
  let g : Group m → ℝ :=
    fun x ↦ if P (x N) then C * (radix m N : ℝ) * ‖1 - rademacher m N x‖⁻¹ else 0
  have hg_dep : DependsOn g (Finset.range (N + 1)) := fun x y hxy ↦ by
    have hxN : x N = y N := hxy N (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_self N)))
    dsimp only [g]; rw [hxN, dependsOn_rademacher m N hxy]
  have hg_le_F : ∀ x ∈ zeroCylinder m N, g x ≤ F x := fun x hx ↦ by
    by_cases hcond : P (x N)
    · have hxN0 : x N ≠ 0 := fun h0 ↦ by
        have hle : m N ≤ s * ZMod.circDistNat (m N) (x N) := hcond
        rw [h0, ZMod.circDistNat_zero, mul_zero] at hle; have := hm N; omega
      have hxj1 : x ∉ zeroCylinder m (N + 1) := fun hx1 ↦ by
        rw [zeroCylinder_succ] at hx1; exact hxN0 hx1.2
      let _ : NeZero (m N) := ⟨(hmpos N).ne'⟩
      obtain ⟨d, _, _, hd, hd_s⟩ := exists_shift_norm_one_sub_ge_sqrt_two (m N) hxN0
      have h2d_le_s : 2 * d ≤ s := hd_s s (by omega) hcond
      rw [← rademacher_eq_stdAddChar m N x] at hd
      have hz0_norm : ‖(radix m N : ℂ) / (1 - rademacher m N x)‖ =
          (radix m N : ℝ) * ‖1 - rademacher m N x‖⁻¹ := by
        rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
      have hF_decomp : F x = ∑ r ∈ Finset.range (radix m N), ∑ kN ∈ Finset.range s,
          ‖dirichletKernel m (r + kN * radix m N + 0 * radix m (N + 1)) x‖ := by
        dsimp only [F]; rw [sum_range_mul_radix_split _ s (radix m N), Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun kN _ ↦ by
          rw [zero_mul, add_zero]
      dsimp only [g]; rw [ite_eq_left hcond, hF_decomp]
      calc C * (radix m N : ℝ) * ‖1 - rademacher m N x‖⁻¹
          = ∑ _ ∈ Finset.range (radix m N),
              ((Real.sqrt 2 / 8) * (s : ℝ) * ‖(radix m N : ℂ) / (1 - rademacher m N x)‖) := by
            rw [hz0_norm]
            simp only [C, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring
        _ ≤ ∑ r ∈ Finset.range (radix m N), ∑ kN ∈ Finset.range s,
              ‖dirichletKernel m (r + kN * radix m N + 0 * radix m (N + 1)) x‖ := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_lt := Finset.mem_range.1 hr
            refine (sum_range_norm_add_mul_ge_partial h2d_le_s
              ((radix m N : ℂ) / (1 - rademacher m N x))
              ((r : ℂ) - (radix m N : ℂ) / (1 - rademacher m N x)) (rademacher m N x)
              (norm_rademacher m N x) hd).trans (Finset.sum_le_sum fun kN hkN ↦ ?_)
            have hkN_m : kN < m N := lt_trans (Finset.mem_range.1 hkN) hsmN
            have hlt_N1 : r + kN * radix m N + 0 * radix m (N + 1) < radix m (N + 1) := by
              rw [zero_mul, add_zero, radix_succ]
              calc r + kN * radix m N < radix m N + kN * radix m N := by omega
                _ = (kN + 1) * radix m N := by ring
                _ ≤ m N * radix m N := Nat.mul_le_mul_right _ hkN_m
            rw [norm_dirichletKernel_on_annulus hm le_rfl hr_lt hkN_m hlt_N1 hx hxj1]
    · simp [g, hcond, hF_nn x]
  have hint_B : ∫ x in zeroCylinder m N, g x ∂haarMeasure m hm ≤ ∫ x, F x ∂haarMeasure m hm :=
    (setIntegral_mono_on (integrable_of_dependsOn_range hm hg_dep).integrableOn
      hF_int.integrableOn (measurableSet_zeroCylinder m N) hg_le_F).trans
      (setIntegral_le_integral hF_int (ae_of_all _ hF_nn))
  let _ : NeZero (m N) := ⟨(hmpos N).ne'⟩
  have hzmod := inv_mul_sum_zmod_inv_norm_ge_of_lt (m N) s (hm N) hs8 hsmN
  have hg_eval := setIntegral_zeroCylinder_ite_inv_norm hm N P C
  have hI : (Real.sqrt 2 / (128 * Real.pi)) * Real.log s * ((s * radix m N : ℕ) : ℝ) ≤
      ∫ x, F x ∂haarMeasure m hm := by
    have h1 : (Real.sqrt 2 / (128 * Real.pi)) * Real.log s * ((s * radix m N : ℕ) : ℝ) ≤
        ∫ x in zeroCylinder m N, g x ∂haarMeasure m hm := by
      rw [hg_eval]
      calc (Real.sqrt 2 / (128 * Real.pi)) * Real.log s * ((s * radix m N : ℕ) : ℝ)
          = C * (Real.log s / (16 * Real.pi)) := by dsimp only [C]; ring
        _ ≤ C * ((m N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter P, ‖1 - ZMod.stdAddChar y‖⁻¹) := by
            gcongr
    exact h1.trans hint_B
  have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
  have hblk := block_integral_le_cesaro hm hMN_le hs_def
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg 2) (by positivity)) hlog_nn) hI
  rwa [← mul_assoc, show (1 / 2 : ℝ) * (Real.sqrt 2 / (128 * Real.pi)) =
    Real.sqrt 2 / (256 * Real.pi) by ring] at hblk

/-- Explicit constant `Real.sqrt 2 / (768 * Real.pi)` in the Cesàro lower bound. -/
noncomputable def lebesgueConstCesaroLowerConst : ℝ :=
  Real.sqrt 2 / (768 * Real.pi)

/-- Definitional unfolding of `Vilenkin.lebesgueConstCesaroLowerConst`. -/
theorem lebesgueConstCesaroLowerConst_def :
    lebesgueConstCesaroLowerConst = Real.sqrt 2 / (768 * Real.pi) :=
  rfl

/-- Positivity of `Vilenkin.lebesgueConstCesaroLowerConst`. -/
theorem lebesgueConstCesaroLowerConst_pos : 0 < lebesgueConstCesaroLowerConst := by
  rw [lebesgueConstCesaroLowerConst_def]
  exact div_pos (Real.sqrt_pos.2 zero_lt_two) (by positivity [Real.pi_pos])

/-- Uniform logarithmic lower bound for Cesàro averages of Vilenkin Lebesgue constants: there
exists an absolute constant `c₁ > 0` independent of `m` and `n` such that
`c₁ * Real.log n ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k` for all `n ≥ 2`. -/
theorem lebesgueConst_cesaro_lower :
    ∃ c₁ > 0, ∀ (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ), 2 ≤ n →
      c₁ * Real.log n ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k := by
  refine ⟨lebesgueConstCesaroLowerConst, lebesgueConstCesaroLowerConst_pos, fun m hm n hn ↦ ?_⟩
  rw [lebesgueConstCesaroLowerConst_def]
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have havg_ge_one : (1 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k := by
    have hsum1 : (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k := by
      calc (n : ℝ) = ∑ _ ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k :=
          Finset.sum_le_sum fun k hk ↦ one_le_lebesgueConst m hm (Finset.mem_Icc.1 hk).1
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    calc (1 : ℝ) = (n : ℝ)⁻¹ * (n : ℝ) := (inv_mul_cancel₀ hnpos.ne').symm
      _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k := by gcongr
  have hsqrt_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hpi_ge : 2 ≤ Real.pi := Real.two_le_pi
  have hc_le_small : Real.sqrt 2 / (768 * Real.pi) ≤ 1 / 768 := by
    rw [div_le_div_iff₀ (by positivity [Real.pi_pos]) (by norm_num)]; nlinarith
  by_cases hn_small : n ≤ 2 ^ 10
  · have hlog_le : Real.log n ≤ 10 := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < n)
        (by exact_mod_cast hn_small : (n : ℝ) ≤ (2 ^ 10 : ℕ))
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1; linarith
    have hc_le : (Real.sqrt 2 / (768 * Real.pi)) * Real.log n ≤ 1 := by
      calc (Real.sqrt 2 / (768 * Real.pi)) * Real.log n ≤ (1 / 768 : ℝ) * 10 := by gcongr
        _ ≤ 1 := by norm_num
    exact hc_le.trans havg_ge_one
  · push Not at hn_small
    obtain ⟨N, hMN_le, hn_lt⟩ := exists_radix_le_lt hm (by omega : 1 ≤ n)
    set s : ℕ := n / radix m N
    have hs1 : 1 ≤ s := Nat.div_pos hMN_le (radix_pos hmpos N)
    have hn_lt_2sM : n < 2 * s * radix m N := by
      have hrem : n < (s + 1) * radix m N :=
        Nat.lt_mul_of_div_lt (Nat.lt_succ_self (n / radix m N)) (radix_pos hmpos N)
      nlinarith
    have hlog_decomp : Real.log n ≤ Real.log 2 + Real.log s + Real.log (radix m N) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < n)
        (by exact_mod_cast hn_lt_2sM.le : (n : ℝ) ≤ 2 * s * radix m N)
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hM0 : (radix m N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (radix_ne_zero hmpos N)
      rw [Real.log_mul (mul_ne_zero two_ne_zero hs0) hM0, Real.log_mul two_ne_zero hs0] at h1
      exact h1
    have hlog2_small : Real.log 2 ≤ (1 / 10 : ℝ) * Real.log n := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ 10 : ℕ))
        (by exact_mod_cast hn_small.le : ((2 ^ 10 : ℕ) : ℝ) ≤ n)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1; linarith
    have hsum_logs : (9 / 10 : ℝ) * Real.log n ≤ Real.log s + Real.log (radix m N) := by linarith
    by_cases hM_big : (1 / 3 : ℝ) * Real.log n ≤ Real.log (radix m N)
    · refine le_trans ?_ (cesaro_lower_of_log_radix hm hMN_le hn_lt rfl)
      calc (Real.sqrt 2 / (768 * Real.pi)) * Real.log n
          = (Real.sqrt 2 / (96 * Real.pi)) * ((1 / 8 : ℝ) * Real.log n) := by ring
        _ ≤ (Real.sqrt 2 / (32 * Real.pi)) * ((1 / 3 : ℝ) * Real.log n) := by
            have hpi := Real.pi_pos; have hsq := Real.sqrt_nonneg 2
            nlinarith [div_mul_cancel₀ (Real.sqrt 2) (by positivity : (96 * Real.pi) ≠ 0),
              div_mul_cancel₀ (Real.sqrt 2) (by positivity : (32 * Real.pi) ≠ 0)]
        _ ≤ (Real.sqrt 2 / (32 * Real.pi)) * Real.log (radix m N) := by gcongr
    · push Not at hM_big
      have hs_big : (1 / 3 : ℝ) * Real.log n ≤ Real.log s := by linarith
      by_cases hs7 : s ≤ 7
      · have hlog_le : Real.log n ≤ 18 := by
          have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hs7 : (s : ℝ) ≤ 7)
          have h2 : Real.log 7 ≤ 6 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)]
          linarith
        have hc_le : (Real.sqrt 2 / (768 * Real.pi)) * Real.log n ≤ 1 := by
          calc (Real.sqrt 2 / (768 * Real.pi)) * Real.log n ≤ (1 / 768 : ℝ) * 18 := by gcongr
            _ ≤ 1 := by norm_num
        exact hc_le.trans havg_ge_one
      · push Not at hs7
        refine le_trans ?_ (cesaro_lower_of_log_top_digit hm hMN_le hn_lt rfl (by omega))
        calc (Real.sqrt 2 / (768 * Real.pi)) * Real.log n
            = (Real.sqrt 2 / (256 * Real.pi)) * ((1 / 3 : ℝ) * Real.log n) := by ring
          _ ≤ (Real.sqrt 2 / (256 * Real.pi)) * Real.log s := by gcongr

/-- Two-sided uniform logarithmic bounds for Cesàro averages of Vilenkin Lebesgue constants: there
exist absolute constants `c₁, c₂ > 0` independent of `m` and `n` such that
`c₁ * Real.log n ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k ≤ c₂ * Real.log n`
for all `n ≥ 2`. -/
theorem lebesgueConst_cesaro_bounds :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ), 2 ≤ n →
      c₁ * Real.log n ≤ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k) ∧
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k) ≤ c₂ * Real.log n := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := lebesgueConst_cesaro_lower
  refine ⟨c₁, hc₁_pos, lebesgueConstUpperConst, lebesgueConstUpperConst_pos, fun m hm n hn ↦ ?_⟩
  refine ⟨hc₁ m hm n hn, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      lebesgueConst m hm k ≤ lebesgueConstUpperConst * Real.log n := by
    intro k hk; rw [Finset.mem_Icc] at hk
    by_cases hk1 : k = 1
    · subst hk1; rw [lebesgueConst_one, lebesgueConstUpperConst_def]
      have h1 : 1 ≤ (2 * (3 / Real.log 2 + 1)) * Real.log 2 := by
        calc (1 : ℝ) ≤ 6 := by norm_num
          _ = 2 * (3 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']; norm_num
          _ ≤ 2 * (3 / Real.log 2 + 1) * Real.log 2 := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hlogn_ge lebesgueConstUpperConst_pos.le)
    · have hle := lebesgueConst_le_upperConst_mul_log m hm (by omega : 2 ≤ k)
      have hlogk := Real.log_le_log (Nat.cast_pos.2 hk.1) (by exact_mod_cast hk.2 : (k : ℝ) ≤ n)
      exact hle.trans (mul_le_mul_of_nonneg_left hlogk lebesgueConstUpperConst_pos.le)
  have hsum : ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k ≤
      (n : ℝ) * (lebesgueConstUpperConst * Real.log n) := by
    calc ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k
        ≤ ∑ _ ∈ Finset.Icc 1 n, (lebesgueConstUpperConst * Real.log n) := Finset.sum_le_sum hterm
      _ = (n : ℝ) * (lebesgueConstUpperConst * Real.log n) := by simp
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, lebesgueConst m hm k
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (lebesgueConstUpperConst * Real.log n)) := by gcongr
    _ = lebesgueConstUpperConst * Real.log n := by
        rw [← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]

end Vilenkin
