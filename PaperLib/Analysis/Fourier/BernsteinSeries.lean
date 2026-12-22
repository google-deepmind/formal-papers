module

public import PaperLib.Analysis.Fourier.WienerAlgebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval

import PaperLib.Analysis.Fourier.Modulus
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Even Periodic Extensions, Bernstein's Theorem, and Cosine Series on `[0, 1]`

This module develops the even `2`-periodic extension `AddCircle.evenLift` from the unit interval
`I = Set.Icc (0 : ℝ) 1` to `AddCircle (2 : ℝ)` via the quotient-norm folding map
`AddCircle.unitFold`, establishes Bernstein's absolute-convergence theorem for Lipschitz functions
on `AddCircle T` via dyadic Parseval energy estimates and Cauchy--Schwarz over dyadic frequency
shells, and specializes to the Wiener algebra `AddCircle.wienerSubalgebra 2` and unconditionally
convergent real cosine Fourier series `Real.cosineFourierCoeff` on `[0, 1]`.

It also establishes closure of Lipschitz functions on `I` under pointwise products, reciprocals
of strictly positive functions, and real powers `rpow` for exponents `0 ≤ δ ≤ 1`, together with
membership of their even `2`-periodic extensions in `AddCircle.wienerSubalgebra 2`.

## Main declarations

* `AddCircle.unitFold`, `AddCircle.lipschitzWith_unitFold`, `AddCircle.evenLift`,
  `AddCircle.evenLift_coe_of_mem_Icc`, `AddCircle.evenLift_neg`,
  `AddCircle.lipschitzWith_evenLift`: norm folding from `AddCircle (2 : ℝ)` to `I`, even
  `2`-periodic continuous lift, and Lipschitz preservation.
* `Real.cosineFourierCoeff`, `AddCircle.fourierCoeff_evenLift`: real cosine Fourier
  coefficients on `[0, 1]` and their identification with complex Fourier coefficients on
  `AddCircle (2 : ℝ)`.
* `AddCircle.hasAbsSummableFourier_of_lipschitz`: Bernstein's theorem showing that every
  Lipschitz continuous function on `AddCircle T` (`0 < T`) has an absolutely summable Fourier
  series.
* `AddCircle.evenLift_mem_wienerSubalgebra`, `Real.summable_abs_cosineFourierCoeff`,
  `Real.hasSum_cosineFourierCoeff`: Wiener algebra membership and pointwise unconditional
  convergence of cosine Fourier series for Lipschitz functions on `[0, 1]`.
* `Real.exists_lipschitzWith_mul_unitInterval`, `Real.exists_lipschitzWith_inv_unitInterval`,
  `Real.exists_lipschitzWith_rpow_unitInterval`, `AddCircle.evenLift_mul_mem_wienerSubalgebra`,
  `AddCircle.evenLift_inv_mem_wienerSubalgebra`, `AddCircle.evenLift_rpow_mem_wienerSubalgebra`:
  Lipschitz closure on `I` and Wiener algebra membership under products, positive reciprocals,
  and fractional powers `0 ≤ δ ≤ 1`.

## References

* Yifu Tang, Claudia Kirch, Jeong Eun Lee, Renate Meyer, *Posterior consistency for the spectral
  density of non-Gaussian stationary time series*, arXiv:2103.01357 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real unitInterval

namespace AddCircle

/-- Positivity fact `0 < (2 : ℝ)` for period-`2` circle Fourier analysis. -/
scoped instance fact_zero_lt_two : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩

/-! ### 1. Folding `AddCircle (2 : ℝ)` onto `I` and Even `2`-Periodic Extensions -/

section EvenLift

/-- Fold `AddCircle (2 : ℝ)` onto the unit interval `I = [0, 1]` via the quotient norm
`x ↦ ‖x‖`. -/
def unitFold (x : AddCircle (2 : ℝ)) : I :=
  ⟨‖x‖, norm_nonneg x,
    (AddCircle.norm_le_half_period (2 : ℝ) (by norm_num)).trans_eq (by norm_num)⟩

/-- Definitional equation for `AddCircle.unitFold`. -/
theorem unitFold_def (x : AddCircle (2 : ℝ)) :
    unitFold x = ⟨‖x‖, norm_nonneg x,
      (AddCircle.norm_le_half_period (2 : ℝ) (by norm_num)).trans_eq (by norm_num)⟩ := (rfl)

/-- Coercing `AddCircle.unitFold x` to `ℝ` recovers `‖x‖`. -/
@[simp, grind =]
theorem coe_unitFold (x : AddCircle (2 : ℝ)) : (unitFold x : ℝ) = ‖x‖ := (rfl)

/-- `AddCircle.unitFold` is even on `AddCircle (2 : ℝ)`. -/
@[simp, grind =]
theorem unitFold_neg (x : AddCircle (2 : ℝ)) : unitFold (-x) = unitFold x :=
  Subtype.ext (norm_neg x)

/-- `AddCircle.unitFold` maps `0 : AddCircle (2 : ℝ)` to `0 : I`. -/
@[simp]
theorem unitFold_zero : unitFold 0 = 0 :=
  Subtype.ext norm_zero

/-- For `t ∈ [-1, 1]`, `AddCircle.unitFold (t : AddCircle (2 : ℝ))` equals `⟨|t|, ...⟩`. -/
theorem unitFold_coe_of_mem_neg_one_one {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    unitFold (t : AddCircle (2 : ℝ)) = ⟨|t|, abs_nonneg t, abs_le.2 ht⟩ := by
  refine Subtype.ext ?_
  rw [coe_unitFold, (AddCircle.norm_coe_eq_abs_iff (2 : ℝ) (by norm_num)).2]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num
  exact abs_le.2 ht

/-- For `t ∈ [0, 1]`, `AddCircle.unitFold (t : AddCircle (2 : ℝ))` equals `⟨t, ht⟩`. -/
theorem unitFold_coe_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    unitFold (t : AddCircle (2 : ℝ)) = ⟨t, ht⟩ := by
  rw [unitFold_coe_of_mem_neg_one_one ⟨by linarith [ht.1], ht.2⟩]
  exact Subtype.ext (abs_of_nonneg ht.1)

/-- `AddCircle.unitFold` is `1`-Lipschitz from `AddCircle (2 : ℝ)` to `I`. -/
theorem lipschitzWith_unitFold : LipschitzWith 1 AddCircle.unitFold := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Subtype.dist_eq, coe_unitFold, coe_unitFold, NNReal.coe_one, one_mul, dist_eq_norm,
    dist_eq_norm]
  exact abs_norm_sub_norm_le x y

/-- `AddCircle.unitFold` is continuous. -/
@[continuity, fun_prop]
theorem continuous_unitFold : Continuous AddCircle.unitFold :=
  lipschitzWith_unitFold.continuous

/-- Even `2`-periodic continuous extension of `f : C(I, ℝ)` to `AddCircle (2 : ℝ)`, defined by
`x ↦ (f (unitFold x) : ℂ)`. -/
def evenLift (f : C(I, ℝ)) : C(AddCircle (2 : ℝ), ℂ) where
  toFun x := (f (unitFold x) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (f.continuous.comp continuous_unitFold)

/-- Definitional equation for `AddCircle.evenLift`. -/
theorem evenLift_def (f : C(I, ℝ)) :
    evenLift f = ⟨fun x ↦ (f (unitFold x) : ℂ),
      Complex.continuous_ofReal.comp (f.continuous.comp continuous_unitFold)⟩ := (rfl)

/-- Pointwise evaluation of `AddCircle.evenLift f` at `x : AddCircle (2 : ℝ)`. -/
@[simp, grind =]
theorem evenLift_apply (f : C(I, ℝ)) (x : AddCircle (2 : ℝ)) :
    evenLift f x = (f (unitFold x) : ℂ) := (rfl)

/-- For `t ∈ [-1, 1]`, `AddCircle.evenLift f (t : AddCircle (2 : ℝ))` evaluates `f` at `|t|`. -/
theorem evenLift_coe_of_mem_neg_one_one (f : C(I, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    evenLift f (t : AddCircle (2 : ℝ)) = (f ⟨|t|, abs_nonneg t, abs_le.2 ht⟩ : ℂ) := by
  rw [evenLift_apply, unitFold_coe_of_mem_neg_one_one ht]

/-- For `t ∈ [0, 1]`, `AddCircle.evenLift f (t : AddCircle (2 : ℝ))` equals `(f ⟨t, ht⟩ : ℂ)`. -/
theorem evenLift_coe_of_mem_Icc (f : C(I, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    evenLift f (t : AddCircle (2 : ℝ)) = (f ⟨t, ht⟩ : ℂ) := by
  rw [evenLift_apply, unitFold_coe_of_mem_Icc ht]

/-- `AddCircle.evenLift f` is even on `AddCircle (2 : ℝ)`: `evenLift f (-x) = evenLift f x`. -/
@[grind =]
theorem evenLift_neg (f : C(I, ℝ)) (x : AddCircle (2 : ℝ)) :
    evenLift f (-x) = evenLift f x := by
  rw [evenLift_apply, evenLift_apply, unitFold_neg]

/-- If `f : C(I, ℝ)` is `K`-Lipschitz, then `AddCircle.evenLift f` is `K`-Lipschitz. -/
theorem lipschitzWith_evenLift {f : C(I, ℝ)} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (evenLift f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [evenLift_apply, evenLift_apply, dist_eq_norm, ← Complex.ofReal_sub,
    Complex.norm_real, ← dist_eq_norm]
  exact (hf.dist_le_mul (unitFold x) (unitFold y)).trans
    (mul_le_mul_of_nonneg_left
      (by simpa using lipschitzWith_unitFold.dist_le_mul x y) K.coe_nonneg)

/-- `AddCircle.evenLift` maps constant functions on `I` to constant functions on
`AddCircle (2 : ℝ)`. -/
@[simp]
theorem evenLift_const (c : ℝ) :
    evenLift (ContinuousMap.const I c) = ContinuousMap.const (AddCircle (2 : ℝ)) (c : ℂ) :=
  rfl

/-- `AddCircle.evenLift` preserves pointwise addition. -/
@[simp]
theorem evenLift_add (f g : C(I, ℝ)) :
    evenLift (f + g) = evenLift f + evenLift g := by
  ext x; simp

/-- `AddCircle.evenLift` preserves pointwise multiplication. -/
@[simp]
theorem evenLift_mul (f g : C(I, ℝ)) :
    evenLift (f * g) = evenLift f * evenLift g := by
  ext x; simp

/-- `AddCircle.evenLift` preserves real scalar multiplication. -/
@[simp]
theorem evenLift_smul (c : ℝ) (f : C(I, ℝ)) :
    evenLift (c • f) = (c : ℂ) • evenLift f := by
  ext x; simp

end EvenLift

end AddCircle

namespace Real

/-! ### 2. Real Cosine Fourier Coefficients on `[0, 1]` -/

section CosineFourierCoeff

/-- Real cosine Fourier coefficient of `f : C(I, ℝ)` at frequency `k : ℤ`, defined by
`∫ t in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one t) * Real.cos (k * Real.pi * t)`. -/
def cosineFourierCoeff (f : C(I, ℝ)) (k : ℤ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one t) * Real.cos (k * Real.pi * t)

/-- Definitional equation for `Real.cosineFourierCoeff`. -/
theorem cosineFourierCoeff_def (f : C(I, ℝ)) (k : ℤ) :
    cosineFourierCoeff f k =
      ∫ t in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one t) * Real.cos (k * Real.pi * t) := (rfl)

/-- `Real.cosineFourierCoeff f` is even in the integer frequency `k`. -/
@[simp, grind =]
theorem cosineFourierCoeff_neg (f : C(I, ℝ)) (k : ℤ) :
    cosineFourierCoeff f (-k) = cosineFourierCoeff f k := by
  simp only [cosineFourierCoeff_def, Int.cast_neg, neg_mul, Real.cos_neg]

/-- `Real.cosineFourierCoeff f k` agrees with `∫ t in (0 : ℝ)..1, g t * Real.cos (k * π * t)`
for any function `g : ℝ → ℝ` agreeing with `f` on `[0, 1]`. -/
theorem cosineFourierCoeff_eq_integral_of_eqOn (f : C(I, ℝ)) {g : ℝ → ℝ}
    (hg : ∀ t, (ht : t ∈ Set.Icc (0 : ℝ) 1) → g t = f ⟨t, ht⟩) (k : ℤ) :
    cosineFourierCoeff f k = ∫ t in (0 : ℝ)..1, g t * Real.cos (k * Real.pi * t) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [hg t ht, Set.projIcc_of_mem zero_le_one ht]

end CosineFourierCoeff

end Real

namespace AddCircle

section EvenLiftFourierCoeff

private lemma exp_add_exp_neg_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * (Real.cos θ : ℂ) := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos]
  ring

private lemma fourier_two_coe_eq (k : ℤ) (t : ℝ) :
    fourier (T := (2 : ℝ)) k (t : AddCircle (2 : ℝ)) =
      Complex.exp (((k * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- The `k`-th complex Fourier coefficient of `AddCircle.evenLift f` on `AddCircle (2 : ℝ)`
equals the real cosine Fourier coefficient `(Real.cosineFourierCoeff f k : ℂ)`. -/
theorem fourierCoeff_evenLift (f : C(I, ℝ)) (k : ℤ) :
    fourierCoeff (evenLift f : AddCircle (2 : ℝ) → ℂ) k = (Real.cosineFourierCoeff f k : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral (evenLift f : AddCircle (2 : ℝ) → ℂ) k (-1)]
  rw [show (-1 : ℝ) + 2 = 1 by norm_num, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  let H : ℝ → ℂ := fun t ↦
    fourier (T := (2 : ℝ)) (-k) (t : AddCircle (2 : ℝ)) * evenLift f (t : AddCircle (2 : ℝ))
  have hH_cont : Continuous H :=
    ((fourier (T := (2 : ℝ)) (-k)).continuous.comp (AddCircle.continuous_mk' 2)).mul
      ((evenLift f).continuous.comp (AddCircle.continuous_mk' 2))
  have hadj : ∫ t in (-1 : ℝ)..1, H t = (∫ t in (-1 : ℝ)..0, H t) + ∫ t in (0 : ℝ)..1, H t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (-1) 0) (hH_cont.intervalIntegrable 0 1)).symm
  have hneg : ∫ t in (-1 : ℝ)..0, H t = ∫ t in (0 : ℝ)..1, H (-t) := by
    simp
  let f₀ : ℝ → ℂ := fun t ↦ (f (Set.projIcc 0 1 zero_le_one t) : ℂ)
  have hf₀_cont : Continuous f₀ :=
    Complex.continuous_ofReal.comp (f.continuous.comp continuous_projIcc)
  let I₁ : ℝ → ℂ := fun t ↦ Complex.exp (((k * Real.pi * t : ℝ) : ℂ) * Complex.I) * f₀ t
  let I₂ : ℝ → ℂ := fun t ↦ Complex.exp (-(((k * Real.pi * t : ℝ) : ℂ) * Complex.I)) * f₀ t
  have hI₁_cont : Continuous I₁ :=
    (Complex.continuous_exp.comp (by fun_prop)).mul hf₀_cont
  have hI₂_cont : Continuous I₂ :=
    (Complex.continuous_exp.comp (by fun_prop)).mul hf₀_cont
  have hleft : ∫ t in (0 : ℝ)..1, H (-t) = ∫ t in (0 : ℝ)..1, I₁ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hcoe : ((-t : ℝ) : AddCircle (2 : ℝ)) = -((t : ℝ) : AddCircle (2 : ℝ)) := rfl
    simp only [H, I₁, f₀, hcoe, evenLift_neg, evenLift_coe_of_mem_Icc f ht,
      Set.projIcc_of_mem zero_le_one ht, fourier_two_coe_eq]
    congr 2
    push_cast
    ring
  have hright : ∫ t in (0 : ℝ)..1, H t = ∫ t in (0 : ℝ)..1, I₂ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [H, I₂, f₀, evenLift_coe_of_mem_Icc f ht,
      Set.projIcc_of_mem zero_le_one ht, fourier_two_coe_eq]
    congr 2
    push_cast
    ring
  have hsum : ∫ t in (-1 : ℝ)..1, H t =
      (2 : ℂ) * (Real.cosineFourierCoeff f k : ℂ) := by
    rw [hadj, hneg, hleft, hright, ← intervalIntegral.integral_add
      (hI₁_cont.intervalIntegrable 0 1) (hI₂_cont.intervalIntegrable 0 1)]
    have hpt : (fun t : ℝ ↦ I₁ t + I₂ t) =
        fun t : ℝ ↦ (2 : ℂ) * ((f (Set.projIcc 0 1 zero_le_one t) *
          Real.cos (k * Real.pi * t) : ℝ) : ℂ) := by
      ext t
      simp only [I₁, I₂, f₀, ← add_mul]
      rw [exp_add_exp_neg_mul_I, Complex.ofReal_mul]
      ring
    rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rfl
  change (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, H t = (Real.cosineFourierCoeff f k : ℂ)
  rw [hsum]
  ring

end EvenLiftFourierCoeff

/-! ### 3. Bernstein's Absolute Summability Theorem via Dyadic Parseval Estimates -/

section BernsteinTheorem

private def diffCircleMap {T : ℝ} (g : C(AddCircle T, ℂ)) (h : AddCircle T) :
    C(AddCircle T, ℂ) where
  toFun x := g (x + h) - g (x - h)
  continuous_toFun :=
    (g.continuous.comp (continuous_id.add continuous_const)).sub
      (g.continuous.comp (continuous_id.sub continuous_const))

private lemma fourierCoeff_diffCircleMap {T : ℝ} [Fact (0 < T)] (g : C(AddCircle T, ℂ))
    (h : AddCircle T) (k : ℤ) :
    fourierCoeff (diffCircleMap g h : AddCircle T → ℂ) k =
      (fourier k h - fourier (-k) h) * fourierCoeff (g : AddCircle T → ℂ) k := by
  have hint1 : Integrable (fun x : AddCircle T ↦ g (x + h)) haarAddCircle :=
    (g.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : AddCircle T ↦ g (x - h)) haarAddCircle :=
    (g.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfn : (diffCircleMap g h : AddCircle T → ℂ) =
      (fun x : AddCircle T ↦ g (x + h)) + -fun x : AddCircle T ↦ g (x - h) := by
    ext x; exact sub_eq_add_neg _ _
  rw [hfn, congrFun (fourierCoeff_add hint1 hint2.neg) k, Pi.add_apply]
  have hneg : fourierCoeff (-fun x : AddCircle T ↦ g (x - h)) k =
      -fourierCoeff (fun x : AddCircle T ↦ g (x - h)) k := by
    simpa using fourierCoeff_const_smul (fun x : AddCircle T ↦ g (x - h)) (-1 : ℂ) k
  have hsub_eq : (fun x : AddCircle T ↦ g (x - h)) = fun x : AddCircle T ↦ g (x + (-h)) := by
    ext x; rw [sub_eq_add_neg]
  have hchar : fourier k (-h) = fourier (-k) h := by
    rw [fourier_apply, fourier_apply, smul_neg, neg_smul]
  rw [hneg, fourierCoeff_comp_add_right, hsub_eq, fourierCoeff_comp_add_right, hchar]
  simp only [smul_eq_mul]
  ring

private lemma norm_fourier_sub_fourier_neg {T : ℝ} (hT : T ≠ 0) (m : ℕ) (k : ℤ) :
    ‖fourier (T := T) k ((T / (2 ^ (m + 3) : ℕ) : ℝ) : AddCircle T) -
        fourier (T := T) (-k) ((T / (2 ^ (m + 3) : ℕ) : ℝ) : AddCircle T)‖ =
      2 * |Real.sin ((k : ℝ) * Real.pi / (2 ^ (m + 2) : ℕ))| := by
  let θ : ℝ := (k : ℝ) * Real.pi / (2 ^ (m + 2) : ℕ)
  have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hexp1 : fourier (T := T) k ((T / (2 ^ (m + 3) : ℕ) : ℝ) : AddCircle T) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    simp only [θ, pow_succ]
    push_cast
    field_simp [hT_c]
  have hexp2 : fourier (T := T) (-k) ((T / (2 ^ (m + 3) : ℕ) : ℝ) : AddCircle T) =
      Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [fourier_coe_apply]
    congr 1
    simp only [θ, pow_succ]
    push_cast
    field_simp [hT_c]
  have hsin : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) =
      (2 : ℂ) * Complex.I * (Real.sin θ : ℂ) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]
    ring
  rw [hexp1, hexp2, hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

private lemma two_le_norm_sq_fourier_sub_of_dyadic {T : ℝ} (hT : T ≠ 0) {m : ℕ} {k : ℤ}
    (hlo : 2 ^ m ≤ k.natAbs) (hhi : k.natAbs < 2 ^ (m + 1)) :
    2 ≤ ‖fourier (T := T) k ((T / (2 ^ (m + 3) : ℕ) : ℝ) : AddCircle T) -
        fourier (T := T) (-k) ((T / (2 ^ (m + 3) : ℕ) : ℝ) : AddCircle T)‖ ^ 2 := by
  rw [norm_fourier_sub_fourier_neg hT m k]
  let φ : ℝ := (k.natAbs : ℝ) * Real.pi / (2 ^ (m + 2) : ℕ)
  have habs_sin : |Real.sin ((k : ℝ) * Real.pi / (2 ^ (m + 2) : ℕ))| = |Real.sin φ| := by
    rcases Int.natAbs_eq k with hk | hk
    · have hk' : (k : ℝ) = (k.natAbs : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) hk
      rw [hk']
    · have hk' : (k : ℝ) = -(k.natAbs : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) hk
      rw [hk', neg_mul, neg_div, Real.sin_neg, abs_neg]
  have hlo' : Real.pi / 4 ≤ φ := by
    have h1 : (2 ^ m : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hlo
    have hpos : (0 : ℝ) < (2 ^ (m + 2) : ℕ) := by positivity
    calc
      Real.pi / 4 = (2 ^ m : ℝ) * Real.pi / (2 ^ (m + 2) : ℕ) := by
        rw [show (2 ^ (m + 2) : ℕ) = 4 * 2 ^ m by ring]
        push_cast
        field_simp
      _ ≤ φ := by
        dsimp only [φ]
        gcongr
  have hhi' : φ ≤ Real.pi / 2 := by
    have h1 : (k.natAbs : ℝ) ≤ (2 ^ (m + 1) : ℝ) := by exact_mod_cast hhi.le
    have hpos : (0 : ℝ) < (2 ^ (m + 2) : ℕ) := by positivity
    calc
      φ ≤ (2 ^ (m + 1) : ℝ) * Real.pi / (2 ^ (m + 2) : ℕ) := by
        dsimp only [φ]
        gcongr
      _ = Real.pi / 2 := by
        rw [show (2 ^ (m + 2) : ℕ) = 2 * 2 ^ (m + 1) by ring]
        push_cast
        field_simp
  have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin φ := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhi' hlo'
  have hsqrt_le : Real.sqrt 2 ≤ 2 * |Real.sin φ| := by
    have hsin_nonneg : 0 ≤ Real.sin φ := le_trans (by positivity) hsin_ge
    rw [abs_of_nonneg hsin_nonneg]
    linarith
  rw [habs_sin]
  calc
    2 = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    _ ≤ (2 * |Real.sin φ|) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsqrt_le 2

private lemma norm_diffCircleMap_le {T : ℝ} (hT : 0 < T) {g : C(AddCircle T, ℂ)} {K : ℝ≥0}
    (hg : LipschitzWith K g) (m : ℕ) (x : AddCircle T) :
    ‖diffCircleMap g ((T / (2 ^ (m + 3) : ℕ) : ℝ) : AddCircle T) x‖ ≤
      (K : ℝ) * (T / (2 ^ (m + 2) : ℕ)) := by
  let h : AddCircle T := ((T / (2 ^ (m + 3) : ℕ) : ℝ) : AddCircle T)
  have hdist : dist (x + h) (x - h) ≤ T / (2 ^ (m + 2) : ℕ) := by
    have hsub : (x + h) - (x - h) = ((T / (2 ^ (m + 2) : ℕ) : ℝ) : AddCircle T) := by
      have h2 : (x + h) - (x - h) = h + h := by abel
      rw [h2]
      dsimp only [h]
      rw [← AddCircle.coe_add T]
      congr 1
      rw [show (2 ^ (m + 3) : ℕ) = 2 * 2 ^ (m + 2) by ring]
      push_cast
      ring
    rw [dist_eq_norm, hsub]
    have hmk : ‖((T / (2 ^ (m + 2) : ℕ) : ℝ) : AddCircle T)‖ ≤
        ‖(T / (2 ^ (m + 2) : ℕ) : ℝ)‖ := QuotientAddGroup.norm_mk_le_norm
    exact hmk.trans_eq (Real.norm_of_nonneg (by positivity))
  calc
    ‖diffCircleMap g h x‖ = dist (g (x + h)) (g (x - h)) := (dist_eq_norm _ _).symm
    _ ≤ (K : ℝ) * dist (x + h) (x - h) := hg.dist_le_mul (x + h) (x - h)
    _ ≤ (K : ℝ) * (T / (2 ^ (m + 2) : ℕ)) := mul_le_mul_of_nonneg_left hdist K.coe_nonneg

private def dyadicFreqBlock (m : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 ^ (m + 1) : ℤ)) (2 ^ (m + 1) : ℤ)).filter
    (fun k : ℤ ↦ 2 ^ m ≤ k.natAbs ∧ k.natAbs < 2 ^ (m + 1))

private lemma mem_dyadicFreqBlock_iff (m : ℕ) (k : ℤ) :
    k ∈ dyadicFreqBlock m ↔ 2 ^ m ≤ k.natAbs ∧ k.natAbs < 2 ^ (m + 1) := by
  simp only [dyadicFreqBlock, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro ⟨_, hhi⟩
  have hlt : (k.natAbs : ℤ) ≤ (2 ^ (m + 1) : ℕ) := Int.ofNat_le.2 hhi.le
  push_cast at hlt
  exact abs_le.1 hlt

private lemma zero_notMem_dyadicFreqBlock (m : ℕ) : (0 : ℤ) ∉ dyadicFreqBlock m := by
  rw [mem_dyadicFreqBlock_iff]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  omega

private lemma pairwiseDisjoint_dyadicFreqBlock :
    PairwiseDisjoint (Set.univ : Set ℕ) dyadicFreqBlock := by
  intro m _ n _ hmn
  change Disjoint (dyadicFreqBlock m) (dyadicFreqBlock n)
  rw [Finset.disjoint_left]
  intro k hkm hkn
  obtain ⟨hm_lo, hm_hi⟩ := (mem_dyadicFreqBlock_iff m k).1 hkm
  obtain ⟨hn_lo, hn_hi⟩ := (mem_dyadicFreqBlock_iff n k).1 hkn
  have h1 : m < n + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (hm_lo.trans_lt hn_hi)
  have h2 : n < m + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (hn_lo.trans_lt hm_hi)
  omega

private lemma card_dyadicFreqBlock_le (m : ℕ) :
    (dyadicFreqBlock m).card ≤ 3 * 2 ^ (m + 1) := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Int.card_Icc]
  have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by norm_num)
  have heq : (2 ^ (m + 1) : ℤ) + 1 - -(2 ^ (m + 1) : ℤ) = ((2 * 2 ^ (m + 1) + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast]
  linarith

private lemma dyadicFreqBlock_sum_sq_le {T : ℝ} [hT : Fact (0 < T)] {g : C(AddCircle T, ℂ)}
    {K : ℝ≥0} (hg : LipschitzWith K g) (m : ℕ) :
    ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖ ^ 2 ≤
      (1 / 2 : ℝ) * ((K : ℝ) * (T / (2 ^ (m + 2) : ℕ))) ^ 2 := by
  let h : AddCircle T := ((T / (2 ^ (m + 3) : ℕ) : ℝ) : AddCircle T)
  let F : Lp ℂ 2 (haarAddCircle (T := T)) :=
    ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (diffCircleMap g h)
  have hparseval := hasSum_sq_fourierCoeff F
  have hcoeff (k : ℤ) : fourierCoeff F k = fourierCoeff (diffCircleMap g h : AddCircle T → ℂ) k :=
    fourierCoeff_toLp (diffCircleMap g h) k
  simp_rw [hcoeff] at hparseval
  have hint_le : ∫ x : AddCircle T, ‖F x‖ ^ 2 ∂haarAddCircle ≤
      ((K : ℝ) * (T / (2 ^ (m + 2) : ℕ))) ^ 2 := by
    have hpt : ∀ᵐ x ∂haarAddCircle (T := T),
        ‖F x‖ ^ 2 ≤ ((K : ℝ) * (T / (2 ^ (m + 2) : ℕ))) ^ 2 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle (T := T))
        (𝕜 := ℂ) (diffCircleMap g h)] with x hx
      rw [hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_diffCircleMap_le hT.out hg m x) 2
    have hintF : Integrable (fun x : AddCircle T ↦ ‖F x‖ ^ 2) haarAddCircle :=
      (Lp.memLp F).integrable_norm_pow' (p := 2)
    exact (integral_mono_ae hintF (integrable_const _) hpt).trans_eq (by simp)
  have hsum_block : ∑ k ∈ dyadicFreqBlock m,
      ‖fourierCoeff (diffCircleMap g h : AddCircle T → ℂ) k‖ ^ 2 ≤
      ((K : ℝ) * (T / (2 ^ (m + 2) : ℕ))) ^ 2 :=
    (hparseval.summable.sum_le_tsum (dyadicFreqBlock m) fun _ _ ↦ sq_nonneg _).trans
      (hparseval.tsum_eq.symm ▸ hint_le)
  have hterm_le : 2 * ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖ ^ 2 ≤
      ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (diffCircleMap g h : AddCircle T → ℂ) k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hlo, hhi⟩ := (mem_dyadicFreqBlock_iff m k).1 hk
    rw [fourierCoeff_diffCircleMap, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (two_le_norm_sq_fourier_sub_of_dyadic hT.out.ne' hlo hhi) (sq_nonneg _)
  linarith [hterm_le.trans hsum_block]

private lemma dyadicFreqBlock_sum_le {T : ℝ} [hT : Fact (0 < T)] {g : C(AddCircle T, ℂ)}
    {K : ℝ≥0} (hg : LipschitzWith K g) (m : ℕ) :
    ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖ ≤
      Real.sqrt (3 * ((K : ℝ) * T) ^ 2 / 16) * Real.sqrt (1 / 2) ^ m := by
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := dyadicFreqBlock m) (f := fun k : ℤ ↦ ‖fourierCoeff (g : AddCircle T → ℂ) k‖)
  have hcard : ((dyadicFreqBlock m).card : ℝ) ≤ 3 * (2 ^ (m + 1) : ℕ) := by
    exact_mod_cast card_dyadicFreqBlock_le m
  set u : ℝ := 2 ^ m
  have hu : u ≠ 0 := by positivity
  have hpow1 : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * u := by simp only [u]; push_cast; ring
  have hpow2 : ((2 ^ (m + 2) : ℕ) : ℝ) = 4 * u := by simp only [u]; push_cast; ring
  have hsq : (∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖) ^ 2 ≤
      (3 * ((K : ℝ) * T) ^ 2 / 16) * (1 / 2 : ℝ) ^ m := by
    calc
      (∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖) ^ 2
          ≤ ((dyadicFreqBlock m).card : ℝ) *
              ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖ ^ 2 := hcs
      _ ≤ (3 * (2 ^ (m + 1) : ℕ) : ℝ) *
              ((1 / 2 : ℝ) * ((K : ℝ) * (T / (2 ^ (m + 2) : ℕ))) ^ 2) := by
            gcongr
            exact dyadicFreqBlock_sum_sq_le hg m
      _ = (3 * ((K : ℝ) * T) ^ 2 / 16) * (1 / u) := by
            rw [hpow1, hpow2]
            field_simp
            ring
      _ = (3 * ((K : ℝ) * T) ^ 2 / 16) * (1 / 2 : ℝ) ^ m := by
            rw [one_div, ← inv_pow, ← one_div]
  have hnonneg : 0 ≤ ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsqrt_pow : Real.sqrt ((1 / 2 : ℝ) ^ m) = Real.sqrt (1 / 2) ^ m := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (1 / 2) ^ m),
      ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num)]
  calc
    ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖
        = Real.sqrt ((∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖) ^ 2) :=
          (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt ((3 * ((K : ℝ) * T) ^ 2 / 16) * (1 / 2 : ℝ) ^ m) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (3 * ((K : ℝ) * T) ^ 2 / 16) * Real.sqrt ((1 / 2 : ℝ) ^ m) :=
          Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (3 * ((K : ℝ) * T) ^ 2 / 16) * Real.sqrt (1 / 2) ^ m := by rw [hsqrt_pow]

/-- **Bernstein's Theorem**: every Lipschitz continuous function `g : C(AddCircle T, ℂ)` (`0 < T`)
has an absolutely summable Fourier series (`HasAbsSummableFourier g`). -/
theorem hasAbsSummableFourier_of_lipschitz {T : ℝ} [Fact (0 < T)] {g : C(AddCircle T, ℂ)}
    {K : ℝ≥0} (hg : LipschitzWith K g) :
    HasAbsSummableFourier (g : AddCircle T → ℂ) := by
  rw [hasAbsSummableFourier_iff]
  have hgeom : Summable fun m : ℕ ↦
      Real.sqrt (3 * ((K : ℝ) * T) ^ 2 / 16) * Real.sqrt (1 / 2) ^ m :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg _)
      ((Real.sqrt_lt' (by positivity : (0 : ℝ) < 1)).2 (by norm_num))).mul_left _
  have hblock_sum : Summable fun m : ℕ ↦
      ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (dyadicFreqBlock_sum_le hg) hgeom
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := ‖fourierCoeff (g : AddCircle T → ℂ) 0‖ +
    ∑' m : ℕ, ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖) fun s ↦ ?_
  let M : ℕ := s.sup (fun k : ℤ ↦ Nat.log 2 k.natAbs) + 1
  have hsub : s ⊆ insert 0 ((Finset.range M).biUnion dyadicFreqBlock) := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨Nat.log 2 k.natAbs, ?_, ?_⟩)
      · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun j : ℤ ↦
          Nat.log 2 j.natAbs) hk))
      · refine (mem_dyadicFreqBlock_iff _ k).2 ⟨?_, ?_⟩
        · exact Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.2 hk0)
        · exact Nat.lt_pow_succ_log_self (by norm_num) k.natAbs
  have hzero_not_mem : (0 : ℤ) ∉ (Finset.range M).biUnion dyadicFreqBlock := by
    simp only [Finset.mem_biUnion, Finset.mem_range, not_exists, not_and]
    intro m _
    exact zero_notMem_dyadicFreqBlock m
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range M) dyadicFreqBlock :=
    pairwiseDisjoint_dyadicFreqBlock.subset (Set.subset_univ _)
  calc
    ∑ k ∈ s, ‖fourierCoeff (g : AddCircle T → ℂ) k‖
        ≤ ∑ k ∈ insert 0 ((Finset.range M).biUnion dyadicFreqBlock),
            ‖fourierCoeff (g : AddCircle T → ℂ) k‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ = ‖fourierCoeff (g : AddCircle T → ℂ) 0‖ +
          ∑ k ∈ (Finset.range M).biUnion dyadicFreqBlock,
            ‖fourierCoeff (g : AddCircle T → ℂ) k‖ :=
          Finset.sum_insert hzero_not_mem
    _ = ‖fourierCoeff (g : AddCircle T → ℂ) 0‖ +
          ∑ m ∈ Finset.range M,
            ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖ := by
          rw [Finset.sum_biUnion hdisj]
    _ ≤ ‖fourierCoeff (g : AddCircle T → ℂ) 0‖ +
          ∑' m : ℕ, ∑ k ∈ dyadicFreqBlock m, ‖fourierCoeff (g : AddCircle T → ℂ) k‖ := by
          gcongr
          exact hblock_sum.sum_le_tsum (Finset.range M) fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- If `f : C(I, ℝ)` is Lipschitz, then its even `2`-periodic extension `AddCircle.evenLift f`
belongs to `AddCircle.wienerSubalgebra 2`. -/
theorem evenLift_mem_wienerSubalgebra {f : C(I, ℝ)} {K : ℝ≥0} (hf : LipschitzWith K f) :
    evenLift f ∈ wienerSubalgebra (2 : ℝ) :=
  (mem_wienerSubalgebra_iff _).2 (hasAbsSummableFourier_of_lipschitz (lipschitzWith_evenLift hf))

end BernsteinTheorem

end AddCircle

namespace Real

/-! ### 4. Cosine Fourier Series Convergence and Lipschitz Closure on `I` -/

section CosineSeriesConvergence

open AddCircle in
/-- If `f : C(I, ℝ)` is Lipschitz, then its real cosine Fourier coefficients
`Real.cosineFourierCoeff f k` are absolutely summable over `ℤ`. -/
theorem summable_abs_cosineFourierCoeff {f : C(I, ℝ)} {K : ℝ≥0} (hf : LipschitzWith K f) :
    Summable fun k : ℤ ↦ |cosineFourierCoeff f k| := by
  have hs := (AddCircle.mem_wienerSubalgebra_iff _).1 (AddCircle.evenLift_mem_wienerSubalgebra hf)
  simpa only [AddCircle.hasAbsSummableFourier_iff, AddCircle.fourierCoeff_evenLift,
    Complex.norm_real, Real.norm_eq_abs] using hs

open AddCircle in
/-- If `f : C(I, ℝ)` is Lipschitz, then its cosine Fourier series converges unconditionally to
`f ⟨t, ht⟩` at every point `t ∈ [0, 1]`. -/
theorem hasSum_cosineFourierCoeff {f : C(I, ℝ)} {K : ℝ≥0} (hf : LipschitzWith K f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℤ ↦ cosineFourierCoeff f k * Real.cos (k * Real.pi * t)) (f ⟨t, ht⟩) := by
  let F : AddCircle.wienerSubalgebra (2 : ℝ) :=
    ⟨AddCircle.evenLift f, AddCircle.evenLift_mem_wienerSubalgebra hf⟩
  let a := (AddCircle.fourierSynthesisStarAlgEquiv (2 : ℝ)).symm F
  have hsyn := AddCircle.hasSum_fourierSynthesis_apply a (t : AddCircle (2 : ℝ))
  have hval : AddCircle.fourierSynthesis (2 : ℝ) a (t : AddCircle (2 : ℝ)) = (f ⟨t, ht⟩ : ℂ) := by
    have hF : AddCircle.fourierSynthesis (2 : ℝ) a = AddCircle.evenLift f := by
      rw [← AddCircle.coe_fourierSynthesisStarAlgEquiv_apply a]
      exact congrArg Subtype.val
        ((AddCircle.fourierSynthesisStarAlgEquiv (2 : ℝ)).apply_symm_apply F)
    rw [hF, AddCircle.evenLift_coe_of_mem_Icc f ht]
  have hcoeff (k : ℤ) : a.ofConv k = (cosineFourierCoeff f k : ℂ) := by
    rw [AddCircle.ofConv_fourierSynthesisStarAlgEquiv_symm_apply]
    exact AddCircle.fourierCoeff_evenLift f k
  simp_rw [hcoeff, hval] at hsyn
  have hsyn_neg := (Equiv.neg ℤ).hasSum_iff.2 hsyn
  have havg := (hsyn.add hsyn_neg).const_smul (1 / 2 : ℂ)
  have hcos_id (k : ℤ) :
      (1 / 2 : ℂ) • ((cosineFourierCoeff f k : ℂ) *
          AddCircle.fourier (T := (2 : ℝ)) k (t : AddCircle (2 : ℝ)) +
        ((fun n : ℤ ↦ (cosineFourierCoeff f n : ℂ) *
          AddCircle.fourier (T := (2 : ℝ)) n (t : AddCircle (2 : ℝ))) ∘ Equiv.neg ℤ) k) =
        ((cosineFourierCoeff f k * Real.cos (k * Real.pi * t) : ℝ) : ℂ) := by
    simp only [Function.comp_apply, Equiv.neg_apply, cosineFourierCoeff_neg]
    have h1 : AddCircle.fourier (T := (2 : ℝ)) k (t : AddCircle (2 : ℝ)) =
        Complex.exp (((k * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      rw [AddCircle.fourier_coe_apply]
      congr 1
      push_cast
      ring
    have h2 : AddCircle.fourier (T := (2 : ℝ)) (-k) (t : AddCircle (2 : ℝ)) =
        Complex.exp (-(((k * Real.pi * t : ℝ) : ℂ) * Complex.I)) := by
      rw [AddCircle.fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [h1, h2, ← mul_add, AddCircle.exp_add_exp_neg_mul_I, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hrhs : (1 / 2 : ℂ) • ((f ⟨t, ht⟩ : ℂ) + (f ⟨t, ht⟩ : ℂ)) = (f ⟨t, ht⟩ : ℂ) := by
    rw [smul_eq_mul]; ring
  rw [hrhs] at havg
  simp_rw [hcos_id] at havg
  exact Complex.reCLM.hasSum havg

end CosineSeriesConvergence

section LipschitzClosureUnitInterval

private lemma exists_bound_unitInterval {f : I → ℝ} (hf : Continuous f) :
    ∃ M : ℝ≥0, ∀ x : I, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C.toNNReal, fun x ↦ (Real.norm_eq_abs _ ▸ hC x (Set.mem_univ x)).trans
    (Real.le_coe_toNNReal C)⟩

private lemma exists_pos_min_unitInterval {f : I → ℝ} (hf : Continuous f)
    (hpos : ∀ x : I, 0 < f x) : ∃ m : ℝ, 0 < m ∧ ∀ x : I, m ≤ f x := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  exact ⟨f x₀, hpos x₀, fun x ↦ hx₀ (Set.mem_univ x)⟩

/-- If `f, g : I → ℝ` are `Kf`- and `Kg`-Lipschitz and uniformly bounded by `Mf` and `Mg`, then
their pointwise product `f * g` is `(Kf * Mg + Mf * Kg)`-Lipschitz. -/
theorem lipschitzWith_mul_unitInterval {f g : I → ℝ} {Kf Kg Mf Mg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hMf : ∀ x : I, |f x| ≤ Mf) (hMg : ∀ x : I, |g x| ≤ Mg) :
    LipschitzWith (Kf * Mg + Mf * Kg) (f * g) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Pi.mul_apply, Pi.mul_apply, Real.dist_eq, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul]
  calc
    |f x * g x - f y * g y|
        = |(f x - f y) * g x + f y * (g x - g y)| := by ring_nf
    _ ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ = |f x - f y| * |g x| + |f y| * |g x - g y| := by rw [abs_mul, abs_mul]
    _ ≤ (Kf * dist x y) * Mg + Mf * (Kg * dist x y) := by
          gcongr
          · simpa [Real.dist_eq] using hf.dist_le_mul x y
          · exact hMg x
          · exact hMf y
          · simpa [Real.dist_eq] using hg.dist_le_mul x y
    _ = (Kf * Mg + Mf * Kg) * dist x y := by ring

/-- Lipschitz functions on `I` are closed under pointwise multiplication. -/
theorem exists_lipschitzWith_mul_unitInterval {f g : I → ℝ} {Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    ∃ K : ℝ≥0, LipschitzWith K (f * g) := by
  obtain ⟨Mf, hMf⟩ := exists_bound_unitInterval hf.continuous
  obtain ⟨Mg, hMg⟩ := exists_bound_unitInterval hg.continuous
  exact ⟨Kf * Mg + Mf * Kg, lipschitzWith_mul_unitInterval hf hg hMf hMg⟩

/-- If `f : I → ℝ` is `K`-Lipschitz and bounded below by `m > 0`, then `fun x ↦ (f x)⁻¹` is
Lipschitz with constant `K / Real.toNNReal (m ^ 2)`. -/
theorem lipschitzWith_inv_unitInterval {f : I → ℝ} {K : ℝ≥0} {m : ℝ}
    (hf : LipschitzWith K f) (hm : 0 < m) (hmin : ∀ x : I, m ≤ f x) :
    LipschitzWith (K / Real.toNNReal (m ^ 2)) (fun x : I ↦ (f x)⁻¹) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hx : 0 < f x := hm.trans_le (hmin x)
  have hy : 0 < f y := hm.trans_le (hmin y)
  have hxy : m ^ 2 ≤ f x * f y := by nlinarith [hmin x, hmin y]
  rw [Real.dist_eq, NNReal.coe_div, Real.coe_toNNReal _ (sq_nonneg m),
    inv_sub_inv hx.ne' hy.ne', abs_div, abs_of_pos (mul_pos hx hy)]
  calc
    |f y - f x| / (f x * f y)
        ≤ (K * dist x y) / m ^ 2 := by
          gcongr
          · rw [dist_comm]
            simpa [Real.dist_eq] using hf.dist_le_mul y x
    _ = (K : ℝ) / m ^ 2 * dist x y := by ring

/-- If `f : I → ℝ` is Lipschitz and strictly positive on `I`, then `fun x ↦ (f x)⁻¹` is
Lipschitz on `I`. -/
theorem exists_lipschitzWith_inv_unitInterval {f : I → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hpos : ∀ x : I, 0 < f x) :
    ∃ K' : ℝ≥0, LipschitzWith K' (fun x : I ↦ (f x)⁻¹) := by
  obtain ⟨m, hm, hmin⟩ := exists_pos_min_unitInterval hf.continuous hpos
  exact ⟨K / Real.toNNReal (m ^ 2), lipschitzWith_inv_unitInterval hf hm hmin⟩

/-- If `f : I → ℝ` is `K`-Lipschitz and bounded below by `m > 0`, and `0 ≤ δ ≤ 1`, then
`fun x ↦ (f x) ^ δ` is Lipschitz on `I`. -/
theorem lipschitzWith_rpow_unitInterval {f : I → ℝ} {K : ℝ≥0} {m δ : ℝ}
    (hf : LipschitzWith K f) (hm : 0 < m) (hmin : ∀ x : I, m ≤ f x)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    LipschitzWith (Real.toNNReal (δ * m ^ (δ - 1)) * K) (fun x : I ↦ (f x) ^ δ) := by
  let C : ℝ≥0 := Real.toNNReal (δ * m ^ (δ - 1))
  have hC : (C : ℝ) = δ * m ^ (δ - 1) := Real.coe_toNNReal _ (by positivity)
  have hdiff : ∀ t ∈ Set.Ici m, DifferentiableAt ℝ (fun u : ℝ ↦ u ^ δ) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hm.trans_le ht).ne')).differentiableAt
  have hbound : ∀ t ∈ Set.Ici m, ‖deriv (fun u : ℝ ↦ u ^ δ) t‖₊ ≤ C := by
    intro t ht
    have ht_pos : 0 < t := hm.trans_le ht
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.deriv_rpow_const t δ,
      Real.norm_of_nonneg (by positivity), hC]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm ht (by linarith)) hδ0
  have hpow : LipschitzOnWith C (fun u : ℝ ↦ u ^ δ) (Set.Ici m) :=
    (convex_Ici m).lipschitzOnWith_of_nnNorm_deriv_le hdiff hbound
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  change dist ((f x) ^ δ) ((f y) ^ δ) ≤ ((C * K : ℝ≥0) : ℝ) * dist x y
  rw [NNReal.coe_mul]
  calc
    dist ((f x) ^ δ) ((f y) ^ δ)
        ≤ (C : ℝ) * dist (f x) (f y) := hpow.dist_le_mul (f x) (hmin x) (f y) (hmin y)
    _ ≤ (C : ℝ) * ((K : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) C.coe_nonneg
    _ = (C : ℝ) * (K : ℝ) * dist x y := by ring

/-- If `f : I → ℝ` is Lipschitz and strictly positive on `I`, and `0 ≤ δ ≤ 1`, then
`fun x ↦ (f x) ^ δ` is Lipschitz on `I`. -/
theorem exists_lipschitzWith_rpow_unitInterval {f : I → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hpos : ∀ x : I, 0 < f x) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ K' : ℝ≥0, LipschitzWith K' (fun x : I ↦ (f x) ^ δ) := by
  obtain ⟨m, hm, hmin⟩ := exists_pos_min_unitInterval hf.continuous hpos
  exact ⟨Real.toNNReal (δ * m ^ (δ - 1)) * K,
    lipschitzWith_rpow_unitInterval hf hm hmin hδ0 hδ1⟩

end LipschitzClosureUnitInterval

end Real

namespace AddCircle

/-! ### 5. Wiener Algebra Closure and Benchmark Witnesses on `AddCircle (2 : ℝ)` -/

section ClosureCorollaries

/-- If `f, g : C(I, ℝ)` are Lipschitz, then `AddCircle.evenLift (f * g)` lies in
`AddCircle.wienerSubalgebra 2`. -/
theorem evenLift_mul_mem_wienerSubalgebra {f g : C(I, ℝ)} {Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    evenLift (f * g) ∈ wienerSubalgebra (2 : ℝ) := by
  obtain ⟨K, hK⟩ := Real.exists_lipschitzWith_mul_unitInterval hf hg
  exact evenLift_mem_wienerSubalgebra (f := f * g) hK

/-- If `f : C(I, ℝ)` is Lipschitz and strictly positive on `I`, then the pointwise reciprocal
`x ↦ (evenLift f x)⁻¹` has an absolutely summable Fourier series on `AddCircle (2 : ℝ)`. -/
theorem hasAbsSummableFourier_inv_evenLift {f : C(I, ℝ)} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hpos : ∀ x : I, 0 < f x) :
    HasAbsSummableFourier (fun x : AddCircle (2 : ℝ) ↦ (evenLift f x)⁻¹) := by
  refine HasAbsSummableFourier.inv ((mem_wienerSubalgebra_iff _).1
    (evenLift_mem_wienerSubalgebra hf)) fun x ↦ ?_
  rw [evenLift_apply]
  exact Complex.ofReal_ne_zero.mpr (hpos (unitFold x)).ne'

/-- If `f : C(I, ℝ)` is Lipschitz and strictly positive on `I`, then the even `2`-periodic
extension of `x ↦ (f x)⁻¹` lies in `AddCircle.wienerSubalgebra 2`. -/
theorem evenLift_inv_mem_wienerSubalgebra {f : C(I, ℝ)} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hpos : ∀ x : I, 0 < f x) :
    evenLift ⟨fun x : I ↦ (f x)⁻¹, f.continuous.inv₀ fun x ↦ (hpos x).ne'⟩ ∈
      wienerSubalgebra (2 : ℝ) := by
  obtain ⟨K', hK'⟩ := Real.exists_lipschitzWith_inv_unitInterval hf hpos
  exact evenLift_mem_wienerSubalgebra
    (f := ⟨fun x : I ↦ (f x)⁻¹, f.continuous.inv₀ fun x ↦ (hpos x).ne'⟩) hK'

/-- If `f : C(I, ℝ)` is Lipschitz and strictly positive on `I`, and `0 ≤ δ ≤ 1`, then the even
`2`-periodic extension of `x ↦ (f x) ^ δ` lies in `AddCircle.wienerSubalgebra 2`. -/
theorem evenLift_rpow_mem_wienerSubalgebra {f : C(I, ℝ)} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hpos : ∀ x : I, 0 < f x) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    evenLift ⟨fun x : I ↦ (f x) ^ δ,
      f.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'⟩ ∈ wienerSubalgebra (2 : ℝ) := by
  obtain ⟨K', hK'⟩ := Real.exists_lipschitzWith_rpow_unitInterval hf hpos hδ0 hδ1
  exact evenLift_mem_wienerSubalgebra
    (f := ⟨fun x : I ↦ (f x) ^ δ, f.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'⟩) hK'

end ClosureCorollaries

end AddCircle

namespace Real

section ClosureCosineSeries

open AddCircle in
/-- If `f, g : C(I, ℝ)` are Lipschitz, then the cosine Fourier series of `f * g` converges
unconditionally to `f ⟨t, ht⟩ * g ⟨t, ht⟩` at every `t ∈ [0, 1]`. -/
theorem hasSum_cosineFourierCoeff_mul {f g : C(I, ℝ)} {Kf Kg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℤ ↦ cosineFourierCoeff (f * g) k * Real.cos (k * Real.pi * t))
      (f ⟨t, ht⟩ * g ⟨t, ht⟩) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_mul_unitInterval hf hg
  exact hasSum_cosineFourierCoeff (f := f * g) hK ht

open AddCircle in
/-- If `f : C(I, ℝ)` is Lipschitz and strictly positive on `I`, then the cosine Fourier series of
`x ↦ (f x)⁻¹` converges unconditionally to `(f ⟨t, ht⟩)⁻¹` at every `t ∈ [0, 1]`. -/
theorem hasSum_cosineFourierCoeff_inv {f : C(I, ℝ)} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hpos : ∀ x : I, 0 < f x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℤ ↦
      cosineFourierCoeff ⟨fun x : I ↦ (f x)⁻¹, f.continuous.inv₀ fun x ↦ (hpos x).ne'⟩ k *
        Real.cos (k * Real.pi * t)) (f ⟨t, ht⟩)⁻¹ := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_inv_unitInterval hf hpos
  exact hasSum_cosineFourierCoeff
    (f := ⟨fun x : I ↦ (f x)⁻¹, f.continuous.inv₀ fun x ↦ (hpos x).ne'⟩) hK' ht

open AddCircle in
/-- If `f : C(I, ℝ)` is Lipschitz and strictly positive on `I`, and `0 ≤ δ ≤ 1`, then the cosine
Fourier series of `x ↦ (f x) ^ δ` converges unconditionally to `(f ⟨t, ht⟩) ^ δ` at every
`t ∈ [0, 1]`. -/
theorem hasSum_cosineFourierCoeff_rpow {f : C(I, ℝ)} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hpos : ∀ x : I, 0 < f x) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℤ ↦
      cosineFourierCoeff ⟨fun x : I ↦ (f x) ^ δ,
        f.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'⟩ k *
        Real.cos (k * Real.pi * t)) ((f ⟨t, ht⟩) ^ δ) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_rpow_unitInterval hf hpos hδ0 hδ1
  exact hasSum_cosineFourierCoeff
    (f := ⟨fun x : I ↦ (f x) ^ δ, f.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'⟩) hK' ht

end ClosureCosineSeries

end Real

namespace AddCircle

section Witnesses

/-- The canonical inclusion `I → ℝ` as a continuous map `C(I, ℝ)`. -/
def idUnitInterval : C(I, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- `AddCircle.idUnitInterval` is `1`-Lipschitz on `I`. -/
theorem lipschitzWith_idUnitInterval : LipschitzWith 1 idUnitInterval :=
  LipschitzWith.subtypeVal _

/-- The even `2`-periodic extension of `t ↦ t` on `[0, 1]` (the periodic triangle wave `|t|` on
`[-1, 1]`) lies in `AddCircle.wienerSubalgebra 2`. -/
theorem evenLift_idUnitInterval_mem_wienerSubalgebra :
    evenLift idUnitInterval ∈ wienerSubalgebra (2 : ℝ) :=
  evenLift_mem_wienerSubalgebra lipschitzWith_idUnitInterval

/-- For every `t ∈ [0, 1]`, the real cosine Fourier series of `idUnitInterval` converges
unconditionally to `t`. -/
theorem hasSum_cosineFourierCoeff_idUnitInterval {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℤ ↦
      Real.cosineFourierCoeff idUnitInterval k * Real.cos (k * Real.pi * t)) t :=
  Real.hasSum_cosineFourierCoeff lipschitzWith_idUnitInterval ht

/-- The strictly positive `1`-Lipschitz map `t ↦ 1 + t` on `I`. -/
def oneAddIdUnitInterval : C(I, ℝ) := ⟨fun x : I ↦ 1 + (x : ℝ), by fun_prop⟩

/-- `AddCircle.oneAddIdUnitInterval` is `1`-Lipschitz on `I`. -/
theorem lipschitzWith_oneAddIdUnitInterval : LipschitzWith 1 oneAddIdUnitInterval := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp [oneAddIdUnitInterval, Real.dist_eq, Subtype.dist_eq]

/-- `AddCircle.oneAddIdUnitInterval` is strictly positive on `I`. -/
theorem oneAddIdUnitInterval_pos (x : I) : 0 < oneAddIdUnitInterval x := by
  have hx : 0 ≤ (x : ℝ) := x.property.1
  dsimp only [oneAddIdUnitInterval, ContinuousMap.coe_mk]
  linarith

/-- The even `2`-periodic extension of `t ↦ (1 + t)⁻¹` lies in `AddCircle.wienerSubalgebra 2`. -/
theorem evenLift_oneAddId_inv_mem_wienerSubalgebra :
    evenLift ⟨fun x : I ↦ (oneAddIdUnitInterval x)⁻¹,
      oneAddIdUnitInterval.continuous.inv₀ fun x ↦ (oneAddIdUnitInterval_pos x).ne'⟩ ∈
      wienerSubalgebra (2 : ℝ) :=
  evenLift_inv_mem_wienerSubalgebra lipschitzWith_oneAddIdUnitInterval oneAddIdUnitInterval_pos

/-- The even `2`-periodic extension of `t ↦ (1 + t) ^ (1 / 2 : ℝ)` lies in
`AddCircle.wienerSubalgebra 2`. -/
theorem evenLift_oneAddId_sqrt_mem_wienerSubalgebra :
    evenLift ⟨fun x : I ↦ (oneAddIdUnitInterval x) ^ (1 / 2 : ℝ),
      oneAddIdUnitInterval.continuous.rpow_const
        fun x ↦ Or.inl (oneAddIdUnitInterval_pos x).ne'⟩ ∈
      wienerSubalgebra (2 : ℝ) :=
  evenLift_rpow_mem_wienerSubalgebra (δ := (1 / 2 : ℝ)) lipschitzWith_oneAddIdUnitInterval
    oneAddIdUnitInterval_pos (by norm_num) (by norm_num)

end Witnesses

end AddCircle
