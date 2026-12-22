module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.BoundedVariationRates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss

/-!
# Affine Interval Transport, Gauss–Chebyshev Quadrature Nodes, and Truncated Series

This module provides the basic definitions and APIs for Chebyshev approximations on an arbitrary
compact interval $[a, b]$ ($a < b$):

* `Polynomial.Chebyshev.affineMap` and `Polynomial.Chebyshev.affineInv`: the canonical affine
  bijection $G : [-1, 1] \to [a, b]$ given by $G(t) = a + \frac{b - a}{2}(t + 1)$ and its inverse
  $G^{-1}(x) = \frac{2(x - a)}{b - a} - 1$.
* `Polynomial.Chebyshev.intervalChebyshevCoeff`: the $k$-th exact Chebyshev cosine coefficient
  $c_k(f \circ G)$ on $[a, b]$.
* `Polynomial.Chebyshev.gaussChebyshevNode`, `Polynomial.Chebyshev.gaussChebyshevApproxCoeff`, and
  `Polynomial.Chebyshev.intervalGaussChebyshevCoeff`: the $n$-point first-kind Chebyshev zero nodes
  $t_l = \cos\bigl(\frac{(2l + 1)\pi}{2n}\bigr)$ ($0 \le l < n$) and the Gauss–Chebyshev
  quadrature approximations $c_{k, n}$ on $[-1, 1]$ and $[a, b]$.
* `Polynomial.Chebyshev.chebyshevPartialSum` and
  `Polynomial.Chebyshev.chebyshevApproxPartialSum`: the degree-$d$ truncated Chebyshev partial sums
  $C_d[f]$ and $C_{d, n}[f]$ on $[a, b]$.

## Main declarations

* `Polynomial.Chebyshev.affineMap`, `Polynomial.Chebyshev.affineInv`
* `Polynomial.Chebyshev.intervalChebyshevCoeff`
* `Polynomial.Chebyshev.gaussChebyshevNode`
* `Polynomial.Chebyshev.gaussChebyshevApproxCoeff`,
  `Polynomial.Chebyshev.intervalGaussChebyshevCoeff`
* `Polynomial.Chebyshev.chebyshevPartialSum`,
  `Polynomial.Chebyshev.chebyshevApproxPartialSum`
* `Polynomial.Chebyshev.intervalChebyshevCoeff_id_one`

## References

* S Akansha, *Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of
  Bounded Variation*, arXiv:2404.18723 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial Real

namespace Polynomial.Chebyshev

/-! ### Affine interval transport between `[-1, 1]` and `[a, b]` -/

/-- Canonical affine map `G : [-1, 1] → [a, b]` defined by
`G(t) = a + ((b - a) / 2) * (t + 1)`. -/
@[expose]
noncomputable def affineMap (a b t : ℝ) : ℝ :=
  a + ((b - a) / 2) * (t + 1)

/-- Definitional formula for `Polynomial.Chebyshev.affineMap`. -/
theorem affineMap_def (a b t : ℝ) :
    affineMap a b t = a + ((b - a) / 2) * (t + 1) := by
  rfl

/-- Inverse affine map `G⁻¹ : [a, b] → [-1, 1]` defined by
`G⁻¹(x) = 2 * (x - a) / (b - a) - 1`. -/
@[expose]
noncomputable def affineInv (a b x : ℝ) : ℝ :=
  2 * (x - a) / (b - a) - 1

/-- Definitional formula for `Polynomial.Chebyshev.affineInv`. -/
theorem affineInv_def (a b x : ℝ) :
    affineInv a b x = 2 * (x - a) / (b - a) - 1 := by
  rfl

@[simp, grind =]
theorem affineMap_neg_one (a b : ℝ) : affineMap a b (-1) = a := by
  simp [affineMap_def]

@[simp, grind =]
theorem affineMap_one (a b : ℝ) : affineMap a b 1 = b := by
  simp only [affineMap_def]
  ring

@[simp, grind =]
theorem affineMap_zero (a b : ℝ) : affineMap a b 0 = (a + b) / 2 := by
  simp only [affineMap_def]
  ring

@[simp]
theorem affineMap_neg_one_one (t : ℝ) : affineMap (-1) 1 t = t := by
  simp only [affineMap_def]
  ring

@[simp]
theorem affineInv_neg_one_one (x : ℝ) : affineInv (-1) 1 x = x := by
  simp only [affineInv_def]
  ring

@[simp, grind =]
theorem affineInv_left {a b : ℝ} (hab : a ≠ b) : affineInv a b a = -1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [affineInv_def]
  field_simp [hba]
  ring

@[simp, grind =]
theorem affineInv_right {a b : ℝ} (hab : a ≠ b) : affineInv a b b = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [affineInv_def, mul_div_cancel_right₀ _ hba]
  ring

@[simp, grind =]
theorem affineMap_affineInv {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    affineMap a b (affineInv a b x) = x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [affineMap_def, affineInv_def]
  field_simp [hba]
  ring

@[simp, grind =]
theorem affineInv_affineMap {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    affineInv a b (affineMap a b t) = t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [affineInv_def, affineMap_def]
  field_simp [hba]
  ring

/-- For $a \le b$, `affineMap a b` maps $[-1, 1]$ into $[a, b]$. -/
theorem affineMap_mem_Icc {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    affineMap a b t ∈ Set.Icc a b := by
  rw [affineMap_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  constructor
  · nlinarith [ht.1]
  · nlinarith [ht.2]

/-- For $a \le b$, `affineMap a b` maps $[-1, 1]$ into $[a, b]$. -/
theorem mapsTo_Icc_affineMap {a b : ℝ} (hab : a ≤ b) :
    Set.MapsTo (affineMap a b) (Set.Icc (-1 : ℝ) 1) (Set.Icc a b) :=
  fun _ ht ↦ affineMap_mem_Icc hab ht

/-- For $a < b$, `affineInv a b` maps $[a, b]$ into $[-1, 1]$. -/
theorem affineInv_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    affineInv a b x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [affineInv_def]
  constructor
  · have hnn : 0 ≤ 2 * (x - a) / (b - a) :=
      div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hx.1)) hba.le
    linarith
  · have hle : 2 * (x - a) / (b - a) ≤ 2 := by
      rw [div_le_iff₀ hba]
      linarith [hx.2]
    linarith

/-- For $a < b$, `affineInv a b` maps $[a, b]$ into $[-1, 1]$. -/
theorem mapsTo_Icc_affineInv {a b : ℝ} (hab : a < b) :
    Set.MapsTo (affineInv a b) (Set.Icc a b) (Set.Icc (-1 : ℝ) 1) :=
  fun _ hx ↦ affineInv_mem_Icc hab hx

/-- For $a \le b$, `affineMap a b` is monotone on $\mathbb{R}$. -/
theorem monotone_affineMap {a b : ℝ} (hab : a ≤ b) : Monotone (affineMap a b) := by
  intro t₁ t₂ ht
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [affineMap_def, affineMap_def]
  nlinarith

/-- For $a < b$, `affineMap a b` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_affineMap {a b : ℝ} (hab : a < b) : StrictMono (affineMap a b) := by
  intro t₁ t₂ ht
  have hba : 0 < (b - a) / 2 := by linarith
  rw [affineMap_def, affineMap_def]
  linarith [mul_lt_mul_of_pos_left (add_lt_add_right ht 1) hba]

/-- For $a < b$, `affineInv a b` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_affineInv {a b : ℝ} (hab : a < b) : StrictMono (affineInv a b) := by
  intro x₁ x₂ hx
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [affineInv_def, affineInv_def]
  have : 2 * (x₁ - a) / (b - a) < 2 * (x₂ - a) / (b - a) :=
    div_lt_div_of_pos_right (by linarith) hba
  linarith

/-- Continuity of `Polynomial.Chebyshev.affineMap`. -/
@[fun_prop]
theorem continuous_affineMap (a b : ℝ) : Continuous (affineMap a b) := by
  unfold affineMap
  fun_prop

/-- Continuity of `Polynomial.Chebyshev.affineInv`. -/
@[fun_prop]
theorem continuous_affineInv (a b : ℝ) : Continuous (affineInv a b) := by
  unfold affineInv
  fun_prop

/-- Smoothness of `Polynomial.Chebyshev.affineMap`. -/
@[fun_prop]
theorem contDiff_affineMap (a b : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (affineMap a b) := by
  unfold affineMap
  fun_prop

/-- Smoothness of `Polynomial.Chebyshev.affineInv`. -/
@[fun_prop]
theorem contDiff_affineInv (a b : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (affineInv a b) := by
  unfold affineInv
  fun_prop

/-- `affineMap a b` has derivative $(b - a) / 2$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_affineMap (a b t : ℝ) :
    HasDerivAt (affineMap a b) ((b - a) / 2) t := by
  have h : (fun s : ℝ ↦ a + ((b - a) / 2) * (s + 1)) = affineMap a b :=
    _root_.funext fun s ↦ (affineMap_def a b s).symm
  rw [← h]
  have hd : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
  simpa using ((hd.const_mul ((b - a) / 2)).const_add a)

/-- Derivative of `Polynomial.Chebyshev.affineMap`. -/
theorem deriv_affineMap (a b t : ℝ) : deriv (affineMap a b) t = (b - a) / 2 :=
  (hasDerivAt_affineMap a b t).deriv

/-- Whenever $a \ne b$, `affineInv a b` has derivative $2 / (b - a)$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_affineInv {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    HasDerivAt (affineInv a b) (2 / (b - a)) x := by
  have h : (fun y : ℝ ↦ 2 * (y - a) / (b - a) - 1) = affineInv a b :=
    _root_.funext fun y ↦ (affineInv_def a b y).symm
  rw [← h]
  have hd : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
  have hd' := ((hd.const_mul 2).div_const (b - a)).sub_const 1
  refine hd'.congr_deriv ?_
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [hba]

/-- Whenever $a \ne b$, derivative of `Polynomial.Chebyshev.affineInv`. -/
theorem deriv_affineInv {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    deriv (affineInv a b) x = 2 / (b - a) :=
  (hasDerivAt_affineInv hab x).deriv

/-- Affine change-of-variables formula for `intervalIntegral` along `affineMap`. -/
theorem intervalIntegral_comp_affineMap (a b : ℝ) (g : ℝ → ℝ) :
    ∫ x in a..b, g x = ((b - a) / 2) * ∫ y in (-1 : ℝ)..1, g (affineMap a b y) := by
  by_cases hab : a = b
  · subst hab
    simp
  · have hc : (b - a) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) two_ne_zero
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (f := g) hc ((a + b) / 2)
    have ha_eq : ((b - a) / 2) * (-1 : ℝ) + (a + b) / 2 = a := by ring
    have hb_eq : ((b - a) / 2) * 1 + (a + b) / 2 = b := by ring
    have heq : ∫ y in (-1 : ℝ)..1, g (((b - a) / 2) * y + (a + b) / 2) =
        ∫ y in (-1 : ℝ)..1, g (affineMap a b y) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [affineMap_def]
        congr 1
        ring
    rw [ha_eq, hb_eq, smul_eq_mul, heq] at hcomp
    rw [hcomp]
    field_simp [hc]

/-- Inverse affine change-of-variables formula for `intervalIntegral` along `affineMap`. -/
theorem intervalIntegral_affineMap {a b : ℝ} (hab : a ≠ b) (g : ℝ → ℝ) :
    ∫ y in (-1 : ℝ)..1, g (affineMap a b y) = (2 / (b - a)) * ∫ x in a..b, g x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [intervalIntegral_comp_affineMap a b g]
  field_simp [hba]

/-- Equivalence of `IntervalIntegrable` under pullback by `affineMap`. -/
theorem intervalIntegrable_comp_affineMap_iff {a b : ℝ} (hab : a ≠ b) (g : ℝ → ℝ) :
    IntervalIntegrable (fun y ↦ g (affineMap a b y)) volume (-1) 1 ↔
      IntervalIntegrable g volume a b := by
  have hc : (b - a) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) two_ne_zero
  rw [show (fun y ↦ g (affineMap a b y)) = fun y ↦ g (((b - a) / 2) * y + (a + b) / 2)
    from by ext y; rw [affineMap_def]; congr 1; ring]
  have h1 := IntervalIntegrable.comp_mul_left_iff
    (f := fun t ↦ g (t + (a + b) / 2)) (a := ((b - a) / 2) * (-1 : ℝ))
    (b := ((b - a) / 2) * (1 : ℝ)) hc
  have h2 := IntervalIntegrable.comp_add_right_iff (f := g)
    (a := ((b - a) / 2) * (-1 : ℝ)) (b := ((b - a) / 2) * (1 : ℝ)) (c := (a + b) / 2)
  have h12 := h1.trans h2
  rw [mul_neg_one, mul_one, neg_div, div_self hc,
    show -((b - a) / 2) + (a + b) / 2 = a by ring,
    show (b - a) / 2 + (a + b) / 2 = b by ring] at h12
  exact h12

/-- For $a \le b$, the composite map $\theta \mapsto G(\cos \theta)$ sends $[0, \pi]$ into
$[a, b]$. -/
theorem mapsTo_affineMap_cos {a b : ℝ} (hab : a ≤ b) :
    Set.MapsTo (fun θ ↦ affineMap a b (Real.cos θ)) (Set.Icc 0 Real.pi) (Set.Icc a b) :=
  fun θ _ ↦ affineMap_mem_Icc hab ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

/-- For $a < b$, $\theta \mapsto G(\cos \theta)$ is strictly decreasing on $[0, \pi]$. -/
theorem strictAntiOn_affineMap_cos {a b : ℝ} (hab : a < b) :
    StrictAntiOn (fun θ ↦ affineMap a b (Real.cos θ)) (Set.Icc 0 Real.pi) :=
  fun _ h₁ _ h₂ hlt ↦ strictMono_affineMap hab (Real.strictAntiOn_cos h₁ h₂ hlt)

/-- `affineMap a b` transports the $(n + 1)$ first-kind Chebyshev zero nodes `chebyshevZeroNode n`
to `affineChebyshevZeroNode a b n`. -/
theorem affineMap_chebyshevZeroNode (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    affineMap a b (chebyshevZeroNode n j) = affineChebyshevZeroNode a b n j := by
  rw [affineMap_def, affineChebyshevZeroNode_def]
  ring

/-! ### Interval Chebyshev cosine coefficients -/

/-- The `k`-th Chebyshev cosine coefficient of `f` on `[a, b]`, defined by
`c_k(f) = (2 / π) ∫_0^π f(G(cos θ)) cos(k θ) dθ`. -/
noncomputable def intervalChebyshevCoeff (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  chebyshevCosCoeff (fun t ↦ f (affineMap a b t)) k

/-- Definitional formula for `Polynomial.Chebyshev.intervalChebyshevCoeff`. -/
theorem intervalChebyshevCoeff_def (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    intervalChebyshevCoeff a b f k = chebyshevCosCoeff (fun t ↦ f (affineMap a b t)) k := by
  rfl

@[simp]
theorem intervalChebyshevCoeff_neg_one_one (f : ℝ → ℝ) (k : ℕ) :
    intervalChebyshevCoeff (-1) 1 f k = chebyshevCosCoeff f k := by
  simp [intervalChebyshevCoeff_def]

@[simp]
theorem intervalChebyshevCoeff_zero_fun (a b : ℝ) (k : ℕ) :
    intervalChebyshevCoeff a b (fun _ ↦ 0) k = 0 := by
  simp [intervalChebyshevCoeff_def]

@[simp]
theorem intervalChebyshevCoeff_const_zero (a b c : ℝ) :
    intervalChebyshevCoeff a b (fun _ ↦ c) 0 = 2 * c := by
  simp [intervalChebyshevCoeff_def]

/-- Trigonometric integral representation
$c_k(f) = \frac{2}{\pi} \int_0^\pi f(G(\cos \theta)) \cos(k\theta)\,\mathrm{d}\theta$ of
`intervalChebyshevCoeff`. -/
theorem intervalChebyshevCoeff_eq_integral_cos (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    intervalChebyshevCoeff a b f k =
      (2 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, f (affineMap a b (Real.cos θ)) * Real.cos ((k : ℝ) * θ) := by
  rw [intervalChebyshevCoeff_def, chebyshevCosCoeff_def]

/-- Representation of `intervalChebyshevCoeff` as an integral against the Chebyshev measure
`measureT` on $[-1, 1]$. -/
theorem intervalChebyshevCoeff_eq_integral_measureT (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    intervalChebyshevCoeff a b f k =
      (2 / Real.pi) * ∫ t, f (affineMap a b t) * (T ℝ k).eval t ∂measureT := by
  rw [intervalChebyshevCoeff_eq_integral_cos, integral_measureT_eq_integral_cos]
  simp_rw [T_real_cos, Int.cast_natCast]

/-- Algebraic interval-integral representation
$c_k(f) = \frac{2}{\pi} \int_{-1}^1 f(G(t)) T_k(t) (1 - t^2)^{-1/2}\,\mathrm{d}t$ of
`intervalChebyshevCoeff`. -/
theorem intervalChebyshevCoeff_eq_intervalIntegral (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    intervalChebyshevCoeff a b f k =
      (2 / Real.pi) *
        ∫ t in (-1 : ℝ)..1,
          f (affineMap a b t) * (T ℝ k).eval t * Real.sqrt (1 - t ^ 2)⁻¹ := by
  rw [intervalChebyshevCoeff_eq_integral_measureT, integral_measureT]

/-- For $a \le b$, `intervalChebyshevCoeff a b f k` depends only on the values of $f$ on
$[a, b]$. -/
theorem intervalChebyshevCoeff_congr {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : Set.EqOn f g (Set.Icc a b)) (k : ℕ) :
    intervalChebyshevCoeff a b f k = intervalChebyshevCoeff a b g k := by
  rw [intervalChebyshevCoeff_eq_integral_cos, intervalChebyshevCoeff_eq_integral_cos]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [h (affineMap_mem_Icc hab ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)]

/-- Additivity of `intervalChebyshevCoeff` for functions whose trigonometric pullbacks along
$\theta \mapsto G(\cos \theta)$ are interval integrable on $[0, \pi]$. -/
theorem intervalChebyshevCoeff_add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun θ ↦ f (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hg : IntervalIntegrable (fun θ ↦ g (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (k : ℕ) :
    intervalChebyshevCoeff a b (f + g) k =
      intervalChebyshevCoeff a b f k + intervalChebyshevCoeff a b g k := by
  have hc : ContinuousOn (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ)) (Set.uIcc 0 Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  rw [intervalChebyshevCoeff_eq_integral_cos, intervalChebyshevCoeff_eq_integral_cos,
    intervalChebyshevCoeff_eq_integral_cos]
  simp_rw [Pi.add_apply, add_mul]
  rw [intervalIntegral.integral_add (hf.mul_continuousOn hc) (hg.mul_continuousOn hc), mul_add]

/-- Compatibility of `intervalChebyshevCoeff` with subtraction for functions whose trigonometric
pullbacks along $\theta \mapsto G(\cos \theta)$ are interval integrable on $[0, \pi]$. -/
theorem intervalChebyshevCoeff_sub {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun θ ↦ f (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hg : IntervalIntegrable (fun θ ↦ g (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (k : ℕ) :
    intervalChebyshevCoeff a b (f - g) k =
      intervalChebyshevCoeff a b f k - intervalChebyshevCoeff a b g k := by
  have hc : ContinuousOn (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ)) (Set.uIcc 0 Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  rw [intervalChebyshevCoeff_eq_integral_cos, intervalChebyshevCoeff_eq_integral_cos,
    intervalChebyshevCoeff_eq_integral_cos]
  simp_rw [Pi.sub_apply, sub_mul]
  rw [intervalIntegral.integral_sub (hf.mul_continuousOn hc) (hg.mul_continuousOn hc), mul_sub]

/-- Homogeneity of `intervalChebyshevCoeff` with respect to real scalar multiplication. -/
theorem intervalChebyshevCoeff_smul (a b c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    intervalChebyshevCoeff a b (fun x ↦ c * f x) k = c * intervalChebyshevCoeff a b f k := by
  rw [intervalChebyshevCoeff_eq_integral_cos, intervalChebyshevCoeff_eq_integral_cos]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- Non-vacuity witness: the first interval Chebyshev cosine coefficient of the identity is
`(b - a) / 2`. -/
theorem intervalChebyshevCoeff_id_one (a b : ℝ) :
    intervalChebyshevCoeff a b id 1 = (b - a) / 2 := by
  have hid : (fun t : ℝ ↦ id (affineMap a b t)) =
      fun t : ℝ ↦ ((a + b) / 2) + ((b - a) / 2) * id t := by
    ext t
    simp only [id_eq, affineMap_def]
    ring
  rw [intervalChebyshevCoeff_def, hid, chebyshevCosCoeff_def]
  have hint_const : IntervalIntegrable (fun θ : ℝ ↦ ((a + b) / 2) * Real.cos (((1 : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ ((a + b) / 2) * Real.cos (((1 : ℕ) : ℝ) * θ)
      ).intervalIntegrable _ _
  have hint_id : IntervalIntegrable
      (fun θ : ℝ ↦ (((b - a) / 2) * id (Real.cos θ)) * Real.cos (((1 : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      (((b - a) / 2) * id (Real.cos θ)) * Real.cos (((1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _
  have hcos : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (((1 : ℕ) : ℝ) * θ) = 0 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt Real.sin (Real.cos (((1 : ℕ) : ℝ) * θ)) θ := fun θ _ ↦ by
      simpa using Real.hasDerivAt_sin θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp
  have hrew : (fun θ : ℝ ↦ (((a + b) / 2) + ((b - a) / 2) * id (Real.cos θ)) *
      Real.cos (((1 : ℕ) : ℝ) * θ)) =
      fun θ : ℝ ↦ ((a + b) / 2) * Real.cos (((1 : ℕ) : ℝ) * θ) +
        (((b - a) / 2) * id (Real.cos θ)) * Real.cos (((1 : ℕ) : ℝ) * θ) := by
    ext θ; ring
  rw [hrew, intervalIntegral.integral_add hint_const hint_id, intervalIntegral.integral_const_mul,
    hcos, mul_zero, zero_add]
  have hrew2 : (fun θ : ℝ ↦ (((b - a) / 2) * id (Real.cos θ)) * Real.cos (((1 : ℕ) : ℝ) * θ)) =
      fun θ : ℝ ↦ ((b - a) / 2) * (id (Real.cos θ) * Real.cos (((1 : ℕ) : ℝ) * θ)) := by
    ext θ; ring
  rw [hrew2, intervalIntegral.integral_const_mul]
  have hone := chebyshevCosCoeff_id_one
  rw [chebyshevCosCoeff_def] at hone
  calc (2 / Real.pi) * (((b - a) / 2) *
        ∫ θ in (0 : ℝ)..Real.pi, id (Real.cos θ) * Real.cos (((1 : ℕ) : ℝ) * θ))
      = ((b - a) / 2) * ((2 / Real.pi) *
          ∫ θ in (0 : ℝ)..Real.pi, id (Real.cos θ) * Real.cos (((1 : ℕ) : ℝ) * θ)) := by ring
    _ = ((b - a) / 2) * 1 := by rw [hone]
    _ = (b - a) / 2 := mul_one _

/-! ### Gauss–Chebyshev quadrature nodes, approximate coefficients, and partial sums -/

/-- The `n` first-kind Chebyshev zero nodes on `[-1, 1]`, indexed by `l : Fin n`:
`t_l = cos((2 * l + 1) * π / (2 * n))`. -/
@[expose]
noncomputable def gaussChebyshevNode (n : ℕ) (l : Fin n) : ℝ :=
  Real.cos (((2 * (l : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n : ℝ)))

/-- Definitional formula for `Polynomial.Chebyshev.gaussChebyshevNode`. -/
theorem gaussChebyshevNode_def (n : ℕ) (l : Fin n) :
    gaussChebyshevNode n l = Real.cos (((2 * (l : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))) := by
  rfl

/-- Every Gauss–Chebyshev node `gaussChebyshevNode n l` lies in $[-1, 1]$. -/
theorem gaussChebyshevNode_mem_Icc (n : ℕ) (l : Fin n) :
    gaussChebyshevNode n l ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Agreement of the $(m + 1)$-point Gauss–Chebyshev node `gaussChebyshevNode (m + 1)` with
`chebyshevZeroNode m`. -/
theorem gaussChebyshevNode_succ (m : ℕ) (l : Fin (m + 1)) :
    gaussChebyshevNode (m + 1) l = chebyshevZeroNode m l := by
  simp [gaussChebyshevNode_def, chebyshevZeroNode_def]

/-- The `n` Gauss–Chebyshev nodes `gaussChebyshevNode n` are strictly decreasing. -/
theorem strictAnti_gaussChebyshevNode (n : ℕ) : StrictAnti (gaussChebyshevNode n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun i ↦ Fin.elim0 i
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 m]
    intro i j hij
    rw [gaussChebyshevNode_succ, gaussChebyshevNode_succ]
    exact strictAnti_chebyshevZeroNode m hij

/-- The `n` Gauss–Chebyshev nodes `gaussChebyshevNode n` are pairwise distinct. -/
theorem injective_gaussChebyshevNode (n : ℕ) : Function.Injective (gaussChebyshevNode n) :=
  (strictAnti_gaussChebyshevNode n).injective

/-- At each Gauss–Chebyshev node `gaussChebyshevNode n l`, `T ℝ n` vanishes. -/
theorem eval_T_gaussChebyshevNode_self (n : ℕ) (l : Fin n) :
    (T ℝ n).eval (gaussChebyshevNode n l) = 0 := by
  cases n with
  | zero => exact Fin.elim0 l
  | succ m =>
    rw [gaussChebyshevNode_succ]
    exact eval_T_chebyshevZeroNode m l

/-- The `n`-point Gauss–Chebyshev quadrature approximation to the `k`-th Chebyshev coefficient of
`f` on `[-1, 1]`: `c_{k,n} = (2 / n) ∑_{l=0}^{n-1} f(t_l) T_k(t_l)`. -/
@[expose]
noncomputable def gaussChebyshevApproxCoeff (n : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (2 / (n : ℝ)) * ∑ l : Fin n, f (gaussChebyshevNode n l) * (T ℝ k).eval (gaussChebyshevNode n l)

/-- Definitional formula for `Polynomial.Chebyshev.gaussChebyshevApproxCoeff`. -/
theorem gaussChebyshevApproxCoeff_def (n : ℕ) (f : ℝ → ℝ) (k : ℕ) :
    gaussChebyshevApproxCoeff n f k =
      (2 / (n : ℝ)) *
        ∑ l : Fin n, f (gaussChebyshevNode n l) * (T ℝ k).eval (gaussChebyshevNode n l) := by
  rfl

/-- The `n`-point Gauss–Chebyshev quadrature approximation to the `k`-th Chebyshev coefficient of
`f` on `[a, b]`: `c_{k,n}(f) = (2 / n) ∑_{l=0}^{n-1} f(G(t_l)) T_k(t_l)`. -/
noncomputable def intervalGaussChebyshevCoeff (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  gaussChebyshevApproxCoeff n (fun t ↦ f (affineMap a b t)) k

/-- Definitional formula for `Polynomial.Chebyshev.intervalGaussChebyshevCoeff`. -/
theorem intervalGaussChebyshevCoeff_def (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (k : ℕ) :
    intervalGaussChebyshevCoeff a b n f k =
      gaussChebyshevApproxCoeff n (fun t ↦ f (affineMap a b t)) k := by
  rfl

@[simp]
theorem intervalGaussChebyshevCoeff_neg_one_one (n : ℕ) (f : ℝ → ℝ) (k : ℕ) :
    intervalGaussChebyshevCoeff (-1) 1 n f k = gaussChebyshevApproxCoeff n f k := by
  simp [intervalGaussChebyshevCoeff_def]

@[simp]
theorem gaussChebyshevApproxCoeff_zero_fun (n k : ℕ) :
    gaussChebyshevApproxCoeff n (fun _ ↦ 0) k = 0 := by
  simp [gaussChebyshevApproxCoeff_def]

@[simp]
theorem intervalGaussChebyshevCoeff_zero_fun (a b : ℝ) (n k : ℕ) :
    intervalGaussChebyshevCoeff a b n (fun _ ↦ 0) k = 0 := by
  simp [intervalGaussChebyshevCoeff_def]

/-- The degree-`d` truncated Chebyshev partial sum on `[a, b]`:
`C_d[f](x) = c_0 / 2 + ∑_{j=1}^d c_j T_j(G⁻¹(x))`. -/
noncomputable def chebyshevPartialSum (a b : ℝ) (f : ℝ → ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  intervalChebyshevCoeff a b f 0 / 2 +
    ∑ j ∈ Finset.Icc 1 d, intervalChebyshevCoeff a b f j * (T ℝ j).eval (affineInv a b x)

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevPartialSum`. -/
theorem chebyshevPartialSum_def (a b : ℝ) (f : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    chebyshevPartialSum a b f d x =
      intervalChebyshevCoeff a b f 0 / 2 +
        ∑ j ∈ Finset.Icc 1 d,
          intervalChebyshevCoeff a b f j * (T ℝ j).eval (affineInv a b x) := by
  rfl

/-- The degree-`d` truncated Chebyshev approximation using `n` Gauss–Chebyshev quadrature points on
`[a, b]`: `C_{d,n}[f](x) = c_{0,n} / 2 + ∑_{j=1}^d c_{j,n} T_j(G⁻¹(x))`. -/
noncomputable def chebyshevApproxPartialSum (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  intervalGaussChebyshevCoeff a b n f 0 / 2 +
    ∑ j ∈ Finset.Icc 1 d,
      intervalGaussChebyshevCoeff a b n f j * (T ℝ j).eval (affineInv a b x)

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevApproxPartialSum`. -/
theorem chebyshevApproxPartialSum_def (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    chebyshevApproxPartialSum a b n f d x =
      intervalGaussChebyshevCoeff a b n f 0 / 2 +
        ∑ j ∈ Finset.Icc 1 d,
          intervalGaussChebyshevCoeff a b n f j * (T ℝ j).eval (affineInv a b x) := by
  rfl

/-- Continuity of the truncated Chebyshev partial sum `chebyshevPartialSum a b f d`. -/
@[fun_prop]
theorem continuous_chebyshevPartialSum (a b : ℝ) (f : ℝ → ℝ) (d : ℕ) :
    Continuous (chebyshevPartialSum a b f d) := by
  unfold chebyshevPartialSum
  fun_prop

/-- Continuity of the quadrature-approximated Chebyshev partial sum
`chebyshevApproxPartialSum a b n f d`. -/
@[fun_prop]
theorem continuous_chebyshevApproxPartialSum (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (d : ℕ) :
    Continuous (chebyshevApproxPartialSum a b n f d) := by
  unfold chebyshevApproxPartialSum
  fun_prop

end Polynomial.Chebyshev

end
