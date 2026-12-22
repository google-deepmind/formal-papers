module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevQuadrature.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Affine Interval Transplant and Discrete Chebyshev Quadrature Orthogonality

This module provides the affine interval-transplant machinery and discrete orthogonality identities
for first-kind Chebyshev quadrature on compact intervals $[a, b]$, factored onto the canonical
transport and node API in `PaperLib.NumericalAnalysis.Approximation.ChebyshevQuadrature.Basic`:

1. **Affine interval transplant (`affineIntervalMap`, `affineIntervalInv`)**: wrappers onto
   `affineMap` and `affineInv` for the orientation-preserving bijection
   $[-1, 1] \leftrightarrow [a, b]$ ($a < b$), together with pullback of
   `AbsolutelyContinuousOnInterval` and almost-everywhere `HasDerivAt`.
2. **Chebyshev quadrature nodes, coefficients, and discrete orthogonality**:
   wrappers `chebyshevQuadNode` / `chebyshevQuadCoeff` onto `gaussChebyshevNode` /
   `gaussChebyshevApproxCoeff`, real and complex partial sums `chebyshevQuadPartialSum` /
   `chebyshevComplexPartialSum`, exact integer-frequency discrete cosine orthogonality
   `sum_cos_chebyshevQuadNode_int`, and quadrature aliasing symmetries
   (`chebyshevQuadCoeff_odd_mul_self`, `chebyshevQuadCoeff_odd_mul_add`,
   `chebyshevQuadCoeff_add_two_mul`).

## Main declarations

* `Polynomial.Chebyshev.affineIntervalMap`, `Polynomial.Chebyshev.affineIntervalInv`
* `Polynomial.Chebyshev.chebyshevQuadNode`, `Polynomial.Chebyshev.chebyshevQuadCoeff`
* `Polynomial.Chebyshev.chebyshevQuadPartialSum`, `Polynomial.Chebyshev.chebyshevComplexPartialSum`
* `Polynomial.Chebyshev.sum_cos_chebyshevQuadNode_int`,
  `Polynomial.Chebyshev.sum_eval_T_chebyshevQuadNode`,
  `Polynomial.Chebyshev.chebyshevQuadCoeff_eval_T`
* `Polynomial.Chebyshev.chebyshevQuadCoeff_odd_mul_self`,
  `Polynomial.Chebyshev.chebyshevQuadCoeff_odd_mul_add`,
  `Polynomial.Chebyshev.chebyshevQuadCoeff_add_two_mul`

## References

* S. Akansha, S. Baskar, *Adaptive Pad\'e-Chebyshev Type Approximation of Piecewise Smooth
  Functions*, arXiv:2110.07173 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial Real ENNReal

namespace Polynomial.Chebyshev

/-! ### 1. Affine interval transplant -/

/-- The affine bijection mapping $[-1, 1]$ onto $[a, b]$:
$G_{a,b}(y) = a + \frac{b - a}{2}(y + 1)$, factored onto `Polynomial.Chebyshev.affineMap`. -/
@[expose] noncomputable def affineIntervalMap (a b y : ℝ) : ℝ :=
  affineMap a b y

/-- Definitional formula for `Polynomial.Chebyshev.affineIntervalMap`. -/
theorem affineIntervalMap_def (a b y : ℝ) :
    affineIntervalMap a b y = a + (b - a) * (y + 1) / 2 := by
  rw [affineIntervalMap, affineMap_def]; ring

/-- The inverse affine map sending $[a, b]$ onto $[-1, 1]$:
$G_{a,b}^{-1}(x) = \frac{2(x - a)}{b - a} - 1$, factored onto `Polynomial.Chebyshev.affineInv`. -/
@[expose] noncomputable def affineIntervalInv (a b x : ℝ) : ℝ :=
  affineInv a b x

/-- Definitional formula for `Polynomial.Chebyshev.affineIntervalInv`. -/
theorem affineIntervalInv_def (a b x : ℝ) :
    affineIntervalInv a b x = 2 * (x - a) / (b - a) - 1 := rfl

@[simp, grind =]
theorem affineIntervalMap_neg_one (a b : ℝ) : affineIntervalMap a b (-1) = a :=
  affineMap_neg_one a b

@[simp, grind =]
theorem affineIntervalMap_one (a b : ℝ) : affineIntervalMap a b 1 = b :=
  affineMap_one a b

@[simp, grind =]
theorem affineIntervalMap_zero (a b : ℝ) : affineIntervalMap a b 0 = (a + b) / 2 :=
  affineMap_zero a b

@[simp, grind =]
theorem affineIntervalMap_neg_one_one (y : ℝ) : affineIntervalMap (-1) 1 y = y :=
  affineMap_neg_one_one y

@[simp, grind =]
theorem affineIntervalInv_left (a b : ℝ) : affineIntervalInv a b a = -1 := by
  simp [affineIntervalInv_def]

@[simp, grind =]
theorem affineIntervalInv_right {a b : ℝ} (hab : a ≠ b) : affineIntervalInv a b b = 1 :=
  affineInv_right hab

@[simp, grind =]
theorem affineIntervalInv_affineIntervalMap {a b : ℝ} (hab : a ≠ b) (y : ℝ) :
    affineIntervalInv a b (affineIntervalMap a b y) = y :=
  affineInv_affineMap hab y

@[simp, grind =]
theorem affineIntervalMap_affineIntervalInv {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    affineIntervalMap a b (affineIntervalInv a b x) = x :=
  affineMap_affineInv hab x

theorem affineIntervalMap_mem_Icc {a b y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    affineIntervalMap a b y ∈ Set.Icc a b :=
  affineMap_mem_Icc hab hy

theorem mapsTo_Icc_affineIntervalMap {a b : ℝ} (hab : a ≤ b) :
    Set.MapsTo (affineIntervalMap a b) (Set.Icc (-1 : ℝ) 1) (Set.Icc a b) :=
  mapsTo_Icc_affineMap hab

theorem affineIntervalInv_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    affineIntervalInv a b x ∈ Set.Icc (-1 : ℝ) 1 :=
  affineInv_mem_Icc hab hx

theorem mapsTo_Icc_affineIntervalInv {a b : ℝ} (hab : a < b) :
    Set.MapsTo (affineIntervalInv a b) (Set.Icc a b) (Set.Icc (-1 : ℝ) 1) :=
  mapsTo_Icc_affineInv hab

theorem monotone_affineIntervalMap {a b : ℝ} (hab : a ≤ b) :
    Monotone (affineIntervalMap a b) :=
  monotone_affineMap hab

theorem strictMono_affineIntervalMap {a b : ℝ} (hab : a < b) :
    StrictMono (affineIntervalMap a b) :=
  strictMono_affineMap hab

theorem strictMono_affineIntervalInv {a b : ℝ} (hab : a < b) :
    StrictMono (affineIntervalInv a b) :=
  strictMono_affineInv hab

@[fun_prop] theorem continuous_affineIntervalMap (a b : ℝ) :
    Continuous (affineIntervalMap a b) :=
  continuous_affineMap a b

@[fun_prop] theorem continuous_affineIntervalInv (a b : ℝ) :
    Continuous (affineIntervalInv a b) :=
  continuous_affineInv a b

@[fun_prop] theorem contDiff_affineIntervalMap (a b : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (affineIntervalMap a b) :=
  contDiff_affineMap a b n

@[fun_prop] theorem contDiff_affineIntervalInv (a b : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (affineIntervalInv a b) :=
  contDiff_affineInv a b n

theorem hasDerivAt_affineIntervalMap (a b y : ℝ) :
    HasDerivAt (affineIntervalMap a b) ((b - a) / 2) y :=
  hasDerivAt_affineMap a b y

theorem deriv_affineIntervalMap (a b y : ℝ) : deriv (affineIntervalMap a b) y = (b - a) / 2 :=
  deriv_affineMap a b y

theorem hasDerivAt_affineIntervalInv (a b x : ℝ) :
    HasDerivAt (affineIntervalInv a b) (2 / (b - a)) x := by
  by_cases hab : a = b
  · subst hab
    have hconst : affineIntervalInv a a = fun _ ↦ (-1 : ℝ) := by
      ext t; simp [affineIntervalInv_def]
    rw [hconst, sub_self, div_zero]
    exact hasDerivAt_const x (-1)
  · exact hasDerivAt_affineInv hab x

theorem deriv_affineIntervalInv (a b x : ℝ) : deriv (affineIntervalInv a b) x = 2 / (b - a) :=
  (hasDerivAt_affineIntervalInv a b x).deriv

theorem intervalIntegral_comp_affineIntervalMap (a b : ℝ) (g : ℝ → ℝ) :
    ∫ x in a..b, g x = ((b - a) / 2) * ∫ y in (-1 : ℝ)..1, g (affineIntervalMap a b y) :=
  intervalIntegral_comp_affineMap a b g

theorem intervalIntegral_affineIntervalMap {a b : ℝ} (hab : a ≠ b) (g : ℝ → ℝ) :
    ∫ y in (-1 : ℝ)..1, g (affineIntervalMap a b y) = (2 / (b - a)) * ∫ x in a..b, g x :=
  intervalIntegral_affineMap hab g

theorem intervalIntegrable_comp_affineIntervalMap_iff {a b : ℝ} (hab : a ≠ b) (g : ℝ → ℝ) :
    IntervalIntegrable (fun y ↦ g (affineIntervalMap a b y)) volume (-1) 1 ↔
      IntervalIntegrable g volume a b :=
  intervalIntegrable_comp_affineMap_iff hab g

theorem absolutelyContinuousOnInterval_comp_affineIntervalMap {u : ℝ → ℝ} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (u ∘ affineIntervalMap a b) (-1) 1 := by
  have heq : (affineIntervalMap a b : ℝ → ℝ) = fun y ↦ ((b - a) / 2) * y + ((a + b) / 2) := by
    ext y; rw [affineIntervalMap_def]; ring
  have hmaps : Set.MapsTo (fun y : ℝ ↦ ((b - a) / 2) * y + ((a + b) / 2))
      (Set.uIcc (-1 : ℝ) 1) (Set.uIcc a b) := fun y hy ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy; rw [← heq]
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab]; exact affineIntervalMap_mem_Icc hab hy
    · rw [Set.uIcc_of_ge hba, affineIntervalMap_def]; have := sub_nonpos.mpr hba
      constructor <;> nlinarith [hy.1, hy.2]
  rw [heq]; exact hu.comp_affine ((b - a) / 2) ((a + b) / 2) hmaps

theorem ae_hasDerivAt_comp_affineIntervalMap {u u' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu' : ∀ᵐ x, x ∈ Set.Ioo a b → HasDerivAt u (u' x) x) :
    ∀ᵐ y, y ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivAt (u ∘ affineIntervalMap a b) (((b - a) / 2) * u' (affineIntervalMap a b y)) y := by
  let bad : Set ℝ := {x ∈ Set.Ioo a b | ¬ HasDerivAt u (u' x) x}
  let ind : ℝ → ℝ := bad.indicator (fun _ ↦ 1)
  have hind_ae : ind =ᵐ[volume] 0 := by
    filter_upwards [hu'] with x hx
    by_cases hmem : x ∈ bad
    · exact absurd (hx hmem.1) hmem.2
    · simp [ind, hmem]
  have hind_int : IntervalIntegrable ind volume a b :=
    (intervalIntegrable_const (c := 0)).congr_ae (hind_ae.symm.filter_mono ae_restrict_le)
  have hind_val : ∫ x in a..b, ind x = 0 := by
    rw [intervalIntegral.integral_congr_ae (hind_ae.mono fun x hx _ ↦ hx)]; simp
  have hcov := intervalIntegral_affineIntervalMap hab.ne ind
  rw [hind_val, mul_zero] at hcov
  have hcomp_int : IntervalIntegrable (fun y ↦ ind (affineIntervalMap a b y)) volume (-1) 1 :=
    (intervalIntegrable_comp_affineIntervalMap_iff hab.ne ind).mpr hind_int
  have hcomp_zero_Ioc : ∫ y in Set.Ioc (-1 : ℝ) 1, ind (affineIntervalMap a b y) = 0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hcov]
  have hcomp_ae_Ioc := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    hcomp_int.1).mp hcomp_zero_Ioc
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hcomp_ae_Ioc
  filter_upwards [hcomp_ae_Ioc] with y hy_ae hy_Ioo
  have hind0 : ind (affineIntervalMap a b y) = 0 := hy_ae ⟨hy_Ioo.1, hy_Ioo.2.le⟩
  have hnot_bad : affineIntervalMap a b y ∉ bad := fun hmem ↦ by
    simp only [ind, Set.indicator_of_mem hmem, one_ne_zero] at hind0
  have hmap_Ioo : affineIntervalMap a b y ∈ Set.Ioo a b := by
    rw [affineIntervalMap_def]; have := sub_pos.mpr hab
    constructor <;> nlinarith [hy_Ioo.1, hy_Ioo.2]
  have hdu : HasDerivAt u (u' (affineIntervalMap a b y)) (affineIntervalMap a b y) := by
    by_contra hnot; exact hnot_bad ⟨hmap_Ioo, hnot⟩
  exact (hdu.comp y (hasDerivAt_affineIntervalMap a b y)).congr_deriv (by ring)

/-! ### 2. Chebyshev quadrature nodes, coefficients, and discrete orthogonality -/

/-- The $n$ first-kind Chebyshev quadrature nodes
$t_{l+1} = \cos\bigl(\frac{(l + 1/2)\pi}{n}\bigr) \in [-1, 1]$ ($l : \mathrm{Fin}\,n$), factored
onto `Polynomial.Chebyshev.gaussChebyshevNode`. -/
@[expose] noncomputable def chebyshevQuadNode (n : ℕ) (l : Fin n) : ℝ :=
  gaussChebyshevNode n l

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevQuadNode`. -/
theorem chebyshevQuadNode_def (n : ℕ) (l : Fin n) :
    chebyshevQuadNode n l = Real.cos (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) := by
  rw [chebyshevQuadNode, gaussChebyshevNode_def]
  congr 1
  ring

theorem chebyshevQuadNode_mem_Icc (n : ℕ) (l : Fin n) :
    chebyshevQuadNode n l ∈ Set.Icc (-1 : ℝ) 1 :=
  gaussChebyshevNode_mem_Icc n l

theorem chebyshevQuadNode_eq_chebyshevZeroNode {n : ℕ} (hn : 1 ≤ n) (l : Fin n) :
    chebyshevQuadNode n l = chebyshevZeroNode (n - 1) ⟨l.val, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m => exact gaussChebyshevNode_succ m l

theorem strictAnti_chebyshevQuadNode (n : ℕ) : StrictAnti (chebyshevQuadNode n) :=
  strictAnti_gaussChebyshevNode n

theorem injective_chebyshevQuadNode (n : ℕ) : Function.Injective (chebyshevQuadNode n) :=
  injective_gaussChebyshevNode n

@[simp, grind =]
theorem eval_T_chebyshevQuadNode_self (n : ℕ) (l : Fin n) :
    (T ℝ n).eval (chebyshevQuadNode n l) = 0 :=
  eval_T_gaussChebyshevNode_self n l

/-- The $k$-th discrete Chebyshev quadrature coefficient of $f$ at $n$ nodes:
$c_{k, n}(f) = \frac{2}{n} \sum_{l=0}^{n-1} f(x_l)\, T_k(x_l)$, factored onto
`Polynomial.Chebyshev.gaussChebyshevApproxCoeff`. -/
@[expose] noncomputable def chebyshevQuadCoeff (f : ℝ → ℝ) (n k : ℕ) : ℝ :=
  gaussChebyshevApproxCoeff n f k

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevQuadCoeff`. -/
theorem chebyshevQuadCoeff_def (f : ℝ → ℝ) (n k : ℕ) :
    chebyshevQuadCoeff f n k =
      (2 / (n : ℝ)) *
        ∑ l : Fin n, f (chebyshevQuadNode n l) * (T ℝ k).eval (chebyshevQuadNode n l) := rfl

@[simp] theorem chebyshevQuadCoeff_zero_fun (n k : ℕ) :
    chebyshevQuadCoeff (fun _ ↦ 0) n k = 0 :=
  gaussChebyshevApproxCoeff_zero_fun n k

@[simp] theorem chebyshevQuadCoeff_zero_nodes (f : ℝ → ℝ) (k : ℕ) :
    chebyshevQuadCoeff f 0 k = 0 := by simp [chebyshevQuadCoeff_def]

theorem chebyshevQuadCoeff_add (f g : ℝ → ℝ) (n k : ℕ) :
    chebyshevQuadCoeff (fun x ↦ f x + g x) n k =
      chebyshevQuadCoeff f n k + chebyshevQuadCoeff g n k := by
  simp only [chebyshevQuadCoeff_def, add_mul, Finset.sum_add_distrib, mul_add]

theorem chebyshevQuadCoeff_const_mul (c : ℝ) (f : ℝ → ℝ) (n k : ℕ) :
    chebyshevQuadCoeff (fun x ↦ c * f x) n k = c * chebyshevQuadCoeff f n k := by
  simp only [chebyshevQuadCoeff_def, mul_assoc, ← Finset.mul_sum]; ring

/-- The degree-$d$ Chebyshev quadrature partial sum built from $n$-point quadrature coefficients:
$S_{d, n}(f)(x) = \frac{1}{2} c_{0, n}(f)\, T_0(x) + \sum_{k=1}^d c_{k, n}(f)\, T_k(x)$. -/
@[expose] noncomputable def chebyshevQuadPartialSum (f : ℝ → ℝ) (d n : ℕ) (x : ℝ) : ℝ :=
  (chebyshevQuadCoeff f n 0 / 2) * (T ℝ 0).eval x +
    ∑ k ∈ Finset.Icc 1 d, chebyshevQuadCoeff f n k * (T ℝ k).eval x

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevQuadPartialSum`. -/
theorem chebyshevQuadPartialSum_def (f : ℝ → ℝ) (d n : ℕ) (x : ℝ) :
    chebyshevQuadPartialSum f d n x =
      (chebyshevQuadCoeff f n 0 / 2) * (T ℝ 0).eval x +
        ∑ k ∈ Finset.Icc 1 d, chebyshevQuadCoeff f n k * (T ℝ k).eval x := rfl

@[fun_prop] theorem continuous_chebyshevQuadPartialSum (f : ℝ → ℝ) (d n : ℕ) :
    Continuous (chebyshevQuadPartialSum f d n) := by
  unfold chebyshevQuadPartialSum; fun_prop

@[fun_prop] theorem continuous_chebyshevQuadPartialSum_affineIntervalInv
    (f : ℝ → ℝ) (a b : ℝ) (d n : ℕ) :
    Continuous (fun x ↦
      chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)) :=
  (continuous_chebyshevQuadPartialSum _ d n).comp (continuous_affineIntervalInv a b)

/-- Complex Laurent/Taylor partial sum $\frac{1}{2} c_0 + \sum_{k=1}^d c_k z^k$ associated with a
real Chebyshev coefficient sequence $c$. -/
@[expose] noncomputable def chebyshevComplexPartialSum (c : ℕ → ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  ((c 0 / 2 : ℝ) : ℂ) + ∑ k ∈ Finset.Icc 1 d, (c k : ℂ) * z ^ k

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevComplexPartialSum`. -/
theorem chebyshevComplexPartialSum_def (c : ℕ → ℝ) (d : ℕ) (z : ℂ) :
    chebyshevComplexPartialSum c d z =
      ((c 0 / 2 : ℝ) : ℂ) + ∑ k ∈ Finset.Icc 1 d, (c k : ℂ) * z ^ k := rfl

theorem re_chebyshevComplexPartialSum_exp_I_mul (c : ℕ → ℝ) (d : ℕ) (θ : ℝ) :
    (chebyshevComplexPartialSum c d (Complex.exp (Complex.I * θ))).re =
      (c 0 / 2) * (T ℝ 0).eval (Real.cos θ) +
        ∑ k ∈ Finset.Icc 1 d, c k * (T ℝ k).eval (Real.cos θ) := by
  rw [chebyshevComplexPartialSum_def, Complex.add_re, Complex.ofReal_re, T_zero,
    Polynomial.eval_one, mul_one]
  congr 1; rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : Complex.exp (Complex.I * θ) ^ k = Complex.exp (↑((k : ℝ) * θ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hexp, Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, T_real_cos, Int.cast_natCast]
  ring

theorem re_chebyshevComplexPartialSum_chebyshevQuadCoeff (f : ℝ → ℝ) (d n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chebyshevComplexPartialSum (chebyshevQuadCoeff f n) d
        (Complex.exp (Complex.I * Real.arccos x))).re =
      chebyshevQuadPartialSum f d n x := by
  rw [re_chebyshevComplexPartialSum_exp_I_mul, Real.cos_arccos hx.1 hx.2,
    chebyshevQuadPartialSum_def]

/-- Exact integer-frequency discrete cosine sum at the $n$ first-kind Chebyshev quadrature nodes. -/
theorem sum_cos_chebyshevQuadNode_int {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    ∑ l : Fin n, Real.cos ((k : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) =
      if (2 * (n : ℤ)) ∣ k then (n : ℝ) * (-1 : ℝ) ^ (k / (2 * (n : ℤ))) else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hdvd : (2 * (n : ℤ)) ∣ k
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, hq⟩ := hdvd
    rw [show k / (2 * (n : ℤ)) = q from by rw [hq, Int.mul_ediv_cancel_left q (by omega)]]
    have hterm : ∀ l : Fin n,
        Real.cos ((k : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) = (-1 : ℝ) ^ q := fun l ↦ by
      have hang : (k : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) =
          ((q * (2 * (l : ℤ) + 1) : ℤ) : ℝ) * Real.pi := by
        have hkR : (k : ℝ) = 2 * (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [hkR]; push_cast; field_simp [hn_pos.ne']
      rw [hang, Real.cos_int_mul_pi, mul_add, mul_one, zpow_add₀ (by norm_num),
        show q * (2 * (l : ℤ)) = 2 * (q * (l : ℤ)) by ring, zpow_mul, zpow_two, neg_one_mul,
        neg_neg, one_zpow, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · simp only [hdvd, ↓reduceIte]
    let α : ℝ := (k : ℝ) * Real.pi / (2 * (n : ℝ))
    have hsin_ne : Real.sin α ≠ 0 := fun hsin0 ↦ by
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hk_eq : (k : ℝ) = ((2 * (n : ℤ) * m : ℤ) : ℝ) := by
        dsimp [α] at hm; push_cast; field_simp [hn_pos.ne', Real.pi_ne_zero] at hm ⊢; linarith
      exact hdvd ⟨m, Int.cast_injective hk_eq⟩
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_ne)
    rw [mul_zero, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun l : ℕ ↦
      2 * Real.sin α * Real.cos ((k : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ))))]
    have htele : ∀ l : ℕ,
        2 * Real.sin α * Real.cos ((k : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) =
          Real.sin ((2 * ((l + 1 : ℕ) : ℝ)) * α) - Real.sin ((2 * (l : ℝ)) * α) := fun l ↦ by
      rw [Real.sin_sub_sin, show (2 * ((l + 1 : ℕ) : ℝ) * α - 2 * (l : ℝ) * α) / 2 = α by
        push_cast; ring, show (2 * ((l + 1 : ℕ) : ℝ) * α + 2 * (l : ℝ) * α) / 2 =
        (k : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) by
        dsimp [α]; push_cast; field_simp [hn_pos.ne']; ring, mul_comm 2 (Real.sin α)]
    simp_rw [htele, Finset.sum_range_sub (fun l : ℕ ↦ Real.sin ((2 * (l : ℝ)) * α))]
    have hend : 2 * (n : ℝ) * α = (k : ℝ) * Real.pi := by dsimp [α]; field_simp [hn_pos.ne']
    rw [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero, hend]
    simp [Real.sin_int_mul_pi k]

theorem sum_eval_T_chebyshevQuadNode {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ l : Fin n, (T ℝ m).eval (chebyshevQuadNode n l) =
      if (2 * n) ∣ m then (n : ℝ) * (-1 : ℝ) ^ (m / (2 * n)) else 0 := by
  have hcos : ∀ l : Fin n, (T ℝ m).eval (chebyshevQuadNode n l) =
      Real.cos (((m : ℤ) : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) := fun l ↦ by
    rw [chebyshevQuadNode_def, T_real_cos, Int.cast_natCast]
  simp_rw [hcos, sum_cos_chebyshevQuadNode_int hn (m : ℤ)]
  have hdvd : (2 * (n : ℤ)) ∣ (m : ℤ) ↔ (2 * n) ∣ m := by exact_mod_cast Int.natCast_dvd_natCast
  by_cases h1 : (2 * (n : ℤ)) ∣ (m : ℤ)
  · have h2 : (2 * n) ∣ m := hdvd.mp h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
      show ((m : ℤ) / (2 * (n : ℤ))) = ((m / (2 * n) : ℕ) : ℤ) by norm_cast, zpow_natCast]
  · have h2 : ¬ ((2 * n) ∣ m) := fun h ↦ h1 (hdvd.mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

theorem chebyshevQuadCoeff_eval_T {n : ℕ} (hn : 1 ≤ n) (m d : ℕ) :
    chebyshevQuadCoeff (fun x ↦ (T ℝ m).eval x) n d =
      (if (2 * n) ∣ (m + d) then (-1 : ℝ) ^ ((m + d) / (2 * n)) else 0) +
      (if (2 * (n : ℤ)) ∣ ((m : ℤ) - (d : ℤ)) then
        (-1 : ℝ) ^ (((m : ℤ) - (d : ℤ)) / (2 * (n : ℤ))) else 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : ∀ l : Fin n,
      (T ℝ m).eval (chebyshevQuadNode n l) * (T ℝ d).eval (chebyshevQuadNode n l) =
        (Real.cos ((((m + d : ℕ) : ℤ) : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) +
          Real.cos ((((m : ℤ) - (d : ℤ) : ℤ) : ℝ) *
            (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)))) / 2 := by
    intro l; rw [chebyshevQuadNode_def, T_real_cos, T_real_cos, Int.cast_natCast, Int.cast_natCast]
    set θ : ℝ := ((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)
    have hc := Real.two_mul_cos_mul_cos ((m : ℝ) * θ) ((d : ℝ) * θ)
    rw [show (m : ℝ) * θ + (d : ℝ) * θ = (((m + d : ℕ) : ℤ) : ℝ) * θ by push_cast; ring,
      show (m : ℝ) * θ - (d : ℝ) * θ = (((m : ℤ) - (d : ℤ) : ℤ) : ℝ) * θ by push_cast; ring] at hc
    linarith
  rw [chebyshevQuadCoeff_def]
  simp_rw [hprod, ← Finset.sum_div, Finset.sum_add_distrib]
  have hs1 := sum_cos_chebyshevQuadNode_int hn ((m + d : ℕ) : ℤ)
  have hs2 := sum_cos_chebyshevQuadNode_int hn ((m : ℤ) - (d : ℤ))
  have h1 : (2 / (n : ℝ)) * ((∑ l : Fin n, Real.cos ((((m + d : ℕ) : ℤ) : ℝ) *
      (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)))) / 2) =
      if (2 * n) ∣ (m + d) then (-1 : ℝ) ^ ((m + d) / (2 * n)) else 0 := by
    rw [hs1]
    have hdvd : (2 * (n : ℤ)) ∣ ((m + d : ℕ) : ℤ) ↔ (2 * n) ∣ (m + d) := by
      exact_mod_cast Int.natCast_dvd_natCast
    by_cases h1' : (2 * (n : ℤ)) ∣ ((m + d : ℕ) : ℤ)
    · have h2' : (2 * n) ∣ (m + d) := hdvd.mp h1'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1' h, ite_eq_left_iff.mpr fun h ↦ absurd h2' h,
        show ((m + d : ℕ) : ℤ) / (2 * (n : ℤ)) = (((m + d) / (2 * n) : ℕ) : ℤ) by norm_cast,
        zpow_natCast]
      field_simp [hn_pos.ne']
    · have h2' : ¬ ((2 * n) ∣ (m + d)) := fun h ↦ h1' (hdvd.mpr h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1', ite_eq_right_iff.mpr fun h ↦ absurd h h2']
      simp
  have h2 : (2 / (n : ℝ)) * ((∑ l : Fin n, Real.cos ((((m : ℤ) - (d : ℤ) : ℤ) : ℝ) *
      (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)))) / 2) =
      if (2 * (n : ℤ)) ∣ ((m : ℤ) - (d : ℤ)) then
        (-1 : ℝ) ^ (((m : ℤ) - (d : ℤ)) / (2 * (n : ℤ))) else 0 := by
    rw [hs2]; split_ifs <;> [field_simp [hn_pos.ne']; simp]
  rw [add_div, mul_add, h1, h2]

theorem chebyshevQuadCoeff_odd_mul_self (f : ℝ → ℝ) {k n : ℕ} (hk : Odd k) (hn : 1 ≤ n) :
    chebyshevQuadCoeff f n (k * n) = 0 := by
  rw [chebyshevQuadCoeff_def]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  obtain ⟨r, rfl⟩ := hk
  have hang : ((2 * r + 1) * n : ℕ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) =
      (((2 * r + 1 : ℕ) * l + r : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
    push_cast; field_simp [hn_ne]; ring
  rw [chebyshevQuadNode_def, T_real_cos, Int.cast_natCast, hang, Real.cos_add_pi_div_two,
    Real.sin_nat_mul_pi, neg_zero, mul_zero]

theorem chebyshevQuadCoeff_odd_mul_add (f : ℝ → ℝ) {k n : ℕ} (hk : Odd k) (hn : 1 ≤ n)
    (j : ℕ) :
    chebyshevQuadCoeff f n (k * n + j) =
      -chebyshevQuadCoeff f n ((k * n : ℤ) - (j : ℤ)).natAbs := by
  rw [chebyshevQuadCoeff_def, chebyshevQuadCoeff_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← mul_neg]; congr 1
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  set θ : ℝ := ((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)
  have hcosA : Real.cos ((k * n : ℕ) * θ) = 0 := by
    obtain ⟨r, rfl⟩ := hk
    have hang : ((2 * r + 1) * n : ℕ) * θ =
        (((2 * r + 1 : ℕ) * l + r : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp [θ]; push_cast; field_simp [hn_ne]; ring
    rw [hang, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hsum_cos : Real.cos ((k * n : ℕ) * θ + (j : ℝ) * θ) +
      Real.cos ((k * n : ℕ) * θ - (j : ℝ) * θ) = 0 := by
    rw [Real.cos_add, Real.cos_sub, hcosA]; ring
  have hcos_abs : Real.cos ((k * n : ℕ) * θ - (j : ℝ) * θ) =
      Real.cos ((((k * n : ℤ) - (j : ℤ)).natAbs : ℝ) * θ) := by
    rcases Int.natAbs_eq ((k * n : ℤ) - (j : ℤ)) with _ | _
    · have hnat : ((k * n : ℤ) - (j : ℤ)).natAbs + j = k * n := by omega
      rw [← hnat, Nat.cast_add, add_mul, add_sub_cancel_right]
    · have hnat : ((k * n : ℤ) - (j : ℤ)).natAbs + k * n = j := by omega
      conv_lhs => rw [← hnat, Nat.cast_add, add_mul]
      rw [← Real.cos_neg]; congr 1; ring
  rw [chebyshevQuadNode_def, T_real_cos, T_real_cos, Int.cast_natCast, Int.cast_natCast,
    Nat.cast_add, add_mul]; linarith

theorem chebyshevQuadCoeff_odd_mul_add_of_le (f : ℝ → ℝ) {k n : ℕ} (hk : Odd k) (hn : 1 ≤ n)
    {j : ℕ} (hj : j ≤ k * n) :
    chebyshevQuadCoeff f n (k * n + j) = -chebyshevQuadCoeff f n (k * n - j) := by
  rw [chebyshevQuadCoeff_odd_mul_add f hk hn j, show ((k * n : ℤ) - (j : ℤ)).natAbs = k * n - j
    by omega]

theorem chebyshevQuadCoeff_add_two_mul (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    chebyshevQuadCoeff f n (k + 2 * n) = -chebyshevQuadCoeff f n k := by
  rw [chebyshevQuadCoeff_def, chebyshevQuadCoeff_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← mul_neg]; congr 1
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [chebyshevQuadNode_def, T_real_cos, T_real_cos, Int.cast_natCast, Int.cast_natCast]
  have hang : ((k + 2 * n : ℕ) : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) =
      (k : ℝ) * (((l : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) +
        (((2 * (l : ℕ) + 1 : ℕ) : ℤ) : ℝ) * Real.pi := by push_cast; field_simp [hn_ne]
  have hodd : Odd (2 * (l : ℕ) + 1) := ⟨(l : ℕ), rfl⟩
  rw [hang, Real.cos_add_int_mul_pi, zpow_natCast, hodd.neg_one_pow]
  ring

end Polynomial.Chebyshev
