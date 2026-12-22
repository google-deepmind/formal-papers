module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Holder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.MeanInequalities

/-!
# Finite-Dimensional $\ell_q$ Norm Inequalities and Strong Convexity of $\frac{1}{2}\|\cdot\|_q^2$

This module formalizes canonical finite-dimensional $\ell_q$ norms on `EuclideanSpace ℝ (Fin d)`
and establishes smoothness, dual-norm gradient identities, Lipschitz bounds, and $(q - 1)$-strong
convexity of the squared-norm potential $V_q(x) = \frac{1}{2} \|x - x_0\|_q^2$ for $1 < q \le 2$
(Ball–Carlen–Lieb 1994; Ben-Tal–Margalit–Nemirovski 2001):

1. **Canonical $\ell_q$ norm wrapper (`Convex.lpNorm`)**:
   Bridges `lpNorm q x := ‖WithLp.toLp q x.ofLp‖` to Mathlib's `PiLp` norm with complete
   `@[simp]` / `_def` API, monotonicity (`lpNorm_le_of_le`), dimension-dependent Hölder comparisons
   (`lpNorm_le_card_rpow_mul`, `lpNorm_le_card_rpow_mul_top`), the $\ell_1$-to-$\ell_q$ logarithmic
   approximation at $q = 1 + (\log d)^{-1}$ (`lpNorm_one_add_inv_log_le`,
   `lpNorm_one_le_exp_mul_one_add_inv_log`), and Hölder's inner product inequality
   (`abs_inner_le_lpNorm_mul`).
2. **Smoothness and $(q - 1)$-strong convexity of $V_q(x) = \frac{1}{2}\|x - x_0\|_q^2$**:
   Defines `Convex.lpSqPotential` and its explicit gradient `Convex.lpSqGrad`, proves global
   differentiability (`hasGradientAt_lpSqPotential`) for all $1 < q$, the dual-norm gradient
   identity (`lpNorm_lpSqGrad`), the diameter-Lipschitz increment bound
   (`lpSqPotential_sub_le_mul_lpNorm`), and $(q - 1)$-strong convexity with respect to
   $\|\cdot\|_q$ for $1 < q \le 2$ (`strongConvex_lpSqPotential`, `lpSqPotential_convex_comb_le`),
   together with Mathlib `StrongConvexOn` on `PiLp` and the scalar and `PiLp` Ball–Carlen–Lieb
   2-point inequalities (`ballCarlenLieb_real`, `ballCarlenLieb_piLp`).
3. **Exponent sharpness**:
   Proves that $\mu$-strong convexity fails for every $q > 2$ and $\mu > 0$
   (`not_strongConvex_lpSqPotential_of_two_lt`).

## Main declarations

* `Convex.lpNorm`, `Convex.lpNorm_def`, `Convex.lpNorm_nonneg`, `Convex.lpNorm_eq_zero_iff`,
  `Convex.lpNorm_zero`, `Convex.lpNorm_neg`, `Convex.lpNorm_smul`, `Convex.lpNorm_add_le`,
  `Convex.lpNorm_sub_comm`, `Convex.lpNorm_two_eq`, `Convex.lpNorm_one_eq`, `Convex.lpNorm_top_eq`,
  `Convex.lpNorm_rpow_eq_sum`, `Convex.lpNorm_ofReal_rpow_eq_sum`, `Convex.lpNorm_ofReal_eq_sum`.
* `Convex.lpNorm_le_of_le`, `Convex.lpNorm_le_card_rpow_mul`, `Convex.lpNorm_le_card_rpow_mul_top`,
  `Convex.lpNorm_one_add_inv_log_le`, `Convex.lpNorm_one_le_exp_mul_one_add_inv_log`,
  `Convex.abs_inner_le_lpNorm_mul`.
* `Convex.lpSqPotential`, `Convex.lpSqPotential_def`, `Convex.lpSqPotential_nonneg`,
  `Convex.lpSqPotential_self`, `Convex.lpSqGrad`, `Convex.lpSqGrad_def`, `Convex.lpSqGrad_apply`,
  `Convex.lpSqGrad_self`, `Convex.hasGradientAt_lpSqPotential`, `Convex.lpNorm_lpSqGrad`,
  `Convex.lpSqPotential_sub_le_mul_lpNorm`, `Convex.strongConvex_lpSqPotential`,
  `Convex.lpSqPotential_convex_comb_le`, `Convex.strongConvexOn_piLp_half_norm_sq`,
  `Convex.strongConvexOn_piLp_half_norm_sq_of_ennreal`, `Convex.ballCarlenLieb_real`,
  `Convex.ballCarlenLieb_piLp`.
* `Convex.not_strongConvex_lpSqPotential_of_two_lt`.

## References

* K. Ball, E. A. Carlen, and E. H. Lieb, *Sharp uniform convexity and smoothness inequalities
  for trace norms*, Invent. Math. 115 (1994), 463–482.
* A. Ben-Tal, T. Margalit, and A. Nemirovski, *The ordered subsets mirror descent optimization
  method with applications to tomography*, SIAM J. Optim. 12 (2001), 79–108.
* A. Beck and M. Teboulle, *Smoothing and first order methods: A unified framework*,
  SIAM J. Optim. 22 (2012), 557–580.
* Hongcheng Liu, Jindong Tong, *Metric Entropy-Free Sample Complexity Bounds for Sample Average
  Approximation in Convex Stochastic Programming*, arXiv:2401.00664 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Convex

/-! ### 1. Canonical $\ell_q$ norm wrapper on `EuclideanSpace ℝ (Fin d)` -/

section LpNormAPI

variable {d : ℕ}

/-- Canonical $\ell_q$ norm on `EuclideanSpace ℝ (Fin d)`, defined via `PiLp` as
`‖WithLp.toLp q x.ofLp‖`. -/
@[expose] def lpNorm (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp q x.ofLp‖

/-- Definitional formula for `Convex.lpNorm`. -/
theorem lpNorm_def (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm q x = ‖WithLp.toLp q x.ofLp‖ :=
  rfl

/-- `Convex.lpNorm q x` is nonnegative for every exponent `q : ℝ≥0∞`. -/
theorem lpNorm_nonneg (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ lpNorm q x := by
  rcases q.trichotomy with rfl | rfl | hq
  · rw [lpNorm_def, PiLp.norm_eq_card]
    positivity
  · rw [lpNorm_def, PiLp.norm_eq_ciSup]
    exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [lpNorm_def, PiLp.norm_eq_sum hq]
    exact Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

@[simp]
theorem lpNorm_zero (q : ℝ≥0∞) : lpNorm q (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rcases q.trichotomy with rfl | rfl | hq
  · simp [lpNorm_def, PiLp.norm_eq_card]
  · simp [lpNorm_def]
  · simp [lpNorm_def, PiLp.norm_eq_sum hq, Real.zero_rpow hq.ne',
      Real.zero_rpow (inv_ne_zero hq.ne')]

@[simp]
theorem lpNorm_neg (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm q (-x) = lpNorm q x := by
  rcases q.trichotomy with rfl | rfl | hq
  · simp [lpNorm_def, PiLp.norm_eq_card]
  · simp [lpNorm_def, PiLp.norm_eq_ciSup]
  · simp [lpNorm_def, PiLp.norm_eq_sum hq]

/-- `Convex.lpNorm q x = 0` if and only if `x = 0`, for every `q : ℝ≥0∞`. -/
@[simp]
theorem lpNorm_eq_zero_iff (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm q x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    ext i
    rcases q.trichotomy with rfl | rfl | hq
    · rw [lpNorm_def, PiLp.norm_eq_card] at hx
      by_contra hxi
      have hmem : i ∈ ({j : Fin d | ‖(WithLp.toLp 0 x.ofLp) j‖ ≠ 0} :
          Set (Fin d)).toFinite.toFinset := by
        simpa [PiLp.toLp_apply, Real.norm_eq_abs] using hxi
      have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
      rw [Nat.cast_eq_zero] at hx
      omega
    · have : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
      have h0 : WithLp.toLp ⊤ x.ofLp = 0 := norm_eq_zero.mp (by simpa [lpNorm_def] using hx)
      exact congrArg (fun z : PiLp ⊤ (fun _ : Fin d ↦ ℝ) ↦ z i) h0
    · rw [lpNorm_def, PiLp.norm_eq_sum hq,
        Real.rpow_eq_zero (sum_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _)
          (one_div_ne_zero hq.ne'),
        sum_eq_zero_iff_of_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _] at hx
      have hi := hx i (mem_univ i)
      rw [Real.rpow_eq_zero (norm_nonneg _) hq.ne', PiLp.toLp_apply, Real.norm_eq_abs,
        abs_eq_zero] at hi
      exact hi
  · rintro rfl
    exact lpNorm_zero q

/-- Positive definiteness of `Convex.lpNorm`: `0 < lpNorm q x ↔ x ≠ 0`. -/
theorem lpNorm_pos_iff (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    0 < lpNorm q x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (lpNorm_nonneg q x), ne_comm, ne_eq, lpNorm_eq_zero_iff]

/-- Absolute homogeneity of `Convex.lpNorm q` for `1 ≤ q`. -/
theorem lpNorm_smul {q : ℝ≥0∞} (hq : 1 ≤ q) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm q (c • x) = |c| * lpNorm q x := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rw [lpNorm_def, lpNorm_def, WithLp.ofLp_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `Convex.lpNorm q` when `1 ≤ q`. -/
theorem lpNorm_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) (x y : EuclideanSpace ℝ (Fin d)) :
    lpNorm q (x + y) ≤ lpNorm q x + lpNorm q y := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rw [lpNorm_def, lpNorm_def, lpNorm_def, WithLp.ofLp_add, WithLp.toLp_add]
  exact norm_add_le _ _

/-- Symmetry of the $\ell_q$ distance: `lpNorm q (x - y) = lpNorm q (y - x)`. -/
theorem lpNorm_sub_comm (q : ℝ≥0∞) (x y : EuclideanSpace ℝ (Fin d)) :
    lpNorm q (x - y) = lpNorm q (y - x) := by
  rw [← neg_sub x y, lpNorm_neg]

/-- At `q = 2`, `Convex.lpNorm 2 x` coincides with the Euclidean norm `‖x‖`. -/
@[simp]
theorem lpNorm_two_eq (x : EuclideanSpace ℝ (Fin d)) : lpNorm 2 x = ‖x‖ := by
  simp [lpNorm_def]

/-- At `q = 1`, `Convex.lpNorm 1 x = ∑ i, |x i|`. -/
@[simp]
theorem lpNorm_one_eq (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm 1 x = ∑ i : Fin d, |x i| := by
  rw [lpNorm_def, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- At `q = ⊤`, `Convex.lpNorm ⊤ x = ⨆ i, |x i|`. -/
@[simp]
theorem lpNorm_top_eq (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm ⊤ x = ⨆ i : Fin d, |x i| := by
  rw [lpNorm_def, PiLp.norm_eq_ciSup]
  simp [Real.norm_eq_abs]

/-- For finite positive `q`, `lpNorm q x ^ q.toReal = ∑ i, |x i| ^ q.toReal`. -/
theorem lpNorm_rpow_eq_sum {q : ℝ≥0∞} (hq0 : 0 < q) (hqtop : q ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm q x ^ q.toReal = ∑ i : Fin d, |x i| ^ q.toReal := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqtop
  rw [lpNorm_def, PiLp.norm_eq_sum hq, one_div,
    Real.rpow_inv_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _) hq.ne']
  refine sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs]

/-- For positive real `q`, `lpNorm (ENNReal.ofReal q) x ^ q = ∑ i, |x i| ^ q`. -/
theorem lpNorm_ofReal_rpow_eq_sum {q : ℝ} (hq : 0 < q) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm (ENNReal.ofReal q) x ^ q = ∑ i : Fin d, |x i| ^ q := by
  have h := lpNorm_rpow_eq_sum (ENNReal.ofReal_pos.mpr hq) ENNReal.ofReal_ne_top x
  rwa [ENNReal.toReal_ofReal hq.le] at h

/-- For positive real `q`, `lpNorm (ENNReal.ofReal q) x = (∑ i, |x i| ^ q) ^ (1 / q)`. -/
theorem lpNorm_ofReal_eq_sum {q : ℝ} (hq : 0 < q) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm (ENNReal.ofReal q) x = (∑ i : Fin d, |x i| ^ q) ^ (1 / q) := by
  have hq0 : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq.le]
    exact hq
  rw [lpNorm_def, PiLp.norm_eq_sum hq0, ENNReal.toReal_ofReal hq.le]
  refine congrArg (· ^ (1 / q)) (sum_congr rfl fun i _ ↦ ?_)
  simp [Real.norm_eq_abs]

end LpNormAPI

/-! ### 2. Monotonicity, Hölder comparisons, and logarithmic $\ell_1$-to-$\ell_q$ approximation -/

section LpNormComparisons

variable {d : ℕ}

/-- Coordinate bound by the $\ell_q$ norm for `0 < q ≤ ⊤`: `|x i| ≤ lpNorm q x`. -/
theorem abs_apply_le_lpNorm {q : ℝ≥0∞} (hq : 0 < q) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ lpNorm q x := by
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [lpNorm_top_eq]
    exact le_ciSup (Set.finite_range fun j : Fin d ↦ |x j|).bddAbove i
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqtop
    have hpow : |x i| ^ q.toReal ≤ lpNorm q x ^ q.toReal := by
      rw [lpNorm_rpow_eq_sum hq hqtop]
      exact single_le_sum (fun j _ ↦ rpow_nonneg (abs_nonneg (x j)) q.toReal) (mem_univ i)
    exact (Real.rpow_le_rpow_iff (abs_nonneg _) (lpNorm_nonneg q x) hqpos).mp hpow

/-- Monotonicity of finite-dimensional $\ell_q$ norms in the exponent:
for `1 ≤ q₁ ≤ q₂ ≤ ⊤`, `lpNorm q₂ x ≤ lpNorm q₁ x`. -/
theorem lpNorm_le_of_le {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ ≤ q₂)
    (x : EuclideanSpace ℝ (Fin d)) : lpNorm q₂ x ≤ lpNorm q₁ x := by
  have hq₁pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  rcases eq_or_ne q₂ ⊤ with rfl | hq₂top
  · rw [lpNorm_top_eq]
    rcases isEmpty_or_nonempty (Fin d) with hEmpty | hNonempty
    · simp [lpNorm_nonneg q₁ x]
    · exact ciSup_le fun i ↦ abs_apply_le_lpNorm hq₁pos x i
  · have hq₁top : q₁ ≠ ⊤ := ne_top_of_le_ne_top hq₂top hq₁₂
    have hq₁real : 0 < q₁.toReal := ENNReal.toReal_pos hq₁pos.ne' hq₁top
    have hle : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂top hq₁₂
    rw [lpNorm_def, lpNorm_def, PiLp.norm_eq_sum (hq₁real.trans_le hle),
      PiLp.norm_eq_sum hq₁real]
    simpa [PiLp.toLp_apply, Real.norm_eq_abs] using
      Real.rpow_sum_rpow_le (univ : Finset (Fin d)) (fun i _ ↦ abs_nonneg (x i)) hq₁real hle

/-- Finite-dimensional Hölder norm comparison: for `1 ≤ q₁ ≤ q₂`,
`lpNorm (ENNReal.ofReal q₁) x ≤ (d : ℝ) ^ (1 / q₁ - 1 / q₂) * lpNorm (ENNReal.ofReal q₂) x`. -/
theorem lpNorm_le_card_rpow_mul {q₁ q₂ : ℝ} (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ ≤ q₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm (ENNReal.ofReal q₁) x ≤
      (d : ℝ) ^ (1 / q₁ - 1 / q₂) * lpNorm (ENNReal.ofReal q₂) x := by
  have hq₁pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hq₂pos : 0 < q₂ := hq₁pos.trans_le hq₁₂
  have hr : 1 ≤ q₂ / q₁ := (one_le_div hq₁pos).mpr hq₁₂
  have hsum := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (univ : Finset (Fin d))
    (f := fun i ↦ |x i| ^ q₁) hr fun i _ ↦ rpow_nonneg (abs_nonneg (x i)) q₁
  have hrhs : ∑ i : Fin d, (|x i| ^ q₁) ^ (q₂ / q₁) = ∑ i : Fin d, |x i| ^ q₂ := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg (x i)), mul_div_cancel₀ _ hq₁pos.ne']
  rw [hrhs, card_univ, Fintype.card_fin] at hsum
  have hpow := Real.rpow_le_rpow (rpow_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) _)
    hsum (one_div_nonneg.mpr hq₂pos.le)
  rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _),
    Real.mul_rpow (rpow_nonneg (Nat.cast_nonneg d) _)
      (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (Nat.cast_nonneg d)] at hpow
  have hexp1 : (q₂ / q₁) * (1 / q₂) = 1 / q₁ := by field_simp [hq₁pos.ne', hq₂pos.ne']
  have hexp2 : (q₂ / q₁ - 1) * (1 / q₂) = 1 / q₁ - 1 / q₂ := by
    field_simp [hq₁pos.ne', hq₂pos.ne']
  rw [hexp1, hexp2, ← lpNorm_ofReal_eq_sum hq₁pos, ← lpNorm_ofReal_eq_sum hq₂pos] at hpow
  exact hpow

/-- Finite-dimensional $\ell_{q_1}$-to-$\ell_\infty$ comparison: for `1 ≤ q₁`,
`lpNorm (ENNReal.ofReal q₁) x ≤ (d : ℝ) ^ (1 / q₁) * lpNorm ⊤ x`. -/
theorem lpNorm_le_card_rpow_mul_top {q₁ : ℝ} (hq₁ : 1 ≤ q₁) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm (ENNReal.ofReal q₁) x ≤ (d : ℝ) ^ (1 / q₁) * lpNorm ⊤ x := by
  have hq₁pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hle : ∑ i : Fin d, |x i| ^ q₁ ≤ (d : ℝ) * lpNorm ⊤ x ^ q₁ := by
    calc ∑ i : Fin d, |x i| ^ q₁
        ≤ ∑ _i : Fin d, lpNorm ⊤ x ^ q₁ := sum_le_sum fun i _ ↦
          Real.rpow_le_rpow (abs_nonneg _) (abs_apply_le_lpNorm ENNReal.zero_lt_top x i) hq₁pos.le
      _ = (d : ℝ) * lpNorm ⊤ x ^ q₁ := by simp
  have hpow := Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hle
    (one_div_nonneg.mpr hq₁pos.le)
  rw [Real.mul_rpow (Nat.cast_nonneg d) (rpow_nonneg (lpNorm_nonneg ⊤ x) _),
    ← Real.rpow_mul (lpNorm_nonneg ⊤ x), mul_one_div_cancel hq₁pos.ne', Real.rpow_one,
    ← lpNorm_ofReal_eq_sum hq₁pos] at hpow
  exact hpow

/-- Lower comparison for the $\ell_{1 + 1 / \log d}$ approximation (`1 < d`):
`lpNorm (ENNReal.ofReal (1 + 1 / Real.log d)) x ≤ lpNorm 1 x`. -/
theorem lpNorm_one_add_inv_log_le (hd : 1 < d) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm (ENNReal.ofReal (1 + 1 / Real.log d)) x ≤ lpNorm 1 x := by
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
  have hq : 1 ≤ 1 + 1 / Real.log (d : ℝ) := le_add_of_nonneg_right (one_div_nonneg.mpr hlog.le)
  refine lpNorm_le_of_le le_rfl ?_ x
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq

/-- Upper $e$-factor comparison for the $\ell_{1 + 1 / \log d}$ approximation (`1 < d`):
`lpNorm 1 x ≤ Real.exp 1 * lpNorm (ENNReal.ofReal (1 + 1 / Real.log d)) x`. -/
theorem lpNorm_one_le_exp_mul_one_add_inv_log (hd : 1 < d) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm 1 x ≤ Real.exp 1 * lpNorm (ENNReal.ofReal (1 + 1 / Real.log d)) x := by
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt
  set q : ℝ := 1 + 1 / Real.log (d : ℝ)
  have hq : 1 ≤ q := le_add_of_nonneg_right (one_div_nonneg.mpr hlog.le)
  have hcomp := lpNorm_le_card_rpow_mul le_rfl hq x
  rw [ENNReal.ofReal_one, div_one] at hcomp
  have hexp_le : (d : ℝ) ^ (1 - 1 / q) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hd_gt)]
    refine Real.exp_le_exp.mpr ?_
    have hq_pos : 0 < q := zero_lt_one.trans_le hq
    have hident : 1 - 1 / q = 1 / (Real.log (d : ℝ) + 1) := by
      simp only [q]
      field_simp [hlog.ne']
      ring
    rw [hident, mul_one_div]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  exact hcomp.trans (mul_le_mul_of_nonneg_right hexp_le (lpNorm_nonneg _ x))

/-- **Hölder's inner product inequality** on `EuclideanSpace ℝ (Fin d)`:
for any `ENNReal.HolderConjugate p q`, `|⟪u, v⟫_ℝ| ≤ lpNorm p u * lpNorm q v`. -/
theorem abs_inner_le_lpNorm_mul {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q]
    (u v : EuclideanSpace ℝ (Fin d)) :
    |⟪u, v⟫_ℝ| ≤ lpNorm p u * lpNorm q v := by
  have hinner : |⟪u, v⟫_ℝ| ≤ ∑ i : Fin d, |u i| * |v i| := by
    rw [PiLp.inner_apply]
    calc |∑ i : Fin d, inner ℝ (u i) (v i)|
        ≤ ∑ i : Fin d, |inner ℝ (u i) (v i)| := abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |u i| * |v i| := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Real.inner_apply, abs_mul, mul_comm]
  refine hinner.trans ?_
  rcases p.trichotomy with rfl | rfl | hp0
  · exact absurd (ENNReal.HolderConjugate.ne_zero 0 q) (by simp)
  · have hq1 : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
    subst hq1
    calc ∑ i : Fin d, |u i| * |v i|
        ≤ ∑ i : Fin d, lpNorm ⊤ u * |v i| :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (abs_apply_le_lpNorm ENNReal.zero_lt_top u i) (abs_nonneg _)
      _ = lpNorm ⊤ u * lpNorm 1 v := by rw [← mul_sum, lpNorm_one_eq]
  · rcases q.trichotomy with rfl | rfl | hq0
    · exact absurd (ENNReal.HolderConjugate.ne_zero 0 p) (by simp)
    · have hp1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).mp rfl
      subst hp1
      calc ∑ i : Fin d, |u i| * |v i|
          ≤ ∑ i : Fin d, |u i| * lpNorm ⊤ v :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (abs_apply_le_lpNorm ENNReal.zero_lt_top v i) (abs_nonneg _)
        _ = lpNorm 1 u * lpNorm ⊤ v := by rw [← sum_mul, lpNorm_one_eq]
    · have hp_top : p ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hp0).2.ne
      have hq_top : q ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hq0).2.ne
      have hpq_real : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
      have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg (univ : Finset (Fin d)) hpq_real
        (fun i _ ↦ abs_nonneg (u i)) (fun i _ ↦ abs_nonneg (v i))
      refine hhol.trans_eq ?_
      rw [lpNorm_def, lpNorm_def, PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hq0]
      simp [Real.norm_eq_abs]

end LpNormComparisons

/-! ### 3. Squared $\ell_q$ potential $V_q$, gradient, and smoothness -/

section LpSqPotentialAndGrad

variable {d : ℕ}

/-- The squared $\ell_q$ potential $V_q(x) = \frac{1}{2} \|x - x_0\|_q^2$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def lpSqPotential (q : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * lpNorm (ENNReal.ofReal q) (x - x₀) ^ 2

/-- Definitional formula for `Convex.lpSqPotential`. -/
theorem lpSqPotential_def (q : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    lpSqPotential q x₀ x = (1 / 2 : ℝ) * lpNorm (ENNReal.ofReal q) (x - x₀) ^ 2 :=
  rfl

/-- `Convex.lpSqPotential` is everywhere nonnegative. -/
theorem lpSqPotential_nonneg (q : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lpSqPotential q x₀ x := by
  rw [lpSqPotential_def]
  positivity

@[simp]
theorem lpSqPotential_self (q : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    lpSqPotential q x₀ x₀ = 0 := by
  simp [lpSqPotential_def]

@[simp]
theorem lpSqPotential_two (x₀ x : EuclideanSpace ℝ (Fin d)) :
    lpSqPotential 2 x₀ x = (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 := by
  rw [lpSqPotential_def, show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num, lpNorm_two_eq]

/-- Explicit gradient $\nabla V_q(x)$ of `Convex.lpSqPotential q x₀`: coordinate `i` is
`lpNorm (ENNReal.ofReal q) (x - x₀) ^ (2 - q) * |(x - x₀) i| ^ (q - 2) * (x - x₀) i`
(which vanishes automatically when `x = x₀` or `(x - x₀) i = 0`). -/
@[expose] def lpSqGrad (q : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    lpNorm (ENNReal.ofReal q) (x - x₀) ^ (2 - q) * |(x - x₀) i| ^ (q - 2) * (x - x₀) i

/-- Definitional formula for `Convex.lpSqGrad`. -/
theorem lpSqGrad_def (q : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    lpSqGrad q x₀ x = WithLp.toLp 2 fun i ↦
      lpNorm (ENNReal.ofReal q) (x - x₀) ^ (2 - q) * |(x - x₀) i| ^ (q - 2) * (x - x₀) i :=
  rfl

@[simp]
theorem lpSqGrad_apply (q : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lpSqGrad q x₀ x i =
      lpNorm (ENNReal.ofReal q) (x - x₀) ^ (2 - q) * |(x - x₀) i| ^ (q - 2) * (x - x₀) i :=
  rfl

@[simp]
theorem lpSqGrad_self (q : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    lpSqGrad q x₀ x₀ = 0 := by
  ext i
  simp

@[simp]
theorem lpSqGrad_two (x₀ x : EuclideanSpace ℝ (Fin d)) :
    lpSqGrad 2 x₀ x = x - x₀ := by
  ext i
  simp

private lemma lpSqPotential_eq_sum_rpow {q : ℝ} (hq : 0 < q) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    lpSqPotential q x₀ x = (1 / 2 : ℝ) * (∑ i : Fin d, |x i - x₀ i| ^ q) ^ (2 / q) := by
  have hsum_nn : 0 ≤ ∑ i : Fin d, |x i - x₀ i| ^ q :=
    sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _
  rw [lpSqPotential_def, lpNorm_ofReal_eq_sum hq]
  simp only [PiLp.sub_apply]
  rw [← Real.rpow_two, ← Real.rpow_mul hsum_nn, show (1 / q) * 2 = 2 / q by ring]

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * |t| ^ (q - 2) * t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 t] fun s ↦ (-s) ^ q := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      rw [abs_of_neg hs]
    have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ q) ((-1) * q * (-t) ^ (q - 1)) t := by
      simpa using ((hasDerivAt_id t).neg).rpow_const (.inl (neg_pos.mpr ht).ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]
    have hpow : (-t) ^ (q - 1) = (-t) ^ (q - 2) * (-t) := by
      rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr ht), Real.rpow_one]
    rw [hpow]
    ring
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (q - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hq1.ne'] using
        (continuous_abs.rpow_const (fun _ ↦ .inr hq1.le)).tendsto 0
    filter_upwards [hlim.eventually (Iio_mem_nhds hc)] with s hs
    simp only [sub_zero, Real.norm_eq_abs, smul_zero, abs_zero,
      Real.zero_rpow (zero_lt_one.trans hq).ne']
    by_cases hs0 : s = 0
    · subst hs0
      simp [Real.zero_rpow (zero_lt_one.trans hq).ne']
    · have hsabs : 0 < |s| := abs_pos.mpr hs0
      have hmul : |s| ^ q = |s| ^ (q - 1) * |s| := by
        rw [← Real.rpow_add_one hsabs.ne' (q - 1), sub_add_cancel]
      rw [hmul, abs_of_nonneg (mul_nonneg (rpow_nonneg hsabs.le _) hsabs.le)]
      exact mul_le_mul_of_nonneg_right hs.le hsabs.le
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 t] fun s ↦ s ^ q := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (.inl ht.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]
    have hpow : t ^ (q - 1) = t ^ (q - 2) * t := by
      rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
    rw [hpow]
    ring

/-- Global Fréchet differentiability and gradient of $V_q(x) = \frac{1}{2}\|x - x_0\|_q^2$
for every exponent `1 < q`, including at `x = x₀` and across coordinate hyperplanes. -/
theorem hasGradientAt_lpSqPotential {q : ℝ} (hq : 1 < q) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (lpSqPotential q x₀) (lpSqGrad q x₀ x) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    rw [lpSqGrad_self, hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    set K : ℝ := (1 / 2 : ℝ) * ((d : ℝ) ^ (1 / q)) ^ 2 + 1
    have hKpos : 0 < K := by positivity
    filter_upwards [Metric.ball_mem_nhds x (div_pos hc hKpos)] with y hy
    have hdist : ‖y - x‖ < c / K := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hnorm_le : lpNorm (ENNReal.ofReal q) (y - x) ≤ (d : ℝ) ^ (1 / q) * ‖y - x‖ := by
      calc lpNorm (ENNReal.ofReal q) (y - x)
          ≤ (d : ℝ) ^ (1 / q) * lpNorm ⊤ (y - x) := lpNorm_le_card_rpow_mul_top hq.le _
        _ ≤ (d : ℝ) ^ (1 / q) * lpNorm 2 (y - x) := by
            gcongr
            exact lpNorm_le_of_le (by norm_num) le_top _
        _ = (d : ℝ) ^ (1 / q) * ‖y - x‖ := by rw [lpNorm_two_eq]
    have hsq : lpNorm (ENNReal.ofReal q) (y - x) ^ 2 ≤ ((d : ℝ) ^ (1 / q)) ^ 2 * ‖y - x‖ ^ 2 := by
      have h1 : 0 ≤ lpNorm (ENNReal.ofReal q) (y - x) := lpNorm_nonneg _ _
      have h2 : lpNorm (ENNReal.ofReal q) (y - x) ≤ (d : ℝ) ^ (1 / q) * ‖y - x‖ := hnorm_le
      nlinarith [sq_nonneg ((d : ℝ) ^ (1 / q) * ‖y - x‖ - lpNorm (ENNReal.ofReal q) (y - x))]
    simp only [lpSqPotential_self, sub_zero, inner_zero_left, Real.norm_eq_abs]
    rw [abs_of_nonneg (lpSqPotential_nonneg q x y), lpSqPotential_def]
    calc (1 / 2 : ℝ) * lpNorm (ENNReal.ofReal q) (y - x) ^ 2
        ≤ (1 / 2 : ℝ) * (((d : ℝ) ^ (1 / q)) ^ 2 * ‖y - x‖ ^ 2) := by gcongr
      _ ≤ K * ‖y - x‖ * ‖y - x‖ := by
          have : (1 / 2 : ℝ) * ((d : ℝ) ^ (1 / q)) ^ 2 ≤ K := by simp [K]
          nlinarith [sq_nonneg ‖y - x‖]
      _ ≤ K * (c / K) * ‖y - x‖ := by
          gcongr
      _ = c * ‖y - x‖ := by
          rw [mul_div_cancel₀ _ hKpos.ne']
  · have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
    have hN_pos : 0 < lpNorm (ENNReal.ofReal q) (x - x₀) :=
      (lpNorm_pos_iff (ENNReal.ofReal q) (x - x₀)).mpr hne
    have hS_pos : 0 < ∑ i : Fin d, |x i - x₀ i| ^ q := by
      have h := lpNorm_ofReal_rpow_eq_sum hq0 (x - x₀)
      simp only [PiLp.sub_apply] at h
      rw [← h]
      exact rpow_pos_of_pos hN_pos q
    let S : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ i : Fin d, |y i - x₀ i| ^ q
    have hS_deriv : HasFDerivAt S
        (∑ i : Fin d, (q * |x i - x₀ i| ^ (q - 2) * (x i - x₀ i)) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i - x₀ i)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) x := by
        simpa using (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).sub_const (x₀ i)
      exact (hasDerivAt_abs_rpow hq (x i - x₀ i)).comp_hasFDerivAt x hcoord
    have houter : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ (2 / q))
        ((1 / 2 : ℝ) * ((2 / q) * (S x) ^ (2 / q - 1))) (S x) := by
      simpa using (((hasDerivAt_id (S x)).rpow_const (p := 2 / q)
        (.inl hS_pos.ne')).const_mul (1 / 2 : ℝ))
    have hcomp := houter.comp_hasFDerivAt x hS_deriv
    have hfun_eq : (fun y ↦ (1 / 2 : ℝ) * S y ^ (2 / q)) = lpSqPotential q x₀ := by
      ext y
      exact (lpSqPotential_eq_sum_rpow hq0 x₀ y).symm
    rw [← hfun_eq, hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext v
    have hS_pow : S x ^ (2 / q - 1) = lpNorm (ENNReal.ofReal q) (x - x₀) ^ (2 - q) := by
      have hSx_eq : S x = lpNorm (ENNReal.ofReal q) (x - x₀) ^ q := by
        have h := lpNorm_ofReal_rpow_eq_sum hq0 (x - x₀)
        simpa [S, PiLp.sub_apply] using h.symm
      rw [hSx_eq, ← Real.rpow_mul hN_pos.le]
      congr 1
      field_simp [hq0.ne']
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Real.inner_apply,
      lpSqGrad_apply, PiLp.sub_apply, FunLike.coe_smul, FunLike.coe_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply, hS_pow]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hcoeff : (1 / 2 : ℝ) * (2 / q * lpNorm (ENNReal.ofReal q) (x - x₀) ^ (2 - q)) *
        (q * |x i - x₀ i| ^ (q - 2) * (x i - x₀ i)) =
        lpNorm (ENNReal.ofReal q) (x - x₀) ^ (2 - q) * |x i - x₀ i| ^ (q - 2) * (x i - x₀ i) := by
      field_simp [hq0.ne']
    rw [← mul_assoc, hcoeff]

/-- Dual-norm gradient identity: for `1 < q`, letting `p := q / (q - 1)`,
`lpNorm (ENNReal.ofReal p) (lpSqGrad q x₀ x) = lpNorm (ENNReal.ofReal q) (x - x₀)`. -/
theorem lpNorm_lpSqGrad {q : ℝ} (hq : 1 < q) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    lpNorm (ENNReal.ofReal (q / (q - 1))) (lpSqGrad q x₀ x) =
      lpNorm (ENNReal.ofReal q) (x - x₀) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp_pos : 0 < q / (q - 1) := div_pos hq0 hq1
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    simp
  · have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
    have hN_pos : 0 < lpNorm (ENNReal.ofReal q) (x - x₀) :=
      (lpNorm_pos_iff (ENNReal.ofReal q) (x - x₀)).mpr hne
    set N : ℝ := lpNorm (ENNReal.ofReal q) (x - x₀)
    set p : ℝ := q / (q - 1)
    have hcoord_abs : ∀ i : Fin d, |lpSqGrad q x₀ x i| = N ^ (2 - q) * |(x - x₀) i| ^ (q - 1) := by
      intro i
      rw [lpSqGrad_apply, abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg hN_pos.le _),
        abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      by_cases hi : (x - x₀) i = 0
      · simp [hi, Real.zero_rpow hq1.ne']
      · have hi_pos : 0 < |(x - x₀) i| := abs_pos.mpr hi
        rw [mul_assoc, ← Real.rpow_add_one hi_pos.ne']
        ring_nf
    have hcoord_p : ∀ i : Fin d,
        |lpSqGrad q x₀ x i| ^ p = N ^ ((2 - q) * p) * |(x - x₀) i| ^ q := by
      intro i
      rw [hcoord_abs i, Real.mul_rpow (rpow_nonneg hN_pos.le _) (rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul (abs_nonneg _),
        show (q - 1) * p = q by simp only [p]; field_simp [hq1.ne']]
    rw [lpNorm_ofReal_eq_sum hp_pos]
    simp_rw [hcoord_p]
    rw [← mul_sum, ← lpNorm_ofReal_rpow_eq_sum hq0 (x - x₀), ← Real.rpow_add hN_pos]
    have hexp : (2 - q) * p + q = p := by
      simp only [p]
      field_simp [hq1.ne']
      ring
    rw [hexp, ← Real.rpow_mul hN_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Exact increment estimate for `Convex.lpSqPotential` when `1 ≤ q`. -/
theorem abs_lpSqPotential_sub_le {q : ℝ} (hq : 1 ≤ q) (x₀ x y : EuclideanSpace ℝ (Fin d)) :
    |lpSqPotential q x₀ x - lpSqPotential q x₀ y| ≤
      ((lpNorm (ENNReal.ofReal q) (x - x₀) + lpNorm (ENNReal.ofReal q) (y - x₀)) / 2) *
        lpNorm (ENNReal.ofReal q) (x - y) := by
  have hq_enn : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have htri1 : lpNorm (ENNReal.ofReal q) (x - x₀) - lpNorm (ENNReal.ofReal q) (y - x₀) ≤
      lpNorm (ENNReal.ofReal q) (x - y) := by
    have h := lpNorm_add_le hq_enn (x - y) (y - x₀)
    rw [show (x - y) + (y - x₀) = x - x₀ by abel] at h
    linarith
  have htri2 : lpNorm (ENNReal.ofReal q) (y - x₀) - lpNorm (ENNReal.ofReal q) (x - x₀) ≤
      lpNorm (ENNReal.ofReal q) (x - y) := by
    have h := lpNorm_add_le hq_enn (y - x) (x - x₀)
    rw [show (y - x) + (x - x₀) = y - x₀ by abel, lpNorm_sub_comm _ y x] at h
    linarith
  have habs : |lpNorm (ENNReal.ofReal q) (x - x₀) - lpNorm (ENNReal.ofReal q) (y - x₀)| ≤
      lpNorm (ENNReal.ofReal q) (x - y) := abs_le.mpr ⟨by linarith, htri1⟩
  have hdiff : lpSqPotential q x₀ x - lpSqPotential q x₀ y =
      ((lpNorm (ENNReal.ofReal q) (x - x₀) + lpNorm (ENNReal.ofReal q) (y - x₀)) / 2) *
        (lpNorm (ENNReal.ofReal q) (x - x₀) - lpNorm (ENNReal.ofReal q) (y - x₀)) := by
    simp only [lpSqPotential_def]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (add_nonneg (lpNorm_nonneg _ _)
    (lpNorm_nonneg _ _)) zero_le_two)]
  exact mul_le_mul_of_nonneg_left habs (div_nonneg (add_nonneg (lpNorm_nonneg _ _)
    (lpNorm_nonneg _ _)) zero_le_two)

/-- Diameter-Lipschitz bound for `Convex.lpSqPotential`: if `x, y, x₀ ∈ X` with
`lpNorm (ENNReal.ofReal q) (u - v) ≤ D` on `X`, then
`|lpSqPotential q x₀ x - lpSqPotential q x₀ y| ≤ D * lpNorm (ENNReal.ofReal q) (x - y)`. -/
theorem lpSqPotential_sub_le_mul_lpNorm {q : ℝ} (hq : 1 ≤ q) {X : Set (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} (hD : ∀ u ∈ X, ∀ v ∈ X, lpNorm (ENNReal.ofReal q) (u - v) ≤ D)
    {x₀ x y : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (hx : x ∈ X) (hy : y ∈ X) :
    |lpSqPotential q x₀ x - lpSqPotential q x₀ y| ≤ D * lpNorm (ENNReal.ofReal q) (x - y) := by
  refine (abs_lpSqPotential_sub_le hq x₀ x y).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [hD x hx x₀ hx₀, hD y hy x₀ hx₀])
    (lpNorm_nonneg _ _)

end LpSqPotentialAndGrad

/-! ### 4. $(q - 1)$-strong convexity of $V_q$ for $1 < q \le 2$ -/

section StrongConvexity

variable {d : ℕ}

private lemma le_of_continuousOn_of_hasDerivAt_nonneg_of_card_le
    (n : ℕ) {f f' : ℝ → ℝ} {B : Finset ℝ} {a b : ℝ} (hab : a ≤ b)
    (hn : (B.filter fun t ↦ a < t ∧ t < b).card ≤ n)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ B → HasDerivAt f (f' t) t ∧ 0 ≤ f' t) :
    f a ≤ f b := by
  induction n generalizing a b with
  | zero =>
    have hmem : ∀ t ∈ Set.Ioo a b, t ∉ B := by
      intro t ht htB
      have hpos : 0 < (B.filter fun s ↦ a < s ∧ s < b).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htB, ht⟩⟩
      omega
    have hmono : MonotoneOn f (Set.Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ht (hmem t ht)).1.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd := hderiv t ht (hmem t ht)
        rw [hd.1.deriv]
        exact hd.2
    exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  | succ n ih =>
    by_cases h_empty : (B.filter fun t ↦ a < t ∧ t < b) = ∅
    · refine ih hab (by simp [h_empty]) hcont hderiv
    · obtain ⟨c, hc⟩ := Finset.ne_empty_iff_nonempty.mp h_empty
      obtain ⟨hcB, hac, hcb⟩ := Finset.mem_filter.mp hc
      have hsub_left : B.filter (fun t ↦ a < t ∧ t < c) ⊆
          (B.filter fun t ↦ a < t ∧ t < b).erase c := by
        intro t ht
        obtain ⟨htB, hat, htc⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_erase.mpr ⟨htc.ne, Finset.mem_filter.mpr ⟨htB, hat, htc.trans hcb⟩⟩
      have hsub_right : B.filter (fun t ↦ c < t ∧ t < b) ⊆
          (B.filter fun t ↦ a < t ∧ t < b).erase c := by
        intro t ht
        obtain ⟨htB, hct, htb⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_erase.mpr ⟨hct.ne', Finset.mem_filter.mpr ⟨htB, hac.trans hct, htb⟩⟩
      have hcard_left : (B.filter fun t ↦ a < t ∧ t < c).card ≤ n := by
        have := (Finset.card_le_card hsub_left).trans_eq (Finset.card_erase_of_mem hc)
        omega
      have hcard_right : (B.filter fun t ↦ c < t ∧ t < b).card ≤ n := by
        have := (Finset.card_le_card hsub_right).trans_eq (Finset.card_erase_of_mem hc)
        omega
      have hfc1 := ih hac.le hcard_left (hcont.mono (Set.Icc_subset_Icc_right hcb.le))
        fun t ht htB ↦ hderiv t ⟨ht.1, ht.2.trans hcb⟩ htB
      have hfc2 := ih hcb.le hcard_right (hcont.mono (Set.Icc_subset_Icc_left hac.le))
        fun t ht htB ↦ hderiv t ⟨hac.trans ht.1, ht.2⟩ htB
      exact hfc1.trans hfc2

private lemma continuous_lpNorm (q : ℝ≥0∞) (hq : 1 ≤ q) :
    Continuous (lpNorm q : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp q x.ofLp) :=
    (PiLp.continuous_toLp q _).comp (PiLp.continuous_ofLp 2 _)
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖WithLp.toLp q x.ofLp‖
  exact continuous_norm.comp hcont

private lemma continuous_abs_rpow_mul_self {q : ℝ} (hq : 1 < q) :
    Continuous fun t : ℝ ↦ |t| ^ (q - 2) * t := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt]
    simp only [abs_zero, mul_zero]
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (q - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hq1.ne'] using
        (continuous_abs.rpow_const (fun _ ↦ .inr hq1.le)).tendsto 0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hlim)
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg s) _)]
    by_cases hs : s = 0
    · simp [hs, Real.zero_rpow hq1.ne']
    · rw [← Real.rpow_add_one (abs_pos.mpr hs).ne' (q - 2),
        show q - 2 + 1 = q - 1 by ring]
  · refine ((continuousAt_id.abs.rpow_const (.inl (abs_pos.mpr ht).ne')).mul continuousAt_id)

private lemma continuous_lpSqGrad {q : ℝ} (hq : 1 < q) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (lpSqGrad q x₀) := by
  have hq_enn : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    rw [ContinuousAt, lpSqGrad_self]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦
        √(d : ℝ) * lpNorm (ENNReal.ofReal q) (z - x)) (𝓝 x) (𝓝 0) := by
      have hc : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
          √(d : ℝ) * lpNorm (ENNReal.ofReal q) (z - x) :=
        continuous_const.mul
          ((continuous_lpNorm _ hq_enn).comp (continuous_id.sub continuous_const))
      simpa using hc.tendsto x
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) hlim
    rw [EuclideanSpace.norm_eq]
    calc √(∑ i : Fin d, ‖lpSqGrad q x z i‖ ^ 2)
        ≤ √(∑ _i : Fin d, lpNorm (ENNReal.ofReal q) (z - x) ^ 2) := by
          refine Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ ?_)
          rw [Real.norm_eq_abs, sq_abs]
          have hbound : |lpSqGrad q x z i| ≤ lpNorm (ENNReal.ofReal q) (z - x) := by
            rw [lpSqGrad_apply, abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg (lpNorm_nonneg _ _) _),
              abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
            by_cases hz : z = x
            · simp [hz]
            · have hN_pos : 0 < lpNorm (ENNReal.ofReal q) (z - x) :=
                (lpNorm_pos_iff (ENNReal.ofReal q) (z - x)).mpr (sub_ne_zero.mpr hz)
              by_cases hi : (z - x) i = 0
              · simp [hi, lpNorm_nonneg]
              · have hi_pos : 0 < |(z - x) i| := abs_pos.mpr hi
                have hi_le : |(z - x) i| ≤ lpNorm (ENNReal.ofReal q) (z - x) :=
                  abs_apply_le_lpNorm (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)) (z - x) i
                rw [mul_assoc, ← Real.rpow_add_one hi_pos.ne',
                  show q - 2 + 1 = q - 1 by ring]
                calc lpNorm (ENNReal.ofReal q) (z - x) ^ (2 - q) * |(z - x) i| ^ (q - 1)
                    ≤ lpNorm (ENNReal.ofReal q) (z - x) ^ (2 - q) *
                        lpNorm (ENNReal.ofReal q) (z - x) ^ (q - 1) := by
                      gcongr
                  _ = lpNorm (ENNReal.ofReal q) (z - x) := by
                      rw [← Real.rpow_add hN_pos, show (2 - q) + (q - 1) = 1 by ring, Real.rpow_one]
          have hsq : lpSqGrad q x z i ^ 2 ≤ lpNorm (ENNReal.ofReal q) (z - x) ^ 2 := by
            rw [← sq_abs (lpSqGrad q x z i)]
            exact sq_le_sq' (by linarith [abs_nonneg (lpSqGrad q x z i)]) hbound
          exact hsq
      _ = √(d : ℝ) * lpNorm (ENNReal.ofReal q) (z - x) := by
          simp [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (lpNorm_nonneg _ _)]
  · have hN_pos : 0 < lpNorm (ENNReal.ofReal q) (x - x₀) :=
      (lpNorm_pos_iff (ENNReal.ofReal q) (x - x₀)).mpr (sub_ne_zero.mpr hxx₀)
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto _).comp
      (continuousAt_pi.mpr fun i ↦ ?_)
    have hnorm_cont : ContinuousAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦ lpNorm (ENNReal.ofReal q) (z - x₀) ^ (2 - q)) x :=
      ((continuous_lpNorm _ hq_enn).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).rpow_const (.inl hN_pos.ne')
    have hcoord_cont : ContinuousAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦ |(z - x₀) i| ^ (q - 2) * (z - x₀) i) x :=
      (continuous_abs_rpow_mul_self hq).continuousAt.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.comp
          (continuousAt_id.sub continuousAt_const))
    have hmul_cont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) ↦
        lpNorm (ENNReal.ofReal q) (z - x₀) ^ (2 - q) *
          (|(z - x₀) i| ^ (q - 2) * (z - x₀) i)) x :=
      hnorm_cont.mul hcoord_cont
    simpa only [mul_assoc] using hmul_cont

private lemma hasDerivAt_abs_rpow_sub_two_mul_self {q : ℝ} (_hq : 1 < q) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (q - 2) * s) ((q - 1) * |t| ^ (q - 2)) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hev : (fun s : ℝ ↦ |s| ^ (q - 2) * s) =ᶠ[𝓝 t] fun s ↦ -((-s) ^ (q - 1)) := by
      filter_upwards [eventually_lt_nhds hneg] with s hs
      have hspos : 0 < -s := neg_pos.mpr hs
      rw [abs_of_neg hs, show -((-s) ^ (q - 1)) = (-s) ^ (q - 2) * s by
        rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hspos, Real.rpow_one]; ring]
    have hd : HasDerivAt (fun s : ℝ ↦ -((-s) ^ (q - 1)))
        (-((-1) * (q - 1) * (-t) ^ ((q - 1) - 1))) t :=
      (((hasDerivAt_id t).neg).rpow_const (.inl (neg_pos.mpr hneg).ne')).neg
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hneg]
    ring_nf
  · have hev : (fun s : ℝ ↦ |s| ^ (q - 2) * s) =ᶠ[𝓝 t] fun s ↦ s ^ (q - 1) := by
      filter_upwards [eventually_gt_nhds hpos] with s hs
      rw [abs_of_pos hs, show s ^ (q - 1) = s ^ (q - 2) * s by
        rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one]]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (q - 1)) ((q - 1) * t ^ ((q - 1) - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := q - 1) (.inl hpos.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hpos]
    ring_nf

private lemma reverse_holder_lpNorm_sq {q : ℝ} (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    {z h : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (hcoord : ∀ i : Fin d, h i ≠ 0 → z i ≠ 0) :
    lpNorm (ENNReal.ofReal q) h ^ 2 ≤
      lpNorm (ENNReal.ofReal q) z ^ (2 - q) * ∑ i : Fin d, |z i| ^ (q - 2) * h i ^ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  have hN_pos : 0 < lpNorm (ENNReal.ofReal q) z :=
    (lpNorm_pos_iff (ENNReal.ofReal q) z).mpr hz
  rcases eq_or_lt_of_le hq₂ with rfl | hq_lt
  · simp only [sub_self, Real.rpow_zero, one_mul]
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [h2, lpNorm_two_eq, EuclideanSpace.real_norm_sq_eq]
  · have h2q_pos : 0 < 2 - q := sub_pos.mpr hq_lt
    have hpq : (2 / q).HolderConjugate (2 / (2 - q)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hq0).mpr hq_lt, ?_⟩
      field_simp [hq0.ne', h2q_pos.ne']
      ring
    let a : Fin d → ℝ := fun i ↦ if h i = 0 then 0 else (|z i| ^ (q - 2) * h i ^ 2) ^ (q / 2)
    let b : Fin d → ℝ := fun i ↦ (|z i| ^ q) ^ ((2 - q) / 2)
    have ha_nn : ∀ i ∈ (univ : Finset (Fin d)), 0 ≤ a i := fun i _ ↦ by
      dsimp [a]; split_ifs
      · exact le_rfl
      · positivity
    have hb_nn : ∀ i ∈ (univ : Finset (Fin d)), 0 ≤ b i := fun i _ ↦ by positivity
    have hsum_h : ∑ i : Fin d, |h i| ^ q = ∑ i : Fin d, a i * b i := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : h i = 0
      · simp [a, hi, Real.zero_rpow hq0.ne']
      · have hzi : 0 < |z i| := abs_pos.mpr (hcoord i hi)
        have hhi : 0 < |h i| := abs_pos.mpr hi
        simp only [a, b, hi, ↓reduceIte]
        rw [← sq_abs (h i), Real.mul_rpow (rpow_nonneg hzi.le _) (sq_nonneg _),
          ← Real.rpow_mul hzi.le, ← Real.rpow_two |h i|, ← Real.rpow_mul hhi.le,
          ← Real.rpow_mul hzi.le, mul_right_comm (|z i| ^ _) (|h i| ^ _),
          ← Real.rpow_add hzi]
        have hpow_z : (q - 2) * (q / 2) + q * ((2 - q) / 2) = 0 := by ring
        have hpow_h : (2 : ℝ) * (q / 2) = q := by ring
        rw [hpow_z, Real.rpow_zero, hpow_h, one_mul]
    have ha_pow : ∑ i : Fin d, a i ^ (2 / q) ≤ ∑ i : Fin d, |z i| ^ (q - 2) * h i ^ 2 := by
      refine sum_le_sum fun i _ ↦ ?_
      dsimp [a]; split_ifs with hi
      · rw [Real.zero_rpow (div_pos zero_lt_two hq0).ne']
        positivity
      · rw [← Real.rpow_mul (by positivity), show q / 2 * (2 / q) = 1 by field_simp [hq0.ne'],
          Real.rpow_one]
    have hb_pow : ∑ i : Fin d, b i ^ (2 / (2 - q)) = lpNorm (ENNReal.ofReal q) z ^ q := by
      rw [lpNorm_ofReal_rpow_eq_sum hq0]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [b]
      rw [← Real.rpow_mul (rpow_nonneg (abs_nonneg _) _),
        show (2 - q) / 2 * (2 / (2 - q)) = 1 by field_simp [h2q_pos.ne'], Real.rpow_one]
    have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg (univ : Finset (Fin d)) hpq ha_nn hb_nn
    rw [← hsum_h, hb_pow] at hhol
    have ha_bound : (∑ i : Fin d, a i ^ (2 / q)) ^ (1 / (2 / q)) ≤
        (∑ i : Fin d, |z i| ^ (q - 2) * h i ^ 2) ^ (q / 2) := by
      rw [one_div_div]
      exact Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (ha_nn _ (mem_univ _)) _)
        ha_pow (div_nonneg hq0.le zero_le_two)
    have hb_bound : (lpNorm (ENNReal.ofReal q) z ^ q) ^ (1 / (2 / (2 - q))) =
        lpNorm (ENNReal.ofReal q) z ^ (q * (2 - q) / 2) := by
      rw [one_div_div, ← Real.rpow_mul hN_pos.le, mul_div_assoc]
    rw [hb_bound] at hhol
    have hq_le : ∑ i : Fin d, |h i| ^ q ≤
        (∑ i : Fin d, |z i| ^ (q - 2) * h i ^ 2) ^ (q / 2) *
          lpNorm (ENNReal.ofReal q) z ^ (q * (2 - q) / 2) :=
      hhol.trans (mul_le_mul_of_nonneg_right ha_bound (rpow_nonneg hN_pos.le _))
    have hpow2 : lpNorm (ENNReal.ofReal q) h ^ 2 = (∑ i : Fin d, |h i| ^ q) ^ (2 / q) := by
      rw [lpNorm_ofReal_eq_sum hq0, ← Real.rpow_two,
        ← Real.rpow_mul (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _),
        show (1 / q) * 2 = 2 / q by ring]
    rw [hpow2]
    calc (∑ i : Fin d, |h i| ^ q) ^ (2 / q)
        ≤ ((∑ i : Fin d, |z i| ^ (q - 2) * h i ^ 2) ^ (q / 2) *
            lpNorm (ENNReal.ofReal q) z ^ (q * (2 - q) / 2)) ^ (2 / q) :=
          Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hq_le
            (div_nonneg zero_le_two hq0.le)
      _ = (∑ i : Fin d, |z i| ^ (q - 2) * h i ^ 2) * lpNorm (ENNReal.ofReal q) z ^ (2 - q) := by
          rw [Real.mul_rpow (rpow_nonneg (sum_nonneg fun _ _ ↦ by positivity) _)
              (rpow_nonneg hN_pos.le _),
            ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
            ← Real.rpow_mul hN_pos.le]
          have h1 : q / 2 * (2 / q) = 1 := by field_simp [hq0.ne']
          have h2 : q * (2 - q) / 2 * (2 / q) = 2 - q := by field_simp [hq0.ne']
          rw [h1, h2, Real.rpow_one]
      _ = lpNorm (ENNReal.ofReal q) z ^ (2 - q) * ∑ i : Fin d, |z i| ^ (q - 2) * h i ^ 2 :=
          mul_comm _ _

/-- **$(q - 1)$-strong convexity of $V_q(x) = \frac{1}{2}\|x - x_0\|_q^2$** with respect to
$\|\cdot\|_q$ for `1 < q ≤ 2` (Ball–Carlen–Lieb 1994; Ben-Tal–Margalit–Nemirovski 2001):
`((q - 1) / 2) * lpNorm (ENNReal.ofReal q) (y - x) ^ 2 ≤`
`lpSqPotential q x₀ y - lpSqPotential q x₀ x - ⟪lpSqGrad q x₀ x, y - x⟫_ℝ`. -/
theorem strongConvex_lpSqPotential {q : ℝ} (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    (x y x₀ : EuclideanSpace ℝ (Fin d)) :
    ((q - 1) / 2) * lpNorm (ENNReal.ofReal q) (y - x) ^ 2 ≤
      lpSqPotential q x₀ y - lpSqPotential q x₀ x - ⟪lpSqGrad q x₀ x, y - x⟫_ℝ := by
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  by_cases hyx : y = x
  · subst hyx
    simp
  · set h : EuclideanSpace ℝ (Fin d) := y - x
    set u : EuclideanSpace ℝ (Fin d) := x - x₀
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr hyx
    let f : ℝ → ℝ := fun t ↦ lpSqPotential q x₀ (x + t • h)
    let f' : ℝ → ℝ := fun t ↦ ⟪lpSqGrad q x₀ (x + t • h), h⟫_ℝ
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
        have hid : HasDerivAt (fun s : ℝ ↦ s • h) ((1 : ℝ) • h) t :=
          (hasDerivAt_id t).smul_const h
        simpa only [one_smul] using hid.const_add x
      have hgrad := (hasGradientAt_lpSqPotential hq₁ x₀ (x + t • h)).hasFDerivAt
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hgrad.comp_hasDerivAt t hline
    have hf'_cont : Continuous f' :=
      ((continuous_lpSqGrad hq₁ x₀).comp
        (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
    -- Finite exceptional set: where `u + t • h = 0` or `u i + t * h i = 0` for some `h i ≠ 0`.
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, h i₀ ≠ 0 := by
      by_contra h_all
      push Not at h_all
      exact hh_ne (PiLp.ext h_all)
    let B : Finset ℝ := (univ.filter fun i : Fin d ↦ h i ≠ 0).image fun i ↦ -u i / h i
    have hgood : ∀ t : ℝ, t ∉ B → (u + t • h ≠ 0 ∧ ∀ i : Fin d, h i ≠ 0 → (u + t • h) i ≠ 0) := by
      intro t htB
      have hcoord : ∀ i : Fin d, h i ≠ 0 → (u + t • h) i ≠ 0 := by
        intro i hi hzero
        apply htB
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hi⟩, ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hzero
        field_simp [hi]
        linarith
      refine ⟨fun hzero ↦ hcoord i₀ hi₀ (by simp [hzero]), hcoord⟩
    set c : ℝ := (q - 1) * lpNorm (ENNReal.ofReal q) h ^ 2
    have hmono_deriv : ∀ t : ℝ, t ∉ B →
        ∃ d2 : ℝ, HasDerivAt (fun s : ℝ ↦ f' s - c * s) d2 t ∧ 0 ≤ d2 := by
      intro t htB
      obtain ⟨hz_ne, hcoord⟩ := hgood t htB
      have hz_eq : ∀ s : ℝ, x + s • h - x₀ = u + s • h := fun s ↦ by
        simp only [u]; abel
      have hN_pos : 0 < lpNorm (ENNReal.ofReal q) (u + t • h) :=
        (lpNorm_pos_iff (ENNReal.ofReal q) (u + t • h)).mpr hz_ne
      let S : ℝ → ℝ := fun s ↦ ∑ i : Fin d, |u i + s * h i| ^ q
      have hS_pos : 0 < S t := by
        have hsum := lpNorm_ofReal_rpow_eq_sum hq0 (u + t • h)
        have hS_eq : S t = lpNorm (ENNReal.ofReal q) (u + t • h) ^ q := by
          simpa [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hsum.symm
        rw [hS_eq]
        exact rpow_pos_of_pos hN_pos q
      let A : ℝ := ∑ i : Fin d, |u i + t * h i| ^ (q - 2) * (u i + t * h i) * h i
      have hS_deriv : HasDerivAt S (q * A) t := by
        have hsum := HasDerivAt.fun_sum (u := univ) (fun i _ ↦ by
          have hline : HasDerivAt (fun s : ℝ ↦ u i + s * h i) (h i) t := by
            simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (u i)
          exact (hasDerivAt_abs_rpow hq₁ (u i + t * h i)).comp t hline)
        refine hsum.congr_deriv ?_
        simp only [A, Finset.mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        ring
      have hNpow_deriv : HasDerivAt (fun s : ℝ ↦ lpNorm (ENNReal.ofReal q) (u + s • h) ^ (2 - q))
          ((2 - q) * lpNorm (ENNReal.ofReal q) (u + t • h) ^ (2 - 2 * q) * A) t := by
        have heq : (fun s : ℝ ↦ lpNorm (ENNReal.ofReal q) (u + s • h) ^ (2 - q)) =
            fun s ↦ S s ^ ((2 - q) / q) := by
          ext s
          have hSs_nn : 0 ≤ S s := sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _
          dsimp only [S]
          rw [lpNorm_ofReal_eq_sum hq0,
            ← Real.rpow_mul (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [show (1 / q) * (2 - q) = (2 - q) / q by ring]
        rw [heq]
        have hd := hS_deriv.rpow_const (p := (2 - q) / q) (.inl hS_pos.ne')
        refine hd.congr_deriv ?_
        have hSt_eq : S t = lpNorm (ENNReal.ofReal q) (u + t • h) ^ q := by
          have h := lpNorm_ofReal_rpow_eq_sum hq0 (u + t • h)
          simpa [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h.symm
        rw [hSt_eq, ← Real.rpow_mul hN_pos.le]
        have hexp : q * ((2 - q) / q - 1) = 2 - 2 * q := by field_simp [hq0.ne']; ring
        rw [hexp]
        field_simp [hq0.ne']
      let Bsum : ℝ → ℝ := fun s ↦ ∑ i : Fin d, |u i + s * h i| ^ (q - 2) * (u i + s * h i) * h i
      let Cterm : ℝ := ∑ i : Fin d, |u i + t * h i| ^ (q - 2) * h i ^ 2
      have hB_deriv : HasDerivAt Bsum ((q - 1) * Cterm) t := by
        have hsum : HasDerivAt Bsum
            (∑ i : Fin d,
              (if h i = 0 then (0 : ℝ) else (q - 1) * |u i + t * h i| ^ (q - 2) * h i ^ 2)) t := by
          refine HasDerivAt.fun_sum fun i _ ↦ ?_
          by_cases hi : h i = 0
          · simp only [hi, mul_zero, ↓reduceIte]
            exact hasDerivAt_const t 0
          · simp only [hi, ↓reduceIte]
            have hti : u i + t * h i ≠ 0 := by
              simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hcoord i hi
            have hline : HasDerivAt (fun s : ℝ ↦ u i + s * h i) (h i) t := by
              simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (u i)
            have hd1 := (hasDerivAt_abs_rpow_sub_two_mul_self hq₁ hti).comp t hline
            exact (hd1.mul_const (h i)).congr_deriv (by ring)
        refine hsum.congr_deriv ?_
        simp only [Cterm, Finset.mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · simp [hi]
        · ring
      have hf'_eq : f' = fun s ↦ lpNorm (ENNReal.ofReal q) (u + s • h) ^ (2 - q) * Bsum s := by
        ext s
        simp only [f', PiLp.inner_apply, Real.inner_apply, lpSqGrad_apply, hz_eq s, Bsum,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        ring
      have hf'_deriv : HasDerivAt f'
          ((2 - q) * lpNorm (ENNReal.ofReal q) (u + t • h) ^ (2 - 2 * q) * A ^ 2 +
            (q - 1) * lpNorm (ENNReal.ofReal q) (u + t • h) ^ (2 - q) * Cterm) t := by
        rw [hf'_eq]
        exact (hNpow_deriv.mul hB_deriv).congr_deriv (by dsimp [A, Bsum]; ring)
      refine ⟨(2 - q) * lpNorm (ENNReal.ofReal q) (u + t • h) ^ (2 - 2 * q) * A ^ 2 +
          (q - 1) * lpNorm (ENNReal.ofReal q) (u + t • h) ^ (2 - q) * Cterm - c,
        hf'_deriv.sub (by simpa using (hasDerivAt_id t).const_mul c), ?_⟩
      have hterm1 : 0 ≤ (2 - q) * lpNorm (ENNReal.ofReal q) (u + t • h) ^ (2 - 2 * q) * A ^ 2 := by
        have h2q : 0 ≤ 2 - q := sub_nonneg.mpr hq₂
        positivity
      have hrev := reverse_holder_lpNorm_sq hq₁ hq₂ (z := u + t • h) (h := h) hz_ne hcoord
      have hC_eq : Cterm = ∑ i : Fin d, |(u + t • h) i| ^ (q - 2) * h i ^ 2 := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hterm2 : c ≤ (q - 1) * lpNorm (ENNReal.ofReal q) (u + t • h) ^ (2 - q) * Cterm := by
        rw [hC_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hrev (sub_pos.mpr hq₁).le
      linarith
    have hderiv_psi : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (htB : t ∉ B) →
        HasDerivAt (fun s : ℝ ↦ f' s - c * s)
          (Classical.choose (hmono_deriv t htB)) t ∧
          0 ≤ Classical.choose (hmono_deriv t htB) := by
      intro t _ htB
      exact Classical.choose_spec (hmono_deriv t htB)
    have hcont_psi : Continuous (fun s : ℝ ↦ f' s - c * s) :=
      hf'_cont.sub (continuous_const.mul continuous_id)
    have hf'_lower : ∀ t ∈ Set.Icc (0 : ℝ) 1, f' 0 + c * t ≤ f' t := by
      intro t ht
      have hle := le_of_continuousOn_of_hasDerivAt_nonneg_of_card_le B.card
        (f := fun s : ℝ ↦ f' s - c * s)
        (f' := fun s : ℝ ↦ if hs : s ∈ B then 0 else Classical.choose (hmono_deriv s hs))
        (a := 0) (b := t) ht.1 (Finset.card_le_card (Finset.filter_subset _ _))
        hcont_psi.continuousOn fun s hs hsB ↦ by
          simpa [hsB] using hderiv_psi s ⟨hs.1, hs.2.trans_le ht.2⟩ hsB
      simp only [mul_zero, sub_zero] at hle
      linarith
    let g : ℝ → ℝ := fun t ↦ f t - f 0 - f' 0 * t - (c / 2) * t ^ 2
    have hg_cont : Continuous g := by
      have hf_cont : Continuous f :=
        continuous_iff_continuousAt.mpr fun s ↦ (hf_deriv s).continuousAt
      exact ((hf_cont.sub continuous_const).sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_pow 2))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (f' t - f' 0 - c * t) t := fun t ↦ by
      have h1 := ((hf_deriv t).sub_const (f 0)).sub
        (by simpa using (hasDerivAt_id t).const_mul (f' 0))
      have h2 : HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2) (c * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (c / 2) using 1
        ring
      exact h1.sub h2
    have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont.continuousOn
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hg_deriv t).deriv]
      linarith [hf'_lower t (Set.Ioo_subset_Icc_self ht)]
    have h01 := hg_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    have hf1 : f 1 = lpSqPotential q x₀ y := by
      simp [f, h]
    have hf0 : f 0 = lpSqPotential q x₀ x := by
      simp [f]
    have hf'0 : f' 0 = ⟪lpSqGrad q x₀ x, y - x⟫_ℝ := by
      simp [f', h]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at h01
    simp only [g, hf1, hf0, hf'0, mul_one, one_pow] at h01
    have hdiv : ((q - 1) / 2) * lpNorm (ENNReal.ofReal q) (y - x) ^ 2 = c / 2 := by
      simp only [c, h]
      ring
    linarith

/-- Convex-combination $(q - 1)$-strong convexity of `Convex.lpSqPotential` with respect to
`lpNorm (ENNReal.ofReal q)` for `1 < q ≤ 2`. -/
theorem lpSqPotential_convex_comb_le {q : ℝ} (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    (x₀ x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lpSqPotential q x₀ (a • x + b • y) ≤
      a * lpSqPotential q x₀ x + b * lpSqPotential q x₀ y -
        a * b * (((q - 1) / 2) * lpNorm (ENNReal.ofReal q) (x - y) ^ 2) := by
  set z : EuclideanSpace ℝ (Fin d) := a • x + b • y
  have h1 := strongConvex_lpSqPotential hq₁ hq₂ z x x₀
  have h2 := strongConvex_lpSqPotential hq₁ hq₂ z y x₀
  have hxz : x - z = b • (x - y) := by
    calc x - z = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  have hyz : y - z = (-a) • (x - y) := by
    calc y - z = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = (-a) • (x - y) := by module
  have hq_enn : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq₁.le
  rw [hxz, lpNorm_smul hq_enn b (x - y), abs_of_nonneg hb, inner_smul_right] at h1
  rw [hyz, lpNorm_smul hq_enn (-a) (x - y), abs_neg, abs_of_nonneg ha, inner_smul_right] at h2
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlin : a * (lpSqPotential q x₀ x - lpSqPotential q x₀ z -
        b * ⟪lpSqGrad q x₀ z, x - y⟫_ℝ) +
      b * (lpSqPotential q x₀ y - lpSqPotential q x₀ z -
        (-a) * ⟪lpSqGrad q x₀ z, x - y⟫_ℝ) =
      a * lpSqPotential q x₀ x + b * lpSqPotential q x₀ y -
        (a + b) * lpSqPotential q x₀ z := by ring
  have hrhs : a * (((q - 1) / 2) * (b * lpNorm (ENNReal.ofReal q) (x - y)) ^ 2) +
      b * (((q - 1) / 2) * (a * lpNorm (ENNReal.ofReal q) (x - y)) ^ 2) =
      a * b * (a + b) * (((q - 1) / 2) * lpNorm (ENNReal.ofReal q) (x - y) ^ 2) := by ring
  rw [hlin, hrhs, hab, one_mul, mul_one] at hcomb
  linarith

/-- **Strong convexity of $v \mapsto \|v\|_r^2 / 2$ on `PiLp (ENNReal.ofReal r)`**
for `1 < r ≤ 2` (Ball–Carlen–Lieb 1994). -/
theorem strongConvexOn_piLp_half_norm_sq {ι : Type*} [Fintype ι] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 < r) (hr2 : r ≤ 2) :
    StrongConvexOn Set.univ (r - 1)
      (fun v : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ) ↦ ‖v‖ ^ 2 / 2) := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let toEuclid :
      PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ) → EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    fun v ↦ WithLp.toLp 2 (v.ofLp ∘ e.symm)
  have hnorm : ∀ v : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ),
      lpNorm (ENNReal.ofReal r) (toEuclid v) = ‖v‖ := fun v ↦ by
    have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hrpos.le
    rw [lpNorm_ofReal_eq_sum hrpos, PiLp.norm_eq_sum (by rw [htoReal]; exact hrpos)]
    simp only [toEuclid, Function.comp_apply, htoReal, Real.norm_eq_abs]
    rw [e.symm.sum_comp fun i ↦ |v i| ^ r]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hineq := lpSqPotential_convex_comb_le hr1 hr2
    (0 : EuclideanSpace ℝ (Fin (Fintype.card ι))) (toEuclid u) (toEuclid v) ha hb hab
  have hcomb : toEuclid (a • u + b • v) = a • toEuclid u + b • toEuclid v := by
    ext j; simp [toEuclid]
  have hsub : toEuclid (u - v) = toEuclid u - toEuclid v := by ext j; simp [toEuclid]
  simp only [lpSqPotential_def, sub_zero] at hineq
  rw [← hcomb, ← hsub, hnorm, hnorm, hnorm, hnorm] at hineq
  simp only [smul_eq_mul]; linarith

/-- `ENNReal`-indexed version of `Convex.strongConvexOn_piLp_half_norm_sq` for `1 < p ≤ 2`. -/
theorem strongConvexOn_piLp_half_norm_sq_of_ennreal {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) :
    StrongConvexOn Set.univ (p.toReal - 1)
      (fun v : PiLp p (fun _ : ι ↦ ℝ) ↦ ‖v‖ ^ 2 / 2) := by
  have hp_top : p ≠ ∞ := (lt_of_le_of_lt hp2 (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hr2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  have haux : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q = ENNReal.ofReal p.toReal →
      StrongConvexOn Set.univ (p.toReal - 1)
        (fun v : PiLp q (fun _ : ι ↦ ℝ) ↦ ‖v‖ ^ 2 / 2) := by
    rintro q hq rfl; exact strongConvexOn_piLp_half_norm_sq hr1 hr2
  exact haux p hp_ofReal.symm

/-- **Scalar Ball–Carlen–Lieb 2-point inequality** (1994): for `1 < r ≤ 2` and `a, b : ℝ`,
`(((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ^ (r / 2) ≤ (|a| ^ r + |b| ^ r) / 2`. -/
theorem ballCarlenLieb_real {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a b : ℝ) :
    (((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ^ (r / 2) ≤
      (|a| ^ r + |b| ^ r) / 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  let u : EuclideanSpace ℝ (Fin 2) := !₂[a, b]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[b, a]
  have hineq := lpSqPotential_convex_comb_le hr1 hr2 (0 : EuclideanSpace ℝ (Fin 2)) u v
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpair : ∀ x y : ℝ,
      lpNorm (ENNReal.ofReal r) (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ^ 2 =
        (|x| ^ r + |y| ^ r) ^ (2 / r) := fun x y ↦ by
    rw [lpNorm_ofReal_eq_sum hrpos, Fin.sum_univ_two, ← Real.rpow_two,
      ← Real.rpow_mul (by positivity), show (1 / r) * (2 : ℝ) = 2 / r by ring]; simp
  have hsame : ∀ x : ℝ,
      lpNorm (ENNReal.ofReal r) (!₂[x, x] : EuclideanSpace ℝ (Fin 2)) ^ 2 =
        (2 : ℝ) ^ (2 / r) * x ^ 2 := fun x ↦ by
    rw [hpair, show |x| ^ r + |x| ^ r = 2 * |x| ^ r by ring,
      Real.mul_rpow zero_le_two (Real.rpow_nonneg (abs_nonneg _) r),
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hrpos.ne', Real.rpow_two, sq_abs]
  have hw : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = !₂[(a + b) / 2, (a + b) / 2] := by
    ext i; fin_cases i <;> simp [u, v] <;> ring
  have hsub : u - v = !₂[a - b, -(a - b)] := by ext i; fin_cases i <;> simp [u, v]
  simp only [lpSqPotential_def, sub_zero] at hineq
  rw [hw, hsame, show u = !₂[a, b] from rfl, hpair, show v = !₂[b, a] from rfl, hpair,
    add_comm (|b| ^ r), hsub, hpair, abs_neg,
    show |a - b| ^ r + |a - b| ^ r = 2 * |a - b| ^ r by ring,
    Real.mul_rpow zero_le_two (Real.rpow_nonneg (abs_nonneg _) r),
    ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hrpos.ne', Real.rpow_two, sq_abs] at hineq
  have hquad : (2 : ℝ) ^ (2 / r) * (((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ≤
      (|a| ^ r + |b| ^ r) ^ (2 / r) := by linarith
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (by positivity)) hquad
    (div_nonneg hrpos.le zero_le_two)
  rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (by positivity),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity),
    show (2 / r) * (r / 2) = 1 by field_simp [hrpos.ne'], Real.rpow_one, Real.rpow_one] at hpow
  linarith

/-- **`PiLp` Ball–Carlen–Lieb 2-point inequality** (1994; `1 < r ≤ 2`). -/
theorem ballCarlenLieb_piLp {ι : Type*} [Fintype ι] {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (u v : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ)) :
    (‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 + (r - 1) * ‖(1 / 2 : ℝ) • (u - v)‖ ^ 2) ^ (r / 2) ≤
      (‖u‖ ^ r + ‖v‖ ^ r) / 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr1.le⟩
  have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hrpos.le
  have hnorm_rpow : ∀ w : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ),
      ‖w‖ ^ r = ∑ i : ι, |w i| ^ r := fun w ↦ by
    rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hrpos), htoReal, one_div,
      Real.rpow_inv_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hrpos.ne']
    simp [Real.norm_eq_abs]
  set q : ℝ := r / 2
  have hq0 : 0 < q := div_pos hrpos zero_lt_two
  have hq1 : q ≤ 1 := div_le_one_of_le₀ hr2 zero_le_two
  set x : ι → ℝ := fun i ↦ ((u i + v i) / 2) ^ 2
  set y : ι → ℝ := fun i ↦ (r - 1) * ((u i - v i) / 2) ^ 2
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ sq_nonneg _
  have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ mul_nonneg (sub_pos.mpr hr1).le (sq_nonneg _)
  set X : ℝ := ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2
  set Y : ℝ := (r - 1) * ‖(1 / 2 : ℝ) • (u - v)‖ ^ 2
  have hXq : X ^ q = ∑ i : ι, x i ^ q := by
    dsimp [X, q]
    rw [← Real.rpow_natCast ‖(1 / 2 : ℝ) • (u + v)‖ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (norm_nonneg ((1 / 2 : ℝ) • (u + v))),
      show (2 : ℝ) * (r / 2) = r by ring, hnorm_rpow]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [x]
    rw [← sq_abs, ← Real.rpow_natCast |((u i + v i) / 2)| 2, Nat.cast_ofNat,
      ← Real.rpow_mul (abs_nonneg ((u i + v i) / 2)), show (2 : ℝ) * q = r by dsimp [q]; ring]
    simp [div_eq_inv_mul]
  have hYq : Y ^ q = ∑ i : ι, y i ^ q := by
    dsimp [Y, q]
    rw [Real.mul_rpow (sub_pos.mpr hr1).le (sq_nonneg _),
      ← Real.rpow_natCast ‖(1 / 2 : ℝ) • (u - v)‖ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (norm_nonneg ((1 / 2 : ℝ) • (u - v))),
      show (2 : ℝ) * (r / 2) = r by ring, hnorm_rpow, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [y]
    rw [Real.mul_rpow (sub_pos.mpr hr1).le (sq_nonneg _), ← sq_abs,
      ← Real.rpow_natCast |((u i - v i) / 2)| 2, Nat.cast_ofNat,
      ← Real.rpow_mul (abs_nonneg ((u i - v i) / 2)), show (2 : ℝ) * q = r by dsimp [q]; ring]
    simp [div_eq_inv_mul]
  have hrev : (X + Y) ^ q ≤ ∑ i : ι, (x i + y i) ^ q := by
    by_cases hX : X = 0
    · rw [hX, zero_add, hYq]
      exact sum_le_sum fun i _ ↦
        Real.rpow_le_rpow (hy_nn i) (le_add_of_nonneg_left (hx_nn i)) hq0.le
    by_cases hY : Y = 0
    · rw [hY, add_zero, hXq]
      exact sum_le_sum fun i _ ↦
        Real.rpow_le_rpow (hx_nn i) (le_add_of_nonneg_right (hy_nn i)) hq0.le
    have hXpos : 0 < X := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hX)
    have hYpos : 0 < Y :=
      lt_of_le_of_ne (mul_nonneg (sub_pos.mpr hr1).le (sq_nonneg _)) (Ne.symm hY)
    have hXYpos : 0 < X + Y := add_pos hXpos hYpos
    have hconc := Real.concaveOn_rpow hq0.le hq1
    have hsum_le : ∀ i : ι, X / (X + Y) * (x i / X) ^ q + Y / (X + Y) * (y i / Y) ^ q ≤
        ((x i + y i) / (X + Y)) ^ q := fun i ↦ by
      have hcomb := hconc.2 (mem_Ici.mpr (div_nonneg (hx_nn i) hXpos.le))
        (mem_Ici.mpr (div_nonneg (hy_nn i) hYpos.le))
        (div_nonneg hXpos.le hXYpos.le) (div_nonneg hYpos.le hXYpos.le)
        (by field_simp [hXYpos.ne'])
      have hid : X / (X + Y) * (x i / X) + Y / (X + Y) * (y i / Y) =
          (x i + y i) / (X + Y) := by field_simp [hXpos.ne', hYpos.ne', hXYpos.ne']
      simpa only [smul_eq_mul, hid] using hcomb
    have hsum_all := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) ↦ hsum_le i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum,
      show (∑ i : ι, (x i / X) ^ q) = 1 by
        simp_rw [Real.div_rpow (hx_nn _) hXpos.le, ← sum_div, ← hXq,
          div_self (Real.rpow_pos_of_pos hXpos q).ne'],
      show (∑ i : ι, (y i / Y) ^ q) = 1 by
        simp_rw [Real.div_rpow (hy_nn _) hYpos.le, ← sum_div, ← hYq,
          div_self (Real.rpow_pos_of_pos hYpos q).ne'],
      mul_one, mul_one, ← add_div, div_self hXYpos.ne'] at hsum_all
    simp_rw [Real.div_rpow (add_nonneg (hx_nn _) (hy_nn _)) hXYpos.le, ← sum_div] at hsum_all
    rwa [one_le_div (Real.rpow_pos_of_pos hXYpos q)] at hsum_all
  have hpoint : ∑ i : ι, (x i + y i) ^ q ≤ (‖u‖ ^ r + ‖v‖ ^ r) / 2 := by
    rw [hnorm_rpow u, hnorm_rpow v, ← sum_add_distrib, sum_div]
    exact sum_le_sum fun i _ ↦ ballCarlenLieb_real hr1 hr2 (u i) (v i)
  exact hrev.trans hpoint

end StrongConvexity

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` at `q = 3 / 2`:
evaluates `lpNorm`, `HasGradientAt`, the logarithmic $\ell_1$-to-$\ell_{1 + 1 / \log 2}$ comparison,
Hölder's inequality, and strict $(q - 1)$-strong convexity at `x = !₂[1, 0]` and `y = !₂[1, 1]`. -/
private theorem strongConvex_lpSqPotential_three_halves_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    HasGradientAt (lpSqPotential (3 / 2) x₀) !₂[1, 0] x ∧
      lpNorm (ENNReal.ofReal (3 / 2)) y = (2 : ℝ) ^ (2 / 3 : ℝ) ∧
      lpNorm (ENNReal.ofReal (1 + 1 / Real.log 2)) y ≤ lpNorm 1 y ∧
      lpNorm 1 y ≤ Real.exp 1 * lpNorm (ENNReal.ofReal (1 + 1 / Real.log 2)) y ∧
      ((3 / 2 - 1) / 2) * lpNorm (ENNReal.ofReal (3 / 2)) (y - x) ^ 2 <
        lpSqPotential (3 / 2) x₀ y - lpSqPotential (3 / 2) x₀ x -
          ⟪lpSqGrad (3 / 2) x₀ x, y - x⟫_ℝ := by
  intro x₀ x y
  have hNx : lpNorm (ENNReal.ofReal (3 / 2)) (x - x₀) = 1 := by
    rw [lpNorm_ofReal_eq_sum (by norm_num)]
    simp [x, x₀, Fin.sum_univ_two, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hgrad : lpSqGrad (3 / 2) x₀ x = !₂[1, 0] := by
    ext i; fin_cases i
    · simp only [lpSqGrad_apply, x, x₀, sub_zero]
      rw [sub_zero] at hNx; rw [hNx, Real.one_rpow, one_mul]; simp [Real.one_rpow]
    · simp [lpSqGrad_apply, x, x₀]
  have hNy : lpNorm (ENNReal.ofReal (3 / 2)) y = (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [lpNorm_ofReal_eq_sum (by norm_num)]
    simp only [y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_one, Real.one_rpow]
    norm_num
  have hdiff : lpNorm (ENNReal.ofReal (3 / 2)) (y - x) = 1 := by
    rw [lpNorm_ofReal_eq_sum (by norm_num)]
    simp [x, y, Fin.sum_univ_two, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hpot_x : lpSqPotential (3 / 2) x₀ x = 1 / 2 := by rw [lpSqPotential_def, hNx]; norm_num
  have hpot_y : lpSqPotential (3 / 2) x₀ y = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [lpSqPotential_def, sub_zero, hNy, ← Real.rpow_two, ← Real.rpow_mul zero_le_two,
      show (1 / 2 : ℝ) * (2 : ℝ) ^ (2 / 3 * 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ)
        by norm_num, ← Real.rpow_add zero_lt_two]
    norm_num
  have hinner : ⟪lpSqGrad (3 / 2) x₀ x, y - x⟫_ℝ = 0 := by
    rw [hgrad]; simp [x, y, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨hgrad ▸ hasGradientAt_lpSqPotential (by norm_num) x₀ x, hNy,
    lpNorm_one_add_inv_log_le (by norm_num) y,
    lpNorm_one_le_exp_mul_one_add_inv_log (by norm_num) y, ?_⟩
  rw [hdiff, hpot_y, hpot_x, hinner]
  have hpow3 : (3 / 4 : ℝ) ^ 3 < ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul zero_le_two]; norm_num
  by_contra hle; push Not at hle
  have h23 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 / 4 := by linarith
  have := pow_le_pow_left₀ (by positivity) h23 3; linarith

/-- Concrete sharpness witness at `q = 4` on `EuclideanSpace ℝ (Fin 2)`: near `(1, 0)` in the
direction `(0, 1)`, the $(q - 1)$-strong convexity lower bound fails strictly. -/
private theorem not_strongConvex_lpSqPotential_four_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    lpSqPotential 4 x₀ y - lpSqPotential 4 x₀ x - ⟪lpSqGrad 4 x₀ x, y - x⟫_ℝ <
      ((4 - 1) / 2 : ℝ) * lpNorm (ENNReal.ofReal 4) (y - x) ^ 2 := by
  intro x₀ x y
  have hpot_x : lpSqPotential 4 x₀ x = 1 / 2 := by
    rw [lpSqPotential_def, lpNorm_ofReal_eq_sum (by norm_num)]; simp [x, x₀, Fin.sum_univ_two]
  have hpot_y : lpSqPotential 4 x₀ y = √2 / 2 := by
    rw [lpSqPotential_def, lpNorm_ofReal_eq_sum (by norm_num)]
    simp only [y, x₀, sub_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_one, Real.one_rpow]
    rw [show (1 + 1 : ℝ) = 2 by ring, ← Real.rpow_two, ← Real.rpow_mul zero_le_two,
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hgrad : lpSqGrad 4 x₀ x = !₂[1, 0] := by
    have hNx : lpNorm (ENNReal.ofReal 4) (x - x₀) = 1 := by
      rw [lpNorm_ofReal_eq_sum (by norm_num)]; simp [x, x₀, Fin.sum_univ_two]
    ext i; fin_cases i
    · simp only [lpSqGrad_apply, x, x₀, sub_zero]
      rw [sub_zero] at hNx; rw [hNx, Real.one_rpow, one_mul]; simp [Real.one_rpow]
    · simp [lpSqGrad_apply, x, x₀]
  have hinner : ⟪lpSqGrad 4 x₀ x, y - x⟫_ℝ = 0 := by
    rw [hgrad]; simp [x, y, PiLp.inner_apply, Fin.sum_univ_two]
  have hdiff : lpNorm (ENNReal.ofReal 4) (y - x) = 1 := by
    rw [lpNorm_ofReal_eq_sum (by norm_num)]; simp [x, y, Fin.sum_univ_two]
  rw [hpot_y, hpot_x, hinner, hdiff]
  have hsqrt2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Sharpness of `q ≤ 2`: for every `q > 2` and every modulus `μ > 0`, `lpSqPotential q 0` on
`EuclideanSpace ℝ (Fin 2)` fails to be `μ`-strongly convex with respect to
`lpNorm (ENNReal.ofReal q)` near `!₂[1, 0]` in direction `!₂[0, 1]`. -/
theorem not_strongConvex_lpSqPotential_of_two_lt {q μ : ℝ} (hq : 2 < q) (hμ : 0 < μ) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      lpSqPotential q 0 y - lpSqPotential q 0 x - ⟪lpSqGrad q 0 x, y - x⟫_ℝ <
        (μ / 2) * lpNorm (ENNReal.ofReal q) (y - x) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := sub_pos.mpr hq
  -- Choose `ε ∈ (0, 1)` small enough that `ε ^ (q - 2) < μ / 2`.
  have htend : Tendsto (fun t : ℝ ↦ t ^ (q - 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ t ^ (q - 2) :=
      continuous_id.rpow_const fun _ ↦ .inr hq2.le
    simpa [Real.zero_rpow hq2.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε_pow, hε_mem⟩ :=
    ((htend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < μ / 2))).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hε0 : 0 < ε := hε_mem.1
  have hε_lt : ε ^ (q - 2) < μ / 2 := hε_pow
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[1, ε]
  refine ⟨x, y, ?_⟩
  have hNx : lpNorm (ENNReal.ofReal q) (x - 0) = 1 := by
    rw [sub_zero, lpNorm_ofReal_eq_sum hq0]
    simp [x, Fin.sum_univ_two, Real.zero_rpow hq0.ne']
  have hpot_x : lpSqPotential q 0 x = 1 / 2 := by
    rw [lpSqPotential_def, hNx]
    norm_num
  have hgrad : lpSqGrad q 0 x = !₂[1, 0] := by
    ext i
    fin_cases i
    · simp only [lpSqGrad_apply, x, sub_zero]
      rw [sub_zero] at hNx
      rw [hNx, Real.one_rpow, one_mul]
      simp [Real.one_rpow]
    · simp [lpSqGrad_apply, x]
  have hinner : ⟪lpSqGrad q 0 x, y - x⟫_ℝ = 0 := by
    rw [hgrad]
    simp [x, y, PiLp.inner_apply, Fin.sum_univ_two]
  have hdiff : lpNorm (ENNReal.ofReal q) (y - x) = ε := by
    rw [lpNorm_ofReal_eq_sum hq0]
    simp only [y, x, PiLp.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero,
      Real.zero_rpow hq0.ne', sub_zero, zero_add, abs_of_pos hε0]
    rw [← Real.rpow_mul hε0.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hpot_y : lpSqPotential q 0 y = (1 / 2 : ℝ) * (1 + ε ^ q) ^ (2 / q) := by
    rw [lpSqPotential_eq_sum_rpow hq0 0 y]
    simp [y, Fin.sum_univ_two, abs_of_pos hε0]
  -- Concavity of `t ↦ t ^ (2 / q)` on `[0, ∞)` gives `(1 + ε^q)^(2/q) ≤ 1 + (2/q) * ε^q`.
  have h2q : 0 < 2 / q := div_pos zero_lt_two hq0
  have h2q_le : 2 / q ≤ 1 := (div_le_one hq0).mpr hq.le
  have hconc : (1 + ε ^ q) ^ (2 / q) ≤ 1 + (2 / q) * ε ^ q := by
    have hconc_rpow := Real.concaveOn_rpow h2q.le h2q_le
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ (2 / q)) (2 / q) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (p := 2 / q) (.inl one_ne_zero)
    have hεq_pos : 0 < ε ^ q := rpow_pos_of_pos hε0 q
    have hslope := hconc_rpow.slope_le_of_hasDerivAt (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (Set.mem_Ici.mpr (by positivity)) (lt_add_of_pos_right 1 hεq_pos) hderiv
    rw [slope_def_field, Real.one_rpow, add_sub_cancel_left, div_le_iff₀ hεq_pos] at hslope
    linarith
  have hLHS : lpSqPotential q 0 y - lpSqPotential q 0 x - ⟪lpSqGrad q 0 x, y - x⟫_ℝ ≤
      (1 / q) * ε ^ q := by
    rw [hpot_y, hpot_x, hinner]
    have halg : (1 / 2 : ℝ) * (1 + (2 / q) * ε ^ q) - 1 / 2 - 0 = (1 / q) * ε ^ q := by
      field_simp [hq0.ne']; ring
    linarith [hconc]
  have hRHS : (1 / q) * ε ^ q < (μ / 2) * lpNorm (ENNReal.ofReal q) (y - x) ^ 2 := by
    rw [hdiff]
    have hq_pow : ε ^ q = ε ^ (q - 2) * ε ^ 2 := by
      rw [← Real.rpow_two ε, ← Real.rpow_add hε0, show (q - 2) + 2 = q by ring]
    rw [hq_pow]
    have h1q : 1 / q < 1 := (div_lt_one hq0).mpr (by linarith)
    calc (1 / q) * (ε ^ (q - 2) * ε ^ 2)
        ≤ 1 * (ε ^ (q - 2) * ε ^ 2) :=
          mul_le_mul_of_nonneg_right h1q.le (mul_nonneg (rpow_nonneg hε0.le _) (sq_nonneg _))
      _ = ε ^ (q - 2) * ε ^ 2 := one_mul _
      _ < (μ / 2) * ε ^ 2 := mul_lt_mul_of_pos_right hε_lt (sq_pos_of_pos hε0)
  exact hLHS.trans_lt hRHS

end Witnesses

end Convex
