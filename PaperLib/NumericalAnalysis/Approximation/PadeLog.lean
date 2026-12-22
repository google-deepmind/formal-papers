module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Ring.Units

/-!
# The $[2/2]$ Padé Approximant to the Logarithm and the Kenney–Laub Error Bound

Scalar and Banach-algebra theory of the $[2/2]$ diagonal Padé approximant to the logarithm,
covering both $\log(1 - Y)$ around $Y = 0$, $\log(X)$ around $X = 1$, and the Hencky strain
parametrization $\frac{1}{2}\log(1 + 2E)$, together with the sharp Kenney–Laub (1989)
norm error bound and the Fréchet derivative of the Banach-algebra Hencky approximant.

## Main declarations

* `Real.padeLog22`, `Real.padeLog22AtOne`, `Real.henckyPade22`: scalar $[2/2]$ Padé approximants
  to $\log(1 - y)$, $\log(x)$, and $\frac{1}{2}\log(2e + 1)$, with algebraic equivalences
  `Real.padeLog22_one_sub`, `Real.half_mul_padeLog22_neg_two_mul`, and
  `Real.henckyPade22_eq_half_padeLog22AtOne`.
* `Real.padeLog22Denom_eq_mul`, `Real.padeLog22Denom_pos`, `Real.padeLog22AtOneDenom_pos`,
  `Real.henckyPade22Denom_pos`, `Real.padeLog22AtOne_inv`: denominator factorization, positivity
  domains, and inversion antisymmetry.
* `Real.hasDerivAt_log_sub_padeLog22AtOne`, `Real.iteratedDeriv_log_sub_padeLog22AtOne_one`,
  `Real.strictMonoOn_log_sub_padeLog22AtOne`, `Real.padeLog22AtOne_lt_log`,
  `Real.log_lt_padeLog22AtOne`, `Real.sub_log_one_sub_nonneg`: exact error derivative, fourth-order
  contact at $x = 1$, strict monotonicity, and exact sign of the scalar error.
* `NormedRing.logOneSub`, `NormedRing.logOneSub_real`, `NormedRing.logOneSub_eq_neg_mul_integral`:
  Banach-algebra logarithm series for $\|Y\| < 1$, coincidence with `Real.log (1 - y)` on
  $\mathbb{R}$, and its exact interval-integral representation.
* `NormedRing.padeLog22Alg`, `NormedRing.padeLog22AtOneAlg`, `NormedRing.henckyPade22Alg`:
  Banach-algebra $[2/2]$ Padé approximants, with algebraic bridges, scalar specializations,
  invertibility `NormedRing.isUnit_padeLog22Denom`, and Neumann inverse bound
  `NormedRing.norm_inverse_padeLog22Denom_le`.
* `NormedRing.padeLog22Alg_sub_logOneSub_eq_integral`,
  `NormedRing.norm_padeLog22Alg_sub_logOneSub_le`,
  `NormedRing.norm_padeLog22Alg_neg_two_smul_sub_logOneSub_le`,
  `NormedRing.norm_henckyPade22Alg_sub_half_logOneSub_le`: exact integral remainder identity and the
  Kenney–Laub (1989) $[2/2]$ Padé error bound in any complete real normed algebra with $\|1\| = 1$.
* `NormedRing.henckyPade22FDeriv`, `NormedRing.hasFDerivAt_henckyPade22Alg`,
  `NormedRing.hasFDerivAt_henckyPade22Alg_of_norm_lt`: explicit Fréchet derivative of
  `NormedRing.henckyPade22Alg`.
* `NormedRing.norm_padeLog22Alg_sub_logOneSub_real_eq`,
  `NormedRing.euclideanFinThree_henckyPade22_error_le`,
  `NormedRing.euclideanFinThree_hasFDerivAt_henckyPade22Alg`: scalar sharpness equality witness and
  non-commutative $3 \times 3$ operator-algebra instantiations.

## References

* Pedro Areias, Charles dos Santos, Rui Melicio, Nuno Silvestre, *An implicit staggered
  algorithm for CPFEM-based analysis of aluminum*, arXiv:2401.15962 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology

/-! ### 1. Scalar $[2/2]$ Padé approximants to the logarithm -/

namespace Real

/-- The scalar $[2/2]$ Padé approximant $-3y(2 - y) / (6 - 6y + y^2)$ to $\log(1 - y)$
centered at $y = 0$. -/
noncomputable def padeLog22 (y : ℝ) : ℝ :=
  -3 * y * (2 - y) / (6 - 6 * y + y ^ 2)

/-- Definitional unfolding of `Real.padeLog22`. -/
theorem padeLog22_def (y : ℝ) :
    padeLog22 y = -3 * y * (2 - y) / (6 - 6 * y + y ^ 2) := by rfl

@[simp, grind =]
theorem padeLog22_zero : padeLog22 0 = 0 := by
  simp [padeLog22]

/-- The scalar $[2/2]$ Padé approximant $3(x^2 - 1) / (x^2 + 4x + 1)$ to $\log(x)$
centered at $x = 1$. -/
noncomputable def padeLog22AtOne (x : ℝ) : ℝ :=
  3 * (x ^ 2 - 1) / (x ^ 2 + 4 * x + 1)

/-- Definitional unfolding of `Real.padeLog22AtOne`. -/
theorem padeLog22AtOne_def (x : ℝ) :
    padeLog22AtOne x = 3 * (x ^ 2 - 1) / (x ^ 2 + 4 * x + 1) := by rfl

@[simp, grind =]
theorem padeLog22AtOne_one : padeLog22AtOne 1 = 0 := by
  simp [padeLog22AtOne]

/-- The scalar $[2/2]$ Padé approximant $3(e^2 + e) / (2e^2 + 6e + 3)$ to the Hencky strain
function $\frac{1}{2}\log(2e + 1)$ centered at $e = 0$. -/
noncomputable def henckyPade22 (e : ℝ) : ℝ :=
  3 * (e ^ 2 + e) / (2 * e ^ 2 + 6 * e + 3)

/-- Definitional unfolding of `Real.henckyPade22`. -/
theorem henckyPade22_def (e : ℝ) :
    henckyPade22 e = 3 * (e ^ 2 + e) / (2 * e ^ 2 + 6 * e + 3) := by rfl

@[simp, grind =]
theorem henckyPade22_zero : henckyPade22 0 = 0 := by
  simp [henckyPade22]

/-- Exact change of variables $y = 1 - x$ identifying `padeLog22 (1 - x)` with
`padeLog22AtOne x`. -/
@[simp, grind =]
theorem padeLog22_one_sub (x : ℝ) : padeLog22 (1 - x) = padeLog22AtOne x := by
  simp only [padeLog22, padeLog22AtOne]
  congr 1 <;> ring

/-- Exact change of variables $y = -2e$ identifying $\frac{1}{2}\,[2/2]_{\log}(-2e)$ with
`henckyPade22 e`. -/
@[grind =]
theorem half_mul_padeLog22_neg_two_mul (e : ℝ) :
    (1 / 2 : ℝ) * padeLog22 (-2 * e) = henckyPade22 e := by
  simp only [padeLog22, henckyPade22]
  have h1 : 6 - 6 * (-2 * e) + (-2 * e) ^ 2 = 2 * (2 * e ^ 2 + 6 * e + 3) := by ring
  have h2 : -3 * (-2 * e) * (2 - -2 * e) = 4 * (3 * (e ^ 2 + e)) := by ring
  rw [h1, h2]
  by_cases hd : 2 * e ^ 2 + 6 * e + 3 = 0
  · simp [hd]
  · field_simp [hd]
    ring

/-- Exact change of variables $x = 2e + 1$ identifying `henckyPade22 e` with
$\frac{1}{2}\,\mathrm{padeLog22AtOne}(2e + 1)$. -/
theorem henckyPade22_eq_half_padeLog22AtOne (e : ℝ) :
    henckyPade22 e = (1 / 2 : ℝ) * padeLog22AtOne (2 * e + 1) := by
  rw [← padeLog22_one_sub, show 1 - (2 * e + 1) = -2 * e by ring,
    half_mul_padeLog22_neg_two_mul]

/-- Exact factorization of the $[2/2]$ Padé denominator $6 - 6y + y^2$ over $\mathbb{R}$ into
linear factors with roots $3 \mp \sqrt{3}$. -/
theorem padeLog22Denom_eq_mul (y : ℝ) :
    6 - 6 * y + y ^ 2 = ((3 - Real.sqrt 3) - y) * ((3 + Real.sqrt 3) - y) := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination hsq

/-- Positivity of $6 - 6y + y^2$ for all $y < 3 - \sqrt{3}$. -/
theorem padeLog22Denom_pos {y : ℝ} (hy : y < 3 - Real.sqrt 3) :
    0 < 6 - 6 * y + y ^ 2 := by
  rw [padeLog22Denom_eq_mul]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 0 < (3 - Real.sqrt 3) - y := by linarith
  have h2 : 0 < (3 + Real.sqrt 3) - y := by linarith
  exact mul_pos h1 h2

/-- Positivity of $6 - 6y + y^2$ for all $y \le 1$. -/
theorem padeLog22Denom_pos_of_le_one {y : ℝ} (hy : y ≤ 1) :
    0 < 6 - 6 * y + y ^ 2 := by
  refine padeLog22Denom_pos ?_
  have hsqrt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Positivity of $x^2 + 4x + 1$ for all $x > 0$. -/
theorem padeLog22AtOneDenom_pos {x : ℝ} (hx : 0 < x) :
    0 < x ^ 2 + 4 * x + 1 := by
  nlinarith

/-- Positivity of $2e^2 + 6e + 3$ for all $e > (-3 + \sqrt{3}) / 2$. -/
theorem henckyPade22Denom_pos {e : ℝ} (he : (-3 + Real.sqrt 3) / 2 < e) :
    0 < 2 * e ^ 2 + 6 * e + 3 := by
  have h1 : -2 * e < 3 - Real.sqrt 3 := by linarith
  have h2 := padeLog22Denom_pos h1
  linarith

/-- Positivity of $2e^2 + 6e + 3$ for all $e > -1/2$. -/
theorem henckyPade22Denom_pos_of_gt_neg_half {e : ℝ} (he : -1 / 2 < e) :
    0 < 2 * e ^ 2 + 6 * e + 3 := by
  refine henckyPade22Denom_pos ?_
  have hsqrt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Inversion antisymmetry of `Real.padeLog22AtOne`: for $x > 0$,
$\mathrm{padeLog22AtOne}(x^{-1}) = -\mathrm{padeLog22AtOne}(x)$. -/
theorem padeLog22AtOne_inv {x : ℝ} (hx : 0 < x) :
    padeLog22AtOne x⁻¹ = -padeLog22AtOne x := by
  simp only [padeLog22AtOne]
  have hx0 : x ≠ 0 := hx.ne'
  have hd : x ^ 2 + 4 * x + 1 ≠ 0 := (padeLog22AtOneDenom_pos hx).ne'
  have hd_inv : (x⁻¹) ^ 2 + 4 * x⁻¹ + 1 ≠ 0 := (padeLog22AtOneDenom_pos (inv_pos.mpr hx)).ne'
  field_simp [hx0, hd, hd_inv]
  ring

/-- Exact derivative of the scalar $[2/2]$ Padé approximation error
$x \mapsto \log(x) - \mathrm{padeLog22AtOne}(x)$ for all $x > 0$. -/
theorem hasDerivAt_log_sub_padeLog22AtOne {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log t - padeLog22AtOne t)
      ((x - 1) ^ 4 / (x * (x ^ 2 + 4 * x + 1) ^ 2)) x := by
  have hd_ne : x ^ 2 + 4 * x + 1 ≠ 0 := (padeLog22AtOneDenom_pos hx).ne'
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ 3 * (t ^ 2 - 1)) (6 * x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
    convert h1.const_mul (3 : ℝ) using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 4 * t + 1) (2 * x + 4) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    simpa using (h1.add h2).add_const (1 : ℝ)
  have hpade : HasDerivAt padeLog22AtOne
      ((6 * x * (x ^ 2 + 4 * x + 1) - 3 * (x ^ 2 - 1) * (2 * x + 4)) /
        (x ^ 2 + 4 * x + 1) ^ 2) x :=
    hnum.div hden hd_ne
  convert hlog.sub hpade using 1
  have hx0 : x ≠ 0 := hx.ne'
  field_simp [hx0, hd_ne]
  ring

private lemma deriv_log_sub_padeLog22AtOne_eventuallyEq :
    deriv (fun t ↦ Real.log t - padeLog22AtOne t) =ᶠ[𝓝 (1 : ℝ)]
      fun t ↦ (t - 1) ^ 4 / (t * (t ^ 2 + 4 * t + 1) ^ 2) := by
  filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)] with t ht
  exact (hasDerivAt_log_sub_padeLog22AtOne ht).deriv

private lemma iteratedDeriv_pow_mul_at_one {m k : ℕ} (hkm : k < m) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ k g 1) :
    iteratedDeriv k (fun t : ℝ ↦ (t - 1) ^ m * g t) 1 = 0 := by
  have hp : ContDiffAt ℝ k (fun t : ℝ ↦ (t - 1) ^ m) 1 :=
    (contDiffAt_id.sub contDiffAt_const).pow m
  change iteratedDeriv k ((fun t : ℝ ↦ (t - 1) ^ m) * g) 1 = 0
  rw [iteratedDeriv_mul hp hg]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ k := Finset.mem_range_succ_iff.mp hi
  have hi_lt : i < m := lt_of_le_of_lt hi_le hkm
  have hpow : iteratedDeriv i (fun t : ℝ ↦ (t - 1) ^ m) 1 = 0 := by
    rw [iteratedDeriv_comp_sub_const i (fun u : ℝ ↦ u ^ m) (1 : ℝ)]
    dsimp only
    rw [sub_self, iteratedDeriv_pow]
    have hpos : 0 < m - i := Nat.sub_pos_of_lt hi_lt
    simp [zero_pow hpos.ne']
  simp [hpow]

/-- Fourth-order contact at $x = 1$: the $k$-th derivative of
$x \mapsto \log(x) - \mathrm{padeLog22AtOne}(x)$ vanishes at $x = 1$ for every $k \le 4$. -/
theorem iteratedDeriv_log_sub_padeLog22AtOne_one {k : ℕ} (hk : k ≤ 4) :
    iteratedDeriv k (fun t ↦ Real.log t - padeLog22AtOne t) 1 = 0 := by
  cases k with
  | zero =>
    simp [padeLog22AtOne_one]
  | succ j =>
    have hj : j < 4 := by omega
    rw [iteratedDeriv_succ',
      deriv_log_sub_padeLog22AtOne_eventuallyEq.iteratedDeriv_eq]
    have hfun : (fun t : ℝ ↦ (t - 1) ^ 4 / (t * (t ^ 2 + 4 * t + 1) ^ 2)) =
        fun t : ℝ ↦ (t - 1) ^ 4 * (t * (t ^ 2 + 4 * t + 1) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    rw [hfun]
    refine iteratedDeriv_pow_mul_at_one hj ?_
    have hden : ContDiffAt ℝ j (fun t : ℝ ↦ t * (t ^ 2 + 4 * t + 1) ^ 2) 1 := by
      fun_prop
    exact hden.inv (by norm_num)

/-- Strict monotonicity of the scalar $[2/2]$ Padé approximation error
$x \mapsto \log(x) - \mathrm{padeLog22AtOne}(x)$ on $(0, \infty)$. -/
theorem strictMonoOn_log_sub_padeLog22AtOne :
    StrictMonoOn (fun x ↦ Real.log x - padeLog22AtOne x) (Set.Ioi 0) := by
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ Real.log t - padeLog22AtOne t)
        ((x - 1) ^ 4 / (x * (x ^ 2 + 4 * x + 1) ^ 2)) x :=
    fun _ hx ↦ hasDerivAt_log_sub_padeLog22AtOne hx
  have hcont : ContinuousOn (fun x ↦ Real.log x - padeLog22AtOne x) (Set.Ioi 0) :=
    fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  have hleft : StrictMonoOn (fun x ↦ Real.log x - padeLog22AtOne x) (Set.Ioo 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
      (hcont.mono Set.Ioo_subset_Ioi_self)
      (fun x hx ↦ (hdiff x (Set.Ioo_subset_Ioi_self (interior_subset hx))).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    have hden : 0 < x * (x ^ 2 + 4 * x + 1) ^ 2 :=
      mul_pos hx.1 (pow_pos (padeLog22AtOneDenom_pos hx.1) 2)
    have hnum : 0 < (x - 1) ^ 4 := by
      have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2.ne
      have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero hne
      have hpow : (x - 1) ^ 4 = ((x - 1) ^ 2) ^ 2 := by ring
      rw [hpow]
      exact sq_pos_of_pos hsq
    exact div_pos hnum hden
  have hright : StrictMonoOn (fun x ↦ Real.log x - padeLog22AtOne x) (Set.Ioi 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 1)
      (hcont.mono (Set.Ioi_subset_Ioi (by norm_num)))
      (fun x hx ↦ (hdiff x (Set.Ioi_subset_Ioi (by norm_num)
        (interior_subset hx))).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hden : 0 < x * (x ^ 2 + 4 * x + 1) ^ 2 :=
      mul_pos hx0 (pow_pos (padeLog22AtOneDenom_pos hx0) 2)
    have hnum : 0 < (x - 1) ^ 4 := pow_pos (sub_pos.mpr hx) 4
    exact div_pos hnum hden
  have hIoc : StrictMonoOn (fun x ↦ Real.log x - padeLog22AtOne x) (Set.Ioc 0 1) := by
    intro a ha b hb hab
    by_cases hb1 : b = 1
    · subst hb1
      have hmono : MonotoneOn (fun x ↦ Real.log x - padeLog22AtOne x) (Set.Ioc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
          (hcont.mono Set.Ioc_subset_Ioi_self)
          (fun x hx ↦ (hdiff x (Set.Ioc_subset_Ioi_self
            (interior_subset hx))).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [interior_Ioc] at hx
        rw [(hdiff x hx.1).deriv]
        have hden : 0 < x * (x ^ 2 + 4 * x + 1) ^ 2 :=
          mul_pos hx.1 (pow_pos (padeLog22AtOneDenom_pos hx.1) 2)
        have hnum : 0 ≤ (x - 1) ^ 4 := by
          have : (x - 1) ^ 4 = ((x - 1) ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
        exact div_nonneg hnum hden.le
      have ham : a < (a + 1) / 2 := by linarith
      have hm1 : (a + 1) / 2 < 1 := by linarith
      have hm0 : 0 < (a + 1) / 2 := by linarith [ha.1]
      exact lt_of_lt_of_le (hleft ⟨ha.1, hab⟩ ⟨hm0, hm1⟩ ham)
        (hmono ⟨hm0, hm1.le⟩ ⟨zero_lt_one, le_rfl⟩ hm1.le)
    · exact hleft ⟨ha.1, lt_of_lt_of_le hab hb.2⟩ ⟨hb.1, lt_of_le_of_ne hb.2 hb1⟩ hab
  have hIci : StrictMonoOn (fun x ↦ Real.log x - padeLog22AtOne x) (Set.Ici 1) := by
    intro a ha b hb hab
    by_cases ha1 : a = 1
    · subst ha1
      have hmono : MonotoneOn (fun x ↦ Real.log x - padeLog22AtOne x) (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (hcont.mono (Set.Ici_subset_Ioi.mpr zero_lt_one))
          (fun x hx ↦ (hdiff x (Set.Ici_subset_Ioi.mpr zero_lt_one
            (interior_subset hx))).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [interior_Ici] at hx
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        rw [(hdiff x hx0).deriv]
        have hden : 0 < x * (x ^ 2 + 4 * x + 1) ^ 2 :=
          mul_pos hx0 (pow_pos (padeLog22AtOneDenom_pos hx0) 2)
        have hnum : 0 ≤ (x - 1) ^ 4 := by
          have : (x - 1) ^ 4 = ((x - 1) ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
        exact div_nonneg hnum hden.le
      have h1m : (1 : ℝ) < (1 + b) / 2 := by linarith
      have hmb : (1 + b) / 2 < b := by linarith
      exact lt_of_le_of_lt (hmono le_rfl h1m.le h1m.le) (hright h1m hab hmb)
    · exact hright (lt_of_le_of_ne ha (Ne.symm ha1)) (lt_of_le_of_lt ha hab) hab
  intro a ha b hb hab
  rcases le_or_gt b 1 with hb1 | hb1
  · exact hIoc ⟨ha, le_trans hab.le hb1⟩ ⟨hb, hb1⟩ hab
  · rcases le_or_gt 1 a with ha1 | ha1
    · exact hIci ha1 (le_trans ha1 hab.le) hab
    · exact lt_trans (hIoc ⟨ha, ha1.le⟩ ⟨zero_lt_one, le_rfl⟩ ha1)
        (hIci le_rfl hb1.le hb1)

/-- For all $x > 1$, the $[2/2]$ Padé approximant strictly underestimates $\log(x)$. -/
theorem padeLog22AtOne_lt_log {x : ℝ} (hx : 1 < x) :
    padeLog22AtOne x < Real.log x := by
  have h := strictMonoOn_log_sub_padeLog22AtOne
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (lt_trans zero_lt_one hx) hx
  simp only [Real.log_one, padeLog22AtOne_one, sub_self] at h
  linarith

/-- For all $0 < x < 1$, the $[2/2]$ Padé approximant strictly overestimates $\log(x)$. -/
theorem log_lt_padeLog22AtOne {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log x < padeLog22AtOne x := by
  have h := strictMonoOn_log_sub_padeLog22AtOne hx0
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hx1
  simp only [Real.log_one, padeLog22AtOne_one, sub_self] at h
  linarith

/-- For all $0 \le y < 1$, the $[2/2]$ Padé approximant to $\log(1 - y)$ satisfies
$0 \le \mathrm{padeLog22}(y) - \log(1 - y)$. -/
theorem sub_log_one_sub_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 ≤ padeLog22 y - Real.log (1 - y) := by
  rcases eq_or_lt_of_le hy0 with rfl | hy0'
  · simp
  · have hx0 : 0 < 1 - y := sub_pos.mpr hy1
    have hx1 : 1 - y < 1 := sub_lt_self 1 hy0'
    have hlt := log_lt_padeLog22AtOne hx0 hx1
    rw [← padeLog22_one_sub (1 - y), sub_sub_cancel] at hlt
    linarith

end Real

/-! ### 2. Banach-algebra $[2/2]$ Padé logarithm and Kenney–Laub error bound -/

namespace NormedRing

section AlgebraDefs

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The Banach-algebra logarithm series $-\sum_{n=0}^{\infty} \frac{1}{n+1} Y^{n+1}$
representing $\log(1 - Y)$ for $\|Y\| < 1$. -/
noncomputable def logOneSub (Y : A) : A :=
  -∑' n : ℕ, (1 / ((n : ℝ) + 1)) • Y ^ (n + 1)

/-- Definitional unfolding of `NormedRing.logOneSub`. -/
theorem logOneSub_def (Y : A) :
    logOneSub Y = -∑' n : ℕ, (1 / ((n : ℝ) + 1)) • Y ^ (n + 1) := by rfl

@[simp, grind =]
theorem logOneSub_zero : logOneSub (0 : A) = 0 := by
  simp [logOneSub]

/-- The Banach-algebra $[2/2]$ Padé approximant to $\log(1 - Y)$ around $Y = 0$:
$-3 Y (2 \cdot 1 - Y) (6 \cdot 1 - 6 Y + Y^2)^{-1}$. -/
noncomputable def padeLog22Alg (Y : A) : A :=
  -(3 : ℝ) • (Y * ((2 : ℝ) • (1 : A) - Y)) *
    Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)

/-- Definitional unfolding of `NormedRing.padeLog22Alg`. -/
theorem padeLog22Alg_def (Y : A) :
    padeLog22Alg Y = -(3 : ℝ) • (Y * ((2 : ℝ) • (1 : A) - Y)) *
      Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2) := by rfl

@[simp, grind =]
theorem padeLog22Alg_zero : padeLog22Alg (0 : A) = 0 := by
  simp [padeLog22Alg]

/-- The Banach-algebra $[2/2]$ Padé approximant to $\log(X)$ around $X = 1$:
$3 (X^2 - 1) (X^2 + 4 X + 1)^{-1}$. -/
noncomputable def padeLog22AtOneAlg (X : A) : A :=
  (3 : ℝ) • (X ^ 2 - 1) * Ring.inverse (X ^ 2 + (4 : ℝ) • X + 1)

/-- Definitional unfolding of `NormedRing.padeLog22AtOneAlg`. -/
theorem padeLog22AtOneAlg_def (X : A) :
    padeLog22AtOneAlg X = (3 : ℝ) • (X ^ 2 - 1) * Ring.inverse (X ^ 2 + (4 : ℝ) • X + 1) := by rfl

@[simp, grind =]
theorem padeLog22AtOneAlg_one : padeLog22AtOneAlg (1 : A) = 0 := by
  simp [padeLog22AtOneAlg]

/-- The Banach-algebra $[2/2]$ Padé approximant to the Hencky strain $\frac{1}{2}\log(1 + 2E)$:
$3 (E^2 + E) (2 E^2 + 6 E + 3 \cdot 1)^{-1}$. -/
noncomputable def henckyPade22Alg (E : A) : A :=
  (3 : ℝ) • (E ^ 2 + E) *
    Ring.inverse ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A))

/-- Definitional unfolding of `NormedRing.henckyPade22Alg`. -/
theorem henckyPade22Alg_def (E : A) :
    henckyPade22Alg E = (3 : ℝ) • (E ^ 2 + E) *
      Ring.inverse ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A)) := by rfl

@[simp, grind =]
theorem henckyPade22Alg_zero : henckyPade22Alg (0 : A) = 0 := by
  simp [henckyPade22Alg]

private lemma ringInverse_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x : A) :
    Ring.inverse (c • x) = c⁻¹ • Ring.inverse x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    let v : Aˣ :=
      ⟨c • (u : A), c⁻¹ • (↑u⁻¹ : A),
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.mul_inv],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.inv_mul]⟩
    have hv : (v : A) = c • (u : A) := rfl
    rw [← hv, Ring.inverse_unit, Ring.inverse_unit]
    rfl
  · have hncu : ¬IsUnit (c • x) := by
      intro hcu
      apply hx
      obtain ⟨v, hv⟩ := hcu
      refine ⟨⟨x, c • (↑v⁻¹ : A), ?_, ?_⟩, rfl⟩
      · have h1 : (c • x) * (↑v⁻¹ : A) = 1 := by rw [← hv]; exact Units.mul_inv v
        simpa [smul_mul_assoc, mul_smul_comm] using h1
      · have h2 : (↑v⁻¹ : A) * (c • x) = 1 := by rw [← hv]; exact Units.inv_mul v
        simpa [smul_mul_assoc, mul_smul_comm] using h2
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hncu, smul_zero]

omit [NormedAlgebra ℝ A] in
private lemma ringInverse_mul_of_isUnit {x y : A} (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse (x * y) = Ring.inverse y * Ring.inverse x := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul]

/-- Algebraic change of variables $Y = 1 - X$ in any real normed algebra:
`padeLog22Alg (1 - X) = padeLog22AtOneAlg X`. -/
@[simp, grind =]
theorem padeLog22Alg_one_sub (X : A) : padeLog22Alg (1 - X) = padeLog22AtOneAlg X := by
  simp only [padeLog22Alg, padeLog22AtOneAlg]
  have hnum : -(3 : ℝ) • ((1 - X) * ((2 : ℝ) • (1 : A) - (1 - X))) = (3 : ℝ) • (X ^ 2 - 1) := by
    have h1 : (2 : ℝ) • (1 : A) - (1 - X) = 1 + X := by
      rw [two_smul]; abel
    rw [h1]
    have h2 : (1 - X) * (1 + X) = 1 - X ^ 2 := by
      rw [sub_mul, one_mul, mul_add, mul_one, pow_two]; abel
    rw [h2, neg_smul, ← smul_neg, neg_sub]
  have hden : (6 : ℝ) • (1 : A) - (6 : ℝ) • (1 - X) + (1 - X) ^ 2 =
      X ^ 2 + (4 : ℝ) • X + 1 := by
    have hsq : (1 - X) ^ 2 = 1 - (2 : ℝ) • X + X ^ 2 := by
      rw [pow_two, sub_mul, one_mul, mul_sub, mul_one, two_smul, pow_two]; abel
    rw [hsq, smul_sub]
    have h6 : (6 : ℝ) • X - (2 : ℝ) • X = (4 : ℝ) • X := by
      rw [← sub_smul]; norm_num
    calc (6 : ℝ) • (1 : A) - ((6 : ℝ) • (1 : A) - (6 : ℝ) • X) + (1 - (2 : ℝ) • X + X ^ 2)
        = X ^ 2 + ((6 : ℝ) • X - (2 : ℝ) • X) + 1 := by abel
      _ = X ^ 2 + (4 : ℝ) • X + 1 := by rw [h6]
  rw [hnum, hden]

/-- Algebraic change of variables $Y = -2E$ in any real normed algebra:
$\frac{1}{2} \cdot \mathrm{padeLog22Alg}(-2E) = \mathrm{henckyPade22Alg}(E)$. -/
@[grind =]
theorem half_smul_padeLog22Alg_neg_two_smul (E : A) :
    (1 / 2 : ℝ) • padeLog22Alg (-(2 : ℝ) • E) = henckyPade22Alg E := by
  simp only [padeLog22Alg, henckyPade22Alg]
  have hnum : -(3 : ℝ) • ((-(2 : ℝ) • E) * ((2 : ℝ) • (1 : A) - (-(2 : ℝ) • E))) =
      (12 : ℝ) • (E ^ 2 + E) := by
    have hsub : (2 : ℝ) • (1 : A) - (-(2 : ℝ) • E) = (2 : ℝ) • (1 + E) := by
      rw [neg_smul, sub_neg_eq_add, smul_add]
    rw [hsub, smul_mul_smul_comm, mul_add, mul_one, ← pow_two, smul_smul, add_comm]
    norm_num
  have hden : (6 : ℝ) • (1 : A) - (6 : ℝ) • (-(2 : ℝ) • E) + (-(2 : ℝ) • E) ^ 2 =
      (2 : ℝ) • ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A)) := by
    have hsq : (-(2 : ℝ) • E) ^ 2 = (4 : ℝ) • E ^ 2 := by
      rw [pow_two, smul_mul_smul_comm, pow_two]; norm_num
    rw [hsq, smul_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    norm_num
    abel
  rw [hnum, hden, ringInverse_smul_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  norm_num
  rw [← smul_add, smul_mul_assoc]

/-- On $\mathbb{R}$, `NormedRing.logOneSub y` agrees with `Real.log (1 - y)` for $|y| < 1$. -/
theorem logOneSub_real {y : ℝ} (hy : |y| < 1) : logOneSub y = Real.log (1 - y) := by
  rw [logOneSub]
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one hy
  have htsum : (∑' n : ℕ, (1 / ((n : ℝ) + 1)) • y ^ (n + 1)) = -Real.log (1 - y) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hsum.tsum_eq
  rw [htsum, neg_neg]

/-- On $\mathbb{R}$, `NormedRing.padeLog22Alg` coincides with `Real.padeLog22`. -/
@[simp, grind =]
theorem padeLog22Alg_real (y : ℝ) : padeLog22Alg y = Real.padeLog22 y := by
  simp only [padeLog22Alg, Real.padeLog22, smul_eq_mul, Ring.inverse_eq_inv', div_eq_mul_inv]
  ring

/-- On $\mathbb{R}$, `NormedRing.padeLog22AtOneAlg` coincides with `Real.padeLog22AtOne`. -/
@[simp, grind =]
theorem padeLog22AtOneAlg_real (x : ℝ) : padeLog22AtOneAlg x = Real.padeLog22AtOne x := by
  simp only [padeLog22AtOneAlg, Real.padeLog22AtOne, smul_eq_mul, Ring.inverse_eq_inv',
    div_eq_mul_inv]

/-- On $\mathbb{R}$, `NormedRing.henckyPade22Alg` coincides with `Real.henckyPade22`. -/
@[simp, grind =]
theorem henckyPade22Alg_real (e : ℝ) : henckyPade22Alg e = Real.henckyPade22 e := by
  simp only [henckyPade22Alg, Real.henckyPade22, smul_eq_mul, Ring.inverse_eq_inv',
    div_eq_mul_inv]
  ring

private lemma padeLog22DenomAlg_eq_mul (Y : A) :
    (6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2 =
      ((3 - Real.sqrt 3) • (1 : A) - Y) * ((3 + Real.sqrt 3) • (1 : A) - Y) := by
  have hsq : (3 - Real.sqrt 3) * (3 + Real.sqrt 3) = 6 := by
    have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsum : (3 - Real.sqrt 3) + (3 + Real.sqrt 3) = 6 := by ring
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, hsq, mul_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, ← pow_two]
  have hadd : (3 - Real.sqrt 3) • Y + (3 + Real.sqrt 3) • Y = (6 : ℝ) • Y := by
    rw [← add_smul, hsum]
  calc (6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2
      = (6 : ℝ) • (1 : A) - ((3 - Real.sqrt 3) • Y + (3 + Real.sqrt 3) • Y) + Y ^ 2 := by
        rw [hadd]
    _ = (6 : ℝ) • (1 : A) - (3 - Real.sqrt 3) • Y - ((3 + Real.sqrt 3) • Y - Y ^ 2) := by abel

private lemma norm_smul_lt_one_of_mem_uIcc {Y : A} (hY : ‖Y‖ < 1) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ‖t • Y‖ < 1 := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖Y‖ ≤ 1 * ‖Y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg Y)
    _ < 1 := by linarith

end AlgebraDefs

section CompleteAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private lemma isUnit_smul_one_sub {r : ℝ} (hr : 0 < r) {Y : A} (hY : ‖Y‖ < r) :
    IsUnit (r • (1 : A) - Y) := by
  have hnorm : ‖r⁻¹ • Y‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
    exact hY
  have hu : IsUnit ((1 : A) - r⁻¹ • Y) := isUnit_one_sub_of_norm_lt_one hnorm
  have hru : IsUnit (r • (1 : A)) := by
    refine ⟨⟨r • (1 : A), r⁻¹ • (1 : A), ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hr.ne', one_smul, mul_one]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hr.ne', one_smul, mul_one]
  have hfac : r • (1 : A) - Y = (r • (1 : A)) * ((1 : A) - r⁻¹ • Y) := by
    rw [mul_sub, mul_one, smul_mul_smul_comm, mul_inv_cancel₀ hr.ne', one_smul, one_mul]
  rw [hfac]
  exact hru.mul hu

/-- Invertibility of the $[2/2]$ Padé denominator $6 \cdot 1 - 6 Y + Y^2$ in any complete real
normed algebra whenever $\|Y\| < 3 - \sqrt{3}$. -/
theorem isUnit_padeLog22Denom {Y : A} (hY : ‖Y‖ < 3 - Real.sqrt 3) :
    IsUnit ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2) := by
  rw [padeLog22DenomAlg_eq_mul]
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr1 : 0 < 3 - Real.sqrt 3 := by linarith
  have hr2 : 0 < 3 + Real.sqrt 3 := by linarith
  have hY2 : ‖Y‖ < 3 + Real.sqrt 3 := by linarith
  exact (isUnit_smul_one_sub hr1 hY).mul (isUnit_smul_one_sub hr2 hY2)

private lemma continuousOn_inverse_one_sub_smul {Y : A} (hY : ‖Y‖ < 1) :
    ContinuousOn (fun t : ℝ ↦ Ring.inverse ((1 : A) - t • Y)) (Set.uIcc 0 1) := by
  intro t ht
  have hu : IsUnit ((1 : A) - t • Y) :=
    isUnit_one_sub_of_norm_lt_one (norm_smul_lt_one_of_mem_uIcc hY ht)
  obtain ⟨u, hu_eq⟩ := hu
  have hinv_cont : ContinuousAt Ring.inverse ((1 : A) - t • Y) :=
    hu_eq ▸ NormedRing.inverse_continuousAt u
  have hlin_cont : ContinuousAt (fun s : ℝ ↦ (1 : A) - s • Y) t :=
    continuousAt_const.sub (continuousAt_id.smul continuousAt_const)
  exact (ContinuousAt.comp (g := Ring.inverse) (f := fun s : ℝ ↦ (1 : A) - s • Y)
    hinv_cont hlin_cont).continuousWithinAt

private lemma intervalIntegral_pow_smul_const (n : ℕ) (x : A) :
    (∫ t in (0 : ℝ)..1, (t ^ n) • x) = (1 / ((n : ℝ) + 1)) • x := by
  rw [intervalIntegral.integral_smul_const, integral_pow]
  simp [one_div]

private lemma intervalIntegral_mul_const_left (a : A) (f : ℝ → A)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0 : ℝ)..1, a * f t) = a * ∫ t in (0 : ℝ)..1, f t :=
  (ContinuousLinearMap.mul ℝ A a).intervalIntegral_comp_comm hf

private lemma intervalIntegral_mul_const_right (b : A) (f : ℝ → A)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t * b) = (∫ t in (0 : ℝ)..1, f t) * b :=
  ((ContinuousLinearMap.mul ℝ A).flip b).intervalIntegral_comp_comm hf

end CompleteAlgebra

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

private lemma norm_inverse_smul_one_sub_le {r : ℝ} (hr : 0 < r) {Y : A} (hY : ‖Y‖ < r) :
    ‖Ring.inverse (r • (1 : A) - Y)‖ ≤ (r - ‖Y‖)⁻¹ := by
  have hnorm : ‖r⁻¹ • Y‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
    exact hY
  have hfac : r • (1 : A) - Y = r • ((1 : A) - r⁻¹ • Y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hfac, ringInverse_smul_of_ne_zero hr.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]
  have hne : ‖Ring.inverse ((1 : A) - r⁻¹ • Y)‖ ≤ (1 - ‖r⁻¹ • Y‖)⁻¹ := by
    have h := NormedRing.norm_inverse_one_sub_le hnorm
    rwa [norm_one, sub_self, zero_add] at h
  have hnorm_eq : ‖r⁻¹ • Y‖ = r⁻¹ * ‖Y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  rw [hnorm_eq] at hne
  have hmul := mul_le_mul_of_nonneg_left hne (inv_nonneg.mpr hr.le)
  have hsimp : r⁻¹ * (1 - r⁻¹ * ‖Y‖)⁻¹ = (r - ‖Y‖)⁻¹ := by
    have hr0 : r ≠ 0 := hr.ne'
    have hsub : r - ‖Y‖ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hY)
    have hsub' : 1 - r⁻¹ * ‖Y‖ ≠ 0 := by
      have : r * (1 - r⁻¹ * ‖Y‖) = r - ‖Y‖ := by field_simp [hr0]
      intro h0; rw [h0, mul_zero] at this; exact hsub this.symm
    field_simp [hr0, hsub, hsub']
  rwa [hsimp] at hmul

/-- Norm bound on the inverse $[2/2]$ Padé denominator: for $\|Y\| < 3 - \sqrt{3}$,
$\|(6 \cdot 1 - 6Y + Y^2)^{-1}\| \le (6 - 6\|Y\| + \|Y\|^2)^{-1}$. -/
theorem norm_inverse_padeLog22Denom_le {Y : A} (hY : ‖Y‖ < 3 - Real.sqrt 3) :
    ‖Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)‖ ≤
      (6 - 6 * ‖Y‖ + ‖Y‖ ^ 2)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr1 : 0 < 3 - Real.sqrt 3 := by linarith
  have hr2 : 0 < 3 + Real.sqrt 3 := by linarith
  have hY2 : ‖Y‖ < 3 + Real.sqrt 3 := by linarith
  have hu1 := isUnit_smul_one_sub hr1 hY
  have hu2 := isUnit_smul_one_sub hr2 hY2
  rw [padeLog22DenomAlg_eq_mul, ringInverse_mul_of_isUnit hu1 hu2]
  have hb1 := norm_inverse_smul_one_sub_le hr1 hY
  have hb2 := norm_inverse_smul_one_sub_le hr2 hY2
  calc ‖Ring.inverse ((3 + Real.sqrt 3) • (1 : A) - Y) *
          Ring.inverse ((3 - Real.sqrt 3) • (1 : A) - Y)‖
      ≤ ‖Ring.inverse ((3 + Real.sqrt 3) • (1 : A) - Y)‖ *
          ‖Ring.inverse ((3 - Real.sqrt 3) • (1 : A) - Y)‖ := norm_mul_le _ _
    _ ≤ ((3 + Real.sqrt 3) - ‖Y‖)⁻¹ * ((3 - Real.sqrt 3) - ‖Y‖)⁻¹ :=
        mul_le_mul hb2 hb1 (norm_nonneg _) (inv_nonneg.mpr (by linarith))
    _ = (6 - 6 * ‖Y‖ + ‖Y‖ ^ 2)⁻¹ := by
        rw [Real.padeLog22Denom_eq_mul, mul_inv_rev]

/-- Exact integral representation of `NormedRing.logOneSub`: for $\|Y\| < 1$,
$\mathrm{logOneSub}(Y) = -Y \int_0^1 (1 - t Y)^{-1}\,dt$. -/
theorem logOneSub_eq_neg_mul_integral {Y : A} (hY : ‖Y‖ < 1) :
    logOneSub Y = -Y * ∫ t in (0 : ℝ)..1, Ring.inverse ((1 : A) - t • Y) := by
  have hsum : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, (t • Y) ^ n)
      (∫ t in (0 : ℝ)..1, Ring.inverse ((1 : A) - t • Y)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n (_ : ℝ) ↦ ‖Y‖ ^ n)
      (fun n ↦ (continuous_id.smul continuous_const |>.pow n).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun t ht ↦ ?_)
      (ae_of_all _ fun _ _ ↦ summable_geometric_of_lt_one (norm_nonneg Y) hY)
      intervalIntegrable_const
      (ae_of_all _ fun t ht ↦ ?_)
    · rw [Set.uIoc_of_le zero_le_one] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      calc ‖(t • Y) ^ n‖
          = ‖t ^ n • Y ^ n‖ := by rw [smul_pow]
        _ = |t ^ n| * ‖Y ^ n‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖Y‖ ^ n := by
            refine mul_le_mul ?_ (norm_pow_le Y n) (norm_nonneg _) zero_le_one
            rw [abs_of_nonneg (pow_nonneg ht0 n)]
            exact pow_le_one₀ ht0 ht1
        _ = ‖Y‖ ^ n := one_mul _
    · have htu : t ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoc_subset_uIcc ht
      have hnt : ‖t • Y‖ < 1 := norm_smul_lt_one_of_mem_uIcc hY htu
      exact hasSum_geom_series_inverse (t • Y) hnt
  have hterm : ∀ n : ℕ, (∫ t in (0 : ℝ)..1, (t • Y) ^ n) = (1 / ((n : ℝ) + 1)) • Y ^ n := by
    intro n
    simp_rw [smul_pow]
    exact intervalIntegral_pow_smul_const n (Y ^ n)
  have hsum' : HasSum (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • Y ^ n)
      (∫ t in (0 : ℝ)..1, Ring.inverse ((1 : A) - t • Y)) := by
    simpa only [hterm] using hsum
  have hmul : HasSum (fun n : ℕ ↦ (-Y) * ((1 / ((n : ℝ) + 1)) • Y ^ n))
      ((-Y) * ∫ t in (0 : ℝ)..1, Ring.inverse ((1 : A) - t • Y)) :=
    hsum'.mul_left (-Y)
  have hmul' : HasSum (fun n : ℕ ↦ -((1 / ((n : ℝ) + 1)) • Y ^ (n + 1)))
      ((-Y) * ∫ t in (0 : ℝ)..1, Ring.inverse ((1 : A) - t • Y)) := by
    refine hmul.congr_fun fun n ↦ ?_
    rw [neg_mul, mul_smul_comm, ← pow_succ']
  rw [logOneSub, ← tsum_neg]
  exact hmul'.tsum_eq

omit [NormOneClass A] in
private lemma commute_padeDenom_inverse_of_norm_lt_one {Y : A} (hY : ‖Y‖ < 1) :
    Commute Y (Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)) := by
  have hY3 : ‖Y‖ < 3 - Real.sqrt 3 := by
    have hs : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hu := isUnit_padeLog22Denom hY3
  have hcomm : Commute Y ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2) := by
    refine (((Commute.one_right Y).smul_right 6).sub_right
      ((Commute.refl Y).smul_right 6)).add_right (Commute.pow_right (Commute.refl Y) 2)
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq, Ring.inverse_unit]
  rw [← hu_eq] at hcomm
  exact hcomm.units_inv_right

omit [NormOneClass A] in
private lemma commute_one_sub_smul_inverse_of_norm_lt_one {Y : A} (hY : ‖Y‖ < 1) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    Commute Y (Ring.inverse ((1 : A) - t • Y)) := by
  have hu := isUnit_one_sub_of_norm_lt_one (norm_smul_lt_one_of_mem_uIcc hY ht)
  have hcomm : Commute Y ((1 : A) - t • Y) :=
    (Commute.one_right Y).sub_right ((Commute.refl Y).smul_right t)
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq, Ring.inverse_unit]
  rw [← hu_eq] at hcomm
  exact hcomm.units_inv_right

omit [NormOneClass A] in
private lemma padeLog22_integrand_identity {Y : A} (hY : ‖Y‖ < 1) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    Ring.inverse ((1 : A) - t • Y) -
        ((1 : A) - (1 - t) • Y) *
          (((1 : A) - Y + (1 / 6 : ℝ) • Y ^ 2) + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) *
          ((6 : ℝ) • Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)) ^ 2 =
      ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) •
        (Y ^ 4 * ((6 : ℝ) • Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)) ^ 2 *
          Ring.inverse ((1 : A) - t • Y)) := by
  have hY3 : ‖Y‖ < 3 - Real.sqrt 3 := by
    have hs : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  set D : A := (6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2
  set Dinv : A := Ring.inverse D
  set Q : A := (1 : A) - Y + (1 / 6 : ℝ) • Y ^ 2
  set Qinv : A := (6 : ℝ) • Dinv
  set B : A := (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2
  set Rinv : A := Ring.inverse ((1 : A) - t • Y)
  have hD_unit : IsUnit D := isUnit_padeLog22Denom hY3
  have hQ_eq : Q = (1 / 6 : ℝ) • D := by
    simp only [Q, D, smul_add, smul_sub, smul_smul]
    norm_num
  have hQ_Qinv : Q * Qinv = 1 := by
    rw [hQ_eq, smul_mul_smul_comm]
    norm_num
    exact Ring.mul_inverse_cancel D hD_unit
  have hR_unit : IsUnit ((1 : A) - t • Y) :=
    isUnit_one_sub_of_norm_lt_one (norm_smul_lt_one_of_mem_uIcc hY ht)
  have hcomm_YQinv : Commute Y Qinv := (commute_padeDenom_inverse_of_norm_lt_one hY).smul_right 6
  have hcomm_YRinv : Commute Y Rinv := commute_one_sub_smul_inverse_of_norm_lt_one hY ht
  have hcomm_QB : Commute Q B := by
    have hcomm_YQ : Commute Y Q :=
      ((Commute.one_right Y).sub_right (Commute.refl Y)).add_right
        ((Commute.pow_right (Commute.refl Y) 2).smul_right _)
    exact (hcomm_YQ.pow_left 2).smul_left _ |>.symm
  have hQ_sub_B : Q - B = ((1 : A) - t • Y) * ((1 : A) - (1 - t) • Y) := by
    have hrhs : ((1 : A) - t • Y) * ((1 : A) - (1 - t) • Y) =
        (1 : A) - Y + (t * (1 - t)) • Y ^ 2 := by
      rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, ← pow_two]
      have hmid : t • Y + (1 - t) • Y = Y := by rw [← add_smul]; norm_num
      calc (1 : A) - (1 - t) • Y - (t • Y - (t * (1 - t)) • Y ^ 2)
          = (1 : A) - (t • Y + (1 - t) • Y) + (t * (1 - t)) • Y ^ 2 := by abel
        _ = (1 : A) - Y + (t * (1 - t)) • Y ^ 2 := by rw [hmid]
    rw [hrhs]
    have hcoeff : (1 / 6 : ℝ) - (t ^ 2 - t + 1 / 6) = t * (1 - t) := by ring
    simp only [Q, B]
    rw [add_sub_assoc, ← sub_smul, hcoeff]
  have hB2 : B ^ 2 = ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Y ^ 4 := by
    change ((t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) ^ 2 = ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Y ^ 4
    rw [smul_pow, ← pow_mul]
  have hQ2_sub_B2 : Q ^ 2 - B ^ 2 = ((1 : A) - t • Y) * (((1 : A) - (1 - t) • Y) * (Q + B)) := by
    have hdiff_sq : Q ^ 2 - B ^ 2 = (Q - B) * (Q + B) := by
      have hqb : (Q - B) * (Q + B) = (Q * Q + Q * B) - (B * Q + B * B) := by
        rw [sub_mul, mul_add Q Q B, mul_add B Q B]
      rw [hqb, hcomm_QB.eq, pow_two, pow_two]
      abel
    calc Q ^ 2 - B ^ 2
        = (Q - B) * (Q + B) := hdiff_sq
      _ = ((1 : A) - t • Y) * ((1 : A) - (1 - t) • Y) * (Q + B) := by rw [hQ_sub_B]
      _ = ((1 : A) - t • Y) * (((1 : A) - (1 - t) • Y) * (Q + B)) := by rw [mul_assoc]
  have hQ2_Qinv2 : Q ^ 2 * Qinv ^ 2 = 1 := by
    rw [pow_two, pow_two, mul_assoc, ← mul_assoc Q Qinv Qinv, hQ_Qinv, one_mul, hQ_Qinv]
  have hcomm_RinvQinv : Commute Rinv Qinv := by
    have hcomm_QinvR : Commute Qinv ((1 : A) - t • Y) :=
      (Commute.one_right Qinv).sub_right (hcomm_YQinv.symm.smul_right t)
    obtain ⟨u, hu_eq⟩ := hR_unit
    change Commute (Ring.inverse ((1 : A) - t • Y)) Qinv
    rw [← hu_eq, Ring.inverse_unit]
    rw [← hu_eq] at hcomm_QinvR
    exact hcomm_QinvR.units_inv_right.symm
  have hRinv_mul_R : Rinv * ((1 : A) - t • Y) = 1 :=
    Ring.inverse_mul_cancel _ hR_unit
  have hkey : Rinv * (Q ^ 2 - B ^ 2) * Qinv ^ 2 =
      ((1 : A) - (1 - t) • Y) * (Q + B) * Qinv ^ 2 := by
    rw [hQ2_sub_B2, ← mul_assoc Rinv, hRinv_mul_R, one_mul]
  have hkey_lhs : Rinv * (Q ^ 2 - B ^ 2) * Qinv ^ 2 =
      Rinv - B ^ 2 * Qinv ^ 2 * Rinv := by
    have hcomm_B2_Rinv : Commute Rinv (B ^ 2) := by
      have hcomm_Rinv_B : Commute Rinv B := (hcomm_YRinv.symm.pow_right 2).smul_right _
      exact hcomm_Rinv_B.pow_right 2
    rw [mul_sub, sub_mul]
    have h1 : Rinv * Q ^ 2 * Qinv ^ 2 = Rinv := by
      rw [mul_assoc, hQ2_Qinv2, mul_one]
    have h2 : Rinv * B ^ 2 * Qinv ^ 2 = B ^ 2 * Qinv ^ 2 * Rinv := by
      rw [hcomm_B2_Rinv.eq, mul_assoc, (hcomm_RinvQinv.pow_right 2).eq, ← mul_assoc]
    rw [h1, h2]
  rw [hkey_lhs] at hkey
  have hdiff : Rinv - ((1 : A) - (1 - t) • Y) * (Q + B) * Qinv ^ 2 = B ^ 2 * Qinv ^ 2 * Rinv := by
    rw [← hkey]
    abel
  rw [hdiff, hB2, smul_mul_assoc, smul_mul_assoc]

omit [NormOneClass A] in
private lemma intervalIntegral_padeLog22_poly (Y : A) :
    (∫ t in (0 : ℝ)..1,
      ((1 : A) - (1 - t) • Y) *
        (((1 : A) - Y + (1 / 6 : ℝ) • Y ^ 2) + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2)) =
      ((1 : A) - (1 / 2 : ℝ) • Y) * ((1 : A) - Y + (1 / 6 : ℝ) • Y ^ 2) := by
  set Q : A := (1 : A) - Y + (1 / 6 : ℝ) • Y ^ 2
  have hexpand : ∀ t : ℝ,
      ((1 : A) - (1 - t) • Y) * (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) =
        (1 : ℝ) • Q + (-(1 - t)) • (Y * Q) + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2 +
          (-((1 - t) * (t ^ 2 - t + 1 / 6))) • Y ^ 3 := by
    intro t
    have h1 : ((1 : A) - (1 - t) • Y) * (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) =
        Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2 -
          ((1 - t) • (Y * Q) + ((1 - t) * (t ^ 2 - t + 1 / 6)) • Y ^ 3) := by
      rw [sub_mul, one_mul, mul_add, smul_mul_assoc, smul_mul_smul_comm, ← pow_succ']
    rw [h1, one_smul, neg_smul, neg_smul]
    abel
  simp_rw [hexpand]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ) • Q) volume 0 1 := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (-(1 - t)) • (Y * Q)) volume 0 1 :=
    (continuous_const.sub continuous_id).neg.smul continuous_const |>.intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) volume 0 1 :=
    (((continuous_id.pow 2).sub continuous_id).add continuous_const).smul
      continuous_const |>.intervalIntegrable 0 1
  have hi4 : IntervalIntegrable
      (fun t : ℝ ↦ (-((1 - t) * (t ^ 2 - t + 1 / 6))) • Y ^ 3) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (((continuous_id.pow 2).sub continuous_id).add continuous_const)).neg.smul
      continuous_const |>.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  have hp1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hp2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable 0 1
  have hp3 : IntervalIntegrable (fun t : ℝ ↦ t ^ 3) volume 0 1 :=
    (continuous_id.pow 3).intervalIntegrable 0 1
  have hc1 : (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  have hc2 : (∫ t : ℝ in (0 : ℝ)..1, -(1 - t)) = -(1 / 2 : ℝ) := by
    have h : (fun t : ℝ ↦ -(1 - t)) = fun t ↦ t - 1 := by ext t; ring
    rw [h, intervalIntegral.integral_sub hp1 intervalIntegrable_const]
    simp; norm_num
  have hc3 : (∫ t : ℝ in (0 : ℝ)..1, (t ^ 2 - t + 1 / 6 : ℝ)) = 0 := by
    rw [intervalIntegral.integral_add (hp2.sub hp1) intervalIntegrable_const,
      intervalIntegral.integral_sub hp2 hp1]
    simp [integral_pow]; norm_num
  have hc4 : (∫ t : ℝ in (0 : ℝ)..1, -((1 - t) * (t ^ 2 - t + 1 / 6))) = 0 := by
    have h : (fun t : ℝ ↦ -((1 - t) * (t ^ 2 - t + 1 / 6))) =
        fun t ↦ t ^ 3 - 2 * t ^ 2 + (7 / 6 : ℝ) * t - 1 / 6 := by ext t; ring
    rw [h]
    have h2p2 : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
    have h7p1 : IntervalIntegrable (fun t : ℝ ↦ (7 / 6 : ℝ) * t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub ((hp3.sub h2p2).add h7p1) intervalIntegrable_const,
      intervalIntegral.integral_add (hp3.sub h2p2) h7p1,
      intervalIntegral.integral_sub hp3 h2p2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp [integral_pow]; norm_num
  rw [hc1, hc2, hc3, hc4, zero_smul, zero_smul, add_zero, add_zero, one_smul, neg_smul,
    sub_mul, one_mul, smul_mul_assoc, sub_eq_add_neg]

/-- Exact integral remainder identity for the $[2/2]$ Padé logarithm in any complete real normed
algebra with $\|1\| = 1$: for $\|Y\| < 1$,
$\mathrm{padeLog22Alg}(Y) - \mathrm{logOneSub}(Y) =
36 Y^5 (6 \cdot 1 - 6 Y + Y^2)^{-2} \int_0^1 (t^2 - t + 1/6)^2 (1 - t Y)^{-1}\,dt$. -/
theorem padeLog22Alg_sub_logOneSub_eq_integral {Y : A} (hY : ‖Y‖ < 1) :
    padeLog22Alg Y - logOneSub Y =
      (36 : ℝ) • (Y ^ 5 *
        (Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)) ^ 2 *
        ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)) := by
  have hY3 : ‖Y‖ < 3 - Real.sqrt 3 := by
    have hs : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  set D : A := (6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2
  set Dinv : A := Ring.inverse D
  set Q : A := (1 : A) - Y + (1 / 6 : ℝ) • Y ^ 2
  set Qinv : A := (6 : ℝ) • Dinv
  have hD_unit : IsUnit D := isUnit_padeLog22Denom hY3
  have hQ_eq : Q = (1 / 6 : ℝ) • D := by
    simp only [Q, D, smul_add, smul_sub, smul_smul]; norm_num
  have hQ_Qinv : Q * Qinv = 1 := by
    rw [hQ_eq, smul_mul_smul_comm]; norm_num; exact Ring.mul_inverse_cancel D hD_unit
  have hcont_R : ContinuousOn (fun t : ℝ ↦ Ring.inverse ((1 : A) - t • Y)) (Set.uIcc 0 1) :=
    continuousOn_inverse_one_sub_smul hY
  have hint_R : IntervalIntegrable (fun t : ℝ ↦ Ring.inverse ((1 : A) - t • Y)) volume 0 1 :=
    hcont_R.intervalIntegrable
  have hcont_poly : ContinuousOn
      (fun t : ℝ ↦ ((1 : A) - (1 - t) • Y) *
        (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2)) (Set.uIcc 0 1) := by
    refine Continuous.continuousOn ?_
    exact (continuous_const.sub ((continuous_const.sub continuous_id).smul continuous_const)).mul
      (continuous_const.add ((((continuous_id.pow 2).sub continuous_id).add continuous_const).smul
        continuous_const))
  have hint_poly : IntervalIntegrable
      (fun t : ℝ ↦ ((1 : A) - (1 - t) • Y) *
        (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2)) volume 0 1 :=
    hcont_poly.intervalIntegrable
  have hint_H : IntervalIntegrable
      (fun t : ℝ ↦ ((1 : A) - (1 - t) • Y) *
        (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) * Qinv ^ 2) volume 0 1 :=
    (hcont_poly.mul continuousOn_const).intervalIntegrable
  have hint_wt : IntervalIntegrable
      (fun t : ℝ ↦ ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)) volume 0 1 := by
    refine (ContinuousOn.smul ?_ hcont_R).intervalIntegrable
    exact (((continuous_id.pow 2).sub continuous_id).add continuous_const).pow 2 |>.continuousOn
  have hH_int :
      (∫ t in (0 : ℝ)..1,
        ((1 : A) - (1 - t) • Y) * (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) * Qinv ^ 2) =
      (3 : ℝ) • ((2 : ℝ) • (1 : A) - Y) * Dinv := by
    rw [intervalIntegral_mul_const_right (Qinv ^ 2) _ hint_poly, intervalIntegral_padeLog22_poly Y]
    change ((1 : A) - (1 / 2 : ℝ) • Y) * Q * Qinv ^ 2 = (3 : ℝ) • ((2 : ℝ) • (1 : A) - Y) * Dinv
    have hcancel : ((1 : A) - (1 / 2 : ℝ) • Y) * Q * Qinv ^ 2 =
        ((1 : A) - (1 / 2 : ℝ) • Y) * Qinv := by
      rw [pow_two, ← mul_assoc, mul_assoc ((1 : A) - (1 / 2 : ℝ) • Y) Q Qinv, hQ_Qinv, mul_one]
    rw [hcancel]
    have h1 : (1 : A) - (1 / 2 : ℝ) • Y = (1 / 2 : ℝ) • ((2 : ℝ) • (1 : A) - Y) := by
      rw [smul_sub, smul_smul]; norm_num
    rw [h1, show Qinv = (6 : ℝ) • Dinv from rfl, smul_mul_smul_comm, smul_mul_assoc]
    norm_num
  have hpade_eq : padeLog22Alg Y =
      -Y * ∫ t in (0 : ℝ)..1,
        ((1 : A) - (1 - t) • Y) * (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) * Qinv ^ 2 := by
    rw [hH_int, padeLog22Alg, neg_smul, neg_mul, smul_mul_assoc, neg_mul, smul_mul_assoc,
      mul_smul_comm, ← mul_assoc]
  have hcongr :
      (∫ t in (0 : ℝ)..1,
        (Ring.inverse ((1 : A) - t • Y) -
          ((1 : A) - (1 - t) • Y) * (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) * Qinv ^ 2)) =
      (∫ t in (0 : ℝ)..1,
        ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • (Y ^ 4 * Qinv ^ 2 * Ring.inverse ((1 : A) - t • Y))) :=
    intervalIntegral.integral_congr fun t ht ↦ padeLog22_integrand_identity hY ht
  have hrhs_pull :
      (∫ t in (0 : ℝ)..1,
        ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • (Y ^ 4 * Qinv ^ 2 * Ring.inverse ((1 : A) - t • Y))) =
      Y ^ 4 * Qinv ^ 2 *
        ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y) := by
    have hfun :
        (fun t : ℝ ↦
          ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • (Y ^ 4 * Qinv ^ 2 * Ring.inverse ((1 : A) - t • Y))) =
        fun t : ℝ ↦
          (Y ^ 4 * Qinv ^ 2) * (((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) •
            Ring.inverse ((1 : A) - t • Y)) := by
      ext t; rw [mul_smul_comm]
    rw [hfun, intervalIntegral_mul_const_left (Y ^ 4 * Qinv ^ 2) _ hint_wt]
  have hsub_int :
      (∫ t in (0 : ℝ)..1, Ring.inverse ((1 : A) - t • Y)) -
        (∫ t in (0 : ℝ)..1,
          ((1 : A) - (1 - t) • Y) * (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) * Qinv ^ 2) =
      Y ^ 4 * Qinv ^ 2 *
        ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y) := by
    rw [← intervalIntegral.integral_sub hint_R hint_H, hcongr, hrhs_pull]
  calc padeLog22Alg Y - logOneSub Y
      = (-Y * ∫ t in (0 : ℝ)..1,
            ((1 : A) - (1 - t) • Y) * (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) * Qinv ^ 2) -
          (-Y * ∫ t in (0 : ℝ)..1, Ring.inverse ((1 : A) - t • Y)) := by
        rw [hpade_eq, logOneSub_eq_neg_mul_integral hY]
    _ = Y * ((∫ t in (0 : ℝ)..1, Ring.inverse ((1 : A) - t • Y)) -
          (∫ t in (0 : ℝ)..1,
            ((1 : A) - (1 - t) • Y) * (Q + (t ^ 2 - t + 1 / 6 : ℝ) • Y ^ 2) * Qinv ^ 2)) := by
        rw [neg_mul, neg_mul, sub_neg_eq_add, mul_sub]; abel
    _ = Y * (Y ^ 4 * Qinv ^ 2 *
          ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)) := by
        rw [hsub_int]
    _ = (36 : ℝ) • (Y ^ 5 * Dinv ^ 2 *
          ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)) := by
        have hQinv2 : Qinv ^ 2 = (36 : ℝ) • Dinv ^ 2 := by
          simp only [Qinv, smul_pow]; norm_num
        rw [hQinv2, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc,
          ← pow_succ']

/-- The Kenney–Laub (1989) $[2/2]$ Padé logarithm error bound in any complete real normed algebra
with $\|1\| = 1$: for all $Y \in A$ with $\|Y\| < 1$,
$\|\mathrm{padeLog22Alg}(Y) - \mathrm{logOneSub}(Y)\| \le
\mathrm{padeLog22}(\|Y\|) - \log(1 - \|Y\|)$. -/
theorem norm_padeLog22Alg_sub_logOneSub_le {Y : A} (hY : ‖Y‖ < 1) :
    ‖padeLog22Alg Y - logOneSub Y‖ ≤ Real.padeLog22 ‖Y‖ - Real.log (1 - ‖Y‖) := by
  have hY3 : ‖Y‖ < 3 - Real.sqrt 3 := by
    have hs : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hY_nn : 0 ≤ ‖Y‖ := norm_nonneg Y
  have hY_abs : |‖Y‖| < 1 := by rwa [abs_of_nonneg hY_nn]
  have hreal_id := padeLog22Alg_sub_logOneSub_eq_integral (A := ℝ) (Y := ‖Y‖) (by
    rwa [Real.norm_eq_abs])
  rw [padeLog22Alg_real, logOneSub_real hY_abs] at hreal_id
  rw [padeLog22Alg_sub_logOneSub_eq_integral hY, hreal_id]
  have hD_bound : ‖Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)‖ ^ 2 ≤
      ((6 - 6 * ‖Y‖ + ‖Y‖ ^ 2)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_inverse_padeLog22Denom_le hY3) 2
  have hcont_norm : ContinuousOn
      (fun t : ℝ ↦ ‖((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)‖)
      (Set.uIcc 0 1) := by
    refine ContinuousOn.norm (ContinuousOn.smul ?_ (continuousOn_inverse_one_sub_smul hY))
    exact (((continuous_id.pow 2).sub continuous_id).add continuous_const).pow 2 |>.continuousOn
  have hcont_rhs : ContinuousOn
      (fun t : ℝ ↦ ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) * (1 - t * ‖Y‖)⁻¹) (Set.uIcc 0 1) := by
    refine ContinuousOn.mul
      ((((continuous_id.pow 2).sub continuous_id).add continuous_const).pow 2 |>.continuousOn) ?_
    refine ContinuousOn.inv₀
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hlt : t * ‖Y‖ < 1 := by
      calc t * ‖Y‖ ≤ 1 * ‖Y‖ := mul_le_mul_of_nonneg_right ht.2 hY_nn
        _ < 1 := by linarith
    linarith
  have hint_bound :
      ‖∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)‖ ≤
        ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) * (1 - t * ‖Y‖)⁻¹ := by
    calc ‖∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)‖
        ≤ ∫ t in (0 : ℝ)..1,
            ‖((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) * (1 - t * ‖Y‖)⁻¹ := by
          refine intervalIntegral.integral_mono_on zero_le_one hcont_norm.intervalIntegrable
            hcont_rhs.intervalIntegrable fun t ht ↦ ?_
          have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one]
          have hnt : ‖t • Y‖ < 1 := norm_smul_lt_one_of_mem_uIcc hY ht_u
          have hinv := NormedRing.norm_inverse_one_sub_le hnt
          rw [norm_one, sub_self, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hinv
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) * (1 - t * ‖Y‖)⁻¹ := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    have hlt : t * ‖Y‖ < 1 := by
      calc t * ‖Y‖ ≤ 1 * ‖Y‖ := mul_le_mul_of_nonneg_right ht.2 hY_nn
        _ < 1 := by linarith
    exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (by linarith))
  have hreal_rhs :
      (36 : ℝ) • (‖Y‖ ^ 5 * (Ring.inverse ((6 : ℝ) • (1 : ℝ) - (6 : ℝ) • ‖Y‖ + ‖Y‖ ^ 2)) ^ 2 *
        ∫ t in (0 : ℝ)..1,
          ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : ℝ) - t • ‖Y‖)) =
      36 * (‖Y‖ ^ 5 * ((6 - 6 * ‖Y‖ + ‖Y‖ ^ 2)⁻¹) ^ 2 *
        ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) * (1 - t * ‖Y‖)⁻¹) := by
    simp only [smul_eq_mul, Ring.inverse_eq_inv', mul_one]
  rw [hreal_rhs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ‖Y ^ 5 * (Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)) ^ 2 *
          ∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)‖
      ≤ ‖Y ^ 5 * (Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)) ^ 2‖ *
          ‖∫ t in (0 : ℝ)..1,
            ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) • Ring.inverse ((1 : A) - t • Y)‖ := norm_mul_le _ _
    _ ≤ (‖Y ^ 5‖ * ‖(Ring.inverse ((6 : ℝ) • (1 : A) - (6 : ℝ) • Y + Y ^ 2)) ^ 2‖) *
          (∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) * (1 - t * ‖Y‖)⁻¹) := by
        refine mul_le_mul (norm_mul_le _ _) hint_bound (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (‖Y‖ ^ 5 * ((6 - 6 * ‖Y‖ + ‖Y‖ ^ 2)⁻¹) ^ 2) *
          (∫ t in (0 : ℝ)..1, ((t ^ 2 - t + 1 / 6) ^ 2 : ℝ) * (1 - t * ‖Y‖)⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ hint_nonneg
        refine mul_le_mul (norm_pow_le' Y (by norm_num))
          ((norm_pow_le' _ (by norm_num)).trans hD_bound)
          (norm_nonneg _) (pow_nonneg hY_nn 5)

/-- Kenney–Laub $[2/2]$ Padé error bound at $Y = -2E$ whenever $2 \|E\| < 1$. -/
theorem norm_padeLog22Alg_neg_two_smul_sub_logOneSub_le {E : A} (hE : 2 * ‖E‖ < 1) :
    ‖padeLog22Alg (-(2 : ℝ) • E) - logOneSub (-(2 : ℝ) • E)‖ ≤
      Real.padeLog22 (2 * ‖E‖) - Real.log (1 - 2 * ‖E‖) := by
  have hnorm : ‖-(2 : ℝ) • E‖ = 2 * ‖E‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hY : ‖-(2 : ℝ) • E‖ < 1 := by rwa [hnorm]
  simpa only [hnorm] using norm_padeLog22Alg_sub_logOneSub_le hY

/-- Kenney–Laub $[2/2]$ Padé error bound for the Hencky strain approximant
`NormedRing.henckyPade22Alg E` against $\frac{1}{2}\log(1 + 2E)$ whenever $2 \|E\| < 1$. -/
theorem norm_henckyPade22Alg_sub_half_logOneSub_le {E : A} (hE : 2 * ‖E‖ < 1) :
    ‖henckyPade22Alg E - (1 / 2 : ℝ) • logOneSub (-(2 : ℝ) • E)‖ ≤
      (1 / 2 : ℝ) * (Real.padeLog22 (2 * ‖E‖) - Real.log (1 - 2 * ‖E‖)) := by
  rw [← half_smul_padeLog22Alg_neg_two_smul E, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left (norm_padeLog22Alg_neg_two_smul_sub_logOneSub_le hE)
    (by norm_num)

end BanachAlgebra

/-! ### 3. Fréchet derivative of `NormedRing.henckyPade22Alg` -/

section FrechetDerivative

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The explicit Fréchet derivative of `NormedRing.henckyPade22Alg` at $E \in A$, mapping an
increment $dE \in A$ to
$3(dE \cdot E + E \cdot dE + dE) B^{-1} -
  3(E^2 + E) B^{-1} (2(dE \cdot E + E \cdot dE) + 6 dE) B^{-1}$,
where $B = 2E^2 + 6E + 3 \cdot 1$. -/
noncomputable def henckyPade22FDeriv (E : A) : A →L[ℝ] A :=
  let Binv : A := Ring.inverse ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A))
  let sqDeriv : A →L[ℝ] A :=
    ContinuousLinearMap.mul ℝ A E + (ContinuousLinearMap.mul ℝ A).flip E
  let numDeriv : A →L[ℝ] A := (3 : ℝ) • (sqDeriv + ContinuousLinearMap.id ℝ A)
  let denDeriv : A →L[ℝ] A := (2 : ℝ) • sqDeriv + (6 : ℝ) • ContinuousLinearMap.id ℝ A
  ((ContinuousLinearMap.mul ℝ A).flip Binv).comp numDeriv -
    (ContinuousLinearMap.mulLeftRight ℝ A ((3 : ℝ) • (E ^ 2 + E) * Binv) Binv).comp denDeriv

/-- Pointwise evaluation formula for `NormedRing.henckyPade22FDeriv`. -/
@[simp, grind =]
theorem henckyPade22FDeriv_apply (E dE : A) :
    henckyPade22FDeriv E dE =
      (3 : ℝ) • (dE * E + E * dE + dE) *
        Ring.inverse ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A)) -
      (3 : ℝ) • (E ^ 2 + E) *
        Ring.inverse ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A)) *
        ((2 : ℝ) • (dE * E + E * dE) + (6 : ℝ) • dE) *
        Ring.inverse ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A)) := by
  simp only [henckyPade22FDeriv, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mulLeftRight_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply]
  congr 1
  · rw [add_comm (E * dE) (dE * E)]
  · rw [add_comm (E * dE) (dE * E)]

/-- Fréchet differentiability of `NormedRing.henckyPade22Alg` at any $E \in A$ in a complete real
normed algebra where the denominator $2E^2 + 6E + 3 \cdot 1$ is invertible. -/
theorem hasFDerivAt_henckyPade22Alg [CompleteSpace A] {E : A}
    (hB : IsUnit ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A))) :
    HasFDerivAt henckyPade22Alg (henckyPade22FDeriv E) E := by
  have hsq : HasFDerivAt (fun X : A ↦ X ^ 2)
      (ContinuousLinearMap.mul ℝ A E + (ContinuousLinearMap.mul ℝ A).flip E) E := by
    have hmul := (hasFDerivAt_id (𝕜 := ℝ) E).mul' (hasFDerivAt_id (𝕜 := ℝ) E)
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun X ↦ by simp [pow_two])
      |>.congr_fderiv ?_
    ext dE
    simp [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, smul_eq_mul]
  have hnum : HasFDerivAt (fun X : A ↦ (3 : ℝ) • (X ^ 2 + X))
      ((3 : ℝ) • ((ContinuousLinearMap.mul ℝ A E + (ContinuousLinearMap.mul ℝ A).flip E) +
        ContinuousLinearMap.id ℝ A)) E :=
    (hsq.add (hasFDerivAt_id (𝕜 := ℝ) E)).const_smul (3 : ℝ)
  have hden : HasFDerivAt (fun X : A ↦ (2 : ℝ) • X ^ 2 + (6 : ℝ) • X + (3 : ℝ) • (1 : A))
      ((2 : ℝ) • (ContinuousLinearMap.mul ℝ A E + (ContinuousLinearMap.mul ℝ A).flip E) +
        (6 : ℝ) • ContinuousLinearMap.id ℝ A) E :=
    ((hsq.const_smul (2 : ℝ)).add ((hasFDerivAt_id (𝕜 := ℝ) E).const_smul (6 : ℝ))).add_const
      ((3 : ℝ) • (1 : A))
  obtain ⟨u, hu⟩ := hB
  have hinv_u : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ A (↑u⁻¹ : A) (↑u⁻¹ : A))
      ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A)) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hinv_comp : HasFDerivAt
      (fun X : A ↦ Ring.inverse ((2 : ℝ) • X ^ 2 + (6 : ℝ) • X + (3 : ℝ) • (1 : A)))
      ((-ContinuousLinearMap.mulLeftRight ℝ A (↑u⁻¹ : A) (↑u⁻¹ : A)).comp
        ((2 : ℝ) • (ContinuousLinearMap.mul ℝ A E + (ContinuousLinearMap.mul ℝ A).flip E) +
          (6 : ℝ) • ContinuousLinearMap.id ℝ A)) E :=
    HasFDerivAt.comp (g := Ring.inverse) E hinv_u hden
  have hprod := hnum.mul' hinv_comp
  refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
  ext dE
  have hu_inv : Ring.inverse ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A)) = (↑u⁻¹ : A) := by
    rw [← hu, Ring.inverse_unit]
  simp only [henckyPade22FDeriv_apply, hu_inv, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, op_smul_eq_mul]
  rw [add_comm (E * dE) (dE * E), mul_neg, sub_eq_add_neg, add_comm, ← mul_assoc, ← mul_assoc]

/-- Invertibility of $2E^2 + 6E + 3 \cdot 1$ whenever $\|E\| < (3 - \sqrt{3}) / 2$ in a complete
real normed algebra. -/
theorem isUnit_henckyPade22Denom [CompleteSpace A] {E : A}
    (hE : ‖E‖ < (3 - Real.sqrt 3) / 2) :
    IsUnit ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A)) := by
  have hY : ‖-(2 : ℝ) • E‖ < 3 - Real.sqrt 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hu := isUnit_padeLog22Denom hY
  have hden : (6 : ℝ) • (1 : A) - (6 : ℝ) • (-(2 : ℝ) • E) + (-(2 : ℝ) • E) ^ 2 =
      (2 : ℝ) • ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A)) := by
    have hsq : (-(2 : ℝ) • E) ^ 2 = (4 : ℝ) • E ^ 2 := by
      rw [pow_two, smul_mul_smul_comm, pow_two]; norm_num
    rw [hsq, smul_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    norm_num
    abel
  rw [hden] at hu
  obtain ⟨v, hv⟩ := hu
  refine ⟨⟨(2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A), (2 : ℝ) • (↑v⁻¹ : A), ?_, ?_⟩, rfl⟩
  · have h1 : ((2 : ℝ) • ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A))) * (↑v⁻¹ : A) = 1 := by
      rw [← hv]; exact Units.mul_inv v
    rwa [smul_mul_assoc, ← mul_smul_comm] at h1
  · have h2 : (↑v⁻¹ : A) * ((2 : ℝ) • ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : A))) = 1 := by
      rw [← hv]; exact Units.inv_mul v
    rwa [mul_smul_comm, ← smul_mul_assoc] at h2

/-- Fréchet differentiability of `NormedRing.henckyPade22Alg` at any $E \in A$ with
$\|E\| < (3 - \sqrt{3}) / 2$ in a complete real normed algebra. -/
theorem hasFDerivAt_henckyPade22Alg_of_norm_lt [CompleteSpace A] {E : A}
    (hE : ‖E‖ < (3 - Real.sqrt 3) / 2) :
    HasFDerivAt henckyPade22Alg (henckyPade22FDeriv E) E :=
  hasFDerivAt_henckyPade22Alg (isUnit_henckyPade22Denom hE)

end FrechetDerivative

/-! ### 4. Sharpness and non-commutative operator-algebra witnesses -/

section Witnesses

/-- Sharpness of the Kenney–Laub $[2/2]$ Padé bound on $\mathbb{R}$: equality holds identically
for every $y \in [0, 1)$. -/
theorem norm_padeLog22Alg_sub_logOneSub_real_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ‖padeLog22Alg y - logOneSub y‖ = Real.padeLog22 ‖y‖ - Real.log (1 - ‖y‖) := by
  have hy_abs : |y| < 1 := by rwa [abs_of_nonneg hy0]
  rw [padeLog22Alg_real, logOneSub_real hy_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hy0, abs_of_nonneg (Real.sub_log_one_sub_nonneg hy0 hy1)]

/-- Non-commutative $3 \times 3$ operator-algebra instantiation of the Kenney–Laub $[2/2]$ Padé
Hencky strain error bound on bounded linear operators on $\mathbb{R}^3$. -/
theorem euclideanFinThree_henckyPade22_error_le
    (E : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hE : 2 * ‖E‖ < 1) :
    ‖henckyPade22Alg E - (1 / 2 : ℝ) • logOneSub (-(2 : ℝ) • E)‖ ≤
      (1 / 2 : ℝ) * (Real.padeLog22 (2 * ‖E‖) - Real.log (1 - 2 * ‖E‖)) :=
  norm_henckyPade22Alg_sub_half_logOneSub_le hE

/-- Non-commutative $3 \times 3$ operator-algebra instantiation of the Fréchet derivative of
`NormedRing.henckyPade22Alg` on bounded linear operators on $\mathbb{R}^3$. -/
theorem euclideanFinThree_hasFDerivAt_henckyPade22Alg
    (E : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hE : ‖E‖ < (3 - Real.sqrt 3) / 2) :
    HasFDerivAt henckyPade22Alg (henckyPade22FDeriv E) E :=
  hasFDerivAt_henckyPade22Alg_of_norm_lt hE

end Witnesses

end NormedRing
