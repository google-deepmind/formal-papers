module

public import PaperLib.InformationTheory.Divergence.Bregman.Generators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scalar and Discrete Density Power Divergences

This module formalizes the scalar and finite discrete density power divergences (DPD) introduced
by Basu, Harris, Hjort, and Jones (1998), connecting them to the scalar Bregman divergence
framework of `PaperLib.InformationTheory.Divergence.Bregman.Generators`:

1. **Scalar density power divergence (`PaperLib.InformationTheory.scalarDPD`)**:
   - for $\beta > 0$, $d_\beta(u, v) = v^{1 + \beta} - (1 + \beta^{-1}) u v^\beta +
     \beta^{-1} u^{1 + \beta}$, represented on $[0, \infty)^2$ as the scalar Bregman divergence
     of $\phi_\beta(x) = \beta^{-1} x^{1 + \beta}$;
   - at $\beta = 0$, $d_0(u, v) = B_{\mathrm{KL}}^{\mathbb{R}}(u, v) = u \log(u / v) - u + v$
     for $u \ge 0$ and $v > 0$, recovered as the right-hand limit $\lim_{\beta \downarrow 0}
     d_\beta(u, v)$;
   - at $\beta = 1$, $d_1(u, v) = (u - v)^2$ on $[0, \infty)^2$;
   - nonnegativity, strict definiteness ($d_\beta(u, v) = 0 \iff u = v$), joint continuity,
     partial derivative $\partial_v d_\beta(u, v) = -(1 + \beta) v^{\beta - 1}(u - v)$ for
     $v > 0$, unimodal monotonicity around $u > 0$, boundary lower bound for $0 < v \le u / 2$,
     and second-order quadratic approximation around $(a, a)$ for $a > 0$.
2. **Finite discrete density power divergence (`PaperLib.InformationTheory.discreteDPD`)**:
   - $d_\beta(p, q) = \sum_{j} d_\beta(p_j, q_j)$ on a finite index type $\iota$;
   - Kullback–Leibler simplex specialization at $\beta = 0$, squared Euclidean specialization at
     $\beta = 1$, nonnegativity, strict definiteness, right-hand continuity as $\beta \downarrow 0$,
     joint continuity on $[0, \infty)^\iota \times (0, \infty)^\iota$ ($\beta \ge 0$) and
     $[0, \infty)^\iota \times [0, \infty)^\iota$ ($\beta > 0$), and bivariate second-order
     quadratic Taylor approximation around $(q_0, q_0) \in (0, \infty)^\iota$.

## Main declarations

- `PaperLib.InformationTheory.scalarDPD`, `PaperLib.InformationTheory.scalarDPD_def`,
  `PaperLib.InformationTheory.scalarDPD_zero`, `PaperLib.InformationTheory.scalarDPD_of_pos`,
  `PaperLib.InformationTheory.scalarDPD_of_neg`,
  `PaperLib.InformationTheory.scalarDPD_zero_of_pos`,
  `PaperLib.InformationTheory.scalarDPD_eq_scalarBregmanDivReal_of_pos`,
  `PaperLib.InformationTheory.scalarDPD_one`, `PaperLib.InformationTheory.scalarDPD_self`,
  `PaperLib.InformationTheory.scalarDPD_nonneg`,
  `PaperLib.InformationTheory.scalarDPD_nonneg_of_pos`,
  `PaperLib.InformationTheory.scalarDPD_eq_zero_iff`,
  `PaperLib.InformationTheory.scalarDPD_eq_zero_iff_of_pos`,
  `PaperLib.InformationTheory.scalarDPD_pos_of_ne`,
  `PaperLib.InformationTheory.tendsto_scalarDPD_nhdsGT_zero`,
  `PaperLib.InformationTheory.continuousOn_scalarDPD`,
  `PaperLib.InformationTheory.continuousOn_scalarDPD_of_pos`.
- `PaperLib.InformationTheory.hasDerivAt_scalarDPD_right`,
  `PaperLib.InformationTheory.strictAntiOn_scalarDPD_Ioc`,
  `PaperLib.InformationTheory.strictMonoOn_scalarDPD_Ici`,
  `PaperLib.InformationTheory.scalarDPD_ge_of_le_half`,
  `PaperLib.InformationTheory.exists_quad_approx_scalarDPD`.
- `PaperLib.InformationTheory.discreteDPD`, `PaperLib.InformationTheory.discreteDPD_def`,
  `PaperLib.InformationTheory.discreteDPD_zero`, `PaperLib.InformationTheory.discreteDPD_of_pos`,
  `PaperLib.InformationTheory.discreteDPD_zero_of_pos`,
  `PaperLib.InformationTheory.discreteDPD_zero_eq_kl`,
  `PaperLib.InformationTheory.discreteDPD_one`, `PaperLib.InformationTheory.discreteDPD_self`,
  `PaperLib.InformationTheory.discreteDPD_nonneg`,
  `PaperLib.InformationTheory.discreteDPD_nonneg_of_pos`,
  `PaperLib.InformationTheory.discreteDPD_eq_zero_iff`,
  `PaperLib.InformationTheory.discreteDPD_eq_zero_iff_of_pos`,
  `PaperLib.InformationTheory.discreteDPD_pos_of_ne`,
  `PaperLib.InformationTheory.tendsto_discreteDPD_nhdsGT_zero`,
  `PaperLib.InformationTheory.continuousOn_discreteDPD`,
  `PaperLib.InformationTheory.continuousOn_discreteDPD_of_pos`,
  `PaperLib.InformationTheory.exists_quad_approx_discreteDPD`.

## References

- A. Basu, I. R. Harris, N. L. Hjort, and M. C. Jones, *Robust and efficient estimation by
  minimising a density power divergence*, Biometrika 85 (1998), 549–559,
  DOI: `10.1093/biomet/85.3.549`.
- A. Banerjee, X. Guo, and H. Wang, *On the optimality of conditional expectation as a Bregman
  predictor*, IEEE Trans. Inform. Theory 51 (2005), 2664–2669,
  DOI: `10.1109/tit.2005.850145`.
- A. Ghosh and A. Basu, *Robust estimation for independent non-homogeneous observations using
  density power divergence with applications to linear regression*, Electron. J. Stat. 7 (2013),
  2420–2456, DOI: `10.1214/13-ejs847`.
* Narayanaswamy Balakrishnan, María Jaenada, Leandro Pardo, *The restricted minimum density
  power divergence estimator for non-destructive one-shot device testing the under step-stress
  model with exponential lifetimes*, arXiv:2205.07103 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter PaperLib.InformationTheory Set
open scoped Topology

namespace PaperLib.InformationTheory

/-! ### Scalar Density Power Divergence -/

section ScalarDPD

/-- The scalar density power divergence $d_\beta(u, v)$ of Basu, Harris, Hjort, and Jones (1998):
at $\beta = 0$ it equals `scalarBregmanDivReal klGen u v` ($u \log(u / v) - u + v$ for
$u \ge 0, v > 0$); for $\beta > 0$ it equals
$v^{1 + \beta} - (1 + 1 / \beta) u v^\beta + (1 / \beta) u^{1 + \beta}$; and for $\beta < 0$ it
takes the default value $0$. -/
noncomputable def scalarDPD (β u v : ℝ) : ℝ :=
  if β = 0 then scalarBregmanDivReal klGen u v
  else if 0 < β then v ^ (1 + β) - (1 + 1 / β) * u * v ^ β + (1 / β) * u ^ (1 + β)
  else 0

/-- Definitional unfolding lemma for `scalarDPD`. -/
theorem scalarDPD_def (β u v : ℝ) :
    scalarDPD β u v =
      if β = 0 then scalarBregmanDivReal klGen u v
      else if 0 < β then v ^ (1 + β) - (1 + 1 / β) * u * v ^ β + (1 / β) * u ^ (1 + β)
      else 0 := by
  rfl

@[simp, grind =]
theorem scalarDPD_zero (u v : ℝ) : scalarDPD 0 u v = scalarBregmanDivReal klGen u v := by
  simp [scalarDPD]

/-- Closed-form expression for `scalarDPD β u v` when $\beta > 0$. -/
theorem scalarDPD_of_pos {β : ℝ} (hβ : 0 < β) (u v : ℝ) :
    scalarDPD β u v = v ^ (1 + β) - (1 + 1 / β) * u * v ^ β + (1 / β) * u ^ (1 + β) := by
  simp [scalarDPD, hβ.ne', hβ]

/-- Outside the statistical parameter domain ($\beta < 0$), `scalarDPD β u v` equals $0$. -/
theorem scalarDPD_of_neg {β : ℝ} (hβ : β < 0) (u v : ℝ) : scalarDPD β u v = 0 := by
  simp [scalarDPD, hβ.ne, not_lt.mpr hβ.le]

/-- At $\beta = 0$, for $u \ge 0$ and $v > 0$, `scalarDPD 0 u v` equals the extended
Kullback–Leibler integrand $u \log(u / v) - u + v$. -/
theorem scalarDPD_zero_of_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    scalarDPD 0 u v = u * Real.log (u / v) - u + v := by
  rw [scalarDPD_zero, scalarBregmanDivReal_klGen_of_pos hu hv]

private lemma isStrictBregmanGenerator_dpdGen {β : ℝ} (hβ : 0 < β) :
    IsStrictBregmanGenerator (fun x : ℝ ↦ (1 / β) * x ^ (1 + β)) :=
  (isStrictBregmanGenerator_rpow (by linarith : 1 < 1 + β)).const_mul (one_div_pos.mpr hβ)

private lemma hasDerivAt_dpdGen {β : ℝ} (hβ : 0 < β) (v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / β) * x ^ (1 + β)) ((1 + 1 / β) * v ^ β) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 + β)) ((1 + β) * v ^ ((1 + β) - 1)) v :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 / β) * x ^ (1 + β))
      ((1 / β) * ((1 + β) * v ^ ((1 + β) - 1))) v :=
    h1.const_mul (1 / β)
  have hval : (1 / β) * ((1 + β) * v ^ ((1 + β) - 1)) = (1 + 1 / β) * v ^ β := by
    have hexp : (1 + β) - 1 = β := by ring
    rw [hexp]
    field_simp [hβ.ne']
    ring
  rwa [hval] at h2

private lemma differentiableWithinAt_zero_dpdGen {β : ℝ} (hβ : 0 < β) :
    DifferentiableWithinAt ℝ (fun x : ℝ ↦ (1 / β) * x ^ (1 + β)) (Ioi 0) 0 :=
  (hasDerivAt_dpdGen hβ 0).differentiableAt.differentiableWithinAt

/-- For $\beta > 0$ and $u, v \ge 0$, `scalarDPD β u v` equals the real scalar Bregman divergence
generated by $x \mapsto (1 / \beta) x^{1 + \beta}$. -/
theorem scalarDPD_eq_scalarBregmanDivReal_of_pos {β u v : ℝ}
    (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    scalarDPD β u v = scalarBregmanDivReal (fun x ↦ (1 / β) * x ^ (1 + β)) u v := by
  rw [scalarDPD_of_pos hβ]
  rcases lt_or_eq_of_le hv with hvpos | rfl
  · rw [scalarBregmanDivReal_of_pos _ u hvpos, (hasDerivAt_dpdGen hβ v).deriv]
    have hvpow : v ^ (1 + β) = v ^ β * v := by
      rw [add_comm, Real.rpow_add_one hvpos.ne']
    rw [hvpow]
    ring
  · rcases eq_or_lt_of_le hu with rfl | hupos
    · rw [scalarBregmanDivReal_zero_zero, Real.zero_rpow (by linarith : 1 + β ≠ 0),
        Real.zero_rpow hβ.ne']
      ring
    · rw [scalarBregmanDivReal_zero_right _ hupos.ne']
      have hd0 : derivWithin (fun x : ℝ ↦ (1 / β) * x ^ (1 + β)) (Ioi 0) 0 = 0 := by
        have h := (hasDerivAt_dpdGen hβ 0).hasDerivWithinAt (s := Ioi 0)
        rw [Real.zero_rpow hβ.ne', mul_zero] at h
        exact h.derivWithin (uniqueDiffWithinAt_Ioi 0)
      rw [hd0, Real.zero_rpow (by linarith : 1 + β ≠ 0), Real.zero_rpow hβ.ne']
      ring

/-- At $\beta = 1$, for $u, v \ge 0$, `scalarDPD 1 u v` equals $(u - v)^2$. -/
theorem scalarDPD_one {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    scalarDPD 1 u v = (u - v) ^ 2 := by
  rw [scalarDPD_eq_scalarBregmanDivReal_of_pos zero_lt_one hu hv]
  have hfun : (fun x : ℝ ↦ (1 / (1 : ℝ)) * x ^ ((1 : ℝ) + 1)) = (fun x : ℝ ↦ x ^ 2) := by
    ext x
    norm_num [Real.rpow_two]
  rw [hfun, scalarBregmanDivReal_sq u hv]

/-- Reflexivity: `scalarDPD β u u = 0` for all $\beta \ge 0$ and $u \ge 0$. -/
theorem scalarDPD_self {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) : scalarDPD β u u = 0 := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · rw [scalarDPD_zero, scalarBregmanDivReal_self klGen hu]
  · rw [scalarDPD_eq_scalarBregmanDivReal_of_pos hβpos hu hu,
      scalarBregmanDivReal_self _ hu]

/-- Nonnegativity of `scalarDPD β u v` on $[0, \infty)^2$ when $\beta > 0$. -/
theorem scalarDPD_nonneg_of_pos {β u v : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ scalarDPD β u v := by
  rw [scalarDPD_eq_scalarBregmanDivReal_of_pos hβ hu hv]
  exact scalarBregmanDivReal_nonneg (isStrictBregmanGenerator_dpdGen hβ).isBregmanGenerator
    hu hv (Or.inr (Or.inr (differentiableWithinAt_zero_dpdGen hβ)))

/-- Nonnegativity of `scalarDPD β u v` for $\beta \ge 0$, $u \ge 0$, and $v > 0$. -/
theorem scalarDPD_nonneg {β u v : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ scalarDPD β u v := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · rw [scalarDPD_zero]
    exact scalarBregmanDivReal_nonneg isStrictBregmanGenerator_klGen.isBregmanGenerator
      hu hv.le (Or.inl hv)
  · exact scalarDPD_nonneg_of_pos hβpos hu hv.le

/-- Zero characterization of `scalarDPD β u v` on $[0, \infty)^2$ when $\beta > 0$:
$d_\beta(u, v) = 0 \iff u = v$. -/
theorem scalarDPD_eq_zero_iff_of_pos {β u v : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    scalarDPD β u v = 0 ↔ u = v := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_contra hne
    have hpos : 0 < scalarDPD β u v := by
      rw [scalarDPD_eq_scalarBregmanDivReal_of_pos hβ hu hv]
      exact scalarBregmanDivReal_pos_of_ne (isStrictBregmanGenerator_dpdGen hβ) hu hv hne
        (Or.inr (differentiableWithinAt_zero_dpdGen hβ))
    linarith
  · rintro rfl
    exact scalarDPD_self hβ.le hu

/-- Zero characterization of `scalarDPD β u v` for $\beta \ge 0$, $u \ge 0$, and $v > 0$:
$d_\beta(u, v) = 0 \iff u = v$. -/
theorem scalarDPD_eq_zero_iff {β u v : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (hv : 0 < v) :
    scalarDPD β u v = 0 ↔ u = v := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · refine ⟨fun h0 ↦ ?_, ?_⟩
    · by_contra hne
      have hpos : 0 < scalarBregmanDivReal klGen u v :=
        scalarBregmanDivReal_pos_of_ne isStrictBregmanGenerator_klGen hu hv.le hne (Or.inl hv)
      rw [scalarDPD_zero] at h0
      linarith
    · rintro rfl
      exact scalarDPD_self le_rfl hu
  · exact scalarDPD_eq_zero_iff_of_pos hβpos hu hv.le

/-- Strict positivity of `scalarDPD β u v` for distinct $u \ge 0$ and $v > 0$ when $\beta \ge 0$. -/
theorem scalarDPD_pos_of_ne {β u v : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (hv : 0 < v) (huv : u ≠ v) :
    0 < scalarDPD β u v :=
  lt_of_le_of_ne (scalarDPD_nonneg hβ hu hv) fun h ↦
    huv ((scalarDPD_eq_zero_iff hβ hu hv).mp h.symm)

private lemma tendsto_rpow_sub_one_div_nhdsGT_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun β : ℝ ↦ (x ^ β - 1) / β) (𝓝[>] 0) (𝓝 (Real.log x)) := by
  have hd_exp : HasDerivAt (fun β : ℝ ↦ Real.exp (Real.log x * β))
      (Real.exp (Real.log x * 0) * (Real.log x * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log x)).exp
  have hd : HasDerivAt (fun β : ℝ ↦ x ^ β) (Real.log x) 0 := by
    have hval : Real.exp (Real.log x * 0) * (Real.log x * 1) = Real.log x := by simp
    rw [hval] at hd_exp
    exact hd_exp.congr_of_eventuallyEq (Eventually.of_forall fun β ↦ Real.rpow_def_of_pos hx β)
  have hslope := hd.hasDerivWithinAt (s := Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β _
  simp [slope_def_field]

/-- Right-hand continuity of `scalarDPD β u v` at $\beta = 0$: for $u \ge 0$ and $v > 0$,
$\lim_{\beta \downarrow 0} d_\beta(u, v) = d_0(u, v)$. -/
theorem tendsto_scalarDPD_nhdsGT_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    Tendsto (fun β ↦ scalarDPD β u v) (𝓝[>] 0) (𝓝 (scalarDPD 0 u v)) := by
  rw [scalarDPD_zero_of_pos hu hv]
  have hv1 : Tendsto (fun β : ℝ ↦ v ^ (1 + β)) (𝓝[>] 0) (𝓝 v) := by
    have hcont : Continuous (fun β : ℝ ↦ v ^ (1 + β)) :=
      (Real.continuous_const_rpow hv.ne').comp (continuous_const.add continuous_id)
    have hAt : ContinuousAt (fun β : ℝ ↦ v ^ (1 + β)) 0 := hcont.continuousAt
    have hval : v ^ (1 + (0 : ℝ)) = v := by simp
    rw [ContinuousAt, hval] at hAt
    exact hAt.mono_left nhdsWithin_le_nhds
  rcases eq_or_lt_of_le hu with rfl | hupos
  · have heq : (fun β : ℝ ↦ scalarDPD β 0 v) =ᶠ[𝓝[>] 0] (fun β : ℝ ↦ v ^ (1 + β)) := by
      filter_upwards [self_mem_nhdsWithin] with β hβ
      simp only [mem_Ioi] at hβ
      rw [scalarDPD_of_pos hβ, Real.zero_rpow (by linarith : 1 + β ≠ 0)]
      ring
    have hgoal : (0 : ℝ) * Real.log (0 / v) - 0 + v = v := by ring
    rw [hgoal]
    exact hv1.congr' heq.symm
  · have hv0 : Tendsto (fun β : ℝ ↦ u * v ^ β) (𝓝[>] 0) (𝓝 u) := by
      have hcont : Continuous (fun β : ℝ ↦ u * v ^ β) :=
        continuous_const.mul (Real.continuous_const_rpow hv.ne')
      have hAt : ContinuousAt (fun β : ℝ ↦ u * v ^ β) 0 := hcont.continuousAt
      rw [ContinuousAt, Real.rpow_zero, mul_one] at hAt
      exact hAt.mono_left nhdsWithin_le_nhds
    have hcomb : Tendsto
        (fun β : ℝ ↦ v ^ (1 + β) - u * v ^ β +
          u * ((u ^ β - 1) / β - (v ^ β - 1) / β))
        (𝓝[>] 0) (𝓝 (v - u + u * (Real.log u - Real.log v))) :=
      (hv1.sub hv0).add ((tendsto_rpow_sub_one_div_nhdsGT_zero hupos).sub
        (tendsto_rpow_sub_one_div_nhdsGT_zero hv) |>.const_mul u)
    have hlim_eq : v - u + u * (Real.log u - Real.log v) = u * Real.log (u / v) - u + v := by
      rw [Real.log_div hupos.ne' hv.ne']
      ring
    rw [← hlim_eq]
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    simp only [mem_Ioi] at hβ
    rw [scalarDPD_of_pos hβ, Real.rpow_add hupos, Real.rpow_one]
    field_simp [hβ.ne']
    ring

/-- Joint continuity of `scalarDPD β` on $[0, \infty) \times [0, \infty)$ for $\beta > 0$. -/
theorem continuousOn_scalarDPD_of_pos {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun uv : ℝ × ℝ ↦ scalarDPD β uv.1 uv.2) (Ici 0 ×ˢ Ici 0) := by
  have hcont : Continuous (fun uv : ℝ × ℝ ↦
      uv.2 ^ (1 + β) - (1 + 1 / β) * uv.1 * uv.2 ^ β + (1 / β) * uv.1 ^ (1 + β)) :=
    ((continuous_snd.rpow_const fun _ ↦ Or.inr (by linarith)).sub
      ((continuous_const.mul continuous_fst).mul
        (continuous_snd.rpow_const fun _ ↦ Or.inr hβ.le))).add
      (continuous_const.mul (continuous_fst.rpow_const fun _ ↦ Or.inr (by linarith)))
  exact hcont.continuousOn.congr fun uv _ ↦ scalarDPD_of_pos hβ uv.1 uv.2

/-- Joint continuity of `scalarDPD β` on $[0, \infty) \times (0, \infty)$ for $\beta \ge 0$. -/
theorem continuousOn_scalarDPD {β : ℝ} (hβ : 0 ≤ β) :
    ContinuousOn (fun uv : ℝ × ℝ ↦ scalarDPD β uv.1 uv.2) (Ici 0 ×ˢ Ioi 0) := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · have hlog : ContinuousOn (fun uv : ℝ × ℝ ↦ Real.log uv.2) (Ici 0 ×ˢ Ioi 0) :=
      Real.continuousOn_log.comp continuous_snd.continuousOn fun uv huv ↦ ne_of_gt huv.2
    have hbase : ContinuousOn
        (fun uv : ℝ × ℝ ↦ uv.1 * Real.log uv.1 - uv.1 * Real.log uv.2 - uv.1 + uv.2)
        (Ici 0 ×ˢ Ioi 0) :=
      ((((Real.continuous_mul_log.comp continuous_fst).continuousOn.sub
        (continuous_fst.continuousOn.mul hlog)).sub continuous_fst.continuousOn).add
        continuous_snd.continuousOn)
    refine hbase.congr fun uv huv ↦ ?_
    dsimp only
    rw [scalarDPD_zero_of_pos huv.1 huv.2]
    rcases eq_or_lt_of_le huv.1 with hu0 | hupos
    · have h0 : uv.1 = 0 := hu0.symm
      rw [h0]
      ring
    · rw [Real.log_div hupos.ne' huv.2.ne']
      ring
  · exact (continuousOn_scalarDPD_of_pos hβpos).mono (prod_mono le_rfl Ioi_subset_Ici_self)

end ScalarDPD

/-! ### Derivatives, Unimodal Monotonicity, Boundary Coercivity, and Scalar Quadratic Expansion -/

section ScalarCalculus

/-- Partial derivative of `scalarDPD β u y` in the model argument $y$ at $v > 0$:
for $\beta \ge 0$, $u \ge 0$, and $v > 0$,
$\partial_v d_\beta(u, v) = -(1 + \beta) v^{\beta - 1}(u - v)$. -/
theorem hasDerivAt_scalarDPD_right {β u v : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (hv : 0 < v) :
    HasDerivAt (fun y ↦ scalarDPD β u y) (-(1 + β) * v ^ (β - 1) * (u - v)) v := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · have h1 : HasDerivAt (fun y : ℝ ↦ u * Real.log u - u * Real.log y)
        (0 - u * v⁻¹) v :=
      (hasDerivAt_const v (u * Real.log u)).sub ((Real.hasDerivAt_log hv.ne').const_mul u)
    have h2 : HasDerivAt (fun y : ℝ ↦ u * Real.log u - u * Real.log y - u)
        (0 - u * v⁻¹ - 0) v :=
      h1.sub (hasDerivAt_const v u)
    have h3 : HasDerivAt (fun y : ℝ ↦ u * Real.log u - u * Real.log y - u + y)
        (0 - u * v⁻¹ - 0 + 1) v :=
      h2.add (hasDerivAt_id v)
    have hval : 0 - u * v⁻¹ - 0 + 1 = -(1 + (0 : ℝ)) * v ^ ((0 : ℝ) - 1) * (u - v) := by
      have hpow : v ^ ((0 : ℝ) - 1) = v⁻¹ := by
        norm_num [Real.rpow_neg_one]
      rw [hpow]
      field_simp [hv.ne']
      ring
    rw [hval] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv] with y hy
    rw [scalarDPD_zero_of_pos hu hy]
    rcases eq_or_lt_of_le hu with rfl | hupos
    · ring
    · rw [Real.log_div hupos.ne' hy.ne']
      ring
  · have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (1 + β)) ((1 + β) * v ^ ((1 + β) - 1)) v :=
      Real.hasDerivAt_rpow_const (Or.inl hv.ne')
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 + 1 / β) * u * y ^ β)
        ((1 + 1 / β) * u * (β * v ^ (β - 1))) v :=
      (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).const_mul ((1 + 1 / β) * u)
    have h12 : HasDerivAt (fun y : ℝ ↦ y ^ (1 + β) - (1 + 1 / β) * u * y ^ β)
        ((1 + β) * v ^ ((1 + β) - 1) - (1 + 1 / β) * u * (β * v ^ (β - 1))) v :=
      h1.sub h2
    have h3 : HasDerivAt
        (fun y : ℝ ↦ y ^ (1 + β) - (1 + 1 / β) * u * y ^ β + (1 / β) * u ^ (1 + β))
        ((1 + β) * v ^ ((1 + β) - 1) - (1 + 1 / β) * u * (β * v ^ (β - 1)) + 0) v :=
      h12.add (hasDerivAt_const v ((1 / β) * u ^ (1 + β)))
    have hval : (1 + β) * v ^ ((1 + β) - 1) - (1 + 1 / β) * u * (β * v ^ (β - 1)) + 0 =
        -(1 + β) * v ^ (β - 1) * (u - v) := by
      have hexp : (1 + β) - 1 = β := by ring
      have hvpow : v ^ β = v ^ (β - 1) * v := by
        have hβ1 : β = (β - 1) + 1 := by ring
        conv_lhs => rw [hβ1]
        exact Real.rpow_add_one hv.ne' (β - 1)
      rw [hexp, hvpow]
      field_simp [hβpos.ne']
      ring
    rw [hval] at h3
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ scalarDPD_of_pos hβpos u y)

/-- For $\beta \ge 0$ and $u > 0$, `y ↦ scalarDPD β u y` is strictly decreasing on $(0, u]$. -/
theorem strictAntiOn_scalarDPD_Ioc {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 < u) :
    StrictAntiOn (fun y ↦ scalarDPD β u y) (Ioc 0 u) := by
  have hcont : ContinuousOn (fun y ↦ scalarDPD β u y) (Ioc 0 u) := fun y hy ↦
    (hasDerivAt_scalarDPD_right hβ hu.le hy.1).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 u) hcont fun y hy ↦ ?_
  rw [interior_Ioc] at hy
  rw [(hasDerivAt_scalarDPD_right hβ hu.le hy.1).deriv]
  have h1 : 0 < (1 + β) * y ^ (β - 1) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos hy.1 (β - 1))
  have h2 : 0 < u - y := sub_pos.mpr hy.2
  nlinarith

/-- For $\beta \ge 0$ and $u > 0$, `y ↦ scalarDPD β u y` is strictly increasing on $[u, \infty)$. -/
theorem strictMonoOn_scalarDPD_Ici {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 < u) :
    StrictMonoOn (fun y ↦ scalarDPD β u y) (Ici u) := by
  have hcont : ContinuousOn (fun y ↦ scalarDPD β u y) (Ici u) := fun y hy ↦
    (hasDerivAt_scalarDPD_right hβ hu.le (hu.trans_le hy)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici u) hcont fun y hy ↦ ?_
  rw [interior_Ici] at hy
  have hypos : 0 < y := hu.trans hy
  rw [(hasDerivAt_scalarDPD_right hβ hu.le hypos).deriv]
  have h1 : 0 < (1 + β) * y ^ (β - 1) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos hypos (β - 1))
  have h2 : u - y < 0 := sub_neg.mpr hy
  nlinarith

/-- Quantitative positive lower bound for `scalarDPD β u v` near $v = 0$: whenever $\beta \ge 0$,
$u > 0$, and $0 < v \le u / 2$, one has $d_\beta(u, u / 2) \le d_\beta(u, v)$ and
$0 < d_\beta(u, u / 2)$. -/
theorem scalarDPD_ge_of_le_half {β u v : ℝ} (hβ : 0 ≤ β) (hu : 0 < u) (hv₀ : 0 < v)
    (hv : v ≤ u / 2) :
    scalarDPD β u (u / 2) ≤ scalarDPD β u v ∧ 0 < scalarDPD β u (u / 2) := by
  refine ⟨?_, scalarDPD_pos_of_ne hβ hu.le (half_pos hu) (by linarith)⟩
  exact (strictAntiOn_scalarDPD_Ioc hβ hu).antitoneOn
    ⟨hv₀, hv.trans (by linarith)⟩ ⟨half_pos hu, by linarith⟩ hv

private noncomputable def dpdGenAux (τ x : ℝ) : ℝ :=
  if τ = 0 then klGen x else (1 / τ) * x ^ (1 + τ)

private noncomputable def dpdGenDerivAux (τ x : ℝ) : ℝ :=
  if τ = 0 then Real.log x else (1 + 1 / τ) * x ^ τ

private lemma scalarDPD_eq_bregman_aux {τ u v : ℝ} (hτ : 0 ≤ τ) (hu : 0 < u) (hv : 0 < v) :
    scalarDPD τ u v = dpdGenAux τ u - dpdGenAux τ v - dpdGenDerivAux τ v * (u - v) := by
  rcases eq_or_lt_of_le hτ with rfl | hτpos
  · simp only [dpdGenAux, dpdGenDerivAux, ↓reduceIte, scalarDPD_zero]
    rw [scalarBregmanDivReal_of_pos klGen u hv, deriv_klGen_of_pos hv]
  · simp only [dpdGenAux, dpdGenDerivAux, hτpos.ne', ↓reduceIte]
    rw [scalarDPD_eq_scalarBregmanDivReal_of_pos hτpos hu.le hv.le,
      scalarBregmanDivReal_of_pos _ u hv, (hasDerivAt_dpdGen hτpos v).deriv]

private lemma hasDerivAt_dpdGenAux {τ x : ℝ} (hτ : 0 ≤ τ) (hx : 0 < x) :
    HasDerivAt (dpdGenAux τ) (dpdGenDerivAux τ x) x := by
  rcases eq_or_lt_of_le hτ with rfl | hτpos
  · have h := hasDerivAt_klGen hx
    have hfun : dpdGenAux 0 = klGen := by ext y; simp [dpdGenAux]
    rw [hfun]
    simpa [dpdGenDerivAux] using h
  · have h := hasDerivAt_dpdGen hτpos x
    have hfun : dpdGenAux τ = fun y : ℝ ↦ (1 / τ) * y ^ (1 + τ) := by
      ext y; simp [dpdGenAux, hτpos.ne']
    have hval : dpdGenDerivAux τ x = (1 + 1 / τ) * x ^ τ := by
      simp [dpdGenDerivAux, hτpos.ne']
    rw [hfun, hval]
    exact h

private lemma hasDerivAt_dpdGenDerivAux {τ x : ℝ} (hτ : 0 ≤ τ) (hx : 0 < x) :
    HasDerivAt (dpdGenDerivAux τ) ((1 + τ) * x ^ (τ - 1)) x := by
  rcases eq_or_lt_of_le hτ with rfl | hτpos
  · have h := Real.hasDerivAt_log hx.ne'
    have hfun : dpdGenDerivAux 0 = Real.log := by ext y; simp [dpdGenDerivAux]
    have hval : (1 + (0 : ℝ)) * x ^ ((0 : ℝ) - 1) = x⁻¹ := by
      norm_num [Real.rpow_neg_one]
    rw [hfun, hval]
    exact h
  · have h : HasDerivAt (fun y : ℝ ↦ (1 + 1 / τ) * y ^ τ)
        ((1 + 1 / τ) * (τ * x ^ (τ - 1))) x :=
      (Real.hasDerivAt_rpow_const (x := x) (p := τ) (Or.inl hx.ne')).const_mul (1 + 1 / τ)
    have hfun : dpdGenDerivAux τ = fun y : ℝ ↦ (1 + 1 / τ) * y ^ τ := by
      ext y; simp [dpdGenDerivAux, hτpos.ne']
    have hval : (1 + 1 / τ) * (τ * x ^ (τ - 1)) = (1 + τ) * x ^ (τ - 1) := by
      field_simp [hτpos.ne']
      ring
    rw [hfun, ← hval]
    exact h

/-- Scalar bivariate second-order quadratic approximation for `scalarDPD` around $(a, a)$ with
$a > 0$: for $\tau \ge 0$ and $\varepsilon > 0$, there exists $\delta > 0$ such that
$|u - a| < \delta$ and $|v - a| < \delta$ imply
$|d_\tau(u, v) - \frac{1 + \tau}{2} a^{\tau - 1} (u - v)^2| \le
\varepsilon ((u - a)^2 + (v - a)^2)$. -/
theorem exists_quad_approx_scalarDPD {τ a : ℝ} (hτ : 0 ≤ τ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, |u - a| < δ → |v - a| < δ →
      |scalarDPD τ u v - ((1 + τ) / 2) * a ^ (τ - 1) * (u - v) ^ 2| ≤
        ε * ((u - a) ^ 2 + (v - a) ^ 2) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (1 + τ) * x ^ (τ - 1)) a :=
    continuousAt_const.mul (Real.continuousAt_rpow_const a (τ - 1) (Or.inl ha.ne'))
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ₀, hδ₀, hclose⟩ := hcont (ε / 2) (half_pos hε)
  refine ⟨min (a / 2) δ₀, lt_min (half_pos ha) hδ₀, fun u v hu hv ↦ ?_⟩
  have hua : |u - a| < a / 2 := hu.trans_le (min_le_left _ _)
  have hva : |v - a| < a / 2 := hv.trans_le (min_le_left _ _)
  have hupos : 0 < u := by linarith [(abs_lt.mp hua).1]
  have hvpos : 0 < v := by linarith [(abs_lt.mp hva).1]
  let g : ℝ → ℝ := fun x ↦
    dpdGenAux τ x - dpdGenAux τ v - dpdGenDerivAux τ v * (x - v) -
      ((1 + τ) / 2) * a ^ (τ - 1) * (x - v) ^ 2
  let g' : ℝ → ℝ := fun x ↦
    dpdGenDerivAux τ x - dpdGenDerivAux τ v - (1 + τ) * a ^ (τ - 1) * (x - v)
  have hseg_sub : uIcc v u ⊆ Ioo (a - min (a / 2) δ₀) (a + min (a / 2) δ₀) := by
    intro x hx
    rw [mem_uIcc] at hx
    rw [mem_Ioo]
    rcases hx with ⟨hvx, hxu⟩ | ⟨hux, hxv⟩
    · exact ⟨by linarith [(abs_lt.mp hv).1], by linarith [(abs_lt.mp hu).2]⟩
    · exact ⟨by linarith [(abs_lt.mp hu).1], by linarith [(abs_lt.mp hv).2]⟩
  have hseg_pos : ∀ x ∈ uIcc v u, 0 < x := by
    intro x hx
    have hx' := hseg_sub hx
    have hmin_le : min (a / 2) δ₀ ≤ a / 2 := min_le_left _ _
    linarith [hx'.1]
  have hseg_close : ∀ x ∈ uIcc v u,
      ‖(1 + τ) * x ^ (τ - 1) - (1 + τ) * a ^ (τ - 1)‖ ≤ ε / 2 := by
    intro x hx
    have hx' := hseg_sub hx
    have hxδ₀ : dist x a < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have hmin_le : min (a / 2) δ₀ ≤ δ₀ := min_le_right _ _
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hclose hxδ₀).le
  have hg'_deriv : ∀ x ∈ uIcc v u,
      HasDerivWithinAt g' ((1 + τ) * x ^ (τ - 1) - (1 + τ) * a ^ (τ - 1)) (uIcc v u) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ dpdGenDerivAux τ y - dpdGenDerivAux τ v)
        ((1 + τ) * x ^ (τ - 1) - 0) x :=
      (hasDerivAt_dpdGenDerivAux hτ (hseg_pos x hx)).sub
        (hasDerivAt_const x (dpdGenDerivAux τ v))
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 + τ) * a ^ (τ - 1) * (y - v))
        ((1 + τ) * a ^ (τ - 1) * (1 - 0)) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x v)).const_mul ((1 + τ) * a ^ (τ - 1))
    have h3 : HasDerivAt g'
        (((1 + τ) * x ^ (τ - 1) - 0) - (1 + τ) * a ^ (τ - 1) * (1 - 0)) x :=
      h1.sub h2
    have hval : ((1 + τ) * x ^ (τ - 1) - 0) - (1 + τ) * a ^ (τ - 1) * (1 - 0) =
        (1 + τ) * x ^ (τ - 1) - (1 + τ) * a ^ (τ - 1) := by ring
    rw [hval] at h3
    exact h3.hasDerivWithinAt
  have hg'_bound : ∀ y ∈ uIcc v u, ‖g' y‖ ≤ (ε / 2) * ‖u - v‖ := by
    intro y hy
    have hmvt := (convex_uIcc v u).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg'_deriv hseg_close left_mem_uIcc hy
    have hg'v : g' v = 0 := by simp [g']
    rw [hg'v, sub_zero] at hmvt
    have hy_le : ‖y - v‖ ≤ ‖u - v‖ := by
      simp only [Real.norm_eq_abs]
      rcases mem_uIcc.mp hy with ⟨hvy, hyu⟩ | ⟨huy, hyv⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hvy), abs_of_nonneg (sub_nonneg.mpr (hvy.trans hyu))]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hyv), abs_of_nonpos (sub_nonpos.mpr (huy.trans hyv))]
        linarith
    exact hmvt.trans (mul_le_mul_of_nonneg_left hy_le (half_pos hε).le)
  have hg_deriv : ∀ y ∈ uIcc v u, HasDerivWithinAt g (g' y) (uIcc v u) y := by
    intro y hy
    have h1 : HasDerivAt (fun x : ℝ ↦ dpdGenAux τ x - dpdGenAux τ v)
        (dpdGenDerivAux τ y - 0) y :=
      (hasDerivAt_dpdGenAux hτ (hseg_pos y hy)).sub (hasDerivAt_const y (dpdGenAux τ v))
    have h2 : HasDerivAt (fun x : ℝ ↦ dpdGenDerivAux τ v * (x - v))
        (dpdGenDerivAux τ v * (1 - 0)) y :=
      ((hasDerivAt_id y).sub (hasDerivAt_const y v)).const_mul (dpdGenDerivAux τ v)
    have h12 : HasDerivAt
        (fun x : ℝ ↦ dpdGenAux τ x - dpdGenAux τ v - dpdGenDerivAux τ v * (x - v))
        ((dpdGenDerivAux τ y - 0) - dpdGenDerivAux τ v * (1 - 0)) y :=
      h1.sub h2
    have hsq : HasDerivAt (fun x : ℝ ↦ (x - v) ^ 2) ((2 : ℕ) * (y - v) ^ (2 - 1) * (1 - 0)) y :=
      ((hasDerivAt_id y).sub (hasDerivAt_const y v)).pow 2
    have h3 : HasDerivAt (fun x : ℝ ↦ ((1 + τ) / 2) * a ^ (τ - 1) * (x - v) ^ 2)
        (((1 + τ) / 2) * a ^ (τ - 1) * ((2 : ℕ) * (y - v) ^ (2 - 1) * (1 - 0))) y :=
      hsq.const_mul (((1 + τ) / 2) * a ^ (τ - 1))
    have h4 : HasDerivAt g
        (((dpdGenDerivAux τ y - 0) - dpdGenDerivAux τ v * (1 - 0)) -
          ((1 + τ) / 2) * a ^ (τ - 1) * ((2 : ℕ) * (y - v) ^ (2 - 1) * (1 - 0))) y :=
      h12.sub h3
    have hval : ((dpdGenDerivAux τ y - 0) - dpdGenDerivAux τ v * (1 - 0)) -
        ((1 + τ) / 2) * a ^ (τ - 1) * ((2 : ℕ) * (y - v) ^ (2 - 1) * (1 - 0)) = g' y := by
      simp only [g']
      push_cast
      ring
    rw [hval] at h4
    exact h4.hasDerivWithinAt
  have hmvt_g := (convex_uIcc v u).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg'_bound left_mem_uIcc right_mem_uIcc
  have hgv : g v = 0 := by simp [g]
  rw [hgv, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt_g
  have hgu : g u = scalarDPD τ u v - ((1 + τ) / 2) * a ^ (τ - 1) * (u - v) ^ 2 := by
    simp only [g, scalarDPD_eq_bregman_aux hτ hupos hvpos]
  rw [hgu] at hmvt_g
  have hquad : (ε / 2) * |u - v| * |u - v| ≤ ε * ((u - a) ^ 2 + (v - a) ^ 2) := by
    have habs : |u - v| * |u - v| = (u - v) ^ 2 := by rw [← sq, sq_abs]
    rw [mul_assoc, habs]
    have hsum : (u - v) ^ 2 ≤ 2 * ((u - a) ^ 2 + (v - a) ^ 2) := by
      nlinarith [sq_nonneg ((u - a) + (v - a))]
    nlinarith
  exact hmvt_g.trans hquad

end ScalarCalculus

/-! ### Finite Discrete Density Power Divergence -/

section DiscreteDPD

/-- The finite discrete density power divergence
$d_\beta(p, q) = \sum_{j \in \iota} d_\beta(p_j, q_j)$ of Basu, Harris, Hjort, and Jones (1998) on
a finite index type `ι`. -/
noncomputable def discreteDPD {ι : Type*} [Fintype ι] (β : ℝ) (p q : ι → ℝ) : ℝ :=
  ∑ j : ι, scalarDPD β (p j) (q j)

/-- Definitional unfolding lemma for `discreteDPD`. -/
theorem discreteDPD_def {ι : Type*} [Fintype ι] (β : ℝ) (p q : ι → ℝ) :
    discreteDPD β p q = ∑ j : ι, scalarDPD β (p j) (q j) := by
  rfl

@[simp, grind =]
theorem discreteDPD_zero {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    discreteDPD 0 p q = ∑ j : ι, scalarBregmanDivReal klGen (p j) (q j) := by
  simp [discreteDPD]

/-- Closed-form expression for `discreteDPD β p q` when $\beta > 0$. -/
theorem discreteDPD_of_pos {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (p q : ι → ℝ) :
    discreteDPD β p q =
      ∑ j : ι, (q j ^ (1 + β) - (1 + 1 / β) * p j * q j ^ β + (1 / β) * p j ^ (1 + β)) := by
  simp_rw [discreteDPD_def, scalarDPD_of_pos hβ]

/-- At $\beta = 0$, for $p \ge 0$ and $q > 0$ coordinatewise, `discreteDPD 0 p q` equals the
extended Kullback–Leibler sum $\sum_j (p_j \log(p_j / q_j) - p_j + q_j)$. -/
theorem discreteDPD_zero_of_pos {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) :
    discreteDPD 0 p q = ∑ j : ι, (p j * Real.log (p j / q j) - p j + q j) := by
  rw [discreteDPD_def]
  exact Finset.sum_congr rfl fun j _ ↦ scalarDPD_zero_of_pos (hp j) (hq j)

/-- On the probability simplex ($\sum_j p_j = \sum_j q_j = 1$) with $p \ge 0$ and $q > 0$,
`discreteDPD 0 p q` coincides with the discrete Kullback–Leibler divergence
$\sum_j p_j \log(p_j / q_j)$. -/
theorem discreteDPD_zero_eq_kl {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j)
    (hp₁ : ∑ j : ι, p j = 1) (hq₁ : ∑ j : ι, q j = 1) :
    discreteDPD 0 p q = ∑ j : ι, p j * Real.log (p j / q j) := by
  rw [discreteDPD_zero_of_pos hp hq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp₁, hq₁,
    sub_add_cancel]

/-- At $\beta = 1$, for nonnegative vectors $p, q \ge 0$, `discreteDPD 1 p q` equals the squared
Euclidean distance $\sum_j (p_j - q_j)^2$. -/
theorem discreteDPD_one {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    discreteDPD 1 p q = ∑ j : ι, (p j - q j) ^ 2 := by
  rw [discreteDPD_def]
  exact Finset.sum_congr rfl fun j _ ↦ scalarDPD_one (hp j) (hq j)

/-- Reflexivity: `discreteDPD β p p = 0` for all $\beta \ge 0$ and $p \ge 0$. -/
theorem discreteDPD_self {ι : Type*} [Fintype ι] {β : ℝ} {p : ι → ℝ}
    (hβ : 0 ≤ β) (hp : ∀ j, 0 ≤ p j) :
    discreteDPD β p p = 0 := by
  rw [discreteDPD_def]
  exact Finset.sum_eq_zero fun j _ ↦ scalarDPD_self hβ (hp j)

/-- Nonnegativity of `discreteDPD β p q` for $\beta \ge 0$, $p \ge 0$, and $q > 0$. -/
theorem discreteDPD_nonneg {ι : Type*} [Fintype ι] {β : ℝ} {p q : ι → ℝ}
    (hβ : 0 ≤ β) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) :
    0 ≤ discreteDPD β p q := by
  rw [discreteDPD_def]
  exact Finset.sum_nonneg fun j _ ↦ scalarDPD_nonneg hβ (hp j) (hq j)

/-- Nonnegativity of `discreteDPD β p q` for $\beta > 0$ and $p, q \ge 0$. -/
theorem discreteDPD_nonneg_of_pos {ι : Type*} [Fintype ι] {β : ℝ} {p q : ι → ℝ}
    (hβ : 0 < β) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    0 ≤ discreteDPD β p q := by
  rw [discreteDPD_def]
  exact Finset.sum_nonneg fun j _ ↦ scalarDPD_nonneg_of_pos hβ (hp j) (hq j)

/-- Strict definiteness of `discreteDPD β p q` for $\beta \ge 0$, $p \ge 0$, and $q > 0$:
$d_\beta(p, q) = 0 \iff p = q$. -/
theorem discreteDPD_eq_zero_iff {ι : Type*} [Fintype ι] {β : ℝ} {p q : ι → ℝ}
    (hβ : 0 ≤ β) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) :
    discreteDPD β p q = 0 ↔ p = q := by
  rw [discreteDPD_def,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ scalarDPD_nonneg hβ (hp j) (hq j), funext_iff]
  exact ⟨fun h j ↦ (scalarDPD_eq_zero_iff hβ (hp j) (hq j)).mp (h j (Finset.mem_univ j)),
    fun h j _ ↦ (scalarDPD_eq_zero_iff hβ (hp j) (hq j)).mpr (h j)⟩

/-- Strict definiteness of `discreteDPD β p q` for $\beta > 0$ and $p, q \ge 0$:
$d_\beta(p, q) = 0 \iff p = q$. -/
theorem discreteDPD_eq_zero_iff_of_pos {ι : Type*} [Fintype ι] {β : ℝ} {p q : ι → ℝ}
    (hβ : 0 < β) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    discreteDPD β p q = 0 ↔ p = q := by
  rw [discreteDPD_def,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ scalarDPD_nonneg_of_pos hβ (hp j) (hq j),
    funext_iff]
  exact ⟨fun h j ↦ (scalarDPD_eq_zero_iff_of_pos hβ (hp j) (hq j)).mp (h j (Finset.mem_univ j)),
    fun h j _ ↦ (scalarDPD_eq_zero_iff_of_pos hβ (hp j) (hq j)).mpr (h j)⟩

/-- Strict positivity of `discreteDPD β p q` for distinct $p \ge 0$ and $q > 0$ when
$\beta \ge 0$. -/
theorem discreteDPD_pos_of_ne {ι : Type*} [Fintype ι] {β : ℝ} {p q : ι → ℝ}
    (hβ : 0 ≤ β) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) (hpq : p ≠ q) :
    0 < discreteDPD β p q :=
  lt_of_le_of_ne (discreteDPD_nonneg hβ hp hq) fun h ↦
    hpq ((discreteDPD_eq_zero_iff hβ hp hq).mp h.symm)

private lemma tendsto_finset_sum_aux {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (h : ∀ j ∈ s, Tendsto (f j) l (𝓝 (g j))) :
    Tendsto (fun a ↦ ∑ j ∈ s, f j a) l (𝓝 (∑ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    exact (h j (Finset.mem_insert_self j t)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma continuousOn_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {S : Set X} (h : ∀ j ∈ s, ContinuousOn (f j) S) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hfun : (fun x : X ↦ ∑ j ∈ (∅ : Finset ι), f j x) = fun _ : X ↦ (0 : ℝ) := by
      ext _; simp
    simpa [hfun] using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℝ)) S)
  | @insert j t hjt ih =>
    have hfun : (fun x ↦ ∑ k ∈ insert j t, f k x) = fun x ↦ f j x + ∑ k ∈ t, f k x := by
      ext x
      exact Finset.sum_insert hjt
    rw [hfun]
    exact (h j (Finset.mem_insert_self j t)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-- Right-hand continuity of `discreteDPD β p q` at $\beta = 0$: for $p \ge 0$ and $q > 0$,
$\lim_{\beta \downarrow 0} d_\beta(p, q) = d_0(p, q)$. -/
theorem tendsto_discreteDPD_nhdsGT_zero {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) :
    Tendsto (fun β ↦ discreteDPD β p q) (𝓝[>] 0) (𝓝 (discreteDPD 0 p q)) := by
  simp only [discreteDPD_def]
  exact tendsto_finset_sum_aux Finset.univ fun j _ ↦ tendsto_scalarDPD_nhdsGT_zero (hp j) (hq j)

/-- Joint continuity of `(p, q) ↦ discreteDPD β p q` on
$\{p : \forall j,\, 0 \le p_j\} \times \{q : \forall j,\, 0 < q_j\}$ for $\beta \ge 0$. -/
theorem continuousOn_discreteDPD {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 ≤ β) :
    ContinuousOn (fun pq : (ι → ℝ) × (ι → ℝ) ↦ discreteDPD β pq.1 pq.2)
      ({p : ι → ℝ | ∀ j, 0 ≤ p j} ×ˢ {q : ι → ℝ | ∀ j, 0 < q j}) := by
  simp only [discreteDPD_def]
  refine continuousOn_finset_sum_aux Finset.univ fun j _ ↦ ?_
  have hproj : Continuous (fun pq : (ι → ℝ) × (ι → ℝ) ↦ (pq.1 j, pq.2 j)) :=
    ((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)
  exact (continuousOn_scalarDPD hβ).comp hproj.continuousOn fun pq hpq ↦ ⟨hpq.1 j, hpq.2 j⟩

/-- Joint continuity of `(p, q) ↦ discreteDPD β p q` on
$\{p : \forall j,\, 0 \le p_j\} \times \{q : \forall j,\, 0 \le q_j\}$ for $\beta > 0$. -/
theorem continuousOn_discreteDPD_of_pos {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun pq : (ι → ℝ) × (ι → ℝ) ↦ discreteDPD β pq.1 pq.2)
      ({p : ι → ℝ | ∀ j, 0 ≤ p j} ×ˢ {q : ι → ℝ | ∀ j, 0 ≤ q j}) := by
  simp only [discreteDPD_def]
  refine continuousOn_finset_sum_aux Finset.univ fun j _ ↦ ?_
  have hproj : Continuous (fun pq : (ι → ℝ) × (ι → ℝ) ↦ (pq.1 j, pq.2 j)) :=
    ((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)
  exact (continuousOn_scalarDPD_of_pos hβ).comp hproj.continuousOn
    fun pq hpq ↦ ⟨hpq.1 j, hpq.2 j⟩

/-- **Bivariate second-order quadratic approximation for `discreteDPD`** around $(q_0, q_0)$ with
$q_0 > 0$: for $\tau \ge 0$ and $\varepsilon > 0$, there exists $\delta > 0$ such that
$|p_j - q_{0, j}| < \delta$ and $|q_j - q_{0, j}| < \delta$ for all $j \in \iota$ imply
$|d_\tau(p, q) - \frac{1 + \tau}{2} \sum_j q_{0, j}^{\tau - 1} (p_j - q_j)^2| \le
\varepsilon \sum_j ((p_j - q_{0, j})^2 + (q_j - q_{0, j})^2)$. -/
theorem exists_quad_approx_discreteDPD {ι : Type*} [Fintype ι] {τ : ℝ} {q₀ : ι → ℝ}
    (hτ : 0 ≤ τ) (hq₀ : ∀ j, 0 < q₀ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : ι → ℝ,
      (∀ j, |p j - q₀ j| < δ) → (∀ j, |q j - q₀ j| < δ) →
        |discreteDPD τ p q - ((1 + τ) / 2) * ∑ j : ι, q₀ j ^ (τ - 1) * (p j - q j) ^ 2| ≤
          ε * ∑ j : ι, ((p j - q₀ j) ^ 2 + (q j - q₀ j) ^ 2) := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · choose δf hδf_pos hδf_bound using fun j : ι ↦
      exists_quad_approx_scalarDPD hτ (hq₀ j) hε
    refine ⟨Finset.univ.inf' hne δf, (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hδf_pos j,
      fun p q hp hq ↦ ?_⟩
    have hp' : ∀ j : ι, |p j - q₀ j| < δf j := fun j ↦
      (hp j).trans_le (Finset.inf'_le δf (Finset.mem_univ j))
    have hq' : ∀ j : ι, |q j - q₀ j| < δf j := fun j ↦
      (hq j).trans_le (Finset.inf'_le δf (Finset.mem_univ j))
    have hrewrite :
        discreteDPD τ p q - ((1 + τ) / 2) * ∑ j : ι, q₀ j ^ (τ - 1) * (p j - q j) ^ 2 =
          ∑ j : ι, (scalarDPD τ (p j) (q j) -
            ((1 + τ) / 2) * q₀ j ^ (τ - 1) * (p j - q j) ^ 2) := by
      rw [discreteDPD_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrewrite, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hδf_bound j (p j) (q j) (hp' j) (hq' j))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun p q _ _ ↦ ?_⟩
    rw [discreteDPD_def]
    simp [hne]

/-- Concrete three-category benchmark witness on `Fin 3`: the probability vectors
$p = (1/2, 1/4, 1/4)$ and $q = (1/3, 1/3, 1/3)$ on the open 3-simplex are distinct, satisfy
`discreteDPD β p q > 0` for every $\beta \ge 0$, evaluate to `discreteDPD 1 p q = 1 / 24`,
and satisfy $\lim_{\beta \downarrow 0} d_\beta(p, q) = \sum_{j} p_j \log(p_j / q_j)$. -/
private theorem exists_discreteDPD_pos_and_kl_limit_witness :
    ∃ p q : Fin 3 → ℝ,
      (∀ j, 0 < p j) ∧ (∀ j, 0 < q j) ∧
      (∑ j : Fin 3, p j = 1) ∧ (∑ j : Fin 3, q j = 1) ∧
      p ≠ q ∧
      (∀ β : ℝ, 0 ≤ β → 0 < discreteDPD β p q) ∧
      discreteDPD 1 p q = 1 / 24 ∧
      Tendsto (fun β ↦ discreteDPD β p q) (𝓝[>] 0)
        (𝓝 (∑ j : Fin 3, p j * Real.log (p j / q j))) := by
  let p : Fin 3 → ℝ := fun j ↦ match j with
    | ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩ => 1 / 4
    | ⟨2, _⟩ => 1 / 4
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hp_pos : ∀ j : Fin 3, 0 < p j := by
    intro j
    fin_cases j <;> norm_num [p]
  have hq_pos : ∀ j : Fin 3, 0 < q j := fun _ ↦ by norm_num [q]
  have hp_sum : ∑ j : Fin 3, p j = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [p]
  have hq_sum : ∑ j : Fin 3, q j = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [q]
  have hpq : p ≠ q := by
    intro h
    have h0 := congr_fun h 0
    norm_num [p, q] at h0
  refine ⟨p, q, hp_pos, hq_pos, hp_sum, hq_sum, hpq, ?_, ?_, ?_⟩
  · intro β hβ
    exact discreteDPD_pos_of_ne hβ (fun j ↦ (hp_pos j).le) hq_pos hpq
  · rw [discreteDPD_one (fun j ↦ (hp_pos j).le) (fun j ↦ (hq_pos j).le), Fin.sum_univ_three]
    norm_num [p, q]
  · rw [← discreteDPD_zero_eq_kl (fun j ↦ (hp_pos j).le) hq_pos hp_sum hq_sum]
    exact tendsto_discreteDPD_nhdsGT_zero (fun j ↦ (hp_pos j).le) hq_pos

end DiscreteDPD

end PaperLib.InformationTheory
