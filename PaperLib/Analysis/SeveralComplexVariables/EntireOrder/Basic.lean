module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Order of Growth and Homogeneous Taylor Expansions on `ℂᵈ`

This module develops foundational theory for entire functions of finite order on `ℂᵈ` (`Fin d → ℂ`):
1. **Euclidean norm, spherical maximum modulus, and growth order**:
   `Complex.euclideanNormSq`, `Complex.euclideanNorm`, `Complex.euclideanSphere`,
   `Complex.sphereSupMod` ($M_{\mathbb{C}^d}(f, r) = \sup_{|z| = r} |f(z)|$), and
   `Complex.mvEntireOrder` ($\rho_{\mathbb{C}^d}(f) =
   \limsup_{r \to \infty} \frac{\log \log M_{\mathbb{C}^d}(f, r)}{\log r} \in [0, \infty]$),
   together with the exponential-bound characterization, agreement with `TauCeti.OrderLE` in
   dimension `d = 1`, vanishing order of polynomials, and closure under products.
2. **Homogeneous Taylor polynomials and order characterization**:
   `Complex.homogTaylorMvPoly` ($f_m(z) = \sum_{|\alpha| = m} c_\alpha z^\alpha$),
   unconditional evaluation $f(z) = \sum_{m=0}^\infty f_m(z)$ and uniqueness, radial Cauchy
   coefficient bounds, and the sharp growth-order characterization in terms of
   $\sup_{\theta \in \mathbb{S}^{2d-1}} |f_m(\theta)|$.

## Main declarations

* `Complex.euclideanNormSq`, `Complex.euclideanNorm`, `Complex.euclideanSphere`,
  `Complex.sphereSupMod`, `Complex.mvEntireOrder`,
  `Complex.mvEntireOrder_nonneg`, `Complex.mvEntireOrder_le_iff_eventually_sphereSupMod_le_exp`,
  `Complex.mvEntireOrder_fin_one_le_iff_orderLE`, `Complex.mvEntireOrder_eval_mvPolynomial`,
  `Complex.mvEntireOrder_mul_le`, `Complex.mvEntireOrder_neg`, `Complex.mvEntireOrder_sub_le`.
* `Complex.homogTaylorMvPoly`, `Complex.homogTaylorMvPoly_zero`,
  `Complex.isHomogeneous_homogTaylorMvPoly`, `Complex.coeff_homogTaylorMvPoly`,
  `Complex.eval_homogTaylorMvPoly`, `Complex.hasSum_eval_homogTaylorMvPoly`,
  `Complex.eq_zero_of_forall_homogTaylorMvPoly_eq_zero`,
  `Complex.norm_eval_homogTaylorMvPoly_le_sphereSupMod_div`,
  `Complex.mvEntireOrder_le_iff_forall_taylor_bound`.

## References

* J. M. Aldaz, H. Render, *Fischer decompositions for entire functions of sufficiently low
  order*, arXiv:2403.10419 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Complex

/-! ### 1. Euclidean Norm, Spherical Maximum Modulus, and Entire Growth Order -/

section GrowthOrder

/-- Squared Euclidean norm `|z|² = ∑ j, ‖z j‖²` on `Fin d → ℂ`. -/
noncomputable def euclideanNormSq {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  ∑ j : Fin d, ‖z j‖ ^ 2

/-- Definitional unfolding of `Complex.euclideanNormSq`. -/
theorem euclideanNormSq_def {d : ℕ} (z : Fin d → ℂ) :
    euclideanNormSq z = ∑ j : Fin d, ‖z j‖ ^ 2 := by
  rw [euclideanNormSq]

/-- `euclideanNormSq z` is nonnegative. -/
theorem euclideanNormSq_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ euclideanNormSq z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `euclideanNormSq 0 = 0`. -/
@[simp, grind =]
theorem euclideanNormSq_zero (d : ℕ) : euclideanNormSq (0 : Fin d → ℂ) = 0 := by
  simp [euclideanNormSq]

/-- `euclideanNormSq (c • z) = ‖c‖² * euclideanNormSq z`. -/
@[simp, grind =]
theorem euclideanNormSq_smul {d : ℕ} (c : ℂ) (z : Fin d → ℂ) :
    euclideanNormSq (c • z) = ‖c‖ ^ 2 * euclideanNormSq z := by
  simp [euclideanNormSq, mul_pow, Finset.mul_sum]

/-- `euclideanNormSq z = 0 ↔ z = 0`. -/
@[simp, grind =]
theorem euclideanNormSq_eq_zero_iff {d : ℕ} {z : Fin d → ℂ} :
    euclideanNormSq z = 0 ↔ z = 0 := by
  rw [euclideanNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- Euclidean norm `|z| = √(∑ j, ‖z j‖²)` on `Fin d → ℂ`. -/
noncomputable def euclideanNorm {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  Real.sqrt (euclideanNormSq z)

/-- Definitional unfolding of `Complex.euclideanNorm`. -/
theorem euclideanNorm_def {d : ℕ} (z : Fin d → ℂ) :
    euclideanNorm z = Real.sqrt (euclideanNormSq z) := by
  rw [euclideanNorm]

/-- `euclideanNorm z` is nonnegative. -/
theorem euclideanNorm_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ euclideanNorm z :=
  Real.sqrt_nonneg _

/-- `euclideanNorm z ^ 2 = euclideanNormSq z`. -/
@[simp, grind =]
theorem euclideanNorm_sq {d : ℕ} (z : Fin d → ℂ) :
    euclideanNorm z ^ 2 = euclideanNormSq z :=
  Real.sq_sqrt (euclideanNormSq_nonneg z)

/-- `euclideanNorm 0 = 0`. -/
@[simp, grind =]
theorem euclideanNorm_zero (d : ℕ) : euclideanNorm (0 : Fin d → ℂ) = 0 := by
  simp [euclideanNorm]

/-- `euclideanNorm (c • z) = ‖c‖ * euclideanNorm z`. -/
@[simp, grind =]
theorem euclideanNorm_smul {d : ℕ} (c : ℂ) (z : Fin d → ℂ) :
    euclideanNorm (c • z) = ‖c‖ * euclideanNorm z := by
  rw [euclideanNorm, euclideanNormSq_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), euclideanNorm]

/-- `euclideanNorm z = 0 ↔ z = 0`. -/
@[simp, grind =]
theorem euclideanNorm_eq_zero_iff {d : ℕ} {z : Fin d → ℂ} :
    euclideanNorm z = 0 ↔ z = 0 := by
  rw [euclideanNorm, Real.sqrt_eq_zero (euclideanNormSq_nonneg z), euclideanNormSq_eq_zero_iff]

/-- Coordinatewise domination `‖z j‖ ≤ euclideanNorm z`. -/
theorem norm_apply_le_euclideanNorm {d : ℕ} (z : Fin d → ℂ) (j : Fin d) :
    ‖z j‖ ≤ euclideanNorm z := by
  have hsq : ‖z j‖ ^ 2 ≤ euclideanNormSq z :=
    Finset.single_le_sum (f := fun i : Fin d ↦ ‖z i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)
  exact le_of_sq_le_sq (by rwa [euclideanNorm_sq]) (euclideanNorm_nonneg z)

/-- Comparison with sup norm: `‖z‖ ≤ euclideanNorm z`. -/
theorem norm_le_euclideanNorm {d : ℕ} (z : Fin d → ℂ) : ‖z‖ ≤ euclideanNorm z :=
  (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg z)).mpr (norm_apply_le_euclideanNorm z)

/-- Comparison with sup norm: `euclideanNorm z ≤ √d * ‖z‖`. -/
theorem euclideanNorm_le_sqrt_mul_norm {d : ℕ} (z : Fin d → ℂ) :
    euclideanNorm z ≤ Real.sqrt d * ‖z‖ := by
  have hsq : euclideanNormSq z ≤ (Real.sqrt d * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), euclideanNormSq_def]
    calc ∑ j : Fin d, ‖z j‖ ^ 2
        ≤ ∑ _j : Fin d, ‖z‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2
      _ = (d : ℝ) * ‖z‖ ^ 2 := by simp
  exact le_of_sq_le_sq (by rwa [euclideanNorm_sq]) (by positivity)

/-- `euclideanNorm` is continuous on `Fin d → ℂ`. -/
@[fun_prop]
theorem continuous_euclideanNorm (d : ℕ) : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm euclideanNormSq
  fun_prop

/-- The Euclidean sphere of radius `r` in `ℂᵈ`: `{z : Fin d → ℂ | euclideanNorm z = r}`. -/
def euclideanSphere (d : ℕ) (r : ℝ) : Set (Fin d → ℂ) :=
  {z | euclideanNorm z = r}

/-- Membership characterization for `Complex.euclideanSphere`. -/
@[simp, grind =]
theorem mem_euclideanSphere_iff {d : ℕ} {r : ℝ} {z : Fin d → ℂ} :
    z ∈ euclideanSphere d r ↔ euclideanNorm z = r := by
  rfl

/-- `euclideanSphere d r` is compact in `Fin d → ℂ`. -/
theorem isCompact_euclideanSphere (d : ℕ) (r : ℝ) : IsCompact (euclideanSphere d r) := by
  have hclosed : IsClosed (euclideanSphere d r) :=
    isClosed_eq (continuous_euclideanNorm d) continuous_const
  have hsub : euclideanSphere d r ⊆ closedBall (0 : Fin d → ℂ) (max r 0) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    exact (norm_le_euclideanNorm z).trans
      ((mem_euclideanSphere_iff.mp hz).le.trans (le_max_left _ _))
  exact (isCompact_closedBall (0 : Fin d → ℂ) (max r 0)).of_isClosed_subset hclosed hsub

/-- When `1 ≤ d` and `0 ≤ r`, `euclideanSphere d r` is nonempty. -/
theorem nonempty_euclideanSphere {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    (euclideanSphere d r).Nonempty := by
  let j₀ : Fin d := ⟨0, hd⟩
  refine ⟨Pi.single j₀ (r : ℂ), ?_⟩
  rw [mem_euclideanSphere_iff, euclideanNorm, euclideanNormSq]
  have hsum : ∑ j : Fin d, ‖(Pi.single j₀ (r : ℂ) : Fin d → ℂ) j‖ ^ 2 = r ^ 2 := by
    rw [Finset.sum_eq_single j₀]
    · simp [Real.norm_of_nonneg hr]
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  rw [hsum, Real.sqrt_sq hr]

/-- The spherical maximum modulus `M_{ℂᵈ}(f, r) = sup {‖f z‖ : |z| = r}`. -/
noncomputable def sphereSupMod {d : ℕ} (f : (Fin d → ℂ) → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' euclideanSphere d r)

/-- Definitional unfolding of `Complex.sphereSupMod`. -/
theorem sphereSupMod_def {d : ℕ} (f : (Fin d → ℂ) → ℂ) (r : ℝ) :
    sphereSupMod f r = sSup ((fun z ↦ ‖f z‖) '' euclideanSphere d r) := by
  rw [sphereSupMod]

/-- On a continuous function, `‖f z‖ ≤ sphereSupMod f r` for every `z` on the radius-`r` sphere. -/
theorem norm_le_sphereSupMod {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) {r : ℝ}
    {z : Fin d → ℂ} (hz : z ∈ euclideanSphere d r) :
    ‖f z‖ ≤ sphereSupMod f r := by
  have hbdd : BddAbove ((fun w ↦ ‖f w‖) '' euclideanSphere d r) :=
    ((isCompact_euclideanSphere d r).image hf.norm).bddAbove
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- `sphereSupMod f r` is nonnegative for any `f` and `r`. -/
theorem sphereSupMod_nonneg {d : ℕ} (f : (Fin d → ℂ) → ℂ) (r : ℝ) :
    0 ≤ sphereSupMod f r :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

/-- Upper bound criterion for `sphereSupMod f r`: if `0 ≤ M` and `‖f z‖ ≤ M` for all `|z| = r`,
then `sphereSupMod f r ≤ M`. -/
theorem sphereSupMod_le {d : ℕ} {f : (Fin d → ℂ) → ℂ} {r M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ euclideanSphere d r, ‖f z‖ ≤ M) :
    sphereSupMod f r ≤ M :=
  Real.sSup_le (fun _ ⟨z, hz, hy⟩ ↦ hy ▸ h z hz) hM

/-- When `1 ≤ d`, `0 ≤ r`, and `f` is continuous, `sphereSupMod f r` is attained at some point
on `euclideanSphere d r`. -/
theorem exists_mem_euclideanSphere_norm_eq_sphereSupMod {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r)
    {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) :
    ∃ z ∈ euclideanSphere d r, ‖f z‖ = sphereSupMod f r := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_euclideanSphere d r).exists_isMaxOn
    (nonempty_euclideanSphere hd hr) hf.norm.continuousOn
  refine ⟨z, hz, le_antisymm (norm_le_sphereSupMod hf hz) ?_⟩
  exact sphereSupMod_le (norm_nonneg _) fun w hw ↦ hmax hw

/-- The growth order of an entire function `f : (Fin d → ℂ) → ℂ` in `EReal`:
`ρ_{ℂᵈ}(f) = limsup_{r → ∞} max(0, log (log (max 1 (M_{ℂᵈ}(f, r)))) / log r)`. -/
noncomputable def mvEntireOrder {d : ℕ} (f : (Fin d → ℂ) → ℂ) : EReal :=
  limsup (fun r : ℝ ↦
    ((max 0 (Real.log (Real.log (max 1 (sphereSupMod f r))) / Real.log r) : ℝ) : EReal)) atTop

/-- Definitional unfolding of `Complex.mvEntireOrder`. -/
theorem mvEntireOrder_def {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    mvEntireOrder f =
      limsup (fun r : ℝ ↦
        ((max 0 (Real.log (Real.log (max 1 (sphereSupMod f r))) / Real.log r) : ℝ) : EReal))
        atTop := by
  rw [mvEntireOrder]

/-- The growth order `mvEntireOrder f` is always nonnegative (`0 ≤ mvEntireOrder f`). -/
theorem mvEntireOrder_nonneg {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    (0 : EReal) ≤ mvEntireOrder f := by
  rw [mvEntireOrder_def]
  have h0 : (0 : EReal) = limsup (fun _ : ℝ ↦ (0 : EReal)) atTop := by simp
  rw [h0]
  exact limsup_le_limsup (Eventually.of_forall fun r ↦ by exact_mod_cast le_max_left 0 _)

/-- **Exponential characterization of finite growth order**:
for `ρ : ℝ` with `0 ≤ ρ`, `mvEntireOrder f ≤ ρ` iff for every `ε > 0` there exists `r_ε > 0` such
that `sphereSupMod f r ≤ exp (r ^ (ρ + ε))` for all `r ≥ r_ε`. -/
theorem mvEntireOrder_le_iff_eventually_sphereSupMod_le_exp {d : ℕ} (f : (Fin d → ℂ) → ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    mvEntireOrder f ≤ (ρ : EReal) ↔
      ∀ ε > 0, ∃ r₀ > 0, ∀ r ≥ r₀, sphereSupMod f r ≤ Real.exp (r ^ (ρ + ε)) := by
  constructor
  · intro hord ε hε
    have hlt : mvEntireOrder f < ((ρ + ε : ℝ) : EReal) :=
      hord.trans_lt (by exact_mod_cast (show ρ < ρ + ε by linarith))
    rw [mvEntireOrder_def] at hlt
    have hev := eventually_lt_of_limsup_lt hlt
    have hev_r : ∀ᶠ r : ℝ in atTop, 1 < r ∧
        max 0 (Real.log (Real.log (max 1 (sphereSupMod f r))) / Real.log r) < ρ + ε := by
      filter_upwards [eventually_gt_atTop (1 : ℝ), hev] with r hr1 hlt_r
      exact ⟨hr1, by exact_mod_cast hlt_r⟩
    rw [Filter.eventually_atTop] at hev_r
    obtain ⟨R, hR⟩ := hev_r
    refine ⟨max R 2, by positivity, fun r hr ↦ ?_⟩
    obtain ⟨hr1, hmax_lt⟩ := hR r ((le_max_left R 2).trans hr)
    have hlog_r_pos : 0 < Real.log r := Real.log_pos hr1
    have hdiv_lt : Real.log (Real.log (max 1 (sphereSupMod f r))) / Real.log r < ρ + ε :=
      (le_max_right _ _).trans_lt hmax_lt
    have hlog_log_lt : Real.log (Real.log (max 1 (sphereSupMod f r))) < (ρ + ε) * Real.log r :=
      (div_lt_iff₀ hlog_r_pos).mp hdiv_lt
    have hM_le_exp : max 1 (sphereSupMod f r) ≤ Real.exp (r ^ (ρ + ε)) := by
      by_cases hM1 : Real.log (max 1 (sphereSupMod f r)) ≤ 0
      · have hle1 : max 1 (sphereSupMod f r) ≤ 1 := by
          have := Real.exp_le_exp.mpr hM1
          rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_zero] at this
        exact hle1.trans (Real.one_le_exp (Real.rpow_nonneg (by linarith) _))
      · push Not at hM1
        have h1 : Real.log (max 1 (sphereSupMod f r)) < r ^ (ρ + ε) := by
          have := Real.exp_lt_exp.mpr hlog_log_lt
          rw [Real.exp_log hM1] at this
          have hrpow : Real.exp ((ρ + ε) * Real.log r) = r ^ (ρ + ε) := by
            rw [Real.rpow_def_of_pos (by linarith), mul_comm]
          rwa [hrpow] at this
        have h2 := Real.exp_le_exp.mpr h1.le
        rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h2
    exact (le_max_right 1 _).trans hM_le_exp
  · intro hbound
    rw [mvEntireOrder_def]
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    induction y using EReal.rec with
    | bot => exact False.elim ((EReal.bot_lt_coe ρ).not_ge hy.le)
    | top => exact le_top
    | coe a =>
      have hρa : ρ < a := by exact_mod_cast hy
      let ε : ℝ := (a - ρ) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨r₀, _hr₀, hM⟩ := hbound ε hε
      have hle_ev : ∀ᶠ r : ℝ in atTop,
          ((max 0 (Real.log (Real.log (max 1 (sphereSupMod f r))) / Real.log r) : ℝ) : EReal) ≤
            ((ρ + ε : ℝ) : EReal) := by
        filter_upwards [eventually_ge_atTop (max r₀ 2)] with r hr
        have hr_ge : r ≥ r₀ := (le_max_left _ _).trans hr
        have hr_ge2 : (2 : ℝ) ≤ r := (le_max_right _ _).trans hr
        have hlog_r_pos : 0 < Real.log r := Real.log_pos (by linarith)
        have hM_r : sphereSupMod f r ≤ Real.exp (r ^ (ρ + ε)) := hM r hr_ge
        have hmax_le : max 1 (sphereSupMod f r) ≤ Real.exp (r ^ (ρ + ε)) :=
          max_le (Real.one_le_exp (Real.rpow_nonneg (by linarith) _)) hM_r
        have hlog_le : Real.log (max 1 (sphereSupMod f r)) ≤ r ^ (ρ + ε) := by
          have := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
          rwa [Real.log_exp] at this
        have hquot_le : Real.log (Real.log (max 1 (sphereSupMod f r))) / Real.log r ≤ ρ + ε := by
          by_cases hlog0 : Real.log (max 1 (sphereSupMod f r)) ≤ 0
          · have hlog_eq : Real.log (max 1 (sphereSupMod f r)) = 0 :=
              le_antisymm hlog0 (Real.log_nonneg (le_max_left _ _))
            rw [hlog_eq, Real.log_zero, zero_div]
            linarith
          · push Not at hlog0
            have hll : Real.log (Real.log (max 1 (sphereSupMod f r))) ≤ (ρ + ε) * Real.log r := by
              have := Real.log_le_log hlog0 hlog_le
              rwa [Real.log_rpow (by linarith)] at this
            exact (div_le_iff₀ hlog_r_pos).mpr hll
        exact_mod_cast max_le (by linarith) hquot_le
      have hls : limsup (fun r : ℝ ↦
          ((max 0 (Real.log (Real.log (max 1 (sphereSupMod f r))) / Real.log r) : ℝ) : EReal))
          atTop ≤ ((ρ + ε : ℝ) : EReal) := limsup_le_of_le ⟨⊥, by simp⟩ hle_ev
      exact hls.trans (by exact_mod_cast (show ρ + ε ≤ a by dsimp only [ε]; linarith))

private lemma exists_radius_of_eventually_cobounded {p : ℂ → Prop}
    (hp : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, p w) :
    ∃ R : ℝ, ∀ w : ℂ, R ≤ ‖w‖ → p w := by
  have hbd : Bornology.IsBounded {w : ℂ | ¬ p w} := by
    rw [← Bornology.isCobounded_compl_iff]
    change {w : ℂ | ¬ p w}ᶜ ∈ Bornology.cobounded ℂ
    have hEq : {w : ℂ | ¬ p w}ᶜ = {w : ℂ | p w} := by ext w; simp
    rw [hEq]
    exact hp
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
  refine ⟨R + 1, fun w hw ↦ ?_⟩
  by_contra hnot
  have hmem : w ∈ closedBall (0 : ℂ) R := hR hnot
  rw [mem_closedBall_zero_iff] at hmem
  linarith

/-- Equivalence with `TauCeti.OrderLE` in dimension `d = 1` for `ρ ≥ 0`: a continuous function
`f : (Fin 1 → ℂ) → ℂ` satisfies `mvEntireOrder f ≤ ρ` iff `w ↦ f (fun _ ↦ w)` satisfies
`TauCeti.OrderLE _ ρ`. -/
theorem mvEntireOrder_fin_one_le_iff_orderLE {f : (Fin 1 → ℂ) → ℂ} (hf : Continuous f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    mvEntireOrder f ≤ (ρ : EReal) ↔ TauCeti.OrderLE (fun w : ℂ ↦ f (fun _ ↦ w)) ρ := by
  rw [mvEntireOrder_le_iff_eventually_sphereSupMod_le_exp f hρ, TauCeti.orderLE_def]
  constructor
  · intro h A' hA'
    let ε : ℝ := (A' - ρ) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨r₀, _hr₀, hr⟩ := h ε hε
    have hdom : ∀ᶠ w : ℂ in Bornology.cobounded ℂ,
        ‖f (fun _ ↦ w)‖ ≤ Real.exp (‖w‖ ^ A') := by
      have hcb : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, max r₀ 1 ≤ ‖w‖ :=
        tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (max r₀ 1))
      filter_upwards [hcb] with w hw
      have hwr : r₀ ≤ ‖w‖ := (le_max_left _ _).trans hw
      have hw1 : 1 ≤ ‖w‖ := (le_max_right _ _).trans hw
      have hmem : (fun _ : Fin 1 ↦ w) ∈ euclideanSphere 1 ‖w‖ := by
        simp [euclideanSphere, euclideanNorm, euclideanNormSq]
      have h1 : ‖f (fun _ ↦ w)‖ ≤ sphereSupMod f ‖w‖ := norm_le_sphereSupMod hf hmem
      have h2 : sphereSupMod f ‖w‖ ≤ Real.exp (‖w‖ ^ (ρ + ε)) := hr ‖w‖ hwr
      have h3 : Real.exp (‖w‖ ^ (ρ + ε)) ≤ Real.exp (‖w‖ ^ A') :=
        Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hw1 (by dsimp only [ε]; linarith))
      exact (h1.trans h2).trans h3
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, hdom.mono fun w hw ↦ ?_⟩
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hw
  · intro h ε hε
    have hbig := h (ρ + ε / 2) (by linarith)
    rw [Asymptotics.isBigO_iff] at hbig
    obtain ⟨C, hC⟩ := hbig
    obtain ⟨R, hR⟩ := exists_radius_of_eventually_cobounded hC
    have hCpos : 0 < max C 1 := by positivity
    have hlim : Tendsto (fun r : ℝ ↦ r ^ (ρ + ε) - r ^ (ρ + ε / 2)) atTop atTop := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ (ε / 2) - 1) atTop atTop :=
        (tendsto_rpow_atTop (by positivity)).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ h1
      filter_upwards [eventually_ge_atTop (1 : ℝ), h1.eventually_ge_atTop 0] with r hr1 hpos
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have hfac : r ^ (ρ + ε) - r ^ (ρ + ε / 2) = r ^ (ρ + ε / 2) * (r ^ (ε / 2) - 1) := by
        rw [mul_sub, mul_one, ← Real.rpow_add hr_pos]
        congr 2; ring
      rw [hfac]
      have hrp : 1 ≤ r ^ (ρ + ε / 2) := Real.one_le_rpow hr1 (by linarith)
      nlinarith
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
      (hlim.eventually_ge_atTop (Real.log (max C 1)))
    refine ⟨max (max R R₁) 1, by positivity, fun r hr ↦ ?_⟩
    refine sphereSupMod_le (Real.exp_pos _).le fun z hz ↦ ?_
    have hz0 : ‖z 0‖ = r := by
      simpa [euclideanSphere, euclideanNorm, euclideanNormSq] using hz
    have hzeq : (fun _ : Fin 1 ↦ z 0) = z := funext fun i ↦ by fin_cases i; rfl
    have hbound := hR (z 0) (by
      rw [hz0]; exact ((le_max_left R R₁).trans (le_max_left _ _)).trans hr)
    rw [hzeq, hz0, Real.norm_of_nonneg (Real.exp_pos _).le] at hbound
    have hdiff : Real.log (max C 1) ≤ r ^ (ρ + ε) - r ^ (ρ + ε / 2) :=
      hR₁ r (((le_max_right R R₁).trans (le_max_left _ _)).trans hr)
    have hCexp : max C 1 ≤ Real.exp (r ^ (ρ + ε) - r ^ (ρ + ε / 2)) := by
      have := Real.exp_le_exp.mpr hdiff
      rwa [Real.exp_log hCpos] at this
    calc ‖f z‖
        ≤ C * Real.exp (r ^ (ρ + ε / 2)) := hbound
      _ ≤ max C 1 * Real.exp (r ^ (ρ + ε / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ Real.exp (r ^ (ρ + ε) - r ^ (ρ + ε / 2)) * Real.exp (r ^ (ρ + ε / 2)) :=
          mul_le_mul_of_nonneg_right hCexp (Real.exp_pos _).le
      _ = Real.exp (r ^ (ρ + ε)) := by rw [← Real.exp_add, sub_add_cancel]

/-- Every multivariate polynomial `P : MvPolynomial (Fin d) ℂ` has growth order `0`. -/
theorem mvEntireOrder_eval_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    mvEntireOrder (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) = 0 := by
  refine le_antisymm ?_ (mvEntireOrder_nonneg _)
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
    mvEntireOrder_le_iff_eventually_sphereSupMod_le_exp _ le_rfl]
  intro ε hε
  let M : ℝ := ∑ α ∈ P.support, ‖P.coeff α‖
  let D : ℕ := P.totalDegree
  have hlim : Tendsto (fun r : ℝ ↦ (M + 1) * r ^ D / Real.exp (r ^ ε)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ ((D : ℝ) / ε) / Real.exp x) atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_one_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((D : ℝ) / ε) 1 one_pos
    have h2 : Tendsto (fun r : ℝ ↦ (r ^ ε) ^ ((D : ℝ) / ε) / Real.exp (r ^ ε)) atTop (nhds 0) := by
      simpa only [Function.comp_def] using h1.comp (tendsto_rpow_atTop hε)
    have h3 : Tendsto (fun r : ℝ ↦ r ^ D / Real.exp (r ^ ε)) atTop (nhds 0) := by
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [← Real.rpow_mul hr.le, mul_div_cancel₀ _ hε.ne', Real.rpow_natCast]
    simpa only [mul_zero, mul_div_assoc] using tendsto_const_nhds.mul h3
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iic_mem_nhds zero_lt_one))
  refine ⟨max R 1, by positivity, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_right R 1).trans hr
  have hrR : R ≤ r := (le_max_left R 1).trans hr
  refine sphereSupMod_le (Real.exp_pos _).le fun z hz ↦ ?_
  have heval_le : ‖MvPolynomial.eval z P‖ ≤ M * r ^ D := by
    rw [MvPolynomial.eval_eq']
    calc ‖∑ α ∈ P.support, P.coeff α * ∏ j : Fin d, z j ^ α j‖
        ≤ ∑ α ∈ P.support, ‖P.coeff α * ∏ j : Fin d, z j ^ α j‖ := norm_sum_le _ _
      _ ≤ ∑ α ∈ P.support, ‖P.coeff α‖ * r ^ D := by
          refine Finset.sum_le_sum fun α hα ↦ ?_
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hprod : ∏ j : Fin d, ‖z j ^ α j‖ ≤ ∏ j : Fin d, r ^ α j := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_apply_le_euclideanNorm z j).trans_eq hz) _
          have hdeg : ∑ j : Fin d, α j ≤ D := by
            have h1 : α.degree ≤ D := MvPolynomial.le_totalDegree hα
            simpa [Finsupp.degree_eq_sum] using h1
          calc ∏ j : Fin d, ‖z j ^ α j‖
              ≤ ∏ j : Fin d, r ^ α j := hprod
            _ = r ^ (∑ j : Fin d, α j) := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ r ^ D := pow_le_pow_right₀ hr1 hdeg
      _ = M * r ^ D := by rw [← Finset.sum_mul]
  have hratio : (M + 1) * r ^ D / Real.exp (r ^ ε) ≤ 1 := hR r hrR
  have hle_exp : (M + 1) * r ^ D ≤ Real.exp (r ^ ε) :=
    (div_le_one (Real.exp_pos _)).mp hratio
  have hMr : M * r ^ D ≤ (M + 1) * r ^ D := by
    have : 0 ≤ r ^ D := pow_nonneg (by linarith) D
    nlinarith
  simpa only [zero_add] using (heval_le.trans hMr).trans hle_exp

/-- Order of a product of continuous functions is at most the common order bound `ρ ≥ 0`. -/
theorem mvEntireOrder_mul_le {d : ℕ} {f g : (Fin d → ℂ) → ℂ} (hf_cont : Continuous f)
    (hg_cont : Continuous g) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : mvEntireOrder f ≤ (ρ : EReal)) (hg : mvEntireOrder g ≤ (ρ : EReal)) :
    mvEntireOrder (fun z ↦ f z * g z) ≤ (ρ : EReal) := by
  rw [mvEntireOrder_le_iff_eventually_sphereSupMod_le_exp _ hρ] at hf hg ⊢
  intro ε hε
  obtain ⟨r₁, _, hr₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨r₂, _, hr₂⟩ := hg (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (ε / 2)) atTop atTop :=
    tendsto_rpow_atTop (half_pos hε)
  obtain ⟨r₃, hr₃⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop 2)
  refine ⟨max (max r₁ r₂) (max r₃ 1), by positivity, fun r hr ↦ ?_⟩
  have h1 : r₁ ≤ r := ((le_max_left r₁ r₂).trans (le_max_left _ _)).trans hr
  have h2 : r₂ ≤ r := ((le_max_right r₁ r₂).trans (le_max_left _ _)).trans hr
  have h3 : r₃ ≤ r := ((le_max_left r₃ 1).trans (le_max_right _ _)).trans hr
  have hr_ge1 : 1 ≤ r := ((le_max_right r₃ 1).trans (le_max_right _ _)).trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  refine sphereSupMod_le (Real.exp_pos _).le fun z hz ↦ ?_
  have hfz : ‖f z‖ ≤ Real.exp (r ^ (ρ + ε / 2)) :=
    (norm_le_sphereSupMod hf_cont hz).trans (hr₁ r h1)
  have hgz : ‖g z‖ ≤ Real.exp (r ^ (ρ + ε / 2)) :=
    (norm_le_sphereSupMod hg_cont hz).trans (hr₂ r h2)
  have htwo : 2 * r ^ (ρ + ε / 2) ≤ r ^ (ρ + ε) := by
    have hsplit : r ^ (ρ + ε) = r ^ (ρ + ε / 2) * r ^ (ε / 2) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    rw [hsplit]
    have hge2 : 2 ≤ r ^ (ε / 2) := hr₃ r h3
    nlinarith [Real.rpow_nonneg hr_pos.le (ρ + ε / 2)]
  calc ‖f z * g z‖
      = ‖f z‖ * ‖g z‖ := norm_mul _ _
    _ ≤ Real.exp (r ^ (ρ + ε / 2)) * Real.exp (r ^ (ρ + ε / 2)) :=
        mul_le_mul hfz hgz (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * r ^ (ρ + ε / 2)) := by rw [← Real.exp_add, two_mul]
    _ ≤ Real.exp (r ^ (ρ + ε)) := Real.exp_le_exp.mpr htwo

/-- Negation preserves the spherical maximum modulus. -/
@[simp, grind =]
theorem sphereSupMod_neg {d : ℕ} (f : (Fin d → ℂ) → ℂ) (r : ℝ) :
    sphereSupMod (-f) r = sphereSupMod f r := by
  simp [sphereSupMod_def]

/-- Negation preserves growth order: `mvEntireOrder (-f) = mvEntireOrder f`. -/
@[simp, grind =]
theorem mvEntireOrder_neg {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    mvEntireOrder (-f) = mvEntireOrder f := by
  simp [mvEntireOrder_def]

/-- Order of a difference of continuous functions is at most the common order bound `ρ ≥ 0`. -/
theorem mvEntireOrder_sub_le {d : ℕ} {f g : (Fin d → ℂ) → ℂ} (hf_cont : Continuous f)
    (hg_cont : Continuous g) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : mvEntireOrder f ≤ (ρ : EReal)) (hg : mvEntireOrder g ≤ (ρ : EReal)) :
    mvEntireOrder (f - g) ≤ (ρ : EReal) := by
  rw [mvEntireOrder_le_iff_eventually_sphereSupMod_le_exp _ hρ] at hf hg ⊢
  intro ε hε
  obtain ⟨r₁, _, hr₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨r₂, _, hr₂⟩ := hg (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (ε / 2)) atTop atTop :=
    tendsto_rpow_atTop (half_pos hε)
  obtain ⟨r₃, hr₃⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop 2)
  refine ⟨max (max r₁ r₂) (max r₃ 1), by positivity, fun r hr ↦ ?_⟩
  have h1 : r₁ ≤ r := ((le_max_left r₁ r₂).trans (le_max_left _ _)).trans hr
  have h2 : r₂ ≤ r := ((le_max_right r₁ r₂).trans (le_max_left _ _)).trans hr
  have h3 : r₃ ≤ r := ((le_max_left r₃ 1).trans (le_max_right _ _)).trans hr
  have hr_ge1 : 1 ≤ r := ((le_max_right r₃ 1).trans (le_max_right _ _)).trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  refine sphereSupMod_le (Real.exp_pos _).le fun z hz ↦ ?_
  have hfz : ‖f z‖ ≤ Real.exp (r ^ (ρ + ε / 2)) :=
    (norm_le_sphereSupMod hf_cont hz).trans (hr₁ r h1)
  have hgz : ‖g z‖ ≤ Real.exp (r ^ (ρ + ε / 2)) :=
    (norm_le_sphereSupMod hg_cont hz).trans (hr₂ r h2)
  have h2_le_exp : (2 : ℝ) ≤ Real.exp (r ^ (ρ + ε / 2)) := by
    have hrp1 : 1 ≤ r ^ (ρ + ε / 2) := Real.one_le_rpow hr_ge1 (by linarith)
    linarith [Real.add_one_le_exp (r ^ (ρ + ε / 2))]
  have htwo : 2 * r ^ (ρ + ε / 2) ≤ r ^ (ρ + ε) := by
    have hsplit : r ^ (ρ + ε) = r ^ (ρ + ε / 2) * r ^ (ε / 2) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    rw [hsplit]
    have hge2 : 2 ≤ r ^ (ε / 2) := hr₃ r h3
    nlinarith [Real.rpow_nonneg hr_pos.le (ρ + ε / 2)]
  calc ‖(f - g) z‖
      = ‖f z - g z‖ := rfl
    _ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
    _ ≤ 2 * Real.exp (r ^ (ρ + ε / 2)) := by linarith
    _ ≤ Real.exp (r ^ (ρ + ε / 2)) * Real.exp (r ^ (ρ + ε / 2)) :=
        mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos _).le
    _ = Real.exp (2 * r ^ (ρ + ε / 2)) := by rw [← Real.exp_add, two_mul]
    _ ≤ Real.exp (r ^ (ρ + ε)) := Real.exp_le_exp.mpr htwo

end GrowthOrder

/-! ### 2. Homogeneous Taylor Polynomials and Order Characterization -/

section HomogTaylor

private lemma continuous_eval_mvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Continuous (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) := by
  have heq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) =
      fun z ↦ ∑ α ∈ P.support, P.coeff α * ∏ j : Fin d, z j ^ α j := by
    ext z; exact MvPolynomial.eval_eq' z P
  rw [heq]
  fun_prop

private lemma weight_one_eq_degree {d : ℕ} (α : Fin d →₀ ℕ) :
    Finsupp.weight 1 α = α.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_eq_sum]
  simp [Finsupp.sum_fintype]

/-- The `m`-th homogeneous Taylor polynomial of `f : (Fin d → ℂ) → ℂ` at the origin:
`f_m = ∑_{|α| = m} holomorphicTaylorCoeff f 0 α * X^α`. -/
noncomputable def homogTaylorMvPoly {d : ℕ} (f : (Fin d → ℂ) → ℂ) (m : ℕ) :
    MvPolynomial (Fin d) ℂ :=
  ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (holomorphicTaylorCoeff f 0 α)

/-- Definitional unfolding of `Complex.homogTaylorMvPoly`. -/
theorem homogTaylorMvPoly_def {d : ℕ} (f : (Fin d → ℂ) → ℂ) (m : ℕ) :
    homogTaylorMvPoly f m =
      ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (holomorphicTaylorCoeff f 0 α) := by
  rw [homogTaylorMvPoly]

/-- Coefficient of `homogTaylorMvPoly f m` at multi-index `α : Fin d →₀ ℕ`. -/
theorem coeff_homogTaylorMvPoly {d : ℕ} (f : (Fin d → ℂ) → ℂ) (m : ℕ) (α : Fin d →₀ ℕ) :
    (homogTaylorMvPoly f m).coeff α =
      if α.degree = m then holomorphicTaylorCoeff f 0 α else 0 := by
  rw [homogTaylorMvPoly_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hdeg : ∑ j : Fin d, α j = α.degree := (Finsupp.degree_eq_sum α).symm
  by_cases hα : α.degree = m
  · have hmem : (α : Fin d → ℕ) ∈ (Finset.univ : Finset (Fin d)).piAntidiag m := by
      rw [Finset.mem_piAntidiag]
      exact ⟨by rw [hdeg, hα], fun _ _ ↦ Finset.mem_univ _⟩
    rw [ite_eq_left hα, Finset.sum_eq_single (α : Fin d → ℕ)]
    · simp
    · intro β _ hβα
      have hne : α ≠ Finsupp.equivFunOnFinite.symm β := fun h ↦ by
        apply hβα
        ext j
        have hj := DFunLike.congr_fun h j
        simpa using hj.symm
      exact ite_eq_right hne
    · intro hnot; exact False.elim (hnot hmem)
  · rw [ite_eq_right hα]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hsum_β : ∑ j : Fin d, β j = m := (Finset.mem_piAntidiag.mp hβ).1
    have hne : α ≠ Finsupp.equivFunOnFinite.symm β := by
      intro h
      apply hα
      rw [← hdeg, h]
      simpa using hsum_β
    exact ite_eq_right hne

/-- The `m`-th homogeneous Taylor polynomial of the zero function is `0`. -/
@[simp, grind =]
theorem homogTaylorMvPoly_zero (d m : ℕ) :
    homogTaylorMvPoly (0 : (Fin d → ℂ) → ℂ) m = 0 := by
  ext α
  rw [coeff_homogTaylorMvPoly, AddMonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with h
  · have hreinh : IsCompleteReinhardt (univ : Set (Fin d → ℂ)) := by
      rw [isCompleteReinhardt_iff]; intro _ _ _ _; trivial
    have huniq := existsUnique_hasSum_monomial_of_isCompleteReinhardt
      (Set.univ_nonempty (α := Fin d → ℂ)) isOpen_univ hreinh
      (differentiable_const (0 : ℂ)).differentiableOn
    have h0 : holomorphicTaylorCoeff (0 : (Fin d → ℂ) → ℂ) 0 = (0 : (Fin d → ℕ) → ℂ) :=
      huniq.unique
        (fun z _ ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
          hreinh (differentiable_const (0 : ℂ)).differentiableOn (mem_univ z))
        (fun z _ ↦ by
          simp only [Pi.zero_apply, smul_zero]
          exact hasSum_zero)
    exact congr_fun h0 α
  · rfl

/-- `homogTaylorMvPoly f m` is homogeneous of degree `m`. -/
theorem isHomogeneous_homogTaylorMvPoly {d : ℕ} (f : (Fin d → ℂ) → ℂ) (m : ℕ) :
    (homogTaylorMvPoly f m).IsHomogeneous m := by
  intro α hα
  rw [coeff_homogTaylorMvPoly] at hα
  split_ifs at hα with h
  · rwa [weight_one_eq_degree]
  · exact False.elim (hα rfl)

/-- Evaluation of `homogTaylorMvPoly f m` at `z : Fin d → ℂ`. -/
theorem eval_homogTaylorMvPoly {d : ℕ} (f : (Fin d → ℂ) → ℂ) (m : ℕ) (z : Fin d → ℂ) :
    MvPolynomial.eval z (homogTaylorMvPoly f m) =
      ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
        (∏ j : Fin d, z j ^ α j) * holomorphicTaylorCoeff f 0 α := by
  rw [homogTaylorMvPoly_def, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.eval_monomial, mul_comm]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

/-- Global homogeneous expansion: for an entire function `f : (Fin d → ℂ) → ℂ`,
`∑_{m = 0}^∞ (homogTaylorMvPoly f m).eval z = f z` unconditionally for every `z : Fin d → ℂ`. -/
theorem hasSum_eval_homogTaylorMvPoly {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (z : Fin d → ℂ) :
    HasSum (fun m : ℕ ↦ MvPolynomial.eval z (homogTaylorMvPoly f m)) (f z) := by
  have hreinh : IsCompleteReinhardt (univ : Set (Fin d → ℂ)) := by
    rw [isCompleteReinhardt_iff]; intro _ _ _ _; trivial
  have hfull := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ hreinh
    hf.differentiableOn (mem_univ z)
  let e : (Σ m : ℕ, {α : Fin d → ℕ // ∑ j : Fin d, α j = m}) ≃ (Fin d → ℕ) :=
    Equiv.sigmaFiberEquiv (fun α : Fin d → ℕ ↦ ∑ j : Fin d, α j)
  have hsigma : HasSum (fun p : Σ m : ℕ, {α : Fin d → ℕ // ∑ j : Fin d, α j = m} ↦
      (∏ j, z j ^ p.2.val j) • holomorphicTaylorCoeff f 0 p.2.val) (f z) :=
    (e.hasSum_iff).mpr hfull
  have hfiber : ∀ m : ℕ,
      HasSum (fun α : {α : Fin d → ℕ // ∑ j : Fin d, α j = m} ↦
        (∏ j, z j ^ α.val j) • holomorphicTaylorCoeff f 0 α.val)
        (MvPolynomial.eval z (homogTaylorMvPoly f m)) := by
    intro m
    rw [eval_homogTaylorMvPoly]
    let e_m : {α : Fin d → ℕ // ∑ j : Fin d, α j = m} ≃
        ↥((Finset.univ : Finset (Fin d)).piAntidiag m) :=
      Equiv.subtypeEquivRight fun α ↦ by rw [Finset.mem_piAntidiag]; simp
    have hs : HasSum (fun α : ↥((Finset.univ : Finset (Fin d)).piAntidiag m) ↦
        (∏ j : Fin d, z j ^ α.val j) * holomorphicTaylorCoeff f 0 α.val)
        (∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          (∏ j : Fin d, z j ^ α j) * holomorphicTaylorCoeff f 0 α) := by
      have h1 := hasSum_fintype (fun α : ↥((Finset.univ : Finset (Fin d)).piAntidiag m) ↦
        (∏ j : Fin d, z j ^ α.val j) * holomorphicTaylorCoeff f 0 α.val)
      rwa [Finset.univ_eq_attach, Finset.sum_attach (f := fun α ↦
        (∏ j : Fin d, z j ^ α j) * holomorphicTaylorCoeff f 0 α)] at h1
    exact (e_m.hasSum_iff).mpr hs
  exact hsigma.sigma hfiber

/-- Uniqueness of the homogeneous Taylor expansion: if all `homogTaylorMvPoly f m` vanish for an
entire function `f`, then `f = 0`. -/
theorem eq_zero_of_forall_homogTaylorMvPoly_eq_zero {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (h : ∀ m : ℕ, homogTaylorMvPoly f m = 0) : f = 0 := by
  ext z
  have hs := hasSum_eval_homogTaylorMvPoly hf z
  simp only [h, map_zero] at hs
  exact hs.unique hasSum_zero

/-- Radial slice Cauchy coefficient formula: for an entire function `f`, every
`θ ∈ euclideanSphere d 1`, and every radius `r > 0`,
`‖(homogTaylorMvPoly f m).eval θ‖ ≤ sphereSupMod f r / r ^ m`. -/
theorem norm_eval_homogTaylorMvPoly_le_sphereSupMod_div {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) {θ : Fin d → ℂ} (hθ : θ ∈ euclideanSphere d 1)
    {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ‖MvPolynomial.eval θ (homogTaylorMvPoly f m)‖ ≤ sphereSupMod f r / r ^ m := by
  let g : (Fin 1 → ℂ) → ℂ := fun w ↦ f (w 0 • θ)
  have hg : Differentiable ℂ g := hf.comp ((differentiable_apply (0 : Fin 1)).smul_const θ)
  have hreinh : IsCompleteReinhardt (univ : Set (Fin 1 → ℂ)) := by
    rw [isCompleteReinhardt_iff]; intro _ _ _ _; trivial
  have huniq := existsUnique_hasSum_monomial_of_isCompleteReinhardt (univ_nonempty)
    isOpen_univ hreinh hg.differentiableOn
  let c : (Fin 1 → ℕ) → ℂ := fun α ↦ MvPolynomial.eval θ (homogTaylorMvPoly f (α 0))
  have hc_sum : ∀ w ∈ (univ : Set (Fin 1 → ℂ)),
      HasSum (fun α : Fin 1 → ℕ ↦ (∏ j : Fin 1, w j ^ α j) • c α) (g w) := by
    intro w _
    let e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
    refine (e.hasSum_iff).mp ?_
    refine (hasSum_eval_homogTaylorMvPoly hf (w 0 • θ)).congr_fun fun n ↦ ?_
    simpa [e, c, smul_eq_mul] using
      ((isHomogeneous_homogTaylorMvPoly f n).eval_smul (w 0) θ).symm
  have hc_eq : c = holomorphicTaylorCoeff g 0 := by
    have h1 := huniq.unique hc_sum fun w hw ↦
      hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ hreinh
        hg.differentiableOn hw
    exact h1
  have hbound := norm_holomorphicTaylorCoeff_le (f := g) (U := univ) (c := 0)
    (R := fun _ : Fin 1 ↦ r) (M := sphereSupMod f r) isOpen_univ hg.differentiableOn
    (fun _ ↦ hr) (subset_univ _) (fun ζ hζ ↦ ?_) (fun _ ↦ m)
  · have hcm : holomorphicTaylorCoeff g 0 (fun _ ↦ m) =
        MvPolynomial.eval θ (homogTaylorMvPoly f m) := by
      simpa [c] using congr_fun hc_eq.symm (fun _ ↦ m)
    rw [hcm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, inv_pow,
      ← div_eq_mul_inv] at hbound
    exact hbound
  · have hmem : ζ 0 • θ ∈ euclideanSphere d r := by
      have hζ0 : ‖ζ 0‖ = r := by
        simpa [mem_sphere_zero_iff_norm] using hζ (0 : Fin 1) trivial
      rw [mem_euclideanSphere_iff, euclideanNorm_smul, mem_euclideanSphere_iff.mp hθ, mul_one, hζ0]
    exact norm_le_sphereSupMod hf.continuous hmem

private lemma rpow_div_rpow_le_exp {r a : ℝ} (hr : 0 < r) (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m) :
    r ^ m * ((m : ℝ) ^ ((m : ℝ) / a))⁻¹ ≤
      (1 / 2 : ℝ) ^ m * Real.exp ((2 * r) ^ a / a) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let t : ℝ := (2 * r) ^ a
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) a
  have h1 : r ^ m * ((m : ℝ) ^ ((m : ℝ) / a))⁻¹ =
      (1 / 2 : ℝ) ^ m * (t / (m : ℝ)) ^ ((m : ℝ) / a) := by
    rw [Real.div_rpow ht_pos.le hm_pos.le]
    have ht_pow : t ^ ((m : ℝ) / a) = (2 * r) ^ m := by
      dsimp only [t]
      rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ ha.ne', Real.rpow_natCast]
    rw [ht_pow, mul_pow, mul_div_assoc', ← mul_assoc, ← mul_pow]
    have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [hhalf, one_pow, one_mul, div_eq_mul_inv]
    rfl
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.rpow_def_of_pos (div_pos ht_pos hm_pos)]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log (t / (m : ℝ)) ≤ t / (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht_pos hm_pos)
  have hmul := mul_le_mul_of_nonneg_right hlog (div_nonneg hm_pos.le ha.le)
  have hsimpl : (t / (m : ℝ) - 1) * ((m : ℝ) / a) = t / a - (m : ℝ) / a := by
    field_simp [hm_pos.ne', ha.ne']
  rw [hsimpl] at hmul
  have hm_div_nn : 0 ≤ (m : ℝ) / a := div_nonneg hm_pos.le ha.le
  linarith

/-- **Spherical Taylor characterization of finite growth order**: for an entire function
`f : (Fin d → ℂ) → ℂ` and `ρ ≥ 0`, `mvEntireOrder f ≤ ρ` iff for every `ε > 0` there exists
`m₀ : ℕ` such that for all `m ≥ m₀`,
`sphereSupMod (fun z ↦ MvPolynomial.eval z (homogTaylorMvPoly f m)) 1 ≤ (m ^ (m / (ρ + ε)))⁻¹`. -/
theorem mvEntireOrder_le_iff_forall_taylor_bound {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    mvEntireOrder f ≤ (ρ : EReal) ↔
      ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
        sphereSupMod (fun z ↦ MvPolynomial.eval z (homogTaylorMvPoly f m)) 1 ≤
          ((m : ℝ) ^ ((m : ℝ) / (ρ + ε)))⁻¹ := by
  rw [mvEntireOrder_le_iff_eventually_sphereSupMod_le_exp f hρ]
  constructor
  · intro hord ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hρδ_pos : 0 < ρ + δ := by linarith
    have hρε_pos : 0 < ρ + ε := by linarith
    obtain ⟨r₀, _hr₀, hr⟩ := hord δ hδ
    have hgap : 0 < 1 / (ρ + δ) - 1 / (ρ + ε) := by
      rw [sub_pos, one_div_lt_one_div hρε_pos hρδ_pos]; dsimp only [δ]; linarith
    have hlim_r : Tendsto (fun m : ℕ ↦ ((m : ℝ) / (ρ + δ)) ^ (1 / (ρ + δ))) atTop atTop :=
      (tendsto_rpow_atTop (one_div_pos.mpr hρδ_pos)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const hρδ_pos)
    have hlim_c : Tendsto (fun m : ℕ ↦
        (Real.exp (1 / (ρ + δ)) * (ρ + δ) ^ (1 / (ρ + δ))) /
          (m : ℝ) ^ (1 / (ρ + δ) - 1 / (ρ + ε))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop)
    have hev : ∀ᶠ m : ℕ in atTop,
        1 ≤ m ∧ r₀ ≤ ((m : ℝ) / (ρ + δ)) ^ (1 / (ρ + δ)) ∧
        (Real.exp (1 / (ρ + δ)) * (ρ + δ) ^ (1 / (ρ + δ))) /
          (m : ℝ) ^ (1 / (ρ + δ) - 1 / (ρ + ε)) ≤ 1 :=
      (eventually_ge_atTop 1).and
        ((hlim_r.eventually_ge_atTop r₀).and (hlim_c.eventually (Iic_mem_nhds zero_lt_one)))
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨m₀, fun m hm ↦ ?_⟩
    obtain ⟨hm1, hr_ge, hfac_le⟩ := hm₀ m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    let r : ℝ := ((m : ℝ) / (ρ + δ)) ^ (1 / (ρ + δ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hm_pos hρδ_pos) _
    have hr_pow : r ^ (ρ + δ) = (m : ℝ) / (ρ + δ) := by
      dsimp only [r]
      rw [← Real.rpow_mul (div_nonneg hm_pos.le hρδ_pos.le), one_div_mul_cancel hρδ_pos.ne',
        Real.rpow_one]
    refine sphereSupMod_le (by positivity) fun θ hθ ↦ ?_
    have hc := norm_eval_homogTaylorMvPoly_le_sphereSupMod_div hf hθ hr_pos m
    have hMr : sphereSupMod f r ≤ Real.exp (r ^ (ρ + δ)) := hr r hr_ge
    have hstep1 : sphereSupMod f r / r ^ m ≤ Real.exp ((m : ℝ) / (ρ + δ)) / r ^ m := by
      rw [← hr_pow]
      exact div_le_div_of_nonneg_right hMr (pow_nonneg hr_pos.le m)
    have hrm : r ^ m = ((m : ℝ) / (ρ + δ)) ^ ((m : ℝ) / (ρ + δ)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (div_nonneg hm_pos.le hρδ_pos.le)]
      congr 1; ring
    have hexp_pow : Real.exp ((m : ℝ) / (ρ + δ)) / r ^ m =
        ((Real.exp (1 / (ρ + δ)) * (ρ + δ) ^ (1 / (ρ + δ))) /
          (m : ℝ) ^ (1 / (ρ + δ) - 1 / (ρ + ε))) ^ m *
          ((m : ℝ) ^ ((m : ℝ) / (ρ + ε)))⁻¹ := by
      rw [hrm, Real.div_rpow hm_pos.le hρδ_pos.le, div_div_eq_mul_div,
        div_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.rpow_natCast ((ρ + δ) ^ _) m,
        ← Real.rpow_mul hρδ_pos.le, ← Real.rpow_natCast ((m : ℝ) ^ _) m,
        ← Real.rpow_mul hm_pos.le]
      have he1 : (m : ℝ) * (1 / (ρ + δ)) = (m : ℝ) / (ρ + δ) := by ring
      have he2 : (1 / (ρ + δ)) * (m : ℝ) = (m : ℝ) / (ρ + δ) := by ring
      have he3 : (1 / (ρ + δ) - 1 / (ρ + ε)) * (m : ℝ) =
          (m : ℝ) / (ρ + δ) - (m : ℝ) / (ρ + ε) := by ring
      rw [he1, he2, he3, Real.rpow_sub hm_pos]
      have hm1_ne : (m : ℝ) ^ ((m : ℝ) / (ρ + δ)) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      have hm2_ne : (m : ℝ) ^ ((m : ℝ) / (ρ + ε)) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      field_simp [hm1_ne, hm2_ne]
    have hpow_le1 : ((Real.exp (1 / (ρ + δ)) * (ρ + δ) ^ (1 / (ρ + δ))) /
        (m : ℝ) ^ (1 / (ρ + δ) - 1 / (ρ + ε))) ^ m ≤ 1 :=
      pow_le_one₀ (by positivity) hfac_le
    calc ‖MvPolynomial.eval θ (homogTaylorMvPoly f m)‖
        ≤ sphereSupMod f r / r ^ m := hc
      _ ≤ Real.exp ((m : ℝ) / (ρ + δ)) / r ^ m := hstep1
      _ = ((Real.exp (1 / (ρ + δ)) * (ρ + δ) ^ (1 / (ρ + δ))) /
            (m : ℝ) ^ (1 / (ρ + δ) - 1 / (ρ + ε))) ^ m *
            ((m : ℝ) ^ ((m : ℝ) / (ρ + ε)))⁻¹ := hexp_pow
      _ ≤ 1 * ((m : ℝ) ^ ((m : ℝ) / (ρ + ε)))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow_le1 (by positivity)
      _ = ((m : ℝ) ^ ((m : ℝ) / (ρ + ε)))⁻¹ := one_mul _
  · intro htaylor ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hρδ_pos : 0 < ρ + δ := by linarith
    obtain ⟨m₀, hm₀⟩ := htaylor δ hδ
    let M₀ : ℕ := max m₀ 1
    let P_fin : ℝ := ∑ m ∈ Finset.range M₀,
      sphereSupMod (fun z ↦ MvPolynomial.eval z (homogTaylorMvPoly f m)) 1
    have hlim_exp : Tendsto (fun r : ℝ ↦
        (P_fin * r ^ M₀ + 2 * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ))) / Real.exp (r ^ (ρ + ε)))
        atTop (nhds 0) := by
      have hterm1 : Tendsto (fun r : ℝ ↦ P_fin * r ^ M₀ / Real.exp (r ^ (ρ + ε)))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ x ^ ((M₀ : ℝ) / (ρ + ε)) / Real.exp x)
            atTop (nhds 0) := by
          simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_one_mul] using
            tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((M₀ : ℝ) / (ρ + ε)) 1 one_pos
        have h2 : Tendsto (fun r : ℝ ↦ (r ^ (ρ + ε)) ^ ((M₀ : ℝ) / (ρ + ε)) /
            Real.exp (r ^ (ρ + ε))) atTop (nhds 0) := by
          simpa only [Function.comp_def] using h1.comp (tendsto_rpow_atTop (by linarith))
        have h3 : Tendsto (fun r : ℝ ↦ r ^ M₀ / Real.exp (r ^ (ρ + ε))) atTop (nhds 0) := by
          refine h2.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          rw [← Real.rpow_mul hr.le, mul_div_cancel₀ _ (by linarith : ρ + ε ≠ 0), Real.rpow_natCast]
        simpa only [mul_zero, mul_div_assoc] using tendsto_const_nhds.mul h3
      have hterm2 : Tendsto (fun r : ℝ ↦
          2 * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ)) / Real.exp (r ^ (ρ + ε))) atTop (nhds 0) := by
        have hsub : Tendsto (fun r : ℝ ↦ r ^ (ρ + ε) - (2 * r) ^ (ρ + δ) / (ρ + δ))
            atTop atTop := by
          have h1 : Tendsto (fun r : ℝ ↦ r ^ δ - 2 ^ (ρ + δ) / (ρ + δ)) atTop atTop :=
            (tendsto_rpow_atTop hδ).atTop_add tendsto_const_nhds
          refine tendsto_atTop_mono' atTop ?_ h1
          filter_upwards [eventually_ge_atTop (1 : ℝ), h1.eventually_ge_atTop 0] with r hr1 hpos
          have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
          have hfac : r ^ (ρ + ε) - (2 * r) ^ (ρ + δ) / (ρ + δ) =
              r ^ (ρ + δ) * (r ^ δ - 2 ^ (ρ + δ) / (ρ + δ)) := by
            rw [Real.mul_rpow (by positivity) hr_pos.le, mul_sub, ← Real.rpow_add hr_pos]
            have heq : ρ + δ + δ = ρ + ε := by dsimp only [δ]; ring
            rw [heq]; ring
          rw [hfac]
          have hrp : 1 ≤ r ^ (ρ + δ) := Real.one_le_rpow hr1 hρδ_pos.le
          nlinarith
        have hexp0 : Tendsto (fun r : ℝ ↦ Real.exp (-(r ^ (ρ + ε) - (2 * r) ^ (ρ + δ) / (ρ + δ))))
            atTop (nhds 0) := by
          simpa only [Function.comp_def] using
            (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsub))
        have heq : Tendsto (fun r : ℝ ↦
            Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ)) / Real.exp (r ^ (ρ + ε))) atTop (nhds 0) := by
          refine hexp0.congr fun r ↦ ?_
          rw [← Real.exp_sub]
          congr 1; ring
        simpa only [mul_zero, mul_div_assoc] using tendsto_const_nhds.mul heq
      have hadd := hterm1.add hterm2
      simpa only [add_zero, add_div] using hadd
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlim_exp.eventually (Iic_mem_nhds zero_lt_one))
    refine ⟨max R 1, by positivity, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_right R 1).trans hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hrR : R ≤ r := (le_max_left R 1).trans hr
    refine sphereSupMod_le (Real.exp_pos _).le fun z hz ↦ ?_
    let θ : Fin d → ℂ := ((r⁻¹ : ℝ) : ℂ) • z
    have hθ : θ ∈ euclideanSphere d 1 := by
      rw [mem_euclideanSphere_iff, euclideanNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mem_euclideanSphere_iff.mp hz,
        inv_mul_cancel₀ hr_pos.ne']
    have hz_eq : z = (r : ℂ) • θ := by
      ext j
      simp only [θ, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_mul]
    have hterm_bound : ∀ m : ℕ, ‖MvPolynomial.eval z (homogTaylorMvPoly f m)‖ ≤
        r ^ m * sphereSupMod (fun w ↦ MvPolynomial.eval w (homogTaylorMvPoly f m)) 1 := by
      intro m
      rw [hz_eq, (isHomogeneous_homogTaylorMvPoly f m).eval_smul (r : ℂ) θ,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact mul_le_mul_of_nonneg_left
        (norm_le_sphereSupMod (continuous_eval_mvPoly _) hθ) (pow_nonneg hr_pos.le m)
    let g : ℕ → ℝ := fun m ↦
      if m < M₀ then r ^ m * sphereSupMod (fun w ↦ MvPolynomial.eval w (homogTaylorMvPoly f m)) 1
      else (1 / 2 : ℝ) ^ m * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ))
    have hg_dom : ∀ m : ℕ, ‖MvPolynomial.eval z (homogTaylorMvPoly f m)‖ ≤ g m := by
      intro m
      dsimp only [g]
      split_ifs with hm
      · exact hterm_bound m
      · push Not at hm
        have hm_ge : m ≥ m₀ := (le_max_left m₀ 1).trans hm
        have hm1 : 1 ≤ m := (le_max_right m₀ 1).trans hm
        exact (hterm_bound m).trans
          ((mul_le_mul_of_nonneg_left (hm₀ m hm_ge) (pow_nonneg hr_pos.le m)).trans
            (rpow_div_rpow_le_exp hr_pos hρδ_pos hm1))
    have hgeom : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ)))
        (2 * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ))) := by
      have hhalf : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
        convert hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) using 1
        norm_num
      exact hhalf.mul_right _
    have hg_summable : Summable g := by
      refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ ↦
        (1 / 2 : ℝ) ^ m * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ))) hgeom.summable ?_
      refine Filter.eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩
      have hnot : ¬ m < M₀ := not_lt.mpr hm
      simp [g, hnot]
    have hnorm_le_tsum : ‖f z‖ ≤ ∑' m : ℕ, g m := by
      have hfs := hasSum_eval_homogTaylorMvPoly hf z
      have hnorm_sum : Summable (fun m : ℕ ↦ ‖MvPolynomial.eval z (homogTaylorMvPoly f m)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_dom hg_summable
      calc ‖f z‖
          = ‖∑' m : ℕ, MvPolynomial.eval z (homogTaylorMvPoly f m)‖ := by rw [hfs.tsum_eq]
        _ ≤ ∑' m : ℕ, ‖MvPolynomial.eval z (homogTaylorMvPoly f m)‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' m : ℕ, g m := hnorm_sum.tsum_le_tsum hg_dom hg_summable
    have htsum_split : ∑' m : ℕ, g m ≤ P_fin * r ^ M₀ +
        2 * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ)) := by
      rw [← hg_summable.sum_add_tsum_nat_add M₀]
      have hhead : ∑ m ∈ Finset.range M₀, g m ≤ P_fin * r ^ M₀ := by
        calc ∑ m ∈ Finset.range M₀, g m
            = ∑ m ∈ Finset.range M₀,
                r ^ m * sphereSupMod (fun w ↦ MvPolynomial.eval w (homogTaylorMvPoly f m)) 1 := by
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                simp [g, Finset.mem_range.mp hm]
          _ ≤ ∑ m ∈ Finset.range M₀,
                r ^ M₀ * sphereSupMod (fun w ↦ MvPolynomial.eval w (homogTaylorMvPoly f m)) 1 := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ hr1 (Finset.mem_range.mp hm).le) (sphereSupMod_nonneg _ _)
          _ = P_fin * r ^ M₀ := by rw [← Finset.mul_sum, mul_comm]
      have htail : ∑' m : ℕ, g (m + M₀) ≤ 2 * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ)) := by
        have htail_eq : (fun m : ℕ ↦ g (m + M₀)) = fun m : ℕ ↦
            (1 / 2 : ℝ) ^ (m + M₀) * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ)) := by
          ext m; have hnot : ¬ (m + M₀) < M₀ := by omega
          simp [g, hnot]
        rw [htail_eq, ← hgeom.tsum_eq]
        refine Summable.tsum_le_tsum (fun m ↦ ?_)
          ((summable_nat_add_iff M₀).mpr hgeom.summable) hgeom.summable
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right m M₀))
          (Real.exp_pos _).le
      linarith
    have hratio : (P_fin * r ^ M₀ + 2 * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ))) /
        Real.exp (r ^ (ρ + ε)) ≤ 1 := hR r hrR
    have hfinal : P_fin * r ^ M₀ + 2 * Real.exp ((2 * r) ^ (ρ + δ) / (ρ + δ)) ≤
        Real.exp (r ^ (ρ + ε)) := (div_le_one (Real.exp_pos _)).mp hratio
    exact (hnorm_le_tsum.trans htsum_split).trans hfinal

end HomogTaylor

end Complex
